/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.WeightedStiefel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.LinearSlice

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# The Hilbert–Stiefel Manifold, Tangent Orthogonal Projection, and Submanifold Structure

Foundational differential geometry of the $K$-frame Hilbert–Stiefel manifold
$S_K(E) = \{\Phi \in E^K \mid \Phi^* \Phi = I_K\}$ over a real inner product or Hilbert space $E$:

1. **Quasimatrix calculus**: cross-Gram outer product `outerProd` ($\Phi^* \Psi \in
   \mathbb{R}^{K \times K}$), right matrix multiplication `rightMatMul` ($\Phi A$), continuous
   bilinear operators `outerProdBL` and `rightMatMulBL`, and global $C^\infty$ smoothness.
2. **Hilbert–Stiefel manifold and tangent orthogonal projection**: `stiefelSet E K`, tangent space
   `tangentSubmodule E K Φ`, normal space `normalSubmodule E K Φ`, continuous linear orthogonal
   projection `tangentProjCLM Φ Ψ = Ψ - \Phi\,\mathrm{sym}(\Phi^* \Psi)`, equality with
   Mathlib's canonical `Submodule.starProjection`, orthogonal complement duality
   $(T_\Phi S_K(E))^\perp = N_\Phi S_K(E)$, exact Pythagorean norm splittings, quadratic
   secant-to-normal bound, and unconditional full rank along tangent lines.
3. **Embedded Hilbert submanifold structure**: `IsEmbeddedHilbertSubmanifold M` via normalized
   local $C^\infty$ ambient diffeomorphisms flattening $M$ onto closed tangent subspaces,
   kinematic tangent space `tangentSpaceOfSlice M x`, global algebraic slice maps
   `stiefelSliceFun`, and proof that `stiefelSet E K` is a smooth embedded Hilbert submanifold
   with `tangentSpaceOfSlice (stiefelSet E K) Φ = tangentSubmodule E K Φ`.

## Main declarations

* `HilbertStiefel.outerProd`, `HilbertStiefel.rightMatMul`, `HilbertStiefel.outerProdBL`,
  `HilbertStiefel.rightMatMulBL`, `HilbertStiefel.contDiff_outerProd`,
  `HilbertStiefel.contDiff_rightMatMul`.
* `HilbertStiefel.stiefelSet`, `HilbertStiefel.tangentSubmodule`,
  `HilbertStiefel.normalSubmodule`, `HilbertStiefel.tangentProjCLM`,
  `HilbertStiefel.tangentProjCLM_eq_starProjection`, `HilbertStiefel.orthogonal_tangentSubmodule`,
  `HilbertStiefel.norm_sq_eq_norm_sq_tangentProjCLM_add`,
  `HilbertStiefel.symPart_outerProd_sub_of_mem`,
  `HilbertStiefel.norm_sub_tangentProjCLM_sub`,
  `HilbertStiefel.linearIndependent_add_of_mem_tangentSubmodule`.
* `HilbertStiefel.IsEmbeddedHilbertSubmanifold`, `HilbertStiefel.tangentSpaceOfSlice`,
  `HilbertStiefel.stiefelSliceFun`, `HilbertStiefel.isEmbeddedHilbertSubmanifold_stiefelSet`,
  `HilbertStiefel.tangentSpaceOfSlice_stiefelSet`.

## References

* Harshwardhan Praveen, Jacob Brown, Christopher Earls, *chebgreen: Learning and Interpolating
  Continuous Empirical Green's Functions from Data*, arXiv:2501.18715 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Frobenius

namespace HilbertStiefel

private lemma eq_of_sq_eq_sq_nonneg {a b : ℝ} (h : a ^ 2 = b ^ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a = b :=
  le_antisymm (le_of_sq_le_sq h.le hb) (le_of_sq_le_sq h.symm.le ha)

/-! ### 1. Quasimatrix Outer Product and Right Matrix Action -/

section QuasimatrixOperations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}

/-- The $K \times K$ cross-Gram matrix $(\Phi^* \Psi)_{i j} = \langle \Phi_i, \Psi_j \rangle_E$ of
two Hilbert-space column quasimatrices $\Phi, \Psi \in E^K$. -/
def outerProd (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ ⟪Φ i, Ψ j⟫_ℝ

/-- Definitional expansion of `HilbertStiefel.outerProd`. -/
theorem outerProd_def (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    outerProd Φ Ψ = Matrix.of fun i j ↦ ⟪Φ i, Ψ j⟫_ℝ := rfl

@[simp, grind =]
theorem outerProd_apply (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) (i j : Fin K) :
    outerProd Φ Ψ i j = ⟪Φ i, Ψ j⟫_ℝ := rfl

@[simp, grind =]
theorem transpose_outerProd (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    (outerProd Φ Ψ)ᵀ = outerProd Ψ Φ := by
  ext i j
  simp [real_inner_comm]

@[simp]
theorem outerProd_zero_left (Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    outerProd (0 : PiLp 2 (fun _ : Fin K ↦ E)) Ψ = 0 := by
  ext i j
  simp

@[simp]
theorem outerProd_zero_right (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    outerProd Φ (0 : PiLp 2 (fun _ : Fin K ↦ E)) = 0 := by
  ext i j
  simp

/-- Left additivity of `HilbertStiefel.outerProd`. -/
theorem outerProd_add_left (Φ₁ Φ₂ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    outerProd (Φ₁ + Φ₂) Ψ = outerProd Φ₁ Ψ + outerProd Φ₂ Ψ := by
  ext i j
  simp [inner_add_left]

/-- Right additivity of `HilbertStiefel.outerProd`. -/
theorem outerProd_add_right (Φ Ψ₁ Ψ₂ : PiLp 2 (fun _ : Fin K ↦ E)) :
    outerProd Φ (Ψ₁ + Ψ₂) = outerProd Φ Ψ₁ + outerProd Φ Ψ₂ := by
  ext i j
  simp [inner_add_right]

@[simp]
theorem outerProd_neg_left (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    outerProd (-Φ) Ψ = -outerProd Φ Ψ := by
  ext i j
  simp

@[simp]
theorem outerProd_neg_right (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    outerProd Φ (-Ψ) = -outerProd Φ Ψ := by
  ext i j
  simp

@[simp]
theorem outerProd_smul_left (c : ℝ) (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    outerProd (c • Φ) Ψ = c • outerProd Φ Ψ := by
  ext i j
  simp [real_inner_smul_left]

@[simp]
theorem outerProd_smul_right (c : ℝ) (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    outerProd Φ (c • Ψ) = c • outerProd Φ Ψ := by
  ext i j
  simp [real_inner_smul_right]

/-- Left subtraction linearity of `HilbertStiefel.outerProd`. -/
theorem outerProd_sub_left (Φ₁ Φ₂ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    outerProd (Φ₁ - Φ₂) Ψ = outerProd Φ₁ Ψ - outerProd Φ₂ Ψ := by
  ext i j
  simp [inner_sub_left]

/-- Right subtraction linearity of `HilbertStiefel.outerProd`. -/
theorem outerProd_sub_right (Φ Ψ₁ Ψ₂ : PiLp 2 (fun _ : Fin K ↦ E)) :
    outerProd Φ (Ψ₁ - Ψ₂) = outerProd Φ Ψ₁ - outerProd Φ Ψ₂ := by
  ext i j
  simp [inner_sub_right]

/-- The self-Gram matrix $\Phi^* \Phi$ is symmetric. -/
theorem isSymm_outerProd_self (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    (outerProd Φ Φ).IsSymm :=
  transpose_outerProd Φ Φ

/-- Trace pairing identity $\langle \Phi, \Psi \rangle_{E^K} = \mathrm{tr}(\Phi^* \Psi)$. -/
theorem inner_eq_trace_outerProd (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    ⟪Φ, Ψ⟫_ℝ = (outerProd Φ Ψ).trace := by
  simp only [PiLp.inner_apply, Matrix.trace, Matrix.diag_apply, outerProd_apply]

/-- Squared norm trace identity $\|\Phi\|_{E^K}^2 = \mathrm{tr}(\Phi^* \Phi)$. -/
theorem norm_sq_eq_trace_outerProd (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    ‖Φ‖ ^ 2 = (outerProd Φ Φ).trace := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_trace_outerProd]

/-- Frobenius norm of $\Phi^* \Psi$ is bounded by $\|\Phi\| \, \|\Psi\|$. -/
theorem norm_outerProd_le (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    ‖outerProd Φ Ψ‖ ≤ ‖Φ‖ * ‖Ψ‖ := by
  have hsq : ‖outerProd Φ Ψ‖ ^ 2 ≤ (‖Φ‖ * ‖Ψ‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    have hterm : ∑ i : Fin K, ∑ j : Fin K, outerProd Φ Ψ i j * outerProd Φ Ψ i j ≤
        (∑ i : Fin K, ‖Φ i‖ ^ 2) * (∑ j : Fin K, ‖Ψ j‖ ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [outerProd_apply, ← sq]
      have hcs := abs_real_inner_le_norm (Φ i) (Ψ j)
      calc ⟪Φ i, Ψ j⟫_ℝ ^ 2 ≤ |⟪Φ i, Ψ j⟫_ℝ| ^ 2 := sq_abs _ |>.ge
        _ ≤ (‖Φ i‖ * ‖Ψ j‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
        _ = ‖Φ i‖ ^ 2 * ‖Ψ j‖ ^ 2 := mul_pow _ _ 2
    simpa only [PiLp.norm_sq_eq_of_L2, mul_pow] using hterm
  exact le_of_sq_le_sq hsq (by positivity)

/-- Right multiplication $\Phi A$ of a column quasimatrix $\Phi \in E^K$ by a $K \times K$ real
matrix $A$, with columns $(\Phi A)_k = \sum_j A_{j k} \Phi_j$. -/
def rightMatMul (Φ : PiLp 2 (fun _ : Fin K ↦ E)) (A : Matrix (Fin K) (Fin K) ℝ) :
    PiLp 2 (fun _ : Fin K ↦ E) :=
  WithLp.toLp 2 (fun k ↦ ∑ j : Fin K, A j k • Φ j)

/-- Definitional expansion of `HilbertStiefel.rightMatMul`. -/
theorem rightMatMul_def (Φ : PiLp 2 (fun _ : Fin K ↦ E)) (A : Matrix (Fin K) (Fin K) ℝ) :
    rightMatMul Φ A = WithLp.toLp 2 (fun k ↦ ∑ j : Fin K, A j k • Φ j) := rfl

@[simp, grind =]
theorem rightMatMul_apply (Φ : PiLp 2 (fun _ : Fin K ↦ E)) (A : Matrix (Fin K) (Fin K) ℝ)
    (k : Fin K) :
    rightMatMul Φ A k = ∑ j : Fin K, A j k • Φ j := by
  simp [rightMatMul]

@[simp]
theorem rightMatMul_one (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    rightMatMul Φ (1 : Matrix (Fin K) (Fin K) ℝ) = Φ := by
  ext k
  simp [Matrix.one_apply]

@[simp]
theorem rightMatMul_zero (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    rightMatMul Φ (0 : Matrix (Fin K) (Fin K) ℝ) = 0 := by
  ext k
  simp

@[simp]
theorem zero_rightMatMul (A : Matrix (Fin K) (Fin K) ℝ) :
    rightMatMul (0 : PiLp 2 (fun _ : Fin K ↦ E)) A = 0 := by
  ext k
  simp

/-- Left additivity of `HilbertStiefel.rightMatMul`. -/
theorem rightMatMul_add_left (Φ₁ Φ₂ : PiLp 2 (fun _ : Fin K ↦ E))
    (A : Matrix (Fin K) (Fin K) ℝ) :
    rightMatMul (Φ₁ + Φ₂) A = rightMatMul Φ₁ A + rightMatMul Φ₂ A := by
  ext k
  simp [smul_add, Finset.sum_add_distrib]

/-- Right additivity of `HilbertStiefel.rightMatMul`. -/
theorem rightMatMul_add_right (Φ : PiLp 2 (fun _ : Fin K ↦ E))
    (A B : Matrix (Fin K) (Fin K) ℝ) :
    rightMatMul Φ (A + B) = rightMatMul Φ A + rightMatMul Φ B := by
  ext k
  simp [add_smul, Finset.sum_add_distrib]

@[simp]
theorem rightMatMul_neg_left (Φ : PiLp 2 (fun _ : Fin K ↦ E))
    (A : Matrix (Fin K) (Fin K) ℝ) :
    rightMatMul (-Φ) A = -rightMatMul Φ A := by
  ext k
  simp

@[simp]
theorem rightMatMul_neg_right (Φ : PiLp 2 (fun _ : Fin K ↦ E))
    (A : Matrix (Fin K) (Fin K) ℝ) :
    rightMatMul Φ (-A) = -rightMatMul Φ A := by
  ext k
  simp

@[simp]
theorem rightMatMul_smul_left (c : ℝ) (Φ : PiLp 2 (fun _ : Fin K ↦ E))
    (A : Matrix (Fin K) (Fin K) ℝ) :
    rightMatMul (c • Φ) A = c • rightMatMul Φ A := by
  ext k
  simp [smul_comm c, Finset.smul_sum]

@[simp]
theorem rightMatMul_smul_right (c : ℝ) (Φ : PiLp 2 (fun _ : Fin K ↦ E))
    (A : Matrix (Fin K) (Fin K) ℝ) :
    rightMatMul Φ (c • A) = c • rightMatMul Φ A := by
  ext k
  simp [mul_smul, Finset.smul_sum]

/-- Associativity $(\Phi A) B = \Phi (A B)$ of right matrix multiplication. -/
theorem rightMatMul_mul (Φ : PiLp 2 (fun _ : Fin K ↦ E))
    (A B : Matrix (Fin K) (Fin K) ℝ) :
    rightMatMul (rightMatMul Φ A) B = rightMatMul Φ (A * B) := by
  ext k
  simp only [rightMatMul_apply, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [smul_smul, mul_comm]

@[simp]
theorem outerProd_rightMatMul_right (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E))
    (A : Matrix (Fin K) (Fin K) ℝ) :
    outerProd Φ (rightMatMul Ψ A) = outerProd Φ Ψ * A := by
  ext i k
  simp only [outerProd_apply, rightMatMul_apply, inner_sum, inner_smul_right,
    Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

@[simp]
theorem outerProd_rightMatMul_left (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E))
    (A : Matrix (Fin K) (Fin K) ℝ) :
    outerProd (rightMatMul Φ A) Ψ = Aᵀ * outerProd Φ Ψ := by
  ext i k
  simp only [outerProd_apply, rightMatMul_apply, sum_inner, inner_smul_left,
    conj_trivial, Matrix.mul_apply, Matrix.transpose_apply]

/-- Norm bound $\| \Phi A \|_{E^K} \le \|\Phi\|_{E^K} \|A\|_F$. -/
theorem norm_rightMatMul_le (Φ : PiLp 2 (fun _ : Fin K ↦ E))
    (A : Matrix (Fin K) (Fin K) ℝ) :
    ‖rightMatMul Φ A‖ ≤ ‖Φ‖ * ‖A‖ := by
  have hsq : ‖rightMatMul Φ A‖ ^ 2 ≤ (‖Φ‖ * ‖A‖) ^ 2 := by
    rw [norm_sq_eq_trace_outerProd, outerProd_rightMatMul_left, outerProd_rightMatMul_right]
    have htrace : (Aᵀ * outerProd Φ Φ * A).trace = ⟪outerProd Φ Φ, A * Aᵀ⟫_ℝ := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, transpose_outerProd,
        Matrix.trace_mul_comm (Aᵀ * outerProd Φ Φ) A]
      conv_lhs => rw [← Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm (A * Aᵀ) (outerProd Φ Φ)]
    rw [← Matrix.mul_assoc, htrace]
    have hcs := abs_real_inner_le_norm (outerProd Φ Φ) (A * Aᵀ)
    have h1 : ‖outerProd Φ Φ‖ ≤ ‖Φ‖ ^ 2 := by
      simpa only [sq] using norm_outerProd_le Φ Φ
    have h2 : ‖A * Aᵀ‖ ≤ ‖A‖ ^ 2 := by
      calc ‖A * Aᵀ‖ ≤ ‖A‖ * ‖Aᵀ‖ := Matrix.frobenius_norm_mul A Aᵀ
        _ = ‖A‖ ^ 2 := by rw [Matrix.frobenius_norm_transpose, sq]
    calc ⟪outerProd Φ Φ, A * Aᵀ⟫_ℝ
        ≤ |⟪outerProd Φ Φ, A * Aᵀ⟫_ℝ| := le_abs_self _
      _ ≤ ‖outerProd Φ Φ‖ * ‖A * Aᵀ‖ := hcs
      _ ≤ ‖Φ‖ ^ 2 * ‖A‖ ^ 2 := mul_le_mul h1 h2 (norm_nonneg _) (sq_nonneg _)
      _ = (‖Φ‖ * ‖A‖) ^ 2 := (mul_pow _ _ 2).symm
  exact le_of_sq_le_sq hsq (by positivity)

variable (E) (K) in
/-- `HilbertStiefel.outerProd` as a continuous bilinear map. -/
noncomputable def outerProdBL :
    PiLp 2 (fun _ : Fin K ↦ E) →L[ℝ] PiLp 2 (fun _ : Fin K ↦ E) →L[ℝ]
      Matrix (Fin K) (Fin K) ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun Φ ↦
        { toFun := outerProd Φ
          map_add' := outerProd_add_right Φ
          map_smul' := fun c Ψ ↦ outerProd_smul_right c Φ Ψ }
      map_add' := fun Φ₁ Φ₂ ↦ by ext Ψ i j; simp [inner_add_left]
      map_smul' := fun c Φ ↦ by ext Ψ i j; simp [real_inner_smul_left] }
    1 (fun Φ Ψ ↦ by rw [one_mul]; exact norm_outerProd_le Φ Ψ)

@[simp, grind =]
theorem outerProdBL_apply (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    outerProdBL E K Φ Ψ = outerProd Φ Ψ := rfl

variable (E) (K) in
/-- `HilbertStiefel.rightMatMul` as a continuous bilinear map. -/
noncomputable def rightMatMulBL :
    PiLp 2 (fun _ : Fin K ↦ E) →L[ℝ] Matrix (Fin K) (Fin K) ℝ →L[ℝ]
      PiLp 2 (fun _ : Fin K ↦ E) :=
  LinearMap.mkContinuous₂
    { toFun := fun Φ ↦
        { toFun := rightMatMul Φ
          map_add' := rightMatMul_add_right Φ
          map_smul' := fun c A ↦ rightMatMul_smul_right c Φ A }
      map_add' := fun Φ₁ Φ₂ ↦ by ext A k; simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun c Φ ↦ by ext A k; simp [smul_comm c, Finset.smul_sum] }
    1 (fun Φ A ↦ by rw [one_mul]; exact norm_rightMatMul_le Φ A)

@[simp, grind =]
theorem rightMatMulBL_apply (Φ : PiLp 2 (fun _ : Fin K ↦ E))
    (A : Matrix (Fin K) (Fin K) ℝ) :
    rightMatMulBL E K Φ A = rightMatMul Φ A := rfl

/-- Joint $C^\infty$ smoothness of `HilbertStiefel.outerProd`. -/
theorem contDiff_outerProd {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : PiLp 2 (fun _ : Fin K ↦ E) × PiLp 2 (fun _ : Fin K ↦ E) ↦
      outerProd p.1 p.2) := by
  change ContDiff ℝ n (fun p : PiLp 2 (fun _ : Fin K ↦ E) × PiLp 2 (fun _ : Fin K ↦ E) ↦
    outerProdBL E K p.1 p.2)
  exact (outerProdBL E K).isBoundedBilinearMap.contDiff

/-- Joint $C^\infty$ smoothness of `HilbertStiefel.rightMatMul`. -/
theorem contDiff_rightMatMul {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : PiLp 2 (fun _ : Fin K ↦ E) × Matrix (Fin K) (Fin K) ℝ ↦
      rightMatMul p.1 p.2) := by
  change ContDiff ℝ n (fun p : PiLp 2 (fun _ : Fin K ↦ E) × Matrix (Fin K) (Fin K) ℝ ↦
    rightMatMulBL E K p.1 p.2)
  exact (rightMatMulBL E K).isBoundedBilinearMap.contDiff

end QuasimatrixOperations

/-! ### 2. The Hilbert–Stiefel Manifold, Tangent Space, Normal Space, and Projection -/

section StiefelManifoldAndProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}

variable (E) (K) in
/-- The $K$-frame Hilbert–Stiefel manifold
$S_K(E) = \{\Phi \in E^K \mid \Phi^* \Phi = I_K\}$. -/
def stiefelSet :
    Set (PiLp 2 (fun _ : Fin K ↦ E)) :=
  {Φ | outerProd Φ Φ = 1}

@[simp, grind =]
theorem mem_stiefelSet_iff {Φ : PiLp 2 (fun _ : Fin K ↦ E)} :
    Φ ∈ stiefelSet E K ↔ outerProd Φ Φ = 1 := Iff.rfl

/-- Characterization of $S_K(E)$ via column orthonormality. -/
theorem mem_stiefelSet_iff_orthonormal (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    Φ ∈ stiefelSet E K ↔ Orthonormal ℝ (⇑Φ) := by
  rw [mem_stiefelSet_iff, orthonormal_iff_ite]
  constructor
  · intro h i j
    have hij := congrFun (congrFun h i) j
    simpa only [outerProd_apply, Matrix.one_apply, real_inner_comm] using hij
  · intro h
    ext i j
    simpa only [outerProd_apply, Matrix.one_apply, real_inner_comm] using h i j

/-- $S_K(E)$ is a closed subset of $E^K$. -/
theorem isClosed_stiefelSet :
    IsClosed (stiefelSet E K) := by
  have hcont : Continuous (fun Φ : PiLp 2 (fun _ : Fin K ↦ E) ↦ outerProd Φ Φ) :=
    (contDiff_outerProd (E := E) (K := K) (n := 0)).continuous.comp
      (continuous_id.prodMk continuous_id)
  have hpre : stiefelSet E K = (fun Φ : PiLp 2 (fun _ : Fin K ↦ E) ↦ outerProd Φ Φ) ⁻¹' {1} :=
    rfl
  rw [hpre]
  exact isClosed_singleton.preimage hcont

/-- Every element $\Phi \in S_K(E)$ has Hilbert norm $\sqrt{K}$. -/
theorem norm_of_mem_stiefelSet {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) :
    ‖Φ‖ = Real.sqrt K := by
  have hsq : ‖Φ‖ ^ 2 = K := by
    rw [norm_sq_eq_trace_outerProd, mem_stiefelSet_iff.mp hΦ, Matrix.trace_one,
      Fintype.card_fin]
  rw [← Real.sqrt_sq (norm_nonneg Φ), hsq]

/-- For $\Phi \in S_K(E)$, $\Phi^*(\Phi M) = M$. -/
theorem outerProd_self_rightMatMul {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (M : Matrix (Fin K) (Fin K) ℝ) :
    outerProd Φ (rightMatMul Φ M) = M := by
  rw [outerProd_rightMatMul_right, mem_stiefelSet_iff.mp hΦ, Matrix.one_mul]

/-- When $\Phi \in S_K(E)$, left multiplication by $\Phi$ is an isometry from
$\mathbb{R}^{K \times K}$ (with Frobenius norm) into $E^K$. -/
theorem norm_rightMatMul_eq_frobenius_of_mem {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (M : Matrix (Fin K) (Fin K) ℝ) :
    ‖rightMatMul Φ M‖ = ‖M‖ := by
  have hsq : ‖rightMatMul Φ M‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [norm_sq_eq_trace_outerProd, outerProd_rightMatMul_left, outerProd_rightMatMul_right,
      mem_stiefelSet_iff.mp hΦ, Matrix.one_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, real_inner_self_eq_norm_sq]
  exact eq_of_sq_eq_sq_nonneg hsq (norm_nonneg _) (norm_nonneg _)

/-- Injectivity of $\Phi \cdot (-)$ when $\Phi \in S_K(E)$. -/
theorem rightMatMul_eq_zero_iff {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (M : Matrix (Fin K) (Fin K) ℝ) :
    rightMatMul Φ M = 0 ↔ M = 0 := by
  rw [← norm_eq_zero, norm_rightMatMul_eq_frobenius_of_mem hΦ, norm_eq_zero]

/-- Right multiplication by an orthogonal $K \times K$ matrix preserves $S_K(E)$. -/
theorem rightMatMul_mem_stiefelSet {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) {Q : Matrix (Fin K) (Fin K) ℝ} (hQ : Qᵀ * Q = 1) :
    rightMatMul Φ Q ∈ stiefelSet E K := by
  rw [mem_stiefelSet_iff, outerProd_rightMatMul_left, outerProd_rightMatMul_right,
    mem_stiefelSet_iff.mp hΦ, Matrix.one_mul, hQ]

variable (E) (K) in
/-- The tangent space $T_\Phi S_K(E) = \{\Psi \in E^K \mid \Psi^* \Phi + \Phi^* \Psi = 0\}$
of the Hilbert–Stiefel manifold at $\Phi$. -/
def tangentSubmodule (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    Submodule ℝ (PiLp 2 (fun _ : Fin K ↦ E)) where
  carrier := {Ψ | outerProd Ψ Φ = -outerProd Φ Ψ}
  zero_mem' := by simp
  add_mem' {Ψ₁ Ψ₂} h₁ h₂ := by
    change outerProd (Ψ₁ + Ψ₂) Φ = -outerProd Φ (Ψ₁ + Ψ₂)
    rw [outerProd_add_left, outerProd_add_right, h₁, h₂, neg_add]
  smul_mem' c {Ψ} h := by
    change outerProd (c • Ψ) Φ = -outerProd Φ (c • Ψ)
    rw [outerProd_smul_left, outerProd_smul_right, h, smul_neg]

@[simp, grind =]
theorem mem_tangentSubmodule_iff {Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)} :
    Ψ ∈ tangentSubmodule E K Φ ↔ outerProd Ψ Φ = -outerProd Φ Ψ := Iff.rfl

/-- Characterization of $T_\Phi S_K(E)$ via skew-symmetry of $\Phi^* \Psi$. -/
theorem mem_tangentSubmodule_iff_transpose_eq_neg (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    Ψ ∈ tangentSubmodule E K Φ ↔ (outerProd Φ Ψ)ᵀ = -outerProd Φ Ψ := by
  rw [mem_tangentSubmodule_iff, transpose_outerProd]

/-- Characterization of $T_\Phi S_K(E)$ via vanishing of $\mathrm{sym}(\Phi^* \Psi)$. -/
theorem mem_tangentSubmodule_iff_symPart_eq_zero (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    Ψ ∈ tangentSubmodule E K Φ ↔ Matrix.symPart (outerProd Φ Ψ) = 0 := by
  rw [Matrix.symPart_eq_zero_iff, mem_tangentSubmodule_iff_transpose_eq_neg]

/-- Continuity of $\Psi \mapsto \mathrm{sym}(\Phi^* \Psi)$. -/
theorem continuous_symPart_outerProd (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    Continuous (fun Ψ : PiLp 2 (fun _ : Fin K ↦ E) ↦ Matrix.symPart (outerProd Φ Ψ)) := by
  have h1 : Continuous (fun Ψ : PiLp 2 (fun _ : Fin K ↦ E) ↦ outerProd Φ Ψ) :=
    (outerProdBL E K Φ).continuous
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hij : Continuous (fun Ψ : PiLp 2 (fun _ : Fin K ↦ E) ↦ outerProd Φ Ψ i j) :=
    (continuous_apply_apply i j).comp h1
  have hji : Continuous (fun Ψ : PiLp 2 (fun _ : Fin K ↦ E) ↦ outerProd Φ Ψ j i) :=
    (continuous_apply_apply j i).comp h1
  change Continuous fun Ψ : PiLp 2 (fun _ : Fin K ↦ E) ↦
    (2 : ℝ)⁻¹ * (outerProd Φ Ψ i j + outerProd Φ Ψ j i)
  exact continuous_const.mul (hij.add hji)

/-- Every tangent space $T_\Phi S_K(E)$ is a closed subspace of $E^K$. -/
theorem isClosed_tangentSubmodule (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    IsClosed (tangentSubmodule E K Φ : Set (PiLp 2 (fun _ : Fin K ↦ E))) := by
  have hset : (tangentSubmodule E K Φ : Set (PiLp 2 (fun _ : Fin K ↦ E))) =
      {Ψ | Matrix.symPart (outerProd Φ Ψ) = 0} := by
    ext Ψ
    exact mem_tangentSubmodule_iff_symPart_eq_zero Φ Ψ
  rw [hset]
  exact isClosed_singleton.preimage (continuous_symPart_outerProd Φ)

variable (E) (K) in
/-- The normal space $N_\Phi S_K(E) = \{\Phi M \mid M \in \mathbb{R}^{K \times K},\ M^\top = M\}$
at $\Phi \in E^K$. -/
def normalSubmodule (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    Submodule ℝ (PiLp 2 (fun _ : Fin K ↦ E)) where
  carrier := {Ψ | ∃ M : Matrix (Fin K) (Fin K) ℝ, M.IsSymm ∧ Ψ = rightMatMul Φ M}
  zero_mem' := ⟨0, Matrix.isSymm_zero, (rightMatMul_zero Φ).symm⟩
  add_mem' := by
    rintro _ _ ⟨M₁, hM₁, rfl⟩ ⟨M₂, hM₂, rfl⟩
    exact ⟨M₁ + M₂, hM₁.add hM₂, (rightMatMul_add_right Φ M₁ M₂).symm⟩
  smul_mem' := by
    rintro c _ ⟨M, hM, rfl⟩
    exact ⟨c • M, hM.smul c, (rightMatMul_smul_right c Φ M).symm⟩

@[simp, grind =]
theorem mem_normalSubmodule_iff {Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)} :
    Ψ ∈ normalSubmodule E K Φ ↔
      ∃ M : Matrix (Fin K) (Fin K) ℝ, M.IsSymm ∧ Ψ = rightMatMul Φ M := Iff.rfl

/-- Every normal vector $\Phi M$ ($M^\top = M$) is orthogonal to every tangent vector in
$T_\Phi S_K(E)$. -/
theorem inner_eq_zero_of_mem_normalSubmodule_of_mem_tangentSubmodule
    {Φ Γ Ψ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΓ : Γ ∈ normalSubmodule E K Φ) (hΨ : Ψ ∈ tangentSubmodule E K Φ) :
    ⟪Γ, Ψ⟫_ℝ = 0 := by
  rcases hΓ with ⟨M, hM, rfl⟩
  rw [inner_eq_trace_outerProd, outerProd_rightMatMul_left, hM.eq]
  exact Matrix.trace_mul_eq_zero_of_isSymm_of_transpose_eq_neg hM
    ((mem_tangentSubmodule_iff_transpose_eq_neg Φ Ψ).mp hΨ)

/-- The continuous linear projection $P_\Phi(\Psi) = \Psi - \Phi\,\mathrm{sym}(\Phi^* \Psi)$ onto
the tangent space $T_\Phi S_K(E)$. -/
noncomputable def tangentProjCLM (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    PiLp 2 (fun _ : Fin K ↦ E) →L[ℝ] PiLp 2 (fun _ : Fin K ↦ E) where
  toFun Ψ := Ψ - rightMatMul Φ (Matrix.symPart (outerProd Φ Ψ))
  map_add' Ψ₁ Ψ₂ := by
    simp only [outerProd_add_right, Matrix.symPart_add, rightMatMul_add_right]
    abel
  map_smul' c Ψ := by
    simp only [outerProd_smul_right, Matrix.symPart_smul, rightMatMul_smul_right, RingHom.id_apply]
    module
  cont := continuous_id.sub ((rightMatMulBL E K Φ).continuous.comp (continuous_symPart_outerProd Φ))

/-- Definitional expansion of `HilbertStiefel.tangentProjCLM`. -/
theorem tangentProjCLM_def (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    tangentProjCLM Φ Ψ = Ψ - rightMatMul Φ (Matrix.symPart (outerProd Φ Ψ)) := rfl

@[simp, grind =]
theorem tangentProjCLM_apply (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    tangentProjCLM Φ Ψ = Ψ - rightMatMul Φ (Matrix.symPart (outerProd Φ Ψ)) := rfl

/-- The residual $\Psi - P_\Phi(\Psi) = \Phi\,\mathrm{sym}(\Phi^* \Psi)$ belongs to the normal
space $N_\Phi S_K(E)$. -/
theorem sub_tangentProjCLM_mem_normalSubmodule (Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    Ψ - tangentProjCLM Φ Ψ ∈ normalSubmodule E K Φ := by
  refine ⟨Matrix.symPart (outerProd Φ Ψ), Matrix.isSymm_symPart _, ?_⟩
  rw [tangentProjCLM_apply, sub_sub_cancel]

/-- For $\Phi \in S_K(E)$, $P_\Phi(\Psi) \in T_\Phi S_K(E)$ for every $\Psi \in E^K$. -/
theorem tangentProjCLM_mem {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    tangentProjCLM Φ Ψ ∈ tangentSubmodule E K Φ := by
  simp only [mem_tangentSubmodule_iff, tangentProjCLM_apply, outerProd_sub_left,
    outerProd_sub_right, outerProd_rightMatMul_left, outerProd_rightMatMul_right,
    mem_stiefelSet_iff.mp hΦ, Matrix.one_mul, Matrix.mul_one, Matrix.transpose_symPart]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.symPart_apply, outerProd_apply,
    real_inner_comm (Φ j) (Ψ i)]
  ring

/-- For $\Phi \in S_K(E)$, $P_\Phi$ fixes every element of $T_\Phi S_K(E)$. -/
theorem tangentProjCLM_eq_self_of_mem {Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΨ : Ψ ∈ tangentSubmodule E K Φ) :
    tangentProjCLM Φ Ψ = Ψ := by
  rw [tangentProjCLM_apply, (mem_tangentSubmodule_iff_symPart_eq_zero Φ Ψ).mp hΨ,
    rightMatMul_zero, sub_zero]

/-- For $\Phi \in S_K(E)$, $P_\Phi$ is idempotent: $P_\Phi \circ P_\Phi = P_\Phi$. -/
theorem tangentProjCLM_comp_self {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) :
    tangentProjCLM Φ ∘L tangentProjCLM Φ = tangentProjCLM Φ := by
  ext1 Ψ
  exact tangentProjCLM_eq_self_of_mem (tangentProjCLM_mem hΦ Ψ)

/-- For $\Phi \in S_K(E)$, $P_\Phi(\Phi) = 0$. -/
theorem tangentProjCLM_self_of_mem {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) :
    tangentProjCLM Φ Φ = 0 := by
  rw [tangentProjCLM_apply, mem_stiefelSet_iff.mp hΦ,
    (Matrix.symPart_eq_self_iff 1).mpr Matrix.isSymm_one, rightMatMul_one, sub_self]

/-- For $\Phi \in S_K(E)$, $P_\Phi$ is self-adjoint (symmetric) on $E^K$. -/
theorem tangentProjCLM_isSymmetric {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) :
    (tangentProjCLM Φ : PiLp 2 (fun _ : Fin K ↦ E) →ₗ[ℝ]
      PiLp 2 (fun _ : Fin K ↦ E)).IsSymmetric := by
  intro Ψ Γ
  have h1 : ⟪tangentProjCLM Φ Ψ, Γ - tangentProjCLM Φ Γ⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_eq_zero_of_mem_normalSubmodule_of_mem_tangentSubmodule (Φ := Φ)
      (sub_tangentProjCLM_mem_normalSubmodule Φ Γ) (tangentProjCLM_mem hΦ Ψ)
  have h2 : ⟪Ψ - tangentProjCLM Φ Ψ, tangentProjCLM Φ Γ⟫_ℝ = 0 :=
    inner_eq_zero_of_mem_normalSubmodule_of_mem_tangentSubmodule (Φ := Φ)
      (sub_tangentProjCLM_mem_normalSubmodule Φ Ψ) (tangentProjCLM_mem hΦ Γ)
  have e1 : ⟪tangentProjCLM Φ Ψ, Γ⟫_ℝ = ⟪tangentProjCLM Φ Ψ, tangentProjCLM Φ Γ⟫_ℝ := by
    rw [← sub_eq_zero, ← inner_sub_right, h1]
  have e2 : ⟪Ψ, tangentProjCLM Φ Γ⟫_ℝ = ⟪tangentProjCLM Φ Ψ, tangentProjCLM Φ Γ⟫_ℝ := by
    rw [← sub_eq_zero, ← inner_sub_left, h2]
  exact e1.trans e2.symm

instance instHasOrthogonalProjectionTangentSubmodule [CompleteSpace E]
    (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    (tangentSubmodule E K Φ).HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ (PiLp 2 (fun _ : Fin K ↦ E)) _ _ _
    (tangentSubmodule E K Φ) (isClosed_tangentSubmodule Φ).isComplete.completeSpace_coe

/-- For $\Phi \in S_K(E)$ with $[CompleteSpace E]$, `tangentProjCLM Φ` equals Mathlib's
canonical orthogonal projection onto `tangentSubmodule E K Φ`. -/
theorem tangentProjCLM_eq_starProjection [CompleteSpace E] {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) :
    tangentProjCLM Φ = (tangentSubmodule E K Φ).starProjection := by
  ext1 Ψ
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (tangentProjCLM_mem hΦ Ψ) ?_).symm
  intro Γ hΓ
  have h0 : ⟪rightMatMul Φ (Matrix.symPart (outerProd Φ Ψ)), Γ⟫_ℝ = 0 :=
    inner_eq_zero_of_mem_normalSubmodule_of_mem_tangentSubmodule (Φ := Φ)
      ⟨Matrix.symPart (outerProd Φ Ψ), Matrix.isSymm_symPart _, rfl⟩ hΓ
  simpa only [tangentProjCLM_apply, sub_sub_cancel] using h0

/-- For $\Phi \in S_K(E)$, $(T_\Phi S_K(E))^\perp = N_\Phi S_K(E)$. -/
theorem orthogonal_tangentSubmodule {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) :
    (tangentSubmodule E K Φ)ᗮ = normalSubmodule E K Φ := by
  ext Ψ
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    have hP : ⟪tangentProjCLM Φ Ψ, Ψ⟫_ℝ = 0 := h _ (tangentProjCLM_mem hΦ Ψ)
    have hres : ⟪tangentProjCLM Φ Ψ, Ψ - tangentProjCLM Φ Ψ⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact inner_eq_zero_of_mem_normalSubmodule_of_mem_tangentSubmodule (Φ := Φ)
        (sub_tangentProjCLM_mem_normalSubmodule Φ Ψ) (tangentProjCLM_mem hΦ Ψ)
    have hself : ⟪tangentProjCLM Φ Ψ, tangentProjCLM Φ Ψ⟫_ℝ = 0 := by
      have hsub := inner_sub_right (𝕜 := ℝ) (tangentProjCLM Φ Ψ) Ψ (tangentProjCLM Φ Ψ)
      rw [hP, hres, zero_sub, eq_comm, neg_eq_zero] at hsub
      exact hsub
    have hnorm : ‖tangentProjCLM Φ Ψ‖ ^ 2 = 0 :=
      (real_inner_self_eq_norm_sq _).symm.trans hself
    have hzero : tangentProjCLM Φ Ψ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    have heq : Ψ = Ψ - tangentProjCLM Φ Ψ := by rw [hzero, sub_zero]
    rw [heq]
    exact sub_tangentProjCLM_mem_normalSubmodule Φ Ψ
  · intro hΨ Γ hΓ
    rw [real_inner_comm]
    exact inner_eq_zero_of_mem_normalSubmodule_of_mem_tangentSubmodule (Φ := Φ) hΨ hΓ

/-- Exact Pythagorean splitting
$\|\Psi\|_{E^K}^2 = \|P_\Phi(\Psi)\|_{E^K}^2 + \|\mathrm{sym}(\Phi^* \Psi)\|_F^2$
for $\Phi \in S_K(E)$. -/
theorem norm_sq_eq_norm_sq_tangentProjCLM_add {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    ‖Ψ‖ ^ 2 = ‖tangentProjCLM Φ Ψ‖ ^ 2 + ‖Matrix.symPart (outerProd Φ Ψ)‖ ^ 2 := by
  have horth : ⟪tangentProjCLM Φ Ψ, rightMatMul Φ (Matrix.symPart (outerProd Φ Ψ))⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_eq_zero_of_mem_normalSubmodule_of_mem_tangentSubmodule (Φ := Φ)
      ⟨Matrix.symPart (outerProd Φ Ψ), Matrix.isSymm_symPart _, rfl⟩ (tangentProjCLM_mem hΦ Ψ)
  have hsum : Ψ = tangentProjCLM Φ Ψ + rightMatMul Φ (Matrix.symPart (outerProd Φ Ψ)) := by
    rw [tangentProjCLM_apply, sub_add_cancel]
  conv_lhs => rw [hsum]
  rw [norm_add_sq_real, horth, norm_rightMatMul_eq_frobenius_of_mem hΦ]
  ring

/-- Non-expansivity of the tangent projection: $\|P_\Phi(\Psi)\|_{E^K} \le \|\Psi\|_{E^K}$ for
$\Phi \in S_K(E)$. -/
theorem norm_tangentProjCLM_le {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (Ψ : PiLp 2 (fun _ : Fin K ↦ E)) :
    ‖tangentProjCLM Φ Ψ‖ ≤ ‖Ψ‖ := by
  have hsq : ‖tangentProjCLM Φ Ψ‖ ^ 2 ≤ ‖Ψ‖ ^ 2 := by
    linarith [norm_sq_eq_norm_sq_tangentProjCLM_add hΦ Ψ,
      sq_nonneg ‖Matrix.symPart (outerProd Φ Ψ)‖]
  exact le_of_sq_le_sq hsq (norm_nonneg Ψ)

/-- Exact secant-to-normal identity: for any $\Phi, \Upsilon \in S_K(E)$,
$\mathrm{sym}(\Phi^* (\Upsilon - \Phi)) = -\frac{1}{2} (\Upsilon - \Phi)^* (\Upsilon - \Phi)$. -/
theorem symPart_outerProd_sub_of_mem {Φ Υ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (hΥ : Υ ∈ stiefelSet E K) :
    Matrix.symPart (outerProd Φ (Υ - Φ)) =
      -(2⁻¹ : ℝ) • outerProd (Υ - Φ) (Υ - Φ) := by
  rw [outerProd_sub_left, outerProd_sub_right, outerProd_sub_right,
    mem_stiefelSet_iff.mp hΦ, mem_stiefelSet_iff.mp hΥ]
  ext i j
  simp only [Matrix.symPart_apply, Matrix.sub_apply, Matrix.one_apply, outerProd_apply,
    Matrix.smul_apply, smul_eq_mul, real_inner_comm (Φ j) (Υ i)]
  by_cases hij : i = j
  · subst hij; simp; ring
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]
    ring

/-- Exact quadratic bound on the normal residual of a secant vector between two points of
$S_K(E)$: for all $\Phi, \Upsilon \in S_K(E)$,
$\|(\Upsilon - \Phi) - P_\Phi(\Upsilon - \Phi)\|_{E^K} \le
\frac{1}{2} \|\Upsilon - \Phi\|_{E^K}^2$. -/
theorem norm_sub_tangentProjCLM_sub {Φ Υ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (hΥ : Υ ∈ stiefelSet E K) :
    ‖(Υ - Φ) - tangentProjCLM Φ (Υ - Φ)‖ ≤ 2⁻¹ * ‖Υ - Φ‖ ^ 2 := by
  rw [tangentProjCLM_apply, sub_sub_cancel, symPart_outerProd_sub_of_mem hΦ hΥ,
    neg_smul, rightMatMul_neg_right, norm_neg, rightMatMul_smul_right, norm_smul,
    Real.norm_of_nonneg (by norm_num), norm_rightMatMul_eq_frobenius_of_mem hΦ]
  have h := norm_outerProd_le (Υ - Φ) (Υ - Φ)
  rw [← sq] at h
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- For any $\Phi \in S_K(E)$ and any $\eta \in T_\Phi S_K(E)$ (without any smallness bound on
$\|\eta\|$), $(\Phi + \eta)^* (\Phi + \eta) = I_K + \eta^* \eta$, so the columns of
$\Phi + \eta$ are linearly independent. -/
theorem linearIndependent_add_of_mem_tangentSubmodule {Φ η : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (hη : η ∈ tangentSubmodule E K Φ) :
    LinearIndependent ℝ (⇑(Φ + η)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcomb : ∑ j : Fin K, c j • Φ j + ∑ j : Fin K, c j • η j = 0 := by
    simpa only [PiLp.add_apply, smul_add, Finset.sum_add_distrib] using hc
  have horth : ⟪∑ j : Fin K, c j • Φ j, ∑ j : Fin K, c j • η j⟫_ℝ = 0 := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
    simp_rw [Finset.mul_sum]
    have hskew : ∀ i j : Fin K, ⟪Φ j, η i⟫_ℝ = -⟪Φ i, η j⟫_ℝ := fun i j ↦ by
      have hij := congrFun (congrFun ((mem_tangentSubmodule_iff).mp hη) i) j
      simpa only [outerProd_apply, Matrix.neg_apply, real_inner_comm (η i) (Φ j)] using hij
    have hsum_neg : (∑ i : Fin K, ∑ j : Fin K, c i * (c j * ⟪Φ j, η i⟫_ℝ)) =
        -(∑ i : Fin K, ∑ j : Fin K, c i * (c j * ⟪Φ j, η i⟫_ℝ)) := by
      conv_lhs =>
        arg 2; ext i; arg 2; ext j
        rw [hskew i j]
      rw [Finset.sum_comm]
      simp only [mul_neg, Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_left_comm (c j) (c i)]
    linarith
  have hzero : ‖∑ j : Fin K, c j • Φ j‖ ^ 2 + ‖∑ j : Fin K, c j • η j‖ ^ 2 = 0 := by
    calc ‖∑ j : Fin K, c j • Φ j‖ ^ 2 + ‖∑ j : Fin K, c j • η j‖ ^ 2
        = ‖∑ j : Fin K, c j • Φ j + ∑ j : Fin K, c j • η j‖ ^ 2 := by
          rw [norm_add_sq_real, horth]; ring
      _ = 0 := by rw [hcomb, norm_zero, sq, zero_mul]
  have hΦzero : ∑ j : Fin K, c j • Φ j = 0 := by
    have : ‖∑ j : Fin K, c j • Φ j‖ ^ 2 ≤ 0 := by linarith [sq_nonneg ‖∑ j : Fin K, c j • η j‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _)))
  exact (Fintype.linearIndependent_iff.mp
    ((mem_stiefelSet_iff_orthonormal Φ).mp hΦ).linearIndependent) c hΦzero

end StiefelManifoldAndProjection

/-! ### 3. Embedded Hilbert Submanifold Structure and Canonical Tangent Space -/

section SubmanifoldStructure

/-- A subset $M$ of a real inner product space $H$ is a smooth ($C^\infty$) embedded Hilbert
submanifold if around every point $x \in M$ there exists a closed linear subspace $T \le H$ and an
ambient $C^\infty$ local diffeomorphism $\varphi$ of $H$ with $x \in \varphi.\mathrm{source}$,
$\varphi(x) = 0$, $D\varphi(x) = \mathrm{id}_H$, and $\varphi$ flattening $M$ onto $T$. -/
def IsEmbeddedHilbertSubmanifold {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : Set H) : Prop :=
  ∀ x ∈ M, ∃ (T : Submodule ℝ H) (φ : OpenPartialHomeomorph H H),
    IsClosed (T : Set H) ∧ x ∈ φ.source ∧ φ x = 0 ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      TauCeti.IsSliceChart φ (T : Set H) M ∧
      fderiv ℝ φ x = ContinuousLinearMap.id ℝ H

/-- Kinematic tangent space $T_x M \le H$ of a subset $M \subset H$ at $x \in H$, consisting of
initial velocities $\gamma'(0)$ of $C^2$ curves $\gamma : \mathbb{R} \to H$ with $\gamma(0) = x$
and $\gamma(t) \in M$ for $t$ near $0$. -/
def tangentSpaceOfSlice {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : Set H) (x : H) : Set H :=
  {v : H | ∃ γ : ℝ → H, ContDiffAt ℝ 2 γ 0 ∧ (∀ᶠ t in 𝓝 0, γ t ∈ M) ∧
    γ 0 = x ∧ HasDerivAt γ v 0}

/-- Invariance of `tangentSpaceOfSlice M x` under any normalized slice chart: if $(T, \varphi)$
is a $C^\infty$ slice chart flattening $M$ onto a closed linear subspace $T$ with $\varphi(x) = 0$
and $D\varphi(x) = \mathrm{id}_H$, then `tangentSpaceOfSlice M x = (T : Set H)`. -/
theorem tangentSpaceOfSlice_eq_of_sliceChart {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M : Set H} {x : H}
    {T : Submodule ℝ H} (hT : IsClosed (T : Set H))
    {φ : OpenPartialHomeomorph H H} (hxsrc : x ∈ φ.source) (hx0 : φ x = 0)
    (hφ_smooth : ContDiffOn ℝ ∞ φ φ.source)
    (hφ_inv : ContDiffOn ℝ ∞ φ.symm φ.target)
    (hslice : TauCeti.IsSliceChart φ (T : Set H) M)
    (hfderiv : fderiv ℝ φ x = ContinuousLinearMap.id ℝ H) :
    tangentSpaceOfSlice M x = (T : Set H) := by
  ext v
  constructor
  · rintro ⟨γ, _, hγM, hγ0, hγderiv⟩
    have hcont : ContinuousAt γ 0 := hγderiv.continuousAt
    have hev_src : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ φ.source :=
      hcont.preimage_mem_nhds (φ.open_source.mem_nhds (hγ0 ▸ hxsrc))
    have hev_T : ∀ᶠ t in 𝓝 (0 : ℝ), φ (γ t) ∈ T := by
      filter_upwards [hev_src, hγM] with t ht1 ht2
      exact (hslice.mem_iff ht1).mp ht2
    have hφ_at : ContDiffAt ℝ ∞ φ x :=
      hφ_smooth.contDiffAt (φ.open_source.mem_nhds hxsrc)
    have hcomp_deriv : HasDerivAt (fun t ↦ φ (γ t)) v 0 := by
      have hd1 : HasFDerivAt φ (fderiv ℝ φ x) (γ 0) := by
        simpa only [hγ0] using (hφ_at.differentiableAt (by simp)).hasFDerivAt
      exact (hd1.comp_hasDerivAt 0 hγderiv).congr_deriv (by simp [hfderiv])
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • φ (γ t)) (𝓝[≠] 0) (𝓝 v) := by
      have hhas := hasDerivAt_iff_tendsto_slope.mp hcomp_deriv
      refine hhas.congr' (Eventually.of_forall fun t ↦ ?_)
      simp [slope, hγ0, hx0]
    have hmem_T : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ • φ (γ t) ∈ (T : Set H) := by
      filter_upwards [hev_T.filter_mono nhdsWithin_le_nhds] with t ht
      exact T.smul_mem t⁻¹ ht
    exact hT.mem_of_tendsto hslope hmem_T
  · intro hv
    let γ : ℝ → H := fun t ↦ φ.symm (t • v)
    have h0trg : (0 : H) ∈ φ.target := hx0 ▸ φ.map_source hxsrc
    have hline : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
    have htrg_mem : ∀ᶠ y : H in 𝓝 (0 : H), y ∈ φ.target :=
      φ.open_target.mem_nhds h0trg
    have hev_trg : ∀ᶠ t in 𝓝 (0 : ℝ), t • v ∈ φ.target := by
      have ht0 : Tendsto (fun t : ℝ ↦ t • v) (𝓝 (0 : ℝ)) (𝓝 (0 : H)) := by
        simpa only [zero_smul] using hline.tendsto 0
      exact ht0.eventually htrg_mem
    have hsymm_at : ContDiffAt ℝ ∞ φ.symm 0 :=
      hφ_inv.contDiffAt (φ.open_target.mem_nhds h0trg)
    have h0smul : (0 : ℝ) • v = 0 := zero_smul ℝ v
    have hcomp_smooth : ContDiffAt ℝ ∞ γ 0 := by
      have hlin_at : ContDiffAt ℝ ∞ (fun t : ℝ ↦ t • v) (0 : ℝ) :=
        (contDiff_id.smul contDiff_const).contDiffAt
      exact ContDiffAt.comp (0 : ℝ) (h0smul ▸ hsymm_at) hlin_at
    have hγM : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ M := by
      filter_upwards [hev_trg] with t ht
      have hsrc : φ.symm (t • v) ∈ φ.source := φ.map_target ht
      have hslice_mem : φ (φ.symm (t • v)) ∈ (T : Set H) := by
        rw [φ.right_inv ht]
        exact T.smul_mem t hv
      exact (hslice.mem_iff hsrc).mpr hslice_mem
    have hγ0 : γ 0 = x := by
      simp only [γ, zero_smul, ← hx0, φ.left_inv hxsrc]
    have hinv_fderiv : HasFDerivAt φ.symm (ContinuousLinearMap.id ℝ H) 0 := by
      have hleft : (fun z ↦ φ.symm (φ z)) =ᶠ[𝓝 x] id := by
        filter_upwards [φ.open_source.mem_nhds hxsrc] with z hz
        exact φ.left_inv hz
      have hd_id : HasFDerivAt (fun z ↦ φ.symm (φ z)) (ContinuousLinearMap.id ℝ H) x :=
        (hasFDerivAt_id x).congr_of_eventuallyEq hleft
      have hd_symm : HasFDerivAt φ.symm (fderiv ℝ φ.symm 0) 0 :=
        (hsymm_at.differentiableAt (by simp)).hasFDerivAt
      have hd_φ : HasFDerivAt φ (ContinuousLinearMap.id ℝ H) x :=
        hfderiv ▸ ((hφ_smooth.contDiffAt (φ.open_source.mem_nhds hxsrc)).differentiableAt
          (by simp)).hasFDerivAt
      have hd_symm' : HasFDerivAt φ.symm (fderiv ℝ φ.symm 0) (φ x) := by
        rw [hx0]
        exact hd_symm
      have hcomp := hd_symm'.comp x hd_φ
      have heq : fderiv ℝ φ.symm 0 = ContinuousLinearMap.id ℝ H := by
        have h1 := hd_id.fderiv
        have h2 := hcomp.fderiv
        change fderiv ℝ (φ.symm ∘ φ) x = ContinuousLinearMap.id ℝ H at h1
        rw [h1, ContinuousLinearMap.comp_id] at h2
        exact h2.symm
      rwa [heq] at hd_symm
    have hγderiv : HasDerivAt γ v 0 := by
      have hd_t : HasDerivAt (fun t : ℝ ↦ t • v) v (0 : ℝ) :=
        ((hasDerivAt_id (0 : ℝ)).smul_const v).congr_deriv (one_smul ℝ v)
      have hinv' : HasFDerivAt φ.symm (ContinuousLinearMap.id ℝ H) ((0 : ℝ) • v) := by
        rw [zero_smul]
        exact hinv_fderiv
      exact (hinv'.comp_hasDerivAt (0 : ℝ) hd_t).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    exact ⟨γ, hcomp_smooth.of_le (by simp), hγM, hγ0, hγderiv⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}

/-- Ambient slice map $\Psi_\Phi(Y) = P_\Phi(Y - \Phi) + \frac{1}{2}\Phi(Y^* Y - I_K)$
flattening $S_K(E)$ globally onto $T_\Phi S_K(E)$ with $D\Psi_\Phi(\Phi) = \mathrm{id}_{E^K}$. -/
noncomputable def stiefelSliceFun (Φ Y : PiLp 2 (fun _ : Fin K ↦ E)) :
    PiLp 2 (fun _ : Fin K ↦ E) :=
  tangentProjCLM Φ (Y - Φ) + (2⁻¹ : ℝ) • rightMatMul Φ (outerProd Y Y - 1)

@[simp]
theorem stiefelSliceFun_self {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) :
    stiefelSliceFun Φ Φ = 0 := by
  simp [stiefelSliceFun, mem_stiefelSet_iff.mp hΦ]

/-- Global slice equivalence: for $\Phi \in S_K(E)$ and every $Y \in E^K$,
$Y \in S_K(E) \iff \Psi_\Phi(Y) \in T_\Phi S_K(E)$. -/
theorem mem_stiefelSet_iff_stiefelSliceFun_mem {Φ Y : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) :
    Y ∈ stiefelSet E K ↔ stiefelSliceFun Φ Y ∈ tangentSubmodule E K Φ := by
  rw [stiefelSliceFun, (tangentSubmodule E K Φ).add_mem_iff_right
    (tangentProjCLM_mem hΦ (Y - Φ)), mem_tangentSubmodule_iff,
    outerProd_smul_left, outerProd_smul_right, outerProd_rightMatMul_left,
    outerProd_rightMatMul_right, mem_stiefelSet_iff.mp hΦ, Matrix.one_mul, Matrix.mul_one]
  have hsym : (outerProd Y Y - 1)ᵀ = outerProd Y Y - 1 := by
    rw [Matrix.transpose_sub, transpose_outerProd, Matrix.transpose_one]
  rw [hsym, mem_stiefelSet_iff, ← sub_eq_zero]
  constructor
  · intro h
    simp [h]
  · intro h
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at hij
    have h2 : (2 : ℝ) * (outerProd Y Y - 1) i j = 0 := by
      calc (2 : ℝ) * (outerProd Y Y - 1) i j
          = 2 * (2⁻¹ * (outerProd Y Y - 1) i j + 2⁻¹ * (outerProd Y Y - 1) i j) := by ring
        _ = 0 := by
          rw [eq_neg_iff_add_eq_zero.mp hij, mul_zero]
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Global $C^\infty$ smoothness of `HilbertStiefel.stiefelSliceFun`. -/
theorem contDiff_stiefelSliceFun (Φ : PiLp 2 (fun _ : Fin K ↦ E)) {n : ℕ∞ω} :
    ContDiff ℝ n (stiefelSliceFun Φ) := by
  have h1 : ContDiff ℝ n (fun Y : PiLp 2 (fun _ : Fin K ↦ E) ↦
      tangentProjCLM Φ (Y - Φ)) :=
    (tangentProjCLM Φ).contDiff.comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ n (fun Y : PiLp 2 (fun _ : Fin K ↦ E) ↦ outerProd Y Y - 1) :=
    ((contDiff_outerProd (E := E) (K := K)).comp
      (contDiff_id.prodMk contDiff_id)).sub contDiff_const
  have h3 : ContDiff ℝ n (fun Y : PiLp 2 (fun _ : Fin K ↦ E) ↦
      (2⁻¹ : ℝ) • rightMatMul Φ (outerProd Y Y - 1)) :=
    ((rightMatMulBL E K Φ).contDiff.comp h2).const_smul (2⁻¹ : ℝ)
  exact h1.add h3

/-- Fréchet derivative $D\Psi_\Phi(\Phi) = \mathrm{id}_{E^K}$ at any $\Phi \in E^K$. -/
theorem hasFDerivAt_stiefelSliceFun_self (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    HasFDerivAt (stiefelSliceFun Φ)
      (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin K ↦ E))) Φ := by
  have hd1 : HasFDerivAt (fun Y : PiLp 2 (fun _ : Fin K ↦ E) ↦ tangentProjCLM Φ (Y - Φ))
      (tangentProjCLM Φ) Φ := by
    have hsub : HasFDerivAt (fun Y : PiLp 2 (fun _ : Fin K ↦ E) ↦ Y - Φ)
        (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin K ↦ E))) Φ :=
      (hasFDerivAt_id Φ).sub_const Φ
    exact ((tangentProjCLM Φ).hasFDerivAt.comp Φ hsub).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hd_gram : HasFDerivAt (fun Y : PiLp 2 (fun _ : Fin K ↦ E) ↦ outerProd Y Y - 1)
      (((outerProdBL E K).isBoundedBilinearMap.deriv (Φ, Φ)).comp
        ((ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin K ↦ E))).prod
          (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin K ↦ E))))) Φ := by
    have hp : HasFDerivAt (fun Y : PiLp 2 (fun _ : Fin K ↦ E) ↦ (Y, Y))
        ((ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin K ↦ E))).prod
          (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin K ↦ E)))) Φ :=
      (hasFDerivAt_id Φ).prodMk (hasFDerivAt_id Φ)
    have hb : HasFDerivAt (fun p : PiLp 2 (fun _ : Fin K ↦ E) ×
        PiLp 2 (fun _ : Fin K ↦ E) ↦ outerProd p.1 p.2)
        ((outerProdBL E K).isBoundedBilinearMap.deriv (Φ, Φ)) (Φ, Φ) :=
      (outerProdBL E K).isBoundedBilinearMap.hasFDerivAt (Φ, Φ)
    exact (hb.comp (f := fun Y ↦ (Y, Y)) Φ hp).sub_const 1
  have hd2 : HasFDerivAt (fun Y : PiLp 2 (fun _ : Fin K ↦ E) ↦
        (2⁻¹ : ℝ) • rightMatMul Φ (outerProd Y Y - 1))
      (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin K ↦ E)) - tangentProjCLM Φ) Φ := by
    have hlin := ((2⁻¹ : ℝ) • rightMatMulBL E K Φ).hasFDerivAt (x := outerProd Φ Φ - 1)
    refine ((hlin.comp Φ hd_gram).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (ContinuousLinearMap.ext fun Δ ↦ ?_)
    ext k
    change ((2⁻¹ : ℝ) • rightMatMulBL E K Φ)
        (((outerProdBL E K).isBoundedBilinearMap.deriv (Φ, Φ)) (Δ, Δ)) k =
      (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin K ↦ E)) - tangentProjCLM Φ) Δ k
    simp only [rightMatMulBL_apply, IsBoundedBilinearMap.deriv_apply, smul_apply, sub_apply,
      ContinuousLinearMap.id_apply, tangentProjCLM_apply, sub_sub_cancel, PiLp.smul_apply,
      rightMatMul_apply, Finset.smul_sum, Matrix.add_apply, smul_smul, Matrix.symPart_apply]
    change ∑ j : Fin K, (2⁻¹ * (outerProd Φ Δ j k + outerProd Δ Φ j k)) • Φ j =
      ∑ j : Fin K, (2⁻¹ * (outerProd Φ Δ j k + outerProd Φ Δ k j)) • Φ j
    simp only [outerProd_apply, real_inner_comm]
  refine (hd1.add hd2).congr_fderiv ?_
  ext1 Δ
  simp

private lemma exists_stiefelSliceChart [CompleteSpace E]
    {Φ : PiLp 2 (fun _ : Fin K ↦ E)} (hΦ : Φ ∈ stiefelSet E K) :
    ∃ φ : OpenPartialHomeomorph (PiLp 2 (fun _ : Fin K ↦ E)) (PiLp 2 (fun _ : Fin K ↦ E)),
      Φ ∈ φ.source ∧ φ Φ = 0 ∧
        ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
        TauCeti.IsSliceChart φ (tangentSubmodule E K Φ : Set _) (stiefelSet E K) ∧
        fderiv ℝ φ Φ = ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin K ↦ E)) := by
  have hsmooth : ContDiffAt ℝ ∞ (stiefelSliceFun Φ) Φ :=
    (contDiff_stiefelSliceFun Φ).contDiffAt
  let e₀ := ContinuousLinearEquiv.refl ℝ (PiLp 2 (fun _ : Fin K ↦ E))
  have hstrict : HasStrictFDerivAt (stiefelSliceFun Φ) (e₀ : _ →L[ℝ] _) Φ :=
    hsmooth.hasStrictFDerivAt (hasFDerivAt_stiefelSliceFun_self Φ) (by simp)
  let φ₀ := hstrict.toOpenPartialHomeomorph (stiefelSliceFun Φ)
  have hcont_fderiv : Continuous (fderiv ℝ (stiefelSliceFun Φ)) :=
    (contDiff_stiefelSliceFun Φ (n := 2)).continuous_fderiv (by norm_num)
  have hnhds_equiv : {L : PiLp 2 (fun _ : Fin K ↦ E) →L[ℝ] PiLp 2 (fun _ : Fin K ↦ E) |
      ∃ e : PiLp 2 (fun _ : Fin K ↦ E) ≃L[ℝ] PiLp 2 (fun _ : Fin K ↦ E), ↑e = L} ∈
      𝓝 (fderiv ℝ (stiefelSliceFun Φ) Φ) := by
    rw [(hasFDerivAt_stiefelSliceFun_self Φ).fderiv]
    exact e₀.nhds
  have hpre_nhds : {z : PiLp 2 (fun _ : Fin K ↦ E) |
      ∃ e : PiLp 2 (fun _ : Fin K ↦ E) ≃L[ℝ] PiLp 2 (fun _ : Fin K ↦ E),
        ↑e = fderiv ℝ (stiefelSliceFun Φ) z} ∈ 𝓝 Φ :=
    (hcont_fderiv.continuousAt (x := Φ)).preimage_mem_nhds hnhds_equiv
  obtain ⟨U, hU_sub, hU_open, hΦ_U⟩ := mem_nhds_iff.mp hpre_nhds
  let φ := φ₀.restrOpen U hU_open
  have hΦ_src : Φ ∈ φ.source :=
    ⟨hstrict.mem_toOpenPartialHomeomorph_source, hΦ_U⟩
  have hcoe : (φ : PiLp 2 (fun _ : Fin K ↦ E) → PiLp 2 (fun _ : Fin K ↦ E)) =
      stiefelSliceFun Φ := rfl
  have hφ_cont : ContDiffOn ℝ ∞ φ φ.source := by
    rw [hcoe]
    exact (contDiff_stiefelSliceFun Φ).contDiffOn
  have hφ_inv : ContDiffOn ℝ ∞ φ.symm φ.target := by
    rw [φ.open_target.contDiffOn_iff]
    intro y hy
    have hz_src : φ.symm y ∈ φ.source := φ.map_target hy
    have hz_U : φ.symm y ∈ U := hz_src.2
    obtain ⟨ez, hez⟩ := hU_sub hz_U
    have hdiff_z : DifferentiableAt ℝ (stiefelSliceFun Φ) (φ.symm y) :=
      ((contDiff_stiefelSliceFun Φ (n := 1)).differentiable (by norm_num)) (φ.symm y)
    have hfderiv_z : HasFDerivAt φ (ez : _ →L[ℝ] _) (φ.symm y) := by
      have hf := hdiff_z.hasFDerivAt
      rw [← hez] at hf
      simpa only [hcoe] using hf
    have hcont_at_z : ContDiffAt ℝ ∞ φ (φ.symm y) := by
      rw [hcoe]
      exact (contDiff_stiefelSliceFun Φ).contDiffAt
    exact φ.contDiffAt_symm hy hfderiv_z hcont_at_z
  have hslice : TauCeti.IsSliceChart φ (tangentSubmodule E K Φ : Set _) (stiefelSet E K) := by
    rw [TauCeti.isSliceChart_iff]
    intro z _
    rw [hcoe]
    exact mem_stiefelSet_iff_stiefelSliceFun_mem hΦ
  have hfderiv : fderiv ℝ φ Φ = ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin K ↦ E)) := by
    rw [hcoe]
    exact (hasFDerivAt_stiefelSliceFun_self Φ).fderiv
  exact ⟨φ, hΦ_src, by rw [hcoe, stiefelSliceFun_self hΦ], hφ_cont, hφ_inv, hslice, hfderiv⟩

/-- The Hilbert–Stiefel manifold $S_K(E)$ is a smooth embedded Hilbert submanifold of $E^K$
for every Hilbert space $E$ and frame count $K$. -/
theorem isEmbeddedHilbertSubmanifold_stiefelSet [CompleteSpace E] :
    IsEmbeddedHilbertSubmanifold (stiefelSet E K) := by
  intro Φ hΦ
  obtain ⟨φ, hΦ_src, hΦ0, hφ_cont, hφ_inv, hslice, hfderiv⟩ := exists_stiefelSliceChart hΦ
  exact ⟨tangentSubmodule E K Φ, φ, isClosed_tangentSubmodule Φ, hΦ_src, hΦ0,
    hφ_cont, hφ_inv, hslice, hfderiv⟩

/-- At any $\Phi \in S_K(E)$, the kinematic tangent space `tangentSpaceOfSlice (stiefelSet E K) Φ`
coincides with `tangentSubmodule E K Φ`. -/
theorem tangentSpaceOfSlice_stiefelSet [CompleteSpace E]
    {Φ : PiLp 2 (fun _ : Fin K ↦ E)} (hΦ : Φ ∈ stiefelSet E K) :
    tangentSpaceOfSlice (stiefelSet E K) Φ =
      (tangentSubmodule E K Φ : Set (PiLp 2 (fun _ : Fin K ↦ E))) := by
  obtain ⟨φ, hΦ_src, hΦ0, hφ_cont, hφ_inv, hslice, hfderiv⟩ := exists_stiefelSliceChart hΦ
  exact tangentSpaceOfSlice_eq_of_sliceChart (isClosed_tangentSubmodule Φ) hΦ_src hΦ0
    hφ_cont hφ_inv hslice hfderiv

end SubmanifoldStructure

end HilbertStiefel
