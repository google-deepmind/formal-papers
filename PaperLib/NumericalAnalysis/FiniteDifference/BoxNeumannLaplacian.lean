module

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian

import Mathlib.Algebra.Order.Star.Real

/-!
# Scaled 1D and 3D Box Discrete Neumann Laplacians

This module develops the mesh-scaled one-dimensional discrete Neumann Laplacian and its
three-dimensional tensor-product counterpart on a Cartesian box `Fin Nx × Fin Ny × Fin Nz` with
anisotropic grid spacings `hx, hy, hz : ℝ` and homogeneous Neumann reflection boundary conditions:

1. **Scaled 1D discrete Neumann Laplacian and implicit shifts**:
   `Matrix.neumannLaplacian1DScaled N h = (1 / h ^ 2) • neumannLaplacian1D N`, its symmetry,
   unconditional positive semidefiniteness (even at `h = 0` via totalized `1 / 0 ^ 2 = 0`), scaled
   Dirichlet energy identity, and positive definiteness and invertibility (`IsUnit`) of the shifted
   implicit operators `1 + α • neumannLaplacian1D N` and `1 + α • neumannLaplacian1DScaled N h` for
   all `α ≥ 0`.
2. **3D directional forward-difference operators and box Neumann Laplacian**:
   the Kronecker-factored forward-difference matrices `Matrix.neumannDiffX3D`,
   `Matrix.neumannDiffY3D`, and `Matrix.neumannDiffZ3D`, the symmetric positive semidefinite
   box Neumann Laplacian `Matrix.neumannLaplacian3D Nx Ny Nz hx hy hz` factored as
   `(1 / hx ^ 2) • (D_xᵀ * D_x) + (1 / hy ^ 2) • (D_yᵀ * D_y) + (1 / hz ^ 2) • (D_zᵀ * D_z)`,
   its Kronecker-sum representation, exact 3D Dirichlet energy identity, constant kernel
   characterization under `hx ≠ 0`, `hy ≠ 0`, `hz ≠ 0`, positive definiteness, invertibility, and
   coercivity of `1 + α • neumannLaplacian3D Nx Ny Nz hx hy hz` for `α ≥ 0`, and its exact 7-point
   3D finite-difference stencil with homogeneous Neumann reflection.
3. **Non-vacuity and sharpness witnesses** on `Fin 2 × Fin 2 × Fin 2`:
   singularity of `neumannLaplacian3D 2 2 2 1 1 1` on constants, positive definiteness and
   invertibility of `1 + (1 / 4) • neumannLaplacian3D 2 2 2 1 1 1`, exact eigenvalue `2` of the
   alternating `x`-mode `fun p ↦ if p.1 = 0 then 1 else -1`, sign-sharpness failure at `α = -1 / 2`,
   and kernel-sharpness failure at `hx = 0`.

## Main declarations

* `Matrix.neumannLaplacian1DScaled`, `Matrix.neumannLaplacian1DScaled_def`,
  `Matrix.neumannLaplacian1DScaled_apply`, `Matrix.isSymm_neumannLaplacian1DScaled`,
  `Matrix.posSemidef_neumannLaplacian1DScaled`, `Matrix.dotProduct_neumannLaplacian1DScaled_mulVec`,
  `Matrix.posDef_one_add_smul_neumannLaplacian1D`, `Matrix.isUnit_one_add_smul_neumannLaplacian1D`,
  `Matrix.posDef_one_add_smul_neumannLaplacian1DScaled`,
  `Matrix.isUnit_one_add_smul_neumannLaplacian1DScaled`.
* `Matrix.neumannDiffX3D`, `Matrix.neumannDiffY3D`, `Matrix.neumannDiffZ3D`,
  `Matrix.neumannDiffX3D_def`, `Matrix.neumannDiffY3D_def`, `Matrix.neumannDiffZ3D_def`,
  `Matrix.neumannDiffX3D_apply`, `Matrix.neumannDiffY3D_apply`, `Matrix.neumannDiffZ3D_apply`,
  `Matrix.neumannDiffX3D_mulVec`, `Matrix.neumannDiffY3D_mulVec`, `Matrix.neumannDiffZ3D_mulVec`.
* `Matrix.neumannLaplacian3D`, `Matrix.neumannLaplacian3D_def`,
  `Matrix.neumannLaplacian3D_eq_kroneckerSum`, `Matrix.neumannLaplacian3D_apply`,
  `Matrix.isSymm_neumannLaplacian3D`, `Matrix.posSemidef_neumannLaplacian3D`,
  `Matrix.dotProduct_neumannLaplacian3D_mulVec`, `Matrix.neumannLaplacian3D_mulVec_const_eq_zero`,
  `Matrix.neumannLaplacian3D_mulVec_eq_zero_iff_const`,
  `Matrix.posDef_one_add_smul_neumannLaplacian3D`,
  `Matrix.isUnit_one_add_smul_neumannLaplacian3D`,
  `Matrix.dotProduct_one_add_smul_neumannLaplacian3D_ge`, `Matrix.neumannLaplacian3D_mulVec`.
* `Matrix.not_posDef_neumannLaplacian3D_two`,
  `Matrix.posDef_one_add_quarter_neumannLaplacian3D_two`,
  `Matrix.isUnit_one_add_quarter_neumannLaplacian3D_two`,
  `Matrix.neumannLaplacian3D_two_mulVec_alt`,
  `Matrix.not_posDef_one_sub_half_neumannLaplacian3D_two`,
  `Matrix.neumannLaplacian3D_two_degenerate_hx_mulVec_alt`.

## References

* Yingxi Miao, Changjian Xie, *Improved Energy Stable Symmetric Gauss-Seidel Projection Method
  for Micromagnetics Simulations*, arXiv:2606.28113 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Kronecker

namespace Matrix

/-! ### 1. Scaled 1D Discrete Neumann Laplacian and Implicit Shifts -/

section ScaledNeumann1D

/-- The scaled `N × N` one-dimensional discrete Neumann Laplacian
`(1 / h ^ 2) • neumannLaplacian1D N` on a uniform grid with spacing `h`. -/
noncomputable def neumannLaplacian1DScaled (N : ℕ) (h : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / h ^ 2) • neumannLaplacian1D N

/-- Definitional unfolding of `Matrix.neumannLaplacian1DScaled`. -/
theorem neumannLaplacian1DScaled_def (N : ℕ) (h : ℝ) :
    neumannLaplacian1DScaled N h = (1 / h ^ 2) • neumannLaplacian1D N :=
  rfl

/-- Entry formula for `Matrix.neumannLaplacian1DScaled`. -/
@[simp, grind =]
theorem neumannLaplacian1DScaled_apply (N : ℕ) (h : ℝ) (i j : Fin N) :
    neumannLaplacian1DScaled N h i j = (1 / h ^ 2) * neumannLaplacian1D N i j :=
  rfl

/-- `Matrix.neumannLaplacian1DScaled N h` is symmetric for every `N : ℕ` and `h : ℝ`. -/
theorem isSymm_neumannLaplacian1DScaled (N : ℕ) (h : ℝ) :
    (neumannLaplacian1DScaled N h).IsSymm :=
  (isSymm_neumannLaplacian1D N).smul _

/-- `Matrix.neumannLaplacian1DScaled N h` is symmetric positive semidefinite unconditionally for
every `N : ℕ` and `h : ℝ`, since `0 ≤ 1 / h ^ 2`. -/
theorem posSemidef_neumannLaplacian1DScaled (N : ℕ) (h : ℝ) :
    (neumannLaplacian1DScaled N h).PosSemidef :=
  (posSemidef_neumannLaplacian1D N).smul (by positivity)

/-- **Scaled 1D Dirichlet energy identity**:
`v ⬝ᵥ (neumannLaplacian1DScaled N h *ᵥ v) = (1 / h ^ 2) * ∑ i, (v_{i+1} - v_i) ^ 2`. -/
theorem dotProduct_neumannLaplacian1DScaled_mulVec (N : ℕ) (h : ℝ) (v : Fin N → ℝ) :
    dotProduct v (neumannLaplacian1DScaled N h *ᵥ v) =
      (1 / h ^ 2) * ∑ i : Fin (N - 1), (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩) ^ 2 := by
  rw [neumannLaplacian1DScaled_def, smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_neumannLaplacian1D_mulVec]

/-- For every `N : ℕ` and `α ≥ 0`, the shifted 1D discrete Neumann Laplacian
`1 + α • neumannLaplacian1D N` is symmetric positive definite. -/
theorem posDef_one_add_smul_neumannLaplacian1D (N : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    (1 + α • neumannLaplacian1D N).PosDef :=
  PosDef.one.add_posSemidef ((posSemidef_neumannLaplacian1D N).smul hα)

/-- For every `N : ℕ` and `α ≥ 0`, the shifted 1D discrete Neumann Laplacian
`1 + α • neumannLaplacian1D N` is invertible (`IsUnit`). -/
theorem isUnit_one_add_smul_neumannLaplacian1D (N : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    IsUnit (1 + α • neumannLaplacian1D N) :=
  (posDef_one_add_smul_neumannLaplacian1D N hα).isUnit

/-- For every `N : ℕ`, `h : ℝ`, and `α ≥ 0`, the shifted scaled 1D discrete Neumann Laplacian
`1 + α • neumannLaplacian1DScaled N h` is symmetric positive definite. -/
theorem posDef_one_add_smul_neumannLaplacian1DScaled (N : ℕ) (h : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (1 + α • neumannLaplacian1DScaled N h).PosDef :=
  PosDef.one.add_posSemidef ((posSemidef_neumannLaplacian1DScaled N h).smul hα)

/-- For every `N : ℕ`, `h : ℝ`, and `α ≥ 0`, the shifted scaled 1D discrete Neumann Laplacian
`1 + α • neumannLaplacian1DScaled N h` is invertible (`IsUnit`). -/
theorem isUnit_one_add_smul_neumannLaplacian1DScaled (N : ℕ) (h : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    IsUnit (1 + α • neumannLaplacian1DScaled N h) :=
  (posDef_one_add_smul_neumannLaplacian1DScaled N h hα).isUnit

end ScaledNeumann1D

/-! ### 2. 3D Directional Forward-Difference Operators and Box Neumann Laplacian -/

section BoxNeumann3D

/-- The 3D discrete forward finite-difference operator in the `x`-coordinate on
`Fin Nx × Fin Ny × Fin Nz`, defined as `neumannDiffMatrix Nx ⊗ₖ (1 ⊗ₖ 1)`. -/
def neumannDiffX3D (Nx Ny Nz : ℕ) :
    Matrix (Fin (Nx - 1) × Fin Ny × Fin Nz) (Fin Nx × Fin Ny × Fin Nz) ℝ :=
  neumannDiffMatrix Nx ⊗ₖ ((1 : Matrix (Fin Ny) (Fin Ny) ℝ) ⊗ₖ (1 : Matrix (Fin Nz) (Fin Nz) ℝ))

/-- Definitional unfolding of `Matrix.neumannDiffX3D`. -/
theorem neumannDiffX3D_def (Nx Ny Nz : ℕ) :
    neumannDiffX3D Nx Ny Nz =
      neumannDiffMatrix Nx ⊗ₖ
        ((1 : Matrix (Fin Ny) (Fin Ny) ℝ) ⊗ₖ (1 : Matrix (Fin Nz) (Fin Nz) ℝ)) :=
  rfl

/-- Entry formula for `Matrix.neumannDiffX3D`. -/
@[simp, grind =]
theorem neumannDiffX3D_apply (Nx Ny Nz : ℕ) (p : Fin (Nx - 1) × Fin Ny × Fin Nz)
    (q : Fin Nx × Fin Ny × Fin Nz) :
    neumannDiffX3D Nx Ny Nz p q =
      if p.2 = q.2 then neumannDiffMatrix Nx p.1 q.1 else 0 := by
  rw [neumannDiffX3D_def, one_kronecker_one, kronecker_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- The 3D discrete forward finite-difference operator in the `y`-coordinate on
`Fin Nx × Fin Ny × Fin Nz`, defined as `1 ⊗ₖ (neumannDiffMatrix Ny ⊗ₖ 1)`. -/
def neumannDiffY3D (Nx Ny Nz : ℕ) :
    Matrix (Fin Nx × Fin (Ny - 1) × Fin Nz) (Fin Nx × Fin Ny × Fin Nz) ℝ :=
  (1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ (neumannDiffMatrix Ny ⊗ₖ (1 : Matrix (Fin Nz) (Fin Nz) ℝ))

/-- Definitional unfolding of `Matrix.neumannDiffY3D`. -/
theorem neumannDiffY3D_def (Nx Ny Nz : ℕ) :
    neumannDiffY3D Nx Ny Nz =
      (1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ
        (neumannDiffMatrix Ny ⊗ₖ (1 : Matrix (Fin Nz) (Fin Nz) ℝ)) :=
  rfl

/-- Entry formula for `Matrix.neumannDiffY3D`. -/
@[simp, grind =]
theorem neumannDiffY3D_apply (Nx Ny Nz : ℕ) (p : Fin Nx × Fin (Ny - 1) × Fin Nz)
    (q : Fin Nx × Fin Ny × Fin Nz) :
    neumannDiffY3D Nx Ny Nz p q =
      if p.1 = q.1 ∧ p.2.2 = q.2.2 then neumannDiffMatrix Ny p.2.1 q.2.1 else 0 := by
  rw [neumannDiffY3D_def, kronecker_apply, kronecker_apply, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp_all

/-- The 3D discrete forward finite-difference operator in the `z`-coordinate on
`Fin Nx × Fin Ny × Fin Nz`, defined as `1 ⊗ₖ (1 ⊗ₖ neumannDiffMatrix Nz)`. -/
def neumannDiffZ3D (Nx Ny Nz : ℕ) :
    Matrix (Fin Nx × Fin Ny × Fin (Nz - 1)) (Fin Nx × Fin Ny × Fin Nz) ℝ :=
  (1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ ((1 : Matrix (Fin Ny) (Fin Ny) ℝ) ⊗ₖ neumannDiffMatrix Nz)

/-- Definitional unfolding of `Matrix.neumannDiffZ3D`. -/
theorem neumannDiffZ3D_def (Nx Ny Nz : ℕ) :
    neumannDiffZ3D Nx Ny Nz =
      (1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ
        ((1 : Matrix (Fin Ny) (Fin Ny) ℝ) ⊗ₖ neumannDiffMatrix Nz) :=
  rfl

/-- Entry formula for `Matrix.neumannDiffZ3D`. -/
@[simp, grind =]
theorem neumannDiffZ3D_apply (Nx Ny Nz : ℕ) (p : Fin Nx × Fin Ny × Fin (Nz - 1))
    (q : Fin Nx × Fin Ny × Fin Nz) :
    neumannDiffZ3D Nx Ny Nz p q =
      if p.1 = q.1 ∧ p.2.1 = q.2.1 then neumannDiffMatrix Nz p.2.2 q.2.2 else 0 := by
  rw [neumannDiffZ3D_def, kronecker_apply, kronecker_apply, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp_all

private lemma kronecker_one_mulVec {l₁ m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂] [DecidableEq m₂]
    (A : Matrix l₁ m₁ ℝ) (u : m₁ × m₂ → ℝ) (i₁ : l₁) (i₂ : m₂) :
    ((A ⊗ₖ (1 : Matrix m₂ m₂ ℝ)) *ᵥ u) (i₁, i₂) = (A *ᵥ fun j₁ ↦ u (j₁, i₂)) i₁ := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

private lemma one_kronecker_mulVec {m₁ l₂ m₂ : Type*} [Fintype m₁] [Fintype m₂] [DecidableEq m₁]
    (B : Matrix l₂ m₂ ℝ) (u : m₁ × m₂ → ℝ) (i₁ : m₁) (i₂ : l₂) :
    (((1 : Matrix m₁ m₁ ℝ) ⊗ₖ B) *ᵥ u) (i₁, i₂) = (B *ᵥ fun j₂ ↦ u (i₁, j₂)) i₂ := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

/-- Action of `Matrix.neumannDiffX3D` on a 3D grid vector `u`:
`(neumannDiffX3D Nx Ny Nz *ᵥ u) (i, j, k) = u (i + 1, j, k) - u (i, j, k)`. -/
theorem neumannDiffX3D_mulVec (Nx Ny Nz : ℕ) (u : Fin Nx × Fin Ny × Fin Nz → ℝ)
    (i : Fin (Nx - 1)) (j : Fin Ny) (k : Fin Nz) :
    (neumannDiffX3D Nx Ny Nz *ᵥ u) (i, j, k) =
      u (⟨i.val + 1, by omega⟩, j, k) - u (⟨i.val, by omega⟩, j, k) := by
  rw [neumannDiffX3D_def, one_kronecker_one, kronecker_one_mulVec, neumannDiffMatrix_mulVec]

/-- Action of `Matrix.neumannDiffY3D` on a 3D grid vector `u`:
`(neumannDiffY3D Nx Ny Nz *ᵥ u) (i, j, k) = u (i, j + 1, k) - u (i, j, k)`. -/
theorem neumannDiffY3D_mulVec (Nx Ny Nz : ℕ) (u : Fin Nx × Fin Ny × Fin Nz → ℝ)
    (i : Fin Nx) (j : Fin (Ny - 1)) (k : Fin Nz) :
    (neumannDiffY3D Nx Ny Nz *ᵥ u) (i, j, k) =
      u (i, ⟨j.val + 1, by omega⟩, k) - u (i, ⟨j.val, by omega⟩, k) := by
  rw [neumannDiffY3D_def, one_kronecker_mulVec, kronecker_one_mulVec, neumannDiffMatrix_mulVec]

/-- Action of `Matrix.neumannDiffZ3D` on a 3D grid vector `u`:
`(neumannDiffZ3D Nx Ny Nz *ᵥ u) (i, j, k) = u (i, j, k + 1) - u (i, j, k)`. -/
theorem neumannDiffZ3D_mulVec (Nx Ny Nz : ℕ) (u : Fin Nx × Fin Ny × Fin Nz → ℝ)
    (i : Fin Nx) (j : Fin Ny) (k : Fin (Nz - 1)) :
    (neumannDiffZ3D Nx Ny Nz *ᵥ u) (i, j, k) =
      u (i, j, ⟨k.val + 1, by omega⟩) - u (i, j, ⟨k.val, by omega⟩) := by
  rw [neumannDiffZ3D_def, one_kronecker_mulVec, one_kronecker_mulVec, neumannDiffMatrix_mulVec]

/-- The 3D discrete Neumann Laplacian on the box `Fin Nx × Fin Ny × Fin Nz` with anisotropic grid
spacings `hx, hy, hz : ℝ`, factored as
`(1 / hx ^ 2) • (D_xᵀ * D_x) + (1 / hy ^ 2) • (D_yᵀ * D_y) + (1 / hz ^ 2) • (D_zᵀ * D_z)`. -/
noncomputable def neumannLaplacian3D (Nx Ny Nz : ℕ) (hx hy hz : ℝ) :
    Matrix (Fin Nx × Fin Ny × Fin Nz) (Fin Nx × Fin Ny × Fin Nz) ℝ :=
  (1 / hx ^ 2) • ((neumannDiffX3D Nx Ny Nz)ᵀ * neumannDiffX3D Nx Ny Nz) +
    (1 / hy ^ 2) • ((neumannDiffY3D Nx Ny Nz)ᵀ * neumannDiffY3D Nx Ny Nz) +
    (1 / hz ^ 2) • ((neumannDiffZ3D Nx Ny Nz)ᵀ * neumannDiffZ3D Nx Ny Nz)

/-- Definitional unfolding of `Matrix.neumannLaplacian3D`. -/
theorem neumannLaplacian3D_def (Nx Ny Nz : ℕ) (hx hy hz : ℝ) :
    neumannLaplacian3D Nx Ny Nz hx hy hz =
      (1 / hx ^ 2) • ((neumannDiffX3D Nx Ny Nz)ᵀ * neumannDiffX3D Nx Ny Nz) +
        (1 / hy ^ 2) • ((neumannDiffY3D Nx Ny Nz)ᵀ * neumannDiffY3D Nx Ny Nz) +
        (1 / hz ^ 2) • ((neumannDiffZ3D Nx Ny Nz)ᵀ * neumannDiffZ3D Nx Ny Nz) :=
  rfl

/-- **Kronecker-sum decomposition of `Matrix.neumannLaplacian3D`**:
`L_{3D} = L_{Nx,hx} ⊗ₖ (1 ⊗ₖ 1) + 1 ⊗ₖ (L_{Ny,hy} ⊗ₖ 1) + 1 ⊗ₖ (1 ⊗ₖ L_{Nz,hz})`. -/
theorem neumannLaplacian3D_eq_kroneckerSum (Nx Ny Nz : ℕ) (hx hy hz : ℝ) :
    neumannLaplacian3D Nx Ny Nz hx hy hz =
      (neumannLaplacian1DScaled Nx hx ⊗ₖ
          ((1 : Matrix (Fin Ny) (Fin Ny) ℝ) ⊗ₖ (1 : Matrix (Fin Nz) (Fin Nz) ℝ))) +
        ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ
          (neumannLaplacian1DScaled Ny hy ⊗ₖ (1 : Matrix (Fin Nz) (Fin Nz) ℝ))) +
        ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ
          ((1 : Matrix (Fin Ny) (Fin Ny) ℝ) ⊗ₖ neumannLaplacian1DScaled Nz hz)) := by
  have hxTerm :
      (1 / hx ^ 2) • ((neumannDiffX3D Nx Ny Nz)ᵀ * neumannDiffX3D Nx Ny Nz) =
        neumannLaplacian1DScaled Nx hx ⊗ₖ
          ((1 : Matrix (Fin Ny) (Fin Ny) ℝ) ⊗ₖ (1 : Matrix (Fin Nz) (Fin Nz) ℝ)) := by
    rw [neumannDiffX3D_def, ← kroneckerMap_transpose, ← kroneckerMap_transpose,
      ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [transpose_one, Matrix.mul_one, ← neumannLaplacian1D_eq_diff_transpose_mul_diff,
      smul_kronecker, neumannLaplacian1DScaled_def]
  have hyTerm :
      (1 / hy ^ 2) • ((neumannDiffY3D Nx Ny Nz)ᵀ * neumannDiffY3D Nx Ny Nz) =
        (1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ
          (neumannLaplacian1DScaled Ny hy ⊗ₖ (1 : Matrix (Fin Nz) (Fin Nz) ℝ)) := by
    rw [neumannDiffY3D_def, ← kroneckerMap_transpose, ← kroneckerMap_transpose,
      ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [transpose_one, Matrix.mul_one, ← neumannLaplacian1D_eq_diff_transpose_mul_diff,
      kronecker_smul, smul_kronecker, neumannLaplacian1DScaled_def]
  have hzTerm :
      (1 / hz ^ 2) • ((neumannDiffZ3D Nx Ny Nz)ᵀ * neumannDiffZ3D Nx Ny Nz) =
        (1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ
          ((1 : Matrix (Fin Ny) (Fin Ny) ℝ) ⊗ₖ neumannLaplacian1DScaled Nz hz) := by
    rw [neumannDiffZ3D_def, ← kroneckerMap_transpose, ← kroneckerMap_transpose,
      ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [transpose_one, Matrix.mul_one, ← neumannLaplacian1D_eq_diff_transpose_mul_diff,
      kronecker_smul, neumannLaplacian1DScaled_def]
  rw [neumannLaplacian3D_def, hxTerm, hyTerm, hzTerm]

/-- Entry formula for `Matrix.neumannLaplacian3D`. -/
@[simp, grind =]
theorem neumannLaplacian3D_apply (Nx Ny Nz : ℕ) (hx hy hz : ℝ)
    (p q : Fin Nx × Fin Ny × Fin Nz) :
    neumannLaplacian3D Nx Ny Nz hx hy hz p q =
      (if p.2 = q.2 then neumannLaplacian1DScaled Nx hx p.1 q.1 else 0) +
        (if p.1 = q.1 ∧ p.2.2 = q.2.2 then neumannLaplacian1DScaled Ny hy p.2.1 q.2.1 else 0) +
        (if p.1 = q.1 ∧ p.2.1 = q.2.1 then neumannLaplacian1DScaled Nz hz p.2.2 q.2.2 else 0) := by
  rw [neumannLaplacian3D_eq_kroneckerSum, Matrix.add_apply, Matrix.add_apply, one_kronecker_one,
    kronecker_apply, kronecker_apply, kronecker_apply, kronecker_apply, kronecker_apply,
    Matrix.one_apply, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp_all

/-- `Matrix.neumannLaplacian3D Nx Ny Nz hx hy hz` is symmetric. -/
theorem isSymm_neumannLaplacian3D (Nx Ny Nz : ℕ) (hx hy hz : ℝ) :
    (neumannLaplacian3D Nx Ny Nz hx hy hz).IsSymm := by
  rw [IsSymm, neumannLaplacian3D_def, transpose_add, transpose_add, transpose_smul, transpose_smul,
    transpose_smul, transpose_mul, transpose_mul, transpose_mul, transpose_transpose,
    transpose_transpose, transpose_transpose]

/-- `Matrix.neumannLaplacian3D Nx Ny Nz hx hy hz` is symmetric positive semidefinite
unconditionally for all `Nx Ny Nz : ℕ` and `hx hy hz : ℝ`. -/
theorem posSemidef_neumannLaplacian3D (Nx Ny Nz : ℕ) (hx hy hz : ℝ) :
    (neumannLaplacian3D Nx Ny Nz hx hy hz).PosSemidef := by
  have hxPSD : ((neumannDiffX3D Nx Ny Nz)ᵀ * neumannDiffX3D Nx Ny Nz).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (neumannDiffX3D Nx Ny Nz)
  have hyPSD : ((neumannDiffY3D Nx Ny Nz)ᵀ * neumannDiffY3D Nx Ny Nz).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (neumannDiffY3D Nx Ny Nz)
  have hzPSD : ((neumannDiffZ3D Nx Ny Nz)ᵀ * neumannDiffZ3D Nx Ny Nz).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (neumannDiffZ3D Nx Ny Nz)
  rw [neumannLaplacian3D_def]
  exact ((hxPSD.smul (by positivity)).add (hyPSD.smul (by positivity))).add
    (hzPSD.smul (by positivity))

private lemma dotProduct_transpose_mul_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (D : Matrix m n ℝ) (u : n → ℝ) :
    dotProduct u ((Dᵀ * D) *ᵥ u) = ∑ p : m, (D *ᵥ u) p ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, sq]

/-- **Discrete 3D Dirichlet energy identity** for `Matrix.neumannLaplacian3D`:
`u ⬝ᵥ (L_{3D} *ᵥ u) = hx⁻² ∑ (D_x *ᵥ u)² + hy⁻² ∑ (D_y *ᵥ u)² + hz⁻² ∑ (D_z *ᵥ u)²`. -/
theorem dotProduct_neumannLaplacian3D_mulVec (Nx Ny Nz : ℕ) (hx hy hz : ℝ)
    (u : Fin Nx × Fin Ny × Fin Nz → ℝ) :
    dotProduct u (neumannLaplacian3D Nx Ny Nz hx hy hz *ᵥ u) =
      (1 / hx ^ 2) * ∑ p : Fin (Nx - 1) × Fin Ny × Fin Nz, (neumannDiffX3D Nx Ny Nz *ᵥ u) p ^ 2 +
        (1 / hy ^ 2) * ∑ p : Fin Nx × Fin (Ny - 1) × Fin Nz, (neumannDiffY3D Nx Ny Nz *ᵥ u) p ^ 2 +
        (1 / hz ^ 2) * ∑ p : Fin Nx × Fin Ny × Fin (Nz - 1),
          (neumannDiffZ3D Nx Ny Nz *ᵥ u) p ^ 2 := by
  rw [neumannLaplacian3D_def, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec,
    dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, dotProduct_transpose_mul_mulVec,
    dotProduct_transpose_mul_mulVec, dotProduct_transpose_mul_mulVec]

/-- Every constant grid function lies in the kernel of `Matrix.neumannLaplacian3D`. -/
@[simp]
theorem neumannLaplacian3D_mulVec_const_eq_zero (Nx Ny Nz : ℕ) (hx hy hz : ℝ) (c : ℝ) :
    neumannLaplacian3D Nx Ny Nz hx hy hz *ᵥ Function.const (Fin Nx × Fin Ny × Fin Nz) c = 0 := by
  have hx0 : neumannDiffX3D Nx Ny Nz *ᵥ Function.const (Fin Nx × Fin Ny × Fin Nz) c = 0 := by
    ext ⟨i, j, k⟩; rw [neumannDiffX3D_mulVec]; simp
  have hy0 : neumannDiffY3D Nx Ny Nz *ᵥ Function.const (Fin Nx × Fin Ny × Fin Nz) c = 0 := by
    ext ⟨i, j, k⟩; rw [neumannDiffY3D_mulVec]; simp
  have hz0 : neumannDiffZ3D Nx Ny Nz *ᵥ Function.const (Fin Nx × Fin Ny × Fin Nz) c = 0 := by
    ext ⟨i, j, k⟩; rw [neumannDiffZ3D_mulVec]; simp
  rw [neumannLaplacian3D_def, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hx0, hy0, hz0]
  simp only [mulVec_zero, smul_zero, add_zero]

private lemma eq_zero_of_sum_sq_eq_zero {α : Type*} [Fintype α] {f : α → ℝ}
    (hf : ∑ p : α, f p ^ 2 = 0) (p : α) : f p = 0 :=
  sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hf p
    (Finset.mem_univ p))

private lemma fin_chain_const {N : ℕ} (v : Fin (N + 1) → ℝ)
    (hstep : ∀ i : Fin N, v ⟨i.val + 1, by omega⟩ = v ⟨i.val, by omega⟩) (i : Fin (N + 1)) :
    v i = v 0 := by
  obtain ⟨r, hr⟩ := i
  induction r with
  | zero => rfl
  | succ r ih => exact (hstep ⟨r, by omega⟩).trans (ih (by omega))

/-- **Exact kernel characterization of `Matrix.neumannLaplacian3D`**: when `hx ≠ 0`, `hy ≠ 0`, and
`hz ≠ 0`, `L_{3D} *ᵥ u = 0` if and only if `u` is constant on `Fin Nx × Fin Ny × Fin Nz`. -/
theorem neumannLaplacian3D_mulVec_eq_zero_iff_const (Nx Ny Nz : ℕ) {hx hy hz : ℝ}
    (hhx : hx ≠ 0) (hhy : hy ≠ 0) (hhz : hz ≠ 0) (u : Fin Nx × Fin Ny × Fin Nz → ℝ) :
    neumannLaplacian3D Nx Ny Nz hx hy hz *ᵥ u = 0 ↔
      ∃ c : ℝ, u = Function.const (Fin Nx × Fin Ny × Fin Nz) c := by
  constructor
  · intro hu
    cases Nx with
    | zero => exact ⟨0, funext fun p ↦ p.1.elim0⟩
    | succ nx =>
      cases Ny with
      | zero => exact ⟨0, funext fun p ↦ p.2.1.elim0⟩
      | succ ny =>
        cases Nz with
        | zero => exact ⟨0, funext fun p ↦ p.2.2.elim0⟩
        | succ nz =>
          refine ⟨u (0, 0, 0), ?_⟩
          have hquad : dotProduct u (neumannLaplacian3D (nx + 1) (ny + 1) (nz + 1) hx hy hz *ᵥ u) =
              0 := by
            rw [hu, dotProduct_zero]
          rw [dotProduct_neumannLaplacian3D_mulVec] at hquad
          have hx_nn : 0 ≤ (1 / hx ^ 2) *
              ∑ p, (neumannDiffX3D (nx + 1) (ny + 1) (nz + 1) *ᵥ u) p ^ 2 :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          have hy_nn : 0 ≤ (1 / hy ^ 2) *
              ∑ p, (neumannDiffY3D (nx + 1) (ny + 1) (nz + 1) *ᵥ u) p ^ 2 :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          have hz_nn : 0 ≤ (1 / hz ^ 2) *
              ∑ p, (neumannDiffZ3D (nx + 1) (ny + 1) (nz + 1) *ᵥ u) p ^ 2 :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          have hx_mul : (1 / hx ^ 2) *
              ∑ p, (neumannDiffX3D (nx + 1) (ny + 1) (nz + 1) *ᵥ u) p ^ 2 = 0 := by linarith
          have hy_mul : (1 / hy ^ 2) *
              ∑ p, (neumannDiffY3D (nx + 1) (ny + 1) (nz + 1) *ᵥ u) p ^ 2 = 0 := by linarith
          have hz_mul : (1 / hz ^ 2) *
              ∑ p, (neumannDiffZ3D (nx + 1) (ny + 1) (nz + 1) *ᵥ u) p ^ 2 = 0 := by linarith
          have hx_sum : ∑ p, (neumannDiffX3D (nx + 1) (ny + 1) (nz + 1) *ᵥ u) p ^ 2 = 0 :=
            (mul_eq_zero.mp hx_mul).resolve_left (by positivity)
          have hy_sum : ∑ p, (neumannDiffY3D (nx + 1) (ny + 1) (nz + 1) *ᵥ u) p ^ 2 = 0 :=
            (mul_eq_zero.mp hy_mul).resolve_left (by positivity)
          have hz_sum : ∑ p, (neumannDiffZ3D (nx + 1) (ny + 1) (nz + 1) *ᵥ u) p ^ 2 = 0 :=
            (mul_eq_zero.mp hz_mul).resolve_left (by positivity)
          have hx_step : ∀ j k, ∀ i : Fin nx,
              u (⟨i.val + 1, by omega⟩, j, k) = u (⟨i.val, by omega⟩, j, k) := fun j k i ↦ by
            have h0 := eq_zero_of_sum_sq_eq_zero hx_sum (⟨i.val, by omega⟩, j, k)
            rw [neumannDiffX3D_mulVec] at h0
            exact sub_eq_zero.mp h0
          have hy_step : ∀ i k, ∀ j : Fin ny,
              u (i, ⟨j.val + 1, by omega⟩, k) = u (i, ⟨j.val, by omega⟩, k) := fun i k j ↦ by
            have h0 := eq_zero_of_sum_sq_eq_zero hy_sum (i, ⟨j.val, by omega⟩, k)
            rw [neumannDiffY3D_mulVec] at h0
            exact sub_eq_zero.mp h0
          have hz_step : ∀ i j, ∀ k : Fin nz,
              u (i, j, ⟨k.val + 1, by omega⟩) = u (i, j, ⟨k.val, by omega⟩) := fun i j k ↦ by
            have h0 := eq_zero_of_sum_sq_eq_zero hz_sum (i, j, ⟨k.val, by omega⟩)
            rw [neumannDiffZ3D_mulVec] at h0
            exact sub_eq_zero.mp h0
          ext ⟨i, j, k⟩
          have hx_eq : u (i, j, k) = u (0, j, k) :=
            fin_chain_const (fun r ↦ u (r, j, k)) (hx_step j k) i
          have hy_eq : u (0, j, k) = u (0, 0, k) :=
            fin_chain_const (fun s ↦ u (0, s, k)) (hy_step 0 k) j
          have hz_eq : u (0, 0, k) = u (0, 0, 0) :=
            fin_chain_const (fun t ↦ u (0, 0, t)) (hz_step 0 0) k
          exact hx_eq.trans (hy_eq.trans hz_eq)
  · rintro ⟨c, rfl⟩
    exact neumannLaplacian3D_mulVec_const_eq_zero Nx Ny Nz hx hy hz c

/-- For all `Nx Ny Nz : ℕ`, `hx hy hz : ℝ`, and `α ≥ 0`, the shifted 3D box Neumann Laplacian
`1 + α • neumannLaplacian3D Nx Ny Nz hx hy hz` is symmetric positive definite. -/
theorem posDef_one_add_smul_neumannLaplacian3D (Nx Ny Nz : ℕ) (hx hy hz : ℝ) {α : ℝ}
    (hα : 0 ≤ α) :
    (1 + α • neumannLaplacian3D Nx Ny Nz hx hy hz).PosDef :=
  PosDef.one.add_posSemidef ((posSemidef_neumannLaplacian3D Nx Ny Nz hx hy hz).smul hα)

/-- For all `Nx Ny Nz : ℕ`, `hx hy hz : ℝ`, and `α ≥ 0`, the shifted 3D box Neumann Laplacian
`1 + α • neumannLaplacian3D Nx Ny Nz hx hy hz` is invertible (`IsUnit`). -/
theorem isUnit_one_add_smul_neumannLaplacian3D (Nx Ny Nz : ℕ) (hx hy hz : ℝ) {α : ℝ}
    (hα : 0 ≤ α) :
    IsUnit (1 + α • neumannLaplacian3D Nx Ny Nz hx hy hz) :=
  (posDef_one_add_smul_neumannLaplacian3D Nx Ny Nz hx hy hz hα).isUnit

/-- Coercivity of the shifted 3D box Neumann Laplacian: for `α ≥ 0`,
`u ⬝ᵥ u ≤ u ⬝ᵥ ((1 + α • neumannLaplacian3D Nx Ny Nz hx hy hz) *ᵥ u)`. -/
theorem dotProduct_one_add_smul_neumannLaplacian3D_ge (Nx Ny Nz : ℕ) (hx hy hz : ℝ) {α : ℝ}
    (hα : 0 ≤ α) (u : Fin Nx × Fin Ny × Fin Nz → ℝ) :
    dotProduct u u ≤ dotProduct u ((1 + α • neumannLaplacian3D Nx Ny Nz hx hy hz) *ᵥ u) := by
  rw [add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hnn : 0 ≤ dotProduct u (neumannLaplacian3D Nx Ny Nz hx hy hz *ᵥ u) := by
    simpa only [star_trivial] using
      (posSemidef_neumannLaplacian3D Nx Ny Nz hx hy hz).dotProduct_mulVec_nonneg u
  linarith [mul_nonneg hα hnn]

private lemma neumannLaplacian1D_mulVec_reflect (N : ℕ) (v : Fin N → ℝ) (i : Fin N) :
    (neumannLaplacian1D N *ᵥ v) i =
      2 * v i - v (if 0 < i.val then ⟨i.val - 1, by omega⟩ else i) -
        v (if hi : i.val + 1 < N then ⟨i.val + 1, hi⟩ else i) := by
  have hpt : ∀ j : Fin N,
      neumannLaplacian1D N i j * v j =
        (if j = i then (if N ≤ 1 then 0 else if i.val = 0 ∨
            i.val + 1 = N then 1 else 2) * v j else 0) +
          (if h1 : 0 < i.val then (if j = ⟨i.val - 1, by omega⟩ then -v j else 0) else 0) +
          (if h2 : i.val + 1 < N then (if j = ⟨i.val + 1, h2⟩ then -v j else 0) else 0) := by
    intro j
    rw [neumannLaplacian1D_apply]
    split_ifs <;> try (simp only [Fin.ext_iff] at *; omega)
    all_goals ring
  simp only [mulVec, dotProduct]
  simp_rw [hpt, Finset.sum_add_distrib]
  have hs0 : (∑ j : Fin N,
      if j = i then (if N ≤ 1 then 0 else if i.val = 0 ∨
          i.val + 1 = N then 1 else 2) * v j else 0) =
      (if N ≤ 1 then 0 else if i.val = 0 ∨ i.val + 1 = N then 1 else 2) * v i := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hs1 : (∑ j : Fin N,
      if h1 : 0 < i.val then (if j = ⟨i.val - 1, by omega⟩ then -v j else 0) else 0) =
      if h1 : 0 < i.val then -v ⟨i.val - 1, by omega⟩ else 0 := by
    split_ifs with h1
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · simp
  have hs2 : (∑ j : Fin N,
      if h2 : i.val + 1 < N then (if j = ⟨i.val + 1, h2⟩ then -v j else 0) else 0) =
      if h2 : i.val + 1 < N then -v ⟨i.val + 1, h2⟩ else 0 := by
    split_ifs with h2
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · simp
  rw [hs0, hs1, hs2]
  split_ifs <;> try omega
  all_goals ring

/-- **Exact 7-point 3D finite-difference stencil with homogeneous Neumann reflection** for
`Matrix.neumannLaplacian3D`. -/
theorem neumannLaplacian3D_mulVec (Nx Ny Nz : ℕ) (hx hy hz : ℝ)
    (u : Fin Nx × Fin Ny × Fin Nz → ℝ) (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) :
    (neumannLaplacian3D Nx Ny Nz hx hy hz *ᵥ u) (i, j, k) =
      (2 / hx ^ 2 + 2 / hy ^ 2 + 2 / hz ^ 2) * u (i, j, k) -
        (1 / hx ^ 2) * (u (if 0 < i.val then ⟨i.val - 1, by omega⟩ else i, j, k) +
          u (if hi : i.val + 1 < Nx then ⟨i.val + 1, hi⟩ else i, j, k)) -
        (1 / hy ^ 2) * (u (i, if 0 < j.val then ⟨j.val - 1, by omega⟩ else j, k) +
          u (i, if hj : j.val + 1 < Ny then ⟨j.val + 1, hj⟩ else j, k)) -
        (1 / hz ^ 2) * (u (i, j, if 0 < k.val then ⟨k.val - 1, by omega⟩ else k) +
          u (i, j, if hk : k.val + 1 < Nz then ⟨k.val + 1, hk⟩ else k)) := by
  rw [neumannLaplacian3D_eq_kroneckerSum, add_mulVec, add_mulVec, Pi.add_apply, Pi.add_apply,
    one_kronecker_one, kronecker_one_mulVec, one_kronecker_mulVec, kronecker_one_mulVec,
    one_kronecker_mulVec, one_kronecker_mulVec]
  simp only [neumannLaplacian1DScaled_def, smul_mulVec, Pi.smul_apply, smul_eq_mul,
    neumannLaplacian1D_mulVec_reflect]
  ring

end BoxNeumann3D

/-! ### 3. Non-Vacuity and Sharpness Witnesses on `Fin 2 × Fin 2 × Fin 2` -/

section BoxWitnesses3D

/-- Sharpness witness on `Fin 2 × Fin 2 × Fin 2`: `neumannLaplacian3D 2 2 2 1 1 1` is positive
semidefinite (`posSemidef_neumannLaplacian3D`), but NOT positive definite because it annihilates
nonzero constant grid functions. -/
theorem not_posDef_neumannLaplacian3D_two :
    ¬ (neumannLaplacian3D 2 2 2 1 1 1).PosDef := by
  intro hpd
  have hne : Function.const (Fin 2 × Fin 2 × Fin 2) (1 : ℝ) ≠ 0 := fun h0 ↦
    one_ne_zero (congrFun h0 (0, 0, 0))
  have hpos := hpd.dotProduct_mulVec_pos hne
  rw [neumannLaplacian3D_mulVec_const_eq_zero, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Non-vacuity witness on `Fin 2 × Fin 2 × Fin 2`: the shifted operator
`1 + (1 / 4) • neumannLaplacian3D 2 2 2 1 1 1` is symmetric positive definite. -/
theorem posDef_one_add_quarter_neumannLaplacian3D_two :
    (1 + (1 / 4 : ℝ) • neumannLaplacian3D 2 2 2 1 1 1).PosDef :=
  posDef_one_add_smul_neumannLaplacian3D 2 2 2 1 1 1 (by norm_num)

/-- Non-vacuity witness on `Fin 2 × Fin 2 × Fin 2`: the shifted operator
`1 + (1 / 4) • neumannLaplacian3D 2 2 2 1 1 1` is invertible (`IsUnit`). -/
theorem isUnit_one_add_quarter_neumannLaplacian3D_two :
    IsUnit (1 + (1 / 4 : ℝ) • neumannLaplacian3D 2 2 2 1 1 1) :=
  isUnit_one_add_smul_neumannLaplacian3D 2 2 2 1 1 1 (by norm_num)

/-- Spectral witness on `Fin 2 × Fin 2 × Fin 2`: the alternating `x`-mode
`v p = if p.1 = 0 then 1 else -1` is nonzero, orthogonal to constants, and an eigenvector of
`neumannLaplacian3D 2 2 2 1 1 1` with eigenvalue `2`. -/
theorem neumannLaplacian3D_two_mulVec_alt :
    let v : Fin 2 × Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 then 1 else -1
    v ≠ 0 ∧ neumannLaplacian3D 2 2 2 1 1 1 *ᵥ v = (2 : ℝ) • v ∧
      dotProduct (Function.const (Fin 2 × Fin 2 × Fin 2) 1) v = 0 := by
  intro v
  refine ⟨fun h0 ↦ by have h := congrFun h0 (0, 0, 0); simp [v] at h, ?_, ?_⟩
  · ext ⟨i, j, k⟩
    rw [neumannLaplacian3D_mulVec, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [v]
  · simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, v]
    norm_num

/-- Sign-sharpness witness on `Fin 2 × Fin 2 × Fin 2`: replacing `+ α • L` with a negative shift
`α = -1 / 2` makes `1 + (-1 / 2) • neumannLaplacian3D 2 2 2 1 1 1` annihilate the alternating mode
`v p = if p.1 = 0 then 1 else -1`, so it is neither positive definite nor invertible. -/
theorem not_posDef_one_sub_half_neumannLaplacian3D_two :
    let M : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ :=
      1 + (-1 / 2 : ℝ) • neumannLaplacian3D 2 2 2 1 1 1
    let v : Fin 2 × Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 then 1 else -1
    v ≠ 0 ∧ M *ᵥ v = 0 ∧ ¬ M.PosDef ∧ ¬ IsUnit M := by
  intro M v
  obtain ⟨hne, hLv, _⟩ := neumannLaplacian3D_two_mulVec_alt
  have hMv : M *ᵥ v = 0 := by
    rw [show M = 1 + (-1 / 2 : ℝ) • neumannLaplacian3D 2 2 2 1 1 1 from rfl,
      add_mulVec, one_mulVec, smul_mulVec, hLv, smul_smul]
    norm_num
    exact add_neg_cancel v
  refine ⟨hne, hMv, fun hpd ↦ ?_,
    fun hu ↦ hne (mulVec_injective_of_isUnit hu (by rw [hMv, mulVec_zero]))⟩
  have hpos := hpd.dotProduct_mulVec_pos hne
  rw [hMv, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Spacing-sharpness witness on `Fin 2 × Fin 2 × Fin 2`: when `hx = 0`, the totalized matrix
`neumannLaplacian3D 2 2 2 0 1 1` annihilates the non-constant mode
`v p = if p.1 = 0 then 1 else -1`, showing why `hx ≠ 0`, `hy ≠ 0`, `hz ≠ 0` are necessary in
`Matrix.neumannLaplacian3D_mulVec_eq_zero_iff_const`. -/
theorem neumannLaplacian3D_two_degenerate_hx_mulVec_alt :
    let v : Fin 2 × Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 then 1 else -1
    neumannLaplacian3D 2 2 2 0 1 1 *ᵥ v = 0 ∧
      ¬ ∃ c : ℝ, v = Function.const (Fin 2 × Fin 2 × Fin 2) c := by
  intro v
  refine ⟨?_, ?_⟩
  · ext ⟨i, j, k⟩
    rw [neumannLaplacian3D_mulVec, Pi.zero_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [v]
  · rintro ⟨c, hc⟩
    have h0 := congrFun hc (0, 0, 0)
    have h1 := congrFun hc (1, 0, 0)
    simp [v] at h0 h1
    linarith

end BoxWitnesses3D

end Matrix

