module

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian

import Mathlib.Algebra.Order.Star.Real

/-!
# Two-Dimensional Discrete Neumann Laplacian and Tensor DCT-II Diagonalization

This module develops two-dimensional finite-difference Neumann operators on rectangular grids
`Fin m × Fin n` uniformly for all `m n : ℕ` (with square specialization on `Fin N × Fin N`),
built from Kronecker products and Kronecker sums of the one-dimensional path-graph
forward-difference matrix `Matrix.neumannDiffMatrix`, the 1D Neumann Laplacian
`Matrix.neumannLaplacian1D`, and the orthonormal DCT-II matrix `Matrix.dctTwoMatrix`:

1. **2D Neumann forward-difference incidence matrices** (`m n : ℕ`, square `N : ℕ`):
   `Matrix.rectNeumannDiffX m n = 1 ⊗ₖ D_n` on `Fin m × Fin (n - 1)` and
   `Matrix.rectNeumannDiffY m n = D_m ⊗ₖ 1` on `Fin (m - 1) × Fin n` (with square specializations
   `Matrix.neumannDiffX N := rectNeumannDiffX N N` and
   `Matrix.neumannDiffY N := rectNeumannDiffY N N`), together with their entrywise formulas and
   stencil actions `(D_x *ᵥ u) (i, j) = u (i, j + 1) - u (i, j)` and
   `(D_y *ᵥ u) (i, j) = u (i + 1, j) - u (i, j)`.
2. **2D discrete Neumann Laplacian on `Fin m × Fin n` and `Fin N × Fin N`**:
   `Matrix.rectNeumannLaplacian2D m n = kroneckerSum (neumannLaplacian1D m) (neumannLaplacian1D n)`
   (with square specialization `Matrix.neumannLaplacian2D N := rectNeumannLaplacian2D N N`), its
   Gram factorization `D_xᵀ * D_x + D_yᵀ * D_y`, explicit rectangular and square entrywise
   formulas (diagonal `0` for `N ≤ 1`, `2` at corners, `3` on boundary edges, `4` in the interior
   for `N ≥ 2`; off-diagonal `-1` at Manhattan distance `1`, `0` otherwise), symmetry, positive
   semidefiniteness, Dirichlet energy identity, zero-sum conservation law, exact constant kernel,
   and positive definiteness and coercivity of the implicit shifts `1 + α • L` and `1 + α • L ^ 2`
   for `0 ≤ α`.
3. **Energy bound and 2D DCT-II spectral theory**:
   sharp discrete gradient bounds `∑ p, (D_x *ᵥ u) p ^ 2 ≤ 4 * ∑ q, u q ^ 2` and
   `∑ p, (D_y *ᵥ u) p ^ 2 ≤ 4 * ∑ q, u q ^ 2`, quadratic-form bound
   `u ⬝ᵥ (L *ᵥ u) ≤ 8 * (u ⬝ᵥ u)`, 2D Neumann eigenvalues
   `Matrix.rectNeumannLaplacian2DEig m n k = λ_{k₁}(L_m) + λ_{k₂}(L_n) ∈ [0, 8)` (square
   specialization `Matrix.neumannLaplacian2DEig N`), and exact orthogonal diagonalization
   `L = C * diagonal λ * Cᵀ` via the 2D tensor DCT-II matrix
   `Matrix.rectDctTwoMatrix2D m n = C_m ⊗ₖ C_n ∈ O(m n)` (square specialization
   `Matrix.dctTwoMatrix2D N`).
4. **Non-vacuity and sharpness checks** on `Fin 1 × Fin 1`, `Fin 2 × Fin 2`, and `Fin 3 × Fin 3`:
   degeneracy at `N = 1`, non-positive-definiteness of `L_{2D}` vs. positive definiteness of
   `1 + (1 / 4) • L_{2D} ^ 2` at `N = 2`, corner/edge/interior diagonal values `(2, 3, 4)` at
   `N = 3`, and an internal check of the explicit integer spectrum `{0, 1, 2, 3, 4, 6}` at `N = 3`.

## Main declarations

* `Matrix.rectNeumannDiffX`, `Matrix.rectNeumannDiffX_def`, `Matrix.rectNeumannDiffX_apply`,
  `Matrix.rectNeumannDiffX_mulVec`, `Matrix.rectNeumannDiffY`, `Matrix.rectNeumannDiffY_def`,
  `Matrix.rectNeumannDiffY_apply`, `Matrix.rectNeumannDiffY_mulVec`,
  `Matrix.neumannDiffX`, `Matrix.neumannDiffX_def`, `Matrix.neumannDiffX_apply`,
  `Matrix.neumannDiffX_mulVec`, `Matrix.neumannDiffY`, `Matrix.neumannDiffY_def`,
  `Matrix.neumannDiffY_apply`, `Matrix.neumannDiffY_mulVec`.
* `Matrix.rectNeumannLaplacian2D`, `Matrix.rectNeumannLaplacian2D_def`,
  `Matrix.rectNeumannLaplacian2D_apply`, `Matrix.rectNeumannLaplacian2D_eq_diff_transpose_mul_diff`,
  `Matrix.rectNeumannLaplacian2D_apply_eq_neg_one`, `Matrix.rectNeumannLaplacian2D_apply_eq_zero`,
  `Matrix.isSymm_rectNeumannLaplacian2D`, `Matrix.posSemidef_rectNeumannLaplacian2D`,
  `Matrix.dotProduct_rectNeumannLaplacian2D_mulVec`,
  `Matrix.rectNeumannLaplacian2D_mulVec_const_eq_zero`,
  `Matrix.sum_rectNeumannLaplacian2D_mulVec`,
  `Matrix.rectNeumannLaplacian2D_mulVec_eq_zero_iff`,
  `Matrix.posDef_one_add_smul_rectNeumannLaplacian2D`,
  `Matrix.posDef_one_add_smul_rectNeumannLaplacian2D_sq`,
  `Matrix.dotProduct_one_add_smul_rectNeumannLaplacian2D_ge`.
* `Matrix.neumannLaplacian2D`, `Matrix.neumannLaplacian2D_def`,
  `Matrix.neumannLaplacian2D_eq_kroneckerSum`, `Matrix.neumannLaplacian2D_apply`,
  `Matrix.neumannLaplacian2D_diag_of_le_one`, `Matrix.neumannLaplacian2D_diag_corner`,
  `Matrix.neumannLaplacian2D_diag_edge`, `Matrix.neumannLaplacian2D_diag_interior`,
  `Matrix.neumannLaplacian2D_apply_eq_neg_one`, `Matrix.neumannLaplacian2D_apply_eq_zero`,
  `Matrix.isSymm_neumannLaplacian2D`, `Matrix.posSemidef_neumannLaplacian2D`,
  `Matrix.dotProduct_neumannLaplacian2D_mulVec`, `Matrix.sum_neumannLaplacian2D_mulVec`,
  `Matrix.neumannLaplacian2D_mulVec_const`, `Matrix.neumannLaplacian2D_mulVec_eq_zero_iff`,
  `Matrix.posDef_one_add_smul_neumannLaplacian2D`,
  `Matrix.posDef_one_add_smul_neumannLaplacian2D_sq`,
  `Matrix.dotProduct_one_add_smul_neumannLaplacian2D_ge`.
* `Matrix.sum_sq_rectNeumannDiffX_mulVec_le`, `Matrix.sum_sq_rectNeumannDiffY_mulVec_le`,
  `Matrix.dotProduct_rectNeumannLaplacian2D_mulVec_le`,
  `Matrix.sum_sq_neumannDiffX_mulVec_le`, `Matrix.sum_sq_neumannDiffY_mulVec_le`,
  `Matrix.dotProduct_neumannLaplacian2D_mulVec_le`,
  `Matrix.rectNeumannLaplacian2DEig`, `Matrix.rectNeumannLaplacian2DEig_def`,
  `Matrix.rectNeumannLaplacian2DEig_zero`, `Matrix.rectNeumannLaplacian2DEig_nonneg`,
  `Matrix.rectNeumannLaplacian2DEig_lt_eight`, `Matrix.rectNeumannLaplacian2DEig_pos`,
  `Matrix.rectNeumannLaplacian2DEig_eq_zero_iff`,
  `Matrix.rectDctTwoMatrix2D`, `Matrix.rectDctTwoMatrix2D_def`,
  `Matrix.rectDctTwoMatrix2D_apply`, `Matrix.rectDctTwoMatrix2D_mul_transpose`,
  `Matrix.rectDctTwoMatrix2D_transpose_mul_self`,
  `Matrix.rectDctTwoMatrix2D_mem_orthogonalGroup`, `Matrix.isUnit_rectDctTwoMatrix2D`,
  `Matrix.rectDctTwoMatrix2D_inv`, `Matrix.rectNeumannLaplacian2D_mul_rectDctTwoMatrix2D`,
  `Matrix.rectNeumannLaplacian2D_eq_rectDctTwoMatrix2D_mul_diagonal`,
  `Matrix.neumannLaplacian2DEig`, `Matrix.neumannLaplacian2DEig_def`,
  `Matrix.neumannLaplacian2DEig_zero`, `Matrix.neumannLaplacian2DEig_nonneg`,
  `Matrix.neumannLaplacian2DEig_lt_eight`, `Matrix.neumannLaplacian2DEig_pos`,
  `Matrix.neumannLaplacian2DEig_eq_zero_iff`,
  `Matrix.dctTwoMatrix2D`, `Matrix.dctTwoMatrix2D_def`, `Matrix.dctTwoMatrix2D_apply`,
  `Matrix.dctTwoMatrix2D_transpose_mul_self`, `Matrix.dctTwoMatrix2D_mul_transpose`,
  `Matrix.dctTwoMatrix2D_mem_orthogonalGroup`, `Matrix.isUnit_dctTwoMatrix2D`,
  `Matrix.dctTwoMatrix2D_inv`, `Matrix.neumannLaplacian2D_mul_dctTwoMatrix2D`,
  `Matrix.neumannLaplacian2D_eq_dctTwoMatrix2D_mul_diagonal`.
* `Matrix.neumannLaplacian2D_one_eq_zero`, `Matrix.not_posDef_neumannLaplacian2D_two`,
  `Matrix.posDef_one_add_quarter_neumannLaplacian2D_sq_two`, `Matrix.neumannLaplacian2D_three_diag`.

## References

* G. Strang, "The Discrete Cosine Transform", *SIAM Review* **41** (1999), no. 1, 135–147,
  DOI `10.1137/S0036144598336745`.
* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, 2007, DOI `10.1137/1.9780898717839`.
* G. Plonka, D. Potts, G. Steidl, and M. Tasche, *Numerical Fourier Analysis*, Birkhäuser, 2018,
  DOI `10.1007/978-3-030-04306-3`.
* Longjing Li, Guanghua Ji, Zhen Xu, *Mass-Conserving Saddle Dynamics via Generalized Inner
  Product: Theory, Algorithms, and Applications*, arXiv:2607.12715 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open scoped Kronecker

namespace Matrix

/-! ### 1. Two-Dimensional Neumann Forward-Difference Incidence Matrices -/

section NeumannDiff2D

/-- The rectangular 2D Neumann forward finite-difference incidence matrix in the second (`x`)
coordinate on `Fin m × Fin n`, defined uniformly for all `m n : ℕ` as
`1 ⊗ₖ neumannDiffMatrix n`. -/
@[expose] def rectNeumannDiffX (m n : ℕ) : Matrix (Fin m × Fin (n - 1)) (Fin m × Fin n) ℝ :=
  (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ neumannDiffMatrix n

/-- Definitional expansion of `Matrix.rectNeumannDiffX`. -/
theorem rectNeumannDiffX_def (m n : ℕ) :
    rectNeumannDiffX m n = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ neumannDiffMatrix n :=
  rfl

/-- Entrywise formula for `Matrix.rectNeumannDiffX m n`. -/
@[simp, grind =]
theorem rectNeumannDiffX_apply (m n : ℕ) (p : Fin m × Fin (n - 1)) (q : Fin m × Fin n) :
    rectNeumannDiffX m n p q =
      if p.1 = q.1 then
        if q.2.val = p.2.val + 1 then 1 else if q.2.val = p.2.val then -1 else 0
      else 0 := by
  rw [rectNeumannDiffX_def, kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    neumannDiffMatrix_apply]

/-- Matrix-vector action of `Matrix.rectNeumannDiffX m n`:
`(rectNeumannDiffX m n *ᵥ u) (i, j) = u (i, ⟨j.1 + 1, _⟩) - u (i, ⟨j.1, _⟩)`. -/
theorem rectNeumannDiffX_mulVec (m n : ℕ) (u : Fin m × Fin n → ℝ) (i : Fin m) (j : Fin (n - 1)) :
    (rectNeumannDiffX m n *ᵥ u) (i, j) =
        u (i, ⟨j.val + 1, by omega⟩) - u (i, ⟨j.val, by omega⟩) := by
  have hrow : (rectNeumannDiffX m n *ᵥ u) (i, j) =
      (neumannDiffMatrix n *ᵥ fun q2 : Fin n ↦ u (i, q2)) j := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, rectNeumannDiffX_def, kronecker_apply,
      Matrix.one_apply, ite_mul, zero_mul, one_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hrow, neumannDiffMatrix_mulVec]

/-- The rectangular 2D Neumann forward finite-difference incidence matrix in the first (`y`)
coordinate on `Fin m × Fin n`, defined uniformly for all `m n : ℕ` as
`neumannDiffMatrix m ⊗ₖ 1`. -/
@[expose] def rectNeumannDiffY (m n : ℕ) : Matrix (Fin (m - 1) × Fin n) (Fin m × Fin n) ℝ :=
  neumannDiffMatrix m ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional expansion of `Matrix.rectNeumannDiffY`. -/
theorem rectNeumannDiffY_def (m n : ℕ) :
    rectNeumannDiffY m n = neumannDiffMatrix m ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) :=
  rfl

/-- Entrywise formula for `Matrix.rectNeumannDiffY m n`. -/
@[simp, grind =]
theorem rectNeumannDiffY_apply (m n : ℕ) (p : Fin (m - 1) × Fin n) (q : Fin m × Fin n) :
    rectNeumannDiffY m n p q =
      if p.2 = q.2 then
        if q.1.val = p.1.val + 1 then 1 else if q.1.val = p.1.val then -1 else 0
      else 0 := by
  rw [rectNeumannDiffY_def, kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    neumannDiffMatrix_apply]

/-- Matrix-vector action of `Matrix.rectNeumannDiffY m n`:
`(rectNeumannDiffY m n *ᵥ u) (i, j) = u (⟨i.1 + 1, _⟩, j) - u (⟨i.1, _⟩, j)`. -/
theorem rectNeumannDiffY_mulVec (m n : ℕ) (u : Fin m × Fin n → ℝ) (i : Fin (m - 1)) (j : Fin n) :
    (rectNeumannDiffY m n *ᵥ u) (i, j) =
        u (⟨i.val + 1, by omega⟩, j) - u (⟨i.val, by omega⟩, j) := by
  have hrow : (rectNeumannDiffY m n *ᵥ u) (i, j) =
      (neumannDiffMatrix m *ᵥ fun q1 : Fin m ↦ u (q1, j)) i := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, rectNeumannDiffY_def, kronecker_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  rw [hrow, neumannDiffMatrix_mulVec]

/-- The 2D Neumann forward finite-difference incidence matrix in the second (`x`) coordinate on
`Fin N × Fin N`, defined uniformly for all `N : ℕ` as `rectNeumannDiffX N N`. -/
@[expose] def neumannDiffX (N : ℕ) : Matrix (Fin N × Fin (N - 1)) (Fin N × Fin N) ℝ :=
  rectNeumannDiffX N N

/-- Definitional expansion of `Matrix.neumannDiffX`. -/
theorem neumannDiffX_def (N : ℕ) :
    neumannDiffX N = (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ neumannDiffMatrix N :=
  rfl

/-- Entrywise formula for `Matrix.neumannDiffX N`. -/
@[simp, grind =]
theorem neumannDiffX_apply (N : ℕ) (p : Fin N × Fin (N - 1)) (q : Fin N × Fin N) :
    neumannDiffX N p q =
      if p.1 = q.1 then
        if q.2.val = p.2.val + 1 then 1 else if q.2.val = p.2.val then -1 else 0
      else 0 :=
  rectNeumannDiffX_apply N N p q

/-- Matrix-vector action of `Matrix.neumannDiffX N`:
`(neumannDiffX N *ᵥ u) (i, j) = u (i, ⟨j.1 + 1, _⟩) - u (i, ⟨j.1, _⟩)`. -/
theorem neumannDiffX_mulVec (N : ℕ) (u : Fin N × Fin N → ℝ) (i : Fin N) (j : Fin (N - 1)) :
    (neumannDiffX N *ᵥ u) (i, j) = u (i, ⟨j.val + 1, by omega⟩) - u (i, ⟨j.val, by omega⟩) :=
  rectNeumannDiffX_mulVec N N u i j

/-- The 2D Neumann forward finite-difference incidence matrix in the first (`y`) coordinate on
`Fin N × Fin N`, defined uniformly for all `N : ℕ` as `rectNeumannDiffY N N`. -/
@[expose] def neumannDiffY (N : ℕ) : Matrix (Fin (N - 1) × Fin N) (Fin N × Fin N) ℝ :=
  rectNeumannDiffY N N

/-- Definitional expansion of `Matrix.neumannDiffY`. -/
theorem neumannDiffY_def (N : ℕ) :
    neumannDiffY N = neumannDiffMatrix N ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) :=
  rfl

/-- Entrywise formula for `Matrix.neumannDiffY N`. -/
@[simp, grind =]
theorem neumannDiffY_apply (N : ℕ) (p : Fin (N - 1) × Fin N) (q : Fin N × Fin N) :
    neumannDiffY N p q =
      if p.2 = q.2 then
        if q.1.val = p.1.val + 1 then 1 else if q.1.val = p.1.val then -1 else 0
      else 0 :=
  rectNeumannDiffY_apply N N p q

/-- Matrix-vector action of `Matrix.neumannDiffY N`:
`(neumannDiffY N *ᵥ u) (i, j) = u (⟨i.1 + 1, _⟩, j) - u (⟨i.1, _⟩, j)`. -/
theorem neumannDiffY_mulVec (N : ℕ) (u : Fin N × Fin N → ℝ) (i : Fin (N - 1)) (j : Fin N) :
    (neumannDiffY N *ᵥ u) (i, j) = u (⟨i.val + 1, by omega⟩, j) - u (⟨i.val, by omega⟩, j) :=
  rectNeumannDiffY_mulVec N N u i j

end NeumannDiff2D

/-! ### 2. Two-Dimensional Discrete Neumann Laplacian on `Fin m × Fin n` and `Fin N × Fin N` -/

section NeumannLaplacian2D

/-- The two-dimensional finite-difference Neumann Laplacian on `Fin m × Fin n`, defined as the
Kronecker sum `kroneckerSum (neumannLaplacian1D m) (neumannLaplacian1D n)` uniformly for all
`m n : ℕ`. -/
@[expose] def rectNeumannLaplacian2D (m n : ℕ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  kroneckerSum (neumannLaplacian1D m) (neumannLaplacian1D n)

/-- Definitional unfolding of `Matrix.rectNeumannLaplacian2D`. -/
theorem rectNeumannLaplacian2D_def (m n : ℕ) :
    rectNeumannLaplacian2D m n = kroneckerSum (neumannLaplacian1D m) (neumannLaplacian1D n) :=
  rfl

/-- Entry formula for `Matrix.rectNeumannLaplacian2D`. -/
@[simp, grind =]
theorem rectNeumannLaplacian2D_apply (m n : ℕ) (i j : Fin m × Fin n) :
    rectNeumannLaplacian2D m n i j =
      (if i.2 = j.2 then neumannLaplacian1D m i.1 j.1 else 0) +
        (if i.1 = j.1 then neumannLaplacian1D n i.2 j.2 else 0) :=
  kroneckerSum_apply (neumannLaplacian1D m) (neumannLaplacian1D n) i j

/-- Forward-difference Gram factorization of `Matrix.rectNeumannLaplacian2D m n`:
`L_{m,n} = D_xᵀ * D_x + D_yᵀ * D_y`. -/
theorem rectNeumannLaplacian2D_eq_diff_transpose_mul_diff (m n : ℕ) :
    rectNeumannLaplacian2D m n =
      (rectNeumannDiffX m n)ᵀ * rectNeumannDiffX m n +
        (rectNeumannDiffY m n)ᵀ * rectNeumannDiffY m n := by
  have htx : (rectNeumannDiffX m n)ᵀ =
      (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (neumannDiffMatrix n)ᵀ := by
    rw [rectNeumannDiffX_def, ← kroneckerMap_transpose, transpose_one]
  have hty : (rectNeumannDiffY m n)ᵀ =
      (neumannDiffMatrix m)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [rectNeumannDiffY_def, ← kroneckerMap_transpose, transpose_one]
  rw [htx, hty, rectNeumannDiffX_def, rectNeumannDiffY_def, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
    ← neumannLaplacian1D_eq_diff_transpose_mul_diff,
    ← neumannLaplacian1D_eq_diff_transpose_mul_diff, rectNeumannLaplacian2D_def, kroneckerSum_def,
    add_comm]

/-- Off-diagonal entry of `Matrix.rectNeumannLaplacian2D m n` at Manhattan-distance `1` neighbors
equals `-1`. -/
theorem rectNeumannLaplacian2D_apply_eq_neg_one {m n : ℕ} {p q : Fin m × Fin n}
    (hdist : Int.natAbs ((p.1.val : ℤ) - q.1.val) + Int.natAbs ((p.2.val : ℤ) - q.2.val) = 1) :
    rectNeumannLaplacian2D m n p q = -1 := by
  rw [rectNeumannLaplacian2D_apply]
  by_cases h1 : p.1 = q.1
  · have h1v : p.1.val = q.1.val := congrArg Fin.val h1
    have h2ne : p.2 ≠ q.2 := fun h2 ↦ by
      have h2v : p.2.val = q.2.val := congrArg Fin.val h2; omega
    have h2vne : p.2.val ≠ q.2.val := fun hv ↦ h2ne (Fin.ext hv)
    have h2adj : p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val := by omega
    simp only [h1, h2ne, ite_true, ite_false, zero_add, neumannLaplacian1D_apply, h2vne, h2adj]
  · have h1vne : p.1.val ≠ q.1.val := fun hv ↦ h1 (Fin.ext hv)
    have h2 : p.2 = q.2 := Fin.ext (by omega)
    have h1adj : p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val := by omega
    simp only [h1, h2, ite_true, ite_false, add_zero, neumannLaplacian1D_apply, h1vne, h1adj]

/-- Off-diagonal entry of `Matrix.rectNeumannLaplacian2D m n` at Manhattan distance greater than `1`
vanishes. -/
theorem rectNeumannLaplacian2D_apply_eq_zero {m n : ℕ} {p q : Fin m × Fin n}
    (hdist : 1 < Int.natAbs ((p.1.val : ℤ) - q.1.val) + Int.natAbs ((p.2.val : ℤ) - q.2.val)) :
    rectNeumannLaplacian2D m n p q = 0 := by
  rw [rectNeumannLaplacian2D_apply]
  by_cases h1 : p.1 = q.1
  · have h1v : p.1.val = q.1.val := congrArg Fin.val h1
    have h2ne : p.2 ≠ q.2 := fun h2 ↦ by
      have h2v : p.2.val = q.2.val := congrArg Fin.val h2; omega
    have h2vne : p.2.val ≠ q.2.val := fun hv ↦ h2ne (Fin.ext hv)
    have h2nadj : ¬ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) := by omega
    simp only [h1, h2ne, ite_true, ite_false, zero_add, neumannLaplacian1D_apply, h2vne, h2nadj]
  · by_cases h2 : p.2 = q.2
    · have h2v : p.2.val = q.2.val := congrArg Fin.val h2
      have h1vne : p.1.val ≠ q.1.val := fun hv ↦ h1 (Fin.ext hv)
      have h1nadj : ¬ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val) := by omega
      simp only [h1, h2, ite_true, ite_false, add_zero, neumannLaplacian1D_apply, h1vne, h1nadj]
    · simp only [h1, h2, ite_false, add_zero]

/-- `Matrix.rectNeumannLaplacian2D m n` is symmetric for every `m n : ℕ`. -/
theorem isSymm_rectNeumannLaplacian2D (m n : ℕ) : (rectNeumannLaplacian2D m n).IsSymm :=
  (isSymm_neumannLaplacian1D m).kroneckerSum (isSymm_neumannLaplacian1D n)

/-- `Matrix.rectNeumannLaplacian2D m n` is positive semidefinite for every `m n : ℕ`. -/
theorem posSemidef_rectNeumannLaplacian2D (m n : ℕ) : (rectNeumannLaplacian2D m n).PosSemidef := by
  rw [rectNeumannLaplacian2D_eq_diff_transpose_mul_diff]
  have hx : ((rectNeumannDiffX m n)ᵀ * rectNeumannDiffX m n).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (rectNeumannDiffX m n)
  have hy : ((rectNeumannDiffY m n)ᵀ * rectNeumannDiffY m n).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (rectNeumannDiffY m n)
  exact hx.add hy

/-- Discrete 2D Neumann Dirichlet energy identity on `Fin m × Fin n`:
`u ⬝ᵥ (L_{m,n} *ᵥ u) = ∑ p, (D_x *ᵥ u) p ^ 2 + ∑ q, (D_y *ᵥ u) q ^ 2`. -/
theorem dotProduct_rectNeumannLaplacian2D_mulVec (m n : ℕ) (u : Fin m × Fin n → ℝ) :
    dotProduct u (rectNeumannLaplacian2D m n *ᵥ u) =
      (∑ p : Fin m × Fin (n - 1), (rectNeumannDiffX m n *ᵥ u) p ^ 2) +
        (∑ q : Fin (m - 1) × Fin n, (rectNeumannDiffY m n *ᵥ u) q ^ 2) := by
  have hx : dotProduct u ((rectNeumannDiffX m n)ᵀ *ᵥ (rectNeumannDiffX m n *ᵥ u)) =
      dotProduct (rectNeumannDiffX m n *ᵥ u) (rectNeumannDiffX m n *ᵥ u) := by
    rw [dotProduct_mulVec, vecMul_transpose]
  have hy : dotProduct u ((rectNeumannDiffY m n)ᵀ *ᵥ (rectNeumannDiffY m n *ᵥ u)) =
      dotProduct (rectNeumannDiffY m n *ᵥ u) (rectNeumannDiffY m n *ᵥ u) := by
    rw [dotProduct_mulVec, vecMul_transpose]
  rw [rectNeumannLaplacian2D_eq_diff_transpose_mul_diff, add_mulVec, dotProduct_add,
    ← mulVec_mulVec, ← mulVec_mulVec, hx, hy]
  simp only [dotProduct, sq]

/-- Every constant grid vector `Function.const (Fin m × Fin n) c` lies in the kernel of
`Matrix.rectNeumannLaplacian2D m n`. -/
@[simp]
theorem rectNeumannLaplacian2D_mulVec_const_eq_zero (m n : ℕ) (c : ℝ) :
    rectNeumannLaplacian2D m n *ᵥ Function.const (Fin m × Fin n) c = 0 := by
  have hconst : Function.const (Fin m × Fin n) c =
      fun ij : Fin m × Fin n ↦ Function.const (Fin m) c ij.1 * Function.const (Fin n) 1 ij.2 := by
    ext ij
    simp
  rw [rectNeumannLaplacian2D_def, hconst,
    kroneckerSum_mulVec_mul (neumannLaplacian1D m) (neumannLaplacian1D n),
    neumannLaplacian1D_mulVec_const_eq_zero, neumannLaplacian1D_mulVec_const_eq_zero]
  ext ij
  simp

/-- Discrete 2D Neumann conservation law on `Fin m × Fin n`: the entries of
`rectNeumannLaplacian2D m n *ᵥ u` sum to `0`. -/
theorem sum_rectNeumannLaplacian2D_mulVec (m n : ℕ) (u : Fin m × Fin n → ℝ) :
    ∑ p : Fin m × Fin n, (rectNeumannLaplacian2D m n *ᵥ u) p = 0 := by
  have hdot : ∑ p : Fin m × Fin n, (rectNeumannLaplacian2D m n *ᵥ u) p =
      dotProduct (Function.const (Fin m × Fin n) (1 : ℝ)) (rectNeumannLaplacian2D m n *ᵥ u) := by
    simp [dotProduct]
  rw [hdot, dotProduct_mulVec, ← mulVec_transpose, (isSymm_rectNeumannLaplacian2D m n).eq,
    rectNeumannLaplacian2D_mulVec_const_eq_zero, zero_dotProduct]

private lemma eq_zero_val_of_step_succ {n : ℕ} {f : Fin (n + 1) → ℝ}
    (hstep : ∀ i : Fin n, f ⟨i.val + 1, by omega⟩ = f ⟨i.val, by omega⟩) :
    ∀ k : Fin (n + 1), f k = f 0 := by
  have hall : ∀ r : ℕ, (hr : r < n + 1) → f ⟨r, hr⟩ = f 0 := fun r ↦ by
    induction r with
    | zero => intro _; rfl
    | succ r ih => intro hr; exact (hstep ⟨r, by omega⟩).trans (ih (by omega))
  exact fun ⟨r, hr⟩ ↦ hall r hr

/-- Exact kernel characterization of `Matrix.rectNeumannLaplacian2D m n`:
`L_{m,n} *ᵥ u = 0` if and only if `u` is constant on `Fin m × Fin n`. -/
theorem rectNeumannLaplacian2D_mulVec_eq_zero_iff (m n : ℕ) (u : Fin m × Fin n → ℝ) :
    rectNeumannLaplacian2D m n *ᵥ u = 0 ↔ ∀ p q : Fin m × Fin n, u p = u q := by
  constructor
  · intro h0
    cases m with
    | zero => intro ⟨i, _⟩; exact i.elim0
    | succ m' =>
      cases n with
      | zero => intro ⟨_, j⟩; exact j.elim0
      | succ n' =>
        have hdot : dotProduct u (rectNeumannLaplacian2D (m' + 1) (n' + 1) *ᵥ u) = 0 := by
          rw [h0, dotProduct_zero]
        have henergy :
            (∑ p : Fin (m' + 1) × Fin n',
                (rectNeumannDiffX (m' + 1) (n' + 1) *ᵥ u) p ^ 2) +
              (∑ q : Fin m' × Fin (n' + 1),
                (rectNeumannDiffY (m' + 1) (n' + 1) *ᵥ u) q ^ 2) = 0 :=
          (dotProduct_rectNeumannLaplacian2D_mulVec (m' + 1) (n' + 1) u).symm.trans hdot
        have hx0 : ∑ p : Fin (m' + 1) × Fin n',
            (rectNeumannDiffX (m' + 1) (n' + 1) *ᵥ u) p ^ 2 = 0 := by
          nlinarith [Finset.sum_nonneg (s := Finset.univ)
            (fun p : Fin (m' + 1) × Fin n' ↦
              fun _ ↦ sq_nonneg ((rectNeumannDiffX (m' + 1) (n' + 1) *ᵥ u) p)),
            Finset.sum_nonneg (s := Finset.univ)
            (fun q : Fin m' × Fin (n' + 1) ↦
              fun _ ↦ sq_nonneg ((rectNeumannDiffY (m' + 1) (n' + 1) *ᵥ u) q))]
        have hy0 : ∑ q : Fin m' × Fin (n' + 1),
            (rectNeumannDiffY (m' + 1) (n' + 1) *ᵥ u) q ^ 2 = 0 := by
          linarith
        have hstepX : ∀ i : Fin (m' + 1), ∀ j : Fin n',
            u (i, ⟨j.val + 1, by omega⟩) = u (i, ⟨j.val, by omega⟩) := fun i j ↦ by
          have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hx0
            (i, j) (Finset.mem_univ _)
          rw [rectNeumannDiffX_mulVec] at hsq
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        have hstepY : ∀ i : Fin m', ∀ j : Fin (n' + 1),
            u (⟨i.val + 1, by omega⟩, j) = u (⟨i.val, by omega⟩, j) := fun i j ↦ by
          have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hy0
            (i, j) (Finset.mem_univ _)
          rw [rectNeumannDiffY_mulVec] at hsq
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        calc u (i₁, j₁)
            = u (i₁, 0) := eq_zero_val_of_step_succ (f := fun j ↦ u (i₁, j)) (hstepX i₁) j₁
          _ = u (0, 0) :=
              eq_zero_val_of_step_succ (f := fun i ↦ u (i, 0)) (fun i ↦ hstepY i 0) i₁
          _ = u (i₂, 0) := (eq_zero_val_of_step_succ (f := fun i ↦ u (i, 0))
              (fun i ↦ hstepY i 0) i₂).symm
          _ = u (i₂, j₂) :=
              (eq_zero_val_of_step_succ (f := fun j ↦ u (i₂, j)) (hstepX i₂) j₂).symm
  · intro hconst
    cases m with
    | zero => ext ⟨i, _⟩; exact i.elim0
    | succ m' =>
      cases n with
      | zero => ext ⟨_, j⟩; exact j.elim0
      | succ n' =>
        have hu : u = Function.const (Fin (m' + 1) × Fin (n' + 1)) (u (0, 0)) :=
          funext fun p ↦ hconst p (0, 0)
        rw [hu, rectNeumannLaplacian2D_mulVec_const_eq_zero]

/-- For every `α ≥ 0`, the shifted rectangular 2D Neumann Laplacian
`1 + α • rectNeumannLaplacian2D m n` is symmetric positive definite. -/
theorem posDef_one_add_smul_rectNeumannLaplacian2D (m n : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    (1 + α • rectNeumannLaplacian2D m n).PosDef :=
  PosDef.one.add_posSemidef ((posSemidef_rectNeumannLaplacian2D m n).smul hα)

/-- For every `α ≥ 0`, the biharmonic-shifted rectangular 2D Neumann operator
`1 + α • (rectNeumannLaplacian2D m n) ^ 2` is symmetric positive definite. -/
theorem posDef_one_add_smul_rectNeumannLaplacian2D_sq (m n : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    (1 + α • (rectNeumannLaplacian2D m n) ^ 2).PosDef := by
  have hsq : ((rectNeumannLaplacian2D m n) ^ 2).PosSemidef := by
    rw [sq]
    nth_rw 1 [← (isSymm_rectNeumannLaplacian2D m n).eq]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (rectNeumannLaplacian2D m n)
  exact PosDef.one.add_posSemidef (hsq.smul hα)

/-- Coercivity of the shifted rectangular 2D Neumann Laplacian: for `α ≥ 0`,
`u ⬝ᵥ u ≤ u ⬝ᵥ ((1 + α • rectNeumannLaplacian2D m n) *ᵥ u)`. -/
theorem dotProduct_one_add_smul_rectNeumannLaplacian2D_ge (m n : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (u : Fin m × Fin n → ℝ) :
    dotProduct u u ≤ dotProduct u ((1 + α • rectNeumannLaplacian2D m n) *ᵥ u) := by
  rw [add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hnn : 0 ≤ dotProduct u (rectNeumannLaplacian2D m n *ᵥ u) := by
    simpa only [star_trivial] using
      (posSemidef_rectNeumannLaplacian2D m n).dotProduct_mulVec_nonneg u
  linarith [mul_nonneg hα hnn]

/-- The 2D discrete Neumann Laplacian on the square grid `Fin N × Fin N`, defined uniformly for all
`N : ℕ` as `rectNeumannLaplacian2D N N`. -/
@[expose] def neumannLaplacian2D (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  rectNeumannLaplacian2D N N

/-- Forward-difference Gram expansion of `Matrix.neumannLaplacian2D`. -/
theorem neumannLaplacian2D_def (N : ℕ) :
    neumannLaplacian2D N =
      (neumannDiffX N)ᵀ * neumannDiffX N + (neumannDiffY N)ᵀ * neumannDiffY N :=
  rectNeumannLaplacian2D_eq_diff_transpose_mul_diff N N

/-- Kronecker-sum representation of `Matrix.neumannLaplacian2D N`:
`L_{2D} = 1 ⊗ₖ L_N + L_N ⊗ₖ 1`. -/
theorem neumannLaplacian2D_eq_kroneckerSum (N : ℕ) :
    neumannLaplacian2D N =
      (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ neumannLaplacian1D N +
        neumannLaplacian1D N ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) := by
  rw [neumannLaplacian2D, rectNeumannLaplacian2D_def, kroneckerSum_def, add_comm]

/-- Uniform entrywise formula for `Matrix.neumannLaplacian2D N`: on the diagonal, `0` for `N ≤ 1`
and `(boundary_x ? 1 : 2) + (boundary_y ? 1 : 2)` for `N ≥ 2`; `-1` at Manhattan-distance `1`
neighbors; and `0` elsewhere. -/
@[simp, grind =]
theorem neumannLaplacian2D_apply (N : ℕ) (p q : Fin N × Fin N) :
    neumannLaplacian2D N p q =
      if p = q then
        if N ≤ 1 then 0
        else
          (if p.1.val = 0 ∨ p.1.val + 1 = N then 1 else 2) +
            (if p.2.val = 0 ∨ p.2.val + 1 = N then 1 else 2)
      else if (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
          (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)) then -1
      else 0 := by
  rw [neumannLaplacian2D, rectNeumannLaplacian2D_apply, neumannLaplacian1D_apply,
    neumannLaplacian1D_apply]
  by_cases hpq : p = q
  · subst hpq
    simp only [ite_true]
    split_ifs <;> ring
  · have hneq : ¬ (p.1 = q.1 ∧ p.2 = q.2) := fun ⟨h1, h2⟩ ↦ hpq (Prod.ext h1 h2)
    simp only [hpq, ite_false]
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 ↦ hneq ⟨h1, h2⟩
      have h2v : p.2.val ≠ q.2.val := fun hv ↦ h2 (Fin.ext hv)
      simp only [h1, h2, h2v, ite_true, ite_false, false_and, or_false, true_and]
      split_ifs <;> ring
    · by_cases h2 : p.2 = q.2
      · have h1v : p.1.val ≠ q.1.val := fun hv ↦ h1 (Fin.ext hv)
        simp only [h1, h2, h1v, ite_true, ite_false, false_and, false_or, true_and]
        split_ifs <;> ring
      · simp only [h1, h2, ite_false, false_and, or_self, add_zero]

/-- Diagonal entry of `Matrix.neumannLaplacian2D N` vanishes when `N ≤ 1`. -/
theorem neumannLaplacian2D_diag_of_le_one {N : ℕ} (hN : N ≤ 1) (p : Fin N × Fin N) :
    neumannLaplacian2D N p p = 0 := by
  simp [neumannLaplacian2D_apply, hN]

/-- Diagonal entry of `Matrix.neumannLaplacian2D N` at a corner node equals `2` for `N ≥ 2`. -/
theorem neumannLaplacian2D_diag_corner {N : ℕ} (hN : 2 ≤ N) {p : Fin N × Fin N}
    (h1 : p.1.val = 0 ∨ p.1.val + 1 = N) (h2 : p.2.val = 0 ∨ p.2.val + 1 = N) :
    neumannLaplacian2D N p p = 2 := by
  have hnot : ¬ N ≤ 1 := by omega
  simp only [neumannLaplacian2D_apply, ite_true, hnot, ite_false, h1, h2]
  norm_num

/-- Diagonal entry of `Matrix.neumannLaplacian2D N` at a non-corner boundary edge node
equals `3`. -/
theorem neumannLaplacian2D_diag_edge {N : ℕ} {p : Fin N × Fin N}
    (hedge : ((p.1.val = 0 ∨ p.1.val + 1 = N) ∧ (0 < p.2.val ∧ p.2.val + 1 < N)) ∨
      ((p.2.val = 0 ∨ p.2.val + 1 = N) ∧ (0 < p.1.val ∧ p.1.val + 1 < N))) :
    neumannLaplacian2D N p p = 3 := by
  have hnot : ¬ N ≤ 1 := by omega
  rcases hedge with ⟨h1, h2a, h2b⟩ | ⟨h2, h1a, h1b⟩
  · have h2 : ¬ (p.2.val = 0 ∨ p.2.val + 1 = N) := by omega
    simp only [neumannLaplacian2D_apply, ite_true, hnot, ite_false, h1, h2]
    norm_num
  · have h1 : ¬ (p.1.val = 0 ∨ p.1.val + 1 = N) := by omega
    simp only [neumannLaplacian2D_apply, ite_true, hnot, ite_false, h1, h2]
    norm_num

/-- Diagonal entry of `Matrix.neumannLaplacian2D N` at a strictly interior node equals `4`. -/
theorem neumannLaplacian2D_diag_interior {N : ℕ} {p : Fin N × Fin N}
    (h1l : 0 < p.1.val) (h1r : p.1.val + 1 < N) (h2l : 0 < p.2.val) (h2r : p.2.val + 1 < N) :
    neumannLaplacian2D N p p = 4 := by
  have hnot : ¬ N ≤ 1 := by omega
  have h1 : ¬ (p.1.val = 0 ∨ p.1.val + 1 = N) := by omega
  have h2 : ¬ (p.2.val = 0 ∨ p.2.val + 1 = N) := by omega
  simp only [neumannLaplacian2D_apply, ite_true, hnot, ite_false, h1, h2]
  norm_num

/-- Off-diagonal entry of `Matrix.neumannLaplacian2D N` at Manhattan-distance `1` neighbors equals
`-1`. -/
theorem neumannLaplacian2D_apply_eq_neg_one {N : ℕ} {p q : Fin N × Fin N}
    (hdist : Int.natAbs ((p.1.val : ℤ) - q.1.val) + Int.natAbs ((p.2.val : ℤ) - q.2.val) = 1) :
    neumannLaplacian2D N p q = -1 :=
  rectNeumannLaplacian2D_apply_eq_neg_one hdist

/-- Off-diagonal entry of `Matrix.neumannLaplacian2D N` at Manhattan distance greater than `1`
vanishes. -/
theorem neumannLaplacian2D_apply_eq_zero {N : ℕ} {p q : Fin N × Fin N}
    (hdist : 1 < Int.natAbs ((p.1.val : ℤ) - q.1.val) + Int.natAbs ((p.2.val : ℤ) - q.2.val)) :
    neumannLaplacian2D N p q = 0 :=
  rectNeumannLaplacian2D_apply_eq_zero hdist

/-- `Matrix.neumannLaplacian2D N` is symmetric. -/
theorem isSymm_neumannLaplacian2D (N : ℕ) : (neumannLaplacian2D N).IsSymm :=
  isSymm_rectNeumannLaplacian2D N N

/-- `Matrix.neumannLaplacian2D N` is symmetric positive semidefinite for every `N : ℕ`. -/
theorem posSemidef_neumannLaplacian2D (N : ℕ) : (neumannLaplacian2D N).PosSemidef :=
  posSemidef_rectNeumannLaplacian2D N N

/-- Discrete 2D Neumann Dirichlet energy identity:
`u ⬝ᵥ (L_{2D} *ᵥ u) = ∑ p, (D_x *ᵥ u) p ^ 2 + ∑ q, (D_y *ᵥ u) q ^ 2`. -/
theorem dotProduct_neumannLaplacian2D_mulVec (N : ℕ) (u : Fin N × Fin N → ℝ) :
    dotProduct u (neumannLaplacian2D N *ᵥ u) =
      (∑ p : Fin N × Fin (N - 1), (neumannDiffX N *ᵥ u) p ^ 2) +
        (∑ q : Fin (N - 1) × Fin N, (neumannDiffY N *ᵥ u) q ^ 2) :=
  dotProduct_rectNeumannLaplacian2D_mulVec N N u

/-- Constant grid functions lie in the kernel of `Matrix.neumannLaplacian2D N`. -/
@[simp]
theorem neumannLaplacian2D_mulVec_const (N : ℕ) (c : ℝ) :
    neumannLaplacian2D N *ᵥ (fun _ ↦ c) = 0 :=
  rectNeumannLaplacian2D_mulVec_const_eq_zero N N c

/-- Discrete 2D Neumann conservation law: the entries of `neumannLaplacian2D N *ᵥ u` sum to `0`.
-/
theorem sum_neumannLaplacian2D_mulVec (N : ℕ) (u : Fin N × Fin N → ℝ) :
    ∑ p : Fin N × Fin N, (neumannLaplacian2D N *ᵥ u) p = 0 :=
  sum_rectNeumannLaplacian2D_mulVec N N u

/-- Exact kernel characterization of `Matrix.neumannLaplacian2D N`:
`L_{2D} *ᵥ u = 0` if and only if `u` is constant on `Fin N × Fin N`. -/
theorem neumannLaplacian2D_mulVec_eq_zero_iff (N : ℕ) (u : Fin N × Fin N → ℝ) :
    neumannLaplacian2D N *ᵥ u = 0 ↔ ∀ p q : Fin N × Fin N, u p = u q :=
  rectNeumannLaplacian2D_mulVec_eq_zero_iff N N u

/-- For every `α ≥ 0`, the shifted 2D Neumann Laplacian `1 + α • neumannLaplacian2D N` is
symmetric positive definite. -/
theorem posDef_one_add_smul_neumannLaplacian2D (N : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    (1 + α • neumannLaplacian2D N).PosDef :=
  posDef_one_add_smul_rectNeumannLaplacian2D N N hα

/-- For every `α ≥ 0`, the biharmonic-shifted 2D Neumann operator
`1 + α • (neumannLaplacian2D N) ^ 2` is symmetric positive definite. -/
theorem posDef_one_add_smul_neumannLaplacian2D_sq (N : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    (1 + α • (neumannLaplacian2D N) ^ 2).PosDef :=
  posDef_one_add_smul_rectNeumannLaplacian2D_sq N N hα

/-- Coercivity of the shifted 2D Neumann Laplacian: for `α ≥ 0`,
`u ⬝ᵥ u ≤ u ⬝ᵥ ((1 + α • neumannLaplacian2D N) *ᵥ u)`. -/
theorem dotProduct_one_add_smul_neumannLaplacian2D_ge (N : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (u : Fin N × Fin N → ℝ) :
    dotProduct u u ≤ dotProduct u ((1 + α • neumannLaplacian2D N) *ᵥ u) :=
  dotProduct_one_add_smul_rectNeumannLaplacian2D_ge N N hα u

end NeumannLaplacian2D

/-! ### 3. Energy Bounds and 2D Tensor DCT-II Spectral Theory -/

section EnergyAndSpectrum2D

private lemma sum_sq_diff_fin_le (N : ℕ) (v : Fin N → ℝ) :
    ∑ j : Fin (N - 1), (v ⟨j.val + 1, by omega⟩ - v ⟨j.val, by omega⟩) ^ 2 ≤
      4 * ∑ k : Fin N, v k ^ 2 := by
  cases N with
  | zero => simp
  | succ n =>
    have hpt : ∀ j : Fin n,
        (v ⟨j.val + 1, by omega⟩ - v ⟨j.val, by omega⟩) ^ 2 ≤
          2 * v j.succ ^ 2 + 2 * v j.castSucc ^ 2 := fun j ↦ by
      have h1 : (⟨j.val + 1, by omega⟩ : Fin (n + 1)) = j.succ := rfl
      have h2 : (⟨j.val, by omega⟩ : Fin (n + 1)) = j.castSucc := rfl
      rw [h1, h2]
      nlinarith [sq_nonneg (v j.succ + v j.castSucc)]
    have hsucc : ∑ j : Fin n, v j.succ ^ 2 ≤ ∑ k : Fin (n + 1), v k ^ 2 := by
      rw [Fin.sum_univ_succ]
      linarith [sq_nonneg (v 0)]
    have hcast : ∑ j : Fin n, v j.castSucc ^ 2 ≤ ∑ k : Fin (n + 1), v k ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      linarith [sq_nonneg (v (Fin.last n))]
    calc ∑ j : Fin n, (v ⟨j.val + 1, by omega⟩ - v ⟨j.val, by omega⟩) ^ 2
        ≤ ∑ j : Fin n, (2 * v j.succ ^ 2 + 2 * v j.castSucc ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hpt j
      _ = 2 * (∑ j : Fin n, v j.succ ^ 2) + 2 * (∑ j : Fin n, v j.castSucc ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 4 * ∑ k : Fin (n + 1), v k ^ 2 := by linarith

/-- Sharp discrete `L²` energy bound for `Matrix.rectNeumannDiffX m n`:
`∑ p, (rectNeumannDiffX m n *ᵥ u) p ^ 2 ≤ 4 * ∑ q, u q ^ 2`. -/
theorem sum_sq_rectNeumannDiffX_mulVec_le (m n : ℕ) (u : Fin m × Fin n → ℝ) :
    ∑ p : Fin m × Fin (n - 1), (rectNeumannDiffX m n *ᵥ u) p ^ 2 ≤
      4 * ∑ q : Fin m × Fin n, u q ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp_rw [rectNeumannDiffX_mulVec]
  exact sum_sq_diff_fin_le n (fun j ↦ u (i, j))

/-- Sharp discrete `L²` energy bound for `Matrix.rectNeumannDiffY m n`:
`∑ p, (rectNeumannDiffY m n *ᵥ u) p ^ 2 ≤ 4 * ∑ q, u q ^ 2`. -/
theorem sum_sq_rectNeumannDiffY_mulVec_le (m n : ℕ) (u : Fin m × Fin n → ℝ) :
    ∑ p : Fin (m - 1) × Fin n, (rectNeumannDiffY m n *ᵥ u) p ^ 2 ≤
      4 * ∑ q : Fin m × Fin n, u q ^ 2 := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp_rw [rectNeumannDiffY_mulVec]
  exact sum_sq_diff_fin_le m (fun i ↦ u (i, j))

/-- Sharp quadratic-form upper bound for `Matrix.rectNeumannLaplacian2D m n`:
`u ⬝ᵥ (L_{m,n} *ᵥ u) ≤ 8 * (u ⬝ᵥ u)`. -/
theorem dotProduct_rectNeumannLaplacian2D_mulVec_le (m n : ℕ) (u : Fin m × Fin n → ℝ) :
    dotProduct u (rectNeumannLaplacian2D m n *ᵥ u) ≤ 8 * dotProduct u u := by
  rw [dotProduct_rectNeumannLaplacian2D_mulVec]
  have hdot : dotProduct u u = ∑ q : Fin m × Fin n, u q ^ 2 := by simp only [dotProduct, sq]
  rw [hdot]
  linarith [sum_sq_rectNeumannDiffX_mulVec_le m n u, sum_sq_rectNeumannDiffY_mulVec_le m n u]

/-- Sharp discrete `L²` energy bound for `Matrix.neumannDiffX N`:
`∑ p, (neumannDiffX N *ᵥ u) p ^ 2 ≤ 4 * ∑ q, u q ^ 2`. -/
theorem sum_sq_neumannDiffX_mulVec_le (N : ℕ) (u : Fin N × Fin N → ℝ) :
    ∑ p : Fin N × Fin (N - 1), (neumannDiffX N *ᵥ u) p ^ 2 ≤
      4 * ∑ q : Fin N × Fin N, u q ^ 2 :=
  sum_sq_rectNeumannDiffX_mulVec_le N N u

/-- Sharp discrete `L²` energy bound for `Matrix.neumannDiffY N`:
`∑ p, (neumannDiffY N *ᵥ u) p ^ 2 ≤ 4 * ∑ q, u q ^ 2`. -/
theorem sum_sq_neumannDiffY_mulVec_le (N : ℕ) (u : Fin N × Fin N → ℝ) :
    ∑ p : Fin (N - 1) × Fin N, (neumannDiffY N *ᵥ u) p ^ 2 ≤
      4 * ∑ q : Fin N × Fin N, u q ^ 2 :=
  sum_sq_rectNeumannDiffY_mulVec_le N N u

/-- Sharp quadratic-form upper bound for `Matrix.neumannLaplacian2D N`:
`u ⬝ᵥ (L_{2D} *ᵥ u) ≤ 8 * (u ⬝ᵥ u)`. -/
theorem dotProduct_neumannLaplacian2D_mulVec_le (N : ℕ) (u : Fin N × Fin N → ℝ) :
    dotProduct u (neumannLaplacian2D N *ᵥ u) ≤ 8 * dotProduct u u :=
  dotProduct_rectNeumannLaplacian2D_mulVec_le N N u

/-- The `(k₁, k₂)`-th eigenvalue of `Matrix.rectNeumannLaplacian2D m n`:
`λ_{k₁, k₂} = λ_{k₁}(L_m) + λ_{k₂}(L_n)`. -/
@[expose] noncomputable def rectNeumannLaplacian2DEig (m n : ℕ) (k : Fin m × Fin n) : ℝ :=
  neumannLaplacian1DEig m k.1 + neumannLaplacian1DEig n k.2

/-- Definitional unfolding of `Matrix.rectNeumannLaplacian2DEig`. -/
theorem rectNeumannLaplacian2DEig_def (m n : ℕ) (k : Fin m × Fin n) :
    rectNeumannLaplacian2DEig m n k =
      neumannLaplacian1DEig m k.1 + neumannLaplacian1DEig n k.2 :=
  rfl

/-- The zero-frequency 2D Neumann eigenvalue vanishes: `λ_{(0, 0)} = 0`. -/
@[simp]
theorem rectNeumannLaplacian2DEig_zero (m n : ℕ) [NeZero m] [NeZero n] :
    rectNeumannLaplacian2DEig m n 0 = 0 := by
  simp [rectNeumannLaplacian2DEig_def]

/-- Every 2D Neumann eigenvalue is nonnegative. -/
theorem rectNeumannLaplacian2DEig_nonneg (m n : ℕ) (k : Fin m × Fin n) :
    0 ≤ rectNeumannLaplacian2DEig m n k :=
  add_nonneg (neumannLaplacian1DEig_nonneg m k.1) (neumannLaplacian1DEig_nonneg n k.2)

/-- Sharp spectral upper bound: every 2D Neumann eigenvalue satisfies `λ_k < 8`. -/
theorem rectNeumannLaplacian2DEig_lt_eight (m n : ℕ) (k : Fin m × Fin n) :
    rectNeumannLaplacian2DEig m n k < 8 := by
  rw [rectNeumannLaplacian2DEig_def]
  linarith [neumannLaplacian1DEig_lt_four m k.1, neumannLaplacian1DEig_lt_four n k.2]

/-- Every nonzero rectangular 2D Neumann frequency mode has a strictly positive eigenvalue:
`k ≠ 0 → 0 < λ_k(L_{m,n})`. -/
theorem rectNeumannLaplacian2DEig_pos {m n : ℕ} [NeZero m] [NeZero n] {k : Fin m × Fin n}
    (hk : k ≠ 0) : 0 < rectNeumannLaplacian2DEig m n k := by
  rw [rectNeumannLaplacian2DEig_def]
  by_cases h1 : k.1 = 0
  · have h2 : k.2 ≠ 0 := fun h2 ↦ hk (Prod.ext h1 h2)
    exact add_pos_of_nonneg_of_pos (neumannLaplacian1DEig_nonneg m k.1)
      (neumannLaplacian1DEig_pos_of_ne_zero h2)
  · exact add_pos_of_pos_of_nonneg (neumannLaplacian1DEig_pos_of_ne_zero h1)
      (neumannLaplacian1DEig_nonneg n k.2)

/-- Characterization of the zero rectangular 2D Neumann eigenvalue:
`λ_k(L_{m,n}) = 0 ↔ k = 0`. -/
theorem rectNeumannLaplacian2DEig_eq_zero_iff {m n : ℕ} [NeZero m] [NeZero n]
    {k : Fin m × Fin n} : rectNeumannLaplacian2DEig m n k = 0 ↔ k = 0 :=
  ⟨fun h0 ↦ by by_contra hk; exact (rectNeumannLaplacian2DEig_pos hk).ne' h0,
    fun h ↦ h ▸ rectNeumannLaplacian2DEig_zero m n⟩

/-- The two-dimensional orthonormal DCT-II eigenvector matrix `C_m ⊗ₖ C_n` on `Fin m × Fin n`. -/
@[expose] noncomputable def rectDctTwoMatrix2D (m n : ℕ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  dctTwoMatrix m ⊗ₖ dctTwoMatrix n

/-- Definitional unfolding of `Matrix.rectDctTwoMatrix2D`. -/
theorem rectDctTwoMatrix2D_def (m n : ℕ) :
    rectDctTwoMatrix2D m n = dctTwoMatrix m ⊗ₖ dctTwoMatrix n :=
  rfl

/-- Entry formula for `Matrix.rectDctTwoMatrix2D`. -/
@[simp, grind =]
theorem rectDctTwoMatrix2D_apply (m n : ℕ) (i j : Fin m × Fin n) :
    rectDctTwoMatrix2D m n i j = dctTwoMatrix m i.1 j.1 * dctTwoMatrix n i.2 j.2 :=
  rfl

/-- Row orthonormality of `Matrix.rectDctTwoMatrix2D m n`: `C_{m,n} * C_{m,n}ᵀ = 1`. -/
@[simp]
theorem rectDctTwoMatrix2D_mul_transpose (m n : ℕ) :
    rectDctTwoMatrix2D m n * (rectDctTwoMatrix2D m n)ᵀ = 1 := by
  rw [rectDctTwoMatrix2D_def, transpose_kronecker, ← mul_kronecker_mul, dctTwoMatrix_mul_transpose,
    dctTwoMatrix_mul_transpose, one_kronecker_one]

/-- Column orthonormality of `Matrix.rectDctTwoMatrix2D m n`: `C_{m,n}ᵀ * C_{m,n} = 1`. -/
@[simp]
theorem rectDctTwoMatrix2D_transpose_mul_self (m n : ℕ) :
    (rectDctTwoMatrix2D m n)ᵀ * rectDctTwoMatrix2D m n = 1 :=
  mul_eq_one_comm.mp (rectDctTwoMatrix2D_mul_transpose m n)

/-- `Matrix.rectDctTwoMatrix2D m n` belongs to the real orthogonal group `O(m n)`. -/
theorem rectDctTwoMatrix2D_mem_orthogonalGroup (m n : ℕ) :
    rectDctTwoMatrix2D m n ∈ orthogonalGroup (Fin m × Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff, rectDctTwoMatrix2D_mul_transpose]

/-- `Matrix.rectDctTwoMatrix2D m n` is invertible (`IsUnit`). -/
theorem isUnit_rectDctTwoMatrix2D (m n : ℕ) : IsUnit (rectDctTwoMatrix2D m n) :=
  ⟨⟨rectDctTwoMatrix2D m n, (rectDctTwoMatrix2D m n)ᵀ, rectDctTwoMatrix2D_mul_transpose m n,
    rectDctTwoMatrix2D_transpose_mul_self m n⟩, rfl⟩

/-- The matrix inverse of `Matrix.rectDctTwoMatrix2D m n` equals its transpose. -/
@[simp]
theorem rectDctTwoMatrix2D_inv (m n : ℕ) :
    (rectDctTwoMatrix2D m n)⁻¹ = (rectDctTwoMatrix2D m n)ᵀ :=
  inv_eq_right_inv (rectDctTwoMatrix2D_mul_transpose m n)

/-- **Exact 2D DCT-II spectral diagonalization of `Matrix.rectNeumannLaplacian2D`**:
`L_{m,n} = C_{m,n} * diagonal (rectNeumannLaplacian2DEig m n) * C_{m,n}ᵀ`. -/
theorem rectNeumannLaplacian2D_eq_rectDctTwoMatrix2D_mul_diagonal (m n : ℕ) :
    rectNeumannLaplacian2D m n =
      rectDctTwoMatrix2D m n * diagonal (rectNeumannLaplacian2DEig m n) *
        (rectDctTwoMatrix2D m n)ᵀ := by
  let Cm := dctTwoMatrix m
  let Cn := dctTwoMatrix n
  let Dm := diagonal (neumannLaplacian1DEig m)
  let Dn := diagonal (neumannLaplacian1DEig n)
  have h1 : neumannLaplacian1D m ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) =
      (Cm ⊗ₖ Cn) * (Dm ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) * (Cmᵀ ⊗ₖ Cnᵀ) := by
    rw [neumannLaplacian1D_eq_dctTwoMatrix_mul_diagonal m]
    nth_rw 1 [← dctTwoMatrix_mul_transpose n]
    dsimp only [Cm, Cn, Dm]
    nth_rw 1 [← Matrix.mul_one (dctTwoMatrix n)]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one]
  have h2 : (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ neumannLaplacian1D n =
      (Cm ⊗ₖ Cn) * ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Dn) * (Cmᵀ ⊗ₖ Cnᵀ) := by
    rw [neumannLaplacian1D_eq_dctTwoMatrix_mul_diagonal n]
    nth_rw 1 [← dctTwoMatrix_mul_transpose m]
    dsimp only [Cm, Cn, Dn]
    nth_rw 1 [← Matrix.mul_one (dctTwoMatrix m)]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one]
  have hdiag : Dm ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
      (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Dn = diagonal (rectNeumannLaplacian2DEig m n) := by
    rw [← diagonal_one, ← diagonal_one, diagonal_kronecker_diagonal, diagonal_kronecker_diagonal,
      diagonal_add]
    congr 1
    ext k
    simp [rectNeumannLaplacian2DEig_def]
  rw [rectNeumannLaplacian2D_def, kroneckerSum_def, h1, h2, ← Matrix.add_mul, ← Matrix.mul_add,
    hdiag, rectDctTwoMatrix2D_def, transpose_kronecker]

/-- Eigenvector matrix equation for the rectangular 2D discrete Neumann Laplacian:
`L_{m,n} * C_{m,n} = C_{m,n} * diagonal (rectNeumannLaplacian2DEig m n)`. -/
theorem rectNeumannLaplacian2D_mul_rectDctTwoMatrix2D (m n : ℕ) :
    rectNeumannLaplacian2D m n * rectDctTwoMatrix2D m n =
      rectDctTwoMatrix2D m n * diagonal (rectNeumannLaplacian2DEig m n) := by
  calc rectNeumannLaplacian2D m n * rectDctTwoMatrix2D m n
      = rectDctTwoMatrix2D m n * diagonal (rectNeumannLaplacian2DEig m n) *
          ((rectDctTwoMatrix2D m n)ᵀ * rectDctTwoMatrix2D m n) := by
          rw [rectNeumannLaplacian2D_eq_rectDctTwoMatrix2D_mul_diagonal, Matrix.mul_assoc]
    _ = rectDctTwoMatrix2D m n * diagonal (rectNeumannLaplacian2DEig m n) := by
          rw [rectDctTwoMatrix2D_transpose_mul_self, Matrix.mul_one]

/-- The `k`-th 2D DCT-II eigenvalue of `Matrix.neumannLaplacian2D N`:
`λ_k(L_{2D}) = λ_{k.1}(L_N) + λ_{k.2}(L_N)`. -/
@[expose] noncomputable def neumannLaplacian2DEig (N : ℕ) (k : Fin N × Fin N) : ℝ :=
  rectNeumannLaplacian2DEig N N k

/-- Definitional expansion of `Matrix.neumannLaplacian2DEig`. -/
theorem neumannLaplacian2DEig_def (N : ℕ) (k : Fin N × Fin N) :
    neumannLaplacian2DEig N k = neumannLaplacian1DEig N k.1 + neumannLaplacian1DEig N k.2 :=
  rfl

/-- The zero-frequency 2D Neumann eigenvalue vanishes for `[NeZero N]`:
`λ_{(0,0)}(L_{2D}) = 0`. -/
@[simp]
theorem neumannLaplacian2DEig_zero (N : ℕ) [NeZero N] : neumannLaplacian2DEig N 0 = 0 :=
  rectNeumannLaplacian2DEig_zero N N

/-- Every eigenvalue `Matrix.neumannLaplacian2DEig N k` is nonnegative. -/
theorem neumannLaplacian2DEig_nonneg (N : ℕ) (k : Fin N × Fin N) :
    0 ≤ neumannLaplacian2DEig N k :=
  rectNeumannLaplacian2DEig_nonneg N N k

/-- Strict spectral upper bound: every eigenvalue of `Matrix.neumannLaplacian2D N` satisfies
`λ_k(L_{2D}) < 8`. -/
theorem neumannLaplacian2DEig_lt_eight (N : ℕ) (k : Fin N × Fin N) :
    neumannLaplacian2DEig N k < 8 :=
  rectNeumannLaplacian2DEig_lt_eight N N k

/-- Every nonzero 2D Neumann frequency mode has a strictly positive eigenvalue:
`k ≠ 0 → 0 < λ_k(L_{2D})`. -/
theorem neumannLaplacian2DEig_pos {N : ℕ} [NeZero N] {k : Fin N × Fin N} (hk : k ≠ 0) :
    0 < neumannLaplacian2DEig N k :=
  rectNeumannLaplacian2DEig_pos hk

/-- Characterization of the zero 2D Neumann eigenvalue: `λ_k(L_{2D}) = 0 ↔ k = 0`. -/
theorem neumannLaplacian2DEig_eq_zero_iff {N : ℕ} [NeZero N] {k : Fin N × Fin N} :
    neumannLaplacian2DEig N k = 0 ↔ k = 0 :=
  rectNeumannLaplacian2DEig_eq_zero_iff

/-- The `N² × N²` orthonormal 2D tensor Discrete Cosine Transform Type II (DCT-II) eigenvector
matrix `C_{2D} = C_N ⊗ₖ C_N`. -/
@[expose] noncomputable def dctTwoMatrix2D (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  rectDctTwoMatrix2D N N

/-- Definitional expansion of `Matrix.dctTwoMatrix2D`. -/
theorem dctTwoMatrix2D_def (N : ℕ) :
    dctTwoMatrix2D N = dctTwoMatrix N ⊗ₖ dctTwoMatrix N :=
  rfl

/-- Entrywise formula for `Matrix.dctTwoMatrix2D`:
`C_{2D} j k = C_N j.1 k.1 * C_N j.2 k.2`. -/
@[grind =]
theorem dctTwoMatrix2D_apply (N : ℕ) (j k : Fin N × Fin N) :
    dctTwoMatrix2D N j k = dctTwoMatrix N j.1 k.1 * dctTwoMatrix N j.2 k.2 :=
  rfl

/-- Column orthonormality of the 2D tensor DCT-II matrix: `C_{2D}ᵀ * C_{2D} = 1`. -/
@[simp]
theorem dctTwoMatrix2D_transpose_mul_self (N : ℕ) :
    (dctTwoMatrix2D N)ᵀ * dctTwoMatrix2D N = 1 :=
  rectDctTwoMatrix2D_transpose_mul_self N N

/-- Row orthonormality of the 2D tensor DCT-II matrix: `C_{2D} * C_{2D}ᵀ = 1`. -/
@[simp]
theorem dctTwoMatrix2D_mul_transpose (N : ℕ) :
    dctTwoMatrix2D N * (dctTwoMatrix2D N)ᵀ = 1 :=
  rectDctTwoMatrix2D_mul_transpose N N

/-- `Matrix.dctTwoMatrix2D N` belongs to the real orthogonal group `O(N²)`. -/
theorem dctTwoMatrix2D_mem_orthogonalGroup (N : ℕ) :
    dctTwoMatrix2D N ∈ orthogonalGroup (Fin N × Fin N) ℝ :=
  rectDctTwoMatrix2D_mem_orthogonalGroup N N

/-- `Matrix.dctTwoMatrix2D N` is invertible (`IsUnit`). -/
theorem isUnit_dctTwoMatrix2D (N : ℕ) : IsUnit (dctTwoMatrix2D N) :=
  isUnit_rectDctTwoMatrix2D N N

/-- The inverse of `Matrix.dctTwoMatrix2D N` equals its transpose. -/
@[simp]
theorem dctTwoMatrix2D_inv (N : ℕ) : (dctTwoMatrix2D N)⁻¹ = (dctTwoMatrix2D N)ᵀ :=
  rectDctTwoMatrix2D_inv N N

/-- Eigenvector matrix equation for the 2D discrete Neumann Laplacian:
`L_{2D} * C_{2D} = C_{2D} * diagonal (neumannLaplacian2DEig N)`. -/
theorem neumannLaplacian2D_mul_dctTwoMatrix2D (N : ℕ) :
    neumannLaplacian2D N * dctTwoMatrix2D N =
      dctTwoMatrix2D N * diagonal (neumannLaplacian2DEig N) :=
  rectNeumannLaplacian2D_mul_rectDctTwoMatrix2D N N

/-- **Exact 2D tensor DCT-II spectral diagonalization of `Matrix.neumannLaplacian2D`**:
`L_{2D} = C_{2D} * diagonal (neumannLaplacian2DEig N) * C_{2D}ᵀ`. -/
theorem neumannLaplacian2D_eq_dctTwoMatrix2D_mul_diagonal (N : ℕ) :
    neumannLaplacian2D N =
      dctTwoMatrix2D N * diagonal (neumannLaplacian2DEig N) * (dctTwoMatrix2D N)ᵀ :=
  rectNeumannLaplacian2D_eq_rectDctTwoMatrix2D_mul_diagonal N N

end EnergyAndSpectrum2D

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `Fin 1`, `Fin 2`, and `Fin 3` -/

section Witnesses2D

/-- On a `1 × 1` grid (`N = 1`), `Matrix.neumannLaplacian2D 1` vanishes identically. -/
theorem neumannLaplacian2D_one_eq_zero : neumannLaplacian2D 1 = 0 := by
  rw [neumannLaplacian2D_eq_kroneckerSum, neumannLaplacian1D_one, kronecker_zero, zero_kronecker,
    add_zero]

/-- Sharpness witness on `Fin 2 × Fin 2`: `Matrix.neumannLaplacian2D 2` is positive semidefinite
(`posSemidef_neumannLaplacian2D 2`) but NOT positive definite. -/
theorem not_posDef_neumannLaplacian2D_two : ¬ (neumannLaplacian2D 2).PosDef := by
  intro hpd
  have hne : (fun _ : Fin 2 × Fin 2 ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦
    one_ne_zero (congrFun h0 (0, 0))
  have hpos := hpd.dotProduct_mulVec_pos hne
  rw [neumannLaplacian2D_mulVec_const, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Non-vacuity witness on `Fin 2 × Fin 2`: the implicit biharmonic-shifted operator
`1 + (1 / 4) • (neumannLaplacian2D 2) ^ 2` is symmetric positive definite. -/
theorem posDef_one_add_quarter_neumannLaplacian2D_sq_two :
    (1 + (1 / 4 : ℝ) • (neumannLaplacian2D 2) ^ 2).PosDef :=
  posDef_one_add_smul_neumannLaplacian2D_sq 2 (by norm_num)

/-- Corner, boundary-edge, and interior diagonal witness on `Fin 3 × Fin 3`:
corner `(0, 0)` has entry `2`, boundary edge `(0, 1)` has entry `3`, and interior `(1, 1)` has
entry `4`. -/
theorem neumannLaplacian2D_three_diag :
    neumannLaplacian2D 3 (0, 0) (0, 0) = 2 ∧
      neumannLaplacian2D 3 (0, 1) (0, 1) = 3 ∧
      neumannLaplacian2D 3 (1, 1) (1, 1) = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · exact neumannLaplacian2D_diag_corner (by decide) (Or.inl rfl) (Or.inl rfl)
  · exact neumannLaplacian2D_diag_edge (Or.inl ⟨Or.inl rfl, by decide, by decide⟩)
  · exact neumannLaplacian2D_diag_interior (by decide) (by decide) (by decide) (by decide)

private theorem neumannLaplacian2DEig_three_witness :
    neumannLaplacian2DEig 3 (0, 0) = 0 ∧
      neumannLaplacian2DEig 3 (0, 1) = 1 ∧
      neumannLaplacian2DEig 3 (1, 1) = 2 ∧
      neumannLaplacian2DEig 3 (0, 2) = 3 ∧
      neumannLaplacian2DEig 3 (1, 2) = 4 ∧
      neumannLaplacian2DEig 3 (2, 2) = 6 := by
  obtain ⟨h0, h1, h2, -, -⟩ := neumannLaplacian1D_three_eigenpairs
  simp only [neumannLaplacian2DEig_def, h0, h1, h2]
  norm_num

end Witnesses2D

end Matrix
