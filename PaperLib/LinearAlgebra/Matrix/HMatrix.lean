/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.SmallGain

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# H-Matrices, Ostrowski Comparison Matrices, and Jacobi Contractions

Theory of entrywise absolute-value matrices, Ostrowski comparison matrices, Jacobi splittings,
and H-matrices over seminormed rings, normed fields, and `RCLike` scalar fields:

1. **Entrywise modulus & Perron domination**: `Matrix.entrywiseAbs`, submultiplicativity,
   `Matrix.perronRoot_le_perronRoot_entrywiseAbs`,
   `Matrix.toReal_spectralRadius_le_perronRoot_entrywiseAbs`,
   `Matrix.perronRoot_entrywiseAbs_le_of_pos_vecMul_le`,
   `Matrix.exists_pos_vecMul_lt_of_perronRoot_lt`, and
   `Matrix.exists_pos_vecMul_eq_perronRoot_of_isIrreducible`.
2. **Ostrowski comparison matrix**: `Matrix.comparisonMatrix`, Z-matrix property, algebraic
   identities, `Matrix.comparisonMatrix_mulVec_abs_le`, and diagonal-dominance equivalences.
3. **Jacobi splitting**: `Matrix.jacobiDiag`, `Matrix.jacobiOffDiag`, `Matrix.jacobiIter`,
   `Matrix.comparisonMatrix_eq_diag_mul_one_sub_entrywiseAbs_jacobiIter`, and
   `Matrix.entrywiseAbs_relaxedJacobi_eq`.
4. **H-matrices & characterizations**: `Matrix.IsHMatrix`, closure and scaling laws,
   `Matrix.isHMatrix_tfae` (generalized row/column diagonal dominance `vectors_for_H`, monotone
   comparison inverse, and comparison P-matrix) with explicit `A.comparisonMatrix⁻¹ *ᵥ 1` and
   `1 ᵥ* A.comparisonMatrix⁻¹` witnesses, Jacobi spectral-radius / Neumann characterization, and
   relaxed Jacobi Perron-root bounds.
5. **Ostrowski theorems & sufficient criteria**: `Matrix.IsHMatrix.isUnit`,
   `Matrix.IsHMatrix.det_ne_zero`, `Matrix.IsHMatrix.norm_inv_apply_le`,
   `Matrix.IsHMatrix.det_comparisonMatrix_le_norm_det`, strict and Taussky diagonal dominance,
   Stieltjes matrices, and `Matrix.isHMatrix_finTwo_iff`.
6. **Separation witnesses**: non-diagonally-dominant `2 × 2` real and complex H-matrices, an
   invertible `2 × 2` non-H-matrix, a `3 × 3` positive-definite non-H-matrix, and a
   `[Nontrivial]` non-H-matrix witness.

## References

* Andreas Frommer, Daniel B. Szyld, *On the Convergence of Randomized and Greedy Relaxation
  Schemes for Solving Nonsingular Linear Systems of Equations*, arXiv:2209.03757 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Matrix NNReal ENNReal Topology

namespace Matrix

/-! ### 1. Entrywise modulus and Perron domination -/

section EntrywiseAbs

section Basic
variable {m n R : Type*} [Norm R]

/-- Entrywise modulus `|A|` of a matrix `A : Matrix m n R`, defined by `(i, j) ↦ ‖A i j‖`. -/
noncomputable def entrywiseAbs (A : Matrix m n R) : Matrix m n ℝ := fun i j ↦ ‖A i j‖

theorem entrywiseAbs_def (A : Matrix m n R) : A.entrywiseAbs = fun i j ↦ ‖A i j‖ := rfl

@[simp, grind =]
theorem entrywiseAbs_apply (A : Matrix m n R) (i : m) (j : n) :
    A.entrywiseAbs i j = ‖A i j‖ := rfl

@[simp]
theorem entrywiseAbs_transpose (A : Matrix m n R) : Aᵀ.entrywiseAbs = A.entrywiseAbsᵀ := rfl

@[simp]
theorem entrywiseAbs_submatrix {m' n' : Type*} (A : Matrix m n R) (f : m' → m) (g : n' → n) :
    (A.submatrix f g).entrywiseAbs = A.entrywiseAbs.submatrix f g := rfl

end Basic

section Seminormed
variable {m n k R : Type*}

@[simp]
theorem entrywiseAbs_conjTranspose [SeminormedAddCommGroup R] [StarAddMonoid R] [NormedStarGroup R]
    (A : Matrix m n R) : Aᴴ.entrywiseAbs = A.entrywiseAbsᵀ := by
  ext i j; simp [entrywiseAbs_apply, norm_star]

theorem entrywiseAbs_isEntrywiseNonneg [SeminormedAddCommGroup R] (A : Matrix n n R) :
    A.entrywiseAbs.IsEntrywiseNonneg := fun _ _ ↦ norm_nonneg _

@[simp]
theorem entrywiseAbs_zero [SeminormedAddCommGroup R] : (0 : Matrix m n R).entrywiseAbs = 0 := by
  ext i j; simp

@[simp]
theorem entrywiseAbs_neg [SeminormedAddCommGroup R] (A : Matrix m n R) :
    (-A).entrywiseAbs = A.entrywiseAbs := by
  ext i j; simp

@[simp]
theorem entrywiseAbs_one [DecidableEq n] [SeminormedAddCommGroup R] [One R] [NormOneClass R] :
    (1 : Matrix n n R).entrywiseAbs = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

@[simp]
theorem entrywiseAbs_diagonal [DecidableEq n] [SeminormedAddCommGroup R] (d : n → R) :
    (diagonal d).entrywiseAbs = diagonal fun i ↦ ‖d i‖ := by
  ext i j; by_cases hij : i = j <;> simp [hij]

theorem entrywiseAbs_smul {K : Type*} [Norm K] [Norm R] [SMul K R] [NormSMulClass K R]
    (c : K) (A : Matrix m n R) : (c • A).entrywiseAbs = ‖c‖ • A.entrywiseAbs := by
  ext i j; simp [norm_smul]

theorem entrywiseAbs_eq_self_of_isEntrywiseNonneg {A : Matrix n n ℝ}
    (hA : A.IsEntrywiseNonneg) : A.entrywiseAbs = A := by
  ext i j; simp [Real.norm_of_nonneg (hA i j)]

theorem entrywiseAbs_add_le [SeminormedAddCommGroup R] (A B : Matrix m n R) (i : m) (j : n) :
    (A + B).entrywiseAbs i j ≤ A.entrywiseAbs i j + B.entrywiseAbs i j :=
  norm_add_le (A i j) (B i j)

theorem entrywiseAbs_mul_le [Fintype n] [SeminormedRing R]
    (A : Matrix m n R) (B : Matrix n k R) (i : m) (l : k) :
    (A * B).entrywiseAbs i l ≤ (A.entrywiseAbs * B.entrywiseAbs) i l := by
  simp only [entrywiseAbs_apply, Matrix.mul_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _)

theorem entrywiseAbs_pow_le [Fintype n] [DecidableEq n] [SeminormedRing R] [NormOneClass R]
    (A : Matrix n n R) (p : ℕ) (i j : n) :
    (A ^ p).entrywiseAbs i j ≤ (A.entrywiseAbs ^ p) i j := by
  induction p generalizing i j with
  | zero => by_cases hij : i = j <;> simp [hij]
  | succ p ih =>
    rw [pow_succ, pow_succ]
    refine (entrywiseAbs_mul_le (A ^ p) A i j).trans ?_
    simp only [Matrix.mul_apply]
    exact Finset.sum_le_sum fun l _ ↦
      mul_le_mul_of_nonneg_right (ih i l) (A.entrywiseAbs_isEntrywiseNonneg l j)

theorem entrywiseAbs_mulVec_le [Fintype n] [SeminormedRing R]
    (A : Matrix m n R) (x : n → R) (i : m) :
    ‖(A *ᵥ x) i‖ ≤ (A.entrywiseAbs *ᵥ fun j ↦ ‖x j‖) i := by
  simp only [mulVec, dotProduct, entrywiseAbs_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _)

/-- The Perron root of a real square matrix is bounded above by that of its entrywise modulus. -/
theorem perronRoot_le_perronRoot_entrywiseAbs [Fintype n] (A : Matrix n n ℝ) :
    perronRoot A ≤ perronRoot A.entrywiseAbs := by
  rw [perronRoot_def]
  exact toReal_spectralRadius_le_perronRoot_of_norm_le fun i j ↦ by simp [entrywiseAbs_apply]

/-- The complex spectral radius of a complex square matrix is bounded above by the Perron root of
its entrywise modulus. -/
theorem toReal_spectralRadius_le_perronRoot_entrywiseAbs [Fintype n] (A : Matrix n n ℂ) :
    (spectralRadius ℂ A).toReal ≤ perronRoot A.entrywiseAbs :=
  toReal_spectralRadius_le_perronRoot_of_norm_le fun i j ↦ by simp [entrywiseAbs_apply]

/-- Left Collatz–Wielandt upper bound: if `u > 0` satisfies `u ᵥ* A.entrywiseAbs ≤ c • u` with
`0 ≤ c`, then `perronRoot A.entrywiseAbs ≤ c`. -/
theorem perronRoot_entrywiseAbs_le_of_pos_vecMul_le [Fintype n] [SeminormedAddCommGroup R]
    {A : Matrix n n R} {u : n → ℝ} (hu : ∀ i, 0 < u i) {c : ℝ} (hc : 0 ≤ c)
    (hAu : ∀ j, (u ᵥ* A.entrywiseAbs) j ≤ c * u j) :
    perronRoot A.entrywiseAbs ≤ c := by
  rcases isEmpty_or_nonempty n with _ | _
  · rw [perronRoot_eq_zero_of_isEmpty]; exact hc
  · rw [← perronRoot_transpose]
    refine (perronRoot_le_collatzQuotient A.entrywiseAbs_isEntrywiseNonneg.transpose hu).trans ?_
    rw [collatzQuotient_def, Finset.sup'_le_iff]
    intro j _; rw [div_le_iff₀ (hu j), mulVec_transpose]; exact hAu j

/-- For `perronRoot M.entrywiseAbs < γ`, the transpose Perron resolvent weight gives `u > 0` with
`u ᵥ* M.entrywiseAbs < γ • u`. -/
theorem exists_pos_vecMul_lt_of_perronRoot_lt [Fintype n] [SeminormedAddCommGroup R]
    {M : Matrix n n R} {γ : ℝ} (hγ : perronRoot M.entrywiseAbs < γ) :
    ∃ u : n → ℝ, (∀ i, 0 < u i) ∧ ∀ j, (u ᵥ* M.entrywiseAbs) j < γ * u j := by
  classical
  have hγT : perronRoot M.entrywiseAbsᵀ < γ := by rwa [perronRoot_transpose]
  refine ⟨perronWeight M.entrywiseAbsᵀ γ,
    perronWeight_pos M.entrywiseAbs_isEntrywiseNonneg.transpose hγT, fun j ↦ ?_⟩
  rw [← mulVec_transpose]; exact mulVec_perronWeight_lt hγT j

/-- Irreducible left Perron eigenvector: when `A.entrywiseAbs` is irreducible on a nonempty
index type, there exists `u > 0` satisfying `u ᵥ* A.entrywiseAbs = perronRoot A.entrywiseAbs • u`.
-/
theorem exists_pos_vecMul_eq_perronRoot_of_isIrreducible [Fintype n] [Nonempty n]
    [SeminormedAddCommGroup R] {A : Matrix n n R} (hIrr : A.entrywiseAbs.IsIrreducible) :
    ∃ u : n → ℝ, (∀ i, 0 < u i) ∧ u ᵥ* A.entrywiseAbs = perronRoot A.entrywiseAbs • u := by
  obtain ⟨r, _, u, hr_pos, _, hu_pos, _, hu_eig, _⟩ := exists_left_right_perron_eigenvectors hIrr
  have hr_eq : perronRoot A.entrywiseAbs = r := by
    have hAT : A.entrywiseAbsᵀ *ᵥ u = r • u := by rw [mulVec_transpose]; exact hu_eig
    rw [← perronRoot_transpose]
    exact perronRoot_eq_of_isIrreducible_mulVec hIrr.transpose hr_pos.le hu_pos hAT
  exact ⟨u, hu_pos, hr_eq ▸ hu_eig⟩

end Seminormed

end EntrywiseAbs

/-! ### 2. Ostrowski comparison matrix -/

section ComparisonMatrix

section Defs
variable {m n R : Type*} [DecidableEq n] [Norm R]

/-- The **Ostrowski comparison matrix** `⟨A⟩` of `A : Matrix n n R`, with diagonal entries
`‖A i i‖` and off-diagonal entries `-‖A i j‖`. -/
noncomputable def comparisonMatrix (A : Matrix n n R) : Matrix n n ℝ :=
  fun i j ↦ if i = j then ‖A i i‖ else -‖A i j‖

theorem comparisonMatrix_def (A : Matrix n n R) :
    A.comparisonMatrix = fun i j ↦ if i = j then ‖A i i‖ else -‖A i j‖ := rfl

@[simp, grind =]
theorem comparisonMatrix_apply_self (A : Matrix n n R) (i : n) :
    A.comparisonMatrix i i = ‖A i i‖ := by simp [comparisonMatrix_def]

@[simp, grind =]
theorem comparisonMatrix_apply_ne (A : Matrix n n R) {i j : n} (hij : i ≠ j) :
    A.comparisonMatrix i j = -‖A i j‖ := by simp [comparisonMatrix_def, hij]

@[simp]
theorem comparisonMatrix_transpose (A : Matrix n n R) :
    Aᵀ.comparisonMatrix = A.comparisonMatrixᵀ := by
  ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]

theorem comparisonMatrix_submatrix_of_injective [DecidableEq m] (A : Matrix n n R)
    {f : m → n} (hf : Function.Injective f) :
    (A.submatrix f f).comparisonMatrix = A.comparisonMatrix.submatrix f f := by
  ext i j; by_cases hij : i = j <;> simp [hij, hf.ne]

@[simp]
theorem comparisonMatrix_submatrix_equiv [DecidableEq m] (A : Matrix n n R) (e : m ≃ n) :
    (A.submatrix e e).comparisonMatrix = A.comparisonMatrix.submatrix e e :=
  comparisonMatrix_submatrix_of_injective A e.injective

end Defs

section Algebra
variable {n R : Type*} [DecidableEq n]

@[simp]
theorem comparisonMatrix_conjTranspose [SeminormedAddCommGroup R] [StarAddMonoid R]
    [NormedStarGroup R] (A : Matrix n n R) : Aᴴ.comparisonMatrix = A.comparisonMatrixᵀ := by
  ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm, norm_star]

/-- Every Ostrowski comparison matrix is a Z-matrix. -/
theorem comparisonMatrix_isZMatrix [SeminormedAddCommGroup R] (A : Matrix n n R) :
    A.comparisonMatrix.IsZMatrix := by
  rw [isZMatrix_iff]; intro i j hij
  rw [comparisonMatrix_apply_ne A hij, neg_nonpos]; exact norm_nonneg _

@[simp]
theorem comparisonMatrix_neg [SeminormedAddCommGroup R] (A : Matrix n n R) :
    (-A).comparisonMatrix = A.comparisonMatrix := by
  ext i j; by_cases hij : i = j <;> simp [hij]

@[simp]
theorem comparisonMatrix_zero [SeminormedAddCommGroup R] :
    (0 : Matrix n n R).comparisonMatrix = 0 := by
  ext i j; by_cases hij : i = j <;> simp [hij]

@[simp]
theorem comparisonMatrix_one [SeminormedAddCommGroup R] [One R] [NormOneClass R] :
    (1 : Matrix n n R).comparisonMatrix = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

@[simp]
theorem comparisonMatrix_diagonal [SeminormedAddCommGroup R] (d : n → R) :
    (diagonal d).comparisonMatrix = diagonal fun i ↦ ‖d i‖ := by
  ext i j; by_cases hij : i = j <;> simp [hij]

theorem comparisonMatrix_smul {K : Type*} [Norm K] [Norm R] [SMul K R] [NormSMulClass K R]
    (c : K) (A : Matrix n n R) : (c • A).comparisonMatrix = ‖c‖ • A.comparisonMatrix := by
  ext i j; by_cases hij : i = j <;> simp [hij, norm_smul]

theorem comparisonMatrix_eq_self_of_isZMatrix {M : Matrix n n ℝ}
    (hZ : M.IsZMatrix) (hdiag : ∀ i, 0 ≤ M i i) : M.comparisonMatrix = M := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [Real.norm_of_nonneg (hdiag i)]
  · simp [hij, Real.norm_of_nonpos (hZ.offDiag_nonpos hij)]

@[simp]
theorem comparisonMatrix_diagonal_mul [Fintype n] {K : Type*} [NormedDivisionRing K]
    (d : n → K) (A : Matrix n n K) :
    (diagonal d * A).comparisonMatrix = (diagonal fun i ↦ ‖d i‖) * A.comparisonMatrix := by
  ext i j; by_cases hij : i = j <;> simp [hij, norm_mul]

@[simp]
theorem comparisonMatrix_mul_diagonal [Fintype n] {K : Type*} [NormedDivisionRing K]
    (A : Matrix n n K) (d : n → K) :
    (A * diagonal d).comparisonMatrix = A.comparisonMatrix * (diagonal fun i ↦ ‖d i‖) := by
  ext i j; by_cases hij : i = j <;> simp [hij, norm_mul]

end Algebra

section MulVecBounds
variable {n R : Type*} [Fintype n] [DecidableEq n]

private lemma comparisonMatrix_mulVec_apply_eq_sub [Norm R] (A : Matrix n n R)
    (v : n → ℝ) (i : n) :
    (A.comparisonMatrix *ᵥ v) i = ‖A i i‖ * v i - ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * v j := by
  rw [mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ
    (fun j ↦ A.comparisonMatrix i j * v j) (Finset.mem_univ i), comparisonMatrix_apply_self,
    sub_eq_add_neg]
  congr 1; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [comparisonMatrix_apply_ne A (Finset.mem_erase.mp hj).1.symm, neg_mul]

/-- Applying `⟨A⟩` to the all-ones vector gives the row diagonal-dominance margins. -/
theorem comparisonMatrix_mulVec_one [Norm R] (A : Matrix n n R) (i : n) :
    (A.comparisonMatrix *ᵥ fun _ ↦ (1 : ℝ)) i = A.rowDomMargin i := by
  rw [comparisonMatrix_mulVec_apply_eq_sub, rowDomMargin_def, offDiagRowSum_def, mul_one]
  simp_rw [mul_one]

/-- Left-multiplying `⟨A⟩` by the all-ones vector gives the column diagonal-dominance margins. -/
theorem vecMul_one_comparisonMatrix [Norm R] (A : Matrix n n R) (j : n) :
    ((fun _ ↦ (1 : ℝ)) ᵥ* A.comparisonMatrix) j = ‖A j j‖ - A.offDiagColSum j := by
  have h := comparisonMatrix_mulVec_one Aᵀ j
  rw [comparisonMatrix_transpose, mulVec_transpose] at h
  simpa [rowDomMargin_def, offDiagRowSum_transpose] using h

theorem isRowDiagDominant_iff_comparisonMatrix_mulVec_nonneg [Norm R] {A : Matrix n n R} :
    A.IsRowDiagDominant ↔ ∀ i, 0 ≤ (A.comparisonMatrix *ᵥ fun _ ↦ (1 : ℝ)) i := by
  simp_rw [comparisonMatrix_mulVec_one, isRowDiagDominant_iff_rowDomMargin_nonneg]

theorem isStrictlyRowDiagDominant_iff_comparisonMatrix_mulVec_pos [Norm R] {A : Matrix n n R} :
    A.IsStrictlyRowDiagDominant ↔ ∀ i, 0 < (A.comparisonMatrix *ᵥ fun _ ↦ (1 : ℝ)) i := by
  simp_rw [comparisonMatrix_mulVec_one, isStrictlyRowDiagDominant_iff_rowDomMargin_pos]

theorem isColDiagDominant_iff_vecMul_comparisonMatrix_nonneg [Norm R] {A : Matrix n n R} :
    A.IsColDiagDominant ↔ ∀ j, 0 ≤ ((fun _ ↦ (1 : ℝ)) ᵥ* A.comparisonMatrix) j := by
  rw [isColDiagDominant_iff_transpose, isRowDiagDominant_iff_comparisonMatrix_mulVec_nonneg]
  simp [comparisonMatrix_transpose, mulVec_transpose]

theorem isStrictlyColDiagDominant_iff_vecMul_comparisonMatrix_pos [Norm R] {A : Matrix n n R} :
    A.IsStrictlyColDiagDominant ↔ ∀ j, 0 < ((fun _ ↦ (1 : ℝ)) ᵥ* A.comparisonMatrix) j := by
  rw [isStrictlyColDiagDominant_iff_transpose,
    isStrictlyRowDiagDominant_iff_comparisonMatrix_mulVec_pos]
  simp [comparisonMatrix_transpose, mulVec_transpose]

/-- **Ostrowski comparison inequality**: `(⟨A⟩ *ᵥ |x|) i ≤ ‖(A *ᵥ x) i‖`. -/
theorem comparisonMatrix_mulVec_abs_le [SeminormedRing R] [NormMulClass R]
    (A : Matrix n n R) (x : n → R) (i : n) :
    (A.comparisonMatrix *ᵥ fun j ↦ ‖x j‖) i ≤ ‖(A *ᵥ x) i‖ := by
  have hsplit : (A *ᵥ x) i = A i i * x i + ∑ j ∈ Finset.univ.erase i, A i j * x j := by
    simp only [mulVec, dotProduct]
    exact (Finset.add_sum_erase Finset.univ (fun j ↦ A i j * x j) (Finset.mem_univ i)).symm
  have hnorm_sum : ‖∑ j ∈ Finset.univ.erase i, A i j * x j‖ ≤
      ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖x j‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _)
  have hrev : ‖A i i‖ * ‖x i‖ - ‖∑ j ∈ Finset.univ.erase i, A i j * x j‖ ≤ ‖(A *ᵥ x) i‖ := by
    rw [← norm_mul, hsplit]
    have h := norm_add_le (A i i * x i + ∑ j ∈ Finset.univ.erase i, A i j * x j)
      (-(∑ j ∈ Finset.univ.erase i, A i j * x j))
    rw [add_neg_cancel_right, norm_neg] at h; linarith
  rw [comparisonMatrix_mulVec_apply_eq_sub]
  linarith

end MulVecBounds

end ComparisonMatrix

/-! ### 3. Jacobi splitting -/

section JacobiSplitting

section Defs
variable {n K : Type*} [DecidableEq n]

/-- Diagonal part `D = diagonal A.diag` of the Jacobi splitting `A = D - B`. -/
def jacobiDiag [Zero K] (A : Matrix n n K) : Matrix n n K := diagonal A.diag

theorem jacobiDiag_def [Zero K] (A : Matrix n n K) : A.jacobiDiag = diagonal A.diag := rfl

@[simp, grind =]
theorem jacobiDiag_apply_self [Zero K] (A : Matrix n n K) (i : n) :
    A.jacobiDiag i i = A i i := by simp [jacobiDiag_def]

@[simp, grind =]
theorem jacobiDiag_apply_ne [Zero K] (A : Matrix n n K) {i j : n} (hij : i ≠ j) :
    A.jacobiDiag i j = 0 := by simp [jacobiDiag_def, hij]

/-- Off-diagonal part `B = D - A` of the Jacobi splitting `A = D - B`. -/
def jacobiOffDiag [Ring K] (A : Matrix n n K) : Matrix n n K := A.jacobiDiag - A

theorem jacobiOffDiag_def [Ring K] (A : Matrix n n K) :
    A.jacobiOffDiag = A.jacobiDiag - A := rfl

@[simp, grind =]
theorem jacobiOffDiag_apply_self [Ring K] (A : Matrix n n K) (i : n) :
    A.jacobiOffDiag i i = 0 := by simp [jacobiOffDiag_def]

@[simp, grind =]
theorem jacobiOffDiag_apply_ne [Ring K] (A : Matrix n n K) {i j : n} (hij : i ≠ j) :
    A.jacobiOffDiag i j = -A i j := by simp [jacobiOffDiag_def, hij]

/-- Fundamental Jacobi splitting identity `D - B = A`. -/
theorem jacobiDiag_sub_jacobiOffDiag [Ring K] (A : Matrix n n K) :
    A.jacobiDiag - A.jacobiOffDiag = A := sub_sub_cancel _ _

/-- Jacobi iteration matrix `H = D⁻¹ B`: `0` on the diagonal and `-(A i i)⁻¹ * A i j` off it. -/
def jacobiIter [DivisionRing K] (A : Matrix n n K) : Matrix n n K :=
  fun i j ↦ if i = j then 0 else -(A i i)⁻¹ * A i j

theorem jacobiIter_def [DivisionRing K] (A : Matrix n n K) :
    A.jacobiIter = fun i j ↦ if i = j then 0 else -(A i i)⁻¹ * A i j := rfl

@[simp, grind =]
theorem jacobiIter_apply_self [DivisionRing K] (A : Matrix n n K) (i : n) :
    A.jacobiIter i i = 0 := by simp [jacobiIter_def]

@[simp, grind =]
theorem jacobiIter_apply_ne [DivisionRing K] (A : Matrix n n K) {i j : n} (hij : i ≠ j) :
    A.jacobiIter i j = -(A i i)⁻¹ * A i j := by simp [jacobiIter_def, hij]

theorem entrywiseAbs_jacobiIter_apply_self [NormedDivisionRing K] (A : Matrix n n K) (i : n) :
    A.jacobiIter.entrywiseAbs i i = 0 := by simp [entrywiseAbs_apply]

/-- Off-diagonal entries of `|A.jacobiIter|` equal `‖A i j‖ / ‖A i i‖`. -/
theorem entrywiseAbs_jacobiIter_apply_ne [NormedDivisionRing K] (A : Matrix n n K)
    {i j : n} (hij : i ≠ j) :
    A.jacobiIter.entrywiseAbs i j = ‖A i j‖ / ‖A i i‖ := by
  simp [entrywiseAbs_apply, jacobiIter_apply_ne A hij, norm_mul, div_eq_inv_mul]

/-- Entrywise modulus of the relaxed Jacobi iteration matrix `H_ω = (1 - ω) I + ω H`. -/
theorem entrywiseAbs_relaxedJacobi_eq [NormedDivisionRing K] (A : Matrix n n K) (ω : K) :
    ((1 - ω) • (1 : Matrix n n K) + ω • A.jacobiIter).entrywiseAbs =
      ‖1 - ω‖ • (1 : Matrix n n ℝ) + ‖ω‖ • A.jacobiIter.entrywiseAbs := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [entrywiseAbs_apply]
  · simp [entrywiseAbs_apply, hij, norm_mul]

end Defs

section FieldAndNorm
variable {n K : Type*} [Fintype n] [DecidableEq n]

theorem jacobiIter_eq_inv_jacobiDiag_mul_jacobiOffDiag [Field K] {A : Matrix n n K}
    (hd : ∀ i, A i i ≠ 0) : A.jacobiIter = A.jacobiDiag⁻¹ * A.jacobiOffDiag := by
  have hmul : A.jacobiDiag * diagonal (fun i ↦ (A i i)⁻¹) = 1 := by
    rw [jacobiDiag_def, diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hd i)]
    · simp [hij]
  have hinv : A.jacobiDiag⁻¹ = diagonal fun i ↦ (A i i)⁻¹ := Matrix.inv_eq_right_inv hmul
  rw [hinv]; ext i j; by_cases hij : i = j <;> simp [hij]

theorem jacobiIter_eq_one_sub [Field K] {A : Matrix n n K} (hd : ∀ i, A i i ≠ 0) :
    A.jacobiIter = 1 - A.jacobiDiag⁻¹ * A := by
  have hunit : IsUnit A.jacobiDiag := by
    rw [jacobiDiag_def, isUnit_iff_isUnit_det, det_diagonal]
    exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i).isUnit
  have hmul : A.jacobiDiag⁻¹ * A.jacobiDiag = 1 :=
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hunit)
  rw [jacobiIter_eq_inv_jacobiDiag_mul_jacobiOffDiag hd, jacobiOffDiag_def, mul_sub, hmul]

/-- Factorization `⟨A⟩ = diag(|aᵢᵢ|) * (1 - |H|)` when `∀ i, A i i ≠ 0`. -/
theorem comparisonMatrix_eq_diag_mul_one_sub_entrywiseAbs_jacobiIter [NormedDivisionRing K]
    {A : Matrix n n K} (hd : ∀ i, A i i ≠ 0) :
    A.comparisonMatrix =
      (diagonal fun i ↦ ‖A i i‖) * (1 - A.jacobiIter.entrywiseAbs) := by
  ext i j; rw [diagonal_mul, Matrix.sub_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.one_apply_ne hij, zero_sub, entrywiseAbs_jacobiIter_apply_ne A hij,
      comparisonMatrix_apply_ne A hij, mul_neg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (hd i))]

end FieldAndNorm

end JacobiSplitting

/-! ### 4. H-matrices, generalized diagonal dominance, and Jacobi contractions -/

section HMatrixDefs

variable {m n R : Type*} [Fintype n] [DecidableEq n] [Norm R]

/-- A finite square matrix `A : Matrix n n R` is an **H-matrix** if its Ostrowski comparison
matrix `A.comparisonMatrix` is a nonsingular M-matrix. -/
def IsHMatrix (A : Matrix n n R) : Prop := A.comparisonMatrix.IsNonsingularMMatrix

theorem isHMatrix_def (A : Matrix n n R) :
    A.IsHMatrix ↔ A.comparisonMatrix.IsNonsingularMMatrix := Iff.rfl

@[grind =]
theorem isHMatrix_iff {A : Matrix n n R} :
    A.IsHMatrix ↔ A.comparisonMatrix.IsNonsingularMMatrix := Iff.rfl

theorem IsHMatrix.isNonsingularMMatrix {A : Matrix n n R} (hA : A.IsHMatrix) :
    A.comparisonMatrix.IsNonsingularMMatrix := hA

theorem IsHMatrix.isPMatrix_comparisonMatrix {A : Matrix n n R} (hA : A.IsHMatrix) :
    A.comparisonMatrix.IsPMatrix := hA.isNonsingularMMatrix.isPMatrix

theorem IsHMatrix.det_comparisonMatrix_pos {A : Matrix n n R} (hA : A.IsHMatrix) :
    0 < A.comparisonMatrix.det := hA.isNonsingularMMatrix.det_pos

theorem IsHMatrix.norm_diag_pos {A : Matrix n n R} (hA : A.IsHMatrix) (i : n) :
    0 < ‖A i i‖ := by
  simpa [comparisonMatrix_apply_self] using hA.isPMatrix_comparisonMatrix.diag_pos i

theorem IsHMatrix.transpose {A : Matrix n n R} (hA : A.IsHMatrix) : Aᵀ.IsHMatrix := by
  rw [isHMatrix_iff, comparisonMatrix_transpose, isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
  exact ⟨hA.isNonsingularMMatrix.isZMatrix.transpose, hA.isPMatrix_comparisonMatrix.transpose⟩

@[simp]
theorem isHMatrix_transpose_iff {A : Matrix n n R} : Aᵀ.IsHMatrix ↔ A.IsHMatrix :=
  ⟨fun h ↦ by simpa using h.transpose, IsHMatrix.transpose⟩

theorem isHMatrix_submatrix_equiv_iff [Fintype m] [DecidableEq m] {A : Matrix n n R} (e : m ≃ n) :
    (A.submatrix e e).IsHMatrix ↔ A.IsHMatrix := by
  rw [isHMatrix_iff, isHMatrix_iff, comparisonMatrix_submatrix_equiv,
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix,
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix,
    isZMatrix_submatrix_equiv, isPMatrix_submatrix_equiv_iff]

theorem IsHMatrix.submatrix_of_injective [Fintype m] [DecidableEq m] {A : Matrix n n R}
    (hA : A.IsHMatrix) {f : m → n} (hf : Function.Injective f) :
    (A.submatrix f f).IsHMatrix := by
  rw [isHMatrix_iff, comparisonMatrix_submatrix_of_injective A hf,
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
  exact ⟨hA.isNonsingularMMatrix.isZMatrix.submatrix_of_injective hf,
    hA.isPMatrix_comparisonMatrix.submatrix_injective hf⟩

end HMatrixDefs

section HMatrixClosure

variable {n R : Type*} [Fintype n] [DecidableEq n]

theorem IsHMatrix.diag_ne_zero [NormedAddCommGroup R] {A : Matrix n n R} (hA : A.IsHMatrix)
    (i : n) : A i i ≠ 0 := norm_pos_iff.mp (hA.norm_diag_pos i)

theorem IsHMatrix.conjTranspose [SeminormedAddCommGroup R] [StarAddMonoid R] [NormedStarGroup R]
    {A : Matrix n n R} (hA : A.IsHMatrix) : Aᴴ.IsHMatrix := by
  rw [isHMatrix_iff, comparisonMatrix_conjTranspose, ← comparisonMatrix_transpose, ← isHMatrix_iff]
  exact hA.transpose

@[simp]
theorem isHMatrix_conjTranspose_iff [SeminormedAddCommGroup R] [StarAddMonoid R]
    [NormedStarGroup R] {A : Matrix n n R} : Aᴴ.IsHMatrix ↔ A.IsHMatrix :=
  ⟨fun h ↦ by simpa using h.conjTranspose, IsHMatrix.conjTranspose⟩

@[simp]
theorem isHMatrix_neg_iff [SeminormedAddCommGroup R] {A : Matrix n n R} :
    (-A).IsHMatrix ↔ A.IsHMatrix := by
  rw [isHMatrix_iff, isHMatrix_iff, comparisonMatrix_neg]

theorem isHMatrix_one [SeminormedAddCommGroup R] [One R] [NormOneClass R] :
    (1 : Matrix n n R).IsHMatrix := by
  rw [isHMatrix_iff, comparisonMatrix_one, isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
  refine ⟨?_, isPMatrix_one⟩
  rw [isZMatrix_iff]; intro i j hij; simp [Matrix.one_apply_ne hij]

theorem isHMatrix_diagonal_iff [SeminormedAddCommGroup R] (d : n → R) :
    (diagonal d).IsHMatrix ↔ ∀ i, 0 < ‖d i‖ := by
  rw [isHMatrix_iff, comparisonMatrix_diagonal, isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix,
    isPMatrix_diagonal_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isZMatrix_diagonal _, h⟩⟩

theorem isHMatrix_smul_iff {K : Type*} [NormedField K] [Norm R] [SMul K R] [NormSMulClass K R]
    {c : K} (hc : c ≠ 0) {A : Matrix n n R} :
    (c • A).IsHMatrix ↔ A.IsHMatrix := by
  have hdiag : (‖c‖ • A.comparisonMatrix) = (diagonal fun _ ↦ ‖c‖) * A.comparisonMatrix := by
    ext i j; simp
  have hpos : ∀ _ : n, 0 < ‖c‖ := fun _ ↦ norm_pos_iff.mpr hc
  rw [isHMatrix_iff, isHMatrix_iff, comparisonMatrix_smul, hdiag,
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix,
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix, isPMatrix_diagonal_mul_iff hpos]
  refine and_congr_left fun _ ↦ ⟨fun hZ ↦ ?_, fun hZ ↦ ?_⟩
  · rw [isZMatrix_iff]; intro i j hij
    have := hZ.offDiag_nonpos hij; simp only [diagonal_mul] at this
    exact nonpos_of_mul_nonpos_right this (norm_pos_iff.mpr hc)
  · rw [isZMatrix_iff]; intro i j hij
    simp only [diagonal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg c) (hZ.offDiag_nonpos hij)

theorem IsHMatrix.diagonal_mul {K : Type*} [NormedDivisionRing K] {A : Matrix n n K}
    (hA : A.IsHMatrix) {d : n → K} (hd : ∀ i, d i ≠ 0) :
    (diagonal d * A).IsHMatrix := by
  rw [isHMatrix_iff, comparisonMatrix_diagonal_mul,
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
  refine ⟨?_, hA.isPMatrix_comparisonMatrix.diagonal_mul fun i ↦ norm_pos_iff.mpr (hd i)⟩
  rw [isZMatrix_iff]; intro i j hij
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
      (hA.isNonsingularMMatrix.isZMatrix.offDiag_nonpos hij)
  · intro k _ hki; rw [Matrix.diagonal_apply_ne _ hki.symm, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem isHMatrix_diagonal_mul_iff {K : Type*} [NormedDivisionRing K] {d : n → K}
    (hd : ∀ i, d i ≠ 0) {A : Matrix n n K} :
    (diagonal d * A).IsHMatrix ↔ A.IsHMatrix := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.diagonal_mul hd⟩
  have heq : A = diagonal (fun i ↦ (d i)⁻¹) * (diagonal d * A) := by
    rw [← Matrix.mul_assoc, diagonal_mul_diagonal]
    have h1 : (diagonal fun i ↦ (d i)⁻¹ * d i) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ (hd i)]
      · simp [hij]
    rw [h1, Matrix.one_mul]
  rw [heq]; exact h.diagonal_mul fun i ↦ inv_ne_zero (hd i)

theorem IsHMatrix.mul_diagonal {K : Type*} [NormedDivisionRing K] {A : Matrix n n K}
    (hA : A.IsHMatrix) {d : n → K} (hd : ∀ i, d i ≠ 0) :
    (A * diagonal d).IsHMatrix := by
  rw [isHMatrix_iff, comparisonMatrix_mul_diagonal,
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
  refine ⟨?_, hA.isPMatrix_comparisonMatrix.mul_diagonal fun i ↦ norm_pos_iff.mpr (hd i)⟩
  rw [isZMatrix_iff]; intro i j hij
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.diagonal_apply_eq]
    exact mul_nonpos_of_nonpos_of_nonneg
      (hA.isNonsingularMMatrix.isZMatrix.offDiag_nonpos hij) (norm_nonneg _)
  · intro k _ hkj; rw [Matrix.diagonal_apply_ne _ hkj, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

theorem isHMatrix_mul_diagonal_iff {K : Type*} [NormedDivisionRing K] {d : n → K}
    (hd : ∀ i, d i ≠ 0) {A : Matrix n n K} :
    (A * diagonal d).IsHMatrix ↔ A.IsHMatrix := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_diagonal hd⟩
  have heq : A = (A * diagonal d) * diagonal (fun i ↦ (d i)⁻¹) := by
    rw [Matrix.mul_assoc, diagonal_mul_diagonal]
    have h1 : (diagonal fun i ↦ d i * (d i)⁻¹) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hd i)]
      · simp [hij]
    rw [h1, Matrix.mul_one]
  rw [heq]; exact h.mul_diagonal fun i ↦ inv_ne_zero (hd i)

theorem IsNonsingularMMatrix.isHMatrix {A : Matrix n n ℝ} (hA : A.IsNonsingularMMatrix) :
    A.IsHMatrix := by
  rw [isHMatrix_iff, comparisonMatrix_eq_self_of_isZMatrix hA.isZMatrix
    fun i ↦ (hA.isPMatrix.diag_pos i).le]
  exact hA

theorem isHMatrix_iff_isNonsingularMMatrix_of_isZMatrix {M : Matrix n n ℝ} (hZ : M.IsZMatrix)
    (hdiag : ∀ i, 0 ≤ M i i) : M.IsHMatrix ↔ M.IsNonsingularMMatrix := by
  rw [isHMatrix_iff, comparisonMatrix_eq_self_of_isZMatrix hZ hdiag]

end HMatrixClosure

section HMatrixTFAE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma pos_mulVec_one_of_isUnit_inv_nonneg {M : Matrix ι ι ℝ}
    (hu : IsUnit M) (hinv : M⁻¹.IsEntrywiseNonneg) :
    (∀ i, 0 < (M⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) i) ∧ M *ᵥ (M⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hinv_det : M⁻¹.det ≠ 0 := by
    have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
    intro h0
    have h1 : (M * M⁻¹).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
    rw [hmul, Matrix.det_one] at h1; exact one_ne_zero h1
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hrow : ∃ j, M⁻¹ i j ≠ 0 := by
      by_contra hall; push Not at hall
      exact hinv_det (Matrix.det_eq_zero_of_row_eq_zero i hall)
    obtain ⟨j, hj⟩ := hrow
    simp only [mulVec, dotProduct, mul_one]
    exact Finset.sum_pos' (fun k _ ↦ hinv.apply i k)
      ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hinv.apply i j) hj.symm⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- **Five-way characterization of H-matrices (including generalized row and column diagonal
dominance `vectors_for_H`)**: for `A : Matrix ι ι R` over any seminormed abelian group,
1. `A.IsHMatrix`;
2. `∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ ∀ i, 0 < (A.comparisonMatrix *ᵥ v) i`;
3. `∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ ∀ j, 0 < (u ᵥ* A.comparisonMatrix) j`;
4. `IsUnit A.comparisonMatrix ∧ A.comparisonMatrix⁻¹.IsEntrywiseNonneg`;
5. `A.comparisonMatrix.IsPMatrix`. -/
theorem isHMatrix_tfae {R : Type*} [SeminormedAddCommGroup R] (A : Matrix ι ι R) :
    List.TFAE
      [ A.IsHMatrix,
        ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ ∀ i, 0 < (A.comparisonMatrix *ᵥ v) i,
        ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ ∀ j, 0 < (u ᵥ* A.comparisonMatrix) j,
        IsUnit A.comparisonMatrix ∧ A.comparisonMatrix⁻¹.IsEntrywiseNonneg,
        A.comparisonMatrix.IsPMatrix ] := by
  have h12 : ∀ B : Matrix ι ι R, B.IsHMatrix →
      ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ ∀ i, 0 < (B.comparisonMatrix *ᵥ v) i := by
    intro B hB
    obtain ⟨α, N, _, hN, hρ, hEq⟩ := isNonsingularMMatrix_iff.mp hB.isNonsingularMMatrix
    have hα_pos : 0 < α := lt_of_le_of_lt (perronRoot_nonneg N) hρ
    obtain ⟨v, hv, hNv⟩ := ((tfae_perronRoot_lt hN hα_pos).out 1 4).mp hρ
    refine ⟨v, hv, fun i ↦ ?_⟩
    have hmv : (B.comparisonMatrix *ᵥ v) i = α * v i - (N *ᵥ v) i := by
      rw [hEq, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hNv i]
  have h21 : ∀ B : Matrix ι ι R,
      (∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ ∀ i, 0 < (B.comparisonMatrix *ᵥ v) i) → B.IsHMatrix := by
    rintro B ⟨v, hv, hMv⟩
    let α : ℝ := 1 + ∑ i : ι, ‖B i i‖
    have hα_pos : 0 < α := by
      have hnn : 0 ≤ ∑ i : ι, ‖B i i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
      linarith
    have hα_gt : ∀ i : ι, B.comparisonMatrix i i < α := fun i ↦ by
      rw [comparisonMatrix_apply_self]
      have hle : ‖B i i‖ ≤ ∑ j : ι, ‖B j j‖ :=
        Finset.single_le_sum (f := fun j ↦ ‖B j j‖) (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
      linarith
    let N : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - B.comparisonMatrix
    have hN : N.IsEntrywiseNonneg := by
      rw [isEntrywiseNonneg_iff]; intro i j
      change 0 ≤ α * (1 : Matrix ι ι ℝ) i j - B.comparisonMatrix i j
      by_cases hij : i = j
      · subst hij; rw [Matrix.one_apply_eq, mul_one]; exact (sub_pos.mpr (hα_gt i)).le
      · rw [Matrix.one_apply_ne hij, mul_zero, zero_sub, neg_nonneg]
        exact B.comparisonMatrix_isZMatrix.offDiag_nonpos hij
    have hNv : ∀ i, (N *ᵥ v) i < α * v i := fun i ↦ by
      have h1 : (N *ᵥ v) i = α * v i - (B.comparisonMatrix *ᵥ v) i := by
        simp only [N, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hMv i]
    exact ⟨α, N, hα_pos.le, hN, perronRoot_lt_of_exists_pos_mulVec_lt hN hα_pos hv hNv,
      by simp [N]⟩
  have h13 : A.IsHMatrix ↔
      ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ ∀ j, 0 < (u ᵥ* A.comparisonMatrix) j := by
    rw [← isHMatrix_transpose_iff]
    refine ⟨fun hT ↦ ?_, fun ⟨u, hu, hTu⟩ ↦ ?_⟩
    · obtain ⟨u, hu, hTu⟩ := h12 Aᵀ hT
      exact ⟨u, hu, fun j ↦ by simpa [comparisonMatrix_transpose, mulVec_transpose] using hTu j⟩
    · exact h21 Aᵀ ⟨u, hu, fun j ↦ by
        simpa [comparisonMatrix_transpose, mulVec_transpose] using hTu j⟩
  have h14 : A.IsHMatrix →
      IsUnit A.comparisonMatrix ∧ A.comparisonMatrix⁻¹.IsEntrywiseNonneg := by
    intro hA
    obtain ⟨α, N, _, hN, hρ, hEq⟩ := isNonsingularMMatrix_iff.mp hA.isNonsingularMMatrix
    have hα_pos : 0 < α := lt_of_le_of_lt (perronRoot_nonneg N) hρ
    rw [hEq]; exact ((tfae_perronRoot_lt hN hα_pos).out 1 3).mp hρ
  have h42 : IsUnit A.comparisonMatrix ∧ A.comparisonMatrix⁻¹.IsEntrywiseNonneg →
      ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ ∀ i, 0 < (A.comparisonMatrix *ᵥ v) i := fun ⟨hu, hinv⟩ ↦ by
    obtain ⟨hv_pos, hMv⟩ := pos_mulVec_one_of_isUnit_inv_nonneg hu hinv
    exact ⟨A.comparisonMatrix⁻¹ *ᵥ fun _ ↦ 1, hv_pos, fun i ↦ by rw [hMv]; exact zero_lt_one⟩
  tfae_have 1 → 2 := h12 A
  tfae_have 2 → 1 := h21 A
  tfae_have 1 ↔ 3 := h13
  tfae_have 1 → 4 := h14
  tfae_have 4 → 2 := h42
  tfae_have 1 → 5 := fun hA ↦ hA.isPMatrix_comparisonMatrix
  tfae_have 5 → 1 := fun hP ↦
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨A.comparisonMatrix_isZMatrix, hP⟩
  tfae_finish

theorem isHMatrix_iff_exists_pos_comparisonMatrix_mulVec_pos {R : Type*}
    [SeminormedAddCommGroup R] (A : Matrix ι ι R) :
    A.IsHMatrix ↔ ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ ∀ i, 0 < (A.comparisonMatrix *ᵥ v) i :=
  (isHMatrix_tfae A).out 1 2

theorem isHMatrix_iff_exists_pos_vecMul_comparisonMatrix_pos {R : Type*}
    [SeminormedAddCommGroup R] (A : Matrix ι ι R) :
    A.IsHMatrix ↔ ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ ∀ j, 0 < (u ᵥ* A.comparisonMatrix) j :=
  (isHMatrix_tfae A).out 1 3

theorem isHMatrix_iff_exists_pos_generalizedRowDiagDom {R : Type*} [SeminormedAddCommGroup R]
    (A : Matrix ι ι R) :
    A.IsHMatrix ↔ ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧
      ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * v j < ‖A i i‖ * v i := by
  rw [isHMatrix_iff_exists_pos_comparisonMatrix_mulVec_pos]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [comparisonMatrix_mulVec_apply_eq_sub, sub_pos]

theorem isHMatrix_iff_exists_pos_generalizedColDiagDom {R : Type*} [SeminormedAddCommGroup R]
    (A : Matrix ι ι R) :
    A.IsHMatrix ↔ ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧
      ∀ j, ∑ i ∈ Finset.univ.erase j, u i * ‖A i j‖ < u j * ‖A j j‖ := by
  rw [← isHMatrix_transpose_iff, isHMatrix_iff_exists_pos_generalizedRowDiagDom]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  simp only [transpose_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> simpa [mul_comm] using h

/-- Constructive row witness (`v = ⟨A⟩⁻¹ *ᵥ 1`) for an H-matrix (`vectors_for_H` part (i)). -/
theorem IsHMatrix.comparisonMatrix_inv_mulVec_one_pos {R : Type*} [SeminormedAddCommGroup R]
    {A : Matrix ι ι R} (hA : A.IsHMatrix) :
    (∀ i, 0 < (A.comparisonMatrix⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) i) ∧
      A.comparisonMatrix *ᵥ (A.comparisonMatrix⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
  obtain ⟨hu, hinv⟩ := ((isHMatrix_tfae A).out 1 4).mp hA
  exact pos_mulVec_one_of_isUnit_inv_nonneg hu hinv

/-- Constructive column witness (`u = 1 ᵥ* ⟨A⟩⁻¹`) for an H-matrix (`vectors_for_H` part (ii)). -/
theorem IsHMatrix.vecMul_one_comparisonMatrix_inv_pos {R : Type*} [SeminormedAddCommGroup R]
    {A : Matrix ι ι R} (hA : A.IsHMatrix) :
    (∀ j, 0 < ((fun _ ↦ (1 : ℝ)) ᵥ* A.comparisonMatrix⁻¹) j) ∧
      ((fun _ ↦ (1 : ℝ)) ᵥ* A.comparisonMatrix⁻¹) ᵥ* A.comparisonMatrix = fun _ ↦ 1 := by
  have hT := hA.transpose.comparisonMatrix_inv_mulVec_one_pos
  have hinvT : Aᵀ.comparisonMatrix⁻¹ = A.comparisonMatrix⁻¹ᵀ := by
    rw [comparisonMatrix_transpose, ← transpose_nonsing_inv]
  rw [hinvT, mulVec_transpose] at hT
  refine ⟨hT.1, ?_⟩
  have h2 := hT.2
  rw [comparisonMatrix_transpose, mulVec_transpose] at h2
  exact h2

/-- Over `[RCLike 𝕜]`, `A` is an H-matrix iff some positive diagonal right scaling makes `A`
strictly row diagonally dominant. -/
theorem isHMatrix_iff_exists_pos_mul_diagonal_isStrictlyRowDiagDominant {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix ι ι 𝕜) :
    A.IsHMatrix ↔ ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧
      (A * diagonal fun i ↦ (v i : 𝕜)).IsStrictlyRowDiagDominant := by
  rw [isHMatrix_iff_exists_pos_comparisonMatrix_mulVec_pos]
  refine exists_congr fun v ↦ and_congr_right fun hv ↦ ?_
  rw [isStrictlyRowDiagDominant_iff_comparisonMatrix_mulVec_pos, comparisonMatrix_mul_diagonal]
  have hnorm : (fun i ↦ ‖(v i : 𝕜)‖) = v := by
    ext i; simp [RCLike.norm_of_nonneg (hv i).le]
  have hd : diagonal v *ᵥ (fun _ ↦ (1 : ℝ)) = v := by
    ext i; simp [mulVec, dotProduct, Matrix.diagonal_apply]
  rw [hnorm, ← Matrix.mulVec_mulVec, hd]

/-- Over `[RCLike 𝕜]`, `A` is an H-matrix iff some positive diagonal left scaling makes `A`
strictly column diagonally dominant. -/
theorem isHMatrix_iff_exists_pos_diagonal_mul_isStrictlyColDiagDominant {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix ι ι 𝕜) :
    A.IsHMatrix ↔ ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧
      ((diagonal fun i ↦ (u i : 𝕜)) * A).IsStrictlyColDiagDominant := by
  rw [← isHMatrix_transpose_iff, isHMatrix_iff_exists_pos_mul_diagonal_isStrictlyRowDiagDominant]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [isStrictlyColDiagDominant_iff_transpose, transpose_mul, diagonal_transpose]

end HMatrixTFAE

section JacobiAndNeumann

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]

/-- **Jacobi spectral-radius / small-gain characterization of H-matrices**: over a normed
division ring, `A` is an H-matrix iff `∀ i, A i i ≠ 0` and
`perronRoot A.jacobiIter.entrywiseAbs < 1`. -/
theorem isHMatrix_iff_diag_ne_zero_and_perronRoot_jacobiIter_lt_one [NormedDivisionRing K]
    (A : Matrix ι ι K) :
    A.IsHMatrix ↔ (∀ i, A i i ≠ 0) ∧ perronRoot A.jacobiIter.entrywiseAbs < 1 := by
  constructor
  · intro hA
    have hd : ∀ i, A i i ≠ 0 := hA.diag_ne_zero
    refine ⟨hd, ?_⟩
    have hZ : (1 - A.jacobiIter.entrywiseAbs).IsZMatrix := by
      rw [isZMatrix_iff]; intro i j hij
      rw [Matrix.sub_apply, Matrix.one_apply_ne hij, zero_sub, neg_nonpos]
      exact A.jacobiIter.entrywiseAbs_isEntrywiseNonneg i j
    have hP : (1 - A.jacobiIter.entrywiseAbs).IsPMatrix := by
      have hfac := comparisonMatrix_eq_diag_mul_one_sub_entrywiseAbs_jacobiIter hd
      have hAP := hA.isPMatrix_comparisonMatrix
      rw [hfac] at hAP
      exact (isPMatrix_diagonal_mul_iff (fun i ↦ norm_pos_iff.mpr (hd i))).mp hAP
    have hM : ((1 : ℝ) • (1 : Matrix ι ι ℝ) - A.jacobiIter.entrywiseAbs).IsNonsingularMMatrix := by
      rw [one_smul, isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]; exact ⟨hZ, hP⟩
    exact ((tfae_perronRoot_lt A.jacobiIter.entrywiseAbs_isEntrywiseNonneg zero_lt_one).out 2 1).mp
      hM
  · rintro ⟨hd, hρ⟩
    have hM1 : ((1 : ℝ) • (1 : Matrix ι ι ℝ) - A.jacobiIter.entrywiseAbs).IsNonsingularMMatrix :=
      ((tfae_perronRoot_lt A.jacobiIter.entrywiseAbs_isEntrywiseNonneg zero_lt_one).out 1 2).mp hρ
    have hM : (1 - A.jacobiIter.entrywiseAbs).IsNonsingularMMatrix := by
      simpa only [one_smul] using hM1
    rw [isHMatrix_iff, comparisonMatrix_eq_diag_mul_one_sub_entrywiseAbs_jacobiIter hd,
      isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
    refine ⟨?_, hM.isPMatrix.diagonal_mul fun i ↦ norm_pos_iff.mpr (hd i)⟩
    rw [isZMatrix_iff]; intro i j hij
    simp only [diagonal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (hM.isZMatrix.offDiag_nonpos hij)

theorem IsHMatrix.perronRoot_entrywiseAbs_jacobiIter_lt_one [NormedDivisionRing K]
    {A : Matrix ι ι K} (hA : A.IsHMatrix) : perronRoot A.jacobiIter.entrywiseAbs < 1 :=
  ((isHMatrix_iff_diag_ne_zero_and_perronRoot_jacobiIter_lt_one A).mp hA).2

/-- **Neumann series of the comparison Jacobi matrix**: for any H-matrix `A`, the powers
`A.jacobiIter.entrywiseAbs ^ k` sum to `(1 - A.jacobiIter.entrywiseAbs)⁻¹`. -/
theorem IsHMatrix.hasSum_pow_entrywiseAbs_jacobiIter [NormedDivisionRing K]
    {A : Matrix ι ι K} (hA : A.IsHMatrix) :
    HasSum (fun k : ℕ ↦ A.jacobiIter.entrywiseAbs ^ k) (1 - A.jacobiIter.entrywiseAbs)⁻¹ :=
  hasSum_pow_inv_one_sub_of_perronRoot_lt_one hA.perronRoot_entrywiseAbs_jacobiIter_lt_one

/-- **Neumann series of the Jacobi iteration matrix**: for any H-matrix `A` over a complete normed
field, `(1 - A.jacobiIter)` is invertible and `∑' k, A.jacobiIter ^ k = (1 - A.jacobiIter)⁻¹`. -/
theorem IsHMatrix.hasSum_pow_jacobiIter [NormedField K] [CompleteSpace K]
    {A : Matrix ι ι K} (hA : A.IsHMatrix) :
    IsUnit (1 - A.jacobiIter) ∧
      HasSum (fun k : ℕ ↦ A.jacobiIter ^ k) (1 - A.jacobiIter)⁻¹ := by
  let H := A.jacobiIter
  have hsumL : HasSum (fun k : ℕ ↦ H.entrywiseAbs ^ k) (1 - H.entrywiseAbs)⁻¹ :=
    hA.hasSum_pow_entrywiseAbs_jacobiIter
  have hsumm_entry : ∀ i j : ι, Summable fun k : ℕ ↦ (H ^ k) i j := fun i j ↦ by
    let eval : Matrix ι ι ℝ →+ ℝ :=
      { toFun := fun M ↦ M i j, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hLij : Summable fun k : ℕ ↦ (H.entrywiseAbs ^ k) i j :=
      hsumL.summable.map eval ((continuous_apply j).comp (continuous_apply i))
    exact hLij.of_norm_bounded fun k ↦ entrywiseAbs_pow_le H k i j
  have hsumm : Summable fun k : ℕ ↦ H ^ k :=
    Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ hsumm_entry i j
  set S := ∑' k : ℕ, H ^ k
  have hsub_lim : Tendsto (fun N : ℕ ↦ (1 : Matrix ι ι K) - H ^ N) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hsumm.tendsto_atTop_zero
  have hleft_eq : (1 - H) * S = 1 := by
    have hleft_sum : HasSum (fun k : ℕ ↦ (1 - H) * H ^ k) ((1 - H) * S) :=
      hsumm.hasSum.mul_left (1 - H)
    have hpart : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (1 - H) * H ^ k) =
        fun N : ℕ ↦ (1 : Matrix ι ι K) - H ^ N := by
      funext N
      simp_rw [show ∀ k : ℕ, (1 - H) * H ^ k = H ^ k - H ^ (k + 1) from
        fun k ↦ by rw [sub_mul, one_mul, pow_succ']]
      rw [Finset.sum_range_sub' (fun k ↦ H ^ k) N, pow_zero]
    exact tendsto_nhds_unique (hpart ▸ hleft_sum.tendsto_sum_nat) hsub_lim
  have hright_eq : S * (1 - H) = 1 := by
    have hright_sum : HasSum (fun k : ℕ ↦ H ^ k * (1 - H)) (S * (1 - H)) :=
      hsumm.hasSum.mul_right (1 - H)
    have hpart : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, H ^ k * (1 - H)) =
        fun N : ℕ ↦ (1 : Matrix ι ι K) - H ^ N := by
      funext N
      simp_rw [show ∀ k : ℕ, H ^ k * (1 - H) = H ^ k - H ^ (k + 1) from
        fun k ↦ by rw [mul_sub, mul_one, pow_succ]]
      rw [Finset.sum_range_sub' (fun k ↦ H ^ k) N, pow_zero]
    exact tendsto_nhds_unique (hpart ▸ hright_sum.tendsto_sum_nat) hsub_lim
  let u : (Matrix ι ι K)ˣ := ⟨1 - H, S, hleft_eq, hright_eq⟩
  have hinv : (1 - H)⁻¹ = S := Matrix.inv_eq_right_inv hleft_eq
  exact ⟨⟨u, rfl⟩, hinv ▸ hsumm.hasSum⟩

/-- Perron-root upper bound for the relaxed Jacobi modulus:
`perronRoot ((1 - ω) • 1 + ω • A.jacobiIter).entrywiseAbs ≤ ‖1 - ω‖ + ‖ω‖ * perronRoot |H|`. -/
theorem perronRoot_entrywiseAbs_relaxedJacobi_le [NormedDivisionRing K]
    (A : Matrix ι ι K) (ω : K) :
    perronRoot ((1 - ω) • (1 : Matrix ι ι K) + ω • A.jacobiIter).entrywiseAbs ≤
      ‖1 - ω‖ + ‖ω‖ * perronRoot A.jacobiIter.entrywiseAbs := by
  set Hω : Matrix ι ι K := (1 - ω) • (1 : Matrix ι ι K) + ω • A.jacobiIter
  set ρ : ℝ := perronRoot A.jacobiIter.entrywiseAbs
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε' : 0 < ε / (‖ω‖ + 1) := div_pos hε (add_pos_of_nonneg_of_pos (norm_nonneg ω) zero_lt_one)
  obtain ⟨u, hu, huH⟩ := exists_pos_vecMul_lt_of_perronRoot_lt
    (M := A.jacobiIter) (γ := ρ + ε / (‖ω‖ + 1)) (by linarith)
  refine perronRoot_entrywiseAbs_le_of_pos_vecMul_le hu
    (add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (perronRoot_nonneg _)))
      hε.le) fun j ↦ ?_
  have h1 : (u ᵥ* Hω.entrywiseAbs) j =
      ‖1 - ω‖ * u j + ‖ω‖ * (u ᵥ* A.jacobiIter.entrywiseAbs) j := by
    rw [show Hω.entrywiseAbs = ‖1 - ω‖ • (1 : Matrix ι ι ℝ) + ‖ω‖ • A.jacobiIter.entrywiseAbs
        from entrywiseAbs_relaxedJacobi_eq A ω,
      vecMul_add, Pi.add_apply, vecMul_smul, vecMul_smul, vecMul_one]
    simp
  have hmul : ‖ω‖ * (u ᵥ* A.jacobiIter.entrywiseAbs) j ≤ ‖ω‖ * ((ρ + ε / (‖ω‖ + 1)) * u j) :=
    mul_le_mul_of_nonneg_left (huH j).le (norm_nonneg ω)
  have hωε : ‖ω‖ * (ε / (‖ω‖ + 1)) ≤ ε := by
    rw [← mul_div_assoc, mul_comm ‖ω‖ ε, mul_div_assoc]
    exact mul_le_of_le_one_right hε.le
      ((div_le_one (by linarith [norm_nonneg ω])).mpr (by linarith))
  rw [h1]; nlinarith [hu j, hωε]

/-- Subcriticality of the relaxed Jacobi iteration matrix whenever
`‖1 - ω‖ + ‖ω‖ * perronRoot A.jacobiIter.entrywiseAbs < 1`. -/
theorem perronRoot_entrywiseAbs_relaxedJacobi_lt_one [NormedDivisionRing K]
    (A : Matrix ι ι K) {ω : K}
    (hω : ‖1 - ω‖ + ‖ω‖ * perronRoot A.jacobiIter.entrywiseAbs < 1) :
    perronRoot ((1 - ω) • (1 : Matrix ι ι K) + ω • A.jacobiIter).entrywiseAbs < 1 :=
  (perronRoot_entrywiseAbs_relaxedJacobi_le A ω).trans_lt hω

/-- Subcriticality of the relaxed Jacobi iteration matrix for an H-matrix over `[RCLike 𝕜]`
and real relaxation parameter `0 < ω < 2 / (1 + perronRoot A.jacobiIter.entrywiseAbs)`. -/
theorem IsHMatrix.perronRoot_entrywiseAbs_relaxedJacobi_lt_one_of_pos_lt {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} (hA : A.IsHMatrix) {ω : ℝ} (hω₀ : 0 < ω)
    (hω₂ : ω < 2 / (1 + perronRoot A.jacobiIter.entrywiseAbs)) :
    perronRoot ((1 - (ω : 𝕜)) • (1 : Matrix ι ι 𝕜) + (ω : 𝕜) • A.jacobiIter).entrywiseAbs < 1 := by
  set ρ := perronRoot A.jacobiIter.entrywiseAbs
  have hρ_lt : ρ < 1 := hA.perronRoot_entrywiseAbs_jacobiIter_lt_one
  have hρ_nn : 0 ≤ ρ := perronRoot_nonneg _
  have h1ρ : 0 < 1 + ρ := by linarith
  have hbound : ‖(1 : 𝕜) - (ω : 𝕜)‖ + ‖(ω : 𝕜)‖ * ρ < 1 := by
    have hnorm1 : ‖(1 : 𝕜) - (ω : 𝕜)‖ = |1 - ω| := by
      rw [show (1 : 𝕜) - (ω : 𝕜) = ((1 - ω : ℝ) : 𝕜) by push_cast; rfl, RCLike.norm_ofReal]
    have hnorm2 : ‖(ω : 𝕜)‖ = ω := RCLike.norm_of_nonneg hω₀.le
    rw [hnorm1, hnorm2]
    rcases le_or_gt ω 1 with hle | hlt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      nlinarith
    · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
      have hmul : ω * (1 + ρ) < 2 := (lt_div_iff₀ h1ρ).mp hω₂
      linarith
  exact perronRoot_entrywiseAbs_relaxedJacobi_lt_one A hbound

end JacobiAndNeumann

/-! ### 5. Ostrowski theorems and sufficient criteria -/

section Ostrowski

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [NormedField K]

/-- **Ostrowski's invertibility theorem (injectivity)**: `A.mulVec` is injective for every
H-matrix `A` over a normed field. -/
theorem IsHMatrix.mulVec_injective {A : Matrix ι ι K} (hA : A.IsHMatrix) :
    Function.Injective A.mulVec := by
  intro x y hxy
  rw [← sub_eq_zero]
  have h0 : A *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  obtain ⟨hu, hinv⟩ := ((isHMatrix_tfae A).out 1 4).mp hA
  have hdet : IsUnit A.comparisonMatrix.det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hle : ∀ i, (A.comparisonMatrix *ᵥ fun j ↦ ‖(x - y) j‖) i ≤ 0 := fun i ↦ by
    have h := A.comparisonMatrix_mulVec_abs_le (x - y) i
    rw [h0, Pi.zero_apply, norm_zero] at h; exact h
  have hvec : ∀ i, ‖(x - y) i‖ ≤ 0 := fun i ↦ by
    have h1 : (A.comparisonMatrix⁻¹ *ᵥ (A.comparisonMatrix *ᵥ fun j ↦ ‖(x - y) j‖)) i ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hinv.apply i j) (hle j)
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at h1
  ext i; exact norm_eq_zero.mp (le_antisymm (hvec i) (norm_nonneg _))

theorem IsHMatrix.isUnit {A : Matrix ι ι K} (hA : A.IsHMatrix) : IsUnit A :=
  mulVec_injective_iff_isUnit.mp hA.mulVec_injective

theorem IsHMatrix.det_ne_zero {A : Matrix ι ι K} (hA : A.IsHMatrix) : A.det ≠ 0 :=
  ((isUnit_iff_isUnit_det A).mp hA.isUnit).ne_zero

theorem IsHMatrix.mulVec_bijective {A : Matrix ι ι K} (hA : A.IsHMatrix) :
    Function.Bijective A.mulVec :=
  ⟨hA.mulVec_injective, mulVec_surjective_iff_isUnit.mpr hA.isUnit⟩

/-- **Ostrowski's inverse comparison bound (entrywise)**: `‖A⁻¹ i j‖ ≤ A.comparisonMatrix⁻¹ i j`.
-/
theorem IsHMatrix.norm_inv_apply_le {A : Matrix ι ι K} (hA : A.IsHMatrix) (i j : ι) :
    ‖A⁻¹ i j‖ ≤ A.comparisonMatrix⁻¹ i j := by
  obtain ⟨hu, hinv⟩ := ((isHMatrix_tfae A).out 1 4).mp hA
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hdetM : IsUnit A.comparisonMatrix.det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  let col : ι → K := fun l ↦ A⁻¹ l j
  have hmul : A *ᵥ col = Pi.single j (1 : K) := by
    ext r
    have hr := congrFun (congrFun (Matrix.mul_nonsing_inv A hdetA) r) j
    simpa [col, mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
      using hr
  have hstep : ∀ r : ι, (A.comparisonMatrix *ᵥ fun l ↦ ‖col l‖) r ≤
      (Pi.single j (1 : ℝ) : ι → ℝ) r := fun r ↦ by
    have h := A.comparisonMatrix_mulVec_abs_le col r
    rw [hmul] at h
    by_cases hrj : r = j
    · subst hrj; simpa using h
    · simpa [Pi.single_eq_of_ne hrj] using h
  have hmult := Finset.sum_le_sum (s := Finset.univ) fun r _ ↦
    mul_le_mul_of_nonneg_left (hstep r) (hinv.apply i r)
  have hlhs : ∑ r, A.comparisonMatrix⁻¹ i r * (A.comparisonMatrix *ᵥ fun l ↦ ‖col l‖) r =
      ‖col i‖ := by
    have h1 : (A.comparisonMatrix⁻¹ *ᵥ (A.comparisonMatrix *ᵥ fun l ↦ ‖col l‖)) i = ‖col i‖ := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetM, Matrix.one_mulVec]
    simpa [mulVec, dotProduct] using h1
  have hrhs : ∑ r, A.comparisonMatrix⁻¹ i r * (Pi.single j (1 : ℝ) : ι → ℝ) r =
      A.comparisonMatrix⁻¹ i j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hrj; simp [Pi.single_eq_of_ne hrj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hlhs, hrhs] at hmult
  exact hmult

theorem IsHMatrix.entrywiseAbs_inv_le {A : Matrix ι ι K} (hA : A.IsHMatrix) (i j : ι) :
    A⁻¹.entrywiseAbs i j ≤ A.comparisonMatrix⁻¹ i j :=
  hA.norm_inv_apply_le i j

theorem IsHMatrix.norm_inv_mulVec_le {A : Matrix ι ι K} (hA : A.IsHMatrix) (y : ι → K) (i : ι) :
    ‖(A⁻¹ *ᵥ y) i‖ ≤ (A.comparisonMatrix⁻¹ *ᵥ fun j ↦ ‖y j‖) i := by
  refine (entrywiseAbs_mulVec_le A⁻¹ y i).trans ?_
  simp only [mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (hA.norm_inv_apply_le i j) (norm_nonneg _)

/-- **Ostrowski's determinant lower bound**: `A.comparisonMatrix.det ≤ ‖A.det‖`. -/
theorem IsHMatrix.det_comparisonMatrix_le_norm_det {A : Matrix ι ι K} (hA : A.IsHMatrix) :
    A.comparisonMatrix.det ≤ ‖A.det‖ := by
  suffices h : ∀ (m : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ], Fintype.card κ = m →
      ∀ (B : Matrix κ κ K), B.IsHMatrix → B.comparisonMatrix.det ≤ ‖B.det‖ by
    let e := Fintype.equivFin ι
    have hBe : (A.submatrix e.symm e.symm).IsHMatrix :=
      (isHMatrix_submatrix_equiv_iff e.symm).mpr hA
    have hdet1 : (A.submatrix e.symm e.symm).comparisonMatrix.det = A.comparisonMatrix.det := by
      rw [comparisonMatrix_submatrix_equiv, det_submatrix_equiv_self]
    have hdet2 : (A.submatrix e.symm e.symm).det = A.det := det_submatrix_equiv_self e.symm A
    simpa [hdet1, hdet2] using
      h (Fintype.card ι) (Fintype.card_fin _) (A.submatrix e.symm e.symm) hBe
  intro m
  induction m with
  | zero =>
    intro κ _ _ hcard B _
    have : IsEmpty κ := Fintype.card_eq_zero_iff.mp hcard
    rw [Matrix.det_isEmpty, Matrix.det_isEmpty, norm_one]
  | succ m ih =>
    intro κ _ _ hcard B hB
    let e : Fin (m + 1) ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
    let C : Matrix (Fin (m + 1)) (Fin (m + 1)) K := B.submatrix e e
    have hC : C.IsHMatrix := (isHMatrix_submatrix_equiv_iff e).mpr hB
    have hdetC : C.det = B.det := det_submatrix_equiv_self e B
    have hdetCM : C.comparisonMatrix.det = B.comparisonMatrix.det := by
      rw [comparisonMatrix_submatrix_equiv, det_submatrix_equiv_self]
    rw [← hdetC, ← hdetCM]
    let f : Fin m → Fin (m + 1) := Fin.succAbove 0
    have hf : Function.Injective f := Fin.succAbove_right_injective
    let C' : Matrix (Fin m) (Fin m) K := C.submatrix f f
    have hC' : C'.IsHMatrix := hC.submatrix_of_injective hf
    have hIH : C'.comparisonMatrix.det ≤ ‖C'.det‖ := ih (Fintype.card_fin m) C' hC'
    have hC'_pos : 0 < C'.comparisonMatrix.det := hC'.det_comparisonMatrix_pos
    have hC_pos : 0 < C.comparisonMatrix.det := hC.det_comparisonMatrix_pos
    have hadj_C : C⁻¹ 0 0 = C'.det / C.det := by
      rw [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
        adjugate_fin_succ_eq_det_submatrix C 0 0]
      simp [C', f, div_eq_inv_mul]
    have hadj_CM :
        C.comparisonMatrix⁻¹ 0 0 = C'.comparisonMatrix.det / C.comparisonMatrix.det := by
      rw [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
        adjugate_fin_succ_eq_det_submatrix C.comparisonMatrix 0 0,
        comparisonMatrix_submatrix_of_injective C hf]
      simp [f, div_eq_inv_mul]
    have hinv_le : ‖C⁻¹ 0 0‖ ≤ C.comparisonMatrix⁻¹ 0 0 := hC.norm_inv_apply_le 0 0
    rw [hadj_C, hadj_CM, norm_div] at hinv_le
    have h1 : ‖C'.det‖ * C.comparisonMatrix.det ≤ C'.comparisonMatrix.det * ‖C.det‖ :=
      (div_le_div_iff₀ (norm_pos_iff.mpr hC.det_ne_zero) hC_pos).mp hinv_le
    have h2 : C'.comparisonMatrix.det * C.comparisonMatrix.det ≤
        ‖C'.det‖ * C.comparisonMatrix.det :=
      mul_le_mul_of_nonneg_right hIH hC_pos.le
    exact le_of_mul_le_mul_left (h2.trans h1) hC'_pos

end Ostrowski

section SufficientClasses

variable {n K : Type*} [Fintype n] [DecidableEq n]

private lemma offDiagRowSum_comparisonMatrix_submatrix_le [NormedField K]
    (A : Matrix n n K) (s : Finset n) (x : s) :
    (A.comparisonMatrix.submatrix Subtype.val Subtype.val).offDiagRowSum x ≤
      A.offDiagRowSum x.val := by
  rw [offDiagRowSum_def, offDiagRowSum_def]
  have hinj : Function.Injective (Subtype.val : s → n) := Subtype.val_injective
  calc ∑ y ∈ Finset.univ.erase x, ‖A.comparisonMatrix x.val y.val‖
      = ∑ z ∈ (Finset.univ.erase x).map ⟨Subtype.val, hinj⟩, ‖A x.val z‖ := by
        rw [Finset.sum_map]; refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hne : x.val ≠ y.val := fun h ↦ (Finset.mem_erase.mp hy).1.symm (Subtype.ext h)
        simp [comparisonMatrix_apply_ne A hne]
    _ ≤ ∑ z ∈ Finset.univ.erase x.val, ‖A x.val z‖ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ norm_nonneg _)
        intro z hz; rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
        exact Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hy).1 (Subtype.ext h), Finset.mem_univ _⟩

theorem IsStrictlyRowDiagDominant.isHMatrix {R : Type*} [SeminormedAddCommGroup R]
    {A : Matrix n n R} (hA : A.IsStrictlyRowDiagDominant) : A.IsHMatrix :=
  (isHMatrix_iff_exists_pos_comparisonMatrix_mulVec_pos A).mpr
    ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one,
      isStrictlyRowDiagDominant_iff_comparisonMatrix_mulVec_pos.mp hA⟩

theorem IsStrictlyColDiagDominant.isHMatrix {R : Type*} [SeminormedAddCommGroup R]
    {A : Matrix n n R} (hA : A.IsStrictlyColDiagDominant) : A.IsHMatrix :=
  (isHMatrix_iff_exists_pos_vecMul_comparisonMatrix_pos A).mpr
    ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one,
      isStrictlyColDiagDominant_iff_vecMul_comparisonMatrix_pos.mp hA⟩

/-- **Taussky's irreducible diagonal dominance H-matrix criterion (row form)**. -/
theorem isHMatrix_of_isRowDiagDominant_of_reachable [NormedField K] {A : Matrix n n K}
    (hdom : A.IsRowDiagDominant)
    (hreach : ∀ i : n, ∃ k : n, Relation.ReflTransGen A.OffDiagAdj i k ∧
      A.offDiagRowSum k < ‖A k k‖) : A.IsHMatrix := by
  rw [isHMatrix_iff, isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
  refine ⟨A.comparisonMatrix_isZMatrix, ?_⟩
  rw [isPMatrix_iff]; intro s _
  let B : Matrix s s ℝ := A.comparisonMatrix.submatrix Subtype.val Subtype.val
  rw [principalMinor_def]; change 0 < B.det
  let M : ℝ → Matrix s s ℝ := fun t ↦ (1 - t) • (1 : Matrix s s ℝ) + t • B
  have hcont : Continuous fun t : ℝ ↦ (M t).det :=
    (continuous_matrix fun _ _ ↦
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).matrix_det
  have h0 : 0 < (M 0).det := by simp [M]
  have hM1_eq : M 1 = B := by ext x y; simp [M]
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).det ≠ 0 := fun t ht ↦ by
    have hdiag_eq : ∀ x : s, (M t) x x = (1 - t) + t * ‖A x.val x.val‖ := fun x ↦ by
      dsimp only [M, B]
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, smul_eq_mul, mul_one, Matrix.submatrix_apply, comparisonMatrix_apply_self]
    have hdiag_nn : ∀ x : s, 0 ≤ (M t) x x := fun x ↦ by
      rw [hdiag_eq x]
      exact add_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg ht.1 (norm_nonneg _))
    have hoff_norm : ∀ x y : s, x ≠ y → ‖(M t) x y‖ = t * ‖A x.val y.val‖ := fun x y hxy ↦ by
      have hxy1 : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
      dsimp only [M, B]
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_ne hxy,
        smul_eq_mul, smul_eq_mul, mul_zero, zero_add, Matrix.submatrix_apply,
        comparisonMatrix_apply_ne A hxy1, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg ht.1, abs_of_nonneg (norm_nonneg _)]
    have hsum_le : ∀ x : s, (M t).offDiagRowSum x ≤ t * A.offDiagRowSum x.val := fun x ↦ by
      rw [offDiagRowSum_def]
      calc ∑ y ∈ Finset.univ.erase x, ‖(M t) x y‖
          = t * ∑ y ∈ Finset.univ.erase x, ‖A x.val y.val‖ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y hy ↦ hoff_norm x y (Finset.mem_erase.mp hy).1.symm
        _ = t * B.offDiagRowSum x := by
            congr 1; rw [offDiagRowSum_def]
            exact Finset.sum_congr rfl fun y hy ↦ by
              have hne_xy : x.val ≠ y.val := fun h ↦ (Finset.mem_erase.mp hy).1.symm (Subtype.ext h)
              simp [B, comparisonMatrix_apply_ne A hne_xy]
        _ ≤ t * A.offDiagRowSum x.val :=
            mul_le_mul_of_nonneg_left (offDiagRowSum_comparisonMatrix_submatrix_le A s x) ht.1
    have hdiag_norm : ∀ x : s, ‖(M t) x x‖ = (1 - t) + t * ‖A x.val x.val‖ := fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hdiag_nn x), hdiag_eq x]
    have hdom_t : (M t).IsRowDiagDominant := fun x ↦ by
      rw [hdiag_norm x]; linarith [hsum_le x, ht.2, mul_le_mul_of_nonneg_left (hdom x.val) ht.1]
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · rw [hM1_eq]
      have hdomB : B.IsRowDiagDominant := by simpa [hM1_eq] using hdom_t
      have hexit_aux : ∀ {u v : n}, Relation.ReflTransGen A.OffDiagAdj u v →
          ∀ (hu : u ∈ s), (∃ k : s, Relation.ReflTransGen B.OffDiagAdj ⟨u, hu⟩ k ∧
            B.offDiagRowSum k < ‖B k k‖) ∨
            (∃ hv : v ∈ s, Relation.ReflTransGen B.OffDiagAdj ⟨u, hu⟩ ⟨v, hv⟩) := by
        intro u v hp
        induction hp with
        | refl => exact fun hu ↦ Or.inr ⟨hu, Relation.ReflTransGen.refl⟩
        | @tail b c _ hbc ih =>
          intro hu
          rcases ih hu with hdone | ⟨hb, hpath_b⟩
          · exact Or.inl hdone
          · by_cases hc : c ∈ s
            · refine Or.inr ⟨hc, hpath_b.tail ?_⟩
              rw [offDiagAdj_iff]
              refine ⟨fun h ↦ hbc.1 (congrArg Subtype.val h), ?_⟩
              simp only [B, submatrix_apply, comparisonMatrix_apply_ne A hbc.1, neg_ne_zero,
                norm_ne_zero_iff]
              exact hbc.2
            · refine Or.inl ⟨⟨b, hb⟩, hpath_b, ?_⟩
              have hdiag_b : ‖B ⟨b, hb⟩ ⟨b, hb⟩‖ = ‖A b b‖ := by
                simp [B, comparisonMatrix_apply_self]
              have hoff_b : B.offDiagRowSum ⟨b, hb⟩ + ‖A b c‖ ≤ A.offDiagRowSum b := by
                rw [offDiagRowSum_def, offDiagRowSum_def]
                have hinj : Function.Injective (Subtype.val : s → n) := Subtype.val_injective
                have hmap_eq : ∑ y ∈ Finset.univ.erase (⟨b, hb⟩ : s), ‖B ⟨b, hb⟩ y‖ =
                    ∑ z ∈ (Finset.univ.erase (⟨b, hb⟩ : s)).map ⟨Subtype.val, hinj⟩,
                      ‖A b z‖ := by
                  rw [Finset.sum_map]; refine Finset.sum_congr rfl fun y hy ↦ ?_
                  have hne_by : b ≠ y.val := fun h ↦ (Finset.mem_erase.mp hy).1.symm (Subtype.ext h)
                  simp [B, comparisonMatrix_apply_ne A hne_by]
                rw [hmap_eq]
                have hdisj : c ∉ (Finset.univ.erase (⟨b, hb⟩ : s)).map ⟨Subtype.val, hinj⟩ := by
                  intro hmem; rcases Finset.mem_map.mp hmem with ⟨y, _, rfl⟩; exact hc y.property
                have hsub : insert c ((Finset.univ.erase (⟨b, hb⟩ : s)).map ⟨Subtype.val, hinj⟩) ⊆
                    Finset.univ.erase b := by
                  intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
                  · exact Finset.mem_erase.mpr ⟨hbc.1.symm, Finset.mem_univ _⟩
                  · rcases Finset.mem_map.mp hz' with ⟨y, hy, rfl⟩
                    exact Finset.mem_erase.mpr
                      ⟨fun h ↦ (Finset.mem_erase.mp hy).1 (Subtype.ext h), Finset.mem_univ _⟩
                have hadd := Finset.sum_insert (f := fun z ↦ ‖A b z‖) hdisj
                linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub
                  fun z _ _ ↦ norm_nonneg (A b z)]
              rw [hdiag_b]; linarith [norm_pos_iff.mpr hbc.2, hdom b]
      have hreachB : ∀ x : s, ∃ k : s, Relation.ReflTransGen B.OffDiagAdj x k ∧
          B.offDiagRowSum k < ‖B k k‖ := fun x ↦ by
        obtain ⟨k, hpk, hstrict⟩ := hreach x.val
        rcases hexit_aux hpk x.property with hdone | ⟨hk, hpath_k⟩
        · exact hdone
        · refine ⟨⟨k, hk⟩, hpath_k, ?_⟩
          have hdiag_k : ‖B ⟨k, hk⟩ ⟨k, hk⟩‖ = ‖A k k‖ := by
            simp [B, comparisonMatrix_apply_self]
          linarith [offDiagRowSum_comparisonMatrix_submatrix_le A s ⟨k, hk⟩]
      exact det_ne_zero_of_isRowDiagDominant_of_reachable hdomB hreachB
    · have hstrict : (M t).IsStrictlyRowDiagDominant := fun x ↦ by
        rw [hdiag_norm x]; linarith [hsum_le x, mul_le_mul_of_nonneg_left (hdom x.val) ht.1]
      exact hstrict.det_ne_zero
  by_contra hle; push Not at hle
  have h1 : (M 1).det ≤ 0 := by rwa [hM1_eq]
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn
    ⟨h1, h0.le⟩
  exact hne t ht ht0

/-- **Taussky's irreducible diagonal dominance H-matrix criterion (column form)**. -/
theorem isHMatrix_of_isColDiagDominant_of_reachable [NormedField K] {A : Matrix n n K}
    (hdom : A.IsColDiagDominant)
    (hreach : ∀ j : n, ∃ k : n, Relation.ReflTransGen Aᵀ.OffDiagAdj j k ∧
      A.offDiagColSum k < ‖A k k‖) : A.IsHMatrix := by
  rw [← isHMatrix_transpose_iff]
  exact isHMatrix_of_isRowDiagDominant_of_reachable
    (isColDiagDominant_iff_transpose.mp hdom) (by simpa [offDiagRowSum_transpose] using hreach)

theorem IsStieltjes.isHMatrix {A : Matrix n n ℝ} (hA : A.IsStieltjes) : A.IsHMatrix :=
  (isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨hA.isZMatrix, isPMatrix_of_posDef hA.posDef⟩).isHMatrix

theorem isHMatrix_finTwo_iff [NormedAddCommGroup K] (A : Matrix (Fin 2) (Fin 2) K) :
    A.IsHMatrix ↔ 0 < ‖A 0 0‖ ∧ ‖A 0 1‖ * ‖A 1 0‖ < ‖A 0 0‖ * ‖A 1 1‖ := by
  rw [isHMatrix_iff]
  have hZ : A.comparisonMatrix.IsZMatrix := A.comparisonMatrix_isZMatrix
  have htfae := (isNonsingularMMatrix_finTwo_tfae hZ).out 1 3
  rw [htfae, comparisonMatrix_apply_self, Matrix.det_fin_two,
    comparisonMatrix_apply_self, comparisonMatrix_apply_self,
    comparisonMatrix_apply_ne A (by decide), comparisonMatrix_apply_ne A (by decide)]
  simp [sub_pos]

end SufficientClasses

/-! ### 6. Separation and sharpness witnesses -/

section Witnesses

/-- **Positive `Fin 2` non-diagonally-dominant H-matrix witness**: `A = [[2, 3], [-1, 2]]`. -/
theorem exists_isHMatrix_not_diagDominant_twoByTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsHMatrix ∧ IsUnit A ∧ perronRoot A.jacobiIter.entrywiseAbs < 1 ∧
        ¬ A.IsRowDiagDominant ∧ ¬ A.IsColDiagDominant ∧ ¬ A.IsZMatrix := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 3], ![-1, 2]]
  have hH : A.IsHMatrix := by rw [isHMatrix_finTwo_iff]; norm_num [A]
  have hnotRow : ¬ A.IsRowDiagDominant := fun h ↦ by
    have h0 := h 0
    rw [offDiagRowSum_def, show (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} by decide,
      Finset.sum_singleton] at h0
    norm_num [A] at h0
  have hnotCol : ¬ A.IsColDiagDominant := fun h ↦ by
    have h1 := h 1
    rw [offDiagColSum_def, show (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} by decide,
      Finset.sum_singleton] at h1
    norm_num [A] at h1
  have hnotZ : ¬ A.IsZMatrix := fun h ↦ by
    have h01 := h.offDiag_nonpos (by decide : (0 : Fin 2) ≠ 1)
    norm_num [A] at h01
  exact ⟨A, hH, hH.isUnit, hH.perronRoot_entrywiseAbs_jacobiIter_lt_one, hnotRow, hnotCol, hnotZ⟩

/-- **Negative `Fin 2` witness**: `B = [[1, 2], [2, 1]]` is invertible with positive diagonal,
yet is not an H-matrix. -/
theorem exists_isUnit_not_isHMatrix_twoByTwo :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      IsUnit B ∧ (∀ i, 0 < B i i) ∧ ¬ B.IsHMatrix := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![2, 1]]
  have hdet : B.det ≠ 0 := by rw [Matrix.det_fin_two]; norm_num [B]
  have hnotH : ¬ B.IsHMatrix := by rw [isHMatrix_finTwo_iff]; norm_num [B]
  exact ⟨B, B.isUnit_iff_isUnit_det.mpr hdet.isUnit, fun i ↦ by fin_cases i <;> norm_num [B], hnotH⟩

/-- **Negative `Fin 3` SPD witness**: `C = [[2, 1, -1], [1, 2, -1], [-1, -1, 2]]` is symmetric
positive definite, yet is not an H-matrix. -/
theorem exists_posDef_not_isHMatrix_threeByThree :
    ∃ C : Matrix (Fin 3) (Fin 3) ℝ, C.PosDef ∧ ¬ C.IsHMatrix := by
  let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 1, -1], ![1, 2, -1], ![-1, -1, 2]]
  have hH : C.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [C]
  have hPD : C.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hH, fun x hx ↦ ?_⟩
    have hquad : star x ⬝ᵥ (C *ᵥ x) =
        (x 0 + x 1 - x 2) ^ 2 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      simp [dotProduct, mulVec, Fin.sum_univ_three, C]; ring
    rw [hquad]
    have hsum_pos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
        by_contra hall; push Not at hall
        apply hx; ext i; fin_cases i <;> simp [hall]
      rcases hne with h0 | h1 | h2
      · linarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 2)]
      · linarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0), sq_nonneg (x 2)]
      · linarith [sq_pos_of_ne_zero h2, sq_nonneg (x 0), sq_nonneg (x 1)]
    linarith [sq_nonneg (x 0 + x 1 - x 2)]
  have hnotH : ¬ C.IsHMatrix := fun hCH ↦ by
    have hmul : C.comparisonMatrix *ᵥ ![1, 1, 1] = 0 := by
      ext i; fin_cases i <;> simp [C, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
    have hinj := hCH.isNonsingularMMatrix.isPMatrix.mulVec_injective
    have h0 : (![1, 1, 1] : Fin 3 → ℝ) = 0 := hinj (by rw [hmul, mulVec_zero])
    exact one_ne_zero (congrFun h0 0)
  exact ⟨C, hPD, hnotH⟩

/-- **Complex non-diagonal, non-Hermitian, non-diagonally-dominant `Fin 2` H-matrix witness**:
`Z = [[3, 3 + 4i], [1, 3]]`. -/
theorem exists_isHMatrix_complex_twoByTwo :
    ∃ Z : Matrix (Fin 2) (Fin 2) ℂ,
      Z.IsHMatrix ∧ IsUnit Z ∧ ¬ Z.IsHermitian ∧ ¬ Z.IsRowDiagDominant ∧
        ¬ Z.IsColDiagDominant ∧ Z.comparisonMatrix.det ≤ ‖Z.det‖ ∧
        ∀ i j, ‖Z⁻¹ i j‖ ≤ Z.comparisonMatrix⁻¹ i j := by
  let Z : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![3, 3 + 4 * Complex.I], ![1, 3]]
  have h5 : ‖(3 : ℂ) + 4 * Complex.I‖ = 5 := by
    have hsq : ‖(3 : ℂ) + 4 * Complex.I‖ ^ 2 = 25 := by
      rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; norm_num
    nlinarith [norm_nonneg ((3 : ℂ) + 4 * Complex.I)]
  have hnorm01 : ‖Z 0 1‖ = 5 := by simpa [Z] using h5
  have hH : Z.IsHMatrix := by
    rw [isHMatrix_finTwo_iff]
    have h00 : ‖Z 0 0‖ = 3 := by simp [Z]
    have h11 : ‖Z 1 1‖ = 3 := by simp [Z]
    have h10 : ‖Z 1 0‖ = 1 := by simp [Z]
    rw [h00, hnorm01, h10, h11]; norm_num
  have hnotHerm : ¬ Z.IsHermitian := fun h ↦ by
    have h01 := congrArg Complex.re (h.apply 0 1)
    simp [Z] at h01
  have hnotRow : ¬ Z.IsRowDiagDominant := fun h ↦ by
    have h0 := h 0
    rw [offDiagRowSum_def, show (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} by decide,
      Finset.sum_singleton, hnorm01] at h0
    have h00 : ‖Z 0 0‖ = 3 := by simp [Z]
    linarith
  have hnotCol : ¬ Z.IsColDiagDominant := fun h ↦ by
    have h1 := h 1
    rw [offDiagColSum_def, show (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} by decide,
      Finset.sum_singleton, hnorm01] at h1
    have h11 : ‖Z 1 1‖ = 3 := by simp [Z]
    linarith
  exact ⟨Z, hH, hH.isUnit, hnotHerm, hnotRow, hnotCol, hH.det_comparisonMatrix_le_norm_det,
    hH.norm_inv_apply_le⟩

/-- On any nontrivial finite index type, there exists a real matrix with unit diagonal that is not
an H-matrix. -/
theorem exists_not_isHMatrix_nontrivial {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    ∃ A : Matrix ι ι ℝ, (∀ i, A i i = 1) ∧ ¬ A.IsHMatrix := by
  let A : Matrix ι ι ℝ := fun _ _ ↦ 1
  refine ⟨A, fun _ ↦ rfl, fun hH ↦ ?_⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let f : Fin 2 → ι := fun k ↦ if k = 0 then i else j
  have hf : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [f, hij, hij.symm] at hab ⊢
  have h2 := hH.submatrix_of_injective hf
  rw [isHMatrix_finTwo_iff] at h2
  have h2' := h2.2
  dsimp only [Matrix.submatrix, A, f] at h2'
  norm_num at h2'

end Witnesses

end Matrix
