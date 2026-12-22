module

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spectral Diagonalization, Conditioning, and Symmetry Degeneracy of 2D Dirichlet Laplacians

This module develops the complete orthonormal Discrete Sine Transform Type I (DST-I) spectral
theory, conditioning and asymptotic scaling laws, and square-grid symmetry degeneracy for the
1D and 2D finite-difference Dirichlet Laplacians on top of
`PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian` and
`PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D`:

1. **Orthonormal 2D DST-I transform and exact spectral diagonalization**:
   the 2D DST-I matrix `NumericalAnalysis.dstTwoMatrix m₁ m₂ = Q_{m₁} ⊗ₖ Q_{m₂}` (symmetry,
   involution `Q₂D * Q₂D = 1`, orthogonality `Q₂D ∈ O(m₁ × m₂)`, invertibility), the exact 1D
   and 2D eigenvalues `dirichletLaplacian1DEig` and `dirichletLaplacian2DEig` with positivity
   under `h ≠ 0` (resp. `h₁ ≠ 0 ∨ h₂ ≠ 0`), exact diagonalization
   `dirichletLaplacian2DMatrix_eq_dstTwoMatrix_mul_diagonal`, orthonormal eigenbasis action on
   `dstTwoMatrix m₁ m₂ *ᵥ Pi.single jk 1`, and exact real spectrum characterizations
   `spectrum ℝ L = Set.range λ`.
2. **Strict monotonicity, condition numbers, normalized spectrum, and asymptotic scaling**:
   strict monotonicity of `Matrix.poissonTridiagEig` and `dirichletLaplacian1DEig`, exact
   extremal eigenvalues and spectral condition numbers `dirichletLaplacian1DCond` and
   `dirichletLaplacian2DCond`, the square-grid condition number identity `κ_2D(N) = κ_1D(N)`,
   normalized eigenvalues in `(0, 1]` with `λ_min / λ_max = 1 / κ`, and the asymptotic scaling
   law `κ_1D(N) / ((4 / π²) * (N + 1)²) → 1` as `N → ∞`.
3. **2D square-grid symmetry degeneracy and distinct eigenvalue count**:
   swap symmetry `λ_{(j, k)} = λ_{(k, j)}`, the upper-triangular distinct eigenvalue bound
   `#(spectrum) ≤ m * (m + 1) / 2`, and strict degeneracy `#(spectrum) < m * m` for `m ≥ 2`
   witnessed by the orthonormal degenerate pair `(0, 1)` and `(1, 0)`.
4. **Concrete non-vacuity and sharpness witnesses**:
   `m = 1` (`κ = 1`), `m = 2` (`κ = 3`, `(0, 1) ↔ (1, 0)` degeneracy, `h = 1 / 3` spectrum),
   `m = 4` (`≤ 10 < 16` distinct eigenvalues), and sharpness counterexamples at `N = 0`,
   vanishing spacing `h₁ = h₂ = 0`, anisotropic spacing `h₁ ≠ h₂`, and rectangular grids `N₁ ≠ N₂`.

## Main declarations

* `NumericalAnalysis.dstTwoMatrix`, `NumericalAnalysis.isSymm_dstTwoMatrix`,
  `NumericalAnalysis.dstTwoMatrix_mul_self`, `NumericalAnalysis.dstTwoMatrix_mem_orthogonalGroup`,
  `NumericalAnalysis.isUnit_dstTwoMatrix`, `NumericalAnalysis.dstTwoMatrix_inv`.
* `NumericalAnalysis.dirichletLaplacian1DEig`, `NumericalAnalysis.dirichletLaplacian2DEig`,
  `NumericalAnalysis.dirichletLaplacian2DMatrix_eq_dstTwoMatrix_mul_diagonal`,
  `NumericalAnalysis.mulVec_dirichletLaplacian2DMatrix_dstTwoMatrix_single`,
  `NumericalAnalysis.spectrum_dirichletLaplacian1D`,
  `NumericalAnalysis.spectrum_dirichletLaplacian2DMatrix`.
* `NumericalAnalysis.strictMono_poissonTridiagEig`, `NumericalAnalysis.dirichletLaplacian1DCond`,
  `NumericalAnalysis.dirichletLaplacian2DCond`, `NumericalAnalysis.dirichletLaplacian2DCond_square`,
  `NumericalAnalysis.dirichletLaplacian2DEig_div_max_mem_Ioc`,
  `NumericalAnalysis.dirichletLaplacian2DEig_min_div_max_eq_inv_cond`,
  `NumericalAnalysis.tendsto_dirichletLaplacian1DCond_div`.
* `NumericalAnalysis.dirichletLaplacian2DEig_swap`,
  `NumericalAnalysis.card_image_dirichletLaplacian2DEig_le`,
  `NumericalAnalysis.card_image_dirichletLaplacian2DEig_lt_sq`.

## References

* Krishnan Suresh, *Spectrally Corrected Polynomial Approximation for Quantum Singular Value
  Transformation*, arXiv:2603.03998 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Kronecker Matrix

namespace NumericalAnalysis

/-! ### 1. Orthonormal 2D DST-I Transform and Exact Spectral Diagonalization -/

section DSTTwoSpectral

/-- The `(m₁ * m₂) × (m₁ * m₂)` orthonormal 2D Discrete Sine Transform Type I (DST-I) matrix,
defined as the Kronecker product `Matrix.dstOneMatrix m₁ ⊗ₖ Matrix.dstOneMatrix m₂`. -/
noncomputable def dstTwoMatrix (m₁ m₂ : ℕ) :
    Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ :=
  Matrix.dstOneMatrix m₁ ⊗ₖ Matrix.dstOneMatrix m₂

/-- Definitional unfolding of `NumericalAnalysis.dstTwoMatrix`. -/
theorem dstTwoMatrix_def (m₁ m₂ : ℕ) :
    dstTwoMatrix m₁ m₂ = Matrix.dstOneMatrix m₁ ⊗ₖ Matrix.dstOneMatrix m₂ :=
  rfl

/-- Entrywise formula for `NumericalAnalysis.dstTwoMatrix`. -/
@[simp, grind =]
theorem dstTwoMatrix_apply (m₁ m₂ : ℕ) (p q : Fin m₁ × Fin m₂) :
    dstTwoMatrix m₁ m₂ p q =
      Matrix.dstOneMatrix m₁ p.1 q.1 * Matrix.dstOneMatrix m₂ p.2 q.2 :=
  rfl

/-- `NumericalAnalysis.dstTwoMatrix m₁ m₂` is symmetric. -/
theorem isSymm_dstTwoMatrix (m₁ m₂ : ℕ) : (dstTwoMatrix m₁ m₂).IsSymm := by
  rw [dstTwoMatrix_def, Matrix.IsSymm, Matrix.transpose_kronecker,
    (Matrix.isSymm_dstOneMatrix m₁).eq, (Matrix.isSymm_dstOneMatrix m₂).eq]

/-- The 2D DST-I matrix is an involution: `Q₂D * Q₂D = 1`. -/
@[simp]
theorem dstTwoMatrix_mul_self (m₁ m₂ : ℕ) :
    dstTwoMatrix m₁ m₂ * dstTwoMatrix m₁ m₂ = 1 := by
  rw [dstTwoMatrix_def, ← Matrix.mul_kronecker_mul, Matrix.dstOneMatrix_mul_self,
    Matrix.dstOneMatrix_mul_self, Matrix.one_kronecker_one]

/-- `NumericalAnalysis.dstTwoMatrix m₁ m₂` belongs to the real orthogonal group
`O(Fin m₁ × Fin m₂)`. -/
theorem dstTwoMatrix_mem_orthogonalGroup (m₁ m₂ : ℕ) :
    dstTwoMatrix m₁ m₂ ∈ Matrix.orthogonalGroup (Fin m₁ × Fin m₂) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, (isSymm_dstTwoMatrix m₁ m₂).eq, dstTwoMatrix_mul_self]

/-- `NumericalAnalysis.dstTwoMatrix m₁ m₂` is invertible (`IsUnit`). -/
theorem isUnit_dstTwoMatrix (m₁ m₂ : ℕ) : IsUnit (dstTwoMatrix m₁ m₂) :=
  ⟨⟨dstTwoMatrix m₁ m₂, dstTwoMatrix m₁ m₂,
    dstTwoMatrix_mul_self m₁ m₂, dstTwoMatrix_mul_self m₁ m₂⟩, rfl⟩

/-- `NumericalAnalysis.dstTwoMatrix m₁ m₂` equals its own matrix inverse. -/
@[simp]
theorem dstTwoMatrix_inv (m₁ m₂ : ℕ) : (dstTwoMatrix m₁ m₂)⁻¹ = dstTwoMatrix m₁ m₂ :=
  Matrix.inv_eq_right_inv (dstTwoMatrix_mul_self m₁ m₂)

/-- The `k`-th eigenvalue of `Matrix.dirichletLaplacian1D m h`:
`(1 / h ^ 2) * Matrix.poissonTridiagEig m k`. -/
noncomputable def dirichletLaplacian1DEig (m : ℕ) (h : ℝ) (k : Fin m) : ℝ :=
  (1 / h ^ 2) * Matrix.poissonTridiagEig m k

/-- Definitional unfolding of `NumericalAnalysis.dirichletLaplacian1DEig`. -/
theorem dirichletLaplacian1DEig_def (m : ℕ) (h : ℝ) (k : Fin m) :
    dirichletLaplacian1DEig m h k = (1 / h ^ 2) * Matrix.poissonTridiagEig m k :=
  rfl

/-- Sine-squared closed form of `NumericalAnalysis.dirichletLaplacian1DEig`:
`λ_k(L_{m,h}) = (4 / h ^ 2) * sin(((k + 1) π) / (2(m + 1))) ^ 2`. -/
theorem dirichletLaplacian1DEig_eq (m : ℕ) (h : ℝ) (k : Fin m) :
    dirichletLaplacian1DEig m h k =
      (4 / h ^ 2) * Real.sin (((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2 := by
  rw [dirichletLaplacian1DEig_def, Matrix.poissonTridiagEig_def]
  ring

/-- Every 1D Dirichlet Laplacian eigenvalue is nonnegative (including at `h = 0`). -/
theorem dirichletLaplacian1DEig_nonneg (m : ℕ) (h : ℝ) (k : Fin m) :
    0 ≤ dirichletLaplacian1DEig m h k := by
  rw [dirichletLaplacian1DEig_def]
  exact mul_nonneg (by positivity) (Matrix.poissonTridiagEig_pos m k).le

/-- Every 1D Dirichlet Laplacian eigenvalue is strictly positive whenever `h ≠ 0`. -/
theorem dirichletLaplacian1DEig_pos (m : ℕ) {h : ℝ} (hh : h ≠ 0) (k : Fin m) :
    0 < dirichletLaplacian1DEig m h k := by
  rw [dirichletLaplacian1DEig_def]
  exact mul_pos (by positivity) (Matrix.poissonTridiagEig_pos m k)

/-- At degenerate grid spacing `h = 0`, every 1D eigenvalue vanishes. -/
@[simp]
theorem dirichletLaplacian1DEig_zero_spacing (m : ℕ) (k : Fin m) :
    dirichletLaplacian1DEig m 0 k = 0 := by
  simp [dirichletLaplacian1DEig_def]

/-- Exact DST-I diagonalization of `Matrix.dirichletLaplacian1D m h` in terms of
`NumericalAnalysis.dirichletLaplacian1DEig`. -/
theorem dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal_eig (m : ℕ) (h : ℝ) :
    Matrix.dirichletLaplacian1D m h =
      Matrix.dstOneMatrix m * Matrix.diagonal (dirichletLaplacian1DEig m h) *
        Matrix.dstOneMatrix m :=
  Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal m h

/-- The `(j, k)`-th eigenvalue of `NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂`:
`dirichletLaplacian1DEig m₁ h₁ jk.1 + dirichletLaplacian1DEig m₂ h₂ jk.2`. -/
noncomputable def dirichletLaplacian2DEig (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) (jk : Fin m₁ × Fin m₂) : ℝ :=
  dirichletLaplacian1DEig m₁ h₁ jk.1 + dirichletLaplacian1DEig m₂ h₂ jk.2

/-- Definitional unfolding of `NumericalAnalysis.dirichletLaplacian2DEig`. -/
theorem dirichletLaplacian2DEig_def (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) (jk : Fin m₁ × Fin m₂) :
    dirichletLaplacian2DEig m₁ m₂ h₁ h₂ jk =
      dirichletLaplacian1DEig m₁ h₁ jk.1 + dirichletLaplacian1DEig m₂ h₂ jk.2 :=
  rfl

/-- Evaluation of `NumericalAnalysis.dirichletLaplacian2DEig` on a pair `(j, k)`. -/
@[simp, grind =]
theorem dirichletLaplacian2DEig_apply (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) (j : Fin m₁) (k : Fin m₂) :
    dirichletLaplacian2DEig m₁ m₂ h₁ h₂ (j, k) =
      dirichletLaplacian1DEig m₁ h₁ j + dirichletLaplacian1DEig m₂ h₂ k :=
  rfl

/-- Sine-squared closed form of `NumericalAnalysis.dirichletLaplacian2DEig`. -/
theorem dirichletLaplacian2DEig_eq (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) (j : Fin m₁) (k : Fin m₂) :
    dirichletLaplacian2DEig m₁ m₂ h₁ h₂ (j, k) =
      (4 / h₁ ^ 2) * Real.sin (((j.val + 1 : ℝ) * Real.pi) / (2 * ((m₁ : ℝ) + 1))) ^ 2 +
        (4 / h₂ ^ 2) * Real.sin (((k.val + 1 : ℝ) * Real.pi) / (2 * ((m₂ : ℝ) + 1))) ^ 2 := by
  rw [dirichletLaplacian2DEig_apply, dirichletLaplacian1DEig_eq, dirichletLaplacian1DEig_eq]

/-- Every 2D Dirichlet Laplacian eigenvalue is nonnegative (including degenerate spacings). -/
theorem dirichletLaplacian2DEig_nonneg (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) (jk : Fin m₁ × Fin m₂) :
    0 ≤ dirichletLaplacian2DEig m₁ m₂ h₁ h₂ jk :=
  add_nonneg (dirichletLaplacian1DEig_nonneg m₁ h₁ jk.1)
    (dirichletLaplacian1DEig_nonneg m₂ h₂ jk.2)

/-- Every 2D Dirichlet Laplacian eigenvalue is strictly positive whenever `h₁ ≠ 0 ∨ h₂ ≠ 0`. -/
theorem dirichletLaplacian2DEig_pos (m₁ m₂ : ℕ) {h₁ h₂ : ℝ} (hne : h₁ ≠ 0 ∨ h₂ ≠ 0)
    (jk : Fin m₁ × Fin m₂) :
    0 < dirichletLaplacian2DEig m₁ m₂ h₁ h₂ jk := by
  rw [dirichletLaplacian2DEig_def]
  rcases hne with hh₁ | hh₂
  · exact add_pos_of_pos_of_nonneg (dirichletLaplacian1DEig_pos m₁ hh₁ jk.1)
      (dirichletLaplacian1DEig_nonneg m₂ h₂ jk.2)
  · exact add_pos_of_nonneg_of_pos (dirichletLaplacian1DEig_nonneg m₁ h₁ jk.1)
      (dirichletLaplacian1DEig_pos m₂ hh₂ jk.2)

/-- Exact positivity characterization for `NumericalAnalysis.dirichletLaplacian2DEig`:
`0 < dirichletLaplacian2DEig m₁ m₂ h₁ h₂ jk ↔ h₁ ≠ 0 ∨ h₂ ≠ 0`. -/
theorem dirichletLaplacian2DEig_pos_iff (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) (jk : Fin m₁ × Fin m₂) :
    0 < dirichletLaplacian2DEig m₁ m₂ h₁ h₂ jk ↔ h₁ ≠ 0 ∨ h₂ ≠ 0 := by
  refine ⟨fun hpos ↦ ?_, fun hne ↦ dirichletLaplacian2DEig_pos m₁ m₂ hne jk⟩
  by_contra hzero
  rw [not_or, not_ne_iff, not_ne_iff] at hzero
  rcases hzero with ⟨rfl, rfl⟩
  simp [dirichletLaplacian2DEig_def] at hpos

/-- **Exact 2D DST-I spectral diagonalization of `NumericalAnalysis.dirichletLaplacian2DMatrix`**:
`L_{2D} = Q₂D * diagonal (dirichletLaplacian2DEig m₁ m₂ h₁ h₂) * Q₂D`. -/
theorem dirichletLaplacian2DMatrix_eq_dstTwoMatrix_mul_diagonal
    (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) :
    dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ =
      dstTwoMatrix m₁ m₂ * Matrix.diagonal (dirichletLaplacian2DEig m₁ m₂ h₁ h₂) *
        dstTwoMatrix m₁ m₂ := by
  let Q₁ := Matrix.dstOneMatrix m₁
  let Q₂ := Matrix.dstOneMatrix m₂
  let d₁ := dirichletLaplacian1DEig m₁ h₁
  let d₂ := dirichletLaplacian1DEig m₂ h₂
  have hL1 : Matrix.dirichletLaplacian1D m₁ h₁ = Q₁ * Matrix.diagonal d₁ * Q₁ :=
    dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal_eig m₁ h₁
  have hL2 : Matrix.dirichletLaplacian1D m₂ h₂ = Q₂ * Matrix.diagonal d₂ * Q₂ :=
    dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal_eig m₂ h₂
  have hone1 : (1 : Matrix (Fin m₁) (Fin m₁) ℝ) = Q₁ * 1 * Q₁ := by
    rw [Matrix.mul_one, Matrix.dstOneMatrix_mul_self]
  have hone2 : (1 : Matrix (Fin m₂) (Fin m₂) ℝ) = Q₂ * 1 * Q₂ := by
    rw [Matrix.mul_one, Matrix.dstOneMatrix_mul_self]
  have hterm1 :
      Matrix.dirichletLaplacian1D m₁ h₁ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ) =
        dstTwoMatrix m₁ m₂ * Matrix.diagonal (fun jk : Fin m₁ × Fin m₂ ↦ d₁ jk.1) *
          dstTwoMatrix m₁ m₂ := by
    calc Matrix.dirichletLaplacian1D m₁ h₁ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ)
        = (Q₁ * Matrix.diagonal d₁ * Q₁) ⊗ₖ (Q₂ * 1 * Q₂) := by rw [← hL1, ← hone2]
      _ = (Q₁ ⊗ₖ Q₂) * (Matrix.diagonal d₁ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ)) *
            (Q₁ ⊗ₖ Q₂) := by simp only [Matrix.mul_kronecker_mul]
      _ = dstTwoMatrix m₁ m₂ * Matrix.diagonal (fun jk : Fin m₁ × Fin m₂ ↦ d₁ jk.1) *
            dstTwoMatrix m₁ m₂ := by
          rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
          simp [dstTwoMatrix_def, Q₁, Q₂]
  have hterm2 :
      (1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ Matrix.dirichletLaplacian1D m₂ h₂ =
        dstTwoMatrix m₁ m₂ * Matrix.diagonal (fun jk : Fin m₁ × Fin m₂ ↦ d₂ jk.2) *
          dstTwoMatrix m₁ m₂ := by
    calc (1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ Matrix.dirichletLaplacian1D m₂ h₂
        = (Q₁ * 1 * Q₁) ⊗ₖ (Q₂ * Matrix.diagonal d₂ * Q₂) := by rw [← hone1, ← hL2]
      _ = (Q₁ ⊗ₖ Q₂) * ((1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ Matrix.diagonal d₂) *
            (Q₁ ⊗ₖ Q₂) := by simp only [Matrix.mul_kronecker_mul]
      _ = dstTwoMatrix m₁ m₂ * Matrix.diagonal (fun jk : Fin m₁ × Fin m₂ ↦ d₂ jk.2) *
            dstTwoMatrix m₁ m₂ := by
          rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
          simp [dstTwoMatrix_def, Q₁, Q₂]
  calc dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂
      = Matrix.dirichletLaplacian1D m₁ h₁ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ) +
          (1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ Matrix.dirichletLaplacian1D m₂ h₂ := by
          rw [dirichletLaplacian2DMatrix_def, Matrix.kroneckerSum_def]
    _ = dstTwoMatrix m₁ m₂ * Matrix.diagonal (fun jk ↦ d₁ jk.1) * dstTwoMatrix m₁ m₂ +
          dstTwoMatrix m₁ m₂ * Matrix.diagonal (fun jk ↦ d₂ jk.2) * dstTwoMatrix m₁ m₂ := by
          rw [hterm1, hterm2]
    _ = dstTwoMatrix m₁ m₂ *
          (Matrix.diagonal (fun jk ↦ d₁ jk.1) + Matrix.diagonal (fun jk ↦ d₂ jk.2)) *
          dstTwoMatrix m₁ m₂ := by
          rw [← Matrix.add_mul, ← Matrix.mul_add]
    _ = dstTwoMatrix m₁ m₂ * Matrix.diagonal (dirichletLaplacian2DEig m₁ m₂ h₁ h₂) *
          dstTwoMatrix m₁ m₂ := by
          rw [Matrix.diagonal_add]
          rfl

private lemma dotProduct_symm_invol_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (hQsym : Qᵀ = Q) (hQsq : Q * Q = 1) (x y : ι → ℝ) :
    dotProduct (Q *ᵥ x) (Q *ᵥ y) = dotProduct x y := by
  have hQx : x ᵥ* Q = Q *ᵥ x := by
    calc x ᵥ* Q = x ᵥ* Qᵀ := by rw [hQsym]
      _ = Q *ᵥ x := Matrix.vecMul_transpose Q x
  calc dotProduct (Q *ᵥ x) (Q *ᵥ y)
      = dotProduct (x ᵥ* Q) (Q *ᵥ y) := by rw [hQx]
    _ = dotProduct ((x ᵥ* Q) ᵥ* Q) y := Matrix.dotProduct_mulVec (x ᵥ* Q) Q y
    _ = dotProduct (x ᵥ* (Q * Q)) y := by rw [Matrix.vecMul_vecMul]
    _ = dotProduct x y := by rw [hQsq, Matrix.vecMul_one]

private lemma dotProduct_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    dotProduct (Pi.single a (1 : ℝ)) (Pi.single b (1 : ℝ)) = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    simp [dotProduct, Pi.single_apply]
  · simp [dotProduct, Pi.single_apply, hab, Ne.symm hab]

/-- Orthonormality of the 1D DST-I eigenbasis vectors `Matrix.dstOneMatrix m *ᵥ Pi.single k 1`. -/
theorem dotProduct_dstOneMatrix_mulVec_single (m : ℕ) (k l : Fin m) :
    dotProduct (Matrix.dstOneMatrix m *ᵥ Pi.single k (1 : ℝ))
      (Matrix.dstOneMatrix m *ᵥ Pi.single l (1 : ℝ)) = if k = l then 1 else 0 := by
  rw [dotProduct_symm_invol_mulVec _ (Matrix.isSymm_dstOneMatrix m).eq
    (Matrix.dstOneMatrix_mul_self m), dotProduct_single_one]

/-- Every 1D DST-I eigenbasis vector `Matrix.dstOneMatrix m *ᵥ Pi.single k 1` has unit Euclidean
norm (`v ⬝ᵥ v = 1`). -/
theorem dotProduct_dstOneMatrix_mulVec_single_self (m : ℕ) (k : Fin m) :
    dotProduct (Matrix.dstOneMatrix m *ᵥ Pi.single k (1 : ℝ))
      (Matrix.dstOneMatrix m *ᵥ Pi.single k (1 : ℝ)) = 1 := by
  simpa using dotProduct_dstOneMatrix_mulVec_single m k k

/-- Every 1D DST-I column `(Matrix.dstOneMatrix m).col k` has unit Euclidean norm. -/
@[simp]
theorem dotProduct_dstOneMatrix_col_self (m : ℕ) (k : Fin m) :
    dotProduct ((Matrix.dstOneMatrix m).col k) ((Matrix.dstOneMatrix m).col k) = 1 := by
  simpa using dotProduct_dstOneMatrix_mulVec_single_self m k

/-- Every 1D DST-I eigenbasis vector `Matrix.dstOneMatrix m *ᵥ Pi.single k 1` is nonzero. -/
theorem dstOneMatrix_mulVec_single_ne_zero (m : ℕ) (k : Fin m) :
    Matrix.dstOneMatrix m *ᵥ Pi.single k (1 : ℝ) ≠ 0 := by
  intro h0
  have h1 := dotProduct_dstOneMatrix_mulVec_single_self m k
  rw [h0, dotProduct_zero] at h1
  exact zero_ne_one h1

/-- Exact eigenpair action of `Matrix.dirichletLaplacian1D m h` on the 1D DST-I unit eigenvector
`Matrix.dstOneMatrix m *ᵥ Pi.single k 1`. -/
theorem mulVec_dirichletLaplacian1D_dstOneMatrix_single (m : ℕ) (h : ℝ) (k : Fin m) :
    Matrix.dirichletLaplacian1D m h *ᵥ (Matrix.dstOneMatrix m *ᵥ Pi.single k (1 : ℝ)) =
      dirichletLaplacian1DEig m h k • (Matrix.dstOneMatrix m *ᵥ Pi.single k (1 : ℝ)) := by
  have hQQ : Matrix.dstOneMatrix m *ᵥ (Matrix.dstOneMatrix m *ᵥ Pi.single k (1 : ℝ)) =
      Pi.single k (1 : ℝ) := by
    rw [Matrix.mulVec_mulVec, Matrix.dstOneMatrix_mul_self, Matrix.one_mulVec]
  have hdiag :
      Matrix.diagonal (dirichletLaplacian1DEig m h) *ᵥ Pi.single k (1 : ℝ) =
        dirichletLaplacian1DEig m h k • Pi.single k (1 : ℝ) := by
    ext i
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  rw [dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal_eig, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hQQ, hdiag, Matrix.mulVec_smul]

/-- Orthonormality of the 2D DST-I eigenbasis vectors `dstTwoMatrix m₁ m₂ *ᵥ Pi.single jk 1`. -/
theorem dotProduct_dstTwoMatrix_mulVec_single (m₁ m₂ : ℕ) (jk₁ jk₂ : Fin m₁ × Fin m₂) :
    dotProduct (dstTwoMatrix m₁ m₂ *ᵥ Pi.single jk₁ (1 : ℝ))
      (dstTwoMatrix m₁ m₂ *ᵥ Pi.single jk₂ (1 : ℝ)) = if jk₁ = jk₂ then 1 else 0 := by
  rw [dotProduct_symm_invol_mulVec _ (isSymm_dstTwoMatrix m₁ m₂).eq
    (dstTwoMatrix_mul_self m₁ m₂), dotProduct_single_one]

/-- Every 2D DST-I eigenbasis vector `dstTwoMatrix m₁ m₂ *ᵥ Pi.single jk 1` has unit Euclidean
norm (`v ⬝ᵥ v = 1`). -/
theorem dotProduct_dstTwoMatrix_mulVec_single_self (m₁ m₂ : ℕ) (jk : Fin m₁ × Fin m₂) :
    dotProduct (dstTwoMatrix m₁ m₂ *ᵥ Pi.single jk (1 : ℝ))
      (dstTwoMatrix m₁ m₂ *ᵥ Pi.single jk (1 : ℝ)) = 1 := by
  simpa using dotProduct_dstTwoMatrix_mulVec_single m₁ m₂ jk jk

/-- Every 2D DST-I column `(dstTwoMatrix m₁ m₂).col jk` has unit Euclidean norm. -/
@[simp]
theorem dotProduct_dstTwoMatrix_col_self (m₁ m₂ : ℕ) (jk : Fin m₁ × Fin m₂) :
    dotProduct ((dstTwoMatrix m₁ m₂).col jk) ((dstTwoMatrix m₁ m₂).col jk) = 1 := by
  simpa using dotProduct_dstTwoMatrix_mulVec_single_self m₁ m₂ jk

/-- Every 2D DST-I eigenbasis vector `dstTwoMatrix m₁ m₂ *ᵥ Pi.single jk 1` is nonzero. -/
theorem dstTwoMatrix_mulVec_single_ne_zero (m₁ m₂ : ℕ) (jk : Fin m₁ × Fin m₂) :
    dstTwoMatrix m₁ m₂ *ᵥ Pi.single jk (1 : ℝ) ≠ 0 := by
  intro h0
  have h1 := dotProduct_dstTwoMatrix_mulVec_single_self m₁ m₂ jk
  rw [h0, dotProduct_zero] at h1
  exact zero_ne_one h1

/-- Exact eigenpair action of `NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂` on the
2D DST-I unit eigenvector `dstTwoMatrix m₁ m₂ *ᵥ Pi.single jk 1`. -/
theorem mulVec_dirichletLaplacian2DMatrix_dstTwoMatrix_single
    (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) (jk : Fin m₁ × Fin m₂) :
    dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ (dstTwoMatrix m₁ m₂ *ᵥ Pi.single jk (1 : ℝ)) =
      dirichletLaplacian2DEig m₁ m₂ h₁ h₂ jk • (dstTwoMatrix m₁ m₂ *ᵥ Pi.single jk (1 : ℝ)) := by
  have hQQ : dstTwoMatrix m₁ m₂ *ᵥ (dstTwoMatrix m₁ m₂ *ᵥ Pi.single jk (1 : ℝ)) =
      Pi.single jk (1 : ℝ) := by
    rw [Matrix.mulVec_mulVec, dstTwoMatrix_mul_self, Matrix.one_mulVec]
  have hdiag :
      Matrix.diagonal (dirichletLaplacian2DEig m₁ m₂ h₁ h₂) *ᵥ Pi.single jk (1 : ℝ) =
        dirichletLaplacian2DEig m₁ m₂ h₁ h₂ jk • Pi.single jk (1 : ℝ) := by
    ext p
    by_cases hpk : p = jk
    · subst hpk; simp
    · simp [hpk]
  rw [dirichletLaplacian2DMatrix_eq_dstTwoMatrix_mul_diagonal, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hQQ, hdiag, Matrix.mulVec_smul]

/-- **Exact real spectrum of the 1D Dirichlet Laplacian**:
`spectrum ℝ (Matrix.dirichletLaplacian1D m h) = Set.range (dirichletLaplacian1DEig m h)`. -/
theorem spectrum_dirichletLaplacian1D (m : ℕ) (h : ℝ) :
    spectrum ℝ (Matrix.dirichletLaplacian1D m h) = Set.range (dirichletLaplacian1DEig m h) := by
  let u : (Matrix (Fin m) (Fin m) ℝ)ˣ :=
    ⟨Matrix.dstOneMatrix m, Matrix.dstOneMatrix m,
      Matrix.dstOneMatrix_mul_self m, Matrix.dstOneMatrix_mul_self m⟩
  have hconj : Matrix.dirichletLaplacian1D m h =
      (u : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal (dirichletLaplacian1DEig m h) *
        ((u⁻¹ : (Matrix (Fin m) (Fin m) ℝ)ˣ) : Matrix (Fin m) (Fin m) ℝ) :=
    dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal_eig m h
  rw [hconj, spectrum.units_conjugate, spectrum_diagonal]

/-- **Exact real spectrum of the 2D Dirichlet Laplacian**:
`spectrum ℝ (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂) =`
`Set.range (dirichletLaplacian2DEig m₁ m₂ h₁ h₂)`. -/
theorem spectrum_dirichletLaplacian2DMatrix (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) :
    spectrum ℝ (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂) =
      Set.range (dirichletLaplacian2DEig m₁ m₂ h₁ h₂) := by
  let u : (Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ)ˣ :=
    ⟨dstTwoMatrix m₁ m₂, dstTwoMatrix m₁ m₂,
      dstTwoMatrix_mul_self m₁ m₂, dstTwoMatrix_mul_self m₁ m₂⟩
  have hconj : dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ =
      (u : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ) *
        Matrix.diagonal (dirichletLaplacian2DEig m₁ m₂ h₁ h₂) *
        ((u⁻¹ : (Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ)ˣ) :
          Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ) :=
    dirichletLaplacian2DMatrix_eq_dstTwoMatrix_mul_diagonal m₁ m₂ h₁ h₂
  rw [hconj, spectrum.units_conjugate, spectrum_diagonal]

end DSTTwoSpectral

/-! ### 2. Strict Monotonicity, Condition Numbers, Normalized Spectrum, and Asymptotics -/

section MonotonicityConditioning

/-- The unscaled 1D Dirichlet Laplacian eigenvalues `Matrix.poissonTridiagEig m` are strictly
increasing on `Fin m`. -/
theorem strictMono_poissonTridiagEig (m : ℕ) : StrictMono (Matrix.poissonTridiagEig m) := by
  intro k l hkl
  let α : ℝ := ((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))
  let β : ℝ := ((l.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt_β : α < β := by
    dsimp [α, β]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    have hkl' : (k.val : ℝ) + 1 < (l.val : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hkl
    exact mul_lt_mul_of_pos_right hkl' Real.pi_pos
  have hβ_lt : β < Real.pi / 2 := by
    dsimp [β]
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hl : (l.val : ℝ) + 1 < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ l.isLt
    nlinarith [Real.pi_pos]
  have hsin_lt : Real.sin α < Real.sin β :=
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], (hα_lt_β.trans hβ_lt).le⟩
      ⟨by linarith [Real.pi_pos], hβ_lt.le⟩ hα_lt_β
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [hα_lt_β.trans hβ_lt, Real.pi_pos])
  rw [Matrix.poissonTridiagEig_def, Matrix.poissonTridiagEig_def]
  change 4 * Real.sin α ^ 2 < 4 * Real.sin β ^ 2
  nlinarith

/-- Whenever `h ≠ 0`, `dirichletLaplacian1DEig m h` is strictly increasing on `Fin m`. -/
theorem strictMono_dirichletLaplacian1DEig (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    StrictMono (dirichletLaplacian1DEig m h) := by
  intro k l hkl
  rw [dirichletLaplacian1DEig_def, dirichletLaplacian1DEig_def]
  exact mul_lt_mul_of_pos_left (strictMono_poissonTridiagEig m hkl) (by positivity)

/-- For every `h : ℝ` (including `h = 0`), `dirichletLaplacian1DEig m h` is monotone on `Fin m`. -/
theorem monotone_dirichletLaplacian1DEig (m : ℕ) (h : ℝ) :
    Monotone (dirichletLaplacian1DEig m h) := by
  intro k l hkl
  rw [dirichletLaplacian1DEig_def, dirichletLaplacian1DEig_def]
  exact mul_le_mul_of_nonneg_left ((strictMono_poissonTridiagEig m).monotone hkl) (by positivity)

/-- Every 1D eigenvalue is bounded below by the `0`-th mode whenever `1 ≤ m`. -/
theorem dirichletLaplacian1DEig_min_le (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (k : Fin m) :
    dirichletLaplacian1DEig m h ⟨0, hm⟩ ≤ dirichletLaplacian1DEig m h k :=
  monotone_dirichletLaplacian1DEig m h (Fin.mk_le_mk.mpr (Nat.zero_le k.val))

/-- Every 1D eigenvalue is bounded above by the `(m - 1)`-th mode whenever `1 ≤ m`. -/
theorem dirichletLaplacian1DEig_le_max (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (k : Fin m) :
    dirichletLaplacian1DEig m h k ≤ dirichletLaplacian1DEig m h ⟨m - 1, Nat.sub_lt hm one_pos⟩ :=
  monotone_dirichletLaplacian1DEig m h (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt k.isLt))

/-- Every 2D eigenvalue is bounded below by the `(0, 0)` mode whenever `1 ≤ m₁` and `1 ≤ m₂`. -/
theorem dirichletLaplacian2DEig_min_le (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h₁ h₂ : ℝ) (jk : Fin m₁ × Fin m₂) :
    dirichletLaplacian2DEig m₁ m₂ h₁ h₂ (⟨0, hm₁⟩, ⟨0, hm₂⟩) ≤
      dirichletLaplacian2DEig m₁ m₂ h₁ h₂ jk :=
  add_le_add (dirichletLaplacian1DEig_min_le m₁ hm₁ h₁ jk.1)
    (dirichletLaplacian1DEig_min_le m₂ hm₂ h₂ jk.2)

/-- Every 2D eigenvalue is bounded above by the `(m₁ - 1, m₂ - 1)` mode whenever `1 ≤ m₁` and
`1 ≤ m₂`. -/
theorem dirichletLaplacian2DEig_le_max (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h₁ h₂ : ℝ) (jk : Fin m₁ × Fin m₂) :
    dirichletLaplacian2DEig m₁ m₂ h₁ h₂ jk ≤
      dirichletLaplacian2DEig m₁ m₂ h₁ h₂
        (⟨m₁ - 1, Nat.sub_lt hm₁ one_pos⟩, ⟨m₂ - 1, Nat.sub_lt hm₂ one_pos⟩) :=
  add_le_add (dirichletLaplacian1DEig_le_max m₁ hm₁ h₁ jk.1)
    (dirichletLaplacian1DEig_le_max m₂ hm₂ h₂ jk.2)

private lemma quad_conj_symm_invol_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (hQsym : Qᵀ = Q) (hQsq : Q * Q = 1) (d : ι → ℝ) (x : ι → ℝ) :
    dotProduct x ((Q * Matrix.diagonal d * Q) *ᵥ x) = ∑ k : ι, d k * (Q *ᵥ x) k ^ 2 ∧
      dotProduct x x = ∑ k : ι, (Q *ᵥ x) k ^ 2 := by
  have hQx : x ᵥ* Q = Q *ᵥ x := by
    calc x ᵥ* Q = x ᵥ* Qᵀ := by rw [hQsym]
      _ = Q *ᵥ x := Matrix.vecMul_transpose Q x
  refine ⟨?_, ?_⟩
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hQx]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  · have hyy : dotProduct (Q *ᵥ x) (Q *ᵥ x) = dotProduct x x := by
      rw [dotProduct_symm_invol_mulVec Q hQsym hQsq x x]
    rw [← hyy]
    simp only [dotProduct, sq]

/-- Exact smallest eigenvalue of `Matrix.dirichletLaplacian1D m h` for `1 ≤ m`. -/
theorem minEigenvalue_dirichletLaplacian1D (m : ℕ) (hm : 1 ≤ m) (h : ℝ) :
    (Matrix.isSymm_dirichletLaplacian1D m h).minEigenvalue =
      dirichletLaplacian1DEig m h ⟨0, hm⟩ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine le_antisymm ?_
    ((Matrix.isSymm_dirichletLaplacian1D m h).le_minEigenvalue_of_forall_dotProduct_le fun x ↦ ?_)
  · exact ((Matrix.isSymm_dirichletLaplacian1D m h).eigenvalue_mem_Icc_of_mulVec_eq_smul
      (dstOneMatrix_mulVec_single_ne_zero m ⟨0, hm⟩)
      (mulVec_dirichletLaplacian1D_dstOneMatrix_single m h ⟨0, hm⟩)).1
  · obtain ⟨hq, hn⟩ := quad_conj_symm_invol_gen (Matrix.dstOneMatrix m)
      (Matrix.isSymm_dstOneMatrix m).eq (Matrix.dstOneMatrix_mul_self m)
      (dirichletLaplacian1DEig m h) x
    rw [dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal_eig, hq, hn, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (dirichletLaplacian1DEig_min_le m hm h k) (sq_nonneg _)

/-- Exact largest eigenvalue of `Matrix.dirichletLaplacian1D m h` for `1 ≤ m`. -/
theorem maxEigenvalue_dirichletLaplacian1D (m : ℕ) (hm : 1 ≤ m) (h : ℝ) :
    (Matrix.isSymm_dirichletLaplacian1D m h).maxEigenvalue =
      dirichletLaplacian1DEig m h ⟨m - 1, Nat.sub_lt hm one_pos⟩ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let km : Fin m := ⟨m - 1, Nat.sub_lt hm one_pos⟩
  refine le_antisymm
    ((Matrix.isSymm_dirichletLaplacian1D m h).maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ ?_)
    ?_
  · obtain ⟨hq, hn⟩ := quad_conj_symm_invol_gen (Matrix.dstOneMatrix m)
      (Matrix.isSymm_dstOneMatrix m).eq (Matrix.dstOneMatrix_mul_self m)
      (dirichletLaplacian1DEig m h) x
    rw [dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal_eig, hq, hn, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (dirichletLaplacian1DEig_le_max m hm h k) (sq_nonneg _)
  · exact ((Matrix.isSymm_dirichletLaplacian1D m h).eigenvalue_mem_Icc_of_mulVec_eq_smul
      (dstOneMatrix_mulVec_single_ne_zero m km)
      (mulVec_dirichletLaplacian1D_dstOneMatrix_single m h km)).2

/-- Exact smallest eigenvalue of `NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂` for
`1 ≤ m₁` and `1 ≤ m₂`. -/
theorem minEigenvalue_dirichletLaplacian2DMatrix (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h₁ h₂ : ℝ) :
    (isSymm_dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂).minEigenvalue =
      dirichletLaplacian2DEig m₁ m₂ h₁ h₂ (⟨0, hm₁⟩, ⟨0, hm₂⟩) := by
  have : Nonempty (Fin m₁ × Fin m₂) := ⟨(⟨0, hm₁⟩, ⟨0, hm₂⟩)⟩
  refine le_antisymm ?_
    ((isSymm_dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂).le_minEigenvalue_of_forall_dotProduct_le
      fun x ↦ ?_)
  · exact ((isSymm_dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂).eigenvalue_mem_Icc_of_mulVec_eq_smul
      (dstTwoMatrix_mulVec_single_ne_zero m₁ m₂ (⟨0, hm₁⟩, ⟨0, hm₂⟩))
      (mulVec_dirichletLaplacian2DMatrix_dstTwoMatrix_single m₁ m₂ h₁ h₂
        (⟨0, hm₁⟩, ⟨0, hm₂⟩))).1
  · obtain ⟨hq, hn⟩ := quad_conj_symm_invol_gen (dstTwoMatrix m₁ m₂)
      (isSymm_dstTwoMatrix m₁ m₂).eq (dstTwoMatrix_mul_self m₁ m₂)
      (dirichletLaplacian2DEig m₁ m₂ h₁ h₂) x
    rw [dirichletLaplacian2DMatrix_eq_dstTwoMatrix_mul_diagonal, hq, hn, Finset.mul_sum]
    exact Finset.sum_le_sum fun jk _ ↦
      mul_le_mul_of_nonneg_right (dirichletLaplacian2DEig_min_le m₁ m₂ hm₁ hm₂ h₁ h₂ jk)
        (sq_nonneg _)

/-- Exact largest eigenvalue of `NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂` for
`1 ≤ m₁` and `1 ≤ m₂`. -/
theorem maxEigenvalue_dirichletLaplacian2DMatrix (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h₁ h₂ : ℝ) :
    (isSymm_dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂).maxEigenvalue =
      dirichletLaplacian2DEig m₁ m₂ h₁ h₂
        (⟨m₁ - 1, Nat.sub_lt hm₁ one_pos⟩, ⟨m₂ - 1, Nat.sub_lt hm₂ one_pos⟩) := by
  have : Nonempty (Fin m₁ × Fin m₂) := ⟨(⟨0, hm₁⟩, ⟨0, hm₂⟩)⟩
  let km : Fin m₁ × Fin m₂ := (⟨m₁ - 1, Nat.sub_lt hm₁ one_pos⟩, ⟨m₂ - 1, Nat.sub_lt hm₂ one_pos⟩)
  refine le_antisymm
    ((isSymm_dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂).maxEigenvalue_le_of_forall_le_dotProduct
      fun x ↦ ?_) ?_
  · obtain ⟨hq, hn⟩ := quad_conj_symm_invol_gen (dstTwoMatrix m₁ m₂)
      (isSymm_dstTwoMatrix m₁ m₂).eq (dstTwoMatrix_mul_self m₁ m₂)
      (dirichletLaplacian2DEig m₁ m₂ h₁ h₂) x
    rw [dirichletLaplacian2DMatrix_eq_dstTwoMatrix_mul_diagonal, hq, hn, Finset.mul_sum]
    exact Finset.sum_le_sum fun jk _ ↦
      mul_le_mul_of_nonneg_right (dirichletLaplacian2DEig_le_max m₁ m₂ hm₁ hm₂ h₁ h₂ jk)
        (sq_nonneg _)
  · exact ((isSymm_dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂).eigenvalue_mem_Icc_of_mulVec_eq_smul
      (dstTwoMatrix_mulVec_single_ne_zero m₁ m₂ km)
      (mulVec_dirichletLaplacian2DMatrix_dstTwoMatrix_single m₁ m₂ h₁ h₂ km)).2

/-- Closed-form Euclidean spectral condition number of the 1D `N`-point Dirichlet Laplacian:
`κ_1D(N) = sin(N π / (2(N + 1))) ^ 2 / sin(π / (2(N + 1))) ^ 2`. -/
noncomputable def dirichletLaplacian1DCond (N : ℕ) : ℝ :=
  Real.sin ((N : ℝ) * Real.pi / (2 * ((N : ℝ) + 1))) ^ 2 /
    Real.sin (Real.pi / (2 * ((N : ℝ) + 1))) ^ 2

/-- Definitional unfolding of `NumericalAnalysis.dirichletLaplacian1DCond`. -/
theorem dirichletLaplacian1DCond_def (N : ℕ) :
    dirichletLaplacian1DCond N =
      Real.sin ((N : ℝ) * Real.pi / (2 * ((N : ℝ) + 1))) ^ 2 /
        Real.sin (Real.pi / (2 * ((N : ℝ) + 1))) ^ 2 :=
  rfl

private lemma sin_last_eq_cos_first (N : ℕ) :
    Real.sin ((N : ℝ) * Real.pi / (2 * ((N : ℝ) + 1))) =
      Real.cos (Real.pi / (2 * ((N : ℝ) + 1))) := by
  rw [← Real.sin_pi_div_two_sub]
  congr 1
  have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Cotangent-squared form of `NumericalAnalysis.dirichletLaplacian1DCond`. -/
theorem dirichletLaplacian1DCond_eq_cot_sq (N : ℕ) :
    dirichletLaplacian1DCond N =
      (Real.cos (Real.pi / (2 * ((N : ℝ) + 1))) /
        Real.sin (Real.pi / (2 * ((N : ℝ) + 1)))) ^ 2 := by
  rw [dirichletLaplacian1DCond_def, sin_last_eq_cos_first, div_pow]

/-- For `N ≥ 1` and `h ≠ 0`, the ratio `λ_max / λ_min` of 1D Dirichlet Laplacian eigenvalues equals
`NumericalAnalysis.dirichletLaplacian1DCond N` independently of `h`. -/
theorem dirichletLaplacian1DEig_max_div_min (N : ℕ) (hN : 1 ≤ N) {h : ℝ} (hh : h ≠ 0) :
    dirichletLaplacian1DEig N h ⟨N - 1, Nat.sub_lt hN one_pos⟩ /
      dirichletLaplacian1DEig N h ⟨0, hN⟩ = dirichletLaplacian1DCond N := by
  rw [dirichletLaplacian1DEig_eq, dirichletLaplacian1DEig_eq, dirichletLaplacian1DCond_def]
  have hnum : (((⟨N - 1, Nat.sub_lt hN one_pos⟩ : Fin N).val : ℝ) + 1) = (N : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hN
  have hden : (((⟨0, hN⟩ : Fin N).val : ℝ) + 1) = 1 := by simp
  rw [hnum, hden, one_mul, mul_div_mul_left _ _ (by positivity : 4 / h ^ 2 ≠ 0)]

/-- For every `N ≥ 1`, `1 ≤ dirichletLaplacian1DCond N`. -/
theorem one_le_dirichletLaplacian1DCond {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ dirichletLaplacian1DCond N := by
  rw [← dirichletLaplacian1DEig_max_div_min N hN one_ne_zero]
  exact (one_le_div (dirichletLaplacian1DEig_pos N one_ne_zero ⟨0, hN⟩)).mpr
    (dirichletLaplacian1DEig_min_le N hN 1 ⟨N - 1, Nat.sub_lt hN one_pos⟩)

/-- Exact identification of `(Matrix.posDef_dirichletLaplacian1D N hh).spectralCond` with
`NumericalAnalysis.dirichletLaplacian1DCond N` for `1 ≤ N` and `h ≠ 0`. -/
theorem spectralCond_dirichletLaplacian1D (N : ℕ) (hN : 1 ≤ N) {h : ℝ} (hh : h ≠ 0) :
    (Matrix.posDef_dirichletLaplacian1D N hh).spectralCond = dirichletLaplacian1DCond N := by
  rw [Matrix.PosDef.spectralCond_def]
  have hsym : (Matrix.posDef_dirichletLaplacian1D N hh).isHermitian.isSymm =
      Matrix.isSymm_dirichletLaplacian1D N h := rfl
  rw [hsym, minEigenvalue_dirichletLaplacian1D N hN h, maxEigenvalue_dirichletLaplacian1D N hN h,
    dirichletLaplacian1DEig_max_div_min N hN hh]

/-- Closed-form Euclidean spectral condition number of the 2D `N₁ × N₂` rectangular Dirichlet
Laplacian with grid spacings `h₁, h₂` (returning `0` if `N₁ = 0` or `N₂ = 0`):
`(λ_{N₁-1}^{(1)} + λ_{N₂-1}^{(2)}) / (λ_0^{(1)} + λ_0^{(2)})`. -/
noncomputable def dirichletLaplacian2DCond (N₁ N₂ : ℕ) (h₁ h₂ : ℝ) : ℝ :=
  if h : 1 ≤ N₁ ∧ 1 ≤ N₂ then
    (dirichletLaplacian1DEig N₁ h₁ ⟨N₁ - 1, Nat.sub_lt h.1 one_pos⟩ +
      dirichletLaplacian1DEig N₂ h₂ ⟨N₂ - 1, Nat.sub_lt h.2 one_pos⟩) /
    (dirichletLaplacian1DEig N₁ h₁ ⟨0, h.1⟩ + dirichletLaplacian1DEig N₂ h₂ ⟨0, h.2⟩)
  else 0

/-- Definitional unfolding of `NumericalAnalysis.dirichletLaplacian2DCond`. -/
theorem dirichletLaplacian2DCond_def (N₁ N₂ : ℕ) (h₁ h₂ : ℝ) :
    dirichletLaplacian2DCond N₁ N₂ h₁ h₂ =
      if h : 1 ≤ N₁ ∧ 1 ≤ N₂ then
        (dirichletLaplacian1DEig N₁ h₁ ⟨N₁ - 1, Nat.sub_lt h.1 one_pos⟩ +
          dirichletLaplacian1DEig N₂ h₂ ⟨N₂ - 1, Nat.sub_lt h.2 one_pos⟩) /
        (dirichletLaplacian1DEig N₁ h₁ ⟨0, h.1⟩ + dirichletLaplacian1DEig N₂ h₂ ⟨0, h.2⟩)
      else 0 :=
  rfl

/-- Ratio formula for `NumericalAnalysis.dirichletLaplacian2DCond` when `1 ≤ N₁` and `1 ≤ N₂`. -/
theorem dirichletLaplacian2DCond_of_le (N₁ N₂ : ℕ) (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (h₁ h₂ : ℝ) :
    dirichletLaplacian2DCond N₁ N₂ h₁ h₂ =
      (dirichletLaplacian1DEig N₁ h₁ ⟨N₁ - 1, Nat.sub_lt hN₁ one_pos⟩ +
        dirichletLaplacian1DEig N₂ h₂ ⟨N₂ - 1, Nat.sub_lt hN₂ one_pos⟩) /
      (dirichletLaplacian1DEig N₁ h₁ ⟨0, hN₁⟩ + dirichletLaplacian1DEig N₂ h₂ ⟨0, hN₂⟩) := by
  rw [dirichletLaplacian2DCond_def]
  split_ifs with h
  · rfl
  · exact (h ⟨hN₁, hN₂⟩).elim

/-- Ratio formula in terms of `NumericalAnalysis.dirichletLaplacian2DEig` when `1 ≤ N₁` and
`1 ≤ N₂`. -/
theorem dirichletLaplacian2DEig_max_div_min (N₁ N₂ : ℕ) (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    (h₁ h₂ : ℝ) :
    dirichletLaplacian2DEig N₁ N₂ h₁ h₂
        (⟨N₁ - 1, Nat.sub_lt hN₁ one_pos⟩, ⟨N₂ - 1, Nat.sub_lt hN₂ one_pos⟩) /
      dirichletLaplacian2DEig N₁ N₂ h₁ h₂ (⟨0, hN₁⟩, ⟨0, hN₂⟩) =
        dirichletLaplacian2DCond N₁ N₂ h₁ h₂ := by
  rw [dirichletLaplacian2DCond_of_le N₁ N₂ hN₁ hN₂ h₁ h₂,
    dirichletLaplacian2DEig_apply, dirichletLaplacian2DEig_apply]

/-- **Exact square-grid condition number identity**: for every `N₁ ≥ 1` and `h ≠ 0`,
`dirichletLaplacian2DCond N₁ N₁ h h = dirichletLaplacian1DCond N₁`. -/
theorem dirichletLaplacian2DCond_square (N₁ : ℕ) (hN : 1 ≤ N₁) {h : ℝ} (hh : h ≠ 0) :
    dirichletLaplacian2DCond N₁ N₁ h h = dirichletLaplacian1DCond N₁ := by
  rw [dirichletLaplacian2DCond_of_le N₁ N₁ hN hN h h, ← two_mul, ← two_mul,
    mul_div_mul_left _ _ two_ne_zero, dirichletLaplacian1DEig_max_div_min N₁ hN hh]

/-- **Exact square-grid extremal eigenvalue ratio identity**: for every `N₁ ≥ 1` and `h ≠ 0`,
`λ_max_2D / λ_min_2D = dirichletLaplacian1DCond N₁`. -/
theorem dirichletLaplacian2DEig_max_div_min_square (N₁ : ℕ) (hN : 1 ≤ N₁) {h : ℝ} (hh : h ≠ 0) :
    dirichletLaplacian2DEig N₁ N₁ h h
        (⟨N₁ - 1, Nat.sub_lt hN one_pos⟩, ⟨N₁ - 1, Nat.sub_lt hN one_pos⟩) /
      dirichletLaplacian2DEig N₁ N₁ h h (⟨0, hN⟩, ⟨0, hN⟩) =
        dirichletLaplacian1DCond N₁ := by
  rw [dirichletLaplacian2DEig_max_div_min, dirichletLaplacian2DCond_square N₁ hN hh]

/-- For `1 ≤ N₁`, `1 ≤ N₂`, and `h₁ ≠ 0 ∨ h₂ ≠ 0`, `1 ≤ dirichletLaplacian2DCond N₁ N₂ h₁ h₂`. -/
theorem one_le_dirichletLaplacian2DCond {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {h₁ h₂ : ℝ} (hne : h₁ ≠ 0 ∨ h₂ ≠ 0) :
    1 ≤ dirichletLaplacian2DCond N₁ N₂ h₁ h₂ := by
  rw [← dirichletLaplacian2DEig_max_div_min N₁ N₂ hN₁ hN₂ h₁ h₂]
  exact (one_le_div (dirichletLaplacian2DEig_pos N₁ N₂ hne (⟨0, hN₁⟩, ⟨0, hN₂⟩))).mpr
    (dirichletLaplacian2DEig_min_le N₁ N₂ hN₁ hN₂ h₁ h₂ _)

/-- Exact identification of `(posDef_dirichletLaplacian2DMatrix_of_ne_zero N₁ N₂ hne).spectralCond`
with `NumericalAnalysis.dirichletLaplacian2DCond N₁ N₂ h₁ h₂`. -/
theorem spectralCond_dirichletLaplacian2DMatrix (N₁ N₂ : ℕ) (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {h₁ h₂ : ℝ} (hne : h₁ ≠ 0 ∨ h₂ ≠ 0) :
    (posDef_dirichletLaplacian2DMatrix_of_ne_zero N₁ N₂ hne).spectralCond =
      dirichletLaplacian2DCond N₁ N₂ h₁ h₂ := by
  rw [Matrix.PosDef.spectralCond_def]
  have hsym : (posDef_dirichletLaplacian2DMatrix_of_ne_zero N₁ N₂ hne).isHermitian.isSymm =
      isSymm_dirichletLaplacian2DMatrix N₁ N₂ h₁ h₂ := rfl
  rw [hsym, minEigenvalue_dirichletLaplacian2DMatrix N₁ N₂ hN₁ hN₂ h₁ h₂,
    maxEigenvalue_dirichletLaplacian2DMatrix N₁ N₂ hN₁ hN₂ h₁ h₂,
    dirichletLaplacian2DEig_max_div_min]

/-- Positivity of every normalized 2D eigenvalue `λ_jk / λ_max` when `1 ≤ m₁`, `1 ≤ m₂`, and
`h₁ ≠ 0 ∨ h₂ ≠ 0`. -/
theorem dirichletLaplacian2DEig_div_max_pos (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {h₁ h₂ : ℝ} (hne : h₁ ≠ 0 ∨ h₂ ≠ 0) (jk : Fin m₁ × Fin m₂) :
    0 < dirichletLaplacian2DEig m₁ m₂ h₁ h₂ jk /
      dirichletLaplacian2DEig m₁ m₂ h₁ h₂
        (⟨m₁ - 1, Nat.sub_lt hm₁ one_pos⟩, ⟨m₂ - 1, Nat.sub_lt hm₂ one_pos⟩) :=
  div_pos (dirichletLaplacian2DEig_pos m₁ m₂ hne jk)
    (dirichletLaplacian2DEig_pos m₁ m₂ hne _)

/-- Upper bound `λ_jk / λ_max ≤ 1` for every normalized 2D eigenvalue when `1 ≤ m₁`, `1 ≤ m₂`,
and `h₁ ≠ 0 ∨ h₂ ≠ 0`. -/
theorem dirichletLaplacian2DEig_div_max_le_one (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {h₁ h₂ : ℝ} (hne : h₁ ≠ 0 ∨ h₂ ≠ 0) (jk : Fin m₁ × Fin m₂) :
    dirichletLaplacian2DEig m₁ m₂ h₁ h₂ jk /
      dirichletLaplacian2DEig m₁ m₂ h₁ h₂
        (⟨m₁ - 1, Nat.sub_lt hm₁ one_pos⟩, ⟨m₂ - 1, Nat.sub_lt hm₂ one_pos⟩) ≤ 1 :=
  (div_le_one (dirichletLaplacian2DEig_pos m₁ m₂ hne _)).mpr
    (dirichletLaplacian2DEig_le_max m₁ m₂ hm₁ hm₂ h₁ h₂ jk)

/-- Every normalized 2D eigenvalue `λ_jk / λ_max` lies in `(0, 1]` when `1 ≤ m₁`, `1 ≤ m₂`, and
`h₁ ≠ 0 ∨ h₂ ≠ 0`. -/
theorem dirichletLaplacian2DEig_div_max_mem_Ioc (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {h₁ h₂ : ℝ} (hne : h₁ ≠ 0 ∨ h₂ ≠ 0) (jk : Fin m₁ × Fin m₂) :
    dirichletLaplacian2DEig m₁ m₂ h₁ h₂ jk /
      dirichletLaplacian2DEig m₁ m₂ h₁ h₂
        (⟨m₁ - 1, Nat.sub_lt hm₁ one_pos⟩, ⟨m₂ - 1, Nat.sub_lt hm₂ one_pos⟩) ∈
      Set.Ioc 0 1 :=
  ⟨dirichletLaplacian2DEig_div_max_pos m₁ m₂ hm₁ hm₂ hne jk,
    dirichletLaplacian2DEig_div_max_le_one m₁ m₂ hm₁ hm₂ hne jk⟩

/-- Exact reciprocal condition number identity `λ_min / λ_max = 1 / κ` for the 2D Dirichlet
Laplacian whenever `1 ≤ m₁` and `1 ≤ m₂`. -/
theorem dirichletLaplacian2DEig_min_div_max_eq_inv_cond (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h₁ h₂ : ℝ) :
    dirichletLaplacian2DEig m₁ m₂ h₁ h₂ (⟨0, hm₁⟩, ⟨0, hm₂⟩) /
      dirichletLaplacian2DEig m₁ m₂ h₁ h₂
        (⟨m₁ - 1, Nat.sub_lt hm₁ one_pos⟩, ⟨m₂ - 1, Nat.sub_lt hm₂ one_pos⟩) =
      1 / dirichletLaplacian2DCond m₁ m₂ h₁ h₂ := by
  rw [← dirichletLaplacian2DEig_max_div_min m₁ m₂ hm₁ hm₂ h₁ h₂, one_div_div]

/-- **Asymptotic `O(N²)` conditioning scaling law**:
`dirichletLaplacian1DCond N / ((4 / π²) * (N + 1)²) → 1` as `N → ∞`. -/
theorem tendsto_dirichletLaplacian1DCond_div :
    Filter.Tendsto
      (fun N : ℕ ↦ dirichletLaplacian1DCond N / ((4 / Real.pi ^ 2) * ((N : ℝ) + 1) ^ 2))
      Filter.atTop (nhds 1) := by
  let x : ℕ → ℝ := fun N ↦ Real.pi / (2 * ((N : ℝ) + 1))
  have hx_pos : ∀ N : ℕ, 0 < x N := fun N ↦ by dsimp [x]; positivity
  have hx_lt_pi : ∀ N : ℕ, x N < Real.pi := fun N ↦ by
    dsimp [x]
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    nlinarith [Real.pi_pos]
  have hsin_ne : ∀ N : ℕ, Real.sin (x N) ≠ 0 := fun N ↦
    (Real.sin_pos_of_pos_of_lt_pi (hx_pos N) (hx_lt_pi N)).ne'
  have heq : ∀ N : ℕ,
      dirichletLaplacian1DCond N / ((4 / Real.pi ^ 2) * ((N : ℝ) + 1) ^ 2) =
        Real.cos (x N) ^ 2 / (Real.sin (x N) / x N) ^ 2 := fun N ↦ by
    rw [dirichletLaplacian1DCond_eq_cot_sq]
    change (Real.cos (x N) / Real.sin (x N)) ^ 2 / ((4 / Real.pi ^ 2) * ((N : ℝ) + 1) ^ 2) =
      Real.cos (x N) ^ 2 / (Real.sin (x N) / x N) ^ 2
    have hx_ne : x N ≠ 0 := (hx_pos N).ne'
    have hsin_sq_ne : Real.sin (x N) ^ 2 ≠ 0 := pow_ne_zero 2 (hsin_ne N)
    have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have h4x : (4 / Real.pi ^ 2) * ((N : ℝ) + 1) ^ 2 = (x N ^ 2)⁻¹ := by
      dsimp [x]
      field_simp
      norm_num
    rw [div_pow, div_pow, h4x, div_inv_eq_mul, div_div_eq_mul_div]
    ring
  simp_rw [heq]
  have hx_tendsto : Filter.Tendsto x Filter.atTop (nhds 0) := by
    have h_inv : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 1
        tendsto_natCast_atTop_atTop)
    have hmul : Filter.Tendsto (fun N : ℕ ↦ (Real.pi / 2) * ((N : ℝ) + 1)⁻¹)
        Filter.atTop (nhds ((Real.pi / 2) * 0)) :=
      tendsto_const_nhds.mul h_inv
    rw [mul_zero] at hmul
    refine hmul.congr fun N ↦ ?_
    dsimp [x]
    field_simp
  have hx_ne : Filter.Tendsto x Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x hx_tendsto
      (Filter.Eventually.of_forall fun N ↦ (hx_pos N).ne')
  have hsin_div : Filter.Tendsto (fun N : ℕ ↦ Real.sin (x N) / x N) Filter.atTop (nhds 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.comp hx_ne
  have hcos : Filter.Tendsto (fun N : ℕ ↦ Real.cos (x N)) Filter.atTop (nhds 1) := by
    have h := (Real.continuous_cos.tendsto 0).comp hx_tendsto
    rw [Real.cos_zero] at h
    exact h
  have hlim : Filter.Tendsto (fun N : ℕ ↦ Real.cos (x N) ^ 2 / (Real.sin (x N) / x N) ^ 2)
      Filter.atTop (nhds ((1 : ℝ) ^ 2 / 1 ^ 2)) :=
    (hcos.pow 2).div (hsin_div.pow 2) (by norm_num)
  simpa only [one_pow, div_one] using hlim

/-- **Asymptotic `O(N²)` conditioning scaling law for the square 2D Dirichlet Laplacian**:
for any `h ≠ 0`, `dirichletLaplacian2DCond N N h h / ((4 / π²) * (N + 1)²) → 1` as `N → ∞`. -/
theorem tendsto_dirichletLaplacian2DCond_square_div {h : ℝ} (hh : h ≠ 0) :
    Filter.Tendsto
      (fun N : ℕ ↦ dirichletLaplacian2DCond N N h h / ((4 / Real.pi ^ 2) * ((N : ℝ) + 1) ^ 2))
      Filter.atTop (nhds 1) := by
  refine tendsto_dirichletLaplacian1DCond_div.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [dirichletLaplacian2DCond_square N hN hh]

end MonotonicityConditioning

/-! ### 3. 2D Symmetry Degeneracy and Distinct Eigenvalue Count -/

section SymmetryDegeneracy

/-- Square-grid swap symmetry of 2D Dirichlet Laplacian eigenvalues:
`dirichletLaplacian2DEig m m h h (j, k) = dirichletLaplacian2DEig m m h h (k, j)`. -/
theorem dirichletLaplacian2DEig_swap (m : ℕ) (h : ℝ) (j k : Fin m) :
    dirichletLaplacian2DEig m m h h (j, k) = dirichletLaplacian2DEig m m h h (k, j) := by
  simp only [dirichletLaplacian2DEig_apply]
  exact add_comm _ _

private lemma card_upperTriangular_finProd (m : ℕ) :
    (Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1.val ≤ p.2.val)).card = m * (m + 1) / 2 := by
  let U : Finset (Fin m × Fin m) := Finset.univ.filter (fun p ↦ p.1.val ≤ p.2.val)
  let L : Finset (Fin m × Fin m) := Finset.univ.filter (fun p ↦ p.2.val ≤ p.1.val)
  have hL_eq : L = U.map ⟨Prod.swap, Prod.swap_injective⟩ := by
    ext ⟨a, b⟩
    simp only [L, U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · intro hba
      exact ⟨b, a, hba, rfl, rfl⟩
    · rintro ⟨x, y, hxy, rfl, rfl⟩
      exact hxy
  have hL_card : L.card = U.card := by
    rw [hL_eq, Finset.card_map]
  have hunion : U ∪ L = Finset.univ := by
    ext ⟨a, b⟩
    simp only [U, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_total a.val b.val
  have hinter : U ∩ L = Finset.univ.image (fun i : Fin m ↦ (i, i)) := by
    ext ⟨a, b⟩
    simp only [U, L, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, hba⟩
      have heq : a = b := Fin.ext (le_antisymm hab hba)
      exact ⟨a, rfl, heq⟩
    · rintro ⟨i, rfl, rfl⟩
      exact ⟨le_rfl, le_rfl⟩
  have hdiag_card : (U ∩ L).card = m := by
    rw [hinter, Finset.card_image_of_injective _ fun i j hij ↦ (Prod.mk.inj hij).1,
      Finset.card_univ, Fintype.card_fin]
  have hsum := Finset.card_union_add_card_inter U L
  rw [hL_card, hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag_card] at hsum
  change m * m + m = U.card + U.card at hsum
  change U.card = m * (m + 1) / 2
  have hmul : m * (m + 1) = m * m + m := by ring
  rw [hmul]
  omega

/-- **Square-grid distinct eigenvalue bound**: the number of distinct 2D Dirichlet Laplacian
eigenvalues on an `m × m` square grid is at most `m * (m + 1) / 2`. -/
theorem card_image_dirichletLaplacian2DEig_le (m : ℕ) (h : ℝ) :
    (Finset.univ.image (dirichletLaplacian2DEig m m h h)).card ≤ m * (m + 1) / 2 := by
  let U : Finset (Fin m × Fin m) := Finset.univ.filter (fun p ↦ p.1.val ≤ p.2.val)
  have himg : Finset.univ.image (dirichletLaplacian2DEig m m h h) ⊆
      U.image (dirichletLaplacian2DEig m m h h) := by
    intro y hy
    rw [Finset.mem_image] at hy ⊢
    rcases hy with ⟨⟨j, k⟩, _, rfl⟩
    by_cases hjk : j.val ≤ k.val
    · exact ⟨(j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩
    · have hkj : k.val ≤ j.val := Nat.le_of_not_ge hjk
      exact ⟨(k, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩,
        (dirichletLaplacian2DEig_swap m h j k).symm⟩
  calc (Finset.univ.image (dirichletLaplacian2DEig m m h h)).card
      ≤ (U.image (dirichletLaplacian2DEig m m h h)).card := Finset.card_le_card himg
    _ ≤ U.card := Finset.card_image_le
    _ = m * (m + 1) / 2 := card_upperTriangular_finProd m

/-- Explicit mode degeneracy for `m ≥ 2`: `(0, 1) ≠ (1, 0)` share the exact same square-grid
eigenvalue `dirichletLaplacian2DEig m m h h (0, 1) = dirichletLaplacian2DEig m m h h (1, 0)`. -/
theorem dirichletLaplacian2DEig_zero_one_eq_one_zero (m : ℕ) (hm : 2 ≤ m) (h : ℝ) :
    ((⟨0, by omega⟩, ⟨1, hm⟩) : Fin m × Fin m) ≠ (⟨1, hm⟩, ⟨0, by omega⟩) ∧
      dirichletLaplacian2DEig m m h h (⟨0, by omega⟩, ⟨1, hm⟩) =
        dirichletLaplacian2DEig m m h h (⟨1, hm⟩, ⟨0, by omega⟩) := by
  refine ⟨?_, dirichletLaplacian2DEig_swap m h ⟨0, by omega⟩ ⟨1, hm⟩⟩
  intro heq
  have h01 := congrArg (fun p : Fin m × Fin m ↦ p.1.val) heq
  simp at h01

/-- **Strict degeneracy on square grids (`m ≥ 2`)**: the number of distinct 2D Dirichlet
Laplacian eigenvalues is strictly less than the total number of modes `m * m`. -/
theorem card_image_dirichletLaplacian2DEig_lt_sq (m : ℕ) (hm : 2 ≤ m) (h : ℝ) :
    (Finset.univ.image (dirichletLaplacian2DEig m m h h)).card < m * m := by
  have hlt : m * (m + 1) < 2 * (m * m) := by nlinarith
  have hdiv : m * (m + 1) / 2 < m * m := by omega
  exact lt_of_le_of_lt (card_image_dirichletLaplacian2DEig_le m h) hdiv

/-- **Strict positive-definite multiplicity `≥ 2` witness on square grids (`m ≥ 2`, `h ≠ 0`)**:
the distinct orthonormal 2D DST-I modes `(0, 1)` and `(1, 0)` produce orthogonal unit eigenvectors
with the same strictly positive eigenvalue. -/
theorem exists_orthonormal_degenerate_eigenvectors_dirichletLaplacian2DMatrix
    (m : ℕ) (hm : 2 ≤ m) {h : ℝ} (hh : h ≠ 0) :
    let p₁ : Fin m × Fin m := (⟨0, by omega⟩, ⟨1, hm⟩)
    let p₂ : Fin m × Fin m := (⟨1, hm⟩, ⟨0, by omega⟩)
    let v₁ : Fin m × Fin m → ℝ := dstTwoMatrix m m *ᵥ Pi.single p₁ 1
    let v₂ : Fin m × Fin m → ℝ := dstTwoMatrix m m *ᵥ Pi.single p₂ 1
    let lam : ℝ := dirichletLaplacian2DEig m m h h p₁
    0 < lam ∧ v₁ ≠ v₂ ∧
      dotProduct v₁ v₁ = 1 ∧ dotProduct v₂ v₂ = 1 ∧ dotProduct v₁ v₂ = 0 ∧
      dirichletLaplacian2DMatrix m m h h *ᵥ v₁ = lam • v₁ ∧
      dirichletLaplacian2DMatrix m m h h *ᵥ v₂ = lam • v₂ := by
  intro p₁ p₂ v₁ v₂ lam
  have hne_idx : p₁ ≠ p₂ := (dirichletLaplacian2DEig_zero_one_eq_one_zero m hm h).1
  have heig_eq : lam = dirichletLaplacian2DEig m m h h p₂ :=
    (dirichletLaplacian2DEig_zero_one_eq_one_zero m hm h).2
  have hdot12 : dotProduct v₁ v₂ = 0 := by
    dsimp only [v₁, v₂]
    rw [dotProduct_dstTwoMatrix_mulVec_single, ite_eq_right_iff.mpr fun h ↦ (hne_idx h).elim]
  have hv11 : dotProduct v₁ v₁ = 1 := dotProduct_dstTwoMatrix_mulVec_single_self m m p₁
  have hv22 : dotProduct v₂ v₂ = 1 := dotProduct_dstTwoMatrix_mulVec_single_self m m p₂
  have hvne : v₁ ≠ v₂ := by
    intro hveq
    rw [hveq, hv22] at hdot12
    exact one_ne_zero hdot12
  refine ⟨dirichletLaplacian2DEig_pos m m (Or.inl hh) p₁, hvne, hv11, hv22, hdot12,
    mulVec_dirichletLaplacian2DMatrix_dstTwoMatrix_single m m h h p₁, ?_⟩
  rw [heig_eq]
  exact mulVec_dirichletLaplacian2DMatrix_dstTwoMatrix_single m m h h p₂

end SymmetryDegeneracy

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma dirichletLaplacian1DEig_one_zero (h : ℝ) :
    dirichletLaplacian1DEig 1 h 0 = 2 / h ^ 2 := by
  rw [dirichletLaplacian1DEig_eq]
  have harg : (((0 : Fin 1).val : ℝ) + 1) * Real.pi / (2 * (((1 : ℕ) : ℝ) + 1)) =
      Real.pi / 4 := by
    norm_num
  rw [harg, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  ring

private lemma dirichletLaplacian1DEig_two_zero (h : ℝ) :
    dirichletLaplacian1DEig 2 h 0 = 1 / h ^ 2 := by
  rw [dirichletLaplacian1DEig_eq]
  have harg : (((0 : Fin 2).val : ℝ) + 1) * Real.pi / (2 * (((2 : ℕ) : ℝ) + 1)) =
      Real.pi / 6 := by
    norm_num
  rw [harg, Real.sin_pi_div_six]
  ring

private lemma dirichletLaplacian1DEig_two_one (h : ℝ) :
    dirichletLaplacian1DEig 2 h 1 = 3 / h ^ 2 := by
  rw [dirichletLaplacian1DEig_eq]
  have harg : (((1 : Fin 2).val : ℝ) + 1) * Real.pi / (2 * (((2 : ℕ) : ℝ) + 1)) =
      Real.pi / 3 := by
    simp
    ring
  rw [harg, Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- `m = 1` witness: `dirichletLaplacian1DCond 1 = 1`. -/
theorem dirichletLaplacian1DCond_one : dirichletLaplacian1DCond 1 = 1 := by
  rw [dirichletLaplacian1DCond_def]
  have harg1 : ((1 : ℕ) : ℝ) * Real.pi / (2 * (((1 : ℕ) : ℝ) + 1)) = Real.pi / 4 := by
    norm_num
  have harg2 : Real.pi / (2 * (((1 : ℕ) : ℝ) + 1)) = Real.pi / 4 := by norm_num
  rw [harg1, harg2, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- `m = 1` square-grid witness: for any `h ≠ 0`, `dirichletLaplacian2DCond 1 1 h h = 1` and
the matrix spectral condition number equals `1`. -/
theorem dirichletLaplacian2DCond_one_one {h : ℝ} (hh : h ≠ 0) :
    dirichletLaplacian2DCond 1 1 h h = 1 ∧
      (posDef_dirichletLaplacian2DMatrix 1 1 hh hh).spectralCond = 1 := by
  have hc : dirichletLaplacian2DCond 1 1 h h = 1 := by
    rw [dirichletLaplacian2DCond_square 1 le_rfl hh, dirichletLaplacian1DCond_one]
  refine ⟨hc, ?_⟩
  simpa only [← hc] using
    spectralCond_dirichletLaplacian2DMatrix 1 1 le_rfl le_rfl (Or.inl hh)

/-- `m = 2` witness: `dirichletLaplacian1DCond 2 = 3`. -/
theorem dirichletLaplacian1DCond_two : dirichletLaplacian1DCond 2 = 3 := by
  rw [dirichletLaplacian1DCond_def]
  have harg1 : ((2 : ℕ) : ℝ) * Real.pi / (2 * (((2 : ℕ) : ℝ) + 1)) = Real.pi / 3 := by ring
  have harg2 : Real.pi / (2 * (((2 : ℕ) : ℝ) + 1)) = Real.pi / 6 := by ring
  rw [harg1, harg2, Real.sin_pi_div_three, Real.sin_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- `m = 2` square-grid witness: for any `h ≠ 0`, `dirichletLaplacian2DCond 2 2 h h = 3`, the
matrix spectral condition number equals `3`, and `(0, 1) ≠ (1, 0)` share the same eigenvalue. -/
theorem dirichletLaplacian2DCond_two_two {h : ℝ} (hh : h ≠ 0) :
    dirichletLaplacian2DCond 2 2 h h = 3 ∧
      (posDef_dirichletLaplacian2DMatrix 2 2 hh hh).spectralCond = 3 ∧
      dirichletLaplacian2DEig 2 2 h h (0, 1) = dirichletLaplacian2DEig 2 2 h h (1, 0) := by
  have hc : dirichletLaplacian2DCond 2 2 h h = 3 := by
    rw [dirichletLaplacian2DCond_square 2 (by omega) hh, dirichletLaplacian1DCond_two]
  refine ⟨hc, ?_, dirichletLaplacian2DEig_swap 2 h 0 1⟩
  simpa only [← hc] using
    spectralCond_dirichletLaplacian2DMatrix 2 2 (by omega) (by omega) (Or.inl hh)

/-- Explicit `m = 2, h = 1 / 3` eigenvalue spectrum witness matching
`DirichletLaplacian2D.dirichletLaplacian2DApply_two_const`: the four eigenvalues are
`(18, 36, 36, 54)` with `54 / 18 = 3`. -/
theorem dirichletLaplacian2DEig_two_third_spectrum :
    dirichletLaplacian2DEig 2 2 (1 / 3) (1 / 3) (0, 0) = 18 ∧
      dirichletLaplacian2DEig 2 2 (1 / 3) (1 / 3) (0, 1) = 36 ∧
      dirichletLaplacian2DEig 2 2 (1 / 3) (1 / 3) (1, 0) = 36 ∧
      dirichletLaplacian2DEig 2 2 (1 / 3) (1 / 3) (1, 1) = 54 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [dirichletLaplacian2DEig_apply, dirichletLaplacian1DEig_two_zero,
      dirichletLaplacian1DEig_two_one] <;> norm_num

/-- `m = 4` square-grid degeneracy witness: the `4 × 4` interior grid has `16` modes, yet at
most `4 * 5 / 2 = 10 < 16` distinct eigenvalues. -/
theorem card_image_dirichletLaplacian2DEig_four_witness (h : ℝ) :
    (Finset.univ : Finset (Fin 4 × Fin 4)).card = 16 ∧
      (Finset.univ.image (dirichletLaplacian2DEig 4 4 h h)).card ≤ 10 ∧
      (Finset.univ.image (dirichletLaplacian2DEig 4 4 h h)).card < 16 := by
  have hcard : (Finset.univ : Finset (Fin 4 × Fin 4)).card = 16 := by decide
  have hle : (Finset.univ.image (dirichletLaplacian2DEig 4 4 h h)).card ≤ 10 := by
    simpa using card_image_dirichletLaplacian2DEig_le 4 h
  exact ⟨hcard, hle, lt_of_le_of_lt hle (by omega)⟩

/-- Boundary-sharpness witness at `N = 0`: `dirichletLaplacian1DCond 0 = 0`, showing that
`1 ≤ N` is essential for `1 ≤ dirichletLaplacian1DCond N`. -/
theorem dirichletLaplacian1DCond_zero : dirichletLaplacian1DCond 0 = 0 := by
  simp [dirichletLaplacian1DCond_def]

/-- Sharpness witness for vanishing spacings `h₁ = h₂ = 0`: `dirichletLaplacian2DCond 2 2 0 0 = 0`.
-/
theorem dirichletLaplacian2DCond_zero_spacing : dirichletLaplacian2DCond 2 2 0 0 = 0 := by
  simp [dirichletLaplacian2DCond_def]

/-- Anisotropy-sharpness witness (`h₁ = 1 ≠ 2 = h₂` on `2 × 2`): breaking square-grid isotropy
splits the `(0, 1)` and `(1, 0)` eigenvalues (`7 / 4 ≠ 13 / 4`). -/
theorem dirichletLaplacian2DEig_anisotropic_two_ne :
    dirichletLaplacian2DEig 2 2 1 2 (0, 1) = 7 / 4 ∧
      dirichletLaplacian2DEig 2 2 1 2 (1, 0) = 13 / 4 ∧
      dirichletLaplacian2DEig 2 2 1 2 (0, 1) ≠ dirichletLaplacian2DEig 2 2 1 2 (1, 0) := by
  have hv1 : dirichletLaplacian2DEig 2 2 1 2 (0, 1) = 7 / 4 := by
    simp only [dirichletLaplacian2DEig_apply, dirichletLaplacian1DEig_two_zero,
      dirichletLaplacian1DEig_two_one]
    norm_num
  have hv2 : dirichletLaplacian2DEig 2 2 1 2 (1, 0) = 13 / 4 := by
    simp only [dirichletLaplacian2DEig_apply, dirichletLaplacian1DEig_two_zero,
      dirichletLaplacian1DEig_two_one]
    norm_num
  exact ⟨hv1, hv2, by rw [hv1, hv2]; norm_num⟩

/-- Rectangular-aspect sharpness witness (`N₁ = 1 ≠ 2 = N₂` with `h₁ = h₂ = 1`):
`dirichletLaplacian2DCond 1 2 1 1 = 5 / 3`, distinct from both `dirichletLaplacian1DCond 1 = 1`
and `dirichletLaplacian1DCond 2 = 3`. -/
theorem dirichletLaplacian2DCond_rect_one_two :
    dirichletLaplacian2DCond 1 2 1 1 = 5 / 3 := by
  rw [dirichletLaplacian2DCond_of_le 1 2 le_rfl (by omega) 1 1]
  change (dirichletLaplacian1DEig 1 1 0 + dirichletLaplacian1DEig 2 1 1) /
    (dirichletLaplacian1DEig 1 1 0 + dirichletLaplacian1DEig 2 1 0) = 5 / 3
  rw [dirichletLaplacian1DEig_one_zero, dirichletLaplacian1DEig_two_zero,
    dirichletLaplacian1DEig_two_one]
  norm_num

end Witnesses

end NumericalAnalysis
