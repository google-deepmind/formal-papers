module

public import PaperLib.Analysis.Matrix.BlockSVD

/-!
# Symmetric Linear Matrix Equations via Block SVD

Establishes Hua's solvability, complete parametrization, and full-column-rank uniqueness criteria
for symmetric solutions `X = Xᵀ` to the real linear matrix equation `A * X = C` built on
`Matrix.IsBlockSVD` (`PaperLib.Analysis.Matrix.BlockSVD`).

## Main declarations

* `Matrix.symmSolParam`, `Matrix.symmSolParam_def`: Hua's parametric family
  `V₁ * diagonal d⁻¹ * U₁ᵀ * C + V₂ * V₂ᵀ * Cᵀ * U₁ * diagonal d⁻¹ * V₁ᵀ + V₂ * G * V₂ᵀ`
  of symmetric solutions relative to `Matrix.IsBlockSVD`.
* `Matrix.IsBlockSVD.isSymm_mul_eq_iff_exists_symmSolParam`,
  `Matrix.IsBlockSVD.exists_isSymm_mul_eq_iff`: Hua's complete parametrization and existence
  criterion `(∃ X, X.IsSymm ∧ A * X = C) ↔ A * Cᵀ = C * Aᵀ ∧ (colBlockRight eRow U)ᵀ * C = 0`.
* `Matrix.IsBlockSVD.eq_of_isSymm_mul_eq_of_isEmpty`,
  `Matrix.IsBlockSVD.existsUnique_isSymm_mul_eq_of_isEmpty`,
  `Matrix.exists_isSymm_mul_eq_iff_of_rank_eq`,
  `Matrix.existsUnique_isSymm_mul_eq_of_rank_eq`: Full-column-rank uniqueness theorem showing
  that when `A` has full column rank (`IsEmpty n₂`, in particular `A.rank = n`), `A * X = C` has
  a symmetric solution iff `A * Cᵀ = C * Aᵀ`, and the unique symmetric solution is
  `V₁ * diagonal d⁻¹ * U₁ᵀ * C`.
* `Matrix.existsUnique_isSymm_mul_eq_witness_fin_three_fin_two`,
  `Matrix.not_exists_isSymm_mul_eq_of_not_symm_compat_witness`,
  `Matrix.not_exists_isSymm_mul_eq_of_not_cokernel_orthog_witness`,
  `Matrix.not_exists_isSymm_mul_eq_of_not_symm_compat_fin_two_witness`: Non-vacuity and
  hypothesis-sharpness witnesses.

## References

* Matteo Nerini, Bruno Clerckx, *MIMO Systems Aided by Microwave Linear Analog Computers:
  Capacity-Achieving Architectures with Reduced Circuit Complexity*, arXiv:2506.15052 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### 1. Block-SVD Column Projections and Identities -/

section BlockSVDBlocks

private lemma colBlockLeft_transpose_mul_self_of_orthogonal
    {a b c : Type*} [Fintype a] [DecidableEq a] [DecidableEq b] (e : b ⊕ c ≃ a)
    {Q : Matrix a a ℝ} (hQ : Qᵀ * Q = 1) :
    (colBlockLeft e Q)ᵀ * colBlockLeft e Q = 1 := by
  ext i j
  have hij := congrArg (fun M : Matrix a a ℝ ↦ M (e (Sum.inl i)) (e (Sum.inl j))) hQ
  simpa [colBlockLeft_apply, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using hij

private lemma colBlockRight_transpose_mul_self_of_orthogonal
    {a b c : Type*} [Fintype a] [DecidableEq a] [DecidableEq c] (e : b ⊕ c ≃ a)
    {Q : Matrix a a ℝ} (hQ : Qᵀ * Q = 1) :
    (colBlockRight e Q)ᵀ * colBlockRight e Q = 1 := by
  ext i j
  have hij := congrArg (fun M : Matrix a a ℝ ↦ M (e (Sum.inr i)) (e (Sum.inr j))) hQ
  simpa [colBlockRight_apply, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using hij

private lemma colBlockRight_transpose_mul_colBlockLeft_of_orthogonal
    {a b c : Type*} [Fintype a] [DecidableEq a] (e : b ⊕ c ≃ a)
    {Q : Matrix a a ℝ} (hQ : Qᵀ * Q = 1) :
    (colBlockRight e Q)ᵀ * colBlockLeft e Q = 0 := by
  ext i j
  have hij := congrArg (fun M : Matrix a a ℝ ↦ M (e (Sum.inr i)) (e (Sum.inl j))) hQ
  simpa [colBlockLeft_apply, colBlockRight_apply, Matrix.mul_apply, Matrix.one_apply] using hij

private lemma colBlockLeft_mul_transpose_add_colBlockRight_of_orthogonal
    {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [Fintype c] (e : b ⊕ c ≃ a)
    {Q : Matrix a a ℝ} (hQ : Q * Qᵀ = 1) :
    colBlockLeft e Q * (colBlockLeft e Q)ᵀ + colBlockRight e Q * (colBlockRight e Q)ᵀ = 1 := by
  ext i j
  have hij := congrArg (fun M : Matrix a a ℝ ↦ M i j) hQ
  simp only [Matrix.add_apply, Matrix.mul_apply, colBlockLeft_apply, colBlockRight_apply,
    Matrix.transpose_apply] at hij ⊢
  rw [← e.sum_comp, Fintype.sum_sum_type] at hij
  exact hij

variable {m n r m₂ n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [DecidableEq r]
  {eRow : r ⊕ m₂ ≃ m} {eCol : r ⊕ n₂ ≃ n}
  {A : Matrix m n ℝ} {U : Matrix m m ℝ} {d : r → ℝ} {V : Matrix n n ℝ}

/-- Left column block `U₁ = colBlockLeft eRow U` has orthonormal columns. -/
theorem IsBlockSVD.colBlockLeft_transpose_mul_self_left (h : IsBlockSVD eRow eCol A U d V) :
    (colBlockLeft eRow U)ᵀ * colBlockLeft eRow U = 1 :=
  colBlockLeft_transpose_mul_self_of_orthogonal eRow h.transpose_mul_left

/-- Right column block `U₂ = colBlockRight eRow U` has orthonormal columns. -/
theorem IsBlockSVD.colBlockRight_transpose_mul_self_left [DecidableEq m₂]
    (h : IsBlockSVD eRow eCol A U d V) :
    (colBlockRight eRow U)ᵀ * colBlockRight eRow U = 1 :=
  colBlockRight_transpose_mul_self_of_orthogonal eRow h.transpose_mul_left

/-- Columns of `U₂` are orthogonal to columns of `U₁`. -/
theorem IsBlockSVD.colBlockRight_transpose_mul_colBlockLeft_left
    (h : IsBlockSVD eRow eCol A U d V) :
    (colBlockRight eRow U)ᵀ * colBlockLeft eRow U = 0 :=
  colBlockRight_transpose_mul_colBlockLeft_of_orthogonal eRow h.transpose_mul_left

/-- Orthogonal projector completeness `U₁ * U₁ᵀ + U₂ * U₂ᵀ = 1`. -/
theorem IsBlockSVD.colBlockLeft_mul_transpose_add_colBlockRight_left [Fintype r] [Fintype m₂]
    (h : IsBlockSVD eRow eCol A U d V) :
    colBlockLeft eRow U * (colBlockLeft eRow U)ᵀ +
      colBlockRight eRow U * (colBlockRight eRow U)ᵀ = 1 :=
  colBlockLeft_mul_transpose_add_colBlockRight_of_orthogonal eRow h.mul_transpose_left

/-- Right singular block `V₁ = colBlockLeft eCol V` has orthonormal columns. -/
theorem IsBlockSVD.colBlockLeft_transpose_mul_self_right (h : IsBlockSVD eRow eCol A U d V) :
    (colBlockLeft eCol V)ᵀ * colBlockLeft eCol V = 1 :=
  colBlockLeft_transpose_mul_self_of_orthogonal eCol h.transpose_mul_right

/-- Right kernel block `V₂ = colBlockRight eCol V` has orthonormal columns. -/
theorem IsBlockSVD.colBlockRight_transpose_mul_self_right [DecidableEq n₂]
    (h : IsBlockSVD eRow eCol A U d V) :
    (colBlockRight eCol V)ᵀ * colBlockRight eCol V = 1 :=
  colBlockRight_transpose_mul_self_of_orthogonal eCol h.transpose_mul_right

/-- Columns of `V₂` are orthogonal to columns of `V₁`. -/
theorem IsBlockSVD.colBlockRight_transpose_mul_colBlockLeft_right
    (h : IsBlockSVD eRow eCol A U d V) :
    (colBlockRight eCol V)ᵀ * colBlockLeft eCol V = 0 :=
  colBlockRight_transpose_mul_colBlockLeft_of_orthogonal eCol h.transpose_mul_right

/-- Columns of `V₁` are orthogonal to columns of `V₂`. -/
theorem IsBlockSVD.colBlockLeft_transpose_mul_colBlockRight_right
    (h : IsBlockSVD eRow eCol A U d V) :
    (colBlockLeft eCol V)ᵀ * colBlockRight eCol V = 0 := by
  have ht := congrArg (·ᵀ) h.colBlockRight_transpose_mul_colBlockLeft_right
  simpa only [transpose_mul, transpose_transpose, transpose_zero] using ht

/-- Orthogonal projector completeness `V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1`. -/
theorem IsBlockSVD.colBlockLeft_mul_transpose_add_colBlockRight_right [Fintype r] [Fintype n₂]
    (h : IsBlockSVD eRow eCol A U d V) :
    colBlockLeft eCol V * (colBlockLeft eCol V)ᵀ +
      colBlockRight eCol V * (colBlockRight eCol V)ᵀ = 1 :=
  colBlockLeft_mul_transpose_add_colBlockRight_of_orthogonal eCol h.mul_transpose_right

/-- Compact rank-`r` outer-product form `A = U₁ * diagonal d * V₁ᵀ`. -/
theorem IsBlockSVD.eq_colBlockLeft_mul_diagonal_mul_transpose [Fintype r]
    (h : IsBlockSVD eRow eCol A U d V) :
    A = colBlockLeft eRow U * diagonal d * (colBlockLeft eCol V)ᵀ := by
  let _ : Fintype m₂ := Fintype.ofInjective (eRow ∘ Sum.inr) (eRow.injective.comp Sum.inr_injective)
  let _ : Fintype n₂ := Fintype.ofInjective (eCol ∘ Sum.inr) (eCol.injective.comp Sum.inr_injective)
  have hsum := blockReconstruct_eq_sum eCol eRow V U (diagonal d)
    (0 : Matrix r n₂ ℝ) (0 : Matrix m₂ r ℝ) (0 : Matrix m₂ n₂ ℝ)
  rw [blockReconstruct_def] at hsum
  rw [h.eq_mul, hsum]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-- Right action on `V₁`: `A * V₁ = U₁ * diagonal d`. -/
theorem IsBlockSVD.mul_colBlockLeft_eq [Fintype r] (h : IsBlockSVD eRow eCol A U d V) :
    A * colBlockLeft eCol V = colBlockLeft eRow U * diagonal d := by
  calc A * colBlockLeft eCol V
      = colBlockLeft eRow U * diagonal d *
          ((colBlockLeft eCol V)ᵀ * colBlockLeft eCol V) := by
          rw [h.eq_colBlockLeft_mul_diagonal_mul_transpose]
          simp only [Matrix.mul_assoc]
    _ = colBlockLeft eRow U * diagonal d := by
          rw [h.colBlockLeft_transpose_mul_self_right, Matrix.mul_one]

/-- Right action on `V₂`: `A * V₂ = 0`. -/
theorem IsBlockSVD.mul_colBlockRight_eq_zero (h : IsBlockSVD eRow eCol A U d V) :
    A * colBlockRight eCol V = 0 := by
  let _ : Fintype r := Fintype.ofInjective (eRow ∘ Sum.inl) (eRow.injective.comp Sum.inl_injective)
  calc A * colBlockRight eCol V
      = colBlockLeft eRow U * diagonal d *
          ((colBlockLeft eCol V)ᵀ * colBlockRight eCol V) := by
          rw [h.eq_colBlockLeft_mul_diagonal_mul_transpose]
          simp only [Matrix.mul_assoc]
    _ = 0 := by
          rw [h.colBlockLeft_transpose_mul_colBlockRight_right, Matrix.mul_zero]

/-- Left action of `U₁ᵀ`: `U₁ᵀ * A = diagonal d * V₁ᵀ`. -/
theorem IsBlockSVD.colBlockLeft_transpose_mul_eq [Fintype r] (h : IsBlockSVD eRow eCol A U d V) :
    (colBlockLeft eRow U)ᵀ * A = diagonal d * (colBlockLeft eCol V)ᵀ := by
  calc (colBlockLeft eRow U)ᵀ * A
      = ((colBlockLeft eRow U)ᵀ * colBlockLeft eRow U) * diagonal d * (colBlockLeft eCol V)ᵀ := by
          rw [h.eq_colBlockLeft_mul_diagonal_mul_transpose]
          simp only [Matrix.mul_assoc]
    _ = diagonal d * (colBlockLeft eCol V)ᵀ := by
          rw [h.colBlockLeft_transpose_mul_self_left, Matrix.one_mul]

/-- Left action of `U₂ᵀ`: `U₂ᵀ * A = 0`. -/
theorem IsBlockSVD.colBlockRight_transpose_mul_eq_zero (h : IsBlockSVD eRow eCol A U d V) :
    (colBlockRight eRow U)ᵀ * A = 0 := by
  let _ : Fintype r := Fintype.ofInjective (eRow ∘ Sum.inl) (eRow.injective.comp Sum.inl_injective)
  calc (colBlockRight eRow U)ᵀ * A
      = ((colBlockRight eRow U)ᵀ * colBlockLeft eRow U) * diagonal d * (colBlockLeft eCol V)ᵀ := by
          rw [h.eq_colBlockLeft_mul_diagonal_mul_transpose]
          simp only [Matrix.mul_assoc]
    _ = 0 := by
          rw [h.colBlockRight_transpose_mul_colBlockLeft_left, Matrix.zero_mul, Matrix.zero_mul]

/-- Transpose action on `U₁`: `Aᵀ * U₁ = V₁ * diagonal d`. -/
theorem IsBlockSVD.transpose_mul_colBlockLeft_eq [Fintype r] (h : IsBlockSVD eRow eCol A U d V) :
    Aᵀ * colBlockLeft eRow U = colBlockLeft eCol V * diagonal d := by
  have ht := congrArg (·ᵀ) h.colBlockLeft_transpose_mul_eq
  simpa only [transpose_mul, transpose_transpose, diagonal_transpose] using ht

private lemma IsBlockSVD.diagonal_mul_inv [Fintype r] (h : IsBlockSVD eRow eCol A U d V) :
    diagonal d * diagonal d⁻¹ = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  exact mul_inv_cancel₀ (h.pos i).ne'

private lemma IsBlockSVD.diagonal_inv_mul [Fintype r] (h : IsBlockSVD eRow eCol A U d V) :
    diagonal d⁻¹ * diagonal d = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  exact inv_mul_cancel₀ (h.pos i).ne'

end BlockSVDBlocks

/-! ### 2. Hua's Symmetric Linear Matrix Equation `A * X = C` -/

section SymmetricEquationDefs

variable {m n r m₂ n₂ : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq r] [Fintype n₂]

/-- Hua's parametric family of symmetric solutions to `A * X = C` relative to block-SVD factors
`(eRow, eCol, U, d, V)`, indexed by `G : Matrix n₂ n₂ ℝ`. -/
noncomputable def symmSolParam
    (eRow : r ⊕ m₂ ≃ m) (eCol : r ⊕ n₂ ≃ n)
    (U : Matrix m m ℝ) (d : r → ℝ) (V : Matrix n n ℝ)
    (C : Matrix m n ℝ) (G : Matrix n₂ n₂ ℝ) : Matrix n n ℝ :=
  colBlockLeft eCol V * diagonal d⁻¹ * (colBlockLeft eRow U)ᵀ * C +
    colBlockRight eCol V * (colBlockRight eCol V)ᵀ * Cᵀ * colBlockLeft eRow U *
      diagonal d⁻¹ * (colBlockLeft eCol V)ᵀ +
    colBlockRight eCol V * G * (colBlockRight eCol V)ᵀ

/-- Definitional unfolding of `Matrix.symmSolParam`. -/
theorem symmSolParam_def
    (eRow : r ⊕ m₂ ≃ m) (eCol : r ⊕ n₂ ≃ n)
    (U : Matrix m m ℝ) (d : r → ℝ) (V : Matrix n n ℝ)
    (C : Matrix m n ℝ) (G : Matrix n₂ n₂ ℝ) :
    symmSolParam eRow eCol U d V C G =
      colBlockLeft eCol V * diagonal d⁻¹ * (colBlockLeft eRow U)ᵀ * C +
        colBlockRight eCol V * (colBlockRight eCol V)ᵀ * Cᵀ * colBlockLeft eRow U *
          diagonal d⁻¹ * (colBlockLeft eCol V)ᵀ +
        colBlockRight eCol V * G * (colBlockRight eCol V)ᵀ :=
  rfl

end SymmetricEquationDefs

section SymmetricEquationParam

variable {m n r m₂ n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype r] [DecidableEq r]
  {eRow : r ⊕ m₂ ≃ m} {eCol : r ⊕ n₂ ≃ n}
  {A : Matrix m n ℝ} {U : Matrix m m ℝ} {d : r → ℝ} {V : Matrix n n ℝ}

private lemma IsBlockSVD.inv_sigma_U₁_transpose_mul_C_mul_V₁
    (h : IsBlockSVD eRow eCol A U d V) {C : Matrix m n ℝ} (hAC : A * Cᵀ = C * Aᵀ) :
    diagonal d⁻¹ * (colBlockLeft eRow U)ᵀ * C * colBlockLeft eCol V =
      (colBlockLeft eCol V)ᵀ * Cᵀ * colBlockLeft eRow U * diagonal d⁻¹ := by
  have hc := congrArg (fun M : Matrix m m ℝ ↦
    diagonal d⁻¹ * (colBlockLeft eRow U)ᵀ * M * colBlockLeft eRow U * diagonal d⁻¹) hAC
  have hL : diagonal d⁻¹ * (colBlockLeft eRow U)ᵀ * (A * Cᵀ) *
      colBlockLeft eRow U * diagonal d⁻¹ =
      (colBlockLeft eCol V)ᵀ * Cᵀ * colBlockLeft eRow U * diagonal d⁻¹ := by
    calc diagonal d⁻¹ * (colBlockLeft eRow U)ᵀ * (A * Cᵀ) *
          colBlockLeft eRow U * diagonal d⁻¹
        = (diagonal d⁻¹ * ((colBlockLeft eRow U)ᵀ * A)) * Cᵀ *
            colBlockLeft eRow U * diagonal d⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (diagonal d⁻¹ * diagonal d) * (colBlockLeft eCol V)ᵀ * Cᵀ *
            colBlockLeft eRow U * diagonal d⁻¹ := by
            rw [h.colBlockLeft_transpose_mul_eq]
            simp only [Matrix.mul_assoc]
      _ = (colBlockLeft eCol V)ᵀ * Cᵀ * colBlockLeft eRow U * diagonal d⁻¹ := by
            rw [h.diagonal_inv_mul, Matrix.one_mul]
  have hR : diagonal d⁻¹ * (colBlockLeft eRow U)ᵀ * (C * Aᵀ) *
      colBlockLeft eRow U * diagonal d⁻¹ =
      diagonal d⁻¹ * (colBlockLeft eRow U)ᵀ * C * colBlockLeft eCol V := by
    calc diagonal d⁻¹ * (colBlockLeft eRow U)ᵀ * (C * Aᵀ) *
          colBlockLeft eRow U * diagonal d⁻¹
        = diagonal d⁻¹ * (colBlockLeft eRow U)ᵀ * C *
            ((Aᵀ * colBlockLeft eRow U) * diagonal d⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = diagonal d⁻¹ * (colBlockLeft eRow U)ᵀ * C * colBlockLeft eCol V *
            (diagonal d * diagonal d⁻¹) := by
            rw [h.transpose_mul_colBlockLeft_eq]
            simp only [Matrix.mul_assoc]
      _ = diagonal d⁻¹ * (colBlockLeft eRow U)ᵀ * C * colBlockLeft eCol V := by
            rw [h.diagonal_mul_inv, Matrix.mul_one]
  rw [hL, hR] at hc
  exact hc.symm

variable [Fintype n₂]

/-- Multiplying `A` on the left of `symmSolParam` projects `C` onto the column space of `A`:
`A * symmSolParam eRow eCol U d V C G = U₁ * U₁ᵀ * C`. -/
theorem IsBlockSVD.mul_symmSolParam_eq (h : IsBlockSVD eRow eCol A U d V)
    (C : Matrix m n ℝ) (G : Matrix n₂ n₂ ℝ) :
    A * symmSolParam eRow eCol U d V C G =
      colBlockLeft eRow U * (colBlockLeft eRow U)ᵀ * C := by
  rw [symmSolParam_def, Matrix.mul_add, Matrix.mul_add]
  have h1 : A * (colBlockLeft eCol V * diagonal d⁻¹ * (colBlockLeft eRow U)ᵀ * C) =
      colBlockLeft eRow U * (colBlockLeft eRow U)ᵀ * C := by
    calc A * (colBlockLeft eCol V * diagonal d⁻¹ * (colBlockLeft eRow U)ᵀ * C)
        = (A * colBlockLeft eCol V) * diagonal d⁻¹ * (colBlockLeft eRow U)ᵀ * C := by
            simp only [Matrix.mul_assoc]
      _ = colBlockLeft eRow U * (diagonal d * diagonal d⁻¹) * (colBlockLeft eRow U)ᵀ * C := by
            rw [h.mul_colBlockLeft_eq]
            simp only [Matrix.mul_assoc]
      _ = colBlockLeft eRow U * (colBlockLeft eRow U)ᵀ * C := by
            rw [h.diagonal_mul_inv, Matrix.mul_one]
  have h2 : A * (colBlockRight eCol V * (colBlockRight eCol V)ᵀ * Cᵀ * colBlockLeft eRow U *
      diagonal d⁻¹ * (colBlockLeft eCol V)ᵀ) = 0 := by
    calc A * (colBlockRight eCol V * (colBlockRight eCol V)ᵀ * Cᵀ * colBlockLeft eRow U *
          diagonal d⁻¹ * (colBlockLeft eCol V)ᵀ)
        = (A * colBlockRight eCol V) * ((colBlockRight eCol V)ᵀ * Cᵀ * colBlockLeft eRow U *
            diagonal d⁻¹ * (colBlockLeft eCol V)ᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h.mul_colBlockRight_eq_zero, Matrix.zero_mul]
  have h3 : A * (colBlockRight eCol V * G * (colBlockRight eCol V)ᵀ) = 0 := by
    calc A * (colBlockRight eCol V * G * (colBlockRight eCol V)ᵀ)
        = (A * colBlockRight eCol V) * (G * (colBlockRight eCol V)ᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h.mul_colBlockRight_eq_zero, Matrix.zero_mul]
  rw [h1, h2, h3, add_zero, add_zero]

/-- Whenever `U₂ᵀ * C = 0`, `A * symmSolParam eRow eCol U d V C G = C` for every `G`. -/
theorem IsBlockSVD.mul_symmSolParam (h : IsBlockSVD eRow eCol A U d V)
    {C : Matrix m n ℝ} (hU₂ : (colBlockRight eRow U)ᵀ * C = 0) (G : Matrix n₂ n₂ ℝ) :
    A * symmSolParam eRow eCol U d V C G = C := by
  let _ : Fintype m₂ := Fintype.ofInjective (eRow ∘ Sum.inr) (eRow.injective.comp Sum.inr_injective)
  rw [h.mul_symmSolParam_eq]
  calc colBlockLeft eRow U * (colBlockLeft eRow U)ᵀ * C
      = (colBlockLeft eRow U * (colBlockLeft eRow U)ᵀ +
          colBlockRight eRow U * (colBlockRight eRow U)ᵀ) * C -
          colBlockRight eRow U * ((colBlockRight eRow U)ᵀ * C) := by
          rw [Matrix.add_mul, Matrix.mul_assoc (colBlockRight eRow U), add_sub_cancel_right]
    _ = C := by
          rw [h.colBlockLeft_mul_transpose_add_colBlockRight_left, Matrix.one_mul, hU₂,
            Matrix.mul_zero, sub_zero]

/-- Transpose of `symmSolParam` when `A * Cᵀ = C * Aᵀ`:
`(symmSolParam eRow eCol U d V C G)ᵀ = symmSolParam eRow eCol U d V C Gᵀ`. -/
theorem IsBlockSVD.transpose_symmSolParam (h : IsBlockSVD eRow eCol A U d V)
    {C : Matrix m n ℝ} (hAC : A * Cᵀ = C * Aᵀ) (G : Matrix n₂ n₂ ℝ) :
    (symmSolParam eRow eCol U d V C G)ᵀ = symmSolParam eRow eCol U d V C Gᵀ := by
  let U₁ := colBlockLeft eRow U
  let V₁ := colBlockLeft eCol V
  let V₂ := colBlockRight eCol V
  let SigmaInv : Matrix r r ℝ := diagonal d⁻¹
  have hSigmaInvT : SigmaInvᵀ = SigmaInv := diagonal_transpose _
  have hT1 : (V₁ * SigmaInv * U₁ᵀ * C)ᵀ = Cᵀ * U₁ * SigmaInv * V₁ᵀ := by
    simp only [transpose_mul, transpose_transpose, hSigmaInvT, Matrix.mul_assoc]
  have hT2 : (V₂ * V₂ᵀ * Cᵀ * U₁ * SigmaInv * V₁ᵀ)ᵀ =
      V₁ * SigmaInv * U₁ᵀ * C * V₂ * V₂ᵀ := by
    simp only [transpose_mul, transpose_transpose, hSigmaInvT, Matrix.mul_assoc]
  have hT3 : (V₂ * G * V₂ᵀ)ᵀ = V₂ * Gᵀ * V₂ᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hVcomp : V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1 :=
    h.colBlockLeft_mul_transpose_add_colBlockRight_right
  have hsplitL : V₁ * SigmaInv * U₁ᵀ * C =
      V₁ * (SigmaInv * U₁ᵀ * C * V₁) * V₁ᵀ + V₁ * SigmaInv * U₁ᵀ * C * V₂ * V₂ᵀ := by
    calc V₁ * SigmaInv * U₁ᵀ * C
        = V₁ * SigmaInv * U₁ᵀ * C * (V₁ * V₁ᵀ + V₂ * V₂ᵀ) := by
            rw [hVcomp, Matrix.mul_one]
      _ = V₁ * (SigmaInv * U₁ᵀ * C * V₁) * V₁ᵀ + V₁ * SigmaInv * U₁ᵀ * C * V₂ * V₂ᵀ := by
            rw [Matrix.mul_add]
            simp only [Matrix.mul_assoc]
  have hsplitR : Cᵀ * U₁ * SigmaInv * V₁ᵀ =
      V₁ * (V₁ᵀ * Cᵀ * U₁ * SigmaInv) * V₁ᵀ + V₂ * V₂ᵀ * Cᵀ * U₁ * SigmaInv * V₁ᵀ := by
    calc Cᵀ * U₁ * SigmaInv * V₁ᵀ
        = (V₁ * V₁ᵀ + V₂ * V₂ᵀ) * (Cᵀ * U₁ * SigmaInv * V₁ᵀ) := by
            rw [hVcomp, Matrix.one_mul]
      _ = V₁ * (V₁ᵀ * Cᵀ * U₁ * SigmaInv) * V₁ᵀ + V₂ * V₂ᵀ * Cᵀ * U₁ * SigmaInv * V₁ᵀ := by
            rw [Matrix.add_mul]
            simp only [Matrix.mul_assoc]
  have h12 : (V₁ * SigmaInv * U₁ᵀ * C + V₂ * V₂ᵀ * Cᵀ * U₁ * SigmaInv * V₁ᵀ)ᵀ =
      V₁ * SigmaInv * U₁ᵀ * C + V₂ * V₂ᵀ * Cᵀ * U₁ * SigmaInv * V₁ᵀ := by
    rw [transpose_add, hT1, hT2]
    calc Cᵀ * U₁ * SigmaInv * V₁ᵀ + V₁ * SigmaInv * U₁ᵀ * C * V₂ * V₂ᵀ
        = (V₁ * (V₁ᵀ * Cᵀ * U₁ * SigmaInv) * V₁ᵀ + V₂ * V₂ᵀ * Cᵀ * U₁ * SigmaInv * V₁ᵀ) +
            V₁ * SigmaInv * U₁ᵀ * C * V₂ * V₂ᵀ := by rw [hsplitR]
      _ = (V₁ * (SigmaInv * U₁ᵀ * C * V₁) * V₁ᵀ + V₁ * SigmaInv * U₁ᵀ * C * V₂ * V₂ᵀ) +
            V₂ * V₂ᵀ * Cᵀ * U₁ * SigmaInv * V₁ᵀ := by
            rw [h.inv_sigma_U₁_transpose_mul_C_mul_V₁ hAC]
            abel
      _ = V₁ * SigmaInv * U₁ᵀ * C + V₂ * V₂ᵀ * Cᵀ * U₁ * SigmaInv * V₁ᵀ := by
            rw [← hsplitL]
  rw [symmSolParam_def, transpose_add, h12, hT3, symmSolParam_def]

/-- Whenever `A * Cᵀ = C * Aᵀ` and `G.IsSymm`, `symmSolParam eRow eCol U d V C G` is symmetric. -/
theorem IsBlockSVD.isSymm_symmSolParam (h : IsBlockSVD eRow eCol A U d V)
    {C : Matrix m n ℝ} (hAC : A * Cᵀ = C * Aᵀ) {G : Matrix n₂ n₂ ℝ} (hG : G.IsSymm) :
    (symmSolParam eRow eCol U d V C G).IsSymm := by
  rw [IsSymm, h.transpose_symmSolParam hAC G, hG.eq]

/-- Recovering the parameter block `G` from `symmSolParam`:
`V₂ᵀ * symmSolParam eRow eCol U d V C G * V₂ = G`. -/
theorem IsBlockSVD.colBlockRight_transpose_mul_symmSolParam_mul_colBlockRight
    (h : IsBlockSVD eRow eCol A U d V) (C : Matrix m n ℝ) (G : Matrix n₂ n₂ ℝ) :
    (colBlockRight eCol V)ᵀ * symmSolParam eRow eCol U d V C G * colBlockRight eCol V = G := by
  classical
  let U₁ := colBlockLeft eRow U
  let V₁ := colBlockLeft eCol V
  let V₂ := colBlockRight eCol V
  rw [symmSolParam_def, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  have h1 : V₂ᵀ * (V₁ * diagonal d⁻¹ * U₁ᵀ * C) * V₂ = 0 := by
    calc V₂ᵀ * (V₁ * diagonal d⁻¹ * U₁ᵀ * C) * V₂
        = (V₂ᵀ * V₁) * (diagonal d⁻¹ * U₁ᵀ * C * V₂) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h.colBlockRight_transpose_mul_colBlockLeft_right, Matrix.zero_mul]
  have h2 : V₂ᵀ * (V₂ * V₂ᵀ * Cᵀ * U₁ * diagonal d⁻¹ * V₁ᵀ) * V₂ = 0 := by
    calc V₂ᵀ * (V₂ * V₂ᵀ * Cᵀ * U₁ * diagonal d⁻¹ * V₁ᵀ) * V₂
        = (V₂ᵀ * V₂ * V₂ᵀ * Cᵀ * U₁ * diagonal d⁻¹) * (V₁ᵀ * V₂) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h.colBlockLeft_transpose_mul_colBlockRight_right, Matrix.mul_zero]
  have h3 : V₂ᵀ * (V₂ * G * V₂ᵀ) * V₂ = G := by
    calc V₂ᵀ * (V₂ * G * V₂ᵀ) * V₂
        = (V₂ᵀ * V₂) * G * (V₂ᵀ * V₂) := by simp only [Matrix.mul_assoc]
      _ = G := by rw [h.colBlockRight_transpose_mul_self_right, Matrix.one_mul, Matrix.mul_one]
  rw [h1, h2, h3, zero_add, zero_add]

/-- Injectivity of `G ↦ symmSolParam eRow eCol U d V C G` when `IsBlockSVD eRow eCol A U d V`. -/
theorem IsBlockSVD.symmSolParam_inj (h : IsBlockSVD eRow eCol A U d V)
    (C : Matrix m n ℝ) {G₁ G₂ : Matrix n₂ n₂ ℝ} :
    symmSolParam eRow eCol U d V C G₁ = symmSolParam eRow eCol U d V C G₂ ↔ G₁ = G₂ := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ heq ▸ rfl⟩
  have h' := congrArg (fun X ↦ (colBlockRight eCol V)ᵀ * X * colBlockRight eCol V) heq
  simpa only [h.colBlockRight_transpose_mul_symmSolParam_mul_colBlockRight] using h'

/-- When `A * Cᵀ = C * Aᵀ`, `symmSolParam eRow eCol U d V C G` is symmetric iff `G` is symmetric. -/
theorem IsBlockSVD.isSymm_symmSolParam_iff (h : IsBlockSVD eRow eCol A U d V)
    {C : Matrix m n ℝ} (hAC : A * Cᵀ = C * Aᵀ) (G : Matrix n₂ n₂ ℝ) :
    (symmSolParam eRow eCol U d V C G).IsSymm ↔ G.IsSymm := by
  refine ⟨fun hS ↦ ?_, fun hG ↦ h.isSymm_symmSolParam hAC hG⟩
  have hT : ((colBlockRight eCol V)ᵀ * symmSolParam eRow eCol U d V C G *
      colBlockRight eCol V)ᵀ =
      (colBlockRight eCol V)ᵀ * (symmSolParam eRow eCol U d V C G)ᵀ * colBlockRight eCol V := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [IsSymm, ← h.colBlockRight_transpose_mul_symmSolParam_mul_colBlockRight C G, hT, hS.eq]

/-- **Hua's complete parametrization theorem**: assuming `A * Cᵀ = C * Aᵀ` and `U₂ᵀ * C = 0`, a
matrix `X : Matrix n n ℝ` satisfies `X.IsSymm ∧ A * X = C` if and only if
`X = symmSolParam eRow eCol U d V C G` for some symmetric `G : Matrix n₂ n₂ ℝ`. -/
theorem IsBlockSVD.isSymm_mul_eq_iff_exists_symmSolParam (h : IsBlockSVD eRow eCol A U d V)
    {C : Matrix m n ℝ} (hAC : A * Cᵀ = C * Aᵀ) (hU₂ : (colBlockRight eRow U)ᵀ * C = 0)
    (X : Matrix n n ℝ) :
    (X.IsSymm ∧ A * X = C) ↔
      ∃ G : Matrix n₂ n₂ ℝ, G.IsSymm ∧ X = symmSolParam eRow eCol U d V C G := by
  let U₁ := colBlockLeft eRow U
  let V₁ := colBlockLeft eCol V
  let V₂ := colBlockRight eCol V
  constructor
  · rintro ⟨hX, hAX⟩
    refine ⟨V₂ᵀ * X * V₂, ?_, ?_⟩
    · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hX.eq, Matrix.mul_assoc]
    · have hV₁X : V₁ᵀ * X = diagonal d⁻¹ * U₁ᵀ * C := by
        calc V₁ᵀ * X
            = (diagonal d⁻¹ * diagonal d) * V₁ᵀ * X := by
                rw [h.diagonal_inv_mul, Matrix.one_mul]
          _ = diagonal d⁻¹ * (U₁ᵀ * A) * X := by
                dsimp only [U₁, V₁]
                rw [h.colBlockLeft_transpose_mul_eq]
                simp only [Matrix.mul_assoc]
          _ = diagonal d⁻¹ * U₁ᵀ * (A * X) := by simp only [Matrix.mul_assoc]
          _ = diagonal d⁻¹ * U₁ᵀ * C := by rw [hAX]
      have hXV₁ : X * V₁ = Cᵀ * U₁ * diagonal d⁻¹ := by
        calc X * V₁
            = Xᵀ * V₁ := by rw [hX.eq]
          _ = (V₁ᵀ * X)ᵀ := by rw [transpose_mul, transpose_transpose]
          _ = (diagonal d⁻¹ * U₁ᵀ * C)ᵀ := by rw [hV₁X]
          _ = Cᵀ * U₁ * diagonal d⁻¹ := by
                simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
      have hVcomp : V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1 :=
        h.colBlockLeft_mul_transpose_add_colBlockRight_right
      have h1 : V₁ * (V₁ᵀ * X * V₁) * V₁ᵀ + V₁ * (V₁ᵀ * X * V₂) * V₂ᵀ =
          V₁ * diagonal d⁻¹ * U₁ᵀ * C := by
        calc V₁ * (V₁ᵀ * X * V₁) * V₁ᵀ + V₁ * (V₁ᵀ * X * V₂) * V₂ᵀ
            = V₁ * (V₁ᵀ * X) * (V₁ * V₁ᵀ + V₂ * V₂ᵀ) := by
                rw [Matrix.mul_add]
                simp only [Matrix.mul_assoc]
          _ = V₁ * diagonal d⁻¹ * U₁ᵀ * C := by
                rw [hVcomp, Matrix.mul_one, hV₁X]
                simp only [Matrix.mul_assoc]
      calc X
          = (V₁ * V₁ᵀ + V₂ * V₂ᵀ) * X * (V₁ * V₁ᵀ + V₂ * V₂ᵀ) := by
              rw [hVcomp, Matrix.one_mul, Matrix.mul_one]
        _ = (V₁ * (V₁ᵀ * X * V₁) * V₁ᵀ + V₁ * (V₁ᵀ * X * V₂) * V₂ᵀ) +
              V₂ * V₂ᵀ * (X * V₁) * V₁ᵀ + V₂ * (V₂ᵀ * X * V₂) * V₂ᵀ := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
              abel_nf
        _ = symmSolParam eRow eCol U d V C (V₂ᵀ * X * V₂) := by
              rw [h1, hXV₁, symmSolParam_def]
              dsimp only [U₁, V₁, V₂]
              simp only [Matrix.mul_assoc]
  · rintro ⟨G, hG, rfl⟩
    exact ⟨h.isSymm_symmSolParam hAC hG, h.mul_symmSolParam hU₂ G⟩

end SymmetricEquationParam

section SymmetricEquationExists

variable {m n r m₂ n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [DecidableEq r]
  {eRow : r ⊕ m₂ ≃ m} {eCol : r ⊕ n₂ ≃ n}
  {A : Matrix m n ℝ} {U : Matrix m m ℝ} {d : r → ℝ} {V : Matrix n n ℝ}

/-- **Hua's existence criterion**: for `A, C : Matrix m n ℝ` and any block SVD
`h : IsBlockSVD eRow eCol A U d V`, there exists a symmetric matrix `X : Matrix n n ℝ`
satisfying `A * X = C` if and only if `A * Cᵀ = C * Aᵀ` and `(colBlockRight eRow U)ᵀ * C = 0`. -/
theorem IsBlockSVD.exists_isSymm_mul_eq_iff (h : IsBlockSVD eRow eCol A U d V)
    (C : Matrix m n ℝ) :
    (∃ X : Matrix n n ℝ, X.IsSymm ∧ A * X = C) ↔
      A * Cᵀ = C * Aᵀ ∧ (colBlockRight eRow U)ᵀ * C = 0 := by
  let _ : Fintype r := Fintype.ofInjective (eRow ∘ Sum.inl) (eRow.injective.comp Sum.inl_injective)
  let _ : Fintype n₂ := Fintype.ofInjective (eCol ∘ Sum.inr) (eCol.injective.comp Sum.inr_injective)
  constructor
  · rintro ⟨X, hX, hAX⟩
    refine ⟨?_, ?_⟩
    · calc A * Cᵀ
          = A * (A * X)ᵀ := by rw [hAX]
        _ = A * Xᵀ * Aᵀ := by rw [transpose_mul, Matrix.mul_assoc]
        _ = C * Aᵀ := by rw [hX.eq, hAX]
    · calc (colBlockRight eRow U)ᵀ * C
          = (colBlockRight eRow U)ᵀ * (A * X) := by rw [hAX]
        _ = ((colBlockRight eRow U)ᵀ * A) * X := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [h.colBlockRight_transpose_mul_eq_zero, Matrix.zero_mul]
  · rintro ⟨hAC, hU₂⟩
    exact ⟨symmSolParam eRow eCol U d V C 0,
      (h.isSymm_mul_eq_iff_exists_symmSolParam hAC hU₂ _).mpr ⟨0, isSymm_zero, rfl⟩⟩

end SymmetricEquationExists

/-! ### 3. Full-Column-Rank Uniqueness Corollary -/

section FullColumnRank

/-- When the right kernel index `n₂` is empty, `colBlockRight eCol V = 0`. -/
theorem colBlockRight_eq_zero_of_isEmpty {m n r n₂ α : Type*} [Zero α] [IsEmpty n₂]
    (eCol : r ⊕ n₂ ≃ n) (V : Matrix m n α) :
    colBlockRight eCol V = 0 := by
  ext _ j
  exact IsEmpty.elim ‹IsEmpty n₂› j

variable {m n r m₂ n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [DecidableEq r]
  {eRow : r ⊕ m₂ ≃ m} {eCol : r ⊕ n₂ ≃ n}
  {A : Matrix m n ℝ} {U : Matrix m m ℝ} {d : r → ℝ} {V : Matrix n n ℝ}

/-- When `n₂` is empty (full column rank), `V₁ * V₁ᵀ = 1`. -/
theorem IsBlockSVD.colBlockLeft_mul_transpose_right_of_isEmpty [Fintype r] [IsEmpty n₂]
    (h : IsBlockSVD eRow eCol A U d V) :
    colBlockLeft eCol V * (colBlockLeft eCol V)ᵀ = 1 := by
  have : Fintype n₂ := Fintype.ofIsEmpty
  have hc := h.colBlockLeft_mul_transpose_add_colBlockRight_right
  rw [colBlockRight_eq_zero_of_isEmpty, Matrix.zero_mul, add_zero] at hc
  exact hc

/-- When `n₂` is empty (full column rank), `U₂ᵀ * C = 0` follows automatically from
`A * Cᵀ = C * Aᵀ`. -/
theorem IsBlockSVD.colBlockRight_transpose_mul_eq_zero_of_isEmpty [IsEmpty n₂]
    (h : IsBlockSVD eRow eCol A U d V) {C : Matrix m n ℝ} (hAC : A * Cᵀ = C * Aᵀ) :
    (colBlockRight eRow U)ᵀ * C = 0 := by
  let _ : Fintype r := Fintype.ofInjective (eRow ∘ Sum.inl) (eRow.injective.comp Sum.inl_injective)
  have h0 : (colBlockRight eRow U)ᵀ * C * Aᵀ = 0 := by
    calc (colBlockRight eRow U)ᵀ * C * Aᵀ
        = (colBlockRight eRow U)ᵀ * (C * Aᵀ) := by rw [Matrix.mul_assoc]
      _ = (colBlockRight eRow U)ᵀ * (A * Cᵀ) := by rw [hAC]
      _ = ((colBlockRight eRow U)ᵀ * A) * Cᵀ := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [h.colBlockRight_transpose_mul_eq_zero, Matrix.zero_mul]
  have hright : Aᵀ * (colBlockLeft eRow U * diagonal d⁻¹ * (colBlockLeft eCol V)ᵀ) = 1 := by
    calc Aᵀ * (colBlockLeft eRow U * diagonal d⁻¹ * (colBlockLeft eCol V)ᵀ)
        = (Aᵀ * colBlockLeft eRow U) * diagonal d⁻¹ * (colBlockLeft eCol V)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = colBlockLeft eCol V * (diagonal d * diagonal d⁻¹) * (colBlockLeft eCol V)ᵀ := by
            rw [h.transpose_mul_colBlockLeft_eq]
            simp only [Matrix.mul_assoc]
      _ = colBlockLeft eCol V * (colBlockLeft eCol V)ᵀ := by
            rw [h.diagonal_mul_inv, Matrix.mul_one]
      _ = 1 := h.colBlockLeft_mul_transpose_right_of_isEmpty
  calc (colBlockRight eRow U)ᵀ * C
      = ((colBlockRight eRow U)ᵀ * C) *
          (Aᵀ * (colBlockLeft eRow U * diagonal d⁻¹ * (colBlockLeft eCol V)ᵀ)) := by
          rw [hright, Matrix.mul_one]
    _ = ((colBlockRight eRow U)ᵀ * C * Aᵀ) *
          (colBlockLeft eRow U * diagonal d⁻¹ * (colBlockLeft eCol V)ᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h0, Matrix.zero_mul]

/-- When `n₂` is empty (full column rank), a symmetric matrix `X` satisfying `A * X = C` exists
if and only if `A * Cᵀ = C * Aᵀ`. -/
theorem IsBlockSVD.exists_isSymm_mul_eq_iff_of_isEmpty [IsEmpty n₂]
    (h : IsBlockSVD eRow eCol A U d V) (C : Matrix m n ℝ) :
    (∃ X : Matrix n n ℝ, X.IsSymm ∧ A * X = C) ↔ A * Cᵀ = C * Aᵀ := by
  rw [h.exists_isSymm_mul_eq_iff C]
  exact ⟨And.left, fun hAC ↦ ⟨hAC, h.colBlockRight_transpose_mul_eq_zero_of_isEmpty hAC⟩⟩

/-- **Full-column-rank closed-form formula**: when `n₂` is empty, any symmetric solution `X` to
`A * X = C` equals `colBlockLeft eCol V * diagonal d⁻¹ * (colBlockLeft eRow U)ᵀ * C`. -/
theorem IsBlockSVD.eq_of_isSymm_mul_eq_of_isEmpty [Fintype r] [IsEmpty n₂]
    (h : IsBlockSVD eRow eCol A U d V) {C : Matrix m n ℝ}
    {X : Matrix n n ℝ} (hX : X.IsSymm) (hAX : A * X = C) :
    X = colBlockLeft eCol V * diagonal d⁻¹ * (colBlockLeft eRow U)ᵀ * C := by
  have : Fintype n₂ := Fintype.ofIsEmpty
  have hAC : A * Cᵀ = C * Aᵀ := by
    calc A * Cᵀ
        = A * (A * X)ᵀ := by rw [hAX]
      _ = A * Xᵀ * Aᵀ := by rw [transpose_mul, Matrix.mul_assoc]
      _ = C * Aᵀ := by rw [hX.eq, hAX]
  obtain ⟨G, _, rfl⟩ := (h.isSymm_mul_eq_iff_exists_symmSolParam hAC
    (h.colBlockRight_transpose_mul_eq_zero_of_isEmpty hAC) X).mp ⟨hX, hAX⟩
  simp [symmSolParam_def, colBlockRight_eq_zero_of_isEmpty]

/-- **Full-column-rank unique symmetric solution theorem**: when `n₂` is empty and
`A * Cᵀ = C * Aᵀ`, `colBlockLeft eCol V * diagonal d⁻¹ * (colBlockLeft eRow U)ᵀ * C` is the
unique symmetric matrix `X` satisfying `A * X = C`. -/
theorem IsBlockSVD.existsUnique_isSymm_mul_eq_of_isEmpty [IsEmpty n₂]
    (h : IsBlockSVD eRow eCol A U d V) {C : Matrix m n ℝ} (hAC : A * Cᵀ = C * Aᵀ) :
    ∃! X : Matrix n n ℝ, X.IsSymm ∧ A * X = C := by
  let _ : Fintype r := Fintype.ofInjective (eRow ∘ Sum.inl) (eRow.injective.comp Sum.inl_injective)
  have : Fintype n₂ := Fintype.ofIsEmpty
  refine ⟨colBlockLeft eCol V * diagonal d⁻¹ * (colBlockLeft eRow U)ᵀ * C, ?_,
    fun X ⟨hX, hAX⟩ ↦ h.eq_of_isSymm_mul_eq_of_isEmpty hX hAX⟩
  have hU₂ := h.colBlockRight_transpose_mul_eq_zero_of_isEmpty hAC
  have hsol : (symmSolParam eRow eCol U d V C 0).IsSymm ∧
      A * symmSolParam eRow eCol U d V C 0 = C :=
    (h.isSymm_mul_eq_iff_exists_symmSolParam hAC hU₂ _).mpr ⟨0, isSymm_zero, rfl⟩
  simpa [symmSolParam_def, colBlockRight_eq_zero_of_isEmpty] using hsol

/-- Partition-free full-column-rank existence criterion: for `A, C : Matrix (Fin m) (Fin n) ℝ`
with `A.rank = n`, there exists a symmetric matrix `X` satisfying `A * X = C` if and only if
`A * Cᵀ = C * Aᵀ`. -/
theorem exists_isSymm_mul_eq_iff_of_rank_eq {m n : ℕ}
    {A C : Matrix (Fin m) (Fin n) ℝ} (hr : A.rank = n) :
    (∃ X : Matrix (Fin n) (Fin n) ℝ, X.IsSymm ∧ A * X = C) ↔ A * Cᵀ = C * Aᵀ := by
  obtain ⟨eRow, eCol, U, d, V, hSVD⟩ := exists_isBlockSVD A
  have hempty : Fintype.card (Fin n) - A.rank = 0 := by simp [hr]
  have : IsEmpty (Fin (Fintype.card (Fin n) - A.rank)) := by
    rw [hempty]
    exact Fin.isEmpty
  exact hSVD.exists_isSymm_mul_eq_iff_of_isEmpty C

/-- Partition-free full-column-rank unique symmetric solution theorem: for
`A, C : Matrix (Fin m) (Fin n) ℝ` with `A.rank = n` and `A * Cᵀ = C * Aᵀ`, there exists a
unique symmetric matrix `X` satisfying `A * X = C`. -/
theorem existsUnique_isSymm_mul_eq_of_rank_eq {m n : ℕ}
    {A C : Matrix (Fin m) (Fin n) ℝ} (hr : A.rank = n) (hAC : A * Cᵀ = C * Aᵀ) :
    ∃! X : Matrix (Fin n) (Fin n) ℝ, X.IsSymm ∧ A * X = C := by
  obtain ⟨eRow, eCol, U, d, V, hSVD⟩ := exists_isBlockSVD A
  have hempty : Fintype.card (Fin n) - A.rank = 0 := by simp [hr]
  have : IsEmpty (Fin (Fintype.card (Fin n) - A.rank)) := by
    rw [hempty]
    exact Fin.isEmpty
  exact hSVD.existsUnique_isSymm_mul_eq_of_isEmpty hAC

end FullColumnRank

/-! ### 4. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

private def witnessMatA₁ : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 2], ![0, 0]]

private def witnessMatC₁ : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![1, 2], ![4, 6], ![0, 0]]

private lemma rank_witnessMatA₁ : witnessMatA₁.rank = 2 := by
  refine le_antisymm witnessMatA₁.rank_le_width ?_
  let B : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 1, 0]]
  have hBA : B * witnessMatA₁ = Matrix.of ![![1, 0], ![0, 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, witnessMatA₁, Matrix.mul_apply, Fin.sum_univ_three]
  have hdet : (B * witnessMatA₁).det ≠ 0 := by
    rw [hBA, det_fin_two]
    norm_num
  have hrank : (B * witnessMatA₁).rank = 2 := by
    simpa using rank_of_det_ne_zero hdet
  exact hrank.symm.trans_le (rank_mul_le_right B witnessMatA₁)

/-- Non-vacuity witness: there exist `A, C : Matrix (Fin 3) (Fin 2) ℝ` of full column rank `2`
with `A * Cᵀ = C * Aᵀ` admitting a unique symmetric solution `X : Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem existsUnique_isSymm_mul_eq_witness_fin_three_fin_two :
    ∃ (A C : Matrix (Fin 3) (Fin 2) ℝ),
      A.rank = 2 ∧ A * Cᵀ = C * Aᵀ ∧
        ∃! X : Matrix (Fin 2) (Fin 2) ℝ, X.IsSymm ∧ A * X = C := by
  have hAC : witnessMatA₁ * witnessMatC₁ᵀ = witnessMatC₁ * witnessMatA₁ᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [witnessMatA₁, witnessMatC₁, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨witnessMatA₁, witnessMatC₁, rank_witnessMatA₁, hAC,
    existsUnique_isSymm_mul_eq_of_rank_eq rank_witnessMatA₁ hAC⟩

/-- Sharpness witness for `A * Cᵀ = C * Aᵀ`: there exist `A, C : Matrix (Fin 3) (Fin 2) ℝ` of
full column rank `2` with `A * Cᵀ ≠ C * Aᵀ` such that `A * X = C` has no symmetric solution. -/
theorem not_exists_isSymm_mul_eq_of_not_symm_compat_witness :
    ∃ (A C : Matrix (Fin 3) (Fin 2) ℝ),
      A.rank = 2 ∧ A * Cᵀ ≠ C * Aᵀ ∧
        ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℝ, X.IsSymm ∧ A * X = C := by
  let C₁' : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 2], ![4, 6], ![0, 1]]
  refine ⟨witnessMatA₁, C₁', rank_witnessMatA₁, ?_, ?_⟩
  · intro h
    have h12 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 2) h
    norm_num [witnessMatA₁, C₁', Matrix.mul_apply, Fin.sum_univ_two] at h12
  · rintro ⟨X, _, hAX⟩
    have h21 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M 2 1) hAX
    norm_num [witnessMatA₁, C₁', Matrix.mul_apply, Fin.sum_univ_two] at h21

/-- Sharpness witness for `(colBlockRight eRow U)ᵀ * C = 0`: there exist
`A, C : Matrix (Fin 3) (Fin 2) ℝ` satisfying `A * Cᵀ = C * Aᵀ` for which every block SVD has
`(colBlockRight eRow U)ᵀ * C ≠ 0` and `A * X = C` has no symmetric solution. -/
theorem not_exists_isSymm_mul_eq_of_not_cokernel_orthog_witness :
    ∃ (A C : Matrix (Fin 3) (Fin 2) ℝ),
      A * Cᵀ = C * Aᵀ ∧
        (∀ {r m₂ n₂ : Type*} [DecidableEq r]
            {eRow : r ⊕ m₂ ≃ Fin 3} {eCol : r ⊕ n₂ ≃ Fin 2}
            {U : Matrix (Fin 3) (Fin 3) ℝ} {d : r → ℝ} {V : Matrix (Fin 2) (Fin 2) ℝ},
          IsBlockSVD eRow eCol A U d V → (colBlockRight eRow U)ᵀ * C ≠ 0) ∧
        ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℝ, X.IsSymm ∧ A * X = C := by
  let A₃ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0], ![0, 0]]
  let C₃' : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  have hAC : A₃ * C₃'ᵀ = C₃' * A₃ᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A₃, C₃', Matrix.mul_apply, Fin.sum_univ_two]
  have hno : ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℝ, X.IsSymm ∧ A₃ * X = C₃' := by
    rintro ⟨X, _, hAX⟩
    have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M 1 1) hAX
    norm_num [A₃, C₃', Matrix.mul_apply, Fin.sum_univ_two] at h11
  refine ⟨A₃, C₃', hAC, ?_, hno⟩
  intro r m₂ n₂ _ eRow eCol U d V hSVD hU₂
  exact hno ((hSVD.exists_isSymm_mul_eq_iff C₃').mpr ⟨hAC, hU₂⟩)

/-- Sharpness witness on square matrices: there exist `A, C : Matrix (Fin 2) (Fin 2) ℝ` with
`A.rank = 2` (so `U₂` is empty and `(colBlockRight eRow U)ᵀ * C = 0` holds vacuously) yet
`A * Cᵀ ≠ C * Aᵀ` and `A * X = C` has no symmetric solution. -/
theorem not_exists_isSymm_mul_eq_of_not_symm_compat_fin_two_witness :
    ∃ (A C : Matrix (Fin 2) (Fin 2) ℝ),
      A.rank = 2 ∧ A * Cᵀ ≠ C * Aᵀ ∧
        ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℝ, X.IsSymm ∧ A * X = C := by
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let C₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  refine ⟨A₂, C₂, ?_, ?_, ?_⟩
  · simp [A₂, rank_one]
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    norm_num [A₂, C₂, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · rintro ⟨X, hX, hAX⟩
    rw [Matrix.one_mul] at hAX
    subst hAX
    have h01 := hX.apply 0 1
    norm_num [C₂] at h01

end Witnesses

end Matrix
