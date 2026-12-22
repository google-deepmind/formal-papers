module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Optimization.Conic.YakubovichSLemma

/-!
# Matrix $\mathcal{S}$-Lemma for Quadratic Matrix Inequalities

For real finite-dimensional matrices, this module develops the strict matrix $\mathcal{S}$-lemma
(van Waarde–Camlibel–Mesbahi, 2020) characterizing when a non-strict quadratic matrix inequality
`[1; Z]ᵀ * N * [1; Z] ≥ 0` implies a strict quadratic matrix inequality
`[1; Z]ᵀ * M * [1; Z] > 0` via the linear matrix inequality `M - α • N - blockdiag(β • 1, 0) ≥ 0`:

1. **Quadratic matrix forms (`Matrix.quadMatForm`)**: block expansion
   `quadMatForm N Z = N₁₁ + N₁₂ * Z + Zᵀ * N₂₁ + Zᵀ * N₂₂ * Z`, symmetry preservation, the vector
   pairing identity `x ⬝ᵥ quadMatForm N Z *ᵥ x = (x ⊕ᵥ Z *ᵥ x) ⬝ᵥ N *ᵥ (x ⊕ᵥ Z *ᵥ x)`, and the
   exact Schur-completion identity `quadMatForm N Z = Q - (Z - Z_c)ᵀ * (-N₂₂) * (Z - Z_c)` when
   `(-N.toBlocks₂₂).PosDef`.
2. **Slater-condition Strict Matrix $\mathcal{S}$-Lemma (`Matrix.sLemma_matrix_slater_iff`)**:
   when `N.IsSymm`, `M.IsSymm`, `(-N.toBlocks₂₂).PosDef`, and Slater feasibility
   `∃ Z₀, (quadMatForm N Z₀).PosDef` holds, `(∀ Z, (quadMatForm N Z).PosSemidef →
   (quadMatForm M Z).PosDef)` is equivalent to `∃ α ≥ 0, ∃ β > 0, (M - α • N - fromBlocks (β • 1)
   0 0 0).PosSemidef`.
3. **General Strict Matrix $\mathcal{S}$-Lemma without Slater (`Matrix.sLemma_matrix_iff`)**:
   under `(-M.toBlocks₂₂).PosDef`, `N.toBlocks₂₂ ≤ 0`, `ker(N.toBlocks₂₂) ⊆ ker(N.toBlocks₁₂)`,
   and nonemptiness `∃ Z₀, (quadMatForm N Z₀).PosSemidef`, the exact LMI equivalence holds without
   any matrix Slater assumption (handling both `Q ≠ 0` via rank-one vector lifting and `Q = 0`
   singleton sets via block-triangular congruence), together with the factorized specialization
   `Matrix.sLemma_matrix_of_factor_iff` for `N = H * Φ * Hᵀ`.
4. **Non-vacuity and sharpness witnesses (`Fin 2`)**: concrete witnesses for non-Slater singleton
   sets (`Q = 0`), rank-one degenerate `Q` (matrix Slater fails while vector Slater holds), and
   empty-feasible sharpness (`Σ = ∅`).

## Main declarations

- `Matrix.quadMatForm`, `Matrix.quadMatForm_def`, `Matrix.quadMatForm_apply`,
  `Matrix.quadMatForm_zero_left`, `Matrix.quadMatForm_add_left`, `Matrix.quadMatForm_sub_left`,
  `Matrix.quadMatForm_neg_left`, `Matrix.quadMatForm_smul_left`, `Matrix.quadMatForm_finset_sum`,
  `Matrix.quadMatForm_fromBlocks`, `Matrix.quadMatForm_eq_add`, `Matrix.quadMatForm_zero_right`,
  `Matrix.quadMatForm_one_left`, `Matrix.IsSymm.quadMatForm`,
  `Matrix.dotProduct_quadMatForm_mulVec`, `Matrix.PosSemidef.quadMatForm`,
  `Matrix.PosDef.transpose_mul_mul`, `Matrix.PosDef.quadMatForm`,
  `Matrix.quadMatForm_eq_of_col_diff_ker`, `Matrix.quadMatForm_eq_schur_sub`,
  `Matrix.posSemidef_quadMatForm_of_sub_smul`,
  `Matrix.posDef_quadMatForm_of_sub_smul_sub_fromBlocks`.
- `Matrix.sLemma_matrix_slater_iff`, `Matrix.sLemma_matrix_iff`,
  `Matrix.sLemma_matrix_of_factor_iff`.
- `Matrix.exists_sLemma_matrix_nonSlater_singleton_fin_two`,
  `Matrix.exists_sLemma_matrix_rank_one_fin_two`,
  `Matrix.exists_sLemma_matrix_empty_sharpness_fin_two`.

## References

* Jaap Eising, Jorge Cortes, *Informativity for centralized design of distributed controllers
  for networked systems*, arXiv:2207.14770 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set
open scoped Matrix MatrixOrder

namespace Matrix

/-! ### Quadratic Matrix Forms and Schur Completion -/

section QuadMatForm

variable {n k : Type*}

/-- The quadratic matrix form `[1; Z]ᵀ * N * [1; Z]` on `Matrix n n ℝ` associated with a block
matrix `N : Matrix (n ⊕ k) (n ⊕ k) ℝ` and matrix variable `Z : Matrix k n ℝ`. -/
@[expose] def quadMatForm [Fintype n] [Fintype k] [DecidableEq n]
    (N : Matrix (n ⊕ k) (n ⊕ k) ℝ) (Z : Matrix k n ℝ) : Matrix n n ℝ :=
  (fromRows (1 : Matrix n n ℝ) Z)ᵀ * N * fromRows (1 : Matrix n n ℝ) Z

/-- Definitional expansion of `Matrix.quadMatForm`. -/
lemma quadMatForm_def [Fintype n] [Fintype k] [DecidableEq n]
    (N : Matrix (n ⊕ k) (n ⊕ k) ℝ) (Z : Matrix k n ℝ) :
    quadMatForm N Z = (fromRows (1 : Matrix n n ℝ) Z)ᵀ * N * fromRows (1 : Matrix n n ℝ) Z := rfl

/-- Entrywise expansion of `Matrix.quadMatForm` in terms of `fromRows 1 Z`. -/
lemma quadMatForm_apply [Fintype n] [Fintype k] [DecidableEq n]
    (N : Matrix (n ⊕ k) (n ⊕ k) ℝ) (Z : Matrix k n ℝ) (i j : n) :
    quadMatForm N Z i j =
      ((fromRows (1 : Matrix n n ℝ) Z)ᵀ * N * fromRows (1 : Matrix n n ℝ) Z) i j := rfl

/-- Evaluating `Matrix.quadMatForm` at the zero matrix yields `0`. -/
@[simp]
theorem quadMatForm_zero_left [Fintype n] [Fintype k] [DecidableEq n] (Z : Matrix k n ℝ) :
    quadMatForm (0 : Matrix (n ⊕ k) (n ⊕ k) ℝ) Z = 0 := by
  simp [quadMatForm_def]

/-- Additivity of `Matrix.quadMatForm` in the block matrix argument. -/
theorem quadMatForm_add_left [Fintype n] [Fintype k] [DecidableEq n]
    (M₁ M₂ : Matrix (n ⊕ k) (n ⊕ k) ℝ) (Z : Matrix k n ℝ) :
    quadMatForm (M₁ + M₂) Z = quadMatForm M₁ Z + quadMatForm M₂ Z := by
  simp only [quadMatForm_def, Matrix.mul_add, Matrix.add_mul]

/-- Subtractivity of `Matrix.quadMatForm` in the block matrix argument. -/
theorem quadMatForm_sub_left [Fintype n] [Fintype k] [DecidableEq n]
    (M₁ M₂ : Matrix (n ⊕ k) (n ⊕ k) ℝ) (Z : Matrix k n ℝ) :
    quadMatForm (M₁ - M₂) Z = quadMatForm M₁ Z - quadMatForm M₂ Z := by
  simp only [quadMatForm_def, Matrix.mul_sub, Matrix.sub_mul]

/-- Negation of `Matrix.quadMatForm` in the block matrix argument. -/
theorem quadMatForm_neg_left [Fintype n] [Fintype k] [DecidableEq n]
    (M : Matrix (n ⊕ k) (n ⊕ k) ℝ) (Z : Matrix k n ℝ) :
    quadMatForm (-M) Z = -quadMatForm M Z := by
  simp [quadMatForm_def]

/-- Homogeneity of `Matrix.quadMatForm` in the block matrix argument. -/
theorem quadMatForm_smul_left [Fintype n] [Fintype k] [DecidableEq n]
    (c : ℝ) (M : Matrix (n ⊕ k) (n ⊕ k) ℝ) (Z : Matrix k n ℝ) :
    quadMatForm (c • M) Z = c • quadMatForm M Z := by
  simp [quadMatForm_def]

/-- Linearity of `Matrix.quadMatForm` over finite linear combinations of block matrices. -/
theorem quadMatForm_finset_sum {ι : Type*} [Fintype n] [Fintype k] [DecidableEq n]
    (s : Finset ι) (α : ι → ℝ) (N : ι → Matrix (n ⊕ k) (n ⊕ k) ℝ) (Z : Matrix k n ℝ) :
    quadMatForm (∑ i ∈ s, α i • N i) Z = ∑ i ∈ s, α i • quadMatForm (N i) Z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, quadMatForm_add_left, quadMatForm_smul_left, ih,
      Finset.sum_insert hat]

/-- Explicit expansion of `Matrix.quadMatForm (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) Z` into four block
products. -/
theorem quadMatForm_fromBlocks [Fintype n] [Fintype k] [DecidableEq n]
    (M₁₁ : Matrix n n ℝ) (M₁₂ : Matrix n k ℝ) (M₂₁ : Matrix k n ℝ) (M₂₂ : Matrix k k ℝ)
    (Z : Matrix k n ℝ) :
    quadMatForm (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) Z =
      M₁₁ + M₁₂ * Z + Zᵀ * M₂₁ + Zᵀ * M₂₂ * Z := by
  rw [quadMatForm_def, transpose_fromRows, transpose_one, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, Matrix.add_mul]
  abel

/-- Block-matrix expansion of `Matrix.quadMatForm`:
`quadMatForm N Z = N₁₁ + N₁₂ * Z + Zᵀ * N₂₁ + Zᵀ * N₂₂ * Z`. -/
theorem quadMatForm_eq_add [Fintype n] [Fintype k] [DecidableEq n]
    (N : Matrix (n ⊕ k) (n ⊕ k) ℝ) (Z : Matrix k n ℝ) :
    quadMatForm N Z =
      N.toBlocks₁₁ + N.toBlocks₁₂ * Z + Zᵀ * N.toBlocks₂₁ + Zᵀ * N.toBlocks₂₂ * Z := by
  conv_lhs => rw [← fromBlocks_toBlocks N]
  exact quadMatForm_fromBlocks _ _ _ _ Z

/-- Evaluating `Matrix.quadMatForm M 0` recovers the top-left block `M.toBlocks₁₁`. -/
@[simp]
theorem quadMatForm_zero_right [Fintype n] [Fintype k] [DecidableEq n]
    (M : Matrix (n ⊕ k) (n ⊕ k) ℝ) :
    quadMatForm M 0 = M.toBlocks₁₁ := by
  simp [quadMatForm_eq_add]

/-- Evaluating `Matrix.quadMatForm (1 : Matrix (n ⊕ k) (n ⊕ k) ℝ) Z` yields `1 + Zᵀ * Z`. -/
theorem quadMatForm_one_left [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (Z : Matrix k n ℝ) :
    quadMatForm (1 : Matrix (n ⊕ k) (n ⊕ k) ℝ) Z = 1 + Zᵀ * Z := by
  rw [← fromBlocks_one, quadMatForm_fromBlocks]
  simp

/-- Symmetry of `Matrix.quadMatForm N Z` whenever `N` is symmetric. -/
theorem IsSymm.quadMatForm [Fintype n] [Fintype k] [DecidableEq n]
    {N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hN : N.IsSymm) (Z : Matrix k n ℝ) :
    (quadMatForm N Z).IsSymm := by
  rw [quadMatForm_def, IsSymm, transpose_mul, transpose_mul, transpose_transpose, hN.eq,
    Matrix.mul_assoc]

/-- Quadratic-form pairing identity for `Matrix.quadMatForm`:
`x ⬝ᵥ quadMatForm N Z *ᵥ x = (x ⊕ᵥ (Z *ᵥ x)) ⬝ᵥ N *ᵥ (x ⊕ᵥ (Z *ᵥ x))`. -/
theorem dotProduct_quadMatForm_mulVec [Fintype n] [Fintype k] [DecidableEq n]
    (N : Matrix (n ⊕ k) (n ⊕ k) ℝ) (Z : Matrix k n ℝ) (x : n → ℝ) :
    x ⬝ᵥ quadMatForm N Z *ᵥ x = (x ⊕ᵥ (Z *ᵥ x)) ⬝ᵥ N *ᵥ (x ⊕ᵥ (Z *ᵥ x)) := by
  have hrow : fromRows (1 : Matrix n n ℝ) Z *ᵥ x = x ⊕ᵥ (Z *ᵥ x) := by
    ext (i | j) <;> simp [mulVec, dotProduct, Matrix.one_apply]
  rw [quadMatForm_def, ← mulVec_mulVec x ((fromRows (1 : Matrix n n ℝ) Z)ᵀ * N)
    (fromRows (1 : Matrix n n ℝ) Z), hrow,
    ← mulVec_mulVec (x ⊕ᵥ Z *ᵥ x) (fromRows (1 : Matrix n n ℝ) Z)ᵀ N,
    dotProduct_mulVec, vecMul_transpose, hrow]

/-- Positive semidefiniteness of `M` implies positive semidefiniteness of
`Matrix.quadMatForm M Z`. -/
theorem PosSemidef.quadMatForm [Fintype n] [Fintype k] [DecidableEq n]
    {M : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hM : M.PosSemidef) (Z : Matrix k n ℝ) :
    (quadMatForm M Z).PosSemidef := by
  rw [quadMatForm_def]
  simpa [conjTranspose_eq_transpose_of_trivial] using
    hM.conjTranspose_mul_mul_same (fromRows (1 : Matrix n n ℝ) Z)

/-- Congruence `Bᵀ * M * B` preserves positive definiteness whenever `B.mulVec` is injective. -/
theorem PosDef.transpose_mul_mul [Fintype n] [Fintype k]
    {M : Matrix k k ℝ} (hM : M.PosDef) {B : Matrix k n ℝ} (hB : Function.Injective B.mulVec) :
    (Bᵀ * M * B).PosDef := by
  have hM_symm : M.IsSymm := isHermitian_iff_isSymm.mp hM.isHermitian
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr (by
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hM_symm.eq,
      Matrix.mul_assoc]), fun y hy ↦ ?_⟩
  have hBy : B *ᵥ y ≠ 0 := fun h0 ↦ hy (hB (by simpa using h0))
  have hid : star y ⬝ᵥ (Bᵀ * M * B) *ᵥ y = (B *ᵥ y) ⬝ᵥ M *ᵥ (B *ᵥ y) := by
    have hstar : star y = y := rfl
    rw [hstar, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      ← mulVec_mulVec]
  rw [hid]
  exact hM.dotProduct_mulVec_pos hBy

/-- Positive definiteness of `M` implies positive definiteness of `Matrix.quadMatForm M Z` since
`fromRows 1 Z` has injective `mulVec`. -/
theorem PosDef.quadMatForm [Fintype n] [Fintype k] [DecidableEq n]
    {M : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hM : M.PosDef) (Z : Matrix k n ℝ) :
    (quadMatForm M Z).PosDef := by
  have hinj : Function.Injective (fromRows (1 : Matrix n n ℝ) Z).mulVec := by
    intro u v huv
    ext j
    have h := congrFun huv (Sum.inl j)
    simpa [fromRows_mulVec, one_mulVec] using h
  exact PosDef.transpose_mul_mul hM hinj

/-- Invariance of `Matrix.quadMatForm L` under column differences lying in
`ker L.toBlocks₂₂ ∩ ker L.toBlocks₁₂`. -/
theorem quadMatForm_eq_of_col_diff_ker [Fintype n] [Fintype k] [DecidableEq n]
    {L : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hL : L.IsSymm)
    {Z₁ Z₂ : Matrix k n ℝ}
    (h22 : ∀ j : n, L.toBlocks₂₂ *ᵥ (fun r ↦ Z₁ r j - Z₂ r j) = 0)
    (h12 : ∀ j : n, L.toBlocks₁₂ *ᵥ (fun r ↦ Z₁ r j - Z₂ r j) = 0) :
    quadMatForm L Z₁ = quadMatForm L Z₂ := by
  have hL21 : L.toBlocks₂₁ = L.toBlocks₁₂ᵀ := by
    ext i j; simpa [toBlocks₂₁, toBlocks₁₂] using (hL.apply (Sum.inr i) (Sum.inl j)).symm
  have hL22_symm : L.toBlocks₂₂.IsSymm := by
    ext i j; simpa [toBlocks₂₂] using hL.apply (Sum.inr i) (Sum.inr j)
  let D : Matrix k n ℝ := Z₁ - Z₂
  have hZ1 : Z₁ = Z₂ + D := by simp [D]
  have hL22_D : L.toBlocks₂₂ * D = 0 := by ext i j; exact congrFun (h22 j) i
  have hL12_D : L.toBlocks₁₂ * D = 0 := by ext i j; exact congrFun (h12 j) i
  have hDt_22 : Dᵀ * L.toBlocks₂₂ = 0 := by
    rw [← transpose_zero, ← hL22_D, transpose_mul, hL22_symm.eq]
  have hDt_21 : Dᵀ * L.toBlocks₂₁ = 0 := by
    rw [hL21, ← transpose_zero, ← hL12_D, transpose_mul]
  rw [hZ1, quadMatForm_eq_add, quadMatForm_eq_add]
  simp only [Matrix.mul_add, Matrix.add_mul, transpose_add, Matrix.mul_assoc,
    hL12_D, hL22_D, hDt_21, Matrix.mul_zero, add_zero]
  rw [← Matrix.mul_assoc Dᵀ, hDt_22, Matrix.zero_mul, add_zero]

/-- Algebraic Schur completion of `Matrix.quadMatForm N Z` when `(-N.toBlocks₂₂).PosDef`:
letting `P₂ := -N.toBlocks₂₂`, `Z_c := P₂⁻¹ * N.toBlocks₁₂ᵀ`, and
`Q := N.toBlocks₁₁ + N.toBlocks₁₂ * P₂⁻¹ * N.toBlocks₁₂ᵀ`, one has
`quadMatForm N Z = Q - (Z - Z_c)ᵀ * P₂ * (Z - Z_c)`. -/
theorem quadMatForm_eq_schur_sub [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hN : N.IsSymm) (hP₂ : (-N.toBlocks₂₂).PosDef)
    (Z : Matrix k n ℝ) :
    let P₂ := -N.toBlocks₂₂
    let Zc := P₂⁻¹ * N.toBlocks₁₂ᵀ
    let Q := N.toBlocks₁₁ + N.toBlocks₁₂ * P₂⁻¹ * N.toBlocks₁₂ᵀ
    quadMatForm N Z = Q - (Z - Zc)ᵀ * P₂ * (Z - Zc) := by
  intro P₂ Zc Q
  let _ : Invertible P₂ := hP₂.isUnit.invertible
  have h21 : N.toBlocks₂₁ = N.toBlocks₁₂ᵀ := by
    ext i j; simpa [toBlocks₂₁, toBlocks₁₂] using (hN.apply (Sum.inr i) (Sum.inl j)).symm
  have hN22 : N.toBlocks₂₂ = -P₂ := (neg_neg N.toBlocks₂₂).symm
  have hP2invSym : P₂⁻¹.IsSymm := isHermitian_iff_isSymm.mp hP₂.inv.isHermitian
  have hZcT : Zcᵀ = N.toBlocks₁₂ * P₂⁻¹ := by
    rw [transpose_mul, transpose_transpose, hP2invSym.eq]
  have h1 : Zcᵀ * P₂ * Z = N.toBlocks₁₂ * Z := by
    rw [hZcT, Matrix.mul_assoc N.toBlocks₁₂ P₂⁻¹ P₂, Matrix.inv_mul_of_invertible, Matrix.mul_one]
  have h2 : Zᵀ * P₂ * Zc = Zᵀ * N.toBlocks₁₂ᵀ := by
    dsimp [Zc]
    rw [Matrix.mul_assoc Zᵀ P₂ (P₂⁻¹ * N.toBlocks₁₂ᵀ), ← Matrix.mul_assoc P₂ P₂⁻¹ N.toBlocks₁₂ᵀ,
      Matrix.mul_inv_of_invertible, Matrix.one_mul]
  have h3 : Zcᵀ * P₂ * Zc = N.toBlocks₁₂ * P₂⁻¹ * N.toBlocks₁₂ᵀ := by
    dsimp [Zc]
    rw [hZcT, Matrix.mul_assoc N.toBlocks₁₂ P₂⁻¹ P₂, Matrix.inv_mul_of_invertible, Matrix.mul_one,
      ← Matrix.mul_assoc]
  rw [quadMatForm_eq_add, h21, hN22]
  simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg]
  rw [h1, h2, h3]
  dsimp [Q]
  abel

/-- Non-strict LMI sufficiency for `Matrix.quadMatForm`: if `M` is symmetric, `0 ≤ α`, and
`(M - α • N).PosSemidef`, then `(quadMatForm N Z).PosSemidef` implies
`(quadMatForm M Z).PosSemidef`. -/
theorem posSemidef_quadMatForm_of_sub_smul [Fintype n] [Fintype k] [DecidableEq n]
    {M N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hM : M.IsSymm) {α : ℝ} (hα : 0 ≤ α)
    (hLMI : (M - α • N).PosSemidef) {Z : Matrix k n ℝ} (hNZ : (quadMatForm N Z).PosSemidef) :
    (quadMatForm M Z).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr (hM.quadMatForm Z), fun x ↦ ?_⟩
  have h1 := hLMI.quadMatForm Z
  have hx1 := h1.dotProduct_mulVec_nonneg x
  have hx2 := hNZ.dotProduct_mulVec_nonneg x
  rw [star_trivial, quadMatForm_sub_left, quadMatForm_smul_left, sub_mulVec, smul_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hx1
  rw [star_trivial] at hx2 ⊢
  nlinarith [mul_nonneg hα hx2]

/-- Strict LMI sufficiency for `Matrix.quadMatForm`: if `M` is symmetric, `0 ≤ α`, `0 < β`, and
`(M - α • N - fromBlocks (β • 1) 0 0 0).PosSemidef`, then `(quadMatForm N Z).PosSemidef` implies
`(quadMatForm M Z).PosDef`. -/
theorem posDef_quadMatForm_of_sub_smul_sub_fromBlocks [Fintype n] [Fintype k] [DecidableEq n]
    {M N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hM : M.IsSymm)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hLMI : (M - α • N - fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0).PosSemidef)
    {Z : Matrix k n ℝ} (hNZ : (quadMatForm N Z).PosSemidef) :
    (quadMatForm M Z).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (hM.quadMatForm Z))
    fun x hx ↦ ?_
  have hnonneg := hLMI.dotProduct_mulVec_nonneg (x ⊕ᵥ (Z *ᵥ x))
  have hNnonneg : 0 ≤ x ⬝ᵥ quadMatForm N Z *ᵥ x := by
    simpa only [star_trivial] using hNZ.dotProduct_mulVec_nonneg x
  have hblock :
      (x ⊕ᵥ (Z *ᵥ x)) ⬝ᵥ fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0 *ᵥ (x ⊕ᵥ (Z *ᵥ x)) =
        β * (x ⬝ᵥ x) := by
    rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp only [smul_mulVec, one_mulVec, zero_mulVec, add_zero, dotProduct_zero,
      dotProduct_smul, smul_eq_mul]
    rfl
  have hexp :
      (x ⊕ᵥ (Z *ᵥ x)) ⬝ᵥ
          (M - α • N - fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0) *ᵥ (x ⊕ᵥ (Z *ᵥ x)) =
        x ⬝ᵥ quadMatForm M Z *ᵥ x - α * (x ⬝ᵥ quadMatForm N Z *ᵥ x) - β * (x ⬝ᵥ x) := by
    simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      ← dotProduct_quadMatForm_mulVec, hblock]
  rw [star_trivial, hexp] at hnonneg
  have hxx : 0 < x ⬝ᵥ x := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hαN : 0 ≤ α * (x ⬝ᵥ quadMatForm N Z *ᵥ x) := mul_nonneg hα hNnonneg
  have hβx : 0 < β * (x ⬝ᵥ x) := mul_pos hβ hxx
  rw [star_trivial]
  linarith

end QuadMatForm

/-! ### Vector-Level Reduction and Strict Matrix $\mathcal{S}$-Lemma -/

section MatrixSLemmaProofs

private lemma real_dotProduct_self_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma real_dotProduct_self_pos {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩

private lemma isSymm_transpose_mul_mul_real {m p : Type*} [Fintype m]
    (B : Matrix m p ℝ) {A : Matrix m m ℝ} (hA : A.IsSymm) : (Bᵀ * A * B).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]

private lemma isSymm_mul_mul_transpose_real {m p : Type*} [Fintype p]
    (B : Matrix m p ℝ) {A : Matrix p p ℝ} (hA : A.IsSymm) : (B * A * Bᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n]

private lemma neg_toBlocks₂₂_posDef_of_imp [Nonempty n]
    {M N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (hM₂₂ : (-M.toBlocks₂₂).PosDef) (hN₂₂ : N.toBlocks₂₂ ≤ 0)
    (hNker : ∀ y : k → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0)
    (hne : ∃ Z₀ : Matrix k n ℝ, (quadMatForm N Z₀).PosSemidef)
    (himp : ∀ Z : Matrix k n ℝ, (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosDef) :
    (-N.toBlocks₂₂).PosDef := by
  classical
  have hP₂_sym : (-N.toBlocks₂₂).IsSymm := by
    rw [IsSymm, transpose_neg]; congr 1
    ext i j; simpa [toBlocks₂₂] using hN.apply (Sum.inr i) (Sum.inr j)
  have hP₂_psd : (-N.toBlocks₂₂).PosSemidef := by
    simpa only [Matrix.le_iff, zero_sub] using hN₂₂
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hP₂_sym) fun y₀ hy₀ ↦ ?_
  by_contra! hle
  have hy₀_quad : y₀ ⬝ᵥ (-N.toBlocks₂₂) *ᵥ y₀ = 0 :=
    le_antisymm hle (by simpa only [star_trivial] using hP₂_psd.dotProduct_mulVec_nonneg y₀)
  have hP₂_mul_zero : (-N.toBlocks₂₂) *ᵥ y₀ = 0 :=
    hP₂_psd.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hy₀_quad)
  have hN₂₂_y₀ : N.toBlocks₂₂ *ᵥ y₀ = 0 := by
    have := congrArg Neg.neg hP₂_mul_zero
    rwa [← neg_mulVec, neg_neg, neg_zero] at this
  have hN₁₂_y₀ : N.toBlocks₁₂ *ᵥ y₀ = 0 := hNker y₀ hN₂₂_y₀
  obtain ⟨Z₀, hZ₀⟩ := hne
  let i₀ : n := Classical.arbitrary n
  let x₀ : n → ℝ := Pi.single i₀ 1
  have hx₀_ne : x₀ ≠ 0 :=
    fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [x₀] using congrFun h i₀)
  have hx₀_dot : x₀ ⬝ᵥ x₀ = 1 := by simp [x₀]
  let E : Matrix k n ℝ := Matrix.of fun i j ↦ y₀ i * x₀ j
  have hE_mul : E *ᵥ x₀ = y₀ := by
    ext i
    simp only [E, mulVec, dotProduct, Matrix.of_apply, mul_assoc]
    rw [← Finset.mul_sum, show (∑ j : n, x₀ j * x₀ j) = x₀ ⬝ᵥ x₀ from rfl, hx₀_dot, mul_one]
  have hN₁₂_E : N.toBlocks₁₂ * E = 0 := by
    ext i j
    simp only [Matrix.mul_apply, E, Matrix.of_apply, Matrix.zero_apply]
    calc ∑ r : k, N.toBlocks₁₂ i r * (y₀ r * x₀ j)
        = (∑ r : k, N.toBlocks₁₂ i r * y₀ r) * x₀ j := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = (N.toBlocks₁₂ *ᵥ y₀) i * x₀ j := rfl
      _ = 0 := by rw [hN₁₂_y₀, Pi.zero_apply, zero_mul]
  have hN₂₂_E : N.toBlocks₂₂ * E = 0 := by
    ext i j
    simp only [Matrix.mul_apply, E, Matrix.of_apply, Matrix.zero_apply]
    calc ∑ r : k, N.toBlocks₂₂ i r * (y₀ r * x₀ j)
        = (∑ r : k, N.toBlocks₂₂ i r * y₀ r) * x₀ j := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = (N.toBlocks₂₂ *ᵥ y₀) i * x₀ j := rfl
      _ = 0 := by rw [hN₂₂_y₀, Pi.zero_apply, zero_mul]
  have hN_const : ∀ t : ℝ, quadMatForm N (Z₀ + t • E) = quadMatForm N Z₀ := fun t ↦ by
    have h21 : N.toBlocks₂₁ = N.toBlocks₁₂ᵀ := by
      ext i j; simpa [toBlocks₂₁, toBlocks₁₂] using (hN.apply (Sum.inr i) (Sum.inl j)).symm
    have hET_21 : Eᵀ * N.toBlocks₂₁ = 0 := by
      rw [← transpose_transpose N.toBlocks₂₁, ← transpose_mul, h21, transpose_transpose,
        hN₁₂_E, transpose_zero]
    have hET_22 : Eᵀ * N.toBlocks₂₂ = 0 := by
      have hsym : N.toBlocks₂₂ᵀ = N.toBlocks₂₂ := by
        ext i j; simpa [toBlocks₂₂] using hN.apply (Sum.inr i) (Sum.inr j)
      rw [← hsym, ← transpose_mul, hN₂₂_E, transpose_zero]
    have hZ_E : Z₀ᵀ * N.toBlocks₂₂ * E = 0 := by rw [Matrix.mul_assoc, hN₂₂_E, Matrix.mul_zero]
    have hE_Z : Eᵀ * N.toBlocks₂₂ * Z₀ = 0 := by rw [hET_22, Matrix.zero_mul]
    have hE_E : Eᵀ * N.toBlocks₂₂ * E = 0 := by rw [hET_22, Matrix.zero_mul]
    rw [quadMatForm_eq_add, quadMatForm_eq_add]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.mul_smul, Matrix.smul_mul, hN₁₂_E, hET_21, hZ_E, hE_Z, hE_E, smul_zero, add_zero]
  have hM_pos : ∀ t : ℝ, 0 < x₀ ⬝ᵥ quadMatForm M (Z₀ + t • E) *ᵥ x₀ := fun t ↦ by
    have hZt := himp (Z₀ + t • E) (by rw [hN_const t]; exact hZ₀)
    simpa only [star_trivial] using hZt.dotProduct_mulVec_pos hx₀_ne
  have hy₀_neg : y₀ ⬝ᵥ M.toBlocks₂₂ *ᵥ y₀ < 0 := by
    have hpos := hM₂₂.dotProduct_mulVec_pos hy₀
    rw [star_trivial, neg_mulVec, dotProduct_neg] at hpos
    linarith
  have hM_quad : ∀ t : ℝ,
      x₀ ⬝ᵥ quadMatForm M (Z₀ + t • E) *ᵥ x₀ =
        (y₀ ⬝ᵥ M.toBlocks₂₂ *ᵥ y₀) * t ^ 2 +
          2 * (y₀ ⬝ᵥ (M.toBlocks₂₁ *ᵥ x₀ + M.toBlocks₂₂ *ᵥ (Z₀ *ᵥ x₀))) * t +
          x₀ ⬝ᵥ quadMatForm M Z₀ *ᵥ x₀ := fun t ↦ by
    rw [dotProduct_quadMatForm_mulVec, add_mulVec, smul_mulVec, hE_mul]
    have hsum : x₀ ⊕ᵥ (Z₀ *ᵥ x₀ + t • y₀) = (x₀ ⊕ᵥ (Z₀ *ᵥ x₀)) + t • ((0 : n → ℝ) ⊕ᵥ y₀) := by
      ext (i | j) <;> simp
    rw [hsum, mulVec_add, mulVec_smul]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      ← dotProduct_quadMatForm_mulVec]
    have hsym_m : ((0 : n → ℝ) ⊕ᵥ y₀) ⬝ᵥ M *ᵥ (x₀ ⊕ᵥ (Z₀ *ᵥ x₀)) =
        (x₀ ⊕ᵥ (Z₀ *ᵥ x₀)) ⬝ᵥ M *ᵥ ((0 : n → ℝ) ⊕ᵥ y₀) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]
    have hq2 : ((0 : n → ℝ) ⊕ᵥ y₀) ⬝ᵥ M *ᵥ ((0 : n → ℝ) ⊕ᵥ y₀) =
        y₀ ⬝ᵥ M.toBlocks₂₂ *ᵥ y₀ := by
      rw [← fromBlocks_toBlocks M, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      simp [toBlocks₂₂]
    have hq1 : ((0 : n → ℝ) ⊕ᵥ y₀) ⬝ᵥ M *ᵥ (x₀ ⊕ᵥ (Z₀ *ᵥ x₀)) =
        y₀ ⬝ᵥ (M.toBlocks₂₁ *ᵥ x₀ + M.toBlocks₂₂ *ᵥ (Z₀ *ᵥ x₀)) := by
      rw [← fromBlocks_toBlocks M, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      simp [toBlocks₂₁, toBlocks₂₂]
    rw [← hsym_m, hq2, hq1, dotProduct_add]
    ring
  let a := y₀ ⬝ᵥ M.toBlocks₂₂ *ᵥ y₀
  let b := y₀ ⬝ᵥ (M.toBlocks₂₁ *ᵥ x₀ + M.toBlocks₂₂ *ᵥ (Z₀ *ᵥ x₀))
  let c := x₀ ⬝ᵥ quadMatForm M Z₀ *ᵥ x₀
  let t : ℝ := max 1 ((2 * |b| + |c| + 1) / (-a))
  have ha_neg : a < 0 := hy₀_neg
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdiv : (2 * |b| + |c| + 1) / (-a) ≤ t := le_max_right _ _
  have hta : 2 * |b| + |c| + 1 ≤ (-a) * t := by
    have := (div_le_iff₀ (neg_pos.mpr ha_neg)).mp hdiv; linarith
  have hpoly_pos : 0 < a * t ^ 2 + 2 * b * t + c := by
    have hp := hM_pos t
    rwa [hM_quad t] at hp
  have h1 : |c| + 1 ≤ (-a) * t - 2 * |b| := by linarith
  have h2 : t * (|c| + 1) ≤ t * ((-a) * t - 2 * |b|) :=
    mul_le_mul_of_nonneg_left h1 ht_pos.le
  have h3 : 1 ≤ t * (|c| + 1) - |c| := by
    have ht1 : 1 ≤ t := le_max_left _ _
    nlinarith [abs_nonneg c]
  have hbt : b * t ≤ |b| * t := mul_le_mul_of_nonneg_right (le_abs_self b) ht_pos.le
  have hct : c ≤ |c| := le_abs_self c
  nlinarith

omit [DecidableEq n] in
private lemma cauchySchwarz_posSemidef {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (w x : n → ℝ) :
    (w ⬝ᵥ Q *ᵥ x) ^ 2 ≤ (w ⬝ᵥ Q *ᵥ w) * (x ⬝ᵥ Q *ᵥ x) := by
  have hQsym : Q.IsSymm := isHermitian_iff_isSymm.mp hQ.isHermitian
  have hsym : x ⬝ᵥ Q *ᵥ w = w ⬝ᵥ Q *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQsym.eq, dotProduct_comm]
  have hquad : ∀ t : ℝ, 0 ≤ (w ⬝ᵥ Q *ᵥ w) * t ^ 2 + 2 * (w ⬝ᵥ Q *ᵥ x) * t + x ⬝ᵥ Q *ᵥ x :=
    fun t ↦ by
      have h0 := hQ.dotProduct_mulVec_nonneg (t • w + x)
      simp only [star_trivial, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym] at h0
      linarith
  have hw0 : 0 ≤ w ⬝ᵥ Q *ᵥ w := by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg w
  rcases eq_or_lt_of_le hw0 with hweq | hwpos
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * (w ⬝ᵥ Q *ᵥ x) * t + x ⬝ᵥ Q *ᵥ x := fun t ↦ by
      simpa [← hweq] using hquad t
    have hwx0 : w ⬝ᵥ Q *ᵥ x = 0 := by
      by_contra hne
      have h0 := hlin (-(x ⬝ᵥ Q *ᵥ x + 1) / (2 * (w ⬝ᵥ Q *ᵥ x)))
      have hcancel : 2 * (w ⬝ᵥ Q *ᵥ x) * (-(x ⬝ᵥ Q *ᵥ x + 1) / (2 * (w ⬝ᵥ Q *ᵥ x))) =
          -(x ⬝ᵥ Q *ᵥ x + 1) := by
        field_simp [hne]
      linarith
    simp [← hweq, hwx0]
  · have hmin := hquad (-(w ⬝ᵥ Q *ᵥ x) / (w ⬝ᵥ Q *ᵥ w))
    have hcalc : (w ⬝ᵥ Q *ᵥ w) * (-(w ⬝ᵥ Q *ᵥ x) / (w ⬝ᵥ Q *ᵥ w)) ^ 2 +
        2 * (w ⬝ᵥ Q *ᵥ x) * (-(w ⬝ᵥ Q *ᵥ x) / (w ⬝ᵥ Q *ᵥ w)) + x ⬝ᵥ Q *ᵥ x =
        ((w ⬝ᵥ Q *ᵥ w) * (x ⬝ᵥ Q *ᵥ x) - (w ⬝ᵥ Q *ᵥ x) ^ 2) / (w ⬝ᵥ Q *ᵥ w) := by
      field_simp [hwpos.ne']
      ring
    rw [hcalc, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

private lemma exists_quadMatForm_posSemidef_mulVec_eq [DecidableEq k]
    {N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hN : N.IsSymm) (hP₂ : (-N.toBlocks₂₂).PosDef)
    (hQ : (N.toBlocks₁₁ + N.toBlocks₁₂ * (-N.toBlocks₂₂)⁻¹ * N.toBlocks₁₂ᵀ).PosSemidef)
    {x : n → ℝ} {y : k → ℝ} (hxy : 0 ≤ (x ⊕ᵥ y) ⬝ᵥ N *ᵥ (x ⊕ᵥ y)) :
    ∃ Z : Matrix k n ℝ, Z *ᵥ x = y ∧ (quadMatForm N Z).PosSemidef := by
  let P₂ := -N.toBlocks₂₂
  let Zc := P₂⁻¹ * N.toBlocks₁₂ᵀ
  let Q := N.toBlocks₁₁ + N.toBlocks₁₂ * P₂⁻¹ * N.toBlocks₁₂ᵀ
  let u := y - Zc *ᵥ x
  have hquad_decomp :
      (x ⊕ᵥ y) ⬝ᵥ N *ᵥ (x ⊕ᵥ y) = x ⬝ᵥ Q *ᵥ x - u ⬝ᵥ P₂ *ᵥ u := by
    have hP₂_sym : P₂.IsSymm := isHermitian_iff_isSymm.mp hP₂.isHermitian
    have h21 : N.toBlocks₂₁ = N.toBlocks₁₂ᵀ := by
      ext i j; simpa [toBlocks₂₁, toBlocks₁₂] using (hN.apply (Sum.inr i) (Sum.inl j)).symm
    have h1 : (x ⊕ᵥ y) ⬝ᵥ N *ᵥ (x ⊕ᵥ y) =
        x ⬝ᵥ N.toBlocks₁₁ *ᵥ x + 2 * (x ⬝ᵥ N.toBlocks₁₂ *ᵥ y) - y ⬝ᵥ P₂ *ᵥ y := by
      conv_lhs => rw [← fromBlocks_toBlocks N]
      rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      have hcross : y ⬝ᵥ N.toBlocks₂₁ *ᵥ x = x ⬝ᵥ N.toBlocks₁₂ *ᵥ y := by
        rw [h21, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
      have hneg22 : N.toBlocks₂₂ *ᵥ y = -(P₂ *ᵥ y) := by
        dsimp [P₂]; rw [neg_mulVec, neg_neg]
      change x ⬝ᵥ (N.toBlocks₁₁ *ᵥ x + N.toBlocks₁₂ *ᵥ y) +
          y ⬝ᵥ (N.toBlocks₂₁ *ᵥ x + N.toBlocks₂₂ *ᵥ y) = _
      simp only [dotProduct_add, hneg22, dotProduct_neg, hcross]
      ring
    have h2 : u ⬝ᵥ P₂ *ᵥ u =
        y ⬝ᵥ P₂ *ᵥ y - 2 * (x ⬝ᵥ N.toBlocks₁₂ *ᵥ y) +
          x ⬝ᵥ (N.toBlocks₁₂ * P₂⁻¹ * N.toBlocks₁₂ᵀ) *ᵥ x := by
      let _ : Invertible P₂ := hP₂.isUnit.invertible
      have hP₂_Zc : P₂ *ᵥ (Zc *ᵥ x) = N.toBlocks₁₂ᵀ *ᵥ x := by
        rw [mulVec_mulVec]; dsimp [Zc]
        rw [← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul]
      have hZcT_N₁₂ : (Zc *ᵥ x) ⬝ᵥ P₂ *ᵥ y = x ⬝ᵥ N.toBlocks₁₂ *ᵥ y := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hP₂_sym.eq, hP₂_Zc, mulVec_transpose,
          ← dotProduct_mulVec]
      have hZc_self : (Zc *ᵥ x) ⬝ᵥ P₂ *ᵥ (Zc *ᵥ x) =
          x ⬝ᵥ (N.toBlocks₁₂ * P₂⁻¹ * N.toBlocks₁₂ᵀ) *ᵥ x := by
        rw [hP₂_Zc, dotProduct_comm, mulVec_transpose, ← dotProduct_mulVec]
        dsimp [Zc]
        rw [mulVec_mulVec x N.toBlocks₁₂ (P₂⁻¹ * N.toBlocks₁₂ᵀ), ← Matrix.mul_assoc]
      dsimp [u]
      simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, hZcT_N₁₂, hZc_self]
      have hsym_uy : y ⬝ᵥ P₂ *ᵥ (Zc *ᵥ x) = (Zc *ᵥ x) ⬝ᵥ P₂ *ᵥ y := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hP₂_sym.eq, dotProduct_comm]
      rw [hsym_uy, hZcT_N₁₂]
      ring
    rw [h1, h2]
    dsimp [Q]
    simp only [add_mulVec, dotProduct_add]
    ring
  rw [hquad_decomp] at hxy
  have hu_le : u ⬝ᵥ P₂ *ᵥ u ≤ x ⬝ᵥ Q *ᵥ x := by linarith
  have hQnn : 0 ≤ x ⬝ᵥ Q *ᵥ x := by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg x
  rcases eq_or_lt_of_le hQnn with hQ0 | hQpos
  · have hu0 : u = 0 := by
      by_contra hune
      have := hP₂.dotProduct_mulVec_pos hune
      rw [star_trivial] at this
      linarith
    refine ⟨Zc, ?_, ?_⟩
    · dsimp [u] at hu0; exact (sub_eq_zero.mp hu0).symm
    · rw [quadMatForm_eq_schur_sub hN hP₂ Zc, sub_self, transpose_zero, Matrix.zero_mul,
        Matrix.zero_mul, sub_zero]
      exact hQ
  · let c : ℝ := x ⬝ᵥ Q *ᵥ x
    let Δ : Matrix k n ℝ := Matrix.of fun i j ↦ u i * (Q *ᵥ x) j / c
    refine ⟨Zc + Δ, ?_, ?_⟩
    · ext i
      rw [add_mulVec, Pi.add_apply]
      have hΔx : (Δ *ᵥ x) i = u i := by
        change ∑ j : n, (u i * (Q *ᵥ x) j / c) * x j = u i
        have hsum : (∑ j : n, (u i * (Q *ᵥ x) j / c) * x j) =
            u i * (∑ j : n, (Q *ᵥ x) j * x j) / c := by
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        have hdot : (∑ j : n, (Q *ᵥ x) j * x j) = c := by
          dsimp [c]; rw [dotProduct_comm]; rfl
        rw [hsum, hdot, mul_div_cancel_right₀ _ hQpos.ne']
      rw [hΔx]
      dsimp [u]; ring
    · rw [quadMatForm_eq_schur_sub hN hP₂ (Zc + Δ), add_sub_cancel_left]
      have hSymm : (Q - Δᵀ * P₂ * Δ).IsSymm :=
        (isHermitian_iff_isSymm.mp hQ.isHermitian).sub
          (isSymm_transpose_mul_mul_real Δ (isHermitian_iff_isSymm.mp hP₂.isHermitian))
      refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hSymm) fun w ↦ ?_
      rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg]
      have hΔw : Δ *ᵥ w = ((w ⬝ᵥ Q *ᵥ x) / c) • u := by
        ext i
        change ∑ j : n, (u i * (Q *ᵥ x) j / c) * w j = ((w ⬝ᵥ Q *ᵥ x) / c) * u i
        have hsum : (∑ j : n, (u i * (Q *ᵥ x) j / c) * w j) =
            (∑ j : n, w j * (Q *ᵥ x) j) / c * u i := by
          rw [Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        have hdot : (∑ j : n, w j * (Q *ᵥ x) j) = w ⬝ᵥ Q *ᵥ x := rfl
        rw [hsum, hdot]
      have hquad_Δ : w ⬝ᵥ (Δᵀ * P₂ * Δ) *ᵥ w = ((w ⬝ᵥ Q *ᵥ x) / c) ^ 2 * (u ⬝ᵥ P₂ *ᵥ u) := by
        rw [Matrix.mul_assoc Δᵀ P₂ Δ, ← mulVec_mulVec w Δᵀ (P₂ * Δ), ← mulVec_mulVec w P₂ Δ,
          dotProduct_mulVec, vecMul_transpose, hΔw, mulVec_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul]
        ring
      rw [hquad_Δ]
      have hcs := cauchySchwarz_posSemidef hQ w x
      calc ((w ⬝ᵥ Q *ᵥ x) / c) ^ 2 * (u ⬝ᵥ P₂ *ᵥ u)
          ≤ ((w ⬝ᵥ Q *ᵥ x) / c) ^ 2 * c :=
            mul_le_mul_of_nonneg_left hu_le (sq_nonneg _)
        _ = (w ⬝ᵥ Q *ᵥ x) ^ 2 / c := by
            rw [div_pow, div_mul_eq_mul_div, sq c, mul_div_mul_right _ _ hQpos.ne']
        _ ≤ ((w ⬝ᵥ Q *ᵥ w) * c) / c := div_le_div_of_nonneg_right hcs hQpos.le
        _ = w ⬝ᵥ Q *ᵥ w := mul_div_cancel_right₀ _ hQpos.ne'

private lemma vector_imp_of_matrix_imp [DecidableEq k]
    {M N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hN : N.IsSymm) (hP₂ : (-N.toBlocks₂₂).PosDef)
    (hQ : (N.toBlocks₁₁ + N.toBlocks₁₂ * (-N.toBlocks₂₂)⁻¹ * N.toBlocks₁₂ᵀ).PosSemidef)
    (himp : ∀ Z : Matrix k n ℝ, (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosDef)
    {x : n → ℝ} {y : k → ℝ} (hxy_ne : x ⊕ᵥ y ≠ 0)
    (hxy : 0 ≤ (x ⊕ᵥ y) ⬝ᵥ N *ᵥ (x ⊕ᵥ y)) :
    0 < (x ⊕ᵥ y) ⬝ᵥ M *ᵥ (x ⊕ᵥ y) := by
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := fun hy0 ↦ hxy_ne (by subst hy0; ext (i | j) <;> simp)
    have h0 : (0 ⊕ᵥ y) ⬝ᵥ N *ᵥ (0 ⊕ᵥ y) = -(y ⬝ᵥ (-N.toBlocks₂₂) *ᵥ y) := by
      conv_lhs => rw [← fromBlocks_toBlocks N]
      rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      change 0 ⬝ᵥ (N.toBlocks₁₁ *ᵥ 0 + N.toBlocks₁₂ *ᵥ y) +
          y ⬝ᵥ (N.toBlocks₂₁ *ᵥ 0 + N.toBlocks₂₂ *ᵥ y) = _
      simp only [mulVec_zero, zero_add, zero_dotProduct, neg_mulVec, dotProduct_neg, neg_neg]
    have hpos := hP₂.dotProduct_mulVec_pos hy
    rw [star_trivial] at hpos
    rw [h0] at hxy
    linarith
  · obtain ⟨Z, rfl, hNZ⟩ := exists_quadMatForm_posSemidef_mulVec_eq hN hP₂ hQ hxy
    rw [← dotProduct_quadMatForm_mulVec]
    simpa only [star_trivial] using (himp Z hNZ).dotProduct_mulVec_pos hx

private lemma exists_sLemma_lmi_of_vector_imp_slater [DecidableEq k]
    {M N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (hP₂ : (-N.toBlocks₂₂).PosDef)
    (hQ : (N.toBlocks₁₁ + N.toBlocks₁₂ * (-N.toBlocks₂₂)⁻¹ * N.toBlocks₁₂ᵀ).PosSemidef)
    (hvec_slater : ∃ z₀ : n ⊕ k → ℝ, 0 < z₀ ⬝ᵥ N *ᵥ z₀)
    (himp : ∀ Z : Matrix k n ℝ, (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosDef) :
    ∃ α ≥ (0 : ℝ), ∃ β > (0 : ℝ),
      (M - α • N - fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0).PosSemidef := by
  let S : Set (EuclideanSpace ℝ (n ⊕ k)) :=
    Metric.sphere (0 : EuclideanSpace ℝ (n ⊕ k)) 1 ∩ {z | 0 ≤ z.ofLp ⬝ᵥ N *ᵥ z.ofLp}
  have hS_closed : IsClosed S := by
    refine (isCompact_sphere (0 : EuclideanSpace ℝ (n ⊕ k)) 1).isClosed.inter
      (isClosed_le continuous_const ?_)
    have hcont : Continuous fun z : EuclideanSpace ℝ (n ⊕ k) ↦ z.ofLp ⬝ᵥ N *ᵥ z.ofLp := by
      fun_prop
    exact hcont
  have hS_compact : IsCompact S :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (n ⊕ k)) 1).of_isClosed_subset
      hS_closed Set.inter_subset_left
  obtain ⟨z₀, hz₀⟩ := hvec_slater
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by simp [h0] at hz₀
  let u₀ : EuclideanSpace ℝ (n ⊕ k) := ‖WithLp.toLp 2 z₀‖⁻¹ • WithLp.toLp 2 z₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hpos : 0 < ‖(WithLp.toLp 2 z₀ : EuclideanSpace ℝ (n ⊕ k))‖ :=
      norm_pos_iff.mpr (by simpa [WithLp.toLp_eq_zero] using hz₀_ne)
    simp [u₀, norm_smul, inv_mul_cancel₀ hpos.ne']
  have hu₀_mem : u₀ ∈ S := by
    refine ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hu₀_norm, ?_⟩
    change 0 ≤ u₀.ofLp ⬝ᵥ N *ᵥ u₀.ofLp
    have hscale : u₀.ofLp = ‖(WithLp.toLp 2 z₀ : EuclideanSpace ℝ (n ⊕ k))‖⁻¹ • z₀ := rfl
    rw [hscale, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hz₀.le)
  have hM_cont : ContinuousOn (fun z : EuclideanSpace ℝ (n ⊕ k) ↦ z.ofLp ⬝ᵥ M *ᵥ z.ofLp) S := by
    have hcont : Continuous fun z : EuclideanSpace ℝ (n ⊕ k) ↦ z.ofLp ⬝ᵥ M *ᵥ z.ofLp := by
      fun_prop
    exact hcont.continuousOn
  obtain ⟨zmin, hzmin_mem, hzmin_le⟩ := hS_compact.exists_isMinOn ⟨u₀, hu₀_mem⟩ hM_cont
  let ε : ℝ := zmin.ofLp ⬝ᵥ M *ᵥ zmin.ofLp
  have hzmin_ne : zmin.ofLp ≠ 0 := by
    have hnorm : ‖zmin‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hzmin_mem.1
    intro h0
    have : zmin = 0 := WithLp.ofLp_injective 2 h0
    rw [this, norm_zero] at hnorm
    norm_num at hnorm
  have hε_pos : 0 < ε := by
    have hdecomp : zmin.ofLp = (zmin.ofLp ∘ Sum.inl) ⊕ᵥ (zmin.ofLp ∘ Sum.inr) := by
      ext (i | j) <;> rfl
    have hxy_ne : (zmin.ofLp ∘ Sum.inl) ⊕ᵥ (zmin.ofLp ∘ Sum.inr) ≠ 0 := by
      rwa [← hdecomp]
    have hxy_N : 0 ≤ ((zmin.ofLp ∘ Sum.inl) ⊕ᵥ (zmin.ofLp ∘ Sum.inr)) ⬝ᵥ N *ᵥ
        ((zmin.ofLp ∘ Sum.inl) ⊕ᵥ (zmin.ofLp ∘ Sum.inr)) := by
      have hz2 : 0 ≤ zmin.ofLp ⬝ᵥ N *ᵥ zmin.ofLp := hzmin_mem.2
      rwa [← hdecomp]
    have hpos := vector_imp_of_matrix_imp hN hP₂ hQ himp hxy_ne hxy_N
    simpa only [← hdecomp] using hpos
  let A : Matrix (n ⊕ k) (n ⊕ k) ℝ := -(M - fromBlocks (ε • (1 : Matrix n n ℝ)) 0 0 0)
  let B : Matrix (n ⊕ k) (n ⊕ k) ℝ := -N
  have hA_sym : A.IsSymm := by
    refine (hM.sub ?_).neg
    rw [IsSymm, fromBlocks_transpose, transpose_zero, transpose_smul, transpose_one]
    rfl
  have hB_sym : B.IsSymm := hN.neg
  have hSlater_B : ∃ w₀ : n ⊕ k → ℝ, w₀ ⬝ᵥ B *ᵥ w₀ < 0 :=
    ⟨z₀, by simpa [B, neg_mulVec, dotProduct_neg] using hz₀⟩
  have hvec_imp : ∀ z : n ⊕ k → ℝ, z ⬝ᵥ B *ᵥ z ≤ 0 → z ⬝ᵥ A *ᵥ z ≤ 0 := fun z hz ↦ by
    have hzN : 0 ≤ z ⬝ᵥ N *ᵥ z := by
      simpa [B, neg_mulVec, dotProduct_neg, neg_nonpos] using hz
    by_cases hz0 : z = 0
    · simp [hz0]
    · let zL : EuclideanSpace ℝ (n ⊕ k) := WithLp.toLp 2 z
      have hzL_pos : 0 < ‖zL‖ := norm_pos_iff.mpr (by simpa [zL, WithLp.toLp_eq_zero] using hz0)
      let u : EuclideanSpace ℝ (n ⊕ k) := ‖zL‖⁻¹ • zL
      have hu_mem : u ∈ S := by
        refine ⟨by simp [u, norm_smul, inv_mul_cancel₀ hzL_pos.ne'], ?_⟩
        change 0 ≤ u.ofLp ⬝ᵥ N *ᵥ u.ofLp
        have hsc : u.ofLp = ‖zL‖⁻¹ • z := rfl
        rw [hsc, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr hzL_pos.le) (mul_nonneg (inv_nonneg.mpr hzL_pos.le) hzN)
      have hmin_u : ε ≤ u.ofLp ⬝ᵥ M *ᵥ u.ofLp := hzmin_le hu_mem
      have hsc : u.ofLp = ‖zL‖⁻¹ • z := rfl
      rw [hsc, mulVec_smul, dotProduct_smul, smul_dotProduct] at hmin_u
      simp only [smul_eq_mul] at hmin_u
      have hnorm_sq : ‖zL‖ ^ 2 = z ⬝ᵥ z := by
        rw [EuclideanSpace.norm_sq_eq]; simp [zL, dotProduct, Real.norm_eq_abs, sq]
      have hMz_ge : ε * (z ⬝ᵥ z) ≤ z ⬝ᵥ M *ᵥ z := by
        have hmul := mul_le_mul_of_nonneg_left hmin_u (sq_nonneg ‖zL‖)
        have hcancel : ‖zL‖ ^ 2 * (‖zL‖⁻¹ * (‖zL‖⁻¹ * (z ⬝ᵥ M *ᵥ z))) = z ⬝ᵥ M *ᵥ z := by
          field_simp [hzL_pos.ne']
        rw [hcancel, hnorm_sq] at hmul
        linarith
      have hx_le : (z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl) ≤ z ⬝ᵥ z := by
        simp only [dotProduct, Fintype.sum_sum_type, Function.comp_apply]
        linarith [Finset.sum_nonneg (s := Finset.univ)
          (f := fun j : k ↦ z (Sum.inr j) * z (Sum.inr j))
          fun j _ ↦ mul_self_nonneg (z (Sum.inr j))]
      have hblock_z :
          z ⬝ᵥ fromBlocks (ε • (1 : Matrix n n ℝ)) 0 0 0 *ᵥ z =
            ε * ((z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl)) := by
        have hz_eq : z = (z ∘ Sum.inl) ⊕ᵥ (z ∘ Sum.inr) := by ext (i | j) <;> rfl
        conv_lhs => rw [hz_eq]
        rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
        simp [smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hAz : z ⬝ᵥ A *ᵥ z =
          -(z ⬝ᵥ M *ᵥ z - ε * ((z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl))) := by
        dsimp [A]
        rw [neg_mulVec, dotProduct_neg, sub_mulVec, dotProduct_sub, hblock_z]
      rw [hAz, neg_nonpos]
      linarith [mul_le_mul_of_nonneg_left hx_le hε_pos.le]
  obtain ⟨α, hα, hLMI⟩ := (sLemma_homog_iff hA_sym hB_sym hSlater_B).mp hvec_imp
  refine ⟨α, hα, ε, hε_pos, ?_⟩
  rw [Matrix.le_iff, zero_sub] at hLMI
  have heq : -(A - α • B) = M - α • N - fromBlocks (ε • (1 : Matrix n n ℝ)) 0 0 0 := by
    dsimp [A, B]; simp only [neg_sub, smul_neg, sub_neg_eq_add]; abel
  rwa [← heq]

private lemma exists_sLemma_lmi_of_Q_eq_zero [DecidableEq k] [Nonempty n]
    {M N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (hP₂ : (-N.toBlocks₂₂).PosDef)
    (hQ0 : N.toBlocks₁₁ + N.toBlocks₁₂ * (-N.toBlocks₂₂)⁻¹ * N.toBlocks₁₂ᵀ = 0)
    (himp : ∀ Z : Matrix k n ℝ, (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosDef) :
    ∃ α ≥ (0 : ℝ), ∃ β > (0 : ℝ),
      (M - α • N - fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0).PosSemidef := by
  let P₂ := -N.toBlocks₂₂
  let Zc := P₂⁻¹ * N.toBlocks₁₂ᵀ
  have hNZc : (quadMatForm N Zc).PosSemidef := by
    rw [quadMatForm_eq_schur_sub hN hP₂ Zc, sub_self, transpose_zero, Matrix.zero_mul,
      Matrix.zero_mul, sub_zero]
    change (N.toBlocks₁₁ + N.toBlocks₁₂ * P₂⁻¹ * N.toBlocks₁₂ᵀ).PosSemidef
    rw [hQ0]
    exact PosSemidef.zero
  have hMZc : (quadMatForm M Zc).PosDef := himp Zc hNZc
  let S : Matrix (n ⊕ k) (n ⊕ k) ℝ := fromBlocks 1 0 Zc 1
  let Sinv : Matrix (n ⊕ k) (n ⊕ k) ℝ := fromBlocks 1 0 (-Zc) 1
  have hSSinv : S * Sinv = 1 := by
    dsimp [S, Sinv]
    rw [fromBlocks_multiply, ← fromBlocks_one]
    simp
  let M' := Sᵀ * M * S
  have hM'_sym : M'.IsSymm := isSymm_transpose_mul_mul_real S hM
  have hM'11 : M'.toBlocks₁₁ = quadMatForm M Zc := by
    dsimp [M', S]
    conv_lhs => arg 1; arg 1; arg 2; rw [← fromBlocks_toBlocks M]
    rw [fromBlocks_transpose, transpose_one, transpose_zero, fromBlocks_multiply,
      fromBlocks_multiply, quadMatForm_eq_add]
    simp only [toBlocks_fromBlocks₁₁, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
      Matrix.zero_mul, zero_add, Matrix.add_mul]
    abel
  have hN_conj : Sᵀ * N * S = fromBlocks 0 0 0 (-P₂) := by
    let _ : Invertible P₂ := hP₂.isUnit.invertible
    have h21 : N.toBlocks₂₁ = N.toBlocks₁₂ᵀ := by
      ext i j; simpa [toBlocks₂₁, toBlocks₁₂] using (hN.apply (Sum.inr i) (Sum.inl j)).symm
    have hZcT : Zcᵀ = N.toBlocks₁₂ * P₂⁻¹ := by
      rw [transpose_mul, transpose_transpose, (isHermitian_iff_isSymm.mp hP₂.inv.isHermitian).eq]
    have hP₂Zc : P₂ * Zc = N.toBlocks₁₂ᵀ := by
      dsimp [Zc]; rw [← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul]
    have hZcTP₂ : Zcᵀ * P₂ = N.toBlocks₁₂ := by
      rw [hZcT, Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
    have h11 :
        N.toBlocks₁₁ + Zcᵀ * N.toBlocks₂₁ + (N.toBlocks₁₂ + Zcᵀ * N.toBlocks₂₂) * Zc = 0 := by
      have hN22 : N.toBlocks₂₂ = -P₂ := (neg_neg N.toBlocks₂₂).symm
      rw [h21, hN22, Matrix.mul_neg, hZcTP₂, add_neg_cancel, Matrix.zero_mul, add_zero, hZcT]
      exact hQ0
    have h12 : N.toBlocks₁₂ + Zcᵀ * N.toBlocks₂₂ = 0 := by
      have hN22 : N.toBlocks₂₂ = -P₂ := (neg_neg N.toBlocks₂₂).symm
      rw [hN22, Matrix.mul_neg, hZcTP₂, add_neg_cancel]
    have h21' : N.toBlocks₂₁ + N.toBlocks₂₂ * Zc = 0 := by
      have hN22 : N.toBlocks₂₂ = -P₂ := (neg_neg N.toBlocks₂₂).symm
      rw [h21, hN22, Matrix.neg_mul, hP₂Zc, add_neg_cancel]
    dsimp [S]
    conv_lhs =>
      arg 1; arg 2; rw [← fromBlocks_toBlocks N]
    rw [fromBlocks_transpose, transpose_one, transpose_zero, fromBlocks_multiply,
      fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, zero_add,
      transpose_one]
    rw [h11, h12, h21']
    have hN22 : N.toBlocks₂₂ = -P₂ := (neg_neg N.toBlocks₂₂).symm
    rw [hN22]
  have hB_conj : Sᵀ * fromBlocks (1 : Matrix n n ℝ) 0 0 0 * S = fromBlocks 1 0 0 0 := by
    dsimp [S]
    rw [fromBlocks_transpose, transpose_one, transpose_zero, fromBlocks_multiply,
      fromBlocks_multiply]
    simp
  have hM'11_pos : M'.toBlocks₁₁.PosDef := hM'11 ▸ hMZc
  let β : ℝ := hM'11_pos.isHermitian.minEigenvalue / 2
  have hβ_pos : 0 < β := half_pos hM'11_pos.minEigenvalue_pos
  have hA₁₁_pos : (M'.toBlocks₁₁ - β • (1 : Matrix n n ℝ)).PosDef := by
    have hsym : (M'.toBlocks₁₁ - β • (1 : Matrix n n ℝ)).IsSymm :=
      (isHermitian_iff_isSymm.mp hM'11_pos.isHermitian).sub (isSymm_one.smul β)
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsym) fun x hx ↦ ?_
    have hmin := hM'11_pos.isHermitian.minEigenvalue_mul_dotProduct_le x
    have hxx : 0 < x ⬝ᵥ x := real_dotProduct_self_pos hx
    have hmin_pos : 0 < hM'11_pos.isHermitian.minEigenvalue := hM'11_pos.minEigenvalue_pos
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    dsimp [β]
    nlinarith
  have hM'21 : M'.toBlocks₂₁ = M'.toBlocks₁₂ᵀ := by
    ext i j; simpa [toBlocks₂₁, toBlocks₁₂] using (hM'_sym.apply (Sum.inr i) (Sum.inl j)).symm
  let R : Matrix k k ℝ :=
    -(M'.toBlocks₂₂ - M'.toBlocks₁₂ᵀ * (M'.toBlocks₁₁ - β • (1 : Matrix n n ℝ))⁻¹ * M'.toBlocks₁₂)
  have hR_sym : R.IsSymm := by
    have hM'22_sym : M'.toBlocks₂₂.IsSymm := by
      ext i j; simpa [toBlocks₂₂] using hM'_sym.apply (Sum.inr i) (Sum.inr j)
    have hquad_sym :
        (M'.toBlocks₁₂ᵀ * (M'.toBlocks₁₁ - β • (1 : Matrix n n ℝ))⁻¹ * M'.toBlocks₁₂).IsSymm :=
      isSymm_transpose_mul_mul_real M'.toBlocks₁₂
        (isHermitian_iff_isSymm.mp hA₁₁_pos.inv.isHermitian)
    exact (hM'22_sym.sub hquad_sym).neg
  have hex_α : ∃ α ≥ (0 : ℝ),
      (M'.toBlocks₂₂ + α • P₂ -
        M'.toBlocks₁₂ᵀ * (M'.toBlocks₁₁ - β • (1 : Matrix n n ℝ))⁻¹ *
          M'.toBlocks₁₂).PosSemidef := by
    by_cases hk : Nonempty k
    · let hRH : R.IsHermitian := isHermitian_iff_isSymm.mpr hR_sym
      let α : ℝ := max 0 (hRH.maxEigenvalue / hP₂.isHermitian.minEigenvalue)
      refine ⟨α, le_max_left _ _, ?_⟩
      have hP₂_sym : P₂.IsSymm := isHermitian_iff_isSymm.mp hP₂.isHermitian
      have hsym : (M'.toBlocks₂₂ + α • P₂ -
          M'.toBlocks₁₂ᵀ * (M'.toBlocks₁₁ - β • (1 : Matrix n n ℝ))⁻¹ * M'.toBlocks₁₂).IsSymm := by
        have hEq : M'.toBlocks₂₂ + α • P₂ -
            M'.toBlocks₁₂ᵀ * (M'.toBlocks₁₁ - β • (1 : Matrix n n ℝ))⁻¹ * M'.toBlocks₁₂ =
            α • P₂ - R := by dsimp [R]; abel
        rw [hEq]
        exact (hP₂_sym.smul α).sub hR_sym
      refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsym) fun y ↦ ?_
      have hEq : M'.toBlocks₂₂ + α • P₂ -
          M'.toBlocks₁₂ᵀ * (M'.toBlocks₁₁ - β • (1 : Matrix n n ℝ))⁻¹ * M'.toBlocks₁₂ =
          α • P₂ - R := by dsimp [R]; abel
      rw [star_trivial, hEq, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have h1 := hP₂.isHermitian.minEigenvalue_mul_dotProduct_le y
      have h2 := hRH.dotProduct_le_maxEigenvalue_mul y
      have hα_div : hRH.maxEigenvalue / hP₂.isHermitian.minEigenvalue ≤ α :=
        le_max_right _ _
      have hα_mul : hRH.maxEigenvalue ≤ α * hP₂.isHermitian.minEigenvalue :=
        (div_le_iff₀ hP₂.minEigenvalue_pos).mp hα_div
      have hyy : 0 ≤ y ⬝ᵥ y := real_dotProduct_self_nonneg y
      have hα0 : 0 ≤ α := le_max_left _ _
      nlinarith
    · have : IsEmpty k := not_nonempty_iff.mp hk
      refine ⟨0, le_rfl, PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y ↦ ?_⟩
      · rw [isHermitian_iff_isSymm]; ext i; exact isEmptyElim i
      · rw [Subsingleton.elim y 0]; simp
  obtain ⟨α, hα, hschur⟩ := hex_α
  have hconj_psd :
      (Sᵀ * (M - α • N - fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0) * S).PosSemidef := by
    have hB_smul : Sᵀ * fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0 * S =
        fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0 := by
      have hfac :
          (fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0 : Matrix (n ⊕ k) (n ⊕ k) ℝ) =
            β • (fromBlocks (1 : Matrix n n ℝ) 0 0 0 : Matrix (n ⊕ k) (n ⊕ k) ℝ) := by
        ext (i | i) (j | j) <;> simp
      rw [hfac, Matrix.mul_smul, Matrix.smul_mul, hB_conj]
    have hstep : Sᵀ * (M - α • N - fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0) * S =
        fromBlocks (M'.toBlocks₁₁ - β • (1 : Matrix n n ℝ)) M'.toBlocks₁₂
          M'.toBlocks₁₂ᴴ (M'.toBlocks₂₂ + α • P₂) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, hN_conj, hB_smul]
      change M' - α • fromBlocks 0 0 0 (-P₂) - fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0 = _
      conv_lhs => arg 1; arg 1; rw [← fromBlocks_toBlocks M', hM'21]
      ext (i | i) (j | j) <;> simp [sub_eq_add_neg]
    rw [hstep]
    let _ : Invertible (M'.toBlocks₁₁ - β • (1 : Matrix n n ℝ)) := hA₁₁_pos.isUnit.invertible
    rw [hA₁₁_pos.fromBlocks₁₁ M'.toBlocks₁₂ (M'.toBlocks₂₂ + α • P₂)]
    rwa [conjTranspose_eq_transpose_of_trivial]
  have hfinal : M - α • N - fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0 =
      Sinvᴴ * (Sᵀ * (M - α • N - fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0) * S) * Sinv := by
    rw [conjTranspose_eq_transpose_of_trivial]
    have hSinvT : Sinvᵀ * Sᵀ = 1 := by rw [← transpose_mul, hSSinv, transpose_one]
    calc M - α • N - fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0
        = 1 * (M - α • N - fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0) * 1 := by
          rw [Matrix.one_mul, Matrix.mul_one]
      _ = (Sinvᵀ * Sᵀ) * (M - α • N - fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0) * (S * Sinv) := by
          rw [hSinvT, hSSinv]
      _ = Sinvᵀ * (Sᵀ * (M - α • N - fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0) * S) * Sinv := by
          simp only [Matrix.mul_assoc]
  refine ⟨α, hα, β, hβ_pos, ?_⟩
  rw [hfinal]
  exact hconj_psd.conjTranspose_mul_mul_same Sinv

/-- **Strict Matrix $\mathcal{S}$-Lemma (with Slater condition)**:
for real symmetric matrices `M, N : Matrix (n ⊕ k) (n ⊕ k) ℝ` with `[Nonempty n]`,
`(-N.toBlocks₂₂).PosDef`, and Slater strict feasibility `∃ Z₀, (quadMatForm N Z₀).PosDef`, the
quadratic matrix implication `∀ Z, (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosDef` holds
if and only if there exist scalars `α ≥ 0` and `β > 0` such that
`(M - α • N - fromBlocks (β • 1) 0 0 0).PosSemidef`. -/
theorem sLemma_matrix_slater_iff [Nonempty n]
    {M N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (hN₂₂ : (-N.toBlocks₂₂).PosDef)
    (hSlater : ∃ Z₀ : Matrix k n ℝ, (quadMatForm N Z₀).PosDef) :
    (∀ Z : Matrix k n ℝ, (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosDef) ↔
      ∃ α ≥ (0 : ℝ), ∃ β > (0 : ℝ),
        (M - α • N - fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0).PosSemidef := by
  classical
  refine ⟨fun himp ↦ ?_, fun ⟨α, hα, β, hβ, hLMI⟩ Z hNZ ↦
    posDef_quadMatForm_of_sub_smul_sub_fromBlocks hM hα hβ hLMI hNZ⟩
  obtain ⟨Z₀, hZ₀⟩ := hSlater
  let P₂ := -N.toBlocks₂₂
  let Zc := P₂⁻¹ * N.toBlocks₁₂ᵀ
  let Q := N.toBlocks₁₁ + N.toBlocks₁₂ * P₂⁻¹ * N.toBlocks₁₂ᵀ
  have hQ_pos : Q.PosDef := by
    have hsym : Q.IsSymm := by
      have hN11 : N.toBlocks₁₁.IsSymm := by
        ext i j; simpa [toBlocks₁₁] using hN.apply (Sum.inl i) (Sum.inl j)
      exact hN11.add (isSymm_mul_mul_transpose_real N.toBlocks₁₂
        (isHermitian_iff_isSymm.mp hN₂₂.inv.isHermitian))
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsym) fun x hx ↦ ?_
    have h1 := hZ₀.dotProduct_mulVec_pos hx
    rw [star_trivial, quadMatForm_eq_schur_sub hN hN₂₂ Z₀, sub_mulVec, dotProduct_sub] at h1
    have h2 : 0 ≤ x ⬝ᵥ ((Z₀ - Zc)ᵀ * P₂ * (Z₀ - Zc)) *ᵥ x := by
      have hpsd : ((Z₀ - Zc)ᵀ * P₂ * (Z₀ - Zc)).PosSemidef :=
        hN₂₂.posSemidef.conjTranspose_mul_mul_same (Z₀ - Zc)
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg x
    change 0 < x ⬝ᵥ Q *ᵥ x
    dsimp [Q, P₂]
    dsimp [P₂, Zc] at h2
    linarith
  let x₀ : n → ℝ := Pi.single (Classical.arbitrary n) 1
  have hx₀_ne : x₀ ≠ 0 :=
    fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [x₀] using congrFun h (Classical.arbitrary n))
  have hvec_slater : ∃ z₀ : n ⊕ k → ℝ, 0 < z₀ ⬝ᵥ N *ᵥ z₀ := by
    refine ⟨x₀ ⊕ᵥ (Z₀ *ᵥ x₀), ?_⟩
    rw [← dotProduct_quadMatForm_mulVec]
    simpa only [star_trivial] using hZ₀.dotProduct_mulVec_pos hx₀_ne
  exact exists_sLemma_lmi_of_vector_imp_slater hM hN hN₂₂ hQ_pos.posSemidef hvec_slater himp

/-- **Strict Matrix $\mathcal{S}$-Lemma (without Slater condition)**:
for real symmetric matrices `M, N : Matrix (n ⊕ k) (n ⊕ k) ℝ` with `[Nonempty n]`,
`(-M.toBlocks₂₂).PosDef`, `N.toBlocks₂₂ ≤ 0`, `∀ y, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0`,
and nonemptiness `∃ Z₀, (quadMatForm N Z₀).PosSemidef`, the quadratic matrix implication
`∀ Z, (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosDef` holds if and only if there exist
`α ≥ 0` and `β > 0` such that `(M - α • N - fromBlocks (β • 1) 0 0 0).PosSemidef`. -/
theorem sLemma_matrix_iff [Nonempty n]
    {M N : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (hM₂₂ : (-M.toBlocks₂₂).PosDef) (hN₂₂ : N.toBlocks₂₂ ≤ 0)
    (hNker : ∀ y : k → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0)
    (hne : ∃ Z₀ : Matrix k n ℝ, (quadMatForm N Z₀).PosSemidef) :
    (∀ Z : Matrix k n ℝ, (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosDef) ↔
      ∃ α ≥ (0 : ℝ), ∃ β > (0 : ℝ),
        (M - α • N - fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0).PosSemidef := by
  classical
  refine ⟨fun himp ↦ ?_, fun ⟨α, hα, β, hβ, hLMI⟩ Z hNZ ↦
    posDef_quadMatForm_of_sub_smul_sub_fromBlocks hM hα hβ hLMI hNZ⟩
  have hP₂ : (-N.toBlocks₂₂).PosDef :=
    neg_toBlocks₂₂_posDef_of_imp hM hN hM₂₂ hN₂₂ hNker hne himp
  let P₂ := -N.toBlocks₂₂
  let Zc := P₂⁻¹ * N.toBlocks₁₂ᵀ
  let Q := N.toBlocks₁₁ + N.toBlocks₁₂ * P₂⁻¹ * N.toBlocks₁₂ᵀ
  have hQ_psd : Q.PosSemidef := by
    obtain ⟨Z₀, hZ₀⟩ := hne
    have hsym : Q.IsSymm := by
      have hN11 : N.toBlocks₁₁.IsSymm := by
        ext i j; simpa [toBlocks₁₁] using hN.apply (Sum.inl i) (Sum.inl j)
      exact hN11.add (isSymm_mul_mul_transpose_real N.toBlocks₁₂
        (isHermitian_iff_isSymm.mp hP₂.inv.isHermitian))
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsym) fun x ↦ ?_
    have h1 := hZ₀.dotProduct_mulVec_nonneg x
    rw [star_trivial, quadMatForm_eq_schur_sub hN hP₂ Z₀, sub_mulVec, dotProduct_sub] at h1
    have h2 : 0 ≤ x ⬝ᵥ ((Z₀ - Zc)ᵀ * P₂ * (Z₀ - Zc)) *ᵥ x := by
      have hpsd : ((Z₀ - Zc)ᵀ * P₂ * (Z₀ - Zc)).PosSemidef :=
        hP₂.posSemidef.conjTranspose_mul_mul_same (Z₀ - Zc)
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg x
    change 0 ≤ x ⬝ᵥ Q *ᵥ x
    dsimp [Q, P₂]
    dsimp [P₂, Zc] at h2
    linarith
  by_cases hQ0 : Q = 0
  · exact exists_sLemma_lmi_of_Q_eq_zero hM hN hP₂ hQ0 himp
  · have hQ_pos_exists : ∃ x₀ : n → ℝ, 0 < x₀ ⬝ᵥ Q *ᵥ x₀ := by
      by_contra! hle
      have hzero : ∀ x : n → ℝ, x ⬝ᵥ Q *ᵥ x = 0 := fun x ↦
        le_antisymm (hle x) (by simpa only [star_trivial] using hQ_psd.dotProduct_mulVec_nonneg x)
      apply hQ0
      ext i j
      have hii : Q i i = 0 := by
        have h := hzero (Pi.single i 1)
        simpa [dotProduct, mulVec, Pi.single_apply] using h
      have hjj : Q j j = 0 := by
        have h := hzero (Pi.single j 1)
        simpa [dotProduct, mulVec, Pi.single_apply] using h
      have hij : Q i j = Q j i :=
        ((isHermitian_iff_isSymm.mp hQ_psd.isHermitian).apply i j).symm
      have hsum : (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ Q *ᵥ
          (Pi.single i (1 : ℝ) + Pi.single j 1) = Q i i + Q i j + Q j i + Q j j := by
        simp only [mulVec_add, dotProduct_add, add_dotProduct]
        simp [dotProduct, mulVec, Pi.single_apply]
        ring
      have h0sum := hzero (Pi.single i 1 + Pi.single j 1)
      rw [hsum, hii, hjj, hij] at h0sum
      change Q i j = 0
      linarith
    obtain ⟨x₀, hx₀⟩ := hQ_pos_exists
    have hvec_slater : ∃ z₀ : n ⊕ k → ℝ, 0 < z₀ ⬝ᵥ N *ᵥ z₀ := by
      refine ⟨x₀ ⊕ᵥ (Zc *ᵥ x₀), ?_⟩
      rw [← dotProduct_quadMatForm_mulVec, quadMatForm_eq_schur_sub hN hP₂ Zc, sub_self,
        transpose_zero, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
      exact hx₀
    exact exists_sLemma_lmi_of_vector_imp_slater hM hN hP₂ hQ_psd hvec_slater himp

/-- Factorization specialization of `Matrix.sLemma_matrix_iff`: when `N = H * Φ * Hᵀ` with
`H = fromBlocks H₁₁ H₁₂ 0 H₂₂` and symmetric `Φ` satisfying `(-Φ.toBlocks₂₂).PosDef`, both
`N.toBlocks₂₂ ≤ 0` and `ker(N.toBlocks₂₂) ⊆ ker(N.toBlocks₁₂)` hold automatically, yielding the
strict matrix $\mathcal{S}$-lemma without any Slater assumption whenever the feasible set is
nonempty. -/
theorem sLemma_matrix_of_factor_iff [Nonempty n] {p T : Type*} [Fintype p] [Fintype T]
    {M : Matrix (n ⊕ k) (n ⊕ k) ℝ} (hM : M.IsSymm) (hM₂₂ : (-M.toBlocks₂₂).PosDef)
    {Φ : Matrix (p ⊕ T) (p ⊕ T) ℝ} (hΦ : Φ.IsSymm) (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    (H₁₁ : Matrix n p ℝ) (H₁₂ : Matrix n T ℝ) (H₂₂ : Matrix k T ℝ)
    (hne : ∃ Z₀ : Matrix k n ℝ,
      (quadMatForm (fromBlocks H₁₁ H₁₂ 0 H₂₂ * Φ * (fromBlocks H₁₁ H₁₂ 0 H₂₂)ᵀ) Z₀).PosSemidef) :
    let H : Matrix (n ⊕ k) (p ⊕ T) ℝ := fromBlocks H₁₁ H₁₂ 0 H₂₂
    let N : Matrix (n ⊕ k) (n ⊕ k) ℝ := H * Φ * Hᵀ
    (∀ Z : Matrix k n ℝ, (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosDef) ↔
      ∃ α ≥ (0 : ℝ), ∃ β > (0 : ℝ),
        (M - α • N - fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0).PosSemidef := by
  intro H N
  have hN_sym : N.IsSymm := isSymm_mul_mul_transpose_real H hΦ
  have hN₂₂_eq : N.toBlocks₂₂ = H₂₂ * Φ.toBlocks₂₂ * H₂₂ᵀ := by
    dsimp [N, H]
    conv_lhs => arg 1; arg 1; arg 2; rw [← fromBlocks_toBlocks Φ]
    rw [fromBlocks_transpose, transpose_zero, fromBlocks_multiply, fromBlocks_multiply]
    ext i j
    simp [toBlocks₂₂, Matrix.mul_assoc]
  have hN₁₂_eq : N.toBlocks₁₂ =
      (H₁₁ * Φ.toBlocks₁₂ + H₁₂ * Φ.toBlocks₂₂) * H₂₂ᵀ := by
    dsimp [N, H]
    conv_lhs => arg 1; arg 1; arg 2; rw [← fromBlocks_toBlocks Φ]
    rw [fromBlocks_transpose, transpose_zero, fromBlocks_multiply, fromBlocks_multiply]
    ext i j
    simp [toBlocks₁₂, Matrix.mul_assoc, Matrix.add_mul]
  have hN₂₂_le : N.toBlocks₂₂ ≤ 0 := by
    rw [hN₂₂_eq, Matrix.le_iff, zero_sub]
    have hneg : -(H₂₂ * Φ.toBlocks₂₂ * H₂₂ᵀ) = H₂₂ * (-Φ.toBlocks₂₂) * H₂₂ᴴ := by
      simp [conjTranspose_eq_transpose_of_trivial]
    rw [hneg]
    exact hΦ₂₂.posSemidef.mul_mul_conjTranspose_same H₂₂
  have hNker : ∀ y : k → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0 := fun y hy ↦ by
    have hquad : (H₂₂ᵀ *ᵥ y) ⬝ᵥ (-Φ.toBlocks₂₂) *ᵥ (H₂₂ᵀ *ᵥ y) = 0 := by
      have hmul : (H₂₂ᵀ *ᵥ y) ⬝ᵥ (-Φ.toBlocks₂₂) *ᵥ (H₂₂ᵀ *ᵥ y) =
          -(y ⬝ᵥ (H₂₂ * Φ.toBlocks₂₂ * H₂₂ᵀ) *ᵥ y) := by
        rw [neg_mulVec, dotProduct_neg, Matrix.mul_assoc H₂₂ Φ.toBlocks₂₂ H₂₂ᵀ,
          ← mulVec_mulVec y H₂₂ (Φ.toBlocks₂₂ * H₂₂ᵀ),
          ← mulVec_mulVec y Φ.toBlocks₂₂ H₂₂ᵀ, dotProduct_mulVec y H₂₂ _,
          ← mulVec_transpose H₂₂ y]
      rw [hmul, ← hN₂₂_eq, hy, dotProduct_zero, neg_zero]
    have hHy : H₂₂ᵀ *ᵥ y = 0 := by
      by_contra hne_H
      have hpos := hΦ₂₂.dotProduct_mulVec_pos hne_H
      rw [star_trivial] at hpos
      linarith
    rw [hN₁₂_eq, ← mulVec_mulVec y _ H₂₂ᵀ, hHy, mulVec_zero]
  exact sLemma_matrix_iff hM hN_sym hM₂₂ hN₂₂_le hNker hne

end MatrixSLemmaProofs

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Non-Slater singleton witness for `Matrix.sLemma_matrix_iff` on `Fin 2`: taking
`Z_c = diagonal ![1 / 2, -1 / 2]`, `N = fromBlocks (-(Z_cᵀ * Z_c)) Z_cᵀ Z_c (-1)` has singleton
feasible set `{Z_c}` (`Q = 0`, so matrix Slater fails), while `M = fromBlocks 1 0 0 (-1)` satisfies
`quadMatForm M Z_c = (3 / 4) • 1 > 0`, yielding `(α, β)` via `sLemma_matrix_iff`. -/
theorem exists_sLemma_matrix_nonSlater_singleton_fin_two :
    ∃ (M N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ),
      M.IsSymm ∧ N.IsSymm ∧ (-M.toBlocks₂₂).PosDef ∧ (-N.toBlocks₂₂).PosDef ∧
      (¬ ∃ Z₀ : Matrix (Fin 2) (Fin 2) ℝ, (quadMatForm N Z₀).PosDef) ∧
      (∃ Z₀ : Matrix (Fin 2) (Fin 2) ℝ, (quadMatForm N Z₀).PosSemidef) ∧
      (∀ Z : Matrix (Fin 2) (Fin 2) ℝ,
        (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosDef) ∧
      ∃ α ≥ (0 : ℝ), ∃ β > (0 : ℝ),
        (M - α • N - fromBlocks (β • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 0).PosSemidef := by
  let Zc : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, -1 / 2]
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks 1 0 0 (-1)
  let N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    fromBlocks (-(Zcᵀ * Zc)) Zcᵀ Zc (-1)
  have hM_sym : M.IsSymm := by
    rw [IsSymm, fromBlocks_transpose, transpose_one, transpose_zero, transpose_neg, transpose_one]
  have hN_sym : N.IsSymm := by
    rw [IsSymm, fromBlocks_transpose, transpose_neg, transpose_mul, transpose_transpose,
      transpose_neg, transpose_one]
  have hM₂₂ : (-M.toBlocks₂₂).PosDef := by
    change (-(-1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef
    rw [neg_neg]; exact PosDef.one
  have hN₂₂ : (-N.toBlocks₂₂).PosDef := by
    change (-(-1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef
    rw [neg_neg]; exact PosDef.one
  have hN_form : ∀ Z : Matrix (Fin 2) (Fin 2) ℝ,
      quadMatForm N Z = -((Z - Zc)ᵀ * (Z - Zc)) := fun Z ↦ by
    have hN12 : N.toBlocks₁₂ = Zcᵀ := rfl
    have hN22inv : (-N.toBlocks₂₂)⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      change (-(-1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = 1; simp
    have heq := quadMatForm_eq_schur_sub hN_sym hN₂₂ Z
    dsimp only at heq
    have hZc_eq : (-N.toBlocks₂₂)⁻¹ * N.toBlocks₁₂ᵀ = Zc := by
      rw [hN22inv, Matrix.one_mul, hN12, transpose_transpose]
    have hQ_eq : N.toBlocks₁₁ + N.toBlocks₁₂ * (-N.toBlocks₂₂)⁻¹ * N.toBlocks₁₂ᵀ = 0 := by
      change -(Zcᵀ * Zc) + Zcᵀ * (-(-1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * Zcᵀᵀ = 0
      simp
    rw [hZc_eq, hQ_eq, zero_sub] at heq
    have hP2_eq : -N.toBlocks₂₂ = 1 := by
      change -(-1 : Matrix (Fin 2) (Fin 2) ℝ) = 1; simp
    rwa [hP2_eq, Matrix.mul_one] at heq
  have hno_slater : ¬ ∃ Z₀ : Matrix (Fin 2) (Fin 2) ℝ, (quadMatForm N Z₀).PosDef := by
    rintro ⟨Z₀, hZ₀⟩
    rw [hN_form Z₀] at hZ₀
    have hpos := hZ₀.dotProduct_mulVec_pos (x := ![1, 0]) (by intro h; simpa using congrFun h 0)
    have hnonneg : 0 ≤ ((Z₀ - Zc) *ᵥ ![1, 0]) ⬝ᵥ ((Z₀ - Zc) *ᵥ ![1, 0]) :=
      real_dotProduct_self_nonneg _
    have hrew : star ![1, 0] ⬝ᵥ (-((Z₀ - Zc)ᵀ * (Z₀ - Zc))) *ᵥ ![1, 0] =
        -(((Z₀ - Zc) *ᵥ ![1, 0]) ⬝ᵥ ((Z₀ - Zc) *ᵥ ![1, 0])) := by
      rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec,
        dotProduct_mulVec, vecMul_transpose]
    rw [hrew] at hpos
    linarith
  have hne : ∃ Z₀ : Matrix (Fin 2) (Fin 2) ℝ, (quadMatForm N Z₀).PosSemidef := by
    refine ⟨Zc, ?_⟩
    rw [hN_form Zc, sub_self, transpose_zero, Matrix.zero_mul, neg_zero]
    exact PosSemidef.zero
  have himp : ∀ Z : Matrix (Fin 2) (Fin 2) ℝ,
      (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosDef := fun Z hNZ ↦ by
    rw [hN_form Z] at hNZ
    have hZ_eq : Z = Zc := by
      rw [← sub_eq_zero]
      ext i j
      let ej : Fin 2 → ℝ := Pi.single j 1
      have hle := hNZ.dotProduct_mulVec_nonneg ej
      have hrew : star ej ⬝ᵥ (-((Z - Zc)ᵀ * (Z - Zc))) *ᵥ ej =
          -(((Z - Zc) *ᵥ ej) ⬝ᵥ ((Z - Zc) *ᵥ ej)) := by
        rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec,
          dotProduct_mulVec, vecMul_transpose]
      rw [hrew, neg_nonneg] at hle
      have h0 : (Z - Zc) *ᵥ ej = 0 := by
        by_contra hne_v
        linarith [real_dotProduct_self_pos hne_v]
      simpa [ej] using congrFun h0 i
    subst hZ_eq
    rw [quadMatForm_eq_add]
    have hM11 : M.toBlocks₁₁ = 1 := rfl
    have hM12 : M.toBlocks₁₂ = 0 := rfl
    have hM21 : M.toBlocks₂₁ = 0 := rfl
    have hM22 : M.toBlocks₂₂ = -1 := rfl
    rw [hM11, hM12, hM21, hM22]
    simp only [Matrix.zero_mul, add_zero, Matrix.mul_zero]
    have hZc_diag : (1 : Matrix (Fin 2) (Fin 2) ℝ) + Zcᵀ * (-1) * Zc =
        Matrix.diagonal ![3 / 4, 3 / 4] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Zc] <;> norm_num
    rw [hZc_diag]
    exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hN₂₂_le : N.toBlocks₂₂ ≤ 0 := by
    rw [Matrix.le_iff, zero_sub]; exact hN₂₂.posSemidef
  have hNker : ∀ y : Fin 2 → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0 := fun y hy ↦ by
    have hy0 : y = 0 := hN₂₂.mulVec_injective (by rw [neg_mulVec, hy, neg_zero, mulVec_zero])
    rw [hy0, mulVec_zero]
  exact ⟨M, N, hM_sym, hN_sym, hM₂₂, hN₂₂, hno_slater, hne, himp,
    (sLemma_matrix_iff hM_sym hN_sym hM₂₂ hN₂₂_le hNker hne).mp himp⟩

/-- Rank-one degenerate `Q` witness on `Fin 2`: with `Q = diagonal ![1, 0]`, matrix Slater
feasibility fails for `N = fromBlocks Q 0 0 (-1)`, yet vector Slater holds, `Z = 0` is feasible,
`M = fromBlocks (diagonal ![2, 1]) 0 0 (-1)` satisfies the matrix implication, and
`sLemma_matrix_iff` produces `(α, β)`. -/
theorem exists_sLemma_matrix_rank_one_fin_two :
    ∃ (M N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ),
      M.IsSymm ∧ N.IsSymm ∧ (-M.toBlocks₂₂).PosDef ∧ (-N.toBlocks₂₂).PosDef ∧
      (¬ ∃ Z₀ : Matrix (Fin 2) (Fin 2) ℝ, (quadMatForm N Z₀).PosDef) ∧
      (∃ Z₀ : Matrix (Fin 2) (Fin 2) ℝ, (quadMatForm N Z₀).PosSemidef) ∧
      (∀ Z : Matrix (Fin 2) (Fin 2) ℝ,
        (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosDef) ∧
      ∃ α ≥ (0 : ℝ), ∃ β > (0 : ℝ),
        (M - α • N - fromBlocks (β • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 0).PosSemidef := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    fromBlocks (Matrix.diagonal ![2, 1]) 0 0 (-1)
  let N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks Q 0 0 (-1)
  have hM_sym : M.IsSymm := by
    rw [IsSymm, fromBlocks_transpose, (isSymm_diagonal _).eq, transpose_zero, transpose_neg,
      transpose_one]
  have hN_sym : N.IsSymm := by
    rw [IsSymm, fromBlocks_transpose, (isSymm_diagonal _).eq, transpose_zero, transpose_neg,
      transpose_one]
  have hM₂₂ : (-M.toBlocks₂₂).PosDef := by
    change (-(-1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef; rw [neg_neg]; exact PosDef.one
  have hN₂₂ : (-N.toBlocks₂₂).PosDef := by
    change (-(-1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef; rw [neg_neg]; exact PosDef.one
  have hN_form : ∀ Z : Matrix (Fin 2) (Fin 2) ℝ, quadMatForm N Z = Q - Zᵀ * Z := fun Z ↦ by
    rw [quadMatForm_eq_add]
    have h11 : N.toBlocks₁₁ = Q := rfl
    have h12 : N.toBlocks₁₂ = 0 := rfl
    have h21 : N.toBlocks₂₁ = 0 := rfl
    have h22 : N.toBlocks₂₂ = -1 := rfl
    rw [h11, h12, h21, h22]
    simp [sub_eq_add_neg]
  have hno_slater : ¬ ∃ Z₀ : Matrix (Fin 2) (Fin 2) ℝ, (quadMatForm N Z₀).PosDef := by
    rintro ⟨Z₀, hZ₀⟩
    rw [hN_form Z₀] at hZ₀
    have hpos := hZ₀.dotProduct_mulVec_pos (x := ![0, 1]) (by intro h; simpa using congrFun h 1)
    have h0 : star ![0, 1] ⬝ᵥ (Q - Z₀ᵀ * Z₀) *ᵥ ![0, 1] =
        -((Z₀ *ᵥ ![0, 1]) ⬝ᵥ (Z₀ *ᵥ ![0, 1])) := by
      rw [star_trivial, sub_mulVec, dotProduct_sub, ← mulVec_mulVec ![0, 1] Z₀ᵀ Z₀,
        dotProduct_mulVec ![0, 1] Z₀ᵀ (Z₀ *ᵥ ![0, 1]), vecMul_transpose]
      have hQ0 : ![0, 1] ⬝ᵥ Q *ᵥ ![0, 1] = 0 := by
        simp [Q, dotProduct, mulVec_diagonal, Fin.sum_univ_two]
      rw [hQ0, zero_sub]
    rw [h0] at hpos
    linarith [real_dotProduct_self_nonneg (Z₀ *ᵥ ![0, 1])]
  have hne : ∃ Z₀ : Matrix (Fin 2) (Fin 2) ℝ, (quadMatForm N Z₀).PosSemidef := by
    refine ⟨0, ?_⟩
    rw [hN_form 0, transpose_zero, Matrix.zero_mul, sub_zero]
    exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have himp : ∀ Z : Matrix (Fin 2) (Fin 2) ℝ,
      (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosDef := fun Z hNZ ↦ by
    rw [hN_form Z] at hNZ
    have hM_form : quadMatForm M Z = Matrix.diagonal ![2, 1] - Zᵀ * Z := by
      rw [quadMatForm_eq_add]
      have h11 : M.toBlocks₁₁ = Matrix.diagonal ![2, 1] := rfl
      have h12 : M.toBlocks₁₂ = 0 := rfl
      have h21 : M.toBlocks₂₁ = 0 := rfl
      have h22 : M.toBlocks₂₂ = -1 := rfl
      rw [h11, h12, h21, h22]
      simp [sub_eq_add_neg]
    rw [hM_form]
    have hdiff : Matrix.diagonal ![2, 1] - Zᵀ * Z = (Q - Zᵀ * Z) + 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q] <;> ring
    rw [hdiff]
    exact PosDef.one.posSemidef_add hNZ
  have hN₂₂_le : N.toBlocks₂₂ ≤ 0 := by rw [Matrix.le_iff, zero_sub]; exact hN₂₂.posSemidef
  have hNker : ∀ y : Fin 2 → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0 := fun y hy ↦ by
    have hy0 : y = 0 := hN₂₂.mulVec_injective (by rw [neg_mulVec, hy, neg_zero, mulVec_zero])
    rw [hy0, mulVec_zero]
  exact ⟨M, N, hM_sym, hN_sym, hM₂₂, hN₂₂, hno_slater, hne, himp,
    (sLemma_matrix_iff hM_sym hN_sym hM₂₂ hN₂₂_le hNker hne).mp himp⟩

/-- Sharpness of the nonemptiness hypothesis `∃ Z₀, (quadMatForm N Z₀).PosSemidef` in
`Matrix.sLemma_matrix_iff` on `Fin 2`: when `M = fromBlocks 1 0 0 (-1)` and
`N = fromBlocks (-1) 0 0 0`, the feasible set `{Z | (quadMatForm N Z).PosSemidef}` is empty (so the
implication holds vacuously), yet no `α ≥ 0, β > 0` makes `(M - α • N - blockdiag(β • 1, 0))`
positive semidefinite because its `(2, 2)` block is `-1`. -/
theorem exists_sLemma_matrix_empty_sharpness_fin_two :
    ∃ (M N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ),
      M.IsSymm ∧ N.IsSymm ∧ (-M.toBlocks₂₂).PosDef ∧ N.toBlocks₂₂ ≤ 0 ∧
      (∀ y : Fin 2 → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0) ∧
      (¬ ∃ Z₀ : Matrix (Fin 2) (Fin 2) ℝ, (quadMatForm N Z₀).PosSemidef) ∧
      (∀ Z : Matrix (Fin 2) (Fin 2) ℝ,
        (quadMatForm N Z).PosSemidef → (quadMatForm M Z).PosDef) ∧
      ¬ ∃ α ≥ (0 : ℝ), ∃ β > (0 : ℝ),
        (M - α • N - fromBlocks (β • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 0).PosSemidef := by
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks 1 0 0 (-1)
  let N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks (-1) 0 0 0
  have hM_sym : M.IsSymm := by
    rw [IsSymm, fromBlocks_transpose, transpose_one, transpose_zero, transpose_neg, transpose_one]
  have hN_sym : N.IsSymm := by
    rw [IsSymm, fromBlocks_transpose, transpose_neg, transpose_one, transpose_zero]
  have hM₂₂ : (-M.toBlocks₂₂).PosDef := by
    change (-(-1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef; rw [neg_neg]; exact PosDef.one
  have hN₂₂ : N.toBlocks₂₂ ≤ 0 := by change (0 : Matrix (Fin 2) (Fin 2) ℝ) ≤ 0; exact le_rfl
  have hNker : ∀ y : Fin 2 → ℝ, N.toBlocks₂₂ *ᵥ y = 0 → N.toBlocks₁₂ *ᵥ y = 0 := fun y _ ↦ by
    change (0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y = 0; simp
  have h_empty : ¬ ∃ Z₀ : Matrix (Fin 2) (Fin 2) ℝ, (quadMatForm N Z₀).PosSemidef := by
    rintro ⟨Z₀, hZ₀⟩
    have h0 : quadMatForm N Z₀ = -1 := by
      rw [quadMatForm_eq_add]
      have h11 : N.toBlocks₁₁ = -1 := rfl
      have h12 : N.toBlocks₁₂ = 0 := rfl
      have h21 : N.toBlocks₂₁ = 0 := rfl
      have h22 : N.toBlocks₂₂ = 0 := rfl
      rw [h11, h12, h21, h22]
      simp
    rw [h0] at hZ₀
    have hdiag := hZ₀.diag_nonneg (i := 0)
    norm_num at hdiag
  refine ⟨M, N, hM_sym, hN_sym, hM₂₂, hN₂₂, hNker, h_empty,
    fun Z hNZ ↦ False.elim (h_empty ⟨Z, hNZ⟩), ?_⟩
  rintro ⟨α, _, β, _, hLMI⟩
  have hdiag := hLMI.diag_nonneg (i := Sum.inr 0)
  simp [M, N] at hdiag
  linarith

end Witnesses

end Matrix
