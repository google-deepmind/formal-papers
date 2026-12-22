/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.IndefinitePencil.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Analysis.Matrix.CompactSVD

/-!
# Hyperbolic CS Decomposition, Kantorovich Inequality, and Dimension-2 Witnesses

This module establishes the hyperbolic cosine–sine (CS) decomposition for $J_{n,d}$-isometric
matrices, the classical Kantorovich inequality for symmetric positive-definite matrices, and
non-vacuity and sharpness witnesses on `Fin 2`:

1. **Hyperbolic CS decomposition (`Matrix.exists_hyperbolicCS`, `Matrix.hyperbolicCS_converse`,
   `Matrix.hyperbolicCS_iff`)**: for $n \ge d$ and $X \in M_{(n+d) \times d}(\mathbb{R})$,
   $$X^{\top} J_{n,d} X = -I_d$$
   holds if and only if there exist orthogonal matrices $Q, Z \in O(d)$, a column-orthonormal
   matrix $P \in M_{n \times d}(\mathbb{R})$ ($P^{\top} P = I_d$), and hyperbolic singular values
   $s, c \in \mathbb{R}^d$ satisfying $c_i^2 - s_i^2 = 1$, $s_i \ge 0$, and $c_i \ge 1$ such that
   $$X = \begin{pmatrix} P & 0 \\ 0 & Q \end{pmatrix}
         \begin{pmatrix} \mathrm{diag}(s) \\ \mathrm{diag}(c) \end{pmatrix} Z^{\top}.$$
   The forward construction applies `Matrix.canonicalThinSVD` directly to the top $n \times d$
   block of $X$ and recovers $Q$ from the bottom $d \times d$ block via
   $c_i = \sqrt{1 + s_i^2}$.
2. **Kantorovich inequality (`Matrix.PosDef.dotProduct_mulVec_mul_dotProduct_inv_mulVec_le`)**: for
   every real symmetric positive-definite matrix $M$ on a nonempty finite index type with extremal
   eigenvalues $\lambda_{\min}(M) \le \lambda_{\max}(M)$ and every vector $x$,
   $$(x^{\top} M x)(x^{\top} M^{-1} x)
     \le \frac{(\lambda_{\max}(M) + \lambda_{\min}(M))^2}{4 \lambda_{\max}(M) \lambda_{\min}(M)}
         (x^{\top} x)^2.$$
3. **Concrete `Fin 2` witnesses**: non-diagonal `Fin 2` attainment and strict suboptimality
   witnesses for Kovač-Striko–Veselić trace minimization
   (`Matrix.exists_indefinitePencil_witness_fin_two`), hyperbolic CS factorization and perturbation
   obstruction (`Matrix.exists_hyperbolicCS_witness_fin_two`), and Kantorovich equality versus
   strict inequality (`Matrix.kantorovich_sharpness_witness_fin_two`).

## Main declarations

- `Matrix.exists_hyperbolicCS`, `Matrix.hyperbolicCS_converse`, `Matrix.hyperbolicCS_iff`:
  constructive hyperbolic CS decomposition and equivalence for $J_{n,d}$-orthonormal matrices.
- `Matrix.PosDef.dotProduct_mulVec_mul_dotProduct_inv_mulVec_le`: Kantorovich inequality for real
  symmetric positive-definite matrices.
- `Matrix.exists_indefinitePencil_witness_fin_two`,
  `Matrix.exists_hyperbolicCS_witness_fin_two`,
  `Matrix.kantorovich_sharpness_witness_fin_two`: explicit `Fin 2` non-vacuity and sharpness
  witnesses.

## References

* Eric Hallman, *A Variational Equation and Lower Bound for the Linear Least-Squares Backward
  Error*, arXiv:2605.09211 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace Matrix

/-! ### 1. Hyperbolic CS Decomposition -/

section HyperbolicCS

/-- **Hyperbolic CS decomposition (existence)**: for `n ≥ d` and
`X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ` satisfying `Xᵀ * J_{n,d} * X = -1`, there exist orthogonal
`Q Z : Matrix (Fin d) (Fin d) ℝ`, column-orthonormal `P : Matrix (Fin n) (Fin d) ℝ`, and vectors
`s c : Fin d → ℝ` with `c i ^ 2 - s i ^ 2 = 1`, `0 ≤ s i`, and `1 ≤ c i` such that
`X = Matrix.fromBlocks P 0 0 Q * Matrix.fromRows (diagonal s) (diagonal c) * Zᵀ`. -/
theorem exists_hyperbolicCS {n d : ℕ} (hnd : d ≤ n)
    {X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ}
    (hX : Xᵀ * indefiniteSignature n d * X = -1) :
    ∃ (Q Z : Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin n) (Fin d) ℝ)
      (s c : Fin d → ℝ),
      Qᵀ * Q = 1 ∧ Zᵀ * Z = 1 ∧ Pᵀ * P = 1 ∧
      (∀ i, c i ^ 2 - s i ^ 2 = 1) ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, 1 ≤ c i) ∧
      X = Matrix.fromBlocks P 0 0 Q * Matrix.fromRows (diagonal s) (diagonal c) * Zᵀ := by
  let X₁ : Matrix (Fin n) (Fin d) ℝ := fun i j ↦ X (Sum.inl i) j
  let X₂ : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ X (Sum.inr i) j
  have hmin : min n d = d := Nat.min_eq_right hnd
  let D : CompactSVD n d d := (Matrix.canonicalThinSVD X₁).castRank hmin
  have hD : D.IsCompactSVD X₁ := (Matrix.isOrderedThinSVD_canonicalThinSVD X₁).1.castRank hmin
  rcases hD with ⟨hP_ortho, hZ_ortho, hs_nn, hX₁_eq⟩
  have hP : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hP_ortho
  have hZ : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hZ_ortho
  have hZZT : D.V * D.Vᵀ = 1 := mul_eq_one_comm.mp hZ
  let s : Fin d → ℝ := D.s
  let c : Fin d → ℝ := fun i ↦ Real.sqrt (1 + s i ^ 2)
  have hcs : ∀ i, c i ^ 2 - s i ^ 2 = 1 := by
    intro i
    have hnonneg : 0 ≤ 1 + s i ^ 2 := by positivity
    dsimp [c]
    rw [Real.sq_sqrt hnonneg]
    ring
  have hc_ge : ∀ i, 1 ≤ c i := by
    intro i
    have hle : 1 ≤ 1 + s i ^ 2 := le_add_of_nonneg_right (sq_nonneg (s i))
    simpa [c] using Real.sqrt_le_sqrt hle
  have hc_pos : ∀ i, 0 < c i := fun i ↦ lt_of_lt_of_le zero_lt_one (hc_ge i)
  let Q : Matrix (Fin d) (Fin d) ℝ := (X₂ * D.V) * diagonal (fun i ↦ (c i)⁻¹)
  have hX₂_gram : X₂ᵀ * X₂ = 1 + X₁ᵀ * X₁ := by
    ext j k
    have hjk := congrFun (congrFun hX j) k
    dsimp [X₁, X₂]
    simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_sum_type,
      indefiniteSignature_inl_inl, indefiniteSignature_inl_inr, indefiniteSignature_inr_inl,
      indefiniteSignature_inr_inr, mul_ite, mul_one, mul_zero, mul_neg, neg_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add,
      Finset.sum_neg_distrib, Matrix.neg_apply, Matrix.one_apply]
      at hjk
    change ∑ x : Fin d, X (Sum.inr x) j * X (Sum.inr x) k =
      (if j = k then 1 else 0) + ∑ x : Fin n, X (Sum.inl x) j * X (Sum.inl x) k
    linarith
  have hX₁V : X₁ * D.V = D.U * diagonal s := by
    rw [hX₁_eq, CompactSVD.eval_def, Matrix.mul_assoc, hZ, Matrix.mul_one]
  have hXV_gram : (X₂ * D.V)ᵀ * (X₂ * D.V) = diagonal (fun i ↦ c i ^ 2) := by
    calc
      (X₂ * D.V)ᵀ * (X₂ * D.V)
        = D.Vᵀ * (X₂ᵀ * X₂) * D.V := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = D.Vᵀ * (1 + X₁ᵀ * X₁) * D.V := by rw [hX₂_gram]
      _ = D.Vᵀ * D.V + (X₁ * D.V)ᵀ * (X₁ * D.V) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, transpose_mul,
              Matrix.mul_assoc]
      _ = 1 + (D.U * diagonal s)ᵀ * (D.U * diagonal s) := by rw [hZ, hX₁V]
      _ = 1 + diagonal s * (D.Uᵀ * D.U) * diagonal s := by
            simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
      _ = 1 + diagonal s * diagonal s := by rw [hP, Matrix.mul_one]
      _ = diagonal (fun i ↦ c i ^ 2) := by
            ext i j
            by_cases hij : i = j
            · subst hij
              have hsq : c i ^ 2 = 1 + s i ^ 2 := by linarith [hcs i]
              rw [← sq, diagonal_pow]
              simp [hsq]
            · simp [hij]
  have hQ : Qᵀ * Q = 1 := by
    calc
      Qᵀ * Q
        = diagonal (fun i ↦ (c i)⁻¹) * ((X₂ * D.V)ᵀ * (X₂ * D.V)) *
            diagonal (fun i ↦ (c i)⁻¹) := by
          simp only [Q, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
      _ = diagonal (fun i ↦ (c i)⁻¹) * diagonal (fun i ↦ c i ^ 2) *
            diagonal (fun i ↦ (c i)⁻¹) := by
          rw [hXV_gram]
      _ = 1 := by
          ext i j
          by_cases hij : i = j
          · subst hij
            have hne : c i ≠ 0 := (hc_pos i).ne'
            simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply_eq]
            field_simp [hne]
          · simp [hij]
  have hX₂_eq : X₂ = Q * diagonal c * D.Vᵀ := by
    have hdiag : diagonal (fun i ↦ (c i)⁻¹) * diagonal c = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [(hc_pos i).ne']
      · simp [hij]
    calc
      X₂ = X₂ * (D.V * D.Vᵀ) := by rw [hZZT, Matrix.mul_one]
      _ = X₂ * D.V * (diagonal (fun i ↦ (c i)⁻¹) * diagonal c) * D.Vᵀ := by
          rw [hdiag, Matrix.mul_one, Matrix.mul_assoc]
      _ = Q * diagonal c * D.Vᵀ := by
          simp only [Q, Matrix.mul_assoc]
  refine ⟨Q, D.V, D.U, s, c, hQ, hZ, hP, hcs, hs_nn, hc_ge, ?_⟩
  ext (i | j) k
  · have h1 := congrFun (congrFun hX₁_eq i) k
    rw [CompactSVD.eval_def] at h1
    simpa [X₁, s, Matrix.mul_apply, Fintype.sum_sum_type] using h1
  · have h2 := congrFun (congrFun hX₂_eq j) k
    simpa [X₂, Matrix.mul_apply, Fintype.sum_sum_type] using h2

/-- **Hyperbolic CS decomposition (converse)**: any matrix of the hyperbolic CS form
`Matrix.fromBlocks P 0 0 Q * Matrix.fromRows (diagonal s) (diagonal c) * Zᵀ` with orthogonal `Q, Z`,
column-orthonormal `P`, and `c i ^ 2 - s i ^ 2 = 1` satisfies `Xᵀ * J_{n,d} * X = -1`. -/
theorem hyperbolicCS_converse {n d : ℕ}
    {X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ}
    {Q Z : Matrix (Fin d) (Fin d) ℝ} {P : Matrix (Fin n) (Fin d) ℝ}
    {s c : Fin d → ℝ}
    (hQ : Qᵀ * Q = 1) (hZ : Zᵀ * Z = 1) (hP : Pᵀ * P = 1)
    (hcs : ∀ i, c i ^ 2 - s i ^ 2 = 1)
    (hX : X = Matrix.fromBlocks P 0 0 Q * Matrix.fromRows (diagonal s) (diagonal c) * Zᵀ) :
    Xᵀ * indefiniteSignature n d * X = -1 := by
  let U : Matrix (Fin n ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
    Matrix.fromBlocks P (0 : Matrix (Fin n) (Fin d) ℝ) (0 : Matrix (Fin d) (Fin d) ℝ) Q
  let S : Matrix (Fin d ⊕ Fin d) (Fin d) ℝ := Matrix.fromRows (diagonal s) (diagonal c)
  have hUJU : Uᵀ * indefiniteSignature n d * U = indefiniteSignature d d := by
    have hUT : Uᵀ =
        Matrix.fromBlocks Pᵀ (0 : Matrix (Fin d) (Fin d) ℝ) (0 : Matrix (Fin d) (Fin n) ℝ) Qᵀ := by
      simp [U, fromBlocks_transpose]
    rw [hUT, indefiniteSignature_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg,
      neg_mul, neg_zero, hP, hQ, indefiniteSignature_def]
  have hSJS : Sᵀ * indefiniteSignature d d * S = -1 := by
    ext i j
    simp only [S, Matrix.mul_apply, transpose_apply, Fintype.sum_sum_type, fromRows_apply_inl,
      fromRows_apply_inr, indefiniteSignature_inl_inl, indefiniteSignature_inl_inr,
      indefiniteSignature_inr_inl, indefiniteSignature_inr_inr, diagonal_apply, mul_ite, mul_one,
      mul_zero, mul_neg, neg_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero, add_zero, zero_add, Matrix.neg_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← sq]
      linarith [hcs i]
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  have hZZT : Z * Zᵀ = 1 := mul_eq_one_comm.mp hZ
  calc
    Xᵀ * indefiniteSignature n d * X
      = (U * S * Zᵀ)ᵀ * indefiniteSignature n d * (U * S * Zᵀ) := by rw [hX]
    _ = Z * (Sᵀ * (Uᵀ * indefiniteSignature n d * U) * S) * Zᵀ := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = Z * (-1) * Zᵀ := by rw [hUJU, hSJS]
    _ = -(Z * Zᵀ) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one]
    _ = -1 := by rw [hZZT]

/-- **Hyperbolic CS decomposition equivalence**: for `n ≥ d` and
`X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ`, `Xᵀ * J_{n,d} * X = -1` if and only if `X` admits a
hyperbolic CS factorization. -/
theorem hyperbolicCS_iff {n d : ℕ} (hnd : d ≤ n)
    (X : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ) :
    Xᵀ * indefiniteSignature n d * X = -1 ↔
      ∃ (Q Z : Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin n) (Fin d) ℝ)
        (s c : Fin d → ℝ),
        Qᵀ * Q = 1 ∧ Zᵀ * Z = 1 ∧ Pᵀ * P = 1 ∧
        (∀ i, c i ^ 2 - s i ^ 2 = 1) ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, 1 ≤ c i) ∧
        X = Matrix.fromBlocks P 0 0 Q * Matrix.fromRows (diagonal s) (diagonal c) * Zᵀ :=
  ⟨exists_hyperbolicCS hnd,
    fun ⟨_, _, _, _, _, hQ, hZ, hP, hcs, _, _, hX⟩ ↦
      hyperbolicCS_converse hQ hZ hP hcs hX⟩

end HyperbolicCS

/-! ### 2. Kantorovich Inequality -/

section Kantorovich

private lemma unitary_mul_diag_mul_transpose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hUTU : Uᵀ * U = 1) (d₁ d₂ : ι → ℝ) :
    (U * diagonal d₁ * Uᵀ) * (U * diagonal d₂ * Uᵀ) =
      U * diagonal (fun i ↦ d₁ i * d₂ i) * Uᵀ := by
  calc
    (U * diagonal d₁ * Uᵀ) * (U * diagonal d₂ * Uᵀ)
      = U * (diagonal d₁ * ((Uᵀ * U) * (diagonal d₂ * Uᵀ))) := by
          simp only [Matrix.mul_assoc]
    _ = U * (diagonal d₁ * diagonal d₂) * Uᵀ := by
          rw [hUTU, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i ↦ d₁ i * d₂ i) * Uᵀ := by
          rw [diagonal_mul_diagonal]

private lemma inv_eq_eigenvectorUnitary_mul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    let hH := hM.isHermitian
    let U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
    M⁻¹ = U * diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) * Uᵀ := by
  intro hH U
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUT_mul : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : M = U * diagonal hH.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hH.spectral_theorem
  have heig_pos : ∀ i, 0 < hH.eigenvalues i := hM.eigenvalues_pos
  have hprod : M * (U * diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) * Uᵀ) = 1 := by
    conv_lhs => arg 1; rw [hspec]
    rw [unitary_mul_diag_mul_transpose_mul hUT_mul]
    have hd : diagonal (fun i ↦ hH.eigenvalues i * (hH.eigenvalues i)⁻¹) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [(heig_pos i).ne']
      · simp [hij]
    rw [hd, Matrix.mul_one, hU_mul]
  exact hM.isUnit.mul_left_cancel
    ((mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM.isUnit)).trans hprod.symm)

/-- **Kantorovich inequality**: for a real symmetric positive-definite matrix `M` on a nonempty
finite index type `ι` and any vector `x : ι → ℝ`,
`(x ⬝ᵥ (M *ᵥ x)) * (x ⬝ᵥ (M⁻¹ *ᵥ x)) ≤
  (hM.isSymm.maxEigenvalue + hM.isSymm.minEigenvalue) ^ 2 /
    (4 * hM.isSymm.maxEigenvalue * hM.isSymm.minEigenvalue) * (x ⬝ᵥ x) ^ 2`. -/
theorem PosDef.dotProduct_mulVec_mul_dotProduct_inv_mulVec_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (x : ι → ℝ) :
    (x ⬝ᵥ (M *ᵥ x)) * (x ⬝ᵥ (M⁻¹ *ᵥ x)) ≤
      (hM.isSymm.maxEigenvalue + hM.isSymm.minEigenvalue) ^ 2 /
        (4 * hM.isSymm.maxEigenvalue * hM.isSymm.minEigenvalue) * (x ⬝ᵥ x) ^ 2 := by
  let hH := hM.isHermitian
  let μ := hH.eigenvalues
  let U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  let c : ι → ℝ := Uᵀ *ᵥ x
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUT_mul : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : M = U * diagonal μ * Uᵀ := by
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hH.spectral_theorem
  have hinv : M⁻¹ = U * diagonal (fun i ↦ (μ i)⁻¹) * Uᵀ :=
    inv_eq_eigenvectorUnitary_mul_diagonal hM
  have hx_eq : x = U *ᵥ c := by
    rw [mulVec_mulVec, hU_mul, one_mulVec]
  have hquad_unitary :
      ∀ d : ι → ℝ, (U *ᵥ c) ⬝ᵥ (U *ᵥ (diagonal d *ᵥ c)) = ∑ i : ι, d i * c i ^ 2 := by
    intro d
    have h1 : (U *ᵥ c) ⬝ᵥ (U *ᵥ (diagonal d *ᵥ c)) = ((Uᵀ * U) *ᵥ c) ⬝ᵥ (diagonal d *ᵥ c) := by
      rw [dotProduct_mulVec]
      conv_lhs => rw [← transpose_transpose U, vecMul_transpose, transpose_transpose, mulVec_mulVec]
    rw [h1, hUT_mul, one_mulVec]
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hxx : x ⬝ᵥ x = ∑ i : ι, c i ^ 2 := by
    have h1 : x ⬝ᵥ x = (U *ᵥ c) ⬝ᵥ (U *ᵥ (diagonal (fun _ ↦ (1 : ℝ)) *ᵥ c)) := by
      conv_lhs => rw [hx_eq]
      simp
    simpa using h1.trans (hquad_unitary (fun _ ↦ 1))
  have hxMx : x ⬝ᵥ (M *ᵥ x) = ∑ i : ι, μ i * c i ^ 2 := by
    have hMx : M *ᵥ x = U *ᵥ (diagonal μ *ᵥ c) := by
      rw [hspec, ← mulVec_mulVec, ← mulVec_mulVec]
    have h1 : x ⬝ᵥ (M *ᵥ x) = (U *ᵥ c) ⬝ᵥ (U *ᵥ (diagonal μ *ᵥ c)) := by
      conv_lhs => arg 1; rw [hx_eq]
      rw [hMx]
    exact h1.trans (hquad_unitary μ)
  have hxMinvx : x ⬝ᵥ (M⁻¹ *ᵥ x) = ∑ i : ι, (μ i)⁻¹ * c i ^ 2 := by
    have hMinvx : M⁻¹ *ᵥ x = U *ᵥ (diagonal (fun i ↦ (μ i)⁻¹) *ᵥ c) := by
      rw [hinv, ← mulVec_mulVec, ← mulVec_mulVec]
    have h1 : x ⬝ᵥ (M⁻¹ *ᵥ x) = (U *ᵥ c) ⬝ᵥ (U *ᵥ (diagonal (fun i ↦ (μ i)⁻¹) *ᵥ c)) := by
      conv_lhs => arg 1; rw [hx_eq]
      rw [hMinvx]
    exact h1.trans (hquad_unitary (fun i ↦ (μ i)⁻¹))
  let lmin := hM.isSymm.minEigenvalue
  let lmax := hM.isSymm.maxEigenvalue
  have hmin_pos : 0 < lmin := hM.isSymm_minEigenvalue_pos
  have hmin_le_max : lmin ≤ lmax := hM.isSymm.minEigenvalue_le_maxEigenvalue
  have hmax_pos : 0 < lmax := lt_of_lt_of_le hmin_pos hmin_le_max
  have hμ_ge : ∀ i, lmin ≤ μ i := fun i ↦ by
    dsimp [lmin]
    rw [IsSymm.minEigenvalue_def]
    exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
  have hμ_le : ∀ i, μ i ≤ lmax := fun i ↦ by
    dsimp [lmax]
    rw [IsSymm.maxEigenvalue_def]
    exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
  have hpt : ∀ i, μ i + lmax * lmin * (μ i)⁻¹ ≤ lmax + lmin := by
    intro i
    have hμi_pos : 0 < μ i := lt_of_lt_of_le hmin_pos (hμ_ge i)
    have hdiff :
        lmax + lmin - (μ i + lmax * lmin * (μ i)⁻¹) =
          (lmax - μ i) * (μ i - lmin) * (μ i)⁻¹ := by
      have hne : μ i ≠ 0 := hμi_pos.ne'
      field_simp [hne]
      ring
    have hnonneg : 0 ≤ (lmax - μ i) * (μ i - lmin) * (μ i)⁻¹ :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (hμ_le i)) (sub_nonneg.mpr (hμ_ge i)))
        (inv_nonneg.mpr hμi_pos.le)
    linarith
  have hsum :
      (x ⬝ᵥ (M *ᵥ x)) + lmax * lmin * (x ⬝ᵥ (M⁻¹ *ᵥ x)) ≤ (lmax + lmin) * (x ⬝ᵥ x) := by
    rw [hxMx, hxMinvx, hxx, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hmul : (μ i + lmax * lmin * (μ i)⁻¹) * c i ^ 2 ≤ (lmax + lmin) * c i ^ 2 :=
      mul_le_mul_of_nonneg_right (hpt i) (sq_nonneg (c i))
    linarith
  have hsum_nn : 0 ≤ (x ⬝ᵥ (M *ᵥ x)) + lmax * lmin * (x ⬝ᵥ (M⁻¹ *ᵥ x)) := by
    have h1 : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
      simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg x
    have h2 : 0 ≤ x ⬝ᵥ (M⁻¹ *ᵥ x) := by
      simpa [star_trivial] using hM.inv.posSemidef.dotProduct_mulVec_nonneg x
    exact add_nonneg h1 (mul_nonneg (mul_nonneg hmax_pos.le hmin_pos.le) h2)
  have hamgm :
      4 * lmax * lmin * ((x ⬝ᵥ (M *ᵥ x)) * (x ⬝ᵥ (M⁻¹ *ᵥ x))) ≤
        ((lmax + lmin) * (x ⬝ᵥ x)) ^ 2 := by
    have h4 :
        4 * (x ⬝ᵥ (M *ᵥ x)) * (lmax * lmin * (x ⬝ᵥ (M⁻¹ *ᵥ x))) ≤
          ((x ⬝ᵥ (M *ᵥ x)) + lmax * lmin * (x ⬝ᵥ (M⁻¹ *ᵥ x))) ^ 2 := by
      nlinarith [sq_nonneg ((x ⬝ᵥ (M *ᵥ x)) - lmax * lmin * (x ⬝ᵥ (M⁻¹ *ᵥ x)))]
    have hsq :
        ((x ⬝ᵥ (M *ᵥ x)) + lmax * lmin * (x ⬝ᵥ (M⁻¹ *ᵥ x))) ^ 2 ≤
          ((lmax + lmin) * (x ⬝ᵥ x)) ^ 2 :=
      sq_le_sq' (by linarith) hsum
    linarith
  have hdenom : 0 < 4 * lmax * lmin := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hdenom]
  linarith

end Kantorovich

/-! ### 3. Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section FinTwoWitnesses

/-- **Concrete `Fin 2` witness for indefinite pencil diagonalization and trace minimization**:
for `n = 1, d = 1` and the non-diagonal positive-definite matrix
`A = (1 / 9) • !![289, -260; -260, 244]` (indexed by `Fin 1 ⊕ Fin 1`),
`indefinitePencilEigenvalues₀ 1 1 A 0 = 9 > 0`,
`indefinitePencilEigenvalues₀ 1 1 A 1 = -4 < 0`,
there exists a `J_{1,1}`-orthonormal column `X_*` attaining exact trace equality
`(X_*ᵀ * A * X_*).trace = 4`, matching
`-(∑ j : Fin 1, indefinitePencilEigenvalues₀ 1 1 A ⟨1 + j.1, by omega⟩) = 4`,
and a strictly suboptimal `J_{1,1}`-orthonormal column `X₀` with `4 < (X₀ᵀ * A * X₀).trace`. -/
theorem exists_indefinitePencil_witness_fin_two :
    ∃ A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ,
      A.PosDef ∧
      A (Sum.inl 0) (Sum.inr 0) ≠ 0 ∧
      indefinitePencilEigenvalues₀ 1 1 A 0 = 9 ∧
      indefinitePencilEigenvalues₀ 1 1 A 1 = -4 ∧
      (∃ X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ,
        Xᵀ * indefiniteSignature 1 1 * X = -1 ∧
        (Xᵀ * A * X).trace =
          -(∑ j : Fin 1, indefinitePencilEigenvalues₀ 1 1 A ⟨1 + j.val, by omega⟩)) ∧
      (∃ X₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ,
        X₀ᵀ * indefiniteSignature 1 1 * X₀ = -1 ∧
        -(∑ j : Fin 1, indefinitePencilEigenvalues₀ 1 1 A ⟨1 + j.val, by omega⟩) <
          (X₀ᵀ * A * X₀).trace) := by
  let A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.of fun r c ↦ match r, c with
      | Sum.inl _, Sum.inl _ => 289 / 9
      | Sum.inl _, Sum.inr _ => -260 / 9
      | Sum.inr _, Sum.inl _ => -260 / 9
      | Sum.inr _, Sum.inr _ => 244 / 9
  have hA_symm : A.IsSymm := by
    ext (r | r) (c | c) <;> fin_cases r <;> fin_cases c <;> simp [A]
  have hA_pos : A.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hA_symm) fun x hx ↦ ?_
    have hxne : x (Sum.inl 0) ≠ 0 ∨ x (Sum.inr 0) ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hx
      ext z
      rcases z with i | j
      · fin_cases i; simp [hboth.1]
      · fin_cases j; simp [hboth.2]
    have hquad :
        star x ⬝ᵥ (A *ᵥ x) =
          9 * ((5 / 3 : ℝ) * x (Sum.inl 0) - (4 / 3 : ℝ) * x (Sum.inr 0)) ^ 2 +
            4 * (-(4 / 3 : ℝ) * x (Sum.inl 0) + (5 / 3 : ℝ) * x (Sum.inr 0)) ^ 2 := by
      simp [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, A]
      ring
    rw [hquad]
    have hlin_ne :
        (5 / 3 : ℝ) * x (Sum.inl 0) - (4 / 3 : ℝ) * x (Sum.inr 0) ≠ 0 ∨
          -(4 / 3 : ℝ) * x (Sum.inl 0) + (5 / 3 : ℝ) * x (Sum.inr 0) ≠ 0 := by
      by_contra h0
      push Not at h0
      rcases hxne with h1 | h2
      · exact h1 (by linarith)
      · exact h2 (by linarith)
    rcases hlin_ne with h1 | h2
    · positivity
    · positivity
  have hchar :
      (CFC.sqrt A * indefiniteSignature 1 1 * (CFC.sqrt A)ᵀ).charpoly =
        (Polynomial.X - Polynomial.C (9 : ℝ)) * (Polynomial.X - Polynomial.C (-4 : ℝ)) := by
    have hST : (CFC.sqrt A)ᵀ = CFC.sqrt A :=
      ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian).isSymm.eq
    rw [hST, ← charpoly_indefiniteSignature_mul_eq hA_pos.posSemidef]
    let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
      { toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
        invFun := fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr 0
        left_inv := by
          rintro (i | j)
          · fin_cases i; rfl
          · fin_cases j; rfl
        right_inv := by intro i; fin_cases i <;> rfl }
    rw [← Matrix.charpoly_reindex e (indefiniteSignature 1 1 * A)]
    have hmat :
        Matrix.reindex e e (indefiniteSignature 1 1 * A) =
          !![(289 / 9 : ℝ), -260 / 9; 260 / 9, -244 / 9] := by
      ext i j
      fin_cases i
      · fin_cases j
        · simp [e, Matrix.mul_apply, Fintype.sum_sum_type, A]
        · simp [e, Matrix.mul_apply, Fintype.sum_sum_type, A]
      · fin_cases j
        · simp [e, Matrix.mul_apply, Fintype.sum_sum_type, A]; norm_num
        · simp [e, Matrix.mul_apply, Fintype.sum_sum_type, A]; norm_num
    rw [hmat, Matrix.charpoly_fin_two]
    have htr : !![(289 / 9 : ℝ), -260 / 9; 260 / 9, -244 / 9] 0 0 +
        !![(289 / 9 : ℝ), -260 / 9; 260 / 9, -244 / 9] 1 1 = 5 := by norm_num
    have hdet : !![(289 / 9 : ℝ), -260 / 9; 260 / 9, -244 / 9] 0 0 *
        !![(289 / 9 : ℝ), -260 / 9; 260 / 9, -244 / 9] 1 1 -
        !![(289 / 9 : ℝ), -260 / 9; 260 / 9, -244 / 9] 0 1 *
        !![(289 / 9 : ℝ), -260 / 9; 260 / 9, -244 / 9] 1 0 = -36 := by norm_num
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, htr, hdet]
    rw [sub_mul, mul_sub, mul_sub, ← sq, ← Polynomial.C_mul, Polynomial.C_neg]
    norm_num
    have hC : Polynomial.C (4 : ℝ) - Polynomial.C 9 = -Polynomial.C (5 : ℝ) := by
      rw [← Polynomial.C_sub]
      norm_num
    calc
      Polynomial.X ^ 2 - Polynomial.C (5 : ℝ) * Polynomial.X + -Polynomial.C 36
        = Polynomial.X ^ 2 + (Polynomial.C (4 : ℝ) - Polynomial.C 9) * Polynomial.X +
            -Polynomial.C 36 := by rw [hC]; ring
      _ = Polynomial.X ^ 2 + Polynomial.C (4 : ℝ) * Polynomial.X -
            (Polynomial.C (9 : ℝ) * Polynomial.X + Polynomial.C 36) := by ring
  let H := CFC.sqrt A * indefiniteSignature 1 1 * (CFC.sqrt A)ᵀ
  let hH := isHermitian_mul_mul_transpose (CFC.sqrt A) (isHermitian_indefiniteSignature 1 1)
  have hroots : H.charpoly.roots = ({(9 : ℝ), -4} : Multiset ℝ) := by
    rw [hchar, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero (9 : ℝ)) (Polynomial.X_sub_C_ne_zero (-4 : ℝ))),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp
  have hsort_list : ({(9 : ℝ), -4} : Multiset ℝ).sort (· ≥ ·) = [9, -4] := by
    rw [Multiset.insert_eq_cons, Multiset.sort_cons, Multiset.sort_singleton]
    simp only [ge_iff_le]
    norm_num
  have hsort : List.ofFn hH.eigenvalues₀ = [9, -4] := by
    have hs := hH.sort_roots_charpoly_eq_eigenvalues₀
    rw [show (CFC.sqrt A * indefiniteSignature 1 1 * (CFC.sqrt A)ᵀ).charpoly.roots =
      ({(9 : ℝ), -4} : Multiset ℝ) from hroots] at hs
    simp only [RCLike.re_to_real, Multiset.map_id', hsort_list] at hs
    exact hs.symm
  have heig0 : indefinitePencilEigenvalues₀ 1 1 A 0 = 9 := by
    have h0 := congrArg (fun l : List ℝ ↦ l[0]?) hsort
    simpa [indefinitePencilEigenvalues₀_def] using h0
  have heig1 : indefinitePencilEigenvalues₀ 1 1 A 1 = -4 := by
    have h1 := congrArg (fun l : List ℝ ↦ l[1]?) hsort
    simpa [indefinitePencilEigenvalues₀_def] using h1
  let X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
    Matrix.of fun r _ ↦ match r with
      | Sum.inl _ => 4 / 3
      | Sum.inr _ => 5 / 3
  have hX : Xᵀ * indefiniteSignature 1 1 * X = -1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [X, Matrix.mul_apply, Fintype.sum_sum_type, Function.swap]
    norm_num
  have hX_tr : (Xᵀ * A * X).trace = 4 := by
    simp [Matrix.trace, X, A, Matrix.mul_apply, Fintype.sum_sum_type, Function.swap]
    norm_num
  let X₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
    Matrix.of fun r _ ↦ match r with
      | Sum.inl _ => 0
      | Sum.inr _ => 1
  have hX₀ : X₀ᵀ * indefiniteSignature 1 1 * X₀ = -1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [X₀, Matrix.mul_apply, Fintype.sum_sum_type, Function.swap]
  have hX₀_tr : (X₀ᵀ * A * X₀).trace = 244 / 9 := by
    simp [Matrix.trace, X₀, A, Matrix.mul_apply, Fintype.sum_sum_type, Function.swap]
  have hsum : -(∑ j : Fin 1, indefinitePencilEigenvalues₀ 1 1 A ⟨1 + j.val, by omega⟩) = 4 := by
    simp [heig1]
  refine ⟨A, hA_pos, by norm_num [A], heig0, heig1, ⟨X, hX, hX_tr.trans hsum.symm⟩,
    ⟨X₀, hX₀, by rw [hsum, hX₀_tr]; norm_num⟩⟩

/-- **Concrete `Fin 2` witness for hyperbolic CS decomposition and perturbation obstruction**:
for `n = 2, d = 2`, there exists an explicit non-diagonal `J_{2,2}`-isometric matrix
`X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ` (`Xᵀ * J_{2,2} * X = -1`) admitting a hyperbolic CS
factorization with strictly positive hyperbolic singular values `s = ![3 / 4, 5 / 12]`, while its
rescaled perturbation `(2 : ℝ) • X` fails `((2 : ℝ) • X)ᵀ * J_{2,2} * ((2 : ℝ) • X) = -1`. -/
theorem exists_hyperbolicCS_witness_fin_two :
    ∃ (X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ)
      (Q Z P : Matrix (Fin 2) (Fin 2) ℝ) (s c : Fin 2 → ℝ),
      Xᵀ * indefiniteSignature 2 2 * X = -1 ∧
      Qᵀ * Q = 1 ∧ Zᵀ * Z = 1 ∧ Pᵀ * P = 1 ∧
      (∀ i, c i ^ 2 - s i ^ 2 = 1) ∧ (∀ i, 0 < s i) ∧ (∀ i, 1 < c i) ∧
      X = Matrix.fromBlocks P 0 0 Q * Matrix.fromRows (diagonal s) (diagonal c) * Zᵀ ∧
      ((2 : ℝ) • X)ᵀ * indefiniteSignature 2 2 * ((2 : ℝ) • X) ≠ -1 := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, -4 / 5; 4 / 5, 3 / 5]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![4 / 5, -3 / 5; 3 / 5, 4 / 5]
  let Z : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 13, 12 / 13; -12 / 13, 5 / 13]
  let s : Fin 2 → ℝ := ![3 / 4, 5 / 12]
  let c : Fin 2 → ℝ := ![5 / 4, 13 / 12]
  let X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ :=
    Matrix.fromBlocks P 0 0 Q * Matrix.fromRows (diagonal s) (diagonal c) * Zᵀ
  have hP : Pᵀ * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hQ : Qᵀ * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hZ : Zᵀ * Z = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Z, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hcs : ∀ i, c i ^ 2 - s i ^ 2 = 1 := by
    intro i; fin_cases i <;> simp [c, s] <;> norm_num
  have hs : ∀ i, 0 < s i := by
    intro i; fin_cases i <;> simp [s]
  have hc : ∀ i, 1 < c i := by
    intro i; fin_cases i <;> simp [c] <;> norm_num
  have hX : Xᵀ * indefiniteSignature 2 2 * X = -1 :=
    hyperbolicCS_converse hQ hZ hP hcs rfl
  have hpert : ((2 : ℝ) • X)ᵀ * indefiniteSignature 2 2 * ((2 : ℝ) • X) ≠ -1 := by
    intro heq
    have h4 : ((2 : ℝ) • X)ᵀ * indefiniteSignature 2 2 * ((2 : ℝ) • X) =
        (4 : ℝ) • (Xᵀ * indefiniteSignature 2 2 * X) := by
      simp only [transpose_smul, smul_mul, Matrix.mul_smul, smul_smul]
      norm_num
    rw [h4, hX] at heq
    have h00 := congrFun (congrFun heq 0) 0
    norm_num at h00
  exact ⟨X, Q, Z, P, s, c, hX, hQ, hZ, hP, hcs, hs, hc, rfl, hpert⟩

/-- **Concrete `Fin 2` sharpness witness for the Kantorovich inequality**:
for the non-diagonal positive-definite matrix `M = !![2, 1; 1, 2]` with extremal eigenvalues
`λ_min(M) = 1` and `λ_max(M) = 3`, the vector `x_eq = ![1, 0]` achieves exact equality
`(x_eq ⬝ᵥ (M *ᵥ x_eq)) * (x_eq ⬝ᵥ (M⁻¹ *ᵥ x_eq)) =
  (λ_max(M) + λ_min(M)) ^ 2 / (4 * λ_max(M) * λ_min(M)) * (x_eq ⬝ᵥ x_eq) ^ 2 = 4 / 3`,
while the eigenvector `x_strict = ![1, 1]` yields strict inequality `4 < 16 / 3`. -/
theorem kantorovich_sharpness_witness_fin_two :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.PosDef) (x_eq x_strict : Fin 2 → ℝ),
      M 0 1 ≠ 0 ∧
      hM.isSymm.minEigenvalue = 1 ∧
      hM.isSymm.maxEigenvalue = 3 ∧
      (x_eq ⬝ᵥ (M *ᵥ x_eq)) * (x_eq ⬝ᵥ (M⁻¹ *ᵥ x_eq)) =
        (hM.isSymm.maxEigenvalue + hM.isSymm.minEigenvalue) ^ 2 /
          (4 * hM.isSymm.maxEigenvalue * hM.isSymm.minEigenvalue) * (x_eq ⬝ᵥ x_eq) ^ 2 ∧
      (x_strict ⬝ᵥ (M *ᵥ x_strict)) * (x_strict ⬝ᵥ (M⁻¹ *ᵥ x_strict)) <
        (hM.isSymm.maxEigenvalue + hM.isSymm.minEigenvalue) ^ 2 /
          (4 * hM.isSymm.maxEigenvalue * hM.isSymm.minEigenvalue) * (x_strict ⬝ᵥ x_strict) ^ 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
  have hM_symm : M.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hM : M.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hM_symm) fun x hx ↦ ?_
    have hquad : star x ⬝ᵥ (M *ᵥ x) = x 0 ^ 2 + (x 0 + x 1) ^ 2 + x 1 ^ 2 := by
      simp [M, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    have hxne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hx
      ext i; fin_cases i <;> simp [h0.1, h0.2]
    rcases hxne with h0 | h1 <;> positivity
  have hmin : hM.isSymm.minEigenvalue = 1 := by
    refine le_antisymm ?_ ?_
    · have hv : (![1, -1] : Fin 2 → ℝ) ≠ 0 := by
        intro h0; simpa using congrFun h0 0
      have heig : M *ᵥ (![1, -1] : Fin 2 → ℝ) = (1 : ℝ) • ![1, -1] := by
        ext i; fin_cases i <;> simp [M, mulVec] <;> norm_num
      exact (hM.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).1
    · refine hM.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
      have hdiff : c ⬝ᵥ (M *ᵥ c) - 1 * (c ⬝ᵥ c) = (c 0 + c 1) ^ 2 := by
        simp [M, dotProduct, mulVec, Fin.sum_univ_two]
        ring
      linarith [sq_nonneg (c 0 + c 1)]
  have hmax : hM.isSymm.maxEigenvalue = 3 := by
    refine le_antisymm ?_ ?_
    · refine hM.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
      have hdiff : 3 * (c ⬝ᵥ c) - c ⬝ᵥ (M *ᵥ c) = (c 0 - c 1) ^ 2 := by
        simp [M, dotProduct, mulVec, Fin.sum_univ_two]
        ring
      linarith [sq_nonneg (c 0 - c 1)]
    · have hv : (![1, 1] : Fin 2 → ℝ) ≠ 0 := by
        intro h0; simpa using congrFun h0 0
      have heig : M *ᵥ (![1, 1] : Fin 2 → ℝ) = (3 : ℝ) • ![1, 1] := by
        ext i; fin_cases i <;> simp [M, mulVec] <;> norm_num
      exact (hM.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).2
  have hMinv : M⁻¹ = !![2 / 3, -1 / 3; -1 / 3, 2 / 3] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  let x_eq : Fin 2 → ℝ := ![1, 0]
  let x_strict : Fin 2 → ℝ := ![1, 1]
  refine ⟨M, hM, x_eq, x_strict, by norm_num [M], hmin, hmax, ?_, ?_⟩
  · rw [hmin, hmax, hMinv]
    simp [M, x_eq, dotProduct, mulVec, Fin.sum_univ_two]
    norm_num
  · rw [hmin, hmax, hMinv]
    simp [M, x_strict, dotProduct, mulVec, Fin.sum_univ_two]
    norm_num

end FinTwoWitnesses

end Matrix
