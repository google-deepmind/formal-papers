module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Frobenius Norm Perturbation Bounds for Matrix Moduli

This module establishes Frobenius-norm Lipschitz estimates for the positive semidefinite matrix
modulus $|X| = (X^\top X)^{1/2}$ (`CFC.sqrt (Xᵀ * X)`) on real matrices:

1. `Matrix.cfc_sqrt_fromBlocks_zero`: `CFC.sqrt` distributes over block-diagonal matrices with
   positive semidefinite diagonal blocks.
2. `Matrix.frobenius_norm_cfc_sqrt_transpose_mul_self_sub_le`: `1`-Lipschitz continuity of the
   matrix modulus on symmetric real matrices in the Frobenius norm,
   `‖CFC.sqrt (Aᵀ * A) - CFC.sqrt (Bᵀ * B)‖ ≤ ‖A - B‖`.
3. `Matrix.frobenius_norm_cfc_sqrt_transpose_mul_self_sub_le_sqrt_two_mul`: Jordan–Wielandt
   block-dilation extension to arbitrary rectangular real matrices `M, M' : Matrix m n ℝ`, yielding
   `‖CFC.sqrt (Mᵀ * M) - CFC.sqrt (M'ᵀ * M')‖ ≤ Real.sqrt 2 * ‖M - M'‖`.
4. `Matrix.frobenius_norm_cfc_sqrt_finTwo_sharp`: concrete `2 × 2` witness showing that the
   symmetric Frobenius Lipschitz constant `1` is sharp.

All declarations are proved under standard Lean axioms.

## References

* Uliana Parkina, Askar Tsyganov, Sergei Kudriashov, Sergey Samsonov, Maxim Rakhuba, *Fast
  Differentiable SVD on GPU via Polar Decomposition*, arXiv:2609.32505 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open scoped Matrix.Norms.Frobenius MatrixOrder

namespace Matrix

local instance instNonUnitalCFCMatrixModulus {ι : Type*} [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint := by
  classical
  infer_instance

private theorem frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) : ‖X‖ ^ 2 = ∑ i, ∑ j, (X i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (X i j)).symm

private theorem frobenius_norm_sq_sub_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (X Y : Matrix m n ℝ) : ‖X - Y‖ ^ 2 = ∑ i, ∑ j, (X i j - Y i j) ^ 2 :=
  frobenius_norm_sq_eq_sum_sq (X - Y)

private theorem frobenius_norm_sq_orthogonal_mul_mul {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {U : Matrix m m ℝ} {V : Matrix n n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (X : Matrix m n ℝ) :
    ‖U * X * Vᵀ‖ ^ 2 = ‖X‖ ^ 2 := by
  have h1 : ‖U * X * Vᵀ‖ ^ 2 = ((U * X * Vᵀ) * (U * X * Vᵀ)ᵀ).trace := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      Matrix.frobenius_norm_sq_eq_trace (U * X * Vᵀ)
  have h2 : ‖X‖ ^ 2 = (X * Xᵀ).trace := by
    simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.frobenius_norm_sq_eq_trace X
  rw [h1, h2]
  have hgram : (U * X * Vᵀ) * (U * X * Vᵀ)ᵀ = U * (X * Xᵀ) * Uᵀ := by
    calc (U * X * Vᵀ) * (U * X * Vᵀ)ᵀ
        = U * X * (Vᵀ * V) * Xᵀ * Uᵀ := by
            simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = U * (X * Xᵀ) * Uᵀ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hgram, trace_mul_cycle, hU, Matrix.one_mul]

private theorem cfc_sqrt_transpose_mul_self_of_orthogonal_diag {N : Type*} [Fintype N]
    [DecidableEq N] {A U : Matrix N N ℝ} {a : N → ℝ} (hU_left : Uᵀ * U = 1)
    (hA_eq : A = U * diagonal a * Uᵀ) :
    CFC.sqrt (Aᵀ * A) = U * diagonal (fun i ↦ |a i|) * Uᵀ := by
  have ha_nonneg : (0 : Matrix N N ℝ) ≤ Aᵀ * A := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact star_mul_self_nonneg A
  let S : Matrix N N ℝ := U * diagonal (fun i ↦ Real.sqrt |a i|)
  have hS_sq : S * Sᵀ = U * diagonal (fun i ↦ |a i|) * Uᵀ := by
    calc S * Sᵀ
        = U * (diagonal (fun i ↦ Real.sqrt |a i|) * diagonal (fun i ↦ Real.sqrt |a i|)) * Uᵀ := by
            simp only [S, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ |a i|) * Uᵀ := by
            rw [diagonal_mul_diagonal]
            have hdiag : (fun i ↦ Real.sqrt |a i| * Real.sqrt |a i|) = fun i ↦ |a i| :=
              funext fun i ↦ Real.mul_self_sqrt (abs_nonneg (a i))
            rw [hdiag]
  have hb_nonneg : (0 : Matrix N N ℝ) ≤ U * diagonal (fun i ↦ |a i|) * Uᵀ := by
    rw [← hS_sq, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact mul_star_self_nonneg S
  rw [CFC.sqrt_eq_iff _ _ ha_nonneg hb_nonneg]
  have hA_symm : Aᵀ = A := by
    rw [hA_eq]
    simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  rw [hA_symm, hA_eq]
  calc (U * diagonal (fun i ↦ |a i|) * Uᵀ) * (U * diagonal (fun i ↦ |a i|) * Uᵀ)
      = U * (diagonal (fun i ↦ |a i|) * (Uᵀ * U) * diagonal (fun i ↦ |a i|)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i ↦ |a i| * |a i|) * Uᵀ := by
          rw [hU_left, Matrix.mul_one, diagonal_mul_diagonal]
    _ = U * diagonal (fun i ↦ a i * a i) * Uᵀ := by
          have hdiag : (fun i ↦ |a i| * |a i|) = fun i ↦ a i * a i :=
            funext fun i ↦ abs_mul_abs_self (a i)
          rw [hdiag]
    _ = U * (diagonal a * (Uᵀ * U) * diagonal a) * Uᵀ := by
          rw [hU_left, Matrix.mul_one, diagonal_mul_diagonal]
    _ = (U * diagonal a * Uᵀ) * (U * diagonal a * Uᵀ) := by
          simp only [Matrix.mul_assoc]

private theorem transpose_cfc_sqrt {ι : Type*} [Fintype ι] (X : Matrix ι ι ℝ) :
    (CFC.sqrt X)ᵀ = CFC.sqrt X := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq

private theorem transpose_mul_self_nonneg {p q : Type*} [Fintype p] [Finite q]
    (X : Matrix p q ℝ) : (0 : Matrix q q ℝ) ≤ Xᵀ * X := by
  have := Fintype.ofFinite q
  exact nonneg_iff_posSemidef.mpr (by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X)

/-- The matrix square root `CFC.sqrt` distributes over block-diagonal matrices with positive
semidefinite diagonal blocks. -/
theorem cfc_sqrt_fromBlocks_zero {m n : Type*} [Fintype m] [Fintype n]
    {P : Matrix m m ℝ} {Q : Matrix n n ℝ}
    (hP : (0 : Matrix m m ℝ) ≤ P) (hQ : (0 : Matrix n n ℝ) ≤ Q) :
    CFC.sqrt (fromBlocks P 0 0 Q) = fromBlocks (CFC.sqrt P) 0 0 (CFC.sqrt Q) := by
  classical
  let S : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks (CFC.sqrt P) 0 0 (CFC.sqrt Q)
  have hS_symm : Sᵀ = S := by
    simp only [S, fromBlocks_transpose, transpose_cfc_sqrt, transpose_zero]
  have hS_sq : Sᵀ * S = fromBlocks P 0 0 Q := by
    rw [hS_symm]
    simp only [S, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      CFC.sqrt_mul_sqrt_self P hP, CFC.sqrt_mul_sqrt_self Q hQ]
  have hPQ_nonneg : (0 : Matrix (m ⊕ n) (m ⊕ n) ℝ) ≤ fromBlocks P 0 0 Q := by
    rw [← hS_sq, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact star_mul_self_nonneg S
  let R : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
    fromBlocks (CFC.sqrt (CFC.sqrt P)) 0 0 (CFC.sqrt (CFC.sqrt Q))
  have hR_sq : Rᵀ * R = S := by
    simp only [R, S, fromBlocks_transpose, transpose_cfc_sqrt, transpose_zero, fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      CFC.sqrt_mul_sqrt_self (CFC.sqrt P) (CFC.sqrt_nonneg P),
      CFC.sqrt_mul_sqrt_self (CFC.sqrt Q) (CFC.sqrt_nonneg Q)]
  have hS_nonneg : (0 : Matrix (m ⊕ n) (m ⊕ n) ℝ) ≤ S := by
    rw [← hR_sq, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact star_mul_self_nonneg R
  rw [CFC.sqrt_eq_iff _ _ hPQ_nonneg hS_nonneg, ← hS_sq, hS_symm]

private theorem frobenius_norm_cfc_sqrt_transpose_mul_self_sub_le_aux
    {N : Type*} [Fintype N] [DecidableEq N] {A B : Matrix N N ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    ‖CFC.sqrt (Aᵀ * A) - CFC.sqrt (Bᵀ * B)‖ ≤ ‖A - B‖ := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have hBh : B.IsHermitian := isHermitian_iff_isSymm.mpr hB
  let U : Matrix N N ℝ := (hAh.eigenvectorUnitary : Matrix N N ℝ)
  let V : Matrix N N ℝ := (hBh.eigenvectorUnitary : Matrix N N ℝ)
  let a : N → ℝ := hAh.eigenvalues
  let b : N → ℝ := hBh.eigenvalues
  have hU_left : Uᵀ * U = 1 := by
    simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.mp hAh.eigenvectorUnitary.property
  have hU_right : U * Uᵀ = 1 := by
    simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff.mp hAh.eigenvectorUnitary.property
  have hV_left : Vᵀ * V = 1 := by
    simpa only [V, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.mp hBh.eigenvectorUnitary.property
  have hV_right : V * Vᵀ = 1 := by
    simpa only [V, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff.mp hBh.eigenvectorUnitary.property
  have hA_spec : A = U * diagonal a * Uᵀ := by
    simpa only [U, a, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq] using hAh.spectral_theorem
  have hB_spec : B = V * diagonal b * Vᵀ := by
    simpa only [V, b, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq] using hBh.spectral_theorem
  let Q : Matrix N N ℝ := Uᵀ * V
  have hsandwich (d₁ d₂ : N → ℝ) :
      U * diagonal d₁ * Uᵀ - V * diagonal d₂ * Vᵀ =
        U * (diagonal d₁ * Q - Q * diagonal d₂) * Vᵀ :=
    calc U * diagonal d₁ * Uᵀ - V * diagonal d₂ * Vᵀ
        = U * diagonal d₁ * Uᵀ * (V * Vᵀ) - (U * Uᵀ) * (V * diagonal d₂ * Vᵀ) := by
            rw [hV_right, hU_right, Matrix.mul_one, Matrix.one_mul]
      _ = U * (diagonal d₁ * (Uᵀ * V)) * Vᵀ - U * ((Uᵀ * V) * diagonal d₂) * Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (diagonal d₁ * Q - Q * diagonal d₂) * Vᵀ := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  have hAB_sandwich : A - B = U * (diagonal a * Q - Q * diagonal b) * Vᵀ := by
    rw [hA_spec, hB_spec, hsandwich]
  have hmod_sandwich : CFC.sqrt (Aᵀ * A) - CFC.sqrt (Bᵀ * B) =
      U * (diagonal (fun i ↦ |a i|) * Q - Q * diagonal (fun i ↦ |b i|)) * Vᵀ := by
    rw [cfc_sqrt_transpose_mul_self_of_orthogonal_diag hU_left hA_spec,
      cfc_sqrt_transpose_mul_self_of_orthogonal_diag hV_left hB_spec, hsandwich]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hmod_sandwich, hAB_sandwich,
    frobenius_norm_sq_orthogonal_mul_mul hU_left hV_left,
    frobenius_norm_sq_orthogonal_mul_mul hU_left hV_left,
    frobenius_norm_sq_sub_eq_sum_sq, frobenius_norm_sq_sub_eq_sum_sq]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [diagonal_mul, mul_diagonal, diagonal_mul, mul_diagonal,
    show |a i| * Q i j - Q i j * |b j| = (|a i| - |b j|) * Q i j by ring,
    show a i * Q i j - Q i j * b j = (a i - b j) * Q i j by ring, mul_pow, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg (Q i j))
  rw [← sq_abs (|a i| - |b j|), ← sq_abs (a i - b j)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le (a i) (b j)) 2

/-- **Symmetric modulus Frobenius Lipschitz inequality.** For symmetric real matrices `A` and `B`,
the matrix modulus `|A| = CFC.sqrt (Aᵀ * A)` is `1`-Lipschitz with respect to the Frobenius norm:
`‖CFC.sqrt (Aᵀ * A) - CFC.sqrt (Bᵀ * B)‖ ≤ ‖A - B‖`. -/
theorem frobenius_norm_cfc_sqrt_transpose_mul_self_sub_le
    {N : Type*} [Fintype N] {A B : Matrix N N ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    ‖CFC.sqrt (Aᵀ * A) - CFC.sqrt (Bᵀ * B)‖ ≤ ‖A - B‖ := by
  classical
  exact frobenius_norm_cfc_sqrt_transpose_mul_self_sub_le_aux hA hB

/-- **Rectangular Jordan–Wielandt modulus Frobenius Lipschitz bound.** For arbitrary rectangular
real matrices `M, M' : Matrix m n ℝ`, the right polar factor `CFC.sqrt (Mᵀ * M)` satisfies
`‖CFC.sqrt (Mᵀ * M) - CFC.sqrt (M'ᵀ * M')‖ ≤ √2 * ‖M - M'‖` in the Frobenius norm. -/
theorem frobenius_norm_cfc_sqrt_transpose_mul_self_sub_le_sqrt_two_mul
    {m n : Type*} [Fintype m] [Fintype n]
    (M M' : Matrix m n ℝ) :
    ‖CFC.sqrt (Mᵀ * M) - CFC.sqrt (M'ᵀ * M')‖ ≤ Real.sqrt 2 * ‖M - M'‖ := by
  classical
  let S : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks 0 M Mᵀ 0
  let S' : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks 0 M' M'ᵀ 0
  have hS : S.IsSymm := by
    simp only [IsSymm, S, fromBlocks_transpose, transpose_zero, transpose_transpose]
  have hS' : S'.IsSymm := by
    simp only [IsSymm, S', fromBlocks_transpose, transpose_zero, transpose_transpose]
  have hS_sq : Sᵀ * S = fromBlocks (M * Mᵀ) 0 0 (Mᵀ * M) := by
    rw [hS.eq]
    simp only [S, fromBlocks_multiply, Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero]
  have hS'_sq : S'ᵀ * S' = fromBlocks (M' * M'ᵀ) 0 0 (M'ᵀ * M') := by
    rw [hS'.eq]
    simp only [S', fromBlocks_multiply, Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero]
  have hlip := frobenius_norm_cfc_sqrt_transpose_mul_self_sub_le hS hS'
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
  have hMMt : (0 : Matrix m m ℝ) ≤ M * Mᵀ := by
    simpa only [transpose_transpose] using transpose_mul_self_nonneg Mᵀ
  have hM'M't : (0 : Matrix m m ℝ) ≤ M' * M'ᵀ := by
    simpa only [transpose_transpose] using transpose_mul_self_nonneg M'ᵀ
  rw [hS_sq, hS'_sq, cfc_sqrt_fromBlocks_zero hMMt (transpose_mul_self_nonneg M),
    cfc_sqrt_fromBlocks_zero hM'M't (transpose_mul_self_nonneg M')] at hsq
  have hlhs : ‖CFC.sqrt (Mᵀ * M) - CFC.sqrt (M'ᵀ * M')‖ ^ 2 ≤
      ‖fromBlocks (CFC.sqrt (M * Mᵀ)) 0 0 (CFC.sqrt (Mᵀ * M)) -
        fromBlocks (CFC.sqrt (M' * M'ᵀ)) 0 0 (CFC.sqrt (M'ᵀ * M'))‖ ^ 2 := by
    rw [frobenius_norm_sq_sub_eq_sum_sq, frobenius_norm_sq_sub_eq_sum_sq]
    simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, sub_self, zero_pow two_ne_zero, Finset.sum_const_zero,
      add_zero, zero_add]
    have hnonneg : 0 ≤ ∑ i : m, ∑ j : m,
        (CFC.sqrt (M * Mᵀ) i j - CFC.sqrt (M' * M'ᵀ) i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith only [hnonneg]
  have hrhs : ‖S - S'‖ ^ 2 = (Real.sqrt 2 * ‖M - M'‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), frobenius_norm_sq_sub_eq_sum_sq,
      frobenius_norm_sq_sub_eq_sum_sq]
    simp only [S, S', Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, transpose_apply, sub_self, zero_pow two_ne_zero,
      Finset.sum_const_zero, add_zero, zero_add]
    rw [Finset.sum_comm (f := fun j i ↦ (M i j - M' i j) ^ 2), two_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ((hlhs.trans hsq).trans_eq hrhs)

/-- **Sharpness witness for the symmetric modulus Frobenius Lipschitz constant `1`.**
On `Matrix (Fin 2) (Fin 2) ℝ`, the symmetric matrices `A = Matrix.of ![![1, 0], ![0, 0]]` and
`B = 0` are distinct and attain exact equality
`‖CFC.sqrt (Aᵀ * A) - CFC.sqrt (Bᵀ * B)‖ = ‖A - B‖ = 1`. -/
theorem frobenius_norm_cfc_sqrt_finTwo_sharp :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 0
    A.IsSymm ∧ B.IsSymm ∧ A ≠ B ∧
      ‖CFC.sqrt (Aᵀ * A) - CFC.sqrt (Bᵀ * B)‖ = 1 ∧ ‖A - B‖ = 1 := by
  intro A B
  have hAsymm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hAneB : A ≠ B := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h; simp [A, B] at h00
  have hA_sq : A * A = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hA_sq_tr : Aᵀ * A = A := by rw [hAsymm.eq, hA_sq]
  have hA_nonneg : (0 : Matrix (Fin 2) (Fin 2) ℝ) ≤ A :=
    hA_sq_tr ▸ transpose_mul_self_nonneg A
  have hsqrtA : CFC.sqrt (Aᵀ * A) = A := by
    rw [hA_sq_tr]; exact (CFC.sqrt_eq_iff A A hA_nonneg hA_nonneg).mpr hA_sq
  have hnormA : ‖A‖ = 1 := (sq_eq_sq₀ (norm_nonneg A) zero_le_one).mp <| by
    rw [frobenius_norm_sq_eq_sum_sq]; simp [A, Fin.sum_univ_two]
  exact ⟨hAsymm, isSymm_zero, hAneB, by simp [B, hsqrtA, hnormA], by simp [B, hnormA]⟩

end Matrix
