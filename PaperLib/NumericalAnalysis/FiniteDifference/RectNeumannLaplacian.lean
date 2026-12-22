module

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian2D

import Mathlib.Algebra.Order.Star.Real

/-!
# Regularized Two-Dimensional Neumann Normal-Equation Solvers

Building on the rectangular two-dimensional finite-difference Neumann Laplacian
`Matrix.rectNeumannLaplacian2D` and its orthonormal two-dimensional Discrete Cosine Transform
Type II (DCT-II) diagonalization `Matrix.rectDctTwoMatrix2D` developed in
`PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian2D`, this module develops the
regularized normal-equation operator `1 + η • (L₂ᵀ * L₂)` and its closed-form spectral solver
uniformly across all grid dimensions `m n : ℕ`:

1. **Regularized normal operator and closed-form DCT-II solver**:
   `Matrix.rectNeumannNormalOp m n η = 1 + η • (L_{m,n}ᵀ * L_{m,n})`, exact spectral
   diagonalization `1 + η • (L_{m,n}ᵀ * L_{m,n}) = C_{m,n} * diagonal (1 + η * λ_k^2) * C_{m,n}ᵀ`,
   positive definiteness and invertibility for all `0 ≤ η`, and closed-form solution
   `rectNeumannNormalOp m n η *ᵥ x = b ↔`
   `x = C_{m,n} *ᵥ (fun k ↦ (1 + η * λ_k^2)⁻¹ * (C_{m,n}ᵀ *ᵥ b) k)`.
2. **Concrete non-vacuity and sharpness checks**:
   explicit `Fin 2` matrix forms for `neumannLaplacian1D 2` and `dctTwoMatrix 2`, non-positivity
   of `rectNeumannLaplacian2D 2 2`, positive definiteness of `rectNeumannNormalOp 2 2 1` and
   `rectNeumannNormalOp 2 1 1`, and internal sharpness checks of `0 ≤ η` at `η = -1` on
   `Fin 2 × Fin 1`.

## Main declarations

* `Matrix.rectNeumannNormalOp`, `Matrix.rectNeumannNormalOp_def`,
  `Matrix.rectNeumannNormalOp_apply`,
  `Matrix.rectNeumannNormalOp_eq_rectDctTwoMatrix2D_mul_diagonal`,
  `Matrix.posDef_rectNeumannNormalOp`, `Matrix.isUnit_rectNeumannNormalOp`,
  `Matrix.rectNeumannNormalOp_mulVec_solve`: regularized normal operator, spectral factorization,
  positive definiteness, and closed-form solver.
* `Matrix.neumannLaplacian1D_two`, `Matrix.dctTwoMatrix_two`,
  `Matrix.not_posDef_rectNeumannLaplacian2D_two`, `Matrix.posDef_rectNeumannNormalOp_two`,
  `Matrix.posDef_rectNeumannNormalOp_two_one`: concrete `Fin 2`, `Fin 2 × Fin 2`, and
  `Fin 2 × Fin 1` non-vacuity and positivity results.

## References

* G. Strang, "The Discrete Cosine Transform", *SIAM Review* **41** (1999), no. 1, 135–147,
  DOI `10.1137/S0036144598336745`.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2013, DOI `10.56021/9781421407944`.
* G. Plonka, D. Potts, G. Steidl, and M. Tasche, *Numerical Fourier Analysis*, Birkhäuser, 2018,
  DOI `10.1007/978-3-030-04306-3`.
* A Buccini, P Díaz de Alba, *A variational non-linear constrained model for the inversion of
  FDEM data*, arXiv:2107.00384 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Regularized Normal Operator and Closed-Form DCT-II Solver -/

section NormalSolver

/-- The 2D regularized Neumann normal operator `1 + η • (L_{2D}ᵀ * L_{2D})`, defined uniformly
for all `m n : ℕ` and `η : ℝ`. -/
def rectNeumannNormalOp (m n : ℕ) (η : ℝ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  1 + η • ((rectNeumannLaplacian2D m n)ᵀ * rectNeumannLaplacian2D m n)

/-- Definitional unfolding of `Matrix.rectNeumannNormalOp`. -/
theorem rectNeumannNormalOp_def (m n : ℕ) (η : ℝ) :
    rectNeumannNormalOp m n η =
      1 + η • ((rectNeumannLaplacian2D m n)ᵀ * rectNeumannLaplacian2D m n) := by
  rfl

/-- Entry formula for `Matrix.rectNeumannNormalOp`. -/
@[simp, grind =]
theorem rectNeumannNormalOp_apply (m n : ℕ) (η : ℝ) (i j : Fin m × Fin n) :
    rectNeumannNormalOp m n η i j =
      (if i = j then (1 : ℝ) else 0) +
        η * ((rectNeumannLaplacian2D m n)ᵀ * rectNeumannLaplacian2D m n) i j := by
  simp [rectNeumannNormalOp_def, Matrix.one_apply]

/-- **Exact 2D DCT-II spectral diagonalization of `Matrix.rectNeumannNormalOp`**:
`1 + η • (L_{2D}ᵀ * L_{2D}) = C_{m,n} * diagonal (fun k ↦ 1 + η * λ_k^2) * C_{m,n}ᵀ`. -/
theorem rectNeumannNormalOp_eq_rectDctTwoMatrix2D_mul_diagonal (m n : ℕ) (η : ℝ) :
    rectNeumannNormalOp m n η =
      rectDctTwoMatrix2D m n *
        diagonal (fun k ↦ 1 + η * rectNeumannLaplacian2DEig m n k ^ 2) *
        (rectDctTwoMatrix2D m n)ᵀ := by
  let C := rectDctTwoMatrix2D m n
  let D := diagonal (rectNeumannLaplacian2DEig m n)
  have hL : rectNeumannLaplacian2D m n = C * D * Cᵀ :=
    rectNeumannLaplacian2D_eq_rectDctTwoMatrix2D_mul_diagonal m n
  have hLtL : (rectNeumannLaplacian2D m n)ᵀ * rectNeumannLaplacian2D m n =
      C * diagonal (fun k ↦ rectNeumannLaplacian2DEig m n k ^ 2) * Cᵀ := by
    rw [(isSymm_rectNeumannLaplacian2D m n).eq, hL]
    calc (C * D * Cᵀ) * (C * D * Cᵀ)
        = C * D * (Cᵀ * C) * D * Cᵀ := by simp only [Matrix.mul_assoc]
      _ = C * (D * D) * Cᵀ := by
          rw [rectDctTwoMatrix2D_transpose_mul_self]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = C * diagonal (fun k ↦ rectNeumannLaplacian2DEig m n k ^ 2) * Cᵀ := by
          dsimp only [D]
          rw [diagonal_mul_diagonal]
          simp only [sq]
  have hone : (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) =
      C * diagonal (fun _ ↦ 1) * Cᵀ := by
    rw [diagonal_one, Matrix.mul_one, rectDctTwoMatrix2D_mul_transpose]
  rw [rectNeumannNormalOp_def, hLtL, hone, ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul,
    ← Matrix.add_mul, ← Matrix.mul_add, ← diagonal_add]
  congr 2

/-- `Matrix.rectNeumannNormalOp m n η` is symmetric positive definite whenever `0 ≤ η`. -/
theorem posDef_rectNeumannNormalOp (m n : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (rectNeumannNormalOp m n η).PosDef := by
  rw [rectNeumannNormalOp_def]
  have hgram : ((rectNeumannLaplacian2D m n)ᵀ * rectNeumannLaplacian2D m n).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (rectNeumannLaplacian2D m n)
  exact PosDef.one.add_posSemidef (hgram.smul hη)

/-- `Matrix.rectNeumannNormalOp m n η` is invertible (`IsUnit`) whenever `0 ≤ η`. -/
theorem isUnit_rectNeumannNormalOp (m n : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    IsUnit (rectNeumannNormalOp m n η) :=
  (posDef_rectNeumannNormalOp m n hη).isUnit

/-- **Closed-form 2D DCT-II normal-equation solver**: for every `0 ≤ η` and `x b`,
`(1 + η • L₂ᵀ L₂) *ᵥ x = b ↔ x = C_{m,n} *ᵥ (fun k ↦ (1 + η * λ_k^2)⁻¹ * (C_{m,n}ᵀ *ᵥ b) k)`. -/
theorem rectNeumannNormalOp_mulVec_solve (m n : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (x b : Fin m × Fin n → ℝ) :
    rectNeumannNormalOp m n η *ᵥ x = b ↔
      x = rectDctTwoMatrix2D m n *ᵥ
        (fun k ↦ (1 + η * rectNeumannLaplacian2DEig m n k ^ 2)⁻¹ *
          ((rectDctTwoMatrix2D m n)ᵀ *ᵥ b) k) := by
  let C := rectDctTwoMatrix2D m n
  let d : Fin m × Fin n → ℝ := fun k ↦ 1 + η * rectNeumannLaplacian2DEig m n k ^ 2
  have hd_ne : ∀ k, d k ≠ 0 := fun k ↦ by
    have : 0 ≤ η * rectNeumannLaplacian2DEig m n k ^ 2 := mul_nonneg hη (sq_nonneg _)
    dsimp [d]; linarith
  have hCT : Cᵀ * C = 1 := rectDctTwoMatrix2D_transpose_mul_self m n
  have hCCt : C * Cᵀ = 1 := rectDctTwoMatrix2D_mul_transpose m n
  have hC_iff : ∀ u v : Fin m × Fin n → ℝ, Cᵀ *ᵥ u = v ↔ u = C *ᵥ v := fun u v ↦
    ⟨fun huv ↦ by rw [← huv, mulVec_mulVec, hCCt, one_mulVec],
     fun huv ↦ by rw [huv, mulVec_mulVec, hCT, one_mulVec]⟩
  have hC_inj : Function.Injective (Cᵀ *ᵥ ·) := fun u v huv ↦ by
    have := congrArg (C *ᵥ ·) huv
    simpa only [mulVec_mulVec, hCCt, one_mulVec] using this
  rw [rectNeumannNormalOp_eq_rectDctTwoMatrix2D_mul_diagonal]
  calc (C * diagonal d * Cᵀ) *ᵥ x = b
      ↔ Cᵀ *ᵥ ((C * diagonal d * Cᵀ) *ᵥ x) = Cᵀ *ᵥ b := hC_inj.eq_iff.symm
    _ ↔ diagonal d *ᵥ (Cᵀ *ᵥ x) = Cᵀ *ᵥ b := by
          rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc Cᵀ, ← Matrix.mul_assoc Cᵀ, hCT,
            Matrix.one_mul]
    _ ↔ Cᵀ *ᵥ x = fun k ↦ (d k)⁻¹ * (Cᵀ *ᵥ b) k := by
          constructor
          · intro h
            ext k
            have hk := congr_fun h k
            rw [mulVec_diagonal] at hk
            rw [← hk, inv_mul_cancel_left₀ (hd_ne k)]
          · intro h
            ext k
            rw [mulVec_diagonal, h, mul_inv_cancel_left₀ (hd_ne k)]
    _ ↔ x = C *ᵥ (fun k ↦ (d k)⁻¹ * (Cᵀ *ᵥ b) k) := hC_iff x _

end NormalSolver

/-! ### 2. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Explicit `Fin 2` matrix form for `Matrix.neumannLaplacian1D 2`:
`L_2 = [[1, -1], [-1, 1]]`. -/
theorem neumannLaplacian1D_two :
    neumannLaplacian1D 2 = Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [neumannLaplacian1D_apply]

/-- Explicit `Fin 2` matrix form for `Matrix.dctTwoMatrix 2`:
`C_2 = (1 / √2) * [[1, 1], [1, -1]]`. -/
theorem dctTwoMatrix_two :
    dctTwoMatrix 2 =
      Matrix.of fun j k : Fin 2 ↦
        if j = 1 ∧ k = 1 then -(1 / Real.sqrt 2) else 1 / Real.sqrt 2 := by
  have hsqrt : Real.sqrt (2 / (2 : ℝ)) = 1 := by norm_num
  have h1div : Real.sqrt (1 / (2 : ℝ)) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  have hcos1 : Real.cos (((2 * 0 + 1) * 1 * Real.pi) / (2 * 2)) = 1 / Real.sqrt 2 := by
    have harg : ((2 * (0 : ℝ) + 1) * 1 * Real.pi) / (2 * 2) = Real.pi / 4 := by ring
    rw [harg, Real.cos_pi_div_four]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  have hcos3 : Real.cos (((2 * 1 + 1) * 1 * Real.pi) / (2 * 2)) = -(1 / Real.sqrt 2) := by
    have harg : ((2 * (1 : ℝ) + 1) * 1 * Real.pi) / (2 * 2) = Real.pi - Real.pi / 4 := by ring
    rw [harg, Real.cos_pi_sub, Real.cos_pi_div_four]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  ext j k
  fin_cases j <;> fin_cases k <;>
    rw [dctTwoMatrix_apply, discreteCosineMode_apply, of_apply] <;> dsimp
  · rw [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one, h1div]
  · rw [Nat.cast_zero, Nat.cast_one, hsqrt, one_mul]
    exact hcos1
  · rw [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one, h1div]
  · rw [Nat.cast_one, hsqrt, one_mul]
    exact hcos3

/-- Sharpness witness on `Fin 2 × Fin 2`: `Matrix.rectNeumannLaplacian2D 2 2` is positive
semidefinite but NOT positive definite, since the nonzero constant vector lies in its kernel. -/
theorem not_posDef_rectNeumannLaplacian2D_two : ¬ (rectNeumannLaplacian2D 2 2).PosDef :=
  not_posDef_neumannLaplacian2D_two

/-- Non-vacuity witness on `Fin 2 × Fin 2`: `Matrix.rectNeumannNormalOp 2 2 1` is symmetric positive
definite. -/
theorem posDef_rectNeumannNormalOp_two : (rectNeumannNormalOp 2 2 1).PosDef :=
  posDef_rectNeumannNormalOp 2 2 zero_le_one

/-- Non-vacuity witness on `Fin 2 × Fin 1`: `Matrix.rectNeumannNormalOp 2 1 1` is symmetric positive
definite. -/
theorem posDef_rectNeumannNormalOp_two_one : (rectNeumannNormalOp 2 1 1).PosDef :=
  posDef_rectNeumannNormalOp 2 1 zero_le_one

private theorem not_posSemidef_rectNeumannNormalOp_neg_witness :
    ¬ (rectNeumannNormalOp 2 1 (-1)).PosSemidef := by
  intro hpsd
  let C := rectDctTwoMatrix2D 2 1
  let e : Fin 2 × Fin 1 → ℝ := Pi.single ((1 : Fin 2), (0 : Fin 1)) (1 : ℝ)
  let v : Fin 2 × Fin 1 → ℝ := C *ᵥ e
  have heig : rectNeumannLaplacian2DEig 2 1 ((1 : Fin 2), (0 : Fin 1)) = 2 := by
    rw [rectNeumannLaplacian2DEig_def, neumannLaplacian1DEig_two_one, neumannLaplacian1DEig_zero,
      add_zero]
  have hCv : Cᵀ *ᵥ v = e := by
    dsimp only [v]; rw [mulVec_mulVec, rectDctTwoMatrix2D_transpose_mul_self, one_mulVec]
  have hMv : rectNeumannNormalOp 2 1 (-1) *ᵥ v = (-3 : ℝ) • v := by
    rw [rectNeumannNormalOp_eq_rectDctTwoMatrix2D_mul_diagonal]
    change (C * diagonal (fun k ↦ 1 + (-1 : ℝ) * rectNeumannLaplacian2DEig 2 1 k ^ 2) * Cᵀ) *ᵥ v =
      (-3 : ℝ) • v
    rw [← mulVec_mulVec, ← mulVec_mulVec, hCv]
    have hdiag : diagonal (fun k ↦ 1 + (-1 : ℝ) * rectNeumannLaplacian2DEig 2 1 k ^ 2) *ᵥ e =
        (-3 : ℝ) • e := by
      ext k
      rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = ((1 : Fin 2), (0 : Fin 1))
      · subst hk; simp only [e, Pi.single_eq_same, heig]; norm_num
      · simp [e, hk]
    rw [hdiag, mulVec_smul]
  have hdot_v : dotProduct v v = 1 := by
    change dotProduct v (C *ᵥ e) = 1
    rw [dotProduct_mulVec, ← mulVec_transpose, hCv]
    simp [e]
  have hnn : 0 ≤ dotProduct v (rectNeumannNormalOp 2 1 (-1) *ᵥ v) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
  rw [hMv, dotProduct_smul, smul_eq_mul, hdot_v] at hnn
  linarith

private theorem not_posDef_rectNeumannNormalOp_neg_witness :
    ¬ (rectNeumannNormalOp 2 1 (-1)).PosDef :=
  fun hpd ↦ not_posSemidef_rectNeumannNormalOp_neg_witness hpd.posSemidef

end Witnesses

end Matrix
