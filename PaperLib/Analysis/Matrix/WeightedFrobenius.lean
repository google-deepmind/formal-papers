/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Matrix.PosDef

/-!
# Right-Weighted Frobenius Norms, Convex Projection, and Elliptic Potential Bounds

For real matrices $A, B \in M_{m \times n}(\mathbb{R})$ and a symmetric positive-semidefinite
column-weight matrix $P \in M_{n \times n}(\mathbb{R})$, this module develops the right-weighted
Frobenius inner product $\langle A, B \rangle_P = \mathrm{tr}(A P B^{\mathrm{T}})$, the associated
weighted quadratic functional $\|A\|_{F, P}^2 = \mathrm{tr}(A P A^{\mathrm{T}})$ and seminorm
$\|A\|_{F, P} = \sqrt{\|A\|_{F, P}^2}$, bilinearity, symmetry, Cauchy--Schwarz and triangle
inequalities, rank-one outer-product identities, existence and the Pythagorean contractive
inequality for projections onto nonempty closed convex sets, and the discounted Gram-matrix
elliptic potential inequality
$\sum_{t < T} z_t^{\mathrm{T}} P_{t+1}^{-1} z_t \le n \log(1 + B^2 / (\varepsilon(1 - \gamma)))
  - n T \log \gamma$.

## Main declarations

- **Definitions**: `Matrix.colWeightedFrobeniusInner`, `Matrix.colWeightedFrobeniusNormSq`,
  `Matrix.colWeightedFrobeniusNorm`, `Matrix.discountedGramSeq`, together with `_def` / `_zero` /
  `_succ` unfolding lemmas.
- **Bilinearity, symmetry, and quadratic expansion**:
  `Matrix.colWeightedFrobeniusInner_zero_left`, `Matrix.colWeightedFrobeniusInner_zero_right`,
  `Matrix.colWeightedFrobeniusInner_add_left`, `Matrix.colWeightedFrobeniusInner_add_right`,
  `Matrix.colWeightedFrobeniusInner_sub_left`, `Matrix.colWeightedFrobeniusInner_sub_right`,
  `Matrix.colWeightedFrobeniusInner_neg_left`, `Matrix.colWeightedFrobeniusInner_neg_right`,
  `Matrix.colWeightedFrobeniusInner_smul_left`, `Matrix.colWeightedFrobeniusInner_smul_right`,
  `Matrix.colWeightedFrobeniusInner_symm`, `Matrix.colWeightedFrobeniusNormSq_zero`,
  `Matrix.colWeightedFrobeniusNormSq_neg`, `Matrix.colWeightedFrobeniusNormSq_add`,
  `Matrix.colWeightedFrobeniusNormSq_add_smul`, `Matrix.colWeightedFrobeniusNorm_zero`,
  `Matrix.colWeightedFrobeniusNorm_nonneg`.
- **Positivity, Cauchy--Schwarz, and structural identities**:
  `Matrix.colWeightedFrobeniusNormSq_nonneg`,
  `Matrix.colWeightedFrobeniusNorm_sq_of_posSemidef`, `Matrix.colWeightedFrobeniusNormSq_one`,
  `Matrix.colWeightedFrobeniusNormSq_vecMulVec`,
  `Matrix.colWeightedFrobeniusInner_vecMulVec_inv`,
  `Matrix.colWeightedFrobeniusNormSq_le_of_quad_le`,
  `Matrix.colWeightedFrobeniusInner_le_cauchySchwarz`,
  `Matrix.colWeightedFrobeniusNorm_add_le_of_posSemidef`,
  `Matrix.colWeightedFrobeniusNormSq_eq_zero_iff_of_posDef`.
- **Convex projection**: `Matrix.exists_isMinOn_colWeightedFrobeniusNormSq`,
  `Matrix.colWeightedFrobeniusNormSq_sub_le_of_isMinOn`.
- **Rank-one elliptic potential and discounted Gram bounds**:
  `Matrix.quadForm_inv_add_vecMulVec_le_log_det`, `Matrix.discountedGramSeq_posDef`,
  `Matrix.discountedGramSeq_quad_le`, `Matrix.elliptic_potential_discountedGramSeq_le`.
- **Concrete two-dimensional witnesses**: `Matrix.colWeightedFrobeniusNormSq_one_finTwo`,
  `Matrix.quadForm_inv_add_vecMulVec_lt_log_det_finTwo`.

## References

* Anastasios Vlachos, Anastasios Tsiamis, Aren Karapetyan, Efe C. Balta, John Lygeros, *Online
  Residual Learning from Offline Experts for Pedestrian Tracking*, arXiv:2409.04069 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### Right-Weighted Frobenius Inner Product and Norm Definitions -/

section Definitions

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The `P`-weighted Frobenius inner product `trace (A * P * Bᵀ)` of two real `m × n`
matrices `A` and `B` with respect to an `n × n` column-weight matrix `P`. -/
def colWeightedFrobeniusInner (P : Matrix n n ℝ) (A B : Matrix m n ℝ) : ℝ :=
  (A * P * Bᵀ).trace

/-- Unfolded definition of `Matrix.colWeightedFrobeniusInner`. -/
theorem colWeightedFrobeniusInner_def (P : Matrix n n ℝ) (A B : Matrix m n ℝ) :
    colWeightedFrobeniusInner P A B = (A * P * Bᵀ).trace := by
  unfold colWeightedFrobeniusInner
  rfl

/-- The squared `P`-weighted Frobenius norm `colWeightedFrobeniusInner P A A` of `A`. -/
def colWeightedFrobeniusNormSq (P : Matrix n n ℝ) (A : Matrix m n ℝ) : ℝ :=
  colWeightedFrobeniusInner P A A

/-- Unfolded definition of `Matrix.colWeightedFrobeniusNormSq`. -/
theorem colWeightedFrobeniusNormSq_def (P : Matrix n n ℝ) (A : Matrix m n ℝ) :
    colWeightedFrobeniusNormSq P A = colWeightedFrobeniusInner P A A := by
  unfold colWeightedFrobeniusNormSq
  rfl

/-- The `P`-weighted Frobenius seminorm `Real.sqrt (colWeightedFrobeniusNormSq P A)` of `A`. -/
noncomputable def colWeightedFrobeniusNorm (P : Matrix n n ℝ) (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt (colWeightedFrobeniusNormSq P A)

/-- Unfolded definition of `Matrix.colWeightedFrobeniusNorm`. -/
theorem colWeightedFrobeniusNorm_def (P : Matrix n n ℝ) (A : Matrix m n ℝ) :
    colWeightedFrobeniusNorm P A = Real.sqrt (colWeightedFrobeniusNormSq P A) := by
  unfold colWeightedFrobeniusNorm
  rfl

end Definitions

/-! ### Bilinearity, Symmetry, and Quadratic Identities -/

section Algebra

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Zero on the left annihilates `Matrix.colWeightedFrobeniusInner`. -/
@[simp]
theorem colWeightedFrobeniusInner_zero_left (P : Matrix n n ℝ) (B : Matrix m n ℝ) :
    colWeightedFrobeniusInner P 0 B = 0 := by
  simp [colWeightedFrobeniusInner]

/-- Zero on the right annihilates `Matrix.colWeightedFrobeniusInner`. -/
@[simp]
theorem colWeightedFrobeniusInner_zero_right (P : Matrix n n ℝ) (A : Matrix m n ℝ) :
    colWeightedFrobeniusInner P A 0 = 0 := by
  simp [colWeightedFrobeniusInner]

/-- Left additivity of `Matrix.colWeightedFrobeniusInner`. -/
theorem colWeightedFrobeniusInner_add_left (P : Matrix n n ℝ) (A B C : Matrix m n ℝ) :
    colWeightedFrobeniusInner P (A + B) C =
      colWeightedFrobeniusInner P A C + colWeightedFrobeniusInner P B C := by
  simp only [colWeightedFrobeniusInner, Matrix.add_mul, Matrix.trace_add]

/-- Right additivity of `Matrix.colWeightedFrobeniusInner`. -/
theorem colWeightedFrobeniusInner_add_right (P : Matrix n n ℝ) (A B C : Matrix m n ℝ) :
    colWeightedFrobeniusInner P A (B + C) =
      colWeightedFrobeniusInner P A B + colWeightedFrobeniusInner P A C := by
  simp only [colWeightedFrobeniusInner, transpose_add, Matrix.mul_add, Matrix.trace_add]

/-- Left subtractivity of `Matrix.colWeightedFrobeniusInner`. -/
theorem colWeightedFrobeniusInner_sub_left (P : Matrix n n ℝ) (A B C : Matrix m n ℝ) :
    colWeightedFrobeniusInner P (A - B) C =
      colWeightedFrobeniusInner P A C - colWeightedFrobeniusInner P B C := by
  simp only [colWeightedFrobeniusInner, Matrix.sub_mul, Matrix.trace_sub]

/-- Right subtractivity of `Matrix.colWeightedFrobeniusInner`. -/
theorem colWeightedFrobeniusInner_sub_right (P : Matrix n n ℝ) (A B C : Matrix m n ℝ) :
    colWeightedFrobeniusInner P A (B - C) =
      colWeightedFrobeniusInner P A B - colWeightedFrobeniusInner P A C := by
  simp only [colWeightedFrobeniusInner, transpose_sub, Matrix.mul_sub, Matrix.trace_sub]

/-- Left negation of `Matrix.colWeightedFrobeniusInner`. -/
@[simp]
theorem colWeightedFrobeniusInner_neg_left (P : Matrix n n ℝ) (A B : Matrix m n ℝ) :
    colWeightedFrobeniusInner P (-A) B = -colWeightedFrobeniusInner P A B := by
  simp [colWeightedFrobeniusInner]

/-- Right negation of `Matrix.colWeightedFrobeniusInner`. -/
@[simp]
theorem colWeightedFrobeniusInner_neg_right (P : Matrix n n ℝ) (A B : Matrix m n ℝ) :
    colWeightedFrobeniusInner P A (-B) = -colWeightedFrobeniusInner P A B := by
  simp [colWeightedFrobeniusInner]

/-- Left scalar homogeneity of `Matrix.colWeightedFrobeniusInner`. -/
@[simp]
theorem colWeightedFrobeniusInner_smul_left (P : Matrix n n ℝ) (c : ℝ) (A B : Matrix m n ℝ) :
    colWeightedFrobeniusInner P (c • A) B = c * colWeightedFrobeniusInner P A B := by
  simp [colWeightedFrobeniusInner, Matrix.smul_mul, Matrix.trace_smul]

/-- Right scalar homogeneity of `Matrix.colWeightedFrobeniusInner`. -/
@[simp]
theorem colWeightedFrobeniusInner_smul_right (P : Matrix n n ℝ) (A : Matrix m n ℝ) (c : ℝ)
    (B : Matrix m n ℝ) :
    colWeightedFrobeniusInner P A (c • B) = c * colWeightedFrobeniusInner P A B := by
  simp [colWeightedFrobeniusInner, transpose_smul, Matrix.trace_smul]

/-- Symmetry of `Matrix.colWeightedFrobeniusInner` when the weight matrix `P` is symmetric. -/
theorem colWeightedFrobeniusInner_symm {P : Matrix n n ℝ} (hP : P.IsSymm) (A B : Matrix m n ℝ) :
    colWeightedFrobeniusInner P A B = colWeightedFrobeniusInner P B A := by
  calc
    colWeightedFrobeniusInner P A B = (A * P * Bᵀ).trace := rfl
    _ = ((A * P * Bᵀ)ᵀ).trace := (trace_transpose _).symm
    _ = (B * P * Aᵀ).trace := by
        rw [transpose_mul, transpose_mul, transpose_transpose, hP.eq, Matrix.mul_assoc]
    _ = colWeightedFrobeniusInner P B A := rfl

/-- The squared weighted Frobenius norm of the zero matrix vanishes. -/
@[simp]
theorem colWeightedFrobeniusNormSq_zero (P : Matrix n n ℝ) :
    colWeightedFrobeniusNormSq P (0 : Matrix m n ℝ) = 0 := by
  simp [colWeightedFrobeniusNormSq]

/-- Negation preserves `Matrix.colWeightedFrobeniusNormSq`. -/
@[simp]
theorem colWeightedFrobeniusNormSq_neg (P : Matrix n n ℝ) (A : Matrix m n ℝ) :
    colWeightedFrobeniusNormSq P (-A) = colWeightedFrobeniusNormSq P A := by
  simp [colWeightedFrobeniusNormSq]

/-- Quadratic expansion of `colWeightedFrobeniusNormSq P (A + B)` for symmetric `P`. -/
theorem colWeightedFrobeniusNormSq_add {P : Matrix n n ℝ} (hP : P.IsSymm) (A B : Matrix m n ℝ) :
    colWeightedFrobeniusNormSq P (A + B) =
      colWeightedFrobeniusNormSq P A + 2 * colWeightedFrobeniusInner P A B +
        colWeightedFrobeniusNormSq P B := by
  simp only [colWeightedFrobeniusNormSq, colWeightedFrobeniusInner_add_left,
    colWeightedFrobeniusInner_add_right]
  rw [colWeightedFrobeniusInner_symm hP B A]
  ring

/-- Linearity of `colWeightedFrobeniusNormSq` with respect to the weight matrix `γ • P + Q`. -/
theorem colWeightedFrobeniusNormSq_add_smul (γ : ℝ) (P Q : Matrix n n ℝ) (A : Matrix m n ℝ) :
    colWeightedFrobeniusNormSq (γ • P + Q) A =
      γ * colWeightedFrobeniusNormSq P A + colWeightedFrobeniusNormSq Q A := by
  simp only [colWeightedFrobeniusNormSq, colWeightedFrobeniusInner, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

/-- The weighted Frobenius norm of the zero matrix is `0`. -/
@[simp]
theorem colWeightedFrobeniusNorm_zero (P : Matrix n n ℝ) :
    colWeightedFrobeniusNorm P (0 : Matrix m n ℝ) = 0 := by
  simp [colWeightedFrobeniusNorm]

/-- `Matrix.colWeightedFrobeniusNorm` is always nonnegative. -/
theorem colWeightedFrobeniusNorm_nonneg (P : Matrix n n ℝ) (A : Matrix m n ℝ) :
    0 ≤ colWeightedFrobeniusNorm P A :=
  Real.sqrt_nonneg _

end Algebra

/-! ### Positivity, Rowwise Quadratic Representation, and Cauchy–Schwarz -/

section PositivityAndCauchySchwarz

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma colWeightedFrobeniusNormSq_eq_sum_dotProduct (P : Matrix n n ℝ) (A : Matrix m n ℝ) :
    colWeightedFrobeniusNormSq P A = ∑ i : m, dotProduct (A i) (P *ᵥ A i) := by
  simp only [colWeightedFrobeniusNormSq, colWeightedFrobeniusInner, trace, diag_apply, dotProduct,
    mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ∑ k : n, (∑ j : n, A i j * P j k) * A i k
      = ∑ k : n, ∑ j : n, A i j * (P j k * A i k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : n, ∑ k : n, A i j * (P j k * A i k) := Finset.sum_comm
    _ = ∑ j : n, A i j * ∑ k : n, P j k * A i k := by
          refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum ..).symm

/-- Nonnegativity of `colWeightedFrobeniusNormSq P A` when `P` is positive semidefinite. -/
theorem colWeightedFrobeniusNormSq_nonneg {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (A : Matrix m n ℝ) : 0 ≤ colWeightedFrobeniusNormSq P A := by
  rw [colWeightedFrobeniusNormSq_eq_sum_dotProduct]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg (A i)

/-- Squaring `colWeightedFrobeniusNorm P A` recovers `colWeightedFrobeniusNormSq P A` when
`P ≥ 0`. -/
theorem colWeightedFrobeniusNorm_sq_of_posSemidef {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (A : Matrix m n ℝ) :
    colWeightedFrobeniusNorm P A ^ 2 = colWeightedFrobeniusNormSq P A :=
  Real.sq_sqrt (colWeightedFrobeniusNormSq_nonneg hP A)

/-- For the identity weight matrix, `colWeightedFrobeniusNormSq 1 A` equals the sum of squared
entries `∑ i, ∑ j, A i j ^ 2`. -/
theorem colWeightedFrobeniusNormSq_one [DecidableEq n] (A : Matrix m n ℝ) :
    colWeightedFrobeniusNormSq (1 : Matrix n n ℝ) A = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [colWeightedFrobeniusNormSq_eq_sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [one_mulVec, dotProduct, sq]

/-- For a rank-one symmetric outer product `vecMulVec z z`, `colWeightedFrobeniusNormSq` equals
`∑ i, (A *ᵥ z) i ^ 2`. -/
theorem colWeightedFrobeniusNormSq_vecMulVec (z : n → ℝ) (A : Matrix m n ℝ) :
    colWeightedFrobeniusNormSq (Matrix.vecMulVec z z) A = ∑ i : m, (A *ᵥ z) i ^ 2 := by
  rw [colWeightedFrobeniusNormSq_eq_sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [dotProduct, mulVec, vecMulVec_apply, sq]
  calc
    ∑ j : n, A i j * ∑ k : n, z j * z k * A i k
      = ∑ j : n, ∑ k : n, (A i j * z j) * (A i k * z k) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (∑ j : n, A i j * z j) * ∑ k : n, A i k * z k := (Finset.sum_mul_sum ..).symm

/-- Pairing `A` against a rank-one inverse update `vecMulVec d z * P⁻¹` under the `P`-weighted
Frobenius inner product contracts to `∑ i, d i * (A *ᵥ z) i`. -/
theorem colWeightedFrobeniusInner_vecMulVec_inv [DecidableEq n] {P : Matrix n n ℝ}
    (hPsymm : P.IsSymm) (hPdet : IsUnit P.det) (A : Matrix m n ℝ) (d : m → ℝ) (z : n → ℝ) :
    colWeightedFrobeniusInner P A (Matrix.vecMulVec d z * P⁻¹) = ∑ i : m, d i * (A *ᵥ z) i := by
  have hPinv_symm : P⁻¹ᵀ = P⁻¹ := by
    rw [transpose_nonsing_inv, hPsymm.eq]
  have hmat : A * P * (Matrix.vecMulVec d z * P⁻¹)ᵀ = A * Matrix.vecMulVec z d := by
    rw [transpose_mul, hPinv_symm, transpose_vecMulVec, ← Matrix.mul_assoc,
      Matrix.mul_assoc A P P⁻¹, Matrix.mul_nonsing_inv P hPdet, Matrix.mul_one]
  rw [colWeightedFrobeniusInner, hmat]
  simp only [trace, diag_apply, mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ∑ j : n, A i j * (z j * d i) = ∑ j : n, d i * (A i j * z j) := by
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = d i * ∑ j : n, A i j * z j := (Finset.mul_sum ..).symm

/-- If the quadratic form of `P` is dominated by `C` times the Euclidean quadratic form,
then `colWeightedFrobeniusNormSq P A ≤ C * colWeightedFrobeniusNormSq 1 A`. -/
theorem colWeightedFrobeniusNormSq_le_of_quad_le [DecidableEq n] {P : Matrix n n ℝ} {C : ℝ}
    (hC : ∀ v : n → ℝ, dotProduct v (P *ᵥ v) ≤ C * dotProduct v v)
    (A : Matrix m n ℝ) :
    colWeightedFrobeniusNormSq P A ≤ C * colWeightedFrobeniusNormSq (1 : Matrix n n ℝ) A := by
  rw [colWeightedFrobeniusNormSq_eq_sum_dotProduct, colWeightedFrobeniusNormSq_eq_sum_dotProduct,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [one_mulVec] using hC (A i)

private lemma sq_colWeightedFrobeniusInner_le_mul {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (A B : Matrix m n ℝ) :
    colWeightedFrobeniusInner P A B ^ 2 ≤
      colWeightedFrobeniusNormSq P A * colWeightedFrobeniusNormSq P B := by
  have hPsymm : P.IsSymm := isHermitian_iff_isSymm.mp hP.isHermitian
  set a : ℝ := colWeightedFrobeniusNormSq P B
  set b : ℝ := colWeightedFrobeniusInner P A B
  set c : ℝ := colWeightedFrobeniusNormSq P A
  have ha : 0 ≤ a := colWeightedFrobeniusNormSq_nonneg hP B
  have hquad : ∀ t : ℝ, 0 ≤ c + 2 * t * b + t ^ 2 * a := by
    intro t
    have hnonneg := colWeightedFrobeniusNormSq_nonneg hP (A + t • B)
    rw [colWeightedFrobeniusNormSq_add hPsymm A (t • B),
      colWeightedFrobeniusInner_smul_right] at hnonneg
    have hsmul : colWeightedFrobeniusNormSq P (t • B) = t ^ 2 * a := by
      simp [a, colWeightedFrobeniusNormSq, sq, mul_assoc]
    rw [hsmul] at hnonneg
    linarith
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := by
      by_contra hb0
      have h := hquad (-(c + 1) / (2 * b))
      have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb0
      rw [ha0] at h
      have hcalc : c + 2 * (-(c + 1) / (2 * b)) * b + (-(c + 1) / (2 * b)) ^ 2 * 0 = -1 := by
        field_simp [h2b]
        ring
      linarith
    rw [hb0, ha0]
    norm_num
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h := hquad (-b / a)
    have hcalc : c + 2 * (-b / a) * b + (-b / a) ^ 2 * a = (c * a - b ^ 2) / a := by
      field_simp [ha0]
      ring
    rw [hcalc, div_nonneg_iff] at h
    rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- **Cauchy–Schwarz inequality** for `Matrix.colWeightedFrobeniusInner` when `P` is positive
semidefinite. -/
theorem colWeightedFrobeniusInner_le_cauchySchwarz {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (A B : Matrix m n ℝ) :
    |colWeightedFrobeniusInner P A B| ≤
      colWeightedFrobeniusNorm P A * colWeightedFrobeniusNorm P B := by
  have hsq := sq_colWeightedFrobeniusInner_le_mul hP A B
  have hc : 0 ≤ colWeightedFrobeniusNormSq P A := colWeightedFrobeniusNormSq_nonneg hP A
  calc
    |colWeightedFrobeniusInner P A B|
      = Real.sqrt (colWeightedFrobeniusInner P A B ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (colWeightedFrobeniusNormSq P A * colWeightedFrobeniusNormSq P B) :=
        Real.sqrt_le_sqrt hsq
    _ = colWeightedFrobeniusNorm P A * colWeightedFrobeniusNorm P B := by
        rw [colWeightedFrobeniusNorm, colWeightedFrobeniusNorm, Real.sqrt_mul hc]

/-- **Triangle inequality** for `Matrix.colWeightedFrobeniusNorm` when `P` is positive
semidefinite. -/
theorem colWeightedFrobeniusNorm_add_le_of_posSemidef {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (A B : Matrix m n ℝ) :
    colWeightedFrobeniusNorm P (A + B) ≤
      colWeightedFrobeniusNorm P A + colWeightedFrobeniusNorm P B := by
  have hPsymm : P.IsSymm := isHermitian_iff_isSymm.mp hP.isHermitian
  have hcs := le_trans (le_abs_self _) (colWeightedFrobeniusInner_le_cauchySchwarz hP A B)
  have hsq : colWeightedFrobeniusNormSq P (A + B) ≤
      (colWeightedFrobeniusNorm P A + colWeightedFrobeniusNorm P B) ^ 2 := by
    rw [colWeightedFrobeniusNormSq_add hPsymm A B, add_sq,
      colWeightedFrobeniusNorm_sq_of_posSemidef hP A,
      colWeightedFrobeniusNorm_sq_of_posSemidef hP B]
    linarith
  have hnonneg : 0 ≤ colWeightedFrobeniusNorm P A + colWeightedFrobeniusNorm P B :=
    add_nonneg (colWeightedFrobeniusNorm_nonneg P A) (colWeightedFrobeniusNorm_nonneg P B)
  rw [colWeightedFrobeniusNorm]
  exact Real.sqrt_le_iff.mpr ⟨hnonneg, hsq⟩

/-- Definiteness of `Matrix.colWeightedFrobeniusNormSq` when `P` is positive definite:
`colWeightedFrobeniusNormSq P A = 0 ↔ A = 0`. -/
theorem colWeightedFrobeniusNormSq_eq_zero_iff_of_posDef {P : Matrix n n ℝ} (hP : P.PosDef)
    (A : Matrix m n ℝ) :
    colWeightedFrobeniusNormSq P A = 0 ↔ A = 0 := by
  constructor
  · intro h0
    rw [colWeightedFrobeniusNormSq_eq_sum_dotProduct,
      Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
        simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg (A i)] at h0
    ext i j
    have hi : A i = 0 := by
      by_contra hne
      have hpos := hP.dotProduct_mulVec_pos hne
      simp only [star_trivial] at hpos
      exact hpos.ne' (h0 i (Finset.mem_univ i))
    exact congrFun hi j
  · rintro rfl
    exact colWeightedFrobeniusNormSq_zero P

end PositivityAndCauchySchwarz

/-! ### Convex Projection in the Right-Weighted Frobenius Norm -/

section ConvexProjection

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma continuous_colWeightedFrobeniusNormSq (P : Matrix n n ℝ) :
    Continuous (fun A : Matrix m n ℝ ↦ colWeightedFrobeniusNormSq P A) := by
  simp only [colWeightedFrobeniusNormSq_eq_sum_dotProduct, dotProduct, mulVec]
  fun_prop

private lemma exists_pos_coercive_colWeightedFrobeniusNormSq {P : Matrix n n ℝ} (hP : P.PosDef) :
    ∃ c > 0, ∀ A : Matrix m n ℝ,
      c * (∑ i : m, ∑ j : n, A i j ^ 2) ≤ colWeightedFrobeniusNormSq P A := by
  classical
  by_cases hmn : Nonempty (m × n)
  · let toMat : EuclideanSpace ℝ (m × n) → Matrix m n ℝ := fun x i j ↦ x (i, j)
    have htoMat_cont : Continuous toMat := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      exact (EuclideanSpace.proj (𝕜 := ℝ) (i, j)).continuous
    have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (m × n)) 1) :=
      isCompact_sphere 0 1
    have hne : (Metric.sphere (0 : EuclideanSpace ℝ (m × n)) 1).Nonempty := by
      obtain ⟨p₀⟩ := hmn
      refine ⟨WithLp.toLp 2 (Pi.single p₀ 1), ?_⟩
      rw [mem_sphere_zero_iff_norm]
      have hsq1 :
          ‖(WithLp.toLp 2 (Pi.single p₀ (1 : ℝ)) : EuclideanSpace ℝ (m × n))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Pi.single_apply]
      have hnonneg_e :
          0 ≤ ‖(WithLp.toLp 2 (Pi.single p₀ (1 : ℝ)) : EuclideanSpace ℝ (m × n))‖ :=
        norm_nonneg _
      nlinarith [hnonneg_e]
    obtain ⟨u, humem, humin⟩ := hcomp.exists_isMinOn hne
      ((continuous_colWeightedFrobeniusNormSq P).comp htoMat_cont).continuousOn
    rw [mem_sphere_zero_iff_norm] at humem
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at humem
      norm_num at humem
    have htoMat_u_ne : toMat u ≠ 0 := by
      intro h0
      apply hu_ne
      ext ⟨i, j⟩
      exact congrFun (congrFun h0 i) j
    have hc_pos : 0 < colWeightedFrobeniusNormSq P (toMat u) := by
      have hnonneg := colWeightedFrobeniusNormSq_nonneg hP.posSemidef (toMat u)
      have hne0 : colWeightedFrobeniusNormSq P (toMat u) ≠ 0 :=
        fun h0 ↦ htoMat_u_ne ((colWeightedFrobeniusNormSq_eq_zero_iff_of_posDef hP (toMat u)).mp h0)
      exact lt_of_le_of_ne hnonneg (Ne.symm hne0)
    refine ⟨colWeightedFrobeniusNormSq P (toMat u), hc_pos, fun A ↦ ?_⟩
    let x : EuclideanSpace ℝ (m × n) := WithLp.toLp 2 fun p : m × n ↦ A p.1 p.2
    have hx_mat : toMat x = A := by
      ext i j
      rfl
    have hx_norm_sq : ‖x‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp [x, Real.norm_eq_abs, sq_abs]
    rw [← hx_norm_sq, ← hx_mat]
    by_cases hx0 : x = 0
    · have hzero : toMat 0 = 0 := rfl
      simp [hx0, hzero]
    · have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      set u' : EuclideanSpace ℝ (m × n) := (‖x‖⁻¹) • x
      have hu'mem : u' ∈ Metric.sphere (0 : EuclideanSpace ℝ (m × n)) 1 := by
        rw [mem_sphere_zero_iff_norm]
        dsimp [u']
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxnorm),
          inv_mul_cancel₀ hxnorm.ne']
      have hle := humin hu'mem
      have htoMat_smul : toMat u' = (‖x‖⁻¹) • toMat x := by
        ext i j
        rfl
      have hscale : colWeightedFrobeniusNormSq P (toMat u') =
          (‖x‖⁻¹) ^ 2 * colWeightedFrobeniusNormSq P (toMat x) := by
        rw [htoMat_smul]
        dsimp [colWeightedFrobeniusNormSq]
        rw [colWeightedFrobeniusInner_smul_left, colWeightedFrobeniusInner_smul_right]
        ring
      change colWeightedFrobeniusNormSq P (toMat u) ≤ colWeightedFrobeniusNormSq P (toMat u') at hle
      rw [hscale] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖x‖)
      have hcancel : ‖x‖ ^ 2 * ((‖x‖⁻¹) ^ 2 * colWeightedFrobeniusNormSq P (toMat x)) =
          colWeightedFrobeniusNormSq P (toMat x) := by
        field_simp [hxnorm.ne']
      linarith
  · refine ⟨1, zero_lt_one, fun A ↦ ?_⟩
    have hA0 : A = 0 := by
      ext i j
      exact False.elim (hmn ⟨⟨i, j⟩⟩)
    simp [hA0]

/-- **Existence of weighted Frobenius projection onto a nonempty closed convex set**:
for any nonempty closed convex `S : Set (Matrix m n ℝ)`, positive-definite `P : Matrix n n ℝ`, and
matrix `Mstar : Matrix m n ℝ`, there exists `Mhat ∈ S` minimizing
`M ↦ colWeightedFrobeniusNormSq P (M - Mstar)` over `S`. -/
theorem exists_isMinOn_colWeightedFrobeniusNormSq {P : Matrix n n ℝ} (hP : P.PosDef)
    {S : Set (Matrix m n ℝ)} (hSne : S.Nonempty) (hSclosed : IsClosed S)
    (Mstar : Matrix m n ℝ) :
    ∃ Mhat ∈ S, ∀ M ∈ S,
      colWeightedFrobeniusNormSq P (Mhat - Mstar) ≤ colWeightedFrobeniusNormSq P (M - Mstar) := by
  let toMat : EuclideanSpace ℝ (m × n) → Matrix m n ℝ := fun x i j ↦ x (i, j)
  let ofMat : Matrix m n ℝ → EuclideanSpace ℝ (m × n) :=
    fun M ↦ WithLp.toLp 2 fun p : m × n ↦ M p.1 p.2
  have htoMat_cont : Continuous toMat := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ) (i, j)).continuous
  have htoMat_ofMat (M : Matrix m n ℝ) : toMat (ofMat M) = M := by
    ext i j
    rfl
  obtain ⟨M₀, hM₀⟩ := hSne
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_pos_coercive_colWeightedFrobeniusNormSq (m := m) hP
  set R₀ : ℝ := colWeightedFrobeniusNormSq P (M₀ - Mstar)
  have hR₀_nonneg : 0 ≤ R₀ := colWeightedFrobeniusNormSq_nonneg hP.posSemidef (M₀ - Mstar)
  set rad : ℝ := Real.sqrt (R₀ / c) + 1
  set S' : Set (EuclideanSpace ℝ (m × n)) := toMat ⁻¹' S
  have hS'_closed : IsClosed S' := hSclosed.preimage htoMat_cont
  set K : Set (EuclideanSpace ℝ (m × n)) := S' ∩ Metric.closedBall (ofMat Mstar) rad
  have hnorm_sq (M : Matrix m n ℝ) :
      ‖ofMat M - ofMat Mstar‖ ^ 2 = ∑ i : m, ∑ j : n, (M - Mstar) i j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp [ofMat, Real.norm_eq_abs, sq_abs]
  have hx₀_K : ofMat M₀ ∈ K := by
    refine ⟨?_, ?_⟩
    · change toMat (ofMat M₀) ∈ S
      rwa [htoMat_ofMat]
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hsq : ‖ofMat M₀ - ofMat Mstar‖ ^ 2 ≤ R₀ / c := by
        rw [hnorm_sq, le_div_iff₀ hc_pos, mul_comm]
        exact hc_bound (M₀ - Mstar)
      have hle : ‖ofMat M₀ - ofMat Mstar‖ ≤ Real.sqrt (R₀ / c) := Real.le_sqrt_of_sq_le hsq
      dsimp [rad]
      linarith
  have hK_comp : IsCompact K := (isCompact_closedBall (ofMat Mstar) rad).inter_left hS'_closed
  have hcont : ContinuousOn
      (fun x : EuclideanSpace ℝ (m × n) ↦ colWeightedFrobeniusNormSq P (toMat x - Mstar)) K :=
    ((continuous_colWeightedFrobeniusNormSq P).comp
      (htoMat_cont.sub continuous_const)).continuousOn
  obtain ⟨xhat, hxhat_K, hxhat_min⟩ := hK_comp.exists_isMinOn ⟨ofMat M₀, hx₀_K⟩ hcont
  refine ⟨toMat xhat, hxhat_K.1, fun M hMS ↦ ?_⟩
  by_cases hxK : ofMat M ∈ K
  · have hle := hxhat_min hxK
    change colWeightedFrobeniusNormSq P (toMat xhat - Mstar) ≤
      colWeightedFrobeniusNormSq P (toMat (ofMat M) - Mstar) at hle
    rwa [htoMat_ofMat] at hle
  · have houtside : rad < dist (ofMat M) (ofMat Mstar) := by
      by_contra hle
      refine hxK ⟨?_, by simpa [Metric.mem_closedBall] using hle⟩
      change toMat (ofMat M) ∈ S
      rwa [htoMat_ofMat]
    rw [dist_eq_norm] at houtside
    have hgt_sqrt : Real.sqrt (R₀ / c) < ‖ofMat M - ofMat Mstar‖ := by
      dsimp [rad] at houtside
      linarith
    have hgt_sq : R₀ / c < ‖ofMat M - ofMat Mstar‖ ^ 2 := by
      have h0 : 0 ≤ Real.sqrt (R₀ / c) := Real.sqrt_nonneg _
      have hsq : Real.sqrt (R₀ / c) ^ 2 < ‖ofMat M - ofMat Mstar‖ ^ 2 := by gcongr
      rwa [Real.sq_sqrt (div_nonneg hR₀_nonneg hc_pos.le)] at hsq
    have hgt_R₀ : R₀ < c * (∑ i : m, ∑ j : n, (M - Mstar) i j ^ 2) := by
      rw [← hnorm_sq, mul_comm]
      exact (div_lt_iff₀ hc_pos).mp hgt_sq
    have hM_gt : R₀ < colWeightedFrobeniusNormSq P (M - Mstar) :=
      lt_of_lt_of_le hgt_R₀ (hc_bound (M - Mstar))
    have hxhat_le_R₀ : colWeightedFrobeniusNormSq P (toMat xhat - Mstar) ≤ R₀ := by
      have hle := hxhat_min hx₀_K
      change colWeightedFrobeniusNormSq P (toMat xhat - Mstar) ≤
        colWeightedFrobeniusNormSq P (toMat (ofMat M₀) - Mstar) at hle
      rwa [htoMat_ofMat] at hle
    linarith

/-- **Pythagorean contractive inequality for weighted Frobenius projection**:
if `Mhat ∈ S` minimizes `M ↦ colWeightedFrobeniusNormSq P (M - Mstar)` on a convex set `S`, then
for every `M ∈ S`,
`colWeightedFrobeniusNormSq P (M - Mhat) + colWeightedFrobeniusNormSq P (Mhat - Mstar) ≤
  colWeightedFrobeniusNormSq P (M - Mstar)`. -/
theorem colWeightedFrobeniusNormSq_sub_le_of_isMinOn {P : Matrix n n ℝ} (hP : P.PosDef)
    {S : Set (Matrix m n ℝ)} (hSconv : Convex ℝ S) {Mhat : Matrix m n ℝ} (hMhat : Mhat ∈ S)
    (Mstar : Matrix m n ℝ)
    (hmin : ∀ M ∈ S,
      colWeightedFrobeniusNormSq P (Mhat - Mstar) ≤ colWeightedFrobeniusNormSq P (M - Mstar))
    {M : Matrix m n ℝ} (hM : M ∈ S) :
    colWeightedFrobeniusNormSq P (M - Mhat) + colWeightedFrobeniusNormSq P (Mhat - Mstar) ≤
      colWeightedFrobeniusNormSq P (M - Mstar) := by
  have hPsymm : P.IsSymm := isHermitian_iff_isSymm.mp hP.isHermitian
  have hinner_nonneg : 0 ≤ colWeightedFrobeniusInner P (Mhat - Mstar) (M - Mhat) := by
    by_contra hlt
    push Not at hlt
    set a : ℝ := colWeightedFrobeniusNormSq P (M - Mhat)
    set b : ℝ := colWeightedFrobeniusInner P (Mhat - Mstar) (M - Mhat)
    have ha : 0 ≤ a := colWeightedFrobeniusNormSq_nonneg hP.posSemidef (M - Mhat)
    set t : ℝ := min (1 : ℝ) (-b / (a + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) (by linarith))
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_div : t ≤ -b / (a + 1) := min_le_right _ _
    have hcomb : (1 - t) • Mhat + t • M ∈ S :=
      hSconv hMhat hM (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
    have hsplit : ((1 - t) • Mhat + t • M) - Mstar = (Mhat - Mstar) + t • (M - Mhat) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hexp := hmin ((1 - t) • Mhat + t • M) hcomb
    rw [hsplit, colWeightedFrobeniusNormSq_add hPsymm, colWeightedFrobeniusInner_smul_right] at hexp
    have hsmul : colWeightedFrobeniusNormSq P (t • (M - Mhat)) = t ^ 2 * a := by
      simp [a, colWeightedFrobeniusNormSq, sq, mul_assoc]
    rw [hsmul] at hexp
    have hta : t * (a + 1) ≤ -b := (le_div_iff₀ (by linarith)).mp ht_le_div
    have ht2 : t ^ 2 * a ≤ t * a := by
      have : t ^ 2 ≤ t * 1 := by nlinarith
      nlinarith
    have hneg_quad : 2 * (t * b) + t ^ 2 * a < 0 := by nlinarith
    linarith
  have hdecomp : M - Mstar = (M - Mhat) + (Mhat - Mstar) := by abel
  rw [hdecomp, colWeightedFrobeniusNormSq_add hPsymm (M - Mhat) (Mhat - Mstar),
    colWeightedFrobeniusInner_symm hPsymm (M - Mhat) (Mhat - Mstar)]
  linarith

end ConvexProjection

/-! ### Rank-One Elliptic Potential and Discounted Gram-Matrix Bounds -/

section RankOneEllipticPotential

private lemma one_sub_inv_le_log_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    1 - (1 + s)⁻¹ ≤ Real.log (1 + s) := by
  have hx : 0 < 1 + s := by linarith
  have hexp := Real.add_one_le_exp ((1 + s)⁻¹ - 1)
  have h1 : (1 + s)⁻¹ ≤ Real.exp (-(1 - (1 + s)⁻¹)) := by
    have heq : (1 + s)⁻¹ - 1 + 1 = (1 + s)⁻¹ := by ring
    have heq2 : (1 + s)⁻¹ - 1 = -(1 - (1 + s)⁻¹) := by ring
    rwa [heq, heq2] at hexp
  have hlog := Real.log_le_log (inv_pos.mpr hx) h1
  rw [Real.log_inv, Real.log_exp] at hlog
  linarith

/-- **Rank-one elliptic potential / Sherman–Morrison log-determinant bound**:
for any positive-definite `P : Matrix n n ℝ` and `z : n → ℝ`,
`dotProduct z ((P + vecMulVec z z)⁻¹ *ᵥ z) ≤ Real.log ((P + vecMulVec z z).det / P.det)`. -/
theorem quadForm_inv_add_vecMulVec_le_log_det {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosDef) (z : n → ℝ) :
    dotProduct z ((P + Matrix.vecMulVec z z)⁻¹ *ᵥ z) ≤
      Real.log ((P + Matrix.vecMulVec z z).det / P.det) := by
  have hPsymm : P.IsSymm := isHermitian_iff_isSymm.mp hP.isHermitian
  have hPdet : IsUnit P.det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
  set s : ℝ := dotProduct z (P⁻¹ *ᵥ z)
  have hs_nonneg : 0 ≤ s := by
    have hz : P *ᵥ (P⁻¹ *ᵥ z) = z := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv P hPdet, one_mulVec]
    have hsym : dotProduct z (P⁻¹ *ᵥ z) = dotProduct (P⁻¹ *ᵥ z) (P *ᵥ (P⁻¹ *ᵥ z)) := by
      calc dotProduct z (P⁻¹ *ᵥ z)
          = dotProduct (P *ᵥ (P⁻¹ *ᵥ z)) (P⁻¹ *ᵥ z) := by rw [hz]
        _ = dotProduct (P⁻¹ *ᵥ z) (P *ᵥ (P⁻¹ *ᵥ z)) := dotProduct_comm _ _
    rw [show s = dotProduct z (P⁻¹ *ᵥ z) from rfl, hsym]
    simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg (P⁻¹ *ᵥ z)
  have h1s_pos : 0 < 1 + s := by linarith
  have h1s_ne : 1 + s ≠ 0 := h1s_pos.ne'
  have hdet : (P + Matrix.vecMulVec z z).det = P.det * (1 + s) :=
    det_add_vecMulVec_eq_mul hP.isUnit z z
  have hMdet_pos : 0 < (P + Matrix.vecMulVec z z).det := by
    rw [hdet]
    exact mul_pos hP.det_pos h1s_pos
  have hMdet : IsUnit (P + Matrix.vecMulVec z z).det :=
    isUnit_iff_ne_zero.mpr hMdet_pos.ne'
  have hsm : (P + Matrix.vecMulVec z z) *ᵥ ((1 + s)⁻¹ • (P⁻¹ *ᵥ z)) = z := by
    rw [mulVec_smul, add_mulVec, mulVec_mulVec, Matrix.mul_nonsing_inv P hPdet, one_mulVec,
      Matrix.vecMulVec_mulVec]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, op_smul_eq_smul, smul_eq_mul]
    change (1 + s)⁻¹ * (z i + s * z i) = z i
    field_simp [h1s_ne]
  have hinv_vec : (P + Matrix.vecMulVec z z)⁻¹ *ᵥ z = (1 + s)⁻¹ • (P⁻¹ *ᵥ z) := by
    calc
      (P + Matrix.vecMulVec z z)⁻¹ *ᵥ z
        = (P + Matrix.vecMulVec z z)⁻¹ *ᵥ
            ((P + Matrix.vecMulVec z z) *ᵥ ((1 + s)⁻¹ • (P⁻¹ *ᵥ z))) := by rw [hsm]
      _ = ((P + Matrix.vecMulVec z z)⁻¹ * (P + Matrix.vecMulVec z z)) *ᵥ
            ((1 + s)⁻¹ • (P⁻¹ *ᵥ z)) := mulVec_mulVec ..
      _ = (1 + s)⁻¹ • (P⁻¹ *ᵥ z) := by
          rw [Matrix.nonsing_inv_mul _ hMdet, one_mulVec]
  have hlhs : dotProduct z ((P + Matrix.vecMulVec z z)⁻¹ *ᵥ z) = 1 - (1 + s)⁻¹ := by
    rw [hinv_vec, dotProduct_smul, smul_eq_mul]
    change (1 + s)⁻¹ * s = 1 - (1 + s)⁻¹
    field_simp [h1s_ne]
    ring
  have hrhs : Real.log ((P + Matrix.vecMulVec z z).det / P.det) = Real.log (1 + s) := by
    rw [hdet, mul_div_cancel_left₀ _ hP.det_pos.ne']
  rw [hlhs, hrhs]
  exact one_sub_inv_le_log_of_nonneg hs_nonneg

/-- Discounted empirical Gram / information matrix sequence
`P 0 = ε • 1`, `P (t + 1) = γ • P t + Matrix.vecMulVec (z t) (z t)`. -/
def discountedGramSeq {n : Type*} [DecidableEq n] (γ ε : ℝ) (z : ℕ → (n → ℝ)) :
    ℕ → Matrix n n ℝ
  | 0 => ε • (1 : Matrix n n ℝ)
  | t + 1 => γ • discountedGramSeq γ ε z t + Matrix.vecMulVec (z t) (z t)

/-- Initial matrix of `Matrix.discountedGramSeq`. -/
@[simp]
theorem discountedGramSeq_zero {n : Type*} [DecidableEq n] (γ ε : ℝ) (z : ℕ → (n → ℝ)) :
    discountedGramSeq γ ε z 0 = ε • (1 : Matrix n n ℝ) := by
  unfold discountedGramSeq
  rfl

/-- One-step recursion of `Matrix.discountedGramSeq`. -/
theorem discountedGramSeq_succ {n : Type*} [DecidableEq n] (γ ε : ℝ) (z : ℕ → (n → ℝ)) (t : ℕ) :
    discountedGramSeq γ ε z (t + 1) =
      γ • discountedGramSeq γ ε z t + Matrix.vecMulVec (z t) (z t) := by
  cases t <;> unfold discountedGramSeq <;> rfl

/-- Every iterate of `Matrix.discountedGramSeq` is positive definite whenever `0 < ε` and
`0 < γ`. -/
@[nolint unusedArguments]
theorem discountedGramSeq_posDef {n : Type*} [Finite n] [DecidableEq n] {γ ε : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (z : ℕ → (n → ℝ)) (t : ℕ) :
    (discountedGramSeq γ ε z t).PosDef := by
  induction t with
  | zero =>
    rw [discountedGramSeq_zero]
    exact PosDef.one.smul hε
  | succ t ih =>
    rw [discountedGramSeq_succ]
    refine PosDef.add_posSemidef (ih.smul hγ) ?_
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (z t)

/-- Quadratic-form upper bound on `Matrix.discountedGramSeq`: if `0 < ε`, `0 ≤ γ`, `γ < 1`, and
`dotProduct (z s) (z s) ≤ B ^ 2` for all `s < t`, then for every vector `v : n → ℝ`,
`dotProduct v (discountedGramSeq γ ε z t *ᵥ v) ≤ (ε + B ^ 2 / (1 - γ)) * dotProduct v v`. -/
theorem discountedGramSeq_quad_le {n : Type*} [Fintype n] [DecidableEq n] {γ ε B : ℝ}
    (hε : 0 < ε) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {z : ℕ → (n → ℝ)} {t : ℕ}
    (hz : ∀ s < t, dotProduct (z s) (z s) ≤ B ^ 2) (v : n → ℝ) :
    dotProduct v (discountedGramSeq γ ε z t *ᵥ v) ≤
      (ε + B ^ 2 / (1 - γ)) * dotProduct v v := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
  have hvv : 0 ≤ dotProduct v v := by
    simpa only [star_trivial, one_mulVec] using
      (PosSemidef.one (R := ℝ) (n := n)).dotProduct_mulVec_nonneg v
  suffices hstrong :
      dotProduct v (discountedGramSeq γ ε z t *ᵥ v) ≤
        (γ ^ t * ε + (1 - γ ^ t) * (B ^ 2 / (1 - γ))) * dotProduct v v by
    have hcoeff : γ ^ t * ε + (1 - γ ^ t) * (B ^ 2 / (1 - γ)) ≤ ε + B ^ 2 / (1 - γ) := by
      have hγt_le : γ ^ t ≤ 1 := pow_le_one₀ hγ0 hγ1.le
      have hγt_nonneg : 0 ≤ γ ^ t := pow_nonneg hγ0 t
      nlinarith [div_nonneg hB2 h1γ.le]
    exact hstrong.trans (mul_le_mul_of_nonneg_right hcoeff hvv)
  induction t with
  | zero =>
    rw [discountedGramSeq_zero, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    simp
  | succ t ih =>
    rw [discountedGramSeq_succ, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    have hih := ih (fun s hs ↦ hz s (Nat.lt_succ_of_lt hs))
    have hrank1 : dotProduct v (Matrix.vecMulVec (z t) (z t) *ᵥ v) ≤ B ^ 2 * dotProduct v v := by
      rw [Matrix.vecMulVec_mulVec, dotProduct_smul, op_smul_eq_smul, smul_eq_mul,
        dotProduct_comm (z t) v]
      have hcs : (dotProduct v (z t)) ^ 2 ≤ dotProduct v v * dotProduct (z t) (z t) := by
        simpa only [dotProduct, sq] using
          (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (z t))
      calc dotProduct v (z t) * dotProduct v (z t)
          = (dotProduct v (z t)) ^ 2 := (sq _).symm
        _ ≤ dotProduct v v * dotProduct (z t) (z t) := hcs
        _ ≤ dotProduct v v * B ^ 2 := mul_le_mul_of_nonneg_left (hz t (Nat.lt_succ_self t)) hvv
        _ = B ^ 2 * dotProduct v v := mul_comm _ _
    have hstep :
        γ * ((γ ^ t * ε + (1 - γ ^ t) * (B ^ 2 / (1 - γ))) * dotProduct v v) +
          B ^ 2 * dotProduct v v =
        (γ ^ (t + 1) * ε + (1 - γ ^ (t + 1)) * (B ^ 2 / (1 - γ))) * dotProduct v v := by
      have hcancel : (1 - γ) * (B ^ 2 / (1 - γ)) = B ^ 2 :=
        mul_div_cancel₀ _ h1γ.ne'
      calc γ * ((γ ^ t * ε + (1 - γ ^ t) * (B ^ 2 / (1 - γ))) * dotProduct v v) +
            B ^ 2 * dotProduct v v
          = (γ ^ (t + 1) * ε + (γ - γ ^ (t + 1)) * (B ^ 2 / (1 - γ)) +
              (1 - γ) * (B ^ 2 / (1 - γ))) * dotProduct v v := by
              rw [hcancel, pow_succ']
              ring
        _ = (γ ^ (t + 1) * ε + (1 - γ ^ (t + 1)) * (B ^ 2 / (1 - γ))) * dotProduct v v := by
              ring
    linarith [mul_le_mul_of_nonneg_left hih hγ0]

/-- **Discounted elliptic potential inequality**: for `0 < ε`, `0 < γ < 1`, and regressors
satisfying `dotProduct (z t) (z t) ≤ B ^ 2` for `t < T`, the cumulative leverage score
`∑ t ∈ Finset.range T, dotProduct (z t) ((discountedGramSeq γ ε z (t + 1))⁻¹ *ᵥ z t)` is bounded
by `(Fintype.card n : ℝ) * Real.log (1 + B ^ 2 / (ε * (1 - γ))) -
  (Fintype.card n : ℝ) * (T : ℝ) * Real.log γ`. -/
theorem elliptic_potential_discountedGramSeq_le {n : Type*} [Fintype n] [DecidableEq n]
    {γ ε B : ℝ} (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ < 1) {z : ℕ → (n → ℝ)} {T : ℕ}
    (hz : ∀ t < T, dotProduct (z t) (z t) ≤ B ^ 2) :
    ∑ t ∈ Finset.range T, dotProduct (z t) ((discountedGramSeq γ ε z (t + 1))⁻¹ *ᵥ z t) ≤
      (Fintype.card n : ℝ) * Real.log (1 + B ^ 2 / (ε * (1 - γ))) -
        (Fintype.card n : ℝ) * (T : ℝ) * Real.log γ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hstep : ∀ t : ℕ,
      dotProduct (z t) ((discountedGramSeq γ ε z (t + 1))⁻¹ *ᵥ z t) ≤
        Real.log (discountedGramSeq γ ε z (t + 1)).det -
          Real.log (discountedGramSeq γ ε z t).det -
          (Fintype.card n : ℝ) * Real.log γ := by
    intro t
    have hPt : (discountedGramSeq γ ε z t).PosDef := discountedGramSeq_posDef hε hγ0 z t
    have hPt1 : (discountedGramSeq γ ε z (t + 1)).PosDef :=
      discountedGramSeq_posDef hε hγ0 z (t + 1)
    have hγPt : (γ • discountedGramSeq γ ε z t).PosDef := hPt.smul hγ0
    rw [discountedGramSeq_succ]
    have hquad := quadForm_inv_add_vecMulVec_le_log_det hγPt (z t)
    have hdet_γ : (γ • discountedGramSeq γ ε z t).det =
        γ ^ (Fintype.card n) * (discountedGramSeq γ ε z t).det :=
      det_smul _ _
    have hlog :
        Real.log ((γ • discountedGramSeq γ ε z t + Matrix.vecMulVec (z t) (z t)).det /
          (γ • discountedGramSeq γ ε z t).det) =
        Real.log (γ • discountedGramSeq γ ε z t + Matrix.vecMulVec (z t) (z t)).det -
          Real.log (discountedGramSeq γ ε z t).det -
          (Fintype.card n : ℝ) * Real.log γ := by
      have hnum_pos :
          0 < (γ • discountedGramSeq γ ε z t + Matrix.vecMulVec (z t) (z t)).det := by
        simpa [discountedGramSeq_succ] using hPt1.det_pos
      have hden_pos : 0 < (γ • discountedGramSeq γ ε z t).det := hγPt.det_pos
      rw [Real.log_div hnum_pos.ne' hden_pos.ne', hdet_γ,
        Real.log_mul (pow_pos hγ0 _).ne' hPt.det_pos.ne', Real.log_pow]
      ring
    linarith
  have hsum :
      ∑ t ∈ Finset.range T, dotProduct (z t) ((discountedGramSeq γ ε z (t + 1))⁻¹ *ᵥ z t) ≤
        Real.log (discountedGramSeq γ ε z T).det -
          Real.log (discountedGramSeq γ ε z 0).det -
          (Fintype.card n : ℝ) * (T : ℝ) * Real.log γ := by
    calc
      ∑ t ∈ Finset.range T, dotProduct (z t) ((discountedGramSeq γ ε z (t + 1))⁻¹ *ᵥ z t)
        ≤ ∑ t ∈ Finset.range T,
            (Real.log (discountedGramSeq γ ε z (t + 1)).det -
              Real.log (discountedGramSeq γ ε z t).det -
              (Fintype.card n : ℝ) * Real.log γ) :=
          Finset.sum_le_sum fun t _ ↦ hstep t
      _ = (∑ t ∈ Finset.range T,
            (Real.log (discountedGramSeq γ ε z (t + 1)).det -
              Real.log (discountedGramSeq γ ε z t).det)) -
            ∑ _t ∈ Finset.range T, (Fintype.card n : ℝ) * Real.log γ := by
          simp only [Finset.sum_sub_distrib]
      _ = Real.log (discountedGramSeq γ ε z T).det -
            Real.log (discountedGramSeq γ ε z 0).det -
            (Fintype.card n : ℝ) * (T : ℝ) * Real.log γ := by
          rw [Finset.sum_range_sub (fun t ↦ Real.log (discountedGramSeq γ ε z t).det) T,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hPT : (discountedGramSeq γ ε z T).PosDef := discountedGramSeq_posDef hε hγ0 z T
  have hdiag_le : ∀ i : n, discountedGramSeq γ ε z T i i ≤ ε + B ^ 2 / (1 - γ) := by
    intro i
    have hq := discountedGramSeq_quad_le hε hγ0.le hγ1 hz (Pi.single i 1)
    have hlhs : dotProduct (Pi.single i (1 : ℝ))
        (discountedGramSeq γ ε z T *ᵥ Pi.single i 1) = discountedGramSeq γ ε z T i i := by
      simp [dotProduct, mulVec, Pi.single_apply]
    have hrhs : dotProduct (Pi.single i (1 : ℝ)) (Pi.single i 1) = 1 := by
      simp [dotProduct, Pi.single_apply]
    rw [hlhs, hrhs, mul_one] at hq
    exact hq
  have hdiag_nonneg : ∀ i : n, 0 ≤ discountedGramSeq γ ε z T i i := by
    intro i
    have hq := hPT.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1)
    simpa [star_trivial, dotProduct, mulVec, Pi.single_apply] using hq
  have hprod_le :
      ∏ i : n, discountedGramSeq γ ε z T i i ≤ ∏ _i : n, (ε + B ^ 2 / (1 - γ)) := by
    induction (Finset.univ : Finset n) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hdiag_le a) ih (Finset.prod_nonneg fun i _ ↦ hdiag_nonneg i)
        (le_trans (hdiag_nonneg a) (hdiag_le a))
  have hdet_bound :
      (discountedGramSeq γ ε z T).det ≤ (ε + B ^ 2 / (1 - γ)) ^ Fintype.card n := by
    calc (discountedGramSeq γ ε z T).det
        ≤ ∏ i : n, discountedGramSeq γ ε z T i i := hPT.posSemidef.det_le_prod_diag
      _ ≤ ∏ _i : n, (ε + B ^ 2 / (1 - γ)) := hprod_le
      _ = (ε + B ^ 2 / (1 - γ)) ^ Fintype.card n := by
          simp [Finset.prod_const, Finset.card_univ]
  have hP0_det : (discountedGramSeq γ ε z 0).det = ε ^ Fintype.card n := by
    rw [discountedGramSeq_zero, det_smul, det_one, mul_one]
  have hlog_ratio :
      Real.log (discountedGramSeq γ ε z T).det - Real.log (discountedGramSeq γ ε z 0).det ≤
        (Fintype.card n : ℝ) * Real.log (1 + B ^ 2 / (ε * (1 - γ))) := by
    have hpos_cap : 0 < ε + B ^ 2 / (1 - γ) := by
      have : 0 ≤ B ^ 2 / (1 - γ) := div_nonneg (sq_nonneg B) h1γ.le
      linarith
    have hlog_le :
        Real.log (discountedGramSeq γ ε z T).det ≤
          (Fintype.card n : ℝ) * Real.log (ε + B ^ 2 / (1 - γ)) := by
      calc Real.log (discountedGramSeq γ ε z T).det
          ≤ Real.log ((ε + B ^ 2 / (1 - γ)) ^ Fintype.card n) :=
            Real.log_le_log hPT.det_pos hdet_bound
        _ = (Fintype.card n : ℝ) * Real.log (ε + B ^ 2 / (1 - γ)) :=
            Real.log_pow _ _
    rw [hP0_det, Real.log_pow]
    have hdiv : (ε + B ^ 2 / (1 - γ)) / ε = 1 + B ^ 2 / (ε * (1 - γ)) := by
      field_simp [hε.ne', h1γ.ne']
    calc Real.log (discountedGramSeq γ ε z T).det - (Fintype.card n : ℝ) * Real.log ε
        ≤ (Fintype.card n : ℝ) * Real.log (ε + B ^ 2 / (1 - γ)) -
            (Fintype.card n : ℝ) * Real.log ε := by linarith
      _ = (Fintype.card n : ℝ) *
            (Real.log (ε + B ^ 2 / (1 - γ)) - Real.log ε) := by ring
      _ = (Fintype.card n : ℝ) * Real.log ((ε + B ^ 2 / (1 - γ)) / ε) := by
            rw [Real.log_div hpos_cap.ne' hε.ne']
      _ = (Fintype.card n : ℝ) * Real.log (1 + B ^ 2 / (ε * (1 - γ))) := by
            rw [hdiv]
  linarith

end RankOneEllipticPotential

/-! ### Concrete Two-Dimensional Witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: `colWeightedFrobeniusNormSq 1 !![1, 2; 3, 4] = 30`. -/
theorem colWeightedFrobeniusNormSq_one_finTwo :
    colWeightedFrobeniusNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) !![1, 2; 3, 4] = 30 := by
  rw [colWeightedFrobeniusNormSq_one]
  simp [Fin.sum_univ_two]
  norm_num

/-- Strictness witness on `Fin 2` for `quadForm_inv_add_vecMulVec_le_log_det`: at `P = 1` and
`z = ![1, 0]`, the left-hand side equals `1 / 2` while the right-hand side equals `Real.log 2`,
satisfying `1 / 2 < Real.log 2`. -/
theorem quadForm_inv_add_vecMulVec_lt_log_det_finTwo :
    dotProduct (![1, 0] : Fin 2 → ℝ)
        (((1 : Matrix (Fin 2) (Fin 2) ℝ) + Matrix.vecMulVec ![1, 0] ![1, 0])⁻¹ *ᵥ ![1, 0]) <
      Real.log
        (((1 : Matrix (Fin 2) (Fin 2) ℝ) + Matrix.vecMulVec ![1, 0] ![1, 0]).det /
          (1 : Matrix (Fin 2) (Fin 2) ℝ).det) := by
  have hP : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := PosDef.one
  have hdet : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + Matrix.vecMulVec ![1, 0] ![1, 0]).det = 2 := by
    rw [det_add_vecMulVec_eq_mul hP.isUnit]
    simp [dotProduct, Fin.sum_univ_two]
    norm_num
  have hMdet : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) + Matrix.vecMulVec ![1, 0] ![1, 0]).det := by
    rw [hdet]
    norm_num
  have hsm : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + Matrix.vecMulVec ![1, 0] ![1, 0]) *ᵥ
      ((2 : ℝ)⁻¹ • (![1, 0] : Fin 2 → ℝ)) = ![1, 0] := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply];
      norm_num
  have hinv : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + Matrix.vecMulVec ![1, 0] ![1, 0])⁻¹ *ᵥ ![1, 0] =
      (2 : ℝ)⁻¹ • (![1, 0] : Fin 2 → ℝ) := by
    calc
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) + Matrix.vecMulVec ![1, 0] ![1, 0])⁻¹ *ᵥ ![1, 0]
        = ((1 : Matrix (Fin 2) (Fin 2) ℝ) + Matrix.vecMulVec ![1, 0] ![1, 0])⁻¹ *ᵥ
            (((1 : Matrix (Fin 2) (Fin 2) ℝ) + Matrix.vecMulVec ![1, 0] ![1, 0]) *ᵥ
              ((2 : ℝ)⁻¹ • (![1, 0] : Fin 2 → ℝ))) := by rw [hsm]
      _ = (((1 : Matrix (Fin 2) (Fin 2) ℝ) + Matrix.vecMulVec ![1, 0] ![1, 0])⁻¹ *
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) + Matrix.vecMulVec ![1, 0] ![1, 0])) *ᵥ
            ((2 : ℝ)⁻¹ • (![1, 0] : Fin 2 → ℝ)) := mulVec_mulVec ..
      _ = (2 : ℝ)⁻¹ • (![1, 0] : Fin 2 → ℝ) := by
          rw [Matrix.nonsing_inv_mul _ hMdet, one_mulVec]
  rw [hinv, hdet, det_one, div_one]
  have hlhs : dotProduct (![1, 0] : Fin 2 → ℝ) ((2 : ℝ)⁻¹ • (![1, 0] : Fin 2 → ℝ)) = 1 / 2 := by
    simp [dotProduct, Fin.sum_univ_two]
  rw [hlhs, Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have hneg : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
    rw [Real.exp_neg] at hneg
    have hinv_lt : (Real.exp (1 / 2 : ℝ))⁻¹⁻¹ < (1 / 2 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) hneg
    simpa using hinv_lt
  exact hexp_half

end Witnesses

end Matrix

end
