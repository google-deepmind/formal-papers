module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic

/-!
# Analytic Theory of the Hadamard Product: Kronecker Norms, Schur Multipliers, and Oppenheim

For matrices $A, B \in M_{m \times n}(\mathbb{K})$ (`[RCLike 𝕜]`), this module develops the
spectral-norm, Frobenius-norm, Loewner-order, and determinant theory of the Hadamard product
$A \odot B$ (`Matrix.hadamard`, `A ⊙ B`) and Kronecker product $A \otimes B$ (`A ⊗ₖ B`):
isometric diagonal selection $A \odot B = J_m^* (A \otimes B) J_n$, Euclidean row and column
envelopes $r_{\max}(A)$ and $c_{\max}(A)$, Loewner monotonicity and Hermitian–PSD diagonal
sandwiches, rectangular Kronecker spectral multiplicativity
$\|A \otimes B\|_{2 \to 2} = \|A\|_{2 \to 2}\|B\|_{2 \to 2}$, Schur's operator, Frobenius,
envelope, and PSD multiplier bounds (with all-ones separation), and Oppenheim's and Schur's PSD
determinant inequalities (building on Hadamard's determinant inequality from
`TauCeti.Analysis.InnerProductSpace.Gram.Hadamard`), with strict $2 \times 2$ separation
($9 < 12 < 15$).

## Main declarations

- `Matrix.diagSelect`, `Matrix.maxRowEuclideanNorm`, `Matrix.maxColEuclideanNorm`,
  `Matrix.conjTranspose_diagSelect_mul_self`, `Matrix.l2_opNorm_diagSelect`,
  `Matrix.hadamard_eq_conjTranspose_diagSelect_mul_kronecker_mul`,
  `Matrix.hadamard_mono_of_nonneg`, `Matrix.l2_opNorm_kronecker`,
  `Matrix.l2_opNorm_hadamard_le`, `Matrix.frobenius_norm_hadamard_le_opNorm_toEuclideanCLM_mul`,
  `Matrix.l2_opNorm_hadamard_le_maxRowEuclideanNorm_mul_maxColEuclideanNorm`,
  `Matrix.PosSemidef.l2_opNorm_hadamard_le_sSup_re_diag_mul`,
  `Matrix.PosSemidef.l2_opNorm_hadamard_le_of_diag_eq_one`,
  `Matrix.PosSemidef.det_mul_prod_diag_le_det_hadamard`,
  `Matrix.PosSemidef.det_mul_det_le_det_hadamard`, `Matrix.oppenheimSeparationMatrix`.

## Source correspondence

- `Matrix.diagSelect`, `Matrix.maxRowEuclideanNorm`,
  `Matrix.maxRowEuclideanNorm_eq_sSup`, `Matrix.maxColEuclideanNorm`,
  `Matrix.maxColEuclideanNorm_eq_sSup`.
- `Matrix.transpose_diagSelect_mul_self`,
  `Matrix.conjTranspose_diagSelect_mul_self`, `Matrix.l2_opNorm_diagSelect_le_one`,
  `Matrix.l2_opNorm_diagSelect`, `Matrix.hadamard_eq_transpose_diagSelect_mul_kronecker_mul`,
  `Matrix.hadamard_eq_conjTranspose_diagSelect_mul_kronecker_mul`,
  `Matrix.hadamard_eq_submatrix_kronecker`, `Matrix.hadamard_nonneg`,
  `Matrix.hadamard_mono_of_nonneg`, `Matrix.PosSemidef.smul_diagonal_diag_le_hadamard`,
  `Matrix.PosSemidef.hadamard_le_smul_diagonal_diag`, `Matrix.l2_opNorm_kronecker`.
- `Matrix.l2_opNorm_hadamard_le`,
  `Matrix.sum_norm_sq_hadamard_le_l2_opNorm_sq_mul`,
  `Matrix.sqrt_sum_norm_sq_hadamard_le_l2_opNorm_mul`,
  `Matrix.frobenius_norm_hadamard_le_opNorm_toEuclideanLin_mul`,
  `Matrix.frobenius_norm_hadamard_le_opNorm_toEuclideanCLM_mul`,
  `Matrix.maxRowEuclideanNorm_le_l2_opNorm`, `Matrix.maxColEuclideanNorm_le_l2_opNorm`,
  `Matrix.l2_opNorm_hadamard_le_maxRowEuclideanNorm_mul_maxColEuclideanNorm`,
  `Matrix.PosSemidef.sSup_re_diag_nonneg`, `Matrix.PosSemidef.l2_opNorm_hadamard_le_of_re_diag_le`,
  `Matrix.PosSemidef.l2_opNorm_hadamard_le_sSup_re_diag_mul`,
  `Matrix.PosSemidef.l2_opNorm_hadamard_le_of_diag_eq_one`, `Matrix.posSemidef_of_one`,
  `Matrix.of_one_apply_diag`, `Matrix.l2_opNorm_of_one`,
  `Matrix.l2_opNorm_hadamard_of_one_one_lt_mul`.
- `Matrix.PosSemidef.det_mul_prod_diag_le_det_hadamard`,
  `Matrix.PosSemidef.re_det_mul_prod_re_diag_le_re_det_hadamard`,
  `Matrix.PosSemidef.det_mul_det_le_det_mul_prod_diag`,
  `Matrix.PosSemidef.det_mul_det_le_det_hadamard`,
  `Matrix.PosSemidef.re_det_mul_re_det_le_re_det_hadamard`, `Matrix.oppenheimSeparationMatrix`,
  `Matrix.posDef_oppenheimSeparationMatrix`, `Matrix.oppenheimSeparationMatrix_strict_bounds`.
-/

public section

open scoped Matrix Kronecker NNReal

namespace Matrix

noncomputable section

/-! ### Diagonal Selection Matrix and Algebraic Kronecker Compression -/

section DiagSelect

/-- The diagonal selection matrix $J_I \in M_{(I \times I) \times I}(R)$ with entries
$(J_I)_{(i_1, i_2), i} = 1$ when $i_1 = i_2 = i$ and $0$ otherwise. -/
def diagSelect (R I : Type*) [Zero R] [One R] [DecidableEq I] : Matrix (I × I) I R :=
  Matrix.of fun p i ↦ if p.1 = i ∧ p.2 = i then 1 else 0

/-- Definitional expansion of `Matrix.diagSelect`. -/
theorem diagSelect_def (R I : Type*) [Zero R] [One R] [DecidableEq I] :
    diagSelect R I = Matrix.of fun p i ↦ if p.1 = i ∧ p.2 = i then 1 else 0 := by rfl

/-- Entrywise evaluation of `Matrix.diagSelect`. -/
@[simp, grind =] theorem diagSelect_apply {R I : Type*} [Zero R] [One R] [DecidableEq I]
    (p : I × I) (i : I) : diagSelect R I p i = if p.1 = i ∧ p.2 = i then 1 else 0 := by rfl

/-- Along the diagonal embedding $i \mapsto (i, i)$, `diagSelect` evaluates to $1$. -/
theorem diagSelect_apply_diag {R I : Type*} [Zero R] [One R] [DecidableEq I] (i : I) :
    diagSelect R I (i, i) i = 1 := by simp

/-- Explicit entry formula for the transpose of `diagSelect`. -/
theorem transpose_diagSelect (R I : Type*) [Zero R] [One R] [DecidableEq I] :
    (diagSelect R I)ᵀ = Matrix.of fun i p ↦ if p.1 = i ∧ p.2 = i then 1 else 0 := by rfl

/-- Since `Matrix.diagSelect` has `{0, 1}` entries, its conjugate transpose equals its transpose. -/
@[simp] theorem conjTranspose_diagSelect {R I : Type*} [NonAssocSemiring R] [StarRing R]
    [DecidableEq I] :
    (diagSelect R I)ᴴ = (diagSelect R I)ᵀ := by
  ext i p
  simp only [conjTranspose_apply, transpose_apply, diagSelect_apply]
  split_ifs <;> simp

/-- Over any non-associative semiring, the columns of `diagSelect` are orthonormal:
$J_I^{\mathsf{T}} J_I = I_I$. -/
@[simp] theorem transpose_diagSelect_mul_self (R I : Type*) [NonAssocSemiring R] [Fintype I]
    [DecidableEq I] : (diagSelect R I)ᵀ * diagSelect R I = 1 := by
  ext r s
  rw [Matrix.mul_apply]
  by_cases hrs : r = s
  · subst hrs
    rw [Matrix.one_apply_eq, Finset.sum_eq_single (r, r)]
    · simp
    · rintro ⟨i₁, i₂⟩ _ hne
      simp [show ¬ (i₁ = r ∧ i₂ = r) from fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [Matrix.one_apply_ne hrs]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [transpose_apply, diagSelect_apply, diagSelect_apply]
    split_ifs with hpr hps <;>
      first | exact absurd (hpr.1.symm.trans hps.1) hrs | exact mul_zero _ | exact zero_mul _

/-- Over any star non-associative semiring, `diagSelect` satisfies $J_I^* J_I = I_I$. -/
theorem conjTranspose_diagSelect_mul_self (R I : Type*) [NonAssocSemiring R] [StarRing R]
    [Fintype I] [DecidableEq I] : (diagSelect R I)ᴴ * diagSelect R I = 1 := by
  rw [conjTranspose_diagSelect, transpose_diagSelect_mul_self]

/-- The Hadamard product is the principal diagonal submatrix of the Kronecker product along
$i \mapsto (i, i)$ and $j \mapsto (j, j)$. -/
theorem hadamard_eq_submatrix_kronecker {R m n : Type*} [Mul R] (A B : Matrix m n R) :
    A ⊙ B = (A ⊗ₖ B).submatrix (fun i ↦ (i, i)) (fun j ↦ (j, j)) := by ext i j; rfl

/-- Algebraic compression identity $A \odot B = J_m^{\mathsf{T}} (A \otimes B) J_n$. -/
theorem hadamard_eq_transpose_diagSelect_mul_kronecker_mul {R m n : Type*} [NonAssocSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A B : Matrix m n R) :
    A ⊙ B = (diagSelect R m)ᵀ * (A ⊗ₖ B) * diagSelect R n := by
  ext i j
  rw [hadamard_apply, Matrix.mul_apply, Finset.sum_eq_single (j, j)]
  · rw [diagSelect_apply_diag, mul_one, Matrix.mul_apply, Finset.sum_eq_single (i, i)]
    · simp
    · rintro ⟨i₁, i₂⟩ _ hne
      simp [show ¬ (i₁ = i ∧ i₂ = i) from fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rintro ⟨j₁, j₂⟩ _ hne
    simp [show ¬ (j₁ = j ∧ j₂ = j) from fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Star-compression identity $A \odot B = J_m^* (A \otimes B) J_n$. -/
theorem hadamard_eq_conjTranspose_diagSelect_mul_kronecker_mul {R m n : Type*} [NonAssocSemiring R]
    [StarRing R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A B : Matrix m n R) :
    A ⊙ B = (diagSelect R m)ᴴ * (A ⊗ₖ B) * diagSelect R n := by
  rw [conjTranspose_diagSelect, hadamard_eq_transpose_diagSelect_mul_kronecker_mul]

end DiagSelect

/-! ### Euclidean Row and Column Envelope Norms -/

section RowColEnvelope

variable {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]

/-- The maximum Euclidean row norm
$r_{\max}(A) = \sup_{i \in m} (\sum_{j \in n} \|A_{ij}\|^2)^{1/2}$ of a finite matrix $A$, equal
to $0$ when the row index type $m$ is empty. -/
def maxRowEuclideanNorm (A : Matrix m n α) : ℝ :=
  ↑(Finset.univ.sup fun i : m ↦ ‖WithLp.toLp 2 (A i)‖₊)

/-- Definitional expansion of `Matrix.maxRowEuclideanNorm`. -/
theorem maxRowEuclideanNorm_def (A : Matrix m n α) :
    A.maxRowEuclideanNorm = ↑(Finset.univ.sup fun i : m ↦ ‖WithLp.toLp 2 (A i)‖₊) := by rfl

/-- The maximum Euclidean column norm
$c_{\max}(A) = \sup_{j \in n} (\sum_{i \in m} \|A_{ij}\|^2)^{1/2}$ of a finite matrix $A$, equal
to $0$ when the column index type $n$ is empty. -/
def maxColEuclideanNorm (A : Matrix m n α) : ℝ :=
  ↑(Finset.univ.sup fun j : n ↦ ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖₊)

/-- Definitional expansion of `Matrix.maxColEuclideanNorm`. -/
theorem maxColEuclideanNorm_def (A : Matrix m n α) : A.maxColEuclideanNorm =
    ↑(Finset.univ.sup fun j : n ↦ ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖₊) := by rfl

/-- On an empty row index type `m`, `A.maxRowEuclideanNorm` equals `0`. -/
@[simp] theorem maxRowEuclideanNorm_of_isEmpty [IsEmpty m] (A : Matrix m n α) :
    A.maxRowEuclideanNorm = 0 := by rw [maxRowEuclideanNorm_def]; simp

/-- On an empty column index type `n`, `A.maxColEuclideanNorm` equals `0`. -/
@[simp] theorem maxColEuclideanNorm_of_isEmpty [IsEmpty n] (A : Matrix m n α) :
    A.maxColEuclideanNorm = 0 := by rw [maxColEuclideanNorm_def]; simp

/-- Nonnegativity of the maximum Euclidean row norm. -/
theorem maxRowEuclideanNorm_nonneg (A : Matrix m n α) : 0 ≤ A.maxRowEuclideanNorm :=
  maxRowEuclideanNorm_def A ▸ NNReal.coe_nonneg _

/-- Nonnegativity of the maximum Euclidean column norm. -/
theorem maxColEuclideanNorm_nonneg (A : Matrix m n α) : 0 ≤ A.maxColEuclideanNorm :=
  maxColEuclideanNorm_def A ▸ NNReal.coe_nonneg _

/-- Every Euclidean row norm $(\sum_j \|A_{ij}\|^2)^{1/2}$ is bounded by `A.maxRowEuclideanNorm`. -/
theorem sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm (A : Matrix m n α) (i : m) :
    Real.sqrt (∑ j : n, ‖A i j‖ ^ 2) ≤ A.maxRowEuclideanNorm := by
  rw [maxRowEuclideanNorm_def, ← PiLp.norm_eq_of_L2 (WithLp.toLp 2 (A i)), ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun r : m ↦ ‖WithLp.toLp 2 (A r)‖₊) (Finset.mem_univ i))

/-- Every Euclidean column norm $(\sum_i \|A_{ij}\|^2)^{1/2}$ is bounded by
`A.maxColEuclideanNorm`. -/
theorem sqrt_sum_norm_sq_col_le_maxColEuclideanNorm (A : Matrix m n α) (j : n) :
    Real.sqrt (∑ i : m, ‖A i j‖ ^ 2) ≤ A.maxColEuclideanNorm := by
  rw [maxColEuclideanNorm_def, ← PiLp.norm_eq_of_L2 (WithLp.toLp 2 fun i : m ↦ A i j), ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun c : n ↦ ‖WithLp.toLp 2 (fun i : m ↦ A i c)‖₊) (Finset.mem_univ j))

/-- Squared Euclidean row sum bound $\sum_j \|A_{ij}\|^2 \le r_{\max}(A)^2$. -/
theorem sum_norm_sq_row_le_maxRowEuclideanNorm_sq (A : Matrix m n α) (i : m) :
    ∑ j : n, ‖A i j‖ ^ 2 ≤ A.maxRowEuclideanNorm ^ 2 := by
  rw [← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (A.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i) 2

/-- Squared Euclidean column sum bound $\sum_i \|A_{ij}\|^2 \le c_{\max}(A)^2$. -/
theorem sum_norm_sq_col_le_maxColEuclideanNorm_sq (A : Matrix m n α) (j : n) :
    ∑ i : m, ‖A i j‖ ^ 2 ≤ A.maxColEuclideanNorm ^ 2 := by
  rw [← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (A.sqrt_sum_norm_sq_col_le_maxColEuclideanNorm j) 2

/-- Universal upper-bound characterization of `maxRowEuclideanNorm` for nonnegative bounds `c`. -/
theorem maxRowEuclideanNorm_le_iff (A : Matrix m n α) {c : ℝ} (hc : 0 ≤ c) :
    A.maxRowEuclideanNorm ≤ c ↔ ∀ i : m, Real.sqrt (∑ j : n, ‖A i j‖ ^ 2) ≤ c := by
  refine ⟨fun h i ↦ (A.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i).trans h, fun h ↦ ?_⟩
  rw [maxRowEuclideanNorm_def, ← NNReal.coe_mk c hc, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro i _
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mk, PiLp.norm_eq_of_L2]
  exact h i

/-- Universal upper-bound characterization of `maxColEuclideanNorm` for nonnegative bounds `c`. -/
theorem maxColEuclideanNorm_le_iff (A : Matrix m n α) {c : ℝ} (hc : 0 ≤ c) :
    A.maxColEuclideanNorm ≤ c ↔ ∀ j : n, Real.sqrt (∑ i : m, ‖A i j‖ ^ 2) ≤ c := by
  refine ⟨fun h j ↦ (A.sqrt_sum_norm_sq_col_le_maxColEuclideanNorm j).trans h, fun h ↦ ?_⟩
  rw [maxColEuclideanNorm_def, ← NNReal.coe_mk c hc, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro j _
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mk, PiLp.norm_eq_of_L2]
  exact h j

/-- The zero matrix has maximum Euclidean row norm `0`. -/
@[simp] theorem maxRowEuclideanNorm_zero : (0 : Matrix m n α).maxRowEuclideanNorm = 0 :=
  le_antisymm ((maxRowEuclideanNorm_le_iff _ le_rfl).mpr fun _ ↦ by simp)
    (maxRowEuclideanNorm_nonneg _)

/-- The zero matrix has maximum Euclidean column norm `0`. -/
@[simp] theorem maxColEuclideanNorm_zero : (0 : Matrix m n α).maxColEuclideanNorm = 0 :=
  le_antisymm ((maxColEuclideanNorm_le_iff _ le_rfl).mpr fun _ ↦ by simp)
    (maxColEuclideanNorm_nonneg _)

/-- Transposing swaps maximum Euclidean row and column norms: `Aᵀ.maxRowEuclideanNorm =
A.maxColEuclideanNorm`. -/
@[simp] theorem maxRowEuclideanNorm_transpose (A : Matrix m n α) :
    Aᵀ.maxRowEuclideanNorm = A.maxColEuclideanNorm := by rfl

/-- Transposing swaps maximum Euclidean column and row norms: `Aᵀ.maxColEuclideanNorm =
A.maxRowEuclideanNorm`. -/
@[simp] theorem maxColEuclideanNorm_transpose (A : Matrix m n α) :
    Aᵀ.maxColEuclideanNorm = A.maxRowEuclideanNorm := by rfl

/-- `maxRowEuclideanNorm` agrees with the real supremum
`sSup ((fun i ↦ Real.sqrt (∑ j, ‖A i j‖ ^ 2)) '' Set.univ)` across empty and nonempty index sets. -/
theorem maxRowEuclideanNorm_eq_sSup (A : Matrix m n α) :
    A.maxRowEuclideanNorm =
      sSup ((fun i : m ↦ Real.sqrt (∑ j : n, ‖A i j‖ ^ 2)) '' Set.univ) := by
  rcases isEmpty_or_nonempty m with hm | ⟨⟨i₀⟩⟩
  · simp [Set.eq_empty_of_isEmpty]
  · refine le_antisymm ?_ (csSup_le ⟨_, ⟨i₀, Set.mem_univ i₀, rfl⟩⟩ ?_)
    · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ i₀⟩
        (fun i : m ↦ ‖WithLp.toLp 2 (A i)‖₊)
      rw [maxRowEuclideanNorm_def, hi, coe_nnNorm, PiLp.norm_eq_of_L2]
      exact le_csSup ⟨A.maxRowEuclideanNorm, by
        rintro _ ⟨r, -, rfl⟩
        exact A.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm r⟩ ⟨i, Set.mem_univ i, rfl⟩
    · rintro _ ⟨i, -, rfl⟩
      exact A.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i

/-- `maxColEuclideanNorm` agrees with the real supremum
`sSup ((fun j ↦ Real.sqrt (∑ i, ‖A i j‖ ^ 2)) '' Set.univ)` across empty and nonempty index sets. -/
theorem maxColEuclideanNorm_eq_sSup (A : Matrix m n α) :
    A.maxColEuclideanNorm = sSup ((fun j : n ↦ Real.sqrt (∑ i : m, ‖A i j‖ ^ 2)) '' Set.univ) := by
  rw [← maxRowEuclideanNorm_transpose, maxRowEuclideanNorm_eq_sSup]; rfl

/-- Conjugate-transposing swaps maximum Euclidean row and column norms:
`Aᴴ.maxRowEuclideanNorm = A.maxColEuclideanNorm`. -/
@[simp] theorem maxRowEuclideanNorm_conjTranspose [StarAddMonoid α] [NormedStarGroup α]
    (A : Matrix m n α) : Aᴴ.maxRowEuclideanNorm = A.maxColEuclideanNorm := by
  refine le_antisymm
    ((maxRowEuclideanNorm_le_iff _ A.maxColEuclideanNorm_nonneg).mpr fun j ↦ ?_)
    ((maxColEuclideanNorm_le_iff _ Aᴴ.maxRowEuclideanNorm_nonneg).mpr fun j ↦ ?_)
  · simpa only [conjTranspose_apply, norm_star] using
      A.sqrt_sum_norm_sq_col_le_maxColEuclideanNorm j
  · simpa only [conjTranspose_apply, norm_star] using
      Aᴴ.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm j

/-- Conjugate-transposing swaps maximum Euclidean column and row norms:
`Aᴴ.maxColEuclideanNorm = A.maxRowEuclideanNorm`. -/
@[simp] theorem maxColEuclideanNorm_conjTranspose [StarAddMonoid α] [NormedStarGroup α]
    (A : Matrix m n α) : Aᴴ.maxColEuclideanNorm = A.maxRowEuclideanNorm := by
  simpa only [conjTranspose_conjTranspose] using (maxRowEuclideanNorm_conjTranspose Aᴴ).symm

end RowColEnvelope

/-! ### Loewner Monotonicity and Hermitian–PSD Diagonal Sandwich -/

section LoewnerOrder

open scoped MatrixOrder ComplexOrder

variable {𝕜 n : Type*} [RCLike 𝕜]

private lemma sub_hadamard {α m n : Type*} [NonUnitalNonAssocRing α] (A B C : Matrix m n α) :
    (A - B) ⊙ C = A ⊙ C - B ⊙ C :=
  ext fun _ _ ↦ sub_mul _ _ _

private lemma hadamard_sub {α m n : Type*} [NonUnitalNonAssocRing α] (A B C : Matrix m n α) :
    A ⊙ (B - C) = A ⊙ B - A ⊙ C :=
  ext fun _ _ ↦ mul_sub _ _ _

/-- In the Loewner partial order, the Hadamard product of nonnegative matrices is nonnegative. -/
theorem hadamard_nonneg {A B : Matrix n n 𝕜} (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ A ⊙ B :=
  Matrix.nonneg_iff_posSemidef.mpr
    ((Matrix.nonneg_iff_posSemidef.mp hA).hadamard (Matrix.nonneg_iff_posSemidef.mp hB))

/-- Loewner monotonicity of the Hadamard product on the positive-semidefinite cone: if
$0 \le A_1 \le A_2$ and $0 \le B_1 \le B_2$, then $A_1 \odot B_1 \le A_2 \odot B_2$. -/
theorem hadamard_mono_of_nonneg {A₁ A₂ B₁ B₂ : Matrix n n 𝕜}
    (hA₁ : 0 ≤ A₁) (hA : A₁ ≤ A₂) (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂) :
    A₁ ⊙ B₁ ≤ A₂ ⊙ B₂ := by
  have hB₂ : B₂.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (hB₁.trans hB)
  have hA₁' : A₁.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hA₁
  rw [Matrix.le_iff] at hA hB ⊢
  rw [show A₂ ⊙ B₂ - A₁ ⊙ B₁ = (A₂ - A₁) ⊙ B₂ + A₁ ⊙ (B₂ - B₁) by
    rw [sub_hadamard, hadamard_sub, sub_add_sub_cancel]]
  exact (hA.hadamard hB₂).add (hA₁'.hadamard hB)

/-- Lower Hermitian–PSD diagonal sandwich: if $m \cdot I \le H$ ($m \in \mathbb{R}$) and $P$ is
positive semidefinite, then $m\,\mathrm{diag}(P) \le H \odot P$. -/
theorem PosSemidef.smul_diagonal_diag_le_hadamard [DecidableEq n] {H P : Matrix n n 𝕜} {m : ℝ}
    (hP : P.PosSemidef) (hm : m • (1 : Matrix n n 𝕜) ≤ H) :
    m • diagonal P.diag ≤ H ⊙ P := by
  rw [Matrix.le_iff] at hm ⊢
  rw [show H ⊙ P - m • diagonal P.diag = (H - m • (1 : Matrix n n 𝕜)) ⊙ P by
    rw [sub_hadamard, smul_hadamard, one_hadamard]]
  exact hm.hadamard hP

/-- Upper Hermitian–PSD diagonal sandwich: if $H \le M \cdot I$ ($M \in \mathbb{R}$) and $P$ is
positive semidefinite, then $H \odot P \le M\,\mathrm{diag}(P)$. -/
theorem PosSemidef.hadamard_le_smul_diagonal_diag [DecidableEq n] {H P : Matrix n n 𝕜} {M : ℝ}
    (hP : P.PosSemidef) (hM : H ≤ M • (1 : Matrix n n 𝕜)) :
    H ⊙ P ≤ M • diagonal P.diag := by
  rw [Matrix.le_iff] at hM ⊢
  rw [show M • diagonal P.diag - H ⊙ P = (M • (1 : Matrix n n 𝕜) - H) ⊙ P by
    rw [sub_hadamard, smul_hadamard, one_hadamard]]
  exact hM.hadamard hP

end LoewnerOrder

/-! ### Euclidean Spectral Norms: Compression, Kronecker Multiplicativity, Schur Multipliers -/

section L2OperatorBounds

open scoped Matrix.Norms.L2Operator MatrixOrder InnerProductSpace ComplexOrder

private lemma l2_opNorm_le_of_forall {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n 𝕜} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y : EuclideanSpace 𝕜 n, ‖A.toEuclideanLin y‖ ≤ c * ‖y‖) : ‖A‖ ≤ c :=
  l2_opNorm_def A ▸ ContinuousLinearMap.opNorm_le_bound _ hc h

private lemma norm_toEuclideanLin_le_l2_opNorm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) (y : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin y‖ ≤ ‖A‖ * ‖y‖ := A.l2_opNorm_mulVec y

private lemma l2_opNorm_one_eq_one (𝕜 n : Type*) [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nonempty n] : ‖(1 : Matrix n n 𝕜)‖ = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  exact le_antisymm l2_opNorm_one_le (by
    simpa only [Matrix.one_apply_eq, norm_one] using
      norm_apply_le_l2_opNorm (1 : Matrix n n 𝕜) i₀ i₀)

private lemma norm_toEuclideanLin_le_of_norm_inner_le {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n 𝕜) (y : EuclideanSpace 𝕜 n) {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ x : EuclideanSpace 𝕜 m, ‖⟪x, M.toEuclideanLin y⟫_𝕜‖ ≤ c * ‖y‖ * ‖x‖) :
    ‖M.toEuclideanLin y‖ ≤ c * ‖y‖ := by
  let x : EuclideanSpace 𝕜 m := M.toEuclideanLin y
  by_cases hx : ‖x‖ = 0
  · change ‖x‖ ≤ _
    rw [hx]; positivity
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have hself : ‖x‖ * ‖x‖ = ‖⟪x, M.toEuclideanLin y⟫_𝕜‖ := by
      change ‖x‖ * ‖x‖ = ‖⟪x, x⟫_𝕜‖
      rw [← sq, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.norm_ofReal,
        abs_of_nonneg (sq_nonneg _)]
    exact le_of_mul_le_mul_right (hself ▸ h x) hx_pos

/-- The diagonal selection matrix `diagSelect 𝕜 I` is a Euclidean contraction (`‖J_I‖ ≤ 1`),
including when `I` is empty. -/
theorem l2_opNorm_diagSelect_le_one (𝕜 I : Type*) [RCLike 𝕜] [Fintype I] [DecidableEq I] :
    ‖diagSelect 𝕜 I‖ ≤ 1 := by
  have hsq : ‖diagSelect 𝕜 I‖ * ‖diagSelect 𝕜 I‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, conjTranspose_diagSelect_mul_self]
    exact l2_opNorm_one_le
  nlinarith [norm_nonneg (diagSelect 𝕜 I)]

/-- On a nonempty finite index type `I`, the diagonal selection matrix `diagSelect 𝕜 I` has
Euclidean operator norm $1$. -/
@[simp] theorem l2_opNorm_diagSelect (𝕜 I : Type*) [RCLike 𝕜] [Fintype I] [DecidableEq I]
    [Nonempty I] : ‖diagSelect 𝕜 I‖ = 1 := by
  have hsq : ‖diagSelect 𝕜 I‖ * ‖diagSelect 𝕜 I‖ = 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, conjTranspose_diagSelect_mul_self,
      l2_opNorm_one_eq_one]
  nlinarith [norm_nonneg (diagSelect 𝕜 I)]

/-- Rectangular Euclidean spectral-norm multiplicativity for Kronecker products:
$\|A \otimes B\|_{2 \to 2} = \|A\|_{2 \to 2}\|B\|_{2 \to 2}$ for all rectangular $A$ and $B$. -/
theorem l2_opNorm_kronecker {𝕜 m n k l : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype k] [Fintype l] [DecidableEq l] (A : Matrix m n 𝕜) (B : Matrix k l 𝕜) :
    ‖A ⊗ₖ B‖ = ‖A‖ * ‖B‖ := by
  classical
  refine le_antisymm (l2_opNorm_kronecker_le A B) ?_
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim A 0, norm_zero, zero_mul]; exact norm_nonneg _
  rcases isEmpty_or_nonempty l with hl | hl
  · rw [Subsingleton.elim B 0, norm_zero, mul_zero]; exact norm_nonneg _
  obtain ⟨u, hu1, -, huA⟩ := exists_unit_eigenvector_conjTranspose_mul_self A
  obtain ⟨v, hv1, -, hvB⟩ := exists_unit_eigenvector_conjTranspose_mul_self B
  let w : EuclideanSpace 𝕜 (n × l) := WithLp.toLp 2 fun q ↦ u.ofLp q.1 * v.ofLp q.2
  have hw1 : ‖w‖ = 1 := by
    have hw_sq : ‖w‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ, Finset.sum_product]
      calc
        ∑ j : n, ∑ s : l, ‖w.ofLp (j, s)‖ ^ 2
          = ∑ j : n, ∑ s : l, ‖u.ofLp j‖ ^ 2 * ‖v.ofLp s‖ ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ by
              change ‖u.ofLp j * v.ofLp s‖ ^ 2 = _; rw [norm_mul, mul_pow]
        _ = (∑ j : n, ‖u.ofLp j‖ ^ 2) * ∑ s : l, ‖v.ofLp s‖ ^ 2 := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = 1 := by
            rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, hu1, hv1]; norm_num
    exact (sq_eq_one_iff.mp hw_sq).resolve_right (by linarith [norm_nonneg w])
  have hact (p : m × k) : ((A ⊗ₖ B).toEuclideanLin w).ofLp p =
      (A.toEuclideanLin u).ofLp p.1 * (B.toEuclideanLin v).ofLp p.2 := by
    simp only [toLpLin_apply, mulVec, dotProduct, kroneckerMap_apply, WithLp.ofLp_toLp, w,
      ← Finset.univ_product_univ, Finset.sum_product]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hABw : ‖(A ⊗ₖ B).toEuclideanLin w‖ = ‖A‖ * ‖B‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ, Finset.sum_product]
    calc
      ∑ i : m, ∑ r : k, ‖((A ⊗ₖ B).toEuclideanLin w).ofLp (i, r)‖ ^ 2
        = (∑ i : m, ‖(A.toEuclideanLin u).ofLp i‖ ^ 2) *
            ∑ r : k, ‖(B.toEuclideanLin v).ofLp r‖ ^ 2 := by
          simp_rw [hact, norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = (‖A‖ * ‖B‖) ^ 2 := by
          rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, huA, hvB, mul_pow]
  simpa only [hABw, hw1, mul_one] using norm_toEuclideanLin_le_l2_opNorm (A ⊗ₖ B) w

/-- Spectral submultiplicativity of the Hadamard product on rectangular matrices:
$\|A \odot B\|_{2 \to 2} \le \|A\|_{2 \to 2}\|B\|_{2 \to 2}$. -/
theorem l2_opNorm_hadamard_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n 𝕜) : ‖A ⊙ B‖ ≤ ‖A‖ * ‖B‖ := by
  classical
  rw [hadamard_eq_conjTranspose_diagSelect_mul_kronecker_mul]
  calc
    ‖(diagSelect 𝕜 m)ᴴ * (A ⊗ₖ B) * diagSelect 𝕜 n‖
      ≤ (‖(diagSelect 𝕜 m)ᴴ‖ * ‖A ⊗ₖ B‖) * ‖diagSelect 𝕜 n‖ :=
        (l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    _ = (‖diagSelect 𝕜 m‖ * (‖A‖ * ‖B‖)) * ‖diagSelect 𝕜 n‖ := by
        rw [l2_opNorm_conjTranspose, l2_opNorm_kronecker]
    _ ≤ (1 * (‖A‖ * ‖B‖)) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (l2_opNorm_diagSelect_le_one 𝕜 m) (by positivity))
          (l2_opNorm_diagSelect_le_one 𝕜 n) (norm_nonneg _) (by positivity)
    _ = ‖A‖ * ‖B‖ := by ring

/-- The maximum Euclidean column norm of a rectangular matrix is bounded by its Euclidean
operator norm: $c_{\max}(A) \le \|A\|_{2 \to 2}$. -/
theorem maxColEuclideanNorm_le_l2_opNorm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) : A.maxColEuclideanNorm ≤ ‖A‖ := by
  rw [maxColEuclideanNorm_le_iff _ (norm_nonneg A)]
  intro j
  let e : EuclideanSpace 𝕜 n := PiLp.single 2 j (1 : 𝕜)
  have hAe : ‖A.toEuclideanLin e‖ = Real.sqrt (∑ i : m, ‖A i j‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by
      simp [e, toLpLin_apply, mulVec_single])
  simpa only [hAe, PiLp.norm_single, norm_one, mul_one, e] using
    norm_toEuclideanLin_le_l2_opNorm A e

/-- The maximum Euclidean row norm of a rectangular matrix is bounded by its Euclidean
operator norm: $r_{\max}(A) \le \|A\|_{2 \to 2}$. -/
theorem maxRowEuclideanNorm_le_l2_opNorm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) : A.maxRowEuclideanNorm ≤ ‖A‖ := by
  classical
  rw [← maxColEuclideanNorm_conjTranspose, ← l2_opNorm_conjTranspose]
  exact maxColEuclideanNorm_le_l2_opNorm Aᴴ

/-- Squared Frobenius–spectral bound in `L2Operator` scope:
$\sum_{i, j} \|(A \odot B)_{ij}\|^2 \le \|A\|_{2 \to 2}^2 \sum_{i, j} \|B_{ij}\|^2$. -/
theorem sum_norm_sq_hadamard_le_l2_opNorm_sq_mul {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (A B : Matrix m n 𝕜) :
    (∑ i : m, ∑ j : n, ‖(A ⊙ B) i j‖ ^ 2) ≤ ‖A‖ ^ 2 * ∑ i : m, ∑ j : n, ‖B i j‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [hadamard_apply, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_l2_opNorm A i j) 2) (sq_nonneg _)

/-- Square-root Frobenius–spectral bound in `L2Operator` scope:
$(\sum_{i, j} \|(A \odot B)_{ij}\|^2)^{1/2} \le
\|A\|_{2 \to 2} (\sum_{i, j} \|B_{ij}\|^2)^{1/2}$. -/
theorem sqrt_sum_norm_sq_hadamard_le_l2_opNorm_mul {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (A B : Matrix m n 𝕜) :
    Real.sqrt (∑ i : m, ∑ j : n, ‖(A ⊙ B) i j‖ ^ 2) ≤
      ‖A‖ * Real.sqrt (∑ i : m, ∑ j : n, ‖B i j‖ ^ 2) := by
  calc
    Real.sqrt (∑ i : m, ∑ j : n, ‖(A ⊙ B) i j‖ ^ 2)
      ≤ Real.sqrt (‖A‖ ^ 2 * ∑ i : m, ∑ j : n, ‖B i j‖ ^ 2) :=
        Real.sqrt_le_sqrt (sum_norm_sq_hadamard_le_l2_opNorm_sq_mul A B)
    _ = ‖A‖ * Real.sqrt (∑ i : m, ∑ j : n, ‖B i j‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg A)]

/-- Row–column Euclidean envelope bound on the spectral norm of the Hadamard product:
$\|A \odot B\|_{2 \to 2} \le r_{\max}(A)\, c_{\max}(B)$ for rectangular $A, B$. -/
theorem l2_opNorm_hadamard_le_maxRowEuclideanNorm_mul_maxColEuclideanNorm {𝕜 m n : Type*}
    [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n] (A B : Matrix m n 𝕜) :
    ‖A ⊙ B‖ ≤ A.maxRowEuclideanNorm * B.maxColEuclideanNorm := by
  have hnnA : 0 ≤ A.maxRowEuclideanNorm := A.maxRowEuclideanNorm_nonneg
  have hnnB : 0 ≤ B.maxColEuclideanNorm := B.maxColEuclideanNorm_nonneg
  refine l2_opNorm_le_of_forall (mul_nonneg hnnA hnnB) fun y ↦
    norm_toEuclideanLin_le_of_norm_inner_le (A ⊙ B) y (mul_nonneg hnnA hnnB) fun x ↦ ?_
  have hsum_A : ∑ p : m × n, (‖x.ofLp p.1‖ * ‖A p.1 p.2‖) ^ 2 ≤
      A.maxRowEuclideanNorm ^ 2 * ‖x‖ ^ 2 := by
    rw [← Finset.univ_product_univ, Finset.sum_product, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp_rw [mul_pow, ← Finset.mul_sum]
    rw [mul_comm (A.maxRowEuclideanNorm ^ 2)]
    exact mul_le_mul_of_nonneg_left (A.sum_norm_sq_row_le_maxRowEuclideanNorm_sq i) (sq_nonneg _)
  have hsum_B : ∑ p : m × n, (‖B p.1 p.2‖ * ‖y.ofLp p.2‖) ^ 2 ≤
      B.maxColEuclideanNorm ^ 2 * ‖y‖ ^ 2 := by
    rw [← Finset.univ_product_univ, Finset.sum_product_right, EuclideanSpace.norm_sq_eq,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp_rw [mul_pow, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (B.sum_norm_sq_col_le_maxColEuclideanNorm_sq j) (sq_nonneg _)
  have hinner : ⟪x, (A ⊙ B).toEuclideanLin y⟫_𝕜 =
      ∑ p : m × n, star (x.ofLp p.1) * (A p.1 p.2 * B p.1 p.2 * y.ofLp p.2) := by
    simp only [PiLp.inner_apply, toLpLin_apply, mulVec, dotProduct, hadamard_apply,
      RCLike.inner_apply, ← RCLike.star_def, ← Finset.univ_product_univ, Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).trans
      (Finset.sum_congr rfl fun j _ ↦ by ring)
  calc
    ‖⟪x, (A ⊙ B).toEuclideanLin y⟫_𝕜‖
      ≤ ∑ p : m × n, ‖star (x.ofLp p.1) * (A p.1 p.2 * B p.1 p.2 * y.ofLp p.2)‖ :=
        hinner ▸ norm_sum_le _ _
    _ = ∑ p : m × n, (‖x.ofLp p.1‖ * ‖A p.1 p.2‖) * (‖B p.1 p.2‖ * ‖y.ofLp p.2‖) :=
        Finset.sum_congr rfl fun p _ ↦ by simp only [norm_mul, norm_star]; ring
    _ ≤ A.maxRowEuclideanNorm * B.maxColEuclideanNorm * ‖y‖ * ‖x‖ := by
        refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).mp ?_
        calc
          (∑ p : m × n, (‖x.ofLp p.1‖ * ‖A p.1 p.2‖) * (‖B p.1 p.2‖ * ‖y.ofLp p.2‖)) ^ 2
            ≤ (∑ p : m × n, (‖x.ofLp p.1‖ * ‖A p.1 p.2‖) ^ 2) *
                ∑ p : m × n, (‖B p.1 p.2‖ * ‖y.ofLp p.2‖) ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          _ ≤ (A.maxRowEuclideanNorm ^ 2 * ‖x‖ ^ 2) * (B.maxColEuclideanNorm ^ 2 * ‖y‖ ^ 2) :=
              mul_le_mul hsum_A hsum_B (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
          _ = (A.maxRowEuclideanNorm * B.maxColEuclideanNorm * ‖y‖ * ‖x‖) ^ 2 := by ring

/-- For any positive-semidefinite matrix $P$, $\sup_{i \in n} \mathrm{Re}(P_{ii}) \ge 0$
(including when $n$ is empty, where $\sup \emptyset = 0$). -/
theorem PosSemidef.sSup_re_diag_nonneg {𝕜 n : Type*} [RCLike 𝕜] [Finite n] {P : Matrix n n 𝕜}
    (hP : P.PosSemidef) : 0 ≤ sSup ((fun i : n ↦ RCLike.re (P i i)) '' Set.univ) := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
  · simp [Set.eq_empty_of_isEmpty]
  · exact ((RCLike.nonneg_iff.mp (by simpa using hP.diag_nonneg (i := i₀))).1).trans
      (le_csSup (Set.toFinite _).bddAbove ⟨i₀, Set.mem_univ i₀, rfl⟩)

/-- **Schur's positive-semidefinite multiplier bound** (explicit bound `c` form): if $P \ge 0$
satisfies $\mathrm{Re}(P_{ii}) \le c$ for all $i$ with $c \ge 0$, then
$\|P \odot B\|_{2 \to 2} \le c\,\|B\|_{2 \to 2}$. -/
theorem PosSemidef.l2_opNorm_hadamard_le_of_re_diag_le {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {P : Matrix n n 𝕜} (hP : P.PosSemidef) (B : Matrix n n 𝕜)
    {c : ℝ} (hc : 0 ≤ c) (hdiag : ∀ i : n, RCLike.re (P i i) ≤ c) :
    ‖P ⊙ B‖ ≤ c * ‖B‖ := by
  let R : Matrix n n 𝕜 := CFC.sqrt P
  have hR_herm : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hR_sq : Rᴴ * R = P := by rw [hR_herm.eq, CFC.sqrt_mul_sqrt_self P hP.nonneg]
  have hcol (i : n) : ∑ k : n, ‖R k i‖ ^ 2 = RCLike.re (P i i) := by
    have hii : P i i = ∑ k : n, star (R k i) * R k i := by rw [← hR_sq, Matrix.mul_apply]; rfl
    rw [hii, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  let D : n → Matrix n n 𝕜 := fun k ↦ diagonal fun i ↦ R k i
  have hdecomp : P ⊙ B = ∑ k : n, (D k)ᴴ * B * D k := by
    ext i j
    have hij : P i j = ∑ k : n, star (R k i) * R k j := by rw [← hR_sq, Matrix.mul_apply]; rfl
    rw [hadamard_apply, hij, Finset.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [D, diagonal_conjTranspose, Pi.star_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have hsum_norm_sq (z : EuclideanSpace 𝕜 n) :
      ∑ k : n, ‖(D k).toEuclideanLin z‖ ^ 2 ≤ c * ‖z‖ ^ 2 := by
    have hDk (k : n) : ‖(D k).toEuclideanLin z‖ ^ 2 = ∑ i : n, ‖R k i‖ ^ 2 * ‖z.ofLp i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [D, toLpLin_apply, mulVec_diagonal, mul_pow]
    simp_rw [hDk]
    rw [Finset.sum_comm]
    calc
      ∑ i : n, ∑ k : n, ‖R k i‖ ^ 2 * ‖z.ofLp i‖ ^ 2
        = ∑ i : n, (∑ k : n, ‖R k i‖ ^ 2) * ‖z.ofLp i‖ ^ 2 := by simp_rw [← Finset.sum_mul]
      _ ≤ ∑ i : n, c * ‖z.ofLp i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcol i ▸ mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg _)
      _ = c * ‖z‖ ^ 2 := by rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
  refine l2_opNorm_le_of_forall (by positivity) fun y ↦
    norm_toEuclideanLin_le_of_norm_inner_le (P ⊙ B) y (by positivity) fun x ↦ ?_
  have hinner_id (k : n) :
      ⟪x, ((D k)ᴴ * B * D k).toEuclideanLin y⟫_𝕜 =
        ⟪(D k).toEuclideanLin x, B.toEuclideanLin ((D k).toEuclideanLin y)⟫_𝕜 := by
    rw [Matrix.mul_assoc]
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    change ⟪x, (D k)ᴴ.toEuclideanLin (B.toEuclideanLin ((D k).toEuclideanLin y))⟫_𝕜 = _
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have hcs : ∑ k : n, ‖(D k).toEuclideanLin x‖ * ‖(D k).toEuclideanLin y‖ ≤ c * ‖x‖ * ‖y‖ := by
    refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).mp ?_
    calc
      (∑ k : n, ‖(D k).toEuclideanLin x‖ * ‖(D k).toEuclideanLin y‖) ^ 2
        ≤ (∑ k : n, ‖(D k).toEuclideanLin x‖ ^ 2) * ∑ k : n, ‖(D k).toEuclideanLin y‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (c * ‖x‖ ^ 2) * (c * ‖y‖ ^ 2) :=
          mul_le_mul (hsum_norm_sq x) (hsum_norm_sq y)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = (c * ‖x‖ * ‖y‖) ^ 2 := by ring
  calc
    ‖⟪x, (P ⊙ B).toEuclideanLin y⟫_𝕜‖
      = ‖∑ k : n, ⟪x, ((D k)ᴴ * B * D k).toEuclideanLin y⟫_𝕜‖ := by
        rw [hdecomp, map_sum, LinearMap.sum_apply, inner_sum]
    _ ≤ ∑ k : n, ‖⟪x, ((D k)ᴴ * B * D k).toEuclideanLin y⟫_𝕜‖ := norm_sum_le _ _
    _ ≤ ∑ k : n, ‖(D k).toEuclideanLin x‖ * (‖B‖ * ‖(D k).toEuclideanLin y‖) :=
        Finset.sum_le_sum fun k _ ↦ hinner_id k ▸ (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_l2_opNorm B _) (norm_nonneg _))
    _ = ‖B‖ * ∑ k : n, ‖(D k).toEuclideanLin x‖ * ‖(D k).toEuclideanLin y‖ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ‖B‖ * (c * ‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left hcs (norm_nonneg B)
    _ = c * ‖B‖ * ‖y‖ * ‖x‖ := by ring

/-- **Schur's positive-semidefinite multiplier theorem**: for $P \ge 0$ and any $B$,
$\|P \odot B\|_{2 \to 2} \le (\sup_{i \in n} \mathrm{Re}(P_{ii}))\,\|B\|_{2 \to 2}$. -/
theorem PosSemidef.l2_opNorm_hadamard_le_sSup_re_diag_mul {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {P : Matrix n n 𝕜} (hP : P.PosSemidef) (B : Matrix n n 𝕜) :
    ‖P ⊙ B‖ ≤ sSup ((fun i : n ↦ RCLike.re (P i i)) '' Set.univ) * ‖B‖ :=
  hP.l2_opNorm_hadamard_le_of_re_diag_le B hP.sSup_re_diag_nonneg fun i ↦
    le_csSup (Set.toFinite _).bddAbove ⟨i, Set.mem_univ i, rfl⟩

/-- **Correlation-matrix Schur contraction**: if $P \ge 0$ has unit diagonal ($P_{ii} = 1$ for all
$i$), then $\|P \odot B\|_{2 \to 2} \le \|B\|_{2 \to 2}$. -/
theorem PosSemidef.l2_opNorm_hadamard_le_of_diag_eq_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {P : Matrix n n 𝕜} (hP : P.PosSemidef) (hdiag : ∀ i : n, P i i = 1)
    (B : Matrix n n 𝕜) : ‖P ⊙ B‖ ≤ ‖B‖ := by
  simpa only [one_mul] using hP.l2_opNorm_hadamard_le_of_re_diag_le B zero_le_one fun i ↦ by
    rw [hdiag i, RCLike.one_re]

/-- The all-ones matrix `Matrix.of 1` is positive semidefinite over `RCLike 𝕜`. -/
theorem posSemidef_of_one {𝕜 n : Type*} [RCLike 𝕜] : (Matrix.of (1 : n → n → 𝕜)).PosSemidef := by
  rw [show Matrix.of (1 : n → n → 𝕜) =
      (1 : Matrix Unit Unit 𝕜).submatrix (fun _ : n ↦ ()) (fun _ : n ↦ ()) by ext; simp]
  exact PosSemidef.one.submatrix _

/-- Every diagonal entry of the all-ones matrix `Matrix.of (1 : n → n → R)` equals `1`. -/
theorem of_one_apply_diag {R n : Type*} [One R] (i : n) :
    (Matrix.of (1 : n → n → R)) i i = 1 := rfl

/-- The Euclidean operator norm of the all-ones matrix `Matrix.of 1` on a finite index set `n` is
`Fintype.card n`. -/
@[simp] theorem l2_opNorm_of_one (𝕜 n : Type*) [RCLike 𝕜] [Fintype n] [DecidableEq n] :
    ‖(Matrix.of (1 : n → n → 𝕜))‖ = Fintype.card n := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
  · simp [Subsingleton.elim (Matrix.of (1 : n → n → 𝕜)) 0]
  · refine le_antisymm (l2_opNorm_le_of_forall (Nat.cast_nonneg _) fun y ↦ ?_) ?_
    · have hcs_vec : ‖∑ j : n, y.ofLp j‖ ^ 2 ≤ (Fintype.card n : ℝ) * ‖y‖ ^ 2 := by
        calc
          ‖∑ j : n, y.ofLp j‖ ^ 2 ≤ (∑ j : n, (1 : ℝ) * ‖y.ofLp j‖) ^ 2 := by
            simpa only [one_mul] using pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ (∑ _j : n, (1 : ℝ) ^ 2) * ∑ j : n, ‖y.ofLp j‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          _ = (Fintype.card n : ℝ) * ‖y‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑ i : n, ‖((Matrix.of (1 : n → n → 𝕜)).toEuclideanLin y).ofLp i‖ ^ 2
          = (Fintype.card n : ℝ) * ‖∑ j : n, y.ofLp j‖ ^ 2 := by
            simp [toLpLin_apply, mulVec, dotProduct]
        _ ≤ (↑(Fintype.card n) * ‖y‖) ^ 2 := by
            nlinarith [mul_le_mul_of_nonneg_left hcs_vec (Nat.cast_nonneg (Fintype.card n))]
    · let u : EuclideanSpace 𝕜 n := WithLp.toLp 2 fun _ ↦ (1 : 𝕜)
      have hu_sq : ‖u‖ ^ 2 = Fintype.card n := by rw [EuclideanSpace.norm_sq_eq]; simp [u]
      have hcard_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr (@Fintype.card_pos n _ ⟨i₀⟩)
      have hu_pos : 0 < ‖u‖ := by
        by_contra! hle
        have h0 : ‖u‖ = 0 := le_antisymm hle (norm_nonneg u)
        linarith [show ‖u‖ ^ 2 = 0 by rw [h0]; ring]
      have hJu : ‖(Matrix.of (1 : n → n → 𝕜)).toEuclideanLin u‖ = (Fintype.card n : ℝ) * ‖u‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, mul_pow, hu_sq]
        simp only [u, toLpLin_apply, mulVec, dotProduct, of_apply, Pi.one_apply, WithLp.ofLp_toLp,
          mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, RCLike.norm_natCast]
        ring
      exact le_of_mul_le_mul_right (hJu ▸ norm_toEuclideanLin_le_l2_opNorm _ u) hu_pos

/-- On any nontrivial finite index set (`|n| ≥ 2`), the all-ones correlation matrix
`P = Matrix.of 1` strictly separates Schur's multiplier bound (`‖P ⊙ 1‖ = 1`) from the naive
submultiplicative bound (`‖P‖ * ‖1‖ = Fintype.card n > 1`). -/
theorem l2_opNorm_hadamard_of_one_one_lt_mul (𝕜 n : Type*) [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nontrivial n] :
    ‖(Matrix.of (1 : n → n → 𝕜)) ⊙ (1 : Matrix n n 𝕜)‖ = 1 ∧
      ‖(Matrix.of (1 : n → n → 𝕜)) ⊙ (1 : Matrix n n 𝕜)‖ <
        ‖(Matrix.of (1 : n → n → 𝕜))‖ * ‖(1 : Matrix n n 𝕜)‖ := by
  have h1 : ‖(1 : Matrix n n 𝕜)‖ = 1 := l2_opNorm_one_eq_one 𝕜 n
  have hhad : ‖(Matrix.of (1 : n → n → 𝕜)) ⊙ (1 : Matrix n n 𝕜)‖ = 1 := by
    rw [of_one_hadamard, h1]
  refine ⟨hhad, ?_⟩
  rw [hhad, l2_opNorm_of_one, h1, mul_one]
  exact_mod_cast Fintype.one_lt_card

end L2OperatorBounds

/-! ### Mixed Frobenius–Spectral Bound in `Matrix.Norms.Frobenius` Scope -/

section FrobeniusBounds

open scoped Matrix.Norms.Frobenius

/-- Rectangular mixed Frobenius–spectral norm bound in `Matrix.Norms.Frobenius` scope for
$A, B \in M_{m \times n}(\mathbb{K})$. -/
theorem frobenius_norm_hadamard_le_opNorm_toEuclideanLin_mul {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (A B : Matrix m n 𝕜) :
    ‖A ⊙ B‖ ≤ ‖(toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap A‖ * ‖B‖ := by
  have hfrob (M : Matrix m n 𝕜) : ‖M‖ = Real.sqrt (∑ i : m, ∑ j : n, ‖M i j‖ ^ 2) := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp_rw [Real.rpow_two]
  rw [hfrob (A ⊙ B), hfrob B]
  exact sqrt_sum_norm_sq_hadamard_le_l2_opNorm_mul A B

/-- Square mixed Frobenius–spectral norm bound: in `Matrix.Norms.Frobenius` scope,
`‖A ⊙ B‖ ≤ ‖toEuclideanCLM (𝕜 := 𝕜) A‖ * ‖B‖` for $A, B \in M_{n \times n}(\mathbb{K})$. -/
theorem frobenius_norm_hadamard_le_opNorm_toEuclideanCLM_mul {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (A B : Matrix n n 𝕜) : ‖A ⊙ B‖ ≤ ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) A‖ * ‖B‖ :=
  frobenius_norm_hadamard_le_opNorm_toEuclideanLin_mul A B

end FrobeniusBounds

/-! ### Oppenheim's, Hadamard's, and Schur's Determinant Inequalities -/

section Oppenheim

open scoped ComplexOrder

private theorem oppenheim_fin {𝕜 : Type*} [RCLike 𝕜] :
    ∀ d : ℕ, ∀ {A B : Matrix (Fin d) (Fin d) 𝕜},
      A.PosSemidef → B.PosSemidef → A.det * ∏ i : Fin d, B i i ≤ (A ⊙ B).det
  | 0, _, _, _, _ => by simp
  | d + 1, A, B, hA, hB => by
    by_cases hdet : A.det = 0
    · rw [hdet, zero_mul]; exact (hA.hadamard hB).det_nonneg
    · let e : Fin 1 ⊕ Fin d ≃ Fin (d + 1) := finSumFinEquiv.trans (finCongr (Nat.one_add d))
      let A' := A.submatrix e e
      let B' := B.submatrix e e
      have hA' : A'.PosSemidef := hA.submatrix e
      have hB' : B'.PosSemidef := hB.submatrix e
      have hdetA' : A'.det = A.det := det_submatrix_equiv_self e A
      have hA'_pd : A'.PosDef := hA'.posDef_iff_det_ne_zero.mpr (hdetA'.symm ▸ hdet)
      let A₁₁ := A'.toBlocks₁₁; let A₁₂ := A'.toBlocks₁₂; let A₂₂ := A'.toBlocks₂₂
      have hA'_blk : A' = fromBlocks A₁₁ A₁₂ A₁₂ᴴ A₂₂ := by
        have hfb : (fromBlocks A₁₁ A₁₂ A'.toBlocks₂₁ A₂₂).IsHermitian := by
          rw [fromBlocks_toBlocks]; exact hA'.1
        conv_lhs => rw [← fromBlocks_toBlocks A']
        rw [(isHermitian_fromBlocks_iff.mp hfb).2.1.symm]
      have hA₂₂_pd : A₂₂.PosDef := hA'_pd.submatrix Sum.inr_injective
      have hA₂₂ : A₂₂.PosSemidef := hA₂₂_pd.posSemidef
      cases hA₂₂_pd.isUnit.nonempty_invertible
      let S : Matrix (Fin 1) (Fin 1) 𝕜 := A₁₁ - A₁₂ * A₂₂⁻¹ * A₁₂ᴴ
      have hS_psd : S.PosSemidef := by
        rw [hA'_blk] at hA'; exact hA'.schur_complement₂₂ hA₂₂.inv.isHermitian (by simp)
      let L : Matrix (Fin 1 ⊕ Fin d) (Fin d) 𝕜 := fromRows (A₁₂ * A₂₂⁻¹) 1
      let A₀ : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) 𝕜 :=
        fromBlocks (A₁₂ * A₂₂⁻¹ * A₁₂ᴴ) A₁₂ A₁₂ᴴ A₂₂
      have hA₀_psd : A₀.PosSemidef := by
        have hA₀_eq : A₀ = L * A₂₂ * Lᴴ := by
          ext (i | i) (j | j) <;>
            simp [A₀, L, conjTranspose_fromRows_eq_fromCols_conjTranspose,
              Matrix.mul_assoc, hA₂₂.inv.isHermitian.eq]
        exact hA₀_eq ▸ hA₂₂.mul_mul_conjTranspose_same L
      let i₀ : Fin 1 ⊕ Fin d := Sum.inl 0
      let M : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) 𝕜 := A₀ ⊙ B'
      have hAB'_upd : A' ⊙ B' = M.updateRow i₀ (M i₀ + Pi.single i₀ (S 0 0 * B' i₀ i₀)) := by
        ext (r | r) (c | c) <;> [fin_cases r; fin_cases r; skip; skip]
        all_goals try fin_cases c
        all_goals simp [M, A₀, S, i₀, hA'_blk, sub_mul]
      have hupd_blk : M.updateRow i₀ (Pi.single i₀ (S 0 0 * B' i₀ i₀)) =
          fromBlocks (diagonal fun _ : Fin 1 ↦ S 0 0 * B' i₀ i₀) 0
            (A₁₂ᴴ ⊙ B'.toBlocks₂₁) (A₂₂ ⊙ B'.toBlocks₂₂) := by
        ext (r | r) (c | c) <;> [fin_cases r; fin_cases r; skip; skip]
        all_goals try fin_cases c
        all_goals simp [M, A₀, i₀, toBlocks₂₁, toBlocks₂₂]
      have hdet_split : (A' ⊙ B').det =
          (S 0 0 * B' i₀ i₀) * (A₂₂ ⊙ B'.toBlocks₂₂).det + M.det := by
        rw [hAB'_upd, det_updateRow_add, updateRow_eq_self, hupd_blk,
          det_fromBlocks_zero₁₂, det_diagonal, Fin.prod_univ_one, add_comm]
      have hih : A₂₂.det * (∏ j : Fin d, B'.toBlocks₂₂ j j) ≤ (A₂₂ ⊙ B'.toBlocks₂₂).det :=
        oppenheim_fin d hA₂₂ (hB'.submatrix Sum.inr)
      have hmain : A'.det * (∏ k : Fin 1 ⊕ Fin d, B' k k) ≤ (A' ⊙ B').det := by
        rw [show A'.det = A₂₂.det * S 0 0 by
            rw [hA'_blk, det_fromBlocks₂₂, invOf_eq_nonsing_inv, det_fin_one],
          show (∏ k : Fin 1 ⊕ Fin d, B' k k) = B' i₀ i₀ * ∏ j : Fin d, B'.toBlocks₂₂ j j by
            rw [Fintype.prod_sum_type, Fin.prod_univ_one]; rfl,
          hdet_split]
        calc
          A₂₂.det * S 0 0 * (B' i₀ i₀ * ∏ j : Fin d, B'.toBlocks₂₂ j j)
            = (S 0 0 * B' i₀ i₀) * (A₂₂.det * ∏ j : Fin d, B'.toBlocks₂₂ j j) := by ring
          _ ≤ (S 0 0 * B' i₀ i₀) * (A₂₂ ⊙ B'.toBlocks₂₂).det :=
              mul_le_mul_of_nonneg_left hih (mul_nonneg hS_psd.diag_nonneg hB'.diag_nonneg)
          _ ≤ (S 0 0 * B' i₀ i₀) * (A₂₂ ⊙ B'.toBlocks₂₂).det + M.det :=
              le_add_of_nonneg_right (hA₀_psd.hadamard hB').det_nonneg
      have hprod_eq : (∏ k : Fin 1 ⊕ Fin d, B' k k) = ∏ i : Fin (d + 1), B i i :=
        e.prod_comp (fun i ↦ B i i)
      rwa [hdetA', hprod_eq, ← submatrix_hadamard, det_submatrix_equiv_self] at hmain

private lemma prod_diag_eq_ofReal_prod_re {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {M : Matrix n n 𝕜} (hM : M.PosSemidef) :
    (∏ i : n, M i i) = ((∏ i : n, RCLike.re (M i i) : ℝ) : 𝕜) := by
  rw [RCLike.ofReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ (RCLike.conj_eq_iff_re.mp
    (by simpa only [starRingEnd_apply] using hM.isHermitian.apply i i)).symm

section FiniteIndex

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Oppenheim's determinant inequality**: for positive-semidefinite matrices
$A, B \in M_{n \times n}(\mathbb{K})$, $\det(A) \prod_{i \in n} B_{ii} \le \det(A \odot B)$. -/
theorem PosSemidef.det_mul_prod_diag_le_det_hadamard {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : A.det * ∏ i : n, B i i ≤ (A ⊙ B).det := by
  let σ : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  have h := oppenheim_fin (Fintype.card n) (hA.submatrix σ) (hB.submatrix σ)
  have hprod : (∏ i : Fin (Fintype.card n), (B.submatrix σ σ) i i) = ∏ i : n, B i i :=
    σ.prod_comp (fun i ↦ B i i)
  rwa [det_submatrix_equiv_self σ A, ← submatrix_hadamard, det_submatrix_equiv_self σ (A ⊙ B),
    hprod] at h

/-- Real-part **Oppenheim determinant inequality**: for $A, B \ge 0$,
$\mathrm{Re}(\det A) \prod_{i \in n} \mathrm{Re}(B_{ii}) \le \mathrm{Re}(\det(A \odot B))$. -/
theorem PosSemidef.re_det_mul_prod_re_diag_le_re_det_hadamard {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    RCLike.re A.det * (∏ i : n, RCLike.re (B i i)) ≤ RCLike.re (A ⊙ B).det := by
  have h := RCLike.re_le_re (hA.det_mul_prod_diag_le_det_hadamard hB)
  rwa [← hA.isHermitian.ofReal_re_det, prod_diag_eq_ofReal_prod_re hB, ← RCLike.ofReal_mul,
    RCLike.ofReal_re] at h

/-- Intermediate bound $\det(A)\det(B) \le \det(A) \prod_{i \in n} B_{ii}$ for $A, B \ge 0$. -/
theorem PosSemidef.det_mul_det_le_det_mul_prod_diag {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : A.det * B.det ≤ A.det * ∏ i : n, B i i :=
  mul_le_mul_of_nonneg_left hB.det_le_prod_diag hA.det_nonneg

/-- **Schur's supermultiplicative determinant inequality**: for positive-semidefinite matrices
$A, B \in M_{n \times n}(\mathbb{K})$, $\det(A)\det(B) \le \det(A \odot B)$. -/
theorem PosSemidef.det_mul_det_le_det_hadamard {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : A.det * B.det ≤ (A ⊙ B).det :=
  (hA.det_mul_det_le_det_mul_prod_diag hB).trans (hA.det_mul_prod_diag_le_det_hadamard hB)

/-- Real-part formulation of **Schur's supermultiplicative determinant inequality**: for
$A, B \ge 0$, $\mathrm{Re}(\det A)\,\mathrm{Re}(\det B) \le \mathrm{Re}(\det(A \odot B))$. -/
theorem PosSemidef.re_det_mul_re_det_le_re_det_hadamard {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    RCLike.re A.det * RCLike.re B.det ≤ RCLike.re (A ⊙ B).det :=
  (mul_le_mul_of_nonneg_left hB.re_det_le_prod_re_diag hA.re_det_nonneg).trans
    (hA.re_det_mul_prod_re_diag_le_re_det_hadamard hB)

end FiniteIndex

/-! ### Strict $2 \times 2$ Separation Witness -/

/-- The positive-definite $2 \times 2$ matrix $\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ over
`𝕜`, strictly separating Schur's and Oppenheim's determinant bounds ($9 < 12 < 15$). -/
def oppenheimSeparationMatrix (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of ![![(2 : 𝕜), 1], ![1, 2]]

/-- Definitional expansion of `Matrix.oppenheimSeparationMatrix`. -/
theorem oppenheimSeparationMatrix_def (𝕜 : Type*) [RCLike 𝕜] :
    oppenheimSeparationMatrix 𝕜 = Matrix.of ![![(2 : 𝕜), 1], ![1, 2]] := by rfl

/-- Entrywise evaluation of `Matrix.oppenheimSeparationMatrix`. -/
@[simp, grind =] theorem oppenheimSeparationMatrix_apply {𝕜 : Type*} [RCLike 𝕜] (i j : Fin 2) :
    oppenheimSeparationMatrix 𝕜 i j = ![![(2 : 𝕜), 1], ![1, 2]] i j := by rfl

/-- `oppenheimSeparationMatrix 𝕜` is strictly positive definite (`A > 0`). -/
theorem posDef_oppenheimSeparationMatrix (𝕜 : Type*) [RCLike 𝕜] :
    (oppenheimSeparationMatrix 𝕜).PosDef := by
  rw [show oppenheimSeparationMatrix 𝕜 = (Matrix.of (1 : Fin 2 → Fin 2 → 𝕜)) + 1 by
    ext i j; fin_cases i <;> fin_cases j <;> simp [oppenheimSeparationMatrix_apply] <;> norm_num]
  exact PosDef.posSemidef_add posSemidef_of_one PosDef.one

/-- The determinant of `Matrix.oppenheimSeparationMatrix 𝕜` equals `3`. -/
@[simp] theorem det_oppenheimSeparationMatrix (𝕜 : Type*) [RCLike 𝕜] :
    (oppenheimSeparationMatrix 𝕜).det = 3 := by
  rw [oppenheimSeparationMatrix_def, det_fin_two_of]; norm_num

/-- The diagonal product $\prod_{i \in \mathrm{Fin}\,2} A_{ii}$ of `oppenheimSeparationMatrix 𝕜`
equals $4$. -/
theorem prod_diag_oppenheimSeparationMatrix (𝕜 : Type*) [RCLike 𝕜] :
    (∏ i : Fin 2, oppenheimSeparationMatrix 𝕜 i i) = 4 := by
  rw [Fin.prod_univ_two]; simp [oppenheimSeparationMatrix_apply]; norm_num

/-- The determinant of the Hadamard square of `Matrix.oppenheimSeparationMatrix 𝕜` equals `15`. -/
@[simp] theorem det_hadamard_self_oppenheimSeparationMatrix (𝕜 : Type*) [RCLike 𝕜] :
    (oppenheimSeparationMatrix 𝕜 ⊙ oppenheimSeparationMatrix 𝕜).det = 15 := by
  rw [det_fin_two]; simp [oppenheimSeparationMatrix_apply]; norm_num

/-- Strict $2 \times 2$ separation of Schur's and Oppenheim's determinant inequalities on `Fin 2`:
for $A = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix} > 0$, $\det(A)^2 = 9 < 12 =
\det(A)\prod_i A_{ii} < 15 = \det(A \odot A)$. -/
theorem oppenheimSeparationMatrix_strict_bounds (𝕜 : Type*) [RCLike 𝕜] :
    (oppenheimSeparationMatrix 𝕜).PosDef ∧
      (oppenheimSeparationMatrix 𝕜).det * (oppenheimSeparationMatrix 𝕜).det = 9 ∧
      (oppenheimSeparationMatrix 𝕜).det * (∏ i : Fin 2, oppenheimSeparationMatrix 𝕜 i i) = 12 ∧
      (oppenheimSeparationMatrix 𝕜 ⊙ oppenheimSeparationMatrix 𝕜).det = 15 ∧
      (oppenheimSeparationMatrix 𝕜).det * (oppenheimSeparationMatrix 𝕜).det <
        (oppenheimSeparationMatrix 𝕜).det * (∏ i : Fin 2, oppenheimSeparationMatrix 𝕜 i i) ∧
      (oppenheimSeparationMatrix 𝕜).det * (∏ i : Fin 2, oppenheimSeparationMatrix 𝕜 i i) <
        (oppenheimSeparationMatrix 𝕜 ⊙ oppenheimSeparationMatrix 𝕜).det := by
  rw [det_oppenheimSeparationMatrix, prod_diag_oppenheimSeparationMatrix,
    det_hadamard_self_oppenheimSeparationMatrix]
  exact ⟨posDef_oppenheimSeparationMatrix 𝕜, by norm_num, by norm_num, rfl,
    by exact_mod_cast (by norm_num : (3 * 3 : ℝ) < 3 * 4),
    by exact_mod_cast (by norm_num : (3 * 4 : ℝ) < 15)⟩

end Oppenheim

end

end Matrix
