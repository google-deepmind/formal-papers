module

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning

import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Three-Dimensional Fast Diagonalization, Lexicographical Tensor Indexing, and Conditioning

This module develops the algebraic, indexing, positivity, and conditioning foundations for
three-dimensional fast diagonalization of Kronecker sums on product index spaces
`(m₁ × m₂) × m₃`:

1. **Directional 3-factor Kronecker operators**: `Matrix.kronLeft`, `Matrix.kronMiddle`, and
   `Matrix.kronRight`, together with entrywise evaluation, identity/zero/addition/scalar/product
   laws, transposition and conjugate transposition, pairwise commutation over commutative semirings,
   and coordinatewise `mulVec` action on `((m₁ × m₂) × m₃) → R`.
2. **Kronecker-sum and tensor-product factorizations**: decomposition of `Matrix.kroneckerSum3`
   into directional operators, factorization of `(C ⊗ₖ B) ⊗ₖ A`, invertibility and inversion of
   triple Kronecker products, spectral diagonalization of `Matrix.kroneckerSum3`, exact unit
   criteria, and the fast-diagonalization inverse formula over commutative rings and fields.
3. **3D lexicographical indexing equivalence**: `Matrix.lexIndex3Equiv` identifying
   `((Fin n₃ × Fin n₂) × Fin n₁)` with `Fin (n₃ * n₂ * n₁)` via an explicit `Nat.div`/`Nat.mod`
   inverse, the cubic stride identity `i + j * n + k * n ^ 2`, and exact flat-array `mulVec`
   coordinate formulas for `kronRight`, `kronMiddle`, and `kronLeft`.
4. **SPD, accretive invertibility, and small-`τ` conditioning limit**: positive definiteness of
   `kroneckerSum3 C B A` for positive semidefinite `C, B` and positive definite `A`, nonsingularity
   of strictly accretive matrices (`(M + Mᴴ).PosDef → IsUnit M`) and shifted skew-Hermitian
   Kronecker sums, and `lim_{τ → 0} κ₂((I + τ P_K)⁻¹ (a I + τ M_K)) = 1` for `a ≠ 0`.
5. **Concrete `Fin 2` witnesses**: an active 3D fast-diagonalization inverse witness with
   nontrivial similarity transforms and a resonance singularity witness where `A, B, C` are each
   invertible yet `λ_C 0 + λ_B 0 + λ_A 0 = 0` causes `¬ IsUnit (kroneckerSum3 C B A)`.

## Main declarations

* `Matrix.kronLeft`, `Matrix.kronMiddle`, `Matrix.kronRight`, `Matrix.commute_kronLeft_kronMiddle`,
  `Matrix.commute_kronLeft_kronRight`, `Matrix.commute_kronMiddle_kronRight`,
  `Matrix.kronLeft_mulVec_apply`, `Matrix.kronMiddle_mulVec_apply`,
  `Matrix.kronRight_mulVec_apply`.
* `Matrix.kroneckerSum3_eq_add_kron`, `Matrix.kronecker_three_eq_mul`,
  `Matrix.isUnit_kronecker_three`, `Matrix.kronecker_three_inv`, `Matrix.kroneckerSum3_diagonal`,
  `Matrix.kroneckerSum3_eq_conj_diagonal`, `Matrix.isUnit_kroneckerSum3_of_eig_isUnit`,
  `Matrix.isUnit_kroneckerSum3_iff_eig_isUnit`, `Matrix.isUnit_kroneckerSum3_of_eig_ne_zero`,
  `Matrix.isUnit_kroneckerSum3_iff_eig_ne_zero`, `Matrix.kroneckerSum3_inv_eq_conj_diagonal`.
* `Matrix.lexIndex3Equiv`, `Matrix.val_lexIndex3Equiv`, `Matrix.lexIndex3Equiv_symm_apply`,
  `Matrix.val_lexIndex3Equiv_cube`, `Matrix.kronRight_mulVec_comp_lexIndex3Equiv`,
  `Matrix.kronMiddle_mulVec_comp_lexIndex3Equiv`, `Matrix.kronLeft_mulVec_comp_lexIndex3Equiv`,
  `Matrix.kronRight_mulVec_comp_lexIndex3Equiv_cube`,
  `Matrix.kronMiddle_mulVec_comp_lexIndex3Equiv_cube`,
  `Matrix.kronLeft_mulVec_comp_lexIndex3Equiv_cube`.
* `Matrix.PosDef.kroneckerSum3_of_posSemidef_left_posDef`,
  `Matrix.isUnit_of_posDef_add_conjTranspose`,
  `Matrix.isUnit_kroneckerSum3_one_add_skewHermitian`,
  `Matrix.tendsto_l2CondNumber_leftPrecond_zero`.
* `Matrix.fastDiag_fin_two_witness`, `Matrix.not_isUnit_kroneckerSum3_fin_two_witness`,
  `Matrix.exists_fastDiag_fin_two_witnesses`.

## References

* Ivo Dravins, Marcel Koch, Victoria Griehl, Katharina Kormann, *Performance evaluation of
  mixed-precision Runge-Kutta methods for the solution of partial differential equations*,
  arXiv:2412.16638 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open scoped Kronecker

/-! ### 1. Directional 3-Factor Kronecker Operators on `(m₁ × m₂) × m₃` -/

section DirectionalKron3

variable {m₁ m₂ m₃ R : Type*}

section SemiringDef
variable [Semiring R]

/-- Left-factor 3D Kronecker lift `(C ⊗ₖ 1) ⊗ₖ 1` acting on the first tensor mode `m₁` of
`(m₁ × m₂) × m₃`. -/
def kronLeft (m₂ m₃ : Type*) [DecidableEq m₂] [DecidableEq m₃] (C : Matrix m₁ m₁ R) :
    Matrix ((m₁ × m₂) × m₃) ((m₁ × m₂) × m₃) R :=
  (C ⊗ₖ (1 : Matrix m₂ m₂ R)) ⊗ₖ (1 : Matrix m₃ m₃ R)

/-- Middle-factor 3D Kronecker lift `(1 ⊗ₖ B) ⊗ₖ 1` acting on the second tensor mode `m₂` of
`(m₁ × m₂) × m₃`. -/
def kronMiddle (m₁ m₃ : Type*) [DecidableEq m₁] [DecidableEq m₃] (B : Matrix m₂ m₂ R) :
    Matrix ((m₁ × m₂) × m₃) ((m₁ × m₂) × m₃) R :=
  ((1 : Matrix m₁ m₁ R) ⊗ₖ B) ⊗ₖ (1 : Matrix m₃ m₃ R)

/-- Right-factor 3D Kronecker lift `(1 ⊗ₖ 1) ⊗ₖ A` acting on the third tensor mode `m₃` of
`(m₁ × m₂) × m₃`. -/
def kronRight (m₁ m₂ : Type*) [DecidableEq m₁] [DecidableEq m₂] (A : Matrix m₃ m₃ R) :
    Matrix ((m₁ × m₂) × m₃) ((m₁ × m₂) × m₃) R :=
  ((1 : Matrix m₁ m₁ R) ⊗ₖ (1 : Matrix m₂ m₂ R)) ⊗ₖ A

/-- Definitional unfolding of `Matrix.kronLeft`. -/
theorem kronLeft_def (m₂ m₃ : Type*) [DecidableEq m₂] [DecidableEq m₃] (C : Matrix m₁ m₁ R) :
    kronLeft m₂ m₃ C = (C ⊗ₖ (1 : Matrix m₂ m₂ R)) ⊗ₖ (1 : Matrix m₃ m₃ R) :=
  rfl

/-- Definitional unfolding of `Matrix.kronMiddle`. -/
theorem kronMiddle_def (m₁ m₃ : Type*) [DecidableEq m₁] [DecidableEq m₃] (B : Matrix m₂ m₂ R) :
    kronMiddle m₁ m₃ B = ((1 : Matrix m₁ m₁ R) ⊗ₖ B) ⊗ₖ (1 : Matrix m₃ m₃ R) :=
  rfl

/-- Definitional unfolding of `Matrix.kronRight`. -/
theorem kronRight_def (m₁ m₂ : Type*) [DecidableEq m₁] [DecidableEq m₂] (A : Matrix m₃ m₃ R) :
    kronRight m₁ m₂ A = ((1 : Matrix m₁ m₁ R) ⊗ₖ (1 : Matrix m₂ m₂ R)) ⊗ₖ A :=
  rfl

/-- Entry formula for `Matrix.kronLeft`. -/
@[simp, grind =]
theorem kronLeft_apply (m₂ m₃ : Type*) [DecidableEq m₂] [DecidableEq m₃] (C : Matrix m₁ m₁ R)
    (i j : (m₁ × m₂) × m₃) :
    kronLeft m₂ m₃ C i j =
      if i.1.2 = j.1.2 ∧ i.2 = j.2 then C i.1.1 j.1.1 else 0 := by
  by_cases h1 : i.1.2 = j.1.2 <;> by_cases h2 : i.2 = j.2 <;>
    simp [kronLeft_def, Matrix.one_apply, h1, h2]

/-- Entry formula for `Matrix.kronMiddle`. -/
@[simp, grind =]
theorem kronMiddle_apply (m₁ m₃ : Type*) [DecidableEq m₁] [DecidableEq m₃] (B : Matrix m₂ m₂ R)
    (i j : (m₁ × m₂) × m₃) :
    kronMiddle m₁ m₃ B i j =
      if i.1.1 = j.1.1 ∧ i.2 = j.2 then B i.1.2 j.1.2 else 0 := by
  by_cases h1 : i.1.1 = j.1.1 <;> by_cases h2 : i.2 = j.2 <;>
    simp [kronMiddle_def, Matrix.one_apply, h1, h2]

/-- Entry formula for `Matrix.kronRight`. -/
@[simp, grind =]
theorem kronRight_apply (m₁ m₂ : Type*) [DecidableEq m₁] [DecidableEq m₂] (A : Matrix m₃ m₃ R)
    (i j : (m₁ × m₂) × m₃) :
    kronRight m₁ m₂ A i j = if i.1 = j.1 then A i.2 j.2 else 0 := by
  by_cases h1 : i.1 = j.1 <;> simp [kronRight_def, Matrix.one_apply, h1]

/-- Rewriting `Matrix.kronRight` as `(1 : Matrix (m₁ × m₂) (m₁ × m₂) R) ⊗ₖ A`. -/
theorem kronRight_eq_one_kronecker (m₁ m₂ : Type*) [DecidableEq m₁] [DecidableEq m₂]
    (A : Matrix m₃ m₃ R) :
    kronRight m₁ m₂ A = (1 : Matrix (m₁ × m₂) (m₁ × m₂) R) ⊗ₖ A := by
  rw [kronRight_def, one_kronecker_one]

/-- `Matrix.kronLeft` maps the identity matrix to the identity matrix. -/
@[simp, grind =]
theorem kronLeft_one (m₂ m₃ : Type*) [DecidableEq m₁] [DecidableEq m₂] [DecidableEq m₃] :
    kronLeft m₂ m₃ (1 : Matrix m₁ m₁ R) = 1 := by
  rw [kronLeft_def, one_kronecker_one, one_kronecker_one]

/-- `Matrix.kronMiddle` maps the identity matrix to the identity matrix. -/
@[simp, grind =]
theorem kronMiddle_one (m₁ m₃ : Type*) [DecidableEq m₁] [DecidableEq m₂] [DecidableEq m₃] :
    kronMiddle m₁ m₃ (1 : Matrix m₂ m₂ R) = 1 := by
  rw [kronMiddle_def, one_kronecker_one, one_kronecker_one]

/-- `Matrix.kronRight` maps the identity matrix to the identity matrix. -/
@[simp, grind =]
theorem kronRight_one (m₁ m₂ : Type*) [DecidableEq m₁] [DecidableEq m₂] [DecidableEq m₃] :
    kronRight m₁ m₂ (1 : Matrix m₃ m₃ R) = 1 := by
  rw [kronRight_eq_one_kronecker, one_kronecker_one]

/-- `Matrix.kronLeft` maps zero to zero. -/
@[simp, grind =]
theorem kronLeft_zero (m₂ m₃ : Type*) [DecidableEq m₂] [DecidableEq m₃] :
    kronLeft m₂ m₃ (0 : Matrix m₁ m₁ R) = 0 := by
  rw [kronLeft_def, zero_kronecker, zero_kronecker]

/-- `Matrix.kronMiddle` maps zero to zero. -/
@[simp, grind =]
theorem kronMiddle_zero (m₁ m₃ : Type*) [DecidableEq m₁] [DecidableEq m₃] :
    kronMiddle m₁ m₃ (0 : Matrix m₂ m₂ R) = 0 := by
  rw [kronMiddle_def, kronecker_zero, zero_kronecker]

/-- `Matrix.kronRight` maps zero to zero. -/
@[simp, grind =]
theorem kronRight_zero (m₁ m₂ : Type*) [DecidableEq m₁] [DecidableEq m₂] :
    kronRight m₁ m₂ (0 : Matrix m₃ m₃ R) = 0 := by
  rw [kronRight_def, kronecker_zero]

/-- `Matrix.kronLeft` distributes over matrix addition. -/
theorem kronLeft_add (m₂ m₃ : Type*) [DecidableEq m₂] [DecidableEq m₃]
    (C₁ C₂ : Matrix m₁ m₁ R) :
    kronLeft m₂ m₃ (C₁ + C₂) = kronLeft m₂ m₃ C₁ + kronLeft m₂ m₃ C₂ := by
  rw [kronLeft_def, kronLeft_def, kronLeft_def, add_kronecker, add_kronecker]

/-- `Matrix.kronMiddle` distributes over matrix addition. -/
theorem kronMiddle_add (m₁ m₃ : Type*) [DecidableEq m₁] [DecidableEq m₃]
    (B₁ B₂ : Matrix m₂ m₂ R) :
    kronMiddle m₁ m₃ (B₁ + B₂) = kronMiddle m₁ m₃ B₁ + kronMiddle m₁ m₃ B₂ := by
  rw [kronMiddle_def, kronMiddle_def, kronMiddle_def, kronecker_add, add_kronecker]

/-- `Matrix.kronRight` distributes over matrix addition. -/
theorem kronRight_add (m₁ m₂ : Type*) [DecidableEq m₁] [DecidableEq m₂]
    (A₁ A₂ : Matrix m₃ m₃ R) :
    kronRight m₁ m₂ (A₁ + A₂) = kronRight m₁ m₂ A₁ + kronRight m₁ m₂ A₂ := by
  rw [kronRight_def, kronRight_def, kronRight_def, kronecker_add]

/-- `Matrix.kronLeft` commutes with scalar multiplication. -/
theorem kronLeft_smul {S : Type*} [Monoid S] [DistribMulAction S R] [IsScalarTower S R R]
    (m₂ m₃ : Type*) [DecidableEq m₂] [DecidableEq m₃] (c : S) (C : Matrix m₁ m₁ R) :
    kronLeft m₂ m₃ (c • C) = c • kronLeft m₂ m₃ C := by
  rw [kronLeft_def, kronLeft_def, smul_kronecker, smul_kronecker]

/-- `Matrix.kronMiddle` commutes with scalar multiplication. -/
theorem kronMiddle_smul {S : Type*} [Monoid S] [DistribMulAction S R] [IsScalarTower S R R]
    [SMulCommClass S R R] (m₁ m₃ : Type*) [DecidableEq m₁] [DecidableEq m₃]
    (c : S) (B : Matrix m₂ m₂ R) :
    kronMiddle m₁ m₃ (c • B) = c • kronMiddle m₁ m₃ B := by
  rw [kronMiddle_def, kronMiddle_def, kronecker_smul, smul_kronecker]

/-- `Matrix.kronRight` commutes with scalar multiplication. -/
theorem kronRight_smul {S : Type*} [Monoid S] [DistribMulAction S R] [SMulCommClass S R R]
    (m₁ m₂ : Type*) [DecidableEq m₁] [DecidableEq m₂] (c : S) (A : Matrix m₃ m₃ R) :
    kronRight m₁ m₂ (c • A) = c • kronRight m₁ m₂ A := by
  rw [kronRight_def, kronRight_def, kronecker_smul]

/-- Transposing `Matrix.kronLeft` transposes its factor. -/
@[simp, grind =]
theorem kronLeft_transpose (m₂ m₃ : Type*) [DecidableEq m₂] [DecidableEq m₃]
    (C : Matrix m₁ m₁ R) :
    (kronLeft m₂ m₃ C)ᵀ = kronLeft m₂ m₃ Cᵀ := by
  rw [kronLeft_def, kronLeft_def, transpose_kronecker, transpose_kronecker, transpose_one,
    transpose_one]

/-- Transposing `Matrix.kronMiddle` transposes its factor. -/
@[simp, grind =]
theorem kronMiddle_transpose (m₁ m₃ : Type*) [DecidableEq m₁] [DecidableEq m₃]
    (B : Matrix m₂ m₂ R) :
    (kronMiddle m₁ m₃ B)ᵀ = kronMiddle m₁ m₃ Bᵀ := by
  rw [kronMiddle_def, kronMiddle_def, transpose_kronecker, transpose_kronecker, transpose_one,
    transpose_one]

/-- Transposing `Matrix.kronRight` transposes its factor. -/
@[simp, grind =]
theorem kronRight_transpose (m₁ m₂ : Type*) [DecidableEq m₁] [DecidableEq m₂]
    (A : Matrix m₃ m₃ R) :
    (kronRight m₁ m₂ A)ᵀ = kronRight m₁ m₂ Aᵀ := by
  rw [kronRight_def, kronRight_def, transpose_kronecker, transpose_kronecker, transpose_one,
    transpose_one]

/-- Conjugate-transposing `Matrix.kronLeft` over any star semiring conjugate-transposes its factor.
-/
@[simp, grind =]
theorem kronLeft_conjTranspose [StarRing R] (m₂ m₃ : Type*) [DecidableEq m₂] [DecidableEq m₃]
    (C : Matrix m₁ m₁ R) :
    (kronLeft m₂ m₃ C)ᴴ = kronLeft m₂ m₃ Cᴴ := by
  ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
  simp only [conjTranspose_apply, kronLeft_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 ⟨h1.1.symm, h1.2.symm⟩)
  · exact False.elim (h1 ⟨h2.1.symm, h2.2.symm⟩)
  · exact star_zero R

/-- Conjugate-transposing `Matrix.kronMiddle` over any star semiring conjugate-transposes its
factor. -/
@[simp, grind =]
theorem kronMiddle_conjTranspose [StarRing R] (m₁ m₃ : Type*) [DecidableEq m₁] [DecidableEq m₃]
    (B : Matrix m₂ m₂ R) :
    (kronMiddle m₁ m₃ B)ᴴ = kronMiddle m₁ m₃ Bᴴ := by
  ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
  simp only [conjTranspose_apply, kronMiddle_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 ⟨h1.1.symm, h1.2.symm⟩)
  · exact False.elim (h1 ⟨h2.1.symm, h2.2.symm⟩)
  · exact star_zero R

/-- Conjugate-transposing `Matrix.kronRight` over any star semiring conjugate-transposes its
factor. -/
@[simp, grind =]
theorem kronRight_conjTranspose [StarRing R] (m₁ m₂ : Type*) [DecidableEq m₁] [DecidableEq m₂]
    (A : Matrix m₃ m₃ R) :
    (kronRight m₁ m₂ A)ᴴ = kronRight m₁ m₂ Aᴴ := by
  ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
  simp only [conjTranspose_apply, kronRight_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 h1.symm)
  · exact False.elim (h1 h2.symm)
  · exact star_zero R

end SemiringDef

section SemiringFintype
variable [Semiring R]

/-- `Matrix.kronLeft` preserves matrix multiplication over any semiring. -/
theorem kronLeft_mul (m₂ m₃ : Type*) [Fintype m₁] [Fintype m₂] [Fintype m₃]
    [DecidableEq m₂] [DecidableEq m₃] (C₁ C₂ : Matrix m₁ m₁ R) :
    kronLeft m₂ m₃ (C₁ * C₂) = kronLeft m₂ m₃ C₁ * kronLeft m₂ m₃ C₂ := by
  ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [kronLeft_apply, Matrix.mul_apply]
  by_cases hij : i₂ = j₂ ∧ i₃ = j₃
  · rcases hij with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    simp [ite_and, eq_comm]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
    symm
    refine Finset.sum_eq_zero fun k₁ _ ↦ Finset.sum_eq_zero fun k₂ _ ↦
      Finset.sum_eq_zero fun k₃ _ ↦ ?_
    split_ifs with hL hR
    · exact False.elim (hij ⟨hL.1.trans hR.1, hL.2.trans hR.2⟩)
    · simp
    · simp
    · simp

/-- `Matrix.kronMiddle` preserves matrix multiplication over any semiring. -/
theorem kronMiddle_mul (m₁ m₃ : Type*) [Fintype m₁] [Fintype m₂] [Fintype m₃]
    [DecidableEq m₁] [DecidableEq m₃] (B₁ B₂ : Matrix m₂ m₂ R) :
    kronMiddle m₁ m₃ (B₁ * B₂) = kronMiddle m₁ m₃ B₁ * kronMiddle m₁ m₃ B₂ := by
  ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [kronMiddle_apply, Matrix.mul_apply]
  by_cases hij : i₁ = j₁ ∧ i₃ = j₃
  · rcases hij with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    simp [ite_and, eq_comm]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
    symm
    refine Finset.sum_eq_zero fun k₁ _ ↦ Finset.sum_eq_zero fun k₂ _ ↦
      Finset.sum_eq_zero fun k₃ _ ↦ ?_
    split_ifs with hL hR
    · exact False.elim (hij ⟨hL.1.trans hR.1, hL.2.trans hR.2⟩)
    · simp
    · simp
    · simp

/-- `Matrix.kronRight` preserves matrix multiplication over any semiring. -/
theorem kronRight_mul (m₁ m₂ : Type*) [Fintype m₁] [Fintype m₂] [Fintype m₃]
    [DecidableEq m₁] [DecidableEq m₂] (A₁ A₂ : Matrix m₃ m₃ R) :
    kronRight m₁ m₂ (A₁ * A₂) = kronRight m₁ m₂ A₁ * kronRight m₁ m₂ A₂ := by
  ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kronRight_apply, Matrix.mul_apply]
  by_cases hij : (i₁, i₂) = (j₁, j₂)
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hij).elim, hij, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₃ _ ↦ ?_
    simp [eq_comm]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
    symm
    refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun k₃ _ ↦ ?_
    split_ifs with hL hR
    · exact False.elim (hij (hL.trans hR))
    · simp
    · simp
    · simp

/-- Coordinatewise `mulVec` formula for `Matrix.kronLeft` on `((m₁ × m₂) × m₃) → R`. -/
theorem kronLeft_mulVec_apply (m₂ m₃ : Type*) [Fintype m₁] [Fintype m₂] [Fintype m₃]
    [DecidableEq m₂] [DecidableEq m₃] (C : Matrix m₁ m₁ R) (x : (m₁ × m₂) × m₃ → R)
    (p : (m₁ × m₂) × m₃) :
    (kronLeft m₂ m₃ C *ᵥ x) p = ∑ k' : m₁, C p.1.1 k' * x ((k', p.1.2), p.2) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  simp [kronLeft_apply, ite_and]

/-- Coordinatewise `mulVec` formula for `Matrix.kronMiddle` on `((m₁ × m₂) × m₃) → R`. -/
theorem kronMiddle_mulVec_apply (m₁ m₃ : Type*) [Fintype m₁] [Fintype m₂] [Fintype m₃]
    [DecidableEq m₁] [DecidableEq m₃] (B : Matrix m₂ m₂ R) (x : (m₁ × m₂) × m₃ → R)
    (p : (m₁ × m₂) × m₃) :
    (kronMiddle m₁ m₃ B *ᵥ x) p = ∑ j' : m₂, B p.1.2 j' * x ((p.1.1, j'), p.2) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  simp [kronMiddle_apply, ite_and]

/-- Coordinatewise `mulVec` formula for `Matrix.kronRight` on `((m₁ × m₂) × m₃) → R`. -/
theorem kronRight_mulVec_apply (m₁ m₂ : Type*) [Fintype m₁] [Fintype m₂] [Fintype m₃]
    [DecidableEq m₁] [DecidableEq m₂] (A : Matrix m₃ m₃ R) (x : (m₁ × m₂) × m₃ → R)
    (p : (m₁ × m₂) × m₃) :
    (kronRight m₁ m₂ A *ᵥ x) p = ∑ i' : m₃, A p.2 i' * x (p.1, i') := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  simp [kronRight_apply]

end SemiringFintype

section CommSemiringCommute
variable [CommSemiring R] [Fintype m₁] [Fintype m₂] [Fintype m₃]
  [DecidableEq m₁] [DecidableEq m₂] [DecidableEq m₃]

/-- `Matrix.kronLeft` and `Matrix.kronMiddle` commute over any commutative semiring. -/
theorem commute_kronLeft_kronMiddle (C : Matrix m₁ m₁ R) (B : Matrix m₂ m₂ R) :
    Commute (kronLeft m₂ m₃ C) (kronMiddle m₁ m₃ B) := by
  rw [Commute, SemiconjBy, kronLeft_def, kronMiddle_def]
  simp_rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- `Matrix.kronLeft` and `Matrix.kronRight` commute over any commutative semiring. -/
theorem commute_kronLeft_kronRight (C : Matrix m₁ m₁ R) (A : Matrix m₃ m₃ R) :
    Commute (kronLeft m₂ m₃ C) (kronRight m₁ m₂ A) := by
  rw [Commute, SemiconjBy, kronLeft_def, kronRight_eq_one_kronecker]
  simp_rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- `Matrix.kronMiddle` and `Matrix.kronRight` commute over any commutative semiring. -/
theorem commute_kronMiddle_kronRight (B : Matrix m₂ m₂ R) (A : Matrix m₃ m₃ R) :
    Commute (kronMiddle m₁ m₃ B) (kronRight m₁ m₂ A) := by
  rw [Commute, SemiconjBy, kronMiddle_def, kronRight_eq_one_kronecker]
  simp_rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

end CommSemiringCommute

end DirectionalKron3

/-! ### 2. Kronecker-Sum and Tensor-Product Factorizations -/

section KroneckerSum3Factorization

variable {m₁ m₂ m₃ R : Type*}

section Semiring
variable [Semiring R] [DecidableEq m₁] [DecidableEq m₂] [DecidableEq m₃]

/-- Additive decomposition of `Matrix.kroneckerSum3` into the three directional Kronecker
operators. -/
theorem kroneckerSum3_eq_add_kron (C : Matrix m₁ m₁ R) (B : Matrix m₂ m₂ R) (A : Matrix m₃ m₃ R) :
    kroneckerSum3 C B A = kronLeft m₂ m₃ C + kronMiddle m₁ m₃ B + kronRight m₁ m₂ A := by
  rw [kroneckerSum3_def, kroneckerSum_def, kroneckerSum_def, add_kronecker, kronLeft_def,
    kronMiddle_def, kronRight_eq_one_kronecker]

/-- Transposing a 3-factor Kronecker sum transposes all three summands. -/
@[simp, grind =]
theorem kroneckerSum3_transpose (C : Matrix m₁ m₁ R) (B : Matrix m₂ m₂ R) (A : Matrix m₃ m₃ R) :
    (kroneckerSum3 C B A)ᵀ = kroneckerSum3 Cᵀ Bᵀ Aᵀ := by
  rw [kroneckerSum3_def, kroneckerSum3_def, transpose_kroneckerSum, transpose_kroneckerSum]

/-- Conjugate-transposing a 3-factor Kronecker sum over any star semiring conjugate-transposes all
three summands. -/
@[simp, grind =]
theorem kroneckerSum3_conjTranspose [StarRing R] (C : Matrix m₁ m₁ R) (B : Matrix m₂ m₂ R)
    (A : Matrix m₃ m₃ R) :
    (kroneckerSum3 C B A)ᴴ = kroneckerSum3 Cᴴ Bᴴ Aᴴ := by
  rw [kroneckerSum3_def, kroneckerSum3_def, conjTranspose_kroneckerSum, conjTranspose_kroneckerSum]

/-- The 3-factor Kronecker sum of diagonal matrices is the diagonal matrix of pairwise eigenvalue
sums `lam_C k + lam_B j + lam_A i`. -/
@[simp, grind =]
theorem kroneckerSum3_diagonal (lam_C : m₁ → R) (lam_B : m₂ → R) (lam_A : m₃ → R) :
    kroneckerSum3 (diagonal lam_C) (diagonal lam_B) (diagonal lam_A) =
      diagonal fun x ↦ lam_C x.1.1 + lam_B x.1.2 + lam_A x.2 := by
  ext ⟨⟨k₁, j₁⟩, i₁⟩ ⟨⟨k₂, j₂⟩, i₂⟩
  simp only [kroneckerSum3_apply, diagonal_apply]
  by_cases hk : k₁ = k₂ <;> by_cases hj : j₁ = j₂ <;> by_cases hi : i₁ = i₂ <;>
    simp [hk, hj, hi]

/-- Multiplicative factorization of a triple Kronecker product `(C ⊗ₖ B) ⊗ₖ A` into the product of
directional lifts. -/
theorem kronecker_three_eq_mul [Fintype m₁] [Fintype m₂] [Fintype m₃]
    (C : Matrix m₁ m₁ R) (B : Matrix m₂ m₂ R) (A : Matrix m₃ m₃ R) :
    (C ⊗ₖ B) ⊗ₖ A = kronLeft m₂ m₃ C * kronMiddle m₁ m₃ B * kronRight m₁ m₂ A := by
  ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kronecker_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronLeft_apply,
    kronMiddle_apply, kronRight_apply]
  have hL :
      (∑ k₁ : m₁, ∑ k₂ : m₂, ∑ k₃ : m₃,
        (∑ l₁ : m₁, ∑ l₂ : m₂, ∑ l₃ : m₃,
          (if i₂ = l₂ ∧ i₃ = l₃ then C i₁ l₁ else 0) *
            (if l₁ = k₁ ∧ l₃ = k₃ then B l₂ k₂ else 0)) *
        if (k₁, k₂) = (j₁, j₂) then A k₃ j₃ else 0) =
      C i₁ j₁ * B i₂ j₂ * A i₃ j₃ := by
    simp [ite_and]
  exact hL.symm

end Semiring

section CommSemiring
variable [CommSemiring R] [Fintype m₁] [Fintype m₂] [Fintype m₃]
  [DecidableEq m₁] [DecidableEq m₂] [DecidableEq m₃]

/-- The triple Kronecker product `(C ⊗ₖ B) ⊗ₖ A` is a unit whenever `C`, `B`, and `A` are units.
-/
theorem isUnit_kronecker_three {C : Matrix m₁ m₁ R} {B : Matrix m₂ m₂ R} {A : Matrix m₃ m₃ R}
    (hC : IsUnit C) (hB : IsUnit B) (hA : IsUnit A) : IsUnit ((C ⊗ₖ B) ⊗ₖ A) :=
  IsUnit.kronecker (IsUnit.kronecker hC hB) hA

end CommSemiring

section CommRing
variable [CommRing R] [Fintype m₁] [Fintype m₂] [Fintype m₃]
  [DecidableEq m₁] [DecidableEq m₂] [DecidableEq m₃]

/-- Nonsingular inverse of a triple Kronecker product `((C ⊗ₖ B) ⊗ₖ A)⁻¹ = (C⁻¹ ⊗ₖ B⁻¹) ⊗ₖ A⁻¹`.
-/
theorem kronecker_three_inv (C : Matrix m₁ m₁ R) (B : Matrix m₂ m₂ R) (A : Matrix m₃ m₃ R) :
    ((C ⊗ₖ B) ⊗ₖ A)⁻¹ = (C⁻¹ ⊗ₖ B⁻¹) ⊗ₖ A⁻¹ := by
  rw [inv_kronecker, inv_kronecker]

/-- Similarity transformation of a 3-factor Kronecker sum by a triple Kronecker product. -/
theorem kroneckerSum3_conj {Q_C : Matrix m₁ m₁ R} {Q_B : Matrix m₂ m₂ R} {Q_A : Matrix m₃ m₃ R}
    (hQ_C : IsUnit Q_C) (hQ_B : IsUnit Q_B) (hQ_A : IsUnit Q_A)
    (C' : Matrix m₁ m₁ R) (B' : Matrix m₂ m₂ R) (A' : Matrix m₃ m₃ R) :
    ((Q_C ⊗ₖ Q_B) ⊗ₖ Q_A) * kroneckerSum3 C' B' A' * ((Q_C⁻¹ ⊗ₖ Q_B⁻¹) ⊗ₖ Q_A⁻¹) =
      kroneckerSum3 (Q_C * C' * Q_C⁻¹) (Q_B * B' * Q_B⁻¹) (Q_A * A' * Q_A⁻¹) := by
  have hdetC : IsUnit Q_C.det := Q_C.isUnit_iff_isUnit_det.mp hQ_C
  have hdetB : IsUnit Q_B.det := Q_B.isUnit_iff_isUnit_det.mp hQ_B
  have hdetA : IsUnit Q_A.det := Q_A.isUnit_iff_isUnit_det.mp hQ_A
  have hQ_C_inv : Q_C * Q_C⁻¹ = 1 := mul_nonsing_inv Q_C hdetC
  have hQ_B_inv : Q_B * Q_B⁻¹ = 1 := mul_nonsing_inv Q_B hdetB
  have hQ_A_inv : Q_A * Q_A⁻¹ = 1 := mul_nonsing_inv Q_A hdetA
  rw [kroneckerSum3_eq_add_kron, kroneckerSum3_eq_add_kron, Matrix.mul_add, Matrix.mul_add,
    Matrix.add_mul, Matrix.add_mul, kronLeft_def, kronLeft_def, kronMiddle_def, kronMiddle_def,
    kronRight_def, kronRight_def]
  simp only [← mul_kronecker_mul, hQ_C_inv, hQ_B_inv, hQ_A_inv, Matrix.mul_one]

/-- **Spectral similarity factorization of a 3-factor Kronecker sum**: when `C, B, A` are each
diagonalized by invertible matrices `Q_C, Q_B, Q_A`, `kroneckerSum3 C B A` is diagonalized by
`(Q_C ⊗ₖ Q_B) ⊗ₖ Q_A` with eigenvalues `lam_C k + lam_B j + lam_A i`. -/
theorem kroneckerSum3_eq_conj_diagonal {C Q_C : Matrix m₁ m₁ R} {B Q_B : Matrix m₂ m₂ R}
    {A Q_A : Matrix m₃ m₃ R} {lam_C : m₁ → R} {lam_B : m₂ → R} {lam_A : m₃ → R}
    (hQ_C : IsUnit Q_C) (hQ_B : IsUnit Q_B) (hQ_A : IsUnit Q_A)
    (hC : C = Q_C * diagonal lam_C * Q_C⁻¹)
    (hB : B = Q_B * diagonal lam_B * Q_B⁻¹)
    (hA : A = Q_A * diagonal lam_A * Q_A⁻¹) :
    kroneckerSum3 C B A =
      ((Q_C ⊗ₖ Q_B) ⊗ₖ Q_A) *
        diagonal (fun x ↦ lam_C x.1.1 + lam_B x.1.2 + lam_A x.2) *
        ((Q_C⁻¹ ⊗ₖ Q_B⁻¹) ⊗ₖ Q_A⁻¹) := by
  rw [← kroneckerSum3_diagonal, kroneckerSum3_conj hQ_C hQ_B hQ_A, ← hC, ← hB, ← hA]

/-- Exact characterization of invertibility of a diagonalizable 3-factor Kronecker sum over a
commutative ring `R`. -/
theorem isUnit_kroneckerSum3_iff_eig_isUnit {C Q_C : Matrix m₁ m₁ R} {B Q_B : Matrix m₂ m₂ R}
    {A Q_A : Matrix m₃ m₃ R} {lam_C : m₁ → R} {lam_B : m₂ → R} {lam_A : m₃ → R}
    (hQ_C : IsUnit Q_C) (hQ_B : IsUnit Q_B) (hQ_A : IsUnit Q_A)
    (hC : C = Q_C * diagonal lam_C * Q_C⁻¹)
    (hB : B = Q_B * diagonal lam_B * Q_B⁻¹)
    (hA : A = Q_A * diagonal lam_A * Q_A⁻¹) :
    IsUnit (kroneckerSum3 C B A) ↔ ∀ k j i, IsUnit (lam_C k + lam_B j + lam_A i) := by
  rw [kroneckerSum3_eq_conj_diagonal hQ_C hQ_B hQ_A hC hB hA]
  have hQ : IsUnit ((Q_C ⊗ₖ Q_B) ⊗ₖ Q_A) := isUnit_kronecker_three hQ_C hQ_B hQ_A
  rw [isUnit_iff_isUnit_det, det_mul, det_mul, mul_right_comm, ← det_mul,
    ← kronecker_three_inv, mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hQ), det_one, one_mul,
    ← isUnit_iff_isUnit_det, isUnit_diagonal, Pi.isUnit_iff]
  exact ⟨fun h k j i ↦ h ((k, j), i), fun h ⟨⟨k, j⟩, i⟩ ↦ h k j i⟩

/-- If `C, B, A` are diagonalizable and all eigenvalue sums `lam_C k + lam_B j + lam_A i` are
units in `R`, then `kroneckerSum3 C B A` is a unit. -/
theorem isUnit_kroneckerSum3_of_eig_isUnit {C Q_C : Matrix m₁ m₁ R} {B Q_B : Matrix m₂ m₂ R}
    {A Q_A : Matrix m₃ m₃ R} {lam_C : m₁ → R} {lam_B : m₂ → R} {lam_A : m₃ → R}
    (hQ_C : IsUnit Q_C) (hQ_B : IsUnit Q_B) (hQ_A : IsUnit Q_A)
    (hC : C = Q_C * diagonal lam_C * Q_C⁻¹)
    (hB : B = Q_B * diagonal lam_B * Q_B⁻¹)
    (hA : A = Q_A * diagonal lam_A * Q_A⁻¹)
    (hlam : ∀ k j i, IsUnit (lam_C k + lam_B j + lam_A i)) :
    IsUnit (kroneckerSum3 C B A) :=
  (isUnit_kroneckerSum3_iff_eig_isUnit hQ_C hQ_B hQ_A hC hB hA).mpr hlam

/-- Fast-diagonalization inverse formula over any commutative ring `R` using `Ring.inverse`,
assuming all eigenvalue sums `lam_C k + lam_B j + lam_A i` are units in `R`. -/
theorem kroneckerSum3_inv_eq_conj_diagonal_of_isUnit {C Q_C : Matrix m₁ m₁ R}
    {B Q_B : Matrix m₂ m₂ R} {A Q_A : Matrix m₃ m₃ R}
    {lam_C : m₁ → R} {lam_B : m₂ → R} {lam_A : m₃ → R}
    (hQ_C : IsUnit Q_C) (hQ_B : IsUnit Q_B) (hQ_A : IsUnit Q_A)
    (hC : C = Q_C * diagonal lam_C * Q_C⁻¹)
    (hB : B = Q_B * diagonal lam_B * Q_B⁻¹)
    (hA : A = Q_A * diagonal lam_A * Q_A⁻¹)
    (hlam : ∀ k j i, IsUnit (lam_C k + lam_B j + lam_A i)) :
    (kroneckerSum3 C B A)⁻¹ =
      ((Q_C ⊗ₖ Q_B) ⊗ₖ Q_A) *
        diagonal (fun x ↦ Ring.inverse (lam_C x.1.1 + lam_B x.1.2 + lam_A x.2)) *
        ((Q_C⁻¹ ⊗ₖ Q_B⁻¹) ⊗ₖ Q_A⁻¹) := by
  have hQ : IsUnit ((Q_C ⊗ₖ Q_B) ⊗ₖ Q_A) := isUnit_kronecker_three hQ_C hQ_B hQ_A
  have hQdet : IsUnit ((Q_C ⊗ₖ Q_B) ⊗ₖ Q_A).det := isUnit_iff_isUnit_det _ |>.mp hQ
  have hDDinv :
      diagonal (fun x : (m₁ × m₂) × m₃ ↦ lam_C x.1.1 + lam_B x.1.2 + lam_A x.2) *
        diagonal
          (fun x : (m₁ × m₂) × m₃ ↦ Ring.inverse (lam_C x.1.1 + lam_B x.1.2 + lam_A x.2)) =
      1 := by
    rw [diagonal_mul_diagonal]
    have h1 :
        (fun x : (m₁ × m₂) × m₃ ↦
          (lam_C x.1.1 + lam_B x.1.2 + lam_A x.2) *
            Ring.inverse (lam_C x.1.1 + lam_B x.1.2 + lam_A x.2)) =
        fun _ ↦ 1 := by
      ext ⟨⟨k, j⟩, i⟩
      exact Ring.mul_inverse_cancel _ (hlam k j i)
    rw [h1, diagonal_one]
  refine Matrix.inv_eq_right_inv ?_
  rw [kroneckerSum3_eq_conj_diagonal hQ_C hQ_B hQ_A hC hB hA]
  calc
    ((Q_C ⊗ₖ Q_B) ⊗ₖ Q_A) * diagonal (fun x ↦ lam_C x.1.1 + lam_B x.1.2 + lam_A x.2) *
        ((Q_C⁻¹ ⊗ₖ Q_B⁻¹) ⊗ₖ Q_A⁻¹) *
        (((Q_C ⊗ₖ Q_B) ⊗ₖ Q_A) *
          diagonal (fun x ↦ Ring.inverse (lam_C x.1.1 + lam_B x.1.2 + lam_A x.2)) *
          ((Q_C⁻¹ ⊗ₖ Q_B⁻¹) ⊗ₖ Q_A⁻¹))
      = ((Q_C ⊗ₖ Q_B) ⊗ₖ Q_A) *
          (diagonal (fun x ↦ lam_C x.1.1 + lam_B x.1.2 + lam_A x.2) *
            ((((Q_C ⊗ₖ Q_B) ⊗ₖ Q_A)⁻¹ * ((Q_C ⊗ₖ Q_B) ⊗ₖ Q_A)) *
              diagonal (fun x ↦ Ring.inverse (lam_C x.1.1 + lam_B x.1.2 + lam_A x.2)))) *
          ((Q_C⁻¹ ⊗ₖ Q_B⁻¹) ⊗ₖ Q_A⁻¹) := by
        rw [← kronecker_three_inv]
        simp only [Matrix.mul_assoc]
    _ = ((Q_C ⊗ₖ Q_B) ⊗ₖ Q_A) * ((Q_C ⊗ₖ Q_B) ⊗ₖ Q_A)⁻¹ := by
        rw [nonsing_inv_mul _ hQdet, Matrix.one_mul, hDDinv, Matrix.mul_one, ← kronecker_three_inv]
    _ = 1 := mul_nonsing_inv _ hQdet

end CommRing

section Field
variable {K : Type*} [Field K] [Fintype m₁] [Fintype m₂] [Fintype m₃]
  [DecidableEq m₁] [DecidableEq m₂] [DecidableEq m₃]

/-- Over a field `K`, a diagonalizable 3-factor Kronecker sum is invertible if and only if every
eigenvalue sum `lam_C k + lam_B j + lam_A i` is nonzero. -/
theorem isUnit_kroneckerSum3_iff_eig_ne_zero {C Q_C : Matrix m₁ m₁ K} {B Q_B : Matrix m₂ m₂ K}
    {A Q_A : Matrix m₃ m₃ K} {lam_C : m₁ → K} {lam_B : m₂ → K} {lam_A : m₃ → K}
    (hQ_C : IsUnit Q_C) (hQ_B : IsUnit Q_B) (hQ_A : IsUnit Q_A)
    (hC : C = Q_C * diagonal lam_C * Q_C⁻¹)
    (hB : B = Q_B * diagonal lam_B * Q_B⁻¹)
    (hA : A = Q_A * diagonal lam_A * Q_A⁻¹) :
    IsUnit (kroneckerSum3 C B A) ↔ ∀ k j i, lam_C k + lam_B j + lam_A i ≠ 0 := by
  simpa only [isUnit_iff_ne_zero] using
    isUnit_kroneckerSum3_iff_eig_isUnit hQ_C hQ_B hQ_A hC hB hA

/-- Field corollary: if `C, B, A` are diagonalizable and `lam_C k + lam_B j + lam_A i ≠ 0` for
all `k, j, i`, then `kroneckerSum3 C B A` is invertible. -/
theorem isUnit_kroneckerSum3_of_eig_ne_zero {C Q_C : Matrix m₁ m₁ K} {B Q_B : Matrix m₂ m₂ K}
    {A Q_A : Matrix m₃ m₃ K} {lam_C : m₁ → K} {lam_B : m₂ → K} {lam_A : m₃ → K}
    (hQ_C : IsUnit Q_C) (hQ_B : IsUnit Q_B) (hQ_A : IsUnit Q_A)
    (hC : C = Q_C * diagonal lam_C * Q_C⁻¹)
    (hB : B = Q_B * diagonal lam_B * Q_B⁻¹)
    (hA : A = Q_A * diagonal lam_A * Q_A⁻¹)
    (hlam : ∀ k j i, lam_C k + lam_B j + lam_A i ≠ 0) :
    IsUnit (kroneckerSum3 C B A) :=
  (isUnit_kroneckerSum3_iff_eig_ne_zero hQ_C hQ_B hQ_A hC hB hA).mpr hlam

/-- **3D Fast Diagonalization Inverse Formula over a field `K`**: when `C, B, A` are diagonalized
by invertible matrices `Q_C, Q_B, Q_A` and `lam_C k + lam_B j + lam_A i ≠ 0` for all `k, j, i`,
`(kroneckerSum3 C B A)⁻¹` equals
`((Q_C ⊗ₖ Q_B) ⊗ₖ Q_A) * diagonal (fun x ↦ (lam_C x.1.1 + lam_B x.1.2 + lam_A x.2)⁻¹) *
((Q_C⁻¹ ⊗ₖ Q_B⁻¹) ⊗ₖ Q_A⁻¹)`. -/
theorem kroneckerSum3_inv_eq_conj_diagonal {C Q_C : Matrix m₁ m₁ K} {B Q_B : Matrix m₂ m₂ K}
    {A Q_A : Matrix m₃ m₃ K} {lam_C : m₁ → K} {lam_B : m₂ → K} {lam_A : m₃ → K}
    (hQ_C : IsUnit Q_C) (hQ_B : IsUnit Q_B) (hQ_A : IsUnit Q_A)
    (hC : C = Q_C * diagonal lam_C * Q_C⁻¹)
    (hB : B = Q_B * diagonal lam_B * Q_B⁻¹)
    (hA : A = Q_A * diagonal lam_A * Q_A⁻¹)
    (hlam : ∀ k j i, lam_C k + lam_B j + lam_A i ≠ 0) :
    (kroneckerSum3 C B A)⁻¹ =
      ((Q_C ⊗ₖ Q_B) ⊗ₖ Q_A) *
        diagonal (fun x ↦ (lam_C x.1.1 + lam_B x.1.2 + lam_A x.2)⁻¹) *
        ((Q_C⁻¹ ⊗ₖ Q_B⁻¹) ⊗ₖ Q_A⁻¹) := by
  simpa only [Ring.inverse_eq_inv'] using
    kroneckerSum3_inv_eq_conj_diagonal_of_isUnit hQ_C hQ_B hQ_A hC hB hA
      fun k j i ↦ (hlam k j i).isUnit

end Field

end KroneckerSum3Factorization

/-! ### 3. 3D Lexicographical Indexing Equivalence and Flat-Array Action -/

section LexIndex3

/-- Bound certifying that the 3D lexicographical offset `i.1 + j.1 * n₁ + k.1 * (n₂ * n₁)` lies
strictly below `n₃ * n₂ * n₁`. -/
theorem lexIndex3_lt {n₁ n₂ n₃ : ℕ} (k : Fin n₃) (j : Fin n₂) (i : Fin n₁) :
    i.val + j.val * n₁ + k.val * (n₂ * n₁) < n₃ * n₂ * n₁ := by
  have h1 : i.val + j.val * n₁ < n₂ * n₁ := by
    calc
      i.val + j.val * n₁ < n₁ + j.val * n₁ := Nat.add_lt_add_right i.isLt _
      _ = (j.val + 1) * n₁ := by ring
      _ ≤ n₂ * n₁ := Nat.mul_le_mul_right n₁ j.isLt
  calc
    i.val + j.val * n₁ + k.val * (n₂ * n₁)
      < n₂ * n₁ + k.val * (n₂ * n₁) := Nat.add_lt_add_right h1 _
    _ = (k.val + 1) * (n₂ * n₁) := by ring
    _ ≤ n₃ * (n₂ * n₁) := Nat.mul_le_mul_right _ k.isLt
    _ = n₃ * n₂ * n₁ := by ring

/-- Bound certifying that the cubic 3D lexicographical offset `i.1 + j.1 * n + k.1 * n ^ 2` lies
strictly below `n * n * n`. -/
theorem lexIndex3_cube_lt {n : ℕ} (k j i : Fin n) :
    i.val + j.val * n + k.val * n ^ 2 < n * n * n := by
  rw [sq]
  exact lexIndex3_lt k j i

/-- Positivity of all three grid dimensions implied by a bound `m < n₃ * n₂ * n₁`. -/
theorem lexIndex3_pos_of_lt {n₁ n₂ n₃ m : ℕ} (hm : m < n₃ * n₂ * n₁) :
    0 < n₁ ∧ 0 < n₂ ∧ 0 < n₃ := by
  refine ⟨?_, ?_, ?_⟩ <;> by_contra hle <;> simp_all

/-- Quotient upper bound `m / (n₂ * n₁) < n₃` implied by `m < n₃ * n₂ * n₁`. -/
theorem lexIndex3_div_lt {n₁ n₂ n₃ m : ℕ} (hm : m < n₃ * n₂ * n₁) :
    m / (n₂ * n₁) < n₃ := by
  have hm' : m < n₃ * (n₂ * n₁) := by rwa [← mul_assoc]
  exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])

/-- **3D lexicographical indexing equivalence**: bijection `(Fin n₃ × Fin n₂) × Fin n₁ ≃
Fin (n₃ * n₂ * n₁)` sending `((k, j), i)` to `i + j * n₁ + k * (n₂ * n₁)` with explicit
`Nat.div`/`Nat.mod` inverse. -/
def lexIndex3Equiv (n₁ n₂ n₃ : ℕ) : ((Fin n₃ × Fin n₂) × Fin n₁) ≃ Fin (n₃ * n₂ * n₁) where
  toFun x := ⟨x.2.val + x.1.2.val * n₁ + x.1.1.val * (n₂ * n₁), lexIndex3_lt x.1.1 x.1.2 x.2⟩
  invFun idx :=
    ((⟨idx.val / (n₂ * n₁), lexIndex3_div_lt idx.isLt⟩,
      ⟨(idx.val / n₁) % n₂, Nat.mod_lt _ (lexIndex3_pos_of_lt idx.isLt).2.1⟩),
      ⟨idx.val % n₁, Nat.mod_lt _ (lexIndex3_pos_of_lt idx.isLt).1⟩)
  left_inv := fun ⟨⟨k, j⟩, i⟩ ↦ by
    have hn₁ : 0 < n₁ := Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ i)
    have hn₂ : 0 < n₂ := Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ j)
    have hn₂₁ : 0 < n₂ * n₁ := Nat.mul_pos hn₂ hn₁
    have hij : i.val + j.val * n₁ < n₂ * n₁ := by
      calc
        i.val + j.val * n₁ < n₁ + j.val * n₁ := Nat.add_lt_add_right i.isLt _
        _ = (j.val + 1) * n₁ := by ring
        _ ≤ n₂ * n₁ := Nat.mul_le_mul_right n₁ j.isLt
    have hdiv_n₁ : (i.val + j.val * n₁ + k.val * (n₂ * n₁)) / n₁ = j.val + k.val * n₂ := by
      rw [show i.val + j.val * n₁ + k.val * (n₂ * n₁) = i.val + (j.val + k.val * n₂) * n₁ by ring,
        Nat.add_mul_div_right _ _ hn₁, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
    refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) (Fin.ext ?_)
    · dsimp only
      rw [Nat.add_mul_div_right _ _ hn₂₁, Nat.div_eq_of_lt hij, Nat.zero_add]
    · dsimp only
      rw [hdiv_n₁, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    · dsimp only
      rw [show i.val + j.val * n₁ + k.val * (n₂ * n₁) = i.val + (j.val + k.val * n₂) * n₁ by ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  right_inv idx := by
    refine Fin.ext ?_
    dsimp only
    have hdiv_assoc : idx.val / (n₂ * n₁) = (idx.val / n₁) / n₂ := by
      rw [mul_comm n₂ n₁, Nat.div_div_eq_div_mul]
    calc
      idx.val % n₁ + (idx.val / n₁ % n₂) * n₁ + idx.val / (n₂ * n₁) * (n₂ * n₁)
        = idx.val % n₁ + ((idx.val / n₁) % n₂ + n₂ * ((idx.val / n₁) / n₂)) * n₁ := by
            rw [hdiv_assoc]; ring
      _ = idx.val % n₁ + n₁ * (idx.val / n₁) := by
            rw [Nat.mod_add_div (idx.val / n₁) n₂, mul_comm (idx.val / n₁) n₁]
      _ = idx.val := Nat.mod_add_div idx.val n₁

/-- Definitional unfolding of `Matrix.lexIndex3Equiv` on `((k, j), i)`. -/
theorem lexIndex3Equiv_def (n₁ n₂ n₃ : ℕ) (x : (Fin n₃ × Fin n₂) × Fin n₁) :
    lexIndex3Equiv n₁ n₂ n₃ x =
      ⟨x.2.val + x.1.2.val * n₁ + x.1.1.val * (n₂ * n₁), lexIndex3_lt x.1.1 x.1.2 x.2⟩ :=
  rfl

/-- Evaluation of `Matrix.lexIndex3Equiv`. -/
theorem lexIndex3Equiv_apply (n₁ n₂ n₃ : ℕ) (k : Fin n₃) (j : Fin n₂) (i : Fin n₁) :
    lexIndex3Equiv n₁ n₂ n₃ ((k, j), i) =
      ⟨i.val + j.val * n₁ + k.val * (n₂ * n₁), lexIndex3_lt k j i⟩ :=
  rfl

/-- Underlying `ℕ`-valued index formula for `Matrix.lexIndex3Equiv`. -/
@[simp, grind =]
theorem val_lexIndex3Equiv (n₁ n₂ n₃ : ℕ) (x : (Fin n₃ × Fin n₂) × Fin n₁) :
    (lexIndex3Equiv n₁ n₂ n₃ x : ℕ) = x.2.val + x.1.2.val * n₁ + x.1.1.val * (n₂ * n₁) :=
  rfl

/-- Explicit `Nat.div`/`Nat.mod` inverse formula for `Matrix.lexIndex3Equiv`. -/
@[simp, grind =]
theorem lexIndex3Equiv_symm_apply (n₁ n₂ n₃ : ℕ) (idx : Fin (n₃ * n₂ * n₁)) :
    (lexIndex3Equiv n₁ n₂ n₃).symm idx =
      ((⟨idx.val / (n₂ * n₁), lexIndex3_div_lt idx.isLt⟩,
        ⟨(idx.val / n₁) % n₂, Nat.mod_lt _ (lexIndex3_pos_of_lt idx.isLt).2.1⟩),
        ⟨idx.val % n₁, Nat.mod_lt _ (lexIndex3_pos_of_lt idx.isLt).1⟩) :=
  rfl

/-- Cubic lexicographical index formula: `(lexIndex3Equiv n n n ((k, j), i) : ℕ) =
i.1 + j.1 * n + k.1 * n ^ 2`. -/
theorem val_lexIndex3Equiv_cube (n : ℕ) (k j i : Fin n) :
    (lexIndex3Equiv n n n ((k, j), i) : ℕ) = i.val + j.val * n + k.val * n ^ 2 := by
  rw [val_lexIndex3Equiv, sq]

section FlatMulVec
variable {R : Type*} [Semiring R]

/-- Flat-array `mulVec` coordinate formula for `Matrix.kronRight` composed with
`Matrix.lexIndex3Equiv`. -/
theorem kronRight_mulVec_comp_lexIndex3Equiv (n₁ n₂ n₃ : ℕ) (A : Matrix (Fin n₁) (Fin n₁) R)
    (x : Fin (n₃ * n₂ * n₁) → R) (k : Fin n₃) (j : Fin n₂) (i : Fin n₁) :
    (kronRight (Fin n₃) (Fin n₂) A *ᵥ (x ∘ lexIndex3Equiv n₁ n₂ n₃)) ((k, j), i) =
      ∑ i' : Fin n₁, A i i' * x ⟨i'.val + j.val * n₁ + k.val * (n₂ * n₁), lexIndex3_lt k j i'⟩ := by
  rw [kronRight_mulVec_apply]
  rfl

/-- Flat-array `mulVec` coordinate formula for `Matrix.kronMiddle` composed with
`Matrix.lexIndex3Equiv`. -/
theorem kronMiddle_mulVec_comp_lexIndex3Equiv (n₁ n₂ n₃ : ℕ) (B : Matrix (Fin n₂) (Fin n₂) R)
    (x : Fin (n₃ * n₂ * n₁) → R) (k : Fin n₃) (j : Fin n₂) (i : Fin n₁) :
    (kronMiddle (Fin n₃) (Fin n₁) B *ᵥ (x ∘ lexIndex3Equiv n₁ n₂ n₃)) ((k, j), i) =
      ∑ j' : Fin n₂, B j j' * x ⟨i.val + j'.val * n₁ + k.val * (n₂ * n₁), lexIndex3_lt k j' i⟩ := by
  rw [kronMiddle_mulVec_apply]
  rfl

/-- Flat-array `mulVec` coordinate formula for `Matrix.kronLeft` composed with
`Matrix.lexIndex3Equiv`. -/
theorem kronLeft_mulVec_comp_lexIndex3Equiv (n₁ n₂ n₃ : ℕ) (C : Matrix (Fin n₃) (Fin n₃) R)
    (x : Fin (n₃ * n₂ * n₁) → R) (k : Fin n₃) (j : Fin n₂) (i : Fin n₁) :
    (kronLeft (Fin n₂) (Fin n₁) C *ᵥ (x ∘ lexIndex3Equiv n₁ n₂ n₃)) ((k, j), i) =
      ∑ k' : Fin n₃, C k k' * x ⟨i.val + j.val * n₁ + k'.val * (n₂ * n₁), lexIndex3_lt k' j i⟩ := by
  rw [kronLeft_mulVec_apply]
  rfl

/-- Cubic flat-array `mulVec` coordinate formula for `Matrix.kronRight`. -/
theorem kronRight_mulVec_comp_lexIndex3Equiv_cube (n : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (x : Fin (n * n * n) → R) (k j i : Fin n) :
    (kronRight (Fin n) (Fin n) A *ᵥ (x ∘ lexIndex3Equiv n n n)) ((k, j), i) =
      ∑ i' : Fin n, A i i' * x ⟨i'.val + j.val * n + k.val * n ^ 2, lexIndex3_cube_lt k j i'⟩ := by
  rw [kronRight_mulVec_comp_lexIndex3Equiv]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  congr 2
  exact Fin.ext (by dsimp only; rw [sq])

/-- Cubic flat-array `mulVec` coordinate formula for `Matrix.kronMiddle`. -/
theorem kronMiddle_mulVec_comp_lexIndex3Equiv_cube (n : ℕ) (B : Matrix (Fin n) (Fin n) R)
    (x : Fin (n * n * n) → R) (k j i : Fin n) :
    (kronMiddle (Fin n) (Fin n) B *ᵥ (x ∘ lexIndex3Equiv n n n)) ((k, j), i) =
      ∑ j' : Fin n, B j j' * x ⟨i.val + j'.val * n + k.val * n ^ 2, lexIndex3_cube_lt k j' i⟩ := by
  rw [kronMiddle_mulVec_comp_lexIndex3Equiv]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  congr 2
  exact Fin.ext (by dsimp only; rw [sq])

/-- Cubic flat-array `mulVec` coordinate formula for `Matrix.kronLeft`. -/
theorem kronLeft_mulVec_comp_lexIndex3Equiv_cube (n : ℕ) (C : Matrix (Fin n) (Fin n) R)
    (x : Fin (n * n * n) → R) (k j i : Fin n) :
    (kronLeft (Fin n) (Fin n) C *ᵥ (x ∘ lexIndex3Equiv n n n)) ((k, j), i) =
      ∑ k' : Fin n, C k k' * x ⟨i.val + j.val * n + k'.val * n ^ 2, lexIndex3_cube_lt k' j i⟩ := by
  rw [kronLeft_mulVec_comp_lexIndex3Equiv]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  congr 2
  exact Fin.ext (by dsimp only; rw [sq])

private lemma reindex_mulVec_apply_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix α α R) (x : β → R) (a : α) :
    (M.reindex e e *ᵥ x) (e a) = (M *ᵥ (x ∘ e)) a := by
  rw [mulVec, dotProduct, mulVec, dotProduct]
  refine (e.sum_comp fun b ↦ M (e.symm (e a)) (e.symm b) * x b).symm.trans ?_
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  simp

/-- Reindexed flat-array `mulVec` formula for `Matrix.kronRight`. -/
theorem reindex_lexIndex3Equiv_kronRight_mulVec (n₁ n₂ n₃ : ℕ) (A : Matrix (Fin n₁) (Fin n₁) R)
    (x : Fin (n₃ * n₂ * n₁) → R) (k : Fin n₃) (j : Fin n₂) (i : Fin n₁) :
    ((kronRight (Fin n₃) (Fin n₂) A).reindex
        (lexIndex3Equiv n₁ n₂ n₃) (lexIndex3Equiv n₁ n₂ n₃) *ᵥ x)
      (lexIndex3Equiv n₁ n₂ n₃ ((k, j), i)) =
      ∑ i' : Fin n₁, A i i' * x ⟨i'.val + j.val * n₁ + k.val * (n₂ * n₁), lexIndex3_lt k j i'⟩ := by
  rw [reindex_mulVec_apply_equiv, kronRight_mulVec_comp_lexIndex3Equiv]

/-- Reindexed flat-array `mulVec` formula for `Matrix.kronMiddle`. -/
theorem reindex_lexIndex3Equiv_kronMiddle_mulVec (n₁ n₂ n₃ : ℕ) (B : Matrix (Fin n₂) (Fin n₂) R)
    (x : Fin (n₃ * n₂ * n₁) → R) (k : Fin n₃) (j : Fin n₂) (i : Fin n₁) :
    ((kronMiddle (Fin n₃) (Fin n₁) B).reindex
        (lexIndex3Equiv n₁ n₂ n₃) (lexIndex3Equiv n₁ n₂ n₃) *ᵥ x)
      (lexIndex3Equiv n₁ n₂ n₃ ((k, j), i)) =
      ∑ j' : Fin n₂, B j j' * x ⟨i.val + j'.val * n₁ + k.val * (n₂ * n₁), lexIndex3_lt k j' i⟩ := by
  rw [reindex_mulVec_apply_equiv, kronMiddle_mulVec_comp_lexIndex3Equiv]

/-- Reindexed flat-array `mulVec` formula for `Matrix.kronLeft`. -/
theorem reindex_lexIndex3Equiv_kronLeft_mulVec (n₁ n₂ n₃ : ℕ) (C : Matrix (Fin n₃) (Fin n₃) R)
    (x : Fin (n₃ * n₂ * n₁) → R) (k : Fin n₃) (j : Fin n₂) (i : Fin n₁) :
    ((kronLeft (Fin n₂) (Fin n₁) C).reindex
        (lexIndex3Equiv n₁ n₂ n₃) (lexIndex3Equiv n₁ n₂ n₃) *ᵥ x)
      (lexIndex3Equiv n₁ n₂ n₃ ((k, j), i)) =
      ∑ k' : Fin n₃, C k k' * x ⟨i.val + j.val * n₁ + k'.val * (n₂ * n₁), lexIndex3_lt k' j i⟩ := by
  rw [reindex_mulVec_apply_equiv, kronLeft_mulVec_comp_lexIndex3Equiv]

/-- Reindexed cubic flat-array `mulVec` formula for `Matrix.kronRight`. -/
theorem reindex_lexIndex3Equiv_kronRight_mulVec_cube (n : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (x : Fin (n * n * n) → R) (k j i : Fin n) :
    ((kronRight (Fin n) (Fin n) A).reindex
        (lexIndex3Equiv n n n) (lexIndex3Equiv n n n) *ᵥ x)
      (lexIndex3Equiv n n n ((k, j), i)) =
      ∑ i' : Fin n, A i i' * x ⟨i'.val + j.val * n + k.val * n ^ 2, lexIndex3_cube_lt k j i'⟩ := by
  rw [reindex_mulVec_apply_equiv, kronRight_mulVec_comp_lexIndex3Equiv_cube]

/-- Reindexed cubic flat-array `mulVec` formula for `Matrix.kronMiddle`. -/
theorem reindex_lexIndex3Equiv_kronMiddle_mulVec_cube (n : ℕ) (B : Matrix (Fin n) (Fin n) R)
    (x : Fin (n * n * n) → R) (k j i : Fin n) :
    ((kronMiddle (Fin n) (Fin n) B).reindex
        (lexIndex3Equiv n n n) (lexIndex3Equiv n n n) *ᵥ x)
      (lexIndex3Equiv n n n ((k, j), i)) =
      ∑ j' : Fin n, B j j' * x ⟨i.val + j'.val * n + k.val * n ^ 2, lexIndex3_cube_lt k j' i⟩ := by
  rw [reindex_mulVec_apply_equiv, kronMiddle_mulVec_comp_lexIndex3Equiv_cube]

/-- Reindexed cubic flat-array `mulVec` formula for `Matrix.kronLeft`. -/
theorem reindex_lexIndex3Equiv_kronLeft_mulVec_cube (n : ℕ) (C : Matrix (Fin n) (Fin n) R)
    (x : Fin (n * n * n) → R) (k j i : Fin n) :
    ((kronLeft (Fin n) (Fin n) C).reindex
        (lexIndex3Equiv n n n) (lexIndex3Equiv n n n) *ᵥ x)
      (lexIndex3Equiv n n n ((k, j), i)) =
      ∑ k' : Fin n, C k k' * x ⟨i.val + j.val * n + k'.val * n ^ 2, lexIndex3_cube_lt k' j i⟩ := by
  rw [reindex_mulVec_apply_equiv, kronLeft_mulVec_comp_lexIndex3Equiv_cube]

end FlatMulVec

end LexIndex3

/-! ### 4. Positive Definiteness, Accretive Invertibility, and Conditioning Limit -/

section PosDefAndAccretive

private lemma one_kronecker_isHermitian {m n R : Type*} [Ring R] [StarRing R] [DecidableEq m]
    {A : Matrix n n R} (hA : A.IsHermitian) :
    ((1 : Matrix m m R) ⊗ₖ A).IsHermitian := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [conjTranspose_apply, kronecker_apply, Matrix.one_apply]
  by_cases h : j₁ = i₁
  · subst h
    simpa only [↓reduceIte, one_mul] using hA.apply i₂ j₂
  · simp [h, Ne.symm h]

private lemma kronecker_one_eq_submatrix_one_kronecker {m n R : Type*} [Semiring R]
    [DecidableEq n] (A : Matrix m m R) :
    A ⊗ₖ (1 : Matrix n n R) = ((1 : Matrix n n R) ⊗ₖ A).submatrix Prod.swap Prod.swap := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kronecker_apply, submatrix_apply, Prod.swap_prod_mk, Matrix.one_apply]
  by_cases h : i₂ = j₂ <;> simp [h]

section OrderedStarRing
variable {m₁ m₂ m₃ R : Type*} [Ring R] [PartialOrder R] [StarRing R] [IsOrderedAddMonoid R]

/-- If `A` is positive semidefinite, then so is the block-diagonal matrix `1 ⊗ₖ A`. -/
theorem PosSemidef.one_kronecker [DecidableEq m₁] {A : Matrix m₂ m₂ R} (hA : A.PosSemidef) :
    ((1 : Matrix m₁ m₁ R) ⊗ₖ A).PosSemidef := by
  refine ⟨one_kronecker_isHermitian hA.isHermitian, fun x ↦ ?_⟩
  rw [finsupp_sum_one_kronecker]
  exact Finsupp.sum_nonneg fun _ _ ↦ hA.2 _

/-- If `A` is positive semidefinite, then so is `A ⊗ₖ 1`. -/
theorem PosSemidef.kronecker_one [DecidableEq m₂] {A : Matrix m₁ m₁ R} (hA : A.PosSemidef) :
    (A ⊗ₖ (1 : Matrix m₂ m₂ R)).PosSemidef := by
  classical
  rw [kronecker_one_eq_submatrix_one_kronecker]
  exact hA.one_kronecker.submatrix Prod.swap

/-- If `A` is positive definite, then so is `A ⊗ₖ 1`. -/
theorem PosDef.kronecker_one [DecidableEq m₂] {A : Matrix m₁ m₁ R} (hA : A.PosDef) :
    (A ⊗ₖ (1 : Matrix m₂ m₂ R)).PosDef := by
  classical
  rw [kronecker_one_eq_submatrix_one_kronecker]
  exact hA.one_kronecker.submatrix Prod.swap_injective

/-- **Positive definiteness of a 3-factor Kronecker sum**: over any star-ordered-add ring `R`, if
`C` and `B` are positive semidefinite and `A` is positive definite, then `kroneckerSum3 C B A` is
positive definite. -/
theorem PosDef.kroneckerSum3_of_posSemidef_left_posDef [DecidableEq m₁] [DecidableEq m₂]
    [DecidableEq m₃] {C : Matrix m₁ m₁ R} {B : Matrix m₂ m₂ R} {A : Matrix m₃ m₃ R}
    (hC : C.PosSemidef) (hB : B.PosSemidef) (hA : A.PosDef) :
    (kroneckerSum3 C B A).PosDef := by
  rw [kroneckerSum3_eq_add_kron, kronLeft_def, kronMiddle_def, kronRight_eq_one_kronecker]
  have hL : ((C ⊗ₖ (1 : Matrix m₂ m₂ R)) ⊗ₖ (1 : Matrix m₃ m₃ R)).PosSemidef :=
    hC.kronecker_one.kronecker_one
  have hM : (((1 : Matrix m₁ m₁ R) ⊗ₖ B) ⊗ₖ (1 : Matrix m₃ m₃ R)).PosSemidef :=
    hB.one_kronecker.kronecker_one
  have hR : ((1 : Matrix (m₁ × m₂) (m₁ × m₂) R) ⊗ₖ A).PosDef :=
    PosDef.one_kronecker hA
  exact PosDef.posSemidef_add (hL.add hM) hR

end OrderedStarRing

/-- **Strict accretivity implies invertibility**: over any ordered star field `K` (in particular
`ℝ` or `ℂ` under `ComplexOrder`), if `(M + Mᴴ).PosDef`, then `IsUnit M`. -/
theorem isUnit_of_posDef_add_conjTranspose {m K : Type*} [Field K] [PartialOrder K] [StarRing K]
    [Fintype m] [DecidableEq m] {M : Matrix m m K} (hM : (M + Mᴴ).PosDef) : IsUnit M := by
  refine mulVec_injective_iff_isUnit.mp fun x y hxy ↦ ?_
  have hz : M *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  by_contra hne
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hpos : (0 : K) < star (x - y) ⬝ᵥ ((M + Mᴴ) *ᵥ (x - y)) :=
    hM.dotProduct_mulVec_pos hsub
  have h1 : star (x - y) ⬝ᵥ (M *ᵥ (x - y)) = 0 := by rw [hz, dotProduct_zero]
  have h2 : star (x - y) ⬝ᵥ (Mᴴ *ᵥ (x - y)) = 0 := by
    have hstar : star (star (x - y) ⬝ᵥ (M *ᵥ (x - y))) =
        star (x - y) ⬝ᵥ (Mᴴ *ᵥ (x - y)) := by
      rw [star_dotProduct, star_mulVec, star_star, dotProduct_mulVec]
    rw [← hstar, h1, star_zero]
  rw [add_mulVec, dotProduct_add, h1, h2, add_zero] at hpos
  exact lt_irrefl (0 : K) hpos

section
open scoped ComplexOrder

/-- **Accretive 3-factor skew-Hermitian invertibility**: over `[RCLike 𝕜]`, `kroneckerSum3 S_C S_B
(1 + S_A)` is invertible whenever `S_Cᴴ = -S_C`, `S_Bᴴ = -S_B`, and `S_Aᴴ = -S_A`. -/
theorem isUnit_kroneckerSum3_one_add_skewHermitian {m₁ m₂ m₃ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype m₂] [Fintype m₃] [DecidableEq m₁] [DecidableEq m₂] [DecidableEq m₃]
    {S_C : Matrix m₁ m₁ 𝕜} {S_B : Matrix m₂ m₂ 𝕜} {S_A : Matrix m₃ m₃ 𝕜}
    (hC : S_Cᴴ = -S_C) (hB : S_Bᴴ = -S_B) (hA : S_Aᴴ = -S_A) :
    IsUnit (kroneckerSum3 S_C S_B (1 + S_A)) := by
  refine isUnit_of_posDef_add_conjTranspose ?_
  have hsum :
      kroneckerSum3 S_C S_B (1 + S_A) + (kroneckerSum3 S_C S_B (1 + S_A))ᴴ =
        kroneckerSum3 0 0 ((1 : Matrix m₃ m₃ 𝕜) + 1) := by
    rw [kroneckerSum3_conjTranspose, conjTranspose_add, conjTranspose_one, hC, hB, hA,
      kroneckerSum3_eq_add_kron, kroneckerSum3_eq_add_kron, kroneckerSum3_eq_add_kron]
    have hadd :
        (kronLeft m₂ m₃ S_C + kronMiddle m₁ m₃ S_B + kronRight m₁ m₂ (1 + S_A)) +
          (kronLeft m₂ m₃ (-S_C) + kronMiddle m₁ m₃ (-S_B) + kronRight m₁ m₂ (1 + -S_A)) =
        (kronLeft m₂ m₃ S_C + kronLeft m₂ m₃ (-S_C)) +
          (kronMiddle m₁ m₃ S_B + kronMiddle m₁ m₃ (-S_B)) +
          (kronRight m₁ m₂ (1 + S_A) + kronRight m₁ m₂ (1 + -S_A)) := by
      abel
    rw [hadd, ← kronLeft_add, ← kronMiddle_add, ← kronRight_add]
    simp only [add_neg_cancel, kronLeft_zero, kronMiddle_zero, zero_add]
    congr 1
    abel
  rw [hsum]
  exact PosDef.kroneckerSum3_of_posSemidef_left_posDef PosSemidef.zero PosSemidef.zero
    (PosDef.one.add PosDef.one)

end

end PosDefAndAccretive

section ConditioningLimit

open scoped Matrix.Norms.L2Operator Topology

private lemma tendsto_add_inv_one_of_norm_tendsto_zero {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [RCLike 𝕜] {E : ℝ → Matrix I I 𝕜}
    (hE : Filter.Tendsto (fun τ ↦ ‖E τ‖) (𝓝 0) (𝓝 0)) :
    Filter.Tendsto (fun τ ↦ (1 + E τ)⁻¹) (𝓝 0) (𝓝 1) := by
  have hone : ‖(1 : Matrix I I 𝕜)‖ = 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    simp
  have h1inv : (1 : Matrix I I 𝕜)⁻¹ = 1 := inv_one
  have hbound : ∀ τ : ℝ, ‖E τ‖ < 1 → ‖(1 + E τ)⁻¹ - 1‖ ≤ ‖E τ‖ / (1 - ‖E τ‖) := by
    intro τ hlt
    have hlt' : ‖(1 : Matrix I I 𝕜)⁻¹‖ * ‖E τ‖ < 1 := by simpa [h1inv, hone] using hlt
    obtain ⟨hunit, hinv_le⟩ := isUnit_add_and_l2_opNorm_inv_le (isUnit_one) hlt'
    have hdet : IsUnit (1 + E τ).det := (1 + E τ).isUnit_iff_isUnit_det.mp hunit
    have hdiff : (1 + E τ)⁻¹ - 1 = -(E τ * (1 + E τ)⁻¹) := by
      have hmul : (1 + E τ) * (1 + E τ)⁻¹ = 1 := mul_nonsing_inv (1 + E τ) hdet
      rw [Matrix.add_mul, Matrix.one_mul] at hmul
      nth_rw 2 [← hmul]
      rw [sub_add_cancel_left]
    calc
      ‖(1 + E τ)⁻¹ - 1‖ = ‖E τ * (1 + E τ)⁻¹‖ := by rw [hdiff, norm_neg]
      _ ≤ ‖E τ‖ * ‖(1 + E τ)⁻¹‖ := norm_mul_le _ _
      _ ≤ ‖E τ‖ * (1 / (1 - ‖E τ‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        simpa [h1inv, hone] using hinv_le
      _ = ‖E τ‖ / (1 - ‖E τ‖) := by rw [mul_one_div]
  have hden : Filter.Tendsto (fun τ ↦ ‖E τ‖ / (1 - ‖E τ‖)) (𝓝 0) (𝓝 (0 / (1 - 0))) :=
    hE.div (tendsto_const_nhds.sub hE) (by norm_num)
  rw [sub_zero, zero_div] at hden
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlt1 : ∀ᶠ τ in 𝓝 (0 : ℝ), ‖E τ‖ < 1 := hE.eventually (Iio_mem_nhds zero_lt_one)
  have hltε : ∀ᶠ τ in 𝓝 (0 : ℝ), ‖E τ‖ / (1 - ‖E τ‖) < ε := hden.eventually (Iio_mem_nhds hε)
  filter_upwards [hlt1, hltε] with τ h1 h2
  rw [dist_eq_norm]
  exact (hbound τ h1).trans_lt h2

private lemma tendsto_add_one_of_norm_tendsto_zero {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [RCLike 𝕜] {E : ℝ → Matrix I I 𝕜}
    (hE : Filter.Tendsto (fun τ ↦ ‖E τ‖) (𝓝 0) (𝓝 0)) :
    Filter.Tendsto (fun τ ↦ (1 : Matrix I I 𝕜) + E τ) (𝓝 0) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hE.eventually (Iio_mem_nhds hε)] with τ hlt
  simpa [dist_eq_norm] using hlt

/-- **Small-`τ` left-preconditioned conditioning limit**: on any nonempty finite index type `I`
over `[RCLike 𝕜]`, for every `a ≠ 0` and any `M_K, P_K : Matrix I I 𝕜`,
`((1 + (τ : 𝕜) • P_K)⁻¹ * (a • 1 + (τ : 𝕜) • M_K)).l2CondNumber → 1` as `τ → 0`. -/
theorem tendsto_l2CondNumber_leftPrecond_zero {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [RCLike 𝕜] {a : 𝕜} (ha : a ≠ 0) (M_K P_K : Matrix I I 𝕜) :
    Filter.Tendsto
      (fun τ : ℝ ↦ ((1 + (τ : 𝕜) • P_K)⁻¹ * ((a : 𝕜) • 1 + (τ : 𝕜) • M_K)).l2CondNumber)
      (𝓝 0) (𝓝 1) := by
  let E₁ : ℝ → Matrix I I 𝕜 := fun τ ↦ (τ : 𝕜) • P_K
  let E₂ : ℝ → Matrix I I 𝕜 := fun τ ↦ ((τ : 𝕜) * a⁻¹) • M_K
  have hE₁_norm : Filter.Tendsto (fun τ : ℝ ↦ ‖E₁ τ‖) (𝓝 0) (𝓝 0) := by
    have hnorm : ∀ τ : ℝ, ‖E₁ τ‖ = |τ| * ‖P_K‖ := fun τ ↦ by
      dsimp only [E₁]
      rw [norm_smul, RCLike.norm_ofReal]
    simp_rw [hnorm]
    simpa using (continuous_abs.tendsto' 0 0 abs_zero).mul_const ‖P_K‖
  have hE₂_norm : Filter.Tendsto (fun τ : ℝ ↦ ‖E₂ τ‖) (𝓝 0) (𝓝 0) := by
    have hnorm : ∀ τ : ℝ, ‖E₂ τ‖ = |τ| * (‖a⁻¹‖ * ‖M_K‖) := fun τ ↦ by
      dsimp only [E₂]
      rw [norm_smul, norm_mul, RCLike.norm_ofReal, mul_assoc]
    simp_rw [hnorm]
    simpa using (continuous_abs.tendsto' 0 0 abs_zero).mul_const (‖a⁻¹‖ * ‖M_K‖)
  have hone : ‖(1 : Matrix I I 𝕜)‖ = 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    simp
  have hB_eq : ∀ τ : ℝ,
      a⁻¹ • ((1 + (τ : 𝕜) • P_K)⁻¹ * ((a : 𝕜) • 1 + (τ : 𝕜) • M_K)) =
        (1 + E₁ τ)⁻¹ * (1 + E₂ τ) := fun τ ↦ by
    dsimp only [E₁, E₂]
    rw [← Matrix.mul_smul, smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul, smul_smul,
      mul_comm a⁻¹ (τ : 𝕜)]
  have hcond_eq : ∀ τ : ℝ,
      ((1 + (τ : 𝕜) • P_K)⁻¹ * ((a : 𝕜) • 1 + (τ : 𝕜) • M_K)).l2CondNumber =
        ((1 + E₁ τ)⁻¹ * (1 + E₂ τ)).l2CondNumber := fun τ ↦ by
    rw [← hB_eq τ, l2CondNumber_smul_of_ne_zero _ (inv_ne_zero ha)]
  simp_rw [hcond_eq]
  have h1_inv : Filter.Tendsto (fun τ : ℝ ↦ (1 + E₁ τ)⁻¹) (𝓝 0) (𝓝 1) :=
    tendsto_add_inv_one_of_norm_tendsto_zero hE₁_norm
  have h2_inv : Filter.Tendsto (fun τ : ℝ ↦ (1 + E₂ τ)⁻¹) (𝓝 0) (𝓝 1) :=
    tendsto_add_inv_one_of_norm_tendsto_zero hE₂_norm
  have h1 : Filter.Tendsto (fun τ : ℝ ↦ (1 : Matrix I I 𝕜) + E₁ τ) (𝓝 0) (𝓝 1) :=
    tendsto_add_one_of_norm_tendsto_zero hE₁_norm
  have h2 : Filter.Tendsto (fun τ : ℝ ↦ (1 : Matrix I I 𝕜) + E₂ τ) (𝓝 0) (𝓝 1) :=
    tendsto_add_one_of_norm_tendsto_zero hE₂_norm
  have hB : Filter.Tendsto (fun τ : ℝ ↦ (1 + E₁ τ)⁻¹ * (1 + E₂ τ)) (𝓝 0) (𝓝 1) := by
    simpa only [Matrix.mul_one] using h1_inv.mul h2
  have hB_inv_ev :
      (fun τ : ℝ ↦ ((1 + E₁ τ)⁻¹ * (1 + E₂ τ))⁻¹) =ᶠ[𝓝 0]
        fun τ : ℝ ↦ (1 + E₂ τ)⁻¹ * (1 + E₁ τ) := by
    have hlt1 : ∀ᶠ τ in 𝓝 (0 : ℝ), ‖E₁ τ‖ < 1 := hE₁_norm.eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [hlt1] with τ hτ
    have hdet1 : IsUnit (1 + E₁ τ).det :=
      (1 + E₁ τ).isUnit_iff_isUnit_det.mp
        (isUnit_add_and_l2_opNorm_inv_le isUnit_one (by simpa [hone] using hτ)).1
    rw [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hdet1]
  have hB_inv : Filter.Tendsto (fun τ : ℝ ↦ ((1 + E₁ τ)⁻¹ * (1 + E₂ τ))⁻¹) (𝓝 0) (𝓝 1) := by
    refine Filter.Tendsto.congr' hB_inv_ev.symm ?_
    simpa only [Matrix.mul_one] using h2_inv.mul h1
  have hnorm_B : Filter.Tendsto (fun τ : ℝ ↦ ‖(1 + E₁ τ)⁻¹ * (1 + E₂ τ)‖) (𝓝 0) (𝓝 1) := by
    simpa only [hone] using hB.norm
  have hnorm_B_inv :
      Filter.Tendsto (fun τ : ℝ ↦ ‖((1 + E₁ τ)⁻¹ * (1 + E₂ τ))⁻¹‖) (𝓝 0) (𝓝 1) := by
    simpa only [hone] using hB_inv.norm
  simp_rw [l2CondNumber_def]
  simpa only [mul_one] using hnorm_B.mul hnorm_B_inv

end ConditioningLimit

/-! ### 5. Concrete `Fin 2` Witnesses -/

section Witnesses

private lemma fin_two_similarity_witnesses :
    let Q_C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1]]
    let Q_B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let Q_A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![2, 1]]
    IsUnit Q_C ∧ IsUnit Q_B ∧ IsUnit Q_A ∧
      Q_C⁻¹ = Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, -(1 / 2)]] ∧
      Q_B⁻¹ = Matrix.of ![![1, -1], ![0, 1]] ∧
      Q_A⁻¹ = Matrix.of ![![1, 0], ![-2, 1]] := by
  dsimp only
  set Q_C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1]]
  set W_C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, -(1 / 2)]]
  set Q_B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  set W_B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![0, 1]]
  set Q_A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![2, 1]]
  set W_A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-2, 1]]
  have hC1 : Q_C * W_C = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q_C, W_C, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hB1 : Q_B * W_B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q_B, W_B, Matrix.mul_apply, Fin.sum_univ_two]
  have hA1 : Q_A * W_A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q_A, W_A, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨isUnit_iff_exists.mpr ⟨W_C, hC1, mul_eq_one_comm.mp hC1⟩,
    isUnit_iff_exists.mpr ⟨W_B, hB1, mul_eq_one_comm.mp hB1⟩,
    isUnit_iff_exists.mpr ⟨W_A, hA1, mul_eq_one_comm.mp hA1⟩,
    Matrix.inv_eq_right_inv hC1, Matrix.inv_eq_right_inv hB1, Matrix.inv_eq_right_inv hA1⟩

/-- **Active `Fin 2` fast-diagonalization inverse witness**: for nontrivial diagonalizable
`2 × 2` real matrices `C = poissonTridiag 2`, `B = Matrix.of ![![2, 3], ![0, 5]]`, and
`A = Matrix.of ![![1, 0], ![-6, 4]]`, all pairwise eigenvalue sums are strictly positive,
`kroneckerSum3 C B A` is invertible, and its inverse matches the 3D fast-diagonalization formula.
-/
theorem fastDiag_fin_two_witness :
    let Q_C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1]]
    let Q_B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let Q_A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![2, 1]]
    let lam_C : Fin 2 → ℝ := ![1, 3]
    let lam_B : Fin 2 → ℝ := ![2, 5]
    let lam_A : Fin 2 → ℝ := ![1, 4]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 2]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 3], ![0, 5]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-6, 4]]
    IsUnit C ∧ IsUnit B ∧ IsUnit A ∧ IsUnit (kroneckerSum3 C B A) ∧
      (kroneckerSum3 C B A)⁻¹ =
        ((Q_C ⊗ₖ Q_B) ⊗ₖ Q_A) *
          diagonal (fun x ↦ (lam_C x.1.1 + lam_B x.1.2 + lam_A x.2)⁻¹) *
          ((Q_C⁻¹ ⊗ₖ Q_B⁻¹) ⊗ₖ Q_A⁻¹) := by
  dsimp only
  obtain ⟨hQ_C, hQ_B, hQ_A, hQ_Cinv, hQ_Binv, hQ_Ainv⟩ := fin_two_similarity_witnesses
  set Q_C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1]]
  set Q_B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  set Q_A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![2, 1]]
  set lam_C : Fin 2 → ℝ := ![1, 3]
  set lam_B : Fin 2 → ℝ := ![2, 5]
  set lam_A : Fin 2 → ℝ := ![1, 4]
  set C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 2]]
  set B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 3], ![0, 5]]
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-6, 4]]
  have hC : C = Q_C * diagonal lam_C * Q_C⁻¹ := by
    rw [hQ_Cinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, Q_C, lam_C, Matrix.mul_apply, vecMul_diagonal, Fin.sum_univ_two] <;> norm_num
  have hB : B = Q_B * diagonal lam_B * Q_B⁻¹ := by
    rw [hQ_Binv]; ext i j; (fin_cases i <;> fin_cases j <;>
      simp [B, Q_B, lam_B, Matrix.mul_apply, vecMul_diagonal, Fin.sum_univ_two]); norm_num
  have hA : A = Q_A * diagonal lam_A * Q_A⁻¹ := by
    rw [hQ_Ainv]; ext i j; (fin_cases i <;> fin_cases j <;>
      simp [A, Q_A, lam_A, Matrix.mul_apply, vecMul_diagonal, Fin.sum_univ_two]); norm_num
  have hC_unit : IsUnit C := C.isUnit_iff_isUnit_det.mpr (by rw [det_fin_two]; norm_num [C])
  have hB_unit : IsUnit B := B.isUnit_iff_isUnit_det.mpr (by rw [det_fin_two]; norm_num [B])
  have hA_unit : IsUnit A := A.isUnit_iff_isUnit_det.mpr (by rw [det_fin_two]; norm_num [A])
  have hlam : ∀ k j i : Fin 2, lam_C k + lam_B j + lam_A i ≠ 0 := fun k j i ↦ by
    fin_cases k <;> fin_cases j <;> fin_cases i <;> norm_num [lam_C, lam_B, lam_A]
  exact ⟨hC_unit, hB_unit, hA_unit,
    isUnit_kroneckerSum3_of_eig_ne_zero hQ_C hQ_B hQ_A hC hB hA hlam,
    kroneckerSum3_inv_eq_conj_diagonal hQ_C hQ_B hQ_A hC hB hA hlam⟩

/-- **Resonance singularity `Fin 2` witness**: each factor `C, B, A` is invertible, yet
`lam_C 0 + lam_B 0 + lam_A 0 = 0` forces `¬ IsUnit (kroneckerSum3 C B A)`. -/
theorem not_isUnit_kroneckerSum3_fin_two_witness :
    let Q_C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1]]
    let Q_B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let Q_A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![2, 1]]
    let lam_C : Fin 2 → ℝ := ![-3, 1]
    let lam_B : Fin 2 → ℝ := ![1, 2]
    let lam_A : Fin 2 → ℝ := ![2, 5]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Q_C * diagonal lam_C * Q_C⁻¹
    let B : Matrix (Fin 2) (Fin 2) ℝ := Q_B * diagonal lam_B * Q_B⁻¹
    let A : Matrix (Fin 2) (Fin 2) ℝ := Q_A * diagonal lam_A * Q_A⁻¹
    IsUnit C ∧ IsUnit B ∧ IsUnit A ∧ lam_C 0 + lam_B 0 + lam_A 0 = 0 ∧
      ¬ IsUnit (kroneckerSum3 C B A) := by
  dsimp only
  obtain ⟨hQ_C, hQ_B, hQ_A, -⟩ := fin_two_similarity_witnesses
  set Q_C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1]]
  set Q_B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  set Q_A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![2, 1]]
  set lam_C : Fin 2 → ℝ := ![-3, 1]
  set lam_B : Fin 2 → ℝ := ![1, 2]
  set lam_A : Fin 2 → ℝ := ![2, 5]
  set C : Matrix (Fin 2) (Fin 2) ℝ := Q_C * diagonal lam_C * Q_C⁻¹
  set B : Matrix (Fin 2) (Fin 2) ℝ := Q_B * diagonal lam_B * Q_B⁻¹
  set A : Matrix (Fin 2) (Fin 2) ℝ := Q_A * diagonal lam_A * Q_A⁻¹
  have hC_unit : IsUnit C :=
    (hQ_C.mul (isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun k ↦ by
      fin_cases k <;> norm_num [lam_C]))).mul (isUnit_nonsing_inv_iff.mpr hQ_C)
  have hB_unit : IsUnit B :=
    (hQ_B.mul (isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun j ↦ by
      fin_cases j <;> norm_num [lam_B]))).mul (isUnit_nonsing_inv_iff.mpr hQ_B)
  have hA_unit : IsUnit A :=
    (hQ_A.mul (isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ by
      fin_cases i <;> norm_num [lam_A]))).mul (isUnit_nonsing_inv_iff.mpr hQ_A)
  have hres : lam_C 0 + lam_B 0 + lam_A 0 = 0 := by norm_num [lam_C, lam_B, lam_A]
  have hnot : ¬ IsUnit (kroneckerSum3 C B A) := by
    rw [isUnit_kroneckerSum3_iff_eig_ne_zero hQ_C hQ_B hQ_A rfl rfl rfl]
    intro hall
    exact hall 0 0 0 hres
  exact ⟨hC_unit, hB_unit, hA_unit, hres, hnot⟩

/-- Combined non-vacuity and sharpness witness on `Fin 2` separating nonsingular and resonant
3-factor Kronecker sums of invertible factors. -/
theorem exists_fastDiag_fin_two_witnesses :
    (∃ C B A : Matrix (Fin 2) (Fin 2) ℝ,
      IsUnit C ∧ IsUnit B ∧ IsUnit A ∧ IsUnit (kroneckerSum3 C B A)) ∧
    (∃ C B A : Matrix (Fin 2) (Fin 2) ℝ,
      IsUnit C ∧ IsUnit B ∧ IsUnit A ∧ ¬ IsUnit (kroneckerSum3 C B A)) := by
  obtain ⟨hC₁, hB₁, hA₁, hK₁, -⟩ := fastDiag_fin_two_witness
  obtain ⟨hC₂, hB₂, hA₂, -, hK₂⟩ := not_isUnit_kroneckerSum3_fin_two_witness
  exact ⟨⟨_, _, _, hC₁, hB₁, hA₁, hK₁⟩, ⟨_, _, _, hC₂, hB₂, hA₂, hK₂⟩⟩

end Witnesses

end Matrix
