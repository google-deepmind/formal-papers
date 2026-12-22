module

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Kronecker Rearrangement Operators, Block Vectorization, and Kronecker Rank

This module develops the linear-algebraic and Frobenius-isometric theory of the two-factor and
three-factor Kronecker rearrangement operators (`Matrix.kroneckerRearrange` and
`Matrix.kroneckerRearrange3`), block vectorization (`Matrix.vecb`), Kronecker rank
(`Matrix.kroneckerRank`), and the exact relation between partial-trace eigenvalue equations and
rearranged eigenvectors.

## Main declarations

* `Matrix.kroneckerRearrange`, `Matrix.kroneckerRearrange_kronecker`,
  `Matrix.kroneckerRearrange_mul_kronecker`, `Matrix.kroneckerRearrange_eq_sum_single`,
  `Matrix.frobeniusNorm_kroneckerRearrange`: two-factor rearrangement operator, Kronecker
  product transformation, and Frobenius norm preservation.
* `Matrix.vecb`, `Matrix.vecbLinearEquiv`, `Matrix.dotProduct_vecb`, `Matrix.vecb_mul_mul`:
  block vectorization operator, inner-product preservation, and block product rule.
* `Matrix.kroneckerRearrange3`, `Matrix.kroneckerRearrange3_kronecker`,
  `Matrix.frobeniusNorm_kroneckerRearrange3`: three-factor rearrangement operator and Frobenius norm
  preservation.
* `Matrix.kroneckerRank`, `Matrix.kroneckerRank_le_iff`,
  `Matrix.kroneckerRank_eq_rank_kroneckerRearrange`: Kronecker rank over commutative semirings and
  identification with `rank (kroneckerRearrange ... X)` over fields.
* `Matrix.vec_partialTraceLeft_mul_kronecker_one`,
  `Matrix.partialTraceLeft_mul_kronecker_one_eq_smul_iff`,
  `Matrix.partialTraceLeft_mul_transpose_kronecker_one_eq_smul_iff`,
  `Matrix.exists_partialTraceLeft_eigenvector_iff_exists_eigenvector`: partial-trace vectorization
  and eigenpair characterization via `Matrix.kroneckerRearrange` and `Matrix.kroneckerComm`.
* `Matrix.rank_kronecker_sum_fin_two`, `Matrix.kroneckerRank_sum_fin_two`,
  `Matrix.swapPartialTrace_witness_fin_two`: concrete `Fin 2` witnesses.

## References

* Rongbiao Thomas Wang, Chi-Kwong Li, Lek-Heng Lim, *Generalized matrix nearness problems II*,
  arXiv:2605.30181 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open scoped Kronecker

/-! ### 1. Two-Factor Rearrangement Operator and Block Vectorization -/

section KroneckerRearrange

/-- The two-factor Kronecker rearrangement operator
`R : Matrix (m₁ × m₂) (n₁ × n₂) R ≃ₗ[R] Matrix (n₂ × m₂) (n₁ × m₁) R`,
defined entrywise by `R X (j₂, i₂) (j₁, i₁) = X (i₁, i₂) (j₁, j₂)`.
On rank-one Kronecker products over a commutative semiring, `R (Y ⊗ₖ Z) = vecMulVec Z.vec Y.vec`.
-/
def kroneckerRearrange (R m₁ m₂ n₁ n₂ : Type*) [Semiring R] :
    Matrix (m₁ × m₂) (n₁ × n₂) R ≃ₗ[R] Matrix (n₂ × m₂) (n₁ × m₁) R where
  toFun X := Matrix.of fun j₂i₂ j₁i₁ ↦ X (j₁i₁.2, j₂i₂.2) (j₁i₁.1, j₂i₂.1)
  invFun Y := Matrix.of fun i₁₂ j₁₂ ↦ Y (j₁₂.2, i₁₂.2) (j₁₂.1, i₁₂.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

section Basic
variable {R m₁ m₂ n₁ n₂ : Type*} [Semiring R]

/-- Definitional expansion of `Matrix.kroneckerRearrange`. -/
theorem kroneckerRearrange_def (X : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    kroneckerRearrange R m₁ m₂ n₁ n₂ X =
      Matrix.of fun j₂i₂ j₁i₁ ↦ X (j₁i₁.2, j₂i₂.2) (j₁i₁.1, j₂i₂.1) := rfl

@[simp, grind =]
theorem kroneckerRearrange_apply (X : Matrix (m₁ × m₂) (n₁ × n₂) R)
    (j₂ : n₂) (i₂ : m₂) (j₁ : n₁) (i₁ : m₁) :
    kroneckerRearrange R m₁ m₂ n₁ n₂ X (j₂, i₂) (j₁, i₁) = X (i₁, i₂) (j₁, j₂) := rfl

@[simp, grind =]
theorem kroneckerRearrange_symm_apply (Y : Matrix (n₂ × m₂) (n₁ × m₁) R)
    (i₁ : m₁) (i₂ : m₂) (j₁ : n₁) (j₂ : n₂) :
    (kroneckerRearrange R m₁ m₂ n₁ n₂).symm Y (i₁, i₂) (j₁, j₂) = Y (j₂, i₂) (j₁, i₁) := rfl

@[simp]
theorem kroneckerRearrange_zero :
    kroneckerRearrange R m₁ m₂ n₁ n₂ 0 = 0 := map_zero _

end Basic

section CommSemiring
variable {R m₁ m₂ n₁ n₂ : Type*} [CommSemiring R]

/-- On a Kronecker product `Y ⊗ₖ Z`, `kroneckerRearrange` yields the outer product
`vecMulVec Z.vec Y.vec`. -/
@[simp, grind =]
theorem kroneckerRearrange_kronecker (Y : Matrix m₁ n₁ R) (Z : Matrix m₂ n₂ R) :
    kroneckerRearrange R m₁ m₂ n₁ n₂ (Y ⊗ₖ Z) = vecMulVec Z.vec Y.vec := by
  ext ⟨j₂, i₂⟩ ⟨j₁, i₁⟩
  simp [kroneckerRearrange_apply, vecMulVec_apply, mul_comm]

/-- Explicit block-basis expansion of `kroneckerRearrange` as a double sum over
`vecMulVec (X.submatrix (i₁, ·) (j₁, ·)).vec (single i₁ j₁ 1).vec`. -/
theorem kroneckerRearrange_eq_sum_single [Fintype m₁] [Fintype n₁]
    [DecidableEq m₁] [DecidableEq n₁] (X : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    kroneckerRearrange R m₁ m₂ n₁ n₂ X =
      ∑ i₁ : m₁, ∑ j₁ : n₁,
        vecMulVec (X.submatrix (i₁, ·) (j₁, ·)).vec (Matrix.single i₁ j₁ (1 : R)).vec := by
  ext ⟨j₂, i₂⟩ ⟨j₁', i₁'⟩
  simp only [kroneckerRearrange_apply, Matrix.sum_apply, vecMulVec_apply]
  rw [Finset.sum_eq_single i₁' (fun a _ ha ↦ by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single j₁' (fun b _ hb ↦ by simp [hb]) (by simp)]
  simp

/-- Every block matrix expands as a double sum of Kronecker products of matrix units with its
blocks. -/
private lemma eq_sum_single_kronecker [Fintype m₁] [Fintype n₁] [DecidableEq m₁] [DecidableEq n₁]
    (X : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    X = ∑ i₁ : m₁, ∑ j₁ : n₁,
      Matrix.single i₁ j₁ (1 : R) ⊗ₖ X.submatrix (i₁, ·) (j₁, ·) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.sum_apply, kronecker_apply, Matrix.single_apply, submatrix_apply]
  rw [Finset.sum_eq_single a₁ (fun a _ ha ↦ by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single b₁ (fun b _ hb ↦ by simp [hb]) (by simp)]
  simp

/-- Two-sided Kronecker multiplication under `kroneckerRearrange`:
`R ((B₁ ⊗ₖ B₂) * X * (C₁ ⊗ₖ C₂)) = (C₂ᵀ ⊗ₖ B₂) * R X * (C₁ ⊗ₖ B₁ᵀ)`. -/
theorem kroneckerRearrange_mul_kronecker {p₁ p₂ q₁ q₂ : Type*}
    [Fintype p₁] [Fintype p₂] [Fintype q₁] [Fintype q₂]
    (B₁ : Matrix m₁ p₁ R) (B₂ : Matrix m₂ p₂ R) (X : Matrix (p₁ × p₂) (q₁ × q₂) R)
    (C₁ : Matrix q₁ n₁ R) (C₂ : Matrix q₂ n₂ R) :
    kroneckerRearrange R m₁ m₂ n₁ n₂ ((B₁ ⊗ₖ B₂) * X * (C₁ ⊗ₖ C₂)) =
      (C₂ᵀ ⊗ₖ B₂) * kroneckerRearrange R p₁ p₂ q₁ q₂ X * (C₁ ⊗ₖ B₁ᵀ) := by
  ext ⟨j₂, i₂⟩ ⟨j₁, i₁⟩
  simp only [kroneckerRearrange_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let e : ((q₁ × q₂) × (p₁ × p₂)) ≃ ((q₁ × p₁) × (q₂ × p₂)) :=
    { toFun := fun x ↦ ⟨⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩⟩
      invFun := fun y ↦ ⟨⟨y.1.1, y.2.1⟩, ⟨y.1.2, y.2.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  refine Fintype.sum_equiv e
    (fun x : (q₁ × q₂) × (p₁ × p₂) ↦
      (B₁ ⊗ₖ B₂) (i₁, i₂) x.2 * X x.2 x.1 * ((C₁ ⊗ₖ C₂) x.1 (j₁, j₂)))
    (fun y : (q₁ × p₁) × (q₂ × p₂) ↦
      (C₂ᵀ ⊗ₖ B₂) (j₂, i₂) y.2 * kroneckerRearrange R p₁ p₂ q₁ q₂ X y.2 y.1 *
        ((C₁ ⊗ₖ B₁ᵀ) y.1 (j₁, i₁)))
    fun ⟨⟨l₁, l₂⟩, ⟨k₁, k₂⟩⟩ ↦ ?_
  simp only [e, Equiv.coe_fn_mk, kronecker_apply, transpose_apply, kroneckerRearrange_apply]
  ring

end CommSemiring

section Frobenius
open scoped Matrix.Norms.Frobenius

/-- `kroneckerRearrange` preserves the Frobenius norm over any `NormedRing` scalar type
(in particular `ℝ` and `ℂ`). -/
@[simp, grind =]
theorem frobeniusNorm_kroneckerRearrange {R m₁ m₂ n₁ n₂ : Type*}
    [NormedRing R] [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (X : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    ‖kroneckerRearrange R m₁ m₂ n₁ n₂ X‖ = ‖X‖ := by
  let e : ((n₂ × m₂) × (n₁ × m₁)) ≃ ((m₁ × m₂) × (n₁ × n₂)) :=
    { toFun := fun x ↦ ⟨⟨x.2.2, x.1.2⟩, ⟨x.2.1, x.1.1⟩⟩
      invFun := fun y ↦ ⟨⟨y.2.2, y.1.2⟩, ⟨y.2.1, y.1.1⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  simp only [Matrix.frobenius_norm_def, Fintype.sum_prod_type]
  congr 1
  have hsum :
      (∑ x : ((n₂ × m₂) × (n₁ × m₁)), ‖kroneckerRearrange R m₁ m₂ n₁ n₂ X x.1 x.2‖ ^ 2) =
      ∑ y : ((m₁ × m₂) × (n₁ × n₂)), ‖X y.1 y.2‖ ^ 2 :=
    Fintype.sum_equiv e
      (fun x ↦ ‖kroneckerRearrange R m₁ m₂ n₁ n₂ X x.1 x.2‖ ^ 2)
      (fun y ↦ ‖X y.1 y.2‖ ^ 2) fun _ ↦ rfl
  simpa [Fintype.sum_prod_type] using hsum

end Frobenius

section VecbDefs

/-- Block vectorization `vecb(X) = vec(kroneckerRearrange X)`. -/
def vecb (R m₁ m₂ n₁ n₂ : Type*) [Semiring R] (X : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    (n₁ × m₁) × (n₂ × m₂) → R :=
  (kroneckerRearrange R m₁ m₂ n₁ n₂ X).vec

/-- Block vectorization bundled as an `R`-linear equivalence. -/
def vecbLinearEquiv (R m₁ m₂ n₁ n₂ : Type*) [Semiring R] :
    Matrix (m₁ × m₂) (n₁ × n₂) R ≃ₗ[R] ((n₁ × m₁) × (n₂ × m₂) → R) :=
  (kroneckerRearrange R m₁ m₂ n₁ n₂).trans (vecLinearEquiv R)

end VecbDefs

section Vecb
variable {R m₁ m₂ n₁ n₂ : Type*} [Semiring R]

/-- Definitional expansion of `Matrix.vecb`. -/
theorem vecb_def (X : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    vecb R m₁ m₂ n₁ n₂ X = (kroneckerRearrange R m₁ m₂ n₁ n₂ X).vec := rfl

@[simp, grind =]
theorem vecb_apply (X : Matrix (m₁ × m₂) (n₁ × n₂) R) (j₁ : n₁) (i₁ : m₁) (j₂ : n₂) (i₂ : m₂) :
    vecb R m₁ m₂ n₁ n₂ X ((j₁, i₁), (j₂, i₂)) = X (i₁, i₂) (j₁, j₂) := rfl

/-- Definitional expansion of `Matrix.vecbLinearEquiv`. -/
theorem vecbLinearEquiv_def :
    vecbLinearEquiv R m₁ m₂ n₁ n₂ =
      (kroneckerRearrange R m₁ m₂ n₁ n₂).trans (vecLinearEquiv R) := rfl

@[simp, grind =]
theorem vecbLinearEquiv_apply (X : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    vecbLinearEquiv R m₁ m₂ n₁ n₂ X = vecb R m₁ m₂ n₁ n₂ X := by
  rw [vecbLinearEquiv_def, LinearEquiv.trans_apply, vecLinearEquiv_apply, vecb_def]

/-- `vecb` preserves the Frobenius trace inner product: `vecb X ⬝ᵥ vecb Y = (Xᵀ * Y).trace`. -/
theorem dotProduct_vecb [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (X Y : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    vecb R m₁ m₂ n₁ n₂ X ⬝ᵥ vecb R m₁ m₂ n₁ n₂ Y = (Xᵀ * Y).trace := by
  simp only [dotProduct, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply]
  rw [← Fintype.sum_prod_type']
  let e : ((n₁ × m₁) × (n₂ × m₂)) ≃ ((n₁ × n₂) × (m₁ × m₂)) :=
    { toFun := fun x ↦ ⟨⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩⟩
      invFun := fun y ↦ ⟨⟨y.1.1, y.2.1⟩, ⟨y.1.2, y.2.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  exact Fintype.sum_equiv e
    (fun x : (n₁ × m₁) × (n₂ × m₂) ↦ vecb R m₁ m₂ n₁ n₂ X x * vecb R m₁ m₂ n₁ n₂ Y x)
    (fun y : (n₁ × n₂) × (m₁ × m₂) ↦ X y.2 y.1 * Y y.2 y.1)
    fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

end Vecb

section VecbMul

/-- Block vectorization of a matrix product `B * X * C` over a commutative semiring. -/
theorem vecb_mul_mul {R m₁ m₂ p₁ p₂ q₁ q₂ n₁ n₂ : Type*} [CommSemiring R]
    [Fintype m₁] [Fintype p₁] [Fintype q₁] [Fintype n₁]
    [Finite m₂] [Fintype p₂] [Fintype q₂] [Finite n₂]
    [DecidableEq m₁] [DecidableEq p₁] [DecidableEq q₁] [DecidableEq n₁]
    (B : Matrix (m₁ × m₂) (p₁ × p₂) R) (X : Matrix (p₁ × p₂) (q₁ × q₂) R)
    (C : Matrix (q₁ × q₂) (n₁ × n₂) R) :
    vecb R m₁ m₂ n₁ n₂ (B * X * C) =
      (∑ l : p₁, ∑ k : m₁, ∑ j : n₁, ∑ i : q₁,
        (Matrix.single j i (1 : R) ⊗ₖ Matrix.single k l (1 : R)) ⊗ₖ
          ((C.submatrix (i, ·) (j, ·))ᵀ ⊗ₖ B.submatrix (k, ·) (l, ·))) *ᵥ
        vecb R p₁ p₂ q₁ q₂ X := by
  cases nonempty_fintype m₂
  cases nonempty_fintype n₂
  have hB : B = ∑ k : m₁, ∑ l : p₁,
      Matrix.single k l (1 : R) ⊗ₖ B.submatrix (k, ·) (l, ·) :=
    eq_sum_single_kronecker B
  have hC : C = ∑ i : q₁, ∑ j : n₁,
      Matrix.single i j (1 : R) ⊗ₖ C.submatrix (i, ·) (j, ·) :=
    eq_sum_single_kronecker C
  conv_lhs =>
    rw [hB, hC, Matrix.sum_mul, Matrix.mul_sum]
    simp only [Matrix.sum_mul, Matrix.mul_sum, vecb_def, map_sum, vec_sum]
  simp only [sum_mulVec]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let e : (((q₁ × n₁) × m₁) × p₁) ≃ (((p₁ × m₁) × n₁) × q₁) :=
    { toFun := fun x ↦ ⟨⟨⟨x.2, x.1.2⟩, x.1.1.2⟩, x.1.1.1⟩
      invFun := fun y ↦ ⟨⟨⟨y.2, y.1.2⟩, y.1.1.2⟩, y.1.1.1⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl }
  refine Fintype.sum_equiv e
    (fun x : ((q₁ × n₁) × m₁) × p₁ ↦
      (kroneckerRearrange R m₁ m₂ n₁ n₂
        ((Matrix.single x.1.2 x.2 (1 : R) ⊗ₖ B.submatrix (x.1.2, ·) (x.2, ·)) * X *
          (Matrix.single x.1.1.1 x.1.1.2 (1 : R) ⊗ₖ
            C.submatrix (x.1.1.1, ·) (x.1.1.2, ·)))).vec)
    (fun y : ((p₁ × m₁) × n₁) × q₁ ↦
      ((Matrix.single y.1.2 y.2 (1 : R) ⊗ₖ Matrix.single y.1.1.2 y.1.1.1 (1 : R)) ⊗ₖ
        ((C.submatrix (y.2, ·) (y.1.2, ·))ᵀ ⊗ₖ B.submatrix (y.1.1.2, ·) (y.1.1.1, ·))) *ᵥ
        vecb R p₁ p₂ q₁ q₂ X)
    fun ⟨⟨⟨i, j⟩, k⟩, l⟩ ↦ ?_
  simp only [e, Equiv.coe_fn_mk]
  rw [← vecb_def, vecb_def, kroneckerRearrange_mul_kronecker]
  have hs : Matrix.single i j (1 : R) = (Matrix.single j i (1 : R))ᵀ := by
    ext a b
    simp [Matrix.single_apply, and_comm]
  rw [hs, ← transpose_kronecker, ← kronecker_mulVec_vec]
  rfl

end VecbMul

end KroneckerRearrange

/-! ### 2. Three-Factor Rearrangement Operator -/

section KroneckerRearrange3

/-- The three-factor Kronecker rearrangement operator
`R₃ : Matrix ((m₁ × p) × m₂) ((n₁ × q) × n₂) R ≃ₗ[R] Matrix ((n₁ × n₂) × (m₁ × m₂)) (q × p) R`,
satisfying `R₃ (Y ⊗ₖ X ⊗ₖ Z) = vecMulVec (Y ⊗ₖ Z).vec X.vec` over any commutative semiring `R`.
-/
def kroneckerRearrange3 (R m₁ p m₂ n₁ q n₂ : Type*) [Semiring R] :
    Matrix ((m₁ × p) × m₂) ((n₁ × q) × n₂) R ≃ₗ[R]
      Matrix ((n₁ × n₂) × (m₁ × m₂)) (q × p) R where
  toFun A := Matrix.of fun j₁₂i₁₂ jpi_p ↦
    A ((j₁₂i₁₂.2.1, jpi_p.2), j₁₂i₁₂.2.2) ((j₁₂i₁₂.1.1, jpi_p.1), j₁₂i₁₂.1.2)
  invFun M := Matrix.of fun i₁pi₂ j₁qj₂ ↦
    M ((j₁qj₂.1.1, j₁qj₂.2), (i₁pi₂.1.1, i₁pi₂.2)) (j₁qj₂.1.2, i₁pi₂.1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

section Basic3
variable {R m₁ p m₂ n₁ q n₂ : Type*} [Semiring R]

/-- Definitional expansion of `Matrix.kroneckerRearrange3`. -/
theorem kroneckerRearrange3_def (A : Matrix ((m₁ × p) × m₂) ((n₁ × q) × n₂) R) :
    kroneckerRearrange3 R m₁ p m₂ n₁ q n₂ A =
      Matrix.of fun j₁₂i₁₂ jpi_p ↦
        A ((j₁₂i₁₂.2.1, jpi_p.2), j₁₂i₁₂.2.2) ((j₁₂i₁₂.1.1, jpi_p.1), j₁₂i₁₂.1.2) := rfl

@[simp, grind =]
theorem kroneckerRearrange3_apply (A : Matrix ((m₁ × p) × m₂) ((n₁ × q) × n₂) R)
    (j₁ : n₁) (j₂ : n₂) (i₁ : m₁) (i₂ : m₂) (jq : q) (ip : p) :
    kroneckerRearrange3 R m₁ p m₂ n₁ q n₂ A ((j₁, j₂), (i₁, i₂)) (jq, ip) =
      A ((i₁, ip), i₂) ((j₁, jq), j₂) := rfl

@[simp, grind =]
theorem kroneckerRearrange3_symm_apply (M : Matrix ((n₁ × n₂) × (m₁ × m₂)) (q × p) R)
    (i₁ : m₁) (ip : p) (i₂ : m₂) (j₁ : n₁) (jq : q) (j₂ : n₂) :
    (kroneckerRearrange3 R m₁ p m₂ n₁ q n₂).symm M ((i₁, ip), i₂) ((j₁, jq), j₂) =
      M ((j₁, j₂), (i₁, i₂)) (jq, ip) := rfl

end Basic3

/-- On a three-factor Kronecker product `(Y ⊗ₖ X) ⊗ₖ Z`, `kroneckerRearrange3` produces the
outer product `vecMulVec (Y ⊗ₖ Z).vec X.vec`. -/
@[simp, grind =]
theorem kroneckerRearrange3_kronecker {R m₁ p m₂ n₁ q n₂ : Type*} [CommSemiring R]
    (Y : Matrix m₁ n₁ R) (X : Matrix p q R) (Z : Matrix m₂ n₂ R) :
    kroneckerRearrange3 R m₁ p m₂ n₁ q n₂ ((Y ⊗ₖ X) ⊗ₖ Z) =
      vecMulVec (Y ⊗ₖ Z).vec X.vec := by
  ext ⟨⟨j₁, j₂⟩, ⟨i₁, i₂⟩⟩ ⟨jq, ip⟩
  simp [kroneckerRearrange3_apply, vecMulVec_apply, mul_comm, mul_left_comm]

section Frobenius3
open scoped Matrix.Norms.Frobenius

/-- `kroneckerRearrange3` preserves the Frobenius norm. -/
@[simp, grind =]
theorem frobeniusNorm_kroneckerRearrange3 {R m₁ p m₂ n₁ q n₂ : Type*}
    [NormedRing R]
    [Fintype m₁] [Fintype p] [Fintype m₂] [Fintype n₁] [Fintype q] [Fintype n₂]
    (A : Matrix ((m₁ × p) × m₂) ((n₁ × q) × n₂) R) :
    ‖kroneckerRearrange3 R m₁ p m₂ n₁ q n₂ A‖ = ‖A‖ := by
  let e : ((n₁ × n₂) × (m₁ × m₂)) × (q × p) ≃ ((m₁ × p) × m₂) × ((n₁ × q) × n₂) :=
    { toFun := fun x ↦ ⟨⟨⟨x.1.2.1, x.2.2⟩, x.1.2.2⟩, ⟨⟨x.1.1.1, x.2.1⟩, x.1.1.2⟩⟩
      invFun := fun y ↦ ⟨⟨⟨y.2.1.1, y.2.2⟩, ⟨y.1.1.1, y.1.2⟩⟩, ⟨y.2.1.2, y.1.1.2⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl }
  simp only [Matrix.frobenius_norm_def, Fintype.sum_prod_type]
  congr 1
  have hsum :
      (∑ x : ((n₁ × n₂) × (m₁ × m₂)) × (q × p),
        ‖kroneckerRearrange3 R m₁ p m₂ n₁ q n₂ A x.1 x.2‖ ^ 2) =
      ∑ y : ((m₁ × p) × m₂) × ((n₁ × q) × n₂), ‖A y.1 y.2‖ ^ 2 :=
    Fintype.sum_equiv e
      (fun x ↦ ‖kroneckerRearrange3 R m₁ p m₂ n₁ q n₂ A x.1 x.2‖ ^ 2)
      (fun y ↦ ‖A y.1 y.2‖ ^ 2) fun _ ↦ rfl
  simpa [Fintype.sum_prod_type] using hsum

end Frobenius3

end KroneckerRearrange3

/-! ### 3. Kronecker Rank and Partial-Trace Eigenvalue Equivalence -/

section KroneckerRank

/-- Every block matrix `X : Matrix (m₁ × m₂) (n₁ × n₂) R` admits a finite Kronecker-sum
representation `X = ∑ k : Fin r, Y k ⊗ₖ Z k` of length at most `Nat.card m₁ * Nat.card n₁`. -/
theorem exists_eq_sum_kronecker {R m₁ m₂ n₁ n₂ : Type*} [CommSemiring R]
    [Finite m₁] [Finite n₁] (X : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    ∃ (r : ℕ) (Y : Fin r → Matrix m₁ n₁ R) (Z : Fin r → Matrix m₂ n₂ R),
      X = ∑ k : Fin r, Y k ⊗ₖ Z k := by
  classical
  cases nonempty_fintype m₁
  cases nonempty_fintype n₁
  let e : m₁ × n₁ ≃ Fin (Fintype.card (m₁ × n₁)) := Fintype.equivFin (m₁ × n₁)
  refine ⟨Fintype.card (m₁ × n₁),
    fun k ↦ Matrix.single (e.symm k).1 (e.symm k).2 (1 : R),
    fun k ↦ X.submatrix ((e.symm k).1, ·) ((e.symm k).2, ·), ?_⟩
  conv_lhs => rw [eq_sum_single_kronecker X]
  rw [← Fintype.sum_prod_type']
  dsimp only
  refine Fintype.sum_equiv e
    (fun ij : m₁ × n₁ ↦ Matrix.single ij.1 ij.2 (1 : R) ⊗ₖ X.submatrix (ij.1, ·) (ij.2, ·))
    (fun k : Fin (Fintype.card (m₁ × n₁)) ↦
      Matrix.single (e.symm k).1 (e.symm k).2 (1 : R) ⊗ₖ
        X.submatrix ((e.symm k).1, ·) ((e.symm k).2, ·))
    fun ij ↦ ?_
  simp only [Equiv.symm_apply_apply]

/-- The **Kronecker rank** `rank_⊗(X)` of a partitioned matrix `X : Matrix (m₁ × m₂) (n₁ × n₂) R`:
the minimum `r : ℕ` such that `X` is a sum of `r` Kronecker products `Y_k ⊗ₖ Z_k`. -/
noncomputable def kroneckerRank {R m₁ m₂ n₁ n₂ : Type*} [CommSemiring R]
    [Finite m₁] [Finite n₁] (X : Matrix (m₁ × m₂) (n₁ × n₂) R) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_eq_sum_kronecker X)

section KroneckerRankAPI
variable {R m₁ m₂ n₁ n₂ : Type*} [CommSemiring R] [Finite m₁] [Finite n₁]

/-- Definitional expansion of `Matrix.kroneckerRank`. -/
theorem kroneckerRank_def (X : Matrix (m₁ × m₂) (n₁ × n₂) R) :
    kroneckerRank X = @Nat.find _ (Classical.decPred _) (exists_eq_sum_kronecker X) := rfl

/-- Characterization of `kroneckerRank X ≤ r`: `X` is a sum of `r` Kronecker products
`Y k ⊗ₖ Z k`. -/
theorem kroneckerRank_le_iff {X : Matrix (m₁ × m₂) (n₁ × n₂) R} {r : ℕ} :
    kroneckerRank X ≤ r ↔
      ∃ (Y : Fin r → Matrix m₁ n₁ R) (Z : Fin r → Matrix m₂ n₂ R),
        X = ∑ k : Fin r, Y k ⊗ₖ Z k := by
  rw [kroneckerRank_def]
  constructor
  · intro hle
    set r₀ := @Nat.find _ (Classical.decPred _) (exists_eq_sum_kronecker X)
    obtain ⟨Y₀, Z₀, hX⟩ := @Nat.find_spec _ (Classical.decPred _) (exists_eq_sum_kronecker X)
    have hr₀ : r₀ ≤ r := hle
    refine ⟨fun k ↦ if hk : k.val < r₀ then Y₀ ⟨k.val, hk⟩ else 0,
      fun k ↦ if hk : k.val < r₀ then Z₀ ⟨k.val, hk⟩ else 0, ?_⟩
    conv_lhs => rw [hX]
    symm
    have hterm : ∀ k : Fin r,
        (if hk : k.val < r₀ then Y₀ ⟨k.val, hk⟩ else 0) ⊗ₖ
          (if hk : k.val < r₀ then Z₀ ⟨k.val, hk⟩ else 0) =
        if hk : k.val < r₀ then Y₀ ⟨k.val, hk⟩ ⊗ₖ Z₀ ⟨k.val, hk⟩ else 0 := by
      intro k
      split_ifs
      · rfl
      · exact Matrix.zero_kronecker _
    simp_rw [hterm]
    rw [← Finset.sum_subset (Finset.filter_subset (fun k : Fin r ↦ k.val < r₀) Finset.univ)]
    · refine Finset.sum_bij (fun k hk ↦ ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a₁ _ a₂ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun b _ ↦ ⟨⟨b.val, Nat.lt_of_lt_of_le b.isLt hr₀⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩)
        (fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2])
    · intro k _ hk
      simp [Finset.mem_filter] at hk
      simp [hk]
  · rintro ⟨Y, Z, hX⟩
    exact @Nat.find_min' _ (Classical.decPred _) (exists_eq_sum_kronecker X) r ⟨Y, Z, hX⟩

end KroneckerRankAPI

private lemma rank_sum_fin_le {K α β : Type*} [Field K] [Finite β]
    (s : ℕ) (f : Fin s → Matrix α β K) :
    (∑ k : Fin s, f k).rank ≤ ∑ k : Fin s, (f k).rank := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_right (ih _) _)

/-- Over any field `K`, the Kronecker rank of `X` equals the matrix rank of
`kroneckerRearrange K m₁ m₂ n₁ n₂ X`. -/
theorem kroneckerRank_eq_rank_kroneckerRearrange {K m₁ m₂ n₁ n₂ : Type*} [Field K]
    [Finite m₁] [Finite m₂] [Finite n₁] [Finite n₂]
    (X : Matrix (m₁ × m₂) (n₁ × n₂) K) :
    kroneckerRank X = (kroneckerRearrange K m₁ m₂ n₁ n₂ X).rank := by
  cases nonempty_fintype m₂
  cases nonempty_fintype n₂
  apply le_antisymm
  · rw [kroneckerRank_le_iff]
    set M := kroneckerRearrange K m₁ m₂ n₁ n₂ X
    obtain ⟨L, R, hLR⟩ := M.exists_eq_mul_fin_rank
    refine ⟨fun k ↦ (vecLinearEquiv K).symm (fun b ↦ R k b),
      fun k ↦ (vecLinearEquiv K).symm (fun a ↦ L a k), ?_⟩
    apply (kroneckerRearrange K m₁ m₂ n₁ n₂).injective
    rw [map_sum]
    simp only [kroneckerRearrange_kronecker, vec_vecLinearEquiv_symm]
    have hM : M = ∑ k : Fin M.rank, vecMulVec (fun a ↦ L a k) (fun b ↦ R k b) := by
      conv_lhs => rw [hLR]
      ext a b
      simp [Matrix.mul_apply, vecMulVec_apply, Matrix.sum_apply]
    exact hM
  · rw [kroneckerRank_def]
    set r₀ := @Nat.find _ (Classical.decPred _) (exists_eq_sum_kronecker X)
    obtain ⟨Y₀, Z₀, hX⟩ := @Nat.find_spec _ (Classical.decPred _) (exists_eq_sum_kronecker X)
    rw [hX, map_sum]
    simp only [kroneckerRearrange_kronecker]
    calc (∑ k : Fin r₀, vecMulVec (Z₀ k).vec (Y₀ k).vec).rank
        ≤ ∑ k : Fin r₀, (vecMulVec (Z₀ k).vec (Y₀ k).vec).rank := rank_sum_fin_le r₀ _
      _ ≤ ∑ _k : Fin r₀, 1 := Finset.sum_le_sum fun k _ ↦ Matrix.rank_vecMulVec_le _ _
      _ = r₀ := by simp

section PartialTrace
variable {R p : Type*} [CommSemiring R] [Fintype p] [DecidableEq p]

/-- Vectorization identity for the left partial trace:
`vec (tr_L (X * (W ⊗ₖ 1))) = R(X) *ᵥ vec(Wᵀ) = (R(X) * K_{p,p}) *ᵥ vec(W)`. -/
theorem vec_partialTraceLeft_mul_kronecker_one
    (X : Matrix (p × p) (p × p) R) (W : Matrix p p R) :
    (partialTraceLeft (X * (W ⊗ₖ (1 : Matrix p p R)))).vec =
      kroneckerRearrange R p p p p X *ᵥ Wᵀ.vec ∧
    (partialTraceLeft (X * (W ⊗ₖ (1 : Matrix p p R)))).vec =
      (kroneckerRearrange R p p p p X * kroneckerComm R p p) *ᵥ W.vec := by
  have h₁ : (partialTraceLeft (X * (W ⊗ₖ (1 : Matrix p p R)))).vec =
      kroneckerRearrange R p p p p X *ᵥ Wᵀ.vec := by
    ext ⟨j₂, i₂⟩
    change partialTraceLeft (X * (W ⊗ₖ (1 : Matrix p p R))) i₂ j₂ =
      (kroneckerRearrange R p p p p X *ᵥ Wᵀ.vec) (j₂, i₂)
    simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kronecker_apply, Matrix.one_apply, mulVec, dotProduct, kroneckerRearrange_apply]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    change ∑ x : p, X (l, i₂) (k, x) * (W k l * if x = j₂ then (1 : R) else 0) =
      X (l, i₂) (k, j₂) * W k l
    simp [mul_comm]
  refine ⟨h₁, ?_⟩
  rw [h₁, ← mulVec_mulVec, kroneckerComm_mulVec_vec]

/-- Left partial-trace eigenpair equivalence:
`tr_L (X * (W ⊗ₖ 1)) = c • W` iff `(R(X) * K_{p,p}) *ᵥ vec(W) = c • vec(W)`. -/
theorem partialTraceLeft_mul_kronecker_one_eq_smul_iff
    (X : Matrix (p × p) (p × p) R) (W : Matrix p p R) (c : R) :
    partialTraceLeft (X * (W ⊗ₖ (1 : Matrix p p R))) = c • W ↔
      (kroneckerRearrange R p p p p X * kroneckerComm R p p) *ᵥ W.vec = c • W.vec := by
  constructor
  · intro h
    rw [← (vec_partialTraceLeft_mul_kronecker_one X W).2, h, vec_smul]
  · intro h
    apply vec_inj.mp
    rw [(vec_partialTraceLeft_mul_kronecker_one X W).2, vec_smul]
    exact h

/-- Transposed left partial-trace eigenpair equivalence:
`tr_L (X * (Wᵀ ⊗ₖ 1)) = c • W` iff `R(X) *ᵥ vec(W) = c • vec(W)`. -/
theorem partialTraceLeft_mul_transpose_kronecker_one_eq_smul_iff
    (X : Matrix (p × p) (p × p) R) (W : Matrix p p R) (c : R) :
    partialTraceLeft (X * (Wᵀ ⊗ₖ (1 : Matrix p p R))) = c • W ↔
      kroneckerRearrange R p p p p X *ᵥ W.vec = c • W.vec := by
  constructor
  · intro h
    have h₁ := (vec_partialTraceLeft_mul_kronecker_one X Wᵀ).1
    rw [transpose_transpose, h, vec_smul] at h₁
    exact h₁.symm
  · intro h
    apply vec_inj.mp
    have h₁ := (vec_partialTraceLeft_mul_kronecker_one X Wᵀ).1
    rw [transpose_transpose] at h₁
    rw [vec_smul]
    exact h₁.trans h

/-- Existence of a nonzero eigenmatrix `W` for `W ↦ tr_L (X * (W ⊗ₖ 1))` with eigenvalue `c` is
equivalent to existence of a nonzero eigenvector `v` of `R(X) * K_{p,p}` with eigenvalue `c`. -/
theorem exists_partialTraceLeft_eigenvector_iff_exists_eigenvector
    (X : Matrix (p × p) (p × p) R) (c : R) :
    (∃ W : Matrix p p R, W ≠ 0 ∧ partialTraceLeft (X * (W ⊗ₖ (1 : Matrix p p R))) = c • W) ↔
      ∃ v : p × p → R, v ≠ 0 ∧
        (kroneckerRearrange R p p p p X * kroneckerComm R p p) *ᵥ v = c • v := by
  constructor
  · rintro ⟨W, hW, h⟩
    refine ⟨W.vec, ?_, (partialTraceLeft_mul_kronecker_one_eq_smul_iff X W c).mp h⟩
    intro hv
    apply hW
    exact vec_inj.mp (by rw [vec_zero]; exact hv)
  · rintro ⟨v, hv, h⟩
    let W : Matrix p p R := (vecLinearEquiv R).symm v
    have hWv : W.vec = v := vec_vecLinearEquiv_symm R v
    refine ⟨W, ?_, ?_⟩
    · intro hW
      apply hv
      rw [← hWv, hW, vec_zero]
    · apply (partialTraceLeft_mul_kronecker_one_eq_smul_iff X W c).mpr
      rw [hWv]
      exact h

end PartialTrace

end KroneckerRank

/-! ### 4. Concrete `Fin 2` Witnesses -/

section Witnesses

/-- `(1 ⊗ₖ 1 + J₂ ⊗ₖ K₂)` over `ℝ` has matrix rank `4`, where `J₂ = [[0, 1], [1, 0]]` and
`K₂ = [[0, -1], [1, 0]]`. -/
theorem rank_kronecker_sum_fin_two :
    let J₂ : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ if i = j then 0 else 1
    let K₂ : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ if i = j then 0 else if i = 0 then -1 else 1
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) + J₂ ⊗ₖ K₂).rank = 4 := by
  intro J₂ K₂
  let M := (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) + J₂ ⊗ₖ K₂
  let N := (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) - J₂ ⊗ₖ K₂
  have hmul : M * N = (2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [M, N, J₂, K₂, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap] <;> norm_num
  have hinj : Function.Injective M.mulVec := by
    intro u v huv
    have hcomm : M * N = N * M := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
        simp [M, N, J₂, K₂, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap]
    have h2 : N *ᵥ (M *ᵥ u) = N *ᵥ (M *ᵥ v) := congr_arg N.mulVec huv
    rw [mulVec_mulVec, ← hcomm, hmul, smul_mulVec, one_mulVec,
      mulVec_mulVec, ← hcomm, hmul, smul_mulVec, one_mulVec] at h2
    exact smul_right_injective _ two_ne_zero h2
  have hrank := (Matrix.rank_eq_card_iff_mulVec_injective M).mpr hinj
  simpa [M] using hrank

/-- `(1 ⊗ₖ 1 + J₂ ⊗ₖ K₂)` over `ℝ` has Kronecker rank `2` (strictly less than its matrix rank `4`).
-/
theorem kroneckerRank_sum_fin_two :
    let J₂ : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ if i = j then 0 else 1
    let K₂ : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ if i = j then 0 else if i = 0 then -1 else 1
    kroneckerRank ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) + J₂ ⊗ₖ K₂) =
      2 := by
  intro J₂ K₂
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  rw [kroneckerRank_eq_rank_kroneckerRearrange]
  have hR : kroneckerRearrange ℝ (Fin 2) (Fin 2) (Fin 2) (Fin 2) (I₂ ⊗ₖ I₂ + J₂ ⊗ₖ K₂) =
      vecMulVec I₂.vec I₂.vec + vecMulVec K₂.vec J₂.vec := by
    rw [map_add, kroneckerRearrange_kronecker, kroneckerRearrange_kronecker]
  rw [hR]
  have hle : (vecMulVec I₂.vec I₂.vec + vecMulVec K₂.vec J₂.vec).rank ≤ 2 := by
    calc (vecMulVec I₂.vec I₂.vec + vecMulVec K₂.vec J₂.vec).rank
        ≤ (vecMulVec I₂.vec I₂.vec).rank + (vecMulVec K₂.vec J₂.vec).rank :=
          Matrix.rank_add_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (Matrix.rank_vecMulVec_le _ _) (Matrix.rank_vecMulVec_le _ _)
      _ = 2 := rfl
  refine le_antisymm hle ?_
  let M := vecMulVec I₂.vec I₂.vec + vecMulVec K₂.vec J₂.vec
  let c₀ : Fin 2 × Fin 2 → ℝ := fun a ↦ M a (0, 0)
  let c₁ : Fin 2 × Fin 2 → ℝ := fun a ↦ M a (1, 0)
  have hli : LinearIndependent ℝ ![c₀, c₁] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congr_fun hg (0, 0)
    have h1 := congr_fun hg (1, 0)
    simp [Fin.sum_univ_two, c₀, c₁, M, vecMulVec_apply, I₂, J₂, K₂] at h0 h1
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
  have hsub : Submodule.span ℝ (Set.range ![c₀, c₁]) ≤ LinearMap.range M.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · refine ⟨Pi.single (0, 0) 1, ?_⟩
      ext ⟨a, b⟩
      fin_cases a <;> fin_cases b <;>
        simp [c₀, M, vecMulVec_apply, I₂, J₂, K₂]
    · refine ⟨Pi.single (1, 0) 1, ?_⟩
      ext ⟨a, b⟩
      fin_cases a <;> fin_cases b <;>
        simp [c₁, M, vecMulVec_apply, I₂, J₂, K₂]
  have hcard : 2 ≤ Module.finrank ℝ (LinearMap.range M.mulVecLin) := by
    calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
      _ = Module.finrank ℝ (Submodule.span ℝ (Set.range ![c₀, c₁])) :=
          (finrank_span_eq_card hli).symm
      _ ≤ Module.finrank ℝ (LinearMap.range M.mulVecLin) := Submodule.finrank_mono hsub
  rwa [Matrix.finrank_range_mulVecLin] at hcard

/-- Swap-operator witness: `tr_L (S * (W ⊗ₖ 1)) = W` for all `W`, whereas
`R(S) *ᵥ vec(E₀₁ - E₁₀) = -vec(E₀₁ - E₁₀)` with `E₀₁ - E₁₀ ≠ 0`. -/
theorem swapPartialTrace_witness_fin_two :
    let S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      ∑ a : Fin 2, ∑ b : Fin 2, Matrix.single a b (1 : ℝ) ⊗ₖ Matrix.single b a (1 : ℝ)
    (∀ W : Matrix (Fin 2) (Fin 2) ℝ,
      partialTraceLeft (S * (W ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) = W) ∧
    (∃ W : Matrix (Fin 2) (Fin 2) ℝ, W ≠ 0 ∧
      kroneckerRearrange ℝ (Fin 2) (Fin 2) (Fin 2) (Fin 2) S *ᵥ W.vec = (-1 : ℝ) • W.vec) := by
  intro S
  refine ⟨?_, ?_⟩
  · intro W
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  · let W₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      fun i j ↦ if i = j then 0 else if i = 0 then 1 else -1
    refine ⟨W₀, ?_, ?_⟩
    · intro h
      have h01 := congr_fun (congr_fun h 0) 1
      simp [W₀] at h01
    · ext ⟨j₂, i₂⟩
      fin_cases j₂ <;> fin_cases i₂ <;>
        simp [W₀, S, mulVec, dotProduct, Fintype.sum_prod_type, vecMulVec_apply]

end Witnesses

end Matrix
