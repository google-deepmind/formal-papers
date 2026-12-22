module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Kronecker Moore–Penrose Pseudoinverses

This module proves that the Moore–Penrose pseudoinverse is multiplicative with respect to the
Kronecker product over star-ordered fields, derives closed-form pseudoinverses for single-column
matrices `Matrix.replicateCol (Fin 1) v` and their Kronecker lifts
`(1 : Matrix m m R) ⊗ₖ Matrix.replicateCol (Fin 1) v`, establishes an affine solution-set
parametrization for right-invertible matrices, and provides a concrete real positive-definite
witness separating a right inverse of `((1 ⊗ₖ V).pinv) * M` from its Moore–Penrose pseudoinverse.

## Main declarations

- `Matrix.IsMoorePenroseInverse.kronecker`: if `G` and `H` are Moore–Penrose inverses of `A` and
  `B` over a commutative star-semiring, then `G ⊗ₖ H` is a Moore–Penrose inverse of `A ⊗ₖ B`.
- `Matrix.pinv_kronecker`: `(A ⊗ₖ B).pinv = A.pinv ⊗ₖ B.pinv` over a star-ordered field.
- `Matrix.star_dotProduct_self_ne_zero`: `star v ⬝ᵥ v ≠ 0` for any nonzero `v : p → R` over a
  star-ordered field.
- `Matrix.isMoorePenroseInverse_replicateCol`, `Matrix.pinv_replicateCol`,
  `Matrix.pinv_replicateCol_mul_self`: closed-form Moore–Penrose pseudoinverse
  `(star v ⬝ᵥ v)⁻¹ • (replicateCol (Fin 1) v)ᴴ` of a nonzero column matrix and its left-inverse
  identity.
- `Matrix.pinv_one_kronecker_replicateCol`, `Matrix.pinv_one_kronecker_replicateCol_mul_self`,
  `Matrix.mulVec_one_kronecker_replicateCol_injective`,
  `Matrix.mulVec_one_kronecker_replicateCol`,
  `Matrix.one_kronecker_replicateCol_pinv_mulVec`: pseudoinverse, injectivity, and coordinate
  action formulas for the Kronecker lift `(1 : Matrix m m R) ⊗ₖ replicateCol (Fin 1) v`.
- `Matrix.mul_inv_mul_one_kronecker_replicateCol`: right-inverse identity
  `(((1 ⊗ₖ V).pinv * M) * (M⁻¹ * (1 ⊗ₖ V))) = 1` for invertible `M`.
- `Matrix.exists_rightInverse_ne_pinv_kronecker_lift`: concrete `ℝ` positive-definite witness on
  `Fin 1 × Fin 2` showing that `M⁻¹ * (1 ⊗ₖ V)` is a right inverse of `(1 ⊗ₖ V).pinv * M` that
  fails to be its Moore–Penrose pseudoinverse.
- `Matrix.mulVec_eq_iff_exists_ker_of_mul_eq_one`: affine solution-set parametrization
  `A *ᵥ g = b ↔ ∃ h, A *ᵥ h = 0 ∧ g = R₀ *ᵥ b + h` for any right inverse `A * R₀ = 1`.

## References

* Thomas de Jong, Siep Weiland, Mircea Lazar, *A Kernelized Operator Approach to Nonlinear
  Data-Enabled Predictive Control*, arXiv:2501.17500 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open scoped Kronecker

/-! ### Kronecker compatibility of Moore–Penrose inverses -/

section KroneckerMP

variable {m n p q R : Type*} [CommSemiring R] [StarRing R]
  [Fintype m] [Fintype n] [Fintype p] [Fintype q]

/-- Over a commutative star-semiring `R`, the Kronecker product `G ⊗ₖ H` of Moore–Penrose inverses
`G` of `A` and `H` of `B` is a Moore–Penrose inverse of `A ⊗ₖ B`. -/
theorem IsMoorePenroseInverse.kronecker {A : Matrix m n R} {G : Matrix n m R}
    {B : Matrix p q R} {H : Matrix q p R}
    (hA : IsMoorePenroseInverse A G) (hB : IsMoorePenroseInverse B H) :
    IsMoorePenroseInverse (A ⊗ₖ B) (G ⊗ₖ H) := by
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, hA.1, hB.1]
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, hA.2.1, hB.2.1]
  · rw [← mul_kronecker_mul, IsHermitian, conjTranspose_kronecker, hA.2.2.1.eq, hB.2.2.1.eq]
  · rw [← mul_kronecker_mul, IsHermitian, conjTranspose_kronecker, hA.2.2.2.eq, hB.2.2.2.eq]

end KroneckerMP

section KroneckerPinv

variable {m n p q R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [Fintype p] [Fintype q]

/-- Over a star-ordered field `R`, the canonical Moore–Penrose pseudoinverse is multiplicative
with respect to the Kronecker product: `(A ⊗ₖ B).pinv = A.pinv ⊗ₖ B.pinv`. -/
theorem pinv_kronecker (A : Matrix m n R) (B : Matrix p q R) :
    (A ⊗ₖ B).pinv = A.pinv ⊗ₖ B.pinv :=
  pinv_eq_iff_isMoorePenroseInverse.mpr
    ((isMoorePenroseInverse_pinv A).kronecker (isMoorePenroseInverse_pinv B))

end KroneckerPinv

/-! ### Column vector pseudoinverse and Kronecker lift -/

section ColVecPinv

private lemma conjTranspose_replicateCol_mul_self {p R : Type*} [Semiring R] [StarRing R]
    [Fintype p] (v : p → R) :
    (replicateCol (Fin 1) v)ᴴ * replicateCol (Fin 1) v =
      (star v ⬝ᵥ v) • (1 : Matrix (Fin 1) (Fin 1) R) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [conjTranspose_replicateCol]

variable {p R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype p]

/-- Over a star-ordered field `R`, any nonzero vector `v : p → R` satisfies `star v ⬝ᵥ v ≠ 0`. -/
theorem star_dotProduct_self_ne_zero {v : p → R} (hv : v ≠ 0) : star v ⬝ᵥ v ≠ 0 :=
  mt dotProduct_star_self_eq_zero.mp hv

/-- For a nonzero vector `v : p → R` over a star-ordered field `R`,
`(star v ⬝ᵥ v)⁻¹ • (replicateCol (Fin 1) v)ᴴ` is a Moore–Penrose inverse of the single-column
matrix `replicateCol (Fin 1) v`. -/
theorem isMoorePenroseInverse_replicateCol {v : p → R} (hv : v ≠ 0) :
    IsMoorePenroseInverse (replicateCol (Fin 1) v)
      ((star v ⬝ᵥ v)⁻¹ • (replicateCol (Fin 1) v)ᴴ) := by
  set V : Matrix p (Fin 1) R := replicateCol (Fin 1) v
  set s : R := star v ⬝ᵥ v
  have hs : s ≠ 0 := star_dotProduct_self_ne_zero hv
  have hVV : Vᴴ * V = s • (1 : Matrix (Fin 1) (Fin 1) R) :=
    conjTranspose_replicateCol_mul_self v
  have hGA : (s⁻¹ • Vᴴ) * V = 1 := by
    rw [Matrix.smul_mul, hVV, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hs_sa : IsSelfAdjoint s := by
    change star (star v ⬝ᵥ v) = star v ⬝ᵥ v
    simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star, mul_comm]
  have hs_inv_sa : IsSelfAdjoint s⁻¹ := by
    rw [IsSelfAdjoint, star_inv₀, hs_sa.star_eq]
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hGA, Matrix.mul_one]
  · rw [hGA, Matrix.one_mul]
  · rw [Matrix.mul_smul]
    exact (isHermitian_mul_conjTranspose_self V).smul hs_inv_sa
  · rw [hGA]
    exact isHermitian_one

/-- For a nonzero vector `v : p → R` over a star-ordered field `R`, the Moore–Penrose
pseudoinverse of `replicateCol (Fin 1) v` is `(star v ⬝ᵥ v)⁻¹ • (replicateCol (Fin 1) v)ᴴ`. -/
theorem pinv_replicateCol {v : p → R} (hv : v ≠ 0) :
    (replicateCol (Fin 1) v).pinv = (star v ⬝ᵥ v)⁻¹ • (replicateCol (Fin 1) v)ᴴ :=
  pinv_eq_iff_isMoorePenroseInverse.mpr (isMoorePenroseInverse_replicateCol hv)

/-- For a nonzero vector `v : p → R` over a star-ordered field `R`, the Moore–Penrose
pseudoinverse of `replicateCol (Fin 1) v` is a left inverse:
`(replicateCol (Fin 1) v).pinv * replicateCol (Fin 1) v = 1`. -/
theorem pinv_replicateCol_mul_self {v : p → R} (hv : v ≠ 0) :
    (replicateCol (Fin 1) v).pinv * replicateCol (Fin 1) v = 1 := by
  rw [pinv_replicateCol hv, Matrix.smul_mul, conjTranspose_replicateCol_mul_self,
    smul_smul, inv_mul_cancel₀ (star_dotProduct_self_ne_zero hv), one_smul]

end ColVecPinv

section KroneckerLift

variable {m p R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [DecidableEq m] [Fintype p]

/-- For a nonzero vector `v : p → R` over a star-ordered field `R`, the Moore–Penrose
pseudoinverse of the Kronecker lift `(1 : Matrix m m R) ⊗ₖ replicateCol (Fin 1) v` is
`(1 : Matrix m m R) ⊗ₖ ((star v ⬝ᵥ v)⁻¹ • (replicateCol (Fin 1) v)ᴴ)`. -/
theorem pinv_one_kronecker_replicateCol {v : p → R} (hv : v ≠ 0) :
    ((1 : Matrix m m R) ⊗ₖ replicateCol (Fin 1) v).pinv =
      (1 : Matrix m m R) ⊗ₖ ((star v ⬝ᵥ v)⁻¹ • (replicateCol (Fin 1) v)ᴴ) := by
  rw [pinv_kronecker, pinv_one, pinv_replicateCol hv]

/-- For a nonzero vector `v : p → R` over a star-ordered field `R`, the Moore–Penrose
pseudoinverse of `(1 : Matrix m m R) ⊗ₖ replicateCol (Fin 1) v` is a left inverse. -/
theorem pinv_one_kronecker_replicateCol_mul_self {v : p → R} (hv : v ≠ 0) :
    ((1 : Matrix m m R) ⊗ₖ replicateCol (Fin 1) v).pinv *
      ((1 : Matrix m m R) ⊗ₖ replicateCol (Fin 1) v) = 1 := by
  rw [pinv_kronecker, pinv_one, ← mul_kronecker_mul, Matrix.one_mul,
    pinv_replicateCol_mul_self hv, one_kronecker_one]

/-- Explicit coordinate formula for `((1 : Matrix m m R) ⊗ₖ replicateCol (Fin 1) v).pinv *ᵥ w`:
for each `(i, _) : m × Fin 1`, the entry is
`(star v ⬝ᵥ v)⁻¹ * ∑ j : p, star (v j) * w (i, j)`. -/
theorem one_kronecker_replicateCol_pinv_mulVec {v : p → R} (hv : v ≠ 0) (w : m × p → R) :
    ((1 : Matrix m m R) ⊗ₖ replicateCol (Fin 1) v).pinv *ᵥ w =
      fun ik ↦ (star v ⬝ᵥ v)⁻¹ * ∑ j : p, star (v j) * w (ik.1, j) := by
  rw [pinv_one_kronecker_replicateCol hv]
  ext ⟨i, k⟩
  simp only [mulVec, dotProduct, kronecker_apply, Matrix.smul_apply, smul_eq_mul,
    conjTranspose_replicateCol, replicateRow_apply, Pi.star_apply, Fintype.sum_prod_type,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_ite_irrel, Finset.sum_const_zero, mul_assoc, ← Finset.mul_sum]

/-- For an invertible square matrix `M : Matrix (m × p) (m × p) R` and a nonzero vector
`v : p → R` over a star-ordered field `R`, `M⁻¹ * ((1 : Matrix m m R) ⊗ₖ replicateCol (Fin 1) v)`
is a right inverse of `((1 : Matrix m m R) ⊗ₖ replicateCol (Fin 1) v).pinv * M`. -/
theorem mul_inv_mul_one_kronecker_replicateCol [DecidableEq p] {M : Matrix (m × p) (m × p) R}
    (hM : IsUnit M) {v : p → R} (hv : v ≠ 0) :
    (((1 : Matrix m m R) ⊗ₖ replicateCol (Fin 1) v).pinv * M) *
      (M⁻¹ * ((1 : Matrix m m R) ⊗ₖ replicateCol (Fin 1) v)) = 1 := by
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM
  calc (((1 : Matrix m m R) ⊗ₖ replicateCol (Fin 1) v).pinv * M) *
          (M⁻¹ * ((1 : Matrix m m R) ⊗ₖ replicateCol (Fin 1) v))
      = ((1 : Matrix m m R) ⊗ₖ replicateCol (Fin 1) v).pinv * (M * M⁻¹) *
          ((1 : Matrix m m R) ⊗ₖ replicateCol (Fin 1) v) := by simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix m m R) ⊗ₖ replicateCol (Fin 1) v).pinv *
          ((1 : Matrix m m R) ⊗ₖ replicateCol (Fin 1) v) := by
            rw [M.mul_nonsing_inv hdet, Matrix.mul_one]
    _ = 1 := pinv_one_kronecker_replicateCol_mul_self hv

end KroneckerLift

section KroneckerLiftAction

/-- Explicit coordinate formula for the action of `(1 : Matrix m m R) ⊗ₖ replicateCol (Fin 1) v`
on a vector `fun (i, _) ↦ u i`: over a commutative semiring `R`, the `(i, j)`-th entry is
`u i * v j`. -/
theorem mulVec_one_kronecker_replicateCol {m p R : Type*} [CommSemiring R] [Fintype m]
    [DecidableEq m] (v : p → R) (u : m → R) :
    ((1 : Matrix m m R) ⊗ₖ replicateCol (Fin 1) v) *ᵥ (fun (i, _) ↦ u i) =
      fun (i, j) ↦ u i * v j := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, kronecker_apply, replicateCol_apply, Fintype.sum_prod_type,
    Fin.sum_univ_one, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, mul_comm (v j)]

/-- For a nonzero vector `v : p → R` over a semiring `R` with left cancellation of nonzero factors,
the matrix-vector action of `(1 : Matrix m m R) ⊗ₖ replicateCol (Fin 1) v` is injective. -/
theorem mulVec_one_kronecker_replicateCol_injective {m p R : Type*} [Semiring R]
    [IsLeftCancelMulZero R] [Fintype m] [DecidableEq m] {v : p → R} (hv : v ≠ 0) :
    Function.Injective ((1 : Matrix m m R) ⊗ₖ replicateCol (Fin 1) v).mulVec := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : p, v j₀ ≠ 0 := Function.ne_iff.mp hv
  intro x y hxy
  ext ⟨i, k⟩
  fin_cases k
  have hij := congrFun hxy (i, j₀)
  simp only [mulVec, dotProduct, kronecker_apply, replicateCol_apply, Fintype.sum_prod_type,
    Fin.sum_univ_one, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] at hij
  exact mul_left_cancel₀ hj₀ hij

end KroneckerLiftAction

/-! ### Affine solution-set parametrization for right-invertible matrices -/

section RightInverseAffine

variable {m n R : Type*} [Ring R] [Fintype m] [Fintype n] [DecidableEq m]

/-- For any matrix `A : Matrix m n R` over a ring `R` admitting a right inverse `R₀ : Matrix n m R`
(`A * R₀ = 1`), the linear system `A *ᵥ g = b` holds if and only if `g = R₀ *ᵥ b + h` for some
kernel vector `h` satisfying `A *ᵥ h = 0`. -/
theorem mulVec_eq_iff_exists_ker_of_mul_eq_one {A : Matrix m n R} {R₀ : Matrix n m R}
    (hAR : A * R₀ = 1) {g : n → R} {b : m → R} :
    A *ᵥ g = b ↔ ∃ h : n → R, A *ᵥ h = 0 ∧ g = R₀ *ᵥ b + h := by
  refine ⟨fun hg ↦ ⟨g - R₀ *ᵥ b, ?_, ?_⟩, ?_⟩
  · rw [mulVec_sub, hg, mulVec_mulVec, hAR, one_mulVec, sub_self]
  · rw [add_sub_cancel]
  · rintro ⟨h, hh, rfl⟩
    rw [mulVec_add, mulVec_mulVec, hAR, one_mulVec, hh, add_zero]

end RightInverseAffine

/-! ### Right-inverse vs Moore–Penrose separation witness -/

section SeparationWitness

private def witnessPosDef : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.2 = j.2 then (2 : ℝ) else 1

private lemma witnessPosDef_isHermitian : witnessPosDef.IsHermitian := by
  refine IsHermitian.ext fun i j ↦ ?_
  simp only [witnessPosDef, of_apply, star_trivial]
  by_cases h : i.2 = j.2
  · simp [h]
  · have h' : j.2 ≠ i.2 := Ne.symm h
    simp [h, h']

private lemma witnessPosDef_posDef : witnessPosDef.PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨witnessPosDef_isHermitian, fun x hx ↦ ?_⟩
  have hsum : star x ⬝ᵥ (witnessPosDef *ᵥ x) =
      (x (0, 0) + x (0, 1)) ^ 2 + (x (0, 0)) ^ 2 + (x (0, 1)) ^ 2 := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Fintype.sum_prod_type,
      Fin.sum_univ_one, Fin.sum_univ_two, witnessPosDef, of_apply]
    norm_num
    ring
  rw [hsum]
  have hne : x (0, 0) ≠ 0 ∨ x (0, 1) ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext ⟨i, j⟩
    fin_cases i
    fin_cases j
    · exact h.1
    · exact h.2
  have hsq : 0 ≤ (x (0, 0) + x (0, 1)) ^ 2 := sq_nonneg _
  rcases hne with h0 | h1
  · have hpos : 0 < (x (0, 0)) ^ 2 := sq_pos_of_ne_zero h0
    have hnn : 0 ≤ (x (0, 1)) ^ 2 := sq_nonneg _
    linarith
  · have hpos : 0 < (x (0, 1)) ^ 2 := sq_pos_of_ne_zero h1
    have hnn : 0 ≤ (x (0, 0)) ^ 2 := sq_nonneg _
    linarith

private lemma witnessPosDef_inv_eq :
    witnessPosDef⁻¹ =
      Matrix.of fun i j : Fin 1 × Fin 2 ↦ if i.2 = j.2 then (2 / 3 : ℝ) else (-1 / 3 : ℝ) := by
  let N : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.2 = j.2 then (2 / 3 : ℝ) else (-1 / 3 : ℝ)
  have hMN : witnessPosDef * N = 1 := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁; fin_cases j₁; fin_cases i₂ <;> fin_cases j₂ <;>
      simp only [witnessPosDef, N, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one,
        Fin.sum_univ_two, of_apply, Matrix.one_apply, Prod.mk.injEq, true_and, ↓reduceIte,
        Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero] <;>
      norm_num
  exact Matrix.inv_eq_right_inv hMN

/-- Concrete real positive-definite separation witness on `Fin 1 × Fin 2`: there exist a
positive-definite matrix `M : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ` and a nonzero vector
`v : Fin 2 → ℝ` such that, with
`Ω := ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ replicateCol (Fin 1) v).pinv * M` and
`R₀ := M⁻¹ * ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ replicateCol (Fin 1) v)`, we have `Ω * R₀ = 1`,
yet `R₀ ≠ Ω.pinv` and `¬ IsMoorePenroseInverse Ω R₀`. -/
theorem exists_rightInverse_ne_pinv_kronecker_lift :
    ∃ (M : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ) (v : Fin 2 → ℝ),
      M.PosDef ∧ v ≠ 0 ∧
      let Ω := ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ replicateCol (Fin 1) v).pinv * M
      let R₀ := M⁻¹ * ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ replicateCol (Fin 1) v)
      Ω * R₀ = 1 ∧ R₀ ≠ Ω.pinv ∧ ¬ IsMoorePenroseInverse Ω R₀ := by
  let v : Fin 2 → ℝ := ![1, 0]
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [v] at h0
  refine ⟨witnessPosDef, v, witnessPosDef_posDef, hv, ?_⟩
  intro Ω R₀
  have hmul : Ω * R₀ = 1 :=
    mul_inv_mul_one_kronecker_replicateCol witnessPosDef_posDef.isUnit hv
  have hnotMP : ¬ IsMoorePenroseInverse Ω R₀ := by
    intro hMP
    have hH := hMP.isHermitian_mul_right
    have hentry := hH.apply (0, 0) (0, 1)
    have hstar : star v ⬝ᵥ v = 1 := by
      simp [v, dotProduct, Fin.sum_univ_two]
    have hP : ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ replicateCol (Fin 1) v).pinv =
        (1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ (replicateCol (Fin 1) v)ᴴ := by
      rw [pinv_one_kronecker_replicateCol hv, hstar, inv_one, one_smul]
    have hΩ : Ω = ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ (replicateCol (Fin 1) v)ᴴ) *
        witnessPosDef := by
      change ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ replicateCol (Fin 1) v).pinv * witnessPosDef = _
      rw [hP]
    have h01 : (R₀ * Ω) (0, 0) (0, 1) = (2 / 3 : ℝ) := by
      change (witnessPosDef⁻¹ * ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ replicateCol (Fin 1) v) *
        Ω) (0, 0) (0, 1) = (2 / 3 : ℝ)
      rw [witnessPosDef_inv_eq, hΩ]
      simp [witnessPosDef, v, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Function.swap]
    have h10 : (R₀ * Ω) (0, 1) (0, 0) = (-2 / 3 : ℝ) := by
      change (witnessPosDef⁻¹ * ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ replicateCol (Fin 1) v) *
        Ω) (0, 1) (0, 0) = (-2 / 3 : ℝ)
      rw [witnessPosDef_inv_eq, hΩ]
      simp only [witnessPosDef, v, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one,
        Fin.sum_univ_two, of_apply, kronecker_apply, replicateCol_apply, conjTranspose_replicateCol,
        replicateRow_apply, star_trivial, Matrix.one_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, one_ne_zero]
      norm_num
    rw [star_trivial, h10, h01] at hentry
    norm_num at hentry
  exact ⟨hmul, fun hEq ↦ hnotMP (eq_pinv_iff_isMoorePenroseInverse.mp hEq), hnotMP⟩

end SeparationWitness

end Matrix
