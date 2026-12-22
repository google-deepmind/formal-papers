module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

/-!
# Greville's Reverse-Order Law for the Moore–Penrose Pseudoinverse

This module establishes Greville's (1966) necessary and sufficient conditions for the reverse-order
law `(A * B).pinv = B.pinv * A.pinv` of the Moore–Penrose pseudoinverse over any star-ordered field
`R` (including `ℚ`, `ℝ`, and `ℂ`), together with its specializations to invertible factors,
trivial-star (real/rational) transpose forms, and concrete separation witnesses.

## Main declarations

- `Matrix.pinv_mul_eq_pinv_mul_pinv_iff`: **Greville's Theorem 2** characterizing
  `(A * B).pinv = B.pinv * A.pinv` by the commutation identities
  `A.pinv * A * (B * Bᴴ) = B * Bᴴ * (A.pinv * A)` and
  `B * B.pinv * (Aᴴ * A) = Aᴴ * A * (B * B.pinv)`.
- `Matrix.pinv_mul_eq_pinv_mul_pinv_iff_isHermitian`: equivalent Hermitian characterization
  `(A.pinv * A * (B * Bᴴ)).IsHermitian ∧ (B * B.pinv * (Aᴴ * A)).IsHermitian`.
- `Matrix.pinv_mul_eq_pinv_mul_pinv_iff_greville`: Greville's original algebraic equations
  `A.pinv * A * B * Bᴴ * Aᴴ = B * Bᴴ * Aᴴ ∧ B * B.pinv * Aᴴ * A * B = Aᴴ * A * B`.
- `Matrix.pinv_mul_eq_pinv_mul_pinv_iff_of_isUnit_right`: specialization when `B` is an invertible
  square matrix, reducing `(A * B).pinv = B.pinv * A.pinv` to the single commutation condition
  `A.pinv * A * (B * Bᴴ) = B * Bᴴ * (A.pinv * A)`.
- `Matrix.pinv_mul_eq_inv_mul_pinv_iff_of_isUnit`: invertible right-factor specialization written
  with `B⁻¹ * A.pinv`.
- `Matrix.pinv_mul_eq_pinv_mul_inv_iff_of_isUnit`: dual specialization when `A` is invertible.
- `Matrix.pinv_mul_eq_pinv_mul_pinv_iff_of_isUnit_transpose`: trivial-star (e.g. `ℚ`, `ℝ`)
  transpose specialization for an invertible right factor.
- `Matrix.exists_pinv_mul_ne_pinv_mul_pinv`: concrete `1 × 2` and invertible `2 × 2` separation
  witness showing that the reverse-order law fails in general even for full-row-rank `A` and
  invertible `B`.

## References

- T. N. E. Greville (1966), *Note on the generalized inverse of a matrix product*,
  SIAM Review 8(4), 518–521, Theorem 2.
* Angelo Garate, Felipe Osorio, Federico Crudu, *An invariant modification of the bilinear form
  test*, arXiv:2602.05592 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

section Greville

variable {R l m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype l] [Fintype m] [Fintype n]

private lemma conjTranspose_pinv_mul_conjTranspose_mul_self (A : Matrix l m R) :
    A.pinvᴴ * Aᴴ * A = A := by
  calc A.pinvᴴ * Aᴴ * A = (A * A.pinv)ᴴ * A := by rw [conjTranspose_mul]
    _ = (A * A.pinv) * A := by rw [(isHermitian_mul_pinv A).eq]
    _ = A := mul_pinv_mul_self A

private lemma self_mul_conjTranspose_mul_conjTranspose_pinv (B : Matrix m n R) :
    B * Bᴴ * B.pinvᴴ = B := by
  calc B * Bᴴ * B.pinvᴴ = B * (B.pinv * B)ᴴ := by rw [Matrix.mul_assoc, conjTranspose_mul]
    _ = B * (B.pinv * B) := by rw [(isHermitian_pinv_mul B).eq]
    _ = B := by rw [← Matrix.mul_assoc, mul_pinv_mul_self]

private lemma pinv_mul_self_mul_conjTranspose (A : Matrix l m R) :
    A.pinv * A * Aᴴ = Aᴴ := by
  calc A.pinv * A * Aᴴ = (A.pinv * A)ᴴ * Aᴴ := by rw [(isHermitian_pinv_mul A).eq]
    _ = (A * A.pinv * A)ᴴ := by rw [← conjTranspose_mul, ← Matrix.mul_assoc]
    _ = Aᴴ := by rw [mul_pinv_mul_self]

private lemma self_mul_conjTranspose_mul_self_mul_pinv (B : Matrix m n R) :
    B * Bᴴ * (B * B.pinv) = B * Bᴴ := by
  calc B * Bᴴ * (B * B.pinv) = B * (Bᴴ * B * B.pinv) := by simp only [Matrix.mul_assoc]
    _ = B * Bᴴ := by rw [conjTranspose_mul_self_mul_pinv]

private lemma pinv_mul_conjTranspose_pinv_mul_pinv_mul_gram (B : Matrix m n R) :
    B.pinv * B.pinvᴴ * B.pinv * (B * Bᴴ) = B.pinv := by
  calc B.pinv * B.pinvᴴ * B.pinv * (B * Bᴴ)
      = B.pinv * B.pinvᴴ * (B.pinv * B * Bᴴ) := by simp only [Matrix.mul_assoc]
    _ = B.pinv * B.pinvᴴ * Bᴴ := by rw [pinv_mul_self_mul_conjTranspose]
    _ = B.pinv * (B * B.pinv)ᴴ := by rw [Matrix.mul_assoc, conjTranspose_mul]
    _ = B.pinv * (B * B.pinv) := by rw [(isHermitian_mul_pinv B).eq]
    _ = B.pinv := by rw [← Matrix.mul_assoc, pinv_mul_self_mul_pinv]

private lemma isHermitian_pinv_mul_gram_iff_comm (A : Matrix l m R) (B : Matrix m n R) :
    (A.pinv * A * (B * Bᴴ)).IsHermitian ↔
      A.pinv * A * (B * Bᴴ) = B * Bᴴ * (A.pinv * A) := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    (isHermitian_pinv_mul A).eq, eq_comm]

private lemma isHermitian_mul_pinv_gram_iff_comm (A : Matrix l m R) (B : Matrix m n R) :
    (B * B.pinv * (Aᴴ * A)).IsHermitian ↔
      B * B.pinv * (Aᴴ * A) = Aᴴ * A * (B * B.pinv) := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    (isHermitian_mul_pinv B).eq, eq_comm]

private lemma greville_cond1_iff_comm (A : Matrix l m R) (B : Matrix m n R) :
    A.pinv * A * B * Bᴴ * Aᴴ = B * Bᴴ * Aᴴ ↔
      A.pinv * A * (B * Bᴴ) = B * Bᴴ * (A.pinv * A) := by
  have hAA : Aᴴ * A.pinvᴴ = A.pinv * A := by
    rw [← conjTranspose_mul, (isHermitian_pinv_mul A).eq]
  constructor
  · intro h
    have hmul : A.pinv * A * (B * Bᴴ) * (A.pinv * A) = B * Bᴴ * (A.pinv * A) := by
      have h1 := congrArg (· * A.pinvᴴ) h
      calc A.pinv * A * (B * Bᴴ) * (A.pinv * A)
          = A.pinv * A * B * Bᴴ * Aᴴ * A.pinvᴴ := by
              rw [← hAA]; simp only [Matrix.mul_assoc]
        _ = B * Bᴴ * Aᴴ * A.pinvᴴ := h1
        _ = B * Bᴴ * (A.pinv * A) := by
              rw [← hAA]; simp only [Matrix.mul_assoc]
    have hsym : (B * Bᴴ * (A.pinv * A)).IsHermitian := by
      rw [← hmul, IsHermitian]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose,
        (isHermitian_pinv_mul A).eq, Matrix.mul_assoc, hAA]
    have hEq := hsym.eq
    simp only [conjTranspose_mul, conjTranspose_conjTranspose,
      (isHermitian_pinv_mul A).eq, Matrix.mul_assoc] at hEq
    simpa only [Matrix.mul_assoc] using hEq
  · intro h
    calc A.pinv * A * B * Bᴴ * Aᴴ
        = (A.pinv * A * (B * Bᴴ)) * Aᴴ := by simp only [Matrix.mul_assoc]
      _ = (B * Bᴴ * (A.pinv * A)) * Aᴴ := by rw [h]
      _ = B * Bᴴ * (A.pinv * A * Aᴴ) := by simp only [Matrix.mul_assoc]
      _ = B * Bᴴ * Aᴴ := by rw [pinv_mul_self_mul_conjTranspose]

private lemma greville_cond2_iff_comm (A : Matrix l m R) (B : Matrix m n R) :
    B * B.pinv * Aᴴ * A * B = Aᴴ * A * B ↔
      B * B.pinv * (Aᴴ * A) = Aᴴ * A * (B * B.pinv) := by
  have hBB : B.pinvᴴ * Bᴴ = B * B.pinv := by
    rw [← conjTranspose_mul, (isHermitian_mul_pinv B).eq]
  constructor
  · intro h
    have h2 : B * B.pinv * (Aᴴ * A) * (B * B.pinv) = Aᴴ * A * (B * B.pinv) := by
      have hmul := congrArg (· * B.pinv) h
      calc B * B.pinv * (Aᴴ * A) * (B * B.pinv)
          = B * B.pinv * Aᴴ * A * B * B.pinv := by simp only [Matrix.mul_assoc]
        _ = Aᴴ * A * B * B.pinv := hmul
        _ = Aᴴ * A * (B * B.pinv) := by simp only [Matrix.mul_assoc]
    have hsym : (Aᴴ * A * (B * B.pinv)).IsHermitian := by
      rw [← h2, IsHermitian]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose,
        (isHermitian_mul_pinv B).eq, Matrix.mul_assoc, hBB]
    have hEq := hsym.eq
    simp only [conjTranspose_mul, conjTranspose_conjTranspose,
      (isHermitian_mul_pinv B).eq, Matrix.mul_assoc] at hEq
    simpa only [Matrix.mul_assoc] using hEq
  · intro h
    calc B * B.pinv * Aᴴ * A * B
        = (B * B.pinv * (Aᴴ * A)) * B := by simp only [Matrix.mul_assoc]
      _ = (Aᴴ * A * (B * B.pinv)) * B := by rw [h]
      _ = Aᴴ * A * (B * B.pinv * B) := by simp only [Matrix.mul_assoc]
      _ = Aᴴ * A * B := by rw [mul_pinv_mul_self]

private lemma isMoorePenroseInverse_mul_of_comm {A : Matrix l m R} {B : Matrix m n R}
    (h1 : A.pinv * A * (B * Bᴴ) = B * Bᴴ * (A.pinv * A))
    (h2 : B * B.pinv * (Aᴴ * A) = Aᴴ * A * (B * B.pinv)) :
    IsMoorePenroseInverse (A * B) (B.pinv * A.pinv) := by
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hinner : Aᴴ * A * (B * B.pinv) * (A.pinv * A) = Aᴴ * A * (B * B.pinv) := by
      calc Aᴴ * A * (B * B.pinv) * (A.pinv * A)
          = B * B.pinv * (Aᴴ * A) * (A.pinv * A) := by rw [h2]
        _ = B * B.pinv * (Aᴴ * (A * A.pinv * A)) := by simp only [Matrix.mul_assoc]
        _ = B * B.pinv * (Aᴴ * A) := by rw [mul_pinv_mul_self]
        _ = Aᴴ * A * (B * B.pinv) := h2
    calc (A * B) * (B.pinv * A.pinv) * (A * B)
        = (A.pinvᴴ * Aᴴ * A) * B * (B.pinv * A.pinv) * (A * B) := by
            rw [conjTranspose_pinv_mul_conjTranspose_mul_self]
      _ = A.pinvᴴ * (Aᴴ * A * (B * B.pinv) * (A.pinv * A)) * B := by
            simp only [Matrix.mul_assoc]
      _ = A.pinvᴴ * (Aᴴ * A * (B * B.pinv)) * B := by rw [hinner]
      _ = (A.pinvᴴ * Aᴴ * A) * (B * B.pinv * B) := by simp only [Matrix.mul_assoc]
      _ = A * B := by rw [conjTranspose_pinv_mul_conjTranspose_mul_self, mul_pinv_mul_self]
  · have hinner : B.pinv * (A.pinv * A) * (B * B.pinv) = B.pinv * (A.pinv * A) := by
      calc B.pinv * (A.pinv * A) * (B * B.pinv)
          = (B.pinv * B.pinvᴴ * B.pinv * (B * Bᴴ)) * (A.pinv * A) * (B * B.pinv) := by
              rw [pinv_mul_conjTranspose_pinv_mul_pinv_mul_gram]
        _ = (B.pinv * B.pinvᴴ * B.pinv) * (B * Bᴴ * (A.pinv * A)) * (B * B.pinv) := by
              simp only [Matrix.mul_assoc]
        _ = (B.pinv * B.pinvᴴ * B.pinv) * (A.pinv * A * (B * Bᴴ)) * (B * B.pinv) := by
              rw [h1]
        _ = (B.pinv * B.pinvᴴ * B.pinv) * (A.pinv * A) * (B * Bᴴ * (B * B.pinv)) := by
              simp only [Matrix.mul_assoc]
        _ = (B.pinv * B.pinvᴴ * B.pinv) * (A.pinv * A * (B * Bᴴ)) := by
              rw [self_mul_conjTranspose_mul_self_mul_pinv]; simp only [Matrix.mul_assoc]
        _ = (B.pinv * B.pinvᴴ * B.pinv) * (B * Bᴴ * (A.pinv * A)) := by rw [h1]
        _ = (B.pinv * B.pinvᴴ * B.pinv * (B * Bᴴ)) * (A.pinv * A) := by
              simp only [Matrix.mul_assoc]
        _ = B.pinv * (A.pinv * A) := by
              rw [pinv_mul_conjTranspose_pinv_mul_pinv_mul_gram]
    calc (B.pinv * A.pinv) * (A * B) * (B.pinv * A.pinv)
        = (B.pinv * (A.pinv * A) * (B * B.pinv)) * A.pinv := by simp only [Matrix.mul_assoc]
      _ = (B.pinv * (A.pinv * A)) * A.pinv := by rw [hinner]
      _ = B.pinv * (A.pinv * A * A.pinv) := by simp only [Matrix.mul_assoc]
      _ = B.pinv * A.pinv := by rw [pinv_mul_self_mul_pinv]
  · have hAB : (A * B) * (B.pinv * A.pinv) = A.pinvᴴ * (Aᴴ * A * (B * B.pinv)) * A.pinv := by
      calc (A * B) * (B.pinv * A.pinv)
          = (A.pinvᴴ * Aᴴ * A) * B * (B.pinv * A.pinv) := by
              rw [conjTranspose_pinv_mul_conjTranspose_mul_self]
        _ = A.pinvᴴ * (Aᴴ * A * (B * B.pinv)) * A.pinv := by simp only [Matrix.mul_assoc]
    rw [hAB]
    have hH : (Aᴴ * A * (B * B.pinv)).IsHermitian := by
      rw [← h2]
      exact (isHermitian_mul_pinv_gram_iff_comm A B).mpr h2
    exact isHermitian_conjTranspose_mul_mul A.pinv hH
  · have hBA : (B.pinv * A.pinv) * (A * B) = B.pinv * (A.pinv * A * (B * Bᴴ)) * B.pinvᴴ := by
      calc (B.pinv * A.pinv) * (A * B)
          = (B.pinv * A.pinv) * (A * (B * Bᴴ * B.pinvᴴ)) := by
              rw [self_mul_conjTranspose_mul_conjTranspose_pinv]
        _ = B.pinv * (A.pinv * A * (B * Bᴴ)) * B.pinvᴴ := by simp only [Matrix.mul_assoc]
    rw [hBA]
    have hH : (A.pinv * A * (B * Bᴴ)).IsHermitian :=
      (isHermitian_pinv_mul_gram_iff_comm A B).mpr h1
    exact isHermitian_mul_mul_conjTranspose B.pinv hH

private lemma comm1_of_isMoorePenroseInverse {A : Matrix l m R} {B : Matrix m n R}
    (h : IsMoorePenroseInverse (A * B) (B.pinv * A.pinv)) :
    A.pinv * A * (B * Bᴴ) = B * Bᴴ * (A.pinv * A) := by
  classical
  let P : Matrix m m R := A.pinv * A
  let Q : Matrix m m R := B * B.pinv
  have hPH : Pᴴ = P := (isHermitian_pinv_mul A).eq
  have hQH : Qᴴ = Q := (isHermitian_mul_pinv B).eq
  have hP2 : P * P = P := by
    change A.pinv * A * (A.pinv * A) = A.pinv * A
    rw [← Matrix.mul_assoc, pinv_mul_self_mul_pinv]
  have hQ2 : Q * Q = Q := by
    change B * B.pinv * (B * B.pinv) = B * B.pinv
    rw [← Matrix.mul_assoc, mul_pinv_mul_self]
  have hPQP : P * Q * P * B = P * B := by
    have h1 := congrArg (A.pinv * ·) h.isInnerInverse.mul_mul_eq_self
    simpa only [P, Q, Matrix.mul_assoc] using h1
  let C : Matrix m n R := (1 - Q) * P * B
  have hCC : Cᴴ * C = 0 := by
    have h1Q : (1 - Q)ᴴ = 1 - Q := by
      rw [conjTranspose_sub, conjTranspose_one, hQH]
    have h1Q2 : (1 - Q) * (1 - Q) = 1 - Q := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        hQ2, sub_self, sub_zero]
    calc Cᴴ * C
        = Bᴴ * Pᴴ * (1 - Q)ᴴ * ((1 - Q) * P * B) := by
            simp only [C, conjTranspose_mul, Matrix.mul_assoc]
      _ = Bᴴ * P * ((1 - Q) * (1 - Q)) * P * B := by
            rw [hPH, h1Q]; simp only [Matrix.mul_assoc]
      _ = Bᴴ * P * (1 - Q) * P * B := by rw [h1Q2]
      _ = Bᴴ * (P * P * B - P * Q * P * B) := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub]
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hP2, hPQP, sub_self, Matrix.mul_zero]
  have hC0 : C = 0 := conjTranspose_mul_self_eq_zero.mp hCC
  have hQPB : Q * P * B = P * B := by
    have : P * B - Q * P * B = 0 := by
      simpa only [C, Matrix.sub_mul, Matrix.one_mul] using hC0
    exact (sub_eq_zero.mp this).symm
  have hBHPQ : Bᴴ * P * Q = Bᴴ * P := by
    have hT := congrArg conjTranspose hQPB
    simpa only [conjTranspose_mul, hPH, hQH, Matrix.mul_assoc] using hT
  have h4 : B.pinv * P * B = Bᴴ * P * B.pinvᴴ := by
    have hH := h.isHermitian_mul_right.eq
    have hAA : Aᴴ * A.pinvᴴ = P := by
      rw [← conjTranspose_mul, hPH]
    calc B.pinv * P * B = (B.pinv * A.pinv) * (A * B) := by simp only [P, Matrix.mul_assoc]
      _ = ((B.pinv * A.pinv) * (A * B))ᴴ := hH.symm
      _ = Bᴴ * (Aᴴ * A.pinvᴴ) * B.pinvᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Bᴴ * P * B.pinvᴴ := by rw [hAA]
  have hQPBH : Q * P * (B * Bᴴ) = B * Bᴴ * P * Q := by
    have hmul := congrArg (fun X ↦ B * X * Bᴴ) h4
    have hBpinvH : B.pinvᴴ * Bᴴ = Q := by
      rw [← conjTranspose_mul, hQH]
    calc Q * P * (B * Bᴴ)
        = B * (B.pinv * P * B) * Bᴴ := by simp only [Q, Matrix.mul_assoc]
      _ = B * (Bᴴ * P * B.pinvᴴ) * Bᴴ := hmul
      _ = B * Bᴴ * P * (B.pinvᴴ * Bᴴ) := by simp only [Matrix.mul_assoc]
      _ = B * Bᴴ * P * Q := by rw [hBpinvH]
  change P * (B * Bᴴ) = B * Bᴴ * P
  calc P * (B * Bᴴ)
      = (P * B) * Bᴴ := (Matrix.mul_assoc P B Bᴴ).symm
    _ = (Q * P * B) * Bᴴ := by rw [hQPB]
    _ = Q * P * (B * Bᴴ) := by simp only [Matrix.mul_assoc]
    _ = B * Bᴴ * P * Q := hQPBH
    _ = B * (Bᴴ * P * Q) := by simp only [Matrix.mul_assoc]
    _ = B * (Bᴴ * P) := by rw [hBHPQ]
    _ = B * Bᴴ * P := by rw [Matrix.mul_assoc]

private lemma comm2_of_isMoorePenroseInverse {A : Matrix l m R} {B : Matrix m n R}
    (h : IsMoorePenroseInverse (A * B) (B.pinv * A.pinv)) :
    B * B.pinv * (Aᴴ * A) = Aᴴ * A * (B * B.pinv) := by
  have hdual : IsMoorePenroseInverse (Bᴴ * Aᴴ) (Aᴴ.pinv * Bᴴ.pinv) := by
    rw [pinv_conjTranspose, pinv_conjTranspose, ← conjTranspose_mul, ← conjTranspose_mul]
    exact isMoorePenroseInverse_conjTranspose_iff.mpr h
  have h1 := comm1_of_isMoorePenroseInverse hdual
  have hBB : Bᴴ.pinv * Bᴴ = B * B.pinv := by
    rw [pinv_conjTranspose, ← conjTranspose_mul, (isHermitian_mul_pinv B).eq]
  simpa only [hBB, conjTranspose_conjTranspose] using h1

/-- **Greville's reverse-order law (Greville 1966, Theorem 2).** Over any star-ordered field `R`,
`(A * B).pinv = B.pinv * A.pinv` holds if and only if `A.pinv * A` commutes with `B * Bᴴ` and
`B * B.pinv` commutes with `Aᴴ * A`. -/
theorem pinv_mul_eq_pinv_mul_pinv_iff (A : Matrix l m R) (B : Matrix m n R) :
    (A * B).pinv = B.pinv * A.pinv ↔
      A.pinv * A * (B * Bᴴ) = B * Bᴴ * (A.pinv * A) ∧
        B * B.pinv * (Aᴴ * A) = Aᴴ * A * (B * B.pinv) := by
  rw [pinv_eq_iff_isMoorePenroseInverse]
  exact ⟨fun h ↦ ⟨comm1_of_isMoorePenroseInverse h, comm2_of_isMoorePenroseInverse h⟩,
    fun ⟨h1, h2⟩ ↦ isMoorePenroseInverse_mul_of_comm h1 h2⟩

/-- Hermitian formulation of Greville's reverse-order law: `(A * B).pinv = B.pinv * A.pinv` holds
if and only if both `A.pinv * A * (B * Bᴴ)` and `B * B.pinv * (Aᴴ * A)` are Hermitian. -/
theorem pinv_mul_eq_pinv_mul_pinv_iff_isHermitian (A : Matrix l m R) (B : Matrix m n R) :
    (A * B).pinv = B.pinv * A.pinv ↔
      (A.pinv * A * (B * Bᴴ)).IsHermitian ∧ (B * B.pinv * (Aᴴ * A)).IsHermitian := by
  rw [pinv_mul_eq_pinv_mul_pinv_iff, isHermitian_pinv_mul_gram_iff_comm,
    isHermitian_mul_pinv_gram_iff_comm]

/-- Original algebraic formulation of Greville (1966, Theorem 2): `(A * B).pinv = B.pinv * A.pinv`
holds if and only if `A.pinv * A * B * Bᴴ * Aᴴ = B * Bᴴ * Aᴴ` and
`B * B.pinv * Aᴴ * A * B = Aᴴ * A * B`. -/
theorem pinv_mul_eq_pinv_mul_pinv_iff_greville (A : Matrix l m R) (B : Matrix m n R) :
    (A * B).pinv = B.pinv * A.pinv ↔
      A.pinv * A * B * Bᴴ * Aᴴ = B * Bᴴ * Aᴴ ∧ B * B.pinv * Aᴴ * A * B = Aᴴ * A * B := by
  rw [pinv_mul_eq_pinv_mul_pinv_iff, greville_cond1_iff_comm, greville_cond2_iff_comm]

end Greville

section InvertibleFactor

variable {R l m : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype l] [Fintype m]

/-- Specialization of Greville's reverse-order law when the right factor `B` is invertible:
`B * B.pinv = 1`, so `(A * B).pinv = B.pinv * A.pinv` holds if and only if `A.pinv * A` commutes
with `B * Bᴴ`. -/
theorem pinv_mul_eq_pinv_mul_pinv_iff_of_isUnit_right [DecidableEq m]
    (A : Matrix l m R) {B : Matrix m m R} (hB : IsUnit B) :
    (A * B).pinv = B.pinv * A.pinv ↔
      A.pinv * A * (B * Bᴴ) = B * Bᴴ * (A.pinv * A) := by
  rw [pinv_mul_eq_pinv_mul_pinv_iff]
  have hBB : B * B.pinv = 1 := by
    rw [Matrix.IsUnit.pinv_eq_inv hB]
    exact B.mul_nonsing_inv ((isUnit_iff_isUnit_det B).mp hB)
  simp only [hBB, Matrix.one_mul, Matrix.mul_one, and_true]

/-- When `B` is invertible, `(A * B).pinv = B⁻¹ * A.pinv` holds if and only if
`A.pinv * A * (B * Bᴴ) = B * Bᴴ * (A.pinv * A)`. -/
theorem pinv_mul_eq_inv_mul_pinv_iff_of_isUnit [DecidableEq m]
    (A : Matrix l m R) {B : Matrix m m R} (hB : IsUnit B) :
    (A * B).pinv = B⁻¹ * A.pinv ↔
      A.pinv * A * (B * Bᴴ) = B * Bᴴ * (A.pinv * A) := by
  rw [← Matrix.IsUnit.pinv_eq_inv hB]
  exact pinv_mul_eq_pinv_mul_pinv_iff_of_isUnit_right A hB

/-- Dual specialization of Greville's reverse-order law when the left factor `A` is invertible:
`(A * B).pinv = B.pinv * A⁻¹` holds if and only if `B * B.pinv` commutes with `Aᴴ * A`. -/
theorem pinv_mul_eq_pinv_mul_inv_iff_of_isUnit [DecidableEq l]
    {A : Matrix l l R} (hA : IsUnit A) (B : Matrix l m R) :
    (A * B).pinv = B.pinv * A⁻¹ ↔
      B * B.pinv * (Aᴴ * A) = Aᴴ * A * (B * B.pinv) := by
  rw [← Matrix.IsUnit.pinv_eq_inv hA, pinv_mul_eq_pinv_mul_pinv_iff]
  have hAA : A.pinv * A = 1 := by
    rw [Matrix.IsUnit.pinv_eq_inv hA]
    exact A.nonsing_inv_mul ((isUnit_iff_isUnit_det A).mp hA)
  simp only [hAA, Matrix.one_mul, Matrix.mul_one, true_and]

/-- Trivial-star (e.g. `ℚ`, `ℝ`) transpose specialization of Greville's reverse-order law for an
invertible right factor `K`:
`(G * K).pinv = K.pinv * G.pinv ↔ G.pinv * G * (K * Kᵀ) = K * Kᵀ * (G.pinv * G)`. -/
theorem pinv_mul_eq_pinv_mul_pinv_iff_of_isUnit_transpose [TrivialStar R] [DecidableEq m]
    (G : Matrix l m R) {K : Matrix m m R} (hK : IsUnit K) :
    (G * K).pinv = K.pinv * G.pinv ↔
      G.pinv * G * (K * Kᵀ) = K * Kᵀ * (G.pinv * G) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    pinv_mul_eq_pinv_mul_pinv_iff_of_isUnit_right G hK

end InvertibleFactor

section Witnesses

/-- Concrete separation witness over any star-ordered field `R` (e.g. `ℚ`, `ℝ`, `ℂ`): for the
full-row-rank `1 × 2` matrix `A = [1, 0]` and the invertible upper-triangular `2 × 2` shear
`B = [[1, 1], [0, 1]]`, `B` is invertible and `A` has full row rank, yet
`(A * B).pinv ≠ B.pinv * A.pinv`. -/
theorem exists_pinv_mul_ne_pinv_mul_pinv {R : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] :
    ∃ (A : Matrix (Fin 1) (Fin 2) R) (B : Matrix (Fin 2) (Fin 2) R),
      Function.Injective A.vecMul ∧ IsUnit B ∧ (A * B).pinv ≠ B.pinv * A.pinv := by
  let A : Matrix (Fin 1) (Fin 2) R := Matrix.of ![![1, 0]]
  let B : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 1], ![0, 1]]
  have hAinj : Function.Injective A.vecMul := by
    intro v w h
    ext i
    fin_cases i
    have h0 := congrFun h 0
    simpa [A, vecMul, dotProduct] using h0
  have hBdet : B.det = 1 := by
    simp [B, Matrix.det_fin_two]
  have hBunit : IsUnit B := (isUnit_iff_isUnit_det B).mpr (by rw [hBdet]; exact isUnit_one)
  have hApinv : A.pinv = Matrix.of ![![1], ![0]] := by
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    rw [isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j <;>
        simp [A, Matrix.mul_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply]
    · refine IsHermitian.ext fun i j ↦ ?_
      fin_cases i; fin_cases j
      simp [A, Matrix.mul_apply]
    · refine IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply]
  refine ⟨A, B, hAinj, hBunit, ?_⟩
  rw [ne_eq, pinv_mul_eq_pinv_mul_pinv_iff_of_isUnit_right A hBunit]
  intro hcomm
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 1) hcomm
  rw [hApinv] at h01
  simp [A, B, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h01

end Witnesses

end Matrix
