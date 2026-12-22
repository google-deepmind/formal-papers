module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# General-Field Moore–Penrose Theory, Unitary Invariance, and Block Schur Inversion

This module extends `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse` from star-ordered fields
to general `*`-semirings, `*`-rings, commutative `*`-rings, and arbitrary `*`-fields without order
axioms, inside `namespace Matrix`:

1. **Semiring uniqueness and `{1,4}`/`{1,3}` synthesis**: over any `*`-semiring `R`, least-squares
   `{1,3}`-inverses induce a unique Hermitian range projector `A * G₁ = A * G₂`, minimum-norm
   `{1,4}`-inverses induce a unique Hermitian row-space projector `G₁ * A = G₂ * A`,
   Moore–Penrose `{1,2,3,4}`-inverses are unique (`IsMoorePenroseInverse.unique`,
   `subsingleton_isMoorePenroseInverse`), and combining a `{1,4}`-inverse `G₂` with a
   `{1,3}`-inverse `G₁` produces the Moore–Penrose inverse `G₂ * A * G₁`.
2. **Unitary, equivalence, and permutation invariance**: invariance of `IsMoorePenroseInverse`
   under two-sided unitary transformations (`U * A * Vᴴ`, `Uᴴ * A * V`, and `Matrix.unitaryGroup`),
   index equivalences (`Matrix.submatrix`), and permutation matrices (`Equiv.Perm.permMatrix`),
   together with `Matrix.pinv` corollaries over star-ordered fields.
3. **Arbitrary-field rank inverses and MacDuffee's characterization**: over any field `K`, full
   column/row rank yields explicit left/right inverses; over any commutative `*`-ring `R`,
   invertible Gram matrices `B * Bᴴ` or `Cᴴ * C` give explicit Moore–Penrose inverses; and over
   any `*`-field `K` (without order assumptions), a full-rank factorization `A = L * R₀` admits a
   Moore–Penrose inverse if and only if both `Lᴴ * L` and `R₀ * R₀ᴴ` are invertible.
4. **Noncommutative block Schur inversion**: over any ring `R`, `fromBlocks α β γ 1` is a unit if
   and only if its Schur complement `α - β * γ` is a unit, with explicit two-sided inverse over
   rings and `inv_fromBlocks_one` over commutative rings.
5. **Non-ordered-field sharpness witness**: every `StarRing` involution on `ZMod n` is the
   identity, and over `ZMod 5` the nonzero column vector `Matrix.of ![![1], ![2]]` has `Aᴴ * A = 0`
   and admits no Moore–Penrose inverse.

## Main declarations

- `Matrix.IsLeastSquaresInverse.mul_left_eq`, `Matrix.IsMinNormInverse.mul_right_eq`,
  `Matrix.IsMoorePenroseInverse.unique`, `Matrix.subsingleton_isMoorePenroseInverse`,
  `Matrix.IsMinNormInverse.mul_mul_isLeastSquaresInverse`,
  `Matrix.isLeastSquaresInverse_of_mul_eq_one`, `Matrix.isMinNormInverse_of_mul_eq_one`,
  `Matrix.IsMinNormInverse.mul_mul_conjTranspose_eq`,
  `Matrix.not_exists_isMoorePenroseInverse_of_conjTranspose_mul_self_eq_zero`.
- `Matrix.isMoorePenroseInverse_mul_conjTranspose_iff`,
  `Matrix.IsMoorePenroseInverse.mul_conjTranspose`,
  `Matrix.isMoorePenroseInverse_conjTranspose_mul_iff`,
  `Matrix.IsMoorePenroseInverse.conjTranspose_mul`,
  `Matrix.exists_isMoorePenroseInverse_mul_conjTranspose_iff`,
  `Matrix.exists_isMoorePenroseInverse_conjTranspose_mul_iff`,
  `Matrix.isMoorePenroseInverse_unitaryGroup_iff`,
  `Matrix.isMoorePenroseInverse_unitaryGroup_mul_iff`,
  `Matrix.IsMoorePenroseInverse.unitaryGroup_conj`,
  `Matrix.IsMoorePenroseInverse.unitaryGroup_mul`,
  `Matrix.exists_isMoorePenroseInverse_unitaryGroup_iff`,
  `Matrix.isMoorePenroseInverse_submatrix_iff`, `Matrix.IsMoorePenroseInverse.submatrix`,
  `Matrix.exists_isMoorePenroseInverse_submatrix_iff`,
  `Matrix.isMoorePenroseInverse_permMatrix_mul_permMatrix_iff`,
  `Matrix.IsMoorePenroseInverse.permMatrix_mul_permMatrix`,
  `Matrix.exists_isMoorePenroseInverse_permMatrix_mul_permMatrix_iff`,
  `Matrix.pinv_mul_conjTranspose`, `Matrix.pinv_unitaryGroup_conj`, `Matrix.pinv_submatrix`,
  `Matrix.pinv_permMatrix_mul_permMatrix`.
- `Matrix.exists_left_inv_of_rank_eq_card`, `Matrix.exists_right_inv_of_rank_eq_card`,
  `Matrix.IsUnit.isMoorePenroseInverse_conjTranspose_mul_inv`,
  `Matrix.IsUnit.isMinNormInverse_conjTranspose_mul_inv`,
  `Matrix.IsUnit.isMoorePenroseInverse_inv_mul_conjTranspose`,
  `Matrix.IsUnit.isLeastSquaresInverse_inv_mul_conjTranspose`,
  `Matrix.isMoorePenroseInverse_of_full_rank_isUnit_gram`,
  `Matrix.exists_isMoorePenroseInverse_iff_isUnit_gram_of_full_rank_mul`,
  `Matrix.isMoorePenroseInverse_iff_eq_of_full_rank_mul`,
  `Matrix.exists_isMoorePenroseInverse_iff_isUnit_conjTranspose_mul_self`,
  `Matrix.exists_isMoorePenroseInverse_iff_isUnit_mul_conjTranspose_self`.
- `Matrix.fromBlocks_one_mul_schurInv`, `Matrix.schurInv_mul_fromBlocks_one`,
  `Matrix.isUnit_fromBlocks_one_iff`, `Matrix.inv_fromBlocks_one`.
- `Matrix.zmod_star_eq_id`, `Matrix.zmodFiveStarRing_eq_id`,
  `Matrix.not_exists_isMoorePenroseInverse_zmod_five`,
  `Matrix.exists_starRing_zmod_five_not_isMoorePenroseInverse`.

## References

* Cláudia M. Araújo, Faustino A. Maciala, Pedro Patrício, *On generalized inverses of matrices
  associated with certain graph classes*, arXiv:2510.23529 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace Matrix

/-! ### 1. Semiring uniqueness and `{1,4}`/`{1,3}` synthesis -/

section SemiringUniqueness

variable {m n R : Type*} [Semiring R] [StarRing R] [Fintype m] [Fintype n]

/-- **Range-projector uniqueness over any `*`-semiring.** Any two least-squares
`{1,3}`-inverses `G₁` and `G₂` of `A` induce the same Hermitian range projector
`A * G₁ = A * G₂`. -/
theorem IsLeastSquaresInverse.mul_left_eq {A : Matrix m n R} {G₁ G₂ : Matrix n m R}
    (h₁ : IsLeastSquaresInverse A G₁) (h₂ : IsLeastSquaresInverse A G₂) :
    A * G₁ = A * G₂ := by
  calc A * G₁
      = (A * G₁)ᴴ := h₁.isHermitian_mul_left.eq.symm
    _ = G₁ᴴ * Aᴴ := conjTranspose_mul A G₁
    _ = G₁ᴴ * (A * G₂ * A)ᴴ := by rw [h₂.isInnerInverse.mul_mul_eq_self]
    _ = G₁ᴴ * (Aᴴ * (A * G₂)ᴴ) := by rw [conjTranspose_mul (A * G₂) A]
    _ = (G₁ᴴ * Aᴴ) * (A * G₂)ᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = (A * G₁)ᴴ * (A * G₂)ᴴ := by rw [conjTranspose_mul A G₁]
    _ = (A * G₁) * (A * G₂) := by
        rw [h₁.isHermitian_mul_left.eq, h₂.isHermitian_mul_left.eq]
    _ = (A * G₁ * A) * G₂ := by simp only [Matrix.mul_assoc]
    _ = A * G₂ := by rw [h₁.isInnerInverse.mul_mul_eq_self]

/-- **Row-space-projector uniqueness over any `*`-semiring.** Any two minimum-norm
`{1,4}`-inverses `G₁` and `G₂` of `A` induce the same Hermitian row-space projector
`G₁ * A = G₂ * A`. -/
theorem IsMinNormInverse.mul_right_eq {A : Matrix m n R} {G₁ G₂ : Matrix n m R}
    (h₁ : IsMinNormInverse A G₁) (h₂ : IsMinNormInverse A G₂) :
    G₁ * A = G₂ * A := by
  have h := (isLeastSquaresInverse_conjTranspose_iff.mpr h₁).mul_left_eq
    (isLeastSquaresInverse_conjTranspose_iff.mpr h₂)
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using congrArg conjTranspose h

/-- **Uniqueness of the Moore–Penrose inverse over any `*`-semiring.** Every matrix
`A : Matrix m n R` admits at most one Moore–Penrose `{1,2,3,4}`-inverse. -/
theorem IsMoorePenroseInverse.unique {A : Matrix m n R} {G₁ G₂ : Matrix n m R}
    (h₁ : IsMoorePenroseInverse A G₁) (h₂ : IsMoorePenroseInverse A G₂) :
    G₁ = G₂ :=
  calc G₁ = G₁ * A * G₁ := h₁.isOuterInverse.mul_mul_eq_right.symm
    _ = G₂ * A * G₁ := by rw [h₁.isMinNormInverse.mul_right_eq h₂.isMinNormInverse]
    _ = G₂ * (A * G₁) := Matrix.mul_assoc G₂ A G₁
    _ = G₂ * (A * G₂) := by rw [h₁.isLeastSquaresInverse.mul_left_eq h₂.isLeastSquaresInverse]
    _ = G₂ * A * G₂ := (Matrix.mul_assoc G₂ A G₂).symm
    _ = G₂ := h₂.isOuterInverse.mul_mul_eq_right

/-- The subtype of Moore–Penrose inverses of a matrix `A : Matrix m n R` over any `*`-semiring
`R` is a subsingleton. -/
theorem subsingleton_isMoorePenroseInverse (A : Matrix m n R) :
    Subsingleton { G : Matrix n m R // IsMoorePenroseInverse A G } :=
  ⟨fun ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ Subtype.ext (h₁.unique h₂)⟩

/-- Combining a minimum-norm `{1,4}`-inverse `G₂` and a least-squares `{1,3}`-inverse `G₁` of
`A` via `G₂ * A * G₁` produces a Moore–Penrose `{1,2,3,4}`-inverse of `A` over any
`*`-semiring `R`. -/
theorem IsMinNormInverse.mul_mul_isLeastSquaresInverse {A : Matrix m n R} {G₂ G₁ : Matrix n m R}
    (h₂ : IsMinNormInverse A G₂) (h₁ : IsLeastSquaresInverse A G₁) :
    IsMoorePenroseInverse A (G₂ * A * G₁) := by
  have hAG : A * (G₂ * A * G₁) = A * G₁ := by
    calc A * (G₂ * A * G₁)
        = (A * G₂ * A) * G₁ := by simp only [Matrix.mul_assoc]
      _ = A * G₁ := by rw [h₂.isInnerInverse.mul_mul_eq_self]
  have hGA : (G₂ * A * G₁) * A = G₂ * A := by
    calc (G₂ * A * G₁) * A
        = G₂ * (A * G₁ * A) := by simp only [Matrix.mul_assoc]
      _ = G₂ * A := by rw [h₁.isInnerInverse.mul_mul_eq_self]
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hAG, h₁.isInnerInverse.mul_mul_eq_self]
  · calc (G₂ * A * G₁) * A * (G₂ * A * G₁)
        = (G₂ * A) * (G₂ * A * G₁) := by rw [hGA]
      _ = G₂ * (A * G₂ * A) * G₁ := by simp only [Matrix.mul_assoc]
      _ = G₂ * A * G₁ := by rw [h₂.isInnerInverse.mul_mul_eq_self]
  · rw [hAG]
    exact h₁.isHermitian_mul_left
  · rw [hGA]
    exact h₂.isHermitian_mul_right

/-- Every minimum-norm `{1,4}`-inverse `G` of `A` satisfies the dual normal-equation matrix
identity `G * A * Aᴴ = Aᴴ`. -/
theorem IsMinNormInverse.mul_mul_conjTranspose_eq {A : Matrix m n R} {G : Matrix n m R}
    (h : IsMinNormInverse A G) : G * A * Aᴴ = Aᴴ := by
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using
    congrArg conjTranspose
      (isLeastSquaresInverse_conjTranspose_iff.mpr h).conjTranspose_mul_self_mul

/-- Over any `*`-semiring `R`, every right inverse `P` of `B` (`B * P = 1`) is a least-squares
`{1,3}`-inverse of `B`. -/
theorem isLeastSquaresInverse_of_mul_eq_one [DecidableEq m] {B : Matrix m n R} {P : Matrix n m R}
    (h : B * P = 1) : IsLeastSquaresInverse B P := by
  rw [isLeastSquaresInverse_iff, h, Matrix.one_mul]
  exact ⟨rfl, isHermitian_one⟩

/-- Over any `*`-semiring `R`, every left inverse `Q` of `C` (`Q * C = 1`) is a minimum-norm
`{1,4}`-inverse of `C`. -/
theorem isMinNormInverse_of_mul_eq_one [DecidableEq n] {C : Matrix m n R} {Q : Matrix n m R}
    (h : Q * C = 1) : IsMinNormInverse C Q := by
  rw [isMinNormInverse_iff, Matrix.mul_assoc, h, Matrix.mul_one]
  exact ⟨rfl, isHermitian_one⟩

/-- Over any `*`-semiring `R`, if `A ≠ 0` and `Aᴴ * A = 0`, then `A` admits no Moore–Penrose
inverse. -/
theorem not_exists_isMoorePenroseInverse_of_conjTranspose_mul_self_eq_zero {A : Matrix m n R}
    (hAne : A ≠ 0) (hAA : Aᴴ * A = 0) :
    ¬ ∃ G : Matrix n m R, IsMoorePenroseInverse A G := by
  rintro ⟨G, hG⟩
  have hnorm : Aᴴ * A * G = Aᴴ := hG.isLeastSquaresInverse.conjTranspose_mul_self_mul
  rw [hAA, Matrix.zero_mul] at hnorm
  have hA0 : A = 0 := by
    simpa only [conjTranspose_conjTranspose, conjTranspose_zero] using
      congrArg conjTranspose hnorm.symm
  exact hAne hA0

end SemiringUniqueness

/-! ### 2. Unitary, equivalence, and permutation invariance -/

section UnitarySemiring

variable {m m' n n' R : Type*} [Semiring R] [StarRing R]
  [Fintype m] [Fintype m'] [Fintype n] [Fintype n']

private lemma isMoorePenroseInverse_mul_conjTranspose_mp
    [DecidableEq m'] [DecidableEq n']
    {U : Matrix m' m R} {V : Matrix n' n R}
    (hU₂ : U * Uᴴ = 1) (hV₂ : V * Vᴴ = 1)
    {A : Matrix m n R} {G : Matrix n' m' R}
    (hG : IsMoorePenroseInverse A (Vᴴ * G * U)) :
    IsMoorePenroseInverse (U * A * Vᴴ) G := by
  rw [isMoorePenroseInverse_iff]
  have hAG : (U * A * Vᴴ) * G = U * (A * (Vᴴ * G * U)) * Uᴴ := by
    calc (U * A * Vᴴ) * G
        = (U * A * Vᴴ) * G * (U * Uᴴ) := by rw [hU₂, Matrix.mul_one]
      _ = U * (A * (Vᴴ * G * U)) * Uᴴ := by simp only [Matrix.mul_assoc]
  have hGA : G * (U * A * Vᴴ) = V * ((Vᴴ * G * U) * A) * Vᴴ := by
    calc G * (U * A * Vᴴ)
        = (V * Vᴴ) * G * (U * A * Vᴴ) := by rw [hV₂, Matrix.one_mul]
      _ = V * ((Vᴴ * G * U) * A) * Vᴴ := by simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (U * A * Vᴴ) * G * (U * A * Vᴴ)
        = U * (A * (Vᴴ * G * U) * A) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = U * A * Vᴴ := by rw [hG.isInnerInverse.mul_mul_eq_self]
  · calc G * (U * A * Vᴴ) * G
        = (V * Vᴴ) * G * (U * A * Vᴴ) * G * (U * Uᴴ) := by
            rw [hV₂, Matrix.one_mul, hU₂, Matrix.mul_one]
      _ = V * ((Vᴴ * G * U) * A * (Vᴴ * G * U)) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = (V * Vᴴ) * G * (U * Uᴴ) := by
            rw [hG.isOuterInverse.mul_mul_eq_right]
            simp only [Matrix.mul_assoc]
      _ = G := by rw [hV₂, hU₂, Matrix.one_mul, Matrix.mul_one]
  · rw [hAG]
    exact isHermitian_mul_mul_conjTranspose U hG.isHermitian_mul_left
  · rw [hGA]
    exact isHermitian_mul_mul_conjTranspose V hG.isHermitian_mul_right

private lemma isMoorePenroseInverse_mul_conjTranspose_mpr
    [DecidableEq m] [DecidableEq n]
    {U : Matrix m' m R} {V : Matrix n' n R}
    (hU₁ : Uᴴ * U = 1) (hV₁ : Vᴴ * V = 1)
    {A : Matrix m n R} {G : Matrix n' m' R}
    (hG : IsMoorePenroseInverse (U * A * Vᴴ) G) :
    IsMoorePenroseInverse A (Vᴴ * G * U) := by
  rw [isMoorePenroseInverse_iff]
  have hAG : A * (Vᴴ * G * U) = Uᴴ * ((U * A * Vᴴ) * G) * U := by
    calc A * (Vᴴ * G * U)
        = (Uᴴ * U) * A * (Vᴴ * G * U) := by rw [hU₁, Matrix.one_mul]
      _ = Uᴴ * ((U * A * Vᴴ) * G) * U := by simp only [Matrix.mul_assoc]
  have hGA : (Vᴴ * G * U) * A = Vᴴ * (G * (U * A * Vᴴ)) * V := by
    calc (Vᴴ * G * U) * A
        = (Vᴴ * G * U) * A * (Vᴴ * V) := by rw [hV₁, Matrix.mul_one]
      _ = Vᴴ * (G * (U * A * Vᴴ)) * V := by simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc A * (Vᴴ * G * U) * A
        = (Uᴴ * U) * A * (Vᴴ * G * U) * A * (Vᴴ * V) := by
            rw [hU₁, Matrix.one_mul, hV₁, Matrix.mul_one]
      _ = Uᴴ * ((U * A * Vᴴ) * G * (U * A * Vᴴ)) * V := by simp only [Matrix.mul_assoc]
      _ = (Uᴴ * U) * A * (Vᴴ * V) := by
            rw [hG.isInnerInverse.mul_mul_eq_self]
            simp only [Matrix.mul_assoc]
      _ = A := by rw [hU₁, hV₁, Matrix.one_mul, Matrix.mul_one]
  · calc (Vᴴ * G * U) * A * (Vᴴ * G * U)
        = Vᴴ * (G * (U * A * Vᴴ) * G) * U := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * G * U := by rw [hG.isOuterInverse.mul_mul_eq_right]
  · rw [hAG]
    exact isHermitian_conjTranspose_mul_mul U hG.isHermitian_mul_left
  · rw [hGA]
    exact isHermitian_conjTranspose_mul_mul V hG.isHermitian_mul_right

/-- **Unitary equivalence invariance over any `*`-semiring.** If `U` and `V` satisfy
`Uᴴ * U = 1`, `U * Uᴴ = 1`, `Vᴴ * V = 1`, and `V * Vᴴ = 1`, then `G` is a Moore–Penrose inverse
of `U * A * Vᴴ` if and only if `Vᴴ * G * U` is a Moore–Penrose inverse of `A`. -/
theorem isMoorePenroseInverse_mul_conjTranspose_iff
    [DecidableEq m] [DecidableEq m'] [DecidableEq n] [DecidableEq n']
    {U : Matrix m' m R} {V : Matrix n' n R}
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (hV₁ : Vᴴ * V = 1) (hV₂ : V * Vᴴ = 1)
    {A : Matrix m n R} {G : Matrix n' m' R} :
    IsMoorePenroseInverse (U * A * Vᴴ) G ↔ IsMoorePenroseInverse A (Vᴴ * G * U) :=
  ⟨isMoorePenroseInverse_mul_conjTranspose_mpr hU₁ hV₁,
    isMoorePenroseInverse_mul_conjTranspose_mp hU₂ hV₂⟩

/-- Transporting a Moore–Penrose inverse along a two-sided unitary transformation `U * A * Vᴴ`:
if `G` is a Moore–Penrose inverse of `A`, then `V * G * Uᴴ` is a Moore–Penrose inverse of
`U * A * Vᴴ`. -/
theorem IsMoorePenroseInverse.mul_conjTranspose
    [DecidableEq m] [DecidableEq m'] [DecidableEq n] [DecidableEq n']
    {A : Matrix m n R} {G : Matrix n m R} (hG : IsMoorePenroseInverse A G)
    {U : Matrix m' m R} {V : Matrix n' n R}
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (hV₁ : Vᴴ * V = 1) (hV₂ : V * Vᴴ = 1) :
    IsMoorePenroseInverse (U * A * Vᴴ) (V * G * Uᴴ) := by
  refine (isMoorePenroseInverse_mul_conjTranspose_iff hU₁ hU₂ hV₁ hV₂).mpr ?_
  simpa only [Matrix.mul_assoc, hU₁, Matrix.mul_one, ← Matrix.mul_assoc Vᴴ V G, hV₁,
    Matrix.one_mul] using hG

/-- **Dual unitary equivalence invariance over any `*`-semiring.** If `U` and `V` satisfy
`Uᴴ * U = 1`, `U * Uᴴ = 1`, `Vᴴ * V = 1`, and `V * Vᴴ = 1`, then `G` is a Moore–Penrose inverse
of `Uᴴ * A * V` if and only if `V * G * Uᴴ` is a Moore–Penrose inverse of `A`. -/
theorem isMoorePenroseInverse_conjTranspose_mul_iff
    [DecidableEq m] [DecidableEq m'] [DecidableEq n] [DecidableEq n']
    {U : Matrix m m' R} {V : Matrix n n' R}
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (hV₁ : Vᴴ * V = 1) (hV₂ : V * Vᴴ = 1)
    {A : Matrix m n R} {G : Matrix n' m' R} :
    IsMoorePenroseInverse (Uᴴ * A * V) G ↔ IsMoorePenroseInverse A (V * G * Uᴴ) := by
  have hU₁' : Uᴴᴴ * Uᴴ = 1 := by simpa only [conjTranspose_conjTranspose] using hU₂
  have hU₂' : Uᴴ * Uᴴᴴ = 1 := by simpa only [conjTranspose_conjTranspose] using hU₁
  have hV₁' : Vᴴᴴ * Vᴴ = 1 := by simpa only [conjTranspose_conjTranspose] using hV₂
  have hV₂' : Vᴴ * Vᴴᴴ = 1 := by simpa only [conjTranspose_conjTranspose] using hV₁
  simpa only [conjTranspose_conjTranspose] using
    isMoorePenroseInverse_mul_conjTranspose_iff hU₁' hU₂' hV₁' hV₂' (A := A) (G := G)

/-- Transporting a Moore–Penrose inverse along `Uᴴ * A * V`: if `G` is a Moore–Penrose inverse of
`A`, then `Vᴴ * G * U` is a Moore–Penrose inverse of `Uᴴ * A * V`. -/
theorem IsMoorePenroseInverse.conjTranspose_mul
    [DecidableEq m] [DecidableEq m'] [DecidableEq n] [DecidableEq n']
    {A : Matrix m n R} {G : Matrix n m R} (hG : IsMoorePenroseInverse A G)
    {U : Matrix m m' R} {V : Matrix n n' R}
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (hV₁ : Vᴴ * V = 1) (hV₂ : V * Vᴴ = 1) :
    IsMoorePenroseInverse (Uᴴ * A * V) (Vᴴ * G * U) := by
  refine (isMoorePenroseInverse_conjTranspose_mul_iff hU₁ hU₂ hV₁ hV₂).mpr ?_
  simpa only [Matrix.mul_assoc, hU₂, Matrix.mul_one, ← Matrix.mul_assoc V Vᴴ G, hV₂,
    Matrix.one_mul] using hG

/-- Existence of a Moore–Penrose inverse is invariant under two-sided unitary transformations
`U * A * Vᴴ` over any `*`-semiring `R`. -/
theorem exists_isMoorePenroseInverse_mul_conjTranspose_iff
    [DecidableEq m] [DecidableEq m'] [DecidableEq n] [DecidableEq n']
    {U : Matrix m' m R} {V : Matrix n' n R}
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (hV₁ : Vᴴ * V = 1) (hV₂ : V * Vᴴ = 1)
    (A : Matrix m n R) :
    (∃ G : Matrix n' m' R, IsMoorePenroseInverse (U * A * Vᴴ) G) ↔
      ∃ G : Matrix n m R, IsMoorePenroseInverse A G :=
  ⟨fun ⟨G, hG⟩ ↦ ⟨Vᴴ * G * U,
      (isMoorePenroseInverse_mul_conjTranspose_iff hU₁ hU₂ hV₁ hV₂).mp hG⟩,
    fun ⟨G, hG⟩ ↦ ⟨V * G * Uᴴ, hG.mul_conjTranspose hU₁ hU₂ hV₁ hV₂⟩⟩

/-- Existence of a Moore–Penrose inverse is invariant under two-sided unitary transformations
`Uᴴ * A * V` over any `*`-semiring `R`. -/
theorem exists_isMoorePenroseInverse_conjTranspose_mul_iff
    [DecidableEq m] [DecidableEq m'] [DecidableEq n] [DecidableEq n']
    {U : Matrix m m' R} {V : Matrix n n' R}
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (hV₁ : Vᴴ * V = 1) (hV₂ : V * Vᴴ = 1)
    (A : Matrix m n R) :
    (∃ G : Matrix n' m' R, IsMoorePenroseInverse (Uᴴ * A * V) G) ↔
      ∃ G : Matrix n m R, IsMoorePenroseInverse A G :=
  ⟨fun ⟨G, hG⟩ ↦ ⟨V * G * Uᴴ,
      (isMoorePenroseInverse_conjTranspose_mul_iff hU₁ hU₂ hV₁ hV₂).mp hG⟩,
    fun ⟨G, hG⟩ ↦ ⟨Vᴴ * G * U, hG.conjTranspose_mul hU₁ hU₂ hV₁ hV₂⟩⟩

end UnitarySemiring

section UnitaryGroup

variable {m n R : Type*} [CommRing R] [StarRing R]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma unitaryGroup_conjTranspose_mul (U : unitaryGroup m R) :
    (U : Matrix m m R)ᴴ * (U : Matrix m m R) = 1 := by
  simpa only [star_eq_conjTranspose] using (Unitary.mem_iff.mp U.property).1

private lemma unitaryGroup_mul_conjTranspose (U : unitaryGroup m R) :
    (U : Matrix m m R) * (U : Matrix m m R)ᴴ = 1 := by
  simpa only [star_eq_conjTranspose] using (Unitary.mem_iff.mp U.property).2

/-- Unitary invariance of Moore–Penrose inverses for `U : unitaryGroup m R` and
`V : unitaryGroup n R` under `U * A * Vᴴ`. -/
theorem isMoorePenroseInverse_unitaryGroup_iff (U : unitaryGroup m R) (V : unitaryGroup n R)
    {A : Matrix m n R} {G : Matrix n m R} :
    IsMoorePenroseInverse ((U : Matrix m m R) * A * (V : Matrix n n R)ᴴ) G ↔
      IsMoorePenroseInverse A ((V : Matrix n n R)ᴴ * G * (U : Matrix m m R)) :=
  isMoorePenroseInverse_mul_conjTranspose_iff (unitaryGroup_conjTranspose_mul U)
    (unitaryGroup_mul_conjTranspose U) (unitaryGroup_conjTranspose_mul V)
    (unitaryGroup_mul_conjTranspose V)

/-- Unitary invariance of Moore–Penrose inverses for `U : unitaryGroup m R` and
`V : unitaryGroup n R` under `U * A * V`. -/
theorem isMoorePenroseInverse_unitaryGroup_mul_iff (U : unitaryGroup m R) (V : unitaryGroup n R)
    {A : Matrix m n R} {G : Matrix n m R} :
    IsMoorePenroseInverse ((U : Matrix m m R) * A * (V : Matrix n n R)) G ↔
      IsMoorePenroseInverse A ((V : Matrix n n R) * G * (U : Matrix m m R)) := by
  have h := isMoorePenroseInverse_unitaryGroup_iff U V⁻¹ (A := A) (G := G)
  simpa only [UnitaryGroup.inv_val, star_eq_conjTranspose, conjTranspose_conjTranspose] using h

/-- Transporting a Moore–Penrose inverse along `U * A * Vᴴ` for unitary group elements `U` and
`V`. -/
theorem IsMoorePenroseInverse.unitaryGroup_conj {A : Matrix m n R} {G : Matrix n m R}
    (hG : IsMoorePenroseInverse A G) (U : unitaryGroup m R) (V : unitaryGroup n R) :
    IsMoorePenroseInverse ((U : Matrix m m R) * A * (V : Matrix n n R)ᴴ)
      ((V : Matrix n n R) * G * (U : Matrix m m R)ᴴ) :=
  hG.mul_conjTranspose (unitaryGroup_conjTranspose_mul U) (unitaryGroup_mul_conjTranspose U)
    (unitaryGroup_conjTranspose_mul V) (unitaryGroup_mul_conjTranspose V)

/-- Transporting a Moore–Penrose inverse along `U * A * V` for unitary group elements `U` and
`V`. -/
theorem IsMoorePenroseInverse.unitaryGroup_mul {A : Matrix m n R} {G : Matrix n m R}
    (hG : IsMoorePenroseInverse A G) (U : unitaryGroup m R) (V : unitaryGroup n R) :
    IsMoorePenroseInverse ((U : Matrix m m R) * A * (V : Matrix n n R))
      ((V : Matrix n n R)ᴴ * G * (U : Matrix m m R)ᴴ) := by
  have h := hG.unitaryGroup_conj U V⁻¹
  simpa only [UnitaryGroup.inv_val, star_eq_conjTranspose, conjTranspose_conjTranspose] using h

/-- Existence of a Moore–Penrose inverse is invariant under `unitaryGroup` equivalence
`U * A * Vᴴ`. -/
theorem exists_isMoorePenroseInverse_unitaryGroup_iff (U : unitaryGroup m R)
    (V : unitaryGroup n R) (A : Matrix m n R) :
    (∃ G : Matrix n m R, IsMoorePenroseInverse ((U : Matrix m m R) * A * (V : Matrix n n R)ᴴ) G) ↔
      ∃ G : Matrix n m R, IsMoorePenroseInverse A G :=
  exists_isMoorePenroseInverse_mul_conjTranspose_iff (unitaryGroup_conjTranspose_mul U)
    (unitaryGroup_mul_conjTranspose U) (unitaryGroup_conjTranspose_mul V)
    (unitaryGroup_mul_conjTranspose V) A

end UnitaryGroup

section SubmatrixAndPermutation

private lemma submatrix_equiv_eq_iff {m m' n n' R : Type*} {A B : Matrix m n R}
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    A.submatrix e₁ e₂ = B.submatrix e₁ e₂ ↔ A = B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h' := congrArg (·.submatrix e₁.symm e₂.symm) h
  simpa only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using h'

variable {m m' n n' R : Type*} [Semiring R] [StarRing R]
  [Fintype m] [Fintype m'] [Fintype n] [Fintype n']

/-- **Index-equivalence invariance of Moore–Penrose inverses.** Reindexing rows and columns of
`A : Matrix m n R` along equivalences `e₁ : m' ≃ m` and `e₂ : n' ≃ n` preserves Moore–Penrose
inverses over any `*`-semiring `R`. -/
theorem isMoorePenroseInverse_submatrix_iff {A : Matrix m n R} {G : Matrix n' m' R}
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    IsMoorePenroseInverse (A.submatrix e₁ e₂) G ↔
      IsMoorePenroseInverse A (G.submatrix e₂.symm e₁.symm) := by
  obtain ⟨G₀, rfl⟩ : ∃ G₀ : Matrix n m R, G = G₀.submatrix e₂ e₁ :=
    ⟨G.submatrix e₂.symm e₁.symm, by
      simp only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]⟩
  simp only [isMoorePenroseInverse_iff, submatrix_mul_equiv, submatrix_equiv_eq_iff,
    isHermitian_submatrix_equiv, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]

/-- Transporting a Moore–Penrose inverse along row and column index equivalences `e₁` and `e₂`. -/
theorem IsMoorePenroseInverse.submatrix {A : Matrix m n R} {G : Matrix n m R}
    (hG : IsMoorePenroseInverse A G) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    IsMoorePenroseInverse (A.submatrix e₁ e₂) (G.submatrix e₂ e₁) := by
  refine (isMoorePenroseInverse_submatrix_iff e₁ e₂).mpr ?_
  simpa only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using hG

/-- Existence of a Moore–Penrose inverse is invariant under row and column index equivalences
over any `*`-semiring `R`. -/
theorem exists_isMoorePenroseInverse_submatrix_iff (e₁ : m' ≃ m) (e₂ : n' ≃ n)
    (A : Matrix m n R) :
    (∃ G : Matrix n' m' R, IsMoorePenroseInverse (A.submatrix e₁ e₂) G) ↔
      ∃ G : Matrix n m R, IsMoorePenroseInverse A G :=
  ⟨fun ⟨G, hG⟩ ↦ ⟨G.submatrix e₂.symm e₁.symm, (isMoorePenroseInverse_submatrix_iff e₁ e₂).mp hG⟩,
    fun ⟨G, hG⟩ ↦ ⟨G.submatrix e₂ e₁, hG.submatrix e₁ e₂⟩⟩

private lemma permMatrix_conjTranspose_mul [DecidableEq m] (σ : Equiv.Perm m) :
    (σ.permMatrix R)ᴴ * σ.permMatrix R = 1 := by
  rw [conjTranspose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

private lemma permMatrix_mul_conjTranspose [DecidableEq m] (σ : Equiv.Perm m) :
    σ.permMatrix R * (σ.permMatrix R)ᴴ = 1 := by
  rw [conjTranspose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]

/-- **Permutation-matrix invariance of Moore–Penrose inverses.** Over any `*`-semiring `R`,
`G` is a Moore–Penrose inverse of `σ.permMatrix R * A * τ.permMatrix R` if and only if
`τ.permMatrix R * G * σ.permMatrix R` is a Moore–Penrose inverse of `A`. -/
theorem isMoorePenroseInverse_permMatrix_mul_permMatrix_iff
    [DecidableEq m] [DecidableEq n] (σ : Equiv.Perm m) (τ : Equiv.Perm n)
    {A : Matrix m n R} {G : Matrix n m R} :
    IsMoorePenroseInverse (σ.permMatrix R * A * τ.permMatrix R) G ↔
      IsMoorePenroseInverse A (τ.permMatrix R * G * σ.permMatrix R) := by
  have h := isMoorePenroseInverse_mul_conjTranspose_iff
    (permMatrix_conjTranspose_mul (R := R) σ) (permMatrix_mul_conjTranspose (R := R) σ)
    (permMatrix_conjTranspose_mul (R := R) τ⁻¹) (permMatrix_mul_conjTranspose (R := R) τ⁻¹)
    (A := A) (G := G)
  simpa only [conjTranspose_permMatrix, inv_inv] using h

/-- Transporting a Moore–Penrose inverse along left and right permutation matrices: if `G` is a
Moore–Penrose inverse of `A`, then `τ⁻¹.permMatrix R * G * σ⁻¹.permMatrix R` is a Moore–Penrose
inverse of `σ.permMatrix R * A * τ.permMatrix R`. -/
theorem IsMoorePenroseInverse.permMatrix_mul_permMatrix
    [DecidableEq m] [DecidableEq n] {A : Matrix m n R} {G : Matrix n m R}
    (hG : IsMoorePenroseInverse A G) (σ : Equiv.Perm m) (τ : Equiv.Perm n) :
    IsMoorePenroseInverse (σ.permMatrix R * A * τ.permMatrix R)
      (τ⁻¹.permMatrix R * G * σ⁻¹.permMatrix R) := by
  have h := hG.mul_conjTranspose
    (permMatrix_conjTranspose_mul (R := R) σ) (permMatrix_mul_conjTranspose (R := R) σ)
    (permMatrix_conjTranspose_mul (R := R) τ⁻¹) (permMatrix_mul_conjTranspose (R := R) τ⁻¹)
  simpa only [conjTranspose_permMatrix, inv_inv] using h

/-- Existence of a Moore–Penrose inverse is invariant under left and right multiplication by
permutation matrices over any `*`-semiring `R`. -/
theorem exists_isMoorePenroseInverse_permMatrix_mul_permMatrix_iff
    [DecidableEq m] [DecidableEq n] (σ : Equiv.Perm m) (τ : Equiv.Perm n) (A : Matrix m n R) :
    (∃ G : Matrix n m R, IsMoorePenroseInverse (σ.permMatrix R * A * τ.permMatrix R) G) ↔
      ∃ G : Matrix n m R, IsMoorePenroseInverse A G :=
  ⟨fun ⟨G, hG⟩ ↦ ⟨τ.permMatrix R * G * σ.permMatrix R,
      (isMoorePenroseInverse_permMatrix_mul_permMatrix_iff σ τ).mp hG⟩,
    fun ⟨G, hG⟩ ↦ ⟨τ⁻¹.permMatrix R * G * σ⁻¹.permMatrix R, hG.permMatrix_mul_permMatrix σ τ⟩⟩

end SubmatrixAndPermutation

section StarOrderedFieldInvariance

variable {m m' n n' R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype m'] [Fintype n] [Fintype n']

/-- Over a star-ordered field `R`, `Matrix.pinv` satisfies `(U * A * Vᴴ).pinv = V * A.pinv * Uᴴ`
for two-sided unitary transforms `U` and `V`. -/
theorem pinv_mul_conjTranspose [DecidableEq m] [DecidableEq m'] [DecidableEq n] [DecidableEq n']
    {U : Matrix m' m R} {V : Matrix n' n R}
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (hV₁ : Vᴴ * V = 1) (hV₂ : V * Vᴴ = 1)
    (A : Matrix m n R) :
    (U * A * Vᴴ).pinv = V * A.pinv * Uᴴ :=
  pinv_eq_iff_isMoorePenroseInverse.mpr
    ((isMoorePenroseInverse_pinv A).mul_conjTranspose hU₁ hU₂ hV₁ hV₂)

/-- Over a star-ordered field `R`, `Matrix.pinv` commutes with `unitaryGroup` equivalence:
`((U : Matrix m m R) * A * (V : Matrix n n R)ᴴ).pinv = V * A.pinv * Uᴴ`. -/
theorem pinv_unitaryGroup_conj [DecidableEq m] [DecidableEq n]
    (U : unitaryGroup m R) (V : unitaryGroup n R) (A : Matrix m n R) :
    ((U : Matrix m m R) * A * (V : Matrix n n R)ᴴ).pinv =
      (V : Matrix n n R) * A.pinv * (U : Matrix m m R)ᴴ :=
  pinv_eq_iff_isMoorePenroseInverse.mpr ((isMoorePenroseInverse_pinv A).unitaryGroup_conj U V)

/-- Over a star-ordered field `R`, `Matrix.pinv` commutes with row and column reindexing by
equivalences `e₁ : m' ≃ m` and `e₂ : n' ≃ n`. -/
theorem pinv_submatrix (e₁ : m' ≃ m) (e₂ : n' ≃ n) (A : Matrix m n R) :
    (A.submatrix e₁ e₂).pinv = A.pinv.submatrix e₂ e₁ :=
  pinv_eq_iff_isMoorePenroseInverse.mpr ((isMoorePenroseInverse_pinv A).submatrix e₁ e₂)

/-- Over a star-ordered field `R`, `Matrix.pinv` respects left and right multiplication by
permutation matrices. -/
theorem pinv_permMatrix_mul_permMatrix [DecidableEq m] [DecidableEq n]
    (σ : Equiv.Perm m) (τ : Equiv.Perm n) (A : Matrix m n R) :
    (σ.permMatrix R * A * τ.permMatrix R).pinv = τ⁻¹.permMatrix R * A.pinv * σ⁻¹.permMatrix R :=
  pinv_eq_iff_isMoorePenroseInverse.mpr
    ((isMoorePenroseInverse_pinv A).permMatrix_mul_permMatrix σ τ)

end StarOrderedFieldInvariance

/-! ### 3. Arbitrary-field rank inverses and MacDuffee's characterization -/

section FieldRankInverses

variable {K m n k : Type*} [Field K] [Fintype m] [Fintype n] [Fintype k]

/-- Over an arbitrary field `K`, every matrix `L : Matrix m k K` of full column rank
`L.rank = Fintype.card k` admits a left inverse `P : Matrix k m K` with `P * L = 1`. -/
theorem exists_left_inv_of_rank_eq_card [DecidableEq k] (L : Matrix m k K)
    (hL : L.rank = Fintype.card k) :
    ∃ P : Matrix k m K, P * L = 1 :=
  vecMul_surjective_iff_exists_left_inverse.mp (vecMul_surjective_iff_rank_eq_card.mpr hL)

/-- Over an arbitrary field `K`, every matrix `R₀ : Matrix k n K` of full row rank
`R₀.rank = Fintype.card k` admits a right inverse `Q : Matrix n k K` with `R₀ * Q = 1`. -/
theorem exists_right_inv_of_rank_eq_card [DecidableEq k] (R₀ : Matrix k n K)
    (hR₀ : R₀.rank = Fintype.card k) :
    ∃ Q : Matrix n k K, R₀ * Q = 1 :=
  mulVec_surjective_iff_exists_right_inverse.mp (mulVec_surjective_iff_rank_eq_card.mpr hR₀)

end FieldRankInverses

section CommRingGram

variable {R m n k : Type*} [CommRing R] [StarRing R] [Fintype m] [Fintype n] [Fintype k]

/-- Over any commutative `*`-ring `R`, if `B * Bᴴ` is a unit, then `Bᴴ * (B * Bᴴ)⁻¹` is a
Moore–Penrose inverse of `B`. -/
theorem IsUnit.isMoorePenroseInverse_conjTranspose_mul_inv [DecidableEq m]
    {B : Matrix m n R} (hB : IsUnit (B * Bᴴ)) :
    IsMoorePenroseInverse B (Bᴴ * (B * Bᴴ)⁻¹) := by
  have hdet : IsUnit (B * Bᴴ).det := (isUnit_iff_isUnit_det _).mp hB
  have hBB : (B * Bᴴ) * (B * Bᴴ)⁻¹ = 1 := (B * Bᴴ).mul_nonsing_inv hdet
  have hB'B : (B * Bᴴ)⁻¹ * (B * Bᴴ) = 1 := (B * Bᴴ).nonsing_inv_mul hdet
  have hBG : B * (Bᴴ * (B * Bᴴ)⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, hBB]
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hBG, Matrix.one_mul]
  · calc (Bᴴ * (B * Bᴴ)⁻¹) * B * (Bᴴ * (B * Bᴴ)⁻¹)
        = Bᴴ * ((B * Bᴴ)⁻¹ * (B * Bᴴ)) * (B * Bᴴ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Bᴴ * (B * Bᴴ)⁻¹ := by rw [hB'B, Matrix.mul_one]
  · rw [hBG]
    exact isHermitian_one
  · exact isHermitian_conjTranspose_mul_mul B (isHermitian_mul_conjTranspose_self B).inv

/-- Over any commutative `*`-ring `R`, if `B * Bᴴ` is a unit, then `Bᴴ * (B * Bᴴ)⁻¹` is a
minimum-norm `{1,4}`-inverse of `B`. -/
theorem IsUnit.isMinNormInverse_conjTranspose_mul_inv [DecidableEq m]
    {B : Matrix m n R} (hB : IsUnit (B * Bᴴ)) :
    IsMinNormInverse B (Bᴴ * (B * Bᴴ)⁻¹) :=
  (IsUnit.isMoorePenroseInverse_conjTranspose_mul_inv hB).isMinNormInverse

/-- Over any commutative `*`-ring `R`, if `Cᴴ * C` is a unit, then `(Cᴴ * C)⁻¹ * Cᴴ` is a
Moore–Penrose inverse of `C`. -/
theorem IsUnit.isMoorePenroseInverse_inv_mul_conjTranspose [DecidableEq n]
    {C : Matrix m n R} (hC : IsUnit (Cᴴ * C)) :
    IsMoorePenroseInverse C ((Cᴴ * C)⁻¹ * Cᴴ) := by
  have hC' : IsUnit (Cᴴ * Cᴴᴴ) := by simpa only [conjTranspose_conjTranspose] using hC
  have hMP := IsUnit.isMoorePenroseInverse_conjTranspose_mul_inv hC'
  have hMP' : IsMoorePenroseInverse Cᴴ (((Cᴴ * C)⁻¹ * Cᴴ)ᴴ) := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv,
      (isHermitian_conjTranspose_mul_self C).eq] using hMP
  exact isMoorePenroseInverse_conjTranspose_iff.mp hMP'

/-- Over any commutative `*`-ring `R`, if `Cᴴ * C` is a unit, then `(Cᴴ * C)⁻¹ * Cᴴ` is a
least-squares `{1,3}`-inverse of `C`. -/
theorem IsUnit.isLeastSquaresInverse_inv_mul_conjTranspose [DecidableEq n]
    {C : Matrix m n R} (hC : IsUnit (Cᴴ * C)) :
    IsLeastSquaresInverse C ((Cᴴ * C)⁻¹ * Cᴴ) :=
  (IsUnit.isMoorePenroseInverse_inv_mul_conjTranspose hC).isLeastSquaresInverse

/-- **MacDuffee's explicit formula over commutative `*`-rings.** If `A = L * R₀` and both Gram
matrices `Lᴴ * L` and `R₀ * R₀ᴴ` are units, then `R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ` is the
Moore–Penrose inverse of `A`. -/
theorem isMoorePenroseInverse_of_full_rank_isUnit_gram [DecidableEq k]
    {A : Matrix m n R} {L : Matrix m k R} {R₀ : Matrix k n R}
    (hA : A = L * R₀) (hL : IsUnit (Lᴴ * L)) (hR₀ : IsUnit (R₀ * R₀ᴴ)) :
    IsMoorePenroseInverse A (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ) := by
  subst hA
  have hLdet : IsUnit (Lᴴ * L).det := (isUnit_iff_isUnit_det _).mp hL
  have hRdet : IsUnit (R₀ * R₀ᴴ).det := (isUnit_iff_isUnit_det _).mp hR₀
  have hLL' : (Lᴴ * L)⁻¹ * (Lᴴ * L) = 1 := (Lᴴ * L).nonsing_inv_mul hLdet
  have hRR : (R₀ * R₀ᴴ) * (R₀ * R₀ᴴ)⁻¹ = 1 := (R₀ * R₀ᴴ).mul_nonsing_inv hRdet
  have hRR' : (R₀ * R₀ᴴ)⁻¹ * (R₀ * R₀ᴴ) = 1 := (R₀ * R₀ᴴ).nonsing_inv_mul hRdet
  have hAG : (L * R₀) * (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ) = L * (Lᴴ * L)⁻¹ * Lᴴ := by
    calc (L * R₀) * (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ)
        = L * ((R₀ * R₀ᴴ) * (R₀ * R₀ᴴ)⁻¹) * (Lᴴ * L)⁻¹ * Lᴴ := by simp only [Matrix.mul_assoc]
      _ = L * (Lᴴ * L)⁻¹ * Lᴴ := by rw [hRR, Matrix.mul_one]
  have hGA : (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ) * (L * R₀) = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * R₀ := by
    calc (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ) * (L * R₀)
        = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * ((Lᴴ * L)⁻¹ * (Lᴴ * L)) * R₀ := by simp only [Matrix.mul_assoc]
      _ = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * R₀ := by rw [hLL', Matrix.mul_one]
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (L * R₀) * (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ) * (L * R₀)
        = (L * (Lᴴ * L)⁻¹ * Lᴴ) * (L * R₀) := by rw [hAG]
      _ = L * ((Lᴴ * L)⁻¹ * (Lᴴ * L)) * R₀ := by simp only [Matrix.mul_assoc]
      _ = L * R₀ := by rw [hLL', Matrix.mul_one]
  · calc (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ) * (L * R₀) *
          (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ)
        = (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * R₀) * (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ) := by rw [hGA]
      _ = R₀ᴴ * ((R₀ * R₀ᴴ)⁻¹ * (R₀ * R₀ᴴ)) * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ := by
          simp only [Matrix.mul_assoc]
      _ = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ := by rw [hRR', Matrix.mul_one]
  · rw [hAG]
    exact isHermitian_mul_mul_conjTranspose L (isHermitian_conjTranspose_mul_self L).inv
  · rw [hGA]
    exact isHermitian_conjTranspose_mul_mul R₀ (isHermitian_mul_conjTranspose_self R₀).inv

end CommRingGram

section FieldMacDuffee

variable {K m n k : Type*} [Field K] [StarRing K] [Fintype m] [Fintype n] [Fintype k]

private lemma isUnit_of_mul_eq_one_commRing {R₀ : Type*} [CommRing R₀] {p : Type*}
    [Fintype p] [DecidableEq p] {M N : Matrix p p R₀} (h : M * N = 1) : IsUnit M :=
  (isUnit_iff_isUnit_det M).mpr (isUnit_det_of_right_inverse h)

/-- **MacDuffee's theorem over an arbitrary `*`-field.** Let `K` be any field with a ring
involution `*` (without order assumptions), and let `A = L * R₀` be a full-rank factorization
with `L.rank = Fintype.card k` and `R₀.rank = Fintype.card k`. Then `A` admits a Moore–Penrose
inverse if and only if both Gram matrices `Lᴴ * L` and `R₀ * R₀ᴴ` are invertible. -/
theorem exists_isMoorePenroseInverse_iff_isUnit_gram_of_full_rank_mul [DecidableEq k]
    {A : Matrix m n K} {L : Matrix m k K} {R₀ : Matrix k n K}
    (hA : A = L * R₀) (hL : L.rank = Fintype.card k) (hR₀ : R₀.rank = Fintype.card k) :
    (∃ G : Matrix n m K, IsMoorePenroseInverse A G) ↔
      IsUnit (Lᴴ * L) ∧ IsUnit (R₀ * R₀ᴴ) := by
  refine ⟨fun ⟨G, hG⟩ ↦ ?_, fun ⟨hLG, hRG⟩ ↦
    ⟨R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ,
      isMoorePenroseInverse_of_full_rank_isUnit_gram hA hLG hRG⟩⟩
  subst hA
  obtain ⟨P, hPL⟩ := exists_left_inv_of_rank_eq_card L hL
  obtain ⟨Q, hRQ⟩ := exists_right_inv_of_rank_eq_card R₀ hR₀
  have hQ' : Qᴴ * R₀ᴴ = 1 := by
    simpa only [conjTranspose_mul, conjTranspose_one] using congrArg conjTranspose hRQ
  have hP' : Lᴴ * Pᴴ = 1 := by
    simpa only [conjTranspose_mul, conjTranspose_one] using congrArg conjTranspose hPL
  have hnorm₁ : (L * R₀)ᴴ * (L * R₀) * G = (L * R₀)ᴴ :=
    hG.isLeastSquaresInverse.conjTranspose_mul_self_mul
  have hL_rinv : (Lᴴ * L) * (R₀ * G * Pᴴ) = 1 := by
    calc (Lᴴ * L) * (R₀ * G * Pᴴ)
        = (Qᴴ * R₀ᴴ) * (Lᴴ * L) * (R₀ * G * Pᴴ) := by rw [hQ', Matrix.one_mul]
      _ = Qᴴ * ((L * R₀)ᴴ * (L * R₀) * G) * Pᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Qᴴ * (L * R₀)ᴴ * Pᴴ := by rw [hnorm₁]
      _ = (Qᴴ * R₀ᴴ) * (Lᴴ * Pᴴ) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hQ', hP', Matrix.mul_one]
  have hG' : IsMoorePenroseInverse (L * R₀)ᴴ Gᴴ := isMoorePenroseInverse_conjTranspose_iff.mpr hG
  have hnorm₂ : (L * R₀) * (L * R₀)ᴴ * Gᴴ = L * R₀ := by
    simpa only [conjTranspose_conjTranspose] using
      hG'.isLeastSquaresInverse.conjTranspose_mul_self_mul
  have hR_rinv : (R₀ * R₀ᴴ) * (Lᴴ * Gᴴ * Q) = 1 := by
    calc (R₀ * R₀ᴴ) * (Lᴴ * Gᴴ * Q)
        = (P * L) * (R₀ * R₀ᴴ) * (Lᴴ * Gᴴ * Q) := by rw [hPL, Matrix.one_mul]
      _ = P * ((L * R₀) * (L * R₀)ᴴ * Gᴴ) * Q := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = P * (L * R₀) * Q := by rw [hnorm₂]
      _ = (P * L) * (R₀ * Q) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hPL, hRQ, Matrix.mul_one]
  exact ⟨isUnit_of_mul_eq_one_commRing hL_rinv, isUnit_of_mul_eq_one_commRing hR_rinv⟩

/-- Over an arbitrary `*`-field `K`, when `A = L * R₀` has `Lᴴ * L` and `R₀ * R₀ᴴ` invertible,
`G` is the Moore–Penrose inverse of `A` if and only if
`G = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ`. -/
theorem isMoorePenroseInverse_iff_eq_of_full_rank_mul [DecidableEq k]
    {A : Matrix m n K} {L : Matrix m k K} {R₀ : Matrix k n K} {G : Matrix n m K}
    (hA : A = L * R₀) (hLG : IsUnit (Lᴴ * L)) (hRG : IsUnit (R₀ * R₀ᴴ)) :
    IsMoorePenroseInverse A G ↔ G = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ :=
  let hMP := isMoorePenroseInverse_of_full_rank_isUnit_gram hA hLG hRG
  ⟨fun h ↦ h.unique hMP, fun h ↦ h ▸ hMP⟩

/-- Over an arbitrary `*`-field `K`, a matrix `A` of full column rank `A.rank = Fintype.card n`
admits a Moore–Penrose inverse if and only if `Aᴴ * A` is invertible. -/
theorem exists_isMoorePenroseInverse_iff_isUnit_conjTranspose_mul_self [DecidableEq n]
    {A : Matrix m n K} (hA : A.rank = Fintype.card n) :
    (∃ G : Matrix n m K, IsMoorePenroseInverse A G) ↔ IsUnit (Aᴴ * A) := by
  have h1 : (1 : Matrix n n K).rank = Fintype.card n := Matrix.rank_one
  have h1' : IsUnit ((1 : Matrix n n K) * (1 : Matrix n n K)ᴴ) := by
    rw [conjTranspose_one, Matrix.mul_one]
    exact isUnit_one
  simpa only [h1', and_true] using
    exists_isMoorePenroseInverse_iff_isUnit_gram_of_full_rank_mul
      (Matrix.mul_one A).symm hA h1

/-- Over an arbitrary `*`-field `K`, a matrix `A` of full row rank `A.rank = Fintype.card m`
admits a Moore–Penrose inverse if and only if `A * Aᴴ` is invertible. -/
theorem exists_isMoorePenroseInverse_iff_isUnit_mul_conjTranspose_self [DecidableEq m]
    {A : Matrix m n K} (hA : A.rank = Fintype.card m) :
    (∃ G : Matrix n m K, IsMoorePenroseInverse A G) ↔ IsUnit (A * Aᴴ) := by
  have h1 : (1 : Matrix m m K).rank = Fintype.card m := Matrix.rank_one
  have h1' : IsUnit ((1 : Matrix m m K)ᴴ * (1 : Matrix m m K)) := by
    rw [conjTranspose_one, Matrix.mul_one]
    exact isUnit_one
  simpa only [h1', true_and] using
    exists_isMoorePenroseInverse_iff_isUnit_gram_of_full_rank_mul
      (Matrix.one_mul A).symm h1 hA

end FieldMacDuffee

/-! ### 4. Noncommutative block Schur inversion -/

section BlockSchurInverse

variable {m n R : Type*} [Ring R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Right block Schur inverse identity over any ring `R`.** If `u` is a unit with
`u = α - β * γ`, then `fromBlocks α β γ 1` has right inverse
`fromBlocks (↑u⁻¹) (-(↑u⁻¹ * β)) (-(γ * ↑u⁻¹)) (1 + γ * ↑u⁻¹ * β)`. -/
theorem fromBlocks_one_mul_schurInv {α : Matrix m m R} {β : Matrix m n R} {γ : Matrix n m R}
    {u : (Matrix m m R)ˣ} (hu : (u : Matrix m m R) = α - β * γ) :
    fromBlocks α β γ (1 : Matrix n n R) *
        fromBlocks (↑u⁻¹ : Matrix m m R) (-((↑u⁻¹ : Matrix m m R) * β))
          (-(γ * (↑u⁻¹ : Matrix m m R))) (1 + γ * (↑u⁻¹ : Matrix m m R) * β) =
      1 := by
  have hmul : (α - β * γ) * (↑u⁻¹ : Matrix m m R) = 1 := hu ▸ u.mul_inv
  have hα : α * (↑u⁻¹ : Matrix m m R) + β * -(γ * (↑u⁻¹ : Matrix m m R)) = 1 := by
    simpa only [Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc, ← sub_eq_add_neg] using hmul
  rw [fromBlocks_multiply, hα, ← fromBlocks_one (α := R) (l := m) (m := n), fromBlocks_inj]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · calc α * -((↑u⁻¹ : Matrix m m R) * β) + β * (1 + γ * (↑u⁻¹ : Matrix m m R) * β)
        = -(α * (↑u⁻¹ : Matrix m m R) * β) + β + β * (γ * (↑u⁻¹ : Matrix m m R)) * β := by
            simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc, add_assoc]
      _ = (-(α * (↑u⁻¹ : Matrix m m R) - β * (γ * (↑u⁻¹ : Matrix m m R))) + 1) * β := by
            simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, neg_sub]
            abel
      _ = 0 := by
            rw [← Matrix.mul_assoc β γ (↑u⁻¹ : Matrix m m R), ← Matrix.sub_mul, hmul,
              neg_add_cancel, Matrix.zero_mul]
  · simp only [Matrix.one_mul, Matrix.mul_neg, add_neg_cancel]
  · simp only [Matrix.mul_neg, Matrix.one_mul, Matrix.mul_assoc]
    abel

/-- **Left block Schur inverse identity over any ring `R`.** If `u` is a unit with
`u = α - β * γ`, then `fromBlocks (↑u⁻¹) (-(↑u⁻¹ * β)) (-(γ * ↑u⁻¹)) (1 + γ * ↑u⁻¹ * β)` is a
left inverse of `fromBlocks α β γ 1`. -/
theorem schurInv_mul_fromBlocks_one {α : Matrix m m R} {β : Matrix m n R} {γ : Matrix n m R}
    {u : (Matrix m m R)ˣ} (hu : (u : Matrix m m R) = α - β * γ) :
    fromBlocks (↑u⁻¹ : Matrix m m R) (-((↑u⁻¹ : Matrix m m R) * β))
          (-(γ * (↑u⁻¹ : Matrix m m R))) (1 + γ * (↑u⁻¹ : Matrix m m R) * β) *
        fromBlocks α β γ (1 : Matrix n n R) =
      1 := by
  have hmul : (↑u⁻¹ : Matrix m m R) * (α - β * γ) = 1 := hu ▸ u.inv_mul
  have hα : (↑u⁻¹ : Matrix m m R) * α + -((↑u⁻¹ : Matrix m m R) * β) * γ = 1 := by
    simpa only [Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_assoc, ← sub_eq_add_neg] using hmul
  rw [fromBlocks_multiply, hα, ← fromBlocks_one (α := R) (l := m) (m := n), fromBlocks_inj]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_one, add_neg_cancel]
  · calc -(γ * (↑u⁻¹ : Matrix m m R)) * α + (1 + γ * (↑u⁻¹ : Matrix m m R) * β) * γ
        = -(γ * (↑u⁻¹ : Matrix m m R) * α) + γ + γ * (↑u⁻¹ : Matrix m m R) * β * γ := by
            simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, add_assoc]
      _ = γ * (1 - ((↑u⁻¹ : Matrix m m R) * α - (↑u⁻¹ : Matrix m m R) * (β * γ))) := by
            simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
            abel
      _ = 0 := by
            rw [← Matrix.mul_sub, hmul, sub_self, Matrix.mul_zero]
  · simp only [Matrix.neg_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel

/-- **Noncommutative block Schur invertibility criterion.** Over any ring `R`,
`fromBlocks α β γ (1 : Matrix n n R)` is a unit if and only if its Schur complement `α - β * γ`
is a unit. -/
theorem isUnit_fromBlocks_one_iff (α : Matrix m m R) (β : Matrix m n R) (γ : Matrix n m R) :
    IsUnit (fromBlocks α β γ (1 : Matrix n n R)) ↔ IsUnit (α - β * γ) := by
  refine ⟨fun ⟨V, hV⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · let L : (Matrix (m ⊕ n) (m ⊕ n) R)ˣ :=
      ⟨fromBlocks 1 0 (-γ) 1, fromBlocks 1 0 γ 1,
        by rw [fromBlocks_multiply]; simp [fromBlocks_one],
        by rw [fromBlocks_multiply]; simp [fromBlocks_one]⟩
    let U : (Matrix (m ⊕ n) (m ⊕ n) R)ˣ :=
      ⟨fromBlocks 1 (-β) 0 1, fromBlocks 1 β 0 1,
        by rw [fromBlocks_multiply]; simp [fromBlocks_one],
        by rw [fromBlocks_multiply]; simp [fromBlocks_one]⟩
    have hdiag : (↑(U * V * L) : Matrix (m ⊕ n) (m ⊕ n) R) =
        fromBlocks (α - β * γ) 0 0 (1 : Matrix n n R) := by
      simp only [Units.val_mul, hV, L, U, fromBlocks_multiply]
      simp [sub_eq_add_neg]
    have h₁ : (α - β * γ) * (↑(U * V * L)⁻¹ : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁ = 1 := by
      have hmul' :
          fromBlocks (α - β * γ) 0 0 (1 : Matrix n n R) *
            (↑(U * V * L)⁻¹ : Matrix (m ⊕ n) (m ⊕ n) R) = 1 := by
        rw [← hdiag, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [← fromBlocks_toBlocks (↑(U * V * L)⁻¹ : Matrix (m ⊕ n) (m ⊕ n) R),
        fromBlocks_multiply] at hmul'
      simpa only [Matrix.zero_mul, add_zero, toBlocks_fromBlocks₁₁, ← fromBlocks_one] using
        congrArg toBlocks₁₁ hmul'
    have h₂ : (↑(U * V * L)⁻¹ : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁ * (α - β * γ) = 1 := by
      have hmul' :
          (↑(U * V * L)⁻¹ : Matrix (m ⊕ n) (m ⊕ n) R) *
            fromBlocks (α - β * γ) 0 0 (1 : Matrix n n R) = 1 := by
        rw [← hdiag, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [← fromBlocks_toBlocks (↑(U * V * L)⁻¹ : Matrix (m ⊕ n) (m ⊕ n) R),
        fromBlocks_multiply] at hmul'
      simpa only [Matrix.mul_zero, add_zero, toBlocks_fromBlocks₁₁, ← fromBlocks_one] using
        congrArg toBlocks₁₁ hmul'
    exact ⟨⟨α - β * γ, (↑(U * V * L)⁻¹ : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁, h₁, h₂⟩, rfl⟩
  · exact ⟨⟨fromBlocks α β γ 1,
      fromBlocks (↑u⁻¹ : Matrix m m R) (-((↑u⁻¹ : Matrix m m R) * β))
        (-(γ * (↑u⁻¹ : Matrix m m R))) (1 + γ * (↑u⁻¹ : Matrix m m R) * β),
      fromBlocks_one_mul_schurInv hu, schurInv_mul_fromBlocks_one hu⟩, rfl⟩

end BlockSchurInverse

section BlockSchurInverseComm

variable {m n R : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Explicit block Schur inverse over any commutative ring `R`.** Whenever `α - β * γ` is a
unit, `(fromBlocks α β γ (1 : Matrix n n R))⁻¹` equals the block Schur inverse matrix. -/
theorem inv_fromBlocks_one {α : Matrix m m R} {β : Matrix m n R} {γ : Matrix n m R}
    (h : IsUnit (α - β * γ)) :
    (fromBlocks α β γ (1 : Matrix n n R))⁻¹ =
      fromBlocks (α - β * γ)⁻¹ (-((α - β * γ)⁻¹ * β)) (-(γ * (α - β * γ)⁻¹))
        (1 + γ * (α - β * γ)⁻¹ * β) := by
  obtain ⟨u, hu⟩ := h
  let M : (Matrix (m ⊕ n) (m ⊕ n) R)ˣ :=
    ⟨fromBlocks α β γ 1,
      fromBlocks (↑u⁻¹ : Matrix m m R) (-((↑u⁻¹ : Matrix m m R) * β))
        (-(γ * (↑u⁻¹ : Matrix m m R))) (1 + γ * (↑u⁻¹ : Matrix m m R) * β),
      fromBlocks_one_mul_schurInv hu, schurInv_mul_fromBlocks_one hu⟩
  have hM : (M : Matrix (m ⊕ n) (m ⊕ n) R)⁻¹ = (↑M⁻¹ : Matrix (m ⊕ n) (m ⊕ n) R) :=
    (coe_units_inv M).symm
  have hu' : (α - β * γ)⁻¹ = (↑u⁻¹ : Matrix m m R) := by
    rw [← hu, ← coe_units_inv u]
  rw [hu']
  exact hM

end BlockSchurInverseComm

/-! ### 5. Non-ordered-field sharpness witness over `ZMod 5` -/

section ZModFiveWitness

/-- Every `StarRing` involution on `ZMod k` is the identity map. -/
theorem zmod_star_eq_id {k : ℕ} [StarRing (ZMod k)] (x : ZMod k) : star x = x := by
  cases k with
  | zero =>
      change star (Int.cast (R := ZMod 0) (x : ℤ)) = Int.cast (R := ZMod 0) (x : ℤ)
      exact star_intCast (x : ℤ)
  | succ k => rw [← ZMod.natCast_zmod_val x, star_natCast]

/-- Every `StarRing` involution on `ZMod 5` is the identity map. -/
theorem zmodFiveStarRing_eq_id (inst : StarRing (ZMod 5)) (x : ZMod 5) :
    @star (ZMod 5) inst.toStar x = x :=
  @zmod_star_eq_id 5 inst x

private lemma not_exists_isMoorePenroseInverse_zmod_of_eq_five {k : ℕ} [StarRing (ZMod k)]
    (hk : k = 5) :
    let A : Matrix (Fin 2) (Fin 1) (ZMod k) := Matrix.of ![![1], ![2]]
    A ≠ 0 ∧ Aᴴ * A = 0 ∧ ¬ ∃ G : Matrix (Fin 1) (Fin 2) (ZMod k), IsMoorePenroseInverse A G := by
  subst hk
  intro A
  have hAne : A ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 1) (ZMod 5) ↦ M 0 0) h
    simp only [A, of_apply, Matrix.cons_val_zero, Matrix.zero_apply] at h00
    exact absurd h00 (by decide)
  have hAA : Aᴴ * A = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [A, Matrix.mul_apply, conjTranspose_apply, of_apply, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, zmod_star_eq_id, Matrix.zero_apply]
    decide
  exact ⟨hAne, hAA, not_exists_isMoorePenroseInverse_of_conjTranspose_mul_self_eq_zero hAne hAA⟩

/-- Over `ZMod 5` equipped with any `StarRing` structure, the nonzero `2 × 1` matrix
`A = Matrix.of ![![1], ![2]]` satisfies `Aᴴ * A = 0` and admits no Moore–Penrose inverse, showing
that MacDuffee existence cannot drop the ordered-star hypothesis. -/
theorem not_exists_isMoorePenroseInverse_zmod_five (inst : StarRing (ZMod 5)) :
    let A : Matrix (Fin 2) (Fin 1) (ZMod 5) := Matrix.of ![![1], ![2]]
    A ≠ 0 ∧ @Matrix.conjTranspose (Fin 2) (Fin 1) (ZMod 5) inst.toStar A * A = 0 ∧
      ¬ ∃ G : Matrix (Fin 1) (Fin 2) (ZMod 5),
        @IsMoorePenroseInverse (Fin 2) (Fin 1) (ZMod 5) _ inst _ _ A G :=
  @not_exists_isMoorePenroseInverse_zmod_of_eq_five 5 inst rfl

/-- Non-vacuity of the `ZMod 5` counterexample: `ZMod 5` admits an explicit `StarRing` structure
for which `A = Matrix.of ![![1], ![2]]` satisfies `A ≠ 0`, `Aᴴ * A = 0`, and admits no
Moore–Penrose inverse. -/
theorem exists_starRing_zmod_five_not_isMoorePenroseInverse :
    ∃ (inst : StarRing (ZMod 5)),
      let A : Matrix (Fin 2) (Fin 1) (ZMod 5) := Matrix.of ![![1], ![2]]
      A ≠ 0 ∧ @Matrix.conjTranspose (Fin 2) (Fin 1) (ZMod 5) inst.toStar A * A = 0 ∧
        ¬ ∃ G : Matrix (Fin 1) (Fin 2) (ZMod 5),
          @IsMoorePenroseInverse (Fin 2) (Fin 1) (ZMod 5) _ inst _ _ A G := by
  let inst : StarRing (ZMod 5) :=
    { star := id
      star_involutive := fun _ ↦ rfl
      star_mul := fun _ _ ↦ mul_comm _ _
      star_add := fun _ _ ↦ rfl }
  exact ⟨inst, not_exists_isMoorePenroseInverse_zmod_five inst⟩

end ZModFiveWitness

end Matrix
