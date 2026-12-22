module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Complex.Basic

import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.SchurComplement.PosSemidef

/-!
# Albert's Generalized Positive-Semidefinite Schur Complement Criterion

This module develops Albert's 1969 generalized Schur complement characterization for positive
semidefinite and positive definite `2 × 2` Hermitian block matrices `fromBlocks P Y Yᴴ S` over a
star-ordered field `R` (`ℚ`, `ℝ`, `ℂ`, etc.), without assuming invertibility of the pivot block:

1. **Hermitian pseudoinverse algebra and automatic off-diagonal absorption**:
   if `S` is Hermitian, then `S.pinv` is Hermitian and commutes with `S`; if `S` is positive
   semidefinite, then `S.pinv` is positive semidefinite; and if `(fromBlocks P Y Yᴴ S).PosSemidef`,
   then `Y * S.pinv * S = Y` (`Matrix.PosSemidef.mul_pinv_mul_eq_of_fromBlocks`) and
   `(1 - S * S.pinv) * Yᴴ = 0`
   (`Matrix.PosSemidef.one_sub_mul_pinv_conjTranspose_eq_zero_of_fromBlocks`), together with the
   symmetric `(1,1)`-pivot absorption laws `(1 - P * P.pinv) * Y = 0` and `Yᴴ * P.pinv * P = Yᴴ`.
2. **Pseudoinverse congruence factorization**:
   whenever `S.IsHermitian` and `(1 - S * S.pinv) * Yᴴ = 0`, `fromBlocks P Y Yᴴ S` admits the
   unitriangular congruence factorization `blockUpperShear (Y * S.pinv) *`
   `fromBlocks (P - Y * S.pinv * Yᴴ) 0 0 S * blockLowerShear (S.pinv * Yᴴ)`
   (`Matrix.fromBlocks_eq_blockUpperShear_mul_blockLowerShear_pinv₂₂`), and dually around `P`
   (`Matrix.fromBlocks_eq_blockLowerShear_mul_blockUpperShear_pinv₁₁`).
3. **Albert's generalized PSD and PD Schur complement criteria**:
   block-diagonal equivalence `Matrix.PosSemidef.fromBlocks_diagonal_iff`, Albert's `(2,2)` and
   `(1,1)` characterizations `Matrix.PosSemidef.fromBlocks_iff_pinv₂₂` and
   `Matrix.PosSemidef.fromBlocks_iff_pinv₁₁` (and their unconditional and `[TrivialStar R]`
   transpose counterparts), strict positive-definiteness counterparts, nonsingular specializations
   `Matrix.PosDef.fromBlocks₂₂_iff_pinv` / `Matrix.PosSemidef.fromBlocks_iff_of_posDef₂₂` (and
   `₁₁`), and PSD block rank additivity with `pinv`.
4. **Non-vacuity and sharpness witnesses**:
   a `Fin 1 ⊕ Fin 2` positive-semidefinite block matrix with a singular nonzero `(2,2)` block
   `S = Matrix.of ![![1, 0], ![0, 0]]`, a complex non-trivial-star `Fin 1 ⊕ Fin 2` witness
   separating `Yᴴ` from `Yᵀ`, and sharpness counterexamples isolating the range condition
   `(1 - S * S.pinv) * Yᴴ = 0` on `Fin 1 ⊕ Fin 1` and the Schur-complement positivity condition
   `(P - Y * S.pinv * Yᴴ).PosSemidef` on `Fin 1 ⊕ Fin 2`.

## Main declarations

* `Matrix.IsHermitian.pinv_isHermitian`, `Matrix.IsHermitian.mul_pinv_comm`,
  `Matrix.PosSemidef.pinv`, `Matrix.conjTranspose_blockLowerShear`,
  `Matrix.conjTranspose_blockUpperShear`,
  `Matrix.IsHermitian.one_sub_mul_pinv_conjTranspose_eq_zero_iff`,
  `Matrix.IsSymm.one_sub_mul_pinv_transpose_eq_zero_iff`.
* `Matrix.PosSemidef.mul_pinv_mul_eq_of_fromBlocks`,
  `Matrix.PosSemidef.self_mul_pinv_conjTranspose_eq_of_fromBlocks`,
  `Matrix.PosSemidef.one_sub_mul_pinv_conjTranspose_eq_zero_of_fromBlocks`,
  `Matrix.PosSemidef.mul_pinv_mul_eq_of_fromBlocks_transpose`,
  `Matrix.PosSemidef.one_sub_mul_pinv_transpose_eq_zero_of_fromBlocks`,
  `Matrix.PosSemidef.conjTranspose_mul_pinv_mul_eq_of_fromBlocks`,
  `Matrix.PosSemidef.self_mul_pinv_mul_eq_of_fromBlocks`,
  `Matrix.PosSemidef.one_sub_mul_pinv_mul_eq_zero_of_fromBlocks`,
  `Matrix.PosSemidef.transpose_mul_pinv_mul_eq_of_fromBlocks`,
  `Matrix.PosSemidef.one_sub_mul_pinv_mul_eq_zero_of_fromBlocks_transpose`.
* `Matrix.fromBlocks_eq_blockUpperShear_mul_blockLowerShear_pinv₂₂`,
  `Matrix.fromBlocks_eq_blockUpperShear_mul_conjTranspose_pinv₂₂`,
  `Matrix.blockUpperShear_mul_fromBlocks_mul_blockLowerShear_pinv₂₂`,
  `Matrix.fromBlocks_eq_blockLowerShear_mul_blockUpperShear_pinv₁₁`,
  `Matrix.fromBlocks_eq_blockLowerShear_mul_conjTranspose_pinv₁₁`,
  `Matrix.blockLowerShear_mul_fromBlocks_mul_blockUpperShear_pinv₁₁`.
* `Matrix.PosSemidef.fromBlocks_diagonal_iff`,
  `Matrix.PosSemidef.fromBlocks_iff_pinv₂₂`, `Matrix.PosSemidef.fromBlocks_iff_pinv₁₁`,
  `Matrix.posSemidef_fromBlocks_iff_pinv₂₂`, `Matrix.posSemidef_fromBlocks_iff_pinv₁₁`,
  `Matrix.PosSemidef.fromBlocks_transpose_iff_pinv₂₂`,
  `Matrix.PosSemidef.fromBlocks_transpose_iff_pinv₁₁`,
  `Matrix.posSemidef_fromBlocks_transpose_iff_pinv₂₂`,
  `Matrix.posSemidef_fromBlocks_transpose_iff_pinv₁₁`.
* `Matrix.PosDef.fromBlocks₂₂_iff_pinv`, `Matrix.PosDef.fromBlocks₁₁_iff_pinv`,
  `Matrix.PosSemidef.fromBlocks_iff_of_posDef₂₂`,
  `Matrix.PosSemidef.fromBlocks_iff_of_posDef₁₁`,
  `Matrix.PosDef.fromBlocks_iff_pinv₂₂`, `Matrix.PosDef.fromBlocks_iff_pinv₁₁`,
  `Matrix.PosSemidef.rank_fromBlocks_eq_add_pinv₂₂`,
  `Matrix.PosSemidef.rank_fromBlocks_eq_add_pinv₁₁`.
* `Matrix.albertSchur_singular_posSemidef_fin_one_two_witness`,
  `Matrix.albertSchur_complex_fin_one_two_witness`,
  `Matrix.albertSchur_range_sharpness_fin_one_one_witness`,
  `Matrix.albertSchur_schur_sharpness_fin_one_two_witness`.

## References

* Meiling Wang, Yong Xia, *The Projected Hessian Quantification Theorem: Exact Duality For
  Constrained Eigenvalues*, arXiv:2609.18538 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Hermitian pseudoinverse identities and conjugate-transpose shears -/

section ShearConjTranspose

variable {m n R : Type*} [Ring R] [StarRing R] [DecidableEq m] [DecidableEq n]

/-- Conjugate transposition maps `blockLowerShear L` to `blockUpperShear Lᴴ`. -/
@[simp, grind =]
theorem conjTranspose_blockLowerShear (L : Matrix n m R) :
    (blockLowerShear L)ᴴ = blockUpperShear Lᴴ := by
  simp [blockLowerShear_def, blockUpperShear_def, fromBlocks_conjTranspose]

/-- Conjugate transposition maps `blockUpperShear U` to `blockLowerShear Uᴴ`. -/
@[simp, grind =]
theorem conjTranspose_blockUpperShear (U : Matrix m n R) :
    (blockUpperShear U)ᴴ = blockLowerShear Uᴴ := by
  simp [blockLowerShear_def, blockUpperShear_def, fromBlocks_conjTranspose]

end ShearConjTranspose

section HermitianPinv

variable {n R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype n]

/-- The Moore–Penrose pseudoinverse of a Hermitian matrix over a star-ordered field is
Hermitian. -/
theorem IsHermitian.pinv_isHermitian {S : Matrix n n R} (hS : S.IsHermitian) :
    S.pinv.IsHermitian := by
  rw [IsHermitian, ← pinv_conjTranspose, hS.eq]

/-- A Hermitian matrix commutes with its Moore–Penrose pseudoinverse: `S * S.pinv = S.pinv * S`. -/
theorem IsHermitian.mul_pinv_comm {S : Matrix n n R} (hS : S.IsHermitian) :
    S * S.pinv = S.pinv * S :=
  calc S * S.pinv = (S * S.pinv)ᴴ := (isHermitian_mul_pinv S).eq.symm
    _ = S.pinvᴴ * Sᴴ := conjTranspose_mul S S.pinv
    _ = S.pinv * S := by rw [hS.pinv_isHermitian.eq, hS.eq]

/-- The Moore–Penrose pseudoinverse of a positive-semidefinite matrix over a star-ordered field is
positive semidefinite. -/
theorem PosSemidef.pinv {S : Matrix n n R} (hS : S.PosSemidef) : S.pinv.PosSemidef := by
  have hconj := hS.conjTranspose_mul_mul_same S.pinv
  rwa [hS.isHermitian.pinv_isHermitian.eq, pinv_mul_self_mul_pinv] at hconj

/-- For a Hermitian matrix `S`, the range projector condition `(1 - S * S.pinv) * Yᴴ = 0` is
equivalent to right absorption `Y * S.pinv * S = Y`. -/
theorem IsHermitian.one_sub_mul_pinv_conjTranspose_eq_zero_iff {m : Type*} [DecidableEq n]
    {S : Matrix n n R} (hS : S.IsHermitian) (Y : Matrix m n R) :
    (1 - S * S.pinv) * Yᴴ = 0 ↔ Y * S.pinv * S = Y := by
  have hleft : (1 - S * S.pinv) * Yᴴ = 0 ↔ S * S.pinv * Yᴴ = Yᴴ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, sub_eq_zero, eq_comm]
  rw [hleft, ← conjTranspose_inj]
  simp only [conjTranspose_mul, hS.pinv_isHermitian.eq, hS.eq, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- Over a star-ordered field with trivial star involution, for a symmetric matrix `S`,
`(1 - S * S.pinv) * Yᵀ = 0` is equivalent to `Y * S.pinv * S = Y`. -/
theorem IsSymm.one_sub_mul_pinv_transpose_eq_zero_iff {m : Type*} [TrivialStar R] [DecidableEq n]
    {S : Matrix n n R} (hS : S.IsSymm) (Y : Matrix m n R) :
    (1 - S * S.pinv) * Yᵀ = 0 ↔ Y * S.pinv * S = Y := by
  have hSH : S.IsHermitian := isHermitian_iff_isSymm.mpr hS
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hSH.one_sub_mul_pinv_conjTranspose_eq_zero_iff Y

end HermitianPinv

/-! ### 2. Automatic off-diagonal absorption for PSD block matrices -/

section BlockAbsorption

variable {m n R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

section Pivot22

variable [Fintype n]

/-- Automatic `(2,2)` right absorption for positive-semidefinite block matrices: if
`(fromBlocks P Y Yᴴ S).PosSemidef`, then `Y * S.pinv * S = Y`. -/
theorem PosSemidef.mul_pinv_mul_eq_of_fromBlocks
    {P : Matrix m m R} {Y : Matrix m n R} {S : Matrix n n R}
    (h : (fromBlocks P Y Yᴴ S).PosSemidef) :
    Y * S.pinv * S = Y := by
  have hswap := h.submatrix (Equiv.sumComm n m)
  rw [Equiv.sumComm_apply, fromBlocks_submatrix_sum_swap_sum_swap] at hswap
  have hswap' : (fromBlocks S Yᴴ (Yᴴ)ᴴ P).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using hswap
  simpa only [conjTranspose_conjTranspose] using
    hswap'.conjTranspose_mul_eq_of_mul_eq S.mul_pinv_mul_self

/-- Automatic `(2,2)` left absorption for positive-semidefinite block matrices: if
`(fromBlocks P Y Yᴴ S).PosSemidef`, then `S * S.pinv * Yᴴ = Yᴴ`. -/
theorem PosSemidef.self_mul_pinv_conjTranspose_eq_of_fromBlocks
    {P : Matrix m m R} {Y : Matrix m n R} {S : Matrix n n R}
    (h : (fromBlocks P Y Yᴴ S).PosSemidef) :
    S * S.pinv * Yᴴ = Yᴴ := by
  have hS : S.IsHermitian := (isHermitian_fromBlocks_iff.mp h.isHermitian).2.2.2
  have hconj := congrArg Matrix.conjTranspose h.mul_pinv_mul_eq_of_fromBlocks
  simpa only [conjTranspose_mul, hS.eq, hS.pinv_isHermitian.eq, Matrix.mul_assoc] using hconj

/-- Automatic `(2,2)` range containment for positive-semidefinite block matrices: if
`(fromBlocks P Y Yᴴ S).PosSemidef`, then `(1 - S * S.pinv) * Yᴴ = 0`. -/
theorem PosSemidef.one_sub_mul_pinv_conjTranspose_eq_zero_of_fromBlocks [DecidableEq n]
    {P : Matrix m m R} {Y : Matrix m n R} {S : Matrix n n R}
    (h : (fromBlocks P Y Yᴴ S).PosSemidef) :
    (1 - S * S.pinv) * Yᴴ = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, h.self_mul_pinv_conjTranspose_eq_of_fromBlocks, sub_self]

/-- Real/trivial-star transpose variant of `PosSemidef.mul_pinv_mul_eq_of_fromBlocks`. -/
theorem PosSemidef.mul_pinv_mul_eq_of_fromBlocks_transpose [TrivialStar R]
    {P : Matrix m m R} {Y : Matrix m n R} {S : Matrix n n R}
    (h : (fromBlocks P Y Yᵀ S).PosSemidef) :
    Y * S.pinv * S = Y := by
  have h' : (fromBlocks P Y Yᴴ S).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using h
  exact h'.mul_pinv_mul_eq_of_fromBlocks

/-- Real/trivial-star transpose variant of
`PosSemidef.one_sub_mul_pinv_conjTranspose_eq_zero_of_fromBlocks`. -/
theorem PosSemidef.one_sub_mul_pinv_transpose_eq_zero_of_fromBlocks [TrivialStar R] [DecidableEq n]
    {P : Matrix m m R} {Y : Matrix m n R} {S : Matrix n n R}
    (h : (fromBlocks P Y Yᵀ S).PosSemidef) :
    (1 - S * S.pinv) * Yᵀ = 0 := by
  have h' : (fromBlocks P Y Yᴴ S).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using h
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    h'.one_sub_mul_pinv_conjTranspose_eq_zero_of_fromBlocks

end Pivot22

section Pivot11

variable [Fintype m]

/-- Automatic `(1,1)` right absorption for positive-semidefinite block matrices: if
`(fromBlocks P Y Yᴴ S).PosSemidef`, then `Yᴴ * P.pinv * P = Yᴴ`. -/
theorem PosSemidef.conjTranspose_mul_pinv_mul_eq_of_fromBlocks
    {P : Matrix m m R} {Y : Matrix m n R} {S : Matrix n n R}
    (h : (fromBlocks P Y Yᴴ S).PosSemidef) :
    Yᴴ * P.pinv * P = Yᴴ :=
  h.conjTranspose_mul_eq_of_mul_eq P.mul_pinv_mul_self

/-- Automatic `(1,1)` left absorption for positive-semidefinite block matrices: if
`(fromBlocks P Y Yᴴ S).PosSemidef`, then `P * P.pinv * Y = Y`. -/
theorem PosSemidef.self_mul_pinv_mul_eq_of_fromBlocks
    {P : Matrix m m R} {Y : Matrix m n R} {S : Matrix n n R}
    (h : (fromBlocks P Y Yᴴ S).PosSemidef) :
    P * P.pinv * Y = Y :=
  h.mul_eq_of_mul_eq (isHermitian_fromBlocks_iff.mp h.isHermitian).1.pinv_isHermitian
    P.mul_pinv_mul_self

/-- Automatic `(1,1)` range containment for positive-semidefinite block matrices: if
`(fromBlocks P Y Yᴴ S).PosSemidef`, then `(1 - P * P.pinv) * Y = 0`. -/
theorem PosSemidef.one_sub_mul_pinv_mul_eq_zero_of_fromBlocks [DecidableEq m]
    {P : Matrix m m R} {Y : Matrix m n R} {S : Matrix n n R}
    (h : (fromBlocks P Y Yᴴ S).PosSemidef) :
    (1 - P * P.pinv) * Y = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, h.self_mul_pinv_mul_eq_of_fromBlocks, sub_self]

/-- Real/trivial-star transpose variant of
`PosSemidef.conjTranspose_mul_pinv_mul_eq_of_fromBlocks`. -/
theorem PosSemidef.transpose_mul_pinv_mul_eq_of_fromBlocks [TrivialStar R]
    {P : Matrix m m R} {Y : Matrix m n R} {S : Matrix n n R}
    (h : (fromBlocks P Y Yᵀ S).PosSemidef) :
    Yᵀ * P.pinv * P = Yᵀ := by
  have h' : (fromBlocks P Y Yᴴ S).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using h
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    h'.conjTranspose_mul_pinv_mul_eq_of_fromBlocks

/-- Real/trivial-star transpose variant of
`PosSemidef.one_sub_mul_pinv_mul_eq_zero_of_fromBlocks`. -/
theorem PosSemidef.one_sub_mul_pinv_mul_eq_zero_of_fromBlocks_transpose [TrivialStar R]
    [DecidableEq m] {P : Matrix m m R} {Y : Matrix m n R} {S : Matrix n n R}
    (h : (fromBlocks P Y Yᵀ S).PosSemidef) :
    (1 - P * P.pinv) * Y = 0 := by
  have h' : (fromBlocks P Y Yᴴ S).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using h
  exact h'.one_sub_mul_pinv_mul_eq_zero_of_fromBlocks

end Pivot11

end BlockAbsorption

/-! ### 3. Congruence factorization via Moore–Penrose shears -/

section CongruenceFactorization

variable {m n R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Pseudoinverse `(2,2)` congruence factorization**: whenever `S` is Hermitian and
`(1 - S * S.pinv) * Yᴴ = 0`, `fromBlocks P Y Yᴴ S` factors into unitriangular shears around
`fromBlocks (P - Y * S.pinv * Yᴴ) 0 0 S`. -/
theorem fromBlocks_eq_blockUpperShear_mul_blockLowerShear_pinv₂₂
    (P : Matrix m m R) {Y : Matrix m n R} {S : Matrix n n R}
    (hS : S.IsHermitian) (hrange : (1 - S * S.pinv) * Yᴴ = 0) :
    fromBlocks P Y Yᴴ S =
      blockUpperShear (Y * S.pinv) *
        fromBlocks (P - Y * S.pinv * Yᴴ) 0 0 S *
        blockLowerShear (S.pinv * Yᴴ) := by
  have hB : Y * S.pinv * S = Y := (hS.one_sub_mul_pinv_conjTranspose_eq_zero_iff Y).mp hrange
  have hC : S * S.pinv * Yᴴ = Yᴴ := by
    rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] at hrange
  simpa only [genSchurComplement₂₂_def] using
    fromBlocks_eq_blockUpperShear_mul_blockLowerShear₂₂ P hB hC

/-- Explicit `⋆`-congruence form of
`Matrix.fromBlocks_eq_blockUpperShear_mul_blockLowerShear_pinv₂₂`:
`fromBlocks P Y Yᴴ S = U * fromBlocks (P - Y * S.pinv * Yᴴ) 0 0 S * Uᴴ` with
`U = blockUpperShear (Y * S.pinv)`. -/
theorem fromBlocks_eq_blockUpperShear_mul_conjTranspose_pinv₂₂
    (P : Matrix m m R) {Y : Matrix m n R} {S : Matrix n n R}
    (hS : S.IsHermitian) (hrange : (1 - S * S.pinv) * Yᴴ = 0) :
    fromBlocks P Y Yᴴ S =
      blockUpperShear (Y * S.pinv) *
        fromBlocks (P - Y * S.pinv * Yᴴ) 0 0 S *
        (blockUpperShear (Y * S.pinv))ᴴ := by
  rw [conjTranspose_blockUpperShear, conjTranspose_mul, hS.pinv_isHermitian.eq]
  exact fromBlocks_eq_blockUpperShear_mul_blockLowerShear_pinv₂₂ P hS hrange

/-- **Pseudoinverse `(2,2)` block diagonalization**: multiplying `fromBlocks P Y Yᴴ S` on the left
and right by inverse unitriangular shears reduces it to `fromBlocks (P - Y * S.pinv * Yᴴ) 0 0 S`
whenever `S` is Hermitian and `(1 - S * S.pinv) * Yᴴ = 0`. -/
theorem blockUpperShear_mul_fromBlocks_mul_blockLowerShear_pinv₂₂
    (P : Matrix m m R) {Y : Matrix m n R} {S : Matrix n n R}
    (hS : S.IsHermitian) (hrange : (1 - S * S.pinv) * Yᴴ = 0) :
    blockUpperShear (-(Y * S.pinv)) * fromBlocks P Y Yᴴ S * blockLowerShear (-(S.pinv * Yᴴ)) =
      fromBlocks (P - Y * S.pinv * Yᴴ) 0 0 S := by
  have hB : Y * S.pinv * S = Y := (hS.one_sub_mul_pinv_conjTranspose_eq_zero_iff Y).mp hrange
  have hC : S * S.pinv * Yᴴ = Yᴴ := by
    rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] at hrange
  simpa only [genSchurComplement₂₂_def] using
    blockUpperShear_mul_fromBlocks_mul_blockLowerShear P hB hC

/-- **Pseudoinverse `(1,1)` congruence factorization**: whenever `P` is Hermitian and
`(1 - P * P.pinv) * Y = 0`, `fromBlocks P Y Yᴴ S` factors into unitriangular shears around
`fromBlocks P 0 0 (S - Yᴴ * P.pinv * Y)`. -/
theorem fromBlocks_eq_blockLowerShear_mul_blockUpperShear_pinv₁₁
    {P : Matrix m m R} {Y : Matrix m n R} (S : Matrix n n R)
    (hP : P.IsHermitian) (hrange : (1 - P * P.pinv) * Y = 0) :
    fromBlocks P Y Yᴴ S =
      blockLowerShear (Yᴴ * P.pinv) *
        fromBlocks P 0 0 (S - Yᴴ * P.pinv * Y) *
        blockUpperShear (P.pinv * Y) := by
  have hB : P * P.pinv * Y = Y := by
    rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] at hrange
  have hC : Yᴴ * P.pinv * P = Yᴴ := by
    have hconj := congrArg Matrix.conjTranspose hB
    simpa only [conjTranspose_mul, hP.eq, hP.pinv_isHermitian.eq, Matrix.mul_assoc] using hconj
  simpa only [genSchurComplement₁₁_def] using
    fromBlocks_eq_blockLowerShear_mul_blockUpperShear₁₁ S hC hB

/-- Explicit `⋆`-congruence form of
`Matrix.fromBlocks_eq_blockLowerShear_mul_blockUpperShear_pinv₁₁`:
`fromBlocks P Y Yᴴ S = L * fromBlocks P 0 0 (S - Yᴴ * P.pinv * Y) * Lᴴ` with
`L = blockLowerShear (Yᴴ * P.pinv)`. -/
theorem fromBlocks_eq_blockLowerShear_mul_conjTranspose_pinv₁₁
    {P : Matrix m m R} {Y : Matrix m n R} (S : Matrix n n R)
    (hP : P.IsHermitian) (hrange : (1 - P * P.pinv) * Y = 0) :
    fromBlocks P Y Yᴴ S =
      blockLowerShear (Yᴴ * P.pinv) *
        fromBlocks P 0 0 (S - Yᴴ * P.pinv * Y) *
        (blockLowerShear (Yᴴ * P.pinv))ᴴ := by
  rw [conjTranspose_blockLowerShear, conjTranspose_mul, hP.pinv_isHermitian.eq,
    conjTranspose_conjTranspose]
  exact fromBlocks_eq_blockLowerShear_mul_blockUpperShear_pinv₁₁ S hP hrange

/-- **Pseudoinverse `(1,1)` block diagonalization**: multiplying `fromBlocks P Y Yᴴ S` on the left
and right by inverse unitriangular shears reduces it to `fromBlocks P 0 0 (S - Yᴴ * P.pinv * Y)`
whenever `P` is Hermitian and `(1 - P * P.pinv) * Y = 0`. -/
theorem blockLowerShear_mul_fromBlocks_mul_blockUpperShear_pinv₁₁
    {P : Matrix m m R} {Y : Matrix m n R} (S : Matrix n n R)
    (hP : P.IsHermitian) (hrange : (1 - P * P.pinv) * Y = 0) :
    blockLowerShear (-(Yᴴ * P.pinv)) * fromBlocks P Y Yᴴ S * blockUpperShear (-(P.pinv * Y)) =
      fromBlocks P 0 0 (S - Yᴴ * P.pinv * Y) := by
  have hB : P * P.pinv * Y = Y := by
    rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] at hrange
  have hC : Yᴴ * P.pinv * P = Yᴴ := by
    have hconj := congrArg Matrix.conjTranspose hB
    simpa only [conjTranspose_mul, hP.eq, hP.pinv_isHermitian.eq, Matrix.mul_assoc] using hconj
  simpa only [genSchurComplement₁₁_def] using
    blockLowerShear_mul_fromBlocks_mul_blockUpperShear S hC hB

end CongruenceFactorization

/-! ### 4. Albert's generalized PSD and PD Schur complement criteria -/

section BlockDiagonal

variable {m n R : Type*} [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]

/-- A `2 × 2` block-diagonal matrix `fromBlocks A 0 0 D` is positive semidefinite if and only if
both diagonal blocks `A` and `D` are positive semidefinite. -/
theorem PosSemidef.fromBlocks_diagonal_iff {A : Matrix m m R} {D : Matrix n n R} :
    (fromBlocks A 0 0 D).PosSemidef ↔ A.PosSemidef ∧ D.PosSemidef :=
  posSemidef_fromBlocks_zero₁₂_zero₂₁_iff

end BlockDiagonal

section AlbertCriterion

variable {m n R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

private lemma isHermitian_of_sub_pinv_isHermitian [Fintype n]
    {P : Matrix m m R} {Y : Matrix m n R} {S : Matrix n n R}
    (hS : S.IsHermitian) (hschur : (P - Y * S.pinv * Yᴴ).IsHermitian) :
    P.IsHermitian := by
  have hYS : (Y * S.pinv * Yᴴ).IsHermitian :=
    isHermitian_mul_mul_conjTranspose Y hS.pinv_isHermitian
  simpa only [sub_add_cancel] using hschur.add hYS

omit [PartialOrder R] [StarOrderedRing R] in
private lemma fromBlocks_submatrix_map_left {s : Type*} (e : s → m)
    (P : Matrix m m R) (Y : Matrix m n R) (S : Matrix n n R) :
    (fromBlocks P Y Yᴴ S).submatrix (Sum.map e id) (Sum.map e id) =
      fromBlocks (P.submatrix e e) (Y.submatrix e id) (Y.submatrix e id)ᴴ S := by
  ext (i | i) (j | j) <;> simp [conjTranspose_apply]

private lemma one_sub_mul_pinv_submatrix_left [Fintype n] [DecidableEq n] {s : Type*} (e : s → m)
    {Y : Matrix m n R} {S : Matrix n n R} (hrange : (1 - S * S.pinv) * Yᴴ = 0) :
    (1 - S * S.pinv) * (Y.submatrix e id)ᴴ = 0 := by
  ext i j
  have hij := congrFun (congrFun hrange i) (e j)
  simpa [Matrix.mul_apply, conjTranspose_apply, submatrix_apply] using hij

private lemma schurComplement_submatrix_left [Fintype n] {s : Type*} (e : s → m)
    (P : Matrix m m R) (Y : Matrix m n R) (S : Matrix n n R) :
    P.submatrix e e - Y.submatrix e id * S.pinv * (Y.submatrix e id)ᴴ =
      (P - Y * S.pinv * Yᴴ).submatrix e e := by
  ext i j
  simp [Matrix.sub_apply, Matrix.mul_apply, conjTranspose_apply, submatrix_apply]

/-- **Albert's generalized PSD Schur complement criterion (1969), `(2,2)`-pivot form**:
when `S.PosSemidef`, the partitioned matrix `fromBlocks P Y Yᴴ S` is positive semidefinite if and
only if `(1 - S * S.pinv) * Yᴴ = 0` and `(P - Y * S.pinv * Yᴴ).PosSemidef`. -/
theorem PosSemidef.fromBlocks_iff_pinv₂₂ [Fintype n] [DecidableEq n]
    (P : Matrix m m R) (Y : Matrix m n R) {S : Matrix n n R} (hS : S.PosSemidef) :
    (fromBlocks P Y Yᴴ S).PosSemidef ↔
      (1 - S * S.pinv) * Yᴴ = 0 ∧ (P - Y * S.pinv * Yᴴ).PosSemidef := by
  rw [← posSemidef_submatrix_equiv (Equiv.sumComm n m), Equiv.sumComm_apply,
    fromBlocks_submatrix_sum_swap_sum_swap]
  have hswap : (fromBlocks S Yᴴ Y P).PosSemidef ↔ (fromBlocks S Yᴴ (Yᴴ)ᴴ P).PosSemidef := by
    rw [conjTranspose_conjTranspose]
  rw [hswap, posSemidef_fromBlocks_iff S.mul_pinv_mul_self, and_iff_right hS,
    conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm]

/-- **Albert's generalized PSD Schur complement criterion (1969), unconditional `(2,2)` form**:
`fromBlocks P Y Yᴴ S` is positive semidefinite if and only if `S.PosSemidef`,
`(1 - S * S.pinv) * Yᴴ = 0`, and `(P - Y * S.pinv * Yᴴ).PosSemidef`. -/
theorem posSemidef_fromBlocks_iff_pinv₂₂ [Fintype n] [DecidableEq n]
    (P : Matrix m m R) (Y : Matrix m n R) (S : Matrix n n R) :
    (fromBlocks P Y Yᴴ S).PosSemidef ↔
      S.PosSemidef ∧ (1 - S * S.pinv) * Yᴴ = 0 ∧ (P - Y * S.pinv * Yᴴ).PosSemidef := by
  refine ⟨fun h ↦ ?_,
    fun ⟨hS, hrange, hschur⟩ ↦ (hS.fromBlocks_iff_pinv₂₂ P Y).mpr ⟨hrange, hschur⟩⟩
  have hS : S.PosSemidef := by simpa only [toBlocks_fromBlocks₂₂] using h.toBlocks₂₂
  exact ⟨hS, (hS.fromBlocks_iff_pinv₂₂ P Y).mp h⟩

/-- **Albert's generalized PSD Schur complement criterion (1969), `(1,1)`-pivot form**:
when `P.PosSemidef`, `fromBlocks P Y Yᴴ S` is positive semidefinite if and only if
`(1 - P * P.pinv) * Y = 0` and `(S - Yᴴ * P.pinv * Y).PosSemidef`. -/
theorem PosSemidef.fromBlocks_iff_pinv₁₁ [Fintype m] [DecidableEq m]
    {P : Matrix m m R} (hP : P.PosSemidef) (Y : Matrix m n R) (S : Matrix n n R) :
    (fromBlocks P Y Yᴴ S).PosSemidef ↔
      (1 - P * P.pinv) * Y = 0 ∧ (S - Yᴴ * P.pinv * Y).PosSemidef := by
  rw [posSemidef_fromBlocks_iff P.mul_pinv_mul_self, and_iff_right hP,
    Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm]

/-- **Albert's generalized PSD Schur complement criterion (1969), unconditional `(1,1)` form**:
`fromBlocks P Y Yᴴ S` is positive semidefinite if and only if `P.PosSemidef`,
`(1 - P * P.pinv) * Y = 0`, and `(S - Yᴴ * P.pinv * Y).PosSemidef`. -/
theorem posSemidef_fromBlocks_iff_pinv₁₁ [Fintype m] [DecidableEq m]
    (P : Matrix m m R) (Y : Matrix m n R) (S : Matrix n n R) :
    (fromBlocks P Y Yᴴ S).PosSemidef ↔
      P.PosSemidef ∧ (1 - P * P.pinv) * Y = 0 ∧ (S - Yᴴ * P.pinv * Y).PosSemidef := by
  refine ⟨fun h ↦ ?_,
    fun ⟨hP, hrange, hschur⟩ ↦ (hP.fromBlocks_iff_pinv₁₁ Y S).mpr ⟨hrange, hschur⟩⟩
  have hP : P.PosSemidef := by simpa only [toBlocks_fromBlocks₁₁] using h.toBlocks₁₁
  exact ⟨hP, (hP.fromBlocks_iff_pinv₁₁ Y S).mp h⟩

/-- Real/trivial-star transpose variant of `Matrix.PosSemidef.fromBlocks_iff_pinv₂₂`:
when `S.PosSemidef`, `(fromBlocks P Y Yᵀ S).PosSemidef ↔ (1 - S * S.pinv) * Yᵀ = 0 ∧
(P - Y * S.pinv * Yᵀ).PosSemidef`. -/
theorem PosSemidef.fromBlocks_transpose_iff_pinv₂₂ [TrivialStar R] [Fintype n] [DecidableEq n]
    (P : Matrix m m R) (Y : Matrix m n R) {S : Matrix n n R} (hS : S.PosSemidef) :
    (fromBlocks P Y Yᵀ S).PosSemidef ↔
      (1 - S * S.pinv) * Yᵀ = 0 ∧ (P - Y * S.pinv * Yᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hS.fromBlocks_iff_pinv₂₂ P Y

/-- Real/trivial-star transpose variant of `Matrix.PosSemidef.fromBlocks_iff_pinv₁₁`:
when `P.PosSemidef`, `(fromBlocks P Y Yᵀ S).PosSemidef ↔ (1 - P * P.pinv) * Y = 0 ∧
(S - Yᵀ * P.pinv * Y).PosSemidef`. -/
theorem PosSemidef.fromBlocks_transpose_iff_pinv₁₁ [TrivialStar R] [Fintype m] [DecidableEq m]
    {P : Matrix m m R} (hP : P.PosSemidef) (Y : Matrix m n R) (S : Matrix n n R) :
    (fromBlocks P Y Yᵀ S).PosSemidef ↔
      (1 - P * P.pinv) * Y = 0 ∧ (S - Yᵀ * P.pinv * Y).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hP.fromBlocks_iff_pinv₁₁ Y S

/-- Real/trivial-star unconditional transpose variant of
`Matrix.posSemidef_fromBlocks_iff_pinv₂₂`. -/
theorem posSemidef_fromBlocks_transpose_iff_pinv₂₂ [TrivialStar R] [Fintype n] [DecidableEq n]
    (P : Matrix m m R) (Y : Matrix m n R) (S : Matrix n n R) :
    (fromBlocks P Y Yᵀ S).PosSemidef ↔
      S.PosSemidef ∧ (1 - S * S.pinv) * Yᵀ = 0 ∧ (P - Y * S.pinv * Yᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_fromBlocks_iff_pinv₂₂ P Y S

/-- Real/trivial-star unconditional transpose variant of
`Matrix.posSemidef_fromBlocks_iff_pinv₁₁`. -/
theorem posSemidef_fromBlocks_transpose_iff_pinv₁₁ [TrivialStar R] [Fintype m] [DecidableEq m]
    (P : Matrix m m R) (Y : Matrix m n R) (S : Matrix n n R) :
    (fromBlocks P Y Yᵀ S).PosSemidef ↔
      P.PosSemidef ∧ (1 - P * P.pinv) * Y = 0 ∧ (S - Yᵀ * P.pinv * Y).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_fromBlocks_iff_pinv₁₁ P Y S

/-! ### 5. Nonsingular, positive-definite, and rank specializations -/

private lemma one_sub_mul_pinv_conjTranspose_eq_zero_of_posDef [Fintype n] [DecidableEq n]
    {S : Matrix n n R} (hS : S.PosDef) (Y : Matrix m n R) :
    (1 - S * S.pinv) * Yᴴ = 0 := by
  have hunit : IsUnit S := hS.isUnit
  have hdet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hunit
  rw [IsUnit.pinv_eq_inv hunit, S.mul_nonsing_inv hdet, sub_self, Matrix.zero_mul]

/-- When `S.PosDef`, the range condition `(1 - S * S.pinv) * Yᴴ = 0` holds automatically and
`(fromBlocks P Y Yᴴ S).PosSemidef` reduces to `(P - Y * S.pinv * Yᴴ).PosSemidef`. -/
theorem PosDef.fromBlocks₂₂_iff_pinv [Fintype n]
    (P : Matrix m m R) (Y : Matrix m n R) {S : Matrix n n R} (hS : S.PosDef) :
    (fromBlocks P Y Yᴴ S).PosSemidef ↔ (P - Y * S.pinv * Yᴴ).PosSemidef := by
  classical
  have hrange := one_sub_mul_pinv_conjTranspose_eq_zero_of_posDef hS Y
  rw [hS.posSemidef.fromBlocks_iff_pinv₂₂ P Y]
  simp [hrange]

/-- When `P.PosDef`, the range condition `(1 - P * P.pinv) * Y = 0` holds automatically and
`(fromBlocks P Y Yᴴ S).PosSemidef` reduces to `(S - Yᴴ * P.pinv * Y).PosSemidef`. -/
theorem PosDef.fromBlocks₁₁_iff_pinv [Fintype m]
    {P : Matrix m m R} (hP : P.PosDef) (Y : Matrix m n R) (S : Matrix n n R) :
    (fromBlocks P Y Yᴴ S).PosSemidef ↔ (S - Yᴴ * P.pinv * Y).PosSemidef := by
  classical
  have hrange : (1 - P * P.pinv) * Y = 0 := by
    simpa only [conjTranspose_conjTranspose] using
      one_sub_mul_pinv_conjTranspose_eq_zero_of_posDef hP Yᴴ
  rw [hP.posSemidef.fromBlocks_iff_pinv₁₁ Y S]
  simp [hrange]

/-- Nonsingular specialization of Albert's criterion without requiring `[Invertible S]` or
`[Finite m]`: if `S.PosDef`, then
`(fromBlocks P Y Yᴴ S).PosSemidef ↔ (P - Y * S⁻¹ * Yᴴ).PosSemidef`. -/
theorem PosSemidef.fromBlocks_iff_of_posDef₂₂ [Fintype n] [DecidableEq n]
    (P : Matrix m m R) (Y : Matrix m n R) {S : Matrix n n R} (hS : S.PosDef) :
    (fromBlocks P Y Yᴴ S).PosSemidef ↔ (P - Y * S⁻¹ * Yᴴ).PosSemidef := by
  rw [hS.fromBlocks₂₂_iff_pinv P Y, IsUnit.pinv_eq_inv hS.isUnit]

/-- Nonsingular `(1,1)` specialization of Albert's criterion without requiring `[Invertible P]` or
`[Finite n]`: if `P.PosDef`, then
`(fromBlocks P Y Yᴴ S).PosSemidef ↔ (S - Yᴴ * P⁻¹ * Y).PosSemidef`. -/
theorem PosSemidef.fromBlocks_iff_of_posDef₁₁ [Fintype m] [DecidableEq m]
    {P : Matrix m m R} (hP : P.PosDef) (Y : Matrix m n R) (S : Matrix n n R) :
    (fromBlocks P Y Yᴴ S).PosSemidef ↔ (S - Yᴴ * P⁻¹ * Y).PosSemidef := by
  rw [hP.fromBlocks₁₁_iff_pinv Y S, IsUnit.pinv_eq_inv hP.isUnit]

private lemma posDef_fromBlocks_submatrix_congr_iff [Fintype n]
    {s : Type*} [Finite s] (e : s → m)
    {P : Matrix m m R} {Y : Matrix m n R} {S : Matrix n n R} (hS : S.PosDef) :
    ((fromBlocks P Y Yᴴ S).submatrix (Sum.map e id) (Sum.map e id)).PosDef ↔
      ((P - Y * S.pinv * Yᴴ).submatrix e e).PosDef ∧ S.PosDef := by
  classical
  have := Fintype.ofFinite s
  have hrange := one_sub_mul_pinv_conjTranspose_eq_zero_of_posDef hS Y
  rw [fromBlocks_submatrix_map_left,
    fromBlocks_eq_blockUpperShear_mul_conjTranspose_pinv₂₂ _ hS.isHermitian
      (one_sub_mul_pinv_submatrix_left e hrange),
    schurComplement_submatrix_left]
  have hU : IsUnit (blockUpperShear (Y.submatrix e id * S.pinv)) :=
    (blockUpperShearUnit _).isUnit
  rw [← star_eq_conjTranspose, Matrix.IsUnit.posDef_star_right_conjugate_iff hU,
    posDef_fromBlocks_zero₁₂_zero₂₁_iff]

private lemma posDef_of_submatrix_finite₂₂ [Fintype n]
    {P : Matrix m m R} {Y : Matrix m n R} {S : Matrix n n R}
    (hS : S.PosDef) (hschur : (P - Y * S.pinv * Yᴴ).PosDef) :
    (fromBlocks P Y Yᴴ S).PosDef := by
  classical
  have hP := isHermitian_of_sub_pinv_isHermitian hS.isHermitian hschur.isHermitian
  refine ⟨IsHermitian.fromBlocks hP rfl hS.isHermitian, fun x hx ↦ ?_⟩
  let s : Finset m := x.support.preimage Sum.inl Sum.inl_injective.injOn
  let e : s → m := Subtype.val
  let f : s ⊕ n → m ⊕ n := Sum.map e id
  have hf : Function.Injective f := Subtype.val_injective.sumMap Function.injective_id
  have hsupp : ↑x.support ⊆ Set.range f := by
    rintro (i | j) hi
    · exact ⟨Sum.inl ⟨i, by simpa [s] using hi⟩, rfl⟩
    · exact ⟨Sum.inr j, rfl⟩
  let y : s ⊕ n →₀ R := x.comapDomain f hf.injOn
  have hmap : y.mapDomain f = x := Finsupp.mapDomain_comapDomain f hf x hsupp
  have hy_ne : y ≠ 0 := fun h0 ↦ hx (by rw [← hmap, h0, Finsupp.mapDomain_zero])
  have hfin : ((fromBlocks P Y Yᴴ S).submatrix f f).PosDef :=
    (posDef_fromBlocks_submatrix_congr_iff e hS).mpr
      ⟨hschur.submatrix Subtype.val_injective, hS⟩
  have hy := hfin.2 hy_ne
  rw [← hmap, Finsupp.sum_mapDomain_index (by simp) (by simp [star_add, add_mul])]
  have hy' : 0 < y.sum fun a xa ↦ y.sum fun b xb ↦
      star xa * fromBlocks P Y Yᴴ S (f a) (f b) * xb := by
    simpa [Finsupp.sum_mapDomain_index, mul_add] using hy
  refine lt_of_lt_of_eq hy' ?_
  refine Finsupp.sum_congr fun a _ ↦ ?_
  rw [Finsupp.sum_mapDomain_index (by simp) (by simp [mul_add])]

/-- **Albert's strict positive-definiteness Schur complement criterion (1969), `(2,2)`-pivot form**:
`fromBlocks P Y Yᴴ S` is positive definite if and only if `S.PosDef` and
`(P - Y * S.pinv * Yᴴ).PosDef`. -/
theorem PosDef.fromBlocks_iff_pinv₂₂ [Fintype n]
    (P : Matrix m m R) (Y : Matrix m n R) (S : Matrix n n R) :
    (fromBlocks P Y Yᴴ S).PosDef ↔ S.PosDef ∧ (P - Y * S.pinv * Yᴴ).PosDef := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨hS, hschur⟩ ↦ posDef_of_submatrix_finite₂₂ hS hschur⟩
  have hS : S.PosDef := h.submatrix Sum.inr_injective
  have hschurHerm : (P - Y * S.pinv * Yᴴ).IsHermitian :=
    ((hS.posSemidef.fromBlocks_iff_pinv₂₂ P Y).mp h.posSemidef).2.isHermitian
  refine ⟨hS, hschurHerm, fun u hu ↦ ?_⟩
  let e : u.support → m := Subtype.val
  have hfin : ((fromBlocks P Y Yᴴ S).submatrix (Sum.map e id) (Sum.map e id)).PosDef :=
    h.submatrix (Subtype.val_injective.sumMap Function.injective_id)
  have hsubPosDef : ((P - Y * S.pinv * Yᴴ).submatrix e e).PosDef :=
    ((posDef_fromBlocks_submatrix_congr_iff e hS).mp hfin).1
  let u' : u.support →₀ R := u.comapDomain e Subtype.val_injective.injOn
  have hsupp : ↑u.support ⊆ Set.range e := fun a ha ↦ ⟨⟨a, ha⟩, rfl⟩
  have hmap : u'.mapDomain e = u := Finsupp.mapDomain_comapDomain e Subtype.val_injective u hsupp
  have hu' : u' ≠ 0 := fun h0 ↦ hu (by rw [← hmap, h0, Finsupp.mapDomain_zero])
  have hpos := hsubPosDef.2 hu'
  rw [← hmap, Finsupp.sum_mapDomain_index (by simp) (by simp [star_add, add_mul])]
  refine lt_of_lt_of_eq hpos ?_
  refine Finsupp.sum_congr fun a _ ↦ ?_
  rw [Finsupp.sum_mapDomain_index (by simp) (by simp [mul_add])]
  rfl

/-- **Albert's strict positive-definiteness Schur complement criterion (1969), `(1,1)`-pivot form**:
`fromBlocks P Y Yᴴ S` is positive definite if and only if `P.PosDef` and
`(S - Yᴴ * P.pinv * Y).PosDef`. -/
theorem PosDef.fromBlocks_iff_pinv₁₁ [Fintype m]
    (P : Matrix m m R) (Y : Matrix m n R) (S : Matrix n n R) :
    (fromBlocks P Y Yᴴ S).PosDef ↔ P.PosDef ∧ (S - Yᴴ * P.pinv * Y).PosDef := by
  have hequiv : ((fromBlocks P Y Yᴴ S).submatrix (Equiv.sumComm n m) (Equiv.sumComm n m)).PosDef ↔
      (fromBlocks P Y Yᴴ S).PosDef := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix (Equiv.sumComm n m).injective⟩
    have h' := h.submatrix (Equiv.sumComm n m).symm.injective
    simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using h'
  rw [← hequiv, Equiv.sumComm_apply, fromBlocks_submatrix_sum_swap_sum_swap]
  have hswap : (fromBlocks S Yᴴ Y P).PosDef ↔ (fromBlocks S Yᴴ (Yᴴ)ᴴ P).PosDef := by
    rw [conjTranspose_conjTranspose]
  rw [hswap]
  simpa only [conjTranspose_conjTranspose] using PosDef.fromBlocks_iff_pinv₂₂ S Yᴴ P

/-- Positive-semidefinite `(2,2)` block rank additivity with `Matrix.pinv`:
if `(fromBlocks P Y Yᴴ S).PosSemidef`, then
`(fromBlocks P Y Yᴴ S).rank = (P - Y * S.pinv * Yᴴ).rank + S.rank`. -/
theorem PosSemidef.rank_fromBlocks_eq_add_pinv₂₂ [Finite m] [Fintype n]
    {P : Matrix m m R} {Y : Matrix m n R} {S : Matrix n n R}
    (h : (fromBlocks P Y Yᴴ S).PosSemidef) :
    (fromBlocks P Y Yᴴ S).rank = (P - Y * S.pinv * Yᴴ).rank + S.rank :=
  h.rank_fromBlocks_eq_add_schurComplement₂₂
    (isHermitian_fromBlocks_iff.mp h.isHermitian).2.2.2.pinv_isHermitian S.mul_pinv_mul_self

/-- Positive-semidefinite `(1,1)` block rank additivity with `Matrix.pinv`:
if `(fromBlocks P Y Yᴴ S).PosSemidef`, then
`(fromBlocks P Y Yᴴ S).rank = P.rank + (S - Yᴴ * P.pinv * Y).rank`. -/
theorem PosSemidef.rank_fromBlocks_eq_add_pinv₁₁ [Fintype m] [Finite n]
    {P : Matrix m m R} {Y : Matrix m n R} {S : Matrix n n R}
    (h : (fromBlocks P Y Yᴴ S).PosSemidef) :
    (fromBlocks P Y Yᴴ S).rank = P.rank + (S - Yᴴ * P.pinv * Y).rank :=
  h.rank_fromBlocks_eq_add_schurComplement₁₁
    (isHermitian_fromBlocks_iff.mp h.isHermitian).1.pinv_isHermitian P.mul_pinv_mul_self

end AlbertCriterion

/-! ### 6. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

private lemma finTwoProj_posSemidef {R : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] :
    (Matrix.of ![![(1 : R), 0], ![0, 0]]).PosSemidef := by
  have hdiag : Matrix.of ![![(1 : R), 0], ![0, 0]] =
      diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : R) else 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, posSemidef_diagonal_iff]
  intro i
  fin_cases i
  · exact zero_le_one
  · exact le_rfl

private lemma finTwoProj_det_eq_zero {R : Type*} [CommRing R] :
    (Matrix.of ![![(1 : R), 0], ![0, 0]]).det = 0 := by
  simp [Matrix.det_fin_two]

private lemma finTwoProj_ne_zero {R : Type*} [Ring R] [Nontrivial R] :
    (Matrix.of ![![(1 : R), 0], ![0, 0]]) ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00

private lemma finOneTwo_conjTranspose_eq_transpose {R : Type*} [Ring R] [StarRing R] :
    (Matrix.of ![![(1 : R), 0]])ᴴ = (Matrix.of ![![(1 : R), 0]])ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma finTwoProj_range_eq_zero {R : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] :
    let Y : Matrix (Fin 1) (Fin 2) R := Matrix.of ![![1, 0]]
    let S : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 0], ![0, 0]]
    (1 - S * S.pinv) * Yᴴ = 0 := by
  intro Y S
  rw [pinv_fin_two_proj]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Y, S, Matrix.mul_apply, Fin.sum_univ_two]

private lemma finTwoProj_schur_mul_eq_one {R : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] :
    let Y : Matrix (Fin 1) (Fin 2) R := Matrix.of ![![1, 0]]
    let S : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 0], ![0, 0]]
    Y * S.pinv * Yᴴ = 1 := by
  intro Y S
  rw [pinv_fin_two_proj]
  ext i j
  fin_cases i; fin_cases j; simp [Y, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Non-vacuity witness with a singular nonzero PSD block on `Fin 1 ⊕ Fin 2`**: over every
star-ordered field `R`, for `P = !![2]`, `Y = !![1, 0]`, and `S = !![1, 0; 0, 0]`, the pivot
block `S` is nonzero and singular (`S.det = 0`, `¬ IsUnit S`) and positive semidefinite, the range
condition `(1 - S * S.pinv) * Yᴴ = 0` and Schur positivity `(P - Y * S.pinv * Yᴴ).PosSemidef`
both hold, and `(fromBlocks P Y Yᴴ S).PosSemidef` (as well as `(fromBlocks P Y Yᵀ S).PosSemidef`)
holds. -/
theorem albertSchur_singular_posSemidef_fin_one_two_witness (R : Type*) [Field R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] :
    Nontrivial (Fin 1 ⊕ Fin 2) ∧
      let P : Matrix (Fin 1) (Fin 1) R := Matrix.of ![![2]]
      let Y : Matrix (Fin 1) (Fin 2) R := Matrix.of ![![1, 0]]
      let S : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 0], ![0, 0]]
      S ≠ 0 ∧ S.det = 0 ∧ ¬ IsUnit S ∧ S.PosSemidef ∧
        (1 - S * S.pinv) * Yᴴ = 0 ∧ (P - Y * S.pinv * Yᴴ).PosSemidef ∧
        (fromBlocks P Y Yᴴ S).PosSemidef ∧ (fromBlocks P Y Yᵀ S).PosSemidef := by
  refine ⟨⟨Sum.inl 0, Sum.inr 0, by decide⟩, ?_⟩
  intro P Y S
  have hS_psd : S.PosSemidef := finTwoProj_posSemidef
  have hS_det : S.det = 0 := finTwoProj_det_eq_zero
  have hS_notUnit : ¬ IsUnit S := by
    rw [isUnit_iff_isUnit_det, hS_det]
    exact not_isUnit_zero
  have hrange : (1 - S * S.pinv) * Yᴴ = 0 := finTwoProj_range_eq_zero
  have hschur_eq : P - Y * S.pinv * Yᴴ = 1 := by
    rw [finTwoProj_schur_mul_eq_one]
    ext i j
    fin_cases i; fin_cases j
    simp [P]
    ring
  have hschur : (P - Y * S.pinv * Yᴴ).PosSemidef := by
    rw [hschur_eq]
    exact PosSemidef.one
  have hM : (fromBlocks P Y Yᴴ S).PosSemidef :=
    (hS_psd.fromBlocks_iff_pinv₂₂ P Y).mpr ⟨hrange, hschur⟩
  have hMT : (fromBlocks P Y Yᵀ S).PosSemidef := by
    rw [← finOneTwo_conjTranspose_eq_transpose]
    exact hM
  exact ⟨finTwoProj_ne_zero, hS_det, hS_notUnit, hS_psd, hrange, hschur, hM, hMT⟩

open scoped ComplexOrder in
/-- **Complex non-trivial-star witness on `Fin 1 ⊕ Fin 2`**: over `ℂ`, taking `P = !![2]`,
`Y = !![Complex.I, 0]`, and `S = !![1, 0; 0, 0]` gives a singular nonzero positive-semidefinite
block `S` such that `(fromBlocks P Y Yᴴ S).PosSemidef` holds while
`(fromBlocks P Y Yᵀ S).PosSemidef` fails (since `Yᴴ ≠ Yᵀ`). -/
theorem albertSchur_complex_fin_one_two_witness :
    let P : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![2]]
    let Y : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![Complex.I, 0]]
    let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 0]]
    S.det = 0 ∧ S.PosSemidef ∧ (1 - S * S.pinv) * Yᴴ = 0 ∧
      (P - Y * S.pinv * Yᴴ).PosSemidef ∧ (fromBlocks P Y Yᴴ S).PosSemidef ∧
      ¬ (fromBlocks P Y Yᵀ S).PosSemidef := by
  intro P Y S
  have hS_psd : S.PosSemidef := finTwoProj_posSemidef
  have hS_det : S.det = 0 := finTwoProj_det_eq_zero
  have hrange : (1 - S * S.pinv) * Yᴴ = 0 := by
    rw [pinv_fin_two_proj]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y, S, Matrix.mul_apply, Fin.sum_univ_two]
  have hschur_eq : P - Y * S.pinv * Yᴴ = 1 := by
    rw [pinv_fin_two_proj]
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
      conjTranspose_apply, P, Y, Matrix.of_apply, Fin.isValue]
    norm_num [Complex.I_mul_I]
  have hschur : (P - Y * S.pinv * Yᴴ).PosSemidef := by
    rw [hschur_eq]
    exact PosSemidef.one
  have hM : (fromBlocks P Y Yᴴ S).PosSemidef :=
    (hS_psd.fromBlocks_iff_pinv₂₂ P Y).mpr ⟨hrange, hschur⟩
  have hNotMT : ¬ (fromBlocks P Y Yᵀ S).PosSemidef := by
    intro hMT
    have hHerm := (isHermitian_fromBlocks_iff.mp hMT.isHermitian).2.1
    have h00 := congrFun (congrFun hHerm 0) 0
    simp only [conjTranspose_apply, transpose_apply, Y, Matrix.of_apply, Fin.isValue,
      RCLike.star_def] at h00
    have him := congrArg Complex.im h00
    norm_num at him
  exact ⟨hS_det, hS_psd, hrange, hschur, hM, hNotMT⟩

/-- **Sharpness counterexample (failure of the range condition `(1 - S * S.pinv) * Yᴴ = 0`)**:
on `Fin 1 ⊕ Fin 1`, taking `P = 1`, `Y = 1`, and `S = 0`, both `S.PosSemidef` and
`(P - Y * S.pinv * Yᴴ).PosSemidef` (`= 1.PosSemidef`) hold, yet `(1 - S * S.pinv) * Yᴴ = 1 ≠ 0`
and `¬ (fromBlocks P Y Yᴴ S).PosSemidef` (and `¬ (fromBlocks P Y Yᵀ S).PosSemidef`). -/
theorem albertSchur_range_sharpness_fin_one_one_witness (R : Type*) [Field R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] :
    Nontrivial (Fin 1 ⊕ Fin 1) ∧
      let P : Matrix (Fin 1) (Fin 1) R := 1
      let Y : Matrix (Fin 1) (Fin 1) R := 1
      let S : Matrix (Fin 1) (Fin 1) R := 0
      P.IsHermitian ∧ S.PosSemidef ∧ (P - Y * S.pinv * Yᴴ).PosSemidef ∧
        (1 - S * S.pinv) * Yᴴ ≠ 0 ∧
        ¬ (fromBlocks P Y Yᴴ S).PosSemidef ∧ ¬ (fromBlocks P Y Yᵀ S).PosSemidef := by
  refine ⟨⟨Sum.inl 0, Sum.inr 0, by decide⟩, ?_⟩
  intro P Y S
  have hS : S.PosSemidef := PosSemidef.zero
  have hschur : (P - Y * S.pinv * Yᴴ).PosSemidef := by
    simpa [P, Y, S] using (PosSemidef.one : (1 : Matrix (Fin 1) (Fin 1) R).PosSemidef)
  have hrange : (1 - S * S.pinv) * Yᴴ ≠ 0 := by
    simp only [S, Y, pinv_zero, Matrix.zero_mul, sub_zero, Matrix.one_mul, conjTranspose_one]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
  have hnot : ¬ (fromBlocks P Y Yᴴ S).PosSemidef := by
    intro h
    exact hrange h.one_sub_mul_pinv_conjTranspose_eq_zero_of_fromBlocks
  have hnotT : ¬ (fromBlocks P Y Yᵀ S).PosSemidef := by
    simpa [Y] using hnot
  exact ⟨isHermitian_one, hS, hschur, hrange, hnot, hnotT⟩

/-- **Sharpness counterexample (failure of Schur-complement positivity)**:
on `Fin 1 ⊕ Fin 2`, taking `P = 0`, `Y = !![1, 0]`, and `S = !![1, 0; 0, 0]`, both `S.PosSemidef`
and `(1 - S * S.pinv) * Yᴴ = 0` hold, yet `P - Y * S.pinv * Yᴴ = -1` fails to be positive
semidefinite and `¬ (fromBlocks P Y Yᴴ S).PosSemidef` (and `¬ (fromBlocks P Y Yᵀ S).PosSemidef`). -/
theorem albertSchur_schur_sharpness_fin_one_two_witness (R : Type*) [Field R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] :
    Nontrivial (Fin 1 ⊕ Fin 2) ∧
      let P : Matrix (Fin 1) (Fin 1) R := 0
      let Y : Matrix (Fin 1) (Fin 2) R := Matrix.of ![![1, 0]]
      let S : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 0], ![0, 0]]
      P.IsHermitian ∧ S.PosSemidef ∧ (1 - S * S.pinv) * Yᴴ = 0 ∧
        P - Y * S.pinv * Yᴴ = -1 ∧ ¬ (P - Y * S.pinv * Yᴴ).PosSemidef ∧
        ¬ (fromBlocks P Y Yᴴ S).PosSemidef ∧ ¬ (fromBlocks P Y Yᵀ S).PosSemidef := by
  refine ⟨⟨Sum.inl 0, Sum.inr 0, by decide⟩, ?_⟩
  intro P Y S
  have hS : S.PosSemidef := finTwoProj_posSemidef
  have hrange : (1 - S * S.pinv) * Yᴴ = 0 := finTwoProj_range_eq_zero
  have hschur_eq : P - Y * S.pinv * Yᴴ = -1 := by
    rw [show P = 0 from rfl, zero_sub, finTwoProj_schur_mul_eq_one]
  have hnot_schur : ¬ (P - Y * S.pinv * Yᴴ).PosSemidef := by
    rw [hschur_eq]
    intro h
    have h00 := h.diag_nonneg (i := (0 : Fin 1))
    simp only [Matrix.neg_apply, Matrix.one_apply_eq, neg_nonneg] at h00
    exact zero_ne_one (le_antisymm zero_le_one h00)
  have hnot : ¬ (fromBlocks P Y Yᴴ S).PosSemidef := by
    intro h
    exact hnot_schur ((hS.fromBlocks_iff_pinv₂₂ P Y).mp h).2
  have hnotT : ¬ (fromBlocks P Y Yᵀ S).PosSemidef := by
    rw [← finOneTwo_conjTranspose_eq_transpose]
    exact hnot
  exact ⟨isHermitian_zero, hS, hrange, hschur_eq, hnot_schur, hnot, hnotT⟩

end Witnesses

end Matrix
