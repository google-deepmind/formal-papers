module

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares

import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Generalized Nyström Approximation, Best-Approximation CUR, and Leave-Right-Out Formulas

This module develops generalized Nyström matrix approximation, best-approximation CUR optimality
(Park–Nakatsukasa), CUR skeleton interpolation and Schur-complement column residuals, and the
deterministic equivalence between the naive and fast Leave-Right-Out (LRO) error formulas inside
`namespace Matrix`:

1. **Generalized Nyström approximation (`Matrix.genNystromApprox`)**: definition
   `(A * X) * (Yᴴ * A * X)⁺ * (Yᴴ * A)`, zero and conjugate-transpose identities, exact
   rank-preserving recovery (`Matrix.genNystromApprox_eq_self_of_rank_eq`), and coordinate-selection
   identification with `Matrix.pinvCurApprox`
   (`Matrix.genNystromApprox_submatrix_one_eq_pinvCurApprox`).
2. **Best-approximation CUR optimality (`Matrix.curBestApprox`)**: definition
   `C * (C⁺ * A * R₀⁺) * R₀`, zero and conjugate-transpose identities, two-sided normal equations,
   Frobenius orthogonality (`Matrix.frobenius_inner_sub_curBestApprox_mul_eq_zero`), Pythagorean
   residual splitting (`Matrix.frobenius_norm_sq_sub_cur_eq_add`), and global Frobenius optimality
   (`Matrix.frobenius_norm_sub_curBestApprox_le`).
3. **CUR skeleton interpolation & column residuals**: full-column-rank column interpolation
   (`Matrix.submatrix_pinvCurApprox_cols_eq_of_rank`), full-row-rank row interpolation
   (`Matrix.submatrix_pinvCurApprox_rows_eq_of_rank`), and the Schur-complement column residual
   identity (`Matrix.sub_pinvCurApprox_submatrix_cols`).
4. **Leave-Right-Out (LRO) for Generalized Nyström**: leave-one-column-out approximation
   (`Matrix.genNystromLeaveCol`), naive LRO (`Matrix.naiveLRO`), fast LRO (`Matrix.fastLRO`),
   positive real part of diagonal entries of `(Hᴴ * H)⁻¹`
   (`Matrix.pos_re_diag_inv_gram_of_mulVec_injective`), and the exact identity
   `Matrix.naiveLRO_eq_fastLRO`.
5. **Concrete non-vacuity and separation witnesses**: strict improvement of `curBestApprox` over
   `pinvCurApprox` on `Fin 2`, non-diagonal `Fin 2` verification of `naiveLRO = fastLRO`, and a
   `4 × 4` block-diagonal failure witness where CUR LRO equals `1` while the true Frobenius error
   exceeds `10`.

## Main declarations

- `Matrix.genNystromApprox`, `Matrix.genNystromApprox_def`, `Matrix.genNystromApprox_zero`,
  `Matrix.genNystromApprox_zero_left`, `Matrix.genNystromApprox_zero_right`,
  `Matrix.genNystromApprox_conjTranspose`, `Matrix.genNystromApprox_eq_self_of_isInnerInverse`,
  `Matrix.genNystromApprox_eq_self_of_rank_eq`,
  `Matrix.genNystromApprox_submatrix_one_eq_pinvCurApprox`.
- `Matrix.curBestApprox`, `Matrix.curBestApprox_def`, `Matrix.curBestApprox_zero_left`,
  `Matrix.curBestApprox_zero_middle`, `Matrix.curBestApprox_zero_right`,
  `Matrix.curBestApprox_conjTranspose`,
  `Matrix.conjTranspose_mul_sub_curBestApprox_mul_conjTranspose`,
  `Matrix.frobenius_inner_sub_curBestApprox_mul_eq_zero`, `Matrix.frobenius_norm_sq_sub_cur_eq_add`,
  `Matrix.frobenius_norm_sub_curBestApprox_le`.
- `Matrix.submatrix_pinvCurApprox_cols_eq_of_rank`,
  `Matrix.submatrix_pinvCurApprox_rows_eq_of_rank`, `Matrix.sub_pinvCurApprox_submatrix_cols`.
- `Matrix.genNystromLeaveCol`, `Matrix.genNystromLeaveCol_def`,
  `Matrix.genNystromLeaveCol_zero`, `Matrix.naiveLRO`, `Matrix.naiveLRO_def`,
  `Matrix.naiveLRO_zero`, `Matrix.naiveLRO_nonneg`, `Matrix.fastLRO`, `Matrix.fastLRO_def`,
  `Matrix.fastLRO_zero_left`, `Matrix.fastLRO_nonneg`,
  `Matrix.pos_re_diag_inv_gram_of_mulVec_injective`, `Matrix.naiveLRO_eq_fastLRO`.
- `Matrix.exists_curBestApprox_strict_lt_fin_two`,
  `Matrix.naiveLRO_eq_fastLRO_witness_fin_two`,
  `Matrix.exists_curLRO_underestimate_witness_fin_four`.

## References

* Lorenzo Lazzarino, Katherine J. Pearce, Nathaniel Pritchard, *Blind error estimation for CUR
  approximation*, arXiv:2609.23810 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix ComplexOrder InnerProductSpace

namespace Matrix

/-! ### 1. Generalized Nyström approximation -/

section GenNystrom

private lemma mul_left_cancel_of_mulVec_inj {R l m n : Type*} [Semiring R] [Fintype m]
    {L : Matrix l m R} (hL : Function.Injective L.mulVec) {X Y : Matrix m n R}
    (h : L * X = L * Y) : X = Y := by
  ext i j
  have hcol : X.col j = Y.col j := hL <| funext fun a ↦ by
    have ha := congr_fun (congr_fun h a) j
    simpa [Matrix.mul_apply, mulVec, dotProduct, col_apply] using ha
  exact congr_fun hcol i

private lemma mul_right_cancel_of_vecMul_inj {R l m n : Type*} [Semiring R] [Fintype m]
    {R₀ : Matrix m n R} (hR : Function.Injective R₀.vecMul) {X Y : Matrix l m R}
    (h : X * R₀ = Y * R₀) : X = Y := by
  ext i j
  have hrow : X.row i = Y.row i := hR <| funext fun b ↦ by
    have hb := congr_fun (congr_fun h i) b
    simpa [Matrix.mul_apply, vecMul, dotProduct, row_apply] using hb
  exact congr_fun hrow j

/-- Exact generalized Nyström recovery for any inner `{1}`-inverse `G` of `Yᴴ * A * X`:
if `(Yᴴ * A * X).rank = A.rank`, then `(A * X) * G * (Yᴴ * A) = A`. -/
theorem genNystromApprox_eq_self_of_isInnerInverse {K m n r s : Type*} [Field K] [StarRing K]
    [Fintype m] [Fintype n] [Fintype r] [Fintype s]
    (A : Matrix m n K) (X : Matrix n r K) (Y : Matrix m s K) (G : Matrix r s K)
    (hG : IsInnerInverse (Yᴴ * A * X) G) (hrank : (Yᴴ * A * X).rank = A.rank) :
    (A * X) * G * (Yᴴ * A) = A := by
  obtain ⟨L, R₀, hA⟩ := A.exists_eq_mul_fin_rank
  let LY : Matrix s (Fin A.rank) K := Yᴴ * L
  let RX : Matrix (Fin A.rank) r K := R₀ * X
  have hYAX : Yᴴ * A * X = LY * RX := by
    have h1 : Yᴴ * A = LY * R₀ := (congrArg (Yᴴ * ·) hA).trans (Matrix.mul_assoc Yᴴ L R₀).symm
    rw [h1, Matrix.mul_assoc]
  have hcard : (Yᴴ * A * X).rank = Fintype.card (Fin A.rank) := by
    rw [hrank, Fintype.card_fin]
  have hLY_rank : LY.rank = Fintype.card (Fin A.rank) := rank_left_factor_eq hcard hYAX
  have hRX_rank : RX.rank = Fintype.card (Fin A.rank) := by
    refine le_antisymm RX.rank_le_card_height ?_
    calc Fintype.card (Fin A.rank) = (Yᴴ * A * X).rank := hcard.symm
      _ = (LY * RX).rank := congrArg Matrix.rank hYAX
      _ ≤ RX.rank := rank_mul_le_right LY RX
  have hLY_inj : Function.Injective LY.mulVec :=
    (rank_eq_card_iff_mulVec_injective LY).mp hLY_rank
  have hRX_inj : Function.Injective RX.vecMul :=
    (rank_eq_card_iff_vecMul_injective RX).mp hRX_rank
  have hinner :
      LY * (RX * G * LY) * RX = LY * (1 : Matrix (Fin A.rank) (Fin A.rank) K) * RX := by
    calc LY * (RX * G * LY) * RX
        = (LY * RX) * G * (LY * RX) := by simp only [Matrix.mul_assoc]
      _ = LY * RX := hYAX ▸ hG.mul_mul_eq_self
      _ = LY * (1 : Matrix (Fin A.rank) (Fin A.rank) K) * RX := by rw [Matrix.mul_one]
  have hmid : RX * G * LY = (1 : Matrix (Fin A.rank) (Fin A.rank) K) :=
    mul_left_cancel_of_mulVec_inj hLY_inj
      (mul_right_cancel_of_vecMul_inj hRX_inj (by simpa [Matrix.mul_assoc] using hinner))
  have hAX : A * X = L * RX := (congrArg (· * X) hA).trans (Matrix.mul_assoc L R₀ X)
  have hYA : Yᴴ * A = LY * R₀ := (congrArg (Yᴴ * ·) hA).trans (Matrix.mul_assoc Yᴴ L R₀).symm
  calc (A * X) * G * (Yᴴ * A)
      = (L * RX) * G * (LY * R₀) := by rw [hAX, hYA]
    _ = L * (RX * G * LY) * R₀ := by simp only [Matrix.mul_assoc]
    _ = L * (1 : Matrix (Fin A.rank) (Fin A.rank) K) * R₀ := by rw [hmid]
    _ = A := by rw [Matrix.mul_one, ← hA]

section GenNystromStarOrdered

variable {R m n r s : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [Fintype r] [Fintype s]

/-- The **generalized Nyström approximation** `(A * X) * (Yᴴ * A * X)⁺ * (Yᴴ * A)` of a
rectangular matrix `A : Matrix m n R` with right sketch `X : Matrix n r R` and left sketch
`Y : Matrix m s R`. -/
noncomputable def genNystromApprox (A : Matrix m n R) (X : Matrix n r R) (Y : Matrix m s R) :
    Matrix m n R :=
  (A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A)

/-- Definitional expansion of `Matrix.genNystromApprox`. -/
theorem genNystromApprox_def (A : Matrix m n R) (X : Matrix n r R) (Y : Matrix m s R) :
    genNystromApprox A X Y = (A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A) := rfl

/-- The generalized Nyström approximation of the zero matrix is zero. -/
@[simp, grind =] theorem genNystromApprox_zero (X : Matrix n r R) (Y : Matrix m s R) :
    genNystromApprox (0 : Matrix m n R) X Y = 0 := by
  simp [genNystromApprox_def]

/-- Zero right sketch annihilates `Matrix.genNystromApprox`. -/
@[simp, grind =] theorem genNystromApprox_zero_left (A : Matrix m n R) (Y : Matrix m s R) :
    genNystromApprox A (0 : Matrix n r R) Y = 0 := by
  simp [genNystromApprox_def]

/-- Zero left sketch annihilates `Matrix.genNystromApprox`. -/
@[simp, grind =] theorem genNystromApprox_zero_right (A : Matrix m n R) (X : Matrix n r R) :
    genNystromApprox A X (0 : Matrix m s R) = 0 := by
  simp [genNystromApprox_def]

/-- Conjugate transposition intertwines `Matrix.genNystromApprox` by swapping the left and right
sketch matrices: `(genNystromApprox A X Y)ᴴ = genNystromApprox Aᴴ Y X`. -/
theorem genNystromApprox_conjTranspose (A : Matrix m n R) (X : Matrix n r R)
    (Y : Matrix m s R) :
    (genNystromApprox A X Y)ᴴ = genNystromApprox Aᴴ Y X := by
  rw [genNystromApprox_def, genNystromApprox_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← pinv_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc Xᴴ Aᴴ Y]
  simp only [Matrix.mul_assoc]

/-- **Exact generalized Nyström recovery theorem**: over a star-ordered field `R`, if the core
matrix `Yᴴ * A * X` has the same rank as `A`, then `genNystromApprox A X Y = A`. -/
theorem genNystromApprox_eq_self_of_rank_eq (A : Matrix m n R) (X : Matrix n r R)
    (Y : Matrix m s R) (hrank : (Yᴴ * A * X).rank = A.rank) :
    genNystromApprox A X Y = A :=
  genNystromApprox_eq_self_of_isInnerInverse A X Y (Yᴴ * A * X).pinv
    (isMoorePenroseInverse_pinv (Yᴴ * A * X)).isInnerInverse hrank

/-- **Coordinate-selection equivalence between generalized Nyström and CUR**: when `X` and `Y`
are coordinate-selection submatrices of the identity selecting columns `J` and rows `I`,
`genNystromApprox A X Y` equals `A.pinvCurApprox I J`. -/
theorem genNystromApprox_submatrix_one_eq_pinvCurApprox [DecidableEq m] [DecidableEq n]
    (A : Matrix m n R) (I : s → m) (J : r → n) :
    genNystromApprox A ((1 : Matrix n n R).submatrix id J)
      ((1 : Matrix m m R).submatrix id I) = A.pinvCurApprox I J := by
  have hAX : A * (1 : Matrix n n R).submatrix id J = A.submatrix id J := by
    ext i k
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hYA : ((1 : Matrix m m R).submatrix id I)ᴴ * A = A.submatrix I id := by
    ext k j
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hYAX : ((1 : Matrix m m R).submatrix id I)ᴴ * A * (1 : Matrix n n R).submatrix id J =
      A.submatrix I J := by
    rw [hYA]
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [genNystromApprox_def, hAX, hYAX, hYA, pinvCurApprox_def]

end GenNystromStarOrdered

end GenNystrom

/-! ### 2. Best-approximation CUR optimality (Park–Nakatsukasa) -/

section CURBestApprox

section StarOrdered

variable {R m n p s : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [Fintype p] [Fintype s]

/-- The **best-approximation CUR decomposition** `C * (C⁺ * A * R₀⁺) * R₀` of `A : Matrix m n R`
with column factor `C : Matrix m p R` and row factor `R₀ : Matrix s n R`. -/
noncomputable def curBestApprox (A : Matrix m n R) (C : Matrix m p R) (R₀ : Matrix s n R) :
    Matrix m n R :=
  C * (C.pinv * A * R₀.pinv) * R₀

/-- Definitional expansion of `Matrix.curBestApprox`. -/
theorem curBestApprox_def (A : Matrix m n R) (C : Matrix m p R) (R₀ : Matrix s n R) :
    curBestApprox A C R₀ = C * (C.pinv * A * R₀.pinv) * R₀ := rfl

/-- The best-approximation CUR of the zero matrix is zero. -/
@[simp, grind =] theorem curBestApprox_zero_left (C : Matrix m p R) (R₀ : Matrix s n R) :
    curBestApprox (0 : Matrix m n R) C R₀ = 0 := by
  simp [curBestApprox_def]

/-- Zero left factor `C` annihilates `Matrix.curBestApprox`. -/
@[simp, grind =] theorem curBestApprox_zero_middle (A : Matrix m n R) (R₀ : Matrix s n R) :
    curBestApprox A (0 : Matrix m p R) R₀ = 0 := by
  simp [curBestApprox_def]

/-- Zero right factor `R₀` annihilates `Matrix.curBestApprox`. -/
@[simp, grind =] theorem curBestApprox_zero_right (A : Matrix m n R) (C : Matrix m p R) :
    curBestApprox A C (0 : Matrix s n R) = 0 := by
  simp [curBestApprox_def]

/-- Conjugate transposition intertwines `Matrix.curBestApprox` by swapping and conjugate-transposing
the left and right factors. -/
theorem curBestApprox_conjTranspose (A : Matrix m n R) (C : Matrix m p R) (R₀ : Matrix s n R) :
    (curBestApprox A C R₀)ᴴ = curBestApprox Aᴴ R₀ᴴ Cᴴ := by
  rw [curBestApprox_def, curBestApprox_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_mul, ← pinv_conjTranspose, ← pinv_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- **Two-sided matrix normal equation** for `Matrix.curBestApprox`:
`Cᴴ * (A - curBestApprox A C R₀) * R₀ᴴ = 0`. -/
theorem conjTranspose_mul_sub_curBestApprox_mul_conjTranspose
    (A : Matrix m n R) (C : Matrix m p R) (R₀ : Matrix s n R) :
    Cᴴ * (A - curBestApprox A C R₀) * R₀ᴴ = 0 := by
  have hR : R₀.pinv * R₀ * R₀ᴴ = R₀ᴴ := by
    calc R₀.pinv * R₀ * R₀ᴴ
        = (R₀.pinv * R₀)ᴴ * R₀ᴴ := by rw [(isHermitian_pinv_mul R₀).eq]
      _ = (R₀ * (R₀.pinv * R₀))ᴴ := (conjTranspose_mul R₀ (R₀.pinv * R₀)).symm
      _ = (R₀ * R₀.pinv * R₀)ᴴ := by rw [Matrix.mul_assoc]
      _ = R₀ᴴ := by rw [mul_pinv_mul_self]
  calc Cᴴ * (A - curBestApprox A C R₀) * R₀ᴴ
      = Cᴴ * A * R₀ᴴ - Cᴴ * (C * (C.pinv * A * R₀.pinv) * R₀) * R₀ᴴ := by
          rw [curBestApprox_def, Matrix.mul_sub, Matrix.sub_mul]
    _ = Cᴴ * A * R₀ᴴ - (Cᴴ * C * C.pinv) * A * (R₀.pinv * R₀ * R₀ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = Cᴴ * A * R₀ᴴ - Cᴴ * A * R₀ᴴ := by
          rw [conjTranspose_mul_self_mul_pinv, hR]
    _ = 0 := sub_self _

end StarOrdered

section FrobeniusOptimality

open scoped Matrix.Norms.Frobenius

variable {𝕜 m n p s : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype p] [Fintype s]

/-- **Frobenius orthogonality for best-approximation CUR**: the residual `A - curBestApprox A C R₀`
is orthogonal in the Frobenius inner product to every two-sided product `C * W * R₀`. -/
theorem frobenius_inner_sub_curBestApprox_mul_eq_zero
    (A : Matrix m n 𝕜) (C : Matrix m p 𝕜) (R₀ : Matrix s n 𝕜) (W : Matrix p s 𝕜) :
    ⟪A - curBestApprox A C R₀, C * W * R₀⟫_𝕜 = 0 := by
  have hconj : ⟪C * W * R₀, A - curBestApprox A C R₀⟫_𝕜 = 0 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_mul, conjTranspose_mul]
    calc (R₀ᴴ * (Wᴴ * Cᴴ) * (A - curBestApprox A C R₀)).trace
        = ((Wᴴ * Cᴴ) * (A - curBestApprox A C R₀) * R₀ᴴ).trace := by
            rw [Matrix.mul_assoc R₀ᴴ, trace_mul_comm R₀ᴴ]
      _ = (Wᴴ * (Cᴴ * (A - curBestApprox A C R₀) * R₀ᴴ)).trace := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by
            rw [conjTranspose_mul_sub_curBestApprox_mul_conjTranspose, Matrix.mul_zero, trace_zero]
  rw [← inner_conj_symm, hconj, map_zero]

/-- **Pythagorean Frobenius identity for best-approximation CUR** (Park–Nakatsukasa):
`‖A - C * U * R₀‖_F ^ 2 =`
`‖A - curBestApprox A C R₀‖_F ^ 2 + ‖C * (C⁺ * A * R₀⁺ - U) * R₀‖_F ^ 2`. -/
theorem frobenius_norm_sq_sub_cur_eq_add
    (A : Matrix m n 𝕜) (C : Matrix m p 𝕜) (R₀ : Matrix s n 𝕜) (U : Matrix p s 𝕜) :
    ‖A - C * U * R₀‖ ^ 2 =
      ‖A - curBestApprox A C R₀‖ ^ 2 + ‖C * (C.pinv * A * R₀.pinv - U) * R₀‖ ^ 2 := by
  have hsplit :
      A - C * U * R₀ =
        (A - curBestApprox A C R₀) + C * (C.pinv * A * R₀.pinv - U) * R₀ := by
    rw [curBestApprox_def, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have horth :
      ⟪A - curBestApprox A C R₀, C * (C.pinv * A * R₀.pinv - U) * R₀⟫_𝕜 = 0 :=
    frobenius_inner_sub_curBestApprox_mul_eq_zero A C R₀ (C.pinv * A * R₀.pinv - U)
  rw [hsplit, norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero]

/-- **Global Frobenius optimality of `Matrix.curBestApprox`**: for all `U : Matrix p s 𝕜`,
`‖A - curBestApprox A C R₀‖_F ≤ ‖A - C * U * R₀‖_F`. -/
theorem frobenius_norm_sub_curBestApprox_le
    (A : Matrix m n 𝕜) (C : Matrix m p 𝕜) (R₀ : Matrix s n 𝕜) (U : Matrix p s 𝕜) :
    ‖A - curBestApprox A C R₀‖ ≤ ‖A - C * U * R₀‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_sub_cur_eq_add]
  linarith [sq_nonneg ‖C * (C.pinv * A * R₀.pinv - U) * R₀‖]

end FrobeniusOptimality

end CURBestApprox

/-! ### 3. CUR skeleton interpolation and Schur-complement column residual -/

section CURInterpolation

variable {R m n p q t : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

private lemma submatrix_mul_id_local {R' l m' n' p' q' : Type*} [Semiring R'] [Fintype m']
    (L : Matrix l m' R') (R₀ : Matrix m' n' R') (I : p' → l) (J : q' → n') :
    (L * R₀).submatrix I J = L.submatrix I id * R₀.submatrix id J := by
  ext i j
  simp [Matrix.mul_apply]

/-- **Column skeleton interpolation**: if the intersection submatrix `A.submatrix I J` has full
column rank `Fintype.card q`, then `A.pinvCurApprox I J` agrees with `A` on all columns `J`. -/
theorem submatrix_pinvCurApprox_cols_eq_of_rank [Fintype p] [Fintype q]
    (A : Matrix m n R) (I : p → m) (J : q → n)
    (hrank : (A.submatrix I J).rank = Fintype.card q) :
    (A.pinvCurApprox I J).submatrix id J = A.submatrix id J := by
  classical
  let M : Matrix p q R := A.submatrix I J
  have hM_inj : Function.Injective M.mulVec :=
    (rank_eq_card_iff_mulVec_injective M).mp hrank
  have hM_unit : IsUnit (Mᴴ * M) :=
    (isUnit_conjTranspose_mul_self_iff_mulVec_injective M).mpr hM_inj
  have hM_pinv_mul : M.pinv * M = 1 := by
    rw [pinv_eq_of_mulVec_injective hM_inj, Matrix.mul_assoc,
      nonsing_inv_mul (Mᴴ * M) ((isUnit_iff_isUnit_det _).mp hM_unit)]
  rw [pinvCurApprox_def, submatrix_mul_id_local, submatrix_id_id, Matrix.mul_assoc,
    show (A.submatrix I id).submatrix id J = M by rfl, hM_pinv_mul, Matrix.mul_one]

/-- **Row skeleton interpolation**: if the intersection submatrix `A.submatrix I J` has full row
rank `Fintype.card p`, then `A.pinvCurApprox I J` agrees with `A` on all rows `I`. -/
theorem submatrix_pinvCurApprox_rows_eq_of_rank [Fintype p] [Fintype q]
    (A : Matrix m n R) (I : p → m) (J : q → n)
    (hrank : (A.submatrix I J).rank = Fintype.card p) :
    (A.pinvCurApprox I J).submatrix I id = A.submatrix I id := by
  have hrank' : (Aᴴ.submatrix J I).rank = Fintype.card p := by
    have hconj : Aᴴ.submatrix J I = (A.submatrix I J)ᴴ := by
      ext j i
      simp [conjTranspose_apply]
    rw [hconj, rank_conjTranspose, hrank]
  have hcols := submatrix_pinvCurApprox_cols_eq_of_rank Aᴴ J I hrank'
  have hconj_cols := congrArg conjTranspose hcols
  simpa only [conjTranspose_submatrix, pinvCurApprox_conjTranspose, conjTranspose_conjTranspose]
    using hconj_cols

/-- **Schur-complement column residual formula**: restricting `A - A.pinvCurApprox I J` to columns
`K` yields `A(:, K) - A(:, J) * A(I, J)⁺ * A(I, K)`. -/
theorem sub_pinvCurApprox_submatrix_cols [Fintype p] [Fintype q]
    (A : Matrix m n R) (I : p → m) (J : q → n) (K : t → n) :
    (A - A.pinvCurApprox I J).submatrix id K =
      A.submatrix id K - A.submatrix id J * (A.submatrix I J).pinv * A.submatrix I K := by
  rw [submatrix_sub]
  dsimp only [Pi.sub_apply]
  rw [pinvCurApprox_def, submatrix_mul_id_local, submatrix_id_id]
  rfl

end CURInterpolation

/-! ### 4. Leave-Right-Out (LRO) for Generalized Nyström -/

section LeaveRightOut

section LeaveColDef

variable {R m n s : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [Fintype s]

/-- The **leave-right-out generalized Nyström approximation** obtained by removing column `ℓ` of
`X : Matrix n (Fin r) R` via the subtype embedding `{j : Fin r // j ≠ ℓ} ↪ Fin r`. -/
noncomputable def genNystromLeaveCol {r : ℕ} (A : Matrix m n R) (X : Matrix n (Fin r) R)
    (Y : Matrix m s R) (ℓ : Fin r) : Matrix m n R :=
  genNystromApprox A (X.submatrix id (Function.Embedding.subtype (· ≠ ℓ))) Y

/-- Definitional expansion of `Matrix.genNystromLeaveCol`. -/
theorem genNystromLeaveCol_def {r : ℕ} (A : Matrix m n R) (X : Matrix n (Fin r) R)
    (Y : Matrix m s R) (ℓ : Fin r) :
    genNystromLeaveCol A X Y ℓ =
      genNystromApprox A (X.submatrix id (Function.Embedding.subtype (· ≠ ℓ))) Y := rfl

/-- The leave-right-out generalized Nyström approximation of the zero matrix is zero. -/
@[simp, grind =] theorem genNystromLeaveCol_zero {r : ℕ} (X : Matrix n (Fin r) R)
    (Y : Matrix m s R) (ℓ : Fin r) :
    genNystromLeaveCol (0 : Matrix m n R) X Y ℓ = 0 := by
  simp [genNystromLeaveCol_def]

end LeaveColDef

section LRODefs

variable {𝕜 m n k s : Type*} [RCLike 𝕜]

/-- The **naive Leave-Right-Out (LRO) error estimator** for generalized Nyström:
`√(r⁻¹ * ∑ ℓ, ‖(A - genNystromLeaveCol A X Y ℓ) *ᵥ x_ℓ‖₂ ^ 2)`. -/
noncomputable def naiveLRO [Fintype m] [Fintype n] [Fintype s] {r : ℕ}
    (A : Matrix m n 𝕜) (X : Matrix n (Fin r) 𝕜) (Y : Matrix m s 𝕜) : ℝ :=
  Real.sqrt ((r : ℝ)⁻¹ *
    ∑ ℓ : Fin r, ‖WithLp.toLp 2 ((A - genNystromLeaveCol A X Y ℓ) *ᵥ (fun j ↦ X j ℓ))‖ ^ 2)

/-- Definitional expansion of `Matrix.naiveLRO`. -/
theorem naiveLRO_def [Fintype m] [Fintype n] [Fintype s] {r : ℕ}
    (A : Matrix m n 𝕜) (X : Matrix n (Fin r) 𝕜) (Y : Matrix m s 𝕜) :
    naiveLRO A X Y =
      Real.sqrt ((r : ℝ)⁻¹ * ∑ ℓ : Fin r,
        ‖WithLp.toLp 2 ((A - genNystromLeaveCol A X Y ℓ) *ᵥ (fun j ↦ X j ℓ))‖ ^ 2) := rfl

/-- The naive LRO estimator vanishes on the zero matrix. -/
@[simp, grind =] theorem naiveLRO_zero [Fintype m] [Fintype n] [Fintype s] {r : ℕ}
    (X : Matrix n (Fin r) 𝕜) (Y : Matrix m s 𝕜) :
    naiveLRO (0 : Matrix m n 𝕜) X Y = 0 := by
  simp [naiveLRO_def]

/-- `Matrix.naiveLRO` is always nonnegative. -/
theorem naiveLRO_nonneg [Fintype m] [Fintype n] [Fintype s] {r : ℕ}
    (A : Matrix m n 𝕜) (X : Matrix n (Fin r) 𝕜) (Y : Matrix m s 𝕜) :
    0 ≤ naiveLRO A X Y :=
  Real.sqrt_nonneg _

/-- The **fast Leave-Right-Out (LRO) error formula** evaluated directly from an orthonormal
right factor `R_X : Matrix k (Fin r) 𝕜` of `A * X` and the core matrix `H : Matrix s (Fin r) 𝕜`:
`√(r⁻¹ * ∑ ℓ, ‖R_X *ᵥ ((Hᴴ * H)⁻¹ · ℓ / (Hᴴ * H)⁻¹ ℓ ℓ)‖₂ ^ 2)`. -/
noncomputable def fastLRO [Fintype k] [Fintype s] {r : ℕ}
    (R_X : Matrix k (Fin r) 𝕜) (H : Matrix s (Fin r) 𝕜) : ℝ :=
  Real.sqrt ((r : ℝ)⁻¹ *
    ∑ ℓ : Fin r, ‖WithLp.toLp 2 (R_X *ᵥ (fun j ↦ ((Hᴴ * H)⁻¹) j ℓ / ((Hᴴ * H)⁻¹) ℓ ℓ))‖ ^ 2)

/-- Definitional expansion of `Matrix.fastLRO`. -/
theorem fastLRO_def [Fintype k] [Fintype s] {r : ℕ}
    (R_X : Matrix k (Fin r) 𝕜) (H : Matrix s (Fin r) 𝕜) :
    fastLRO R_X H =
      Real.sqrt ((r : ℝ)⁻¹ * ∑ ℓ : Fin r,
        ‖WithLp.toLp 2 (R_X *ᵥ (fun j ↦ ((Hᴴ * H)⁻¹) j ℓ / ((Hᴴ * H)⁻¹) ℓ ℓ))‖ ^ 2) := rfl

/-- The fast LRO formula vanishes when `R_X = 0`. -/
@[simp, grind =] theorem fastLRO_zero_left [Fintype k] [Fintype s] {r : ℕ}
    (H : Matrix s (Fin r) 𝕜) :
    fastLRO (0 : Matrix k (Fin r) 𝕜) H = 0 := by
  simp [fastLRO_def]

/-- `Matrix.fastLRO` is always nonnegative. -/
theorem fastLRO_nonneg [Fintype k] [Fintype s] {r : ℕ}
    (R_X : Matrix k (Fin r) 𝕜) (H : Matrix s (Fin r) 𝕜) :
    0 ≤ fastLRO R_X H :=
  Real.sqrt_nonneg _

end LRODefs

section LROEquivalence

private lemma sum_fin_split_ne {r : ℕ} {M : Type*} [AddCommMonoid M] (ℓ : Fin r) (f : Fin r → M) :
    ∑ j : Fin r, f j = f ℓ + ∑ j : {j : Fin r // j ≠ ℓ}, f j.val := by
  have h := (Fintype.sum_equiv (Equiv.sumCompl (· = ℓ))
    (fun x ↦ f (Equiv.sumCompl (· = ℓ) x)) f (fun _ ↦ rfl)).symm
  rw [h, Fintype.sum_sum_type]
  congr 1
  exact Fintype.sum_unique (fun x : {j : Fin r // j = ℓ} ↦ f x.val)

private lemma mulVec_split_ne {p : Type*} {r : ℕ} {R : Type*} [CommRing R]
    (B : Matrix p (Fin r) R) (ℓ : Fin r) (u : Fin r → R) (hu : u ℓ = 1) :
    B *ᵥ u = B *ᵥ Pi.single ℓ 1 -
      (B.submatrix id (Function.Embedding.subtype (· ≠ ℓ))) *ᵥ
        (fun j : {j : Fin r // j ≠ ℓ} ↦ -u j.val) := by
  ext i
  simp only [mulVec, dotProduct, Pi.sub_apply, submatrix_apply, id_eq,
    Function.Embedding.subtype_apply, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  rw [sum_fin_split_ne ℓ (fun j ↦ B i j * u j), hu, mul_one]
  congr 1
  rw [Finset.sum_eq_single ℓ]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ ℓ) h

/-- **Strict positivity of diagonal entries of the inverse Gram matrix**: if `H : Matrix s ι 𝕜`
has injective `H.mulVec`, then every diagonal entry `((Hᴴ * H)⁻¹) ℓ ℓ` has strictly positive real
part and is nonzero. -/
theorem pos_re_diag_inv_gram_of_mulVec_injective {𝕜 s ι : Type*} [RCLike 𝕜]
    [Fintype s] [Fintype ι] [DecidableEq ι] {H : Matrix s ι 𝕜}
    (hH : Function.Injective H.mulVec) (ℓ : ι) :
    0 < RCLike.re (((Hᴴ * H)⁻¹) ℓ ℓ) ∧ ((Hᴴ * H)⁻¹) ℓ ℓ ≠ 0 := by
  have hG : (Hᴴ * H).PosDef := posDef_conjTranspose_mul_self_of_mulVec_injective hH
  have hdiag : (0 : 𝕜) < ((Hᴴ * H)⁻¹) ℓ ℓ := hG.inv.diag_pos
  exact ⟨(RCLike.pos_iff.mp hdiag).1, hdiag.ne'⟩

/-- **Equivalence between naive and fast Leave-Right-Out (LRO) error formulas**: if
`H := Yᴴ * A * X` has full column rank (`Function.Injective H.mulVec`) and `A * X = Q_X * R_X`
with `Q_X.IsUnitaryCols`, then `naiveLRO A X Y = fastLRO R_X (Yᴴ * A * X)`. -/
theorem naiveLRO_eq_fastLRO {𝕜 m n k s : Type*} {r : ℕ} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype k] [Fintype s] [DecidableEq k]
    {A : Matrix m n 𝕜} {X : Matrix n (Fin r) 𝕜} {Y : Matrix m s 𝕜}
    {Q_X : Matrix m k 𝕜} {R_X : Matrix k (Fin r) 𝕜}
    (hH : Function.Injective (Yᴴ * A * X).mulVec)
    (hAX : A * X = Q_X * R_X) (hQ : Q_X.IsUnitaryCols) :
    naiveLRO A X Y = fastLRO R_X (Yᴴ * A * X) := by
  let H : Matrix s (Fin r) 𝕜 := Yᴴ * A * X
  let M : Matrix (Fin r) (Fin r) 𝕜 := Hᴴ * H
  have hM_unit : IsUnit M := (isUnit_conjTranspose_mul_self_iff_mulVec_injective H).mpr hH
  have hMM_inv : M * M⁻¹ = 1 := mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM_unit)
  rw [naiveLRO_def, fastLRO_def]
  congr 2
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  let e : {j : Fin r // j ≠ ℓ} ↪ Fin r := Function.Embedding.subtype (· ≠ ℓ)
  let X_ℓ : Matrix n {j : Fin r // j ≠ ℓ} 𝕜 := X.submatrix id e
  let H_ℓ : Matrix s {j : Fin r // j ≠ ℓ} 𝕜 := Yᴴ * A * X_ℓ
  have hH_ℓ_eq : H_ℓ = H.submatrix id e := by
    ext i j'
    simp [H_ℓ, H, X_ℓ, Matrix.mul_apply]
  have hH_ℓ_inj : Function.Injective H_ℓ.mulVec := by
    intro v₁ v₂ hv
    have hv0 : H_ℓ *ᵥ (v₁ - v₂) = 0 := by
      rw [mulVec_sub, hv, sub_self]
    let w : Fin r → 𝕜 := fun j ↦ if hj : j ≠ ℓ then (v₁ - v₂) ⟨j, hj⟩ else 0
    have hw0 : H *ᵥ w = 0 := by
      ext i
      simp only [mulVec, dotProduct, Pi.zero_apply]
      rw [sum_fin_split_ne ℓ (fun j ↦ H i j * w j)]
      have hℓ0 : H i ℓ * w ℓ = 0 := by simp [w]
      rw [hℓ0, zero_add]
      have hsub : (∑ j' : {j : Fin r // j ≠ ℓ}, H i j'.val * w j'.val) = (H_ℓ *ᵥ (v₁ - v₂)) i := by
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        have hj' : j'.val ≠ ℓ := j'.property
        simp [w, hj', hH_ℓ_eq, e]
      rw [hsub, hv0, Pi.zero_apply]
    have hw_zero : w = 0 := hH (by simpa using hw0)
    ext j'
    have hval : w j'.val = 0 := congrFun hw_zero j'.val
    dsimp only [w] at hval
    rw [dite_eq_left j'.property] at hval
    exact sub_eq_zero.mp hval
  have hdiag_ne : (M⁻¹) ℓ ℓ ≠ 0 := (pos_re_diag_inv_gram_of_mulVec_injective hH ℓ).2
  let u : Fin r → 𝕜 := fun j ↦ (M⁻¹) j ℓ / (M⁻¹) ℓ ℓ
  have hu_ℓ : u ℓ = 1 := div_self hdiag_ne
  let c : {j : Fin r // j ≠ ℓ} → 𝕜 := fun j' ↦ -u j'.val
  have hHu : H *ᵥ u = H *ᵥ Pi.single ℓ 1 - H_ℓ *ᵥ c := by
    rw [hH_ℓ_eq]
    exact mulVec_split_ne H ℓ u hu_ℓ
  have hMu : M *ᵥ u = ((M⁻¹) ℓ ℓ)⁻¹ • Pi.single ℓ 1 := by
    ext j
    simp only [mulVec, dotProduct, u, Pi.smul_apply, smul_eq_mul]
    have hsum : (∑ x : Fin r, M j x * ((M⁻¹) x ℓ / (M⁻¹) ℓ ℓ)) =
        (∑ x : Fin r, M j x * (M⁻¹) x ℓ) / (M⁻¹) ℓ ℓ := by
      simp_rw [mul_div_assoc', Finset.sum_div]
    rw [hsum, show (∑ x : Fin r, M j x * (M⁻¹) x ℓ) = (M * M⁻¹) j ℓ from rfl, hMM_inv]
    by_cases hj : j = ℓ
    · subst hj; simp [div_eq_mul_inv]
    · simp [hj]
  have hH_ℓ_Hu : H_ℓᴴ *ᵥ (H *ᵥ u) = 0 := by
    ext j'
    have h1 : (H_ℓᴴ *ᵥ (H *ᵥ u)) j' = (M *ᵥ u) j'.val := by
      simp only [M, ← mulVec_mulVec]
      simp only [mulVec, dotProduct, conjTranspose_apply, hH_ℓ_eq, submatrix_apply, id_eq,
        Function.Embedding.subtype_apply, e]
    rw [h1, hMu, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne j'.property, mul_zero,
        Pi.zero_apply]
  have hnorm_eq : (H_ℓᴴ * H_ℓ) *ᵥ c = H_ℓᴴ *ᵥ (H *ᵥ Pi.single ℓ 1) := by
    rw [hHu, mulVec_sub, sub_eq_zero] at hH_ℓ_Hu
    rw [← mulVec_mulVec]
    exact hH_ℓ_Hu.symm
  have hH_ℓ_unit : IsUnit (H_ℓᴴ * H_ℓ) :=
    (isUnit_conjTranspose_mul_self_iff_mulVec_injective H_ℓ).mpr hH_ℓ_inj
  have hc_eq : c = H_ℓ.pinv *ᵥ (H *ᵥ Pi.single ℓ 1) := by
    rw [pinv_eq_of_mulVec_injective hH_ℓ_inj, ← mulVec_mulVec, ← hnorm_eq, mulVec_mulVec,
      nonsing_inv_mul (H_ℓᴴ * H_ℓ) ((isUnit_iff_isUnit_det _).mp hH_ℓ_unit), one_mulVec]
  have hx_single : X *ᵥ Pi.single ℓ 1 = fun j ↦ X j ℓ := by
    ext j
    simp [mulVec_single]
  have hH_single : H *ᵥ Pi.single ℓ 1 = (Yᴴ * A) *ᵥ (fun j ↦ X j ℓ) := by
    dsimp only [H]
    rw [← hx_single, mulVec_mulVec]
  have hAX_split : (A * X) *ᵥ u = (A * X) *ᵥ Pi.single ℓ 1 - (A * X_ℓ) *ᵥ c := by
    have hsub : (A * X).submatrix id e = A * X_ℓ := by
      ext i j'
      simp [X_ℓ, Matrix.mul_apply]
    have hsplit := mulVec_split_ne (A * X) ℓ u hu_ℓ
    change (A * X) *ᵥ u = (A * X) *ᵥ Pi.single ℓ 1 - ((A * X).submatrix id e) *ᵥ c at hsplit
    rwa [hsub] at hsplit
  have hres_eq : (A - genNystromLeaveCol A X Y ℓ) *ᵥ (fun j ↦ X j ℓ) = (A * X) *ᵥ u := by
    calc (A - genNystromLeaveCol A X Y ℓ) *ᵥ (fun j ↦ X j ℓ)
        = A *ᵥ (fun j ↦ X j ℓ) -
            ((A * X_ℓ) * H_ℓ.pinv * (Yᴴ * A)) *ᵥ (fun j ↦ X j ℓ) := by
            rw [sub_mulVec, genNystromLeaveCol_def, genNystromApprox_def]
      _ = (A * X) *ᵥ Pi.single ℓ 1 -
            (A * X_ℓ) *ᵥ (H_ℓ.pinv *ᵥ ((Yᴴ * A) *ᵥ (fun j ↦ X j ℓ))) := by
            rw [← hx_single]
            simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = (A * X) *ᵥ Pi.single ℓ 1 - (A * X_ℓ) *ᵥ c := by
            rw [← hH_single, ← hc_eq]
      _ = (A * X) *ᵥ u := hAX_split.symm
  rw [hres_eq, hAX, ← mulVec_mulVec]
  have hQ_vec : WithLp.toLp 2 (Q_X *ᵥ (R_X *ᵥ u)) =
      Q_X.toEuclideanLin (WithLp.toLp 2 (R_X *ᵥ u)) := rfl
  rw [hQ_vec, hQ.norm_toEuclideanLin]

end LROEquivalence

end LeaveRightOut

/-! ### 5. Concrete non-vacuity and separation witnesses -/

section Witnesses

/-- **Best-approximation CUR strict-improvement witness on `Fin 2`**: on `A = [[1, 1], [1, 0]]`
with row and column selectors `I = J = ![0]`, `curBestApprox` attains strictly smaller Frobenius
error than `A.pinvCurApprox I J`. -/
theorem exists_curBestApprox_strict_lt_fin_two :
    open scoped Matrix.Norms.Frobenius in
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (I J : Fin 1 → Fin 2),
      ‖A - curBestApprox A (A.submatrix id J) (A.submatrix I id)‖ <
        ‖A - A.pinvCurApprox I J‖ := by
  open scoped Matrix.Norms.Frobenius in
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 0 else 1
  let I : Fin 1 → Fin 2 := fun _ ↦ 0
  let J : Fin 1 → Fin 2 := fun _ ↦ 0
  let C : Matrix (Fin 2) (Fin 1) ℝ := A.submatrix id J
  let R₀ : Matrix (Fin 1) (Fin 2) ℝ := A.submatrix I id
  let U : Matrix (Fin 1) (Fin 1) ℝ := (A.submatrix I J).pinv
  refine ⟨A, I, J, (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  have hcur : A.pinvCurApprox I J = C * U * R₀ := rfl
  rw [hcur, frobenius_norm_sq_sub_cur_eq_add]
  have hC_inj : Function.Injective C.mulVec := fun x y h ↦ by
    have h0 := congrFun h 0
    simp only [C, mulVec, dotProduct, Fintype.sum_unique, submatrix_apply, id_eq, J, A] at h0
    ext i; fin_cases i; simpa using h0
  have hR_inj : Function.Injective R₀.vecMul := fun x y h ↦ by
    have h0 := congrFun h 0
    simp only [R₀, vecMul, dotProduct, Fintype.sum_unique, submatrix_apply, id_eq, I, A] at h0
    ext i; fin_cases i; simpa using h0
  have hCC_inv : (Cᴴ * C)⁻¹ = Matrix.of fun _ _ : Fin 1 ↦ (2⁻¹ : ℝ) := by
    have hCC : Cᴴ * C = Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ) := by
      ext i j; fin_cases i; fin_cases j
      simp [C, A, J, Matrix.mul_apply, Function.swap]
    rw [hCC]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hRR_inv : (R₀ * R₀ᴴ)⁻¹ = Matrix.of fun _ _ : Fin 1 ↦ (2⁻¹ : ℝ) := by
    have hRR : R₀ * R₀ᴴ = Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ) := by
      ext i j; fin_cases i; fin_cases j
      simp [R₀, A, I, Matrix.mul_apply, Function.swap]
    rw [hRR]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hU_eq : U = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [show U = (A.submatrix I J).pinv from rfl, pinv_unique]
    ext i j; fin_cases i; fin_cases j; simp [A, I, J]
  have hCpinv : C.pinv = (Cᴴ * C)⁻¹ * Cᴴ := pinv_eq_of_mulVec_injective hC_inj
  have hRpinv : R₀.pinv = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ := pinv_eq_of_vecMul_injective hR_inj
  have hdiff00 : (C * (C.pinv * A * R₀.pinv - U) * R₀) 0 0 ≠ 0 := by
    rw [hCpinv, hRpinv, hCC_inv, hRR_inv, hU_eq]
    simp [C, R₀, A, I, J, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
    norm_num
  have hpos : 0 < ‖C * (C.pinv * A * R₀.pinv - U) * R₀‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hdiff00 (congrFun (congrFun h0 0) 0))
  linarith

/-- **Concrete non-diagonal verification of `naiveLRO = fastLRO` on `Fin 2`**: on an explicit
non-diagonal `2 × 2` system with non-diagonal sketches `X`, `Y`, unitary factor `Q_X`, and
upper-triangular `R_X`, both `naiveLRO A X Y` and `fastLRO R_X (Yᴴ * A * X)` equal `√(63 / 50)`. -/
theorem naiveLRO_eq_fastLRO_witness_fin_two :
    ∃ (A X Y Q_X R_X : Matrix (Fin 2) (Fin 2) ℝ),
      (Yᴴ * A * X) 0 1 ≠ 0 ∧ A 0 1 ≠ 0 ∧ X 1 0 ≠ 0 ∧ Y 0 1 ≠ 0 ∧
      Function.Injective (Yᴴ * A * X).mulVec ∧
      A * X = Q_X * R_X ∧ Q_X.IsUnitaryCols ∧
      naiveLRO A X Y = fastLRO R_X (Yᴴ * A * X) ∧
      fastLRO R_X (Yᴴ * A * X) = Real.sqrt (63 / 50) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 4 / 5 else -1 / 5) else (if j = 0 then -3 / 5 else 7 / 5)
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 0 else 1
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -1 / 5 else -4 / 5) else (if j = 0 then 7 / 5 else 3 / 5)
  let Q_X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 3 / 5 else -4 / 5) else (if j = 0 then 4 / 5 else 3 / 5)
  let R_X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then 1 else (if j = 0 then 0 else 1)
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 0 else 1)
  have hYAX : Yᴴ * A * X = H := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Y, A, X, H, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> norm_num
  have hH_inj : Function.Injective (Yᴴ * A * X).mulVec := by
    rw [hYAX]
    intro v₁ v₂ hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    simp only [H, mulVec, dotProduct, Fin.sum_univ_two, of_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, one_mul, zero_mul, zero_add] at h0 h1
    exact funext (Fin.forall_fin_two.mpr ⟨by linarith, by linarith⟩)
  have hAX : A * X = Q_X * R_X := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, X, Q_X, R_X, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hQ : Q_X.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q_X, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> norm_num
  have hlro := naiveLRO_eq_fastLRO hH_inj hAX hQ
  have hHH_inv : (Hᴴ * H)⁻¹ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 5 else -2) else (if j = 0 then -2 else 1) := by
    have hHH : Hᴴ * H = Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 2 else 5) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [H, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num
    rw [hHH]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hfast : fastLRO R_X (Yᴴ * A * X) = Real.sqrt (63 / 50) := by
    rw [fastLRO_def, hYAX, hHH_inv, Fin.sum_univ_two]
    let M_inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 5 else -2) else (if j = 0 then -2 else 1)
    have hnorm0 :
        ‖WithLp.toLp 2 (R_X *ᵥ fun j ↦ M_inv j 0 / M_inv 0 0)‖ ^ 2 = (13 / 25 : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [R_X, M_inv, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    have hnorm1 :
        ‖WithLp.toLp 2 (R_X *ᵥ fun j ↦ M_inv j 1 / M_inv 1 1)‖ ^ 2 = (2 : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [R_X, M_inv, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    change Real.sqrt ((2 : ℝ)⁻¹ *
      (‖WithLp.toLp 2 (R_X *ᵥ fun j ↦ M_inv j 0 / M_inv 0 0)‖ ^ 2 +
        ‖WithLp.toLp 2 (R_X *ᵥ fun j ↦ M_inv j 1 / M_inv 1 1)‖ ^ 2)) = Real.sqrt (63 / 50)
    rw [hnorm0, hnorm1]
    norm_num
  refine ⟨A, X, Y, Q_X, R_X, ?_, ?_, ?_, ?_, hH_inj, hAX, hQ, hlro, hfast⟩
  · rw [hYAX]; simp [H]
  · simp [A]
  · simp [X]
  · simp [Y]

/-- **Failure witness for CUR LRO on a `4 × 4` block-diagonal matrix**: taking
`A = diag(I_2, 11 I_2)` with CUR selecting the top-left `2 × 2` block
(`I = J = Fin.castLE (by decide)`), we have `H = Yᴴ * A * X = I_2` and `naiveLRO A X Y = 1`,
whereas the true Frobenius approximation error satisfies `10 < ‖A - A.pinvCurApprox I J‖_F`. -/
theorem exists_curLRO_underestimate_witness_fin_four :
    open scoped Matrix.Norms.Frobenius in
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (I J : Fin 2 → Fin 4),
      let X : Matrix (Fin 4) (Fin 2) ℝ := (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix id J
      let Y : Matrix (Fin 4) (Fin 2) ℝ := (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix id I
      Function.Injective I ∧ Function.Injective J ∧
        (∀ i j : Fin 4, ((i : ℕ) < 2 ↔ 2 ≤ (j : ℕ)) → A i j = 0) ∧
        Yᴴ * A * X = 1 ∧
        naiveLRO A X Y = 1 ∧
        10 < ‖A - A.pinvCurApprox I J‖ := by
  open scoped Matrix.Norms.Frobenius in
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal fun i : Fin 4 ↦
    if (i : ℕ) < 2 then 1 else 11
  let I : Fin 2 → Fin 4 := Fin.castLE (by decide : 2 ≤ 4)
  let J : Fin 2 → Fin 4 := Fin.castLE (by decide : 2 ≤ 4)
  let X : Matrix (Fin 4) (Fin 2) ℝ := (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix id J
  let Y : Matrix (Fin 4) (Fin 2) ℝ := (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix id I
  let Q_X : Matrix (Fin 4) (Fin 2) ℝ := X
  let R_X : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hI_inj : Function.Injective I := Fin.castLE_injective _
  have hJ_inj : Function.Injective J := Fin.castLE_injective _
  have hblk : ∀ i j : Fin 4, ((i : ℕ) < 2 ↔ 2 ≤ (j : ℕ)) → A i j = 0 := by
    intro i j hij
    have hne : i ≠ j := by intro heq; subst heq; omega
    simp [A, hne]
  have hAX : A * X = Q_X * R_X := by
    rw [Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, X, Q_X, J, Matrix.mul_apply, Matrix.one_apply, diagonal_apply]
  have hQ : Q_X.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q_X, X, J, Matrix.mul_apply, Matrix.one_apply]
  have hYAX : Yᴴ * A * X = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Y, A, X, I, J, Matrix.mul_apply, Matrix.one_apply, diagonal_apply]
  have hH_inj : Function.Injective (Yᴴ * A * X).mulVec := by
    rw [hYAX]
    intro v₁ v₂ hv
    simpa using hv
  have hlro : naiveLRO A X Y = 1 := by
    rw [naiveLRO_eq_fastLRO hH_inj hAX hQ, fastLRO_def, hYAX]
    simp only [conjTranspose_one, Matrix.mul_one, inv_one, one_apply_eq, Matrix.one_apply, R_X,
      one_mulVec, div_one]
    have hsum : (∑ ℓ : Fin 2, ‖WithLp.toLp 2 (fun j : Fin 2 ↦ if j = ℓ then (1 : ℝ) else 0)‖ ^ 2) =
        (2 : ℝ) := by
      rw [Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num
    rw [hsum]
    norm_num
  have herr : 10 < ‖A - A.pinvCurApprox I J‖ := by
    have hAIJ : A.submatrix I J = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, I, J]
    have hcur : A.pinvCurApprox I J =
        Matrix.diagonal fun i : Fin 4 ↦ if (i : ℕ) < 2 then (1 : ℝ) else 0 := by
      rw [pinvCurApprox_def, hAIJ, pinv_one, Matrix.mul_one]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, I, J, Matrix.mul_apply, diagonal_apply, Fin.sum_univ_two]
    have hsub : A - A.pinvCurApprox I J =
        Matrix.diagonal fun i : Fin 4 ↦ if (i : ℕ) < 2 then (0 : ℝ) else 11 := by
      rw [hcur]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A]
    have hsq : (10 : ℝ) ^ 2 < ‖A - A.pinvCurApprox I J‖ ^ 2 := by
      rw [hsub, frobenius_norm_def, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp_rw [Real.rpow_two]
      rw [Fin.sum_univ_four]
      simp [diagonal_apply]
      norm_num
    exact (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq)
  exact ⟨A, I, J, hI_inj, hJ_inj, hblk, hYAX, hlro, herr⟩

end Witnesses

end Matrix
