module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix Cross Approximation, Nyström Approximation, and Khatri–Rao Products

This module develops three matrix-factorization primitives inside `namespace Matrix`:
1. **Skeleton / CUR approximation** (`Matrix.pinvCurApprox`), its intersection interpolation
   property, its exact recovery theorem when the sampled submatrix preserves rank
   (`Matrix.pinvCurApprox_eq_self_of_isInnerInverse`, `Matrix.pinvCurApprox_eq_self_of_rank_eq`),
   and the rank-one cross-approximation identity (`Matrix.vecMulVec_apply_eq_div`,
   `Matrix.pinvCurApprox_rankOne`).
2. **Symmetric / Hermitian Nyström approximation** (`Matrix.nystromApprox`), Hermitian preservation
   (`Matrix.nystromApprox_isHermitian`), real transpose specialization, and exact rank-preserving
   recovery (`Matrix.nystromApprox_eq_self_of_rank_eq`).
3. **Column-wise and iterated Khatri–Rao products** (`Matrix.khatriRao`, `Matrix.piKhatriRao`),
   their Kronecker mixed-product law (`Matrix.kronecker_mul_khatriRao`), and their Gram–Hadamard
   product identities (`Matrix.transpose_khatriRao_mul_khatriRao`,
   `Matrix.transpose_piKhatriRao_mul_piKhatriRao`).

## Main declarations

- `Matrix.pinvCurApprox`, `Matrix.submatrix_pinvCurApprox_self`,
  `Matrix.pinvCurApprox_conjTranspose`, `Matrix.pinvCurApprox_eq_self_of_isInnerInverse`,
  `Matrix.pinvCurApprox_eq_self_of_rank_eq`, `Matrix.vecMulVec_apply_eq_div`,
  `Matrix.pinvCurApprox_rankOne`.
- `Matrix.nystromApprox`, `Matrix.IsHermitian.nystromApprox_eq_pinvCurApprox`,
  `Matrix.nystromApprox_isHermitian`, `Matrix.nystromApprox_eq_transpose`,
  `Matrix.nystromApprox_eq_self_of_rank_eq`.
- `Matrix.khatriRao`, `Matrix.transpose_khatriRao_mul_khatriRao_of`,
  `Matrix.transpose_khatriRao_mul_khatriRao`, `Matrix.conjTranspose_khatriRao_mul_khatriRao`,
  `Matrix.kronecker_mul_khatriRao`, `Matrix.piKhatriRao`,
  `Matrix.transpose_piKhatriRao_mul_piKhatriRao_of`,
  `Matrix.transpose_piKhatriRao_mul_piKhatriRao`,
  `Matrix.conjTranspose_piKhatriRao_mul_piKhatriRao`.
- `Matrix.pinvCurApprox_rankOne_fin_two`, `Matrix.nystromApprox_rankOne_fin_two`,
  `Matrix.pinvCurApprox_one_fin_two_ne`, `Matrix.nystromApprox_one_fin_two_ne`.

## References

* Kaizhao Sun, X. Andy Sun, *A two-level distributed algorithm for nonconvex constrained
  optimization*, arXiv:1902.07654 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open scoped Kronecker

/-! ### 1. Matrix CUR / skeleton approximation -/

section CUR

private lemma mul_left_cancel_of_mulVec_injective {R l m n : Type*} [Semiring R]
    [Fintype m] {L : Matrix l m R} (hL : Function.Injective L.mulVec)
    {X Y : Matrix m n R} (h : L * X = L * Y) : X = Y := by
  ext i j
  have hcol : X.col j = Y.col j := hL <| funext fun a ↦ by
    have ha := congr_fun (congr_fun h a) j
    simpa [Matrix.mul_apply, mulVec, dotProduct, col_apply] using ha
  exact congr_fun hcol i

private lemma mul_right_cancel_of_vecMul_injective {R l m n : Type*} [Semiring R]
    [Fintype m] {R₀ : Matrix m n R} (hR : Function.Injective R₀.vecMul)
    {X Y : Matrix l m R} (h : X * R₀ = Y * R₀) : X = Y := by
  ext i j
  have hrow : X.row i = Y.row i := hR <| funext fun b ↦ by
    have hb := congr_fun (congr_fun h i) b
    simpa [Matrix.mul_apply, vecMul, dotProduct, row_apply] using hb
  exact congr_fun hrow j

private lemma submatrix_mul_id {R l m n p q : Type*} [Semiring R] [Fintype m]
    (L : Matrix l m R) (R₀ : Matrix m n R) (I : p → l) (J : q → n) :
    (L * R₀).submatrix I J = L.submatrix I id * R₀.submatrix id J := by
  ext i j
  simp [Matrix.mul_apply]

/-- **Exact skeleton / CUR recovery for any inner `{1}`-inverse.** Over any field `K`, if
`(A.submatrix I J).rank = A.rank` and `G` is an inner `{1}`-inverse of `A.submatrix I J`, then
`(A.submatrix id J) * G * (A.submatrix I id) = A`. -/
theorem pinvCurApprox_eq_self_of_isInnerInverse {K m n p q : Type*} [Field K]
    [Finite n] [Fintype p] [Fintype q]
    (A : Matrix m n K) (I : p → m) (J : q → n) (G : Matrix q p K)
    (hG : IsInnerInverse (A.submatrix I J) G)
    (hrank : (A.submatrix I J).rank = A.rank) :
    A.submatrix id J * G * A.submatrix I id = A := by
  obtain ⟨L, R₀, hA⟩ := A.exists_eq_mul_fin_rank
  let LI : Matrix p (Fin A.rank) K := L.submatrix I id
  let RJ : Matrix (Fin A.rank) q K := R₀.submatrix id J
  have hAIJ : A.submatrix I J = LI * RJ :=
    (congrArg (·.submatrix I J) hA).trans (submatrix_mul_id L R₀ I J)
  have hcard : (A.submatrix I J).rank = Fintype.card (Fin A.rank) := by
    rw [hrank, Fintype.card_fin]
  have hLI_rank : LI.rank = Fintype.card (Fin A.rank) := rank_left_factor_eq hcard hAIJ
  have hRJ_rank : RJ.rank = Fintype.card (Fin A.rank) := by
    refine le_antisymm RJ.rank_le_card_height ?_
    calc Fintype.card (Fin A.rank) = (A.submatrix I J).rank := hcard.symm
      _ = (LI * RJ).rank := congrArg Matrix.rank hAIJ
      _ ≤ RJ.rank := rank_mul_le_right LI RJ
  have hLI_inj : Function.Injective LI.mulVec :=
    (rank_eq_card_iff_mulVec_injective LI).mp hLI_rank
  have hRJ_inj : Function.Injective RJ.vecMul :=
    (rank_eq_card_iff_vecMul_injective RJ).mp hRJ_rank
  have hinner : LI * (RJ * G * LI) * RJ = LI * (1 : Matrix (Fin A.rank) (Fin A.rank) K) * RJ := by
    calc LI * (RJ * G * LI) * RJ
        = (LI * RJ) * G * (LI * RJ) := by simp only [Matrix.mul_assoc]
      _ = LI * RJ := hAIJ ▸ hG.mul_mul_eq_self
      _ = LI * (1 : Matrix (Fin A.rank) (Fin A.rank) K) * RJ := by rw [Matrix.mul_one]
  have hmid : RJ * G * LI = (1 : Matrix (Fin A.rank) (Fin A.rank) K) :=
    mul_left_cancel_of_mulVec_injective hLI_inj
      (mul_right_cancel_of_vecMul_injective hRJ_inj (by simpa [Matrix.mul_assoc] using hinner))
  have hAJ : A.submatrix id J = L * RJ :=
    (congrArg (·.submatrix id J) hA).trans
      (by simpa only [submatrix_id_id] using submatrix_mul_id L R₀ id J)
  have hAI : A.submatrix I id = LI * R₀ :=
    (congrArg (·.submatrix I id) hA).trans
      (by simpa only [submatrix_id_id] using submatrix_mul_id L R₀ I id)
  calc A.submatrix id J * G * A.submatrix I id
      = (L * RJ) * G * (LI * R₀) := by rw [hAJ, hAI]
    _ = L * (RJ * G * LI) * R₀ := by simp only [Matrix.mul_assoc]
    _ = L * (1 : Matrix (Fin A.rank) (Fin A.rank) K) * R₀ := by rw [hmid]
    _ = A := by rw [Matrix.mul_one, ← hA]

section StarOrderedField

variable {R m n p q : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

/-- The **CUR / skeleton approximation** `A(:, J) * A(I, J)⁺ * A(I, :)` of a matrix
`A : Matrix m n R` with row selector `I : p → m` and column selector `J : q → n`. -/
noncomputable def pinvCurApprox [Fintype p] [Fintype q]
    (A : Matrix m n R) (I : p → m) (J : q → n) : Matrix m n R :=
  A.submatrix id J * (A.submatrix I J).pinv * A.submatrix I id

/-- Definitional expansion of `Matrix.pinvCurApprox`. -/
theorem pinvCurApprox_def [Fintype p] [Fintype q]
    (A : Matrix m n R) (I : p → m) (J : q → n) :
    A.pinvCurApprox I J = A.submatrix id J * (A.submatrix I J).pinv * A.submatrix I id := rfl

/-- The CUR approximation of the zero matrix is zero. -/
@[simp, grind =] theorem pinvCurApprox_zero [Fintype p] [Fintype q] (I : p → m) (J : q → n) :
    (0 : Matrix m n R).pinvCurApprox I J = 0 := by
  simp [pinvCurApprox_def]

/-- **Intersection interpolation**: `A.pinvCurApprox I J` always agrees with `A` on the sampled
submatrix `I × J`. -/
@[simp] theorem submatrix_pinvCurApprox_self [Fintype p] [Fintype q]
    (A : Matrix m n R) (I : p → m) (J : q → n) :
    (A.pinvCurApprox I J).submatrix I J = A.submatrix I J := by
  rw [pinvCurApprox_def, submatrix_mul_id, submatrix_mul_id]
  simp only [submatrix_submatrix, Function.comp_id, Function.id_comp, submatrix_id_id,
    mul_pinv_mul_self]

/-- Conjugate transposition intertwines `Matrix.pinvCurApprox` by swapping row and column
selectors. -/
theorem pinvCurApprox_conjTranspose [Fintype p] [Fintype q]
    (A : Matrix m n R) (I : p → m) (J : q → n) :
    (A.pinvCurApprox I J)ᴴ = Aᴴ.pinvCurApprox J I := by
  rw [pinvCurApprox_def, pinvCurApprox_def, conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc,
    ← pinv_conjTranspose]
  rfl

/-- **Exact CUR recovery theorem.** Over a star-ordered field `R` (such as `ℚ`, `ℝ`, or `ℂ`), if
the sampled submatrix `A.submatrix I J` has the same rank as `A`, then `A.pinvCurApprox I J = A`. -/
theorem pinvCurApprox_eq_self_of_rank_eq [Finite n] [Fintype p] [Fintype q]
    (A : Matrix m n R) (I : p → m) (J : q → n)
    (hrank : (A.submatrix I J).rank = A.rank) :
    A.pinvCurApprox I J = A :=
  pinvCurApprox_eq_self_of_isInnerInverse A I J (A.submatrix I J).pinv
    (isMoorePenroseInverse_pinv (A.submatrix I J)).isInnerInverse hrank

/-- The Moore–Penrose pseudoinverse of a `1 × 1` matrix (indexed by `Unique` types) is the
entrywise inverse matrix (with `0⁻¹ = 0`). -/
theorem pinv_unique [Fintype p] [Fintype q] [Unique p] [Unique q] (M : Matrix p q R) :
    M.pinv = Matrix.of fun _ _ ↦ (M default default)⁻¹ := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  let G : Matrix q p R := Matrix.of fun _ _ ↦ (M default default)⁻¹
  change IsMoorePenroseInverse M G
  by_cases h : M default default = 0
  · have hM : M = 0 := by
      ext a b
      rw [Subsingleton.elim a default, Subsingleton.elim b default, h]
      rfl
    have hG : G = 0 := by
      ext a b
      simp [G, h]
    rw [hM, hG]
    exact isMoorePenroseInverse_zero
  · have hMG : M * G = 1 := by
      ext a b
      rw [Subsingleton.elim a default, Subsingleton.elim b default]
      simp [G, Matrix.mul_apply, mul_inv_cancel₀ h]
    have hGM : G * M = 1 := by
      ext a b
      rw [Subsingleton.elim a default, Subsingleton.elim b default]
      simp [G, Matrix.mul_apply, inv_mul_cancel₀ h]
    rw [isMoorePenroseInverse_iff, hMG, hGM, Matrix.one_mul, Matrix.one_mul]
    exact ⟨rfl, rfl, isHermitian_one, isHermitian_one⟩

/-- Entrywise evaluation of `Matrix.pinvCurApprox` for singleton selectors
`[Unique p] [Unique q]`. -/
theorem pinvCurApprox_unique_apply [Fintype p] [Fintype q] [Unique p] [Unique q]
    (A : Matrix m n R) (I : p → m) (J : q → n) (i : m) (j : n) :
    A.pinvCurApprox I J i j = A i (J default) * A (I default) j / A (I default) (J default) := by
  rw [pinvCurApprox_def, pinv_unique]
  simp only [Matrix.mul_apply, Fintype.sum_unique, submatrix_apply, id_eq, of_apply, div_eq_mul_inv]
  ring

/-- **Rank-one cross-approximation entry identity.** Over any field `K`, if `A = vecMulVec u v`
and `A i₀ j₀ ≠ 0`, then `A i j = A i j₀ * A i₀ j / A i₀ j₀` for all `i, j`. -/
theorem vecMulVec_apply_eq_div {K : Type*} [Field K] {u : m → K} {v : n → K}
    {A : Matrix m n K} (hA : A = vecMulVec u v) {i₀ : m} {j₀ : n} (h : A i₀ j₀ ≠ 0)
    (i : m) (j : n) :
    A i j = A i j₀ * A i₀ j / A i₀ j₀ := by
  subst hA
  simp only [vecMulVec_apply] at h ⊢
  have hu : u i₀ ≠ 0 := left_ne_zero_of_mul h
  have hv : v j₀ ≠ 0 := right_ne_zero_of_mul h
  field_simp [hu, hv]

/-- **Rank-one CUR recovery.** Over a star-ordered field `R`, if `A = vecMulVec u v` and the
pivot entry `A (I default) (J default)` is nonzero for singleton selectors `I : p → m` and
`J : q → n` (`[Unique p] [Unique q]`), then `A.pinvCurApprox I J = A`. -/
theorem pinvCurApprox_rankOne [Fintype p] [Fintype q] [Unique p] [Unique q] {u : m → R} {v : n → R}
    {A : Matrix m n R} (hA : A = vecMulVec u v) (I : p → m) (J : q → n)
    (hpivot : A (I default) (J default) ≠ 0) :
    A.pinvCurApprox I J = A := by
  ext i j
  rw [pinvCurApprox_unique_apply]
  exact (vecMulVec_apply_eq_div hA hpivot i j).symm

end StarOrderedField

end CUR

/-! ### 2. Symmetric and Hermitian Nyström approximation -/

section Nystrom

variable {R m q : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

/-- The **Nyström approximation** `M(:, J) * M(J, J)⁺ * M(:, J)ᴴ` of a square matrix
`M : Matrix m m R` with landmark selector `J : q → m`. -/
noncomputable def nystromApprox [Fintype q] (M : Matrix m m R) (J : q → m) : Matrix m m R :=
  M.submatrix id J * (M.submatrix J J).pinv * (M.submatrix id J)ᴴ

/-- Definitional expansion of `Matrix.nystromApprox`. -/
theorem nystromApprox_def [Fintype q] (M : Matrix m m R) (J : q → m) :
    M.nystromApprox J = M.submatrix id J * (M.submatrix J J).pinv * (M.submatrix id J)ᴴ := rfl

/-- The Nyström approximation of the zero matrix is zero. -/
@[simp, grind =] theorem nystromApprox_zero [Fintype q] (J : q → m) :
    (0 : Matrix m m R).nystromApprox J = 0 := by
  simp [nystromApprox_def]

/-- Over a star-ordered field with trivial involution (such as `ℝ` or `ℚ`), `Matrix.nystromApprox`
takes the transpose form `M(:, J) * M(J, J)⁺ * M(:, J)ᵀ`. -/
theorem nystromApprox_eq_transpose [TrivialStar R] [Fintype q] (M : Matrix m m R) (J : q → m) :
    M.nystromApprox J = M.submatrix id J * (M.submatrix J J).pinv * (M.submatrix id J)ᵀ := by
  rw [nystromApprox_def, conjTranspose_eq_transpose_of_trivial]

/-- For a Hermitian matrix `M`, the Nyström approximation `M.nystromApprox J` coincides with the
symmetric CUR approximation `M.pinvCurApprox J J`. -/
theorem IsHermitian.nystromApprox_eq_pinvCurApprox [Fintype q] {M : Matrix m m R}
    (hM : M.IsHermitian) (J : q → m) : M.nystromApprox J = M.pinvCurApprox J J := by
  rw [nystromApprox_def, pinvCurApprox_def]
  congr 1
  ext a b
  simpa [conjTranspose_apply] using hM.apply (J a) b

/-- The Nyström approximation of a Hermitian matrix is Hermitian. -/
theorem nystromApprox_isHermitian [Fintype q] {M : Matrix m m R} (hM : M.IsHermitian)
    (J : q → m) : (M.nystromApprox J).IsHermitian := by
  have hsub : (M.submatrix J J).IsHermitian := hM.submatrix J
  have hpinv : (M.submatrix J J).pinv.IsHermitian := by
    rw [IsHermitian, ← pinv_conjTranspose, hsub.eq]
  rw [nystromApprox_def]
  exact isHermitian_mul_mul_conjTranspose (M.submatrix id J) hpinv

/-- **Exact Nyström recovery.** If `M` is Hermitian and `(M.submatrix J J).rank = M.rank`, then
`M.nystromApprox J = M`. -/
theorem nystromApprox_eq_self_of_rank_eq [Finite m] [Fintype q] {M : Matrix m m R}
    (hM : M.IsHermitian) (J : q → m) (hrank : (M.submatrix J J).rank = M.rank) :
    M.nystromApprox J = M := by
  rw [hM.nystromApprox_eq_pinvCurApprox]
  exact pinvCurApprox_eq_self_of_rank_eq M J J hrank

end Nystrom

/-! ### 3. Column-wise and iterated Khatri–Rao products -/

section KhatriRao

/-- The **column-wise Khatri–Rao product** `A ⊙ B : Matrix (m × n) k R` of two matrices
`A : Matrix m k R` and `B : Matrix n k R` sharing the column index type `k`, defined entrywise by
`(A.khatriRao B) (i, j) c = A i c * B j c`. -/
def khatriRao {m n k R : Type*} [Mul R] (A : Matrix m k R) (B : Matrix n k R) :
    Matrix (m × n) k R :=
  Matrix.of fun p c ↦ A p.1 c * B p.2 c

/-- Definitional expansion of `Matrix.khatriRao`. -/
theorem khatriRao_def {m n k R : Type*} [Mul R] (A : Matrix m k R) (B : Matrix n k R) :
    A.khatriRao B = Matrix.of fun p c ↦ A p.1 c * B p.2 c := rfl

/-- Entrywise evaluation of `Matrix.khatriRao`. -/
@[simp, grind =] theorem khatriRao_apply {m n k R : Type*} [Mul R]
    (A : Matrix m k R) (B : Matrix n k R) (p : m × n) (c : k) :
    A.khatriRao B p c = A p.1 c * B p.2 c := rfl

/-- Zero on the left annihilates `Matrix.khatriRao`. -/
@[simp, grind =] theorem khatriRao_zero_left {m n k R : Type*} [MulZeroClass R]
    (B : Matrix n k R) : (0 : Matrix m k R).khatriRao B = 0 := by
  ext p c; simp

/-- Zero on the right annihilates `Matrix.khatriRao`. -/
@[simp, grind =] theorem khatriRao_zero_right {m n k R : Type*} [MulZeroClass R]
    (A : Matrix m k R) : A.khatriRao (0 : Matrix n k R) = 0 := by
  ext p c; simp

/-- Left additivity of `Matrix.khatriRao`. -/
theorem khatriRao_add_left {m n k R : Type*} [Distrib R]
    (A₁ A₂ : Matrix m k R) (B : Matrix n k R) :
    (A₁ + A₂).khatriRao B = A₁.khatriRao B + A₂.khatriRao B := by
  ext p c; simp [add_mul]

/-- Right additivity of `Matrix.khatriRao`. -/
theorem khatriRao_add_right {m n k R : Type*} [Distrib R]
    (A : Matrix m k R) (B₁ B₂ : Matrix n k R) :
    A.khatriRao (B₁ + B₂) = A.khatriRao B₁ + A.khatriRao B₂ := by
  ext p c; simp [mul_add]

/-- Left scalar homogeneity of `Matrix.khatriRao`. -/
theorem khatriRao_smul_left {m n k R S : Type*} [Mul R] [SMul S R] [IsScalarTower S R R]
    (s : S) (A : Matrix m k R) (B : Matrix n k R) :
    (s • A).khatriRao B = s • (A.khatriRao B) := by
  ext p c; simp [smul_mul_assoc]

/-- Right scalar homogeneity of `Matrix.khatriRao`. -/
theorem khatriRao_smul_right {m n k R S : Type*} [Mul R] [SMul S R] [SMulCommClass S R R]
    (s : S) (A : Matrix m k R) (B : Matrix n k R) :
    A.khatriRao (s • B) = s • (A.khatriRao B) := by
  ext p c; simp [mul_smul_comm]

/-- **Bilinear Gram–Hadamard identity for `Matrix.khatriRao`**: over a commutative semiring `R`,
`(A₁ ⊙ B₁)ᵀ * (A₂ ⊙ B₂)` equals the Hadamard (entrywise) product of `A₁ᵀ * A₂` and `B₁ᵀ * B₂`. -/
theorem transpose_khatriRao_mul_khatriRao_of {m n k l R : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] (A₁ : Matrix m k R) (B₁ : Matrix n k R)
    (A₂ : Matrix m l R) (B₂ : Matrix n l R) :
    (A₁.khatriRao B₁)ᵀ * (A₂.khatriRao B₂) =
      Matrix.of fun i j ↦ (A₁ᵀ * A₂) i j * (B₁ᵀ * B₂) i j := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, khatriRao_apply, of_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- **Gram–Hadamard identity for `Matrix.khatriRao`**: over a commutative semiring `R`,
`(A ⊙ B)ᵀ * (A ⊙ B)` equals the Hadamard product `(Aᵀ * A) * (Bᵀ * B)` entrywise. -/
theorem transpose_khatriRao_mul_khatriRao {m n k R : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] (A : Matrix m k R) (B : Matrix n k R) :
    (A.khatriRao B)ᵀ * (A.khatriRao B) =
      Matrix.of fun i j ↦ (Aᵀ * A) i j * (Bᵀ * B) i j :=
  transpose_khatriRao_mul_khatriRao_of A B A B

/-- **Hermitian Gram–Hadamard identity for `Matrix.khatriRao`**: over a commutative star-semiring
`R`, `(A ⊙ B)ᴴ * (A ⊙ B)` equals the Hadamard product of `Aᴴ * A` and `Bᴴ * B`. -/
theorem conjTranspose_khatriRao_mul_khatriRao {m n k R : Type*} [CommSemiring R] [StarRing R]
    [Fintype m] [Fintype n] (A : Matrix m k R) (B : Matrix n k R) :
    (A.khatriRao B)ᴴ * (A.khatriRao B) =
      Matrix.of fun i j ↦ (Aᴴ * A) i j * (Bᴴ * B) i j := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, khatriRao_apply, of_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum, star_mul']
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- **Kronecker–Khatri–Rao mixed-product law**: over a commutative semiring `R`,
`(A ⊗ₖ B) * (C ⊙ D) = (A * C) ⊙ (B * D)`. -/
theorem kronecker_mul_khatriRao {l m n p k R : Type*} [CommSemiring R]
    [Fintype m] [Fintype p] (A : Matrix l m R) (B : Matrix n p R)
    (C : Matrix m k R) (D : Matrix p k R) :
    (A ⊗ₖ B) * (C.khatriRao D) = (A * C).khatriRao (B * D) := by
  ext ⟨i, j⟩ c
  simp only [Matrix.mul_apply, kroneckerMap_apply, khatriRao_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- The **iterated column-wise Khatri–Rao product** of a finite family of matrices
`F : (j : ι) → Matrix (α j) k R` sharing column index type `k`, defined entrywise by
`piKhatriRao F idx c = ∏ j, F j (idx j) c`. -/
def piKhatriRao {ι : Type*} [Fintype ι] {α : ι → Type*} {k R : Type*} [CommMonoid R]
    (F : (j : ι) → Matrix (α j) k R) : Matrix ((j : ι) → α j) k R :=
  Matrix.of fun idx c ↦ ∏ j, F j (idx j) c

/-- Definitional expansion of `Matrix.piKhatriRao`. -/
theorem piKhatriRao_def {ι : Type*} [Fintype ι] {α : ι → Type*} {k R : Type*} [CommMonoid R]
    (F : (j : ι) → Matrix (α j) k R) :
    piKhatriRao F = Matrix.of fun idx c ↦ ∏ j, F j (idx j) c := rfl

/-- Entrywise evaluation of `Matrix.piKhatriRao`. -/
@[simp, grind =] theorem piKhatriRao_apply {ι : Type*} [Fintype ι] {α : ι → Type*} {k R : Type*}
    [CommMonoid R] (F : (j : ι) → Matrix (α j) k R) (idx : (j : ι) → α j) (c : k) :
    piKhatriRao F idx c = ∏ j, F j (idx j) c := rfl

/-- **Bilinear Gram–Hadamard product identity for `Matrix.piKhatriRao`**: over a commutative
semiring `R`, `(piKhatriRao F)ᵀ * (piKhatriRao G)` has `(i, j)`-entry
`∏ t, ((F t)ᵀ * G t) i j`. -/
theorem transpose_piKhatriRao_mul_piKhatriRao_of {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ t, Fintype (α t)] {k l R : Type*} [CommSemiring R]
    (F : (t : ι) → Matrix (α t) k R) (G : (t : ι) → Matrix (α t) l R) :
    (piKhatriRao F)ᵀ * (piKhatriRao G) =
      Matrix.of fun i j ↦ ∏ t, ((F t)ᵀ * G t) i j := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, piKhatriRao_apply, of_apply]
  have hprod : (∏ t : ι, ∑ a : α t, F t a i * G t a j) =
      ∑ idx : (t : ι) → α t, ∏ t : ι, F t (idx t) i * G t (idx t) j :=
    Fintype.prod_sum (fun t a ↦ F t a i * G t a j)
  rw [hprod]
  exact Finset.sum_congr rfl fun idx _ ↦ Finset.prod_mul_distrib.symm

/-- **Gram–Hadamard product identity for `Matrix.piKhatriRao`**: over a commutative semiring `R`,
`(piKhatriRao F)ᵀ * (piKhatriRao F)` has `(i, j)`-entry `∏ t, ((F t)ᵀ * F t) i j`. -/
theorem transpose_piKhatriRao_mul_piKhatriRao {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ t, Fintype (α t)] {k R : Type*} [CommSemiring R]
    (F : (t : ι) → Matrix (α t) k R) :
    (piKhatriRao F)ᵀ * (piKhatriRao F) =
      Matrix.of fun i j ↦ ∏ t, ((F t)ᵀ * F t) i j :=
  transpose_piKhatriRao_mul_piKhatriRao_of F F

/-- **Hermitian Gram–Hadamard product identity for `Matrix.piKhatriRao`**: over a commutative
star-semiring `R`, `(piKhatriRao F)ᴴ * (piKhatriRao F)` has `(i, j)`-entry
`∏ t, ((F t)ᴴ * F t) i j`. -/
theorem conjTranspose_piKhatriRao_mul_piKhatriRao {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ t, Fintype (α t)] {k R : Type*} [CommSemiring R] [StarRing R]
    (F : (t : ι) → Matrix (α t) k R) :
    (piKhatriRao F)ᴴ * (piKhatriRao F) =
      Matrix.of fun i j ↦ ∏ t, ((F t)ᴴ * F t) i j := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, piKhatriRao_apply, of_apply, star_prod]
  have hprod : (∏ t : ι, ∑ a : α t, star (F t a i) * F t a j) =
      ∑ idx : (t : ι) → α t, ∏ t : ι, star (F t (idx t) i) * F t (idx t) j :=
    Fintype.prod_sum (fun t a ↦ star (F t a i) * F t a j)
  rw [hprod]
  exact Finset.sum_congr rfl fun idx _ ↦ Finset.prod_mul_distrib.symm

end KhatriRao

/-! ### 4. Concrete `2 × 2` witnesses and sharpness counterexamples -/

section Witnesses

variable {R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

/-- Positive witness: over any star-ordered field `R`, the rank-one `2 × 2` matrix
`[[1, 2], [3, 6]]` is recovered exactly by singleton CUR cross approximation at `(0, 0)`. -/
theorem pinvCurApprox_rankOne_fin_two :
    let A : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 2], ![3, 6]]
    A.pinvCurApprox (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (0 : Fin 2)) = A := by
  intro A
  have hA : A = vecMulVec ![1, 3] ![1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, vecMulVec_apply]; ring
  exact pinvCurApprox_rankOne hA (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0) (by simp [A])

/-- Positive witness: over any star-ordered field `R`, the Hermitian rank-one `2 × 2` matrix
`[[1, 2], [2, 4]]` is recovered exactly by singleton Nyström approximation at landmark `0`. -/
theorem nystromApprox_rankOne_fin_two :
    let M : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 2], ![2, 4]]
    M.nystromApprox (fun _ : Fin 1 ↦ (0 : Fin 2)) = M := by
  intro M
  have hH : M.IsHermitian := IsHermitian.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [M]
  have hM : M = vecMulVec ![1, 2] ![1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, vecMulVec_apply]; ring
  rw [hH.nystromApprox_eq_pinvCurApprox]
  exact pinvCurApprox_rankOne hM (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0) (by simp [M])

/-- Sharpness witness: over any star-ordered field `R`, on the full-rank `2 × 2` identity matrix,
a `1 × 1` CUR approximation fails to recover `1` (showing that the rank-equality hypothesis in
`pinvCurApprox_eq_self_of_rank_eq` is necessary). -/
theorem pinvCurApprox_one_fin_two_ne :
    (1 : Matrix (Fin 2) (Fin 2) R).pinvCurApprox
      (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (0 : Fin 2)) ≠ 1 := by
  intro h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 1 1) h
  rw [pinvCurApprox_unique_apply] at h11
  simp at h11

/-- Sharpness witness: over any star-ordered field `R`, on the full-rank `2 × 2` identity matrix,
a `1 × 1` Nyström approximation fails to recover `1`. -/
theorem nystromApprox_one_fin_two_ne :
    (1 : Matrix (Fin 2) (Fin 2) R).nystromApprox (fun _ : Fin 1 ↦ (0 : Fin 2)) ≠ 1 := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) R).IsHermitian := isHermitian_one
  rw [h1.nystromApprox_eq_pinvCurApprox]
  exact pinvCurApprox_one_fin_two_ne

end Witnesses

end Matrix
