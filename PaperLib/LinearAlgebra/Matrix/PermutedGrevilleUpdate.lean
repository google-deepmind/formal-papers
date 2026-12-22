module

public import PaperLib.LinearAlgebra.Matrix.MoorePenrose
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Greville's Column-Append Moore–Penrose Pseudoinverse Update

This module develops Greville's rank-one column-append update for the real Moore–Penrose
pseudoinverse (Ben-Israel and Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
Springer, 2003, §5.6), together with right permutation invariance and the explicit cyclic
column-insertion permutation on `Fin (n + 1)`, inside `namespace Matrix`.

Given a real matrix `T : Matrix D κ ℝ` and a column vector `y : D → ℝ`, define
`d = T⁺ y`, `c = y - T d`, and
* `b = (c · c)⁻¹ • c` if `c ≠ 0` (new column outside the column space of `T`),
* `b = (1 + d · d)⁻¹ • ((T⁺)ᵀ d)` if `c = 0` (new column in the column space of `T`).

Then the block-row matrix `[T⁺ - d bᵀ; bᵀ]` satisfies all four Moore–Penrose conditions for
`[T, y]` and therefore equals `[T, y]⁺`. Combining this formula with right multiplication by
Mathlib's canonical permutation matrix `σ.permMatrix ℝ` (in particular for the cyclic insertion
permutation `Matrix.cycleLastTo k` that inserts the last column at index `k`) yields the
pseudoinverse update for inserting a column at an arbitrary position.

## Main declarations

* **Greville column-append vectors and updated pseudoinverse**:
  `Matrix.grevilleD`, `Matrix.grevilleD_def`, `Matrix.grevilleC`, `Matrix.grevilleC_def`,
  `Matrix.grevilleB`, `Matrix.grevilleB_def`, `Matrix.grevilleBTol`, `Matrix.grevilleBTol_def`,
  `Matrix.grevilleBTol_zero`, `Matrix.grevillePinvAppend`, `Matrix.grevillePinvAppend_def`,
  `Matrix.grevillePinvAppend_apply_inl`, `Matrix.grevillePinvAppend_apply_inr`,
  `Matrix.toRows₁_grevillePinvAppend`, `Matrix.toRows₂_grevillePinvAppend`.
* **Greville Moore–Penrose theorem**:
  `Matrix.isMoorePenroseInverse_fromCols_grevillePinvAppend`,
  `Matrix.pinv_fromCols_replicateCol`.
* **Right permutation invariance and permuted Greville update**:
  `Matrix.pinv_mul_permMatrix`, `Matrix.pinv_fromCols_replicateCol_mul_permMatrix`.
* **Cyclic column-insertion permutation**:
  `Matrix.cycleLastTo`, `Matrix.cycleLastTo_apply_last`, `Matrix.cycleLastTo_apply_castSucc`,
  `Matrix.cycleLastTo_apply_lt`, `Matrix.cycleLastTo_apply_ge`,
  `Matrix.cycleLastTo_symm_apply_eq`, `Matrix.cycleLastTo_symm_apply_succAbove`,
  `Matrix.cycleLastTo_symm_apply_lt`, `Matrix.cycleLastTo_symm_apply_gt`,
  `Matrix.mul_permMatrix_cycleLastTo_apply`, `Matrix.mul_permMatrix_cycleLastTo_apply_lt`,
  `Matrix.mul_permMatrix_cycleLastTo_apply_eq`, `Matrix.mul_permMatrix_cycleLastTo_apply_gt`,
  `Matrix.permMatrix_cycleLastTo_eq_sum`.

All results are proved under standard Lean axioms.

## References

* Stefan S. Mihai, Florin Stoican, Martin Monnigmann, Bogdan D. Ciubotaru, *Explicit MPC for the
  constrained zonotope case with low-rank matrix updates*, arXiv:2511.02433 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Greville's column-append Moore–Penrose pseudoinverse update -/

section Greville

/-- Vector `d = T.pinv *ᵥ y` in Greville's column-append pseudoinverse update. -/
noncomputable def grevilleD {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (y : D → ℝ) : κ → ℝ :=
  T.pinv *ᵥ y

/-- Definitional unfolding of `Matrix.grevilleD`. -/
theorem grevilleD_def {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (y : D → ℝ) :
    grevilleD T y = T.pinv *ᵥ y := by rfl

/-- Residual vector `c = y - T *ᵥ grevilleD T y` in Greville's column-append pseudoinverse
update. -/
noncomputable def grevilleC {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (y : D → ℝ) : D → ℝ :=
  y - T *ᵥ grevilleD T y

/-- Definitional unfolding of `Matrix.grevilleC`. -/
theorem grevilleC_def {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (y : D → ℝ) :
    grevilleC T y = y - T *ᵥ grevilleD T y := by rfl

/-- Last row vector `b` in Greville's column-append Moore–Penrose pseudoinverse update. -/
noncomputable def grevilleB {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (y : D → ℝ) : D → ℝ :=
  @ite _ (grevilleC T y ≠ 0) (Classical.propDecidable _)
    ((grevilleC T y ⬝ᵥ grevilleC T y)⁻¹ • grevilleC T y)
    ((1 + grevilleD T y ⬝ᵥ grevilleD T y)⁻¹ • ((T.pinv)ᵀ *ᵥ grevilleD T y))

/-- Definitional unfolding of `Matrix.grevilleB`. -/
theorem grevilleB_def {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (y : D → ℝ) [Decidable (grevilleC T y ≠ 0)] :
    grevilleB T y =
      if grevilleC T y ≠ 0 then
        (grevilleC T y ⬝ᵥ grevilleC T y)⁻¹ • grevilleC T y
      else
        (1 + grevilleD T y ⬝ᵥ grevilleD T y)⁻¹ • ((T.pinv)ᵀ *ᵥ grevilleD T y) := by
  unfold grevilleB
  split_ifs <;> rfl

/-- Tolerance-thresholded version of `Matrix.grevilleB`, switching on
`Real.sqrt (c ⬝ᵥ c) > ε`. -/
noncomputable def grevilleBTol {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (y : D → ℝ) (ε : ℝ) : D → ℝ :=
  @ite _ (Real.sqrt (grevilleC T y ⬝ᵥ grevilleC T y) > ε) (Classical.propDecidable _)
    ((grevilleC T y ⬝ᵥ grevilleC T y)⁻¹ • grevilleC T y)
    ((1 + grevilleD T y ⬝ᵥ grevilleD T y)⁻¹ • ((T.pinv)ᵀ *ᵥ grevilleD T y))

/-- Definitional unfolding of `Matrix.grevilleBTol`. -/
theorem grevilleBTol_def {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (y : D → ℝ) (ε : ℝ)
    [Decidable (Real.sqrt (grevilleC T y ⬝ᵥ grevilleC T y) > ε)] :
    grevilleBTol T y ε =
      if Real.sqrt (grevilleC T y ⬝ᵥ grevilleC T y) > ε then
        (grevilleC T y ⬝ᵥ grevilleC T y)⁻¹ • grevilleC T y
      else
        (1 + grevilleD T y ⬝ᵥ grevilleD T y)⁻¹ • ((T.pinv)ᵀ *ᵥ grevilleD T y) := by
  unfold grevilleBTol
  split_ifs <;> rfl

/-- Setting the tolerance `ε = 0` in `Matrix.grevilleBTol` recovers `Matrix.grevilleB`. -/
@[simp, grind =]
theorem grevilleBTol_zero {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (y : D → ℝ) :
    grevilleBTol T y 0 = grevilleB T y := by
  classical
  rw [grevilleBTol_def, grevilleB_def]
  have hiff : Real.sqrt (grevilleC T y ⬝ᵥ grevilleC T y) > 0 ↔ grevilleC T y ≠ 0 := by
    rw [gt_iff_lt, Real.sqrt_pos, lt_iff_le_and_ne]
    refine ⟨fun ⟨_, hne⟩ hc ↦ hne (by rw [hc, dotProduct_zero]), fun hne ↦ ?_⟩
    exact ⟨Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _,
      Ne.symm (mt dotProduct_self_eq_zero.mp hne)⟩
  simp only [hiff]

/-- Updated Moore–Penrose pseudoinverse `[T.pinv - d bᵀ; bᵀ]` for appending column `y` to `T`. -/
noncomputable def grevillePinvAppend {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (y : D → ℝ) : Matrix (κ ⊕ Unit) D ℝ :=
  Matrix.fromRows
    (T.pinv - Matrix.vecMulVec (grevilleD T y) (grevilleB T y))
    (Matrix.replicateRow Unit (grevilleB T y))

/-- Definitional unfolding of `Matrix.grevillePinvAppend`. -/
theorem grevillePinvAppend_def {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (y : D → ℝ) :
    grevillePinvAppend T y =
      Matrix.fromRows
        (T.pinv - Matrix.vecMulVec (grevilleD T y) (grevilleB T y))
        (Matrix.replicateRow Unit (grevilleB T y)) := by rfl

/-- Top-block entry formula for `Matrix.grevillePinvAppend`. -/
@[simp, grind =]
theorem grevillePinvAppend_apply_inl {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (y : D → ℝ) (k : κ) (i : D) :
    grevillePinvAppend T y (Sum.inl k) i = T.pinv k i - grevilleD T y k * grevilleB T y i := by
  rfl

/-- Bottom-row entry formula for `Matrix.grevillePinvAppend`. -/
@[simp, grind =]
theorem grevillePinvAppend_apply_inr {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (y : D → ℝ) (u : Unit) (i : D) :
    grevillePinvAppend T y (Sum.inr u) i = grevilleB T y i := by rfl

/-- Top row block of `Matrix.grevillePinvAppend`. -/
@[simp, grind =]
theorem toRows₁_grevillePinvAppend {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (y : D → ℝ) :
    toRows₁ (grevillePinvAppend T y) = T.pinv - Matrix.vecMulVec (grevilleD T y) (grevilleB T y) :=
  by rfl

/-- Bottom row block of `Matrix.grevillePinvAppend`. -/
@[simp, grind =]
theorem toRows₂_grevillePinvAppend {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (y : D → ℝ) :
    toRows₂ (grevillePinvAppend T y) = Matrix.replicateRow Unit (grevilleB T y) := by rfl

private lemma transpose_pinv_mul_self {D κ : Type*} [Fintype D] [Fintype κ] (T : Matrix D κ ℝ) :
    (T * T.pinv)ᵀ = T * T.pinv := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv T).eq

private lemma transpose_self_mul_pinv {D κ : Type*} [Fintype D] [Fintype κ] (T : Matrix D κ ℝ) :
    (T.pinv * T)ᵀ = T.pinv * T := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul T).eq

private lemma grevilleC_vecMul {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (y : D → ℝ) :
    grevilleC T y ᵥ* T = 0 := by
  rw [grevilleC_def, grevilleD_def, sub_vecMul, mulVec_mulVec, vecMul_mulVec,
    transpose_pinv_mul_self, mul_pinv_mul_self, sub_self]

private lemma grevilleC_dotProduct_self_eq_dotProduct_y {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (y : D → ℝ) :
    grevilleC T y ⬝ᵥ y = grevilleC T y ⬝ᵥ grevilleC T y := by
  have hT : grevilleC T y ⬝ᵥ (T *ᵥ grevilleD T y) = 0 := by
    rw [dotProduct_mulVec, grevilleC_vecMul, zero_dotProduct]
  calc grevilleC T y ⬝ᵥ y
      = grevilleC T y ⬝ᵥ (grevilleC T y + T *ᵥ grevilleD T y) := by
          rw [grevilleC_def, sub_add_cancel]
    _ = grevilleC T y ⬝ᵥ grevilleC T y + grevilleC T y ⬝ᵥ (T *ᵥ grevilleD T y) :=
          dotProduct_add _ _ _
    _ = grevilleC T y ⬝ᵥ grevilleC T y := by rw [hT, add_zero]

private lemma transpose_pinv_mulVec_grevilleD_vecMul {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (y : D → ℝ) :
    ((T.pinv)ᵀ *ᵥ grevilleD T y) ᵥ* T = grevilleD T y := by
  rw [← mulVec_transpose, mulVec_mulVec, ← transpose_mul, transpose_self_mul_pinv,
    grevilleD_def, mulVec_mulVec, pinv_mul_self_mul_pinv]

private lemma transpose_pinv_mulVec_grevilleD_dotProduct_y {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (y : D → ℝ) :
    ((T.pinv)ᵀ *ᵥ grevilleD T y) ⬝ᵥ y = grevilleD T y ⬝ᵥ grevilleD T y := by
  rw [mulVec_transpose, ← dotProduct_mulVec, grevilleD_def]

private lemma pinv_mul_T_mulVec_grevilleD {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (y : D → ℝ) :
    (T.pinv * T) *ᵥ grevilleD T y = grevilleD T y := by
  rw [grevilleD_def, mulVec_mulVec, pinv_mul_self_mul_pinv]

/-- **Greville's column-append Moore–Penrose verification**: `grevillePinvAppend T y` satisfies all
four Penrose conditions for `Matrix.fromCols T (Matrix.replicateCol Unit y)`. -/
theorem isMoorePenroseInverse_fromCols_grevillePinvAppend {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (y : D → ℝ) :
    IsMoorePenroseInverse
      (Matrix.fromCols T (Matrix.replicateCol Unit y))
      (grevillePinvAppend T y) := by
  classical
  set d := grevilleD T y
  set c := grevilleC T y
  set b := grevilleB T y
  have hAG : Matrix.fromCols T (Matrix.replicateCol Unit y) * grevillePinvAppend T y =
      T * T.pinv + vecMulVec c b := by
    rw [grevillePinvAppend_def, fromCols_mul_fromRows, Matrix.mul_sub, mul_vecMulVec,
      ← vecMulVec_eq Unit y b]
    change T * T.pinv - vecMulVec (T *ᵥ d) b + vecMulVec y b = T * T.pinv + vecMulVec c b
    rw [sub_add_eq_add_sub, add_sub_assoc, ← sub_vecMulVec]
    rfl
  by_cases hc : c = 0
  · have hb_eq : b = (1 + d ⬝ᵥ d)⁻¹ • ((T.pinv)ᵀ *ᵥ d) := by
      rw [show b = grevilleB T y from rfl, grevilleB_def]
      exact ite_eq_right_iff.mpr fun h ↦ absurd hc h
    have hTy : T *ᵥ d = y := by
      have hsub : y - T *ᵥ d = 0 := hc
      exact (sub_eq_zero.mp hsub).symm
    have hAG' : Matrix.fromCols T (Matrix.replicateCol Unit y) * grevillePinvAppend T y =
        T * T.pinv := by
      rw [hAG, hc, zero_vecMulVec, add_zero]
    have hbT : b ᵥ* T = (1 + d ⬝ᵥ d)⁻¹ • d := by
      rw [hb_eq, smul_vecMul, transpose_pinv_mulVec_grevilleD_vecMul]
    have hby : b ⬝ᵥ y = (1 + d ⬝ᵥ d)⁻¹ * (d ⬝ᵥ d) := by
      rw [hb_eq, smul_dotProduct, smul_eq_mul, transpose_pinv_mulVec_grevilleD_dotProduct_y]
    have hpos : 0 < 1 + d ⬝ᵥ d := by
      have hd_nn : 0 ≤ d ⬝ᵥ d := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      linarith
    have h1_sub : (1 - b ⬝ᵥ y) = (1 + d ⬝ᵥ d)⁻¹ := by
      rw [hby]
      field_simp [hpos.ne']
      ring
    have hGA : grevillePinvAppend T y * Matrix.fromCols T (Matrix.replicateCol Unit y) =
        fromBlocks
          (T.pinv * T - (1 + d ⬝ᵥ d)⁻¹ • vecMulVec d d)
          (replicateCol Unit ((1 + d ⬝ᵥ d)⁻¹ • d))
          (replicateRow Unit ((1 + d ⬝ᵥ d)⁻¹ • d))
          (Matrix.of fun _ _ ↦ b ⬝ᵥ y) := by
      rw [grevillePinvAppend_def, fromRows_mul_fromCols]
      congr 1
      · rw [Matrix.sub_mul, vecMulVec_mul, hbT, vecMulVec_smul]
      · rw [← replicateCol_mulVec, sub_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
          show T.pinv *ᵥ y = d from rfl]
        conv_lhs => rw [← one_smul ℝ d]
        rw [← sub_smul, h1_sub]
      · rw [← replicateRow_vecMul, hbT]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hAG', mul_fromCols, mul_pinv_mul_self, ← replicateCol_mulVec,
        show (T * T.pinv) *ᵥ y = T *ᵥ d from (mulVec_mulVec y T T.pinv).symm, hTy]
    · have hb_mul : b ᵥ* (T * T.pinv) = b := by
        rw [← vecMul_vecMul, hbT, smul_vecMul, ← mulVec_transpose, ← hb_eq]
      rw [Matrix.mul_assoc, hAG', grevillePinvAppend_def, fromRows_mul, Matrix.sub_mul,
        ← Matrix.mul_assoc, pinv_mul_self_mul_pinv, vecMulVec_mul, hb_mul,
        ← replicateRow_vecMul, hb_mul]
    · rw [hAG']
      exact isHermitian_mul_pinv T
    · rw [hGA, IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose,
        transpose_sub, transpose_self_mul_pinv, transpose_smul, transpose_vecMulVec,
        transpose_replicateRow, transpose_replicateCol]
      congr 1
  · have hb_eq : b = (c ⬝ᵥ c)⁻¹ • c := by
      rw [show b = grevilleB T y from rfl, grevilleB_def]
      exact ite_eq_left_iff.mpr fun h ↦ absurd h (not_not.mpr hc)
    have hcc : c ⬝ᵥ c ≠ 0 := mt dotProduct_self_eq_zero.mp hc
    have hbT : b ᵥ* T = 0 := by
      rw [hb_eq, smul_vecMul, grevilleC_vecMul, smul_zero]
    have hby : b ⬝ᵥ y = 1 := by
      rw [hb_eq, smul_dotProduct, smul_eq_mul, grevilleC_dotProduct_self_eq_dotProduct_y,
        inv_mul_cancel₀ hcc]
    have hGA : grevillePinvAppend T y * Matrix.fromCols T (Matrix.replicateCol Unit y) =
        fromBlocks (T.pinv * T) 0 0 1 := by
      rw [grevillePinvAppend_def, fromRows_mul_fromCols]
      congr 1
      · rw [Matrix.sub_mul, vecMulVec_mul, hbT, vecMulVec_zero, sub_zero]
      · rw [← replicateCol_mulVec, sub_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
          show T.pinv *ᵥ y = d from rfl, hby, one_smul, sub_self, replicateCol_zero]
      · rw [← replicateRow_vecMul, hbT, replicateRow_zero]
      · ext _ _
        simp only [replicateRow_mul_replicateCol_apply, Matrix.one_apply_eq]
        exact hby
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hvec0 : vecMulVec c (0 : κ → ℝ) = 0 := by ext; simp [vecMulVec_apply]
      rw [hAG, mul_fromCols, Matrix.add_mul, mul_pinv_mul_self, vecMulVec_mul, hbT, hvec0,
        add_zero, ← replicateCol_mulVec, add_mulVec,
        show (T * T.pinv) *ᵥ y = T *ᵥ d from (mulVec_mulVec y T T.pinv).symm,
        vecMulVec_mulVec, op_smul_eq_smul, hby, one_smul]
      congr 1
      rw [show c = y - T *ᵥ d from rfl, add_sub_cancel]
    · rw [hGA, grevillePinvAppend_def, fromBlocks_mul_fromRows]
      simp only [Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
      rw [Matrix.mul_sub, pinv_mul_self_mul_pinv, mul_vecMulVec, pinv_mul_T_mulVec_grevilleD]
    · rw [hAG, hb_eq, vecMulVec_smul]
      change (T * T.pinv + (c ⬝ᵥ c)⁻¹ • vecMulVec c c)ᵀ = _
      rw [transpose_add, transpose_pinv_mul_self, transpose_smul, transpose_vecMulVec]
    · rw [hGA]
      change (fromBlocks (T.pinv * T) 0 0 1)ᵀ = _
      rw [fromBlocks_transpose, transpose_self_mul_pinv]
      simp only [transpose_zero, transpose_one]

/-- **Greville's column-append Moore–Penrose pseudoinverse formula**: appending column `y` to `T`
updates its Moore–Penrose pseudoinverse to `grevillePinvAppend T y`. -/
theorem pinv_fromCols_replicateCol {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (y : D → ℝ) :
    (Matrix.fromCols T (Matrix.replicateCol Unit y)).pinv = grevillePinvAppend T y :=
  pinv_eq_iff_isMoorePenroseInverse.mpr (isMoorePenroseInverse_fromCols_grevillePinvAppend T y)

end Greville

/-! ### 2. Right permutation invariance and permuted Greville update -/

section PermutedGreville

/-- Right-multiplying any matrix `M` over a `*`-ordered field `R` by a permutation matrix
`σ.permMatrix R` transforms its Moore–Penrose pseudoinverse by left multiplication with
`(σ.permMatrix R)ᵀ`. -/
theorem pinv_mul_permMatrix {D m R : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype D] [Fintype m] [DecidableEq m]
    (M : Matrix D m R) (σ : Equiv.Perm m) :
    (M * σ.permMatrix R).pinv = (σ.permMatrix R)ᵀ * M.pinv := by
  classical
  have h := pinv_permMatrix_mul_permMatrix (R := R) (1 : Equiv.Perm D) σ M
  simpa only [permMatrix_one, inv_one, Matrix.one_mul, Matrix.mul_one, transpose_permMatrix] using h

/-- **Permuted Greville column-append pseudoinverse update**: appending column `y` to `T` and
permuting the resulting columns by `σ.permMatrix ℝ` yields pseudoinverse
`(σ.permMatrix ℝ)ᵀ * grevillePinvAppend T y`. -/
theorem pinv_fromCols_replicateCol_mul_permMatrix {D κ : Type*} [Fintype D] [Fintype κ]
    [DecidableEq κ] (T : Matrix D κ ℝ) (y : D → ℝ) (σ : Equiv.Perm (κ ⊕ Unit)) :
    (Matrix.fromCols T (Matrix.replicateCol Unit y) * σ.permMatrix ℝ).pinv =
      (σ.permMatrix ℝ)ᵀ * grevillePinvAppend T y := by
  rw [pinv_mul_permMatrix, pinv_fromCols_replicateCol]

end PermutedGreville

/-! ### 3. Cyclic column-insertion permutation -/

section CycleLastTo

/-- Cyclic permutation of `Fin (n + 1)` sending `Fin.last n` to `k`, fixing indices `< k`, and
shifting indices `k ≤ j < n` right by `1` (`j ↦ j + 1`). Right multiplication by
`(cycleLastTo k).permMatrix R` moves the last column of a matrix to position `k` and shifts
columns `k, ..., n - 1` right by one position. -/
def cycleLastTo {n : ℕ} (k : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases k k.succAbove
  invFun := k.succAboveCases (Fin.last n) Fin.castSucc
  left_inv x := Fin.lastCases (by simp) (fun _ ↦ by simp) x
  right_inv x := k.succAboveCases (by simp) (fun _ ↦ by simp) x

/-- `Matrix.cycleLastTo k` maps `Fin.last n` to `k`. -/
@[simp, grind =]
theorem cycleLastTo_apply_last {n : ℕ} (k : Fin (n + 1)) :
    cycleLastTo k (Fin.last n) = k := by
  simp [cycleLastTo]

/-- `Matrix.cycleLastTo k` maps `j.castSucc` to `k.succAbove j`. -/
@[simp, grind =]
theorem cycleLastTo_apply_castSucc {n : ℕ} (k : Fin (n + 1)) (j : Fin n) :
    cycleLastTo k j.castSucc = k.succAbove j := by
  simp [cycleLastTo]

/-- `Matrix.cycleLastTo k` fixes every index `j < k`. -/
theorem cycleLastTo_apply_lt {n : ℕ} {k j : Fin (n + 1)} (h : j < k) :
    cycleLastTo k j = j := by
  have hj : j.val < n := lt_of_lt_of_le h (Fin.is_le k)
  let j' : Fin n := ⟨j.val, hj⟩
  have hcast : j'.castSucc = j := Fin.ext rfl
  rw [← hcast, cycleLastTo_apply_castSucc,
    Fin.succAbove_of_castSucc_lt _ _ (by simpa [hcast] using h)]

/-- `Matrix.cycleLastTo k` shifts every index `k ≤ j < Fin.last n` right by `1`. -/
theorem cycleLastTo_apply_ge {n : ℕ} {k j : Fin (n + 1)} (hk : k ≤ j) (hj : j < Fin.last n) :
    (cycleLastTo k j : ℕ) = j.val + 1 := by
  let j' : Fin n := ⟨j.val, hj⟩
  have hcast : j'.castSucc = j := Fin.ext rfl
  rw [← hcast, cycleLastTo_apply_castSucc,
    Fin.succAbove_of_le_castSucc _ _ (by simpa [hcast] using hk)]
  rfl

/-- The inverse of `Matrix.cycleLastTo k` maps `k` to `Fin.last n`. -/
@[simp, grind =]
theorem cycleLastTo_symm_apply_eq {n : ℕ} (k : Fin (n + 1)) :
    (cycleLastTo k).symm k = Fin.last n := by
  simp [cycleLastTo]

/-- The inverse of `Matrix.cycleLastTo k` maps `k.succAbove j` to `j.castSucc`. -/
@[simp, grind =]
theorem cycleLastTo_symm_apply_succAbove {n : ℕ} (k : Fin (n + 1)) (j : Fin n) :
    (cycleLastTo k).symm (k.succAbove j) = j.castSucc := by
  simp [cycleLastTo]

/-- The inverse of `Matrix.cycleLastTo k` fixes every index `j < k`. -/
theorem cycleLastTo_symm_apply_lt {n : ℕ} {k j : Fin (n + 1)} (h : j < k) :
    (cycleLastTo k).symm j = j :=
  (cycleLastTo k).symm_apply_eq.mpr (cycleLastTo_apply_lt h).symm

/-- The inverse of `Matrix.cycleLastTo k` shifts every index `j > k` left by `1`. -/
theorem cycleLastTo_symm_apply_gt {n : ℕ} {k j : Fin (n + 1)} (h : k < j) :
    ((cycleLastTo k).symm j : ℕ) = j.val - 1 := by
  have hj0 : 0 < j.val := lt_of_le_of_lt (Nat.zero_le k.val) h
  let j' : Fin n := ⟨j.val - 1, by omega⟩
  have hle : k ≤ j'.castSucc := by
    change k.val ≤ j.val - 1
    omega
  have hsucc : k.succAbove j' = j := by
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    ext
    change j.val - 1 + 1 = j.val
    omega
  conv_lhs => rw [← hsucc]
  rw [cycleLastTo_symm_apply_succAbove]
  rfl

/-- Entrywise action of right-multiplying a matrix `M` by `(cycleLastTo k).permMatrix R`:
column `r` becomes column `(cycleLastTo k).symm r` of `M`. -/
theorem mul_permMatrix_cycleLastTo_apply {D R : Type*} {n : ℕ} [NonAssocSemiring R]
    (M : Matrix D (Fin (n + 1)) R) (k : Fin (n + 1)) (i : D) (r : Fin (n + 1)) :
    (M * (cycleLastTo k).permMatrix R) i r = M i ((cycleLastTo k).symm r) := by
  rw [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, submatrix_apply, id_eq]

/-- Columns strictly before `k` are unchanged under `M * (cycleLastTo k).permMatrix R`. -/
theorem mul_permMatrix_cycleLastTo_apply_lt {D R : Type*} {n : ℕ} [NonAssocSemiring R]
    (M : Matrix D (Fin (n + 1)) R) {k r : Fin (n + 1)} (hr : r < k) (i : D) :
    (M * (cycleLastTo k).permMatrix R) i r = M i r := by
  rw [mul_permMatrix_cycleLastTo_apply, cycleLastTo_symm_apply_lt hr]

/-- Column `k` of `M * (cycleLastTo k).permMatrix R` is the last column `Fin.last n` of `M`. -/
theorem mul_permMatrix_cycleLastTo_apply_eq {D R : Type*} {n : ℕ} [NonAssocSemiring R]
    (M : Matrix D (Fin (n + 1)) R) (k : Fin (n + 1)) (i : D) :
    (M * (cycleLastTo k).permMatrix R) i k = M i (Fin.last n) := by
  rw [mul_permMatrix_cycleLastTo_apply, cycleLastTo_symm_apply_eq]

/-- Column `r > k` of `M * (cycleLastTo k).permMatrix R` is column `r - 1` of `M`. -/
theorem mul_permMatrix_cycleLastTo_apply_gt {D R : Type*} {n : ℕ} [NonAssocSemiring R]
    (M : Matrix D (Fin (n + 1)) R) {k r : Fin (n + 1)} (hr : k < r) (i : D) :
    (M * (cycleLastTo k).permMatrix R) i r = M i ⟨r.val - 1, by omega⟩ := by
  rw [mul_permMatrix_cycleLastTo_apply]
  congr 1
  exact Fin.ext (cycleLastTo_symm_apply_gt hr)

/-- Explicit elementary-matrix decomposition of `(cycleLastTo k).permMatrix R`:
`∑_{j < k} E_{j, j} + E_{last, k} + ∑_{k ≤ j < n} E_{j, j + 1}`. -/
theorem permMatrix_cycleLastTo_eq_sum {n : ℕ} {R : Type*} [Semiring R] (k : Fin (n + 1)) :
    (cycleLastTo k).permMatrix R =
      (∑ j ∈ Finset.univ.filter (· < k), Matrix.single j j (1 : R)) +
        Matrix.single (Fin.last n) k (1 : R) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.castSucc),
          Matrix.single j.castSucc j.succ (1 : R) := by
  refine Matrix.ext fun i r ↦ ?_
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, Matrix.single_apply]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have h1 :
        ∑ x ∈ Finset.univ.filter (· < k),
          (if x = Fin.last n ∧ x = r then (1 : R) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_filter] at hx
      have hne : x ≠ Fin.last n := ne_of_lt (lt_of_lt_of_le hx.2 (Fin.is_le k))
      simp [hne]
    have h3 :
        ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ k ≤ x.castSucc),
          (if x.castSucc = Fin.last n ∧ x.succ = r then (1 : R) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [Fin.castSucc_ne_last]
    rw [h1, h3, zero_add, add_zero, cycleLastTo_apply_last]
    by_cases hkr : k = r <;> simp [hkr]
  · have h2 : (if Fin.last n = j.castSucc ∧ k = r then (1 : R) else 0) = 0 := by
      simp [Ne.symm (Fin.castSucc_ne_last j)]
    rw [h2, add_zero, cycleLastTo_apply_castSucc]
    by_cases hjk : j.castSucc < k
    · have h3 :
          ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ k ≤ x.castSucc),
            (if x.castSucc = j.castSucc ∧ x.succ = r then (1 : R) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_filter] at hx
        have hne : x.castSucc ≠ j.castSucc := ne_of_gt (lt_of_lt_of_le hjk hx.2)
        simp [hne]
      rw [h3, add_zero, Fin.succAbove_of_castSucc_lt _ _ hjk]
      rw [Finset.sum_eq_single j.castSucc]
      · by_cases hjr : j.castSucc = r <;> simp [hjr]
      · intro x _ hne
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j.castSucc, hjk⟩) hmem
    · have hkj : k ≤ j.castSucc := not_lt.mp hjk
      have h1 :
          ∑ x ∈ Finset.univ.filter (· < k),
            (if x = j.castSucc ∧ x = r then (1 : R) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_filter] at hx
        have hne : x ≠ j.castSucc := ne_of_lt (lt_of_lt_of_le hx.2 hkj)
        simp [hne]
      rw [h1, zero_add, Fin.succAbove_of_le_castSucc _ _ hkj]
      rw [Finset.sum_eq_single j]
      · by_cases hjr : j.succ = r <;> simp [hjr]
      · intro x _ hne
        have hne' : x.castSucc ≠ j.castSucc := fun h ↦ hne (Fin.castSucc_inj.mp h)
        simp [hne']
      · intro hmem
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hkj⟩) hmem

end CycleLastTo

end Matrix
