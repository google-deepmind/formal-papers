module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Matrix.LDL
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Hadamard's Determinant Inequality, Rectangular QR, and Gram Cauchy–Schwarz

This module develops Hadamard's determinant inequality over general `RCLike` scalar fields,
rectangular isometries (`Uᴴ * U = 1`) and full-column-rank QR factorization, the rectangular
unitary contraction bound `‖(Uᴴ * V).det‖ ≤ 1` with its column-span equality characterization,
unweighted and positive-definite-weighted Gram determinant Cauchy–Schwarz inequalities (in both
`RCLike.re` and `ComplexOrder` forms, including full rank and cardinality case analyses), and
explicit `3 × 2` complex and `3 × 3` positive-definite witnesses.

## Main declarations

* `Matrix.norm_det_le_prod_norm_col`, `Matrix.norm_det_sq_le_prod_norm_col_sq`,
  `Matrix.norm_det_sq_le_prod_re_conjTranspose_mul_self`: Hadamard's determinant inequality for
  square matrices over an `RCLike` field.
* `Matrix.orthonormal_col_iff_conjTranspose_mul_self`,
  `Matrix.mulVec_injective_of_conjTranspose_mul_self`,
  `Matrix.rank_eq_card_of_conjTranspose_mul_self`,
  `Matrix.card_le_of_conjTranspose_mul_self`: characterizations and rank/dimension bounds for
  rectangular isometries `Uᴴ * U = 1`.
* `Matrix.exists_qr_of_rank_eq_card`, `Matrix.exists_isometry_mul_of_rank_eq_card`: thin QR
  factorization (`A = Q * R` with `Qᴴ * Q = 1` and upper-triangular invertible `R`) and its
  order-free counterpart.
* `Matrix.norm_det_conjTranspose_mul_le_one`, `Matrix.norm_det_conjTranspose_mul_eq_one_iff`,
  `Matrix.norm_det_conjTranspose_mul_sq_eq_one_iff`: rectangular unitary contraction bound and
  equality iff equal column spans.
* `Matrix.norm_det_conjTranspose_mul_sq_le`, `Matrix.norm_det_conjTranspose_mul_sq_le_complex`,
  `Matrix.det_conjTranspose_mul_eq_zero_of_card_lt`,
  `Matrix.norm_det_conjTranspose_mul_sq_eq_of_card_eq`,
  `Matrix.norm_det_conjTranspose_mul_sq_eq_of_card_eq_complex`,
  `Matrix.det_conjTranspose_mul_eq_zero_of_rank_lt`,
  `Matrix.norm_det_conjTranspose_mul_sq_eq_iff_of_rank_eq`,
  `Matrix.norm_det_conjTranspose_mul_sq_eq_iff_of_rank_eq_complex`,
  `Matrix.re_det_conjTranspose_mul_self_pos_of_rank_eq`: unweighted Gram determinant
  Cauchy–Schwarz inequality and rank/cardinality case analyses.
* `Matrix.norm_det_conjTranspose_mul_mul_sq_le`,
  `Matrix.norm_det_conjTranspose_mul_mul_sq_le_complex`,
  `Matrix.det_conjTranspose_mul_mul_eq_zero_of_card_lt`,
  `Matrix.norm_det_conjTranspose_mul_mul_sq_eq_of_card_eq`,
  `Matrix.norm_det_conjTranspose_mul_mul_sq_eq_of_card_eq_complex`,
  `Matrix.det_conjTranspose_mul_mul_eq_zero_of_rank_lt`,
  `Matrix.norm_det_conjTranspose_mul_mul_sq_eq_iff_of_rank_eq`,
  `Matrix.norm_det_conjTranspose_mul_mul_sq_eq_iff_of_rank_eq_complex`,
  `Matrix.re_det_conjTranspose_mul_mul_self_pos_of_rank_eq`: `M.PosDef`-weighted
  Gram determinant Cauchy–Schwarz inequality and case analyses.
* `Matrix.exists_gramCauchySchwarz_witnesses`: concrete `3 × 2` complex and `3 × 3`
  non-diagonal Hermitian positive-definite witnesses for strict inequality and equality.

## References

* Avram Sidi, *Analogue of the Cauchy-Schwarz inequality for determinants: a simple proof*,
  arXiv:2403.19691 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Matrix

/-! ### 1. Hadamard's Determinant Inequality -/

section Hadamard

private lemma conjTranspose_mul_self_diag_eq_norm_sq {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι]
    (A : Matrix ι κ 𝕜) (j : κ) :
    (Aᴴ * A) j j = ((‖WithLp.toLp 2 (A.col j)‖ ^ 2 : ℝ) : 𝕜) := by
  rw [EuclideanSpace.norm_sq_eq, Matrix.mul_apply, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [conjTranspose_apply, RCLike.star_def, RCLike.conj_mul]

private lemma re_conjTranspose_mul_self_diag_eq_norm_sq {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι]
    (A : Matrix ι κ 𝕜) (j : κ) :
    RCLike.re ((Aᴴ * A) j j) = ‖WithLp.toLp 2 (A.col j)‖ ^ 2 := by
  rw [conjTranspose_mul_self_diag_eq_norm_sq, RCLike.ofReal_re]

private lemma re_dotProduct_conjTranspose_mul_self_nonneg {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype κ] (S : Matrix ι κ 𝕜) (v : κ → 𝕜) :
    0 ≤ RCLike.re (star v ⬝ᵥ ((Sᴴ * S) *ᵥ v)) := by
  have hquad : star v ⬝ᵥ ((Sᴴ * S) *ᵥ v) = star (S *ᵥ v) ⬝ᵥ (S *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
  rw [hquad]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_sum, RCLike.ofReal_re]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma norm_det_sq_le_one_of_col_norm_eq_one {𝕜 κ : Type*} [RCLike 𝕜] [Fintype κ]
    [DecidableEq κ] [Nonempty κ] (S : Matrix κ κ 𝕜)
    (hS : ∀ j : κ, ‖WithLp.toLp 2 (S.col j)‖ = 1) :
    ‖S.det‖ ^ 2 ≤ 1 := by
  set P : Matrix κ κ 𝕜 := Sᴴ * S
  have hP : P.IsHermitian := isHermitian_conjTranspose_mul_self S
  set μ : κ → ℝ := hP.eigenvalues
  have hμ_nn : ∀ j : κ, 0 ≤ μ j := fun j ↦ by
    change 0 ≤ hP.eigenvalues j
    rw [hP.eigenvalues_eq j]
    exact re_dotProduct_conjTranspose_mul_self_nonneg S _
  have hprod : ∏ j : κ, μ j = ‖S.det‖ ^ 2 := by
    have h1 : RCLike.re P.det = ∏ j : κ, μ j := by
      have hdet := hP.det_eq_prod_eigenvalues
      rw [← RCLike.ofReal_prod] at hdet
      rw [hdet, RCLike.ofReal_re]
    have h2 : RCLike.re P.det = ‖S.det‖ ^ 2 := by
      have hdet : P.det = ((‖S.det‖ ^ 2 : ℝ) : 𝕜) := by
        rw [det_mul, det_conjTranspose, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
      rw [hdet, RCLike.ofReal_re]
    exact h1.symm.trans h2
  have hsum : ∑ j : κ, μ j = Fintype.card κ := by
    have h1 : RCLike.re P.trace = ∑ j : κ, μ j := by
      have htr := hP.trace_eq_sum_eigenvalues
      rw [← RCLike.ofReal_sum] at htr
      rw [htr, RCLike.ofReal_re]
    have h2 : RCLike.re P.trace = Fintype.card κ := by
      have htr : P.trace = (Fintype.card κ : 𝕜) := by
        rw [Matrix.trace]
        have hdiag : ∀ j : κ, P j j = 1 := fun j ↦ by
          change (Sᴴ * S) j j = 1
          rw [conjTranspose_mul_self_diag_eq_norm_sq, hS j, one_pow, RCLike.ofReal_one]
        simp [hdiag]
      rw [htr, ← RCLike.ofReal_natCast, RCLike.ofReal_re]
    exact h1.symm.trans h2
  set n : ℕ := Fintype.card κ
  have hn_pos : 0 < n := Fintype.card_pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : κ ↦ (n : ℝ)⁻¹) μ (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n))
    (by simp [n, hn_ne]) (fun j _ ↦ hμ_nn j)
  have harith : ∑ j : κ, (n : ℝ)⁻¹ * μ j = 1 := by
    rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ hn_ne]
  have hgeom : (∏ j : κ, μ j) ^ (n : ℝ)⁻¹ ≤ 1 := by
    rw [← Real.finsetProd_rpow Finset.univ μ (fun j _ ↦ hμ_nn j)]
    exact hamgm.trans_eq harith
  rw [← hprod]
  calc
    ∏ j : κ, μ j = ((∏ j : κ, μ j) ^ (n : ℝ)⁻¹) ^ n := by
      symm
      exact Real.rpow_inv_natCast_pow (Finset.prod_nonneg fun j _ ↦ hμ_nn j) hn_pos.ne'
    _ ≤ 1 ^ n := pow_le_pow_left₀
      (Real.rpow_nonneg (Finset.prod_nonneg fun j _ ↦ hμ_nn j) _) hgeom n
    _ = 1 := one_pow n

/-- **Hadamard's determinant inequality (squared norm form)**: for any square matrix `H` over an
`RCLike` field, `‖H.det‖ ^ 2` is at most the product of the squared Euclidean norms of its
columns. -/
theorem norm_det_sq_le_prod_norm_col_sq {𝕜 κ : Type*} [RCLike 𝕜] [Fintype κ] [DecidableEq κ]
    (H : Matrix κ κ 𝕜) :
    ‖H.det‖ ^ 2 ≤ ∏ j : κ, ‖WithLp.toLp 2 (H.col j)‖ ^ 2 := by
  cases isEmpty_or_nonempty κ with
  | inl hκ =>
    simp [Matrix.det_isEmpty]
  | inr hκ =>
    by_cases hcol : ∀ j : κ, WithLp.toLp 2 (H.col j) ≠ 0
    · set c : κ → ℝ := fun j ↦ ‖WithLp.toLp 2 (H.col j)‖
      have hc_pos : ∀ j : κ, 0 < c j := fun j ↦ norm_pos_iff.mpr (hcol j)
      set S : Matrix κ κ 𝕜 := H * diagonal (fun j ↦ ((c j)⁻¹ : 𝕜))
      have hS_col : ∀ j : κ, ‖WithLp.toLp 2 (S.col j)‖ = 1 := fun j ↦ by
        have hvec : WithLp.toLp 2 (S.col j) = ((c j)⁻¹ : 𝕜) • WithLp.toLp 2 (H.col j) := by
          ext i
          simp [S, mul_diagonal, mul_comm]
        rw [hvec, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (hc_pos j),
          inv_mul_cancel₀ (hc_pos j).ne']
      have hS_le : ‖S.det‖ ^ 2 ≤ 1 := norm_det_sq_le_one_of_col_norm_eq_one S hS_col
      have hS_det : ‖S.det‖ ^ 2 = ‖H.det‖ ^ 2 * (∏ j : κ, c j ^ 2)⁻¹ := by
        have hdet : S.det = H.det * ∏ j : κ, ((c j)⁻¹ : 𝕜) := by
          rw [det_mul, det_diagonal]
        rw [hdet, norm_mul, mul_pow, norm_prod]
        simp only [norm_inv, RCLike.norm_ofReal, abs_of_pos (hc_pos _), inv_pow,
          Finset.prod_inv_distrib, Finset.prod_pow]
      have hprod_pos : 0 < ∏ j : κ, c j ^ 2 :=
        Finset.prod_pos fun j _ ↦ sq_pos_of_pos (hc_pos j)
      rw [hS_det] at hS_le
      calc
        ‖H.det‖ ^ 2 = (‖H.det‖ ^ 2 * (∏ j : κ, c j ^ 2)⁻¹) * ∏ j : κ, c j ^ 2 := by
          rw [mul_assoc, inv_mul_cancel₀ hprod_pos.ne', mul_one]
        _ ≤ 1 * ∏ j : κ, c j ^ 2 :=
          mul_le_mul_of_nonneg_right hS_le hprod_pos.le
        _ = ∏ j : κ, c j ^ 2 := one_mul _
    · push Not at hcol
      obtain ⟨j, hj⟩ := hcol
      have hcol_zero : ∀ i : κ, H i j = 0 := fun i ↦
        congr_fun (congr_arg WithLp.ofLp hj) i
      rw [Matrix.det_eq_zero_of_column_eq_zero j hcol_zero, norm_zero, sq, zero_mul]
      exact Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

/-- **Hadamard's determinant inequality**: for any square matrix `H` over an `RCLike` field,
`‖H.det‖` is at most the product of the Euclidean norms of its columns. -/
theorem norm_det_le_prod_norm_col {𝕜 κ : Type*} [RCLike 𝕜] [Fintype κ] [DecidableEq κ]
    (H : Matrix κ κ 𝕜) :
    ‖H.det‖ ≤ ∏ j : κ, ‖WithLp.toLp 2 (H.col j)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _),
    ← Finset.prod_pow]
  exact norm_det_sq_le_prod_norm_col_sq H

/-- **Hadamard's determinant inequality (Gram diagonal form)**: `‖H.det‖ ^ 2` is at most the
product of the real parts of the diagonal entries of `Hᴴ * H`. -/
theorem norm_det_sq_le_prod_re_conjTranspose_mul_self {𝕜 κ : Type*} [RCLike 𝕜] [Fintype κ]
    [DecidableEq κ] (H : Matrix κ κ 𝕜) :
    ‖H.det‖ ^ 2 ≤ ∏ j : κ, RCLike.re ((Hᴴ * H) j j) := by
  simp_rw [re_conjTranspose_mul_self_diag_eq_norm_sq]
  exact norm_det_sq_le_prod_norm_col_sq H

end Hadamard

/-! ### 2. Rectangular Isometries (`Uᴴ * U = 1`) and Full-Column-Rank QR Factorization -/

section RectangularQR

private lemma gram_col_eq_conjTranspose_mul {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι]
    (U : Matrix ι κ 𝕜) :
    Matrix.gram 𝕜 (fun j : κ ↦ (WithLp.toLp 2 (U.col j) : EuclideanSpace 𝕜 ι)) = Uᴴ * U := by
  ext j k
  simp [Matrix.gram_apply, PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply,
    conjTranspose_apply, RCLike.star_def, mul_comm]

/-- The columns of `U : Matrix ι κ 𝕜` form an orthonormal family in `EuclideanSpace 𝕜 ι` if and
only if `Uᴴ * U = 1`. -/
theorem orthonormal_col_iff_conjTranspose_mul_self {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq κ] (U : Matrix ι κ 𝕜) :
    Orthonormal 𝕜 (fun j : κ ↦ (WithLp.toLp 2 (U.col j) : EuclideanSpace 𝕜 ι)) ↔
      Uᴴ * U = 1 := by
  rw [← gram_col_eq_conjTranspose_mul, Matrix.gram_eq_one_iff_orthonormal]

/-- A rectangular matrix `U` satisfying `Uᴴ * U = 1` has injective left multiplication
`U.mulVec`. -/
theorem mulVec_injective_of_conjTranspose_mul_self {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype κ] [DecidableEq κ] {U : Matrix ι κ 𝕜} (hU : Uᴴ * U = 1) :
    Function.Injective U.mulVec := by
  intro x y hxy
  calc
    x = (1 : Matrix κ κ 𝕜) *ᵥ x := (one_mulVec x).symm
    _ = (Uᴴ * U) *ᵥ x := by rw [hU]
    _ = Uᴴ *ᵥ (U *ᵥ x) := (mulVec_mulVec x Uᴴ U).symm
    _ = Uᴴ *ᵥ (U *ᵥ y) := by rw [hxy]
    _ = (Uᴴ * U) *ᵥ y := mulVec_mulVec y Uᴴ U
    _ = (1 : Matrix κ κ 𝕜) *ᵥ y := by rw [hU]
    _ = y := one_mulVec y

/-- A rectangular matrix `U` satisfying `Uᴴ * U = 1` has full column rank `Fintype.card κ`. -/
theorem rank_eq_card_of_conjTranspose_mul_self {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype κ] [DecidableEq κ] {U : Matrix ι κ 𝕜} (hU : Uᴴ * U = 1) :
    U.rank = Fintype.card κ :=
  (Matrix.rank_eq_card_iff_mulVec_injective U).mpr
    (mulVec_injective_of_conjTranspose_mul_self hU)

/-- If `U : Matrix ι κ 𝕜` satisfies `Uᴴ * U = 1`, then `Fintype.card κ ≤ Fintype.card ι`. -/
theorem card_le_of_conjTranspose_mul_self {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype κ] [DecidableEq κ] {U : Matrix ι κ 𝕜} (hU : Uᴴ * U = 1) :
    Fintype.card κ ≤ Fintype.card ι := by
  rw [← rank_eq_card_of_conjTranspose_mul_self hU]
  exact U.rank_le_card_height

private lemma span_col_mul_eq_of_isUnit {𝕜 ι κ : Type*} [Field 𝕜] [Fintype κ]
    [DecidableEq κ] (X : Matrix ι κ 𝕜) {Y : Matrix κ κ 𝕜} (hY : IsUnit Y) :
    Submodule.span 𝕜 (Set.range (X * Y).col) = Submodule.span 𝕜 (Set.range X.col) := by
  have hsub : ∀ (A : Matrix ι κ 𝕜) (B : Matrix κ κ 𝕜),
      Submodule.span 𝕜 (Set.range (A * B).col) ≤ Submodule.span 𝕜 (Set.range A.col) := by
    intro A B
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hcol : (A * B).col j = ∑ k : κ, B k j • A.col k := by
      ext i
      simp [Matrix.mul_apply, mul_comm]
    rw [hcol]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  refine le_antisymm (hsub X Y) ?_
  have hYdet : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det Y).mp hY
  let _ : Invertible Y := Matrix.invertibleOfIsUnitDet Y hYdet
  have hX : X = (X * Y) * Y⁻¹ := by
    rw [Matrix.mul_assoc, mul_inv_of_invertible, Matrix.mul_one]
  conv_lhs => rw [hX]
  exact hsub (X * Y) Y⁻¹

section ComplexOrderQR
open scoped ComplexOrder

private lemma exists_qr_of_rank_eq_card_aux {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    [LinearOrder κ] {A : Matrix ι κ 𝕜} (hA : A.rank = Fintype.card κ) :
    ∃ (Q : Matrix ι κ 𝕜) (R : Matrix κ κ 𝕜),
      Qᴴ * Q = 1 ∧ R.IsUpperTriangular ∧ IsUnit R.det ∧ A = Q * R ∧
        Submodule.span 𝕜 (Set.range Q.col) = Submodule.span 𝕜 (Set.range A.col) := by
  have hGram : (Aᴴ * A).PosDef :=
    Matrix.PosDef.conjTranspose_mul_self A ((Matrix.rank_eq_card_iff_mulVec_injective A).mp hA)
  obtain ⟨P, hP_tri, hP_eq⟩ := hGram.exists_isUpperTriangular_conjTranspose_mul_mul_eq_one
  have hP_det : IsUnit P.det := by
    refine IsUnit.of_mul_eq_one (Pᴴ.det * (Aᴴ * A).det) ?_
    rw [mul_comm P.det, ← det_mul, ← det_mul, hP_eq, det_one]
  have hP_unit : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr hP_det
  let _ : Invertible P := Matrix.invertibleOfIsUnitDet P hP_det
  refine ⟨A * P, P⁻¹, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      (A * P)ᴴ * (A * P) = Pᴴ * Aᴴ * A * P := by simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = Pᴴ * (Aᴴ * A) * P := by simp [Matrix.mul_assoc]
      _ = 1 := hP_eq
  · exact Matrix.blockTriangular_inv_of_blockTriangular hP_tri
  · refine IsUnit.of_mul_eq_one P.det ?_
    rw [← det_mul, inv_mul_of_invertible, det_one]
  · rw [Matrix.mul_assoc, mul_inv_of_invertible, Matrix.mul_one]
  · exact span_col_mul_eq_of_isUnit A hP_unit

end ComplexOrderQR

/-- **Thin QR factorization**: every full-column-rank matrix `A : Matrix ι κ 𝕜` over an `RCLike`
field and linearly ordered column index `κ` factors as `A = Q * R` with `Qᴴ * Q = 1`, `R` upper
triangular and invertible, and `Q` having the same column space as `A`. -/
theorem exists_qr_of_rank_eq_card {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    [LinearOrder κ] {A : Matrix ι κ 𝕜} (hA : A.rank = Fintype.card κ) :
    ∃ (Q : Matrix ι κ 𝕜) (R : Matrix κ κ 𝕜),
      Qᴴ * Q = 1 ∧ R.IsUpperTriangular ∧ IsUnit R.det ∧ A = Q * R ∧
        Submodule.span 𝕜 (Set.range Q.col) = Submodule.span 𝕜 (Set.range A.col) :=
  exists_qr_of_rank_eq_card_aux hA

/-- Order-free full-column-rank factorization: without requiring an order on `κ`, every matrix
`A : Matrix ι κ 𝕜` with `A.rank = Fintype.card κ` factors as `A = Q * R` with `Qᴴ * Q = 1`,
`IsUnit R.det`, and equal column spans. -/
theorem exists_isometry_mul_of_rank_eq_card {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix ι κ 𝕜} (hA : A.rank = Fintype.card κ) :
    ∃ (Q : Matrix ι κ 𝕜) (R : Matrix κ κ 𝕜),
      Qᴴ * Q = 1 ∧ IsUnit R.det ∧ A = Q * R ∧
        Submodule.span 𝕜 (Set.range Q.col) = Submodule.span 𝕜 (Set.range A.col) := by
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let A' : Matrix ι (Fin (Fintype.card κ)) 𝕜 := A.submatrix id e.symm
  have hA' : A'.rank = Fintype.card (Fin (Fintype.card κ)) := by
    rw [Fintype.card_fin]
    exact (Matrix.rank_submatrix A (Equiv.refl ι) e.symm).trans hA
  obtain ⟨Q', R', hQ', _, hR'_det, hQR', hspan'⟩ := exists_qr_of_rank_eq_card hA'
  let Q : Matrix ι κ 𝕜 := Q'.submatrix id e
  let R : Matrix κ κ 𝕜 := R'.submatrix e e
  refine ⟨Q, R, ?_, ?_, ?_, ?_⟩
  · have hmul : Qᴴ * Q = (Q'ᴴ * Q').submatrix e e := by
      ext j k
      simp [Q, Matrix.mul_apply, conjTranspose_apply]
    rw [hmul, hQ']
    ext j k
    simp [Matrix.one_apply, e.apply_eq_iff_eq]
  · simpa [R] using hR'_det
  · have hmul : Q * R = (Q' * R').submatrix id e := by
      ext i j
      simp [Q, R, Matrix.mul_apply, ← e.sum_comp]
    rw [hmul, ← hQR']
    ext i j
    simp [A']
  · have hrQ : Set.range Q.col = Set.range Q'.col := by
      ext v
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨e j, by ext i; simp [Q]⟩
      · rintro ⟨j, rfl⟩
        exact ⟨e.symm j, by ext i; simp [Q]⟩
    have hrA : Set.range A.col = Set.range A'.col := by
      ext v
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨e j, by ext i; simp [A']⟩
      · rintro ⟨j, rfl⟩
        exact ⟨e.symm j, by ext i; simp [A']⟩
    rw [hrQ, hrA, hspan']

end RectangularQR

/-! ### 3. Rectangular Unitary Contraction and Equality Criterion -/

section RectangularUnitaryContraction

private lemma norm_sq_col_conjTranspose_mul_add_norm_sq_sub {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype κ] [DecidableEq κ] {U V : Matrix ι κ 𝕜}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (j : κ) :
    let u : κ → EuclideanSpace 𝕜 ι := fun i ↦ WithLp.toLp 2 (U.col i)
    let v : κ → EuclideanSpace 𝕜 ι := fun k ↦ WithLp.toLp 2 (V.col k)
    let w : EuclideanSpace 𝕜 ι := ∑ i : κ, ⟪u i, v j⟫_𝕜 • u i
    ‖WithLp.toLp 2 ((Uᴴ * V).col j)‖ ^ 2 + ‖v j - w‖ ^ 2 = 1 := by
  intro u v w
  have hu : Orthonormal 𝕜 u := (orthonormal_col_iff_conjTranspose_mul_self U).mpr hU
  have hv : Orthonormal 𝕜 v := (orthonormal_col_iff_conjTranspose_mul_self V).mpr hV
  have huw : ∀ k : κ, ⟪u k, w⟫_𝕜 = ⟪u k, v j⟫_𝕜 := fun k ↦ by
    simp only [w, inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single k]
    · rw [inner_self_eq_norm_sq_to_K, hu.1 k]
      simp
    · intro i _ hik
      rw [hu.2 hik.symm, mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have horth : ⟪w, v j - w⟫_𝕜 = 0 := by
    simp only [w, sum_inner, inner_smul_left, inner_sub_right, huw, sub_self]
  have hpyth : ‖w‖ ^ 2 + ‖v j - w‖ ^ 2 = 1 := by
    have hsum : w + (v j - w) = v j := add_sub_cancel w (v j)
    have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero w (v j - w) horth
    rw [hsum, hv.1 j, ← sq, ← sq, ← sq, one_pow] at hnorm
    exact hnorm.symm
  have hw_norm : ‖w‖ ^ 2 = ‖WithLp.toLp 2 ((Uᴴ * V).col j)‖ ^ 2 := by
    have h1 : (‖w‖ ^ 2 : 𝕜) = ⟪w, w⟫_𝕜 := (inner_self_eq_norm_sq_to_K w).symm
    have h2 : ⟪w, w⟫_𝕜 = ∑ i : κ, ((‖⟪u i, v j⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      conv_lhs => rhs; rw [show w = ∑ i : κ, ⟪u i, v j⟫_𝕜 • u i from rfl]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right]
      conv_lhs => rhs; rw [← inner_conj_symm]
      rw [huw i, RCLike.mul_conj, RCLike.ofReal_pow]
    have h3 : ((‖w‖ ^ 2 : ℝ) : 𝕜) = ((‖WithLp.toLp 2 ((Uᴴ * V).col j)‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.ofReal_pow, h1, h2, EuclideanSpace.norm_sq_eq, RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hentry : ((Uᴴ * V).col j) i = ⟪u i, v j⟫_𝕜 := by
        simp [u, v, Matrix.mul_apply, PiLp.inner_apply, RCLike.inner_apply, conjTranspose_apply,
          RCLike.star_def, mul_comm]
      rw [← hentry, RCLike.ofReal_pow]
    exact RCLike.ofReal_injective h3
  rw [← hw_norm]
  exact hpyth

/-- **Rectangular unitary contraction**: if `U, V : Matrix ι κ 𝕜` satisfy `Uᴴ * U = 1` and
`Vᴴ * V = 1`, then `‖(Uᴴ * V).det‖ ≤ 1`. -/
theorem norm_det_conjTranspose_mul_le_one {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    [DecidableEq κ] {U V : Matrix ι κ 𝕜} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    ‖(Uᴴ * V).det‖ ≤ 1 := by
  have hcol : ∀ j : κ, ‖WithLp.toLp 2 ((Uᴴ * V).col j)‖ ≤ 1 := fun j ↦ by
    have hid := norm_sq_col_conjTranspose_mul_add_norm_sq_sub hU hV j
    have hsq : ‖WithLp.toLp 2 ((Uᴴ * V).col j)‖ ^ 2 ≤ 1 := by
      linarith [sq_nonneg ‖WithLp.toLp 2 (V.col j) -
        ∑ i : κ, ⟪WithLp.toLp 2 (U.col i), WithLp.toLp 2 (V.col j)⟫_𝕜 •
          WithLp.toLp 2 (U.col i)‖]
    nlinarith [norm_nonneg (WithLp.toLp 2 ((Uᴴ * V).col j))]
  calc
    ‖(Uᴴ * V).det‖ ≤ ∏ j : κ, ‖WithLp.toLp 2 ((Uᴴ * V).col j)‖ :=
      norm_det_le_prod_norm_col (Uᴴ * V)
    _ ≤ ∏ _j : κ, (1 : ℝ) := by
      gcongr with j
      exact hcol j
    _ = 1 := Finset.prod_const_one

private lemma span_col_le_of_norm_det_conjTranspose_mul_eq_one {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype κ] [DecidableEq κ] {U V : Matrix ι κ 𝕜}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hdet : ‖(Uᴴ * V).det‖ = 1) :
    Submodule.span 𝕜 (Set.range V.col) ≤ Submodule.span 𝕜 (Set.range U.col) := by
  have hle : ∀ j : κ, ‖WithLp.toLp 2 ((Uᴴ * V).col j)‖ ≤ 1 := fun j ↦ by
    have hid := norm_sq_col_conjTranspose_mul_add_norm_sq_sub hU hV j
    have hsq : ‖WithLp.toLp 2 ((Uᴴ * V).col j)‖ ^ 2 ≤ 1 := by
      linarith [sq_nonneg ‖WithLp.toLp 2 (V.col j) -
        ∑ i : κ, ⟪WithLp.toLp 2 (U.col i), WithLp.toLp 2 (V.col j)⟫_𝕜 •
          WithLp.toLp 2 (U.col i)‖]
    nlinarith [norm_nonneg (WithLp.toLp 2 ((Uᴴ * V).col j))]
  have hprod_ge : 1 ≤ ∏ j : κ, ‖WithLp.toLp 2 ((Uᴴ * V).col j)‖ := by
    rw [← hdet]
    exact norm_det_le_prod_norm_col (Uᴴ * V)
  have heq_one : ∀ j : κ, ‖WithLp.toLp 2 ((Uᴴ * V).col j)‖ = 1 := by
    intro j
    by_contra hne
    have hlt : ‖WithLp.toLp 2 ((Uᴴ * V).col j)‖ < 1 := lt_of_le_of_ne (hle j) hne
    have herase : ∏ k ∈ Finset.univ.erase j, ‖WithLp.toLp 2 ((Uᴴ * V).col k)‖ ≤ 1 :=
      calc
        ∏ k ∈ Finset.univ.erase j, ‖WithLp.toLp 2 ((Uᴴ * V).col k)‖
          ≤ ∏ _k ∈ Finset.univ.erase j, (1 : ℝ) := by
            gcongr with k
            exact hle k
        _ = 1 := Finset.prod_const_one
    have hprod_lt : ∏ k : κ, ‖WithLp.toLp 2 ((Uᴴ * V).col k)‖ < 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      calc
        ‖WithLp.toLp 2 ((Uᴴ * V).col j)‖ *
            ∏ k ∈ Finset.univ.erase j, ‖WithLp.toLp 2 ((Uᴴ * V).col k)‖
          ≤ ‖WithLp.toLp 2 ((Uᴴ * V).col j)‖ * 1 :=
            mul_le_mul_of_nonneg_left herase (norm_nonneg _)
        _ < 1 := by simpa using hlt
    linarith
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  let u : κ → EuclideanSpace 𝕜 ι := fun i ↦ WithLp.toLp 2 (U.col i)
  let v : κ → EuclideanSpace 𝕜 ι := fun k ↦ WithLp.toLp 2 (V.col k)
  let w : EuclideanSpace 𝕜 ι := ∑ i : κ, ⟪u i, v j⟫_𝕜 • u i
  have hid := norm_sq_col_conjTranspose_mul_add_norm_sq_sub hU hV j
  change ‖WithLp.toLp 2 ((Uᴴ * V).col j)‖ ^ 2 + ‖v j - w‖ ^ 2 = 1 at hid
  rw [heq_one j, one_pow] at hid
  have hvw_zero : v j - w = 0 := by
    have hsq : ‖v j - w‖ ^ 2 = 0 := by linarith [sq_nonneg ‖v j - w‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hvw : v j = w := sub_eq_zero.mp hvw_zero
  have hcol : V.col j = ∑ i : κ, ⟪u i, v j⟫_𝕜 • U.col i := by
    ext a
    have ha := congr_fun (congr_arg WithLp.ofLp hvw) a
    simpa [u, v, w] using ha
  rw [hcol]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Rectangular unitary contraction equality criterion**: for `U, V : Matrix ι κ 𝕜` with
`Uᴴ * U = 1` and `Vᴴ * V = 1`, `‖(Uᴴ * V).det‖ = 1` if and only if `U` and `V` have the same
column space. -/
theorem norm_det_conjTranspose_mul_eq_one_iff {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι]
    [Fintype κ] [DecidableEq κ] {U V : Matrix ι κ 𝕜} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    ‖(Uᴴ * V).det‖ = 1 ↔
      Submodule.span 𝕜 (Set.range U.col) = Submodule.span 𝕜 (Set.range V.col) := by
  classical
  constructor
  · intro hdet
    have hdet' : ‖(Vᴴ * U).det‖ = 1 := by
      have hconj : Vᴴ * U = (Uᴴ * V)ᴴ := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose]
      rw [hconj, det_conjTranspose, RCLike.star_def, RCLike.norm_conj, hdet]
    exact le_antisymm
      (span_col_le_of_norm_det_conjTranspose_mul_eq_one hV hU hdet')
      (span_col_le_of_norm_det_conjTranspose_mul_eq_one hU hV hdet)
  · intro hspan
    have hmem : ∀ j : κ, ∃ c : κ → 𝕜, ∑ k : κ, c k • U.col k = V.col j := fun j ↦ by
      have hj : V.col j ∈ Submodule.span 𝕜 (Set.range U.col) := by
        rw [hspan]
        exact Submodule.subset_span ⟨j, rfl⟩
      exact (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hj
    choose c hc using hmem
    let C : Matrix κ κ 𝕜 := Matrix.of fun k j ↦ c j k
    have hUC : U * C = V := by
      ext i j
      have hi := congr_fun (hc j) i
      simpa [C, Matrix.mul_apply, mul_comm] using hi
    have hW : Uᴴ * V = C := by
      calc
        Uᴴ * V = Uᴴ * (U * C) := by rw [hUC]
        _ = (Uᴴ * U) * C := (Matrix.mul_assoc Uᴴ U C).symm
        _ = 1 * C := by rw [hU]
        _ = C := Matrix.one_mul C
    have hCC : Cᴴ * C = 1 := by
      calc
        Cᴴ * C = Cᴴ * (1 * C) := by rw [Matrix.one_mul]
        _ = Cᴴ * ((Uᴴ * U) * C) := by rw [hU]
        _ = (U * C)ᴴ * (U * C) := by simp [conjTranspose_mul, Matrix.mul_assoc]
        _ = Vᴴ * V := by rw [hUC]
        _ = 1 := hV
    have hsq : ‖(Uᴴ * V).det‖ ^ 2 = 1 := by
      have hdet : ((‖(Uᴴ * V).det‖ ^ 2 : ℝ) : 𝕜) = ((1 : ℝ) : 𝕜) := by
        rw [RCLike.ofReal_pow, RCLike.ofReal_one, ← RCLike.conj_mul, ← RCLike.star_def,
          ← det_conjTranspose, ← det_mul, hW, hCC, det_one]
      exact RCLike.ofReal_injective hdet
    nlinarith [norm_nonneg (Uᴴ * V).det]

/-- Squared-norm version of `Matrix.norm_det_conjTranspose_mul_eq_one_iff`. -/
theorem norm_det_conjTranspose_mul_sq_eq_one_iff {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι]
    [Fintype κ] [DecidableEq κ] {U V : Matrix ι κ 𝕜} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    ‖(Uᴴ * V).det‖ ^ 2 = 1 ↔
      Submodule.span 𝕜 (Set.range U.col) = Submodule.span 𝕜 (Set.range V.col) := by
  rw [← norm_det_conjTranspose_mul_eq_one_iff hU hV]
  constructor
  · intro h
    nlinarith [norm_nonneg (Uᴴ * V).det]
  · intro h
    rw [h, one_pow]

end RectangularUnitaryContraction

/-! ### 4. Gram Determinant Cauchy–Schwarz Inequality -/

section GramCauchySchwarz

private lemma det_conjTranspose_mul_eq_zero_of_rank_lt_left {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype κ] [DecidableEq κ] {A : Matrix ι κ 𝕜}
    (hA : A.rank < Fintype.card κ) (B : Matrix ι κ 𝕜) :
    (Aᴴ * B).det = 0 := by
  by_contra hne
  have hunit : IsUnit (Aᴴ * B) := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne)
  have hinj : Function.Injective (Aᴴ * B).mulVec := Matrix.mulVec_injective_of_isUnit hunit
  have hrank : (Aᴴ * B).rank = Fintype.card κ :=
    (Matrix.rank_eq_card_iff_mulVec_injective (Aᴴ * B)).mpr hinj
  have hle : (Aᴴ * B).rank ≤ A.rank := by
    calc
      (Aᴴ * B).rank ≤ Aᴴ.rank := Matrix.rank_mul_le_left Aᴴ B
      _ = A.rank := Matrix.rank_conjTranspose_of_field A
  omega

private lemma det_conjTranspose_mul_eq_zero_of_rank_lt_right {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ 𝕜) {B : Matrix ι κ 𝕜}
    (hB : B.rank < Fintype.card κ) :
    (Aᴴ * B).det = 0 := by
  by_contra hne
  have hunit : IsUnit (Aᴴ * B) := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne)
  have hinj : Function.Injective (Aᴴ * B).mulVec := Matrix.mulVec_injective_of_isUnit hunit
  have hrank : (Aᴴ * B).rank = Fintype.card κ :=
    (Matrix.rank_eq_card_iff_mulVec_injective (Aᴴ * B)).mpr hinj
  have hle : (Aᴴ * B).rank ≤ B.rank := Matrix.rank_mul_le_right Aᴴ B
  omega

/-- If `A.rank < Fintype.card κ` or `B.rank < Fintype.card κ`, then `(Aᴴ * B).det = 0` and
`(Aᴴ * A).det * (Bᴴ * B).det = 0`. -/
theorem det_conjTranspose_mul_eq_zero_of_rank_lt {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι]
    [Fintype κ] [DecidableEq κ] {A B : Matrix ι κ 𝕜}
    (hrank : A.rank < Fintype.card κ ∨ B.rank < Fintype.card κ) :
    (Aᴴ * B).det = 0 ∧ (Aᴴ * A).det * (Bᴴ * B).det = 0 := by
  rcases hrank with hA | hB
  · exact ⟨det_conjTranspose_mul_eq_zero_of_rank_lt_left hA B,
      by rw [det_conjTranspose_mul_eq_zero_of_rank_lt_left hA A, zero_mul]⟩
  · exact ⟨det_conjTranspose_mul_eq_zero_of_rank_lt_right A hB,
      by rw [det_conjTranspose_mul_eq_zero_of_rank_lt_right B hB, mul_zero]⟩

/-- If `Fintype.card ι < Fintype.card κ`, then all three Gram determinants `(Aᴴ * B).det`,
`(Aᴴ * A).det`, and `(Bᴴ * B).det` vanish. -/
theorem det_conjTranspose_mul_eq_zero_of_card_lt {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι]
    [Fintype κ] [DecidableEq κ] (A B : Matrix ι κ 𝕜)
    (hcard : Fintype.card ι < Fintype.card κ) :
    (Aᴴ * B).det = 0 ∧ (Aᴴ * A).det = 0 ∧ (Bᴴ * B).det = 0 := by
  have hA : A.rank < Fintype.card κ := lt_of_le_of_lt A.rank_le_card_height hcard
  have hB : B.rank < Fintype.card κ := lt_of_le_of_lt B.rank_le_card_height hcard
  exact ⟨det_conjTranspose_mul_eq_zero_of_rank_lt_left hA B,
    det_conjTranspose_mul_eq_zero_of_rank_lt_left hA A,
    det_conjTranspose_mul_eq_zero_of_rank_lt_left hB B⟩

private lemma gram_det_identities_of_rank_eq {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι]
    [Fintype κ] [DecidableEq κ] {A B : Matrix ι κ 𝕜}
    (hA : A.rank = Fintype.card κ) (hB : B.rank = Fintype.card κ) :
    ∃ (U V : Matrix ι κ 𝕜) (c : ℝ),
      0 < c ∧ Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
        Submodule.span 𝕜 (Set.range U.col) = Submodule.span 𝕜 (Set.range A.col) ∧
        Submodule.span 𝕜 (Set.range V.col) = Submodule.span 𝕜 (Set.range B.col) ∧
        ‖(Aᴴ * B).det‖ ^ 2 = c * ‖(Uᴴ * V).det‖ ^ 2 ∧
        RCLike.re ((Aᴴ * A).det * (Bᴴ * B).det) = c := by
  obtain ⟨U, R_A, hU, hRA_det, rfl, hspanA⟩ := exists_isometry_mul_of_rank_eq_card hA
  obtain ⟨V, R_B, hV, hRB_det, rfl, hspanB⟩ := exists_isometry_mul_of_rank_eq_card hB
  refine ⟨U, V, ‖R_A.det‖ ^ 2 * ‖R_B.det‖ ^ 2, ?_, hU, hV, hspanA, hspanB, ?_, ?_⟩
  · exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hRA_det.ne_zero))
      (sq_pos_of_pos (norm_pos_iff.mpr hRB_det.ne_zero))
  · have hmul : (U * R_A)ᴴ * (V * R_B) = R_Aᴴ * (Uᴴ * V) * R_B := by
      simp [conjTranspose_mul, Matrix.mul_assoc]
    rw [hmul, det_mul, det_mul, det_conjTranspose, norm_mul, norm_mul, RCLike.star_def,
      RCLike.norm_conj]
    ring
  · have hAA : (U * R_A)ᴴ * (U * R_A) = R_Aᴴ * R_A := by
      calc
        (U * R_A)ᴴ * (U * R_A) = R_Aᴴ * (Uᴴ * U) * R_A := by
          simp [conjTranspose_mul, Matrix.mul_assoc]
        _ = R_Aᴴ * R_A := by rw [hU, Matrix.mul_one]
    have hBB : (V * R_B)ᴴ * (V * R_B) = R_Bᴴ * R_B := by
      calc
        (V * R_B)ᴴ * (V * R_B) = R_Bᴴ * (Vᴴ * V) * R_B := by
          simp [conjTranspose_mul, Matrix.mul_assoc]
        _ = R_Bᴴ * R_B := by rw [hV, Matrix.mul_one]
    have hdetA : ((U * R_A)ᴴ * (U * R_A)).det = ((‖R_A.det‖ ^ 2 : ℝ) : 𝕜) := by
      rw [hAA, det_mul, det_conjTranspose, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
    have hdetB : ((V * R_B)ᴴ * (V * R_B)).det = ((‖R_B.det‖ ^ 2 : ℝ) : 𝕜) := by
      rw [hBB, det_mul, det_conjTranspose, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
    rw [hdetA, hdetB, ← RCLike.ofReal_mul, RCLike.ofReal_re]

/-- **Gram determinant Cauchy–Schwarz inequality**: for any `A, B : Matrix ι κ 𝕜`,
`‖(Aᴴ * B).det‖ ^ 2 ≤ RCLike.re ((Aᴴ * A).det * (Bᴴ * B).det)`. -/
theorem norm_det_conjTranspose_mul_sq_le {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A B : Matrix ι κ 𝕜) :
    ‖(Aᴴ * B).det‖ ^ 2 ≤ RCLike.re ((Aᴴ * A).det * (Bᴴ * B).det) := by
  rcases lt_or_eq_of_le A.rank_le_card_width with hAlt | hAeq
  · obtain ⟨hAB, hAABB⟩ := det_conjTranspose_mul_eq_zero_of_rank_lt (Or.inl hAlt)
    rw [hAB, hAABB, norm_zero, sq, zero_mul, map_zero]
  · rcases lt_or_eq_of_le B.rank_le_card_width with hBlt | hBeq
    · obtain ⟨hAB, hAABB⟩ := det_conjTranspose_mul_eq_zero_of_rank_lt (Or.inr hBlt)
      rw [hAB, hAABB, norm_zero, sq, zero_mul, map_zero]
    · obtain ⟨U, V, c, hc_pos, hU, hV, _, _, hLHS, hRHS⟩ :=
        gram_det_identities_of_rank_eq hAeq hBeq
      rw [hLHS, hRHS]
      have hcontr : ‖(Uᴴ * V).det‖ ^ 2 ≤ 1 := by
        have h1 := norm_det_conjTranspose_mul_le_one hU hV
        nlinarith [norm_nonneg (Uᴴ * V).det]
      calc
        c * ‖(Uᴴ * V).det‖ ^ 2 ≤ c * 1 := mul_le_mul_of_nonneg_left hcontr hc_pos.le
        _ = c := mul_one c

/-- **Gram determinant Cauchy–Schwarz equality criterion (full column rank)**: when
`A.rank = Fintype.card κ` and `B.rank = Fintype.card κ`, equality holds in the Gram determinant
Cauchy–Schwarz inequality if and only if `A` and `B` have the same column space. -/
theorem norm_det_conjTranspose_mul_sq_eq_iff_of_rank_eq {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι]
    [Fintype κ] [DecidableEq κ] {A B : Matrix ι κ 𝕜}
    (hA : A.rank = Fintype.card κ) (hB : B.rank = Fintype.card κ) :
    ‖(Aᴴ * B).det‖ ^ 2 = RCLike.re ((Aᴴ * A).det * (Bᴴ * B).det) ↔
      Submodule.span 𝕜 (Set.range A.col) = Submodule.span 𝕜 (Set.range B.col) := by
  obtain ⟨U, V, c, hc_pos, hU, hV, hspanA, hspanB, hLHS, hRHS⟩ :=
    gram_det_identities_of_rank_eq hA hB
  rw [hLHS, hRHS, ← hspanA, ← hspanB, ← norm_det_conjTranspose_mul_sq_eq_one_iff hU hV]
  constructor
  · intro heq
    have hmul : c * ‖(Uᴴ * V).det‖ ^ 2 = c * 1 := by simpa using heq
    exact mul_left_cancel₀ hc_pos.ne' hmul
  · intro heq
    rw [heq, mul_one]

/-- For any full-column-rank matrix `A : Matrix ι κ 𝕜`, the Gram determinant `(Aᴴ * A).det` has
strictly positive real part. -/
theorem re_det_conjTranspose_mul_self_pos_of_rank_eq {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι κ 𝕜} (hA : A.rank = Fintype.card κ) :
    0 < RCLike.re (Aᴴ * A).det := by
  obtain ⟨U, R_A, hU, hRA_det, rfl, _⟩ := exists_isometry_mul_of_rank_eq_card hA
  have hAA : (U * R_A)ᴴ * (U * R_A) = R_Aᴴ * R_A := by
    calc
      (U * R_A)ᴴ * (U * R_A) = R_Aᴴ * (Uᴴ * U) * R_A := by
        simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = R_Aᴴ * R_A := by rw [hU, Matrix.mul_one]
  have hdetA : ((U * R_A)ᴴ * (U * R_A)).det = ((‖R_A.det‖ ^ 2 : ℝ) : 𝕜) := by
    rw [hAA, det_mul, det_conjTranspose, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
  rw [hdetA, RCLike.ofReal_re]
  exact sq_pos_of_pos (norm_pos_iff.mpr hRA_det.ne_zero)

/-- When `Fintype.card ι = Fintype.card κ`, the Gram determinant Cauchy–Schwarz inequality is
always an equality. -/
theorem norm_det_conjTranspose_mul_sq_eq_of_card_eq {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι]
    [Fintype κ] [DecidableEq κ] (A B : Matrix ι κ 𝕜)
    (hcard : Fintype.card ι = Fintype.card κ) :
    ‖(Aᴴ * B).det‖ ^ 2 = RCLike.re ((Aᴴ * A).det * (Bᴴ * B).det) := by
  let e : κ ≃ ι := (Fintype.equivOfCardEq hcard).symm
  let A' : Matrix κ κ 𝕜 := A.submatrix e id
  let B' : Matrix κ κ 𝕜 := B.submatrix e id
  have hsub : ∀ X Y : Matrix ι κ 𝕜, (X.submatrix e id)ᴴ * (Y.submatrix e id) = Xᴴ * Y := by
    intro X Y
    ext j k
    simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hAB : Aᴴ * B = A'ᴴ * B' := (hsub A B).symm
  have hAA : Aᴴ * A = A'ᴴ * A' := (hsub A A).symm
  have hBB : Bᴴ * B = B'ᴴ * B' := (hsub B B).symm
  rw [hAB, hAA, hBB]
  have hdetA : (A'ᴴ * A').det = ((‖A'.det‖ ^ 2 : ℝ) : 𝕜) := by
    rw [det_mul, det_conjTranspose, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
  have hdetB : (B'ᴴ * B').det = ((‖B'.det‖ ^ 2 : ℝ) : 𝕜) := by
    rw [det_mul, det_conjTranspose, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
  rw [hdetA, hdetB, ← RCLike.ofReal_mul, RCLike.ofReal_re, det_mul, det_conjTranspose, norm_mul,
    RCLike.star_def, RCLike.norm_conj]
  ring

section ComplexOrderGram
open scoped ComplexOrder

private lemma im_det_conjTranspose_mul_self_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (X : Matrix ι κ ℂ) :
    ((Xᴴ * X).det).im = 0 := by
  have hdet : 0 ≤ (Xᴴ * X).det := (posSemidef_conjTranspose_mul_self X).det_nonneg
  exact (Complex.nonneg_iff.mp hdet).2.symm

private lemma im_prod_det_conjTranspose_mul_self_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A B : Matrix ι κ ℂ) :
    ((Aᴴ * A).det * (Bᴴ * B).det).im = 0 := by
  rw [Complex.mul_im, im_det_conjTranspose_mul_self_eq_zero A,
    im_det_conjTranspose_mul_self_eq_zero B, mul_zero, zero_mul, add_zero]

/-- **Gram determinant Cauchy–Schwarz inequality (`ComplexOrder` form)**: over `ℂ` with
`ComplexOrder`, `(‖(Aᴴ * B).det‖ ^ 2 : ℂ) ≤ (Aᴴ * A).det * (Bᴴ * B).det`. -/
theorem norm_det_conjTranspose_mul_sq_le_complex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A B : Matrix ι κ ℂ) :
    (‖(Aᴴ * B).det‖ ^ 2 : ℂ) ≤ (Aᴴ * A).det * (Bᴴ * B).det := by
  rw [Complex.le_def, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨norm_det_conjTranspose_mul_sq_le A B,
    (im_prod_det_conjTranspose_mul_self_eq_zero A B).symm⟩

/-- `ComplexOrder` version of `Matrix.norm_det_conjTranspose_mul_sq_eq_of_card_eq`. -/
theorem norm_det_conjTranspose_mul_sq_eq_of_card_eq_complex {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (A B : Matrix ι κ ℂ)
    (hcard : Fintype.card ι = Fintype.card κ) :
    (‖(Aᴴ * B).det‖ ^ 2 : ℂ) = (Aᴴ * A).det * (Bᴴ * B).det := by
  apply Complex.ext
  · rw [← Complex.ofReal_pow, Complex.ofReal_re]
    exact norm_det_conjTranspose_mul_sq_eq_of_card_eq A B hcard
  · rw [← Complex.ofReal_pow, Complex.ofReal_im]
    exact (im_prod_det_conjTranspose_mul_self_eq_zero A B).symm

/-- `ComplexOrder` version of `Matrix.norm_det_conjTranspose_mul_sq_eq_iff_of_rank_eq`. -/
theorem norm_det_conjTranspose_mul_sq_eq_iff_of_rank_eq_complex {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] {A B : Matrix ι κ ℂ}
    (hA : A.rank = Fintype.card κ) (hB : B.rank = Fintype.card κ) :
    (‖(Aᴴ * B).det‖ ^ 2 : ℂ) = (Aᴴ * A).det * (Bᴴ * B).det ↔
      Submodule.span ℂ (Set.range A.col) = Submodule.span ℂ (Set.range B.col) := by
  rw [← norm_det_conjTranspose_mul_sq_eq_iff_of_rank_eq hA hB]
  constructor
  · intro heq
    have hre := congr_arg Complex.re heq
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    exact hre
  · intro heq
    apply Complex.ext
    · rw [← Complex.ofReal_pow, Complex.ofReal_re]
      exact heq
    · rw [← Complex.ofReal_pow, Complex.ofReal_im]
      exact (im_prod_det_conjTranspose_mul_self_eq_zero A B).symm

end ComplexOrderGram

end GramCauchySchwarz

/-! ### 5. Weighted Gram Determinant Cauchy–Schwarz (`M.PosDef`) -/

section WeightedGramCauchySchwarz

section PosDefFactor
open scoped ComplexOrder

private lemma exists_conjTranspose_mul_self_eq_of_re_pos {𝕜 ι : Type*} [Fintype ι]
    [RCLike 𝕜] {M : Matrix ι ι 𝕜} (hHerm : M.IsHermitian)
    (hpos : ∀ x : ι → 𝕜, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ (M *ᵥ x))) :
    ∃ C : Matrix ι ι 𝕜, Function.Injective C.mulVec ∧ Cᴴ * C = M := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let M' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) 𝕜 := M.submatrix e e
  have hM'_herm : M'.IsHermitian := hHerm.submatrix e
  have hM' : M'.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hM'_herm fun y hy ↦ ?_
    have hy' : (y ∘ e.symm) ≠ 0 := by
      intro h0
      apply hy
      ext i
      simpa using congr_fun h0 (e i)
    have hquad : star y ⬝ᵥ (M' *ᵥ y) = star (y ∘ e.symm) ⬝ᵥ (M *ᵥ (y ∘ e.symm)) := by
      simp only [dotProduct, mulVec, M', Matrix.submatrix_apply, Pi.star_apply,
        Function.comp_apply]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← e.sum_comp]
      simp [Finset.mul_sum]
    have him : RCLike.im (star y ⬝ᵥ (M' *ᵥ y)) = 0 :=
      hM'_herm.im_star_dotProduct_mulVec_self y
    have hre : 0 < RCLike.re (star y ⬝ᵥ (M' *ᵥ y)) := by
      rw [hquad]
      exact hpos (y ∘ e.symm) hy'
    exact RCLike.pos_iff.mpr ⟨hre, him⟩
  obtain ⟨B, _, _, hBB⟩ :=
    hM'.exists_isUpperTriangular_conjTranspose_mul_self_eq
  let C : Matrix ι ι 𝕜 := B.submatrix e.symm e.symm
  have hCC : Cᴴ * C = M := by
    ext a b
    have hab := congr_fun (congr_fun hBB (e.symm a)) (e.symm b)
    simpa [C, M', Matrix.mul_apply, conjTranspose_apply, ← e.sum_comp] using hab
  have hC_inj : Function.Injective C.mulVec := by
    change Function.Injective C.mulVecLin
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hpos_x := hpos x hx0
    have hzero : star x ⬝ᵥ (M *ᵥ x) = 0 := by
      rw [← hCC, ← mulVec_mulVec, show C *ᵥ x = 0 from hx, mulVec_zero, dotProduct_zero]
    rw [hzero, map_zero] at hpos_x
    exact lt_irrefl 0 hpos_x
  exact ⟨C, hC_inj, hCC⟩

end PosDefFactor

private lemma im_re_of_mem_closure {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜}
    (hz : z ∈ AddSubmonoid.closure (Set.range fun s : 𝕜 ↦ star s * s)) :
    RCLike.im z = 0 ∧ 0 ≤ RCLike.re z := by
  induction hz using AddSubmonoid.closure_induction with
  | zero => simp
  | add a b _ _ ha hb => simp [ha.1, hb.1, add_nonneg ha.2 hb.2]
  | mem w hw =>
    obtain ⟨s, rfl⟩ := hw
    simp [RCLike.star_def, RCLike.conj_mul]

private lemma re_pos_of_posDef {𝕜 ι : Type*} [Fintype ι] [RCLike 𝕜] [PartialOrder 𝕜]
    [StarOrderedRing 𝕜] {M : Matrix ι ι 𝕜} (hM : M.PosDef) (x : ι → 𝕜) (hx : x ≠ 0) :
    0 < RCLike.re (star x ⬝ᵥ (M *ᵥ x)) := by
  have hpos : 0 < star x ⬝ᵥ (M *ᵥ x) := hM.dotProduct_mulVec_pos hx
  obtain ⟨him, hre⟩ := im_re_of_mem_closure (StarOrderedRing.nonneg_iff.mp hpos.le)
  refine lt_of_le_of_ne hre ?_
  intro hre0
  apply hpos.ne'
  rw [← RCLike.re_add_im (star x ⬝ᵥ (M *ᵥ x)), ← hre0, him]
  simp

private lemma exists_conjTranspose_mul_self_eq_of_posDef {𝕜 ι : Type*} [Fintype ι]
    [RCLike 𝕜] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
    {M : Matrix ι ι 𝕜} (hM : M.PosDef) :
    ∃ C : Matrix ι ι 𝕜, Function.Injective C.mulVec ∧ Cᴴ * C = M :=
  exists_conjTranspose_mul_self_eq_of_re_pos hM.isHermitian (re_pos_of_posDef hM)

private lemma rank_mul_left_of_injective {𝕜 ι κ : Type*} [Field 𝕜] [Fintype ι] [Finite κ]
    {C : Matrix ι ι 𝕜} (hC : Function.Injective C.mulVec) (A : Matrix ι κ 𝕜) :
    (C * A).rank = A.rank := by
  have : Fintype κ := Fintype.ofFinite κ
  have hC_rank : C.rank = Fintype.card ι :=
    (Matrix.rank_eq_card_iff_mulVec_injective C).mpr hC
  exact Matrix.rank_mul_eq_right_of_rank_eq_card C A hC_rank

private lemma span_col_mul_left_eq_iff_of_injective {𝕜 ι κ : Type*} [Field 𝕜] [Fintype ι]
    {C : Matrix ι ι 𝕜} (hC : Function.Injective C.mulVec) (A B : Matrix ι κ 𝕜) :
    Submodule.span 𝕜 (Set.range (C * A).col) = Submodule.span 𝕜 (Set.range (C * B).col) ↔
      Submodule.span 𝕜 (Set.range A.col) = Submodule.span 𝕜 (Set.range B.col) := by
  have hmap : ∀ X : Matrix ι κ 𝕜,
      Submodule.span 𝕜 (Set.range (C * X).col) =
        Submodule.map C.mulVecLin (Submodule.span 𝕜 (Set.range X.col)) := by
    intro X
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
  rw [hmap A, hmap B]
  exact (Submodule.map_injective_of_injective hC).eq_iff

private lemma weighted_gram_eq_unweighted {𝕜 ι κ : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype ι] {C : Matrix ι ι 𝕜} {M : Matrix ι ι 𝕜} (hCC : Cᴴ * C = M)
    (X Y : Matrix ι κ 𝕜) :
    Xᴴ * M * Y = (C * X)ᴴ * (C * Y) := by
  calc
    Xᴴ * M * Y = Xᴴ * (Cᴴ * C) * Y := by rw [hCC]
    _ = (C * X)ᴴ * (C * Y) := by simp [conjTranspose_mul, Matrix.mul_assoc]

/-- **Weighted Gram determinant Cauchy–Schwarz inequality**: for any positive-definite
`M : Matrix ι ι 𝕜` and any `A, B : Matrix ι κ 𝕜`,
`‖(Aᴴ * M * B).det‖ ^ 2 ≤ RCLike.re ((Aᴴ * M * A).det * (Bᴴ * M * B).det)`. -/
theorem norm_det_conjTranspose_mul_mul_sq_le {𝕜 ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] [RCLike 𝕜] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
    {M : Matrix ι ι 𝕜} (hM : M.PosDef) (A B : Matrix ι κ 𝕜) :
    ‖(Aᴴ * M * B).det‖ ^ 2 ≤ RCLike.re ((Aᴴ * M * A).det * (Bᴴ * M * B).det) := by
  obtain ⟨C, _, hCC⟩ := exists_conjTranspose_mul_self_eq_of_posDef hM
  rw [weighted_gram_eq_unweighted hCC A B, weighted_gram_eq_unweighted hCC A A,
    weighted_gram_eq_unweighted hCC B B]
  exact norm_det_conjTranspose_mul_sq_le (C * A) (C * B)

/-- If `M : Matrix ι ι 𝕜` is positive definite and `Fintype.card ι < Fintype.card κ`, then
`(Aᴴ * M * B).det = 0`, `(Aᴴ * M * A).det = 0`, and `(Bᴴ * M * B).det = 0`. -/
theorem det_conjTranspose_mul_mul_eq_zero_of_card_lt {𝕜 ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] [RCLike 𝕜] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
    {M : Matrix ι ι 𝕜} (hM : M.PosDef) (A B : Matrix ι κ 𝕜)
    (hcard : Fintype.card ι < Fintype.card κ) :
    (Aᴴ * M * B).det = 0 ∧ (Aᴴ * M * A).det = 0 ∧ (Bᴴ * M * B).det = 0 := by
  obtain ⟨C, _, hCC⟩ := exists_conjTranspose_mul_self_eq_of_posDef hM
  rw [weighted_gram_eq_unweighted hCC A B, weighted_gram_eq_unweighted hCC A A,
    weighted_gram_eq_unweighted hCC B B]
  exact det_conjTranspose_mul_eq_zero_of_card_lt (C * A) (C * B) hcard

/-- If `M : Matrix ι ι 𝕜` is positive definite and `Fintype.card ι = Fintype.card κ`, then
`‖(Aᴴ * M * B).det‖ ^ 2 = RCLike.re ((Aᴴ * M * A).det * (Bᴴ * M * B).det)`. -/
theorem norm_det_conjTranspose_mul_mul_sq_eq_of_card_eq {𝕜 ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] [RCLike 𝕜] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
    {M : Matrix ι ι 𝕜} (hM : M.PosDef) (A B : Matrix ι κ 𝕜)
    (hcard : Fintype.card ι = Fintype.card κ) :
    ‖(Aᴴ * M * B).det‖ ^ 2 = RCLike.re ((Aᴴ * M * A).det * (Bᴴ * M * B).det) := by
  obtain ⟨C, _, hCC⟩ := exists_conjTranspose_mul_self_eq_of_posDef hM
  rw [weighted_gram_eq_unweighted hCC A B, weighted_gram_eq_unweighted hCC A A,
    weighted_gram_eq_unweighted hCC B B]
  exact norm_det_conjTranspose_mul_sq_eq_of_card_eq (C * A) (C * B) hcard

/-- If `M : Matrix ι ι 𝕜` is positive definite and `A.rank < Fintype.card κ` or
`B.rank < Fintype.card κ`, then `(Aᴴ * M * B).det = 0` and
`(Aᴴ * M * A).det * (Bᴴ * M * B).det = 0`. -/
theorem det_conjTranspose_mul_mul_eq_zero_of_rank_lt {𝕜 ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] [RCLike 𝕜] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
    {M : Matrix ι ι 𝕜} (hM : M.PosDef) {A B : Matrix ι κ 𝕜}
    (hrank : A.rank < Fintype.card κ ∨ B.rank < Fintype.card κ) :
    (Aᴴ * M * B).det = 0 ∧ (Aᴴ * M * A).det * (Bᴴ * M * B).det = 0 := by
  obtain ⟨C, hC, hCC⟩ := exists_conjTranspose_mul_self_eq_of_posDef hM
  rw [weighted_gram_eq_unweighted hCC A B, weighted_gram_eq_unweighted hCC A A,
    weighted_gram_eq_unweighted hCC B B]
  have hrank' : (C * A).rank < Fintype.card κ ∨ (C * B).rank < Fintype.card κ := by
    rwa [rank_mul_left_of_injective hC A, rank_mul_left_of_injective hC B]
  exact det_conjTranspose_mul_eq_zero_of_rank_lt hrank'

/-- **Weighted Gram determinant Cauchy–Schwarz equality criterion (full column rank)**: for
positive-definite `M : Matrix ι ι 𝕜` and full-column-rank `A, B : Matrix ι κ 𝕜`, equality holds
if and only if `A` and `B` have the same column space. -/
theorem norm_det_conjTranspose_mul_mul_sq_eq_iff_of_rank_eq {𝕜 ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] [RCLike 𝕜] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
    {M : Matrix ι ι 𝕜} (hM : M.PosDef) {A B : Matrix ι κ 𝕜}
    (hA : A.rank = Fintype.card κ) (hB : B.rank = Fintype.card κ) :
    ‖(Aᴴ * M * B).det‖ ^ 2 = RCLike.re ((Aᴴ * M * A).det * (Bᴴ * M * B).det) ↔
      Submodule.span 𝕜 (Set.range A.col) = Submodule.span 𝕜 (Set.range B.col) := by
  obtain ⟨C, hC, hCC⟩ := exists_conjTranspose_mul_self_eq_of_posDef hM
  rw [weighted_gram_eq_unweighted hCC A B, weighted_gram_eq_unweighted hCC A A,
    weighted_gram_eq_unweighted hCC B B, ← span_col_mul_left_eq_iff_of_injective hC A B]
  exact norm_det_conjTranspose_mul_sq_eq_iff_of_rank_eq
    ((rank_mul_left_of_injective hC A).trans hA)
    ((rank_mul_left_of_injective hC B).trans hB)

/-- For positive-definite `M : Matrix ι ι 𝕜` and full-column-rank `A : Matrix ι κ 𝕜`, the
weighted Gram determinant `(Aᴴ * M * A).det` has strictly positive real part. -/
theorem re_det_conjTranspose_mul_mul_self_pos_of_rank_eq {𝕜 ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] [RCLike 𝕜] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
    {M : Matrix ι ι 𝕜} (hM : M.PosDef) {A : Matrix ι κ 𝕜} (hA : A.rank = Fintype.card κ) :
    0 < RCLike.re (Aᴴ * M * A).det := by
  obtain ⟨C, hC, hCC⟩ := exists_conjTranspose_mul_self_eq_of_posDef hM
  rw [weighted_gram_eq_unweighted hCC A A]
  exact re_det_conjTranspose_mul_self_pos_of_rank_eq ((rank_mul_left_of_injective hC A).trans hA)

section ComplexOrderWeighted
open scoped ComplexOrder

/-- `ComplexOrder` version of `Matrix.norm_det_conjTranspose_mul_mul_sq_le`. -/
theorem norm_det_conjTranspose_mul_mul_sq_le_complex {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] {M : Matrix ι ι ℂ} (hM : M.PosDef) (A B : Matrix ι κ ℂ) :
    (‖(Aᴴ * M * B).det‖ ^ 2 : ℂ) ≤ (Aᴴ * M * A).det * (Bᴴ * M * B).det := by
  obtain ⟨C, _, hCC⟩ := exists_conjTranspose_mul_self_eq_of_posDef hM
  rw [weighted_gram_eq_unweighted hCC A B, weighted_gram_eq_unweighted hCC A A,
    weighted_gram_eq_unweighted hCC B B]
  exact norm_det_conjTranspose_mul_sq_le_complex (C * A) (C * B)

/-- `ComplexOrder` version of `Matrix.norm_det_conjTranspose_mul_mul_sq_eq_of_card_eq`. -/
theorem norm_det_conjTranspose_mul_mul_sq_eq_of_card_eq_complex {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] {M : Matrix ι ι ℂ} (hM : M.PosDef)
    (A B : Matrix ι κ ℂ) (hcard : Fintype.card ι = Fintype.card κ) :
    (‖(Aᴴ * M * B).det‖ ^ 2 : ℂ) = (Aᴴ * M * A).det * (Bᴴ * M * B).det := by
  obtain ⟨C, _, hCC⟩ := exists_conjTranspose_mul_self_eq_of_posDef hM
  rw [weighted_gram_eq_unweighted hCC A B, weighted_gram_eq_unweighted hCC A A,
    weighted_gram_eq_unweighted hCC B B]
  exact norm_det_conjTranspose_mul_sq_eq_of_card_eq_complex (C * A) (C * B) hcard

/-- `ComplexOrder` version of `Matrix.norm_det_conjTranspose_mul_mul_sq_eq_iff_of_rank_eq`. -/
theorem norm_det_conjTranspose_mul_mul_sq_eq_iff_of_rank_eq_complex {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] {M : Matrix ι ι ℂ} (hM : M.PosDef)
    {A B : Matrix ι κ ℂ} (hA : A.rank = Fintype.card κ) (hB : B.rank = Fintype.card κ) :
    (‖(Aᴴ * M * B).det‖ ^ 2 : ℂ) = (Aᴴ * M * A).det * (Bᴴ * M * B).det ↔
      Submodule.span ℂ (Set.range A.col) = Submodule.span ℂ (Set.range B.col) := by
  obtain ⟨C, hC, hCC⟩ := exists_conjTranspose_mul_self_eq_of_posDef hM
  rw [weighted_gram_eq_unweighted hCC A B, weighted_gram_eq_unweighted hCC A A,
    weighted_gram_eq_unweighted hCC B B, ← span_col_mul_left_eq_iff_of_injective hC A B]
  exact norm_det_conjTranspose_mul_sq_eq_iff_of_rank_eq_complex
    ((rank_mul_left_of_injective hC A).trans hA)
    ((rank_mul_left_of_injective hC B).trans hB)

end ComplexOrderWeighted

end WeightedGramCauchySchwarz

/-! ### 6. Concrete Non-Vacuity & Sharpness Witnesses -/

section Witnesses
open scoped ComplexOrder

private lemma rank_eq_two_of_det_gram_ne_zero {A : Matrix (Fin 3) (Fin 2) ℂ}
    (hdet : (Aᴴ * A).det ≠ 0) : A.rank = 2 := by
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    have hunit : IsUnit (Aᴴ * A) := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet)
    have hinjG : Function.Injective (Aᴴ * A).mulVec := Matrix.mulVec_injective_of_isUnit hunit
    apply hinjG
    rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
  exact (Matrix.rank_eq_card_iff_mulVec_injective A).mpr hinj

/-- Concrete non-vacuity and sharpness witnesses for the unweighted and weighted Gram determinant
Cauchy–Schwarz inequalities: a non-diagonal `3 × 3` complex Hermitian positive-definite matrix `M`
and full-rank `3 × 2` complex matrices `A, B₁, B₂` exhibiting both strict inequality (`1 < 2`
unweighted, `9 < 27` weighted) and exact equality (`2 = 2` unweighted, `18 = 18` weighted). -/
theorem exists_gramCauchySchwarz_witnesses :
    ∃ (M : Matrix (Fin 3) (Fin 3) ℂ) (A B₁ B₂ : Matrix (Fin 3) (Fin 2) ℂ),
      M.PosDef ∧ (∃ i j, i ≠ j ∧ M i j ≠ 0) ∧
        A.rank = 2 ∧ B₁.rank = 2 ∧ B₂.rank = 2 ∧
        ‖(Aᴴ * B₁).det‖ ^ 2 < Complex.re ((Aᴴ * A).det * (B₁ᴴ * B₁).det) ∧
        ‖(Aᴴ * B₂).det‖ ^ 2 = Complex.re ((Aᴴ * A).det * (B₂ᴴ * B₂).det) ∧
        ‖(Aᴴ * M * B₁).det‖ ^ 2 < Complex.re ((Aᴴ * M * A).det * (B₁ᴴ * M * B₁).det) ∧
        ‖(Aᴴ * M * B₂).det‖ ^ 2 = Complex.re ((Aᴴ * M * A).det * (B₂ᴴ * M * B₂).det) := by
  let M : Matrix (Fin 3) (Fin 3) ℂ :=
    !![2, Complex.I, 0; -Complex.I, 2, 0; 0, 0, 3]
  let A : Matrix (Fin 3) (Fin 2) ℂ := !![1, 0; 0, 1; 0, 0]
  let B₁ : Matrix (Fin 3) (Fin 2) ℂ := !![1, 0; 0, Complex.I; 0, 1]
  let B₂ : Matrix (Fin 3) (Fin 2) ℂ := !![1, Complex.I; 2, 1 + Complex.I; 0, 0]
  have hM_herm : M.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have hM_pos : M.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hM_herm fun x hx ↦ ?_
    have hquad : star x ⬝ᵥ (M *ᵥ x) =
        ((‖x 0 + Complex.I * x 1‖ ^ 2 + ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + 3 * ‖x 2‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq]
      apply Complex.ext
      · simp [dotProduct, mulVec, M, Fin.sum_univ_three, Complex.normSq]
        ring
      · simp [dotProduct, mulVec, M, Fin.sum_univ_three]
        ring
    have hpos_re :
        0 < ‖x 0 + Complex.I * x 1‖ ^ 2 + ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + 3 * ‖x 2‖ ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : x 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        linarith [sq_nonneg ‖x 0 + Complex.I * x 1‖, sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖,
          sq_nonneg ‖x 2‖]))
      have h1 : x 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        linarith [sq_nonneg ‖x 0 + Complex.I * x 1‖, sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖,
          sq_nonneg ‖x 2‖]))
      have h2 : x 2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        linarith [sq_nonneg ‖x 0 + Complex.I * x 1‖, sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖,
          sq_nonneg ‖x 2‖]))
      apply hx
      ext i
      fin_cases i <;> simp [h0, h1, h2]
    rw [hquad]
    exact Complex.zero_lt_real.mpr hpos_re
  have hM_nondiag : ∃ i j, i ≠ j ∧ M i j ≠ 0 := by
    refine ⟨0, 1, by decide, ?_⟩
    simp [M]
  have hAA_det : (Aᴴ * A).det = 1 := by
    apply Complex.ext <;>
      simp [A, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three]
  have hBB1_det : (B₁ᴴ * B₁).det = 2 := by
    (apply Complex.ext <;> simp [B₁, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three])
    norm_num
  have hBB2_det : (B₂ᴴ * B₂).det = 2 := by
    apply Complex.ext
    · simp [B₂, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three]
      norm_num
    · simp [B₂, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three]
      norm_num
  have hAB1_det : (Aᴴ * B₁).det = Complex.I := by
    apply Complex.ext <;>
      simp [A, B₁, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three]
  have hAB2_det : (Aᴴ * B₂).det = 1 - Complex.I := by
    (apply Complex.ext <;> simp [A, B₂, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three])
    norm_num
  have hAMA_det : (Aᴴ * M * A).det = 3 := by
    (apply Complex.ext <;> simp [A, M, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three])
    norm_num
  have hBMB1_det : (B₁ᴴ * M * B₁).det = 9 := by
    (apply Complex.ext <;> simp [B₁, M, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three])
    norm_num
  have hBMB2_det : (B₂ᴴ * M * B₂).det = 6 := by
    apply Complex.ext
    · simp [B₂, M, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three]
      norm_num
    · simp [B₂, M, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three]
      norm_num
  have hAMB1_det : (Aᴴ * M * B₁).det = 3 * Complex.I := by
    apply Complex.ext
    · simp [A, B₁, M, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [A, B₁, M, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three]
      norm_num
  have hAMB2_det : (Aᴴ * M * B₂).det = 3 - 3 * Complex.I := by
    apply Complex.ext
    · simp [A, B₂, M, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three]
      norm_num
    · simp [A, B₂, M, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three]
      norm_num
  have hnorm1 : ‖(1 : ℂ) - Complex.I‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num
  have hnorm2 : ‖(3 : ℂ) - 3 * Complex.I‖ ^ 2 = 18 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num
  refine ⟨M, A, B₁, B₂, hM_pos, hM_nondiag,
    rank_eq_two_of_det_gram_ne_zero (hAA_det ▸ one_ne_zero),
    rank_eq_two_of_det_gram_ne_zero (hBB1_det ▸ two_ne_zero),
    rank_eq_two_of_det_gram_ne_zero (hBB2_det ▸ two_ne_zero),
    ?_, ?_, ?_, ?_⟩
  · rw [hAB1_det, hAA_det, hBB1_det]
    norm_num
  · rw [hAB2_det, hAA_det, hBB2_det, hnorm1]
    norm_num
  · rw [hAMB1_det, hAMA_det, hBMB1_det, norm_mul]
    norm_num
  · rw [hAMB2_det, hAMA_det, hBMB2_det, hnorm2]
    norm_num

end Witnesses

end Matrix
