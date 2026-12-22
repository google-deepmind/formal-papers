module

public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockSketching
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.LinearAlgebra.Matrix.Permutation

import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Column-Pivoted QR Factorizations, Subset Selection, and D-Optimal Design

This module develops Golub–Businger column-pivoted QR factorizations over `ℝ` and `ℂ`
(`[RCLike 𝕜]`), transpose column-pivoted QR row-subset selection on candidate design matrices, and
the D-optimal information determinant `det (M_{σ,:}ᵀ * M_{σ,:})` inside `namespace Matrix`:

1. **Golub column-pivoted QR factorization** (`Matrix.IsColPivotedQR`,
   `Matrix.exists_colPivoted_qr`, `Matrix.exists_thin_colPivoted_qr`): permutation-matrix bridge
   `A.submatrix id π = A * (π⁻¹).permMatrix R`, dominant-tail column inequality
   `∑_{r ≥ i} ‖R r k‖² ≤ ‖R i j‖²`, descending pivot magnitudes, rank preservation `A.rank = R.rank`
   and exact rank revelation (`R r r = 0 → A.rank ≤ r`), square determinant-product identities, and
   constructive existence by Householder column pivoting.
2. **Transpose pivoted QR for row subset selection** (`Matrix.pivotedRowEmbed`,
   `Matrix.IsColPivotedQR.mul_colSelectMatrix_pivotedRowEmbed`,
   `Matrix.exists_subset_colPivoted_qr`): prefix row embedding `σ = (Fin.castLEEmb hq).trans π`,
   selected-column factorization `Mᵀ * colSelectMatrix (Fin n_s) σ = Q * R_a`
   (`(P_a * M)ᵀ = Q * R_a`), descending nonnegative pivots of `R_a`, square `r × r` determinant and
   Gram-determinant product identities, and nested prefix compatibility (`q ≤ q_a ≤ n_s`).
3. **D-optimal information determinant** (`Matrix.gramDetRowSubmatrix`,
   `Matrix.exists_dOptimal_rowSelect`, `Matrix.exists_pos_gramDetRowSubmatrix_of_rank_eq`):
   selection-matrix formula, universal nonnegativity, `q_a < r` vanishing, square `det²`
   specialization, left-permutation invariance versus signed `det` equivariance, global attainment
   on `Fin q_a ↪ Fin n_s`, and strict positivity under full column rank `M.rank = r`.
4. **Explicit separation and optimality witnesses** (`Matrix.colPivotedQR_separation_fin_two`,
   `Matrix.dOptimal_rowSelect_witness_fin_three`): `2 × 2` separation between unpivoted QR and
   `Matrix.IsColPivotedQR`, and `3 × 2` D-optimal row-selection separation.

## Main declarations

- `Matrix.submatrix_id_perm_eq_mul_permMatrix`,
  `Matrix.submatrix_id_perm_eq_mul_transpose_permMatrix`, `Matrix.IsColPivotedQR`,
  `Matrix.isColPivotedQR_def`, `Matrix.isColPivotedQR_iff`,
  `Matrix.IsColPivotedQR.norm_entry_le_diag`, `Matrix.IsColPivotedQR.norm_diag_antitone`,
  `Matrix.IsColPivotedQR.abs_diag_antitone`, `Matrix.IsColPivotedQR.real_diag_antitone`,
  `Matrix.IsColPivotedQR.rank_eq`, `Matrix.IsColPivotedQR.eq_zero_of_diag_eq_zero`,
  `Matrix.IsColPivotedQR.rank_le_of_diag_eq_zero`, `Matrix.IsColPivotedQR.diag_pos_of_lt_rank`,
  `Matrix.IsColPivotedQR.norm_det_eq_prod_diag`, `Matrix.IsColPivotedQR.abs_det_eq_prod_diag_real`,
  `Matrix.IsColPivotedQR.det_transpose_mul_self_eq_prod_sq`, `Matrix.exists_colPivoted_qr`,
  `Matrix.exists_thin_colPivoted_qr`.
- `Matrix.pivotedRowEmbed`, `Matrix.pivotedRowEmbed_prefix`,
  `Matrix.rowSubmatrix_pivotedRowEmbed_prefix`,
  `Matrix.IsColPivotedQR.mul_colSelectMatrix_pivotedRowEmbed`,
  `Matrix.IsColPivotedQR.transpose_mul_colSelectMatrix_pivotedRowEmbed`,
  `Matrix.IsColPivotedQR.abs_det_colSelect_mul_eq_prod_diag`,
  `Matrix.IsColPivotedQR.det_gram_colSelect_mul_eq_prod_sq`,
  `Matrix.exists_subset_colPivoted_qr`.
- `Matrix.gramDetRowSubmatrix`, `Matrix.gramDetRowSubmatrix_eq_colSelect`,
  `Matrix.gramDetRowSubmatrix_nonneg`, `Matrix.gramDetRowSubmatrix_eq_zero_of_lt`,
  `Matrix.gramDetRowSubmatrix_eq_sq_det`, `Matrix.gramDetRowSubmatrix_perm_left`,
  `Matrix.det_rowSubmatrix_perm_left`, `Matrix.exists_dOptimal_rowSelect`,
  `Matrix.IsColPivotedQR.gramDetRowSubmatrix_pivotedRowEmbed_pos_of_rank_eq`,
  `Matrix.exists_pos_gramDetRowSubmatrix_of_rank_eq`.
- `Matrix.colPivotedQR_separation_fin_two`, `Matrix.dOptimal_rowSelect_witness_fin_three`.

## References

* Nick Pepper, Francesco Montomoli, Kyriakos Kantarakias, *SeAr PC: Sensitivity Enhanced
  Arbitrary Polynomial Chaos*, arXiv:2402.05507 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix ComplexOrder

namespace Matrix

/-! ### 1. Golub column-pivoted QR factorization and structural properties -/

section PermBridge

/-- Permuting the columns of `A` by `π : Equiv.Perm n` equals right-multiplying `A` by the
permutation matrix `(π⁻¹).permMatrix R`. -/
theorem submatrix_id_perm_eq_mul_permMatrix {m n R : Type*} [Fintype n] [DecidableEq n]
    [NonAssocSemiring R] (A : Matrix m n R) (π : Equiv.Perm n) :
    A.submatrix id π = A * (π⁻¹).permMatrix R :=
  (PEquiv.mul_toMatrix_toPEquiv A π⁻¹).symm

/-- Permuting the columns of `A` by `π : Equiv.Perm n` equals right-multiplying `A` by
`(π.permMatrix R)ᵀ`. -/
theorem submatrix_id_perm_eq_mul_transpose_permMatrix {m n R : Type*} [Fintype n] [DecidableEq n]
    [NonAssocSemiring R] (A : Matrix m n R) (π : Equiv.Perm n) :
    A.submatrix id π = A * (π.permMatrix R)ᵀ := by
  rw [transpose_permMatrix, submatrix_id_perm_eq_mul_permMatrix]

end PermBridge

section GolubPivotedQR

variable {𝕜 : Type*} [RCLike 𝕜] {m n q : ℕ}

/-- **Golub column-pivoted QR factorization**: a column permutation `π : Equiv.Perm (Fin n)`, a
unitary matrix `Q ∈ unitaryGroup (Fin m) 𝕜`, and an upper-trapezoidal matrix
`R : Matrix (Fin m) (Fin n) 𝕜` with nonnegative real diagonal entries satisfying
`A.submatrix id π = Q * R` and the Golub dominant-tail column inequality
`∑_{r ≥ i} ‖R r k‖² ≤ ‖R i j‖²` whenever `(i : ℕ) = (j : ℕ)` and `(j : ℕ) ≤ (k : ℕ)`. -/
def IsColPivotedQR (A : Matrix (Fin m) (Fin n) 𝕜) (π : Equiv.Perm (Fin n))
    (Q : Matrix (Fin m) (Fin m) 𝕜) (R : Matrix (Fin m) (Fin n) 𝕜) : Prop :=
  Q ∈ unitaryGroup (Fin m) 𝕜 ∧
    R.IsUpperTrapezoidal ∧
    (∀ (i : Fin m) (j : Fin n), (i : ℕ) = (j : ℕ) → 0 ≤ R i j) ∧
    A.submatrix id π = Q * R ∧
    ∀ (i : Fin m) (j k : Fin n), (i : ℕ) = (j : ℕ) → (j : ℕ) ≤ (k : ℕ) →
      (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ (i : ℕ) ≤ (r : ℕ)), ‖R r k‖ ^ 2) ≤ ‖R i j‖ ^ 2

/-- Definitional unfolding of `Matrix.IsColPivotedQR`. -/
theorem isColPivotedQR_def (A : Matrix (Fin m) (Fin n) 𝕜) (π : Equiv.Perm (Fin n))
    (Q : Matrix (Fin m) (Fin m) 𝕜) (R : Matrix (Fin m) (Fin n) 𝕜) :
    A.IsColPivotedQR π Q R ↔
      Q ∈ unitaryGroup (Fin m) 𝕜 ∧
        R.IsUpperTrapezoidal ∧
        (∀ (i : Fin m) (j : Fin n), (i : ℕ) = (j : ℕ) → 0 ≤ R i j) ∧
        A.submatrix id π = Q * R ∧
        ∀ (i : Fin m) (j k : Fin n), (i : ℕ) = (j : ℕ) → (j : ℕ) ≤ (k : ℕ) →
          (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ (i : ℕ) ≤ (r : ℕ)), ‖R r k‖ ^ 2) ≤
            ‖R i j‖ ^ 2 := by
  rfl

/-- Simplification characterization of `Matrix.IsColPivotedQR`. -/
@[simp, grind =]
theorem isColPivotedQR_iff {A : Matrix (Fin m) (Fin n) 𝕜} {π : Equiv.Perm (Fin n)}
    {Q : Matrix (Fin m) (Fin m) 𝕜} {R : Matrix (Fin m) (Fin n) 𝕜} :
    A.IsColPivotedQR π Q R ↔
      Q ∈ unitaryGroup (Fin m) 𝕜 ∧
        R.IsUpperTrapezoidal ∧
        (∀ (i : Fin m) (j : Fin n), (i : ℕ) = (j : ℕ) → 0 ≤ R i j) ∧
        A.submatrix id π = Q * R ∧
        ∀ (i : Fin m) (j k : Fin n), (i : ℕ) = (j : ℕ) → (j : ℕ) ≤ (k : ℕ) →
          (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ (i : ℕ) ≤ (r : ℕ)), ‖R r k‖ ^ 2) ≤
            ‖R i j‖ ^ 2 := by
  rfl

section RectProps

variable {A : Matrix (Fin m) (Fin n) 𝕜} {π : Equiv.Perm (Fin n)}
  {Q : Matrix (Fin m) (Fin m) 𝕜} {R : Matrix (Fin m) (Fin n) 𝕜}

/-- Unitary group membership of `Q` in `A.IsColPivotedQR π Q R`. -/
theorem IsColPivotedQR.unitary_mem (h : A.IsColPivotedQR π Q R) : Q ∈ unitaryGroup (Fin m) 𝕜 := h.1

/-- Upper trapezoidality of `R` in `A.IsColPivotedQR π Q R`. -/
theorem IsColPivotedQR.isUpperTrapezoidal (h : A.IsColPivotedQR π Q R) : R.IsUpperTrapezoidal :=
  h.2.1

/-- Nonnegativity of diagonal entries of `R` in `A.IsColPivotedQR π Q R`. -/
theorem IsColPivotedQR.diag_nonneg (h : A.IsColPivotedQR π Q R) (i : Fin m) (j : Fin n)
    (hij : (i : ℕ) = (j : ℕ)) : 0 ≤ R i j := h.2.2.1 i j hij

/-- Submatrix factorization identity `A.submatrix id π = Q * R`. -/
theorem IsColPivotedQR.submatrix_eq (h : A.IsColPivotedQR π Q R) : A.submatrix id π = Q * R :=
  h.2.2.2.1

/-- Permutation-matrix product form `A * (π⁻¹).permMatrix 𝕜 = Q * R` of `A.IsColPivotedQR π Q R`. -/
theorem IsColPivotedQR.mul_perm_eq (h : A.IsColPivotedQR π Q R) :
    A * (π⁻¹).permMatrix 𝕜 = Q * R := by rw [← submatrix_id_perm_eq_mul_permMatrix, h.submatrix_eq]

/-- Golub dominant-tail column inequality of `A.IsColPivotedQR π Q R`. -/
theorem IsColPivotedQR.tail_norm_sq_le (h : A.IsColPivotedQR π Q R) (i : Fin m) (j k : Fin n)
    (hij : (i : ℕ) = (j : ℕ)) (hjk : (j : ℕ) ≤ (k : ℕ)) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ (i : ℕ) ≤ (r : ℕ)), ‖R r k‖ ^ 2) ≤ ‖R i j‖ ^ 2 :=
  h.2.2.2.2 i j k hij hjk

/-- Every entry `R r k` in the trailing block `(i : ℕ) ≤ (r : ℕ)`, `(j : ℕ) ≤ (k : ℕ)` satisfies
`‖R r k‖ ≤ ‖R i j‖` when `(i : ℕ) = (j : ℕ)`. -/
theorem IsColPivotedQR.norm_entry_le_diag (h : A.IsColPivotedQR π Q R) {i r : Fin m} {j k : Fin n}
    (hij : (i : ℕ) = (j : ℕ)) (hjk : (j : ℕ) ≤ (k : ℕ)) (hir : (i : ℕ) ≤ (r : ℕ)) :
    ‖R r k‖ ≤ ‖R i j‖ := by
  have hmem : r ∈ Finset.univ.filter (fun s : Fin m ↦ (i : ℕ) ≤ (s : ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ r, hir⟩
  have hsq : ‖R r k‖ ^ 2 ≤ ‖R i j‖ ^ 2 :=
    (Finset.single_le_sum (fun s _ ↦ sq_nonneg ‖R s k‖) hmem).trans
      (h.tail_norm_sq_le i j k hij hjk)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Pivot monotonicity**: diagonal pivot norms of `R` are antitone (`‖R k₂ k₂‖ ≤ ‖R k₁ k₁‖` for
`k₁ ≤ k₂ < min m n`). -/
theorem IsColPivotedQR.norm_diag_antitone (h : A.IsColPivotedQR π Q R) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hk₂m : k₂ < m) (hk₂n : k₂ < n) :
    ‖R ⟨k₂, hk₂m⟩ ⟨k₂, hk₂n⟩‖ ≤
      ‖R ⟨k₁, lt_of_le_of_lt hk hk₂m⟩ ⟨k₁, lt_of_le_of_lt hk hk₂n⟩‖ :=
  h.norm_entry_le_diag rfl hk hk

/-- **Rank preservation**: in any Golub column-pivoted QR factorization `A.IsColPivotedQR π Q R`,
`A.rank = R.rank`. -/
theorem IsColPivotedQR.rank_eq (h : A.IsColPivotedQR π Q R) : A.rank = R.rank := by
  have hQR_A : A = Q * (R * π.permMatrix 𝕜) := by
    calc A = (A.submatrix id π).submatrix id π.symm := by ext i j; simp
      _ = (Q * R).submatrix id π.symm := by rw [h.submatrix_eq]
      _ = Q * R.submatrix id π.symm := by ext i j; simp [Matrix.mul_apply]
      _ = Q * (R * π.permMatrix 𝕜) := by
        rw [← Equiv.Perm.inv_def, submatrix_id_perm_eq_mul_permMatrix, inv_inv]
  have hQA_R : R = Qᴴ * (A * (π⁻¹).permMatrix 𝕜) := by
    rw [h.mul_perm_eq, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.mp h.unitary_mem, Matrix.one_mul]
  exact le_antisymm (hQR_A ▸ (rank_mul_le_right Q _).trans (rank_mul_le_left R _))
    (hQA_R ▸ (rank_mul_le_right Qᴴ _).trans (rank_mul_le_left A _))

/-- **Rank revelation (trailing submatrix vanishing)**: if `R ⟨r, hr_m⟩ ⟨r, hr_n⟩ = 0`, then
`R i k = 0` for all `i : Fin m` and `k : Fin n` with `r ≤ (i : ℕ)` and `r ≤ (k : ℕ)`. -/
theorem IsColPivotedQR.eq_zero_of_diag_eq_zero (h : A.IsColPivotedQR π Q R) {r : ℕ}
    {hr_m : r < m} {hr_n : r < n} (hzero : R ⟨r, hr_m⟩ ⟨r, hr_n⟩ = 0) {i : Fin m} {k : Fin n}
    (hi : r ≤ (i : ℕ)) (hk : r ≤ (k : ℕ)) : R i k = 0 := by
  have hle : ‖R i k‖ ≤ 0 := by
    simpa [hzero] using h.norm_entry_le_diag (i := ⟨r, hr_m⟩) (j := ⟨r, hr_n⟩) rfl hk hi
  exact norm_le_zero_iff.mp hle

/-- If `R ⟨r, hr_m⟩ ⟨r, hr_n⟩ = 0`, then every row `i` of `R` with `r ≤ (i : ℕ)` vanishes
identically across all columns `k : Fin n`. -/
theorem IsColPivotedQR.row_eq_zero_of_diag_eq_zero (h : A.IsColPivotedQR π Q R) {r : ℕ}
    {hr_m : r < m} {hr_n : r < n} (hzero : R ⟨r, hr_m⟩ ⟨r, hr_n⟩ = 0) {i : Fin m}
    (hi : r ≤ (i : ℕ)) (k : Fin n) : R i k = 0 := by
  rcases lt_or_ge (k : ℕ) r with hlt | hge
  · exact isUpperTrapezoidal_iff.mp h.isUpperTrapezoidal i k (lt_of_lt_of_le hlt hi)
  · exact h.eq_zero_of_diag_eq_zero hzero hi hge

/-- **Rank revelation**: if the `r`-th diagonal pivot `R ⟨r, hr_m⟩ ⟨r, hr_n⟩` vanishes, then
`A.rank ≤ r`. -/
theorem IsColPivotedQR.rank_le_of_diag_eq_zero (h : A.IsColPivotedQR π Q R) {r : ℕ}
    {hr_m : r < m} {hr_n : r < n} (hzero : R ⟨r, hr_m⟩ ⟨r, hr_n⟩ = 0) : A.rank ≤ r := by
  let E : Matrix (Fin m) (Fin r) 𝕜 := of fun i t ↦ if (i : ℕ) = (t : ℕ) then 1 else 0
  let U : Matrix (Fin r) (Fin n) 𝕜 := R.submatrix (Fin.castLE hr_m.le) id
  have hR_fac : R = E * U := by
    ext i k; rw [Matrix.mul_apply]
    rcases lt_or_ge (i : ℕ) r with hlt | hge
    · rw [Finset.sum_eq_single ⟨i, hlt⟩]
      · simp [E, U]
      · intro t _ ht; simp [E, show (i : ℕ) ≠ (t : ℕ) from fun heq ↦ ht (Fin.ext heq.symm)]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    · rw [h.row_eq_zero_of_diag_eq_zero hzero hge k, eq_comm]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      simp [E, ne_of_gt (lt_of_lt_of_le t.isLt hge)]
  rw [h.rank_eq, hR_fac]
  exact (rank_mul_le_left E U).trans (by simpa using E.rank_le_card_width)

/-- Contrapositive rank revelation: every pivot index `k < A.rank` is strictly positive in `𝕜`. -/
theorem IsColPivotedQR.diag_pos_of_lt_rank (h : A.IsColPivotedQR π Q R) {k : ℕ}
    (hk : k < A.rank) :
    0 < R ⟨k, lt_of_lt_of_le hk (by simpa using A.rank_le_card_height)⟩
      ⟨k, lt_of_lt_of_le hk (by simpa using A.rank_le_card_width)⟩ := by
  have hkm : k < m := lt_of_lt_of_le hk (by simpa using A.rank_le_card_height)
  have hkn : k < n := lt_of_lt_of_le hk (by simpa using A.rank_le_card_width)
  refine lt_of_le_of_ne (h.diag_nonneg ⟨k, hkm⟩ ⟨k, hkn⟩ rfl) fun hzero ↦
    not_le_of_gt hk (h.rank_le_of_diag_eq_zero hzero.symm)
end RectProps

/-- For a square matrix `A : Matrix (Fin q) (Fin q) 𝕜`, `R` is upper triangular. -/
theorem IsColPivotedQR.isUpperTriangular {A : Matrix (Fin q) (Fin q) 𝕜} {π : Equiv.Perm (Fin q)}
    {Q R : Matrix (Fin q) (Fin q) 𝕜} (h : A.IsColPivotedQR π Q R) : R.IsUpperTriangular :=
  isUpperTrapezoidal_iff_isUpperTriangular.mp h.isUpperTrapezoidal

private lemma norm_det_eq_one_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι 𝕜} (hU : U ∈ unitaryGroup ι 𝕜) : ‖U.det‖ = 1 := by
  have hdet : star U.det * U.det = 1 := by
    rw [← det_conjTranspose, ← det_mul, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.mp hU, det_one]
  have hnorm : ‖U.det‖ * ‖U.det‖ = 1 := by simpa [norm_mul, norm_star] using congrArg norm hdet
  nlinarith [norm_nonneg U.det]

private lemma norm_intCast_sign_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) : ‖(Equiv.Perm.sign σ : 𝕜)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

/-- **Square determinant-product identity**: for `A : Matrix (Fin q) (Fin q) 𝕜` with
`A.IsColPivotedQR π Q R`, `‖A.det‖ = ∏ k : Fin q, ‖R k k‖`. -/
theorem IsColPivotedQR.norm_det_eq_prod_diag {A : Matrix (Fin q) (Fin q) 𝕜}
    {π : Equiv.Perm (Fin q)} {Q R : Matrix (Fin q) (Fin q) 𝕜}
    (h : A.IsColPivotedQR π Q R) : ‖A.det‖ = ∏ k : Fin q, ‖R k k‖ := by
  have hdet := congrArg Matrix.det h.mul_perm_eq
  rw [det_mul, det_mul, det_permutation, det_of_isUpperTriangular h.isUpperTriangular] at hdet
  have hnorm := congrArg norm hdet
  rw [norm_mul, norm_mul, norm_intCast_sign_eq_one, mul_one,
    norm_det_eq_one_of_mem_unitaryGroup h.unitary_mem, one_mul, norm_prod] at hnorm
  exact hnorm
end GolubPivotedQR

section GolubPivotedQRReal
variable {m n q : ℕ}

/-- Over `ℝ`, diagonal pivot absolute values of `R` are antitone (`|R k₂ k₂| ≤ |R k₁ k₁|`). -/
theorem IsColPivotedQR.abs_diag_antitone {A : Matrix (Fin m) (Fin n) ℝ} {π : Equiv.Perm (Fin n)}
    {Q : Matrix (Fin m) (Fin m) ℝ} {R : Matrix (Fin m) (Fin n) ℝ}
    (h : A.IsColPivotedQR π Q R) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hk₂m : k₂ < m) (hk₂n : k₂ < n) :
    |R ⟨k₂, hk₂m⟩ ⟨k₂, hk₂n⟩| ≤
      |R ⟨k₁, lt_of_le_of_lt hk hk₂m⟩ ⟨k₁, lt_of_le_of_lt hk hk₂n⟩| := by
  simpa only [Real.norm_eq_abs] using h.norm_diag_antitone hk hk₂m hk₂n

/-- Over `ℝ`, diagonal pivots of `R` are nonnegative and antitone (`R k₂ k₂ ≤ R k₁ k₁`). -/
theorem IsColPivotedQR.real_diag_antitone {A : Matrix (Fin m) (Fin n) ℝ} {π : Equiv.Perm (Fin n)}
    {Q : Matrix (Fin m) (Fin m) ℝ} {R : Matrix (Fin m) (Fin n) ℝ}
    (h : A.IsColPivotedQR π Q R) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hk₂m : k₂ < m) (hk₂n : k₂ < n) :
    R ⟨k₂, hk₂m⟩ ⟨k₂, hk₂n⟩ ≤
      R ⟨k₁, lt_of_le_of_lt hk hk₂m⟩ ⟨k₁, lt_of_le_of_lt hk hk₂n⟩ := by
  have h₁ := abs_of_nonneg (h.diag_nonneg ⟨k₁, lt_of_le_of_lt hk hk₂m⟩
    ⟨k₁, lt_of_le_of_lt hk hk₂n⟩ rfl)
  have h₂ := abs_of_nonneg (h.diag_nonneg ⟨k₂, hk₂m⟩ ⟨k₂, hk₂n⟩ rfl)
  linarith [h.abs_diag_antitone hk hk₂m hk₂n]

/-- Over `ℝ`, for a square matrix `A : Matrix (Fin q) (Fin q) ℝ`, `|A.det| = ∏ k : Fin q, |R k k|`.
-/
theorem IsColPivotedQR.abs_det_eq_prod_abs_diag {A : Matrix (Fin q) (Fin q) ℝ}
    {π : Equiv.Perm (Fin q)} {Q R : Matrix (Fin q) (Fin q) ℝ}
    (h : A.IsColPivotedQR π Q R) : |A.det| = ∏ k : Fin q, |R k k| := by
  simpa only [Real.norm_eq_abs] using h.norm_det_eq_prod_diag

/-- Over `ℝ`, for a square matrix `A : Matrix (Fin q) (Fin q) ℝ`, `|A.det| = ∏ k : Fin q, R k k`. -/
theorem IsColPivotedQR.abs_det_eq_prod_diag_real {A : Matrix (Fin q) (Fin q) ℝ}
    {π : Equiv.Perm (Fin q)} {Q R : Matrix (Fin q) (Fin q) ℝ}
    (h : A.IsColPivotedQR π Q R) : |A.det| = ∏ k : Fin q, R k k := by
  rw [h.abs_det_eq_prod_abs_diag]
  exact Finset.prod_congr rfl fun k _ ↦ abs_of_nonneg (h.diag_nonneg k k rfl)

/-- Over `ℝ`, `(Aᵀ * A).det = |A.det| ^ 2 = ∏ k : Fin q, (R k k) ^ 2` for `A.IsColPivotedQR π Q R`.
-/
theorem IsColPivotedQR.det_transpose_mul_self_eq_prod_sq {A : Matrix (Fin q) (Fin q) ℝ}
    {π : Equiv.Perm (Fin q)} {Q R : Matrix (Fin q) (Fin q) ℝ} (h : A.IsColPivotedQR π Q R) :
    (Aᵀ * A).det = |A.det| ^ 2 ∧ (Aᵀ * A).det = ∏ k : Fin q, (R k k) ^ 2 := by
  have hsq : (Aᵀ * A).det = |A.det| ^ 2 := by rw [det_mul, det_transpose, sq_abs, sq]
  exact ⟨hsq, by rw [hsq, h.abs_det_eq_prod_diag_real, Finset.prod_pow]⟩
end GolubPivotedQRReal

/-! ### 2. Constructive existence of Golub column-pivoted QR factorizations -/

section Existence

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Unitary matrix-vector multiplication preserves squared Euclidean coordinate sums:
`∑ r, ‖(U *ᵥ v) r‖ ^ 2 = ∑ r, ‖v r‖ ^ 2` whenever `U ∈ unitaryGroup ι 𝕜`. -/
theorem sum_norm_sq_mulVec_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι 𝕜} (hU : U ∈ unitaryGroup ι 𝕜) (v : ι → 𝕜) :
    (∑ r : ι, ‖(U *ᵥ v) r‖ ^ 2) = ∑ r : ι, ‖v r‖ ^ 2 := by
  apply RCLike.ofReal_injective (K := 𝕜)
  have hnorm_inner : ∀ w : ι → 𝕜,
      ((∑ r : ι, ‖w r‖ ^ 2 : ℝ) : 𝕜) = star w ⬝ᵥ w := fun w ↦ by
    rw [RCLike.ofReal_sum, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
  rw [hnorm_inner, hnorm_inner, star_mulVec, dotProduct_mulVec, vecMul_vecMul,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hU, vecMul_one]

private def liftUnitaryZero {m : ℕ} (U : Matrix (Fin m) (Fin m) 𝕜) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U i' j') j) i

@[simp] private lemma liftUnitaryZero_zero_zero {m : ℕ} (U : Matrix (Fin m) (Fin m) 𝕜) :
    liftUnitaryZero U 0 0 = 1 := rfl

@[simp] private lemma liftUnitaryZero_zero_succ {m : ℕ} (U : Matrix (Fin m) (Fin m) 𝕜) (j : Fin m) :
    liftUnitaryZero U 0 j.succ = 0 := rfl

@[simp] private lemma liftUnitaryZero_succ_zero {m : ℕ} (U : Matrix (Fin m) (Fin m) 𝕜) (i : Fin m) :
    liftUnitaryZero U i.succ 0 = 0 := rfl

@[simp] private lemma liftUnitaryZero_succ_succ {m : ℕ} (U : Matrix (Fin m) (Fin m) 𝕜)
    (i j : Fin m) : liftUnitaryZero U i.succ j.succ = U i j := rfl

private lemma liftUnitaryZero_conjTranspose {m : ℕ} (U : Matrix (Fin m) (Fin m) 𝕜) :
    (liftUnitaryZero U)ᴴ = liftUnitaryZero Uᴴ := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp

private lemma liftUnitaryZero_mul {m : ℕ} (U V : Matrix (Fin m) (Fin m) 𝕜) :
    liftUnitaryZero U * liftUnitaryZero V = liftUnitaryZero (U * V) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.mul_apply]

private lemma liftUnitaryZero_one {m : ℕ} : liftUnitaryZero (1 : Matrix (Fin m) (Fin m) 𝕜) = 1 := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

private lemma liftUnitaryZero_mem_unitaryGroup {m : ℕ} {U : Matrix (Fin m) (Fin m) 𝕜}
    (hU : U ∈ unitaryGroup (Fin m) 𝕜) : liftUnitaryZero U ∈ unitaryGroup (Fin (m + 1)) 𝕜 := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, liftUnitaryZero_conjTranspose,
    liftUnitaryZero_mul, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hU, liftUnitaryZero_one]

private def liftPermZero {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun j ↦ (σ j).succ)
  invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
  left_inv j := by cases j using Fin.cases <;> simp
  right_inv j := by cases j using Fin.cases <;> simp

@[simp] private lemma liftPermZero_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    liftPermZero σ 0 = 0 := rfl

@[simp] private lemma liftPermZero_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    liftPermZero σ j.succ = (σ j).succ := rfl

/-- **Existence of Golub column-pivoted QR factorization**: every rectangular matrix
`A : Matrix (Fin m) (Fin n) 𝕜` over `ℝ` or `ℂ` admits a column permutation `π`, a unitary factor
`Q ∈ unitaryGroup (Fin m) 𝕜`, and an upper-trapezoidal factor `R` satisfying
`A.IsColPivotedQR π Q R`. -/
theorem exists_colPivoted_qr {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ (π : Equiv.Perm (Fin n)) (Q : Matrix (Fin m) (Fin m) 𝕜) (R : Matrix (Fin m) (Fin n) 𝕜),
      A.IsColPivotedQR π Q R := by
  classical
  induction n generalizing m with
  | zero =>
    exact ⟨1, 1, A, Submonoid.one_mem _, isUpperTrapezoidal_iff.mpr fun _ j ↦ Fin.elim0 j,
      fun _ j ↦ Fin.elim0 j, by simp, fun _ j ↦ Fin.elim0 j⟩
  | succ n ih =>
    cases m with
    | zero =>
      exact ⟨1, 1, A, Submonoid.one_mem _, isUpperTrapezoidal_iff.mpr fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, by simp, fun i ↦ Fin.elim0 i⟩
    | succ m =>
      obtain ⟨p, -, hp_max⟩ := Finset.exists_max_image Finset.univ
        (fun j : Fin (n + 1) ↦ ∑ r : Fin (m + 1), ‖A r j‖ ^ 2) Finset.univ_nonempty
      let τ₀ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 p
      let A₀ : Matrix (Fin (m + 1)) (Fin (n + 1)) 𝕜 := A.submatrix id τ₀
      obtain ⟨U₀, hU₀, R₀, hR₀_trap, hR₀_diag, hC₀⟩ :=
        exists_qr_factorization (of fun i (_ : Fin 1) ↦ A₀ i 0)
      let M : Matrix (Fin (m + 1)) (Fin (n + 1)) 𝕜 := U₀ᴴ * A₀
      have hM_col0 : ∀ i : Fin (m + 1), M i 0 = R₀ i 0 := fun i ↦ by
        have hUR : U₀ᴴ * (of fun r (_ : Fin 1) ↦ A₀ r 0) = R₀ := by
          rw [hC₀, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
            mem_unitaryGroup_iff'.mp hU₀, Matrix.one_mul]
        simpa [M, Matrix.mul_apply] using congrFun (congrFun hUR i) 0
      let B₁ : Matrix (Fin m) (Fin n) 𝕜 := of fun i j ↦ M i.succ j.succ
      obtain ⟨π₁, Q₁, R₁, hB₁⟩ := ih B₁
      let π : Equiv.Perm (Fin (n + 1)) := (liftPermZero π₁).trans τ₀
      let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := U₀ * liftUnitaryZero Q₁
      have hQ : Q ∈ unitaryGroup (Fin (m + 1)) 𝕜 :=
        Submonoid.mul_mem _ hU₀ (liftUnitaryZero_mem_unitaryGroup hB₁.unitary_mem)
      let R : Matrix (Fin (m + 1)) (Fin (n + 1)) 𝕜 := Qᴴ * A.submatrix id π
      have hR_eq : R = (liftUnitaryZero Q₁)ᴴ * M.submatrix id (liftPermZero π₁) := by
        have hsub : A.submatrix id π = A₀.submatrix id (liftPermZero π₁) := by ext i j; rfl
        have hUM : U₀ᴴ * A₀.submatrix id (liftPermZero π₁) = M.submatrix id (liftPermZero π₁) := by
          ext i j; simp [M, Matrix.mul_apply]
        calc R = ((liftUnitaryZero Q₁)ᴴ * U₀ᴴ) * A₀.submatrix id (liftPermZero π₁) := by
              simp [R, Q, hsub, conjTranspose_mul]
          _ = (liftUnitaryZero Q₁)ᴴ * M.submatrix id (liftPermZero π₁) := by
              rw [Matrix.mul_assoc, hUM]
      have hR_00 : R 0 0 = R₀ 0 0 := by
        rw [hR_eq, liftUnitaryZero_conjTranspose, Matrix.mul_apply, Fin.sum_univ_succ]
        simp [hM_col0]
      have hR₀_succ : ∀ x : Fin m, R₀ x.succ 0 = 0 := fun x ↦
        isUpperTrapezoidal_iff.mp hR₀_trap x.succ 0 (by simp)
      have hR_succ_0 : ∀ i : Fin m, R i.succ 0 = 0 := fun i ↦ by
        rw [hR_eq, liftUnitaryZero_conjTranspose, Matrix.mul_apply, Fin.sum_univ_succ]
        simp [hM_col0, hR₀_succ]
      have hR_succ_succ : ∀ (i : Fin m) (j : Fin n), R i.succ j.succ = R₁ i j := fun i j ↦ by
        have hQ₁R₁ : Q₁ᴴ * B₁.submatrix id π₁ = R₁ := by
          rw [hB₁.submatrix_eq, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
            mem_unitaryGroup_iff'.mp hB₁.unitary_mem, Matrix.one_mul]
        rw [← hQ₁R₁, hR_eq, liftUnitaryZero_conjTranspose, Matrix.mul_apply, Fin.sum_univ_succ]
        simp [B₁, Matrix.mul_apply]
      refine ⟨π, Q, R, hQ, isUpperTrapezoidal_iff.mpr fun i j hji ↦ ?_,
        fun i j hij ↦ ?_, ?_, fun i j k hij hjk ↦ ?_⟩
      · cases i using Fin.cases with
        | zero => simp at hji
        | succ i' =>
          cases j using Fin.cases with
          | zero => exact hR_succ_0 i'
          | succ j' =>
            rw [hR_succ_succ]
            exact isUpperTrapezoidal_iff.mp hB₁.isUpperTrapezoidal i' j'
              (Nat.succ_lt_succ_iff.mp hji)
      · cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => rw [hR_00]; exact hR₀_diag 0 0 rfl
          | succ _ => simp at hij
        | succ i' =>
          cases j using Fin.cases with
          | zero => simp at hij
          | succ j' => rw [hR_succ_succ]; exact hB₁.diag_nonneg i' j' (Nat.succ.inj hij)
      · dsimp [R]
        rw [← Matrix.mul_assoc, ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hQ, Matrix.one_mul]
      · cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero =>
            rw [Finset.sum_filter]
            simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte]
            have hQ_adj : Qᴴ ∈ unitaryGroup (Fin (m + 1)) 𝕜 := by
              rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_conjTranspose]
              exact mem_unitaryGroup_iff.mp hQ
            have hcol_norm : ∀ c : Fin (n + 1),
                (∑ r : Fin (m + 1), ‖R r c‖ ^ 2) = ∑ r : Fin (m + 1), ‖A r (π c)‖ ^ 2 := fun c ↦ by
              have hcol_eq : ∀ r : Fin (m + 1), R r c = (Qᴴ *ᵥ fun s ↦ A s (π c)) r := fun r ↦ by
                simp [R, mulVec, dotProduct, Matrix.mul_apply]
              simp_rw [hcol_eq]
              exact sum_norm_sq_mulVec_of_mem_unitaryGroup hQ_adj _
            have h0_norm : ‖R 0 0‖ ^ 2 = ∑ r : Fin (m + 1), ‖A r p‖ ^ 2 := by
              have hc0 := hcol_norm 0
              rw [Fin.sum_univ_succ] at hc0
              have htail0 : ∑ x : Fin m, ‖R x.succ 0‖ ^ 2 = 0 :=
                Finset.sum_eq_zero fun x _ ↦ by simp [hR_succ_0 x]
              have hπ0 : π 0 = p := by simp [π, τ₀]
              rw [htail0, add_zero, hπ0] at hc0
              exact hc0
            rw [hcol_norm k, h0_norm]
            exact hp_max (π k) (Finset.mem_univ _)
          | succ _ => simp at hij
        | succ i' =>
          cases j using Fin.cases with
          | zero => simp at hij
          | succ j' =>
            cases k using Fin.cases with
            | zero => simp at hjk
            | succ k' =>
              have hij' : (i' : ℕ) = (j' : ℕ) := Nat.succ.inj hij
              have hjk' : (j' : ℕ) ≤ (k' : ℕ) := Nat.succ_le_succ_iff.mp hjk
              have hsum_eq :
                  (∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ (i'.succ : ℕ) ≤ (r : ℕ)),
                    ‖R r k'.succ‖ ^ 2) =
                  ∑ r' ∈ Finset.univ.filter (fun r' : Fin m ↦ (i' : ℕ) ≤ (r' : ℕ)),
                    ‖R₁ r' k'‖ ^ 2 := by
                rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
                have h0_false : ¬ (i'.succ : ℕ) ≤ 0 := Nat.not_succ_le_zero _
                simp only [Fin.val_zero, h0_false, ↓reduceIte, zero_add]
                refine Finset.sum_congr rfl fun r' _ ↦ ?_
                simp [Fin.val_succ, hR_succ_succ]
              rw [hsum_eq, hR_succ_succ]
              exact hB₁.tail_norm_sq_le i' j' k' hij' hjk'

/-- **Thin Golub column-pivoted QR factorization**: when `n ≤ m`, every
`A : Matrix (Fin m) (Fin n) 𝕜` admits a column permutation `π`, an isometric-column factor
`Q₁ : Matrix (Fin m) (Fin n) 𝕜` (`Q₁.IsUnitaryCols`), and an upper-triangular factor
`R₁ : Matrix (Fin n) (Fin n) 𝕜` with nonnegative real diagonal entries such that
`A.submatrix id π = Q₁ * R₁`, `R₁` satisfies the Golub dominant-tail inequality, and `0 < R₁ j j`
for all `j : Fin n` whenever `A.rank = n`. -/
theorem exists_thin_colPivoted_qr {m n : ℕ} (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ (π : Equiv.Perm (Fin n)) (Q₁ : Matrix (Fin m) (Fin n) 𝕜) (R₁ : Matrix (Fin n) (Fin n) 𝕜),
      Q₁.IsUnitaryCols ∧ R₁.IsUpperTriangular ∧ (∀ j : Fin n, 0 ≤ R₁ j j) ∧
      A.submatrix id π = Q₁ * R₁ ∧
      (∀ j k : Fin n, (j : ℕ) ≤ (k : ℕ) →
        (∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ (j : ℕ) ≤ (r : ℕ)), ‖R₁ r k‖ ^ 2) ≤
          ‖R₁ j j‖ ^ 2) ∧
      (A.rank = n → ∀ j : Fin n, 0 < R₁ j j) := by
  obtain ⟨π, Q, R, hQR⟩ := exists_colPivoted_qr A
  let Q₁ : Matrix (Fin m) (Fin n) 𝕜 := Q.submatrix id (Fin.castLE hmn)
  let R₁ : Matrix (Fin n) (Fin n) 𝕜 := R.submatrix (Fin.castLE hmn) id
  have hQ₁ : Q₁.IsUnitaryCols := by
    rw [isUnitaryCols_iff]; ext i j
    have hQQ : (Qᴴ * Q) (Fin.castLE hmn i) (Fin.castLE hmn j) =
        (1 : Matrix (Fin m) (Fin m) 𝕜) (Fin.castLE hmn i) (Fin.castLE hmn j) := by
      rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hQR.unitary_mem]
    simpa only [Q₁, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq,
      Matrix.one_apply, Fin.castLE_inj] using hQQ
  have hR₁_tri : R₁.IsUpperTriangular := fun i j hji ↦
    isUpperTrapezoidal_iff.mp hQR.isUpperTrapezoidal (Fin.castLE hmn i) j (by simpa using hji)
  have hR₁_nonneg : ∀ j : Fin n, 0 ≤ R₁ j j := fun j ↦ hQR.diag_nonneg (Fin.castLE hmn j) j rfl
  have hA_eq : A.submatrix id π = Q₁ * R₁ := by
    rw [hQR.submatrix_eq]; ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
    have hsub : Finset.univ.image (Fin.castLE hmn) ⊆ (Finset.univ : Finset (Fin m)) :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hmn hab]; rfl
    · intro k _ hk
      have hkn : n ≤ (k : ℕ) := by
        by_contra hlt
        exact hk (Finset.mem_image.mpr ⟨⟨k, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
      rw [isUpperTrapezoidal_iff.mp hQR.isUpperTrapezoidal k j (lt_of_lt_of_le j.isLt hkn),
        mul_zero]
  refine ⟨π, Q₁, R₁, hQ₁, hR₁_tri, hR₁_nonneg, hA_eq, fun j k hjk ↦ ?_, fun hrank j ↦ ?_⟩
  · have hle_sum :
        (∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ (j : ℕ) ≤ (r : ℕ)), ‖R₁ r k‖ ^ 2) ≤
        ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ (j : ℕ) ≤ (r : ℕ)), ‖R r k‖ ^ 2 := by
      have himg : (Finset.univ.filter (fun r : Fin n ↦ (j : ℕ) ≤ (r : ℕ))).image
          (Fin.castLE hmn) ⊆ Finset.univ.filter (fun r : Fin m ↦ (j : ℕ) ≤ (r : ℕ)) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
      calc (∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ (j : ℕ) ≤ (r : ℕ)), ‖R₁ r k‖ ^ 2)
          = ∑ x ∈ (Finset.univ.filter (fun r : Fin n ↦ (j : ℕ) ≤ (r : ℕ))).image (Fin.castLE hmn),
              ‖R x k‖ ^ 2 := by
            rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hmn hab]; rfl
        _ ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ (j : ℕ) ≤ (r : ℕ)), ‖R r k‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ sq_nonneg _
    exact hle_sum.trans (hQR.tail_norm_sq_le (Fin.castLE hmn j) j k rfl hjk)
  · exact hQR.diag_pos_of_lt_rank (by omega)

end Existence

/-! ### 3. Subset-selection pivoted QR on `Mᵀ` -/

section SubsetPivotedQR

/-- Prefix row-index embedding `Fin q_a ↪ Fin n_s` induced by `hq : q_a ≤ n_s` and a permutation
`π : Equiv.Perm (Fin n_s)`, mapping `j ↦ π (Fin.castLE hq j)`. -/
def pivotedRowEmbed {n_s q_a : ℕ} (hq : q_a ≤ n_s) (π : Equiv.Perm (Fin n_s)) :
    Fin q_a ↪ Fin n_s :=
  (Fin.castLEEmb hq).trans π.toEmbedding

/-- Definitional expansion of `Matrix.pivotedRowEmbed`. -/
theorem pivotedRowEmbed_def {n_s q_a : ℕ} (hq : q_a ≤ n_s) (π : Equiv.Perm (Fin n_s)) :
    pivotedRowEmbed hq π = (Fin.castLEEmb hq).trans π.toEmbedding := by rfl

/-- Evaluation formula for `Matrix.pivotedRowEmbed`. -/
@[simp, grind =] theorem pivotedRowEmbed_apply {n_s q_a : ℕ} (hq : q_a ≤ n_s)
    (π : Equiv.Perm (Fin n_s)) (j : Fin q_a) : pivotedRowEmbed hq π j = π (Fin.castLE hq j) := by
  rfl

/-- Nested prefix compatibility of `Matrix.pivotedRowEmbed` for `q ≤ q_a ≤ n_s`. -/
theorem pivotedRowEmbed_prefix {n_s q_a q : ℕ} (hq_le : q ≤ q_a) (hq : q_a ≤ n_s)
    (π : Equiv.Perm (Fin n_s)) :
    pivotedRowEmbed (hq_le.trans hq) π = (Fin.castLEEmb hq_le).trans (pivotedRowEmbed hq π) := by
  ext j; simp

/-- Restricting `M.rowSubmatrix (pivotedRowEmbed hq π)` to its leading `q ≤ q_a` rows yields
`M.rowSubmatrix (pivotedRowEmbed (hq_le.trans hq) π)`. -/
theorem rowSubmatrix_pivotedRowEmbed_prefix {n_s r q_a q : ℕ} (M : Matrix (Fin n_s) (Fin r) ℝ)
    (hq_le : q ≤ q_a) (hq : q_a ≤ n_s) (π : Equiv.Perm (Fin n_s)) :
    M.rowSubmatrix (pivotedRowEmbed (hq_le.trans hq) π) =
      (M.rowSubmatrix (pivotedRowEmbed hq π)).rowSubmatrix (Fin.castLEEmb hq_le) := by ext j k; simp

section TransposeSelect
variable {n_s r q_a : ℕ} {M : Matrix (Fin n_s) (Fin r) ℝ} {π : Equiv.Perm (Fin n_s)}
  {Q : Matrix (Fin r) (Fin r) ℝ} {R : Matrix (Fin r) (Fin n_s) ℝ}

/-- Selected-column QR factorization `Mᵀ * colSelectMatrix (Fin n_s) (pivotedRowEmbed hq π) =
Q * R.submatrix id (Fin.castLE hq)` induced by `Mᵀ.IsColPivotedQR π Q R`. -/
theorem IsColPivotedQR.mul_colSelectMatrix_pivotedRowEmbed
    (h : Mᵀ.IsColPivotedQR π Q R) (hq : q_a ≤ n_s) :
    Mᵀ * colSelectMatrix (Fin n_s) (pivotedRowEmbed hq π) =
      Q * R.submatrix id (Fin.castLE hq) := by
  rw [mul_colSelectMatrix_transpose]; ext i j
  simpa [Matrix.mul_apply] using congrFun (congrFun h.submatrix_eq i) (Fin.castLE hq j)

/-- Transpose row-selection QR identity `((colSelectMatrix (Fin n_s) σ)ᵀ * M)ᵀ = Q * R_a` for
`σ = pivotedRowEmbed hq π` and `R_a = R.submatrix id (Fin.castLE hq)`. -/
theorem IsColPivotedQR.transpose_mul_colSelectMatrix_pivotedRowEmbed
    (h : Mᵀ.IsColPivotedQR π Q R) (hq : q_a ≤ n_s) :
    ((colSelectMatrix (Fin n_s) (pivotedRowEmbed hq π))ᵀ * M)ᵀ =
      Q * R.submatrix id (Fin.castLE hq) := by
  rw [transpose_mul, transpose_transpose]; exact h.mul_colSelectMatrix_pivotedRowEmbed hq

/-- Row-submatrix transpose QR identity `(M.rowSubmatrix (pivotedRowEmbed hq π))ᵀ = Q * R_a`. -/
theorem IsColPivotedQR.transpose_rowSubmatrix_pivotedRowEmbed
    (h : Mᵀ.IsColPivotedQR π Q R) (hq : q_a ≤ n_s) :
    (M.rowSubmatrix (pivotedRowEmbed hq π))ᵀ = Q * R.submatrix id (Fin.castLE hq) := by
  rw [← mul_colSelectMatrix_transpose]; exact h.mul_colSelectMatrix_pivotedRowEmbed hq

/-- Orthogonal group membership `Q ∈ orthogonalGroup (Fin r) ℝ` from `Mᵀ.IsColPivotedQR π Q R`. -/
theorem IsColPivotedQR.orthogonal_mem (h : Mᵀ.IsColPivotedQR π Q R) :
    Q ∈ orthogonalGroup (Fin r) ℝ := h.unitary_mem
end TransposeSelect

section CastLEBlock
variable {n_s r q_a : ℕ} {A : Matrix (Fin r) (Fin n_s) ℝ} {π : Equiv.Perm (Fin n_s)}
  {Q : Matrix (Fin r) (Fin r) ℝ} {R : Matrix (Fin r) (Fin n_s) ℝ}

/-- Upper trapezoidality of the leading `r × q_a` block `R.submatrix id (Fin.castLE hq)`. -/
theorem IsColPivotedQR.isUpperTrapezoidal_submatrix_castLE
    (h : A.IsColPivotedQR π Q R) (hq : q_a ≤ n_s) :
    (R.submatrix id (Fin.castLE hq)).IsUpperTrapezoidal :=
  isUpperTrapezoidal_iff.mpr fun i j hji ↦
    isUpperTrapezoidal_iff.mp h.isUpperTrapezoidal i (Fin.castLE hq j) (by simpa using hji)

/-- Nonnegativity of diagonal entries of `R.submatrix id (Fin.castLE hq)`. -/
theorem IsColPivotedQR.diag_nonneg_submatrix_castLE
    (h : A.IsColPivotedQR π Q R) (hq : q_a ≤ n_s) (i : Fin r) (j : Fin q_a)
    (hij : (i : ℕ) = (j : ℕ)) : 0 ≤ R.submatrix id (Fin.castLE hq) i j :=
  h.diag_nonneg i (Fin.castLE hq j) (by simpa using hij)

/-- Descending absolute diagonal entries of `R.submatrix id (Fin.castLE hq)`. -/
theorem IsColPivotedQR.abs_diag_antitone_submatrix_castLE
    (h : A.IsColPivotedQR π Q R) (hq : q_a ≤ n_s) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hk₂r : k₂ < r) (hk₂q : k₂ < q_a) :
    |R.submatrix id (Fin.castLE hq) ⟨k₂, hk₂r⟩ ⟨k₂, hk₂q⟩| ≤
      |R.submatrix id (Fin.castLE hq) ⟨k₁, lt_of_le_of_lt hk hk₂r⟩
        ⟨k₁, lt_of_le_of_lt hk hk₂q⟩| := h.abs_diag_antitone hk hk₂r (lt_of_lt_of_le hk₂q hq)

/-- Descending real diagonal entries of `R.submatrix id (Fin.castLE hq)`. -/
theorem IsColPivotedQR.real_diag_antitone_submatrix_castLE
    (h : A.IsColPivotedQR π Q R) (hq : q_a ≤ n_s) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hk₂r : k₂ < r) (hk₂q : k₂ < q_a) :
    R.submatrix id (Fin.castLE hq) ⟨k₂, hk₂r⟩ ⟨k₂, hk₂q⟩ ≤
      R.submatrix id (Fin.castLE hq) ⟨k₁, lt_of_le_of_lt hk hk₂r⟩
        ⟨k₁, lt_of_le_of_lt hk hk₂q⟩ := h.real_diag_antitone hk hk₂r (lt_of_lt_of_le hk₂q hq)

/-- Truncated Golub dominant-tail column inequality on `R.submatrix id (Fin.castLE hq)`. -/
theorem IsColPivotedQR.tail_norm_sq_le_submatrix_castLE
    (h : A.IsColPivotedQR π Q R) (hq : q_a ≤ n_s) (i : Fin r) (j k : Fin q_a)
    (hij : (i : ℕ) = (j : ℕ)) (hjk : (j : ℕ) ≤ (k : ℕ)) :
    (∑ s ∈ Finset.univ.filter (fun s : Fin r ↦ (i : ℕ) ≤ (s : ℕ)),
      ‖R.submatrix id (Fin.castLE hq) s k‖ ^ 2) ≤ ‖R.submatrix id (Fin.castLE hq) i j‖ ^ 2 :=
  h.tail_norm_sq_le i (Fin.castLE hq j) (Fin.castLE hq k) (by simpa using hij) (by simpa using hjk)

/-- When `q_a = r` (`hr : r ≤ n_s`), `R.submatrix id (Fin.castLE hr)` is upper triangular. -/
theorem IsColPivotedQR.isUpperTriangular_submatrix_castLE
    (h : A.IsColPivotedQR π Q R) (hr : r ≤ n_s) :
    (R.submatrix id (Fin.castLE hr)).IsUpperTriangular :=
  isUpperTrapezoidal_iff_isUpperTriangular.mp (h.isUpperTrapezoidal_submatrix_castLE hr)
end CastLEBlock

section SquareCore
variable {n_s r : ℕ} {M : Matrix (Fin n_s) (Fin r) ℝ} {π : Equiv.Perm (Fin n_s)}
  {Q : Matrix (Fin r) (Fin r) ℝ} {R : Matrix (Fin r) (Fin n_s) ℝ}

/-- Square `r × r` subset-selection determinant identity
`|(P_a * M).det| = ∏ k : Fin r, |R_a k k|` for `P_a = (colSelectMatrix (Fin n_s) σ)ᵀ`. -/
theorem IsColPivotedQR.abs_det_colSelect_mul_eq_prod_abs_diag
    (h : Mᵀ.IsColPivotedQR π Q R) (hr : r ≤ n_s) :
    |((colSelectMatrix (Fin n_s) (pivotedRowEmbed hr π))ᵀ * M).det| =
      ∏ k : Fin r, |R.submatrix id (Fin.castLE hr) k k| := by
  have hdet := congrArg Matrix.det (h.transpose_mul_colSelectMatrix_pivotedRowEmbed hr)
  rw [det_transpose, det_mul,
    det_of_isUpperTriangular (h.isUpperTriangular_submatrix_castLE hr)] at hdet
  have habs := congrArg abs hdet
  have hQ_abs : |Q.det| = 1 := by
    simpa only [Real.norm_eq_abs] using norm_det_eq_one_of_mem_unitaryGroup h.unitary_mem
  rw [abs_mul, hQ_abs, one_mul, Finset.abs_prod] at habs; exact habs

/-- Square `r × r` subset-selection determinant identity
`|(P_a * M).det| = ∏ k : Fin r, R_a k k` (using nonnegativity of pivots). -/
theorem IsColPivotedQR.abs_det_colSelect_mul_eq_prod_diag
    (h : Mᵀ.IsColPivotedQR π Q R) (hr : r ≤ n_s) :
    |((colSelectMatrix (Fin n_s) (pivotedRowEmbed hr π))ᵀ * M).det| =
      ∏ k : Fin r, R.submatrix id (Fin.castLE hr) k k := by
  rw [h.abs_det_colSelect_mul_eq_prod_abs_diag hr]
  exact Finset.prod_congr rfl fun k _ ↦ abs_of_nonneg (h.diag_nonneg_submatrix_castLE hr k k rfl)

/-- Square `r × r` Gram determinant product identity
`((P_a * M)ᵀ * (P_a * M)).det = |(P_a * M).det| ^ 2 = ∏ k : Fin r, (R_a k k) ^ 2`. -/
theorem IsColPivotedQR.det_gram_colSelect_mul_eq_prod_sq
    (h : Mᵀ.IsColPivotedQR π Q R) (hr : r ≤ n_s) :
    let P_a := (colSelectMatrix (Fin n_s) (pivotedRowEmbed hr π))ᵀ
    ((P_a * M)ᵀ * (P_a * M)).det = |(P_a * M).det| ^ 2 ∧
      ((P_a * M)ᵀ * (P_a * M)).det = ∏ k : Fin r, (R.submatrix id (Fin.castLE hr) k k) ^ 2 := by
  intro P_a
  have hsq : ((P_a * M)ᵀ * (P_a * M)).det = |(P_a * M).det| ^ 2 := by
    rw [det_mul, det_transpose, sq_abs, sq]
  exact ⟨hsq, by rw [hsq, h.abs_det_colSelect_mul_eq_prod_diag hr, Finset.prod_pow]⟩

/-- When `M.rank = r` and `hr : r ≤ n_s`, every diagonal entry of `R.submatrix id (Fin.castLE hr)`
is strictly positive. -/
theorem IsColPivotedQR.diag_submatrix_castLE_pos_of_rank_eq
    (h : Mᵀ.IsColPivotedQR π Q R) (hr : r ≤ n_s) (hrank : M.rank = r) (k : Fin r) :
    0 < R.submatrix id (Fin.castLE hr) k k := by
  have hrank_tr : Mᵀ.rank = r := by rw [rank_transpose, hrank]
  exact h.diag_pos_of_lt_rank (by omega)
end SquareCore

/-- Existence of a transpose column-pivoted QR subset-selection factorization for any
`M : Matrix (Fin n_s) (Fin r) ℝ` and subset size `hq : q_a ≤ n_s`. -/
theorem exists_subset_colPivoted_qr {n_s r q_a : ℕ} (hq : q_a ≤ n_s)
    (M : Matrix (Fin n_s) (Fin r) ℝ) :
    ∃ (π : Equiv.Perm (Fin n_s)) (Q : Matrix (Fin r) (Fin r) ℝ)
      (R_a : Matrix (Fin r) (Fin q_a) ℝ),
      Q ∈ orthogonalGroup (Fin r) ℝ ∧ R_a.IsUpperTrapezoidal ∧
      (∀ (i : Fin r) (j : Fin q_a), (i : ℕ) = (j : ℕ) → 0 ≤ R_a i j) ∧
      (∀ {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hk₂r : k₂ < r) (hk₂q : k₂ < q_a),
        |R_a ⟨k₂, hk₂r⟩ ⟨k₂, hk₂q⟩| ≤
          |R_a ⟨k₁, lt_of_le_of_lt hk hk₂r⟩ ⟨k₁, lt_of_le_of_lt hk hk₂q⟩|) ∧
      Mᵀ * colSelectMatrix (Fin n_s) (pivotedRowEmbed hq π) = Q * R_a := by
  obtain ⟨π, Q, R, h⟩ := exists_colPivoted_qr Mᵀ
  exact ⟨π, Q, R.submatrix id (Fin.castLE hq), h.orthogonal_mem,
    h.isUpperTrapezoidal_submatrix_castLE hq, h.diag_nonneg_submatrix_castLE hq,
    fun hk hk₂r hk₂q ↦ h.abs_diag_antitone_submatrix_castLE hq hk hk₂r hk₂q,
    h.mul_colSelectMatrix_pivotedRowEmbed hq⟩
end SubsetPivotedQR

/-! ### 4. D-optimal information determinant and full-rank positivity -/

section DOptimalRowSelect
/-- **D-optimal information determinant** `((M.rowSubmatrix σ)ᵀ * M.rowSubmatrix σ).det` of the
row submatrix of `M : Matrix (Fin n_s) (Fin r) ℝ` selected along `σ : Fin q_a ↪ Fin n_s`. -/
noncomputable def gramDetRowSubmatrix {n_s r q_a : ℕ} (M : Matrix (Fin n_s) (Fin r) ℝ)
    (σ : Fin q_a ↪ Fin n_s) : ℝ := ((M.rowSubmatrix σ)ᵀ * M.rowSubmatrix σ).det

/-- Definitional expansion of `Matrix.gramDetRowSubmatrix`. -/
theorem gramDetRowSubmatrix_def {n_s r q_a : ℕ} (M : Matrix (Fin n_s) (Fin r) ℝ)
    (σ : Fin q_a ↪ Fin n_s) :
    M.gramDetRowSubmatrix σ = ((M.rowSubmatrix σ)ᵀ * M.rowSubmatrix σ).det := by rfl

/-- Selection-matrix representation of `Matrix.gramDetRowSubmatrix` via
`P_a = (colSelectMatrix (Fin n_s) σ)ᵀ`. -/
theorem gramDetRowSubmatrix_eq_colSelect {n_s r q_a : ℕ} (M : Matrix (Fin n_s) (Fin r) ℝ)
    (σ : Fin q_a ↪ Fin n_s) :
    M.gramDetRowSubmatrix σ =
      (((colSelectMatrix (Fin n_s) σ)ᵀ * M)ᵀ * ((colSelectMatrix (Fin n_s) σ)ᵀ * M)).det := by
  rw [transpose_colSelectMatrix_mul, gramDetRowSubmatrix_def]

/-- When `q_a < r`, the `r × r` Gram matrix `(M.rowSubmatrix σ)ᵀ * M.rowSubmatrix σ` is rank
deficient and `M.gramDetRowSubmatrix σ = 0`. -/
theorem gramDetRowSubmatrix_eq_zero_of_lt {n_s r q_a : ℕ} (hq : q_a < r)
    (M : Matrix (Fin n_s) (Fin r) ℝ) (σ : Fin q_a ↪ Fin n_s) : M.gramDetRowSubmatrix σ = 0 := by
  rw [gramDetRowSubmatrix_def]; by_contra hne
  have hfull : ((M.rowSubmatrix σ)ᵀ * M.rowSubmatrix σ).rank = r := by
    simpa using rank_of_det_ne_zero hne
  have hle : ((M.rowSubmatrix σ)ᵀ * M.rowSubmatrix σ).rank ≤ q_a :=
    (rank_mul_le_right _ _).trans (by simpa using (M.rowSubmatrix σ).rank_le_card_height)
  omega

/-- Every D-optimal information determinant `M.gramDetRowSubmatrix σ` is nonnegative. -/
theorem gramDetRowSubmatrix_nonneg {n_s r q_a : ℕ} (M : Matrix (Fin n_s) (Fin r) ℝ)
    (σ : Fin q_a ↪ Fin n_s) : 0 ≤ M.gramDetRowSubmatrix σ := by
  rcases lt_or_ge q_a r with hlt | hge
  · rw [gramDetRowSubmatrix_eq_zero_of_lt hlt]
  · obtain ⟨Q₁, R₁, hQ₁, -, -, hfac, -⟩ := exists_thin_qr_factorization hge (M.rowSubmatrix σ)
    have hgram : (M.rowSubmatrix σ)ᵀ * M.rowSubmatrix σ = R₁ᵀ * R₁ := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (hfac ▸ hQ₁.conjTranspose_mul_self_mul R₁)
    rw [gramDetRowSubmatrix_def, hgram, det_mul, det_transpose, ← sq]; exact sq_nonneg R₁.det

/-- In the square case `q_a = r`, `M.gramDetRowSubmatrix σ = (M.rowSubmatrix σ).det ^ 2`. -/
theorem gramDetRowSubmatrix_eq_sq_det {n_s r : ℕ} (M : Matrix (Fin n_s) (Fin r) ℝ)
    (σ : Fin r ↪ Fin n_s) : M.gramDetRowSubmatrix σ = (M.rowSubmatrix σ).det ^ 2 := by
  rw [gramDetRowSubmatrix_def, det_mul, det_transpose, sq]

/-- Reordering the `q_a` selected rows by `τ : Equiv.Perm (Fin q_a)` leaves
`M.gramDetRowSubmatrix` invariant. -/
@[simp, grind =] theorem gramDetRowSubmatrix_perm_left {n_s r q_a : ℕ}
    (M : Matrix (Fin n_s) (Fin r) ℝ) (σ : Fin q_a ↪ Fin n_s) (τ : Equiv.Perm (Fin q_a)) :
    M.gramDetRowSubmatrix (τ.toEmbedding.trans σ) = M.gramDetRowSubmatrix σ := by
  have hsub : M.rowSubmatrix (τ.toEmbedding.trans σ) = τ.permMatrix ℝ * M.rowSubmatrix σ := by
    calc M.rowSubmatrix (τ.toEmbedding.trans σ)
        = (M.rowSubmatrix σ).submatrix τ id := by ext j k; simp
      _ = τ.permMatrix ℝ * M.rowSubmatrix σ := (PEquiv.toMatrix_toPEquiv_mul τ _).symm
  have horth : (τ.permMatrix ℝ)ᵀ * τ.permMatrix ℝ = 1 := by
    rw [transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]
  have hgram :
      (M.rowSubmatrix (τ.toEmbedding.trans σ))ᵀ * M.rowSubmatrix (τ.toEmbedding.trans σ) =
        (M.rowSubmatrix σ)ᵀ * M.rowSubmatrix σ := by
    calc (M.rowSubmatrix (τ.toEmbedding.trans σ))ᵀ * M.rowSubmatrix (τ.toEmbedding.trans σ)
        = (τ.permMatrix ℝ * M.rowSubmatrix σ)ᵀ * (τ.permMatrix ℝ * M.rowSubmatrix σ) := by
          rw [hsub]
      _ = (M.rowSubmatrix σ)ᵀ * ((τ.permMatrix ℝ)ᵀ * τ.permMatrix ℝ) * M.rowSubmatrix σ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = (M.rowSubmatrix σ)ᵀ * M.rowSubmatrix σ := by rw [horth, Matrix.mul_one]
  rw [gramDetRowSubmatrix_def, gramDetRowSubmatrix_def, hgram]

/-- By contrast with `Matrix.gramDetRowSubmatrix_perm_left`, in the square case `q_a = r`,
reordering the selected rows by `τ : Equiv.Perm (Fin r)` multiplies `(M.rowSubmatrix σ).det` by
`(Equiv.Perm.sign τ : ℝ)`. -/
theorem det_rowSubmatrix_perm_left {n_s r : ℕ} (M : Matrix (Fin n_s) (Fin r) ℝ)
    (σ : Fin r ↪ Fin n_s) (τ : Equiv.Perm (Fin r)) :
    (M.rowSubmatrix (τ.toEmbedding.trans σ)).det =
      (Equiv.Perm.sign τ : ℝ) * (M.rowSubmatrix σ).det := by
  have hsub : M.rowSubmatrix (τ.toEmbedding.trans σ) = (M.rowSubmatrix σ).submatrix τ id := by
    ext j k; simp
  rw [hsub, det_permute]

/-- **Existence of a global D-optimal row selection**: whenever `q_a ≤ n_s`, there exists an
embedding `σ_star : Fin q_a ↪ Fin n_s` maximizing `M.gramDetRowSubmatrix`. -/
theorem exists_dOptimal_rowSelect {n_s r q_a : ℕ} (hq : q_a ≤ n_s)
    (M : Matrix (Fin n_s) (Fin r) ℝ) :
    ∃ σ_star : Fin q_a ↪ Fin n_s,
      ∀ σ : Fin q_a ↪ Fin n_s, M.gramDetRowSubmatrix σ ≤ M.gramDetRowSubmatrix σ_star := by
  have hne : (Finset.univ : Finset (Fin q_a ↪ Fin n_s)).Nonempty :=
    ⟨Fin.castLEEmb hq, Finset.mem_univ _⟩
  obtain ⟨σ_star, -, hmax⟩ := Finset.exists_max_image Finset.univ M.gramDetRowSubmatrix hne
  exact ⟨σ_star, fun σ ↦ hmax σ (Finset.mem_univ σ)⟩

/-- **Full-rank positivity of pivoted QR row selection**: if `r ≤ q_a ≤ n_s`, `M.rank = r`, and
`Mᵀ.IsColPivotedQR π Q R`, then `0 < M.gramDetRowSubmatrix (pivotedRowEmbed hq π)`. -/
theorem IsColPivotedQR.gramDetRowSubmatrix_pivotedRowEmbed_pos_of_rank_eq {n_s r q_a : ℕ}
    {M : Matrix (Fin n_s) (Fin r) ℝ} {π : Equiv.Perm (Fin n_s)}
    {Q : Matrix (Fin r) (Fin r) ℝ} {R : Matrix (Fin r) (Fin n_s) ℝ}
    (h : Mᵀ.IsColPivotedQR π Q R) (hrq : r ≤ q_a) (hq : q_a ≤ n_s) (hrank : M.rank = r) :
    0 < M.gramDetRowSubmatrix (pivotedRowEmbed hq π) := by
  let hr : r ≤ n_s := hrq.trans hq
  let σ := pivotedRowEmbed hq π
  let σ₀ := pivotedRowEmbed hr π
  have hprod_pos : 0 < ∏ k : Fin r, (R.submatrix id (Fin.castLE hr) k k) ^ 2 :=
    Finset.prod_pos fun k _ ↦ sq_pos_of_pos (h.diag_submatrix_castLE_pos_of_rank_eq hr hrank k)
  have hdet₀_sq : (M.rowSubmatrix σ₀).det ^ 2 =
      ∏ k : Fin r, (R.submatrix id (Fin.castLE hr) k k) ^ 2 := by
    rw [← gramDetRowSubmatrix_eq_sq_det, gramDetRowSubmatrix_eq_colSelect]
    exact (h.det_gram_colSelect_mul_eq_prod_sq hr).2
  have hdet₀_ne : (M.rowSubmatrix σ₀).det ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hdet₀_sq
    linarith
  have hsub_rank : (M.rowSubmatrix σ).rank = r := by
    have hprefix : M.rowSubmatrix σ₀ = (M.rowSubmatrix σ).submatrix (Fin.castLE hrq) id := by
      ext j k; simp [σ, σ₀]
    have hr₀ : (M.rowSubmatrix σ₀).rank = r := by simpa using rank_of_det_ne_zero hdet₀_ne
    have hle₁ : r ≤ (M.rowSubmatrix σ).rank := by
      have hsub_le := rank_submatrix_le (M.rowSubmatrix σ) (Fin.castLE hrq) id
      rwa [← hprefix, hr₀] at hsub_le
    have hle₂ : (M.rowSubmatrix σ).rank ≤ r := by
      simpa using (M.rowSubmatrix σ).rank_le_card_width
    omega
  obtain ⟨Q₁, R₁, hQ₁, hR₁_tri, -, hfac, hR₁_pos⟩ :=
    exists_thin_qr_factorization hrq (M.rowSubmatrix σ)
  have hgram : (M.rowSubmatrix σ)ᵀ * M.rowSubmatrix σ = R₁ᵀ * R₁ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (hfac ▸ hQ₁.conjTranspose_mul_self_mul R₁)
  rw [gramDetRowSubmatrix_def, hgram, det_mul, det_transpose, ← sq,
    det_of_isUpperTriangular hR₁_tri]
  exact sq_pos_of_pos (Finset.prod_pos fun j _ ↦ hR₁_pos hsub_rank j)

/-- Whenever `r ≤ q_a ≤ n_s` and `M : Matrix (Fin n_s) (Fin r) ℝ` has full column rank
`M.rank = r`, there exists a row selection `σ : Fin q_a ↪ Fin n_s` with
`0 < M.gramDetRowSubmatrix σ`. -/
theorem exists_pos_gramDetRowSubmatrix_of_rank_eq {n_s r q_a : ℕ} (hrq : r ≤ q_a)
    (hq : q_a ≤ n_s) {M : Matrix (Fin n_s) (Fin r) ℝ} (hrank : M.rank = r) :
    ∃ σ : Fin q_a ↪ Fin n_s, 0 < M.gramDetRowSubmatrix σ := by
  obtain ⟨π, Q, R, h⟩ := exists_colPivoted_qr Mᵀ
  exact ⟨pivotedRowEmbed hq π, h.gramDetRowSubmatrix_pivotedRowEmbed_pos_of_rank_eq hrq hq hrank⟩

end DOptimalRowSelect

/-! ### 5. Concrete separation and optimality witnesses -/

section Witnesses

/-- **Separation between unpivoted QR and Golub column-pivoted QR on `Matrix (Fin 2) (Fin 2) ℝ`**:
for `A₀ = Matrix.of ![![0, 1], ![0, 0]]`, `A₀ = 1 * A₀` is an unpivoted QR factorization, no
`(Q, R)` satisfies `A₀.IsColPivotedQR 1 Q R`, and swapping columns `0` and `1` yields
`A₀.IsColPivotedQR (Equiv.swap 0 1) 1 (Matrix.of ![![1, 0], ![0, 0]])` with pivots `1 > 0`. -/
theorem colPivotedQR_separation_fin_two :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![0, 0]]
    let R_star : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ unitaryGroup (Fin 2) ℝ ∧
      A₀.IsUpperTrapezoidal ∧
      (∀ i j : Fin 2, (i : ℕ) = (j : ℕ) → 0 ≤ A₀ i j) ∧
      A₀ = 1 * A₀) ∧
    (∀ Q R : Matrix (Fin 2) (Fin 2) ℝ, ¬ A₀.IsColPivotedQR 1 Q R) ∧
    (A₀.IsColPivotedQR (Equiv.swap 0 1) 1 R_star ∧ R_star 0 0 = 1 ∧ R_star 1 1 = 0) := by
  intro A₀ R_star
  refine ⟨⟨Submonoid.one_mem _, isUpperTrapezoidal_iff.mpr ?_, ?_, (Matrix.one_mul A₀).symm⟩,
    ?_, ⟨?_, rfl, rfl⟩⟩
  · intro i j hji; fin_cases i <;> fin_cases j <;> simp_all [A₀]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [A₀]
  · intro Q R hbad
    have hQR : A₀ = Q * R := by simpa using hbad.submatrix_eq
    have hRQ : R = Qᵀ * A₀ := by
      calc R = (Qᵀ * Q) * R := by
            rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose,
              mem_unitaryGroup_iff'.mp hbad.unitary_mem, Matrix.one_mul]
        _ = Qᵀ * A₀ := by rw [Matrix.mul_assoc, ← hQR]
    have hR00 : R 0 0 = 0 := by
      rw [hRQ, Matrix.mul_apply, Fin.sum_univ_two]; simp [A₀]
    have hQT_unit : Qᵀ ∈ unitaryGroup (Fin 2) ℝ := by
      rw [transpose_mem_unitaryGroup_iff]; exact hbad.unitary_mem
    have hcol1 : (∑ r : Fin 2, ‖R r 1‖ ^ 2) = 1 := by
      have hvec : ∀ r : Fin 2, R r 1 = (Qᵀ *ᵥ fun s : Fin 2 ↦ A₀ s 1) r := fun r ↦ by
        rw [hRQ]; simp [mulVec, dotProduct, Matrix.mul_apply]
      simp_rw [hvec]
      rw [sum_norm_sq_mulVec_of_mem_unitaryGroup hQT_unit, Fin.sum_univ_two]
      norm_num [A₀]
    have htail := hbad.tail_norm_sq_le 0 0 1 rfl (by decide)
    rw [Finset.sum_filter] at htail
    simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte] at htail
    rw [hcol1, hR00] at htail
    norm_num at htail
  · refine ⟨Submonoid.one_mem _, isUpperTrapezoidal_iff.mpr ?_, ?_, ?_, ?_⟩
    · intro i j hji; fin_cases i <;> fin_cases j <;> simp_all [R_star]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [R_star]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, R_star]
    · intro i j k hij hjk
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp_all [R_star, Fin.sum_univ_two, Finset.sum_filter]

/-- **D-optimal row-selection separation witness on `Matrix (Fin 3) (Fin 2) ℝ`**: for
`M₀ = Matrix.of ![![1, 0], ![0, 0], ![0, 2]]`, selecting rows `(0, 1)` gives information
determinant `0`, whereas selecting rows `(2, 0)` attains the global maximum `4 > 0` over all
embeddings `Fin 2 ↪ Fin 3`. -/
theorem dOptimal_rowSelect_witness_fin_three :
    let M₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0], ![0, 2]]
    let σ₀₁ : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide : 2 ≤ 3)
    let σ_star : Fin 2 ↪ Fin 3 :=
      ⟨![2, 0], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
    M₀.gramDetRowSubmatrix σ₀₁ = 0 ∧
      M₀.gramDetRowSubmatrix σ_star = 4 ∧
      ∀ σ : Fin 2 ↪ Fin 3, M₀.gramDetRowSubmatrix σ ≤ M₀.gramDetRowSubmatrix σ_star := by
  intro M₀ σ₀₁ σ_star
  have h01 : M₀.gramDetRowSubmatrix σ₀₁ = 0 := by
    rw [gramDetRowSubmatrix_eq_sq_det, det_fin_two]
    simp [M₀, σ₀₁]
  have hstar : M₀.gramDetRowSubmatrix σ_star = 4 := by
    have h0 : σ_star 0 = 2 := rfl
    have h1 : σ_star 1 = 0 := rfl
    rw [gramDetRowSubmatrix_eq_sq_det, det_fin_two]
    simp only [rowSubmatrix_apply, h0, h1]
    norm_num [M₀]
  refine ⟨h01, hstar, fun σ ↦ ?_⟩
  rw [hstar, gramDetRowSubmatrix_eq_sq_det, det_fin_two]
  simp only [rowSubmatrix_apply]
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  generalize σ 0 = i₀, σ 1 = i₁ at hne ⊢
  fin_cases i₀ <;> fin_cases i₁ <;> simp_all [M₀] <;> norm_num

end Witnesses

end Matrix
