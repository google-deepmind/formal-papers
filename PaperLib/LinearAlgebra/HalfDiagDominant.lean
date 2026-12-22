module

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Matrix.SubmatrixCramer

/-!
# Half-Diagonally Dominant Matrices and Rank Lower Bounds

This module develops half-row and half-column diagonal dominance for finite square matrices over
normed groups and normed fields, generalizing strict diagonal dominance (`DiagDominant`) by
relaxing the dominance factor from `1` to `2`:

1. **Predicates and closure properties**: `Matrix.IsHalfRowDiagDominant` and
   `Matrix.IsHalfColDiagDominant`, together with `_def` and `@[grind =] _iff` expansions,
   transpose duality, principal equivalence reindexing, implications from strict diagonal
   dominance, diagonal nonvanishing, diagonal matrix and diagonal-scaling characterizations, and
   Hermitian equivalence over `ℝ` and `ℂ`.
2. **Half-diagonal dominance rank lower bound**: over any `[NormedField K]` (including `ℝ` and
   `ℂ`), any half-row or half-column diagonally dominant matrix `A : Matrix n n K` satisfies
   `Fintype.card n ≤ 2 * A.rank` (and `(Fintype.card n : ℝ) / 2 ≤ (A.rank : ℝ)`), proved via
   maximum-volume basis submatrix extraction, Cramer's column-swap bound, and Levy–Desplanques
   nonsingularity on the complementary principal submatrix.
3. **Extremal and boundary-sharpness witnesses**: concrete `2 × 2` and `3 × 3` real all-ones
   witnesses establishing non-vacuity, equality attainment `Fintype.card (Fin 2) = 2 * A.rank`,
   failure of strict diagonal dominance, and necessity of the strict `< 2 * ‖A i i‖` threshold.

## Main declarations

- `Matrix.IsHalfRowDiagDominant`, `Matrix.isHalfRowDiagDominant_def`,
  `Matrix.isHalfRowDiagDominant_iff`.
- `Matrix.IsHalfColDiagDominant`, `Matrix.isHalfColDiagDominant_def`,
  `Matrix.isHalfColDiagDominant_iff`, `Matrix.isHalfColDiagDominant_iff_transpose`.
- `Matrix.isHalfRowDiagDominant_submatrix_equiv`,
  `Matrix.isHalfColDiagDominant_submatrix_equiv`.
- `Matrix.IsStrictlyRowDiagDominant.isHalfRowDiagDominant`,
  `Matrix.IsStrictlyColDiagDominant.isHalfColDiagDominant`,
  `Matrix.IsHalfRowDiagDominant.norm_diag_pos`, `Matrix.IsHalfColDiagDominant.norm_diag_pos`,
  `Matrix.IsHalfRowDiagDominant.diag_ne_zero`, `Matrix.IsHalfColDiagDominant.diag_ne_zero`,
  `Matrix.isHalfRowDiagDominant_diagonal_iff`, `Matrix.IsHalfRowDiagDominant.diagonal_mul`,
  `Matrix.isHalfRowDiagDominant_diagonal_mul_iff`, `Matrix.IsHermitian.isHalfColDiagDominant_iff`.
- `Matrix.IsHalfRowDiagDominant.card_le_two_mul_rank`,
  `Matrix.IsHalfRowDiagDominant.half_card_le_rank`,
  `Matrix.IsHalfColDiagDominant.card_le_two_mul_rank`,
  `Matrix.IsHalfColDiagDominant.half_card_le_rank`.
- `Matrix.isHalfRowDiagDominant_fin_two_allOnes`,
  `Matrix.not_isHalfRowDiagDominant_fin_three_allOnes`.

## References

* Beata Deregowska, Barbara Lewandowska, *Projection Constants and Banach-Mazur Distance in
  Codimension Two*, arXiv:2610.06141 (2026) (source licensed under CC BY 4.0).
-/

namespace Matrix

public section

/-! ### Half-diagonal dominance predicates and closure properties -/

section Norm

variable {n R : Type*} [Fintype n] [DecidableEq n] [Norm R]

/-- `A` is half-row diagonally dominant if `A.offDiagRowSum i < 2 * ‖A i i‖` for every `i`. -/
@[expose]
def IsHalfRowDiagDominant (A : Matrix n n R) : Prop :=
  ∀ i, A.offDiagRowSum i < 2 * ‖A i i‖

/-- Definitional expansion of `Matrix.IsHalfRowDiagDominant`. -/
theorem isHalfRowDiagDominant_def (A : Matrix n n R) :
    A.IsHalfRowDiagDominant ↔ ∀ i, A.offDiagRowSum i < 2 * ‖A i i‖ := Iff.rfl

/-- `A.IsHalfRowDiagDominant` holds iff `A.offDiagRowSum i < 2 * ‖A i i‖` for every `i`. -/
@[grind =] theorem isHalfRowDiagDominant_iff {A : Matrix n n R} :
    A.IsHalfRowDiagDominant ↔ ∀ i, A.offDiagRowSum i < 2 * ‖A i i‖ := Iff.rfl

/-- `A` is half-column diagonally dominant if `A.offDiagColSum j < 2 * ‖A j j‖` for every `j`. -/
@[expose]
def IsHalfColDiagDominant (A : Matrix n n R) : Prop :=
  ∀ j, A.offDiagColSum j < 2 * ‖A j j‖

/-- Definitional expansion of `Matrix.IsHalfColDiagDominant`. -/
theorem isHalfColDiagDominant_def (A : Matrix n n R) :
    A.IsHalfColDiagDominant ↔ ∀ j, A.offDiagColSum j < 2 * ‖A j j‖ := Iff.rfl

/-- `A.IsHalfColDiagDominant` holds iff `A.offDiagColSum j < 2 * ‖A j j‖` for every `j`. -/
@[grind =] theorem isHalfColDiagDominant_iff {A : Matrix n n R} :
    A.IsHalfColDiagDominant ↔ ∀ j, A.offDiagColSum j < 2 * ‖A j j‖ := Iff.rfl

/-- Half-column diagonal dominance of `A` is equivalent to half-row diagonal dominance of `Aᵀ`. -/
theorem isHalfColDiagDominant_iff_transpose {A : Matrix n n R} :
    A.IsHalfColDiagDominant ↔ Aᵀ.IsHalfRowDiagDominant := Iff.rfl

end Norm

section SubmatrixEquiv

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Norm R]

/-- Principal reindexing along `e : m ≃ n` preserves half-row diagonal dominance. -/
@[simp] theorem isHalfRowDiagDominant_submatrix_equiv (A : Matrix n n R) (e : m ≃ n) :
    (A.submatrix e e).IsHalfRowDiagDominant ↔ A.IsHalfRowDiagDominant := by
  simp only [isHalfRowDiagDominant_iff, offDiagRowSum_submatrix_equiv, submatrix_apply]
  exact ⟨fun h i ↦ by simpa using h (e.symm i), fun h i ↦ h (e i)⟩

/-- Principal reindexing along `e : m ≃ n` preserves half-column diagonal dominance. -/
@[simp] theorem isHalfColDiagDominant_submatrix_equiv (A : Matrix n n R) (e : m ≃ n) :
    (A.submatrix e e).IsHalfColDiagDominant ↔ A.IsHalfColDiagDominant := by
  rw [isHalfColDiagDominant_iff_transpose, isHalfColDiagDominant_iff_transpose, transpose_submatrix,
    isHalfRowDiagDominant_submatrix_equiv]

end SubmatrixEquiv

section SeminormedAddCommGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [SeminormedAddCommGroup R]

/-- Every strictly row diagonally dominant matrix is half-row diagonally dominant. -/
theorem IsStrictlyRowDiagDominant.isHalfRowDiagDominant {A : Matrix n n R}
    (hA : A.IsStrictlyRowDiagDominant) : A.IsHalfRowDiagDominant :=
  isHalfRowDiagDominant_iff.mpr fun i ↦ by
    have hi := isStrictlyRowDiagDominant_iff.mp hA i
    have hpos := hA.norm_diag_pos i
    linarith

/-- Every strictly column diagonally dominant matrix is half-column diagonally dominant. -/
theorem IsStrictlyColDiagDominant.isHalfColDiagDominant {A : Matrix n n R}
    (hA : A.IsStrictlyColDiagDominant) : A.IsHalfColDiagDominant :=
  isHalfColDiagDominant_iff_transpose.mpr
    (isStrictlyColDiagDominant_iff_transpose.mp hA).isHalfRowDiagDominant

/-- Every diagonal entry of a half-row diagonally dominant matrix has positive seminorm. -/
theorem IsHalfRowDiagDominant.norm_diag_pos {A : Matrix n n R}
    (hA : A.IsHalfRowDiagDominant) (i : n) : 0 < ‖A i i‖ := by
  have hi := isHalfRowDiagDominant_iff.mp hA i
  have hnn := A.offDiagRowSum_nonneg i
  linarith

/-- Every diagonal entry of a half-column diagonally dominant matrix has positive seminorm. -/
theorem IsHalfColDiagDominant.norm_diag_pos {A : Matrix n n R}
    (hA : A.IsHalfColDiagDominant) (j : n) : 0 < ‖A j j‖ :=
  (isHalfColDiagDominant_iff_transpose.mp hA).norm_diag_pos j

/-- Every diagonal entry of a half-row diagonally dominant matrix is nonzero. -/
theorem IsHalfRowDiagDominant.diag_ne_zero {A : Matrix n n R}
    (hA : A.IsHalfRowDiagDominant) (i : n) : A i i ≠ 0 := by
  intro h0
  have hpos := hA.norm_diag_pos i
  rw [h0, norm_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Every diagonal entry of a half-column diagonally dominant matrix is nonzero. -/
theorem IsHalfColDiagDominant.diag_ne_zero {A : Matrix n n R}
    (hA : A.IsHalfColDiagDominant) (j : n) : A j j ≠ 0 :=
  (isHalfColDiagDominant_iff_transpose.mp hA).diag_ne_zero j

/-- Over `[NormedAddCommGroup G]`, `(diagonal d).IsHalfRowDiagDominant ↔ ∀ i, d i ≠ 0`. -/
theorem isHalfRowDiagDominant_diagonal_iff {G : Type*} [NormedAddCommGroup G] (d : n → G) :
    (diagonal d).IsHalfRowDiagDominant ↔ ∀ i, d i ≠ 0 := by
  simp [isHalfRowDiagDominant_iff, norm_pos_iff]

end SeminormedAddCommGroup

section DiagonalScalingAndHermitian

/-- Left multiplication by a nonsingular diagonal matrix preserves half-row diagonal dominance. -/
theorem IsHalfRowDiagDominant.diagonal_mul {n K : Type*} [Fintype n] [DecidableEq n]
    [NormedField K] {A : Matrix n n K} (hA : A.IsHalfRowDiagDominant) {d : n → K}
    (hd : ∀ i, d i ≠ 0) : (diagonal d * A).IsHalfRowDiagDominant :=
  isHalfRowDiagDominant_iff.mpr fun i ↦ by
    have hd_ii : ‖(diagonal d * A) i i‖ = ‖d i‖ * ‖A i i‖ := by simp
    rw [offDiagRowSum_diagonal_mul, hd_ii]
    have hpos : 0 < ‖d i‖ := norm_pos_iff.mpr (hd i)
    calc
      ‖d i‖ * A.offDiagRowSum i < ‖d i‖ * (2 * ‖A i i‖) :=
        mul_lt_mul_of_pos_left (isHalfRowDiagDominant_iff.mp hA i) hpos
      _ = 2 * (‖d i‖ * ‖A i i‖) := by ring

/-- Left multiplication by a diagonal matrix with nonzero diagonal entries preserves and reflects
half-row diagonal dominance. -/
theorem isHalfRowDiagDominant_diagonal_mul_iff {n K : Type*} [Fintype n] [DecidableEq n]
    [NormedField K] {d : n → K} (hd : ∀ i, d i ≠ 0) {A : Matrix n n K} :
    (diagonal d * A).IsHalfRowDiagDominant ↔ A.IsHalfRowDiagDominant := by
  refine ⟨fun h ↦ isHalfRowDiagDominant_iff.mpr fun i ↦ ?_, fun h ↦ h.diagonal_mul hd⟩
  have hi := isHalfRowDiagDominant_iff.mp h i
  have hd_ii : ‖(diagonal d * A) i i‖ = ‖d i‖ * ‖A i i‖ := by simp
  rw [offDiagRowSum_diagonal_mul, hd_ii] at hi
  have hpos : 0 < ‖d i‖ := norm_pos_iff.mpr (hd i)
  refine lt_of_mul_lt_mul_left ?_ hpos.le
  calc
    ‖d i‖ * A.offDiagRowSum i < 2 * (‖d i‖ * ‖A i i‖) := hi
    _ = ‖d i‖ * (2 * ‖A i i‖) := by ring

/-- For a Hermitian matrix over `[RCLike 𝕜]`, half-column and half-row diagonal dominance
coincide. -/
theorem IsHermitian.isHalfColDiagDominant_iff {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.IsHalfColDiagDominant ↔ A.IsHalfRowDiagDominant := by
  simp [Matrix.isHalfColDiagDominant_iff, Matrix.isHalfRowDiagDominant_iff,
    hA.offDiagColSum_eq_offDiagRowSum]

end DiagonalScalingAndHermitian

end

/-! ### Rank lower bound for half-diagonally dominant matrices -/

private lemma offDiagRowSum_submatrix_compl_add_range {n K : Type*} [Fintype n] [DecidableEq n]
    [Norm K] {r : ℕ} (A : Matrix n n K) (T : Fin r ↪ n)
    (i : {x : n // x ∉ Set.range T}) :
    (A.submatrix Subtype.val Subtype.val).offDiagRowSum i + ∑ k : Fin r, ‖A i.val (T k)‖ =
      A.offDiagRowSum i.val := by
  classical
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i.val)
    (fun j ↦ j ∈ Set.range T) (fun j ↦ ‖A i.val j‖)
  have h1 : (A.submatrix Subtype.val Subtype.val).offDiagRowSum i =
      ∑ j ∈ (Finset.univ.erase i.val).filter (fun j ↦ ¬ j ∈ Set.range T), ‖A i.val j‖ := by
    rw [offDiagRowSum_def]
    refine Finset.sum_bij (fun j _ ↦ j.val) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ fun _ _ ↦ rfl
    · intro j hj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hj).1,
          Finset.mem_univ _⟩, j.property⟩
    · intro j hj
      obtain ⟨hj_erase, hj_not⟩ := Finset.mem_filter.mp hj
      exact ⟨⟨j, hj_not⟩, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj_erase).1
        (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
  have h2 : ∑ k : Fin r, ‖A i.val (T k)‖ =
      ∑ j ∈ (Finset.univ.erase i.val).filter (fun j ↦ j ∈ Set.range T), ‖A i.val j‖ := by
    refine Finset.sum_bij (fun k _ ↦ T k) ?_ (fun _ _ _ _ h ↦ T.injective h) ?_ fun _ _ ↦ rfl
    · intro k _
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ⟨k, rfl⟩⟩
      intro hTk
      exact i.property ⟨k, hTk⟩
    · intro j hj
      obtain ⟨_, k, rfl⟩ := Finset.mem_filter.mp hj
      exact ⟨k, Finset.mem_univ k, rfl⟩
  rw [h1, h2, add_comm, hpart, offDiagRowSum_def]

public section

section RankBound

/-- **Rank lower bound for half-row diagonally dominant matrices**: over any normed field `K`
(including `ℝ` and `ℂ`), if `A : Matrix n n K` is half-row diagonally dominant, then
`Fintype.card n ≤ 2 * A.rank`. -/
theorem IsHalfRowDiagDominant.card_le_two_mul_rank {n K : Type*} [Fintype n] [DecidableEq n]
    [NormedField K] {A : Matrix n n K} (hA : A.IsHalfRowDiagDominant) :
    Fintype.card n ≤ 2 * A.rank := by
  classical
  let r : ℕ := A.rank
  obtain ⟨S₀, T₀, hdet₀⟩ := exists_row_col_basis_submatrix A
  have : Nonempty ((Fin r ↪ n) × (Fin r ↪ n)) := ⟨(S₀, T₀)⟩
  obtain ⟨⟨S, T⟩, hmax⟩ := Finite.exists_max
    (fun P : (Fin r ↪ n) × (Fin r ↪ n) ↦ ‖(A.submatrix P.1 P.2).det‖)
  have hpos₀ : 0 < ‖(A.submatrix S₀ T₀).det‖ := norm_pos_iff.mpr hdet₀.ne_zero
  have hpos : 0 < ‖(A.submatrix S T).det‖ := hpos₀.trans_le (hmax (S₀, T₀))
  have hdet_ne : (A.submatrix S T).det ≠ 0 := norm_pos_iff.mp hpos
  have hdet : IsUnit (A.submatrix S T).det := isUnit_iff_ne_zero.mpr hdet_ne
  let C : Matrix (Fin r) n K := (A.submatrix S T)⁻¹ * A.submatrix S id
  have hC_le : ∀ (k : Fin r) (j : n), ‖C k j‖ ≤ 1 := fun k j ↦ by
    rw [show C k j = (A.submatrix S (Function.update T k j)).det / (A.submatrix S T).det from
      inv_mul_submatrix_apply hdet k j, norm_div]
    by_cases hinj : Function.Injective (Function.update T k j)
    · let T' : Fin r ↪ n := ⟨Function.update T k j, hinj⟩
      exact (div_le_one hpos).mpr (hmax (S, T'))
    · have hzero : (A.submatrix S (Function.update T k j)).det = 0 := by
        simp only [Function.Injective, not_forall] at hinj
        obtain ⟨a, b, hab_eq, hab_ne⟩ := hinj
        exact det_zero_of_column_eq hab_ne fun l ↦ by
          simp only [submatrix_apply, hab_eq]
      rw [hzero, norm_zero, zero_div]
      exact zero_le_one
  have hfac : A.submatrix id T * C = A :=
    submatrix_col_mul_inv_mul_submatrix_eq (Fintype.card_fin r) hdet
  have hdiag_le : ∀ i : n, ‖A i i‖ ≤ ∑ k : Fin r, ‖A i (T k)‖ := fun i ↦ by
    have hii : A i i = ∑ k : Fin r, A i (T k) * C k i := by
      have h := congrArg (fun M : Matrix n n K ↦ M i i) hfac.symm
      simpa [Matrix.mul_apply] using h
    calc
      ‖A i i‖ = ‖∑ k : Fin r, A i (T k) * C k i‖ := by rw [hii]
      _ ≤ ∑ k : Fin r, ‖A i (T k) * C k i‖ := norm_sum_le _ _
      _ = ∑ k : Fin r, ‖A i (T k)‖ * ‖C k i‖ := by simp_rw [norm_mul]
      _ ≤ ∑ k : Fin r, ‖A i (T k)‖ * 1 :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hC_le k i) (norm_nonneg _)
      _ = ∑ k : Fin r, ‖A i (T k)‖ := by simp_rw [mul_one]
  let J' := {i : n // i ∉ Set.range T}
  let A' : Matrix J' J' K := A.submatrix Subtype.val Subtype.val
  have hA'_dom : A'.IsStrictlyRowDiagDominant :=
    isStrictlyRowDiagDominant_iff.mpr fun i ↦ by
      have hi_half : A.offDiagRowSum i.val < 2 * ‖A i.val i.val‖ :=
        isHalfRowDiagDominant_iff.mp hA i.val
      have hsplit := offDiagRowSum_submatrix_compl_add_range A T i
      have hdiag := hdiag_le i.val
      change A'.offDiagRowSum i < ‖A' i i‖
      have hA'ii : A' i i = A i.val i.val := rfl
      rw [hA'ii]
      linarith
  have hA'_det : A'.det ≠ 0 := hA'_dom.det_ne_zero
  have hA'_rank : A'.rank = Fintype.card J' := rank_of_det_ne_zero hA'_det
  have hcard_J'_le : Fintype.card J' ≤ r := by
    rw [← hA'_rank]
    exact rank_submatrix_le A Subtype.val Subtype.val
  have hT_card : Fintype.card (Set.range T) = r := by
    rw [Fintype.card_range T, Fintype.card_fin]
  have hle_card : r ≤ Fintype.card n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding T
  have hJ'_card : Fintype.card J' = Fintype.card n - r := by
    dsimp only [J']
    rw [Fintype.card_subtype_compl (fun i ↦ i ∈ Set.range T), hT_card]
  omega

/-- **Half-cardinality rank bound (row form)**: over any normed field `K`, if
`A : Matrix n n K` is half-row diagonally dominant, then `(Fintype.card n : ℝ) / 2 ≤ A.rank`. -/
theorem IsHalfRowDiagDominant.half_card_le_rank {n K : Type*} [Fintype n] [DecidableEq n]
    [NormedField K] {A : Matrix n n K} (hA : A.IsHalfRowDiagDominant) :
    (Fintype.card n : ℝ) / 2 ≤ (A.rank : ℝ) := by
  have h : (Fintype.card n : ℝ) ≤ 2 * (A.rank : ℝ) := by
    exact_mod_cast hA.card_le_two_mul_rank
  linarith

/-- **Rank lower bound for half-column diagonally dominant matrices**: over any normed field `K`
(including `ℝ` and `ℂ`), if `A : Matrix n n K` is half-column diagonally dominant, then
`Fintype.card n ≤ 2 * A.rank`. -/
theorem IsHalfColDiagDominant.card_le_two_mul_rank {n K : Type*} [Fintype n] [DecidableEq n]
    [NormedField K] {A : Matrix n n K} (hA : A.IsHalfColDiagDominant) :
    Fintype.card n ≤ 2 * A.rank := by
  simpa only [rank_transpose] using (isHalfColDiagDominant_iff_transpose.mp hA).card_le_two_mul_rank

/-- **Half-cardinality rank bound (column form)**: over any normed field `K`, if
`A : Matrix n n K` is half-column diagonally dominant, then `(Fintype.card n : ℝ) / 2 ≤ A.rank`.
-/
theorem IsHalfColDiagDominant.half_card_le_rank {n K : Type*} [Fintype n] [DecidableEq n]
    [NormedField K] {A : Matrix n n K} (hA : A.IsHalfColDiagDominant) :
    (Fintype.card n : ℝ) / 2 ≤ (A.rank : ℝ) := by
  have h : (Fintype.card n : ℝ) ≤ 2 * (A.rank : ℝ) := by
    exact_mod_cast hA.card_le_two_mul_rank
  linarith

end RankBound

/-! ### Extremal and sharpness witnesses -/

section Witnesses

/-- Positive extremal witness: the `2 × 2` real all-ones matrix is half-row diagonally dominant,
fails strict row diagonal dominance, has rank `1`, and attains equality
`Fintype.card (Fin 2) = 2 * A.rank`. -/
theorem isHalfRowDiagDominant_fin_two_allOnes :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 1]]
    A.IsHalfRowDiagDominant ∧ ¬ A.IsStrictlyRowDiagDominant ∧
      A.rank = 1 ∧ Fintype.card (Fin 2) = 2 * A.rank := by
  intro A
  have hhalf : A.IsHalfRowDiagDominant := isHalfRowDiagDominant_iff.mpr fun i ↦ by
    fin_cases i <;> simp [A, offDiagRowSum_def, Fin.sum_univ_two]
  have hnot_strict : ¬ A.IsStrictlyRowDiagDominant := fun hs ↦ by
    have h0 := isStrictlyRowDiagDominant_iff.mp hs 0
    simp [A, offDiagRowSum_def, Fin.sum_univ_two] at h0
  have hvec : A = vecMulVec ![1, 1] ![1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, vecMulVec_apply]
  have hle : A.rank ≤ 1 := by
    rw [hvec]
    exact rank_vecMulVec_le _ _
  have hge : 1 ≤ A.rank := by
    let S : Fin 1 → Fin 2 := fun _ ↦ 0
    have hsub_det : (A.submatrix S S).det ≠ 0 := by
      simp [A, S]
    calc
      1 = Fintype.card (Fin 1) := (Fintype.card_fin 1).symm
      _ = (A.submatrix S S).rank := (rank_of_det_ne_zero hsub_det).symm
      _ ≤ A.rank := rank_submatrix_le A S S
  have hrank : A.rank = 1 := le_antisymm hle hge
  exact ⟨hhalf, hnot_strict, hrank, by rw [Fintype.card_fin, hrank]⟩

/-- Boundary sharpness witness: the `3 × 3` real all-ones matrix satisfies
`B.offDiagRowSum i = 2 * ‖B i i‖` for every `i`, fails half-row diagonal dominance, and has
`2 * B.rank = 2 < 3 = Fintype.card (Fin 3)`, showing that strictness `< 2 * ‖A i i‖` is
necessary. -/
theorem not_isHalfRowDiagDominant_fin_three_allOnes :
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun _ _ : Fin 3 ↦ (1 : ℝ))
    (∀ i, B.offDiagRowSum i = 2 * ‖B i i‖) ∧ ¬ B.IsHalfRowDiagDominant ∧
      B.rank = 1 ∧ 2 * B.rank < Fintype.card (Fin 3) := by
  intro B
  have heq : ∀ i : Fin 3, B.offDiagRowSum i = 2 * ‖B i i‖ := fun i ↦ by
    fin_cases i <;> simp [B, offDiagRowSum_def]
  have hnot_half : ¬ B.IsHalfRowDiagDominant := fun h ↦ by
    have h0 := isHalfRowDiagDominant_iff.mp h 0
    rw [heq 0] at h0
    exact lt_irrefl _ h0
  have hvec : B = vecMulVec ![1, 1, 1] ![1, 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, vecMulVec_apply]
  have hle : B.rank ≤ 1 := by
    rw [hvec]
    exact rank_vecMulVec_le _ _
  have hge : 1 ≤ B.rank := by
    let S : Fin 1 → Fin 3 := fun _ ↦ 0
    have hsub_det : (B.submatrix S S).det ≠ 0 := by
      simp [B, S]
    calc
      1 = Fintype.card (Fin 1) := (Fintype.card_fin 1).symm
      _ = (B.submatrix S S).rank := (rank_of_det_ne_zero hsub_det).symm
      _ ≤ B.rank := rank_submatrix_le B S S
  have hrank : B.rank = 1 := le_antisymm hle hge
  exact ⟨heq, hnot_half, hrank, by rw [hrank, Fintype.card_fin]; norm_num⟩

end Witnesses

end

end Matrix
