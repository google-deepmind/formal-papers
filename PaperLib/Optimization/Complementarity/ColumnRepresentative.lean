module

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.Optimization.Complementarity.ColumnAdequate

/-!
# Column Representative Matrices and Extended Horizontal Linear Complementarity

This module develops the inverse-nonnegativity characterization of nonsingular M-matrices,
column-sufficient (`Matrix.IsColumnSufficient`, factored onto `Matrix.IsColSufficient`) and
nondegenerate (`Matrix.IsNondegenerate`) matrices, coordinatewise minimum complementarity
equivalences, horizontal and extended horizontal linear complementarity problems
(`Complementarity.IsHorizontalLCPSolution` and `Complementarity.IsEHLCPSolution`), and the
Sznajder–Gowda theory of column representative matrices (`Complementarity.columnRepresentative`,
`Complementarity.IsColumnRepresentative`) and the column `W`, column `W₀`, and column `ND`-`W`
properties:

1. **Nonsingular M-matrix inverse nonnegativity and P-matrix splitting** (`namespace Matrix`):
   `Matrix.isNonsingularMMatrix_iff_isZMatrix_and_inv_nonneg`,
   `Matrix.inv_mulVec_pos_of_inv_nonneg`, `Matrix.IsColumnSufficient`, `Matrix.IsNondegenerate`,
   `Matrix.isPMatrix_iff_isColumnSufficient_and_isNondegenerate`, and `Fin 2` separation witnesses.
2. **Minimum complementarity, HLCP, and X-column-sufficiency** (`namespace Complementarity`):
   `Complementarity.inf_eq_zero_tfae`, `Complementarity.inf_eq_zero_iff_nonneg_and_inner_eq_zero`,
   `Complementarity.IsHorizontalLCPSolution`, `Complementarity.IsXColumnSufficient`, and
   `Complementarity.isXColumnSufficient_one_left_iff`.
3. **Column representatives, multilinear determinant expansion, and `W`/`W₀`/`ND`-`W` criteria**:
   `Complementarity.isColumnRepresentative_iff_exists_diagonal_partition`,
   `Complementarity.det_sum_mul_diagonal_eq_sum_columnRepresentative`,
   `Complementarity.hasColumnNDW_iff_forall_det_ne_zero`,
   `Complementarity.hasColumnW_iff_forall_det_sum_mul_diagonal_ne_zero`,
   `Complementarity.hasColumnW_iff_isUnit_and_inv_mul`,
   `Complementarity.hasColumnW0_iff_forall_pos_det_sum_mul_diagonal_ne_zero`, and
   `Complementarity.hasColumnW_iff_hasColumnW0_and_hasColumnNDW`.
4. **Extended horizontal linear complementarity (`EHLCP`)**: `Complementarity.IsEHLCPSolution`,
   `Complementarity.ehlcpSolSet`, `m = 0` reductions to `HLCP` and `LCP`, and
   `Complementarity.IsEHLCPSolution.inf_eq_zero_forall`.

## Main declarations

- `Matrix`: `isNonsingularMMatrix_iff_isZMatrix_and_inv_nonneg`, `inv_mulVec_pos_of_inv_nonneg`,
  `IsNonsingularMMatrix.inv_mulVec_pos`, `IsColumnSufficient`, `isColumnSufficient_def`,
  `isColumnSufficient_iff`, `IsNondegenerate`, `isNondegenerate_def`, `isNondegenerate_iff`,
  `isPMatrix_iff_isColumnSufficient_and_isNondegenerate`, `IsPMatrix.isColumnSufficient`,
  `IsPMatrix.isNondegenerate`, `exists_isColumnSufficient_not_isNondegenerate_fin_two`,
  `exists_isNondegenerate_not_isColumnSufficient_fin_two`.
- `Complementarity`: `inf_eq_zero_iff_nonneg_and_mul_eq_zero`,
  `inf_eq_zero_iff_nonneg_and_dotProduct_eq_zero`, `inf_eq_zero_tfae`,
  `inf_eq_zero_iff_nonneg_and_inner_eq_zero`, `IsHorizontalLCPSolution`,
  `isHorizontalLCPSolution_def`, `isHorizontalLCPSolution_iff`, `IsXColumnSufficient`,
  `isXColumnSufficient_def`, `isXColumnSufficient_iff`, `isXColumnSufficient_one_left_iff`,
  `columnRepresentative`, `columnRepresentative_def`, `columnRepresentative_apply`,
  `IsColumnRepresentative`, `isColumnRepresentative_def`, `isColumnRepresentative_iff`,
  `isColumnRepresentative_columnRepresentative`,
  `isColumnRepresentative_iff_exists_columnRepresentative`,
  `isColumnRepresentative_iff_exists_diagonal_partition`,
  `det_sum_mul_diagonal_eq_sum_columnRepresentative`, `HasColumnW`, `hasColumnW_def`,
  `hasColumnW_iff`, `HasColumnW0`, `hasColumnW0_def`, `hasColumnW0_iff`, `HasColumnNDW`,
  `hasColumnNDW_def`, `hasColumnNDW_iff`, `hasColumnNDW_iff_forall_det_ne_zero`,
  `hasColumnW_iff_forall_det_sum_mul_diagonal_ne_zero`, `hasColumnW_iff_isUnit_and_inv_mul`,
  `hasColumnW0_iff_forall_pos_det_sum_mul_diagonal_ne_zero`, `HasColumnW.hasColumnW0`,
  `HasColumnW.hasColumnNDW`, `hasColumnW_iff_hasColumnW0_and_hasColumnNDW`, `IsEHLCPSolution`,
  `isEHLCPSolution_def`, `isEHLCPSolution_iff`, `ehlcpSolSet`, `ehlcpSolSet_def`,
  `mem_ehlcpSolSet`, `isEHLCPSolution_zero_iff_isHorizontalLCPSolution`,
  `isEHLCPSolution_one_left_iff_isLCPSolution`, `IsEHLCPSolution.inf_eq_zero_forall`.

## References

* Punit Kumar Yadav, K. Palpandi, *On Column sufficiency and Extended Horizontal Linear
  Complementarity Problem*, arXiv:2504.20377 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped BigOperators Matrix Topology

namespace Matrix

/-! ### Nonsingular M-matrix inverse nonnegativity and P-matrix splitting -/

private lemma nonneg_of_mulVec_nonneg_of_isZMatrix_of_isPMatrix {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) (hP : A.IsPMatrix) {y : ι → ℝ}
    (hy : ∀ i, 0 ≤ (A *ᵥ y) i) : ∀ i, 0 ≤ y i := by
  intro i₀
  by_contra hneg
  push Not at hneg
  let s : Finset ι := Finset.univ.filter fun i ↦ y i < 0
  have hs : s.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hneg⟩⟩
  let u : s → ℝ := fun j ↦ -y j.val
  have hu_pos : ∀ j : s, 0 < u j := fun j ↦ neg_pos.mpr (Finset.mem_filter.mp j.property).2
  have hu_ne : u ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := hs
    exact Function.ne_iff.mpr ⟨⟨j₀, hj₀⟩, (hu_pos ⟨j₀, hj₀⟩).ne'⟩
  let As : Matrix s s ℝ := A.submatrix Subtype.val Subtype.val
  obtain ⟨k, hk⟩ := (hP.submatrix_injective Subtype.val_injective).exists_mul_mulVec_pos hu_ne
  have hAsu_pos : 0 < (As *ᵥ u) k := pos_of_mul_pos_right hk (hu_pos k).le
  have hsplit : (A *ᵥ y) k.val =
      (∑ j ∈ s, A k.val j * y j) +
          ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ y j < 0), A k.val j * y j := by
    simp only [mulVec, dotProduct]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ y j < 0) _).symm
  have hsum_s : ∑ j ∈ s, A k.val j * y j = -(As *ᵥ u) k := by
    simp only [As, u, mulVec, dotProduct, submatrix_apply, mul_neg, Finset.sum_neg_distrib]
    rw [Finset.sum_coe_sort s (fun j ↦ A k.val j * y j), neg_neg]
  have hsum_compl : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ y j < 0), A k.val j * y j ≤ 0 := by
    refine Finset.sum_nonpos fun j hj ↦ ?_
    have hyj : 0 ≤ y j := not_lt.mp (Finset.mem_filter.mp hj).2
    have hkj : k.val ≠ j := fun h ↦
      (Finset.mem_filter.mp hj).2 (h ▸ (Finset.mem_filter.mp k.property).2)
    exact mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos hkj) hyj
  linarith [hy k.val]

/-- **Inverse-nonnegativity characterization of nonsingular M-matrices**: a real square matrix `A`
is a nonsingular M-matrix if and only if `A` is an invertible Z-matrix whose inverse `A⁻¹` is
entrywise nonnegative. -/
theorem isNonsingularMMatrix_iff_isZMatrix_and_inv_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} :
    A.IsNonsingularMMatrix ↔ A.IsZMatrix ∧ IsUnit A ∧ A⁻¹.IsEntrywiseNonneg := by
  constructor
  · intro hA
    refine ⟨hA.isZMatrix, hA.isUnit, ?_⟩
    rw [isEntrywiseNonneg_iff_forall_mulVec_nonneg]
    intro x hx
    have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
    have hmul : A *ᵥ (A⁻¹ *ᵥ x) = x := by rw [mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]
    exact nonneg_of_mulVec_nonneg_of_isZMatrix_of_isPMatrix hA.isZMatrix hA.isPMatrix fun i ↦ by
      rw [hmul]; exact hx i
  · rintro ⟨hZ, hunit, hinv⟩
    rw [isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
    refine ⟨hZ, isPMatrix_of_forall_exists_mul_mulVec_pos fun x hx ↦ ?_⟩
    by_contra hno; push Not at hno
    let z : ι → ℝ := fun i ↦ |x i|
    have hAz_nonpos : ∀ i, (A *ᵥ z) i ≤ 0 := fun i ↦ by
      rcases lt_trichotomy (x i) 0 with hxi_neg | hxi_zero | hxi_pos
      · have hAxi : 0 ≤ (A *ᵥ x) i := by nlinarith [hno i]
        have hle : (A *ᵥ z) i ≤ -(A *ᵥ x) i := by
          simp only [mulVec, dotProduct, z, ← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hij : i = j
          · subst hij; rw [abs_of_neg hxi_neg, mul_neg]
          · rw [show -(A i j * x j) = A i j * (-x j) by ring]
            exact mul_le_mul_of_nonpos_left (neg_le_abs (x j)) (hZ.offDiag_nonpos hij)
        linarith
      · simp only [mulVec, dotProduct, z]; refine Finset.sum_nonpos fun j _ ↦ ?_
        by_cases hij : i = j
        · subst hij; simp [hxi_zero]
        · exact mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos hij) (abs_nonneg (x j))
      · have hAxi : (A *ᵥ x) i ≤ 0 := by nlinarith [hno i]
        have hle : (A *ᵥ z) i ≤ (A *ᵥ x) i := by
          simp only [mulVec, dotProduct, z]; refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hij : i = j
          · subst hij; rw [abs_of_pos hxi_pos]
          · exact mul_le_mul_of_nonpos_left (le_abs_self (x j)) (hZ.offDiag_nonpos hij)
        linarith
    have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hunit
    have hneg_z : ∀ i, 0 ≤ -z i := fun i ↦ by
      have hnn := hinv.mulVec_nonneg (x := -(A *ᵥ z)) (fun j ↦ neg_nonneg.mpr (hAz_nonpos j)) i
      have hid : (A⁻¹ *ᵥ -(A *ᵥ z)) i = -z i := by
        rw [mulVec_neg, mulVec_mulVec, nonsing_inv_mul A hdet, one_mulVec, Pi.neg_apply]
      rwa [hid] at hnn
    exact hx (funext fun i ↦ abs_nonpos_iff.mp (by linarith [hneg_z i]))

/-- If `A` is invertible with entrywise nonnegative inverse `A⁻¹`, then `A⁻¹` maps every strictly
positive vector `x` (`∀ i, 0 < x i`) to a strictly positive vector. -/
theorem inv_mulVec_pos_of_inv_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hunit : IsUnit A) (hinv : A⁻¹.IsEntrywiseNonneg) {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    (i : ι) : 0 < (A⁻¹ *ᵥ x) i := by
  have hnn : 0 ≤ (A⁻¹ *ᵥ x) i := hinv.mulVec_nonneg (fun j ↦ (hx j).le) i
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have hsum0 : ∑ j : ι, A⁻¹ i j * x j = 0 := by simpa [mulVec, dotProduct] using h0.symm
  have hrow0 : ∀ j : ι, A⁻¹ i j = 0 := fun j ↦ by
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hinv.apply i k) (hx k).le).mp hsum0 j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hj).resolve_right (hx j).ne'
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hunit
  have h1 : (A⁻¹ * A) i i = 1 := by rw [nonsing_inv_mul A hdet, one_apply_eq]
  have h0' : (A⁻¹ * A) i i = 0 := by simp [Matrix.mul_apply, hrow0]
  linarith

/-- For any nonsingular M-matrix `A` and strictly positive vector `x`, `A⁻¹ *ᵥ x` is strictly
positive in every coordinate. -/
theorem IsNonsingularMMatrix.inv_mulVec_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    (i : ι) : 0 < (A⁻¹ *ᵥ x) i :=
  inv_mulVec_pos_of_inv_nonneg hA.isUnit
    (isNonsingularMMatrix_iff_isZMatrix_and_inv_nonneg.mp hA).2.2 hx i

/-- A real square matrix `C` is **column-sufficient** (Cottle–Pang–Stone 1992) if Hadamard
nonpositivity `x * (C *ᵥ x) ≤ 0` forces `x * (C *ᵥ x) = 0`. Factored onto
`Matrix.IsColSufficient`. -/
@[expose]
def IsColumnSufficient {ι : Type*} [Fintype ι] (C : Matrix ι ι ℝ) : Prop :=
  C.IsColSufficient

/-- Definitional expansion of `Matrix.IsColumnSufficient`. -/
theorem isColumnSufficient_def {ι : Type*} [Fintype ι] (C : Matrix ι ι ℝ) :
    C.IsColumnSufficient ↔ ∀ x : ι → ℝ, x * (C *ᵥ x) ≤ 0 → x * (C *ᵥ x) = 0 := by
  rw [IsColumnSufficient, isColSufficient_iff]
  exact ⟨fun h x hle ↦ funext (h x hle), fun h x hle i ↦ congrFun (h x hle) i⟩

/-- Logical equivalence unfolding `Matrix.IsColumnSufficient`. -/
@[simp, grind =] theorem isColumnSufficient_iff {ι : Type*} [Fintype ι] {C : Matrix ι ι ℝ} :
    C.IsColumnSufficient ↔ ∀ x : ι → ℝ, x * (C *ᵥ x) ≤ 0 → x * (C *ᵥ x) = 0 :=
  isColumnSufficient_def C

/-- A real square matrix `C` is **nondegenerate** in the complementarity sense if
`x * (C *ᵥ x) = 0` implies `x = 0`. -/
@[expose]
def IsNondegenerate {ι : Type*} [Fintype ι] (C : Matrix ι ι ℝ) : Prop :=
  ∀ x : ι → ℝ, x * (C *ᵥ x) = 0 → x = 0

/-- Definitional expansion of `Matrix.IsNondegenerate`. -/
theorem isNondegenerate_def {ι : Type*} [Fintype ι] (C : Matrix ι ι ℝ) :
    C.IsNondegenerate ↔ ∀ x : ι → ℝ, x * (C *ᵥ x) = 0 → x = 0 := Iff.rfl

/-- Logical equivalence unfolding `Matrix.IsNondegenerate`. -/
@[simp, grind =] theorem isNondegenerate_iff {ι : Type*} [Fintype ι] {C : Matrix ι ι ℝ} :
    C.IsNondegenerate ↔ ∀ x : ι → ℝ, x * (C *ᵥ x) = 0 → x = 0 := Iff.rfl

/-- **P-matrix splitting into column-sufficiency and nondegeneracy**: a real square matrix `C` is a
P-matrix if and only if `C` is both column-sufficient and nondegenerate. -/
theorem isPMatrix_iff_isColumnSufficient_and_isNondegenerate {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Matrix ι ι ℝ} :
    C.IsPMatrix ↔ C.IsColumnSufficient ∧ C.IsNondegenerate := by
  refine ⟨fun hC ↦ ⟨hC.isColSufficient, fun x heq ↦ ?_⟩, fun ⟨hcs, hnd⟩ ↦ ?_⟩
  · by_contra hx
    obtain ⟨i, hi⟩ := hC.exists_mul_mulVec_pos hx
    have h0 : x i * (C *ᵥ x) i = 0 := congrFun heq i
    linarith
  · rw [isPMatrix_iff_forall_exists_mul_mulVec_pos]
    intro x hx
    by_contra hno
    push Not at hno
    exact hx (hnd x (isColumnSufficient_iff.mp hcs x hno))

/-- Every real P-matrix is column-sufficient. -/
theorem IsPMatrix.isColumnSufficient {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ}
    (hC : C.IsPMatrix) : C.IsColumnSufficient :=
  hC.isColSufficient

/-- Every real P-matrix is nondegenerate. -/
theorem IsPMatrix.isNondegenerate {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ}
    (hC : C.IsPMatrix) : C.IsNondegenerate :=
  (isPMatrix_iff_isColumnSufficient_and_isNondegenerate.mp hC).2

/-- Concrete `Fin 2` separation witness: `Matrix.of ![![1, 1], ![1, 1]]` is column-sufficient yet
fails `Matrix.IsNondegenerate` (and therefore fails `Matrix.IsPMatrix`). -/
theorem exists_isColumnSufficient_not_isNondegenerate_fin_two :
    ∃ C : Matrix (Fin 2) (Fin 2) ℝ,
      C.IsColumnSufficient ∧ ¬ C.IsNondegenerate ∧ ¬ C.IsPMatrix := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 1]]
  have hcs : C.IsColumnSufficient := by
    rw [isColumnSufficient_iff]
    intro x hle
    have h0 : x 0 * (x 0 + x 1) ≤ 0 := by
      simpa [C, mulVec, dotProduct, Fin.sum_univ_two] using hle 0
    have h1 : x 1 * (x 0 + x 1) ≤ 0 := by
      simpa [C, mulVec, dotProduct, Fin.sum_univ_two] using hle 1
    have hsq : (x 0 + x 1) * (x 0 + x 1) ≤ 0 := by nlinarith
    have hsum : x 0 + x 1 = 0 := mul_self_eq_zero.mp (le_antisymm hsq (mul_self_nonneg _))
    ext i; fin_cases i <;> simp [C, dotProduct, Fin.sum_univ_two, hsum]
  have hnot_nd : ¬ C.IsNondegenerate := fun hnd ↦ by
    have hmul : (![(1 : ℝ), -1] : Fin 2 → ℝ) * (C *ᵥ ![(1 : ℝ), -1]) = 0 := by
      ext i; fin_cases i <;> simp [C]
    have hzero := congrFun (hnd ![(1 : ℝ), -1] hmul) 0
    norm_num at hzero
  exact ⟨C, hcs, hnot_nd, fun hP ↦ hnot_nd hP.isNondegenerate⟩

/-- Concrete `Fin 2` separation witness: `-(1 : Matrix (Fin 2) (Fin 2) ℝ)` is nondegenerate yet
fails `Matrix.IsColumnSufficient` (and therefore fails `Matrix.IsPMatrix`). -/
theorem exists_isNondegenerate_not_isColumnSufficient_fin_two :
    ∃ C : Matrix (Fin 2) (Fin 2) ℝ,
      C.IsNondegenerate ∧ ¬ C.IsColumnSufficient ∧ ¬ C.IsPMatrix := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := -1
  have hnd : C.IsNondegenerate := by
    intro x heq; ext i
    have hi : x i * (-1 *ᵥ x) i = 0 := congrFun heq i
    rw [neg_mulVec, one_mulVec, Pi.neg_apply, mul_neg, neg_eq_zero, mul_self_eq_zero] at hi
    exact hi
  have hnot_cs : ¬ C.IsColumnSufficient := fun hcs ↦ by
    let x : Fin 2 → ℝ := ![1, 0]
    have hle : x * (C *ᵥ x) ≤ 0 := fun i ↦ by fin_cases i <;> simp [C, x, neg_mulVec, one_mulVec]
    have h0 : (x * (C *ᵥ x)) 0 = 0 := congrFun (isColumnSufficient_iff.mp hcs x hle) 0
    simp [C, x, neg_mulVec, one_mulVec] at h0
  exact ⟨C, hnd, hnot_cs, fun hP ↦ hnot_cs hP.isColumnSufficient⟩

end Matrix

namespace Complementarity

/-! ### Minimum complementarity, horizontal LCP, and X-column-sufficiency -/

/-- Coordinatewise minimum complementarity: `x ⊓ y = 0` holds on `ι → ℝ` if and only if `0 ≤ x`,
`0 ≤ y`, and the Hadamard product `x * y` vanishes. -/
theorem inf_eq_zero_iff_nonneg_and_mul_eq_zero {ι : Type*} {x y : ι → ℝ} :
    x ⊓ y = 0 ↔ 0 ≤ x ∧ 0 ≤ y ∧ x * y = 0 := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, funext fun i ↦ ?_⟩
    · have hi : min (x i) (y i) = 0 := congrFun h i
      change 0 ≤ x i; rw [← hi]; exact inf_le_left
    · have hi : min (x i) (y i) = 0 := congrFun h i
      change 0 ≤ y i; rw [← hi]; exact inf_le_right
    · have hi : min (x i) (y i) = 0 := congrFun h i
      rcases min_choice (x i) (y i) with hmin | hmin <;> rw [hmin] at hi <;> simp [hi]
  · rintro ⟨hx, hy, hmul⟩
    ext i
    change min (x i) (y i) = 0
    rcases mul_eq_zero.mp (congrFun hmul i) with hxi | hyi
    · rw [hxi]; exact min_eq_left (hy i)
    · rw [hyi]; exact min_eq_right (hx i)

/-- Over a finite index type, `x ⊓ y = 0` holds on `ι → ℝ` if and only if `0 ≤ x`, `0 ≤ y`, and
`x ⬝ᵥ y = 0`. -/
theorem inf_eq_zero_iff_nonneg_and_dotProduct_eq_zero {ι : Type*} [Fintype ι] {x y : ι → ℝ} :
    x ⊓ y = 0 ↔ 0 ≤ x ∧ 0 ≤ y ∧ x ⬝ᵥ y = 0 := by
  rw [inf_eq_zero_iff_nonneg_and_mul_eq_zero]
  refine and_congr_right fun hx ↦ and_congr_right fun hy ↦ ?_
  refine ⟨fun hmul ↦ Finset.sum_eq_zero fun i _ ↦ congrFun hmul i, fun hdot ↦ funext fun i ↦ ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hx j) (hy j)).mp
    hdot i (Finset.mem_univ i)

/-- Three-way equivalence (`List.TFAE`) between `x ⊓ y = 0`, Hadamard complementarity
`0 ≤ x ∧ 0 ≤ y ∧ x * y = 0`, and dot-product complementarity `0 ≤ x ∧ 0 ≤ y ∧ x ⬝ᵥ y = 0`. -/
theorem inf_eq_zero_tfae {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    List.TFAE [x ⊓ y = 0, 0 ≤ x ∧ 0 ≤ y ∧ x * y = 0, 0 ≤ x ∧ 0 ≤ y ∧ x ⬝ᵥ y = 0] := by
  tfae_have 1 ↔ 2 := inf_eq_zero_iff_nonneg_and_mul_eq_zero
  tfae_have 1 ↔ 3 := inf_eq_zero_iff_nonneg_and_dotProduct_eq_zero
  tfae_finish

/-- Euclidean inner-product characterization of coordinatewise minimum complementarity on
`EuclideanSpace ℝ ι`. -/
theorem inf_eq_zero_iff_nonneg_and_inner_eq_zero {ι : Type*} [Fintype ι]
    {x y : EuclideanSpace ℝ ι} :
    x.ofLp ⊓ y.ofLp = 0 ↔ 0 ≤ x.ofLp ∧ 0 ≤ y.ofLp ∧ inner ℝ x y = 0 := by
  have hinner : inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
    rw [PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hinner, inf_eq_zero_iff_nonneg_and_dotProduct_eq_zero]

/-- A pair `(x, y)` solves the **horizontal linear complementarity problem** `HLCP(C₀, C₁, q)` if
`C₀ *ᵥ x - C₁ *ᵥ y = q` and `x ⊓ y = 0`. -/
@[expose]
def IsHorizontalLCPSolution {ι : Type*} [Fintype ι] (C₀ C₁ : Matrix ι ι ℝ) (q x y : ι → ℝ) : Prop :=
  C₀ *ᵥ x - C₁ *ᵥ y = q ∧ x ⊓ y = 0

/-- Definitional expansion of `Complementarity.IsHorizontalLCPSolution`. -/
theorem isHorizontalLCPSolution_def {ι : Type*} [Fintype ι] (C₀ C₁ : Matrix ι ι ℝ)
    (q x y : ι → ℝ) :
    IsHorizontalLCPSolution C₀ C₁ q x y ↔ C₀ *ᵥ x - C₁ *ᵥ y = q ∧ x ⊓ y = 0 := Iff.rfl

/-- Logical equivalence unfolding `Complementarity.IsHorizontalLCPSolution`. -/
@[simp, grind =] theorem isHorizontalLCPSolution_iff {ι : Type*} [Fintype ι]
    {C₀ C₁ : Matrix ι ι ℝ} {q x y : ι → ℝ} :
    IsHorizontalLCPSolution C₀ C₁ q x y ↔ C₀ *ᵥ x - C₁ *ᵥ y = q ∧ x ⊓ y = 0 := Iff.rfl

/-- A matrix pair `(C₀, C₁)` is **X-column-sufficient** (Mangasarian–Pang 1995) if
`C₀ *ᵥ x₀ - C₁ *ᵥ x₁ = 0` and `x₀ * x₁ ≤ 0` imply `x₀ * x₁ = 0`. -/
@[expose]
def IsXColumnSufficient {ι : Type*} [Fintype ι] (C₀ C₁ : Matrix ι ι ℝ) : Prop :=
  ∀ x₀ x₁ : ι → ℝ, C₀ *ᵥ x₀ - C₁ *ᵥ x₁ = 0 → x₀ * x₁ ≤ 0 → x₀ * x₁ = 0

/-- Definitional expansion of `Complementarity.IsXColumnSufficient`. -/
theorem isXColumnSufficient_def {ι : Type*} [Fintype ι] (C₀ C₁ : Matrix ι ι ℝ) :
    IsXColumnSufficient C₀ C₁ ↔
      ∀ x₀ x₁ : ι → ℝ, C₀ *ᵥ x₀ - C₁ *ᵥ x₁ = 0 → x₀ * x₁ ≤ 0 → x₀ * x₁ = 0 := Iff.rfl

/-- Logical equivalence unfolding `Complementarity.IsXColumnSufficient`. -/
@[simp, grind =] theorem isXColumnSufficient_iff {ι : Type*} [Fintype ι] {C₀ C₁ : Matrix ι ι ℝ} :
    IsXColumnSufficient C₀ C₁ ↔
      ∀ x₀ x₁ : ι → ℝ, C₀ *ᵥ x₀ - C₁ *ᵥ x₁ = 0 → x₀ * x₁ ≤ 0 → x₀ * x₁ = 0 := Iff.rfl

/-- The pair `(1, C)` is X-column-sufficient if and only if `C` is column-sufficient. -/
theorem isXColumnSufficient_one_left_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} : IsXColumnSufficient 1 C ↔ C.IsColumnSufficient := by
  rw [isXColumnSufficient_iff, Matrix.isColumnSufficient_iff]
  refine ⟨fun h x hle ↦ ?_, fun h x₀ x₁ heq hle ↦ ?_⟩
  · have hcomm : (C *ᵥ x) * x = x * (C *ᵥ x) := mul_comm _ _
    exact hcomm ▸ h (C *ᵥ x) x (by rw [Matrix.one_mulVec, sub_self]) (hcomm ▸ hle)
  · have hx₀ : x₀ = C *ᵥ x₁ := sub_eq_zero.mp (by rwa [Matrix.one_mulVec] at heq)
    subst hx₀; rw [mul_comm] at hle ⊢; exact h x₁ hle

/-! ### Column representatives and multilinear determinant expansion -/

/-- The **column representative matrix** of a tuple `C : Fin (k + 1) → Matrix ι ι ℝ` selected by
`σ : ι → Fin (k + 1)`, whose `j`-th column is the `j`-th column of `C (σ j)`. -/
@[expose]
def columnRepresentative {k : ℕ} {ι : Type*} (C : Fin (k + 1) → Matrix ι ι ℝ)
    (σ : ι → Fin (k + 1)) : Matrix ι ι ℝ := Matrix.of fun r j ↦ C (σ j) r j

/-- Definitional expansion of `Complementarity.columnRepresentative`. -/
theorem columnRepresentative_def {k : ℕ} {ι : Type*} (C : Fin (k + 1) → Matrix ι ι ℝ)
    (σ : ι → Fin (k + 1)) : columnRepresentative C σ = Matrix.of fun r j ↦ C (σ j) r j := rfl

/-- Entrywise evaluation of `Complementarity.columnRepresentative`. -/
@[simp, grind =] theorem columnRepresentative_apply {k : ℕ} {ι : Type*}
    (C : Fin (k + 1) → Matrix ι ι ℝ) (σ : ι → Fin (k + 1)) (r j : ι) :
    columnRepresentative C σ r j = C (σ j) r j := rfl

/-- A matrix `R : Matrix ι ι ℝ` is a **column representative** of `C : Fin (k + 1) → Matrix ι ι ℝ`
if every column `j : ι` of `R` coincides with the `j`-th column of `C i` for some `i`. -/
@[expose]
def IsColumnRepresentative {k : ℕ} {ι : Type*} (C : Fin (k + 1) → Matrix ι ι ℝ)
    (R : Matrix ι ι ℝ) : Prop := ∀ j : ι, ∃ i : Fin (k + 1), ∀ r : ι, R r j = C i r j

/-- Definitional expansion of `Complementarity.IsColumnRepresentative`. -/
theorem isColumnRepresentative_def {k : ℕ} {ι : Type*} (C : Fin (k + 1) → Matrix ι ι ℝ)
    (R : Matrix ι ι ℝ) :
    IsColumnRepresentative C R ↔ ∀ j : ι, ∃ i : Fin (k + 1), ∀ r : ι, R r j = C i r j := Iff.rfl

/-- Logical equivalence unfolding `Complementarity.IsColumnRepresentative`. -/
@[simp, grind =] theorem isColumnRepresentative_iff {k : ℕ} {ι : Type*}
    {C : Fin (k + 1) → Matrix ι ι ℝ} {R : Matrix ι ι ℝ} :
    IsColumnRepresentative C R ↔ ∀ j : ι, ∃ i : Fin (k + 1), ∀ r : ι, R r j = C i r j := Iff.rfl

/-- Every `Complementarity.columnRepresentative C σ` satisfies
`Complementarity.IsColumnRepresentative C`. -/
theorem isColumnRepresentative_columnRepresentative {k : ℕ} {ι : Type*}
    (C : Fin (k + 1) → Matrix ι ι ℝ) (σ : ι → Fin (k + 1)) :
    IsColumnRepresentative C (columnRepresentative C σ) := fun j ↦ ⟨σ j, fun _ ↦ rfl⟩

/-- `R` is a column representative of `C` if and only if `R = columnRepresentative C σ` for some
selector `σ : ι → Fin (k + 1)`. -/
theorem isColumnRepresentative_iff_exists_columnRepresentative {k : ℕ} {ι : Type*}
    {C : Fin (k + 1) → Matrix ι ι ℝ} {R : Matrix ι ι ℝ} :
    IsColumnRepresentative C R ↔ ∃ σ : ι → Fin (k + 1), R = columnRepresentative C σ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ isColumnRepresentative_columnRepresentative C σ⟩
  choose σ hσ using h
  exact ⟨σ, Matrix.ext fun r j ↦ hσ j r⟩

private lemma columnRepresentative_eq_sum_mul_diagonal {k : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (C : Fin (k + 1) → Matrix ι ι ℝ) (σ : ι → Fin (k + 1)) :
    columnRepresentative C σ =
      ∑ i : Fin (k + 1), C i * Matrix.diagonal (fun j ↦ if i = σ j then (1 : ℝ) else 0) := by
  ext r j; simp [Matrix.sum_apply, Matrix.mul_diagonal]

/-- **Diagonal `{0, 1}`-partition characterization of column representatives**: `R` is a column
representative of `C` if and only if `R = ∑ i, C i * Matrix.diagonal (I i)` for `{0, 1}`-valued
vectors `I i : ι → ℝ` that are pairwise complementary (`I i₁ j * I i₂ j = 0` for `i₁ < i₂`) and
sum to `1` at every column `j`. -/
theorem isColumnRepresentative_iff_exists_diagonal_partition {k : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Fin (k + 1) → Matrix ι ι ℝ} {R : Matrix ι ι ℝ} :
    IsColumnRepresentative C R ↔
      ∃ I : Fin (k + 1) → ι → ℝ,
        (∀ i j, I i j = 0 ∨ I i j = 1) ∧
        (∀ i₁ i₂ : Fin (k + 1), i₁ < i₂ → ∀ j, I i₁ j * I i₂ j = 0) ∧
        (∀ j, ∑ i : Fin (k + 1), I i j = 1) ∧
        R = ∑ i : Fin (k + 1), C i * Matrix.diagonal (I i) := by
  constructor
  · rw [isColumnRepresentative_iff_exists_columnRepresentative]
    rintro ⟨σ, rfl⟩
    refine ⟨fun i j ↦ if i = σ j then 1 else 0,
      fun i j ↦ by by_cases hi : i = σ j <;> simp [hi],
      fun i₁ i₂ hlt j ↦ ?_, fun j ↦ by simp, columnRepresentative_eq_sum_mul_diagonal C σ⟩
    by_cases hi₁ : i₁ = σ j
    · simp [hi₁, show i₂ ≠ σ j from hi₁ ▸ hlt.ne']
    · simp [hi₁]
  · rintro ⟨I, h01, horth, hsum, rfl⟩ j
    have hex : ∃ i₀ : Fin (k + 1), I i₀ j ≠ 0 := by
      by_contra hzero; push Not at hzero
      have h10 : (1 : ℝ) = 0 := (hsum j).symm.trans (Finset.sum_eq_zero fun i _ ↦ hzero i)
      norm_num at h10
    obtain ⟨i₀, hi₀_ne⟩ := hex
    have hi₀ : I i₀ j = 1 := (h01 i₀ j).resolve_left hi₀_ne
    have hother : ∀ i : Fin (k + 1), i ≠ i₀ → I i j = 0 := fun i hne ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simpa [hi₀] using horth i i₀ hlt j
      · simpa [hi₀] using horth i₀ i hgt j
    refine ⟨i₀, fun r ↦ ?_⟩
    rw [Matrix.sum_apply, Finset.sum_eq_single i₀]
    · simp [Matrix.mul_diagonal, hi₀]
    · intro i _ hne; simp [Matrix.mul_diagonal, hother i hne]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem

/-- **Multilinear determinant expansion for column-scaled matrix sums**: for any tuple
`C : Fin (k + 1) → Matrix ι ι ℝ` and diagonal weights `D : Fin (k + 1) → ι → ℝ`,
`det (∑ i, C i * diagonal (D i)) = ∑ σ, (∏ j, D (σ j) j) * det (columnRepresentative C σ)`. -/
theorem det_sum_mul_diagonal_eq_sum_columnRepresentative {k : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (C : Fin (k + 1) → Matrix ι ι ℝ) (D : Fin (k + 1) → ι → ℝ) :
    (∑ i : Fin (k + 1), C i * Matrix.diagonal (D i)).det =
      ∑ σ : ι → Fin (k + 1), (∏ j : ι, D (σ j) j) * (columnRepresentative C σ).det := by
  let L : (ι → ι → ℝ) →ₘₗ[ℝ] ℝ :=
    (Matrix.detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ).toMultilinearMap
  have hM : ((∑ i : Fin (k + 1), C i * Matrix.diagonal (D i))ᵀ : ι → ι → ℝ) =
      fun j ↦ ∑ i : Fin (k + 1), D i j • fun r ↦ C i r j := by
    ext j r; simp [Matrix.sum_apply, Matrix.mul_diagonal, mul_comm]
  calc
    (∑ i : Fin (k + 1), C i * Matrix.diagonal (D i)).det
        = L ((∑ i : Fin (k + 1), C i * Matrix.diagonal (D i))ᵀ) := by
          rw [← Matrix.det_transpose]; rfl
    _ = ∑ σ : ι → Fin (k + 1), L (fun j ↦ D (σ j) j • fun r ↦ C (σ j) r j) := by
          rw [hM, L.map_sum]
    _ = ∑ σ : ι → Fin (k + 1), (∏ j : ι, D (σ j) j) * (columnRepresentative C σ).det := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [L.map_smul_univ, smul_eq_mul]
          exact congrArg _ (Matrix.det_transpose (columnRepresentative C σ))

/-! ### Column `W`, column `W₀`, and column `ND`-`W` properties -/

/-- A tuple `C : Fin (k + 1) → Matrix ι ι ℝ` has the **column `W`-property** (Sznajder–Gowda 1995)
if either every column representative of `C` has strictly positive determinant or every column
representative of `C` has strictly negative determinant. -/
@[expose]
def HasColumnW {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Fin (k + 1) → Matrix ι ι ℝ) : Prop :=
  (∀ R, IsColumnRepresentative C R → 0 < R.det) ∨
    (∀ R, IsColumnRepresentative C R → R.det < 0)

/-- Definitional expansion of `Complementarity.HasColumnW`. -/
theorem hasColumnW_def {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Fin (k + 1) → Matrix ι ι ℝ) :
    HasColumnW C ↔ (∀ R, IsColumnRepresentative C R → 0 < R.det) ∨
      (∀ R, IsColumnRepresentative C R → R.det < 0) := Iff.rfl

/-- Logical equivalence unfolding `Complementarity.HasColumnW`. -/
@[simp, grind =] theorem hasColumnW_iff {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Fin (k + 1) → Matrix ι ι ℝ} :
    HasColumnW C ↔ (∀ R, IsColumnRepresentative C R → 0 < R.det) ∨
      (∀ R, IsColumnRepresentative C R → R.det < 0) := Iff.rfl

/-- A tuple `C : Fin (k + 1) → Matrix ι ι ℝ` has the **column `W₀`-property** (Sznajder–Gowda
1995) if all column representatives have nonnegative determinant with at least one strictly
positive, or all have nonpositive determinant with at least one strictly negative. -/
@[expose]
def HasColumnW0 {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Fin (k + 1) → Matrix ι ι ℝ) : Prop :=
  ((∀ R, IsColumnRepresentative C R → 0 ≤ R.det) ∧ (∃ R, IsColumnRepresentative C R ∧ 0 < R.det)) ∨
    ((∀ R, IsColumnRepresentative C R → R.det ≤ 0) ∧ (∃ R, IsColumnRepresentative C R ∧ R.det < 0))

/-- Definitional expansion of `Complementarity.HasColumnW0`. -/
theorem hasColumnW0_def {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Fin (k + 1) → Matrix ι ι ℝ) : HasColumnW0 C ↔
    ((∀ R, IsColumnRepresentative C R → 0 ≤ R.det) ∧
        (∃ R, IsColumnRepresentative C R ∧ 0 < R.det)) ∨
      ((∀ R, IsColumnRepresentative C R → R.det ≤ 0) ∧
        (∃ R, IsColumnRepresentative C R ∧ R.det < 0)) := Iff.rfl

/-- Logical equivalence unfolding `Complementarity.HasColumnW0`. -/
@[simp, grind =] theorem hasColumnW0_iff {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Fin (k + 1) → Matrix ι ι ℝ} : HasColumnW0 C ↔
    ((∀ R, IsColumnRepresentative C R → 0 ≤ R.det) ∧
        (∃ R, IsColumnRepresentative C R ∧ 0 < R.det)) ∨
      ((∀ R, IsColumnRepresentative C R → R.det ≤ 0) ∧
        (∃ R, IsColumnRepresentative C R ∧ R.det < 0)) := Iff.rfl

/-- A tuple `C : Fin (k + 1) → Matrix ι ι ℝ` has the **column `ND`-`W` property**
(Sznajder–Gowda 1995) if `C 0 *ᵥ x 0 = ∑ i : Fin k, C i.succ *ᵥ x i.succ` with pairwise orthogonal
supports `x i * x j = 0` (`i < j`) implies `x = 0`. -/
@[expose]
def HasColumnNDW {k : ℕ} {ι : Type*} [Fintype ι] (C : Fin (k + 1) → Matrix ι ι ℝ) : Prop :=
  ∀ x : Fin (k + 1) → ι → ℝ, C 0 *ᵥ x 0 = (∑ i : Fin k, C i.succ *ᵥ x i.succ) →
    (∀ i j : Fin (k + 1), i < j → x i * x j = 0) → x = 0

/-- Definitional expansion of `Complementarity.HasColumnNDW`. -/
theorem hasColumnNDW_def {k : ℕ} {ι : Type*} [Fintype ι] (C : Fin (k + 1) → Matrix ι ι ℝ) :
    HasColumnNDW C ↔ ∀ x : Fin (k + 1) → ι → ℝ,
      C 0 *ᵥ x 0 = (∑ i : Fin k, C i.succ *ᵥ x i.succ) →
        (∀ i j : Fin (k + 1), i < j → x i * x j = 0) → x = 0 := Iff.rfl

/-- Logical equivalence unfolding `Complementarity.HasColumnNDW`. -/
@[simp, grind =] theorem hasColumnNDW_iff {k : ℕ} {ι : Type*} [Fintype ι]
    {C : Fin (k + 1) → Matrix ι ι ℝ} :
    HasColumnNDW C ↔ ∀ x : Fin (k + 1) → ι → ℝ,
      C 0 *ᵥ x 0 = (∑ i : Fin k, C i.succ *ᵥ x i.succ) →
        (∀ i j : Fin (k + 1), i < j → x i * x j = 0) → x = 0 := Iff.rfl

private lemma sub_sum_mulVec_eq_columnRepresentative_mulVec {k : ℕ} {ι : Type*} [Fintype ι]
    (C : Fin (k + 1) → Matrix ι ι ℝ) {x : Fin (k + 1) → ι → ℝ} {σ : ι → Fin (k + 1)}
    (hvanish : ∀ (i : Fin (k + 1)) (b : ι), i ≠ σ b → x i b = 0) :
    C 0 *ᵥ x 0 - ∑ i : Fin k, C i.succ *ᵥ x i.succ =
      columnRepresentative C σ *ᵥ fun b ↦ x 0 b - ∑ i : Fin k, x i.succ b := by
  ext a
  simp only [Pi.sub_apply, Finset.sum_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  cases hσ : σ b using Fin.cases with
  | zero =>
    have hs : ∀ i : Fin k, x i.succ b = 0 := fun i ↦ hvanish i.succ b (hσ ▸ Fin.succ_ne_zero i)
    simp [hσ, hs]
  | succ m =>
    have hx0 : x 0 b = 0 := hvanish 0 b (hσ ▸ (Fin.succ_ne_zero m).symm)
    have ho : ∀ i : Fin k, i ≠ m → x i.succ b = 0 := fun i him ↦
      hvanish i.succ b (hσ ▸ fun h ↦ him (Fin.succ_inj.mp h))
    have hsv : ∑ i : Fin k, x i.succ b = x m.succ b :=
      Finset.sum_eq_single m (fun i _ him ↦ ho i him) (fun hm ↦ absurd (Finset.mem_univ m) hm)
    have hsC : ∑ i : Fin k, C i.succ a b * x i.succ b = C m.succ a b * x m.succ b :=
      Finset.sum_eq_single m (fun i _ him ↦ by simp [ho i him])
        (fun hm ↦ absurd (Finset.mem_univ m) hm)
    simp only [hσ, hx0, hsv, hsC, columnRepresentative_apply]; ring

/-- **Nonsingularity characterization of column `ND`-`W`**: `HasColumnNDW C` holds if and only if
every column representative `R` of `C` has nonzero determinant. -/
theorem hasColumnNDW_iff_forall_det_ne_zero {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Fin (k + 1) → Matrix ι ι ℝ} :
    HasColumnNDW C ↔ ∀ R, IsColumnRepresentative C R → R.det ≠ 0 := by
  constructor
  · intro hNDW R hR hdet
    obtain ⟨σ, rfl⟩ := isColumnRepresentative_iff_exists_columnRepresentative.mp hR
    obtain ⟨v, hv_ne, hRv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let x : Fin (k + 1) → ι → ℝ := Fin.cons (fun b ↦ if σ b = 0 then v b else 0)
      (fun i b ↦ if σ b = i.succ then -v b else 0)
    have hvanish : ∀ (i : Fin (k + 1)) (b : ι), i ≠ σ b → x i b = 0 := fun i b hne ↦ by
      cases i using Fin.cases with | zero => simp [x, hne.symm] | succ m => simp [x, hne.symm]
    have hv_eq : (fun b ↦ x 0 b - ∑ i : Fin k, x i.succ b) = v := by
      ext b; cases hσ : σ b using Fin.cases with
      | zero =>
        simp [x, hσ, fun i : Fin k ↦ hvanish i.succ b (hσ ▸ Fin.succ_ne_zero i)]
      | succ m =>
        have hsv : ∑ i : Fin k, x i.succ b = x m.succ b := Finset.sum_eq_single m
          (fun i _ him ↦ hvanish i.succ b (hσ ▸ fun h ↦ him (Fin.succ_inj.mp h)))
          (fun hm ↦ absurd (Finset.mem_univ m) hm)
        rw [hvanish 0 b (hσ ▸ (Fin.succ_ne_zero m).symm), hsv]; simp [x, hσ]
    have hlin : C 0 *ᵥ x 0 = ∑ i : Fin k, C i.succ *ᵥ x i.succ := sub_eq_zero.mp <| by
      rw [sub_sum_mulVec_eq_columnRepresentative_mulVec C hvanish, hv_eq, hRv]
    have horth : ∀ i j : Fin (k + 1), i < j → x i * x j = 0 := fun i j hlt ↦ funext fun b ↦ by
      by_cases hi : i = σ b
      · simp [hvanish j b (hi ▸ hlt.ne')]
      · simp [hvanish i b hi]
    have hx0 : x = 0 := hNDW x hlin horth
    exact hv_ne (hv_eq.symm.trans (funext fun b ↦ by simp [hx0]))
  · intro hdet x hlin horth; classical
    let σ : ι → Fin (k + 1) := fun b ↦
      if h : ∃ i : Fin (k + 1), x i b ≠ 0 then Classical.choose h else 0
    have hvanish : ∀ (i : Fin (k + 1)) (b : ι), i ≠ σ b → x i b = 0 := fun i b hne ↦ by
      by_contra hxi
      have hex : ∃ i' : Fin (k + 1), x i' b ≠ 0 := ⟨i, hxi⟩
      have hσ_spec : x (σ b) b ≠ 0 := by simpa [σ, hex] using Classical.choose_spec hex
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact mul_ne_zero hxi hσ_spec (congrFun (horth i (σ b) hlt) b)
      · exact mul_ne_zero hσ_spec hxi (congrFun (horth (σ b) i hgt) b)
    let v : ι → ℝ := fun b ↦ x 0 b - ∑ i : Fin k, x i.succ b
    have hRv : columnRepresentative C σ *ᵥ v = 0 := by
      rw [← sub_sum_mulVec_eq_columnRepresentative_mulVec C hvanish, hlin, sub_self]
    have hv0 : v = 0 := Matrix.mulVec_injective_of_det_ne_zero
      (hdet _ (isColumnRepresentative_columnRepresentative C σ)) (by simpa using hRv)
    ext i b; by_cases hi : i = σ b
    · subst hi; have hvb : v b = 0 := congrFun hv0 b
      cases hσ : σ b using Fin.cases with
      | zero =>
        simp only [v, fun j : Fin k ↦ hvanish j.succ b (hσ ▸ Fin.succ_ne_zero j),
          Finset.sum_const_zero, sub_zero] at hvb
        simpa [hσ] using hvb
      | succ m =>
        have hsv : ∑ j : Fin k, x j.succ b = x m.succ b := Finset.sum_eq_single m
          (fun j _ hjm ↦ hvanish j.succ b (hσ ▸ fun h ↦ hjm (Fin.succ_inj.mp h)))
          (fun hm ↦ absurd (Finset.mem_univ m) hm)
        simp only [v, hvanish 0 b (hσ ▸ (Fin.succ_ne_zero m).symm), hsv, zero_sub,
          neg_eq_zero] at hvb
        simpa [hσ] using hvb
    · exact hvanish i b hi

private lemma mul_pos_of_continuousOn_Icc_ne_zero {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 1)) (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0) :
    0 < f 0 * f 1 := by
  have hf0 : f 0 ≠ 0 := hne 0 ⟨le_rfl, zero_le_one⟩
  have hf1 : f 1 ≠ 0 := hne 1 ⟨zero_le_one, le_rfl⟩
  by_contra hle; push Not at hle
  rcases lt_or_gt_of_ne hf0 with hf0_neg | hf0_pos
  · obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont
      ⟨hf0_neg.le, by nlinarith⟩
    exact hne t ht ht0
  · obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont
      ⟨by nlinarith, hf0_pos.le⟩
    exact hne t ht ht0

private lemma continuous_finset_sum_real {α β : Type*} [TopologicalSpace α] (s : Finset β)
    {f : β → α → ℝ} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a ↦ ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert b s hbs ih =>
    have h : (fun a ↦ ∑ c ∈ insert b s, f c a) = f b + fun a ↦ ∑ c ∈ s, f c a :=
      funext fun a ↦ Finset.sum_insert hbs
    rw [h]; exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma continuous_det_sum_mul_diagonal {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Fin (k + 1) → Matrix ι ι ℝ) :
    Continuous (fun D : Fin (k + 1) → ι → ℝ ↦
      (∑ i : Fin (k + 1), C i * Matrix.diagonal (D i)).det) := by
  refine (continuous_matrix fun r j ↦ ?_).matrix_det
  simp_rw [Matrix.sum_apply, Matrix.mul_diagonal]
  exact continuous_finset_sum_real Finset.univ fun i _ ↦
    continuous_const.mul ((continuous_apply j).comp (continuous_apply i))

private lemma sum_mul_ne_zero_of_nonneg {α : Type*} [Fintype α] {w f : α → ℝ} {a₀ : α}
    (hw : ∀ a, 0 ≤ w a) (hw₀ : 0 < w a₀)
    (hf : (∀ a, 0 ≤ f a) ∧ 0 < f a₀ ∨ (∀ a, f a ≤ 0) ∧ f a₀ < 0) :
    (∑ a : α, w a * f a) ≠ 0 := by
  rcases hf with ⟨hf0, hfa₀⟩ | ⟨hf0, hfa₀⟩
  · exact (Finset.sum_pos' (fun a _ ↦ mul_nonneg (hw a) (hf0 a))
      ⟨a₀, Finset.mem_univ a₀, mul_pos hw₀ hfa₀⟩).ne'
  · have hpos : 0 < ∑ a : α, -(w a * f a) :=
      Finset.sum_pos' (fun a _ ↦ by
          rw [← mul_neg]; exact mul_nonneg (hw a) (neg_nonneg.mpr (hf0 a)))
        ⟨a₀, Finset.mem_univ a₀, by rw [← mul_neg]; exact mul_pos hw₀ (neg_pos.mpr hfa₀)⟩
    rw [Finset.sum_neg_distrib, neg_pos] at hpos; exact hpos.ne

private lemma mul_pos_det_sum_mul_diagonal_of_segment {k : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (C : Fin (k + 1) → Matrix ι ι ℝ) (D₀ D₁ : Fin (k + 1) → ι → ℝ)
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∑ i, C i * Matrix.diagonal (fun r ↦ (1 - t) * D₀ i r + t * D₁ i r)).det ≠ 0) :
    0 < (∑ i, C i * Matrix.diagonal (D₀ i)).det * (∑ i, C i * Matrix.diagonal (D₁ i)).det := by
  let path : ℝ → Fin (k + 1) → ι → ℝ := fun t i r ↦ (1 - t) * D₀ i r + t * D₁ i r
  have hcont_path : Continuous path := continuous_pi fun i ↦ continuous_pi fun r ↦
    ((continuous_const.sub continuous_id).mul (continuous_const (y := D₀ i r))).add
      (continuous_id.mul (continuous_const (y := D₁ i r)))
  have hcont : ContinuousOn (fun t : ℝ ↦ (∑ i, C i * Matrix.diagonal (path t i)).det)
      (Set.Icc 0 1) := ((continuous_det_sum_mul_diagonal C).comp hcont_path).continuousOn
  have hprod := mul_pos_of_continuousOn_Icc_ne_zero hcont hne
  have hp0 : path 0 = D₀ := by ext i r; simp [path]
  have hp1 : path 1 = D₁ := by ext i r; simp [path]
  simpa [Function.comp_def, hp0, hp1] using hprod

/-- **Nonnegative diagonal scaling characterization of column `W`**: `HasColumnW C` holds if and
only if `(∑ i, C i * Matrix.diagonal (D i)).det ≠ 0` for all `D ≥ 0` with `∀ r, 0 < ∑ i, D i r`. -/
theorem hasColumnW_iff_forall_det_sum_mul_diagonal_ne_zero {k : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Fin (k + 1) → Matrix ι ι ℝ} :
    HasColumnW C ↔ ∀ D : Fin (k + 1) → ι → ℝ, (∀ i r, 0 ≤ D i r) → (∀ r, 0 < ∑ i, D i r) →
      (∑ i, C i * Matrix.diagonal (D i)).det ≠ 0 := by
  constructor
  · intro hW D hD0 hDsum
    have hsum_pos : 0 < ∑ σ : ι → Fin (k + 1), ∏ j : ι, D (σ j) j := by
      rw [← Fintype.prod_sum fun j i ↦ D i j]; exact Finset.prod_pos fun j _ ↦ hDsum j
    have hex_pos : ∃ σ₀ : ι → Fin (k + 1), 0 < ∏ j : ι, D (σ₀ j) j := by
      by_contra hno; push Not at hno
      linarith [Finset.sum_nonpos fun σ (_ : σ ∈ Finset.univ) ↦ hno σ]
    obtain ⟨σ₀, hσ₀⟩ := hex_pos
    rw [det_sum_mul_diagonal_eq_sum_columnRepresentative]
    refine sum_mul_ne_zero_of_nonneg (fun σ ↦ Finset.prod_nonneg fun j _ ↦ hD0 _ _) hσ₀ ?_
    rcases hW with hpos | hneg
    · exact Or.inl ⟨fun σ ↦ (hpos _ (isColumnRepresentative_columnRepresentative C σ)).le,
        hpos _ (isColumnRepresentative_columnRepresentative C σ₀)⟩
    · exact Or.inr ⟨fun σ ↦ (hneg _ (isColumnRepresentative_columnRepresentative C σ)).le,
        hneg _ (isColumnRepresentative_columnRepresentative C σ₀)⟩
  · intro hD
    let ind : (ι → Fin (k + 1)) → Fin (k + 1) → ι → ℝ := fun σ i r ↦ if i = σ r then 1 else 0
    have hind_det : ∀ σ, (∑ i, C i * Matrix.diagonal (ind σ i)).det =
        (columnRepresentative C σ).det := fun σ ↦ by rw [← columnRepresentative_eq_sum_mul_diagonal]
    let σ₀ : ι → Fin (k + 1) := fun _ ↦ 0
    have h0_ne : (columnRepresentative C σ₀).det ≠ 0 := hind_det σ₀ ▸
      hD (ind σ₀) (fun i r ↦ by by_cases hi : i = σ₀ r <;> simp [ind, hi]) (fun r ↦ by simp [ind])
    have hsame : ∀ σ : ι → Fin (k + 1),
        0 < (columnRepresentative C σ₀).det * (columnRepresentative C σ).det := fun σ ↦ by
      rw [← hind_det σ₀, ← hind_det σ]
      refine mul_pos_det_sum_mul_diagonal_of_segment C (ind σ₀) (ind σ) fun t ht ↦
        hD _ (fun i r ↦ ?_) (fun r ↦ ?_)
      · have h0 : 0 ≤ ind σ₀ i r := by by_cases h : i = σ₀ r <;> simp [ind, h]
        have h1 : 0 ≤ ind σ i r := by by_cases h : i = σ r <;> simp [ind, h]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) h0) (mul_nonneg ht.1 h1)
      · have hs : ∑ i, ((1 - t) * ind σ₀ i r + t * ind σ i r) =
            (1 - t) * (∑ i, ind σ₀ i r) + t * ∑ i, ind σ i r := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [hs]; simp [ind]
    rcases lt_or_gt_of_ne h0_ne with hneg0 | hpos0
    · right; intro R hR
      obtain ⟨σ, rfl⟩ := isColumnRepresentative_iff_exists_columnRepresentative.mp hR
      nlinarith [hsame σ]
    · left; intro R hR
      obtain ⟨σ, rfl⟩ := isColumnRepresentative_iff_exists_columnRepresentative.mp hR
      exact pos_of_mul_pos_right (hsame σ) hpos0.le

/-- **Leading-block normalization of column `W`**: `HasColumnW C` holds if and only if `C 0` is a
unit and `(1, (C 0)⁻¹ * C 1, …, (C 0)⁻¹ * C k)` has the column `W`-property. -/
theorem hasColumnW_iff_isUnit_and_inv_mul {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Fin (k + 1) → Matrix ι ι ℝ} :
    HasColumnW C ↔ IsUnit (C 0) ∧ HasColumnW (Fin.cons 1 fun i : Fin k ↦ (C 0)⁻¹ * C i.succ) := by
  let C' : Fin (k + 1) → Matrix ι ι ℝ := Fin.cons 1 fun i : Fin k ↦ (C 0)⁻¹ * C i.succ
  have hC0_rep : IsColumnRepresentative C (C 0) := fun j ↦ ⟨0, fun _ ↦ rfl⟩
  have hmul_rep : IsUnit (C 0) → ∀ σ : ι → Fin (k + 1),
      columnRepresentative C σ = C 0 * columnRepresentative C' σ := fun hunit σ ↦ by
    have hdet : IsUnit (C 0).det := ((C 0).isUnit_iff_isUnit_det).mp hunit
    ext r j; change C (σ j) r j = ∑ s : ι, C 0 r s * C' (σ j) s j; rw [← Matrix.mul_apply]
    cases σ j using Fin.cases with
    | zero => simp [C']
    | succ m =>
      simp only [C', Fin.cons_succ, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (C 0) hdet,
        Matrix.one_mul]
  constructor
  · intro hW
    have hdet0_ne : (C 0).det ≠ 0 :=
      hW.elim (fun hp ↦ (hp (C 0) hC0_rep).ne') (fun hn ↦ (hn (C 0) hC0_rep).ne)
    have hunit : IsUnit (C 0) := ((C 0).isUnit_iff_isUnit_det).mpr hdet0_ne.isUnit
    refine ⟨hunit, Or.inl fun R' hR' ↦ ?_⟩
    obtain ⟨σ, rfl⟩ := isColumnRepresentative_iff_exists_columnRepresentative.mp hR'
    have hfac : (columnRepresentative C σ).det =
        (C 0).det * (columnRepresentative C' σ).det := by rw [hmul_rep hunit σ, Matrix.det_mul]
    rcases hW with hpos | hneg
    · exact pos_of_mul_pos_right
        (hfac ▸ hpos _ (isColumnRepresentative_columnRepresentative C σ))
        (hpos (C 0) hC0_rep).le
    · nlinarith [hneg (C 0) hC0_rep, hneg _ (isColumnRepresentative_columnRepresentative C σ)]
  · rintro ⟨hunit, hW'⟩
    have hdet0_ne : (C 0).det ≠ 0 := ((C 0).isUnit_iff_isUnit_det.mp hunit).ne_zero
    have hW'_pos : ∀ σ : ι → Fin (k + 1), 0 < (columnRepresentative C' σ).det := by
      rcases hW' with hpos | hneg
      · exact fun σ ↦ hpos _ (isColumnRepresentative_columnRepresentative C' σ)
      · have h1_neg := hneg 1 (fun j ↦ ⟨0, fun _ ↦ rfl⟩); rw [Matrix.det_one] at h1_neg; linarith
    rcases lt_or_gt_of_ne hdet0_ne with h0_neg | h0_pos
    · right; intro R hR
      obtain ⟨σ, rfl⟩ := isColumnRepresentative_iff_exists_columnRepresentative.mp hR
      rw [hmul_rep hunit σ, Matrix.det_mul]; exact mul_neg_of_neg_of_pos h0_neg (hW'_pos σ)
    · left; intro R hR
      obtain ⟨σ, rfl⟩ := isColumnRepresentative_iff_exists_columnRepresentative.mp hR
      rw [hmul_rep hunit σ, Matrix.det_mul]; exact mul_pos h0_pos (hW'_pos σ)

/-- **Positive diagonal scaling characterization of column `W₀`**: `HasColumnW0 C` holds if and
only if `(∑ i, C i * Matrix.diagonal (D i)).det ≠ 0` for all strictly positive diagonal weights
`D` (`∀ i r, 0 < D i r`). -/
theorem hasColumnW0_iff_forall_pos_det_sum_mul_diagonal_ne_zero {k : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Fin (k + 1) → Matrix ι ι ℝ} :
    HasColumnW0 C ↔
      ∀ D : Fin (k + 1) → ι → ℝ,
        (∀ i r, 0 < D i r) → (∑ i, C i * Matrix.diagonal (D i)).det ≠ 0 := by
  constructor
  · intro hW0 D hD
    rw [det_sum_mul_diagonal_eq_sum_columnRepresentative]
    rcases hW0 with ⟨h0, R₀, hR₀, hR₀_pos⟩ | ⟨h0, R₀, hR₀, hR₀_neg⟩
    · obtain ⟨σ₀, rfl⟩ := isColumnRepresentative_iff_exists_columnRepresentative.mp hR₀
      exact sum_mul_ne_zero_of_nonneg (fun σ ↦ Finset.prod_nonneg fun j _ ↦ (hD _ _).le)
        (Finset.prod_pos fun j _ ↦ hD (σ₀ j) j)
        (Or.inl ⟨fun σ ↦ h0 _ (isColumnRepresentative_columnRepresentative C σ), hR₀_pos⟩)
    · obtain ⟨σ₀, rfl⟩ := isColumnRepresentative_iff_exists_columnRepresentative.mp hR₀
      exact sum_mul_ne_zero_of_nonneg (fun σ ↦ Finset.prod_nonneg fun j _ ↦ (hD _ _).le)
        (Finset.prod_pos fun j _ ↦ hD (σ₀ j) j)
        (Or.inr ⟨fun σ ↦ h0 _ (isColumnRepresentative_columnRepresentative C σ), hR₀_neg⟩)
  · intro hD
    let g : (Fin (k + 1) → ι → ℝ) → ℝ :=
      fun D ↦ (∑ i : Fin (k + 1), C i * Matrix.diagonal (D i)).det
    let D₁ : Fin (k + 1) → ι → ℝ := fun _ _ ↦ 1
    have hg1_eq : g D₁ = ∑ σ : ι → Fin (k + 1), (columnRepresentative C σ).det := by
      simpa [g, D₁] using det_sum_mul_diagonal_eq_sum_columnRepresentative C D₁
    have hg1_ne : g D₁ ≠ 0 := hD D₁ fun _ _ ↦ zero_lt_one
    have hsame : ∀ D : Fin (k + 1) → ι → ℝ, (∀ i r, 0 < D i r) → 0 < g D₁ * g D :=
      fun D hDpos ↦ mul_pos_det_sum_mul_diagonal_of_segment C D₁ D fun t ht ↦ hD _ fun i r ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simp [D₁]
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) zero_le_one)
            (mul_pos ht0 (hDpos i r))
    have hlim_σ : ∀ σ : ι → Fin (k + 1),
        Tendsto (fun ε : ℝ ↦ g (fun i r ↦ (if i = σ r then (1 : ℝ) else 0) + ε))
          (𝓝[>] (0 : ℝ)) (𝓝 (columnRepresentative C σ).det) := fun σ ↦ by
      let dε : ℝ → Fin (k + 1) → ι → ℝ := fun ε i r ↦ (if i = σ r then (1 : ℝ) else 0) + ε
      have hcont_comp : Continuous (g ∘ dε) := (continuous_det_sum_mul_diagonal C).comp
        (continuous_pi fun i ↦ continuous_pi fun r ↦ continuous_const.add continuous_id)
      have hg0 : g (dε 0) = (columnRepresentative C σ).det := by
        have hd0 : dε 0 = fun i r ↦ if i = σ r then (1 : ℝ) else 0 := by ext i r; simp [dε]
        rw [hd0]; exact (congrArg Matrix.det (columnRepresentative_eq_sum_mul_diagonal C σ)).symm
      have hlim :=
        (hcont_comp.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [Function.comp_apply, hg0] at hlim
    have hpos_pert : ∀ (σ : ι → Fin (k + 1)) {ε : ℝ}, 0 < ε →
        ∀ i r, 0 < (if i = σ r then (1 : ℝ) else 0) + ε := fun σ ε hε i r ↦ by
      by_cases hi : i = σ r <;> simp [hi] <;> linarith
    rcases lt_or_gt_of_ne hg1_ne with hg1_neg | hg1_pos
    · right; refine ⟨fun R hR ↦ ?_, ?_⟩
      · obtain ⟨σ, rfl⟩ := isColumnRepresentative_iff_exists_columnRepresentative.mp hR
        refine le_of_tendsto (hlim_σ σ) ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε; nlinarith [hsame _ (hpos_pert σ hε)]
      · by_contra hno; push Not at hno
        linarith [hg1_eq ▸ Finset.sum_nonneg fun σ (_ : σ ∈ Finset.univ) ↦
          hno _ (isColumnRepresentative_columnRepresentative C σ)]
    · left; refine ⟨fun R hR ↦ ?_, ?_⟩
      · obtain ⟨σ, rfl⟩ := isColumnRepresentative_iff_exists_columnRepresentative.mp hR
        refine ge_of_tendsto (hlim_σ σ) ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact (pos_of_mul_pos_right (hsame _ (hpos_pert σ hε)) hg1_pos.le).le
      · by_contra hno; push Not at hno
        linarith [hg1_eq ▸ Finset.sum_nonpos fun σ (_ : σ ∈ Finset.univ) ↦
          hno _ (isColumnRepresentative_columnRepresentative C σ)]

/-- Every tuple with the column `W`-property has the column `W₀`-property. -/
theorem HasColumnW.hasColumnW0 {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Fin (k + 1) → Matrix ι ι ℝ} (hW : HasColumnW C) : HasColumnW0 C := by
  have hrep := isColumnRepresentative_columnRepresentative C fun _ ↦ 0
  rcases hW with hpos | hneg
  · exact Or.inl ⟨fun R hR ↦ (hpos R hR).le, _, hrep, hpos _ hrep⟩
  · exact Or.inr ⟨fun R hR ↦ (hneg R hR).le, _, hrep, hneg _ hrep⟩

/-- Every tuple with the column `W`-property has the column `ND`-`W` property. -/
theorem HasColumnW.hasColumnNDW {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Fin (k + 1) → Matrix ι ι ℝ} (hW : HasColumnW C) : HasColumnNDW C := by
  rw [hasColumnNDW_iff_forall_det_ne_zero]
  exact hW.elim (fun hp R hR ↦ (hp R hR).ne') (fun hn R hR ↦ (hn R hR).ne)

/-- **Column `W` decomposition**: `HasColumnW C` holds if and only if `C` satisfies both
`HasColumnW0 C` and `HasColumnNDW C`. -/
theorem hasColumnW_iff_hasColumnW0_and_hasColumnNDW {k : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Fin (k + 1) → Matrix ι ι ℝ} :
    HasColumnW C ↔ HasColumnW0 C ∧ HasColumnNDW C := by
  refine ⟨fun hW ↦ ⟨hW.hasColumnW0, hW.hasColumnNDW⟩, fun ⟨hW0, hNDW⟩ ↦ ?_⟩
  have hne := hasColumnNDW_iff_forall_det_ne_zero.mp hNDW
  rcases hW0 with ⟨h0, -⟩ | ⟨h0, -⟩
  · exact Or.inl fun R hR ↦ lt_of_le_of_ne (h0 R hR) (hne R hR).symm
  · exact Or.inr fun R hR ↦ lt_of_le_of_ne (h0 R hR) (hne R hR)

/-! ### Extended horizontal linear complementarity (`EHLCP`) -/

/-- A tuple `x : Fin (m + 2) → ι → ℝ` solves the **extended horizontal linear complementarity
problem** `EHLCP(C, d, q)` (Sznajder–Gowda 1995) if
`C 0 *ᵥ x 0 = q + ∑ i : Fin (m + 1), C i.succ *ᵥ x i.succ`, `x 0 ⊓ x 1 = 0`, and
`(d j - x j.castSucc.succ) ⊓ x j.succ.succ = 0` for all `j : Fin m`. -/
@[expose]
def IsEHLCPSolution {m : ℕ} {ι : Type*} [Fintype ι] (C : Fin (m + 2) → Matrix ι ι ℝ)
    (d : Fin m → ι → ℝ) (q : ι → ℝ) (x : Fin (m + 2) → ι → ℝ) : Prop :=
  C 0 *ᵥ x 0 = q + (∑ i : Fin (m + 1), C i.succ *ᵥ x i.succ) ∧ x 0 ⊓ x 1 = 0 ∧
    ∀ j : Fin m, (d j - x j.castSucc.succ) ⊓ x j.succ.succ = 0

/-- Definitional expansion of `Complementarity.IsEHLCPSolution`. -/
theorem isEHLCPSolution_def {m : ℕ} {ι : Type*} [Fintype ι] (C : Fin (m + 2) → Matrix ι ι ℝ)
    (d : Fin m → ι → ℝ) (q : ι → ℝ) (x : Fin (m + 2) → ι → ℝ) :
    IsEHLCPSolution C d q x ↔ C 0 *ᵥ x 0 = q + (∑ i : Fin (m + 1), C i.succ *ᵥ x i.succ) ∧
      x 0 ⊓ x 1 = 0 ∧ ∀ j : Fin m, (d j - x j.castSucc.succ) ⊓ x j.succ.succ = 0 := Iff.rfl

/-- Logical equivalence unfolding `Complementarity.IsEHLCPSolution`. -/
@[simp, grind =] theorem isEHLCPSolution_iff {m : ℕ} {ι : Type*} [Fintype ι]
    {C : Fin (m + 2) → Matrix ι ι ℝ} {d : Fin m → ι → ℝ} {q : ι → ℝ} {x : Fin (m + 2) → ι → ℝ} :
    IsEHLCPSolution C d q x ↔ C 0 *ᵥ x 0 = q + (∑ i : Fin (m + 1), C i.succ *ᵥ x i.succ) ∧
      x 0 ⊓ x 1 = 0 ∧ ∀ j : Fin m, (d j - x j.castSucc.succ) ⊓ x j.succ.succ = 0 := Iff.rfl

/-- The solution set `{x | IsEHLCPSolution C d q x}` of `EHLCP(C, d, q)`. -/
@[expose]
def ehlcpSolSet {m : ℕ} {ι : Type*} [Fintype ι] (C : Fin (m + 2) → Matrix ι ι ℝ)
    (d : Fin m → ι → ℝ) (q : ι → ℝ) : Set (Fin (m + 2) → ι → ℝ) := {x | IsEHLCPSolution C d q x}

/-- Definitional expansion of `Complementarity.ehlcpSolSet`. -/
theorem ehlcpSolSet_def {m : ℕ} {ι : Type*} [Fintype ι] (C : Fin (m + 2) → Matrix ι ι ℝ)
    (d : Fin m → ι → ℝ) (q : ι → ℝ) : ehlcpSolSet C d q = {x | IsEHLCPSolution C d q x} := rfl

/-- Membership characterization for `Complementarity.ehlcpSolSet`. -/
@[simp, grind =] theorem mem_ehlcpSolSet {m : ℕ} {ι : Type*} [Fintype ι]
    {C : Fin (m + 2) → Matrix ι ι ℝ} {d : Fin m → ι → ℝ} {q : ι → ℝ} {x : Fin (m + 2) → ι → ℝ} :
    x ∈ ehlcpSolSet C d q ↔ IsEHLCPSolution C d q x := Iff.rfl

/-- At `m = 0`, `IsEHLCPSolution C d q x` reduces to
`IsHorizontalLCPSolution (C 0) (C 1) q (x 0) (x 1)`. -/
theorem isEHLCPSolution_zero_iff_isHorizontalLCPSolution {ι : Type*} [Fintype ι]
    {C : Fin 2 → Matrix ι ι ℝ} {d : Fin 0 → ι → ℝ} {q : ι → ℝ} {x : Fin 2 → ι → ℝ} :
    IsEHLCPSolution C d q x ↔ IsHorizontalLCPSolution (C 0) (C 1) q (x 0) (x 1) := by
  rw [isEHLCPSolution_iff, isHorizontalLCPSolution_iff]
  have hsum : (∑ i : Fin 1, C i.succ *ᵥ x i.succ) = C 1 *ᵥ x 1 := by simp
  have hvac : (∀ j : Fin 0, (d j - x j.castSucc.succ) ⊓ x j.succ.succ = 0) ↔ True :=
    ⟨fun _ ↦ trivial, fun _ j ↦ Fin.elim0 j⟩
  rw [hsum, hvac, and_true, sub_eq_iff_eq_add, add_comm q (C 1 *ᵥ x 1)]

/-- At `m = 0` with `C = ![1, M]`, `![x₀, x₁]` solves `EHLCP(![1, M], ![], q)` if and only if
`x₀ = M *ᵥ x₁ + q` and `x₁` solves `LCP(M, q)`. -/
theorem isEHLCPSolution_one_left_iff_isLCPSolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {q x₀ x₁ : ι → ℝ} :
    IsEHLCPSolution (m := 0) ![1, M] ![] q ![x₀, x₁] ↔
      x₀ = M *ᵥ x₁ + q ∧ IsLCPSolution M q x₁ := by
  rw [isEHLCPSolution_zero_iff_isHorizontalLCPSolution, isHorizontalLCPSolution_iff,
    isLCPSolution_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_mulVec, sub_eq_iff_eq_add,
    add_comm q (M *ᵥ x₁)]
  refine and_congr_right fun hx₀ ↦ ?_
  rw [hx₀, inf_eq_zero_iff_nonneg_and_mul_eq_zero]
  exact ⟨fun ⟨hMx, hx₁, hmul⟩ ↦ ⟨hx₁, hMx, fun i ↦ by rw [mul_comm]; exact congrFun hmul i⟩,
    fun ⟨hx₁, hMx, hmul⟩ ↦ ⟨hMx, hx₁, funext fun i ↦ by rw [Pi.mul_apply, mul_comm]; exact hmul i⟩⟩

/-- For strictly positive threshold vectors `d > 0`, every solution `x` of `EHLCP(C, d, q)`
satisfies `x 0 ⊓ x i.succ = 0` across all `i : Fin (m + 1)`. -/
theorem IsEHLCPSolution.inf_eq_zero_forall {m : ℕ} {ι : Type*} [Fintype ι]
    {C : Fin (m + 2) → Matrix ι ι ℝ} {d : Fin m → ι → ℝ} {q : ι → ℝ}
    {x : Fin (m + 2) → ι → ℝ} (hd : ∀ j r, 0 < d j r) (hx : IsEHLCPSolution C d q x) :
    C 0 *ᵥ x 0 = q + (∑ i : Fin (m + 1), C i.succ *ᵥ x i.succ) ∧
      ∀ i : Fin (m + 1), x 0 ⊓ x i.succ = 0 := by
  rcases hx with ⟨hlin, h01, hstep⟩
  refine ⟨hlin, fun i ↦ ?_⟩
  have hx0_nn : 0 ≤ x 0 := (inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp h01).1
  induction i using Fin.induction with
  | zero =>
    have hsucc0 : (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) := Fin.ext (by simp)
    rwa [hsucc0]
  | succ j ih =>
    have hj := inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp (hstep j)
    have hih := inf_eq_zero_iff_nonneg_and_mul_eq_zero.mp ih
    rw [inf_eq_zero_iff_nonneg_and_mul_eq_zero]
    refine ⟨hx0_nn, hj.2.1, funext fun r ↦ ?_⟩
    change x 0 r * x j.succ.succ r = 0
    by_cases hx0r : x 0 r = 0
    · simp [hx0r]
    · have hxj_zero : x j.castSucc.succ r = 0 :=
        (mul_eq_zero.mp (congrFun hih.2.2 r)).resolve_left hx0r
      have hdr_mul : (d j r - x j.castSucc.succ r) * x j.succ.succ r = 0 := congrFun hj.2.2 r
      rw [hxj_zero, sub_zero] at hdr_mul
      simp [(mul_eq_zero.mp hdr_mul).resolve_left (hd j r).ne']

end Complementarity
