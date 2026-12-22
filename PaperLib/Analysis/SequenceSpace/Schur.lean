module

public import PaperLib.Analysis.SequenceSpace.BKSpace
public import Mathlib.Analysis.MeanInequalities

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Schur's Test on $\ell^p$, Lower-Triangular Toeplitz Operators, and Weighted Domains

This module develops discrete Schur's test for infinite matrices acting on Mathlib's `lp` sequence
spaces ($1 \le p \le \infty$), exact Schur norm formulas and continuous linear operators for
lower-triangular Toeplitz matrices, and weighted $\ell^p_w$ operator bounds realized on the
canonical Banach BK-space `SequenceSpace.MatrixDomain (diagWeightMatrix w) hw
(FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p))`.

Extended-real ($\mathbb{R}_{\ge 0 \infty}$) discrete Schur bounds are proved first without
summability hypotheses via Hölder's inequality (`ENNReal.inner_le_weight_mul_Lp_of_nonneg`) and
Tonelli's series interchange (`tsum_comm`), and then specialized to complete normed fields.

## Main declarations

* **Discrete Schur inequalities (`ℝ≥0∞`)**: `SequenceSpace.tsum_tsum_mul_le_col`,
  `SequenceSpace.iSup_tsum_mul_le_row`, `SequenceSpace.tsum_rpow_tsum_mul_le_schur`,
  `SequenceSpace.tsum_rpow_inv_tsum_mul_le_schur`.
* **Schur norm and predicates**: `SequenceSpace.rowAbsSum`, `SequenceSpace.colAbsSum`,
  `SequenceSpace.rowSupNorm`, `SequenceSpace.colSupNorm`, `SequenceSpace.schurNorm`,
  `SequenceSpace.HasBoundedRowSums`, `SequenceSpace.HasBoundedColSums`,
  `SequenceSpace.IsSchurBounded`, `SequenceSpace.realSchurNorm`.
* **Bounded `lp` matrix operators**: `SequenceSpace.rowBoundedMatrixCLM` ($\ell^\infty$),
  `SequenceSpace.colBoundedMatrixCLM` ($\ell^1$), `SequenceSpace.schurMatrixCLM`
  ($1 \le p \le \infty$) with norm bounds
  `‖schurMatrixCLM‖ ≤ A ^ (1 - 1/p) * B ^ (1/p) ≤ realSchurNorm C`.
* **Lower-triangular Toeplitz matrices**: `SequenceSpace.lowerTriangularToeplitz`,
  `SequenceSpace.triMatrixMul_lowerTriangularToeplitz`,
  `SequenceSpace.schurNorm_lowerTriangularToeplitz_eq_tsum`,
  `SequenceSpace.isSchurBounded_lowerTriangularToeplitz_iff`,
  `SequenceSpace.toeplitzSchurCLM`.
* **Weighted $\ell^p_w$ Schur bounds via `MatrixDomain`**: `SequenceSpace.diagWeightMatrix`,
  `SequenceSpace.diagConjugate`, `SequenceSpace.weightedSchurMatrixCLM`,
  `SequenceSpace.weightedToeplitzSchurCLM`, `SequenceSpace.geomWeightSeq`.
* **Concrete witnesses**: `SequenceSpace.isSchurBounded_lowerTriangularToeplitz_invTwoPow`,
  `SequenceSpace.not_isSchurBounded_lowerTriangularToeplitz_constOne`, and `lp` unboundedness
  witnesses for constant-`1` lower-triangular Toeplitz matrices.

## References

* Philip J. Elias, Qiyu Sun, Nader Motee, *From Hamilton-Jacobi-Bellman to Riccati via Carleman:
  The Scalar Case*, arXiv:2610.04873 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped ENNReal NNReal

namespace SequenceSpace

/-! ### Section 1: Extended-real discrete Schur inequalities -/

section DiscreteENNReal

variable {α β : Type*}

/-- Column-sum bound for discrete nonnegative double sums (`p = 1` case of Schur's test). -/
theorem tsum_tsum_mul_le_col (k : α → β → ℝ≥0∞) (g : β → ℝ≥0∞) {B : ℝ≥0∞}
    (hB : ∀ j, ∑' i, k i j ≤ B) :
    ∑' i, ∑' j, k i j * g j ≤ B * ∑' j, g j := by
  calc
    ∑' i, ∑' j, k i j * g j = ∑' j, ∑' i, k i j * g j := tsum_comm
    _ = ∑' j, (∑' i, k i j) * g j := by
        refine tsum_congr fun j ↦ ?_
        rw [ENNReal.tsum_mul_right]
    _ ≤ ∑' j, B * g j := by gcongr with j; exact hB j
    _ = B * ∑' j, g j := ENNReal.tsum_mul_left

/-- Row-sum supremum bound for discrete nonnegative sums (`p = ∞` case of Schur's test). -/
theorem iSup_tsum_mul_le_row (k : α → β → ℝ≥0∞) (g : β → ℝ≥0∞) {A : ℝ≥0∞}
    (hA : ∀ i, ∑' j, k i j ≤ A) :
    ⨆ i, ∑' j, k i j * g j ≤ A * ⨆ j, g j := by
  refine iSup_le fun i ↦ ?_
  calc
    ∑' j, k i j * g j ≤ ∑' j, k i j * (⨆ j', g j') := by
      gcongr with j
      exact le_iSup g j
    _ = (∑' j, k i j) * ⨆ j', g j' := ENNReal.tsum_mul_right
    _ ≤ A * ⨆ j', g j' := by gcongr; exact hA i

/-- **Discrete Schur's test in `ℝ≥0∞`** (`1 ≤ p < ∞`): if `∀ i, ∑' j, k i j ≤ A` and
`∀ j, ∑' i, k i j ≤ B`, then `∑' i, (∑' j, k i j * g j) ^ p ≤ A ^ (p - 1) * B * ∑' j, g j ^ p`. -/
theorem tsum_rpow_tsum_mul_le_schur (k : α → β → ℝ≥0∞) (g : β → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p)
    {A B : ℝ≥0∞} (hA : ∀ i, ∑' j, k i j ≤ A) (hB : ∀ j, ∑' i, k i j ≤ B) :
    ∑' i, (∑' j, k i j * g j) ^ p ≤ A ^ (p - 1) * B * ∑' j, g j ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h1sub : 0 ≤ 1 - p⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hp)
  have hrow (i : α) :
      (∑' j, k i j * g j) ^ p ≤ A ^ (p - 1) * ∑' j, k i j * g j ^ p := by
    have hsum :
        ∑' j, k i j * g j ≤ A ^ (1 - p⁻¹) * (∑' j, k i j * g j ^ p) ^ p⁻¹ := by
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun s ↦ ?_
      calc
        ∑ j ∈ s, k i j * g j ≤
            (∑ j ∈ s, k i j) ^ (1 - p⁻¹) * (∑ j ∈ s, k i j * g j ^ p) ^ p⁻¹ :=
          ENNReal.inner_le_weight_mul_Lp_of_nonneg s hp (k i) g
        _ ≤ (∑' j, k i j) ^ (1 - p⁻¹) * (∑' j, k i j * g j ^ p) ^ p⁻¹ :=
          mul_le_mul' (ENNReal.rpow_le_rpow (sum_le_tsum s) h1sub)
            (ENNReal.rpow_le_rpow (sum_le_tsum s) (by positivity))
        _ ≤ A ^ (1 - p⁻¹) * (∑' j, k i j * g j ^ p) ^ p⁻¹ :=
          mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (hA i) h1sub) (by positivity)
    calc
      (∑' j, k i j * g j) ^ p ≤
          (A ^ (1 - p⁻¹) * (∑' j, k i j * g j ^ p) ^ p⁻¹) ^ p :=
        ENNReal.rpow_le_rpow hsum hp0.le
      _ = (A ^ (1 - p⁻¹)) ^ p * ((∑' j, k i j * g j ^ p) ^ p⁻¹) ^ p :=
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le
      _ = A ^ (p - 1) * ∑' j, k i j * g j ^ p := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne',
          ENNReal.rpow_one, show (1 - p⁻¹) * p = p - 1 by field_simp]
  calc
    ∑' i, (∑' j, k i j * g j) ^ p ≤ ∑' i, A ^ (p - 1) * ∑' j, k i j * g j ^ p :=
      tsum_le_tsum hrow
    _ = A ^ (p - 1) * ∑' i, ∑' j, k i j * g j ^ p := ENNReal.tsum_mul_left
    _ = A ^ (p - 1) * ∑' j, ∑' i, k i j * g j ^ p := by rw [tsum_comm]
    _ = A ^ (p - 1) * ∑' j, (∑' i, k i j) * g j ^ p := by
      congr 1
      exact tsum_congr fun j ↦ ENNReal.tsum_mul_right
    _ ≤ A ^ (p - 1) * ∑' j, B * g j ^ p := by
      gcongr with j
      exact hB j
    _ = A ^ (p - 1) * B * ∑' j, g j ^ p := by rw [ENNReal.tsum_mul_left, mul_assoc]

/-- Root form of discrete Schur's test in `ℝ≥0∞` covering all finite `1 ≤ p < ∞`. -/
theorem tsum_rpow_inv_tsum_mul_le_schur (k : α → β → ℝ≥0∞) (g : β → ℝ≥0∞)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞) {A B : ℝ≥0∞}
    (hA : ∀ i, ∑' j, k i j ≤ A) (hB : ∀ j, ∑' i, k i j ≤ B) :
    (∑' i, (∑' j, k i j * g j) ^ p.toReal) ^ (1 / p.toReal) ≤
      A ^ (1 - p.toReal⁻¹) * B ^ p.toReal⁻¹ * (∑' j, g j ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_ge_one : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp1
  have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp_ge_one
  calc
    (∑' i, (∑' j, k i j * g j) ^ p.toReal) ^ (1 / p.toReal) ≤
        (A ^ (p.toReal - 1) * B * ∑' j, g j ^ p.toReal) ^ (1 / p.toReal) := by
      gcongr
      exact tsum_rpow_tsum_mul_le_schur k g hp_ge_one hA hB
    _ = (A ^ (p.toReal - 1) * B) ^ (1 / p.toReal) * (∑' j, g j ^ p.toReal) ^ (1 / p.toReal) :=
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = A ^ (1 - p.toReal⁻¹) * B ^ p.toReal⁻¹ * (∑' j, g j ^ p.toReal) ^ (1 / p.toReal) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, one_div,
        show (p.toReal - 1) * p.toReal⁻¹ = 1 - p.toReal⁻¹ by field_simp]

end DiscreteENNReal

/-! ### Section 2: Matrix row sums, column sums, and Schur norm -/

section MatrixNorms

variable {α β 𝕜 : Type*} [SeminormedAddCommGroup 𝕜]

/-- The extended `ℓ¹` sum `∑' j, ‖C i j‖ₑ` of the `i`-th row of a matrix `C`. -/
noncomputable def rowAbsSum (C : α → β → 𝕜) (i : α) : ℝ≥0∞ := ∑' j, ‖C i j‖ₑ

theorem rowAbsSum_def (C : α → β → 𝕜) (i : α) :
    rowAbsSum C i = ∑' j, ‖C i j‖ₑ := (rfl)

/-- The extended `ℓ¹` sum `∑' i, ‖C i j‖ₑ` of the `j`-th column of a matrix `C`. -/
noncomputable def colAbsSum (C : α → β → 𝕜) (j : β) : ℝ≥0∞ := ∑' i, ‖C i j‖ₑ

theorem colAbsSum_def (C : α → β → 𝕜) (j : β) :
    colAbsSum C j = ∑' i, ‖C i j‖ₑ := (rfl)

/-- The row-sum supremum `⨆ i, ∑' j, ‖C i j‖ₑ` in `ℝ≥0∞`. -/
noncomputable def rowSupNorm (C : α → β → 𝕜) : ℝ≥0∞ := ⨆ i, rowAbsSum C i

theorem rowSupNorm_def (C : α → β → 𝕜) :
    rowSupNorm C = ⨆ i, rowAbsSum C i := (rfl)

/-- The column-sum supremum `⨆ j, ∑' i, ‖C i j‖ₑ` in `ℝ≥0∞`. -/
noncomputable def colSupNorm (C : α → β → 𝕜) : ℝ≥0∞ := ⨆ j, colAbsSum C j

theorem colSupNorm_def (C : α → β → 𝕜) :
    colSupNorm C = ⨆ j, colAbsSum C j := (rfl)

/-- The Schur norm `‖C‖_S = max (⨆ i, ∑' j, ‖C i j‖ₑ) (⨆ j, ∑' i, ‖C i j‖ₑ)` in `ℝ≥0∞`. -/
noncomputable def schurNorm (C : α → β → 𝕜) : ℝ≥0∞ := max (rowSupNorm C) (colSupNorm C)

theorem schurNorm_def (C : α → β → 𝕜) :
    schurNorm C = max (rowSupNorm C) (colSupNorm C) := (rfl)

/-- `HasBoundedRowSums C` holds when the row `ℓ¹` sums are uniformly bounded (`< ∞`). -/
def HasBoundedRowSums (C : α → β → 𝕜) : Prop := rowSupNorm C < ⊤

theorem hasBoundedRowSums_def (C : α → β → 𝕜) :
    HasBoundedRowSums C ↔ rowSupNorm C < ⊤ := Iff.rfl

/-- `HasBoundedColSums C` holds when the column `ℓ¹` sums are uniformly bounded (`< ∞`). -/
def HasBoundedColSums (C : α → β → 𝕜) : Prop := colSupNorm C < ⊤

theorem hasBoundedColSums_def (C : α → β → 𝕜) :
    HasBoundedColSums C ↔ colSupNorm C < ⊤ := Iff.rfl

/-- `IsSchurBounded C` holds when `schurNorm C < ∞`, i.e., both row and column `ℓ¹` sums are
uniformly bounded. -/
def IsSchurBounded (C : α → β → 𝕜) : Prop := schurNorm C < ⊤

theorem isSchurBounded_def (C : α → β → 𝕜) :
    IsSchurBounded C ↔ schurNorm C < ⊤ := Iff.rfl

@[simp]
theorem isSchurBounded_iff (C : α → β → 𝕜) :
    IsSchurBounded C ↔ HasBoundedRowSums C ∧ HasBoundedColSums C := by
  simp [isSchurBounded_def, schurNorm_def, hasBoundedRowSums_def, hasBoundedColSums_def, max_lt_iff]

/-- The real-valued Schur norm `(schurNorm C).toReal` (used under `IsSchurBounded C`). -/
noncomputable def realSchurNorm (C : α → β → 𝕜) : ℝ := (schurNorm C).toReal

theorem realSchurNorm_def (C : α → β → 𝕜) :
    realSchurNorm C = (schurNorm C).toReal := (rfl)

theorem realSchurNorm_nonneg (C : α → β → 𝕜) : 0 ≤ realSchurNorm C :=
  ENNReal.toReal_nonneg

theorem rowAbsSum_le_rowSupNorm (C : α → β → 𝕜) (i : α) : rowAbsSum C i ≤ rowSupNorm C :=
  le_iSup (rowAbsSum C) i

theorem colAbsSum_le_colSupNorm (C : α → β → 𝕜) (j : β) : colAbsSum C j ≤ colSupNorm C :=
  le_iSup (colAbsSum C) j

theorem rowSupNorm_le_schurNorm (C : α → β → 𝕜) : rowSupNorm C ≤ schurNorm C :=
  le_max_left _ _

theorem colSupNorm_le_schurNorm (C : α → β → 𝕜) : colSupNorm C ≤ schurNorm C :=
  le_max_right _ _

theorem rowAbsSum_le_schurNorm (C : α → β → 𝕜) (i : α) : rowAbsSum C i ≤ schurNorm C :=
  (rowAbsSum_le_rowSupNorm C i).trans (rowSupNorm_le_schurNorm C)

theorem colAbsSum_le_schurNorm (C : α → β → 𝕜) (j : β) : colAbsSum C j ≤ schurNorm C :=
  (colAbsSum_le_colSupNorm C j).trans (colSupNorm_le_schurNorm C)

theorem ofReal_realSchurNorm {C : α → β → 𝕜} (hC : IsSchurBounded C) :
    ENNReal.ofReal (realSchurNorm C) = schurNorm C :=
  ENNReal.ofReal_toReal ((isSchurBounded_def C).1 hC).ne

theorem rowSupNorm_le_of_forall {C : α → β → 𝕜} {A : ℝ≥0∞} (hA : ∀ i, rowAbsSum C i ≤ A) :
    rowSupNorm C ≤ A :=
  iSup_le hA

theorem colSupNorm_le_of_forall {C : α → β → 𝕜} {B : ℝ≥0∞} (hB : ∀ j, colAbsSum C j ≤ B) :
    colSupNorm C ≤ B :=
  iSup_le hB

theorem isSchurBounded_of_bounds {C : α → β → 𝕜} {A B : ℝ≥0∞} (hAtop : A < ⊤) (hBtop : B < ⊤)
    (hA : ∀ i, rowAbsSum C i ≤ A) (hB : ∀ j, colAbsSum C j ≤ B) : IsSchurBounded C :=
  (isSchurBounded_iff C).2
    ⟨(rowSupNorm_le_of_forall hA).trans_lt hAtop, (colSupNorm_le_of_forall hB).trans_lt hBtop⟩

theorem rowAbsSum_lt_top_of_hasBoundedRowSums {C : α → β → 𝕜} (hC : HasBoundedRowSums C) (i : α) :
    rowAbsSum C i < ⊤ :=
  (rowAbsSum_le_rowSupNorm C i).trans_lt hC

theorem colAbsSum_lt_top_of_hasBoundedColSums {C : α → β → 𝕜} (hC : HasBoundedColSums C) (j : β) :
    colAbsSum C j < ⊤ :=
  (colAbsSum_le_colSupNorm C j).trans_lt hC

theorem summable_of_tsum_enorm_lt_top {ι : Type*} {f : ι → 𝕜}
    (hf : ∑' i, ‖f i‖ₑ < ⊤) : Summable fun i ↦ ‖f i‖ := by
  refine summable_of_sum_le (fun _ ↦ norm_nonneg _) (c := (∑' i, ‖f i‖ₑ).toReal) fun s ↦ ?_
  have hs : ENNReal.ofReal (∑ i ∈ s, ‖f i‖) ≤ ENNReal.ofReal (∑' i, ‖f i‖ₑ).toReal := by
    calc
      ENNReal.ofReal (∑ i ∈ s, ‖f i‖) = ∑ i ∈ s, ‖f i‖ₑ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
        simp_rw [ofReal_norm]
      _ ≤ ∑' i, ‖f i‖ₑ := sum_le_tsum s
      _ = ENNReal.ofReal (∑' i, ‖f i‖ₑ).toReal := (ENNReal.ofReal_toReal hf.ne).symm
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hs

theorem summable_row_norm_of_lt_top {C : α → β → 𝕜} {i : α} (hi : rowAbsSum C i < ⊤) :
    Summable fun j ↦ ‖C i j‖ :=
  summable_of_tsum_enorm_lt_top hi

theorem summable_col_norm_of_lt_top {C : α → β → 𝕜} {j : β} (hj : colAbsSum C j < ⊤) :
    Summable fun i ↦ ‖C i j‖ :=
  summable_of_tsum_enorm_lt_top hj

theorem rowAbsSum_eq_ofReal_tsum {C : α → β → 𝕜} {i : α} (hi : rowAbsSum C i < ⊤) :
    rowAbsSum C i = ENNReal.ofReal (∑' j, ‖C i j‖) := by
  rw [rowAbsSum_def, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
    (summable_row_norm_of_lt_top hi)]
  simp_rw [ofReal_norm]

theorem colAbsSum_eq_ofReal_tsum {C : α → β → 𝕜} {j : β} (hj : colAbsSum C j < ⊤) :
    colAbsSum C j = ENNReal.ofReal (∑' i, ‖C i j‖) := by
  rw [colAbsSum_def, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
    (summable_col_norm_of_lt_top hj)]
  simp_rw [ofReal_norm]

end MatrixNorms

/-! ### Section 3: Bounded matrix operators on `lp` via Schur's test -/

section SchurOperators

variable {α β 𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The formal matrix action `(C x)_i = ∑' j, C i j * x j` of an infinite matrix `C` on an `lp`
vector `x`. -/
noncomputable def schurApply (C : α → β → 𝕜) {p : ℝ≥0∞} (x : lp (fun _ : β ↦ 𝕜) p) (i : α) : 𝕜 :=
  ∑' j, C i j * x j

theorem schurApply_def (C : α → β → 𝕜) {p : ℝ≥0∞} (x : lp (fun _ : β ↦ 𝕜) p) (i : α) :
    schurApply C x i = ∑' j, C i j * x j := (rfl)

private lemma enorm_schurApply_le {C : α → β → 𝕜} {p : ℝ≥0∞} (x : lp (fun _ : β ↦ 𝕜) p)
    (i : α) : ‖schurApply C x i‖ₑ ≤ ∑' j, ‖C i j‖ₑ * ‖x j‖ₑ := by
  by_cases hsum : Summable fun j ↦ C i j * x j
  · calc
      ‖schurApply C x i‖ₑ ≤ ∑' j, ‖C i j * x j‖ₑ := eNorm_tsum_le_tsum_eNorm
      _ = ∑' j, ‖C i j‖ₑ * ‖x j‖ₑ := by simp_rw [eNorm_mul]
  · rw [schurApply_def, tsum_eq_zero_of_not_summable hsum, eNorm_zero]
    exact zero_le

private lemma lp_ofReal_norm_rpow_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal)
    (x : lp (fun _ : β ↦ 𝕜) p) :
    (∑' j, ‖x j‖ₑ ^ p.toReal) ^ (1 / p.toReal) = ENNReal.ofReal ‖x‖ := by
  have hsum : HasSum (fun j ↦ ‖x j‖ ^ p.toReal) (‖x‖ ^ p.toReal) := lp.hasSum_norm hp x
  have htsum : ∑' j, ‖x j‖ₑ ^ p.toReal = ENNReal.ofReal (‖x‖ ^ p.toReal) := by
    calc
      ∑' j, ‖x j‖ₑ ^ p.toReal = ∑' j, ENNReal.ofReal (‖x j‖ ^ p.toReal) := by
        refine tsum_congr fun j ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
      _ = ENNReal.ofReal (∑' j, ‖x j‖ ^ p.toReal) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable).symm
      _ = ENNReal.ofReal (‖x‖ ^ p.toReal) := by rw [hsum.tsum_eq]
  rw [htsum, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg x) p.toReal)
    (by positivity), ← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma forall_sum_rpow_le_of_tsum_enorm {y : α → 𝕜} {p : ℝ≥0∞} (hp : 0 < p.toReal)
    {D : ℝ} (hD : 0 ≤ D) (h : ∑' i, ‖y i‖ₑ ^ p.toReal ≤ ENNReal.ofReal (D ^ p.toReal))
    (s : Finset α) :
    ∑ i ∈ s, ‖y i‖ ^ p.toReal ≤ D ^ p.toReal := by
  have hs : ENNReal.ofReal (∑ i ∈ s, ‖y i‖ ^ p.toReal) ≤ ENNReal.ofReal (D ^ p.toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    calc
      ∑ i ∈ s, ENNReal.ofReal (‖y i‖ ^ p.toReal) = ∑ i ∈ s, ‖y i‖ₑ ^ p.toReal := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]
      _ ≤ ∑' i, ‖y i‖ₑ ^ p.toReal := sum_le_tsum s
      _ ≤ ENNReal.ofReal (D ^ p.toReal) := h
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hD _)).1 hs

private lemma memℓp_of_tsum_enorm_rpow_le {y : α → 𝕜} {p : ℝ≥0∞} (hp : 0 < p.toReal)
    {D : ℝ} (hD : 0 ≤ D) (h : ∑' i, ‖y i‖ₑ ^ p.toReal ≤ ENNReal.ofReal (D ^ p.toReal)) :
    Memℓp y p :=
  memℓp_gen (summable_of_sum_le (fun _ ↦ by positivity) (forall_sum_rpow_le_of_tsum_enorm hp hD h))

private lemma lp_norm_le_of_tsum_enorm_rpow_le {y : α → 𝕜} {p : ℝ≥0∞} (hp : 0 < p.toReal)
    {D : ℝ} (hD : 0 ≤ D) (h : ∑' i, ‖y i‖ₑ ^ p.toReal ≤ ENNReal.ofReal (D ^ p.toReal))
    (hy : Memℓp y p) :
    ‖(⟨y, hy⟩ : lp (fun _ : α ↦ 𝕜) p)‖ ≤ D :=
  lp.norm_le_of_forall_sum_le hp hD (forall_sum_rpow_le_of_tsum_enorm hp hD h)

private lemma schurApply_add {C : α → β → 𝕜} {p : ℝ≥0∞}
    (hsum : ∀ (z : lp (fun _ : β ↦ 𝕜) p) (i : α), Summable fun j ↦ C i j * z j)
    (x y : lp (fun _ : β ↦ 𝕜) p) (i : α) :
    schurApply C (x + y) i = schurApply C x i + schurApply C y i := by
  rw [schurApply_def, schurApply_def, schurApply_def, ← (hsum x i).tsum_add (hsum y i)]
  refine tsum_congr fun j ↦ ?_
  simp [mul_add]

private lemma schurApply_smul {C : α → β → 𝕜} {p : ℝ≥0∞}
    (c : 𝕜) (x : lp (fun _ : β ↦ 𝕜) p) (i : α) :
    schurApply C (c • x) i = c * schurApply C x i := by
  rw [schurApply_def, schurApply_def, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma norm_schurApply_le_rowSupNorm {C : α → β → 𝕜} (hC : HasBoundedRowSums C)
    (x : lp (fun _ : β ↦ 𝕜) ∞) (i : α) :
    ‖schurApply C x i‖ ≤ (rowSupNorm C).toReal * ‖x‖ := by
  have he : ‖schurApply C x i‖ₑ ≤ ENNReal.ofReal ((rowSupNorm C).toReal * ‖x‖) := by
    calc
      ‖schurApply C x i‖ₑ ≤ ∑' j, ‖C i j‖ₑ * ‖x j‖ₑ := enorm_schurApply_le x i
      _ ≤ ∑' j, ‖C i j‖ₑ * ⨆ j', ‖x j'‖ₑ := by
        gcongr with j; exact le_iSup (fun j' ↦ ‖x j'‖ₑ) j
      _ = rowAbsSum C i * ⨆ j', ‖x j'‖ₑ := ENNReal.tsum_mul_right
      _ ≤ rowSupNorm C * ENNReal.ofReal ‖x‖ := by
        gcongr
        · exact rowAbsSum_le_rowSupNorm C i
        · refine iSup_le fun j ↦ ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (lp.norm_apply_le_norm ENNReal.top_ne_zero x j)
      _ = ENNReal.ofReal ((rowSupNorm C).toReal * ‖x‖) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC.ne]
  rw [← ofReal_norm] at he
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 he

private lemma tsum_enorm_schurApply_le_colSupNorm {C : α → β → 𝕜} (hC : HasBoundedColSums C)
    (x : lp (fun _ : β ↦ 𝕜) 1) :
    ∑' i, ‖schurApply C x i‖ₑ ^ (1 : ℝ≥0∞).toReal ≤
      ENNReal.ofReal (((colSupNorm C).toReal * ‖x‖) ^ (1 : ℝ≥0∞).toReal) := by
  have hp1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, Real.rpow_one]
  calc
    ∑' i, ‖schurApply C x i‖ₑ ≤ ∑' i, ∑' j, ‖C i j‖ₑ * ‖x j‖ₑ :=
      tsum_le_tsum fun i ↦ enorm_schurApply_le x i
    _ ≤ colSupNorm C * ∑' j, ‖x j‖ₑ :=
      tsum_tsum_mul_le_col (fun i j ↦ ‖C i j‖ₑ) (fun j ↦ ‖x j‖ₑ) (colAbsSum_le_colSupNorm C)
    _ = ENNReal.ofReal ((colSupNorm C).toReal * ‖x‖) := by
      have hx1 :
          (∑' j, ‖x j‖ₑ ^ (1 : ℝ≥0∞).toReal) ^ (1 / (1 : ℝ≥0∞).toReal) = ENNReal.ofReal ‖x‖ :=
        lp_ofReal_norm_rpow_eq hp1 x
      simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one] at hx1
      rw [hx1, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC.ne]

private lemma schurApply_memℓp_and_norm_le (C : α → β → 𝕜) (hC : IsSchurBounded C)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : lp (fun _ : β ↦ 𝕜) p) :
    Memℓp (schurApply C x) p ∧
      ∀ h : Memℓp (schurApply C x) p,
        ‖(⟨schurApply C x, h⟩ : lp (fun _ : α ↦ 𝕜) p)‖ ≤
          ((rowSupNorm C).toReal ^ (1 - p.toReal⁻¹) * (colSupNorm C).toReal ^ p.toReal⁻¹) *
            ‖x‖ := by
  have hC12 := (isSchurBounded_iff C).1 hC
  by_cases hptop : p = ∞
  · subst hptop
    have hbd (i : α) : ‖schurApply C x i‖ ≤ (rowSupNorm C).toReal * ‖x‖ :=
      norm_schurApply_le_rowSupNorm hC12.1 x i
    have hmem : Memℓp (schurApply C x) ∞ :=
      memℓp_infty ⟨(rowSupNorm C).toReal * ‖x‖, by rintro _ ⟨i, rfl⟩; exact hbd i⟩
    refine ⟨hmem, fun _ ↦ ?_⟩
    simpa only [ENNReal.toReal_top, inv_zero, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
      using lp.norm_le_of_forall_le (by positivity) hbd
  · have hp1 : 1 ≤ p := Fact.out
    have hpr : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hptop
    let M : ℝ := (rowSupNorm C).toReal ^ (1 - p.toReal⁻¹) * (colSupNorm C).toReal ^ p.toReal⁻¹
    have hM0 : 0 ≤ M := by positivity
    have h1sub : 0 ≤ 1 - p.toReal⁻¹ :=
      sub_nonneg.2 (inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hptop hp1))
    have hM_enn : ENNReal.ofReal M =
        rowSupNorm C ^ (1 - p.toReal⁻¹) * colSupNorm C ^ p.toReal⁻¹ := by
      dsimp only [M]
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg h1sub,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
        ENNReal.ofReal_toReal hC12.1.ne, ENNReal.ofReal_toReal hC12.2.ne]
    have hmem : ∑' i, ‖schurApply C x i‖ₑ ^ p.toReal ≤ ENNReal.ofReal ((M * ‖x‖) ^ p.toReal) := by
      have hroot :
          (∑' i, ‖schurApply C x i‖ₑ ^ p.toReal) ^ (1 / p.toReal) ≤
            ENNReal.ofReal (M * ‖x‖) := by
        calc
          (∑' i, ‖schurApply C x i‖ₑ ^ p.toReal) ^ (1 / p.toReal) ≤
              (∑' i, (∑' j, ‖C i j‖ₑ * ‖x j‖ₑ) ^ p.toReal) ^ (1 / p.toReal) := by
            gcongr with i; exact enorm_schurApply_le x i
          _ ≤ rowSupNorm C ^ (1 - p.toReal⁻¹) * colSupNorm C ^ p.toReal⁻¹ *
                (∑' j, ‖x j‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
            tsum_rpow_inv_tsum_mul_le_schur (fun i j ↦ ‖C i j‖ₑ) (fun j ↦ ‖x j‖ₑ)
              hp1 hptop (rowAbsSum_le_rowSupNorm C) (colAbsSum_le_colSupNorm C)
          _ = ENNReal.ofReal (M * ‖x‖) := by
            rw [lp_ofReal_norm_rpow_eq hpr x, ← hM_enn, ENNReal.ofReal_mul hM0]
      calc
        ∑' i, ‖schurApply C x i‖ₑ ^ p.toReal =
            ((∑' i, ‖schurApply C x i‖ₑ ^ p.toReal) ^ (1 / p.toReal)) ^ p.toReal := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one]
        _ ≤ (ENNReal.ofReal (M * ‖x‖)) ^ p.toReal := ENNReal.rpow_le_rpow hroot hpr.le
        _ = ENNReal.ofReal ((M * ‖x‖) ^ p.toReal) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hpr.le
    exact ⟨memℓp_of_tsum_enorm_rpow_le hpr (by positivity) hmem,
      fun h ↦ lp_norm_le_of_tsum_enorm_rpow_le hpr (by positivity) hmem h⟩

variable [CompleteSpace 𝕜]

private lemma summable_mul_of_rowAbsSum_lt_top {C : α → β → 𝕜} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {i : α} (hi : rowAbsSum C i < ⊤) (x : lp (fun _ : β ↦ 𝕜) p) :
    Summable fun j ↦ C i j * x j := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  refine Summable.of_norm_bounded ((summable_row_norm_of_lt_top hi).mul_right ‖x‖) fun j ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm hp0 x j) (norm_nonneg _)

private lemma summable_mul_of_hasBoundedColSums {C : α → β → 𝕜} (hC : HasBoundedColSums C)
    (i : α) (x : lp (fun _ : β ↦ 𝕜) 1) :
    Summable fun j ↦ C i j * x j := by
  have hx1 : Summable fun j ↦ ‖x j‖ := by
    simpa using (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
  refine Summable.of_norm_bounded (hx1.mul_left (colSupNorm C).toReal) fun j ↦ ?_
  rw [norm_mul]
  have hle : ‖C i j‖ₑ ≤ colSupNorm C :=
    (le_tsum (fun i' ↦ ‖C i' j‖ₑ) i).trans (colAbsSum_le_colSupNorm C j)
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hC.ne] at hle
  have hCij : ‖C i j‖ ≤ (colSupNorm C).toReal :=
    (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hle
  exact mul_le_mul_of_nonneg_right hCij (norm_nonneg _)

/-- **Row-sum Schur operator on `ℓ^∞`**: if `rowSupNorm C < ∞`, `C` defines a continuous linear
operator `ℓ^∞(β, 𝕜) →L[𝕜] ℓ^∞(α, 𝕜)` with operator norm at most `(rowSupNorm C).toReal`. -/
noncomputable def rowBoundedMatrixCLM (C : α → β → 𝕜) (hC : HasBoundedRowSums C) :
    lp (fun _ : β ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : α ↦ 𝕜) ∞ :=
  let hsum (z : lp (fun _ : β ↦ 𝕜) ∞) (i : α) : Summable fun j ↦ C i j * z j :=
    summable_mul_of_rowAbsSum_lt_top (rowAbsSum_lt_top_of_hasBoundedRowSums hC i) z
  LinearMap.mkContinuous
    { toFun x := ⟨schurApply C x, memℓp_infty ⟨(rowSupNorm C).toReal * ‖x‖, by
        rintro _ ⟨i, rfl⟩; exact norm_schurApply_le_rowSupNorm hC x i⟩⟩
      map_add' x y := lp.ext (funext fun i ↦ schurApply_add hsum x y i)
      map_smul' c x := lp.ext (funext fun i ↦ schurApply_smul c x i) }
    (rowSupNorm C).toReal
    fun x ↦ lp.norm_le_of_forall_le (by positivity) fun i ↦ norm_schurApply_le_rowSupNorm hC x i

@[simp]
theorem rowBoundedMatrixCLM_apply (C : α → β → 𝕜) (hC : HasBoundedRowSums C)
    (x : lp (fun _ : β ↦ 𝕜) ∞) (i : α) :
    rowBoundedMatrixCLM C hC x i = ∑' j, C i j * x j := (rfl)

/-- The operator norm of `rowBoundedMatrixCLM C hC` on `ℓ^∞` is at most `(rowSupNorm C).toReal`. -/
theorem norm_rowBoundedMatrixCLM_le (C : α → β → 𝕜) (hC : HasBoundedRowSums C) :
    ‖rowBoundedMatrixCLM C hC‖ ≤ (rowSupNorm C).toReal :=
  ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun x ↦
    lp.norm_le_of_forall_le (by positivity) fun i ↦ norm_schurApply_le_rowSupNorm hC x i

/-- **Column-sum Schur operator on `ℓ^1`**: if `colSupNorm C < ∞`, `C` defines a continuous
linear operator `ℓ^1(β, 𝕜) →L[𝕜] ℓ^1(α, 𝕜)` with operator norm at most `(colSupNorm C).toReal`. -/
noncomputable def colBoundedMatrixCLM (C : α → β → 𝕜) (hC : HasBoundedColSums C) :
    lp (fun _ : β ↦ 𝕜) 1 →L[𝕜] lp (fun _ : α ↦ 𝕜) 1 :=
  let hsum (z : lp (fun _ : β ↦ 𝕜) 1) (i : α) : Summable fun j ↦ C i j * z j :=
    summable_mul_of_hasBoundedColSums hC i z
  LinearMap.mkContinuous
    { toFun x := ⟨schurApply C x, memℓp_of_tsum_enorm_rpow_le (by simp) (by positivity)
        (tsum_enorm_schurApply_le_colSupNorm hC x)⟩
      map_add' x y := lp.ext (funext fun i ↦ schurApply_add hsum x y i)
      map_smul' c x := lp.ext (funext fun i ↦ schurApply_smul c x i) }
    (colSupNorm C).toReal
    fun x ↦ lp_norm_le_of_tsum_enorm_rpow_le (by simp) (by positivity)
      (tsum_enorm_schurApply_le_colSupNorm hC x) _

@[simp]
theorem colBoundedMatrixCLM_apply (C : α → β → 𝕜) (hC : HasBoundedColSums C)
    (x : lp (fun _ : β ↦ 𝕜) 1) (i : α) :
    colBoundedMatrixCLM C hC x i = ∑' j, C i j * x j := (rfl)

/-- The operator norm of `colBoundedMatrixCLM C hC` on `ℓ^1` is at most `(colSupNorm C).toReal`. -/
theorem norm_colBoundedMatrixCLM_le (C : α → β → 𝕜) (hC : HasBoundedColSums C) :
    ‖colBoundedMatrixCLM C hC‖ ≤ (colSupNorm C).toReal :=
  ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun x ↦
    lp_norm_le_of_tsum_enorm_rpow_le (by simp) (by positivity)
      (tsum_enorm_schurApply_le_colSupNorm hC x) _

/-- **Discrete Schur's test (`1 ≤ p ≤ ∞`)**: any matrix `C` with finite Schur norm defines a
continuous linear operator `lp (fun _ : β ↦ 𝕜) p →L[𝕜] lp (fun _ : α ↦ 𝕜) p` with operator norm
at most `(rowSupNorm C).toReal ^ (1 - p.toReal⁻¹) * (colSupNorm C).toReal ^ p.toReal⁻¹`. -/
noncomputable def schurMatrixCLM (C : α → β → 𝕜) (hC : IsSchurBounded C)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lp (fun _ : β ↦ 𝕜) p →L[𝕜] lp (fun _ : α ↦ 𝕜) p :=
  let hsum (z : lp (fun _ : β ↦ 𝕜) p) (i : α) : Summable fun j ↦ C i j * z j :=
    summable_mul_of_rowAbsSum_lt_top
      (rowAbsSum_lt_top_of_hasBoundedRowSums ((isSchurBounded_iff C).1 hC).1 i) z
  LinearMap.mkContinuous
    { toFun x := ⟨schurApply C x, (schurApply_memℓp_and_norm_le C hC p x).1⟩
      map_add' x y := lp.ext (funext fun i ↦ schurApply_add hsum x y i)
      map_smul' c x := lp.ext (funext fun i ↦ schurApply_smul c x i) }
    ((rowSupNorm C).toReal ^ (1 - p.toReal⁻¹) * (colSupNorm C).toReal ^ p.toReal⁻¹)
    fun x ↦ (schurApply_memℓp_and_norm_le C hC p x).2 _

@[simp]
theorem schurMatrixCLM_apply (C : α → β → 𝕜) (hC : IsSchurBounded C) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : lp (fun _ : β ↦ 𝕜) p) (i : α) :
    schurMatrixCLM C hC p x i = ∑' j, C i j * x j := (rfl)

/-- Refined Schur norm bound `‖C‖_{ℓ^p → ℓ^p} ≤ A^(1 - 1/p) * B^(1/p)` for `1 ≤ p ≤ ∞`. -/
theorem norm_schurMatrixCLM_le_rpow (C : α → β → 𝕜) (hC : IsSchurBounded C) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    ‖schurMatrixCLM C hC p‖ ≤
      (rowSupNorm C).toReal ^ (1 - p.toReal⁻¹) * (colSupNorm C).toReal ^ p.toReal⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦
    (schurApply_memℓp_and_norm_le C hC p x).2 _

/-- Uniform Schur norm bound `‖C‖_{ℓ^p → ℓ^p} ≤ realSchurNorm C` for all `1 ≤ p ≤ ∞`. -/
theorem norm_schurMatrixCLM_le (C : α → β → 𝕜) (hC : IsSchurBounded C) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    ‖schurMatrixCLM C hC p‖ ≤ realSchurNorm C := by
  have hp1 : 1 ≤ p := Fact.out
  have hS : realSchurNorm C = max (rowSupNorm C).toReal (colSupNorm C).toReal := by
    have h12 := (isSchurBounded_iff C).1 hC
    rw [realSchurNorm_def, schurNorm_def, ← ENNReal.toReal_max h12.1.ne h12.2.ne]
  have h1sub : 0 ≤ 1 - p.toReal⁻¹ := by
    rcases eq_or_ne p ∞ with rfl | hptop
    · simp
    · exact sub_nonneg.2 (inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hptop hp1))
  have hA_le : (rowSupNorm C).toReal ≤ realSchurNorm C := hS ▸ le_max_left _ _
  have hB_le : (colSupNorm C).toReal ≤ realSchurNorm C := hS ▸ le_max_right _ _
  calc
    ‖schurMatrixCLM C hC p‖ ≤
        (rowSupNorm C).toReal ^ (1 - p.toReal⁻¹) * (colSupNorm C).toReal ^ p.toReal⁻¹ :=
      norm_schurMatrixCLM_le_rpow C hC p
    _ ≤ (realSchurNorm C) ^ (1 - p.toReal⁻¹) * (realSchurNorm C) ^ p.toReal⁻¹ :=
      mul_le_mul
        (Real.rpow_le_rpow ENNReal.toReal_nonneg hA_le h1sub)
        (Real.rpow_le_rpow ENNReal.toReal_nonneg hB_le (by positivity))
        (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (Real.rpow_nonneg (realSchurNorm_nonneg C) _)
    _ = realSchurNorm C := by
      rcases eq_or_lt_of_le (realSchurNorm_nonneg C) with hzero | hpos
      · rw [← hzero]
        have hsum : (1 - p.toReal⁻¹) + p.toReal⁻¹ = 1 := sub_add_cancel 1 _
        by_cases h1 : 1 - p.toReal⁻¹ = 0
        · have h2 : p.toReal⁻¹ = 1 := by linarith
          simp [h2]
        · have hz1 : (0 : ℝ) ^ (1 - p.toReal⁻¹) = 0 := Real.zero_rpow h1
          simp [hz1]
      · rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]

end SchurOperators

/-! ### Section 4: Lower-triangular Toeplitz matrices on `ℕ` -/

section LowerTriangularToeplitz

section ToeplitzAlgebra

variable {𝕜 : Type*}

/-- The infinite lower-triangular Toeplitz matrix with first column `a : ℕ → 𝕜`, defined by
`(lowerTriangularToeplitz a) i j = a (i - j)` if `j ≤ i` and `0` otherwise. -/
def lowerTriangularToeplitz [Zero 𝕜] (a : ℕ → 𝕜) (i j : ℕ) : 𝕜 :=
  if j ≤ i then a (i - j) else 0

theorem lowerTriangularToeplitz_def [Zero 𝕜] (a : ℕ → 𝕜) (i j : ℕ) :
    lowerTriangularToeplitz a i j = if j ≤ i then a (i - j) else 0 := (rfl)

@[simp]
theorem lowerTriangularToeplitz_apply_le [Zero 𝕜] (a : ℕ → 𝕜) {i j : ℕ} (h : j ≤ i) :
    lowerTriangularToeplitz a i j = a (i - j) := by
  simp [lowerTriangularToeplitz_def, h]

@[simp]
theorem lowerTriangularToeplitz_apply_gt [Zero 𝕜] (a : ℕ → 𝕜) {i j : ℕ} (h : i < j) :
    lowerTriangularToeplitz a i j = 0 := by
  simp [lowerTriangularToeplitz_def, h.not_ge]

theorem lowerTriangularToeplitz_diag [Zero 𝕜] (a : ℕ → 𝕜) (i : ℕ) :
    lowerTriangularToeplitz a i i = a 0 := by
  simp

theorem isLowerTriangularMatrix_lowerTriangularToeplitz [Zero 𝕜] (a : ℕ → 𝕜) :
    IsLowerTriangularMatrix (lowerTriangularToeplitz a) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ h ↦ lowerTriangularToeplitz_apply_gt a h

theorem isTriangleMatrix_lowerTriangularToeplitz_iff [Zero 𝕜] (a : ℕ → 𝕜) :
    IsTriangleMatrix (lowerTriangularToeplitz a) ↔ a 0 ≠ 0 := by
  rw [isTriangleMatrix_def]
  simp [isLowerTriangularMatrix_lowerTriangularToeplitz]

/-- Product of two lower-triangular Toeplitz matrices is the lower-triangular Toeplitz matrix of
their Cauchy convolution. -/
theorem triMatrixMul_lowerTriangularToeplitz [Semiring 𝕜] (a b : ℕ → 𝕜) :
    triMatrixMul (lowerTriangularToeplitz a) (lowerTriangularToeplitz b) =
      lowerTriangularToeplitz (fun n ↦ ∑ k ∈ Finset.range (n + 1), a k * b (n - k)) := by
  ext i j
  by_cases hj : j ≤ i
  · rw [triMatrixMul_apply, lowerTriangularToeplitz_apply_le _ hj]
    have hsplit :
        (∑ m ∈ Finset.range (i + 1),
          lowerTriangularToeplitz a i m * lowerTriangularToeplitz b m j) =
          ∑ m ∈ Finset.Ico j (i + 1), a (i - m) * b (m - j) := by
      have hsub : Finset.Ico j (i + 1) ⊆ Finset.range (i + 1) := by
        intro m hm
        exact Finset.mem_range.2 (Finset.mem_Ico.1 hm).2
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm' := Finset.mem_Ico.1 hm
        rw [lowerTriangularToeplitz_apply_le a (Nat.le_of_lt_succ hm'.2),
          lowerTriangularToeplitz_apply_le b hm'.1]
      · intro m hm hnot
        have hmlt : m < i + 1 := Finset.mem_range.1 hm
        have hlt : m < j := by
          by_contra hmj
          exact hnot (Finset.mem_Ico.2 ⟨not_lt.1 hmj, hmlt⟩)
        rw [lowerTriangularToeplitz_apply_gt b hlt, mul_zero]
    rw [hsplit]
    refine Finset.sum_bij (fun m _ ↦ i - m) ?_ ?_ ?_ ?_
    · intro m hm
      have hm' := Finset.mem_Ico.1 hm
      exact Finset.mem_range.2 (by omega)
    · intro m₁ hm₁ m₂ hm₂ h
      have h1 := (Finset.mem_Ico.1 hm₁).2
      have h2 := (Finset.mem_Ico.1 hm₂).2
      omega
    · intro k hk
      have hk' := Finset.mem_range.1 hk
      refine ⟨i - k, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      have hm' := Finset.mem_Ico.1 hm
      congr 2
      omega
  · rw [lowerTriangularToeplitz_apply_gt _ (not_le.1 hj), triMatrixMul_apply]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm' := Finset.mem_range.1 hm
    rcases le_or_gt j m with hjm | hmj
    · have : i < m := by omega
      rw [lowerTriangularToeplitz_apply_gt a this, zero_mul]
    · rw [lowerTriangularToeplitz_apply_gt b hmj, mul_zero]

end ToeplitzAlgebra

section ToeplitzSchur

variable {𝕜 : Type*} [SeminormedAddCommGroup 𝕜]

/-- The `i`-th row `ℓ¹` sum of `lowerTriangularToeplitz a` equals the partial sum
`∑ k < i + 1, ‖a k‖ₑ`. -/
theorem rowAbsSum_lowerTriangularToeplitz (a : ℕ → 𝕜) (i : ℕ) :
    rowAbsSum (lowerTriangularToeplitz a) i = ∑ k ∈ Finset.range (i + 1), ‖a k‖ₑ := by
  rw [rowAbsSum_def, tsum_eq_sum (s := Finset.range (i + 1))]
  · refine Finset.sum_bij (fun j _ ↦ i - j) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega)
    · intro j₁ hj₁ j₂ hj₂ h
      have h1 := Finset.mem_range.1 hj₁
      have h2 := Finset.mem_range.1 hj₂
      omega
    · intro k hk; refine ⟨i - k, Finset.mem_range.2 (by have := Finset.mem_range.1 hk; omega), by
        have := Finset.mem_range.1 hk; omega⟩
    · intro j hj
      rw [lowerTriangularToeplitz_apply_le a (Nat.le_of_lt_succ (Finset.mem_range.1 hj))]
  · intro j hj
    have hj' : i < j := by
      rw [Finset.mem_range, not_lt] at hj
      exact hj
    rw [lowerTriangularToeplitz_apply_gt a hj', eNorm_zero]

@[simp]
theorem colAbsSum_lowerTriangularToeplitz (a : ℕ → 𝕜) (j : ℕ) :
    colAbsSum (lowerTriangularToeplitz a) j = ∑' k, ‖a k‖ₑ := by
  rw [colAbsSum_def, tsum_eq_iSup_sum, tsum_eq_iSup_sum]
  refine le_antisymm (iSup_le fun s ↦ ?_) (iSup_le fun s ↦ ?_)
  · let t : Finset ℕ := (s.filter (fun i ↦ j ≤ i)).image (fun i ↦ i - j)
    calc
      ∑ i ∈ s, ‖lowerTriangularToeplitz a i j‖ₑ =
          ∑ i ∈ s.filter (fun i ↦ j ≤ i), ‖lowerTriangularToeplitz a i j‖ₑ := by
        rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ j ≤ i)]
        have hzero : ∑ i ∈ s.filter (fun i ↦ ¬ j ≤ i), ‖lowerTriangularToeplitz a i j‖ₑ = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [lowerTriangularToeplitz_apply_gt a (not_le.1 (Finset.mem_filter.1 hi).2),
              eNorm_zero]
        rw [hzero, add_zero]
      _ = ∑ k ∈ t, ‖a k‖ₑ := by
        refine Finset.sum_bij (fun i _ ↦ i - j) (fun i hi ↦ Finset.mem_image_of_mem _ hi)
          ?_ ?_ ?_
        · intro i₁ hi₁ i₂ hi₂ h
          have h1 := (Finset.mem_filter.1 hi₁).2
          have h2 := (Finset.mem_filter.1 hi₂).2
          omega
        · intro k hk
          rcases Finset.mem_image.1 hk with ⟨i, hi, rfl⟩
          exact ⟨i, hi, rfl⟩
        · intro i hi
          rw [lowerTriangularToeplitz_apply_le a (Finset.mem_filter.1 hi).2]
      _ ≤ ⨆ t' : Finset ℕ, ∑ k ∈ t', ‖a k‖ₑ :=
        le_iSup (fun t' : Finset ℕ ↦ ∑ k ∈ t', ‖a k‖ₑ) t
  · refine (le_of_eq ?_).trans (le_iSup (fun t' : Finset ℕ ↦ ∑ i ∈ t', _) (s.image (· + j)))
    refine Finset.sum_bij (fun k _ ↦ k + j) (fun k hk ↦ Finset.mem_image_of_mem _ hk)
      ?_ ?_ ?_
    · intro k₁ _ k₂ _ h; omega
    · intro i hi
      rcases Finset.mem_image.1 hi with ⟨k, hk, rfl⟩
      exact ⟨k, hk, rfl⟩
    · intro k _
      rw [lowerTriangularToeplitz_apply_le a (Nat.le_add_left j k), add_tsub_cancel_right]

@[simp]
theorem rowSupNorm_lowerTriangularToeplitz (a : ℕ → 𝕜) :
    rowSupNorm (lowerTriangularToeplitz a) = ∑' k, ‖a k‖ₑ := by
  rw [rowSupNorm_def]
  simp_rw [rowAbsSum_lowerTriangularToeplitz]
  exact le_antisymm
    (iSup_le fun i ↦ sum_le_tsum (Finset.range (i + 1)))
    (by
      rw [ENNReal.tsum_eq_iSup_nat]
      exact iSup_le fun n ↦
        (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ n))).trans
          (le_iSup (fun i ↦ ∑ k ∈ Finset.range (i + 1), ‖a k‖ₑ) n))

@[simp]
theorem colSupNorm_lowerTriangularToeplitz (a : ℕ → 𝕜) :
    colSupNorm (lowerTriangularToeplitz a) = ∑' k, ‖a k‖ₑ := by
  rw [colSupNorm_def]
  simp_rw [colAbsSum_lowerTriangularToeplitz]
  simp

/-- The Schur norm of `lowerTriangularToeplitz a` equals `∑' k, ‖a k‖ₑ`. -/
@[simp]
theorem schurNorm_lowerTriangularToeplitz_eq_tsum (a : ℕ → 𝕜) :
    schurNorm (lowerTriangularToeplitz a) = ∑' k, ‖a k‖ₑ := by
  rw [schurNorm_def, rowSupNorm_lowerTriangularToeplitz, colSupNorm_lowerTriangularToeplitz,
    max_self]

theorem isSchurBounded_lowerTriangularToeplitz_iff (a : ℕ → 𝕜) :
    IsSchurBounded (lowerTriangularToeplitz a) ↔ Summable fun k ↦ ‖a k‖ := by
  rw [isSchurBounded_def, schurNorm_lowerTriangularToeplitz_eq_tsum]
  constructor
  · intro h
    exact summable_of_tsum_enorm_lt_top h
  · intro ha
    calc
      ∑' k, ‖a k‖ₑ = ENNReal.ofReal (∑' k, ‖a k‖) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) ha]
        simp_rw [ofReal_norm]
      _ < ⊤ := ENNReal.ofReal_lt_top

/-- When `a` is `ℓ¹`-summable, `realSchurNorm (lowerTriangularToeplitz a) = ∑' k, ‖a k‖`. -/
theorem realSchurNorm_lowerTriangularToeplitz {a : ℕ → 𝕜} (ha : Summable fun k ↦ ‖a k‖) :
    realSchurNorm (lowerTriangularToeplitz a) = ∑' k, ‖a k‖ := by
  have heq : ∑' k, ‖a k‖ₑ = ENNReal.ofReal (∑' k, ‖a k‖) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) ha]
    simp_rw [ofReal_norm]
  rw [realSchurNorm_def, schurNorm_lowerTriangularToeplitz_eq_tsum, heq,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ norm_nonneg _)]

end ToeplitzSchur

section ToeplitzCLM

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- Bounded lower-triangular Toeplitz operator on `lp (fun _ : ℕ ↦ 𝕜) p` for `1 ≤ p ≤ ∞`. -/
noncomputable def toeplitzSchurCLM (a : ℕ → 𝕜) (ha : Summable fun k ↦ ‖a k‖)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
  schurMatrixCLM (lowerTriangularToeplitz a)
    ((isSchurBounded_lowerTriangularToeplitz_iff a).2 ha) p

@[simp]
theorem toeplitzSchurCLM_apply (a : ℕ → 𝕜) (ha : Summable fun k ↦ ‖a k‖)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : lp (fun _ : ℕ ↦ 𝕜) p) (i : ℕ) :
    toeplitzSchurCLM a ha p x i = ∑ j ∈ Finset.range (i + 1), a (i - j) * x j := by
  rw [toeplitzSchurCLM, schurMatrixCLM_apply, tsum_eq_sum (s := Finset.range (i + 1))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [lowerTriangularToeplitz_apply_le a (Nat.le_of_lt_succ (Finset.mem_range.1 hj))]
  · intro j hj
    have hj' : i < j := by rw [Finset.mem_range, not_lt] at hj; exact hj
    rw [lowerTriangularToeplitz_apply_gt a hj', zero_mul]

/-- The operator norm of `toeplitzSchurCLM a ha p` on `ℓ^p` is at most `∑' k, ‖a k‖`. -/
theorem norm_toeplitzSchurCLM_le (a : ℕ → 𝕜) (ha : Summable fun k ↦ ‖a k‖)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖toeplitzSchurCLM a ha p‖ ≤ ∑' k, ‖a k‖ := by
  calc
    ‖toeplitzSchurCLM a ha p‖ ≤ realSchurNorm (lowerTriangularToeplitz a) :=
      norm_schurMatrixCLM_le _ _ p
    _ = ∑' k, ‖a k‖ := realSchurNorm_lowerTriangularToeplitz ha

end ToeplitzCLM

end LowerTriangularToeplitz

/-! ### Section 5: Diagonal weights and weighted `ℓ^p_w` Schur bounds via `MatrixDomain` -/

section WeightedSchur

section DiagMatrices

variable {𝕜 : Type*}

/-- Diagonal infinite matrix with diagonal entries `w : ℕ → 𝕜`. -/
def diagWeightMatrix [Zero 𝕜] (w : ℕ → 𝕜) (i j : ℕ) : 𝕜 :=
  if i = j then w i else 0

theorem diagWeightMatrix_def [Zero 𝕜] (w : ℕ → 𝕜) (i j : ℕ) :
    diagWeightMatrix w i j = if i = j then w i else 0 := (rfl)

@[simp]
theorem diagWeightMatrix_apply_self [Zero 𝕜] (w : ℕ → 𝕜) (i : ℕ) :
    diagWeightMatrix w i i = w i := by
  simp [diagWeightMatrix_def]

@[simp]
theorem diagWeightMatrix_apply_ne [Zero 𝕜] (w : ℕ → 𝕜) {i j : ℕ} (h : i ≠ j) :
    diagWeightMatrix w i j = 0 := by
  simp [diagWeightMatrix_def, h]

theorem isLowerTriangularMatrix_diagWeightMatrix [Zero 𝕜] (w : ℕ → 𝕜) :
    IsLowerTriangularMatrix (diagWeightMatrix w) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ h ↦ diagWeightMatrix_apply_ne w h.ne

theorem isTriangleMatrix_diagWeightMatrix_iff [Zero 𝕜] (w : ℕ → 𝕜) :
    IsTriangleMatrix (diagWeightMatrix w) ↔ ∀ n, w n ≠ 0 := by
  rw [isTriangleMatrix_def]
  simp [isLowerTriangularMatrix_diagWeightMatrix]

/-- Diagonal similarity conjugate `(D_w C D_w⁻¹)_{i,j} = w_i C_{i,j} w_j⁻¹`. -/
def diagConjugate [Semiring 𝕜] [Inv 𝕜] (w : ℕ → 𝕜) (C : ℕ → ℕ → 𝕜) (i j : ℕ) : 𝕜 :=
  w i * C i j * (w j)⁻¹

theorem diagConjugate_def [Semiring 𝕜] [Inv 𝕜] (w : ℕ → 𝕜) (C : ℕ → ℕ → 𝕜) (i j : ℕ) :
    diagConjugate w C i j = w i * C i j * (w j)⁻¹ := (rfl)

/-- Triangular inverse of a diagonal triangle matrix is the diagonal matrix of reciprocals. -/
theorem triMatrixInv_diagWeightMatrix [Field 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]
    {w : ℕ → 𝕜} (hw : IsTriangleMatrix (diagWeightMatrix w)) :
    triMatrixInv (diagWeightMatrix w) = diagWeightMatrix (fun k ↦ (w k)⁻¹) := by
  refine (hw.eq_triMatrixInv_of_matrixTransform_right fun x ↦ funext fun i ↦ ?_).symm
  rw [(isLowerTriangularMatrix_diagWeightMatrix w).matrixTransform_apply]
  have hterm (j : ℕ) :
      diagWeightMatrix w i j * matrixTransform (diagWeightMatrix fun k ↦ (w k)⁻¹) x j =
        if j = i then x i else 0 := by
    by_cases hij : i = j
    · subst hij
      rw [(isLowerTriangularMatrix_diagWeightMatrix _).matrixTransform_apply,
        Finset.sum_eq_single i]
      · simp [(isTriangleMatrix_diagWeightMatrix_iff w).1 hw i]
      · intro k _ hki; simp [hki.symm]
      · intro hi; exact (hi (Finset.mem_range.2 (Nat.lt_succ_self i))).elim
    · simp [hij, Ne.symm hij]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' (Finset.range (i + 1)) i]
  simp

theorem matrixTransform_diagWeightMatrix_inv [Field 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]
    {w : ℕ → 𝕜} (hw : IsTriangleMatrix (diagWeightMatrix w)) (y : ℕ → 𝕜) (i : ℕ) :
    matrixTransform (triMatrixInv (diagWeightMatrix w)) y i = (w i)⁻¹ * y i := by
  rw [triMatrixInv_diagWeightMatrix hw,
    (isLowerTriangularMatrix_diagWeightMatrix _).matrixTransform_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji.symm]
  · intro hi; exact (hi (Finset.mem_range.2 (Nat.lt_succ_self i))).elim

/-- Geometric weights `k ↦ σ ^ (k + 1)` as a sequence in `𝕜`. -/
def geomWeightSeq [MonoidWithZero 𝕜] (σ : 𝕜) (k : ℕ) : 𝕜 := σ ^ (k + 1)

theorem geomWeightSeq_def [MonoidWithZero 𝕜] (σ : 𝕜) (k : ℕ) :
    geomWeightSeq σ k = σ ^ (k + 1) := (rfl)

theorem isTriangleMatrix_diagWeightMatrix_geom [Semiring 𝕜] [NoZeroDivisors 𝕜]
    {σ : 𝕜} (hσ : σ ≠ 0) :
    IsTriangleMatrix (diagWeightMatrix (geomWeightSeq σ)) :=
  (isTriangleMatrix_diagWeightMatrix_iff _).2 fun k ↦ pow_ne_zero (k + 1) hσ

/-- Conjugating a lower-triangular Toeplitz matrix `T(a)` by geometric weights `σ ^ (k + 1)`
yields the lower-triangular Toeplitz matrix `T(k ↦ σ ^ k * a k)`. -/
theorem diagConjugate_lowerTriangularToeplitz_geom [Semifield 𝕜] {σ : 𝕜} (hσ : σ ≠ 0)
    (a : ℕ → 𝕜) :
    diagConjugate (geomWeightSeq σ) (lowerTriangularToeplitz a) =
      lowerTriangularToeplitz (fun k ↦ σ ^ k * a k) := by
  ext i j
  rw [diagConjugate_def, geomWeightSeq_def, geomWeightSeq_def]
  by_cases hj : j ≤ i
  · rw [lowerTriangularToeplitz_apply_le _ hj, lowerTriangularToeplitz_apply_le _ hj]
    have hsplit : σ ^ (i + 1) = σ ^ (i - j) * σ ^ (j + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hsplit, mul_assoc, mul_assoc, mul_comm (σ ^ (j + 1)), mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero (j + 1) hσ), mul_one]
  · rw [lowerTriangularToeplitz_apply_gt _ (not_le.1 hj),
      lowerTriangularToeplitz_apply_gt _ (not_le.1 hj), mul_zero, zero_mul]

end DiagMatrices

section WeightedMatrixDomain

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Weighted `ℓ^p_w` Schur theorem on `MatrixDomain`**: if `(w i * C i j * (w j)⁻¹)` is Schur
bounded, then `C` acts continuously on the weighted BK-space
`MatrixDomain (diagWeightMatrix w) hw (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p))` with
operator norm at most `realSchurNorm (diagConjugate w C)`. -/
noncomputable def weightedSchurMatrixCLM {w : ℕ → 𝕜}
    (hw : IsTriangleMatrix (diagWeightMatrix w)) (C : ℕ → ℕ → 𝕜)
    (hC : IsSchurBounded (diagConjugate w C)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MatrixDomain (diagWeightMatrix w) hw (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)) →L[𝕜]
      MatrixDomain (diagWeightMatrix w) hw (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)) :=
  let e := (matrixDomainLinearIsometryEquiv
    (diagWeightMatrix w) hw
    (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p))).toContinuousLinearEquiv
  (e.symm.toContinuousLinearMap.comp (schurMatrixCLM (diagConjugate w C) hC p)).comp
    e.toContinuousLinearMap

/-- Coordinate action of `weightedSchurMatrixCLM` on the sequence embedding
`matrixDomainToSeqLM`. -/
theorem weightedSchurMatrixCLM_apply {w : ℕ → 𝕜}
    (hw : IsTriangleMatrix (diagWeightMatrix w)) (C : ℕ → ℕ → 𝕜)
    (hC : IsSchurBounded (diagConjugate w C)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : MatrixDomain (diagWeightMatrix w) hw (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)))
    (i : ℕ) :
    matrixDomainToSeqLM (diagWeightMatrix w) hw (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p))
        (weightedSchurMatrixCLM hw C hC p x) i =
      ∑' j, C i j * matrixDomainToSeqLM (diagWeightMatrix w) hw
        (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)) x j := by
  have hwi (k : ℕ) : w k ≠ 0 := (isTriangleMatrix_diagWeightMatrix_iff w).1 hw k
  have hx (j : ℕ) :
      matrixDomainToSeqLM (diagWeightMatrix w) hw (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p))
          x j =
        (w j)⁻¹ * x.toTarget j := by
    rw [matrixDomainToSeqLM_apply, matrixTransform_diagWeightMatrix_inv hw,
      FunLike.coeLinearMap_apply]
  have hres :
      matrixDomainToSeqLM (diagWeightMatrix w) hw (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p))
          (weightedSchurMatrixCLM hw C hC p x) i =
        (w i)⁻¹ * ∑' j, diagConjugate w C i j * x.toTarget j := by
    rw [weightedSchurMatrixCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      matrixDomainToSeqLM_apply, matrixTransform_diagWeightMatrix_inv hw]
    simp [FunLike.coeLinearMap_apply, schurMatrixCLM_apply]
  rw [hres, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [hx j, diagConjugate_def]
  have hwi' : w i ≠ 0 := hwi i
  field_simp

/-- The operator norm of `weightedSchurMatrixCLM` on `MatrixDomain` is at most
`realSchurNorm (diagConjugate w C)`. -/
theorem norm_weightedSchurMatrixCLM_le {w : ℕ → 𝕜}
    (hw : IsTriangleMatrix (diagWeightMatrix w)) (C : ℕ → ℕ → 𝕜)
    (hC : IsSchurBounded (diagConjugate w C)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖weightedSchurMatrixCLM hw C hC p‖ ≤ realSchurNorm (diagConjugate w C) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (realSchurNorm_nonneg _) fun x ↦ ?_
  have he : ‖weightedSchurMatrixCLM hw C hC p x‖ =
      ‖schurMatrixCLM (diagConjugate w C) hC p x.toTarget‖ := by
    rw [weightedSchurMatrixCLM, MatrixDomain.norm_def]
    simp
  have hx : ‖x.toTarget‖ = ‖x‖ := (MatrixDomain.norm_def x).symm
  rw [he, ← hx]
  exact ((schurMatrixCLM (diagConjugate w C) hC p).le_opNorm x.toTarget).trans
    (mul_le_mul_of_nonneg_right (norm_schurMatrixCLM_le _ _ p) (norm_nonneg _))

/-- Weighted `ℓ^p_σ` Toeplitz Schur operator (`w_k = σ ^ (k + 1)`, `σ > 0`) on `MatrixDomain`. -/
noncomputable def weightedToeplitzSchurCLM {σ : ℝ} (hσ : 0 < σ) (a : ℕ → 𝕜)
    (ha : Summable fun k ↦ σ ^ k * ‖a k‖) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MatrixDomain (diagWeightMatrix (geomWeightSeq (σ : 𝕜)))
      (isTriangleMatrix_diagWeightMatrix_geom (𝕜 := 𝕜) (by exact_mod_cast hσ.ne'))
      (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)) →L[𝕜]
    MatrixDomain (diagWeightMatrix (geomWeightSeq (σ : 𝕜)))
      (isTriangleMatrix_diagWeightMatrix_geom (𝕜 := 𝕜) (by exact_mod_cast hσ.ne'))
      (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)) :=
  weightedSchurMatrixCLM
    (isTriangleMatrix_diagWeightMatrix_geom (𝕜 := 𝕜) (by exact_mod_cast hσ.ne'))
    (lowerTriangularToeplitz a)
    (by
      have hσk : (σ : 𝕜) ≠ 0 := by exact_mod_cast hσ.ne'
      have hconj := diagConjugate_lowerTriangularToeplitz_geom hσk a
      rw [hconj, isSchurBounded_lowerTriangularToeplitz_iff]
      simpa [norm_mul, RCLike.norm_ofReal, abs_of_pos hσ] using ha)
    p

/-- Coordinate action of `weightedToeplitzSchurCLM` on the sequence embedding
`matrixDomainToSeqLM`. -/
theorem weightedToeplitzSchurCLM_apply {σ : ℝ} (hσ : 0 < σ) (a : ℕ → 𝕜)
    (ha : Summable fun k ↦ σ ^ k * ‖a k‖) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : MatrixDomain (diagWeightMatrix (geomWeightSeq (σ : 𝕜)))
      (isTriangleMatrix_diagWeightMatrix_geom (𝕜 := 𝕜) (by exact_mod_cast hσ.ne'))
      (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p))) (i : ℕ) :
    matrixDomainToSeqLM (diagWeightMatrix (geomWeightSeq (σ : 𝕜)))
        (isTriangleMatrix_diagWeightMatrix_geom (𝕜 := 𝕜) (by exact_mod_cast hσ.ne'))
        (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p))
        (weightedToeplitzSchurCLM (𝕜 := 𝕜) hσ a ha p x) i =
      ∑ j ∈ Finset.range (i + 1), a (i - j) *
        matrixDomainToSeqLM (diagWeightMatrix (geomWeightSeq (σ : 𝕜)))
          (isTriangleMatrix_diagWeightMatrix_geom (𝕜 := 𝕜) (by exact_mod_cast hσ.ne'))
          (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)) x j := by
  rw [weightedToeplitzSchurCLM, weightedSchurMatrixCLM_apply,
    tsum_eq_sum (s := Finset.range (i + 1))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [lowerTriangularToeplitz_apply_le a (Nat.le_of_lt_succ (Finset.mem_range.1 hj))]
  · intro j hj
    have hj' : i < j := by rw [Finset.mem_range, not_lt] at hj; exact hj
    rw [lowerTriangularToeplitz_apply_gt a hj', zero_mul]

/-- The operator norm of `weightedToeplitzSchurCLM hσ a ha p` on `ℓ^p_σ` is at most
`∑' k, σ ^ k * ‖a k‖`. -/
theorem norm_weightedToeplitzSchurCLM_le {σ : ℝ} (hσ : 0 < σ) (a : ℕ → 𝕜)
    (ha : Summable fun k ↦ σ ^ k * ‖a k‖) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖weightedToeplitzSchurCLM (𝕜 := 𝕜) hσ a ha p‖ ≤ ∑' k, σ ^ k * ‖a k‖ := by
  have hσk : (σ : 𝕜) ≠ 0 := by exact_mod_cast hσ.ne'
  have hsumk : Summable fun k ↦ ‖(σ : 𝕜) ^ k * a k‖ := by
    simpa [norm_mul, abs_of_pos hσ] using ha
  have hbd := norm_weightedSchurMatrixCLM_le
    (isTriangleMatrix_diagWeightMatrix_geom hσk)
    (lowerTriangularToeplitz a)
    (by
      have hconj := diagConjugate_lowerTriangularToeplitz_geom hσk a
      rwa [hconj, isSchurBounded_lowerTriangularToeplitz_iff])
    p
  refine hbd.trans_eq ?_
  have hconj := diagConjugate_lowerTriangularToeplitz_geom hσk a
  simp_rw [hconj]
  rw [realSchurNorm_lowerTriangularToeplitz hsumk]
  refine tsum_congr fun k ↦ ?_
  simp [norm_mul, abs_of_pos hσ]

/-- Geometric-decay summability and series bound: if `‖a k‖ ≤ C * ρ ^ (-(k + 1 : ℤ))` for all `k`
with `0 ≤ σ < ρ`, then `k ↦ σ ^ k * ‖a k‖` is summable with sum at most `C / (ρ - σ)`. -/
theorem summable_geom_mul_of_norm_le_zpow {a : ℕ → 𝕜} {C σ ρ : ℝ} (hσ : 0 ≤ σ) (hρ : σ < ρ)
    (ha : ∀ k, ‖a k‖ ≤ C * ρ ^ (-(k + 1 : ℤ))) :
    Summable (fun k ↦ σ ^ k * ‖a k‖) ∧ ∑' k, σ ^ k * ‖a k‖ ≤ C / (ρ - σ) := by
  have hρpos : 0 < ρ := hσ.trans_lt hρ
  have hq : σ / ρ < 1 := (div_lt_one hρpos).2 hρ
  have hq0 : 0 ≤ σ / ρ := div_nonneg hσ hρpos.le
  have hgeom : Summable fun k : ℕ ↦ (C * ρ⁻¹) * (σ / ρ) ^ k :=
    (summable_geometric_of_lt_one hq0 hq).mul_left _
  have hle (k : ℕ) : σ ^ k * ‖a k‖ ≤ (C * ρ⁻¹) * (σ / ρ) ^ k := by
    have hpow : ρ ^ (-(k + 1 : ℤ)) = ρ⁻¹ * (ρ⁻¹) ^ k := by
      rw [neg_add, zpow_add₀ hρpos.ne', zpow_neg_one, zpow_neg, zpow_natCast, inv_pow, mul_comm]
    calc
      σ ^ k * ‖a k‖ ≤ σ ^ k * (C * ρ ^ (-(k + 1 : ℤ))) :=
        mul_le_mul_of_nonneg_left (ha k) (pow_nonneg hσ k)
      _ = (C * ρ⁻¹) * (σ / ρ) ^ k := by
        rw [hpow, div_pow, inv_pow]; ring
  have hsum : Summable fun k ↦ σ ^ k * ‖a k‖ :=
    hgeom.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg hσ k) (norm_nonneg _)) hle
  refine ⟨hsum, ?_⟩
  calc
    ∑' k, σ ^ k * ‖a k‖ ≤ ∑' k, (C * ρ⁻¹) * (σ / ρ) ^ k := hsum.tsum_le_tsum hle hgeom
    _ = (C * ρ⁻¹) * (1 - σ / ρ)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq]
    _ = C / (ρ - σ) := by
      have hsub : ρ - σ ≠ 0 := sub_ne_zero.2 hρ.ne'
      field_simp

/-- Under geometric decay `‖a k‖ ≤ C * ρ ^ (-(k + 1 : ℤ))` with `0 < σ < ρ`, the weighted
Toeplitz Schur operator norm is bounded by `C / (ρ - σ)`. -/
theorem norm_weightedToeplitzSchurCLM_le_of_norm_le_zpow {a : ℕ → 𝕜} {C σ ρ : ℝ}
    (hσ : 0 < σ) (hρ : σ < ρ) (ha : ∀ k, ‖a k‖ ≤ C * ρ ^ (-(k + 1 : ℤ)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖weightedToeplitzSchurCLM (𝕜 := 𝕜) hσ a
      (summable_geom_mul_of_norm_le_zpow hσ.le hρ ha).1 p‖ ≤ C / (ρ - σ) :=
  (norm_weightedToeplitzSchurCLM_le hσ a _ p).trans
    (summable_geom_mul_of_norm_le_zpow hσ.le hρ ha).2

/-- Exponential-decay summability and series bound: if `‖a k‖ ≤ (M / 2) * ρ ^ (-(k + 1 : ℤ))` for
all `k` with `0 ≤ σ < ρ`, then `k ↦ σ ^ k * ‖a k‖` is summable with sum at most
`M / (2 * (ρ - σ))`. -/
theorem summable_geom_mul_of_norm_le {a : ℕ → 𝕜} {M σ ρ : ℝ} (hσ : 0 ≤ σ) (hρ : σ < ρ)
    (ha : ∀ k, ‖a k‖ ≤ (M / 2) * ρ ^ (-(k + 1 : ℤ))) :
    Summable (fun k ↦ σ ^ k * ‖a k‖) ∧ ∑' k, σ ^ k * ‖a k‖ ≤ M / (2 * (ρ - σ)) := by
  obtain ⟨hsum, hle⟩ := summable_geom_mul_of_norm_le_zpow hσ hρ ha
  rw [div_div] at hle
  exact ⟨hsum, hle⟩

/-- Under geometric decay `‖a k‖ ≤ (M / 2) * ρ ^ (-(k + 1 : ℤ))` with `0 < σ < ρ`, the weighted
Toeplitz Schur operator norm is bounded by `M / (2 * (ρ - σ))`. -/
theorem norm_weightedToeplitzSchurCLM_le_of_norm_le {σ ρ M : ℝ} (hσ : 0 < σ) (hρ : σ < ρ)
    {a : ℕ → 𝕜} (ha : ∀ k, ‖a k‖ ≤ (M / 2) * ρ ^ (-(k + 1 : ℤ)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖weightedToeplitzSchurCLM (𝕜 := 𝕜) hσ a
      (summable_geom_mul_of_norm_le hσ.le hρ ha).1 p‖ ≤ M / (2 * (ρ - σ)) :=
  (norm_weightedToeplitzSchurCLM_le hσ a _ p).trans
    (summable_geom_mul_of_norm_le hσ.le hρ ha).2

end WeightedMatrixDomain

end WeightedSchur

/-! ### Section 6: Concrete positive and negative Schur witnesses -/

section Witnesses

/-- Positive witness: the geometric lower-triangular Toeplitz matrix with first column
`k ↦ (2 : ℝ)⁻¹ ^ k` is Schur-bounded with Schur norm `2`, and defines a contraction of norm `≤ 2`
both on `ℓ^p(ℕ, ℝ)` (`1 ≤ p ≤ ∞`) and on the weighted space with geometric weight
`(3/2) ^ (k + 1)`. -/
theorem isSchurBounded_lowerTriangularToeplitz_invTwoPow :
    IsSchurBounded (lowerTriangularToeplitz fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) ∧
      realSchurNorm (lowerTriangularToeplitz fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) = 2 := by
  have hsum : Summable fun k : ℕ ↦ ‖((2 : ℝ)⁻¹) ^ k‖ := by
    simpa [Real.norm_of_nonneg (by positivity : 0 ≤ ((2 : ℝ)⁻¹) ^ _)] using
      summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨(isSchurBounded_lowerTriangularToeplitz_iff _).2 hsum, ?_⟩
  rw [realSchurNorm_lowerTriangularToeplitz hsum]
  calc
    ∑' k : ℕ, ‖((2 : ℝ)⁻¹) ^ k‖ = ∑' k : ℕ, ((2 : ℝ)⁻¹) ^ k := by
      refine tsum_congr fun k ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
    _ = (1 - (2 : ℝ)⁻¹)⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
    _ = 2 := by norm_num

/-- Operator-level positive witness for `k ↦ (2 : ℝ)⁻¹ ^ k` on `lp` and on weighted `MatrixDomain`
at `σ = 3 / 2`. -/
theorem norm_toeplitzSchurCLM_and_weighted_invTwoPow (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (∃ ha : Summable fun k : ℕ ↦ ‖((2 : ℝ)⁻¹) ^ k‖,
        ‖toeplitzSchurCLM (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) ha p‖ ≤ 2) ∧
      (∃ hw : Summable fun k : ℕ ↦ (3 / 2 : ℝ) ^ k * ‖((2 : ℝ)⁻¹) ^ k‖,
        ‖weightedToeplitzSchurCLM (𝕜 := ℝ) (by norm_num : (0 : ℝ) < 3 / 2)
          (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) hw p‖ ≤ 4) := by
  have ha : Summable fun k : ℕ ↦ ‖((2 : ℝ)⁻¹) ^ k‖ :=
    (isSchurBounded_lowerTriangularToeplitz_iff _).1
      isSchurBounded_lowerTriangularToeplitz_invTwoPow.1
  have hw : Summable fun k : ℕ ↦ (3 / 2 : ℝ) ^ k * ‖((2 : ℝ)⁻¹) ^ k‖ := by
    have heq : (fun k : ℕ ↦ (3 / 2 : ℝ) ^ k * ‖((2 : ℝ)⁻¹) ^ k‖) = fun k ↦ (3 / 4 : ℝ) ^ k := by
      ext k
      rw [Real.norm_of_nonneg (by positivity), ← mul_pow]
      norm_num
    rw [heq]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine ⟨⟨ha, (norm_toeplitzSchurCLM_le _ ha p).trans_eq ?_⟩, ⟨hw, ?_⟩⟩
  · have h2 := isSchurBounded_lowerTriangularToeplitz_invTwoPow.2
    rwa [realSchurNorm_lowerTriangularToeplitz ha] at h2
  refine (norm_weightedToeplitzSchurCLM_le (𝕜 := ℝ)
    (by norm_num : (0 : ℝ) < 3 / 2) _ hw p).trans_eq ?_
  have heq : (fun k : ℕ ↦ (3 / 2 : ℝ) ^ k * ‖((2 : ℝ)⁻¹) ^ k‖) = fun k ↦ (3 / 4 : ℝ) ^ k := by
    ext k
    rw [Real.norm_of_nonneg (by positivity), ← mul_pow]
    norm_num
  rw [heq, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Negative/sharpness witness: the constant-`1` lower-triangular Toeplitz matrix (prefix-sum
matrix) is not Schur-bounded (`schurNorm = ⊤`) and maps `unitSeq 0 ∈ ℓ^p` outside `ℓ^p` for every
finite `1 ≤ p < ∞`. -/
theorem not_isSchurBounded_lowerTriangularToeplitz_constOne :
    ¬ IsSchurBounded (lowerTriangularToeplitz fun _ : ℕ ↦ (1 : ℝ)) ∧
      schurNorm (lowerTriangularToeplitz fun _ : ℕ ↦ (1 : ℝ)) = ⊤ := by
  have htsum : (∑' _ : ℕ, ‖(1 : ℝ)‖ₑ) = ⊤ := by
    simp only [eNorm_one]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  have hnorm : schurNorm (lowerTriangularToeplitz fun _ : ℕ ↦ (1 : ℝ)) = ⊤ := by
    rw [schurNorm_lowerTriangularToeplitz_eq_tsum, htsum]
  exact ⟨by rw [isSchurBounded_def, hnorm]; exact lt_irrefl _, hnorm⟩

/-- The prefix-sum matrix maps `unitSeq 0` outside `ℓ^p` for every finite `1 ≤ p < ∞`. -/
theorem not_memℓp_matrixTransform_lowerTriangularToeplitz_constOne {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hptop : p ≠ ∞) :
    ¬ Memℓp (matrixTransform (lowerTriangularToeplitz fun _ : ℕ ↦ (1 : ℝ)) (unitSeq 0)) p := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hptop
  intro hmem
  have heq : matrixTransform (lowerTriangularToeplitz fun _ : ℕ ↦ (1 : ℝ)) (unitSeq 0) =
      fun _ : ℕ ↦ (1 : ℝ) := by
    ext i
    rw [(isLowerTriangularMatrix_lowerTriangularToeplitz _).matrixTransform_apply]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0; simp [unitSeq_ne hj0]
    · intro h0; exact (h0 (Finset.mem_range.2 (Nat.succ_pos i))).elim
  rw [heq] at hmem
  have hsum : Summable fun _ : ℕ ↦ (1 : ℝ) := by
    simpa [Real.one_rpow] using hmem.summable hpr
  exact @not_finite ℕ _ (Finite.of_summable_const zero_lt_one hsum)

end Witnesses

end SequenceSpace
