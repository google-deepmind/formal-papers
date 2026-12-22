module

public import PaperLib.Analysis.Matrix.InducedOperatorNorm
public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Analysis.Matrix.MatrixSign.PolarFactor
public import PaperLib.Optimization.Convex.NormedConvexDuality

/-!
# Dual Mixed Matrix Norms, Canonical Normalization Maps, and Frobenius Dual-Norm Pairs

This module establishes the dual-norm half of the matrix operator-norm duality toolkit under the
Frobenius inner product (`Matrix.Norms.Frobenius`):

1. **Dual mixed matrix norms & cross-norm bounds**: `Matrix.rmsNuclearNorm`
   ($\sqrt{|m|/|n|}\,\|A\|_*$), `Matrix.colRMSL1Norm`, `Matrix.rowRMSL1Norm`,
   `Matrix.colLInfL1Norm`, `Matrix.rowLInfL1Norm`, and scaling conversion inequalities
   (`rmsOpNorm ≤ |n| * maxColRMSNorm`, `rmsToLinftyOpNorm ≤ |n| * entryMaxNorm`,
   `maxRowL1Norm ≤ rmsToLinftyOpNorm`, `maxRowL1Norm ≤ √|n| * rmsToLinftyOpNorm`,
   `maxRowL1Norm ≤ |n| * entryMaxNorm`, `maxColRMSNorm ≤ l2ToRmsOpNorm`).
2. **Canonical normalization, sign selectors, and rank-one polar factor**: `Matrix.l2Normalize`,
   `Matrix.colL2Normalize`, `Matrix.rowL2Normalize`, `Matrix.entrySign`, `Matrix.colSignMax`,
   `Matrix.rowSignMax`, and `Matrix.polarFactor_vecMulVec` identifying the polar factor of an outer
   product $a b^\top$ with $(a / \|a\|_2)(b / \|b\|_2)^\top$.
3. **Frobenius dual-norm pairs**: `TauCeti.IsDualNormPair` theorems for all ten matrix norm pairs
   (`spectralNorm`/`nuclearNorm`, `rmsOpNorm`/`rmsNuclearNorm`,
   `l2ToRmsOpNorm`/`√|m| * nuclearNorm`, `entryMaxNorm`/`entryL1Norm`,
   `maxColEuclideanNorm`/`colL2L1Norm`, `maxColRMSNorm`/`√|m| * colL2L1Norm`,
   `maxRowEuclideanNorm`/`rowL2L1Norm`, `rmsToLinftyOpNorm`/`rowRMSL1Norm`,
   `maxColL1Norm`/`colLInfL1Norm`, `maxRowL1Norm`/`rowLInfL1Norm`), plus the vector
   `rmsVecNorm` / `√|n| * ‖·‖₂` pair on `EuclideanSpace ℝ n`.

## Main declarations

* `Matrix.rmsNuclearNorm`, `Matrix.colRMSL1Norm`, `Matrix.rowRMSL1Norm`, `Matrix.colLInfL1Norm`,
  `Matrix.rowLInfL1Norm`.
* `Matrix.rmsOpNorm_le_card_mul_maxColRMSNorm`,
  `Matrix.rmsToLinftyOpNorm_le_card_mul_entryMaxNorm`,
  `Matrix.maxRowL1Norm_le_rmsToLinftyOpNorm`,
  `Matrix.maxRowL1Norm_le_sqrt_card_mul_rmsToLinftyOpNorm`,
  `Matrix.maxRowL1Norm_le_card_mul_entryMaxNorm`, `Matrix.maxColRMSNorm_le_l2ToRmsOpNorm`.
* `Matrix.l2Normalize`, `Matrix.colL2Normalize`, `Matrix.rowL2Normalize`, `Matrix.entrySign`,
  `Matrix.colSignMax`, `Matrix.rowSignMax`, `Matrix.polarFactor_vecMulVec`.
* `Matrix.isDualNormPair_spectralNorm_nuclearNorm` through
  `Matrix.isDualNormPair_maxRowL1Norm_rowLInfL1Norm`,
  `Matrix.isDualNormPair_rmsVecNorm_sqrtCard_l2`.

## References

* Thomas Pethick, Wanyun Xie, Kimon Antonakopoulos, Zhenyu Zhu, Antonio Silveti-Falls, et al.,
  *Training Deep Learning Models with Norm-Constrained LMOs*, arXiv:2502.07529 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace Matrix

open PaperLib.Matrix (polarFactor polarFactor_zero
  polarFactor_eq_mul_transpose_of_real_svd_pos l2_opNorm_polarFactor_le_one)

/-! ### Private Helpers -/

section PrivateHelpers

private lemma mul_real_sign_self (t : ℝ) : t * Real.sign t = |t| := by
  obtain hn | rfl | hp := lt_trichotomy t 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn, mul_neg_one]
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, mul_one]

private lemma abs_real_sign_le_one (t : ℝ) : |Real.sign t| ≤ 1 := by
  rcases Real.sign_apply_eq t with h | h | h <;> rw [h] <;> norm_num

private lemma norm_toLp_two_sq {n : Type*} [Fintype n] (v : n → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : n, v i ^ 2 := by
  rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma norm_toLp_top_le_iff {n : Type*} [Fintype n] {v : n → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    ‖WithLp.toLp ⊤ v‖ ≤ c ↔ ∀ i : n, |v i| ≤ c := by
  rcases isEmpty_or_nonempty n with _ | _
  · simp [PiLp.norm_eq_ciSup, hc]
  · rw [PiLp.norm_eq_ciSup]; simp only [Real.norm_eq_abs]
    exact ⟨fun h i ↦ (le_ciSup (Finite.bddAbove_range _) i).trans h, fun h ↦ ciSup_le h⟩

private lemma abs_apply_le_norm_toLp_top {n : Type*} [Fintype n] (v : n → ℝ) (i : n) :
    |v i| ≤ ‖WithLp.toLp ⊤ v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp ⊤ v) i

private lemma abs_dotProduct_le_norm_toLp_two {n : Type*} [Fintype n] (u v : n → ℝ) :
    |u ⬝ᵥ v| ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using
    abs_real_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 v)

private lemma exists_colL2Norm_eq_maxColEuclideanNorm {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty n] (A : Matrix m n ℝ) : ∃ j : n, A.colL2Norm j = A.maxColEuclideanNorm := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k : n ↦ ‖WithLp.toLp 2 (fun i : m ↦ A i k)‖₊)
  refine ⟨j, ?_⟩
  rw [maxColEuclideanNorm_def, colL2Norm_def, rowL2Norm_eq_norm_toLp]
  change ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ = _
  simpa only [coe_nnNorm] using congrArg (fun x : NNReal ↦ (x : ℝ)) hj.symm

private lemma maxColEuclideanNorm_smul_real {m n : Type*} [Fintype m] [Fintype n] (c : ℝ)
    (A : Matrix m n ℝ) : (c • A).maxColEuclideanNorm = |c| * A.maxColEuclideanNorm := by
  refine le_antisymm ?_ ?_
  · rw [maxColEuclideanNorm_le_iff_colL2Norm _ (mul_nonneg (abs_nonneg c)
      (maxColEuclideanNorm_nonneg A))]
    intro j; rw [colL2Norm_smul]
    exact mul_le_mul_of_nonneg_left (colL2Norm_le_maxColEuclideanNorm A j) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      rw [← mul_le_mul_iff_right₀ (inv_pos.mpr hcpos), ← mul_assoc,
        inv_mul_cancel₀ hcpos.ne', one_mul, maxColEuclideanNorm_le_iff_colL2Norm _
          (mul_nonneg (inv_nonneg.mpr hcpos.le) (maxColEuclideanNorm_nonneg _))]
      intro j
      have hcol : A.colL2Norm j = |c⁻¹| * (c • A).colL2Norm j := by
        rw [← colL2Norm_smul, inv_smul_smul₀ hc]
      rw [hcol, abs_inv]
      exact mul_le_mul_of_nonneg_left (colL2Norm_le_maxColEuclideanNorm (c • A) j)
        (inv_nonneg.mpr hcpos.le)

private lemma maxRowEuclideanNorm_smul_real {m n : Type*} [Fintype m] [Fintype n] (c : ℝ)
    (A : Matrix m n ℝ) : (c • A).maxRowEuclideanNorm = |c| * A.maxRowEuclideanNorm := by
  rw [← maxColEuclideanNorm_transpose, transpose_smul, maxColEuclideanNorm_smul_real,
    maxColEuclideanNorm_transpose]

private lemma frobeniusBilin_transpose_right {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n m ℝ) :
    frobeniusBilin m n A Bᵀ = frobeniusBilin n m Aᵀ B := by
  rw [frobeniusBilin_apply, frobeniusBilin_apply, Finset.sum_comm]
  rfl

end PrivateHelpers

/-! ### 1. Dual Mixed Matrix Norms and Cross-Norm Scaling Bounds -/

section DualMixedNorms

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The dual RMS nuclear norm
$\|A\|_{\mathrm{RMS} \to \mathrm{RMS}}^* = \sqrt{|m|/|n|}\,\|A\|_*$ of `A : Matrix m n ℝ`. -/
noncomputable def rmsNuclearNorm [DecidableEq n] (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) * nuclearNorm A

/-- Definitional expansion of `Matrix.rmsNuclearNorm`. -/
theorem rmsNuclearNorm_def [DecidableEq n] (A : Matrix m n ℝ) :
    rmsNuclearNorm A =
      Real.sqrt ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) * nuclearNorm A := rfl

@[simp] theorem rmsNuclearNorm_nonneg [DecidableEq n] (A : Matrix m n ℝ) :
    0 ≤ rmsNuclearNorm A := mul_nonneg (Real.sqrt_nonneg _) (nuclearNorm_nonneg A)

@[simp, grind =] theorem rmsNuclearNorm_of_isEmpty_left [IsEmpty m] [DecidableEq n]
    (A : Matrix m n ℝ) : rmsNuclearNorm A = 0 := by simp [rmsNuclearNorm_def]

@[simp, grind =] theorem rmsNuclearNorm_of_isEmpty_right [IsEmpty n] [DecidableEq n]
    (A : Matrix m n ℝ) : rmsNuclearNorm A = 0 := by simp [rmsNuclearNorm_def]

@[simp, grind =] theorem rmsNuclearNorm_zero [DecidableEq n] :
    rmsNuclearNorm (0 : Matrix m n ℝ) = 0 := by simp [rmsNuclearNorm_def]

@[simp]
theorem rmsNuclearNorm_eq_zero_iff [DecidableEq n] {A : Matrix m n ℝ} :
    rmsNuclearNorm A = 0 ↔ A = 0 := by
  rcases isEmpty_or_nonempty m with _ | _
  · have hA : A = 0 := Matrix.ext fun i _ ↦ IsEmpty.elim ‹IsEmpty m› i; subst hA; simp
  · rcases isEmpty_or_nonempty n with _ | _
    · have hA : A = 0 := Matrix.ext fun _ j ↦ IsEmpty.elim ‹IsEmpty n› j; subst hA; simp
    · have hpos : 0 < Real.sqrt ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) :=
        Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr Fintype.card_pos)
          (Nat.cast_pos.mpr Fintype.card_pos))
      rw [rmsNuclearNorm_def, mul_eq_zero, or_iff_right hpos.ne', nuclearNorm_eq_zero_iff]

@[simp, grind =] theorem rmsNuclearNorm_neg [DecidableEq n] (A : Matrix m n ℝ) :
    rmsNuclearNorm (-A) = rmsNuclearNorm A := by simp [rmsNuclearNorm_def]

@[simp, grind =] theorem rmsNuclearNorm_smul [DecidableEq n] (c : ℝ) (A : Matrix m n ℝ) :
    rmsNuclearNorm (c • A) = |c| * rmsNuclearNorm A := by
  rw [rmsNuclearNorm_def, rmsNuclearNorm_def, nuclearNorm_smul]; ring

/-- Triangle inequality for `Matrix.rmsNuclearNorm`. -/
theorem rmsNuclearNorm_add_le [DecidableEq n] (A B : Matrix m n ℝ) :
    rmsNuclearNorm (A + B) ≤ rmsNuclearNorm A + rmsNuclearNorm B := by
  rw [rmsNuclearNorm_def, rmsNuclearNorm_def, rmsNuclearNorm_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (nuclearNorm_add_le A B) (Real.sqrt_nonneg _)

/-- Sum of column RMS norms $\sum_j \|A_{\cdot j}\|_{\mathrm{RMS}}$. -/
noncomputable def colRMSL1Norm (A : Matrix m n ℝ) : ℝ := ∑ j : n, A.colRMSNorm j

/-- Definitional expansion of `Matrix.colRMSL1Norm`. -/
theorem colRMSL1Norm_def (A : Matrix m n ℝ) : A.colRMSL1Norm = ∑ j : n, A.colRMSNorm j := rfl

/-- Sum of row RMS norms $\sum_i \|A_{i \cdot}\|_{\mathrm{RMS}}$. -/
noncomputable def rowRMSL1Norm (A : Matrix m n ℝ) : ℝ := ∑ i : m, A.rowRMSNorm i

/-- Definitional expansion of `Matrix.rowRMSL1Norm`. -/
theorem rowRMSL1Norm_def (A : Matrix m n ℝ) : A.rowRMSL1Norm = ∑ i : m, A.rowRMSNorm i := rfl

/-- `A.colRMSL1Norm` equals `A.colL2L1Norm / √|m|`. -/
theorem colRMSL1Norm_eq_div_sqrt (A : Matrix m n ℝ) :
    A.colRMSL1Norm = A.colL2L1Norm / Real.sqrt (Fintype.card m : ℝ) := by
  simp only [colRMSL1Norm_def, colRMSNorm_def, ← Finset.sum_div, colL2L1Norm_eq_sum_colL2Norm]

/-- `A.rowRMSL1Norm` equals `A.rowL2L1Norm / √|n|`. -/
theorem rowRMSL1Norm_eq_div_sqrt (A : Matrix m n ℝ) :
    A.rowRMSL1Norm = A.rowL2L1Norm / Real.sqrt (Fintype.card n : ℝ) := by
  simp only [rowRMSL1Norm_def, rowRMSNorm_def, ← Finset.sum_div, rowL2L1Norm_def]

@[simp, grind =] theorem colRMSL1Norm_transpose (A : Matrix m n ℝ) :
    Aᵀ.colRMSL1Norm = A.rowRMSL1Norm := by simp [colRMSL1Norm_def, rowRMSL1Norm_def]

@[simp, grind =] theorem rowRMSL1Norm_transpose (A : Matrix m n ℝ) :
    Aᵀ.rowRMSL1Norm = A.colRMSL1Norm := by simp [colRMSL1Norm_def, rowRMSL1Norm_def]

@[simp] theorem colRMSL1Norm_nonneg (A : Matrix m n ℝ) : 0 ≤ A.colRMSL1Norm :=
  Finset.sum_nonneg fun j _ ↦ A.colRMSNorm_nonneg j

@[simp] theorem rowRMSL1Norm_nonneg (A : Matrix m n ℝ) : 0 ≤ A.rowRMSL1Norm :=
  Finset.sum_nonneg fun i _ ↦ A.rowRMSNorm_nonneg i

@[simp, grind =] theorem colRMSL1Norm_zero : (0 : Matrix m n ℝ).colRMSL1Norm = 0 := by
  simp [colRMSL1Norm_def]

@[simp, grind =] theorem rowRMSL1Norm_zero : (0 : Matrix m n ℝ).rowRMSL1Norm = 0 := by
  simp [rowRMSL1Norm_def]

@[simp, grind =] theorem colRMSL1Norm_neg (A : Matrix m n ℝ) :
    (-A).colRMSL1Norm = A.colRMSL1Norm := by simp [colRMSL1Norm_def]

@[simp, grind =] theorem rowRMSL1Norm_neg (A : Matrix m n ℝ) :
    (-A).rowRMSL1Norm = A.rowRMSL1Norm := by simp [rowRMSL1Norm_def]

@[simp, grind =] theorem colRMSL1Norm_smul (c : ℝ) (A : Matrix m n ℝ) :
    (c • A).colRMSL1Norm = |c| * A.colRMSL1Norm := by simp [colRMSL1Norm_def, Finset.mul_sum]

@[simp, grind =] theorem rowRMSL1Norm_smul (c : ℝ) (A : Matrix m n ℝ) :
    (c • A).rowRMSL1Norm = |c| * A.rowRMSL1Norm := by simp [rowRMSL1Norm_def, Finset.mul_sum]

/-- Triangle inequality for `Matrix.colRMSL1Norm`. -/
theorem colRMSL1Norm_add_le (A B : Matrix m n ℝ) :
    (A + B).colRMSL1Norm ≤ A.colRMSL1Norm + B.colRMSL1Norm := by
  rw [colRMSL1Norm_def, colRMSL1Norm_def, colRMSL1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ colRMSNorm_add_le A B j

/-- Triangle inequality for `Matrix.rowRMSL1Norm`. -/
theorem rowRMSL1Norm_add_le (A B : Matrix m n ℝ) :
    (A + B).rowRMSL1Norm ≤ A.rowRMSL1Norm + B.rowRMSL1Norm := by
  rw [rowRMSL1Norm_def, rowRMSL1Norm_def, rowRMSL1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ rowRMSNorm_add_le A B i

/-- Sum of column `ℓ_∞` norms $\sum_j \|A_{\cdot j}\|_\infty$ (dual to `Matrix.maxColL1Norm`). -/
noncomputable def colLInfL1Norm (A : Matrix m n ℝ) : ℝ := ∑ j : n, ‖WithLp.toLp ⊤ (A.col j)‖

/-- Definitional expansion of `Matrix.colLInfL1Norm`. -/
theorem colLInfL1Norm_def (A : Matrix m n ℝ) :
    A.colLInfL1Norm = ∑ j : n, ‖WithLp.toLp ⊤ (A.col j)‖ := rfl

/-- Sum of row `ℓ_∞` norms $\sum_i \|A_{i \cdot}\|_\infty$ (dual to `Matrix.maxRowL1Norm`). -/
noncomputable def rowLInfL1Norm (A : Matrix m n ℝ) : ℝ := ∑ i : m, ‖WithLp.toLp ⊤ (A i)‖

/-- Definitional expansion of `Matrix.rowLInfL1Norm`. -/
theorem rowLInfL1Norm_def (A : Matrix m n ℝ) :
    A.rowLInfL1Norm = ∑ i : m, ‖WithLp.toLp ⊤ (A i)‖ := rfl

@[simp, grind =] theorem colLInfL1Norm_transpose (A : Matrix m n ℝ) :
    Aᵀ.colLInfL1Norm = A.rowLInfL1Norm := by simp [colLInfL1Norm_def, rowLInfL1Norm_def]; rfl

@[simp, grind =] theorem rowLInfL1Norm_transpose (A : Matrix m n ℝ) :
    Aᵀ.rowLInfL1Norm = A.colLInfL1Norm := by simp [colLInfL1Norm_def, rowLInfL1Norm_def]; rfl

@[simp] theorem colLInfL1Norm_nonneg (A : Matrix m n ℝ) : 0 ≤ A.colLInfL1Norm :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

@[simp] theorem rowLInfL1Norm_nonneg (A : Matrix m n ℝ) : 0 ≤ A.rowLInfL1Norm :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

@[simp, grind =] theorem colLInfL1Norm_zero : (0 : Matrix m n ℝ).colLInfL1Norm = 0 := by
  simp [colLInfL1Norm_def, show ∀ j : n, (0 : Matrix m n ℝ).col j = 0 from fun _ ↦ rfl]

@[simp, grind =] theorem rowLInfL1Norm_zero : (0 : Matrix m n ℝ).rowLInfL1Norm = 0 := by
  simp [← colLInfL1Norm_transpose]

@[simp, grind =]
theorem colLInfL1Norm_neg (A : Matrix m n ℝ) : (-A).colLInfL1Norm = A.colLInfL1Norm := by
  simp only [colLInfL1Norm_def]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [show WithLp.toLp ⊤ ((-A).col j) = -WithLp.toLp ⊤ (A.col j) from rfl, norm_neg]

@[simp, grind =]
theorem rowLInfL1Norm_neg (A : Matrix m n ℝ) : (-A).rowLInfL1Norm = A.rowLInfL1Norm := by
  rw [← colLInfL1Norm_transpose, transpose_neg, colLInfL1Norm_neg, colLInfL1Norm_transpose]

@[simp, grind =]
theorem colLInfL1Norm_smul (c : ℝ) (A : Matrix m n ℝ) :
    (c • A).colLInfL1Norm = |c| * A.colLInfL1Norm := by
  simp only [colLInfL1Norm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [show WithLp.toLp ⊤ ((c • A).col j) = c • WithLp.toLp ⊤ (A.col j) from rfl,
      norm_smul, Real.norm_eq_abs]

@[simp, grind =]
theorem rowLInfL1Norm_smul (c : ℝ) (A : Matrix m n ℝ) :
    (c • A).rowLInfL1Norm = |c| * A.rowLInfL1Norm := by
  rw [← colLInfL1Norm_transpose, transpose_smul, colLInfL1Norm_smul, colLInfL1Norm_transpose]

/-- Triangle inequality for `Matrix.colLInfL1Norm`. -/
theorem colLInfL1Norm_add_le (A B : Matrix m n ℝ) :
    (A + B).colLInfL1Norm ≤ A.colLInfL1Norm + B.colLInfL1Norm := by
  rw [colLInfL1Norm_def, colLInfL1Norm_def, colLInfL1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ norm_add_le (WithLp.toLp ⊤ (A.col j))
    (WithLp.toLp ⊤ (B.col j))

/-- Triangle inequality for `Matrix.rowLInfL1Norm`. -/
theorem rowLInfL1Norm_add_le (A B : Matrix m n ℝ) :
    (A + B).rowLInfL1Norm ≤ A.rowLInfL1Norm + B.rowLInfL1Norm := by
  rw [← colLInfL1Norm_transpose, transpose_add]
  exact (colLInfL1Norm_add_le Aᵀ Bᵀ).trans_eq (by
    rw [colLInfL1Norm_transpose, colLInfL1Norm_transpose])

/-! #### Cross-Norm Operator Conversion Bounds -/

private lemma bddAbove_l1_to_rms (A : Matrix m n ℝ) :
    BddAbove {t : ℝ | ∃ x : n → ℝ, ‖WithLp.toLp 1 x‖ ≤ 1 ∧ t = rmsVecNorm (A *ᵥ x)} := by
  classical
  refine ⟨spectralNorm A / Real.sqrt (Fintype.card m : ℝ), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [rmsVecNorm_def]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have hlin : ‖WithLp.toLp 2 (A *ᵥ x)‖ = ‖A.toEuclideanLin (WithLp.toLp 2 x)‖ := rfl
  rw [hlin]
  calc ‖A.toEuclideanLin (WithLp.toLp 2 x)‖
      ≤ spectralNorm A * ‖WithLp.toLp 2 x‖ := norm_toEuclideanLin_le_spectralNorm A _
    _ ≤ spectralNorm A * ‖WithLp.toLp 1 x‖ :=
        mul_le_mul_of_nonneg_left (l2_le_l1 x) (spectralNorm_nonneg A)
    _ ≤ spectralNorm A := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (spectralNorm_nonneg A)

private lemma bddAbove_l1_to_linfty (A : Matrix m n ℝ) :
    BddAbove {t : ℝ | ∃ x : n → ℝ, ‖WithLp.toLp 1 x‖ ≤ 1 ∧ t = ‖WithLp.toLp ⊤ (A *ᵥ x)‖} := by
  classical
  refine ⟨spectralNorm A, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  calc ‖WithLp.toLp ⊤ (A *ᵥ x)‖ ≤ ‖WithLp.toLp 2 (A *ᵥ x)‖ := linfty_le_l2 _
    _ = ‖A.toEuclideanLin (WithLp.toLp 2 x)‖ := rfl
    _ ≤ spectralNorm A * ‖WithLp.toLp 2 x‖ := norm_toEuclideanLin_le_spectralNorm A _
    _ ≤ spectralNorm A * ‖WithLp.toLp 1 x‖ :=
        mul_le_mul_of_nonneg_left (l2_le_l1 x) (spectralNorm_nonneg A)
    _ ≤ spectralNorm A := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (spectralNorm_nonneg A)

private lemma bddAbove_rms_to_linfty (A : Matrix m n ℝ) :
    BddAbove {t : ℝ | ∃ x : n → ℝ, rmsVecNorm x ≤ 1 ∧ t = ‖WithLp.toLp ⊤ (A *ᵥ x)‖} := by
  classical
  refine ⟨spectralNorm A * Real.sqrt (Fintype.card n : ℝ), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  calc ‖WithLp.toLp ⊤ (A *ᵥ x)‖ ≤ ‖WithLp.toLp 2 (A *ᵥ x)‖ := linfty_le_l2 _
    _ = ‖A.toEuclideanLin (WithLp.toLp 2 x)‖ := rfl
    _ ≤ spectralNorm A * ‖WithLp.toLp 2 x‖ := norm_toEuclideanLin_le_spectralNorm A _
    _ = spectralNorm A * (Real.sqrt (Fintype.card n : ℝ) * rmsVecNorm x) := by
        rw [norm_toLp_two_eq_sqrt_card_mul_rmsVecNorm]
    _ ≤ spectralNorm A * Real.sqrt (Fintype.card n : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (spectralNorm_nonneg A)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)

/-- `‖A‖_{RMS → RMS} ≤ |n| * ‖A‖_{1 → RMS}` (`rmsOpNorm A ≤ |n| * A.maxColRMSNorm`). -/
theorem rmsOpNorm_le_card_mul_maxColRMSNorm [DecidableEq n] (A : Matrix m n ℝ) :
    rmsOpNorm A ≤ (Fintype.card n : ℝ) * A.maxColRMSNorm := by
  rw [← inducedMatOpNorm_rms_rms A, ← inducedMatOpNorm_l1_rms A]
  refine inducedMatOpNorm_le_mul_of_input_le (by simp) (Nat.cast_nonneg _)
    l1_le_card_mul_rmsVecNorm (fun _ ↦ norm_nonneg _)
    (fun c x ↦ by
      rw [show WithLp.toLp 1 (c • x) = c • WithLp.toLp 1 x from rfl, norm_smul, Real.norm_eq_abs])
    (fun c y ↦ rmsVecNorm_smul c y) A (bddAbove_l1_to_rms A) fun x hx ↦ by
      have hx0 : x = 0 := funext fun j ↦
        congrArg (fun w : WithLp 1 (n → ℝ) ↦ w.ofLp j) (norm_eq_zero.mp hx)
      subst hx0; simp

/-- `‖A‖_{RMS → ∞} ≤ |n| * ‖A‖_{1 → ∞}` (`A.rmsToLinftyOpNorm ≤ |n| * A.entryMaxNorm`). -/
theorem rmsToLinftyOpNorm_le_card_mul_entryMaxNorm (A : Matrix m n ℝ) :
    A.rmsToLinftyOpNorm ≤ (Fintype.card n : ℝ) * A.entryMaxNorm := by
  classical
  rw [← inducedMatOpNorm_rms_linfty A, ← inducedMatOpNorm_l1_linfty A]
  refine inducedMatOpNorm_le_mul_of_input_le (by simp) (Nat.cast_nonneg _)
    l1_le_card_mul_rmsVecNorm (fun _ ↦ norm_nonneg _)
    (fun c x ↦ by
      rw [show WithLp.toLp 1 (c • x) = c • WithLp.toLp 1 x from rfl, norm_smul, Real.norm_eq_abs])
    (fun c y ↦ by
      rw [show WithLp.toLp ⊤ (c • y) = c • WithLp.toLp ⊤ y from rfl, norm_smul, Real.norm_eq_abs])
    A (bddAbove_l1_to_linfty A) fun x hx ↦ by
      have hx0 : x = 0 := funext fun j ↦
        congrArg (fun w : WithLp 1 (n → ℝ) ↦ w.ofLp j) (norm_eq_zero.mp hx)
      subst hx0; simp

/-- `‖A‖_{∞ → ∞} ≤ ‖A‖_{RMS → ∞}` (`maxRowL1Norm A ≤ A.rmsToLinftyOpNorm`). -/
theorem maxRowL1Norm_le_rmsToLinftyOpNorm (A : Matrix m n ℝ) :
    maxRowL1Norm A ≤ A.rmsToLinftyOpNorm := by
  rw [maxRowL1Norm_le_iff]
  refine ⟨rmsToLinftyOpNorm_nonneg A, fun i ↦ ?_⟩
  rw [rowL1Norm_def, rmsToLinftyOpNorm_def]
  have hl1 : ∑ j : n, ‖A i j‖ = ‖WithLp.toLp 1 (A i)‖ :=
    (PiLp.norm_eq_of_L1 (WithLp.toLp 1 (A i))).symm
  rw [hl1]
  calc ‖WithLp.toLp 1 (A i)‖
      ≤ Real.sqrt (Fintype.card n : ℝ) * ‖WithLp.toLp 2 (A i)‖ := l1_le_sqrt_card_mul_l2 _
    _ = Real.sqrt (Fintype.card n : ℝ) * A.rowL2Norm i := by rw [rowL2Norm_eq_norm_toLp]
    _ ≤ Real.sqrt (Fintype.card n : ℝ) * A.maxRowEuclideanNorm :=
        mul_le_mul_of_nonneg_left (rowL2Norm_le_maxRowEuclideanNorm A i) (Real.sqrt_nonneg _)

/-- `‖A‖_{∞ → ∞} ≤ √|n| * ‖A‖_{RMS → ∞}` (`maxRowL1Norm A ≤ √|n| * A.rmsToLinftyOpNorm`). -/
theorem maxRowL1Norm_le_sqrt_card_mul_rmsToLinftyOpNorm (A : Matrix m n ℝ) :
    maxRowL1Norm A ≤ Real.sqrt (Fintype.card n : ℝ) * A.rmsToLinftyOpNorm := by
  rcases isEmpty_or_nonempty n with _ | _
  · have hA0 : A = 0 := Matrix.ext fun _ j ↦ IsEmpty.elim ‹IsEmpty n› j
    subst hA0; simp
  · have h1 : 1 ≤ Real.sqrt (Fintype.card n : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
    exact (maxRowL1Norm_le_rmsToLinftyOpNorm A).trans
      (le_mul_of_one_le_left (rmsToLinftyOpNorm_nonneg A) h1)

/-- `‖A‖_{∞ → ∞} ≤ |n| * ‖A‖_{1 → ∞}` (`maxRowL1Norm A ≤ |n| * A.entryMaxNorm`). -/
theorem maxRowL1Norm_le_card_mul_entryMaxNorm (A : Matrix m n ℝ) :
    maxRowL1Norm A ≤ (Fintype.card n : ℝ) * A.entryMaxNorm := by
  rw [maxRowL1Norm_le_iff]
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (entryMaxNorm_nonneg A), fun i ↦ ?_⟩
  rw [rowL1Norm_def]
  calc ∑ j : n, ‖A i j‖ ≤ ∑ _j : n, A.entryMaxNorm :=
        Finset.sum_le_sum fun j _ ↦ by
          simpa only [Real.norm_eq_abs] using abs_entry_le_entryMaxNorm A i j
    _ = (Fintype.card n : ℝ) * A.entryMaxNorm := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- `‖A‖_{1 → RMS} ≤ ‖A‖_{2 → RMS}` (`A.maxColRMSNorm ≤ A.l2ToRmsOpNorm`). -/
theorem maxColRMSNorm_le_l2ToRmsOpNorm [DecidableEq n] (A : Matrix m n ℝ) :
    A.maxColRMSNorm ≤ A.l2ToRmsOpNorm := by
  classical
  rw [maxColRMSNorm_def, l2ToRmsOpNorm_def]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [maxColEuclideanNorm_le_iff_colL2Norm _ (spectralNorm_nonneg A)]
  intro j
  let ej : EuclideanSpace ℝ n := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have hej : ‖ej‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ k : n, ‖(ej.ofLp k : ℝ)‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [ej]
      · intro k _ hk; simp [ej, Pi.single_eq_of_ne hk]
      · intro hj0; exact absurd (Finset.mem_univ j) hj0
    rw [hsum, Real.sqrt_one]
  have hcol : ‖A.toEuclideanLin ej‖ = A.colL2Norm j := by
    rw [colL2Norm_eq_sqrt_sum, EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp [ej, toLpLin_apply, mulVec_single, Real.norm_eq_abs, sq_abs]
  simpa only [hej, mul_one, hcol] using norm_toEuclideanLin_le_spectralNorm A ej

end DualMixedNorms

/-! ### 2. Canonical Normalization, Sign Maps, and Rank-One Polar Factor -/

section NormalizationAndSignMaps

variable {m n : Type*}

/-- Euclidean $\ell_2$ vector normalization $v \mapsto v / \|v\|_2$ on `n → ℝ` (sending `0 ↦ 0`). -/
noncomputable def l2Normalize [Fintype n] (v : n → ℝ) : n → ℝ :=
  (‖WithLp.toLp 2 v‖)⁻¹ • v

theorem l2Normalize_def [Fintype n] (v : n → ℝ) :
    l2Normalize v = (‖WithLp.toLp 2 v‖)⁻¹ • v := rfl

@[simp, grind =] theorem l2Normalize_apply [Fintype n] (v : n → ℝ) (i : n) :
    l2Normalize v i = v i / ‖WithLp.toLp 2 v‖ := by
  rw [l2Normalize_def, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

@[simp, grind =] theorem l2Normalize_zero [Fintype n] : l2Normalize (0 : n → ℝ) = 0 := by
  simp [l2Normalize_def]

@[simp, grind =] theorem l2Normalize_neg [Fintype n] (v : n → ℝ) :
    l2Normalize (-v) = -l2Normalize v := by
  rw [l2Normalize_def, l2Normalize_def, show WithLp.toLp 2 (-v) = -WithLp.toLp 2 v from rfl,
    norm_neg, smul_neg]

/-- Euclidean $\ell_2$ norm of `Matrix.l2Normalize v` is at most `1`. -/
theorem norm_toLp_two_l2Normalize_le_one [Fintype n] (v : n → ℝ) :
    ‖WithLp.toLp 2 (l2Normalize v)‖ ≤ 1 := by
  rw [l2Normalize_def, show WithLp.toLp 2 ((‖WithLp.toLp 2 v‖)⁻¹ • v) =
    (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v from rfl, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  by_cases hv : ‖WithLp.toLp 2 v‖ = 0
  · simp [hv]
  · rw [inv_mul_cancel₀ hv]

/-- Euclidean $\ell_2$ norm of `Matrix.l2Normalize v` equals `1` when `v ≠ 0`. -/
theorem norm_toLp_two_l2Normalize_eq_one [Fintype n] {v : n → ℝ} (hv : v ≠ 0) :
    ‖WithLp.toLp 2 (l2Normalize v)‖ = 1 := by
  have hne : ‖WithLp.toLp 2 v‖ ≠ 0 := fun h0 ↦ hv <| funext fun i ↦
    congrArg (fun w : WithLp 2 (n → ℝ) ↦ w.ofLp i) (norm_eq_zero.mp h0)
  rw [l2Normalize_def, show WithLp.toLp 2 ((‖WithLp.toLp 2 v‖)⁻¹ • v) =
    (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v from rfl, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hne]

/-- Dot product of `v` with `Matrix.l2Normalize v` equals the $\ell_2$ norm of `v`. -/
theorem dotProduct_l2Normalize [Fintype n] (v : n → ℝ) :
    v ⬝ᵥ l2Normalize v = ‖WithLp.toLp 2 v‖ := by
  have hvv : v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [norm_toLp_two_sq]; exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  rw [l2Normalize_def, dotProduct_smul, smul_eq_mul, hvv]
  by_cases hv : ‖WithLp.toLp 2 v‖ = 0
  · simp [hv]
  · rw [sq, mul_left_comm, inv_mul_cancel₀ hv, mul_one]

/-- Columnwise $\ell_2$ normalization $(A_{ij} / \|A_{\cdot j}\|_2)$ (zero on zero columns). -/
noncomputable def colL2Normalize [Fintype m] (A : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ A i j / A.colL2Norm j

theorem colL2Normalize_def [Fintype m] (A : Matrix m n ℝ) :
    A.colL2Normalize = Matrix.of fun i j ↦ A i j / A.colL2Norm j := rfl

@[simp, grind =] theorem colL2Normalize_apply [Fintype m] (A : Matrix m n ℝ) (i : m) (j : n) :
    A.colL2Normalize i j = A i j / A.colL2Norm j := rfl

@[simp, grind =] theorem colL2Normalize_zero [Fintype m] :
    (0 : Matrix m n ℝ).colL2Normalize = 0 := by ext i j; simp

@[simp, grind =] theorem colL2Normalize_neg [Fintype m] (A : Matrix m n ℝ) :
    (-A).colL2Normalize = -A.colL2Normalize := by ext i j; simp [neg_div]

/-- Each column of `A.colL2Normalize` has Euclidean norm at most `1`. -/
theorem colL2Norm_colL2Normalize_le_one [Fintype m] (A : Matrix m n ℝ) (j : n) :
    A.colL2Normalize.colL2Norm j ≤ 1 := by
  rw [colL2Norm_eq_sqrt_sum]
  by_cases hj : A.colL2Norm j = 0
  · simp [hj]
  · have hsum : ∑ i : m, A.colL2Normalize i j ^ 2 =
        (∑ i : m, A i j ^ 2) / A.colL2Norm j ^ 2 := by
      simp only [colL2Normalize_apply, div_pow, ← Finset.sum_div]
    rw [hsum, ← A.colL2Norm_sq j, div_self (pow_ne_zero 2 hj), Real.sqrt_one]

/-- Each nonzero column of `A` has unit Euclidean norm in `A.colL2Normalize`. -/
theorem colL2Norm_colL2Normalize_eq_one [Fintype m] {A : Matrix m n ℝ} {j : n}
    (hj : A.col j ≠ 0) : A.colL2Normalize.colL2Norm j = 1 := by
  have hjne : A.colL2Norm j ≠ 0 := by simpa [colL2Norm_eq_zero_iff] using hj
  rw [colL2Norm_eq_sqrt_sum]
  have hsum : ∑ i : m, A.colL2Normalize i j ^ 2 =
      (∑ i : m, A i j ^ 2) / A.colL2Norm j ^ 2 := by
    simp only [colL2Normalize_apply, div_pow, ← Finset.sum_div]
  rw [hsum, ← A.colL2Norm_sq j, div_self (pow_ne_zero 2 hjne), Real.sqrt_one]

/-- Maximum column Euclidean norm of `A.colL2Normalize` is at most `1`. -/
theorem maxColEuclideanNorm_colL2Normalize_le_one [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    A.colL2Normalize.maxColEuclideanNorm ≤ 1 :=
  (maxColEuclideanNorm_le_iff_colL2Norm _ zero_le_one).mpr (colL2Norm_colL2Normalize_le_one A)

/-- Maximum column RMS norm of `√|m| • A.colL2Normalize` is at most `1`. -/
theorem maxColRMSNorm_sqrtCard_smul_colL2Normalize_le_one [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    (Real.sqrt (Fintype.card m : ℝ) • A.colL2Normalize).maxColRMSNorm ≤ 1 := by
  rcases isEmpty_or_nonempty m with _ | _
  · have h0 : (Real.sqrt (Fintype.card m : ℝ) • A.colL2Normalize) = 0 := by simp
    rw [h0, maxColRMSNorm_zero]; exact zero_le_one
  · have hpos : 0 < Real.sqrt (Fintype.card m : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    rw [maxColRMSNorm_smul, abs_of_nonneg hpos.le, maxColRMSNorm_def, mul_div_cancel₀ _ hpos.ne']
    exact maxColEuclideanNorm_colL2Normalize_le_one A

/-- Frobenius pairing of `A` with `A.colL2Normalize` equals `A.colL2L1Norm`. -/
theorem frobeniusBilin_colL2Normalize [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusBilin m n A A.colL2Normalize = A.colL2L1Norm := by
  rw [frobeniusBilin_apply, Finset.sum_comm, colL2L1Norm_eq_sum_colL2Norm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : A.colL2Norm j = 0
  · have hcol0 : A.col j = 0 := (colL2Norm_eq_zero_iff A j).mp hj
    simp [hj, show ∀ i, A i j = 0 from fun i ↦ congr_fun hcol0 i]
  · have hsum : ∑ i : m, A i j * (A i j / A.colL2Norm j) =
        A.colL2Norm j ^ 2 / A.colL2Norm j := by
      calc ∑ i : m, A i j * (A i j / A.colL2Norm j)
          = (∑ i : m, A i j ^ 2) / A.colL2Norm j := by
            simp only [← mul_div_assoc, ← sq, ← Finset.sum_div]
        _ = A.colL2Norm j ^ 2 / A.colL2Norm j := by rw [A.colL2Norm_sq j]
    rw [show ∑ i : m, A i j * A.colL2Normalize i j =
      ∑ i : m, A i j * (A i j / A.colL2Norm j) from rfl, hsum, sq, mul_div_cancel_right₀ _ hj]

/-- Rowwise $\ell_2$ normalization $(A_{ij} / \|A_{i\cdot}\|_2)$ (zero on zero rows). -/
noncomputable def rowL2Normalize [Fintype n] (A : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ A i j / A.rowL2Norm i

theorem rowL2Normalize_def [Fintype n] (A : Matrix m n ℝ) :
    A.rowL2Normalize = Matrix.of fun i j ↦ A i j / A.rowL2Norm i := rfl

@[simp, grind =] theorem rowL2Normalize_apply [Fintype n] (A : Matrix m n ℝ) (i : m) (j : n) :
    A.rowL2Normalize i j = A i j / A.rowL2Norm i := rfl

/-- `A.rowL2Normalize` equals `(Aᵀ.colL2Normalize)ᵀ`. -/
theorem rowL2Normalize_eq_transpose_colL2Normalize [Fintype n] (A : Matrix m n ℝ) :
    A.rowL2Normalize = (Aᵀ.colL2Normalize)ᵀ := by
  ext i j; simp [rowL2Normalize_apply, colL2Normalize_apply]

@[simp, grind =] theorem rowL2Normalize_zero [Fintype n] :
    (0 : Matrix m n ℝ).rowL2Normalize = 0 := by ext i j; simp

@[simp, grind =] theorem rowL2Normalize_neg [Fintype n] (A : Matrix m n ℝ) :
    (-A).rowL2Normalize = -A.rowL2Normalize := by ext i j; simp [neg_div]

/-- Each row of `A.rowL2Normalize` has Euclidean norm at most `1`. -/
theorem rowL2Norm_rowL2Normalize_le_one [Fintype n] (A : Matrix m n ℝ) (i : m) :
    A.rowL2Normalize.rowL2Norm i ≤ 1 := by
  rw [rowL2Normalize_eq_transpose_colL2Normalize, rowL2Norm_transpose]
  exact colL2Norm_colL2Normalize_le_one Aᵀ i

/-- Maximum row Euclidean norm of `A.rowL2Normalize` is at most `1`. -/
theorem maxRowEuclideanNorm_rowL2Normalize_le_one [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    A.rowL2Normalize.maxRowEuclideanNorm ≤ 1 :=
  (maxRowEuclideanNorm_le_iff_rowL2Norm _ zero_le_one).mpr (rowL2Norm_rowL2Normalize_le_one A)

/-- `rmsToLinftyOpNorm` of `(√|n|)⁻¹ • A.rowL2Normalize` is at most `1`. -/
theorem rmsToLinftyOpNorm_div_sqrtCard_smul_rowL2Normalize_le_one [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ((Real.sqrt (Fintype.card n : ℝ))⁻¹ • A.rowL2Normalize).rmsToLinftyOpNorm ≤ 1 := by
  rcases isEmpty_or_nonempty n with _ | _
  · have h0 : ((Real.sqrt (Fintype.card n : ℝ))⁻¹ • A.rowL2Normalize) = 0 := by simp
    rw [h0, rmsToLinftyOpNorm_zero]; exact zero_le_one
  · have hpos : 0 < Real.sqrt (Fintype.card n : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    rw [rmsToLinftyOpNorm_smul, abs_of_nonneg (inv_nonneg.mpr hpos.le), rmsToLinftyOpNorm_def,
      ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    exact maxRowEuclideanNorm_rowL2Normalize_le_one A

/-- Frobenius pairing of `A` with `A.rowL2Normalize` equals `A.rowL2L1Norm`. -/
theorem frobeniusBilin_rowL2Normalize [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusBilin m n A A.rowL2Normalize = A.rowL2L1Norm := by
  rw [rowL2Normalize_eq_transpose_colL2Normalize, frobeniusBilin_transpose_right,
    frobeniusBilin_colL2Normalize, colL2L1Norm_transpose]

/-- Entrywise sign matrix $(\mathrm{sign}(A_{ij}))$ via `Real.sign` (`0 ↦ 0`). -/
noncomputable def entrySign (A : Matrix m n ℝ) : Matrix m n ℝ := A.map Real.sign

theorem entrySign_def (A : Matrix m n ℝ) : A.entrySign = A.map Real.sign := rfl

@[simp, grind =] theorem entrySign_apply (A : Matrix m n ℝ) (i : m) (j : n) :
    A.entrySign i j = Real.sign (A i j) := rfl

@[simp, grind =] theorem entrySign_zero : (0 : Matrix m n ℝ).entrySign = 0 := by ext i j; simp

@[simp, grind =] theorem entrySign_neg (A : Matrix m n ℝ) : (-A).entrySign = -A.entrySign := by
  ext i j; simp [Real.sign_neg]

@[simp, grind =] theorem entrySign_transpose (A : Matrix m n ℝ) : Aᵀ.entrySign = A.entrySignᵀ := by
  ext i j; simp

/-- Maximum entry absolute value of `A.entrySign` is at most `1`. -/
theorem entryMaxNorm_entrySign_le_one [Finite m] [Finite n] (A : Matrix m n ℝ) :
    A.entrySign.entryMaxNorm ≤ 1 := by
  rw [entryMaxNorm_le_iff]; exact ⟨zero_le_one, fun i j ↦ abs_real_sign_le_one (A i j)⟩

/-- Frobenius pairing of `A` with `A.entrySign` equals `A.entryL1Norm`. -/
theorem frobeniusBilin_entrySign [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusBilin m n A A.entrySign = A.entryL1Norm := by
  rw [frobeniusBilin_apply, entryL1Norm_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_real_sign_self (A i j)

/-- Columnwise $\ell_\infty$-argmax sign selector: in each column `j`, selects a row maximizing
$|A_{ij}|$ and assigns `Real.sign (A i j)` there (`0` elsewhere). -/
noncomputable def colSignMax [Fintype m] (A : Matrix m n ℝ) : Matrix m n ℝ := by
  classical
  exact if hm : Nonempty m then
    Matrix.of fun i j ↦
      let i₀ := (Finset.univ.exists_max_image (fun r : m ↦ |A r j|)
        (Finset.univ_nonempty_iff.mpr hm)).choose
      if i = i₀ then Real.sign (A i j) else 0
  else 0

theorem colSignMax_def [Fintype m] (A : Matrix m n ℝ) :
    A.colSignMax = by
      classical
      exact if hm : Nonempty m then
        Matrix.of fun i j ↦
          let i₀ := (Finset.univ.exists_max_image (fun r : m ↦ |A r j|)
            (Finset.univ_nonempty_iff.mpr hm)).choose
          if i = i₀ then Real.sign (A i j) else 0
      else 0 := rfl

/-- Rowwise $\ell_\infty$-argmax sign selector `((Aᵀ).colSignMax)ᵀ`. -/
noncomputable def rowSignMax [Fintype n] (A : Matrix m n ℝ) : Matrix m n ℝ := (Aᵀ.colSignMax)ᵀ

theorem rowSignMax_def [Fintype n] (A : Matrix m n ℝ) : A.rowSignMax = (Aᵀ.colSignMax)ᵀ := rfl

@[simp, grind =] theorem colSignMax_transpose [Fintype m] (A : Matrix m n ℝ) :
    Aᵀ.rowSignMax = A.colSignMaxᵀ := by rw [rowSignMax_def, transpose_transpose]

@[simp, grind =] theorem rowSignMax_transpose [Fintype n] (A : Matrix m n ℝ) :
    Aᵀ.colSignMax = A.rowSignMaxᵀ := by rw [rowSignMax_def, transpose_transpose]

/-- Maximum column $\ell_1$ norm of `A.colSignMax` is at most `1`. -/
theorem maxColL1Norm_colSignMax_le_one [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    maxColL1Norm A.colSignMax ≤ 1 := by
  classical
  rw [maxColL1Norm_le_iff]
  refine ⟨zero_le_one, fun j ↦ ?_⟩
  rw [colL1Norm_def, colSignMax_def]
  split_ifs with hm
  · let i₀ := (Finset.univ.exists_max_image (fun r : m ↦ |A r j|)
      (Finset.univ_nonempty_iff.mpr hm)).choose
    have hsum : ∑ i : m, ‖(if i = i₀ then Real.sign (A i j) else 0)‖ =
        |Real.sign (A i₀ j)| := by
      rw [Finset.sum_eq_single i₀]
      · simp [Real.norm_eq_abs]
      · intro i _ hi; simp [hi]
      · intro hi0; exact absurd (Finset.mem_univ i₀) hi0
    simpa only [Matrix.of_apply] using hsum.le.trans (abs_real_sign_le_one _)
  · simp

/-- Maximum row $\ell_1$ norm of `A.rowSignMax` is at most `1`. -/
theorem maxRowL1Norm_rowSignMax_le_one [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    maxRowL1Norm A.rowSignMax ≤ 1 := by
  rw [rowSignMax_def, maxRowL1Norm_transpose]
  exact maxColL1Norm_colSignMax_le_one Aᵀ

/-- Frobenius pairing of `A` with `A.colSignMax` equals `A.colLInfL1Norm`. -/
theorem frobeniusBilin_colSignMax [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusBilin m n A A.colSignMax = A.colLInfL1Norm := by
  classical
  rw [frobeniusBilin_apply, Finset.sum_comm, colLInfL1Norm_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [colSignMax_def]
  split_ifs with hm
  · let hspec := (Finset.univ.exists_max_image (fun r : m ↦ |A r j|)
      (Finset.univ_nonempty_iff.mpr hm)).choose_spec
    let i₀ := (Finset.univ.exists_max_image (fun r : m ↦ |A r j|)
      (Finset.univ_nonempty_iff.mpr hm)).choose
    have hsum : ∑ i : m, A i j * (if i = i₀ then Real.sign (A i j) else 0) = |A i₀ j| := by
      rw [Finset.sum_eq_single i₀]
      · simp [mul_real_sign_self]
      · intro i _ hi; simp [hi]
      · intro hi0; exact absurd (Finset.mem_univ i₀) hi0
    have htop : ‖WithLp.toLp ⊤ (A.col j)‖ = |A i₀ j| := by
      refine le_antisymm ?_
        (by simpa only [col_apply] using abs_apply_le_norm_toLp_top (A.col j) i₀)
      rw [norm_toLp_top_le_iff (abs_nonneg _)]
      exact fun i ↦ hspec.2 i (Finset.mem_univ i)
    simpa only [Matrix.of_apply] using hsum.trans htop.symm
  · have hm_empty : IsEmpty m := not_nonempty_iff.mp hm
    simp [PiLp.norm_eq_ciSup]

/-- Frobenius pairing of `A` with `A.rowSignMax` equals `A.rowLInfL1Norm`. -/
theorem frobeniusBilin_rowSignMax [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusBilin m n A A.rowSignMax = A.rowLInfL1Norm := by
  rw [rowSignMax_def, frobeniusBilin_transpose_right, frobeniusBilin_colSignMax,
    colLInfL1Norm_transpose]

/-- **Polar factor of a rank-one outer product**:
`polarFactor (Matrix.vecMulVec a b) = Matrix.vecMulVec (l2Normalize a) (l2Normalize b)`. -/
theorem polarFactor_vecMulVec [Fintype m] [Fintype n] [DecidableEq n] (a : m → ℝ) (b : n → ℝ) :
    polarFactor (Matrix.vecMulVec a b) = Matrix.vecMulVec (l2Normalize a) (l2Normalize b) := by
  by_cases ha : a = 0
  · subst ha
    have h0 : Matrix.vecMulVec (0 : m → ℝ) b = 0 := by ext i j; simp [vecMulVec_apply]
    rw [h0, polarFactor_zero]; ext i j; simp [vecMulVec_apply]
  · by_cases hb : b = 0
    · subst hb
      have h0 : Matrix.vecMulVec a (0 : n → ℝ) = 0 := by ext i j; simp [vecMulVec_apply]
      rw [h0, polarFactor_zero]; ext i j; simp [vecMulVec_apply]
    · have ha_ne : ‖WithLp.toLp 2 a‖ ≠ 0 := fun h0 ↦ ha <| funext fun i ↦
        congrArg (fun w : WithLp 2 (m → ℝ) ↦ w.ofLp i) (norm_eq_zero.mp h0)
      have hb_ne : ‖WithLp.toLp 2 b‖ ≠ 0 := fun h0 ↦ hb <| funext fun j ↦
        congrArg (fun w : WithLp 2 (n → ℝ) ↦ w.ofLp j) (norm_eq_zero.mp h0)
      let U : Matrix m Unit ℝ := Matrix.of fun i _ ↦ l2Normalize a i
      let V : Matrix n Unit ℝ := Matrix.of fun j _ ↦ l2Normalize b j
      let σ : Unit → ℝ := fun _ ↦ ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖
      have hU : Uᵀ * U = 1 := by
        ext ⟨⟩ ⟨⟩
        simp only [U, Matrix.mul_apply, transpose_apply, of_apply, one_apply_eq]
        calc ∑ i : m, l2Normalize a i * l2Normalize a i
            = ∑ i : m, l2Normalize a i ^ 2 := Finset.sum_congr rfl fun i _ ↦ (sq _).symm
          _ = ‖WithLp.toLp 2 (l2Normalize a)‖ ^ 2 := (norm_toLp_two_sq _).symm
          _ = 1 := by rw [norm_toLp_two_l2Normalize_eq_one ha, one_pow]
      have hV : Vᵀ * V = 1 := by
        ext ⟨⟩ ⟨⟩
        simp only [V, Matrix.mul_apply, transpose_apply, of_apply, one_apply_eq]
        calc ∑ j : n, l2Normalize b j * l2Normalize b j
            = ∑ j : n, l2Normalize b j ^ 2 := Finset.sum_congr rfl fun j _ ↦ (sq _).symm
          _ = ‖WithLp.toLp 2 (l2Normalize b)‖ ^ 2 := (norm_toLp_two_sq _).symm
          _ = 1 := by rw [norm_toLp_two_l2Normalize_eq_one hb, one_pow]
      have hσ : ∀ k : Unit, 0 < σ k := fun _ ↦
        mul_pos (lt_of_le_of_ne (norm_nonneg _) ha_ne.symm)
          (lt_of_le_of_ne (norm_nonneg _) hb_ne.symm)
      have hsvd : Matrix.vecMulVec a b = U * Matrix.diagonal σ * Vᵀ := by
        ext i j
        simp only [U, V, σ, vecMulVec_apply, Matrix.mul_apply, diagonal_apply_eq, transpose_apply,
          of_apply, Fintype.sum_unique, l2Normalize_apply]
        field_simp [ha_ne, hb_ne]
      rw [polarFactor_eq_mul_transpose_of_real_svd_pos hU hV hσ hsvd]
      ext i j
      simp [U, V, Matrix.mul_apply, vecMulVec_apply]

end NormalizationAndSignMaps

/-! ### 3. Frobenius Dual-Norm Pairs (`TauCeti.IsDualNormPair`) -/

section FrobeniusDualNormPairs

open scoped Matrix.Norms.Frobenius

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma isDualNormPair_of_smul_bridge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (smul' : ℝ → E → E)
    (hinner_smul : ∀ (c : ℝ) (x y : E), ⟪smul' c x, y⟫_ℝ = c * ⟪x, y⟫_ℝ)
    {p q : E → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp_smul : ∀ (c : ℝ) (x : E), p (smul' c x) = |c| * p x)
    (hq_smul : ∀ (c : ℝ) (x : E), q (smul' c x) = |c| * q x)
    (hinner : ∀ x y : E, ⟪x, y⟫_ℝ ≤ p x * q y)
    (hatt_p : ∀ x : E, ∃ y : E, q y ≤ 1 ∧ ⟪x, y⟫_ℝ = p x)
    (hatt_q : ∀ y : E, ∃ x : E, p x ≤ 1 ∧ ⟪y, x⟫_ℝ = q y) :
    TauCeti.IsDualNormPair p q := by
  have hsmul_eq : ∀ (c : ℝ) (x : E), c • x = smul' c x := fun c x ↦
    ext_inner_right ℝ fun y ↦ by rw [inner_smul_left, RCLike.conj_to_real, hinner_smul]
  exact TauCeti.IsDualNormPair.of_exists_dual_eq hp0 hq0
    (fun c x ↦ by rw [hsmul_eq, hp_smul])
    (fun c x ↦ by rw [hsmul_eq, hq_smul])
    hinner hatt_p fun v ↦ let ⟨x, hx, h⟩ := hatt_q v; ⟨x, hx, by rw [real_inner_comm]; exact h⟩

/-- The real Frobenius inner product `⟪A, B⟫_ℝ` equals `frobeniusBilin m n A B`. -/
theorem matInner_eq_frobeniusBilin (A B : Matrix m n ℝ) :
    ⟪A, B⟫_ℝ = frobeniusBilin m n A B := by
  rw [frobenius_real_inner_eq_sum_mul, frobeniusBilin_apply]

private lemma matInner_transpose (A B : Matrix m n ℝ) : ⟪Aᵀ, Bᵀ⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [matInner_eq_frobeniusBilin, matInner_eq_frobeniusBilin,
    frobeniusBilin_transpose_right, transpose_transpose]

private lemma sqrt_div_mul_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) * Real.sqrt (b / a) = 1 := by
  rw [← Real.sqrt_mul (div_pos ha hb).le, div_mul_div_cancel₀ hb.ne', div_self ha.ne',
    Real.sqrt_one]

private lemma matInner_eq_trace_transpose_mul (A B : Matrix m n ℝ) :
    ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  rw [matInner_eq_frobeniusBilin, frobeniusBilin_eq_trace_transpose_mul]

private lemma matInner_smul_left (c : ℝ) (A B : Matrix m n ℝ) :
    ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simpa [RCLike.conj_to_real] using frobenius_inner_smul_left c A B

private lemma matInner_smul_right (c : ℝ) (A B : Matrix m n ℝ) :
    ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, matInner_smul_left, real_inner_comm]

/-- Von Neumann trace bound: `⟪A, B⟫_ℝ ≤ spectralNorm A * nuclearNorm B`. -/
theorem inner_le_spectralNorm_mul_nuclearNorm [DecidableEq n] (A B : Matrix m n ℝ) :
    ⟪A, B⟫_ℝ ≤ spectralNorm A * nuclearNorm B := by
  rw [matInner_eq_trace_transpose_mul]
  refine (le_abs_self _).trans ?_
  open scoped Matrix.Norms.L2Operator in
  simpa only [← spectralNorm_eq_l2OpNorm] using
    abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm A B

/-- Every matrix `A` attains `spectralNorm A` against a unit-nuclear-norm matrix `B`. -/
theorem exists_unit_nuclearNorm_inner_eq_spectralNorm [DecidableEq n] (A : Matrix m n ℝ) :
    ∃ B : Matrix m n ℝ, nuclearNorm B ≤ 1 ∧ ⟪A, B⟫_ℝ = spectralNorm A := by
  by_cases hA : A = 0
  · subst hA; exact ⟨0, by simp, by simp⟩
  · obtain ⟨u, v, hu, hv, _, hdot⟩ := exists_unit_pair_dotProduct_eq_spectralNorm hA
    refine ⟨Matrix.vecMulVec u v, ?_, ?_⟩
    · rw [nuclearNorm_vecMulVec, hu, hv, mul_one]
    · rw [matInner_eq_frobeniusBilin, frobeniusBilin_apply]
      calc ∑ i : m, ∑ j : n, A i j * Matrix.vecMulVec u v i j
          = ∑ i : m, u i * ∑ j : n, A i j * v j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [vecMulVec_apply]; ring
        _ = u ⬝ᵥ (A *ᵥ v) := rfl
        _ = spectralNorm A := hdot

/-- Frobenius inner product of `G` with `polarFactor G` equals `nuclearNorm G`. -/
theorem inner_polarFactor_eq_nuclearNorm [DecidableEq n] (G : Matrix m n ℝ) :
    ⟪G, polarFactor G⟫_ℝ = nuclearNorm G := by
  obtain ⟨U, V, σ, hU, hV, hσ, hG⟩ := exists_compactSVD_pos G
  have hpol : polarFactor G = U * Vᵀ :=
    polarFactor_eq_mul_transpose_of_real_svd_pos hU hV hσ hG
  rw [hpol, real_inner_comm, matInner_eq_trace_transpose_mul]
  exact trace_transpose_mul_of_svd hU hV (fun k ↦ (hσ k).le) hG

/-- Spectral norm of `polarFactor G` is at most `1`. -/
theorem spectralNorm_polarFactor_le_one [DecidableEq n] (G : Matrix m n ℝ) :
    spectralNorm (polarFactor G) ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  simpa only [spectralNorm_eq_l2OpNorm] using l2_opNorm_polarFactor_le_one G

/-- `(spectralNorm, nuclearNorm)` is a `TauCeti.IsDualNormPair` under the Frobenius inner product.
-/
theorem isDualNormPair_spectralNorm_nuclearNorm [DecidableEq n] :
    TauCeti.IsDualNormPair (spectralNorm (m := m) (n := n)) (nuclearNorm (m := m) (n := n)) :=
  isDualNormPair_of_smul_bridge (fun c A ↦ c • A) matInner_smul_left
    spectralNorm_nonneg nuclearNorm_nonneg spectralNorm_smul nuclearNorm_smul
    inner_le_spectralNorm_mul_nuclearNorm exists_unit_nuclearNorm_inner_eq_spectralNorm
    fun G ↦ ⟨polarFactor G, spectralNorm_polarFactor_le_one G, inner_polarFactor_eq_nuclearNorm G⟩

/-- `(rmsOpNorm, rmsNuclearNorm)` is a `TauCeti.IsDualNormPair` under the Frobenius inner product.
-/
theorem isDualNormPair_rmsOpNorm_rmsNuclearNorm [DecidableEq n] :
    TauCeti.IsDualNormPair (rmsOpNorm (m := m) (n := n)) (rmsNuclearNorm (m := m) (n := n)) := by
  refine isDualNormPair_of_smul_bridge (fun c A ↦ c • A) matInner_smul_left
    rmsOpNorm_nonneg rmsNuclearNorm_nonneg rmsOpNorm_smul rmsNuclearNorm_smul
    (fun A B ↦ ?_) (fun A ↦ ?_) (fun G ↦ ?_)
  · rcases isEmpty_or_nonempty m with _ | _
    · have hA : A = 0 := Matrix.ext fun i _ ↦ IsEmpty.elim ‹IsEmpty m› i; subst hA; simp
    · rcases isEmpty_or_nonempty n with _ | _
      · have hA : A = 0 := Matrix.ext fun _ j ↦ IsEmpty.elim ‹IsEmpty n› j; subst hA; simp
      · have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
        have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
        have hmul := sqrt_div_mul_sqrt_div hn_pos hm_pos
        calc ⟪A, B⟫_ℝ ≤ spectralNorm A * nuclearNorm B := inner_le_spectralNorm_mul_nuclearNorm A B
          _ = 1 * (spectralNorm A * nuclearNorm B) := (one_mul _).symm
          _ = rmsOpNorm A * rmsNuclearNorm B := by
              rw [← hmul, rmsOpNorm_def, rmsNuclearNorm_def]; ring
  · rcases isEmpty_or_nonempty m with _ | _
    · have hA : A = 0 := Matrix.ext fun i _ ↦ IsEmpty.elim ‹IsEmpty m› i
      subst hA; exact ⟨0, by simp, by simp⟩
    · rcases isEmpty_or_nonempty n with _ | _
      · have hA : A = 0 := Matrix.ext fun _ j ↦ IsEmpty.elim ‹IsEmpty n› j
        subst hA; exact ⟨0, by simp, by simp⟩
      · have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
        have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
        have hmul := sqrt_div_mul_sqrt_div hn_pos hm_pos
        obtain ⟨B, hB, hAB⟩ := exists_unit_nuclearNorm_inner_eq_spectralNorm A
        refine ⟨Real.sqrt ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) • B, ?_, ?_⟩
        · rw [rmsNuclearNorm_smul, abs_of_nonneg (Real.sqrt_nonneg _), rmsNuclearNorm_def]
          calc Real.sqrt ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) *
                  (Real.sqrt ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) * B.nuclearNorm)
              = (Real.sqrt ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) *
                  Real.sqrt ((Fintype.card m : ℝ) / (Fintype.card n : ℝ))) * B.nuclearNorm :=
                  (mul_assoc _ _ _).symm
            _ = B.nuclearNorm := by rw [hmul, one_mul]
            _ ≤ 1 := hB
        · rw [matInner_smul_right, hAB, rmsOpNorm_def]
  · rcases isEmpty_or_nonempty m with _ | _
    · have hG : G = 0 := Matrix.ext fun i _ ↦ IsEmpty.elim ‹IsEmpty m› i
      subst hG; exact ⟨0, by simp, by simp⟩
    · rcases isEmpty_or_nonempty n with _ | _
      · have hG : G = 0 := Matrix.ext fun _ j ↦ IsEmpty.elim ‹IsEmpty n› j
        subst hG; exact ⟨0, by simp, by simp⟩
      · have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
        have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
        have hmul := sqrt_div_mul_sqrt_div hm_pos hn_pos
        refine ⟨Real.sqrt ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) • polarFactor G, ?_, ?_⟩
        · rw [rmsOpNorm_smul, abs_of_nonneg (Real.sqrt_nonneg _), rmsOpNorm_def]
          calc Real.sqrt ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) *
                  (Real.sqrt ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) *
                    (polarFactor G).spectralNorm)
              = (Real.sqrt ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) *
                  Real.sqrt ((Fintype.card n : ℝ) / (Fintype.card m : ℝ))) *
                    (polarFactor G).spectralNorm := (mul_assoc _ _ _).symm
            _ = (polarFactor G).spectralNorm := by rw [hmul, one_mul]
            _ ≤ 1 := spectralNorm_polarFactor_le_one G
        · rw [matInner_smul_right, inner_polarFactor_eq_nuclearNorm, rmsNuclearNorm_def]

/-- `(l2ToRmsOpNorm, fun A ↦ √|m| * nuclearNorm A)` is a `TauCeti.IsDualNormPair` under the
Frobenius inner product. -/
theorem isDualNormPair_l2ToRmsOpNorm_sqrtCard_nuclearNorm [DecidableEq n] :
    TauCeti.IsDualNormPair (l2ToRmsOpNorm (m := m) (n := n))
      (fun A : Matrix m n ℝ ↦ Real.sqrt (Fintype.card m : ℝ) * nuclearNorm A) := by
  refine isDualNormPair_of_smul_bridge (fun c A ↦ c • A) matInner_smul_left
    l2ToRmsOpNorm_nonneg (fun A ↦ mul_nonneg (Real.sqrt_nonneg _) (nuclearNorm_nonneg A))
    l2ToRmsOpNorm_smul (fun c A ↦ by rw [nuclearNorm_smul]; ring)
    (fun A B ↦ ?_) (fun A ↦ ?_) (fun G ↦ ?_)
  · rcases isEmpty_or_nonempty m with _ | _
    · have hA : A = 0 := Matrix.ext fun i _ ↦ IsEmpty.elim ‹IsEmpty m› i; subst hA; simp
    · have hm_pos : 0 < Real.sqrt (Fintype.card m : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      calc ⟪A, B⟫_ℝ ≤ spectralNorm A * nuclearNorm B := inner_le_spectralNorm_mul_nuclearNorm A B
        _ = (spectralNorm A / Real.sqrt (Fintype.card m : ℝ)) *
              (Real.sqrt (Fintype.card m : ℝ) * nuclearNorm B) := by
            field_simp [hm_pos.ne']
  · rcases isEmpty_or_nonempty m with _ | _
    · have hA : A = 0 := Matrix.ext fun i _ ↦ IsEmpty.elim ‹IsEmpty m› i
      subst hA; exact ⟨0, by simp, by simp⟩
    · have hm_pos : 0 < Real.sqrt (Fintype.card m : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      obtain ⟨B, hB, hAB⟩ := exists_unit_nuclearNorm_inner_eq_spectralNorm A
      refine ⟨(Real.sqrt (Fintype.card m : ℝ))⁻¹ • B, ?_, ?_⟩
      · rw [nuclearNorm_smul, abs_of_nonneg (inv_nonneg.mpr hm_pos.le), ← mul_assoc,
          mul_inv_cancel₀ hm_pos.ne', one_mul]; exact hB
      · rw [matInner_smul_right, hAB, l2ToRmsOpNorm_def, div_eq_inv_mul]
  · rcases isEmpty_or_nonempty m with _ | _
    · have hG : G = 0 := Matrix.ext fun i _ ↦ IsEmpty.elim ‹IsEmpty m› i
      subst hG; exact ⟨0, by simp, by simp⟩
    · have hm_pos : 0 < Real.sqrt (Fintype.card m : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      refine ⟨Real.sqrt (Fintype.card m : ℝ) • polarFactor G, ?_, ?_⟩
      · rw [l2ToRmsOpNorm_smul, abs_of_nonneg hm_pos.le, l2ToRmsOpNorm_def,
          mul_div_cancel₀ _ hm_pos.ne']
        exact spectralNorm_polarFactor_le_one G
      · rw [matInner_smul_right, inner_polarFactor_eq_nuclearNorm]

/-- `(entryMaxNorm, entryL1Norm)` is a `TauCeti.IsDualNormPair` under the Frobenius inner product.
-/
theorem isDualNormPair_entryMaxNorm_entryL1Norm :
    TauCeti.IsDualNormPair (entryMaxNorm (ι := m) (κ := n)) (entryL1Norm (m := m) (n := n)) := by
  classical
  refine isDualNormPair_of_smul_bridge (fun c A ↦ c • A) matInner_smul_left
    entryMaxNorm_nonneg entryL1Norm_nonneg entryMaxNorm_smul entryL1Norm_smul
    (fun A B ↦ ?_) (fun A ↦ ?_) (fun G ↦ ?_)
  · rw [matInner_eq_frobeniusBilin, frobeniusBilin_apply, entryL1Norm_def]
    calc ∑ i : m, ∑ j : n, A i j * B i j
        ≤ ∑ i : m, ∑ j : n, |A i j * B i j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ le_abs_self _
      _ = ∑ i : m, ∑ j : n, |A i j| * |B i j| :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ i : m, ∑ j : n, A.entryMaxNorm * |B i j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (abs_entry_le_entryMaxNorm A i j) (abs_nonneg _)
      _ = A.entryMaxNorm * ∑ i : m, ∑ j : n, |B i j| := by
          simp_rw [← Finset.mul_sum]
  · rcases isEmpty_or_nonempty m with _ | _
    · have hA0 : A = 0 := Matrix.ext fun i _ ↦ IsEmpty.elim ‹IsEmpty m› i
      subst hA0; exact ⟨0, by simp, by simp⟩
    · rcases isEmpty_or_nonempty n with _ | _
      · have hA0 : A = 0 := Matrix.ext fun _ j ↦ IsEmpty.elim ‹IsEmpty n› j
        subst hA0; exact ⟨0, by simp, by simp⟩
      · obtain ⟨i₀, j₀, hij⟩ := exists_abs_entry_eq_entryMaxNorm A
        let B : Matrix m n ℝ := Matrix.of fun i j ↦
          if i = i₀ ∧ j = j₀ then Real.sign (A i₀ j₀) else 0
        refine ⟨B, ?_, ?_⟩
        · rw [entryL1Norm_def, Finset.sum_eq_single i₀]
          · rw [Finset.sum_eq_single j₀]
            · simp only [B, Matrix.of_apply, ↓reduceIte, true_and]; exact abs_real_sign_le_one _
            · intro j _ hj; simp [B, hj]
            · intro hj0; exact absurd (Finset.mem_univ j₀) hj0
          · intro i _ hi; simp [B, hi]
          · intro hi0; exact absurd (Finset.mem_univ i₀) hi0
        · rw [matInner_eq_frobeniusBilin, frobeniusBilin_apply, Finset.sum_eq_single i₀]
          · rw [Finset.sum_eq_single j₀]
            · simp [B, hij, mul_real_sign_self]
            · intro j _ hj; simp [B, hj]
            · intro hj0; exact absurd (Finset.mem_univ j₀) hj0
          · intro i _ hi; simp [B, hi]
          · intro hi0; exact absurd (Finset.mem_univ i₀) hi0
  · exact ⟨G.entrySign, entryMaxNorm_entrySign_le_one G, by
      rw [matInner_eq_frobeniusBilin, frobeniusBilin_entrySign]⟩

private lemma exists_unit_colL2L1Norm_inner_eq_maxColEuclideanNorm (A : Matrix m n ℝ) :
    ∃ B : Matrix m n ℝ, B.colL2L1Norm ≤ 1 ∧ ⟪A, B⟫_ℝ = A.maxColEuclideanNorm := by
  classical
  rcases isEmpty_or_nonempty n with _ | _
  · have hA0 : A = 0 := Matrix.ext fun _ j ↦ IsEmpty.elim ‹IsEmpty n› j
    subst hA0; exact ⟨0, by simp, by simp⟩
  · obtain ⟨j₀, hj₀⟩ := exists_colL2Norm_eq_maxColEuclideanNorm A
    let v : m → ℝ := l2Normalize (A.col j₀)
    let B : Matrix m n ℝ := Matrix.of fun i j ↦ if j = j₀ then v i else 0
    have hcol : ∀ j : n, B.colL2Norm j = if j = j₀ then ‖WithLp.toLp 2 v‖ else 0 := fun j ↦ by
      by_cases hj : j = j₀
      · subst hj
        simp only [↓reduceIte, colL2Norm_def, rowL2Norm_eq_norm_toLp]
        exact congrArg (fun w : m → ℝ ↦ ‖WithLp.toLp 2 w‖) (funext fun i ↦ by simp [B])
      · simp only [hj, ↓reduceIte, colL2Norm_eq_sqrt_sum]
        simp [B, hj]
    refine ⟨B, ?_, ?_⟩
    · rw [colL2L1Norm_eq_sum_colL2Norm, Finset.sum_eq_single j₀]
      · simp only [hcol j₀, ↓reduceIte]
        exact norm_toLp_two_l2Normalize_le_one _
      · intro j _ hj; simp [hcol j, hj]
      · intro hj0; exact absurd (Finset.mem_univ j₀) hj0
    · rw [matInner_eq_frobeniusBilin, frobeniusBilin_apply, Finset.sum_comm,
        Finset.sum_eq_single j₀]
      · calc ∑ i : m, A i j₀ * B i j₀ = A.col j₀ ⬝ᵥ l2Normalize (A.col j₀) :=
              Finset.sum_congr rfl fun i _ ↦ by simp [B, v]
          _ = ‖WithLp.toLp 2 (A.col j₀)‖ := dotProduct_l2Normalize _
          _ = A.colL2Norm j₀ := by rw [colL2Norm_def, rowL2Norm_eq_norm_toLp]; rfl
          _ = A.maxColEuclideanNorm := hj₀
      · intro j _ hj; simp [B, hj]
      · intro hj0; exact absurd (Finset.mem_univ j₀) hj0

/-- `(maxColEuclideanNorm, colL2L1Norm)` is a `TauCeti.IsDualNormPair` under the Frobenius inner
product. -/
theorem isDualNormPair_maxColEuclideanNorm_colL2L1Norm :
    TauCeti.IsDualNormPair (maxColEuclideanNorm (m := m) (n := n) (α := ℝ))
      (colL2L1Norm (m := m) (n := n)) := by
  refine isDualNormPair_of_smul_bridge (fun c A ↦ c • A) matInner_smul_left
    maxColEuclideanNorm_nonneg colL2L1Norm_nonneg maxColEuclideanNorm_smul_real
    (fun c A ↦ by rw [colL2L1Norm_def, transpose_smul, rowL2L1Norm_smul, ← colL2L1Norm_def])
    (fun A B ↦ ?_) exists_unit_colL2L1Norm_inner_eq_maxColEuclideanNorm
    fun G ↦ ⟨G.colL2Normalize, maxColEuclideanNorm_colL2Normalize_le_one G, by
      rw [matInner_eq_frobeniusBilin, frobeniusBilin_colL2Normalize]⟩
  rw [matInner_eq_frobeniusBilin, frobeniusBilin_apply, Finset.sum_comm,
    colL2L1Norm_eq_sum_colL2Norm]
  calc ∑ j : n, ∑ i : m, A i j * B i j
      ≤ ∑ j : n, A.colL2Norm j * B.colL2Norm j := Finset.sum_le_sum fun j _ ↦ by
        refine (le_abs_self _).trans ?_
        simpa only [colL2Norm_def, rowL2Norm_eq_norm_toLp, dotProduct, transpose_apply] using
          abs_dotProduct_le_norm_toLp_two (Aᵀ j) (Bᵀ j)
    _ ≤ ∑ j : n, A.maxColEuclideanNorm * B.colL2Norm j := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (colL2Norm_le_maxColEuclideanNorm A j) (B.colL2Norm_nonneg j)
    _ = A.maxColEuclideanNorm * ∑ j : n, B.colL2Norm j := (Finset.mul_sum _ _ _).symm

/-- `(maxColRMSNorm, fun A ↦ √|m| * A.colL2L1Norm)` is a `TauCeti.IsDualNormPair` under the
Frobenius inner product. -/
theorem isDualNormPair_maxColRMSNorm_sqrtCard_colL2L1Norm :
    TauCeti.IsDualNormPair (maxColRMSNorm (m := m) (n := n))
      (fun A : Matrix m n ℝ ↦ Real.sqrt (Fintype.card m : ℝ) * A.colL2L1Norm) := by
  refine isDualNormPair_of_smul_bridge (fun c A ↦ c • A) matInner_smul_left
    maxColRMSNorm_nonneg (fun A ↦ mul_nonneg (Real.sqrt_nonneg _) (colL2L1Norm_nonneg A))
    maxColRMSNorm_smul
    (fun c A ↦ by
      rw [colL2L1Norm_def, transpose_smul, rowL2L1Norm_smul, ← colL2L1Norm_def]; ring)
    (fun A B ↦ ?_) (fun A ↦ ?_) (fun G ↦ ?_)
  · rcases isEmpty_or_nonempty m with _ | _
    · have hA : A = 0 := Matrix.ext fun i _ ↦ IsEmpty.elim ‹IsEmpty m› i; subst hA; simp
    · have hm_pos : 0 < Real.sqrt (Fintype.card m : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      calc ⟪A, B⟫_ℝ ≤ A.maxColEuclideanNorm * B.colL2L1Norm :=
            isDualNormPair_maxColEuclideanNorm_colL2L1Norm.inner_le A B
        _ = A.maxColRMSNorm * (Real.sqrt (Fintype.card m : ℝ) * B.colL2L1Norm) := by
            rw [maxColRMSNorm_def]; field_simp [hm_pos.ne']
  · rcases isEmpty_or_nonempty m with _ | _
    · have hA : A = 0 := Matrix.ext fun i _ ↦ IsEmpty.elim ‹IsEmpty m› i
      subst hA; exact ⟨0, by simp, by simp⟩
    · have hm_pos : 0 < Real.sqrt (Fintype.card m : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      obtain ⟨B, hB, hAB⟩ := exists_unit_colL2L1Norm_inner_eq_maxColEuclideanNorm A
      refine ⟨(Real.sqrt (Fintype.card m : ℝ))⁻¹ • B, ?_, ?_⟩
      · rw [colL2L1Norm_def, transpose_smul, rowL2L1Norm_smul, ← colL2L1Norm_def,
          abs_of_nonneg (inv_nonneg.mpr hm_pos.le), ← mul_assoc,
          mul_inv_cancel₀ hm_pos.ne', one_mul]; exact hB
      · rw [matInner_smul_right, hAB, maxColRMSNorm_def, div_eq_inv_mul]
  · rcases isEmpty_or_nonempty m with _ | _
    · have hG : G = 0 := Matrix.ext fun i _ ↦ IsEmpty.elim ‹IsEmpty m› i
      subst hG; exact ⟨0, by simp, by simp⟩
    · refine ⟨Real.sqrt (Fintype.card m : ℝ) • G.colL2Normalize,
        maxColRMSNorm_sqrtCard_smul_colL2Normalize_le_one G, ?_⟩
      rw [matInner_smul_right, matInner_eq_frobeniusBilin, frobeniusBilin_colL2Normalize]

private lemma exists_unit_rowL2L1Norm_inner_eq_maxRowEuclideanNorm (A : Matrix m n ℝ) :
    ∃ B : Matrix m n ℝ, B.rowL2L1Norm ≤ 1 ∧ ⟪A, B⟫_ℝ = A.maxRowEuclideanNorm := by
  obtain ⟨B, hB, hAB⟩ := exists_unit_colL2L1Norm_inner_eq_maxColEuclideanNorm Aᵀ
  refine ⟨Bᵀ, by rw [rowL2L1Norm_transpose]; exact hB, ?_⟩
  rw [matInner_eq_frobeniusBilin, frobeniusBilin_transpose_right, ← matInner_eq_frobeniusBilin,
    hAB, maxColEuclideanNorm_transpose]

/-- `(maxRowEuclideanNorm, rowL2L1Norm)` is a `TauCeti.IsDualNormPair` under the Frobenius inner
product. -/
theorem isDualNormPair_maxRowEuclideanNorm_rowL2L1Norm :
    TauCeti.IsDualNormPair (maxRowEuclideanNorm (m := m) (n := n) (α := ℝ))
      (rowL2L1Norm (m := m) (n := n)) := by
  refine isDualNormPair_of_smul_bridge (fun c A ↦ c • A) matInner_smul_left
    maxRowEuclideanNorm_nonneg rowL2L1Norm_nonneg maxRowEuclideanNorm_smul_real rowL2L1Norm_smul
    (fun A B ↦ ?_) exists_unit_rowL2L1Norm_inner_eq_maxRowEuclideanNorm
    fun G ↦ ⟨G.rowL2Normalize, maxRowEuclideanNorm_rowL2Normalize_le_one G, by
      rw [matInner_eq_frobeniusBilin, frobeniusBilin_rowL2Normalize]⟩
  rw [← matInner_transpose A B, ← maxColEuclideanNorm_transpose A, ← colL2L1Norm_transpose B]
  exact isDualNormPair_maxColEuclideanNorm_colL2L1Norm.inner_le Aᵀ Bᵀ

/-- `(rmsToLinftyOpNorm, rowRMSL1Norm)` is a `TauCeti.IsDualNormPair` under the Frobenius inner
product. -/
theorem isDualNormPair_rmsToLinftyOpNorm_rowRMSL1Norm :
    TauCeti.IsDualNormPair (rmsToLinftyOpNorm (m := m) (n := n))
      (rowRMSL1Norm (m := m) (n := n)) := by
  refine isDualNormPair_of_smul_bridge (fun c A ↦ c • A) matInner_smul_left
    rmsToLinftyOpNorm_nonneg rowRMSL1Norm_nonneg rmsToLinftyOpNorm_smul rowRMSL1Norm_smul
    (fun A B ↦ ?_) (fun A ↦ ?_) (fun G ↦ ?_)
  · rcases isEmpty_or_nonempty n with _ | _
    · have hA : A = 0 := Matrix.ext fun _ j ↦ IsEmpty.elim ‹IsEmpty n› j; subst hA; simp
    · have hn_pos : 0 < Real.sqrt (Fintype.card n : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      calc ⟪A, B⟫_ℝ ≤ A.maxRowEuclideanNorm * B.rowL2L1Norm :=
            isDualNormPair_maxRowEuclideanNorm_rowL2L1Norm.inner_le A B
        _ = A.rmsToLinftyOpNorm * B.rowRMSL1Norm := by
            rw [rmsToLinftyOpNorm_def, rowRMSL1Norm_eq_div_sqrt]; field_simp [hn_pos.ne']
  · rcases isEmpty_or_nonempty n with _ | _
    · have hA : A = 0 := Matrix.ext fun _ j ↦ IsEmpty.elim ‹IsEmpty n› j
      subst hA; exact ⟨0, by simp, by simp⟩
    · obtain ⟨B, hB, hAB⟩ := exists_unit_rowL2L1Norm_inner_eq_maxRowEuclideanNorm A
      refine ⟨Real.sqrt (Fintype.card n : ℝ) • B, ?_, ?_⟩
      · rw [rowRMSL1Norm_smul, abs_of_nonneg (Real.sqrt_nonneg _), rowRMSL1Norm_eq_div_sqrt,
          mul_div_cancel₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne']
        exact hB
      · rw [matInner_smul_right, hAB, rmsToLinftyOpNorm_def]
  · rcases isEmpty_or_nonempty n with _ | _
    · have hG : G = 0 := Matrix.ext fun _ j ↦ IsEmpty.elim ‹IsEmpty n› j
      subst hG; exact ⟨0, by simp, by simp⟩
    · refine ⟨(Real.sqrt (Fintype.card n : ℝ))⁻¹ • G.rowL2Normalize,
        rmsToLinftyOpNorm_div_sqrtCard_smul_rowL2Normalize_le_one G, ?_⟩
      rw [matInner_smul_right, matInner_eq_frobeniusBilin, frobeniusBilin_rowL2Normalize,
        rowRMSL1Norm_eq_div_sqrt, div_eq_inv_mul]

private lemma exists_unit_colLInfL1Norm_inner_eq_maxColL1Norm (A : Matrix m n ℝ) :
    ∃ B : Matrix m n ℝ, B.colLInfL1Norm ≤ 1 ∧ ⟪A, B⟫_ℝ = maxColL1Norm A := by
  classical
  rcases isEmpty_or_nonempty n with _ | _
  · have hA0 : A = 0 := Matrix.ext fun _ j ↦ IsEmpty.elim ‹IsEmpty n› j
    subst hA0; exact ⟨0, by simp, by simp⟩
  · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k : n ↦ (⟨colL1Norm A k, colL1Norm_nonneg A k⟩ : NNReal))
    have hj₀_eq : colL1Norm A j₀ = maxColL1Norm A :=
      (congrArg (fun x : NNReal ↦ (x : ℝ)) hj₀).symm
    let B : Matrix m n ℝ := Matrix.of fun i j ↦ if j = j₀ then Real.sign (A i j₀) else 0
    refine ⟨B, ?_, ?_⟩
    · rw [colLInfL1Norm_def, Finset.sum_eq_single j₀]
      · rw [norm_toLp_top_le_iff zero_le_one]
        intro i; simpa [B] using abs_real_sign_le_one (A i j₀)
      · intro j _ hj
        simp [B, show B.col j = 0 from funext fun i ↦ by simp [hj]]
      · intro hj0; exact absurd (Finset.mem_univ j₀) hj0
    · rw [matInner_eq_frobeniusBilin, frobeniusBilin_apply, Finset.sum_comm,
        Finset.sum_eq_single j₀]
      · rw [← hj₀_eq, colL1Norm_def]
        calc ∑ i : m, A i j₀ * B i j₀ = ∑ i : m, |A i j₀| :=
              Finset.sum_congr rfl fun i _ ↦ by simp [B, mul_real_sign_self]
          _ = ∑ i : m, ‖A i j₀‖ := Finset.sum_congr rfl fun i _ ↦ (Real.norm_eq_abs _).symm
      · intro j _ hj; simp [B, hj]
      · intro hj0; exact absurd (Finset.mem_univ j₀) hj0

/-- `(maxColL1Norm, colLInfL1Norm)` is a `TauCeti.IsDualNormPair` under the Frobenius inner
product. -/
theorem isDualNormPair_maxColL1Norm_colLInfL1Norm :
    TauCeti.IsDualNormPair (maxColL1Norm (ι := m) (κ := n) (α := ℝ))
      (colLInfL1Norm (m := m) (n := n)) := by
  refine isDualNormPair_of_smul_bridge (fun c A ↦ c • A) matInner_smul_left
    maxColL1Norm_nonneg colLInfL1Norm_nonneg maxColL1Norm_smul colLInfL1Norm_smul
    (fun A B ↦ ?_) exists_unit_colLInfL1Norm_inner_eq_maxColL1Norm
    fun G ↦ ⟨G.colSignMax, maxColL1Norm_colSignMax_le_one G, by
      rw [matInner_eq_frobeniusBilin, frobeniusBilin_colSignMax]⟩
  rw [matInner_eq_frobeniusBilin, frobeniusBilin_apply, Finset.sum_comm, colLInfL1Norm_def]
  have hle : ∀ (i : m) (j : n), |B i j| ≤ ‖WithLp.toLp ⊤ (B.col j)‖ := fun i j ↦ by
    simpa only [col_apply] using abs_apply_le_norm_toLp_top (B.col j) i
  calc ∑ j : n, ∑ i : m, A i j * B i j
      ≤ ∑ j : n, ∑ i : m, |A i j| * |B i j| :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
          (le_abs_self _).trans_eq (abs_mul _ _)
    _ ≤ ∑ j : n, ∑ i : m, |A i j| * ‖WithLp.toLp ⊤ (B.col j)‖ :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hle i j) (abs_nonneg _)
    _ = ∑ j : n, colL1Norm A j * ‖WithLp.toLp ⊤ (B.col j)‖ := Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_mul, colL1Norm_def]
        exact congrArg (fun t ↦ t * ‖WithLp.toLp ⊤ (B.col j)‖)
          (Finset.sum_congr rfl fun i _ ↦ (Real.norm_eq_abs _).symm)
    _ ≤ ∑ j : n, maxColL1Norm A * ‖WithLp.toLp ⊤ (B.col j)‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (colL1Norm_le_maxColL1Norm A j) (norm_nonneg _)
    _ = maxColL1Norm A * ∑ j : n, ‖WithLp.toLp ⊤ (B.col j)‖ := (Finset.mul_sum _ _ _).symm

/-- `(maxRowL1Norm, rowLInfL1Norm)` is a `TauCeti.IsDualNormPair` under the Frobenius inner
product. -/
theorem isDualNormPair_maxRowL1Norm_rowLInfL1Norm :
    TauCeti.IsDualNormPair (maxRowL1Norm (ι := m) (κ := n) (α := ℝ))
      (rowLInfL1Norm (m := m) (n := n)) := by
  refine isDualNormPair_of_smul_bridge (fun c A ↦ c • A) matInner_smul_left
    maxRowL1Norm_nonneg rowLInfL1Norm_nonneg maxRowL1Norm_smul rowLInfL1Norm_smul
    (fun A B ↦ ?_) (fun A ↦ ?_) (fun G ↦ ?_)
  · rw [← matInner_transpose A B, ← maxColL1Norm_transpose A, ← colLInfL1Norm_transpose B]
    exact isDualNormPair_maxColL1Norm_colLInfL1Norm.inner_le Aᵀ Bᵀ
  · obtain ⟨B, hB, hAB⟩ := exists_unit_colLInfL1Norm_inner_eq_maxColL1Norm Aᵀ
    refine ⟨Bᵀ, by rw [rowLInfL1Norm_transpose]; exact hB, ?_⟩
    rw [matInner_eq_frobeniusBilin, frobeniusBilin_transpose_right,
      ← matInner_eq_frobeniusBilin, hAB, maxColL1Norm_transpose]
  · exact ⟨G.rowSignMax, maxRowL1Norm_rowSignMax_le_one G, by
      rw [matInner_eq_frobeniusBilin, frobeniusBilin_rowSignMax]⟩

/-- On `EuclideanSpace ℝ n`, `(fun x ↦ rmsVecNorm x.ofLp, fun g ↦ √|n| * ‖g‖)` is a
`TauCeti.IsDualNormPair`. -/
theorem isDualNormPair_rmsVecNorm_sqrtCard_l2 :
    TauCeti.IsDualNormPair
      (fun x : EuclideanSpace ℝ n ↦ rmsVecNorm x.ofLp)
      (fun g : EuclideanSpace ℝ n ↦ Real.sqrt (Fintype.card n : ℝ) * ‖g‖) := by
  refine TauCeti.IsDualNormPair.of_exists_dual_eq
    (fun x ↦ rmsVecNorm_nonneg x.ofLp)
    (fun g ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg g))
    (fun c x ↦ by simp [rmsVecNorm_smul])
    (fun c g ↦ by rw [norm_smul, Real.norm_eq_abs]; ring)
    (fun x y ↦ ?_) (fun x ↦ ?_) (fun g ↦ ?_)
  · rcases isEmpty_or_nonempty n with _ | _
    · have hx : x = 0 := Subsingleton.elim x 0; subst hx; simp
    · have hn_pos : 0 < Real.sqrt (Fintype.card n : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      calc ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := (le_abs_self _).trans (abs_real_inner_le_norm x y)
        _ = (‖x‖ / Real.sqrt (Fintype.card n : ℝ)) * (Real.sqrt (Fintype.card n : ℝ) * ‖y‖) := by
            field_simp [hn_pos.ne']
        _ = rmsVecNorm x.ofLp * (Real.sqrt (Fintype.card n : ℝ) * ‖y‖) := rfl
  · rcases isEmpty_or_nonempty n with _ | _
    · have hx : x = 0 := Subsingleton.elim x 0; subst hx; exact ⟨0, by simp, by simp⟩
    · have hn_pos : 0 < Real.sqrt (Fintype.card n : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      by_cases hx : x = 0
      · subst hx; exact ⟨0, by simp, by simp⟩
      · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
        refine ⟨(Real.sqrt (Fintype.card n : ℝ))⁻¹ • ((‖x‖)⁻¹ • x), ?_, ?_⟩
        · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr hn_pos.le), abs_of_nonneg (inv_nonneg.mpr hxn.le),
            inv_mul_cancel₀ hxn.ne', mul_one, mul_inv_cancel₀ hn_pos.ne']
        · rw [inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, sq,
            mul_left_comm (‖x‖)⁻¹, inv_mul_cancel₀ hxn.ne', mul_one, rmsVecNorm_def]
          exact (div_eq_inv_mul _ _).symm
  · rcases isEmpty_or_nonempty n with _ | _
    · have hg : g = 0 := Subsingleton.elim g 0; subst hg; exact ⟨0, by simp, by simp⟩
    · have hn_pos : 0 < Real.sqrt (Fintype.card n : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      refine ⟨Real.sqrt (Fintype.card n : ℝ) • WithLp.toLp 2 (l2Normalize g.ofLp), ?_, ?_⟩
      · rw [show (Real.sqrt (Fintype.card n : ℝ) • WithLp.toLp 2 (l2Normalize g.ofLp)).ofLp =
          Real.sqrt (Fintype.card n : ℝ) • l2Normalize g.ofLp from rfl, rmsVecNorm_smul,
          abs_of_nonneg hn_pos.le, rmsVecNorm_def, mul_div_cancel₀ _ hn_pos.ne']
        exact norm_toLp_two_l2Normalize_le_one _
      · rw [inner_smul_left, RCLike.conj_to_real]
        have hdot : ⟪WithLp.toLp 2 (l2Normalize g.ofLp), g⟫_ℝ = ‖g‖ := by
          rw [real_inner_comm]
          have hin : ⟪g, WithLp.toLp 2 (l2Normalize g.ofLp)⟫_ℝ =
              g.ofLp ⬝ᵥ l2Normalize g.ofLp := by
            simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
          rw [hin, dotProduct_l2Normalize]
        rw [hdot]

end FrobeniusDualNormPairs

end Matrix
