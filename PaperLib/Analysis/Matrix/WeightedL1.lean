module

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.LinearAlgebra.Matrix.HMatrix

/-!
# Weighted `ℓ¹` Vector and Operator Norms, Left Perron Weights, and H-Matrix Jacobi Bridges

This module develops finite-dimensional weighted `ℓ¹` vector norms, weighted `ℓ¹` column sums and
induced operator norms, spectral-radius and Neumann-series bounds, left Perron–Frobenius attainment
and infimal characterization, and right-preconditioned vs. left-preconditioned Jacobi bridges for
H-matrices over seminormed rings, normed division rings, complete normed fields, `ℝ`, and `ℂ`.

## Main declarations

* `Matrix.weightedL1VecNorm`, `Matrix.weightedL1VecNorm_one_eq_sum`,
  `Matrix.weightedL1VecNorm_add_le`, `Matrix.weightedL1VecNorm_eq_zero_iff`,
  `Matrix.weightedL1VecNorm_inv_diagonal_mulVec`.
* `Matrix.weightedL1ColSum`, `Matrix.weightedL1OpNorm`, `Matrix.weightedL1OpNorm_one`,
  `Matrix.weightedL1OpNorm_one_eq_maxColL1Norm`, `Matrix.weightedL1OpNorm_le_iff`,
  `Matrix.weightedL1OpNorm_lt_iff`, `Matrix.weightedL1OpNorm_eq_zero_iff`,
  `Matrix.weightedL1VecNorm_mulVec_le`, `Matrix.weightedL1OpNorm_mul_le`,
  `Matrix.weightedL1OpNorm_pow_le`, `Matrix.weightedL1OpNorm_le_of_mulVec_le`,
  `Matrix.exists_weightedL1VecNorm_mulVec_eq_weightedL1OpNorm`,
  `Matrix.exists_weightedL1VecNorm_eq_one_and_mulVec_eq_weightedL1OpNorm`.
* `Matrix.perronRoot_entrywiseAbs_le_weightedL1OpNorm`, `Matrix.perronRoot_le_weightedL1OpNorm`,
  `Matrix.toReal_spectralRadius_le_weightedL1OpNorm`,
  `Matrix.isUnit_one_sub_of_weightedL1OpNorm_lt_one`,
  `Matrix.hasSum_pow_inv_one_sub_of_weightedL1OpNorm_lt_one`,
  `Matrix.exists_pos_weightedL1OpNorm_eq_perronRoot_of_isIrreducible`,
  `Matrix.exists_pos_eq_smul_of_vecMul_eq_smul_of_isIrreducible`,
  `Matrix.exists_pos_weightedL1OpNorm_lt`, `Matrix.exists_pos_weightedL1OpNorm_le_add`,
  `Matrix.isGLB_weightedL1OpNorm_perronRoot`, `Matrix.sInf_weightedL1OpNorm_eq_perronRoot`.
* `Matrix.jacobiOffDiag_mul_diagonal_inv_eq_rightJacobiIter`,
  `Matrix.weightedL1ColSum_rightJacobiIter_eq_weightedL1ColSum_diag_norm_jacobiIter`,
  `Matrix.vecMul_comparisonMatrix_pos_iff_weightedL1ColSum_rightJacobiIter_lt_one`,
  `Matrix.vecMul_comparisonMatrix_pos_iff_weightedL1OpNorm_diag_norm_jacobiIter_lt_one`,
  `Matrix.isHMatrix_of_pos_weightedL1OpNorm_jacobiIter_lt_one`,
  `Matrix.IsHMatrix.weightedL1OpNorm_jacobiIter_lt_one_of_vecMul_pos`,
  `Matrix.IsHMatrix.exists_pos_weightedL1OpNorm_jacobiIter_lt_one`,
  `Matrix.weightedL1ColSum_relaxedJacobi_eq`, `Matrix.weightedL1OpNorm_relaxedJacobi_eq`,
  `Matrix.exists_weightedL1OpNorm_lt_one_and_one_lt_maxColL1Norm`,
  `Matrix.exists_isHMatrix_jacobiIter_left_vs_right_separation`.

## References

* Andreas Frommer, Daniel B. Szyld, *On the Convergence of Randomized and Greedy Relaxation
  Schemes for Solving Nonsingular Linear Systems of Equations*, arXiv:2209.03757 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Matrix NNReal Topology

namespace Matrix

/-! ### 1. Weighted `ℓ¹` vector norms -/

section WeightedL1VecNorm

variable {ι E R K : Type*} [Fintype ι]

/-- The `u`-weighted `ℓ¹` vector norm `∑ i, u i * ‖x i‖`. -/
@[expose]
noncomputable def weightedL1VecNorm [Norm E] (u : ι → ℝ) (x : ι → E) : ℝ :=
  ∑ i, u i * ‖x i‖

/-- Definitional expansion of `Matrix.weightedL1VecNorm`. -/
theorem weightedL1VecNorm_def [Norm E] (u : ι → ℝ) (x : ι → E) :
    weightedL1VecNorm u x = ∑ i, u i * ‖x i‖ := rfl

/-- When `u = 1`, `weightedL1VecNorm 1 x` reduces to the unweighted `ℓ¹` sum `∑ i, ‖x i‖`. -/
theorem weightedL1VecNorm_one_eq_sum [Norm E] (x : ι → E) :
    weightedL1VecNorm (1 : ι → ℝ) x = ∑ i, ‖x i‖ := by simp [weightedL1VecNorm_def]

@[simp, grind =] theorem weightedL1VecNorm_zero [SeminormedAddCommGroup E] (u : ι → ℝ) :
    weightedL1VecNorm u (0 : ι → E) = 0 := by simp [weightedL1VecNorm_def]

@[simp, grind =] theorem weightedL1VecNorm_neg [SeminormedAddCommGroup E] (u : ι → ℝ)
    (x : ι → E) : weightedL1VecNorm u (-x) = weightedL1VecNorm u x := by
  simp [weightedL1VecNorm_def]

@[simp, grind =] theorem weightedL1VecNorm_single [DecidableEq ι] [SeminormedAddCommGroup E]
    (u : ι → ℝ) (j : ι) (a : E) : weightedL1VecNorm u (Pi.single j a) = u j * ‖a‖ := by
  rw [weightedL1VecNorm_def, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

@[simp, grind =] theorem weightedL1VecNorm_smul [SeminormedAddCommGroup E] [SeminormedRing R]
    [Module R E] [NormSMulClass R E] (u : ι → ℝ) (c : R) (x : ι → E) :
    weightedL1VecNorm u (c • x) = ‖c‖ * weightedL1VecNorm u x := by
  simp only [weightedL1VecNorm_def, Pi.smul_apply, norm_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Nonnegativity of `weightedL1VecNorm` for nonnegative weights `u ≥ 0`. -/
theorem weightedL1VecNorm_nonneg [SeminormedAddCommGroup E] {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    (x : ι → E) : 0 ≤ weightedL1VecNorm u x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu i) (norm_nonneg (x i))

/-- Triangle inequality for `weightedL1VecNorm` when `u ≥ 0`. -/
theorem weightedL1VecNorm_add_le [SeminormedAddCommGroup E] {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    (x y : ι → E) :
    weightedL1VecNorm u (x + y) ≤ weightedL1VecNorm u x + weightedL1VecNorm u y := by
  simp only [weightedL1VecNorm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc u i * ‖(x + y) i‖ ≤ u i * (‖x i‖ + ‖y i‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le (x i) (y i)) (hu i)
    _ = u i * ‖x i‖ + u i * ‖y i‖ := mul_add _ _ _

/-- Definiteness of `weightedL1VecNorm` on a normed abelian group for strictly positive weights. -/
theorem weightedL1VecNorm_eq_zero_iff [NormedAddCommGroup E] {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    {x : ι → E} : weightedL1VecNorm u x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; simp⟩
  rw [weightedL1VecNorm_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ mul_nonneg (hu j).le (norm_nonneg (x j)))] at h
  exact norm_eq_zero.mp ((mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left (hu i).ne')

/-- Positivity characterization of `weightedL1VecNorm` on a normed abelian group for `u > 0`. -/
theorem weightedL1VecNorm_pos_iff [NormedAddCommGroup E] {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    {x : ι → E} : 0 < weightedL1VecNorm u x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (weightedL1VecNorm_nonneg (fun i ↦ (hu i).le) x),
    ne_comm, not_iff_not, weightedL1VecNorm_eq_zero_iff hu]

/-- Diagonal-inverse weight transformation: `‖D† x‖_{1, u} = ‖x‖_{1, w}` where `w i = u i / ‖d i‖`.
-/
theorem weightedL1VecNorm_inv_diagonal_mulVec [DecidableEq ι] [NormedDivisionRing K]
    (u : ι → ℝ) (d x : ι → K) :
    weightedL1VecNorm u (diagonal (fun i ↦ (d i)⁻¹) *ᵥ x) =
      weightedL1VecNorm (fun i ↦ u i / ‖d i‖) x := by
  simp [weightedL1VecNorm_def, mulVec_diagonal, div_eq_mul_inv, mul_assoc]

end WeightedL1VecNorm

/-! ### 2. Weighted `ℓ¹` column sums and induced operator norms -/

section WeightedL1OpNorm

variable {ι E R K : Type*} [Fintype ι]

/-- The `j`-th `u`-weighted `ℓ¹` column sum `(u j)⁻¹ * ∑ i, u i * ‖A i j‖` of `A`. -/
@[expose]
noncomputable def weightedL1ColSum [Norm E] (u : ι → ℝ) (A : Matrix ι ι E) (j : ι) : ℝ :=
  (u j)⁻¹ * ∑ i, u i * ‖A i j‖

/-- Definitional expansion of `Matrix.weightedL1ColSum`. -/
theorem weightedL1ColSum_def [Norm E] (u : ι → ℝ) (A : Matrix ι ι E) (j : ι) :
    weightedL1ColSum u A j = (u j)⁻¹ * ∑ i, u i * ‖A i j‖ := rfl

/-- When `u = 1`, `weightedL1ColSum 1 A j` agrees with `A.colL1Norm j`. -/
theorem weightedL1ColSum_one_eq_colL1Norm [Norm E] (A : Matrix ι ι E) (j : ι) :
    weightedL1ColSum (1 : ι → ℝ) A j = colL1Norm A j := by
  simp [weightedL1ColSum_def, colL1Norm_def]

/-- Scaling relation `u j * weightedL1ColSum u A j = ∑ i, u i * ‖A i j‖` whenever `u j ≠ 0`. -/
theorem mul_weightedL1ColSum_eq [Norm E] {u : ι → ℝ} {j : ι} (hu : u j ≠ 0)
    (A : Matrix ι ι E) : u j * weightedL1ColSum u A j = ∑ i, u i * ‖A i j‖ := by
  rw [weightedL1ColSum_def, mul_inv_cancel_left₀ hu]

/-- Entrywise row-vector identity `(u ᵥ* A.entrywiseAbs) j = u j * weightedL1ColSum u A j`
whenever `u j ≠ 0`. -/
theorem vecMul_entrywiseAbs_eq_mul_weightedL1ColSum [Norm E] {u : ι → ℝ} {j : ι} (hu : u j ≠ 0)
    (A : Matrix ι ι E) : (u ᵥ* A.entrywiseAbs) j = u j * weightedL1ColSum u A j := by
  rw [mul_weightedL1ColSum_eq hu]; simp [vecMul, dotProduct, entrywiseAbs_apply]

/-- Equivalence between `weightedL1ColSum u A j ≤ c` and `(u ᵥ* A.entrywiseAbs) j ≤ c * u j`
when `0 < u j`. -/
theorem weightedL1ColSum_le_iff_vecMul_le [Norm E] {u : ι → ℝ} {j : ι} (hu : 0 < u j)
    (A : Matrix ι ι E) (c : ℝ) :
    weightedL1ColSum u A j ≤ c ↔ (u ᵥ* A.entrywiseAbs) j ≤ c * u j := by
  rw [weightedL1ColSum_def, ← div_eq_inv_mul, div_le_iff₀ hu]
  simp [vecMul, dotProduct, entrywiseAbs_apply]

/-- Equivalence between `weightedL1ColSum u A j < c` and `(u ᵥ* A.entrywiseAbs) j < c * u j`
when `0 < u j`. -/
theorem weightedL1ColSum_lt_iff_vecMul_lt [Norm E] {u : ι → ℝ} {j : ι} (hu : 0 < u j)
    (A : Matrix ι ι E) (c : ℝ) :
    weightedL1ColSum u A j < c ↔ (u ᵥ* A.entrywiseAbs) j < c * u j := by
  rw [weightedL1ColSum_def, ← div_eq_inv_mul, div_lt_iff₀ hu]
  simp [vecMul, dotProduct, entrywiseAbs_apply]

/-- Nonnegativity of `weightedL1ColSum` for nonnegative weights `u ≥ 0`. -/
theorem weightedL1ColSum_nonneg [SeminormedAddCommGroup E] {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    (A : Matrix ι ι E) (j : ι) : 0 ≤ weightedL1ColSum u A j :=
  mul_nonneg (inv_nonneg.mpr (hu j))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu i) (norm_nonneg (A i j)))

@[simp, grind =] theorem weightedL1ColSum_zero [SeminormedAddCommGroup E] (u : ι → ℝ) (j : ι) :
    weightedL1ColSum u (0 : Matrix ι ι E) j = 0 := by simp [weightedL1ColSum_def]

@[simp, grind =] theorem weightedL1ColSum_neg [SeminormedAddCommGroup E] (u : ι → ℝ)
    (A : Matrix ι ι E) (j : ι) : weightedL1ColSum u (-A) j = weightedL1ColSum u A j := by
  simp [weightedL1ColSum_def]

@[simp, grind =] theorem weightedL1ColSum_smul [SeminormedAddCommGroup E] [SeminormedRing R]
    [Module R E] [NormSMulClass R E] (u : ι → ℝ) (c : R) (A : Matrix ι ι E) (j : ι) :
    weightedL1ColSum u (c • A) j = ‖c‖ * weightedL1ColSum u A j := by
  simp only [weightedL1ColSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (u j)⁻¹ * (u i * ‖c • A i j‖) = ‖c‖ * ((u j)⁻¹ * (u i * ‖A i j‖))
  rw [norm_smul]; ring

/-- Subadditivity of `weightedL1ColSum` for nonnegative weights `u ≥ 0`. -/
theorem weightedL1ColSum_add_le [SeminormedAddCommGroup E] {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    (A B : Matrix ι ι E) (j : ι) :
    weightedL1ColSum u (A + B) j ≤ weightedL1ColSum u A j + weightedL1ColSum u B j := by
  rw [weightedL1ColSum_def, weightedL1ColSum_def, weightedL1ColSum_def, ← mul_add,
    ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr (hu j))
  calc u i * ‖(A + B) i j‖ ≤ u i * (‖A i j‖ + ‖B i j‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le (A i j) (B i j)) (hu i)
    _ = u i * ‖A i j‖ + u i * ‖B i j‖ := mul_add _ _ _

/-- The `u`-weighted `ℓ¹` induced operator norm `sup_{j : ι} (weightedL1ColSum u A j)₊` of `A`
(evaluating to `0` when `ι` is empty). -/
@[expose]
noncomputable def weightedL1OpNorm [Norm E] (u : ι → ℝ) (A : Matrix ι ι E) : ℝ :=
  ↑(Finset.univ.sup fun j ↦ Real.toNNReal (weightedL1ColSum u A j))

/-- Definitional expansion of `Matrix.weightedL1OpNorm`. -/
theorem weightedL1OpNorm_def [Norm E] (u : ι → ℝ) (A : Matrix ι ι E) :
    weightedL1OpNorm u A = ↑(Finset.univ.sup fun j ↦ Real.toNNReal (weightedL1ColSum u A j)) := rfl

@[simp] theorem weightedL1OpNorm_nonneg [Norm E] (u : ι → ℝ) (A : Matrix ι ι E) :
    0 ≤ weightedL1OpNorm u A := NNReal.coe_nonneg _

@[simp] theorem weightedL1OpNorm_of_isEmpty [IsEmpty ι] [Norm E] (u : ι → ℝ) (A : Matrix ι ι E) :
    weightedL1OpNorm u A = 0 := by simp [weightedL1OpNorm_def]

@[simp, grind =] theorem weightedL1OpNorm_zero [SeminormedAddCommGroup E] (u : ι → ℝ) :
    weightedL1OpNorm u (0 : Matrix ι ι E) = 0 := by simp [weightedL1OpNorm_def]

@[simp, grind =] theorem weightedL1OpNorm_neg [SeminormedAddCommGroup E] (u : ι → ℝ)
    (A : Matrix ι ι E) : weightedL1OpNorm u (-A) = weightedL1OpNorm u A := by
  simp [weightedL1OpNorm_def]

/-- Every weighted column sum is bounded above by `weightedL1OpNorm u A`. -/
theorem weightedL1ColSum_le_weightedL1OpNorm [Norm E] (u : ι → ℝ) (A : Matrix ι ι E) (j : ι) :
    weightedL1ColSum u A j ≤ weightedL1OpNorm u A :=
  (Real.le_coe_toNNReal _).trans
    (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k ↦ Real.toNNReal (weightedL1ColSum u A k))
      (Finset.mem_univ j)))

/-- Upper-bound characterization: `weightedL1OpNorm u A ≤ C` iff `0 ≤ C` and every weighted column
sum is at most `C`. -/
theorem weightedL1OpNorm_le_iff [Norm E] (u : ι → ℝ) (A : Matrix ι ι E) {C : ℝ} :
    weightedL1OpNorm u A ≤ C ↔ 0 ≤ C ∧ ∀ j, weightedL1ColSum u A j ≤ C := by
  refine ⟨fun h ↦ ⟨(weightedL1OpNorm_nonneg u A).trans h, fun j ↦
    (weightedL1ColSum_le_weightedL1OpNorm u A j).trans h⟩, fun ⟨hC, hcol⟩ ↦ ?_⟩
  rw [weightedL1OpNorm_def, ← NNReal.coe_mk C hC, NNReal.coe_le_coe]
  exact Finset.sup_le fun j _ ↦ Real.toNNReal_le_iff_le_coe.mpr (hcol j)

/-- Strict upper-bound characterization: `weightedL1OpNorm u A < C` iff `0 < C` and every weighted
column sum is strictly less than `C`. -/
theorem weightedL1OpNorm_lt_iff [Norm E] (u : ι → ℝ) (A : Matrix ι ι E) {C : ℝ} :
    weightedL1OpNorm u A < C ↔ 0 < C ∧ ∀ j, weightedL1ColSum u A j < C := by
  refine ⟨fun h ↦ ⟨(weightedL1OpNorm_nonneg u A).trans_lt h, fun j ↦
    (weightedL1ColSum_le_weightedL1OpNorm u A j).trans_lt h⟩, fun ⟨hC, hcol⟩ ↦ ?_⟩
  let c : ℝ≥0 := ⟨C, hC.le⟩
  have hc0 : (0 : ℝ≥0) < c := hC
  rw [weightedL1OpNorm_def, show C = (c : ℝ) from rfl, NNReal.coe_lt_coe, Finset.sup_lt_iff hc0]
  intro j _
  rw [← NNReal.coe_lt_coe, Real.coe_toNNReal']
  exact max_lt (hcol j) hC

@[simp, grind =] theorem weightedL1OpNorm_smul [SeminormedAddCommGroup E] [SeminormedRing R]
    [Module R E] [NormSMulClass R E] (u : ι → ℝ) (c : R) (A : Matrix ι ι E) :
    weightedL1OpNorm u (c • A) = ‖c‖ * weightedL1OpNorm u A := by
  refine le_antisymm ((weightedL1OpNorm_le_iff _ _).mpr ⟨mul_nonneg (norm_nonneg c)
    (weightedL1OpNorm_nonneg u A), fun j ↦ by
      rw [weightedL1ColSum_smul]
      exact mul_le_mul_of_nonneg_left (weightedL1ColSum_le_weightedL1OpNorm u A j)
        (norm_nonneg c)⟩) ?_
  by_cases hc : ‖c‖ = 0
  · rw [hc, zero_mul]; exact weightedL1OpNorm_nonneg u _
  · have hcpos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc)
    rw [← le_div_iff₀' hcpos, weightedL1OpNorm_le_iff]
    refine ⟨div_nonneg (weightedL1OpNorm_nonneg u _) hcpos.le, fun j ↦ ?_⟩
    rw [le_div_iff₀' hcpos, ← weightedL1ColSum_smul]
    exact weightedL1ColSum_le_weightedL1OpNorm u (c • A) j

/-- When `u = 1`, `weightedL1OpNorm 1 A` equals `maxColL1Norm A`. -/
theorem weightedL1OpNorm_one_eq_maxColL1Norm [SeminormedAddCommGroup E] (A : Matrix ι ι E) :
    weightedL1OpNorm (1 : ι → ℝ) A = maxColL1Norm A :=
  le_antisymm
    ((weightedL1OpNorm_le_iff _ A).mpr ⟨maxColL1Norm_nonneg A, fun j ↦
      (weightedL1ColSum_one_eq_colL1Norm A j).symm ▸ colL1Norm_le_maxColL1Norm A j⟩)
    ((maxColL1Norm_le_iff A).mpr ⟨weightedL1OpNorm_nonneg _ A, fun j ↦
      (weightedL1ColSum_one_eq_colL1Norm A j) ▸ weightedL1ColSum_le_weightedL1OpNorm _ A j⟩)

private lemma weightedL1ColSum_one_of_ne_zero [DecidableEq ι] [SeminormedAddCommGroup E] [One E]
    [NormOneClass E] {u : ι → ℝ} {j : ι} (huj : u j ≠ 0) :
    weightedL1ColSum u (1 : Matrix ι ι E) j = 1 := by
  rw [weightedL1ColSum_def, Finset.sum_eq_single j]
  · simp [inv_mul_cancel₀ huj]
  · intro i _ hij; simp [Matrix.one_apply_ne hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- For `u > 0` and `[NormOneClass E]`, `weightedL1OpNorm u (1 : Matrix ι ι E) ≤ 1`. -/
theorem weightedL1OpNorm_one_le [DecidableEq ι] [SeminormedAddCommGroup E] [One E] [NormOneClass E]
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) : weightedL1OpNorm u (1 : Matrix ι ι E) ≤ 1 :=
  (weightedL1OpNorm_le_iff _ _).mpr
    ⟨zero_le_one, fun j ↦ (weightedL1ColSum_one_of_ne_zero (E := E) (hu j).ne').le⟩

/-- For `u > 0` on a nonempty index type with `[NormOneClass E]`,
`weightedL1OpNorm u (1 : Matrix ι ι E) = 1`. -/
theorem weightedL1OpNorm_one [DecidableEq ι] [Nonempty ι] [SeminormedAddCommGroup E] [One E]
    [NormOneClass E] {u : ι → ℝ} (hu : ∀ i, 0 < u i) :
    weightedL1OpNorm u (1 : Matrix ι ι E) = 1 := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  exact le_antisymm (weightedL1OpNorm_one_le hu)
    ((weightedL1ColSum_one_of_ne_zero (E := E) (hu j₀).ne') ▸
      weightedL1ColSum_le_weightedL1OpNorm u (1 : Matrix ι ι E) j₀)

/-- Subadditivity of `weightedL1OpNorm` for nonnegative weights `u ≥ 0`. -/
theorem weightedL1OpNorm_add_le [SeminormedAddCommGroup E] {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    (A B : Matrix ι ι E) :
    weightedL1OpNorm u (A + B) ≤ weightedL1OpNorm u A + weightedL1OpNorm u B := by
  rw [weightedL1OpNorm_le_iff]
  refine ⟨add_nonneg (weightedL1OpNorm_nonneg u A) (weightedL1OpNorm_nonneg u B), fun j ↦ ?_⟩
  exact (weightedL1ColSum_add_le hu A B j).trans
    (add_le_add (weightedL1ColSum_le_weightedL1OpNorm u A j)
      (weightedL1ColSum_le_weightedL1OpNorm u B j))

/-- Definiteness of `weightedL1OpNorm` on a normed abelian group for strictly positive weights. -/
theorem weightedL1OpNorm_eq_zero_iff [NormedAddCommGroup E] {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    {A : Matrix ι ι E} : weightedL1OpNorm u A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ext fun i j ↦ ?_, fun h ↦ by subst h; simp⟩
  have hcol_eq : weightedL1ColSum u A j = 0 := le_antisymm
    (h ▸ weightedL1ColSum_le_weightedL1OpNorm u A j)
    (weightedL1ColSum_nonneg (fun k ↦ (hu k).le) A j)
  have hsum_eq : ∑ k, u k * ‖A k j‖ = 0 := by
    have := mul_weightedL1ColSum_eq (hu j).ne' A
    rw [hcol_eq, mul_zero] at this
    exact this.symm
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_nonneg (hu k).le (norm_nonneg (A k j)))]
    at hsum_eq
  exact norm_eq_zero.mp ((mul_eq_zero.mp (hsum_eq i (Finset.mem_univ i))).resolve_left (hu i).ne')

/-- Weighted `ℓ¹` vector–matrix operator-norm bound:
`weightedL1VecNorm u (A *ᵥ x) ≤ weightedL1OpNorm u A * weightedL1VecNorm u x`. -/
theorem weightedL1VecNorm_mulVec_le [SeminormedRing K] {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (A : Matrix ι ι K) (x : ι → K) :
    weightedL1VecNorm u (A *ᵥ x) ≤ weightedL1OpNorm u A * weightedL1VecNorm u x := by
  calc weightedL1VecNorm u (A *ᵥ x)
      = ∑ i, u i * ‖∑ j, A i j * x j‖ := rfl
    _ ≤ ∑ i, u i * ∑ j, ‖A i j‖ * ‖x j‖ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _)) (hu i).le
    _ = ∑ j, weightedL1ColSum u A j * (u j * ‖x j‖) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul, ← mul_weightedL1ColSum_eq (hu j).ne' A]; ring
    _ ≤ ∑ j, weightedL1OpNorm u A * (u j * ‖x j‖) := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (weightedL1ColSum_le_weightedL1OpNorm u A j)
          (mul_nonneg (hu j).le (norm_nonneg (x j)))
    _ = weightedL1OpNorm u A * weightedL1VecNorm u x := by
        rw [← Finset.mul_sum, weightedL1VecNorm_def]

/-- Submultiplicativity of `weightedL1OpNorm` under matrix multiplication for `u > 0`. -/
theorem weightedL1OpNorm_mul_le [SeminormedRing K] {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (A B : Matrix ι ι K) :
    weightedL1OpNorm u (A * B) ≤ weightedL1OpNorm u A * weightedL1OpNorm u B := by
  rw [weightedL1OpNorm_le_iff]
  refine ⟨mul_nonneg (weightedL1OpNorm_nonneg u A) (weightedL1OpNorm_nonneg u B), fun j ↦ ?_⟩
  calc weightedL1ColSum u (A * B) j
      = (u j)⁻¹ * ∑ i, u i * ‖∑ l, A i l * B l j‖ := rfl
    _ ≤ (u j)⁻¹ * ∑ i, u i * ∑ l, ‖A i l‖ * ‖B l j‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun l _ ↦ norm_mul_le _ _)) (hu i).le)
          (inv_nonneg.mpr (hu j).le)
    _ = (u j)⁻¹ * ∑ l, weightedL1ColSum u A l * (u l * ‖B l j‖) := by
        congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul, ← mul_weightedL1ColSum_eq (hu l).ne' A]; ring
    _ ≤ (u j)⁻¹ * ∑ l, weightedL1OpNorm u A * (u l * ‖B l j‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right
          (weightedL1ColSum_le_weightedL1OpNorm u A l)
          (mul_nonneg (hu l).le (norm_nonneg (B l j)))) (inv_nonneg.mpr (hu j).le)
    _ = weightedL1OpNorm u A * weightedL1ColSum u B j := by
        rw [← Finset.mul_sum, weightedL1ColSum_def]; ring
    _ ≤ weightedL1OpNorm u A * weightedL1OpNorm u B :=
        mul_le_mul_of_nonneg_left (weightedL1ColSum_le_weightedL1OpNorm u B j)
          (weightedL1OpNorm_nonneg u A)

/-- Power submultiplicativity `weightedL1OpNorm u (A ^ k) ≤ weightedL1OpNorm u A ^ k` for `u > 0`
over a seminormed ring with `‖1‖ = 1`. -/
theorem weightedL1OpNorm_pow_le [DecidableEq ι] [SeminormedRing K] [NormOneClass K] {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) (A : Matrix ι ι K) (k : ℕ) :
    weightedL1OpNorm u (A ^ k) ≤ weightedL1OpNorm u A ^ k := by
  induction k with
  | zero => simp [weightedL1OpNorm_one_le hu]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (weightedL1OpNorm_mul_le hu (A ^ k) A).trans
      (mul_le_mul_of_nonneg_right ih (weightedL1OpNorm_nonneg u A))

/-- Operator characterization: if `0 ≤ C` and
`weightedL1VecNorm u (A *ᵥ x) ≤ C * weightedL1VecNorm u x` for all `x`, then
`weightedL1OpNorm u A ≤ C`. -/
theorem weightedL1OpNorm_le_of_mulVec_le [SeminormedRing K] [NormOneClass K] {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) (A : Matrix ι ι K) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ x : ι → K, weightedL1VecNorm u (A *ᵥ x) ≤ C * weightedL1VecNorm u x) :
    weightedL1OpNorm u A ≤ C := by
  classical
  rw [weightedL1OpNorm_le_iff]
  refine ⟨hC, fun j ↦ ?_⟩
  let e : ι → K := Pi.single j (1 : K)
  have he_norm : weightedL1VecNorm u e = u j := by simp [e]
  have hmul : A *ᵥ e = fun i ↦ A i j := by ext i; simp [e, mulVec_single]
  have hstep := hle e
  rw [hmul, he_norm, weightedL1VecNorm_def, ← mul_weightedL1ColSum_eq (hu j).ne' A,
    mul_comm C (u j)] at hstep
  exact le_of_mul_le_mul_left hstep (hu j)

private lemma exists_max_weightedL1ColSum [Nonempty ι] [SeminormedAddCommGroup E] {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) (A : Matrix ι ι E) :
    ∃ j₀ : ι, weightedL1OpNorm u A = weightedL1ColSum u A j₀ := by
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j ↦ Real.toNNReal (weightedL1ColSum u A j))
  refine ⟨j₀, ?_⟩
  have hsup : Finset.univ.sup (fun j ↦ Real.toNNReal (weightedL1ColSum u A j)) =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Real.toNNReal (weightedL1ColSum u A j)) :=
    (Finset.sup'_eq_sup Finset.univ_nonempty _).symm
  rw [weightedL1OpNorm_def, hsup, hj₀,
    Real.coe_toNNReal _ (weightedL1ColSum_nonneg (fun i ↦ (hu i).le) A j₀)]

/-- Operator norm attainment: on a nonempty index type over `[SeminormedRing K] [NormOneClass K]`,
there exists a nonzero vector `x` attaining equality in `weightedL1VecNorm_mulVec_le`. -/
theorem exists_weightedL1VecNorm_mulVec_eq_weightedL1OpNorm [Nonempty ι] [SeminormedRing K]
    [NormOneClass K] {u : ι → ℝ} (hu : ∀ i, 0 < u i) (A : Matrix ι ι K) :
    ∃ x : ι → K, x ≠ 0 ∧
      weightedL1VecNorm u (A *ᵥ x) = weightedL1OpNorm u A * weightedL1VecNorm u x := by
  classical
  obtain ⟨j₀, hop⟩ := exists_max_weightedL1ColSum hu A
  let x : ι → K := Pi.single j₀ (1 : K)
  have hx_ne : x ≠ 0 := fun h ↦ by
    have h0 : (1 : K) = 0 := by simpa [x] using congrFun h j₀
    have hnorm : ‖(1 : K)‖ = ‖(0 : K)‖ := congrArg norm h0
    rw [norm_one, norm_zero] at hnorm
    exact one_ne_zero hnorm
  refine ⟨x, hx_ne, ?_⟩
  have hmul : A *ᵥ x = fun i ↦ A i j₀ := by ext i; simp [x, mulVec_single]
  rw [hmul, weightedL1VecNorm_single, norm_one, mul_one, weightedL1VecNorm_def, hop,
    mul_comm (weightedL1ColSum u A j₀) (u j₀), mul_weightedL1ColSum_eq (hu j₀).ne' A]

/-- Unit-norm operator attainment over `[SeminormedRing K] [NormOneClass K] [NormedAlgebra ℝ K]`:
there exists `x` with `weightedL1VecNorm u x = 1` and
`weightedL1VecNorm u (A *ᵥ x) = weightedL1OpNorm u A`. -/
theorem exists_weightedL1VecNorm_eq_one_and_mulVec_eq_weightedL1OpNorm [Nonempty ι]
    [SeminormedRing K] [NormOneClass K] [NormedAlgebra ℝ K] {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (A : Matrix ι ι K) :
    ∃ x : ι → K, weightedL1VecNorm u x = 1 ∧
      weightedL1VecNorm u (A *ᵥ x) = weightedL1OpNorm u A := by
  classical
  obtain ⟨j₀, hop⟩ := exists_max_weightedL1ColSum hu A
  let x : ι → K := Pi.single j₀ ((u j₀)⁻¹ • (1 : K))
  have hnorm_elem : ‖(u j₀)⁻¹ • (1 : K)‖ = (u j₀)⁻¹ := by
    rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr (hu j₀).le)]
  refine ⟨x, by rw [weightedL1VecNorm_single, hnorm_elem, mul_inv_cancel₀ (hu j₀).ne'], ?_⟩
  have hmul : A *ᵥ x = fun i ↦ (u j₀)⁻¹ • A i j₀ := by ext i; simp [x, mulVec_single]
  rw [hmul, hop, weightedL1VecNorm_def, weightedL1ColSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hu j₀).le)]; ring

end WeightedL1OpNorm

/-! ### 3. Spectral-radius bounds, Neumann series, and left Perron optimization -/

section SpectralAndLeftPerron

variable {ι E K : Type*} [Fintype ι]

/-- **Universal weighted `ℓ¹` Perron-root bound**: for every `u > 0` and every `A : Matrix ι ι E`,
`perronRoot A.entrywiseAbs ≤ weightedL1OpNorm u A`. -/
theorem perronRoot_entrywiseAbs_le_weightedL1OpNorm [SeminormedAddCommGroup E] {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) (A : Matrix ι ι E) :
    perronRoot A.entrywiseAbs ≤ weightedL1OpNorm u A :=
  perronRoot_entrywiseAbs_le_of_pos_vecMul_le hu (weightedL1OpNorm_nonneg u A) fun j ↦
    (weightedL1ColSum_le_iff_vecMul_le (hu j) A _).mp
      (weightedL1ColSum_le_weightedL1OpNorm u A j)

/-- For a real square matrix `A` and any `u > 0`, `perronRoot A ≤ weightedL1OpNorm u A`. -/
theorem perronRoot_le_weightedL1OpNorm {u : ι → ℝ} (hu : ∀ i, 0 < u i) (A : Matrix ι ι ℝ) :
    perronRoot A ≤ weightedL1OpNorm u A :=
  (perronRoot_le_perronRoot_entrywiseAbs A).trans
    (perronRoot_entrywiseAbs_le_weightedL1OpNorm hu A)

/-- For a complex square matrix `A` and any `u > 0`,
`(spectralRadius ℂ A).toReal ≤ weightedL1OpNorm u A`. -/
theorem toReal_spectralRadius_le_weightedL1OpNorm {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (A : Matrix ι ι ℂ) : (spectralRadius ℂ A).toReal ≤ weightedL1OpNorm u A :=
  (toReal_spectralRadius_le_perronRoot_entrywiseAbs A).trans
    (perronRoot_entrywiseAbs_le_weightedL1OpNorm hu A)

private lemma isUnit_and_hasSum_pow_inv_one_sub_of_perronRoot_lt_one [DecidableEq ι]
    [NormedField K] [CompleteSpace K] {A : Matrix ι ι K}
    (hρ : perronRoot A.entrywiseAbs < 1) :
    IsUnit (1 - A) ∧ HasSum (fun k : ℕ ↦ A ^ k) (1 - A)⁻¹ := by
  have hsumL : HasSum (fun k : ℕ ↦ A.entrywiseAbs ^ k) (1 - A.entrywiseAbs)⁻¹ :=
    hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ
  have hsumm_entry : ∀ i j : ι, Summable fun k : ℕ ↦ (A ^ k) i j := fun i j ↦ by
    let eval : Matrix ι ι ℝ →+ ℝ :=
      { toFun := fun M ↦ M i j, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hLij : Summable fun k : ℕ ↦ (A.entrywiseAbs ^ k) i j :=
      hsumL.summable.map eval ((continuous_apply j).comp (continuous_apply i))
    exact hLij.of_norm_bounded fun k ↦ entrywiseAbs_pow_le A k i j
  have hsumm : Summable fun k : ℕ ↦ A ^ k :=
    Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ hsumm_entry i j
  set S := ∑' k : ℕ, A ^ k
  have hsub_lim : Tendsto (fun N : ℕ ↦ (1 : Matrix ι ι K) - A ^ N) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hsumm.tendsto_atTop_zero
  have hleft_eq : (1 - A) * S = 1 := by
    have hpart : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (1 - A) * A ^ k) =
        fun N : ℕ ↦ (1 : Matrix ι ι K) - A ^ N := funext fun N ↦ by
      simp_rw [show ∀ k : ℕ, (1 - A) * A ^ k = A ^ k - A ^ (k + 1) from
        fun k ↦ by rw [sub_mul, one_mul, pow_succ']]
      rw [Finset.sum_range_sub' (fun k ↦ A ^ k) N, pow_zero]
    exact tendsto_nhds_unique (hpart ▸ (hsumm.hasSum.mul_left (1 - A)).tendsto_sum_nat) hsub_lim
  have hright_eq : S * (1 - A) = 1 := by
    have hpart : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, A ^ k * (1 - A)) =
        fun N : ℕ ↦ (1 : Matrix ι ι K) - A ^ N := funext fun N ↦ by
      simp_rw [show ∀ k : ℕ, A ^ k * (1 - A) = A ^ k - A ^ (k + 1) from
        fun k ↦ by rw [mul_sub, mul_one, pow_succ]]
      rw [Finset.sum_range_sub' (fun k ↦ A ^ k) N, pow_zero]
    exact tendsto_nhds_unique (hpart ▸ (hsumm.hasSum.mul_right (1 - A)).tendsto_sum_nat) hsub_lim
  exact ⟨⟨⟨1 - A, S, hleft_eq, hright_eq⟩, rfl⟩,
    (Matrix.inv_eq_right_inv hleft_eq) ▸ hsumm.hasSum⟩

/-- **Weighted `ℓ¹` small-gain invertibility**: over a complete normed field, if
`weightedL1OpNorm u A < 1` for some `u > 0`, then `1 - A` is a unit. -/
theorem isUnit_one_sub_of_weightedL1OpNorm_lt_one [DecidableEq ι] [NormedField K] [CompleteSpace K]
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) {A : Matrix ι ι K} (hA : weightedL1OpNorm u A < 1) :
    IsUnit (1 - A) :=
  (isUnit_and_hasSum_pow_inv_one_sub_of_perronRoot_lt_one
    ((perronRoot_entrywiseAbs_le_weightedL1OpNorm hu A).trans_lt hA)).1

/-- **Weighted `ℓ¹` Neumann series**: over a complete normed field, if `weightedL1OpNorm u A < 1`
for some `u > 0`, then `HasSum (fun k : ℕ ↦ A ^ k) (1 - A)⁻¹`. -/
theorem hasSum_pow_inv_one_sub_of_weightedL1OpNorm_lt_one [DecidableEq ι] [NormedField K]
    [CompleteSpace K] {u : ι → ℝ} (hu : ∀ i, 0 < u i) {A : Matrix ι ι K}
    (hA : weightedL1OpNorm u A < 1) : HasSum (fun k : ℕ ↦ A ^ k) (1 - A)⁻¹ :=
  (isUnit_and_hasSum_pow_inv_one_sub_of_perronRoot_lt_one
    ((perronRoot_entrywiseAbs_le_weightedL1OpNorm hu A).trans_lt hA)).2

/-- **Irreducible left Perron attainment**: if `ι` is nonempty and `A.entrywiseAbs` is irreducible,
there exists `w > 0` with every column sum `weightedL1ColSum w A j = perronRoot A.entrywiseAbs`
and `weightedL1OpNorm w A = perronRoot A.entrywiseAbs`. -/
theorem exists_pos_weightedL1OpNorm_eq_perronRoot_of_isIrreducible [Nonempty ι]
    [SeminormedAddCommGroup E] {A : Matrix ι ι E} (hIrr : A.entrywiseAbs.IsIrreducible) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
      (∀ j, weightedL1ColSum w A j = perronRoot A.entrywiseAbs) ∧
      weightedL1OpNorm w A = perronRoot A.entrywiseAbs := by
  obtain ⟨w, hw, hwA⟩ := exists_pos_vecMul_eq_perronRoot_of_isIrreducible hIrr
  have hcol : ∀ j, weightedL1ColSum w A j = perronRoot A.entrywiseAbs := fun j ↦ by
    have hj := congrFun hwA j
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    refine le_antisymm ((weightedL1ColSum_le_iff_vecMul_le (hw j) A _).mpr hj.le) ?_
    rw [weightedL1ColSum_def, ← div_eq_inv_mul, le_div_iff₀ (hw j)]
    exact hj.ge
  exact ⟨w, hw, hcol, le_antisymm ((weightedL1OpNorm_le_iff w A).mpr
    ⟨perronRoot_nonneg _, fun j ↦ (hcol j).le⟩)
    (perronRoot_entrywiseAbs_le_weightedL1OpNorm hw A)⟩

/-- **Uniqueness of nonzero nonnegative left eigenvectors for irreducible matrices**: every nonzero
nonnegative left eigenvector `w` of an irreducible real matrix `H` is a positive scalar multiple of
any strictly positive left eigenvector `u`. -/
theorem exists_pos_eq_smul_of_vecMul_eq_smul_of_isIrreducible {H : Matrix ι ι ℝ}
    (hH : H.IsIrreducible) {u w : ι → ℝ} {r μ : ℝ} (hu : ∀ i, 0 < u i)
    (hHu : u ᵥ* H = r • u) (hw : 0 ≤ w) (hw0 : w ≠ 0) (hHw : w ᵥ* H = μ • w) :
    ∃ c : ℝ, 0 < c ∧ w = c • u := by
  rw [← mulVec_transpose] at hHu hHw
  exact hH.transpose.exists_pos_eq_smul_of_mulVec_eq_smul hu hHu hw hw0 hHw

/-- **Arbitrarily tight weighted `ℓ¹` upper bound**: for any `γ > perronRoot A.entrywiseAbs`,
there exists `u > 0` with `weightedL1ColSum u A j < γ` for all `j` and `weightedL1OpNorm u A < γ`.
-/
theorem exists_pos_weightedL1OpNorm_lt [SeminormedAddCommGroup E] (A : Matrix ι ι E) {γ : ℝ}
    (hγ : perronRoot A.entrywiseAbs < γ) :
    ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ (∀ j, weightedL1ColSum u A j < γ) ∧
      weightedL1OpNorm u A < γ := by
  obtain ⟨u, hu, huA⟩ := exists_pos_vecMul_lt_of_perronRoot_lt hγ
  have hcol : ∀ j, weightedL1ColSum u A j < γ := fun j ↦
    (weightedL1ColSum_lt_iff_vecMul_lt (hu j) A γ).mpr (huA j)
  exact ⟨u, hu, hcol,
    (weightedL1OpNorm_lt_iff u A).mpr ⟨(perronRoot_nonneg _).trans_lt hγ, hcol⟩⟩

/-- Epsilon-optimal weighted `ℓ¹` bound: for every `ε > 0`, there exists `u > 0` with
`weightedL1OpNorm u A ≤ perronRoot A.entrywiseAbs + ε`. -/
theorem exists_pos_weightedL1OpNorm_le_add [SeminormedAddCommGroup E] (A : Matrix ι ι E) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ weightedL1OpNorm u A ≤ perronRoot A.entrywiseAbs + ε := by
  obtain ⟨u, hu, _, hlt⟩ := exists_pos_weightedL1OpNorm_lt A (lt_add_of_pos_right _ hε)
  exact ⟨u, hu, hlt.le⟩

/-- **Infimal spectral-radius characterization (`IsGLB`)**: `perronRoot A.entrywiseAbs` is the
greatest lower bound of `{weightedL1OpNorm u A | ∀ i, 0 < u i}`. -/
theorem isGLB_weightedL1OpNorm_perronRoot [SeminormedAddCommGroup E] (A : Matrix ι ι E) :
    IsGLB ((fun u ↦ weightedL1OpNorm u A) '' {u : ι → ℝ | ∀ i, 0 < u i})
      (perronRoot A.entrywiseAbs) := by
  refine ⟨?_, fun b hb ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact perronRoot_entrywiseAbs_le_weightedL1OpNorm hu A
  · obtain ⟨u, hu, hle⟩ := exists_pos_weightedL1OpNorm_le_add A hε
    exact (hb ⟨u, hu, rfl⟩).trans hle

/-- **Infimal spectral-radius characterization (`sInf`)**:
`sInf ((fun u ↦ weightedL1OpNorm u A) '' {u : ι → ℝ | ∀ i, 0 < u i}) =`
`perronRoot A.entrywiseAbs`. -/
theorem sInf_weightedL1OpNorm_eq_perronRoot [SeminormedAddCommGroup E] (A : Matrix ι ι E) :
    sInf ((fun u ↦ weightedL1OpNorm u A) '' {u : ι → ℝ | ∀ i, 0 < u i}) =
      perronRoot A.entrywiseAbs :=
  (isGLB_weightedL1OpNorm_perronRoot A).sInf_eq

end SpectralAndLeftPerron

/-! ### 4. H-matrix Jacobi bridges and `Fin 2` witnesses -/

section HMatrixJacobi

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]

/-- Right-preconditioned Jacobi matrix identity: when `∀ j, A j j ≠ 0`,
`A.jacobiOffDiag * diagonal (fun j ↦ (A j j)⁻¹) = rightJacobiIter A`. -/
theorem jacobiOffDiag_mul_diagonal_inv_eq_rightJacobiIter [DivisionRing K] {A : Matrix ι ι K}
    (hd : ∀ j, A j j ≠ 0) :
    A.jacobiOffDiag * diagonal (fun j ↦ (A j j)⁻¹) = rightJacobiIter A := by
  ext i j; rw [Matrix.mul_diagonal]
  by_cases hij : i = j
  · subst hij; simp [hd i]
  · simp [hij]

/-- Column sum formula for `rightJacobiIter A` when `A j j ≠ 0`. -/
theorem weightedL1ColSum_rightJacobiIter_eq [NormedDivisionRing K] {A : Matrix ι ι K} {j : ι}
    (hdj : A j j ≠ 0) (u : ι → ℝ) :
    weightedL1ColSum u (rightJacobiIter A) j =
      (u j * ‖A j j‖)⁻¹ * ∑ i ∈ Finset.univ.erase j, u i * ‖A i j‖ := by
  rw [weightedL1ColSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    rightJacobiIter_apply_diag hdj, norm_zero, mul_zero, zero_add, mul_inv]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [rightJacobiIter_apply_ne A (Finset.mem_erase.mp hi).1, norm_mul, norm_neg, norm_inv]
  ring

/-- Column sum formula for `A.jacobiIter` under diagonal-norm weights `v i = ‖A i i‖ * u i`
when `∀ i, A i i ≠ 0`. -/
theorem weightedL1ColSum_diag_norm_jacobiIter_eq [NormedDivisionRing K] {A : Matrix ι ι K}
    (hd : ∀ i, A i i ≠ 0) (u : ι → ℝ) (j : ι) :
    weightedL1ColSum (fun i ↦ ‖A i i‖ * u i) A.jacobiIter j =
      (u j * ‖A j j‖)⁻¹ * ∑ i ∈ Finset.univ.erase j, u i * ‖A i j‖ := by
  rw [weightedL1ColSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    jacobiIter_apply_self, norm_zero, mul_zero, zero_add, mul_comm ‖A j j‖ (u j)]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [jacobiIter_apply_ne A (Finset.mem_erase.mp hi).1, norm_mul, norm_neg, norm_inv]
  have hnorm_i : ‖A i i‖ ≠ 0 := norm_ne_zero_iff.mpr (hd i)
  calc (‖A i i‖ * u i) * (‖A i i‖⁻¹ * ‖A i j‖)
      = (‖A i i‖ * ‖A i i‖⁻¹) * (u i * ‖A i j‖) := by ring
    _ = u i * ‖A i j‖ := by rw [mul_inv_cancel₀ hnorm_i, one_mul]

/-- **Duality between right and left Jacobi weighted `ℓ¹` column sums**: for `∀ i, A i i ≠ 0`,
`weightedL1ColSum u (rightJacobiIter A) j =
weightedL1ColSum (fun i ↦ ‖A i i‖ * u i) A.jacobiIter j`. -/
theorem weightedL1ColSum_rightJacobiIter_eq_weightedL1ColSum_diag_norm_jacobiIter
    [NormedDivisionRing K] {A : Matrix ι ι K} (hd : ∀ i, A i i ≠ 0) (u : ι → ℝ) (j : ι) :
    weightedL1ColSum u (rightJacobiIter A) j =
      weightedL1ColSum (fun i ↦ ‖A i i‖ * u i) A.jacobiIter j := by
  rw [weightedL1ColSum_rightJacobiIter_eq (hd j), weightedL1ColSum_diag_norm_jacobiIter_eq hd]

/-- **Duality between right and left Jacobi weighted `ℓ¹` operator norms**: for `∀ i, A i i ≠ 0`,
`weightedL1OpNorm u (rightJacobiIter A) =
weightedL1OpNorm (fun i ↦ ‖A i i‖ * u i) A.jacobiIter`. -/
theorem weightedL1OpNorm_rightJacobiIter_eq_weightedL1OpNorm_diag_norm_jacobiIter
    [NormedDivisionRing K] {A : Matrix ι ι K} (hd : ∀ i, A i i ≠ 0) (u : ι → ℝ) :
    weightedL1OpNorm u (rightJacobiIter A) =
      weightedL1OpNorm (fun i ↦ ‖A i i‖ * u i) A.jacobiIter :=
  le_antisymm
    ((weightedL1OpNorm_le_iff _ _).mpr ⟨weightedL1OpNorm_nonneg _ _, fun j ↦
      (weightedL1ColSum_rightJacobiIter_eq_weightedL1ColSum_diag_norm_jacobiIter hd u j) ▸
        weightedL1ColSum_le_weightedL1OpNorm _ _ j⟩)
    ((weightedL1OpNorm_le_iff _ _).mpr ⟨weightedL1OpNorm_nonneg _ _, fun j ↦
      (weightedL1ColSum_rightJacobiIter_eq_weightedL1ColSum_diag_norm_jacobiIter hd u j).symm ▸
        weightedL1ColSum_le_weightedL1OpNorm _ _ j⟩)

private lemma vecMul_comparisonMatrix_apply_eq_sub [SeminormedAddCommGroup K] (A : Matrix ι ι K)
    (u : ι → ℝ) (j : ι) :
    (u ᵥ* A.comparisonMatrix) j = u j * ‖A j j‖ - ∑ i ∈ Finset.univ.erase j, u i * ‖A i j‖ := by
  simp only [vecMul, dotProduct]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), comparisonMatrix_apply_self,
    sub_eq_add_neg]
  congr 1; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [comparisonMatrix_apply_ne A (Finset.mem_erase.mp hi).1, mul_neg]

/-- Equivalence between `∀ j, 0 < (u ᵥ* A.comparisonMatrix) j` and
`∀ j, weightedL1ColSum u (rightJacobiIter A) j < 1` when `∀ i, A i i ≠ 0` and `∀ i, 0 < u i`. -/
theorem vecMul_comparisonMatrix_pos_iff_weightedL1ColSum_rightJacobiIter_lt_one
    [NormedDivisionRing K] {A : Matrix ι ι K} (hd : ∀ i, A i i ≠ 0) {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) :
    (∀ j, 0 < (u ᵥ* A.comparisonMatrix) j) ↔
      ∀ j, weightedL1ColSum u (rightJacobiIter A) j < 1 := by
  refine forall_congr' fun j ↦ ?_
  have hpos : 0 < u j * ‖A j j‖ := mul_pos (hu j) (norm_pos_iff.mpr (hd j))
  rw [vecMul_comparisonMatrix_apply_eq_sub, sub_pos,
    weightedL1ColSum_rightJacobiIter_eq (hd j), ← div_eq_inv_mul, div_lt_one hpos]

/-- Equivalence between `∀ j, 0 < (u ᵥ* A.comparisonMatrix) j` and
`∀ j, weightedL1ColSum (fun i ↦ ‖A i i‖ * u i) A.jacobiIter j < 1` when `∀ i, A i i ≠ 0` and
`∀ i, 0 < u i`. -/
theorem vecMul_comparisonMatrix_pos_iff_weightedL1ColSum_diag_norm_jacobiIter_lt_one
    [NormedDivisionRing K] {A : Matrix ι ι K} (hd : ∀ i, A i i ≠ 0) {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) :
    (∀ j, 0 < (u ᵥ* A.comparisonMatrix) j) ↔
      ∀ j, weightedL1ColSum (fun i ↦ ‖A i i‖ * u i) A.jacobiIter j < 1 := by
  rw [vecMul_comparisonMatrix_pos_iff_weightedL1ColSum_rightJacobiIter_lt_one hd hu]
  exact forall_congr' fun j ↦ by
    rw [weightedL1ColSum_rightJacobiIter_eq_weightedL1ColSum_diag_norm_jacobiIter hd]

/-- Equivalence between `∀ j, 0 < (u ᵥ* A.comparisonMatrix) j` and
`weightedL1OpNorm u (rightJacobiIter A) < 1` when `∀ i, A i i ≠ 0` and `∀ i, 0 < u i`. -/
theorem vecMul_comparisonMatrix_pos_iff_weightedL1OpNorm_rightJacobiIter_lt_one
    [NormedDivisionRing K] {A : Matrix ι ι K} (hd : ∀ i, A i i ≠ 0) {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) :
    (∀ j, 0 < (u ᵥ* A.comparisonMatrix) j) ↔ weightedL1OpNorm u (rightJacobiIter A) < 1 := by
  rw [vecMul_comparisonMatrix_pos_iff_weightedL1ColSum_rightJacobiIter_lt_one hd hu,
    weightedL1OpNorm_lt_iff, and_iff_right zero_lt_one]

/-- Equivalence between `∀ j, 0 < (u ᵥ* A.comparisonMatrix) j` and
`weightedL1OpNorm (fun i ↦ ‖A i i‖ * u i) A.jacobiIter < 1` when `∀ i, A i i ≠ 0` and
`∀ i, 0 < u i`. -/
theorem vecMul_comparisonMatrix_pos_iff_weightedL1OpNorm_diag_norm_jacobiIter_lt_one
    [NormedDivisionRing K] {A : Matrix ι ι K} (hd : ∀ i, A i i ≠ 0) {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) :
    (∀ j, 0 < (u ᵥ* A.comparisonMatrix) j) ↔
      weightedL1OpNorm (fun i ↦ ‖A i i‖ * u i) A.jacobiIter < 1 := by
  rw [← weightedL1OpNorm_rightJacobiIter_eq_weightedL1OpNorm_diag_norm_jacobiIter hd u]
  exact vecMul_comparisonMatrix_pos_iff_weightedL1OpNorm_rightJacobiIter_lt_one hd hu

/-- **H-matrix sufficiency from a left-Jacobi weighted `ℓ¹` contraction**: if `∀ i, A i i ≠ 0` and
`weightedL1OpNorm v A.jacobiIter < 1` for some `v > 0`, then `A.IsHMatrix`. -/
theorem isHMatrix_of_pos_weightedL1OpNorm_jacobiIter_lt_one [NormedDivisionRing K]
    {A : Matrix ι ι K} (hd : ∀ i, A i i ≠ 0) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hnorm : weightedL1OpNorm v A.jacobiIter < 1) : A.IsHMatrix :=
  (isHMatrix_iff_diag_ne_zero_and_perronRoot_jacobiIter_lt_one A).mpr
    ⟨hd, (perronRoot_entrywiseAbs_le_weightedL1OpNorm hv A.jacobiIter).trans_lt hnorm⟩

/-- **H-matrix sufficiency from a right-Jacobi weighted `ℓ¹` contraction**: if `∀ i, A i i ≠ 0` and
`weightedL1OpNorm u (rightJacobiIter A) < 1` for some `u > 0`, then `A.IsHMatrix`. -/
theorem isHMatrix_of_pos_weightedL1OpNorm_rightJacobiIter_lt_one [NormedDivisionRing K]
    {A : Matrix ι ι K} (hd : ∀ i, A i i ≠ 0) {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hnorm : weightedL1OpNorm u (rightJacobiIter A) < 1) : A.IsHMatrix := by
  have hv : ∀ i, 0 < ‖A i i‖ * u i := fun i ↦ mul_pos (norm_pos_iff.mpr (hd i)) (hu i)
  rw [weightedL1OpNorm_rightJacobiIter_eq_weightedL1OpNorm_diag_norm_jacobiIter hd u] at hnorm
  exact isHMatrix_of_pos_weightedL1OpNorm_jacobiIter_lt_one hd hv hnorm

/-- Every H-matrix witness `u > 0` satisfying `∀ j, 0 < (u ᵥ* A.comparisonMatrix) j` makes
`weightedL1OpNorm (fun i ↦ ‖A i i‖ * u i) A.jacobiIter < 1`. -/
theorem IsHMatrix.weightedL1OpNorm_jacobiIter_lt_one_of_vecMul_pos [NormedDivisionRing K]
    {A : Matrix ι ι K} (hA : A.IsHMatrix) {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hpos : ∀ j, 0 < (u ᵥ* A.comparisonMatrix) j) :
    weightedL1OpNorm (fun i ↦ ‖A i i‖ * u i) A.jacobiIter < 1 :=
  (vecMul_comparisonMatrix_pos_iff_weightedL1OpNorm_diag_norm_jacobiIter_lt_one
    hA.diag_ne_zero hu).mp hpos

/-- Every H-matrix witness `u > 0` satisfying `∀ j, 0 < (u ᵥ* A.comparisonMatrix) j` makes
`weightedL1OpNorm u (rightJacobiIter A) < 1`. -/
theorem IsHMatrix.weightedL1OpNorm_rightJacobiIter_lt_one_of_vecMul_pos [NormedDivisionRing K]
    {A : Matrix ι ι K} (hA : A.IsHMatrix) {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hpos : ∀ j, 0 < (u ᵥ* A.comparisonMatrix) j) :
    weightedL1OpNorm u (rightJacobiIter A) < 1 :=
  (vecMul_comparisonMatrix_pos_iff_weightedL1OpNorm_rightJacobiIter_lt_one
    hA.diag_ne_zero hu).mp hpos

/-- **Weighted `ℓ¹` Jacobi contraction for H-matrices**: using `u = 1 ᵥ* A.comparisonMatrix⁻¹` and
`v i = ‖A i i‖ * u i`, both `weightedL1OpNorm u (rightJacobiIter A) < 1` and
`weightedL1OpNorm v A.jacobiIter < 1`. -/
theorem IsHMatrix.exists_pos_weightedL1OpNorm_jacobiIter_lt_one [NormedDivisionRing K]
    {A : Matrix ι ι K} (hA : A.IsHMatrix) :
    ∃ u v : ι → ℝ, (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
      weightedL1OpNorm u (rightJacobiIter A) < 1 ∧ weightedL1OpNorm v A.jacobiIter < 1 := by
  obtain ⟨hu_pos, hu_eq⟩ := hA.vecMul_one_comparisonMatrix_inv_pos
  set u := (fun _ ↦ (1 : ℝ)) ᵥ* A.comparisonMatrix⁻¹
  set v := fun i ↦ ‖A i i‖ * u i
  have hv_pos : ∀ i, 0 < v i := fun i ↦ mul_pos (norm_pos_iff.mpr (hA.diag_ne_zero i)) (hu_pos i)
  have hpos : ∀ j, 0 < (u ᵥ* A.comparisonMatrix) j := fun j ↦ by rw [hu_eq]; exact zero_lt_one
  exact ⟨u, v, hu_pos, hv_pos, hA.weightedL1OpNorm_rightJacobiIter_lt_one_of_vecMul_pos hu_pos hpos,
    hA.weightedL1OpNorm_jacobiIter_lt_one_of_vecMul_pos hu_pos hpos⟩

/-- Exact relaxed-Jacobi weighted `ℓ¹` column sum formula for any positive weight `v > 0`. -/
theorem weightedL1ColSum_relaxedJacobi_eq [NormedDivisionRing K] (A : Matrix ι ι K) (ω : K)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (j : ι) :
    weightedL1ColSum v ((1 - ω) • (1 : Matrix ι ι K) + ω • A.jacobiIter) j =
      ‖1 - ω‖ + ‖ω‖ * weightedL1ColSum v A.jacobiIter j := by
  set Hω := (1 - ω) • (1 : Matrix ι ι K) + ω • A.jacobiIter
  have hvec : (v ᵥ* Hω.entrywiseAbs) j =
      ‖1 - ω‖ * v j + ‖ω‖ * (v ᵥ* A.jacobiIter.entrywiseAbs) j := by
    rw [entrywiseAbs_relaxedJacobi_eq A ω, vecMul_add, Pi.add_apply, vecMul_smul, vecMul_smul,
      vecMul_one]
    simp
  have hmul : v j * weightedL1ColSum v Hω j =
      v j * (‖1 - ω‖ + ‖ω‖ * weightedL1ColSum v A.jacobiIter j) := by
    rw [← vecMul_entrywiseAbs_eq_mul_weightedL1ColSum (hv j).ne' Hω, hvec,
      vecMul_entrywiseAbs_eq_mul_weightedL1ColSum (hv j).ne' A.jacobiIter]
    ring
  exact mul_left_cancel₀ (hv j).ne' hmul

/-- Exact relaxed-Jacobi weighted `ℓ¹` operator norm formula on a nonempty index type for
`v > 0`. -/
theorem weightedL1OpNorm_relaxedJacobi_eq [Nonempty ι] [NormedDivisionRing K] (A : Matrix ι ι K)
    (ω : K) {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    weightedL1OpNorm v ((1 - ω) • (1 : Matrix ι ι K) + ω • A.jacobiIter) =
      ‖1 - ω‖ + ‖ω‖ * weightedL1OpNorm v A.jacobiIter := by
  set Hω := (1 - ω) • (1 : Matrix ι ι K) + ω • A.jacobiIter
  refine le_antisymm ?_ ?_
  · rw [weightedL1OpNorm_le_iff]
    refine ⟨add_nonneg (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (weightedL1OpNorm_nonneg v A.jacobiIter)), fun j ↦ ?_⟩
    rw [weightedL1ColSum_relaxedJacobi_eq A ω hv j]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (weightedL1ColSum_le_weightedL1OpNorm v A.jacobiIter j) (norm_nonneg ω)) _
  · obtain ⟨j₀, hop⟩ := exists_max_weightedL1ColSum hv A.jacobiIter
    rw [hop, ← weightedL1ColSum_relaxedJacobi_eq A ω hv j₀]
    exact weightedL1ColSum_le_weightedL1OpNorm v Hω j₀

/-- **Positive `Fin 2` separation witness**: `M = [[0, 4], [1/16, 0]]` has unweighted maximum
column `ℓ¹` norm `4 > 1`, whereas `M.entrywiseAbs` is irreducible with Perron root `1 / 2`, and
the left Perron weight `u = ![1, 8]` gives `weightedL1ColSum u M j = 1 / 2` and
`weightedL1OpNorm u M = 1 / 2 < 1`. -/
theorem exists_weightedL1OpNorm_lt_one_and_one_lt_maxColL1Norm :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℝ),
      (∀ i, 0 < u i) ∧ M.entrywiseAbs.IsIrreducible ∧
        maxColL1Norm M = 4 ∧ 1 < weightedL1OpNorm (1 : Fin 2 → ℝ) M ∧
        perronRoot M.entrywiseAbs = 1 / 2 ∧
        (∀ j, weightedL1ColSum u M j = 1 / 2) ∧
        weightedL1OpNorm u M = 1 / 2 ∧ weightedL1OpNorm u M < 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 4], ![1 / 16, 0]]
  let u : Fin 2 → ℝ := ![1, 8]
  have hu : ∀ i, 0 < u i := fun i ↦ by fin_cases i <;> norm_num [u]
  have hIrr : M.entrywiseAbs.IsIrreducible := by
    rw [isIrreducible_iff_exists_pow_pos M.entrywiseAbs_isEntrywiseNonneg]
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨2, by norm_num, by rw [sq, Matrix.mul_apply, Fin.sum_univ_two]; simp [M]⟩
    · exact ⟨1, by norm_num, by simp [M]⟩
    · exact ⟨1, by norm_num, by simp [M]⟩
    · exact ⟨2, by norm_num, by rw [sq, Matrix.mul_apply, Fin.sum_univ_two]; simp [M]⟩
  have hcol_u : ∀ j, weightedL1ColSum u M j = 1 / 2 := fun j ↦ by
    fin_cases j <;> simp [weightedL1ColSum_def, u, M, Fin.sum_univ_two] <;> norm_num
  have hop_u : weightedL1OpNorm u M = 1 / 2 := by
    refine le_antisymm ((weightedL1OpNorm_le_iff u M).mpr ⟨by norm_num, fun j ↦ (hcol_u j).le⟩)
      (by rw [← hcol_u 0]; exact weightedL1ColSum_le_weightedL1OpNorm u M 0)
  have hu_vec : M.entrywiseAbsᵀ *ᵥ u = (1 / 2 : ℝ) • u := by
    ext j; rw [mulVec_transpose]
    have hmul := mul_weightedL1ColSum_eq (hu j).ne' M
    rw [hcol_u j] at hmul
    simpa [vecMul, dotProduct, entrywiseAbs_apply, mul_comm] using hmul.symm
  have hperron : perronRoot M.entrywiseAbs = 1 / 2 := by
    rw [← perronRoot_transpose]
    exact perronRoot_eq_of_isIrreducible_mulVec hIrr.transpose (by norm_num) hu hu_vec
  have hcol0 : weightedL1ColSum (1 : Fin 2 → ℝ) M 0 = 1 / 16 := by
    simp [weightedL1ColSum_def, M, Fin.sum_univ_two]
  have hcol1 : weightedL1ColSum (1 : Fin 2 → ℝ) M 1 = 4 := by
    simp [weightedL1ColSum_def, M, Fin.sum_univ_two]
  have hop_one : weightedL1OpNorm (1 : Fin 2 → ℝ) M = 4 := by
    refine le_antisymm ((weightedL1OpNorm_le_iff _ _).mpr ⟨by norm_num, fun j ↦ ?_⟩)
      (by rw [← hcol1]; exact weightedL1ColSum_le_weightedL1OpNorm _ M 1)
    fin_cases j <;> dsimp
    · rw [hcol0]; norm_num
    · rw [hcol1]
  have hmaxCol : maxColL1Norm M = 4 := by rw [← weightedL1OpNorm_one_eq_maxColL1Norm, hop_one]
  exact ⟨M, u, hu, hIrr, hmaxCol, by rw [hop_one]; norm_num, hperron, hcol_u, hop_u,
    by rw [hop_u]; norm_num⟩

/-- **Left-vs-right Jacobi weighted `ℓ¹` separation witness**: for `A = [[1, 1], [3, 10]]`,
`A.IsHMatrix` and `u = ![4, 1]` satisfies `u ᵥ* A.comparisonMatrix = ![1, 6] > 0`. Every `u' > 0`
with `u' ᵥ* A.comparisonMatrix > 0` satisfies `3 < weightedL1OpNorm u' A.jacobiIter`, whereas
`weightedL1OpNorm u (rightJacobiIter A) = 3 / 4 < 1` and, with `v i = ‖A i i‖ * u i`,
`v = ![4, 10]` and `weightedL1OpNorm v A.jacobiIter = 3 / 4 < 1`. -/
theorem exists_isHMatrix_jacobiIter_left_vs_right_separation :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ),
      A.IsHMatrix ∧ (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
        v = (fun i ↦ ‖A i i‖ * u i) ∧ v = ![4, 10] ∧
        (∀ j, 0 < (u ᵥ* A.comparisonMatrix) j) ∧
        (∀ u' : Fin 2 → ℝ, (∀ i, 0 < u' i) → (∀ j, 0 < (u' ᵥ* A.comparisonMatrix) j) →
          3 < weightedL1OpNorm u' A.jacobiIter) ∧
        weightedL1OpNorm u (rightJacobiIter A) = 3 / 4 ∧
        weightedL1OpNorm u (rightJacobiIter A) < 1 ∧
        weightedL1OpNorm v A.jacobiIter = 3 / 4 ∧
        weightedL1OpNorm v A.jacobiIter < 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![3, 10]]
  let u : Fin 2 → ℝ := ![4, 1]
  let v : Fin 2 → ℝ := fun i ↦ ‖A i i‖ * u i
  have hA : A.IsHMatrix := by rw [isHMatrix_finTwo_iff]; norm_num [A]
  have hu : ∀ i, 0 < u i := fun i ↦ by fin_cases i <;> norm_num [u]
  have hv_eq : v = ![4, 10] := by ext i; fin_cases i <;> simp [v, u, A]
  have hv : ∀ i, 0 < v i := fun i ↦ by rw [hv_eq]; fin_cases i <;> norm_num
  have hu_pos : ∀ j, 0 < (u ᵥ* A.comparisonMatrix) j := fun j ↦ by
    fin_cases j <;> simp [vecMul, dotProduct, A, u, Fin.sum_univ_two] <;> norm_num
  have hsep : ∀ u' : Fin 2 → ℝ, (∀ i, 0 < u' i) → (∀ j, 0 < (u' ᵥ* A.comparisonMatrix) j) →
      3 < weightedL1OpNorm u' A.jacobiIter := fun u' hu' hpos' ↦ by
    have h0 := hpos' 0
    simp only [vecMul, dotProduct, Fin.sum_univ_two, comparisonMatrix_apply_self,
      comparisonMatrix_apply_ne A (by decide : (1 : Fin 2) ≠ 0)] at h0
    have hA00 : ‖A 0 0‖ = 1 := by simp [A]
    have hA10 : ‖A 1 0‖ = 3 := by simp [A]
    rw [hA00, hA10, mul_one] at h0
    have hcol1 : weightedL1ColSum u' A.jacobiIter 1 = u' 0 / u' 1 := by
      rw [weightedL1ColSum_def, Fin.sum_univ_two, jacobiIter_apply_ne A (by decide),
        jacobiIter_apply_self]
      have h00 : A 0 0 = 1 := by simp [A]
      have h01 : A 0 1 = 1 := by simp [A]
      simp [h00, h01, div_eq_inv_mul]
    exact (by rw [hcol1, lt_div_iff₀ (hu' 1)]; linarith :
      3 < weightedL1ColSum u' A.jacobiIter 1).trans_le
      (weightedL1ColSum_le_weightedL1OpNorm u' A.jacobiIter 1)
  have hR : weightedL1OpNorm u (rightJacobiIter A) = 3 / 4 := by
    have hcol0 : weightedL1ColSum u (rightJacobiIter A) 0 = 3 / 4 := by
      simp [weightedL1ColSum_def, Fin.sum_univ_two, A, u]; norm_num
    have hcol1 : weightedL1ColSum u (rightJacobiIter A) 1 = 2 / 5 := by
      simp [weightedL1ColSum_def, Fin.sum_univ_two, A, u]; norm_num
    refine le_antisymm ((weightedL1OpNorm_le_iff _ _).mpr ⟨by norm_num, fun j ↦ ?_⟩)
      (by rw [← hcol0]; exact weightedL1ColSum_le_weightedL1OpNorm u _ 0)
    fin_cases j <;> dsimp
    · rw [hcol0]
    · rw [hcol1]; norm_num
  have hL : weightedL1OpNorm v A.jacobiIter = 3 / 4 := by
    rw [← weightedL1OpNorm_rightJacobiIter_eq_weightedL1OpNorm_diag_norm_jacobiIter
      hA.diag_ne_zero u, hR]
  exact ⟨A, u, v, hA, hu, hv, rfl, hv_eq, hu_pos, hsep, hR, by rw [hR]; norm_num, hL,
    by rw [hL]; norm_num⟩

end HMatrixJacobi

end Matrix


