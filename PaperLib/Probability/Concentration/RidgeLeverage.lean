module

public import PaperLib.Probability.Concentration.LeverageScoreSampling

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Ridge Leverage Scores, Rank-One Optimality Identities, and Subspace Sketching

For a real matrix `X : Matrix n d ℝ` and regularization parameter `lam : ℝ`, this module develops
the ridge-regularized Gram matrix `ridgeGram X lam = Xᵀ * X + lam • 1`, ridge leverage scores
`ridgeLeverageScore X lam i`, statistical dimension `statDim X lam`, leave-one-out determinant
identities, D-optimality (`log det`) and A-optimality (`trace (A⁻¹)`) rank-one increments,
variational optimality and ellipsoid-norm contraction of ridge regression, shifted-PSD Matrix
Chernoff Loewner subspace embeddings (`(1 ± eps) • ridgeGram X lam`), `Fin 2` non-vacuity
witnesses, and a coupon-collector counterexample refuting additive sample complexity.

## Main declarations
- `Matrix.ridgeGram`, `Matrix.ridgeGram_def`, `Matrix.ridgeGram_zero`, `Matrix.isSymm_ridgeGram`,
  `Matrix.isHermitian_ridgeGram`, `Matrix.posDef_ridgeGram`, `Matrix.smul_one_le_ridgeGram`
- `Matrix.ridgeLeverageScore`, `Matrix.ridgeLeverageScore_def`, `Matrix.ridgeLeverageScore_zero`,
  `Matrix.statDim`, `Matrix.statDim_def`, `Matrix.statDim_zero`,
  `Matrix.sum_ridgeLeverageScore_eq_trace`, `Matrix.statDim_eq_card_sub_trace`,
  `Matrix.ridgeGramExcept`, `Matrix.ridgeGramExcept_def`, `Matrix.ridgeGramExcept_add_vecMulVec`,
  `Matrix.posDef_ridgeGramExcept`, `Matrix.one_sub_ridgeLeverageScore_eq_det_div`,
  `Matrix.ridgeLeverageScore_nonneg`, `Matrix.ridgeLeverageScore_pos_iff`,
  `Matrix.ridgeLeverageScore_lt_one`, `Matrix.statDim_nonneg`, `Matrix.statDim_pos_iff`,
  `Matrix.statDim_lt_card`, `Matrix.statDim_le_card`
- `Matrix.log_det_add_vecMulVec_sub`, `Matrix.log_det_add_vecMulVec_sub_nonneg`,
  `Matrix.log_det_add_vecMulVec_sub_pos`, `Matrix.trace_inv_add_vecMulVec_sub`,
  `Matrix.trace_inv_add_vecMulVec_sub_nonpos`, `Matrix.trace_inv_add_vecMulVec_sub_neg`
- `Matrix.ellipsoidNorm`, `Matrix.ellipsoidNorm_def`, `Matrix.ellipsoidNorm_zero`,
  `Matrix.ellipsoidNorm_sq`, `Matrix.ridgeObj`, `Matrix.ridgeObj_def`,
  `Matrix.ridgeObj_sub_eq_half_ellipsoidNorm_sq`, `Matrix.isMinOn_ridgeObj`,
  `Matrix.ridgeMinimizer_realizable_eq`, `Matrix.ellipsoidNorm_ridgeMinimizer_le`
- `Matrix.ridgeLeveragePMF`, `Matrix.ridgeLeveragePMF_apply`, `Matrix.ridgeLeveragePMF_toReal`,
  `Matrix.ridgeLeverageProductMeasure`, `Matrix.ridgeLeverageProductMeasure_def`,
  `Matrix.ridgeLeverageProductMeasure_isProbabilityMeasure`, `Matrix.samplingMatrix`,
  `Matrix.samplingMatrix_def`, `Matrix.samplingMatrix_apply`, `Matrix.sketchWeightMatrix`,
  `Matrix.sketchWeightMatrix_def`, `Matrix.sketchWeightMatrix_apply`,
  `Matrix.sketchWeightMatrix_mul_samplingMatrix`, `Matrix.probReal_ridgeGram_sketch_loewner`,
  `Matrix.probReal_ridgeGram_sketch_loewner_of_ge_log`,
  `Matrix.probReal_ridgeGram_sketch_loewner_of_statDim_ge_one`
- `Matrix.ridgeLeverage_witness_fin_two`, `Matrix.not_ridgeLeverage_additive_sample_complexity`

## References

* Rodrigo Mendoza-Smith, *Geometric Data Valuation via Leverage Scores*, arXiv:2511.02100 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder

namespace Matrix

/-! ### 1. Ridge Gram, Ridge Leverage Scores, and Statistical Dimension -/

section RidgeLeverageBasics

private lemma dotProduct_mulVec_nonneg_of_posSemidef {d : Type*} [Fintype d]
    {A : Matrix d d ℝ} (hA : A.PosSemidef) (x : d → ℝ) : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  simpa using hA.re_dotProduct_nonneg x

private lemma dotProduct_mulVec_pos_of_posDef {d : Type*} [Fintype d]
    {A : Matrix d d ℝ} (hA : A.PosDef) {x : d → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ (A *ᵥ x) := by
  simpa using hA.re_dotProduct_pos hx

private lemma posSemidef_inv_of_posSemidef {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.PosSemidef) : A⁻¹.PosSemidef := by
  by_cases hdet : A.det = 0
  · rw [nonsing_inv_apply_not_isUnit A (by simp [hdet])]
    exact PosSemidef.zero
  · exact (hA.posDef_iff_det_ne_zero.mpr hdet).inv.posSemidef

private lemma transpose_mul_self_eq_sum_vecMulVec {n d : Type*} [Fintype n]
    (X : Matrix n d ℝ) : Xᵀ * X = ∑ k : n, vecMulVec (X k) (X k) := by
  ext a b
  simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]

private lemma mulVec_vecMulVec_self {d : Type*} [Fintype d] (u x : d → ℝ) :
    vecMulVec u u *ᵥ x = (u ⬝ᵥ x) • u := by
  ext a
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm (∑ i, u i * x i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma single_dotProduct_mulVec_single {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) (j : d) :
    Pi.single j (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single j (1 : ℝ)) = A j j := by
  simp only [dotProduct, mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

variable {n d : Type*} [Fintype n] [DecidableEq d]

/-- The ridge-regularized Gram matrix `Xᵀ * X + lam • 1` of `X : Matrix n d ℝ` with
regularization parameter `lam : ℝ`. -/
def ridgeGram (X : Matrix n d ℝ) (lam : ℝ) : Matrix d d ℝ :=
  Xᵀ * X + lam • (1 : Matrix d d ℝ)

/-- Definitional unfolding of `Matrix.ridgeGram`. -/
lemma ridgeGram_def (X : Matrix n d ℝ) (lam : ℝ) :
    ridgeGram X lam = Xᵀ * X + lam • (1 : Matrix d d ℝ) := rfl

@[simp, grind =]
lemma ridgeGram_zero (lam : ℝ) :
    ridgeGram (0 : Matrix n d ℝ) lam = lam • (1 : Matrix d d ℝ) := by
  simp [ridgeGram_def]

/-- The ridge Gram matrix `ridgeGram X lam` is symmetric for every `X` and `lam`. -/
theorem isSymm_ridgeGram (X : Matrix n d ℝ) (lam : ℝ) :
    (ridgeGram X lam).IsSymm := by
  ext i j
  simp [ridgeGram_def, Matrix.mul_apply, Matrix.one_apply, eq_comm, mul_comm]

/-- The ridge Gram matrix `ridgeGram X lam` is Hermitian for every `X` and `lam`. -/
theorem isHermitian_ridgeGram (X : Matrix n d ℝ) (lam : ℝ) :
    (ridgeGram X lam).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_ridgeGram X lam)

/-- The leave-one-out ridge Gram matrix excluding row `i : n`. -/
def ridgeGramExcept [DecidableEq n] (X : Matrix n d ℝ) (lam : ℝ) (i : n) : Matrix d d ℝ :=
  (∑ k ∈ Finset.univ.erase i, vecMulVec (X k) (X k)) + lam • (1 : Matrix d d ℝ)

/-- Definitional unfolding of `Matrix.ridgeGramExcept`. -/
lemma ridgeGramExcept_def [DecidableEq n] (X : Matrix n d ℝ) (lam : ℝ) (i : n) :
    ridgeGramExcept X lam i =
      (∑ k ∈ Finset.univ.erase i, vecMulVec (X k) (X k)) + lam • (1 : Matrix d d ℝ) := rfl

/-- Adding the rank-one outer product `vecMulVec (X i) (X i)` to `ridgeGramExcept X lam i`
recovers `ridgeGram X lam`. -/
theorem ridgeGramExcept_add_vecMulVec [DecidableEq n] (X : Matrix n d ℝ) (lam : ℝ) (i : n) :
    ridgeGramExcept X lam i + vecMulVec (X i) (X i) = ridgeGram X lam := by
  rw [ridgeGramExcept_def, ridgeGram_def, transpose_mul_self_eq_sum_vecMulVec]
  have hsum : vecMulVec (X i) (X i) + ∑ k ∈ Finset.univ.erase i, vecMulVec (X k) (X k) =
      ∑ k : n, vecMulVec (X k) (X k) :=
    Finset.add_sum_erase Finset.univ (fun k ↦ vecMulVec (X k) (X k)) (Finset.mem_univ i)
  rw [← hsum]
  abel

section FinitePosDef

variable [Finite d]

/-- For strictly positive regularization `0 < lam`, `ridgeGram X lam` is positive definite. -/
theorem posDef_ridgeGram (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (ridgeGram X lam).PosDef := by
  let _ : Fintype d := Fintype.ofFinite d
  rw [ridgeGram_def, add_comm]
  refine (PosDef.one.smul hlam).add_posSemidef ?_
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X

/-- For every regularization parameter `lam : ℝ`, `lam • 1 ≤ ridgeGram X lam` in Loewner order. -/
theorem smul_one_le_ridgeGram (X : Matrix n d ℝ) (lam : ℝ) :
    lam • (1 : Matrix d d ℝ) ≤ ridgeGram X lam := by
  let _ : Fintype d := Fintype.ofFinite d
  have hpsd : (Xᵀ * X).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
  rw [Matrix.le_iff, ridgeGram_def, add_sub_cancel_right]
  exact hpsd

/-- For `0 < lam`, the leave-one-out ridge Gram matrix `ridgeGramExcept X lam i` is positive
definite. -/
theorem posDef_ridgeGramExcept [DecidableEq n] (X : Matrix n d ℝ) {lam : ℝ}
    (hlam : 0 < lam) (i : n) : (ridgeGramExcept X lam i).PosDef := by
  let _ : Fintype d := Fintype.ofFinite d
  rw [ridgeGramExcept_def, add_comm]
  refine (PosDef.one.smul hlam).add_posSemidef ?_
  exact Finset.sum_induction (fun k ↦ vecMulVec (X k) (X k)) PosSemidef
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero fun k _ ↦ by
      simpa only [star_trivial] using posSemidef_vecMulVec_self_star (X k)

end FinitePosDef

variable [Fintype d]

/-- The `i`-th ridge leverage score `X i ⬝ᵥ ((ridgeGram X lam)⁻¹ *ᵥ X i)` of `X : Matrix n d ℝ`
at regularization `lam : ℝ`. -/
def ridgeLeverageScore (X : Matrix n d ℝ) (lam : ℝ) (i : n) : ℝ :=
  X i ⬝ᵥ ((ridgeGram X lam)⁻¹ *ᵥ X i)

/-- Definitional unfolding of `Matrix.ridgeLeverageScore`. -/
lemma ridgeLeverageScore_def (X : Matrix n d ℝ) (lam : ℝ) (i : n) :
    ridgeLeverageScore X lam i = X i ⬝ᵥ ((ridgeGram X lam)⁻¹ *ᵥ X i) := rfl

@[simp, grind =]
lemma ridgeLeverageScore_zero (lam : ℝ) (i : n) :
    ridgeLeverageScore (0 : Matrix n d ℝ) lam i = 0 := by
  rw [ridgeLeverageScore_def]
  change (0 : d → ℝ) ⬝ᵥ ((ridgeGram (0 : Matrix n d ℝ) lam)⁻¹ *ᵥ (0 : d → ℝ)) = 0
  simp

/-- The statistical dimension (effective dimension) `∑ i : n, ridgeLeverageScore X lam i`
of `X : Matrix n d ℝ` at regularization `lam : ℝ`. -/
def statDim (X : Matrix n d ℝ) (lam : ℝ) : ℝ :=
  ∑ i : n, ridgeLeverageScore X lam i

/-- Definitional unfolding of `Matrix.statDim`. -/
lemma statDim_def (X : Matrix n d ℝ) (lam : ℝ) :
    statDim X lam = ∑ i : n, ridgeLeverageScore X lam i := rfl

@[simp, grind =]
lemma statDim_zero (lam : ℝ) : statDim (0 : Matrix n d ℝ) lam = 0 := by
  simp [statDim_def]

/-- The statistical dimension equals `((ridgeGram X lam)⁻¹ * (Xᵀ * X)).trace`. -/
theorem sum_ridgeLeverageScore_eq_trace (X : Matrix n d ℝ) (lam : ℝ) :
    statDim X lam = ((ridgeGram X lam)⁻¹ * (Xᵀ * X)).trace := by
  simp only [statDim_def, ridgeLeverageScore_def, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, dotProduct, mulVec, transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For `0 < lam`, `statDim X lam = Fintype.card d - lam * (ridgeGram X lam)⁻¹.trace`. -/
theorem statDim_eq_card_sub_trace (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam) :
    statDim X lam = (Fintype.card d : ℝ) - lam * (ridgeGram X lam)⁻¹.trace := by
  rw [sum_ridgeLeverageScore_eq_trace]
  have hdet : (ridgeGram X lam).det ≠ 0 := (posDef_ridgeGram X hlam).det_pos.ne'
  have htr := trace_inv_mul_sub_self hdet (Xᵀ * X)
  have hsub : Xᵀ * X - ridgeGram X lam = -(lam • (1 : Matrix d d ℝ)) := by
    rw [ridgeGram_def]
    abel
  rw [hsub, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one, trace_neg, trace_smul,
    smul_eq_mul] at htr
  linarith

/-- For `0 < lam`, `1 - ridgeLeverageScore X lam i` equals the determinant ratio
`(ridgeGramExcept X lam i).det / (ridgeGram X lam).det`. -/
theorem one_sub_ridgeLeverageScore_eq_det_div [DecidableEq n] (X : Matrix n d ℝ)
    {lam : ℝ} (hlam : 0 < lam) (i : n) :
    1 - ridgeLeverageScore X lam i =
      (ridgeGramExcept X lam i).det / (ridgeGram X lam).det := by
  set A₀ := ridgeGramExcept X lam i
  set x := X i
  have hA₀ : A₀.PosDef := posDef_ridgeGramExcept X hlam i
  have hadd : A₀ + vecMulVec x x = ridgeGram X lam := ridgeGramExcept_add_vecMulVec X lam i
  have hdet : (ridgeGram X lam).det = A₀.det * (1 + x ⬝ᵥ (A₀⁻¹ *ᵥ x)) := by
    rw [← hadd]
    exact det_add_vecMulVec_eq_mul hA₀.isUnit x x
  set s : ℝ := x ⬝ᵥ (A₀⁻¹ *ᵥ x)
  have hs0 : 0 ≤ s := dotProduct_mulVec_nonneg_of_posSemidef hA₀.inv.posSemidef x
  have hs1 : 0 < 1 + s := by linarith
  have hsym : x ᵥ* A₀⁻¹ = A₀⁻¹ *ᵥ x := by
    have hT : (A₀⁻¹)ᵀ = A₀⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, isHermitian_iff_isSymm.mp hA₀.isHermitian]
    rw [← mulVec_transpose, hT]
  have hlev : ridgeLeverageScore X lam i = s - (1 + s)⁻¹ * (s * s) := by
    rw [ridgeLeverageScore_def, ← hadd]
    have hinv := PosDef.inv_add_vecMulVec_self_star hA₀ x
    simp only [star_trivial] at hinv
    rw [hinv, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hsym, mulVec_vecMulVec_self, dotProduct_smul, smul_eq_mul, dotProduct_comm (A₀⁻¹ *ᵥ x) x]
  rw [hlev, hdet]
  have hdet0 : A₀.det ≠ 0 := hA₀.det_pos.ne'
  field_simp [hs1.ne', hdet0]
  ring

/-- For `0 ≤ lam`, every ridge leverage score is nonnegative. -/
theorem ridgeLeverageScore_nonneg (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (i : n) :
    0 ≤ ridgeLeverageScore X lam i := by
  have hXX : (Xᵀ * X).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
  have hpsd : (ridgeGram X lam).PosSemidef := by
    rw [ridgeGram_def]
    exact hXX.add (PosSemidef.one.smul hlam)
  exact dotProduct_mulVec_nonneg_of_posSemidef (posSemidef_inv_of_posSemidef hpsd) (X i)

/-- For `0 < lam`, `0 < ridgeLeverageScore X lam i` if and only if row `X i` is nonzero. -/
theorem ridgeLeverageScore_pos_iff (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam) (i : n) :
    0 < ridgeLeverageScore X lam i ↔ X i ≠ 0 := by
  constructor
  · intro hpos h0
    rw [ridgeLeverageScore_def, h0, mulVec_zero, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hne
    exact dotProduct_mulVec_pos_of_posDef (posDef_ridgeGram X hlam).inv hne

/-- For `0 < lam`, every ridge leverage score is strictly less than `1`. -/
theorem ridgeLeverageScore_lt_one (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam) (i : n) :
    ridgeLeverageScore X lam i < 1 := by
  classical
  have hsub : 0 < 1 - ridgeLeverageScore X lam i := by
    rw [one_sub_ridgeLeverageScore_eq_det_div X hlam i]
    exact div_pos (posDef_ridgeGramExcept X hlam i).det_pos (posDef_ridgeGram X hlam).det_pos
  linarith

/-- For `0 ≤ lam`, the statistical dimension `statDim X lam` is nonnegative. -/
theorem statDim_nonneg (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ statDim X lam :=
  Finset.sum_nonneg fun i _ ↦ ridgeLeverageScore_nonneg X hlam i

/-- For `0 < lam`, `0 < statDim X lam` if and only if `X ≠ 0`. -/
theorem statDim_pos_iff (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam) :
    0 < statDim X lam ↔ X ≠ 0 := by
  rw [statDim_def, Finset.sum_pos_iff_of_nonneg (fun i _ ↦ ridgeLeverageScore_nonneg X hlam.le i)]
  simp_rw [Finset.mem_univ, true_and, ridgeLeverageScore_pos_iff X hlam]
  exact ⟨fun ⟨i, hi⟩ h0 ↦ hi (by rw [h0]; rfl), fun h0 ↦ by
    by_contra hall
    push Not at hall
    exact h0 (Matrix.ext fun i j ↦ congrFun (hall i) j)⟩

/-- For `0 < lam` and nonempty `d`, `statDim X lam` is strictly less than `Fintype.card d`. -/
theorem statDim_lt_card (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam) [Nonempty d] :
    statDim X lam < Fintype.card d := by
  rw [statDim_eq_card_sub_trace X hlam]
  have hinv : (ridgeGram X lam)⁻¹.PosDef := (posDef_ridgeGram X hlam).inv
  have htr : 0 < (ridgeGram X lam)⁻¹.trace := by
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨Classical.arbitrary d, Finset.mem_univ _, ?_⟩
    · have hq := dotProduct_mulVec_nonneg_of_posSemidef hinv.posSemidef (Pi.single j (1 : ℝ))
      rwa [single_dotProduct_mulVec_single] at hq
    · have hne : (Pi.single (Classical.arbitrary d) (1 : ℝ) : d → ℝ) ≠ 0 := fun h ↦ by
        have h0 := congrFun h (Classical.arbitrary d)
        simp at h0
      have hq := dotProduct_mulVec_pos_of_posDef hinv hne
      rwa [single_dotProduct_mulVec_single] at hq
  linarith [mul_pos hlam htr]

/-- For `0 < lam`, `statDim X lam` is at most `Fintype.card d`. -/
theorem statDim_le_card (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam) :
    statDim X lam ≤ Fintype.card d := by
  by_cases hd : Nonempty d
  · exact (statDim_lt_card X hlam).le
  · rw [not_nonempty_iff] at hd
    have hX : X = 0 := Matrix.ext fun i j ↦ False.elim (hd.false j)
    simp [hX]

end RidgeLeverageBasics

/-! ### 2. D-Optimality and A-Optimality Rank-One Increments -/

section RankOneOptimality

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **D-optimality rank-one log-determinant increment**: for positive-definite `A`,
`Real.log (A + vecMulVec x x).det - Real.log A.det = Real.log (1 + x ⬝ᵥ (A⁻¹ *ᵥ x))`. -/
theorem log_det_add_vecMulVec_sub {A : Matrix d d ℝ} (hA : A.PosDef) (x : d → ℝ) :
    Real.log (A + vecMulVec x x).det - Real.log A.det =
      Real.log (1 + x ⬝ᵥ (A⁻¹ *ᵥ x)) := by
  have hs : 0 ≤ x ⬝ᵥ (A⁻¹ *ᵥ x) := dotProduct_mulVec_nonneg_of_posSemidef hA.inv.posSemidef x
  have h1s : 0 < 1 + x ⬝ᵥ (A⁻¹ *ᵥ x) := by linarith
  rw [det_add_vecMulVec_eq_mul hA.isUnit x x, Real.log_mul hA.det_pos.ne' h1s.ne',
    add_sub_cancel_left]

/-- Adding a symmetric rank-one outer product `vecMulVec x x` to a positive-definite matrix `A`
does not decrease `Real.log det`. -/
theorem log_det_add_vecMulVec_sub_nonneg {A : Matrix d d ℝ} (hA : A.PosDef) (x : d → ℝ) :
    0 ≤ Real.log (A + vecMulVec x x).det - Real.log A.det := by
  rw [log_det_add_vecMulVec_sub hA x]
  have hs : 0 ≤ x ⬝ᵥ (A⁻¹ *ᵥ x) := dotProduct_mulVec_nonneg_of_posSemidef hA.inv.posSemidef x
  exact Real.log_nonneg (by linarith)

/-- Adding `vecMulVec x x` for `x ≠ 0` to positive-definite `A` strictly increases
`Real.log det`. -/
theorem log_det_add_vecMulVec_sub_pos {A : Matrix d d ℝ} (hA : A.PosDef) {x : d → ℝ}
    (hx : x ≠ 0) : 0 < Real.log (A + vecMulVec x x).det - Real.log A.det := by
  rw [log_det_add_vecMulVec_sub hA x]
  have hs : 0 < x ⬝ᵥ (A⁻¹ *ᵥ x) := dotProduct_mulVec_pos_of_posDef hA.inv hx
  exact Real.log_pos (by linarith)

/-- **A-optimality rank-one inverse-trace increment**: for positive-definite `A`,
`(A + vecMulVec x x)⁻¹.trace - A⁻¹.trace =
  -(((A⁻¹ *ᵥ x) ⬝ᵥ (A⁻¹ *ᵥ x)) / (1 + x ⬝ᵥ (A⁻¹ *ᵥ x)))`. -/
theorem trace_inv_add_vecMulVec_sub {A : Matrix d d ℝ} (hA : A.PosDef) (x : d → ℝ) :
    (A + vecMulVec x x)⁻¹.trace - A⁻¹.trace =
      -(((A⁻¹ *ᵥ x) ⬝ᵥ (A⁻¹ *ᵥ x)) / (1 + x ⬝ᵥ (A⁻¹ *ᵥ x))) := by
  have hinv := PosDef.inv_add_vecMulVec_self_star hA x
  simp only [star_trivial] at hinv
  have hsym : x ᵥ* A⁻¹ = A⁻¹ *ᵥ x := by
    have hT : (A⁻¹)ᵀ = A⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, isHermitian_iff_isSymm.mp hA.isHermitian]
    rw [← mulVec_transpose, hT]
  rw [hinv, trace_sub, sub_sub_cancel_left, trace_smul, smul_eq_mul, trace_vecMulVec, hsym,
    inv_mul_eq_div]

/-- Adding a symmetric rank-one outer product `vecMulVec x x` to positive-definite `A` does
not increase the inverse trace `trace (A⁻¹)`. -/
theorem trace_inv_add_vecMulVec_sub_nonpos {A : Matrix d d ℝ} (hA : A.PosDef) (x : d → ℝ) :
    (A + vecMulVec x x)⁻¹.trace - A⁻¹.trace ≤ 0 := by
  rw [trace_inv_add_vecMulVec_sub hA x, neg_nonpos]
  have hnum : 0 ≤ (A⁻¹ *ᵥ x) ⬝ᵥ (A⁻¹ *ᵥ x) := dotProduct_self_star_nonneg (A⁻¹ *ᵥ x)
  have hden : 0 < 1 + x ⬝ᵥ (A⁻¹ *ᵥ x) := by
    linarith [dotProduct_mulVec_nonneg_of_posSemidef hA.inv.posSemidef x]
  exact div_nonneg hnum hden.le

/-- Adding `vecMulVec x x` for `x ≠ 0` to positive-definite `A` strictly decreases
`trace (A⁻¹)`. -/
theorem trace_inv_add_vecMulVec_sub_neg {A : Matrix d d ℝ} (hA : A.PosDef) {x : d → ℝ}
    (hx : x ≠ 0) : (A + vecMulVec x x)⁻¹.trace - A⁻¹.trace < 0 := by
  rw [trace_inv_add_vecMulVec_sub hA x, neg_lt_zero]
  have hne : A⁻¹ *ᵥ x ≠ 0 := fun h0 ↦ hx (by
    have hmul := congrArg (A *ᵥ ·) h0
    rwa [mulVec_mulVec, mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
      one_mulVec, mulVec_zero] at hmul)
  have hnum : 0 < (A⁻¹ *ᵥ x) ⬝ᵥ (A⁻¹ *ᵥ x) := by
    obtain ⟨j, hj⟩ : ∃ j : d, (A⁻¹ *ᵥ x) j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg _)
      ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
  have hden : 0 < 1 + x ⬝ᵥ (A⁻¹ *ᵥ x) := by
    linarith [dotProduct_mulVec_nonneg_of_posSemidef hA.inv.posSemidef x]
  exact div_pos hnum hden

end RankOneOptimality

/-! ### 3. Ridge Quadratic Objective, Variational Optimality, and Contraction -/

section VariationalOptimality

variable {n d : Type*} [Fintype d]

/-- The matrix ellipsoid seminorm `√(v ⬝ᵥ (A *ᵥ v))` induced by `A : Matrix d d ℝ`. -/
def ellipsoidNorm (A : Matrix d d ℝ) (v : d → ℝ) : ℝ :=
  Real.sqrt (v ⬝ᵥ (A *ᵥ v))

/-- Definitional unfolding of `Matrix.ellipsoidNorm`. -/
lemma ellipsoidNorm_def (A : Matrix d d ℝ) (v : d → ℝ) :
    ellipsoidNorm A v = Real.sqrt (v ⬝ᵥ (A *ᵥ v)) := rfl

@[simp, grind =]
lemma ellipsoidNorm_zero (A : Matrix d d ℝ) : ellipsoidNorm A 0 = 0 := by
  simp [ellipsoidNorm_def]

/-- For positive-semidefinite `A`, `ellipsoidNorm A v ^ 2 = v ⬝ᵥ (A *ᵥ v)`. -/
theorem ellipsoidNorm_sq {A : Matrix d d ℝ} (hA : A.PosSemidef) (v : d → ℝ) :
    ellipsoidNorm A v ^ 2 = v ⬝ᵥ (A *ᵥ v) := by
  rw [ellipsoidNorm_def, Real.sq_sqrt (dotProduct_mulVec_nonneg_of_posSemidef hA v)]

/-- The ridge-regularized least-squares objective
`(1 / 2) * ‖X *ᵥ theta - y‖₂² + (lam / 2) * ‖theta‖₂²`. -/
def ridgeObj [Fintype n] (X : Matrix n d ℝ) (y : n → ℝ) (lam : ℝ) (theta : d → ℝ) : ℝ :=
  (1 / 2) * ((X *ᵥ theta - y) ⬝ᵥ (X *ᵥ theta - y)) + (lam / 2) * (theta ⬝ᵥ theta)

/-- Definitional unfolding of `Matrix.ridgeObj`. -/
lemma ridgeObj_def [Fintype n] (X : Matrix n d ℝ) (y : n → ℝ) (lam : ℝ) (theta : d → ℝ) :
    ridgeObj X y lam theta =
      (1 / 2) * ((X *ᵥ theta - y) ⬝ᵥ (X *ᵥ theta - y)) + (lam / 2) * (theta ⬝ᵥ theta) := rfl

variable [Fintype n] [DecidableEq d]

private lemma lam_mul_dotProduct_inv_ridgeGram_le (X : Matrix n d ℝ) {lam : ℝ}
    (hlam : 0 < lam) (v : d → ℝ) :
    lam * (v ⬝ᵥ ((ridgeGram X lam)⁻¹ *ᵥ v)) ≤ v ⬝ᵥ v := by
  set w := (ridgeGram X lam)⁻¹ *ᵥ v
  have hdet : (ridgeGram X lam).det ≠ 0 := (posDef_ridgeGram X hlam).det_pos.ne'
  have hv : v = (Xᵀ * X) *ᵥ w + lam • w := by
    have hAw : ridgeGram X lam *ᵥ w = v := by
      rw [mulVec_mulVec, mul_nonsing_inv (ridgeGram X lam) (isUnit_iff_ne_zero.mpr hdet),
        one_mulVec]
    rw [← hAw, ridgeGram_def, add_mulVec, smul_mulVec, one_mulVec]
  set u := (Xᵀ * X) *ᵥ w
  have huw : 0 ≤ u ⬝ᵥ w := by
    dsimp only [u]
    rw [← mulVec_mulVec, dotProduct_comm, dotProduct_transpose_mulVec X w (X *ᵥ w)]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((X *ᵥ w) i)
  have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (u j)
  have hdiff : v ⬝ᵥ v - lam * (v ⬝ᵥ w) = u ⬝ᵥ u + lam * (u ⬝ᵥ w) := by
    rw [hv]
    simp_rw [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm w u]
    ring
  linarith [mul_nonneg hlam.le huw]

private lemma ridgeObj_expand (X : Matrix n d ℝ) (y : n → ℝ) (lam : ℝ) (theta : d → ℝ) :
    ridgeObj X y lam theta =
      (1 / 2) * (theta ⬝ᵥ (ridgeGram X lam *ᵥ theta)) -
        theta ⬝ᵥ (Xᵀ *ᵥ y) + (1 / 2) * (y ⬝ᵥ y) := by
  have hxt : (X *ᵥ theta) ⬝ᵥ (X *ᵥ theta) = theta ⬝ᵥ ((Xᵀ * X) *ᵥ theta) := by
    rw [← dotProduct_transpose_mulVec X theta (X *ᵥ theta), mulVec_mulVec]
  have hxy : (X *ᵥ theta) ⬝ᵥ y = theta ⬝ᵥ (Xᵀ *ᵥ y) := by
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec X theta y]
  have hyx : y ⬝ᵥ (X *ᵥ theta) = theta ⬝ᵥ (Xᵀ *ᵥ y) := by
    rw [dotProduct_comm y (X *ᵥ theta), hxy]
  have hrg : theta ⬝ᵥ (ridgeGram X lam *ᵥ theta) =
      theta ⬝ᵥ ((Xᵀ * X) *ᵥ theta) + lam * (theta ⬝ᵥ theta) := by
    rw [ridgeGram_def, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  rw [ridgeObj_def, sub_dotProduct, dotProduct_sub, dotProduct_sub, hxt, hxy, hyx, hrg]
  ring

/-- **Exact quadratic excess identity** for ridge regression: for `0 < lam`, with
`thetaStar := (ridgeGram X lam)⁻¹ *ᵥ (Xᵀ *ᵥ y)`,
`ridgeObj X y lam theta - ridgeObj X y lam thetaStar =
  (1 / 2) * ellipsoidNorm (ridgeGram X lam) (theta - thetaStar) ^ 2`. -/
theorem ridgeObj_sub_eq_half_ellipsoidNorm_sq (X : Matrix n d ℝ) (y : n → ℝ) {lam : ℝ}
    (hlam : 0 < lam) (theta : d → ℝ) :
    let thetaStar := (ridgeGram X lam)⁻¹ *ᵥ (Xᵀ *ᵥ y)
    ridgeObj X y lam theta - ridgeObj X y lam thetaStar =
      (1 / 2) * ellipsoidNorm (ridgeGram X lam) (theta - thetaStar) ^ 2 := by
  intro thetaStar
  have hA : (ridgeGram X lam).PosDef := posDef_ridgeGram X hlam
  have hAstr : ridgeGram X lam *ᵥ thetaStar = Xᵀ *ᵥ y := by
    rw [mulVec_mulVec, mul_nonsing_inv (ridgeGram X lam)
      ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit), one_mulVec]
  have hsym (u v : d → ℝ) : u ⬝ᵥ (ridgeGram X lam *ᵥ v) = v ⬝ᵥ (ridgeGram X lam *ᵥ u) := by
    rw [dotProduct_mulVec, ← vecMul_transpose, (isSymm_ridgeGram X lam).eq, dotProduct_comm]
  rw [ellipsoidNorm_sq hA.posSemidef, ridgeObj_expand, ridgeObj_expand, ← hAstr,
    hsym theta thetaStar, mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    hsym theta thetaStar]
  ring

/-- **Variational optimality of the ridge estimator**: for `0 < lam`,
`(ridgeGram X lam)⁻¹ *ᵥ (Xᵀ *ᵥ y)` minimizes `ridgeObj X y lam` over all `theta : d → ℝ`. -/
theorem isMinOn_ridgeObj (X : Matrix n d ℝ) (y : n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsMinOn (ridgeObj X y lam) Set.univ ((ridgeGram X lam)⁻¹ *ᵥ (Xᵀ *ᵥ y)) := by
  intro theta _
  have hdiff := ridgeObj_sub_eq_half_ellipsoidNorm_sq X y hlam theta
  dsimp only at hdiff
  have hnn : 0 ≤ (1 / 2 : ℝ) *
      ellipsoidNorm (ridgeGram X lam) (theta - (ridgeGram X lam)⁻¹ *ᵥ (Xᵀ *ᵥ y)) ^ 2 := by
    positivity
  exact sub_nonneg.mp (hdiff.trans_ge hnn)

/-- **Realizable-target shrinkage identity**: for `0 < lam`,
`(ridgeGram X lam)⁻¹ *ᵥ (Xᵀ *ᵥ (X *ᵥ thetaLin)) = (1 - lam • (ridgeGram X lam)⁻¹) *ᵥ thetaLin`. -/
theorem ridgeMinimizer_realizable_eq (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam)
    (thetaLin : d → ℝ) :
    (ridgeGram X lam)⁻¹ *ᵥ (Xᵀ *ᵥ (X *ᵥ thetaLin)) =
      (1 - lam • (ridgeGram X lam)⁻¹) *ᵥ thetaLin := by
  have hdet : (ridgeGram X lam).det ≠ 0 := (posDef_ridgeGram X hlam).det_pos.ne'
  have hsub : Xᵀ * X = ridgeGram X lam - lam • (1 : Matrix d d ℝ) := by
    rw [ridgeGram_def, add_sub_cancel_right]
  rw [mulVec_mulVec _ Xᵀ X, hsub, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_one, nonsing_inv_mul (ridgeGram X lam) (isUnit_iff_ne_zero.mpr hdet)]

/-- **Ellipsoid-norm contraction under realizable targets**: for `0 < lam`, the ridge estimator
`(ridgeGram X lam)⁻¹ *ᵥ (Xᵀ *ᵥ (X *ᵥ thetaLin))` has `ridgeGram X lam`-ellipsoid norm at most
`ellipsoidNorm (ridgeGram X lam) thetaLin`. -/
theorem ellipsoidNorm_ridgeMinimizer_le (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam)
    (thetaLin : d → ℝ) :
    ellipsoidNorm (ridgeGram X lam) ((ridgeGram X lam)⁻¹ *ᵥ (Xᵀ *ᵥ (X *ᵥ thetaLin))) ≤
      ellipsoidNorm (ridgeGram X lam) thetaLin := by
  have hA : (ridgeGram X lam).PosDef := posDef_ridgeGram X hlam
  set w := (ridgeGram X lam)⁻¹ *ᵥ thetaLin
  have hAw : ridgeGram X lam *ᵥ w = thetaLin := by
    rw [mulVec_mulVec, mul_nonsing_inv (ridgeGram X lam)
      ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit), one_mulVec]
  have hhat : (ridgeGram X lam)⁻¹ *ᵥ (Xᵀ *ᵥ (X *ᵥ thetaLin)) = thetaLin - lam • w := by
    rw [ridgeMinimizer_realizable_eq X hlam thetaLin, sub_mulVec, one_mulVec, smul_mulVec]
  have hsym (u v : d → ℝ) : u ⬝ᵥ (ridgeGram X lam *ᵥ v) = v ⬝ᵥ (ridgeGram X lam *ᵥ u) := by
    rw [dotProduct_mulVec, ← vecMul_transpose, (isSymm_ridgeGram X lam).eq, dotProduct_comm]
  have hdiff : thetaLin ⬝ᵥ (ridgeGram X lam *ᵥ thetaLin) -
      (thetaLin - lam • w) ⬝ᵥ (ridgeGram X lam *ᵥ (thetaLin - lam • w)) =
      lam * (thetaLin ⬝ᵥ thetaLin) +
        lam * (thetaLin ⬝ᵥ thetaLin - lam * (thetaLin ⬝ᵥ w)) := by
    rw [mulVec_sub, mulVec_smul, hAw, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
      hsym w thetaLin, hAw, dotProduct_comm w thetaLin]
    ring
  have hnorm_nn : 0 ≤ thetaLin ⬝ᵥ thetaLin :=
    Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (thetaLin j)
  have hbound : 0 ≤ thetaLin ⬝ᵥ thetaLin - lam * (thetaLin ⬝ᵥ w) :=
    sub_nonneg.mpr (lam_mul_dotProduct_inv_ridgeGram_le X hlam thetaLin)
  have hle : (thetaLin - lam • w) ⬝ᵥ (ridgeGram X lam *ᵥ (thetaLin - lam • w)) ≤
      thetaLin ⬝ᵥ (ridgeGram X lam *ᵥ thetaLin) :=
    sub_nonneg.mp (hdiff ▸ add_nonneg (mul_nonneg hlam.le hnorm_nn) (mul_nonneg hlam.le hbound))
  rw [hhat, ellipsoidNorm_def, ellipsoidNorm_def]
  exact Real.sqrt_le_sqrt hle

end VariationalOptimality

/-! ### 4. Ridge Leverage Sampling PMF and Shifted-PSD Matrix Chernoff Loewner Embedding -/

section SamplingMatrices

variable {n : Type*}

/-- Row-selection indicator matrix `samplingMatrix idx : Matrix (Fin m) n ℝ` sending row `t` to
standard basis vector `e_{idx t}`. -/
def samplingMatrix [DecidableEq n] {m : ℕ} (idx : Fin m → n) : Matrix (Fin m) n ℝ :=
  Matrix.of fun t i ↦ if i = idx t then 1 else 0

/-- Definitional unfolding of `Matrix.samplingMatrix`. -/
lemma samplingMatrix_def [DecidableEq n] {m : ℕ} (idx : Fin m → n) :
    samplingMatrix idx = Matrix.of fun t i ↦ if i = idx t then 1 else 0 := rfl

@[simp, grind =]
lemma samplingMatrix_apply [DecidableEq n] {m : ℕ} (idx : Fin m → n) (t : Fin m) (i : n) :
    samplingMatrix idx t i = if i = idx t then 1 else 0 := rfl

/-- Diagonal rescaling matrix `sketchWeightMatrix p idx : Matrix (Fin m) (Fin m) ℝ` with diagonal
entries `1 / Real.sqrt (m * p (idx t))`. -/
def sketchWeightMatrix {m : ℕ} (p : n → ℝ) (idx : Fin m → n) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun t ↦ 1 / Real.sqrt ((m : ℝ) * p (idx t))

/-- Definitional unfolding of `Matrix.sketchWeightMatrix`. -/
lemma sketchWeightMatrix_def {m : ℕ} (p : n → ℝ) (idx : Fin m → n) :
    sketchWeightMatrix p idx =
      Matrix.diagonal fun t ↦ 1 / Real.sqrt ((m : ℝ) * p (idx t)) := rfl

@[simp, grind =]
lemma sketchWeightMatrix_apply {m : ℕ} (p : n → ℝ) (idx : Fin m → n) (t s : Fin m) :
    sketchWeightMatrix p idx t s =
      if t = s then 1 / Real.sqrt ((m : ℝ) * p (idx t)) else 0 := by
  simp [sketchWeightMatrix_def, Matrix.diagonal_apply]

/-- Factorization `sketchWeightMatrix p idx * samplingMatrix idx = rowSubsampleSketch p idx`. -/
theorem sketchWeightMatrix_mul_samplingMatrix [DecidableEq n] {m : ℕ} (p : n → ℝ)
    (idx : Fin m → n) :
    sketchWeightMatrix p idx * samplingMatrix idx = rowSubsampleSketch (𝕜 := ℝ) p idx := by
  ext t i
  rw [Matrix.mul_apply, rowSubsampleSketch_apply]
  rw [Finset.sum_eq_single t (fun j _ hj ↦ by simp [sketchWeightMatrix_apply, hj.symm])
    (by simp)]
  simp [sketchWeightMatrix_apply, samplingMatrix_apply]

end SamplingMatrices

section RidgeLeverageSketching

open scoped Matrix.Norms.L2Operator
attribute [local instance] Matrix.l2OpNormedAlgebraReal

private lemma nonempty_cols_of_ne_zero {n d : Type*} {X : Matrix n d ℝ} (hX : X ≠ 0) :
    Nonempty d := by
  classical
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  exact hX (Matrix.ext fun i j ↦ False.elim (hempty.false j))

variable {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]

/-- **Ridge leverage sampling PMF**: for `X ≠ 0` and `0 < lam`, assigns row `i : n`
probability `ridgeLeverageScore X lam i / statDim X lam`. -/
def ridgeLeveragePMF (X : Matrix n d ℝ) (lam : ℝ) (hX : X ≠ 0) (hlam : 0 < lam) : PMF n :=
  PMF.ofFintype (fun i : n ↦ ENNReal.ofReal (ridgeLeverageScore X lam i / statDim X lam)) (by
    have hpos : 0 < statDim X lam := (statDim_pos_iff X hlam).mpr hX
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
      div_nonneg (ridgeLeverageScore_nonneg X hlam.le i) hpos.le), ← Finset.sum_div,
      ← statDim_def, div_self hpos.ne', ENNReal.ofReal_one])

@[simp, grind =]
lemma ridgeLeveragePMF_apply (X : Matrix n d ℝ) (lam : ℝ) (hX : X ≠ 0) (hlam : 0 < lam) (i : n) :
    ridgeLeveragePMF X lam hX hlam i =
      ENNReal.ofReal (ridgeLeverageScore X lam i / statDim X lam) := by
  simp [ridgeLeveragePMF]

/-- Real-valued probability mass `(ridgeLeveragePMF X lam hX hlam i).toReal`. -/
lemma ridgeLeveragePMF_toReal (X : Matrix n d ℝ) (lam : ℝ) (hX : X ≠ 0) (hlam : 0 < lam)
    (i : n) :
    (ridgeLeveragePMF X lam hX hlam i).toReal = ridgeLeverageScore X lam i / statDim X lam := by
  rw [ridgeLeveragePMF_apply, ENNReal.toReal_ofReal
    (div_nonneg (ridgeLeverageScore_nonneg X hlam.le i) (statDim_nonneg X hlam.le))]

/-- Product probability measure on `Fin m → n` with i.i.d. marginals `ridgeLeveragePMF`. -/
def ridgeLeverageProductMeasure [MeasurableSpace n] (X : Matrix n d ℝ) (lam : ℝ)
    (hX : X ≠ 0) (hlam : 0 < lam) (m : ℕ) : Measure (Fin m → n) :=
  Measure.pi fun _ : Fin m ↦ (ridgeLeveragePMF X lam hX hlam).toMeasure

/-- Definitional unfolding of `Matrix.ridgeLeverageProductMeasure`. -/
lemma ridgeLeverageProductMeasure_def [MeasurableSpace n] (X : Matrix n d ℝ) (lam : ℝ)
    (hX : X ≠ 0) (hlam : 0 < lam) (m : ℕ) :
    ridgeLeverageProductMeasure X lam hX hlam m =
      Measure.pi fun _ : Fin m ↦ (ridgeLeveragePMF X lam hX hlam).toMeasure := rfl

/-- Product of `ridgeLeveragePMF` marginals is a probability measure. -/
instance ridgeLeverageProductMeasure_isProbabilityMeasure [MeasurableSpace n]
    (X : Matrix n d ℝ) (lam : ℝ) (hX : X ≠ 0) (hlam : 0 < lam) (m : ℕ) :
    IsProbabilityMeasure (ridgeLeverageProductMeasure X lam hX hlam m) := by
  rw [ridgeLeverageProductMeasure_def]
  infer_instance

private lemma cfc_sqrt_inv_props {A : Matrix d d ℝ} (hA : A.PosDef) :
    let H := CFC.sqrt A⁻¹
    Hᵀ = H ∧ H * H = A⁻¹ ∧ H * H⁻¹ = 1 ∧ H⁻¹ * H = 1 ∧
      (H⁻¹)ᵀ = H⁻¹ ∧ H⁻¹ * H⁻¹ = A ∧ H * A * H = 1 := by
  intro H
  have hHpsd : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A⁻¹)
  have hHsymm : Hᵀ = H := isHermitian_iff_isSymm.mp hHpsd.isHermitian
  have hHH : H * H = A⁻¹ := CFC.sqrt_mul_sqrt_self A⁻¹ hA.inv.posSemidef.nonneg
  have hHdet : H.det ≠ 0 := fun h0 ↦ by
    have hpos := hA.inv.det_pos
    rw [← hHH, Matrix.det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hH_inv : H * H⁻¹ = 1 := mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hHdet)
  have hinv_H : H⁻¹ * H = 1 := nonsing_inv_mul H (isUnit_iff_ne_zero.mpr hHdet)
  have hinv_symm : (H⁻¹)ᵀ = H⁻¹ := by rw [Matrix.transpose_nonsing_inv, hHsymm]
  have hinv_sq : H⁻¹ * H⁻¹ = A := calc
    H⁻¹ * H⁻¹ = (H⁻¹ * H⁻¹) * (A⁻¹ * A) := by
          rw [nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.mul_one]
      _ = (H⁻¹ * (H⁻¹ * H)) * H * A := by rw [← hHH]; simp only [Matrix.mul_assoc]
      _ = 1 * A := by rw [hinv_H, Matrix.mul_one, hinv_H]
      _ = A := Matrix.one_mul A
  have hHAH : H * A * H = 1 := calc
    H * A * H = H * (H⁻¹ * H⁻¹) * H := by rw [hinv_sq]
      _ = (H * H⁻¹) * (H⁻¹ * H) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hH_inv, hinv_H, Matrix.mul_one]
  exact ⟨hHsymm, hHH, hH_inv, hinv_H, hinv_symm, hinv_sq, hHAH⟩

private lemma shifted_ridge_summand_bounds (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hX : X ≠ 0) {m : ℕ} (hm : 0 < m) (i : n) :
    let H := CFC.sqrt (ridgeGram X lam)⁻¹
    let p : n → ℝ := fun k ↦ (ridgeLeveragePMF X lam hX hlam k).toReal
    let Z : Matrix d d ℝ :=
      (((m : ℝ) * p i)⁻¹ : ℝ) • vecMulVec (H *ᵥ X i) (H *ᵥ X i) +
        (m : ℝ)⁻¹ • (lam • (H * H))
    0 ≤ Z ∧ Z ≤ ((statDim X lam + 1) / (m : ℝ)) • (1 : Matrix d d ℝ) := by
  intro H p Z
  obtain ⟨hHsymm, hHH, _, _, _, _, _⟩ := cfc_sqrt_inv_props (posDef_ridgeGram X hlam)
  have hp_nn : 0 ≤ p i := by
    dsimp only [p]
    rw [ridgeLeveragePMF_toReal]
    exact div_nonneg (ridgeLeverageScore_nonneg X hlam.le i) (statDim_nonneg X hlam.le)
  have hm0 : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
  have hpsd1 : (vecMulVec (H *ᵥ X i) (H *ᵥ X i)).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (H *ᵥ X i)
  have hpsd2 : (H * H).PosSemidef := by
    rw [hHH]
    exact (posDef_ridgeGram X hlam).inv.posSemidef
  have hZpsd : Z.PosSemidef :=
    (hpsd1.smul (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg m) hp_nn))).add
      ((hpsd2.smul hlam.le).smul hm0)
  refine ⟨Matrix.nonneg_iff_posSemidef.mpr hZpsd, ?_⟩
  rw [Matrix.le_iff]
  have hH : (((statDim X lam + 1) / (m : ℝ)) • (1 : Matrix d d ℝ) - Z).IsHermitian :=
    isHermitian_iff_isSymm.mpr
      ((isSymm_one.smul ((statDim X lam + 1) / (m : ℝ))).sub
        (isHermitian_iff_isSymm.mp hZpsd.isHermitian))
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦
    RCLike.nonneg_iff.mpr ⟨?_, hH.im_star_dotProduct_mulVec_self v⟩
  have hnorm_HXi : (H *ᵥ X i) ⬝ᵥ (H *ᵥ X i) = ridgeLeverageScore X lam i := by
    rw [← dotProduct_transpose_mulVec H (X i) (H *ᵥ X i), hHsymm, mulVec_mulVec, hHH,
      ridgeLeverageScore_def]
  have hcs : ((H *ᵥ X i) ⬝ᵥ v) ^ 2 ≤ ridgeLeverageScore X lam i * (v ⬝ᵥ v) := by
    rw [← hnorm_HXi]
    simpa only [dotProduct, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ (H *ᵥ X i) j) v
  have hq1 : v ⬝ᵥ (vecMulVec (H *ᵥ X i) (H *ᵥ X i) *ᵥ v) = ((H *ᵥ X i) ⬝ᵥ v) ^ 2 := by
    rw [mulVec_vecMulVec_self, dotProduct_smul, smul_eq_mul, dotProduct_comm v (H *ᵥ X i), sq]
  have hterm1 : ((m : ℝ) * p i)⁻¹ * ((H *ᵥ X i) ⬝ᵥ v) ^ 2 ≤
      (statDim X lam / (m : ℝ)) * (v ⬝ᵥ v) := by
    by_cases hlev : ridgeLeverageScore X lam i = 0
    · rw [le_antisymm (by simpa [hlev] using hcs) (sq_nonneg _), mul_zero]
      exact mul_nonneg (div_nonneg (statDim_nonneg X hlam.le) (Nat.cast_nonneg m))
        (dotProduct_self_star_nonneg v)
    · have hdim_pos : 0 < statDim X lam := (statDim_pos_iff X hlam).mpr hX
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hcp : ((m : ℝ) * p i)⁻¹ * ridgeLeverageScore X lam i = statDim X lam / (m : ℝ) := by
        dsimp only [p]
        rw [ridgeLeveragePMF_toReal]
        field_simp [hm_pos.ne', hdim_pos.ne', hlev]
      exact (mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (mul_nonneg hm_pos.le hp_nn))).trans_eq
        (by rw [← mul_assoc, hcp])
  have hterm2 : (m : ℝ)⁻¹ * (lam * (v ⬝ᵥ ((H * H) *ᵥ v))) ≤
      ((1 : ℝ) / (m : ℝ)) * (v ⬝ᵥ v) := by
    rw [hHH, one_div]
    exact mul_le_mul_of_nonneg_left (lam_mul_dotProduct_inv_ridgeGram_le X hlam v) hm0
  simp only [RCLike.re_to_real, star_trivial, Z, sub_mulVec, add_mulVec, smul_mulVec,
    one_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, hq1, sub_nonneg]
  have hsplit : (statDim X lam + 1) / (m : ℝ) * (v ⬝ᵥ v) =
      (statDim X lam / (m : ℝ)) * (v ⬝ᵥ v) + ((1 : ℝ) / (m : ℝ)) * (v ⬝ᵥ v) := by
    ring
  linarith

private lemma sum_shifted_ridge_eq_sandwich [DecidableEq n] (X : Matrix n d ℝ)
    {lam : ℝ} (hlam : 0 < lam) {m : ℕ} (hm : 0 < m) (p : n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ω : Fin m → n) :
    let H := CFC.sqrt (ridgeGram X lam)⁻¹
    ∑ t : Fin m,
        ((((m : ℝ) * p (ω t))⁻¹ : ℝ) • vecMulVec (H *ᵥ X (ω t)) (H *ᵥ X (ω t)) +
          (m : ℝ)⁻¹ • (lam • (H * H))) =
      H * ridgeGram (rowSubsampleSketch (𝕜 := ℝ) p ω * X) lam * H := by
  intro H
  obtain ⟨hHsymm, _, _, _, _, _, _⟩ := cfc_sqrt_inv_props (posDef_ridgeGram X hlam)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hgram : (rowSubsampleSketch (𝕜 := ℝ) p ω * X)ᵀ * (rowSubsampleSketch (𝕜 := ℝ) p ω * X) =
      ∑ t : Fin m, (((m : ℝ) * p (ω t))⁻¹ : ℝ) • vecMulVec (X (ω t)) (X (ω t)) := by
    simpa only [conjTranspose_eq_transpose_of_trivial, star_trivial] using
      conjTranspose_rowSubsampleSketch_mul_self hp ω X
  have hsandwich (v : d → ℝ) : H * vecMulVec v v * H = vecMulVec (H *ᵥ v) (H *ᵥ v) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← vecMul_transpose, hHsymm]
  rw [Finset.sum_add_distrib, ridgeGram_def, hgram, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hsandwich]
  · rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ hm0, one_smul]

private lemma sum_integral_shifted_ridge_eq_one [MeasurableSpace n]
    [DiscreteMeasurableSpace n] (X : Matrix n d ℝ) {lam : ℝ} (hlam : 0 < lam) (hX : X ≠ 0)
    {m : ℕ} (hm : 0 < m) :
    let H := CFC.sqrt (ridgeGram X lam)⁻¹
    let p : n → ℝ := fun i ↦ (ridgeLeveragePMF X lam hX hlam i).toReal
    ∑ t : Fin m,
        ∫ ω, ((((m : ℝ) * p (ω t))⁻¹ : ℝ) • vecMulVec (H *ᵥ X (ω t)) (H *ᵥ X (ω t)) +
          (m : ℝ)⁻¹ • (lam • (H * H)))
        ∂(ridgeLeverageProductMeasure X lam hX hlam m) = (1 : Matrix d d ℝ) := by
  intro H p
  obtain ⟨hHsymm, hHH, _, _, _, _, hHAH⟩ := cfc_sqrt_inv_props (posDef_ridgeGram X hlam)
  set μ := ridgeLeverageProductMeasure X lam hX hlam m
  let g : n → Matrix d d ℝ := fun i ↦
    (((m : ℝ) * p i)⁻¹ : ℝ) • vecMulVec (H *ᵥ X i) (H *ᵥ X i) + (m : ℝ)⁻¹ • (lam • (H * H))
  have hsingle (t : Fin m) : ∫ ω, g (ω t) ∂μ = ((m : ℝ)⁻¹ : ℝ) • (1 : Matrix d d ℝ) := by
    have hmp := measurePreserving_eval
      (fun _ : Fin m ↦ (ridgeLeveragePMF X lam hX hlam).toMeasure) t
    rw [show ∫ ω, g (ω t) ∂μ = ∫ i, g i ∂(ridgeLeveragePMF X lam hX hlam).toMeasure by
      rw [← hmp.map_eq, show μ = ridgeLeverageProductMeasure X lam hX hlam m from rfl,
        ridgeLeverageProductMeasure_def]
      exact (integral_map (measurable_pi_apply t).aemeasurable
        (measurable_of_finite g).aestronglyMeasurable).symm, PMF.integral_eq_sum]
    have hterm1 (i : n) :
        (p i * ((m : ℝ) * p i)⁻¹) • vecMulVec (H *ᵥ X i) (H *ᵥ X i) =
          (m : ℝ)⁻¹ • vecMulVec (H *ᵥ X i) (H *ᵥ X i) := by
      by_cases hpi : p i = 0
      · have hdim_pos : 0 < statDim X lam := (statDim_pos_iff X hlam).mpr hX
        have hlev : ridgeLeverageScore X lam i = 0 := by
          dsimp only [p] at hpi
          rw [ridgeLeveragePMF_toReal, div_eq_zero_iff] at hpi
          exact hpi.resolve_right hdim_pos.ne'
        have hHXi : H *ᵥ X i = 0 := by
          rw [← dotProduct_self_eq_zero, ← dotProduct_transpose_mulVec H (X i) (H *ᵥ X i),
            hHsymm, mulVec_mulVec, hHH, ← ridgeLeverageScore_def, hlev]
        simp [hHXi]
      · rw [mul_inv, ← mul_assoc, mul_comm (p i), mul_assoc, mul_inv_cancel₀ hpi, mul_one]
    have hpsum : ∑ i : n, p i = 1 := by
      simp_rw [p, ridgeLeveragePMF_toReal, ← Finset.sum_div, ← statDim_def]
      exact div_self ((statDim_pos_iff X hlam).mpr hX).ne'
    have hsum_v : ∑ i : n, vecMulVec (H *ᵥ X i) (H *ᵥ X i) + lam • (H * H) = 1 := by
      have hsand : ∑ i : n, vecMulVec (H *ᵥ X i) (H *ᵥ X i) = H * (Xᵀ * X) * H := by
        rw [transpose_mul_self_eq_sum_vecMulVec, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← vecMul_transpose, hHsymm]
      rw [hsand]
      dsimp only [H]
      rw [← hHAH, ridgeGram_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one]
    change ∑ i : n, p i • ((((m : ℝ) * p i)⁻¹ : ℝ) • vecMulVec (H *ᵥ X i) (H *ᵥ X i) +
      (m : ℝ)⁻¹ • (lam • (H * H))) = ((m : ℝ)⁻¹ : ℝ) • (1 : Matrix d d ℝ)
    simp_rw [smul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_smul, hpsum, one_smul]
    simp_rw [smul_smul, hterm1]
    rw [← Finset.smul_sum, ← smul_smul (m : ℝ)⁻¹ lam (H * H), ← smul_add, hsum_v]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum_g : (∑ t : Fin m, ∫ ω, g (ω t) ∂μ) = 1 := by
    rw [Finset.sum_congr rfl fun t _ ↦ hsingle t, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hm0, one_smul]
  exact hsum_g

private lemma loewner_sandwich_of_eigenvalues_sandwich [Nonempty d] {A B H M : Matrix d d ℝ}
    (hAsymm : Aᵀ = A) (hBsymm : Bᵀ = B) (hH_inv : H * H⁻¹ = 1)
    (hinv_H : H⁻¹ * H = 1) (hinv_symm : (H⁻¹)ᵀ = H⁻¹) (hinv_sq : H⁻¹ * H⁻¹ = A)
    (hM : M.IsHermitian) (hMeq : M = H * B * H) {eps : ℝ}
    (hlo : 1 - eps ≤ hM.minEigenvalue) (hhi : hM.maxEigenvalue ≤ 1 + eps) :
    (1 - eps) • A ≤ B ∧ B ≤ (1 + eps) • A := by
  have hquad (u : d → ℝ) :
      (1 - eps) * (u ⬝ᵥ (A *ᵥ u)) ≤ u ⬝ᵥ (B *ᵥ u) ∧
        u ⬝ᵥ (B *ᵥ u) ≤ (1 + eps) * (u ⬝ᵥ (A *ᵥ u)) := by
    set v := H⁻¹ *ᵥ u
    have hvv : v ⬝ᵥ v = u ⬝ᵥ (A *ᵥ u) := by
      calc v ⬝ᵥ v = (H⁻¹ *ᵥ u) ⬝ᵥ (H⁻¹ *ᵥ u) := rfl
        _ = u ⬝ᵥ ((H⁻¹)ᵀ *ᵥ (H⁻¹ *ᵥ u)) := (dotProduct_transpose_mulVec H⁻¹ u (H⁻¹ *ᵥ u)).symm
        _ = u ⬝ᵥ (A *ᵥ u) := by rw [hinv_symm, mulVec_mulVec, hinv_sq]
    have hvMv : v ⬝ᵥ (M *ᵥ v) = u ⬝ᵥ (B *ᵥ u) := by
      have h1 : M *ᵥ v = H *ᵥ (B *ᵥ u) := by
        dsimp only [v]
        calc M *ᵥ (H⁻¹ *ᵥ u) = (H * B * H) *ᵥ (H⁻¹ *ᵥ u) := by rw [hMeq]
          _ = ((H * B * H) * H⁻¹) *ᵥ u := mulVec_mulVec u (H * B * H) H⁻¹
          _ = (H * B * (H * H⁻¹)) *ᵥ u := by rw [Matrix.mul_assoc]
          _ = (H * B) *ᵥ u := by rw [hH_inv, Matrix.mul_one]
          _ = H *ᵥ (B *ᵥ u) := (mulVec_mulVec u H B).symm
      calc v ⬝ᵥ (M *ᵥ v) = (H⁻¹ *ᵥ u) ⬝ᵥ (H *ᵥ (B *ᵥ u)) := by rw [h1]
        _ = (H *ᵥ (B *ᵥ u)) ⬝ᵥ (H⁻¹ *ᵥ u) := dotProduct_comm _ _
        _ = u ⬝ᵥ ((H⁻¹)ᵀ *ᵥ (H *ᵥ (B *ᵥ u))) :=
            (dotProduct_transpose_mulVec H⁻¹ u (H *ᵥ (B *ᵥ u))).symm
        _ = u ⬝ᵥ (B *ᵥ u) := by rw [hinv_symm, mulVec_mulVec, hinv_H, one_mulVec]
    have hv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (v j)
    have h1 := (mul_le_mul_of_nonneg_right hlo hv_nn).trans (hM.minEigenvalue_mul_dotProduct_le v)
    have h2 := (hM.dotProduct_le_maxEigenvalue_mul v).trans (mul_le_mul_of_nonneg_right hhi hv_nn)
    rw [hvv, hvMv] at h1 h2
    exact ⟨h1, h2⟩
  refine ⟨Matrix.le_iff.mpr (PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (IsSymm.sub hBsymm (IsSymm.smul hAsymm _))) fun u ↦ ?_),
    Matrix.le_iff.mpr (PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (IsSymm.sub (IsSymm.smul hAsymm _) hBsymm)) fun u ↦ ?_)⟩
  · simpa [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg] using (hquad u).1
  · simpa [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg] using (hquad u).2

/-- **Shifted-PSD Matrix Chernoff Loewner subspace embedding theorem**: for `X ≠ 0`, `0 < lam`,
`0 < m`, and `eps ∈ (0, 1)`, row-subsampling with `ridgeLeveragePMF` satisfies
`(1 - eps) • ridgeGram X lam ≤ ridgeGram (S * X) lam ≤ (1 + eps) • ridgeGram X lam`
with probability at least
`1 - 2 * Fintype.card d * Real.exp (-m * eps ^ 2 / (3 * (statDim X lam + 1)))`. -/
theorem probReal_ridgeGram_sketch_loewner [DecidableEq n] [MeasurableSpace n]
    [DiscreteMeasurableSpace n] (X : Matrix n d ℝ) (lam : ℝ) (hX : X ≠ 0) (hlam : 0 < lam)
    {m : ℕ} (hm : 0 < m) {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1) :
    1 - 2 * (Fintype.card d : ℝ) *
        Real.exp (-(m : ℝ) * eps ^ 2 / (3 * (statDim X lam + 1))) ≤
      (ridgeLeverageProductMeasure X lam hX hlam m).real
        {ω | (1 - eps) • ridgeGram X lam ≤
            ridgeGram (rowSubsampleSketch (𝕜 := ℝ)
              (fun i ↦ (ridgeLeveragePMF X lam hX hlam i).toReal) ω * X) lam ∧
          ridgeGram (rowSubsampleSketch (𝕜 := ℝ)
              (fun i ↦ (ridgeLeveragePMF X lam hX hlam i).toReal) ω * X) lam ≤
            (1 + eps) • ridgeGram X lam} := by
  have : Nonempty d := nonempty_cols_of_ne_zero hX
  set p : n → ℝ := fun i ↦ (ridgeLeveragePMF X lam hX hlam i).toReal
  have hp_nn (i : n) : 0 ≤ p i := by
    simp only [p, ridgeLeveragePMF_toReal]
    exact div_nonneg (ridgeLeverageScore_nonneg X hlam.le i) (statDim_nonneg X hlam.le)
  set A := ridgeGram X lam
  set H := CFC.sqrt A⁻¹
  obtain ⟨hHsymm, hHH, hH_inv, hinv_H, hinv_symm, hinv_sq, _⟩ :=
    cfc_sqrt_inv_props (posDef_ridgeGram X hlam)
  set μ := ridgeLeverageProductMeasure X lam hX hlam m
  set Z : Fin m → (Fin m → n) → Matrix d d ℝ := fun t ω ↦
    (((m : ℝ) * p (ω t))⁻¹ : ℝ) • vecMulVec (H *ᵥ X (ω t)) (H *ᵥ X (ω t)) +
      (m : ℝ)⁻¹ • (lam • (H * H))
  have hZ_ind : iIndepFun Z μ :=
    (iIndepFun_pi (X := fun _ : Fin m ↦ (id : n → n)) (fun _ ↦ aemeasurable_id)).comp
      (fun _ i ↦ (((m : ℝ) * p i)⁻¹ : ℝ) • vecMulVec (H *ᵥ X i) (H *ᵥ X i) +
        (m : ℝ)⁻¹ • (lam • (H * H)))
      (fun _ ↦ measurable_of_finite _)
  have hZ_meas (t : Fin m) : AEMeasurable (Z t) μ := (measurable_of_finite (Z t)).aemeasurable
  have hnn : ∀ t ∈ (Finset.univ : Finset (Fin m)), ∀ ω, 0 ≤ Z t ω :=
    fun _ _ ω ↦ (shifted_ridge_summand_bounds X hlam hX hm (ω _)).1
  set R : ℝ := (statDim X lam + 1) / (m : ℝ)
  have hdim_pos : 0 < statDim X lam := (statDim_pos_iff X hlam).mpr hX
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hR : 0 < R := div_pos (by linarith) hm_pos
  have hZ_le (t : Fin m) : ∀ᵐ ω ∂μ, Z t ω ≤ R • (1 : Matrix d d ℝ) :=
    Filter.Eventually.of_forall fun ω ↦ (shifted_ridge_summand_bounds X hlam hX hm (ω t)).2
  have hmean : ∑ t : Fin m, ∫ ω, Z t ω ∂μ = (1 : Matrix d d ℝ) :=
    sum_integral_shifted_ridge_eq_one X hlam hX hm
  have hup := probReal_maxEigenvalue_sum_ge_le_exp_div_three hZ_ind hZ_meas hR
    (s := Finset.univ) (μ_max := 1) (δ := eps) hnn (fun t _ ↦ hZ_le t)
    (by rw [hmean, one_smul]) heps0.le heps1.le
  have hlo := probReal_minEigenvalue_sum_le_exp_div_three hZ_ind hZ_meas hR zero_le_one
    (s := Finset.univ) (μ_min := 1) (δ := eps) hnn (fun t _ ↦ hZ_le t)
    (by rw [hmean, one_smul]) heps0.le heps1
  have hexp : -eps ^ 2 * 1 / (3 * R) = -(m : ℝ) * eps ^ 2 / (3 * (statDim X lam + 1)) := by
    simp only [R]
    field_simp [hm_pos.ne', (by linarith : statDim X lam + 1 ≠ 0)]
  rw [hexp] at hup hlo
  simp only [mul_one] at hup hlo
  set E : Set (Fin m → n) := {ω | (1 - eps) • A ≤
    ridgeGram (rowSubsampleSketch (𝕜 := ℝ) p ω * X) lam ∧
    ridgeGram (rowSubsampleSketch (𝕜 := ℝ) p ω * X) lam ≤ (1 + eps) • A}
  have hcompl : Eᶜ ⊆ {ω | 1 + eps ≤ (isHermitian_sum_of_nonneg hnn ω).maxEigenvalue} ∪
      {ω | (isHermitian_sum_of_nonneg hnn ω).minEigenvalue ≤ 1 - eps} := fun ω hω ↦ by
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    apply hω
    set B := ridgeGram (rowSubsampleSketch (𝕜 := ℝ) p ω * X) lam
    set hSum := isHermitian_sum_of_nonneg hnn ω
    have hmin_lt : 1 - eps < hSum.minEigenvalue :=
      not_le.mp (by simpa only [Set.mem_ofPred_eq] using hnot.2)
    have hmax_lt : hSum.maxEigenvalue < 1 + eps :=
      not_le.mp (by simpa only [Set.mem_ofPred_eq] using hnot.1)
    exact loewner_sandwich_of_eigenvalues_sandwich (isSymm_ridgeGram X lam)
      (isSymm_ridgeGram _ lam) hH_inv hinv_H hinv_symm hinv_sq hSum
      (sum_shifted_ridge_eq_sandwich X hlam hm p hp_nn ω) hmin_lt.le hmax_lt.le
  have hbad := (measureReal_mono hcompl).trans ((measureReal_union_le _ _).trans
    (add_le_add hup hlo))
  rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hbad
  linarith

/-- **Multiplicative sample-complexity corollary** for ridge leverage sketching:
`3 * ((statDim X lam + 1) * Real.log (2 * Fintype.card d / delta)) / eps ^ 2 ≤ m`
guarantees `(1 ± eps)` Loewner approximation of `ridgeGram X lam` with probability `≥ 1 - delta`.
-/
theorem probReal_ridgeGram_sketch_loewner_of_ge_log [DecidableEq n] [MeasurableSpace n]
    [DiscreteMeasurableSpace n] (X : Matrix n d ℝ) (lam : ℝ) (hX : X ≠ 0) (hlam : 0 < lam)
    {m : ℕ} (hm : 0 < m) {eps delta : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1)
    (hdelta0 : 0 < delta)
    (hm_log :
      3 * ((statDim X lam + 1) * Real.log (2 * (Fintype.card d : ℝ) / delta)) / eps ^ 2 ≤
        (m : ℝ)) :
    1 - delta ≤
      (ridgeLeverageProductMeasure X lam hX hlam m).real
        {ω | (1 - eps) • ridgeGram X lam ≤
            ridgeGram (rowSubsampleSketch (𝕜 := ℝ)
              (fun i ↦ (ridgeLeveragePMF X lam hX hlam i).toReal) ω * X) lam ∧
          ridgeGram (rowSubsampleSketch (𝕜 := ℝ)
              (fun i ↦ (ridgeLeveragePMF X lam hX hlam i).toReal) ω * X) lam ≤
            (1 + eps) • ridgeGram X lam} := by
  have : Nonempty d := nonempty_cols_of_ne_zero hX
  have hd : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
  have hdim_pos : 0 < statDim X lam := (statDim_pos_iff X hlam).mpr hX
  have hlog : Real.log (2 * (Fintype.card d : ℝ) / delta) ≤
      (m : ℝ) * eps ^ 2 / (3 * (statDim X lam + 1)) := by
    have hmul := mul_le_mul_of_nonneg_right hm_log
      (div_nonneg (sq_nonneg eps) (by positivity : (0 : ℝ) ≤ 3 * (statDim X lam + 1)))
    have hcancel :
        3 * ((statDim X lam + 1) * Real.log (2 * (Fintype.card d : ℝ) / delta)) / eps ^ 2 *
          (eps ^ 2 / (3 * (statDim X lam + 1))) =
          Real.log (2 * (Fintype.card d : ℝ) / delta) := by
      field_simp [heps0.ne', (by linarith : statDim X lam + 1 ≠ 0)]
    rw [hcancel] at hmul
    exact hmul.trans_eq (by ring)
  have hexp : Real.exp (-(m : ℝ) * eps ^ 2 / (3 * (statDim X lam + 1))) ≤
      delta / (2 * (Fintype.card d : ℝ)) := by
    rw [show -(m : ℝ) * eps ^ 2 / (3 * (statDim X lam + 1)) =
      -((m : ℝ) * eps ^ 2 / (3 * (statDim X lam + 1))) by ring]
    exact (Real.exp_le_exp.mpr (neg_le_neg hlog)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div])
  have hfail := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 2 * Fintype.card d)
  rw [show 2 * (Fintype.card d : ℝ) * (delta / (2 * (Fintype.card d : ℝ))) = delta by
    field_simp [hd.ne']] at hfail
  exact (sub_le_sub_left hfail 1).trans
    (probReal_ridgeGram_sketch_loewner X lam hX hlam hm heps0 heps1)

private lemma three_mul_add_one_log_le_six_mul_log {s d : ℝ} (hs : 1 ≤ s) (hd : 1 ≤ d)
    {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta < 1) :
    3 * ((s + 1) * Real.log (2 * d / delta)) ≤ 6 * (s * Real.log (2 * d / delta)) := by
  have hlog_nn : 0 ≤ Real.log (2 * d / delta) :=
    Real.log_nonneg ((one_le_div hdelta0).mpr (by linarith))
  calc 3 * ((s + 1) * Real.log (2 * d / delta))
      = (3 * (s + 1)) * Real.log (2 * d / delta) := by ring
    _ ≤ (6 * s) * Real.log (2 * d / delta) := mul_le_mul_of_nonneg_right (by linarith) hlog_nn
    _ = 6 * (s * Real.log (2 * d / delta)) := by ring

/-- **Pure statistical-dimension sample-complexity corollary**: when `1 ≤ statDim X lam`,
`6 * (statDim X lam * Real.log (2 * Fintype.card d / delta)) / eps ^ 2 ≤ m` guarantees
`(1 ± eps)` Loewner approximation of `ridgeGram X lam` with probability `≥ 1 - delta`. -/
theorem probReal_ridgeGram_sketch_loewner_of_statDim_ge_one [DecidableEq n]
    [MeasurableSpace n] [DiscreteMeasurableSpace n] (X : Matrix n d ℝ) (lam : ℝ)
    (hX : X ≠ 0) (hlam : 0 < lam) (hdim : 1 ≤ statDim X lam) {m : ℕ} (hm : 0 < m)
    {eps delta : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1) (hdelta0 : 0 < delta)
    (hm_log :
      6 * (statDim X lam * Real.log (2 * (Fintype.card d : ℝ) / delta)) / eps ^ 2 ≤
        (m : ℝ)) :
    1 - delta ≤
      (ridgeLeverageProductMeasure X lam hX hlam m).real
        {ω | (1 - eps) • ridgeGram X lam ≤
            ridgeGram (rowSubsampleSketch (𝕜 := ℝ)
              (fun i ↦ (ridgeLeveragePMF X lam hX hlam i).toReal) ω * X) lam ∧
          ridgeGram (rowSubsampleSketch (𝕜 := ℝ)
              (fun i ↦ (ridgeLeveragePMF X lam hX hlam i).toReal) ω * X) lam ≤
            (1 + eps) • ridgeGram X lam} := by
  by_cases hdelta1 : 1 ≤ delta
  · exact (sub_nonpos.mpr hdelta1).trans measureReal_nonneg
  · have : Nonempty d := nonempty_cols_of_ne_zero hX
    have hd1 : (1 : ℝ) ≤ Fintype.card d := by exact_mod_cast Fintype.card_pos (α := d)
    exact probReal_ridgeGram_sketch_loewner_of_ge_log X lam hX hlam hm heps0 heps1 hdelta0
      ((div_le_div_of_nonneg_right
        (three_mul_add_one_log_le_six_mul_log hdim hd1 hdelta0 (not_le.mp hdelta1))
        (sq_nonneg eps)).trans hm_log)

end RidgeLeverageSketching

/-! ### 5. Non-Vacuity and Additive Sample-Complexity Sharpness Witnesses -/

section Witnesses

private lemma sqrt10_smul_one_ne_zero {d : ℕ} (hd : 2 ≤ d) :
    Real.sqrt 10 • (1 : Matrix (Fin d) (Fin d) ℝ) ≠ 0 := by
  intro h0
  have h00 := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩
  simp at h00

private lemma ridgeLeverage_sqrt10_smul_one {d : ℕ} (hd : 2 ≤ d) (i : Fin d) :
    let X : Matrix (Fin d) (Fin d) ℝ := Real.sqrt 10 • (1 : Matrix (Fin d) (Fin d) ℝ)
    ridgeGram X 1 = (11 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      ridgeLeverageScore X 1 i = 10 / 11 ∧
      statDim X 1 = (d : ℝ) * (10 / 11) ∧
      (ridgeLeveragePMF X 1 (sqrt10_smul_one_ne_zero hd) zero_lt_one i).toReal = 1 / (d : ℝ) := by
  intro X
  have hXX : Xᵀ * X = (10 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simp [X, transpose_smul, smul_smul]
  have hgram : ridgeGram X 1 = (11 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [ridgeGram_def, hXX, ← add_smul]
    norm_num
  have hinv : (ridgeGram X 1)⁻¹ = (1 / 11 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [hgram]
    refine inv_eq_right_inv ?_
    simp [smul_smul]
  have hlev (k : Fin d) : ridgeLeverageScore X 1 k = 10 / 11 := by
    rw [ridgeLeverageScore_def, hinv, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    have hdot : X k ⬝ᵥ X k = 10 := by
      have hrow : X k = Real.sqrt 10 • Pi.single k (1 : ℝ) := by
        ext j
        simp [X, Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [hrow, dotProduct_smul, smul_dotProduct, dotProduct_single, Pi.single_eq_same, mul_one,
        smul_eq_mul, smul_eq_mul, mul_one, Real.mul_self_sqrt (by norm_num)]
    rw [hdot]
    ring
  have hdim : statDim X 1 = (d : ℝ) * (10 / 11) := by
    simp [statDim_def, hlev]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨hgram, hlev i, hdim, ?_⟩
  rw [ridgeLeveragePMF_toReal, hlev i, hdim]
  field_simp [hd0]

private lemma exists_not_mem_range_of_loewner_sqrt10 {d m : ℕ} (hd : 2 ≤ d)
    (ω : Fin m → Fin d)
    (hlo : (1 - (1 / 4 : ℝ)) • ridgeGram (Real.sqrt 10 • (1 : Matrix (Fin d) (Fin d) ℝ)) 1 ≤
      ridgeGram (rowSubsampleSketch (𝕜 := ℝ) (fun _ : Fin d ↦ 1 / (d : ℝ)) ω *
        (Real.sqrt 10 • (1 : Matrix (Fin d) (Fin d) ℝ))) 1) :
    ∀ j : Fin d, ∃ t : Fin m, ω t = j := by
  intro j
  by_contra hj
  push Not at hj
  set X : Matrix (Fin d) (Fin d) ℝ := Real.sqrt 10 • (1 : Matrix (Fin d) (Fin d) ℝ)
  set S : Matrix (Fin m) (Fin d) ℝ :=
    rowSubsampleSketch (𝕜 := ℝ) (fun _ : Fin d ↦ 1 / (d : ℝ)) ω
  set e : Fin d → ℝ := Pi.single j (1 : ℝ)
  have hq : 0 ≤ e ⬝ᵥ ((ridgeGram (S * X) 1 - (1 - (1 / 4 : ℝ)) • ridgeGram X 1) *ᵥ e) :=
    (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg e
  have hgram : ridgeGram X 1 = (11 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    (ridgeLeverage_sqrt10_smul_one hd j).1
  have hSX : (S * X) *ᵥ e = 0 := by
    ext t
    have hcol : (S * X) t j = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkj : k = j
      · subst hkj
        dsimp only [S]
        rw [rowSubsampleSketch_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm (hj t),
          zero_mul]
      · simp [X, hkj]
    simp [mulVec, dotProduct, e, Pi.single_apply, hcol]
  have h1 : e ⬝ᵥ (ridgeGram X 1 *ᵥ e) = 11 := by
    simp [hgram, e]
  have h2 : e ⬝ᵥ (ridgeGram (S * X) 1 *ᵥ e) = 1 := by
    rw [ridgeGram_def, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, ← mulVec_mulVec, dotProduct_comm _ e,
      dotProduct_transpose_mulVec (S * X) e ((S * X) *ᵥ e), hSX, dotProduct_zero, zero_add,
      one_mul]
    simp [e, dotProduct_single]
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, h1, h2] at hq
  linarith

private lemma card_filter_avoid_one {d m : ℕ} (j : Fin d) :
    (Finset.univ.filter fun ω : Fin m → Fin d ↦ ∀ t : Fin m, ω t ≠ j).card = (d - 1) ^ m := by
  rw [← Fintype.card_subtype]
  let e : {ω : Fin m → Fin d // ∀ t : Fin m, ω t ≠ j} ≃ (Fin m → {x : Fin d // x ≠ j}) :=
    { toFun := fun ω t ↦ ⟨ω.val t, ω.property t⟩
      invFun := fun f ↦ ⟨fun t ↦ (f t).val, fun t ↦ (f t).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_unique]

private lemma card_filter_avoid_two {d m : ℕ} {j k : Fin d} (hjk : j ≠ k) :
    (Finset.univ.filter fun ω : Fin m → Fin d ↦ ∀ t : Fin m, ω t ≠ j ∧ ω t ≠ k).card =
      (d - 2) ^ m := by
  rw [← Fintype.card_subtype]
  let e : {ω : Fin m → Fin d // ∀ t : Fin m, ω t ≠ j ∧ ω t ≠ k} ≃
      (Fin m → {x : Fin d // x ≠ j ∧ x ≠ k}) :=
    { toFun := fun ω t ↦ ⟨ω.val t, ω.property t⟩
      invFun := fun f ↦ ⟨fun t ↦ (f t).val, fun t ↦ (f t).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  congr 1
  have hsub : {x : Fin d // x ≠ j ∧ x ≠ k} ≃ ↥(Finset.univ \ ({j, k} : Finset (Fin d))) :=
    { toFun := fun x ↦ ⟨x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [x.property.1,
        x.property.2]⟩⟩
      invFun := fun x ↦ ⟨x.val, by
        have hx := (Finset.mem_sdiff.mp x.property).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        exact hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr hsub, Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin, Finset.card_pair hjk]

private lemma card_filter_exists_not_mem_range {d m : ℕ} (hd : 2 ≤ d)
    (hmean : (5 : ℝ) ≤ (d : ℝ) * (1 - 1 / (d : ℝ)) ^ m) :
    (5 : ℝ) / 6 * (d : ℝ) ^ m ≤
      ((Finset.univ.filter fun ω : Fin m → Fin d ↦
        ∃ j : Fin d, ∀ t : Fin m, ω t ≠ j).card : ℝ) := by
  set S : Finset (Fin m → Fin d) :=
    Finset.univ.filter fun ω : Fin m → Fin d ↦ ∃ j : Fin d, ∀ t : Fin m, ω t ≠ j
  let ind : Fin d → (Fin m → Fin d) → ℝ := fun j ω ↦ if ∀ t : Fin m, ω t ≠ j then 1 else 0
  let N : (Fin m → Fin d) → ℝ := fun ω ↦ ∑ j : Fin d, ind j ω
  have hN_zero {ω : Fin m → Fin d} (hω : ω ∉ S) : N ω = 0 := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hω
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hω j)
  have hsum1 : ∑ ω : Fin m → Fin d, N ω = (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ m := by
    rw [Finset.sum_comm]
    have hinner (j : Fin d) : ∑ ω : Fin m → Fin d, ind j ω = ((d - 1 : ℕ) : ℝ) ^ m := by
      simp only [ind, Finset.sum_boole]
      exact_mod_cast card_filter_avoid_one j
    simp [hinner]
  have hsum2 : ∑ ω : Fin m → Fin d, N ω ^ 2 =
      (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ m +
        (d : ℝ) * ((d - 1 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ) ^ m := by
    have hsq (ω : Fin m → Fin d) : N ω ^ 2 = ∑ j : Fin d, ∑ k : Fin d, ind j ω * ind k ω := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hrow (j : Fin d) : ∑ ω : Fin m → Fin d, ∑ k : Fin d, ind j ω * ind k ω =
        ((d - 1 : ℕ) : ℝ) ^ m + ((d - 1 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ) ^ m := by
      rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hdiag : ∑ ω : Fin m → Fin d, ind j ω * ind j ω = ((d - 1 : ℕ) : ℝ) ^ m := by
        have hind (ω : Fin m → Fin d) : ind j ω * ind j ω = ind j ω := by
          by_cases h : ∀ t, ω t ≠ j <;> simp [ind, h]
        simp_rw [hind, ind, Finset.sum_boole]
        exact_mod_cast card_filter_avoid_one j
      have hoff (k : Fin d) (hk : k ∈ Finset.univ.erase j) :
          ∑ ω : Fin m → Fin d, ind j ω * ind k ω = ((d - 2 : ℕ) : ℝ) ^ m := by
        have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
        have hind (ω : Fin m → Fin d) :
            ind j ω * ind k ω = if ∀ t : Fin m, ω t ≠ j ∧ ω t ≠ k then 1 else 0 := by
          by_cases h1 : ∀ t, ω t ≠ j <;> by_cases h2 : ∀ t, ω t ≠ k <;>
            simp [ind, h1, h2, forall_and]
        simp_rw [hind, Finset.sum_boole]
        exact_mod_cast card_filter_avoid_two hjk
      rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hcs : (∑ ω : Fin m → Fin d, N ω) ^ 2 ≤
      (S.card : ℝ) * ∑ ω : Fin m → Fin d, N ω ^ 2 := by
    have hsub : ∑ ω : Fin m → Fin d, N ω = ∑ ω ∈ S, 1 * N ω := by
      rw [← Finset.sum_subset (Finset.subset_univ S) fun ω _ hω ↦ hN_zero hω]
      simp
    rw [hsub]
    refine (Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) N).trans ?_
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  set c : ℝ := (d : ℝ)
  set a : ℝ := ((d - 1 : ℕ) : ℝ)
  set b : ℝ := ((d - 2 : ℕ) : ℝ)
  have hc0 : 0 < c := by positivity
  have ha_eq : a = c - 1 := by simp [a, c, Nat.cast_sub (by omega : 1 ≤ d)]
  have hb_eq : b = c - 2 := by simp [b, c, Nat.cast_sub hd]
  have hbc : b * c ≤ a ^ 2 := by rw [ha_eq, hb_eq]; nlinarith
  have hpow_bc : b ^ m * c ^ m ≤ a ^ (2 * m) := by
    rw [← mul_pow, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hbc m
  have hca : c * a ≤ c ^ 2 := by rw [ha_eq]; nlinarith
  have hden_le : (c * a ^ m + c * a * b ^ m) * c ^ m ≤
      c * a ^ m * c ^ m + c ^ 2 * a ^ (2 * m) := by
    have hmul1 : c * a * (b ^ m * c ^ m) ≤ c ^ 2 * a ^ (2 * m) :=
      mul_le_mul hca hpow_bc (by positivity) (by positivity)
    calc (c * a ^ m + c * a * b ^ m) * c ^ m
        = c * a ^ m * c ^ m + c * a * (b ^ m * c ^ m) := by ring
      _ ≤ c * a ^ m * c ^ m + c ^ 2 * a ^ (2 * m) :=
          add_le_add_right hmul1 (c * a ^ m * c ^ m)
  have hE : (5 : ℝ) * c ^ m ≤ c * a ^ m := by
    have hac : 1 - 1 / c = a / c := by rw [ha_eq]; field_simp [hc0.ne']
    rw [hac, div_pow] at hmean
    have hm1 : (5 : ℝ) ≤ c * a ^ m / c ^ m := by simpa only [mul_div_assoc] using hmean
    exact (le_div_iff₀ (pow_pos hc0 m)).mp hm1
  have hnum_le : (5 : ℝ) * (c * a ^ m * c ^ m + c ^ 2 * a ^ (2 * m)) ≤
      6 * (c ^ 2 * a ^ (2 * m)) := by
    have h1 : (5 : ℝ) * (c * a ^ m * c ^ m) ≤ c ^ 2 * a ^ (2 * m) := by
      calc (5 : ℝ) * (c * a ^ m * c ^ m) = ((5 : ℝ) * c ^ m) * (c * a ^ m) := by ring
        _ ≤ (c * a ^ m) * (c * a ^ m) := mul_le_mul_of_nonneg_right hE (by positivity)
        _ = c ^ 2 * a ^ (2 * m) := by ring
    linarith
  have hmul_cs : c ^ 2 * a ^ (2 * m) * c ^ m ≤
      (S.card : ℝ) * (c * a ^ m * c ^ m + c ^ 2 * a ^ (2 * m)) := by
    rw [hsum1, hsum2] at hcs
    calc c ^ 2 * a ^ (2 * m) * c ^ m = (c * a ^ m) ^ 2 * c ^ m := by ring
      _ ≤ ((S.card : ℝ) * (c * a ^ m + c * a * b ^ m)) * c ^ m :=
          mul_le_mul_of_nonneg_right hcs (by positivity)
      _ = (S.card : ℝ) * ((c * a ^ m + c * a * b ^ m) * c ^ m) := by ring
      _ ≤ (S.card : ℝ) * (c * a ^ m * c ^ m + c ^ 2 * a ^ (2 * m)) :=
          mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg _)
  have hc2 : (2 : ℝ) ≤ c := Nat.ofNat_le_cast.mpr hd
  have ha0 : 0 < a := by rw [ha_eq]; linarith
  have hpos_den : 0 < c * a ^ m * c ^ m + c ^ 2 * a ^ (2 * m) := by positivity
  nlinarith

/-- **Non-vacuity `Fin 2 × Fin 2` witness**: for `X = 1` and `lam = 1`, every ridge leverage
score is `1 / 2`, `statDim X 1 = 1`, `ridgeLeveragePMF` is uniform `(1 / 2, 1 / 2)`, and at
`m = 48` and `eps = 1 / 2` the Matrix Chernoff sketching bound is strictly positive. -/
theorem ridgeLeverage_witness_fin_two :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let hX : X ≠ 0 := one_ne_zero
    let p : Fin 2 → ℝ := fun i ↦ (ridgeLeveragePMF X 1 hX zero_lt_one i).toReal
    let b : ℝ := 1 - 2 * (Fintype.card (Fin 2) : ℝ) *
      Real.exp (-(48 : ℕ) * (1 / 2 : ℝ) ^ 2 / (3 * (statDim X 1 + 1)))
    (∀ i : Fin 2, ridgeLeverageScore X 1 i = 1 / 2) ∧
      statDim X 1 = 1 ∧
      (∀ i : Fin 2, p i = 1 / 2) ∧
      0 < b ∧
      b ≤ (ridgeLeverageProductMeasure X 1 hX zero_lt_one 48).real
        {ω : Fin 48 → Fin 2 |
          (1 - (1 / 2 : ℝ)) • ridgeGram X 1 ≤
              ridgeGram (rowSubsampleSketch (𝕜 := ℝ) p ω * X) 1 ∧
            ridgeGram (rowSubsampleSketch (𝕜 := ℝ) p ω * X) 1 ≤
              (1 + (1 / 2 : ℝ)) • ridgeGram X 1} := by
  intro X hX p b
  have hgram : ridgeGram X 1 = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [ridgeGram_def, transpose_one, Matrix.mul_one, one_smul,
      ← two_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ)]
  have hinv : (ridgeGram X 1)⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hgram]
    refine inv_eq_right_inv ?_
    simp [smul_smul]
  have hlev (i : Fin 2) : ridgeLeverageScore X 1 i = 1 / 2 := by
    rw [ridgeLeverageScore_def, hinv, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    fin_cases i <;> simp [X, dotProduct]
  have hdim : statDim X 1 = 1 := by
    simp only [statDim_def, hlev, Fin.sum_univ_two]
    norm_num
  have hp_eq (i : Fin 2) : p i = 1 / 2 := by
    simp only [p, ridgeLeveragePMF_toReal, hlev i, hdim, div_one]
  refine ⟨hlev, hdim, hp_eq, ?_, probReal_ridgeGram_sketch_loewner X 1 hX zero_lt_one
    (by omega) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)⟩
  dsimp only [b]
  rw [hdim, Fintype.card_fin, Nat.cast_ofNat]
  rw [show -(48 : ℕ) * (1 / 2 : ℝ) ^ 2 / (3 * ((1 : ℝ) + 1)) = -2 by norm_num]
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have he2 : (4 : ℝ) < Real.exp 2 := by
    rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
    nlinarith
  linarith [show Real.exp (-2) < 1 / 4 by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) he2]

/-- **Coupon-collector sharpness witness against additive sample complexity**: for every `C > 0`,
there exist `d ≥ 2` and `m : ℕ` with `X = Real.sqrt 10 • 1`, `lam = 1`, `eps = 1 / 4`, and
`delta = 1 / 5` satisfying `C * ((statDim X lam + Real.log (2 * Fintype.card (Fin d) / delta)) /
eps ^ 2) ≤ m`, yet the `(1 ± eps)` ridge-Gram Loewner embedding fails with probability exceeding
`delta`. -/
theorem not_ridgeLeverage_additive_sample_complexity {C : ℝ} (hC : 0 < C) :
    ∃ d : ℕ, ∃ hd : 2 ≤ d, ∃ m : ℕ,
      let X : Matrix (Fin d) (Fin d) ℝ := Real.sqrt 10 • (1 : Matrix (Fin d) (Fin d) ℝ)
      let lam : ℝ := 1
      let eps : ℝ := 1 / 4
      let delta : ℝ := 1 / 5
      let hX : X ≠ 0 := fun h0 ↦
        absurd (congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩) (by simp [X])
      let hlam : 0 < lam := zero_lt_one
      let p : Fin d → ℝ := fun i ↦ (ridgeLeveragePMF X lam hX hlam i).toReal
      C * ((statDim X lam + Real.log (2 * (Fintype.card (Fin d) : ℝ) / delta)) / eps ^ 2) ≤
          (m : ℝ) ∧
        (ridgeLeverageProductMeasure X lam hX hlam m).real
          {ω | (1 - eps) • ridgeGram X lam ≤
              ridgeGram (rowSubsampleSketch (𝕜 := ℝ) p ω * X) lam ∧
            ridgeGram (rowSubsampleSketch (𝕜 := ℝ) p ω * X) lam ≤
              (1 + eps) • ridgeGram X lam} < 1 - delta := by
  set K : ℝ := 176 * C + 1
  have hK : 0 < K := by positivity
  set d : ℕ := max 2 (Nat.ceil (5 * Real.exp (2 * K)))
  have hd : 2 ≤ d := le_max_left 2 _
  have hd_exp : 5 * Real.exp (2 * K) ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 (Nat.ceil (5 * Real.exp (2 * K))))
  set m : ℕ := Nat.ceil (176 * C * (d : ℝ))
  refine ⟨d, hd, m, ?_, ?_⟩
  · have hdim_le : statDim (Real.sqrt 10 • (1 : Matrix (Fin d) (Fin d) ℝ)) 1 ≤ (d : ℝ) := by
      rw [(ridgeLeverage_sqrt10_smul_one hd ⟨0, by omega⟩).2.2.1]
      nlinarith [show (0 : ℝ) ≤ d by positivity]
    have hlog_le : Real.log (2 * (Fintype.card (Fin d) : ℝ) / (1 / 5 : ℝ)) ≤ 10 * (d : ℝ) := by
      rw [Fintype.card_fin]
      have harg : (0 : ℝ) < 2 * (d : ℝ) / (1 / 5 : ℝ) := by positivity
      linarith [Real.log_le_sub_one_of_pos harg]
    have hreq : C * ((statDim (Real.sqrt 10 • (1 : Matrix (Fin d) (Fin d) ℝ)) 1 +
        Real.log (2 * (Fintype.card (Fin d) : ℝ) / (1 / 5 : ℝ))) / (1 / 4 : ℝ) ^ 2) ≤
        176 * C * (d : ℝ) := by
      have hsum : statDim (Real.sqrt 10 • (1 : Matrix (Fin d) (Fin d) ℝ)) 1 +
          Real.log (2 * (Fintype.card (Fin d) : ℝ) / (1 / 5 : ℝ)) ≤ 11 * (d : ℝ) := by
        linarith
      calc C * ((statDim (Real.sqrt 10 • (1 : Matrix (Fin d) (Fin d) ℝ)) 1 +
            Real.log (2 * (Fintype.card (Fin d) : ℝ) / (1 / 5 : ℝ))) / (1 / 4 : ℝ) ^ 2)
          = 16 * C * (statDim (Real.sqrt 10 • (1 : Matrix (Fin d) (Fin d) ℝ)) 1 +
              Real.log (2 * (Fintype.card (Fin d) : ℝ) / (1 / 5 : ℝ))) := by ring
        _ ≤ 16 * C * (11 * (d : ℝ)) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 176 * C * (d : ℝ) := by ring
    exact hreq.trans (Nat.le_ceil _)
  · set X : Matrix (Fin d) (Fin d) ℝ := Real.sqrt 10 • (1 : Matrix (Fin d) (Fin d) ℝ)
    set hX : X ≠ 0 := sqrt10_smul_one_ne_zero hd
    set p : Fin d → ℝ := fun i ↦ (ridgeLeveragePMF X 1 hX zero_lt_one i).toReal
    set μ := ridgeLeverageProductMeasure X 1 hX zero_lt_one m
    have hp_eq : p = fun _ : Fin d ↦ 1 / (d : ℝ) :=
      funext fun i ↦ (ridgeLeverage_sqrt10_smul_one hd i).2.2.2
    have hm_le : (m : ℝ) ≤ K * (d : ℝ) := by
      have hceil := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 176 * C * (d : ℝ))
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      nlinarith
    have hd_sub : (1 : ℝ) ≤ (d : ℝ) - 1 := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hbase : Real.exp (-(1 / ((d : ℝ) - 1))) ≤ 1 - 1 / (d : ℝ) := by
      have hexp := Real.add_one_le_exp (1 / ((d : ℝ) - 1))
      have hpos1 : 0 < 1 / ((d : ℝ) - 1) + 1 := by positivity
      have hinv := inv_anti₀ hpos1 hexp
      rw [← Real.exp_neg] at hinv
      refine hinv.trans_eq ?_
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hd0, hd1]
      ring
    have hmean : (5 : ℝ) ≤ (d : ℝ) * (1 - 1 / (d : ℝ)) ^ m := by
      have hexp_m : Real.exp (-((m : ℝ) / ((d : ℝ) - 1))) ≤ (1 - 1 / (d : ℝ)) ^ m := by
        calc Real.exp (-((m : ℝ) / ((d : ℝ) - 1)))
            = Real.exp ((m : ℝ) * -(1 / ((d : ℝ) - 1))) := by ring_nf
          _ = (Real.exp (-(1 / ((d : ℝ) - 1)))) ^ m := Real.exp_natCast_mul m _
          _ ≤ (1 - 1 / (d : ℝ)) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le hbase m
      have hrate : -(2 * K) ≤ -((m : ℝ) / ((d : ℝ) - 1)) := by
        rw [neg_le_neg_iff, div_le_iff₀ (by linarith)]
        have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        nlinarith
      calc (5 : ℝ) = (5 * Real.exp (2 * K)) * Real.exp (-(2 * K)) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ (d : ℝ) * Real.exp (-((m : ℝ) / ((d : ℝ) - 1))) :=
            mul_le_mul hd_exp (Real.exp_le_exp.mpr hrate) (Real.exp_pos _).le (by positivity)
        _ ≤ (d : ℝ) * (1 - 1 / (d : ℝ)) ^ m :=
            mul_le_mul_of_nonneg_left hexp_m (by positivity)
    set S : Finset (Fin m → Fin d) :=
      Finset.univ.filter fun ω : Fin m → Fin d ↦ ∃ j : Fin d, ∀ t : Fin m, ω t ≠ j
    have hcard_S := card_filter_exists_not_mem_range hd hmean
    have hsing (ω : Fin m → Fin d) : μ.real {ω} = ((d : ℝ) ^ m)⁻¹ := by
      rw [Measure.real, show μ = ridgeLeverageProductMeasure X 1 hX zero_lt_one m from rfl,
        ridgeLeverageProductMeasure_def, Measure.pi_singleton]
      have he (t : Fin m) :
          (ridgeLeveragePMF X 1 hX zero_lt_one).toMeasure {ω t} = ENNReal.ofReal (1 / (d : ℝ)) := by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
        congr 1
        exact (ridgeLeverage_sqrt10_smul_one hd (ω t)).2.2.2
      simp_rw [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ)), one_div, inv_pow]
    have hμS : (5 : ℝ) / 6 ≤ μ.real (S : Set (Fin m → Fin d)) := by
      have hsum_meas : ∀ T : Finset (Fin m → Fin d),
          μ.real (T : Set (Fin m → Fin d)) = ∑ ω ∈ T, μ.real {ω} := by
        intro T
        induction T using Finset.induction with
        | empty => simp
        | @insert a T' ha ih =>
          rw [Finset.coe_insert, Set.insert_eq,
            measureReal_union (Set.disjoint_singleton_left.mpr ha) T'.measurableSet,
            ih, Finset.sum_insert ha]
      rw [hsum_meas S]
      simp_rw [hsing, Finset.sum_const, nsmul_eq_mul]
      have hdm : (0 : ℝ) < (d : ℝ) ^ m := by positivity
      calc (5 : ℝ) / 6 = ((5 : ℝ) / 6 * (d : ℝ) ^ m) * ((d : ℝ) ^ m)⁻¹ := by
            field_simp [hdm.ne']
        _ ≤ (S.card : ℝ) * ((d : ℝ) ^ m)⁻¹ :=
            mul_le_mul_of_nonneg_right hcard_S (inv_nonneg.mpr hdm.le)
    have hsub : {ω : Fin m → Fin d |
        (1 - (1 / 4 : ℝ)) • ridgeGram X 1 ≤
            ridgeGram (rowSubsampleSketch (𝕜 := ℝ) p ω * X) 1 ∧
          ridgeGram (rowSubsampleSketch (𝕜 := ℝ) p ω * X) 1 ≤
            (1 + (1 / 4 : ℝ)) • ridgeGram X 1} ⊆
        (S : Set (Fin m → Fin d))ᶜ := fun ω ⟨hlo, _⟩ hωS ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hωS
      obtain ⟨j, hj⟩ := hωS.2
      rw [hp_eq] at hlo
      obtain ⟨t, ht⟩ := exists_not_mem_range_of_loewner_sqrt10 hd ω hlo j
      exact hj t ht
    have hprob : IsProbabilityMeasure μ :=
      ridgeLeverageProductMeasure_isProbabilityMeasure X 1 hX zero_lt_one m
    have hcompl_meas :
        μ.real (S : Set (Fin m → Fin d))ᶜ = 1 - μ.real (S : Set (Fin m → Fin d)) := by
      rw [measureReal_compl S.measurableSet, probReal_univ]
    linarith [measureReal_mono hsub (measure_ne_top μ _)]

end Witnesses

end Matrix
