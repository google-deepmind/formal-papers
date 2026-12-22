module

public import PaperLib.Probability.Concentration.HansonWright.Basic
public import PaperLib.Probability.Concentration.SubGamma
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Concentration.HansonWright.Decoupling
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Finite-Sample Hanson–Wright Quadratic Concentration Bounds

This module provides a vector-indexed quadratic-form and Frobenius-norm interface together with
explicit finite-sample Hanson–Wright moment-generating function and exponential tail inequalities
for quadratic forms `x ↦ xᵀ A x` of random vectors `X : Ω → (Fin n → ℝ)` with independent
sub-Gaussian coordinates of scale `K : ℝ≥0` (that is, `HasSubgaussianMGF (fun ω ↦ X ω i) (K ^ 2) P`
for each coordinate `i`).

## Main definitions and results

* `ProbabilityTheory.QuadraticConc.quadFormVec`: the real quadratic form `x ↦ xᵀ A x` for
  `A : Matrix (Fin n) (Fin n) ℝ` and `x : Fin n → ℝ`, with definitional and decomposition API.
* `ProbabilityTheory.QuadraticConc.frobeniusNormSq` and
  `ProbabilityTheory.QuadraticConc.frobeniusNorm`: squared and unsquared Frobenius norms on square
  real matrices without introducing conflicting `Norm` instances, including the operator-norm
  domination inequality `‖A‖ ≤ frobeniusNorm A`.
* `ProbabilityTheory.QuadraticConc.hanson_wright_diag_subGamma` and
  `ProbabilityTheory.QuadraticConc.hanson_wright_diag_abs_ge`: diagonal sub-exponential MGF and
  two-sided tail bounds with universal constant `hansonWrightDiagConst = 1 / 1024`.
* `ProbabilityTheory.QuadraticConc.hanson_wright_offdiag_mgf`,
  `ProbabilityTheory.QuadraticConc.hanson_wright_offdiag`, and
  `ProbabilityTheory.QuadraticConc.hanson_wright_offdiag_sharp`: off-diagonal decoupling MGF and
  tail bounds with universal constant `hansonWrightOffDiagConst = 1 / 64`.
* `ProbabilityTheory.QuadraticConc.hanson_wright_subGamma`,
  `ProbabilityTheory.QuadraticConc.hanson_wright_ge`,
  `ProbabilityTheory.QuadraticConc.hanson_wright_le_neg`,
  `ProbabilityTheory.QuadraticConc.hanson_wright_abs_ge`, and
  `ProbabilityTheory.QuadraticConc.hanson_wright_sub_trace_abs_ge`: full finite-sample
  Hanson–Wright sub-gamma MGF and one- and two-sided tail inequalities with universal constant
  `hansonWrightConst = 1 / 2048`.
* `ProbabilityTheory.QuadraticConc.exists_nontrivial_hanson_wright_witness`: concrete 2×2
  all-ones matrix and independent Rademacher vector witness verifying all hypotheses and bounds
  jointly.

All proofs rely solely on standard Lean axioms.

## References

* Yunfan Zhao, *Concentration Inequalities for Sub-Weibull Random Tensors*, arXiv:2509.03439
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator

namespace ProbabilityTheory.QuadraticConc

/-! ### 1. Quadratic Form, Frobenius Norm, and Universal Constants -/

/-- The real quadratic form `x ↦ xᵀ A x` associated with `A : Matrix (Fin n) (Fin n) ℝ` and
`x : Fin n → ℝ`. -/
def quadFormVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  dotProduct x (A.mulVec x)

/-- Definitional unfolding of `quadFormVec`. -/
lemma quadFormVec_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadFormVec A x = dotProduct x (A.mulVec x) := by rfl

/-- Explicit double-sum expansion of `quadFormVec`. -/
theorem quadFormVec_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadFormVec A x = ∑ i : Fin n, ∑ j : Fin n, A i j * x i * x j := by
  simp only [quadFormVec_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Identification of `quadFormVec A (X ω)` with `ProbabilityTheory.quadForm`. -/
theorem quadFormVec_eq_quadForm {n : ℕ} {Ω : Type*} (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Ω → (Fin n → ℝ)) (ω : Ω) :
    quadFormVec A (X ω) = ProbabilityTheory.quadForm A (fun i ω' ↦ X ω' i) ω := by
  rw [quadFormVec_eq_sum, ProbabilityTheory.quadForm_def]

/-- The quadratic form of the zero matrix vanishes identically. -/
@[simp, grind =] lemma quadFormVec_zero_matrix {n : ℕ} (x : Fin n → ℝ) :
    quadFormVec (0 : Matrix (Fin n) (Fin n) ℝ) x = 0 := by
  simp [quadFormVec_def]

/-- The quadratic form evaluated at the zero vector vanishes. -/
@[simp, grind =] lemma quadFormVec_zero_vec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    quadFormVec A 0 = 0 := by
  simp [quadFormVec_def]

/-- Decomposition of `quadFormVec A x` into its diagonal sum and off-diagonal quadratic form. -/
theorem quadFormVec_eq_diag_add_offDiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadFormVec A x = (∑ i : Fin n, A i i * x i ^ 2) + quadFormVec A.offDiagPart x := by
  rw [quadFormVec_eq_quadForm (Ω := Unit) (X := fun _ ↦ x),
    quadFormVec_eq_quadForm (Ω := Unit) (X := fun _ ↦ x)]
  exact ProbabilityTheory.quadForm_eq_diag_add_offDiag A (fun i (_ : Unit) ↦ x i) ()

/-- Squared Frobenius (Hilbert–Schmidt) norm `∑ i, ∑ j, A i j ^ 2` of a square real matrix. -/
def frobeniusNormSq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, A i j ^ 2

/-- Frobenius (Hilbert–Schmidt) norm `√(∑ i, ∑ j, A i j ^ 2)` of a square real matrix. -/
def frobeniusNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : ℝ :=
  Real.sqrt (frobeniusNormSq A)

/-- Definitional unfolding of `frobeniusNormSq`. -/
lemma frobeniusNormSq_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    frobeniusNormSq A = ∑ i : ι, ∑ j : ι, A i j ^ 2 := by rfl

/-- Definitional unfolding of `frobeniusNorm`. -/
lemma frobeniusNorm_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    frobeniusNorm A = Real.sqrt (frobeniusNormSq A) := by rfl

/-- The squared Frobenius norm of the zero matrix is zero. -/
@[simp, grind =] lemma frobeniusNormSq_zero {ι : Type*} [Fintype ι] :
    frobeniusNormSq (0 : Matrix ι ι ℝ) = 0 := by
  simp [frobeniusNormSq_def]

/-- The Frobenius norm of the zero matrix is zero. -/
@[simp, grind =] lemma frobeniusNorm_zero {ι : Type*} [Fintype ι] :
    frobeniusNorm (0 : Matrix ι ι ℝ) = 0 := by
  simp [frobeniusNorm_def]

/-- The squared Frobenius norm is nonnegative. -/
theorem frobeniusNormSq_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The Frobenius norm is nonnegative. -/
theorem frobeniusNorm_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    0 ≤ frobeniusNorm A :=
  Real.sqrt_nonneg _

/-- Squaring the Frobenius norm recovers the squared Frobenius norm. -/
@[simp, grind =] theorem frobeniusNorm_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    frobeniusNorm A ^ 2 = frobeniusNormSq A :=
  Real.sq_sqrt (frobeniusNormSq_nonneg A)

/-- Trace characterization of the squared Frobenius norm: `‖A‖_F² = tr(Aᵀ A)`. -/
theorem frobeniusNormSq_eq_trace_transpose_mul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    frobeniusNormSq A = (Aᵀ * A).trace := by
  rw [frobeniusNormSq_def, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- The squared Frobenius norm is strictly positive if and only if the matrix is nonzero. -/
@[simp, grind =] theorem frobeniusNormSq_pos_iff {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    0 < frobeniusNormSq A ↔ A ≠ 0 := by
  constructor
  · intro hpos hzero
    subst hzero
    simp at hpos
  · intro hA
    by_contra hle
    push Not at hle
    apply hA
    ext i j
    have hsum0 : ∑ i : ι, ∑ j : ι, A i j ^ 2 = 0 :=
      le_antisymm (frobeniusNormSq_def A ▸ hle) (frobeniusNormSq_nonneg A)
    have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      hrow0 j (Finset.mem_univ j))

/-- The Frobenius norm is strictly positive if and only if the matrix is nonzero. -/
@[simp, grind =] theorem frobeniusNorm_pos_iff {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    0 < frobeniusNorm A ↔ A ≠ 0 := by
  rw [frobeniusNorm_def, Real.sqrt_pos, frobeniusNormSq_pos_iff]

/-- Zeroing the diagonal does not increase the squared Frobenius norm. -/
theorem frobeniusNormSq_offDiagPart_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    frobeniusNormSq A.offDiagPart ≤ frobeniusNormSq A :=
  Matrix.sum_sq_offDiagPart_le A

/-- Zeroing the diagonal does not increase the Frobenius norm. -/
theorem frobeniusNorm_offDiagPart_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    frobeniusNorm A.offDiagPart ≤ frobeniusNorm A :=
  Real.sqrt_le_sqrt (frobeniusNormSq_offDiagPart_le A)

/-- The Euclidean operator norm of a square real matrix is bounded above by its Frobenius norm. -/
theorem opNorm_le_frobeniusNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    ‖A‖ ≤ frobeniusNorm A := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobeniusNorm_nonneg A) fun v ↦ ?_
  have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := ι) (n := ι)).trans
      LinearMap.toContinuousLinearMap) A v‖ ^ 2 ≤ (frobeniusNorm A * ‖v‖) ^ 2 := by
    rw [mul_pow, frobeniusNorm_sq, frobeniusNormSq_def, PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun j ↦ A i j) (fun j ↦ v j)
    simpa only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
      using hcs
  exact le_of_sq_le_sq hsq (mul_nonneg (frobeniusNorm_nonneg A) (norm_nonneg v))

/-- Universal constant `1 / 1024` for the diagonal Hanson–Wright tail inequality. -/
def hansonWrightDiagConst : ℝ := 1 / 1024

/-- Definitional unfolding of `hansonWrightDiagConst`. -/
lemma hansonWrightDiagConst_def : hansonWrightDiagConst = 1 / 1024 := by rfl

/-- Positivity of `hansonWrightDiagConst`. -/
theorem hansonWrightDiagConst_pos : 0 < hansonWrightDiagConst := by
  rw [hansonWrightDiagConst_def]; norm_num

/-- Universal constant `1 / 64` for the off-diagonal Hanson–Wright tail inequality. -/
def hansonWrightOffDiagConst : ℝ := 1 / 64

/-- Definitional unfolding of `hansonWrightOffDiagConst`. -/
lemma hansonWrightOffDiagConst_def : hansonWrightOffDiagConst = 1 / 64 := by rfl

/-- Positivity of `hansonWrightOffDiagConst`. -/
theorem hansonWrightOffDiagConst_pos : 0 < hansonWrightOffDiagConst := by
  rw [hansonWrightOffDiagConst_def]; norm_num

/-- Universal constant `1 / 2048` for the full Hanson–Wright tail inequality. -/
def hansonWrightConst : ℝ := 1 / 2048

/-- Definitional unfolding of `hansonWrightConst`. -/
lemma hansonWrightConst_def : hansonWrightConst = 1 / 2048 := by rfl

/-- Positivity of `hansonWrightConst`. -/
theorem hansonWrightConst_pos : 0 < hansonWrightConst := by
  rw [hansonWrightConst_def]; norm_num

/-! ### 2. Private Helper Lemmas -/

private lemma exp_neg_bernstein_le_exp_neg_min {a b v c t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : b ≤ a) (hv : 0 < v) (hc : 0 < c) (ht : 0 ≤ t) :
    Real.exp (-t ^ 2 / (2 * (a * v + b * c * t))) ≤
      Real.exp (-(1 / (4 * a) : ℝ) * min (t ^ 2 / v) (t / c)) := by
  refine Real.exp_le_exp.mpr ?_
  rw [neg_div, neg_mul, neg_le_neg_iff]
  rcases le_total (b * c * t) (a * v) with hcv | hvc
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
      ((le_of_eq (show (1 / (4 * a) : ℝ) * (t ^ 2 / v) = t ^ 2 / (4 * (a * v)) by ring)).trans
        (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)))
  · have ht_pos : 0 < t := by
      by_contra hle; push Not at hle; nlinarith [mul_pos ha hv, mul_pos hb hc]
    have hct : 0 < c * t := mul_pos hc ht_pos
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
      ((le_of_eq (show (1 / (4 * a) : ℝ) * (t / c) = t ^ 2 / (4 * (a * c * t)) by field_simp)).trans
        (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by nlinarith)))

private lemma ne_zero_of_offDiagPart_ne_zero {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.offDiagPart ≠ 0) : A ≠ 0 := by
  intro h0
  apply hA
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, h0]

private lemma sum_diag_sq_le_frobeniusNormSq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    (∑ i : ι, A i i ^ 2) ≤ frobeniusNormSq A := by
  classical
  rw [frobeniusNormSq_def, ← Matrix.sum_diag_sq_add_sum_offDiagPart_sq A]
  linarith [frobeniusNormSq_nonneg A.offDiagPart, frobeniusNormSq_def A.offDiagPart]

/-! ### 3. Diagonal Sub-Exponential Bound -/

/-- **Diagonal sub-gamma MGF bound**: for independent sub-Gaussian coordinates of scale `K`
(`HasSubgaussianMGF (fun ω ↦ X ω i) (K ^ 2) P`), the centered diagonal sum
`∑ i, A i i * (X ω i ^ 2 - ∫ X i ^ 2)` has a two-sided sub-gamma MGF with variance factor
`256 * K ^ 4 * ∑ i, A i i ^ 2` and scale parameter `4 * K ^ 2 * ‖A‖₊`. -/
theorem hanson_wright_diag_subGamma {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → (Fin n → ℝ)} {K : ℝ≥0}
    (hindep : iIndepFun (fun i ω ↦ X ω i) P)
    (hX : ∀ i, HasSubgaussianMGF (fun ω ↦ X ω i) (K ^ 2) P)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    HasTwoSidedSubGammaMGF
      (fun ω ↦ ∑ i : Fin n, A i i * (X ω i ^ 2 - ∫ ω', X ω' i ^ 2 ∂P))
      (256 * K ^ 4 * Real.toNNReal (∑ i : Fin n, A i i ^ 2))
      (4 * K ^ 2 * ‖A‖₊) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hcoord : ∀ i : Fin n, HasTwoSidedSubGammaMGF
      (fun ω ↦ A i i * (X ω i ^ 2 - ∫ ω', X ω' i ^ 2 ∂P))
      (‖A i i‖₊ ^ 2 * (256 * (K ^ 2) ^ 2)) (‖A i i‖₊ * (4 * K ^ 2)) P := fun i ↦
    (hasTwoSidedSubGammaMGF_sq_sub_integral_of_hasSubgaussianMGF (hX i)).const_mul (A i i)
  have hsum := HasTwoSidedSubGammaMGF.sum_of_iIndepFun
    (hindep.comp (fun i x ↦ A i i * (x ^ 2 - ∫ ω', X ω' i ^ 2 ∂P)) fun _ ↦ by fun_prop)
    (s := Finset.univ) (fun i _ ↦ hcoord i)
  refine hsum.mono (le_of_eq ?_) (Finset.sup_le fun i _ ↦ ?_)
  · apply NNReal.coe_injective
    have hnonneg : 0 ≤ ∑ i : Fin n, A i i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    push_cast
    rw [Real.coe_toNNReal _ hnonneg]
    simp only [Real.norm_eq_abs, sq_abs, ← Finset.sum_mul]
    ring
  · rw [mul_comm (‖A i i‖₊) (4 * K ^ 2)]
    have hdiag : ‖A i i‖₊ ≤ ‖A‖₊ := by exact_mod_cast Matrix.abs_diag_le_l2_opNorm A i
    gcongr

/-- **Diagonal two-sided tail bound**: under independent `K`-sub-Gaussian coordinates (`0 < K`)
and nonzero `A`, the centered diagonal quadratic sum satisfies the two-regime Hanson–Wright tail
inequality with universal constant `hansonWrightDiagConst = 1 / 1024`. -/
theorem hanson_wright_diag_abs_ge {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → (Fin n → ℝ)} {K : ℝ≥0}
    (hindep : iIndepFun (fun i ω ↦ X ω i) P)
    (hX : ∀ i, HasSubgaussianMGF (fun ω ↦ X ω i) (K ^ 2) P)
    (hK : 0 < (K : ℝ)) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ i : Fin n, A i i * (X ω i ^ 2 - ∫ ω', X ω' i ^ 2 ∂P)|} ≤
      2 * Real.exp (-hansonWrightDiagConst *
        min (t ^ 2 / ((K : ℝ) ^ 4 * frobeniusNorm A ^ 2)) (t / ((K : ℝ) ^ 2 * ‖A‖))) := by
  have hnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hfrob_pos : 0 < frobeniusNorm A ^ 2 := by
    rw [frobeniusNorm_sq]; exact (frobeniusNormSq_pos_iff A).mpr hA
  have hmgf := (hanson_wright_diag_subGamma hindep hX A).mono
    (v' := 256 * K ^ 4 * Real.toNNReal (frobeniusNormSq A))
    (by gcongr; exact sum_diag_sq_le_frobeniusNormSq A) le_rfl
  refine (hmgf.measureReal_abs_ge_le ht).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  have hcast : ((256 * K ^ 4 * Real.toNNReal (frobeniusNormSq A) : ℝ≥0) : ℝ) =
      256 * ((K : ℝ) ^ 4 * frobeniusNorm A ^ 2) := by
    push_cast; rw [Real.coe_toNNReal _ (frobeniusNormSq_nonneg A), frobeniusNorm_sq]; ring
  have hscale : ((4 * K ^ 2 * ‖A‖₊ : ℝ≥0) : ℝ) = 4 * ((K : ℝ) ^ 2 * ‖A‖) := by
    push_cast; ring
  rw [hcast, hscale, hansonWrightDiagConst_def]
  simpa only [show (4 * 256 : ℝ) = 1024 by norm_num] using
    exp_neg_bernstein_le_exp_neg_min (a := 256) (b := 4)
      (v := (K : ℝ) ^ 4 * frobeniusNorm A ^ 2) (c := (K : ℝ) ^ 2 * ‖A‖)
      (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity) ht

/-! ### 4. Off-Diagonal Decoupling and Gaussian Comparison Bounds -/

/-- **Off-diagonal sub-gamma MGF bound**: via Bourgain decoupling and Gaussian comparison, the
off-diagonal quadratic form `quadFormVec A.offDiagPart (X ω)` has a two-sided sub-gamma MGF with
parameters `(16 * K ^ 4 * ‖A.offDiagPart‖_F², 4 * K ^ 2 * ‖A‖₊)`. -/
theorem hanson_wright_offdiag_mgf {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → (Fin n → ℝ)} {K : ℝ≥0}
    (hindep : iIndepFun (fun i ω ↦ X ω i) P)
    (hX : ∀ i, HasSubgaussianMGF (fun ω ↦ X ω i) (K ^ 2) P)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    HasTwoSidedSubGammaMGF (fun ω ↦ quadFormVec A.offDiagPart (X ω))
      (16 * K ^ 4 * Real.toNNReal (frobeniusNormSq A.offDiagPart))
      (4 * K ^ 2 * ‖A‖₊) P := by
  have h := hindep.hasTwoSidedSubGammaMGF_quadForm_offDiagPart hX A
  have hfun : (fun ω ↦ quadFormVec A.offDiagPart (X ω)) =
      ProbabilityTheory.quadForm A.offDiagPart (fun i ω' ↦ X ω' i) :=
    funext fun ω ↦ quadFormVec_eq_quadForm A.offDiagPart X ω
  rw [hfun, frobeniusNormSq_def]
  simpa only [show (16 : ℝ≥0) * (K ^ 2) ^ 2 = 16 * K ^ 4 by ring] using h

/-- **Sharper off-diagonal Hanson–Wright tail bound**: when `A.offDiagPart ≠ 0`, the off-diagonal
quadratic form concentrates with variance proxy `K ^ 4 * frobeniusNorm A.offDiagPart ^ 2` and
universal constant `hansonWrightOffDiagConst = 1 / 64`. -/
theorem hanson_wright_offdiag_sharp {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → (Fin n → ℝ)} {K : ℝ≥0}
    (hindep : iIndepFun (fun i ω ↦ X ω i) P)
    (hX : ∀ i, HasSubgaussianMGF (fun ω ↦ X ω i) (K ^ 2) P)
    (hK : 0 < (K : ℝ)) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.offDiagPart ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |quadFormVec A.offDiagPart (X ω)|} ≤
      2 * Real.exp (-hansonWrightOffDiagConst *
        min (t ^ 2 / ((K : ℝ) ^ 4 * frobeniusNorm A.offDiagPart ^ 2))
          (t / ((K : ℝ) ^ 2 * ‖A‖))) := by
  have hnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr (ne_zero_of_offDiagPart_ne_zero hA)
  have hfrob_pos : 0 < frobeniusNorm A.offDiagPart ^ 2 := by
    rw [frobeniusNorm_sq]; exact (frobeniusNormSq_pos_iff A.offDiagPart).mpr hA
  refine ((hanson_wright_offdiag_mgf hindep hX A).measureReal_abs_ge_le ht).trans
    (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  have hcast : ((16 * K ^ 4 * Real.toNNReal (frobeniusNormSq A.offDiagPart) : ℝ≥0) : ℝ) =
      16 * ((K : ℝ) ^ 4 * frobeniusNorm A.offDiagPart ^ 2) := by
    push_cast
    rw [Real.coe_toNNReal _ (frobeniusNormSq_nonneg A.offDiagPart), frobeniusNorm_sq]
    ring
  have hscale : ((4 * K ^ 2 * ‖A‖₊ : ℝ≥0) : ℝ) = 4 * ((K : ℝ) ^ 2 * ‖A‖) := by
    push_cast; ring
  rw [hcast, hscale, hansonWrightOffDiagConst_def]
  simpa only [show (4 * 16 : ℝ) = 64 by norm_num] using
    exp_neg_bernstein_le_exp_neg_min (a := 16) (b := 4)
      (v := (K : ℝ) ^ 4 * frobeniusNorm A.offDiagPart ^ 2) (c := (K : ℝ) ^ 2 * ‖A‖)
      (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity) ht

/-- **Off-diagonal Hanson–Wright tail bound**: for every nonzero matrix `A ≠ 0` and `0 < K`, the
off-diagonal quadratic form satisfies the two-regime tail bound with `frobeniusNorm A ^ 2` and
universal constant `hansonWrightOffDiagConst = 1 / 64`. -/
theorem hanson_wright_offdiag {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → (Fin n → ℝ)} {K : ℝ≥0}
    (hindep : iIndepFun (fun i ω ↦ X ω i) P)
    (hX : ∀ i, HasSubgaussianMGF (fun ω ↦ X ω i) (K ^ 2) P)
    (hK : 0 < (K : ℝ)) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |quadFormVec A.offDiagPart (X ω)|} ≤
      2 * Real.exp (-hansonWrightOffDiagConst *
        min (t ^ 2 / ((K : ℝ) ^ 4 * frobeniusNorm A ^ 2)) (t / ((K : ℝ) ^ 2 * ‖A‖))) := by
  have hnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hfrob_pos : 0 < frobeniusNorm A ^ 2 := by
    rw [frobeniusNorm_sq]; exact (frobeniusNormSq_pos_iff A).mpr hA
  have hmgf := (hanson_wright_offdiag_mgf hindep hX A).mono
    (v' := 16 * K ^ 4 * Real.toNNReal (frobeniusNormSq A))
    (by gcongr; exact frobeniusNormSq_offDiagPart_le A) le_rfl
  refine (hmgf.measureReal_abs_ge_le ht).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  have hcast : ((16 * K ^ 4 * Real.toNNReal (frobeniusNormSq A) : ℝ≥0) : ℝ) =
      16 * ((K : ℝ) ^ 4 * frobeniusNorm A ^ 2) := by
    push_cast; rw [Real.coe_toNNReal _ (frobeniusNormSq_nonneg A), frobeniusNorm_sq]; ring
  have hscale : ((4 * K ^ 2 * ‖A‖₊ : ℝ≥0) : ℝ) = 4 * ((K : ℝ) ^ 2 * ‖A‖) := by
    push_cast; ring
  rw [hcast, hscale, hansonWrightOffDiagConst_def]
  simpa only [show (4 * 16 : ℝ) = 64 by norm_num] using
    exp_neg_bernstein_le_exp_neg_min (a := 16) (b := 4)
      (v := (K : ℝ) ^ 4 * frobeniusNorm A ^ 2) (c := (K : ℝ) ^ 2 * ‖A‖)
      (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity) ht

/-! ### 5. Full Finite-Sample Hanson–Wright Inequality -/

/-- **Full Hanson–Wright sub-gamma MGF bound**: for independent `K`-sub-Gaussian coordinates
(`HasSubgaussianMGF (fun ω ↦ X ω i) (K ^ 2) P`) and any square matrix `A`, the centered quadratic
form `quadFormVec A (X ω) - ∫ quadFormVec A (X ω')` satisfies `HasTwoSidedSubGammaMGF` with
parameters `(512 * K ^ 4 * ‖A‖_F², 8 * K ^ 2 * ‖A‖₊)`. -/
theorem hanson_wright_subGamma {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → (Fin n → ℝ)} {K : ℝ≥0}
    (hindep : iIndepFun (fun i ω ↦ X ω i) P)
    (hX : ∀ i, HasSubgaussianMGF (fun ω ↦ X ω i) (K ^ 2) P)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    HasTwoSidedSubGammaMGF
      (fun ω ↦ quadFormVec A (X ω) - ∫ ω', quadFormVec A (X ω') ∂P)
      (512 * K ^ 4 * Real.toNNReal (frobeniusNormSq A))
      (8 * K ^ 2 * ‖A‖₊) P := by
  have h := hindep.hasTwoSidedSubGammaMGF_quadForm_sub_integral hX A
  simp_rw [quadFormVec_eq_quadForm]
  rw [frobeniusNormSq_def]
  simpa only [show (512 : ℝ≥0) * (K ^ 2) ^ 2 = 512 * K ^ 4 by ring] using h

private lemma hanson_wright_exp_le {n : ℕ} {K : ℝ≥0} (hK : 0 < (K : ℝ))
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t ^ 2 / (2 * (((512 * K ^ 4 * Real.toNNReal (frobeniusNormSq A) : ℝ≥0) : ℝ) +
      ((8 * K ^ 2 * ‖A‖₊ : ℝ≥0) : ℝ) * t))) ≤
      Real.exp (-hansonWrightConst *
        min (t ^ 2 / ((K : ℝ) ^ 4 * frobeniusNorm A ^ 2)) (t / ((K : ℝ) ^ 2 * ‖A‖))) := by
  have hnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hfrob_pos : 0 < frobeniusNorm A ^ 2 := by
    rw [frobeniusNorm_sq]; exact (frobeniusNormSq_pos_iff A).mpr hA
  have hcast : ((512 * K ^ 4 * Real.toNNReal (frobeniusNormSq A) : ℝ≥0) : ℝ) =
      512 * ((K : ℝ) ^ 4 * frobeniusNorm A ^ 2) := by
    push_cast; rw [Real.coe_toNNReal _ (frobeniusNormSq_nonneg A), frobeniusNorm_sq]; ring
  have hscale : ((8 * K ^ 2 * ‖A‖₊ : ℝ≥0) : ℝ) = 8 * ((K : ℝ) ^ 2 * ‖A‖) := by
    push_cast; ring
  rw [hcast, hscale, hansonWrightConst_def]
  simpa only [show (4 * 512 : ℝ) = 2048 by norm_num] using
    exp_neg_bernstein_le_exp_neg_min (a := 512) (b := 8)
      (v := (K : ℝ) ^ 4 * frobeniusNorm A ^ 2) (c := (K : ℝ) ^ 2 * ‖A‖)
      (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity) ht

/-- **Upper one-sided Hanson–Wright inequality**: exponential upper-tail bound for
`quadFormVec A (X ω) - ∫ quadFormVec A (X ω') ∂P` with universal constant
`hansonWrightConst = 1 / 2048`. -/
theorem hanson_wright_ge {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → (Fin n → ℝ)} {K : ℝ≥0}
    (hindep : iIndepFun (fun i ω ↦ X ω i) P)
    (hX : ∀ i, HasSubgaussianMGF (fun ω ↦ X ω i) (K ^ 2) P)
    (hK : 0 < (K : ℝ)) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ quadFormVec A (X ω) - ∫ ω', quadFormVec A (X ω') ∂P} ≤
      Real.exp (-hansonWrightConst *
        min (t ^ 2 / ((K : ℝ) ^ 4 * frobeniusNorm A ^ 2)) (t / ((K : ℝ) ^ 2 * ‖A‖))) :=
  ((hanson_wright_subGamma hindep hX A).right.measureReal_ge_le ht).trans
    (hanson_wright_exp_le hK hA ht)

/-- **Lower one-sided Hanson–Wright inequality**: exponential lower-tail bound for
`quadFormVec A (X ω) - ∫ quadFormVec A (X ω') ∂P` with universal constant
`hansonWrightConst = 1 / 2048`. -/
theorem hanson_wright_le_neg {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → (Fin n → ℝ)} {K : ℝ≥0}
    (hindep : iIndepFun (fun i ω ↦ X ω i) P)
    (hX : ∀ i, HasSubgaussianMGF (fun ω ↦ X ω i) (K ^ 2) P)
    (hK : 0 < (K : ℝ)) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | quadFormVec A (X ω) - ∫ ω', quadFormVec A (X ω') ∂P ≤ -t} ≤
      Real.exp (-hansonWrightConst *
        min (t ^ 2 / ((K : ℝ) ^ 4 * frobeniusNorm A ^ 2)) (t / ((K : ℝ) ^ 2 * ‖A‖))) := by
  have hset : {ω | quadFormVec A (X ω) - ∫ ω', quadFormVec A (X ω') ∂P ≤ -t} =
      {ω | t ≤ (-(fun ω ↦ quadFormVec A (X ω) - ∫ ω', quadFormVec A (X ω') ∂P)) ω} := by
    ext ω; dsimp; constructor <;> intro h <;> linarith
  rw [hset]
  exact ((hanson_wright_subGamma hindep hX A).neg_right.measureReal_ge_le ht).trans
    (hanson_wright_exp_le hK hA ht)

/-- **Two-sided finite-sample Hanson–Wright inequality**: for independent `K`-sub-Gaussian
coordinates (`0 < K`) and any nonzero square matrix `A`, the deviation
`|quadFormVec A (X ω) - ∫ quadFormVec A (X ω') ∂P|` satisfies the two-regime exponential tail
bound with universal constant `hansonWrightConst = 1 / 2048`. -/
theorem hanson_wright_abs_ge {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → (Fin n → ℝ)} {K : ℝ≥0}
    (hindep : iIndepFun (fun i ω ↦ X ω i) P)
    (hX : ∀ i, HasSubgaussianMGF (fun ω ↦ X ω i) (K ^ 2) P)
    (hK : 0 < (K : ℝ)) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |quadFormVec A (X ω) - ∫ ω', quadFormVec A (X ω') ∂P|} ≤
      2 * Real.exp (-hansonWrightConst *
        min (t ^ 2 / ((K : ℝ) ^ 4 * frobeniusNorm A ^ 2)) (t / ((K : ℝ) ^ 2 * ‖A‖))) :=
  ((hanson_wright_subGamma hindep hX A).measureReal_abs_ge_le ht).trans
    (mul_le_mul_of_nonneg_left (hanson_wright_exp_le hK hA ht) zero_le_two)

/-- **Expectation of a quadratic form with unit-variance coordinates**: if `X` has independent
centered sub-Gaussian coordinates with `∫ ω, X ω i ^ 2 ∂P = 1`, then
`∫ ω, quadFormVec A (X ω) ∂P = A.trace`. -/
theorem integral_quadFormVec_eq_trace {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → (Fin n → ℝ)} {K : ℝ≥0}
    (hindep : iIndepFun (fun i ω ↦ X ω i) P)
    (hX : ∀ i, HasSubgaussianMGF (fun ω ↦ X ω i) (K ^ 2) P)
    (hvar : ∀ i, ∫ ω, X ω i ^ 2 ∂P = 1) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∫ ω, quadFormVec A (X ω) ∂P = A.trace := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  simp_rw [quadFormVec_eq_quadForm]
  rw [ProbabilityTheory.integral_quadForm_eq_sum_diag A hindep (fun i ↦ (hX i).integrable)
    (fun i ↦ ((hX i).memLp 2).integrable_sq)
    (fun i ↦ (hX i).hasTwoSidedSubGammaMGF.integral_eq_zero)]
  simp [hvar, Matrix.trace, Matrix.diag]

/-- **Isotropic (unit-variance) Hanson–Wright inequality**: when `∀ i, ∫ ω, X ω i ^ 2 ∂P = 1`,
`∫ quadFormVec A (X ω) ∂P = A.trace`, yielding the two-sided tail bound around `A.trace`. -/
theorem hanson_wright_sub_trace_abs_ge {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → (Fin n → ℝ)} {K : ℝ≥0}
    (hindep : iIndepFun (fun i ω ↦ X ω i) P)
    (hX : ∀ i, HasSubgaussianMGF (fun ω ↦ X ω i) (K ^ 2) P)
    (hvar : ∀ i, ∫ ω, X ω i ^ 2 ∂P = 1)
    (hK : 0 < (K : ℝ)) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |quadFormVec A (X ω) - A.trace|} ≤
      2 * Real.exp (-hansonWrightConst *
        min (t ^ 2 / ((K : ℝ) ^ 4 * frobeniusNorm A ^ 2)) (t / ((K : ℝ) ^ 2 * ‖A‖))) := by
  rw [← integral_quadFormVec_eq_trace hindep hX hvar A]
  exact hanson_wright_abs_ge hindep hX hK hA ht

/-! ### 6. Non-Degenerate Witness -/

/-- **Non-degenerate Hanson–Wright witness**: the 2×2 all-ones matrix `A = ![![1, 1], ![1, 1]]`
(`A ≠ 0`, `A.offDiagPart ≠ 0`, `frobeniusNormSq A = 4`) and an independent Rademacher vector
`X : (Fin 2 → ℝ) → (Fin 2 → ℝ)` on `Measure.pi (fun _ : Fin 2 ↦ rademacherMeasure)` jointly
satisfy all hypotheses and both the full isotropic and sharp off-diagonal Hanson–Wright bounds. -/
theorem exists_nontrivial_hanson_wright_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (P : Measure (Fin 2 → ℝ)) (X : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      IsProbabilityMeasure P ∧
      A = ![![1, 1], ![1, 1]] ∧
      A ≠ 0 ∧ A.offDiagPart ≠ 0 ∧ frobeniusNormSq A = 4 ∧
      iIndepFun (fun i ω ↦ X ω i) P ∧
      (∀ i, HasSubgaussianMGF (fun ω ↦ X ω i) ((1 : ℝ≥0) ^ 2) P) ∧
      (∀ i, ∫ ω, X ω i ^ 2 ∂P = 1) ∧
      (∀ t : ℝ, 0 ≤ t →
        P.real {ω | t ≤ |quadFormVec A (X ω) - A.trace|} ≤
          2 * Real.exp (-hansonWrightConst *
            min (t ^ 2 / ((1 : ℝ) ^ 4 * frobeniusNorm A ^ 2)) (t / ((1 : ℝ) ^ 2 * ‖A‖)))) ∧
      (∀ t : ℝ, 0 ≤ t →
        P.real {ω | t ≤ |quadFormVec A.offDiagPart (X ω)|} ≤
          2 * Real.exp (-hansonWrightOffDiagConst *
            min (t ^ 2 / ((1 : ℝ) ^ 4 * frobeniusNorm A.offDiagPart ^ 2))
              (t / ((1 : ℝ) ^ 2 * ‖A‖)))) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![1, 1]]
  let P : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
  let X : (Fin 2 → ℝ) → (Fin 2 → ℝ) := id
  have hA0 : A ≠ 0 := by
    intro h
    have h00 : A 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := congr_fun (congr_fun h 0) 0
    norm_num [A] at h00
  have hAoff : A.offDiagPart ≠ 0 := by
    intro h
    have h01 : A.offDiagPart 0 1 = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 :=
      congr_fun (congr_fun h 0) 1
    rw [Matrix.offDiagPart_apply_of_ne A (by decide : (0 : Fin 2) ≠ 1)] at h01
    norm_num [A] at h01
  have hfrob : frobeniusNormSq A = 4 := by
    rw [frobeniusNormSq_def, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, A, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hindep : iIndepFun (fun i ω ↦ X ω i) P :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hlaw : ∀ i : Fin 2, HasLaw (fun ω ↦ X ω i) TauCeti.Probability.rademacherMeasure P :=
    fun i ↦
      { aemeasurable := (measurable_pi_apply i).aemeasurable
        map_eq := (MeasureTheory.measurePreserving_eval
          (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) i).map_eq }
  have hsubg : ∀ i : Fin 2, HasSubgaussianMGF (fun ω ↦ X ω i) ((1 : ℝ≥0) ^ 2) P := fun i ↦ by
    simpa only [one_pow] using hasSubgaussianMGF_of_hasLaw_rademacherMeasure (hlaw i)
  have hvar : ∀ i : Fin 2, ∫ ω, X ω i ^ 2 ∂P = 1 := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) i
    have hint := MeasureTheory.integral_map (μ := P) (φ := fun ω : Fin 2 → ℝ ↦ ω i)
      (measurable_pi_apply i).aemeasurable (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    rw [hmp.map_eq] at hint
    simp [X, ← hint]
  exact ⟨A, P, X, inferInstance, rfl, hA0, hAoff, hfrob, hindep, hsubg, hvar,
    fun t ht ↦ hanson_wright_sub_trace_abs_ge hindep hsubg hvar one_pos hA0 ht,
    fun t ht ↦ hanson_wright_offdiag_sharp hindep hsubg one_pos hAoff ht⟩

end ProbabilityTheory.QuadraticConc
