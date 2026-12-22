module

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import PaperLib.Probability.RandomMatrix.Hermitization
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Jordan–Wielandt Vector Dilation and Dimension-Free Vector Bernstein Inequalities

For real Euclidean vectors and arbitrary real inner product spaces, this module develops
Jordan–Wielandt symmetric vector dilation (`EuclideanSpace.hermitDilation`) via Girko's block
hermitization `PaperLib.Matrix.hermitize` and deduces dimension-free without-replacement and
independent vector Bernstein concentration inequalities:

1. **Jordan–Wielandt Euclidean vector dilation**:
   For `v : EuclideanSpace ℝ d`, `EuclideanSpace.hermitDilation v` is defined as
   `PaperLib.Matrix.hermitize (Matrix.replicateCol (Fin 1) v.ofLp)`, bundled as a linear isometry
   `EuclideanSpace.hermitDilationLI` on finite `d`, with symmetry, zero trace, operator-norm and
   largest-eigenvalue identities `‖hermitDilation v‖ = ‖v‖` and
   `(hermitDilation v).lambdaMax = ‖v‖`, block-diagonal square formula, trace `2 * ‖v‖ ^ 2`, and
   weighted-sum-of-squares identities (positive semidefiniteness, trace
   `2 * ∑ i ∈ s, w i * ‖v i‖ ^ 2`, operator norm `∑ i ∈ s, w i * ‖v i‖ ^ 2`, and intrinsic
   dimension `= 2` when nonzero and `≤ 2` always).
2. **Scalar Bernstein quantile algebra**:
   `Real.three_quarters_lt_log_eight_div_of_le_two` (`3 / 4 < log (8 / δ)` for `0 < δ ≤ 2`) and
   `ProbabilityTheory.bernstein_log_eight_div_le_of_le_two` inverting the Bernstein exponent at
   `s = 2 * b * log (8 / δ)` whenever `v ≤ b ^ 2`, together with the `δ ≤ 1` specializations
   `Real.three_quarters_lt_log_eight_div` and `ProbabilityTheory.bernstein_log_eight_div_le`.
3. **Dimension-free vector Bernstein inequalities**:
   In any real inner product space `E` (requiring neither completeness nor finite dimensionality
   for finite families), finite families span a finite-dimensional subspace isometric to
   `EuclideanSpace ℝ (Fin r)`. Because `(hermitDilation w).lambdaMax = ‖w‖`, pulling back the
   one-sided intrinsic-dimension Matrix Bernstein inequalities along `hermitDilationLI` yields
   exponential tail bounds with sharp prefactor `2 * 2 = 4` for sampling without replacement
   (`probReal_norm_sum_withoutReplacement_ge_le`, `probReal_norm_sum_castLE_ge_le`),
   confidence-level bounds at failure probability `δ / 2` and `δ`
   (`probReal_norm_sum_withoutReplacement_ge_two_mul_log_le_half`,
   `probReal_norm_sum_withoutReplacement_ge_two_mul_log_le`,
   `one_sub_half_le_probReal_norm_sum_withoutReplacement_sq_le`,
   `one_sub_half_le_probReal_norm_sum_castLE_sq_le`,
   `one_sub_le_probReal_norm_sum_withoutReplacement_sq_le`,
   `one_sub_le_probReal_norm_sum_castLE_sq_le`), independent sampling with replacement
   (`probReal_norm_sum_withReplacement_ge_le`), and general independent bounded zero-mean vector
   sums (`probReal_norm_sum_euclidean_indep_ge_le`, `probReal_norm_sum_indep_ge_le`).
4. **Concrete positive and sharpness witnesses**:
   A `EuclideanSpace ℝ (Fin 2)` dilation and without-replacement witness with `intrinsicDim = 2`
   and exact tail probability `1`, alongside sharpness witnesses at `(s = 0, σ_sq = 0)` and
   `δ = 0`.

## Main declarations

* `EuclideanSpace.hermitDilation`, `EuclideanSpace.hermitDilation_def`,
  `EuclideanSpace.hermitDilation_zero`, `EuclideanSpace.hermitDilation_add`,
  `EuclideanSpace.hermitDilation_neg`, `EuclideanSpace.hermitDilation_sub`,
  `EuclideanSpace.hermitDilation_smul`, `EuclideanSpace.isSymm_hermitDilation`,
  `EuclideanSpace.trace_hermitDilation`, `EuclideanSpace.norm_hermitDilation`,
  `EuclideanSpace.lambdaMax_hermitDilation`, `EuclideanSpace.hermitDilationLI`,
  `EuclideanSpace.hermitDilationLI_apply`
* `EuclideanSpace.hermitDilation_sq`, `EuclideanSpace.trace_hermitDilation_sq`,
  `EuclideanSpace.posSemidef_sum_smul_hermitDilation_sq`,
  `EuclideanSpace.trace_sum_smul_hermitDilation_sq`,
  `EuclideanSpace.norm_sum_smul_hermitDilation_sq`,
  `EuclideanSpace.intrinsicDim_sum_smul_hermitDilation_sq_eq_two`,
  `EuclideanSpace.intrinsicDim_sum_smul_hermitDilation_sq_le_two`
* `Real.three_quarters_lt_log_eight_div_of_le_two`, `Real.three_quarters_lt_log_eight_div`,
  `ProbabilityTheory.bernstein_log_eight_div_le_of_le_two`,
  `ProbabilityTheory.bernstein_log_eight_div_le`
* `ProbabilityTheory.probReal_norm_sum_withoutReplacement_ge_le`,
  `ProbabilityTheory.probReal_norm_sum_castLE_ge_le`,
  `ProbabilityTheory.probReal_norm_sum_withoutReplacement_ge_two_mul_log_le_half`,
  `ProbabilityTheory.probReal_norm_sum_withoutReplacement_ge_two_mul_log_le`,
  `ProbabilityTheory.one_sub_half_le_probReal_norm_sum_withoutReplacement_sq_le`,
  `ProbabilityTheory.one_sub_half_le_probReal_norm_sum_castLE_sq_le`,
  `ProbabilityTheory.one_sub_le_probReal_norm_sum_withoutReplacement_sq_le`,
  `ProbabilityTheory.one_sub_le_probReal_norm_sum_castLE_sq_le`,
  `ProbabilityTheory.probReal_norm_sum_euclidean_indep_ge_le`,
  `ProbabilityTheory.probReal_norm_sum_withReplacement_ge_le`,
  `ProbabilityTheory.probReal_norm_sum_indep_ge_le`
* `EuclideanSpace.hermitDilation_witness_fin_two`,
  `ProbabilityTheory.not_vector_bernstein_withoutReplacement_zero_threshold`,
  `ProbabilityTheory.not_vector_bernstein_withoutReplacement_zero_delta`

## Source correspondence

* J. A. Tropp (2015), *An Introduction to Matrix Concentration Inequalities*, Foundations and
  Trends in Machine Learning 8(1–2), 1–230, Section 2.1.6 and Section 6.3.
* D. Gross and V. Nesme (2010), *Note on sampling without replacing from a finite collection of
  matrices*, arXiv:1001.2738.
-/

public section

noncomputable section

open Finset InnerProductSpace MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Jordan–Wielandt Euclidean Vector Dilation -/

namespace EuclideanSpace

section BasicDilation

variable {d : Type*}

/-- Jordan–Wielandt symmetric matrix dilation of a real Euclidean vector `v : EuclideanSpace ℝ d`,
defined as Girko's block hermitization
`PaperLib.Matrix.hermitize (Matrix.replicateCol (Fin 1) v.ofLp)`. -/
def hermitDilation (v : EuclideanSpace ℝ d) : Matrix (d ⊕ Fin 1) (d ⊕ Fin 1) ℝ :=
  PaperLib.Matrix.hermitize (Matrix.replicateCol (Fin 1) v.ofLp)

/-- Explicit formula for `EuclideanSpace.hermitDilation`. -/
lemma hermitDilation_def (v : EuclideanSpace ℝ d) :
    hermitDilation v = PaperLib.Matrix.hermitize (Matrix.replicateCol (Fin 1) v.ofLp) := by rfl

@[simp, grind =]
lemma hermitDilation_zero : hermitDilation (0 : EuclideanSpace ℝ d) = 0 := by simp [hermitDilation]

/-- Jordan–Wielandt vector dilation preserves addition. -/
lemma hermitDilation_add (u v : EuclideanSpace ℝ d) :
    hermitDilation (u + v) = hermitDilation u + hermitDilation v := by
  rw [hermitDilation, ofLp_add, Matrix.replicateCol_add, PaperLib.Matrix.hermitize_add]; rfl

/-- Jordan–Wielandt vector dilation commutes with negation. -/
lemma hermitDilation_neg (v : EuclideanSpace ℝ d) :
    hermitDilation (-v) = -hermitDilation v := by
  rw [hermitDilation, ofLp_neg, show (-v.ofLp : d → ℝ) = (-1 : ℝ) • v.ofLp by ext; simp,
    Matrix.replicateCol_smul, PaperLib.Matrix.hermitize_real_smul, neg_one_smul]; rfl

/-- Jordan–Wielandt vector dilation preserves subtraction. -/
lemma hermitDilation_sub (u v : EuclideanSpace ℝ d) :
    hermitDilation (u - v) = hermitDilation u - hermitDilation v := by
  rw [sub_eq_add_neg, hermitDilation_add, hermitDilation_neg, ← sub_eq_add_neg]

/-- Jordan–Wielandt vector dilation commutes with real scalar multiplication. -/
lemma hermitDilation_smul (c : ℝ) (v : EuclideanSpace ℝ d) :
    hermitDilation (c • v) = c • hermitDilation v := by
  rw [hermitDilation, ofLp_smul, Matrix.replicateCol_smul, PaperLib.Matrix.hermitize_real_smul]; rfl

/-- The Jordan–Wielandt dilation of any real Euclidean vector is symmetric. -/
theorem isSymm_hermitDilation (v : EuclideanSpace ℝ d) : (hermitDilation v).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (PaperLib.Matrix.isHermitian_hermitize _)

/-- The Jordan–Wielandt dilation of any real Euclidean vector has trace zero. -/
@[simp, grind =]
theorem trace_hermitDilation [Fintype d] (v : EuclideanSpace ℝ d) :
    (hermitDilation v).trace = 0 := PaperLib.Matrix.trace_hermitize _

end BasicDilation

section NormAndSquares

variable {d : Type*} [Fintype d]

private lemma norm_sq_eq_sum_sq (v : EuclideanSpace ℝ d) :
    ‖v‖ ^ 2 = ∑ x : d, (v.ofLp x) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]

private lemma l2_opNorm_replicateCol_fin_one (v : EuclideanSpace ℝ d) :
    ‖Matrix.replicateCol (Fin 1) v.ofLp‖ = ‖v‖ := by
  let T := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
    (Matrix.replicateCol (Fin 1) v.ofLp)
  have hTv (u : EuclideanSpace ℝ (Fin 1)) : T u = (u.ofLp 0) • v := by
    ext i; simp [T, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hnorm_u (u : EuclideanSpace ℝ (Fin 1)) : |u.ofLp 0| = ‖u‖ := by
    have hsq : ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 := (norm_sq_eq_sum_sq u).trans (by simp)
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg u), Real.sqrt_sq_eq_abs, eq_comm] at h
  rw [Matrix.l2_opNorm_def]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound T (norm_nonneg v) fun u ↦ ?_) ?_
  · change ‖T u‖ ≤ ‖v‖ * ‖u‖; rw [hTv u, norm_smul, Real.norm_eq_abs, hnorm_u u, mul_comm]
  · let e₀ : EuclideanSpace ℝ (Fin 1) := toLp 2 (fun _ ↦ (1 : ℝ))
    have hle := T.le_opNorm e₀
    have he₀ : ‖e₀‖ = 1 := by rw [← hnorm_u e₀]; simp [e₀]
    have hTe₀ : ‖T e₀‖ = ‖v‖ := by rw [hTv e₀]; simp [e₀]
    rwa [hTe₀, he₀, mul_one] at hle

/-- Under the Euclidean operator norm, `EuclideanSpace.hermitDilation` is an exact isometry. -/
@[simp]
theorem norm_hermitDilation [DecidableEq d] (v : EuclideanSpace ℝ d) :
    ‖hermitDilation v‖ = ‖v‖ := by
  rw [hermitDilation, PaperLib.Matrix.l2_opNorm_hermitize, l2_opNorm_replicateCol_fin_one]

/-- Because `EuclideanSpace.hermitDilation v` is conjugate to its negation via
`PaperLib.Matrix.chiralGrading`, its largest eigenvalue equals `‖v‖`. -/
@[simp]
theorem lambdaMax_hermitDilation [DecidableEq d] (v : EuclideanSpace ℝ d) :
    (hermitDilation v).lambdaMax = ‖v‖ := by
  have hsymm := isSymm_hermitDilation v
  let J := PaperLib.Matrix.chiralGrading d (Fin 1) ℝ
  have hJH : J.IsHermitian := PaperLib.Matrix.isHermitian_chiralGrading d (Fin 1) ℝ
  have hneg_le : (-hermitDilation v).lambdaMax ≤ (hermitDilation v).lambdaMax := by
    rw [hsymm.neg.lambdaMax_le_iff_le_smul_one, Matrix.le_iff]
    have hle := Matrix.le_iff.mp ((hsymm.lambdaMax_le_iff_le_smul_one _).mp le_rfl)
    have hconj :
        Jᴴ * ((hermitDilation v).lambdaMax • (1 : Matrix (d ⊕ Fin 1) _ ℝ) - hermitDilation v) * J =
          (hermitDilation v).lambdaMax • 1 - (-hermitDilation v) := by
      rw [hJH.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, PaperLib.Matrix.chiralGrading_mul_self, hermitDilation,
        PaperLib.Matrix.chiralGrading_mul_hermitize_mul_chiralGrading]
    rw [← hconj]; exact hle.conjTranspose_mul_mul_same J
  rw [← norm_hermitDilation v, hsymm.l2_opNorm_eq_max_lambdaMax, max_eq_left hneg_le]

variable (d) in
/-- `EuclideanSpace.hermitDilation` bundled as a linear isometry into `(d ⊕ Fin 1) × (d ⊕ Fin 1)`
matrices equipped with the Euclidean (`ℓ²`) operator norm. -/
def hermitDilationLI [DecidableEq d] :
    EuclideanSpace ℝ d →ₗᵢ[ℝ] Matrix (d ⊕ Fin 1) (d ⊕ Fin 1) ℝ where
  toFun := hermitDilation
  map_add' := hermitDilation_add
  map_smul' := hermitDilation_smul
  norm_map' := norm_hermitDilation

@[simp, grind =]
lemma hermitDilationLI_apply [DecidableEq d] (v : EuclideanSpace ℝ d) :
    hermitDilationLI d v = hermitDilation v := by rfl

private lemma conjTranspose_replicateCol_mul_self_eq_norm_sq (v : EuclideanSpace ℝ d) :
    (Matrix.replicateCol (Fin 1) v.ofLp)ᴴ * Matrix.replicateCol (Fin 1) v.ofLp =
      Matrix.of fun _ _ ↦ ‖v‖ ^ 2 := by
  rw [Matrix.conjTranspose_replicateCol, star_trivial, Matrix.replicateRow_mul_replicateCol,
    norm_sq_eq_sum_sq]
  ext i j; simp only [Matrix.of_apply, dotProduct, sq]

/-- Exact block-diagonal formula for the square of `EuclideanSpace.hermitDilation v`: the top-left
block is the rank-one outer product `v vᵀ` and the `1 × 1` bottom-right block is `‖v‖ ^ 2`. -/
theorem hermitDilation_sq [DecidableEq d] (v : EuclideanSpace ℝ d) :
    hermitDilation v ^ 2 =
      Matrix.fromBlocks
        (Matrix.replicateCol (Fin 1) v.ofLp * (Matrix.replicateCol (Fin 1) v.ofLp)ᴴ) 0 0
        (Matrix.of fun _ _ ↦ ‖v‖ ^ 2) := by
  rw [hermitDilation, PaperLib.Matrix.hermitize_sq, conjTranspose_replicateCol_mul_self_eq_norm_sq]

/-- The trace of `(hermitDilation v) ^ 2` equals `2 * ‖v‖ ^ 2`. -/
@[simp, grind =]
theorem trace_hermitDilation_sq [DecidableEq d] (v : EuclideanSpace ℝ d) :
    (hermitDilation v ^ 2).trace = 2 * ‖v‖ ^ 2 := by
  have htr : (Matrix.replicateCol (Fin 1) v.ofLp * (Matrix.replicateCol (Fin 1) v.ofLp)ᴴ).trace =
      ‖v‖ ^ 2 := by rw [norm_sq_eq_sum_sq]; simp [Matrix.trace, Matrix.mul_apply, sq]
  rw [hermitDilation, show (2 : ℕ) = 2 * (0 + 1) by rfl,
    PaperLib.Matrix.trace_hermitize_pow_two_mul_succ, pow_one, htr]

/-- Any nonnegative weighted sum of squares `∑ i ∈ s, w i • (hermitDilation (v i)) ^ 2` is positive
semidefinite. -/
theorem posSemidef_sum_smul_hermitDilation_sq [DecidableEq d] {ι : Type*} (s : Finset ι)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (v : ι → EuclideanSpace ℝ d) :
    (∑ i ∈ s, w i • (hermitDilation (v i)) ^ 2).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef]
  refine sum_nonneg fun i hi ↦ smul_nonneg (hw i hi) (Matrix.nonneg_iff_posSemidef.mpr ?_)
  have hH : (hermitDilation (v i)).IsHermitian := PaperLib.Matrix.isHermitian_hermitize _
  rw [sq]; nth_rw 1 [← hH.eq]; exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The trace of a weighted sum of squares `∑ i ∈ s, w i • (hermitDilation (v i)) ^ 2` equals
`2 * ∑ i ∈ s, w i * ‖v i‖ ^ 2`. -/
theorem trace_sum_smul_hermitDilation_sq [DecidableEq d] {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (v : ι → EuclideanSpace ℝ d) :
    (∑ i ∈ s, w i • (hermitDilation (v i)) ^ 2).trace = 2 * ∑ i ∈ s, w i * ‖v i‖ ^ 2 := by
  rw [Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, trace_hermitDilation_sq, smul_eq_mul, mul_left_comm _ (2 : ℝ),
    ← mul_sum]

private lemma sum_smul_mulVec {m n ι : Type*} [Fintype n] (s : Finset ι)
    (f : ι → Matrix m n ℝ) (w : ι → ℝ) (x : n → ℝ) :
    (∑ i ∈ s, w i • f i) *ᵥ x = ∑ i ∈ s, w i • (f i *ᵥ x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s' ha ih =>
    rw [sum_insert ha, Matrix.add_mulVec, Matrix.smul_mulVec, ih, sum_insert ha]

/-- Exact Euclidean operator norm of a nonnegative weighted sum of squared dilations:
`‖∑ i ∈ s, w i • (hermitDilation (v i)) ^ 2‖ = ∑ i ∈ s, w i * ‖v i‖ ^ 2`. -/
theorem norm_sum_smul_hermitDilation_sq [DecidableEq d] {ι : Type*} (s : Finset ι)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (v : ι → EuclideanSpace ℝ d) :
    ‖∑ i ∈ s, w i • (hermitDilation (v i)) ^ 2‖ = ∑ i ∈ s, w i * ‖v i‖ ^ 2 := by
  set M := ∑ i ∈ s, w i • (hermitDilation (v i)) ^ 2
  set S := ∑ i ∈ s, w i * ‖v i‖ ^ 2
  have hS_nn : 0 ≤ S := sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)
  let TM := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M
  have hnorm_split (x : EuclideanSpace ℝ (d ⊕ Fin 1)) :
      ‖x‖ ^ 2 = ‖toLp 2 (x.ofLp ∘ Sum.inl)‖ ^ 2 + ‖toLp 2 (x.ofLp ∘ Sum.inr)‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Function.comp_apply]
  have hsingle (i : ι) (x : EuclideanSpace ℝ (d ⊕ Fin 1)) :
      (hermitDilation (v i) ^ 2) *ᵥ x.ofLp =
        Sum.elim (⟪v i, toLp 2 (x.ofLp ∘ Sum.inl)⟫ • (v i).ofLp)
          (fun _ ↦ ‖v i‖ ^ 2 * x.ofLp (Sum.inr 0)) := by
    rw [hermitDilation_sq, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add]; congr 1
    · ext j
      simp only [Matrix.conjTranspose_replicateCol, star_trivial, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Fintype.sum_unique, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
        Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, Function.comp_apply]
      rw [show ∑ y : d, (v i).ofLp j * (v i).ofLp y * x.ofLp (Sum.inl y) =
          (v i).ofLp j * ∑ y : d, x.ofLp (Sum.inl y) * (v i).ofLp y by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, mul_comm]
    · ext k; fin_cases k; simp [Matrix.mulVec, dotProduct]
  have hTM_apply (x : EuclideanSpace ℝ (d ⊕ Fin 1)) :
      (TM x).ofLp =
        Sum.elim (∑ i ∈ s, (w i * ⟪v i, toLp 2 (x.ofLp ∘ Sum.inl)⟫) • (v i).ofLp)
          (fun _ ↦ S * x.ofLp (Sum.inr 0)) := by
    rw [show (TM x).ofLp = M *ᵥ x.ofLp by simp [TM, Matrix.toLpLin_apply],
      sum_smul_mulVec s (fun i ↦ hermitDilation (v i) ^ 2) w x.ofLp]
    simp_rw [hsingle]; ext (j | k)
    · simp [Finset.sum_apply, mul_smul]
    · fin_cases k; simp [Finset.sum_apply, S, sum_mul, mul_assoc]
  rw [Matrix.l2_opNorm_def]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound TM hS_nn fun x ↦ ?_) ?_
  · change ‖TM x‖ ≤ S * ‖x‖
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hS_nn (norm_nonneg x))).mp ?_
    rw [hnorm_split (TM x), hTM_apply x]; simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    set u : EuclideanSpace ℝ d := toLp 2 (x.ofLp ∘ Sum.inl)
    set z : EuclideanSpace ℝ (Fin 1) := toLp 2 (x.ofLp ∘ Sum.inr)
    have htop_le : ‖∑ i ∈ s, (w i * ⟪v i, u⟫) • v i‖ ≤ S * ‖u‖ := calc
      ‖∑ i ∈ s, (w i * ⟪v i, u⟫) • v i‖ ≤ ∑ i ∈ s, ‖(w i * ⟪v i, u⟫) • v i‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, w i * |⟪v i, u⟫| * ‖v i‖ := sum_congr rfl fun i hi ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw i hi)]
      _ ≤ ∑ i ∈ s, w i * (‖v i‖ * ‖u‖) * ‖v i‖ := sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (v i) u) (hw i hi)) (norm_nonneg _)
      _ = S * ‖u‖ := by simp only [S, sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
    calc ‖toLp 2 (∑ i ∈ s, (w i * ⟪v i, u⟫) • (v i).ofLp)‖ ^ 2 +
          ‖toLp 2 (fun _ : Fin 1 ↦ S * x.ofLp (Sum.inr 0))‖ ^ 2
        = ‖∑ i ∈ s, (w i * ⟪v i, u⟫) • v i‖ ^ 2 + S ^ 2 * ‖z‖ ^ 2 := by
          rw [show toLp 2 (∑ i ∈ s, (w i * ⟪v i, u⟫) • (v i).ofLp) =
              ∑ i ∈ s, (w i * ⟪v i, u⟫) • v i by ext j; simp [Finset.sum_apply]]
          simp [z, PiLp.norm_sq_eq_of_L2, mul_pow]
      _ ≤ (S * ‖u‖) ^ 2 + S ^ 2 * ‖z‖ ^ 2 :=
          add_le_add (pow_le_pow_left₀ (norm_nonneg _) htop_le 2) le_rfl
      _ = (S * ‖x‖) ^ 2 := by rw [mul_pow, ← mul_add, ← hnorm_split x, mul_pow]
  · let e₁ : EuclideanSpace ℝ (d ⊕ Fin 1) := toLp 2 (Sum.elim 0 fun _ ↦ (1 : ℝ))
    have he₁ : ‖e₁‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [hnorm_split e₁]; simp [e₁, Sum.elim_comp_inl, Sum.elim_comp_inr, PiLp.norm_sq_eq_of_L2]
    have hTMe₁ : ‖TM e₁‖ = S := (sq_eq_sq₀ (norm_nonneg _) hS_nn).mp <| by
      rw [hnorm_split (TM e₁), hTM_apply e₁]
      simp [e₁, Sum.elim_comp_inl, Sum.elim_comp_inr, PiLp.norm_sq_eq_of_L2]
    have hle := TM.le_opNorm e₁; rwa [hTMe₁, he₁, mul_one] at hle

/-- Whenever the weighted sum of squared norms is nonzero, the variance dilation
`∑ i ∈ s, w i • (hermitDilation (v i)) ^ 2` has intrinsic dimension exactly `2`. -/
theorem intrinsicDim_sum_smul_hermitDilation_sq_eq_two [DecidableEq d] {ι : Type*} {s : Finset ι}
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {v : ι → EuclideanSpace ℝ d}
    (hne : ∑ i ∈ s, w i * ‖v i‖ ^ 2 ≠ 0) :
    (∑ i ∈ s, w i • (hermitDilation (v i)) ^ 2).intrinsicDim = 2 := by
  rw [Matrix.intrinsicDim_def, trace_sum_smul_hermitDilation_sq,
    norm_sum_smul_hermitDilation_sq s hw v, mul_div_cancel_right₀ _ hne]

/-- Unconditional upper bound: for any nonnegative weights, the intrinsic dimension of
`∑ i ∈ s, w i • (hermitDilation (v i)) ^ 2` is at most `2`. -/
theorem intrinsicDim_sum_smul_hermitDilation_sq_le_two [DecidableEq d] {ι : Type*} (s : Finset ι)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (v : ι → EuclideanSpace ℝ d) :
    (∑ i ∈ s, w i • (hermitDilation (v i)) ^ 2).intrinsicDim ≤ 2 := by
  by_cases h0 : ∑ i ∈ s, w i * ‖v i‖ ^ 2 = 0
  · rw [Matrix.intrinsicDim_def, norm_sum_smul_hermitDilation_sq s hw v, h0, div_zero]; norm_num
  · exact (intrinsicDim_sum_smul_hermitDilation_sq_eq_two hw h0).le

end NormAndSquares

end EuclideanSpace

/-! ### 2. Scalar Bernstein Quantile Algebra -/

/-- For every `δ ∈ (0, 2]`, `3 / 4 < Real.log (8 / δ)`. -/
theorem Real.three_quarters_lt_log_eight_div_of_le_two {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    3 / 4 < Real.log (8 / δ) := by
  have h4 : (4 : ℝ) ≤ 8 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hpow : (Real.exp (3 / 4 : ℝ)) ^ 4 < (4 : ℝ) ^ 4 := by
    rw [← exp_natCast_mul, show ((4 : ℕ) : ℝ) * (3 / 4 : ℝ) = 1 + 1 + 1 by norm_num,
      Real.exp_add, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  refine (lt_of_not_ge fun h ↦ ?_).trans_le h4
  linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) h 4]

/-- For every failure tolerance `δ ∈ (0, 1]`, `3 / 4 < Real.log (8 / δ)`. -/
theorem Real.three_quarters_lt_log_eight_div {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    3 / 4 < Real.log (8 / δ) :=
  Real.three_quarters_lt_log_eight_div_of_le_two hδ0 (hδ1.trans (by norm_num))

namespace ProbabilityTheory

/-- Scalar Bernstein quantile inversion at `s = 2 * b * log (8 / δ)`: whenever `0 < b`,
`0 ≤ v ≤ b ^ 2`, and `0 < δ ≤ 2`, the Bernstein exponent satisfies
`log (8 / δ) ≤ ((2 * b * log (8 / δ)) ^ 2 / 2) / (v + b * (2 * b * log (8 / δ)) / 3)`. -/
theorem bernstein_log_eight_div_le_of_le_two {v b δ : ℝ} (hb : 0 < b) (hv : 0 ≤ v) (hvb : v ≤ b ^ 2)
    (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    Real.log (8 / δ) ≤
      ((2 * b * Real.log (8 / δ)) ^ 2 / 2) / (v + b * (2 * b * Real.log (8 / δ)) / 3) := by
  set l := Real.log (8 / δ)
  have hl34 : 3 / 4 < l := Real.three_quarters_lt_log_eight_div_of_le_two hδ0 hδ2
  have hl_pos : 0 < l := by linarith
  rw [le_div_iff₀ (add_pos_of_nonneg_of_pos hv (by positivity))]
  nlinarith [sq_pos_of_pos hb, mul_nonneg hl_pos.le (sub_nonneg.mpr hvb)]

/-- Scalar Bernstein quantile inversion at `s = 2 * b * log (8 / δ)` for `0 < δ ≤ 1`. -/
theorem bernstein_log_eight_div_le {v b δ : ℝ} (hb : 0 < b) (hv : 0 ≤ v) (hvb : v ≤ b ^ 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.log (8 / δ) ≤
      ((2 * b * Real.log (8 / δ)) ^ 2 / 2) / (v + b * (2 * b * Real.log (8 / δ)) / 3) :=
  bernstein_log_eight_div_le_of_le_two hb hv hvb hδ0 (hδ1.trans (by norm_num))

/-! ### 3. Dimension-Free Vector Bernstein Inequalities -/

private lemma exp_neg_sq_div_le_of_pos {s b u σ_sq : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hu : 0 < u) (huσ : u ≤ σ_sq) :
    Real.exp (-(s ^ 2 / 2) / (u + b * s / 3)) ≤
      Real.exp (-(s ^ 2 / 2) / (σ_sq + b * s / 3)) := by
  have hden1 : 0 < u + b * s / 3 := add_pos_of_pos_of_nonneg hu (by positivity)
  rw [neg_div, neg_div]
  exact Real.exp_le_exp.mpr
    (neg_le_neg (div_le_div_of_nonneg_left (by positivity) hden1 (by linarith)))

private lemma exists_euclidean_lift_fin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (v : Fin n → E) (hv_sum : ∑ i : Fin n, v i = 0) :
    ∃ (r : ℕ) (u : Fin n → EuclideanSpace ℝ (Fin r)),
      (∀ i : Fin n, ‖u i‖ = ‖v i‖) ∧ ∑ i : Fin n, u i = 0 ∧
      ∀ {m : ℕ} (f : Fin m → Fin n), ‖∑ i : Fin m, v (f i)‖ = ‖∑ i : Fin m, u (f i)‖ := by
  let S_sub : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  have _ : FiniteDimensional ℝ S_sub := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  let r : ℕ := Module.finrank ℝ S_sub
  let φ : S_sub →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) :=
    (stdOrthonormalBasis ℝ S_sub).repr.toLinearIsometry
  let vS : Fin n → S_sub := fun i ↦ ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
  refine ⟨r, fun i ↦ φ (vS i), fun i ↦ φ.norm_map (vS i), ?_, fun f ↦ ?_⟩
  · have hvS_sum : ∑ i : Fin n, vS i = 0 := Subtype.ext (by simp [vS, hv_sum])
    change ∑ i : Fin n, φ.toLinearMap (vS i) = 0; rw [← map_sum, hvS_sum, map_zero]
  · rw [show ∑ i, v (f i) = S_sub.subtypeₗᵢ (∑ i, vS (f i)) by simp [vS],
      S_sub.subtypeₗᵢ.norm_map, ← φ.norm_map,
      show φ (∑ i, vS (f i)) = ∑ i, φ (vS (f i)) from map_sum φ.toLinearMap _ univ]

section WithoutReplacement

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n m : ℕ}

/-- **Dimension-free vector Bernstein inequality without replacement (exponential tail form)**:
for any real inner product space `E` (requiring neither completeness nor finite dimensionality),
any uniform random permutation `π : Ω → Equiv.Perm (Fin n)` under `μ`, any embedding
`e : Fin m ↪ Fin n`, and any centered finite family `v : Fin n → E` (`∑ i, v i = 0`) with
`‖v i‖ ≤ b` and `((m : ℝ) / (n : ℝ)) * ∑ i, ‖v i‖ ^ 2 ≤ σ_sq`, for every `s ≥ 0` with
`0 < s ∨ 0 < σ_sq`,
`μ.real {ω | s ≤ ‖∑ i : Fin m, v (π ω (e i))‖} ≤ 4 * exp (-(s ^ 2 / 2) / (σ_sq + b * s / 3))`. -/
theorem probReal_norm_sum_withoutReplacement_ge_le (e : Fin m ↪ Fin n)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ) {b σ_sq : ℝ} (hb : 0 ≤ b)
    (hσ : 0 ≤ σ_sq) (v : Fin n → E) (hv_sum : ∑ i : Fin n, v i = 0)
    (hv_bdd : ∀ i : Fin n, ‖v i‖ ≤ b)
    (hv_var : ((m : ℝ) / (n : ℝ)) * ∑ i : Fin n, ‖v i‖ ^ 2 ≤ σ_sq)
    {s : ℝ} (hs : 0 ≤ s) (hnd : 0 < s ∨ 0 < σ_sq) :
    μ.real {ω | s ≤ ‖∑ i : Fin m, v (π ω (e i))‖} ≤
      4 * Real.exp (-(s ^ 2 / 2) / (σ_sq + b * s / 3)) := by
  have _ : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  have hden_σ : 0 ≤ σ_sq + b * s / 3 := add_nonneg hσ (by positivity)
  obtain ⟨r, u, hu_norm, hu_sum, hsum_u⟩ := exists_euclidean_lift_fin v hv_sum
  let X : Fin n → Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℝ :=
    fun i ↦ EuclideanSpace.hermitDilationLI (Fin r) (u i)
  have hX_symm (i : Fin n) : (X i).IsSymm := EuclideanSpace.isSymm_hermitDilation (u i)
  have hX_sum : ∑ i : Fin n, X i = 0 := by
    change ∑ i : Fin n, (EuclideanSpace.hermitDilationLI (Fin r)).toLinearMap (u i) = 0
    rw [← map_sum, hu_sum, map_zero]
  have hX_bdd (i : Fin n) : ‖X i‖ ≤ b := by
    rw [show ‖X i‖ = ‖u i‖ from (EuclideanSpace.hermitDilationLI (Fin r)).norm_map (u i), hu_norm]
    exact hv_bdd i
  have hsum_lam (ω : Ω) :
      ‖∑ i : Fin m, v (π ω (e i))‖ = (∑ i : Fin m, X (π ω (e i))).lambdaMax := by
    rw [hsum_u fun i ↦ π ω (e i), ← EuclideanSpace.lambdaMax_hermitDilation,
      show EuclideanSpace.hermitDilation (∑ i : Fin m, u (π ω (e i))) =
          ∑ i : Fin m, X (π ω (e i)) from
        map_sum (EuclideanSpace.hermitDilationLI (Fin r)).toLinearMap _ univ]
  let w : Fin n → ℝ := fun _ ↦ (m : ℝ) / (n : ℝ)
  have hw_nn : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ w i := fun _ _ ↦ by positivity
  let V : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℝ :=
    ∑ i ∈ (univ : Finset (Fin n)), w i • (EuclideanSpace.hermitDilation (u i)) ^ 2
  have hV_eq : ((m : ℝ) / (n : ℝ)) • ∑ i : Fin n, (X i) ^ 2 = V := by simp [V, X, w, smul_sum]
  have hV_psd : V.PosSemidef := EuclideanSpace.posSemidef_sum_smul_hermitDilation_sq univ hw_nn u
  have hV_norm : ‖V‖ = ((m : ℝ) / (n : ℝ)) * ∑ i : Fin n, ‖v i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sum_smul_hermitDilation_sq univ hw_nn u]
    simp_rw [w, hu_norm, ← mul_sum]
  have hV_dim : V.intrinsicDim ≤ 2 :=
    EuclideanSpace.intrinsicDim_sum_smul_hermitDilation_sq_le_two univ hw_nn u
  simp_rw [hsum_lam]
  by_cases hV0 : V = 0
  · rcases hs.eq_or_lt with rfl | hs_pos
    · have hσ_pos : 0 < σ_sq := hnd.resolve_left (lt_irrefl 0)
      simp only [zero_pow two_ne_zero, zero_div, neg_zero, mul_zero, add_zero, Real.exp_zero,
        mul_one]
      linarith [measureReal_le_one (μ := μ)
        (s := {ω | 0 ≤ (∑ i : Fin m, X (π ω (e i))).lambdaMax}), hσ_pos, hden_σ]
    · have hzero := Matrix.probReal_lambdaMax_sum_withoutReplacement_ge_le e hπ hb X hX_symm
        hX_sum hX_bdd Matrix.PosSemidef.zero (by rw [hV_eq, hV0]) hs (Or.inl hs_pos)
      simp only [Matrix.intrinsicDim_zero, mul_zero, zero_mul] at hzero
      exact hzero.trans (mul_nonneg (by norm_num) (Real.exp_nonneg _))
  · have hmat := Matrix.probReal_lambdaMax_sum_withoutReplacement_ge_le e hπ hb X hX_symm hX_sum
      hX_bdd hV_psd hV_eq.le hs (Or.inr hV0)
    have hexp := exp_neg_sq_div_le_of_pos hb hs (norm_pos_iff.mpr hV0) (hV_norm.trans_le hv_var)
    exact hmat.trans ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hexp (by norm_num)))

/-- Convenience `Fin.castLE` specialization of `probReal_norm_sum_withoutReplacement_ge_le` for
strictly positive threshold `0 < s`. -/
theorem probReal_norm_sum_castLE_ge_le (hm : m ≤ n) {π : Ω → Equiv.Perm (Fin n)}
    (hπ : IsUniformFintype π μ) {b σ_sq : ℝ} (hb : 0 ≤ b) (hσ : 0 ≤ σ_sq) (v : Fin n → E)
    (hv_sum : ∑ i : Fin n, v i = 0) (hv_bdd : ∀ i : Fin n, ‖v i‖ ≤ b)
    (hv_var : ((m : ℝ) / (n : ℝ)) * ∑ i : Fin n, ‖v i‖ ^ 2 ≤ σ_sq) {s : ℝ} (hs : 0 < s) :
    μ.real {ω | s ≤ ‖∑ i : Fin m, v (π ω (Fin.castLE hm i))‖} ≤
      4 * Real.exp (-(s ^ 2 / 2) / (σ_sq + b * s / 3)) :=
  probReal_norm_sum_withoutReplacement_ge_le (Fin.castLEEmb hm) hπ hb hσ v hv_sum hv_bdd hv_var
    hs.le (Or.inl hs)

/-- **Sharp confidence-level without-replacement vector Bernstein bound (`δ / 2`)**: for any real
inner product space `E`, embedding `e : Fin m ↪ Fin n`, uniform permutation
`π : Ω → Equiv.Perm (Fin n)`, centered family `v : Fin n → E` with `∑ i, ‖v i‖ ^ 2 ≤ S_sq`,
`0 < S_sq`, and `0 < δ`,
`μ.real {ω | 2 * √S_sq * log (8 / δ) ≤ ‖∑ i : Fin m, v (π ω (e i))‖} ≤ δ / 2`. -/
theorem probReal_norm_sum_withoutReplacement_ge_two_mul_log_le_half (e : Fin m ↪ Fin n)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ) (v : Fin n → E)
    (hv_sum : ∑ i : Fin n, v i = 0) {S_sq : ℝ} (hv_sq : ∑ i : Fin n, ‖v i‖ ^ 2 ≤ S_sq)
    (hS : 0 < S_sq) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | 2 * Real.sqrt S_sq * Real.log (8 / δ) ≤ ‖∑ i : Fin m, v (π ω (e i))‖} ≤
      δ / 2 := by
  have _ : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  rcases le_or_gt δ 2 with hδ2 | hδ_gt
  · set b := Real.sqrt S_sq
    have hb_pos : 0 < b := Real.sqrt_pos.mpr hS
    have hlog_pos : 0 < Real.log (8 / δ) :=
      lt_trans (by norm_num : (0 : ℝ) < 3 / 4)
        (Real.three_quarters_lt_log_eight_div_of_le_two hδ hδ2)
    set s := 2 * b * Real.log (8 / δ)
    have hs_pos : 0 < s := by positivity
    have hv_bdd (i : Fin n) : ‖v i‖ ≤ b := by
      rw [← Real.sqrt_sq (norm_nonneg (v i))]
      exact Real.sqrt_le_sqrt
        ((single_le_sum (f := fun j : Fin n ↦ ‖v j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (mem_univ i)).trans hv_sq)
    have hmn_le : (m : ℝ) / (n : ℝ) ≤ 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr
          (Nat.cast_le.mpr (by simpa using Fintype.card_le_of_injective e e.injective))
    have hv_var : ((m : ℝ) / (n : ℝ)) * ∑ i : Fin n, ‖v i‖ ^ 2 ≤ S_sq :=
      (mul_le_mul_of_nonneg_right hmn_le (sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
        (by simpa only [one_mul] using hv_sq)
    have htail := probReal_norm_sum_withoutReplacement_ge_le e hπ hb_pos.le hS.le v hv_sum hv_bdd
      hv_var hs_pos.le (Or.inl hs_pos)
    have hquant := bernstein_log_eight_div_le_of_le_two hb_pos hS.le (Real.sq_sqrt hS.le).symm.le
      hδ hδ2
    refine htail.trans ?_
    calc 4 * Real.exp (-(s ^ 2 / 2) / (S_sq + b * s / 3))
        ≤ 4 * Real.exp (-Real.log (8 / δ)) := by
          rw [neg_div]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hquant)) (by norm_num)
      _ = δ / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hδ.ne']; ring
  · exact (measureReal_mono (subset_univ _)).trans (by rw [probReal_univ]; linarith)

/-- **Confidence-level without-replacement vector Bernstein bound (`δ`)**: corollary of
`probReal_norm_sum_withoutReplacement_ge_two_mul_log_le_half` for all `0 < S_sq` and `0 < δ`. -/
theorem probReal_norm_sum_withoutReplacement_ge_two_mul_log_le (e : Fin m ↪ Fin n)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ) (v : Fin n → E)
    (hv_sum : ∑ i : Fin n, v i = 0) {S_sq : ℝ} (hv_sq : ∑ i : Fin n, ‖v i‖ ^ 2 ≤ S_sq)
    (hS : 0 < S_sq) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | 2 * Real.sqrt S_sq * Real.log (8 / δ) ≤ ‖∑ i : Fin m, v (π ω (e i))‖} ≤ δ :=
  (probReal_norm_sum_withoutReplacement_ge_two_mul_log_le_half e hπ v hv_sum hv_sq hS hδ).trans
    (by linarith)

/-- **Sharp high-probability squared-norm vector Bernstein bound without replacement**
(`1 - δ / 2`): for all `0 ≤ S_sq` (including `S_sq = 0`) and all `0 < δ`,
`1 - δ / 2 ≤ μ.real {ω | ‖∑ i : Fin m, v (π ω (e i))‖ ^ 2 ≤ 4 * S_sq * (log (8 / δ)) ^ 2}`. -/
theorem one_sub_half_le_probReal_norm_sum_withoutReplacement_sq_le (e : Fin m ↪ Fin n)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ) (v : Fin n → E)
    (hv_sum : ∑ i : Fin n, v i = 0) {S_sq : ℝ} (hv_sq : ∑ i : Fin n, ‖v i‖ ^ 2 ≤ S_sq)
    (hS : 0 ≤ S_sq) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ / 2 ≤
      μ.real {ω | ‖∑ i : Fin m, v (π ω (e i))‖ ^ 2 ≤ 4 * S_sq * (Real.log (8 / δ)) ^ 2} := by
  classical
  have _ : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  rcases le_or_gt δ 2 with hδ2 | hδ_gt
  · rcases hS.eq_or_lt with rfl | hS_pos
    · have hsum_zero : ∑ i : Fin n, ‖v i‖ ^ 2 = 0 :=
        le_antisymm hv_sq (sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hv0 (i : Fin n) : v i = 0 :=
        norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
          (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_zero i (mem_univ i)
      rw [show {ω : Ω |
          ‖∑ i : Fin m, v (π ω (e i))‖ ^ 2 ≤ 4 * (0 : ℝ) * (Real.log (8 / δ)) ^ 2} =
        univ by ext ω; simp [hv0], probReal_univ]
      linarith
    · let S_good : Set (Equiv.Perm (Fin n)) :=
        {τ | ‖∑ i : Fin m, v (τ (e i))‖ ^ 2 ≤ 4 * S_sq * (Real.log (8 / δ)) ^ 2}
      have hsub : (π ⁻¹' S_good)ᶜ ⊆
          {ω : Ω | 2 * Real.sqrt S_sq * Real.log (8 / δ) ≤ ‖∑ i : Fin m, v (π ω (e i))‖} := by
        intro ω hω
        simp only [mem_compl_iff, Set.mem_preimage, mem_ofPred_eq, S_good, not_le] at hω ⊢
        refine (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_).le
        rwa [mul_pow, mul_pow, Real.sq_sqrt hS_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num]
      have hcompl : μ.real (π ⁻¹' S_good)ᶜ ≤ δ / 2 :=
        (measureReal_mono hsub).trans
          (probReal_norm_sum_withoutReplacement_ge_two_mul_log_le_half e hπ v hv_sum hv_sq
            hS_pos hδ)
      rw [measureReal_compl (hπ.measurable_preimage S_good), probReal_univ] at hcompl
      change 1 - δ / 2 ≤ μ.real (π ⁻¹' S_good); linarith
  · linarith [measureReal_nonneg (μ := μ)
      (s := {ω | ‖∑ i : Fin m, v (π ω (e i))‖ ^ 2 ≤ 4 * S_sq * (Real.log (8 / δ)) ^ 2})]

/-- Convenience `Fin.castLE` specialization of
`one_sub_half_le_probReal_norm_sum_withoutReplacement_sq_le` for all `0 ≤ S_sq` and `0 < δ`. -/
theorem one_sub_half_le_probReal_norm_sum_castLE_sq_le (hm : m ≤ n) {π : Ω → Equiv.Perm (Fin n)}
    (hπ : IsUniformFintype π μ) (v : Fin n → E) (hv_sum : ∑ i : Fin n, v i = 0)
    {S_sq : ℝ} (hv_sq : ∑ i : Fin n, ‖v i‖ ^ 2 ≤ S_sq) (hS : 0 ≤ S_sq) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ / 2 ≤
      μ.real {ω |
        ‖∑ i : Fin m, v (π ω (Fin.castLE hm i))‖ ^ 2 ≤ 4 * S_sq * (Real.log (8 / δ)) ^ 2} :=
  one_sub_half_le_probReal_norm_sum_withoutReplacement_sq_le (Fin.castLEEmb hm) hπ v hv_sum hv_sq
    hS hδ

/-- **High-probability squared-norm vector Bernstein bound without replacement (`1 - δ`)**:
corollary of `one_sub_half_le_probReal_norm_sum_withoutReplacement_sq_le` for all `0 ≤ S_sq`
and `0 < δ`. -/
theorem one_sub_le_probReal_norm_sum_withoutReplacement_sq_le (e : Fin m ↪ Fin n)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ) (v : Fin n → E)
    (hv_sum : ∑ i : Fin n, v i = 0) {S_sq : ℝ} (hv_sq : ∑ i : Fin n, ‖v i‖ ^ 2 ≤ S_sq)
    (hS : 0 ≤ S_sq) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω | ‖∑ i : Fin m, v (π ω (e i))‖ ^ 2 ≤ 4 * S_sq * (Real.log (8 / δ)) ^ 2} :=
  le_trans (by linarith)
    (one_sub_half_le_probReal_norm_sum_withoutReplacement_sq_le e hπ v hv_sum hv_sq hS hδ)

/-- Convenience `Fin.castLE` specialization of
`one_sub_le_probReal_norm_sum_withoutReplacement_sq_le` for all `0 ≤ S_sq` and `0 < δ`. -/
theorem one_sub_le_probReal_norm_sum_castLE_sq_le (hm : m ≤ n) {π : Ω → Equiv.Perm (Fin n)}
    (hπ : IsUniformFintype π μ) (v : Fin n → E) (hv_sum : ∑ i : Fin n, v i = 0)
    {S_sq : ℝ} (hv_sq : ∑ i : Fin n, ‖v i‖ ^ 2 ≤ S_sq) (hS : 0 ≤ S_sq) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤
      μ.real {ω |
        ‖∑ i : Fin m, v (π ω (Fin.castLE hm i))‖ ^ 2 ≤ 4 * S_sq * (Real.log (8 / δ)) ^ 2} :=
  le_trans (by linarith)
    (one_sub_half_le_probReal_norm_sum_castLE_sq_le hm hπ v hv_sum hv_sq hS hδ)

end WithoutReplacement

section IndependentVectorBernstein

/-- **Dimension-free vector Bernstein inequality for independent Euclidean random vectors**:
for independent zero-mean `b`-bounded random vectors `Z i : Ω → EuclideanSpace ℝ d` (`i ∈ s_idx`)
with total variance `∑ i ∈ s_idx, ∫ ‖Z i‖ ^ 2 ≤ σ_sq`, for every `s ≥ 0` with `0 < s ∨ 0 < σ_sq`,
`μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤ 4 * exp (-(s ^ 2 / 2) / (σ_sq + b * s / 3))`. -/
theorem probReal_norm_sum_euclidean_indep_ge_le {d ι Ω : Type*} [Fintype d] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ι → Ω → EuclideanSpace ℝ d}
    (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} {b σ_sq : ℝ} (hb : 0 ≤ b) (hσ : 0 ≤ σ_sq)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    (hZ_var : ∑ i ∈ s_idx, ∫ ω, ‖Z i ω‖ ^ 2 ∂μ ≤ σ_sq)
    {s : ℝ} (hs : 0 ≤ s) (hnd : 0 < s ∨ 0 < σ_sq) :
    μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      4 * Real.exp (-(s ^ 2 / 2) / (σ_sq + b * s / 3)) := by
  classical
  have hden_σ : 0 ≤ σ_sq + b * s / 3 := add_nonneg hσ (by positivity)
  let L := (EuclideanSpace.hermitDilationLI d).toLinearMap.toContinuousLinearMap
  let M : ι → Ω → Matrix (d ⊕ Fin 1) (d ⊕ Fin 1) ℝ := fun i ω ↦ L (Z i ω)
  have hM_eq (i : ι) (ω : Ω) : M i ω = EuclideanSpace.hermitDilation (Z i ω) := rfl
  have hM_ind : iIndepFun M μ := hZ_ind.comp (fun _ ↦ L) (fun _ ↦ L.continuous.measurable)
  have hM_meas (i : ι) : AEMeasurable (M i) μ :=
    L.continuous.measurable.comp_aemeasurable (hZ_meas i)
  have hM_symm (i : ι) (_ : i ∈ s_idx) : ∀ᵐ ω ∂μ, (M i ω).IsSymm :=
    Filter.Eventually.of_forall fun ω ↦ EuclideanSpace.isSymm_hermitDilation (Z i ω)
  have hM_mean (i : ι) (hi : i ∈ s_idx) : ∫ ω, M i ω ∂μ = 0 := by
    have hZ_int := Integrable.of_bound (hZ_meas i).aestronglyMeasurable b (hZ_bdd i hi)
    change ∫ ω, L (Z i ω) ∂μ = 0; rw [L.integral_comp_comm hZ_int, hZ_mean i hi, map_zero]
  have hM_bdd (i : ι) (hi : i ∈ s_idx) : ∀ᵐ ω ∂μ, ‖M i ω‖ ≤ b := by
    filter_upwards [hZ_bdd i hi] with ω hω
    simpa only [hM_eq, EuclideanSpace.norm_hermitDilation] using hω
  have hsum_lam (ω : Ω) : ‖∑ i ∈ s_idx, Z i ω‖ = (∑ i ∈ s_idx, M i ω).lambdaMax := by
    rw [show ∑ i ∈ s_idx, M i ω = EuclideanSpace.hermitDilation (∑ i ∈ s_idx, Z i ω) from
      (map_sum (EuclideanSpace.hermitDilationLI d).toLinearMap (fun i ↦ Z i ω) s_idx).symm,
      EuclideanSpace.lambdaMax_hermitDilation]
  simp_rw [hsum_lam]
  let Q : Matrix (d ⊕ Fin 1) (d ⊕ Fin 1) ℝ := ∑ i ∈ s_idx, ∫ ω, (M i ω) ^ 2 ∂μ
  have hM_sq_int (i : ι) (hi : i ∈ s_idx) : Integrable (fun ω ↦ (M i ω) ^ 2) μ :=
    Integrable.of_bound ((hM_meas i).pow_const 2).aestronglyMeasurable (b ^ 2) (by
      filter_upwards [hM_bdd i hi] with ω hω
      exact (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))
  have hQ_psd : Q.PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef]
    refine sum_nonneg fun i hi ↦ Matrix.nonneg_iff_posSemidef.mpr ?_
    have hpsd_ae : ∀ᵐ ω ∂μ, ((M i ω) ^ 2).PosSemidef := Filter.Eventually.of_forall fun ω ↦ by
      rw [hM_eq]
      simpa only [one_smul, sum_singleton] using
        EuclideanSpace.posSemidef_sum_smul_hermitDilation_sq {i} (w := fun _ ↦ 1)
          (fun _ _ ↦ zero_le_one) (fun _ ↦ Z i ω)
    have hsymm_Q : (∫ ω, (M i ω) ^ 2 ∂μ).IsSymm := by
      let T_tr : Matrix (d ⊕ Fin 1) (d ⊕ Fin 1) ℝ →L[ℝ] Matrix (d ⊕ Fin 1) (d ⊕ Fin 1) ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
            map_smul' := Matrix.transpose_smul }
      have hT_int := (T_tr.integral_comp_comm (hM_sq_int i hi)).symm
      change (∫ ω, (M i ω) ^ 2 ∂μ)ᵀ = ∫ ω, ((M i ω) ^ 2)ᵀ ∂μ at hT_int
      change (∫ ω, (M i ω) ^ 2 ∂μ)ᵀ = ∫ ω, (M i ω) ^ 2 ∂μ; rw [hT_int]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        change ((M i ω) ^ 2)ᵀ = (M i ω) ^ 2
        rw [hM_eq, sq, Matrix.transpose_mul, (EuclideanSpace.isSymm_hermitDilation (Z i ω)).eq])
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hsymm_Q) fun x ↦ ?_
    let Lx : Matrix (d ⊕ Fin 1) (d ⊕ Fin 1) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ star x ⬝ᵥ A *ᵥ x
        map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c A ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
    change 0 ≤ Lx (∫ ω, (M i ω) ^ 2 ∂μ); rw [← Lx.integral_comp_comm (hM_sq_int i hi)]
    exact integral_nonneg_of_ae
      (by filter_upwards [hpsd_ae] with ω hω; exact hω.re_dotProduct_nonneg x)
  let trCLM : Matrix (d ⊕ Fin 1) (d ⊕ Fin 1) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.trace, map_add' := Matrix.trace_add, map_smul' := fun _ _ ↦ by simp }
  have hQ_tr : Q.trace = 2 * ∑ i ∈ s_idx, ∫ ω, ‖Z i ω‖ ^ 2 ∂μ := by
    rw [Matrix.trace_sum, mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
    change trCLM (∫ ω, (M i ω) ^ 2 ∂μ) = 2 * ∫ ω, ‖Z i ω‖ ^ 2 ∂μ
    rw [← trCLM.integral_comp_comm (hM_sq_int i hi), ← integral_const_mul]
    exact integral_congr_ae
      (Filter.Eventually.of_forall fun ω ↦ EuclideanSpace.trace_hermitDilation_sq (Z i ω))
  let botCLM : Matrix (d ⊕ Fin 1) (d ⊕ Fin 1) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A (Sum.inr 0) (Sum.inr 0), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  have hQ_bot : Q (Sum.inr 0) (Sum.inr 0) = ∑ i ∈ s_idx, ∫ ω, ‖Z i ω‖ ^ 2 ∂μ := by
    change botCLM Q = _; rw [map_sum]; refine sum_congr rfl fun i hi ↦ ?_
    rw [← botCLM.integral_comp_comm (hM_sq_int i hi)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      change (EuclideanSpace.hermitDilation (Z i ω) ^ 2) (Sum.inr 0) (Sum.inr 0) = ‖Z i ω‖ ^ 2
      simp [EuclideanSpace.hermitDilation_sq])
  have hQ_norm_ge : ∑ i ∈ s_idx, ∫ ω, ‖Z i ω‖ ^ 2 ∂μ ≤ ‖Q‖ := by
    have hentry := Matrix.norm_apply_le_l2_opNorm Q (Sum.inr 0) (Sum.inr 0)
    rwa [hQ_bot, Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
      at hentry
  have hQ_norm_le : ‖Q‖ ≤ ∑ i ∈ s_idx, ∫ ω, ‖Z i ω‖ ^ 2 ∂μ := calc
    ‖Q‖ ≤ ∑ i ∈ s_idx, ‖∫ ω, (M i ω) ^ 2 ∂μ‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s_idx, ∫ ω, ‖(M i ω) ^ 2‖ ∂μ := sum_le_sum fun _ _ ↦ norm_integral_le_integral_norm _
    _ = ∑ i ∈ s_idx, ∫ ω, ‖Z i ω‖ ^ 2 ∂μ := sum_congr rfl fun i _ ↦ integral_congr_ae
          (Filter.Eventually.of_forall fun ω ↦ by
            change ‖(EuclideanSpace.hermitDilation (Z i ω)) ^ 2‖ = ‖Z i ω‖ ^ 2
            simpa only [one_smul, sum_singleton, one_mul] using
              EuclideanSpace.norm_sum_smul_hermitDilation_sq {i} (w := fun _ ↦ 1)
                (fun _ _ ↦ zero_le_one) (fun _ ↦ Z i ω))
  have hQ_norm : ‖Q‖ = ∑ i ∈ s_idx, ∫ ω, ‖Z i ω‖ ^ 2 ∂μ := le_antisymm hQ_norm_le hQ_norm_ge
  by_cases hQ0 : Q = 0
  · rcases hs.eq_or_lt with rfl | hs_pos
    · have hσ_pos : 0 < σ_sq := hnd.resolve_left (lt_irrefl 0)
      simp only [zero_pow two_ne_zero, zero_div, neg_zero, mul_zero, add_zero, Real.exp_zero,
        mul_one]
      linarith [measureReal_le_one (μ := μ) (s := {ω | 0 ≤ (∑ i ∈ s_idx, M i ω).lambdaMax}),
        hσ_pos, hden_σ]
    · have hzero := Matrix.intrinsic_matrix_bernstein_lambdaMax hM_ind hM_meas hb hM_symm hM_mean
        hM_bdd Matrix.PosSemidef.zero (by change Q ≤ 0; rw [hQ0]) hs (Or.inl hs_pos)
      simp only [Matrix.intrinsicDim_zero, mul_zero, zero_mul] at hzero
      exact hzero.trans (mul_nonneg (by norm_num) (Real.exp_nonneg _))
  · have hQ_pos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
    have hQ_dim : Q.intrinsicDim = 2 := by
      rw [Matrix.intrinsicDim_def, hQ_tr, hQ_norm, mul_div_cancel_right₀ _ (hQ_norm ▸ hQ_pos.ne')]
    have hmat := Matrix.intrinsic_matrix_bernstein_lambdaMax hM_ind hM_meas hb hM_symm hM_mean
      hM_bdd hQ_psd le_rfl hs (Or.inr hQ0)
    have hexp := exp_neg_sq_div_le_of_pos hb hs hQ_pos (hQ_norm.trans_le hZ_var)
    rw [hQ_dim] at hmat
    exact hmat.trans (by linarith [mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 4)])

/-- **Dimension-free vector Bernstein inequality for independent sampling with replacement** in any
real inner product space `E` (requiring neither completeness, measurability on `E`, nor finite
dimensionality): for independent uniform draws `σ i : Ω → Fin n` (`i : Fin m`) from a centered
finite family `v : Fin n → E` (`∑ j, v j = 0`) with `‖v j‖ ≤ b` and
`((m : ℝ) / (n : ℝ)) * ∑ j, ‖v j‖ ^ 2 ≤ σ_sq`, for every `s ≥ 0` with `0 < s ∨ 0 < σ_sq`,
`μ.real {ω | s ≤ ‖∑ i : Fin m, v (σ i ω)‖} ≤ 4 * exp (-(s ^ 2 / 2) / (σ_sq + b * s / 3))`. -/
theorem probReal_norm_sum_withReplacement_ge_le {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n m : ℕ}
    {σ : Fin m → Ω → Fin n} (hσ_ind : iIndepFun σ μ)
    (hσ_unif : ∀ i : Fin m, IsUniformFintype (σ i) μ)
    {b σ_sq : ℝ} (hb : 0 ≤ b) (hσ : 0 ≤ σ_sq) (v : Fin n → E)
    (hv_sum : ∑ j : Fin n, v j = 0) (hv_bdd : ∀ j : Fin n, ‖v j‖ ≤ b)
    (hv_var : ((m : ℝ) / (n : ℝ)) * ∑ j : Fin n, ‖v j‖ ^ 2 ≤ σ_sq)
    {s : ℝ} (hs : 0 ≤ s) (hnd : 0 < s ∨ 0 < σ_sq) :
    μ.real {ω | s ≤ ‖∑ i : Fin m, v (σ i ω)‖} ≤
      4 * Real.exp (-(s ^ 2 / 2) / (σ_sq + b * s / 3)) := by
  obtain ⟨r, u, hu_norm, hu_sum, hsum_u⟩ := exists_euclidean_lift_fin v hv_sum
  let Z : Fin m → Ω → EuclideanSpace ℝ (Fin r) := fun i ω ↦ u (σ i ω)
  have hZ_ind : iIndepFun Z μ := hσ_ind.comp (fun _ ↦ u) (fun _ ↦ measurable_of_finite u)
  have hZ_meas (i : Fin m) : AEMeasurable (Z i) μ :=
    ((measurable_of_finite u).comp (hσ_unif i).measurable_of_discrete).aemeasurable
  have hZ_mean (i : Fin m) (_ : i ∈ (univ : Finset (Fin m))) : ∫ ω, Z i ω ∂μ = 0 := by
    rw [(hσ_unif i).integral_comp u, Fintype.card_fin, hu_sum, smul_zero]
  have hZ_bdd (i : Fin m) (_ : i ∈ (univ : Finset (Fin m))) : ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b :=
    Filter.Eventually.of_forall fun ω ↦ (hu_norm (σ i ω)).trans_le (hv_bdd (σ i ω))
  have hZ_var : ∑ i ∈ (univ : Finset (Fin m)), ∫ ω, ‖Z i ω‖ ^ 2 ∂μ ≤ σ_sq := by
    have hint (i : Fin m) : ∫ ω, ‖Z i ω‖ ^ 2 ∂μ = ((n : ℝ))⁻¹ * ∑ j : Fin n, ‖v j‖ ^ 2 := by
      simpa only [Z, hu_norm, Fintype.card_fin, smul_eq_mul] using
        (hσ_unif i).integral_comp (fun j ↦ ‖v j‖ ^ 2)
    simpa only [hint, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      div_eq_mul_inv] using hv_var
  simp_rw [fun ω ↦ hsum_u fun i ↦ σ i ω]
  exact probReal_norm_sum_euclidean_indep_ge_le hZ_ind hZ_meas hb hσ hZ_mean hZ_bdd hZ_var hs hnd

/-- **Dimension-free vector Bernstein inequality for independent random vectors in a
finite-dimensional real inner product space**: transfers `probReal_norm_sum_euclidean_indep_ge_le`
along `(stdOrthonormalBasis ℝ E).repr` with sharp constant prefactor `4`. -/
theorem probReal_norm_sum_indep_ge_le {E ι Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ι → Ω → E}
    (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} {b σ_sq : ℝ} (hb : 0 ≤ b) (hσ : 0 ≤ σ_sq)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    (hZ_var : ∑ i ∈ s_idx, ∫ ω, ‖Z i ω‖ ^ 2 ∂μ ≤ σ_sq)
    {s : ℝ} (hs : 0 ≤ s) (hnd : 0 < s ∨ 0 < σ_sq) :
    μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      4 * Real.exp (-(s ^ 2 / 2) / (σ_sq + b * s / 3)) := by
  let φ := (stdOrthonormalBasis ℝ E).repr.toContinuousLinearEquiv
  let U : ι → Ω → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun i ω ↦ φ (Z i ω)
  have hU_ind : iIndepFun U μ := hZ_ind.comp (fun _ ↦ φ) (fun _ ↦ φ.continuous.measurable)
  have hU_meas (i : ι) : AEMeasurable (U i) μ :=
    φ.continuous.measurable.comp_aemeasurable (hZ_meas i)
  have hU_norm (i : ι) (ω : Ω) : ‖U i ω‖ = ‖Z i ω‖ :=
    (stdOrthonormalBasis ℝ E).repr.norm_map (Z i ω)
  have hU_mean (i : ι) (hi : i ∈ s_idx) : ∫ ω, U i ω ∂μ = 0 := by
    have hZ_int := Integrable.of_bound (hZ_meas i).aestronglyMeasurable b (hZ_bdd i hi)
    change ∫ ω, φ.toContinuousLinearMap (Z i ω) ∂μ = 0
    rw [φ.toContinuousLinearMap.integral_comp_comm hZ_int, hZ_mean i hi, map_zero]
  have hU_bdd (i : ι) (hi : i ∈ s_idx) : ∀ᵐ ω ∂μ, ‖U i ω‖ ≤ b := by
    filter_upwards [hZ_bdd i hi] with ω hω; rwa [hU_norm]
  have hU_var : ∑ i ∈ s_idx, ∫ ω, ‖U i ω‖ ^ 2 ∂μ ≤ σ_sq := by simpa only [hU_norm] using hZ_var
  have hsum_norm (ω : Ω) : ‖∑ i ∈ s_idx, Z i ω‖ = ‖∑ i ∈ s_idx, U i ω‖ := by
    rw [show ∑ i ∈ s_idx, U i ω = (stdOrthonormalBasis ℝ E).repr (∑ i ∈ s_idx, Z i ω) from
      (map_sum (stdOrthonormalBasis ℝ E).repr.toLinearEquiv.toLinearMap
        (fun i ↦ Z i ω) s_idx).symm,
      (stdOrthonormalBasis ℝ E).repr.norm_map]
  simp_rw [hsum_norm]
  exact probReal_norm_sum_euclidean_indep_ge_le hU_ind hU_meas hb hσ hU_mean hU_bdd hU_var hs hnd

end IndependentVectorBernstein

end ProbabilityTheory

/-! ### 4. Concrete Positive and Sharpness Witnesses -/

namespace ProbabilityTheory

private def permFin2Equiv : Fin 2 ≃ Equiv.Perm (Fin 2) where
  toFun := ![1, Equiv.swap 0 1]
  invFun p := p 0
  left_inv i := by fin_cases i <;> decide
  right_inv p := by
    ext j; have hne : p 1 ≠ p 0 := fun h ↦ absurd (p.injective h) (by decide)
    rcases (by omega : p 0 = 0 ∨ p 0 = 1) with h | h
    · have h1 : p 1 = 1 := by omega
      fin_cases j <;> simp [h, h1]
    · have h1 : p 1 = 0 := by omega
      fin_cases j <;> simp [h, h1]

private lemma isUniformFintype_fin2 :
    let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
    IsUniformFintype (id : Fin 2 → Fin 2) μ ∧
      IsUniformFintype (permFin2Equiv : Fin 2 → Equiv.Perm (Fin 2)) μ := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have h1 : IsUniformFintype (id : Fin 2 → Fin 2) μ :=
    isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [μ]⟩
  exact ⟨h1, by simpa only [Function.comp_id] using h1.comp_equiv permFin2Equiv⟩

end ProbabilityTheory

namespace EuclideanSpace

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)` (`v = ![e₀, -e₀]`, `n = 2`, `m = 1`):
exhibits `Nontrivial (EuclideanSpace ℝ (Fin 2))`, exact dilation norm `1`, variance dilation
intrinsic dimension `2`, exact without-replacement tail probability `1`, and the sharp vector
Bernstein exponential bound `1 ≤ 4 * exp (-3 / 8)`. -/
theorem hermitDilation_witness_fin_two :
    ∃ (μ : Measure (Fin 2)) (π : Fin 2 → Equiv.Perm (Fin 2)),
      let e₀ : EuclideanSpace ℝ (Fin 2) := single 0 (1 : ℝ)
      let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀]
      let emb : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide)
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ IsUniformFintype π μ ∧
        ∑ i : Fin 2, v i = 0 ∧ ‖hermitDilation e₀‖ = 1 ∧
        (∑ i ∈ (univ : Finset (Fin 2)),
          ((1 : ℝ) / 2) • (hermitDilation (v i)) ^ 2).intrinsicDim = 2 ∧
        μ.real {ω : Fin 2 | 1 ≤ ‖∑ i : Fin 1, v (π ω (emb i))‖} = 1 ∧
        μ.real {ω : Fin 2 | 1 ≤ ‖∑ i : Fin 1, v (π ω (emb i))‖} ≤
          4 * Real.exp (-(1 ^ 2 / 2) / (1 + 1 * 1 / 3)) := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  let e₀ : EuclideanSpace ℝ (Fin 2) := single 0 (1 : ℝ)
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀]
  let emb : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide)
  obtain ⟨hμ_id, hπ⟩ := ProbabilityTheory.isUniformFintype_fin2
  have _ : IsProbabilityMeasure μ := hμ_id.isProbabilityMeasure
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hv_sum : ∑ i : Fin 2, v i = 0 := by simp [v, Fin.sum_univ_two]
  have hv_norm (i : Fin 2) : ‖v i‖ = 1 := by fin_cases i <;> simp [v, he₀_norm]
  have hdim : (∑ i ∈ (univ : Finset (Fin 2)),
      ((1 : ℝ) / 2) • (hermitDilation (v i)) ^ 2).intrinsicDim = 2 :=
    intrinsicDim_sum_smul_hermitDilation_sq_eq_two (w := fun _ ↦ (1 : ℝ) / 2)
      (fun _ _ ↦ by norm_num) (by simp [hv_norm])
  have hprob :
      μ.real {ω : Fin 2 | 1 ≤ ‖∑ i : Fin 1, v (ProbabilityTheory.permFin2Equiv ω (emb i))‖} =
        1 := by
    rw [show {ω : Fin 2 | 1 ≤ ‖∑ i : Fin 1, v (ProbabilityTheory.permFin2Equiv ω (emb i))‖} = univ
      by ext ω; simp [emb, hv_norm], probReal_univ]
  have htail := ProbabilityTheory.probReal_norm_sum_withoutReplacement_ge_le emb hπ
    zero_le_one zero_le_one v hv_sum (fun i ↦ (hv_norm i).le)
    (by simp [hv_norm]) zero_le_one (Or.inl zero_lt_one)
  exact ⟨μ, ProbabilityTheory.permFin2Equiv, inferInstance, hπ, hv_sum,
    by rw [norm_hermitDilation, he₀_norm], hdim, hprob, htail⟩

end EuclideanSpace

namespace ProbabilityTheory

/-- Sharpness witness at `(s = 0, σ_sq = 0)` on `EuclideanSpace ℝ (Fin 2)`: when `v = 0`, `b = 0`,
`σ_sq = 0`, and `s = 0`, the event `{ω | 0 ≤ ‖∑ i : Fin 1, v (π ω (emb i))‖}` has probability `1`,
showing that `μ.real {ω | s ≤ ‖...‖} ≤ 0` fails when `0 < s ∨ 0 < σ_sq` is dropped at zero
intrinsic dimension. -/
theorem not_vector_bernstein_withoutReplacement_zero_threshold :
    ∃ (μ : Measure (Fin 2)) (π : Fin 2 → Equiv.Perm (Fin 2)),
      let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := 0
      let emb : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide)
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ IsUniformFintype π μ ∧
        ∑ i : Fin 2, v i = 0 ∧ (∀ i : Fin 2, ‖v i‖ ≤ (0 : ℝ)) ∧
        ((1 : ℝ) / 2) * ∑ i : Fin 2, ‖v i‖ ^ 2 ≤ (0 : ℝ) ∧
        μ.real {ω : Fin 2 | 0 ≤ ‖∑ i : Fin 1, v (π ω (emb i))‖} = 1 ∧
        ¬ (μ.real {ω : Fin 2 | 0 ≤ ‖∑ i : Fin 1, v (π ω (emb i))‖} ≤ 0) := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  obtain ⟨hμ_id, hπ⟩ := isUniformFintype_fin2
  have _ : IsProbabilityMeasure μ := hμ_id.isProbabilityMeasure
  have hprob :
      μ.real {ω : Fin 2 |
        0 ≤ ‖∑ i : Fin 1, (0 : Fin 2 → EuclideanSpace ℝ (Fin 2))
          (permFin2Equiv ω (Fin.castLEEmb (by decide) i))‖} = 1 := by simp [probReal_univ]
  exact ⟨μ, permFin2Equiv, inferInstance, hπ, by simp, fun _ ↦ by simp, by simp, hprob,
    by rw [hprob]; norm_num⟩

/-- Sharpness witness at `δ = 0` on `ℝ` (`n = 2`, `m = 1`, `v = ![1, -1]`): dropping `0 < δ` in
`one_sub_le_probReal_norm_sum_withoutReplacement_sq_le` makes `Real.log (8 / 0) = 0` via totalized
real division/logarithm, so the high-probability bound `1 - 0 ≤ μ.real {ω | ‖...‖ ^ 2 ≤ 0}` fails
(`1 ≤ 0` is false). -/
theorem not_vector_bernstein_withoutReplacement_zero_delta :
    ∃ (μ : Measure (Fin 2)) (π : Fin 2 → Equiv.Perm (Fin 2)),
      let v : Fin 2 → ℝ := ![1, -1]
      let emb : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide)
      IsUniformFintype π μ ∧ ∑ i : Fin 2, v i = 0 ∧
        ∑ i : Fin 2, ‖v i‖ ^ 2 ≤ (2 : ℝ) ∧ (0 : ℝ) ≤ 2 ∧
        μ.real {ω : Fin 2 |
          ‖∑ i : Fin 1, v (π ω (emb i))‖ ^ 2 ≤ 4 * (2 : ℝ) * (Real.log (8 / (0 : ℝ))) ^ 2} = 0 ∧
        ¬ (1 - (0 : ℝ) ≤ μ.real {ω : Fin 2 |
          ‖∑ i : Fin 1, v (π ω (emb i))‖ ^ 2 ≤ 4 * (2 : ℝ) * (Real.log (8 / (0 : ℝ))) ^ 2}) := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  let v : Fin 2 → ℝ := ![1, -1]
  let emb : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide)
  obtain ⟨_, hπ⟩ := isUniformFintype_fin2
  have hv_sq (i : Fin 2) : ‖v i‖ ^ 2 = 1 := by fin_cases i <;> norm_num [v]
  have hempty :
      {ω : Fin 2 |
        ‖∑ i : Fin 1, v (permFin2Equiv ω (emb i))‖ ^ 2 ≤
          4 * (2 : ℝ) * (Real.log (8 / (0 : ℝ))) ^ 2} = ∅ := by
    ext ω
    rw [mem_ofPred_eq, show ∑ i : Fin 1, v (permFin2Equiv ω (emb i)) = v (permFin2Equiv ω 0) by
      simp [emb], hv_sq (permFin2Equiv ω 0)]
    norm_num
  have hprob :
      μ.real {ω : Fin 2 |
        ‖∑ i : Fin 1, v (permFin2Equiv ω (emb i))‖ ^ 2 ≤
          4 * (2 : ℝ) * (Real.log (8 / (0 : ℝ))) ^ 2} = 0 := by rw [hempty, measureReal_empty]
  exact ⟨μ, permFin2Equiv, hπ, by rw [Fin.sum_univ_two]; norm_num [v],
    by rw [Fin.sum_univ_two, hv_sq 0, hv_sq 1]; norm_num, by norm_num, hprob,
    by rw [hprob]; norm_num⟩

end ProbabilityTheory

end
