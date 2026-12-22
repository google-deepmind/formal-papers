/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.NonnegativeLeastSquares

import TauCeti.Analysis.SpecialFunctions.Exp.PiLp

/-!
# Modified Residual Norm Steepest Descent (MRNSD) for Non-Negative Least Squares

General finite-dimensional theory of the Modified Residual Norm Steepest Descent (MRNSD) method of
Kaufman (1993) and Nagy and Strakoš (2000) for Non-Negative Least Squares (NNLS),
$\min_{x \in \mathbb{R}_{\ge 0}^n} \frac{1}{2} \|A x - b\|_2^2$, developed on top of
`PaperLib.Optimization.Conic.NonnegativeLeastSquares` (`NNLS.primalObj`, `NNLS.primalGrad`,
`NNLS.IsPrimalOptimal`, and `ProperCone.nonnegOrthant`):

1. **Exponential coordinate reparameterization**: `NNLS.expMap`, `NNLS.expObj`,
   unconstrained-to-NNLS infimum equivalence `NNLS.sInf_range_expObj_eq`, and the exact gradient
   chain rule `NNLS.hasGradientAt_expObj`.
2. **MRNSD search direction, automatic Gram positivity, and KKT stationarity**: `NNLS.mrnsdDir`,
   directional-derivative negativity `NNLS.inner_mrnsdDir_primalGrad_lt_zero_iff`, automatic
   denominator positivity `NNLS.norm_mulVec_mrnsdDir_pos` and `NNLS.dotProduct_gram_mrnsdDir_pos`
   without rank or injectivity assumptions on `A`, and KKT stationarity characterizations
   `NNLS.mrnsdDir_eq_zero_of_isPrimalOptimal` and
   `NNLS.isPrimalOptimal_iff_mrnsdDir_eq_zero_of_pos`.
3. **Exact constrained line search and trajectory properties**: `NNLS.mrnsdFeasibleSteps`,
   `NNLS.mrnsdBoundaryBound`, `NNLS.mrnsdUncStep`, `NNLS.mrnsdStepSize`, `NNLS.mrnsdStep`,
   `NNLS.mrnsdIter`, unique constrained line-search optimality `NNLS.primalObj_mrnsdStep_lt`,
   non-negativity preservation, zero-coordinate absorption, and monotone/strict objective decrease.
4. **Concrete `Fin 2` witnesses**: interior unconstrained witness
   (`NNLS.mrnsdStep_interior_fin_two`) and boundary-clamped witness
   (`NNLS.mrnsdStep_clamped_fin_two`).

## Main declarations

- Exponential reparameterization: `NNLS.expMap`, `NNLS.expObj`, `NNLS.sInf_range_expObj_eq`,
  `NNLS.hasGradientAt_expObj`, `NNLS.gradient_expObj`.
- MRNSD direction & stationarity: `NNLS.mrnsdDir`, `NNLS.inner_mrnsdDir_primalGrad`,
  `NNLS.inner_mrnsdDir_primalGrad_nonpos`, `NNLS.inner_mrnsdDir_primalGrad_lt_zero_iff`,
  `NNLS.mrnsdDir_eq_zero_iff_primalGrad_eq_zero`, `NNLS.norm_mulVec_mrnsdDir_pos`,
  `NNLS.dotProduct_gram_mrnsdDir_pos`, `NNLS.mrnsdDir_eq_zero_of_isPrimalOptimal`,
  `NNLS.isPrimalOptimal_iff_mrnsdDir_eq_zero_of_pos`.
- Step-size geometry & trajectory: `NNLS.mrnsdFeasibleSteps`,
  `NNLS.add_smul_mem_nonnegOrthant_iff`, `NNLS.mrnsdBoundaryBound`,
  `NNLS.ofReal_le_mrnsdBoundaryBound_iff`, `NNLS.mrnsdUncStep`, `NNLS.mrnsdUncStep_pos`,
  `NNLS.primalObj_add_smul_mrnsdDir_sub_mrnsdUncStep`, `NNLS.mrnsdStepSize`,
  `NNLS.mrnsdStepSize_mem_mrnsdFeasibleSteps`, `NNLS.mrnsdStepSize_pos_of_pos`, `NNLS.mrnsdStep`,
  `NNLS.mrnsdIter`, `NNLS.mrnsdStep_mem_nonnegOrthant`, `NNLS.mrnsdIter_mem_nonnegOrthant`,
  `NNLS.mrnsdStep_apply_eq_zero_of_eq_zero`, `NNLS.mrnsdIter_apply_eq_zero_of_eq_zero`,
  `NNLS.primalObj_mrnsdStep_lt`, `NNLS.primalObj_mrnsdStep_le`,
  `NNLS.primalObj_mrnsdStep_lt_of_pos`, `NNLS.antitone_primalObj_mrnsdIter`.
- Concrete `Fin 2` witnesses: `NNLS.mrnsdStep_interior_fin_two`, `NNLS.mrnsdStep_clamped_fin_two`.

## References

* Elizabeth Newman, Jack Michael Solomon, Matthias Chung, *Image reconstructions using sparse
  dictionary representations and implicit, non-negative mappings*, arXiv:2312.03180 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal Gradient Matrix RealInnerProductSpace Topology

namespace NNLS

/-! ### Private Euclidean matrix-vector helpers -/

private lemma inner_mulVec_eq_inner_transpose_mrnsd {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (ν : EuclideanSpace ℝ m) :
    ⟪WithLp.toLp 2 (A *ᵥ x.ofLp), ν⟫ = ⟪x, WithLp.toLp 2 (Aᵀ *ᵥ ν.ofLp)⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma norm_mulVec_sq_eq_dotProduct_gram {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (s : EuclideanSpace ℝ n) :
    ‖WithLp.toLp 2 (A *ᵥ s.ofLp)‖ ^ 2 = dotProduct s.ofLp ((Aᵀ * A) *ᵥ s.ofLp) := by
  rw [← real_inner_self_eq_norm_sq, inner_mulVec_eq_inner_transpose_mrnsd]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, Matrix.mulVec_mulVec]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-! ### Exponential coordinate reparameterization -/

section ExpMap
variable {n : Type*}

/-- Coordinatewise exponential map `z ↦ (exp (z_j))_j` on `EuclideanSpace ℝ n`. -/
noncomputable def expMap (z : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (fun j ↦ Real.exp (z.ofLp j))

lemma expMap_def (z : EuclideanSpace ℝ n) :
    expMap z = WithLp.toLp 2 (fun j ↦ Real.exp (z.ofLp j)) := rfl

@[simp, grind =] lemma expMap_apply (z : EuclideanSpace ℝ n) (j : n) :
    (expMap z).ofLp j = Real.exp (z.ofLp j) := rfl

@[simp, grind =] lemma expMap_zero : expMap (0 : EuclideanSpace ℝ n) = WithLp.toLp 2 1 := by
  ext j; simp [expMap_apply]

/-- Every coordinate of `NNLS.expMap z` is strictly positive. -/
theorem expMap_apply_pos (z : EuclideanSpace ℝ n) (j : n) : 0 < (expMap z).ofLp j :=
  Real.exp_pos (z.ofLp j)

/-- Every coordinate of `NNLS.expMap z` is nonzero. -/
theorem expMap_apply_ne_zero (z : EuclideanSpace ℝ n) (j : n) : (expMap z).ofLp j ≠ 0 :=
  Real.exp_ne_zero (z.ofLp j)

/-- `NNLS.expMap z` always belongs to the nonnegative orthant `ProperCone.nonnegOrthant n`. -/
theorem expMap_mem_nonnegOrthant (z : EuclideanSpace ℝ n) :
    expMap z ∈ ProperCone.nonnegOrthant n :=
  fun j ↦ (Real.exp_pos (z.ofLp j)).le

/-- On finite index types `n`, `NNLS.expMap z` lies in the interior of
`ProperCone.nonnegOrthant n`. -/
theorem expMap_mem_interior_nonnegOrthant [Finite n] (z : EuclideanSpace ℝ n) :
    expMap z ∈ interior (ProperCone.nonnegOrthant n : Set (EuclideanSpace ℝ n)) :=
  ProperCone.mem_interior_nonnegOrthant_iff.mpr (expMap_apply_pos z)

end ExpMap

section ExpObjAndDir
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Exponentially reparameterized NNLS objective `z ↦ primalObj A b (expMap z)`. -/
noncomputable def expObj (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (z : EuclideanSpace ℝ n) : ℝ :=
  primalObj A b (expMap z)

lemma expObj_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (z : EuclideanSpace ℝ n) :
    expObj A b z = primalObj A b (expMap z) := rfl

lemma expObj_nonneg (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (z : EuclideanSpace ℝ n) :
    0 ≤ expObj A b z := by
  rw [expObj_def]
  exact primalObj_nonneg A b (expMap z)

/-- Unconstrained infimum equivalence under exponential coordinate reparameterization:
`sInf (Set.range (expObj A b)) = sInf (primalObj A b '' ProperCone.nonnegOrthant n)`. -/
theorem sInf_range_expObj_eq (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    sInf (Set.range (expObj A b)) =
      sInf (primalObj A b '' (ProperCone.nonnegOrthant n : Set (EuclideanSpace ℝ n))) := by
  have hbdd_exp : BddBelow (Set.range (expObj A b)) :=
    ⟨0, fun _ ⟨z, hz⟩ ↦ hz ▸ expObj_nonneg A b z⟩
  have hbdd_nn :
      BddBelow (primalObj A b '' (ProperCone.nonnegOrthant n : Set (EuclideanSpace ℝ n))) :=
    ⟨0, fun _ ⟨x, _, hx⟩ ↦ hx ▸ primalObj_nonneg A b x⟩
  have hne_exp : (Set.range (expObj A b)).Nonempty := ⟨expObj A b 0, 0, rfl⟩
  have hne_nn :
      (primalObj A b '' (ProperCone.nonnegOrthant n : Set (EuclideanSpace ℝ n))).Nonempty :=
    ⟨primalObj A b 0, 0, (ProperCone.nonnegOrthant n).zero_mem, rfl⟩
  refine le_antisymm ?_ (le_csInf hne_exp fun _ ⟨z, hz⟩ ↦
    hz ▸ csInf_le hbdd_nn ⟨expMap z, expMap_mem_nonnegOrthant z, rfl⟩)
  refine le_csInf hne_nn ?_
  rintro _ ⟨x, hx, rfl⟩
  let zk : ℕ → EuclideanSpace ℝ n :=
    fun k ↦ WithLp.toLp 2 (fun j ↦ Real.log (x.ofLp j + 1 / ((k : ℝ) + 1)))
  have hpos : ∀ (k : ℕ) (j : n), 0 < x.ofLp j + 1 / ((k : ℝ) + 1) := fun k j ↦
    add_pos_of_nonneg_of_pos (hx j) (by positivity)
  have hexp_zk : ∀ k : ℕ, expMap (zk k) =
      WithLp.toLp 2 (fun j ↦ x.ofLp j + 1 / ((k : ℝ) + 1)) := fun k ↦ by
    ext j; exact Real.exp_log (hpos k j)
  have htend_pi : Filter.Tendsto (fun k : ℕ ↦ fun j : n ↦ x.ofLp j + 1 / ((k : ℝ) + 1))
      Filter.atTop (𝓝 x.ofLp) := by
    rw [tendsto_pi_nhds]; intro j
    have h1 : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [add_zero] using (tendsto_const_nhds (x := x.ofLp j)).add h1
  have htend_vec : Filter.Tendsto (fun k ↦ expMap (zk k)) Filter.atTop (𝓝 x) := by
    have hc : Filter.Tendsto
        (fun k : ℕ ↦ (WithLp.toLp 2 (fun j : n ↦ x.ofLp j + 1 / ((k : ℝ) + 1)) :
          EuclideanSpace ℝ n))
        Filter.atTop (𝓝 x) :=
      (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).continuousAt.tendsto.comp htend_pi
    exact hc.congr fun k ↦ (hexp_zk k).symm
  have htend_obj : Filter.Tendsto (fun k ↦ expObj A b (zk k)) Filter.atTop (𝓝 (primalObj A b x)) :=
    (hasFDerivAt_primalObj A b x).continuousAt.tendsto.comp htend_vec
  exact ge_of_tendsto htend_obj (Filter.Eventually.of_forall fun k ↦
    csInf_le hbdd_exp ⟨zk k, rfl⟩)

/-! ### MRNSD search direction, automatic Gram positivity, and KKT stationarity -/

/-- The Modified Residual Norm Steepest Descent (MRNSD) search direction
`x ↦ (-x_j * (primalGrad A b x)_j)_j = -diag(x) ∇f(x)`. -/
def mrnsdDir (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (fun j ↦ -x.ofLp j * (primalGrad A b x).ofLp j)

lemma mrnsdDir_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    mrnsdDir A b x = WithLp.toLp 2 (fun j ↦ -x.ofLp j * (primalGrad A b x).ofLp j) := rfl

@[simp, grind =] lemma mrnsdDir_apply (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) (j : n) :
    (mrnsdDir A b x).ofLp j = -x.ofLp j * (primalGrad A b x).ofLp j := rfl

@[simp, grind =] lemma mrnsdDir_zero (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    mrnsdDir A b 0 = 0 := by
  ext j; simp [mrnsdDir_apply]

/-- Matrix-vector form of `NNLS.mrnsdDir` via `Matrix.diagonal`:
`(mrnsdDir A b x).ofLp = -(Matrix.diagonal x.ofLp *ᵥ (primalGrad A b x).ofLp)`. -/
theorem mrnsdDir_ofLp_eq_neg_diagonal_mulVec [DecidableEq n] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    (mrnsdDir A b x).ofLp = -(Matrix.diagonal x.ofLp *ᵥ (primalGrad A b x).ofLp) := by
  ext j; simp [mrnsdDir_apply, Matrix.mulVec_diagonal]

/-- Exact gradient chain rule for `NNLS.expObj`:
`HasGradientAt (expObj A b) (-mrnsdDir A b (expMap z)) z`, where
`(-mrnsdDir A b x)_j = x_j * (primalGrad A b x)_j`. -/
theorem hasGradientAt_expObj (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (z : EuclideanSpace ℝ n) :
    HasGradientAt (expObj A b) (-mrnsdDir A b (expMap z)) z := by
  classical
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf : HasFDerivAt (primalObj A b) (innerSL ℝ (primalGrad A b (expMap z))) (expMap z) :=
    hasFDerivAt_primalObj A b (expMap z)
  have hg : HasFDerivAt (expMap (n := n))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal (fun j ↦ Real.exp (z.ofLp j)))) z :=
    PiLp.hasFDerivAt_exp z
  refine (hf.comp z hg).congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, WithLp.ofLp_neg, Pi.neg_apply,
    mrnsdDir_apply, expMap_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Closed-form Euclidean gradient of `NNLS.expObj`:
`∇ (expObj A b) z = -mrnsdDir A b (expMap z)`. -/
theorem gradient_expObj (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (z : EuclideanSpace ℝ n) :
    ∇ (expObj A b) z = -mrnsdDir A b (expMap z) :=
  (hasGradientAt_expObj A b z).gradient

/-- Directional derivative identity for `NNLS.mrnsdDir`:
`⟪mrnsdDir A b x, primalGrad A b x⟫ = -∑ j : n, x_j * (primalGrad A b x)_j ^ 2`. -/
theorem inner_mrnsdDir_primalGrad (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    ⟪mrnsdDir A b x, primalGrad A b x⟫ =
      -∑ j : n, x.ofLp j * ((primalGrad A b x).ofLp j) ^ 2 := by
  rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, mrnsdDir_apply]; ring

/-- On the nonnegative orthant, `NNLS.mrnsdDir A b x` is always a non-ascent direction:
`⟪mrnsdDir A b x, primalGrad A b x⟫ ≤ 0`. -/
theorem inner_mrnsdDir_primalGrad_nonpos {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hx : x ∈ ProperCone.nonnegOrthant n) :
    ⟪mrnsdDir A b x, primalGrad A b x⟫ ≤ 0 := by
  rw [inner_mrnsdDir_primalGrad, neg_nonpos]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hx j) (sq_nonneg _)

/-- On the nonnegative orthant, `NNLS.mrnsdDir A b x` is a strict descent direction if and only if
it is nonzero: `⟪mrnsdDir A b x, primalGrad A b x⟫ < 0 ↔ mrnsdDir A b x ≠ 0`. -/
theorem inner_mrnsdDir_primalGrad_lt_zero_iff {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hx : x ∈ ProperCone.nonnegOrthant n) :
    ⟪mrnsdDir A b x, primalGrad A b x⟫ < 0 ↔ mrnsdDir A b x ≠ 0 := by
  refine ⟨fun hlt h0 ↦ by rw [h0, inner_zero_left] at hlt; exact lt_irrefl 0 hlt, fun hne ↦ ?_⟩
  refine lt_of_le_of_ne (inner_mrnsdDir_primalGrad_nonpos hx) fun heq ↦ hne ?_
  rw [inner_mrnsdDir_primalGrad, neg_eq_zero] at heq
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hx j) (sq_nonneg _)).mp heq
  ext j
  have hj := hall j (Finset.mem_univ j)
  rw [mrnsdDir_apply, WithLp.ofLp_zero, Pi.zero_apply]
  rcases mul_eq_zero.mp hj with hxj | hgj
  · rw [hxj, neg_zero, zero_mul]
  · rw [sq_eq_zero_iff.mp hgj, mul_zero]

/-- On the strictly positive orthant (`∀ j, 0 < x j`), `mrnsdDir A b x = 0` iff
`primalGrad A b x = 0`. -/
theorem mrnsdDir_eq_zero_iff_primalGrad_eq_zero {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hx : ∀ j : n, 0 < x.ofLp j) :
    mrnsdDir A b x = 0 ↔ primalGrad A b x = 0 := by
  refine ⟨fun hs ↦ ?_, fun hg ↦ by ext j; simp [mrnsdDir_apply, hg]⟩
  ext j
  have hj : -x.ofLp j * (primalGrad A b x).ofLp j = 0 := by
    simpa [mrnsdDir_apply] using congrArg (fun v : EuclideanSpace ℝ n ↦ v.ofLp j) hs
  exact (mul_eq_zero.mp hj).resolve_left (neg_ne_zero.mpr (hx j).ne')

/-- **Automatic denominator positivity without rank assumptions**: for any `x ≥ 0` with
`mrnsdDir A b x ≠ 0`, one has `0 < ‖A *ᵥ mrnsdDir A b x‖ ^ 2` unconditionally (even when `A` is
rank-deficient or underdetermined). -/
theorem norm_mulVec_mrnsdDir_pos {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hx : x ∈ ProperCone.nonnegOrthant n)
    (hs : mrnsdDir A b x ≠ 0) :
    0 < ‖WithLp.toLp 2 (A *ᵥ (mrnsdDir A b x).ofLp)‖ ^ 2 := by
  have hlt : ⟪mrnsdDir A b x, primalGrad A b x⟫ < 0 :=
    (inner_mrnsdDir_primalGrad_lt_zero_iff hx).mpr hs
  have hgrad : ⟪WithLp.toLp 2 (A *ᵥ (mrnsdDir A b x).ofLp),
      WithLp.toLp 2 (A *ᵥ x.ofLp) - b⟫ = ⟪mrnsdDir A b x, primalGrad A b x⟫ := by
    rw [inner_mulVec_eq_inner_transpose_mrnsd, primalGrad_def]; rfl
  have hne : WithLp.toLp 2 (A *ᵥ (mrnsdDir A b x).ofLp) ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_left] at hgrad; linarith
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- **Automatic Gram quadratic-form positivity without rank assumptions**: for any `x ≥ 0` with
`mrnsdDir A b x ≠ 0`, `0 < dotProduct (mrnsdDir A b x).ofLp ((Aᵀ * A) *ᵥ (mrnsdDir A b x).ofLp)`. -/
theorem dotProduct_gram_mrnsdDir_pos {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hx : x ∈ ProperCone.nonnegOrthant n)
    (hs : mrnsdDir A b x ≠ 0) :
    0 < dotProduct (mrnsdDir A b x).ofLp ((Aᵀ * A) *ᵥ (mrnsdDir A b x).ofLp) := by
  rw [← norm_mulVec_sq_eq_dotProduct_gram]
  exact norm_mulVec_mrnsdDir_pos hx hs

/-- Every primal optimal NNLS solution `x` is MRNSD-stationary (`mrnsdDir A b x = 0`), reflecting
KKT complementary slackness `x_j * (∇f(x))_j = 0`. -/
theorem mrnsdDir_eq_zero_of_isPrimalOptimal {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hx : IsPrimalOptimal A b x) :
    mrnsdDir A b x = 0 := by
  rcases (isPrimalOptimal_iff_isKKT_residual A b x).mp hx with ⟨_, _, _, hcs⟩
  ext j
  rw [mrnsdDir_apply, primalGrad_apply]
  simpa [neg_mul] using neg_eq_zero.mpr (hcs j)

/-- On the strictly positive orthant (`∀ j, 0 < x j`), NNLS primal optimality is equivalent to
vanishing of the MRNSD search direction (`mrnsdDir A b x = 0`). -/
theorem isPrimalOptimal_iff_mrnsdDir_eq_zero_of_pos {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hx : ∀ j : n, 0 < x.ofLp j) :
    IsPrimalOptimal A b x ↔ mrnsdDir A b x = 0 := by
  refine ⟨mrnsdDir_eq_zero_of_isPrimalOptimal, fun hs ↦ ?_⟩
  have hg : primalGrad A b x = 0 := (mrnsdDir_eq_zero_iff_primalGrad_eq_zero hx).mp hs
  refine ⟨fun j ↦ (hx j).le, fun y _ ↦ ?_⟩
  have hexp := primalObj_sub_primalObj A b x y
  rw [hg, inner_zero_left, zero_add] at hexp
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ (y - x).ofLp)‖ ^ 2 := by positivity
  linarith

end ExpObjAndDir

/-! ### Exact constrained MRNSD step size, line-search optimality, and trajectory -/

section StepSizeAndTrajectory
variable {m n : Type*}

/-- Nonnegative ray-feasibility step set `{α : ℝ | 0 ≤ α ∧ ∀ j, s_j < 0 → α ≤ -x_j / s_j}` for
moving from `x` along direction `s` inside `ProperCone.nonnegOrthant n`. -/
def mrnsdFeasibleSteps (x s : EuclideanSpace ℝ n) : Set ℝ :=
  {α : ℝ | 0 ≤ α ∧ ∀ j : n, s.ofLp j < 0 → α ≤ -x.ofLp j / s.ofLp j}

lemma mrnsdFeasibleSteps_def (x s : EuclideanSpace ℝ n) :
    mrnsdFeasibleSteps x s =
      {α : ℝ | 0 ≤ α ∧ ∀ j : n, s.ofLp j < 0 → α ≤ -x.ofLp j / s.ofLp j} := rfl

@[simp, grind =] lemma mem_mrnsdFeasibleSteps_iff {x s : EuclideanSpace ℝ n} {α : ℝ} :
    α ∈ mrnsdFeasibleSteps x s ↔
      0 ≤ α ∧ ∀ j : n, s.ofLp j < 0 → α ≤ -x.ofLp j / s.ofLp j := Iff.rfl

lemma zero_mem_mrnsdFeasibleSteps {x : EuclideanSpace ℝ n}
    (hx : x ∈ ProperCone.nonnegOrthant n) (s : EuclideanSpace ℝ n) :
    (0 : ℝ) ∈ mrnsdFeasibleSteps x s :=
  ⟨le_rfl, fun j hsj ↦ div_nonneg_of_nonpos (neg_nonpos.mpr (hx j)) hsj.le⟩

/-- For `x ∈ ProperCone.nonnegOrthant n` and `0 ≤ α`, `x + α • s ∈ ProperCone.nonnegOrthant n` if
and only if `α ∈ mrnsdFeasibleSteps x s`. -/
theorem add_smul_mem_nonnegOrthant_iff {x s : EuclideanSpace ℝ n}
    (hx : x ∈ ProperCone.nonnegOrthant n) {α : ℝ} (hα : 0 ≤ α) :
    x + α • s ∈ ProperCone.nonnegOrthant n ↔ α ∈ mrnsdFeasibleSteps x s := by
  simp only [ProperCone.mem_nonnegOrthant_iff, mem_mrnsdFeasibleSteps_iff, WithLp.ofLp_add,
    Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun h ↦ ⟨hα, fun j hsj ↦ ?_⟩, fun ⟨_, hbd⟩ j ↦ ?_⟩
  · have hns : 0 < -s.ofLp j := neg_pos.mpr hsj
    have hmul : α * (-s.ofLp j) ≤ x.ofLp j := by linarith [h j]
    have hdiv : α ≤ x.ofLp j / -s.ofLp j := (le_div_iff₀ hns).mpr hmul
    exact hdiv.trans_eq (by rw [div_neg, neg_div])
  · rcases lt_or_ge (s.ofLp j) 0 with hsj | hsj
    · have hns : 0 < -s.ofLp j := neg_pos.mpr hsj
      have hle : α ≤ x.ofLp j / -s.ofLp j :=
        (hbd j hsj).trans_eq (by rw [div_neg, neg_div])
      have hmul : α * (-s.ofLp j) ≤ x.ofLp j := (le_div_iff₀ hns).mp hle
      linarith
    · exact add_nonneg (hx j) (mul_nonneg hα hsj)

/-- Extended-real boundary step bound `⨅ j : {j : n // s_j < 0}, ENNReal.ofReal (-x_j / s_j)` in
`ℝ≥0∞` (taking value `⊤` when `s_j ≥ 0` for all `j : n`). -/
noncomputable def mrnsdBoundaryBound (x s : EuclideanSpace ℝ n) : ℝ≥0∞ :=
  ⨅ j : {j : n // s.ofLp j < 0}, ENNReal.ofReal (-x.ofLp j.val / s.ofLp j.val)

lemma mrnsdBoundaryBound_def (x s : EuclideanSpace ℝ n) :
    mrnsdBoundaryBound x s =
      ⨅ j : {j : n // s.ofLp j < 0}, ENNReal.ofReal (-x.ofLp j.val / s.ofLp j.val) := rfl

/-- When no coordinate of `s` is negative, `mrnsdBoundaryBound x s = ⊤`. -/
theorem mrnsdBoundaryBound_eq_top_of_forall_nonneg {x s : EuclideanSpace ℝ n}
    (hs : ∀ j : n, 0 ≤ s.ofLp j) :
    mrnsdBoundaryBound x s = ⊤ := by
  rw [mrnsdBoundaryBound_def]
  have hemp : IsEmpty {j : n // s.ofLp j < 0} := ⟨fun j ↦ (not_lt.mpr (hs j.val)) j.property⟩
  exact iInf_of_empty _

/-- For `x ∈ ProperCone.nonnegOrthant n` and `0 ≤ α`, `ENNReal.ofReal α ≤ mrnsdBoundaryBound x s`
if and only if `α ∈ mrnsdFeasibleSteps x s`. -/
theorem ofReal_le_mrnsdBoundaryBound_iff {x s : EuclideanSpace ℝ n}
    (hx : x ∈ ProperCone.nonnegOrthant n) {α : ℝ} (hα : 0 ≤ α) :
    ENNReal.ofReal α ≤ mrnsdBoundaryBound x s ↔ α ∈ mrnsdFeasibleSteps x s := by
  rw [mrnsdBoundaryBound_def, le_iInf_iff, mem_mrnsdFeasibleSteps_iff]
  refine ⟨fun h ↦ ⟨hα, fun j hsj ↦ ?_⟩, fun ⟨_, h⟩ ⟨j, hsj⟩ ↦
    ENNReal.ofReal_le_ofReal (h j hsj)⟩
  have hratio : 0 ≤ -x.ofLp j / s.ofLp j :=
    div_nonneg_of_nonpos (neg_nonpos.mpr (hx j)) hsj.le
  exact (ENNReal.ofReal_le_ofReal_iff hratio).mp (h ⟨j, hsj⟩)

variable [Fintype m] [Fintype n]

/-- Unconstrained exact Cauchy step size along `NNLS.mrnsdDir A b x`:
`-⟪mrnsdDir A b x, primalGrad A b x⟫ / ‖A *ᵥ mrnsdDir A b x‖ ^ 2`. -/
noncomputable def mrnsdUncStep (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : ℝ :=
  -⟪mrnsdDir A b x, primalGrad A b x⟫ / ‖WithLp.toLp 2 (A *ᵥ (mrnsdDir A b x).ofLp)‖ ^ 2

lemma mrnsdUncStep_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    mrnsdUncStep A b x =
      -⟪mrnsdDir A b x, primalGrad A b x⟫ /
        ‖WithLp.toLp 2 (A *ᵥ (mrnsdDir A b x).ofLp)‖ ^ 2 := rfl

/-- On the nonnegative orthant, `mrnsdUncStep A b x` is always nonnegative. -/
theorem mrnsdUncStep_nonneg {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hx : x ∈ ProperCone.nonnegOrthant n) :
    0 ≤ mrnsdUncStep A b x :=
  div_nonneg (neg_nonneg.mpr (inner_mrnsdDir_primalGrad_nonpos hx)) (sq_nonneg _)

/-- Strict positivity of the unconstrained MRNSD step size whenever `x ≥ 0` and
`mrnsdDir A b x ≠ 0` (without any rank assumption on `A`). -/
theorem mrnsdUncStep_pos {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hx : x ∈ ProperCone.nonnegOrthant n)
    (hs : mrnsdDir A b x ≠ 0) :
    0 < mrnsdUncStep A b x :=
  div_pos (neg_pos.mpr ((inner_mrnsdDir_primalGrad_lt_zero_iff hx).mpr hs))
    (norm_mulVec_mrnsdDir_pos hx hs)

/-- Exact completion-of-the-square identity along the MRNSD ray around `mrnsdUncStep A b x`. -/
theorem primalObj_add_smul_mrnsdDir_sub_mrnsdUncStep {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n}
    (hx : x ∈ ProperCone.nonnegOrthant n) (hs : mrnsdDir A b x ≠ 0) (α : ℝ) :
    primalObj A b (x + α • mrnsdDir A b x) -
        primalObj A b (x + mrnsdUncStep A b x • mrnsdDir A b x) =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ (mrnsdDir A b x).ofLp)‖ ^ 2 *
        (α - mrnsdUncStep A b x) ^ 2 := by
  let s := mrnsdDir A b x
  let τ := mrnsdUncStep A b x
  let d := ‖WithLp.toLp 2 (A *ᵥ s.ofLp)‖ ^ 2
  have hd_pos : 0 < d := norm_mulVec_mrnsdDir_pos hx hs
  have hmulVec : ∀ c : ℝ,
      ‖WithLp.toLp 2 (A *ᵥ (c • s).ofLp)‖ ^ 2 = c ^ 2 * d := fun c ↦ by
    have hlin : WithLp.toLp 2 (A *ᵥ (c • s).ofLp) = c • WithLp.toLp 2 (A *ᵥ s.ofLp) := by
      ext i; simp [Matrix.mulVec_smul]
    rw [hlin, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hα := primalObj_sub_primalObj A b x (x + α • s)
  have hτ := primalObj_sub_primalObj A b x (x + τ • s)
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_comm s (primalGrad A b x),
    hmulVec α] at hα
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_comm s (primalGrad A b x),
    hmulVec τ] at hτ
  have hτ_mul : ⟪s, primalGrad A b x⟫ = -τ * d := by
    have h1 : τ * d = -⟪s, primalGrad A b x⟫ := div_mul_cancel₀ _ hd_pos.ne'
    linarith
  rw [hτ_mul] at hα hτ
  change primalObj A b (x + α • s) - primalObj A b (x + τ • s) =
    (1 / 2 : ℝ) * d * (α - τ) ^ 2
  linarith [show α * (-τ * d) + (1 / 2 : ℝ) * (α ^ 2 * d) -
      (τ * (-τ * d) + (1 / 2 : ℝ) * (τ ^ 2 * d)) =
      (1 / 2 : ℝ) * d * (α - τ) ^ 2 by ring]

/-- Unconstrained unique line-search optimality of `mrnsdUncStep A b x` over `α : ℝ`. -/
theorem primalObj_add_mrnsdUncStep_lt {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hx : x ∈ ProperCone.nonnegOrthant n)
    (hs : mrnsdDir A b x ≠ 0) {α : ℝ} (hα : α ≠ mrnsdUncStep A b x) :
    primalObj A b (x + mrnsdUncStep A b x • mrnsdDir A b x) <
      primalObj A b (x + α • mrnsdDir A b x) := by
  have hdiff := primalObj_add_smul_mrnsdDir_sub_mrnsdUncStep hx hs α
  have hpos : 0 < (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ (mrnsdDir A b x).ofLp)‖ ^ 2 *
      (α - mrnsdUncStep A b x) ^ 2 :=
    mul_pos (mul_pos (by norm_num) (norm_mulVec_mrnsdDir_pos hx hs))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hα))
  linarith

/-- Exact constrained MRNSD step size: `0` when `mrnsdDir A b x = 0`, and otherwise the finite real
part of `min (ENNReal.ofReal (mrnsdUncStep A b x)) (mrnsdBoundaryBound x (mrnsdDir A b x))`. -/
noncomputable def mrnsdStepSize (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : ℝ := by
  classical
  exact if mrnsdDir A b x = 0 then 0
    else (min (ENNReal.ofReal (mrnsdUncStep A b x))
      (mrnsdBoundaryBound x (mrnsdDir A b x))).toReal

lemma mrnsdStepSize_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    mrnsdStepSize A b x = by
      classical
      exact if mrnsdDir A b x = 0 then 0
        else (min (ENNReal.ofReal (mrnsdUncStep A b x))
          (mrnsdBoundaryBound x (mrnsdDir A b x))).toReal := rfl

@[simp, grind =] lemma mrnsdStepSize_of_mrnsdDir_eq_zero {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n} (hs : mrnsdDir A b x = 0) :
    mrnsdStepSize A b x = 0 := by
  classical simp [mrnsdStepSize_def, hs]

lemma mrnsdStepSize_of_mrnsdDir_ne_zero {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hs : mrnsdDir A b x ≠ 0) :
    mrnsdStepSize A b x =
      (min (ENNReal.ofReal (mrnsdUncStep A b x))
        (mrnsdBoundaryBound x (mrnsdDir A b x))).toReal := by
  classical simp [mrnsdStepSize_def, hs]

/-- `mrnsdStepSize A b x` is always nonnegative. -/
theorem mrnsdStepSize_nonneg (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : 0 ≤ mrnsdStepSize A b x := by
  classical
  rw [mrnsdStepSize_def]
  split_ifs <;> positivity

private lemma ofReal_mrnsdStepSize_eq_min {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hs : mrnsdDir A b x ≠ 0) :
    ENNReal.ofReal (mrnsdStepSize A b x) =
      min (ENNReal.ofReal (mrnsdUncStep A b x)) (mrnsdBoundaryBound x (mrnsdDir A b x)) := by
  rw [mrnsdStepSize_of_mrnsdDir_ne_zero hs]
  exact ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _))

/-- On the nonnegative orthant, `mrnsdStepSize A b x ≤ mrnsdUncStep A b x`. -/
theorem mrnsdStepSize_le_mrnsdUncStep {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hx : x ∈ ProperCone.nonnegOrthant n) :
    mrnsdStepSize A b x ≤ mrnsdUncStep A b x := by
  by_cases hs : mrnsdDir A b x = 0
  · rw [mrnsdStepSize_of_mrnsdDir_eq_zero hs]
    exact mrnsdUncStep_nonneg hx
  · have hle : ENNReal.ofReal (mrnsdStepSize A b x) ≤ ENNReal.ofReal (mrnsdUncStep A b x) := by
      rw [ofReal_mrnsdStepSize_eq_min hs]; exact min_le_left _ _
    exact (ENNReal.ofReal_le_ofReal_iff (mrnsdUncStep_nonneg hx)).mp hle

/-- On the nonnegative orthant, `mrnsdStepSize A b x` always belongs to the feasible step set
`mrnsdFeasibleSteps x (mrnsdDir A b x)`. -/
theorem mrnsdStepSize_mem_mrnsdFeasibleSteps {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hx : x ∈ ProperCone.nonnegOrthant n) :
    mrnsdStepSize A b x ∈ mrnsdFeasibleSteps x (mrnsdDir A b x) := by
  by_cases hs : mrnsdDir A b x = 0
  · rw [mrnsdStepSize_of_mrnsdDir_eq_zero hs]
    exact zero_mem_mrnsdFeasibleSteps hx _
  · rw [← ofReal_le_mrnsdBoundaryBound_iff hx (mrnsdStepSize_nonneg A b x),
      ofReal_mrnsdStepSize_eq_min hs]
    exact min_le_right _ _

/-- When `x ≥ 0`, `mrnsdDir A b x ≠ 0`, and no coordinate of `mrnsdDir A b x` is negative,
`mrnsdStepSize A b x` equals the unconstrained Cauchy step `mrnsdUncStep A b x`. -/
theorem mrnsdStepSize_eq_mrnsdUncStep_of_forall_nonneg {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hx : x ∈ ProperCone.nonnegOrthant n)
    (hs : mrnsdDir A b x ≠ 0) (hdir_nn : ∀ j : n, 0 ≤ (mrnsdDir A b x).ofLp j) :
    mrnsdStepSize A b x = mrnsdUncStep A b x := by
  rw [mrnsdStepSize_of_mrnsdDir_ne_zero hs,
    mrnsdBoundaryBound_eq_top_of_forall_nonneg hdir_nn, min_top_right,
    ENNReal.toReal_ofReal (mrnsdUncStep_nonneg hx)]

/-- Explicit finite minimum formula for `mrnsdStepSize A b x` when the set of negative-direction
coordinates `{j : n | (mrnsdDir A b x)_j < 0}` is nonempty. -/
theorem mrnsdStepSize_eq_min_inf'_of_nonempty {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n} (hx : x ∈ ProperCone.nonnegOrthant n)
    {N : Finset n} (hN : ∀ j : n, j ∈ N ↔ (mrnsdDir A b x).ofLp j < 0)
    (hN_ne : N.Nonempty) :
    mrnsdStepSize A b x =
      min (mrnsdUncStep A b x)
        (N.inf' hN_ne fun j ↦ -x.ofLp j / (mrnsdDir A b x).ofLp j) := by
  let s := mrnsdDir A b x
  obtain ⟨j₀, hj₀N⟩ := hN_ne
  have hs_ne : s ≠ 0 := fun h0 ↦ by
    have hj₀ : s.ofLp j₀ < 0 := (hN j₀).mp hj₀N
    simp [h0] at hj₀
  let β : ℝ := N.inf' ⟨j₀, hj₀N⟩ fun j ↦ -x.ofLp j / s.ofLp j
  have hβ_nn : 0 ≤ β := Finset.le_inf' _ _ fun j hj ↦
    div_nonneg_of_nonpos (neg_nonpos.mpr (hx j)) ((hN j).mp hj).le
  have hbd_eq : mrnsdBoundaryBound x s = ENNReal.ofReal β := by
    refine le_antisymm ?_ ?_
    · obtain ⟨j₁, hj₁N, hj₁_eq⟩ :=
        Finset.exists_mem_eq_inf' ⟨j₀, hj₀N⟩ (fun j ↦ -x.ofLp j / s.ofLp j)
      have hle := iInf_le
        (fun j : {j : n // s.ofLp j < 0} ↦ ENNReal.ofReal (-x.ofLp j.val / s.ofLp j.val))
        ⟨j₁, (hN j₁).mp hj₁N⟩
      simpa [mrnsdBoundaryBound_def, β, hj₁_eq] using hle
    · rw [mrnsdBoundaryBound_def, le_iInf_iff]; rintro ⟨j, hsj⟩
      exact ENNReal.ofReal_le_ofReal (Finset.inf'_le _ ((hN j).mpr hsj))
  rw [mrnsdStepSize_of_mrnsdDir_ne_zero hs_ne, hbd_eq, ← ENNReal.ofReal_min,
    ENNReal.toReal_ofReal (le_min (mrnsdUncStep_nonneg hx) hβ_nn)]

/-- On the strictly positive orthant (`∀ j, 0 < x j`), `mrnsdStepSize A b x` is strictly positive
whenever `primalGrad A b x ≠ 0`. -/
theorem mrnsdStepSize_pos_of_pos {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hx : ∀ j : n, 0 < x.ofLp j) (hg : primalGrad A b x ≠ 0) :
    0 < mrnsdStepSize A b x := by
  classical
  have hx_nn : x ∈ ProperCone.nonnegOrthant n := fun j ↦ (hx j).le
  have hs : mrnsdDir A b x ≠ 0 :=
    fun hs0 ↦ hg ((mrnsdDir_eq_zero_iff_primalGrad_eq_zero hx).mp hs0)
  let N : Finset n := Finset.univ.filter fun j : n ↦ (mrnsdDir A b x).ofLp j < 0
  rcases N.eq_empty_or_nonempty with hN_emp | hN_ne
  · rw [mrnsdStepSize_eq_mrnsdUncStep_of_forall_nonneg hx_nn hs]
    · exact mrnsdUncStep_pos hx_nn hs
    · intro j; by_contra hlt; push Not at hlt
      have hmem : j ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
      rw [hN_emp] at hmem; exact Finset.notMem_empty j hmem
  · rw [mrnsdStepSize_eq_min_inf'_of_nonempty hx_nn (fun j ↦ by simp [N]) hN_ne]
    refine lt_min (mrnsdUncStep_pos hx_nn hs) ?_
    rw [Finset.lt_inf'_iff]; intro j hj
    have hsj : (mrnsdDir A b x).ofLp j < 0 := (Finset.mem_filter.mp hj).2
    exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (hx j)) hsj

/-- Single-step MRNSD update `x ↦ x + mrnsdStepSize A b x • mrnsdDir A b x`. -/
noncomputable def mrnsdStep (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  x + mrnsdStepSize A b x • mrnsdDir A b x

lemma mrnsdStep_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    mrnsdStep A b x = x + mrnsdStepSize A b x • mrnsdDir A b x := rfl

@[simp, grind =] lemma mrnsdStep_apply (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) (j : n) :
    (mrnsdStep A b x).ofLp j =
      x.ofLp j + mrnsdStepSize A b x * (mrnsdDir A b x).ofLp j := rfl

lemma mrnsdStep_of_mrnsdDir_eq_zero {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hs : mrnsdDir A b x = 0) :
    mrnsdStep A b x = x := by
  simp [mrnsdStep_def, hs]

/-- Iterated MRNSD trajectory `k ↦ (mrnsdStep A b)^[k] x₀` starting from `x₀`. -/
noncomputable def mrnsdIter (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x₀ : EuclideanSpace ℝ n) : ℕ → EuclideanSpace ℝ n
  | 0 => x₀
  | k + 1 => mrnsdStep A b (mrnsdIter A b x₀ k)

lemma mrnsdIter_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    mrnsdIter A b x₀ k = (mrnsdStep A b)^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mrnsdIter, ih, Function.iterate_succ_apply']

@[simp, grind =] lemma mrnsdIter_zero (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x₀ : EuclideanSpace ℝ n) : mrnsdIter A b x₀ 0 = x₀ := rfl

@[simp, grind =] lemma mrnsdIter_succ (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    mrnsdIter A b x₀ (k + 1) = mrnsdStep A b (mrnsdIter A b x₀ k) := rfl

/-- Non-negativity preservation of a single MRNSD step. -/
theorem mrnsdStep_mem_nonnegOrthant {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hx : x ∈ ProperCone.nonnegOrthant n) :
    mrnsdStep A b x ∈ ProperCone.nonnegOrthant n :=
  (add_smul_mem_nonnegOrthant_iff hx (mrnsdStepSize_nonneg A b x)).mpr
    (mrnsdStepSize_mem_mrnsdFeasibleSteps hx)

/-- Non-negativity preservation along the entire MRNSD trajectory `mrnsdIter A b x₀`. -/
theorem mrnsdIter_mem_nonnegOrthant {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x₀ : EuclideanSpace ℝ n} (hx₀ : x₀ ∈ ProperCone.nonnegOrthant n) (k : ℕ) :
    mrnsdIter A b x₀ k ∈ ProperCone.nonnegOrthant n := by
  induction k with
  | zero => exact hx₀
  | succ k ih => exact mrnsdStep_mem_nonnegOrthant ih

/-- Zero-coordinate absorption for a single MRNSD update: if `x j = 0`, then
`(mrnsdStep A b x) j = 0`. -/
theorem mrnsdStep_apply_eq_zero_of_eq_zero (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    {x : EuclideanSpace ℝ n} {j : n} (hxj : x.ofLp j = 0) :
    (mrnsdStep A b x).ofLp j = 0 := by
  simp [mrnsdStep_apply, mrnsdDir_apply, hxj]

/-- Zero-coordinate absorption along the entire MRNSD trajectory: if `x₀ j = 0`, then
`(mrnsdIter A b x₀ k) j = 0` for all `k : ℕ`. -/
theorem mrnsdIter_apply_eq_zero_of_eq_zero (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    {x₀ : EuclideanSpace ℝ n} {j : n} (hx₀j : x₀.ofLp j = 0) (k : ℕ) :
    (mrnsdIter A b x₀ k).ofLp j = 0 := by
  induction k with
  | zero => exact hx₀j
  | succ k ih => exact mrnsdStep_apply_eq_zero_of_eq_zero A b ih

/-- **Unique constrained line-search optimality of MRNSD**: for any `x ∈ ProperCone.nonnegOrthant n`
with `mrnsdDir A b x ≠ 0`, `mrnsdStepSize A b x` uniquely minimizes `α ↦ primalObj A b (x + α • s)`
over all feasible step sizes `α ∈ mrnsdFeasibleSteps x (mrnsdDir A b x)`. -/
theorem primalObj_mrnsdStep_lt {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hx : x ∈ ProperCone.nonnegOrthant n)
    (hs : mrnsdDir A b x ≠ 0) {α : ℝ}
    (hα_feas : α ∈ mrnsdFeasibleSteps x (mrnsdDir A b x))
    (hα_ne : α ≠ mrnsdStepSize A b x) :
    primalObj A b (mrnsdStep A b x) < primalObj A b (x + α • mrnsdDir A b x) := by
  let s := mrnsdDir A b x
  let τ := mrnsdUncStep A b x
  let αStar := mrnsdStepSize A b x
  have h1 := primalObj_add_smul_mrnsdDir_sub_mrnsdUncStep hx hs α
  have h2 := primalObj_add_smul_mrnsdDir_sub_mrnsdUncStep hx hs αStar
  have hd_pos : 0 < ‖WithLp.toLp 2 (A *ᵥ s.ofLp)‖ ^ 2 := norm_mulVec_mrnsdDir_pos hx hs
  have hsq_lt : (αStar - τ) ^ 2 < (α - τ) ^ 2 := by
    rcases le_or_gt (ENNReal.ofReal τ) (mrnsdBoundaryBound x s) with hle | hgt
    · have hαStar_eq : αStar = τ := by
        have hmin : ENNReal.ofReal αStar = ENNReal.ofReal τ := by
          rw [ofReal_mrnsdStepSize_eq_min hs, min_eq_left hle]
        rw [ENNReal.ofReal_eq_ofReal_iff (mrnsdStepSize_nonneg A b x) (mrnsdUncStep_nonneg hx)]
          at hmin
        exact hmin
      rw [hαStar_eq, sub_self, zero_pow two_ne_zero]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr (hαStar_eq ▸ hα_ne))
    · have hmin_bd : ENNReal.ofReal αStar = mrnsdBoundaryBound x s := by
        rw [ofReal_mrnsdStepSize_eq_min hs, min_eq_right hgt.le]
      have hαStar_lt_τ : αStar < τ := by
        by_contra hge; push Not at hge
        exact not_le_of_gt hgt (hmin_bd ▸ ENNReal.ofReal_le_ofReal hge)
      have hα_le_αStar : α ≤ αStar := by
        have hbd : ENNReal.ofReal α ≤ ENNReal.ofReal αStar := by
          rw [hmin_bd]
          exact (ofReal_le_mrnsdBoundaryBound_iff hx hα_feas.1).mpr hα_feas
        exact (ENNReal.ofReal_le_ofReal_iff (mrnsdStepSize_nonneg A b x)).mp hbd
      have hα_lt_αStar : α < αStar := lt_of_le_of_ne hα_le_αStar hα_ne
      nlinarith
  change primalObj A b (x + αStar • s) < primalObj A b (x + α • s)
  have hmul_lt :
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ s.ofLp)‖ ^ 2 * (αStar - τ) ^ 2 <
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ s.ofLp)‖ ^ 2 * (α - τ) ^ 2 :=
    mul_lt_mul_of_pos_left hsq_lt (by positivity)
  linarith

/-- Monotone objective decrease of a single MRNSD update on `ProperCone.nonnegOrthant n`. -/
theorem primalObj_mrnsdStep_le {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hx : x ∈ ProperCone.nonnegOrthant n) :
    primalObj A b (mrnsdStep A b x) ≤ primalObj A b x := by
  by_cases hs : mrnsdDir A b x = 0
  · rw [mrnsdStep_of_mrnsdDir_eq_zero hs]
  · by_cases hα : mrnsdStepSize A b x = 0
    · simp [mrnsdStep_def, hα]
    · have hlt := primalObj_mrnsdStep_lt hx hs (zero_mem_mrnsdFeasibleSteps hx _) (Ne.symm hα)
      simpa using hlt.le

/-- Strict objective decrease of a single MRNSD update at any strictly positive non-stationary
iterate (`∀ j, 0 < x j` and `primalGrad A b x ≠ 0`). -/
theorem primalObj_mrnsdStep_lt_of_pos {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hx : ∀ j : n, 0 < x.ofLp j) (hg : primalGrad A b x ≠ 0) :
    primalObj A b (mrnsdStep A b x) < primalObj A b x := by
  have hx_nn : x ∈ ProperCone.nonnegOrthant n := fun j ↦ (hx j).le
  have hs : mrnsdDir A b x ≠ 0 :=
    fun hs0 ↦ hg ((mrnsdDir_eq_zero_iff_primalGrad_eq_zero hx).mp hs0)
  have hα_pos : 0 < mrnsdStepSize A b x := mrnsdStepSize_pos_of_pos hx hg
  simpa using primalObj_mrnsdStep_lt hx_nn hs (zero_mem_mrnsdFeasibleSteps hx_nn _) hα_pos.ne

/-- The NNLS objective `k ↦ primalObj A b (mrnsdIter A b x₀ k)` is antitone along every feasible
MRNSD trajectory (`x₀ ∈ ProperCone.nonnegOrthant n`). -/
theorem antitone_primalObj_mrnsdIter {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x₀ : EuclideanSpace ℝ n} (hx₀ : x₀ ∈ ProperCone.nonnegOrthant n) :
    Antitone (fun k ↦ primalObj A b (mrnsdIter A b x₀ k)) :=
  antitone_nat_of_succ_le fun k ↦ primalObj_mrnsdStep_le (mrnsdIter_mem_nonnegOrthant hx₀ k)

end StepSizeAndTrajectory

/-! ### Concrete `Fin 2` interior and boundary-clamped MRNSD witnesses -/

section FinTwoWitnesses

private lemma primalGrad_one_fin_two (b x : EuclideanSpace ℝ (Fin 2)) :
    primalGrad (1 : Matrix (Fin 2) (Fin 2) ℝ) b x = x - b := by
  ext j; fin_cases j <;> simp [primalGrad_apply, PiLp.inner_apply, Matrix.one_apply]

/-- **Interior unconstrained MRNSD witness on `Fin 2`**: for `A = 1`, `b = !₂[2, 3]`, and
`x = !₂[1, 1]`, `mrnsdStepSize` equals `mrnsdUncStep = 1`, `mrnsdBoundaryBound = ⊤`, and a single
MRNSD update reaches the strictly positive optimal point `!₂[2, 3]`. -/
theorem mrnsdStep_interior_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 2) := !₂[2, 3]
    let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    mrnsdDir A b x = !₂[1, 2] ∧
      mrnsdBoundaryBound x (mrnsdDir A b x) = ⊤ ∧
      mrnsdUncStep A b x = 1 ∧
      mrnsdStepSize A b x = 1 ∧
      mrnsdStep A b x = !₂[2, 3] ∧
      (∀ j : Fin 2, 0 < (mrnsdStep A b x).ofLp j) := by
  intro A b x
  have hdir : mrnsdDir A b x = !₂[1, 2] := by
    ext j; rw [mrnsdDir_apply, primalGrad_one_fin_two]
    fin_cases j <;> simp [b, x] <;> norm_num
  have hbd : mrnsdBoundaryBound x (mrnsdDir A b x) = ⊤ := by
    rw [hdir]
    exact mrnsdBoundaryBound_eq_top_of_forall_nonneg fun j ↦ by fin_cases j <;> norm_num
  have hunc : mrnsdUncStep A b x = 1 := by
    rw [mrnsdUncStep_def, hdir, primalGrad_one_fin_two, EuclideanSpace.norm_sq_eq]
    simp [PiLp.inner_apply, Fin.sum_univ_two, A, b, x]; norm_num
  have hx_nn : x ∈ ProperCone.nonnegOrthant (Fin 2) := fun j ↦ by
    fin_cases j <;> simp [x]
  have hs_ne : mrnsdDir A b x ≠ 0 := by
    rw [hdir]; intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp at h1
  have hstepSize : mrnsdStepSize A b x = 1 := by
    rw [mrnsdStepSize_eq_mrnsdUncStep_of_forall_nonneg hx_nn hs_ne
      (by rw [hdir]; intro j; fin_cases j <;> norm_num), hunc]
  have hstep : mrnsdStep A b x = !₂[2, 3] := by
    ext j; rw [mrnsdStep_apply, hstepSize, hdir]
    fin_cases j <;> simp [x] <;> norm_num
  refine ⟨hdir, hbd, hunc, hstepSize, hstep, ?_⟩
  rw [hstep]; intro j; fin_cases j <;> norm_num

/-- **Boundary-clamped MRNSD witness on `Fin 2`**: for `A = 1`, `b = !₂[3, -1]`, and
`x = !₂[1, 1]`, the unconstrained step `mrnsdUncStep = 1` exceeds the boundary cap
`mrnsdBoundaryBound = 1 / 2`, so `mrnsdStepSize = 1 / 2` and a single MRNSD update clamps
coordinate `1` to `0` at `!₂[2, 0]`. -/
theorem mrnsdStep_clamped_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 2) := !₂[3, -1]
    let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    mrnsdDir A b x = !₂[2, -2] ∧
      mrnsdUncStep A b x = 1 ∧
      mrnsdBoundaryBound x (mrnsdDir A b x) = ENNReal.ofReal (1 / 2 : ℝ) ∧
      mrnsdBoundaryBound x (mrnsdDir A b x) < ENNReal.ofReal (mrnsdUncStep A b x) ∧
      mrnsdStepSize A b x = 1 / 2 ∧
      mrnsdStep A b x = !₂[2, 0] ∧
      (mrnsdStep A b x).ofLp 1 = 0 := by
  intro A b x
  have hdir : mrnsdDir A b x = !₂[2, -2] := by
    ext j; rw [mrnsdDir_apply, primalGrad_one_fin_two]
    fin_cases j <;> simp [b, x] <;> norm_num
  have hunc : mrnsdUncStep A b x = 1 := by
    rw [mrnsdUncStep_def, hdir, primalGrad_one_fin_two, EuclideanSpace.norm_sq_eq]
    simp [PiLp.inner_apply, Fin.sum_univ_two, A, b, x]; norm_num
  have hbd : mrnsdBoundaryBound x (mrnsdDir A b x) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [hdir, mrnsdBoundaryBound_def]
    refine le_antisymm ?_ (le_iInf fun ⟨j, hj⟩ ↦ ?_)
    · have hle := iInf_le
        (fun j : {j : Fin 2 // (!₂[2, -2] : EuclideanSpace ℝ (Fin 2)).ofLp j < 0} ↦
          ENNReal.ofReal (-x.ofLp j.val / (!₂[2, -2] : EuclideanSpace ℝ (Fin 2)).ofLp j.val))
        ⟨1, by norm_num⟩
      simpa [x] using hle
    · fin_cases j
      · norm_num at hj
      · simp [x]
  have hlt : mrnsdBoundaryBound x (mrnsdDir A b x) < ENNReal.ofReal (mrnsdUncStep A b x) := by
    rw [hbd, hunc]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
  have hs_ne : mrnsdDir A b x ≠ 0 := by
    rw [hdir]; intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp at h1
  have hstepSize : mrnsdStepSize A b x = 1 / 2 := by
    rw [mrnsdStepSize_of_mrnsdDir_ne_zero hs_ne, min_eq_right hlt.le, hbd,
      ENNReal.toReal_ofReal (by positivity)]
  have hstep : mrnsdStep A b x = !₂[2, 0] := by
    ext j; rw [mrnsdStep_apply, hstepSize, hdir]
    fin_cases j
    · simp [x]; norm_num
    · simp [x]
  refine ⟨hdir, hunc, hbd, hlt, hstepSize, hstep, ?_⟩
  rw [hstep]; rfl

end FinTwoWitnesses

end NNLS
