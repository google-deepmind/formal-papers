module

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Rademacher Sums of Rank-One Symmetric Matrices

For vectors in a finite-dimensional real Euclidean space `EuclideanSpace ℝ d`, this module defines
the symmetric rank-one outer-product matrix `EuclideanSpace.rankOneMatrix v = v vᵀ`, establishes
its spectral, norm, trace, and intrinsic-dimension properties, and derives non-asymptotic
concentration and expectation bounds for Rademacher sums `∑ i ∈ s, ε i • rankOneMatrix (v i)`:

1. **Rank-one symmetric matrices (`rankOneMatrix`)**: symmetry, positive semidefiniteness,
   Euclidean linear action `x ↦ ⟪v, x⟫_ℝ • v`, idempotency up to scaling `M ^ 2 = (‖v‖ ^ 2) • M`,
   trace `‖v‖ ^ 2`, Euclidean operator norm `‖v‖ ^ 2`, intrinsic dimension `1` for `v ≠ 0`, and
   operator-norm bridge to `Matrix.toEuclideanCLM`.
2. **Matrix Bernstein tail bound (`probReal_norm_rademacher_rankOne_sum_ge_le`)**: for centered
   independent `{±1}`-valued Rademacher signs `ε i` and vectors `v i` with `‖v i‖ ^ 2 ≤ R` and
   `‖∑ i ∈ s, rankOneMatrix (v i)‖ ≤ B`, derives the two-sided operator-norm tail bound with
   prefactor `4 * Fintype.card d` from `Matrix.intrinsic_matrix_bernstein_norm` using the
   variance proxy `V = R • ∑ i ∈ s, rankOneMatrix (v i)`.
3. **Rudelson layer-cake expectation bound (`integral_norm_rademacher_rankOne_sum_le`,
   `integral_norm_rademacher_rankOne_sum_le_sqrt`)**: integrates the Matrix Bernstein tail bound via
   layer-cake representation for `2 ≤ Fintype.card d` to bound the expected operator norm by
   `9 * Real.sqrt (R * B * Real.log (Fintype.card d)) + 8 * R * Real.log (Fintype.card d)` and
   by `17 * Real.sqrt (R * Real.log (Fintype.card d)) * Real.sqrt B` when
   `R * Real.log (Fintype.card d) ≤ B`.
4. **Concrete `Fin 2` witnesses**: verifies non-vacuity and sharpness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `EuclideanSpace.rankOneMatrix`, `EuclideanSpace.rankOneMatrix_def`,
  `EuclideanSpace.rankOneMatrix_apply`, `EuclideanSpace.rankOneMatrix_zero`,
  `EuclideanSpace.rankOneMatrix_neg`, `EuclideanSpace.rankOneMatrix_smul`,
  `EuclideanSpace.isSymm_rankOneMatrix`, `EuclideanSpace.posSemidef_rankOneMatrix`,
  `EuclideanSpace.toEuclideanLin_rankOneMatrix_apply`, `EuclideanSpace.rankOneMatrix_sq`,
  `EuclideanSpace.trace_rankOneMatrix`, `EuclideanSpace.norm_rankOneMatrix`,
  `EuclideanSpace.intrinsicDim_rankOneMatrix_of_ne_zero`
* `EuclideanSpace.l2_opNorm_eq_opNorm_toEuclideanCLM`, `EuclideanSpace.norm_toEuclideanLin_apply_le`
* `EuclideanSpace.probReal_norm_rademacher_rankOne_sum_ge_le`
* `EuclideanSpace.integral_norm_rademacher_rankOne_sum_le`,
  `EuclideanSpace.integral_norm_rademacher_rankOne_sum_le_sqrt`
* `EuclideanSpace.rankOneMatrix_witness_fin_two`,
  `EuclideanSpace.rademacher_rankOne_witness_fin_two`

## Standard Lean axioms

All declarations are proved from standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Avinash Bhardwaj, Animesh Bhandari, *Study of weaving frames in Krein spaces*,
  arXiv:2502.20716 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace EuclideanSpace

/-! ### 1. Rank-One Symmetric Outer-Product Matrices -/

section RankOne

variable {d : Type*}

/-- Symmetric rank-one outer-product matrix `v vᵀ : Matrix d d ℝ` of `v : EuclideanSpace ℝ d`. -/
def rankOneMatrix (v : EuclideanSpace ℝ d) : Matrix d d ℝ :=
  Matrix.vecMulVec (WithLp.ofLp v) (WithLp.ofLp v)

/-- Definitional unfolding of `EuclideanSpace.rankOneMatrix`. -/
lemma rankOneMatrix_def (v : EuclideanSpace ℝ d) :
    rankOneMatrix v = Matrix.vecMulVec (WithLp.ofLp v) (WithLp.ofLp v) := by
  rfl

@[simp, grind =]
lemma rankOneMatrix_apply (v : EuclideanSpace ℝ d) (i j : d) :
    rankOneMatrix v i j = v i * v j := by
  rfl

@[simp, grind =]
lemma rankOneMatrix_zero : rankOneMatrix (0 : EuclideanSpace ℝ d) = 0 := by
  ext i j; simp

@[simp, grind =]
lemma rankOneMatrix_neg (v : EuclideanSpace ℝ d) : rankOneMatrix (-v) = rankOneMatrix v := by
  ext i j; simp

/-- Scalar scaling acts quadratically on `EuclideanSpace.rankOneMatrix`. -/
lemma rankOneMatrix_smul (c : ℝ) (v : EuclideanSpace ℝ d) :
    rankOneMatrix (c • v) = (c ^ 2) • rankOneMatrix v := by
  ext i j; simp only [rankOneMatrix_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply]; ring

/-- Every rank-one outer-product matrix `rankOneMatrix v` is real symmetric. -/
lemma isSymm_rankOneMatrix (v : EuclideanSpace ℝ d) : (rankOneMatrix v).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, mul_comm]

/-- Every rank-one outer-product matrix `rankOneMatrix v` is positive semidefinite. -/
lemma posSemidef_rankOneMatrix [Finite d] (v : EuclideanSpace ℝ d) :
    (rankOneMatrix v).PosSemidef := by
  rw [rankOneMatrix_def]
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (WithLp.ofLp v)

/-- The Euclidean linear map of `rankOneMatrix v` acts as orthogonal projection along `v` scaled
by `‖v‖ ^ 2`: `x ↦ ⟪v, x⟫_ℝ • v`. -/
theorem toEuclideanLin_rankOneMatrix_apply [Fintype d] [DecidableEq d]
    (v x : EuclideanSpace ℝ d) :
    Matrix.toEuclideanLin (rankOneMatrix v) x = ⟪v, x⟫_ℝ • v := by
  ext i
  have hinner : ⟪v, x⟫_ℝ = WithLp.ofLp v ⬝ᵥ WithLp.ofLp x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp [star_trivial]
  simp [rankOneMatrix_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec,
    hinner]

/-- Squaring `rankOneMatrix v` multiplies it by `‖v‖ ^ 2`. -/
theorem rankOneMatrix_sq [Fintype d] [DecidableEq d] (v : EuclideanSpace ℝ d) :
    (rankOneMatrix v) ^ 2 = (‖v‖ ^ 2) • rankOneMatrix v := by
  have hdot : WithLp.ofLp v ⬝ᵥ WithLp.ofLp v = ‖v‖ ^ 2 := by
    have h := real_inner_self_eq_norm_sq v
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa only [star_trivial] using h
  rw [sq, rankOneMatrix_def, Matrix.vecMulVec_mul_vecMulVec, hdot, Matrix.vecMulVec_smul]

/-- The trace of `rankOneMatrix v` equals `‖v‖ ^ 2`. -/
theorem trace_rankOneMatrix [Fintype d] (v : EuclideanSpace ℝ d) :
    (rankOneMatrix v).trace = ‖v‖ ^ 2 := by
  have hdot : WithLp.ofLp v ⬝ᵥ WithLp.ofLp v = ‖v‖ ^ 2 := by
    have h := real_inner_self_eq_norm_sq v
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa only [star_trivial] using h
  rw [rankOneMatrix_def, Matrix.trace_vecMulVec, hdot]

/-- Operator-norm bridge: the L2 operator norm on `Matrix d d ℝ` agrees with the continuous
linear operator norm of `Matrix.toEuclideanCLM`. -/
lemma l2_opNorm_eq_opNorm_toEuclideanCLM [Fintype d] [DecidableEq d] (A : Matrix d d ℝ) :
    ‖A‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ :=
  (Matrix.l2_opNorm_toEuclideanCLM A).symm

/-- Operator-norm application bound for `Matrix.toEuclideanLin`. -/
lemma norm_toEuclideanLin_apply_le [Fintype d] [DecidableEq d] (A : Matrix d d ℝ)
    (x : EuclideanSpace ℝ d) : ‖Matrix.toEuclideanLin A x‖ ≤ ‖A‖ * ‖x‖ := by
  rw [l2_opNorm_eq_opNorm_toEuclideanCLM, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  exact ContinuousLinearMap.le_opNorm _ x

/-- The Euclidean operator norm of `rankOneMatrix v` equals `‖v‖ ^ 2`. -/
theorem norm_rankOneMatrix [Fintype d] [DecidableEq d] (v : EuclideanSpace ℝ d) :
    ‖rankOneMatrix v‖ = ‖v‖ ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hpsd := posSemidef_rankOneMatrix v
    have hne : rankOneMatrix v ≠ 0 := by
      intro h0
      have htr := trace_rankOneMatrix v
      rw [h0, Matrix.trace_zero] at htr
      nlinarith [sq_pos_of_pos hv_pos]
    have hdim1 := hpsd.one_le_intrinsicDim_of_ne_zero hne
    rw [Matrix.intrinsicDim_def, trace_rankOneMatrix,
      one_le_div (norm_pos_iff.mpr hne)] at hdim1
    have hlow : ‖v‖ ^ 2 ≤ ‖rankOneMatrix v‖ := by
      have happ := norm_toEuclideanLin_apply_le (rankOneMatrix v) v
      rw [toEuclideanLin_rankOneMatrix_apply, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (sq_nonneg ‖v‖)] at happ
      nlinarith [sq_nonneg ‖v‖]
    exact le_antisymm hdim1 hlow

/-- Every nonzero rank-one outer-product matrix has intrinsic dimension `1`. -/
theorem intrinsicDim_rankOneMatrix_of_ne_zero [Fintype d] [DecidableEq d]
    {v : EuclideanSpace ℝ d} (hv : v ≠ 0) : (rankOneMatrix v).intrinsicDim = 1 := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [Matrix.intrinsicDim_def, trace_rankOneMatrix, norm_rankOneMatrix]
  exact div_self (ne_of_gt (sq_pos_of_pos hv_pos))

end RankOne

/-! ### 2. Matrix Bernstein Tail Bound for Rademacher Sums of Rank-One Matrices -/

section RademacherTail

private lemma posSemidef_finsetSum_rankOne {ι d : Type*} [Finite d] (s : Finset ι)
    (v : ι → EuclideanSpace ℝ d) : (∑ i ∈ s, rankOneMatrix (v i)).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a s' ha ih =>
    rw [sum_insert ha]
    exact (posSemidef_rankOneMatrix (v a)).add ih

private lemma posSemidef_smul_real {d : Type*} [Finite d] {A : Matrix d d ℝ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • A).PosSemidef := by
  let _ : Fintype d := Fintype.ofFinite d
  rw [← Matrix.nonneg_iff_posSemidef] at hA ⊢
  exact smul_nonneg hc hA

private lemma aemeasurable_rademacher_sum {ι Ω d : Type*} [Finite d] [MeasurableSpace Ω]
    {μ : Measure Ω} {ε : ι → Ω → ℝ} (hε_meas : ∀ i, AEMeasurable (ε i) μ)
    (v : ι → EuclideanSpace ℝ d) (s : Finset ι) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, ε i ω • rankOneMatrix (v i)) μ := by
  classical
  let _ : Fintype d := Fintype.ofFinite d
  induction s using Finset.induction with
  | empty => exact aemeasurable_const
  | @insert a s' ha ih =>
    simp_rw [sum_insert ha]
    exact ((hε_meas a).smul_const (rankOneMatrix (v a))).add ih

/-- **Matrix Bernstein tail bound for Rademacher sums of symmetric rank-one matrices**:
for independent centered `{±1}`-valued Rademacher signs `ε i` and vectors `v i` with
`‖v i‖ ^ 2 ≤ R` and `‖∑ i ∈ s, rankOneMatrix (v i)‖ ≤ B`, the two-sided operator norm tail
satisfies `μ.real {ω | t ≤ ‖∑ i ∈ s, ε i ω • rankOneMatrix (v i)‖} ≤
4 * Fintype.card d * Real.exp (-(t ^ 2 / 2) / (R * B + R * t / 3))` for every `t ≥ 0`. -/
theorem probReal_norm_rademacher_rankOne_sum_ge_le {ι Ω d : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype d] [DecidableEq d] [Nonempty d]
    (s : Finset ι) {ε : ι → Ω → ℝ} (hε_ind : iIndepFun ε μ)
    (hε_meas : ∀ i, AEMeasurable (ε i) μ)
    (hε_sign : ∀ i ∈ s, ∀ᵐ ω ∂μ, ε i ω = 1 ∨ ε i ω = -1)
    (hε_mean : ∀ i ∈ s, ∫ ω, ε i ω ∂μ = 0)
    (v : ι → EuclideanSpace ℝ d) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 < B)
    (hv : ∀ i ∈ s, ‖v i‖ ^ 2 ≤ R) (hsum : ‖∑ i ∈ s, rankOneMatrix (v i)‖ ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, ε i ω • rankOneMatrix (v i)‖} ≤
      4 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (R * B + R * t / 3)) := by
  have hd_ge1 : (1 : ℝ) ≤ (Fintype.card d : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := d))
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [zero_pow (by decide : 2 ≠ 0), zero_div, neg_zero, mul_zero, add_zero,
      Real.exp_zero, mul_one]
    linarith [measureReal_le_one (μ := μ)
      (s := {ω | (0 : ℝ) ≤ ‖∑ i ∈ s, ε i ω • rankOneMatrix (v i)‖})]
  · rcases hR.eq_or_lt with rfl | hR_pos
    · have hv0 : ∀ i ∈ s, v i = 0 := fun i hi ↦ by
        have hsq : ‖v i‖ ^ 2 ≤ 0 := hv i hi
        have h0 : ‖v i‖ = 0 := by nlinarith [norm_nonneg (v i)]
        exact norm_eq_zero.mp h0
      have hemp : {ω | t ≤ ‖∑ i ∈ s, ε i ω • rankOneMatrix (v i)‖} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        have hzero : ∑ i ∈ s, ε i ω • rankOneMatrix (v i) = 0 :=
          sum_eq_zero fun i hi ↦ by simp [hv0 i hi]
        rw [hzero, norm_zero]
        exact ht_pos
      rw [hemp, measureReal_empty]
      positivity
    · have hRB_pos : 0 < R * B := mul_pos hR_pos hB
      let S₀ : Matrix d d ℝ := ∑ i ∈ s, rankOneMatrix (v i)
      let V : Matrix d d ℝ := R • S₀
      have hS₀_psd : S₀.PosSemidef := posSemidef_finsetSum_rankOne s v
      have hV_psd : V.PosSemidef := posSemidef_smul_real hS₀_psd hR
      let Z : ι → Ω → Matrix d d ℝ := fun i ω ↦ ε i ω • rankOneMatrix (v i)
      have hZ_ind : iIndepFun Z μ :=
        hε_ind.comp (fun i r ↦ r • rankOneMatrix (v i)) (fun i ↦ measurable_id.smul_const _)
      have hZ_meas : ∀ i, AEMeasurable (Z i) μ :=
        fun i ↦ (hε_meas i).smul_const (rankOneMatrix (v i))
      have hZ_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm := fun i _ ↦
        Filter.Eventually.of_forall fun ω ↦ (isSymm_rankOneMatrix (v i)).smul (ε i ω)
      have hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0 := fun i hi ↦ by
        change ∫ ω, ε i ω • rankOneMatrix (v i) ∂μ = 0
        rw [integral_smul_const, hε_mean i hi, zero_smul]
      have hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ R := fun i hi ↦ by
        filter_upwards [hε_sign i hi] with ω hω
        have habs : |ε i ω| = 1 := by rcases hω with h1 | h1 <;> simp [h1]
        change ‖ε i ω • rankOneMatrix (v i)‖ ≤ R
        rw [norm_smul, Real.norm_eq_abs, habs, one_mul, norm_rankOneMatrix]
        exact hv i hi
      have hV_le : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V := by
        have hterm : ∀ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ = (‖v i‖ ^ 2) • rankOneMatrix (v i) := by
          intro i hi
          have hae : (fun ω ↦ (Z i ω) ^ 2) =ᵐ[μ] fun _ ↦ (‖v i‖ ^ 2) • rankOneMatrix (v i) := by
            filter_upwards [hε_sign i hi] with ω hω
            have hsq : ε i ω ^ 2 = 1 := by rcases hω with h1 | h1 <;> norm_num [h1]
            change (ε i ω • rankOneMatrix (v i)) ^ 2 = (‖v i‖ ^ 2) • rankOneMatrix (v i)
            rw [sq, smul_mul_smul_comm, ← sq, hsq, one_smul, ← sq, rankOneMatrix_sq]
          rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
        rw [sum_congr rfl hterm]
        change ∑ i ∈ s, (‖v i‖ ^ 2) • rankOneMatrix (v i) ≤ R • ∑ i ∈ s, rankOneMatrix (v i)
        rw [smul_sum]
        refine sum_le_sum fun i hi ↦ ?_
        rw [Matrix.le_iff, ← sub_smul]
        exact posSemidef_smul_real (posSemidef_rankOneMatrix (v i)) (sub_nonneg.mpr (hv i hi))
      have hmb := Matrix.intrinsic_matrix_bernstein_norm hZ_ind hZ_meas hR hZ_symm hZ_mean hZ_bdd
        hV_psd hV_le ht (Or.inl ht_pos)
      have hV_norm : ‖V‖ ≤ R * B := by
        change ‖R • S₀‖ ≤ R * B
        rw [norm_smul, Real.norm_of_nonneg hR]
        exact mul_le_mul_of_nonneg_left hsum hR
      have hdim_le : V.intrinsicDim ≤ (Fintype.card d : ℝ) := hV_psd.intrinsicDim_le_card
      have hexp_le : Real.exp (-(t ^ 2 / 2) / (‖V‖ + R * t / 3)) ≤
          Real.exp (-(t ^ 2 / 2) / (R * B + R * t / 3)) := by
        apply Real.exp_le_exp.mpr
        have hden1 : 0 < ‖V‖ + R * t / 3 := by positivity
        have hden2 : ‖V‖ + R * t / 3 ≤ R * B + R * t / 3 := by linarith
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by positivity) hden1 hden2
      calc μ.real {ω | t ≤ ‖∑ i ∈ s, ε i ω • rankOneMatrix (v i)‖}
          ≤ 4 * V.intrinsicDim * Real.exp (-(t ^ 2 / 2) / (‖V‖ + R * t / 3)) := hmb
        _ ≤ 4 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (R * B + R * t / 3)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdim_le (by norm_num)) hexp_le
              (Real.exp_nonneg _) (by positivity)

end RademacherTail

/-! ### 3. Layer-Cake Expectation Bound (Rudelson's Lemma) -/

section ExpectationBound

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h : (1 : ℝ) < 2 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.lt_log_iff_exp_lt (by positivity)]
    have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hexp2 : Real.exp ((2 : ℝ) * 1) = Real.exp 1 * Real.exp 1 := by
      rw [two_mul, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  linarith

private lemma integral_Ioc_exp_neg_mul_le {C c a b : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hab : a ≤ b) :
    ∫ t in Ioc a b, C * Real.exp (-c * t) ≤ (C / c) * Real.exp (-c * a) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ -(C / c) * Real.exp (-c * t)) (C * Real.exp (-c * x)) x := by
    intro x _
    have hd : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) x := by
      simpa using (hasDerivAt_id x).const_mul (-c)
    convert (hd.exp).const_mul (-(C / c)) using 1
    field_simp [hc.ne']
  have hint : IntervalIntegrable (fun t : ℝ ↦ C * Real.exp (-c * t)) volume a b :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hrem : 0 ≤ (C / c) * Real.exp (-c * b) := mul_nonneg (by positivity) (Real.exp_nonneg _)
  linarith

private lemma exponent_linear_lower_bound {R B L t₀ t : ℝ} (hR : 0 < R) (hB : 0 < B) (hL : 0 < L)
    (ht₀ : t₀ = Real.sqrt (8 * R * B * L) + (8 / 3) * R * L) (ht : t₀ ≤ t) :
    (2 * L / t₀) * t ≤ (t ^ 2 / 2) / (R * B + R * t / 3) := by
  have ht₀_pos : 0 < t₀ := by
    rw [ht₀]; positivity
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht
  have hden_pos : 0 < R * B + R * t / 3 := by positivity
  have h1 : Real.sqrt (8 * R * B * L) ≤ t₀ := by
    rw [ht₀]; linarith [show 0 ≤ (8 / 3 : ℝ) * R * L by positivity]
  have h2 : (8 / 3) * R * L ≤ t₀ := by
    rw [ht₀]; linarith [Real.sqrt_nonneg (8 * R * B * L)]
  have hsq : 8 * R * B * L ≤ t₀ ^ 2 := by
    calc 8 * R * B * L = (Real.sqrt (8 * R * B * L)) ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
      _ ≤ t₀ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have ht₀t : t₀ ^ 2 ≤ t₀ * t := by
    rw [sq]; exact mul_le_mul_of_nonneg_left ht ht₀_pos.le
  have hquad : 4 * L * (R * B + R * t / 3) ≤ t₀ * t := by
    have ha : 4 * L * (R * B) ≤ (1 / 2) * (t₀ * t) := by linarith
    have hb : 4 * L * (R * t / 3) ≤ (1 / 2) * (t₀ * t) := by
      have hm := mul_le_mul_of_nonneg_right h2 ht_pos.le
      linarith
    linarith
  rw [div_mul_eq_mul_div, div_le_div_iff₀ ht₀_pos hden_pos]
  have hstep1 : 2 * L * t * (R * B + R * t / 3) ≤ (t₀ * t / 2) * t := by
    nlinarith [ht_pos]
  have hstep2 : (t₀ * t / 2) * t ≤ (t ^ 2 / 2) * t₀ := by
    have hm := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ t ^ 2 / 2)
    linarith
  exact hstep1.trans hstep2

private lemma tail_integral_factor_bound {D L t₀ c : ℝ} (hD : 2 ≤ D) (hL_def : L = Real.log D)
    (ht₀ : 0 < t₀) (hc : c = 2 * L / t₀) :
    (4 * D / c) * Real.exp (-c * t₀) ≤ 2 * t₀ := by
  have hD_pos : 0 < D := by linarith
  have hL : 1 / 2 < L := by
    rw [hL_def]
    exact half_lt_log_two.trans_le (Real.log_le_log (by norm_num) hD)
  have hL_pos : 0 < L := by linarith
  have hct₀ : -c * t₀ = -L - L := by
    rw [hc]; field_simp [ht₀.ne']; ring
  have hval : (4 * D / c) * Real.exp (-c * t₀) = (2 / (L * D)) * t₀ := by
    rw [hct₀, Real.exp_sub, Real.exp_neg, hL_def, Real.exp_log hD_pos, ← hL_def, hc]
    field_simp [hL_pos.ne', hD_pos.ne', ht₀.ne']; ring
  have hLD : 1 ≤ L * D := by nlinarith
  have hfac : 2 / (L * D) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [hval]
  exact mul_le_mul_of_nonneg_right hfac ht₀.le

/-- **Rudelson's layer-cake expectation bound** for Rademacher sums of rank-one symmetric
matrices: for `2 ≤ Fintype.card d`, independent centered `{±1}`-valued Rademacher signs `ε i`,
and vectors `v i` with `‖v i‖ ^ 2 ≤ R` and `‖∑ i ∈ s, rankOneMatrix (v i)‖ ≤ B` (`0 ≤ R`, `0 < B`),
`∫ ω, ‖∑ i ∈ s, ε i ω • rankOneMatrix (v i)‖ ∂μ ≤
9 * Real.sqrt (R * B * Real.log (Fintype.card d)) + 8 * R * Real.log (Fintype.card d)`. -/
theorem integral_norm_rademacher_rankOne_sum_le {ι Ω d : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype d] [DecidableEq d]
    (hd : 2 ≤ Fintype.card d) (s : Finset ι) {ε : ι → Ω → ℝ} (hε_ind : iIndepFun ε μ)
    (hε_meas : ∀ i, AEMeasurable (ε i) μ)
    (hε_sign : ∀ i ∈ s, ∀ᵐ ω ∂μ, ε i ω = 1 ∨ ε i ω = -1)
    (hε_mean : ∀ i ∈ s, ∫ ω, ε i ω ∂μ = 0)
    (v : ι → EuclideanSpace ℝ d) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 < B)
    (hv : ∀ i ∈ s, ‖v i‖ ^ 2 ≤ R) (hsum : ‖∑ i ∈ s, rankOneMatrix (v i)‖ ≤ B) :
    ∫ ω, ‖∑ i ∈ s, ε i ω • rankOneMatrix (v i)‖ ∂μ ≤
      9 * Real.sqrt (R * B * Real.log (Fintype.card d)) + 8 * R * Real.log (Fintype.card d) := by
  have _ : Nonempty d := Fintype.card_pos_iff.mp (by omega)
  rcases hR.eq_or_lt with rfl | hR_pos
  · have hv0 : ∀ i ∈ s, v i = 0 := fun i hi ↦ by
      have hsq : ‖v i‖ ^ 2 ≤ 0 := hv i hi
      have h0 : ‖v i‖ = 0 := by nlinarith [norm_nonneg (v i)]
      exact norm_eq_zero.mp h0
    have hint0 : ∫ ω, ‖∑ i ∈ s, ε i ω • rankOneMatrix (v i)‖ ∂μ = 0 := by
      simp_rw [show ∀ ω, ∑ i ∈ s, ε i ω • rankOneMatrix (v i) = 0 from fun ω ↦
        sum_eq_zero fun i hi ↦ by simp [hv0 i hi]]
      simp
    simp [hint0]
  · let D : ℝ := (Fintype.card d : ℝ)
    let L : ℝ := Real.log D
    have hD_ge2 : (2 : ℝ) ≤ D := by dsimp only [D]; exact_mod_cast hd
    have hL_gt_half : (1 / 2 : ℝ) < L :=
      half_lt_log_two.trans_le (Real.log_le_log (by norm_num) hD_ge2)
    have hL_pos : 0 < L := by linarith
    let X : Ω → ℝ := fun ω ↦ ‖∑ i ∈ s, ε i ω • rankOneMatrix (v i)‖
    have hX_meas : AEMeasurable X μ :=
      continuous_norm.measurable.comp_aemeasurable (aemeasurable_rademacher_sum hε_meas v s)
    have hX_le : ∀ᵐ ω ∂μ, X ω ≤ (s.card : ℝ) * R := by
      filter_upwards [(ae_ball_iff s.countable_toSet).mpr hε_sign] with ω hω
      refine (norm_sum_le s _).trans ((sum_le_sum fun i hi ↦ ?_).trans_eq (by
        rw [sum_const, nsmul_eq_mul]))
      have habs : |ε i ω| = 1 := by rcases hω i hi with h1 | h1 <;> simp [h1]
      rw [norm_smul, Real.norm_eq_abs, habs, one_mul, norm_rankOneMatrix]
      exact hv i hi
    have hX_int : Integrable X μ :=
      Integrable.of_bound hX_meas.aestronglyMeasurable ((s.card : ℝ) * R) (by
        filter_upwards [hX_le] with ω hω
        rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)])
    let t₀ : ℝ := Real.sqrt (8 * R * B * L) + (8 / 3) * R * L
    have ht₀_pos : 0 < t₀ := by positivity
    let M : ℝ := max t₀ ((s.card : ℝ) * R)
    have ht₀M : t₀ ≤ M := le_max_left _ _
    have hXM : X ≤ᵐ[μ] fun _ ↦ M := by
      filter_upwards [hX_le] with ω hω; exact hω.trans (le_max_right _ _)
    let F : ℝ → ℝ := fun t ↦ μ.real {ω | t ≤ X ω}
    have hF_anti : Antitone F := fun _ _ hle ↦ measureReal_mono fun _ hω ↦ hle.trans hω
    have hF_meas : Measurable F := hF_anti.measurable
    let c : ℝ := 2 * L / t₀
    have hc_pos : 0 < c := by positivity
    let G : ℝ → ℝ := fun t ↦ (4 * D) * Real.exp (-c * t)
    have hF_le_G : ∀ t ∈ Ioc t₀ M, F t ≤ G t := by
      intro t ht
      have ht_ge : t₀ ≤ t := le_of_lt ht.1
      have htail := probReal_norm_rademacher_rankOne_sum_ge_le s hε_ind hε_meas hε_sign hε_mean
        v hR_pos.le hB hv hsum (ht₀_pos.le.trans ht_ge)
      have hexp_lin := exponent_linear_lower_bound hR_pos hB hL_pos rfl ht_ge
      have hexp_mono : Real.exp (-(t ^ 2 / 2) / (R * B + R * t / 3)) ≤ Real.exp (-c * t) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div, show -c * t = -(c * t) by ring, neg_le_neg_iff]
        exact hexp_lin
      exact htail.trans (mul_le_mul_of_nonneg_left hexp_mono (by positivity))
    have hF_int_Ioc : IntegrableOn F (Ioc 0 t₀) :=
      Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hF_meas.aestronglyMeasurable (M := 1)
        (Filter.Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hF_int_Ioc2 : IntegrableOn F (Ioc t₀ M) :=
      Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hF_meas.aestronglyMeasurable (M := 1)
        (Filter.Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hG_int_Ioc2 : IntegrableOn G (Ioc t₀ M) :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).integrableOn_Ioc
    have hIoc1_le : ∫ t in Ioc 0 t₀, F t ≤ t₀ := by
      calc ∫ t in Ioc 0 t₀, F t ≤ ∫ _t in Ioc 0 t₀, (1 : ℝ) :=
            setIntegral_mono_on hF_int_Ioc (integrableOn_const measure_Ioc_lt_top.ne)
              measurableSet_Ioc fun _ _ ↦ measureReal_le_one
        _ = t₀ := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le ht₀_pos.le,
              sub_zero]
    have hIoc2_le : ∫ t in Ioc t₀ M, F t ≤ 2 * t₀ :=
      (setIntegral_mono_on hF_int_Ioc2 hG_int_Ioc2 measurableSet_Ioc hF_le_G).trans
        ((integral_Ioc_exp_neg_mul_le (by positivity) hc_pos ht₀M).trans
          (tail_integral_factor_bound hD_ge2 rfl ht₀_pos rfl))
    have hlayer : ∫ ω, X ω ∂μ = ∫ t in Ioc 0 M, F t :=
      hX_int.integral_eq_integral_Ioc_meas_le
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hXM
    have hsplit : ∫ t in Ioc 0 M, F t = (∫ t in Ioc 0 t₀, F t) + ∫ t in Ioc t₀ M, F t := by
      have hdisj : Disjoint (Ioc 0 t₀) (Ioc t₀ M) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
      rw [← Ioc_union_Ioc_eq_Ioc ht₀_pos.le ht₀M,
        setIntegral_union hdisj measurableSet_Ioc hF_int_Ioc hF_int_Ioc2]
    have hsqrt8 : Real.sqrt (8 * R * B * L) ≤ 3 * Real.sqrt (R * B * L) := by
      rw [show 8 * R * B * L = 8 * (R * B * L) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
      have hs8 : Real.sqrt 8 ≤ 3 := by rw [Real.sqrt_le_iff]; norm_num
      exact mul_le_mul_of_nonneg_right hs8 (Real.sqrt_nonneg _)
    calc ∫ ω, X ω ∂μ = (∫ t in Ioc 0 t₀, F t) + ∫ t in Ioc t₀ M, F t := hlayer.trans hsplit
      _ ≤ 3 * t₀ := by linarith
      _ ≤ 9 * Real.sqrt (R * B * L) + 8 * R * L := by dsimp only [t₀]; linarith

/-- **Square-root regime corollary of Rudelson's expectation bound**: when
`R * Real.log (Fintype.card d) ≤ B`, the linear term is dominated by the square-root term, giving
`∫ ω, ‖∑ i ∈ s, ε i ω • rankOneMatrix (v i)‖ ∂μ ≤
17 * Real.sqrt (R * Real.log (Fintype.card d)) * Real.sqrt B`. -/
theorem integral_norm_rademacher_rankOne_sum_le_sqrt {ι Ω d : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype d] [DecidableEq d]
    (hd : 2 ≤ Fintype.card d) (s : Finset ι) {ε : ι → Ω → ℝ} (hε_ind : iIndepFun ε μ)
    (hε_meas : ∀ i, AEMeasurable (ε i) μ)
    (hε_sign : ∀ i ∈ s, ∀ᵐ ω ∂μ, ε i ω = 1 ∨ ε i ω = -1)
    (hε_mean : ∀ i ∈ s, ∫ ω, ε i ω ∂μ = 0)
    (v : ι → EuclideanSpace ℝ d) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 < B)
    (hv : ∀ i ∈ s, ‖v i‖ ^ 2 ≤ R) (hsum : ‖∑ i ∈ s, rankOneMatrix (v i)‖ ≤ B)
    (hreg : R * Real.log (Fintype.card d) ≤ B) :
    ∫ ω, ‖∑ i ∈ s, ε i ω • rankOneMatrix (v i)‖ ∂μ ≤
      17 * Real.sqrt (R * Real.log (Fintype.card d)) * Real.sqrt B := by
  have hD_ge2 : (2 : ℝ) ≤ (Fintype.card d : ℝ) := by exact_mod_cast hd
  have hL_nn : 0 ≤ Real.log (Fintype.card d) :=
    Real.log_nonneg (by linarith)
  have hRL_nn : 0 ≤ R * Real.log (Fintype.card d) := mul_nonneg hR hL_nn
  have hsqrt_eq : Real.sqrt (R * B * Real.log (Fintype.card d)) =
      Real.sqrt (R * Real.log (Fintype.card d)) * Real.sqrt B := by
    rw [show R * B * Real.log (Fintype.card d) = (R * Real.log (Fintype.card d)) * B by ring,
      Real.sqrt_mul hRL_nn]
  have hlin_le : R * Real.log (Fintype.card d) ≤
      Real.sqrt (R * Real.log (Fintype.card d)) * Real.sqrt B := by
    calc R * Real.log (Fintype.card d)
        = Real.sqrt (R * Real.log (Fintype.card d)) * Real.sqrt (R * Real.log (Fintype.card d)) :=
            (Real.mul_self_sqrt hRL_nn).symm
      _ ≤ Real.sqrt (R * Real.log (Fintype.card d)) * Real.sqrt B :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hreg) (Real.sqrt_nonneg _)
  calc ∫ ω, ‖∑ i ∈ s, ε i ω • rankOneMatrix (v i)‖ ∂μ
      ≤ 9 * Real.sqrt (R * B * Real.log (Fintype.card d)) + 8 * R * Real.log (Fintype.card d) :=
          integral_norm_rademacher_rankOne_sum_le hd s hε_ind hε_meas hε_sign hε_mean v hR hB hv
            hsum
    _ = 9 * (Real.sqrt (R * Real.log (Fintype.card d)) * Real.sqrt B) +
          8 * (R * Real.log (Fintype.card d)) := by rw [hsqrt_eq]; ring
    _ ≤ 17 * Real.sqrt (R * Real.log (Fintype.card d)) * Real.sqrt B := by linarith

end ExpectationBound

/-! ### 4. Concrete Positive Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Positive `Fin 2` witness: `rankOneMatrix (EuclideanSpace.single 0 1)` is symmetric,
positive semidefinite, idempotent, has trace `1`, operator norm `1`, and intrinsic dimension `1`. -/
theorem rankOneMatrix_witness_fin_two :
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := rankOneMatrix v
    M.IsSymm ∧ M.PosSemidef ∧ M ^ 2 = M ∧ M.trace = 1 ∧ ‖M‖ = 1 ∧ M.intrinsicDim = 1 := by
  intro v M
  have hv_norm : ‖v‖ = 1 := by simp [v]
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
  refine ⟨isSymm_rankOneMatrix v, posSemidef_rankOneMatrix v, ?_, ?_, ?_, ?_⟩
  · rw [rankOneMatrix_sq, hv_norm]; simp [M]
  · rw [trace_rankOneMatrix, hv_norm]; norm_num
  · rw [norm_rankOneMatrix, hv_norm]; norm_num
  · exact intrinsicDim_rankOneMatrix_of_ne_zero hv_ne

/-- Positive `Fin 2` Rademacher witness: on `(Fin 2)` with uniform probability measure, a single
Rademacher sign `![1, -1]` scaling `rankOneMatrix (EuclideanSpace.single 0 1)` satisfies all
hypotheses of `probReal_norm_rademacher_rankOne_sum_ge_le` and
`integral_norm_rademacher_rankOne_sum_le` with `R = 1`, `B = 1`, exact expected norm `1`, and
strictly positive RHS bounds. -/
theorem rademacher_rankOne_witness_fin_two :
    ∃ (μ : Measure (Fin 2)) (ε : Fin 1 → Fin 2 → ℝ) (v : Fin 1 → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧ iIndepFun ε μ ∧ (∀ i, AEMeasurable (ε i) μ) ∧
        (∀ i ∈ (univ : Finset (Fin 1)), ∀ᵐ ω ∂μ, ε i ω = 1 ∨ ε i ω = -1) ∧
        (∀ i ∈ (univ : Finset (Fin 1)), ∫ ω, ε i ω ∂μ = 0) ∧
        (∀ i ∈ (univ : Finset (Fin 1)), ‖v i‖ ^ 2 ≤ (1 : ℝ)) ∧
        ‖∑ i ∈ (univ : Finset (Fin 1)), rankOneMatrix (v i)‖ ≤ (1 : ℝ) ∧
        (∫ ω, ‖∑ i ∈ (univ : Finset (Fin 1)), ε i ω • rankOneMatrix (v i)‖ ∂μ) = 1 ∧
        (∫ ω, ‖∑ i ∈ (univ : Finset (Fin 1)), ε i ω • rankOneMatrix (v i)‖ ∂μ) ≤
          9 * Real.sqrt (1 * 1 * Real.log (Fintype.card (Fin 2))) +
            8 * 1 * Real.log (Fintype.card (Fin 2)) := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp [μ, Measure.count_univ, ENNReal.inv_mul_cancel]⟩
  have _ : IsProbabilityMeasure μ := hμ_prob
  let ε : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, -1]
  let v : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
  have hε_ind : iIndepFun ε μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨i₀, hi₀⟩
    · simp
    · have hS : S = {i₀} := by
        ext i; simp [Subsingleton.elim i i₀, hi₀]
      subst hS; simp
  have hε_meas : ∀ i, AEMeasurable (ε i) μ := fun _ ↦ (measurable_of_finite _).aemeasurable
  have hε_sign : ∀ i ∈ (univ : Finset (Fin 1)), ∀ᵐ ω ∂μ, ε i ω = 1 ∨ ε i ω = -1 :=
    fun _ _ ↦ Filter.Eventually.of_forall fun ω ↦ by fin_cases ω <;> simp [ε]
  have hε_mean : ∀ i ∈ (univ : Finset (Fin 1)), ∫ ω, ε i ω ∂μ = 0 := fun _ _ ↦ by
    rw [integral_fintype _]
    · simp [μ, Fin.sum_univ_two, ε, Measure.real]
    · exact Integrable.of_finite
  have hv_norm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
  have hv_le : ∀ i ∈ (univ : Finset (Fin 1)), ‖v i‖ ^ 2 ≤ (1 : ℝ) := fun _ _ ↦ by
    simp [v, hv_norm]
  have hsum_le : ‖∑ i ∈ (univ : Finset (Fin 1)), rankOneMatrix (v i)‖ ≤ (1 : ℝ) := by
    simp [v, norm_rankOneMatrix, hv_norm]
  have hint_eq : (∫ ω, ‖∑ i ∈ (univ : Finset (Fin 1)), ε i ω • rankOneMatrix (v i)‖ ∂μ) = 1 := by
    rw [integral_fintype _]
    · simp [μ, Fin.sum_univ_two, ε, v, norm_rankOneMatrix, hv_norm, Measure.real]
      norm_num
    · exact Integrable.of_finite
  exact ⟨μ, ε, v, hμ_prob, hε_ind, hε_meas, hε_sign, hε_mean, hv_le, hsum_le, hint_eq,
    integral_norm_rademacher_rankOne_sum_le le_rfl univ hε_ind hε_meas hε_sign hε_mean
      v zero_le_one zero_lt_one hv_le hsum_le⟩

end Witnesses

end EuclideanSpace
