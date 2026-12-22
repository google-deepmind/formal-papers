module

public import PaperLib.Analysis.Matrix.LiebConcavity
public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import PaperLib.Probability.RandomMatrix.Hermitization
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Real-Matrix Rademacher Noncommutative Khintchine Inequality

This module establishes the real-matrix Rademacher Noncommutative Khintchine inequality via Girko
hermitization (`PaperLib.Matrix.hermitize`) and Lieb's concavity theorem (through the iterated
Lieb bound `Matrix.integral_trace_exp_add_sum_le`):

1. **Scalar and matrix Rademacher MGF bounds**: the hyperbolic cosine bound
   `(exp x + exp (-x)) / 2 ≤ exp (x ^ 2 / 2)` yields the Loewner MGF domination
   `∫ r, exp (r • (θ • B)) ∂rademacherMeasure ≤ exp ((θ ^ 2 / 2) • B ^ 2)` for real symmetric
   matrices `B`, hence `cfc Real.log (∫ r, exp (r • (θ • B)) ∂rademacherMeasure) ≤
   (θ ^ 2 / 2 * ‖B‖ ^ 2) • 1`.
2. **Symmetric trace-exponential and expectation bounds**: iterated Lieb concavity gives
   `∫ σ, (exp (θ • ∑ i, σ i • B i)).trace ≤ card d * exp ((θ ^ 2 / 2) * ∑ i, ‖B i‖ ^ 2)`,
   and optimizing `θ` yields the symmetric `ℓ²` operator-norm expectation bound with factor
   `√(2 * log (2 * card d))`.
3. **Rectangular and square Noncommutative Khintchine inequalities**: applying Girko
   hermitization `PaperLib.Matrix.hermitize` and its exact `ℓ²` operator-norm isometry
   `PaperLib.Matrix.l2_opNorm_hermitize` upgrades the symmetric bound to general rectangular
   `Matrix d₁ d₂ ℝ` and square `Matrix d d ℝ` series (with `√(2 * log (4 * card d))` and the
   constant-`10` bound `10 * √(log (card d)) * √(∑ i, ‖A i‖ ^ 2)` for `2 ≤ card d`), as well as
   explicit finite uniform averages over `σ : ι → Bool`.
4. **Witnesses**: a concrete `Fin 2` non-symmetric matrix series witness and a `d = 1` sharpness
   counterexample showing that the `10 * √(log (card d))` form requires `2 ≤ card d`.

## Main declarations

* `Matrix.exp_add_exp_neg_div_two_le`,
  `Matrix.integral_exp_smul_rademacherMeasure_le`,
  `Matrix.cfc_log_integral_exp_smul_rademacherMeasure_le`,
  `Matrix.cfc_log_integral_exp_smul_rademacherMeasure_le_smul_one`
* `Matrix.rademacher_trace_exp_fintype_sum_le`, `Matrix.rademacher_trace_exp_sum_le`,
  `Matrix.rademacher_symm_l2_opNorm_expectation_fintype_le`,
  `Matrix.rademacher_symm_l2_opNorm_expectation_le`
* `Matrix.rademacher_l2_opNorm_expectation_rect_fintype_le`,
  `Matrix.rademacher_l2_opNorm_expectation_rect_le`,
  `Matrix.rademacher_l2_opNorm_expectation_fintype_le`,
  `Matrix.rademacher_l2_opNorm_expectation_le`,
  `Matrix.rademacher_l2_opNorm_expectation_fintype_le_ten`,
  `Matrix.rademacher_l2_opNorm_expectation_le_ten`
* `Matrix.integral_pi_rademacherMeasure_eq_bool_sum`,
  `Matrix.rademacher_bool_sum_l2_opNorm_le_rect`,
  `Matrix.rademacher_bool_sum_l2_opNorm_le`,
  `Matrix.rademacher_bool_sum_l2_opNorm_le_ten`
* `Matrix.exists_rademacher_khintchine_fin_two_witness`,
  `Matrix.not_rademacher_khintchine_card_one`

## References

* Jop Briët, Davi Castro-Silva, *On the threshold for Szemer\'edi's theorem with random
  differences*, arXiv:2304.03234 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace PaperLib.Matrix ProbabilityTheory Set
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal
open TauCeti.Probability (rademacherMeasure)

namespace Matrix

/-! ### Internal Helpers -/

private lemma isSymm_finsetSum {κ ι : Type*} {s : Finset ι} {f : ι → Matrix κ κ ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => simp [IsSymm]
  | @insert a s' ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self a s')).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma isHermitian_smul_real_local {κ : Type*} {A : Matrix κ κ ℝ}
    (hA : A.IsHermitian) (c : ℝ) : (c • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]

private lemma cfc_real_exp_eq_exp_local {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hA : A.IsHermitian) : cfc Real.exp A = exp A := by
  let _ : NormedAlgebra ℝ (Matrix κ κ ℝ) := Matrix.l2OpNormedAlgebraReal
  exact CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint

private lemma exp_smul_one_local {κ : Type*} [Fintype κ] [DecidableEq κ] (c : ℝ) :
    exp (c • (1 : Matrix κ κ ℝ)) = Real.exp c • (1 : Matrix κ κ ℝ) := by
  have hH : (c • (1 : Matrix κ κ ℝ)).IsHermitian :=
    isHermitian_smul_real_local isHermitian_one c
  rw [← cfc_real_exp_eq_exp_local hH,
    show c • (1 : Matrix κ κ ℝ) = algebraMap ℝ _ c from
      (Algebra.algebraMap_eq_smul_one c).symm,
    cfc_algebraMap, Algebra.algebraMap_eq_smul_one]

private lemma trace_exp_eq_sum_local {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hA : A.IsHermitian) (θ : ℝ) :
    (exp (θ • A)).trace = ∑ i : κ, Real.exp (θ * hA.eigenvalues i) := by
  have hθA : (θ • A).IsHermitian := isHermitian_smul_real_local hA θ
  rw [← cfc_real_exp_eq_exp_local hθA,
    ← cfc_comp_smul θ Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint,
    hA.trace_cfc]
  rfl

private lemma abs_mem_spectrum_le_norm_local {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB : B.IsHermitian) {x : ℝ} (hx : x ∈ spectrum ℝ B) :
    |x| ≤ ‖B‖ := by
  rw [hB.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  rw [hB.l2_opNorm_eq_norm_eigenvalues]
  exact norm_le_pi_norm hB.eigenvalues i

private lemma exp_mul_norm_le_trace_add_trace_local {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] {M : Matrix κ κ ℝ} (hM : M.IsSymm) (θ : ℝ) :
    Real.exp (θ * ‖M‖) ≤ (exp (θ • M)).trace + (exp (θ • (-M))).trace := by
  have hpos {N : Matrix κ κ ℝ} (hN : N.IsSymm) :
      Real.exp (θ * N.lambdaMax) ≤ (exp (θ • N)).trace := by
    have hNH := isHermitian_iff_isSymm.mpr hN
    obtain ⟨i₀, hi₀⟩ := hNH.exists_eigenvalues_eq_lambdaMax
    rw [trace_exp_eq_sum_local hNH θ, ← hi₀]
    exact single_le_sum (f := fun i : κ ↦ Real.exp (θ * hNH.eigenvalues i))
      (fun i _ ↦ (Real.exp_pos _).le) (mem_univ i₀)
  have hnn {N : Matrix κ κ ℝ} (hN : N.IsSymm) : 0 ≤ (exp (θ • N)).trace := by
    rw [trace_exp_eq_sum_local (isHermitian_iff_isSymm.mpr hN) θ]
    exact sum_nonneg fun i _ ↦ (Real.exp_pos _).le
  rw [hM.l2_opNorm_eq_max_lambdaMax]
  rcases le_total M.lambdaMax (-M).lambdaMax with h | h
  · rw [max_eq_right h]
    exact (hpos hM.neg).trans (le_add_of_nonneg_left (hnn hM))
  · rw [max_eq_left h]
    exact (hpos hM).trans (le_add_of_nonneg_right (hnn hM.neg))

private lemma ae_pi_rademacher_sign {ι : Type*} [Fintype ι] :
    ∀ᵐ σ ∂(Measure.pi fun _ : ι ↦ rademacherMeasure), ∀ i : ι, σ i = 1 ∨ σ i = -1 := by
  rw [ae_all_iff]
  intro i
  have hmp := (measurePreserving_eval (fun _ : ι ↦ rademacherMeasure) i).map_eq
  exact TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmp

private lemma integrable_norm_rademacher_sum {d₁ d₂ ι : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₂] [Fintype ι] (A : ι → Matrix d₁ d₂ ℝ) :
    Integrable (fun σ : ι → ℝ ↦ ‖∑ i : ι, σ i • A i‖)
      (Measure.pi fun _ : ι ↦ rademacherMeasure) := by
  have hc : Continuous (fun σ : ι → ℝ ↦ ‖∑ i : ι, σ i • A i‖) := by fun_prop
  refine Integrable.of_bound hc.aestronglyMeasurable (∑ i : ι, ‖A i‖) ?_
  filter_upwards [ae_pi_rademacher_sign (ι := ι)] with σ hσ
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  rcases hσ i with hi | hi <;> simp [hi]

private lemma integrable_exp_mul_norm_rademacher_sum {d₁ d₂ ι : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₂] [Fintype ι] (A : ι → Matrix d₁ d₂ ℝ) (θ : ℝ) :
    Integrable (fun σ : ι → ℝ ↦ Real.exp (θ * ‖∑ i : ι, σ i • A i‖))
      (Measure.pi fun _ : ι ↦ rademacherMeasure) := by
  have hc : Continuous (fun σ : ι → ℝ ↦ Real.exp (θ * ‖∑ i : ι, σ i • A i‖)) := by fun_prop
  refine Integrable.of_bound hc.aestronglyMeasurable (Real.exp (|θ| * ∑ i : ι, ‖A i‖)) ?_
  filter_upwards [ae_pi_rademacher_sign (ι := ι)] with σ hσ
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ?_
  have hnorm : ‖∑ i : ι, σ i • A i‖ ≤ ∑ i : ι, ‖A i‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    rcases hσ i with hi | hi <;> simp [hi]
  calc θ * ‖∑ i : ι, σ i • A i‖
      ≤ |θ * ‖∑ i : ι, σ i • A i‖| := le_abs_self _
    _ = |θ| * ‖∑ i : ι, σ i • A i‖ := by rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
    _ ≤ |θ| * ∑ i : ι, ‖A i‖ := mul_le_mul_of_nonneg_left hnorm (abs_nonneg θ)

/-! ### 1. Scalar Hyperbolic Cosine and Matrix Rademacher MGF Bounds -/

/-- **Scalar hyperbolic cosine quadratic bound**: `(exp x + exp (-x)) / 2 ≤ exp (x ^ 2 / 2)`. -/
theorem exp_add_exp_neg_div_two_le (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  simpa only [Real.cosh_eq] using Real.cosh_le_exp_half_sq x

section MatrixMGF

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Matrix Rademacher MGF bound** in Loewner order: for every symmetric matrix
`B : Matrix d d ℝ` and scalar `θ : ℝ`,
`∫ r, exp (r • (θ • B)) ∂rademacherMeasure ≤ exp ((θ ^ 2 / 2) • B ^ 2)`. -/
theorem integral_exp_smul_rademacherMeasure_le {B : Matrix d d ℝ} (hB : B.IsSymm) (θ : ℝ) :
    ∫ r : ℝ, exp (r • (θ • B)) ∂rademacherMeasure ≤ exp ((θ ^ 2 / 2) • B ^ 2) := by
  have hH : B.IsHermitian := isHermitian_iff_isSymm.mpr hB
  have hsa : IsSelfAdjoint B := hH.isSelfAdjoint
  have hfin := B.finite_real_spectrum
  rw [TauCeti.Probability.integral_rademacherMeasure]
  have hlhs :
      (1 / 2 : ℝ) • exp ((-1 : ℝ) • (θ • B)) + (1 / 2 : ℝ) • exp ((1 : ℝ) • (θ • B)) =
        cfc (fun x : ℝ ↦ (Real.exp (θ * x) + Real.exp (-(θ * x))) / 2) B := by
    have hneg : exp ((-1 : ℝ) • (θ • B)) = cfc (fun x : ℝ ↦ Real.exp (-(θ * x))) B := by
      rw [show (-1 : ℝ) • (θ • B) = (-θ) • B by rw [smul_smul]; simp,
        ← cfc_real_exp_eq_exp_local (isHermitian_smul_real_local hH (-θ)),
        ← cfc_comp_smul (-θ) Real.exp B Real.continuous_exp.continuousOn hsa]
      exact cfc_congr fun x _ ↦ by simp only [smul_eq_mul, neg_mul]
    have hpos : exp ((1 : ℝ) • (θ • B)) = cfc (fun x : ℝ ↦ Real.exp (θ * x)) B := by
      rw [one_smul, ← cfc_real_exp_eq_exp_local (isHermitian_smul_real_local hH θ),
        ← cfc_comp_smul θ Real.exp B Real.continuous_exp.continuousOn hsa]
      exact cfc_congr fun x _ ↦ by simp only [smul_eq_mul]
    rw [hneg, hpos, ← cfc_const_mul (1 / 2 : ℝ) (fun x : ℝ ↦ Real.exp (-(θ * x))) B
        (hfin.continuousOn _),
      ← cfc_const_mul (1 / 2 : ℝ) (fun x : ℝ ↦ Real.exp (θ * x)) B (hfin.continuousOn _),
      ← cfc_add B _ _ (hfin.continuousOn _) (hfin.continuousOn _)]
    exact cfc_congr fun x _ ↦ by ring
  have hrhs : exp ((θ ^ 2 / 2) • B ^ 2) =
      cfc (fun x : ℝ ↦ Real.exp ((θ ^ 2 / 2) * x ^ 2)) B := by
    have hBsq_symm : (B ^ 2).IsSymm := by rw [sq, IsSymm, transpose_mul, hB.eq]
    have hBsq : ((θ ^ 2 / 2) • B ^ 2).IsHermitian :=
      isHermitian_iff_isSymm.mpr (hBsq_symm.smul _)
    rw [← cfc_real_exp_eq_exp_local hBsq,
      show (θ ^ 2 / 2) • B ^ 2 = cfc (fun x : ℝ ↦ (θ ^ 2 / 2) * x ^ 2) B by
        rw [← cfc_pow_id (R := ℝ) B 2 hsa,
          ← cfc_const_mul (θ ^ 2 / 2) (fun x : ℝ ↦ x ^ 2) B (hfin.continuousOn _)],
      ← cfc_comp' Real.exp (fun x : ℝ ↦ (θ ^ 2 / 2) * x ^ 2) B
        Real.continuous_exp.continuousOn (hfin.continuousOn _) hsa]
  rw [hlhs, hrhs]
  refine cfc_mono (fun x _ ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
  exact (exp_add_exp_neg_div_two_le (θ * x)).trans_eq (by ring_nf)

/-- **Log-MGF Loewner bound** for a single symmetric Rademacher term:
`cfc Real.log (∫ r, exp (r • (θ • B)) ∂rademacherMeasure) ≤ (θ ^ 2 / 2) • B ^ 2`. -/
theorem cfc_log_integral_exp_smul_rademacherMeasure_le {B : Matrix d d ℝ} (hB : B.IsSymm)
    (θ : ℝ) :
    cfc Real.log (∫ r : ℝ, exp (r • (θ • B)) ∂rademacherMeasure) ≤ (θ ^ 2 / 2) • B ^ 2 := by
  have hH : B.IsHermitian := isHermitian_iff_isSymm.mpr hB
  have hpd : (∫ r : ℝ, exp (r • (θ • B)) ∂rademacherMeasure).PosDef := by
    rw [TauCeti.Probability.integral_rademacherMeasure]
    have h1 := ((isHermitian_smul_real_local hH (-θ)).posDef_exp).smul
      (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 := ((isHermitian_smul_real_local hH θ).posDef_exp).smul
      (by norm_num : (0 : ℝ) < 1 / 2)
    simpa only [smul_smul, neg_one_mul, one_mul] using h1.add h2
  have hBsq : ((θ ^ 2 / 2) • B ^ 2).IsHermitian :=
    isHermitian_iff_isSymm.mpr ((by rw [sq, IsSymm, transpose_mul, hB.eq] :
      (B ^ 2).IsSymm).smul _)
  exact (cfc_log_le_cfc_log_of_le hpd (integral_exp_smul_rademacherMeasure_le hB θ)).trans_eq
    hBsq.cfc_log_exp

/-- **Uniform scalar-multiple log-MGF bound** for a single symmetric Rademacher term:
`cfc Real.log (∫ r, exp (r • (θ • B)) ∂rademacherMeasure) ≤ (θ ^ 2 / 2 * ‖B‖ ^ 2) • 1`. -/
theorem cfc_log_integral_exp_smul_rademacherMeasure_le_smul_one {B : Matrix d d ℝ}
    (hB : B.IsSymm) (θ : ℝ) :
    cfc Real.log (∫ r : ℝ, exp (r • (θ • B)) ∂rademacherMeasure) ≤
      (θ ^ 2 / 2 * ‖B‖ ^ 2) • (1 : Matrix d d ℝ) := by
  have hH : B.IsHermitian := isHermitian_iff_isSymm.mpr hB
  have hfin := B.finite_real_spectrum
  have hsq_le : B ^ 2 ≤ ‖B‖ ^ 2 • (1 : Matrix d d ℝ) := by
    rw [← cfc_pow_id (R := ℝ) B 2 hH.isSelfAdjoint,
      show ‖B‖ ^ 2 • (1 : Matrix d d ℝ) = cfc (fun _ : ℝ ↦ ‖B‖ ^ 2) B by
        rw [cfc_const (‖B‖ ^ 2) B hH.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]]
    refine cfc_mono (fun x hx ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg x) (abs_mem_spectrum_le_norm_local hH hx) 2
  have hsmul_le : (θ ^ 2 / 2) • B ^ 2 ≤ (θ ^ 2 / 2 * ‖B‖ ^ 2) • (1 : Matrix d d ℝ) := by
    rw [Matrix.le_iff, show (θ ^ 2 / 2 * ‖B‖ ^ 2) • (1 : Matrix d d ℝ) - (θ ^ 2 / 2) • B ^ 2 =
        (θ ^ 2 / 2) • (‖B‖ ^ 2 • (1 : Matrix d d ℝ) - B ^ 2) by
      rw [smul_sub, smul_smul]]
    exact (Matrix.le_iff.mp hsq_le).smul (by positivity)
  exact (cfc_log_integral_exp_smul_rademacherMeasure_le hB θ).trans hsmul_le

end MatrixMGF

/-! ### 2. Symmetric Trace-Exponential and Expectation Bounds -/

section SymmetricSeries

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Symmetric Rademacher trace-exponential bound** for arbitrary finite index types `ι`:
`∫ σ, (exp (θ • ∑ i, σ i • B i)).trace ∂(Measure.pi fun _ ↦ rademacherMeasure) ≤
  card d * exp ((θ ^ 2 / 2) * ∑ i, ‖B i‖ ^ 2)`. -/
theorem rademacher_trace_exp_fintype_sum_le {ι : Type*} [Fintype ι]
    (B : ι → Matrix d d ℝ) (hB : ∀ i, (B i).IsSymm) (θ : ℝ) :
    ∫ σ : ι → ℝ, (exp (θ • ∑ i : ι, σ i • B i)).trace
        ∂(Measure.pi fun _ : ι ↦ rademacherMeasure) ≤
      (Fintype.card d : ℝ) * Real.exp ((θ ^ 2 / 2) * ∑ i : ι, ‖B i‖ ^ 2) := by
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ rademacherMeasure
  let Z : ι → (ι → ℝ) → Matrix d d ℝ := fun i σ ↦ σ i • (θ • B i)
  have hZ_ind : iIndepFun Z μ :=
    (iIndepFun_pi (μ := fun _ : ι ↦ rademacherMeasure) (X := fun _ (r : ℝ) ↦ r)
      (fun _ ↦ aemeasurable_id)).comp (fun i (r : ℝ) ↦ r • (θ • B i))
      (fun i ↦ measurable_id.smul_const (θ • B i))
  have hZ_meas : ∀ i, AEMeasurable (Z i) μ := fun i ↦
    ((measurable_id.smul_const (θ • B i)).comp (measurable_pi_apply i)).aemeasurable
  have hZ_symm : ∀ i ∈ (Finset.univ : Finset ι), ∀ᵐ σ ∂μ, (Z i σ).IsSymm := fun i _ ↦
    Filter.Eventually.of_forall fun σ ↦ ((hB i).smul θ).smul (σ i)
  have hZ_bdd : ∀ i ∈ (Finset.univ : Finset ι), ∀ᵐ σ ∂μ,
      ‖Z i σ‖ ≤ |θ| * ∑ j : ι, ‖B j‖ := fun i _ ↦ by
    have hmp := (measurePreserving_eval (fun _ : ι ↦ rademacherMeasure) i).map_eq
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmp]
      with σ hσ
    have habs : |σ i| = 1 := by rcases hσ with h | h <;> simp [h]
    calc ‖Z i σ‖ = |σ i| * (|θ| * ‖B i‖) := by
          simp only [Z, norm_smul, Real.norm_eq_abs]
      _ = |θ| * ‖B i‖ := by rw [habs, one_mul]
      _ ≤ |θ| * ∑ j : ι, ‖B j‖ :=
          mul_le_mul_of_nonneg_left (single_le_sum (fun j _ ↦ norm_nonneg _) (mem_univ i))
            (abs_nonneg θ)
  have hmaster := integral_trace_exp_add_sum_le hZ_ind hZ_meas hZ_symm hZ_bdd (H := 0) isSymm_zero
  simp only [zero_add] at hmaster
  have hsum_eq (σ : ι → ℝ) : ∑ i : ι, Z i σ = θ • ∑ i : ι, σ i • B i := by
    rw [smul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp only [Z]
    rw [smul_comm]
  have hterm (i : ι) :
      cfc Real.log (∫ σ : ι → ℝ, exp (Z i σ) ∂μ) ≤
        (θ ^ 2 / 2 * ‖B i‖ ^ 2) • (1 : Matrix d d ℝ) := by
    have hmp := measurePreserving_eval (fun _ : ι ↦ rademacherMeasure) i
    have hint : ∫ σ : ι → ℝ, exp (Z i σ) ∂μ = ∫ r : ℝ, exp (r • (θ • B i)) ∂rademacherMeasure := by
      have hc : Continuous fun r : ℝ ↦ exp (r • (θ • B i)) := by
        let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
        let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
        exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
      change ∫ σ : ι → ℝ, (fun r : ℝ ↦ exp (r • (θ • B i))) (σ i) ∂μ = _
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hc.aestronglyMeasurable]
    rw [hint]
    exact cfc_log_integral_exp_smul_rademacherMeasure_le_smul_one (hB i) θ
  have hsum_log :
      ∑ i : ι, cfc Real.log (∫ σ : ι → ℝ, exp (Z i σ) ∂μ) ≤
        ((θ ^ 2 / 2) * ∑ i : ι, ‖B i‖ ^ 2) • (1 : Matrix d d ℝ) := by
    calc ∑ i : ι, cfc Real.log (∫ σ : ι → ℝ, exp (Z i σ) ∂μ)
        ≤ ∑ i : ι, (θ ^ 2 / 2 * ‖B i‖ ^ 2) • (1 : Matrix d d ℝ) :=
          sum_le_sum fun i _ ↦ hterm i
      _ = ((θ ^ 2 / 2) * ∑ i : ι, ‖B i‖ ^ 2) • (1 : Matrix d d ℝ) := by
          rw [← sum_smul, ← mul_sum]
  have hsum_symm : (∑ i : ι, cfc Real.log (∫ σ : ι → ℝ, exp (Z i σ) ∂μ)).IsSymm :=
    isSymm_finsetSum fun _ _ ↦
      isHermitian_iff_isSymm.mp (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))
  have hrhs_trace :
      (exp (((θ ^ 2 / 2) * ∑ i : ι, ‖B i‖ ^ 2) • (1 : Matrix d d ℝ))).trace =
        (Fintype.card d : ℝ) * Real.exp ((θ ^ 2 / 2) * ∑ i : ι, ‖B i‖ ^ 2) := by
    rw [exp_smul_one_local, trace_smul, trace_one, smul_eq_mul, mul_comm]
  simp_rw [hsum_eq] at hmaster
  exact hmaster.trans ((trace_exp_le_of_le_real hsum_symm hsum_log).trans_eq hrhs_trace)

/-- **Symmetric Rademacher trace-exponential bound** for `Fin n`-indexed sums:
`∫ σ, (exp (θ • ∑ i, σ i • B i)).trace ∂(Measure.pi fun _ : Fin n ↦ rademacherMeasure) ≤
  card d * exp ((θ ^ 2 / 2) * ∑ i, ‖B i‖ ^ 2)`. -/
theorem rademacher_trace_exp_sum_le {n : ℕ} (B : Fin n → Matrix d d ℝ)
    (hB : ∀ i, (B i).IsSymm) (θ : ℝ) :
    ∫ σ : Fin n → ℝ, (exp (θ • ∑ i : Fin n, σ i • B i)).trace
        ∂(Measure.pi fun _ : Fin n ↦ rademacherMeasure) ≤
      (Fintype.card d : ℝ) * Real.exp ((θ ^ 2 / 2) * ∑ i : Fin n, ‖B i‖ ^ 2) :=
  rademacher_trace_exp_fintype_sum_le B hB θ

private lemma expectation_norm_le_of_trace_exp {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] [Fintype ι] (B : ι → Matrix κ κ ℝ) (hB : ∀ i, (B i).IsSymm) :
    ∫ σ : ι → ℝ, ‖∑ i : ι, σ i • B i‖ ∂(Measure.pi fun _ : ι ↦ rademacherMeasure) ≤
      Real.sqrt (2 * Real.log (2 * (Fintype.card κ : ℝ))) *
        Real.sqrt (∑ i : ι, ‖B i‖ ^ 2) := by
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ rademacherMeasure
  let σ₂ : ℝ := ∑ i : ι, ‖B i‖ ^ 2
  by_cases hσ₂ : σ₂ = 0
  · have hBi : ∀ i : ι, B i = 0 := fun i ↦ by
      have h0 : ‖B i‖ ^ 2 = 0 :=
        (sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖B j‖).mp hσ₂ i (mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    simp [hBi]
  · have hσ₂_pos : 0 < σ₂ := lt_of_le_of_ne (sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hσ₂)
    set M : ℝ := 2 * (Fintype.card κ : ℝ)
    have hM2 : (2 : ℝ) ≤ M := by
      have hk : (1 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos (α := κ)
      dsimp [M]; linarith
    have hlog_pos : 0 < Real.log M :=
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le (Real.log_le_log (by norm_num) hM2)
    set s : ℝ := Real.sqrt σ₂
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hσ₂_pos
    set θ : ℝ := Real.sqrt (2 * Real.log M) / s
    have hθ_pos : 0 < θ := div_pos (Real.sqrt_pos.mpr (by positivity)) hs_pos
    set E : ℝ := ∫ σ : ι → ℝ, ‖∑ i : ι, σ i • B i‖ ∂μ
    have hjensen : Real.exp (θ * E) ≤
        ∫ σ : ι → ℝ, Real.exp (θ * ‖∑ i : ι, σ i • B i‖) ∂μ := by
      have hconv := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
        ((integrable_norm_rademacher_sum B).const_mul θ)
        (integrable_exp_mul_norm_rademacher_sum B θ)
      simpa only [integral_const_mul, Function.comp_def] using hconv
    have hpt (σ : ι → ℝ) :
        Real.exp (θ * ‖∑ i : ι, σ i • B i‖) ≤
          (exp (θ • ∑ i : ι, σ i • B i)).trace +
            (exp (θ • ∑ i : ι, σ i • (-B i))).trace := by
      have hS := exp_mul_norm_le_trace_add_trace_local (M := ∑ i : ι, σ i • B i)
        (isSymm_finsetSum (s := Finset.univ) fun i _ ↦ (hB i).smul (σ i)) θ
      rwa [show -(∑ i : ι, σ i • B i) = ∑ i : ι, σ i • (-B i) by
        simp only [← sum_neg_distrib, smul_neg]] at hS
    have hint_tr (C : ι → Matrix κ κ ℝ) (hC : ∀ i, (C i).IsSymm) :
        Integrable (fun σ : ι → ℝ ↦ (exp (θ • ∑ i : ι, σ i • C i)).trace) μ := by
      have hc : Continuous (fun σ : ι → ℝ ↦ (exp (θ • ∑ i : ι, σ i • C i)).trace) := by
        let _ : NormedAlgebra ℝ (Matrix κ κ ℝ) := Matrix.l2OpNormedAlgebraReal
        let +nondep : NormedAlgebra ℚ (Matrix κ κ ℝ) := .restrictScalars ℚ ℝ (Matrix κ κ ℝ)
        have htr : Continuous (Matrix.trace : Matrix κ κ ℝ → ℝ) := by
          change Continuous fun N : Matrix κ κ ℝ ↦ ∑ i : κ, N i i; fun_prop
        exact htr.comp (NormedSpace.exp_continuous.comp (by fun_prop))
      refine Integrable.of_bound hc.aestronglyMeasurable
        ((Fintype.card κ : ℝ) * Real.exp (θ * ∑ i : ι, ‖C i‖)) ?_
      filter_upwards [ae_pi_rademacher_sign (ι := ι)] with σ hσ
      have hM_symm : (θ • ∑ i : ι, σ i • C i).IsSymm :=
        (isSymm_finsetSum fun i _ ↦ (hC i).smul (σ i)).smul θ
      have hM_herm := isHermitian_iff_isSymm.mpr hM_symm
      have hM_norm : ‖θ • ∑ i : ι, σ i • C i‖ ≤ θ * ∑ i : ι, ‖C i‖ := by
        rw [norm_smul, Real.norm_of_nonneg hθ_pos.le]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_))
          hθ_pos.le
        rw [norm_smul, Real.norm_eq_abs]
        rcases hσ i with hi | hi <;> simp [hi]
      have htr_norm := norm_trace_le_card_mul_l2_opNorm (exp (θ • ∑ i : ι, σ i • C i))
      have hexp_norm : ‖exp (θ • ∑ i : ι, σ i • C i)‖ ≤ Real.exp (θ * ∑ i : ι, ‖C i‖) := by
        let _ : NormedAlgebra ℝ (Matrix κ κ ℝ) := Matrix.l2OpNormedAlgebraReal
        rw [← cfc_real_exp_eq_exp_local hM_herm]
        refine norm_cfc_le (Real.exp_pos _).le fun x hx ↦ ?_
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr ((le_abs_self x).trans
          ((abs_mem_spectrum_le_norm_local hM_herm hx).trans hM_norm))
      exact htr_norm.trans (mul_le_mul_of_nonneg_left hexp_norm (Nat.cast_nonneg _))
    have htr1 := rademacher_trace_exp_fintype_sum_le B hB θ
    have htr2 : ∫ σ : ι → ℝ, (exp (θ • ∑ i : ι, σ i • (-B i))).trace ∂μ ≤
        (Fintype.card κ : ℝ) * Real.exp ((θ ^ 2 / 2) * σ₂) := by
      simpa only [norm_neg, σ₂] using
        rademacher_trace_exp_fintype_sum_le (fun i ↦ -B i) (fun i ↦ (hB i).neg) θ
    have hmono : ∫ σ : ι → ℝ, Real.exp (θ * ‖∑ i : ι, σ i • B i‖) ∂μ ≤
        M * Real.exp ((θ ^ 2 / 2) * σ₂) := by
      have hadd : ∫ σ : ι → ℝ, Real.exp (θ * ‖∑ i : ι, σ i • B i‖) ∂μ ≤
          ∫ σ : ι → ℝ, ((exp (θ • ∑ i : ι, σ i • B i)).trace +
            (exp (θ • ∑ i : ι, σ i • (-B i))).trace) ∂μ :=
        integral_mono (integrable_exp_mul_norm_rademacher_sum B θ)
          ((hint_tr B hB).add (hint_tr (fun i ↦ -B i) fun i ↦ (hB i).neg)) hpt
      rw [integral_add (hint_tr B hB) (hint_tr (fun i ↦ -B i) fun i ↦ (hB i).neg)] at hadd
      exact hadd.trans (by dsimp [M]; linarith)
    have hθ_sq : (θ ^ 2 / 2) * σ₂ = Real.log M := by
      dsimp [θ]
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hσ₂_pos.le]
      field_simp [hσ₂_pos.ne']
    have hbound : Real.exp (θ * E) ≤ Real.exp (2 * Real.log M) := by
      refine (hjensen.trans hmono).trans_eq ?_
      rw [hθ_sq, Real.exp_log (by linarith), two_mul, Real.exp_add, Real.exp_log (by linarith)]
    have hθE : θ * E ≤ 2 * Real.log M := Real.exp_le_exp.mp hbound
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.log M) := Real.sqrt_pos.mpr (by positivity)
    calc E ≤ (2 * Real.log M) / θ := (le_div_iff₀' hθ_pos).mpr hθE
      _ = Real.sqrt (2 * Real.log M) * s := by
          dsimp [θ]
          rw [div_div_eq_mul_div, div_eq_iff hsqrt_pos.ne']
          calc (2 * Real.log M) * s
              = (Real.sqrt (2 * Real.log M) * Real.sqrt (2 * Real.log M)) * s := by
                  rw [Real.mul_self_sqrt (by positivity)]
            _ = Real.sqrt (2 * Real.log M) * s * Real.sqrt (2 * Real.log M) := by ring

/-- **Symmetric Rademacher Noncommutative Khintchine inequality** for arbitrary finite index
types `ι`:
`∫ σ, ‖∑ i, σ i • B i‖ ∂(Measure.pi fun _ ↦ rademacherMeasure) ≤
  √(2 * log (2 * card d)) * √(∑ i, ‖B i‖ ^ 2)`. -/
theorem rademacher_symm_l2_opNorm_expectation_fintype_le [Nonempty d] {ι : Type*} [Fintype ι]
    (B : ι → Matrix d d ℝ) (hB : ∀ i, (B i).IsSymm) :
    ∫ σ : ι → ℝ, ‖∑ i : ι, σ i • B i‖ ∂(Measure.pi fun _ : ι ↦ rademacherMeasure) ≤
      Real.sqrt (2 * Real.log (2 * (Fintype.card d : ℝ))) * Real.sqrt (∑ i : ι, ‖B i‖ ^ 2) :=
  expectation_norm_le_of_trace_exp B hB

/-- **Symmetric Rademacher Noncommutative Khintchine inequality** for `Fin n`-indexed sums. -/
theorem rademacher_symm_l2_opNorm_expectation_le [Nonempty d] {n : ℕ}
    (B : Fin n → Matrix d d ℝ) (hB : ∀ i, (B i).IsSymm) :
    ∫ σ : Fin n → ℝ, ‖∑ i : Fin n, σ i • B i‖ ∂(Measure.pi fun _ : Fin n ↦ rademacherMeasure) ≤
      Real.sqrt (2 * Real.log (2 * (Fintype.card d : ℝ))) *
        Real.sqrt (∑ i : Fin n, ‖B i‖ ^ 2) :=
  rademacher_symm_l2_opNorm_expectation_fintype_le B hB

end SymmetricSeries

/-! ### 3. General Rectangular and Square Noncommutative Khintchine Inequalities -/

section GeneralKhintchine

private lemma hermitize_finset_rademacher_sum {d₁ d₂ ι : Type*} [Fintype ι]
    (σ : ι → ℝ) (A : ι → Matrix d₁ d₂ ℝ) :
    hermitize (∑ i : ι, σ i • A i) = ∑ i : ι, σ i • hermitize (A i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, hermitize_add, hermitize_real_smul, ih, sum_insert ha]

/-- **Rectangular real-matrix Rademacher Noncommutative Khintchine inequality** for arbitrary
finite index types `ι`, via Girko hermitization `PaperLib.Matrix.hermitize`:
`∫ σ, ‖∑ i, σ i • A i‖ ≤ √(2 * log (2 * (card d₁ + card d₂))) * √(∑ i, ‖A i‖ ^ 2)`. -/
theorem rademacher_l2_opNorm_expectation_rect_fintype_le {d₁ d₂ ι : Type*} [Fintype d₁]
    [Fintype d₂] [DecidableEq d₂] [Nonempty (d₁ ⊕ d₂)] [Fintype ι]
    (A : ι → Matrix d₁ d₂ ℝ) :
    ∫ σ : ι → ℝ, ‖∑ i : ι, σ i • A i‖ ∂(Measure.pi fun _ : ι ↦ rademacherMeasure) ≤
      Real.sqrt (2 * Real.log (2 * (Fintype.card d₁ + Fintype.card d₂ : ℝ))) *
        Real.sqrt (∑ i : ι, ‖A i‖ ^ 2) := by
  classical
  let H : ι → Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ := fun i ↦ hermitize (A i)
  have hH : ∀ i, (H i).IsSymm := fun i ↦
    isHermitian_iff_isSymm.mp (isHermitian_hermitize (A i))
  have hnorm (σ : ι → ℝ) : ‖∑ i : ι, σ i • A i‖ = ‖∑ i : ι, σ i • H i‖ := by
    rw [← l2_opNorm_hermitize, hermitize_finset_rademacher_sum]
  have hH_norm (i : ι) : ‖H i‖ = ‖A i‖ := l2_opNorm_hermitize (A i)
  simp_rw [hnorm]
  simpa only [H, hH_norm, Fintype.card_sum, Nat.cast_add] using
    rademacher_symm_l2_opNorm_expectation_fintype_le H hH

/-- **Rectangular real-matrix Rademacher Noncommutative Khintchine inequality** for `Fin n`-indexed
sums. -/
theorem rademacher_l2_opNorm_expectation_rect_le {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₂] [Nonempty (d₁ ⊕ d₂)] {n : ℕ}
    (A : Fin n → Matrix d₁ d₂ ℝ) :
    ∫ σ : Fin n → ℝ, ‖∑ i : Fin n, σ i • A i‖
        ∂(Measure.pi fun _ : Fin n ↦ rademacherMeasure) ≤
      Real.sqrt (2 * Real.log (2 * (Fintype.card d₁ + Fintype.card d₂ : ℝ))) *
        Real.sqrt (∑ i : Fin n, ‖A i‖ ^ 2) :=
  rademacher_l2_opNorm_expectation_rect_fintype_le A

/-- **Square real-matrix Rademacher Noncommutative Khintchine inequality** for arbitrary finite
index types `ι`:
`∫ σ, ‖∑ i, σ i • A i‖ ≤ √(2 * log (4 * card d)) * √(∑ i, ‖A i‖ ^ 2)`. -/
theorem rademacher_l2_opNorm_expectation_fintype_le {d ι : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] [Fintype ι] (A : ι → Matrix d d ℝ) :
    ∫ σ : ι → ℝ, ‖∑ i : ι, σ i • A i‖ ∂(Measure.pi fun _ : ι ↦ rademacherMeasure) ≤
      Real.sqrt (2 * Real.log (4 * (Fintype.card d : ℝ))) * Real.sqrt (∑ i : ι, ‖A i‖ ^ 2) := by
  have hcard : (2 : ℝ) * ((Fintype.card d : ℝ) + (Fintype.card d : ℝ)) =
      4 * (Fintype.card d : ℝ) := by ring
  simpa only [hcard] using rademacher_l2_opNorm_expectation_rect_fintype_le A

/-- **Square real-matrix Rademacher Noncommutative Khintchine inequality** for `Fin n`-indexed
sums:
`∫ σ, ‖∑ i, σ i • A i‖ ∂(Measure.pi fun _ : Fin n ↦ rademacherMeasure) ≤
  √(2 * log (4 * card d)) * √(∑ i, ‖A i‖ ^ 2)`. -/
theorem rademacher_l2_opNorm_expectation_le {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {n : ℕ} (A : Fin n → Matrix d d ℝ) :
    ∫ σ : Fin n → ℝ, ‖∑ i : Fin n, σ i • A i‖
        ∂(Measure.pi fun _ : Fin n ↦ rademacherMeasure) ≤
      Real.sqrt (2 * Real.log (4 * (Fintype.card d : ℝ))) *
        Real.sqrt (∑ i : Fin n, ‖A i‖ ^ 2) :=
  rademacher_l2_opNorm_expectation_fintype_le A

private lemma sqrt_two_mul_log_four_mul_le_ten {N : ℝ} (hN : 2 ≤ N) :
    Real.sqrt (2 * Real.log (4 * N)) ≤ 10 * Real.sqrt (Real.log N) := by
  have hN0 : 0 < N := by linarith
  have hlog_pos : 0 < Real.log N :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le (Real.log_le_log (by norm_num) hN)
  have h4N : 4 * N ≤ N ^ 3 := by
    have h2 : 0 ≤ N - 2 := sub_nonneg.mpr hN
    have hprod : 0 ≤ N * (N - 2) * (N + 2) := by positivity
    linarith
  have hlog_le : Real.log (4 * N) ≤ 3 * Real.log N := by
    calc Real.log (4 * N) ≤ Real.log (N ^ 3) := Real.log_le_log (by positivity) h4N
      _ = 3 * Real.log N := by rw [Real.log_pow]; norm_num
  have hsq_le : 2 * Real.log (4 * N) ≤ 10 ^ 2 * Real.log N := by linarith
  calc Real.sqrt (2 * Real.log (4 * N))
      ≤ Real.sqrt (10 ^ 2 * Real.log N) := Real.sqrt_le_sqrt hsq_le
    _ = 10 * Real.sqrt (Real.log N) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- **Constant-`10` Rademacher Noncommutative Khintchine inequality** for `2 ≤ card d` and any
finite index type `ι`:
`∫ σ, ‖∑ i, σ i • A i‖ ≤ 10 * √(log (card d)) * √(∑ i, ‖A i‖ ^ 2)`. -/
theorem rademacher_l2_opNorm_expectation_fintype_le_ten {d ι : Type*} [Fintype d] [DecidableEq d]
    (hd : 2 ≤ Fintype.card d) [Fintype ι] (A : ι → Matrix d d ℝ) :
    ∫ σ : ι → ℝ, ‖∑ i : ι, σ i • A i‖ ∂(Measure.pi fun _ : ι ↦ rademacherMeasure) ≤
      10 * Real.sqrt (Real.log (Fintype.card d : ℝ)) * Real.sqrt (∑ i : ι, ‖A i‖ ^ 2) := by
  have _ : Nonempty d := Fintype.card_pos_iff.mp (by omega)
  have hN : (2 : ℝ) ≤ (Fintype.card d : ℝ) := by exact_mod_cast hd
  exact (rademacher_l2_opNorm_expectation_fintype_le A).trans
    (mul_le_mul_of_nonneg_right (sqrt_two_mul_log_four_mul_le_ten hN) (Real.sqrt_nonneg _))

/-- **Constant-`10` Rademacher Noncommutative Khintchine inequality** for `2 ≤ card d` and
`Fin n`-indexed sums. -/
theorem rademacher_l2_opNorm_expectation_le_ten {d : Type*} [Fintype d] [DecidableEq d]
    (hd : 2 ≤ Fintype.card d) {n : ℕ} (A : Fin n → Matrix d d ℝ) :
    ∫ σ : Fin n → ℝ, ‖∑ i : Fin n, σ i • A i‖
        ∂(Measure.pi fun _ : Fin n ↦ rademacherMeasure) ≤
      10 * Real.sqrt (Real.log (Fintype.card d : ℝ)) * Real.sqrt (∑ i : Fin n, ‖A i‖ ^ 2) :=
  rademacher_l2_opNorm_expectation_fintype_le_ten hd A

end GeneralKhintchine

/-! ### 4. Finite Uniform Sign-Average Formulations -/

section UniformSignAverage

private def radSign (b : Bool) : ℝ := if b then 1 else -1

private def fairCoin : Measure Bool :=
  (2⁻¹ : ℝ≥0) • Measure.dirac true + (2⁻¹ : ℝ≥0) • Measure.dirac false

private instance instIsProbabilityMeasureFairCoin : IsProbabilityMeasure fairCoin := ⟨by
  simp only [fairCoin, add_apply, smul_apply, MeasurableSet.univ, Measure.dirac_apply',
    Set.mem_univ, Set.indicator_of_mem, Pi.one_apply]
  simpa [← ENNReal.coe_add] using ENNReal.inv_two_add_inv_two⟩

private lemma fairCoin_map_radSign : fairCoin.map radSign = rademacherMeasure := by
  have hm : Measurable radSign := .of_discrete
  rw [fairCoin, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm, Measure.map_dirac' hm,
    TauCeti.Probability.rademacherMeasure_eq, radSign, radSign]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [add_comm]
  congr 2 <;> ext <;> norm_num

/-- Finite integral over the `ι`-fold product of `rademacherMeasure` equals the uniform average
over all sign assignments `σ : ι → Bool`. -/
theorem integral_pi_rademacherMeasure_eq_bool_sum {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : (ι → ℝ) → E}
    (hf : AEStronglyMeasurable f (Measure.pi fun _ : ι ↦ rademacherMeasure)) :
    ∫ σ : ι → ℝ, f σ ∂(Measure.pi fun _ : ι ↦ rademacherMeasure) =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ •
        ∑ σ : ι → Bool, f (fun i ↦ if σ i then (1 : ℝ) else -1) := by
  let μB : Measure (ι → Bool) := Measure.pi fun _ : ι ↦ fairCoin
  have hmp : MeasurePreserving (fun (ε : ι → Bool) (i : ι) ↦ radSign (ε i))
      μB (Measure.pi fun _ : ι ↦ rademacherMeasure) :=
    measurePreserving_pi _ _ fun _ ↦ ⟨.of_discrete, fairCoin_map_radSign⟩
  have hsing (ε : ι → Bool) : μB.real {ε} = ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
    have hfc (b : Bool) : fairCoin {b} = (2⁻¹ : ℝ≥0∞) := by
      cases b <;> simp [fairCoin, ENNReal.coe_inv]
    rw [measureReal_def,
      show ({ε} : Set (ι → Bool)) = Set.univ.pi fun i : ι ↦ {ε i} by
        ext η; simp [funext_iff],
      Measure.pi_pi]
    simp [hfc]
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hf),
    integral_fintype Integrable.of_finite]
  simp_rw [hsing, ← smul_sum, radSign]

/-- Equivalence transfer equating the `ι`-indexed `Measure.pi rademacherMeasure` integral with
the `Fin (Fintype.card ι)`-indexed product integral along `Fintype.equivFin ι`. -/
theorem integral_pi_rademacherMeasure_equiv {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (ι → ℝ) → E) :
    ∫ σ : ι → ℝ, f σ ∂(Measure.pi fun _ : ι ↦ rademacherMeasure) =
      ∫ τ : Fin (Fintype.card ι) → ℝ, f (fun i ↦ τ (Fintype.equivFin ι i))
        ∂(Measure.pi fun _ : Fin (Fintype.card ι) ↦ rademacherMeasure) := by
  let e := Fintype.equivFin ι
  have hmp := measurePreserving_piCongrLeft (fun _ : ι ↦ rademacherMeasure) e.symm
  rw [← hmp.integral_comp' f]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ congrArg f ?_)
  ext i
  simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

/-- **Finite uniform sign-average Rademacher Khintchine inequality** for rectangular real
matrices `A : ι → Matrix d₁ d₂ ℝ`:
`((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, ‖∑ i, (if σ i then 1 else -1) • A i‖ ≤
  √(2 * log (2 * (card d₁ + card d₂))) * √(∑ i, ‖A i‖ ^ 2)`. -/
theorem rademacher_bool_sum_l2_opNorm_le_rect {d₁ d₂ ι : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₂] [Nonempty (d₁ ⊕ d₂)] [Fintype ι] [DecidableEq ι]
    (A : ι → Matrix d₁ d₂ ℝ) :
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ σ : ι → Bool, ‖∑ i : ι, (if σ i then (1 : ℝ) else -1) • A i‖ ≤
      Real.sqrt (2 * Real.log (2 * (Fintype.card d₁ + Fintype.card d₂ : ℝ))) *
        Real.sqrt (∑ i : ι, ‖A i‖ ^ 2) := by
  let e := Fintype.equivFin ι
  let A' : Fin (Fintype.card ι) → Matrix d₁ d₂ ℝ := fun k ↦ A (e.symm k)
  have heq :
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ σ : ι → Bool, ‖∑ i : ι, (if σ i then (1 : ℝ) else -1) • A i‖ =
        ∫ τ : Fin (Fintype.card ι) → ℝ, ‖∑ k : Fin (Fintype.card ι), τ k • A' k‖
          ∂(Measure.pi fun _ : Fin (Fintype.card ι) ↦ rademacherMeasure) := by
    have hc : Continuous (fun σ : ι → ℝ ↦ ‖∑ i : ι, σ i • A i‖) := by fun_prop
    rw [← smul_eq_mul, ← integral_pi_rademacherMeasure_eq_bool_sum hc.aestronglyMeasurable,
      integral_pi_rademacherMeasure_equiv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ congrArg norm ?_)
    simpa [A'] using Equiv.sum_comp e fun k ↦ τ k • A' k
  rw [heq]
  simpa only [A', Equiv.sum_comp e.symm (fun i ↦ ‖A i‖ ^ 2)] using
    rademacher_l2_opNorm_expectation_rect_le A'

/-- **Finite uniform sign-average Rademacher Khintchine inequality** for square real matrices:
`((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, ‖∑ i, (if σ i then 1 else -1) • A i‖ ≤
  √(2 * log (4 * card d)) * √(∑ i, ‖A i‖ ^ 2)`. -/
theorem rademacher_bool_sum_l2_opNorm_le {d ι : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    [Fintype ι] [DecidableEq ι] (A : ι → Matrix d d ℝ) :
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ σ : ι → Bool, ‖∑ i : ι, (if σ i then (1 : ℝ) else -1) • A i‖ ≤
      Real.sqrt (2 * Real.log (4 * (Fintype.card d : ℝ))) * Real.sqrt (∑ i : ι, ‖A i‖ ^ 2) := by
  have hcard : (2 : ℝ) * ((Fintype.card d : ℝ) + (Fintype.card d : ℝ)) =
      4 * (Fintype.card d : ℝ) := by ring
  simpa only [hcard] using rademacher_bool_sum_l2_opNorm_le_rect A

/-- **Finite uniform sign-average constant-`10` Rademacher Khintchine inequality** for square real
matrices with `2 ≤ card d`. -/
theorem rademacher_bool_sum_l2_opNorm_le_ten {d ι : Type*} [Fintype d] [DecidableEq d]
    (hd : 2 ≤ Fintype.card d) [Fintype ι] [DecidableEq ι] (A : ι → Matrix d d ℝ) :
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ σ : ι → Bool, ‖∑ i : ι, (if σ i then (1 : ℝ) else -1) • A i‖ ≤
      10 * Real.sqrt (Real.log (Fintype.card d : ℝ)) * Real.sqrt (∑ i : ι, ‖A i‖ ^ 2) := by
  have _ : Nonempty d := Fintype.card_pos_iff.mp (by omega)
  have hN : (2 : ℝ) ≤ (Fintype.card d : ℝ) := by exact_mod_cast hd
  exact (rademacher_bool_sum_l2_opNorm_le A).trans
    (mul_le_mul_of_nonneg_right (sqrt_two_mul_log_four_mul_le_ten hN) (Real.sqrt_nonneg _))

end UniformSignAverage

/-! ### 5. Concrete `Fin 2` Witness and `d = 1` Sharpness Counterexample -/

section Witnesses

private lemma l2_opNorm_firstRow_fin2 (a b : ℝ) :
    ‖Matrix.of (fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then a else b) else 0)‖ =
      Real.sqrt (a ^ 2 + b ^ 2) := by
  set M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of (fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then a else b) else 0)
  have hMMH : M * Mᴴ = diagonal ![a ^ 2 + b ^ 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, pow_two]
  have hnorm_sq : ‖M‖ ^ 2 = a ^ 2 + b ^ 2 := by
    have h1 : ‖M * Mᴴ‖ = ‖M‖ ^ 2 := by
      simpa only [conjTranspose_conjTranspose, l2_opNorm_conjTranspose, sq] using
        l2_opNorm_conjTranspose_mul_self Mᴴ
    rw [← h1, hMMH, l2_opNorm_diagonal]
    have hnn : 0 ≤ a ^ 2 + b ^ 2 := by positivity
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ ?_) ?_
    · fin_cases i
      · simp [Real.norm_of_nonneg hnn]
      · simp [hnn]
    · have hle := norm_le_pi_norm (![a ^ 2 + b ^ 2, 0] : Fin 2 → ℝ) 0
      simpa only [Matrix.cons_val_zero, Real.norm_of_nonneg hnn] using hle
  have hsqrt := congrArg Real.sqrt hnorm_sq
  rwa [Real.sqrt_sq (norm_nonneg M)] at hsqrt

/-- **Concrete `Fin 2` non-vacuity witness**: for the two `2 × 2` real rank-one basis matrices
`A 0 = e₀₀` and `A 1 = e₀₁` (with `A 1` non-symmetric), every sign combination has operator norm
`√2`, the Rademacher expectation equals `√2`, and both the `√(2 * log 8)` and constant-`10`
Khintchine upper bounds hold strictly. -/
theorem exists_rademacher_khintchine_fin_two_witness :
    ∃ A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      ¬ (A 1).IsSymm ∧ (∑ i : Fin 2, ‖A i‖ ^ 2 = 2) ∧
        ∫ σ : Fin 2 → ℝ, ‖∑ i : Fin 2, σ i • A i‖
            ∂(Measure.pi fun _ : Fin 2 ↦ rademacherMeasure) = Real.sqrt 2 ∧
        ∫ σ : Fin 2 → ℝ, ‖∑ i : Fin 2, σ i • A i‖
            ∂(Measure.pi fun _ : Fin 2 ↦ rademacherMeasure) <
          Real.sqrt (2 * Real.log (4 * (Fintype.card (Fin 2) : ℝ))) *
            Real.sqrt (∑ i : Fin 2, ‖A i‖ ^ 2) ∧
        ∫ σ : Fin 2 → ℝ, ‖∑ i : Fin 2, σ i • A i‖
            ∂(Measure.pi fun _ : Fin 2 ↦ rademacherMeasure) <
          10 * Real.sqrt (Real.log (Fintype.card (Fin 2) : ℝ)) *
            Real.sqrt (∑ i : Fin 2, ‖A i‖ ^ 2) := by
  let A0 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of (fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then (1 : ℝ) else 0) else 0)
  let A1 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of (fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then (0 : ℝ) else 1) else 0)
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![A0, A1]
  have hns : ¬ (A 1).IsSymm := fun h ↦ by
    have h01 := congr_fun₂ h 0 1
    simp [A, A1] at h01
  have hA0_norm : ‖A 0‖ = 1 := by
    simpa [A, A0] using l2_opNorm_firstRow_fin2 1 0
  have hA1_norm : ‖A 1‖ = 1 := by
    simpa [A, A1] using l2_opNorm_firstRow_fin2 0 1
  have hvar : ∑ i : Fin 2, ‖A i‖ ^ 2 = 2 := by
    rw [Fin.sum_univ_two, hA0_norm, hA1_norm]
    norm_num
  have hpt : ∀ᵐ σ ∂(Measure.pi fun _ : Fin 2 ↦ rademacherMeasure),
      ‖∑ i : Fin 2, σ i • A i‖ = Real.sqrt 2 := by
    filter_upwards [ae_pi_rademacher_sign (ι := Fin 2)] with σ hσ
    have hsum : ∑ i : Fin 2, σ i • A i =
        Matrix.of (fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then σ 0 else σ 1) else 0) := by
      ext i j
      rw [Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [A, A0, A1]
    have hsq0 : σ 0 ^ 2 = 1 := by rcases hσ 0 with h | h <;> simp [h]
    have hsq1 : σ 1 ^ 2 = 1 := by rcases hσ 1 with h | h <;> simp [h]
    rw [hsum, l2_opNorm_firstRow_fin2, hsq0, hsq1]
    norm_num
  have hint : ∫ σ : Fin 2 → ℝ, ‖∑ i : Fin 2, σ i • A i‖
      ∂(Measure.pi fun _ : Fin 2 ↦ rademacherMeasure) = Real.sqrt 2 := by
    rw [integral_congr_ae hpt, integral_const, probReal_univ, one_smul]
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt1 : Real.sqrt 2 < Real.sqrt (2 * Real.log (4 * (Fintype.card (Fin 2) : ℝ))) *
      Real.sqrt 2 := by
    have h8 : (3 : ℝ) < 2 * Real.log (4 * (Fintype.card (Fin 2) : ℝ)) := by
      rw [Fintype.card_fin, Nat.cast_ofNat,
        show (4 : ℝ) * 2 = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
      norm_num; linarith
    have h1 : (1 : ℝ) < Real.sqrt (2 * Real.log (4 * (Fintype.card (Fin 2) : ℝ))) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    nlinarith
  have hlt2 : Real.sqrt 2 < 10 * Real.sqrt (Real.log (Fintype.card (Fin 2) : ℝ)) *
      Real.sqrt 2 := by
    have h1 : (1 : ℝ) < 10 * Real.sqrt (Real.log (Fintype.card (Fin 2) : ℝ)) := by
      rw [Fintype.card_fin, Nat.cast_ofNat]
      have hhalf : (1 / 2 : ℝ) < Real.sqrt (Real.log 2) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num; linarith)
      linarith
    nlinarith
  exact ⟨A, hns, hvar, hint, by rwa [hint, hvar], by rwa [hint, hvar]⟩

/-- **Sharpness counterexample at `card d = 1`**: the constant-`10` bound
`10 * √(log (card d)) * √(∑ i, ‖A i‖ ^ 2)` vanishes when `Fintype.card d = 1` (since `log 1 = 0`),
while the uniform Rademacher average for `A 0 = 1 : Matrix (Fin 1) (Fin 1) ℝ` equals `1`. -/
theorem not_rademacher_khintchine_card_one :
    let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    ((2 : ℝ) ^ Fintype.card (Fin 1))⁻¹ *
        ∑ σ : Fin 1 → Bool, ‖∑ i : Fin 1, (if σ i then (1 : ℝ) else -1) • A i‖ = 1 ∧
      10 * Real.sqrt (Real.log (Fintype.card (Fin 1) : ℝ)) *
          Real.sqrt (∑ i : Fin 1, ‖A i‖ ^ 2) = 0 ∧
      ¬ (((2 : ℝ) ^ Fintype.card (Fin 1))⁻¹ *
          ∑ σ : Fin 1 → Bool, ‖∑ i : Fin 1, (if σ i then (1 : ℝ) else -1) • A i‖ ≤
        10 * Real.sqrt (Real.log (Fintype.card (Fin 1) : ℝ)) *
          Real.sqrt (∑ i : Fin 1, ‖A i‖ ^ 2)) := by
  intro A
  have h1norm : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal, Pi.norm_def]
    simp
  have hlhs : ((2 : ℝ) ^ Fintype.card (Fin 1))⁻¹ *
      ∑ σ : Fin 1 → Bool, ‖∑ i : Fin 1, (if σ i then (1 : ℝ) else -1) • A i‖ = 1 := by
    have hpt (σ : Fin 1 → Bool) :
        ‖∑ i : Fin 1, (if σ i then (1 : ℝ) else -1) • A i‖ = 1 := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, A, norm_smul,
        Real.norm_eq_abs, h1norm, mul_one]
      cases σ 0 <;> norm_num
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  have hrhs : 10 * Real.sqrt (Real.log (Fintype.card (Fin 1) : ℝ)) *
      Real.sqrt (∑ i : Fin 1, ‖A i‖ ^ 2) = 0 := by
    simp
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

end Witnesses

end Matrix
