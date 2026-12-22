module

public import PaperLib.Probability.RandomMatrix.QuadFormMoment
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Probability.Distributions.MonotonePushforward
import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Probability.RandomMatrix.QuadraticForm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Almost-Sure Quadratic Form Trace Convergence and Complex Gaussian Moments

This module builds on `PaperLib.Probability.RandomMatrix.QuadFormMoment` to establish random-
matrix fourth-moment Hanson–Wright bounds, Borel–Cantelli almost-sure trace convergence for
`star X ⬝ᵥ (A *ᵥ X) - N⁻¹ * A.trace` (Wagner–Couillet–Debbah–Slock 2012, Lemma 4; Bai–Silverstein
trace lemma), higher-order circularly symmetric complex Gaussian moments and coordinate
independence, and concrete witness and sharpness examples.

## Main declarations

* `ProbabilityTheory.memLp_four_star_dotProduct_mulVec_sub_trace_of_indepFun_sumSq`,
  `ProbabilityTheory.integral_norm_star_dotProduct_mulVec_sub_trace_pow_four_le_sumSq`:
  fourth-moment `L⁴` membership and Frobenius-square expectation bound for an independent random
  matrix `A` with finite fourth Frobenius moment.
* `ProbabilityTheory.memLp_four_star_dotProduct_mulVec_sub_trace_of_indepFun`,
  `ProbabilityTheory.integral_norm_star_dotProduct_mulVec_sub_trace_pow_four_le_of_indepFun`:
  specialization to independent random matrices with `‖A ω‖ ≤ K` a.e. in Euclidean operator norm.
* `ProbabilityTheory.tendsto_ae_star_dotProduct_mulVec_sub_normalized_trace_sumSq`,
  `ProbabilityTheory.tendsto_ae_star_dotProduct_mulVec_sub_normalized_trace`,
  `ProbabilityTheory.tendsto_ae_star_dotProduct_mulVec_sub_normalized_trace_nat`:
  almost-sure trace convergence under summable inverse-square dimension schedules.
* `ProbabilityTheory.integral_norm_pow_four_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_norm_pow_eight_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_norm_pow_four_sub_properComplexGaussianMeasure`,
  `ProbabilityTheory.iIndepFun_eval_properComplexGaussianMeasure_smul_one`,
  `ProbabilityTheory.hasLaw_iIndepFun_eval_properComplexGaussianMeasure_smul_one`,
  `ProbabilityTheory.tendsto_ae_star_dotProduct_mulVec_sub_trace_properComplexGaussian`,
  `ProbabilityTheory.tendsto_ae_star_dotProduct_mulVec_sub_trace_properComplexGaussian_sumSq`:
  proper complex Gaussian 4th/8th moments, coordinate independence for scaled identity covariances,
  and Gaussian trace-lemma specializations.
* `ProbabilityTheory.exists_properComplexGaussian_trace_lemma_witness`,
  `ProbabilityTheory.exists_missing_moment_trace_lemma_counterexample`:
  non-vacuity witness and sharpness counterexample showing almost-sure trace convergence fails
  without higher-moment assumptions.

## References

* Zehua Li, Raviraj Adve, Israfil Bahceci, Yahia Ahmed, *Scalable Distortion-Aware Clustering
  for Fronthaul-Limited Cell-Free MIMO Networks*, arXiv:2610.04776 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ComplexConjugate ComplexOrder ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Independent random-matrix quadratic form fourth-moment bounds -/

section RandomMatrixL4

private lemma memLp_two_mul_of_memLp_four {Ω 𝕜 : Type*} [MeasurableSpace Ω] [NormedRing 𝕜]
    {P : Measure Ω} {f g : Ω → 𝕜} (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    MemLp (fun ω ↦ f ω * g ω) 2 P := by
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  exact hf.fun_mul hg

private lemma memLp_four_mul_of_memLp_eight {Ω 𝕜 : Type*} [MeasurableSpace Ω] [NormedRing 𝕜]
    {P : Measure Ω} {f g : Ω → 𝕜} (hf : MemLp f 8 P) (hg : MemLp g 8 P) :
    MemLp (fun ω ↦ f ω * g ω) 4 P := by
  let : ENNReal.HolderTriple 8 8 4 := .of_toReal (by norm_num [Real.holderTriple_iff])
  exact hf.fun_mul hg

private lemma integrable_norm_pow_four_of_memLp_four {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {f : Ω → E} (hf : MemLp f 4 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 4) P := by
  have hsq : MemLp (fun ω ↦ ‖f ω‖ ^ 2) 2 P := by
    simpa only [sq] using memLp_two_mul_of_memLp_four hf.norm hf.norm
  exact ((memLp_two_iff_integrable_sq_norm hsq.aestronglyMeasurable).1 hsq).congr
    (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs]; ring)

private lemma memLp_four_sq_norm_of_memLp_eight {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {f : Ω → E} (hf : MemLp f 8 P) :
    MemLp (fun ω ↦ ‖f ω‖ ^ 2) 4 P := by
  simpa only [sq] using memLp_four_mul_of_memLp_eight hf.norm hf.norm

private lemma measurable_quadform_sub_trace {ι : Type*} [Fintype ι] (s : ℝ) :
    Measurable (fun p : Matrix ι ι ℂ × (ι → ℂ) ↦
      star p.2 ⬝ᵥ (p.1 *ᵥ p.2) - (s : ℂ) * p.1.trace) := by
  simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag_apply, Pi.star_apply]
  refine Measurable.sub (Finset.measurable_sum _ fun i _ ↦ ?_)
    (measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦ measurable_fst.eval_matrix))
  have hi : Measurable (fun p : Matrix ι ι ℂ × (ι → ℂ) ↦ p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  refine (continuous_star.measurable.comp hi).mul (Finset.measurable_sum _ fun j _ ↦ ?_)
  have hj : Measurable (fun p : Matrix ι ι ℂ × (ι → ℂ) ↦ p.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  exact (measurable_fst.eval_matrix).mul hj

section FrobeniusNormBridge

open scoped Matrix.Norms.Frobenius

private lemma sumSq_eq_frob_sq {ι : Type*} [Fintype ι] (B : Matrix ι ι ℂ) :
    ∑ i, ∑ j, ‖B i j‖ ^ 2 = ‖B‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]; simp_rw [Complex.normSq_eq_norm_sq]

private lemma sumSq_sq_eq_frob_pow_four {ι : Type*} [Fintype ι] (B : Matrix ι ι ℂ) :
    (∑ i, ∑ j, ‖B i j‖ ^ 2) ^ 2 = ‖B‖ ^ 4 := by
  rw [sumSq_eq_frob_sq B]; ring

private lemma l2_opNorm_le_sqrt_sumSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) :
    @Norm.norm (Matrix ι ι ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm B ≤
      Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2) := by
  open scoped Matrix.Norms.L2Operator in
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B).opNorm_le_bound
    (Real.sqrt_nonneg _) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  calc ∑ i : ι, ‖∑ j : ι, B i j * x j‖ ^ 2
      ≤ ∑ i : ι, (∑ j : ι, ‖B i j‖ * ‖x j‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sum_le _ _).trans_eq (by simp_rw [norm_mul])) 2
    _ ≤ ∑ i : ι, (∑ j : ι, ‖B i j‖ ^ 2) * (∑ j : ι, ‖x j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = (∑ i : ι, ∑ j : ι, ‖B i j‖ ^ 2) * ∑ j : ι, ‖x j‖ ^ 2 := by
        rw [Finset.sum_mul]

private lemma sumSq_sq_le_card_sq_mul_l2_opNorm_pow_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) {K : ℝ}
    (hB : @Norm.norm (Matrix ι ι ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm B ≤ K) :
    (∑ i, ∑ j, ‖B i j‖ ^ 2) ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 * K ^ 4 := by
  rw [sumSq_sq_eq_frob_pow_four B]
  have h1 : ‖B‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * K :=
    (Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm B).trans
      (mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg _))
  have h2 : (Real.sqrt (Fintype.card ι : ℝ) * K) ^ 4 = (Fintype.card ι : ℝ) ^ 2 * K ^ 4 := by
    calc (Real.sqrt (Fintype.card ι : ℝ) * K) ^ 4
        = ((Real.sqrt (Fintype.card ι : ℝ)) ^ 2) ^ 2 * K ^ 4 := by ring
      _ = (Fintype.card ι : ℝ) ^ 2 * K ^ 4 := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg B) h1 4).trans_eq h2

end FrobeniusNormBridge

private lemma quadform_sub_trace_norm_pow_four_le_sumSq {ι : Type*} [Fintype ι]
    (B : Matrix ι ι ℂ) (x : ι → ℂ) (s : ℝ) :
    ‖star x ⬝ᵥ (B *ᵥ x) - (s : ℂ) * B.trace‖ ^ 4 ≤
      8 * (∑ i, ∑ j, ‖B i j‖ ^ 2) ^ 2 *
        ((∑ i, ‖x i‖ ^ 2) ^ 4 + (|s| * Fintype.card ι) ^ 4) := by
  classical
  have hB_le : @Norm.norm (Matrix ι ι ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm B ≤
      Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2) :=
    l2_opNorm_le_sqrt_sumSq B
  have h1 : ‖star x ⬝ᵥ (B *ᵥ x)‖ ≤
      Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2) * ∑ i, ‖x i‖ ^ 2 := by
    open scoped Matrix.Norms.L2Operator in
    have hnorm : ‖WithLp.toLp 2 x‖ * ‖B‖ * ‖WithLp.toLp 2 x‖ = ‖B‖ * ∑ i, ‖x i‖ ^ 2 := by
      rw [← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 x), sq]
      ring
    exact (Matrix.norm_star_dotProduct_mulVec_le_l2_opNorm B x x).trans
      (hnorm.le.trans (mul_le_mul_of_nonneg_right hB_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  have h2 : ‖(s : ℂ) * B.trace‖ ≤
      Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2) * (|s| * Fintype.card ι) := by
    open scoped Matrix.Norms.L2Operator in
    rw [norm_mul, Complex.norm_real]
    exact (mul_le_mul_of_nonneg_left
      ((Matrix.norm_trace_le_card_mul_l2_opNorm B).trans
        (mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg _))) (abs_nonneg _)).trans_eq
      (by ring)
  have hsum : ‖star x ⬝ᵥ (B *ᵥ x) - (s : ℂ) * B.trace‖ ≤
      Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2) * (∑ i, ‖x i‖ ^ 2 + |s| * Fintype.card ι) :=
    (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have h4 : (∑ i, ‖x i‖ ^ 2 + |s| * Fintype.card ι) ^ 4 ≤
      8 * ((∑ i, ‖x i‖ ^ 2) ^ 4 + (|s| * Fintype.card ι) ^ 4) := by
    have ha : (∑ i, ‖x i‖ ^ 2 + |s| * Fintype.card ι) ^ 2 ≤
        2 * ((∑ i, ‖x i‖ ^ 2) ^ 2 + (|s| * Fintype.card ι) ^ 2) := by
      nlinarith [sq_nonneg (∑ i, ‖x i‖ ^ 2 - |s| * Fintype.card ι)]
    have hb : ((∑ i, ‖x i‖ ^ 2) ^ 2 + (|s| * Fintype.card ι) ^ 2) ^ 2 ≤
        2 * ((∑ i, ‖x i‖ ^ 2) ^ 4 + (|s| * Fintype.card ι) ^ 4) := by
      nlinarith [sq_nonneg ((∑ i, ‖x i‖ ^ 2) ^ 2 - (|s| * Fintype.card ι) ^ 2)]
    calc (∑ i, ‖x i‖ ^ 2 + |s| * Fintype.card ι) ^ 4
        = ((∑ i, ‖x i‖ ^ 2 + |s| * Fintype.card ι) ^ 2) ^ 2 := by ring
      _ ≤ (2 * ((∑ i, ‖x i‖ ^ 2) ^ 2 + (|s| * Fintype.card ι) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) ha 2
      _ = 4 * ((∑ i, ‖x i‖ ^ 2) ^ 2 + (|s| * Fintype.card ι) ^ 2) ^ 2 := by ring
      _ ≤ 4 * (2 * ((∑ i, ‖x i‖ ^ 2) ^ 4 + (|s| * Fintype.card ι) ^ 4)) := by linarith
      _ = 8 * ((∑ i, ‖x i‖ ^ 2) ^ 4 + (|s| * Fintype.card ι) ^ 4) := by ring
  have hsq4 : Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2) ^ 4 = (∑ i, ∑ j, ‖B i j‖ ^ 2) ^ 2 := by
    rw [show Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2) ^ 4 =
        (Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  calc ‖star x ⬝ᵥ (B *ᵥ x) - (s : ℂ) * B.trace‖ ^ 4
      ≤ (Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2) *
          (∑ i, ‖x i‖ ^ 2 + |s| * Fintype.card ι)) ^ 4 :=
        pow_le_pow_left₀ (norm_nonneg _) hsum 4
    _ = (∑ i, ∑ j, ‖B i j‖ ^ 2) ^ 2 * (∑ i, ‖x i‖ ^ 2 + |s| * Fintype.card ι) ^ 4 := by
        rw [mul_pow, hsq4]
    _ ≤ (∑ i, ∑ j, ‖B i j‖ ^ 2) ^ 2 *
          (8 * ((∑ i, ‖x i‖ ^ 2) ^ 4 + (|s| * Fintype.card ι) ^ 4)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 8 * (∑ i, ∑ j, ‖B i j‖ ^ 2) ^ 2 *
          ((∑ i, ‖x i‖ ^ 2) ^ 4 + (|s| * Fintype.card ι) ^ 4) := by ring

private lemma memLp_and_integral_norm_quadform_sub_trace_pow_four_le_of_indepFun_sumSq
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    {X : ι → Ω → ℂ} {A : Ω → Matrix ι ι ℂ} {s M4 M8 : ℝ}
    (hA_meas : AEMeasurable A P) (hAX : IndepFun A (fun ω i ↦ X i ω) P)
    (hA_int : Integrable (fun ω ↦ (∑ i, ∑ j, ‖A ω i j‖ ^ 2) ^ 2) P)
    (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 8 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = s) (hm4 : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂P ≤ M4)
    (hm8 : ∀ i, ∫ ω, ‖X i ω‖ ^ 8 ∂P ≤ M8) (hM4 : 0 ≤ M4) (hM8 : 0 ≤ M8) :
    MemLp (fun ω ↦ star (fun i ↦ X i ω) ⬝ᵥ (A ω *ᵥ fun i ↦ X i ω) - (s : ℂ) * (A ω).trace)
        4 P ∧
      ∫ ω, ‖star (fun i ↦ X i ω) ⬝ᵥ (A ω *ᵥ fun i ↦ X i ω) - (s : ℂ) * (A ω).trace‖ ^ 4 ∂P ≤
        8 * (M8 + 4100 * M4 ^ 2) * ∫ ω, (∑ i, ∑ j, ‖A ω i j‖ ^ 2) ^ 2 ∂P := by
  classical
  let Xvec : Ω → ι → ℂ := fun ω i ↦ X i ω
  have hXvec_meas : AEMeasurable Xvec P :=
    aemeasurable_pi_iff.2 fun i ↦ (hmem i).aestronglyMeasurable.aemeasurable
  let psi : Matrix ι ι ℂ × (ι → ℂ) → ℂ :=
    fun p ↦ star p.2 ⬝ᵥ (p.1 *ᵥ p.2) - (s : ℂ) * p.1.trace
  have hpsi_meas : Measurable psi := measurable_quadform_sub_trace s
  let phi : Matrix ι ι ℂ × (ι → ℂ) → ℝ := fun p ↦ ‖psi p‖ ^ 4
  have hphi_meas : Measurable phi := hpsi_meas.norm.pow_const 4
  let f1 : Matrix ι ι ℂ → ℝ := fun B ↦ (∑ i, ∑ j, ‖B i j‖ ^ 2) ^ 2
  let f2 : (ι → ℂ) → ℝ := fun x ↦ 8 * ((∑ i, ‖x i‖ ^ 2) ^ 4 + (|s| * Fintype.card ι) ^ 4)
  have hf1_meas : Measurable f1 :=
    (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      ((measurable_id.eval_matrix).norm).pow_const 2).pow_const 2
  have hf2_meas : Measurable f2 :=
    measurable_const.mul ((Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).norm).pow_const 2).pow_const 4 |>.add measurable_const)
  have hf1_int : Integrable f1 (P.map A) :=
    (integrable_map_measure hf1_meas.aestronglyMeasurable hA_meas).2 hA_int
  have hf2_int_P : Integrable (fun ω ↦ f2 (Xvec ω)) P := by
    have hsum_mem : MemLp (fun ω ↦ ∑ i, ‖X i ω‖ ^ 2) 4 P :=
      (memLp_finsetSum' Finset.univ fun i _ ↦ memLp_four_sq_norm_of_memLp_eight (hmem i)).ae_eq
        (.of_forall fun ω ↦ by simp [Finset.sum_apply])
    have h4_int : Integrable (fun ω ↦ (∑ i, ‖X i ω‖ ^ 2) ^ 4) P :=
      (integrable_norm_pow_four_of_memLp_four hsum_mem).congr
        (.of_forall fun ω ↦ by
          simp [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)])
    exact (h4_int.add (integrable_const _)).const_mul 8
  have hf2_int : Integrable f2 (P.map Xvec) :=
    (integrable_map_measure hf2_meas.aestronglyMeasurable hXvec_meas).2 hf2_int_P
  have hphi_int_prod : Integrable phi ((P.map A).prod (P.map Xvec)) :=
    (hf1_int.mul_prod hf2_int).mono' hphi_meas.aestronglyMeasurable (.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
      exact (quadform_sub_trace_norm_pow_four_le_sumSq p.1 p.2 s).trans_eq (by
        dsimp only [f1, f2]; ring))
  have hmap_prod : P.map (fun ω ↦ (A ω, Xvec ω)) = (P.map A).prod (P.map Xvec) :=
    hAX.map_prod_eq_prod_map_map hA_meas hXvec_meas
  have h_pow4_int : Integrable (fun ω ↦ ‖psi (A ω, Xvec ω)‖ ^ 4) P :=
    (integrable_map_measure hphi_meas.aestronglyMeasurable
      (hA_meas.prodMk hXvec_meas)).1 (by rwa [hmap_prod])
  have hmemLp : MemLp (fun ω ↦ psi (A ω, Xvec ω)) 4 P := by
    have h_ae : AEStronglyMeasurable (fun ω ↦ psi (A ω, Xvec ω)) P :=
      hpsi_meas.aestronglyMeasurable.comp_aemeasurable (hA_meas.prodMk hXvec_meas)
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) h_ae]
    have h_int_lt := h_pow4_int.hasFiniteIntegral
    simp_rw [ENNReal.toReal_ofNat, show ∀ ω, ‖psi (A ω, Xvec ω)‖ₑ ^ (4 : ℝ) =
        ‖‖psi (A ω, Xvec ω)‖ ^ 4‖ₑ from fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4),
        ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_natCast, ofReal_norm]
      rfl]
    exact h_int_lt
  refine ⟨hmemLp, ?_⟩
  rw [show (fun ω ↦ ‖star (fun i ↦ X i ω) ⬝ᵥ (A ω *ᵥ fun i ↦ X i ω) -
      (s : ℂ) * (A ω).trace‖ ^ 4) = fun ω ↦ phi (A ω, Xvec ω) from rfl,
    ← integral_map (hA_meas.prodMk hXvec_meas) hphi_meas.aestronglyMeasurable,
    hmap_prod, integral_prod phi hphi_int_prod]
  have h_pt (B : Matrix ι ι ℂ) :
      ∫ x, phi (B, x) ∂(P.map Xvec) ≤ 8 * (M8 + 4100 * M4 ^ 2) * f1 B := by
    open scoped Matrix.Norms.Frobenius in
    have hmeas_B : Measurable (fun x : ι → ℂ ↦ phi (B, x)) :=
      hphi_meas.comp (measurable_const.prodMk measurable_id)
    rw [integral_map hXvec_meas hmeas_B.aestronglyMeasurable]
    dsimp only [f1]
    rw [sumSq_sq_eq_frob_pow_four B]
    exact integral_norm_star_dotProduct_mulVec_sub_trace_pow_four_le
      hindep hmem hmean hvar hm4 hm8 hM4 hM8 B
  refine (integral_mono hphi_int_prod.integral_prod_left (hf1_int.const_mul _) h_pt).trans_eq ?_
  rw [integral_const_mul, integral_map hA_meas hf1_meas.aestronglyMeasurable]

/-- For an a.e.-measurable random matrix `A` independent of `X` with integrable fourth Frobenius
moment `∫ ω, (∑ i, ∑ j, ‖A ω i j‖ ^ 2) ^ 2 ∂P`, the centered quadratic form
`star X ⬝ᵥ (A *ᵥ X) - (s : ℂ) * A.trace` lies in `L⁴(P)`. -/
theorem memLp_four_star_dotProduct_mulVec_sub_trace_of_indepFun_sumSq
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    {X : ι → Ω → ℂ} {A : Ω → Matrix ι ι ℂ} {s M4 M8 : ℝ}
    (hA_meas : AEMeasurable A P) (hAX : IndepFun A (fun ω i ↦ X i ω) P)
    (hA_int : Integrable (fun ω ↦ (∑ i, ∑ j, ‖A ω i j‖ ^ 2) ^ 2) P)
    (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 8 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = s) (hm4 : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂P ≤ M4)
    (hm8 : ∀ i, ∫ ω, ‖X i ω‖ ^ 8 ∂P ≤ M8) (hM4 : 0 ≤ M4) (hM8 : 0 ≤ M8) :
    MemLp (fun ω ↦ star (fun i ↦ X i ω) ⬝ᵥ (A ω *ᵥ fun i ↦ X i ω) - (s : ℂ) * (A ω).trace)
      4 P :=
  (memLp_and_integral_norm_quadform_sub_trace_pow_four_le_of_indepFun_sumSq
    hA_meas hAX hA_int hindep hmem hmean hvar hm4 hm8 hM4 hM8).1

/-- **Fourth-moment Hanson–Wright inequality for an independent Frobenius-`L⁴` random matrix.**
Under the hypotheses of `memLp_four_star_dotProduct_mulVec_sub_trace_of_indepFun_sumSq`,
`∫ ω, ‖star X ⬝ᵥ (A ω *ᵥ X) - (s : ℂ) * (A ω).trace‖ ^ 4 ∂P ≤`
`8 * (M8 + 4100 * M4 ^ 2) * ∫ ω, (∑ i, ∑ j, ‖A ω i j‖ ^ 2) ^ 2 ∂P`. -/
theorem integral_norm_star_dotProduct_mulVec_sub_trace_pow_four_le_sumSq
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    {X : ι → Ω → ℂ} {A : Ω → Matrix ι ι ℂ} {s M4 M8 : ℝ}
    (hA_meas : AEMeasurable A P) (hAX : IndepFun A (fun ω i ↦ X i ω) P)
    (hA_int : Integrable (fun ω ↦ (∑ i, ∑ j, ‖A ω i j‖ ^ 2) ^ 2) P)
    (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 8 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = s) (hm4 : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂P ≤ M4)
    (hm8 : ∀ i, ∫ ω, ‖X i ω‖ ^ 8 ∂P ≤ M8) (hM4 : 0 ≤ M4) (hM8 : 0 ≤ M8) :
    ∫ ω, ‖star (fun i ↦ X i ω) ⬝ᵥ (A ω *ᵥ fun i ↦ X i ω) - (s : ℂ) * (A ω).trace‖ ^ 4 ∂P ≤
      8 * (M8 + 4100 * M4 ^ 2) * ∫ ω, (∑ i, ∑ j, ‖A ω i j‖ ^ 2) ^ 2 ∂P :=
  (memLp_and_integral_norm_quadform_sub_trace_pow_four_le_of_indepFun_sumSq
    hA_meas hAX hA_int hindep hmem hmean hvar hm4 hm8 hM4 hM8).2

open scoped Matrix.Norms.L2Operator in
private lemma memLp_and_integral_norm_quadform_sub_trace_pow_four_le_of_indepFun
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℂ} {A : Ω → Matrix ι ι ℂ} {s M4 M8 K : ℝ}
    (hA_meas : AEMeasurable A P) (hAX : IndepFun A (fun ω i ↦ X i ω) P)
    (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 8 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = s) (hm4 : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂P ≤ M4)
    (hm8 : ∀ i, ∫ ω, ‖X i ω‖ ^ 8 ∂P ≤ M8) (hM4 : 0 ≤ M4) (hM8 : 0 ≤ M8) (hK : 0 ≤ K)
    (hA_bound : ∀ᵐ ω ∂P, ‖A ω‖ ≤ K) :
    MemLp (fun ω ↦ star (fun i ↦ X i ω) ⬝ᵥ (A ω *ᵥ fun i ↦ X i ω) - (s : ℂ) * (A ω).trace)
        4 P ∧
      ∫ ω, ‖star (fun i ↦ X i ω) ⬝ᵥ (A ω *ᵥ fun i ↦ X i ω) - (s : ℂ) * (A ω).trace‖ ^ 4 ∂P ≤
        8 * (M8 + 4100 * M4 ^ 2) * (Fintype.card ι : ℝ) ^ 2 * K ^ 4 := by
  let S : Set (Matrix ι ι ℂ) := {B | ‖B‖ ≤ K}
  have hS : MeasurableSet S := (isClosed_le continuous_norm continuous_const).measurableSet
  let trunc : Matrix ι ι ℂ → Matrix ι ι ℂ := S.indicator id
  have htrunc_meas : Measurable trunc := measurable_id.indicator hS
  have htrunc_op (B : Matrix ι ι ℂ) : ‖trunc B‖ ≤ K := by
    dsimp only [trunc]
    by_cases hB : B ∈ S
    · rw [Set.indicator_of_mem hB, id_eq]; exact hB
    · rw [Set.indicator_of_notMem hB, norm_zero]; exact hK
  let A' : Ω → Matrix ι ι ℂ := fun ω ↦ trunc (A ω)
  have hA'_eq : A' =ᵐ[P] A := hA_bound.mono fun _ hω ↦ Set.indicator_of_mem hω id
  have hA'_meas : AEMeasurable A' P := htrunc_meas.comp_aemeasurable hA_meas
  have hA'X : IndepFun A' (fun ω i ↦ X i ω) P := hAX.comp htrunc_meas measurable_id
  have hA'_pt (ω : Ω) : (∑ i, ∑ j, ‖A' ω i j‖ ^ 2) ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 * K ^ 4 :=
    sumSq_sq_le_card_sq_mul_l2_opNorm_pow_four (A' ω) (htrunc_op (A ω))
  have hA'_meas_sum : Measurable (fun B : Matrix ι ι ℂ ↦ (∑ i, ∑ j, ‖B i j‖ ^ 2) ^ 2) :=
    (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      ((measurable_id.eval_matrix).norm).pow_const 2).pow_const 2
  have hA'_int : Integrable (fun ω ↦ (∑ i, ∑ j, ‖A' ω i j‖ ^ 2) ^ 2) P :=
    (integrable_const ((Fintype.card ι : ℝ) ^ 2 * K ^ 4)).mono'
      (hA'_meas_sum.aestronglyMeasurable.comp_aemeasurable hA'_meas)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hA'_pt ω)
  obtain ⟨hmem_A', hbound_A'⟩ :=
    memLp_and_integral_norm_quadform_sub_trace_pow_four_le_of_indepFun_sumSq
      hA'_meas hA'X hA'_int hindep hmem hmean hvar hm4 hm8 hM4 hM8
  have hae : (fun ω ↦ star (fun i ↦ X i ω) ⬝ᵥ (A' ω *ᵥ fun i ↦ X i ω) -
        (s : ℂ) * (A' ω).trace) =ᵐ[P]
      fun ω ↦ star (fun i ↦ X i ω) ⬝ᵥ (A ω *ᵥ fun i ↦ X i ω) - (s : ℂ) * (A ω).trace :=
    hA'_eq.mono fun _ hω ↦ by dsimp only; rw [hω]
  refine ⟨hmem_A'.ae_eq hae, ?_⟩
  have hint_eq := integral_congr_ae (hae.mono fun _ hω ↦ congrArg (‖·‖ ^ 4) hω)
  rw [← hint_eq]
  refine hbound_A'.trans ?_
  have hint_le : ∫ ω, (∑ i, ∑ j, ‖A' ω i j‖ ^ 2) ^ 2 ∂P ≤ (Fintype.card ι : ℝ) ^ 2 * K ^ 4 :=
    (integral_mono hA'_int (integrable_const _) hA'_pt).trans_eq (by simp)
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by ring)

open scoped Matrix.Norms.L2Operator in
/-- For an a.e.-measurable random matrix `A` independent of `X` with `‖A ω‖ ≤ K` a.e. in
Euclidean operator norm, the centered quadratic form `star X ⬝ᵥ (A *ᵥ X) - (s : ℂ) * A.trace` lies
in `L⁴(P)`. -/
theorem memLp_four_star_dotProduct_mulVec_sub_trace_of_indepFun
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℂ} {A : Ω → Matrix ι ι ℂ} {s M4 M8 K : ℝ}
    (hA_meas : AEMeasurable A P) (hAX : IndepFun A (fun ω i ↦ X i ω) P)
    (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 8 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = s) (hm4 : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂P ≤ M4)
    (hm8 : ∀ i, ∫ ω, ‖X i ω‖ ^ 8 ∂P ≤ M8) (hM4 : 0 ≤ M4) (hM8 : 0 ≤ M8) (hK : 0 ≤ K)
    (hA_bound : ∀ᵐ ω ∂P, ‖A ω‖ ≤ K) :
    MemLp (fun ω ↦ star (fun i ↦ X i ω) ⬝ᵥ (A ω *ᵥ fun i ↦ X i ω) - (s : ℂ) * (A ω).trace)
      4 P :=
  (memLp_and_integral_norm_quadform_sub_trace_pow_four_le_of_indepFun
    hA_meas hAX hindep hmem hmean hvar hm4 hm8 hM4 hM8 hK hA_bound).1

open scoped Matrix.Norms.L2Operator in
/-- **Fourth-moment Hanson–Wright inequality for an independent operator-bounded random matrix.**
Under the hypotheses of `memLp_four_star_dotProduct_mulVec_sub_trace_of_indepFun`,
`∫ ω, ‖star X ⬝ᵥ (A ω *ᵥ X) - (s : ℂ) * (A ω).trace‖ ^ 4 ∂P ≤`
`8 * (M8 + 4100 * M4 ^ 2) * (Fintype.card ι : ℝ) ^ 2 * K ^ 4`. -/
theorem integral_norm_star_dotProduct_mulVec_sub_trace_pow_four_le_of_indepFun
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℂ} {A : Ω → Matrix ι ι ℂ} {s M4 M8 K : ℝ}
    (hA_meas : AEMeasurable A P) (hAX : IndepFun A (fun ω i ↦ X i ω) P)
    (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 8 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = s) (hm4 : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂P ≤ M4)
    (hm8 : ∀ i, ∫ ω, ‖X i ω‖ ^ 8 ∂P ≤ M8) (hM4 : 0 ≤ M4) (hM8 : 0 ≤ M8) (hK : 0 ≤ K)
    (hA_bound : ∀ᵐ ω ∂P, ‖A ω‖ ≤ K) :
    ∫ ω, ‖star (fun i ↦ X i ω) ⬝ᵥ (A ω *ᵥ fun i ↦ X i ω) - (s : ℂ) * (A ω).trace‖ ^ 4 ∂P ≤
      8 * (M8 + 4100 * M4 ^ 2) * (Fintype.card ι : ℝ) ^ 2 * K ^ 4 :=
  (memLp_and_integral_norm_quadform_sub_trace_pow_four_le_of_indepFun
    hA_meas hAX hindep hmem hmean hvar hm4 hm8 hM4 hM8 hK hA_bound).2

end RandomMatrixL4

/-! ### Almost-sure quadratic-form trace convergence -/

section TraceLemmaAS

private lemma tendsto_ae_zero_of_fourth_moment_summable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℕ → Ω → ℂ} {w : ℕ → ℝ} {C : ℝ}
    (hw : Summable w) (hmem : ∀ n, MemLp (Δ n) 4 P)
    (hbound : ∀ n, ∫ ω, ‖Δ n ω‖ ^ 4 ∂P ≤ C * w n) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ Δ n ω) atTop (𝓝 0) := by
  have h_ae_eps (m : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ‖Δ n ω‖ < ((m + 1 : ℝ)⁻¹) := by
    set ε : ℝ := (m + 1 : ℝ)⁻¹
    have hε : 0 < ε := by positivity
    let E : ℕ → Set Ω := fun n ↦ {ω | ε ≤ ‖Δ n ω‖}
    have h_summ : Summable (fun n ↦ P.real (E n)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
        (hw.mul_left ((ε ^ 4)⁻¹ * C))
      have h_int4 := integrable_norm_pow_four_of_memLp_four (hmem n)
      have h_mk := mul_meas_ge_le_integral_of_nonneg
        (.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 4) h_int4 (ε ^ 4)
      have hset : {ω | ε ^ 4 ≤ ‖Δ n ω‖ ^ 4} = E n := by
        ext ω; simp only [Set.mem_ofPred_eq, E]
        exact ⟨fun h ↦ le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) h,
          fun h ↦ pow_le_pow_left₀ hε.le h 4⟩
      rw [hset] at h_mk
      have h_div : P.real (E n) ≤ (ε ^ 4)⁻¹ * ∫ ω, ‖Δ n ω‖ ^ 4 ∂P := by
        rw [inv_mul_eq_div]; exact (le_div_iff₀' (pow_pos hε 4)).mpr h_mk
      exact h_div.trans ((mul_le_mul_of_nonneg_left (hbound n) (by positivity)).trans_eq (by ring))
    have h_bc : P (limsup E atTop) = 0 := measure_limsup_eq_zero_of_summable_measureReal h_summ
    have hae_not : ∀ᵐ ω ∂P, ω ∉ limsup E atTop := by
      rw [ae_iff]; simpa [Set.compl_ofPred] using h_bc
    filter_upwards [hae_not] with ω hω
    rw [limsup_eq_iInf_iSup_of_nat] at hω
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
      not_forall, not_exists, Set.mem_ofPred_eq, not_le, E] at hω
    rcases hω with ⟨N, hN⟩
    exact eventually_atTop.mpr ⟨N, hN⟩
  filter_upwards [ae_all_iff.mpr h_ae_eps] with ω hω
  rw [Metric.tendsto_atTop]
  intro r hr
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
  rcases eventually_atTop.mp (hω m) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_zero_right]
  refine (hN n hn).trans ?_
  simpa [one_div, Nat.cast_add, Nat.cast_one] using hm

private lemma trace_lemma_sumSq_arith {N M4 M8 K w I1 I2 : ℝ} (hN : N ≠ 0)
    (hM8 : 0 ≤ M8)
    (hI1 : I1 ≤ 8 * (M8 / N ^ 4 + 4100 * (M4 / N ^ 2) ^ 2) * I2)
    (hI2 : I2 ≤ K * N ^ 4 * w) :
    I1 ≤ 8 * (M8 + 4100 * M4 ^ 2) * K * w := by
  have hcoef :
      8 * (M8 / N ^ 4 + 4100 * (M4 / N ^ 2) ^ 2) = 8 * (M8 + 4100 * M4 ^ 2) / N ^ 4 := by
    field_simp [hN]
  rw [hcoef] at hI1
  refine hI1.trans ((mul_le_mul_of_nonneg_left hI2 (by positivity)).trans_eq ?_)
  field_simp [hN]

private lemma trace_lemma_op_arith {N M4 M8 K I1 : ℝ} (hN : N ≠ 0)
    (hI1 : I1 ≤ 8 * (M8 / N ^ 4 + 4100 * (M4 / N ^ 2) ^ 2) * N ^ 2 * K ^ 4) :
    I1 ≤ 8 * (M8 + 4100 * M4 ^ 2) * K ^ 4 * (N ^ 2)⁻¹ := by
  refine hI1.trans_eq ?_
  field_simp [hN]

/-- **Almost-sure quadratic-form trace convergence for `L⁴`-Frobenius random matrices.**
For a sequence of finite index types `ι n` and independent centered `L⁸` vectors `X n` with
`E[‖X n i‖²] = N⁻¹`, `E[‖X n i‖⁴] ≤ M4 / N²`, `E[‖X n i‖⁸] ≤ M8 / N⁴`, and independent random
matrices `A n` whose normalized fourth Frobenius moments `w n` are summable,
`star (X n) ⬝ᵥ (A n *ᵥ X n) - N⁻¹ * (A n).trace → 0` almost surely. -/
theorem tendsto_ae_star_dotProduct_mulVec_sub_normalized_trace_sumSq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {X : ∀ n, ι n → Ω → ℂ} {A : ∀ n, Ω → Matrix (ι n) (ι n) ℂ} {M4 M8 K : ℝ}
    {w : ℕ → ℝ} (hw : Summable w) (hpos : ∀ n, 0 < Fintype.card (ι n))
    (hA_meas : ∀ n, AEMeasurable (A n) P)
    (hAX : ∀ n, IndepFun (A n) (fun ω i ↦ X n i ω) P)
    (hA_int : ∀ n, Integrable (fun ω ↦ (∑ i, ∑ j, ‖A n ω i j‖ ^ 2) ^ 2) P)
    (hA_bound : ∀ n, ∫ ω, (∑ i, ∑ j, ‖A n ω i j‖ ^ 2) ^ 2 ∂P ≤
      K * (Fintype.card (ι n) : ℝ) ^ 4 * w n)
    (hindep : ∀ n, iIndepFun (X n) P) (hmem : ∀ n i, MemLp (X n i) 8 P)
    (hmean : ∀ n i, ∫ ω, X n i ω ∂P = 0)
    (hvar : ∀ n i, ∫ ω, ‖X n i ω‖ ^ 2 ∂P = (Fintype.card (ι n) : ℝ)⁻¹)
    (hm4 : ∀ n i, ∫ ω, ‖X n i ω‖ ^ 4 ∂P ≤ M4 / (Fintype.card (ι n) : ℝ) ^ 2)
    (hm8 : ∀ n i, ∫ ω, ‖X n i ω‖ ^ 8 ∂P ≤ M8 / (Fintype.card (ι n) : ℝ) ^ 4)
    (hM4 : 0 ≤ M4) (hM8 : 0 ≤ M8) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      star (fun i ↦ X n i ω) ⬝ᵥ (A n ω *ᵥ fun i ↦ X n i ω) -
        ((Fintype.card (ι n) : ℝ)⁻¹ : ℂ) * (A n ω).trace) atTop (𝓝 0) := by
  simp_rw [← Complex.ofReal_inv]
  exact tendsto_ae_zero_of_fourth_moment_summable (w := w) (C := 8 * (M8 + 4100 * M4 ^ 2) * K) hw
    (fun n ↦ memLp_four_star_dotProduct_mulVec_sub_trace_of_indepFun_sumSq
      (s := (Fintype.card (ι n) : ℝ)⁻¹)
      (M4 := M4 / (Fintype.card (ι n) : ℝ) ^ 2) (M8 := M8 / (Fintype.card (ι n) : ℝ) ^ 4)
      (hA_meas n) (hAX n) (hA_int n) (hindep n) (hmem n) (hmean n) (hvar n)
      (hm4 n) (hm8 n) (div_nonneg hM4 (sq_nonneg _))
      (div_nonneg hM8 (pow_nonneg (Nat.cast_nonneg _) 4)))
    (fun n ↦ trace_lemma_sumSq_arith (Nat.cast_ne_zero.mpr (hpos n).ne') hM8
      (integral_norm_star_dotProduct_mulVec_sub_trace_pow_four_le_sumSq
        (s := (Fintype.card (ι n) : ℝ)⁻¹)
        (M4 := M4 / (Fintype.card (ι n) : ℝ) ^ 2) (M8 := M8 / (Fintype.card (ι n) : ℝ) ^ 4)
        (hA_meas n) (hAX n) (hA_int n) (hindep n) (hmem n) (hmean n) (hvar n)
        (hm4 n) (hm8 n) (div_nonneg hM4 (sq_nonneg _))
        (div_nonneg hM8 (pow_nonneg (Nat.cast_nonneg _) 4)))
      (hA_bound n))

open scoped Matrix.Norms.L2Operator in
/-- **Almost-sure quadratic-form trace convergence (Wagner et al. 2012, Lemma 4).** For a sequence
of finite index types `ι n` whose inverse-square sizes `((Fintype.card (ι n) : ℝ) ^ 2)⁻¹` are
summable, independent centered `L⁸` vectors `X n` with `E[‖X n i‖²] = N⁻¹`,
`E[‖X n i‖⁴] ≤ M4 / N²`, `E[‖X n i‖⁸] ≤ M8 / N⁴`, and independent uniformly operator-bounded
matrices `A n` (`‖A n‖ ≤ K` a.e.), `star (X n) ⬝ᵥ (A n *ᵥ X n) - N⁻¹ * (A n).trace → 0` almost
surely. -/
theorem tendsto_ae_star_dotProduct_mulVec_sub_normalized_trace
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    {X : ∀ n, ι n → Ω → ℂ} {A : ∀ n, Ω → Matrix (ι n) (ι n) ℂ} {M4 M8 K : ℝ}
    (hd : Summable (fun n ↦ ((Fintype.card (ι n) : ℝ) ^ 2)⁻¹))
    (hpos : ∀ n, 0 < Fintype.card (ι n))
    (hA_meas : ∀ n, AEMeasurable (A n) P)
    (hAX : ∀ n, IndepFun (A n) (fun ω i ↦ X n i ω) P)
    (hA_bound : ∀ n, ∀ᵐ ω ∂P, ‖A n ω‖ ≤ K)
    (hindep : ∀ n, iIndepFun (X n) P) (hmem : ∀ n i, MemLp (X n i) 8 P)
    (hmean : ∀ n i, ∫ ω, X n i ω ∂P = 0)
    (hvar : ∀ n i, ∫ ω, ‖X n i ω‖ ^ 2 ∂P = (Fintype.card (ι n) : ℝ)⁻¹)
    (hm4 : ∀ n i, ∫ ω, ‖X n i ω‖ ^ 4 ∂P ≤ M4 / (Fintype.card (ι n) : ℝ) ^ 2)
    (hm8 : ∀ n i, ∫ ω, ‖X n i ω‖ ^ 8 ∂P ≤ M8 / (Fintype.card (ι n) : ℝ) ^ 4)
    (hM4 : 0 ≤ M4) (hM8 : 0 ≤ M8) (hK : 0 ≤ K) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      star (fun i ↦ X n i ω) ⬝ᵥ (A n ω *ᵥ fun i ↦ X n i ω) -
        ((Fintype.card (ι n) : ℝ)⁻¹ : ℂ) * (A n ω).trace) atTop (𝓝 0) := by
  simp_rw [← Complex.ofReal_inv]
  exact tendsto_ae_zero_of_fourth_moment_summable
    (w := fun n ↦ ((Fintype.card (ι n) : ℝ) ^ 2)⁻¹) (C := 8 * (M8 + 4100 * M4 ^ 2) * K ^ 4) hd
    (fun n ↦ memLp_four_star_dotProduct_mulVec_sub_trace_of_indepFun
      (s := (Fintype.card (ι n) : ℝ)⁻¹)
      (M4 := M4 / (Fintype.card (ι n) : ℝ) ^ 2) (M8 := M8 / (Fintype.card (ι n) : ℝ) ^ 4)
      (K := K) (hA_meas n) (hAX n) (hindep n) (hmem n) (hmean n) (hvar n)
      (hm4 n) (hm8 n) (div_nonneg hM4 (sq_nonneg _))
      (div_nonneg hM8 (pow_nonneg (Nat.cast_nonneg _) 4)) hK (hA_bound n))
    (fun n ↦ trace_lemma_op_arith (Nat.cast_ne_zero.mpr (hpos n).ne')
      (integral_norm_star_dotProduct_mulVec_sub_trace_pow_four_le_of_indepFun
        (s := (Fintype.card (ι n) : ℝ)⁻¹)
        (M4 := M4 / (Fintype.card (ι n) : ℝ) ^ 2) (M8 := M8 / (Fintype.card (ι n) : ℝ) ^ 4)
        (K := K) (hA_meas n) (hAX n) (hindep n) (hmem n) (hmean n) (hvar n)
        (hm4 n) (hm8 n) (div_nonneg hM4 (sq_nonneg _))
        (div_nonneg hM8 (pow_nonneg (Nat.cast_nonneg _) 4)) hK (hA_bound n)))

open scoped Matrix.Norms.L2Operator in
/-- Natural-number `Fin (n + 1)` specialization of
`ProbabilityTheory.tendsto_ae_star_dotProduct_mulVec_sub_normalized_trace`. -/
theorem tendsto_ae_star_dotProduct_mulVec_sub_normalized_trace_nat
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ n, Fin (n + 1) → Ω → ℂ} {A : ∀ n, Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    {M4 M8 K : ℝ}
    (hA_meas : ∀ n, AEMeasurable (A n) P)
    (hAX : ∀ n, IndepFun (A n) (fun ω i ↦ X n i ω) P)
    (hA_bound : ∀ n, ∀ᵐ ω ∂P, ‖A n ω‖ ≤ K)
    (hindep : ∀ n, iIndepFun (X n) P) (hmem : ∀ n i, MemLp (X n i) 8 P)
    (hmean : ∀ n i, ∫ ω, X n i ω ∂P = 0)
    (hvar : ∀ n i, ∫ ω, ‖X n i ω‖ ^ 2 ∂P = ((n + 1 : ℕ) : ℝ)⁻¹)
    (hm4 : ∀ n i, ∫ ω, ‖X n i ω‖ ^ 4 ∂P ≤ M4 / ((n + 1 : ℕ) : ℝ) ^ 2)
    (hm8 : ∀ n i, ∫ ω, ‖X n i ω‖ ^ 8 ∂P ≤ M8 / ((n + 1 : ℕ) : ℝ) ^ 4)
    (hM4 : 0 ≤ M4) (hM8 : 0 ≤ M8) (hK : 0 ≤ K) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      star (fun i ↦ X n i ω) ⬝ᵥ (A n ω *ᵥ fun i ↦ X n i ω) -
        (((n + 1 : ℕ) : ℝ)⁻¹ : ℂ) * (A n ω).trace) atTop (𝓝 0) := by
  have hsum : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    have h2 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [one_div, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h2
  simpa only [Fintype.card_fin] using tendsto_ae_star_dotProduct_mulVec_sub_normalized_trace
    (ι := fun n ↦ Fin (n + 1)) (by simpa only [Fintype.card_fin] using hsum)
    (fun n ↦ by simp) hA_meas hAX hA_bound hindep hmem hmean
    (fun n i ↦ by simpa only [Fintype.card_fin] using hvar n i)
    (fun n i ↦ by simpa only [Fintype.card_fin] using hm4 n i)
    (fun n i ↦ by simpa only [Fintype.card_fin] using hm8 n i) hM4 hM8 hK

end TraceLemmaAS

/-! ### Higher-order proper complex Gaussian moments and Gaussian trace lemma -/

section ComplexGaussianMomentsAndTrace

open TauCeti TauCeti.Probability

private lemma integral_norm_pow_two_mul_sub_properComplexGaussianMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℂ) {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) (i : ι) (k : ℕ) :
    ∫ z, ‖z i - m i‖ ^ (2 * k) ∂properComplexGaussianMeasure m C =
      (Nat.factorial k : ℝ) * (C i i).re ^ k := by
  have hmap := map_norm_sq_sub_eval_properComplexGaussianMeasure m hC i
  have h_pow : ∀ z : ι → ℂ, ‖z i - m i‖ ^ (2 * k) = (‖z i - m i‖ ^ 2) ^ k :=
    fun z ↦ by rw [← pow_mul, mul_comm 2 k]
  simp_rw [h_pow]
  have hmeas_sq : AEMeasurable (fun z : ι → ℂ ↦ ‖z i - m i‖ ^ 2)
      (properComplexGaussianMeasure m C) :=
    (by fun_prop : Measurable fun z : ι → ℂ ↦ ‖z i - m i‖ ^ 2).aemeasurable
  have hI1 :
      ∫ z : ι → ℂ, (fun y : ℝ ↦ y ^ k) (‖z i - m i‖ ^ 2) ∂properComplexGaussianMeasure m C =
        ∫ y : ℝ, y ^ k ∂(properComplexGaussianMeasure m C).map
          (fun z : ι → ℂ ↦ ‖z i - m i‖ ^ 2) :=
    (integral_map hmeas_sq
      (by fun_prop : Continuous fun y : ℝ ↦ y ^ k).aestronglyMeasurable).symm
  have hI2 :
      ∫ y : ℝ, y ^ k ∂(expMeasure 1).map (fun x : ℝ ↦ (C i i).re * x) =
        ∫ x : ℝ, ((C i i).re * x) ^ k ∂expMeasure 1 :=
    integral_map (by fun_prop : Measurable fun x : ℝ ↦ (C i i).re * x).aemeasurable
      (by fun_prop : Continuous fun y : ℝ ↦ y ^ k).aestronglyMeasurable
  change ∫ z : ι → ℂ, (fun y : ℝ ↦ y ^ k) (‖z i - m i‖ ^ 2) ∂properComplexGaussianMeasure m C =
    (Nat.factorial k : ℝ) * (C i i).re ^ k
  rw [hI1, hmap, hI2]
  simp_rw [mul_pow]
  rw [integral_const_mul, integral_pow_expMeasure one_pos k, one_pow, div_one, mul_comm]

/-- Fourth centered moment of a coordinate under `properComplexGaussianMeasure m C`:
`∫ z, ‖z i - m i‖ ^ 4 ∂properComplexGaussianMeasure m C = 2 * (C i i).re ^ 2`. -/
theorem integral_norm_pow_four_sub_properComplexGaussianMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℂ) {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) (i : ι) :
    ∫ z, ‖z i - m i‖ ^ 4 ∂properComplexGaussianMeasure m C = 2 * (C i i).re ^ 2 := by
  simpa using integral_norm_pow_two_mul_sub_properComplexGaussianMeasure m hC i 2

/-- Fourth moment of a coordinate under centered `properComplexGaussianMeasure 0 C`:
`∫ z, ‖z i‖ ^ 4 ∂properComplexGaussianMeasure 0 C = 2 * (C i i).re ^ 2`. -/
theorem integral_norm_pow_four_properComplexGaussianMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i : ι) :
    ∫ z, ‖z i‖ ^ 4 ∂properComplexGaussianMeasure 0 C = 2 * (C i i).re ^ 2 := by
  simpa using integral_norm_pow_four_sub_properComplexGaussianMeasure 0 hC i

/-- Eighth moment of a coordinate under centered `properComplexGaussianMeasure 0 C`:
`∫ z, ‖z i‖ ^ 8 ∂properComplexGaussianMeasure 0 C = 24 * (C i i).re ^ 4`. -/
theorem integral_norm_pow_eight_properComplexGaussianMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i : ι) :
    ∫ z, ‖z i‖ ^ 8 ∂properComplexGaussianMeasure 0 C = 24 * (C i i).re ^ 4 := by
  simpa [show (Nat.factorial 4 : ℝ) = 24 by norm_num] using
    integral_norm_pow_two_mul_sub_properComplexGaussianMeasure (0 : ι → ℂ) hC i 4

/-- Coordinate projections are mutually independent under the isotropic proper complex Gaussian
measure `properComplexGaussianMeasure 0 ((σsq : ℂ) • 1)` for any `0 ≤ σsq`. -/
theorem iIndepFun_eval_properComplexGaussianMeasure_smul_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {σsq : ℝ} (hσ : 0 ≤ σsq) :
    iIndepFun (fun i (z : ι → ℂ) ↦ z i)
      (properComplexGaussianMeasure (0 : ι → ℂ) ((σsq : ℂ) • (1 : Matrix ι ι ℂ))) := by
  let L : Matrix ι ι ℂ := (Real.sqrt σsq : ℂ) • (1 : Matrix ι ι ℂ)
  have hmap :
      (properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)).map (fun z ↦ L *ᵥ z + 0) =
        properComplexGaussianMeasure (0 : ι → ℂ) ((σsq : ℂ) • (1 : Matrix ι ι ℂ)) := by
    rw [map_affine_properComplexGaussianMeasure 0 Matrix.PosSemidef.one L 0,
      Matrix.mulVec_zero, add_zero, Matrix.mul_one]
    congr 1
    have hL : L * Lᴴ = (σsq : ℂ) • (1 : Matrix ι ι ℂ) := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
        Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hσ]
    rw [hL]
  rw [← hmap, properComplexGaussianMeasure_zero_one_eq_pi]
  have hind_pi : iIndepFun (fun i (z : ι → ℂ) ↦ z i)
      (Measure.pi fun _ : ι ↦ stdComplexGaussianMeasure) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hcomp : iIndepFun (fun i (z : ι → ℂ) ↦ (Real.sqrt σsq : ℂ) * z i)
      (Measure.pi fun _ : ι ↦ stdComplexGaussianMeasure) :=
    hind_pi.comp (fun _ w ↦ (Real.sqrt σsq : ℂ) * w) (fun _ ↦ by fun_prop)
  have hmap_eq : (fun z : ι → ℂ ↦ L *ᵥ z + 0) = fun z i ↦ (Real.sqrt σsq : ℂ) * z i := by
    ext z i; dsimp only [L]
    rw [add_zero, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  let g : (ι → ℂ) → (ι → ℂ) := fun z i ↦ (Real.sqrt σsq : ℂ) * z i
  have hmeas_g : Measurable g := by fun_prop
  rw [hmap_eq]
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun s S hS ↦ ?_
  have hpre_all : g ⁻¹' (⋂ i ∈ s, (fun z : ι → ℂ ↦ z i) ⁻¹' S i) =
      ⋂ i ∈ s, (fun z : ι → ℂ ↦ (Real.sqrt σsq : ℂ) * z i) ⁻¹' S i := by
    ext z; simp [g]
  have hm_all : MeasurableSet (⋂ i ∈ s, (fun z : ι → ℂ ↦ z i) ⁻¹' S i) :=
    Finset.measurableSet_biInter s fun i hi ↦ (measurable_pi_apply i) (hS i hi)
  rw [Measure.map_apply hmeas_g hm_all, hpre_all]
  have h_each : ∀ i ∈ s,
      ((Measure.pi fun _ : ι ↦ stdComplexGaussianMeasure).map g)
        ((fun z : ι → ℂ ↦ z i) ⁻¹' S i) =
      (Measure.pi fun _ : ι ↦ stdComplexGaussianMeasure)
        ((fun z : ι → ℂ ↦ (Real.sqrt σsq : ℂ) * z i) ⁻¹' S i) := fun i hi ↦ by
    rw [Measure.map_apply hmeas_g ((measurable_pi_apply i) (hS i hi))]
    rfl
  rw [Finset.prod_congr rfl h_each]
  exact iIndepFun_iff_measure_inter_preimage_eq_mul.mp hcomp s hS

/-- If `X : Ω → ι → ℂ` has law `properComplexGaussianMeasure 0 ((σsq : ℂ) • 1)` with `0 ≤ σsq`,
then its coordinates `fun i ω ↦ X ω i` are mutually independent under `P`. -/
theorem hasLaw_iIndepFun_eval_properComplexGaussianMeasure_smul_one
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {σsq : ℝ} (hσ : 0 ≤ σsq) {X : Ω → ι → ℂ}
    (hX : HasLaw X (properComplexGaussianMeasure (0 : ι → ℂ) ((σsq : ℂ) • (1 : Matrix ι ι ℂ)))
      P) :
    iIndepFun (fun i ω ↦ X ω i) P := by
  have hind := iIndepFun_eval_properComplexGaussianMeasure_smul_one (ι := ι) hσ
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun s S hS ↦ ?_
  have hpre :
      (⋂ i ∈ s, (fun ω ↦ X ω i) ⁻¹' S i) =
        X ⁻¹' (⋂ i ∈ s, (fun z : ι → ℂ ↦ z i) ⁻¹' S i) := by
    ext ω; simp
  have hm_pre (i : ι) (hi : i ∈ s) :
      MeasurableSet ((fun z : ι → ℂ ↦ z i) ⁻¹' S i) := (measurable_pi_apply i) (hS i hi)
  have hm_inter : MeasurableSet (⋂ i ∈ s, (fun z : ι → ℂ ↦ z i) ⁻¹' S i) :=
    Finset.measurableSet_biInter s hm_pre
  have hL : P (⋂ i ∈ s, (fun ω ↦ X ω i) ⁻¹' S i) =
      (properComplexGaussianMeasure (0 : ι → ℂ) ((σsq : ℂ) • (1 : Matrix ι ι ℂ)))
        (⋂ i ∈ s, (fun z : ι → ℂ ↦ z i) ⁻¹' S i) := by
    have hmap_inter := Measure.map_apply_of_aemeasurable hX.aemeasurable hm_inter
    rw [hX.map_eq] at hmap_inter
    rw [hpre, ← hmap_inter]
  have hR : ∏ i ∈ s, P ((fun ω ↦ X ω i) ⁻¹' S i) =
      ∏ i ∈ s, (properComplexGaussianMeasure (0 : ι → ℂ) ((σsq : ℂ) • (1 : Matrix ι ι ℂ)))
        ((fun z : ι → ℂ ↦ z i) ⁻¹' S i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hmap_i := Measure.map_apply_of_aemeasurable hX.aemeasurable (hm_pre i hi)
    rw [hX.map_eq] at hmap_i
    rw [show (fun ω ↦ X ω i) ⁻¹' S i = X ⁻¹' ((fun z : ι → ℂ ↦ z i) ⁻¹' S i) from rfl,
      ← hmap_i]
  rw [hL, hR]
  exact iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind s hS

private lemma properComplexGaussian_coord_moments
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {X : Ω → ι → ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hX : HasLaw X (properComplexGaussianMeasure (0 : ι → ℂ) ((s : ℂ) • (1 : Matrix ι ι ℂ))) P) :
    iIndepFun (fun i ω ↦ X ω i) P ∧
      (∀ i, MemLp (fun ω ↦ X ω i) 8 P) ∧
      (∀ i, ∫ ω, X ω i ∂P = 0) ∧
      (∀ i, ∫ ω, ‖X ω i‖ ^ 2 ∂P = s) ∧
      (∀ i, ∫ ω, ‖X ω i‖ ^ 4 ∂P ≤ 2 * s ^ 2) ∧
      (∀ i, ∫ ω, ‖X ω i‖ ^ 8 ∂P ≤ 24 * s ^ 4) := by
  let μ := properComplexGaussianMeasure (0 : ι → ℂ) ((s : ℂ) • (1 : Matrix ι ι ℂ))
  have hC : ((s : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
    rw [show ((s : ℂ) • (1 : Matrix ι ι ℂ)) = s • (1 : Matrix ι ι ℂ) by
      ext i j; simp [Complex.real_smul]]
    exact Matrix.PosSemidef.one.smul hs
  have hdiag (i : ι) : (((s : ℂ) • (1 : Matrix ι ι ℂ)) i i).re = s := by simp
  refine ⟨hasLaw_iIndepFun_eval_properComplexGaussianMeasure_smul_one hs hX, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
      hX.aemeasurable).mp (hX.map_eq ▸
        memLp_apply_properComplexGaussianMeasure 0 _ i 8 (by norm_num))
  · intro i
    have hint : Integrable (fun z : ι → ℂ ↦ z) μ := by
      have hm (j : ι) := (memLp_apply_properComplexGaussianMeasure
        (0 : ι → ℂ) ((s : ℂ) • 1) j 1 (by norm_num)).integrable (by norm_num)
      exact integrable_pi_iff.mpr hm
    have hproj :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).integral_comp_comm hint
    simp only [ContinuousLinearMap.proj_apply] at hproj
    have hI := (integral_map hX.aemeasurable (measurable_pi_apply i).aestronglyMeasurable).symm
    rw [hX.map_eq] at hI
    change ∫ ω, (fun z : ι → ℂ ↦ z i) (X ω) ∂P = 0
    rw [hI, hproj, integral_id_properComplexGaussianMeasure, Pi.zero_apply]
  · intro i
    have hI := (integral_map hX.aemeasurable
      (by fun_prop : Continuous fun z : ι → ℂ ↦ ‖z i‖ ^ 2).aestronglyMeasurable).symm
    rw [hX.map_eq] at hI
    change ∫ ω, (fun z : ι → ℂ ↦ ‖z i‖ ^ 2) (X ω) ∂P = s
    rw [hI, show (fun z : ι → ℂ ↦ ‖z i‖ ^ 2) = fun z ↦ ‖z i - (0 : ι → ℂ) i‖ ^ 2 by simp,
      integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hC i, hdiag]
  · intro i
    have hI := (integral_map hX.aemeasurable
      (by fun_prop : Continuous fun z : ι → ℂ ↦ ‖z i‖ ^ 4).aestronglyMeasurable).symm
    rw [hX.map_eq] at hI
    change ∫ ω, (fun z : ι → ℂ ↦ ‖z i‖ ^ 4) (X ω) ∂P ≤ 2 * s ^ 2
    rw [hI, integral_norm_pow_four_properComplexGaussianMeasure hC i, hdiag]
  · intro i
    have hI := (integral_map hX.aemeasurable
      (by fun_prop : Continuous fun z : ι → ℂ ↦ ‖z i‖ ^ 8).aestronglyMeasurable).symm
    rw [hX.map_eq] at hI
    change ∫ ω, (fun z : ι → ℂ ↦ ‖z i‖ ^ 8) (X ω) ∂P ≤ 24 * s ^ 4
    rw [hI, integral_norm_pow_eight_properComplexGaussianMeasure hC i, hdiag]

/-- **Proper complex Gaussian trace convergence for `L⁴`-Frobenius random matrices.**
For `X n ~ CN(0, N⁻¹ I)` and independent random matrices `A n` whose normalized fourth Frobenius
moments `w n` are summable, `star (X n) ⬝ᵥ (A n *ᵥ X n) - N⁻¹ * (A n).trace → 0` a.s. -/
theorem tendsto_ae_star_dotProduct_mulVec_sub_trace_properComplexGaussian_sumSq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    {X : ∀ n, Ω → ι n → ℂ} {A : ∀ n, Ω → Matrix (ι n) (ι n) ℂ} {K : ℝ} {w : ℕ → ℝ}
    (hw : Summable w) (hpos : ∀ n, 0 < Fintype.card (ι n))
    (hA_meas : ∀ n, AEMeasurable (A n) P)
    (hAX : ∀ n, IndepFun (A n) (X n) P)
    (hA_int : ∀ n, Integrable (fun ω ↦ (∑ i, ∑ j, ‖A n ω i j‖ ^ 2) ^ 2) P)
    (hA_bound : ∀ n, ∫ ω, (∑ i, ∑ j, ‖A n ω i j‖ ^ 2) ^ 2 ∂P ≤
      K * (Fintype.card (ι n) : ℝ) ^ 4 * w n)
    (hX_law : ∀ n, HasLaw (X n) (properComplexGaussianMeasure (0 : ι n → ℂ)
      ((Complex.ofReal (Fintype.card (ι n) : ℝ)⁻¹) • (1 : Matrix (ι n) (ι n) ℂ))) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      star (X n ω) ⬝ᵥ (A n ω *ᵥ X n ω) -
        ((Fintype.card (ι n) : ℝ)⁻¹ : ℂ) * (A n ω).trace) atTop (𝓝 0) := by
  have hmom (n : ℕ) := properComplexGaussian_coord_moments
    (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card (ι n)))) (hX_law n)
  exact tendsto_ae_star_dotProduct_mulVec_sub_normalized_trace_sumSq (M4 := 2) (M8 := 24)
    hw hpos hA_meas hAX hA_int hA_bound (fun n ↦ (hmom n).1) (fun n ↦ (hmom n).2.1)
    (fun n ↦ (hmom n).2.2.1) (fun n ↦ (hmom n).2.2.2.1)
    (fun n i ↦ ((hmom n).2.2.2.2.1 i).trans_eq (by rw [inv_pow]; ring))
    (fun n i ↦ ((hmom n).2.2.2.2.2 i).trans_eq (by rw [inv_pow]; ring))
    (by norm_num) (by norm_num)

open scoped Matrix.Norms.L2Operator in
/-- **Proper complex Gaussian trace lemma.** For `X n ~ CN(0, N⁻¹ I)` with summable `(N n)⁻²`
and independent uniformly operator-bounded random matrices `A n` (`‖A n‖ ≤ K` a.e.),
`star (X n) ⬝ᵥ (A n *ᵥ X n) - N⁻¹ * (A n).trace → 0` almost surely. -/
theorem tendsto_ae_star_dotProduct_mulVec_sub_trace_properComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    {X : ∀ n, Ω → ι n → ℂ} {A : ∀ n, Ω → Matrix (ι n) (ι n) ℂ} {K : ℝ}
    (hd : Summable (fun n ↦ ((Fintype.card (ι n) : ℝ) ^ 2)⁻¹))
    (hpos : ∀ n, 0 < Fintype.card (ι n))
    (hA_meas : ∀ n, AEMeasurable (A n) P)
    (hAX : ∀ n, IndepFun (A n) (X n) P)
    (hA_bound : ∀ n, ∀ᵐ ω ∂P, ‖A n ω‖ ≤ K)
    (hX_law : ∀ n, HasLaw (X n) (properComplexGaussianMeasure (0 : ι n → ℂ)
      ((Complex.ofReal (Fintype.card (ι n) : ℝ)⁻¹) • (1 : Matrix (ι n) (ι n) ℂ))) P)
    (hK : 0 ≤ K) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      star (X n ω) ⬝ᵥ (A n ω *ᵥ X n ω) -
        ((Fintype.card (ι n) : ℝ)⁻¹ : ℂ) * (A n ω).trace) atTop (𝓝 0) := by
  have hmom (n : ℕ) := properComplexGaussian_coord_moments
    (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card (ι n)))) (hX_law n)
  exact tendsto_ae_star_dotProduct_mulVec_sub_normalized_trace (M4 := 2) (M8 := 24)
    hd hpos hA_meas hAX hA_bound (fun n ↦ (hmom n).1) (fun n ↦ (hmom n).2.1)
    (fun n ↦ (hmom n).2.2.1) (fun n ↦ (hmom n).2.2.2.1)
    (fun n i ↦ ((hmom n).2.2.2.2.1 i).trans_eq (by rw [inv_pow]; ring))
    (fun n i ↦ ((hmom n).2.2.2.2.2 i).trans_eq (by rw [inv_pow]; ring))
    (by norm_num) (by norm_num) hK

end ComplexGaussianMomentsAndTrace

/-! ### Non-vacuity witness and missing-moment sharpness counterexample -/

section Witnesses

open TauCeti TauCeti.Probability
open scoped Matrix.Norms.L2Operator

/-- **Non-vacuity witness for the complex Gaussian trace lemma.** On the product space of
independent `CN(0, (n + 1)⁻¹ I)` vectors `X n : Fin (n + 1) → ℂ` and the non-scalar deterministic
diagonal matrices `A n = diag (fun i ↦ if i.1 % 2 = 0 then 2 else 1)`, every hypothesis of
`tendsto_ae_star_dotProduct_mulVec_sub_trace_properComplexGaussian` holds jointly and
`star (X n) ⬝ᵥ (A n *ᵥ X n) - (n + 1)⁻¹ * (A n).trace → 0` almost surely. -/
theorem exists_properComplexGaussian_trace_lemma_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ∀ n, Ω → Fin (n + 1) → ℂ) (A : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      (∀ n, HasLaw (X n) (properComplexGaussianMeasure (0 : Fin (n + 1) → ℂ)
        ((Complex.ofReal ((n + 1 : ℕ) : ℝ)⁻¹) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))) P) ∧
      (∀ n, ‖A n‖ = 2) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦
        star (X n ω) ⬝ᵥ (A n *ᵥ X n ω) -
          (((n + 1 : ℕ) : ℝ)⁻¹ : ℂ) * (A n).trace) atTop (𝓝 0) := by
  let Ω := ∀ n : ℕ, Fin (n + 1) → ℂ
  let μ : ∀ n : ℕ, Measure (Fin (n + 1) → ℂ) := fun n ↦
    properComplexGaussianMeasure (0 : Fin (n + 1) → ℂ)
      ((Complex.ofReal ((n + 1 : ℕ) : ℝ)⁻¹) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
  let P : Measure Ω := Measure.infinitePi μ
  let X : ∀ n, Ω → Fin (n + 1) → ℂ := fun n ω ↦ ω n
  let A : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun n ↦
    Matrix.diagonal (fun i : Fin (n + 1) ↦ if i.val % 2 = 0 then (2 : ℂ) else 1)
  have hlaw : ∀ n, HasLaw (X n) (μ n) P := fun n ↦
    ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval μ n⟩
  have hnorm : ∀ n, ‖A n‖ = 2 := by
    intro n
    dsimp only [A]
    rw [Matrix.l2_opNorm_diagonal, Pi.norm_def]
    have hle : Finset.univ.sup (fun i : Fin (n + 1) ↦
        ‖if i.val % 2 = 0 then (2 : ℂ) else 1‖₊) = 2 := by
      refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
      · split_ifs <;> norm_num
      · refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (0 : Fin (n + 1))))
        simp
    exact congrArg NNReal.toReal hle
  have hsum : Summable (fun n : ℕ ↦ ((Fintype.card (Fin (n + 1)) : ℝ) ^ 2)⁻¹) := by
    have h2 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [Fintype.card_fin, one_div, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr h2
  have hind (n : ℕ) : IndepFun (fun _ : Ω ↦ A n) (X n) P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    by_cases hs : A n ∈ s
    · simp [hs]
    · simp [hs]
  have hae := tendsto_ae_star_dotProduct_mulVec_sub_trace_properComplexGaussian
    (ι := fun n ↦ Fin (n + 1)) (X := X) (A := fun n _ ↦ A n) (K := 2)
    hsum (fun _ ↦ by simp) (fun _ ↦ aemeasurable_const) hind
    (fun n ↦ .of_forall fun _ ↦ (hnorm n).le)
    (fun n ↦ by simpa only [Fintype.card_fin] using hlaw n)
    (by norm_num)
  exact ⟨Ω, inferInstance, P, inferInstance, X, A, hlaw, hnorm,
    by simpa only [Fintype.card_fin] using hae⟩

private noncomputable def counterexampleRowPMF (n : ℕ) : PMF (Fin 3) :=
  let h1 : (0 : ℝ) ≤ 1 - ((n + 1 : ℕ) : ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by norm_cast; omega))
  let pfun : Fin 3 → ℝ≥0∞ := fun k ↦
    match k with
    | 0 => ENNReal.ofReal ((2 * ((n + 1 : ℕ) : ℝ))⁻¹)
    | 1 => ENNReal.ofReal (1 - ((n + 1 : ℕ) : ℝ)⁻¹)
    | 2 => ENNReal.ofReal ((2 * ((n + 1 : ℕ) : ℝ))⁻¹)
  PMF.ofFintype pfun (by
    rw [Fin.sum_univ_three]
    dsimp only [pfun]
    rw [← ENNReal.ofReal_add (by positivity) h1,
      ← ENNReal.ofReal_add (add_nonneg (by positivity) h1) (by positivity)]
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hsum : (2 * ((n + 1 : ℕ) : ℝ))⁻¹ + (1 - ((n + 1 : ℕ) : ℝ)⁻¹) +
        (2 * ((n + 1 : ℕ) : ℝ))⁻¹ = 1 := by
      field_simp [hn]; ring
    rw [hsum, ENNReal.ofReal_one])

private lemma counterexampleRowMeasure_real (n : ℕ) (k : Fin 3) :
    (counterexampleRowPMF n).toMeasure.real {k} =
      match k with
      | 0 => (2 * ((n + 1 : ℕ) : ℝ))⁻¹
      | 1 => 1 - ((n + 1 : ℕ) : ℝ)⁻¹
      | 2 => (2 * ((n + 1 : ℕ) : ℝ))⁻¹ := by
  have h1 : (0 : ℝ) ≤ 1 - ((n + 1 : ℕ) : ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by norm_cast; omega))
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k),
    counterexampleRowPMF, PMF.ofFintype_apply]
  fin_cases k
  · exact ENNReal.toReal_ofReal (by positivity)
  · exact ENNReal.toReal_ofReal h1
  · exact ENNReal.toReal_ofReal (by positivity)

private lemma counterexample_row_iIndepFun (μRow : ℕ → Measure (Fin 3))
    [∀ n, IsProbabilityMeasure (μRow n)] (val : Fin 3 → ℂ) (n : ℕ) :
    iIndepFun (fun (i : Fin (n + 1)) (ω : ∀ m : ℕ, Fin (m + 1) → Fin 3) ↦ val (ω n i))
      (Measure.infinitePi (fun m ↦ Measure.pi fun _ : Fin (m + 1) ↦ μRow m)) := by
  let P : Measure (∀ m : ℕ, Fin (m + 1) → Fin 3) :=
    Measure.infinitePi (fun m ↦ Measure.pi fun _ : Fin (m + 1) ↦ μRow m)
  have hind_coord : iIndepFun (fun i (r : Fin (n + 1) → Fin 3) ↦ r i)
      (Measure.pi fun _ : Fin (n + 1) ↦ μRow n) := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hmap : P.map (fun ω ↦ ω n) = Measure.pi fun _ : Fin (n + 1) ↦ μRow n :=
    Measure.infinitePi_map_eval (fun m ↦ Measure.pi fun _ : Fin (m + 1) ↦ μRow m) n
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun s S hS ↦ ?_
  have hmeas_n : Measurable (fun ω : ∀ m : ℕ, Fin (m + 1) → Fin 3 ↦ ω n) := measurable_pi_apply n
  have hpre : (⋂ i ∈ s, (fun ω ↦ val (ω n i)) ⁻¹' S i) =
      (fun ω : ∀ m : ℕ, Fin (m + 1) → Fin 3 ↦ ω n) ⁻¹'
        (⋂ i ∈ s, (fun r : Fin (n + 1) → Fin 3 ↦ val (r i)) ⁻¹' S i) := by
    ext ω; simp
  have hcomp : iIndepFun (fun i (r : Fin (n + 1) → Fin 3) ↦ val (r i))
      (Measure.pi fun _ : Fin (n + 1) ↦ μRow n) :=
    hind_coord.comp (fun _ ↦ val) (fun _ ↦ Measurable.of_discrete)
  have hm_pre (i : Fin (n + 1)) (hi : i ∈ s) :
      MeasurableSet ((fun r : Fin (n + 1) → Fin 3 ↦ val (r i)) ⁻¹' S i) :=
    ((Measurable.of_discrete (f := val)).comp (measurable_pi_apply i)) (hS i hi)
  have hm_inter :
      MeasurableSet (⋂ i ∈ s, (fun r : Fin (n + 1) → Fin 3 ↦ val (r i)) ⁻¹' S i) :=
    Finset.measurableSet_biInter s hm_pre
  have hmap_inter := Measure.map_apply (μ := P) hmeas_n hm_inter
  rw [hmap] at hmap_inter
  rw [hpre, ← hmap_inter]
  have h_each : ∀ i ∈ s,
      P ((fun ω ↦ val (ω n i)) ⁻¹' S i) =
        (Measure.pi fun _ : Fin (n + 1) ↦ μRow n)
          ((fun r : Fin (n + 1) → Fin 3 ↦ val (r i)) ⁻¹' S i) := fun i hi ↦ by
    have hmap_i := Measure.map_apply (μ := P) hmeas_n (hm_pre i hi)
    rw [hmap] at hmap_i
    rw [show (fun ω : ∀ m : ℕ, Fin (m + 1) → Fin 3 ↦ val (ω n i)) ⁻¹' S i =
        (fun ω : ∀ m : ℕ, Fin (m + 1) → Fin 3 ↦ ω n) ⁻¹'
          ((fun r : Fin (n + 1) → Fin 3 ↦ val (r i)) ⁻¹' S i) from rfl, ← hmap_i]
  rw [Finset.prod_congr rfl h_each]
  exact iIndepFun_iff_measure_inter_preimage_eq_mul.mp hcomp s hS

private lemma counterexample_limsup_all_one :
    let μRow : ℕ → Measure (Fin 3) := fun n ↦ (counterexampleRowPMF n).toMeasure
    let Ω := ∀ n : ℕ, Fin (n + 1) → Fin 3
    let P : Measure Ω := Measure.infinitePi (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μRow n)
    let E : ℕ → Set Ω := fun n ↦ {ω | ∀ i : Fin (n + 1), ω n i = 1}
    P (limsup E atTop) = 1 := by
  intro μRow Ω P E
  have hμRow : ∀ n, IsProbabilityMeasure (μRow n) := fun n ↦ PMF.toMeasure.isProbabilityMeasure _
  have hmS (k : ℕ) : MeasurableSet {r : Fin (k + 1) → Fin 3 | ∀ i, r i = 1} := by
    rw [show {r : Fin (k + 1) → Fin 3 | ∀ i, r i = 1} =
        ⋂ i : Fin (k + 1), (fun r : Fin (k + 1) → Fin 3 ↦ r i) ⁻¹' {1} by ext r; simp]
    exact MeasurableSet.iInter fun i ↦ (measurableSet_singleton 1).preimage (measurable_pi_apply i)
  have hE_meas (n : ℕ) : MeasurableSet (E n) := (hmS n).preimage (measurable_pi_apply n)
  have hE_indep : Pairwise (fun m n ↦ IndepSet (E m) (E n) P) := by
    have hind_rows : iIndepFun (fun n (ω : Ω) ↦ ω n) P := iIndepFun_infinitePi fun _ ↦ measurable_id
    intro m n hmn
    exact (hind_rows.indepFun hmn).indepSet_of_measurableSet ⟨_, hmS m, rfl⟩ ⟨_, hmS n, rfl⟩
  have hE_prob (n : ℕ) : P.real (E n) = (1 - ((n + 1 : ℕ) : ℝ)⁻¹) ^ (n + 1) := by
    have hmap : P.map (fun ω ↦ ω n) = Measure.pi fun _ : Fin (n + 1) ↦ μRow n :=
      Measure.infinitePi_map_eval (fun m ↦ Measure.pi fun _ : Fin (m + 1) ↦ μRow m) n
    rw [measureReal_def, show E n = (fun ω : Ω ↦ ω n) ⁻¹' {r | ∀ i, r i = 1} from rfl,
      ← Measure.map_apply (measurable_pi_apply n) (hmS n), hmap,
      show {r : Fin (n + 1) → Fin 3 | ∀ i, r i = 1} =
        Set.univ.pi (fun _ : Fin (n + 1) ↦ ({1} : Set (Fin 3))) by ext r; simp,
      Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
      ← measureReal_def, μRow, counterexampleRowMeasure_real n 1]
  have htend : Tendsto (fun n : ℕ ↦ P.real (E n)) atTop (𝓝 (Real.exp (-1))) := by
    refine ((Real.tendsto_one_add_div_pow_exp (-1)).comp
      (tendsto_add_atTop_nat 1)).congr' (.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hE_prob n, neg_div, one_div, ← sub_eq_add_neg]
  have hexp_pos : (1 / 4 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg]
    exact (one_div_lt_one_div_of_lt (Real.exp_pos 1)
      (Real.exp_one_lt_d9.trans (by norm_num))).trans_eq (by norm_num)
  have hev : ∀ᶠ n in atTop, (1 / 4 : ℝ) ≤ P.real (E n) :=
    (htend.eventually (lt_mem_nhds hexp_pos)).mono fun _ h ↦ h.le
  have h_not_sum : ¬ Summable (fun n ↦ P.real (E n)) := fun hs ↦
    absurd (ge_of_tendsto hs.tendsto_atTop_zero hev) (by norm_num)
  exact measure_limsup_eq_one_of_pairwise_indepSet_of_not_summable hE_meas hE_indep h_not_sum

/-- **Sharpness counterexample without higher moments.** There exist a probability space `(Ω, P)`,
an independent-across-entries array `X n i` with `E[X n i] = 0` and `E[‖X n i‖²] = (n + 1)⁻¹`,
and `A n = 1` (`‖A n‖ = 1`), for which `star (X n) ⬝ᵥ (A n *ᵥ X n) - (n + 1)⁻¹ * (A n).trace`
fails to converge to `0` almost surely (in fact fails to converge on a set of measure `1`). -/
theorem exists_missing_moment_trace_lemma_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ∀ n, Fin (n + 1) → Ω → ℂ) (A : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      (∀ n, iIndepFun (X n) P) ∧
      (∀ n i, MemLp (X n i) 2 P) ∧
      (∀ n i, ∫ ω, X n i ω ∂P = 0) ∧
      (∀ n i, ∫ ω, ‖X n i ω‖ ^ 2 ∂P = ((n + 1 : ℕ) : ℝ)⁻¹) ∧
      (∀ n, ‖A n‖ = 1) ∧
      ¬ ∀ᵐ ω ∂P, Tendsto (fun n ↦
        star (fun i ↦ X n i ω) ⬝ᵥ (A n *ᵥ fun i ↦ X n i ω) -
          (((n + 1 : ℕ) : ℝ)⁻¹ : ℂ) * (A n).trace) atTop (𝓝 0) := by
  let μRow : ℕ → Measure (Fin 3) := fun n ↦ (counterexampleRowPMF n).toMeasure
  have hμRow : ∀ n, IsProbabilityMeasure (μRow n) := fun n ↦ PMF.toMeasure.isProbabilityMeasure _
  let Ω := ∀ n : ℕ, Fin (n + 1) → Fin 3
  let P : Measure Ω := Measure.infinitePi (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μRow n)
  let val : Fin 3 → ℂ := ![(-1 : ℂ), 0, 1]
  let X : ∀ n, Fin (n + 1) → Ω → ℂ := fun n i ω ↦ val (ω n i)
  let A : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun _ ↦ 1
  have hmap_coord (n : ℕ) (i : Fin (n + 1)) :
      P.map (fun ω ↦ ω n i) = μRow n := by
    rw [show (fun ω : Ω ↦ ω n i) = (fun r : Fin (n + 1) → Fin 3 ↦ r i) ∘ (fun ω ↦ ω n) from rfl,
      ← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply n),
      Measure.infinitePi_map_eval (fun k ↦ Measure.pi fun _ : Fin (k + 1) ↦ μRow k) n,
      (MeasureTheory.measurePreserving_eval _ i).map_eq]
  refine ⟨Ω, inferInstance, P, inferInstance, X, A,
    fun n ↦ counterexample_row_iIndepFun μRow val n, ?_, ?_, ?_, fun _ ↦ Matrix.l2_opNorm_one, ?_⟩
  · intro n i
    have hmeas : Measurable (X n i) := (Measurable.of_discrete (f := val)).comp
      ((measurable_pi_apply i).comp (measurable_pi_apply n))
    have hle : ∀ k : Fin 3, ‖val k‖ ≤ 1 := fun k ↦ by fin_cases k <;> simp [val]
    exact MemLp.of_bound hmeas.aestronglyMeasurable 1 (.of_forall fun ω ↦ hle (ω n i))
  · intro n i
    have hmeas_i : Measurable (fun ω : Ω ↦ ω n i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply n)
    have hI := (integral_map (hmeas_i.aemeasurable : AEMeasurable (fun ω : Ω ↦ ω n i) P)
      (Measurable.of_discrete (f := val)).aestronglyMeasurable).symm
    rw [hmap_coord n i] at hI
    change ∫ ω, val ((fun ω : Ω ↦ ω n i) ω) ∂P = 0
    rw [hI, integral_fintype Integrable.of_finite, Fin.sum_univ_three]
    rw [counterexampleRowMeasure_real n 0, counterexampleRowMeasure_real n 1,
      counterexampleRowMeasure_real n 2]
    dsimp only [val]; simp
  · intro n i
    have hmeas_i : Measurable (fun ω : Ω ↦ ω n i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply n)
    have hI := (integral_map (hmeas_i.aemeasurable : AEMeasurable (fun ω : Ω ↦ ω n i) P)
      (Measurable.of_discrete (f := fun k ↦ ‖val k‖ ^ 2)).aestronglyMeasurable).symm
    rw [hmap_coord n i] at hI
    change ∫ ω, (fun k : Fin 3 ↦ ‖val k‖ ^ 2) ((fun ω : Ω ↦ ω n i) ω) ∂P = ((n + 1 : ℕ) : ℝ)⁻¹
    rw [hI, integral_fintype Integrable.of_finite, Fin.sum_univ_three]
    rw [counterexampleRowMeasure_real n 0, counterexampleRowMeasure_real n 1,
      counterexampleRowMeasure_real n 2]
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    simp only [val, Matrix.cons_val_zero, norm_neg, norm_one, one_pow, smul_eq_mul, mul_one,
      Matrix.cons_val_one, Matrix.head_cons, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero, Matrix.cons_val_two, Matrix.tail_cons]
    field_simp [hn]; ring
  · intro h_ae
    let E : ℕ → Set Ω := fun n ↦ {ω | ∀ i : Fin (n + 1), ω n i = 1}
    have h_bc : P (limsup E atTop) = 1 := counterexample_limsup_all_one
    have h_nonempty : (limsup E atTop ∩ {ω | Tendsto (fun n ↦
        star (fun i ↦ X n i ω) ⬝ᵥ (A n *ᵥ fun i ↦ X n i ω) -
          (((n + 1 : ℕ) : ℝ)⁻¹ : ℂ) * (A n).trace) atTop (𝓝 0)}).Nonempty := by
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty] at h_empty
      have h_sub : limsup E atTop ⊆ {ω | Tendsto (fun n ↦
          star (fun i ↦ X n i ω) ⬝ᵥ (A n *ᵥ fun i ↦ X n i ω) -
            (((n + 1 : ℕ) : ℝ)⁻¹ : ℂ) * (A n).trace) atTop (𝓝 0)}ᶜ :=
        fun ω hω hω' ↦ Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr h_empty) hω hω'
      have h1 : P (limsup E atTop) ≤ 0 := (measure_mono h_sub).trans_eq (ae_iff.mp h_ae)
      have hbot : (1 : ℝ≥0∞) ≤ 0 := h_bc ▸ h1
      norm_num at hbot
    rcases h_nonempty with ⟨ω, hω_lim, hω_ten⟩
    have h_freq : ∃ᶠ n in atTop, ω ∈ E n := by
      rw [limsup_eq_iInf_iSup_of_nat] at hω_lim
      simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion] at hω_lim
      exact frequently_atTop.mpr fun a ↦ by obtain ⟨b, hb, hmem⟩ := hω_lim a; exact ⟨b, hb, hmem⟩
    have h_zero : Tendsto (fun n ↦ ‖star (fun i ↦ X n i ω) ⬝ᵥ (A n *ᵥ fun i ↦ X n i ω) -
        (((n + 1 : ℕ) : ℝ)⁻¹ : ℂ) * (A n).trace‖) atTop (𝓝 0) := by
      simpa using hω_ten.norm
    rcases (h_freq.and_eventually (h_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
      ).exists with ⟨n, hnE, hn_lt⟩
    have hval1 : ‖star (fun i ↦ X n i ω) ⬝ᵥ (A n *ᵥ fun i ↦ X n i ω) -
        (((n + 1 : ℕ) : ℝ)⁻¹ : ℂ) * (A n).trace‖ = 1 := by
      have hX0 : ∀ i, X n i ω = 0 := fun i ↦ by dsimp only [X, val]; rw [hnE i]; simp
      have htr : (((n + 1 : ℕ) : ℝ)⁻¹ : ℂ) * (A n).trace = 1 := by
        dsimp only [A]; rw [Matrix.trace_one, Fintype.card_fin]
        exact inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n)
      have hquad : star (fun i ↦ X n i ω) ⬝ᵥ (A n *ᵥ fun i ↦ X n i ω) = 0 := by
        simp [dotProduct, hX0]
      rw [hquad, zero_sub, norm_neg, htr, norm_one]
    linarith

end Witnesses

end ProbabilityTheory
