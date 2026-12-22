module

public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import PaperLib.Statistics.Nonparametric.SampleMedian
public import PaperLib.Statistics.Sufficiency.CochranSampleMean

import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration

/-!
# Finite-Sample Moments of Unbiased Sample Variance, Control Variates, and $L^1$ Median Optimality

Establishes exact finite-sample moment identities for `ProbabilityTheory.unbiasedSampleVariance`,
general $L^2(P)$ linear control-variate variance minimization, and $L^1$-optimality of
`ProbabilityTheory.centralSampleMedian` under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.unbiasedSampleVariance_eq_sampleSumSqDev_div`,
  `ProbabilityTheory.unbiasedSampleVariance_sub_const`,
  `ProbabilityTheory.unbiasedSampleVariance_eq_diag_sub_offDiag`: bridge between
  `ProbabilityTheory.unbiasedSampleVariance` and `ProbabilityTheory.sampleSumSqDev`,
  constant-subtraction invariance, and orthogonal diagonal-minus-off-diagonal decomposition for
  $2 \le |\iota|$.
- `ProbabilityTheory.memLp_sampleMean`, `ProbabilityTheory.memLp_sampleMean_four`,
  `ProbabilityTheory.memLp_unbiasedSampleVariance_two`, `ProbabilityTheory.integral_sampleMean`,
  `ProbabilityTheory.variance_sampleMean`,
  `ProbabilityTheory.covariance_sampleMean_unbiasedSampleVariance`,
  `ProbabilityTheory.variance_unbiasedSampleVariance_eq_var_sq_add`,
  `ProbabilityTheory.variance_unbiasedSampleVariance`,
  `ProbabilityTheory.variance_unbiasedSampleVariance_pos`,
  `ProbabilityTheory.sub_mul_variance_sq_pos`: finite-sample $L^p$ regularity, exact covariance
  $\mu_3 / |\iota|$, fourth-moment and orthogonal-sum variance formulas, and strict positivity of
  $\mathrm{Var}(S^2)$ and $\mu_4 - \frac{|\iota| - 3}{|\iota| - 1}\sigma^4$ for $2 \le |\iota|$
  and $\sigma^2 > 0$.
- `ProbabilityTheory.variance_add_const_mul`, `ProbabilityTheory.covariance_add_const_mul_right`,
  `ProbabilityTheory.hasDerivAt_variance_add_const_mul`,
  `ProbabilityTheory.variance_add_const_mul_eq_min_add_sq`,
  `ProbabilityTheory.variance_add_opt_mul_le_of_memLp`,
  `ProbabilityTheory.variance_add_const_mul_eq_min_iff`,
  `ProbabilityTheory.covariance_add_const_mul_eq_zero_iff`,
  `ProbabilityTheory.covariance_add_opt_mul_eq_zero`,
  `ProbabilityTheory.variance_add_opt_mul_eq`,
  `ProbabilityTheory.variance_add_opt_mul_le`,
  `ProbabilityTheory.variance_add_opt_mul_lt_iff`: general quadratic variance expansion,
  differentiation, unique global minimization, and orthogonal residual characterization in $L^2(P)$.
- `ProbabilityTheory.sum_abs_sub_centralSampleMedian_le`,
  `ProbabilityTheory.sum_abs_sub_pos_of_exists_ne`,
  `ProbabilityTheory.sum_abs_sub_centralSampleMedian_pos_of_exists_ne`: $L^1$-optimality of
  `ProbabilityTheory.centralSampleMedian` on nonempty finite real samples and strict positivity of
  absolute deviations on non-constant samples.
- `ProbabilityTheory.exists_nontrivial_sampleVarianceMoments_witness`,
  `ProbabilityTheory.exists_nontrivial_centralSampleMedian_l1_witness`: concrete nontrivial
  witnesses for finite-sample variance moments and $L^1$ median optimality.

## References

* Albert Vexler, Alan D. Hutson, *A Characterization of Most(More) Powerful Test Statistics with
  Simple Nonparametric Applications*, arXiv:2303.07986 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### 1. Algebraic Bridges and Orthogonal Decomposition for `unbiasedSampleVariance` -/

section UnbiasedSampleVarianceAlgebra

variable {ι : Type*} [Fintype ι]

/-- Bridge expressing `ProbabilityTheory.unbiasedSampleVariance` in terms of
`ProbabilityTheory.sampleSumSqDev`. -/
@[grind =]
lemma unbiasedSampleVariance_eq_sampleSumSqDev_div (x : ι → ℝ) :
    unbiasedSampleVariance x = sampleSumSqDev x / ((Fintype.card ι : ℝ) - 1) := by
  rw [unbiasedSampleVariance_def, sampleSumSqDev_apply]

/-- Subtracting a constant from every coordinate leaves `ProbabilityTheory.unbiasedSampleVariance`
unchanged. -/
@[simp]
lemma unbiasedSampleVariance_sub_const (x : ι → ℝ) (c : ℝ) :
    unbiasedSampleVariance (fun i ↦ x i - c) = unbiasedSampleVariance x := by
  simpa only [sub_eq_add_neg] using unbiasedSampleVariance_add_const x (-c)

/-- Orthogonal diagonal-minus-off-diagonal decomposition of
`ProbabilityTheory.unbiasedSampleVariance` for sample sizes `2 ≤ Fintype.card ι`:
`S²(y) = (∑ i, y i ^ 2) / n - (∑ p ∈ Finset.univ.offDiag, y p.1 * y p.2) / (n * (n - 1))`. -/
theorem unbiasedSampleVariance_eq_diag_sub_offDiag (hcard : 2 ≤ Fintype.card ι) (y : ι → ℝ) :
    unbiasedSampleVariance y =
      (∑ i : ι, y i ^ 2) / (Fintype.card ι : ℝ) -
        (∑ p ∈ (Finset.univ : Finset ι).offDiag, y p.1 * y p.2) /
          ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
  classical
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have hn1_ne : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have hsq := sum_sq_eq_sumSqDev_add_mul_sampleMean_sq y
  have hprod : (∑ i : ι, y i) ^ 2 =
      (∑ i : ι, y i ^ 2) + ∑ p ∈ (Finset.univ : Finset ι).offDiag, y p.1 * y p.2 := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _)]
    congr 1
    rw [Finset.diag, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Function.diag, sq]
  have hmean_sq : (Fintype.card ι : ℝ) * sampleMean y ^ 2 =
      ((∑ i : ι, y i ^ 2) + ∑ p ∈ (Finset.univ : Finset ι).offDiag, y p.1 * y p.2) /
        (Fintype.card ι : ℝ) := by
    rw [sampleMean_apply, div_pow, hprod]
    field_simp [hn_ne]
  have hss : sampleSumSqDev y =
      ∑ i : ι, y i ^ 2 -
        ((∑ i : ι, y i ^ 2) + ∑ p ∈ (Finset.univ : Finset ι).offDiag, y p.1 * y p.2) /
          (Fintype.card ι : ℝ) := by
    linarith [hsq, hmean_sq]
  rw [unbiasedSampleVariance_eq_sampleSumSqDev_div, hss]
  field_simp [hn_ne, hn1_ne]
  ring

end UnbiasedSampleVarianceAlgebra

/-! ### 2. Finite-Sample $L^p$ Regularity, Covariance, and Variance of $S^2$ -/

section SampleVarianceMoments

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 :=
  ⟨by rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩

private lemma memLp_sq_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 4 P) : MemLp (fun ω ↦ f ω ^ 2) 2 P :=
  by simpa [sq] using hf.fun_mul hf (hpqr := holderTriple_four_four_two)

private lemma memLp_mul_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) : MemLp (fun ω ↦ f ω * g ω) 2 P :=
  hf.fun_mul hg (hpqr := holderTriple_four_four_two)

private lemma integrable_mul_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    Integrable (fun ω ↦ f ω * g ω) P :=
  (hf.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
    (hg.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))

/-- If every coordinate `X i` lies in `L^p(P)`, then the sample mean `fun ω ↦ sampleMean (X · ω)`
lies in `L^p(P)`. -/
theorem memLp_sampleMean {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) p P) :
    MemLp (fun ω ↦ sampleMean (X · ω)) p P := by
  have heq : (fun ω ↦ sampleMean (X · ω)) =
      fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, X i ω := by
    ext ω
    simp [sampleMean_apply, div_eq_inv_mul]
  rw [heq]
  exact (memLp_finsetSum Finset.univ fun i _ ↦ hX i).const_mul _

/-- For identically distributed `L^4(P)` random variables `(X i)_{i ∈ ι}`, the sample mean lies in
`L^4(P)`. -/
theorem memLp_sampleMean_four {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {i₀ : ι} (hident : ∀ i, IdentDistrib (X i) (X i₀) P P)
    (hL4 : MemLp (X i₀) 4 P) :
    MemLp (fun ω ↦ sampleMean (X · ω)) 4 P :=
  memLp_sampleMean fun i ↦ (hident i).symm.memLp_snd hL4

/-- For identically distributed `L^4(P)` random variables `(X i)_{i ∈ ι}`, the unbiased sample
variance lies in `L^2(P)`. -/
theorem memLp_unbiasedSampleVariance_two {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {i₀ : ι} (hident : ∀ i, IdentDistrib (X i) (X i₀) P P)
    (hL4 : MemLp (X i₀) 4 P) :
    MemLp (fun ω ↦ unbiasedSampleVariance (X · ω)) 2 P := by
  have hXi4 : ∀ i, MemLp (X i) 4 P := fun i ↦ (hident i).symm.memLp_snd hL4
  have hm4 : MemLp (fun ω ↦ sampleMean (X · ω)) 4 P := memLp_sampleMean hXi4
  have hsq : ∀ i, MemLp (fun ω ↦ (X i ω - sampleMean (X · ω)) ^ 2) 2 P := fun i ↦
    memLp_sq_of_memLp_four ((hXi4 i).sub hm4)
  have heq : (fun ω ↦ unbiasedSampleVariance (X · ω)) =
      fun ω ↦ ((Fintype.card ι : ℝ) - 1)⁻¹ * ∑ i : ι, (X i ω - sampleMean (X · ω)) ^ 2 := by
    ext ω
    rw [unbiasedSampleVariance_def, div_eq_inv_mul]
  rw [heq]
  exact (memLp_finsetSum Finset.univ fun i _ ↦ hsq i).const_mul _

/-- Expectation of the sample mean: for identically distributed integrable random variables over a
nonempty finite index type, `∫ ω, sampleMean (X · ω) ∂P = ∫ ω, X i₀ ω ∂P`. -/
theorem integral_sampleMean {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {i₀ : ι} (hident : ∀ i, IdentDistrib (X i) (X i₀) P P)
    (hint : Integrable (X i₀) P) :
    ∫ ω, sampleMean (X · ω) ∂P = ∫ ω, X i₀ ω ∂P := by
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hXi_int : ∀ i, Integrable (X i) P := fun i ↦ (hident i).symm.integrable_snd hint
  have heq : (fun ω ↦ sampleMean (X · ω)) =
      fun ω ↦ (∑ i : ι, X i ω) / (Fintype.card ι : ℝ) := by
    ext ω
    rw [sampleMean_apply]
  rw [heq, integral_div, integral_finsetSum Finset.univ fun i _ ↦ hXi_int i]
  simp_rw [fun i ↦ (hident i).integral_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hn_ne

/-- Variance of the sample mean: for mutually independent identically distributed `L^2(P)` random
variables over a nonempty finite index type,
`variance (fun ω ↦ sampleMean (X · ω)) P = variance (X i₀) P / Fintype.card ι`. -/
theorem variance_sampleMean {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {i₀ : ι} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X i₀) P P) (hL2 : MemLp (X i₀) 2 P) :
    variance (fun ω ↦ sampleMean (X · ω)) P = variance (X i₀) P / (Fintype.card ι : ℝ) := by
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hXi_L2 : ∀ i, MemLp (X i) 2 P := fun i ↦ (hident i).symm.memLp_snd hL2
  have heq : (fun ω ↦ sampleMean (X · ω)) =
      (Fintype.card ι : ℝ)⁻¹ • (∑ i : ι, X i) := by
    ext ω
    simp [sampleMean_apply, div_eq_inv_mul]
  rw [heq, variance_smul, IndepFun.variance_sum (fun i _ ↦ hXi_L2 i)
    (fun i _ j _ hij ↦ hindep.indepFun hij)]
  simp_rw [fun i ↦ (hident i).variance_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hn_ne]

private lemma integral_mul_eq_zero_of_ne {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ι → Ω → ℝ} (hindep : iIndepFun Y P) (hmeas : ∀ i, AEMeasurable (Y i) P)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0) {i j : ι} (hij : i ≠ j) :
    ∫ ω, Y i ω * Y j ω ∂P = 0 := by
  rw [IndepFun.integral_fun_mul_eq_mul_integral (hindep.indepFun hij)
    (hmeas i).aestronglyMeasurable (hmeas j).aestronglyMeasurable, hmean i, zero_mul]

private lemma integral_mul_sq_eq_zero_of_ne {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ι → Ω → ℝ} (hindep : iIndepFun Y P) (hmeas : ∀ i, AEMeasurable (Y i) P)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0) {k i : ι} (hki : k ≠ i) :
    ∫ ω, Y k ω * Y i ω ^ 2 ∂P = 0 := by
  have hind : IndepFun (Y k) (fun ω ↦ Y i ω ^ 2) P :=
    (hindep.indepFun hki).comp measurable_id (measurable_id.pow_const 2)
  rw [IndepFun.integral_fun_mul_eq_mul_integral hind (hmeas k).aestronglyMeasurable
    ((hmeas i).pow_const 2).aestronglyMeasurable, hmean k, zero_mul]

private lemma integral_sq_mul_eq_zero_of_ne {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ι → Ω → ℝ} (hindep : iIndepFun Y P) (hmeas : ∀ i, AEMeasurable (Y i) P)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0) {i j : ι} (hij : i ≠ j) :
    ∫ ω, Y i ω ^ 2 * Y j ω ∂P = 0 := by
  simpa only [mul_comm] using integral_mul_sq_eq_zero_of_ne hindep hmeas hmean hij.symm

private lemma integral_cube_mul_eq_zero_of_ne {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ι → Ω → ℝ} (hindep : iIndepFun Y P) (hmeas : ∀ i, AEMeasurable (Y i) P)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0) {i j : ι} (hij : i ≠ j) :
    ∫ ω, Y i ω ^ 3 * Y j ω ∂P = 0 := by
  have hind : IndepFun (fun ω ↦ Y i ω ^ 3) (Y j) P :=
    (hindep.indepFun hij).comp (measurable_id.pow_const 3) measurable_id
  rw [IndepFun.integral_fun_mul_eq_mul_integral hind ((hmeas i).pow_const 3).aestronglyMeasurable
    (hmeas j).aestronglyMeasurable, hmean j, mul_zero]

private lemma integral_three_eq_zero_of_isolated {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ι → Ω → ℝ} (hindep : iIndepFun Y P) (hmeas : ∀ i, AEMeasurable (Y i) P)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0) {k i j : ι} (hki : k ≠ i) (hkj : k ≠ j) :
    ∫ ω, Y k ω * (Y i ω * Y j ω) ∂P = 0 := by
  have hind : IndepFun (fun ω ↦ (Y i ω, Y j ω)) (Y k) P :=
    hindep.indepFun_prodMk₀ hmeas i j k hki.symm hkj.symm
  have hind' : IndepFun (Y k) (fun ω ↦ Y i ω * Y j ω) P :=
    (hind.comp (measurable_fst.mul measurable_snd) measurable_id).symm
  rw [IndepFun.integral_fun_mul_eq_mul_integral hind' (hmeas k).aestronglyMeasurable
    ((hmeas i).mul (hmeas j)).aestronglyMeasurable, hmean k, zero_mul]

private lemma integral_four_eq_zero_of_isolated {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ι → Ω → ℝ} (hindep : iIndepFun Y P)
    (hmeas : ∀ i, AEMeasurable (Y i) P) (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0)
    {r s k l : ι} (hrs : r ≠ s) (hrk : r ≠ k) (hrl : r ≠ l) :
    ∫ ω, Y r ω * (Y s ω * (Y k ω * Y l ω)) ∂P = 0 := by
  classical
  let S : Finset ι := {r}
  let T : Finset ι := {s, k, l}
  have hdisj : Disjoint S T := by simp [S, T, hrs, hrk, hrl]
  have hind0 := hindep.indepFun_finset₀ S T hdisj hmeas
  let f : (S → ℝ) → ℝ := fun φ ↦ φ ⟨r, by simp [S]⟩
  let g : (T → ℝ) → ℝ := fun ψ ↦
    ψ ⟨s, by simp [T]⟩ * (ψ ⟨k, by simp [T]⟩ * ψ ⟨l, by simp [T]⟩)
  have hf : Measurable f := measurable_pi_apply _
  have hg : Measurable g :=
    (measurable_pi_apply _).mul ((measurable_pi_apply _).mul (measurable_pi_apply _))
  have hind := hind0.comp hf hg
  have hleft : (f ∘ fun ω (i : S) ↦ Y i ω) = Y r := by
    ext ω
    rfl
  have hright : (g ∘ fun ω (i : T) ↦ Y i ω) = fun ω ↦ Y s ω * (Y k ω * Y l ω) := by
    ext ω
    rfl
  rw [hleft, hright] at hind
  rw [IndepFun.integral_fun_mul_eq_mul_integral hind (hmeas r).aestronglyMeasurable
    ((hmeas s).mul ((hmeas k).mul (hmeas l))).aestronglyMeasurable, hmean r, zero_mul]

/-- Exact finite-sample covariance between the sample mean and unbiased sample variance:
for mutually independent identically distributed $L^4(P)$ random variables $(X_i)_{i \in \iota}$
with $2 \le |\iota|$,
`cov[fun ω ↦ sampleMean (X · ω), fun ω ↦ unbiasedSampleVariance (X · ω); P] = μ₃ / |ι|`,
where `μ₃ = ∫ ω, (X i₀ ω - ∫ ω', X i₀ ω' ∂P) ^ 3 ∂P`. -/
theorem covariance_sampleMean_unbiasedSampleVariance {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ} {i₀ : ι}
    (hcard : 2 ≤ Fintype.card ι) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X i₀) P P) (hL4 : MemLp (X i₀) 4 P) :
    cov[fun ω ↦ sampleMean (X · ω), fun ω ↦ unbiasedSampleVariance (X · ω); P] =
      (∫ ω, (X i₀ ω - ∫ ω', X i₀ ω' ∂P) ^ 3 ∂P) / (Fintype.card ι : ℝ) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have hn1_ne : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  let μ : ℝ := ∫ ω', X i₀ ω' ∂P
  let Y : ι → Ω → ℝ := fun i ω ↦ X i ω - μ
  have hY_ind : iIndepFun Y P := hindep.comp (fun _ x ↦ x - μ) (fun _ ↦ measurable_id.sub_const μ)
  have hY_ident : ∀ i, IdentDistrib (Y i) (Y i₀) P P := fun i ↦ (hident i).sub_const μ
  have hY_L4 : ∀ i, MemLp (Y i) 4 P := fun i ↦ ((hident i).symm.memLp_snd hL4).sub (memLp_const μ)
  have hY_L2 : ∀ i, MemLp (Y i) 2 P := fun i ↦ (hY_L4 i).mono_exponent (by norm_num)
  have hY_meas : ∀ i, AEMeasurable (Y i) P := fun i ↦ (hY_L4 i).aemeasurable
  have hY_mean : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
    have hXi_int : Integrable (X i) P := ((hident i).symm.memLp_snd hL4).integrable (by norm_num)
    rw [integral_sub hXi_int (integrable_const μ), (hident i).integral_eq]
    simp [μ]
  let Ybar : Ω → ℝ := fun ω ↦ sampleMean (Y · ω)
  let A : Ω → ℝ := fun ω ↦ (∑ i : ι, Y i ω ^ 2) / (Fintype.card ι : ℝ)
  let B : Ω → ℝ := fun ω ↦
    (∑ p ∈ (Finset.univ : Finset ι).offDiag, Y p.1 ω * Y p.2 ω) /
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))
  have hYbar_L4 : MemLp Ybar 4 P := memLp_sampleMean hY_L4
  have hYbar_L2 : MemLp Ybar 2 P := hYbar_L4.mono_exponent (by norm_num)
  have hYbar_int : Integrable Ybar P := hYbar_L4.integrable (by norm_num)
  have hYbar_mean : ∫ ω, Ybar ω ∂P = 0 := by
    rw [integral_sampleMean hY_ident ((hY_L4 i₀).integrable (by norm_num)), hY_mean i₀]
  have hA_L2 : MemLp A 2 P := by
    have hsum : MemLp (fun ω ↦ ∑ i : ι, Y i ω ^ 2) 2 P :=
      memLp_finsetSum Finset.univ fun i _ ↦ memLp_sq_of_memLp_four (hY_L4 i)
    simpa [A, div_eq_inv_mul] using hsum.const_mul _
  have hB_L2 : MemLp B 2 P := by
    have hsum : MemLp (fun ω ↦ ∑ p ∈ (Finset.univ : Finset ι).offDiag, Y p.1 ω * Y p.2 ω) 2 P :=
      memLp_finsetSum _ fun p _ ↦ memLp_mul_of_memLp_four (hY_L4 p.1) (hY_L4 p.2)
    simpa [B, div_eq_inv_mul] using hsum.const_mul _
  have hS2_eq : (fun ω ↦ unbiasedSampleVariance (X · ω)) = fun ω ↦ A ω - B ω := by
    ext ω
    rw [← unbiasedSampleVariance_sub_const (X · ω) μ]
    exact unbiasedSampleVariance_eq_diag_sub_offDiag hcard (Y · ω)
  have hXbar_eq : (fun ω ↦ sampleMean (X · ω)) = fun ω ↦ Ybar ω + μ := by
    ext ω
    have h1 : (fun i ↦ X i ω) = fun i ↦ Y i ω + μ := funext fun i ↦ by simp [Y]
    rw [h1, sampleMean_add_const]
  rw [hXbar_eq, covariance_add_const_left hYbar_int μ, hS2_eq]
  change cov[Ybar, A - B; P] = _
  rw [covariance_eq_sub hYbar_L2 (hA_L2.sub hB_L2), hYbar_mean, zero_mul, sub_zero]
  have hYA_int : Integrable (fun ω ↦ Ybar ω * A ω) P := hYbar_L2.integrable_mul hA_L2
  have hYB_int : Integrable (fun ω ↦ Ybar ω * B ω) P := hYbar_L2.integrable_mul hB_L2
  have hsub_mul : (fun ω ↦ Ybar ω * (A ω - B ω)) = fun ω ↦ Ybar ω * A ω - Ybar ω * B ω :=
    funext fun _ ↦ mul_sub _ _ _
  rw [show Ybar * (A - B) = fun ω ↦ Ybar ω * (A ω - B ω) from rfl, hsub_mul,
    integral_sub hYA_int hYB_int]
  have hEA : ∫ ω, Ybar ω * A ω ∂P = (∫ ω, Y i₀ ω ^ 3 ∂P) / (Fintype.card ι : ℝ) := by
    have hexp : (fun ω ↦ Ybar ω * A ω) =
        fun ω ↦ (∑ k : ι, ∑ i : ι, Y k ω * Y i ω ^ 2) / ((Fintype.card ι : ℝ) ^ 2) := by
      ext ω
      simp only [Ybar, A, sampleMean_apply, div_mul_div_comm, ← sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hint_ki : ∀ k i : ι, Integrable (fun ω ↦ Y k ω * Y i ω ^ 2) P := fun k i ↦
      (hY_L2 k).integrable_mul (memLp_sq_of_memLp_four (hY_L4 i))
    rw [hexp, integral_div, integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun i _ ↦ hint_ki k i]
    have hsum_ki : ∑ k : ι, ∫ ω, ∑ i : ι, Y k ω * Y i ω ^ 2 ∂P =
        (Fintype.card ι : ℝ) * ∫ ω, Y i₀ ω ^ 3 ∂P := by
      have hinner : ∀ k : ι, ∫ ω, ∑ i : ι, Y k ω * Y i ω ^ 2 ∂P = ∫ ω, Y i₀ ω ^ 3 ∂P := fun k ↦ by
        rw [integral_finsetSum Finset.univ fun i _ ↦ hint_ki k i]
        rw [Finset.sum_eq_single k (fun i _ hik ↦ integral_mul_sq_eq_zero_of_ne hY_ind hY_meas
          hY_mean hik.symm) (by simp)]
        have h3 : (fun ω ↦ Y k ω * Y k ω ^ 2) = fun ω ↦ Y k ω ^ 3 := funext fun _ ↦ by ring
        rw [h3, ((hY_ident k).pow (n := 3)).integral_eq]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum_ki, sq]
    field_simp [hn_ne]
  have hEB : ∫ ω, Ybar ω * B ω ∂P = 0 := by
    have hexp : (fun ω ↦ Ybar ω * B ω) =
        fun ω ↦ (∑ k : ι, ∑ p ∈ (Finset.univ : Finset ι).offDiag, Y k ω * (Y p.1 ω * Y p.2 ω)) /
          ((Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ) - 1)) := by
      ext ω
      simp only [Ybar, B, sampleMean_apply, div_mul_div_comm]
      congr 1
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
      · ring
    have hint_kp : ∀ k : ι, ∀ p : ι × ι,
        Integrable (fun ω ↦ Y k ω * (Y p.1 ω * Y p.2 ω)) P := fun k p ↦
      (hY_L2 k).integrable_mul (memLp_mul_of_memLp_four (hY_L4 p.1) (hY_L4 p.2))
    rw [hexp, integral_div, integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum _ fun p _ ↦ hint_kp k p]
    have hzero : ∑ k : ι, ∫ ω, ∑ p ∈ (Finset.univ : Finset ι).offDiag,
        Y k ω * (Y p.1 ω * Y p.2 ω) ∂P = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [integral_finsetSum _ fun p _ ↦ hint_kp k p]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      by_cases hk1 : k = p.1
      · subst hk1
        simpa only [mul_assoc, sq] using integral_sq_mul_eq_zero_of_ne hY_ind hY_meas hY_mean hp_ne
      · by_cases hk2 : k = p.2
        · subst hk2
          have hre : (fun ω ↦ Y p.2 ω * (Y p.1 ω * Y p.2 ω)) =
              fun ω ↦ Y p.2 ω ^ 2 * Y p.1 ω := funext fun _ ↦ by ring
          rw [hre]
          exact integral_sq_mul_eq_zero_of_ne hY_ind hY_meas hY_mean hp_ne.symm
        · exact integral_three_eq_zero_of_isolated hY_ind hY_meas hY_mean hk1 hk2
    rw [hzero, zero_div]
  rw [hEA, hEB, sub_zero]

private lemma integral_sq_mul_mul_offDiag_eq_zero {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ι → Ω → ℝ} (hindep : iIndepFun Y P)
    (hmeas : ∀ i, AEMeasurable (Y i) P) (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0)
    {k i j : ι} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    ∫ ω, Y k ω ^ 2 * (Y i ω * Y j ω) ∂P = 0 := by
  have hind : IndepFun (fun ω ↦ (Y i ω, Y j ω)) (Y k) P :=
    hindep.indepFun_prodMk₀ hmeas i j k hki.symm hkj.symm
  have hind' : IndepFun (fun ω ↦ Y k ω ^ 2) (fun ω ↦ Y i ω * Y j ω) P :=
    (hind.comp (measurable_fst.mul measurable_snd) (measurable_id.pow_const 2)).symm
  rw [IndepFun.integral_fun_mul_eq_mul_integral hind' ((hmeas k).pow_const 2).aestronglyMeasurable
    ((hmeas i).mul (hmeas j)).aestronglyMeasurable,
    integral_mul_eq_zero_of_ne hindep hmeas hmean hij, mul_zero]

private lemma variance_centered_diag_offDiag {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ι → Ω → ℝ} {i₀ : ι} (hcard : 2 ≤ Fintype.card ι)
    (hindep : iIndepFun Y P) (hident : ∀ i, IdentDistrib (Y i) (Y i₀) P P)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0) (hL4 : MemLp (Y i₀) 4 P) :
    variance (fun ω ↦ unbiasedSampleVariance (Y · ω)) P =
      variance (fun ω ↦ Y i₀ ω ^ 2) P / (Fintype.card ι : ℝ) +
        2 * (variance (Y i₀) P) ^ 2 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
  classical
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have hn1_ne : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have hY_L4 : ∀ i, MemLp (Y i) 4 P := fun i ↦ (hident i).symm.memLp_snd hL4
  have hY_L2 : ∀ i, MemLp (Y i) 2 P := fun i ↦ (hY_L4 i).mono_exponent (by norm_num)
  have hY_meas : ∀ i, AEMeasurable (Y i) P := fun i ↦ (hY_L4 i).aemeasurable
  let A : Ω → ℝ := fun ω ↦ (∑ i : ι, Y i ω ^ 2) / (Fintype.card ι : ℝ)
  let B : Ω → ℝ := fun ω ↦
    (∑ p ∈ (Finset.univ : Finset ι).offDiag, Y p.1 ω * Y p.2 ω) /
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))
  have hA_L2 : MemLp A 2 P := by
    have hsum : MemLp (fun ω ↦ ∑ i : ι, Y i ω ^ 2) 2 P :=
      memLp_finsetSum Finset.univ fun i _ ↦ memLp_sq_of_memLp_four (hY_L4 i)
    simpa [A, div_eq_inv_mul] using hsum.const_mul _
  have hB_L2 : MemLp B 2 P := by
    have hsum : MemLp (fun ω ↦ ∑ p ∈ (Finset.univ : Finset ι).offDiag, Y p.1 ω * Y p.2 ω) 2 P :=
      memLp_finsetSum _ fun p _ ↦ memLp_mul_of_memLp_four (hY_L4 p.1) (hY_L4 p.2)
    simpa [B, div_eq_inv_mul] using hsum.const_mul _
  have hS2_eq : (fun ω ↦ unbiasedSampleVariance (Y · ω)) = A - B := by
    ext ω
    exact unbiasedSampleVariance_eq_diag_sub_offDiag hcard (Y · ω)
  have hEB : ∫ ω, B ω ∂P = 0 := by
    have hint_p : ∀ p : ι × ι, Integrable (fun ω ↦ Y p.1 ω * Y p.2 ω) P := fun p ↦
      integrable_mul_of_memLp_four (hY_L4 p.1) (hY_L4 p.2)
    rw [show B = fun ω ↦ (∑ p ∈ (Finset.univ : Finset ι).offDiag, Y p.1 ω * Y p.2 ω) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) from rfl,
      integral_div, integral_finsetSum _ fun p _ ↦ hint_p p]
    rw [Finset.sum_eq_zero fun p hp ↦
      integral_mul_eq_zero_of_ne hindep hY_meas hmean (Finset.mem_offDiag.mp hp).2.2, zero_div]
  have hVarA : variance A P = variance (fun ω ↦ Y i₀ ω ^ 2) P / (Fintype.card ι : ℝ) := by
    have hA_eq : A = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, fun ω ↦ Y i ω ^ 2 := by
      ext ω
      simp [A, div_eq_inv_mul]
    have hind_sq : iIndepFun (fun i ω ↦ Y i ω ^ 2) P :=
      hindep.comp (fun _ x ↦ x ^ 2) (fun _ ↦ measurable_id.pow_const 2)
    rw [hA_eq, variance_smul, IndepFun.variance_sum
      (fun i _ ↦ memLp_sq_of_memLp_four (hY_L4 i))
      (fun i _ j _ hij ↦ hind_sq.indepFun hij)]
    simp_rw [fun i ↦ (hident i).sq.variance_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hn_ne]
  have hCovAB : cov[A, B; P] = 0 := by
    rw [covariance_eq_sub hA_L2 hB_L2, hEB, mul_zero, sub_zero]
    have hexp : (fun ω ↦ (A * B) ω) =
        fun ω ↦ (∑ k : ι, ∑ p ∈ (Finset.univ : Finset ι).offDiag,
            Y k ω ^ 2 * (Y p.1 ω * Y p.2 ω)) /
          ((Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ) - 1)) := by
      ext ω
      simp only [Pi.mul_apply, A, B, div_mul_div_comm]
      congr 1
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
      · ring
    have hint_kp : ∀ k : ι, ∀ p : ι × ι,
        Integrable (fun ω ↦ Y k ω ^ 2 * (Y p.1 ω * Y p.2 ω)) P := fun k p ↦
      (memLp_sq_of_memLp_four (hY_L4 k)).integrable_mul
        (memLp_mul_of_memLp_four (hY_L4 p.1) (hY_L4 p.2))
    rw [hexp, integral_div, integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum _ fun p _ ↦ hint_kp k p]
    have hzero : ∑ k : ι, ∫ ω, ∑ p ∈ (Finset.univ : Finset ι).offDiag,
        Y k ω ^ 2 * (Y p.1 ω * Y p.2 ω) ∂P = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [integral_finsetSum _ fun p _ ↦ hint_kp k p]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      by_cases hk1 : k = p.1
      · subst hk1
        have hre : (fun ω ↦ Y p.1 ω ^ 2 * (Y p.1 ω * Y p.2 ω)) =
            fun ω ↦ Y p.1 ω ^ 3 * Y p.2 ω := funext fun _ ↦ by ring
        rw [hre]
        exact integral_cube_mul_eq_zero_of_ne hindep hY_meas hmean hp_ne
      · by_cases hk2 : k = p.2
        · subst hk2
          have hre : (fun ω ↦ Y p.2 ω ^ 2 * (Y p.1 ω * Y p.2 ω)) =
              fun ω ↦ Y p.2 ω ^ 3 * Y p.1 ω := funext fun _ ↦ by ring
          rw [hre]
          exact integral_cube_mul_eq_zero_of_ne hindep hY_meas hmean hp_ne.symm
        · exact integral_sq_mul_mul_offDiag_eq_zero hindep hY_meas hmean hp_ne hk1 hk2
    rw [hzero, zero_div]
  have hVarB : variance B P =
      2 * (variance (Y i₀) P) ^ 2 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
    rw [variance_of_integral_eq_zero hB_L2.aemeasurable hEB]
    have hexp : (fun ω ↦ B ω ^ 2) =
        fun ω ↦ (∑ p ∈ (Finset.univ : Finset ι).offDiag,
            ∑ q ∈ (Finset.univ : Finset ι).offDiag,
              (Y p.1 ω * Y p.2 ω) * (Y q.1 ω * Y q.2 ω)) /
          (((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) ^ 2) := by
      ext ω
      dsimp only [B]
      rw [div_pow, sq ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)),
        sq (∑ p ∈ (Finset.univ : Finset ι).offDiag, Y p.1 ω * Y p.2 ω), Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
    have hint_pq : ∀ p q : ι × ι,
        Integrable (fun ω ↦ (Y p.1 ω * Y p.2 ω) * (Y q.1 ω * Y q.2 ω)) P := fun p q ↦
      (memLp_mul_of_memLp_four (hY_L4 p.1) (hY_L4 p.2)).integrable_mul
        (memLp_mul_of_memLp_four (hY_L4 q.1) (hY_L4 q.2))
    have hσSq : ∀ i : ι, ∫ ω, Y i ω ^ 2 ∂P = variance (Y i₀) P := fun i ↦ by
      rw [(hident i).sq.integral_eq, variance_of_integral_eq_zero (hY_meas i₀) (hmean i₀)]
    have hinner : ∀ p ∈ (Finset.univ : Finset ι).offDiag,
        ∫ ω, ∑ q ∈ (Finset.univ : Finset ι).offDiag,
          (Y p.1 ω * Y p.2 ω) * (Y q.1 ω * Y q.2 ω) ∂P = 2 * (variance (Y i₀) P) ^ 2 := by
      intro p hp
      have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      rw [integral_finsetSum _ fun q _ ↦ hint_pq p q]
      let g : ι × ι → ℝ := fun q ↦ ∫ ω, (Y p.1 ω * Y p.2 ω) * (Y q.1 ω * Y q.2 ω) ∂P
      have hg_zero : ∀ q ∈ (Finset.univ : Finset ι).offDiag,
          q ≠ (p.1, p.2) → q ≠ (p.2, p.1) → g q = 0 := by
        intro q hq hq1 hq2
        have hq_ne : q.1 ≠ q.2 := (Finset.mem_offDiag.mp hq).2.2
        dsimp only [g]
        by_cases hp1 : p.1 ≠ q.1 ∧ p.1 ≠ q.2
        · simpa only [mul_assoc] using integral_four_eq_zero_of_isolated hindep hY_meas hmean
            hp_ne hp1.1 hp1.2
        · by_cases hp2 : p.2 ≠ q.1 ∧ p.2 ≠ q.2
          · have hre : (fun ω ↦ (Y p.1 ω * Y p.2 ω) * (Y q.1 ω * Y q.2 ω)) =
                fun ω ↦ Y p.2 ω * (Y p.1 ω * (Y q.1 ω * Y q.2 ω)) := funext fun _ ↦ by ring
            rw [hre]
            exact integral_four_eq_zero_of_isolated hindep hY_meas hmean hp_ne.symm hp2.1 hp2.2
          · exfalso
            rw [not_and_or, not_ne_iff, not_ne_iff] at hp1 hp2
            rcases hp1 with h11 | h12 <;> rcases hp2 with h21 | h22
            · exact hp_ne (h11.trans h21.symm)
            · exact hq1 (Prod.ext h11.symm h22.symm)
            · exact hq2 (Prod.ext h21.symm h12.symm)
            · exact hp_ne (h12.trans h22.symm)
      have hp1_mem : (p.1, p.2) ∈ (Finset.univ : Finset ι).offDiag := hp
      have hp2_mem : (p.2, p.1) ∈ (Finset.univ : Finset ι).offDiag :=
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hp_ne.symm⟩
      have hp12_ne : (p.1, p.2) ≠ (p.2, p.1) := fun h ↦ hp_ne (congrArg Prod.fst h)
      have hsplit : ∑ q ∈ (Finset.univ : Finset ι).offDiag, g q =
          g (p.1, p.2) + g (p.2, p.1) := by
        rw [← Finset.sum_erase_add _ _ hp1_mem,
          ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hp12_ne.symm, hp2_mem⟩)]
        have hz : ∑ q ∈ ((Finset.univ : Finset ι).offDiag.erase (p.1, p.2)).erase (p.2, p.1),
            g q = 0 := Finset.sum_eq_zero fun q hq ↦ by
          have hq1 := Finset.mem_erase.mp hq
          have hq2 := Finset.mem_erase.mp hq1.2
          exact hg_zero q hq2.2 hq2.1 hq1.1
        rw [hz, zero_add, add_comm]
      have hval : ∀ {a b : ι}, a ≠ b →
          ∫ ω, (Y a ω * Y b ω) * (Y a ω * Y b ω) ∂P = (variance (Y i₀) P) ^ 2 := fun {a b} hab ↦ by
        have hre : (fun ω ↦ (Y a ω * Y b ω) * (Y a ω * Y b ω)) =
            fun ω ↦ Y a ω ^ 2 * Y b ω ^ 2 := funext fun _ ↦ by ring
        have hind_ab : IndepFun (fun ω ↦ Y a ω ^ 2) (fun ω ↦ Y b ω ^ 2) P :=
          (hindep.indepFun hab).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
        rw [hre, IndepFun.integral_fun_mul_eq_mul_integral hind_ab
          ((hY_meas a).pow_const 2).aestronglyMeasurable
          ((hY_meas b).pow_const 2).aestronglyMeasurable, hσSq a, hσSq b, sq]
      have hval2 : ∫ ω, (Y p.1 ω * Y p.2 ω) * (Y p.2 ω * Y p.1 ω) ∂P = (variance (Y i₀) P) ^ 2 := by
        have hre : (fun ω ↦ (Y p.1 ω * Y p.2 ω) * (Y p.2 ω * Y p.1 ω)) =
            fun ω ↦ (Y p.1 ω * Y p.2 ω) * (Y p.1 ω * Y p.2 ω) := funext fun _ ↦ by ring
        rw [hre, hval hp_ne]
      rw [hsplit]
      dsimp only [g]
      rw [hval hp_ne, hval2]
      ring
    have hcard_off : ((Finset.univ : Finset ι).offDiag.card : ℝ) =
        (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
      rw [Finset.offDiag_card, Finset.card_univ]
      have hle : Fintype.card ι ≤ Fintype.card ι * Fintype.card ι := Nat.le_mul_self _
      rw [Nat.cast_sub hle, Nat.cast_mul]
      ring
    rw [hexp, integral_div, integral_finsetSum _ fun p _ ↦
      integrable_finsetSum _ fun q _ ↦ hint_pq p q, Finset.sum_congr rfl hinner,
      Finset.sum_const, nsmul_eq_mul, hcard_off]
    field_simp [hn_ne, hn1_ne]
  rw [hS2_eq, variance_sub hA_L2 hB_L2, hVarA, hCovAB, hVarB]
  ring

/-- Orthogonal-sum representation of the variance of `ProbabilityTheory.unbiasedSampleVariance`:
for mutually independent identically distributed $L^4(P)$ random variables $(X_i)_{i \in \iota}$
with $2 \le |\iota|$,
`Var[S²; P] = Var[(X i₀ - E[X i₀]) ^ 2; P] / |ι| + 2 * Var[X i₀; P] ^ 2 / (|ι| * (|ι| - 1))`. -/
theorem variance_unbiasedSampleVariance_eq_var_sq_add {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ} {i₀ : ι}
    (hcard : 2 ≤ Fintype.card ι) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X i₀) P P) (hL4 : MemLp (X i₀) 4 P) :
    variance (fun ω ↦ unbiasedSampleVariance (X · ω)) P =
      variance (fun ω ↦ (X i₀ ω - ∫ ω', X i₀ ω' ∂P) ^ 2) P / (Fintype.card ι : ℝ) +
        2 * (variance (X i₀) P) ^ 2 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let μ : ℝ := ∫ ω', X i₀ ω' ∂P
  let Y : ι → Ω → ℝ := fun i ω ↦ X i ω - μ
  have hY_ind : iIndepFun Y P := hindep.comp (fun _ x ↦ x - μ) (fun _ ↦ measurable_id.sub_const μ)
  have hY_ident : ∀ i, IdentDistrib (Y i) (Y i₀) P P := fun i ↦ (hident i).sub_const μ
  have hY_L4 : MemLp (Y i₀) 4 P := hL4.sub (memLp_const μ)
  have hY_mean : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
    have hXi_int : Integrable (X i) P := ((hident i).symm.memLp_snd hL4).integrable (by norm_num)
    rw [integral_sub hXi_int (integrable_const μ), (hident i).integral_eq]
    simp [μ]
  have hS2_eq : (fun ω ↦ unbiasedSampleVariance (X · ω)) =
      fun ω ↦ unbiasedSampleVariance (Y · ω) := by
    ext ω
    exact (unbiasedSampleVariance_sub_const (X · ω) μ).symm
  have hvarY : variance (Y i₀) P = variance (X i₀) P :=
    variance_sub_const hL4.aestronglyMeasurable μ
  rw [hS2_eq, variance_centered_diag_offDiag hcard hY_ind hY_ident hY_mean hY_L4, hvarY]

/-- Exact finite-sample variance formula for `ProbabilityTheory.unbiasedSampleVariance`:
for mutually independent identically distributed $L^4(P)$ random variables $(X_i)_{i \in \iota}$
with $2 \le |\iota|$,
`Var[S²; P] = (μ₄ - ((|ι| - 3) / (|ι| - 1)) * σ⁴) / |ι|`, where
`μ₄ = ∫ ω, (X i₀ ω - E[X i₀]) ^ 4 ∂P` and `σ⁴ = (variance (X i₀) P) ^ 2`. -/
theorem variance_unbiasedSampleVariance {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {i₀ : ι} (hcard : 2 ≤ Fintype.card ι)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X i₀) P P)
    (hL4 : MemLp (X i₀) 4 P) :
    variance (fun ω ↦ unbiasedSampleVariance (X · ω)) P =
      ((∫ ω, (X i₀ ω - ∫ ω', X i₀ ω' ∂P) ^ 4 ∂P) -
        ((Fintype.card ι : ℝ) - 3) / ((Fintype.card ι : ℝ) - 1) *
          (variance (X i₀) P) ^ 2) / (Fintype.card ι : ℝ) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have hn1_ne : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  let μ : ℝ := ∫ ω', X i₀ ω' ∂P
  let Y : Ω → ℝ := fun ω ↦ X i₀ ω - μ
  have hY_L4 : MemLp Y 4 P := hL4.sub (memLp_const μ)
  have hY2_L2 : MemLp (fun ω ↦ Y ω ^ 2) 2 P := memLp_sq_of_memLp_four hY_L4
  have hvar_sq : variance (fun ω ↦ Y ω ^ 2) P =
      (∫ ω, Y ω ^ 4 ∂P) - (variance (X i₀) P) ^ 2 := by
    rw [variance_eq_sub hY2_L2]
    have h4 : ((fun ω ↦ Y ω ^ 2) ^ 2) = fun ω ↦ Y ω ^ 4 := by
      ext ω
      simp only [Pi.pow_apply]
      ring
    have h2' : ∫ ω, Y ω ^ 2 ∂P = variance (X i₀) P := (variance_eq_integral hL4.aemeasurable).symm
    rw [h4, h2']
  rw [variance_unbiasedSampleVariance_eq_var_sq_add hcard hindep hident hL4]
  change variance (fun ω ↦ Y ω ^ 2) P / (Fintype.card ι : ℝ) +
      2 * (variance (X i₀) P) ^ 2 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) = _
  rw [hvar_sq]
  field_simp [hn_ne, hn1_ne]
  ring

/-- Strict positivity of `variance (fun ω ↦ unbiasedSampleVariance (X · ω)) P` whenever
$2 \le |\iota|$ and `0 < variance (X i₀) P` for i.i.d. $L^4(P)$ samples. -/
theorem variance_unbiasedSampleVariance_pos {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {i₀ : ι} (hcard : 2 ≤ Fintype.card ι)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X i₀) P P)
    (hL4 : MemLp (X i₀) 4 P) (hvar : 0 < variance (X i₀) P) :
    0 < variance (fun ω ↦ unbiasedSampleVariance (X · ω)) P := by
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hpos1 : 0 ≤ variance (fun ω ↦ (X i₀ ω - ∫ ω', X i₀ ω' ∂P) ^ 2) P / (Fintype.card ι : ℝ) :=
    div_nonneg (variance_nonneg _ _) (by linarith)
  have hpos2 : 0 < 2 * (variance (X i₀) P) ^ 2 /
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
    have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by linarith
    have hn1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
    positivity
  rw [variance_unbiasedSampleVariance_eq_var_sq_add hcard hindep hident hL4]
  linarith

/-- Strict positivity of the fourth-moment combination `μ₄ - ((|ι| - 3) / (|ι| - 1)) * σ⁴`
appearing in the variance of `ProbabilityTheory.unbiasedSampleVariance` whenever $2 \le |\iota|$
and `0 < variance (X i₀) P`. -/
theorem sub_mul_variance_sq_pos {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {i₀ : ι} (hcard : 2 ≤ Fintype.card ι)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X i₀) P P)
    (hL4 : MemLp (X i₀) 4 P) (hvar : 0 < variance (X i₀) P) :
    0 < (∫ ω, (X i₀ ω - ∫ ω', X i₀ ω' ∂P) ^ 4 ∂P) -
      ((Fintype.card ι : ℝ) - 3) / ((Fintype.card ι : ℝ) - 1) * (variance (X i₀) P) ^ 2 := by
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by linarith
  have hpos := variance_unbiasedSampleVariance_pos hcard hindep hident hL4 hvar
  rw [variance_unbiasedSampleVariance hcard hindep hident hL4, div_pos_iff_of_pos_right hn_pos]
    at hpos
  exact hpos

end SampleVarianceMoments

/-! ### 3. Optimal Linear Variance Reduction and Orthogonality in $L^2(P)$ -/

section LinearVarianceMinimization

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {U V : Ω → ℝ}

/-- Quadratic expansion of the variance of a linear combination `U + γ • V`:
`Var[U + γ V; P] = Var[U; P] + 2 * γ * cov[U, V; P] + γ ^ 2 * Var[V; P]`. -/
theorem variance_add_const_mul (hU : MemLp U 2 P) (hV : MemLp V 2 P) (γ : ℝ) :
    variance (fun ω ↦ U ω + γ * V ω) P =
      variance U P + 2 * γ * cov[U, V; P] + γ ^ 2 * variance V P := by
  rw [variance_fun_add hU (hV.const_mul γ), covariance_const_mul_right, variance_const_mul]
  ring

/-- Right-bilinearity of covariance for `U + γ • V` against `V`:
`cov[U + γ V, V; P] = cov[U, V; P] + γ * Var[V; P]`. -/
theorem covariance_add_const_mul_right (hU : MemLp U 2 P) (hV : MemLp V 2 P) (γ : ℝ) :
    cov[fun ω ↦ U ω + γ * V ω, V; P] = cov[U, V; P] + γ * variance V P := by
  change cov[U + (fun ω ↦ γ * V ω), V; P] = _
  rw [covariance_add_left hU (hV.const_mul γ) hV, covariance_const_mul_left,
    covariance_self hV.aemeasurable]

/-- Derivative of `γ ↦ Var[U + γ V; P]`:
`HasDerivAt (fun γ ↦ Var[U + γ V; P]) (2 * (cov[U, V; P] + γ * Var[V; P])) γ`. -/
theorem hasDerivAt_variance_add_const_mul (hU : MemLp U 2 P) (hV : MemLp V 2 P) (γ : ℝ) :
    HasDerivAt (fun γ' ↦ variance (fun ω ↦ U ω + γ' * V ω) P)
      (2 * (cov[U, V; P] + γ * variance V P)) γ := by
  have heq : (fun γ' ↦ variance (fun ω ↦ U ω + γ' * V ω) P) =
      fun γ' ↦ variance U P + 2 * γ' * cov[U, V; P] + γ' ^ 2 * variance V P :=
    funext (variance_add_const_mul hU hV)
  rw [heq]
  have h1 : HasDerivAt (fun γ' : ℝ ↦ variance U P + 2 * γ' * cov[U, V; P])
      (2 * cov[U, V; P]) γ := by
    have hmul : HasDerivAt (fun γ' : ℝ ↦ (2 * cov[U, V; P]) * γ') (2 * cov[U, V; P]) γ := by
      simpa using hasDerivAt_const_mul (2 * cov[U, V; P])
    convert hmul.const_add (variance U P) using 1
    ext γ'
    ring
  have h2 : HasDerivAt (fun γ' : ℝ ↦ γ' ^ 2 * variance V P) (2 * γ * variance V P) γ := by
    simpa [mul_assoc] using (hasDerivAt_pow 2 γ).mul_const (variance V P)
  convert h1.add h2 using 1
  ring

/-- Complete-the-square form of `variance (U + γ • V)` around the optimal coefficient
`γ* := -cov[U, V; P] / variance V P` when `0 < variance V P`. -/
theorem variance_add_const_mul_eq_min_add_sq (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hVpos : 0 < variance V P) (γ : ℝ) :
    variance (fun ω ↦ U ω + γ * V ω) P =
      (variance U P - cov[U, V; P] ^ 2 / variance V P) +
        variance V P * (γ - (-cov[U, V; P] / variance V P)) ^ 2 := by
  rw [variance_add_const_mul hU hV γ]
  field_simp [hVpos.ne']
  ring

/-- Global variance optimality of `γ* = -cov[U, V; P] / variance V P` over all `γ : ℝ`. -/
theorem variance_add_opt_mul_le_of_memLp (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hVpos : 0 < variance V P) (γ : ℝ) :
    variance (fun ω ↦ U ω + (-cov[U, V; P] / variance V P) * V ω) P ≤
      variance (fun ω ↦ U ω + γ * V ω) P := by
  rw [variance_add_const_mul_eq_min_add_sq hU hV hVpos (-cov[U, V; P] / variance V P),
    variance_add_const_mul_eq_min_add_sq hU hV hVpos γ, sub_self, zero_pow two_ne_zero,
    mul_zero, add_zero]
  exact le_add_of_nonneg_right (mul_nonneg hVpos.le (sq_nonneg _))

/-- Uniqueness of the variance-minimizing coefficient `γ* = -cov[U, V; P] / variance V P` when
`0 < variance V P`. -/
theorem variance_add_const_mul_eq_min_iff (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hVpos : 0 < variance V P) (γ : ℝ) :
    variance (fun ω ↦ U ω + γ * V ω) P =
        variance (fun ω ↦ U ω + (-cov[U, V; P] / variance V P) * V ω) P ↔
      γ = -cov[U, V; P] / variance V P := by
  rw [variance_add_const_mul_eq_min_add_sq hU hV hVpos γ,
    variance_add_const_mul_eq_min_add_sq hU hV hVpos (-cov[U, V; P] / variance V P),
    sub_self, zero_pow two_ne_zero, mul_zero, add_zero, add_eq_left, mul_eq_zero,
    or_iff_right hVpos.ne', sq_eq_zero_iff, sub_eq_zero]

/-- `γ* = -cov[U, V; P] / variance V P` is the unique root of `γ ↦ cov[U + γ V, V; P] = 0` when
`0 < variance V P`. -/
theorem covariance_add_const_mul_eq_zero_iff (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hVpos : 0 < variance V P) (γ : ℝ) :
    cov[fun ω ↦ U ω + γ * V ω, V; P] = 0 ↔ γ = -cov[U, V; P] / variance V P := by
  rw [covariance_add_const_mul_right hU hV γ]
  constructor
  · intro h0
    have hmul : γ * variance V P = -cov[U, V; P] := by linarith
    exact eq_div_of_mul_eq hVpos.ne' hmul
  · intro hγ
    rw [hγ, div_mul_cancel₀ _ hVpos.ne', add_neg_cancel]

/-- Orthogonality of the optimal residual: `cov[U + (-cov[U, V; P] / Var[V; P]) V, V; P] = 0`. -/
theorem covariance_add_opt_mul_eq_zero (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hVpos : 0 < variance V P) :
    cov[fun ω ↦ U ω + (-cov[U, V; P] / variance V P) * V ω, V; P] = 0 :=
  (covariance_add_const_mul_eq_zero_iff hU hV hVpos _).mpr rfl

/-- Exact minimum variance attained at `γ* = -cov[U, V; P] / variance V P`:
`Var[U + γ* V; P] = Var[U; P] - cov[U, V; P] ^ 2 / Var[V; P]`. -/
theorem variance_add_opt_mul_eq (hU : MemLp U 2 P) (hV : MemLp V 2 P) (hVpos : 0 < variance V P) :
    variance (fun ω ↦ U ω + (-cov[U, V; P] / variance V P) * V ω) P =
      variance U P - cov[U, V; P] ^ 2 / variance V P := by
  rw [variance_add_const_mul_eq_min_add_sq hU hV hVpos (-cov[U, V; P] / variance V P),
    sub_self, zero_pow two_ne_zero, mul_zero, add_zero]

/-- Optimal linear adjustment never increases variance: `Var[U + γ* V; P] ≤ Var[U; P]`. -/
theorem variance_add_opt_mul_le (hU : MemLp U 2 P) (hV : MemLp V 2 P) (hVpos : 0 < variance V P) :
    variance (fun ω ↦ U ω + (-cov[U, V; P] / variance V P) * V ω) P ≤ variance U P := by
  rw [variance_add_opt_mul_eq hU hV hVpos]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) hVpos.le)

/-- Strict variance reduction occurs if and only if `cov[U, V; P] ≠ 0`. -/
theorem variance_add_opt_mul_lt_iff (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hVpos : 0 < variance V P) :
    variance (fun ω ↦ U ω + (-cov[U, V; P] / variance V P) * V ω) P < variance U P ↔
      cov[U, V; P] ≠ 0 := by
  rw [variance_add_opt_mul_eq hU hV hVpos, sub_lt_self_iff, div_pos_iff_of_pos_right hVpos,
    sq_pos_iff]

end LinearVarianceMinimization

/-! ### 4. $L^1$-Optimality of `centralSampleMedian` -/

section MedianL1Optimality

private lemma pair_abs_sub_median_le {K : ℕ} [NeZero K] {y : Fin K → ℝ} (hy : Monotone y)
    (c : ℝ) {i : Fin K} (hi : i ≤ i.rev) :
    |y i - (y ⟨(K - 1) / 2, by have := NeZero.pos K; omega⟩ +
        y ⟨K / 2, by have := NeZero.pos K; omega⟩) / 2| +
      |y i.rev - (y ⟨(K - 1) / 2, by have := NeZero.pos K; omega⟩ +
        y ⟨K / 2, by have := NeZero.pos K; omega⟩) / 2| ≤
    |y i - c| + |y i.rev - c| := by
  have hK : 0 < K := NeZero.pos K
  let k₁ : Fin K := ⟨(K - 1) / 2, by omega⟩
  let k₂ : Fin K := ⟨K / 2, by omega⟩
  have hi_val : i.val ≤ K - (i.val + 1) := by
    simpa [Fin.le_iff_val_le_val, Fin.val_rev] using hi
  have hik₁ : i ≤ k₁ := by
    rw [Fin.le_iff_val_le_val]
    dsimp [k₁]
    omega
  have hk₁k₂ : k₁ ≤ k₂ := by
    rw [Fin.le_iff_val_le_val]
    dsimp [k₁, k₂]
    omega
  have hk₂i : k₂ ≤ i.rev := by
    rw [Fin.le_iff_val_le_val, Fin.val_rev]
    dsimp [k₂]
    omega
  have hy_ik₁ : y i ≤ y k₁ := hy hik₁
  have hy_k₁k₂ : y k₁ ≤ y k₂ := hy hk₁k₂
  have hy_k₂i : y k₂ ≤ y i.rev := hy hk₂i
  let m : ℝ := (y k₁ + y k₂) / 2
  have him : y i ≤ m := by dsimp [m]; linarith
  have hmi : m ≤ y i.rev := by dsimp [m]; linarith
  have hleft : |y i - m| + |y i.rev - m| = y i.rev - y i := by
    rw [abs_of_nonpos (sub_nonpos.mpr him), abs_of_nonneg (sub_nonneg.mpr hmi)]
    ring
  have hright : y i.rev - y i ≤ |y i - c| + |y i.rev - c| := by
    have h1 : c - y i ≤ |y i - c| := by
      rw [abs_sub_comm]
      exact le_abs_self (c - y i)
    have h2 : y i.rev - c ≤ |y i.rev - c| := le_abs_self (y i.rev - c)
    linarith
  linarith

/-- $L^1$-optimality of `ProbabilityTheory.centralSampleMedian`: for every nonempty finite real
sample `x : Fin K → ℝ` (`[NeZero K]`) and every `c : ℝ`, `centralSampleMedian x` minimizes the
sum of absolute deviations `∑ i : Fin K, |x i - c|`. -/
theorem sum_abs_sub_centralSampleMedian_le {K : ℕ} [NeZero K] (x : Fin K → ℝ) (c : ℝ) :
    ∑ i : Fin K, |x i - centralSampleMedian x| ≤ ∑ i : Fin K, |x i - c| := by
  let perm : Equiv.Perm (Fin K) := Tuple.sort x
  let y : Fin K → ℝ := x ∘ perm
  have hy : Monotone y := Tuple.monotone_sort x
  have hmed : centralSampleMedian x =
      (y ⟨(K - 1) / 2, by have := NeZero.pos K; omega⟩ +
        y ⟨K / 2, by have := NeZero.pos K; omega⟩) / 2 := by
    rw [centralSampleMedian_def, TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
    rfl
  let m : ℝ := centralSampleMedian x
  have hsum_eq : ∀ a : ℝ, ∑ i : Fin K, |x i - a| = ∑ i : Fin K, |y i - a| := fun a ↦
    Eq.symm (Equiv.sum_comp perm fun i ↦ |x i - a|)
  have hpair : ∀ i : Fin K, |y i - m| + |y i.rev - m| ≤ |y i - c| + |y i.rev - c| := by
    intro i
    by_cases hi : i ≤ i.rev
    · simpa only [m, hmed] using pair_abs_sub_median_le hy c hi
    · have hrev_le : i.rev ≤ i.rev.rev := by
        rw [Fin.rev_rev]
        exact le_of_not_ge hi
      have h1 := pair_abs_sub_median_le hy c hrev_le
      rw [Fin.rev_rev, ← hmed] at h1
      linarith
  have hsum_pair :
      ∑ i : Fin K, (|y i - m| + |y i.rev - m|) ≤
        ∑ i : Fin K, (|y i - c| + |y i.rev - c|) :=
    Finset.sum_le_sum fun i _ ↦ hpair i
  have hrev_sum : ∀ a : ℝ, ∑ i : Fin K, |y i.rev - a| = ∑ i : Fin K, |y i - a| := fun a ↦
    Equiv.sum_comp Fin.revPerm (fun i ↦ |y i - a|)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hrev_sum m, hrev_sum c] at hsum_pair
  rw [hsum_eq m, hsum_eq c]
  linarith

/-- Strict positivity of the sum of absolute deviations from any center `c : ℝ` whenever the
sample `x : ι → ℝ` takes at least two distinct values. -/
theorem sum_abs_sub_pos_of_exists_ne {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hnc : ∃ i j, x i ≠ x j) (c : ℝ) :
    0 < ∑ i : ι, |x i - c| := by
  have hnonneg : 0 ≤ ∑ i : ι, |x i - c| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
  have hall : ∀ i ∈ (Finset.univ : Finset ι), |x i - c| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg _).mp hzero.symm
  obtain ⟨i, j, hij⟩ := hnc
  have hxi : x i = c := sub_eq_zero.mp (abs_eq_zero.mp (hall i (Finset.mem_univ i)))
  have hxj : x j = c := sub_eq_zero.mp (abs_eq_zero.mp (hall j (Finset.mem_univ j)))
  exact hij (hxi.trans hxj.symm)

/-- Strict positivity of the minimal $L^1$ deviation around `ProbabilityTheory.centralSampleMedian`
whenever a nonempty finite real sample `x : Fin K → ℝ` is not constant. -/
theorem sum_abs_sub_centralSampleMedian_pos_of_exists_ne {K : ℕ} [NeZero K] {x : Fin K → ℝ}
    (hnc : ∃ i j, x i ≠ x j) :
    0 < ∑ i : Fin K, |x i - centralSampleMedian x| :=
  sum_abs_sub_pos_of_exists_ne hnc (centralSampleMedian x)

end MedianL1Optimality

/-! ### 5. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` skewed Bernoulli(`1/3`) witness on `Fin 2 → ℝ`: under i.i.d. draws
`X_0, X_1 ~ Ber(1, 0, 1/3)`, we have `μ = 1/3`, `σ² = 2/9 > 0`, `μ₃ = 2/27 ≠ 0`, `μ₄ = 2/27`,
`Cov(X̄, S²) = 1/27`, `Var(S²) = 5/81`, and `Var(X̄) = 1/9`. -/
theorem exists_nontrivial_sampleVarianceMoments_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : Fin 2 → Ω → ℝ),
      iIndepFun X P ∧ (∀ i, IdentDistrib (X i) (X 0) P P) ∧ MemLp (X 0) 4 P ∧
      ∫ ω, X 0 ω ∂P = 1 / 3 ∧
      variance (X 0) P = 2 / 9 ∧
      ∫ ω, (X 0 ω - ∫ ω', X 0 ω' ∂P) ^ 3 ∂P = 2 / 27 ∧
      ∫ ω, (X 0 ω - ∫ ω', X 0 ω' ∂P) ^ 4 ∂P = 2 / 27 ∧
      cov[fun ω ↦ sampleMean (X · ω), fun ω ↦ unbiasedSampleVariance (X · ω); P] = 1 / 27 ∧
      variance (fun ω ↦ unbiasedSampleVariance (X · ω)) P = 5 / 81 ∧
      variance (fun ω ↦ sampleMean (X · ω)) P = 1 / 9 := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨1 / 3, by constructor <;> norm_num⟩
  let Q : Measure ℝ := Ber((1 : ℝ), 0, p)
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ Q
  let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  have hind : iIndepFun X P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hident : ∀ i : Fin 2, IdentDistrib (X i) (X 0) P P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      rw [(measurePreserving_eval (fun _ : Fin 2 ↦ Q) i).map_eq,
        (measurePreserving_eval (fun _ : Fin 2 ↦ Q) 0).map_eq]⟩
  have hlaw0 : Measure.map (X 0) P = Q :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ Q) 0).map_eq
  have hbound_Q : ∀ᵐ y ∂Q, ‖y‖ ≤ 1 := by
    have hset : Q ({y : ℝ | ‖y‖ ≤ 1}ᶜ) = 0 :=
      bernoulliMeasure_apply_of_notMem_of_notMem p
        (measurableSet_le measurable_norm measurable_const).compl
        (by norm_num) (by norm_num)
    exact ae_iff.mpr hset
  have hL4 : MemLp (X 0) 4 P := by
    have hm0 : Measurable (X 0) := measurable_pi_apply 0
    have hae : ∀ᵐ ω ∂P, ‖X 0 ω‖ ≤ 1 :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ Q) 0).quasiMeasurePreserving.ae hbound_Q
    exact MemLp.of_bound hm0.aestronglyMeasurable 1 hae
  have hid0 : IdentDistrib (X 0) id P Q :=
    ⟨(measurable_pi_apply 0).aemeasurable, aemeasurable_id, by rw [Measure.map_id, hlaw0]⟩
  have hmu : ∫ ω, X 0 ω ∂P = 1 / 3 := by
    rw [hid0.integral_eq, integral_bernoulliMeasure]
    norm_num [p]
  have hsig : variance (X 0) P = 2 / 9 := by
    rw [hid0.variance_eq, variance_eq_integral aemeasurable_id, integral_bernoulliMeasure,
      integral_bernoulliMeasure]
    norm_num [p]
  have hmu3 : ∫ ω, (X 0 ω - ∫ ω', X 0 ω' ∂P) ^ 3 ∂P = 2 / 27 := by
    rw [hmu]
    have hid3 : IdentDistrib (fun ω ↦ (X 0 ω - 1 / 3) ^ 3) (fun y : ℝ ↦ (y - 1 / 3) ^ 3) P Q :=
      hid0.comp ((measurable_id.sub_const _).pow_const 3)
    rw [hid3.integral_eq, integral_bernoulliMeasure]
    norm_num [p]
  have hmu4 : ∫ ω, (X 0 ω - ∫ ω', X 0 ω' ∂P) ^ 4 ∂P = 2 / 27 := by
    rw [hmu]
    have hid4 : IdentDistrib (fun ω ↦ (X 0 ω - 1 / 3) ^ 4) (fun y : ℝ ↦ (y - 1 / 3) ^ 4) P Q :=
      hid0.comp ((measurable_id.sub_const _).pow_const 4)
    rw [hid4.integral_eq, integral_bernoulliMeasure]
    norm_num [p]
  have hcard : 2 ≤ Fintype.card (Fin 2) := by simp
  have hcov : cov[fun ω ↦ sampleMean (X · ω),
      fun ω ↦ unbiasedSampleVariance (X · ω); P] = 1 / 27 := by
    rw [covariance_sampleMean_unbiasedSampleVariance hcard hind hident hL4, hmu3, Fintype.card_fin]
    norm_num
  have hvarS2 : variance (fun ω ↦ unbiasedSampleVariance (X · ω)) P = 5 / 81 := by
    rw [variance_unbiasedSampleVariance hcard hind hident hL4, hmu4, hsig, Fintype.card_fin]
    norm_num
  have hvar_mean : variance (fun ω ↦ sampleMean (X · ω)) P = 1 / 9 := by
    rw [variance_sampleMean hind hident (hL4.mono_exponent (by norm_num)), hsig, Fintype.card_fin]
    norm_num
  exact ⟨Fin 2 → ℝ, inferInstance, inferInstance, P, inferInstance, X,
    hind, hident, hL4, hmu, hsig, hmu3, hmu4, hcov, hvarS2, hvar_mean⟩

/-- Concrete $L^1$ median-optimality witness on `Fin 3 → ℝ`: for `x = ![0, 0, 3]`,
`centralSampleMedian x = 0`, `sampleMean x = 1`, and the sum of absolute deviations around the
median (`3`) is strictly smaller than around the mean (`4`). -/
theorem exists_nontrivial_centralSampleMedian_l1_witness :
    ∃ x : Fin 3 → ℝ,
      centralSampleMedian x = 0 ∧
      sampleMean x = 1 ∧
      ∑ i : Fin 3, |x i - centralSampleMedian x| = 3 ∧
      ∑ i : Fin 3, |x i - sampleMean x| = 4 ∧
      ∑ i : Fin 3, |x i - centralSampleMedian x| < ∑ i : Fin 3, |x i - sampleMean x| := by
  let x : Fin 3 → ℝ := ![0, 0, 3]
  have hmed : centralSampleMedian x = 0 := by
    rw [centralSampleMedian_two_mul_add_one 1 x]
    refine le_antisymm ?_ ?_
    · rw [TauCeti.orderStatistic_le_iff]
      have hsub : ({(0 : Fin 3), 1} : Finset (Fin 3)) ⊆
          Finset.univ.filter fun l : Fin 3 ↦ x l ≤ 0 := by
        intro l hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl <;> norm_num [x]
      have hcard : 2 ≤ Finset.card (Finset.univ.filter fun l : Fin 3 ↦ x l ≤ 0) := by
        simpa using Finset.card_le_card hsub
      exact lt_of_lt_of_le (by decide : (1 : ℕ) < 2) hcard
    · refine not_lt.mp fun h ↦ ?_
      rw [TauCeti.orderStatistic_lt_iff] at h
      have hsub : (Finset.univ.filter fun l : Fin 3 ↦ x l < 0) ⊆ ∅ := by
        intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        fin_cases l <;> norm_num [x] at hl
      have hcard : Finset.card (Finset.univ.filter fun l : Fin 3 ↦ x l < 0) ≤ 1 := by
        calc
          Finset.card (Finset.univ.filter fun l : Fin 3 ↦ x l < 0) ≤
              Finset.card (∅ : Finset (Fin 3)) := Finset.card_le_card hsub
          _ ≤ 1 := by simp
      exact not_lt_of_ge hcard h
  have hmean : sampleMean x = 1 := by
    rw [sampleMean_apply, Fin.sum_univ_three, Fintype.card_fin]
    norm_num [x]
  have hl1_med : ∑ i : Fin 3, |x i - centralSampleMedian x| = 3 := by
    rw [hmed, Fin.sum_univ_three]
    norm_num [x]
  have hl1_mean : ∑ i : Fin 3, |x i - sampleMean x| = 4 := by
    rw [hmean, Fin.sum_univ_three]
    norm_num [x]
  refine ⟨x, hmed, hmean, hl1_med, hl1_mean, by linarith⟩

end Witnesses

end ProbabilityTheory
