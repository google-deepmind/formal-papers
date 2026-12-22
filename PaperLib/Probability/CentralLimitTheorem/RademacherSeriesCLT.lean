module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi

/-!
# Rademacher Sequence Space, Square-Summable Rademacher Series, and Multivariate CLT

This module develops three foundational components for Rademacher random series and their
multidimensional Gaussian limits:

1. **Canonical Rademacher sequence space**: `ProbabilityTheory.RademacherSeq` and its infinite
   product probability measure `ProbabilityTheory.rademacherSeqMeasure`, together with coordinate
   independence (`iIndepFun_rademacherSeq`), marginals (`measure_map_eval_rademacherSeq`), a.e.
   `±1` values (`ae_abs_eval_rademacherSeq_eq_one`), zero mean (`integral_eval_rademacherSeq`),
   unit variance (`integral_sq_eval_rademacherSeq`), and the exact characteristic function of any
   finite linear combination (`charFun_map_sum_rademacherSeq`).
2. **Almost-sure and `L²` convergence of square-summable Rademacher series**:
   `ProbabilityTheory.rademacherSeries`, Kolmogorov's $L^2$ maximal inequality
   (`prob_max_abs_sum_rademacherSeq_ge_le`), almost-sure convergence along any monotone finite
   exhaustion (`ae_tendsto_rademacherSeries`), `L²` membership (`memLp_two_rademacherSeries`), zero
   expectation (`integral_rademacherSeries_eq_zero`), $L^2$ inner-product covariance
   (`integral_rademacherSeries_mul`), and convergence of finite-sum characteristic functions
   (`tendsto_charFun_sum_rademacherSeries`).
3. **$K$-dimensional Rademacher-series central limit theorem**: the isotropic independent Gaussian
   vector measure `ProbabilityTheory.independentGaussianVectorMeasure` on
   `EuclideanSpace ℝ (Fin K)`, its characteristic function
   (`charFun_independentGaussianVectorMeasure`), convergence in distribution of $K$-dimensional
   shifted Rademacher series (`tendstoInDistribution_rademacherSeriesVec`), and the Portmanteau
   orthant probability limit (`tendsto_prob_forall_rademacherSeriesVec_ge`), accompanied by active
   positive and negative non-vacuity witnesses.

## Main declarations

* `ProbabilityTheory.RademacherSeq`, `ProbabilityTheory.rademacherSeqMeasure`,
  `ProbabilityTheory.iIndepFun_rademacherSeq`, `ProbabilityTheory.measure_map_eval_rademacherSeq`,
  `ProbabilityTheory.ae_abs_eval_rademacherSeq_eq_one`,
  `ProbabilityTheory.integral_eval_rademacherSeq`,
  `ProbabilityTheory.integral_sq_eval_rademacherSeq`,
  `ProbabilityTheory.charFun_map_sum_rademacherSeq`.
* `ProbabilityTheory.rademacherSeries`, `ProbabilityTheory.measurable_rademacherSeries`,
  `ProbabilityTheory.prob_max_abs_sum_rademacherSeq_ge_le`,
  `ProbabilityTheory.ae_tendsto_rademacherSeries`,
  `ProbabilityTheory.memLp_two_rademacherSeries`,
  `ProbabilityTheory.integral_rademacherSeries_eq_zero`,
  `ProbabilityTheory.integral_rademacherSeries_mul`,
  `ProbabilityTheory.tendsto_charFun_sum_rademacherSeries`.
* `ProbabilityTheory.independentGaussianVectorMeasure`,
  `ProbabilityTheory.charFun_independentGaussianVectorMeasure`,
  `ProbabilityTheory.tendstoInDistribution_rademacherSeriesVec`,
  `ProbabilityTheory.tendsto_prob_forall_rademacherSeriesVec_ge`.
* `ProbabilityTheory.exists_rademacherSeriesVec_clt_witness`,
  `ProbabilityTheory.not_tendstoInDistribution_rademacherSeriesVec_of_nonnegligible`,
  `ProbabilityTheory.not_ae_tendsto_rademacherSeries_const_one`.

## References

* Rodrigo Angelo, Max Wenqiang Xu, *Oscillations of random multiplicative functions under
  initial bias*, arXiv:2411.14447 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Canonical Rademacher Sequence Space -/

section RademacherSeq

/-- Canonical Rademacher sequence space indexed by `ι`. -/
abbrev RademacherSeq (ι : Type*) : Type _ := ι → ℝ

/-- Infinite product probability measure of independent symmetric `±1` Rademacher coordinates on
`RademacherSeq ι`. -/
noncomputable def rademacherSeqMeasure (ι : Type*) : Measure (RademacherSeq ι) :=
  Measure.infinitePi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure

/-- Definitional unfolding of `ProbabilityTheory.rademacherSeqMeasure`. -/
theorem rademacherSeqMeasure_def (ι : Type*) :
    rademacherSeqMeasure ι =
      Measure.infinitePi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure := rfl

/-- The canonical Rademacher sequence measure is a probability measure. -/
instance instIsProbabilityMeasureRademacherSeqMeasure (ι : Type*) :
    IsProbabilityMeasure (rademacherSeqMeasure ι) := by
  rw [rademacherSeqMeasure_def]
  infer_instance

/-- The coordinate projections on `RademacherSeq ι` are mutually independent under
`rademacherSeqMeasure ι`. -/
theorem iIndepFun_rademacherSeq (ι : Type*) :
    iIndepFun (fun (i : ι) (ω : RademacherSeq ι) ↦ ω i) (rademacherSeqMeasure ι) := by
  rw [rademacherSeqMeasure_def]
  exact iIndepFun_infinitePi (P := fun _ : ι ↦ TauCeti.Probability.rademacherMeasure)
    (X := fun _ x ↦ x) fun _ ↦ measurable_id

/-- Each coordinate marginal of `rademacherSeqMeasure ι` is `TauCeti.Probability.rademacherMeasure`.
-/
@[simp]
theorem measure_map_eval_rademacherSeq (ι : Type*) (i : ι) :
    (rademacherSeqMeasure ι).map (fun ω : RademacherSeq ι ↦ ω i) =
      TauCeti.Probability.rademacherMeasure := by
  rw [rademacherSeqMeasure_def]
  exact Measure.infinitePi_map_eval (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) i

/-- Every coordinate of `rademacherSeqMeasure ι` has absolute value `1` almost surely. -/
theorem ae_abs_eval_rademacherSeq_eq_one (ι : Type*) (i : ι) :
    ∀ᵐ ω ∂(rademacherSeqMeasure ι), |ω i| = 1 := by
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (measure_map_eval_rademacherSeq ι i)] with ω hω
  rcases hω with h1 | h1 <;> simp [h1]

/-- Every coordinate projection on `RademacherSeq ι` is integrable under `rademacherSeqMeasure ι`.
-/
@[simp]
theorem integrable_eval_rademacherSeq (ι : Type*) (i : ι) :
    Integrable (fun ω : RademacherSeq ι ↦ ω i) (rademacherSeqMeasure ι) := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_pi_apply i).aestronglyMeasurable ?_
  filter_upwards [ae_abs_eval_rademacherSeq_eq_one ι i] with ω hω
  simp [Real.norm_eq_abs, hω]

/-- Every squared coordinate projection on `RademacherSeq ι` is integrable under
`rademacherSeqMeasure ι`. -/
@[simp]
theorem integrable_sq_eval_rademacherSeq (ι : Type*) (i : ι) :
    Integrable (fun ω : RademacherSeq ι ↦ ω i ^ 2) (rademacherSeqMeasure ι) := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_abs_eval_rademacherSeq_eq_one ι i] with ω hω
  simp [← sq_abs, hω]

/-- Every coordinate of `rademacherSeqMeasure ι` has mean zero. -/
@[simp]
theorem integral_eval_rademacherSeq (ι : Type*) (i : ι) :
    ∫ ω : RademacherSeq ι, ω i ∂(rademacherSeqMeasure ι) = 0 := by
  rw [← TauCeti.Probability.integral_id_rademacherMeasure, ← measure_map_eval_rademacherSeq ι i,
    integral_map (measurable_pi_apply i : Measurable fun ω : RademacherSeq ι ↦ ω i).aemeasurable
      (by fun_prop)]

/-- Every coordinate of `rademacherSeqMeasure ι` has second moment one. -/
@[simp]
theorem integral_sq_eval_rademacherSeq (ι : Type*) (i : ι) :
    ∫ ω : RademacherSeq ι, ω i ^ 2 ∂(rademacherSeqMeasure ι) = 1 := by
  have h1 : (fun ω : RademacherSeq ι ↦ ω i ^ 2) =ᵐ[rademacherSeqMeasure ι] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_abs_eval_rademacherSeq_eq_one ι i] with ω hω
    rw [← sq_abs, hω, one_pow]
  rw [integral_congr_ae h1, integral_const, probReal_univ, smul_eq_mul, mul_one]

private lemma integral_mul_eq_mul_integral_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℝ} (hfg : f ⟂ᵢ[μ] g)
    (hf : Measurable f) (hg : Measurable g) :
    ∫ ω, f ω * g ω ∂μ = (∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ) := by
  calc ∫ ω, f ω * g ω ∂μ
      = ∫ p : ℝ × ℝ, p.1 * p.2 ∂(μ.map fun ω ↦ (f ω, g ω)) := by
        rw [integral_map (hf.prodMk hg).aemeasurable (by fun_prop)]
    _ = ∫ p : ℝ × ℝ, p.1 * p.2 ∂((μ.map f).prod (μ.map g)) := by
        rw [hfg.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
    _ = (∫ x, x ∂(μ.map f)) * (∫ y, y ∂(μ.map g)) := integral_prod_mul id id
    _ = (∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ) := by
        rw [integral_map (f := fun x : ℝ ↦ x) hf.aemeasurable (by fun_prop),
          integral_map (f := fun x : ℝ ↦ x) hg.aemeasurable (by fun_prop)]

/-- Distinct coordinates of `rademacherSeqMeasure ι` are orthogonal in `L²`. -/
theorem integral_mul_eval_rademacherSeq {ι : Type*} {i j : ι} (hij : i ≠ j) :
    ∫ ω : RademacherSeq ι, ω i * ω j ∂(rademacherSeqMeasure ι) = 0 := by
  have hind : (fun ω : RademacherSeq ι ↦ ω i) ⟂ᵢ[rademacherSeqMeasure ι] (fun ω ↦ ω j) :=
    (iIndepFun_rademacherSeq ι).indepFun hij
  rw [integral_mul_eq_mul_integral_of_indepFun hind (measurable_pi_apply i) (measurable_pi_apply j),
    integral_eval_rademacherSeq, integral_eval_rademacherSeq, mul_zero]

/-- Any finite Rademacher linear combination has exact second moment equal to the sum of squared
weights. -/
@[simp]
theorem integral_sq_sum_rademacherSeq (ι : Type*) (s : Finset ι) (c : ι → ℝ) :
    ∫ ω : RademacherSeq ι, (∑ i ∈ s, c i * ω i) ^ 2 ∂(rademacherSeqMeasure ι) =
      ∑ i ∈ s, c i ^ 2 := by
  classical
  have hint : ∀ i ∈ s, ∀ j ∈ s,
      Integrable (fun ω : RademacherSeq ι ↦ (c i * ω i) * (c j * ω j))
        (rademacherSeqMeasure ι) := fun i _ j _ ↦ by
    refine Integrable.mono' (integrable_const (|c i| * |c j|))
      (((measurable_const_mul (c i)).comp (measurable_pi_apply i)).mul
        ((measurable_const_mul (c j)).comp (measurable_pi_apply j))).aestronglyMeasurable ?_
    filter_upwards [ae_abs_eval_rademacherSeq_eq_one ι i,
      ae_abs_eval_rademacherSeq_eq_one ι j] with ω hi hj
    simp [hi, hj]
  have hsq : (fun ω : RademacherSeq ι ↦ (∑ i ∈ s, c i * ω i) ^ 2) =
      fun ω ↦ ∑ i ∈ s, ∑ j ∈ s, (c i * ω i) * (c j * ω j) := by
    ext ω; rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [hsq, integral_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦ hint i hi j hj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum _ fun j hj ↦ hint i hi j hj, Finset.sum_eq_single i]
  · simp_rw [show ∀ ω : RademacherSeq ι, (c i * ω i) * (c i * ω i) = c i ^ 2 * ω i ^ 2 from
      fun _ ↦ by ring, integral_const_mul, integral_sq_eval_rademacherSeq, mul_one]
  · intro j hj hji
    simp_rw [show ∀ ω : RademacherSeq ι, (c i * ω i) * (c j * ω j) = (c i * c j) * (ω i * ω j)
      from fun _ ↦ by ring, integral_const_mul, integral_mul_eval_rademacherSeq hji.symm, mul_zero]
  · exact fun hi_not ↦ absurd hi hi_not

/-- Characteristic function of any finite Rademacher linear combination. -/
@[simp]
theorem charFun_map_sum_rademacherSeq (ι : Type*) (s : Finset ι) (c : ι → ℝ) (t : ℝ) :
    charFun ((rademacherSeqMeasure ι).map fun ω : RademacherSeq ι ↦ ∑ i ∈ s, c i * ω i) t =
      ∏ i ∈ s, (Real.cos (t * c i) : ℂ) := by
  have hind : iIndepFun (s.restrict fun (i : ι) (ω : RademacherSeq ι) ↦ c i * ω i)
      (rademacherSeqMeasure ι) :=
    (iIndepFun_iff_finset.mp ((iIndepFun_rademacherSeq ι).comp (fun i x ↦ c i * x)
      fun i ↦ measurable_const_mul (c i))) s
  have hm : ∀ i ∈ s, AEMeasurable (fun ω : RademacherSeq ι ↦ c i * ω i) (rademacherSeqMeasure ι) :=
    fun i _ ↦ ((measurable_const_mul (c i)).comp (measurable_pi_apply i)).aemeasurable
  have hprod := congr_fun (hind.charFun_map_fun_finsetSum_eq_prod hm) t
  rw [Finset.prod_apply] at hprod
  refine hprod.trans (Finset.prod_congr rfl fun i hi ↦ ?_)
  rw [charFun_apply_real, integral_map (hm i hi) (by fun_prop),
    ← TauCeti.Probability.charFun_rademacherMeasure (t * c i),
    ← measure_map_eval_rademacherSeq ι i, charFun_apply_real,
    integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_); simp [mul_assoc]
end RademacherSeq

/-! ### Almost-Sure & `L²` Convergence of Square-Summable Rademacher Series -/

section RademacherSeries

/-- Canonical Rademacher series along a sequence of finite index sets `F : ℕ → Finset ι` with
weights `w : ι → ℝ`, defined pointwise via `Filter.limUnder Filter.atTop`. -/
noncomputable def rademacherSeries (ι : Type*) (F : ℕ → Finset ι) (w : ι → ℝ)
    (ω : RademacherSeq ι) : ℝ :=
  Filter.limUnder Filter.atTop fun n ↦ ∑ i ∈ F n, w i * ω i

/-- Definitional unfolding of `ProbabilityTheory.rademacherSeries`. -/
theorem rademacherSeries_def (ι : Type*) (F : ℕ → Finset ι) (w : ι → ℝ)
    (ω : RademacherSeq ι) :
    rademacherSeries ι F w ω = Filter.limUnder Filter.atTop fun n ↦ ∑ i ∈ F n, w i * ω i := rfl

private lemma measurable_sum_rademacherSeq {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    Measurable (fun ω : RademacherSeq ι ↦ ∑ i ∈ s, w i * ω i) :=
  Finset.measurable_sum s fun i _ ↦ (measurable_const_mul (w i)).comp (measurable_pi_apply i)

/-- Strong measurability of `ProbabilityTheory.rademacherSeries`. -/
@[fun_prop]
theorem stronglyMeasurable_rademacherSeries (ι : Type*) (F : ℕ → Finset ι) (w : ι → ℝ) :
    StronglyMeasurable (rademacherSeries ι F w) :=
  StronglyMeasurable.limUnder fun n ↦ (measurable_sum_rademacherSeq (F n) w).stronglyMeasurable

/-- Measurability of `ProbabilityTheory.rademacherSeries`. -/
@[fun_prop]
theorem measurable_rademacherSeries (ι : Type*) (F : ℕ → Finset ι) (w : ι → ℝ) :
    Measurable (rademacherSeries ι F w) :=
  (stronglyMeasurable_rademacherSeries ι F w).measurable

/-- A Rademacher series with identically zero weights is zero. -/
@[simp]
theorem rademacherSeries_zero (ι : Type*) (F : ℕ → Finset ι) (ω : RademacherSeq ι) :
    rademacherSeries ι F 0 ω = 0 := by
  simp [rademacherSeries_def, tendsto_const_nhds.limUnder_eq]

/-- A Rademacher series over constant empty index sets is zero. -/
@[simp]
theorem rademacherSeries_empty (ι : Type*) (w : ι → ℝ) (ω : RademacherSeq ι) :
    rademacherSeries ι (fun _ ↦ ∅) w ω = 0 := by
  simp [rademacherSeries_def, tendsto_const_nhds.limUnder_eq]

/-- A Rademacher series over a constant finite index set evaluates to the finite sum. -/
@[simp]
theorem rademacherSeries_const (ι : Type*) (s : Finset ι) (w : ι → ℝ) (ω : RademacherSeq ι) :
    rademacherSeries ι (fun _ ↦ s) w ω = ∑ i ∈ s, w i * ω i :=
  tendsto_const_nhds.limUnder_eq

private lemma integrable_sum_rademacherSeq {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    Integrable (fun ω : RademacherSeq ι ↦ ∑ i ∈ s, w i * ω i) (rademacherSeqMeasure ι) :=
  integrable_finsetSum s fun i _ ↦ (integrable_eval_rademacherSeq ι i).const_mul (w i)

private lemma integrable_sq_sum_rademacherSeq {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    Integrable (fun ω : RademacherSeq ι ↦ (∑ i ∈ s, w i * ω i) ^ 2) (rademacherSeqMeasure ι) := by
  refine Integrable.mono' (integrable_const ((∑ i ∈ s, |w i|) ^ 2))
    ((measurable_sum_rademacherSeq s w).pow_const 2).aestronglyMeasurable ?_
  have h_ae : ∀ᵐ ω ∂(rademacherSeqMeasure ι), ∀ i ∈ s, |ω i| = 1 :=
    (ae_ball_iff s.countable_toSet).mpr fun i _ ↦ ae_abs_eval_rademacherSeq_eq_one ι i
  filter_upwards [h_ae] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [abs_mul, hω i hi, mul_one]

private lemma integral_sum_rademacherSeq_eq_zero {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    ∫ ω : RademacherSeq ι, ∑ i ∈ s, w i * ω i ∂(rademacherSeqMeasure ι) = 0 := by
  rw [integral_finsetSum _ fun i _ ↦ (integrable_eval_rademacherSeq ι i).const_mul (w i)]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [integral_const_mul, integral_eval_rademacherSeq, mul_zero]

private lemma prod_mul_measureReal_max_abs_sum_le {ι : Type*} {s : ℕ → Finset ι}
    (hs : Monotone s) (w : ι → ℝ) (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ε ^ 2 * (rademacherSeqMeasure ι).real
        {ω : RademacherSeq ι | ∃ k ≤ N, ε ≤ |∑ i ∈ s k, w i * ω i|} ≤
      ∑ i ∈ s N, w i ^ 2 := by
  classical
  let μ := rademacherSeqMeasure ι
  let S : ℕ → RademacherSeq ι → ℝ := fun k ω ↦ ∑ i ∈ s k, w i * ω i
  let E : ℕ → Set (RademacherSeq ι) :=
    fun k ↦ {ω | ε ≤ |S k ω| ∧ ∀ j < k, |S j ω| < ε}
  have hS_meas : ∀ k, Measurable (S k) := fun k ↦ measurable_sum_rademacherSeq (s k) w
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦ by
    have hset : E k = {ω | ε ≤ |S k ω|} ∩ ⋂ j : ℕ, ⋂ (_ : j < k), {ω | |S j ω| < ε} := by
      ext ω; simp [E]
    rw [hset]
    exact (measurableSet_le measurable_const (continuous_abs.measurable.comp (hS_meas k))).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (continuous_abs.measurable.comp (hS_meas j)) measurable_const)
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    intro ω hj hk
    rcases lt_or_gt_of_ne hjk with hlt | hlt
    · exact not_lt_of_ge hj.1 (hk.2 j hlt)
    · exact not_lt_of_ge hk.1 (hj.2 k hlt)
  have h_union : {ω : RademacherSeq ι | ∃ k ≤ N, ε ≤ |S k ω|} =
      ⋃ k ∈ Finset.range (N + 1), E k := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
      exists_prop]
    constructor
    · rintro ⟨k, hkN, hkε⟩
      let m := Nat.find (⟨k, hkε⟩ : ∃ m, ε ≤ |S m ω|)
      exact ⟨m, (Nat.find_min' _ hkε).trans hkN, Nat.find_spec (⟨k, hkε⟩ : ∃ m, ε ≤ |S m ω|),
        fun j hj ↦ not_le.mp (Nat.find_min _ hj)⟩
    · rintro ⟨k, hkN, hkε, _⟩; exact ⟨k, hkN, hkε⟩
  have hSN_sq : Integrable (fun ω ↦ S N ω ^ 2) μ := integrable_sq_sum_rademacherSeq (s N) w
  have h_step : ∀ k ≤ N, ε ^ 2 * μ.real (E k) ≤ ∫ ω in E k, S N ω ^ 2 ∂μ := by
    intro k hkN
    have hk_sub : s k ⊆ s N := hs hkN
    have hdiff_eq : ∀ ω : RademacherSeq ι, S N ω - S k ω = ∑ i ∈ s N \ s k, w i * ω i := fun ω ↦ by
      dsimp only [S]; rw [← Finset.sum_sdiff hk_sub, add_sub_cancel_right]
    have h_indep : IndepFun ((E k).indicator (S k)) (fun ω ↦ S N ω - S k ω) μ := by
      let T₁ := s k; let T₂ := s N \ s k
      let f₁ : (T₁ → ℝ) → ℝ := fun u ↦ if (ε ≤ |∑ i : T₁, w i.val * u i| ∧
          ∀ j < k, |∑ i : T₁, if i.val ∈ s j then w i.val * u i else 0| < ε) then
        ∑ i : T₁, w i.val * u i else 0
      let f₂ : (T₂ → ℝ) → ℝ := fun v ↦ ∑ i : T₂, w i.val * v i
      have hf₁_meas : Measurable f₁ := by
        have hm0 : Measurable (fun u : T₁ → ℝ ↦ ∑ i : T₁, w i.val * u i) :=
          Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).const_mul _
        have hmj : ∀ j, Measurable (fun u : T₁ → ℝ ↦
            ∑ i : T₁, if i.val ∈ s j then w i.val * u i else 0) := fun j ↦
          Finset.measurable_sum Finset.univ fun i _ ↦ by
            by_cases hij : i.val ∈ s j
            · simp only [hij, ↓reduceIte]
              exact (measurable_const_mul (w i.val)).comp (measurable_pi_apply i)
            · simp only [hij, ↓reduceIte]; exact measurable_const
        have hset : MeasurableSet {u : T₁ → ℝ | ε ≤ |∑ i : T₁, w i.val * u i| ∧
            ∀ j < k, |∑ i : T₁, if i.val ∈ s j then w i.val * u i else 0| < ε} := by
          have h_eq : {u : T₁ → ℝ | ε ≤ |∑ i : T₁, w i.val * u i| ∧
              ∀ j < k, |∑ i : T₁, if i.val ∈ s j then w i.val * u i else 0| < ε} =
              {u | ε ≤ |∑ i : T₁, w i.val * u i|} ∩ ⋂ j : ℕ, ⋂ (_ : j < k),
                {u | |∑ i : T₁, if i.val ∈ s j then w i.val * u i else 0| < ε} := by ext u; simp
          rw [h_eq]
          exact (measurableSet_le measurable_const (continuous_abs.measurable.comp hm0)).inter
            (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
              measurableSet_lt (continuous_abs.measurable.comp (hmj j)) measurable_const)
        exact Measurable.ite hset hm0 measurable_const
      have hf₂_meas : Measurable f₂ :=
        Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).const_mul _
      have h_eq₁ : (fun ω : RademacherSeq ι ↦ f₁ (fun i : T₁ ↦ ω i.val)) =
        (E k).indicator (S k) := by
        ext ω
        have hsum_eq : ∑ i : T₁, w i.val * ω i.val = S k ω := by
          dsimp only [S, T₁]; rw [← Finset.sum_attach (s k) fun i ↦ w i * ω i]; rfl
        have hsum_j : ∀ j < k, (∑ i : T₁, if i.val ∈ s j then w i.val * ω i.val else 0) =
          S j ω := by
          intro j hjk; dsimp only [S, T₁]; rw [← Finset.sum_filter]
          exact Finset.sum_bij (fun i _ ↦ i.val) (fun i hi ↦ by simpa using hi)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun x hx ↦ ⟨⟨x, hs hjk.le hx⟩, by simpa using hx, rfl⟩) (fun _ _ ↦ rfl)
        dsimp only [f₁, E]; rw [Set.indicator_apply]; simp only [Set.mem_ofPred_eq, hsum_eq]
        have hcond : (ε ≤ |S k ω| ∧ ∀ j < k,
            |∑ i : T₁, if i.val ∈ s j then w i.val * ω i.val else 0| < ε) ↔
            (ε ≤ |S k ω| ∧ ∀ j < k, |S j ω| < ε) :=
          and_congr_right fun _ ↦ forall₂_congr fun j hj ↦ by rw [hsum_j j hj]
        exact ite_congr (propext hcond) (fun _ ↦ rfl) (fun _ ↦ rfl)
      have h_eq₂ : (fun ω : RademacherSeq ι ↦ f₂ (fun i : T₂ ↦ ω i.val)) =
          fun ω ↦ S N ω - S k ω := by
        ext ω; rw [hdiff_eq ω]; dsimp only [f₂, T₂]
        rw [← Finset.sum_attach (s N \ s k) fun i ↦ w i * ω i]; rfl
      rw [← h_eq₁, ← h_eq₂]
      exact ((iIndepFun_rademacherSeq ι).indepFun_finset T₁ T₂ disjoint_sdiff_self_right
        (fun i ↦ measurable_pi_apply i)).comp hf₁_meas hf₂_meas
    have h_cross : ∫ ω in E k, S k ω * (S N ω - S k ω) ∂μ = 0 := by
      have h_ind_eq : (fun ω ↦ (E k).indicator (S k) ω * (S N ω - S k ω)) =
          (E k).indicator (fun ω ↦ S k ω * (S N ω - S k ω)) := by
        ext ω; by_cases hω : ω ∈ E k <;> simp [hω]
      rw [← integral_indicator (hE_meas k), ← h_ind_eq,
        integral_mul_eq_mul_integral_of_indepFun h_indep ((hS_meas k).indicator (hE_meas k))
          ((hS_meas N).sub (hS_meas k)),
        show (fun ω ↦ S N ω - S k ω) = fun ω ↦ ∑ i ∈ s N \ s k, w i * ω i from funext hdiff_eq,
        integral_sum_rademacherSeq_eq_zero, mul_zero]
    have hint1 : IntegrableOn (fun ω ↦ S k ω ^ 2) (E k) μ :=
      (integrable_sq_sum_rademacherSeq (s k) w).integrableOn
    have hint2 : IntegrableOn (fun ω ↦ 2 * (S k ω * (S N ω - S k ω))) (E k) μ := by
      have h1 := integrable_sq_sum_rademacherSeq (s k) w
      have h2 := integrable_sq_sum_rademacherSeq (s N \ s k) w
      have h_mul : Integrable (fun ω ↦ S k ω * (S N ω - S k ω)) μ := by
        refine (h1.add h2).mono' ((hS_meas k).mul ((hS_meas N).sub
          (hS_meas k))).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
        rw [hdiff_eq ω, Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
        nlinarith [sq_abs (S k ω), sq_abs (∑ i ∈ s N \ s k, w i * ω i),
          sq_nonneg (|S k ω| - |∑ i ∈ s N \ s k, w i * ω i|),
          mul_nonneg (abs_nonneg (S k ω)) (abs_nonneg (∑ i ∈ s N \ s k, w i * ω i))]
      exact (h_mul.const_mul 2).integrableOn
    have hint3 : IntegrableOn (fun ω ↦ (S N ω - S k ω) ^ 2) (E k) μ := by
      rw [show (fun ω ↦ (S N ω - S k ω) ^ 2) = fun ω ↦ (∑ i ∈ s N \ s k, w i * ω i) ^ 2 from
        funext fun ω ↦ by rw [hdiff_eq ω]]
      exact (integrable_sq_sum_rademacherSeq (s N \ s k) w).integrableOn
    have hint12 : IntegrableOn (fun ω ↦ S k ω ^ 2 + 2 * (S k ω * (S N ω - S k ω))) (E k) μ :=
      hint1.add hint2
    have h_split : ∫ ω in E k, S N ω ^ 2 ∂μ =
        ∫ ω in E k, S k ω ^ 2 ∂μ + ∫ ω in E k, 2 * (S k ω * (S N ω - S k ω)) ∂μ +
          ∫ ω in E k, (S N ω - S k ω) ^ 2 ∂μ := by
      calc ∫ ω in E k, S N ω ^ 2 ∂μ
          = ∫ ω in E k, (S k ω ^ 2 + 2 * (S k ω * (S N ω - S k ω))) +
              (S N ω - S k ω) ^ 2 ∂μ :=
            setIntegral_congr_fun (hE_meas k) fun ω _ ↦ by ring
        _ = ∫ ω in E k, S k ω ^ 2 + 2 * (S k ω * (S N ω - S k ω)) ∂μ +
              ∫ ω in E k, (S N ω - S k ω) ^ 2 ∂μ :=
            integral_add hint12 hint3
        _ = _ := congrArg (· + _) (integral_add (f := fun ω ↦ S k ω ^ 2)
              (g := fun ω ↦ 2 * (S k ω * (S N ω - S k ω))) hint1 hint2)
    have h_cross2 : ∫ ω in E k, 2 * (S k ω * (S N ω - S k ω)) ∂μ = 0 := by
      rw [integral_const_mul, h_cross, mul_zero]
    have h_diff_nn : 0 ≤ ∫ ω in E k, (S N ω - S k ω) ^ 2 ∂μ :=
      setIntegral_nonneg (hE_meas k) fun _ _ ↦ sq_nonneg _
    have h_eps : ε ^ 2 * μ.real (E k) ≤ ∫ ω in E k, S k ω ^ 2 ∂μ := by
      have h_const := setIntegral_const (c := ε ^ 2) (μ := μ) (s := E k)
      rw [smul_eq_mul, mul_comm] at h_const; rw [← h_const]
      refine setIntegral_mono_on (integrableOn_const (C := ε ^ 2)) hint1 (hE_meas k) fun ω hω ↦ ?_
      rw [← sq_abs (S k ω)]; exact pow_le_pow_left₀ hε hω.1 2
    linarith
  calc ε ^ 2 * μ.real {ω : RademacherSeq ι | ∃ k ≤ N, ε ≤ |S k ω|}
      = ε ^ 2 * μ.real (⋃ k ∈ Finset.range (N + 1), E k) := by rw [h_union]
    _ = ∑ k ∈ Finset.range (N + 1), ε ^ 2 * μ.real (E k) := by
        rw [measureReal_biUnion_finset (fun k _ j _ hkj ↦ hE_disj hkj) (fun k _ ↦ hE_meas k),
          Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range (N + 1), ∫ ω in E k, S N ω ^ 2 ∂μ :=
        Finset.sum_le_sum fun k hk ↦ h_step k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    _ = ∫ ω in ⋃ k ∈ Finset.range (N + 1), E k, S N ω ^ 2 ∂μ :=
        (integral_biUnion_finset (Finset.range (N + 1)) (fun k _ ↦ hE_meas k)
          (fun k _ j _ hkj ↦ hE_disj hkj) (fun _ _ ↦ hSN_sq.integrableOn)).symm
    _ ≤ ∫ ω, S N ω ^ 2 ∂μ :=
        setIntegral_le_integral hSN_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
    _ = ∑ i ∈ s N, w i ^ 2 := integral_sq_sum_rademacherSeq ι (s N) w

/-- **Kolmogorov's $L^2$ maximal inequality for Rademacher partial sums**: for any monotone
sequence `s : ℕ → Finset ι`, weights `w : ι → ℝ`, horizon `N : ℕ`, and threshold `ε > 0`, the
exceedance probability is bounded by `(∑ i ∈ s N, w i ^ 2) / ε ^ 2`. -/
theorem prob_max_abs_sum_rademacherSeq_ge_le {ι : Type*} {s : ℕ → Finset ι} (hs : Monotone s)
    (w : ι → ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (rademacherSeqMeasure ι).real
        {ω : RademacherSeq ι | ∃ k ≤ N, ε ≤ |∑ i ∈ s k, w i * ω i|} ≤
      (∑ i ∈ s N, w i ^ 2) / ε ^ 2 := by
  rw [le_div_iff₀' (sq_pos_of_pos hε)]
  exact prod_mul_measureReal_max_abs_sum_le hs w N hε.le

private lemma tendsto_finset_exhaustion {ι : Type*} {F : ℕ → Finset ι} (hF_mono : Monotone F)
    (hF_cov : ⋃ n, (F n : Set ι) = Set.univ) : Tendsto F atTop atTop := by
  classical
  rw [tendsto_atTop_atTop]
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨0, fun _ _ ↦ Finset.empty_subset _⟩
  | @insert a t _ ih =>
    obtain ⟨N₁, hN₁⟩ := ih
    have ha : a ∈ ⋃ n, (F n : Set ι) := hF_cov ▸ Set.mem_univ a
    rw [Set.mem_iUnion] at ha
    obtain ⟨N₂, hN₂⟩ := ha
    exact ⟨max N₁ N₂, fun n hn ↦ Finset.insert_subset_iff.mpr
      ⟨hF_mono (le_trans (le_max_right N₁ N₂) hn) hN₂,
        hN₁ n (le_trans (le_max_left N₁ N₂) hn)⟩⟩

private lemma tendsto_sum_exhaustion_tsum {ι : Type*} {F : ℕ → Finset ι} (hF_mono : Monotone F)
    (hF_cov : ⋃ n, (F n : Set ι) = Set.univ) {a : ι → ℝ} (ha : Summable a) :
    Tendsto (fun n ↦ ∑ i ∈ F n, a i) atTop (𝓝 (∑' i, a i)) :=
  ha.hasSum.comp (tendsto_finset_exhaustion hF_mono hF_cov)

/-- Almost-sure convergence of square-summable Rademacher series along any monotone finite
exhaustion. -/
theorem ae_tendsto_rademacherSeries {ι : Type*} {F : ℕ → Finset ι} (hF_mono : Monotone F)
    (hF_cov : ⋃ n, (F n : Set ι) = Set.univ) {w : ι → ℝ} (hw : Summable fun i ↦ w i ^ 2) :
    ∀ᵐ ω ∂(rademacherSeqMeasure ι),
      Tendsto (fun n ↦ ∑ i ∈ F n, w i * ω i) atTop (𝓝 (rademacherSeries ι F w ω)) := by
  classical
  let μ := rademacherSeqMeasure ι
  let S : ℕ → RademacherSeq ι → ℝ := fun n ω ↦ ∑ i ∈ F n, w i * ω i
  have h_sum_lim : Tendsto (fun n ↦ ∑ i ∈ F n, w i ^ 2) atTop (𝓝 (∑' i, w i ^ 2)) :=
    tendsto_sum_exhaustion_tsum hF_mono hF_cov hw
  have h_tail_small : ∀ k : ℕ, ∃ m : ℕ,
      (∑' i, w i ^ 2) - ∑ i ∈ F m, w i ^ 2 ≤ (1 / 8 : ℝ) ^ k := fun k ↦ by
    obtain ⟨m, hm⟩ := ((tendsto_order.mp h_sum_lim).1 ((∑' i, w i ^ 2) - (1 / 8 : ℝ) ^ k)
      (sub_lt_self _ (by positivity))).exists
    exact ⟨m, by linarith⟩
  choose m hm_tail using h_tail_small
  let B : ℕ → Set (RademacherSeq ι) := fun k ↦
    {ω | ∃ j : ℕ, (1 / 2 : ℝ) ^ k ≤ |S (m k + j) ω - S (m k) ω|}
  have hB_bound : ∀ k, μ (B k) ≤ ((1 / 2 : ℝ≥0∞) ^ k) := fun k ↦ by
    let s : ℕ → Finset ι := fun j ↦ F (m k + j) \ F (m k)
    have hs : Monotone s := fun i j hij ↦
      Finset.sdiff_subset_sdiff (hF_mono (Nat.add_le_add_left hij (m k))) Finset.Subset.rfl
    let A : ℕ → Set (RademacherSeq ι) := fun N ↦
      {ω | ∃ j ≤ N, (1 / 2 : ℝ) ^ k ≤ |∑ i ∈ s j, w i * ω i|}
    have hA_mono : Monotone A := fun i j hij ω ⟨u, hu, huε⟩ ↦ ⟨u, hu.trans hij, huε⟩
    have hB_eq : B k = ⋃ N, A N := by
      ext ω; simp only [B, A, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨j, hj⟩; refine ⟨j, j, le_rfl, ?_⟩
        simpa [S, s, Finset.sum_sdiff_eq_sub (hF_mono (Nat.le_add_right (m k) j))] using hj
      · rintro ⟨N, j, _, hj⟩; refine ⟨j, ?_⟩
        simpa [S, s, Finset.sum_sdiff_eq_sub (hF_mono (Nat.le_add_right (m k) j))] using hj
    have hA_bound : ∀ N, μ (A N) ≤ ((1 / 2 : ℝ≥0∞) ^ k) := fun N ↦ by
      have hreal := prob_max_abs_sum_rademacherSeq_ge_le hs w N
        (ε := (1 / 2 : ℝ) ^ k) (by positivity)
      have h_sN : ∑ i ∈ s N, w i ^ 2 ≤ (1 / 8 : ℝ) ^ k := by
        dsimp only [s]
        rw [Finset.sum_sdiff_eq_sub (hF_mono (Nat.le_add_right (m k) N))]
        have hle := hw.sum_le_tsum (F (m k + N)) fun _ _ ↦ sq_nonneg _
        linarith [hm_tail k]
      have h_div : (∑ i ∈ s N, w i ^ 2) / ((1 / 2 : ℝ) ^ k) ^ 2 ≤ (1 / 2 : ℝ) ^ k := by
        calc (∑ i ∈ s N, w i ^ 2) / ((1 / 2 : ℝ) ^ k) ^ 2
            ≤ ((1 / 8 : ℝ) ^ k) / ((1 / 2 : ℝ) ^ k) ^ 2 :=
              div_le_div_of_nonneg_right h_sN (sq_nonneg _)
          _ = (1 / 2 : ℝ) ^ k := by
              rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ 2) by norm_num,
                mul_pow, ← pow_mul, mul_comm 2 k, pow_mul, mul_div_cancel_right₀]
              positivity
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (A N))]
      refine (ENNReal.ofReal_le_ofReal (hreal.trans h_div)).trans_eq ?_
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat]
      norm_num
    rw [hB_eq, hA_mono.measure_iUnion]
    exact iSup_le hA_bound
  have h_summable : ∑' k : ℕ, μ (B k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hB_bound)
    rw [ENNReal.tsum_geometric]; norm_num
  filter_upwards [ae_eventually_notMem h_summable] with ω hω
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hω
  have h_cauchy : CauchySeq (fun n ↦ S n ω) := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨k, hk_pow⟩ :=
      exists_pow_lt_of_lt_one (div_pos hδ two_pos) (by norm_num : (1 / 2 : ℝ) < 1)
    let K := max k K₀
    have hK_pow : 2 * (1 / 2 : ℝ) ^ K < δ := by
      have hpow_le : (1 / 2 : ℝ) ^ K ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left k K₀)
      linarith
    have hnot : ω ∉ B K := hK₀ K (le_max_right k K₀)
    simp only [B, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    refine ⟨m K, fun p hp q hq ↦ ?_⟩
    obtain ⟨jp, rfl⟩ := Nat.exists_eq_add_of_le hp; obtain ⟨jq, rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [Real.dist_eq]
    calc |S (m K + jp) ω - S (m K + jq) ω|
        ≤ |S (m K + jp) ω - S (m K) ω| + |S (m K + jq) ω - S (m K) ω| := by
          rw [abs_sub_comm (S (m K + jq) ω)]; exact abs_sub_le _ _ _
      _ < (1 / 2 : ℝ) ^ K + (1 / 2 : ℝ) ^ K := add_lt_add (hnot jp) (hnot jq)
      _ = 2 * (1 / 2 : ℝ) ^ K := by ring
      _ < δ := hK_pow
  exact cauchySeq_tendsto_of_complete h_cauchy |>.elim fun L hL ↦
    rademacherSeries_def ι F w ω ▸ hL.limUnder_eq.symm ▸ hL

private lemma tendsto_l2_rademacherSeries {ι : Type*} {F : ℕ → Finset ι} (hF_mono : Monotone F)
    (hF_cov : ⋃ n, (F n : Set ι) = Set.univ) {w : ι → ℝ} (hw : Summable fun i ↦ w i ^ 2) :
    MemLp (rademacherSeries ι F w) 2 (rademacherSeqMeasure ι) ∧
      Tendsto (fun n ↦ ∫ ω, (rademacherSeries ι F w ω - ∑ i ∈ F n, w i * ω i) ^ 2
        ∂(rademacherSeqMeasure ι)) atTop (𝓝 0) := by
  classical
  let μ := rademacherSeqMeasure ι
  let S : ℕ → RademacherSeq ι → ℝ := fun n ω ↦ ∑ i ∈ F n, w i * ω i
  let f := rademacherSeries ι F w
  have hae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ S n ω) atTop (𝓝 (f ω)) :=
    ae_tendsto_rademacherSeries hF_mono hF_cov hw
  have hf_meas : Measurable f := measurable_rademacherSeries ι F w
  have hS_meas : ∀ n, Measurable (S n) := fun n ↦ measurable_sum_rademacherSeq (F n) w
  have hf_lintegral : ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂μ ≤ ENNReal.ofReal (∑' i, w i ^ 2) := by
    have hae_lim : (fun ω ↦ ENNReal.ofReal (f ω ^ 2)) =ᵐ[μ]
        fun ω ↦ atTop.liminf (fun n ↦ ENNReal.ofReal (S n ω ^ 2)) := by
      filter_upwards [hae] with ω hω
      exact (((ENNReal.continuous_ofReal.comp (continuous_pow 2)).tendsto (f ω)).comp
        hω).liminf_eq.symm
    rw [lintegral_congr_ae hae_lim]
    refine (lintegral_liminf_le fun n ↦
      (ENNReal.measurable_ofReal.comp ((hS_meas n).pow_const 2))).trans ?_
    refine liminf_le_of_le ⟨0, by simp⟩ fun b hb ↦ ?_
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_; dsimp only [Function.comp_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sq_sum_rademacherSeq (F n) w)
      (.of_forall fun _ ↦ sq_nonneg _), integral_sq_sum_rademacherSeq]
    exact ENNReal.ofReal_le_ofReal (hw.sum_le_tsum (F n) fun _ _ ↦ sq_nonneg _)
  have hf_sq_int : Integrable (fun ω ↦ f ω ^ 2) μ := by
    refine ⟨(hf_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    change ∫⁻ ω, ‖f ω ^ 2‖ₑ ∂μ < ⊤
    have h_eq : (fun ω ↦ ‖f ω ^ 2‖ₑ) = fun ω ↦ ENNReal.ofReal (f ω ^ 2) := funext fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [h_eq]; exact lt_of_le_of_lt hf_lintegral ENNReal.ofReal_lt_top
  have hf_memLp : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable).mpr hf_sq_int
  refine ⟨hf_memLp, ?_⟩
  have h_diff_bound : ∀ n, ∫ ω, (f ω - S n ω) ^ 2 ∂μ ≤ (∑' i, w i ^ 2) - ∑ i ∈ F n, w i ^ 2 := by
    intro n
    have h_diff_mem : MemLp (fun ω ↦ f ω - S n ω) 2 μ :=
      hf_memLp.sub ((memLp_two_iff_integrable_sq (hS_meas n).aestronglyMeasurable).mpr
        (integrable_sq_sum_rademacherSeq (F n) w))
    have h_enn : ∫⁻ ω, ENNReal.ofReal ((f ω - S n ω) ^ 2) ∂μ ≤
        ENNReal.ofReal ((∑' i, w i ^ 2) - ∑ i ∈ F n, w i ^ 2) := by
      have hae_lim : (fun ω ↦ ENNReal.ofReal ((f ω - S n ω) ^ 2)) =ᵐ[μ]
          fun ω ↦ atTop.liminf (fun m ↦ ENNReal.ofReal ((S m ω - S n ω) ^ 2)) := by
        filter_upwards [hae] with ω hω
        exact (((ENNReal.continuous_ofReal.comp ((continuous_pow 2).comp
          (continuous_id.sub continuous_const))).tendsto (f ω)).comp hω).liminf_eq.symm
      rw [lintegral_congr_ae hae_lim]
      refine (lintegral_liminf_le fun m ↦
        (ENNReal.measurable_ofReal.comp (((hS_meas m).sub (hS_meas n)).pow_const 2))).trans ?_
      refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
      obtain ⟨m, hm⟩ := (hb.and (eventually_ge_atTop n)).exists
      refine hm.1.trans ?_; dsimp only [Function.comp_apply, Pi.sub_apply]
      have h_eq : (fun ω ↦ (S m ω - S n ω) ^ 2) =
          fun ω ↦ (∑ i ∈ F m \ F n, w i * ω i) ^ 2 := by
        ext ω; dsimp only [S]; rw [Finset.sum_sdiff_eq_sub (hF_mono hm.2)]
      rw [← ofReal_integral_eq_lintegral_ofReal
        (by rw [h_eq]; exact integrable_sq_sum_rademacherSeq _ _)
        (.of_forall fun _ ↦ sq_nonneg _), h_eq, integral_sq_sum_rademacherSeq,
        Finset.sum_sdiff_eq_sub (hF_mono hm.2)]
      exact ENNReal.ofReal_le_ofReal
        (sub_le_sub_right (hw.sum_le_tsum (F m) fun _ _ ↦ sq_nonneg _) _)
    rw [← ofReal_integral_eq_lintegral_ofReal h_diff_mem.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)] at h_enn
    exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr
      (hw.sum_le_tsum (F n) fun _ _ ↦ sq_nonneg _))).mp h_enn
  have h_rhs : Tendsto (fun n ↦ (∑' i, w i ^ 2) - ∑ i ∈ F n, w i ^ 2) atTop (𝓝 0) := by
    have h_sub := (tendsto_const_nhds (x := ∑' i, w i ^ 2)).sub
      (tendsto_sum_exhaustion_tsum hF_mono hF_cov hw)
    rwa [sub_self] at h_sub
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) h_diff_bound

private lemma abs_integral_mul_le_sqrt_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g h : Ω → ℝ} (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    |∫ ω, g ω * h ω ∂μ| ≤ √(∫ ω, g ω ^ 2 ∂μ) * √(∫ ω, h ω ^ 2 ∂μ) := by
  have h_abs_int : Integrable (fun ω ↦ |g ω * h ω|) μ := (hg.integrable_mul hh).abs
  have h_g_nn : 0 ≤ ∫ ω, g ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h_h_nn : 0 ≤ ∫ ω, h ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h_sq_le : (∫ ω, |g ω * h ω| ∂μ) ^ 2 ≤ (∫ ω, g ω ^ 2 ∂μ) * (∫ ω, h ω ^ 2 ∂μ) := by
    by_cases h0 : ∫ ω, h ω ^ 2 ∂μ = 0
    · have hae0 : ∀ᵐ ω ∂μ, h ω = 0 := by
        rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hh.integrable_sq] at h0
        filter_upwards [h0] with ω hω; exact sq_eq_zero_iff.mp hω
      have hint0 : ∫ ω, |g ω * h ω| ∂μ = 0 := by
        refine integral_eq_zero_of_ae ?_; filter_upwards [hae0] with ω hω; simp [hω]
      rw [hint0, h0]; norm_num
    · have h_pos : 0 < ∫ ω, h ω ^ 2 ∂μ := lt_of_le_of_ne h_h_nn (Ne.symm h0)
      let c : ℝ := -(∫ ω, |g ω * h ω| ∂μ) / (∫ ω, h ω ^ 2 ∂μ)
      have h_nonneg : 0 ≤ ∫ ω, (|g ω| + c * |h ω|) ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have h_exp : (fun ω ↦ (|g ω| + c * |h ω|) ^ 2) =
          fun ω ↦ (g ω ^ 2 + 2 * c * |g ω * h ω|) + c ^ 2 * h ω ^ 2 := by
        ext ω; rw [add_sq, sq_abs, mul_pow, sq_abs]
        rw [show 2 * |g ω| * (c * |h ω|) = 2 * c * (|g ω| * |h ω|) by ring, ← abs_mul]
      have h_int_eq : ∫ ω, (|g ω| + c * |h ω|) ^ 2 ∂μ =
          ∫ ω, g ω ^ 2 ∂μ + 2 * c * ∫ ω, |g ω * h ω| ∂μ + c ^ 2 * ∫ ω, h ω ^ 2 ∂μ := by
        rw [h_exp]
        exact (integral_add (f := fun ω ↦ g ω ^ 2 + 2 * c * |g ω * h ω|)
          (g := fun ω ↦ c ^ 2 * h ω ^ 2) (hg.integrable_sq.add (h_abs_int.const_mul _))
          (hh.integrable_sq.const_mul _)).trans
          (by rw [integral_add (f := fun ω ↦ g ω ^ 2) (g := fun ω ↦ 2 * c * |g ω * h ω|)
            hg.integrable_sq (h_abs_int.const_mul _), integral_const_mul, integral_const_mul])
      have h_c_sq : c ^ 2 * (∫ ω, h ω ^ 2 ∂μ) + 2 * c * (∫ ω, |g ω * h ω| ∂μ) =
          -((∫ ω, |g ω * h ω| ∂μ) ^ 2 / (∫ ω, h ω ^ 2 ∂μ)) := by
        dsimp only [c]; field_simp [h_pos.ne']; ring
      exact (div_le_iff₀ h_pos).mp (by linarith [h_nonneg, h_int_eq, h_c_sq])
  calc |∫ ω, g ω * h ω ∂μ|
      ≤ ∫ ω, |g ω * h ω| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω ↦ g ω * h ω)
    _ = √((∫ ω, |g ω * h ω| ∂μ) ^ 2) :=
        (Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)).symm
    _ ≤ √((∫ ω, g ω ^ 2 ∂μ) * (∫ ω, h ω ^ 2 ∂μ)) := Real.sqrt_le_sqrt h_sq_le
    _ = √(∫ ω, g ω ^ 2 ∂μ) * √(∫ ω, h ω ^ 2 ∂μ) := Real.sqrt_mul h_g_nn _

/-- Every square-summable Rademacher series belongs to `L²(rademacherSeqMeasure ι)`. -/
theorem memLp_two_rademacherSeries {ι : Type*} {F : ℕ → Finset ι} (hF_mono : Monotone F)
    (hF_cov : ⋃ n, (F n : Set ι) = Set.univ) {w : ι → ℝ} (hw : Summable fun i ↦ w i ^ 2) :
    MemLp (rademacherSeries ι F w) 2 (rademacherSeqMeasure ι) :=
  (tendsto_l2_rademacherSeries hF_mono hF_cov hw).1

/-- Every square-summable Rademacher series has mean zero. -/
theorem integral_rademacherSeries_eq_zero {ι : Type*} {F : ℕ → Finset ι} (hF_mono : Monotone F)
    (hF_cov : ⋃ n, (F n : Set ι) = Set.univ) {w : ι → ℝ} (hw : Summable fun i ↦ w i ^ 2) :
    ∫ ω, rademacherSeries ι F w ω ∂(rademacherSeqMeasure ι) = 0 := by
  let μ := rademacherSeqMeasure ι
  let S : ℕ → RademacherSeq ι → ℝ := fun n ω ↦ ∑ i ∈ F n, w i * ω i
  obtain ⟨hf_mem, h_l2⟩ := tendsto_l2_rademacherSeries hF_mono hF_cov hw
  have hf_int : Integrable (rademacherSeries ι F w) μ := hf_mem.integrable one_le_two
  have h_bound : ∀ n, |∫ ω, rademacherSeries ι F w ω ∂μ| ≤
      √(∫ ω, (rademacherSeries ι F w ω - S n ω) ^ 2 ∂μ) := fun n ↦ by
    have hS_mem : MemLp (S n) 2 μ :=
      (memLp_two_iff_integrable_sq (measurable_sum_rademacherSeq (F n) w).aestronglyMeasurable).mpr
        (integrable_sq_sum_rademacherSeq (F n) w)
    have h_sub : ∫ ω, rademacherSeries ι F w ω ∂μ =
        ∫ ω, (rademacherSeries ι F w ω - S n ω) * 1 ∂μ := by
      simp_rw [mul_one]
      rw [integral_sub hf_int (integrable_sum_rademacherSeq (F n) w),
        integral_sum_rademacherSeq_eq_zero, sub_zero]
    rw [h_sub]
    have h_cs := abs_integral_mul_le_sqrt_mul (hf_mem.sub hS_mem) (memLp_const (1 : ℝ))
    simpa only [Pi.sub_apply, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one,
      Real.sqrt_one] using h_cs
  have h_sqrt_zero : Tendsto (fun n ↦ √(∫ ω, (rademacherSeries ι F w ω - S n ω) ^ 2 ∂μ))
      atTop (𝓝 0) := by
    dsimp only [S, μ]
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h_l2
  have h_norm_zero : Tendsto (fun _ : ℕ ↦ |∫ ω, rademacherSeries ι F w ω ∂μ|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sqrt_zero
      (fun _ ↦ abs_nonneg _) h_bound
  exact abs_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h_norm_zero)

private lemma summable_mul_of_summable_sq {ι : Type*} {w₁ w₂ : ι → ℝ}
    (hw₁ : Summable fun i ↦ w₁ i ^ 2) (hw₂ : Summable fun i ↦ w₂ i ^ 2) :
    Summable fun i ↦ w₁ i * w₂ i := by
  refine Summable.of_norm_bounded ((hw₁.add hw₂).div_const 2) fun i ↦ ?_
  rw [Real.norm_eq_abs]; have := two_mul_le_add_sq |w₁ i| |w₂ i|
  rw [sq_abs, sq_abs, mul_assoc, ← abs_mul] at this; linarith

/-- Exact $L^2$ inner product of two square-summable Rademacher series. -/
theorem integral_rademacherSeries_mul {ι : Type*} {F : ℕ → Finset ι} (hF_mono : Monotone F)
    (hF_cov : ⋃ n, (F n : Set ι) = Set.univ) {w₁ w₂ : ι → ℝ}
    (hw₁ : Summable fun i ↦ w₁ i ^ 2) (hw₂ : Summable fun i ↦ w₂ i ^ 2) :
    ∫ ω, rademacherSeries ι F w₁ ω * rademacherSeries ι F w₂ ω ∂(rademacherSeqMeasure ι) =
      ∑' i, w₁ i * w₂ i := by
  let μ := rademacherSeqMeasure ι
  let f₁ := rademacherSeries ι F w₁; let f₂ := rademacherSeries ι F w₂
  let S₁ : ℕ → RademacherSeq ι → ℝ := fun n ω ↦ ∑ i ∈ F n, w₁ i * ω i
  let S₂ : ℕ → RademacherSeq ι → ℝ := fun n ω ↦ ∑ i ∈ F n, w₂ i * ω i
  obtain ⟨hf₁_mem, h_l2₁⟩ := tendsto_l2_rademacherSeries hF_mono hF_cov hw₁
  obtain ⟨hf₂_mem, h_l2₂⟩ := tendsto_l2_rademacherSeries hF_mono hF_cov hw₂
  have hS₁_mem : ∀ n, MemLp (S₁ n) 2 μ := fun n ↦
    (memLp_two_iff_integrable_sq (measurable_sum_rademacherSeq (F n) w₁).aestronglyMeasurable).mpr
      (integrable_sq_sum_rademacherSeq (F n) w₁)
  have hS₂_mem : ∀ n, MemLp (S₂ n) 2 μ := fun n ↦
    (memLp_two_iff_integrable_sq (measurable_sum_rademacherSeq (F n) w₂).aestronglyMeasurable).mpr
      (integrable_sq_sum_rademacherSeq (F n) w₂)
  have h_prod_sum : ∀ n, ∫ ω, S₁ n ω * S₂ n ω ∂μ = ∑ i ∈ F n, w₁ i * w₂ i := fun n ↦ by
    have h_pol : (fun ω ↦ S₁ n ω * S₂ n ω) =
        fun ω ↦ ((S₁ n ω + S₂ n ω) ^ 2 - (S₁ n ω - S₂ n ω) ^ 2) / 4 := funext fun _ ↦ by ring
    have h_add_sq : (fun ω ↦ (S₁ n ω + S₂ n ω) ^ 2) =
        fun ω ↦ (∑ i ∈ F n, (w₁ i + w₂ i) * ω i) ^ 2 := by
      ext ω; congr 1; simp_rw [S₁, S₂, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h_sub_sq : (fun ω ↦ (S₁ n ω - S₂ n ω) ^ 2) =
        fun ω ↦ (∑ i ∈ F n, (w₁ i - w₂ i) * ω i) ^ 2 := by
      ext ω; congr 1; simp_rw [S₁, S₂, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h_pol, integral_div, integral_sub
      (h_add_sq ▸ integrable_sq_sum_rademacherSeq (F n) (fun i ↦ w₁ i + w₂ i))
      (h_sub_sq ▸ integrable_sq_sum_rademacherSeq (F n) (fun i ↦ w₁ i - w₂ i)),
      h_add_sq, h_sub_sq, integral_sq_sum_rademacherSeq, integral_sq_sum_rademacherSeq,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h_mul_lim : Tendsto (fun n ↦ ∫ ω, S₁ n ω * S₂ n ω ∂μ) atTop (𝓝 (∑' i, w₁ i * w₂ i)) := by
    simp_rw [h_prod_sum]
    exact tendsto_sum_exhaustion_tsum hF_mono hF_cov (summable_mul_of_summable_sq hw₁ hw₂)
  have h_diff_lim : Tendsto (fun n ↦ ∫ ω, f₁ ω * f₂ ω ∂μ - ∫ ω, S₁ n ω * S₂ n ω ∂μ)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h_bound : ∀ n, ‖∫ ω, f₁ ω * f₂ ω ∂μ - ∫ ω, S₁ n ω * S₂ n ω ∂μ‖ ≤
        √(∫ ω, (f₁ ω - S₁ n ω) ^ 2 ∂μ) * √(∫ ω, f₂ ω ^ 2 ∂μ) +
          √(∑' i, w₁ i ^ 2) * √(∫ ω, (f₂ ω - S₂ n ω) ^ 2 ∂μ) := fun n ↦ by
      have h_eq_int : ∫ ω, f₁ ω * f₂ ω ∂μ - ∫ ω, S₁ n ω * S₂ n ω ∂μ =
          ∫ ω, (f₁ ω - S₁ n ω) * f₂ ω ∂μ + ∫ ω, S₁ n ω * (f₂ ω - S₂ n ω) ∂μ := by
        rw [← integral_sub (f := fun ω ↦ f₁ ω * f₂ ω) (g := fun ω ↦ S₁ n ω * S₂ n ω)
          (hf₁_mem.integrable_mul hf₂_mem) ((hS₁_mem n).integrable_mul (hS₂_mem n))]
        rw [show (fun ω ↦ f₁ ω * f₂ ω - S₁ n ω * S₂ n ω) =
            fun ω ↦ (f₁ ω - S₁ n ω) * f₂ ω + S₁ n ω * (f₂ ω - S₂ n ω) from funext fun _ ↦ by ring]
        exact integral_add (f := fun ω ↦ (f₁ ω - S₁ n ω) * f₂ ω)
          (g := fun ω ↦ S₁ n ω * (f₂ ω - S₂ n ω))
          ((hf₁_mem.sub (hS₁_mem n)).integrable_mul hf₂_mem)
          ((hS₁_mem n).integrable_mul (hf₂_mem.sub (hS₂_mem n)))
      rw [Real.norm_eq_abs, h_eq_int]
      have h_S₁_bdd : √(∫ ω, S₁ n ω ^ 2 ∂μ) ≤ √(∑' i, w₁ i ^ 2) := by
        rw [integral_sq_sum_rademacherSeq]
        exact Real.sqrt_le_sqrt (hw₁.sum_le_tsum (F n) fun _ _ ↦ sq_nonneg _)
      exact (abs_add_le _ _).trans (add_le_add
        (abs_integral_mul_le_sqrt_mul (hf₁_mem.sub (hS₁_mem n)) hf₂_mem)
        ((abs_integral_mul_le_sqrt_mul (hS₁_mem n) (hf₂_mem.sub (hS₂_mem n))).trans
          (mul_le_mul_of_nonneg_right h_S₁_bdd (Real.sqrt_nonneg _))))
    have h_rhs : Tendsto (fun n ↦ √(∫ ω, (f₁ ω - S₁ n ω) ^ 2 ∂μ) * √(∫ ω, f₂ ω ^ 2 ∂μ) +
        √(∑' i, w₁ i ^ 2) * √(∫ ω, (f₂ ω - S₂ n ω) ^ 2 ∂μ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ √(∫ ω, (f₁ ω - S₁ n ω) ^ 2 ∂μ)) atTop (𝓝 0) := by
        dsimp only [f₁, S₁, μ]; simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp h_l2₁
      have h2 : Tendsto (fun n ↦ √(∫ ω, (f₂ ω - S₂ n ω) ^ 2 ∂μ)) atTop (𝓝 0) := by
        dsimp only [f₂, S₂, μ]; simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp h_l2₂
      simpa using (h1.mul_const _).add (h2.const_mul _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs
      (fun _ ↦ norm_nonneg _) h_bound
  have h_const : Tendsto (fun _ : ℕ ↦ ∫ ω, f₁ ω * f₂ ω ∂μ) atTop (𝓝 (∑' i, w₁ i * w₂ i)) := by
    simpa only [sub_add_cancel, zero_add] using h_diff_lim.add h_mul_lim
  exact tendsto_nhds_unique tendsto_const_nhds h_const

/-- Convergence of the finite-sum characteristic functions to the characteristic function of a
square-summable Rademacher series. -/
theorem tendsto_charFun_sum_rademacherSeries {ι : Type*} {F : ℕ → Finset ι}
    (hF_mono : Monotone F) (hF_cov : ⋃ n, (F n : Set ι) = Set.univ) {w : ι → ℝ}
    (hw : Summable fun i ↦ w i ^ 2) (t : ℝ) :
    Tendsto (fun n ↦ charFun ((rademacherSeqMeasure ι).map fun ω ↦ ∑ i ∈ F n, w i * ω i) t)
      atTop (𝓝 (charFun ((rademacherSeqMeasure ι).map (rademacherSeries ι F w)) t)) := by
  let μ := rademacherSeqMeasure ι
  let S : ℕ → RademacherSeq ι → ℝ := fun n ω ↦ ∑ i ∈ F n, w i * ω i
  change Tendsto (fun n ↦ charFun (μ.map (S n)) t) atTop
    (𝓝 (charFun (μ.map (rademacherSeries ι F w)) t))
  have hS_meas : ∀ n, Measurable (S n) := fun n ↦ measurable_sum_rademacherSeq (F n) w
  have hf_meas : Measurable (rademacherSeries ι F w) := measurable_rademacherSeries ι F w
  have h_eq_n : ∀ n, charFun (μ.map (S n)) t =
      ∫ ω, Complex.exp (((t * S n ω : ℝ) : ℂ) * Complex.I) ∂μ := fun n ↦ by
    rw [charFun_apply_real, integral_map (hS_meas n).aemeasurable (by fun_prop)]
    simp only [Complex.ofReal_mul]
  have h_eq_lim : charFun (μ.map (rademacherSeries ι F w)) t =
      ∫ ω, Complex.exp (((t * rademacherSeries ι F w ω : ℝ) : ℂ) * Complex.I) ∂μ := by
    rw [charFun_apply_real, integral_map hf_meas.aemeasurable (by fun_prop)]
    simp only [Complex.ofReal_mul]
  simp_rw [h_eq_n, h_eq_lim]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).mul continuous_const)).measurable.comp
      (hS_meas n) |>.aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun _ ↦ .of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le) ?_
  filter_upwards [ae_tendsto_rademacherSeries hF_mono hF_cov hw] with ω hω
  exact ((by fun_prop : Continuous fun x : ℝ ↦
    Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)).tendsto _).comp hω
end RademacherSeries

/-! ### K-Dimensional Rademacher-Series Central Limit Theorem -/

section MultivariateCLT

/-- Isotropic $K$-dimensional independent Gaussian measure on `EuclideanSpace ℝ (Fin K)` with
coordinate mean `μ` and coordinate variance `σsq`. -/
noncomputable def independentGaussianVectorMeasure (K : ℕ) (μ : ℝ) (σsq : ℝ≥0) :
    Measure (EuclideanSpace ℝ (Fin K)) :=
  (Measure.pi fun _ : Fin K ↦ gaussianReal μ σsq).map (MeasurableEquiv.toLp 2 (Fin K → ℝ))

/-- Definitional unfolding of `ProbabilityTheory.independentGaussianVectorMeasure`. -/
theorem independentGaussianVectorMeasure_def (K : ℕ) (μ : ℝ) (σsq : ℝ≥0) :
    independentGaussianVectorMeasure K μ σsq =
      (Measure.pi fun _ : Fin K ↦ gaussianReal μ σsq).map (MeasurableEquiv.toLp 2 (Fin K → ℝ)) :=
  rfl

/-- `independentGaussianVectorMeasure K μ σsq` is a probability measure. -/
instance instIsProbabilityMeasureIndependentGaussianVectorMeasure (K : ℕ) (μ : ℝ) (σsq : ℝ≥0) :
    IsProbabilityMeasure (independentGaussianVectorMeasure K μ σsq) := by
  rw [independentGaussianVectorMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (MeasurableEquiv.toLp 2 (Fin K → ℝ)).measurable.aemeasurable).mpr inferInstance

/-- Product formula for axis-aligned measurable boxes under
`independentGaussianVectorMeasure K μ σsq`. -/
@[simp]
theorem independentGaussianVectorMeasure_box (K : ℕ) (μ : ℝ) (σsq : ℝ≥0)
    (s : Fin K → Set ℝ) (hs : ∀ k, MeasurableSet (s k)) :
    independentGaussianVectorMeasure K μ σsq {x | ∀ k, x k ∈ s k} =
      ∏ k : Fin K, gaussianReal μ σsq (s k) := by
  have h_eq : {x : EuclideanSpace ℝ (Fin K) | ∀ k, x k ∈ s k} =
      ⋂ k, (fun x : EuclideanSpace ℝ (Fin K) ↦ x k) ⁻¹' s k := by ext x; simp
  have h_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin K) | ∀ k, x k ∈ s k} := by
    rw [h_eq]
    exact MeasurableSet.iInter fun k ↦ (hs k).preimage (PiLp.continuous_apply 2 _ k).measurable
  have h_pre : (MeasurableEquiv.toLp 2 (Fin K → ℝ)) ⁻¹' {x | ∀ k, x k ∈ s k} = Set.univ.pi s := by
    ext f; simp
  rw [independentGaussianVectorMeasure_def,
    Measure.map_apply (MeasurableEquiv.toLp 2 (Fin K → ℝ)).measurable h_meas, h_pre, Measure.pi_pi]

/-- Exact characteristic function of `independentGaussianVectorMeasure K μ σsq`. -/
theorem charFun_independentGaussianVectorMeasure (K : ℕ) (μ : ℝ) (σsq : ℝ≥0)
    (t : EuclideanSpace ℝ (Fin K)) :
    charFun (independentGaussianVectorMeasure K μ σsq) t =
      Complex.exp (((∑ k : Fin K, t k : ℝ) : ℂ) * μ * Complex.I -
        (σsq : ℂ) * (∑ k : Fin K, (t k : ℂ) ^ 2) / 2) := by
  let πμ : Measure (Fin K → ℝ) := Measure.pi fun _ : Fin K ↦ gaussianReal μ σsq
  have h_inner : ∀ f : Fin K → ℝ, ⟪WithLp.toLp 2 f, t⟫ = ∑ k : Fin K, t k * f k := fun f ↦ by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  have h_meas_k : ∀ k : Fin K, Measurable (fun f : Fin K → ℝ ↦ t k * f k) := fun k ↦
    (measurable_const_mul (t k)).comp (measurable_pi_apply k)
  have h_char1 : charFun (independentGaussianVectorMeasure K μ σsq) t =
      charFun (πμ.map (fun f ↦ ∑ k : Fin K, t k * f k)) 1 := by
    rw [charFun_apply, independentGaussianVectorMeasure_def,
      integral_map (MeasurableEquiv.toLp 2 (Fin K → ℝ)).measurable.aemeasurable (by fun_prop),
      charFun_apply_real, integral_map (Finset.measurable_sum Finset.univ fun k _ ↦
        h_meas_k k).aemeasurable (by fun_prop)]
    exact integral_congr_ae (.of_forall fun f ↦ by simp [h_inner f])
  have h_ind : iIndepFun (fun (k : Fin K) (f : Fin K → ℝ) ↦ t k * f k) πμ :=
    (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)).comp
      (fun k x ↦ t k * x) (fun k ↦ measurable_const_mul (t k))
  have h_char2 := congr_fun (h_ind.charFun_map_fun_sum_eq_prod fun k ↦ (h_meas_k k).aemeasurable) 1
  rw [Finset.prod_apply] at h_char2
  have h_fac : ∀ k : Fin K,
      charFun (πμ.map fun f ↦ t k * f k) 1 =
        Complex.exp ((t k : ℂ) * μ * Complex.I - (σsq : ℂ) * (t k : ℂ) ^ 2 / 2) := fun k ↦ by
    have h_marg : πμ.map (fun f : Fin K → ℝ ↦ f k) = gaussianReal μ σsq :=
      (measurePreserving_eval (fun _ : Fin K ↦ gaussianReal μ σsq) k).map_eq
    have h_comp : (fun f : Fin K → ℝ ↦ t k * f k) = (fun x ↦ t k * x) ∘ (fun f ↦ f k) := rfl
    rw [h_comp, ← Measure.map_map (g := fun x : ℝ ↦ t k * x) (f := fun f : Fin K → ℝ ↦ f k)
        (measurable_const_mul _) (measurable_pi_apply k),
      h_marg, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
      ← charFun_gaussianReal (μ := μ) (v := σsq) (t k), charFun_apply_real]
    simp
  rw [h_char1, h_char2]
  simp_rw [h_fac, ← Complex.exp_sum]
  congr 1; push_cast
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div,
    ← Finset.mul_sum]

private lemma cos_le_one_sub_sq_div_two_add_pow_four (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  wlog hx : 0 ≤ x
  · have h4 : (-x) ^ 4 = x ^ 4 := by ring
    rw [← Real.cos_neg x, ← neg_sq x, ← h4]; exact this (-x) (by linarith)
  let g : ℝ → ℝ := fun u ↦ Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24)
  have hg : ∀ u, HasDerivAt g (u - u ^ 3 / 6 - Real.sin u) u := fun u ↦ by
    have h2 : HasDerivAt (fun v : ℝ ↦ 1 - v ^ 2 / 2 + v ^ 4 / 24) (-u + u ^ 3 / 6) u := by
      convert (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 4 u).div_const 24)) using 1; ring
    exact ((Real.hasDerivAt_cos u).sub h2).congr_deriv (by ring)
  have h_anti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop)
      (fun u _ ↦ (hg u).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by rw [(hg u).deriv]; linarith [Real.sin_ge_sub_cube (interior_subset hu)])
  have hle : g x ≤ g 0 := h_anti (le_refl 0) hx hx
  simp only [g, Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, add_zero, sub_self] at hle
  linarith

private lemma abs_cos_sub_exp_neg_sq_div_two_le (x : ℝ) :
    |Real.cos x - Real.exp (-(x ^ 2 / 2))| ≤ x ^ 4 / 6 := by
  have hx4 : 0 ≤ x ^ 4 := by positivity
  have hcos_abs : |Real.cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 / 24 :=
    abs_le.mpr ⟨by linarith [Real.one_sub_sq_div_two_le_cos (x := x)],
      by linarith [cos_le_one_sub_sq_div_two_add_pow_four x]⟩
  have hexp_le : |1 - x ^ 2 / 2 - Real.exp (-(x ^ 2 / 2))| ≤ x ^ 4 / 8 := by
    let g : ℝ → ℝ := fun u ↦ Real.exp (-u) - (1 - u) - u ^ 2 / 2
    have hg : ∀ u, HasDerivAt g (1 - Real.exp (-u) - u) u := fun u ↦
      ((((hasDerivAt_neg u).exp).sub ((hasDerivAt_id u).const_sub 1)).sub
        ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by ring)
    have h_anti : AntitoneOn g (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop)
        (fun u _ ↦ (hg u).differentiableAt.differentiableWithinAt)
        (fun u _ ↦ by rw [(hg u).deriv]; linarith [Real.add_one_le_exp (-u)])
    have hle : g (x ^ 2 / 2) ≤ g 0 :=
      h_anti (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr (by positivity)) (by positivity)
    simp only [g, neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, sub_self] at hle
    have h_nn : 0 ≤ Real.exp (-(x ^ 2 / 2)) - (1 - x ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (-(x ^ 2 / 2))]
    rw [abs_sub_comm, abs_of_nonneg h_nn]
    linarith
  calc |Real.cos x - Real.exp (-(x ^ 2 / 2))|
      ≤ |Real.cos x - (1 - x ^ 2 / 2)| + |(1 - x ^ 2 / 2) - Real.exp (-(x ^ 2 / 2))| :=
        abs_sub_le _ _ _
    _ ≤ x ^ 4 / 24 + x ^ 4 / 8 := add_le_add hcos_abs hexp_le
    _ = x ^ 4 / 6 := by ring

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, |a i| ≤ 1) (hb : ∀ i ∈ s, |b i| ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i t hit ih =>
    rw [Finset.prod_insert hit, Finset.prod_insert hit, Finset.sum_insert hit]
    have ha_t : |∏ j ∈ t, a j| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
        (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
    have hb_i : |b i| ≤ 1 := hb i (Finset.mem_insert_self i t)
    rw [show a i * ∏ j ∈ t, a j - b i * ∏ j ∈ t, b j =
      (a i - b i) * ∏ j ∈ t, a j + b i * (∏ j ∈ t, a j - ∏ j ∈ t, b j) from by ring]
    calc |(a i - b i) * ∏ j ∈ t, a j + b i * (∏ j ∈ t, a j - ∏ j ∈ t, b j)|
        ≤ |(a i - b i) * ∏ j ∈ t, a j| + |b i * (∏ j ∈ t, a j - ∏ j ∈ t, b j)| :=
          abs_add_le _ _
      _ = |a i - b i| * |∏ j ∈ t, a j| + |b i| * |∏ j ∈ t, a j - ∏ j ∈ t, b j| := by
          rw [abs_mul, abs_mul]
      _ ≤ |a i - b i| * 1 + 1 * |∏ j ∈ t, a j - ∏ j ∈ t, b j| := by gcongr
      _ ≤ |a i - b i| + ∑ j ∈ t, |a j - b j| := by
          simpa using ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
            (fun j hj ↦ hb j (Finset.mem_insert_of_mem hj))

/-- **$K$-dimensional Rademacher-series central limit theorem**: under coordinatewise mean
convergence `m n k → μ`, variance convergence `∑' i, w n k i ^ 2 → σsq`, asymptotic
orthogonality `∑' i, w n k i * w n l i → 0` for `k ≠ l`, and uniform weight negligibility
`sup_i |w n k i| → 0`, the `EuclideanSpace ℝ (Fin K)`-valued vectors
`k ↦ m n k + rademacherSeries ι F (w n k) ω` converge in distribution to
`independentGaussianVectorMeasure K μ σsq`. -/
theorem tendstoInDistribution_rademacherSeriesVec (K : ℕ) {ι : Type*} {F : ℕ → Finset ι}
    (hF_mono : Monotone F) (hF_cov : ⋃ n, (F n : Set ι) = Set.univ)
    (m : ℕ → Fin K → ℝ) (w : ℕ → Fin K → ι → ℝ) (μ : ℝ) (σsq : ℝ≥0)
    (hw_sum : ∀ n k, Summable fun i ↦ w n k i ^ 2)
    (hm : ∀ k, Tendsto (fun n ↦ m n k) atTop (𝓝 μ))
    (hvar : ∀ k, Tendsto (fun n ↦ ∑' i, w n k i ^ 2) atTop (𝓝 (σsq : ℝ)))
    (hcov : ∀ k l, k ≠ l → Tendsto (fun n ↦ ∑' i, w n k i * w n l i) atTop (𝓝 0))
    (hmax : ∀ k, ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, |w n k i| ≤ ε) :
    TendstoInDistribution
      (fun n (ω : RademacherSeq ι) ↦
        WithLp.toLp 2 fun k : Fin K ↦ m n k + rademacherSeries ι F (w n k) ω)
      atTop (id : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
      (fun _ ↦ rademacherSeqMeasure ι) (independentGaussianVectorMeasure K μ σsq) := by
  let P := rademacherSeqMeasure ι
  let X : ℕ → RademacherSeq ι → EuclideanSpace ℝ (Fin K) :=
    fun n ω ↦ WithLp.toLp 2 fun k : Fin K ↦ m n k + rademacherSeries ι F (w n k) ω
  have hX_meas : ∀ n, Measurable (X n) := fun n ↦
    (WithLp.measurable_toLp 2 (Fin K → ℝ)).comp (measurable_pi_iff.mpr fun k ↦
      measurable_const.add (measurable_rademacherSeries ι F (w n k)))
  refine TendstoInDistribution.of_tendsto_charFun (fun n ↦ (hX_meas n).aemeasurable)
    aemeasurable_id fun t ↦ ?_
  change Tendsto (fun n ↦ charFun (P.map (X n)) t) atTop
    (𝓝 (charFun ((independentGaussianVectorMeasure K μ σsq).map id) t))
  rw [Measure.map_id, charFun_independentGaussianVectorMeasure]
  let c : ℕ → ι → ℝ := fun n i ↦ ∑ k : Fin K, t k * w n k i
  have hc_sum : ∀ n, Summable fun i ↦ c n i ^ 2 := fun n ↦ by
    have h_dom : Summable fun i ↦ (K : ℝ) * ∑ k : Fin K, (t k) ^ 2 * w n k i ^ 2 :=
      (summable_sum fun k _ ↦ (hw_sum n k).mul_left (t k ^ 2)).mul_left (K : ℝ)
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) h_dom
    have h_cs : (∑ k : Fin K, t k * w n k i) ^ 2 ≤ (K : ℝ) * ∑ k : Fin K, (t k * w n k i) ^ 2 := by
      have h_nonneg : 0 ≤ ∑ k : Fin K, ∑ l : Fin K, (t k * w n k i - t l * w n l i) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h_id : ∑ k : Fin K, ∑ l : Fin K, (t k * w n k i - t l * w n l i) ^ 2 =
          2 * ((K : ℝ) * ∑ k : Fin K, (t k * w n k i) ^ 2 - (∑ k : Fin K, t k * w n k i) ^ 2) := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, mul_assoc (2 : ℝ), ← Finset.mul_sum, ← Finset.sum_mul, sq]
        ring
      linarith
    simpa [mul_pow] using h_cs
  have h_series_eq : ∀ n,
      (fun ω : RademacherSeq ι ↦ ∑ k : Fin K, t k * rademacherSeries ι F (w n k) ω) =ᵐ[P]
        rademacherSeries ι F (c n) := fun n ↦ by
    have hae_all : ∀ᵐ ω ∂P, ∀ k : Fin K,
        Tendsto (fun r ↦ ∑ i ∈ F r, w n k i * ω i) atTop (𝓝 (rademacherSeries ι F (w n k) ω)) :=
      ae_all_iff.mpr fun k ↦ ae_tendsto_rademacherSeries hF_mono hF_cov (hw_sum n k)
    filter_upwards [hae_all, ae_tendsto_rademacherSeries hF_mono hF_cov (hc_sum n)] with ω hω_k hω_c
    have h_lin : Tendsto (fun r ↦ ∑ i ∈ F r, c n i * ω i) atTop
        (𝓝 (∑ k : Fin K, t k * rademacherSeries ι F (w n k) ω)) := by
      have h_eq_r : (fun r ↦ ∑ i ∈ F r, c n i * ω i) =
          fun r ↦ ∑ k : Fin K, t k * ∑ i ∈ F r, w n k i * ω i := by
        ext r; dsimp only [c]; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h_eq_r]
      exact tendsto_finsetSum Finset.univ fun k _ ↦ (hω_k k).const_mul (t k)
    exact tendsto_nhds_unique h_lin hω_c
  have h_char_split : ∀ n, charFun (P.map (X n)) t =
      Complex.exp (((∑ k : Fin K, t k * m n k : ℝ) : ℂ) * Complex.I) *
        charFun (P.map (rademacherSeries ι F (c n))) 1 := fun n ↦ by
    have h_inner : ∀ ω : RademacherSeq ι, ⟪X n ω, t⟫ =
        (∑ k : Fin K, t k * m n k) + ∑ k : Fin K, t k * rademacherSeries ι F (w n k) ω := fun ω ↦ by
      rw [PiLp.inner_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [X]; ring
    rw [charFun_apply, integral_map (hX_meas n).aemeasurable (by fun_prop), charFun_apply_real,
      integral_map (measurable_rademacherSeries ι F (c n)).aemeasurable (by fun_prop)]
    simp_rw [h_inner]
    have h_exp : (fun ω : RademacherSeq ι ↦ Complex.exp
          ((((∑ k : Fin K, t k * m n k) + ∑ k : Fin K, t k * rademacherSeries ι F (w n k) ω : ℝ) :
            ℂ) * Complex.I)) =
        fun ω ↦ Complex.exp (((∑ k : Fin K, t k * m n k : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((∑ k : Fin K, t k * rademacherSeries ι F (w n k) ω : ℝ) : ℂ) *
            Complex.I) := by
      ext ω; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h_exp, integral_const_mul]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [h_series_eq n] with ω hω; simp [hω]
  have h_mean_lim : Tendsto (fun n ↦ Complex.exp (((∑ k : Fin K, t k * m n k : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 (Complex.exp (((∑ k : Fin K, t k : ℝ) : ℂ) * μ * Complex.I))) := by
    have hlim := ((by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp ((x : ℂ) * Complex.I)).tendsto _).comp
        (tendsto_finsetSum Finset.univ fun k _ ↦ (hm k).const_mul (t k))
    rwa [← Finset.sum_mul, Complex.ofReal_mul] at hlim
  have h_c_sq_sum : ∀ n, ∑' i, c n i ^ 2 =
      ∑ k : Fin K, ∑ l : Fin K, (t k * t l) * ∑' i, w n k i * w n l i := fun n ↦ by
    have h_pt : (fun i ↦ c n i ^ 2) =
        fun i ↦ ∑ k : Fin K, ∑ l : Fin K, (t k * t l) * (w n k i * w n l i) := by
      ext i; dsimp only [c]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h_summ : ∀ k l : Fin K, Summable fun i ↦ (t k * t l) * (w n k i * w n l i) := fun k l ↦
      (summable_mul_of_summable_sq (hw_sum n k) (hw_sum n l)).mul_left (t k * t l)
    rw [h_pt, Summable.tsum_finsetSum fun k _ ↦ summable_sum fun l _ ↦ h_summ k l]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Summable.tsum_finsetSum fun l _ ↦ h_summ k l]
    exact Finset.sum_congr rfl fun _ _ ↦ tsum_mul_left
  have h_c_sq_lim : Tendsto (fun n ↦ ∑' i, c n i ^ 2) atTop
      (𝓝 (∑ k : Fin K, t k ^ 2 * (σsq : ℝ))) := by
    simp_rw [h_c_sq_sum]
    refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
    rw [show t k ^ 2 * (σsq : ℝ) = ∑ l : Fin K, if l = k then (t k * t l) * (σsq : ℝ) else 0 by
      simp [sq]]
    refine tendsto_finsetSum Finset.univ fun l _ ↦ ?_
    by_cases hlk : l = k
    · subst hlk; simpa [sq] using (hvar l).const_mul (t l * t l)
    · simp only [hlk, ↓reduceIte]; simpa using (hcov k l (Ne.symm hlk)).const_mul (t k * t l)
  have h_c_max : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i, |c n i| ≤ δ := by
    intro δ hδ
    let M : ℝ := ∑ k : Fin K, |t k|
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    by_cases hM : M = 0
    · refine Eventually.of_forall fun n i ↦ ?_
      have ht0 : ∀ k : Fin K, t k = 0 := fun k ↦ abs_eq_zero.mp <|
        le_antisymm (hM ▸ Finset.single_le_sum (fun j _ ↦ abs_nonneg (t j)) (Finset.mem_univ k))
          (abs_nonneg _)
      simp [c, ht0, hδ.le]
    · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM)
      filter_upwards [eventually_all.mpr fun k ↦ hmax k (δ / M) (div_pos hδ hM_pos)] with n hn i
      calc |c n i|
          ≤ ∑ k : Fin K, |t k * w n k i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin K, |t k| * |w n k i| := by simp_rw [abs_mul]
        _ ≤ ∑ k : Fin K, |t k| * (δ / M) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hn k i) (abs_nonneg _)
        _ = M * (δ / M) := by rw [← Finset.sum_mul]
        _ = δ := mul_div_cancel₀ δ hM
  have h_char_c_lim : Tendsto (fun n ↦ charFun (P.map (rademacherSeries ι F (c n))) 1)
      atTop (𝓝 (Complex.exp (-((σsq : ℂ) * (∑ k : Fin K, (t k : ℂ) ^ 2) / 2)))) := by
    have h_exp_lim : Tendsto (fun n ↦ Complex.exp (-(((∑' i, c n i ^ 2 : ℝ) : ℂ) / 2)))
        atTop (𝓝 (Complex.exp (-((σsq : ℂ) * (∑ k : Fin K, (t k : ℂ) ^ 2) / 2)))) := by
      have h_eq : (∑ k : Fin K, t k ^ 2 * (σsq : ℝ) : ℝ) = (σsq : ℝ) * ∑ k : Fin K, t k ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have h_fn_eq : (fun n ↦ Complex.exp (-(((∑' i, c n i ^ 2 : ℝ) : ℂ) / 2))) =
          ((fun x : ℝ ↦ Complex.exp (-((x : ℂ) / 2))) ∘ fun n ↦ ∑' i, c n i ^ 2) := rfl
      have h_lim_eq : Complex.exp (-((σsq : ℂ) * (∑ k : Fin K, (t k : ℂ) ^ 2) / 2)) =
          Complex.exp (-((((σsq : ℝ) * ∑ k : Fin K, t k ^ 2 : ℝ) : ℂ) / 2)) := by
        congr 2; push_cast; ring
      rw [h_fn_eq, h_lim_eq]
      exact ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-((x : ℂ) / 2))).tendsto _).comp (h_eq ▸ h_c_sq_lim)
    have h_diff_zero : Tendsto (fun n ↦ charFun (P.map (rademacherSeries ι F (c n))) 1 -
        Complex.exp (-(((∑' i, c n i ^ 2 : ℝ) : ℂ) / 2))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
      intro η hη
      let V : ℝ := (∑ k : Fin K, t k ^ 2 * (σsq : ℝ)) + 1
      have hV_pos : 0 < V := by
        have h_nn : 0 ≤ ∑ k : Fin K, t k ^ 2 * (σsq : ℝ) :=
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) σsq.coe_nonneg
        linarith
      let δ : ℝ := min 1 (√(3 * η / V))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
      filter_upwards [h_c_max δ hδ_pos,
        (tendsto_order.mp h_c_sq_lim).2 V (by dsimp only [V]; linarith)] with n hn_max hn_var
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have h_r_lim1 : Tendsto (fun r ↦ ∏ i ∈ F r, (Real.cos (c n i) : ℂ)) atTop
          (𝓝 (charFun (P.map (rademacherSeries ι F (c n))) 1)) := by
        simpa [charFun_map_sum_rademacherSeq] using
          tendsto_charFun_sum_rademacherSeries hF_mono hF_cov (hc_sum n) 1
      have h_r_lim2 : Tendsto
          (fun r ↦ Complex.exp (-(((∑ i ∈ F r, c n i ^ 2 : ℝ) : ℂ) / 2))) atTop
          (𝓝 (Complex.exp (-(((∑' i, c n i ^ 2 : ℝ) : ℂ) / 2)))) :=
        ((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (-((x : ℂ) / 2))).tendsto _).comp
            (tendsto_sum_exhaustion_tsum hF_mono hF_cov (hc_sum n))
      have h_r_bound : ∀ r : ℕ, ‖(∏ i ∈ F r, (Real.cos (c n i) : ℂ)) -
          Complex.exp (-(((∑ i ∈ F r, c n i ^ 2 : ℝ) : ℂ) / 2))‖ ≤
          (δ ^ 2 / 6) * (∑' i, c n i ^ 2) := fun r ↦ by
        have h_cast1 : (∏ i ∈ F r, (Real.cos (c n i) : ℂ)) =
            ((∏ i ∈ F r, Real.cos (c n i) : ℝ) : ℂ) := by push_cast; rfl
        have h_cast2 : Complex.exp (-(((∑ i ∈ F r, c n i ^ 2 : ℝ) : ℂ) / 2)) =
            ((Real.exp (-((∑ i ∈ F r, c n i ^ 2) / 2)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; rfl
        rw [h_cast1, h_cast2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have h_exp_prod : Real.exp (-((∑ i ∈ F r, c n i ^ 2) / 2)) =
            ∏ i ∈ F r, Real.exp (-(c n i ^ 2 / 2)) := by
          rw [Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
        rw [h_exp_prod]
        refine (abs_prod_sub_prod_le (F r) (fun i _ ↦ Real.abs_cos_le_one _) fun i _ ↦ ?_).trans ?_
        · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith [sq_nonneg (c n i)]
        · calc ∑ i ∈ F r, |Real.cos (c n i) - Real.exp (-(c n i ^ 2 / 2))|
              ≤ ∑ i ∈ F r, c n i ^ 4 / 6 :=
                Finset.sum_le_sum fun i _ ↦ abs_cos_sub_exp_neg_sq_div_two_le (c n i)
            _ ≤ ∑ i ∈ F r, (δ ^ 2 / 6) * c n i ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hci : c n i ^ 2 ≤ δ ^ 2 := by
                  rw [← sq_abs (c n i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hn_max i) 2
                calc c n i ^ 4 / 6
                    = (c n i ^ 2 * c n i ^ 2) / 6 := by ring
                  _ ≤ (δ ^ 2 * c n i ^ 2) / 6 := div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hci (sq_nonneg _)) (by norm_num)
                  _ = (δ ^ 2 / 6) * c n i ^ 2 := by ring
            _ = (δ ^ 2 / 6) * ∑ i ∈ F r, c n i ^ 2 := (Finset.mul_sum _ _ _).symm
            _ ≤ (δ ^ 2 / 6) * ∑' i, c n i ^ 2 :=
                mul_le_mul_of_nonneg_left ((hc_sum n).sum_le_tsum (F r) fun _ _ ↦ sq_nonneg _)
                  (by positivity)
      have h_lim_le : ‖charFun (P.map (rademacherSeries ι F (c n))) 1 -
          Complex.exp (-(((∑' i, c n i ^ 2 : ℝ) : ℂ) / 2))‖ ≤
          (δ ^ 2 / 6) * (∑' i, c n i ^ 2) :=
        le_of_tendsto (h_r_lim1.sub h_r_lim2).norm (Eventually.of_forall h_r_bound)
      have h_δ_sq : δ ^ 2 ≤ 3 * η / V := by
        have := pow_le_pow_left₀ hδ_pos.le (min_le_right 1 (√(3 * η / V))) 2
        rwa [Real.sq_sqrt (by positivity)] at this
      calc ‖charFun (P.map (rademacherSeries ι F (c n))) 1 -
            Complex.exp (-(((∑' i, c n i ^ 2 : ℝ) : ℂ) / 2))‖
          ≤ (δ ^ 2 / 6) * (∑' i, c n i ^ 2) := h_lim_le
        _ ≤ ((3 * η / V) / 6) * V :=
            mul_le_mul (div_le_div_of_nonneg_right h_δ_sq (by norm_num)) hn_var.le
              (tsum_nonneg fun _ ↦ sq_nonneg _) (by positivity)
        _ = η / 2 := by field_simp [hV_pos.ne']; ring
        _ < η := half_lt_self hη
    simpa using h_diff_zero.add h_exp_lim
  simp_rw [h_char_split]
  have h_prod := h_mean_lim.mul h_char_c_lim
  rwa [← Complex.exp_add] at h_prod

/-- **Portmanteau orthant probability limit for $K$-dimensional Rademacher series**: under the
hypotheses of `tendstoInDistribution_rademacherSeriesVec` with `0 < (σsq : ℝ)`, for any `c : ℝ`,
the joint orthant exceedance probability converges to `((gaussianReal μ σsq).real (Set.Ici c)) ^ K`,
and `0 ≤ (gaussianReal μ σsq).real (Set.Ici c) < 1`. -/
theorem tendsto_prob_forall_rademacherSeriesVec_ge (K : ℕ) {ι : Type*} {F : ℕ → Finset ι}
    (hF_mono : Monotone F) (hF_cov : ⋃ n, (F n : Set ι) = Set.univ)
    (m : ℕ → Fin K → ℝ) (w : ℕ → Fin K → ι → ℝ) (μ : ℝ) (σsq : ℝ≥0) (hσsq : 0 < (σsq : ℝ))
    (hw_sum : ∀ n k, Summable fun i ↦ w n k i ^ 2)
    (hm : ∀ k, Tendsto (fun n ↦ m n k) atTop (𝓝 μ))
    (hvar : ∀ k, Tendsto (fun n ↦ ∑' i, w n k i ^ 2) atTop (𝓝 (σsq : ℝ)))
    (hcov : ∀ k l, k ≠ l → Tendsto (fun n ↦ ∑' i, w n k i * w n l i) atTop (𝓝 0))
    (hmax : ∀ k, ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, |w n k i| ≤ ε) (c : ℝ) :
    Tendsto
        (fun n ↦ (rademacherSeqMeasure ι).real
          {ω : RademacherSeq ι | ∀ k : Fin K, c ≤ m n k + rademacherSeries ι F (w n k) ω})
        atTop (𝓝 (((gaussianReal μ σsq).real (Set.Ici c)) ^ K)) ∧
      (0 ≤ (gaussianReal μ σsq).real (Set.Ici c) ∧
        (gaussianReal μ σsq).real (Set.Ici c) < 1) := by
  have hclt := tendstoInDistribution_rademacherSeriesVec K hF_mono hF_cov m w μ σsq
    hw_sum hm hvar hcov hmax
  let X : ℕ → RademacherSeq ι → EuclideanSpace ℝ (Fin K) :=
    fun n ω ↦ WithLp.toLp 2 fun k : Fin K ↦ m n k + rademacherSeries ι F (w n k) ω
  let E : Set (EuclideanSpace ℝ (Fin K)) := {x | ∀ k : Fin K, c ≤ x k}
  have hσ_ne : σsq ≠ 0 := NNReal.coe_ne_zero.mp hσsq.ne'
  have hE_eq : E = ⋂ k : Fin K, (fun x : EuclideanSpace ℝ (Fin K) ↦ x k) ⁻¹' Set.Ici c := by
    ext x; simp [E]
  have hE_closed : IsClosed E := by
    rw [hE_eq]; exact isClosed_iInter fun k ↦ isClosed_Ici.preimage (PiLp.continuous_apply 2 _ k)
  have hE_open_sub : {x : EuclideanSpace ℝ (Fin K) | ∀ k : Fin K, c < x k} ⊆ interior E := by
    refine interior_maximal (fun x hx k ↦ (hx k).le) ?_
    rw [show {x : EuclideanSpace ℝ (Fin K) | ∀ k : Fin K, c < x k} =
        ⋂ k : Fin K, (fun x : EuclideanSpace ℝ (Fin K) ↦ x k) ⁻¹' Set.Ioi c from by ext; simp]
    exact isOpen_iInter_of_finite fun k ↦ isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ k)
  have hE_frontier : frontier E ⊆ ⋃ k : Fin K, {x : EuclideanSpace ℝ (Fin K) | x k = c} := by
    intro x hx
    have hxE : x ∈ E := hE_closed.frontier_subset hx
    have hx_not_int : x ∉ {y : EuclideanSpace ℝ (Fin K) | ∀ k : Fin K, c < y k} := fun h ↦
      (mem_frontier_iff_notMem_interior hxE).mp hx (hE_open_sub h)
    simp only [Set.mem_ofPred_eq, not_forall, not_lt] at hx_not_int
    obtain ⟨k, hk_le⟩ := hx_not_int
    exact Set.mem_iUnion.mpr ⟨k, le_antisymm hk_le (hxE k)⟩
  have h_null_frontier : independentGaussianVectorMeasure K μ σsq (frontier E) = 0 := by
    refine measure_mono_null hE_frontier (measure_iUnion_null fun k ↦ ?_)
    have h_eq_box : {x : EuclideanSpace ℝ (Fin K) | x k = c} =
        {x : EuclideanSpace ℝ (Fin K) | ∀ j : Fin K, x j ∈ if j = k then {c} else Set.univ} := by
      ext x; simp only [Set.mem_ofPred_eq]
      exact ⟨fun hx j ↦ by split_ifs with hjk; exacts [hjk ▸ hx, Set.mem_univ _],
        fun hx ↦ by simpa using hx k⟩
    rw [h_eq_box, independentGaussianVectorMeasure_box K μ σsq _ fun j ↦ by split_ifs <;> simp]
    have h_atom : gaussianReal μ σsq {c} = 0 := by
      have := nullSingletonClass_gaussianReal (μ := μ) hσ_ne
      exact measure_singleton c
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [h_atom])
  let ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)) :=
    ⟨independentGaussianVectorMeasure K μ σsq, inferInstance⟩
  have h_ν_eq : ν = ((independentGaussianVectorMeasure K μ σsq).map id).toProbabilityMeasure :=
    Subtype.ext (by simp [ν, Measure.map_id, Measure.toProbabilityMeasure])
  have h_null_ν : ν (frontier E) = 0 := by
    change ((independentGaussianVectorMeasure K μ σsq) (frontier E)).toNNReal = 0
    simp [h_null_frontier]
  have h_tend := MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto
    (h_ν_eq ▸ hclt.tendsto) h_null_ν
  have h_real_tend : Tendsto
      (fun n ↦ (((rademacherSeqMeasure ι).map (X n) E).toNNReal : ℝ)) atTop (𝓝 (ν E : ℝ)) :=
    (NNReal.continuous_coe.tendsto (ν E)).comp h_tend
  have hX_meas : ∀ n, Measurable (X n) := fun n ↦
    (WithLp.measurable_toLp 2 (Fin K → ℝ)).comp (measurable_pi_iff.mpr fun k ↦
      measurable_const.add (measurable_rademacherSeries ι F (w n k)))
  have h_lhs_eq : (fun n ↦ (((rademacherSeqMeasure ι).map (X n) E).toNNReal : ℝ)) =
      fun n ↦ (rademacherSeqMeasure ι).real
        {ω : RademacherSeq ι | ∀ k : Fin K, c ≤ m n k + rademacherSeries ι F (w n k) ω} := by
    ext n; change ((rademacherSeqMeasure ι).map (X n)).real E = _
    rw [map_measureReal_apply (hX_meas n) hE_closed.measurableSet]; rfl
  have h_rhs_eq : (ν E : ℝ) = ((gaussianReal μ σsq).real (Set.Ici c)) ^ K := by
    change (independentGaussianVectorMeasure K μ σsq).real E = _
    rw [Measure.real, show E = {x : EuclideanSpace ℝ (Fin K) | ∀ k, x k ∈ Set.Ici c} from rfl,
      independentGaussianVectorMeasure_box K μ σsq _ fun _ ↦ measurableSet_Ici,
      ENNReal.toReal_prod, Finset.prod_const, Finset.card_fin]; rfl
  refine ⟨?_, measureReal_nonneg, ?_⟩
  · simpa only [h_lhs_eq, h_rhs_eq] using h_real_tend
  · have h_compl : (gaussianReal μ σsq).real (Set.Ici c) +
        (gaussianReal μ σsq).real (Set.Iio c) = 1 := by
      rw [← measureReal_union (Set.disjoint_left.mpr fun _ hx hy ↦ not_le_of_gt hy hx)
        measurableSet_Iio, Set.Ici_union_Iio, probReal_univ]
    have h_pos_iio : 0 < (gaussianReal μ σsq).real (Set.Iio c) := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      refine ⟨pos_iff_ne_zero.mpr fun h0 ↦ ?_, measure_lt_top _ _⟩
      have h_vol : volume (Set.Iio c) = 0 := (gaussianReal_absolutelyContinuous' μ hσ_ne) h0
      simp [Real.volume_Iio] at h_vol
    linarith
end MultivariateCLT

/-! ### Active Positive and Negative Non-Vacuity Witnesses -/

section Witnesses

private lemma rademacherBlock_witness_aux (n : ℕ) (k : Fin 2) :
    Summable fun i : ℕ ↦
      (if i < 2 * (n + 1) ∧ i % 2 = (k : ℕ) then (√((n : ℝ) + 1))⁻¹ else 0) ^ 2 :=
  summable_of_ne_finset_zero (s := Finset.range (2 * (n + 1))) fun i hi ↦ by
    rw [Finset.mem_range] at hi; simp [hi]

private lemma rademacherBlock_witness_sum_sq (n : ℕ) (k : Fin 2) :
    (∑' i : ℕ,
      (if i < 2 * (n + 1) ∧ i % 2 = (k : ℕ) then (√((n : ℝ) + 1))⁻¹ else 0) ^ 2) = 1 := by
  let f : ℕ → ℝ := fun i ↦
    (if i < 2 * (n + 1) ∧ i % 2 = (k : ℕ) then (√((n : ℝ) + 1))⁻¹ else 0) ^ 2
  rw [tsum_eq_sum (s := Finset.range (2 * (n + 1))) fun i hi ↦ by
    rw [Finset.mem_range] at hi; simp [hi]]
  have h_sum_ite : ∑ i ∈ Finset.range (2 * (n + 1)), f i =
      ∑ i ∈ (Finset.range (2 * (n + 1))).filter (fun i ↦ i % 2 = (k : ℕ)), ((n : ℝ) + 1)⁻¹ := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; dsimp only [f]
    by_cases hmod : i % 2 = (k : ℕ)
    · simp [hi, hmod, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1)]
    · simp [hmod]
  have h_card : ((Finset.range (2 * (n + 1))).filter (fun i ↦ i % 2 = (k : ℕ))).card = n + 1 := by
    have h_bij : ((Finset.range (n + 1)).image (fun j ↦ 2 * j + (k : ℕ))) =
        (Finset.range (2 * (n + 1))).filter (fun i ↦ i % 2 = (k : ℕ)) := by
      ext i; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
      exact ⟨by rintro ⟨j, hj, rfl⟩; have hk := k.isLt; exact ⟨by omega, by omega⟩,
        by rintro ⟨hi, hmod⟩; exact ⟨i / 2, by omega, by omega⟩⟩
    rw [← h_bij, Finset.card_image_of_injective _ fun a b hab ↦ by omega, Finset.card_range]
  rw [h_sum_ite, Finset.sum_const, h_card, nsmul_eq_mul]; push_cast
  exact mul_inv_cancel₀ (by positivity)

/-- **Positive non-vacuity witness**: on the canonical Rademacher sequence space over `ℕ` with
exhaustion `Finset.range`, the disjoint even/odd block-averaged Rademacher vectors in
`EuclideanSpace ℝ (Fin 2)` satisfy all hypotheses of `tendstoInDistribution_rademacherSeriesVec`
and `tendsto_prob_forall_rademacherSeriesVec_ge` with limit `independentGaussianVectorMeasure 2 0 1`
and positive-orthant limit probability `((gaussianReal 0 1).real (Set.Ici 0)) ^ 2 < 1`. -/
theorem exists_rademacherSeriesVec_clt_witness :
    ∃ (w : ℕ → Fin 2 → ℕ → ℝ),
      TendstoInDistribution
        (fun n (ω : RademacherSeq ℕ) ↦
          WithLp.toLp 2 fun k : Fin 2 ↦ rademacherSeries ℕ Finset.range (w n k) ω)
        atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun _ ↦ rademacherSeqMeasure ℕ) (independentGaussianVectorMeasure 2 0 1) ∧
      Tendsto
        (fun n ↦ (rademacherSeqMeasure ℕ).real
          {ω : RademacherSeq ℕ | ∀ k : Fin 2, 0 ≤ rademacherSeries ℕ Finset.range (w n k) ω})
        atTop (𝓝 (((gaussianReal 0 1).real (Set.Ici 0)) ^ 2)) ∧
      ((gaussianReal 0 1).real (Set.Ici 0)) < 1 := by
  let w : ℕ → Fin 2 → ℕ → ℝ := fun n k i ↦
    if i < 2 * (n + 1) ∧ i % 2 = (k : ℕ) then (√((n : ℝ) + 1))⁻¹ else 0
  have h_cov : ⋃ n : ℕ, (Finset.range n : Set ℕ) = Set.univ := by
    ext i; simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, Set.mem_univ, iff_true]
    exact ⟨i + 1, Nat.lt_succ_self i⟩
  have hm : ∀ _ : Fin 2, Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := fun _ ↦ tendsto_const_nhds
  have hvar : ∀ k : Fin 2, Tendsto (fun n ↦ ∑' i, w n k i ^ 2) atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    intro k; simpa [w] using (tendsto_const_nhds (x := (1 : ℝ))).congr
      (fun n ↦ (rademacherBlock_witness_sum_sq n k).symm)
  have hcov : ∀ k l : Fin 2, k ≠ l → Tendsto (fun n ↦ ∑' i, w n k i * w n l i) atTop (𝓝 0) := by
    intro k l hkl
    have h_zero : ∀ n i, w n k i * w n l i = 0 := fun n i ↦ by
      dsimp only [w]; split_ifs
      · exact False.elim (hkl (Fin.ext (by omega)))
      all_goals simp
    simp_rw [h_zero, tsum_zero]; exact tendsto_const_nhds
  have hmax : ∀ k : Fin 2, ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, |w n k i| ≤ ε := by
    intro k ε hε
    have h_lim : Tendsto (fun n : ℕ ↦ (√((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    filter_upwards [(tendsto_order.mp h_lim).2 ε hε] with n hn i
    dsimp only [w]; split_ifs
    · rw [abs_of_nonneg (by positivity)]; exact hn.le
    · simpa using hε.le
  have hclt := tendstoInDistribution_rademacherSeriesVec 2 Finset.range_mono h_cov
    (fun _ _ ↦ 0) w 0 1 rademacherBlock_witness_aux hm hvar hcov hmax
  have hport := tendsto_prob_forall_rademacherSeriesVec_ge 2 Finset.range_mono h_cov
    (fun _ _ ↦ 0) w 0 1 (by norm_num) rademacherBlock_witness_aux hm hvar hcov hmax 0
  refine ⟨w, ?_, ?_, hport.2.2⟩ <;> [simpa using hclt; simpa using hport.1]

/-- **Negative sharpness witness (failure of uniform weight negligibility)**: when `K = 1` and
`w n 0 0 = 1` (with `w n 0 i = 0` for `i ≠ 0`), every hypothesis of
`tendstoInDistribution_rademacherSeriesVec` except asymptotic weight negligibility holds, yet the
resulting Rademacher series fails to converge in distribution to
`independentGaussianVectorMeasure 1 0 1`. -/
theorem not_tendstoInDistribution_rademacherSeriesVec_of_nonnegligible :
    ∃ (w : ℕ → Fin 1 → ℕ → ℝ),
      (∀ n k, Summable fun i ↦ w n k i ^ 2) ∧
      (∀ k, Tendsto (fun n ↦ ∑' i, w n k i ^ 2) atTop (𝓝 ((1 : ℝ≥0) : ℝ))) ∧
      ¬ TendstoInDistribution
        (fun n (ω : RademacherSeq ℕ) ↦
          WithLp.toLp 2 fun k : Fin 1 ↦ rademacherSeries ℕ Finset.range (w n k) ω)
        atTop (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (fun _ ↦ rademacherSeqMeasure ℕ) (independentGaussianVectorMeasure 1 0 1) := by
  let w : ℕ → Fin 1 → ℕ → ℝ := fun _ _ i ↦ if i = 0 then 1 else 0
  have hw_sum : ∀ n k, Summable fun i ↦ w n k i ^ 2 := fun n k ↦
    summable_of_ne_finset_zero (s := {0}) fun i hi ↦ by simp [w, Finset.mem_singleton.not.mp hi]
  have hvar : ∀ k, Tendsto (fun n ↦ ∑' i, w n k i ^ 2) atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := fun k ↦ by
    simp_rw [show ∀ n, ∑' i, w n k i ^ 2 = 1 from fun n ↦ by rw [tsum_eq_single 0] <;> simp [w]]
    exact tendsto_const_nhds
  refine ⟨w, hw_sum, hvar, fun hclt ↦ ?_⟩
  let t : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ Real.pi
  have h_char := hclt.tendsto_charFun t
  have h_series_val : ∀ n (ω : RademacherSeq ℕ),
      rademacherSeries ℕ Finset.range (w n 0) ω = ω 0 := fun n ω ↦ by
    dsimp only [rademacherSeries]
    have h_ev : ∀ᶠ r in atTop, ∑ i ∈ Finset.range r, w n 0 i * ω i = ω 0 := by
      filter_upwards [eventually_ge_atTop 1] with r hr
      rw [Finset.sum_eq_single 0]
      · simp [w]
      · intro i _ hi0; simp [w, hi0]
      · intro h0; exact absurd (Finset.mem_range.mpr hr) h0
    exact Tendsto.limUnder_eq (tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm))
  have h_lhs : ∀ n, charFun ((rademacherSeqMeasure ℕ).map fun ω ↦
      WithLp.toLp 2 fun k : Fin 1 ↦ rademacherSeries ℕ Finset.range (w n k) ω) t = (-1 : ℂ) := by
    intro n
    have h_meas : Measurable fun ω : RademacherSeq ℕ ↦
        WithLp.toLp 2 fun k : Fin 1 ↦ rademacherSeries ℕ Finset.range (w n k) ω :=
      (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp
        (measurable_pi_iff.mpr fun k ↦ measurable_rademacherSeries ℕ Finset.range (w n k))
    rw [charFun_apply, integral_map h_meas.aemeasurable (by fun_prop)]
    have h_inner : ∀ ω : RademacherSeq ℕ,
        ⟪WithLp.toLp 2 fun k : Fin 1 ↦ rademacherSeries ℕ Finset.range (w n k) ω, t⟫ =
          Real.pi * ω 0 := fun ω ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [t, h_series_val]
    simp_rw [h_inner]
    rw [show (∫ ω : RademacherSeq ℕ, Complex.exp (((Real.pi * ω 0 : ℝ) : ℂ) * Complex.I)
          ∂rademacherSeqMeasure ℕ) =
        charFun ((rademacherSeqMeasure ℕ).map fun ω ↦ ω 0) Real.pi from by
      rw [charFun_apply_real, integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop)]
      simp,
      measure_map_eval_rademacherSeq, TauCeti.Probability.charFun_rademacherMeasure, Real.cos_pi]
    norm_num
  have h_rhs : charFun ((independentGaussianVectorMeasure 1 0 1).map id) t =
      ((Real.exp (-(Real.pi ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [Measure.map_id, charFun_independentGaussianVectorMeasure, Complex.ofReal_exp]; simp [t]
  rw [h_rhs] at h_char; simp_rw [h_lhs] at h_char
  have h_re := congrArg Complex.re (tendsto_nhds_unique tendsto_const_nhds h_char)
  simp only [Complex.neg_re, Complex.one_re, Complex.ofReal_re] at h_re
  linarith [Real.exp_pos (-(Real.pi ^ 2 / 2))]

/-- **Negative sharpness witness (failure of a.e. convergence without square-summability)**:
for `w _ = 1` on `ℕ` with exhaustion `Finset.range`, the Rademacher partial sums diverge almost
surely. -/
theorem not_ae_tendsto_rademacherSeries_const_one :
    ¬ ∀ᵐ ω ∂(rademacherSeqMeasure ℕ),
      Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (1 : ℝ) * ω i) atTop
        (𝓝 (rademacherSeries ℕ Finset.range (fun _ ↦ 1) ω)) := by
  intro h_ae
  have h_all : ∀ᵐ ω ∂(rademacherSeqMeasure ℕ), ∀ n : ℕ, |ω n| = 1 :=
    ae_all_iff.mpr fun n ↦ ae_abs_eval_rademacherSeq_eq_one ℕ n
  have h_empty : ∀ᵐ ω ∂(rademacherSeqMeasure ℕ), False := by
    filter_upwards [h_ae, h_all] with ω hω h_abs
    have h_diff : Tendsto (fun n ↦ (∑ i ∈ Finset.range (n + 1), (1 : ℝ) * ω i) -
        ∑ i ∈ Finset.range n, (1 : ℝ) * ω i) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, sub_self] using (hω.comp (tendsto_add_atTop_nat 1)).sub hω
    have h_term : ∀ n, (∑ i ∈ Finset.range (n + 1), (1 : ℝ) * ω i) -
        ∑ i ∈ Finset.range n, (1 : ℝ) * ω i = ω n := fun n ↦ by
      rw [Finset.sum_range_succ, add_sub_cancel_left, one_mul]
    simp_rw [h_term] at h_diff
    have h_norm : Tendsto (fun n ↦ |ω n|) atTop (𝓝 0) := by simpa using h_diff.abs
    have h_one : Tendsto (fun n ↦ |ω n|) atTop (𝓝 1) := by simp_rw [h_abs]; exact tendsto_const_nhds
    exact zero_ne_one (tendsto_nhds_unique h_norm h_one)
  rw [ae_iff] at h_empty
  have h_univ : rademacherSeqMeasure ℕ Set.univ = 0 := by
    simpa only [not_false_eq_true, Set.ofPred_true] using h_empty
  rw [measure_univ] at h_univ; exact one_ne_zero h_univ
end Witnesses
end ProbabilityTheory
