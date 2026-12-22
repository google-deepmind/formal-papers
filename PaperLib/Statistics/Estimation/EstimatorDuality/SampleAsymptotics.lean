module

public import PaperLib.Statistics.Estimation.EstimatorDuality.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Moments.Variance

/-!
# Conditional i.i.d. Sampling Asymptotics and Countable Dense-Range Non-Closed Counterexample

$n$-fold conditionally i.i.d. product kernels, exact $1/n$ Bayes-risk decay and $L^2$ Bayes
consistency for sample averages of square-integrable unbiased estimators, and an explicit
countable model on `ℕ × ℕ` whose unbiasedness and Bayes operators have non-closed dense ranges.

## Main declarations

- `PaperLib.ProbabilityTheory.iidKernel`, `PaperLib.ProbabilityTheory.iidKernel_def`,
  `PaperLib.ProbabilityTheory.iidKernel_apply`,
  `PaperLib.ProbabilityTheory.instIsMarkovKernelIidKernel`,
  `PaperLib.ProbabilityTheory.measurePreserving_eval_iidKernel`,
  `PaperLib.ProbabilityTheory.measurePreserving_eval_marginal`,
  `PaperLib.ProbabilityTheory.iidSampleMeanL2`, `PaperLib.ProbabilityTheory.iidSampleMeanL2_def`,
  `PaperLib.ProbabilityTheory.coeFn_iidSampleMeanL2`: $n$-fold conditionally i.i.d. product kernel
  and sample-mean estimator in `L²`.
- `PaperLib.ProbabilityTheory.unbiasedOp_iidSampleMeanL2`,
  `PaperLib.ProbabilityTheory.bayesRiskL2_iidSampleMeanL2_eq_div`,
  `PaperLib.ProbabilityTheory.bayesRiskL2_iidSampleMeanL2_eq_add_bayesOp`,
  `PaperLib.ProbabilityTheory.tendsto_bayesRiskL2_bayesOp_iid`,
  `PaperLib.ProbabilityTheory.tendsto_norm_sq_iidSampleMeanL2_sub_bayesOp`,
  `PaperLib.ProbabilityTheory.tendsto_bayesRiskL2_bayesOp_of_tendsto`,
  `PaperLib.ProbabilityTheory.tendsto_norm_sq_sub_bayesOp_of_tendsto`: exact $1/n$ risk decay,
  Pythagorean decomposition, and $L^2$ Bayes consistency.
- `PaperLib.ProbabilityTheory.geomPriorNat`, `PaperLib.ProbabilityTheory.geomPriorNat_def`,
  `PaperLib.ProbabilityTheory.geomPriorNat_singleton`,
  `PaperLib.ProbabilityTheory.instIsProbabilityMeasureGeomPriorNat`,
  `PaperLib.ProbabilityTheory.sparseAtomKernelNat`,
  `PaperLib.ProbabilityTheory.sparseAtomKernelNat_def`,
  `PaperLib.ProbabilityTheory.sparseAtomKernelNat_apply`,
  `PaperLib.ProbabilityTheory.instIsMarkovKernelSparseAtomKernelNat`,
  `PaperLib.ProbabilityTheory.marginalModelMeasure_sparseAtomKernelNat_zero`,
  `PaperLib.ProbabilityTheory.marginalModelMeasure_sparseAtomKernelNat_succ`,
  `PaperLib.ProbabilityTheory.coeFn_unbiasedOp_sparseAtomKernelNat`,
  `PaperLib.ProbabilityTheory.coeFn_bayesOp_sparseAtomKernelNat_succ`,
  `PaperLib.ProbabilityTheory.ker_bayesOp_sparseAtomKernelNat_eq_bot`,
  `PaperLib.ProbabilityTheory.topologicalClosure_range_unbiasedOp_sparseAtomKernelNat`,
  `PaperLib.ProbabilityTheory.ker_unbiasedOp_sparseAtomKernelNat_eq_bot`,
  `PaperLib.ProbabilityTheory.topologicalClosure_range_bayesOp_sparseAtomKernelNat`,
  `PaperLib.ProbabilityTheory.exists_not_mem_range_unbiasedOp_sparseAtomKernelNat`,
  `PaperLib.ProbabilityTheory.exists_not_mem_range_bayesOp_sparseAtomKernelNat`: countable `ℕ × ℕ`
  model with injective operators whose ranges are proper and dense.

## References

- E. L. Lehmann and G. Casella, *Theory of Point Estimation*, Springer, 1998.
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998.
* Siamak Noorbaloochi, Glen Meeden, *Unbiasedness and Bayes Estimation*, arXiv:1512.03508 (2015)
  (source licensed under CC0 1.0).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### $n$-fold conditionally i.i.d. product kernel and sample-mean estimator -/

section IIDKernel

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

/-- The $n$-fold conditionally i.i.d. product Markov kernel sending `θ` to the product
probability measure `Measure.pi (fun _ : Fin n ↦ P θ)`. -/
@[expose] noncomputable def iidKernel (P : Kernel Θ X) [IsMarkovKernel P] (n : ℕ) :
    Kernel Θ (Fin n → X) where
  toFun θ := Measure.pi (fun _ : Fin n ↦ P θ)
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (S := Set.pi univ '' Set.pi univ fun _ : Fin n ↦ {s : Set X | MeasurableSet s})
      generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨B, hB, rfl⟩
    have hBmeas : ∀ i, MeasurableSet (B i) := fun i ↦ hB i (mem_univ i)
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod Finset.univ fun i _ ↦ Kernel.measurable_coe P (hBmeas i)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.iidKernel`. -/
theorem iidKernel_def (P : Kernel Θ X) [IsMarkovKernel P] (n : ℕ) :
    ⇑(iidKernel P n) = fun θ ↦ Measure.pi (fun _ : Fin n ↦ P θ) := rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.iidKernel P n` at a parameter `θ`. -/
@[simp, grind =] theorem iidKernel_apply (P : Kernel Θ X) [IsMarkovKernel P] (n : ℕ) (θ : Θ) :
    iidKernel P n θ = Measure.pi (fun _ : Fin n ↦ P θ) := rfl

/-- `PaperLib.ProbabilityTheory.iidKernel P n` is a Markov kernel. -/
instance instIsMarkovKernelIidKernel (P : Kernel Θ X) [IsMarkovKernel P] (n : ℕ) :
    IsMarkovKernel (iidKernel P n) :=
  ⟨fun θ ↦ by rw [iidKernel_apply]; infer_instance⟩

/-- The `i`-th coordinate evaluation `x ↦ x i` is measure-preserving from `iidKernel P n θ` to
`P θ`. -/
theorem measurePreserving_eval_iidKernel (P : Kernel Θ X) [IsMarkovKernel P] (n : ℕ) (θ : Θ)
    (i : Fin n) :
    MeasurePreserving (fun x : Fin n → X ↦ x i) (iidKernel P n θ) (P θ) := by
  rw [iidKernel_apply]
  exact measurePreserving_eval (fun _ : Fin n ↦ P θ) i

/-- The `i`-th coordinate evaluation `x ↦ x i` is measure-preserving from
`marginalModelMeasure π (iidKernel P n)` to `marginalModelMeasure π P`. -/
theorem measurePreserving_eval_marginal (π : Measure Θ)
    (P : Kernel Θ X) [IsMarkovKernel P] (n : ℕ) (i : Fin n) :
    MeasurePreserving (fun x : Fin n → X ↦ x i)
      (marginalModelMeasure π (iidKernel P n)) (marginalModelMeasure π P) := by
  refine ⟨measurable_pi_apply i, ?_⟩
  rw [marginalModelMeasure_def, marginalModelMeasure_def,
    Measure.map_comp π (iidKernel P n) (measurable_pi_apply i)]
  refine Measure.comp_congr (ae_of_all π fun θ ↦ ?_)
  rw [Kernel.map_apply _ (measurable_pi_apply i)]
  exact (measurePreserving_eval_iidKernel P n θ i).map_eq

/-- Empirical sample-mean estimator in `Lp ℝ 2 (marginalModelMeasure π (iidKernel P n))`
averaging the `n` coordinate lifts of `U` (taking the value `0` at `n = 0`). -/
@[expose] noncomputable def iidSampleMeanL2 (π : Measure Θ)
    (P : Kernel Θ X) [IsMarkovKernel P] (n : ℕ)
    (U : Lp ℝ 2 (marginalModelMeasure π P)) :
    Lp ℝ 2 (marginalModelMeasure π (iidKernel P n)) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n,
    Lp.compMeasurePreservingₗ ℝ (fun x : Fin n → X ↦ x i)
      (measurePreserving_eval_marginal π P n i) U

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.iidSampleMeanL2`. -/
theorem iidSampleMeanL2_def (π : Measure Θ)
    (P : Kernel Θ X) [IsMarkovKernel P] (n : ℕ) (U : Lp ℝ 2 (marginalModelMeasure π P)) :
    iidSampleMeanL2 π P n U =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        Lp.compMeasurePreservingₗ ℝ (fun x : Fin n → X ↦ x i)
          (measurePreserving_eval_marginal π P n i) U := rfl

/-- Almost-everywhere evaluation of `PaperLib.ProbabilityTheory.iidSampleMeanL2` under the $n$-fold
marginal model measure. -/
theorem coeFn_iidSampleMeanL2 (π : Measure Θ)
    (P : Kernel Θ X) [IsMarkovKernel P] (n : ℕ) (U : Lp ℝ 2 (marginalModelMeasure π P)) :
    (iidSampleMeanL2 π P n U : (Fin n → X) → ℝ) =ᵐ[marginalModelMeasure π (iidKernel P n)]
      fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, U (x i) := by
  rw [iidSampleMeanL2_def]
  let g : Fin n → Lp ℝ 2 (marginalModelMeasure π (iidKernel P n)) := fun i ↦
    Lp.compMeasurePreservingₗ ℝ (fun x : Fin n → X ↦ x i)
      (measurePreserving_eval_marginal π P n i) U
  have hcoord (i : Fin n) :
      (g i : (Fin n → X) → ℝ) =ᵐ[marginalModelMeasure π (iidKernel P n)] fun x ↦ U (x i) :=
    Lp.coeFn_compMeasurePreserving U (measurePreserving_eval_marginal π P n i)
  have hsum : (⇑(∑ i : Fin n, g i) : (Fin n → X) → ℝ)
      =ᵐ[marginalModelMeasure π (iidKernel P n)] fun x ↦ ∑ i : Fin n, U (x i) := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ g, ae_all_iff.mpr hcoord] with x hx1 hx2
    rw [hx1]
    exact Finset.sum_congr rfl fun i _ ↦ hx2 i
  filter_upwards [Lp.coeFn_smul (n : ℝ)⁻¹ (∑ i : Fin n, g i), hsum] with x hx1 hx2
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]

end IIDKernel

/-! ### Risk decay and $L^2$ Bayes consistency under conditionally i.i.d. sampling -/

section Consistency

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

private lemma ae_memLp_kernel_of_memLp_marginal {π : Measure Θ}
    {P : Kernel Θ X} (U : Lp ℝ 2 (marginalModelMeasure π P)) :
    ∀ᵐ θ ∂π, MemLp (U : X → ℝ) 2 (P θ) := by
  have hsq : Integrable (fun x ↦ (U x) ^ 2) (P ∘ₘ π) := by
    rw [← marginalModelMeasure_def]
    exact (Lp.memLp U).integrable_sq
  filter_upwards [Measure.ae_integrable_of_integrable_comp hsq] with θ hθ
  exact (memLp_two_iff_integrable_sq (Lp.stronglyMeasurable U).aestronglyMeasurable).mpr hθ

private lemma bayesRiskL2_eq_integral_kernel {Y : Type*} [MeasurableSpace Y]
    (π : Measure Θ) [IsProbabilityMeasure π] (Q : Kernel Θ Y) [IsMarkovKernel Q]
    (δ : Lp ℝ 2 (marginalModelMeasure π Q)) (γ : Lp ℝ 2 π) :
    bayesRiskL2 π Q δ γ = ∫ θ, ∫ y, (δ y - γ θ) ^ 2 ∂(Q θ) ∂π := by
  rw [bayesRiskL2_eq_integral]
  let u : Lp ℝ 2 (jointModelMeasure π Q) := dataLiftL2 π Q δ - paramLiftL2 π Q γ
  have hu_ae : (u : Y × Θ → ℝ) =ᵐ[jointModelMeasure π Q] fun p ↦ δ p.1 - γ p.2 := by
    filter_upwards [Lp.coeFn_sub (dataLiftL2 π Q δ) (paramLiftL2 π Q γ),
      coeFn_dataLiftL2 π Q δ, coeFn_paramLiftL2 π Q γ] with p hp h1 h2
    rw [hp, Pi.sub_apply, h1, h2]
  have hint_joint : Integrable (fun p : Y × Θ ↦ (δ p.1 - γ p.2) ^ 2) (jointModelMeasure π Q) :=
    (Lp.memLp u).integrable_sq.congr (by filter_upwards [hu_ae] with p hp; rw [hp])
  have hint_cp : Integrable (fun q : Θ × Y ↦ (δ q.2 - γ q.1) ^ 2) (π ⊗ₘ Q) := by
    rw [jointModelMeasure_def] at hint_joint
    simpa [Function.comp_def] using
      (integrable_map_measure hint_joint.aestronglyMeasurable
        measurable_swap.aemeasurable).mp hint_joint
  rw [jointModelMeasure_def, integral_map measurable_swap.aemeasurable
    hint_joint.aestronglyMeasurable]
  exact Measure.integral_compProd hint_cp

private lemma ae_iidSampleMeanL2_kernel {π : Measure Θ}
    {P : Kernel Θ X} [IsMarkovKernel P] (n : ℕ) (U : Lp ℝ 2 (marginalModelMeasure π P)) :
    ∀ᵐ θ ∂π, (iidSampleMeanL2 π P n U : (Fin n → X) → ℝ) =ᵐ[iidKernel P n θ]
      fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, U (x i) := by
  refine Measure.ae_ae_of_ae_comp ?_
  rw [← marginalModelMeasure_def]
  exact coeFn_iidSampleMeanL2 π P n U

private lemma ae_integral_eq_of_unbiasedOp {π : Measure Θ} [IsProbabilityMeasure π]
    {P : Kernel Θ X} [IsMarkovKernel P] {U : Lp ℝ 2 (marginalModelMeasure π P)} {γ : Lp ℝ 2 π}
    (hunb : unbiasedOp π P U = γ) :
    ∀ᵐ θ ∂π, ∫ x, U x ∂(P θ) = γ θ := by
  filter_upwards [coeFn_unbiasedOp_ae_eq_integral π P U] with θ hθ
  rw [← hθ, hunb]

/-- Averaging `n ≥ 1` conditionally i.i.d. copies of an estimator preserves its unbiasedness
image: `unbiasedOp π (iidKernel P n) (iidSampleMeanL2 π P n U) = γ` whenever `unbiasedOp π P U = γ`.
-/
theorem unbiasedOp_iidSampleMeanL2 {π : Measure Θ} [IsProbabilityMeasure π]
    {P : Kernel Θ X} [IsMarkovKernel P] {U : Lp ℝ 2 (marginalModelMeasure π P)} {γ : Lp ℝ 2 π}
    (hunb : unbiasedOp π P U = γ) :
    ∀ {n : ℕ}, 0 < n → unbiasedOp π (iidKernel P n) (iidSampleMeanL2 π P n U) = γ := by
  intro n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Lp.ext_iff]
  filter_upwards [coeFn_unbiasedOp_ae_eq_integral π (iidKernel P n) (iidSampleMeanL2 π P n U),
    ae_iidSampleMeanL2_kernel n U, ae_integrable_of_memLp_marginal (Lp.memLp U),
    ae_integral_eq_of_unbiasedOp hunb] with θ hθ_unb hθ_Un hθ_int hθ_mean
  have hcoord_int (i : Fin n) :
      Integrable (fun x : Fin n → X ↦ U (x i)) (Measure.pi (fun _ : Fin n ↦ P θ)) :=
    integrable_comp_eval hθ_int
  have hcoord_mean (i : Fin n) :
      ∫ x : Fin n → X, U (x i) ∂(Measure.pi (fun _ : Fin n ↦ P θ)) = γ θ := by
    rw [integral_comp_eval (Lp.stronglyMeasurable U).aestronglyMeasurable, hθ_mean]
  rw [hθ_unb, integral_congr_ae hθ_Un, iidKernel_apply, integral_const_mul,
    integral_finsetSum _ fun i _ ↦ hcoord_int i]
  simp_rw [hcoord_mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Exact $1/n$ Bayes-risk decay for the sample mean of `n ≥ 1` conditionally i.i.d. copies of
an estimator `U` satisfying `unbiasedOp π P U = γ`. -/
theorem bayesRiskL2_iidSampleMeanL2_eq_div {π : Measure Θ} [IsProbabilityMeasure π]
    {P : Kernel Θ X} [IsMarkovKernel P] {U : Lp ℝ 2 (marginalModelMeasure π P)} {γ : Lp ℝ 2 π}
    (hunb : unbiasedOp π P U = γ) :
    ∀ {n : ℕ}, 0 < n →
      bayesRiskL2 π (iidKernel P n) (iidSampleMeanL2 π P n U) γ = bayesRiskL2 π P U γ / n := by
  intro n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hinner_eq : ∀ᵐ θ ∂π,
      ∫ x, ((iidSampleMeanL2 π P n U : (Fin n → X) → ℝ) x - γ θ) ^ 2 ∂(iidKernel P n θ) =
        (∫ x, (U x - γ θ) ^ 2 ∂(P θ)) / n := by
    filter_upwards [ae_iidSampleMeanL2_kernel n U, ae_memLp_kernel_of_memLp_marginal U,
      ae_integral_eq_of_unbiasedOp hunb] with θ hθ_Un hθ_mem hθ_mean
    let μn : Measure (Fin n → X) := Measure.pi (fun _ : Fin n ↦ P θ)
    let S : (Fin n → X) → ℝ := fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, U (x i)
    have hsum_fn : (fun x : Fin n → X ↦ ∑ i : Fin n, U (x i)) =
        ∑ i : Fin n, fun x : Fin n → X ↦ U (x i) := by
      ext x; simp only [Finset.sum_apply]
    have hS_meas : StronglyMeasurable S :=
      stronglyMeasurable_const.mul
        (hsum_fn ▸ Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
          (Lp.stronglyMeasurable U).comp_measurable (measurable_pi_apply i))
    have hcoord_int (i : Fin n) : Integrable (fun x : Fin n → X ↦ U (x i)) μn :=
      integrable_comp_eval (hθ_mem.integrable one_le_two)
    have hcoord_mean (i : Fin n) : ∫ x : Fin n → X, U (x i) ∂μn = γ θ := by
      rw [integral_comp_eval (Lp.stronglyMeasurable U).aestronglyMeasurable, hθ_mean]
    have hS_mean : ∫ x, S x ∂μn = γ θ := by
      simp only [S, integral_const_mul, integral_finsetSum _ fun i _ ↦ hcoord_int i]
      simp_rw [hcoord_mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hvar_S : ∫ x, (S x - γ θ) ^ 2 ∂μn = Var[S; μn] := by
      rw [variance_eq_integral hS_meas.aestronglyMeasurable.aemeasurable, hS_mean]
    have hvar_sum : Var[S; μn] = ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * Var[U; P θ]) := by
      change Var[fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, U (x i); μn] = _
      rw [variance_const_mul, hsum_fn, variance_sum_pi (μ := fun _ : Fin n ↦ P θ)
        (fun _ ↦ hθ_mem), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hvar_U : Var[U; P θ] = ∫ x, (U x - γ θ) ^ 2 ∂(P θ) := by
      rw [variance_eq_integral hθ_mem.aestronglyMeasurable.aemeasurable, hθ_mean]
    have hcongr : ∫ x, ((iidSampleMeanL2 π P n U : (Fin n → X) → ℝ) x - γ θ) ^ 2
        ∂(iidKernel P n θ) = ∫ x, (S x - γ θ) ^ 2 ∂μn := by
      rw [iidKernel_apply]
      refine integral_congr_ae ?_
      filter_upwards [hθ_Un] with x hx
      rw [hx]
    rw [hcongr, hvar_S, hvar_sum, hvar_U]
    field_simp
  rw [bayesRiskL2_eq_integral_kernel π (iidKernel P n) (iidSampleMeanL2 π P n U) γ,
    integral_congr_ae hinner_eq, integral_div, bayesRiskL2_eq_integral_kernel π P U γ]

/-- Pythagorean decomposition of the $n$-sample empirical-average risk around the $n$-sample
Bayes estimator `bayesOp π (iidKernel P n) γ`. -/
theorem bayesRiskL2_iidSampleMeanL2_eq_add_bayesOp (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] (n : ℕ) (U : Lp ℝ 2 (marginalModelMeasure π P))
    (γ : Lp ℝ 2 π) :
    bayesRiskL2 π (iidKernel P n) (iidSampleMeanL2 π P n U) γ =
      bayesRiskL2 π (iidKernel P n) (bayesOp π (iidKernel P n) γ) γ +
        ‖iidSampleMeanL2 π P n U - bayesOp π (iidKernel P n) γ‖ ^ 2 :=
  bayesRiskL2_eq_add_norm_sub_bayesOp π (iidKernel P n) (iidSampleMeanL2 π P n U) γ

/-- Whenever the empirical-average Bayes risk tends to `0`, the optimal $n$-sample Bayes risk
also tends to `0` (without requiring `unbiasedOp π P U = γ`). -/
theorem tendsto_bayesRiskL2_bayesOp_of_tendsto {π : Measure Θ} [IsProbabilityMeasure π]
    {P : Kernel Θ X} [IsMarkovKernel P] {U : Lp ℝ 2 (marginalModelMeasure π P)} {γ : Lp ℝ 2 π}
    (hlim : Tendsto (fun n ↦ bayesRiskL2 π (iidKernel P n) (iidSampleMeanL2 π P n U) γ)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ bayesRiskL2 π (iidKernel P n) (bayesOp π (iidKernel P n) γ) γ)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ bayesRiskL2_nonneg _ _ _ _) (fun n ↦ ?_) hlim
  have hdecomp := bayesRiskL2_iidSampleMeanL2_eq_add_bayesOp π P n U γ
  linarith [sq_nonneg ‖iidSampleMeanL2 π P n U - bayesOp π (iidKernel P n) γ‖]

/-- Whenever the empirical-average Bayes risk tends to `0`, the squared $L^2$ distance between
`iidSampleMeanL2 π P n U` and `bayesOp π (iidKernel P n) γ` also tends to `0` (without requiring
`unbiasedOp π P U = γ`). -/
theorem tendsto_norm_sq_sub_bayesOp_of_tendsto {π : Measure Θ} [IsProbabilityMeasure π]
    {P : Kernel Θ X} [IsMarkovKernel P] {U : Lp ℝ 2 (marginalModelMeasure π P)} {γ : Lp ℝ 2 π}
    (hlim : Tendsto (fun n ↦ bayesRiskL2 π (iidKernel P n) (iidSampleMeanL2 π P n U) γ)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖iidSampleMeanL2 π P n U - bayesOp π (iidKernel P n) γ‖ ^ 2)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hlim
  have hdecomp := bayesRiskL2_iidSampleMeanL2_eq_add_bayesOp π P n U γ
  linarith [bayesRiskL2_nonneg π (iidKernel P n) (bayesOp π (iidKernel P n) γ) γ]

private lemma tendsto_bayesRiskL2_iidSampleMeanL2 {π : Measure Θ} [IsProbabilityMeasure π]
    {P : Kernel Θ X} [IsMarkovKernel P] {U : Lp ℝ 2 (marginalModelMeasure π P)} {γ : Lp ℝ 2 π}
    (hunb : unbiasedOp π P U = γ) :
    Tendsto (fun n ↦ bayesRiskL2 π (iidKernel P n) (iidSampleMeanL2 π P n U) γ) atTop (𝓝 0) := by
  refine ((tendsto_const_nhds (x := bayesRiskL2 π P U γ)).div_atTop
    tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (bayesRiskL2_iidSampleMeanL2_eq_div hunb hn).symm

/-- $L^2$ Bayes consistency for conditionally i.i.d. sampling: if `γ` admits a
square-integrable unbiased estimator `U`, then the optimal Bayes risk
`bayesRiskL2 π (iidKernel P n) (bayesOp π (iidKernel P n) γ) γ` tends to `0` as `n → ∞`. -/
theorem tendsto_bayesRiskL2_bayesOp_iid {π : Measure Θ} [IsProbabilityMeasure π]
    {P : Kernel Θ X} [IsMarkovKernel P] {U : Lp ℝ 2 (marginalModelMeasure π P)} {γ : Lp ℝ 2 π}
    (hunb : unbiasedOp π P U = γ) :
    Tendsto (fun n ↦ bayesRiskL2 π (iidKernel P n) (bayesOp π (iidKernel P n) γ) γ)
      atTop (𝓝 0) :=
  tendsto_bayesRiskL2_bayesOp_of_tendsto (tendsto_bayesRiskL2_iidSampleMeanL2 hunb)

/-- Asymptotic $L^2$ agreement between the sample-mean unbiased estimator
`iidSampleMeanL2 π P n U` and the $n$-sample Bayes estimator `bayesOp π (iidKernel P n) γ`. -/
theorem tendsto_norm_sq_iidSampleMeanL2_sub_bayesOp {π : Measure Θ} [IsProbabilityMeasure π]
    {P : Kernel Θ X} [IsMarkovKernel P] {U : Lp ℝ 2 (marginalModelMeasure π P)} {γ : Lp ℝ 2 π}
    (hunb : unbiasedOp π P U = γ) :
    Tendsto (fun n ↦ ‖iidSampleMeanL2 π P n U - bayesOp π (iidKernel P n) γ‖ ^ 2)
      atTop (𝓝 0) :=
  tendsto_norm_sq_sub_bayesOp_of_tendsto (tendsto_bayesRiskL2_iidSampleMeanL2 hunb)

end Consistency

/-! ### Countable `ℕ × ℕ` counterexample with non-closed dense range -/

section CountableCounterexample

/-- Geometric prior probability measure on `ℕ` assigning mass `2⁻¹ ^ (n + 1)` to `{n}`. -/
@[expose] noncomputable def geomPriorNat : Measure ℕ :=
  Measure.sum (fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac n)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.geomPriorNat`. -/
theorem geomPriorNat_def :
    geomPriorNat = Measure.sum (fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac n) := rfl

/-- Singleton mass `geomPriorNat {n} = (2 : ℝ≥0∞)⁻¹ ^ (n + 1)`. -/
@[grind =] theorem geomPriorNat_singleton (n : ℕ) :
    geomPriorNat {n} = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
  rw [geomPriorNat_def, Measure.sum_apply _ (measurableSet_singleton n)]
  refine (tsum_eq_single n fun k hk ↦ ?_).trans ?_
  · simp [hk]
  · simp

private lemma geomPriorNat_singleton_ne_zero (n : ℕ) : geomPriorNat {n} ≠ 0 :=
  geomPriorNat_singleton n ▸ pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)

/-- `PaperLib.ProbabilityTheory.geomPriorNat` is a probability measure. -/
instance instIsProbabilityMeasureGeomPriorNat : IsProbabilityMeasure geomPriorNat := by
  refine ⟨?_⟩
  rw [geomPriorNat_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel (by simp) (by simp)]

/-- Sparse-atom Markov kernel `ℕ → Measure ℕ` placing mass `1 - 2⁻¹ ^ (n + 1)` at `0` and
`2⁻¹ ^ (n + 1)` at `n + 1`. -/
@[expose] noncomputable def sparseAtomKernelNat : Kernel ℕ ℕ where
  toFun n :=
    ENNReal.ofReal (1 - (2 : ℝ)⁻¹ ^ (n + 1)) • Measure.dirac 0 +
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) • Measure.dirac (n + 1)
  measurable' := Measurable.of_discrete

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sparseAtomKernelNat`. -/
theorem sparseAtomKernelNat_def :
    ⇑sparseAtomKernelNat = fun n : ℕ ↦
      ENNReal.ofReal (1 - (2 : ℝ)⁻¹ ^ (n + 1)) • Measure.dirac 0 +
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) • Measure.dirac (n + 1) := rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.sparseAtomKernelNat` at `n : ℕ`. -/
@[grind =] theorem sparseAtomKernelNat_apply (n : ℕ) :
    sparseAtomKernelNat n =
      ENNReal.ofReal (1 - (2 : ℝ)⁻¹ ^ (n + 1)) • Measure.dirac 0 +
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) • Measure.dirac (n + 1) := rfl

private lemma inv_two_pow_le_one (n : ℕ) : (2 : ℝ)⁻¹ ^ (n + 1) ≤ 1 :=
  pow_le_one₀ (by positivity) (by norm_num)

/-- `PaperLib.ProbabilityTheory.sparseAtomKernelNat` is a Markov kernel. -/
instance instIsMarkovKernelSparseAtomKernelNat : IsMarkovKernel sparseAtomKernelNat := by
  refine ⟨fun n ↦ ⟨?_⟩⟩
  rw [sparseAtomKernelNat_apply]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr (inv_two_pow_le_one n)) (by positivity),
    sub_add_cancel, ENNReal.ofReal_one]

private lemma ofReal_inv_two_pow (n : ℕ) :
    ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_ofNat]

private lemma ofReal_inv_four_pow (n : ℕ) :
    ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (n + 1)) = (4 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_ofNat]

/-- The marginal measure `marginalModelMeasure geomPriorNat sparseAtomKernelNat` assigns mass
`2 / 3` to `{0}`. -/
theorem marginalModelMeasure_sparseAtomKernelNat_zero :
    marginalModelMeasure geomPriorNat sparseAtomKernelNat {0} = 2 / 3 := by
  rw [marginalModelMeasure_def, Measure.comp_eq_sum_of_countable,
    Measure.sum_apply _ (measurableSet_singleton 0)]
  have hterm (n : ℕ) :
      (geomPriorNat {n} • sparseAtomKernelNat n) {0} =
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1) * (1 - (2 : ℝ)⁻¹ ^ (n + 1))) := by
    rw [smul_apply, smul_eq_mul, geomPriorNat_singleton, sparseAtomKernelNat_apply]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton (0 : ℕ)),
      Set.indicator_of_mem (Set.mem_singleton (0 : ℕ)),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Nat.succ_ne_zero n)),
      Pi.one_apply, mul_one, mul_zero, add_zero]
    rw [← ofReal_inv_two_pow, ← ENNReal.ofReal_mul (pow_nonneg (by norm_num) _)]
  have hsum_add :
      (∑' n : ℕ, (geomPriorNat {n} • sparseAtomKernelNat n) {0}) +
        ∑' n : ℕ, (4 : ℝ≥0∞)⁻¹ ^ (n + 1) = 1 := by
    rw [← tsum_add]
    have hpt (n : ℕ) :
        (geomPriorNat {n} • sparseAtomKernelNat n) {0} + (4 : ℝ≥0∞)⁻¹ ^ (n + 1) =
          (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
      rw [hterm n, ← ofReal_inv_four_pow,
        ← ENNReal.ofReal_add (mul_nonneg (pow_nonneg (by norm_num) _)
          (sub_nonneg.mpr (inv_two_pow_le_one n))) (pow_nonneg (by norm_num) _),
        ← ofReal_inv_two_pow]
      congr 1
      have hsq : (2 : ℝ)⁻¹ ^ (n + 1) * (2 : ℝ)⁻¹ ^ (n + 1) = (4 : ℝ)⁻¹ ^ (n + 1) := by
        rw [← mul_pow]; norm_num
      linarith
    simp_rw [hpt, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)
  have hgeom4 : ∑' n : ℕ, (4 : ℝ≥0∞)⁻¹ ^ (n + 1) = 3⁻¹ := by
    rw [ENNReal.tsum_geometric_add_one, show (1 - (4 : ℝ≥0∞)⁻¹) = 3 * (4 : ℝ≥0∞)⁻¹ from
      ENNReal.sub_eq_of_eq_add (by simp) (by
        rw [show (3 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (3 + 1) * (4 : ℝ≥0∞)⁻¹ by ring,
          show (3 + 1 : ℝ≥0∞) = 4 by norm_num, ENNReal.mul_inv_cancel (by simp) (by simp)]),
      ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), inv_inv, mul_comm (3⁻¹ : ℝ≥0∞) 4,
      ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  rw [hgeom4] at hsum_add
  refine (ENNReal.eq_sub_of_add_eq (by simp) hsum_add).trans (ENNReal.sub_eq_of_eq_add (by simp) ?_)
  rw [div_eq_mul_inv, show (2 : ℝ≥0∞) * 3⁻¹ + 3⁻¹ = (2 + 1) * 3⁻¹ by ring,
    show (2 + 1 : ℝ≥0∞) = 3 by norm_num, ENNReal.mul_inv_cancel (by simp) (by simp)]

/-- For each `n : ℕ`, `marginalModelMeasure geomPriorNat sparseAtomKernelNat` assigns mass
`(4 : ℝ≥0∞)⁻¹ ^ (n + 1)` to `{n + 1}`. -/
theorem marginalModelMeasure_sparseAtomKernelNat_succ (n : ℕ) :
    marginalModelMeasure geomPriorNat sparseAtomKernelNat {n + 1} = (4 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
  rw [marginalModelMeasure_def, Measure.comp_eq_sum_of_countable,
    Measure.sum_apply _ (measurableSet_singleton (n + 1))]
  refine (tsum_eq_single n fun k hk ↦ ?_).trans ?_
  · rw [smul_apply, smul_eq_mul, sparseAtomKernelNat_apply]
    simp [Measure.dirac_apply' _ (measurableSet_singleton (n + 1)), hk]
  · rw [smul_apply, smul_eq_mul, geomPriorNat_singleton, sparseAtomKernelNat_apply]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton (n + 1)),
      Set.indicator_of_mem (Set.mem_singleton (n + 1)),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Nat.succ_ne_zero n).symm),
      Pi.one_apply, mul_one, mul_zero, zero_add]
    rw [ofReal_inv_two_pow, ← mul_pow,
      show (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ by
        rw [← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]; norm_num]

private lemma marginal_sparse_singleton_ne_zero (x : ℕ) :
    marginalModelMeasure geomPriorNat sparseAtomKernelNat {x} ≠ 0 := by
  cases x with
  | zero => rw [marginalModelMeasure_sparseAtomKernelNat_zero]; simp
  | succ n =>
    rw [marginalModelMeasure_sparseAtomKernelNat_succ]
    exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)

private lemma indicatorConstLp_singleton_pt (k x : ℕ) :
    (indicatorConstLp (μ := marginalModelMeasure geomPriorNat sparseAtomKernelNat) 2
      (measurableSet_singleton k) (measure_ne_top _ _) (1 : ℝ) : ℕ → ℝ) x =
      if x = k then 1 else 0 := by
  have hae := (ae_iff_of_countable.mp (indicatorConstLp_coeFn (p := 2)
    (μ := marginalModelMeasure geomPriorNat sparseAtomKernelNat)
    (hs := measurableSet_singleton k) (hμs := measure_ne_top _ _) (c := (1 : ℝ))))
    x (marginal_sparse_singleton_ne_zero x)
  simpa [Set.indicator, Set.mem_singleton_iff] using hae

/-- Pointwise formula `(1 - 2⁻¹ ^ (n + 1)) * f 0 + 2⁻¹ ^ (n + 1) * f (n + 1)` for
`unbiasedOp geomPriorNat sparseAtomKernelNat f` at `n : ℕ`. -/
theorem coeFn_unbiasedOp_sparseAtomKernelNat
    (f : Lp ℝ 2 (marginalModelMeasure geomPriorNat sparseAtomKernelNat)) (n : ℕ) :
    (unbiasedOp geomPriorNat sparseAtomKernelNat f : ℕ → ℝ) n =
      (1 - (2 : ℝ)⁻¹ ^ (n + 1)) * f 0 + (2 : ℝ)⁻¹ ^ (n + 1) * f (n + 1) := by
  have hae : (unbiasedOp geomPriorNat sparseAtomKernelNat f : ℕ → ℝ) n =
      ∫ x, (f : ℕ → ℝ) x ∂(sparseAtomKernelNat n) :=
    (ae_iff_of_countable.mp (coeFn_unbiasedOp_ae_eq_integral geomPriorNat sparseAtomKernelNat f))
      n (geomPriorNat_singleton_ne_zero n)
  rw [hae, sparseAtomKernelNat_apply,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul,
    smul_eq_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr (inv_two_pow_le_one n)),
    ENNReal.toReal_ofReal (pow_nonneg (by norm_num) _)]

/-- Pointwise shift formula `(bayesOp geomPriorNat sparseAtomKernelNat γ : ℕ → ℝ) (n + 1) = γ n`
for `γ : Lp ℝ 2 geomPriorNat` and `n : ℕ`. -/
theorem coeFn_bayesOp_sparseAtomKernelNat_succ (γ : Lp ℝ 2 geomPriorNat) (n : ℕ) :
    (bayesOp geomPriorNat sparseAtomKernelNat γ : ℕ → ℝ) (n + 1) = γ n := by
  let m := marginalModelMeasure geomPriorNat sparseAtomKernelNat
  let e : Lp ℝ 2 m := indicatorConstLp 2 (measurableSet_singleton (n + 1)) (measure_ne_top m _) 1
  have hlhs : ⟪e, bayesOp geomPriorNat sparseAtomKernelNat γ⟫_ℝ =
      (4 : ℝ)⁻¹ ^ (n + 1) * (bayesOp geomPriorNat sparseAtomKernelNat γ : ℕ → ℝ) (n + 1) := by
    rw [L2.inner_indicatorConstLp_one, integral_singleton, smul_eq_mul, measureReal_def,
      marginalModelMeasure_sparseAtomKernelNat_succ, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
  have hunb_e (k : ℕ) : (unbiasedOp geomPriorNat sparseAtomKernelNat e : ℕ → ℝ) k =
      if k = n then (2 : ℝ)⁻¹ ^ (n + 1) else 0 := by
    rw [coeFn_unbiasedOp_sparseAtomKernelNat, indicatorConstLp_singleton_pt (n + 1) 0,
      indicatorConstLp_singleton_pt (n + 1) (k + 1)]
    by_cases hk : k = n <;> simp [hk]
  have hrhs : ⟪e, bayesOp geomPriorNat sparseAtomKernelNat γ⟫_ℝ =
      (4 : ℝ)⁻¹ ^ (n + 1) * γ n := by
    rw [real_inner_comm, ← inner_unbiasedOp_eq_inner_bayesOp, L2.inner_def,
      integral_countable (L2.integrable_inner (𝕜 := ℝ) γ _)]
    have hterm (k : ℕ) : geomPriorNat.real {k} • inner ℝ (γ k)
        ((unbiasedOp geomPriorNat sparseAtomKernelNat e : ℕ → ℝ) k) =
        if k = n then (4 : ℝ)⁻¹ ^ (n + 1) * γ n else 0 := by
      rw [hunb_e k]
      by_cases hk : k = n
      · simp only [hk, ↓reduceIte, smul_eq_mul, RCLike.inner_apply, conj_trivial,
          measureReal_def, geomPriorNat_singleton, ENNReal.toReal_pow, ENNReal.toReal_inv,
          ENNReal.toReal_ofNat]
        rw [← mul_assoc, ← mul_pow, show (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ = (4 : ℝ)⁻¹ by norm_num]
      · simp [hk]
    simp_rw [hterm, tsum_ite_eq]
  exact mul_left_cancel₀ (by positivity : (4 : ℝ)⁻¹ ^ (n + 1) ≠ 0) (hlhs.symm.trans hrhs)

private lemma summable_marginal_sq
    (f : Lp ℝ 2 (marginalModelMeasure geomPriorNat sparseAtomKernelNat)) :
    Summable fun n : ℕ ↦ (4 : ℝ)⁻¹ ^ (n + 1) * (f (n + 1)) ^ 2 := by
  let m := marginalModelMeasure geomPriorNat sparseAtomKernelNat
  have hsum_dirac : Integrable (fun x : ℕ ↦ (f x) ^ 2)
      (Measure.sum fun x : ℕ ↦ m {x} • Measure.dirac x) := by
    rw [Measure.sum_smul_dirac]; exact (Lp.memLp f).integrable_sq
  refine (hsum_dirac.summable_of_dirac.comp_injective Nat.succ_injective).congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.succ_eq_add_one, m,
    marginalModelMeasure_sparseAtomKernelNat_succ, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, Real.norm_of_nonneg (sq_nonneg _)]

private lemma inv_four_pow_mul_sq (a : ℝ) (n : ℕ) :
    (4 : ℝ)⁻¹ ^ (n + 1) * a ^ 2 = ((2 : ℝ)⁻¹ ^ (n + 1) * a) ^ 2 := by
  have h4 : (4 : ℝ)⁻¹ ^ (n + 1) = ((2 : ℝ)⁻¹ ^ (n + 1)) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h4, ← mul_pow]

private lemma summable_sparse_unbiased_sub
    {f : Lp ℝ 2 (marginalModelMeasure geomPriorNat sparseAtomKernelNat)} {g : ℕ → ℝ}
    (hfg : ∀ n : ℕ, (unbiasedOp geomPriorNat sparseAtomKernelNat f : ℕ → ℝ) n = g n) :
    Summable fun n : ℕ ↦ (g n - (1 - (2 : ℝ)⁻¹ ^ (n + 1)) * f 0) ^ 2 := by
  refine (summable_marginal_sq f).congr fun n ↦ ?_
  have hpt : (2 : ℝ)⁻¹ ^ (n + 1) * f (n + 1) = g n - (1 - (2 : ℝ)⁻¹ ^ (n + 1)) * f 0 := by
    linarith [hfg n, coeFn_unbiasedOp_sparseAtomKernelNat f n]
  rw [inv_four_pow_mul_sq, hpt]

private lemma lp_zero_prior (n : ℕ) : (0 : Lp ℝ 2 geomPriorNat) n = 0 :=
  (ae_iff_of_countable.mp (Lp.coeFn_zero ℝ 2 geomPriorNat)) n (geomPriorNat_singleton_ne_zero n)

private lemma lp_zero_marginal (x : ℕ) :
    (0 : Lp ℝ 2 (marginalModelMeasure geomPriorNat sparseAtomKernelNat)) x = 0 :=
  (ae_iff_of_countable.mp (Lp.coeFn_zero ℝ 2
    (marginalModelMeasure geomPriorNat sparseAtomKernelNat))) x
    (marginal_sparse_singleton_ne_zero x)

private lemma tendsto_inv_two_pow_succ :
    Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_iff.mpr (by norm_num)).comp (tendsto_add_atTop_nat 1)

/-- Injectivity of `bayesOp geomPriorNat sparseAtomKernelNat`. -/
theorem ker_bayesOp_sparseAtomKernelNat_eq_bot :
    (bayesOp geomPriorNat sparseAtomKernelNat).ker = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro γ hγ
  change bayesOp geomPriorNat sparseAtomKernelNat γ = 0 at hγ
  rw [Lp.ext_iff]
  refine ae_iff_of_countable.mpr fun n _ ↦ ?_
  have h0 : (bayesOp geomPriorNat sparseAtomKernelNat γ : ℕ → ℝ) (n + 1) =
      (0 : Lp ℝ 2 (marginalModelMeasure geomPriorNat sparseAtomKernelNat)) (n + 1) := by rw [hγ]
  rw [coeFn_bayesOp_sparseAtomKernelNat_succ, lp_zero_marginal] at h0
  exact h0.trans (lp_zero_prior n).symm

/-- Density of `(unbiasedOp geomPriorNat sparseAtomKernelNat).range` in `Lp ℝ 2 geomPriorNat`.
-/
theorem topologicalClosure_range_unbiasedOp_sparseAtomKernelNat :
    (unbiasedOp geomPriorNat sparseAtomKernelNat).range.topologicalClosure = ⊤ :=
  (topologicalClosure_range_unbiasedOp_eq_top_iff geomPriorNat sparseAtomKernelNat).mpr
    ker_bayesOp_sparseAtomKernelNat_eq_bot

/-- Injectivity of `unbiasedOp geomPriorNat sparseAtomKernelNat`. -/
theorem ker_unbiasedOp_sparseAtomKernelNat_eq_bot :
    (unbiasedOp geomPriorNat sparseAtomKernelNat).ker = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  change unbiasedOp geomPriorNat sparseAtomKernelNat f = 0 at hf
  have hhz (n : ℕ) : (unbiasedOp geomPriorNat sparseAtomKernelNat f : ℕ → ℝ) n = 0 := by simp [hf]
  have hlim_zero :
      Tendsto (fun n : ℕ ↦ (0 - (1 - (2 : ℝ)⁻¹ ^ (n + 1)) * f 0) ^ 2) atTop (𝓝 0) :=
    (summable_sparse_unbiased_sub hhz).tendsto_atTop_zero
  have hlim_f0 :
      Tendsto (fun n : ℕ ↦ (0 - (1 - (2 : ℝ)⁻¹ ^ (n + 1)) * f 0) ^ 2) atTop (𝓝 ((f 0) ^ 2)) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_two_pow_succ).mul_const (f 0)
    simpa using ((tendsto_const_nhds (x := (0 : ℝ))).sub h1).pow 2
  have hf0 : f 0 = 0 := sq_eq_zero_iff.mp (tendsto_nhds_unique hlim_f0 hlim_zero)
  rw [Lp.ext_iff]
  refine ae_iff_of_countable.mpr fun x _ ↦ ?_
  cases x with
  | zero => exact hf0.trans (lp_zero_marginal 0).symm
  | succ n =>
    have hmul := hhz n
    rw [coeFn_unbiasedOp_sparseAtomKernelNat, hf0, mul_zero, zero_add] at hmul
    exact ((mul_eq_zero.mp hmul).resolve_left (by positivity)).trans
      (lp_zero_marginal (n + 1)).symm

/-- Density of `(bayesOp geomPriorNat sparseAtomKernelNat).range` in
`Lp ℝ 2 (marginalModelMeasure geomPriorNat sparseAtomKernelNat)`. -/
theorem topologicalClosure_range_bayesOp_sparseAtomKernelNat :
    (bayesOp geomPriorNat sparseAtomKernelNat).range.topologicalClosure = ⊤ :=
  (topologicalClosure_range_bayesOp_eq_top_iff geomPriorNat sparseAtomKernelNat).mpr
    ker_unbiasedOp_sparseAtomKernelNat_eq_bot

/-- The bounded estimand `γ_*(n) = (-1)^n` lies in `Lp ℝ 2 geomPriorNat` but not in
`(unbiasedOp geomPriorNat sparseAtomKernelNat).range`. -/
theorem exists_not_mem_range_unbiasedOp_sparseAtomKernelNat :
    ∃ γ : Lp ℝ 2 geomPriorNat, γ ∉ (unbiasedOp geomPriorNat sparseAtomKernelNat).range := by
  let g : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n
  have hg_mem : MemLp g 2 geomPriorNat :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun n ↦ by simp [g])
  let γ : Lp ℝ 2 geomPriorNat := hg_mem.toLp g
  refine ⟨γ, fun hmem ↦ ?_⟩
  rcases hmem with ⟨f, hf⟩
  change unbiasedOp geomPriorNat sparseAtomKernelNat f = γ at hf
  have hfg (n : ℕ) : (unbiasedOp geomPriorNat sparseAtomKernelNat f : ℕ → ℝ) n = (-1 : ℝ) ^ n := by
    have hγn : (γ : ℕ → ℝ) n = (-1 : ℝ) ^ n :=
      (ae_iff_of_countable.mp hg_mem.coeFn_toLp) n (geomPriorNat_singleton_ne_zero n)
    rw [hf, hγn]
  have hlim_zero :
      Tendsto (fun n : ℕ ↦ ((-1 : ℝ) ^ n - (1 - (2 : ℝ)⁻¹ ^ (n + 1)) * f 0) ^ 2) atTop (𝓝 0) :=
    (summable_sparse_unbiased_sub hfg).tendsto_atTop_zero
  have heven_sub : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have hodd_sub : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have heven_lim :
      Tendsto (fun k : ℕ ↦ ((-1 : ℝ) ^ (2 * k) - (1 - (2 : ℝ)⁻¹ ^ (2 * k + 1)) * f 0) ^ 2)
        atTop (𝓝 ((1 - f 0) ^ 2)) := by
    simp_rw [show ∀ k : ℕ, (-1 : ℝ) ^ (2 * k) = 1 from fun k ↦ by simp [pow_mul]]
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_two_pow_succ.comp heven_sub)).mul_const (f 0)
    simpa only [sub_zero, one_mul, Function.comp_apply] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).pow 2
  have hodd_lim :
      Tendsto (fun k : ℕ ↦ ((-1 : ℝ) ^ (2 * k + 1) - (1 - (2 : ℝ)⁻¹ ^ (2 * k + 1 + 1)) * f 0) ^ 2)
        atTop (𝓝 ((-1 - f 0) ^ 2)) := by
    simp_rw [show ∀ k : ℕ, (-1 : ℝ) ^ (2 * k + 1) = -1 from fun k ↦ by simp [pow_add, pow_mul]]
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_two_pow_succ.comp hodd_sub)).mul_const (f 0)
    simpa only [sub_zero, one_mul, Function.comp_apply] using
      ((tendsto_const_nhds (x := (-1 : ℝ))).sub h1).pow 2
  have hf0_pos : f 0 = 1 := by
    linarith [sq_eq_zero_iff.mp (tendsto_nhds_unique heven_lim (hlim_zero.comp heven_sub))]
  have hf0_neg : f 0 = -1 := by
    linarith [sq_eq_zero_iff.mp (tendsto_nhds_unique hodd_lim (hlim_zero.comp hodd_sub))]
  linarith

/-- The indicator `1_{0}` lies in `Lp ℝ 2 (marginalModelMeasure geomPriorNat sparseAtomKernelNat)`
but not in `(bayesOp geomPriorNat sparseAtomKernelNat).range`. -/
theorem exists_not_mem_range_bayesOp_sparseAtomKernelNat :
    ∃ δ : Lp ℝ 2 (marginalModelMeasure geomPriorNat sparseAtomKernelNat),
      δ ∉ (bayesOp geomPriorNat sparseAtomKernelNat).range := by
  let m := marginalModelMeasure geomPriorNat sparseAtomKernelNat
  let δ : Lp ℝ 2 m := indicatorConstLp 2 (measurableSet_singleton (0 : ℕ)) (measure_ne_top m _) 1
  refine ⟨δ, fun hmem ↦ ?_⟩
  rcases hmem with ⟨γ, hγ⟩
  change bayesOp geomPriorNat sparseAtomKernelNat γ = δ at hγ
  have hγ_zero : γ = 0 := by
    rw [Lp.ext_iff]
    refine ae_iff_of_countable.mpr fun n _ ↦ ?_
    have heq : (bayesOp geomPriorNat sparseAtomKernelNat γ : ℕ → ℝ) (n + 1) = δ (n + 1) := by
      rw [hγ]
    rw [coeFn_bayesOp_sparseAtomKernelNat_succ, indicatorConstLp_singleton_pt 0 (n + 1)] at heq
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at heq
    exact heq.trans (lp_zero_prior n).symm
  have hδ_zero : δ = 0 := by rw [← hγ, hγ_zero, map_zero]
  have h0_eq : (δ : ℕ → ℝ) 0 = (0 : Lp ℝ 2 m) 0 := by rw [hδ_zero]
  rw [indicatorConstLp_singleton_pt 0 0, lp_zero_marginal 0] at h0_eq
  norm_num at h0_eq

end CountableCounterexample

end PaperLib.ProbabilityTheory
