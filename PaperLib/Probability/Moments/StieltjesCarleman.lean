module

public import PaperLib.Probability.Moments.CarlemanWeakConvergence
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.Probability.Distributions.LogNormal.MomentIndeterminacy

/-!
# Stieltjes Moment Determinacy, Polynomial $L^2$-Density, and Carleman Log-Linear Criteria

This module develops half-line (Stieltjes) moment determinacy and $L^2$ polynomial density criteria
for Borel measures on $\mathbb{R}$, together with the $n \log n$ Carleman growth test:

1. **Stieltjes moment determinacy**: `ProbabilityTheory.IsStieltjesMomentDeterminate` for Borel
   probability measures concentrated on $[0, \infty)$, with the symmetrization bridge reducing
   Stieltjes Carleman determinacy (`ProbabilityTheory.isStieltjesMomentDeterminate_of_carleman`) to
   the Hamburger case.
2. **Polynomial $L^2$-density**: `ProbabilityTheory.dense_polynomial_Lp_two_of_carleman` for real
   Carleman measures via the Denjoy–Carleman quasi-analyticity theorem and Hahn–Banach separation,
   its half-line Stieltjes–Carleman specialization
   (`ProbabilityTheory.dense_polynomial_Lp_two_of_stieltjes_carleman`), and complexification
   (`ProbabilityTheory.dense_polynomial_Lp_two_complex_of_real`).
3. **Log-linear Carleman divergence**: `ProbabilityTheory.not_summable_inv_mul_log`,
   `ProbabilityTheory.satisfiesCarlemanSeries_of_le_mul_log_pow`, and
   `ProbabilityTheory.satisfiesCarlemanSeries_even_of_le_mul_log_pow` showing that moment bounds
   $m_n \le D c^n (n \log n)^n$ imply both the Stieltjes and Hamburger Carleman conditions.
4. **Witnesses**: `ProbabilityTheory.isStieltjesMomentDeterminate_dirac_zero` and
   `ProbabilityTheory.exists_not_isStieltjesMomentDeterminate` (via Heyde's log-normal family).

## Main declarations

- `ProbabilityTheory.IsStieltjesMomentDeterminate`,
  `ProbabilityTheory.isStieltjesMomentDeterminate_def`,
  `ProbabilityTheory.isStieltjesMomentDeterminate_iff`,
  `ProbabilityTheory.IsStieltjesMomentDeterminate.measure_Iio_zero`,
  `ProbabilityTheory.IsStieltjesMomentDeterminate.integrable_pow`,
  `ProbabilityTheory.IsStieltjesMomentDeterminate.eq_of_forall_integral_pow_eq`,
  `ProbabilityTheory.IsMomentDeterminate.isStieltjesMomentDeterminate`,
  `ProbabilityTheory.isStieltjesMomentDeterminate_iff_isMomentDeterminateOn_Ici`.
- `ProbabilityTheory.isStieltjesMomentDeterminate_of_carleman`,
  `ProbabilityTheory.isStieltjesMomentDeterminate_of_not_summable_rpow`,
  `ProbabilityTheory.tendsto_of_tendsto_integral_pow_of_isStieltjesMomentDeterminate`,
  `ProbabilityTheory.exists_tendsto_of_tendsto_integral_pow_of_stieltjesCarleman`.
- `ProbabilityTheory.dense_polynomial_Lp_two_of_carleman`,
  `ProbabilityTheory.dense_polynomial_Lp_two_of_stieltjes_carleman`,
  `ProbabilityTheory.dense_polynomial_Lp_two_complex_of_real`.
- `ProbabilityTheory.not_summable_inv_mul_log`,
  `ProbabilityTheory.satisfiesCarlemanSeries_of_le_mul_log_pow`,
  `ProbabilityTheory.satisfiesCarlemanSeries_even_of_le_mul_log_pow`.
- `ProbabilityTheory.isStieltjesMomentDeterminate_dirac_zero`,
  `ProbabilityTheory.exists_integrable_pow_not_isStieltjesMomentDeterminate`,
  `ProbabilityTheory.exists_not_isStieltjesMomentDeterminate`.

## References

* J. A. Shohat and J. D. Tamarkin, *The Problem of Moments*, AMS (1943).
* B. Simon, *The Classical Moment Problem as a Self-Adjoint Finite Difference Operator*,
  Adv. Math. 137 (1998), 82–203.
* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer (2017).
* Gwo Dong Lin, Jordan M. Stoyanov, *New Sufficient Conditions for Moment-determinacy via
  Probability Density Tails*, arXiv:2507.05615 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Section 1: Stieltjes Moment Determinacy and Symmetrization -/

section StieltjesDeterminacy

/-- A Borel probability measure $\mu$ on $\mathbb{R}$ is *Stieltjes moment-determinate* if
$\mu((-\infty, 0)) = 0$, all polynomial moments of $\mu$ are finite, and $\mu$ is the unique Borel
probability measure concentrated on $[0, \infty)$ with those moments. -/
@[expose] def IsStieltjesMomentDeterminate (μ : ProbabilityMeasure ℝ) : Prop :=
  (μ : Measure ℝ) (Iio 0) = 0 ∧
    (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ)) ∧
    ∀ ν : ProbabilityMeasure ℝ, (ν : Measure ℝ) (Iio 0) = 0 →
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) ∧
        ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) = ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)) →
      ν = μ

/-- Definitional unfolding of `ProbabilityTheory.IsStieltjesMomentDeterminate`. -/
lemma isStieltjesMomentDeterminate_def (μ : ProbabilityMeasure ℝ) :
    IsStieltjesMomentDeterminate μ =
      ((μ : Measure ℝ) (Iio 0) = 0 ∧
        (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ)) ∧
        ∀ ν : ProbabilityMeasure ℝ, (ν : Measure ℝ) (Iio 0) = 0 →
          (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) ∧
            ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) = ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)) →
          ν = μ) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsStieltjesMomentDeterminate`. -/
@[simp, grind =]
theorem isStieltjesMomentDeterminate_iff {μ : ProbabilityMeasure ℝ} :
    IsStieltjesMomentDeterminate μ ↔
      (μ : Measure ℝ) (Iio 0) = 0 ∧
        (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ)) ∧
        ∀ ν : ProbabilityMeasure ℝ, (ν : Measure ℝ) (Iio 0) = 0 →
          (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) ∧
            ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) = ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)) →
          ν = μ :=
  Iff.rfl

/-- A Stieltjes moment-determinate probability measure assigns zero measure to $(-\infty, 0)$. -/
theorem IsStieltjesMomentDeterminate.measure_Iio_zero {μ : ProbabilityMeasure ℝ}
    (hμ : IsStieltjesMomentDeterminate μ) : (μ : Measure ℝ) (Iio 0) = 0 :=
  hμ.1

/-- Every polynomial monomial is integrable under a Stieltjes moment-determinate measure. -/
theorem IsStieltjesMomentDeterminate.integrable_pow {μ : ProbabilityMeasure ℝ}
    (hμ : IsStieltjesMomentDeterminate μ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ) :=
  hμ.2.1 k

/-- Two probability measures on $[0, \infty)$ with all moments matching a Stieltjes
moment-determinate law coincide. -/
theorem IsStieltjesMomentDeterminate.eq_of_forall_integral_pow_eq {μ ν : ProbabilityMeasure ℝ}
    (hμ : IsStieltjesMomentDeterminate μ) (hν0 : (ν : Measure ℝ) (Iio 0) = 0)
    (hν : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) ∧
      ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) = ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)) :
    ν = μ :=
  hμ.2.2 ν hν0 hν

/-- A Hamburger moment-determinate probability measure concentrated on $[0, \infty)$ is also
Stieltjes moment-determinate. -/
theorem IsMomentDeterminate.isStieltjesMomentDeterminate {μ : ProbabilityMeasure ℝ}
    (hμ : IsMomentDeterminate μ) (hμ0 : (μ : Measure ℝ) (Iio 0) = 0) :
    IsStieltjesMomentDeterminate μ :=
  ⟨hμ0, hμ.1, fun _ _ hν ↦ hμ.eq_of_forall_integral_pow_eq hν⟩

/-- Stieltjes moment determinacy is equivalent to moment determinacy on `Set.Ici 0`. -/
theorem isStieltjesMomentDeterminate_iff_isMomentDeterminateOn_Ici
    {μ : ProbabilityMeasure ℝ} :
    IsStieltjesMomentDeterminate μ ↔ IsMomentDeterminateOn (Set.Ici (0 : ℝ)) μ := by
  simp [IsStieltjesMomentDeterminate, IsMomentDeterminateOn]

private noncomputable def symmSqrtMeasure (ρ : Measure ℝ) : Measure ℝ :=
  ((1 / 2 : ℝ≥0∞) • ρ.map Real.sqrt) +
    ((1 / 2 : ℝ≥0∞) • ρ.map fun x ↦ -Real.sqrt x)

private lemma measurable_neg_sqrt : Measurable (fun x : ℝ ↦ -Real.sqrt x) :=
  Real.continuous_sqrt.neg.measurable

private lemma isFiniteMeasure_symmSqrtMeasure (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    IsFiniteMeasure (symmSqrtMeasure ρ) := by
  dsimp only [symmSqrtMeasure]
  have h1 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • ρ.map Real.sqrt) :=
    ⟨by
      rw [smul_apply, smul_eq_mul,
        Measure.map_apply Real.continuous_sqrt.measurable MeasurableSet.univ, Set.preimage_univ]
      exact ENNReal.mul_lt_top (by simp) (measure_lt_top ρ Set.univ)⟩
  have h2 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • ρ.map fun x ↦ -Real.sqrt x) :=
    ⟨by
      rw [smul_apply, smul_eq_mul,
        Measure.map_apply measurable_neg_sqrt MeasurableSet.univ, Set.preimage_univ]
      exact ENNReal.mul_lt_top (by simp) (measure_lt_top ρ Set.univ)⟩
  infer_instance

private lemma symmSqrtMeasure_univ (ρ : Measure ℝ) :
    symmSqrtMeasure ρ Set.univ = ρ Set.univ := by
  dsimp only [symmSqrtMeasure]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.map_apply Real.continuous_sqrt.measurable MeasurableSet.univ,
    Measure.map_apply measurable_neg_sqrt MeasurableSet.univ,
    Set.preimage_univ, ← add_mul, ENNReal.add_halves, one_mul]

private lemma symmSqrtMeasure_map_neg (ρ : Measure ℝ) :
    (symmSqrtMeasure ρ).map Neg.neg = symmSqrtMeasure ρ := by
  dsimp only [symmSqrtMeasure]
  rw [Measure.map_add _ _ measurable_neg,
    Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_map measurable_neg Real.continuous_sqrt.measurable,
    Measure.map_map measurable_neg measurable_neg_sqrt]
  have h1 : Neg.neg ∘ (fun x : ℝ ↦ -Real.sqrt x) = Real.sqrt := by
    ext x; simp
  rw [h1, add_comm]
  rfl

private lemma symmSqrtMeasure_map_sq {ρ : Measure ℝ} (hρ0 : ρ (Iio 0) = 0) :
    (symmSqrtMeasure ρ).map (fun y : ℝ ↦ y ^ 2) = ρ := by
  have hae : ∀ᵐ x ∂ρ, 0 ≤ x := by
    rw [ae_iff]; simpa [not_le, ← Iio_def] using hρ0
  have hsq1 : ((fun y : ℝ ↦ y ^ 2) ∘ Real.sqrt) =ᵐ[ρ] id :=
    hae.mono fun x hx ↦ Real.sq_sqrt hx
  have hsq2 : ((fun y : ℝ ↦ y ^ 2) ∘ fun x : ℝ ↦ -Real.sqrt x) =ᵐ[ρ] id :=
    hae.mono fun x hx ↦ by simp [Real.sq_sqrt hx]
  dsimp only [symmSqrtMeasure]
  rw [Measure.map_add _ _ (continuous_pow 2).measurable,
    Measure.map_smul _ (continuous_pow 2).measurable.aemeasurable,
    Measure.map_smul _ (continuous_pow 2).measurable.aemeasurable,
    Measure.map_map (continuous_pow 2).measurable Real.continuous_sqrt.measurable,
    Measure.map_map (continuous_pow 2).measurable measurable_neg_sqrt,
    Measure.map_congr hsq1, Measure.map_congr hsq2, Measure.map_id, ← add_smul,
    ENNReal.add_halves, one_smul]

private lemma integrable_comp_sq_symmSqrtMeasure {ρ : Measure ℝ}
    (hρ0 : ρ (Iio 0) = 0) {f : ℝ → ℝ} (hf : Integrable f ρ) :
    Integrable (fun y : ℝ ↦ f (y ^ 2)) (symmSqrtMeasure ρ) ∧
      ∫ y : ℝ, f (y ^ 2) ∂(symmSqrtMeasure ρ) = ∫ x : ℝ, f x ∂ρ := by
  have hmap : (symmSqrtMeasure ρ).map (fun y : ℝ ↦ y ^ 2) = ρ := symmSqrtMeasure_map_sq hρ0
  have haesm : AEStronglyMeasurable f ((symmSqrtMeasure ρ).map fun y : ℝ ↦ y ^ 2) :=
    hmap.symm ▸ hf.aestronglyMeasurable
  have hint : Integrable (fun y : ℝ ↦ f (y ^ 2)) (symmSqrtMeasure ρ) :=
    (integrable_map_measure haesm (continuous_pow 2).aemeasurable).mp (hmap.symm ▸ hf)
  refine ⟨hint, ?_⟩
  rw [← integral_map (continuous_pow 2).aemeasurable haesm, hmap]

private lemma symmSqrtMeasure_moments {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ0 : ρ (Iio 0) = 0) (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) :
    (∀ k : ℕ, Integrable (fun y : ℝ ↦ y ^ k) (symmSqrtMeasure ρ)) ∧
      (∀ n : ℕ, ∫ y : ℝ, y ^ (2 * n) ∂(symmSqrtMeasure ρ) = ∫ x : ℝ, x ^ n ∂ρ) ∧
      (∀ n : ℕ, ∫ y : ℝ, y ^ (2 * n + 1) ∂(symmSqrtMeasure ρ) = 0) := by
  have : IsFiniteMeasure (symmSqrtMeasure ρ) := isFiniteMeasure_symmSqrtMeasure ρ
  have heven : ∀ n : ℕ, Integrable (fun y : ℝ ↦ y ^ (2 * n)) (symmSqrtMeasure ρ) ∧
      ∫ y : ℝ, y ^ (2 * n) ∂(symmSqrtMeasure ρ) = ∫ x : ℝ, x ^ n ∂ρ := fun n ↦ by
    simpa [pow_mul] using integrable_comp_sq_symmSqrtMeasure hρ0 (hmom n)
  have hall : ∀ k : ℕ, Integrable (fun y : ℝ ↦ y ^ k) (symmSqrtMeasure ρ) := fun k ↦ by
    refine ((integrable_const (1 : ℝ)).add (heven k).1).mono'
      (continuous_pow k).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    change |y| ^ k ≤ 1 + y ^ (2 * k)
    have hy2k_nn : 0 ≤ y ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg y) k
    rcases le_or_gt |y| 1 with hy | hy
    · linarith [pow_le_one₀ (abs_nonneg y) hy (n := k)]
    · have hle : |y| ^ k ≤ |y| ^ (2 * k) := pow_le_pow_right₀ hy.le (by omega)
      rw [(even_two_mul k).pow_abs y] at hle
      linarith
  refine ⟨hall, fun n ↦ (heven n).2, fun n ↦ ?_⟩
  have hneg : ∫ y : ℝ, y ^ (2 * n + 1) ∂(symmSqrtMeasure ρ) =
      ∫ y : ℝ, (-y) ^ (2 * n + 1) ∂(symmSqrtMeasure ρ) := by
    calc ∫ y : ℝ, y ^ (2 * n + 1) ∂(symmSqrtMeasure ρ)
      _ = ∫ y : ℝ, y ^ (2 * n + 1) ∂((symmSqrtMeasure ρ).map Neg.neg) := by
          rw [symmSqrtMeasure_map_neg]
      _ = ∫ y : ℝ, (-y) ^ (2 * n + 1) ∂(symmSqrtMeasure ρ) :=
          integral_map measurable_neg.aemeasurable (continuous_pow _).aestronglyMeasurable
  have hneg2 : ∫ y : ℝ, (-y) ^ (2 * n + 1) ∂(symmSqrtMeasure ρ) =
      -∫ y : ℝ, y ^ (2 * n + 1) ∂(symmSqrtMeasure ρ) := by
    rw [← integral_neg]
    congr 1; ext y; simp [pow_succ]
  linarith

/-- **Carleman sufficiency for Stieltjes moment determinacy**: if $\mu$ is a Borel probability
measure on $[0, \infty)$ with all moments finite and $n \mapsto \sqrt{\int x^n\,d\mu}$ satisfies
Carleman's divergence condition, then $\mu$ is Stieltjes moment-determinate. -/
theorem isStieltjesMomentDeterminate_of_carleman {μ : ProbabilityMeasure ℝ}
    (hμ0 : (μ : Measure ℝ) (Iio 0) = 0)
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ))
    (hcarl : SatisfiesCarlemanSeries
      (fun n : ℕ ↦ Real.sqrt (∫ x : ℝ, x ^ n ∂(μ : Measure ℝ)))) :
    IsStieltjesMomentDeterminate μ := by
  refine ⟨hμ0, hint, fun ν hν0 hν ↦ ?_⟩
  let muSymm : ProbabilityMeasure ℝ :=
    ⟨symmSqrtMeasure (μ : Measure ℝ),
      ⟨by rw [symmSqrtMeasure_univ, measure_univ]⟩⟩
  let nuSymm : ProbabilityMeasure ℝ :=
    ⟨symmSqrtMeasure (ν : Measure ℝ),
      ⟨by rw [symmSqrtMeasure_univ, measure_univ]⟩⟩
  have hmu_coe : (muSymm : Measure ℝ) = symmSqrtMeasure (μ : Measure ℝ) := rfl
  have hnu_coe : (nuSymm : Measure ℝ) = symmSqrtMeasure (ν : Measure ℝ) := rfl
  obtain ⟨hmu_int, hmu_even, hmu_odd⟩ := symmSqrtMeasure_moments hμ0 hint
  obtain ⟨hnu_int, hnu_even, hnu_odd⟩ := symmSqrtMeasure_moments hν0 fun k ↦ (hν k).1
  have hdet : IsMomentDeterminate muSymm := by
    refine isMomentDeterminate_of_carleman hmu_int ?_
    have heq_carl : (fun n : ℕ ↦ Real.sqrt (∫ y : ℝ, y ^ (2 * n) ∂(muSymm : Measure ℝ))) =
        fun n : ℕ ↦ Real.sqrt (∫ x : ℝ, x ^ n ∂(μ : Measure ℝ)) := by
      ext n; rw [hmu_coe, hmu_even n]
    rwa [heq_carl]
  have hmatch : ∀ k : ℕ, Integrable (fun y : ℝ ↦ y ^ k) (nuSymm : Measure ℝ) ∧
      ∫ y : ℝ, y ^ k ∂(nuSymm : Measure ℝ) = ∫ y : ℝ, y ^ k ∂(muSymm : Measure ℝ) := fun k ↦ by
    refine ⟨hnu_int k, ?_⟩
    rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
    · rw [hnu_coe, hmu_coe, hnu_even n, hmu_even n, (hν n).2]
    · rw [hnu_coe, hmu_coe, hnu_odd n, hmu_odd n]
  have heq : nuSymm = muSymm := hdet.eq_of_forall_integral_pow_eq hmatch
  apply ProbabilityMeasure.toMeasure_injective
  have hmeas_eq : (nuSymm : Measure ℝ) = (muSymm : Measure ℝ) := congrArg Subtype.val heq
  calc (ν : Measure ℝ) = (symmSqrtMeasure (ν : Measure ℝ)).map (fun y : ℝ ↦ y ^ 2) :=
        (symmSqrtMeasure_map_sq hν0).symm
    _ = (symmSqrtMeasure (μ : Measure ℝ)).map (fun y : ℝ ↦ y ^ 2) := by
        rw [← hnu_coe, ← hmu_coe, hmeas_eq]
    _ = (μ : Measure ℝ) := symmSqrtMeasure_map_sq hμ0

/-- **Stieltjes Carleman determinacy via divergent $m_k^{-1/(2k)}$ series**: if $\mu$ is a Borel
probability measure on $[0, \infty)$ with all polynomial moments integrable and
$\sum_{k=1}^\infty (\int x^k\,d\mu)^{-1/(2k)} = \infty$, then $\mu$ is Stieltjes
moment-determinate. -/
theorem isStieltjesMomentDeterminate_of_not_summable_rpow {μ : ProbabilityMeasure ℝ}
    (hμ0 : (μ : Measure ℝ) (Iio 0) = 0)
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ))
    (hdiv : ¬ Summable (fun k : ℕ ↦
      (∫ x : ℝ, x ^ (k + 1) ∂(μ : Measure ℝ)) ^ (-(1 : ℝ) / (2 * ((k : ℝ) + 1))))) :
    IsStieltjesMomentDeterminate μ := by
  refine isStieltjesMomentDeterminate_of_carleman hμ0 hint (Or.inr ?_)
  have hae : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x := by
    rw [ae_iff]; simpa [not_le, ← Iio_def] using hμ0
  have hterm : (fun k : ℕ ↦
      (Real.sqrt (∫ x : ℝ, x ^ (k + 1) ∂(μ : Measure ℝ))) ^ (-(1 : ℝ) / ((k : ℝ) + 1))) =
      fun k : ℕ ↦
        (∫ x : ℝ, x ^ (k + 1) ∂(μ : Measure ℝ)) ^ (-(1 : ℝ) / (2 * ((k : ℝ) + 1))) := by
    ext k
    have hnn : 0 ≤ ∫ x : ℝ, x ^ (k + 1) ∂(μ : Measure ℝ) :=
      integral_nonneg_of_ae (hae.mono fun x hx ↦ pow_nonneg hx (k + 1))
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnn]
    congr 1
    field_simp
  rwa [hterm]

/-- **Stieltjes Method of Moments**: if $\mu$ is Stieltjes moment-determinate and probability
measures $\mu_i$ eventually supported on $[0, \infty)$ have all polynomial moments eventually
integrable and converging to those of $\mu$ along a filter $l$, then $\mu_i \to \mu$ weakly along
$l$. -/
theorem tendsto_of_tendsto_integral_pow_of_isStieltjesMomentDeterminate
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμs_supp : ∀ᶠ i in l, (μs i : Measure ℝ) (Iio 0) = 0)
    (hdet : IsStieltjesMomentDeterminate μ)
    (hμs_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (hmom : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x : ℝ, x ^ k ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)))) :
    Tendsto μs l (𝓝 μ) :=
  tendsto_of_tendsto_integral_pow_of_isMomentDeterminateOn isClosed_Ici
    (by simpa only [compl_Ici] using hμs_supp)
    (isStieltjesMomentDeterminate_iff_isMomentDeterminateOn_Ici.mp hdet) hμs_int hmom

/-- **Existence, Stieltjes Carleman determinacy, and weak convergence from converging nonnegative
moments**: if probability measures $\mu_i$ eventually supported on $[0, \infty)$ have moments
converging along a nontrivial filter $l$ to $m(k)$ satisfying Stieltjes' Carleman condition, then
there exists a Stieltjes moment-determinate probability measure $\mu$ realizing $m$ with
$\mu_i \to \mu$ weakly. -/
theorem exists_tendsto_of_tendsto_integral_pow_of_stieltjesCarleman
    {ι : Type*} {l : Filter ι} [NeBot l]
    {μs : ι → ProbabilityMeasure ℝ} {m : ℕ → ℝ}
    (hμs_supp : ∀ᶠ i in l, (μs i : Measure ℝ) (Iio 0) = 0)
    (hμs_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (hμs_lim : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x : ℝ, x ^ k ∂(μs i : Measure ℝ)) l (𝓝 (m k)))
    (hcarl : SatisfiesCarlemanSeries (fun k : ℕ ↦ Real.sqrt (m k))) :
    ∃ μ : ProbabilityMeasure ℝ,
      IsStieltjesMomentDeterminate μ ∧
      (∀ k : ℕ, ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ) = m k) ∧
      Tendsto μs l (𝓝 μ) := by
  obtain ⟨μ, hμ_supp, hμ_mom⟩ := exists_integral_pow_eq_of_tendsto_integral_pow isClosed_Ici
    (by simpa only [compl_Ici] using hμs_supp) hμs_int hμs_lim
  have hμ_Iio : (μ : Measure ℝ) (Iio 0) = 0 := by simpa only [compl_Ici] using hμ_supp
  have hdet : IsStieltjesMomentDeterminate μ :=
    isStieltjesMomentDeterminate_of_carleman hμ_Iio (fun k ↦ (hμ_mom k).1)
      (by simpa only [fun k ↦ (hμ_mom k).2] using hcarl)
  refine ⟨μ, hdet, fun k ↦ (hμ_mom k).2,
    tendsto_of_tendsto_integral_pow_of_isStieltjesMomentDeterminate hμs_supp hdet hμs_int
      (fun k ↦ by simpa only [(hμ_mom k).2] using hμs_lim k)⟩

end StieltjesDeterminacy

/-! ### Section 2: Polynomial $L^2$-Density Under Carleman's Condition -/

section PolynomialLp2Density

private lemma memLp_poly {ρ : Measure ℝ}
    (hmom : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ρ) (P : Polynomial ℝ) :
    MemLp (fun x : ℝ ↦ P.eval x) 2 ρ := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => exact (ihp.add ihq).ae_eq (Eventually.of_forall fun x ↦ by simp)
  | monomial n a =>
    exact (((memLp_two_iff_integrable_sq (continuous_pow n).aestronglyMeasurable).mpr
      ((hmom (2 * n)).congr (Eventually.of_forall fun x ↦ by
        dsimp only; rw [← pow_mul, mul_comm]))).const_smul a).ae_eq
      (Eventually.of_forall fun x ↦ by simp [Polynomial.eval_monomial])

private lemma trigInt_hasDerivAt {ν : Measure ℝ} {w : ℝ → ℝ} (hw_meas : AEStronglyMeasurable w ν)
    (hw : ∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n * |w x|) ν) (θ : ℝ) (n : ℕ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x : ℝ, x ^ n * Real.cos (t * x + θ) * w x ∂ν)
      (∫ x : ℝ, x ^ (n + 1) * Real.cos (t₀ * x + (θ + Real.pi / 2)) * w x ∂ν) t₀ := by
  let F : ℝ → ℝ → ℝ := fun t x ↦ x ^ n * Real.cos (t * x + θ) * w x
  let F' : ℝ → ℝ → ℝ := fun t x ↦ x ^ (n + 1) * Real.cos (t * x + (θ + Real.pi / 2)) * w x
  have hcos : ∀ t c : ℝ, Continuous fun x : ℝ ↦ Real.cos (t * x + c) := fun t c ↦
    Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)
  have hmeas_F : ∀ t, AEStronglyMeasurable (F t) ν := fun t ↦
    ((continuous_pow n).mul (hcos t θ)).aestronglyMeasurable.mul hw_meas
  have hbd : ∀ (m : ℕ) (t c x : ℝ),
      ‖x ^ m * Real.cos (t * x + c) * w x‖ ≤ |x| ^ m * |w x| := fun m t c x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    calc |x| ^ m * |Real.cos (t * x + c)| * |w x| ≤ |x| ^ m * 1 * |w x| := by
          gcongr; exact Real.abs_cos_le_one _
      _ = |x| ^ m * |w x| := by ring
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall hmeas_F)
    ((hw n).mono' (hmeas_F t₀) (Eventually.of_forall fun x ↦ hbd n t₀ θ x))
    (((continuous_pow (n + 1)).mul (hcos t₀ (θ + Real.pi / 2))).aestronglyMeasurable.mul hw_meas)
    (Eventually.of_forall fun x t _ ↦ hbd (n + 1) t (θ + Real.pi / 2) x) (hw (n + 1))
    (Eventually.of_forall fun x t _ ↦ ?_)).2
  have h1 : HasDerivAt (fun s : ℝ ↦ s * x + θ) x t := by
    simpa using ((hasDerivAt_id t).mul_const x).add_const θ
  have h3 := (((Real.hasDerivAt_cos (t * x + θ)).comp t h1).const_mul (x ^ n)).mul_const (w x)
  rwa [show x ^ n * (-Real.sin (t * x + θ) * x) * w x = F' t x by
    dsimp only [F']; rw [← add_assoc, Real.cos_add_pi_div_two, pow_succ]; ring] at h3

private lemma ae_zero_of_trig_integral_zero {ν : Measure ℝ} {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_int : Integrable w ν)
    (htrig : ∀ θ t : ℝ, ∫ x : ℝ, Real.cos (t * x + θ) * w x ∂ν = 0) : w =ᵐ[ν] 0 := by
  let wPos : ℝ → ℝ := fun x ↦ max (w x) 0
  let wNeg : ℝ → ℝ := fun x ↦ max (-w x) 0
  have hwPos_m : Measurable wPos := hw_meas.max measurable_const
  have hwNeg_m : Measurable wNeg := hw_meas.neg.max measurable_const
  let νPos : Measure ℝ := ν.withDensity fun x ↦ ENNReal.ofReal (wPos x)
  let νNeg : Measure ℝ := ν.withDensity fun x ↦ ENNReal.ofReal (wNeg x)
  have hPos_int : Integrable wPos ν := hw_int.norm.mono' hwPos_m.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have hNeg_int : Integrable wNeg ν := hw_int.norm.mono' hwNeg_m.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _))
  have : IsFiniteMeasure νPos := isFiniteMeasure_withDensity_ofReal hPos_int.2
  have : IsFiniteMeasure νNeg := isFiniteMeasure_withDensity_ofReal hNeg_int.2
  have hchar : charFun νPos = charFun νNeg := by
    ext t; rw [charFun_apply_real, charFun_apply_real]
    have hwd : ∀ (g : ℝ → ℝ), Measurable g → (∀ x, 0 ≤ g x) →
        ∫ x : ℝ, Complex.exp (↑t * ↑x * Complex.I)
            ∂(ν.withDensity fun x ↦ ENNReal.ofReal (g x)) =
          ∫ x : ℝ, g x • Complex.exp (↑t * ↑x * Complex.I) ∂ν := fun g hgm hg0 ↦ by
      rw [integral_withDensity_eq_integral_toReal_smul hgm.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      congr 1; ext x; rw [ENNReal.toReal_ofReal (hg0 x)]
    rw [hwd wPos hwPos_m (fun _ ↦ le_max_right _ _),
      hwd wNeg hwNeg_m (fun _ ↦ le_max_right _ _)]
    have hexp : ∀ (g : ℝ → ℝ), Integrable g ν →
        Integrable (fun x : ℝ ↦ g x • Complex.exp (↑t * ↑x * Complex.I)) ν := fun g hg ↦
      hg.norm.mono' (hg.aestronglyMeasurable.smul (Continuous.aestronglyMeasurable (by fun_prop)))
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul, show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by
            push_cast; rfl, Complex.norm_exp_ofReal_mul_I, mul_one])
    refine sub_eq_zero.mp ?_; rw [← integral_sub (hexp _ hPos_int) (hexp _ hNeg_int)]
    have hcomb : (fun x : ℝ ↦ wPos x • Complex.exp (↑t * ↑x * Complex.I) -
          wNeg x • Complex.exp (↑t * ↑x * Complex.I)) =
        fun x ↦ Complex.ofRealCLM (Real.cos (t * x) * w x) +
          Complex.ofRealCLM (Real.sin (t * x) * w x) * Complex.I := by
      ext x; rw [← sub_smul, show wPos x - wNeg x = w x by
          dsimp only [wPos, wNeg]
          rcases le_total 0 (w x) with h | h <;> simp [h, neg_nonpos.mpr, neg_nonneg.mpr],
        show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; rfl,
        Complex.exp_mul_I, Complex.real_smul, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp [Complex.ofRealCLM_apply]; ring
    have htrig_int : ∀ (f : ℝ → ℝ), Continuous f → (∀ x, |f x| ≤ 1) →
        Integrable (fun x : ℝ ↦ f x * w x) ν := fun f hf hfb ↦
      hw_int.norm.mono' (hf.aestronglyMeasurable.mul hw_int.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (abs_nonneg _) (hfb x))
    have hc_int := htrig_int (fun x ↦ Real.cos (t * x)) (by fun_prop) fun _ ↦ Real.abs_cos_le_one _
    have hs_int := htrig_int (fun x ↦ Real.sin (t * x)) (by fun_prop) fun _ ↦ Real.abs_sin_le_one _
    rw [hcomb, integral_add (Complex.ofRealCLM.integrable_comp hc_int)
        ((Complex.ofRealCLM.integrable_comp hs_int).mul_const Complex.I), integral_mul_const,
      Complex.ofRealCLM.integral_comp_comm hc_int, Complex.ofRealCLM.integral_comp_comm hs_int,
      show ∫ x : ℝ, Real.cos (t * x) * w x ∂ν = 0 by simpa using htrig 0 t,
      show ∫ x : ℝ, Real.sin (t * x) * w x ∂ν = 0 by
        have h := htrig (-Real.pi / 2) t
        rwa [show (fun x : ℝ ↦ Real.cos (t * x + -Real.pi / 2) * w x) =
          fun x ↦ Real.sin (t * x) * w x by
            ext x; rw [show t * x + -Real.pi / 2 = t * x - Real.pi / 2 by ring,
              Real.cos_sub_pi_div_two]] at h]
    simp
  have hmeas_eq : νPos = νNeg := Measure.ext_of_charFun hchar
  have hpos_zero : νPos Set.univ = 0 := by
    let s : Set ℝ := {x | 0 ≤ w x}
    have hs : MeasurableSet s := measurableSet_le measurable_const hw_meas
    rw [← Set.union_compl_self s, measure_union disjoint_compl_right hs.compl, hmeas_eq,
      withDensity_apply _ hs, setLIntegral_eq_zero hs fun x (hx : 0 ≤ w x) ↦ by
        simp [wNeg, max_eq_right (neg_nonpos.mpr hx)],
      ← hmeas_eq, withDensity_apply _ hs.compl, setLIntegral_eq_zero hs.compl
        fun x (hx : ¬ 0 ≤ w x) ↦ by simp [wPos, max_eq_right (le_of_not_ge hx)], zero_add]
  have hzero_all : ∀ g : ℝ → ℝ, Measurable g → (∀ x, 0 ≤ g x) →
      (ν.withDensity fun x ↦ ENNReal.ofReal (g x)) Set.univ = 0 → ∀ᵐ x ∂ν, g x = 0 :=
    fun g hgm hg0 h0 ↦ by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_eq_zero_iff hgm.ennreal_ofReal] at h0
      filter_upwards [h0] with x hx
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (hg0 x)
  filter_upwards [hzero_all wPos hwPos_m (fun _ ↦ le_max_right _ _) hpos_zero,
    hzero_all wNeg hwNeg_m (fun _ ↦ le_max_right _ _)
      (by change νNeg Set.univ = 0; rwa [← hmeas_eq])] with x h1 h2
  dsimp only [wPos, wNeg] at h1 h2
  have h1' : w x ≤ 0 := (le_max_left (w x) 0).trans_eq h1
  have h2' : -w x ≤ 0 := (le_max_left (-w x) 0).trans_eq h2
  change w x = 0; linarith

private lemma lp2_norm_sq {ν : Measure ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 ν) :
    ‖hf.toLp f‖ ^ 2 = ∫ x : ℝ, f x ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, sq]

/-- **Polynomial $L^2$-density under Carleman's condition**: if $\rho$ is a finite Borel measure on
$\mathbb{R}$ with all moments finite and satisfying Carleman's divergence condition, then real
polynomials are dense in $L^2(\rho, \mathbb{R})$. -/
theorem dense_polynomial_Lp_two_of_carleman {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hmom : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ρ)
    (hcarl : SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (∫ x : ℝ, x ^ (2 * n) ∂ρ)))
    {f : ℝ → ℝ} (hf : MemLp f 2 ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℝ, ∫ x : ℝ, (f x - P.eval x) ^ 2 ∂ρ < ε := by
  have hpow_mem : ∀ n : ℕ, MemLp (fun x : ℝ ↦ x ^ n) 2 ρ := fun n ↦
    (memLp_two_iff_integrable_sq (continuous_pow n).aestronglyMeasurable).mpr
      ((hmom (2 * n)).congr (Eventually.of_forall fun x ↦ by dsimp only; rw [← pow_mul, mul_comm]))
  let K : ℕ → ℝ := fun n ↦ Real.sqrt (∫ x : ℝ, x ^ (2 * n) ∂ρ)
  have hlogK : IsLogConvexSeq K := ⟨fun _ ↦ Real.sqrt_nonneg _, fun n ↦ by
    have hev : ∀ k, 0 ≤ ∫ x : ℝ, x ^ (2 * k) ∂ρ := fun k ↦
      integral_nonneg fun x ↦ by rw [mul_comm, pow_mul]; positivity
    rw [Real.sq_sqrt (hev (n + 1)), ← Real.sqrt_mul (hev n)]
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := real_inner_le_norm ((hpow_mem n).toLp _) ((hpow_mem (n + 2)).toLp _)
    have h2 : ⟪(hpow_mem n).toLp (fun x ↦ x ^ n), (hpow_mem (n + 2)).toLp (fun x ↦ x ^ (n + 2))⟫ =
        ∫ x : ℝ, x ^ (2 * (n + 1)) ∂ρ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(hpow_mem n).coeFn_toLp, (hpow_mem (n + 2)).coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_trivial, ← pow_add]; congr 1; omega
    rw [h2] at h1
    have hsq := pow_le_pow_left₀ (hev (n + 1)) h1 2
    rwa [mul_pow, lp2_norm_sq, lp2_norm_sq,
      show (fun x : ℝ ↦ (x ^ n) ^ 2) = fun x ↦ x ^ (2 * n) by ext x; rw [← pow_mul, mul_comm],
      show (fun x : ℝ ↦ (x ^ (n + 2)) ^ 2) = fun x ↦ x ^ (2 * (n + 2)) by
        ext x; rw [← pow_mul, mul_comm]] at hsq⟩
  let S : Submodule ℝ (Lp ℝ 2 ρ) :=
    Submodule.span ℝ (Set.range fun n : ℕ ↦ (hpow_mem n).toLp (fun x ↦ x ^ n))
  have hf_cl : hf.toLp f ∈ S.topologicalClosure := by
    by_contra hnot
    obtain ⟨Λ, u, hΛ_lt, hu_lt⟩ := geometric_hahn_banach_closed_point
      S.topologicalClosure.convex (isClosed_closure (s := (S : Set (Lp ℝ 2 ρ)))) hnot
    let g : Lp ℝ 2 ρ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 ρ)).symm Λ
    have hg_Λ : ∀ y : Lp ℝ 2 ρ, ⟪g, y⟫ = Λ y := fun _ ↦ InnerProductSpace.toDual_symm_apply
    have hg_pow : ∀ n : ℕ, ⟪g, (hpow_mem n).toLp (fun x ↦ x ^ n)⟫ = 0 := fun n ↦ by
      rw [hg_Λ]; by_contra hne
      have h1 := hΛ_lt ((u / Λ ((hpow_mem n).toLp (fun x ↦ x ^ n))) •
        (hpow_mem n).toLp (fun x ↦ x ^ n))
        (S.topologicalClosure.smul_mem _ (Submodule.le_topologicalClosure S
          (Submodule.subset_span ⟨n, rfl⟩)))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ u hne] at h1; exact lt_irrefl u h1
    let w : ℝ → ℝ := (Lp.aestronglyMeasurable g).mk (g : ℝ → ℝ)
    have hw_meas : Measurable w := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
    have hgw : (g : ℝ → ℝ) =ᵐ[ρ] w := (Lp.aestronglyMeasurable g).ae_eq_mk
    have hw_mem : MemLp w 2 ρ := (Lp.memLp g).ae_eq hgw
    have hw_int : Integrable w ρ := hw_mem.integrable one_le_two
    have hw_mom : ∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n * |w x|) ρ ∧
        ∫ x : ℝ, |x| ^ n * |w x| ∂ρ ≤ ‖g‖ * K n := fun n ↦ by
      have hxm : MemLp (fun x : ℝ ↦ |x| ^ n) 2 ρ :=
        (memLp_two_iff_integrable_sq ((continuous_abs.pow n).aestronglyMeasurable)).mpr
          ((hmom (2 * n)).congr (Eventually.of_forall fun x ↦ by
            change x ^ (2 * n) = (|x| ^ n) ^ 2
            rw [pow_mul, ← sq_abs, ← pow_mul, mul_comm 2 n, pow_mul]))
      have hwm : MemLp (fun x : ℝ ↦ |w x|) 2 ρ :=
        (memLp_two_iff_integrable_sq
          (continuous_abs.measurable.comp hw_meas).aestronglyMeasurable).mpr
          (((memLp_two_iff_integrable_sq hw_meas.aestronglyMeasurable).mp hw_mem).congr
            (Eventually.of_forall fun x ↦ by simp [sq_abs]))
      refine ⟨hxm.integrable_mul hwm, ?_⟩
      have hcs := real_inner_le_norm (hxm.toLp _) (hwm.toLp _)
      have hin : ⟪hxm.toLp (fun x ↦ |x| ^ n), hwm.toLp (fun x ↦ |w x|)⟫ =
          ∫ x : ℝ, |x| ^ n * |w x| ∂ρ := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hxm.coeFn_toLp, hwm.coeFn_toLp] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
      have hnx : ‖hxm.toLp (fun x ↦ |x| ^ n)‖ = K n := by
        rw [← Real.sqrt_sq (norm_nonneg _), lp2_norm_sq]
        congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [← pow_mul, mul_comm n 2, pow_mul, sq_abs, ← pow_mul]
      have hnw : ‖hwm.toLp (fun x ↦ |w x|)‖ = ‖g‖ := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg g), lp2_norm_sq,
          ← real_inner_self_eq_norm_sq, L2.inner_def]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [hgw] with x hx; rw [hx, RCLike.inner_apply, conj_trivial, sq_abs, sq]
      rw [hin, hnx, hnw, mul_comm] at hcs; exact hcs
    have hw_zero : ∀ n : ℕ, ∫ x : ℝ, x ^ n * w x ∂ρ = 0 := fun n ↦ by
      have h := hg_pow n; rw [L2.inner_def] at h; rw [← h]; refine integral_congr_ae ?_
      filter_upwards [hgw, (hpow_mem n).coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_trivial]
    have htrig : ∀ θ t : ℝ, ∫ x : ℝ, Real.cos (t * x + θ) * w x ∂ρ = 0 := fun θ ↦ by
      let F : ℝ → ℝ := fun t ↦ ∫ x : ℝ, Real.cos (t * x + θ) * w x ∂ρ
      have hiter : ∀ n : ℕ, iteratedDeriv n F = fun t ↦
          ∫ x : ℝ, x ^ n * Real.cos (t * x + (θ + n * (Real.pi / 2))) * w x ∂ρ := by
        intro n; induction n with
        | zero => ext t; simp [F]
        | succ n ih =>
          ext t; rw [iteratedDeriv_succ, ih, (trigInt_hasDerivAt hw_int.aestronglyMeasurable
            (fun m ↦ (hw_mom m).1) (θ + n * (Real.pi / 2)) n t).deriv]
          simp_rw [show θ + (n : ℝ) * (Real.pi / 2) + Real.pi / 2 =
            θ + ((n + 1 : ℕ) : ℝ) * (Real.pi / 2) by push_cast; ring]
      have hF_mem : F ∈ CarlemanClass K :=
        ⟨contDiff_infty.mpr fun n ↦ contDiff_of_differentiable_iteratedDeriv (fun k _ u ↦ by
            rw [hiter k]; exact (trigInt_hasDerivAt hw_int.aestronglyMeasurable
              (fun m ↦ (hw_mom m).1) (θ + k * (Real.pi / 2)) k u).differentiableAt),
          max ‖g‖ 1, 1, lt_of_lt_of_le one_pos (le_max_right _ _), one_pos, fun n t ↦ by
            rw [hiter n, one_pow, mul_one]
            refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
              (Eventually.of_forall fun _ ↦ abs_nonneg _) (hw_mom n).1
              (Eventually.of_forall fun x ↦ by
                dsimp only; rw [abs_mul, abs_mul, abs_pow]
                calc |x| ^ n * |Real.cos (t * x + (θ + n * (Real.pi / 2)))| * |w x|
                    ≤ |x| ^ n * 1 * |w x| := by gcongr; exact Real.abs_cos_le_one _
                  _ = |x| ^ n * |w x| := by ring))).trans
              ((hw_mom n).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
                (Real.sqrt_nonneg _)))⟩
      exact fun t ↦ congr_fun (isQuasianalyticCarleman_of_satisfiesCarlemanSeries hlogK hcarl
        F hF_mem fun n ↦ by
          rw [hiter n]; dsimp only
          rw [show (fun x : ℝ ↦ x ^ n * Real.cos (0 * x + (θ + n * (Real.pi / 2))) * w x) =
            fun x ↦ Real.cos (θ + n * (Real.pi / 2)) * (x ^ n * w x) by ext x; simp; ring,
            integral_const_mul, hw_zero n, mul_zero]) t
    have hg0 : g = 0 := Lp.ext ((hgw.trans
      (ae_zero_of_trig_integral_zero hw_meas hw_int htrig)).trans (Lp.coeFn_zero ℝ 2 ρ).symm)
    have h0u := hΛ_lt 0 S.topologicalClosure.zero_mem
    rw [← hg_Λ, hg0, inner_zero_left] at h0u hu_lt; linarith
  have hmem_S : ∀ q ∈ S, ∃ P : Polynomial ℝ, ∃ hP : MemLp (fun x ↦ P.eval x) 2 ρ,
      q = hP.toLp (fun x ↦ P.eval x) := fun q hq ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨n, rfl⟩
      have hXn : MemLp (fun x : ℝ ↦ (Polynomial.X ^ n).eval x) 2 ρ := by simpa using hpow_mem n
      exact ⟨Polynomial.X ^ n, hXn, Lp.ext (by
        filter_upwards [(hpow_mem n).coeFn_toLp, hXn.coeFn_toLp] with x h1 h2; rw [h1, h2]; simp)⟩
    · have h0 : MemLp (fun x : ℝ ↦ (0 : Polynomial ℝ).eval x) 2 ρ := by simp
      exact ⟨0, h0, Lp.ext (by
        filter_upwards [Lp.coeFn_zero ℝ 2 ρ, h0.coeFn_toLp] with x h1 h2; rw [h1, h2]; simp)⟩
    · rintro _ _ _ _ ⟨P₁, hP₁, rfl⟩ ⟨P₂, hP₂, rfl⟩
      have hadd : MemLp (fun x : ℝ ↦ (P₁ + P₂).eval x) 2 ρ :=
        (hP₁.add hP₂).ae_eq (Eventually.of_forall fun x ↦ by simp)
      exact ⟨P₁ + P₂, hadd, Lp.ext (by
        filter_upwards [Lp.coeFn_add (hP₁.toLp _) (hP₂.toLp _), hP₁.coeFn_toLp, hP₂.coeFn_toLp,
          hadd.coeFn_toLp] with x ha h1 h2 h3
        rw [ha, Pi.add_apply, h1, h2, h3, Polynomial.eval_add])⟩
    · rintro r _ _ ⟨P, hP, rfl⟩
      have hsm : MemLp (fun x : ℝ ↦ (Polynomial.C r * P).eval x) 2 ρ :=
        (hP.const_smul r).ae_eq (Eventually.of_forall fun x ↦ by simp)
      exact ⟨Polynomial.C r * P, hsm, Lp.ext (by
        filter_upwards [Lp.coeFn_smul r (hP.toLp _), hP.coeFn_toLp, hsm.coeFn_toLp]
          with x hs h1 h2; rw [hs, Pi.smul_apply, smul_eq_mul, h1, h2, Polynomial.eval_mul,
            Polynomial.eval_C])⟩
  obtain ⟨q, hqS, hqdist⟩ := Metric.mem_closure_iff.mp hf_cl (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  obtain ⟨P, hP, rfl⟩ := hmem_S q hqS
  refine ⟨P, ?_⟩
  have hsub : MemLp (fun x : ℝ ↦ f x - P.eval x) 2 ρ := hf.sub hP
  have hsq := pow_lt_pow_left₀ (by simpa [dist_eq_norm] using hqdist) (norm_nonneg _)
    (by norm_num : 2 ≠ 0)
  rw [Real.sq_sqrt hε.le, show hf.toLp f - hP.toLp _ = hsub.toLp (fun x ↦ f x - P.eval x) by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hf.toLp f) (hP.toLp (fun x ↦ P.eval x)), hf.coeFn_toLp,
      hP.coeFn_toLp, hsub.coeFn_toLp] with x hs h1 h2 h3
    rw [hs, Pi.sub_apply, h1, h2, h3], lp2_norm_sq hsub] at hsq
  exact hsq

/-- **Polynomial $L^2$-density under Stieltjes Carleman's condition**: if $\rho$ is a finite Borel
measure concentrated on $[0, \infty)$ with all moments finite such that
$n \mapsto \sqrt{\int x^n\,d\rho}$ satisfies Carleman's divergence condition, then real polynomials
are dense in $L^2(\rho, \mathbb{R})$. -/
theorem dense_polynomial_Lp_two_of_stieltjes_carleman {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hIio : ρ (Iio 0) = 0) (hmom : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ρ)
    (hcarl : SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (∫ x : ℝ, x ^ n ∂ρ)))
    {f : ℝ → ℝ} (hf : MemLp f 2 ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℝ, ∫ x : ℝ, (f x - P.eval x) ^ 2 ∂ρ < ε := by
  let rhoSymm : Measure ℝ := symmSqrtMeasure ρ
  have : IsFiniteMeasure rhoSymm := isFiniteMeasure_symmSqrtMeasure ρ
  obtain ⟨hrhoS_int, hrhoS_even, _⟩ := symmSqrtMeasure_moments hIio hmom
  have hcarl_symm :
      SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (∫ y : ℝ, y ^ (2 * n) ∂rhoSymm)) := by
    have heq : (fun n : ℕ ↦ Real.sqrt (∫ y : ℝ, y ^ (2 * n) ∂rhoSymm)) =
        fun n : ℕ ↦ Real.sqrt (∫ x : ℝ, x ^ n ∂ρ) := by
      ext n; exact congrArg Real.sqrt (hrhoS_even n)
    rwa [heq]
  have hmap : rhoSymm.map (fun y : ℝ ↦ y ^ 2) = ρ := symmSqrtMeasure_map_sq hIio
  have hf_tilde : MemLp (fun y : ℝ ↦ f (y ^ 2)) 2 rhoSymm := by
    refine (memLp_map_measure_iff (μ := rhoSymm) (f := fun y : ℝ ↦ y ^ 2)
      (g := f) (hmap.symm ▸ hf.aestronglyMeasurable) (continuous_pow 2).aemeasurable).mp ?_
    rwa [hmap]
  obtain ⟨Q, hQ⟩ := dense_polynomial_Lp_two_of_carleman hrhoS_int hcarl_symm hf_tilde hε
  let P : Polynomial ℝ := ∑ k ∈ Finset.range (Q.natDegree + 1),
    if Even k then Polynomial.C (Q.coeff k) * Polynomial.X ^ (k / 2) else 0
  have hP_even : ∀ y : ℝ, P.eval (y ^ 2) = (Q.eval y + Q.eval (-y)) / 2 := fun y ↦ by
    dsimp only [P]
    simp_rw [← Polynomial.coe_evalRingHom (y ^ 2), map_sum, Polynomial.coe_evalRingHom]
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
      ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · obtain ⟨j, rfl⟩ := hk
      have hdiv : (j + j) / 2 = j := by omega
      have hpow : ((-y) ^ (j + j) : ℝ) = y ^ (j + j) := by
        rw [← two_mul, Even.neg_pow (even_two_mul j)]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        hdiv, ← pow_mul, hpow]
      ring
    · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
      rw [hodd.neg_pow]
      simp
  have hneg_int : ∫ y : ℝ, (f (y ^ 2) - Q.eval (-y)) ^ 2 ∂rhoSymm =
      ∫ y : ℝ, (f (y ^ 2) - Q.eval y) ^ 2 ∂rhoSymm := by
    have heq : (fun y : ℝ ↦ (f (y ^ 2) - Q.eval (-y)) ^ 2) =
        fun y : ℝ ↦ (f ((-y) ^ 2) - Q.eval (-y)) ^ 2 := by
      ext y; rw [neg_sq]
    rw [heq]
    have hsm : AEStronglyMeasurable (fun y : ℝ ↦ (f (y ^ 2) - Q.eval y) ^ 2)
        (rhoSymm.map Neg.neg) := by
      rw [show rhoSymm.map Neg.neg = rhoSymm from symmSqrtMeasure_map_neg ρ]
      exact (hf_tilde.aestronglyMeasurable.sub Q.continuous.aestronglyMeasurable).pow 2
    calc ∫ y : ℝ, (f ((-y) ^ 2) - Q.eval (-y)) ^ 2 ∂rhoSymm
      _ = ∫ y : ℝ, (f (y ^ 2) - Q.eval y) ^ 2 ∂(rhoSymm.map Neg.neg) :=
          (integral_map measurable_neg.aemeasurable hsm).symm
      _ = ∫ y : ℝ, (f (y ^ 2) - Q.eval y) ^ 2 ∂rhoSymm := by rw [symmSqrtMeasure_map_neg]
  have hint_Q : Integrable (fun y : ℝ ↦ (f (y ^ 2) - Q.eval y) ^ 2) rhoSymm :=
    (hf_tilde.sub (memLp_poly hrhoS_int Q)).integrable_sq
  have hint_Qneg : Integrable (fun y : ℝ ↦ (f (y ^ 2) - Q.eval (-y)) ^ 2) rhoSymm := by
    have heval : (fun y : ℝ ↦ (f (y ^ 2) - Q.eval (-y)) ^ 2) =
        fun y : ℝ ↦ (f (y ^ 2) - (Q.comp (-Polynomial.X)).eval y) ^ 2 := by
      ext y; simp
    rw [heval]
    exact (hf_tilde.sub (memLp_poly hrhoS_int (Q.comp (-Polynomial.X)))).integrable_sq
  have hint_P_rho : Integrable (fun x : ℝ ↦ (f x - P.eval x) ^ 2) ρ :=
    (hf.sub (memLp_poly hmom P)).integrable_sq
  have hint_P := integrable_comp_sq_symmSqrtMeasure hIio hint_P_rho
  refine ⟨P, ?_⟩
  rw [← hint_P.2]
  calc ∫ y : ℝ, (f (y ^ 2) - P.eval (y ^ 2)) ^ 2 ∂rhoSymm
    _ ≤ ∫ y : ℝ, ((f (y ^ 2) - Q.eval y) ^ 2 + (f (y ^ 2) - Q.eval (-y)) ^ 2) / 2 ∂rhoSymm := by
        refine integral_mono hint_P.1 ((hint_Q.add hint_Qneg).div_const 2) fun y ↦ ?_
        rw [hP_even]
        nlinarith [sq_nonneg (Q.eval y - Q.eval (-y))]
    _ = ((∫ y : ℝ, (f (y ^ 2) - Q.eval y) ^ 2 ∂rhoSymm) +
          (∫ y : ℝ, (f (y ^ 2) - Q.eval (-y)) ^ 2 ∂rhoSymm)) / 2 := by
        rw [integral_div, integral_add hint_Q hint_Qneg]
    _ = ∫ y : ℝ, (f (y ^ 2) - Q.eval y) ^ 2 ∂rhoSymm := by rw [hneg_int]; ring
    _ < ε := hQ

/-- **Complexification of polynomial $L^2$-density**: if $\rho$ has all moments finite and real
polynomials are dense in $L^2(\rho, \mathbb{R})$, then complex polynomials are dense in
$L^2(\rho, \mathbb{C})$. -/
theorem dense_polynomial_Lp_two_complex_of_real {ρ : Measure ℝ}
    (hmom : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ρ)
    (hdense : ∀ {g : ℝ → ℝ}, MemLp g 2 ρ → ∀ {η : ℝ}, 0 < η →
      ∃ P : Polynomial ℝ, ∫ x : ℝ, (g x - P.eval x) ^ 2 ∂ρ < η)
    {f : ℝ → ℂ} (hf : MemLp f 2 ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℂ, ∫ x : ℝ, ‖f x - P.eval (x : ℂ)‖ ^ 2 ∂ρ < ε := by
  have hre : MemLp (fun x : ℝ ↦ (f x).re) 2 ρ :=
    hf.mono (Complex.continuous_re.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact Complex.abs_re_le_norm (f x))
  have him : MemLp (fun x : ℝ ↦ (f x).im) 2 ρ :=
    hf.mono (Complex.continuous_im.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact Complex.abs_im_le_norm (f x))
  obtain ⟨P₁, hP₁⟩ := hdense hre (half_pos hε)
  obtain ⟨P₂, hP₂⟩ := hdense him (half_pos hε)
  let P : Polynomial ℂ :=
    P₁.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * P₂.map (algebraMap ℝ ℂ)
  have hint₁ : Integrable (fun x : ℝ ↦ ((f x).re - P₁.eval x) ^ 2) ρ :=
    (hre.sub (memLp_poly hmom P₁)).integrable_sq
  have hint₂ : Integrable (fun x : ℝ ↦ ((f x).im - P₂.eval x) ^ 2) ρ :=
    (him.sub (memLp_poly hmom P₂)).integrable_sq
  have hmap_eval : ∀ (R : Polynomial ℝ) (x : ℝ),
      (R.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((R.eval x : ℝ) : ℂ) := fun R x ↦ by
    rw [Polynomial.eval_map]
    simpa using (Polynomial.hom_eval₂ R (RingHom.id ℝ) (algebraMap ℝ ℂ) x).symm
  have hpt : ∀ x : ℝ, ‖f x - P.eval (x : ℂ)‖ ^ 2 =
      ((f x).re - P₁.eval x) ^ 2 + ((f x).im - P₂.eval x) ^ 2 := fun x ↦ by
    have hev : P.eval (x : ℂ) = ((P₁.eval x : ℝ) : ℂ) + Complex.I * ((P₂.eval x : ℝ) : ℂ) := by
      dsimp only [P]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hmap_eval, hmap_eval]
    rw [hev, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  refine ⟨P, ?_⟩
  simp_rw [hpt]
  rw [integral_add hint₁ hint₂]
  linarith

end PolynomialLp2Density

/-! ### Section 3: Log-Linear Carleman Divergence Criteria -/

section LogLinearCarleman

private lemma two_mul_log_two_gt_one : (1 : ℝ) < 2 * Real.log 2 := by
  have h13 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by
    linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]
  have hexp13 : Real.exp (1 / 3) ≤ 3 / 2 := by
    refine (inv_le_inv₀ (by norm_num : (0 : ℝ) < 3 / 2) (Real.exp_pos _)).mp ?_
    simpa [← Real.exp_neg, neg_div] using h13
  have hexp : Real.exp 1 < (2 : ℝ) ^ 2 := by
    have hcube : Real.exp 1 = (Real.exp (1 / 3)) ^ 3 := by
      rw [← Real.exp_natCast_mul]; norm_num
    rw [hcube]
    have hle : (Real.exp (1 / 3)) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hexp13 3
    linarith [show (3 / 2 : ℝ) ^ 3 < (2 : ℝ) ^ 2 by norm_num]
  have hlog := Real.log_lt_log (Real.exp_pos 1) hexp
  rw [Real.log_exp, Real.log_pow] at hlog
  simpa using hlog

private lemma one_le_nat_mul_log {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) ≤ (n : ℝ) * Real.log n := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two hn2
  have hmul : 2 * Real.log 2 ≤ (n : ℝ) * Real.log n :=
    mul_le_mul hn2 hlog (Real.log_nonneg one_le_two) (by positivity)
  linarith [two_mul_log_two_gt_one]

/-- Divergence of the logarithmic harmonic series $\sum_{n=2}^\infty (n \log n)^{-1}$, proved by
Cauchy's condensation test. -/
theorem not_summable_inv_mul_log :
    ¬ Summable (fun n : ℕ ↦ ((n : ℝ) * Real.log n)⁻¹) := by
  let f : ℕ → ℝ := fun n ↦ ((n : ℝ) * Real.log n)⁻¹
  have hnn : 0 ≤ᶠ[atTop] f := by
    rw [Filter.EventuallyLE, Filter.eventually_atTop]
    refine ⟨2, fun n hn ↦ ?_⟩
    dsimp only [f]
    exact inv_nonneg.mpr (by linarith [one_le_nat_mul_log hn])
  have hanti : ∀ᶠ k in atTop, f (k + 1) ≤ f k := by
    rw [Filter.eventually_atTop]
    refine ⟨2, fun k hk ↦ ?_⟩
    dsimp only [f]
    have hk_pos : 0 < (k : ℝ) * Real.log k := by linarith [one_le_nat_mul_log hk]
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hlog_le : Real.log k ≤ Real.log (k + 1 : ℕ) :=
      Real.log_le_log (by positivity) hk_le
    refine inv_anti₀ hk_pos (mul_le_mul hk_le hlog_le (Real.log_nonneg ?_) (by positivity))
    exact_mod_cast (by omega : 1 ≤ k)
  intro hsum
  have hcond := (summable_condensed_iff_of_eventually_nonneg hnn hanti).mpr hsum
  have hharm : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_nat_add_iff 1).mpr (hcond.mul_left (Real.log 2)))
    have hpow_ne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    have heq : Real.log 2 * ((2 : ℝ) ^ (k + 1) * f (2 ^ (k + 1))) = 1 / ((k + 1 : ℕ) : ℝ) := by
      dsimp only [f]
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add, Nat.cast_one]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hpow_ne, hlog2, hk_ne]
    exact heq.symm.le
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hharm)

private lemma sqrt_pow_eq {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    Real.sqrt (a ^ n) = Real.sqrt a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg ha n), ih]

private lemma rpow_neg_one_div_ge_min {D : ℝ} (hD : 0 < D) (n : ℕ) (hn : 1 ≤ n) :
    min (Real.sqrt D)⁻¹ 1 ≤ (Real.sqrt D) ^ (-(1 : ℝ) / (n : ℝ)) := by
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp_ge : (-1 : ℝ) ≤ -(1 : ℝ) / (n : ℝ) := by
    rw [neg_div, neg_le_neg_iff]
    exact div_le_one_of_le₀ hn_ge (by positivity)
  rcases le_or_gt (Real.sqrt D) 1 with h1 | h1
  · refine (min_le_right _ _).trans ?_
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hsD h1
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  · refine (min_le_left _ _).trans ?_
    rw [← Real.rpow_neg_one (Real.sqrt D)]
    exact Real.rpow_le_rpow_of_exponent_le h1.le hexp_ge

/-- If $0 \le m_n \le D c^n (n \log n)^n$ for all $n \ge 2$, then $n \mapsto \sqrt{m_n}$ satisfies
Carleman's divergence condition. -/
theorem satisfiesCarlemanSeries_of_le_mul_log_pow {m : ℕ → ℝ} {D c : ℝ}
    (hD : 0 ≤ D) (hc : 0 < c)
    (hm : ∀ n : ℕ, 2 ≤ n → 0 ≤ m n ∧ m n ≤ D * c ^ n * ((n : ℝ) * Real.log n) ^ n) :
    SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (m n)) := by
  by_cases hzero : ∃ k : ℕ, Real.sqrt (m (k + 1)) ≤ 0
  · exact satisfiesCarlemanSeries_of_exists_nonpos hzero
  · push Not at hzero
    refine Or.inr fun hsum ↦ ?_
    have hD_pos : 0 < D := by
      rcases eq_or_lt_of_le hD with rfl | hpos
      · have h2 := (hm 2 le_rfl).2
        simp only [zero_mul] at h2
        have hlt := Real.sqrt_pos.mp (hzero 1)
        linarith
      · exact hpos
    let A : ℝ := min (Real.sqrt D)⁻¹ 1 * (Real.sqrt c)⁻¹
    have hA_pos : 0 < A := by positivity
    have hsum_shifted : Summable (fun k : ℕ ↦
        (Real.sqrt (m (k + 2))) ^ (-(1 : ℝ) / ((k : ℝ) + 2))) := by
      rw [show (fun k : ℕ ↦ (Real.sqrt (m (k + 2))) ^ (-(1 : ℝ) / ((k : ℝ) + 2))) =
          fun k : ℕ ↦ (Real.sqrt (m ((k + 1) + 1))) ^ (-(1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) by
        ext k; congr 2
        push_cast; ring]
      exact (summable_nat_add_iff 1).mpr hsum
    have hle : ∀ k : ℕ, A * (((k + 2 : ℕ) : ℝ) * Real.log (k + 2 : ℕ))⁻¹ ≤
        (Real.sqrt (m (k + 2))) ^ (-(1 : ℝ) / ((k : ℝ) + 2)) := fun k ↦ by
      let n : ℕ := k + 2
      have hn2 : 2 ≤ n := by omega
      have hml := one_le_nat_mul_log hn2
      have hm_pos : 0 < m n := Real.sqrt_pos.mp (hzero (k + 1))
      have hm_le : Real.sqrt (m n) ≤
          Real.sqrt D * (Real.sqrt c) ^ n * (Real.sqrt ((n : ℝ) * Real.log n)) ^ n := by
        calc Real.sqrt (m n)
          _ ≤ Real.sqrt (D * c ^ n * ((n : ℝ) * Real.log n) ^ n) :=
              Real.sqrt_le_sqrt (hm n hn2).2
          _ = Real.sqrt D * Real.sqrt (c ^ n) * Real.sqrt (((n : ℝ) * Real.log n) ^ n) := by
              rw [Real.sqrt_mul (mul_nonneg hD (pow_nonneg hc.le n)),
                Real.sqrt_mul hD]
          _ = Real.sqrt D * (Real.sqrt c) ^ n * (Real.sqrt ((n : ℝ) * Real.log n)) ^ n := by
              rw [sqrt_pow_eq hc.le n, sqrt_pow_eq (zero_le_one.trans hml) n]
      have hrpow_ge := Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hm_pos) hm_le
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity) :
          -(1 : ℝ) / (n : ℝ) ≤ 0)
      have hprod_pos : 0 < Real.sqrt D * (Real.sqrt c) ^ n := by positivity
      have hbase_pos : 0 < Real.sqrt ((n : ℝ) * Real.log n) := by positivity
      rw [Real.mul_rpow hprod_pos.le (pow_nonneg hbase_pos.le n),
        Real.mul_rpow (Real.sqrt_nonneg D) (pow_nonneg (Real.sqrt_nonneg c) n),
        ← Real.rpow_natCast (Real.sqrt c) n,
        ← Real.rpow_mul (Real.sqrt_nonneg c),
        ← Real.rpow_natCast (Real.sqrt ((n : ℝ) * Real.log n)) n,
        ← Real.rpow_mul hbase_pos.le,
        show (n : ℝ) * (-(1 : ℝ) / (n : ℝ)) = -1 by field_simp,
        Real.rpow_neg_one, Real.rpow_neg_one] at hrpow_ge
      have hsqrt_le : Real.sqrt ((n : ℝ) * Real.log n) ≤ (n : ℝ) * Real.log n := by
        calc Real.sqrt ((n : ℝ) * Real.log n)
          _ ≤ Real.sqrt (((n : ℝ) * Real.log n) ^ 2) :=
              Real.sqrt_le_sqrt (le_self_pow₀ hml two_ne_zero)
          _ = (n : ℝ) * Real.log n := Real.sqrt_sq (zero_le_one.trans hml)
      have hinv_ge : ((n : ℝ) * Real.log n)⁻¹ ≤ (Real.sqrt ((n : ℝ) * Real.log n))⁻¹ :=
        inv_anti₀ hbase_pos hsqrt_le
      have hD_ge := rpow_neg_one_div_ge_min hD_pos n (by omega)
      have hfinal : A * ((n : ℝ) * Real.log n)⁻¹ ≤
          (Real.sqrt D) ^ (-(1 : ℝ) / (n : ℝ)) * (Real.sqrt c)⁻¹ *
            (Real.sqrt ((n : ℝ) * Real.log n))⁻¹ := by
        calc A * ((n : ℝ) * Real.log n)⁻¹
          _ = min (Real.sqrt D)⁻¹ 1 * ((Real.sqrt c)⁻¹ * ((n : ℝ) * Real.log n)⁻¹) := by
              dsimp only [A]; ring
          _ ≤ (Real.sqrt D) ^ (-(1 : ℝ) / (n : ℝ)) *
                ((Real.sqrt c)⁻¹ * (Real.sqrt ((n : ℝ) * Real.log n))⁻¹) :=
              mul_le_mul hD_ge (mul_le_mul_of_nonneg_left hinv_ge (by positivity))
                (by positivity) (Real.rpow_nonneg (Real.sqrt_nonneg D) _)
          _ = (Real.sqrt D) ^ (-(1 : ℝ) / (n : ℝ)) * (Real.sqrt c)⁻¹ *
                (Real.sqrt ((n : ℝ) * Real.log n))⁻¹ := by ring
      refine hfinal.trans ?_
      simpa [n, Nat.cast_add, Nat.cast_ofNat] using hrpow_ge
    have hlog_sum : Summable (fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ) * Real.log (k + 2 : ℕ))⁻¹) := by
      have h1 := (Summable.of_nonneg_of_le (fun k ↦ by
        exact mul_nonneg hA_pos.le
          (inv_nonneg.mpr (by linarith [one_le_nat_mul_log (by omega : 2 ≤ k + 2)])))
        hle hsum_shifted).mul_left A⁻¹
      simpa [← mul_assoc, inv_mul_cancel₀ hA_pos.ne'] using h1
    exact not_summable_inv_mul_log ((summable_nat_add_iff 2).mp hlog_sum)

/-- If $0 \le m_n \le D c^n (n \log n)^n$ for all $n \ge 2$, then $n \mapsto \sqrt{m_{2n}}$
satisfies Carleman's divergence condition. -/
theorem satisfiesCarlemanSeries_even_of_le_mul_log_pow {m : ℕ → ℝ} {D c : ℝ}
    (hD : 0 ≤ D) (hc : 0 < c)
    (hm : ∀ n : ℕ, 2 ≤ n → 0 ≤ m n ∧ m n ≤ D * c ^ n * ((n : ℝ) * Real.log n) ^ n) :
    SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (m (2 * n))) := by
  by_cases hzero : ∃ k : ℕ, Real.sqrt (m (2 * (k + 1))) ≤ 0
  · exact satisfiesCarlemanSeries_of_exists_nonpos hzero
  · push Not at hzero
    refine Or.inr fun hsum ↦ ?_
    have hD_pos : 0 < D := by
      rcases eq_or_lt_of_le hD with rfl | hpos
      · have h2 := (hm 2 le_rfl).2
        simp only [zero_mul] at h2
        have hlt := Real.sqrt_pos.mp (hzero 0)
        linarith
      · exact hpos
    let A : ℝ := min (Real.sqrt D)⁻¹ 1 * c⁻¹ / 4
    have hA_pos : 0 < A := by positivity
    have hsum_shifted : Summable (fun k : ℕ ↦
        (Real.sqrt (m (2 * (k + 2)))) ^ (-(1 : ℝ) / ((k : ℝ) + 2))) := by
      rw [show (fun k : ℕ ↦ (Real.sqrt (m (2 * (k + 2)))) ^ (-(1 : ℝ) / ((k : ℝ) + 2))) =
          fun k : ℕ ↦ (Real.sqrt (m (2 * (k + 1 + 1)))) ^ (-(1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) by
        ext k; congr 2
        push_cast; ring]
      exact (summable_nat_add_iff 1).mpr hsum
    have hle : ∀ k : ℕ, A * (((k + 2 : ℕ) : ℝ) * Real.log (k + 2 : ℕ))⁻¹ ≤
        (Real.sqrt (m (2 * (k + 2)))) ^ (-(1 : ℝ) / ((k : ℝ) + 2)) := fun k ↦ by
      let n : ℕ := k + 2
      have hn2 : 2 ≤ n := by omega
      have h2n2 : 2 ≤ 2 * n := by omega
      have hml := one_le_nat_mul_log h2n2
      have hm_pos : 0 < m (2 * n) := Real.sqrt_pos.mp (hzero (k + 1))
      have hlog_pos : 0 < Real.log (2 * (n : ℝ)) := by
        have : (1 : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (by omega : 1 < 2 * n)
        exact Real.log_pos this
      have hm_le : Real.sqrt (m (2 * n)) ≤
          Real.sqrt D * c ^ n * ((2 * (n : ℝ)) * Real.log (2 * (n : ℝ))) ^ n := by
        have hsqrt_sq_c : Real.sqrt (c ^ (2 * n)) = c ^ n := by
          rw [mul_comm 2 n, pow_mul, Real.sqrt_sq (pow_nonneg hc.le n)]
        have hsqrt_sq_l : Real.sqrt (((2 * (n : ℝ)) * Real.log (2 * (n : ℝ))) ^ (2 * n)) =
            ((2 * (n : ℝ)) * Real.log (2 * (n : ℝ))) ^ n := by
          rw [mul_comm 2 n, pow_mul, Real.sqrt_sq (pow_nonneg (by positivity) n)]
        calc Real.sqrt (m (2 * n))
          _ ≤ Real.sqrt (D * c ^ (2 * n) *
                (((2 * n : ℕ) : ℝ) * Real.log (2 * n : ℕ)) ^ (2 * n)) :=
              Real.sqrt_le_sqrt (hm (2 * n) h2n2).2
          _ = Real.sqrt D * Real.sqrt (c ^ (2 * n)) *
                Real.sqrt (((2 * (n : ℝ)) * Real.log (2 * (n : ℝ))) ^ (2 * n)) := by
              push_cast
              rw [Real.sqrt_mul (mul_nonneg hD (pow_nonneg hc.le _)), Real.sqrt_mul hD]
          _ = Real.sqrt D * c ^ n * ((2 * (n : ℝ)) * Real.log (2 * (n : ℝ))) ^ n := by
              rw [hsqrt_sq_c, hsqrt_sq_l]
      have hrpow_ge := Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hm_pos) hm_le
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity) :
          -(1 : ℝ) / (n : ℝ) ≤ 0)
      have hprod_pos : 0 < Real.sqrt D * c ^ n := by positivity
      have hbase_pos : 0 < (2 * (n : ℝ)) * Real.log (2 * (n : ℝ)) := by positivity
      rw [Real.mul_rpow hprod_pos.le (pow_nonneg hbase_pos.le n),
        Real.mul_rpow (Real.sqrt_nonneg D) (pow_nonneg hc.le n),
        ← Real.rpow_natCast c n, ← Real.rpow_mul hc.le,
        ← Real.rpow_natCast ((2 * (n : ℝ)) * Real.log (2 * (n : ℝ))) n,
        ← Real.rpow_mul hbase_pos.le,
        show (n : ℝ) * (-(1 : ℝ) / (n : ℝ)) = -1 by field_simp,
        Real.rpow_neg_one, Real.rpow_neg_one] at hrpow_ge
      have hlog_bd : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        rw [Real.log_mul two_ne_zero hn_pos.ne', two_mul]
        gcongr
        exact_mod_cast hn2
      have hinv_ge : (1 / 4 : ℝ) * ((n : ℝ) * Real.log (n : ℝ))⁻¹ ≤
          ((2 * (n : ℝ)) * Real.log (2 * (n : ℝ)))⁻¹ := by
        have hn_l_pos : 0 < (n : ℝ) * Real.log (n : ℝ) := by
          linarith [one_le_nat_mul_log hn2]
        rw [show (1 / 4 : ℝ) * ((n : ℝ) * Real.log (n : ℝ))⁻¹ =
          (4 * ((n : ℝ) * Real.log (n : ℝ)))⁻¹ by rw [mul_inv]; ring]
        refine inv_anti₀ hbase_pos ?_
        have hmul : 2 * (n : ℝ) * Real.log (2 * (n : ℝ)) ≤
            2 * (n : ℝ) * (2 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_bd (by positivity)
        linarith
      have hD_ge := rpow_neg_one_div_ge_min hD_pos n (by omega)
      have hfinal : A * ((n : ℝ) * Real.log n)⁻¹ ≤
          (Real.sqrt D) ^ (-(1 : ℝ) / (n : ℝ)) * c⁻¹ *
            ((2 * (n : ℝ)) * Real.log (2 * (n : ℝ)))⁻¹ := by
        calc A * ((n : ℝ) * Real.log n)⁻¹
          _ = (min (Real.sqrt D)⁻¹ 1 * c⁻¹) * ((1 / 4 : ℝ) * ((n : ℝ) * Real.log n)⁻¹) := by
              dsimp only [A]; ring
          _ ≤ (Real.sqrt D) ^ (-(1 : ℝ) / (n : ℝ)) * c⁻¹ *
                ((2 * (n : ℝ)) * Real.log (2 * (n : ℝ)))⁻¹ :=
              mul_le_mul (mul_le_mul_of_nonneg_right hD_ge (inv_nonneg.mpr hc.le))
                hinv_ge (by positivity) (by positivity)
      refine hfinal.trans ?_
      simpa [n, Nat.cast_add, Nat.cast_ofNat] using hrpow_ge
    have hlog_sum : Summable (fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ) * Real.log (k + 2 : ℕ))⁻¹) := by
      have h1 := (Summable.of_nonneg_of_le (fun k ↦ by
        exact mul_nonneg hA_pos.le
          (inv_nonneg.mpr (by linarith [one_le_nat_mul_log (by omega : 2 ≤ k + 2)])))
        hle hsum_shifted).mul_left A⁻¹
      simpa [← mul_assoc, inv_mul_cancel₀ hA_pos.ne'] using h1
    exact not_summable_inv_mul_log ((summable_nat_add_iff 2).mp hlog_sum)

end LogLinearCarleman

/-! ### Section 4: Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness for `IsStieltjesMomentDeterminate`: the Dirac probability measure $\delta_0$
at $0 \in \mathbb{R}$ is Stieltjes moment-determinate. -/
theorem isStieltjesMomentDeterminate_dirac_zero :
    IsStieltjesMomentDeterminate (⟨Measure.dirac (0 : ℝ), Measure.dirac.isProbabilityMeasure⟩ :
      ProbabilityMeasure ℝ) :=
  isMomentDeterminate_dirac_zero.isStieltjesMomentDeterminate (by simp)

/-- Negative witness for `IsStieltjesMomentDeterminate` with explicit support and moment
integrability: Heyde's log-normal probability measure is concentrated on $[0, \infty)$ with all
polynomial moments integrable yet is not Stieltjes moment-determinate. -/
theorem exists_integrable_pow_not_isStieltjesMomentDeterminate :
    ∃ μ : ProbabilityMeasure ℝ,
      (μ : Measure ℝ) (Iio 0) = 0 ∧
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ)) ∧
      ¬ IsStieltjesMomentDeterminate μ := by
  let μ₁ : Measure ℝ := TauCeti.Probability.logNormalMomentPerturbation 0
  let μ₂ : Measure ℝ := TauCeti.Probability.logNormalMomentPerturbation (1 / 2)
  have h0_abs : |(0 : ℝ)| ≤ 1 := by norm_num
  have hhalf_abs : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
  have hprob₁ : IsProbabilityMeasure μ₁ :=
    TauCeti.Probability.isProbabilityMeasure_logNormalMomentPerturbation h0_abs
  have hprob₂ : IsProbabilityMeasure μ₂ :=
    TauCeti.Probability.isProbabilityMeasure_logNormalMomentPerturbation hhalf_abs
  have hIio : ∀ ε : ℝ, (TauCeti.Probability.logNormalMomentPerturbation ε) (Iio 0) = 0 := by
    intro ε
    rw [TauCeti.Probability.logNormalMomentPerturbation_eq_withDensity_logNormal]
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [TauCeti.Probability.logNormalMeasure_map_exp,
      Measure.map_apply Real.continuous_exp.measurable measurableSet_Iio]
    have hpre : Real.exp ⁻¹' Iio (0 : ℝ) = ∅ := by
      ext x; simp [(Real.exp_pos x).not_gt]
    simp [hpre]
  refine ⟨⟨μ₁, hprob₁⟩, hIio 0,
    fun k ↦ TauCeti.Probability.integrable_pow_logNormalMomentPerturbation h0_abs k,
    fun hdet ↦ ?_⟩
  have heq : (⟨μ₂, hprob₂⟩ : ProbabilityMeasure ℝ) = ⟨μ₁, hprob₁⟩ :=
    hdet.eq_of_forall_integral_pow_eq (hIio (1 / 2)) fun k ↦
      ⟨TauCeti.Probability.integrable_pow_logNormalMomentPerturbation hhalf_abs k,
        (TauCeti.Probability.integral_pow_logNormalMomentPerturbation hhalf_abs k).trans
          (TauCeti.Probability.integral_pow_logNormalMomentPerturbation h0_abs k).symm⟩
  have hinj := TauCeti.Probability.injOn_logNormalMomentPerturbation
    (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (-1) 1)
    (congrArg Subtype.val heq).symm
  norm_num at hinj

/-- Negative witness for `IsStieltjesMomentDeterminate`: Heyde's log-normal probability measure
is supported on $(0, \infty)$ yet is not Stieltjes moment-determinate, sharing all moments with a
perturbed log-normal law on $(0, \infty)$. -/
theorem exists_not_isStieltjesMomentDeterminate :
    ∃ μ : ProbabilityMeasure ℝ, ¬ IsStieltjesMomentDeterminate μ := by
  obtain ⟨μ, -, -, hnot⟩ := exists_integrable_pow_not_isStieltjesMomentDeterminate
  exact ⟨μ, hnot⟩

end Witnesses

end ProbabilityTheory
