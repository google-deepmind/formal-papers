/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Estimation.Empirical.EmpiricalMeasure
public import PaperLib.Statistics.GoodnessOfFit.VarianceAccountedFor
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample Means, Sample Variances, and Sample Covariance Matrices

This module develops a unified, universe-polymorphic finite-sample moment API in
`namespace PaperLib.Statistics` over an arbitrary finite index type `[Fintype ι]`:

## Main definitions

* `PaperLib.Statistics.vecSampleMean` — module-polymorphic sample mean
  `(Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, x i` in any real module `E`, bridging to
  `TauCeti.finiteMean`, Bochner integration against `PaperLib.Statistics.sampleEmpiricalMeasure`,
  `Statistics.sampleMean`, and `ProbabilityTheory.sampleMean`.
* `PaperLib.Statistics.sampleVariance` and `PaperLib.Statistics.unbiasedSampleVariance` — biased
  (`n⁻¹`) and Bessel-corrected (`(n - 1)⁻¹`) real sample variances, bridging to
  `ProbabilityTheory.sampleVariance`, `ProbabilityTheory.unbiasedSampleVariance`, and empirical
  second central moments under `PaperLib.Statistics.sampleEmpiricalMeasure`.
* `PaperLib.Statistics.sampleCovMatrix` and `PaperLib.Statistics.unbiasedSampleCovMatrix` — biased
  and Bessel-corrected sample covariance matrices on arbitrary coordinate index types `κ`, bridging
  to `TauCeti.sampleSecondMoment` of centered samples and `ProbabilityTheory.sampleCovariance`.

All finite-sample expectation and Bessel unbiasedness identities are proved under **pairwise
independence** (`Pairwise fun i j ↦ IndepFun (X i) (X j) μ`) and identical distribution, using
standard Lean axioms only.

## Main results

* `PaperLib.Statistics.sum_norm_sub_sq_eq`,
  `PaperLib.Statistics.sum_norm_sub_vecSampleMean_sq_le`,
  `PaperLib.Statistics.sum_norm_sub_sq_eq_iff` — least-squares optimality and uniqueness of the
  sample mean in any real inner-product space.
* `PaperLib.Statistics.expectation_vecSampleMean`,
  `PaperLib.Statistics.expectation_vecSampleMean_of_map_eq` — unbiasedness of the sample mean in
  normed real vector spaces.
* `PaperLib.Statistics.expectation_sampleVariance`,
  `PaperLib.Statistics.expectation_unbiasedSampleVariance` — exact finite-sample expectation and
  Bessel unbiasedness for pairwise independent identically distributed `L²` scalar samples.
* `PaperLib.Statistics.sampleCovMatrix_mulVec`,
  `PaperLib.Statistics.unbiasedSampleCovMatrix_mulVec`,
  `PaperLib.Statistics.dotProduct_mulVec_sampleCovMatrix`,
  `PaperLib.Statistics.posSemidef_sampleCovMatrix`,
  `PaperLib.Statistics.posSemidef_unbiasedSampleCovMatrix`,
  `PaperLib.Statistics.trace_sampleCovMatrix` — linear congruence, quadratic-form variance
  reduction, positive semidefiniteness, and trace identity.
* `PaperLib.Statistics.expectation_sampleCovMatrix_apply`,
  `PaperLib.Statistics.expectation_unbiasedSampleCovMatrix_apply` — exact entrywise finite-sample
  expectation and Bessel unbiasedness for pairwise independent identically distributed random
  vectors.

## References

* L. Wasserman, *All of Statistics: A Concise Course in Statistical Inference*, Springer Texts in
  Statistics, Springer, New York, 2004. DOI: 10.1007/978-0-387-21736-9.
* E. L. Lehmann and G. Casella, *Theory of Point Estimation*, 2nd ed., Springer, New York, 1998.
  DOI: 10.1007/b98854.
* Cassidy K. Buhler, Hande Y. Benson, *Efficient Solution of Portfolio Optimization Problems via
  Dimension Reduction and Sparsification*, arXiv:2306.12639 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

namespace PaperLib.Statistics

/-! ### 1. Module-Polymorphic Sample Mean -/

section VecSampleMean

variable {ι ι' κ E F Ω : Type*} [Fintype ι] [Fintype ι']

/-- The module-polymorphic finite-sample mean `(Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, x i` of a finite
family `x : ι → E` in a real module `E`. Evaluates to `0` when `ι` is empty. -/
def vecSampleMean [AddCommMonoid E] [Module ℝ E] (x : ι → E) : E :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, x i

/-- Unfolding lemma for `vecSampleMean`. -/
lemma vecSampleMean_def [AddCommMonoid E] [Module ℝ E] (x : ι → E) :
    vecSampleMean x = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, x i := by
  rfl

/-- Bridge between `PaperLib.Statistics.vecSampleMean` and `TauCeti.finiteMean ℝ`. -/
theorem vecSampleMean_eq_finiteMean [AddCommGroup E] [Module ℝ E] (x : ι → E) :
    vecSampleMean x = TauCeti.finiteMean ℝ x := by
  rw [vecSampleMean_def, TauCeti.finiteMean_eq_inv_smul_sum]

/-- Bridge expressing `vecSampleMean` as the Bochner integral of the identity against
`sampleEmpiricalMeasure`. -/
theorem vecSampleMean_eq_integral_sampleEmpiricalMeasure [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [MeasurableSingletonClass E] (x : ι → E) :
    vecSampleMean x = ∫ y, y ∂(sampleEmpiricalMeasure x) := by
  rw [integral_sampleEmpiricalMeasure_of_measurableSingletonClass x (fun y : E ↦ y),
    vecSampleMean_def]

/-- Bridge between `vecSampleMean` on `ℝ` and `Statistics.sampleMean`. -/
theorem vecSampleMean_eq_sampleMean (x : ι → ℝ) :
    vecSampleMean x = _root_.Statistics.sampleMean x := by
  rw [vecSampleMean_def, _root_.Statistics.sampleMean_def, smul_eq_mul, div_eq_inv_mul]

/-- Bridge between `vecSampleMean` on `ℝ` and `ProbabilityTheory.sampleMean`. -/
theorem vecSampleMean_eq_prob_sampleMean (x : ι → ℝ) :
    vecSampleMean x = ProbabilityTheory.sampleMean x := by
  rw [vecSampleMean_def, ProbabilityTheory.sampleMean_apply, smul_eq_mul, div_eq_inv_mul]

section AddCommMonoid

variable [AddCommMonoid E] [Module ℝ E]

/-- The sample mean of an empty family is zero. -/
@[simp, grind =]
lemma vecSampleMean_of_isEmpty [IsEmpty ι] (x : ι → E) :
    vecSampleMean x = 0 := by
  simp [vecSampleMean_def]

/-- The sample mean of the zero family is zero. -/
@[simp]
lemma vecSampleMean_zero :
    vecSampleMean (0 : ι → E) = 0 := by
  simp [vecSampleMean_def]

/-- The sample mean of a nonempty constant family equals that constant. -/
@[simp]
theorem vecSampleMean_const [Nonempty ι] (c : E) :
    vecSampleMean (fun _ : ι ↦ c) = c := by
  rw [vecSampleMean_def, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

/-- Additivity of the sample mean. -/
theorem vecSampleMean_add (x y : ι → E) :
    vecSampleMean (fun i ↦ x i + y i) = vecSampleMean x + vecSampleMean y := by
  rw [vecSampleMean_def, vecSampleMean_def, vecSampleMean_def, Finset.sum_add_distrib, smul_add]

/-- Scalar homogeneity of the sample mean. -/
theorem vecSampleMean_smul (a : ℝ) (x : ι → E) :
    vecSampleMean (fun i ↦ a • x i) = a • vecSampleMean x := by
  rw [vecSampleMean_def, vecSampleMean_def, ← Finset.smul_sum, smul_comm]

/-- Permutation (reindexing) invariance of the sample mean. -/
@[simp, grind =]
theorem vecSampleMean_comp_equiv (e : ι' ≃ ι) (x : ι → E) :
    vecSampleMean (x ∘ e) = vecSampleMean x := by
  rw [vecSampleMean_def, vecSampleMean_def, Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e (fun i' ↦ x (e i')) x fun _ ↦ rfl

/-- Scaling the sample mean by the sample size recovers the sample sum. -/
theorem card_smul_vecSampleMean (x : ι → E) :
    (Fintype.card ι : ℝ) • vecSampleMean x = ∑ i : ι, x i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · rw [vecSampleMean_def, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

/-- Linear maps commute with the sample mean. -/
theorem vecSampleMean_map [AddCommMonoid F] [Module ℝ F] (f : E →ₗ[ℝ] F) (x : ι → E) :
    vecSampleMean (fun i ↦ f (x i)) = f (vecSampleMean x) := by
  rw [vecSampleMean_def, vecSampleMean_def, map_smul, map_sum]

/-- Evaluation of the vector sample mean at a coordinate equals the scalar sample mean of that
coordinate. -/
@[simp]
theorem vecSampleMean_pi_apply (x : ι → κ → ℝ) (a : κ) :
    vecSampleMean x a = vecSampleMean (fun i ↦ x i a) := by
  rw [vecSampleMean_def, vecSampleMean_def, Pi.smul_apply, Finset.sum_apply]

end AddCommMonoid

section AddCommGroup

variable [AddCommGroup E] [Module ℝ E]

/-- Negation commutes with the sample mean. -/
theorem vecSampleMean_neg (x : ι → E) :
    vecSampleMean (fun i ↦ -x i) = -vecSampleMean x := by
  rw [vecSampleMean_def, vecSampleMean_def, Finset.sum_neg_distrib, smul_neg]

/-- Subtraction commutes with the sample mean. -/
theorem vecSampleMean_sub (x y : ι → E) :
    vecSampleMean (fun i ↦ x i - y i) = vecSampleMean x - vecSampleMean y := by
  rw [vecSampleMean_def, vecSampleMean_def, vecSampleMean_def, Finset.sum_sub_distrib, smul_sub]

/-- Shifting a nonempty sample by a constant shifts its sample mean by that constant. -/
theorem vecSampleMean_add_const [Nonempty ι] (x : ι → E) (c : E) :
    vecSampleMean (fun i ↦ x i + c) = vecSampleMean x + c := by
  rw [vecSampleMean_add, vecSampleMean_const]

/-- Subtracting a constant from a nonempty sample subtracts it from the sample mean. -/
theorem vecSampleMean_sub_const [Nonempty ι] (x : ι → E) (c : E) :
    vecSampleMean (fun i ↦ x i - c) = vecSampleMean x - c := by
  rw [vecSampleMean_sub, vecSampleMean_const]

/-- Centered deviations from the sample mean sum to zero. -/
theorem sum_sub_vecSampleMean (x : ι → E) :
    ∑ i : ι, (x i - vecSampleMean x) = 0 := by
  rw [vecSampleMean_eq_finiteMean]
  exact TauCeti.sum_sub_finiteMean x

/-- The sample mean of centered deviations is zero. -/
theorem vecSampleMean_sub_vecSampleMean (x : ι → E) :
    vecSampleMean (fun i ↦ x i - vecSampleMean x) = 0 := by
  rw [vecSampleMean_def, sum_sub_vecSampleMean, smul_zero]

end AddCommGroup

section LeastSquares

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Parallel-axis / bias-variance decomposition in an inner-product space.** For any sample
`x : ι → E` and reference point `c : E`,
`∑ i, ‖x i - c‖ ^ 2 = ∑ i, ‖x i - vecSampleMean x‖ ^ 2 + |ι| * ‖vecSampleMean x - c‖ ^ 2`. -/
theorem sum_norm_sub_sq_eq (x : ι → E) (c : E) :
    ∑ i : ι, ‖x i - c‖ ^ 2 =
      ∑ i : ι, ‖x i - vecSampleMean x‖ ^ 2 +
        (Fintype.card ι : ℝ) * ‖vecSampleMean x - c‖ ^ 2 := by
  set m := vecSampleMean x
  have hexp : ∀ i : ι,
      ‖x i - c‖ ^ 2 =
        ‖x i - m‖ ^ 2 + 2 * inner ℝ (x i - m) (m - c) + ‖m - c‖ ^ 2 := fun i ↦ by
    have hsplit : x i - c = (x i - m) + (m - c) := by abel
    rw [hsplit, norm_add_sq_real]
  simp_rw [hexp, Finset.sum_add_distrib]
  have hcross : ∑ i : ι, 2 * inner ℝ (x i - m) (m - c) = 0 := by
    rw [← Finset.mul_sum, ← sum_inner, sum_sub_vecSampleMean, inner_zero_left, mul_zero]
  rw [hcross, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Least-squares optimality of the sample mean.** In any real inner-product space, the sample
mean minimizes the sum of squared distances `∑ i, ‖x i - c‖ ^ 2`. -/
theorem sum_norm_sub_vecSampleMean_sq_le (x : ι → E) (c : E) :
    ∑ i : ι, ‖x i - vecSampleMean x‖ ^ 2 ≤ ∑ i : ι, ‖x i - c‖ ^ 2 := by
  rw [sum_norm_sub_sq_eq x c]
  have hnonneg : 0 ≤ (Fintype.card ι : ℝ) * ‖vecSampleMean x - c‖ ^ 2 := by positivity
  linarith

/-- **Uniqueness of the least-squares minimizer.** For a nonempty sample in a real inner-product
space, `∑ i, ‖x i - c‖ ^ 2` attains its minimum at `c` if and only if `c = vecSampleMean x`. -/
theorem sum_norm_sub_sq_eq_iff [Nonempty ι] (x : ι → E) (c : E) :
    ∑ i : ι, ‖x i - c‖ ^ 2 = ∑ i : ι, ‖x i - vecSampleMean x‖ ^ 2 ↔ c = vecSampleMean x := by
  rw [sum_norm_sub_sq_eq]
  constructor
  · intro h
    have hzero : (Fintype.card ι : ℝ) * ‖vecSampleMean x - c‖ ^ 2 = 0 := by linarith
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsq : ‖vecSampleMean x - c‖ ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left hcard
    have hnorm : ‖vecSampleMean x - c‖ = 0 := sq_eq_zero_iff.mp hsq
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm
  · rintro rfl
    simp

end LeastSquares

section ExpectationVecSampleMean

/-- **Unbiasedness of `vecSampleMean` in normed real vector spaces.** For a nonempty family of
integrable random vectors `X : ι → Ω → E` with common Bochner expectation `m`, the expectation of
`vecSampleMean (fun i ↦ X i ω)` equals `m`. -/
theorem expectation_vecSampleMean [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → E} {m : E}
    (hint : ∀ i, Integrable (X i) μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = m) :
    ∫ ω, vecSampleMean (fun i ↦ X i ω) ∂μ = m := by
  simp_rw [vecSampleMean_def]
  rw [integral_smul, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  simp_rw [hmean]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

/-- **Unbiasedness of `vecSampleMean` under a common marginal law.** For identically distributed
measurable random vectors `X : ι → Ω → E` with common law `Q` such that the identity map on `E` is
`Q`-integrable, the expectation of `vecSampleMean (fun i ↦ X i ω)` equals `∫ y, y ∂Q`. -/
theorem expectation_vecSampleMean_of_map_eq [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace Ω] {μ : Measure Ω} {Q : Measure E}
    {X : ι → Ω → E} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hint : Integrable (fun y : E ↦ y) Q) :
    ∫ ω, vecSampleMean (fun i ↦ X i ω) ∂μ = ∫ y, y ∂Q := by
  refine expectation_vecSampleMean (fun i ↦ ?_) (fun i ↦ ?_)
  · have hQ : Integrable (fun y : E ↦ y) (μ.map (X i)) := by rwa [hmap i]
    exact (integrable_map_measure hQ.aestronglyMeasurable (hX i).aemeasurable).mp hQ
  · have hQ : AEStronglyMeasurable (fun y : E ↦ y) (μ.map (X i)) := by
      rw [hmap i]
      exact hint.aestronglyMeasurable
    rw [← hmap i, integral_map (hX i).aemeasurable hQ]

end ExpectationVecSampleMean

end VecSampleMean

/-! ### 2. Bilinear Pairwise-Difference Helper -/

section PairwiseBilinearHelper

variable {ι Ω : Type*} [Fintype ι]

private lemma sum_centered_mul_eq_sum_pairs (x y : ι → ℝ) :
    ∑ i : ι, ∑ j : ι, (x i - x j) * (y i - y j) =
      2 * (Fintype.card ι : ℝ) *
        ∑ i : ι, (x i - vecSampleMean x) * (y i - vecSampleMean y) := by
  have h1 : ∑ i : ι, ∑ j : ι, (x i - x j) * (y i - y j) =
      2 * (Fintype.card ι : ℝ) * (∑ i : ι, x i * y i) -
        2 * (∑ i : ι, x i) * (∑ j : ι, y j) := by
    have hexp : ∀ i j : ι,
        (x i - x j) * (y i - y j) = x i * y i - x i * y j - x j * y i + x j * y j :=
      fun _ _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have h2 : ∑ i : ι, (x i - vecSampleMean x) * (y i - vecSampleMean y) =
      (∑ i : ι, x i * y i) - (Fintype.card ι : ℝ) * (vecSampleMean x * vecSampleMean y) := by
    have hexp : ∀ i : ι,
        (x i - vecSampleMean x) * (y i - vecSampleMean y) =
          x i * y i - x i * vecSampleMean y - vecSampleMean x * y i +
            vecSampleMean x * vecSampleMean y :=
      fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    have hx : ∑ i : ι, x i = (Fintype.card ι : ℝ) * vecSampleMean x := by
      simpa [smul_eq_mul] using (card_smul_vecSampleMean x).symm
    have hy : ∑ i : ι, y i = (Fintype.card ι : ℝ) * vecSampleMean y := by
      simpa [smul_eq_mul] using (card_smul_vecSampleMean y).symm
    rw [hx, hy]
    ring
  rw [h1, h2]
  have hx : ∑ i : ι, x i = (Fintype.card ι : ℝ) * vecSampleMean x := by
    simpa [smul_eq_mul] using (card_smul_vecSampleMean x).symm
  have hy : ∑ i : ι, y i = (Fintype.card ι : ℝ) * vecSampleMean y := by
    simpa [smul_eq_mul] using (card_smul_vecSampleMean y).symm
  rw [hx, hy]
  ring

private lemma integral_sum_centered_mul [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ι → Ω → ℝ} (i₀ : ι)
    (hidentA : ∀ i, IdentDistrib (A i) (A i₀) μ μ)
    (hidentB : ∀ i, IdentDistrib (B i) (B i₀) μ μ)
    (hidentAB : ∀ i, IdentDistrib (fun ω ↦ A i ω * B i ω) (fun ω ↦ A i₀ ω * B i₀ ω) μ μ)
    (hindepAB : ∀ i j, i ≠ j → IndepFun (A i) (B j) μ)
    (hL2A : MemLp (A i₀) 2 μ) (hL2B : MemLp (B i₀) 2 μ) :
    ∫ ω, (∑ i : ι, (A i ω - vecSampleMean (fun k ↦ A k ω)) *
        (B i ω - vecSampleMean (fun k ↦ B k ω))) ∂μ =
      ((Fintype.card ι : ℝ) - 1) * cov[A i₀, B i₀; μ] := by
  classical
  have hne : Nonempty ι := ⟨i₀⟩
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := hn_pos.ne'
  have hA_L2 : ∀ i, MemLp (A i) 2 μ := fun i ↦ (hidentA i).symm.memLp_snd hL2A
  have hB_L2 : ∀ i, MemLp (B i) 2 μ := fun i ↦ (hidentB i).symm.memLp_snd hL2B
  have hA_int : ∀ i, Integrable (A i) μ := fun i ↦ (hA_L2 i).integrable one_le_two
  have hB_int : ∀ i, Integrable (B i) μ := fun i ↦ (hB_L2 i).integrable one_le_two
  have hAB_int : ∀ i, Integrable (fun ω ↦ A i ω * B i ω) μ := fun i ↦
    (hA_L2 i).integrable_mul (hB_L2 i)
  have hpair_int : ∀ i j : ι, Integrable (fun ω ↦ (A i ω - A j ω) * (B i ω - B j ω)) μ :=
    fun i j ↦ ((hA_L2 i).sub (hA_L2 j)).integrable_mul ((hB_L2 i).sub (hB_L2 j))
  have hpair_eq : ∀ i j : ι,
      ∫ ω, (A i ω - A j ω) * (B i ω - B j ω) ∂μ =
        if i = j then 0 else 2 * cov[A i₀, B i₀; μ] := fun i j ↦ by
    split_ifs with hij
    · subst hij
      simp
    · have hind1 : IndepFun (A i) (B j) μ := hindepAB i j hij
      have hind2 : IndepFun (A j) (B i) μ := hindepAB j i (Ne.symm hij)
      have hmul1_int : Integrable (fun ω ↦ A i ω * B j ω) μ :=
        hind1.integrable_mul (hA_int i) (hB_int j)
      have hmul2_int : Integrable (fun ω ↦ A j ω * B i ω) μ :=
        hind2.integrable_mul (hA_int j) (hB_int i)
      have hmul1_eq : ∫ ω, A i ω * B j ω ∂μ = (∫ ω, A i₀ ω ∂μ) * (∫ ω, B i₀ ω ∂μ) := by
        have h := hind1.integral_mul_eq_mul_integral (hA_int i).aestronglyMeasurable
          (hB_int j).aestronglyMeasurable
        simpa only [Pi.mul_apply, (hidentA i).integral_eq, (hidentB j).integral_eq] using h
      have hmul2_eq : ∫ ω, A j ω * B i ω ∂μ = (∫ ω, A i₀ ω ∂μ) * (∫ ω, B i₀ ω ∂μ) := by
        have h := hind2.integral_mul_eq_mul_integral (hA_int j).aestronglyMeasurable
          (hB_int i).aestronglyMeasurable
        simpa only [Pi.mul_apply, (hidentA j).integral_eq, (hidentB i).integral_eq] using h
      have hsplit : (fun ω ↦ (A i ω - A j ω) * (B i ω - B j ω)) =
          fun ω ↦ (A i ω * B i ω + A j ω * B j ω) - (A i ω * B j ω + A j ω * B i ω) :=
        funext fun _ ↦ by ring
      have hsum1_int : Integrable (fun ω ↦ A i ω * B i ω + A j ω * B j ω) μ :=
        (hAB_int i).add (hAB_int j)
      have hsum2_int : Integrable (fun ω ↦ A i ω * B j ω + A j ω * B i ω) μ :=
        hmul1_int.add hmul2_int
      rw [hsplit, integral_sub hsum1_int hsum2_int,
        integral_add (hAB_int i) (hAB_int j), integral_add hmul1_int hmul2_int,
        (hidentAB i).integral_eq, (hidentAB j).integral_eq, hmul1_eq, hmul2_eq,
        covariance_eq_sub hL2A hL2B]
      change (∫ ω, A i₀ ω * B i₀ ω ∂μ) + (∫ ω, A i₀ ω * B i₀ ω ∂μ) -
          ((∫ ω, A i₀ ω ∂μ) * (∫ ω, B i₀ ω ∂μ) + (∫ ω, A i₀ ω ∂μ) * (∫ ω, B i₀ ω ∂μ)) =
        2 * ((∫ ω, A i₀ ω * B i₀ ω ∂μ) - (∫ ω, A i₀ ω ∂μ) * (∫ ω, B i₀ ω ∂μ))
      ring
  have hrew : (fun ω ↦ ∑ i : ι, (A i ω - vecSampleMean (fun k ↦ A k ω)) *
      (B i ω - vecSampleMean (fun k ↦ B k ω))) =
      fun ω ↦ (2 * (Fintype.card ι : ℝ))⁻¹ *
        ∑ i : ι, ∑ j : ι, (A i ω - A j ω) * (B i ω - B j ω) := by
    ext ω
    rw [sum_centered_mul_eq_sum_pairs (fun k ↦ A k ω) (fun k ↦ B k ω),
      ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [hrew, integral_const_mul,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hpair_int i j]
  have hinner : ∀ i : ι, ∫ ω, ∑ j : ι, (A i ω - A j ω) * (B i ω - B j ω) ∂μ =
      ((Fintype.card ι : ℝ) - 1) * (2 * cov[A i₀, B i₀; μ]) := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hpair_int i j]
    simp_rw [hpair_eq]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
      show (Finset.univ.filter fun j : ι ↦ ¬ i = j) = Finset.univ.erase i by
        ext j; simp [eq_comm],
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr hne), Nat.cast_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hn_ne]

end PairwiseBilinearHelper

/-! ### 3. Scalar Sample Variance -/

section SampleVariance

variable {ι ι' Ω : Type*} [Fintype ι] [Fintype ι']

/-- The biased (`n⁻¹`) finite-sample variance of a real sample `x : ι → ℝ`. Evaluates to `0` when
`ι` is empty. -/
def sampleVariance (x : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (x i - vecSampleMean x) ^ 2

/-- The Bessel-corrected (`(n - 1)⁻¹`) unbiased finite-sample variance of a real sample `x : ι → ℝ`.
Evaluates to `0` when `Fintype.card ι ≤ 1`. -/
def unbiasedSampleVariance (x : ι → ℝ) : ℝ :=
  ((Fintype.card ι : ℝ) - 1)⁻¹ * ∑ i : ι, (x i - vecSampleMean x) ^ 2

/-- Unfolding lemma for `sampleVariance`. -/
lemma sampleVariance_def (x : ι → ℝ) :
    sampleVariance x = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (x i - vecSampleMean x) ^ 2 := by
  rfl

/-- Unfolding lemma for `unbiasedSampleVariance`. -/
lemma unbiasedSampleVariance_def (x : ι → ℝ) :
    unbiasedSampleVariance x =
      ((Fintype.card ι : ℝ) - 1)⁻¹ * ∑ i : ι, (x i - vecSampleMean x) ^ 2 := by
  rfl

/-- Bridge between `Statistics.sampleVariance` and `ProbabilityTheory.sampleVariance`. -/
theorem sampleVariance_eq_prob_sampleVariance (x : ι → ℝ) :
    sampleVariance x = ProbabilityTheory.sampleVariance x := by
  rw [sampleVariance_def, ProbabilityTheory.sampleVariance_def,
    ProbabilityTheory.sampleCentralMoment_def, vecSampleMean_eq_prob_sampleMean, div_eq_inv_mul]

/-- Bridge between `Statistics.unbiasedSampleVariance` and
`ProbabilityTheory.unbiasedSampleVariance`. -/
theorem unbiasedSampleVariance_eq_prob_unbiasedSampleVariance (x : ι → ℝ) :
    unbiasedSampleVariance x = ProbabilityTheory.unbiasedSampleVariance x := by
  rw [unbiasedSampleVariance_def, ProbabilityTheory.unbiasedSampleVariance_def,
    vecSampleMean_eq_prob_sampleMean, div_eq_inv_mul]

/-- Bridge expressing `sampleVariance` as the second central moment under `sampleEmpiricalMeasure`.
-/
theorem sampleVariance_eq_integral_sampleEmpiricalMeasure (x : ι → ℝ) :
    sampleVariance x = ∫ y, (y - vecSampleMean x) ^ 2 ∂(sampleEmpiricalMeasure x) := by
  rw [integral_sampleEmpiricalMeasure_of_measurableSingletonClass x
      (fun y : ℝ ↦ (y - vecSampleMean x) ^ 2),
    smul_eq_mul, sampleVariance_def]

/-- The sample variance of an empty sample is zero. -/
@[simp, grind =]
lemma sampleVariance_of_isEmpty [IsEmpty ι] (x : ι → ℝ) :
    sampleVariance x = 0 := by
  simp [sampleVariance_def]

/-- The unbiased sample variance of an empty sample is zero. -/
@[simp, grind =]
lemma unbiasedSampleVariance_of_isEmpty [IsEmpty ι] (x : ι → ℝ) :
    unbiasedSampleVariance x = 0 := by
  simp [unbiasedSampleVariance_def]

/-- The unbiased sample variance of a subsingleton sample is zero. -/
@[simp, grind =]
lemma unbiasedSampleVariance_of_subsingleton [Subsingleton ι] (x : ι → ℝ) :
    unbiasedSampleVariance x = 0 := by
  rw [unbiasedSampleVariance_eq_prob_unbiasedSampleVariance]
  exact ProbabilityTheory.unbiasedSampleVariance_of_subsingleton x

/-- The sample variance is always nonnegative. -/
theorem sampleVariance_nonneg (x : ι → ℝ) : 0 ≤ sampleVariance x := by
  rw [sampleVariance_eq_prob_sampleVariance]
  exact ProbabilityTheory.sampleVariance_nonneg x

/-- The unbiased sample variance is always nonnegative. -/
theorem unbiasedSampleVariance_nonneg (x : ι → ℝ) : 0 ≤ unbiasedSampleVariance x := by
  rw [unbiasedSampleVariance_eq_prob_unbiasedSampleVariance]
  exact ProbabilityTheory.unbiasedSampleVariance_nonneg x

/-- The sample variance of a constant sample is zero. -/
@[simp]
lemma sampleVariance_const (c : ℝ) : sampleVariance (fun _ : ι ↦ c) = 0 := by
  rw [sampleVariance_eq_prob_sampleVariance]
  exact ProbabilityTheory.sampleVariance_const c

/-- The unbiased sample variance of a constant sample is zero. -/
@[simp]
lemma unbiasedSampleVariance_const (c : ℝ) : unbiasedSampleVariance (fun _ : ι ↦ c) = 0 := by
  rw [unbiasedSampleVariance_eq_prob_unbiasedSampleVariance]
  exact ProbabilityTheory.unbiasedSampleVariance_const c

/-- Permutation invariance of `sampleVariance`. -/
@[simp, grind =]
lemma sampleVariance_comp_equiv (e : ι' ≃ ι) (x : ι → ℝ) :
    sampleVariance (x ∘ e) = sampleVariance x := by
  rw [sampleVariance_eq_prob_sampleVariance, sampleVariance_eq_prob_sampleVariance]
  exact ProbabilityTheory.sampleVariance_comp_equiv e x

/-- Permutation invariance of `unbiasedSampleVariance`. -/
@[simp, grind =]
lemma unbiasedSampleVariance_comp_equiv (e : ι' ≃ ι) (x : ι → ℝ) :
    unbiasedSampleVariance (x ∘ e) = unbiasedSampleVariance x := by
  rw [unbiasedSampleVariance_eq_prob_unbiasedSampleVariance,
    unbiasedSampleVariance_eq_prob_unbiasedSampleVariance]
  exact ProbabilityTheory.unbiasedSampleVariance_comp_equiv e x

/-- Translation invariance of `sampleVariance`. -/
lemma sampleVariance_add_const (x : ι → ℝ) (c : ℝ) :
    sampleVariance (fun i ↦ x i + c) = sampleVariance x := by
  rw [sampleVariance_eq_prob_sampleVariance, sampleVariance_eq_prob_sampleVariance]
  exact ProbabilityTheory.sampleVariance_add_const x c

/-- Translation invariance of `unbiasedSampleVariance`. -/
lemma unbiasedSampleVariance_add_const (x : ι → ℝ) (c : ℝ) :
    unbiasedSampleVariance (fun i ↦ x i + c) = unbiasedSampleVariance x := by
  rw [unbiasedSampleVariance_eq_prob_unbiasedSampleVariance,
    unbiasedSampleVariance_eq_prob_unbiasedSampleVariance]
  exact ProbabilityTheory.unbiasedSampleVariance_add_const x c

/-- Quadratic scaling of `sampleVariance`. -/
theorem sampleVariance_const_mul (c : ℝ) (x : ι → ℝ) :
    sampleVariance (fun i ↦ c * x i) = c ^ 2 * sampleVariance x := by
  rw [sampleVariance_eq_prob_sampleVariance, sampleVariance_eq_prob_sampleVariance]
  exact ProbabilityTheory.sampleVariance_const_mul c x

/-- Quadratic scaling of `unbiasedSampleVariance`. -/
theorem unbiasedSampleVariance_const_mul (c : ℝ) (x : ι → ℝ) :
    unbiasedSampleVariance (fun i ↦ c * x i) = c ^ 2 * unbiasedSampleVariance x := by
  rw [unbiasedSampleVariance_eq_prob_unbiasedSampleVariance,
    unbiasedSampleVariance_eq_prob_unbiasedSampleVariance]
  exact ProbabilityTheory.unbiasedSampleVariance_const_mul c x

/-- Sign invariance of `sampleVariance`. -/
lemma sampleVariance_neg (x : ι → ℝ) :
    sampleVariance (-x) = sampleVariance x := by
  rw [sampleVariance_eq_prob_sampleVariance, sampleVariance_eq_prob_sampleVariance]
  exact ProbabilityTheory.sampleVariance_neg x

/-- Sign invariance of `unbiasedSampleVariance`. -/
lemma unbiasedSampleVariance_neg (x : ι → ℝ) :
    unbiasedSampleVariance (-x) = unbiasedSampleVariance x := by
  rw [unbiasedSampleVariance_eq_prob_unbiasedSampleVariance,
    unbiasedSampleVariance_eq_prob_unbiasedSampleVariance]
  exact ProbabilityTheory.unbiasedSampleVariance_neg x

/-- Computational formula `sampleVariance x = |ι|⁻¹ * ∑ i, x i ^ 2 - (vecSampleMean x) ^ 2` for
nonempty samples. -/
theorem sampleVariance_eq_sub_sq_mean [Nonempty ι] (x : ι → ℝ) :
    sampleVariance x = (Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, x i ^ 2) - vecSampleMean x ^ 2 := by
  have h := sum_norm_sub_sq_eq x (0 : ℝ)
  simp only [sub_zero, Real.norm_eq_abs, sq_abs] at h
  have hsub : ∑ i : ι, (x i - vecSampleMean x) ^ 2 =
      (∑ i : ι, x i ^ 2) - (Fintype.card ι : ℝ) * vecSampleMean x ^ 2 := by linarith
  rw [sampleVariance_def, hsub, mul_sub, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- Bessel scaling relation between `unbiasedSampleVariance` and `sampleVariance`. -/
theorem unbiasedSampleVariance_eq_div_mul_sampleVariance (x : ι → ℝ) :
    unbiasedSampleVariance x =
      ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) * sampleVariance x := by
  rw [unbiasedSampleVariance_eq_prob_unbiasedSampleVariance, sampleVariance_eq_prob_sampleVariance]
  exact ProbabilityTheory.unbiasedSampleVariance_eq_div_mul_sampleVariance x

/-- Pairwise-difference U-statistic representation of `unbiasedSampleVariance`. -/
theorem unbiasedSampleVariance_eq_sum_pairs (hcard : 2 ≤ Fintype.card ι) (x : ι → ℝ) :
    unbiasedSampleVariance x =
      (∑ i : ι, ∑ j : ι, (x i - x j) ^ 2) /
        (2 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
  rw [unbiasedSampleVariance_eq_prob_unbiasedSampleVariance]
  exact ProbabilityTheory.unbiasedSampleVariance_eq_sum_pairs hcard x

/-- A finite sample has zero sample variance if and only if all observations are equal. -/
theorem sampleVariance_eq_zero_iff (x : ι → ℝ) :
    sampleVariance x = 0 ↔ ∀ i j, x i = x j := by
  rw [sampleVariance_eq_prob_sampleVariance]
  exact ProbabilityTheory.sampleVariance_eq_zero_iff x

/-- For sample size at least `2`, the unbiased sample variance vanishes if and only if all
observations are equal. -/
theorem unbiasedSampleVariance_eq_zero_iff (hcard : 2 ≤ Fintype.card ι) (x : ι → ℝ) :
    unbiasedSampleVariance x = 0 ↔ ∀ i j, x i = x j := by
  rw [unbiasedSampleVariance_eq_prob_unbiasedSampleVariance]
  exact ProbabilityTheory.unbiasedSampleVariance_eq_zero_iff hcard x

/-- **Exact finite-sample expectation of `sampleVariance` under pairwise independence.** For
pairwise independent, identically distributed `L²` random variables `(X i)_{i ∈ ι}`,
`∫ ω, sampleVariance (fun i ↦ X i ω) ∂μ = ((|ι| - 1) / |ι|) * Var[X i₀; μ]`. -/
theorem expectation_sampleVariance [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (i₀ : ι) (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X i₀) μ μ) (hL2 : MemLp (X i₀) 2 μ) :
    ∫ ω, sampleVariance (fun i ↦ X i ω) ∂μ =
      ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) * Var[X i₀; μ] := by
  have hidentSq : ∀ i, IdentDistrib (fun ω ↦ X i ω * X i ω) (fun ω ↦ X i₀ ω * X i₀ ω) μ μ :=
    fun i ↦ (hident i).comp (measurable_id.mul measurable_id)
  have hsum := integral_sum_centered_mul i₀ hident hident hidentSq
    (fun i j hij ↦ hindep hij) hL2 hL2
  have hcov : cov[X i₀, X i₀; μ] = Var[X i₀; μ] :=
    covariance_self hL2.aestronglyMeasurable.aemeasurable
  simp_rw [sampleVariance_def, sq]
  rw [integral_const_mul, hsum, hcov]
  ring

/-- **Bessel unbiasedness of `unbiasedSampleVariance` under pairwise independence.** For pairwise
independent, identically distributed `L²` random variables `(X i)_{i ∈ ι}` with
`2 ≤ Fintype.card ι`, `∫ ω, unbiasedSampleVariance (fun i ↦ X i ω) ∂μ = Var[X i₀; μ]`. -/
theorem expectation_unbiasedSampleVariance [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} (hcard : 2 ≤ Fintype.card ι) (i₀ : ι)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X i₀) μ μ) (hL2 : MemLp (X i₀) 2 μ) :
    ∫ ω, unbiasedSampleVariance (fun i ↦ X i ω) ∂μ = Var[X i₀; μ] := by
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hn1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have hidentSq : ∀ i, IdentDistrib (fun ω ↦ X i ω * X i ω) (fun ω ↦ X i₀ ω * X i₀ ω) μ μ :=
    fun i ↦ (hident i).comp (measurable_id.mul measurable_id)
  have hsum := integral_sum_centered_mul i₀ hident hident hidentSq
    (fun i j hij ↦ hindep hij) hL2 hL2
  have hcov : cov[X i₀, X i₀; μ] = Var[X i₀; μ] :=
    covariance_self hL2.aestronglyMeasurable.aemeasurable
  simp_rw [unbiasedSampleVariance_def, sq]
  rw [integral_const_mul, hsum, hcov, ← mul_assoc, inv_mul_cancel₀ hn1, one_mul]

end SampleVariance

/-! ### 4. Sample Covariance Matrices -/

section SampleCovMatrix

variable {ι ι' κ κ' Ω : Type*} [Fintype ι] [Fintype ι']

/-- The biased (`n⁻¹`) finite-sample covariance matrix of a sample `x : ι → κ → ℝ` of vectors
indexed by `κ`. Evaluates to `0` when `ι` is empty. -/
def sampleCovMatrix (x : ι → κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun a b ↦
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (x i a - vecSampleMean x a) * (x i b - vecSampleMean x b)

/-- The Bessel-corrected (`(n - 1)⁻¹`) unbiased finite-sample covariance matrix of a sample
`x : ι → κ → ℝ`. Evaluates to `0` when `Fintype.card ι ≤ 1`. -/
def unbiasedSampleCovMatrix (x : ι → κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun a b ↦
    ((Fintype.card ι : ℝ) - 1)⁻¹ *
      ∑ i : ι, (x i a - vecSampleMean x a) * (x i b - vecSampleMean x b)

/-- Unfolding lemma for `sampleCovMatrix`. -/
lemma sampleCovMatrix_def (x : ι → κ → ℝ) :
    sampleCovMatrix x =
      Matrix.of fun a b ↦
        (Fintype.card ι : ℝ)⁻¹ *
          ∑ i : ι, (x i a - vecSampleMean x a) * (x i b - vecSampleMean x b) := by
  rfl

/-- Unfolding lemma for `unbiasedSampleCovMatrix`. -/
lemma unbiasedSampleCovMatrix_def (x : ι → κ → ℝ) :
    unbiasedSampleCovMatrix x =
      Matrix.of fun a b ↦
        ((Fintype.card ι : ℝ) - 1)⁻¹ *
          ∑ i : ι, (x i a - vecSampleMean x a) * (x i b - vecSampleMean x b) := by
  rfl

/-- Entrywise formula for `sampleCovMatrix`. -/
@[simp, grind =]
lemma sampleCovMatrix_apply (x : ι → κ → ℝ) (a b : κ) :
    sampleCovMatrix x a b =
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, (x i a - vecSampleMean x a) * (x i b - vecSampleMean x b) := by
  rfl

/-- Entrywise formula for `unbiasedSampleCovMatrix`. -/
@[simp, grind =]
lemma unbiasedSampleCovMatrix_apply (x : ι → κ → ℝ) (a b : κ) :
    unbiasedSampleCovMatrix x a b =
      ((Fintype.card ι : ℝ) - 1)⁻¹ *
        ∑ i : ι, (x i a - vecSampleMean x a) * (x i b - vecSampleMean x b) := by
  rfl

/-- The sample covariance matrix of an empty sample is zero. -/
@[simp, grind =]
lemma sampleCovMatrix_of_isEmpty [IsEmpty ι] (x : ι → κ → ℝ) :
    sampleCovMatrix x = 0 := by
  ext a b
  simp

/-- The unbiased sample covariance matrix of an empty sample is zero. -/
@[simp, grind =]
lemma unbiasedSampleCovMatrix_of_isEmpty [IsEmpty ι] (x : ι → κ → ℝ) :
    unbiasedSampleCovMatrix x = 0 := by
  ext a b
  simp

/-- The unbiased sample covariance matrix of a subsingleton sample is zero. -/
@[simp, grind =]
lemma unbiasedSampleCovMatrix_of_subsingleton [Subsingleton ι] (x : ι → κ → ℝ) :
    unbiasedSampleCovMatrix x = 0 := by
  ext a b
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · have hcard : Fintype.card ι = 1 := Fintype.card_eq_one_iff_nonempty_unique.mpr
      ⟨uniqueOfSubsingleton (Classical.arbitrary ι)⟩
    simp [hcard]

/-- Bessel scaling relation between `unbiasedSampleCovMatrix` and `sampleCovMatrix`. -/
theorem unbiasedSampleCovMatrix_eq_smul_sampleCovMatrix (x : ι → κ → ℝ) :
    unbiasedSampleCovMatrix x =
      ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) • sampleCovMatrix x := by
  rcases Nat.lt_or_ge (Fintype.card ι) 2 with hlt | hge
  · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [unbiasedSampleCovMatrix_of_subsingleton]
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp
    · have hcard : Fintype.card ι = 1 := Fintype.card_eq_one_iff_nonempty_unique.mpr
        ⟨uniqueOfSubsingleton (Classical.arbitrary ι)⟩
      simp [hcard]
  · ext a b
    have hn : (Fintype.card ι : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hge
      linarith
    simp only [unbiasedSampleCovMatrix_apply, Matrix.smul_apply, sampleCovMatrix_apply,
      smul_eq_mul]
    rw [← mul_assoc, div_mul_eq_mul_div, mul_inv_cancel₀ hn, one_div]

/-- Bridge identifying `sampleCovMatrix x` with `TauCeti.sampleSecondMoment` of the centered
sample `i ↦ x i - vecSampleMean x`. -/
theorem sampleCovMatrix_eq_sampleSecondMoment_centered (x : ι → κ → ℝ) :
    sampleCovMatrix x = TauCeti.sampleSecondMoment (fun i ↦ x i - vecSampleMean x) := by
  ext a b
  rw [sampleCovMatrix_apply, TauCeti.sampleSecondMoment_apply,
    TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]
  simp [Pi.sub_apply]

/-- Bridge identifying the `(a, b)` entry of `sampleCovMatrix x` with
`ProbabilityTheory.sampleCovariance` of coordinates `a` and `b`. -/
theorem sampleCovMatrix_apply_eq_prob_sampleCovariance (x : ι → κ → ℝ) (a b : κ) :
    sampleCovMatrix x a b =
      ProbabilityTheory.sampleCovariance (fun i ↦ x i a) (fun i ↦ x i b) := by
  rw [sampleCovMatrix_apply, ProbabilityTheory.sampleCovariance_def, div_eq_inv_mul]
  simp only [vecSampleMean_pi_apply, vecSampleMean_eq_prob_sampleMean]

/-- The diagonal entries of `sampleCovMatrix` are the coordinate sample variances. -/
theorem sampleCovMatrix_diag (x : ι → κ → ℝ) (a : κ) :
    sampleCovMatrix x a a = sampleVariance (fun i ↦ x i a) := by
  rw [sampleCovMatrix_apply, sampleVariance_def]
  simp [sq]

/-- The diagonal entries of `unbiasedSampleCovMatrix` are the unbiased coordinate sample variances.
-/
theorem unbiasedSampleCovMatrix_diag (x : ι → κ → ℝ) (a : κ) :
    unbiasedSampleCovMatrix x a a = unbiasedSampleVariance (fun i ↦ x i a) := by
  rw [unbiasedSampleCovMatrix_apply, unbiasedSampleVariance_def]
  simp [sq]

/-- `sampleCovMatrix` is symmetric. -/
theorem sampleCovMatrix_transpose (x : ι → κ → ℝ) :
    (sampleCovMatrix x)ᵀ = sampleCovMatrix x := by
  ext a b
  simp only [Matrix.transpose_apply, sampleCovMatrix_apply, mul_comm]

/-- `sampleCovMatrix` is Hermitian. -/
theorem isHermitian_sampleCovMatrix (x : ι → κ → ℝ) :
    (sampleCovMatrix x).IsHermitian := by
  rw [sampleCovMatrix_eq_sampleSecondMoment_centered]
  exact TauCeti.isHermitian_sampleSecondMoment _

/-- `unbiasedSampleCovMatrix` is symmetric. -/
theorem unbiasedSampleCovMatrix_transpose (x : ι → κ → ℝ) :
    (unbiasedSampleCovMatrix x)ᵀ = unbiasedSampleCovMatrix x := by
  rw [unbiasedSampleCovMatrix_eq_smul_sampleCovMatrix, Matrix.transpose_smul,
    sampleCovMatrix_transpose]

/-- `unbiasedSampleCovMatrix` is Hermitian. -/
theorem isHermitian_unbiasedSampleCovMatrix (x : ι → κ → ℝ) :
    (unbiasedSampleCovMatrix x).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact unbiasedSampleCovMatrix_transpose x

/-- Permutation invariance of `sampleCovMatrix`. -/
@[simp, grind =]
theorem sampleCovMatrix_comp_equiv (e : ι' ≃ ι) (x : ι → κ → ℝ) :
    sampleCovMatrix (x ∘ e) = sampleCovMatrix x := by
  ext a b
  rw [sampleCovMatrix_apply, sampleCovMatrix_apply, Fintype.card_congr e,
    vecSampleMean_comp_equiv]
  congr 1
  exact Fintype.sum_equiv e
    (fun i' ↦ (x (e i') a - vecSampleMean x a) * (x (e i') b - vecSampleMean x b))
    (fun i ↦ (x i a - vecSampleMean x a) * (x i b - vecSampleMean x b)) fun _ ↦ rfl

/-- Permutation invariance of `unbiasedSampleCovMatrix`. -/
@[simp, grind =]
theorem unbiasedSampleCovMatrix_comp_equiv (e : ι' ≃ ι) (x : ι → κ → ℝ) :
    unbiasedSampleCovMatrix (x ∘ e) = unbiasedSampleCovMatrix x := by
  rw [unbiasedSampleCovMatrix_eq_smul_sampleCovMatrix,
    unbiasedSampleCovMatrix_eq_smul_sampleCovMatrix, Fintype.card_congr e,
    sampleCovMatrix_comp_equiv]

/-- Translation invariance of `sampleCovMatrix` for nonempty samples. -/
theorem sampleCovMatrix_add_const [Nonempty ι] (x : ι → κ → ℝ) (c : κ → ℝ) :
    sampleCovMatrix (fun i ↦ x i + c) = sampleCovMatrix x := by
  ext a b
  simp [sampleCovMatrix_apply, vecSampleMean_add_const, Pi.add_apply]

/-- Translation invariance of `unbiasedSampleCovMatrix` for nonempty samples. -/
theorem unbiasedSampleCovMatrix_add_const [Nonempty ι] (x : ι → κ → ℝ) (c : κ → ℝ) :
    unbiasedSampleCovMatrix (fun i ↦ x i + c) = unbiasedSampleCovMatrix x := by
  rw [unbiasedSampleCovMatrix_eq_smul_sampleCovMatrix,
    unbiasedSampleCovMatrix_eq_smul_sampleCovMatrix, sampleCovMatrix_add_const]

/-- **Linear congruence for `sampleCovMatrix`.** Under a linear map `A : Matrix κ' κ ℝ`,
`sampleCovMatrix (fun i ↦ A.mulVec (x i)) = A * sampleCovMatrix x * Aᵀ`. -/
theorem sampleCovMatrix_mulVec [Fintype κ] (A : Matrix κ' κ ℝ) (x : ι → κ → ℝ) :
    sampleCovMatrix (fun i ↦ A.mulVec (x i)) = A * sampleCovMatrix x * Aᵀ := by
  have hmean : vecSampleMean (fun i ↦ A.mulVec (x i)) = A.mulVec (vecSampleMean x) :=
    vecSampleMean_map A.mulVecLin x
  ext a b
  rw [sampleCovMatrix_apply, hmean, Matrix.mul_apply]
  have hcenter : ∀ i : ι, ∀ r : κ',
      A.mulVec (x i) r - A.mulVec (vecSampleMean x) r =
        ∑ k : κ, A r k * (x i k - vecSampleMean x k) := fun i r ↦ by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
  simp_rw [hcenter, Finset.sum_mul, Finset.mul_sum]
  calc
    ∑ i : ι, ∑ k : κ, ∑ l : κ,
        (Fintype.card ι : ℝ)⁻¹ *
          (A a k * (x i k - vecSampleMean x k) * (A b l * (x i l - vecSampleMean x l)))
      = ∑ k : κ, ∑ i : ι, ∑ l : κ,
          (Fintype.card ι : ℝ)⁻¹ *
            (A a k * (x i k - vecSampleMean x k) * (A b l * (x i l - vecSampleMean x l))) :=
        Finset.sum_comm
    _ = ∑ k : κ, ∑ l : κ, ∑ i : ι,
          (Fintype.card ι : ℝ)⁻¹ *
            (A a k * (x i k - vecSampleMean x k) * (A b l * (x i l - vecSampleMean x l))) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ l : κ, ∑ k : κ, ∑ i : ι,
          (Fintype.card ι : ℝ)⁻¹ *
            (A a k * (x i k - vecSampleMean x k) * (A b l * (x i l - vecSampleMean x l))) :=
        Finset.sum_comm
    _ = ∑ l : κ, (A * sampleCovMatrix x) a l * Aᵀ l b := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [sampleCovMatrix_apply]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

/-- **Linear congruence for `unbiasedSampleCovMatrix`.** Under a linear map `A : Matrix κ' κ ℝ`,
`unbiasedSampleCovMatrix (fun i ↦ A.mulVec (x i)) = A * unbiasedSampleCovMatrix x * Aᵀ`. -/
theorem unbiasedSampleCovMatrix_mulVec [Fintype κ] (A : Matrix κ' κ ℝ) (x : ι → κ → ℝ) :
    unbiasedSampleCovMatrix (fun i ↦ A.mulVec (x i)) = A * unbiasedSampleCovMatrix x * Aᵀ := by
  rw [unbiasedSampleCovMatrix_eq_smul_sampleCovMatrix,
    unbiasedSampleCovMatrix_eq_smul_sampleCovMatrix, sampleCovMatrix_mulVec,
    Matrix.mul_smul, Matrix.smul_mul]

/-- **Quadratic-form identity for `sampleCovMatrix`.** The quadratic form
`v ⬝ᵥ (sampleCovMatrix x).mulVec v` equals the sample variance of the projected scalar sample
`i ↦ v ⬝ᵥ x i`. -/
theorem dotProduct_mulVec_sampleCovMatrix [Fintype κ] (x : ι → κ → ℝ) (v : κ → ℝ) :
    v ⬝ᵥ (sampleCovMatrix x).mulVec v = sampleVariance (fun i ↦ v ⬝ᵥ x i) := by
  have hmean : vecSampleMean (fun i ↦ v ⬝ᵥ x i) = v ⬝ᵥ vecSampleMean x := by
    let φ : (κ → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ v ⬝ᵥ u
        map_add' := fun u w ↦ dotProduct_add v u w
        map_smul' := fun r u ↦ by simp [dotProduct_smul] }
    exact vecSampleMean_map φ x
  rw [sampleVariance_def, hmean]
  have hcenter : ∀ i : ι,
      v ⬝ᵥ x i - v ⬝ᵥ vecSampleMean x = ∑ a : κ, v a * (x i a - vecSampleMean x a) := fun i ↦ by
    simp only [dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
  simp_rw [hcenter, sq, Finset.sum_mul, Finset.mul_sum]
  symm
  calc
    ∑ i : ι, ∑ a : κ, ∑ b : κ,
        (Fintype.card ι : ℝ)⁻¹ *
          (v a * (x i a - vecSampleMean x a) * (v b * (x i b - vecSampleMean x b)))
      = ∑ a : κ, ∑ i : ι, ∑ b : κ,
          (Fintype.card ι : ℝ)⁻¹ *
            (v a * (x i a - vecSampleMean x a) * (v b * (x i b - vecSampleMean x b))) :=
        Finset.sum_comm
    _ = ∑ a : κ, ∑ b : κ, ∑ i : ι,
          (Fintype.card ι : ℝ)⁻¹ *
            (v a * (x i a - vecSampleMean x a) * (v b * (x i b - vecSampleMean x b))) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = v ⬝ᵥ (sampleCovMatrix x).mulVec v := by
        simp only [dotProduct, Matrix.mulVec, sampleCovMatrix_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

/-- **Quadratic-form identity for `unbiasedSampleCovMatrix`.** The quadratic form
`v ⬝ᵥ (unbiasedSampleCovMatrix x).mulVec v` equals the unbiased sample variance of `i ↦ v ⬝ᵥ x i`.
-/
theorem dotProduct_mulVec_unbiasedSampleCovMatrix [Fintype κ] (x : ι → κ → ℝ) (v : κ → ℝ) :
    v ⬝ᵥ (unbiasedSampleCovMatrix x).mulVec v = unbiasedSampleVariance (fun i ↦ v ⬝ᵥ x i) := by
  rw [unbiasedSampleCovMatrix_eq_smul_sampleCovMatrix, Matrix.smul_mulVec, dotProduct_smul,
    dotProduct_mulVec_sampleCovMatrix, unbiasedSampleVariance_eq_div_mul_sampleVariance,
    smul_eq_mul]

/-- The biased sample covariance matrix is positive semidefinite. -/
theorem posSemidef_sampleCovMatrix [Finite κ] (x : ι → κ → ℝ) :
    (sampleCovMatrix x).PosSemidef := by
  rw [sampleCovMatrix_eq_sampleSecondMoment_centered]
  exact TauCeti.posSemidef_sampleSecondMoment _

/-- The unbiased sample covariance matrix is positive semidefinite. -/
theorem posSemidef_unbiasedSampleCovMatrix [Finite κ] (x : ι → κ → ℝ) :
    (unbiasedSampleCovMatrix x).PosSemidef := by
  rcases Nat.lt_or_ge (Fintype.card ι) 2 with hlt | hge
  · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [unbiasedSampleCovMatrix_of_subsingleton]
    exact Matrix.PosSemidef.zero
  · have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hge
    have hn : (Fintype.card ι : ℝ) ≠ 0 := by linarith
    have hcoeff : 0 ≤ (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) :=
      div_nonneg (by linarith) (by linarith)
    set c : ℝ := Real.sqrt ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1))
    have hc2 : c * c = (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) :=
      Real.mul_self_sqrt hcoeff
    have heq : unbiasedSampleCovMatrix x =
        TauCeti.sampleSecondMoment (fun i ↦ c • (x i - vecSampleMean x)) := by
      ext a b
      rw [unbiasedSampleCovMatrix_apply, TauCeti.sampleSecondMoment_apply]
      simp only [TauCeti.finiteMean_def, Finset.centerMass, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, one_mul, star_trivial, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      calc
        ((Fintype.card ι : ℝ) - 1)⁻¹ *
            ∑ i : ι, (x i a - vecSampleMean x a) * (x i b - vecSampleMean x b)
          = (Fintype.card ι : ℝ)⁻¹ * (c * c) *
              ∑ i : ι, (x i a - vecSampleMean x a) * (x i b - vecSampleMean x b) := by
            rw [hc2]
            field_simp [hn]
        _ = (Fintype.card ι : ℝ)⁻¹ *
              ∑ i : ι, (c * (x i a - vecSampleMean x a)) * (c * (x i b - vecSampleMean x b)) := by
            rw [mul_assoc, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
    rw [heq]
    exact TauCeti.posSemidef_sampleSecondMoment _

/-- The trace of `sampleCovMatrix` equals the mean squared Euclidean norm of the centered sample. -/
theorem trace_sampleCovMatrix [Fintype κ] (x : ι → κ → ℝ) :
    (sampleCovMatrix x).trace =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ a : κ, (x i a - vecSampleMean x a) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, sampleCovMatrix_apply, ← sq, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

/-- **Exact finite-sample entrywise expectation of `sampleCovMatrix` under pairwise independence.**
For pairwise independent, identically distributed random vectors `X : ι → Ω → κ → ℝ` whose
coordinates `a` and `b` lie in `L²(μ)`,
`∫ ω, sampleCovMatrix (fun i ↦ X i ω) a b ∂μ = ((|ι| - 1) / |ι|) * cov[X i₀ · a, X i₀ · b; μ]`. -/
theorem expectation_sampleCovMatrix_apply [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → κ → ℝ} (i₀ : ι)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X i₀) μ μ) (a b : κ)
    (hL2a : MemLp (fun ω ↦ X i₀ ω a) 2 μ) (hL2b : MemLp (fun ω ↦ X i₀ ω b) 2 μ) :
    ∫ ω, sampleCovMatrix (fun i ↦ X i ω) a b ∂μ =
      ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) *
        cov[fun ω ↦ X i₀ ω a, fun ω ↦ X i₀ ω b; μ] := by
  have hidentA : ∀ i, IdentDistrib (fun ω ↦ X i ω a) (fun ω ↦ X i₀ ω a) μ μ :=
    fun i ↦ (hident i).comp (measurable_pi_apply a)
  have hidentB : ∀ i, IdentDistrib (fun ω ↦ X i ω b) (fun ω ↦ X i₀ ω b) μ μ :=
    fun i ↦ (hident i).comp (measurable_pi_apply b)
  have hidentAB : ∀ i,
      IdentDistrib (fun ω ↦ X i ω a * X i ω b) (fun ω ↦ X i₀ ω a * X i₀ ω b) μ μ :=
    fun i ↦ (hident i).comp ((measurable_pi_apply a).mul (measurable_pi_apply b))
  have hindepAB : ∀ i j, i ≠ j →
      IndepFun (fun ω ↦ X i ω a) (fun ω ↦ X j ω b) μ :=
    fun i j hij ↦ (hindep hij).comp (measurable_pi_apply a) (measurable_pi_apply b)
  have hsum := integral_sum_centered_mul i₀ hidentA hidentB hidentAB hindepAB hL2a hL2b
  simp_rw [sampleCovMatrix_apply, vecSampleMean_pi_apply]
  rw [integral_const_mul, hsum]
  ring

/-- **Bessel unbiasedness of `unbiasedSampleCovMatrix` under pairwise independence.** For pairwise
independent, identically distributed random vectors `X : ι → Ω → κ → ℝ` with `2 ≤ Fintype.card ι`
whose coordinates `a` and `b` lie in `L²(μ)`,
`∫ ω, unbiasedSampleCovMatrix (fun i ↦ X i ω) a b ∂μ = cov[X i₀ · a, X i₀ · b; μ]`. -/
theorem expectation_unbiasedSampleCovMatrix_apply [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → κ → ℝ} (hcard : 2 ≤ Fintype.card ι) (i₀ : ι)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X i₀) μ μ) (a b : κ)
    (hL2a : MemLp (fun ω ↦ X i₀ ω a) 2 μ) (hL2b : MemLp (fun ω ↦ X i₀ ω b) 2 μ) :
    ∫ ω, unbiasedSampleCovMatrix (fun i ↦ X i ω) a b ∂μ =
      cov[fun ω ↦ X i₀ ω a, fun ω ↦ X i₀ ω b; μ] := by
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hn1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have hidentA : ∀ i, IdentDistrib (fun ω ↦ X i ω a) (fun ω ↦ X i₀ ω a) μ μ :=
    fun i ↦ (hident i).comp (measurable_pi_apply a)
  have hidentB : ∀ i, IdentDistrib (fun ω ↦ X i ω b) (fun ω ↦ X i₀ ω b) μ μ :=
    fun i ↦ (hident i).comp (measurable_pi_apply b)
  have hidentAB : ∀ i,
      IdentDistrib (fun ω ↦ X i ω a * X i ω b) (fun ω ↦ X i₀ ω a * X i₀ ω b) μ μ :=
    fun i ↦ (hident i).comp ((measurable_pi_apply a).mul (measurable_pi_apply b))
  have hindepAB : ∀ i j, i ≠ j →
      IndepFun (fun ω ↦ X i ω a) (fun ω ↦ X j ω b) μ :=
    fun i j hij ↦ (hindep hij).comp (measurable_pi_apply a) (measurable_pi_apply b)
  have hsum := integral_sum_centered_mul i₀ hidentA hidentB hidentAB hindepAB hL2a hL2b
  simp_rw [unbiasedSampleCovMatrix_apply, vecSampleMean_pi_apply]
  rw [integral_const_mul, hsum, ← mul_assoc, inv_mul_cancel₀ hn1, one_mul]

end SampleCovMatrix

/-! ### 5. Non-Degenerate Bivariate Witness -/

-- Non-degenerate bivariate witness on `![![1, 2], ![3, 4], ![5, 10]] : Fin 3 → Fin 2 → ℝ`
-- verifying exact values of `vecSampleMean`, `sampleVariance`, `unbiasedSampleVariance`,
-- `sampleCovMatrix`, `unbiasedSampleCovMatrix` (including strictly positive off-diagonal
-- covariance), and positive semidefiniteness.
example :
    ∃ x : Fin 3 → Fin 2 → ℝ,
      vecSampleMean x = ![3, 16 / 3] ∧
      sampleVariance (fun i ↦ x i 0) = 8 / 3 ∧
      unbiasedSampleVariance (fun i ↦ x i 0) = 4 ∧
      sampleCovMatrix x = ![![8 / 3, 16 / 3], ![16 / 3, 104 / 9]] ∧
      unbiasedSampleCovMatrix x = ![![4, 8], ![8, 52 / 3]] ∧
      0 < sampleCovMatrix x 0 1 ∧
      0 < unbiasedSampleCovMatrix x 0 1 ∧
      (sampleCovMatrix x).PosSemidef ∧
      (unbiasedSampleCovMatrix x).PosSemidef := by
  let x : Fin 3 → Fin 2 → ℝ := ![![1, 2], ![3, 4], ![5, 10]]
  have hmean : vecSampleMean x = ![3, 16 / 3] := by
    ext a
    fin_cases a <;>
      simp [x, vecSampleMean_def, Fin.sum_univ_three] <;> norm_num
  have hcov : sampleCovMatrix x = ![![8 / 3, 16 / 3], ![16 / 3, 104 / 9]] := by
    ext a b
    rw [sampleCovMatrix_apply, hmean]
    fin_cases a <;> fin_cases b <;>
      simp [x, Fin.sum_univ_three] <;> norm_num
  have hucov : unbiasedSampleCovMatrix x = ![![4, 8], ![8, 52 / 3]] := by
    ext a b
    rw [unbiasedSampleCovMatrix_apply, hmean]
    fin_cases a <;> fin_cases b <;>
      simp [x, Fin.sum_univ_three] <;> norm_num
  refine ⟨x, hmean, ?_, ?_, hcov, hucov, ?_, ?_, posSemidef_sampleCovMatrix x,
    posSemidef_unbiasedSampleCovMatrix x⟩
  · rw [← sampleCovMatrix_diag, hcov]
    norm_num
  · rw [← unbiasedSampleCovMatrix_diag, hucov]
    norm_num
  · rw [hcov]
    norm_num
  · rw [hucov]
    norm_num

end PaperLib.Statistics
