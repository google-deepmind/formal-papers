module

public import PaperLib.InformationTheory.KullbackLeibler.ChiSqTensorization
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification

import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments

/-!
# Product Power Form and Normalized Total-Variation Bounds for Pearson Chi-Squared

This module provides argument-order and normalized total-variation (`ProbabilityTheory.probTvDist`)
corollaries of `PaperLib.InformationTheory.KullbackLeibler.ChiSqTensorization` for Pearson
$\chi^2$-divergence `InformationTheory.chiSqDiv`, including $n$-sample testing affinity lower
bounds `1 / 2 ≤ 1 - probTvDist`.

## Main declarations

* `InformationTheory.chiSqDiv_pi_const_add_one`: multiplicative tensorization of $1 + \chi^2$ for
  $n$-fold product probability measures.
* `InformationTheory.probTvDist_le_half_sqrt_chiSqDiv`,
  `InformationTheory.one_sub_probTvDist_ge_half_of_chiSqDiv_le_one`,
  `InformationTheory.one_sub_probTvDist_pi_const_ge_half`: Cauchy–Schwarz total-variation bounds and
  $n$-sample testing affinity lower bounds `1 / 2 ≤ 1 - probTvDist`.

## References

* Jyotishka Ray Choudhury, Kabir Aladin Verchand, Richard J. Samworth, Ashwin Pananjady,
  *Assumption-lean logistic regression with missing covariates*, arXiv:2610.07292 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InformationTheory

section ProductAndTotalVariation

variable {α : Type*} [MeasurableSpace α]

/-- Multiplicative tensorization of $1 + \chi^2$ for $n$-fold product probability measures. -/
theorem chiSqDiv_pi_const_add_one (n : ℕ) (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    chiSqDiv (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν) + 1 =
      (chiSqDiv μ ν + 1) ^ n :=
  chiSqDiv_pi_const μ ν n

/-- Cauchy–Schwarz bound on normalized total-variation distance via Pearson $\chi^2$-divergence. -/
theorem probTvDist_le_half_sqrt_chiSqDiv (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hχ : chiSqDiv μ ν ≠ ⊤) :
    probTvDist μ ν ≤ (1 / 2 : ℝ) * Real.sqrt (chiSqDiv μ ν).toReal := by
  rw [probTvDist_def]
  exact mul_le_mul_of_nonneg_left (tvDist_le_sqrt_chiSqDiv hχ) (by norm_num)

/-- When $\chi^2(\mu \Vert \nu) \le 1$, the normalized total-variation distance is at most $1 / 2$
and the testing affinity `1 - probTvDist μ ν` is at least $1 / 2$. -/
theorem one_sub_probTvDist_ge_half_of_chiSqDiv_le_one (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hχ : chiSqDiv μ ν ≤ ENNReal.ofReal 1) :
    probTvDist μ ν ≤ 1 / 2 ∧ 1 / 2 ≤ 1 - probTvDist μ ν := by
  have hfin : chiSqDiv μ ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hχ
  have htr : (chiSqDiv μ ν).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hχ
  have htv : probTvDist μ ν ≤ 1 / 2 := (probTvDist_le_half_sqrt_chiSqDiv μ ν hfin).trans <|
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htr) (by positivity)).trans_eq (by simp)
  exact ⟨htv, by linarith⟩

/-- Product-measure total-variation attenuation under bounded single-sample $\chi^2$-divergence. -/
theorem one_sub_probTvDist_pi_const_ge_half (n : ℕ) (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ} (hc : 0 ≤ c) (hχ : chiSqDiv μ ν ≤ ENNReal.ofReal c)
    (hnc : (n : ℝ) * c ≤ Real.log 2) :
    probTvDist (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν) ≤ 1 / 2 ∧
      1 / 2 ≤ 1 - probTvDist (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν) := by
  refine one_sub_probTvDist_ge_half_of_chiSqDiv_le_one _ _
    ((chiSqDiv_pi_const_le_exp_sub_one n μ ν hc hχ).trans (ENNReal.ofReal_le_ofReal ?_))
  linarith [(Real.exp_le_exp.mpr hnc).trans_eq (Real.exp_log zero_lt_two)]

end ProductAndTotalVariation

section Witness

/-- Concrete non-degenerate witness on `Bool`: for `μ = Ber(3/4)` and `ν = Ber(1/2)`, the
single-sample Pearson $\chi^2$-divergence equals `1 / 4 > 0`, the two-sample product divergence
satisfies `chiSqDiv (μ^⊗2) (ν^⊗2) + 1 = (5 / 4) ^ 2`, and `1 / 2 ≤ 1 - probTvDist (μ^⊗2) (ν^⊗2)`.
-/
example :
    ∃ (μ ν : Measure Bool),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      chiSqDiv μ ν = ENNReal.ofReal (1 / 4) ∧
      chiSqDiv (Measure.pi fun _ : Fin 2 ↦ μ) (Measure.pi fun _ : Fin 2 ↦ ν) + 1 =
        (ENNReal.ofReal (1 / 4) + 1) ^ 2 ∧
      1 / 2 ≤ 1 - probTvDist (Measure.pi fun _ : Fin 2 ↦ μ) (Measure.pi fun _ : Fin 2 ↦ ν) := by
  let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ := bernoulliMeasure true false p
  let ν := bernoulliMeasure true false q
  have hχ : chiSqDiv μ ν = ENNReal.ofReal (1 / 4) := by
    rw [chiSqDiv_bernoulliMeasure_of_pos_of_lt_one p (by norm_num [q]) (by norm_num [q])]
    congr 1; norm_num [p, q]
  have hlog2 : (2 : ℝ) * (1 / 4 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have hinv : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  refine ⟨μ, ν, inferInstance, inferInstance, hχ, ?_, ?_⟩
  · rw [chiSqDiv_pi_const_add_one 2 μ ν, hχ]
  · exact (one_sub_probTvDist_pi_const_ge_half 2 μ ν (by norm_num : (0 : ℝ) ≤ 1 / 4) hχ.le hlog2).2

end Witness

end InformationTheory
