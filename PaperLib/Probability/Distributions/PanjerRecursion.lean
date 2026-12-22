/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import Mathlib.Analysis.PSeries
import TauCeti.MeasureTheory.Group.Convolution.Nat
import TauCeti.MeasureTheory.Integral.Bind

/-!
# The Sundt–Jewell $(a, b, 0)$ Class and Panjer's Compound Recursion

This module develops the two-parameter Sundt–Jewell $(a, b, 0)$ count recurrence class on
`Measure ℕ` and Panjer's finite triangular recursion for compound count distributions under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.ProbabilityTheory.IsPanjerABZero`: membership of a measure on `ℕ` in the $(a, b, 0)$
  count recurrence class `(k + 1) * μ.real {k + 1} = (a * (k + 1) + b) * μ.real {k}` for all
  `k : ℕ`.
- `PaperLib.ProbabilityTheory.compoundCountMeasure`: the compound count law
  `ν.bind ξ.convolutionPower` mixing additive convolution powers of a jump measure `ξ` on `ℕ`
  against a primary count law `ν`.
- `PaperLib.ProbabilityTheory.panjerSeq`, `PaperLib.ProbabilityTheory.panjerSeq_zero`,
  `PaperLib.ProbabilityTheory.panjerSeq_succ`,
  `PaperLib.ProbabilityTheory.panjerSeq_succ_of_ne_zero`,
  `PaperLib.ProbabilityTheory.panjerSeq_succ_of_eq_zero`: recursive Panjer sequence operator and
  its base/inductive recurrence identities.
- `PaperLib.ProbabilityTheory.IsPanjerABZero.measureReal_singleton_eq_mul_prod`,
  `PaperLib.ProbabilityTheory.IsPanjerABZero.factorial_mul_measureReal_singleton_eq_mul_prod`,
  `PaperLib.ProbabilityTheory.IsPanjerABZero.eq_zero_of_measureReal_zero_eq_zero`,
  `PaperLib.ProbabilityTheory.IsPanjerABZero.measureReal_zero_pos`,
  `PaperLib.ProbabilityTheory.IsPanjerABZero.eq_dirac_zero_tfae`,
  `PaperLib.ProbabilityTheory.eq_of_isPanjerABZero`: rising-ratio product, zero-atom
  rigidity/positivity, degenerate-Dirac TFAE characterization, and uniqueness of $(a, b, 0)$ laws.
- `PaperLib.ProbabilityTheory.isPanjerABZero_dirac_zero`,
  `PaperLib.ProbabilityTheory.isPanjerABZero_dirac_zero_zero`,
  `PaperLib.ProbabilityTheory.isPanjerABZero_poissonMeasure`,
  `PaperLib.ProbabilityTheory.isPanjerABZero_binomial`,
  `PaperLib.ProbabilityTheory.isPanjerABZero_negativeBinomialMeasure`: canonical $(a, b, 0)$
  membership for `Measure.dirac 0`, `ProbabilityTheory.poissonMeasure`,
  `ProbabilityTheory.binomial`, and `TauCeti.Probability.negativeBinomialMeasure`.
- `PaperLib.ProbabilityTheory.IsPanjerABZero.add_nonneg`,
  `PaperLib.ProbabilityTheory.IsPanjerABZero.eq_dirac_zero_of_add_eq_zero`,
  `PaperLib.ProbabilityTheory.IsPanjerABZero.eq_poissonMeasure_of_eq_zero`,
  `PaperLib.ProbabilityTheory.isPanjerABZero_zero_left_iff`,
  `PaperLib.ProbabilityTheory.IsPanjerABZero.existsUnique_nat_of_neg`,
  `PaperLib.ProbabilityTheory.IsPanjerABZero.eq_binomial_of_neg`,
  `PaperLib.ProbabilityTheory.IsPanjerABZero.lt_one_of_pos`,
  `PaperLib.ProbabilityTheory.IsPanjerABZero.lt_one_of_ne_dirac_zero`,
  `PaperLib.ProbabilityTheory.IsPanjerABZero.eq_negativeBinomialMeasure_of_pos`,
  `PaperLib.ProbabilityTheory.exists_isPanjerABZero_iff`: Sundt–Jewell four-family classification.
- `PaperLib.ProbabilityTheory.compoundCountMeasure_real_singleton_zero`,
  `PaperLib.ProbabilityTheory.compoundCountMeasure_real_singleton_zero_of_zero`,
  `PaperLib.ProbabilityTheory.mul_convolutionPower_succ_real_singleton`,
  `PaperLib.ProbabilityTheory.mul_one_sub_mul_compoundCountMeasure_real_singleton`,
  `PaperLib.ProbabilityTheory.one_sub_mul_measureReal_zero_pos`,
  `PaperLib.ProbabilityTheory.compoundCountMeasure_real_singleton_of_mul_lt_one`,
  `PaperLib.ProbabilityTheory.compoundCountMeasure_real_singleton_of_lt_one`,
  `PaperLib.ProbabilityTheory.compoundCountMeasure_real_singleton_eq_panjerSeq_of_mul_lt_one`,
  `PaperLib.ProbabilityTheory.compoundCountMeasure_real_singleton_eq_panjerSeq`,
  `PaperLib.ProbabilityTheory.compoundCountMeasure_real_singleton_eq_panjerSeq_of_ne_dirac_zero`,
  `PaperLib.ProbabilityTheory.compoundCountMeasure_real_singleton_of_zero`,
  `PaperLib.ProbabilityTheory.compoundPoissonMeasure_real_singleton_zero`,
  `PaperLib.ProbabilityTheory.mul_compoundPoissonMeasure_real_singleton`,
  `PaperLib.ProbabilityTheory.compoundPoissonMeasure_real_singleton_eq_sum`: Panjer compound
  recursions, agreement with `panjerSeq`, and compound Poisson specializations.

## References

- Harry H. Panjer, "Recursive Evaluation of a Family of Compound Distributions", *ASTIN Bulletin*
  12 (1981), no. 1, 22–26. DOI: `10.1017/s0515036100006796`.
- Bjørn Sundt and William S. Jewell, "Further Results on Recursive Evaluation of Compound
  Distributions", *ASTIN Bulletin* 12 (1981), no. 1, 27–39. DOI: `10.1017/s0515036100006802`.
- Stuart A. Klugman, Harry H. Panjer, and Gordon E. Willmot, *Loss Models: From Data to Decisions*,
  Wiley, 2008. DOI: `10.1002/9780470391341`.
- Norman L. Johnson, Adrienne W. Kemp, and Samuel Kotz, *Univariate Discrete Distributions*,
  Wiley, 2005. DOI: `10.1002/0471715816`.
* Spyridon M. Tzaninis, Apostolos Bozikas, *Extensions of Panjer's recursion for mixed compound
  distributions*, arXiv:2406.17726 (2024) (source licensed under CC BY 4.0).
-/

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal unitInterval

namespace PaperLib.ProbabilityTheory

/-! ### Private measure and convolution helpers -/

private lemma hasSum_measureReal_singleton (μ : Measure ℕ) [IsFiniteMeasure μ] :
    HasSum (fun k : ℕ ↦ μ.real {k}) (μ.real Set.univ) := by
  simpa only [TauCeti.Probability.pgf_one, one_pow, mul_one] using
    TauCeti.Probability.hasSum_pgf μ (t := 1) (by norm_num)

private lemma measureReal_le_one_nat (μ : Measure ℕ) [IsProbabilityMeasure μ] (s : Set ℕ) :
    μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

private lemma conv_real_singleton_nat (μ ν : Measure ℕ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (m : ℕ) :
    (μ ∗ ν).real {m} = ∑ j ∈ Finset.range (m + 1), μ.real {j} * ν.real {m - j} := by
  rw [measureReal_def, Measure.conv_apply_singleton_nat,
    ENNReal.toReal_sum (fun _ _ ↦ by finiteness)]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

private lemma convolutionPower_real_singleton_zero (ξ : Measure ℕ) [IsProbabilityMeasure ξ]
    (n : ℕ) :
    (ξ.convolutionPower n).real {0} = ξ.real {0} ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Measure.convolutionPower_succ, conv_real_singleton_nat, Finset.sum_range_one, ih, pow_succ]

public section

/-! ### Definition of the $(a, b, 0)$ recurrence class, compound count laws, and Panjer sequence -/

/-- A measure `μ` on `ℕ` belongs to the Sundt–Jewell $(a, b, 0)$ count recurrence class with
parameters `a, b : ℝ` if its real singleton masses satisfy the polynomial adjacent-mass identity
`(k + 1) * μ.real {k + 1} = (a * (k + 1) + b) * μ.real {k}` for every `k : ℕ`. -/
@[expose]
def IsPanjerABZero (μ : Measure ℕ) (a b : ℝ) : Prop :=
  ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * μ.real {k + 1} = (a * ((k + 1 : ℕ) : ℝ) + b) * μ.real {k}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsPanjerABZero`. -/
lemma isPanjerABZero_def (μ : Measure ℕ) (a b : ℝ) :
    IsPanjerABZero μ a b =
      ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * μ.real {k + 1} = (a * ((k + 1 : ℕ) : ℝ) + b) * μ.real {k} :=
  rfl

/-- Logical characterization of `PaperLib.ProbabilityTheory.IsPanjerABZero` via the first-order
ratio recurrence on singleton masses. -/
lemma isPanjerABZero_iff {μ : Measure ℕ} {a b : ℝ} :
    IsPanjerABZero μ a b ↔
      ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * μ.real {k + 1} = (a * ((k + 1 : ℕ) : ℝ) + b) * μ.real {k} :=
  Iff.rfl

/-- The compound count measure on `ℕ` formed by mixing the additive convolution powers
`ξ.convolutionPower n` of a jump measure `ξ` against a primary count measure `ν`. -/
@[expose]
noncomputable def compoundCountMeasure (ν ξ : Measure ℕ) : Measure ℕ :=
  ν.bind ξ.convolutionPower

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.compoundCountMeasure`. -/
lemma compoundCountMeasure_def (ν ξ : Measure ℕ) :
    compoundCountMeasure ν ξ = ν.bind ξ.convolutionPower :=
  rfl

/-- Compounding against the zero primary count measure yields the zero measure. -/
@[simp]
lemma compoundCountMeasure_zero_left (ξ : Measure ℕ) :
    compoundCountMeasure 0 ξ = 0 := by
  simp [compoundCountMeasure]

/-- Compounding against `Measure.dirac 0` yields `Measure.dirac 0` for any jump measure. -/
@[simp]
lemma compoundCountMeasure_dirac_zero_left (ξ : Measure ℕ) :
    compoundCountMeasure (Measure.dirac 0) ξ = Measure.dirac 0 := by
  rw [compoundCountMeasure, Measure.dirac_bind .of_discrete, Measure.convolutionPower_zero]

/-- Compounding any probability count measure against the zero-jump law `Measure.dirac 0` yields
`Measure.dirac 0`. -/
@[simp]
lemma compoundCountMeasure_dirac_zero_right (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    compoundCountMeasure ν (Measure.dirac 0) = Measure.dirac 0 := by
  rw [compoundCountMeasure,
    Measure.bind_congr_right (ae_of_all _ fun n ↦ Measure.convolutionPower_dirac_zero (α := ℕ) n)]
  simp

/-- Mixing convolution powers of a probability jump measure against a primary probability count
measure yields a probability measure on `ℕ`. -/
instance isProbabilityMeasure_compoundCountMeasure (ν ξ : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] :
    IsProbabilityMeasure (compoundCountMeasure ν ξ) := by
  rw [compoundCountMeasure]
  exact MeasureTheory.isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
    (ae_of_all _ fun _ ↦ inferInstance)

/-- Compounding against a Poisson primary count law recovers `compoundPoissonMeasure`. -/
@[simp]
lemma compoundCountMeasure_poissonMeasure_eq (r : ℝ≥0) (ξ : Measure ℕ) :
    compoundCountMeasure (poissonMeasure r) ξ =
      TauCeti.Probability.compoundPoissonMeasure r ξ := by
  rw [compoundCountMeasure, TauCeti.Probability.compoundPoissonMeasure_def]

/-- Recursive Panjer sequence `g : ℕ → ℝ` with parameters `(a, b)`, severity mass sequence
`f : ℕ → ℝ`, and initial atom `g₀ : ℝ`, defined by `g 0 = g₀` and, for `k ≥ 1`,
`g k = (1 - a * f 0)⁻¹ * ∑ j ∈ Finset.Icc 1 k, (a + b * j / k) * f j * g (k - j)` when
`1 - a * f 0 ≠ 0` (and `0` when `1 - a * f 0 = 0`). -/
@[expose]
noncomputable def panjerSeq (a b : ℝ) (f : ℕ → ℝ) (g₀ : ℝ) : ℕ → ℝ
  | 0 => g₀
  | k + 1 =>
    if 1 - a * f 0 = 0 then 0
    else (1 / (1 - a * f 0)) *
      ∑ j ∈ Finset.Icc 1 (k + 1),
        (a + b * (j : ℝ) / ((k + 1 : ℕ) : ℝ)) * f j *
          (if _ : 1 ≤ j then panjerSeq a b f g₀ (k + 1 - j) else 0)
termination_by k => k
decreasing_by omega

/-- Initial value of `PaperLib.ProbabilityTheory.panjerSeq` at `0`. -/
@[simp]
theorem panjerSeq_zero (a b : ℝ) (f : ℕ → ℝ) (g₀ : ℝ) :
    panjerSeq a b f g₀ 0 = g₀ := by
  simp [panjerSeq]

/-- Recursive step of `PaperLib.ProbabilityTheory.panjerSeq` at `k + 1`. -/
theorem panjerSeq_succ (a b : ℝ) (f : ℕ → ℝ) (g₀ : ℝ) (k : ℕ) :
    panjerSeq a b f g₀ (k + 1) =
      if 1 - a * f 0 = 0 then 0
      else (1 / (1 - a * f 0)) *
        ∑ j ∈ Finset.Icc 1 (k + 1),
          (a + b * (j : ℝ) / ((k + 1 : ℕ) : ℝ)) * f j * panjerSeq a b f g₀ (k + 1 - j) := by
  rw [panjerSeq]
  split_ifs with h
  · rfl
  · congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [dite_eq_left (Finset.mem_Icc.mp hj).1]

/-- Recursive step of `PaperLib.ProbabilityTheory.panjerSeq` at `k + 1` in the non-singular
regime `1 - a * f 0 ≠ 0`. -/
theorem panjerSeq_succ_of_ne_zero {a b : ℝ} {f : ℕ → ℝ} {g₀ : ℝ}
    (h : 1 - a * f 0 ≠ 0) (k : ℕ) :
    panjerSeq a b f g₀ (k + 1) =
      (1 / (1 - a * f 0)) *
        ∑ j ∈ Finset.Icc 1 (k + 1),
          (a + b * (j : ℝ) / ((k + 1 : ℕ) : ℝ)) * f j * panjerSeq a b f g₀ (k + 1 - j) := by
  rw [panjerSeq_succ, ite_eq_right h]

/-- Recursive step of `PaperLib.ProbabilityTheory.panjerSeq` at `k + 1` in the singular case
`1 - a * f 0 = 0`. -/
theorem panjerSeq_succ_of_eq_zero {a b : ℝ} {f : ℕ → ℝ} {g₀ : ℝ}
    (h : 1 - a * f 0 = 0) (k : ℕ) :
    panjerSeq a b f g₀ (k + 1) = 0 := by
  rw [panjerSeq_succ, ite_eq_left h]

/-! ### Rising-ratio product, scaling closure, and parameter uniqueness -/

/-- Division form of the $(a, b, 0)$ recurrence: for all `k : ℕ`,
`μ.real {k + 1} = (a + b / (k + 1)) * μ.real {k}`. -/
theorem isPanjerABZero_iff_succ_eq {μ : Measure ℕ} {a b : ℝ} :
    IsPanjerABZero μ a b ↔
      ∀ k : ℕ, μ.real {k + 1} = (a + b / ((k + 1 : ℕ) : ℝ)) * μ.real {k} := by
  rw [isPanjerABZero_iff]
  refine forall_congr' fun k ↦ ?_
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    calc
      μ.real {k + 1} = (((k + 1 : ℕ) : ℝ) * μ.real {k + 1}) / ((k + 1 : ℕ) : ℝ) := by field_simp
      _ = ((a * ((k + 1 : ℕ) : ℝ) + b) * μ.real {k}) / ((k + 1 : ℕ) : ℝ) := by rw [h]
      _ = (a + b / ((k + 1 : ℕ) : ℝ)) * μ.real {k} := by field_simp
  · intro h
    rw [h]
    field_simp

/-- Rising-ratio product formula for singleton masses of a measure in the $(a, b, 0)$ class. -/
theorem IsPanjerABZero.measureReal_singleton_eq_mul_prod {μ : Measure ℕ} {a b : ℝ}
    (h : IsPanjerABZero μ a b) (k : ℕ) :
    μ.real {k} = μ.real {0} * ∏ j ∈ Finset.range k, (a + b / ((j + 1 : ℕ) : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [isPanjerABZero_iff_succ_eq.mp h k, ih, Finset.prod_range_succ]
    ring

/-- Factorial-cleared product formula for singleton masses of a measure in the $(a, b, 0)$ class:
`k.factorial * μ.real {k} = μ.real {0} * ∏ j ∈ Finset.range k, ((j + 1) * a + b)`. -/
theorem IsPanjerABZero.factorial_mul_measureReal_singleton_eq_mul_prod {μ : Measure ℕ}
    {a b : ℝ} (h : IsPanjerABZero μ a b) (k : ℕ) :
    (k.factorial : ℝ) * μ.real {k} =
      μ.real {0} * ∏ j ∈ Finset.range k, (((j + 1 : ℕ) : ℝ) * a + b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : ℝ), mul_assoc, h k,
      Finset.prod_range_succ]
    linear_combination (((k + 1 : ℕ) : ℝ) * a + b) * ih

/-- The zero measure on `ℕ` belongs to the $(a, b, 0)$ class for every `(a, b)`. -/
theorem isPanjerABZero_zero (a b : ℝ) : IsPanjerABZero 0 a b := fun _ ↦ by simp

/-- Finite `ℝ≥0∞`-scalar multiples preserve the $(a, b, 0)$ recurrence class; `c ≠ ⊤` guards
`ENNReal.toReal` so that `c.toReal` represents the genuine finite scalar. -/
theorem IsPanjerABZero.smul_measure {μ : Measure ℕ} {a b : ℝ} (h : IsPanjerABZero μ a b)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    IsPanjerABZero (c • μ) a b := by
  rw [(ENNReal.coe_toNNReal hc).symm]
  intro k
  rw [measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply]
  calc
    ((k + 1 : ℕ) : ℝ) * (((c.toNNReal : ℝ≥0∞)).toReal * μ.real {k + 1})
        = ((c.toNNReal : ℝ≥0∞)).toReal * (((k + 1 : ℕ) : ℝ) * μ.real {k + 1}) := by ring
    _ = ((c.toNNReal : ℝ≥0∞)).toReal * ((a * ((k + 1 : ℕ) : ℝ) + b) * μ.real {k}) := by rw [h k]
    _ = (a * ((k + 1 : ℕ) : ℝ) + b) * (((c.toNNReal : ℝ≥0∞)).toReal * μ.real {k}) := by ring

/-- `ℝ≥0`-scalar multiples preserve the $(a, b, 0)$ recurrence class. -/
theorem IsPanjerABZero.nnreal_smul_measure {μ : Measure ℕ} {a b : ℝ}
    (h : IsPanjerABZero μ a b) (c : ℝ≥0) :
    IsPanjerABZero (c • μ) a b :=
  h.smul_measure ENNReal.coe_ne_top

/-- A finite measure on `ℕ` in the $(a, b, 0)$ class with vanishing zero atom is `0`. -/
theorem IsPanjerABZero.eq_zero_of_measureReal_zero_eq_zero {μ : Measure ℕ} [IsFiniteMeasure μ]
    {a b : ℝ} (h : IsPanjerABZero μ a b) (h0 : μ.real {0} = 0) :
    μ = 0 := by
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  rw [h.measureReal_singleton_eq_mul_prod k, h0, zero_mul, measureReal_zero_apply]

/-- Every probability measure on `ℕ` in the $(a, b, 0)$ class has positive mass at `0`. -/
theorem IsPanjerABZero.measureReal_zero_pos {μ : Measure ℕ} [IsProbabilityMeasure μ] {a b : ℝ}
    (h : IsPanjerABZero μ a b) :
    0 < μ.real {0} :=
  lt_of_le_of_ne measureReal_nonneg fun h0 ↦
    IsProbabilityMeasure.ne_zero μ (h.eq_zero_of_measureReal_zero_eq_zero h0.symm)

/-- Two probability measures on `ℕ` belonging to the $(a, b, 0)$ class with the same parameters
`(a, b)` are equal. -/
theorem eq_of_isPanjerABZero {μ ν : Measure ℕ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ} (hμ : IsPanjerABZero μ a b) (hν : IsPanjerABZero ν a b) :
    μ = ν := by
  have hμ0 : μ.real {0} ≠ 0 := hμ.measureReal_zero_pos.ne'
  let c : ℝ := ν.real {0} / μ.real {0}
  have hscale : ∀ k : ℕ, ν.real {k} = c * μ.real {k} := fun k ↦ by
    rw [hν.measureReal_singleton_eq_mul_prod k, hμ.measureReal_singleton_eq_mul_prod k]
    dsimp [c]; field_simp
  have hsumμ : HasSum (fun k : ℕ ↦ μ.real {k}) 1 := by
    simpa only [probReal_univ] using hasSum_measureReal_singleton μ
  have hsumν : HasSum (fun k : ℕ ↦ ν.real {k}) 1 := by
    simpa only [probReal_univ] using hasSum_measureReal_singleton ν
  have hsumc : HasSum (fun k : ℕ ↦ ν.real {k}) (c * 1) := by
    simpa only [← hscale] using hsumμ.mul_left c
  have hc1 : c = 1 := by linarith [hsumν.unique hsumc]
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  rw [hscale k, hc1, one_mul]

/-! ### Canonical membership in the $(a, b, 0)$ class -/

/-- For every `a : ℝ`, the Dirac point mass `Measure.dirac 0` belongs to the `(a, -a, 0)` class. -/
theorem isPanjerABZero_dirac_zero (a : ℝ) : IsPanjerABZero (Measure.dirac 0) a (-a) := by
  intro k
  cases k <;> simp

/-- The Dirac point mass `Measure.dirac 0` belongs to the `(0, 0, 0)` class. -/
theorem isPanjerABZero_dirac_zero_zero : IsPanjerABZero (Measure.dirac 0) 0 0 := by
  simpa only [neg_zero] using isPanjerABZero_dirac_zero 0

/-- For every `r : ℝ≥0`, `poissonMeasure r` belongs to the `(0, r, 0)` class. -/
theorem isPanjerABZero_poissonMeasure (r : ℝ≥0) : IsPanjerABZero (poissonMeasure r) 0 r := by
  intro k
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, Nat.factorial_succ, pow_succ]
  push_cast
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp; ring

/-- For every `n : ℕ` and `p : unitInterval` with `(p : ℝ) < 1`, `binomial n p` belongs to the
`(-p / (1 - p), (n + 1) * (p / (1 - p)), 0)` class. -/
theorem isPanjerABZero_binomial (n : ℕ) {p : unitInterval} (hp : (p : ℝ) < 1) :
    IsPanjerABZero (binomial n p) (-(p : ℝ) / (1 - (p : ℝ)))
      (((n + 1 : ℕ) : ℝ) * ((p : ℝ) / (1 - (p : ℝ)))) := by
  intro k
  rw [binomial_real_singleton, binomial_real_singleton]
  have hp1 : 1 - (p : ℝ) ≠ 0 := sub_ne_zero.mpr hp.ne'
  by_cases hkn : k < n
  · have hchoose : ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) =
        ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) := by
      have hnat := Nat.choose_succ_right_eq n k
      exact_mod_cast (mul_comm (k + 1) (n.choose (k + 1))).trans
        (hnat.trans (mul_comm (n.choose k) (n - k)))
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    calc
      ((k + 1 : ℕ) : ℝ) *
          ((n.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (n - (k + 1)))
          = (((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ)) *
              ((p : ℝ) ^ k * (p : ℝ) * (1 - (p : ℝ)) ^ (n - (k + 1))) := by rw [pow_succ]; ring
      _ = ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) *
            ((p : ℝ) ^ k * (p : ℝ) * (1 - (p : ℝ)) ^ (n - (k + 1))) := by rw [hchoose]
      _ = (-(p : ℝ) / (1 - (p : ℝ)) * ((k + 1 : ℕ) : ℝ) +
            ((n + 1 : ℕ) : ℝ) * ((p : ℝ) / (1 - (p : ℝ)))) *
          ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) := by
        rw [Nat.cast_sub hkn.le, hsub, pow_succ]
        push_cast; field_simp; ring
  · rcases (not_lt.mp hkn).eq_or_lt with rfl | hgt
    · rw [Nat.choose_succ_self]; push_cast; field_simp; ring
    · simp [Nat.choose_eq_zero_of_lt (by omega : n < k + 1), Nat.choose_eq_zero_of_lt hgt]

/-- For every `r > 0` and `p ∈ (0, 1]`, `TauCeti.Probability.negativeBinomialMeasure r p` belongs
to the `(1 - p, (r - 1) * (1 - p), 0)` class. -/
theorem isPanjerABZero_negativeBinomialMeasure {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p)
    (hp1 : p ≤ 1) :
    IsPanjerABZero (TauCeti.Probability.negativeBinomialMeasure r p)
      (1 - p) ((r - 1) * (1 - p)) := by
  intro k
  rw [TauCeti.Probability.negativeBinomialMeasure_real_singleton hr.le hp0 hp1,
    TauCeti.Probability.negativeBinomialMeasure_real_singleton hr.le hp0 hp1,
    TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hr.ne',
    TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hr.ne']
  have hk_pos : (0 : ℝ) < (k : ℝ) + r := by positivity
  have hgam : Real.Gamma (((k + 1 : ℕ) : ℝ) + r) = ((k : ℝ) + r) * Real.Gamma ((k : ℝ) + r) := by
    rw [show ((k + 1 : ℕ) : ℝ) + r = ((k : ℝ) + r) + 1 by push_cast; ring,
      Real.Gamma_add_one hk_pos.ne']
  rw [hgam, Nat.factorial_succ, pow_succ]
  push_cast
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  have hgr : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp; ring

/-! ### Sundt–Jewell four-family classification -/

/-- Any probability measure on `ℕ` in the $(a, b, 0)$ class satisfies `0 ≤ a + b`. -/
theorem IsPanjerABZero.add_nonneg {μ : Measure ℕ} [IsProbabilityMeasure μ] {a b : ℝ}
    (h : IsPanjerABZero μ a b) : 0 ≤ a + b := by
  have h1 : 0 ≤ μ.real {1} := measureReal_nonneg
  have hrec := h 0
  simp only [Nat.reduceAdd, Nat.cast_one, one_mul, mul_one] at hrec
  rw [hrec] at h1
  exact nonneg_of_mul_nonneg_left h1 h.measureReal_zero_pos

/-- Sundt–Jewell regime (i): if `a + b = 0`, any $(a, b, 0)$ probability law equals `dirac 0`. -/
theorem IsPanjerABZero.eq_dirac_zero_of_add_eq_zero {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {a b : ℝ} (h : IsPanjerABZero μ a b) (hab : a + b = 0) :
    μ = Measure.dirac 0 := by
  have hb : b = -a := by linarith
  subst hb
  exact eq_of_isPanjerABZero h (isPanjerABZero_dirac_zero a)

/-- For a probability measure `μ` on `ℕ` in the $(a, b, 0)$ class, the degenerate regime
`μ = Measure.dirac 0` is equivalent to `μ.real {0} = 1`, `μ.real {1} = 0`, and `a + b = 0`. -/
theorem IsPanjerABZero.eq_dirac_zero_tfae {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {a b : ℝ} (h : IsPanjerABZero μ a b) :
    List.TFAE [μ = Measure.dirac 0, μ.real {0} = 1, μ.real {1} = 0, a + b = 0] := by
  tfae_have 1 → 2 := by rintro rfl; simp
  tfae_have 2 → 3 := fun h0 ↦ by
    have hunion : μ.real {0} + μ.real {1} = μ.real ({0} ∪ {1}) :=
      (measureReal_union (by simp) (measurableSet_singleton 1)).symm
    have hle : μ.real ({0} ∪ {1}) ≤ 1 := measureReal_le_one_nat μ _
    have h1_nonneg : 0 ≤ μ.real {1} := measureReal_nonneg
    linarith
  tfae_have 3 → 4 := fun h1 ↦ by
    have h0 := h 0
    simp only [Nat.reduceAdd, Nat.cast_one, one_mul, mul_one, h1, zero_eq_mul] at h0
    exact h0.resolve_right h.measureReal_zero_pos.ne'
  tfae_have 4 → 1 := h.eq_dirac_zero_of_add_eq_zero
  tfae_finish

/-- Sundt–Jewell regime (ii): if `a = 0` and `0 < b`, any $(a, b, 0)$ probability law equals
`poissonMeasure b.toNNReal`. -/
theorem IsPanjerABZero.eq_poissonMeasure_of_eq_zero {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {a b : ℝ} (h : IsPanjerABZero μ a b) (ha : a = 0) (hb : 0 < b) :
    μ = poissonMeasure b.toNNReal := by
  subst ha
  have hpois : IsPanjerABZero (poissonMeasure b.toNNReal) 0 b := by
    simpa only [Real.coe_toNNReal b hb.le] using isPanjerABZero_poissonMeasure b.toNNReal
  exact eq_of_isPanjerABZero h hpois

/-- Characterization of the `a = 0` slice of the $(a, b, 0)$ class among probability laws on `ℕ`. -/
theorem isPanjerABZero_zero_left_iff {μ : Measure ℕ} [IsProbabilityMeasure μ] {b : ℝ} :
    IsPanjerABZero μ 0 b ↔ 0 ≤ b ∧ μ = poissonMeasure b.toNNReal := by
  constructor
  · intro h
    have hb0 : 0 ≤ b := by simpa only [zero_add] using h.add_nonneg
    refine ⟨hb0, ?_⟩
    rcases hb0.eq_or_lt with rfl | hb_pos
    · rw [Real.toNNReal_zero, TauCeti.Probability.poissonMeasure_zero]
      exact h.eq_dirac_zero_of_add_eq_zero (by ring)
    · exact h.eq_poissonMeasure_of_eq_zero rfl hb_pos
  · rintro ⟨hb0, rfl⟩
    simpa only [Real.coe_toNNReal b hb0] using isPanjerABZero_poissonMeasure b.toNNReal

/-- Sundt–Jewell regime (iii): if `a < 0` and `0 < a + b`, any $(a, b, 0)$ probability law is a
non-degenerate binomial distribution `binomial n p` with `1 ≤ n`, `0 < p < 1`,
`b = -(n + 1) * a`, and `p = -a / (1 - a)`. -/
theorem IsPanjerABZero.eq_binomial_of_neg {μ : Measure ℕ} [IsProbabilityMeasure μ] {a b : ℝ}
    (h : IsPanjerABZero μ a b) (ha : a < 0) (hab : 0 < a + b) :
    ∃ (n : ℕ) (p : unitInterval),
      1 ≤ n ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
      b = -((n + 1 : ℕ) : ℝ) * a ∧ (p : ℝ) = -a / (1 - a) ∧ μ = binomial n p := by
  set θ : ℝ := -b / a
  have haθ_eq : a * θ = -b := by dsimp [θ]; have hane : a ≠ 0 := ha.ne; field_simp
  have hθ_gt_one : 1 < θ := by
    rw [show θ = -b / a from rfl, show -b / a = b / (-a) by ring, one_lt_div (neg_pos.mpr ha)]
    linarith
  let m : ℕ := ⌊θ⌋₊
  have hm_le : (m : ℝ) ≤ θ := Nat.floor_le (by linarith)
  have hθ_lt : θ < (m : ℝ) + 1 := Nat.lt_floor_add_one θ
  have hm_eq : θ = (m : ℝ) := by
    refine le_antisymm ?_ hm_le
    by_contra hm_lt
    push Not at hm_lt
    have hpos_m : 0 < μ.real {m} := by
      rw [h.measureReal_singleton_eq_mul_prod m]
      refine mul_pos h.measureReal_zero_pos (Finset.prod_pos fun j hj ↦ ?_)
      have hj1_lt_θ : ((j + 1 : ℕ) : ℝ) < θ :=
        (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj) :
          ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ)).trans_lt hm_lt
      have hnum : 0 < a * ((j + 1 : ℕ) : ℝ) + b := by linarith [mul_lt_mul_of_neg_left hj1_lt_θ ha]
      have hden : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      rw [show a + b / ((j + 1 : ℕ) : ℝ) =
        (a * ((j + 1 : ℕ) : ℝ) + b) / ((j + 1 : ℕ) : ℝ) by field_simp]
      exact div_pos hnum hden
    have hneg_succ : a * ((m + 1 : ℕ) : ℝ) + b < 0 := by
      have hm1_gt : θ < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hθ_lt
      linarith [mul_lt_mul_of_neg_left hm1_gt ha]
    have hlhs : 0 ≤ ((m + 1 : ℕ) : ℝ) * μ.real {m + 1} := by positivity
    linarith [h m, mul_neg_of_neg_of_pos hneg_succ hpos_m]
  have hm_gt_one : 1 < m := by exact_mod_cast (hm_eq ▸ hθ_gt_one : (1 : ℝ) < (m : ℝ))
  let n : ℕ := m - 1
  have hn_ge_one : 1 ≤ n := by omega
  have hm_succ : n + 1 = m := by omega
  have hb_eq : b = -((n + 1 : ℕ) : ℝ) * a := by rw [hm_eq, ← hm_succ] at haθ_eq; linarith
  have hp_pos : 0 < -a / (1 - a) := div_pos (neg_pos.mpr ha) (by linarith)
  have hp_lt_one : -a / (1 - a) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let p : unitInterval := ⟨-a / (1 - a), hp_pos.le, hp_lt_one.le⟩
  refine ⟨n, p, hn_ge_one, hp_pos, hp_lt_one, hb_eq, rfl, ?_⟩
  have hbin0 := isPanjerABZero_binomial n (p := p) hp_lt_one
  have hden : 1 - a ≠ 0 := by linarith
  have hpa : -(p : ℝ) / (1 - (p : ℝ)) = a := by
    change -(-a / (1 - a)) / (1 - -a / (1 - a)) = a; field_simp; ring
  have hpb : ((n + 1 : ℕ) : ℝ) * ((p : ℝ) / (1 - (p : ℝ))) = b := by
    change ((n + 1 : ℕ) : ℝ) * ((-a / (1 - a)) / (1 - -a / (1 - a))) = b
    rw [hb_eq]; field_simp; ring
  rw [hpa, hpb] at hbin0
  exact eq_of_isPanjerABZero h hbin0

/-- In Sundt–Jewell regime (iii) (`a < 0` and `0 < a + b`), there exists a unique positive integer
`n ≥ 1` such that `(n + 1) * a + b = 0`. -/
theorem IsPanjerABZero.existsUnique_nat_of_neg {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {a b : ℝ} (h : IsPanjerABZero μ a b) (ha : a < 0) (hab : 0 < a + b) :
    ∃! n : ℕ, 1 ≤ n ∧ ((n + 1 : ℕ) : ℝ) * a + b = 0 := by
  obtain ⟨n, _, hn, _, _, hb_eq, _, _⟩ := h.eq_binomial_of_neg ha hab
  refine ⟨n, ⟨hn, by linarith⟩, fun m ⟨_, hm⟩ ↦ ?_⟩
  have heq : ((m + 1 : ℕ) : ℝ) * a = ((n + 1 : ℕ) : ℝ) * a := by linarith
  have hcast : ((m + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := mul_right_cancel₀ ha.ne heq
  exact Nat.succ.inj (by exact_mod_cast hcast)

/-- In Sundt–Jewell regime (iv) (`0 < a` and `0 < a + b`), normalizability of a probability
measure on `ℕ` forces `a < 1`. -/
theorem IsPanjerABZero.lt_one_of_pos {μ : Measure ℕ} [IsProbabilityMeasure μ] {a b : ℝ}
    (h : IsPanjerABZero μ a b) (ha : 0 < a) (hab : 0 < a + b) :
    a < 1 := by
  have hpos : ∀ k : ℕ, 0 < μ.real {k} := fun k ↦ by
    induction k with
    | zero => exact h.measureReal_zero_pos
    | succ k ih =>
      rw [isPanjerABZero_iff_succ_eq.mp h k]
      have hnum : 0 < a * ((k + 1 : ℕ) : ℝ) + b := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hEq : a * ((k + 1 : ℕ) : ℝ) + b = a * (k : ℝ) + (a + b) := by push_cast; ring
        nlinarith
      have hden : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [show a + b / ((k + 1 : ℕ) : ℝ) =
        (a * ((k + 1 : ℕ) : ℝ) + b) / ((k + 1 : ℕ) : ℝ) by field_simp]
      exact mul_pos (div_pos hnum hden) ih
  have hsum : Summable (fun k : ℕ ↦ μ.real {k}) := (hasSum_measureReal_singleton μ).summable
  by_contra hge
  push Not at hge
  rcases hge.eq_or_lt with rfl | ha_gt
  · obtain ⟨K, hK⟩ := exists_nat_gt (-b / (1 + b))
    have h1b : 0 < 1 + b := by linarith
    have hK_ineq : 0 ≤ (1 + b) * ((K + 1 : ℕ) : ℝ) + b := by
      have h1 : -b < (K : ℝ) * (1 + b) := (div_lt_iff₀ h1b).mp hK
      push_cast; linarith
    have hmono : ∀ n : ℕ,
        ((K + 1 : ℕ) : ℝ) * μ.real {K} ≤ ((K + n + 1 : ℕ) : ℝ) * μ.real {K + n} := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hk_ge : (K : ℝ) ≤ ((K + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right K n
        have hk_ineq : 0 ≤ (1 + b) * ((K + n + 1 : ℕ) : ℝ) + b := by
          push_cast at hK_ineq ⊢; nlinarith
        have hmul_le : ((K + n + 1 : ℕ) : ℝ) ^ 2 ≤
            ((K + n + 2 : ℕ) : ℝ) * (1 * ((K + n + 1 : ℕ) : ℝ) + b) := by
          push_cast at hk_ineq ⊢; nlinarith
        have hk1_pos : (0 : ℝ) < ((K + n + 1 : ℕ) : ℝ) := by positivity
        have hcancel :
            ((K + n + 1 : ℕ) : ℝ) * (((K + n + 1 : ℕ) : ℝ) * μ.real {K + n}) ≤
            ((K + n + 1 : ℕ) : ℝ) * (((K + n + 2 : ℕ) : ℝ) * μ.real {K + n + 1}) := by
          calc
            ((K + n + 1 : ℕ) : ℝ) * (((K + n + 1 : ℕ) : ℝ) * μ.real {K + n})
                = ((K + n + 1 : ℕ) : ℝ) ^ 2 * μ.real {K + n} := by ring
            _ ≤ ((K + n + 2 : ℕ) : ℝ) * (1 * ((K + n + 1 : ℕ) : ℝ) + b) * μ.real {K + n} :=
                mul_le_mul_of_nonneg_right hmul_le measureReal_nonneg
            _ = ((K + n + 2 : ℕ) : ℝ) * ((1 * ((K + n + 1 : ℕ) : ℝ) + b) * μ.real {K + n}) := by
                ring
            _ = ((K + n + 2 : ℕ) : ℝ) * (((K + n + 1 : ℕ) : ℝ) * μ.real {K + n + 1}) := by
                rw [h (K + n)]
            _ = ((K + n + 1 : ℕ) : ℝ) * (((K + n + 2 : ℕ) : ℝ) * μ.real {K + n + 1}) := by ring
        exact ih.trans (le_of_mul_le_mul_left hcancel hk1_pos)
    have hshift_sum : Summable (fun n : ℕ ↦ μ.real {K + n}) := by
      simpa only [add_comm K] using (_root_.summable_nat_add_iff K).mpr hsum
    let C : ℝ := ((K + 1 : ℕ) : ℝ) * μ.real {K}
    have hC_ne : C ≠ 0 := (mul_pos (by positivity) (hpos K)).ne'
    have hharm_le : ∀ n : ℕ, C * (1 / ((K + 1 + n : ℕ) : ℝ)) ≤ μ.real {K + n} := fun n ↦ by
      have hden : (0 : ℝ) < ((K + n + 1 : ℕ) : ℝ) := by positivity
      rw [show K + 1 + n = K + n + 1 by omega, mul_one_div, div_le_iff₀ hden]
      simpa only [C, mul_comm] using hmono n
    have hharm_shift : Summable (fun n : ℕ ↦ C * (1 / ((K + 1 + n : ℕ) : ℝ))) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hharm_le hshift_sum
    have hharm1 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((K + 1 + n : ℕ) : ℝ)) :=
      (summable_mul_left_iff hC_ne).mp hharm_shift
    have hharm0 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
      refine (_root_.summable_nat_add_iff (K + 1)).mp ?_
      simpa only [add_comm _ (K + 1)] using hharm1
    exact Real.not_summable_one_div_natCast hharm0
  · obtain ⟨K, hK⟩ := exists_nat_gt (-b / (a - 1))
    have ha1 : 0 < a - 1 := sub_pos.mpr ha_gt
    have hmono : ∀ n : ℕ, μ.real {K} ≤ μ.real {K + n} := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 : -b < (K : ℝ) * (a - 1) := (div_lt_iff₀ ha1).mp hK
        have h2 : (K : ℝ) < ((K + n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K < K + n + 1)
        have hk_gt : -b < (a - 1) * ((K + n + 1 : ℕ) : ℝ) := by
          linarith [mul_lt_mul_of_pos_left h2 ha1]
        have hk1_pos : (0 : ℝ) < ((K + n + 1 : ℕ) : ℝ) := by positivity
        have hcoef : ((K + n + 1 : ℕ) : ℝ) ≤ a * ((K + n + 1 : ℕ) : ℝ) + b := by linarith
        have hprod :=
          mul_le_mul_of_nonneg_right hcoef (measureReal_nonneg (μ := μ) (s := {K + n}))
        rw [← h (K + n)] at hprod
        exact ih.trans (le_of_mul_le_mul_left hprod hk1_pos)
    have hshift_sum : Summable (fun n : ℕ ↦ μ.real {K + n}) := by
      simpa only [add_comm K] using (_root_.summable_nat_add_iff K).mpr hsum
    have hconst_sum : Summable (fun _ : ℕ ↦ μ.real {K}) :=
      Summable.of_nonneg_of_le (fun _ ↦ (hpos K).le) hmono hshift_sum
    exact (hpos K).ne' (tendsto_nhds_unique hconst_sum.tendsto_atTop_zero tendsto_const_nhds).symm

/-- Any non-degenerate probability measure `μ ≠ Measure.dirac 0` in the $(a, b, 0)$ class has
slope parameter `a < 1`. -/
theorem IsPanjerABZero.lt_one_of_ne_dirac_zero {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {a b : ℝ} (h : IsPanjerABZero μ a b) (hμ : μ ≠ Measure.dirac 0) :
    a < 1 := by
  have hab_ne : a + b ≠ 0 := mt (h.eq_dirac_zero_tfae.out 4 1).mp hμ
  have hab_pos : 0 < a + b := lt_of_le_of_ne h.add_nonneg hab_ne.symm
  rcases le_or_gt a 0 with ha_nonpos | ha_pos
  · linarith
  · exact h.lt_one_of_pos ha_pos hab_pos

/-- Sundt–Jewell regime (iv): if `0 < a` and `0 < a + b`, any $(a, b, 0)$ probability law equals
`TauCeti.Probability.negativeBinomialMeasure ((a + b) / a) (1 - a)`. -/
theorem IsPanjerABZero.eq_negativeBinomialMeasure_of_pos {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {a b : ℝ} (h : IsPanjerABZero μ a b) (ha : 0 < a) (hab : 0 < a + b) :
    μ = TauCeti.Probability.negativeBinomialMeasure ((a + b) / a) (1 - a) := by
  have ha_lt_one : a < 1 := h.lt_one_of_pos ha hab
  have hr : 0 < (a + b) / a := div_pos hab ha
  have hp0 : 0 < 1 - a := sub_pos.mpr ha_lt_one
  have hp1 : 1 - a ≤ 1 := by linarith
  have hprob : IsProbabilityMeasure
      (TauCeti.Probability.negativeBinomialMeasure ((a + b) / a) (1 - a)) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr.le hp0 hp1
  have hnb0 := isPanjerABZero_negativeBinomialMeasure hr hp0 hp1
  have hpa : 1 - (1 - a) = a := by ring
  have hpb : ((a + b) / a - 1) * a = b := by have hane : a ≠ 0 := ha.ne'; field_simp; ring
  rw [hpa, hpb] at hnb0
  exact eq_of_isPanjerABZero h hnb0

/-- **Sundt–Jewell Four-Family Classification**: a probability measure `μ` on `ℕ` belongs to the
$(a, b, 0)$ class for some `(a, b) ∈ ℝ²` if and only if `μ` is `Measure.dirac 0`, a positive-rate
Poisson law, a non-degenerate binomial law, or a non-degenerate negative-binomial law. -/
theorem exists_isPanjerABZero_iff {μ : Measure ℕ} [IsProbabilityMeasure μ] :
    (∃ a b : ℝ, IsPanjerABZero μ a b) ↔
      μ = Measure.dirac 0 ∨
      (∃ r : ℝ≥0, 0 < r ∧ μ = poissonMeasure r) ∨
      (∃ (n : ℕ) (p : unitInterval), 1 ≤ n ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ μ = binomial n p) ∨
      (∃ r p : ℝ, 0 < r ∧ 0 < p ∧ p < 1 ∧
        μ = TauCeti.Probability.negativeBinomialMeasure r p) := by
  constructor
  · rintro ⟨a, b, h⟩
    rcases h.add_nonneg.eq_or_lt with hab_zero | hab_pos
    · exact Or.inl (h.eq_dirac_zero_of_add_eq_zero hab_zero.symm)
    · rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
      · obtain ⟨n, p, hn, hp0, hp1, _, _, hμ⟩ := h.eq_binomial_of_neg ha_neg hab_pos
        exact Or.inr (Or.inr (Or.inl ⟨n, p, hn, hp0, hp1, hμ⟩))
      · have hb_pos : 0 < b := by linarith
        exact Or.inr (Or.inl ⟨b.toNNReal, Real.toNNReal_pos.mpr hb_pos,
          h.eq_poissonMeasure_of_eq_zero rfl hb_pos⟩)
      · have ha_lt_one : a < 1 := h.lt_one_of_pos ha_pos hab_pos
        exact Or.inr (Or.inr (Or.inr ⟨(a + b) / a, 1 - a, div_pos hab_pos ha_pos,
          sub_pos.mpr ha_lt_one, by linarith,
          h.eq_negativeBinomialMeasure_of_pos ha_pos hab_pos⟩))
  · rintro (rfl | ⟨r, _, rfl⟩ | ⟨n, p, _, _, hp1, rfl⟩ | ⟨r, p, hr, hp0, hp1, rfl⟩)
    · exact ⟨0, 0, isPanjerABZero_dirac_zero_zero⟩
    · exact ⟨0, r, isPanjerABZero_poissonMeasure r⟩
    · exact ⟨-(p : ℝ) / (1 - (p : ℝ)), ((n + 1 : ℕ) : ℝ) * ((p : ℝ) / (1 - (p : ℝ))),
        isPanjerABZero_binomial n hp1⟩
    · exact ⟨1 - p, (r - 1) * (1 - p), isPanjerABZero_negativeBinomialMeasure hr hp0 hp1.le⟩

/-! ### Panjer's compound recursion and compound Poisson specialization -/

private lemma hasSum_compoundCountMeasure_real_singleton (ν ξ : Measure ℕ)
    [IsFiniteMeasure ν] [IsProbabilityMeasure ξ] (m : ℕ) :
    HasSum (fun n : ℕ ↦ ν.real {n} * (ξ.convolutionPower n).real {m})
      ((compoundCountMeasure ν ξ).real {m}) := by
  have hsum_ν : Summable (fun n : ℕ ↦ ν.real {n}) := (hasSum_measureReal_singleton ν).summable
  have hsum : Summable (fun n : ℕ ↦ ν.real {n} * (ξ.convolutionPower n).real {m}) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun _ ↦ mul_le_of_le_one_right measureReal_nonneg (measureReal_le_one_nat _ _)) hsum_ν
  have hbind : (compoundCountMeasure ν ξ).real {m} =
      ∫ n : ℕ, (ξ.convolutionPower n).real {m} ∂ν := by
    rw [compoundCountMeasure,
      Measure.bind_apply_real Measurable.of_discrete.aemeasurable (measurableSet_singleton m)
        (ae_of_all _ fun _ ↦ measure_ne_top _ _)]
  have hint : Integrable (fun n : ℕ ↦ (ξ.convolutionPower n).real {m}) ν := by
    refine (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable ?_
    filter_upwards with n
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one_nat _ _
  rw [hbind, integral_countable hint]
  simpa only [smul_eq_mul] using hsum.hasSum

/-- Zero-atom mass of a compound count measure:
`(compoundCountMeasure ν ξ).real {0} = ∑' n, ν.real {n} * (ξ.real {0}) ^ n` (the series converges
since `ν` is finite and `0 ≤ ξ.real {0} ≤ 1`). -/
theorem compoundCountMeasure_real_singleton_zero (ν ξ : Measure ℕ)
    [IsFiniteMeasure ν] [IsProbabilityMeasure ξ] :
    (compoundCountMeasure ν ξ).real {0} = ∑' n : ℕ, ν.real {n} * ξ.real {0} ^ n := by
  rw [← (hasSum_compoundCountMeasure_real_singleton ν ξ 0).tsum_eq]
  exact tsum_congr fun n ↦ by rw [convolutionPower_real_singleton_zero]

/-- When the jump law `ξ` has zero mass at `0`, the compound count law has zero-atom mass
`ν.real {0}`. -/
theorem compoundCountMeasure_real_singleton_zero_of_zero (ν ξ : Measure ℕ)
    [IsFiniteMeasure ν] [IsProbabilityMeasure ξ] (hξ0 : ξ.real {0} = 0) :
    (compoundCountMeasure ν ξ).real {0} = ν.real {0} := by
  rw [compoundCountMeasure_real_singleton_zero, hξ0, tsum_eq_single 0]
  · simp
  · intro n hn; rw [zero_pow hn, mul_zero]

/-- Symmetric convolution-power identity on `ℕ`: for a probability measure `ξ` on `ℕ`,
`m * (ξ.convolutionPower (n + 1)).real {m} =
  (n + 1) * ∑ j ∈ Finset.Icc 1 m, j * ξ.real {j} * (ξ.convolutionPower n).real {m - j}`. -/
theorem mul_convolutionPower_succ_real_singleton (ξ : Measure ℕ) [IsProbabilityMeasure ξ]
    (n m : ℕ) :
    (m : ℝ) * (ξ.convolutionPower (n + 1)).real {m} =
      ((n + 1 : ℕ) : ℝ) *
        ∑ j ∈ Finset.Icc 1 m, (j : ℝ) * ξ.real {j} * (ξ.convolutionPower n).real {m - j} := by
  induction n generalizing m with
  | zero =>
    rw [Measure.convolutionPower_one, Measure.convolutionPower_zero]
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    · rw [Finset.sum_eq_single m]
      · simp
      · intro j hj hjm
        have hjm_lt : j < m := lt_of_le_of_ne (Finset.mem_Icc.mp hj).2 hjm
        simp [show m - j ≠ 0 by omega]
      · exact fun hm_not ↦ (hm_not (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)).elim
  | succ n ih =>
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    · have hconv : (ξ.convolutionPower (n + 2)).real {m} =
          ∑ i ∈ Finset.range (m + 1),
            (ξ.convolutionPower (n + 1)).real {m - i} * ξ.real {i} := by
        rw [show n + 2 = (n + 1) + 1 from rfl, Measure.convolutionPower_succ',
          conv_real_singleton_nat]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hconv, Finset.mul_sum]
      have hsplit :
          ∑ i ∈ Finset.range (m + 1),
              (m : ℝ) * ((ξ.convolutionPower (n + 1)).real {m - i} * ξ.real {i}) =
            (∑ i ∈ Finset.range (m + 1),
              ((m - i : ℕ) : ℝ) * (ξ.convolutionPower (n + 1)).real {m - i} * ξ.real {i}) +
            (∑ i ∈ Finset.range (m + 1),
              (i : ℝ) * ξ.real {i} * (ξ.convolutionPower (n + 1)).real {m - i}) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]; ring
      rw [hsplit]
      have hsecond :
          ∑ i ∈ Finset.range (m + 1),
              (i : ℝ) * ξ.real {i} * (ξ.convolutionPower (n + 1)).real {m - i} =
            ∑ j ∈ Finset.Icc 1 m,
              (j : ℝ) * ξ.real {j} * (ξ.convolutionPower (n + 1)).real {m - j} := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
        simp only [Nat.cast_zero, zero_mul, zero_add]; rfl
      have hfirst :
          ∑ i ∈ Finset.range (m + 1),
              ((m - i : ℕ) : ℝ) * (ξ.convolutionPower (n + 1)).real {m - i} * ξ.real {i} =
            ((n + 1 : ℕ) : ℝ) *
              ∑ j ∈ Finset.Icc 1 m,
                (j : ℝ) * ξ.real {j} * (ξ.convolutionPower (n + 1)).real {m - j} := by
        simp_rw [ih]
        calc
          ∑ i ∈ Finset.range (m + 1),
              (((n + 1 : ℕ) : ℝ) *
                ∑ j ∈ Finset.Icc 1 (m - i),
                  (j : ℝ) * ξ.real {j} * (ξ.convolutionPower n).real {m - i - j}) * ξ.real {i}
              = ((n + 1 : ℕ) : ℝ) *
                  ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.Icc 1 (m - i),
                    ((j : ℝ) * ξ.real {j}) *
                      ((ξ.convolutionPower n).real {m - i - j} * ξ.real {i}) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_assoc, Finset.sum_mul]
            congr 1
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = ((n + 1 : ℕ) : ℝ) *
                ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ Finset.range (m - j + 1),
                  ((j : ℝ) * ξ.real {j}) *
                    ((ξ.convolutionPower n).real {m - i - j} * ξ.real {i}) := by
            congr 1
            have h1 :
                ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.Icc 1 (m - i),
                  ((j : ℝ) * ξ.real {j}) *
                    ((ξ.convolutionPower n).real {m - i - j} * ξ.real {i}) =
                ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.Icc 1 m,
                  if i + j ≤ m then
                    ((j : ℝ) * ξ.real {j}) *
                      ((ξ.convolutionPower n).real {m - i - j} * ξ.real {i})
                  else 0 := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have hfilt : Finset.Icc 1 (m - i) =
                  (Finset.Icc 1 m).filter (fun j ↦ i + j ≤ m) := by
                ext j; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
              rw [hfilt, Finset.sum_filter]
            have h2 :
                ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ Finset.range (m - j + 1),
                  ((j : ℝ) * ξ.real {j}) *
                    ((ξ.convolutionPower n).real {m - i - j} * ξ.real {i}) =
                ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ Finset.range (m + 1),
                  if i + j ≤ m then
                    ((j : ℝ) * ξ.real {j}) *
                      ((ξ.convolutionPower n).real {m - i - j} * ξ.real {i})
                  else 0 := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hj' : j ≤ m := (Finset.mem_Icc.mp hj).2
              have hfilt : Finset.range (m - j + 1) =
                  (Finset.range (m + 1)).filter (fun i ↦ i + j ≤ m) := by
                ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
              rw [hfilt, Finset.sum_filter]
            rw [h1, h2, Finset.sum_comm]
          _ = ((n + 1 : ℕ) : ℝ) *
                ∑ j ∈ Finset.Icc 1 m,
                  (j : ℝ) * ξ.real {j} * (ξ.convolutionPower (n + 1)).real {m - j} := by
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.mul_sum]; congr 1
            rw [Measure.convolutionPower_succ', conv_real_singleton_nat]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [show m - i - j = m - j - i by omega, mul_comm]
      rw [hfirst, hsecond]; push_cast; ring

/-- **Homogeneous Panjer Recursion**: for primary count probability law `ν` in the $(a, b, 0)$
class, probability jump law `ξ` on `ℕ`, and `1 ≤ m`,
`m * (1 - a * ξ.real {0}) * (compoundCountMeasure ν ξ).real {m} =
  ∑ j ∈ Finset.Icc 1 m, (a * m + b * j) * ξ.real {j} * (compoundCountMeasure ν ξ).real {m - j}`. -/
theorem mul_one_sub_mul_compoundCountMeasure_real_singleton {ν ξ : Measure ℕ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] {a b : ℝ}
    (hν : IsPanjerABZero ν a b) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * (1 - a * ξ.real {0}) * (compoundCountMeasure ν ξ).real {m} =
      ∑ j ∈ Finset.Icc 1 m,
        (a * (m : ℝ) + b * (j : ℝ)) * ξ.real {j} * (compoundCountMeasure ν ξ).real {m - j} := by
  have hm_ne : m ≠ 0 := by omega
  have hsum_m := hasSum_compoundCountMeasure_real_singleton ν ξ m
  have h0_vanish : ν.real {0} * (ξ.convolutionPower 0).real {m} = 0 := by simp [hm_ne]
  have hshift :
      HasSum (fun n : ℕ ↦ (m : ℝ) * (ν.real {n + 1} * (ξ.convolutionPower (n + 1)).real {m}))
        ((m : ℝ) * (compoundCountMeasure ν ξ).real {m}) := by
    have h1 := (_root_.hasSum_nat_add_iff' 1).mpr hsum_m
    rw [Finset.sum_range_one, h0_vanish, sub_zero] at h1
    exact h1.mul_left (m : ℝ)
  have hterm : ∀ n : ℕ,
      (m : ℝ) * (ν.real {n + 1} * (ξ.convolutionPower (n + 1)).real {m}) =
        (a * (m : ℝ) * ξ.real {0}) * (ν.real {n} * (ξ.convolutionPower n).real {m}) +
        ∑ j ∈ Finset.Icc 1 m,
          (a * (m : ℝ) + b * (j : ℝ)) * ξ.real {j} *
            (ν.real {n} * (ξ.convolutionPower n).real {m - j}) := fun n ↦ by
    have hrec_n : ν.real {n + 1} = (a + b / ((n + 1 : ℕ) : ℝ)) * ν.real {n} :=
      isPanjerABZero_iff_succ_eq.mp hν n
    have hconv_n : (ξ.convolutionPower (n + 1)).real {m} =
        ξ.real {0} * (ξ.convolutionPower n).real {m} +
        ∑ j ∈ Finset.Icc 1 m, ξ.real {j} * (ξ.convolutionPower n).real {m - j} := by
      rw [Measure.convolutionPower_succ', conv_real_singleton_nat,
        Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
      simp only [Nat.sub_zero]; rfl
    have hsym_n : ((m : ℝ) / ((n + 1 : ℕ) : ℝ)) * (ξ.convolutionPower (n + 1)).real {m} =
        ∑ j ∈ Finset.Icc 1 m, (j : ℝ) * ξ.real {j} * (ξ.convolutionPower n).real {m - j} := by
      have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      calc
        ((m : ℝ) / ((n + 1 : ℕ) : ℝ)) * (ξ.convolutionPower (n + 1)).real {m}
            = ((m : ℝ) * (ξ.convolutionPower (n + 1)).real {m}) / ((n + 1 : ℕ) : ℝ) := by ring
        _ = (((n + 1 : ℕ) : ℝ) *
              ∑ j ∈ Finset.Icc 1 m, (j : ℝ) * ξ.real {j} * (ξ.convolutionPower n).real {m - j}) /
            ((n + 1 : ℕ) : ℝ) := by rw [mul_convolutionPower_succ_real_singleton ξ n m]
        _ = ∑ j ∈ Finset.Icc 1 m, (j : ℝ) * ξ.real {j} * (ξ.convolutionPower n).real {m - j} := by
          field_simp
    calc
      (m : ℝ) * (ν.real {n + 1} * (ξ.convolutionPower (n + 1)).real {m})
          = a * (m : ℝ) * ν.real {n} * (ξ.convolutionPower (n + 1)).real {m} +
            b * ν.real {n} * (((m : ℝ) / ((n + 1 : ℕ) : ℝ)) *
              (ξ.convolutionPower (n + 1)).real {m}) := by rw [hrec_n]; ring
      _ = a * (m : ℝ) * ν.real {n} *
            (ξ.real {0} * (ξ.convolutionPower n).real {m} +
              ∑ j ∈ Finset.Icc 1 m, ξ.real {j} * (ξ.convolutionPower n).real {m - j}) +
          b * ν.real {n} *
            ∑ j ∈ Finset.Icc 1 m, (j : ℝ) * ξ.real {j} * (ξ.convolutionPower n).real {m - j} := by
        rw [hsym_n, hconv_n]
      _ = (a * (m : ℝ) * ξ.real {0}) * (ν.real {n} * (ξ.convolutionPower n).real {m}) +
          ∑ j ∈ Finset.Icc 1 m,
            (a * (m : ℝ) + b * (j : ℝ)) * ξ.real {j} *
              (ν.real {n} * (ξ.convolutionPower n).real {m - j}) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
        congr 1; · ring
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs_sum :
      HasSum (fun n : ℕ ↦
        (a * (m : ℝ) * ξ.real {0}) * (ν.real {n} * (ξ.convolutionPower n).real {m}) +
        ∑ j ∈ Finset.Icc 1 m,
          (a * (m : ℝ) + b * (j : ℝ)) * ξ.real {j} *
            (ν.real {n} * (ξ.convolutionPower n).real {m - j}))
        ((a * (m : ℝ) * ξ.real {0}) * (compoundCountMeasure ν ξ).real {m} +
          ∑ j ∈ Finset.Icc 1 m,
            (a * (m : ℝ) + b * (j : ℝ)) * ξ.real {j} *
              (compoundCountMeasure ν ξ).real {m - j}) := by
    refine (hsum_m.mul_left (a * (m : ℝ) * ξ.real {0})).add ?_
    exact hasSum_sum fun j _ ↦
      (hasSum_compoundCountMeasure_real_singleton ν ξ (m - j)).mul_left
        ((a * (m : ℝ) + b * (j : ℝ)) * ξ.real {j})
  linarith [(hrhs_sum.congr_fun hterm).unique hshift]

/-- Whenever `a < 1` and `ξ` is a probability measure on `ℕ`, `0 < 1 - a * ξ.real {0}`. -/
theorem one_sub_mul_measureReal_zero_pos (ξ : Measure ℕ) [IsProbabilityMeasure ξ] {a : ℝ}
    (ha : a < 1) :
    0 < 1 - a * ξ.real {0} := by
  rcases le_or_gt a 0 with ha_nonpos | ha_pos
  · linarith [mul_nonpos_of_nonpos_of_nonneg ha_nonpos (measureReal_nonneg (μ := ξ) (s := {0}))]
  · linarith [mul_le_of_le_one_right ha_pos.le (measureReal_le_one_nat ξ {0})]

/-- **Normalized Panjer Recursion under `a * ξ.real {0} < 1`**: for `1 ≤ m`,
`(compoundCountMeasure ν ξ).real {m} = (1 / (1 - a * ξ.real {0})) *
  ∑ j ∈ Finset.Icc 1 m, (a + b * j / m) * ξ.real {j} * (compoundCountMeasure ν ξ).real {m - j}`. -/
theorem compoundCountMeasure_real_singleton_of_mul_lt_one {ν ξ : Measure ℕ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] {a b : ℝ}
    (hν : IsPanjerABZero ν a b) (hax : a * ξ.real {0} < 1) {m : ℕ} (hm : 1 ≤ m) :
    (compoundCountMeasure ν ξ).real {m} =
      (1 / (1 - a * ξ.real {0})) *
        ∑ j ∈ Finset.Icc 1 m,
          (a + b * (j : ℝ) / (m : ℝ)) * ξ.real {j} *
            (compoundCountMeasure ν ξ).real {m - j} := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hden_ne : 1 - a * ξ.real {0} ≠ 0 := (sub_pos.mpr hax).ne'
  have hhom := mul_one_sub_mul_compoundCountMeasure_real_singleton (ξ := ξ) hν hm
  have hsum_eq :
      (∑ j ∈ Finset.Icc 1 m,
          (a * (m : ℝ) + b * (j : ℝ)) * ξ.real {j} *
            (compoundCountMeasure ν ξ).real {m - j}) / (m : ℝ) =
        ∑ j ∈ Finset.Icc 1 m,
          (a + b * (j : ℝ) / (m : ℝ)) * ξ.real {j} *
            (compoundCountMeasure ν ξ).real {m - j} := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by field_simp
  calc
    (compoundCountMeasure ν ξ).real {m}
        = (((m : ℝ) * (1 - a * ξ.real {0}) * (compoundCountMeasure ν ξ).real {m}) / (m : ℝ)) /
            (1 - a * ξ.real {0}) := by field_simp
    _ = (∑ j ∈ Finset.Icc 1 m,
          (a + b * (j : ℝ) / (m : ℝ)) * ξ.real {j} *
            (compoundCountMeasure ν ξ).real {m - j}) / (1 - a * ξ.real {0}) := by
      rw [hhom, hsum_eq]
    _ = (1 / (1 - a * ξ.real {0})) *
          ∑ j ∈ Finset.Icc 1 m,
            (a + b * (j : ℝ) / (m : ℝ)) * ξ.real {j} *
              (compoundCountMeasure ν ξ).real {m - j} := by ring

/-- **Normalized Panjer Recursion**: for `a < 1` and `1 ≤ m`,
`(compoundCountMeasure ν ξ).real {m} = (1 / (1 - a * ξ.real {0})) *
  ∑ j ∈ Finset.Icc 1 m, (a + b * j / m) * ξ.real {j} * (compoundCountMeasure ν ξ).real {m - j}`. -/
theorem compoundCountMeasure_real_singleton_of_lt_one {ν ξ : Measure ℕ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] {a b : ℝ}
    (hν : IsPanjerABZero ν a b) (ha : a < 1) {m : ℕ} (hm : 1 ≤ m) :
    (compoundCountMeasure ν ξ).real {m} =
      (1 / (1 - a * ξ.real {0})) *
        ∑ j ∈ Finset.Icc 1 m,
          (a + b * (j : ℝ) / (m : ℝ)) * ξ.real {j} *
            (compoundCountMeasure ν ξ).real {m - j} :=
  compoundCountMeasure_real_singleton_of_mul_lt_one hν
    (sub_pos.mp (one_sub_mul_measureReal_zero_pos ξ ha)) hm

/-- Under `a * ξ.real {0} < 1`, the compound count point masses
`(compoundCountMeasure ν ξ).real {m}` coincide for every `m : ℕ` with
`PaperLib.ProbabilityTheory.panjerSeq` initialized at `(compoundCountMeasure ν ξ).real {0}`. -/
theorem compoundCountMeasure_real_singleton_eq_panjerSeq_of_mul_lt_one {ν ξ : Measure ℕ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] {a b : ℝ}
    (hν : IsPanjerABZero ν a b) (hax : a * ξ.real {0} < 1) (m : ℕ) :
    (compoundCountMeasure ν ξ).real {m} =
      panjerSeq a b (fun j ↦ ξ.real {j}) ((compoundCountMeasure ν ξ).real {0}) m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => rw [panjerSeq_zero]
    | succ k =>
      have hne : 1 - a * ξ.real {0} ≠ 0 := (sub_pos.mpr hax).ne'
      rw [compoundCountMeasure_real_singleton_of_mul_lt_one hν hax (Nat.succ_pos k),
        panjerSeq_succ_of_ne_zero hne k]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [ih (k + 1 - j) (by omega)]

/-- Under `a < 1`, the compound count point masses `(compoundCountMeasure ν ξ).real {m}` coincide
for every `m : ℕ` with `PaperLib.ProbabilityTheory.panjerSeq` initialized at
`(compoundCountMeasure ν ξ).real {0}`. -/
theorem compoundCountMeasure_real_singleton_eq_panjerSeq {ν ξ : Measure ℕ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] {a b : ℝ}
    (hν : IsPanjerABZero ν a b) (ha : a < 1) (m : ℕ) :
    (compoundCountMeasure ν ξ).real {m} =
      panjerSeq a b (fun j ↦ ξ.real {j}) ((compoundCountMeasure ν ξ).real {0}) m :=
  compoundCountMeasure_real_singleton_eq_panjerSeq_of_mul_lt_one hν
    (sub_pos.mp (one_sub_mul_measureReal_zero_pos ξ ha)) m

/-- For any non-degenerate primary count law `ν ≠ Measure.dirac 0` in the $(a, b, 0)$ class, the
compound count point masses `(compoundCountMeasure ν ξ).real {m}` coincide for every `m : ℕ` with
`PaperLib.ProbabilityTheory.panjerSeq` initialized at `(compoundCountMeasure ν ξ).real {0}`. -/
theorem compoundCountMeasure_real_singleton_eq_panjerSeq_of_ne_dirac_zero {ν ξ : Measure ℕ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] {a b : ℝ}
    (hν : IsPanjerABZero ν a b) (hν_ne : ν ≠ Measure.dirac 0) (m : ℕ) :
    (compoundCountMeasure ν ξ).real {m} =
      panjerSeq a b (fun j ↦ ξ.real {j}) ((compoundCountMeasure ν ξ).real {0}) m :=
  compoundCountMeasure_real_singleton_eq_panjerSeq hν (hν.lt_one_of_ne_dirac_zero hν_ne) m

/-- **Positive-Severity Panjer Recursion**: when `ξ.real {0} = 0` and `1 ≤ m`,
`(compoundCountMeasure ν ξ).real {m} =
  ∑ j ∈ Finset.Icc 1 m, (a + b * j / m) * ξ.real {j} * (compoundCountMeasure ν ξ).real {m - j}`. -/
theorem compoundCountMeasure_real_singleton_of_zero {ν ξ : Measure ℕ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] {a b : ℝ}
    (hν : IsPanjerABZero ν a b) (hξ0 : ξ.real {0} = 0) {m : ℕ} (hm : 1 ≤ m) :
    (compoundCountMeasure ν ξ).real {m} =
      ∑ j ∈ Finset.Icc 1 m,
        (a + b * (j : ℝ) / (m : ℝ)) * ξ.real {j} *
          (compoundCountMeasure ν ξ).real {m - j} := by
  have hax : a * ξ.real {0} < 1 := by rw [hξ0, mul_zero]; exact zero_lt_one
  have h := compoundCountMeasure_real_singleton_of_mul_lt_one hν hax hm
  simpa only [hξ0, mul_zero, sub_zero, div_one, one_mul] using h

/-- Zero-atom mass of a compound Poisson distribution on `ℕ`:
`(compoundPoissonMeasure r ξ).real {0} = exp (-r * (1 - ξ.real {0}))`. -/
theorem compoundPoissonMeasure_real_singleton_zero (r : ℝ≥0) (ξ : Measure ℕ)
    [IsProbabilityMeasure ξ] :
    (TauCeti.Probability.compoundPoissonMeasure r ξ).real {0} =
      Real.exp (-(r : ℝ) * (1 - ξ.real {0})) := by
  rw [← compoundCountMeasure_poissonMeasure_eq, compoundCountMeasure_real_singleton_zero]
  simp_rw [poissonMeasure_real_singleton]
  rw [(TauCeti.Probability.hasSum_pow_poissonMeasure r (ξ.real {0})).tsum_eq]
  congr 1; ring

/-- Homogeneous Panjer recursion for a compound Poisson distribution on `ℕ`: for `1 ≤ m`,
`m * (compoundPoissonMeasure r ξ).real {m} =
  r * ∑ j ∈ Finset.Icc 1 m, j * ξ.real {j} * (compoundPoissonMeasure r ξ).real {m - j}`. -/
theorem mul_compoundPoissonMeasure_real_singleton (r : ℝ≥0) (ξ : Measure ℕ)
    [IsProbabilityMeasure ξ] {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * (TauCeti.Probability.compoundPoissonMeasure r ξ).real {m} =
      (r : ℝ) *
        ∑ j ∈ Finset.Icc 1 m,
          (j : ℝ) * ξ.real {j} *
            (TauCeti.Probability.compoundPoissonMeasure r ξ).real {m - j} := by
  have h := mul_one_sub_mul_compoundCountMeasure_real_singleton
    (ξ := ξ) (isPanjerABZero_poissonMeasure r) hm
  simp only [compoundCountMeasure_poissonMeasure_eq, zero_mul, sub_zero, mul_one, zero_add] at h
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Normalized Panjer recursion for a compound Poisson distribution on `ℕ`: for `1 ≤ m`,
`(compoundPoissonMeasure r ξ).real {m} =
  (r / m) * ∑ j ∈ Finset.Icc 1 m, j * ξ.real {j} * (compoundPoissonMeasure r ξ).real {m - j}`. -/
theorem compoundPoissonMeasure_real_singleton_eq_sum (r : ℝ≥0) (ξ : Measure ℕ)
    [IsProbabilityMeasure ξ] {m : ℕ} (hm : 1 ≤ m) :
    (TauCeti.Probability.compoundPoissonMeasure r ξ).real {m} =
      ((r : ℝ) / (m : ℝ)) *
        ∑ j ∈ Finset.Icc 1 m,
          (j : ℝ) * ξ.real {j} *
            (TauCeti.Probability.compoundPoissonMeasure r ξ).real {m - j} := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hmul := mul_compoundPoissonMeasure_real_singleton r ξ hm
  calc
    (TauCeti.Probability.compoundPoissonMeasure r ξ).real {m}
        = ((m : ℝ) * (TauCeti.Probability.compoundPoissonMeasure r ξ).real {m}) / (m : ℝ) := by
      field_simp
    _ = ((r : ℝ) / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, (j : ℝ) * ξ.real {j} *
          (TauCeti.Probability.compoundPoissonMeasure r ξ).real {m - j} := by rw [hmul]; ring

end

/-! ### Private non-vacuity and separation examples -/

private noncomputable def twoPointGapMeasure : Measure ℕ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2

private lemma twoPointGapMeasure_def :
    twoPointGapMeasure = (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2 :=
  rfl

private lemma isProbabilityMeasure_twoPointGapMeasure :
    IsProbabilityMeasure twoPointGapMeasure := by
  constructor
  rw [twoPointGapMeasure_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two

private lemma not_isPanjerABZero_twoPointGapMeasure (a b : ℝ) :
    ¬ IsPanjerABZero twoPointGapMeasure a b := by
  intro h
  have hfin (m : ℕ) (s : Set ℕ) : ((2 : ℝ≥0∞)⁻¹ • Measure.dirac m) s ≠ ⊤ := by
    rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  have hval (k : ℕ) : twoPointGapMeasure.real {k} =
      2⁻¹ * (Measure.dirac 0).real {k} + 2⁻¹ * (Measure.dirac 2).real {k} := by
    rw [twoPointGapMeasure_def, measureReal_add_apply (hfin 0 _) (hfin 2 _),
      measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply]; simp
  have h1 : twoPointGapMeasure.real {1} = 0 := by rw [hval]; simp
  have h2 : twoPointGapMeasure.real {2} = 2⁻¹ := by rw [hval]; simp
  have hrec := h 1
  rw [show (1 + 1 : ℕ) = 2 from rfl, h1, h2] at hrec
  norm_num at hrec

-- Non-vacuity witness: there exists a probability measure on `ℕ` belonging to an $(a, b, 0)$
-- recurrence class.
example : ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧ ∃ a b : ℝ, IsPanjerABZero μ a b :=
  ⟨poissonMeasure 1, inferInstance, 0, 1, isPanjerABZero_poissonMeasure 1⟩

-- Non-tautology witness: there exists a probability measure on `ℕ` belonging to no $(a, b, 0)$
-- recurrence class.
example : ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧ ¬ ∃ a b : ℝ, IsPanjerABZero μ a b :=
  ⟨twoPointGapMeasure, isProbabilityMeasure_twoPointGapMeasure, fun ⟨a, b, h⟩ ↦
    not_isPanjerABZero_twoPointGapMeasure a b h⟩

end PaperLib.ProbabilityTheory
