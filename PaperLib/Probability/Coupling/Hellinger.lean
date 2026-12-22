/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Renyi.Hellinger
public import PaperLib.Probability.Coupling.MaximalCoupling

import PaperLib.Probability.Coupling.PseudoMinorization
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Hellinger Affinity, Total Variation Overlap, and Dobrushin Maximal Couplings

This module bridges Hellinger affinity (`InformationTheory.hellingerAffinity` and
`InformationTheory.ehellingerAffinity`) to normalized total variation
(`MeasureTheory.tvDist μ ν / 2`) and Dobrushin's canonical maximal coupling
(`ProbabilityTheory.dobrushinCoupling`), proved unconditionally under standard Lean axioms:

1. **Finite-space affinity evaluation**: `ProbabilityTheory.hellingerAffinity_fintype` and
   `ProbabilityTheory.ehellingerAffinity_fintype`, expressing Hellinger affinity on finite discrete
   spaces via `InformationTheory.hellingerIntegral_fintype`.
2. **General measurable-space overlap bounds**: the elementary inequality
   `h ^ 2 / 2 ≤ 1 - √(1 - h ^ 2)` (`ProbabilityTheory.sq_div_two_le_one_sub_sqrt_one_sub_sq`),
   Le Cam's lower bound `1 - √(1 - H₁/₂^2) ≤ 1 - tvDist μ ν / 2` and quadratic consequence
   `H₁/₂^2 / 2 ≤ 1 - tvDist μ ν / 2`, sandwiching the diagonal mass of `dobrushinCoupling μ ν`
   between `H₁/₂^2 / 2` and `H₁/₂` on spaces with measurable diagonal.
3. **Real-weight finite-sum API and Dirac-mixture bridge**: `ProbabilityTheory.hellingerAffinitySum`
   on `Finset ι`, overlap-sum identities (`ProbabilityTheory.sum_min_eq_one_sub_half_sum_abs`),
   the discrete quadratic lower bound
   (`ProbabilityTheory.hellingerAffinitySum_sq_div_two_le_one_sub_half_sum_abs`), and bridges to
   `Measure.sum (fun a ↦ ENNReal.ofReal (p a) • Measure.dirac a)`.
4. **Nontrivial positive and negative witnesses on `Bool`**: strict interior Pythagorean witness,
   orthogonal Dirac boundary witness, non-maximal coupling refutation, and unnormalized-weight
   counterexample.

## Main definitions

* `ProbabilityTheory.hellingerAffinitySum`: finite-sum Hellinger affinity (Bhattacharyya
  coefficient) for real weight functions on `Finset ι`.

## Main results

* `ProbabilityTheory.hellingerAffinity_fintype`, `ProbabilityTheory.ehellingerAffinity_fintype`.
* `ProbabilityTheory.sq_div_two_le_one_sub_sqrt_one_sub_sq`,
  `ProbabilityTheory.one_sub_sqrt_one_sub_hellingerAffinity_sq_le_one_sub_tvDist_div_two`,
  `ProbabilityTheory.hellingerAffinity_sq_div_two_le_one_sub_tvDist_div_two`,
  `ProbabilityTheory.one_sub_tvDist_div_two_le_hellingerAffinity`,
  `ProbabilityTheory.dobrushinCoupling_real_diagonal`,
  `ProbabilityTheory.one_sub_sqrt_one_sub_hellingerAffinity_sq_le_dobrushinCoupling_diagonal`,
  `ProbabilityTheory.hellingerAffinity_sq_div_two_le_dobrushinCoupling_diagonal`,
  `ProbabilityTheory.measureReal_diagonal_le_one_sub_tvDist_div_two_of_isCoupling`,
  `ProbabilityTheory.measureReal_diagonal_le_hellingerAffinity_of_isCoupling`,
  `ProbabilityTheory.hellingerAffinity_sq_div_two_le_measureReal_diagonal_of_isMaximalCoupling`.
* `ProbabilityTheory.hellingerAffinitySum_le_one`,
  `ProbabilityTheory.sum_min_eq_one_sub_half_sum_abs`,
  `ProbabilityTheory.hellingerAffinitySum_sq_div_two_le_sum_min`,
  `ProbabilityTheory.one_sub_sqrt_one_sub_hellingerAffinitySum_sq_le_one_sub_half_sum_abs`,
  `ProbabilityTheory.hellingerAffinitySum_sq_div_two_le_one_sub_half_sum_abs`.
* `ProbabilityTheory.isProbabilityMeasure_sum_ofReal_dirac`,
  `ProbabilityTheory.hellingerAffinity_sum_ofReal_dirac`,
  `ProbabilityTheory.tvDist_div_two_sum_ofReal_dirac`,
  `ProbabilityTheory.dobrushinCoupling_real_diagonal_sum_ofReal_dirac`.
* `ProbabilityTheory.exists_bool_hellingerAffinity_strict_chain`,
  `ProbabilityTheory.bool_dirac_true_false_hellingerAffinity_and_dobrushin`,
  `ProbabilityTheory.exists_bool_isCoupling_diagonal_lt_hellingerAffinity_sq_div_two`,
  `ProbabilityTheory.exists_bool_unnormalized_hellingerAffinity_sq_div_two_gt`,
  `ProbabilityTheory.not_sq_div_two_le_one_sub_sqrt_one_sub_sq_two`.

## References

* L. Le Cam, *Asymptotic Methods in Statistical Decision Theory*, Springer Series in Statistics,
  Springer-Verlag, New York, 1986, doi:10.1007/978-1-4612-4946-7.
* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer Series in Statistics,
  Springer, New York, 2008 (Section 2.4), doi:10.1007/b13794.
* T. Lindvall, *Lectures on the Coupling Method*, John Wiley & Sons, New York, 1992 (Chapter I).
* Noam Berger, Diana Conache, Anders Johansson, Anders Öberg, *Doeblin measures: uniqueness and
  mixing properties*, arXiv:2303.13891 (2023) (source licensed under CC BY 4.0).

## Tags

hellinger affinity, total variation, maximal coupling, dobrushin coupling, le cam
-/

public section

noncomputable section

open MeasureTheory Set InformationTheory
open scoped ENNReal BigOperators

namespace ProbabilityTheory

/-! ### Finite-Space Affinity and Scalar Defect Inequality -/

section FiniteAffinityAndScalar

/-- Finite-space singleton formula for `InformationTheory.hellingerAffinity`: on any finite
measurable space with measurable singletons, the Hellinger affinity of two finite measures equals
`∑ a, Real.sqrt (μ.real {a} * ν.real {a})`. -/
theorem hellingerAffinity_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    InformationTheory.hellingerAffinity μ ν = ∑ a : α, Real.sqrt (μ.real {a} * ν.real {a}) := by
  have h0 : 0 ≤ InformationTheory.hellingerAffinity μ ν :=
    InformationTheory.hellingerAffinity_nonneg μ ν
  have he : InformationTheory.ehellingerAffinity μ ν =
      ∑ a : α, μ {a} ^ (1 / 2 : ℝ) * ν {a} ^ (1 - 1 / 2 : ℝ) := by
    rw [InformationTheory.ehellingerAffinity_def]
    exact InformationTheory.hellingerIntegral_fintype μ (by norm_num) (by norm_num)
  have htoReal := congrArg ENNReal.toReal
    (InformationTheory.ehellingerAffinity_eq_ofReal_hellingerAffinity (μ := μ) (ν := ν))
  rw [ENNReal.toReal_ofReal h0, he, ENNReal.toReal_sum] at htoReal
  · rw [← htoReal]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [h12, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul ENNReal.toReal_nonneg,
      measureReal_def, measureReal_def]
  · intro a _
    exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ {a}))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top ν {a}))

/-- Finite-space singleton formula for `InformationTheory.ehellingerAffinity` via
`ENNReal.ofReal`. -/
theorem ehellingerAffinity_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    InformationTheory.ehellingerAffinity μ ν =
      ENNReal.ofReal (∑ a : α, Real.sqrt (μ.real {a} * ν.real {a})) := by
  rw [InformationTheory.ehellingerAffinity_eq_ofReal_hellingerAffinity,
    hellingerAffinity_fintype]

/-- Elementary quadratic lower bound on the square-root defect: `h ^ 2 / 2 ≤ 1 - √(1 - h ^ 2)`
for all `0 ≤ h ≤ 1`. -/
theorem sq_div_two_le_one_sub_sqrt_one_sub_sq {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    h ^ 2 / 2 ≤ 1 - Real.sqrt (1 - h ^ 2) := by
  have hh2 : h ^ 2 ≤ 1 := pow_le_one₀ hh0 hh1
  have hle : Real.sqrt (1 - h ^ 2) ≤ 1 - h ^ 2 / 2 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - h ^ 2 / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (h ^ 2)])
  linarith

end FiniteAffinityAndScalar

/-! ### Total Variation Overlap and Dobrushin Diagonal Lower Bounds -/

section CouplingHellingerBounds

variable {α : Type*} [MeasurableSpace α]

/-- **Sharp Le Cam Hellinger–total-variation overlap bound**: for probability measures `μ` and `ν`,
`1 - √(1 - H₁/₂(μ, ν) ^ 2) ≤ 1 - tvDist μ ν / 2`. -/
theorem one_sub_sqrt_one_sub_hellingerAffinity_sq_le_one_sub_tvDist_div_two
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    1 - Real.sqrt (1 - InformationTheory.hellingerAffinity μ ν ^ 2) ≤
      1 - MeasureTheory.tvDist μ ν / 2 := by
  have hlc := InformationTheory.tvDist_sq_le_four_mul_one_sub_sq_hellingerAffinity μ ν
  have htv : MeasureTheory.tvDist μ ν / 2 ≤
      Real.sqrt (1 - InformationTheory.hellingerAffinity μ ν ^ 2) := by
    rw [← Real.sqrt_sq (div_nonneg tvDist_nonneg zero_le_two)]
    exact Real.sqrt_le_sqrt (by linarith)
  linarith

/-- **Quadratic Hellinger lower bound on normalized total-variation overlap**: for probability
measures `μ` and `ν`, `H₁/₂(μ, ν) ^ 2 / 2 ≤ 1 - tvDist μ ν / 2`. -/
theorem hellingerAffinity_sq_div_two_le_one_sub_tvDist_div_two
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    InformationTheory.hellingerAffinity μ ν ^ 2 / 2 ≤ 1 - MeasureTheory.tvDist μ ν / 2 :=
  (sq_div_two_le_one_sub_sqrt_one_sub_sq
    (InformationTheory.hellingerAffinity_nonneg μ ν)
    (InformationTheory.hellingerAffinity_le_one μ ν)).trans
    (one_sub_sqrt_one_sub_hellingerAffinity_sq_le_one_sub_tvDist_div_two μ ν)

/-- **Upper Hellinger affinity bound on normalized total-variation overlap**: for probability
measures `μ` and `ν`, `1 - tvDist μ ν / 2 ≤ H₁/₂(μ, ν)`. -/
theorem one_sub_tvDist_div_two_le_hellingerAffinity
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    1 - MeasureTheory.tvDist μ ν / 2 ≤ InformationTheory.hellingerAffinity μ ν := by
  have hle := InformationTheory.hellingerSq_le_tvDist μ ν
  rw [InformationTheory.hellingerSq_eq_two_mul_one_sub_hellingerAffinity] at hle
  linarith

section MeasurableDiagonal

variable [MeasurableEq α]

/-- Real diagonal probability of `dobrushinCoupling μ ν`: for probability measures `μ` and `ν`
on a measurable space with measurable diagonal, `(dobrushinCoupling μ ν).real (Set.diagonal α)`
equals `1 - tvDist μ ν / 2`. -/
theorem dobrushinCoupling_real_diagonal (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (dobrushinCoupling μ ν).real (Set.diagonal α) = 1 - MeasureTheory.tvDist μ ν / 2 := by
  have hcompl : (dobrushinCoupling μ ν).real (Set.diagonal α)ᶜ =
      1 - (dobrushinCoupling μ ν).real (Set.diagonal α) :=
    probReal_compl_eq_one_sub measurableSet_diagonal
  have htv := two_mul_dobrushinCoupling_real_compl_diagonal (μ := μ) (ν := ν) (by simp)
  linarith

/-- Sharp Le Cam lower bound on the diagonal probability of `dobrushinCoupling μ ν`. -/
theorem one_sub_sqrt_one_sub_hellingerAffinity_sq_le_dobrushinCoupling_diagonal
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    1 - Real.sqrt (1 - InformationTheory.hellingerAffinity μ ν ^ 2) ≤
      (dobrushinCoupling μ ν).real (Set.diagonal α) := by
  rw [dobrushinCoupling_real_diagonal]
  exact one_sub_sqrt_one_sub_hellingerAffinity_sq_le_one_sub_tvDist_div_two μ ν

/-- **Quadratic Hellinger lower bound on Dobrushin's maximal coupling**: for probability measures
`μ` and `ν` on a space with measurable diagonal,
`H₁/₂(μ, ν) ^ 2 / 2 ≤ (dobrushinCoupling μ ν).real (Set.diagonal α)`. -/
theorem hellingerAffinity_sq_div_two_le_dobrushinCoupling_diagonal
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    InformationTheory.hellingerAffinity μ ν ^ 2 / 2 ≤
      (dobrushinCoupling μ ν).real (Set.diagonal α) := by
  rw [dobrushinCoupling_real_diagonal]
  exact hellingerAffinity_sq_div_two_le_one_sub_tvDist_div_two μ ν

/-- Universal coupling diagonal upper bound in probability scale: any coupling `π` of probability
measures `μ` and `ν` satisfies `π.real (Set.diagonal α) ≤ 1 - tvDist μ ν / 2`. -/
theorem measureReal_diagonal_le_one_sub_tvDist_div_two_of_isCoupling
    {π : Measure (α × α)} {μ ν : Measure α} [IsProbabilityMeasure μ]
    (hπ : TauCeti.IsCoupling π μ ν) :
    π.real (Set.diagonal α) ≤ 1 - MeasureTheory.tvDist μ ν / 2 := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hcompl : π.real (Set.diagonal α)ᶜ = 1 - π.real (Set.diagonal α) :=
    probReal_compl_eq_one_sub measurableSet_diagonal
  have htv := tvDist_div_two_le_measureReal_compl_diagonal hπ
  linarith

/-- Any coupling `π` of probability measures `μ` and `ν` has diagonal probability at most
`InformationTheory.hellingerAffinity μ ν`. -/
theorem measureReal_diagonal_le_hellingerAffinity_of_isCoupling
    {π : Measure (α × α)} {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hπ : TauCeti.IsCoupling π μ ν) :
    π.real (Set.diagonal α) ≤ InformationTheory.hellingerAffinity μ ν :=
  (measureReal_diagonal_le_one_sub_tvDist_div_two_of_isCoupling hπ).trans
    (one_sub_tvDist_div_two_le_hellingerAffinity μ ν)

/-- Any maximal coupling `π` of probability measures `μ` and `ν` satisfies the quadratic Hellinger
diagonal lower bound `H₁/₂(μ, ν) ^ 2 / 2 ≤ π.real (Set.diagonal α)`. -/
theorem hellingerAffinity_sq_div_two_le_measureReal_diagonal_of_isMaximalCoupling
    {π : Measure (α × α)} {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hπ : IsMaximalCoupling π μ ν) :
    InformationTheory.hellingerAffinity μ ν ^ 2 / 2 ≤ π.real (Set.diagonal α) := by
  have : IsProbabilityMeasure π := hπ.isCoupling.isProbabilityMeasure
  have hcompl : π.real (Set.diagonal α)ᶜ = 1 - π.real (Set.diagonal α) :=
    probReal_compl_eq_one_sub measurableSet_diagonal
  have htv := (isMaximalCoupling_iff_two_mul_real_compl_diagonal_eq_tvDist hπ.isCoupling).mp hπ
  have hdiag : π.real (Set.diagonal α) = 1 - MeasureTheory.tvDist μ ν / 2 := by linarith
  rw [hdiag]
  exact hellingerAffinity_sq_div_two_le_one_sub_tvDist_div_two μ ν

end MeasurableDiagonal

end CouplingHellingerBounds

/-! ### Real-Weight Finite-Sum Hellinger API -/

section FiniteSumHelperAPI

/-- Finite-sum Hellinger affinity (Bhattacharyya coefficient) over `s : Finset ι` for real weight
functions `p, q : ι → ℝ`. -/
@[expose]
def hellingerAffinitySum {ι : Type*} (s : Finset ι) (p q : ι → ℝ) : ℝ :=
  ∑ i ∈ s, Real.sqrt (p i * q i)

/-- Definitional unfolding of `ProbabilityTheory.hellingerAffinitySum`. -/
theorem hellingerAffinitySum_def {ι : Type*} (s : Finset ι) (p q : ι → ℝ) :
    hellingerAffinitySum s p q = ∑ i ∈ s, Real.sqrt (p i * q i) := rfl

/-- Symmetry of `ProbabilityTheory.hellingerAffinitySum`. -/
theorem hellingerAffinitySum_comm {ι : Type*} (s : Finset ι) (p q : ι → ℝ) :
    hellingerAffinitySum s p q = hellingerAffinitySum s q p := by
  simp only [hellingerAffinitySum_def, mul_comm]

/-- `ProbabilityTheory.hellingerAffinitySum` is always nonnegative. -/
theorem hellingerAffinitySum_nonneg {ι : Type*} (s : Finset ι) (p q : ι → ℝ) :
    0 ≤ hellingerAffinitySum s p q :=
  Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- AM–GM upper bound on `hellingerAffinitySum` for nonnegative weights on `s`. -/
theorem hellingerAffinitySum_le_half_sum_add {ι : Type*} (s : Finset ι) {p q : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i) :
    hellingerAffinitySum s p q ≤ (∑ i ∈ s, p i + ∑ i ∈ s, q i) / 2 := by
  rw [hellingerAffinitySum_def, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hsq : 0 ≤ (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 := sq_nonneg _
  rw [sub_sq, Real.sq_sqrt (hp i hi), Real.sq_sqrt (hq i hi), mul_assoc,
    ← Real.sqrt_mul (hp i hi)] at hsq
  linarith

/-- For nonnegative weights on `s` with total sums at most `1`, `hellingerAffinitySum s p q ≤ 1`. -/
theorem hellingerAffinitySum_le_one {ι : Type*} (s : Finset ι) {p q : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hp_sum : ∑ i ∈ s, p i ≤ 1) (hq_sum : ∑ i ∈ s, q i ≤ 1) :
    hellingerAffinitySum s p q ≤ 1 := by
  have h := hellingerAffinitySum_le_half_sum_add s hp hq
  linarith

/-- Conservation identity for finite sums of minima and absolute differences:
`2 * ∑ i ∈ s, min (p i) (q i) + ∑ i ∈ s, |p i - q i| = ∑ i ∈ s, p i + ∑ i ∈ s, q i`. -/
theorem two_mul_sum_min_add_sum_abs {ι : Type*} (s : Finset ι) (p q : ι → ℝ) :
    2 * ∑ i ∈ s, min (p i) (q i) + ∑ i ∈ s, |p i - q i| = ∑ i ∈ s, p i + ∑ i ∈ s, q i := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases le_total (p i) (q i) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- Overlap-to-$\ell^1$ identity for unit-sum real weights on `s : Finset ι`:
`∑ i ∈ s, min (p i) (q i) = 1 - (1 / 2) * ∑ i ∈ s, |p i - q i|`. -/
theorem sum_min_eq_one_sub_half_sum_abs {ι : Type*} (s : Finset ι) {p q : ι → ℝ}
    (hp_sum : ∑ i ∈ s, p i = 1) (hq_sum : ∑ i ∈ s, q i = 1) :
    ∑ i ∈ s, min (p i) (q i) = 1 - (1 / 2 : ℝ) * ∑ i ∈ s, |p i - q i| := by
  have h := two_mul_sum_min_add_sum_abs s p q
  rw [hp_sum, hq_sum] at h
  linarith

/-- Cauchy–Schwarz quadratic lower bound on the discrete overlap sum: for nonnegative weights
on `s` with total sums at most `1`, `hellingerAffinitySum s p q ^ 2 / 2 ≤ ∑ i ∈ s, min (p i) (q i)`.
-/
theorem hellingerAffinitySum_sq_div_two_le_sum_min {ι : Type*} (s : Finset ι) {p q : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hp_sum : ∑ i ∈ s, p i ≤ 1) (hq_sum : ∑ i ∈ s, q i ≤ 1) :
    hellingerAffinitySum s p q ^ 2 / 2 ≤ ∑ i ∈ s, min (p i) (q i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i ↦ Real.sqrt (min (p i) (q i))) (fun i ↦ Real.sqrt (max (p i) (q i)))
  have hprod : (∑ i ∈ s, Real.sqrt (min (p i) (q i)) * Real.sqrt (max (p i) (q i))) =
      hellingerAffinitySum s p q := by
    rw [hellingerAffinitySum_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Real.sqrt_mul (le_min (hp i hi) (hq i hi)), min_mul_max]
  have hmin_sq : (∑ i ∈ s, Real.sqrt (min (p i) (q i)) ^ 2) = ∑ i ∈ s, min (p i) (q i) :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (le_min (hp i hi) (hq i hi))
  have hmax_sq : (∑ i ∈ s, Real.sqrt (max (p i) (q i)) ^ 2) = ∑ i ∈ s, max (p i) (q i) :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (le_max_of_le_left (hp i hi))
  have hmax_le : ∑ i ∈ s, max (p i) (q i) ≤ 2 := by
    calc ∑ i ∈ s, max (p i) (q i)
        ≤ ∑ i ∈ s, (p i + q i) := Finset.sum_le_sum fun i hi ↦
          max_le (le_add_of_nonneg_right (hq i hi)) (le_add_of_nonneg_left (hp i hi))
      _ = ∑ i ∈ s, p i + ∑ i ∈ s, q i := Finset.sum_add_distrib
      _ ≤ 2 := by linarith
  have hmin_nn : 0 ≤ ∑ i ∈ s, min (p i) (q i) :=
    Finset.sum_nonneg fun i hi ↦ le_min (hp i hi) (hq i hi)
  rw [hprod, hmin_sq, hmax_sq] at hcs
  have h2 : hellingerAffinitySum s p q ^ 2 ≤ (∑ i ∈ s, min (p i) (q i)) * 2 :=
    hcs.trans (mul_le_mul_of_nonneg_left hmax_le hmin_nn)
  linarith

private lemma sum_sqrt_add_mul_sq {ι : Type*} (s : Finset ι) {p q : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i) (c : ℝ) (hc : c ^ 2 = 1) :
    ∑ i ∈ s, (Real.sqrt (p i) + c * Real.sqrt (q i)) ^ 2 =
      ∑ i ∈ s, p i + ∑ i ∈ s, q i + 2 * c * hellingerAffinitySum s p q := by
  rw [hellingerAffinitySum_def, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  calc (Real.sqrt (p i) + c * Real.sqrt (q i)) ^ 2
      = Real.sqrt (p i) ^ 2 + c ^ 2 * Real.sqrt (q i) ^ 2 +
          2 * c * (Real.sqrt (p i) * Real.sqrt (q i)) := by ring
    _ = p i + q i + 2 * c * Real.sqrt (p i * q i) := by
      rw [Real.sq_sqrt (hp i hi), Real.sq_sqrt (hq i hi), hc, one_mul,
        Real.sqrt_mul (hp i hi)]

/-- Sharp finite-sum Le Cam bound: for nonnegative weights on `s` with total sums at most `1`,
`1 - √(1 - hellingerAffinitySum s p q ^ 2) ≤ 1 - (1 / 2) * ∑ i ∈ s, |p i - q i|`. -/
theorem one_sub_sqrt_one_sub_hellingerAffinitySum_sq_le_one_sub_half_sum_abs
    {ι : Type*} (s : Finset ι) {p q : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hp_sum : ∑ i ∈ s, p i ≤ 1) (hq_sum : ∑ i ∈ s, q i ≤ 1) :
    1 - Real.sqrt (1 - hellingerAffinitySum s p q ^ 2) ≤
      1 - (1 / 2 : ℝ) * ∑ i ∈ s, |p i - q i| := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i ↦ |Real.sqrt (p i) - Real.sqrt (q i)|)
    (fun i ↦ Real.sqrt (p i) + Real.sqrt (q i))
  have hlhs : (∑ i ∈ s, |Real.sqrt (p i) - Real.sqrt (q i)| *
      (Real.sqrt (p i) + Real.sqrt (q i))) = ∑ i ∈ s, |p i - q i| := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg (p i)) (Real.sqrt_nonneg (q i))),
      ← abs_mul]
    congr 1
    nlinarith [Real.sq_sqrt (hp i hi), Real.sq_sqrt (hq i hi)]
  have hsub_sq : (∑ i ∈ s, |Real.sqrt (p i) - Real.sqrt (q i)| ^ 2) =
      ∑ i ∈ s, p i + ∑ i ∈ s, q i - 2 * hellingerAffinitySum s p q := by
    simp_rw [sq_abs]
    have h := sum_sqrt_add_mul_sq s hp hq (-1) (by norm_num)
    simp only [mul_neg, one_mul, mul_one, neg_mul, ← sub_eq_add_neg] at h
    exact h
  have hadd_sq : (∑ i ∈ s, (Real.sqrt (p i) + Real.sqrt (q i)) ^ 2) =
      ∑ i ∈ s, p i + ∑ i ∈ s, q i + 2 * hellingerAffinitySum s p q := by
    have h := sum_sqrt_add_mul_sq s hp hq 1 (by norm_num)
    simp only [one_mul, mul_one] at h
    exact h
  rw [hlhs, hsub_sq, hadd_sq] at hcs
  have hsum_nn : 0 ≤ ∑ i ∈ s, p i + ∑ i ∈ s, q i :=
    add_nonneg (Finset.sum_nonneg hp) (Finset.sum_nonneg hq)
  have hsum_le2 : ∑ i ∈ s, p i + ∑ i ∈ s, q i ≤ 2 :=
    (add_le_add hp_sum hq_sum).trans_eq (by norm_num)
  have hsq_le : ((1 / 2 : ℝ) * ∑ i ∈ s, |p i - q i|) ^ 2 ≤
      1 - hellingerAffinitySum s p q ^ 2 := by
    have h4 : (∑ i ∈ s, |p i - q i|) ^ 2 ≤ 4 * (1 - hellingerAffinitySum s p q ^ 2) := by
      nlinarith [hsum_nn, hsum_le2]
    linarith
  have hhalf_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i ∈ s, |p i - q i| :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hsqrt : (1 / 2 : ℝ) * ∑ i ∈ s, |p i - q i| ≤
      Real.sqrt (1 - hellingerAffinitySum s p q ^ 2) := by
    rw [← Real.sqrt_sq hhalf_nn]
    exact Real.sqrt_le_sqrt hsq_le
  linarith

/-- **Quadratic finite-sum Hellinger lower bound**: for nonnegative weights on `s` with total sums
at most `1`, `hellingerAffinitySum s p q ^ 2 / 2 ≤ 1 - (1 / 2) * ∑ i ∈ s, |p i - q i|`. -/
theorem hellingerAffinitySum_sq_div_two_le_one_sub_half_sum_abs
    {ι : Type*} (s : Finset ι) {p q : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hp_sum : ∑ i ∈ s, p i ≤ 1) (hq_sum : ∑ i ∈ s, q i ≤ 1) :
    hellingerAffinitySum s p q ^ 2 / 2 ≤ 1 - (1 / 2 : ℝ) * ∑ i ∈ s, |p i - q i| := by
  have hmin := hellingerAffinitySum_sq_div_two_le_sum_min s hp hq hp_sum hq_sum
  have hcons := two_mul_sum_min_add_sum_abs s p q
  linarith

end FiniteSumHelperAPI

/-! ### Probability-Weight Bridge to Discrete Dirac Mixtures -/

section ProbabilityWeightMeasureBridge

/-- On a finite type, any Dirac mixture
`Measure.sum (fun a ↦ ENNReal.ofReal (p a) • Measure.dirac a)` is a finite measure. -/
theorem isFiniteMeasure_sum_ofReal_dirac {α : Type*} [Finite α] [MeasurableSpace α]
    (p : α → ℝ) :
    IsFiniteMeasure (Measure.sum fun a : α ↦ ENNReal.ofReal (p a) • Measure.dirac a) := by
  cases nonempty_fintype α
  refine ⟨?_⟩
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun a _ ↦
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (Measure.dirac a) univ)

/-- Nonnegative unit-sum weights `p : α → ℝ` define a probability measure via
`Measure.sum (fun a ↦ ENNReal.ofReal (p a) • Measure.dirac a)`. -/
theorem isProbabilityMeasure_sum_ofReal_dirac {α : Type*} [Fintype α] [MeasurableSpace α]
    {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a : α, p a = 1) :
    IsProbabilityMeasure (Measure.sum fun a : α ↦ ENNReal.ofReal (p a) • Measure.dirac a) := by
  refine ⟨?_⟩
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hp0 a), hp1, ENNReal.ofReal_one]

/-- Real singleton mass of a nonnegative Dirac mixture
`Measure.sum (fun a ↦ ENNReal.ofReal (p a) • Measure.dirac a)` recovers `p x`. -/
theorem measureReal_sum_ofReal_dirac_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (x : α) :
    (Measure.sum fun a : α ↦ ENNReal.ofReal (p a) • Measure.dirac a).real {x} = p x := by
  classical
  cases nonempty_fintype α
  rw [measureReal_def, Measure.sum_apply _ (measurableSet_singleton x), tsum_fintype]
  simp only [_root_.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton x), indicator_singleton, Pi.one_apply]
  rw [Finset.sum_eq_single x (fun a _ hax ↦ by simp [Ne.symm hax]) (by simp)]
  simp [ENNReal.toReal_ofReal (hp0 x)]

/-- Hellinger affinity of two nonnegative finite-type Dirac mixtures equals
`hellingerAffinitySum Finset.univ p q`. -/
theorem hellingerAffinity_sum_ofReal_dirac {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a) :
    InformationTheory.hellingerAffinity
      (Measure.sum fun a : α ↦ ENNReal.ofReal (p a) • Measure.dirac a)
      (Measure.sum fun a : α ↦ ENNReal.ofReal (q a) • Measure.dirac a) =
      hellingerAffinitySum Finset.univ p q := by
  have : IsFiniteMeasure (Measure.sum fun a : α ↦ ENNReal.ofReal (p a) • Measure.dirac a) :=
    isFiniteMeasure_sum_ofReal_dirac p
  have : IsFiniteMeasure (Measure.sum fun a : α ↦ ENNReal.ofReal (q a) • Measure.dirac a) :=
    isFiniteMeasure_sum_ofReal_dirac q
  rw [hellingerAffinity_fintype, hellingerAffinitySum_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [measureReal_sum_ofReal_dirac_singleton hp0 a, measureReal_sum_ofReal_dirac_singleton hq0 a]

/-- Extended Hellinger affinity of two nonnegative finite-type Dirac mixtures equals
`ENNReal.ofReal (hellingerAffinitySum Finset.univ p q)`. -/
theorem ehellingerAffinity_sum_ofReal_dirac {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a) :
    InformationTheory.ehellingerAffinity
      (Measure.sum fun a : α ↦ ENNReal.ofReal (p a) • Measure.dirac a)
      (Measure.sum fun a : α ↦ ENNReal.ofReal (q a) • Measure.dirac a) =
      ENNReal.ofReal (hellingerAffinitySum Finset.univ p q) := by
  have : IsFiniteMeasure (Measure.sum fun a : α ↦ ENNReal.ofReal (p a) • Measure.dirac a) :=
    isFiniteMeasure_sum_ofReal_dirac p
  have : IsFiniteMeasure (Measure.sum fun a : α ↦ ENNReal.ofReal (q a) • Measure.dirac a) :=
    isFiniteMeasure_sum_ofReal_dirac q
  rw [InformationTheory.ehellingerAffinity_eq_ofReal_hellingerAffinity,
    hellingerAffinity_sum_ofReal_dirac hp0 hq0]

/-- Total variation distance of two nonnegative finite-type Dirac mixtures equals
`∑ a, |p a - q a|`. -/
theorem tvDist_sum_ofReal_dirac {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a) :
    MeasureTheory.tvDist
      (Measure.sum fun a : α ↦ ENNReal.ofReal (p a) • Measure.dirac a)
      (Measure.sum fun a : α ↦ ENNReal.ofReal (q a) • Measure.dirac a) =
      ∑ a : α, |p a - q a| := by
  have : IsFiniteMeasure (Measure.sum fun a : α ↦ ENNReal.ofReal (p a) • Measure.dirac a) :=
    isFiniteMeasure_sum_ofReal_dirac p
  have : IsFiniteMeasure (Measure.sum fun a : α ↦ ENNReal.ofReal (q a) • Measure.dirac a) :=
    isFiniteMeasure_sum_ofReal_dirac q
  rw [MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [measureReal_sum_ofReal_dirac_singleton hp0 a, measureReal_sum_ofReal_dirac_singleton hq0 a]

/-- Probability-scale total variation distance `tvDist / 2` of two nonnegative finite-type Dirac
mixtures equals `(1 / 2 : ℝ) * ∑ a, |p a - q a|`. -/
theorem tvDist_div_two_sum_ofReal_dirac {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a) :
    MeasureTheory.tvDist
      (Measure.sum fun a : α ↦ ENNReal.ofReal (p a) • Measure.dirac a)
      (Measure.sum fun a : α ↦ ENNReal.ofReal (q a) • Measure.dirac a) / 2 =
      (1 / 2 : ℝ) * ∑ a : α, |p a - q a| := by
  rw [tvDist_sum_ofReal_dirac hp0 hq0]
  ring

/-- Diagonal probability of `dobrushinCoupling` for two finite-type Dirac-mixture probability
measures equals `∑ a, min (p a) (q a)`. -/
theorem dobrushinCoupling_real_diagonal_sum_ofReal_dirac {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableEq α] {p q : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a)
    (hp1 : ∑ a : α, p a = 1) (hq1 : ∑ a : α, q a = 1) :
    (dobrushinCoupling
      (Measure.sum fun a : α ↦ ENNReal.ofReal (p a) • Measure.dirac a)
      (Measure.sum fun a : α ↦ ENNReal.ofReal (q a) • Measure.dirac a)).real (Set.diagonal α) =
      ∑ a : α, min (p a) (q a) := by
  have : IsProbabilityMeasure
      (Measure.sum fun a : α ↦ ENNReal.ofReal (p a) • Measure.dirac a) :=
    isProbabilityMeasure_sum_ofReal_dirac hp0 hp1
  have : IsProbabilityMeasure
      (Measure.sum fun a : α ↦ ENNReal.ofReal (q a) • Measure.dirac a) :=
    isProbabilityMeasure_sum_ofReal_dirac hq0 hq1
  rw [dobrushinCoupling_real_diagonal, tvDist_div_two_sum_ofReal_dirac hp0 hq0,
    ← sum_min_eq_one_sub_half_sum_abs Finset.univ hp1 hq1]

end ProbabilityWeightMeasureBridge

/-! ### Nontrivial Positive and Negative Witnesses on `Bool` -/

section BoolWitnesses

/-- **Strictly interior positive witness on `Bool`**: the Pythagorean probability laws
`(9/25, 16/25)` and `(25/169, 144/169)` have strictly positive mass everywhere and strictly separate
all terms of the Hellinger–TV–Dobrushin chain:
`0 < H ^ 2 / 2 = 3969/8450 < 1 - √(1 - H ^ 2) = 49/65 < 1 - tvDist/2 = 3329/4225 < H = 63/65 < 1`.
-/
theorem exists_bool_hellingerAffinity_strict_chain :
    ∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
      InformationTheory.hellingerAffinity μ ν = 63 / 65 ∧
      MeasureTheory.tvDist μ ν / 2 = 896 / 4225 ∧
      (dobrushinCoupling μ ν).real (Set.diagonal Bool) = 3329 / 4225 ∧
      0 < InformationTheory.hellingerAffinity μ ν ^ 2 / 2 ∧
      InformationTheory.hellingerAffinity μ ν ^ 2 / 2 <
        1 - Real.sqrt (1 - InformationTheory.hellingerAffinity μ ν ^ 2) ∧
      1 - Real.sqrt (1 - InformationTheory.hellingerAffinity μ ν ^ 2) <
        1 - MeasureTheory.tvDist μ ν / 2 ∧
      (dobrushinCoupling μ ν).real (Set.diagonal Bool) <
        InformationTheory.hellingerAffinity μ ν ∧
      InformationTheory.hellingerAffinity μ ν < 1 := by
  let p : Bool → ℝ := fun b ↦ if b then 16 / 25 else 9 / 25
  let q : Bool → ℝ := fun b ↦ if b then 144 / 169 else 25 / 169
  have hp0 : ∀ b, 0 ≤ p b := fun b ↦ by cases b <;> dsimp [p] <;> norm_num
  have hq0 : ∀ b, 0 ≤ q b := fun b ↦ by cases b <;> dsimp [q] <;> norm_num
  have hp1 : ∑ b : Bool, p b = 1 := by rw [Fintype.sum_bool]; dsimp [p]; norm_num
  have hq1 : ∑ b : Bool, q b = 1 := by rw [Fintype.sum_bool]; dsimp [q]; norm_num
  let μ : Measure Bool := Measure.sum fun b ↦ ENNReal.ofReal (p b) • Measure.dirac b
  let ν : Measure Bool := Measure.sum fun b ↦ ENNReal.ofReal (q b) • Measure.dirac b
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_sum_ofReal_dirac hp0 hp1
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_sum_ofReal_dirac hq0 hq1
  have haff : InformationTheory.hellingerAffinity μ ν = 63 / 65 := by
    rw [hellingerAffinity_sum_ofReal_dirac hp0 hq0, hellingerAffinitySum_def, Fintype.sum_bool]
    dsimp [p, q]
    rw [show (16 / 25 : ℝ) * (144 / 169) = (48 / 65) ^ 2 by norm_num,
      show (9 / 25 : ℝ) * (25 / 169) = (15 / 65) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  have htv : MeasureTheory.tvDist μ ν / 2 = 896 / 4225 := by
    rw [tvDist_div_two_sum_ofReal_dirac hp0 hq0, Fintype.sum_bool]
    dsimp [p, q]
    norm_num
  have hdob : (dobrushinCoupling μ ν).real (Set.diagonal Bool) = 3329 / 4225 := by
    rw [dobrushinCoupling_real_diagonal, htv]
    norm_num
  have hne : μ ≠ ν := by
    intro heq
    have hfalse := congrArg (fun m : Measure Bool ↦ m.real {false}) heq
    rw [measureReal_sum_ofReal_dirac_singleton hp0 false,
      measureReal_sum_ofReal_dirac_singleton hq0 false] at hfalse
    dsimp [p, q] at hfalse
    norm_num at hfalse
  have hsqrt : Real.sqrt (1 - (63 / 65 : ℝ) ^ 2) = 16 / 65 := by
    rw [show (1 : ℝ) - (63 / 65 : ℝ) ^ 2 = (16 / 65) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨μ, ν, hμ, hν, hne, haff, htv, hdob, ?_, ?_, ?_, ?_, ?_⟩
  · rw [haff]; norm_num
  · rw [haff, hsqrt]; norm_num
  · rw [haff, hsqrt, htv]; norm_num
  · rw [hdob, haff]; norm_num
  · rw [haff]; norm_num

/-- **Boundary orthogonal witness on `Bool`**: `Measure.dirac true` and `Measure.dirac false`
attain exact equality at zero in `hellingerAffinity_sq_div_two_le_dobrushinCoupling_diagonal`. -/
theorem bool_dirac_true_false_hellingerAffinity_and_dobrushin :
    InformationTheory.hellingerAffinity (Measure.dirac true) (Measure.dirac false) = 0 ∧
      MeasureTheory.tvDist (Measure.dirac true) (Measure.dirac false) / 2 = 1 ∧
      (dobrushinCoupling (Measure.dirac true) (Measure.dirac false)).real
        (Set.diagonal Bool) = 0 := by
  have haff :
      InformationTheory.hellingerAffinity (Measure.dirac true) (Measure.dirac false) = 0 := by
    rw [hellingerAffinity_fintype, Fintype.sum_bool]
    simp [Measure.real]
  have htv : MeasureTheory.tvDist (Measure.dirac true) (Measure.dirac false) / 2 = 1 := by
    rw [MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype, Fintype.sum_bool]
    simp [Measure.real]
  have hdob : (dobrushinCoupling (Measure.dirac true) (Measure.dirac false)).real
      (Set.diagonal Bool) = 0 := by
    rw [dobrushinCoupling_real_diagonal, htv]
    norm_num
  exact ⟨haff, htv, hdob⟩

/-- **Negative witness on `Bool` (maximality is necessary)**: for the uniform law `μ` on `Bool`,
the anti-diagonal coupling `π = 2⁻¹ • δ_{(false, true)} + 2⁻¹ • δ_{(true, false)}` satisfies
`TauCeti.IsCoupling π μ μ` yet assigns `0` mass to `Set.diagonal Bool`, strictly below
`InformationTheory.hellingerAffinity μ μ ^ 2 / 2 = 1 / 2`. -/
theorem exists_bool_isCoupling_diagonal_lt_hellingerAffinity_sq_div_two :
    ∃ (μ : Measure Bool) (π : Measure (Bool × Bool)),
      IsProbabilityMeasure μ ∧ TauCeti.IsCoupling π μ μ ∧
      π.real (Set.diagonal Bool) < InformationTheory.hellingerAffinity μ μ ^ 2 / 2 := by
  let μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  let π : Measure (Bool × Bool) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (false, true) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (true, false)
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hfst : π.fst = μ := by
    ext s hs
    rw [Measure.fst_apply hs]
    simp only [π, μ, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (measurable_fst hs)]
    by_cases h0 : false ∈ s <;> by_cases h1 : true ∈ s <;> simp [h0, h1]
  have hsnd : π.snd = μ := by
    ext s hs
    rw [Measure.snd_apply hs]
    simp only [π, μ, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (measurable_snd hs)]
    by_cases h0 : false ∈ s <;> by_cases h1 : true ∈ s <;> simp [h0, h1]
  have hdiag : π (Set.diagonal Bool) = 0 := by
    simp [π, Set.mem_diagonal_iff]
  have haff : InformationTheory.hellingerAffinity μ μ = 1 := by
    rw [InformationTheory.hellingerAffinity_self, probReal_univ]
  refine ⟨μ, π, hμ, ⟨hfst, hsnd⟩, ?_⟩
  rw [measureReal_def, hdiag, ENNReal.toReal_zero, haff]
  norm_num

/-- **Negative witness on `Bool` (probability normalization is necessary)**: for the constant
unnormalized weight `p = fun _ : Bool ↦ 2` (sum `4 > 1`) and its induced measure `μ`, the finite-sum
upper bound `1`, finite-sum TV inequality, measure TV inequality, and Dobrushin diagonal inequality
all fail strictly. -/
theorem exists_bool_unnormalized_hellingerAffinity_sq_div_two_gt :
    ∃ (p q : Bool → ℝ) (μ ν : Measure Bool),
      (∀ b, 0 ≤ p b) ∧ (∀ b, 0 ≤ q b) ∧
      IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      1 < hellingerAffinitySum Finset.univ p q ∧
      1 - (1 / 2 : ℝ) * ∑ b : Bool, |p b - q b| < hellingerAffinitySum Finset.univ p q ^ 2 / 2 ∧
      1 - MeasureTheory.tvDist μ ν / 2 < InformationTheory.hellingerAffinity μ ν ^ 2 / 2 ∧
      (dobrushinCoupling μ ν).real (Set.diagonal Bool) <
        InformationTheory.hellingerAffinity μ ν ^ 2 / 2 := by
  let p : Bool → ℝ := fun _ ↦ 2
  let μ : Measure Bool := Measure.sum fun b ↦ ENNReal.ofReal (p b) • Measure.dirac b
  have hp0 : ∀ b, 0 ≤ p b := fun _ ↦ by norm_num
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_sum_ofReal_dirac p
  have hsum_aff : hellingerAffinitySum Finset.univ p p = 4 := by
    rw [hellingerAffinitySum_def, Fintype.sum_bool]
    dsimp [p]
    rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have haff : InformationTheory.hellingerAffinity μ μ = 4 := by
    rw [hellingerAffinity_sum_ofReal_dirac hp0 hp0, hsum_aff]
  have htv : MeasureTheory.tvDist μ μ / 2 = 0 := by
    rw [tvDist_self, zero_div]
  have hdob : (dobrushinCoupling μ μ).real (Set.diagonal Bool) = 4 := by
    rw [dobrushinCoupling_self, measureReal_def, Measure.diagonalCoupling_apply μ
      measurableSet_diagonal]
    have hset : {x : Bool | (x, x) ∈ Set.diagonal Bool} = Set.univ := by
      ext x; simp
    rw [hset, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype, Fintype.sum_bool]
    simp only [p, ENNReal.ofReal_ofNat, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one,
      ENNReal.toReal_add ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
    norm_num
  refine ⟨p, p, μ, μ, hp0, hp0, hfin, hfin, ?_, ?_, ?_, ?_⟩
  · rw [hsum_aff]; norm_num
  · rw [hsum_aff]; norm_num
  · rw [haff, htv]; norm_num
  · rw [haff, hdob]; norm_num

/-- **Scalar sharpness witness**: the hypothesis `h ≤ 1` in
`sq_div_two_le_one_sub_sqrt_one_sub_sq` cannot be dropped (`h = 2` fails). -/
theorem not_sq_div_two_le_one_sub_sqrt_one_sub_sq_two :
    ¬ ((2 : ℝ) ^ 2 / 2 ≤ 1 - Real.sqrt (1 - (2 : ℝ) ^ 2)) := by
  have hneg : (1 : ℝ) - (2 : ℝ) ^ 2 ≤ 0 := by norm_num
  rw [Real.sqrt_eq_zero'.mpr hneg]
  norm_num

end BoolWitnesses

end ProbabilityTheory
