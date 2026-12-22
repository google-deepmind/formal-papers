/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.AntiConcentration.PoissonBinomial
public import PaperLib.Probability.GeneratingFunction.HarperDarroch
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.PoissonBinomial.Moments
import TauCeti.Probability.Distributions.PoissonBinomial.Transforms

/-!
# Log-Concavity, Mode Localization, and Discrete Curvature for Poisson–Binomial Laws

Standard Lean axioms results establishing discrete log-concavity, integer-mean mode localization,
Chebyshev modal lower bounds, and Fourier-analytic finite-difference and discrete curvature bounds
for `TauCeti.Probability.poissonBinomialMeasure p`.

## Main declarations

* `ProbabilityTheory.poissonBinomialMeasure_real_singleton_logConcave`
* `ProbabilityTheory.poissonBinomialMeasure_real_singleton_le_of_local_mode`
* `ProbabilityTheory.isDiscreteMode_poissonBinomialMeasure_of_sum_eq`
* `ProbabilityTheory.sum_poissonBinomialMeasure_real_singleton`
* `ProbabilityTheory.sum_mul_poissonBinomialMeasure_real_singleton`
* `ProbabilityTheory.sum_sq_sub_mean_mul_poissonBinomialMeasure_real_singleton`
* `ProbabilityTheory.poissonBinomialMeasure_real_singleton_ge_of_sum_eq`
* `ProbabilityTheory.abs_poissonBinomialMeasure_add_one_sub_sub_one_le`
* `ProbabilityTheory.abs_poissonBinomialMeasure_sub_avg_le`
* `ProbabilityTheory.poissonBinomialMeasure_sq_sub_mul_le`
* `ProbabilityTheory.poissonBinomialMeasure_ratio_gap_le_of_sum_eq`
* `ProbabilityTheory.poissonBinomialCurvature_heterogeneous_witness`

## References

* Evan T. R. Rosenman, Santiago Olivella, *Recalibration of Predictive Models as Approximate
  Probabilistic Updates*, arXiv:2112.06674 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Finset MeasureTheory Polynomial ProbabilityTheory Real Set TauCeti.Probability
open scoped Topology unitInterval

namespace ProbabilityTheory

/-! ### 1. Generating-polynomial bridge and log-concavity -/

section LogConcavity

private def polyIntCoeff (P : ℝ[X]) (n : ℤ) : ℝ :=
  if 0 ≤ n then P.coeff n.toNat else 0

private def IsStrongLogConcaveIntSeq (a : ℤ → ℝ) : Prop :=
  (∀ n, 0 ≤ a n) ∧ ∀ m n r : ℤ, m ≤ n → 0 ≤ r → a (m - r) * a (n + r) ≤ a m * a n

private lemma polyIntCoeff_ofNat (P : ℝ[X]) (k : ℕ) : polyIntCoeff P (k : ℤ) = P.coeff k := by
  simp [polyIntCoeff]

private lemma polyIntCoeff_one_eq (n : ℤ) :
    polyIntCoeff (1 : ℝ[X]) n = if n = 0 then 1 else 0 := by
  unfold polyIntCoeff; split_ifs with h1 h2 h2
  · simp [h2]
  · rw [coeff_one]; simp [show n.toNat ≠ 0 by omega]
  · omega
  · rfl

private lemma polyIntCoeff_one_isStrongLogConcave :
    IsStrongLogConcaveIntSeq (polyIntCoeff (1 : ℝ[X])) := by
  have hnn : ∀ n, 0 ≤ polyIntCoeff (1 : ℝ[X]) n := fun n ↦ by
    rw [polyIntCoeff_one_eq]; split_ifs <;> norm_num
  refine ⟨hnn, fun m n r hmn hr ↦ ?_⟩
  by_cases h1 : m - r = 0
  · by_cases h2 : n + r = 0
    · simp [show m = 0 by omega, show n = 0 by omega, show r = 0 by omega]
    · simp only [polyIntCoeff_one_eq (n + r), h2, ↓reduceIte, mul_zero]
      exact mul_nonneg (hnn m) (hnn n)
  · simp only [polyIntCoeff_one_eq (m - r), h1, ↓reduceIte, zero_mul]
    exact mul_nonneg (hnn m) (hnn n)

private lemma polyIntCoeff_mul_bernoulliFactor (P : ℝ[X]) (q : ℝ) (n : ℤ) :
    polyIntCoeff (P * bernoulliFactor q) n =
      (1 - q) * polyIntCoeff P n + q * polyIntCoeff P (n - 1) := by
  unfold polyIntCoeff
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
    cases k with
    | zero =>
      have hneg : ¬ (0 : ℤ) ≤ (0 : ℕ) - 1 := by omega
      simp only [hneg, ↓reduceIte, mul_zero]
      rw [add_zero, bernoulliFactor_def, mul_add, coeff_add, coeff_mul_C, ← mul_assoc,
        mul_comm (P * C q) X, coeff_X_mul_zero, add_zero, mul_comm]
    | succ k =>
      have hpos : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) - 1 := by omega
      have hto : (((k + 1 : ℕ) : ℤ) - 1).toNat = k := by omega
      simp only [hpos, ↓reduceIte, hto]
      rw [bernoulliFactor_def, mul_add, coeff_add, coeff_mul_C, ← mul_assoc, coeff_mul_X,
        coeff_mul_C]; ring
  · have hneg : ¬ 0 ≤ n - 1 := by omega
    simp only [hn, hneg, ↓reduceIte, mul_zero, add_zero]

private lemma isStrongLogConcaveIntSeq_bernoulliStep {a : ℤ → ℝ}
    (ha : IsStrongLogConcaveIntSeq a) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsStrongLogConcaveIntSeq (fun n ↦ (1 - q) * a n + q * a (n - 1)) := by
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  refine ⟨fun n ↦ add_nonneg (mul_nonneg h1q (ha.1 n)) (mul_nonneg hq0 (ha.1 (n - 1))), ?_⟩
  intro m n r hmn hr
  have h1 : a (m - r) * a (n + r) ≤ a m * a n := ha.2 m n r hmn hr
  have h2 : a (m - r - 1) * a (n + r - 1) ≤ a (m - 1) * a (n - 1) := by
    convert ha.2 (m - 1) (n - 1) r (by omega) hr using 2 <;> congr 1 <;> omega
  have h3 : a (m - r - 1) * a (n + r) ≤ a (m - 1) * a n := by
    convert ha.2 (m - 1) n r (by omega) hr using 2; congr 1; omega
  have h4 : a (m - r) * a (n + r - 1) ≤ a m * a (n - 1) := by
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · simp
    · rcases eq_or_lt_of_le hmn with rfl | hlt
      · have := ha.2 (m - 1) m (r - 1) (by omega) (by omega)
        rw [mul_comm (a (m - 1))] at this
        convert this using 2 <;> congr 1 <;> omega
      · convert ha.2 m (n - 1) r (by omega) hr using 2; congr 1; omega
  have hdiff :
      ((1 - q) * a m + q * a (m - 1)) * ((1 - q) * a n + q * a (n - 1)) -
        ((1 - q) * a (m - r) + q * a (m - r - 1)) * ((1 - q) * a (n + r) + q * a (n + r - 1)) =
      (1 - q) ^ 2 * (a m * a n - a (m - r) * a (n + r)) +
        q ^ 2 * (a (m - 1) * a (n - 1) - a (m - r - 1) * a (n + r - 1)) +
        (1 - q) * q * ((a m * a (n - 1) - a (m - r) * a (n + r - 1)) +
          (a (m - 1) * a n - a (m - r - 1) * a (n + r))) := by ring
  nlinarith [sq_nonneg (1 - q), sq_nonneg q, mul_nonneg h1q hq0]

private lemma poissonBinomialMeasure_real_singleton_eq_coeff_prod
    {ι : Type*} [Fintype ι] (p : ι → unitInterval) (k : ℕ) :
    (poissonBinomialMeasure p).real {k} = (∏ j : ι, bernoulliFactor (p j : ℝ)).coeff k := by
  classical
  have hprod : ∏ j : ι, bernoulliFactor (p j : ℝ) =
      ∑ s : Finset ι, C (poissonBinomialWeight p s : ℝ) * X ^ s.card := by
    have hrew : ∏ j : ι, bernoulliFactor (p j : ℝ) =
        ∏ j ∈ Finset.univ, (C (p j : ℝ) * X + C (1 - (p j : ℝ))) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [bernoulliFactor_def, add_comm]
    rw [hrew, Finset.prod_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h1 : ∏ j ∈ s, (C (p j : ℝ) * X) = C (∏ j ∈ s, (p j : ℝ)) * X ^ s.card := by
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const]
    have h2 : ∏ j ∈ Finset.univ \ s, C (1 - (p j : ℝ)) = C (∏ j ∈ sᶜ, (1 - (p j : ℝ))) := by
      rw [← Finset.compl_eq_univ_sdiff, ← map_prod]
    rw [h1, h2, mul_right_comm, ← map_mul]; congr 2
    rw [poissonBinomialWeight_def]; push_cast; simp [unitInterval.coe_symm_eq]
  rw [hprod, finsetSum_coeff, poissonBinomialMeasure_real_singleton,
    Finset.powersetCard_eq_filter, Finset.powerset_univ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [coeff_C_mul_X_pow]; by_cases hsk : s.card = k <;> simp [hsk, Ne.symm]

/-- **Log-concavity of Poisson–binomial distributions**: for every finite family of success
probabilities `p : ι → [0, 1]` and every `k ∈ ℕ`,
`P({k}) * P({k + 2}) ≤ P({k + 1}) ^ 2`. -/
theorem poissonBinomialMeasure_real_singleton_logConcave {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (k : ℕ) :
    (TauCeti.Probability.poissonBinomialMeasure p).real {k} *
        (TauCeti.Probability.poissonBinomialMeasure p).real {k + 2} ≤
      (TauCeti.Probability.poissonBinomialMeasure p).real {k + 1} ^ 2 := by
  classical
  have hstrong : ∀ s : Finset ι,
      IsStrongLogConcaveIntSeq (polyIntCoeff (∏ j ∈ s, bernoulliFactor (p j : ℝ))) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using polyIntCoeff_one_isStrongLogConcave
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, mul_comm]
      have heq : polyIntCoeff ((∏ j ∈ s, bernoulliFactor (p j : ℝ)) * bernoulliFactor (p a : ℝ)) =
          fun n ↦ (1 - (p a : ℝ)) * polyIntCoeff (∏ j ∈ s, bernoulliFactor (p j : ℝ)) n +
            (p a : ℝ) * polyIntCoeff (∏ j ∈ s, bernoulliFactor (p j : ℝ)) (n - 1) :=
        funext fun n ↦ polyIntCoeff_mul_bernoulliFactor _ _ n
      rw [heq]; exact isStrongLogConcaveIntSeq_bernoulliStep ih (p a).property.1 (p a).property.2
  have hspec := (hstrong Finset.univ).2 ((k + 1 : ℕ) : ℤ) ((k + 1 : ℕ) : ℤ) 1 le_rfl zero_le_one
  rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
    show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by omega,
    polyIntCoeff_ofNat, polyIntCoeff_ofNat, polyIntCoeff_ofNat, ← sq] at hspec
  simpa only [poissonBinomialMeasure_real_singleton_eq_coeff_prod] using hspec

end LogConcavity

/-! ### 2. Local mode criterion and integer-mean mode localization -/

section ModeLocalization

private lemma poissonBinomialMeasure_real_singleton_pos {ι : Type*} [Fintype ι]
    {p : ι → unitInterval} (hp : ∀ j, (p j : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ}
    (hk : k ≤ Fintype.card ι) : 0 < (poissonBinomialMeasure p).real {k} := by
  classical
  have hne : poissonBinomialMeasure p {k} ≠ 0 := by
    rw [poissonBinomialMeasure_singleton_ne_zero_iff]
    have h1 : (Finset.univ.filter fun i : ι ↦ p i = 1) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro h; have hv : (p i : ℝ) = 1 := by simpa using congrArg Subtype.val h
      linarith [(hp i).2]
    have h0 : (Finset.univ.filter fun i : ι ↦ p i ≠ 0) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro h; have hv : (p i : ℝ) = 0 := by simpa using congrArg Subtype.val h
      linarith [(hp i).1]
    rw [h1, h0, Finset.card_empty, Finset.card_univ]; exact ⟨Nat.zero_le k, hk⟩
  rw [measureReal_def]; exact ENNReal.toReal_pos hne (measure_ne_top _ _)

/-- **Local-to-global mode criterion**: for a non-degenerate Poisson–binomial distribution with
all `p j ∈ (0, 1)`, any interior index `1 ≤ m ≤ |ι|` whose point mass dominates both immediate
neighbors `m - 1` and `m + 1` is a global discrete mode. -/
theorem poissonBinomialMeasure_real_singleton_le_of_local_mode {ι : Type*} [Fintype ι]
    {p : ι → unitInterval} (hp : ∀ j, (p j : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m ≤ Fintype.card ι)
    (hleft : (TauCeti.Probability.poissonBinomialMeasure p).real {m - 1} ≤
      (TauCeti.Probability.poissonBinomialMeasure p).real {m})
    (hright : (TauCeti.Probability.poissonBinomialMeasure p).real {m + 1} ≤
      (TauCeti.Probability.poissonBinomialMeasure p).real {m}) :
    IsDiscreteMode (TauCeti.Probability.poissonBinomialMeasure p) m := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm1
  let a : ℕ → ℝ := fun k ↦ (poissonBinomialMeasure p).real {k}
  have hdec : ∀ d : ℕ, a (m' + 1 + d + 1) ≤ a (m' + 1 + d) := fun d ↦ by
    induction d with
    | zero => simpa [a] using hright
    | succ d ih =>
      by_cases hle : m' + 1 + d ≤ Fintype.card ι
      · have hpos := poissonBinomialMeasure_real_singleton_pos hp hle
        have hlc := poissonBinomialMeasure_real_singleton_logConcave p (m' + 1 + d)
        have ha1 : 0 ≤ a (m' + 1 + d + 1) := measureReal_nonneg
        rw [show m' + 1 + (d + 1) = m' + 1 + d + 1 by omega,
          show m' + 1 + d + 1 + 1 = m' + 1 + d + 2 by omega]
        exact le_of_mul_le_mul_left (by nlinarith) hpos
      · have hzero : a (m' + 1 + (d + 1) + 1) = 0 := by
          dsimp [a]; rw [measureReal_def, poissonBinomialMeasure_singleton_eq_zero p (by omega),
            ENNReal.toReal_zero]
        rw [hzero]; exact measureReal_nonneg
  have hinc : ∀ d : ℕ, d + 1 ≤ m' + 1 → a (m' + 1 - (d + 1)) ≤ a (m' + 1 - d) := fun d hd ↦ by
    induction d with
    | zero => simpa [a] using hleft
    | succ d ih =>
      have hpos : 0 < a (m' + 1 - d) := poissonBinomialMeasure_real_singleton_pos hp (by omega)
      have hlc : a (m' + 1 - (d + 2)) * a (m' + 1 - d) ≤ a (m' + 1 - (d + 1)) ^ 2 := by
        have h0 := poissonBinomialMeasure_real_singleton_logConcave p (m' + 1 - (d + 2))
        rwa [show m' + 1 - (d + 2) + 1 = m' + 1 - (d + 1) by omega,
          show m' + 1 - (d + 2) + 2 = m' + 1 - d by omega] at h0
      have ih' := ih (by omega); have ha1 : 0 ≤ a (m' + 1 - (d + 1)) := measureReal_nonneg
      exact le_of_mul_le_mul_right (by nlinarith) hpos
  rw [isDiscreteMode_iff]; intro k
  rcases le_total k (m' + 1) with hkm | hmk
  · obtain ⟨d, hd, rfl⟩ : ∃ d ≤ m' + 1, k = m' + 1 - d := ⟨m' + 1 - k, by omega, by omega⟩
    clear hkm; induction d with
    | zero => simp
    | succ d ih => exact (hinc d hd).trans (ih (by omega))
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    clear hmk; induction d with
    | zero => simp
    | succ d ih => exact (hdec d).trans ih

private lemma prod_bernoulliFactor_eq_subtype_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → unitInterval) (i : ι) :
    ∏ j : ι, bernoulliFactor (p j : ℝ) =
      (∏ j : {j : ι // j ≠ i}, bernoulliFactor (p j.val : ℝ)) * bernoulliFactor (p i : ℝ) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
  exact congrArg (· * _) (Finset.prod_subtype (p := (· ≠ i)) (Finset.univ.erase i) (by simp) _)

private lemma poissonBinomialMeasure_leaveOneOut_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → unitInterval) (i : ι) :
    (poissonBinomialMeasure p).real {0} =
      (1 - (p i : ℝ)) * (poissonBinomialMeasure (fun j : {j : ι // j ≠ i} ↦ p j.val)).real {0} := by
  rw [poissonBinomialMeasure_real_singleton_eq_coeff_prod,
    poissonBinomialMeasure_real_singleton_eq_coeff_prod, prod_bernoulliFactor_eq_subtype_mul p i,
    ← polyIntCoeff_ofNat, polyIntCoeff_mul_bernoulliFactor]; simp [polyIntCoeff]

private lemma poissonBinomialMeasure_leaveOneOut_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → unitInterval) (i : ι) (k : ℕ) :
    (poissonBinomialMeasure p).real {k + 1} =
      (1 - (p i : ℝ)) *
          (poissonBinomialMeasure (fun j : {j : ι // j ≠ i} ↦ p j.val)).real {k + 1} +
        (p i : ℝ) * (poissonBinomialMeasure (fun j : {j : ι // j ≠ i} ↦ p j.val)).real {k} := by
  rw [poissonBinomialMeasure_real_singleton_eq_coeff_prod,
    poissonBinomialMeasure_real_singleton_eq_coeff_prod,
    poissonBinomialMeasure_real_singleton_eq_coeff_prod, prod_bernoulliFactor_eq_subtype_mul p i,
    ← polyIntCoeff_ofNat, polyIntCoeff_mul_bernoulliFactor,
    show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega, polyIntCoeff_ofNat, polyIntCoeff_ofNat]

private lemma derivative_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ[X]) :
    derivative (∏ j ∈ s, f j) = ∑ i ∈ s, derivative (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
    rw [Finset.erase_insert_of_ne (by rintro rfl; exact ha hi), Finset.prod_insert (by simp [ha]),
      mul_left_comm]

private lemma sum_mul_leaveOneOut_poissonBinomialMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → unitInterval) (k : ℕ) :
    ∑ i : ι, (p i : ℝ) * (poissonBinomialMeasure (fun j : {j : ι // j ≠ i} ↦ p j.val)).real {k} =
      ((k + 1 : ℕ) : ℝ) * (poissonBinomialMeasure p).real {k + 1} := by
  have hderiv : derivative (∏ j : ι, bernoulliFactor (p j : ℝ)) =
      ∑ i : ι, C (p i : ℝ) * (∏ j : {j : ι // j ≠ i}, bernoulliFactor (p j.val : ℝ)) := by
    rw [derivative_finset_prod]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [derivative_bernoulliFactor]
    exact congrArg (_ * ·) (Finset.prod_subtype (p := (· ≠ i)) (Finset.univ.erase i) (by simp) _)
  have hcoeff := congrArg (fun Q : ℝ[X] ↦ Q.coeff k) hderiv
  rw [coeff_derivative, finsetSum_coeff] at hcoeff
  rw [poissonBinomialMeasure_real_singleton_eq_coeff_prod, mul_comm]; push_cast; rw [hcoeff]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [coeff_C_mul, poissonBinomialMeasure_real_singleton_eq_coeff_prod]

/-- **Integer-mean mode theorem for Poisson–binomial distributions**: if `p j ∈ (0, 1)` for all
`j` and the mean `∑ j, p j` equals an integer `D` with `1 ≤ D < |ι|`, then `D` is a global
discrete mode of `TauCeti.Probability.poissonBinomialMeasure p`. -/
theorem isDiscreteMode_poissonBinomialMeasure_of_sum_eq {ι : Type*} [Fintype ι]
    {p : ι → unitInterval} (hp : ∀ j, (p j : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {D : ℕ}
    (hD1 : 1 ≤ D) (hD2 : D < Fintype.card ι) (hsum : ∑ j : ι, (p j : ℝ) = (D : ℝ)) :
    IsDiscreteMode (TauCeti.Probability.poissonBinomialMeasure p) D := by
  classical
  let a : ℕ → ℝ := fun k ↦ (poissonBinomialMeasure p).real {k}
  let a_sub : ι → ℕ → ℝ := fun i k ↦
    (poissonBinomialMeasure (fun j : {j : ι // j ≠ i} ↦ p j.val)).real {k}
  have hne : (Finset.univ : Finset ι).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
  have hcard_sub (i : ι) : Fintype.card {j : ι // j ≠ i} = Fintype.card ι - 1 := by
    simp [Fintype.card_subtype_compl]
  have hp_sub (i : ι) : ∀ j : {j : ι // j ≠ i}, (p j.val : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      fun j ↦ hp j.val
  have hsum_id : ∑ i : ι, (p i : ℝ) * a_sub i (D - 1) = (D : ℝ) * a D := by
    simpa only [show D - 1 + 1 = D by omega, a, a_sub] using
      sum_mul_leaveOneOut_poissonBinomialMeasure p (D - 1)
  have hrecD (i : ι) : a D = (1 - (p i : ℝ)) * a_sub i D + (p i : ℝ) * a_sub i (D - 1) := by
    simpa only [show D - 1 + 1 = D by omega, a, a_sub] using
      poissonBinomialMeasure_leaveOneOut_succ p i (D - 1)
  have hright : a (D + 1) ≤ a D := by
    by_contra! hgt
    have hlt_all : ∀ i : ι, a_sub i (D - 1) < a D := fun i ↦ by
      have hp0 := (hp i).1; have h1p := sub_pos.mpr (hp i).2
      rcases le_or_gt (a_sub i (D + 1)) (a_sub i D) with hle | hlt
      · have hrec1 := poissonBinomialMeasure_leaveOneOut_succ p i D
        have haD_lt : a D < a_sub i D := by nlinarith
        nlinarith [hrecD i]
      · have hposD : 0 < a_sub i D :=
          poissonBinomialMeasure_real_singleton_pos (hp_sub i) (by rw [hcard_sub]; omega)
        have hlc : a_sub i (D - 1) * a_sub i (D + 1) ≤ a_sub i D ^ 2 := by
          simpa only [show D - 1 + 1 = D by omega, show D - 1 + 2 = D + 1 by omega, a_sub] using
            poissonBinomialMeasure_real_singleton_logConcave
              (fun j : {j : ι // j ≠ i} ↦ p j.val) (D - 1)
        have hsub_lt : a_sub i (D - 1) < a_sub i D := by nlinarith
        nlinarith [hrecD i]
    have hstrict := Finset.sum_lt_sum_of_nonempty hne fun i _ ↦
      mul_lt_mul_of_pos_left (hlt_all i) (hp i).1
    rw [hsum_id, ← Finset.sum_mul, hsum] at hstrict; exact lt_irrefl _ hstrict
  have hleft : a (D - 1) ≤ a D := by
    by_contra! hgt
    have hlt_all : ∀ i : ι, a D < a_sub i (D - 1) := fun i ↦ by
      have hp0 := (hp i).1; have h1p := sub_pos.mpr (hp i).2
      rcases eq_or_lt_of_le hD1 with rfl | hD2'
      · have h0 := poissonBinomialMeasure_leaveOneOut_zero p i
        have hpos0 : 0 < a_sub i 0 :=
          poissonBinomialMeasure_real_singleton_pos (hp_sub i) (by omega)
        nlinarith
      · have hrec_prev : a (D - 1) =
            (1 - (p i : ℝ)) * a_sub i (D - 1) + (p i : ℝ) * a_sub i (D - 2) := by
          simpa only [show D - 2 + 1 = D - 1 by omega, a, a_sub] using
            poissonBinomialMeasure_leaveOneOut_succ p i (D - 2)
        rcases le_or_gt (a_sub i (D - 2)) (a_sub i (D - 1)) with hle | hlt
        · nlinarith
        · have hpos1 : 0 < a_sub i (D - 1) :=
            poissonBinomialMeasure_real_singleton_pos (hp_sub i) (by rw [hcard_sub]; omega)
          have hlc : a_sub i (D - 2) * a_sub i D ≤ a_sub i (D - 1) ^ 2 := by
            simpa only [show D - 2 + 1 = D - 1 by omega, show D - 2 + 2 = D by omega, a_sub] using
              poissonBinomialMeasure_real_singleton_logConcave
                (fun j : {j : ι // j ≠ i} ↦ p j.val) (D - 2)
          have hsub_lt : a_sub i D < a_sub i (D - 1) := by nlinarith
          nlinarith [hrecD i, mul_lt_mul_of_pos_left hsub_lt h1p]
    have hstrict := Finset.sum_lt_sum_of_nonempty hne fun i _ ↦
      mul_lt_mul_of_pos_left (hlt_all i) (hp i).1
    rw [hsum_id, ← Finset.sum_mul, hsum] at hstrict; exact lt_irrefl _ hstrict
  exact poissonBinomialMeasure_real_singleton_le_of_local_mode hp hD1 hD2.le hleft hright

end ModeLocalization

/-! ### 3. Finite-sum moments and Chebyshev lower bound at an integer mean -/

section MomentsAndChebyshev

private lemma sum_mul_poissonBinomialMeasure_real_singleton_eq_integral
    {ι : Type*} [Fintype ι] (p : ι → unitInterval) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (Fintype.card ι + 1), f k * (poissonBinomialMeasure p).real {k} =
      ∫ k, f k ∂poissonBinomialMeasure p := by
  classical
  rw [integral_poissonBinomialMeasure]; simp only [smul_eq_mul]
  calc ∑ k ∈ Finset.range (Fintype.card ι + 1), f k * (poissonBinomialMeasure p).real {k}
      = ∑ k ∈ Finset.range (Fintype.card ι + 1),
          ∑ s ∈ Finset.univ.filter (fun s : Finset ι ↦ s.card = k),
            (poissonBinomialWeight p s : ℝ) * f s.card := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [poissonBinomialMeasure_real_singleton, Finset.powersetCard_eq_filter,
          Finset.powerset_univ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2, mul_comm]
    _ = ∑ s : Finset ι, (poissonBinomialWeight p s : ℝ) * f s.card :=
        Finset.sum_fiberwise_of_maps_to
          (fun s _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le s.card_le_univ)) _

/-- The finite sum of singleton point masses of `TauCeti.Probability.poissonBinomialMeasure p`
over `0, ..., |ι|` equals `1`. -/
theorem sum_poissonBinomialMeasure_real_singleton {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) :
    ∑ k ∈ Finset.range (Fintype.card ι + 1),
      (TauCeti.Probability.poissonBinomialMeasure p).real {k} = 1 := by
  simpa using sum_mul_poissonBinomialMeasure_real_singleton_eq_integral p (fun _ ↦ 1)

/-- First-moment finite-sum identity for `TauCeti.Probability.poissonBinomialMeasure p`:
`∑ k ≤ |ι|, k * P({k}) = ∑ j, p j`. -/
theorem sum_mul_poissonBinomialMeasure_real_singleton {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) :
    ∑ k ∈ Finset.range (Fintype.card ι + 1),
      (k : ℝ) * (TauCeti.Probability.poissonBinomialMeasure p).real {k} =
      ∑ j : ι, (p j : ℝ) := by
  rw [sum_mul_poissonBinomialMeasure_real_singleton_eq_integral p (fun k ↦ (k : ℝ))]
  have hmap : ∫ x : ℝ, x ∂(poissonBinomialMeasure p).map (Nat.cast : ℕ → ℝ) =
      ∫ k : ℕ, (k : ℝ) ∂poissonBinomialMeasure p :=
    integral_map Measurable.of_discrete.aemeasurable measurable_id.aestronglyMeasurable
  rw [← hmap, integral_id_map_cast_poissonBinomialMeasure]

/-- Centered second-moment finite-sum identity for `TauCeti.Probability.poissonBinomialMeasure p`:
`∑ k ≤ |ι|, (k - ∑ j, p j) ^ 2 * P({k}) = poissonBinomialVar p`. -/
theorem sum_sq_sub_mean_mul_poissonBinomialMeasure_real_singleton {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) :
    ∑ k ∈ Finset.range (Fintype.card ι + 1),
      ((k : ℝ) - ∑ j : ι, (p j : ℝ)) ^ 2 *
        (TauCeti.Probability.poissonBinomialMeasure p).real {k} =
      poissonBinomialVar p := by
  rw [sum_mul_poissonBinomialMeasure_real_singleton_eq_integral p
    (fun k ↦ ((k : ℝ) - ∑ j : ι, (p j : ℝ)) ^ 2)]
  let ν := (poissonBinomialMeasure p).map (Nat.cast : ℕ → ℝ)
  have hmap : ∫ x : ℝ, (x - ∑ j : ι, (p j : ℝ)) ^ 2 ∂ν =
      ∫ k : ℕ, ((k : ℝ) - ∑ j : ι, (p j : ℝ)) ^ 2 ∂poissonBinomialMeasure p :=
    integral_map Measurable.of_discrete.aemeasurable (by fun_prop)
  rw [← hmap, ← integral_id_map_cast_poissonBinomialMeasure p]
  change ∫ x : ℝ, (id x - ∫ y : ℝ, id y ∂ν) ^ 2 ∂ν = poissonBinomialVar p
  rw [← variance_eq_integral measurable_id.aemeasurable, ← poissonBinomialVar_eq_variance]

/-- **Chebyshev lower bound at an integer mean**: if `p j ∈ (0, 1)` for all `j` and
`∑ j, p j = D` with `1 ≤ D < |ι|`, then `(3 / 4) / (4 * σ + 1) ≤ P({D})`. -/
theorem poissonBinomialMeasure_real_singleton_ge_of_sum_eq {ι : Type*} [Fintype ι]
    {p : ι → unitInterval} (hp : ∀ j, (p j : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {D : ℕ}
    (hD1 : 1 ≤ D) (hD2 : D < Fintype.card ι) (hsum : ∑ j : ι, (p j : ℝ) = (D : ℝ)) :
    (3 / 4 : ℝ) / (4 * poissonBinomialStdDev p + 1) ≤
      (TauCeti.Probability.poissonBinomialMeasure p).real {D} := by
  classical
  let s : ℝ := poissonBinomialStdDev p
  let v : ℝ := poissonBinomialVar p
  let a : ℕ → ℝ := fun k ↦ (poissonBinomialMeasure p).real {k}
  have hv_pos : 0 < v := by
    rw [poissonBinomialVar_pos_iff]
    obtain ⟨j₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    exact ⟨j₀, mul_pos (hp j₀).1 (sub_pos.mpr (hp j₀).2)⟩
  have hs_nn : 0 ≤ s := poissonBinomialStdDev_nonneg p
  let S : Finset ℕ := Finset.range (Fintype.card ι + 1)
  let S_in : Finset ℕ := S.filter fun k ↦ |(k : ℝ) - (D : ℝ)| ≤ 2 * s
  let S_out : Finset ℕ := S.filter fun k ↦ ¬ |(k : ℝ) - (D : ℝ)| ≤ 2 * s
  have hsplit : ∑ k ∈ S_in, a k + ∑ k ∈ S_out, a k = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not]; exact sum_poissonBinomialMeasure_real_singleton p
  have hout : ∑ k ∈ S_out, a k ≤ 1 / 4 := by
    have h4v : 4 * v * ∑ k ∈ S_out, a k ≤ v := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ S_out, 4 * v * a k
          ≤ ∑ k ∈ S_out, ((k : ℝ) - (D : ℝ)) ^ 2 * a k := Finset.sum_le_sum fun k hk ↦ by
            have hgt : 2 * s < |(k : ℝ) - (D : ℝ)| := not_le.mp (Finset.mem_filter.mp hk).2
            have hsq1 : (2 * s) ^ 2 ≤ ((k : ℝ) - (D : ℝ)) ^ 2 := by
              simpa [sq_abs] using pow_le_pow_left₀ (by positivity) hgt.le 2
            have hs2 : s ^ 2 = v := sq_poissonBinomialStdDev p
            exact mul_le_mul_of_nonneg_right (by nlinarith) measureReal_nonneg
        _ ≤ ∑ k ∈ S, ((k : ℝ) - (D : ℝ)) ^ 2 * a k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ mul_nonneg (sq_nonneg _) measureReal_nonneg
        _ = v := by simpa only [hsum, a, v] using
            sum_sq_sub_mean_mul_poissonBinomialMeasure_real_singleton p
    nlinarith
  have hmode := isDiscreteMode_poissonBinomialMeasure_of_sum_eq hp hD1 hD2 hsum
  have hsum_le : ∑ k ∈ S_in, a k ≤ (S_in.card : ℝ) * a D :=
    (Finset.sum_le_sum fun k _ ↦ hmode k).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  let r : ℕ := ⌊2 * s⌋₊
  have hr_le : (r : ℝ) ≤ 2 * s := Nat.floor_le (by positivity)
  have hr_lt : 2 * s < (r : ℝ) + 1 := Nat.lt_floor_add_one (2 * s)
  have hsub : S_in ⊆ Finset.Icc (D - r) (D + r) := fun k hk ↦ by
    have habs := abs_le.mp (Finset.mem_filter.mp hk).2
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_cases hrD : r ≤ D
      · have hlt : D - r < k + 1 := by
          exact_mod_cast (by rw [Nat.cast_sub hrD, Nat.cast_add, Nat.cast_one]; linarith :
            ((D - r : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ))
        omega
      · omega
    · have hlt : k < D + r + 1 := by
        exact_mod_cast (by push_cast; linarith : (k : ℝ) < ((D + r + 1 : ℕ) : ℝ))
      omega
  have hcard : (S_in.card : ℝ) ≤ 4 * s + 1 := by
    have hnat : S_in.card ≤ 2 * r + 1 := by
      have h1 := Finset.card_le_card hsub; rw [Nat.card_Icc] at h1; omega
    have hcast : (S_in.card : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast; linarith
  rw [div_le_iff₀ (by positivity : 0 < 4 * s + 1)]
  have haD_nn : 0 ≤ a D := measureReal_nonneg
  nlinarith

end MomentsAndChebyshev

/-! ### 4. Fourier difference and discrete curvature bounds -/

section FourierCurvature

private lemma continuous_charFun_map_cast_poissonBinomialMeasure {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) :
    Continuous fun θ : ℝ ↦
      charFun ((poissonBinomialMeasure p).map (Nat.cast : ℕ → ℝ)) (2 * Real.pi * θ) := by
  have hEq :
      (fun θ : ℝ ↦ charFun ((poissonBinomialMeasure p).map (Nat.cast : ℕ → ℝ)) (2 * Real.pi * θ)) =
        fun θ : ℝ ↦
          ∏ i, (1 - (p i : ℂ) + (p i : ℂ) * Complex.exp (Complex.I * ↑(2 * Real.pi * θ))) :=
    funext fun θ ↦ charFun_map_cast_poissonBinomialMeasure p (2 * Real.pi * θ)
  rw [hEq]; fun_prop

private lemma abs_poissonBinomialMeasure_linear_comb_le {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) {D : ℕ} (hD : 1 ≤ D) (c₁ c₂ c₃ : ℝ) (w : ℝ → ℂ) (b : ℝ → ℝ)
    (hw_cont : Continuous w) (hb_cont : Continuous b)
    (hwb : ∀ θ, ‖w θ‖ ≤ b θ) (hbsymm : ∀ θ, b (1 - θ) = b θ)
    (hw_eq : ∀ θ,
      (c₁ : ℂ) * Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) + (c₂ : ℂ) +
        (c₃ : ℂ) * Complex.exp (((-2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) = w θ) :
    |c₁ * (poissonBinomialMeasure p).real {D - 1} + c₂ * (poissonBinomialMeasure p).real {D} +
      c₃ * (poissonBinomialMeasure p).real {D + 1}| ≤
      2 * ∫ θ in (0 : ℝ)..(1 / 2),
        b θ * Real.exp (-2 * poissonBinomialVar p * Real.sin (Real.pi * θ) ^ 2) := by
  let μ := poissonBinomialMeasure p
  let φ : ℝ → ℂ := fun θ ↦ charFun (μ.map (Nat.cast : ℕ → ℝ)) (2 * Real.pi * θ)
  let e : ℕ → ℝ → ℂ := fun k θ ↦ Complex.exp (-2 * Real.pi * θ * (k : ℂ) * Complex.I) * φ θ
  have hφ_cont : Continuous φ := continuous_charFun_map_cast_poissonBinomialMeasure p
  have he_cont (k : ℕ) : Continuous (e k) := Continuous.mul (by fun_prop) hφ_cont
  have hcmul (c : ℝ) (k : ℕ) :
      c * μ.real {k} = (∫ θ in (0 : ℝ)..1, (c : ℂ) • e k θ).re := by
    rw [poissonBinomialMeasure_real_singleton_eq_integral_charFun p k,
      intervalIntegral.integral_smul]
    simp [Complex.mul_re, e, φ, μ]
  let f : ℝ → ℂ := fun θ ↦ w θ * Complex.exp (-2 * Real.pi * θ * (D : ℂ) * Complex.I) * φ θ
  let g : ℝ → ℝ := fun θ ↦ b θ * Real.exp (-2 * poissonBinomialVar p * Real.sin (Real.pi * θ) ^ 2)
  have hval : c₁ * μ.real {D - 1} + c₂ * μ.real {D} + c₃ * μ.real {D + 1} =
      (∫ θ in (0 : ℝ)..1, f θ).re := by
    rw [hcmul c₁ (D - 1), hcmul c₂ D, hcmul c₃ (D + 1), ← Complex.add_re, ← Complex.add_re]
    have hi1 : IntervalIntegrable (fun θ ↦ (c₁ : ℂ) • e (D - 1) θ) volume 0 1 :=
      ((he_cont (D - 1)).const_smul (c₁ : ℂ)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun θ ↦ (c₂ : ℂ) • e D θ) volume 0 1 :=
      ((he_cont D).const_smul (c₂ : ℂ)).intervalIntegrable 0 1
    have hi3 : IntervalIntegrable (fun θ ↦ (c₃ : ℂ) • e (D + 1) θ) volume 0 1 :=
      ((he_cont (D + 1)).const_smul (c₃ : ℂ)).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_add (hi1.add hi2) hi3]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hm : Complex.exp (-2 * Real.pi * θ * ((D - 1 : ℕ) : ℂ) * Complex.I) =
        Complex.exp (-2 * Real.pi * θ * (D : ℂ) * Complex.I) *
          Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, Nat.cast_sub hD, Nat.cast_one]; congr 1; push_cast; ring
    have hp' : Complex.exp (-2 * Real.pi * θ * ((D + 1 : ℕ) : ℂ) * Complex.I) =
        Complex.exp (-2 * Real.pi * θ * (D : ℂ) * Complex.I) *
          Complex.exp (((-2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    dsimp only [e, f]; rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, hm, hp', ← hw_eq θ]; ring
  have hf_cont : Continuous f := (hw_cont.mul (by fun_prop)).mul hφ_cont
  have hg_cont : Continuous g := hb_cont.mul (by fun_prop)
  have hbound : |c₁ * μ.real {D - 1} + c₂ * μ.real {D} + c₃ * μ.real {D + 1}| ≤
      ∫ θ in (0 : ℝ)..1, g θ := by
    rw [hval]
    calc |(∫ θ in (0 : ℝ)..1, f θ).re| ≤ ‖∫ θ in (0 : ℝ)..1, f θ‖ := Complex.abs_re_le_norm _
      _ ≤ ∫ θ in (0 : ℝ)..1, ‖f θ‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ θ in (0 : ℝ)..1, g θ := intervalIntegral.integral_mono zero_le_one
          (hf_cont.norm.intervalIntegrable 0 1) (hg_cont.intervalIntegrable 0 1) fun θ ↦ by
            have hexp1 : ‖Complex.exp (-2 * Real.pi * θ * (D : ℂ) * Complex.I)‖ = 1 := by
              rw [show -2 * Real.pi * θ * (D : ℂ) * Complex.I =
                  ((-2 * Real.pi * θ * D : ℝ) : ℂ) * Complex.I by push_cast; ring]
              exact Complex.norm_exp_ofReal_mul_I _
            dsimp [f, g]; rw [norm_mul, norm_mul, hexp1, mul_one]
            exact mul_le_mul (hwb θ) (norm_charFun_map_cast_poissonBinomialMeasure_le p θ)
              (norm_nonneg _) ((norm_nonneg _).trans (hwb θ))
  have hsymm : ∫ θ in (1 / 2 : ℝ)..1, g θ = ∫ θ in (0 : ℝ)..(1 / 2), g θ := by
    have hcongr : ∫ θ in (1 / 2 : ℝ)..1, g θ = ∫ θ in (1 / 2 : ℝ)..1, g (1 - θ) :=
      intervalIntegral.integral_congr fun θ _ ↦ by
        dsimp [g]
        rw [hbsymm θ, show Real.pi * (1 - θ) = Real.pi - Real.pi * θ by ring, Real.sin_pi_sub]
    rw [hcongr, intervalIntegral.integral_comp_sub_left g 1]; norm_num
  exact hbound.trans_eq (by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (1 / 2)) (hg_cont.intervalIntegrable (1 / 2) 1),
      hsymm, two_mul])

/-- **Central first-difference Fourier bound**: for any Poisson–binomial distribution with
positive variance `v > 0` and any `D ≥ 1`,
`|(P({D + 1}) - P({D - 1})) / 2| ≤ 1 / (π * v)`. -/
theorem abs_poissonBinomialMeasure_add_one_sub_sub_one_le {ι : Type*} [Fintype ι]
    {p : ι → unitInterval} (hv : 0 < poissonBinomialVar p) {D : ℕ} (hD : 1 ≤ D) :
    |((TauCeti.Probability.poissonBinomialMeasure p).real {D + 1} -
        (TauCeti.Probability.poissonBinomialMeasure p).real {D - 1}) / 2| ≤
      1 / (Real.pi * poissonBinomialVar p) := by
  have hcomb := abs_poissonBinomialMeasure_linear_comb_le p hD (-1 / 2) 0 (1 / 2)
    (fun θ ↦ -Complex.I * (Real.sin (2 * Real.pi * θ) : ℂ))
    (fun θ ↦ |Real.sin (2 * Real.pi * θ)|) (by fun_prop) (by fun_prop)
    (fun θ ↦ by rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs])
    (fun θ ↦ by rw [show 2 * Real.pi * (1 - θ) = 2 * Real.pi - 2 * Real.pi * θ by ring,
      Real.sin_two_pi_sub, abs_neg])
    (fun θ ↦ by
      rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
        show (-2 * Real.pi * θ : ℝ) = -(2 * Real.pi * θ) by ring, Real.cos_neg, Real.sin_neg]
      push_cast; ring)
  rw [show (-1 / 2 : ℝ) * (poissonBinomialMeasure p).real {D - 1} +
      0 * (poissonBinomialMeasure p).real {D} +
      (1 / 2 : ℝ) * (poissonBinomialMeasure p).real {D + 1} =
      ((poissonBinomialMeasure p).real {D + 1} - (poissonBinomialMeasure p).real {D - 1}) / 2 by
    ring] at hcomb
  let v := poissonBinomialVar p; have hv0 : v ≠ 0 := hv.ne'
  let F : ℝ → ℝ := fun θ ↦
    -(1 / (2 * Real.pi * v)) * Real.exp (-2 * v * Real.sin (Real.pi * θ) ^ 2)
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (1 / 2),
      HasDerivAt F (Real.sin (2 * Real.pi * θ) * Real.exp (-2 * v * Real.sin (Real.pi * θ) ^ 2))
        θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun t ↦ Real.pi * t) Real.pi θ := by
      simpa using (hasDerivAt_id θ).const_mul Real.pi
    have h2 : HasDerivAt (fun t ↦ Real.sin (Real.pi * t))
        (Real.cos (Real.pi * θ) * Real.pi) θ :=
      (Real.hasDerivAt_sin (Real.pi * θ)).comp θ h1
    have h3 : HasDerivAt (fun t ↦ Real.sin (Real.pi * t) ^ 2)
        (2 * Real.sin (Real.pi * θ) * (Real.cos (Real.pi * θ) * Real.pi)) θ := by
      simpa [Function.comp_def, pow_one] using
        (hasDerivAt_pow 2 (Real.sin (Real.pi * θ))).comp θ h2
    convert (((h3.const_mul (-2 * v)).exp).const_mul (-(1 / (2 * Real.pi * v)))) using 1
    rw [show 2 * Real.pi * θ = 2 * (Real.pi * θ) by ring, Real.sin_two_mul]
    field_simp [Real.pi_ne_zero, hv0]
  have hcongr : ∫ θ in (0 : ℝ)..(1 / 2),
      |Real.sin (2 * Real.pi * θ)| * Real.exp (-2 * v * Real.sin (Real.pi * θ) ^ 2) =
      ∫ θ in (0 : ℝ)..(1 / 2),
        Real.sin (2 * Real.pi * θ) * Real.exp (-2 * v * Real.sin (Real.pi * θ) ^ 2) :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hθ
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hθ.1])
        (by nlinarith [Real.pi_pos, hθ.2]))]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 (1 / 2))
  refine hcomb.trans ?_
  rw [hcongr, hftc]
  have hF0 : F 0 = -(1 / (2 * Real.pi * v)) := by simp [F]
  have hFhalf : F (1 / 2) = -(1 / (2 * Real.pi * v)) * Real.exp (-2 * v) := by
    dsimp [F]; rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num
  rw [hF0, hFhalf,
    show 2 * (-(1 / (2 * Real.pi * v)) * Real.exp (-2 * v) - -(1 / (2 * Real.pi * v))) =
      (1 - Real.exp (-2 * v)) / (Real.pi * v) by field_simp [Real.pi_ne_zero, hv0]; ring]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_nonneg (-2 * v)])
    (mul_pos Real.pi_pos hv).le

/-- **Central second-difference Fourier bound**: for any Poisson–binomial distribution with
positive variance `v > 0` and any `D ≥ 1`,
`|P({D}) - (P({D - 1}) + P({D + 1})) / 2| ≤ π ^ 2 * √π / (4 * v * σ)`. -/
theorem abs_poissonBinomialMeasure_sub_avg_le {ι : Type*} [Fintype ι]
    {p : ι → unitInterval} (hv : 0 < poissonBinomialVar p) {D : ℕ} (hD : 1 ≤ D) :
    |(TauCeti.Probability.poissonBinomialMeasure p).real {D} -
        ((TauCeti.Probability.poissonBinomialMeasure p).real {D - 1} +
          (TauCeti.Probability.poissonBinomialMeasure p).real {D + 1}) / 2| ≤
      Real.pi ^ 2 * Real.sqrt Real.pi / (4 * poissonBinomialVar p * poissonBinomialStdDev p) := by
  have hcomb := abs_poissonBinomialMeasure_linear_comb_le p hD (-1 / 2) 1 (-1 / 2)
    (fun θ ↦ ((2 * Real.sin (Real.pi * θ) ^ 2 : ℝ) : ℂ)) (fun θ ↦ 2 * Real.sin (Real.pi * θ) ^ 2)
    (by fun_prop) (by fun_prop)
    (fun θ ↦ by rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sin (Real.pi * θ) ^ 2)])
    (fun θ ↦ by rw [show Real.pi * (1 - θ) = Real.pi - Real.pi * θ by ring, Real.sin_pi_sub])
    (fun θ ↦ by
      rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
        show (-2 * Real.pi * θ : ℝ) = -(2 * Real.pi * θ) by ring, Real.cos_neg, Real.sin_neg]
      have hc : Real.cos (2 * Real.pi * θ) = 1 - 2 * Real.sin (Real.pi * θ) ^ 2 := by
        rw [show 2 * Real.pi * θ = 2 * (Real.pi * θ) by ring, Real.cos_two_mul']
        linarith [Real.cos_sq_add_sin_sq (Real.pi * θ)]
      rw [hc]; push_cast; ring)
  rw [show (-1 / 2 : ℝ) * (poissonBinomialMeasure p).real {D - 1} +
      1 * (poissonBinomialMeasure p).real {D} +
      (-1 / 2 : ℝ) * (poissonBinomialMeasure p).real {D + 1} =
      (poissonBinomialMeasure p).real {D} -
        ((poissonBinomialMeasure p).real {D - 1} + (poissonBinomialMeasure p).real {D + 1}) / 2 by
    ring] at hcomb
  let v := poissonBinomialVar p; have hv0 : v ≠ 0 := hv.ne'
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (1 / 2),
      2 * (2 * Real.sin (Real.pi * θ) ^ 2 * Real.exp (-2 * v * Real.sin (Real.pi * θ) ^ 2)) ≤
        (Real.pi ^ 2 / v) * Real.exp (-4 * v * θ ^ 2) := fun θ hθ ↦ by
    have hsin_lo : 2 * θ ≤ Real.sin (Real.pi * θ) := by
      have hJ := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hθ.1)
        (by nlinarith [Real.pi_pos, hθ.2])
      have hc : 2 / Real.pi * (Real.pi * θ) = 2 * θ := by field_simp [Real.pi_ne_zero]
      linarith
    have hsq_lo : 4 * θ ^ 2 ≤ Real.sin (Real.pi * θ) ^ 2 := by
      have := pow_le_pow_left₀ (by linarith [hθ.1]) hsin_lo 2; linarith
    have hsq_hi : Real.sin (Real.pi * θ) ^ 2 ≤ Real.pi ^ 2 * θ ^ 2 := by
      have := pow_le_pow_left₀ (by linarith [hθ.1])
        (Real.sin_le (mul_nonneg Real.pi_pos.le hθ.1)) 2; linarith
    have hexp_le : Real.exp (-2 * v * Real.sin (Real.pi * θ) ^ 2) ≤
        Real.exp (-4 * v * θ ^ 2) * Real.exp (-4 * v * θ ^ 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hv.le])
    have hu : 4 * v * θ ^ 2 * Real.exp (-4 * v * θ ^ 2) ≤ 1 := by
      have h1 : 4 * v * θ ^ 2 ≤ Real.exp (4 * v * θ ^ 2) := by
        linarith [Real.add_one_le_exp (4 * v * θ ^ 2)]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-4 * v * θ ^ 2))
      rwa [← Real.exp_add, show 4 * v * θ ^ 2 + -4 * v * θ ^ 2 = 0 by ring, Real.exp_zero] at h2
    calc 2 * (2 * Real.sin (Real.pi * θ) ^ 2 * Real.exp (-2 * v * Real.sin (Real.pi * θ) ^ 2))
        = (4 * Real.sin (Real.pi * θ) ^ 2) * Real.exp (-2 * v * Real.sin (Real.pi * θ) ^ 2) := by
          ring
      _ ≤ (4 * (Real.pi ^ 2 * θ ^ 2)) *
            (Real.exp (-4 * v * θ ^ 2) * Real.exp (-4 * v * θ ^ 2)) :=
          mul_le_mul (by linarith) hexp_le (Real.exp_nonneg _) (by positivity)
      _ = (Real.pi ^ 2 / v) * (4 * v * θ ^ 2 * Real.exp (-4 * v * θ ^ 2)) *
            Real.exp (-4 * v * θ ^ 2) := by field_simp [hv0]
      _ ≤ (Real.pi ^ 2 / v) * 1 * Real.exp (-4 * v * θ ^ 2) := by gcongr
      _ = (Real.pi ^ 2 / v) * Real.exp (-4 * v * θ ^ 2) := by ring
  refine hcomb.trans ?_
  calc 2 * ∫ θ in (0 : ℝ)..(1 / 2),
          2 * Real.sin (Real.pi * θ) ^ 2 * Real.exp (-2 * v * Real.sin (Real.pi * θ) ^ 2)
      = ∫ θ in (0 : ℝ)..(1 / 2),
          2 * (2 * Real.sin (Real.pi * θ) ^ 2 * Real.exp (-2 * v * Real.sin (Real.pi * θ) ^ 2)) :=
        (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ θ in (0 : ℝ)..(1 / 2), (Real.pi ^ 2 / v) * Real.exp (-4 * v * θ ^ 2) :=
        intervalIntegral.integral_mono_on (by norm_num)
          (Continuous.intervalIntegrable (by fun_prop) 0 (1 / 2))
          (Continuous.intervalIntegrable (by fun_prop) 0 (1 / 2)) hpt
    _ = (Real.pi ^ 2 / v) * ∫ θ in (0 : ℝ)..(1 / 2), Real.exp (-(4 * v) * θ ^ 2) := by
        rw [intervalIntegral.integral_const_mul]; congr 2; funext θ; congr 1; ring
    _ ≤ (Real.pi ^ 2 / v) * ∫ θ in Set.Ioi (0 : ℝ), Real.exp (-(4 * v) * θ ^ 2) := by
        gcongr; rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have h4v : 0 < 4 * v := by positivity
        exact setIntegral_mono_set (integrable_exp_neg_mul_sq h4v).integrableOn
          (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
          (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
    _ = (Real.pi ^ 2 / v) * (Real.sqrt (Real.pi / (4 * v)) / 2) := by rw [integral_gaussian_Ioi]
    _ = Real.pi ^ 2 * Real.sqrt Real.pi / (4 * v * poissonBinomialStdDev p) := by
        have hs_pos : 0 < poissonBinomialStdDev p := by
          rw [poissonBinomialStdDev_def]; exact Real.sqrt_pos.mpr hv
        have hsq4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsq4,
          ← poissonBinomialStdDev_def]
        field_simp [hv0, hs_pos.ne']; ring

/-- **Discrete curvature defect bound**: for any Poisson–binomial distribution with positive
variance `v > 0` and any `D ≥ 1`,
`P({D}) ^ 2 - P({D - 1}) * P({D + 1}) ≤ 6 / v ^ 2`. -/
theorem poissonBinomialMeasure_sq_sub_mul_le {ι : Type*} [Fintype ι]
    {p : ι → unitInterval} (hv : 0 < poissonBinomialVar p) {D : ℕ} (hD : 1 ≤ D) :
    (TauCeti.Probability.poissonBinomialMeasure p).real {D} ^ 2 -
        (TauCeti.Probability.poissonBinomialMeasure p).real {D - 1} *
          (TauCeti.Probability.poissonBinomialMeasure p).real {D + 1} ≤
      6 / poissonBinomialVar p ^ 2 := by
  let a0 := (poissonBinomialMeasure p).real {D}
  let am := (poissonBinomialMeasure p).real {D - 1}
  let ap := (poissonBinomialMeasure p).real {D + 1}
  let v := poissonBinomialVar p; let s := poissonBinomialStdDev p
  have hv0 : v ≠ 0 := hv.ne'
  have hs_pos : 0 < s := by rw [show s = Real.sqrt v from rfl]; exact Real.sqrt_pos.mpr hv
  have hs2 : s ^ 2 = v := sq_poissonBinomialStdDev p
  have hsum_le : a0 + (am + ap) / 2 ≤ Real.sqrt Real.pi / (Real.sqrt 2 * s) := by
    have h0 := poissonBinomialMeasure_real_singleton_le_div_stdDev hs_pos D
    have hm := poissonBinomialMeasure_real_singleton_le_div_stdDev hs_pos (D - 1)
    have hp' := poissonBinomialMeasure_real_singleton_le_div_stdDev hs_pos (D + 1)
    have hEq : 2 * ((Real.sqrt Real.pi / (2 * Real.sqrt 2)) / s) =
        Real.sqrt Real.pi / (Real.sqrt 2 * s) := by
      field_simp [hs_pos.ne', (Real.sqrt_pos.mpr two_pos).ne']
    linarith
  have hterm1 : (a0 - (am + ap) / 2) * (a0 + (am + ap) / 2) ≤
      (Real.pi ^ 3 / (4 * Real.sqrt 2)) / v ^ 2 := by
    have hnn : 0 ≤ a0 + (am + ap) / 2 := by
      have : 0 ≤ a0 := measureReal_nonneg; have : 0 ≤ am := measureReal_nonneg
      have : 0 ≤ ap := measureReal_nonneg; linarith
    calc (a0 - (am + ap) / 2) * (a0 + (am + ap) / 2)
        ≤ |a0 - (am + ap) / 2| * (a0 + (am + ap) / 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hnn
      _ ≤ (Real.pi ^ 2 * Real.sqrt Real.pi / (4 * v * s)) *
            (Real.sqrt Real.pi / (Real.sqrt 2 * s)) :=
          mul_le_mul (abs_poissonBinomialMeasure_sub_avg_le hv hD) hsum_le hnn (by positivity)
      _ = (Real.pi ^ 3 / (4 * Real.sqrt 2)) / v ^ 2 := by
          field_simp [hv0, hs_pos.ne', (Real.sqrt_pos.mpr two_pos).ne']
          rw [Real.sq_sqrt Real.pi_pos.le, hs2]
  have hterm2 : ((ap - am) / 2) ^ 2 ≤ (1 / Real.pi ^ 2) / v ^ 2 := by
    have hsq : ((ap - am) / 2) ^ 2 ≤ (1 / (Real.pi * v)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_poissonBinomialMeasure_add_one_sub_sub_one_le hv hD) 2
    exact hsq.trans_eq (by field_simp [Real.pi_ne_zero, hv0])
  have hnum : Real.pi ^ 3 / (4 * Real.sqrt 2) + 1 / Real.pi ^ 2 ≤ 6 := by
    have hpi_lo : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
    have hsqrt2 : (1.4 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h1 : Real.pi ^ 3 / (4 * Real.sqrt 2) ≤ (3.15 : ℝ) ^ 3 / (4 * 1.4) := by gcongr
    have h2 : 1 / Real.pi ^ 2 ≤ 1 / (3 : ℝ) ^ 2 := by gcongr
    have h3 : (3.15 : ℝ) ^ 3 / (4 * 1.4) + 1 / (3 : ℝ) ^ 2 ≤ 6 := by norm_num
    linarith
  change a0 ^ 2 - am * ap ≤ 6 / v ^ 2
  rw [show a0 ^ 2 - am * ap =
    (a0 - (am + ap) / 2) * (a0 + (am + ap) / 2) + ((ap - am) / 2) ^ 2 by ring]
  calc (a0 - (am + ap) / 2) * (a0 + (am + ap) / 2) + ((ap - am) / 2) ^ 2
      ≤ (Real.pi ^ 3 / (4 * Real.sqrt 2)) / v ^ 2 + (1 / Real.pi ^ 2) / v ^ 2 :=
        add_le_add hterm1 hterm2
    _ = (Real.pi ^ 3 / (4 * Real.sqrt 2) + 1 / Real.pi ^ 2) / v ^ 2 := (add_div _ _ _).symm
    _ ≤ 6 / v ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg v)

/-- **Relative curvature gap bound at an integer mean**: if `p j ∈ (0, 1)` for all `j`,
`∑ j, p j = D` with `1 ≤ D < |ι|`, and `534 ≤ poissonBinomialVar p`, then
`P({D}) ^ 2 / (P({D - 1}) * P({D + 1})) - 1 ≤ 1600 / (3 * poissonBinomialVar p)`. -/
theorem poissonBinomialMeasure_ratio_gap_le_of_sum_eq {ι : Type*} [Fintype ι]
    {p : ι → unitInterval} (hp : ∀ j, (p j : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {D : ℕ}
    (hD1 : 1 ≤ D) (hD2 : D < Fintype.card ι) (hsum : ∑ j : ι, (p j : ℝ) = (D : ℝ))
    (hv : 534 ≤ poissonBinomialVar p) :
    (TauCeti.Probability.poissonBinomialMeasure p).real {D} ^ 2 /
        ((TauCeti.Probability.poissonBinomialMeasure p).real {D - 1} *
          (TauCeti.Probability.poissonBinomialMeasure p).real {D + 1}) - 1 ≤
      1600 / (3 * poissonBinomialVar p) := by
  let a0 := (poissonBinomialMeasure p).real {D}
  let am := (poissonBinomialMeasure p).real {D - 1}
  let ap := (poissonBinomialMeasure p).real {D + 1}
  let v := poissonBinomialVar p; let s := poissonBinomialStdDev p
  have hv_pos : 0 < v := lt_of_lt_of_le (by norm_num) hv
  have hv0 : v ≠ 0 := hv_pos.ne'
  have hs_ge1 : 1 ≤ s := by
    rw [show s = Real.sqrt v from rfl, Real.le_sqrt zero_le_one hv_pos.le]; linarith
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
  have hs2 : s ^ 2 = v := sq_poissonBinomialStdDev p
  have hprod_pos : 0 < am * ap :=
    mul_pos (poissonBinomialMeasure_real_singleton_pos hp (by omega))
      (poissonBinomialMeasure_real_singleton_pos hp (by omega))
  have ha0_ge : 3 / (20 * s) ≤ a0 := by
    have hfrac : 3 / (20 * s) ≤ (3 / 4 : ℝ) / (4 * s + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    exact hfrac.trans (poissonBinomialMeasure_real_singleton_ge_of_sum_eq hp hD1 hD2 hsum)
  have ha0_sq : 9 / (400 * v) ≤ a0 ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) ha0_ge 2
    rwa [show (3 / (20 * s)) ^ 2 = 9 / (400 * v) by rw [div_pow, mul_pow, hs2]; norm_num] at hsq
  have hdef : a0 ^ 2 - am * ap ≤ 6 / v ^ 2 := poissonBinomialMeasure_sq_sub_mul_le hv_pos hD1
  have h6_le : 6 / v ^ 2 ≤ 9 / (800 * v) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hv_pos) (by positivity)]; nlinarith
  have hprod_ge : 9 / (800 * v) ≤ am * ap := by
    have hhalf : 9 / (400 * v) - 9 / (800 * v) = 9 / (800 * v) := by field_simp [hv0]; ring
    linarith
  change a0 ^ 2 / (am * ap) - 1 ≤ 1600 / (3 * v)
  rw [div_sub_one hprod_pos.ne']
  calc (a0 ^ 2 - am * ap) / (am * ap)
      ≤ (6 / v ^ 2) / (9 / (800 * v)) := by
        rcases le_or_gt (a0 ^ 2 - am * ap) 0 with hle | hpos
        · exact (div_nonpos_of_nonpos_of_nonneg hle hprod_pos.le).trans (by positivity)
        · exact div_le_div₀ (by positivity) hdef (by positivity) hprod_ge
    _ = 1600 / (3 * v) := by field_simp [hv0]; ring

end FourierCurvature

/-! ### 5. Heterogeneous non-vacuity witness -/

section Witness

private lemma sum_range_two_mul_ite_mod_two (n : ℕ) (a b : ℝ) :
    ∑ k ∈ Finset.range (2 * n), (if k % 2 = 0 then a else b) = (n : ℝ) * (a + b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih]
    have h1 : (2 * n) % 2 = 0 := by omega
    have h2 : (2 * n + 1) % 2 ≠ 0 := by omega
    simp only [h1, ite_true, h2, ite_false, Nat.cast_add, Nat.cast_one]; ring

/-- **Heterogeneous non-vacuity witness**: the alternating `1/4, 3/4` parameter family on
`Fin (2 * 1500)` satisfies `p j ∈ (0, 1)`, is non-constant, has integer mean `1500` and variance
`562.5 ≥ 534`, attains a global discrete mode at `1500`, and satisfies the explicit relative
curvature gap bound `1600 / (3 * v)`. -/
theorem poissonBinomialCurvature_heterogeneous_witness :
    ∃ p : Fin (2 * 1500) → unitInterval,
      (∀ j : Fin (2 * 1500), (p j : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∃ i j : Fin (2 * 1500), (p i : ℝ) ≠ (p j : ℝ)) ∧
      (∑ j : Fin (2 * 1500), (p j : ℝ) = (1500 : ℝ)) ∧
      534 ≤ poissonBinomialVar p ∧
      IsDiscreteMode (TauCeti.Probability.poissonBinomialMeasure p) 1500 ∧
      (TauCeti.Probability.poissonBinomialMeasure p).real {1500} ^ 2 /
          ((TauCeti.Probability.poissonBinomialMeasure p).real {1499} *
            (TauCeti.Probability.poissonBinomialMeasure p).real {1501}) - 1 ≤
        1600 / (3 * poissonBinomialVar p) := by
  let q1 : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let q3 : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let p : Fin (2 * 1500) → unitInterval := fun j ↦ if j.val % 2 = 0 then q1 else q3
  have hp : ∀ j : Fin (2 * 1500), (p j : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := fun j ↦ by
    dsimp [p, q1, q3]; split_ifs <;> norm_num
  have hhet : ∃ i j : Fin (2 * 1500), (p i : ℝ) ≠ (p j : ℝ) :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [p, q1, q3]; norm_num⟩
  have hsum : ∑ j : Fin (2 * 1500), (p j : ℝ) = (1500 : ℝ) := by
    have heq : ∑ j : Fin (2 * 1500), (p j : ℝ) =
        ∑ j : Fin (2 * 1500), (if j.val % 2 = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ)) :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp [p, q1, q3]; split_ifs <;> rfl
    rw [heq, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ if k % 2 = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ)),
      sum_range_two_mul_ite_mod_two]; norm_num
  have hv : 534 ≤ poissonBinomialVar p := by
    rw [poissonBinomialVar_def]
    have hterm : ∀ j : Fin (2 * 1500), (p j : ℝ) * (1 - (p j : ℝ)) = 3 / 16 := fun j ↦ by
      dsimp [p, q1, q3]; split_ifs <;> norm_num
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  exact ⟨p, hp, hhet, hsum, hv,
    isDiscreteMode_poissonBinomialMeasure_of_sum_eq hp (by omega)
      (by simp : 1500 < Fintype.card (Fin (2 * 1500))) hsum,
    poissonBinomialMeasure_ratio_gap_le_of_sum_eq hp (by omega)
      (by simp : 1500 < Fintype.card (Fin (2 * 1500))) hsum hv⟩

end Witness

end ProbabilityTheory
