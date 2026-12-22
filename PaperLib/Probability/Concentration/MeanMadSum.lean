/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.MeanMadAmbiguity
public import Mathlib.Probability.CDF

import PaperLib.Probability.Concentration.Cantelli
import TauCeti.Probability.StochasticOrder.Basic
import TauCeti.Probability.StochasticOrder.Conditional
import TauCeti.Probability.StochasticOrder.Coupling
import TauCeti.Probability.StochasticOrder.Density
import TauCeti.Probability.StochasticOrder.Dispersive
import TauCeti.Probability.StochasticOrder.HazardRate
import TauCeti.Probability.StochasticOrder.Integral
import TauCeti.Probability.StochasticOrder.LikelihoodRatio
import TauCeti.Probability.StochasticOrder.Mixture
import TauCeti.Probability.StochasticOrder.Sequential
import TauCeti.Probability.StochasticOrder.UpperSets
import TauCeti.Probability.StochasticOrder.WeakLimit

/-!
# One-Sided Product Concentration and Truncation Dominance Under Mean–MAD Ambiguity

This module establishes one-sided concentration inequalities for sums of independent nonnegative
random variables under mean–MAD ambiguity, proved unconditionally under standard Lean axioms:

1. **One-sided Chebyshev/Cantelli inequalities for independent `L²` sums**: Cantelli and
   Chebyshev-ratio lower-tail probability bounds for sums of pairwise independent square-integrable
   random variables with uniform mean lower bound and variance upper bound.
2. **Upper-truncated conditioned laws and first-order stochastic dominance**: conditioning a real
   probability law on `(-∞, t)` is stochastically dominated by the original law, transfers to
   coordinate sums on finite product spaces via monotone quantile couplings, and yields explicit
   `L²`, expectation, and Popoviciu variance bounds under
   `ProbabilityTheory.meanMadUpperAmbiguitySet`.
3. **One-sided concentration for mean–MAD product laws**: distributionally robust lower-tail
   concentration inequalities for independent sums without second-moment assumptions, together with
   an explicit two-point product witness.

## Main definitions

* `ProbabilityTheory.condIioMeasure`: Borel measure on `ℝ` obtained by conditioning `P` on the open
  left ray `Set.Iio t = (-∞, t)`.

## Main results

* `ProbabilityTheory.measureReal_sum_ge_of_indepFun`,
  `ProbabilityTheory.measureReal_sum_ge_ratio_of_indepFun`,
  `ProbabilityTheory.measureReal_sum_ge_pi`,
  `ProbabilityTheory.measureReal_sum_ge_ratio_pi`: Cantelli and ratio lower-tail bounds for sums of
  pairwise independent `L²` random variables and heterogeneous product measures.
* `ProbabilityTheory.isProbabilityMeasure_condIioMeasure`,
  `ProbabilityTheory.condIioMeasure_real_Ici_le`, `ProbabilityTheory.cdf_le_condIioMeasure`,
  `ProbabilityTheory.integral_mono_condIioMeasure`,
  `ProbabilityTheory.pi_condIioMeasure_real_sum_ge_le`: upper-truncated conditioned probability
  measures on `ℝ` and coordinatewise stochastic dominance of product sums.
* `ProbabilityTheory.memLp_id_condIioMeasure`,
  `ProbabilityTheory.le_integral_id_condIioMeasure`,
  `ProbabilityTheory.variance_id_condIioMeasure_le`: second-moment integrability, conditional
  expectation lower bound, and Popoviciu variance bound under upper truncation.
* `ProbabilityTheory.measureReal_sum_ge_cantelli_of_mem_meanMadUpper`,
  `ProbabilityTheory.measureReal_sum_ge_of_mem_meanMadUpper`,
  `ProbabilityTheory.measureReal_sum_ge_cantelli_of_mem_meanMad`,
  `ProbabilityTheory.measureReal_sum_ge_of_mem_meanMad`,
  `ProbabilityTheory.exists_nontrivial_meanMad_sum_concentration`: one-sided product concentration
  bounds for `meanMadUpperAmbiguitySet` and `meanMadAmbiguitySet` and two-point witness.

## References

* F. P. Cantelli (1928), *Sui confini della probabilità*, Atti del Congresso Internazionale dei
  Matematici.
* T. Popoviciu (1935), *Sur les équations algébriques ayant toutes leurs racines réelles*,
  Mathematica (Cluj) 9.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
* Tim S. G. van Eck, Pieter Kleer, Johan S. H. van Leeuwaarden, *Robust Optimality of Bundling
  Goods Beyond Finite Variance*, arXiv:2510.04343 (2025) (source licensed under CC BY 4.0).

## Tags

concentration inequality, Cantelli inequality, mean absolute deviation, stochastic dominance,
truncation, distributionally robust, Popoviciu variance
-/

public section

open MeasureTheory Filter Finset
open scoped BigOperators MeasureTheory ProbabilityTheory ENNReal

namespace ProbabilityTheory

private lemma probReal_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} : P.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

/-! ### One-Sided Chebyshev / Cantelli Inequality for Independent Sums -/

section ChebyshevSum

private lemma sum_cantelli_ratio_le {m : ℕ} (hm : 1 ≤ m) {V M μ_min σ ε : ℝ}
    (hV_nn : 0 ≤ V) (hV_le : V ≤ m * σ ^ 2) (hM_ge : (m : ℝ) * μ_min ≤ M)
    (hμ : 0 < μ_min) (hσ : 0 ≤ σ) (hε0 : 0 < ε) :
    V / (V + (M - (1 - ε) * m * μ_min) ^ 2) ≤
      (m * σ ^ 2) / (m * σ ^ 2 + (ε * m * μ_min) ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set a : ℝ := M - (1 - ε) * m * μ_min
  set b : ℝ := ε * m * μ_min
  have hb_pos : 0 < b := mul_pos (mul_pos hε0 hm_pos) hμ
  have hba : b ≤ a := by
    dsimp [a, b]
    linarith
  have ha_pos : 0 < a := hb_pos.trans_le hba
  have hW_nn : 0 ≤ (m : ℝ) * σ ^ 2 := mul_nonneg hm_pos.le (pow_nonneg hσ 2)
  have hVa : 0 < V + a ^ 2 := add_pos_of_nonneg_of_pos hV_nn (sq_pos_of_pos ha_pos)
  have hWb : 0 < (m : ℝ) * σ ^ 2 + b ^ 2 := add_pos_of_nonneg_of_pos hW_nn (sq_pos_of_pos hb_pos)
  rw [div_le_div_iff₀ hVa hWb]
  have hsq : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hb_pos.le hba 2
  have hmul : V * b ^ 2 ≤ ((m : ℝ) * σ ^ 2) * a ^ 2 :=
    mul_le_mul hV_le hsq (sq_nonneg b) hW_nn
  linarith

private lemma cantelli_sum_ratio_le_chebyshev {m : ℕ} (hm : 1 ≤ m) (μ_min σ ε : ℝ)
    (hμ : 0 < μ_min) (hσ : 0 ≤ σ) (hε0 : 0 < ε) :
    (m * σ ^ 2) / (m * σ ^ 2 + (ε * m * μ_min) ^ 2) ≤ σ ^ 2 / (m * ε ^ 2 * μ_min ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hden_pos : 0 < (m : ℝ) * ε ^ 2 * μ_min ^ 2 :=
    mul_pos (mul_pos hm_pos (sq_pos_of_pos hε0)) (sq_pos_of_pos hμ)
  have hW_nn : 0 ≤ (m : ℝ) * σ ^ 2 := mul_nonneg hm_pos.le (pow_nonneg hσ 2)
  have hsq_eq : (ε * m * μ_min) ^ 2 = (m : ℝ) * (m * ε ^ 2 * μ_min ^ 2) := by ring
  have hden_le : (m : ℝ) * (m * ε ^ 2 * μ_min ^ 2) ≤ m * σ ^ 2 + (ε * m * μ_min) ^ 2 := by
    linarith [hsq_eq, hW_nn]
  calc
    (m * σ ^ 2) / (m * σ ^ 2 + (ε * m * μ_min) ^ 2)
        ≤ (m * σ ^ 2) / ((m : ℝ) * (m * ε ^ 2 * μ_min ^ 2)) :=
          div_le_div_of_nonneg_left hW_nn (mul_pos hm_pos hden_pos) hden_le
    _ = σ ^ 2 / (m * ε ^ 2 * μ_min ^ 2) := mul_div_mul_left _ _ hm_pos.ne'

/-- **One-sided Cantelli inequality for independent `L²` sums**: if `m ≥ 1` and
`Y : Fin m → Ω → ℝ` are pairwise independent square-integrable random variables on a probability
space `(Ω, P)` satisfying `μ_min ≤ ∫ ω, Y i ω ∂P` and `Var[Y i; P] ≤ σ ^ 2` for all `i`, with
`0 < μ_min`, `0 ≤ σ`, and `0 < ε`, then
`1 - (m * σ ^ 2) / (m * σ ^ 2 + (ε * m * μ_min) ^ 2) ≤
  P.real {ω | (1 - ε) * m * μ_min ≤ ∑ i, Y i ω}`. -/
theorem measureReal_sum_ge_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 1 ≤ m) {Y : Fin m → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P)
    (hLp : ∀ i, MemLp (Y i) 2 P) {μ_min σ ε : ℝ}
    (hmean : ∀ i, μ_min ≤ ∫ ω, Y i ω ∂P) (hvar : ∀ i, Var[Y i; P] ≤ σ ^ 2)
    (hμ : 0 < μ_min) (hσ : 0 ≤ σ) (hε0 : 0 < ε) :
    1 - (m * σ ^ 2) / (m * σ ^ 2 + (ε * m * μ_min) ^ 2) ≤
      P.real {ω | (1 - ε) * m * μ_min ≤ ∑ i, Y i ω} := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let S : Ω → ℝ := ∑ i, Y i
  have hS_Lp : MemLp S 2 P := memLp_finsetSum' Finset.univ fun i _ ↦ hLp i
  have hM_ge : (m : ℝ) * μ_min ≤ P[S] := by
    have hint : P[S] = ∑ i : Fin m, ∫ ω, Y i ω ∂P := by
      simp only [S, Finset.sum_apply]
      exact integral_finsetSum Finset.univ fun i _ ↦ (hLp i).integrable one_le_two
    have hsum : (m : ℝ) * μ_min ≤ ∑ i : Fin m, ∫ ω, Y i ω ∂P := by
      simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
        Finset.sum_le_sum fun (i : Fin m) (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦ hmean i
    exact hsum.trans_eq hint.symm
  have hV_le : Var[S; P] ≤ (m : ℝ) * σ ^ 2 := by
    have hvar_eq : Var[S; P] = ∑ i : Fin m, Var[Y i; P] :=
      IndepFun.variance_sum (s := Finset.univ) (fun i _ ↦ hLp i)
        (fun i _ j _ hij ↦ hindep hij)
    have hsum : ∑ i : Fin m, Var[Y i; P] ≤ (m : ℝ) * σ ^ 2 := by
      simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
        Finset.sum_le_sum fun (i : Fin m) (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦ hvar i
    exact hvar_eq.trans_le hsum
  set a : ℝ := P[S] - (1 - ε) * m * μ_min
  have ha_pos : 0 < a := by
    have hεm : 0 < ε * m * μ_min := mul_pos (mul_pos hε0 hm_pos) hμ
    dsimp [a]
    linarith
  have hcant := measureReal_le_integral_sub_le_variance_div hS_Lp ha_pos
  have hsub : {ω | (1 - ε) * m * μ_min ≤ ∑ i, Y i ω}ᶜ ⊆ {ω | S ω ≤ P[S] - a} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    have hSω : S ω = ∑ i, Y i ω := Finset.sum_apply ω Finset.univ Y
    dsimp [a]
    linarith
  have hnull : NullMeasurableSet {ω | (1 - ε) * m * μ_min ≤ ∑ i, Y i ω} P := by
    have hset : {ω | (1 - ε) * m * μ_min ≤ ∑ i, Y i ω} = {ω | (1 - ε) * m * μ_min ≤ S ω} := by
      simp only [S, Finset.sum_apply]
    rw [hset]
    exact nullMeasurableSet_le aemeasurable_const hS_Lp.aemeasurable
  have hcompl : P.real {ω | (1 - ε) * m * μ_min ≤ ∑ i, Y i ω} =
      1 - P.real {ω | (1 - ε) * m * μ_min ≤ ∑ i, Y i ω}ᶜ := by
    rw [probReal_compl_eq_one_sub₀ hnull]
    ring
  have htail : P.real {ω | (1 - ε) * m * μ_min ≤ ∑ i, Y i ω}ᶜ ≤
      (m * σ ^ 2) / (m * σ ^ 2 + (ε * m * μ_min) ^ 2) :=
    (measureReal_mono hsub).trans (hcant.trans
      (sum_cantelli_ratio_le hm (variance_nonneg S P) hV_le hM_ge hμ hσ hε0))
  linarith

/-- **One-sided Chebyshev ratio bound for independent `L²` sums**: under the hypotheses of
`ProbabilityTheory.measureReal_sum_ge_of_indepFun`,
`1 - σ ^ 2 / (m * ε ^ 2 * μ_min ^ 2) ≤ P.real {ω | (1 - ε) * m * μ_min ≤ ∑ i, Y i ω}`. -/
theorem measureReal_sum_ge_ratio_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 1 ≤ m) {Y : Fin m → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P)
    (hLp : ∀ i, MemLp (Y i) 2 P) {μ_min σ ε : ℝ}
    (hmean : ∀ i, μ_min ≤ ∫ ω, Y i ω ∂P) (hvar : ∀ i, Var[Y i; P] ≤ σ ^ 2)
    (hμ : 0 < μ_min) (hσ : 0 ≤ σ) (hε0 : 0 < ε) :
    1 - σ ^ 2 / (m * ε ^ 2 * μ_min ^ 2) ≤
      P.real {ω | (1 - ε) * m * μ_min ≤ ∑ i, Y i ω} := by
  have h1 := measureReal_sum_ge_of_indepFun hm hindep hLp hmean hvar hμ hσ hε0
  have h2 := cantelli_sum_ratio_le_chebyshev hm μ_min σ ε hμ hσ hε0
  linarith

/-- **Product-space Cantelli lower-tail inequality**: for `m ≥ 1` and Borel probability measures
`P : Fin m → Measure ℝ` satisfying `MemLp id 2 (P i)`, `μ_min ≤ ∫ x, x ∂(P i)`, and
`Var[id; P i] ≤ σ ^ 2` for all `i`, with `0 < μ_min`, `0 ≤ σ`, and `0 < ε`,
`1 - (m * σ ^ 2) / (m * σ ^ 2 + (ε * m * μ_min) ^ 2) ≤
  (Measure.pi P).real {x | (1 - ε) * m * μ_min ≤ ∑ i, x i}`. -/
theorem measureReal_sum_ge_pi {m : ℕ} (hm : 1 ≤ m) {P : Fin m → Measure ℝ}
    [∀ i, IsProbabilityMeasure (P i)] (hLp : ∀ i, MemLp id 2 (P i)) {μ_min σ ε : ℝ}
    (hmean : ∀ i, μ_min ≤ ∫ x, x ∂(P i)) (hvar : ∀ i, Var[id; P i] ≤ σ ^ 2)
    (hμ : 0 < μ_min) (hσ : 0 ≤ σ) (hε0 : 0 < ε) :
    1 - (m * σ ^ 2) / (m * σ ^ 2 + (ε * m * μ_min) ^ 2) ≤
      (Measure.pi P).real {x | (1 - ε) * m * μ_min ≤ ∑ i, x i} := by
  let Y : Fin m → (Fin m → ℝ) → ℝ := fun i x ↦ x i
  have hindep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) (Measure.pi P) := fun i j hij ↦
    (iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id.aemeasurable).indepFun hij
  have hYLp : ∀ i, MemLp (Y i) 2 (Measure.pi P) := fun i ↦
    (hLp i).comp_measurePreserving (measurePreserving_eval P i)
  have hYmean : ∀ i, μ_min ≤ ∫ x, Y i x ∂(Measure.pi P) := fun i ↦ by
    have hint_eq : ∫ x, Y i x ∂(Measure.pi P) = ∫ x, x ∂(P i) := by
      have him := integral_map (μ := Measure.pi P)
        (measurable_pi_apply i).aemeasurable (measurable_id.aestronglyMeasurable :
          AEStronglyMeasurable id ((Measure.pi P).map (fun x : Fin m → ℝ ↦ x i)))
      rw [(measurePreserving_eval P i).map_eq] at him
      exact him.symm
    rw [hint_eq]
    exact hmean i
  have hYvar : ∀ i, Var[Y i; Measure.pi P] ≤ σ ^ 2 := fun i ↦ by
    have hvar_eq : Var[Y i; Measure.pi P] = Var[id; P i] := by
      rw [← (measurePreserving_eval P i).map_eq]
      exact (variance_map measurable_id.aemeasurable
        (measurable_pi_apply i).aemeasurable).symm
    rw [hvar_eq]
    exact hvar i
  exact measureReal_sum_ge_of_indepFun hm hindep hYLp hYmean hYvar hμ hσ hε0

/-- **Product-space Chebyshev-ratio lower-tail inequality**: under the hypotheses of
`ProbabilityTheory.measureReal_sum_ge_pi`,
`1 - σ ^ 2 / (m * ε ^ 2 * μ_min ^ 2) ≤
  (Measure.pi P).real {x | (1 - ε) * m * μ_min ≤ ∑ i, x i}`. -/
theorem measureReal_sum_ge_ratio_pi {m : ℕ} (hm : 1 ≤ m) {P : Fin m → Measure ℝ}
    [∀ i, IsProbabilityMeasure (P i)] (hLp : ∀ i, MemLp id 2 (P i)) {μ_min σ ε : ℝ}
    (hmean : ∀ i, μ_min ≤ ∫ x, x ∂(P i)) (hvar : ∀ i, Var[id; P i] ≤ σ ^ 2)
    (hμ : 0 < μ_min) (hσ : 0 ≤ σ) (hε0 : 0 < ε) :
    1 - σ ^ 2 / (m * ε ^ 2 * μ_min ^ 2) ≤
      (Measure.pi P).real {x | (1 - ε) * m * μ_min ≤ ∑ i, x i} := by
  have h1 := measureReal_sum_ge_pi hm hLp hmean hvar hμ hσ hε0
  have h2 := cantelli_sum_ratio_le_chebyshev hm μ_min σ ε hμ hσ hε0
  linarith

end ChebyshevSum

/-! ### Upper-Truncated Conditioned Measures and First-Order Stochastic Dominance -/

section TruncationDominance

/-- Borel measure on `ℝ` obtained by conditioning `P` on the open left ray `Set.Iio t = (-∞, t)`.
-/
@[expose]
noncomputable def condIioMeasure (P : Measure ℝ) (t : ℝ) : Measure ℝ :=
  P[|Set.Iio t]

/-- Definitional unfolding of `ProbabilityTheory.condIioMeasure`. -/
lemma condIioMeasure_def (P : Measure ℝ) (t : ℝ) :
    condIioMeasure P t = P[|Set.Iio t] :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.condIioMeasure P t` on arbitrary sets `s : Set ℝ`. -/
@[simp, grind =]
theorem condIioMeasure_apply (P : Measure ℝ) (t : ℝ) (s : Set ℝ) :
    condIioMeasure P t s = (P (Set.Iio t))⁻¹ * P (Set.Iio t ∩ s) :=
  cond_apply measurableSet_Iio P s

/-- Real-valued measure evaluation formula for `ProbabilityTheory.condIioMeasure P t`. -/
theorem condIioMeasure_real_apply (P : Measure ℝ) (t : ℝ) (s : Set ℝ) :
    (condIioMeasure P t).real s = P.real (Set.Iio t ∩ s) / P.real (Set.Iio t) := by
  rw [measureReal_def, condIioMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, div_eq_inv_mul]

/-- Whenever `P` is a Borel probability measure on `ℝ` with `P (Set.Iio t) ≠ 0`,
`ProbabilityTheory.condIioMeasure P t` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_condIioMeasure {P : Measure ℝ} [IsProbabilityMeasure P] {t : ℝ}
    (ht : P (Set.Iio t) ≠ 0) : IsProbabilityMeasure (condIioMeasure P t) :=
  cond_isProbabilityMeasure ht

/-- **Single-coordinate upper-tail comparison**: conditioning a probability measure `P` on
`Set.Iio t` decreases every closed upper-tail probability,
`(condIioMeasure P t).real (Set.Ici u) ≤ P.real (Set.Ici u)`. -/
theorem condIioMeasure_real_Ici_le {P : Measure ℝ} [IsProbabilityMeasure P] {t : ℝ}
    (ht : P (Set.Iio t) ≠ 0) (u : ℝ) :
    (condIioMeasure P t).real (Set.Ici u) ≤ P.real (Set.Ici u) := by
  have : IsProbabilityMeasure (condIioMeasure P t) := isProbabilityMeasure_condIioMeasure ht
  rcases le_or_gt t u with htu | hut
  · have hinter : Set.Iio t ∩ Set.Ici u = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici, Set.mem_empty_iff_false, iff_false,
        not_and, not_le]
      intro hxt
      exact hxt.trans_le htu
    rw [condIioMeasure_real_apply, hinter, measureReal_empty, zero_div]
    exact measureReal_nonneg
  · have hinter : Set.Iio t ∩ Set.Iio u = Set.Iio u :=
      Set.inter_eq_right.mpr (Set.Iio_subset_Iio hut.le)
    have hp_pos : 0 < P.real (Set.Iio t) := ENNReal.toReal_pos ht (measure_ne_top P (Set.Iio t))
    have hlow : P.real (Set.Iio u) ≤ (condIioMeasure P t).real (Set.Iio u) := by
      rw [condIioMeasure_real_apply, hinter]
      exact le_div_self measureReal_nonneg hp_pos probReal_le_one
    rw [← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio,
      probReal_compl_eq_one_sub measurableSet_Iio]
    linarith

/-- **Cumulative distribution comparison under upper truncation**: for any probability measure `P`
on `ℝ` with `P (Set.Iio t) ≠ 0`, `∀ x : ℝ, cdf P x ≤ cdf (condIioMeasure P t) x`. -/
theorem cdf_le_condIioMeasure {P : Measure ℝ} [IsProbabilityMeasure P] {t : ℝ}
    (ht : P (Set.Iio t) ≠ 0) (x : ℝ) :
    cdf P x ≤ cdf (condIioMeasure P t) x := by
  have : IsProbabilityMeasure (condIioMeasure P t) := isProbabilityMeasure_condIioMeasure ht
  rw [cdf_eq_real, cdf_eq_real]
  rcases le_or_gt t x with htx | hxt
  · have hinter : Set.Iio t ∩ Set.Iic x = Set.Iio t :=
      Set.inter_eq_left.mpr (Set.Iio_subset_Iic htx)
    have hp_ne : P.real (Set.Iio t) ≠ 0 :=
      (ENNReal.toReal_pos ht (measure_ne_top P (Set.Iio t))).ne'
    rw [condIioMeasure_real_apply, hinter, div_self hp_ne]
    exact probReal_le_one
  · have hinter : Set.Iio t ∩ Set.Iic x = Set.Iic x :=
      Set.inter_eq_right.mpr (Set.Iic_subset_Iio.2 hxt)
    have hp_pos : 0 < P.real (Set.Iio t) := ENNReal.toReal_pos ht (measure_ne_top P (Set.Iio t))
    rw [condIioMeasure_real_apply, hinter]
    exact le_div_self measureReal_nonneg hp_pos probReal_le_one

/-- **Monotone expectation comparison under upper truncation**: for any probability measure `P` on
`ℝ` with `P (Set.Iio t) ≠ 0` and any monotone function `g : ℝ → ℝ` taking values in `[0, 1]`,
`∫ x, g x ∂(condIioMeasure P t) ≤ ∫ x, g x ∂P`. -/
theorem integral_mono_condIioMeasure {P : Measure ℝ} [IsProbabilityMeasure P] {t : ℝ}
    (ht : P (Set.Iio t) ≠ 0) {g : ℝ → ℝ} (hg_mono : Monotone g)
    (hg_mem : ∀ x, g x ∈ Set.Icc 0 1) :
    ∫ x, g x ∂(condIioMeasure P t) ≤ ∫ x, g x ∂P := by
  have : IsProbabilityMeasure (condIioMeasure P t) := isProbabilityMeasure_condIioMeasure ht
  let π : Measure (ℝ × ℝ) := (condIioMeasure P t).quantileCoupling P
  have hπ : TauCeti.IsCoupling π (condIioMeasure P t) P :=
    (condIioMeasure P t).isCoupling_quantileCoupling P
  have hle : ∀ᵐ z ∂π, z.1 ≤ z.2 :=
    (condIioMeasure P t).ae_fst_le_snd_quantileCoupling P (cdf_le_condIioMeasure ht)
  have hg_meas : Measurable g := hg_mono.measurable
  have hbd : ∀ x, ‖g x‖ ≤ 1 := fun x ↦ by
    rw [Real.norm_of_nonneg (hg_mem x).1]
    exact (hg_mem x).2
  have hint1 : Integrable (fun z : ℝ × ℝ ↦ g z.1) π :=
    Integrable.of_bound (hg_meas.comp measurable_fst).aestronglyMeasurable 1
      (ae_of_all π fun z ↦ hbd z.1)
  have hint2 : Integrable (fun z : ℝ × ℝ ↦ g z.2) π :=
    Integrable.of_bound (hg_meas.comp measurable_snd).aestronglyMeasurable 1
      (ae_of_all π fun z ↦ hbd z.2)
  rw [← hπ.measurePreserving_fst.map_eq, ← hπ.measurePreserving_snd.map_eq,
    integral_map measurable_fst.aemeasurable hg_meas.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hg_meas.aestronglyMeasurable]
  exact integral_mono_ae hint1 hint2 (hle.mono fun z hz ↦ hg_mono hz)

private lemma pi_map_proj_eq {m : ℕ} (π : Fin m → Measure (ℝ × ℝ))
    (Q : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (Q i)]
    {proj : ℝ × ℝ → ℝ} (hproj : Measurable proj) (hmap : ∀ i, (π i).map proj = Q i) :
    (Measure.pi π).map (fun z i ↦ proj (z i)) = Measure.pi Q := by
  have : ∀ i, IsFiniteMeasure ((π i).map proj) := fun i ↦ by
    rw [hmap i]
    infer_instance
  rw [Measure.pi_map_pi (f := fun _ ↦ proj) (fun _ ↦ hproj.aemeasurable)]
  congr 1
  exact funext hmap

/-- **Product-sum first-order stochastic dominance under coordinatewise upper truncation**: for
`m : ℕ` and Borel probability measures `P : Fin m → Measure ℝ` satisfying
`∀ i, P i (Set.Iio t) ≠ 0`, and every threshold `c : ℝ`,
`(Measure.pi fun i ↦ condIioMeasure (P i) t).real {x | c ≤ ∑ i, x i} ≤
  (Measure.pi P).real {x | c ≤ ∑ i, x i}`. -/
theorem pi_condIioMeasure_real_sum_ge_le {m : ℕ} {P : Fin m → Measure ℝ}
    [∀ i, IsProbabilityMeasure (P i)] {t : ℝ} (ht : ∀ i, P i (Set.Iio t) ≠ 0) (c : ℝ) :
    (Measure.pi fun i ↦ condIioMeasure (P i) t).real {x | c ≤ ∑ i, x i} ≤
      (Measure.pi P).real {x | c ≤ ∑ i, x i} := by
  let Q : Fin m → Measure ℝ := fun i ↦ condIioMeasure (P i) t
  have : ∀ i, IsProbabilityMeasure (Q i) := fun i ↦ isProbabilityMeasure_condIioMeasure (ht i)
  let π : Fin m → Measure (ℝ × ℝ) := fun i ↦ (Q i).quantileCoupling (P i)
  have hπ : ∀ i, TauCeti.IsCoupling (π i) (Q i) (P i) := fun i ↦
    (Q i).isCoupling_quantileCoupling (P i)
  let μProd : Measure (Fin m → ℝ × ℝ) := Measure.pi π
  let proj₁ : (Fin m → ℝ × ℝ) → (Fin m → ℝ) := fun z i ↦ (z i).1
  let proj₂ : (Fin m → ℝ × ℝ) → (Fin m → ℝ) := fun z i ↦ (z i).2
  have hproj₁ : Measurable proj₁ :=
    measurable_pi_iff.2 fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hproj₂ : Measurable proj₂ :=
    measurable_pi_iff.2 fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  have hmap₁ : μProd.map proj₁ = Measure.pi Q :=
    pi_map_proj_eq π Q measurable_fst fun i ↦ (hπ i).measurePreserving_fst.map_eq
  have hmap₂ : μProd.map proj₂ = Measure.pi P :=
    pi_map_proj_eq π P measurable_snd fun i ↦ (hπ i).measurePreserving_snd.map_eq
  let S : Set (Fin m → ℝ) := {x | c ≤ ∑ i, x i}
  have hS : MeasurableSet S := measurableSet_le measurable_const
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
  have hae_coord : ∀ i : Fin m, ∀ᵐ z ∂μProd, (z i).1 ≤ (z i).2 := fun i ↦ by
    have hev := measurePreserving_eval π i
    have hle_i : ∀ᵐ p ∂(π i), p.1 ≤ p.2 :=
      (Q i).ae_fst_le_snd_quantileCoupling (P i) (cdf_le_condIioMeasure (ht i))
    exact (ae_map_iff hev.measurable.aemeasurable
      (measurableSet_le measurable_fst measurable_snd)).1 (hev.map_eq ▸ hle_i)
  have hsub : (proj₁ ⁻¹' S : Set (Fin m → ℝ × ℝ)) ≤ᵐ[μProd] (proj₂ ⁻¹' S) := by
    filter_upwards [ae_all_iff.2 hae_coord] with z hz hz₁
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, proj₁, proj₂] at hz₁ ⊢
    exact hz₁.trans (Finset.sum_le_sum fun i _ ↦ hz i)
  rw [← hmap₁, ← hmap₂, map_measureReal_apply hproj₁ hS, map_measureReal_apply hproj₂ hS]
  exact ENNReal.toReal_mono (measure_ne_top μProd _) (measure_mono_ae hsub)

private lemma measure_Iio_ne_zero_of_mem_meanMadUpper {P : Measure ℝ} {μ d t : ℝ}
    (hP : P ∈ meanMadUpperAmbiguitySet μ d) (ht : μ < t) : P (Set.Iio t) ≠ 0 := by
  have : IsProbabilityMeasure P := hP.1
  rcases hP with ⟨_, hInt, _, hmean, _⟩
  intro h0
  have hae : ∀ᵐ x ∂P, t ≤ x := by
    rw [ae_iff]
    convert h0 using 2
    ext x
    simp
  have hle : t ≤ μ := by
    calc
      t = ∫ _, t ∂P := by simp
      _ ≤ ∫ x, x ∂P := integral_mono_ae (integrable_const t) hInt hae
      _ = μ := hmean
  exact ht.not_ge hle

private lemma ae_mem_Icc_condIioMeasure {P : Measure ℝ} [IsProbabilityMeasure P] {t : ℝ}
    (hnn : ∀ᵐ x ∂P, 0 ≤ x) :
    ∀ᵐ x ∂(condIioMeasure P t), x ∈ Set.Icc 0 t := by
  have hinv_ne : (P (Set.Iio t))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (measure_ne_top P (Set.Iio t))
  have hae_lt : ∀ᵐ x ∂(condIioMeasure P t), x < t := by
    rw [condIioMeasure_def, cond, Measure.ae_ennreal_smul_measure_iff hinv_ne]
    exact ae_restrict_mem measurableSet_Iio
  have hae_nn : ∀ᵐ x ∂(condIioMeasure P t), 0 ≤ x := by
    rw [condIioMeasure_def, cond, Measure.ae_ennreal_smul_measure_iff hinv_ne]
    exact ae_restrict_of_ae hnn
  filter_upwards [hae_nn, hae_lt] with x hx0 hxt
  exact ⟨hx0, hxt.le⟩

/-- **Second-moment integrability under upper truncation**: for any
`P ∈ meanMadUpperAmbiguitySet μ d` and `μ < t`, the coordinate identity `id : ℝ → ℝ` belongs to
`L²(condIioMeasure P t)`. -/
theorem memLp_id_condIioMeasure {P : Measure ℝ} {μ d t : ℝ}
    (hP : P ∈ meanMadUpperAmbiguitySet μ d) (ht : μ < t) :
    MemLp id 2 (condIioMeasure P t) := by
  have : IsProbabilityMeasure P := hP.1
  have ht_ne : P (Set.Iio t) ≠ 0 := measure_Iio_ne_zero_of_mem_meanMadUpper hP ht
  have : IsProbabilityMeasure (condIioMeasure P t) := isProbabilityMeasure_condIioMeasure ht_ne
  exact memLp_of_bounded (ae_mem_Icc_condIioMeasure hP.2.2.1) aestronglyMeasurable_id 2

/-- **Conditional expectation lower bound under upper truncation**: for any
`P ∈ meanMadUpperAmbiguitySet μ d` and `μ < t`,
`(1 - d / (2 * (t - μ))) * μ - d / 2 ≤ ∫ x, x ∂(condIioMeasure P t)`. -/
theorem le_integral_id_condIioMeasure {P : Measure ℝ} {μ d t : ℝ}
    (hP : P ∈ meanMadUpperAmbiguitySet μ d) (ht : μ < t) :
    (1 - d / (2 * (t - μ))) * μ - d / 2 ≤ ∫ x, x ∂(condIioMeasure P t) := by
  have : IsProbabilityMeasure P := hP.1
  have htail := setIntegral_id_Ici_le_of_mem_meanMadUpper hP ht
  have ht_ne : P (Set.Iio t) ≠ 0 := measure_Iio_ne_zero_of_mem_meanMadUpper hP ht
  rcases hP with ⟨_, hInt, hnn, hmean, _⟩
  have hp_pos : 0 < P.real (Set.Iio t) := ENNReal.toReal_pos ht_ne (measure_ne_top P (Set.Iio t))
  have hint_eq :
      ∫ x, x ∂(condIioMeasure P t) = (P.real (Set.Iio t))⁻¹ * ∫ x in Set.Iio t, x ∂P := by
    rw [condIioMeasure_def, cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
      smul_eq_mul]
  have hset_nn : 0 ≤ ∫ x in Set.Iio t, x ∂P := integral_nonneg_of_ae (ae_restrict_of_ae hnn)
  have hinv_ge : 1 ≤ (P.real (Set.Iio t))⁻¹ := (one_le_inv₀ hp_pos).mpr probReal_le_one
  have hcond_ge : ∫ x in Set.Iio t, x ∂P ≤ ∫ x, x ∂(condIioMeasure P t) := by
    rw [hint_eq]
    exact le_mul_of_one_le_left hset_nn hinv_ge
  have hunion : (∫ x in Set.Iio t, x ∂P) + ∫ x in Set.Ici t, x ∂P = μ := by
    have hu := setIntegral_union (Set.Iio_disjoint_Ici (le_refl t)) measurableSet_Ici
      hInt.integrableOn hInt.integrableOn
    rw [Set.Iio_union_Ici, setIntegral_univ] at hu
    exact hu.symm.trans hmean
  linarith

/-- **Popoviciu variance upper bound under upper truncation**: for any
`P ∈ meanMadUpperAmbiguitySet μ d` and `μ < t`,
`Var[id; condIioMeasure P t] ≤ (t / 2) ^ 2`. -/
theorem variance_id_condIioMeasure_le {P : Measure ℝ} {μ d t : ℝ}
    (hP : P ∈ meanMadUpperAmbiguitySet μ d) (ht : μ < t) :
    Var[id; condIioMeasure P t] ≤ (t / 2) ^ 2 := by
  have : IsProbabilityMeasure P := hP.1
  have ht_ne : P (Set.Iio t) ≠ 0 := measure_Iio_ne_zero_of_mem_meanMadUpper hP ht
  have : IsProbabilityMeasure (condIioMeasure P t) := isProbabilityMeasure_condIioMeasure ht_ne
  have hae : ∀ᵐ x ∂(condIioMeasure P t), id x ∈ Set.Icc 0 t :=
    ae_mem_Icc_condIioMeasure hP.2.2.1
  simpa only [sub_zero] using variance_le_sq_of_bounded hae measurable_id.aemeasurable

end TruncationDominance

/-! ### One-Sided Concentration Theorem for Mean–MAD Product Laws -/

section SumConcentration

private lemma meanMad_cantelli_algebra {m : ℕ} (hm : 1 ≤ m) {μ d ε : ℝ}
    (hμ : 0 < μ) (hd : 0 < d) (hd_lt : d < 2 * μ)
    (hε0 : 0 < ε) (hε1 : ε ≤ (1 / 2) * (1 - d / (2 * μ))) :
    let t : ℝ := μ + d / (2 * ε)
    let μ_min : ℝ := (1 - ε) * μ - d / 2
    let σ : ℝ := t / 2
    0 < μ_min ∧ 0 ≤ σ ∧ ε < 1 ∧
      (1 - ε) * m * μ_min = (1 - ε) ^ 2 * m * (μ - d / (2 * (1 - ε))) ∧
      1 - 1 / (1 + m * ε ^ 4 * ((2 * μ - d) / (2 * μ + d)) ^ 2) ≤
        1 - (m * σ ^ 2) / (m * σ ^ 2 + (ε * m * μ_min) ^ 2) := by
  intro t μ_min σ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2μd_pos : 0 < 2 * μ - d := sub_pos.mpr hd_lt
  have h2μd_add : 0 < 2 * μ + d := by positivity
  have hε_le_half : ε ≤ 1 / 2 := by
    have hle1 : 1 - d / (2 * μ) ≤ 1 := sub_le_self 1 (div_nonneg hd.le (by positivity))
    linarith
  have hε_lt_one : ε < 1 := by linarith
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε_lt_one
  have h2εμ_le : 2 * ε * μ ≤ μ - d / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hε1 (by positivity : 0 ≤ 2 * μ)
    have hsimp : (2 * μ) * ((1 / 2) * (1 - d / (2 * μ))) = μ - d / 2 := by
      field_simp [hμ.ne']
    linarith
  have hμ_min_pos : 0 < μ_min := by
    dsimp [μ_min]
    linarith [mul_pos hε0 hμ]
  have hσ_nonneg : 0 ≤ σ := by
    dsimp [σ, t]
    positivity
  have hthresh : (1 - ε) * m * μ_min = (1 - ε) ^ 2 * m * (μ - d / (2 * (1 - ε))) := by
    dsimp [μ_min]
    field_simp [h1ε_pos.ne']
  refine ⟨hμ_min_pos, hσ_nonneg, hε_lt_one, hthresh, ?_⟩
  have hεσ_eq : ε * σ = (2 * ε * μ + d) / 4 := by
    dsimp [σ, t]
    field_simp [hε0.ne']
    ring
  have hεσ_nn : 0 ≤ ε * σ * ((2 * μ - d) / (2 * μ + d)) := by positivity
  have hεσ_le : ε * σ * ((2 * μ - d) / (2 * μ + d)) ≤ μ_min := by
    have hnum_le : 2 * ε * μ + d ≤ (2 * μ + d) / 2 := by linarith
    have h1 : ε * σ ≤ (2 * μ + d) / 8 := by linarith [hεσ_eq, hnum_le]
    have h2 : ε * σ * ((2 * μ - d) / (2 * μ + d)) ≤
        ((2 * μ + d) / 8) * ((2 * μ - d) / (2 * μ + d)) :=
      mul_le_mul_of_nonneg_right h1 (div_nonneg h2μd_pos.le h2μd_add.le)
    have h3 : ((2 * μ + d) / 8) * ((2 * μ - d) / (2 * μ + d)) = (2 * μ - d) / 8 := by
      field_simp [h2μd_add.ne']
    have h4 : (2 * μ - d) / 8 ≤ (2 * μ - d) / 4 := by linarith
    have h5 : (2 * μ - d) / 4 ≤ μ_min := by
      dsimp [μ_min]
      linarith
    linarith
  have hsq : (ε * σ * ((2 * μ - d) / (2 * μ + d))) ^ 2 ≤ μ_min ^ 2 :=
    pow_le_pow_left₀ hεσ_nn hεσ_le 2
  set A : ℝ := m * ε ^ 4 * ((2 * μ - d) / (2 * μ + d)) ^ 2
  have hmul_le : (m : ℝ) * σ ^ 2 * A ≤ (ε * m * μ_min) ^ 2 := by
    have hL : (m : ℝ) * σ ^ 2 * A =
        ((m : ℝ) ^ 2 * ε ^ 2) * (ε * σ * ((2 * μ - d) / (2 * μ + d))) ^ 2 := by
      dsimp [A]
      ring
    have hR : (ε * m * μ_min) ^ 2 = ((m : ℝ) ^ 2 * ε ^ 2) * μ_min ^ 2 := by ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hden1 : 0 < (m : ℝ) * σ ^ 2 + (ε * m * μ_min) ^ 2 := by positivity
  have hden2 : 0 < 1 + A := by positivity
  have hdiv : (m * σ ^ 2) / (m * σ ^ 2 + (ε * m * μ_min) ^ 2) ≤ 1 / (1 + A) := by
    rw [div_le_div_iff₀ hden1 hden2]
    linarith
  linarith

/-- **One-sided Cantelli concentration bound for mean–MAD product laws**: for `0 < μ`,
`0 ≤ d < 2 * μ`, `0 < ε ≤ (1 / 2) * (1 - d / (2 * μ))`, `1 ≤ m`, and any family of Borel
probability measures `P : Fin m → Measure ℝ` in `meanMadUpperAmbiguitySet μ d`,
`1 - 1 / (1 + m * ε ^ 4 * ((2 * μ - d) / (2 * μ + d)) ^ 2) ≤
  (Measure.pi P).real {x | (1 - ε) ^ 2 * m * (μ - d / (2 * (1 - ε))) ≤ ∑ i, x i}`. -/
theorem measureReal_sum_ge_cantelli_of_mem_meanMadUpper {m : ℕ} (hm : 1 ≤ m)
    {P : Fin m → Measure ℝ} {μ d ε : ℝ}
    (hP : ∀ i, P i ∈ meanMadUpperAmbiguitySet μ d)
    (hμ : 0 < μ) (hd : 0 ≤ d) (hd_lt : d < 2 * μ)
    (hε0 : 0 < ε) (hε1 : ε ≤ (1 / 2) * (1 - d / (2 * μ))) :
    1 - 1 / (1 + m * ε ^ 4 * ((2 * μ - d) / (2 * μ + d)) ^ 2) ≤
      (Measure.pi P).real {x | (1 - ε) ^ 2 * m * (μ - d / (2 * (1 - ε))) ≤ ∑ i, x i} := by
  have : ∀ i, IsProbabilityMeasure (P i) := fun i ↦ (hP i).1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rcases hd.eq_or_lt with rfl | hd_pos
  -- Step 1: degenerate `d = 0` case reduces to the Dirac product law at `μ`.
  · have hdirac : ∀ i, P i = Measure.dirac μ := fun i ↦ eq_dirac_of_mem_meanMadUpper_zero (hP i)
    have hae_coord : ∀ i : Fin m, ∀ᵐ x ∂(Measure.pi P), x i = μ := fun i ↦ by
      have hev := measurePreserving_eval P i
      have hsingle : (P i) ({μ}ᶜ : Set ℝ) = 0 := by
        rw [hdirac i]
        simp
      have hpre : (Measure.pi P) {x : Fin m → ℝ | x i ≠ μ} = 0 := by
        rw [show {x : Fin m → ℝ | x i ≠ μ} = (fun x : Fin m → ℝ ↦ x i) ⁻¹' ({μ}ᶜ : Set ℝ) from rfl]
        exact (MeasurePreserving.measure_preimage hev
          (measurableSet_singleton μ).compl.nullMeasurableSet).trans hsingle
      exact ae_iff.mpr (by simpa using hpre)
    have hε_le_half : ε ≤ 1 / 2 := by
      linarith [show (1 / 2 : ℝ) * (1 - 0 / (2 * μ)) = 1 / 2 by ring]
    have h1ε_pos : 0 < 1 - ε := by linarith
    have h1ε_lt : 1 - ε < 1 := by linarith
    have hsq_lt : (1 - ε) ^ 2 < 1 := by nlinarith
    have hc_le : (1 - ε) ^ 2 * m * (μ - 0 / (2 * (1 - ε))) ≤ m * μ := by
      simp only [zero_div, sub_zero]
      nlinarith [mul_pos hm_pos hμ]
    have hae_sum : ∀ᵐ x ∂(Measure.pi P),
        (1 - ε) ^ 2 * m * (μ - 0 / (2 * (1 - ε))) ≤ ∑ i, x i := by
      filter_upwards [ae_all_iff.2 hae_coord] with x hx
      have hsum : ∑ i : Fin m, x i = m * μ := by
        simp [Finset.sum_congr rfl fun i _ ↦ hx i]
      linarith
    have hS_meas : MeasurableSet
        {x : Fin m → ℝ | (1 - ε) ^ 2 * m * (μ - 0 / (2 * (1 - ε))) ≤ ∑ i, x i} :=
      measurableSet_le measurable_const
        (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
    have hprob_one :
        (Measure.pi P).real {x | (1 - ε) ^ 2 * m * (μ - 0 / (2 * (1 - ε))) ≤ ∑ i, x i} = 1 := by
      rw [measureReal_def, (mem_ae_iff_prob_eq_one hS_meas).mp hae_sum, ENNReal.toReal_one]
    rw [hprob_one]
    have hnonneg : 0 ≤ 1 / (1 + m * ε ^ 4 * ((2 * μ - 0) / (2 * μ + 0)) ^ 2) := by positivity
    linarith
  -- Step 2: `d > 0` case truncates at `t = μ + d / (2 * ε)` and transfers via dominance.
  · set t : ℝ := μ + d / (2 * ε)
    set μ_min : ℝ := (1 - ε) * μ - d / 2
    set σ : ℝ := t / 2
    have ht_gt : μ < t := by
      dsimp [t]
      linarith [div_pos hd_pos (mul_pos two_pos hε0)]
    have ht_ne : ∀ i, P i (Set.Iio t) ≠ 0 := fun i ↦
      measure_Iio_ne_zero_of_mem_meanMadUpper (hP i) ht_gt
    let Q : Fin m → Measure ℝ := fun i ↦ condIioMeasure (P i) t
    have : ∀ i, IsProbabilityMeasure (Q i) := fun i ↦
      isProbabilityMeasure_condIioMeasure (ht_ne i)
    have hQLp : ∀ i, MemLp id 2 (Q i) := fun i ↦ memLp_id_condIioMeasure (hP i) ht_gt
    have hQmean : ∀ i, μ_min ≤ ∫ x, x ∂(Q i) := fun i ↦ by
      have hle := le_integral_id_condIioMeasure (hP i) ht_gt
      have heq : (1 - d / (2 * (t - μ))) * μ - d / 2 = μ_min := by
        dsimp [t, μ_min]
        field_simp [hd_pos.ne', hε0.ne']
        ring
      rwa [heq] at hle
    have hQvar : ∀ i, Var[id; Q i] ≤ σ ^ 2 := fun i ↦ variance_id_condIioMeasure_le (hP i) ht_gt
    obtain ⟨hμ_min, hσ_nn, _, hthresh, halg⟩ :=
      meanMad_cantelli_algebra hm hμ hd_pos hd_lt hε0 hε1
    have hpi_Q := measureReal_sum_ge_pi hm hQLp hQmean hQvar hμ_min hσ_nn hε0
    have hdom := pi_condIioMeasure_real_sum_ge_le ht_ne
      ((1 - ε) ^ 2 * m * (μ - d / (2 * (1 - ε))))
    rw [hthresh] at hpi_Q
    linarith

/-- **One-sided concentration inequality for mean–MAD product laws**: for `0 < μ`,
`0 ≤ d < 2 * μ`, `0 < ε ≤ (1 / 2) * (1 - d / (2 * μ))`, `1 ≤ m`, and any family of Borel
probability measures `P : Fin m → Measure ℝ` in `meanMadUpperAmbiguitySet μ d`,
`1 - ((2 * μ + d) / (2 * μ - d)) ^ 2 / (m * ε ^ 4) ≤
  (Measure.pi P).real {x | (1 - ε) ^ 2 * m * (μ - d / (2 * (1 - ε))) ≤ ∑ i, x i}`. -/
theorem measureReal_sum_ge_of_mem_meanMadUpper {m : ℕ} (hm : 1 ≤ m)
    {P : Fin m → Measure ℝ} {μ d ε : ℝ}
    (hP : ∀ i, P i ∈ meanMadUpperAmbiguitySet μ d)
    (hμ : 0 < μ) (hd : 0 ≤ d) (hd_lt : d < 2 * μ)
    (hε0 : 0 < ε) (hε1 : ε ≤ (1 / 2) * (1 - d / (2 * μ))) :
    1 - ((2 * μ + d) / (2 * μ - d)) ^ 2 / (m * ε ^ 4) ≤
      (Measure.pi P).real {x | (1 - ε) ^ 2 * m * (μ - d / (2 * (1 - ε))) ≤ ∑ i, x i} := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsub_pos : 0 < 2 * μ - d := sub_pos.mpr hd_lt
  have hadd_pos : 0 < 2 * μ + d := by positivity
  set R : ℝ := m * ε ^ 4 * ((2 * μ - d) / (2 * μ + d)) ^ 2
  have hR_pos : 0 < R :=
    mul_pos (mul_pos hm_pos (pow_pos hε0 4)) (sq_pos_of_pos (div_pos hsub_pos hadd_pos))
  have hinv_le : 1 / (1 + R) ≤ 1 / R :=
    one_div_le_one_div_of_le hR_pos (le_add_of_nonneg_left zero_le_one)
  have hR_inv : 1 / R = ((2 * μ + d) / (2 * μ - d)) ^ 2 / (m * ε ^ 4) := by
    dsimp [R]
    field_simp [hm_pos.ne', hε0.ne', hsub_pos.ne', hadd_pos.ne']
  have hcant := measureReal_sum_ge_cantelli_of_mem_meanMadUpper hm hP hμ hd hd_lt hε0 hε1
  linarith

/-- **One-sided Cantelli concentration bound for exact mean–MAD product laws**: specialization of
`ProbabilityTheory.measureReal_sum_ge_cantelli_of_mem_meanMadUpper` to `meanMadAmbiguitySet μ d`.
-/
theorem measureReal_sum_ge_cantelli_of_mem_meanMad {m : ℕ} (hm : 1 ≤ m)
    {P : Fin m → Measure ℝ} {μ d ε : ℝ}
    (hP : ∀ i, P i ∈ meanMadAmbiguitySet μ d)
    (hμ : 0 < μ) (hd : 0 ≤ d) (hd_lt : d < 2 * μ)
    (hε0 : 0 < ε) (hε1 : ε ≤ (1 / 2) * (1 - d / (2 * μ))) :
    1 - 1 / (1 + m * ε ^ 4 * ((2 * μ - d) / (2 * μ + d)) ^ 2) ≤
      (Measure.pi P).real {x | (1 - ε) ^ 2 * m * (μ - d / (2 * (1 - ε))) ≤ ∑ i, x i} :=
  measureReal_sum_ge_cantelli_of_mem_meanMadUpper hm
    (fun i ↦ meanMadAmbiguitySet_subset_meanMadUpperAmbiguitySet μ d (hP i))
    hμ hd hd_lt hε0 hε1

/-- **One-sided concentration inequality for exact mean–MAD product laws**: specialization of
`ProbabilityTheory.measureReal_sum_ge_of_mem_meanMadUpper` to `meanMadAmbiguitySet μ d`. -/
theorem measureReal_sum_ge_of_mem_meanMad {m : ℕ} (hm : 1 ≤ m)
    {P : Fin m → Measure ℝ} {μ d ε : ℝ}
    (hP : ∀ i, P i ∈ meanMadAmbiguitySet μ d)
    (hμ : 0 < μ) (hd : 0 ≤ d) (hd_lt : d < 2 * μ)
    (hε0 : 0 < ε) (hε1 : ε ≤ (1 / 2) * (1 - d / (2 * μ))) :
    1 - ((2 * μ + d) / (2 * μ - d)) ^ 2 / (m * ε ^ 4) ≤
      (Measure.pi P).real {x | (1 - ε) ^ 2 * m * (μ - d / (2 * (1 - ε))) ≤ ∑ i, x i} :=
  measureReal_sum_ge_of_mem_meanMadUpper hm
    (fun i ↦ meanMadAmbiguitySet_subset_meanMadUpperAmbiguitySet μ d (hP i))
    hμ hd hd_lt hε0 hε1

/-- **Non-vacuity and strict positivity witness for mean–MAD product concentration**: for every
`0 < μ`, `0 ≤ d < 2 * μ`, `0 < ε ≤ (1 / 2) * (1 - d / (2 * μ))`, and `1 ≤ m`, the i.i.d.
two-point extremal product law on the nontrivial space `ℝ` belongs to `meanMadAmbiguitySet μ d` in
every coordinate and satisfies the positive Cantelli lower-tail bound. -/
theorem exists_nontrivial_meanMad_sum_concentration {m : ℕ} (hm : 1 ≤ m) {μ d ε : ℝ}
    (hμ : 0 < μ) (hd : 0 ≤ d) (hd_lt : d < 2 * μ)
    (hε0 : 0 < ε) (hε1 : ε ≤ (1 / 2) * (1 - d / (2 * μ))) :
    ∃ P : Fin m → Measure ℝ,
      Nontrivial ℝ ∧ (∀ i, P i ∈ meanMadAmbiguitySet μ d) ∧
        0 < 1 - 1 / (1 + m * ε ^ 4 * ((2 * μ - d) / (2 * μ + d)) ^ 2) ∧
        1 - 1 / (1 + m * ε ^ 4 * ((2 * μ - d) / (2 * μ + d)) ^ 2) ≤
          (Measure.pi P).real {x | (1 - ε) ^ 2 * m * (μ - d / (2 * (1 - ε))) ≤ ∑ i, x i} := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsub_pos : 0 < 2 * μ - d := sub_pos.mpr hd_lt
  have hadd_pos : 0 < 2 * μ + d := by positivity
  have hα_high : d / (2 * μ) < 1 := (div_lt_one (by positivity)).mpr hd_lt
  let P : Fin m → Measure ℝ := fun _ ↦ twoPointMeanMadMeasure μ d (d / (2 * μ))
  have hP : ∀ i, P i ∈ meanMadAmbiguitySet μ d := fun _ ↦
    twoPointMeanMadMeasure_mem_meanMadAmbiguitySet hd le_rfl hα_high hμ
  have hR_pos : 0 < (m : ℝ) * ε ^ 4 * ((2 * μ - d) / (2 * μ + d)) ^ 2 :=
    mul_pos (mul_pos hm_pos (pow_pos hε0 4)) (sq_pos_of_pos (div_pos hsub_pos hadd_pos))
  have hinv_lt : 1 / (1 + (m : ℝ) * ε ^ 4 * ((2 * μ - d) / (2 * μ + d)) ^ 2) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  exact ⟨P, inferInstance, hP, sub_pos.mpr hinv_lt,
    measureReal_sum_ge_cantelli_of_mem_meanMad hm hP hμ hd hd_lt hε0 hε1⟩

end SumConcentration

end ProbabilityTheory
