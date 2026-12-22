/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic

import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Multinomial Occupancy Probabilities, Identities, and Sharp Exponential Bounds

This module develops the exact inclusion--exclusion occupancy probability
`ProbabilityTheory.multinomialAllOccupiedProb K q T`—the probability that `T` independent
multinomial trials cover `K` distinguished equiprobable cells, each carrying probability `q`
(`0 ≤ q`, `K * q ≤ 1`)—together with its simplex realization, multinomial measure bridge,
differential and combinatorial identities, monotonicity properties, integral-free exponential upper
bounds, and domain-sharpness counterexamples. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ProbabilityTheory.multinomialAllOccupiedProb`: the inclusion--exclusion occupancy probability
  `∑ j ∈ Finset.range (K + 1), (-1) ^ j * K.choose j * (1 - j * q) ^ T`.
* `ProbabilityTheory.multinomialOccupancySimplex`: the standard simplex on `Option (Fin K)`
  assigning weight `q` to each `some i` and residual weight `1 - K * q` to `none`.

## Main results

* `ProbabilityTheory.multinomialAllOccupiedProb_def`,
  `ProbabilityTheory.multinomialAllOccupiedProb_zero_left`,
  `ProbabilityTheory.multinomialAllOccupiedProb_one`,
  `ProbabilityTheory.multinomialAllOccupiedProb_zero_right`,
  `ProbabilityTheory.multinomialAllOccupiedProb_zero_prob`: unfolding formula and boundary
  evaluations at `K = 0`, `K = 1`, `T = 0`, and `q = 0`.
* `ProbabilityTheory.multinomialOccupancySimplex_weights_some`,
  `ProbabilityTheory.multinomialOccupancySimplex_weights_none`: simplex coordinate evaluators.
* `ProbabilityTheory.multinomialMeasure_real_forall_pos_of_subset`,
  `ProbabilityTheory.multinomialMeasure_real_exists_zero_of_subset`,
  `ProbabilityTheory.multinomialMeasure_real_forall_pos_eq`,
  `ProbabilityTheory.multinomialAllOccupiedProb_nonneg`,
  `ProbabilityTheory.multinomialAllOccupiedProb_le_one`: exact multinomial measure bridges under
  `TauCeti.Probability.multinomialMeasure` and `[0, 1]` bounds on `0 ≤ q`, `K * q ≤ 1`.
* `ProbabilityTheory.hasDerivAt_multinomialAllOccupiedProb`,
  `ProbabilityTheory.multinomialAllOccupiedProb_succ_sub`,
  `ProbabilityTheory.multinomialAllOccupiedProb_add_one_sub`,
  `ProbabilityTheory.multinomialAllOccupiedProb_eq_sum_binomial`: exact `q`-derivative,
  bin-increment difference, trial-increment difference, and first-hit binomial decomposition.
* `ProbabilityTheory.multinomialAllOccupiedProb_mono_right`,
  `ProbabilityTheory.monotoneOn_multinomialAllOccupiedProb_prob`,
  `ProbabilityTheory.multinomialAllOccupiedProb_succ_le`,
  `ProbabilityTheory.multinomialAllOccupiedProb_antitone_bins`,
  `ProbabilityTheory.multinomialAllOccupiedProb_le_adj`,
  `ProbabilityTheory.multinomialAllOccupiedProb_mul_le_succ`,
  `ProbabilityTheory.multinomialAllOccupiedProb_le_exp_div`,
  `ProbabilityTheory.multinomialAllOccupiedProb_le_exp`: monotonicity in `T` and `q`, antitonicity
  in `K`, adjacent-bin comparison, multiplicative step growth, and integral-free exponential upper
  bounds.
* `ProbabilityTheory.multinomialAllOccupiedProb_benchmark_witness`,
  `ProbabilityTheory.exists_not_multinomialAllOccupiedProb_succ_le`,
  `ProbabilityTheory.exists_not_multinomialAllOccupiedProb_mul_le_succ`,
  `ProbabilityTheory.exists_not_multinomialAllOccupiedProb_le_exp`,
  `ProbabilityTheory.exists_not_multinomialAllOccupiedProb_le_exp_div`: exact rational benchmark
  at `(2, 1 / 3, 3)` and counterexamples showing sharpness of `K * q ≤ 1`.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed.,
  Wiley, New York, 1968, Chapter IV.
* V. F. Kolchin, B. A. Sevast'yanov, and V. P. Chistyakov, *Random Allocations*, V. H. Winston
  & Sons / Wiley, Washington, DC, 1978.
* Vivekanand Paligadu, Oliver Johnson, Matthew Aldridge, *Small error algorithms for tropical
  group testing*, arXiv:2309.07264 (2023) (source licensed under CC BY 4.0).

## Tags

multinomial distribution, occupancy problem, coupon collector, inclusion-exclusion,
exponential tail bound
-/

public section

noncomputable section

open Convexity Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### Inclusion--exclusion definition, evaluators, and occupancy simplex -/

/-- The inclusion--exclusion occupancy probability that `T` independent multinomial trials fill
`K` distinguished equiprobable cells of individual probability `q`. -/
@[expose] def multinomialAllOccupiedProb (K : ℕ) (q : ℝ) (T : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * (1 - (j : ℝ) * q) ^ T

/-- Unfolding formula for `ProbabilityTheory.multinomialAllOccupiedProb`. -/
theorem multinomialAllOccupiedProb_def (K : ℕ) (q : ℝ) (T : ℕ) :
    multinomialAllOccupiedProb K q T =
      ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * (1 - (j : ℝ) * q) ^ T :=
  rfl

/-- With `0` distinguished cells, the all-occupied probability is `1`. -/
@[simp, grind =]
theorem multinomialAllOccupiedProb_zero_left (q : ℝ) (T : ℕ) :
    multinomialAllOccupiedProb 0 q T = 1 := by
  simp [multinomialAllOccupiedProb_def]

/-- With `1` distinguished cell of probability `q`, the all-occupied probability in `T` trials is
`1 - (1 - q) ^ T`. -/
@[simp, grind =]
theorem multinomialAllOccupiedProb_one (q : ℝ) (T : ℕ) :
    multinomialAllOccupiedProb 1 q T = 1 - (1 - q) ^ T := by
  rw [multinomialAllOccupiedProb_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_mul, sub_zero,
    one_pow, mul_one, pow_one, Nat.choose_one_right, one_mul, neg_mul]
  ring

/-- With `0` trials, the all-occupied probability is `1` when `K = 0` and `0` when `K ≠ 0`. -/
@[simp, grind =]
theorem multinomialAllOccupiedProb_zero_right (K : ℕ) (q : ℝ) :
    multinomialAllOccupiedProb K q 0 = if K = 0 then 1 else 0 := by
  rw [multinomialAllOccupiedProb_def]
  simp only [pow_zero, mul_one]
  exact_mod_cast (Int.alternating_sum_range_choose (n := K))

/-- When `K ≠ 0` and the per-cell probability `q` is `0`, the all-occupied probability vanishes
for every trial count `T`. -/
theorem multinomialAllOccupiedProb_zero_prob {K T : ℕ} (hK : K ≠ 0) :
    multinomialAllOccupiedProb K 0 T = 0 := by
  rw [multinomialAllOccupiedProb_def]
  simp only [mul_zero, sub_zero, one_pow, mul_one]
  have h : (∑ j ∈ Finset.range (K + 1), ((-1 : ℤ) ^ j * (K.choose j : ℤ))) = 0 :=
    Int.alternating_sum_range_choose_of_ne hK
  exact_mod_cast h

/-- The standard probability simplex on `Option (Fin K)` assigning probability `q` to each
distinguished cell `some i` and residual probability `1 - K * q` to `none`. -/
@[expose] def multinomialOccupancySimplex (K : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hqK : (K : ℝ) * q ≤ 1) :
    StdSimplex NNReal (Option (Fin K)) where
  weights := Finsupp.equivFunOnFinite.symm fun x : Option (Fin K) ↦
    x.elim (NNReal.mk (1 - (K : ℝ) * q) (sub_nonneg.mpr hqK)) fun _ ↦ NNReal.mk q hq0
  nonneg _ := bot_le
  total := by
    apply NNReal.eq
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Fintype.sum_option, Option.elim_none,
      Option.elim_some]
    push_cast
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- The simplex weight of each distinguished cell `some i` in `multinomialOccupancySimplex` is
`q`. -/
@[simp, grind =]
theorem multinomialOccupancySimplex_weights_some (K : ℕ) (q : ℝ) (hq0 : 0 ≤ q)
    (hqK : (K : ℝ) * q ≤ 1) (i : Fin K) :
    (multinomialOccupancySimplex K q hq0 hqK).weights (some i) = NNReal.mk q hq0 := by
  apply NNReal.eq
  simp [multinomialOccupancySimplex]

/-- The simplex weight of the residual cell `none` in `multinomialOccupancySimplex` is
`1 - K * q`. -/
@[simp, grind =]
theorem multinomialOccupancySimplex_weights_none (K : ℕ) (q : ℝ) (hq0 : 0 ≤ q)
    (hqK : (K : ℝ) * q ≤ 1) :
    (multinomialOccupancySimplex K q hq0 hqK).weights none =
      NNReal.mk (1 - (K : ℝ) * q) (sub_nonneg.mpr hqK) := by
  apply NNReal.eq
  simp [multinomialOccupancySimplex]

/-! ### Exact multinomial measure bridge -/

private lemma measurableSet_forall_eq_zero {ι : Type*} (A : Finset ι) :
    MeasurableSet {k : ι → ℕ | ∀ i ∈ A, k i = 0} := by
  have hEq : {k : ι → ℕ | ∀ i ∈ A, k i = 0} = ⋂ i ∈ A, (fun k : ι → ℕ ↦ k i) ⁻¹' {0} := by
    ext k; simp
  rw [hEq]
  exact MeasurableSet.biInter A.countable_toSet fun i _ ↦
    (measurable_pi_apply i) (measurableSet_singleton 0)

private lemma measurableSet_forall_one_le {ι : Type*} (s : Finset ι) :
    MeasurableSet {k : ι → ℕ | ∀ i ∈ s, 1 ≤ k i} := by
  have hEq : {k : ι → ℕ | ∀ i ∈ s, 1 ≤ k i} = ⋂ i ∈ s, (fun k : ι → ℕ ↦ k i) ⁻¹' Set.Ici 1 := by
    ext k; simp
  rw [hEq]
  exact MeasurableSet.biInter s.countable_toSet fun i _ ↦
    (measurable_pi_apply i) measurableSet_Ici

private lemma measureReal_multinomialMeasure_forall_zero {ι : Type*} [Fintype ι]
    (T : ℕ) (p : StdSimplex NNReal ι) (A : Finset ι) {q : ℝ}
    (hq : ∀ i ∈ A, (p.weights i : ℝ) = q) :
    (multinomialMeasure T p).real {k : ι → ℕ | ∀ i ∈ A, k i = 0} =
      (1 - (A.card : ℝ) * q) ^ T := by
  classical
  let instMeas : MeasurableSpace ι := ⊤
  have instSing : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let f : (Fin T → ι) → (ι → ℕ) := fun x i ↦ (Finset.univ.filter fun j ↦ x j = i).card
  have hf_meas : Measurable f := measurable_of_finite f
  have hmap : (Measure.pi fun _ : Fin T ↦ categoricalMeasure p).map f =
      multinomialMeasure T p := by
    simpa [f] using map_card_filter_pi_categoricalMeasure (J := Fin T) p
  let S : Set (ι → ℕ) := {k | ∀ i ∈ A, k i = 0}
  have hpre : f ⁻¹' S = Set.pi Set.univ (fun _ : Fin T ↦ ((A : Set ι)ᶜ)) := by
    ext x
    simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, f, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, Set.mem_pi, Set.mem_compl_iff, Finset.mem_coe]
    exact ⟨fun hx j _ hjA ↦ hx (x j) hjA (Finset.mem_univ j) rfl,
      fun hx i hiA j _ hxj ↦ hx j (Set.mem_univ j) (hxj ▸ hiA)⟩
  have hcat_compl : ((categoricalMeasure p) (A : Set ι)ᶜ).toReal = 1 - (A.card : ℝ) * q := by
    have hprob : IsProbabilityMeasure (categoricalMeasure p) := inferInstance
    have hA_meas : MeasurableSet (A : Set ι) := MeasurableSet.of_discrete
    rw [← measureReal_def, measureReal_compl hA_meas, measureReal_def, measure_univ,
      ENNReal.toReal_one, ← sum_measureReal_singleton]
    simp only [categoricalMeasure_real_singleton]
    have hsum : ∑ i ∈ A, (p.weights i : ℝ) = (A.card : ℝ) * q := by
      calc
        ∑ i ∈ A, (p.weights i : ℝ) = ∑ _ ∈ A, q := Finset.sum_congr rfl hq
        _ = (A.card : ℝ) * q := by simp
    rw [hsum]
  rw [← hmap, map_measureReal_apply hf_meas (measurableSet_forall_eq_zero A), hpre,
    measureReal_def, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
    hcat_compl]

/-- Under a multinomial law `multinomialMeasure T p` on `ι → ℕ`, if every cell in a finite
subset `s : Finset ι` has probability `q`, then the event that every cell in `s` receives at
least one trial has real measure `multinomialAllOccupiedProb s.card q T`. -/
theorem multinomialMeasure_real_forall_pos_of_subset {ι : Type*} [Fintype ι]
    (T : ℕ) (p : StdSimplex NNReal ι) (s : Finset ι) {q : ℝ}
    (hq : ∀ i ∈ s, (p.weights i : ℝ) = q) :
    (multinomialMeasure T p).real {k : ι → ℕ | ∀ i ∈ s, 1 ≤ k i} =
      multinomialAllOccupiedProb s.card q T := by
  classical
  let μ := multinomialMeasure T p
  let E : Set (ι → ℕ) := {k | ∀ i ∈ s, 1 ≤ k i}
  have hE_meas : MeasurableSet E := measurableSet_forall_one_le s
  -- Step 1: expand the event indicator as an alternating sum over `s.powerset`.
  have hind : ∀ k : ι → ℕ, E.indicator (1 : (ι → ℕ) → ℝ) k =
      ∑ A ∈ s.powerset, (-1 : ℝ) ^ A.card *
        ({m : ι → ℕ | ∀ i ∈ A, m i = 0}.indicator (1 : (ι → ℕ) → ℝ) k) := by
    intro k
    have hprod_eq : E.indicator (1 : (ι → ℕ) → ℝ) k =
        ∏ i ∈ s, ((1 : ℝ) - if k i = 0 then (1 : ℝ) else 0) := by
      by_cases hk : ∀ i ∈ s, 1 ≤ k i
      · have hE_k : k ∈ E := hk
        rw [Set.indicator_of_mem hE_k]
        symm
        apply Finset.prod_eq_one
        intro i hi
        have hne : k i ≠ 0 := Nat.ne_of_gt (hk i hi)
        simp [hne]
      · have hE_k : k ∉ E := hk
        rw [Set.indicator_of_notMem hE_k]
        push Not at hk
        obtain ⟨i, hi, hlt⟩ := hk
        have hzero : k i = 0 := by omega
        symm
        exact Finset.prod_eq_zero hi (by simp [hzero])
    rw [hprod_eq, Finset.prod_sub (fun _ ↦ (1 : ℝ)) (fun i ↦ if k i = 0 then (1 : ℝ) else 0) s]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    simp only [Finset.prod_const_one, mul_one]
    congr 1
    by_cases hA : ∀ i ∈ A, k i = 0
    · have hmem : k ∈ {m : ι → ℕ | ∀ i ∈ A, m i = 0} := hA
      rw [Set.indicator_of_mem hmem]
      exact Finset.prod_eq_one fun i hi ↦ by simp [hA i hi]
    · have hnot : k ∉ {m : ι → ℕ | ∀ i ∈ A, m i = 0} := hA
      rw [Set.indicator_of_notMem hnot]
      push Not at hA
      obtain ⟨i, hi, hne⟩ := hA
      exact Finset.prod_eq_zero hi (by simp [hne])
  -- Step 2: integrate term by term and evaluate each empty-subset cylinder probability.
  have hfun : (fun k ↦ E.indicator (1 : (ι → ℕ) → ℝ) k) =
      fun k ↦ ∑ A ∈ s.powerset, (-1 : ℝ) ^ A.card *
        ({m : ι → ℕ | ∀ i ∈ A, m i = 0}.indicator (1 : (ι → ℕ) → ℝ) k) := funext hind
  rw [← integral_indicator_one hE_meas, hfun,
    integral_finsetSum _ fun A _ ↦ integrable_multinomialMeasure _ T p]
  have hterm : ∀ A ∈ s.powerset,
      ∫ k, (-1 : ℝ) ^ A.card *
        ({m : ι → ℕ | ∀ i ∈ A, m i = 0}.indicator (1 : (ι → ℕ) → ℝ) k) ∂μ =
          (-1 : ℝ) ^ A.card * (1 - (A.card : ℝ) * q) ^ T := by
    intro A hA
    have hAs : A ⊆ s := Finset.mem_powerset.mp hA
    rw [integral_const_mul, integral_indicator_one (measurableSet_forall_eq_zero A)]
    congr 1
    exact measureReal_multinomialMeasure_forall_zero T p A fun i hi ↦ hq i (hAs hi)
  -- Step 3: group subsets by cardinality `j = A.card` to match `multinomialAllOccupiedProb`.
  rw [Finset.sum_congr rfl hterm]
  have hgroup := Finset.sum_powerset_apply_card
    (fun j ↦ (-1 : ℝ) ^ j * (1 - (j : ℝ) * q) ^ T) (x := s)
  rw [hgroup, multinomialAllOccupiedProb_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nsmul_eq_mul]
  ring

/-- Under a multinomial law `multinomialMeasure T p` on `ι → ℕ`, if every cell in `s : Finset ι`
has probability `q`, then the event that at least one cell in `s` receives count zero has real
measure `1 - multinomialAllOccupiedProb s.card q T`. -/
theorem multinomialMeasure_real_exists_zero_of_subset {ι : Type*} [Fintype ι]
    (T : ℕ) (p : StdSimplex NNReal ι) (s : Finset ι) {q : ℝ}
    (hq : ∀ i ∈ s, (p.weights i : ℝ) = q) :
    (multinomialMeasure T p).real {k : ι → ℕ | ∃ i ∈ s, k i = 0} =
      1 - multinomialAllOccupiedProb s.card q T := by
  classical
  have hprob : IsProbabilityMeasure (multinomialMeasure T p) :=
    isProbabilityMeasure_multinomialMeasure T p
  have hset : {k : ι → ℕ | ∃ i ∈ s, k i = 0} = {k : ι → ℕ | ∀ i ∈ s, 1 ≤ k i}ᶜ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall, not_le]
    exact ⟨fun ⟨i, hi, hk⟩ ↦ ⟨i, hi, by omega⟩, fun ⟨i, hi, hk⟩ ↦ ⟨i, hi, by omega⟩⟩
  rw [hset, measureReal_compl (measurableSet_forall_one_le s), measureReal_def, measure_univ,
    ENNReal.toReal_one, multinomialMeasure_real_forall_pos_of_subset T p s hq]

/-- Under `multinomialMeasure T (multinomialOccupancySimplex K q hq0 hqK)`, the event that all
`K` distinguished cells `some i` receive positive counts has real measure
`multinomialAllOccupiedProb K q T`. -/
theorem multinomialMeasure_real_forall_pos_eq (K : ℕ) (q : ℝ) (hq0 : 0 ≤ q)
    (hqK : (K : ℝ) * q ≤ 1) (T : ℕ) :
    (multinomialMeasure T (multinomialOccupancySimplex K q hq0 hqK)).real
        {k | ∀ i : Fin K, 1 ≤ k (some i)} =
      multinomialAllOccupiedProb K q T := by
  let s : Finset (Option (Fin K)) := Finset.univ.image Option.some
  have hs_card : s.card = K := by
    rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_univ,
      Fintype.card_fin]
  have hset : {k : Option (Fin K) → ℕ | ∀ i : Fin K, 1 ≤ k (some i)} =
      {k : Option (Fin K) → ℕ | ∀ x ∈ s, 1 ≤ k x} := by
    ext k
    simp [s]
  rw [hset, multinomialMeasure_real_forall_pos_of_subset T _ s, hs_card]
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  simp

/-- On the simplex domain `0 ≤ q` and `K * q ≤ 1`, `multinomialAllOccupiedProb K q T` is
nonnegative. -/
theorem multinomialAllOccupiedProb_nonneg {K T : ℕ} {q : ℝ} (hq0 : 0 ≤ q)
    (hqK : (K : ℝ) * q ≤ 1) : 0 ≤ multinomialAllOccupiedProb K q T := by
  rw [← multinomialMeasure_real_forall_pos_eq K q hq0 hqK T]
  exact measureReal_nonneg

/-- On the simplex domain `0 ≤ q` and `K * q ≤ 1`, `multinomialAllOccupiedProb K q T` is at most
`1`. -/
theorem multinomialAllOccupiedProb_le_one {K T : ℕ} {q : ℝ} (hq0 : 0 ≤ q)
    (hqK : (K : ℝ) * q ≤ 1) : multinomialAllOccupiedProb K q T ≤ 1 := by
  have hprob : IsProbabilityMeasure
      (multinomialMeasure T (multinomialOccupancySimplex K q hq0 hqK)) :=
    isProbabilityMeasure_multinomialMeasure T _
  rw [← multinomialMeasure_real_forall_pos_eq K q hq0 hqK T]
  exact measureReal_le_one

/-! ### Exact algebraic and differential identities -/

private lemma one_sub_succ_mul_pow (m T : ℕ) {q : ℝ} (hq : q ≠ 1) :
    (1 - ((m + 1 : ℕ) : ℝ) * q) ^ T = (1 - q) ^ T * (1 - (m : ℝ) * (q / (1 - q))) ^ T := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  rw [← mul_pow]
  congr 1
  field_simp [h1q]
  push_cast
  ring

private lemma sum_neg_one_pow_choose_mul_nat_mul_pow (K T : ℕ) {q : ℝ} (hq : q ≠ 1) :
    ∑ j ∈ Finset.range (K + 2),
        (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * (j : ℝ) * (1 - (j : ℝ) * q) ^ T =
      -((K + 1 : ℕ) : ℝ) * (1 - q) ^ T *
        multinomialAllOccupiedProb K (q / (1 - q)) T := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, multinomialAllOccupiedProb_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hchoose : ((m + 1 : ℕ) : ℝ) * ((K + 1).choose (m + 1) : ℝ) =
      ((K + 1 : ℕ) : ℝ) * (K.choose m : ℝ) := by
    exact_mod_cast (by simpa [mul_comm] using (Nat.add_one_mul_choose_eq K m).symm)
  rw [one_sub_succ_mul_pow m T hq, pow_succ]
  calc
    (-1 : ℝ) ^ m * -1 * ((K + 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) *
        ((1 - q) ^ T * (1 - (m : ℝ) * (q / (1 - q))) ^ T)
      = -((-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) * ((K + 1).choose (m + 1) : ℝ)) *
          (1 - q) ^ T * (1 - (m : ℝ) * (q / (1 - q))) ^ T) := by ring
    _ = -((K + 1 : ℕ) : ℝ) * (1 - q) ^ T *
          ((-1 : ℝ) ^ m * (K.choose m : ℝ) * (1 - (m : ℝ) * (q / (1 - q))) ^ T) := by
        rw [hchoose]; ring

private lemma sum_neg_one_pow_choose_succ (K : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * f j =
      ∑ r ∈ Finset.range (K + 1), (-1 : ℝ) ^ r * (K.choose r : ℝ) * (f r - f (r + 1)) := by
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hsplit : ∑ x ∈ Finset.range (K + 1),
      (-1 : ℝ) ^ (x + 1) * ((K + 1).choose (x + 1) : ℝ) * f (x + 1) =
      (∑ x ∈ Finset.range (K + 1),
        (-1 : ℝ) ^ (x + 1) * (K.choose (x + 1) : ℝ) * f (x + 1)) +
      ∑ x ∈ Finset.range (K + 1), (-1 : ℝ) ^ (x + 1) * (K.choose x : ℝ) * f (x + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  have hshift : (∑ x ∈ Finset.range (K + 1),
      (-1 : ℝ) ^ (x + 1) * (K.choose (x + 1) : ℝ) * f (x + 1)) + f 0 =
      ∑ r ∈ Finset.range (K + 1), (-1 : ℝ) ^ r * (K.choose r : ℝ) * f r := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self K)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    symm
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [hsplit, add_right_comm, hshift, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [pow_succ]
  ring

/-- Exact derivative of `q ↦ multinomialAllOccupiedProb K q T` for `1 ≤ K`, `1 ≤ T`, and
`q ≠ 1`. -/
theorem hasDerivAt_multinomialAllOccupiedProb {K T : ℕ} {q : ℝ} (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hq : q ≠ 1) :
    HasDerivAt (fun x ↦ multinomialAllOccupiedProb K x T)
      ((T : ℝ) * (K : ℝ) * (1 - q) ^ (T - 1) *
        multinomialAllOccupiedProb (K - 1) (q / (1 - q)) (T - 1)) q := by
  obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le' hK
  obtain ⟨T', rfl⟩ := Nat.exists_eq_add_of_le' hT
  have hterm (j : ℕ) : HasDerivAt
      (fun x : ℝ ↦ (-1 : ℝ) ^ j * ((K' + 1).choose j : ℝ) * (1 - (j : ℝ) * x) ^ (T' + 1))
      ((-1 : ℝ) ^ j * ((K' + 1).choose j : ℝ) *
        (((T' + 1 : ℕ) : ℝ) * (1 - (j : ℝ) * q) ^ T' * (-(j : ℝ)))) q := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 - (j : ℝ) * x) (-(j : ℝ)) q := by
      simpa using (hasDerivAt_id q |>.const_mul (j : ℝ)).const_sub 1
    simpa [Nat.add_sub_cancel] using (hlin.pow (T' + 1)).const_mul _
  have hsum : HasDerivAt (fun x ↦ multinomialAllOccupiedProb (K' + 1) x (T' + 1))
      (∑ j ∈ Finset.range (K' + 2), (-1 : ℝ) ^ j * ((K' + 1).choose j : ℝ) *
        (((T' + 1 : ℕ) : ℝ) * (1 - (j : ℝ) * q) ^ T' * (-(j : ℝ)))) q := by
    simpa [multinomialAllOccupiedProb_def] using
      HasDerivAt.fun_sum (u := Finset.range (K' + 2)) fun j _ ↦ hterm j
  convert hsum using 1
  have hre : ∑ j ∈ Finset.range (K' + 2), (-1 : ℝ) ^ j * ((K' + 1).choose j : ℝ) *
        (((T' + 1 : ℕ) : ℝ) * (1 - (j : ℝ) * q) ^ T' * (-(j : ℝ))) =
      -((T' + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (K' + 2),
        (-1 : ℝ) ^ j * ((K' + 1).choose j : ℝ) * (j : ℝ) * (1 - (j : ℝ) * q) ^ T' := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hre, sum_neg_one_pow_choose_mul_nat_mul_pow K' T' hq]
  simp only [Nat.add_sub_cancel]
  ring

/-- Bin-step difference identity for `multinomialAllOccupiedProb` at `q ≠ 1`. -/
theorem multinomialAllOccupiedProb_succ_sub (K : ℕ) {q : ℝ} (T : ℕ) (hq : q ≠ 1) :
    multinomialAllOccupiedProb (K + 1) q T - multinomialAllOccupiedProb K q T =
      -(1 - q) ^ T * multinomialAllOccupiedProb K (q / (1 - q)) T := by
  rw [multinomialAllOccupiedProb_def, sum_neg_one_pow_choose_succ,
    multinomialAllOccupiedProb_def, multinomialAllOccupiedProb_def]
  have hsplit : ∑ r ∈ Finset.range (K + 1), (-1 : ℝ) ^ r * (K.choose r : ℝ) *
      ((1 - (r : ℝ) * q) ^ T - (1 - ((r + 1 : ℕ) : ℝ) * q) ^ T) =
      (∑ r ∈ Finset.range (K + 1), (-1 : ℝ) ^ r * (K.choose r : ℝ) * (1 - (r : ℝ) * q) ^ T) -
      ∑ r ∈ Finset.range (K + 1), (-1 : ℝ) ^ r * (K.choose r : ℝ) *
        (1 - ((r + 1 : ℕ) : ℝ) * q) ^ T := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hsplit, sub_sub_cancel_left, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [one_sub_succ_mul_pow r T hq]
  ring

/-- Trial-step difference identity for `multinomialAllOccupiedProb` when `1 ≤ K` and `q ≠ 1`. -/
theorem multinomialAllOccupiedProb_add_one_sub {K T : ℕ} {q : ℝ} (hK : 1 ≤ K) (hq : q ≠ 1) :
    multinomialAllOccupiedProb K q (T + 1) - multinomialAllOccupiedProb K q T =
      (K : ℝ) * q * (1 - q) ^ T * multinomialAllOccupiedProb (K - 1) (q / (1 - q)) T := by
  obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le' hK
  rw [multinomialAllOccupiedProb_def, multinomialAllOccupiedProb_def, ← Finset.sum_sub_distrib]
  have hdiff : ∑ j ∈ Finset.range (K' + 2),
      ((-1 : ℝ) ^ j * ((K' + 1).choose j : ℝ) * (1 - (j : ℝ) * q) ^ (T + 1) -
        (-1 : ℝ) ^ j * ((K' + 1).choose j : ℝ) * (1 - (j : ℝ) * q) ^ T) =
      (-q) * ∑ j ∈ Finset.range (K' + 2),
        (-1 : ℝ) ^ j * ((K' + 1).choose j : ℝ) * (j : ℝ) * (1 - (j : ℝ) * q) ^ T := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
  rw [hdiff, sum_neg_one_pow_choose_mul_nat_mul_pow K' T hq]
  simp only [Nat.add_sub_cancel]
  ring

/-- First-hit binomial decomposition for `multinomialAllOccupiedProb` when `1 ≤ K` and `q ≠ 1`. -/
theorem multinomialAllOccupiedProb_eq_sum_binomial {K T : ℕ} {q : ℝ} (hK : 1 ≤ K)
    (hq : q ≠ 1) :
    multinomialAllOccupiedProb K q T =
      ∑ m ∈ Finset.Icc 1 T, (T.choose m : ℝ) * q ^ m * (1 - q) ^ (T - m) *
        multinomialAllOccupiedProb (K - 1) (q / (1 - q)) (T - m) := by
  obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le' hK
  simp only [Nat.add_sub_cancel, multinomialAllOccupiedProb_def]
  symm
  calc
    ∑ m ∈ Finset.Icc 1 T, (T.choose m : ℝ) * q ^ m * (1 - q) ^ (T - m) *
        ∑ r ∈ Finset.range (K' + 1),
          (-1 : ℝ) ^ r * (K'.choose r : ℝ) * (1 - (r : ℝ) * (q / (1 - q))) ^ (T - m)
      = ∑ m ∈ Finset.Icc 1 T, ∑ r ∈ Finset.range (K' + 1),
          (-1 : ℝ) ^ r * (K'.choose r : ℝ) *
            ((T.choose m : ℝ) * q ^ m * (1 - ((r + 1 : ℕ) : ℝ) * q) ^ (T - m)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [one_sub_succ_mul_pow r (T - m) hq]
      ring
    _ = ∑ r ∈ Finset.range (K' + 1), (-1 : ℝ) ^ r * (K'.choose r : ℝ) *
          ∑ m ∈ Finset.Icc 1 T,
            (T.choose m : ℝ) * q ^ m * (1 - ((r + 1 : ℕ) : ℝ) * q) ^ (T - m) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.mul_sum]
    _ = ∑ r ∈ Finset.range (K' + 1), (-1 : ℝ) ^ r * (K'.choose r : ℝ) *
          ((1 - (r : ℝ) * q) ^ T - (1 - ((r + 1 : ℕ) : ℝ) * q) ^ T) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      have hbin : (∑ m ∈ Finset.range (T + 1),
          (T.choose m : ℝ) * q ^ m * (1 - ((r + 1 : ℕ) : ℝ) * q) ^ (T - m)) =
          (1 - (r : ℝ) * q) ^ T := by
        have hadd := add_pow q (1 - ((r + 1 : ℕ) : ℝ) * q) T
        have hbase : q + (1 - ((r + 1 : ℕ) : ℝ) * q) = 1 - (r : ℝ) * q := by push_cast; ring
        rw [hbase] at hadd
        trans ∑ m ∈ Finset.range (T + 1),
            q ^ m * (1 - ((r + 1 : ℕ) : ℝ) * q) ^ (T - m) * (T.choose m : ℝ)
        · exact Finset.sum_congr rfl fun m _ ↦ by ring
        · exact hadd.symm
      rw [← hbin, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos T),
        Nat.zero_add, Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero,
        add_sub_cancel_left]
    _ = ∑ j ∈ Finset.range (K' + 2),
          (-1 : ℝ) ^ j * ((K' + 1).choose j : ℝ) * (1 - (j : ℝ) * q) ^ T :=
      (sum_neg_one_pow_choose_succ K' (fun j ↦ (1 - (j : ℝ) * q) ^ T)).symm

/-! ### Monotonicity and sharp exponential upper bounds -/

private lemma rescaled_simplex_bounds {K : ℕ} {q : ℝ} (hK : 1 ≤ K) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hqK : (K : ℝ) * q ≤ 1) :
    0 ≤ q / (1 - q) ∧ ((K - 1 : ℕ) : ℝ) * (q / (1 - q)) ≤ 1 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  refine ⟨div_nonneg hq0 h1q.le, ?_⟩
  rw [Nat.cast_sub hK, Nat.cast_one, mul_div_assoc']
  refine (div_le_one h1q).mpr ?_
  calc
    ((K : ℝ) - 1) * q = (K : ℝ) * q - q := by ring
    _ ≤ 1 - q := sub_le_sub_right hqK q

/-- Monotonicity of `multinomialAllOccupiedProb K q T` in the trial count `T` on the simplex
domain `0 ≤ q` and `K * q ≤ 1`. -/
theorem multinomialAllOccupiedProb_mono_right {K T₁ T₂ : ℕ} {q : ℝ} (hT : T₁ ≤ T₂)
    (hq0 : 0 ≤ q) (hqK : (K : ℝ) * q ≤ 1) :
    multinomialAllOccupiedProb K q T₁ ≤ multinomialAllOccupiedProb K q T₂ := by
  have hstep : ∀ T : ℕ,
      multinomialAllOccupiedProb K q T ≤ multinomialAllOccupiedProb K q (T + 1) := by
    intro T
    by_cases hK : K = 0
    · subst hK; simp
    · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK
      rcases eq_or_lt_of_le (show q ≤ 1 by nlinarith [show (1 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK1])
        with rfl | hq1
      · have hKe1 : K = 1 := by
          have : (K : ℝ) ≤ 1 := by simpa using hqK
          exact_mod_cast le_antisymm (by exact_mod_cast this) hK1
        subst hKe1
        simp only [multinomialAllOccupiedProb_one, sub_self]
        cases T <;> simp
      · have hne : q ≠ 1 := hq1.ne
        have ⟨hqs0, hqsK⟩ := rescaled_simplex_bounds hK1 hq0 hq1 hqK
        have hnonneg : 0 ≤ multinomialAllOccupiedProb (K - 1) (q / (1 - q)) T :=
          multinomialAllOccupiedProb_nonneg hqs0 hqsK
        have hdiff := multinomialAllOccupiedProb_add_one_sub (T := T) hK1 hne
        have hpos : 0 ≤ (K : ℝ) * q * (1 - q) ^ T *
            multinomialAllOccupiedProb (K - 1) (q / (1 - q)) T :=
          mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg K) hq0)
            (pow_nonneg (sub_nonneg.mpr hq1.le) T)) hnonneg
        linarith
  exact Nat.le_induction le_rfl (fun _ _ ih ↦ ih.trans (hstep _)) T₂ hT

/-- Monotonicity of `q ↦ multinomialAllOccupiedProb K q T` on `{q : ℝ | 0 ≤ q ∧ K * q ≤ 1}`. -/
theorem monotoneOn_multinomialAllOccupiedProb_prob (K T : ℕ) :
    MonotoneOn (fun q ↦ multinomialAllOccupiedProb K q T) {q : ℝ | 0 ≤ q ∧ (K : ℝ) * q ≤ 1} := by
  rcases Nat.lt_trichotomy K 1 with hK0 | rfl | hK2
  · obtain rfl : K = 0 := by omega
    intro a _ b _ _
    simp
  · intro a ha b hb hab
    simp only [multinomialAllOccupiedProb_one, Set.mem_ofPred_eq, Nat.cast_one,
      one_mul] at ha hb ⊢
    exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr hb.2) (sub_le_sub_left hab 1) T) 1
  · by_cases hT0 : T = 0
    · subst hT0
      intro a _ b _ _
      simp
    · have hT1 : 1 ≤ T := Nat.pos_of_ne_zero hT0
      have hK1 : 1 ≤ K := le_trans (by decide) hK2.le
      let D : Set ℝ := {q : ℝ | 0 ≤ q ∧ (K : ℝ) * q ≤ 1}
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      have hD_eq : D = Set.Icc (0 : ℝ) (1 / (K : ℝ)) := by
        ext q
        simp only [D, Set.mem_ofPred_eq, Set.mem_Icc, le_div_iff₀ hK_pos]
        constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> linarith
      have hD_conv : Convex ℝ D := by
        rw [hD_eq]
        exact convex_Icc 0 (1 / (K : ℝ))
      have hcont : ContinuousOn (fun q ↦ multinomialAllOccupiedProb K q T) D := by
        have hcont_all : Continuous fun q ↦ multinomialAllOccupiedProb K q T := by
          simp_rw [multinomialAllOccupiedProb_def]
          fun_prop
        exact hcont_all.continuousOn
      have hint_sub : interior D ⊆ Set.Ioo (0 : ℝ) (1 / (K : ℝ)) := by
        rw [hD_eq, interior_Icc]
      have hq_lt1 : ∀ q ∈ interior D, q < 1 := by
        intro q hq
        have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
        have : 1 / (K : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hK_ge2
        linarith [(hint_sub hq).2]
      have hdiff_pt : ∀ q ∈ interior D, HasDerivAt (fun x ↦ multinomialAllOccupiedProb K x T)
          ((T : ℝ) * (K : ℝ) * (1 - q) ^ (T - 1) *
            multinomialAllOccupiedProb (K - 1) (q / (1 - q)) (T - 1)) q :=
        fun q hq ↦ hasDerivAt_multinomialAllOccupiedProb hK1 hT1 (hq_lt1 q hq).ne
      apply monotoneOn_of_deriv_nonneg hD_conv hcont
      · exact fun q hq ↦ (hdiff_pt q hq).differentiableAt.differentiableWithinAt
      · intro q hq
        have hq_mem := hint_sub hq
        have hqK : (K : ℝ) * q ≤ 1 := (le_div_iff₀' hK_pos).mp hq_mem.2.le
        have ⟨hqs0, hqsK⟩ := rescaled_simplex_bounds hK1 hq_mem.1.le (hq_lt1 q hq) hqK
        rw [(hdiff_pt q hq).deriv]
        exact mul_nonneg
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg T) hK_pos.le)
            (pow_nonneg (sub_nonneg.mpr (hq_lt1 q hq).le) _))
          (multinomialAllOccupiedProb_nonneg hqs0 hqsK)

/-- Increasing the number of distinguished bins from `K` to `K + 1` decreases
`multinomialAllOccupiedProb` whenever `0 ≤ q` and `(K + 1) * q ≤ 1`. -/
theorem multinomialAllOccupiedProb_succ_le {K T : ℕ} {q : ℝ} (hq0 : 0 ≤ q)
    (hqK : ((K + 1 : ℕ) : ℝ) * q ≤ 1) :
    multinomialAllOccupiedProb (K + 1) q T ≤ multinomialAllOccupiedProb K q T := by
  have hq1_le : q ≤ 1 := by
    have hK1 : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
    nlinarith
  rcases eq_or_lt_of_le hq1_le with rfl | hq1
  · have hK0 : K = 0 := by
      have : ((K + 1 : ℕ) : ℝ) ≤ 1 := by simpa using hqK
      have : K + 1 ≤ 1 := by exact_mod_cast this
      omega
    subst hK0
    simp only [zero_add, multinomialAllOccupiedProb_one, sub_self,
      multinomialAllOccupiedProb_zero_left]
    cases T <;> norm_num
  · have hres := rescaled_simplex_bounds (K := K + 1) (Nat.succ_pos K) hq0 hq1 hqK
    have hnonneg : 0 ≤ multinomialAllOccupiedProb K (q / (1 - q)) T := by
      simpa using multinomialAllOccupiedProb_nonneg hres.1 hres.2
    have hdiff := multinomialAllOccupiedProb_succ_sub K T hq1.ne
    have hprod : 0 ≤ (1 - q) ^ T * multinomialAllOccupiedProb K (q / (1 - q)) T :=
      mul_nonneg (pow_nonneg (sub_nonneg.mpr hq1.le) T) hnonneg
    linarith

/-- Antitonicity of `multinomialAllOccupiedProb K q T` in the bin count `K` on the simplex
domain `0 ≤ q` and `K₂ * q ≤ 1`. -/
theorem multinomialAllOccupiedProb_antitone_bins {K₁ K₂ T : ℕ} {q : ℝ} (hK : K₁ ≤ K₂)
    (hq0 : 0 ≤ q) (hqK : (K₂ : ℝ) * q ≤ 1) :
    multinomialAllOccupiedProb K₂ q T ≤ multinomialAllOccupiedProb K₁ q T := by
  induction K₂, hK using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have hk_le : ((k : ℕ) : ℝ) * q ≤ 1 := by
      calc
        ((k : ℕ) : ℝ) * q ≤ ((k + 1 : ℕ) : ℝ) * q := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hq0
        _ ≤ 1 := hqK
    exact (multinomialAllOccupiedProb_succ_le hq0 hqK).trans (ih hk_le)

/-- Adjacent-bin comparison: for `1 ≤ K`, `0 ≤ q < 1`, and `K * q ≤ 1`,
`multinomialAllOccupiedProb K q T ≤ multinomialAllOccupiedProb (K - 1) (q / (1 - q)) T`. -/
theorem multinomialAllOccupiedProb_le_adj {K T : ℕ} {q : ℝ} (hK : 1 ≤ K) (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hqK : (K : ℝ) * q ≤ 1) :
    multinomialAllOccupiedProb K q T ≤ multinomialAllOccupiedProb (K - 1) (q / (1 - q)) T := by
  have ⟨hqs0, hqsK⟩ := rescaled_simplex_bounds hK hq0 hq1 hqK
  have hnonneg : 0 ≤ multinomialAllOccupiedProb (K - 1) (q / (1 - q)) T :=
    multinomialAllOccupiedProb_nonneg hqs0 hqsK
  rw [multinomialAllOccupiedProb_eq_sum_binomial hK hq1.ne]
  have hterm_le : ∀ m ∈ Finset.Icc 1 T,
      (T.choose m : ℝ) * q ^ m * (1 - q) ^ (T - m) *
          multinomialAllOccupiedProb (K - 1) (q / (1 - q)) (T - m) ≤
        (T.choose m : ℝ) * q ^ m * (1 - q) ^ (T - m) *
          multinomialAllOccupiedProb (K - 1) (q / (1 - q)) T := by
    intro m _
    have hm_le : T - m ≤ T := Nat.sub_le T m
    have hc_nonneg : 0 ≤ (T.choose m : ℝ) * q ^ m * (1 - q) ^ (T - m) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 m))
        (pow_nonneg (sub_nonneg.mpr hq1.le) (T - m))
    exact mul_le_mul_of_nonneg_left
      (multinomialAllOccupiedProb_mono_right hm_le hqs0 hqsK) hc_nonneg
  have hsum_le : ∑ m ∈ Finset.Icc 1 T,
      (T.choose m : ℝ) * q ^ m * (1 - q) ^ (T - m) *
          multinomialAllOccupiedProb (K - 1) (q / (1 - q)) (T - m) ≤
        (∑ m ∈ Finset.Icc 1 T, (T.choose m : ℝ) * q ^ m * (1 - q) ^ (T - m)) *
          multinomialAllOccupiedProb (K - 1) (q / (1 - q)) T := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hterm_le
  have hbin_sum : ∑ m ∈ Finset.Icc 1 T, (T.choose m : ℝ) * q ^ m * (1 - q) ^ (T - m) ≤ 1 := by
    have hbin : ∑ m ∈ Finset.range (T + 1), (T.choose m : ℝ) * q ^ m * (1 - q) ^ (T - m) = 1 := by
      have h := add_pow q (1 - q) T
      rw [add_sub_cancel, one_pow] at h
      trans ∑ m ∈ Finset.range (T + 1), q ^ m * (1 - q) ^ (T - m) * (T.choose m : ℝ)
      · exact Finset.sum_congr rfl fun m _ ↦ by ring
      · exact h.symm
    refine (Finset.sum_le_sum_of_subset_of_nonneg (f := fun m ↦
        (T.choose m : ℝ) * q ^ m * (1 - q) ^ (T - m)) ?_ ?_).trans_eq hbin
    · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
    · intro m _ _
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 m))
        (pow_nonneg (sub_nonneg.mpr hq1.le) (T - m))
  exact hsum_le.trans (mul_le_of_le_one_left hnonneg hbin_sum)

/-- Multiplicative trial-step growth inequality: on the simplex domain `0 ≤ q ≤ 1` and `K * q ≤ 1`,
`multinomialAllOccupiedProb K q T * (1 + K * q * (1 - q) ^ T) ≤
multinomialAllOccupiedProb K q (T + 1)`. -/
theorem multinomialAllOccupiedProb_mul_le_succ {K T : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hqK : (K : ℝ) * q ≤ 1) :
    multinomialAllOccupiedProb K q T * (1 + (K : ℝ) * q * (1 - q) ^ T) ≤
      multinomialAllOccupiedProb K q (T + 1) := by
  by_cases hK : K = 0
  · subst hK; simp
  · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK
    rcases eq_or_lt_of_le hq1 with rfl | hq_lt1
    · have hKe1 : K = 1 := by
        have : (K : ℝ) ≤ 1 := by simpa using hqK
        exact_mod_cast le_antisymm (by exact_mod_cast this) hK1
      subst hKe1
      simp only [multinomialAllOccupiedProb_one, sub_self, Nat.cast_one, one_mul]
      cases T <;> norm_num
    · have hdiff := multinomialAllOccupiedProb_add_one_sub (T := T) hK1 hq_lt1.ne
      have hadj := multinomialAllOccupiedProb_le_adj (T := T) hK1 hq0 hq_lt1 hqK
      have hc : 0 ≤ (K : ℝ) * q * (1 - q) ^ T :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg K) hq0) (pow_nonneg (sub_nonneg.mpr hq1) T)
      have hmul := mul_le_mul_of_nonneg_left hadj hc
      linarith

/-- Sharp integral-free exponential upper bound on `multinomialAllOccupiedProb K q T` for
`0 ≤ q ≤ 1` and `K * q ≤ 1`. -/
theorem multinomialAllOccupiedProb_le_exp_div {K T : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hqK : (K : ℝ) * q ≤ 1) :
    multinomialAllOccupiedProb K q T ≤
      Real.exp (-((K : ℝ) * (1 - q) ^ T / (1 + (K : ℝ) * q * (1 - q) ^ T))) := by
  by_cases hK : K = 0
  · subst hK; simp
  · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK
    rcases eq_or_lt_of_le hq0 with rfl | hq_pos
    · rw [multinomialAllOccupiedProb_zero_prob hK]
      exact (Real.exp_pos _).le
    · rcases eq_or_lt_of_le hq1 with rfl | hq_lt1
      · have hKe1 : K = 1 := by
          have : (K : ℝ) ≤ 1 := by simpa using hqK
          exact_mod_cast le_antisymm (by exact_mod_cast this) hK1
        subst hKe1
        cases T with
        | zero =>
          simp only [multinomialAllOccupiedProb_zero_right, one_ne_zero, ↓reduceIte]
          exact (Real.exp_pos _).le
        | succ T =>
          simp [multinomialAllOccupiedProb_one]
      · let D : ℝ := 1 + (K : ℝ) * q * (1 - q) ^ T
        have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
        -- Step 1: one-step exponential comparison `P(ℓ) ≤ P(ℓ + 1) * exp(-K q (1 - q)^ℓ / D)`.
        have hstep_inv : ∀ ℓ : ℕ, T ≤ ℓ →
            multinomialAllOccupiedProb K q ℓ ≤
              multinomialAllOccupiedProb K q (ℓ + 1) *
                Real.exp (-((K : ℝ) * q * (1 - q) ^ ℓ / D)) := by
          intro ℓ hℓ
          let x : ℝ := (K : ℝ) * q * (1 - q) ^ ℓ
          have hx0 : 0 ≤ x :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg K) hq0) (pow_nonneg h1q_pos.le ℓ)
          have h1x_pos : 0 < 1 + x := by linarith
          have hlog : Real.log ((1 + x)⁻¹) ≤ (1 + x)⁻¹ - 1 :=
            Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
          have hsub : (1 + x)⁻¹ - 1 = -(x / (1 + x)) := by
            field_simp [h1x_pos.ne']
            ring
          have hexp1 : (1 + x)⁻¹ ≤ Real.exp (-(x / (1 + x))) := by
            rw [← Real.exp_log (inv_pos.mpr h1x_pos)]
            exact Real.exp_le_exp.mpr (hsub ▸ hlog)
          have h1x_le_D : 1 + x ≤ D := by
            have hpow_le : (1 - q) ^ ℓ ≤ (1 - q) ^ T :=
              pow_le_pow_of_le_one h1q_pos.le (by linarith) hℓ
            have : x ≤ (K : ℝ) * q * (1 - q) ^ T :=
              mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (Nat.cast_nonneg K) hq0)
            linarith
          have hexp2 : Real.exp (-(x / (1 + x))) ≤ Real.exp (-(x / D)) := by
            apply Real.exp_le_exp.mpr
            rw [neg_le_neg_iff]
            exact div_le_div_of_nonneg_left hx0 h1x_pos h1x_le_D
          have hinv_le : (1 + x)⁻¹ ≤ Real.exp (-(x / D)) := hexp1.trans hexp2
          have hmul := multinomialAllOccupiedProb_mul_le_succ (K := K) (T := ℓ) hq0 hq1 hqK
          have hle1 : multinomialAllOccupiedProb K q ℓ ≤
              multinomialAllOccupiedProb K q (ℓ + 1) * (1 + x)⁻¹ :=
            (le_mul_inv_iff₀ h1x_pos).mpr hmul
          have hnonneg_succ : 0 ≤ multinomialAllOccupiedProb K q (ℓ + 1) :=
            multinomialAllOccupiedProb_nonneg hq0 hqK
          exact hle1.trans (mul_le_mul_of_nonneg_left hinv_le hnonneg_succ)
        -- Step 2: iterate `n` trial steps forward from `T` to `T + n`.
        have hiter : ∀ n : ℕ,
            multinomialAllOccupiedProb K q T ≤
              multinomialAllOccupiedProb K q (T + n) *
                Real.exp (-(∑ j ∈ Finset.range n, (K : ℝ) * q * (1 - q) ^ (T + j)) / D) := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            have h1 := hstep_inv (T + n) (Nat.le_add_right T n)
            have hexp_pos : 0 ≤
                Real.exp (-(∑ j ∈ Finset.range n, (K : ℝ) * q * (1 - q) ^ (T + j)) / D) :=
              (Real.exp_pos _).le
            have h2 := mul_le_mul_of_nonneg_right h1 hexp_pos
            have hmerge : multinomialAllOccupiedProb K q (T + n + 1) *
                  Real.exp (-((K : ℝ) * q * (1 - q) ^ (T + n) / D)) *
                  Real.exp (-(∑ j ∈ Finset.range n, (K : ℝ) * q * (1 - q) ^ (T + j)) / D) =
                multinomialAllOccupiedProb K q (T + (n + 1)) *
                  Real.exp (-(∑ j ∈ Finset.range (n + 1),
                    (K : ℝ) * q * (1 - q) ^ (T + j)) / D) := by
              rw [mul_assoc, ← Real.exp_add, Finset.sum_range_succ, Nat.add_assoc]
              congr 2
              ring
            exact ih.trans (h2.trans_eq hmerge)
        -- Step 3: bound `P(T + n) ≤ 1` and collapse the finite geometric sum.
        have hbound : ∀ n : ℕ,
            multinomialAllOccupiedProb K q T ≤
              Real.exp (-((K : ℝ) * (1 - q) ^ T * (1 - (1 - q) ^ n) / D)) := by
          intro n
          have hP_le : multinomialAllOccupiedProb K q (T + n) ≤ 1 :=
            multinomialAllOccupiedProb_le_one hq0 hqK
          have hgeom : (∑ j ∈ Finset.range n, (K : ℝ) * q * (1 - q) ^ (T + j)) =
              (K : ℝ) * (1 - q) ^ T * (1 - (1 - q) ^ n) := by
            have hsum_eq : (∑ j ∈ Finset.range n, (K : ℝ) * q * (1 - q) ^ (T + j)) =
                (K : ℝ) * q * (1 - q) ^ T * ∑ j ∈ Finset.range n, (1 - q) ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [pow_add]
              ring
            have hne1 : 1 - q ≠ 1 := by linarith
            rw [hsum_eq, geom_sum_eq hne1 n]
            field_simp [hq_pos.ne']
            ring
          have h1 := (hiter n).trans (mul_le_of_le_one_left (Real.exp_pos _).le hP_le)
          rw [hgeom] at h1
          simpa [neg_div] using h1
        -- Step 4: pass to the limit `n → ∞` using `(1 - q)^n → 0`.
        have hlim : Tendsto
            (fun n : ℕ ↦ Real.exp (-((K : ℝ) * (1 - q) ^ T * (1 - (1 - q) ^ n) / D)))
            atTop (nhds (Real.exp (-((K : ℝ) * (1 - q) ^ T / D)))) := by
          have hpow_lim : Tendsto (fun n : ℕ ↦ (1 - q) ^ n) atTop (nhds 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one h1q_pos.le (by linarith)
          have hinner : Tendsto (fun n : ℕ ↦
              -((K : ℝ) * (1 - q) ^ T * (1 - (1 - q) ^ n) / D)) atTop
              (nhds (-((K : ℝ) * (1 - q) ^ T / D))) := by
            simpa using (((tendsto_const_nhds (x := (1 : ℝ)).sub hpow_lim).const_mul
              ((K : ℝ) * (1 - q) ^ T)).div_const D).neg
          exact Real.continuous_exp.continuousAt.tendsto.comp hinner
        exact ge_of_tendsto hlim (Eventually.of_forall hbound)

/-- Exponential upper bound on `multinomialAllOccupiedProb K q T` with numerator exponent `T + 1`
for `0 ≤ q ≤ 1` and `K * q ≤ 1`. -/
theorem multinomialAllOccupiedProb_le_exp {K T : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hqK : (K : ℝ) * q ≤ 1) :
    multinomialAllOccupiedProb K q T ≤
      Real.exp (-((K : ℝ) * (1 - q) ^ (T + 1) / (1 + (K : ℝ) * q * (1 - q) ^ T))) := by
  refine (multinomialAllOccupiedProb_le_exp_div hq0 hq1 hqK).trans (Real.exp_le_exp.mpr ?_)
  rw [neg_le_neg_iff]
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hD : 0 < 1 + (K : ℝ) * q * (1 - q) ^ T := by
    have : 0 ≤ (K : ℝ) * q * (1 - q) ^ T :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg K) hq0) (pow_nonneg h1q T)
    linarith
  refine div_le_div_of_nonneg_right ?_ hD.le
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg K)
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg h1q T) (sub_le_self 1 hq0)

/-! ### Benchmark evaluation and sharpness counterexamples -/

/-- Benchmark evaluation at `K = 2`, `q = 1 / 3`, and `T = 3`: the inclusion--exclusion formula
and the multinomial measure probability both equal `4 / 9`, satisfying the sharp exponential
upper bound `4 / 9 ≤ exp (-48 / 97)`. -/
theorem multinomialAllOccupiedProb_benchmark_witness :
    multinomialAllOccupiedProb 2 (1 / 3 : ℝ) 3 = 4 / 9 ∧
      (multinomialMeasure 3
        (multinomialOccupancySimplex 2 (1 / 3) (by norm_num) (by norm_num))).real
          {k | ∀ i : Fin 2, 1 ≤ k (some i)} = 4 / 9 ∧
      multinomialAllOccupiedProb 2 (1 / 3 : ℝ) 3 ≤ Real.exp (-(48 / 97 : ℝ)) := by
  have hval : multinomialAllOccupiedProb 2 (1 / 3 : ℝ) 3 = 4 / 9 := by
    rw [multinomialAllOccupiedProb_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num
  have hmeas : (multinomialMeasure 3
      (multinomialOccupancySimplex 2 (1 / 3) (by norm_num) (by norm_num))).real
        {k | ∀ i : Fin 2, 1 ≤ k (some i)} = 4 / 9 := by
    rw [multinomialMeasure_real_forall_pos_eq, hval]
  have hexp : multinomialAllOccupiedProb 2 (1 / 3 : ℝ) 3 ≤ Real.exp (-(48 / 97 : ℝ)) := by
    have hbound := multinomialAllOccupiedProb_le_exp_div (K := 2) (T := 3) (q := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num)
    convert hbound using 2
    norm_num
  exact ⟨hval, hmeas, hexp⟩

/-- Sharpness of `((K + 1 : ℕ) : ℝ) * q ≤ 1` in `multinomialAllOccupiedProb_succ_le`: at
`K = 1`, `q = 3 / 4`, and `T = 2`, bin-count antitonicity fails (`9 / 8 > 15 / 16`). -/
theorem exists_not_multinomialAllOccupiedProb_succ_le :
    ∃ K : ℕ, ∃ q : ℝ, ∃ T : ℕ, 0 ≤ q ∧ q ≤ 1 ∧
      ¬ multinomialAllOccupiedProb (K + 1) q T ≤ multinomialAllOccupiedProb K q T := by
  refine ⟨1, 3 / 4, 2, by norm_num, by norm_num, ?_⟩
  simp only [multinomialAllOccupiedProb_def, Finset.sum_range_succ]
  norm_num

/-- Sharpness of `(K : ℝ) * q ≤ 1` in `multinomialAllOccupiedProb_mul_le_succ`: at `K = 3`,
`q = 1 / 2`, and `T = 3`, the multiplicative trial-step inequality fails (`57 / 64 > 3 / 4`). -/
theorem exists_not_multinomialAllOccupiedProb_mul_le_succ :
    ∃ K : ℕ, ∃ q : ℝ, ∃ T : ℕ, 0 ≤ q ∧ q ≤ 1 ∧
      ¬ multinomialAllOccupiedProb K q T * (1 + (K : ℝ) * q * (1 - q) ^ T) ≤
        multinomialAllOccupiedProb K q (T + 1) := by
  refine ⟨3, 1 / 2, 3, by norm_num, by norm_num, ?_⟩
  simp only [multinomialAllOccupiedProb_def, Finset.sum_range_succ]
  norm_num

/-- Sharpness of `(K : ℝ) * q ≤ 1` in `multinomialAllOccupiedProb_le_exp`: at `K = 2`, `q = 3 / 4`,
and `T = 2`, `multinomialAllOccupiedProb 2 (3 / 4) 2 = 9 / 8 > 1` exceeds the exponential bound. -/
theorem exists_not_multinomialAllOccupiedProb_le_exp :
    ∃ K : ℕ, ∃ q : ℝ, ∃ T : ℕ, 0 < q ∧ q < 1 ∧
      ¬ multinomialAllOccupiedProb K q T ≤
        Real.exp (-((K : ℝ) * (1 - q) ^ (T + 1) / (1 + (K : ℝ) * q * (1 - q) ^ T))) := by
  refine ⟨2, 3 / 4, 2, by norm_num, by norm_num, ?_⟩
  have hval : multinomialAllOccupiedProb 2 (3 / 4 : ℝ) 2 = 9 / 8 := by
    simp only [multinomialAllOccupiedProb_def, Finset.sum_range_succ]
    norm_num
  have hexp : Real.exp
      (-((2 : ℝ) * (1 - (3 / 4 : ℝ)) ^ (2 + 1) /
        (1 + (2 : ℝ) * (3 / 4 : ℝ) * (1 - (3 / 4 : ℝ)) ^ 2))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by norm_num)
  linarith

/-- Second sharpness witness on `unitInterval` for `multinomialAllOccupiedProb_le_exp_div`: at
`K = 4`, `q = 1 / 2`, and `T = 4`, `multinomialAllOccupiedProb 4 (1 / 2) 4 = 3 / 2 > 1` exceeds
the exponential bound. -/
theorem exists_not_multinomialAllOccupiedProb_le_exp_div :
    ∃ K : ℕ, ∃ q : unitInterval, ∃ T : ℕ, (0 : ℝ) < q ∧ (q : ℝ) < 1 ∧
      ¬ multinomialAllOccupiedProb K (q : ℝ) T ≤
        Real.exp (-((K : ℝ) * (1 - (q : ℝ)) ^ T /
          (1 + (K : ℝ) * (q : ℝ) * (1 - (q : ℝ)) ^ T))) := by
  refine ⟨4, ⟨1 / 2, by norm_num, by norm_num⟩, 4, by norm_num, by norm_num, ?_⟩
  have hval : multinomialAllOccupiedProb 4 (1 / 2 : ℝ) 4 = 3 / 2 := by
    simp only [multinomialAllOccupiedProb_def, Finset.sum_range_succ]
    norm_num
  have hexp : Real.exp
      (-((4 : ℝ) * (1 - (1 / 2 : ℝ)) ^ 4 /
        (1 + (4 : ℝ) * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) ^ 4))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by norm_num)
  linarith

end ProbabilityTheory
