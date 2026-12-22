module

public import PaperLib.Probability.RandomWalk.ReflectionPrinciple.BinaryTrajectory
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Basic

import TauCeti.Probability.MarkovChain.RandomWalk

/-!
# Path-Law Bridge, Joint Reflection Principle, and Running-Maximum Laws

This module connects the finite-horizon binary trajectory model `binaryWalkPos` to the canonical
Markov-chain path law `markovChainLaw (Measure.dirac x) (integerWalk p)` via product Bernoulli
measures on `Fin n → Bool`, and then applies the pathwise reflection bijection
`reflectMaxEndpointEquiv` in the symmetric regime `(p : ℝ) = 1 / 2` to derive the joint reflection
principle and the Bachelier–Lévy running-maximum and hitting-time identities.

## Main declarations

- `TauCeti.Probability.hasLaw_partialSums_binaryStep`,
  `TauCeti.Probability.markovChainLaw_integerWalk_map_prefix`,
  `TauCeti.Probability.pi_bernoulliMeasure_singleton`,
  `TauCeti.Probability.markovChainLaw_integerWalk_prefix_preimage`,
  `TauCeti.Probability.markovChainLaw_integerWalk_prefix_event`: path-law bridge between product
  `bernoulliMeasure true false p` laws and `markovChainLaw (Measure.dirac x) (integerWalk p)`.
- `TauCeti.Probability.integerWalk_markovChainLaw_max_ge_inter_eq`,
  `TauCeti.Probability.integerWalk_markovChainLaw_real_max_ge_inter_eq`,
  `TauCeti.Probability.integerWalk_markovChainLaw_exists_ge`,
  `TauCeti.Probability.integerWalk_markovChainLaw_real_exists_ge`,
  `TauCeti.Probability.integerWalk_markovChainLaw_hittingAfter_le_eq_exists_ge`,
  `TauCeti.Probability.integerWalk_markovChainLaw_hittingAfter_le`,
  `TauCeti.Probability.integerWalk_markovChainLaw_real_hittingAfter_le`: joint reflection principle
  and Bachelier–Lévy discrete running-maximum and hitting-time identities for `(p : ℝ) = 1 / 2`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

/-! ### Path-law bridge between product Bernoulli words and `integerWalk` -/

section PathLawBridge

private lemma additiveWalk_map_binaryStep_bernoulliMeasure (p : unitInterval) :
    ((bernoulliMeasure true false p).map binaryStep).additiveWalk = integerWalk p := by
  ext x s hs
  rw [Measure.additiveWalk_apply' _ x hs, integerWalk_apply, map_bernoulliMeasure,
    ← Measure.map_apply (by fun_prop) hs, map_bernoulliMeasure, binaryStep_true, binaryStep_false,
    ← sub_eq_add_neg]

/-- Partial sums of independent `Bool`-valued Bernoulli increments mapped through `binaryStep`
have the canonical path law `markovChainLaw (Measure.dirac x) (integerWalk p)`. -/
theorem hasLaw_partialSums_binaryStep (p : unitInterval) (x : ℤ) :
    HasLaw (fun (ξ : ℕ → Bool) (k : ℕ) ↦ x + ∑ j ∈ Finset.range k, binaryStep (ξ j))
      (markovChainLaw (Measure.dirac x) (integerWalk p))
      (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p) := by
  have hmeas (j : ℕ) : Measurable (fun ξ : ℕ → Bool ↦ binaryStep (ξ j)) :=
    (Measurable.of_discrete : Measurable binaryStep).comp (measurable_pi_apply j)
  have hind : iIndepFun (fun (j : ℕ) (ξ : ℕ → Bool) ↦ binaryStep (ξ j))
      (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p) :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ bernoulliMeasure true false p)
      (X := fun _ ↦ binaryStep) (fun _ ↦ Measurable.of_discrete)
  have hlaw (j : ℕ) : HasLaw (fun ξ : ℕ → Bool ↦ binaryStep (ξ j))
      ((bernoulliMeasure true false p).map binaryStep)
      (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p) :=
    ⟨(hmeas j).aemeasurable, by
      change (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p).map
        (binaryStep ∘ fun ξ ↦ ξ j) = _
      rw [← Measure.map_map (Measurable.of_discrete : Measurable binaryStep)
        (measurable_pi_apply j), Measure.infinitePi_map_eval]⟩
  simpa only [additiveWalk_map_binaryStep_bernoulliMeasure p] using
    hasLaw_markovChainLaw_partialSums hind hlaw x

/-- The prefix `(ω 0, …, ω n)` under `markovChainLaw (Measure.dirac x) (integerWalk p)` has the
pushforward law of `(binaryWalkPos x ε 0, …, binaryWalkPos x ε n)` under the product Bernoulli
measure on `Fin n → Bool`. -/
theorem markovChainLaw_integerWalk_map_prefix (p : unitInterval) (x : ℤ) (n : ℕ) :
    (markovChainLaw (Measure.dirac x) (integerWalk p)).map (fun ω (i : Fin (n + 1)) ↦ ω i.val) =
      (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).map
        (fun ε (i : Fin (n + 1)) ↦ binaryWalkPos x ε i.val) := by
  have hproj : Measurable (fun (ω : ℕ → ℤ) (i : Fin (n + 1)) ↦ ω i.val) := by fun_prop
  have hpsMeas : Measurable (fun (ξ : ℕ → Bool) (k : ℕ) ↦
      x + ∑ j ∈ Finset.range k, binaryStep (ξ j)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_const.add
      (Finset.measurable_sum _ fun j _ ↦
        (Measurable.of_discrete : Measurable binaryStep).comp (measurable_pi_apply j))
  rw [← (hasLaw_partialSums_binaryStep p x).map_eq, Measure.map_map hproj hpsMeas]
  have hpi : (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p).map
      (fun (ξ : ℕ → Bool) (j : Fin n) ↦ ξ j.val) =
      Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p := by
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  rw [← hpi, Measure.map_map Measurable.of_discrete (by fun_prop)]
  congr 1
  ext ξ i
  simp only [Function.comp_apply, binaryWalkPos_def]
  congr 1
  have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
  refine sum_bij (fun j hj ↦ ⟨j, lt_of_lt_of_le (mem_range.mp hj) hi⟩)
    (fun j hj ↦ by simp [mem_range.mp hj])
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun j hj ↦ ⟨j.val, mem_range.mpr (mem_filter.mp hj).2, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Singleton probability of a binary step word `ε : Fin n → Bool` under the product Bernoulli
measure with parameter `p`. -/
theorem pi_bernoulliMeasure_singleton {n : ℕ} (p : unitInterval) (ε : Fin n → Bool) :
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p) {ε} =
      ENNReal.ofReal ((p : ℝ) ^ #{j : Fin n | ε j = true} *
        (1 - (p : ℝ)) ^ (n - #{j : Fin n | ε j = true})) := by
  rw [Measure.pi_singleton,
    ← prod_filter_mul_prod_filter_not univ (fun j : Fin n ↦ ε j = true)]
  have htrue : ∏ j : Fin n with ε j = true, bernoulliMeasure true false p {ε j} =
      (ENNReal.ofReal (p : ℝ)) ^ #{j : Fin n | ε j = true} := by
    rw [← prod_const]
    refine prod_congr rfl fun j hj ↦ ?_
    rw [(mem_filter.mp hj).2, bernoulliMeasure_apply_of_mem_of_notMem p
      (measurableSet_singleton _) rfl (by simp)]
    exact ENNReal.ofReal_coe_nnreal.symm
  have hfalse : ∏ j : Fin n with ε j ≠ true, bernoulliMeasure true false p {ε j} =
      (ENNReal.ofReal (1 - (p : ℝ))) ^ #{j : Fin n | ε j ≠ true} := by
    rw [← prod_const]
    refine prod_congr rfl fun j hj ↦ ?_
    rw [Bool.eq_false_iff.mpr (mem_filter.mp hj).2, bernoulliMeasure_apply_of_notMem_of_mem p
      (measurableSet_singleton _) (by simp) rfl, ← unitInterval.coe_symm_eq p,
      ← unitInterval.coe_toNNReal (unitInterval.symm p), ENNReal.ofReal_coe_nnreal]
  have hcard : #{j : Fin n | ε j ≠ true} = n - #{j : Fin n | ε j = true} := by
    have hc : #{j : Fin n | ε j = true} + #{j : Fin n | ε j ≠ true} = n := by
      simpa using card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (p := fun j : Fin n ↦ ε j = true)
    omega
  rw [htrue, hfalse, hcard, ← ENNReal.ofReal_pow p.property.1,
    ← ENNReal.ofReal_pow (sub_nonneg.mpr p.property.2),
    ← ENNReal.ofReal_mul (pow_nonneg p.property.1 _)]

/-- Any event on `(ω 0, …, ω n)` under `markovChainLaw (Measure.dirac x) (integerWalk p)` reduces
to a weighted sum over `ε : Fin n → Bool`. -/
theorem markovChainLaw_integerWalk_prefix_preimage (p : unitInterval) (x : ℤ) (n : ℕ)
    (A : Set (Fin (n + 1) → ℤ)) :
    markovChainLaw (Measure.dirac x) (integerWalk p)
        ((fun ω (i : Fin (n + 1)) ↦ ω i.val) ⁻¹' A) =
      ∑ ε : Fin n → Bool,
        A.indicator (fun _ ↦ ENNReal.ofReal ((p : ℝ) ^ #{j : Fin n | ε j = true} *
          (1 - (p : ℝ)) ^ (n - #{j : Fin n | ε j = true})))
          (fun i : Fin (n + 1) ↦ binaryWalkPos x ε i.val) := by
  classical
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hproj : Measurable (fun (ω : ℕ → ℤ) (i : Fin (n + 1)) ↦ ω i.val) := by fun_prop
  rw [← Measure.map_apply hproj hA, markovChainLaw_integerWalk_map_prefix,
    Measure.map_apply Measurable.of_discrete hA]
  set S : Finset (Fin n → Bool) :=
    {ε : Fin n → Bool | (fun i : Fin (n + 1) ↦ binaryWalkPos x ε i.val) ∈ A}
  have hpre : (fun (ε : Fin n → Bool) (i : Fin (n + 1)) ↦ binaryWalkPos x ε i.val) ⁻¹' A =
      (S : Set (Fin n → Bool)) := by ext ε; simp [S]
  rw [hpre, ← sum_measure_singleton]
  have hsum : ∑ ε ∈ S, (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p) {ε} =
      ∑ ε ∈ S, ENNReal.ofReal ((p : ℝ) ^ #{j : Fin n | ε j = true} *
        (1 - (p : ℝ)) ^ (n - #{j : Fin n | ε j = true})) :=
    sum_congr rfl fun ε _ ↦ pi_bernoulliMeasure_singleton p ε
  rw [hsum, sum_filter]
  refine sum_congr rfl fun ε _ ↦ ?_
  by_cases hε : (fun i : Fin (n + 1) ↦ binaryWalkPos x ε i.val) ∈ A <;> simp [hε]

/-- Decidable-predicate form of `markovChainLaw_integerWalk_prefix_preimage`, expressing any
prefix-determined event directly as a filtered `Finset` sum over `Fin n → Bool`. -/
theorem markovChainLaw_integerWalk_prefix_event (p : unitInterval) (x : ℤ) (n : ℕ)
    (Q : (Fin (n + 1) → ℤ) → Prop) [DecidablePred Q] :
    markovChainLaw (Measure.dirac x) (integerWalk p)
        {ω | Q (fun i : Fin (n + 1) ↦ ω i.val)} =
      ∑ ε : Fin n → Bool with Q (fun i : Fin (n + 1) ↦ binaryWalkPos x ε i.val),
        ENNReal.ofReal ((p : ℝ) ^ #{j : Fin n | ε j = true} *
          (1 - (p : ℝ)) ^ (n - #{j : Fin n | ε j = true})) := by
  change markovChainLaw (Measure.dirac x) (integerWalk p)
      ((fun ω (i : Fin (n + 1)) ↦ ω i.val) ⁻¹' {w | Q w}) = _
  rw [markovChainLaw_integerWalk_prefix_preimage, sum_filter]
  refine sum_congr rfl fun ε _ ↦ ?_
  by_cases hQ : Q (fun i : Fin (n + 1) ↦ binaryWalkPos x ε i.val) <;> simp [hQ]

end PathLawBridge

/-! ### Joint reflection principle and Bachelier–Lévy running-maximum law -/

section ReflectionMaximum

private lemma pi_bernoulliMeasure_singleton_of_half {n : ℕ} {p : unitInterval}
    (hp : (p : ℝ) = 1 / 2) (ε : Fin n → Bool) :
    (p : ℝ) ^ #{j : Fin n | ε j = true} * (1 - (p : ℝ)) ^ (n - #{j : Fin n | ε j = true}) =
      (1 / 2 : ℝ) ^ n := by
  have hle : #{j : Fin n | ε j = true} ≤ n := by
    simpa using card_filter_le (univ : Finset (Fin n)) (fun j : Fin n ↦ ε j = true)
  rw [hp, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_of_le hle]

/-- **Joint Reflection Principle** (`ℝ≥0∞` form): for the symmetric integer walk (`(p : ℝ) = 1 / 2`)
started at `x ≤ a` and any terminal level `y ≤ a`, the probability of reaching `≥ a` on `{0, …, n}`
and ending at `y` equals the probability of ending at `2 * a - y`. -/
theorem integerWalk_markovChainLaw_max_ge_inter_eq {p : unitInterval} (hp : (p : ℝ) = 1 / 2)
    {x a y : ℤ} (hxa : x ≤ a) (hya : y ≤ a) (n : ℕ) :
    markovChainLaw (Measure.dirac x) (integerWalk p)
        ({ω | ∃ k ≤ n, a ≤ ω k} ∩ {ω | ω n = y}) =
      markovChainLaw (Measure.dirac x) (integerWalk p) {ω | ω n = 2 * a - y} := by
  classical
  have hset1 : ({ω : ℕ → ℤ | ∃ k ≤ n, a ≤ ω k} ∩ {ω | ω n = y}) =
      {ω | (∃ i : Fin (n + 1), a ≤ ω i.val) ∧ ω (Fin.last n).val = y} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.val_last]
    exact and_congr ⟨fun ⟨k, hkn, hak⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hkn⟩, hak⟩,
      fun ⟨i, hai⟩ ↦ ⟨i.val, Nat.lt_succ_iff.mp i.isLt, hai⟩⟩ Iff.rfl
  have hset2 : ({ω : ℕ → ℤ | ω n = 2 * a - y}) = {ω | ω (Fin.last n).val = 2 * a - y} := rfl
  rw [hset1, hset2,
    markovChainLaw_integerWalk_prefix_event p x n
      (fun w ↦ (∃ i : Fin (n + 1), a ≤ w i) ∧ w (Fin.last n) = y),
    markovChainLaw_integerWalk_prefix_event p x n (fun w ↦ w (Fin.last n) = 2 * a - y)]
  have hw1 : ∑ ε : Fin n → Bool with
        (∃ i : Fin (n + 1), a ≤ binaryWalkPos x ε i.val) ∧ binaryWalkPos x ε (Fin.last n).val = y,
        ENNReal.ofReal ((p : ℝ) ^ #{j : Fin n | ε j = true} *
          (1 - (p : ℝ)) ^ (n - #{j : Fin n | ε j = true})) =
      #{ε : Fin n → Bool |
        (∃ k ≤ n, a ≤ binaryWalkPos x ε k) ∧ binaryWalkPos x ε n = y} •
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    rw [← sum_const]
    refine sum_congr ?_ fun ε _ ↦ by rw [pi_bernoulliMeasure_singleton_of_half hp ε]
    ext ε
    simp only [mem_filter, mem_univ, true_and, Fin.val_last]
    exact and_congr ⟨fun ⟨i, hai⟩ ↦ ⟨i.val, Nat.lt_succ_iff.mp i.isLt, hai⟩,
      fun ⟨k, hkn, hak⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hkn⟩, hak⟩⟩ Iff.rfl
  have hw2 : ∑ ε : Fin n → Bool with binaryWalkPos x ε (Fin.last n).val = 2 * a - y,
        ENNReal.ofReal ((p : ℝ) ^ #{j : Fin n | ε j = true} *
          (1 - (p : ℝ)) ^ (n - #{j : Fin n | ε j = true})) =
      #{ε : Fin n → Bool | binaryWalkPos x ε n = 2 * a - y} •
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    rw [← sum_const]
    exact sum_congr rfl fun ε _ ↦ by rw [pi_bernoulliMeasure_singleton_of_half hp ε]
  rw [hw1, hw2]
  congr 1
  simpa only [Fintype.card_subtype] using
    Fintype.card_congr (reflectMaxEndpointEquiv (n := n) hxa hya)

/-- **Joint Reflection Principle** (`Measure.real` form): for `(p : ℝ) = 1 / 2`, `x ≤ a`, and
`y ≤ a`, `P.real ({∃ k ≤ n, a ≤ ω k} ∩ {ω n = y}) = P.real {ω n = 2 * a - y}`. -/
theorem integerWalk_markovChainLaw_real_max_ge_inter_eq {p : unitInterval} (hp : (p : ℝ) = 1 / 2)
    {x a y : ℤ} (hxa : x ≤ a) (hya : y ≤ a) (n : ℕ) :
    (markovChainLaw (Measure.dirac x) (integerWalk p)).real
        ({ω | ∃ k ≤ n, a ≤ ω k} ∩ {ω | ω n = y}) =
      (markovChainLaw (Measure.dirac x) (integerWalk p)).real {ω | ω n = 2 * a - y} := by
  simp only [measureReal_def, integerWalk_markovChainLaw_max_ge_inter_eq hp hxa hya n]

private lemma measurableSet_exists_le_ge (a : ℤ) (n : ℕ) :
    MeasurableSet {ω : ℕ → ℤ | ∃ k ≤ n, a ≤ ω k} := by
  have heq : {ω : ℕ → ℤ | ∃ k ≤ n, a ≤ ω k} =
      ⋃ i : Fin (n + 1), (fun ω : ℕ → ℤ ↦ ω i.val) ⁻¹' Set.Ici a := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_Ici]
    exact ⟨fun ⟨k, hkn, hak⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hkn⟩, hak⟩,
      fun ⟨i, hai⟩ ↦ ⟨i.val, Nat.lt_succ_iff.mp i.isLt, hai⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦ (measurable_pi_apply i.val) MeasurableSet.of_discrete

/-- **Bachelier–Lévy Running-Maximum Identity** (`ℝ≥0∞` form): for the symmetric integer walk
(`(p : ℝ) = 1 / 2`) started at `x ≤ a`,
`P {∃ k ≤ n, a ≤ ω k} = P {a ≤ ω n} + P {a < ω n}`. -/
theorem integerWalk_markovChainLaw_exists_ge {p : unitInterval} (hp : (p : ℝ) = 1 / 2)
    {x a : ℤ} (hxa : x ≤ a) (n : ℕ) :
    markovChainLaw (Measure.dirac x) (integerWalk p) {ω | ∃ k ≤ n, a ≤ ω k} =
      markovChainLaw (Measure.dirac x) (integerWalk p) {ω | a ≤ ω n} +
        markovChainLaw (Measure.dirac x) (integerWalk p) {ω | a < ω n} := by
  set P := markovChainLaw (Measure.dirac x) (integerWalk p)
  set M : Set (ℕ → ℤ) := {ω | ∃ k ≤ n, a ≤ ω k}
  have hM_meas : MeasurableSet M := measurableSet_exists_le_ge a n
  have hlt_meas : MeasurableSet {ω : ℕ → ℤ | ω n < a} :=
    measurableSet_lt (measurable_pi_apply n) measurable_const
  have hsplit : M = (M ∩ {ω | a ≤ ω n}) ∪ (M ∩ {ω | ω n < a}) := by
    ext ω
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ (le_or_gt a (ω n)).imp (fun h1 ↦ ⟨h, h1⟩) (fun h2 ↦ ⟨h, h2⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint (M ∩ {ω | a ≤ ω n}) (M ∩ {ω | ω n < a}) :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦
      not_lt_of_ge (show a ≤ ω n from h1.2) (show ω n < a from h2.2)
  have hpart1 : M ∩ {ω | a ≤ ω n} = {ω | a ≤ ω n} :=
    Set.inter_eq_right.mpr fun ω hω ↦ ⟨n, le_rfl, hω⟩
  rw [hsplit, measure_union hdisj (hM_meas.inter hlt_meas), hpart1]
  congr 1
  have hlt_iUnion : M ∩ {ω | ω n < a} = ⋃ m : ℕ, M ∩ {ω | ω n = a - 1 - m} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨hM, hlt⟩ ↦ ⟨(a - 1 - ω n).toNat, hM, by omega⟩, fun ⟨m, hM, heq⟩ ↦ ⟨hM, by omega⟩⟩
  have hgt_iUnion : ({ω : ℕ → ℤ | a < ω n}) = ⋃ m : ℕ, {ω | ω n = a + 1 + m} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun hgt ↦ ⟨(ω n - (a + 1)).toNat, by omega⟩, fun ⟨m, heq⟩ ↦ by omega⟩
  have hdisj1 : Pairwise (Function.onFun Disjoint fun m : ℕ ↦ M ∩ {ω : ℕ → ℤ | ω n = a - 1 - m}) :=
    fun i j hij ↦ Set.disjoint_left.mpr fun ω hi hj ↦ hij <| by
      have h1 : ω n = a - 1 - (i : ℤ) := hi.2
      have h2 : ω n = a - 1 - (j : ℤ) := hj.2
      omega
  have hdisj2 : Pairwise (Function.onFun Disjoint fun m : ℕ ↦ ({ω : ℕ → ℤ | ω n = a + 1 + m})) :=
    fun i j hij ↦ Set.disjoint_left.mpr fun ω hi hj ↦ hij <| by
      have h1 : ω n = a + 1 + (i : ℤ) := hi
      have h2 : ω n = a + 1 + (j : ℤ) := hj
      omega
  rw [hlt_iUnion, measure_iUnion hdisj1 (fun m ↦ hM_meas.inter
    (measurableSet_eq_fun (measurable_pi_apply n) measurable_const)),
    hgt_iUnion, measure_iUnion hdisj2 (fun m ↦
      measurableSet_eq_fun (measurable_pi_apply n) measurable_const)]
  refine tsum_congr fun m ↦ ?_
  have hrefl := integerWalk_markovChainLaw_max_ge_inter_eq hp hxa (by omega : a - 1 - (m : ℤ) ≤ a) n
  have htarget : 2 * a - (a - 1 - (m : ℤ)) = a + 1 + (m : ℤ) := by ring
  simpa only [P, M, htarget] using hrefl

/-- **Bachelier–Lévy Running-Maximum Identity** (`Measure.real` form). -/
theorem integerWalk_markovChainLaw_real_exists_ge {p : unitInterval} (hp : (p : ℝ) = 1 / 2)
    {x a : ℤ} (hxa : x ≤ a) (n : ℕ) :
    (markovChainLaw (Measure.dirac x) (integerWalk p)).real {ω | ∃ k ≤ n, a ≤ ω k} =
      (markovChainLaw (Measure.dirac x) (integerWalk p)).real {ω | a ≤ ω n} +
        (markovChainLaw (Measure.dirac x) (integerWalk p)).real {ω | a < ω n} := by
  rw [measureReal_def, integerWalk_markovChainLaw_exists_ge hp hxa n,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def]

/-- For every step parameter `p : unitInterval` and `x ≤ a`, the hitting event
`{Function.hittingAfter ω {a} 0 ≤ n}` and the running-maximum event `{∃ k ≤ n, a ≤ ω k}` have
identical measure under `markovChainLaw (Measure.dirac x) (integerWalk p)`. -/
theorem integerWalk_markovChainLaw_hittingAfter_le_eq_exists_ge (p : unitInterval)
    {x a : ℤ} (hxa : x ≤ a) (n : ℕ) :
    markovChainLaw (Measure.dirac x) (integerWalk p)
        {ω | Function.hittingAfter ω {a} 0 ≤ (n : WithTop ℕ)} =
      markovChainLaw (Measure.dirac x) (integerWalk p) {ω | ∃ k ≤ n, a ≤ ω k} := by
  classical
  have hhit_set : {ω : ℕ → ℤ | Function.hittingAfter ω {a} 0 ≤ (n : WithTop ℕ)} =
      {ω | ∃ i : Fin (n + 1), ω i.val = a} := by
    ext ω
    change Function.hittingAfter ω {a} 0 ≤ (n : WithTop ℕ) ↔ ∃ i : Fin (n + 1), ω i.val = a
    have hiff : Function.hittingAfter ω {a} 0 ≤ (n : WithTop ℕ) ↔ ∃ k ≤ n, ω k = a :=
      Function.hittingAfter_le_iff.trans (by simp [Set.mem_Icc])
    rw [hiff]
    exact ⟨fun ⟨k, hkn, hak⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hkn⟩, hak⟩,
      fun ⟨i, hai⟩ ↦ ⟨i.val, Nat.lt_succ_iff.mp i.isLt, hai⟩⟩
  have hmax_set : {ω : ℕ → ℤ | ∃ k ≤ n, a ≤ ω k} = {ω | ∃ i : Fin (n + 1), a ≤ ω i.val} := by
    ext ω
    exact ⟨fun ⟨k, hkn, hak⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hkn⟩, hak⟩,
      fun ⟨i, hai⟩ ↦ ⟨i.val, Nat.lt_succ_iff.mp i.isLt, hai⟩⟩
  rw [hhit_set, hmax_set,
    markovChainLaw_integerWalk_prefix_event p x n (fun w ↦ ∃ i : Fin (n + 1), w i = a),
    markovChainLaw_integerWalk_prefix_event p x n (fun w ↦ ∃ i : Fin (n + 1), a ≤ w i)]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext ε
  simp only [mem_filter, mem_univ, true_and]
  have h1 : (∃ i : Fin (n + 1), binaryWalkPos x ε i.val = a) ↔
      Function.hittingAfter (binaryWalkPos x ε) {a} 0 ≤ (n : WithTop ℕ) := by
    rw [hittingAfter_binaryWalkPos_le_nat_iff]
    exact ⟨fun ⟨i, hai⟩ ↦ ⟨i.val, Nat.lt_succ_iff.mp i.isLt, hai⟩,
      fun ⟨k, hkn, hak⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hkn⟩, hak⟩⟩
  have h2 : (∃ i : Fin (n + 1), a ≤ binaryWalkPos x ε i.val) ↔
      ∃ k ≤ n, a ≤ binaryWalkPos x ε k :=
    ⟨fun ⟨i, hai⟩ ↦ ⟨i.val, Nat.lt_succ_iff.mp i.isLt, hai⟩,
      fun ⟨k, hkn, hak⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hkn⟩, hak⟩⟩
  rw [h1, h2, exists_le_binaryWalkPos_iff_hittingAfter_le hxa]

/-- **Bachelier–Lévy Hitting-Time Formula** (`ℝ≥0∞` form): for `(p : ℝ) = 1 / 2` and `x ≤ a`,
`P {Function.hittingAfter ω {a} 0 ≤ n} = 2 * P {a < ω n} + P {ω n = a}`. -/
theorem integerWalk_markovChainLaw_hittingAfter_le {p : unitInterval} (hp : (p : ℝ) = 1 / 2)
    {x a : ℤ} (hxa : x ≤ a) (n : ℕ) :
    markovChainLaw (Measure.dirac x) (integerWalk p)
        {ω | Function.hittingAfter ω {a} 0 ≤ (n : WithTop ℕ)} =
      2 * markovChainLaw (Measure.dirac x) (integerWalk p) {ω | a < ω n} +
        markovChainLaw (Measure.dirac x) (integerWalk p) {ω | ω n = a} := by
  rw [integerWalk_markovChainLaw_hittingAfter_le_eq_exists_ge p hxa n,
    integerWalk_markovChainLaw_exists_ge hp hxa n]
  have hge_split : ({ω : ℕ → ℤ | a ≤ ω n}) = {ω | ω n = a} ∪ {ω | a < ω n} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact ⟨fun h ↦ (eq_or_lt_of_le h).imp Eq.symm id,
      fun h ↦ h.elim (fun heq ↦ heq.symm.le) le_of_lt⟩
  have hdisj : Disjoint ({ω : ℕ → ℤ | ω n = a}) {ω | a < ω n} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ ne_of_gt h2 h1
  have hgt_meas : MeasurableSet {ω : ℕ → ℤ | a < ω n} :=
    measurableSet_lt measurable_const (measurable_pi_apply n)
  rw [hge_split, measure_union hdisj hgt_meas, two_mul]
  ac_rfl

/-- **Bachelier–Lévy Hitting-Time Formula** (`Measure.real` form). -/
theorem integerWalk_markovChainLaw_real_hittingAfter_le {p : unitInterval} (hp : (p : ℝ) = 1 / 2)
    {x a : ℤ} (hxa : x ≤ a) (n : ℕ) :
    (markovChainLaw (Measure.dirac x) (integerWalk p)).real
        {ω | Function.hittingAfter ω {a} 0 ≤ (n : WithTop ℕ)} =
      2 * (markovChainLaw (Measure.dirac x) (integerWalk p)).real {ω | a < ω n} +
        (markovChainLaw (Measure.dirac x) (integerWalk p)).real {ω | ω n = a} := by
  have h := congrArg ENNReal.toReal (integerWalk_markovChainLaw_hittingAfter_le hp hxa n)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) (measure_ne_top _ _),
    ENNReal.toReal_mul] at h
  simpa only [measureReal_def, ENNReal.toReal_ofNat] using h

end ReflectionMaximum

end TauCeti.Probability
