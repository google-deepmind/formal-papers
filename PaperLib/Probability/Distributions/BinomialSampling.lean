module

public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.Probability.Distributions.SizeBias
import TauCeti.Probability.Distributions.Binomial.StochasticOrder

/-!
# Bernoulli Subset Sampling, Binomial Size-Bias Tails, and Chernoff Bounds

This module develops finite-subset sampling under the homogeneous Bernoulli product measure
`ProbabilityTheory.bernoulliHomMeasure` together with binomial size-bias tail identities,
trial-monotonicity domination, and strict-inequality multiplicative Chernoff wrappers:

1. **Bernoulli subset sampling (`bernoulliHomMeasure ι p` on `ι → Bool`)**:
   the sampled subfinset `ProbabilityTheory.sampleFinset` retaining coordinates `i ∈ A` with
   `ω i = true`, its exact binomial cardinality law
   `ProbabilityTheory.hasLaw_card_sampleFinset_bernoulliHomMeasure` (`Bin(#A, p)`), and finite
   inclusion cylinder probabilities
   `ProbabilityTheory.bernoulliHomMeasure_real_subset_sampleFinset`.
2. **Sampling-to-counting transfer (union bound)**:
   converting a lower bound on the probability that `sampleFinset A ω` contains a member `F ∈ ℱ` of
   size `|F| ≥ s` into the counting lower bound `c * p ^ (-s) ≤ #{F ∈ ℱ | s ≤ |F|}`
   (`ProbabilityTheory.card_filter_ge_of_prob_exists_subset_bernoulliHomMeasure`).
3. **Binomial size-bias tails, trial-monotonicity domination, and strict Chernoff wrappers**:
   the exact truncated first moment identity
   `∫ k, k * 1{τ < k} ∂Bin(n + 1, p) = (n + 1) * p * Bin(n, p).real {k | τ < 1 + k}`
   (`ProbabilityTheory.integral_mul_indicator_gt_binomial`, and `HasLaw` form
   `ProbabilityTheory.integral_mul_indicator_gt_of_hasLaw_binomial`), stochastic monotonicity of
   the upper tail in the trial count (`ProbabilityTheory.binomial_real_gt_le_of_le`,
   `ProbabilityTheory.binomial_real_add_one_gt_le_of_le`), aggregate trial-domination bounds
   (`ProbabilityTheory.integral_mul_indicator_gt_binomial_le_of_le`,
   `ProbabilityTheory.integral_mul_indicator_gt_le_of_hasLaw_binomial`), and strict-inequality
   multiplicative Chernoff wrappers
   (`ProbabilityTheory.measureReal_gt_one_add_mul_le_exp_div_three_of_hasLaw_binomial`,
   `ProbabilityTheory.measureReal_lt_one_sub_mul_le_exp_of_hasLaw_binomial`,
   `ProbabilityTheory.binomial_real_gt_one_add_mul_le_exp_div_three`,
   `ProbabilityTheory.binomial_real_lt_one_sub_mul_le_exp`).
4. **Non-vacuity and sharpness witnesses**:
   a `Bin(2, 1 / 2)` witness showing that the `+ 1` shift in the binomial size-bias tail identity
   is essential (`ProbabilityTheory.exists_binomial_sizeBias_shift_essential_witness`), and a
   nontrivial `Fin 3` witness for the sampling-to-counting transfer
   (`ProbabilityTheory.exists_nontrivial_sampling_transfer_witness`).

## Main declarations

- `ProbabilityTheory.sampleFinset`, `ProbabilityTheory.sampleFinset_def`,
  `ProbabilityTheory.mem_sampleFinset`, `ProbabilityTheory.sampleFinset_subset`,
  `ProbabilityTheory.hasLaw_card_sampleFinset_bernoulliHomMeasure`,
  `ProbabilityTheory.bernoulliHomMeasure_real_subset_sampleFinset`:
  Bernoulli subset sampling API, binomial cardinality law, and inclusion cylinder formula.
- `ProbabilityTheory.card_filter_ge_of_prob_exists_subset_bernoulliHomMeasure`:
  union-bound sampling-to-counting transfer.
- `ProbabilityTheory.integral_mul_indicator_gt_binomial`,
  `ProbabilityTheory.integral_mul_indicator_gt_of_hasLaw_binomial`,
  `ProbabilityTheory.binomial_real_gt_le_of_le`,
  `ProbabilityTheory.binomial_real_add_one_gt_le_of_le`,
  `ProbabilityTheory.integral_mul_indicator_gt_binomial_le_of_le`,
  `ProbabilityTheory.integral_mul_indicator_gt_le_of_hasLaw_binomial`:
  binomial size-bias tail identities and trial-monotonicity domination.
- `ProbabilityTheory.measureReal_gt_one_add_mul_le_exp_div_three_of_hasLaw_binomial`,
  `ProbabilityTheory.measureReal_lt_one_sub_mul_le_exp_of_hasLaw_binomial`,
  `ProbabilityTheory.binomial_real_gt_one_add_mul_le_exp_div_three`,
  `ProbabilityTheory.binomial_real_lt_one_sub_mul_le_exp`:
  strict-inequality binomial multiplicative Chernoff bounds.
- `ProbabilityTheory.exists_binomial_sizeBias_shift_essential_witness`,
  `ProbabilityTheory.exists_nontrivial_sampling_transfer_witness`:
  sharpness and non-vacuity witnesses.

## References

* Anish Gupta, *A rate for the average vacancy of uniformly random matchings in linear
  hypergraphs*, arXiv:2609.26133 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory
open scoped unitInterval Finset

namespace ProbabilityTheory

/-! ### Bernoulli subset sampling and counting transfer -/

section BernoulliSubsetSampling

/-- Random subfinset of $A$ retained by configuration $\omega : \iota \to \mathrm{Bool}$, keeping
those indices $i \in A$ with $\omega_i = \mathrm{true}$. -/
def sampleFinset {ι : Type*} (A : Finset ι) (ω : ι → Bool) : Finset ι :=
  A.filter (fun i ↦ ω i = true)

/-- Definitional expansion of `sampleFinset`. -/
theorem sampleFinset_def {ι : Type*} (A : Finset ι) (ω : ι → Bool) :
    sampleFinset A ω = A.filter (fun i ↦ ω i = true) := rfl

/-- An index $i$ belongs to `sampleFinset A ω` iff $i \in A$ and $\omega_i = \mathrm{true}$. -/
@[simp, grind =]
theorem mem_sampleFinset {ι : Type*} {A : Finset ι} {ω : ι → Bool} {i : ι} :
    i ∈ sampleFinset A ω ↔ i ∈ A ∧ ω i = true := by
  simp [sampleFinset_def]

/-- The sampled finset `sampleFinset A ω` is always a subset of `A`. -/
theorem sampleFinset_subset {ι : Type*} (A : Finset ι) (ω : ι → Bool) :
    sampleFinset A ω ⊆ A :=
  Finset.filter_subset _ A

/-- Sampling from the empty finset always produces the empty finset. -/
@[simp]
theorem sampleFinset_empty {ι : Type*} (ω : ι → Bool) :
    sampleFinset (∅ : Finset ι) ω = ∅ := by
  simp [sampleFinset_def]

/-- Cardinality of `sampleFinset A ω` expressed as a sum of `0`/`1` Bernoulli indicators over
`A`. -/
theorem card_sampleFinset_eq_sum {ι : Type*} (A : Finset ι) (ω : ι → Bool) :
    #(sampleFinset A ω) = ∑ i ∈ A, if ω i then 1 else 0 := by
  rw [sampleFinset_def, Finset.card_filter]

/-- For any finite sets `A F : Finset ι`, the inclusion cylinder `{ω | F ⊆ sampleFinset A ω}` is
measurable on `ι → Bool`. -/
theorem measurableSet_subset_sampleFinset {ι : Type*} (A F : Finset ι) :
    MeasurableSet {ω : ι → Bool | F ⊆ sampleFinset A ω} := by
  by_cases hFA : F ⊆ A
  · have heq : {ω : ι → Bool | F ⊆ sampleFinset A ω} = ⋂ i ∈ F, {ω : ι → Bool | ω i = true} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.subset_iff, mem_sampleFinset]
      exact ⟨fun h i hi ↦ (h hi).2, fun h i hi ↦ ⟨hFA hi, h i hi⟩⟩
    rw [heq]
    exact F.measurableSet_biInter fun i _ ↦
      (measurableSet_singleton true).preimage (measurable_pi_apply i)
  · have heq : {ω : ι → Bool | F ⊆ sampleFinset A ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hsub
      exact hFA (hsub.trans (sampleFinset_subset A ω))
    rw [heq]
    exact MeasurableSet.empty

/-- Under `bernoulliHomMeasure ι p`, the cardinality `#(sampleFinset A ω)` has law `Bin(#A, p)`. -/
theorem hasLaw_card_sampleFinset_bernoulliHomMeasure {ι : Type*} (A : Finset ι)
    (p : unitInterval) :
    HasLaw (fun ω : ι → Bool ↦ #(sampleFinset A ω)) Bin(#A, p) (bernoulliHomMeasure ι p) := by
  let X : A → (ι → Bool) → ℕ := fun i ω ↦ if ω i then 1 else 0
  have hindep_eval : iIndepFun (fun i (ω : ι → Bool) ↦ ω i) (bernoulliHomMeasure ι p) := by
    rw [bernoulliHomMeasure_def]
    exact iIndepFun_eval_bernoulliProdMeasure _
  have hindep : iIndepFun X (bernoulliHomMeasure ι p) :=
    (hindep_eval.precomp Subtype.val_injective).comp
      (fun (_ : A) (b : Bool) ↦ if b then (1 : ℕ) else 0) (fun _ ↦ measurable_of_countable _)
  have hX : ∀ i : A, HasLaw (X i) Ber((1 : ℕ), 0, p) (bernoulliHomMeasure ι p) := fun i ↦ by
    have heval : HasLaw (fun ω : ι → Bool ↦ ω i) (bernoulliMeasure true false p)
        (bernoulliHomMeasure ι p) := by
      refine ⟨(measurable_pi_apply (i : ι)).aemeasurable, ?_⟩
      rw [bernoulliHomMeasure_def]
      exact map_eval_bernoulliProdMeasure (fun _ ↦ p) (i : ι)
    have hmap : HasLaw (fun b : Bool ↦ if b then (1 : ℕ) else 0) Ber((1 : ℕ), 0, p)
        (bernoulliMeasure true false p) :=
      ⟨Measurable.of_discrete.aemeasurable,
        map_bernoulliMeasure' true false (measurable_of_countable _) p⟩
    exact hmap.comp heval
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hX
  have hcard : Fintype.card A = #A := Fintype.card_coe A
  have hfun : (fun ω : ι → Bool ↦ ∑ i : A, X i ω) = fun ω : ι → Bool ↦ #(sampleFinset A ω) := by
    ext ω
    rw [card_sampleFinset_eq_sum]
    exact Finset.sum_coe_sort A (fun i ↦ if ω i then (1 : ℕ) else 0)
  rwa [hcard, hfun] at hsum

/-- For any finite subset `F ⊆ A`, the event `{ω | F ⊆ sampleFinset A ω}` has real probability
`(p : ℝ) ^ #F` under `bernoulliHomMeasure ι p`. -/
theorem bernoulliHomMeasure_real_subset_sampleFinset {ι : Type*} {A F : Finset ι}
    (hFA : F ⊆ A) (p : unitInterval) :
    (bernoulliHomMeasure ι p).real {ω : ι → Bool | F ⊆ sampleFinset A ω} = (p : ℝ) ^ #F := by
  let S : Set ι := F
  let _ : Fintype S := F.finite_toSet.fintype
  have hpre : {ω : ι → Bool | F ⊆ sampleFinset A ω} =
      S.domRestrict ⁻¹' ({fun _ : S ↦ true} : Set (S → Bool)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, Finset.subset_iff,
      mem_sampleFinset, funext_iff, Set.domRestrict_apply, Subtype.forall, Finset.mem_coe, S]
    exact ⟨fun h i hi ↦ (h hi).2, fun h i hi ↦ ⟨hFA hi, h i hi⟩⟩
  have hm : Measurable (S.domRestrict : (ι → Bool) → S → Bool) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (i : ι)
  rw [hpre, ← map_measureReal_apply hm (measurableSet_singleton _),
    bernoulliHomMeasure_def, map_domRestrict_bernoulliProdMeasure,
    bernoulliProdMeasure_real_singleton]
  simp only [Finset.prod_const, Finset.card_univ]
  rw [Fintype.card_eq_nat_card]
  simp [S]

/-- **Sampling-to-counting transfer (union bound)**: if `sampleFinset A ω` contains at least one
member `F ∈ ℱ` of size `#F ≥ s` with probability at least `c` under `bernoulliHomMeasure ι p`
(`0 < p < 1`), then `ℱ` contains at least `c * p ^ (-s)` members of size at least `s`. -/
theorem card_filter_ge_of_prob_exists_subset_bernoulliHomMeasure {ι : Type*}
    {A : Finset ι} {p : unitInterval} {ℱ : Finset (Finset ι)} {s c : ℝ}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hℱ : ∀ F ∈ ℱ, F ⊆ A)
    (hc : c ≤ (bernoulliHomMeasure ι p).real
      {ω : ι → Bool | ∃ F ∈ ℱ, s ≤ (#F : ℝ) ∧ F ⊆ sampleFinset A ω}) :
    c * (p : ℝ) ^ (-s) ≤ (#(ℱ.filter fun F ↦ s ≤ (#F : ℝ)) : ℝ) := by
  let ℱs : Finset (Finset ι) := ℱ.filter fun F ↦ s ≤ (#F : ℝ)
  have hU : {ω : ι → Bool | ∃ F ∈ ℱ, s ≤ (#F : ℝ) ∧ F ⊆ sampleFinset A ω} =
      ⋃ F ∈ ℱs, {ω : ι → Bool | F ⊆ sampleFinset A ω} := by
    ext ω
    simp only [ℱs, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, exists_prop]
    exact ⟨fun ⟨F, hF, hsF, hsub⟩ ↦ ⟨F, ⟨hF, hsF⟩, hsub⟩,
      fun ⟨F, ⟨hF, hsF⟩, hsub⟩ ↦ ⟨F, hF, hsF, hsub⟩⟩
  have hsum_le : (bernoulliHomMeasure ι p).real
      {ω : ι → Bool | ∃ F ∈ ℱ, s ≤ (#F : ℝ) ∧ F ⊆ sampleFinset A ω} ≤
      (#ℱs : ℝ) * (p : ℝ) ^ s := by
    rw [hU]
    refine (measureReal_biUnion_finset_le ℱs _).trans ?_
    calc
      ∑ F ∈ ℱs, (bernoulliHomMeasure ι p).real {ω : ι → Bool | F ⊆ sampleFinset A ω}
        = ∑ F ∈ ℱs, (p : ℝ) ^ #F := by
          refine Finset.sum_congr rfl fun F hF ↦ ?_
          exact bernoulliHomMeasure_real_subset_sampleFinset
            (hℱ F (Finset.mem_filter.mp hF).1) p
      _ ≤ ∑ _F ∈ ℱs, (p : ℝ) ^ s := by
          refine Finset.sum_le_sum fun F hF ↦ ?_
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (Finset.mem_filter.mp hF).2
      _ = (#ℱs : ℝ) * (p : ℝ) ^ s := by simp
  have hps_pos : 0 ≤ (p : ℝ) ^ (-s) := (Real.rpow_pos_of_pos hp0 (-s)).le
  calc
    c * (p : ℝ) ^ (-s) ≤ ((#ℱs : ℝ) * (p : ℝ) ^ s) * (p : ℝ) ^ (-s) :=
      mul_le_mul_of_nonneg_right (hc.trans hsum_le) hps_pos
    _ = (#ℱs : ℝ) * ((p : ℝ) ^ s * (p : ℝ) ^ (-s)) := by ring
    _ = (#ℱs : ℝ) := by rw [← Real.rpow_add hp0, add_neg_cancel, Real.rpow_zero, mul_one]

end BernoulliSubsetSampling

/-! ### Binomial size-bias tails, trial-monotonicity domination, and strict Chernoff wrappers -/

section BinomialSizeBiasAndChernoff

/-- **Binomial size-bias tail identity**: for every `n : ℕ`, `p : unitInterval`, and `τ : ℝ`,
`∫ k, k * 1{τ < k} ∂Bin(n + 1, p) = (n + 1) * p * Bin(n, p).real {k | τ < 1 + k}`. -/
theorem integral_mul_indicator_gt_binomial (n : ℕ) (p : unitInterval) (τ : ℝ) :
    ∫ k : ℕ, (k : ℝ) * (if τ < (k : ℝ) then 1 else 0) ∂Bin(n + 1, p) =
      ((n + 1 : ℕ) : ℝ) * (p : ℝ) * Bin(n, p).real {k : ℕ | τ < 1 + (k : ℝ)} := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [Set.Icc.coe_zero, mul_zero, zero_mul]
    rw [integral_binomial]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    cases k <;> simp
  · have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.property.1 (fun h ↦ hp (Subtype.ext h.symm))
    have hm_pos : 0 < ((n + 1 : ℕ) : ℝ) * (p : ℝ) := by positivity
    have h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) Bin(n + 1, p) := integrable_binomial _
    have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n + 1, p) Bin(n + 1, p) :=
      ⟨Measurable.of_discrete.aemeasurable, rfl⟩
    have hmean : ∫ k : ℕ, (k : ℝ) ∂Bin(n + 1, p) = ((n + 1 : ℕ) : ℝ) * (p : ℝ) := by
      simpa [mul_comm] using integral_of_hasLaw_binomial hcast
    let g : ℕ → ℝ := fun k ↦ if τ < (k : ℝ) then 1 else 0
    have hsb := integral_natSizeBias_of_integrable h1 g
    rw [hmean, natSizeBias_binomial_succ n hp,
      integral_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable] at hsb
    have hg_ind : (fun k : ℕ ↦ g (k + 1)) = ({k : ℕ | τ < 1 + (k : ℝ)} : Set ℕ).indicator 1 := by
      ext k
      have hcast_succ : ((k + 1 : ℕ) : ℝ) = 1 + (k : ℝ) := by push_cast; ring
      by_cases hk : τ < 1 + (k : ℝ)
      · simp [g, hcast_succ, hk]
      · simp [g, hcast_succ, hk]
    rw [hg_ind, integral_indicator_one MeasurableSet.of_discrete] at hsb
    have hmul := congrArg (fun x : ℝ ↦ (((n + 1 : ℕ) : ℝ) * (p : ℝ)) * x) hsb
    rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at hmul
    exact hmul.symm

/-- **Binomial size-bias tail identity for arbitrary realizations**: if `X` has law `Bin(N, p)`
with `1 ≤ N` and `X'` has law `Bin(N - 1, p)`, then
`∫ ω, X ω * 1{τ < X ω} ∂P = N * p * P'.real {ω' | τ < 1 + X' ω'}`. -/
theorem integral_mul_indicator_gt_of_hasLaw_binomial {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {X : Ω → ℕ} {X' : Ω' → ℕ} {N : ℕ} {p : unitInterval} (hN : 1 ≤ N)
    (hX : HasLaw X Bin(N, p) P) (hX' : HasLaw X' Bin(N - 1, p) P') (τ : ℝ) :
    ∫ ω, (X ω : ℝ) * (if τ < (X ω : ℝ) then 1 else 0) ∂P =
      (N : ℝ) * (p : ℝ) * P'.real {ω' | τ < 1 + (X' ω' : ℝ)} := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [Nat.succ_sub_one] at hX'
  have hlhs : ∫ ω, (X ω : ℝ) * (if τ < (X ω : ℝ) then 1 else 0) ∂P =
      ∫ k : ℕ, (k : ℝ) * (if τ < (k : ℝ) then 1 else 0) ∂Bin(n + 1, p) := by
    rw [← hX.map_eq,
      integral_map hX.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  have hrhs : P'.real {ω' | τ < 1 + (X' ω' : ℝ)} = Bin(n, p).real {k : ℕ | τ < 1 + (k : ℝ)} :=
    hX'.measureReal_eq (p := fun k : ℕ ↦ τ < 1 + (k : ℝ)) MeasurableSet.of_discrete
  rw [hlhs, hrhs]
  exact integral_mul_indicator_gt_binomial n p τ

/-- **Trial-monotonicity of strict binomial upper tails**: for `d₁ ≤ d₂`, `p : unitInterval`, and
`t : ℝ`, `Bin(d₁, p).real {k | t < k} ≤ Bin(d₂, p).real {k | t < k}`. -/
theorem binomial_real_gt_le_of_le {d₁ d₂ : ℕ} (hdd : d₁ ≤ d₂) (p : unitInterval) (t : ℝ) :
    Bin(d₁, p).real {k : ℕ | t < (k : ℝ)} ≤ Bin(d₂, p).real {k : ℕ | t < (k : ℝ)} := by
  have htail (d : ℕ) : Bin(d, p).real {k : ℕ | t < (k : ℝ)} = 1 - cdf Bin(ℝ, d, p) t := by
    have hcompl : {k : ℕ | t < (k : ℝ)} = {k : ℕ | (k : ℝ) ≤ t}ᶜ := by
      ext k; simp [not_le]
    rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete, cdf_eq_real,
      map_measureReal_apply Measurable.of_discrete measurableSet_Iic]
    rfl
  rw [htail d₁, htail d₂]
  exact sub_le_sub_left (TauCeti.Probability.cdf_map_cast_binomial_le_of_le_trials hdd p t) 1

/-- **Shifted trial-monotonicity of binomial upper tails**: for `d₁ ≤ d₂`, `p : unitInterval`, and
`τ : ℝ`, `Bin(d₁, p).real {k | τ < 1 + k} ≤ Bin(d₂, p).real {k | τ < 1 + k}`. -/
theorem binomial_real_add_one_gt_le_of_le {d₁ d₂ : ℕ} (hdd : d₁ ≤ d₂) (p : unitInterval)
    (τ : ℝ) :
    Bin(d₁, p).real {k : ℕ | τ < 1 + (k : ℝ)} ≤ Bin(d₂, p).real {k : ℕ | τ < 1 + (k : ℝ)} := by
  have hset : {k : ℕ | τ < 1 + (k : ℝ)} = {k : ℕ | τ - 1 < (k : ℝ)} := by
    ext k; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  exact binomial_real_gt_le_of_le hdd p (τ - 1)

/-- **Size-bias and trial-monotonicity domination on `Bin(d, p)`**: for all `d ≤ D` with `1 ≤ D`,
`p : unitInterval`, and `τ : ℝ` (including `d = 0`),
`∫ k, k * 1{τ < k} ∂Bin(d, p) ≤ d * p * Bin(D - 1, p).real {k | τ < 1 + k}`. -/
theorem integral_mul_indicator_gt_binomial_le_of_le {d D : ℕ} (hd : d ≤ D) (hD : 1 ≤ D)
    (p : unitInterval) (τ : ℝ) :
    ∫ k : ℕ, (k : ℝ) * (if τ < (k : ℝ) then 1 else 0) ∂Bin(d, p) ≤
      (d : ℝ) * (p : ℝ) * Bin(D - 1, p).real {k : ℕ | τ < 1 + (k : ℝ)} := by
  cases d with
  | zero =>
    rw [binomial_zero, integral_dirac]
    simp
  | succ d' =>
    rw [integral_mul_indicator_gt_binomial]
    exact mul_le_mul_of_nonneg_left
      (binomial_real_add_one_gt_le_of_le (by omega : d' ≤ D - 1) p τ)
      (mul_nonneg (Nat.cast_nonneg _) p.property.1)

/-- **Size-bias and trial-monotonicity domination for `HasLaw X Bin(d, p) P`**: for `d ≤ D` with
`1 ≤ D`, `τ : ℝ` (including `d = 0`),
`∫ ω, X ω * 1{τ < X ω} ∂P ≤ d * p * Bin(D - 1, p).real {k | τ < 1 + k}`. -/
theorem integral_mul_indicator_gt_le_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {d D : ℕ} {p : unitInterval} (hd : d ≤ D) (hD : 1 ≤ D)
    (hX : HasLaw X Bin(d, p) P) (τ : ℝ) :
    ∫ ω, (X ω : ℝ) * (if τ < (X ω : ℝ) then 1 else 0) ∂P ≤
      (d : ℝ) * (p : ℝ) * Bin(D - 1, p).real {k : ℕ | τ < 1 + (k : ℝ)} := by
  have hlhs : ∫ ω, (X ω : ℝ) * (if τ < (X ω : ℝ) then 1 else 0) ∂P =
      ∫ k : ℕ, (k : ℝ) * (if τ < (k : ℝ) then 1 else 0) ∂Bin(d, p) := by
    rw [← hX.map_eq,
      integral_map hX.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  rw [hlhs]
  exact integral_mul_indicator_gt_binomial_le_of_le hd hD p τ

/-- **Strict upper-tail `δ ^ 2 / 3` multiplicative Chernoff bound for `HasLaw X Bin(n, p) P`**
(`δ ∈ [0, 1]`): `P.real {ω | (1 + δ) * (p * n) < X ω} ≤ exp (-(p * n) * δ ^ 2 / 3)`. -/
theorem measureReal_gt_one_add_mul_le_exp_div_three_of_hasLaw_binomial
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} {δ : ℝ} (hX : HasLaw X Bin(n, p) P)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (1 + δ) * ((p : ℝ) * n) < (X ω : ℝ)} ≤
      Real.exp (-((p : ℝ) * n) * δ ^ 2 / 3) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure_iff.mpr inferInstance
  have hsub : {ω | (1 + δ) * ((p : ℝ) * n) < (X ω : ℝ)} ⊆
      {ω | (1 + δ) * ((p : ℝ) * n) ≤ (X ω : ℝ)} :=
    Set.ofPred_subset_ofPred.mpr fun _ h ↦ le_of_lt h
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial hX hδ0 hδ1)

/-- **Strict lower-tail quadratic multiplicative Chernoff bound for `HasLaw X Bin(n, p) P`**
(`0 ≤ δ`): `P.real {ω | X ω < (1 - δ) * (p * n)} ≤ exp (-(p * n) * δ ^ 2 / 2)`. -/
theorem measureReal_lt_one_sub_mul_le_exp_of_hasLaw_binomial
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} {δ : ℝ} (hX : HasLaw X Bin(n, p) P) (hδ : 0 ≤ δ) :
    P.real {ω | (X ω : ℝ) < (1 - δ) * ((p : ℝ) * n)} ≤
      Real.exp (-((p : ℝ) * n) * δ ^ 2 / 2) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure_iff.mpr inferInstance
  have hsub : {ω | (X ω : ℝ) < (1 - δ) * ((p : ℝ) * n)} ⊆
      {ω | (X ω : ℝ) ≤ (1 - δ) * ((p : ℝ) * n)} :=
    Set.ofPred_subset_ofPred.mpr fun _ h ↦ le_of_lt h
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hX hδ)

/-- Strict upper-tail `δ ^ 2 / 3` multiplicative Chernoff bound directly on `Bin(n, p)`
(`δ ∈ [0, 1]`). -/
theorem binomial_real_gt_one_add_mul_le_exp_div_three (n : ℕ) (p : unitInterval) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Bin(n, p).real {k : ℕ | (1 + δ) * ((p : ℝ) * n) < (k : ℝ)} ≤
      Real.exp (-((p : ℝ) * n) * δ ^ 2 / 3) :=
  measureReal_gt_one_add_mul_le_exp_div_three_of_hasLaw_binomial HasLaw.id hδ0 hδ1

/-- Strict lower-tail quadratic multiplicative Chernoff bound directly on `Bin(n, p)`
(`0 ≤ δ`). -/
theorem binomial_real_lt_one_sub_mul_le_exp (n : ℕ) (p : unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    Bin(n, p).real {k : ℕ | (k : ℝ) < (1 - δ) * ((p : ℝ) * n)} ≤
      Real.exp (-((p : ℝ) * n) * δ ^ 2 / 2) :=
  measureReal_lt_one_sub_mul_le_exp_of_hasLaw_binomial HasLaw.id hδ

end BinomialSizeBiasAndChernoff

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Sharpness witness for the `+ 1` size-bias shift**: at `N = 2`, `p = 1 / 2`, and `τ = 1`,
`∫ k, k * 1{1 < k} ∂Bin(2, 1 / 2) = 1 / 2` (matching
`2 * (1 / 2) * Bin(1, 1 / 2).real {k | 1 < 1 + k}`), whereas omitting the `+ 1` shift gives
`2 * (1 / 2) * Bin(1, 1 / 2).real {k | 1 < k} = 0 ≠ 1 / 2`. -/
theorem exists_binomial_sizeBias_shift_essential_witness :
    ∃ (N : ℕ) (p : unitInterval) (τ : ℝ), 1 ≤ N ∧
      ∫ k : ℕ, (k : ℝ) * (if τ < (k : ℝ) then 1 else 0) ∂Bin(N, p) = 1 / 2 ∧
      (N : ℝ) * (p : ℝ) * Bin(N - 1, p).real {k : ℕ | τ < 1 + (k : ℝ)} = 1 / 2 ∧
      (N : ℝ) * (p : ℝ) * Bin(N - 1, p).real {k : ℕ | τ < (k : ℝ)} = 0 ∧
      ∫ k : ℕ, (k : ℝ) * (if τ < (k : ℝ) then 1 else 0) ∂Bin(N, p) ≠
        (N : ℝ) * (p : ℝ) * Bin(N - 1, p).real {k : ℕ | τ < (k : ℝ)} := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hlhs : ∫ k : ℕ, (k : ℝ) * (if (1 : ℝ) < (k : ℝ) then 1 else 0) ∂Bin(2, half) = 1 / 2 := by
    rw [integral_binomial, ← Nat.range_succ_eq_Iic,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [half]
  have hshift :
      ((2 : ℕ) : ℝ) * (half : ℝ) * Bin(1, half).real {k : ℕ | (1 : ℝ) < 1 + (k : ℝ)} = 1 / 2 := by
    rw [← integral_mul_indicator_gt_binomial 1 half 1, hlhs]
  have hunshifted :
      ((2 : ℕ) : ℝ) * (half : ℝ) * Bin(1, half).real {k : ℕ | (1 : ℝ) < (k : ℝ)} = 0 := by
    have hae := ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(1, half)))
    have hnull : ({k : ℕ | (1 : ℝ) < (k : ℝ)} : Set ℕ) =ᵐ[Bin(1, half)] (∅ : Set ℕ) := by
      filter_upwards [hae] with k hk
      dsimp only [id_eq] at hk
      simp only [Set.mem_empty_iff_false, iff_false, not_lt]
      exact_mod_cast hk
    rw [measureReal_congr hnull]
    simp
  refine ⟨2, half, 1, by omega, hlhs, hshift, hunshifted, ?_⟩
  rw [hlhs, hunshifted]
  norm_num

/-- **Positive non-vacuity witness for sampling transfer on `Fin 3`**: taking `A = Finset.univ`,
`p = 1 / 2`, `ℱ = A.powersetCard 2 ∪ {{0}}`, `s = 2`, and `c = 1 / 2`, every `F ∈ ℱ` lies in `A`,
the event `{ω | ∃ F ∈ ℱ, 2 ≤ #F ∧ F ⊆ sampleFinset A ω}` has exact probability `1 / 2`, and the
transfer lower bound gives `0 < 2 ≤ 3 = #(ℱ.filter fun F ↦ 2 ≤ #F) < #ℱ = 4`. -/
theorem exists_nontrivial_sampling_transfer_witness :
    ∃ (A : Finset (Fin 3)) (p : unitInterval) (ℱ : Finset (Finset (Fin 3))) (s c : ℝ),
      0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ 0 < c ∧ (∀ F ∈ ℱ, F ⊆ A) ∧
      c ≤ (bernoulliHomMeasure (Fin 3) p).real
        {ω : Fin 3 → Bool | ∃ F ∈ ℱ, s ≤ (#F : ℝ) ∧ F ⊆ sampleFinset A ω} ∧
      0 < c * (p : ℝ) ^ (-s) ∧
      c * (p : ℝ) ^ (-s) ≤ (#(ℱ.filter fun F ↦ s ≤ (#F : ℝ)) : ℝ) ∧
      #(ℱ.filter fun F ↦ s ≤ (#F : ℝ)) = 3 ∧
      #ℱ = 4 := by
  classical
  let A : Finset (Fin 3) := Finset.univ
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let ℱ : Finset (Finset (Fin 3)) := A.powersetCard 2 ∪ {{0}}
  have hℱ : ∀ F ∈ ℱ, F ⊆ A := fun F _ ↦ Finset.subset_univ F
  have hfilt : ℱ.filter (fun F ↦ (2 : ℝ) ≤ (#F : ℝ)) = A.powersetCard 2 := by
    ext F
    simp only [ℱ, Finset.mem_filter, Finset.mem_union, Finset.mem_powersetCard,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hmem | rfl, h2⟩
      · exact hmem
      · norm_num at h2
    · intro hmem
      exact ⟨Or.inl hmem, by norm_num [hmem.2]⟩
  have hcard_filt : #(ℱ.filter (fun F ↦ (2 : ℝ) ≤ (#F : ℝ))) = 3 := by
    rw [hfilt, Finset.card_powersetCard]
    simp [A]
  have hcard_ℱ : #ℱ = 4 := by
    have hdisj : Disjoint (A.powersetCard 2) ({{0}} : Finset (Finset (Fin 3))) := by
      rw [Finset.disjoint_singleton_right, Finset.mem_powersetCard]
      intro h
      norm_num at h
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard]
    simp [A]
  have hevent_sub : {ω : Fin 3 → Bool | 2 ≤ #(sampleFinset A ω)} ⊆
      {ω : Fin 3 → Bool | ∃ F ∈ ℱ, (2 : ℝ) ≤ (#F : ℝ) ∧ F ⊆ sampleFinset A ω} := by
    intro ω hω
    obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hω
    refine ⟨F, Finset.mem_union_left _ (Finset.mem_powersetCard.mpr
      ⟨hFsub.trans (sampleFinset_subset A ω), hFcard⟩), by norm_num [hFcard], hFsub⟩
  have hcard_prob :
      (bernoulliHomMeasure (Fin 3) half).real {ω : Fin 3 → Bool | 2 ≤ #(sampleFinset A ω)} =
        1 / 2 := by
    have hlaw := hasLaw_card_sampleFinset_bernoulliHomMeasure A half
    rw [show #A = 3 from Finset.card_fin 3] at hlaw
    rw [hlaw.measureReal_eq (p := fun k : ℕ ↦ 2 ≤ k) MeasurableSet.of_discrete]
    have hae := ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(3, half)))
    have hcongr : ({k : ℕ | 2 ≤ k} : Set ℕ) =ᵐ[Bin(3, half)] ({2} ∪ {3} : Set ℕ) := by
      filter_upwards [hae] with k hk
      dsimp only [id_eq] at hk
      simp only [Set.mem_union, Set.mem_singleton_iff]
      omega
    rw [measureReal_congr hcongr,
      measureReal_union (s₁ := {2}) (s₂ := {3})
        (Set.disjoint_singleton.mpr (by decide)) (measurableSet_singleton 3),
      binomial_real_singleton, binomial_real_singleton]
    norm_num [half]
  have hc : (1 / 2 : ℝ) ≤ (bernoulliHomMeasure (Fin 3) half).real
      {ω : Fin 3 → Bool | ∃ F ∈ ℱ, (2 : ℝ) ≤ (#F : ℝ) ∧ F ⊆ sampleFinset A ω} :=
    hcard_prob.symm.trans_le (measureReal_mono hevent_sub (measure_ne_top _ _))
  have hp0 : 0 < (half : ℝ) := by norm_num [half]
  have hp1 : (half : ℝ) < 1 := by norm_num [half]
  refine ⟨A, half, ℱ, 2, 1 / 2, hp0, hp1, by norm_num, hℱ, hc, ?_,
    card_filter_ge_of_prob_exists_subset_bernoulliHomMeasure hp0 hp1 hℱ hc,
    hcard_filt, hcard_ℱ⟩
  have hval : (1 / 2 : ℝ) * (half : ℝ) ^ (-(2 : ℝ)) = 2 := by
    change (1 / 2 : ℝ) * ((1 / 2 : ℝ)) ^ (-(2 : ℝ)) = 2
    rw [show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  linarith

end Witnesses

end ProbabilityTheory
