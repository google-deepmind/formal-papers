/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Asymptotic.UStatisticMoment

import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.Integration

/-!
# Strong Law of Large Numbers and Finite-Prefix Perturbation for $U$-Statistics

This module extends `PaperLib.Statistics.Asymptotic.UStatisticMoment` with a deterministic
finite-prefix perturbation inequality and Hoeffding's strong law of large numbers for the
canonical empirical increasing-tuple $U$-statistic `ProbabilityTheory.empiricalUStat` (and its
permutation-averaged counterpart `ProbabilityTheory.orderedUStatistic` for symmetric kernels),
proved under standard Lean axioms.

## Main results

- `PaperLib.ProbabilityTheory.abs_empiricalUStat_sub_le_of_tail`: deterministic finite-prefix
  perturbation bound showing that changing the first `N₀` coordinates of a sample of size `n`
  alters a bounded degree-`d` $U$-statistic by at most `2 * M * N₀ * d / n` plus the empirical
  $U$-statistic of a nonnegative tail error envelope.
- `PaperLib.ProbabilityTheory.measurePreserving_tuple_of_iid`: any injective `d`-tuple of indices
  from an i.i.d. sequence `X : ℕ → Ω → S` with marginal law `ν` induces a measure-preserving map
  into the product measure `Measure.pi (fun _ : Fin d ↦ ν)`.
- `PaperLib.ProbabilityTheory.measureReal_abs_empiricalUStat_sub_ge_le_of_iid`: explicit
  $O(n^{-2})$ fourth central moment Markov tail inequality for `empiricalUStat` along an infinite
  i.i.d. sequence.
- `PaperLib.ProbabilityTheory.tendsto_empiricalUStat_ae_of_memLp_four`,
  `PaperLib.ProbabilityTheory.tendsto_empiricalUStat_ae`, and
  `PaperLib.ProbabilityTheory.tendsto_orderedUStatistic_ae`: almost-sure convergence
  `empiricalUStat d h (fun i : Fin n ↦ X i ω) → ∫ y, h y ∂Measure.pi (fun _ ↦ ν)` as `n → ∞`
  under fourth-moment integrability (`MemLp h 4`) and under uniform boundedness (`|h| ≤ M`),
  proved via fourth-moment concentration and the first Borel–Cantelli lemma.

## References

- W. Hoeffding, *The strong law of large numbers for U-statistics*, Institute of Statistics,
  University of North Carolina (1961).
- R. J. Serfling, *Approximation Theorems of Mathematical Statistics*, Wiley (1980),
  doi:10.1002/9780470316481.
- A. J. Lee, *U-Statistics: Theory and Practice*, Marcel Dekker (1990), ISBN 0-8247-8253-4,
  Zbl 0771.62001.
- V. S. Koroljuk and Yu. V. Borovskich, *Theory of U-Statistics*, Springer (1994),
  doi:10.1007/978-94-017-3515-5.
* Guillaume Staerman, Pavlo Mozharovskyi, Stephan Clémençon, *The Area of the Convex Hull of
  Sampled Curves: a Robust Functional Statistical Depth Measure*, arXiv:1910.04085 (2019)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

section TailPerturbation

private lemma mul_choose_eq_mul_choose_pred {d n : ℕ} (hd : 1 ≤ d) :
    d * n.choose d = n * (n - 1).choose (d - 1) := by
  cases n with
  | zero => simp [Nat.choose_eq_zero_of_lt (by omega : 0 < d)]
  | succ m =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    simpa [Nat.succ_sub_one, mul_comm] using (Nat.add_one_mul_choose_eq m k).symm

private lemma card_filter_lt_fin_le (n N₀ : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter fun j : Fin n ↦ (j : ℕ) < N₀).card ≤ N₀ := by
  calc ((Finset.univ : Finset (Fin n)).filter fun j : Fin n ↦ (j : ℕ) < N₀).card
      = (((Finset.univ : Finset (Fin n)).filter fun j : Fin n ↦ (j : ℕ) < N₀).image
          Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.range N₀).card := Finset.card_le_card fun m hm ↦ by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    _ = N₀ := Finset.card_range N₀

private lemma card_orderEmbedding_not_forall_ge_le {d n N₀ : ℕ} (hd : 1 ≤ d) :
    ((Finset.univ : Finset (Fin d ↪o Fin n)).filter
        fun e : Fin d ↪o Fin n ↦ ¬ ∀ r : Fin d, N₀ ≤ (e r : ℕ)).card ≤
      N₀ * (n - 1).choose (d - 1) := by
  classical
  let J₀ : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter fun j : Fin n ↦ (j : ℕ) < N₀
  let F : Fin n → Finset (Fin d ↪o Fin n) :=
    fun j ↦ Finset.univ.filter fun e : Fin d ↪o Fin n ↦ j ∈ Finset.univ.image e
  have hsub : ((Finset.univ : Finset (Fin d ↪o Fin n)).filter
      fun e : Fin d ↪o Fin n ↦ ¬ ∀ r : Fin d, N₀ ≤ (e r : ℕ)) ⊆ J₀.biUnion F :=
    fun e he ↦ by
      have hnot := (Finset.mem_filter.mp he).2
      push Not at hnot
      obtain ⟨r, hr⟩ := hnot
      refine Finset.mem_biUnion.mpr ⟨e r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, Finset.mem_image_of_mem e (Finset.mem_univ r)⟩
  calc ((Finset.univ : Finset (Fin d ↪o Fin n)).filter
          fun e : Fin d ↪o Fin n ↦ ¬ ∀ r : Fin d, N₀ ≤ (e r : ℕ)).card
      ≤ (J₀.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ J₀, (F j).card := Finset.card_biUnion_le
    _ = ∑ _j ∈ J₀, (n - 1).choose (d - 1) :=
        Finset.sum_congr rfl fun j _ ↦ card_orderEmbedding_mem_range hd j
    _ = J₀.card * (n - 1).choose (d - 1) := by simp
    _ ≤ N₀ * (n - 1).choose (d - 1) := Nat.mul_le_mul_right _ (card_filter_lt_fin_le n N₀)

/-- **Finite-Prefix Perturbation Bound for `empiricalUStat`**: if two degree-`d` kernels
`k₁, k₂ : (Fin d → S) → ℝ` are bounded in absolute value by `M ≥ 0` and satisfy
`|k₁ (y ∘ e) - k₂ (z ∘ e)| ≤ b (z ∘ e)` for a nonnegative envelope `b ≥ 0` whenever every index of
`e : Fin d ↪o Fin n` satisfies `N₀ ≤ (e r : ℕ)`, then for `1 ≤ d ≤ n`,
`|empiricalUStat d k₁ y - empiricalUStat d k₂ z| ≤ 2 * M * N₀ * d / n + empiricalUStat d b z`. -/
theorem abs_empiricalUStat_sub_le_of_tail {S : Type*} {d n N₀ : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {M : ℝ} (hM : 0 ≤ M) (k₁ k₂ b : (Fin d → S) → ℝ)
    (hk₁ : ∀ t, |k₁ t| ≤ M) (hk₂ : ∀ t, |k₂ t| ≤ M) (hb : ∀ t, 0 ≤ b t)
    (y z : Fin n → S)
    (htail : ∀ e : Fin d ↪o Fin n,
      (∀ r : Fin d, N₀ ≤ (e r : ℕ)) → |k₁ (y ∘ e) - k₂ (z ∘ e)| ≤ b (z ∘ e)) :
    |empiricalUStat d k₁ y - empiricalUStat d k₂ z| ≤
      2 * M * (N₀ : ℝ) * (d : ℝ) / (n : ℝ) + empiricalUStat d b z := by
  classical
  have hchoose_pos : (0 : ℝ) < n.choose d := Nat.cast_pos.mpr (Nat.choose_pos hdn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hd hdn)
  -- Step 1: Bound each tuple difference by `2 * M` on prefix-hitting embeddings plus `b (z ∘ e)`.
  let bad : Finset (Fin d ↪o Fin n) :=
    Finset.univ.filter fun e : Fin d ↪o Fin n ↦ ¬ ∀ r : Fin d, N₀ ≤ (e r : ℕ)
  have hterm : ∀ e : Fin d ↪o Fin n,
      |k₁ (y ∘ e) - k₂ (z ∘ e)| ≤ (if e ∈ bad then 2 * M else 0) + b (z ∘ e) := fun e ↦ by
    by_cases hbad : e ∈ bad
    · rw [ite_eq_left hbad]
      have h12 : |k₁ (y ∘ e) - k₂ (z ∘ e)| ≤ 2 * M := by
        calc |k₁ (y ∘ e) - k₂ (z ∘ e)|
            ≤ |k₁ (y ∘ e)| + |k₂ (z ∘ e)| := abs_sub _ _
          _ ≤ M + M := add_le_add (hk₁ _) (hk₂ _)
          _ = 2 * M := (two_mul M).symm
      linarith [hb (z ∘ e)]
    · rw [ite_eq_right hbad, zero_add]
      have hgood : ∀ r : Fin d, N₀ ≤ (e r : ℕ) :=
        not_not.mp fun hnot ↦ hbad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
      exact htail e hgood
  -- Step 2: Count prefix-hitting embeddings and normalize by `binom n d`.
  have hsum_bad : (∑ e : Fin d ↪o Fin n, (if e ∈ bad then (2 * M : ℝ) else 0)) ≤
      2 * M * ((N₀ : ℝ) * ((n - 1).choose (d - 1) : ℝ)) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (bad.card : ℝ) ≤ (N₀ : ℝ) * ((n - 1).choose (d - 1) : ℝ) := by
      exact_mod_cast card_orderEmbedding_not_forall_ge_le (d := d) (n := n) (N₀ := N₀) hd
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  have hident : ((n.choose d : ℝ)⁻¹) * (2 * M * ((N₀ : ℝ) * ((n - 1).choose (d - 1) : ℝ))) =
      2 * M * (N₀ : ℝ) * (d : ℝ) / (n : ℝ) := by
    have hmul : (d : ℝ) * (n.choose d : ℝ) = (n : ℝ) * ((n - 1).choose (d - 1) : ℝ) := by
      exact_mod_cast mul_choose_eq_mul_choose_pred hd
    rw [inv_mul_eq_div, div_eq_div_iff hchoose_pos.ne' hn_pos.ne']
    calc 2 * M * ((N₀ : ℝ) * ((n - 1).choose (d - 1) : ℝ)) * (n : ℝ)
        = 2 * M * (N₀ : ℝ) * ((n : ℝ) * ((n - 1).choose (d - 1) : ℝ)) := by ring
      _ = 2 * M * (N₀ : ℝ) * ((d : ℝ) * (n.choose d : ℝ)) := by rw [← hmul]
      _ = 2 * M * (N₀ : ℝ) * (d : ℝ) * (n.choose d : ℝ) := by ring
  -- Step 3: Combine the triangle inequality with the prefix count and tail envelope.
  rw [empiricalUStat_def, empiricalUStat_def, empiricalUStat_def, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hchoose_pos), ← Finset.sum_sub_distrib]
  calc ((n.choose d : ℝ)⁻¹) * |∑ e : Fin d ↪o Fin n, (k₁ (y ∘ e) - k₂ (z ∘ e))|
      ≤ ((n.choose d : ℝ)⁻¹) * ∑ e : Fin d ↪o Fin n, |k₁ (y ∘ e) - k₂ (z ∘ e)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr hchoose_pos).le
    _ ≤ ((n.choose d : ℝ)⁻¹) *
          ∑ e : Fin d ↪o Fin n, ((if e ∈ bad then 2 * M else 0) + b (z ∘ e)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ hterm e)
          (inv_pos.mpr hchoose_pos).le
    _ = ((n.choose d : ℝ)⁻¹) * (∑ e : Fin d ↪o Fin n, (if e ∈ bad then 2 * M else 0)) +
          ((n.choose d : ℝ)⁻¹) * ∑ e : Fin d ↪o Fin n, b (z ∘ e) := by
        rw [Finset.sum_add_distrib, mul_add]
    _ ≤ ((n.choose d : ℝ)⁻¹) * (2 * M * ((N₀ : ℝ) * ((n - 1).choose (d - 1) : ℝ))) +
          ((n.choose d : ℝ)⁻¹) * ∑ e : Fin d ↪o Fin n, b (z ∘ e) := by
        gcongr
    _ = 2 * M * (N₀ : ℝ) * (d : ℝ) / (n : ℝ) +
          ((n.choose d : ℝ)⁻¹) * ∑ e : Fin d ↪o Fin n, b (z ∘ e) := by
        rw [hident]

end TailPerturbation

section StrongLaw

private lemma isProbabilityMeasure_of_map_eq {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure S}
    {X : Ω → S} (hMeas : Measurable X) (hIdent : μ.map X = ν) :
    IsProbabilityMeasure ν :=
  hIdent ▸ (Measure.isProbabilityMeasure_map_iff hMeas.aemeasurable).mpr inferInstance

/-- Any injective `d`-tuple `f : Fin d → ℕ` of indices from an i.i.d. sequence `X : ℕ → Ω → S` with
marginal law `ν` induces a measure-preserving map into the product measure
`Measure.pi (fun _ : Fin d ↦ ν)`. -/
theorem measurePreserving_tuple_of_iid {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} {ν : Measure S} {d : ℕ} {X : ℕ → Ω → S}
    (hIndep : iIndepFun X μ) (hMeas : ∀ i, Measurable (X i))
    (hIdent : ∀ i, μ.map (X i) = ν) {f : Fin d → ℕ} (hf : Function.Injective f) :
    MeasurePreserving (fun ω (k : Fin d) ↦ X (f k) ω) μ (Measure.pi fun _ : Fin d ↦ ν) where
  measurable := measurable_pi_iff.mpr fun k ↦ hMeas (f k)
  map_eq := by
    simpa only [hIdent] using
      (hIndep.precomp hf).map_fun_eq_pi_map fun k ↦ (hMeas (f k)).aemeasurable

/-- **$O(n^{-2})$ Fourth-Moment Markov Tail Bound along an i.i.d. Sequence**: for `1 ≤ d ≤ n`,
an i.i.d. sequence `X : ℕ → Ω → S` with marginal law `ν`, a measurable kernel
`h : (Fin d → S) → ℝ` in $L^4(\nu^{\otimes d})$, and `0 < ε`,
`μ.real {ω | ε ≤ |empiricalUStat d h (fun i : Fin n ↦ X i ω) - θ|} ≤`
`(7 * d ^ 6 * ∫ y, (h y - θ) ^ 4 ∂ν^{\otimes d}) / (n ^ 2 * ε ^ 4)`. -/
theorem measureReal_abs_empiricalUStat_sub_ge_le_of_iid {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure S}
    {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) {X : ℕ → Ω → S}
    (hIndep : iIndepFun X μ) (hMeas : ∀ i, Measurable (X i))
    (hIdent : ∀ i, μ.map (X i) = ν)
    {h : (Fin d → S) → ℝ} (hh_meas : Measurable h)
    (hh4 : MemLp h 4 (Measure.pi fun _ : Fin d ↦ ν)) {ε : ℝ} (hε : 0 < ε) :
    let θ := ∫ y, h y ∂(Measure.pi fun _ : Fin d ↦ ν)
    μ.real {ω | ε ≤ |empiricalUStat d h (fun i : Fin n ↦ X i ω) - θ|} ≤
      (7 * (d : ℝ) ^ 6 * ∫ y, (h y - θ) ^ 4 ∂(Measure.pi fun _ : Fin d ↦ ν)) /
        ((n : ℝ) ^ 2 * ε ^ 4) := by
  intro θ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_of_map_eq (hMeas 0) (hIdent 0)
  have hmp (e : Fin d ↪o Fin n) :
      MeasurePreserving (fun ω (i : Fin d) ↦ X (e i) ω) μ (Measure.pi fun _ : Fin d ↦ ν) :=
    measurePreserving_tuple_of_iid hIndep hMeas hIdent (Fin.val_injective.comp e.injective)
  have hint {g : (Fin d → S) → ℝ} (e : Fin d ↪o Fin n)
      (hg : AEStronglyMeasurable g (Measure.pi fun _ : Fin d ↦ ν)) :
      ∫ ω, g (fun i ↦ X (e i) ω) ∂μ = ∫ y, g y ∂(Measure.pi fun _ : Fin d ↦ ν) := by
    rw [← (hmp e).map_eq,
      integral_map (hmp e).measurable.aemeasurable ((hmp e).map_eq.symm ▸ hg)]
  exact measureReal_abs_empiricalUStat_sub_ge_le_seven hd hdn
    (X := fun i : Fin n ↦ X i) (fun i ↦ hMeas i) (hIndep.precomp Fin.val_injective)
    hh_meas
    (fun e ↦ show MemLp (fun ω ↦ h fun i ↦ X (e i) ω) 4 μ from hh4.comp_measurePreserving (hmp e))
    (fun e ↦ hint e hh_meas.aestronglyMeasurable)
    hε
    (fun e ↦ (hint e ((hh_meas.sub measurable_const).pow_const 4).aestronglyMeasurable).le)

/-- **Strong Law of Large Numbers for $L^4$ $U$-Statistics**: for `1 ≤ d`, an i.i.d. sequence
`X : ℕ → Ω → S` with marginal law `ν`, and a measurable kernel `h : (Fin d → S) → ℝ` satisfying
`MemLp h 4 (Measure.pi fun _ : Fin d ↦ ν)`,
`empiricalUStat d h (fun i : Fin n ↦ X i ω) → ∫ y, h y ∂Measure.pi (fun _ : Fin d ↦ ν)`
almost surely as `n → ∞`. -/
theorem tendsto_empiricalUStat_ae_of_memLp_four {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure S}
    {d : ℕ} (hd : 1 ≤ d) {X : ℕ → Ω → S}
    (hIndep : iIndepFun X μ) (hMeas : ∀ i, Measurable (X i))
    (hIdent : ∀ i, μ.map (X i) = ν)
    {h : (Fin d → S) → ℝ} (hh_meas : Measurable h)
    (hh4 : MemLp h 4 (Measure.pi fun _ : Fin d ↦ ν)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ empiricalUStat d h (fun i : Fin n ↦ X i ω)) atTop
      (𝓝 (∫ y, h y ∂(Measure.pi fun _ : Fin d ↦ ν))) := by
  have : IsProbabilityMeasure ν := isProbabilityMeasure_of_map_eq (hMeas 0) (hIdent 0)
  let πν : Measure (Fin d → S) := Measure.pi fun _ : Fin d ↦ ν
  let θ : ℝ := ∫ y, h y ∂πν
  let M₄ : ℝ := ∫ y, (h y - θ) ^ 4 ∂πν
  -- Step 1: Fix `ε > 0`, bound deviation probabilities, and apply Borel–Cantelli.
  have hbc : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      |empiricalUStat d h (fun i : Fin n ↦ X i ω) - θ| < ε := by
    intro ε hε
    let E : ℕ → Set Ω := fun n ↦ {ω | ε ≤ |empiricalUStat d h (fun i : Fin n ↦ X i ω) - θ|}
    let C : ℝ := (7 * (d : ℝ) ^ 6 * M₄) / ε ^ 4
    have hC_nonneg : 0 ≤ C :=
      div_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity))
        (by positivity)
    have hE_bound : ∀ n : ℕ, d ≤ n → μ.real (E n) ≤ C * ((n : ℝ) ^ 2)⁻¹ := by
      intro n hdn
      have hreal := measureReal_abs_empiricalUStat_sub_ge_le_of_iid hd hdn hIndep hMeas hIdent
        hh_meas hh4 hε
      have hrew : (7 * (d : ℝ) ^ 6 * M₄) / ((n : ℝ) ^ 2 * ε ^ 4) = C * ((n : ℝ) ^ 2)⁻¹ := by
        dsimp [C]; ring
      exact hreal.trans_eq hrew
    let g : ℕ → ℝ := fun n ↦ if n < d then 1 else C * ((n : ℝ) ^ 2)⁻¹
    have hg_nonneg : ∀ n, 0 ≤ g n := fun n ↦ by
      dsimp only [g]
      split_ifs
      · exact zero_le_one
      · exact mul_nonneg hC_nonneg (by positivity)
    have hg_summable : Summable g := by
      rw [← summable_nat_add_iff d]
      have htail_sum : Summable (fun k : ℕ ↦ C * (((k + d : ℕ) : ℝ) ^ 2)⁻¹) :=
        ((Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective
          (fun a b hab ↦ by omega)).mul_left C
      refine htail_sum.congr fun k ↦ ?_
      have hnot : ¬ (k + d < d) := by omega
      simp [g, hnot]
    have hE_le : ∀ n, μ (E n) ≤ ENNReal.ofReal (g n) := by
      intro n
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E n))]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hn : n < d
      · simp only [g, hn, ↓reduceIte]
        exact measureReal_le_one
      · simp only [g, hn, ↓reduceIte]
        exact hE_bound n (not_lt.mp hn)
    have htsum_ne_top : (∑' n : ℕ, μ (E n)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hE_le)
      rw [← ENNReal.ofReal_tsum_of_nonneg hg_nonneg hg_summable]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem htsum_ne_top] with ω hω
    exact hω.mono fun n hn ↦ lt_of_not_ge hn
  -- Step 2: Intersect full-measure events along `εₘ = (m + 1)⁻¹` to obtain a.s. convergence.
  have hseq : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      |empiricalUStat d h (fun i : Fin n ↦ X i ω) - θ| < ((m : ℝ) + 1)⁻¹ :=
    fun m ↦ hbc (((m : ℝ) + 1)⁻¹) (by positivity)
  rw [← ae_all_iff] at hseq
  filter_upwards [hseq] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω m)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  exact (hN n hn).trans (by simpa only [one_div] using hm)

/-- **Strong Law of Large Numbers for Bounded $U$-Statistics**: for `1 ≤ d`, an i.i.d. sequence
`X : ℕ → Ω → S` with marginal law `ν`, and a measurable kernel `h : (Fin d → S) → ℝ` bounded in
absolute value by `M` (`∀ y, |h y| ≤ M`),
`empiricalUStat d h (fun i : Fin n ↦ X i ω) → ∫ y, h y ∂Measure.pi (fun _ : Fin d ↦ ν)`
almost surely as `n → ∞`. -/
theorem tendsto_empiricalUStat_ae {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure S}
    {d : ℕ} (hd : 1 ≤ d) {X : ℕ → Ω → S}
    (hIndep : iIndepFun X μ) (hMeas : ∀ i, Measurable (X i))
    (hIdent : ∀ i, μ.map (X i) = ν)
    {h : (Fin d → S) → ℝ} (hh_meas : Measurable h) {M : ℝ} (hh_bdd : ∀ y, |h y| ≤ M) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ empiricalUStat d h (fun i : Fin n ↦ X i ω)) atTop
      (𝓝 (∫ y, h y ∂(Measure.pi fun _ : Fin d ↦ ν))) := by
  have : IsProbabilityMeasure ν := isProbabilityMeasure_of_map_eq (hMeas 0) (hIdent 0)
  have hh4 : MemLp h 4 (Measure.pi fun _ : Fin d ↦ ν) :=
    MemLp.of_bound hh_meas.aestronglyMeasurable M
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hh_bdd y)
  exact tendsto_empiricalUStat_ae_of_memLp_four hd hIndep hMeas hIdent hh_meas hh4

/-- **Strong Law of Large Numbers for Symmetric `orderedUStatistic`**: for `1 ≤ d`, an i.i.d.
sequence `X : ℕ → Ω → S` with marginal law `ν`, and a symmetric measurable kernel
`h : (Fin d → S) → ℝ` (`IsSymmetricKernel h`) satisfying `MemLp h 4 (Measure.pi fun _ : Fin d ↦ ν)`,
`orderedUStatistic h (fun i : Fin n ↦ X i ω) → ∫ y, h y ∂Measure.pi (fun _ : Fin d ↦ ν)`
almost surely as `n → ∞`. -/
theorem tendsto_orderedUStatistic_ae {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure S}
    {d : ℕ} (hd : 1 ≤ d) {X : ℕ → Ω → S}
    (hIndep : iIndepFun X μ) (hMeas : ∀ i, Measurable (X i))
    (hIdent : ∀ i, μ.map (X i) = ν)
    {h : (Fin d → S) → ℝ} (hh_symm : IsSymmetricKernel h) (hh_meas : Measurable h)
    (hh4 : MemLp h 4 (Measure.pi fun _ : Fin d ↦ ν)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ orderedUStatistic h (fun i : Fin n ↦ X i ω)) atTop
      (𝓝 (∫ y, h y ∂(Measure.pi fun _ : Fin d ↦ ν))) := by
  simp_rw [← empiricalUStat_eq_orderedUStatistic hh_symm]
  exact tendsto_empiricalUStat_ae_of_memLp_four hd hIndep hMeas hIdent hh_meas hh4

end StrongLaw

end PaperLib.ProbabilityTheory

end
