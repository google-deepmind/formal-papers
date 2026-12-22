/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.ContinuousMixing

import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Product Measure Perturbations, Distinguishing Statistics, and CTMC Decay Rates

This module develops three reusable tools for continuous-time Markov chain mixing and cutoff:

1. **Miller–Peres product perturbation lemma**: bounds on the total-variation distance between a
   randomized-window perturbation `perturbProdMeasure m φ ν` of a finite product distribution
   `prodMeasureVec ν` and `prodMeasureVec ν` itself via the Pearson $\chi^2$-divergence and
   the Rademacher product specialization `four_mul_tvDistVec_sq_perturbBoolProd_le`.
2. **Distinguishing statistic total-variation lower bound** (Levin–Peres–Wilmer Proposition 7.9):
   expectation-gap and variance lower bounds `tvDistVec_ge_one_sub_of_expect_gap_var` and
   `tvDistVec_ge_one_sub_eight_mul_max_var_div` using finite-space expectation `vecExpect` and
   variance `vecVar`.
3. **Continuous-time total-variation decay rate**: submultiplicativity
   `Matrix.ctmcMaxTvDist_add_le_two_mul`, nontrivial exponential lower bounds excluding degeneracy,
   and asymptotic decay rate `Matrix.ctmcTvDecayRate` with iterate-bound comparison
   `Matrix.le_ctmcTvDecayRate_of_iterate_bound`.

## Main declarations

* `ProbabilityTheory.prodMeasureVec`, `ProbabilityTheory.perturbProdMeasure`,
  `ProbabilityTheory.isProbDist_prodMeasureVec`,
  `ProbabilityTheory.isProbDist_perturbProdMeasure`,
  `ProbabilityTheory.four_mul_tvDistVec_sq_le_chiSq`,
  `ProbabilityTheory.four_mul_tvDistVec_sq_perturbProdMeasure_le`,
  `ProbabilityTheory.rademacherBias`,
  `ProbabilityTheory.four_mul_tvDistVec_sq_perturbBoolProd_le`.
* `ProbabilityTheory.vecExpect`, `ProbabilityTheory.vecVar`,
  `ProbabilityTheory.tvDistVec_ge_one_sub_of_expect_gap_var`,
  `ProbabilityTheory.tvDistVec_ge_one_sub_eight_mul_max_var_div`.
* `Matrix.ctmcMaxTvDist_add_le_two_mul`, `Matrix.ctmcMaxTvDist_pos_of_nontrivial`,
  `Matrix.ctmcTvDecayRate`, `Matrix.le_ctmcTvDecayRate_of_iterate_bound`.

## References

* Hong-Quan Tran, *Cutoff for the Glauber-Exclusion process in the full high-temperature regime:
  an information percolation approach*, arXiv:2310.15810 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped BigOperators Matrix Topology
open Filter Finset

namespace ProbabilityTheory

/-! ### 1. Miller–Peres product perturbation lemma -/

section ProductPerturbation

/-- Independent finite product distribution `∏ i, ν i (x i)` on `(i : ι) → α i`. -/
def prodMeasureVec {ι : Type*} [Fintype ι] {α : ι → Type*}
    (ν : (i : ι) → α i → ℝ) (x : (i : ι) → α i) : ℝ :=
  ∏ i : ι, ν i (x i)

/-- Definitional unfolding of `ProbabilityTheory.prodMeasureVec`. -/
lemma prodMeasureVec_def {ι : Type*} [Fintype ι] {α : ι → Type*} (ν : (i : ι) → α i → ℝ) :
    prodMeasureVec ν = fun x ↦ ∏ i : ι, ν i (x i) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.prodMeasureVec`. -/
@[simp, grind =]
lemma prodMeasureVec_apply {ι : Type*} [Fintype ι] {α : ι → Type*}
    (ν : (i : ι) → α i → ℝ) (x : (i : ι) → α i) :
    prodMeasureVec ν x = ∏ i : ι, ν i (x i) := rfl

/-- Nonnegativity of `ProbabilityTheory.prodMeasureVec` when each factor is nonnegative. -/
lemma prodMeasureVec_nonneg {ι : Type*} [Fintype ι] {α : ι → Type*} {ν : (i : ι) → α i → ℝ}
    (hν : ∀ i a, 0 ≤ ν i a) (x : (i : ι) → α i) : 0 ≤ prodMeasureVec ν x :=
  Finset.prod_nonneg fun i _ ↦ hν i (x i)

/-- Strict positivity of `ProbabilityTheory.prodMeasureVec` when each factor is positive. -/
lemma prodMeasureVec_pos {ι : Type*} [Fintype ι] {α : ι → Type*} {ν : (i : ι) → α i → ℝ}
    (hν : ∀ i a, 0 < ν i a) (x : (i : ι) → α i) : 0 < prodMeasureVec ν x :=
  Finset.prod_pos fun i _ ↦ hν i (x i)

/-- Total mass of `ProbabilityTheory.prodMeasureVec` equals `1` when each factor is a probability
distribution. -/
lemma sum_prodMeasureVec {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] {ν : (i : ι) → α i → ℝ} (hν : ∀ i, IsProbDist (ν i)) :
    ∑ x : (i : ι) → α i, prodMeasureVec ν x = 1 := by
  simp only [prodMeasureVec_apply, ← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ ↦ (hν i).sum_eq_one

/-- `ProbabilityTheory.prodMeasureVec ν` is a probability distribution when each `ν i` is one. -/
theorem isProbDist_prodMeasureVec {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] {ν : (i : ι) → α i → ℝ} (hν : ∀ i, IsProbDist (ν i)) :
    IsProbDist (prodMeasureVec ν) :=
  ⟨fun x ↦ prodMeasureVec_nonneg (fun i ↦ (hν i).nonneg) x, sum_prodMeasureVec hν⟩

/-- Product measure perturbed on a random subset `S : Finset ι` chosen with law `m`:
conditional on `S`, coordinates in `S` have joint law `φ S` and coordinates in `univ \ S` are
sampled independently from `ν`. -/
def perturbProdMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (m : Finset ι → ℝ) (φ : (S : Finset ι) → ((i : S) → α i) → ℝ)
    (ν : (i : ι) → α i → ℝ) (x : (i : ι) → α i) : ℝ :=
  ∑ S : Finset ι, m S * φ S (fun i : S ↦ x i) * ∏ i ∈ Finset.univ \ S, ν i (x i)

/-- Definitional unfolding of `ProbabilityTheory.perturbProdMeasure`. -/
lemma perturbProdMeasure_def {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (m : Finset ι → ℝ) (φ : (S : Finset ι) → ((i : S) → α i) → ℝ)
    (ν : (i : ι) → α i → ℝ) :
    perturbProdMeasure m φ ν = fun x ↦
      ∑ S : Finset ι, m S * φ S (fun i : S ↦ x i) * ∏ i ∈ Finset.univ \ S, ν i (x i) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.perturbProdMeasure`. -/
@[simp, grind =]
lemma perturbProdMeasure_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (m : Finset ι → ℝ) (φ : (S : Finset ι) → ((i : S) → α i) → ℝ)
    (ν : (i : ι) → α i → ℝ) (x : (i : ι) → α i) :
    perturbProdMeasure m φ ν x =
      ∑ S : Finset ι, m S * φ S (fun i : S ↦ x i) * ∏ i ∈ Finset.univ \ S, ν i (x i) := rfl

private def piSplitFinsetEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → Type*)
    (S : Finset ι) :
    ((i : ι) → α i) ≃ ((i : S) → α i) × ((i : ↥(Finset.univ \ S)) → α i) where
  toFun x := (fun i ↦ x i.val, fun i ↦ x i.val)
  invFun p i := if hi : i ∈ S then p.1 ⟨i, hi⟩ else
    p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
  left_inv x := by ext i; dsimp only; split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    ext ⟨i, hi⟩
    · simp [hi]
    · have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
      simp [hni]

private lemma sum_perturb_fixed_subset {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (S : Finset ι) {φ : ((i : S) → α i) → ℝ} (hφ : IsProbDist φ)
    {ν : (i : ι) → α i → ℝ} (hν : ∀ i, IsProbDist (ν i)) :
    ∑ x : (i : ι) → α i, φ (fun i : S ↦ x i) * ∏ i ∈ Finset.univ \ S, ν i (x i) = 1 := by
  rw [← (piSplitFinsetEquiv α S).symm.sum_comp, Fintype.sum_prod_type]
  have hterm (p₁ : (i : S) → α i) (p₂ : (i : ↥(Finset.univ \ S)) → α i) :
      φ (fun i : S ↦ (piSplitFinsetEquiv α S).symm (p₁, p₂) i) *
          ∏ i ∈ Finset.univ \ S, ν i ((piSplitFinsetEquiv α S).symm (p₁, p₂) i) =
        φ p₁ * ∏ i : ↥(Finset.univ \ S), ν i.val (p₂ i) := by
    have h1 : (fun i : S ↦ (piSplitFinsetEquiv α S).symm (p₁, p₂) i) = p₁ := by
      ext ⟨i, hi⟩; simp [piSplitFinsetEquiv, hi]
    have h2 : ∏ i ∈ Finset.univ \ S, ν i ((piSplitFinsetEquiv α S).symm (p₁, p₂) i) =
        ∏ i : ↥(Finset.univ \ S), ν i.val (p₂ i) := by
      rw [← Finset.prod_coe_sort (Finset.univ \ S)]
      refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
      simp [piSplitFinsetEquiv, (Finset.mem_sdiff.mp hi).2]
    rw [h1, h2]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, hφ.sum_eq_one, one_mul, ← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ ↦ (hν i.val).sum_eq_one

/-- `ProbabilityTheory.perturbProdMeasure m φ ν` is a probability distribution whenever `m`,
every `φ S`, and every `ν i` are probability distributions. -/
theorem isProbDist_perturbProdMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] {m : Finset ι → ℝ} (hm : IsProbDist m)
    {φ : (S : Finset ι) → ((i : S) → α i) → ℝ} (hφ : ∀ S, IsProbDist (φ S))
    {ν : (i : ι) → α i → ℝ} (hν : ∀ i, IsProbDist (ν i)) :
    IsProbDist (perturbProdMeasure m φ ν) := by
  refine ⟨fun x ↦ Finset.sum_nonneg fun S _ ↦ mul_nonneg
    (mul_nonneg (hm.nonneg S) ((hφ S).nonneg _))
    (Finset.prod_nonneg fun i _ ↦ (hν i).nonneg _), ?_⟩
  simp only [perturbProdMeasure_apply]; rw [Finset.sum_comm]
  have hS (S : Finset ι) : ∑ x : (i : ι) → α i,
      m S * φ S (fun i : S ↦ x i) * ∏ i ∈ Finset.univ \ S, ν i (x i) = m S := by
    simp_rw [mul_assoc, ← Finset.mul_sum, sum_perturb_fixed_subset S (hφ S) hν, mul_one]
  simp_rw [hS, hm.sum_eq_one]

/-- Cauchy–Schwarz bound between total-variation distance and Pearson $\chi^2$-divergence on a
finite state space with strictly positive reference measure `ν`. -/
theorem four_mul_tvDistVec_sq_le_chiSq {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) {ν : Ω → ℝ}
    (hν : IsProbDist ν) (hν_pos : ∀ x, 0 < ν x) :
    4 * tvDistVec μ ν ^ 2 ≤ ∑ x : Ω, (μ x / ν x - 1) ^ 2 * ν x := by
  have htv : 2 * tvDistVec μ ν = ∑ x : Ω, √(ν x) * (|μ x / ν x - 1| * √(ν x)) := by
    rw [tvDistVec_apply, show 2 * ((1 / 2 : ℝ) * ∑ x : Ω, |μ x - ν x|) = ∑ x : Ω, |μ x - ν x|
      by ring]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx : ν x ≠ 0 := (hν_pos x).ne'
    calc |μ x - ν x| = |(μ x / ν x - 1) * ν x| := by congr 1; field_simp [hx]
      _ = |μ x / ν x - 1| * ν x := by rw [abs_mul, abs_of_pos (hν_pos x)]
      _ = √(ν x) * (|μ x / ν x - 1| * √(ν x)) := by
          rw [mul_left_comm, Real.mul_self_sqrt (hν_pos x).le, mul_comm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω)
    (fun x ↦ √(ν x)) (fun x ↦ |μ x / ν x - 1| * √(ν x))
  have h1 : ∑ x : Ω, (√(ν x)) ^ 2 = 1 := by simp_rw [Real.sq_sqrt (hν.nonneg _), hν.sum_eq_one]
  have h2 : ∑ x : Ω, (|μ x / ν x - 1| * √(ν x)) ^ 2 = ∑ x : Ω, (μ x / ν x - 1) ^ 2 * ν x :=
    Finset.sum_congr rfl fun x _ ↦ by rw [mul_pow, sq_abs, Real.sq_sqrt (hν.nonneg x)]
  rw [h1, one_mul, h2, ← htv, mul_pow] at hcs; norm_num at hcs ⊢; exact hcs

/-- Identity expressing Pearson $\chi^2$-divergence as the second likelihood-ratio moment minus
`1` when both `μ` and `ν` sum to `1` and `ν` is nowhere zero. -/
lemma chiSq_eq_sum_sq_div_sub_one {Ω : Type*} [Fintype Ω] {μ ν : Ω → ℝ}
    (hμ_sum : ∑ x : Ω, μ x = 1) (hν_sum : ∑ x : Ω, ν x = 1) (hν_ne : ∀ x, ν x ≠ 0) :
    ∑ x : Ω, (μ x / ν x - 1) ^ 2 * ν x = (∑ x : Ω, μ x ^ 2 / ν x) - 1 := by
  have hterm (x : Ω) : (μ x / ν x - 1) ^ 2 * ν x = μ x ^ 2 / ν x - 2 * μ x + ν x := by
    have hx := hν_ne x; field_simp [hx]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hμ_sum, hν_sum]
  ring

private def piSplitFourEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → Type*)
    (S₁ S₂ : Finset ι) :
    ((i : ι) → α i) ≃
      ((i : ↥(S₁ ∩ S₂)) → α i) × ((i : ↥(S₁ \ S₂)) → α i) ×
        ((i : ↥(S₂ \ S₁)) → α i) × ((i : ↥(Finset.univ \ (S₁ ∪ S₂))) → α i) where
  toFun x := (fun i ↦ x i.val, fun i ↦ x i.val, fun i ↦ x i.val, fun i ↦ x i.val)
  invFun p i :=
    if h12 : i ∈ S₁ ∩ S₂ then p.1 ⟨i, h12⟩
    else if h1 : i ∈ S₁ \ S₂ then p.2.1 ⟨i, h1⟩
    else if h2 : i ∈ S₂ \ S₁ then p.2.2.1 ⟨i, h2⟩
    else p.2.2.2 ⟨i, by
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
        true_and] at h12 h1 h2 ⊢
      tauto⟩
  left_inv x := by ext i; dsimp only; split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨p1, p2, p3, p4⟩
    ext ⟨i, hi⟩
    · simp [hi]
    · have h12 : i ∉ S₁ ∩ S₂ := fun h ↦ (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp h).2
      simp [h12, hi]
    · have h12 : i ∉ S₁ ∩ S₂ := fun h ↦ (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp h).1
      have h1 : i ∉ S₁ \ S₂ := fun h ↦ (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp h).1
      simp [h12, h1, hi]
    · have h12 : i ∉ S₁ ∩ S₂ := fun h ↦
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ (Finset.mem_inter.mp h).1)
      have h1 : i ∉ S₁ \ S₂ := fun h ↦
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1)
      have h2 : i ∉ S₂ \ S₁ := fun h ↦
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1)
      simp [h12, h1, h2]

private def piSplitInterEquiv {ι : Type*} [DecidableEq ι] (α : ι → Type*) (S₁ S₂ : Finset ι) :
    ((i : S₁) → α i) ≃ ((i : ↥(S₁ ∩ S₂)) → α i) × ((i : ↥(S₁ \ S₂)) → α i) where
  toFun y := (fun i ↦ y ⟨i.val, (Finset.mem_inter.mp i.property).1⟩,
    fun i ↦ y ⟨i.val, (Finset.mem_sdiff.mp i.property).1⟩)
  invFun p i := if h : i.val ∈ S₂ then p.1 ⟨i.val, Finset.mem_inter.mpr ⟨i.property, h⟩⟩
    else p.2 ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, h⟩⟩
  left_inv y := by ext ⟨i, hi⟩; dsimp only; split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨p1, p2⟩; ext ⟨i, hi⟩
    · simp [(Finset.mem_inter.mp hi).2]
    · simp [(Finset.mem_sdiff.mp hi).2]

private lemma sum_prod_sdiff_eq_prod_inv_mul_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} {ν : (i : ι) → α i → ℝ} (hν_pos : ∀ i a, 0 < ν i a)
    (S₁ S₂ : Finset ι) (x : (i : ι) → α i) :
    (∏ i ∈ Finset.univ \ S₁, ν i (x i)) * (∏ i ∈ Finset.univ \ S₂, ν i (x i)) /
        prodMeasureVec ν x =
      (∏ i ∈ S₁ ∩ S₂, (ν i (x i))⁻¹) * (∏ i ∈ Finset.univ \ (S₁ ∪ S₂), ν i (x i)) := by
  have hpart1 : Finset.univ \ S₁ = (S₂ \ S₁) ∪ (Finset.univ \ (S₁ ∪ S₂)) := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]; tauto
  have hdisj1 : Disjoint (S₂ \ S₁) (Finset.univ \ (S₁ ∪ S₂)) := Finset.disjoint_left.mpr
    fun i h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp h1).1)
  have hpart2 : Finset.univ \ S₂ = (S₁ \ S₂) ∪ (Finset.univ \ (S₁ ∪ S₂)) := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]; tauto
  have hdisj2 : Disjoint (S₁ \ S₂) (Finset.univ \ (S₁ ∪ S₂)) := Finset.disjoint_left.mpr
    fun i h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp h1).1)
  have hpart_all : (Finset.univ : Finset ι) =
      (S₁ ∩ S₂) ∪ ((S₁ \ S₂) ∪ ((S₂ \ S₁) ∪ (Finset.univ \ (S₁ ∪ S₂)))) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, true_and]
    tauto
  have hdisj_3 : Disjoint (S₁ \ S₂) ((S₂ \ S₁) ∪ (Finset.univ \ (S₁ ∪ S₂))) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and] at h1 h2; tauto
  have hdisj_all : Disjoint (S₁ ∩ S₂) ((S₁ \ S₂) ∪ ((S₂ \ S₁) ∪ (Finset.univ \ (S₁ ∪ S₂)))) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
        true_and] at h1 h2; tauto
  rw [hpart1, Finset.prod_union hdisj1, hpart2, Finset.prod_union hdisj2, prodMeasureVec_apply]
  nth_rw 3 [hpart_all]
  rw [Finset.prod_union hdisj_all, Finset.prod_union hdisj_3, Finset.prod_union hdisj1]
  have hne1 : ∏ i ∈ S₁ ∩ S₂, ν i (x i) ≠ 0 := (Finset.prod_pos fun i _ ↦ hν_pos i (x i)).ne'
  have hne2 : ∏ i ∈ S₁ \ S₂, ν i (x i) ≠ 0 := (Finset.prod_pos fun i _ ↦ hν_pos i (x i)).ne'
  have hne3 : ∏ i ∈ S₂ \ S₁, ν i (x i) ≠ 0 := (Finset.prod_pos fun i _ ↦ hν_pos i (x i)).ne'
  rw [Finset.prod_inv_distrib]; field_simp [hne1, hne2, hne3]

private lemma sum_overlap_compl_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (S₁ S₂ : Finset ι)
    {φ₁ : ((i : S₁) → α i) → ℝ} (hφ₁ : IsProbDist φ₁)
    {φ₂ : ((i : S₂) → α i) → ℝ} (hφ₂ : IsProbDist φ₂) {ν : (i : ι) → α i → ℝ}
    (hν : ∀ i, IsProbDist (ν i)) :
    ∑ x : (i : ι) → α i, φ₁ (fun i : S₁ ↦ x i) * φ₂ (fun i : S₂ ↦ x i) *
        ∏ i ∈ Finset.univ \ (S₁ ∪ S₂), ν i (x i) ≤ 1 := by
  rw [← (piSplitFourEquiv α S₁ S₂).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  let g₁ : ((i : ↥(S₁ ∩ S₂)) → α i) → ℝ := fun p₁ ↦
    ∑ p₂ : (i : ↥(S₁ \ S₂)) → α i, φ₁ ((piSplitInterEquiv α S₁ S₂).symm (p₁, p₂))
  let g₂ : ((i : ↥(S₁ ∩ S₂)) → α i) → ℝ := fun p₁ ↦
    ∑ p₃ : (i : ↥(S₂ \ S₁)) → α i,
      φ₂ ((piSplitInterEquiv α S₂ S₁).symm (fun i ↦ p₁ ⟨i.val, by
        have hi := Finset.mem_inter.mp i.property; exact Finset.mem_inter.mpr ⟨hi.2, hi.1⟩⟩, p₃))
  have hterm (p₁ : (i : ↥(S₁ ∩ S₂)) → α i) (p₂ : (i : ↥(S₁ \ S₂)) → α i)
      (p₃ : (i : ↥(S₂ \ S₁)) → α i) (p₄ : (i : ↥(Finset.univ \ (S₁ ∪ S₂))) → α i) :
      φ₁ (fun i : S₁ ↦ (piSplitFourEquiv α S₁ S₂).symm (p₁, p₂, p₃, p₄) i) *
          φ₂ (fun i : S₂ ↦ (piSplitFourEquiv α S₁ S₂).symm (p₁, p₂, p₃, p₄) i) *
          ∏ i ∈ Finset.univ \ (S₁ ∪ S₂),
            ν i ((piSplitFourEquiv α S₁ S₂).symm (p₁, p₂, p₃, p₄) i) =
        φ₁ ((piSplitInterEquiv α S₁ S₂).symm (p₁, p₂)) *
          φ₂ ((piSplitInterEquiv α S₂ S₁).symm (fun i ↦ p₁ ⟨i.val, by
            have hi := Finset.mem_inter.mp i.property; exact Finset.mem_inter.mpr ⟨hi.2, hi.1⟩⟩,
                p₃)) *
          ∏ i : ↥(Finset.univ \ (S₁ ∪ S₂)), ν i.val (p₄ i) := by
    have ha : (fun i : S₁ ↦ (piSplitFourEquiv α S₁ S₂).symm (p₁, p₂, p₃, p₄) i) =
        (piSplitInterEquiv α S₁ S₂).symm (p₁, p₂) := by
      ext ⟨i, hi⟩
      by_cases h2 : i ∈ S₂
      · simp [piSplitFourEquiv, piSplitInterEquiv, hi, h2]
      · simp [piSplitFourEquiv, piSplitInterEquiv, hi, h2]
    have hb : (fun i : S₂ ↦ (piSplitFourEquiv α S₁ S₂).symm (p₁, p₂, p₃, p₄) i) =
        (piSplitInterEquiv α S₂ S₁).symm (fun i ↦ p₁ ⟨i.val, by
          have hi := Finset.mem_inter.mp i.property; exact Finset.mem_inter.mpr ⟨hi.2, hi.1⟩⟩,
            p₃) := by
      ext ⟨i, hi⟩
      by_cases h1 : i ∈ S₁
      · simp [piSplitFourEquiv, piSplitInterEquiv, hi, h1]
      · simp [piSplitFourEquiv, piSplitInterEquiv, hi, h1]
    have hc : ∏ i ∈ Finset.univ \ (S₁ ∪ S₂),
        ν i ((piSplitFourEquiv α S₁ S₂).symm (p₁, p₂, p₃, p₄) i) =
        ∏ i : ↥(Finset.univ \ (S₁ ∪ S₂)), ν i.val (p₄ i) := by
      rw [← Finset.prod_coe_sort (Finset.univ \ (S₁ ∪ S₂))]
      refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
      have hu := (Finset.mem_sdiff.mp hi).2
      simp only [Finset.mem_union, not_or] at hu
      simp [piSplitFourEquiv, hu.1, hu.2]
    rw [ha, hb, hc]
  simp_rw [hterm, ← Finset.mul_sum]
  have hν_compl : ∑ p₄ : (i : ↥(Finset.univ \ (S₁ ∪ S₂))) → α i,
      ∏ i : ↥(Finset.univ \ (S₁ ∪ S₂)), ν i.val (p₄ i) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ ↦ (hν i.val).sum_eq_one
  simp_rw [hν_compl, mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
  change ∑ p₁ : (i : ↥(S₁ ∩ S₂)) → α i, g₁ p₁ * g₂ p₁ ≤ 1
  have hg₁_nn (p₁) : 0 ≤ g₁ p₁ := Finset.sum_nonneg fun _ _ ↦ hφ₁.nonneg _
  have hg₂_nn (p₁) : 0 ≤ g₂ p₁ := Finset.sum_nonneg fun _ _ ↦ hφ₂.nonneg _
  have hg₁_sum : ∑ p₁ : (i : ↥(S₁ ∩ S₂)) → α i, g₁ p₁ = 1 := by
    dsimp only [g₁]
    rw [← Fintype.sum_prod_type', (piSplitInterEquiv α S₁ S₂).symm.sum_comp]
    exact hφ₁.sum_eq_one
  have hg₂_sum : ∑ p₁ : (i : ↥(S₁ ∩ S₂)) → α i, g₂ p₁ = 1 := by
    let eInter : ((i : ↥(S₁ ∩ S₂)) → α i) ≃ ((i : ↥(S₂ ∩ S₁)) → α i) :=
      { toFun := fun q i ↦ q ⟨i.val, Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp i.property).2, (Finset.mem_inter.mp i.property).1⟩⟩
        invFun := fun q i ↦ q ⟨i.val, Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp i.property).2, (Finset.mem_inter.mp i.property).1⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hrew : ∑ p₁ : (i : ↥(S₁ ∩ S₂)) → α i, g₂ p₁ =
        ∑ q₁ : (i : ↥(S₂ ∩ S₁)) → α i,
          ∑ p₃ : (i : ↥(S₂ \ S₁)) → α i, φ₂ ((piSplitInterEquiv α S₂ S₁).symm (q₁, p₃)) := by
      rw [← eInter.sum_comp]; rfl
    rw [hrew, ← Fintype.sum_prod_type', (piSplitInterEquiv α S₂ S₁).symm.sum_comp]
    exact hφ₂.sum_eq_one
  have hg₂_le_one (p₁) : g₂ p₁ ≤ 1 := by
    rw [← hg₂_sum]
    exact Finset.single_le_sum (fun q _ ↦ hg₂_nn q) (Finset.mem_univ p₁)
  calc ∑ p₁, g₁ p₁ * g₂ p₁ ≤ ∑ p₁, g₁ p₁ * 1 :=
        Finset.sum_le_sum fun p₁ _ ↦ mul_le_mul_of_nonneg_left (hg₂_le_one p₁) (hg₁_nn p₁)
    _ = 1 := by simp [hg₁_sum]

/-- **Miller–Peres product perturbation lemma** (general finite product version):
for a product distribution `prodMeasureVec ν` with positive coordinates and a randomized-window
perturbation `perturbProdMeasure m φ ν`,
$$4\,d_{\mathrm{TV}}(\mu, \nu)^2 \le \sum_{S_1, S_2} m(S_1)\,m(S_2)
  \prod_{i \in S_1 \cap S_2} \max_{a \in \alpha_i} \nu_i(a)^{-1} - 1.$$ -/
theorem four_mul_tvDistVec_sq_perturbProdMeasure_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    {m : Finset ι → ℝ} (hm : IsProbDist m)
    {φ : (S : Finset ι) → ((i : S) → α i) → ℝ} (hφ : ∀ S, IsProbDist (φ S))
    {ν : (i : ι) → α i → ℝ} (hν : ∀ i, IsProbDist (ν i)) (hν_pos : ∀ i a, 0 < ν i a) :
    4 * tvDistVec (perturbProdMeasure m φ ν) (prodMeasureVec ν) ^ 2 ≤
      (∑ S₁ : Finset ι, ∑ S₂ : Finset ι, m S₁ * m S₂ *
        ∏ i ∈ S₁ ∩ S₂, Finset.univ.sup' Finset.univ_nonempty (fun a : α i ↦ (ν i a)⁻¹)) - 1 := by
  have hμ := isProbDist_perturbProdMeasure hm hφ hν
  have hν_prod := isProbDist_prodMeasureVec hν
  have hν_prod_pos : ∀ x, 0 < prodMeasureVec ν x := prodMeasureVec_pos hν_pos
  refine (four_mul_tvDistVec_sq_le_chiSq _ hν_prod hν_prod_pos).trans ?_
  rw [chiSq_eq_sum_sq_div_sub_one hμ.sum_eq_one hν_prod.sum_eq_one
    fun x ↦ (hν_prod_pos x).ne']
  refine sub_le_sub_right ?_ 1
  have hexpand (x : (i : ι) → α i) :
      perturbProdMeasure m φ ν x ^ 2 / prodMeasureVec ν x =
        ∑ S₁ : Finset ι, ∑ S₂ : Finset ι, m S₁ * m S₂ *
          (∏ i ∈ S₁ ∩ S₂, (ν i (x i))⁻¹) *
          (φ S₁ (fun i : S₁ ↦ x i) * φ S₂ (fun i : S₂ ↦ x i) *
            ∏ i ∈ Finset.univ \ (S₁ ∪ S₂), ν i (x i)) := by
    rw [perturbProdMeasure_apply, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun S₁ _ ↦ Finset.sum_congr rfl fun S₂ _ ↦ ?_
    have hfac := sum_prod_sdiff_eq_prod_inv_mul_compl hν_pos S₁ S₂ x
    calc (m S₁ * φ S₁ (fun i : S₁ ↦ x i) * ∏ i ∈ Finset.univ \ S₁, ν i (x i)) *
            (m S₂ * φ S₂ (fun i : S₂ ↦ x i) * ∏ i ∈ Finset.univ \ S₂, ν i (x i)) /
            prodMeasureVec ν x
        = m S₁ * m S₂ * (φ S₁ (fun i : S₁ ↦ x i) * φ S₂ (fun i : S₂ ↦ x i)) *
            ((∏ i ∈ Finset.univ \ S₁, ν i (x i)) * (∏ i ∈ Finset.univ \ S₂, ν i (x i)) /
              prodMeasureVec ν x) := by ring
      _ = m S₁ * m S₂ * (∏ i ∈ S₁ ∩ S₂, (ν i (x i))⁻¹) *
            (φ S₁ (fun i : S₁ ↦ x i) * φ S₂ (fun i : S₂ ↦ x i) *
              ∏ i ∈ Finset.univ \ (S₁ ∪ S₂), ν i (x i)) := by rw [hfac]; ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ((i : ι) → α i)))]
  refine Finset.sum_le_sum fun S₁ _ ↦ Finset.sum_le_sum fun S₂ _ ↦ ?_
  have hsup (x : (i : ι) → α i) :
      ∏ i ∈ S₁ ∩ S₂, (ν i (x i))⁻¹ ≤
        ∏ i ∈ S₁ ∩ S₂, Finset.univ.sup' Finset.univ_nonempty (fun a : α i ↦ (ν i a)⁻¹) := by
    gcongr with i _
    · exact fun i _ ↦ (inv_pos.mpr (hν_pos i (x i))).le
    · exact Finset.le_sup' (fun a : α i ↦ (ν i a)⁻¹) (Finset.mem_univ (x i))
  have hle_term (x : (i : ι) → α i) :
      m S₁ * m S₂ * (∏ i ∈ S₁ ∩ S₂, (ν i (x i))⁻¹) *
          (φ S₁ (fun i : S₁ ↦ x i) * φ S₂ (fun i : S₂ ↦ x i) *
            ∏ i ∈ Finset.univ \ (S₁ ∪ S₂), ν i (x i)) ≤
        m S₁ * m S₂ *
          (∏ i ∈ S₁ ∩ S₂, Finset.univ.sup' Finset.univ_nonempty (fun a : α i ↦ (ν i a)⁻¹)) *
          (φ S₁ (fun i : S₁ ↦ x i) * φ S₂ (fun i : S₂ ↦ x i) *
            ∏ i ∈ Finset.univ \ (S₁ ∪ S₂), ν i (x i)) := by
    have hm12 : 0 ≤ m S₁ * m S₂ := mul_nonneg (hm.nonneg S₁) (hm.nonneg S₂)
    have htail : 0 ≤ φ S₁ (fun i : S₁ ↦ x i) * φ S₂ (fun i : S₂ ↦ x i) *
        ∏ i ∈ Finset.univ \ (S₁ ∪ S₂), ν i (x i) :=
      mul_nonneg (mul_nonneg ((hφ S₁).nonneg _) ((hφ S₂).nonneg _))
        (Finset.prod_nonneg fun i _ ↦ (hν i).nonneg _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsup x) hm12) htail
  refine (Finset.sum_le_sum fun x _ ↦ hle_term x).trans ?_
  rw [← Finset.mul_sum]
  have hcoef : 0 ≤ m S₁ * m S₂ *
      ∏ i ∈ S₁ ∩ S₂, Finset.univ.sup' Finset.univ_nonempty (fun a : α i ↦ (ν i a)⁻¹) :=
    mul_nonneg (mul_nonneg (hm.nonneg S₁) (hm.nonneg S₂))
      (Finset.prod_nonneg fun i _ ↦ le_trans (inv_nonneg.mpr ((hν i).nonneg _))
        (Finset.le_sup' (fun a : α i ↦ (ν i a)⁻¹) (Finset.mem_univ (Classical.arbitrary (α i)))))
  exact mul_le_mul_of_nonneg_left (sum_overlap_compl_le_one S₁ S₂ (hφ S₁) (hφ S₂) hν) hcoef
    |>.trans_eq (mul_one _)

/-- Boolean Rademacher distribution with bias `ρ ∈ [-1, 1]`: assigns `(1 + ρ) / 2` to `true` and
`(1 - ρ) / 2` to `false`. -/
noncomputable def rademacherBias (ρ : ℝ) (b : Bool) : ℝ :=
  if b then (1 + ρ) / 2 else (1 - ρ) / 2

/-- Definitional unfolding of `ProbabilityTheory.rademacherBias`. -/
lemma rademacherBias_def (ρ : ℝ) :
    rademacherBias ρ = fun b ↦ if b then (1 + ρ) / 2 else (1 - ρ) / 2 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.rademacherBias`. -/
@[simp, grind =]
lemma rademacherBias_apply (ρ : ℝ) (b : Bool) :
    rademacherBias ρ b = if b then (1 + ρ) / 2 else (1 - ρ) / 2 := rfl

/-- Evaluation of `ProbabilityTheory.rademacherBias` at `true`. -/
lemma rademacherBias_true (ρ : ℝ) : rademacherBias ρ true = (1 + ρ) / 2 := rfl

/-- Evaluation of `ProbabilityTheory.rademacherBias` at `false`. -/
lemma rademacherBias_false (ρ : ℝ) : rademacherBias ρ false = (1 - ρ) / 2 := rfl

/-- Positivity of `ProbabilityTheory.rademacherBias ρ` for `ρ ∈ (-1, 1)`. -/
lemma rademacherBias_pos {ρ : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ < 1) (b : Bool) :
    0 < rademacherBias ρ b := by
  cases b <;> simp [rademacherBias_apply] <;> linarith

/-- Characterization of `IsProbDist (rademacherBias ρ)` as `-1 ≤ ρ ∧ ρ ≤ 1`. -/
lemma isProbDist_rademacherBias_iff {ρ : ℝ} :
    IsProbDist (rademacherBias ρ) ↔ -1 ≤ ρ ∧ ρ ≤ 1 := by
  rw [isProbDist_iff, Fintype.sum_bool, Bool.forall_bool]
  simp only [rademacherBias_apply, Bool.false_eq_true, ↓reduceIte]
  constructor
  · rintro ⟨⟨hfalse, htrue⟩, _⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    exact ⟨⟨by linarith, by linarith⟩, by ring⟩

/-- `ProbabilityTheory.rademacherBias ρ` is a probability distribution whenever `-1 ≤ ρ ≤ 1`. -/
lemma isProbDist_rademacherBias {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsProbDist (rademacherBias ρ) :=
  isProbDist_rademacherBias_iff.mpr ⟨hρ0, hρ1⟩

/-- **Miller–Peres product perturbation lemma (Boolean Rademacher specialization)**:
for `ρ ∈ (-1, 1)`, a perturbed product of `rademacherBias ρ` on `ι → Bool` satisfies
$$4\,d_{\mathrm{TV}}(\mu, \nu)^2 \le \sum_{S_1, S_2} m(S_1)\,m(S_2)\,
  \theta^{|S_1 \cap S_2|} - 1, \qquad
  \theta = \max\!\left(\frac{2}{1 + \rho}, \frac{2}{1 - \rho}\right).$$ -/
theorem four_mul_tvDistVec_sq_perturbBoolProd_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ < 1)
    {m : Finset ι → ℝ} (hm : IsProbDist m)
    {φ : (S : Finset ι) → ((i : S) → Bool) → ℝ} (hφ : ∀ S, IsProbDist (φ S)) :
    4 * tvDistVec (perturbProdMeasure m φ (fun _ ↦ rademacherBias ρ))
        (prodMeasureVec (fun _ ↦ rademacherBias ρ)) ^ 2 ≤
      (∑ S₁ : Finset ι, ∑ S₂ : Finset ι,
        m S₁ * m S₂ * (max (2 / (1 + ρ)) (2 / (1 - ρ))) ^ (S₁ ∩ S₂).card) - 1 := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun b : Bool ↦ (rademacherBias ρ b)⁻¹) =
      max (2 / (1 + ρ)) (2 / (1 - ρ)) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun b _ ↦ ?_
      cases b
      · rw [rademacherBias_false, inv_div]; exact le_max_right _ _
      · rw [rademacherBias_true, inv_div]; exact le_max_left _ _
    · refine max_le ?_ ?_
      · rw [← inv_div, ← rademacherBias_true ρ]
        exact Finset.le_sup' (fun b : Bool ↦ (rademacherBias ρ b)⁻¹) (Finset.mem_univ true)
      · rw [← inv_div, ← rademacherBias_false ρ]
        exact Finset.le_sup' (fun b : Bool ↦ (rademacherBias ρ b)⁻¹) (Finset.mem_univ false)
  have hgen := four_mul_tvDistVec_sq_perturbProdMeasure_le hm hφ
    (fun _ ↦ isProbDist_rademacherBias hρ0.le hρ1.le)
    (fun _ b ↦ rademacherBias_pos hρ0 hρ1 b)
  simpa [hsup, Finset.prod_const] using hgen

end ProductPerturbation

/-! ### 2. Distinguishing statistic total-variation lower bound -/

section DistinguishingStatistic

variable {Ω : Type*} [Fintype Ω]

/-- Expectation `∑ x, μ x * f x` of an observable `f : Ω → ℝ` under weight vector `μ : Ω → ℝ`. -/
def vecExpect (μ : Ω → ℝ) (f : Ω → ℝ) : ℝ := ∑ x : Ω, μ x * f x

/-- Definitional unfolding of `ProbabilityTheory.vecExpect`. -/
lemma vecExpect_def (μ f : Ω → ℝ) : vecExpect μ f = ∑ x : Ω, μ x * f x := rfl

/-- Evaluation of `ProbabilityTheory.vecExpect`. -/
lemma vecExpect_apply (μ f : Ω → ℝ) : vecExpect μ f = ∑ x : Ω, μ x * f x := rfl

/-- Expectation of a constant `c` under a probability distribution equals `c`. -/
lemma vecExpect_const {μ : Ω → ℝ} (hμ : IsProbDist μ) (c : ℝ) :
    vecExpect μ (fun _ ↦ c) = c := by
  simp [vecExpect_apply, ← Finset.sum_mul, hμ.sum_eq_one]

/-- Linearity of `ProbabilityTheory.vecExpect` in the observable (addition). -/
lemma vecExpect_add_right (μ f g : Ω → ℝ) :
    vecExpect μ (f + g) = vecExpect μ f + vecExpect μ g := by
  simp [vecExpect_apply, mul_add, Finset.sum_add_distrib]

/-- Linearity of `ProbabilityTheory.vecExpect` in the observable (subtraction). -/
lemma vecExpect_sub_right (μ f g : Ω → ℝ) :
    vecExpect μ (f - g) = vecExpect μ f - vecExpect μ g := by
  simp [vecExpect_apply, mul_sub, Finset.sum_sub_distrib]

/-- Linearity of `ProbabilityTheory.vecExpect` in the observable (scalar multiplication). -/
lemma vecExpect_smul_right (μ : Ω → ℝ) (c : ℝ) (f : Ω → ℝ) :
    vecExpect μ (c • f) = c * vecExpect μ f := by
  simp only [vecExpect_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Variance `∑ x, μ x * (f x - vecExpect μ f) ^ 2` of an observable `f : Ω → ℝ` under `μ`. -/
def vecVar (μ : Ω → ℝ) (f : Ω → ℝ) : ℝ := ∑ x : Ω, μ x * (f x - vecExpect μ f) ^ 2

/-- Definitional unfolding of `ProbabilityTheory.vecVar`. -/
lemma vecVar_def (μ f : Ω → ℝ) : vecVar μ f = ∑ x : Ω, μ x * (f x - vecExpect μ f) ^ 2 := rfl

/-- Evaluation of `ProbabilityTheory.vecVar`. -/
lemma vecVar_apply (μ f : Ω → ℝ) : vecVar μ f = ∑ x : Ω, μ x * (f x - vecExpect μ f) ^ 2 := rfl

/-- Nonnegativity of `ProbabilityTheory.vecVar` when `μ` is entrywise nonnegative. -/
lemma vecVar_nonneg {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) (f : Ω → ℝ) : 0 ≤ vecVar μ f :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hμ x) (sq_nonneg _)

/-- Variance of a constant observable under a probability distribution is `0`. -/
lemma vecVar_const {μ : Ω → ℝ} (hμ : IsProbDist μ) (c : ℝ) :
    vecVar μ (fun _ ↦ c) = 0 := by
  simp [vecVar_apply, vecExpect_const hμ]

/-- Second-moment expansion `vecVar μ f = vecExpect μ (f ^ 2) - (vecExpect μ f) ^ 2` for a
probability distribution `μ`. -/
lemma vecVar_eq_vecExpect_sq_sub {μ : Ω → ℝ} (hμ : IsProbDist μ) (f : Ω → ℝ) :
    vecVar μ f = vecExpect μ (fun x ↦ f x ^ 2) - (vecExpect μ f) ^ 2 := by
  simp only [vecVar_apply, vecExpect_apply]
  have hterm (x : Ω) : μ x * (f x - ∑ y, μ y * f y) ^ 2 =
      μ x * f x ^ 2 - 2 * (∑ y, μ y * f y) * (μ x * f x) + (∑ y, μ y * f y) ^ 2 * μ x := by
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hμ.sum_eq_one]
  ring

private lemma sum_filter_le_vecVar_div_sq {μ : Ω → ℝ} (hμ : IsProbDist μ) (f : Ω → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (A : Finset Ω) (hA : ∀ x ∈ A, δ ≤ |f x - vecExpect μ f|) :
    ∑ x ∈ A, μ x ≤ vecVar μ f / δ ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hδ)]
  calc (∑ x ∈ A, μ x) * δ ^ 2 = ∑ x ∈ A, μ x * δ ^ 2 := Finset.sum_mul ..
    _ ≤ ∑ x ∈ A, μ x * (f x - vecExpect μ f) ^ 2 := by
        refine Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left ?_ (hμ.nonneg x)
        rw [← sq_abs (f x - vecExpect μ f)]
        exact pow_le_pow_left₀ hδ.le (hA x hx) 2
    _ ≤ vecVar μ f := by
        rw [vecVar_apply]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          fun x _ _ ↦ mul_nonneg (hμ.nonneg x) (sq_nonneg _)

private lemma tvDistVec_ge_one_sub_of_expect_lt {μ ν : Ω → ℝ} (hμ : IsProbDist μ)
    (hν : IsProbDist ν) {f : Ω → ℝ} (hlt : vecExpect ν f < vecExpect μ f) :
    1 - 4 * (vecVar μ f + vecVar ν f) / (vecExpect μ f - vecExpect ν f) ^ 2 ≤ tvDistVec μ ν := by
  classical
  set m : ℝ := (vecExpect μ f + vecExpect ν f) / 2
  set δ : ℝ := (vecExpect μ f - vecExpect ν f) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hδ_sq : (vecExpect μ f - vecExpect ν f) ^ 2 = 4 * δ ^ 2 := by dsimp only [δ]; ring
  let A : Finset Ω := Finset.univ.filter fun x ↦ m ≤ f x
  have hμ_compl : ∑ x ∈ Aᶜ, μ x ≤ vecVar μ f / δ ^ 2 := by
    refine sum_filter_le_vecVar_div_sq hμ f hδ Aᶜ fun x hx ↦ ?_
    have hfx : f x < m := not_le.mp fun h ↦ Finset.mem_compl.mp hx
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    exact (show δ ≤ vecExpect μ f - f x by dsimp only [m, δ] at hfx ⊢; linarith).trans
      (by rw [abs_sub_comm]; exact le_abs_self _)
  have hν_A : ∑ x ∈ A, ν x ≤ vecVar ν f / δ ^ 2 := by
    refine sum_filter_le_vecVar_div_sq hν f hδ A fun x hx ↦ ?_
    have hfx : m ≤ f x := (Finset.mem_filter.mp hx).2
    exact (show δ ≤ f x - vecExpect ν f by dsimp only [m, δ] at hfx ⊢; linarith).trans
      (le_abs_self _)
  have hμ_A : 1 - vecVar μ f / δ ^ 2 ≤ ∑ x ∈ A, μ x := by
    linarith [Finset.sum_add_sum_compl A μ, hμ.sum_eq_one]
  have htv : ∑ x ∈ A, μ x - ∑ x ∈ A, ν x ≤ tvDistVec μ ν := by
    have habs := abs_sum_sub_le_tvDistVec (hμ.sum_eq_one.trans hν.sum_eq_one.symm) A
    rw [Finset.sum_sub_distrib] at habs; exact (le_abs_self _).trans habs
  have hrhs : 1 - 4 * (vecVar μ f + vecVar ν f) / (vecExpect μ f - vecExpect ν f) ^ 2 =
      1 - (vecVar μ f / δ ^ 2 + vecVar ν f / δ ^ 2) := by rw [hδ_sq]; field_simp [hδ.ne']
  linarith

/-- **Distinguishing statistic total-variation lower bound** (Levin–Peres–Wilmer Proposition 7.9,
additive variance form): whenever `vecExpect μ f ≠ vecExpect ν f`,
$$1 - \frac{4\bigl(\mathrm{Var}_\mu(f) + \mathrm{Var}_\nu(f)\bigr)}
  {\bigl(\mathbb{E}_\mu[f] - \mathbb{E}_\nu[f]\bigr)^2} \le d_{\mathrm{TV}}(\mu, \nu).$$ -/
theorem tvDistVec_ge_one_sub_of_expect_gap_var {μ ν : Ω → ℝ} (hμ : IsProbDist μ)
    (hν : IsProbDist ν) {f : Ω → ℝ} (hne : vecExpect μ f ≠ vecExpect ν f) :
    1 - 4 * (vecVar μ f + vecVar ν f) / (vecExpect μ f - vecExpect ν f) ^ 2 ≤ tvDistVec μ ν := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [tvDistVec_comm, add_comm (vecVar μ f), sub_sq_comm]
    exact tvDistVec_ge_one_sub_of_expect_lt hν hμ hlt
  · exact tvDistVec_ge_one_sub_of_expect_lt hμ hν hgt

/-- **Distinguishing statistic total-variation lower bound** (Levin–Peres–Wilmer Proposition 7.9,
maximum-variance form): whenever `vecExpect μ f ≠ vecExpect ν f`,
$$1 - \frac{8\,\max\bigl(\mathrm{Var}_\mu(f), \mathrm{Var}_\nu(f)\bigr)}
  {\bigl(\mathbb{E}_\mu[f] - \mathbb{E}_\nu[f]\bigr)^2} \le d_{\mathrm{TV}}(\mu, \nu).$$ -/
theorem tvDistVec_ge_one_sub_eight_mul_max_var_div {μ ν : Ω → ℝ} (hμ : IsProbDist μ)
    (hν : IsProbDist ν) {f : Ω → ℝ} (hne : vecExpect μ f ≠ vecExpect ν f) :
    1 - 8 * max (vecVar μ f) (vecVar ν f) / (vecExpect μ f - vecExpect ν f) ^ 2 ≤
      tvDistVec μ ν := by
  refine le_trans ?_ (tvDistVec_ge_one_sub_of_expect_gap_var hμ hν hne)
  refine sub_le_sub_left (div_le_div_of_nonneg_right ?_ (sq_nonneg _)) 1
  linarith [le_max_left (vecVar μ f) (vecVar ν f), le_max_right (vecVar μ f) (vecVar ν f)]

end DistinguishingStatistic

end ProbabilityTheory

namespace Matrix
open ProbabilityTheory

/-! ### 3. Continuous-time TV submultiplicativity and asymptotic decay rate -/

section CtmcDecayRate

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Submultiplicativity of worst-case continuous-time total-variation distance:
`ctmcMaxTvDist Q π (s + t) ≤ 2 * ctmcMaxTvDist Q π s * ctmcMaxTvDist Q π t` for `s ≥ 0` and all
`t : ℝ` when `Q` is a Markov generator with stationary probability distribution `π`. -/
theorem ctmcMaxTvDist_add_le_two_mul {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hπ : π ᵥ* Q = 0) (hπ_prob : IsProbDist π) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    Q.ctmcMaxTvDist π (s + t) ≤ 2 * Q.ctmcMaxTvDist π s * Q.ctmcMaxTvDist π t := by
  refine ctmcMaxTvDist_le_of_forall
    (mul_nonneg (mul_nonneg (by norm_num) (ctmcMaxTvDist_nonneg Q π s))
      (ctmcMaxTvDist_nonneg Q π t))
    fun ν hν ↦ ?_
  set P₁ := NormedSpace.exp (s • Q)
  set P₂ := NormedSpace.exp (t • Q)
  set μ := ν ᵥ* P₁
  have hμ : IsProbDist μ := isProbDist_vecMul_exp_smul hQ hs hν
  have hP₂_stat : π ᵥ* P₂ = π := vecMul_exp_smul_eq_self_of_vecMul_eq_zero hπ t
  have hstep : ν ᵥ* NormedSpace.exp ((s + t) • Q) = μ ᵥ* P₂ := by
    rw [exp_add_smul, ← vecMul_vecMul]
  have hcent (y : S) : (μ ᵥ* P₂) y - π y = ∑ z : S, (μ z - π z) * (P₂ z y - π y) := by
    have hzero : ∑ z : S, (μ z - π z) = 0 := by
      rw [Finset.sum_sub_distrib, hμ.sum_eq_one, hπ_prob.sum_eq_one, sub_self]
    have hpi : (π ᵥ* P₂) y = π y := congr_fun hP₂_stat y
    simp only [vecMul, dotProduct] at hpi ⊢
    have hsplit1 : ∑ z : S, (μ z - π z) * P₂ z y = ∑ z : S, μ z * P₂ z y - ∑ z : S, π z * P₂ z y :=
      by simp_rw [sub_mul, Finset.sum_sub_distrib]
    have hsplit2 : ∑ z : S, (μ z - π z) * (P₂ z y - π y) =
        ∑ z : S, (μ z - π z) * P₂ z y - (∑ z : S, (μ z - π z)) * π y := by
      rw [Finset.sum_mul]; simp_rw [← Finset.sum_sub_distrib, mul_sub]
    rw [hzero, zero_mul, sub_zero] at hsplit2; linarith
  have hrow_tv (z : S) : ∑ y : S, |P₂ z y - π y| ≤ 2 * Q.ctmcMaxTvDist π t := by
    have hrow : NormedSpace.exp (t • Q) z = Pi.single z (1 : ℝ) ᵥ* NormedSpace.exp (t • Q) := by
      ext y; simp [vecMul, dotProduct, Pi.single_apply]
    have hle := tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist Q π t (isProbDist_pi_single z)
    rw [← hrow, tvDistVec_apply] at hle
    change (1 / 2 : ℝ) * ∑ y : S, |P₂ z y - π y| ≤ Q.ctmcMaxTvDist π t at hle; linarith
  have htv_μ : tvDistVec μ π ≤ Q.ctmcMaxTvDist π s :=
    tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist Q π s hν
  rw [hstep, tvDistVec_apply]
  calc (1 / 2 : ℝ) * ∑ y : S, |(μ ᵥ* P₂) y - π y|
      = (1 / 2 : ℝ) * ∑ y : S, |∑ z : S, (μ z - π z) * (P₂ z y - π y)| := by simp_rw [hcent]
    _ ≤ (1 / 2 : ℝ) * ∑ y : S, ∑ z : S, |μ z - π z| * |P₂ z y - π y| := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (by norm_num)
          exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ = (1 / 2 : ℝ) * ∑ z : S, |μ z - π z| * ∑ y : S, |P₂ z y - π y| := by
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum ..).symm
    _ ≤ (1 / 2 : ℝ) * ∑ z : S, |μ z - π z| * (2 * Q.ctmcMaxTvDist π t) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦
            mul_le_mul_of_nonneg_left (hrow_tv z) (abs_nonneg _)) (by norm_num)
    _ = 2 * tvDistVec μ π * Q.ctmcMaxTvDist π t := by rw [← Finset.sum_mul, tvDistVec_apply]; ring
    _ ≤ 2 * Q.ctmcMaxTvDist π s * Q.ctmcMaxTvDist π t := by gcongr; exact ctmcMaxTvDist_nonneg Q π t

/-- Exponential lower bound on `Q.ctmcMaxTvDist π t` on any nontrivial finite state space:
there exists `Λ ≥ 0` such that `(1 / 4) * exp (-Λ * |t|) ≤ Q.ctmcMaxTvDist π t` for all `t`. -/
theorem exists_ctmcMaxTvDist_ge_exp_of_nontrivial [Nontrivial S] (Q : Matrix S S ℝ) (π : S → ℝ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ t : ℝ, (1 / 4 : ℝ) * Real.exp (-Λ * |t|) ≤ Q.ctmcMaxTvDist π t := by
  open scoped Matrix.Norms.Operator in
  refine ⟨‖Q‖, norm_nonneg Q, fun t ↦ ?_⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne S
  have hprod : NormedSpace.exp (t • Q) * NormedSpace.exp ((-t) • Q) = (1 : Matrix S S ℝ) := by
    rw [← exp_add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have h1 : ∑ z : S, (NormedSpace.exp (t • Q) x z - NormedSpace.exp (t • Q) y z) *
      NormedSpace.exp ((-t) • Q) z x = 1 := by
    have hxx : (NormedSpace.exp (t • Q) * NormedSpace.exp ((-t) • Q)) x x = 1 := by
      rw [hprod, Matrix.one_apply_eq]
    have hyx : (NormedSpace.exp (t • Q) * NormedSpace.exp ((-t) • Q)) y x = 0 := by
      rw [hprod, Matrix.one_apply_ne hxy.symm]
    simp only [Matrix.mul_apply] at hxx hyx
    simp_rw [sub_mul, Finset.sum_sub_distrib, hxx, hyx, sub_zero]
  have hnorm_one : ‖(1 : Matrix S S ℝ)‖ ≤ 1 :=
    linfty_opNorm_le_one_of_isStochasticMatrix isStochasticMatrix_one
  have hnorm_exp : ‖NormedSpace.exp ((-t) • Q)‖ ≤ Real.exp (‖Q‖ * |t|) :=
    (TauCeti.norm_exp_smul_le hnorm_one Q (-t)).trans_eq (by simp [Real.norm_eq_abs])
  have hentry (z : S) : |NormedSpace.exp ((-t) • Q) z x| ≤ Real.exp (‖Q‖ * |t|) := by
    have hcol : ‖NormedSpace.exp ((-t) • Q) z x‖ ≤ ∑ j : S, ‖NormedSpace.exp ((-t) • Q) z j‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ x)
    have hrow : ∑ j : S, ‖NormedSpace.exp ((-t) • Q) z j‖ ≤ ‖NormedSpace.exp ((-t) • Q)‖ := by
      rw [Matrix.linfty_opNorm_def]; simp_rw [← coe_nnNorm]
      rw [← NNReal.coe_sum, NNReal.coe_le_coe]
      exact Finset.le_sup (f := fun i : S ↦ ∑ j : S, ‖NormedSpace.exp ((-t) • Q) i j‖₊)
        (Finset.mem_univ z)
    simpa only [Real.norm_eq_abs] using hcol.trans (hrow.trans hnorm_exp)
  have hl1 : ∑ z : S, |NormedSpace.exp (t • Q) x z - NormedSpace.exp (t • Q) y z| ≤
      4 * Q.ctmcMaxTvDist π t := by
    have hrow_le (w : S) : ∑ z : S, |NormedSpace.exp (t • Q) w z - π z| ≤
        2 * Q.ctmcMaxTvDist π t := by
      have hr : NormedSpace.exp (t • Q) w = Pi.single w (1 : ℝ) ᵥ* NormedSpace.exp (t • Q) := by
        ext z; simp [vecMul, dotProduct, Pi.single_apply]
      have hle := tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist Q π t (isProbDist_pi_single w)
      rw [← hr, tvDistVec_apply] at hle; linarith
    calc ∑ z : S, |NormedSpace.exp (t • Q) x z - NormedSpace.exp (t • Q) y z|
        ≤ ∑ z : S, (|NormedSpace.exp (t • Q) x z - π z| + |NormedSpace.exp (t • Q) y z - π z|) :=
          Finset.sum_le_sum fun z _ ↦ (abs_sub_le (NormedSpace.exp (t • Q) x z) (π z)
            (NormedSpace.exp (t • Q) y z)).trans_eq (by rw [abs_sub_comm (π z)])
      _ = (∑ z : S, |NormedSpace.exp (t • Q) x z - π z|) +
            (∑ z : S, |NormedSpace.exp (t • Q) y z - π z|) := Finset.sum_add_distrib
      _ ≤ 2 * Q.ctmcMaxTvDist π t + 2 * Q.ctmcMaxTvDist π t := add_le_add (hrow_le x) (hrow_le y)
      _ = 4 * Q.ctmcMaxTvDist π t := by ring
  have hmul_ge : (1 : ℝ) ≤ (4 * Q.ctmcMaxTvDist π t) * Real.exp (‖Q‖ * |t|) := by
    calc (1 : ℝ) = |∑ z : S, (NormedSpace.exp (t • Q) x z - NormedSpace.exp (t • Q) y z) *
            NormedSpace.exp ((-t) • Q) z x| := by rw [h1, abs_one]
      _ ≤ ∑ z : S, |NormedSpace.exp (t • Q) x z - NormedSpace.exp (t • Q) y z| *
            |NormedSpace.exp ((-t) • Q) z x| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
      _ ≤ ∑ z : S, |NormedSpace.exp (t • Q) x z - NormedSpace.exp (t • Q) y z| *
            Real.exp (‖Q‖ * |t|) :=
          Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hentry z) (abs_nonneg _)
      _ = (∑ z : S, |NormedSpace.exp (t • Q) x z - NormedSpace.exp (t • Q) y z|) *
            Real.exp (‖Q‖ * |t|) := (Finset.sum_mul ..).symm
      _ ≤ (4 * Q.ctmcMaxTvDist π t) * Real.exp (‖Q‖ * |t|) :=
          mul_le_mul_of_nonneg_right hl1 (Real.exp_nonneg _)
  have hdiv := (div_le_iff₀ (Real.exp_pos (‖Q‖ * |t|))).mpr hmul_ge
  rw [one_div, ← Real.exp_neg, ← neg_mul] at hdiv; linarith

/-- On any nontrivial finite state space, `Q.ctmcMaxTvDist π t > 0` for all `t : ℝ`. -/
theorem ctmcMaxTvDist_pos_of_nontrivial [Nontrivial S] (Q : Matrix S S ℝ) (π : S → ℝ) (t : ℝ) :
    0 < Q.ctmcMaxTvDist π t := by
  obtain ⟨Λ, _, hge⟩ := exists_ctmcMaxTvDist_ge_exp_of_nontrivial Q π
  exact lt_of_lt_of_le (by positivity) (hge t)

/-- Asymptotic continuous-time total-variation decay rate:
$$\gamma_{\mathrm{TV}}(Q, \pi) =
  \liminf_{t \to \infty} \left(-\frac{\log d_{\mathrm{TV}}(t)}{t}\right).$$ -/
noncomputable def ctmcTvDecayRate (Q : Matrix S S ℝ) (π : S → ℝ) : ℝ :=
  Filter.liminf (fun t : ℝ ↦ -(Real.log (Q.ctmcMaxTvDist π t)) / t) Filter.atTop

/-- Definitional unfolding of `Matrix.ctmcTvDecayRate`. -/
lemma ctmcTvDecayRate_def (Q : Matrix S S ℝ) (π : S → ℝ) :
    Q.ctmcTvDecayRate π =
      Filter.liminf (fun t : ℝ ↦ -(Real.log (Q.ctmcMaxTvDist π t)) / t) Filter.atTop := rfl

/-- When the normalized logarithmic decay rate converges to `γ`, `Q.ctmcTvDecayRate π = γ`. -/
theorem ctmcTvDecayRate_eq_of_tendsto {Q : Matrix S S ℝ} {π : S → ℝ} {γ : ℝ}
    (hlim : Tendsto (fun t : ℝ ↦ -(Real.log (Q.ctmcMaxTvDist π t)) / t) atTop (𝓝 γ)) :
    Q.ctmcTvDecayRate π = γ :=
  hlim.liminf_eq

private lemma isBoundedUnder_le_neg_log_ctmcMaxTvDist [Nontrivial S] (Q : Matrix S S ℝ)
    (π : S → ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ -(Real.log (Q.ctmcMaxTvDist π t)) / t) := by
  obtain ⟨Λ, hΛ, hge⟩ := exists_ctmcMaxTvDist_ge_exp_of_nontrivial Q π
  refine ⟨Real.log 4 + Λ, eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hdt := hge t
  rw [abs_of_nonneg ht_pos.le] at hdt
  have hlog : Real.log ((1 / 4 : ℝ) * Real.exp (-Λ * t)) ≤ Real.log (Q.ctmcMaxTvDist π t) :=
    Real.log_le_log (by positivity) hdt
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
    show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv] at hlog
  have hneg : -(Real.log (Q.ctmcMaxTvDist π t)) ≤ Real.log 4 + Λ * t := by linarith
  calc -(Real.log (Q.ctmcMaxTvDist π t)) / t ≤ (Real.log 4 + Λ * t) / t :=
        div_le_div_of_nonneg_right hneg ht_pos.le
    _ = Real.log 4 / t + Λ := by field_simp [ht_pos.ne']
    _ ≤ Real.log 4 + Λ := by
        gcongr
        exact div_le_self (Real.log_nonneg (by norm_num)) ht

/-- Iterate-bound lower bound for `ctmcTvDecayRate` (explicit positivity and upper-boundedness
form): if `0 < Q.ctmcMaxTvDist π t` for `t ≥ 0`, `-(log d(t)) / t` is eventually bounded above,
`d` is antitone, and `d (m * t₀) ≤ C * r ^ m` for `0 < t₀`, `0 < C`, `0 < r < 1`, then
`-(Real.log r) / t₀ ≤ Q.ctmcTvDecayRate π`. -/
theorem le_ctmcTvDecayRate_of_iterate_bound_of_bddAbove {Q : Matrix S S ℝ} {π : S → ℝ}
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 < Q.ctmcMaxTvDist π t)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ -(Real.log (Q.ctmcMaxTvDist π t)) / t))
    (hanti : Antitone (Q.ctmcMaxTvDist π)) {t₀ C r : ℝ} (ht₀ : 0 < t₀) (hC : 0 < C)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hbound : ∀ m : ℕ, Q.ctmcMaxTvDist π ((m : ℝ) * t₀) ≤ C * r ^ m) :
    -(Real.log r) / t₀ ≤ Q.ctmcTvDecayRate π := by
  let g : ℝ → ℝ := fun t ↦ -(Real.log r) / t₀ + (-Real.log C + Real.log r) / t
  have hlim_g : Tendsto g atTop (𝓝 (-(Real.log r) / t₀)) := by
    have hdiv : Tendsto (fun t : ℝ ↦ (-Real.log C + Real.log r) / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa [g] using tendsto_const_nhds.add hdiv
  have hle_ev : ∀ᶠ t : ℝ in atTop, g t ≤ -(Real.log (Q.ctmcMaxTvDist π t)) / t := by
    refine eventually_atTop.mpr ⟨t₀, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := ht₀.trans_le ht
    let m : ℕ := Nat.floor (t / t₀)
    have hm_le : (m : ℝ) * t₀ ≤ t :=
      (le_div_iff₀ ht₀).mp (Nat.floor_le (div_nonneg ht_pos.le ht₀.le))
    have hlt_m1 : t / t₀ < (m : ℝ) + 1 := Nat.lt_floor_add_one (t / t₀)
    have hlog_r_neg : Real.log r < 0 := Real.log_neg hr0 hr1
    have hlog_d : Real.log (Q.ctmcMaxTvDist π t) ≤ Real.log C + (m : ℝ) * Real.log r := by
      have h1 := Real.log_le_log (hpos t ht_pos.le) ((hanti hm_le).trans (hbound m))
      rwa [Real.log_mul hC.ne' (pow_pos hr0 m).ne', Real.log_pow] at h1
    have hm_mul_le : -(t / t₀ - 1) * Real.log r ≤ -(m : ℝ) * Real.log r := by
      have hm_ge : t / t₀ - 1 < (m : ℝ) := by linarith
      nlinarith
    have hnum : -(Real.log r) / t₀ * t + (-Real.log C + Real.log r) ≤
        -(Real.log (Q.ctmcMaxTvDist π t)) := by
      have hdiv_t : -(Real.log r) / t₀ * t = -(t / t₀ * Real.log r) := by field_simp [ht₀.ne']
      linarith
    have hg : g t = (-(Real.log r) / t₀ * t + (-Real.log C + Real.log r)) / t := by
      dsimp only [g]; field_simp [ht_pos.ne']
    exact hg ▸ div_le_div_of_nonneg_right hnum ht_pos.le
  rw [← hlim_g.liminf_eq, ctmcTvDecayRate_def]
  exact Filter.liminf_le_liminf hle_ev hlim_g.isBoundedUnder_ge hbdd.isCoboundedUnder_ge

/-- **Iterate-bound lower bound for `ctmcTvDecayRate`** on any nontrivial finite state space:
if `Q.ctmcMaxTvDist π` is antitone and `Q.ctmcMaxTvDist π (m * t₀) ≤ C * r ^ m` for all `m : ℕ`
with `0 < t₀`, `0 < C`, and `0 < r < 1`, then `-(Real.log r) / t₀ ≤ Q.ctmcTvDecayRate π`. -/
theorem le_ctmcTvDecayRate_of_iterate_bound [Nontrivial S] {Q : Matrix S S ℝ} {π : S → ℝ}
    (hanti : Antitone (Q.ctmcMaxTvDist π)) {t₀ C r : ℝ} (ht₀ : 0 < t₀) (hC : 0 < C)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hbound : ∀ m : ℕ, Q.ctmcMaxTvDist π ((m : ℝ) * t₀) ≤ C * r ^ m) :
    -(Real.log r) / t₀ ≤ Q.ctmcTvDecayRate π :=
  le_ctmcTvDecayRate_of_iterate_bound_of_bddAbove
    (fun t _ ↦ ctmcMaxTvDist_pos_of_nontrivial Q π t)
    (isBoundedUnder_le_neg_log_ctmcMaxTvDist Q π)
    hanti ht₀ hC hr0 hr1 hbound

end CtmcDecayRate

end Matrix

/-! ### 4. Non-vacuity and negative witnesses -/

section Witnesses

open ProbabilityTheory Matrix

/-- Positive witness for `four_mul_tvDistVec_sq_perturbBoolProd_le` on `Fin 2 → Bool` with
unbiased Rademacher product (`ρ = 0`) and point-mass perturbation supported on `S = univ`. -/
theorem exists_perturbBoolProd_nonvacuity_fin_two :
    ∃ (m : Finset (Fin 2) → ℝ) (φ : (S : Finset (Fin 2)) → ((i : S) → Bool) → ℝ),
      IsProbDist m ∧ (∀ S, IsProbDist (φ S)) ∧
        0 < tvDistVec (perturbProdMeasure m φ (fun _ ↦ rademacherBias 0))
          (prodMeasureVec (fun _ ↦ rademacherBias 0)) ∧
        4 * tvDistVec (perturbProdMeasure m φ (fun _ ↦ rademacherBias 0))
          (prodMeasureVec (fun _ ↦ rademacherBias 0)) ^ 2 ≤
          (∑ S₁ : Finset (Fin 2), ∑ S₂ : Finset (Fin 2),
            m S₁ * m S₂ * (max (2 / (1 + (0 : ℝ))) (2 / (1 - (0 : ℝ)))) ^ (S₁ ∩ S₂).card) -
            1 := by
  let m : Finset (Fin 2) → ℝ := Pi.single Finset.univ 1
  let φ : (S : Finset (Fin 2)) → ((i : S) → Bool) → ℝ := fun S ↦ Pi.single (fun _ ↦ true) 1
  have hm : IsProbDist m := isProbDist_pi_single Finset.univ
  have hφ : ∀ S, IsProbDist (φ S) := fun S ↦ isProbDist_pi_single _
  refine ⟨m, φ, hm, hφ, ?_, four_mul_tvDistVec_sq_perturbBoolProd_le
    (by norm_num) (by norm_num) hm hφ⟩
  have hne : perturbProdMeasure m φ (fun _ ↦ rademacherBias 0) ≠
      prodMeasureVec (fun _ ↦ rademacherBias 0) := by
    intro heq
    have hval := congr_fun heq (fun _ : Fin 2 ↦ false)
    have h0 : perturbProdMeasure m φ (fun _ ↦ rademacherBias 0) (fun _ : Fin 2 ↦ false) = 0 := by
      rw [perturbProdMeasure_apply, Finset.sum_eq_single Finset.univ]
      · simp [m, φ, funext_iff]
      · intro S _ hS; simp [m, hS]
      · simp
    have h1 : prodMeasureVec (fun _ ↦ rademacherBias 0) (fun _ : Fin 2 ↦ false) = 1 / 4 := by
      simp [prodMeasureVec_apply]; norm_num
    linarith
  exact lt_of_le_of_ne (tvDistVec_nonneg _ _) (fun h ↦ hne (tvDistVec_eq_zero_iff.mp h.symm))

/-- Negative witness for `rademacherBias`: `rademacherBias 2` is not a probability distribution. -/
theorem not_isProbDist_rademacherBias_two : ¬ IsProbDist (rademacherBias 2) := by
  rw [isProbDist_rademacherBias_iff]; norm_num

/-- Non-vacuity witness for `tvDistVec_ge_one_sub_of_expect_gap_var` on `Fin 2`:
`μ = binaryPrior (19 / 20)` and `ν = binaryPrior (1 / 20)` separated by `f i = i` yield a
strictly positive lower bound `43 / 81 ≤ tvDistVec μ ν`. -/
theorem distinguishingStatistic_nonvacuity_fin_two :
    let μ : Fin 2 → ℝ := binaryPrior (19 / 20)
    let ν : Fin 2 → ℝ := binaryPrior (1 / 20)
    let f : Fin 2 → ℝ := fun i ↦ (i : ℝ)
    0 < 1 - 4 * (vecVar μ f + vecVar ν f) / (vecExpect μ f - vecExpect ν f) ^ 2 ∧
      1 - 4 * (vecVar μ f + vecVar ν f) / (vecExpect μ f - vecExpect ν f) ^ 2 ≤
        tvDistVec μ ν := by
  intro μ ν f
  have hμ : IsProbDist μ := isProbDist_binaryPrior (by norm_num) (by norm_num)
  have hν : IsProbDist ν := isProbDist_binaryPrior (by norm_num) (by norm_num)
  have heμ : vecExpect μ f = 1 / 20 := by simp [vecExpect_apply, Fin.sum_univ_two, μ, f]; norm_num
  have heν : vecExpect ν f = 19 / 20 := by simp [vecExpect_apply, Fin.sum_univ_two, ν, f]; norm_num
  have hvμ : vecVar μ f = 19 / 400 := by
    simp only [vecVar_apply, Fin.sum_univ_two, heμ]; simp [μ, f]; norm_num
  have hvν : vecVar ν f = 19 / 400 := by
    simp only [vecVar_apply, Fin.sum_univ_two, heν]; simp [ν, f]; norm_num
  have hne : vecExpect μ f ≠ vecExpect ν f := by rw [heμ, heν]; norm_num
  refine ⟨?_, tvDistVec_ge_one_sub_of_expect_gap_var hμ hν hne⟩
  rw [heμ, heν, hvμ, hvν]; norm_num

/-- Positive witness for `Matrix.ctmcTvDecayRate`: the two-state symmetric flip generator
`Matrix.flipGeneratorFinTwo` with stationary uniform distribution `(1 / 2, 1 / 2)` has exact
decay rate `2`. -/
theorem ctmcTvDecayRate_flipGeneratorFinTwo :
    flipGeneratorFinTwo.ctmcTvDecayRate (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 2 := by
  refine ctmcTvDecayRate_eq_of_tendsto ?_
  have hfn : (fun t : ℝ ↦ -(Real.log (flipGeneratorFinTwo.ctmcMaxTvDist
      (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) t)) / t) =ᶠ[atTop] fun t : ℝ ↦ 2 + Real.log 2 / t := by
    refine eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    dsimp only
    rw [ctmcMaxTvDist_flipGeneratorFinTwo, Real.log_mul (by norm_num) (Real.exp_pos _).ne',
      Real.log_exp, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    field_simp [ht_pos.ne']; ring
  refine Tendsto.congr' hfn.symm ?_
  simpa using (tendsto_const_nhds (x := (2 : ℝ))).add (tendsto_const_nhds.div_atTop tendsto_id)

/-- Negative witness for `Matrix.ctmcTvDecayRate`: the zero generator on `Fin 2` has decay rate
`0` (failing to decay exponentially). -/
theorem ctmcTvDecayRate_zero_fin_two :
    (0 : Matrix (Fin 2) (Fin 2) ℝ).ctmcTvDecayRate (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 0 := by
  refine ctmcTvDecayRate_eq_of_tendsto ?_
  have hd : ∀ t : ℝ, (0 : Matrix (Fin 2) (Fin 2) ℝ).ctmcMaxTvDist
      (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) t = 1 / 2 := fun t ↦ by
    rw [ctmcMaxTvDist_eq_sup']
    have hrow (x : Fin 2) : tvDistVec (NormedSpace.exp (t • (0 : Matrix (Fin 2) (Fin 2) ℝ)) x)
        (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 1 / 2 := by
      rw [smul_zero, NormedSpace.exp_zero, tvDistVec_apply, Fin.sum_univ_two]
      fin_cases x <;> norm_num [Matrix.one_apply]
    refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ (hrow x).le) ?_
    exact (hrow 0).symm.trans_le (Finset.le_sup' (f := fun x : Fin 2 ↦
      tvDistVec (NormedSpace.exp (t • (0 : Matrix (Fin 2) (Fin 2) ℝ)) x)
        (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) (Finset.mem_univ (0 : Fin 2)))
  have hfn : (fun t : ℝ ↦ -(Real.log ((0 : Matrix (Fin 2) (Fin 2) ℝ).ctmcMaxTvDist
      (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) t)) / t) =ᶠ[atTop] fun t : ℝ ↦ Real.log 2 / t := by
    refine eventually_atTop.mpr ⟨1, fun t _ ↦ ?_⟩
    dsimp only; rw [hd t, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  exact Tendsto.congr' hfn.symm (tendsto_const_nhds.div_atTop tendsto_id)

end Witnesses
