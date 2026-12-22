/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import Mathlib.Probability.Distributions.Uniform

/-!
# Pairwise Winning Probabilities, Discrete Uniform Dice, and Nontransitive Tuples

This module develops the foundational probability-mass-function and discrete-measure infrastructure
for pairwise dominance games ("dice") over an arbitrary linearly ordered type `α`:

1. **Pairwise Winning Probability on `PMF α`**: `PaperLib.ProbabilityTheory.pmfWinProb p q`
   evaluates the exact probability `ℙ(X < Y)` for independent draws `X ~ p` and `Y ~ q` on any
   `[LinearOrder α]` without finite-support or measurability assumptions, accompanied by `[0, 1]`
   bounds, the anti-symmetry sum bound `pmfWinProb p q + pmfWinProb q p ≤ 1`, left and right
   finite-support summation formulas, pure-point evaluations, strict-monotone order invariance,
   finite-support filter truncation estimates, and a bridge to `(p.toMeasure.prod q.toMeasure).real`
   whenever `[MeasurableSpace α] [MeasurableSingletonClass α]`.
2. **Uniform and Multiset Dice (`UniformDie α`, `MultisetDie α`)**: genuine finite-support uniform
   dice `UniformDie α` (with positive-integer equivalence
   `UniformDie.pnatEquivPosSupported : UniformDie ℕ+ ≃ {d : UniformDie ℕ // ∀ x ∈ d.faces, 0 < x}`)
   and repeated-face multiset dice `MultisetDie α` (via `PaperLib.Multiset.toUniformPMF`), bridged
   to `MeasureTheory.Measure.uniformOfFinset` and `MeasureTheory.Measure.ofMultiset` and equipped
   with exact combinatorial face-pair counting formulas for `winProb`.
3. **Cyclic Indexing and Balanced Nontransitive Tuples**: `NeZero`-free cyclic shift operations
   `PaperLib.ProbabilityTheory.diceCyclicNext` and `PaperLib.ProbabilityTheory.diceCyclicPrev` on
   `Fin n`, balanced and nontransitive predicates on `Fin n → PMF α` and `Fin n → UniformDie α`,
   impossibility of nontransitive `n`-tuples for `1 ≤ n ≤ 2`, and the classical magic-square
   balanced nontransitive triple of `3`-sided positive-integer dice `{3, 5, 7}`, `{1, 6, 8}`,
   `{2, 4, 9}` attaining `diceWinProb = 5 / 9`.

## Main declarations

* `PaperLib.ProbabilityTheory.pmfWinProb`,
  `PaperLib.ProbabilityTheory.pmfWinProb_eq_sum_of_support_subset`,
  `PaperLib.ProbabilityTheory.pmfWinProb_eq_sum_right_of_support_subset`,
  `PaperLib.ProbabilityTheory.pmfWinProb_eq_measureReal_prod`,
  `PaperLib.ProbabilityTheory.pmfWinProb_map_of_strictMono`,
  `PaperLib.ProbabilityTheory.pmfWinProb_map_of_orderIso`,
  `PaperLib.ProbabilityTheory.pmfWinProb_le_pmfWinProb_filter_add`: pairwise winning probability on
  `PMF α`, finite-support summation formulas, product-measure identification, order invariance,
  and finite-filter approximation.
* `PaperLib.ProbabilityTheory.UniformDie`, `PaperLib.ProbabilityTheory.UniformDie.sides`,
  `PaperLib.ProbabilityTheory.UniformDie.toPMF`, `PaperLib.ProbabilityTheory.UniformDie.toMeasure`,
  `PaperLib.ProbabilityTheory.UniformDie.winProb`,
  `PaperLib.ProbabilityTheory.UniformDie.winProb_eq_card_div`,
  `PaperLib.ProbabilityTheory.UniformDie.IsPosSupported`,
  `PaperLib.ProbabilityTheory.UniformDie.pnatEquivPosSupported`: discrete uniform dice with
  distinct face labels.
* `PaperLib.Multiset.toUniformPMF`, `PaperLib.ProbabilityTheory.MultisetDie`,
  `PaperLib.ProbabilityTheory.MultisetDie.toPMF`,
  `PaperLib.ProbabilityTheory.MultisetDie.toMeasure`,
  `PaperLib.ProbabilityTheory.MultisetDie.winProb`,
  `PaperLib.ProbabilityTheory.MultisetDie.winProb_eq_card_div`: discrete dice with repeated face
  labels.
* `PaperLib.ProbabilityTheory.diceCyclicNext`, `PaperLib.ProbabilityTheory.diceCyclicPrev`,
  `PaperLib.ProbabilityTheory.IsBalancedPMFTuple`,
  `PaperLib.ProbabilityTheory.IsNontransitivePMFTuple`,
  `PaperLib.ProbabilityTheory.IsBalancedNontransitivePMFTuple`,
  `PaperLib.ProbabilityTheory.tupleWinProb`, `PaperLib.ProbabilityTheory.IsBalancedDice`,
  `PaperLib.ProbabilityTheory.IsNontransitiveDice`,
  `PaperLib.ProbabilityTheory.IsBalancedNontransitiveDice`,
  `PaperLib.ProbabilityTheory.diceWinProb`,
  `PaperLib.ProbabilityTheory.not_isNontransitivePMFTuple_of_le_two`,
  `PaperLib.ProbabilityTheory.magicSquareDice`: cyclic indexing, balanced/nontransitive tuples,
  `n ≤ 2` impossibility, and concrete `5 / 9` nontransitive triple witness.

## References

* Joshua Rooney, *Winning Probabilities of Balanced and Nontransitive n-tuples of Dice*,
  arXiv:2505.21950 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Finset
open scoped BigOperators ENNReal NNReal

/-! ### Uniform Probability Mass Function from a Nonzero Multiset -/

section MultisetPMF

open _root_.Multiset

namespace PaperLib.Multiset

/-- Uniform probability mass function induced by drawing an element uniformly (with multiplicity)
from a nonzero multiset `s : Multiset α`, assigning mass `s.count a / s.card` to each `a : α`. -/
noncomputable def toUniformPMF {α : Type*} (s : _root_.Multiset α) (hs : s ≠ 0) : PMF α := by
  classical
  refine PMF.ofFinset (fun a ↦ (s.count a : ℝ≥0∞) / (s.card : ℝ≥0∞)) s.toFinset ?_ ?_
  · have hcard_pos : 0 < s.card := _root_.Multiset.card_pos.mpr hs
    have hcard_ne : (s.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    have hcard_top : (s.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top s.card
    have hsum_nat : ∑ a ∈ s.toFinset, s.count a = s.card :=
      _root_.Multiset.toFinset_sum_count_eq s
    calc
      ∑ a ∈ s.toFinset, (s.count a : ℝ≥0∞) / (s.card : ℝ≥0∞)
          = (∑ a ∈ s.toFinset, (s.count a : ℝ≥0∞)) / (s.card : ℝ≥0∞) := by
            simp only [ENNReal.div_eq_inv_mul, ← Finset.mul_sum]
      _ = (s.card : ℝ≥0∞) / (s.card : ℝ≥0∞) := by rw [← Nat.cast_sum, hsum_nat]
      _ = 1 := ENNReal.div_self hcard_ne hcard_top
  · intro a ha
    have hcnt : s.count a = 0 :=
      _root_.Multiset.count_eq_zero.mpr (_root_.Multiset.mem_toFinset.not.mp ha)
    simp [hcnt]

/-- Pointwise evaluation of `PaperLib.Multiset.toUniformPMF` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem toUniformPMF_apply {α : Type*} [inst : DecidableEq α] (s : _root_.Multiset α)
    (hs : s ≠ 0) (a : α) : toUniformPMF s hs a = (s.count a : ℝ≥0∞) / (s.card : ℝ≥0∞) := by
  unfold toUniformPMF
  rw [PMF.ofFinset_apply]
  congr 2
  exact congrArg (fun d ↦ @_root_.Multiset.count α d a s)
    (funext fun x ↦ funext fun y ↦ Subsingleton.elim _ _)

/-- Support of `PaperLib.Multiset.toUniformPMF`: an element has positive mass if and only if it
belongs to the multiset `s`. -/
theorem mem_support_toUniformPMF_iff {α : Type*} (s : _root_.Multiset α) (hs : s ≠ 0) (a : α) :
    a ∈ (toUniformPMF s hs).support ↔ a ∈ s := by
  classical
  have hcard_pos : 0 < s.card := _root_.Multiset.card_pos.mpr hs
  have hcard_top : (s.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top s.card
  rw [PMF.mem_support_iff, toUniformPMF_apply, ne_eq, ENNReal.div_eq_zero_iff]
  simp [hcard_top, _root_.Multiset.count_eq_zero]

end PaperLib.Multiset

end MultisetPMF

namespace PaperLib.ProbabilityTheory

/-! ### Pairwise Winning Probability on `PMF α` -/

section PMFWinProb

variable {α : Type*} [LinearOrder α]

/-- Exact pairwise winning probability `ℙ(X < Y)` for independent discrete random variables
`X ~ p` and `Y ~ q` taking values in a linearly ordered type `α`. -/
noncomputable def pmfWinProb (p q : PMF α) : ℝ :=
  ((p.bind fun a ↦ q.map fun b ↦ decide (a < b)) true).toReal

/-- Unfolding formula for `ProbabilityTheory.pmfWinProb`. -/
theorem pmfWinProb_def (p q : PMF α) :
    pmfWinProb p q = ((p.bind fun a ↦ q.map fun b ↦ decide (a < b)) true).toReal := by
  rfl

private lemma map_decide_lt_true (q : PMF α) (a : α) :
    (q.map fun b ↦ decide (a < b)) true = q.toOuterMeasure {b | a < b} := by
  rw [PMF.map_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun b ↦ ?_
  by_cases h : a < b <;> simp [h]

private lemma bind_map_decide_lt_true (p q : PMF α) :
    (p.bind fun a ↦ q.map fun b ↦ decide (a < b)) true =
      ∑' a, p a * q.toOuterMeasure {b | a < b} := by
  rw [PMF.bind_apply]
  exact tsum_congr fun a ↦ congrArg (p a * ·) (map_decide_lt_true q a)

/-- Pairwise winning probability is always nonnegative. -/
theorem pmfWinProb_nonneg (p q : PMF α) : 0 ≤ pmfWinProb p q :=
  ENNReal.toReal_nonneg

/-- Pairwise winning probability is at most `1`. -/
theorem pmfWinProb_le_one (p q : PMF α) : pmfWinProb p q ≤ 1 := by
  rw [pmfWinProb_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ true)

/-- Anti-symmetry bound on pairwise winning probabilities: because `X < Y` and `Y < X` are disjoint
events under the independent product law of `p` and `q`, their probabilities sum to at most `1`. -/
theorem pmfWinProb_add_pmfWinProb_swap_le_one (p q : PMF α) :
    pmfWinProb p q + pmfWinProb q p ≤ 1 := by
  let r : PMF (α × α) := p.bind fun a ↦ q.map fun b ↦ (a, b)
  let e₁ : PMF Bool := p.bind fun a ↦ q.map fun b ↦ decide (a < b)
  let e₂ : PMF Bool := q.bind fun b ↦ p.map fun a ↦ decide (b < a)
  have he₁ : e₁ true = r.toOuterMeasure {x : α × α | x.1 < x.2} := by
    simp only [e₁, r, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply,
      bind_map_decide_lt_true]
    rfl
  have he₂ : e₂ true = r.toOuterMeasure {x : α × α | x.2 < x.1} := by
    have hcomm : e₂ = p.bind fun a ↦ q.map fun b ↦ decide (b < a) := by
      simp only [e₂, PMF.map]
      exact PMF.bind_comm q p fun b a ↦ PMF.pure (decide (b < a))
    rw [hcomm, PMF.bind_apply]
    simp only [r, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
    refine tsum_congr fun a ↦ congrArg (p a * ·) ?_
    rw [PMF.map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun b ↦ ?_
    by_cases h : b < a <;> simp [h]
  have hsum_le : e₁ true + e₂ true ≤ 1 := by
    rw [he₁, he₂, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add, ← r.tsum_coe]
    refine tsum_le_tsum fun x ↦ ?_
    by_cases h₁ : x.1 < x.2
    · have h₂ : ¬ x.2 < x.1 := lt_asymm h₁
      simp [h₁, h₂]
    · by_cases h₂ : x.2 < x.1 <;> simp [h₁, h₂]
  rw [pmfWinProb_def, pmfWinProb_def,
    ← ENNReal.toReal_add (e₁.apply_ne_top true) (e₂.apply_ne_top true), ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top hsum_le

/-- A discrete random variable beats an independent copy of itself with probability at most
`1 / 2`. -/
theorem pmfWinProb_self_le_half (p : PMF α) : pmfWinProb p p ≤ 1 / 2 := by
  linarith [pmfWinProb_add_pmfWinProb_swap_le_one p p]

/-- Winning probability of a Dirac point mass `PMF.pure a` against an arbitrary `q : PMF α`. -/
theorem pmfWinProb_pure_left (a : α) (q : PMF α) :
    pmfWinProb (PMF.pure a) q = (q.toOuterMeasure {b | a < b}).toReal := by
  rw [pmfWinProb_def, PMF.pure_bind, map_decide_lt_true]

/-- Winning probability of an arbitrary `p : PMF α` against a Dirac point mass `PMF.pure b`. -/
theorem pmfWinProb_pure_right (p : PMF α) (b : α) :
    pmfWinProb p (PMF.pure b) = (p.toOuterMeasure {a | a < b}).toReal := by
  rw [pmfWinProb_def, bind_map_decide_lt_true, PMF.toOuterMeasure_apply]
  congr 1
  refine tsum_congr fun a ↦ ?_
  rw [PMF.toOuterMeasure_pure_apply]
  by_cases h : a < b <;> simp [h]

/-- Pairwise winning probability between two Dirac point masses `PMF.pure a` and `PMF.pure b`. -/
@[simp, grind =]
theorem pmfWinProb_pure_pure (a b : α) :
    pmfWinProb (PMF.pure a) (PMF.pure b) = if a < b then 1 else 0 := by
  rw [pmfWinProb_pure_left, PMF.toOuterMeasure_pure_apply]
  by_cases h : a < b <;> simp [h]

/-- Strict-monotone order invariance: pushing both distributions forward along a strictly
increasing map `f : α → β` preserves `pmfWinProb`. -/
theorem pmfWinProb_map_of_strictMono {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (p q : PMF α) : pmfWinProb (p.map f) (q.map f) = pmfWinProb p q := by
  rw [pmfWinProb_def, pmfWinProb_def, PMF.bind_map]
  congr 2
  refine congrArg p.bind (funext fun a ↦ ?_)
  rw [Function.comp_apply, PMF.map_comp]
  exact congrArg (fun g ↦ q.map g) (funext fun b ↦ by simp [hf.lt_iff_lt])

/-- Order-isomorphism invariance of `pmfWinProb`. -/
@[simp, grind =]
theorem pmfWinProb_map_of_orderIso {β : Type*} [LinearOrder β] (e : α ≃o β) (p q : PMF α) :
    pmfWinProb (p.map e) (q.map e) = pmfWinProb p q :=
  pmfWinProb_map_of_strictMono e.strictMono p q

/-- Exact left-factored finite-support summation formula for `pmfWinProb`: whenever `p` vanishes
outside `s` and `q` vanishes outside `t`,
`pmfWinProb p q = ∑ a ∈ s, (p a).toReal * ∑ b ∈ t with a < b, (q b).toReal`. -/
theorem pmfWinProb_eq_sum_of_support_subset {p q : PMF α} {s t : Finset α}
    (hp : ∀ a ∉ s, p a = 0) (hq : ∀ b ∉ t, q b = 0) :
    pmfWinProb p q = ∑ a ∈ s, (p a).toReal * ∑ b ∈ t with a < b, (q b).toReal := by
  have hq_outer (a : α) : q.toOuterMeasure {b | a < b} = ∑ b ∈ t with a < b, q b := by
    rw [PMF.toOuterMeasure_apply, tsum_eq_sum (s := t) fun b hb ↦ by simp [hq b hb],
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h : a < b <;> simp [h]
  have hbind : (p.bind fun a ↦ q.map fun b ↦ decide (a < b)) true =
      ∑ a ∈ s, p a * ∑ b ∈ t with a < b, q b := by
    rw [bind_map_decide_lt_true, tsum_eq_sum (s := s) fun a ha ↦ by simp [hp a ha]]
    exact Finset.sum_congr rfl fun a _ ↦ congrArg (p a * ·) (hq_outer a)
  rw [pmfWinProb_def, hbind, ENNReal.toReal_sum fun a _ ↦
    ENNReal.mul_ne_top (p.apply_ne_top a)
      (ENNReal.sum_ne_top.mpr fun b _ ↦ q.apply_ne_top b)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun b _ ↦ q.apply_ne_top b]

/-- Exact right-factored finite-support summation formula for `pmfWinProb`: whenever `p` vanishes
outside `s` and `q` vanishes outside `t`,
`pmfWinProb p q = ∑ b ∈ t, (q b).toReal * ∑ a ∈ s with a < b, (p a).toReal`. -/
theorem pmfWinProb_eq_sum_right_of_support_subset {p q : PMF α} {s t : Finset α}
    (hp : ∀ a ∉ s, p a = 0) (hq : ∀ b ∉ t, q b = 0) :
    pmfWinProb p q = ∑ b ∈ t, (q b).toReal * ∑ a ∈ s with a < b, (p a).toReal := by
  rw [pmfWinProb_eq_sum_of_support_subset hp hq]
  calc
    ∑ a ∈ s, (p a).toReal * ∑ b ∈ t with a < b, (q b).toReal
        = ∑ a ∈ s, ∑ b ∈ t, if a < b then (p a).toReal * (q b).toReal else 0 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_filter]
    _ = ∑ b ∈ t, ∑ a ∈ s, if a < b then (p a).toReal * (q b).toReal else 0 := Finset.sum_comm
    _ = ∑ b ∈ t, (q b).toReal * ∑ a ∈ s with a < b, (p a).toReal := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_filter]
          exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp [mul_comm]

/-- Exact finite-type summation formula for `pmfWinProb` when `[Fintype α]`. -/
theorem pmfWinProb_eq_sum [Fintype α] (p q : PMF α) :
    pmfWinProb p q = ∑ a : α, (p a).toReal * ∑ b : α with a < b, (q b).toReal :=
  pmfWinProb_eq_sum_of_support_subset (fun a ha ↦ absurd (Finset.mem_univ a) ha)
    (fun b hb ↦ absurd (Finset.mem_univ b) hb)

/-- Every `PMF α` concentrates strictly more than `1 - ε` of its real mass on some nonempty finite
subset intersecting `p.support` whenever `0 < ε`. -/
theorem exists_finset_sum_toReal_gt (p : PMF α) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset α, (∃ a ∈ s, a ∈ p.support) ∧ 1 - ε < ∑ a ∈ s, (p a).toReal := by
  obtain ⟨a₀, ha₀⟩ := p.support_nonempty
  by_cases hε1 : 1 ≤ ε
  · refine ⟨{a₀}, ⟨a₀, Finset.mem_singleton_self a₀, ha₀⟩, ?_⟩
    have hpos : 0 < (p a₀).toReal :=
      ENNReal.toReal_pos ((p.mem_support_iff a₀).mp ha₀) (p.apply_ne_top a₀)
    simp only [Finset.sum_singleton]
    linarith
  · push Not at hε1
    have hlt : ENNReal.ofReal (1 - ε) < ∑' a, p a := by
      rw [p.tsum_coe, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith) |>.mpr (by linarith)
    rw [tsum_eq_iSup_sum, lt_iSup_iff] at hlt
    obtain ⟨s₀, hs₀⟩ := hlt
    classical
    let s : Finset α := Insert.insert a₀ s₀
    refine ⟨s, ⟨a₀, Finset.mem_insert_self a₀ s₀, ha₀⟩, ?_⟩
    have hs_sum : ENNReal.ofReal (1 - ε) < ∑ a ∈ s, p a :=
      hs₀.trans_le (Finset.sum_le_sum_of_subset (Finset.subset_insert a₀ s₀))
    have hs_ne_top : ∑ a ∈ s, p a ≠ ⊤ := ENNReal.sum_ne_top.mpr fun a _ ↦ p.apply_ne_top a
    have hreal := (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hs_ne_top).mp hs_sum
    rwa [ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a] at hreal

private lemma outerMeasure_le_one {γ : Type*} (p : PMF γ) (u : Set γ) :
    p.toOuterMeasure u ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  exact (tsum_le_tsum fun a ↦ Set.indicator_le_self u p a).trans_eq p.tsum_coe

private lemma filter_ge_of_mem {γ : Type*} (p : PMF γ) {s : Finset γ}
    (hs : ∃ a ∈ (s : Set γ), a ∈ p.support) {a : γ} (ha : a ∈ s) :
    p a ≤ p.filter s hs a := by
  rw [PMF.filter_apply, Set.indicator_of_mem (Finset.mem_coe.mpr ha)]
  have hsum_le : ∑' a', (s : Set γ).indicator p a' ≤ 1 := by
    rw [← p.toOuterMeasure_apply]
    exact outerMeasure_le_one p s
  have hinv_ge : (1 : ℝ≥0∞) ≤ (∑' a', (s : Set γ).indicator p a')⁻¹ := by
    rw [← inv_one]
    exact ENNReal.inv_le_inv.mpr hsum_le
  simpa using mul_le_mul_right hinv_ge (p a)

private lemma outerMeasure_compl_finset_toReal {γ : Type*} (p : PMF γ) (s : Finset γ) :
    (p.toOuterMeasure (s : Set γ)ᶜ).toReal = 1 - ∑ a ∈ s, (p a).toReal := by
  classical
  have hadd : p.toOuterMeasure s + p.toOuterMeasure (s : Set γ)ᶜ = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add, ← p.tsum_coe]
    refine tsum_congr fun a ↦ ?_
    by_cases has : a ∈ (s : Set γ) <;> simp [has]
  have hs_top : p.toOuterMeasure s ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (outerMeasure_le_one p s)
  have hsc_top : p.toOuterMeasure (s : Set γ)ᶜ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (outerMeasure_le_one p (s : Set γ)ᶜ)
  have hreal : (p.toOuterMeasure s).toReal + (p.toOuterMeasure (s : Set γ)ᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add hs_top hsc_top, hadd, ENNReal.toReal_one]
  rw [PMF.toOuterMeasure_apply_finset,
    ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a] at hreal
  linarith

/-- Truncating `p` and `q` to finite subsets `s` and `t` via `PMF.filter` never decreases
`pmfWinProb` by more than the complementary tail masses `(1 - ∑ a ∈ s, (p a).toReal)` and
`(1 - ∑ b ∈ t, (q b).toReal)`. -/
theorem pmfWinProb_le_pmfWinProb_filter_add (p q : PMF α) {s t : Finset α}
    (hs : ∃ a ∈ (s : Set α), a ∈ p.support) (ht : ∃ b ∈ (t : Set α), b ∈ q.support) :
    pmfWinProb p q ≤ pmfWinProb (p.filter s hs) (q.filter t ht) +
      (1 - ∑ a ∈ s, (p a).toReal) + (1 - ∑ b ∈ t, (q b).toReal) := by
  let p' : PMF α := p.filter s hs
  let q' : PMF α := q.filter t ht
  have htrunc_le_filter :
      ∑ a ∈ s, (p a).toReal * ∑ b ∈ t with a < b, (q b).toReal ≤ pmfWinProb p' q' := by
    rw [pmfWinProb_eq_sum_of_support_subset
      (fun a ha ↦ PMF.filter_apply_eq_zero_of_notMem hs (Finset.mem_coe.not.mpr ha))
      (fun b hb ↦ PMF.filter_apply_eq_zero_of_notMem ht (Finset.mem_coe.not.mpr hb))]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    refine mul_le_mul (ENNReal.toReal_mono (p'.apply_ne_top a) (filter_ge_of_mem p hs ha)) ?_
      (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    exact Finset.sum_le_sum fun b hb ↦
      ENNReal.toReal_mono (q'.apply_ne_top b) (filter_ge_of_mem q ht (Finset.mem_filter.mp hb).1)
  classical
  have hq_split (a : α) :
      q.toOuterMeasure {b | a < b} ≤
        (∑ b ∈ t with a < b, q b) + q.toOuterMeasure (t : Set α)ᶜ := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
      show ∑ b ∈ t with a < b, q b = ∑' b, ({b | a < b} ∩ (t : Set α)).indicator q b by
        rw [tsum_eq_sum (s := t) fun b hb ↦ by simp [hb], Finset.sum_filter]
        exact Finset.sum_congr rfl fun b hb ↦ by by_cases h : a < b <;> simp [h, hb],
      ← tsum_add]
    refine tsum_le_tsum fun b ↦ ?_
    by_cases hbt : b ∈ t <;> by_cases hab : a < b <;> simp [hbt, hab]
  have hp_split :
      (p.bind fun a ↦ q.map fun b ↦ decide (a < b)) true ≤
        (∑ a ∈ s, p a * ∑ b ∈ t with a < b, q b) +
          p.toOuterMeasure (s : Set α)ᶜ + q.toOuterMeasure (t : Set α)ᶜ := by
    rw [bind_map_decide_lt_true]
    have hstep1 :
        ∑' a, p a * q.toOuterMeasure {b | a < b} ≤
          (∑' a, p a * ∑ b ∈ t with a < b, q b) + q.toOuterMeasure (t : Set α)ᶜ := by
      calc
        ∑' a, p a * q.toOuterMeasure {b | a < b}
            ≤ ∑' a, p a * ((∑ b ∈ t with a < b, q b) + q.toOuterMeasure (t : Set α)ᶜ) :=
              tsum_le_tsum fun a ↦ mul_le_mul_right (hq_split a) (p a)
        _ = (∑' a, p a * ∑ b ∈ t with a < b, q b) +
              (∑' a, p a) * q.toOuterMeasure (t : Set α)ᶜ := by
              simp only [left_distrib, tsum_add, ENNReal.tsum_mul_right]
        _ = (∑' a, p a * ∑ b ∈ t with a < b, q b) + q.toOuterMeasure (t : Set α)ᶜ := by
              rw [p.tsum_coe, one_mul]
    have hstep2 :
        ∑' a, p a * ∑ b ∈ t with a < b, q b ≤
          (∑ a ∈ s, p a * ∑ b ∈ t with a < b, q b) + p.toOuterMeasure (s : Set α)ᶜ := by
      have hsub_one (a : α) : ∑ b ∈ t with a < b, q b ≤ 1 :=
        (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
          ((sum_le_tsum t).trans_eq q.tsum_coe)
      rw [PMF.toOuterMeasure_apply,
        show ∑ a ∈ s, p a * ∑ b ∈ t with a < b, q b =
          ∑' a, (s : Set α).indicator (fun x ↦ p x * ∑ b ∈ t with x < b, q b) a by
          rw [tsum_eq_sum (s := s) fun a ha ↦ by simp [ha]]
          exact Finset.sum_congr rfl fun a ha ↦ by simp [ha],
        ← tsum_add]
      refine tsum_le_tsum fun a ↦ ?_
      by_cases has : a ∈ s
      · simp [has]
      · simp only [Finset.mem_coe, has, not_false_eq_true, Set.indicator_of_notMem, zero_add,
          Set.mem_compl_iff, Set.indicator_of_mem]
        simpa using mul_le_mul_right (hsub_one a) (p a)
    exact hstep1.trans (add_le_add_left hstep2 _)
  have hsum_top : ∑ a ∈ s, p a * ∑ b ∈ t with a < b, q b ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun a _ ↦
      ENNReal.mul_ne_top (p.apply_ne_top a) (ENNReal.sum_ne_top.mpr fun b _ ↦ q.apply_ne_top b)
  have hsc_top : p.toOuterMeasure (s : Set α)ᶜ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (outerMeasure_le_one p (s : Set α)ᶜ)
  have htc_top : q.toOuterMeasure (t : Set α)ᶜ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (outerMeasure_le_one q (t : Set α)ᶜ)
  have hrhs_top :
      (∑ a ∈ s, p a * ∑ b ∈ t with a < b, q b) +
        p.toOuterMeasure (s : Set α)ᶜ + q.toOuterMeasure (t : Set α)ᶜ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hsum_top, hsc_top⟩, htc_top⟩
  have htoReal := ENNReal.toReal_mono hrhs_top hp_split
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hsum_top, hsc_top⟩) htc_top,
    ENNReal.toReal_add hsum_top hsc_top,
    ENNReal.toReal_sum fun a _ ↦
      ENNReal.mul_ne_top (p.apply_ne_top a) (ENNReal.sum_ne_top.mpr fun b _ ↦ q.apply_ne_top b),
    outerMeasure_compl_finset_toReal p s, outerMeasure_compl_finset_toReal q t] at htoReal
  have hsum_real :
      (∑ a ∈ s, (p a * ∑ b ∈ t with a < b, q b).toReal) =
        ∑ a ∈ s, (p a).toReal * ∑ b ∈ t with a < b, (q b).toReal := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun b _ ↦ q.apply_ne_top b]
  rw [pmfWinProb_def]
  linarith [htoReal, hsum_real, htrunc_le_filter]

/-- Product-measure bridge: on any measurable space `α` with measurable singletons,
`pmfWinProb p q` equals `(p.toMeasure.prod q.toMeasure).real {x : α × α | x.1 < x.2}` without any
countability or order-topology assumption on `α`. -/
theorem pmfWinProb_eq_measureReal_prod [MeasurableSpace α] [MeasurableSingletonClass α]
    (p q : PMF α) :
    pmfWinProb p q = (p.toMeasure.prod q.toMeasure).real {x : α × α | x.1 < x.2} := by
  let r : PMF (α × α) := p.bind fun a ↦ q.map (Prod.mk a)
  have hr_meas : r.toMeasure = p.toMeasure.prod q.toMeasure := by
    refine (Measure.prod_eq fun u v hu hv ↦ ?_).symm
    rw [PMF.toMeasure_bind_apply _ _ (u ×ˢ v) (hu.prod hv)]
    have hpoint (a : α) :
        (q.map (Prod.mk a)).toMeasure (u ×ˢ v) = u.indicator (fun _ ↦ q.toMeasure v) a := by
      rw [PMF.toMeasure_map_apply _ _ _ measurable_prodMk_left (hu.prod hv)]
      by_cases hau : a ∈ u
      · have hpre : Prod.mk a ⁻¹' (u ×ˢ v) = v := by ext b; simp [hau]
        rw [hpre, Set.indicator_of_mem hau]
      · have hpre : Prod.mk a ⁻¹' (u ×ˢ v) = ∅ := by ext b; simp [hau]
        rw [hpre, measure_empty, Set.indicator_of_notMem hau]
    calc
      ∑' a, p a * (q.map (Prod.mk a)).toMeasure (u ×ˢ v)
          = ∑' a, u.indicator p a * q.toMeasure v := by
            refine tsum_congr fun a ↦ ?_
            rw [hpoint a]
            by_cases hau : a ∈ u <;> simp [hau]
      _ = (∑' a, u.indicator p a) * q.toMeasure v := ENNReal.tsum_mul_right
      _ = p.toMeasure u * q.toMeasure v := by rw [p.toMeasure_apply hu]
  have hr_eval :
      r.toOuterMeasure {x : α × α | x.1 < x.2} =
        (p.bind fun a ↦ q.map fun b ↦ decide (a < b)) true := by
    simp only [r, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply,
      bind_map_decide_lt_true]
    rfl
  rw [Measure.real, ← hr_meas, r.toMeasure_apply_eq_toOuterMeasure, hr_eval, pmfWinProb_def]

end PMFWinProb

/-! ### Genuine Discrete Uniform Dice (`UniformDie α`) and Multiset Dice (`MultisetDie α`) -/

section Dice

/-- A genuine discrete uniform die over `α`, modeled as a finite nonempty support `faces : Finset α`
assigned equal probability `1 / faces.card` on each face. -/
@[ext]
structure UniformDie (α : Type*) where
  /-- The finite set of face labels carried by the uniform die. -/
  faces : Finset α
  /-- Nonemptiness of the face set. -/
  nonempty : faces.Nonempty

namespace UniformDie

/-- Number of sides (distinct equally-likely faces) of a uniform die. -/
def sides {α : Type*} (d : UniformDie α) : ℕ :=
  d.faces.card

/-- Unfolding formula for `UniformDie.sides`. -/
theorem sides_def {α : Type*} (d : UniformDie α) : d.sides = d.faces.card := by
  rfl

/-- Every `UniformDie` has strictly positive number of sides. -/
@[simp]
theorem sides_pos {α : Type*} (d : UniformDie α) : 0 < d.sides :=
  d.nonempty.card_pos

/-- The number of sides of a `UniformDie` is nonzero. -/
@[simp]
theorem sides_ne_zero {α : Type*} (d : UniformDie α) : d.sides ≠ 0 :=
  d.sides_pos.ne'

/-- Canonical `PMF α` of a uniform die `d`, placing probability `(d.faces.card : ℝ≥0∞)⁻¹` on each
face `a ∈ d.faces` and `0` elsewhere. -/
noncomputable def toPMF {α : Type*} (d : UniformDie α) : PMF α := by
  classical
  refine PMF.ofFinset (fun a ↦ if a ∈ d.faces then (d.faces.card : ℝ≥0∞)⁻¹ else 0) d.faces ?_ ?_
  · have hcongr : (∑ a ∈ d.faces, if a ∈ d.faces then (d.faces.card : ℝ≥0∞)⁻¹ else 0) =
        ∑ _a ∈ d.faces, (d.faces.card : ℝ≥0∞)⁻¹ :=
      Finset.sum_congr rfl fun a ha ↦ by simp [ha]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr d.sides_ne_zero)
      (ENNReal.natCast_ne_top d.faces.card)
  · intro a ha
    simp [ha]

/-- Pointwise evaluation of `UniformDie.toPMF` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem toPMF_apply {α : Type*} [DecidableEq α] (d : UniformDie α) (a : α) :
    d.toPMF a = if a ∈ d.faces then (d.faces.card : ℝ≥0∞)⁻¹ else 0 := by
  unfold toPMF
  rw [PMF.ofFinset_apply]
  by_cases ha : a ∈ d.faces <;> simp [ha]

/-- Evaluation of `UniformDie.toPMF` on a face `a ∈ d.faces`. -/
theorem toPMF_apply_of_mem {α : Type*} (d : UniformDie α) {a : α} (ha : a ∈ d.faces) :
    d.toPMF a = (d.faces.card : ℝ≥0∞)⁻¹ := by
  classical
  simp [toPMF_apply, ha]

/-- Evaluation of `UniformDie.toPMF` off `d.faces`. -/
theorem toPMF_apply_of_notMem {α : Type*} (d : UniformDie α) {a : α} (ha : a ∉ d.faces) :
    d.toPMF a = 0 := by
  classical
  simp [toPMF_apply, ha]

/-- Support of `d.toPMF` equals `(d.faces : Set α)`. -/
@[simp]
theorem support_toPMF {α : Type*} (d : UniformDie α) : d.toPMF.support = (d.faces : Set α) := by
  ext a
  rw [PMF.mem_support_iff]
  by_cases ha : a ∈ d.faces
  · simp [toPMF_apply_of_mem d ha, ha, ENNReal.natCast_ne_top]
  · simp [toPMF_apply_of_notMem d ha, ha]

/-- Canonical discrete uniform measure `MeasureTheory.Measure.uniformOfFinset d.faces` associated
with a `UniformDie`. -/
noncomputable def toMeasure {α : Type*} [MeasurableSpace α] (d : UniformDie α) : Measure α :=
  Measure.uniformOfFinset d.faces

/-- Unfolding formula for `UniformDie.toMeasure`. -/
theorem toMeasure_def {α : Type*} [MeasurableSpace α] (d : UniformDie α) :
    d.toMeasure = Measure.uniformOfFinset d.faces := by
  rfl

/-- On any measurable space with measurable singletons, the measure generated by `d.toPMF` agrees
with `d.toMeasure = Measure.uniformOfFinset d.faces`. -/
@[simp]
theorem toPMF_toMeasure {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (d : UniformDie α) : d.toPMF.toMeasure = d.toMeasure := by
  classical
  ext s hs
  rw [d.toPMF.toMeasure_apply hs, toMeasure_def, Measure.uniformOfFinset_apply,
    tsum_eq_sum (s := d.faces) fun a ha ↦ by simp [toPMF_apply_of_notMem d ha]]
  calc
    ∑ x ∈ d.faces, s.indicator d.toPMF x
        = ∑ x ∈ d.faces with x ∈ s, (d.faces.card : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          by_cases hxs : x ∈ s <;> simp [hxs, toPMF_apply_of_mem d hx]
    _ = (#{x ∈ d.faces | x ∈ s} : ℝ≥0∞) / (#d.faces : ℝ≥0∞) := by
          simp only [div_eq_mul_inv, Finset.sum_const, nsmul_eq_mul]

/-- Pairwise winning probability `ℙ(X < Y)` of uniform die `d₁` against uniform die `d₂`. -/
noncomputable def winProb {α : Type*} [LinearOrder α] (d₁ d₂ : UniformDie α) : ℝ :=
  pmfWinProb d₁.toPMF d₂.toPMF

/-- Unfolding formula for `UniformDie.winProb`. -/
theorem winProb_def {α : Type*} [LinearOrder α] (d₁ d₂ : UniformDie α) :
    d₁.winProb d₂ = pmfWinProb d₁.toPMF d₂.toPMF := by
  rfl

/-- Exact combinatorial face-pair counting formula for `UniformDie.winProb`: the probability that
`d₁` beats `d₂` equals the number of strictly ordered face pairs `(x, y) ∈ d₁.faces ×ˢ d₂.faces`
with `x < y`, divided by `d₁.sides * d₂.sides`. -/
theorem winProb_eq_card_div {α : Type*} [LinearOrder α] (d₁ d₂ : UniformDie α) :
    d₁.winProb d₂ =
      (((d₁.faces ×ˢ d₂.faces).filter fun p ↦ p.1 < p.2).card : ℝ) /
        ((d₁.sides * d₂.sides : ℕ) : ℝ) := by
  rw [winProb_def,
    pmfWinProb_eq_sum_of_support_subset (fun a ha ↦ d₁.toPMF_apply_of_notMem ha)
      (fun b hb ↦ d₂.toPMF_apply_of_notMem hb)]
  have hval₁ (a : α) (ha : a ∈ d₁.faces) : (d₁.toPMF a).toReal = (d₁.sides : ℝ)⁻¹ := by
    rw [d₁.toPMF_apply_of_mem ha, ENNReal.toReal_inv, ENNReal.toReal_natCast, sides_def]
  have hval₂ (b : α) (hb : b ∈ d₂.faces) : (d₂.toPMF b).toReal = (d₂.sides : ℝ)⁻¹ := by
    rw [d₂.toPMF_apply_of_mem hb, ENNReal.toReal_inv, ENNReal.toReal_natCast, sides_def]
  have hcard :
      ((d₁.faces ×ˢ d₂.faces).filter fun p ↦ p.1 < p.2).card =
        ∑ a ∈ d₁.faces, (d₂.faces.filter fun b ↦ a < b).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
  calc
    ∑ a ∈ d₁.faces, (d₁.toPMF a).toReal * ∑ b ∈ d₂.faces with a < b, (d₂.toPMF b).toReal
        = ∑ a ∈ d₁.faces, (d₁.sides : ℝ)⁻¹ *
            (((d₂.faces.filter fun b ↦ a < b).card : ℝ) * (d₂.sides : ℝ)⁻¹) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [hval₁ a ha]
          congr 1
          calc
            ∑ b ∈ d₂.faces with a < b, (d₂.toPMF b).toReal
                = ∑ b ∈ d₂.faces with a < b, (d₂.sides : ℝ)⁻¹ :=
                  Finset.sum_congr rfl fun b hb ↦ hval₂ b (Finset.mem_filter.mp hb).1
            _ = ((d₂.faces.filter fun b ↦ a < b).card : ℝ) * (d₂.sides : ℝ)⁻¹ := by
                  rw [Finset.sum_const, nsmul_eq_mul]
    _ = (∑ a ∈ d₁.faces, ((d₂.faces.filter fun b ↦ a < b).card : ℝ)) /
          ((d₁.sides * d₂.sides : ℕ) : ℝ) := by
          push_cast
          rw [div_eq_mul_inv, mul_inv, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (((d₁.faces ×ˢ d₂.faces).filter fun p ↦ p.1 < p.2).card : ℝ) /
          ((d₁.sides * d₂.sides : ℕ) : ℝ) := by
          rw [hcard]
          push_cast
          rfl

/-- Positive-integer support predicate on `UniformDie ℕ`: every face label is strictly positive. -/
@[expose]
def IsPosSupported (d : UniformDie ℕ) : Prop :=
  ∀ x ∈ d.faces, 0 < x

/-- Unfolding characterization of `UniformDie.IsPosSupported`. -/
@[grind =]
theorem isPosSupported_iff {d : UniformDie ℕ} :
    d.IsPosSupported ↔ ∀ x ∈ d.faces, 0 < x :=
  Iff.rfl

/-- Canonical equivalence between uniform dice on `ℕ+` and positive-integer-supported uniform dice
on `ℕ`. -/
@[expose]
def pnatEquivPosSupported : UniformDie ℕ+ ≃ {d : UniformDie ℕ // ∀ x ∈ d.faces, 0 < x} where
  toFun d :=
    ⟨⟨d.faces.map ⟨PNat.val, PNat.coe_injective⟩, d.nonempty.map⟩, by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
      exact y.pos⟩
  invFun d :=
    ⟨d.val.faces.attach.map
        { toFun := fun x : {x // x ∈ d.val.faces} ↦ (⟨x.val, d.property x.val x.property⟩ : ℕ+)
          inj' := fun x₁ x₂ h ↦ Subtype.ext (congrArg PNat.val h) },
      d.val.nonempty.attach.map⟩
  left_inv d := by
    ext y
    simp only [Finset.mem_map, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨⟨n, hn⟩, hval⟩
      rcases Finset.mem_map.mp hn with ⟨z, hz, rfl⟩
      have hzy : z = y := PNat.eq (congrArg PNat.val hval)
      exact hzy ▸ hz
    · intro hy
      exact ⟨⟨y.val, Finset.mem_map.mpr ⟨y, hy, rfl⟩⟩, PNat.eq rfl⟩
  right_inv d := by
    ext n
    simp only [Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk, true_and]
    constructor
    · rintro ⟨_, ⟨⟨m, hm⟩, hmk⟩, hval⟩
      have hmn : m = n := by
        calc
          m = (⟨m, d.property m hm⟩ : ℕ+).val := rfl
          _ = _ := congrArg PNat.val hmk
          _ = n := hval
      exact hmn ▸ hm
    · intro hn
      exact ⟨⟨n, d.property n hn⟩, ⟨⟨n, hn⟩, rfl⟩, rfl⟩

/-- Forward face-set evaluation of `UniformDie.pnatEquivPosSupported`. -/
@[simp]
theorem faces_pnatEquivPosSupported_apply (d : UniformDie ℕ+) :
    (pnatEquivPosSupported d).val.faces = d.faces.map ⟨PNat.val, PNat.coe_injective⟩ := by
  simp [pnatEquivPosSupported]

/-- Winning probability is preserved by `UniformDie.pnatEquivPosSupported`. -/
@[simp]
theorem winProb_pnatEquivPosSupported (d₁ d₂ : UniformDie ℕ+) :
    (pnatEquivPosSupported d₁).val.winProb (pnatEquivPosSupported d₂).val = d₁.winProb d₂ := by
  have hmap (d : UniformDie ℕ+) :
      (pnatEquivPosSupported d).val.toPMF = d.toPMF.map PNat.val := by
    ext n
    rw [PMF.map_apply]
    by_cases hn : n ∈ (pnatEquivPosSupported d).val.faces
    · rw [toPMF_apply_of_mem _ hn]
      rw [faces_pnatEquivPosSupported_apply] at hn ⊢
      rw [Finset.card_map]
      rcases Finset.mem_map.mp hn with ⟨y, hy, rfl⟩
      rw [tsum_eq_single y]
      · simp [toPMF_apply_of_mem d hy]
      · intro z hzy
        have hval : (y : ℕ) ≠ (z : ℕ) := PNat.coe_injective.ne hzy.symm
        simp [hval]
    · rw [toPMF_apply_of_notMem _ hn]
      rw [faces_pnatEquivPosSupported_apply] at hn
      symm
      rw [tsum_eq_zero_iff]
      intro y
      by_cases hny : n = y.val
      · subst hny
        have hy : y ∉ d.faces := fun hy ↦ hn (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
        simp [toPMF_apply_of_notMem d hy]
      · simp [hny]
  have hmono : StrictMono (PNat.val : ℕ+ → ℕ) := fun _ _ h ↦ h
  rw [winProb_def, winProb_def, hmap d₁, hmap d₂, pmfWinProb_map_of_strictMono hmono]

end UniformDie

/-- A discrete die over `α` allowing repeated face labels with multiplicity, modeled as a nonzero
multiset `faces : Multiset α`. -/
@[ext]
structure MultisetDie (α : Type*) where
  /-- Multiset of face labels (counting multiplicity). -/
  faces : _root_.Multiset α
  /-- Nonemptiness (`faces ≠ 0`) of the multiset of faces. -/
  ne_zero : faces ≠ 0

namespace MultisetDie

/-- Total number of sides (counting multiplicity) of a `MultisetDie`. -/
def sides {α : Type*} (d : MultisetDie α) : ℕ :=
  d.faces.card

/-- Unfolding formula for `MultisetDie.sides`. -/
theorem sides_def {α : Type*} (d : MultisetDie α) : d.sides = d.faces.card := by
  rfl

/-- Every `MultisetDie` has strictly positive number of sides. -/
@[simp]
theorem sides_pos {α : Type*} (d : MultisetDie α) : 0 < d.sides :=
  _root_.Multiset.card_pos.mpr d.ne_zero

/-- Number of sides of a `MultisetDie` is nonzero. -/
@[simp]
theorem sides_ne_zero {α : Type*} (d : MultisetDie α) : d.sides ≠ 0 :=
  d.sides_pos.ne'

/-- Canonical `PMF α` of a `MultisetDie`, assigning probability `d.faces.count a / d.sides` to each
label `a : α`. -/
noncomputable def toPMF {α : Type*} (d : MultisetDie α) : PMF α :=
  PaperLib.Multiset.toUniformPMF d.faces d.ne_zero

/-- Unfolding formula for `MultisetDie.toPMF`. -/
theorem toPMF_def {α : Type*} (d : MultisetDie α) :
    d.toPMF = PaperLib.Multiset.toUniformPMF d.faces d.ne_zero := by
  rfl

/-- Pointwise evaluation of `MultisetDie.toPMF`. -/
@[simp, grind =]
theorem toPMF_apply {α : Type*} [DecidableEq α] (d : MultisetDie α) (a : α) :
    d.toPMF a = (d.faces.count a : ℝ≥0∞) / (d.faces.card : ℝ≥0∞) :=
  PaperLib.Multiset.toUniformPMF_apply d.faces d.ne_zero a

/-- Canonical discrete measure `MeasureTheory.Measure.ofMultiset d.faces` associated with a
`MultisetDie`. -/
noncomputable def toMeasure {α : Type*} [MeasurableSpace α] (d : MultisetDie α) : Measure α :=
  Measure.ofMultiset d.faces

/-- Unfolding formula for `MultisetDie.toMeasure`. -/
theorem toMeasure_def {α : Type*} [MeasurableSpace α] (d : MultisetDie α) :
    d.toMeasure = Measure.ofMultiset d.faces := by
  rfl

/-- On any measurable space, `d.toPMF.toMeasure` coincides with
`d.toMeasure = Measure.ofMultiset d.faces`. -/
@[simp]
theorem toPMF_toMeasure {α : Type*} [MeasurableSpace α]
    (d : MultisetDie α) : d.toPMF.toMeasure = d.toMeasure := by
  classical
  ext s hs
  have hsum (t : Finset α) (g : α → Measure α) : (∑ a ∈ t, g a) s = ∑ a ∈ t, g a s := by
    induction t using Finset.cons_induction <;> simp [*]
  rw [d.toPMF.toMeasure_apply hs, toMeasure_def, Measure.ofMultiset, hsum,
    tsum_eq_sum (s := d.faces.toFinset) fun a ha ↦ by
      have hcnt : d.faces.count a = 0 :=
        _root_.Multiset.count_eq_zero.mpr (_root_.Multiset.mem_toFinset.not.mp ha)
      simp [hcnt]]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases has : a ∈ s <;> simp [has, Measure.dirac_apply' _ hs]

/-- Pairwise winning probability `ℙ(X < Y)` between two multiset dice `d₁` and `d₂`. -/
noncomputable def winProb {α : Type*} [LinearOrder α] (d₁ d₂ : MultisetDie α) : ℝ :=
  pmfWinProb d₁.toPMF d₂.toPMF

/-- Unfolding formula for `MultisetDie.winProb`. -/
theorem winProb_def {α : Type*} [LinearOrder α] (d₁ d₂ : MultisetDie α) :
    d₁.winProb d₂ = pmfWinProb d₁.toPMF d₂.toPMF := by
  rfl

/-- Exact combinatorial face-pair counting formula for `MultisetDie.winProb`: the probability that
`d₁` beats `d₂` equals the multiplicity-counted number of pairs `(x, y)` in `d₁.faces ×ˢ d₂.faces`
with `x < y`, divided by `d₁.sides * d₂.sides`. -/
theorem winProb_eq_card_div {α : Type*} [LinearOrder α] (d₁ d₂ : MultisetDie α) :
    d₁.winProb d₂ =
      (((d₁.faces ×ˢ d₂.faces).filter fun p ↦ p.1 < p.2).card : ℝ) /
        ((d₁.sides * d₂.sides : ℕ) : ℝ) := by
  classical
  rw [winProb_def,
    pmfWinProb_eq_sum_of_support_subset
      (s := d₁.faces.toFinset) (t := d₂.faces.toFinset)
      (fun a ha ↦ by
        simp [_root_.Multiset.count_eq_zero.mpr (_root_.Multiset.mem_toFinset.not.mp ha)])
      (fun b hb ↦ by
        simp [_root_.Multiset.count_eq_zero.mpr (_root_.Multiset.mem_toFinset.not.mp hb)])]
  have hval₁ (a : α) : (d₁.toPMF a).toReal = (d₁.faces.count a : ℝ) / (d₁.sides : ℝ) := by
    rw [toPMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, sides_def]
  have hval₂ (b : α) : (d₂.toPMF b).toReal = (d₂.faces.count b : ℝ) / (d₂.sides : ℝ) := by
    rw [toPMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, sides_def]
  have hinner (a : α) :
      ∑ b ∈ d₂.faces.toFinset with a < b, (d₂.faces.count b : ℝ) =
        ((d₂.faces.filter fun b ↦ a < b).card : ℝ) := by
    norm_cast
    calc
      ∑ b ∈ d₂.faces.toFinset with a < b, d₂.faces.count b
          = ∑ b ∈ d₂.faces.toFinset, (d₂.faces.filter fun b ↦ a < b).count b := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            by_cases hab : a < b
            · simp [_root_.Multiset.count_filter_of_pos hab, hab]
            · simp [hab]
      _ = (d₂.faces.filter fun b ↦ a < b).card := by
            have hsub : (d₂.faces.filter fun b ↦ a < b).toFinset ⊆ d₂.faces.toFinset :=
              fun b hb ↦ _root_.Multiset.mem_toFinset.mpr
                (_root_.Multiset.mem_of_mem_filter (_root_.Multiset.mem_toFinset.mp hb))
            rw [← Finset.sum_subset hsub fun b _ hb ↦
              _root_.Multiset.count_eq_zero.mpr (_root_.Multiset.mem_toFinset.not.mp hb)]
            exact _root_.Multiset.toFinset_sum_count_eq _
  have houter :
      ∑ a ∈ d₁.faces.toFinset, d₁.faces.count a * (d₂.faces.filter fun b ↦ a < b).card =
        ((d₁.faces ×ˢ d₂.faces).filter fun p ↦ p.1 < p.2).card := by
    have h1 :
        ∑ a ∈ d₁.faces.toFinset, d₁.faces.count a * (d₂.faces.filter fun b ↦ a < b).card =
          (d₁.faces.map fun a ↦ (d₂.faces.filter fun b ↦ a < b).card).sum := by
      simpa [smul_eq_mul] using
        (Finset.sum_multiset_map_count d₁.faces fun a ↦ (d₂.faces.filter fun b ↦ a < b).card).symm
    rw [h1]
    have hprod :
        ((d₁.faces ×ˢ d₂.faces).filter fun p ↦ p.1 < p.2) =
          d₁.faces.bind fun a ↦ (d₂.faces.filter fun b ↦ a < b).map fun b ↦ (a, b) := by
      change _root_.Multiset.filter (fun p : α × α ↦ p.1 < p.2)
        (_root_.Multiset.product d₁.faces d₂.faces) = _
      rw [_root_.Multiset.product, _root_.Multiset.filter_bind]
      congr 1
      ext a : 1
      rw [_root_.Multiset.filter_map]
      exact congrArg (_root_.Multiset.map (Prod.mk a))
        (_root_.Multiset.filter_congr (p := (fun p : α × α ↦ p.1 < p.2) ∘ Prod.mk a)
          (q := fun b ↦ a < b) fun _ _ ↦ Iff.rfl)
    rw [hprod, _root_.Multiset.card_bind]
    simp
  calc
    ∑ a ∈ d₁.faces.toFinset,
        (d₁.toPMF a).toReal * ∑ b ∈ d₂.faces.toFinset with a < b, (d₂.toPMF b).toReal
        = ∑ a ∈ d₁.faces.toFinset,
            ((d₁.faces.count a : ℝ) / (d₁.sides : ℝ)) *
              (((d₂.faces.filter fun b ↦ a < b).card : ℝ) / (d₂.sides : ℝ)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hval₁ a]
          congr 1
          calc
            ∑ b ∈ d₂.faces.toFinset with a < b, (d₂.toPMF b).toReal
                = ∑ b ∈ d₂.faces.toFinset with a < b, (d₂.faces.count b : ℝ) / (d₂.sides : ℝ) :=
                  Finset.sum_congr rfl fun b _ ↦ hval₂ b
            _ = (∑ b ∈ d₂.faces.toFinset with a < b, (d₂.faces.count b : ℝ)) / (d₂.sides : ℝ) := by
                  rw [← Finset.sum_div]
            _ = ((d₂.faces.filter fun b ↦ a < b).card : ℝ) / (d₂.sides : ℝ) := by rw [hinner a]
    _ = (∑ a ∈ d₁.faces.toFinset,
          (d₁.faces.count a : ℝ) * ((d₂.faces.filter fun b ↦ a < b).card : ℝ)) /
          ((d₁.sides * d₂.sides : ℕ) : ℝ) := by
          push_cast
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ = (((d₁.faces ×ˢ d₂.faces).filter fun p ↦ p.1 < p.2).card : ℝ) /
          ((d₁.sides * d₂.sides : ℕ) : ℝ) := by
          rw [← houter]
          push_cast
          rfl

end MultisetDie

/-- Canonical embedding of a distinct-face `UniformDie α` as a `MultisetDie α` with multiplicity `1`
on each face. -/
@[expose]
def UniformDie.toMultisetDie {α : Type*} (d : UniformDie α) : MultisetDie α where
  faces := d.faces.val
  ne_zero := by
    rcases d.nonempty with ⟨x, hx⟩
    exact _root_.Multiset.ne_zero_iff_exists_mem.mpr ⟨x, hx⟩

/-- Embedding a `UniformDie` as a `MultisetDie` preserves `sides`. -/
@[simp]
theorem UniformDie.sides_toMultisetDie {α : Type*} (d : UniformDie α) :
    d.toMultisetDie.sides = d.sides := by
  rfl

/-- Embedding a `UniformDie` as a `MultisetDie` preserves `toPMF`. -/
@[simp]
theorem UniformDie.toPMF_toMultisetDie {α : Type*} (d : UniformDie α) :
    d.toMultisetDie.toPMF = d.toPMF := by
  classical
  ext a
  rw [MultisetDie.toPMF_apply, UniformDie.toPMF_apply]
  change (d.faces.val.count a : ℝ≥0∞) / (d.faces.card : ℝ≥0∞) = _
  by_cases ha : a ∈ d.faces
  · have hcnt : d.faces.val.count a = 1 :=
      _root_.Multiset.count_eq_one_of_mem d.faces.nodup ha
    simp [ha, hcnt]
  · simp [ha]

/-- Embedding uniform dice as multiset dice preserves `winProb`. -/
@[simp]
theorem UniformDie.winProb_toMultisetDie {α : Type*} [LinearOrder α] (d₁ d₂ : UniformDie α) :
    d₁.toMultisetDie.winProb d₂.toMultisetDie = d₁.winProb d₂ := by
  rw [MultisetDie.winProb_def, UniformDie.winProb_def, toPMF_toMultisetDie, toPMF_toMultisetDie]

end Dice

/-! ### Cyclic Indexing and Balanced / Nontransitive Tuples -/

section CyclicTuples

/-- Forward cyclic successor `i ↦ (i + 1) mod n` on `Fin n` without any `[NeZero n]` typeclass
assumption (`i.pos` supplies `0 < n` directly from the inhabitant `i : Fin n`). -/
@[expose]
def diceCyclicNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩

/-- Backward cyclic predecessor `i ↦ (i + n - 1) mod n` on `Fin n` without any `[NeZero n]`
typeclass assumption. -/
@[expose]
def diceCyclicPrev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ i.pos⟩

/-- Underlying natural value of `diceCyclicNext i`. -/
@[simp, grind =]
theorem val_diceCyclicNext {n : ℕ} (i : Fin n) : (diceCyclicNext i).val = (i.val + 1) % n :=
  rfl

/-- Underlying natural value of `diceCyclicPrev i`. -/
@[simp, grind =]
theorem val_diceCyclicPrev {n : ℕ} (i : Fin n) : (diceCyclicPrev i).val = (i.val + n - 1) % n :=
  rfl

/-- When `i.1 + 1 < n`, `(diceCyclicNext i).1 = i.1 + 1`. -/
theorem val_diceCyclicNext_of_lt {n : ℕ} {i : Fin n} (hi : i.val + 1 < n) :
    (diceCyclicNext i).val = i.val + 1 :=
  Nat.mod_eq_of_lt hi

/-- At the last index `i.1 + 1 = n`, `(diceCyclicNext i).1 = 0`. -/
theorem val_diceCyclicNext_of_eq {n : ℕ} {i : Fin n} (hi : i.val + 1 = n) :
    (diceCyclicNext i).val = 0 := by
  simp [diceCyclicNext, hi]

/-- When `0 < i.1`, `(diceCyclicPrev i).1 = i.1 - 1`. -/
theorem val_diceCyclicPrev_of_pos {n : ℕ} {i : Fin n} (hi : 0 < i.val) :
    (diceCyclicPrev i).val = i.val - 1 := by
  have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
  rw [val_diceCyclicPrev, h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- At `i.1 = 0`, `(diceCyclicPrev i).1 = n - 1`. -/
theorem val_diceCyclicPrev_of_eq_zero {n : ℕ} {i : Fin n} (hi : i.val = 0) :
    (diceCyclicPrev i).val = n - 1 := by
  have hn : 0 < n := i.pos
  rw [val_diceCyclicPrev, hi, zero_add, Nat.mod_eq_of_lt (by omega)]

/-- `diceCyclicNext` is the right inverse of `diceCyclicPrev`. -/
@[simp, grind =]
theorem diceCyclicNext_diceCyclicPrev {n : ℕ} (i : Fin n) :
    diceCyclicNext (diceCyclicPrev i) = i := by
  ext
  by_cases hi : 0 < i.val
  · rw [val_diceCyclicNext, val_diceCyclicPrev_of_pos hi, show i.val - 1 + 1 = i.val by omega,
      Nat.mod_eq_of_lt i.isLt]
  · have hi0 : i.val = 0 := by omega
    have hn : 0 < n := i.pos
    rw [val_diceCyclicNext, val_diceCyclicPrev_of_eq_zero hi0, show n - 1 + 1 = n by omega,
      Nat.mod_self, hi0]

/-- `diceCyclicPrev` is the left inverse of `diceCyclicNext`. -/
@[simp, grind =]
theorem diceCyclicPrev_diceCyclicNext {n : ℕ} (i : Fin n) :
    diceCyclicPrev (diceCyclicNext i) = i := by
  ext
  by_cases hi : i.val + 1 < n
  · rw [val_diceCyclicPrev_of_pos (by rw [val_diceCyclicNext_of_lt hi]; omega),
      val_diceCyclicNext_of_lt hi]
    omega
  · have hieq : i.val + 1 = n := by omega
    rw [val_diceCyclicPrev_of_eq_zero (val_diceCyclicNext_of_eq hieq)]
    omega

/-- Bundled permutation equivalence on `Fin n` induced by `diceCyclicNext` and `diceCyclicPrev`. -/
@[expose]
def diceCyclicNextEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun := diceCyclicNext
  invFun := diceCyclicPrev
  left_inv := diceCyclicPrev_diceCyclicNext
  right_inv := diceCyclicNext_diceCyclicPrev

/-- Forward evaluation of `diceCyclicNextEquiv`. -/
@[simp]
theorem diceCyclicNextEquiv_apply {n : ℕ} (i : Fin n) :
    diceCyclicNextEquiv n i = diceCyclicNext i :=
  rfl

/-- Inverse evaluation of `diceCyclicNextEquiv`. -/
@[simp]
theorem diceCyclicNextEquiv_symm_apply {n : ℕ} (i : Fin n) :
    (diceCyclicNextEquiv n).symm i = diceCyclicPrev i :=
  rfl

/-- For `2 ≤ n`, `diceCyclicNext i ≠ i` for every `i : Fin n`. -/
theorem diceCyclicNext_ne_self_of_two_le {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    diceCyclicNext i ≠ i := by
  intro h
  have hval : (diceCyclicNext i).val = i.val := congrArg Fin.val h
  by_cases hi : i.val + 1 < n
  · rw [val_diceCyclicNext_of_lt hi] at hval
    omega
  · have hieq : i.val + 1 = n := by omega
    rw [val_diceCyclicNext_of_eq hieq] at hval
    omega

section PMFTuples

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- An `n`-tuple `A : Fin n → PMF α` is *balanced* if every cyclic edge `A i` against
`A (diceCyclicNext i)` has the exact same pairwise winning probability. -/
@[expose]
def IsBalancedPMFTuple (A : Fin n → PMF α) : Prop :=
  ∀ i j : Fin n, pmfWinProb (A i) (A (diceCyclicNext i)) = pmfWinProb (A j) (A (diceCyclicNext j))

/-- Unfolding characterization of `IsBalancedPMFTuple`. -/
@[grind =]
theorem isBalancedPMFTuple_iff {A : Fin n → PMF α} :
    IsBalancedPMFTuple A ↔
      ∀ i j : Fin n,
        pmfWinProb (A i) (A (diceCyclicNext i)) = pmfWinProb (A j) (A (diceCyclicNext j)) :=
  Iff.rfl

/-- An `n`-tuple `A : Fin n → PMF α` is *nontransitive* if every entry beats its cyclic successor
with probability strictly greater than `1 / 2`. -/
@[expose]
def IsNontransitivePMFTuple (A : Fin n → PMF α) : Prop :=
  ∀ i : Fin n, (1 / 2 : ℝ) < pmfWinProb (A i) (A (diceCyclicNext i))

/-- Unfolding characterization of `IsNontransitivePMFTuple`. -/
@[grind =]
theorem isNontransitivePMFTuple_iff {A : Fin n → PMF α} :
    IsNontransitivePMFTuple A ↔
      ∀ i : Fin n, (1 / 2 : ℝ) < pmfWinProb (A i) (A (diceCyclicNext i)) :=
  Iff.rfl

/-- An `n`-tuple `A : Fin n → PMF α` is *balanced nontransitive* if all cyclic winning
probabilities coincide and strictly exceed `1 / 2`. -/
@[expose]
def IsBalancedNontransitivePMFTuple (A : Fin n → PMF α) : Prop :=
  IsBalancedPMFTuple A ∧ IsNontransitivePMFTuple A

/-- Unfolding characterization of `IsBalancedNontransitivePMFTuple`. -/
@[simp, grind =]
theorem isBalancedNontransitivePMFTuple_iff {A : Fin n → PMF α} :
    IsBalancedNontransitivePMFTuple A ↔ IsBalancedPMFTuple A ∧ IsNontransitivePMFTuple A :=
  Iff.rfl

/-- Common cyclic winning probability of an `n`-tuple `A : Fin n → PMF α` (evaluated at index `0`
when `0 < n`, and `0` when `n = 0`). -/
noncomputable def tupleWinProb {n : ℕ} (A : Fin n → PMF α) : ℝ :=
  if h : 0 < n then pmfWinProb (A ⟨0, h⟩) (A (diceCyclicNext ⟨0, h⟩)) else 0

/-- Unfolding formula for `tupleWinProb`. -/
theorem tupleWinProb_def {n : ℕ} (A : Fin n → PMF α) :
    tupleWinProb A =
      if h : 0 < n then pmfWinProb (A ⟨0, h⟩) (A (diceCyclicNext ⟨0, h⟩)) else 0 := by
  rfl

/-- At `n = 0`, `tupleWinProb A = 0`. -/
@[simp]
theorem tupleWinProb_zero (A : Fin 0 → PMF α) : tupleWinProb A = 0 := by
  rfl

/-- For a balanced `n`-tuple `A : Fin n → PMF α`, `tupleWinProb A` equals the cyclic winning
probability `pmfWinProb (A i) (A (diceCyclicNext i))` at every index `i : Fin n`. -/
theorem IsBalancedPMFTuple.tupleWinProb_eq {A : Fin n → PMF α} (hA : IsBalancedPMFTuple A)
    (i : Fin n) : tupleWinProb A = pmfWinProb (A i) (A (diceCyclicNext i)) := by
  rw [tupleWinProb_def]
  simp only [i.pos, ↓reduceDIte]
  exact hA ⟨0, i.pos⟩ i

/-- No `1`-tuple or `2`-tuple of probability mass functions can be nontransitive (`1 ≤ n ≤ 2`). -/
theorem not_isNontransitivePMFTuple_of_le_two (hn₁ : 1 ≤ n) (hn₂ : n ≤ 2) (A : Fin n → PMF α) :
    ¬ IsNontransitivePMFTuple A := by
  intro hnt
  interval_cases n
  · have h0 := hnt ⟨0, by omega⟩
    have hnext : diceCyclicNext (⟨0, by omega⟩ : Fin 1) = ⟨0, by omega⟩ := rfl
    rw [hnext] at h0
    linarith [pmfWinProb_self_le_half (A ⟨0, by omega⟩)]
  · have h0 := hnt ⟨0, by omega⟩
    have h1 := hnt ⟨1, by omega⟩
    have hnext0 : diceCyclicNext (⟨0, by omega⟩ : Fin 2) = ⟨1, by omega⟩ := rfl
    have hnext1 : diceCyclicNext (⟨1, by omega⟩ : Fin 2) = ⟨0, by omega⟩ := rfl
    rw [hnext0] at h0
    rw [hnext1] at h1
    linarith [pmfWinProb_add_pmfWinProb_swap_le_one (A ⟨0, by omega⟩) (A ⟨1, by omega⟩)]

end PMFTuples

section UniformDiceTuples

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- An `n`-tuple of uniform dice `D : Fin n → UniformDie α` is *balanced* if all cyclic pairwise
winning probabilities `(D i).winProb (D (diceCyclicNext i))` are equal. -/
@[expose]
def IsBalancedDice (D : Fin n → UniformDie α) : Prop :=
  IsBalancedPMFTuple fun i ↦ (D i).toPMF

/-- Unfolding characterization of `IsBalancedDice` in terms of `UniformDie.winProb`. -/
@[grind =]
theorem isBalancedDice_iff {D : Fin n → UniformDie α} :
    IsBalancedDice D ↔
      ∀ i j : Fin n, (D i).winProb (D (diceCyclicNext i)) = (D j).winProb (D (diceCyclicNext j)) :=
  Iff.rfl

/-- An `n`-tuple of uniform dice `D : Fin n → UniformDie α` is *nontransitive* if every die beats
its cyclic successor with probability strictly greater than `1 / 2`. -/
@[expose]
def IsNontransitiveDice (D : Fin n → UniformDie α) : Prop :=
  IsNontransitivePMFTuple fun i ↦ (D i).toPMF

/-- Unfolding characterization of `IsNontransitiveDice` in terms of `UniformDie.winProb`. -/
@[grind =]
theorem isNontransitiveDice_iff {D : Fin n → UniformDie α} :
    IsNontransitiveDice D ↔ ∀ i : Fin n, (1 / 2 : ℝ) < (D i).winProb (D (diceCyclicNext i)) :=
  Iff.rfl

/-- An `n`-tuple of uniform dice is *balanced nontransitive* if it is both balanced and
nontransitive. -/
@[expose]
def IsBalancedNontransitiveDice (D : Fin n → UniformDie α) : Prop :=
  IsBalancedDice D ∧ IsNontransitiveDice D

/-- Unfolding characterization of `IsBalancedNontransitiveDice`. -/
@[simp, grind =]
theorem isBalancedNontransitiveDice_iff {D : Fin n → UniformDie α} :
    IsBalancedNontransitiveDice D ↔ IsBalancedDice D ∧ IsNontransitiveDice D :=
  Iff.rfl

/-- Common cyclic winning probability of an `n`-tuple of uniform dice `D : Fin n → UniformDie α`. -/
noncomputable def diceWinProb {n : ℕ} (D : Fin n → UniformDie α) : ℝ :=
  tupleWinProb fun i ↦ (D i).toPMF

/-- Unfolding formula for `diceWinProb`. -/
theorem diceWinProb_def {n : ℕ} (D : Fin n → UniformDie α) :
    diceWinProb D = tupleWinProb fun i ↦ (D i).toPMF := by
  rfl

/-- For a balanced `n`-tuple of uniform dice `D`, `diceWinProb D` equals
`(D i).winProb (D (diceCyclicNext i))` at every index `i : Fin n`. -/
theorem IsBalancedDice.diceWinProb_eq {D : Fin n → UniformDie α} (hD : IsBalancedDice D)
    (i : Fin n) : diceWinProb D = (D i).winProb (D (diceCyclicNext i)) :=
  IsBalancedPMFTuple.tupleWinProb_eq hD i

/-- No `1`-tuple or `2`-tuple of uniform dice can be nontransitive (`1 ≤ n ≤ 2`). -/
theorem not_isNontransitiveDice_of_le_two (hn₁ : 1 ≤ n) (hn₂ : n ≤ 2) (D : Fin n → UniformDie α) :
    ¬ IsNontransitiveDice D :=
  not_isNontransitivePMFTuple_of_le_two hn₁ hn₂ fun i ↦ (D i).toPMF

end UniformDiceTuples

/-! ### Concrete Magic-Square Balanced Nontransitive Triple Witness (`diceWinProb = 5 / 9`) -/

section MagicSquareWitness

/-- The classical Lo Shu magic-square `3`-tuple of `3`-sided positive-integer uniform dice:
`D 0 = {3, 5, 7}`, `D 1 = {1, 6, 8}`, `D 2 = {2, 4, 9}`, in which each die beats its cyclic
successor on `5` out of `9` face pairs (`diceWinProb = 5 / 9 > 1 / 2`). -/
@[expose]
def magicSquareDice : Fin 3 → UniformDie ℕ
  | ⟨0, _⟩ => ⟨{3, 5, 7}, by simp⟩
  | ⟨1, _⟩ => ⟨{1, 6, 8}, by simp⟩
  | ⟨2, _⟩ => ⟨{2, 4, 9}, by simp⟩

/-- Every die in `magicSquareDice` is supported in the positive integers. -/
theorem isPosSupported_magicSquareDice (i : Fin 3) : (magicSquareDice i).IsPosSupported := by
  fin_cases i <;> simp [UniformDie.isPosSupported_iff, magicSquareDice]

/-- Every die in `magicSquareDice` has `3` distinct faces. -/
@[simp]
theorem sides_magicSquareDice (i : Fin 3) : (magicSquareDice i).sides = 3 := by
  fin_cases i <;> decide

private lemma winProb_magicSquareDice_step (i : Fin 3) :
    (magicSquareDice i).winProb (magicSquareDice (diceCyclicNext i)) = 5 / 9 := by
  have hcard :
      (((magicSquareDice i).faces ×ˢ (magicSquareDice (diceCyclicNext i)).faces).filter
        fun p ↦ p.1 < p.2).card = 5 := by
    fin_cases i <;> decide
  have hsides :
      (magicSquareDice i).sides * (magicSquareDice (diceCyclicNext i)).sides = 9 := by
    fin_cases i <;> decide
  rw [UniformDie.winProb_eq_card_div, hcard, hsides]
  norm_num

/-- `magicSquareDice` is a balanced nontransitive `3`-tuple of `3`-sided positive-integer dice. -/
theorem isBalancedNontransitiveDice_magicSquareDice :
    IsBalancedNontransitiveDice magicSquareDice := by
  rw [isBalancedNontransitiveDice_iff, isBalancedDice_iff, isNontransitiveDice_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [winProb_magicSquareDice_step i, winProb_magicSquareDice_step j]
  · rw [winProb_magicSquareDice_step i]
    norm_num

/-- The common cyclic winning probability of `magicSquareDice` equals `5 / 9`. -/
@[simp]
theorem diceWinProb_magicSquareDice : diceWinProb magicSquareDice = 5 / 9 := by
  rw [isBalancedNontransitiveDice_magicSquareDice.1.diceWinProb_eq 0,
    winProb_magicSquareDice_step 0]

end MagicSquareWitness

end CyclicTuples

end PaperLib.ProbabilityTheory
