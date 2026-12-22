module

public import PaperLib.Optimization.AdaptiveSubmodular.GreedyCore
public import Mathlib.Analysis.Complex.Exponential

import PaperLib.Optimization.AdaptiveSubmodular.Telescoping

/-!
# Cardinality-Constrained and Partition-Matroid Adaptive Greedy Policies

This module formalizes the $l$-step cardinality-constrained average-case adaptive greedy policy
(`AdaptiveSubmodular.cardGreedyDet`) and the blockwise meta-round adaptive greedy policy over
partition matroids (`AdaptiveSubmodular.blockGreedyDet`), establishing the $(1 - e^{-l/k})$ and
$(1 + \alpha)^{-1}$ adaptive submodular approximation guarantees of Golovin and Krause (2011)
under standard Lean axioms:

* **$l$-step adaptive greedy policy (`cardGreedyTree`, `cardGreedyDet`)**: reduced deterministic
  decision trees selecting at each step an unobserved item maximizing `condMarginal f p x ψ` via
  `argmaxScore`, with `card_selectedSet_cardGreedyDet_le` and `isFeasiblePolicy_cardGreedyDet`.
* **Golovin–Krause Theorem 5.2 (`expectedUtility_sub_le_mul_cardGreedyDet_step`,
  `mul_expectedUtility_le_cardGreedyDet`, `mul_expectedUtility_le_cardGreedyDet_of_nonneg`,
  `one_sub_inv_exp_mul_le_cardGreedyDet`)**: the one-step marginal recurrence, $(1 - e^{-l/k})$
  bound for `1 ≤ k`, its `k`-unconditional nonnegative version, and the $(1 - e^{-1})$ `l = k`
  specialization.
* **Blockwise meta-round adaptive greedy (`blockStepTree`, `blockGreedyTree`, `blockGreedyDet`)**:
  sequential meta-round adaptive greedy over disjoint blocks `part : Fin b → Finset E` retaining
  all prior observations across blocks, with `selectedSet_blockGreedyDet_subset`,
  `card_selectedSet_inter_blockGreedyDet_le`, `expectedUtility_sub_le_mul_blockGreedyDet`, and
  `expectedUtility_le_one_add_mul_blockGreedyDet`.
* **Non-degenerate two-item witness (`finTwo_cardinality_block_benchmark`)**: explicit stochastic
  submodular benchmark on `Fin 2` verifying both policies.

## Main declarations

* `AdaptiveSubmodular.cardGreedyTree`, `AdaptiveSubmodular.cardGreedyTree_zero`,
  `AdaptiveSubmodular.isReduced_cardGreedyTree`, `AdaptiveSubmodular.cardGreedyDet`,
  `AdaptiveSubmodular.cardGreedyDet_def`, `AdaptiveSubmodular.cardGreedyDet_zero`,
  `AdaptiveSubmodular.card_selectedSet_cardGreedyDet_le`,
  `AdaptiveSubmodular.isFeasiblePolicy_cardGreedyDet`.
* `AdaptiveSubmodular.expectedUtility_sub_le_mul_cardGreedyDet_step`,
  `AdaptiveSubmodular.mul_expectedUtility_le_cardGreedyDet`,
  `AdaptiveSubmodular.mul_expectedUtility_le_cardGreedyDet_of_nonneg`,
  `AdaptiveSubmodular.one_sub_inv_exp_mul_le_cardGreedyDet`.
* `AdaptiveSubmodular.blockStepTree`, `AdaptiveSubmodular.blockGreedyTree`,
  `AdaptiveSubmodular.isReduced_blockGreedyTree`, `AdaptiveSubmodular.blockGreedyDet`,
  `AdaptiveSubmodular.blockGreedyDet_def`, `AdaptiveSubmodular.blockGreedyDet_zero`,
  `AdaptiveSubmodular.selectedSet_blockGreedyDet_subset`,
  `AdaptiveSubmodular.card_selectedSet_inter_blockGreedyDet_le`,
  `AdaptiveSubmodular.expectedUtility_sub_le_mul_blockGreedyDet`,
  `AdaptiveSubmodular.expectedUtility_le_one_add_mul_blockGreedyDet`.
* `AdaptiveSubmodular.finTwo_cardinality_block_benchmark`.

## References

* Shaojie Tang, *Robust Adaptive Submodular Maximization*, arXiv:2107.11333 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators NNReal ENNReal Function

namespace AdaptiveSubmodular

/-! ### Shared adaptive monotonicity and telescoping helpers -/

section SharedHelpers
variable {E O : Type*}

private lemma ofRestrict_dom_eq_self {ψ : PartialRealization E O} {φ : E → O}
    (hψ : ψ.ConsistentWith φ) : PartialRealization.ofRestrict ψ.dom φ = ψ :=
  PartialRealization.eq_of_le_of_dom_subset
    (PartialRealization.le_of_dom_subset_of_consistentWith Finset.Subset.rfl
      (PartialRealization.ofRestrict_consistentWith_self _ φ) hψ)
    Finset.Subset.rfl

private lemma sum_extend_partition [Fintype E] [Fintype O] [DecidableEq E]
    {ψ : PartialRealization E O} {e : E} (he : e ∉ ψ.dom) (g : O → (E → O) → ℝ) :
    (∑ φ : E → O, if ψ.ConsistentWith φ then g (φ e) φ else 0) =
      ∑ o : O, ∑ φ : E → O, if (ψ.extend e o).ConsistentWith φ then g o φ else 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  by_cases hψ : ψ.ConsistentWith φ
  · simp only [PartialRealization.extend_consistentWith_iff he, hψ, true_and, ↓reduceIte,
      Finset.sum_ite_eq, Finset.mem_univ]
  · simp only [PartialRealization.extend_consistentWith_iff he, hψ, false_and, ↓reduceIte,
      Finset.sum_const_zero]

private lemma sum_consistentWith_tree_nonneg [Fintype E] [Fintype O] [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hmono : IsAdaptiveMonotone f p) :
    ∀ (t : DetTree E O) (ψ : PartialRealization E O),
      0 ≤ ∑ φ : E → O, if ψ.ConsistentWith φ then
        (p φ).toReal * (f (ψ.dom ∪ t.selectedSet φ) φ - f ψ.dom φ) else 0
  | .done, ψ => by simp
  | .pick e next, ψ => by
      by_cases he : e ∈ ψ.dom
      · let o₀ : O := ψ.val ⟨e, he⟩
        have hEq : (∑ φ : E → O, if ψ.ConsistentWith φ then
              (p φ).toReal * (f (ψ.dom ∪ (DetTree.pick e next).selectedSet φ) φ - f ψ.dom φ)
              else 0) =
            ∑ φ : E → O, if ψ.ConsistentWith φ then
              (p φ).toReal * (f (ψ.dom ∪ (next o₀).selectedSet φ) φ - f ψ.dom φ) else 0 :=
          Finset.sum_congr rfl fun φ _ ↦ by
            by_cases hc : ψ.ConsistentWith φ
            · have hunion : ψ.dom ∪ (DetTree.pick e next).selectedSet φ =
                  ψ.dom ∪ (next o₀).selectedSet φ := by
                rw [DetTree.selectedSet_pick, (hc ⟨e, he⟩).symm, Finset.union_insert,
                  Finset.insert_eq_of_mem (Finset.mem_union_left _ he)]
              simp only [hc, ↓reduceIte, hunion]
            · simp only [hc, ↓reduceIte]
        rw [hEq]
        exact sum_consistentWith_tree_nonneg hmono (next o₀) ψ
      · have hsplit : (∑ φ : E → O, if ψ.ConsistentWith φ then
              (p φ).toReal * (f (ψ.dom ∪ (DetTree.pick e next).selectedSet φ) φ - f ψ.dom φ)
              else 0) =
            (∑ φ : E → O, if ψ.ConsistentWith φ then
              (p φ).toReal * (f (insert e ψ.dom) φ - f ψ.dom φ) else 0) +
            ∑ φ : E → O, if ψ.ConsistentWith φ then
              (p φ).toReal * (f ((ψ.extend e (φ e)).dom ∪ (next (φ e)).selectedSet φ) φ -
                f (ψ.extend e (φ e)).dom φ) else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun φ _ ↦ ?_
          by_cases hc : ψ.ConsistentWith φ
          · have hdom : ψ.dom ∪ (DetTree.pick e next).selectedSet φ =
                (ψ.extend e (φ e)).dom ∪ (next (φ e)).selectedSet φ := by
              rw [DetTree.selectedSet_pick, PartialRealization.dom_extend, Finset.union_insert,
                Finset.insert_union]
            simp only [hc, ↓reduceIte, hdom, PartialRealization.dom_extend]; ring
          · simp only [hc, ↓reduceIte, add_zero]
        have hhead : 0 ≤ ∑ φ : E → O, if ψ.ConsistentWith φ then
            (p φ).toReal * (f (insert e ψ.dom) φ - f ψ.dom φ) else 0 := by
          rw [← probConsistent_mul_condMarginal]
          rcases (probConsistent_nonneg p ψ).eq_or_lt with h0 | hpos
          · rw [← h0, zero_mul]
          · exact mul_nonneg hpos.le (hmono.condMarginal_nonneg hpos e)
        have htail : 0 ≤ ∑ φ : E → O, if ψ.ConsistentWith φ then
            (p φ).toReal * (f ((ψ.extend e (φ e)).dom ∪ (next (φ e)).selectedSet φ) φ -
              f (ψ.extend e (φ e)).dom φ) else 0 := by
          rw [sum_extend_partition he (fun o φ ↦
            (p φ).toReal * (f ((ψ.extend e o).dom ∪ (next o).selectedSet φ) φ -
              f (ψ.extend e o).dom φ))]
          exact Finset.sum_nonneg fun o _ ↦ sum_consistentWith_tree_nonneg hmono (next o) _
        rw [hsplit]
        exact add_nonneg hhead htail

private lemma sum_fiber_finalObs [Fintype E] [Fintype O] [DecidableEq E]
    (dg : DetPolicy E O) (g : PartialRealization E O → (E → O) → ℝ) :
    (∑ φ : E → O, g (dg.finalObs φ) φ) =
      ∑ ψ₀ ∈ by classical exact Finset.univ.image dg.finalObs,
        ∑ φ : E → O, if ψ₀.ConsistentWith φ then g ψ₀ φ else 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := dg.finalObs)
    (t := Finset.univ.image dg.finalObs) (fun φ hφ ↦ Finset.mem_image_of_mem _ hφ)]
  refine Finset.sum_congr rfl fun ψ₀ hψ₀ ↦ ?_
  rcases Finset.mem_image.mp hψ₀ with ⟨φ₀, _, rfl⟩
  have hfib : Finset.univ.filter (fun φ ↦ dg.finalObs φ = dg.finalObs φ₀) =
      Finset.univ.filter (fun φ ↦ (dg.finalObs φ₀).ConsistentWith φ) := by
    ext φ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [eq_comm, dg.finalObs_eq_iff_consistentWith]
  rw [← Finset.sum_filter, ← hfib]
  exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]

private lemma expectedUtility_le_concat [Fintype E] [Fintype O]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hmono : IsAdaptiveMonotone f p)
    (d₁ d₂ : DetPolicy E O) :
    (AdaptivePolicy.ofDet d₁).expectedUtility f p ≤
      (AdaptivePolicy.ofDet (d₁.concat d₂)).expectedUtility f p := by
  classical
  rw [← sub_nonneg, AdaptivePolicy.expectedUtility_ofDet, AdaptivePolicy.expectedUtility_ofDet,
    ← Finset.sum_sub_distrib]
  simp only [DetPolicy.selectedSet_concat, ← mul_sub]
  have hL : (∑ φ : E → O, (p φ).toReal *
      (f (d₁.selectedSet φ ∪ d₂.selectedSet φ) φ - f (d₁.selectedSet φ) φ)) =
      ∑ φ : E → O, (p φ).toReal *
        (f ((d₁.finalObs φ).dom ∪ d₂.tree.selectedSet φ) φ - f (d₁.finalObs φ).dom φ) :=
    Finset.sum_congr rfl fun φ _ ↦ by rw [d₁.dom_finalObs, d₂.selectedSet_def]
  rw [hL, sum_fiber_finalObs d₁ (fun ψ φ ↦
    (p φ).toReal * (f (ψ.dom ∪ d₂.tree.selectedSet φ) φ - f ψ.dom φ))]
  exact Finset.sum_nonneg fun ψ₀ _ ↦ sum_consistentWith_tree_nonneg hmono d₂.tree ψ₀

private lemma emptyExpected_le_expectedUtility [Fintype E] [Fintype O]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hmono : IsAdaptiveMonotone f p)
    (π : AdaptivePolicy E O) :
    emptyExpected f p ≤ π.expectedUtility f p := by
  classical
  have hsum : ∑ d : DetPolicy E O, (π.law d).toReal = 1 := PMF.sum_toReal_eq_one π.law
  rw [AdaptivePolicy.expectedUtility_eq_sum_ofDet, ← one_mul (emptyExpected f p), ← hsum,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hle := expectedUtility_le_concat hmono DetPolicy.done d
  have hdone : (AdaptivePolicy.ofDet (DetPolicy.done : DetPolicy E O)).expectedUtility f p =
      emptyExpected f p := AdaptivePolicy.expectedUtility_done f p
  have hcat : (AdaptivePolicy.ofDet (DetPolicy.done.concat d)).expectedUtility f p =
      (AdaptivePolicy.ofDet d).expectedUtility f p := by
    simp [AdaptivePolicy.expectedUtility_ofDet]
  linarith

private lemma expectedUtility_sub_le_sum_condMarginal [Fintype E] [Fintype O] [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    (hmono : IsAdaptiveMonotone f p) (π_star : AdaptivePolicy E O) (dg : DetPolicy E O) :
    π_star.expectedUtility f p - (AdaptivePolicy.ofDet dg).expectedUtility f p ≤
      ∑ d_star : DetPolicy E O, (π_star.law d_star).toReal *
        ∑ φ : E → O, (p φ).toReal *
          ∑ e ∈ d_star.selectedSet φ \ dg.selectedSet φ, condMarginal f p e (dg.finalObs φ) := by
  classical
  have hsum_star : ∑ d : DetPolicy E O, (π_star.law d).toReal = 1 :=
    PMF.sum_toReal_eq_one π_star.law
  have hconcat_ofDet : ∀ d_star : DetPolicy E O,
      ∑ d₂ : DetPolicy E O,
          (π_star.law d_star).toReal * ((AdaptivePolicy.ofDet dg).law d₂).toReal *
            (AdaptivePolicy.ofDet (d_star.concat d₂)).expectedUtility f p =
        (π_star.law d_star).toReal *
          (AdaptivePolicy.ofDet (d_star.concat dg)).expectedUtility f p := fun d_star ↦ by
    have hterm : ∀ d₂ : DetPolicy E O, (π_star.law d_star).toReal *
        ((AdaptivePolicy.ofDet dg).law d₂).toReal *
          (AdaptivePolicy.ofDet (d_star.concat d₂)).expectedUtility f p =
        if d₂ = dg then (π_star.law d_star).toReal *
          (AdaptivePolicy.ofDet (d_star.concat dg)).expectedUtility f p else 0 := fun d₂ ↦ by
      split_ifs with h
      · subst h; simp
      · simp [PMF.pure_apply, h]
    simp_rw [hterm]; simp
  have hconcat_ge : π_star.expectedUtility f p ≤
      (π_star.concat (AdaptivePolicy.ofDet dg)).expectedUtility f p := by
    rw [AdaptivePolicy.expectedUtility_eq_sum_ofDet, AdaptivePolicy.expectedUtility_concat]
    refine Finset.sum_le_sum fun d_star _ ↦ ?_
    rw [hconcat_ofDet d_star]
    exact mul_le_mul_of_nonneg_left (expectedUtility_le_concat hmono d_star dg)
      ENNReal.toReal_nonneg
  have hL : (π_star.concat (AdaptivePolicy.ofDet dg)).expectedUtility f p -
      (AdaptivePolicy.ofDet dg).expectedUtility f p =
      ∑ ψ₀ ∈ Finset.univ.image dg.finalObs,
        ∑ d_star : DetPolicy E O, (π_star.law d_star).toReal *
          ∑ φ : E → O, if ψ₀.ConsistentWith φ then
            (p φ).toReal * (f (ψ₀.dom ∪ d_star.selectedSet φ) φ - f ψ₀.dom φ) else 0 := by
    rw [AdaptivePolicy.expectedUtility_concat]
    simp_rw [hconcat_ofDet]
    rw [← one_mul ((AdaptivePolicy.ofDet dg).expectedUtility f p), ← hsum_star, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    have h1 : (∑ d_star : DetPolicy E O, ((π_star.law d_star).toReal *
        (AdaptivePolicy.ofDet (d_star.concat dg)).expectedUtility f p -
        (π_star.law d_star).toReal * (AdaptivePolicy.ofDet dg).expectedUtility f p)) =
        ∑ d_star : DetPolicy E O, (π_star.law d_star).toReal *
          ∑ ψ₀ ∈ Finset.univ.image dg.finalObs, ∑ φ : E → O, if ψ₀.ConsistentWith φ then
            (p φ).toReal * (f (ψ₀.dom ∪ d_star.selectedSet φ) φ - f ψ₀.dom φ) else 0 := by
      refine Finset.sum_congr rfl fun d_star _ ↦ ?_
      rw [← mul_sub]; congr 1
      rw [AdaptivePolicy.expectedUtility_ofDet, AdaptivePolicy.expectedUtility_ofDet,
        ← Finset.sum_sub_distrib]
      have hdom : (∑ φ : E → O, ((p φ).toReal * f ((d_star.concat dg).selectedSet φ) φ -
          (p φ).toReal * f (dg.selectedSet φ) φ)) =
          ∑ φ : E → O, (p φ).toReal *
            (f ((dg.finalObs φ).dom ∪ d_star.selectedSet φ) φ - f (dg.finalObs φ).dom φ) :=
        Finset.sum_congr rfl fun φ _ ↦ by
          rw [DetPolicy.selectedSet_concat, Finset.union_comm, dg.dom_finalObs, mul_sub]
      rw [hdom, sum_fiber_finalObs dg (fun ψ φ ↦
        (p φ).toReal * (f (ψ.dom ∪ d_star.selectedSet φ) φ - f ψ.dom φ))]
    rw [h1]; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  have hR : (∑ d_star : DetPolicy E O, (π_star.law d_star).toReal *
      ∑ φ : E → O, (p φ).toReal *
        ∑ e ∈ d_star.selectedSet φ \ dg.selectedSet φ, condMarginal f p e (dg.finalObs φ)) =
      ∑ ψ₀ ∈ Finset.univ.image dg.finalObs,
        ∑ d_star : DetPolicy E O, (π_star.law d_star).toReal *
          ∑ φ : E → O, if ψ₀.ConsistentWith φ then
            (p φ).toReal * (∑ e ∈ d_star.selectedSet φ \ ψ₀.dom, condMarginal f p e ψ₀)
          else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d_star _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    simp_rw [← dg.dom_finalObs]
    exact sum_fiber_finalObs dg (fun ψ φ ↦
      (p φ).toReal * ∑ e ∈ d_star.selectedSet φ \ ψ.dom, condMarginal f p e ψ)
  refine (sub_le_sub_right hconcat_ge _).trans ?_
  rw [hL, hR]
  exact Finset.sum_le_sum fun ψ₀ _ ↦ hf.sum_consistentWith_policy_sub_le ψ₀ π_star

end SharedHelpers

/-! ### $l$-step cardinality-constrained adaptive greedy policy -/

section CardGreedy
variable {E O : Type*}

/-- Fuel-bounded decision tree for the $l$-step cardinality-constrained average-case adaptive
greedy policy starting at partial realization `ψ`. -/
noncomputable def cardGreedyTree [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) : ℕ → PartialRealization E O → DetTree E O
  | 0, _ => .done
  | l + 1, ψ => by
      classical
      exact if h : (Finset.univ \ ψ.dom).Nonempty then
        let e := argmaxScore (fun x ↦ condMarginal f p x ψ) (Finset.univ \ ψ.dom) h
        .pick e (fun o ↦ cardGreedyTree f p l (ψ.extend e o))
      else .done

/-- At depth `0`, `cardGreedyTree` terminates immediately. -/
@[simp]
theorem cardGreedyTree_zero [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (ψ : PartialRealization E O) :
    cardGreedyTree f p 0 ψ = .done := by
  unfold cardGreedyTree; rfl

private lemma cardGreedyTree_succ [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (l : ℕ) (ψ : PartialRealization E O) :
    cardGreedyTree f p (l + 1) ψ =
      if h : (Finset.univ \ ψ.dom).Nonempty then
        let e := argmaxScore (fun x ↦ condMarginal f p x ψ) (Finset.univ \ ψ.dom) h
        .pick e (fun o ↦ cardGreedyTree f p l (ψ.extend e o))
      else .done := by
  cases Subsingleton.elim ‹DecidableEq E› (Classical.typeDecidableEq E)
  rw [cardGreedyTree.eq_2]
  split_ifs <;> first | rfl | contradiction

/-- `cardGreedyTree f p l ψ` is reduced relative to `ψ`. -/
theorem isReduced_cardGreedyTree [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (l : ℕ) (ψ : PartialRealization E O) :
    (cardGreedyTree f p l ψ).IsReduced ψ := by
  classical
  induction l generalizing ψ with
  | zero => rw [cardGreedyTree_zero]; exact trivial
  | succ l ih =>
    rw [cardGreedyTree_succ]
    split_ifs with h
    · let e := argmaxScore (fun x ↦ condMarginal f p x ψ) (Finset.univ \ ψ.dom) h
      exact ⟨(Finset.mem_sdiff.mp (argmaxScore_mem _ _ h)).2, fun o ↦ ih (ψ.extend e o)⟩
    · exact trivial

/-- Deterministic $l$-step cardinality-constrained average-case adaptive greedy policy. -/
noncomputable def cardGreedyDet [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (l : ℕ) : DetPolicy E O :=
  ⟨cardGreedyTree f p l ⊥, isReduced_cardGreedyTree f p l ⊥⟩

/-- Definitional formula for `cardGreedyDet`. -/
theorem cardGreedyDet_def [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (l : ℕ) :
    cardGreedyDet f p l = ⟨cardGreedyTree f p l ⊥, isReduced_cardGreedyTree f p l ⊥⟩ := by
  unfold cardGreedyDet; rfl

/-- Zero-step `cardGreedyDet` equals the trivial policy `DetPolicy.done`. -/
@[simp]
theorem cardGreedyDet_zero [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) : cardGreedyDet f p 0 = .done := by
  apply DetPolicy.ext
  change cardGreedyTree f p 0 ⊥ = DetTree.done
  exact cardGreedyTree_zero f p ⊥

private lemma card_selectedSet_cardGreedyTree_le [Fintype E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (l : ℕ) (ψ : PartialRealization E O)
    (φ : E → O) : ((cardGreedyTree f p l ψ).selectedSet φ).card ≤ l := by
  classical
  induction l generalizing ψ with
  | zero => simp
  | succ l ih =>
    rw [cardGreedyTree_succ]
    split_ifs
    · rw [DetTree.selectedSet_pick]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (ih _) 1)
    · simp

/-- On every realization `φ`, `cardGreedyDet f p l` selects at most `l` items. -/
theorem card_selectedSet_cardGreedyDet_le [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (l : ℕ) (φ : E → O) :
    ((cardGreedyDet f p l).selectedSet φ).card ≤ l := by
  rw [DetPolicy.selectedSet_def, cardGreedyDet_def]
  exact card_selectedSet_cardGreedyTree_le f p l ⊥ φ

/-- For `l ≤ k`, `AdaptivePolicy.ofDet (cardGreedyDet f p l)` is feasible for the
`k`-cardinality constraint `{S : Finset E | S.card ≤ k}`. -/
theorem isFeasiblePolicy_cardGreedyDet [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) {l k : ℕ} (hlk : l ≤ k) :
    (AdaptivePolicy.ofDet (cardGreedyDet f p l)).IsFeasiblePolicy {S : Finset E | S.card ≤ k} p :=
  fun d hd φ _ ↦ by
    rw [AdaptivePolicy.law_ofDet, PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    exact (card_selectedSet_cardGreedyDet_le f p l φ).trans hlk

private noncomputable def cardLeafObs [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (t : ℕ) (η : PartialRealization E O)
    (φ : E → O) : PartialRealization E O :=
  PartialRealization.ofRestrict (η.dom ∪ (cardGreedyTree f p t η).selectedSet φ) φ

private noncomputable def cardStepScore [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ψ : PartialRealization E O) : ℝ :=
  if h : (Finset.univ \ ψ.dom).Nonempty then
    condMarginal f p (argmaxScore (fun x ↦ condMarginal f p x ψ) (Finset.univ \ ψ.dom) h) ψ
  else 0

private lemma cardGreedyTree_eq_done_of_not_nonempty [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (n : ℕ) (η : PartialRealization E O)
    (h : ¬ (Finset.univ \ η.dom).Nonempty) :
    cardGreedyTree f p n η = .done := by
  cases n with
  | zero => exact cardGreedyTree_zero f p η
  | succ m => simp [cardGreedyTree_succ, h]

private lemma sum_consistentWith_cardGreedy_succ_sub [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    ∀ (t : ℕ) (η : PartialRealization E O),
      (∑ φ : E → O, if η.ConsistentWith φ then (p φ).toReal *
        (f (η.dom ∪ (cardGreedyTree f p (t + 1) η).selectedSet φ) φ -
          f (η.dom ∪ (cardGreedyTree f p t η).selectedSet φ) φ) else 0) =
      ∑ φ : E → O, if η.ConsistentWith φ then
        (p φ).toReal * cardStepScore f p (cardLeafObs f p t η φ) else 0
  | 0, η => by
    by_cases h : (Finset.univ \ η.dom).Nonempty
    · let e := argmaxScore (fun x ↦ condMarginal f p x η) (Finset.univ \ η.dom) h
      have hL : (∑ φ : E → O, if η.ConsistentWith φ then (p φ).toReal *
          (f (η.dom ∪ (cardGreedyTree f p 1 η).selectedSet φ) φ -
            f (η.dom ∪ (cardGreedyTree f p 0 η).selectedSet φ) φ) else 0) =
          probConsistent p η * condMarginal f p e η := by
        rw [probConsistent_mul_condMarginal]
        refine Finset.sum_congr rfl fun φ _ ↦ ?_
        by_cases hc : η.ConsistentWith φ
        · simp only [hc, ↓reduceIte, cardGreedyTree_succ, h, ↓reduceDIte,
            DetTree.selectedSet_pick, cardGreedyTree_zero, DetTree.selectedSet_done,
            Finset.insert_empty, Finset.union_singleton, Finset.union_empty, e]
        · simp only [hc, ↓reduceIte]
      have hR : (∑ φ : E → O, if η.ConsistentWith φ then
          (p φ).toReal * cardStepScore f p (cardLeafObs f p 0 η φ) else 0) =
          probConsistent p η * condMarginal f p e η := by
        rw [probConsistent_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun φ _ ↦ ?_
        by_cases hc : η.ConsistentWith φ
        · have hleaf : cardLeafObs f p 0 η φ = η := by
            simp only [cardLeafObs, cardGreedyTree_zero, DetTree.selectedSet_done,
              Finset.union_empty]
            exact ofRestrict_dom_eq_self hc
          simp only [hc, ↓reduceIte, hleaf, cardStepScore, h, ↓reduceDIte, e]
        · simp only [hc, ↓reduceIte, zero_mul]
      rw [hL, hR]
    · have h0 := cardGreedyTree_eq_done_of_not_nonempty f p 0 η h
      have h1 := cardGreedyTree_eq_done_of_not_nonempty f p 1 η h
      simp only [h0, h1, DetTree.selectedSet_done, sub_self, mul_zero, ite_self,
        Finset.sum_const_zero]
      symm; refine Finset.sum_eq_zero fun φ _ ↦ ?_
      by_cases hc : η.ConsistentWith φ
      · have hdom : (cardLeafObs f p 0 η φ).dom = η.dom := by simp [cardLeafObs, h0]
        simp only [hc, ↓reduceIte, cardStepScore, hdom, h, ↓reduceDIte, mul_zero]
      · simp only [hc, ↓reduceIte]
  | t + 1, η => by
    by_cases h : (Finset.univ \ η.dom).Nonempty
    · let e := argmaxScore (fun x ↦ condMarginal f p x η) (Finset.univ \ η.dom) h
      have he : e ∉ η.dom := (Finset.mem_sdiff.mp (argmaxScore_mem _ _ h)).2
      have hL : (∑ φ : E → O, if η.ConsistentWith φ then (p φ).toReal *
          (f (η.dom ∪ (cardGreedyTree f p (t + 2) η).selectedSet φ) φ -
            f (η.dom ∪ (cardGreedyTree f p (t + 1) η).selectedSet φ) φ) else 0) =
          ∑ o : O, ∑ φ : E → O, if (η.extend e o).ConsistentWith φ then (p φ).toReal *
            (f ((η.extend e o).dom ∪
                (cardGreedyTree f p (t + 1) (η.extend e o)).selectedSet φ) φ -
              f ((η.extend e o).dom ∪ (cardGreedyTree f p t (η.extend e o)).selectedSet φ) φ)
            else 0 := by
        rw [← sum_extend_partition he (fun o φ ↦ (p φ).toReal *
          (f ((η.extend e o).dom ∪ (cardGreedyTree f p (t + 1) (η.extend e o)).selectedSet φ) φ -
            f ((η.extend e o).dom ∪ (cardGreedyTree f p t (η.extend e o)).selectedSet φ) φ))]
        refine Finset.sum_congr rfl fun φ _ ↦ ?_
        by_cases hc : η.ConsistentWith φ
        · simp only [hc, ↓reduceIte, cardGreedyTree_succ, h, ↓reduceDIte,
            DetTree.selectedSet_pick, PartialRealization.dom_extend, Finset.union_insert,
            Finset.insert_union, e]
        · simp only [hc, ↓reduceIte]
      have hR : (∑ φ : E → O, if η.ConsistentWith φ then
          (p φ).toReal * cardStepScore f p (cardLeafObs f p (t + 1) η φ) else 0) =
          ∑ o : O, ∑ φ : E → O, if (η.extend e o).ConsistentWith φ then
            (p φ).toReal * cardStepScore f p (cardLeafObs f p t (η.extend e o) φ) else 0 := by
        rw [← sum_extend_partition he (fun o φ ↦
          (p φ).toReal * cardStepScore f p (cardLeafObs f p t (η.extend e o) φ))]
        refine Finset.sum_congr rfl fun φ _ ↦ ?_
        by_cases hc : η.ConsistentWith φ
        · have hleaf : cardLeafObs f p (t + 1) η φ = cardLeafObs f p t (η.extend e (φ e)) φ := by
            simp only [cardLeafObs, cardGreedyTree_succ, h, ↓reduceDIte, DetTree.selectedSet_pick,
              PartialRealization.dom_extend, Finset.union_insert, Finset.insert_union, e]
          simp only [hc, ↓reduceIte, hleaf]
        · simp only [hc, ↓reduceIte]
      rw [hL, hR]
      refine Finset.sum_congr rfl fun o _ ↦
        sum_consistentWith_cardGreedy_succ_sub f p t (η.extend e o)
    · have h1 := cardGreedyTree_eq_done_of_not_nonempty f p (t + 1) η h
      have h2 := cardGreedyTree_eq_done_of_not_nonempty f p (t + 2) η h
      simp only [h1, h2, DetTree.selectedSet_done, sub_self, mul_zero, ite_self,
        Finset.sum_const_zero]
      symm; refine Finset.sum_eq_zero fun φ _ ↦ ?_
      by_cases hc : η.ConsistentWith φ
      · have hdom : (cardLeafObs f p (t + 1) η φ).dom = η.dom := by simp [cardLeafObs, h1]
        simp only [hc, ↓reduceIte, cardStepScore, hdom, h, ↓reduceDIte, mul_zero]
      · simp only [hc, ↓reduceIte]

/-- **Golovin–Krause Step Recurrence**: for an adaptive submodular and adaptive monotone `(f, p)`
and any policy `π_star` feasible under `{S | S.card ≤ k}`, the optimality gap after `t` steps of
`cardGreedyDet` is at most `k` times the marginal gain of the `(t + 1)`-th greedy step. -/
theorem expectedUtility_sub_le_mul_cardGreedyDet_step [Fintype E] [Fintype O]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    (hmono : IsAdaptiveMonotone f p) {k : ℕ} {π_star : AdaptivePolicy E O}
    (hfeas : π_star.IsFeasiblePolicy {S : Finset E | S.card ≤ k} p) (t : ℕ) :
    π_star.expectedUtility f p -
        (AdaptivePolicy.ofDet (cardGreedyDet f p t)).expectedUtility f p ≤
      (k : ℝ) * ((AdaptivePolicy.ofDet (cardGreedyDet f p (t + 1))).expectedUtility f p -
        (AdaptivePolicy.ofDet (cardGreedyDet f p t)).expectedUtility f p) := by
  classical
  have hstep_eq : (AdaptivePolicy.ofDet (cardGreedyDet f p (t + 1))).expectedUtility f p -
      (AdaptivePolicy.ofDet (cardGreedyDet f p t)).expectedUtility f p =
      ∑ φ : E → O, (p φ).toReal * cardStepScore f p ((cardGreedyDet f p t).finalObs φ) := by
    have hs := sum_consistentWith_cardGreedy_succ_sub f p t ⊥
    simp only [PartialRealization.bot_consistentWith, ↓reduceIte, PartialRealization.dom_bot,
      Finset.empty_union, cardLeafObs] at hs
    rw [AdaptivePolicy.expectedUtility_ofDet, AdaptivePolicy.expectedUtility_ofDet,
      ← Finset.sum_sub_distrib]
    simp only [← mul_sub, DetPolicy.selectedSet_def, cardGreedyDet_def, DetPolicy.finalObs_def]
      at hs ⊢
    exact hs
  have hsum_star : ∑ d_star : DetPolicy E O, (π_star.law d_star).toReal = 1 :=
    PMF.sum_toReal_eq_one π_star.law
  refine (expectedUtility_sub_le_sum_condMarginal hf hmono π_star (cardGreedyDet f p t)).trans ?_
  rw [hstep_eq]
  have hd_le : ∀ d_star : DetPolicy E O,
      (π_star.law d_star).toReal * ∑ φ : E → O, (p φ).toReal *
          ∑ e ∈ d_star.selectedSet φ \ (cardGreedyDet f p t).selectedSet φ,
            condMarginal f p e ((cardGreedyDet f p t).finalObs φ) ≤
        (π_star.law d_star).toReal * ((k : ℝ) *
          ∑ φ : E → O, (p φ).toReal * cardStepScore f p ((cardGreedyDet f p t).finalObs φ)) := by
    intro d_star
    by_cases hd : d_star ∈ π_star.law.support
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun φ _ ↦ ?_
      by_cases hφ : φ ∈ p.support
      · rw [← mul_assoc, mul_comm (k : ℝ) (p φ).toReal, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        let dg := cardGreedyDet f p t
        let ψ := dg.finalObs φ
        have hψ_pos : 0 < probConsistent p ψ :=
          probConsistent_pos_iff.mpr ⟨φ, hφ, dg.finalObs_consistentWith_self φ⟩
        have hk_card : (d_star.selectedSet φ).card ≤ k := hfeas d_star hd φ hφ
        change ∑ e ∈ d_star.selectedSet φ \ dg.selectedSet φ, condMarginal f p e ψ ≤
          (k : ℝ) * cardStepScore f p ψ
        dsimp only [cardStepScore]
        by_cases h : (Finset.univ \ ψ.dom).Nonempty
        · simp only [h, ↓reduceDIte]
          let e_next := argmaxScore (fun x ↦ condMarginal f p x ψ) (Finset.univ \ ψ.dom) h
          have hsc_nn : 0 ≤ condMarginal f p e_next ψ := by
            have ⟨x, hx⟩ := h
            exact (hmono.condMarginal_nonneg hψ_pos x).trans
              (score_le_argmaxScore (fun y ↦ condMarginal f p y ψ) (Finset.univ \ ψ.dom) h hx)
          calc
            ∑ e ∈ d_star.selectedSet φ \ dg.selectedSet φ, condMarginal f p e ψ
                ≤ ∑ _e ∈ d_star.selectedSet φ \ dg.selectedSet φ, condMarginal f p e_next ψ :=
              Finset.sum_le_sum fun e he ↦
                score_le_argmaxScore (fun y ↦ condMarginal f p y ψ) (Finset.univ \ ψ.dom) h
                  (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, by
                    rw [dg.dom_finalObs φ]; exact (Finset.mem_sdiff.mp he).2⟩)
            _ = ((d_star.selectedSet φ \ dg.selectedSet φ).card : ℝ) *
                  condMarginal f p e_next ψ := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (k : ℝ) * condMarginal f p e_next ψ :=
              mul_le_mul_of_nonneg_right
                (by exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hk_card) hsc_nn
        · have hempty : d_star.selectedSet φ \ dg.selectedSet φ = ∅ := by
            ext e
            simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and, not_not]
            intro _
            by_contra he_not
            exact h ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, by rwa [dg.dom_finalObs φ]⟩⟩
          simp [h, hempty]
      · have hz : p φ = 0 := by rwa [PMF.mem_support_iff, not_not] at hφ
        simp [hz]
    · have hz : π_star.law d_star = 0 := by rwa [PMF.mem_support_iff, not_not] at hd
      simp [hz]
  calc
    ∑ d_star : DetPolicy E O, (π_star.law d_star).toReal * ∑ φ : E → O, (p φ).toReal *
        ∑ e ∈ d_star.selectedSet φ \ (cardGreedyDet f p t).selectedSet φ,
          condMarginal f p e ((cardGreedyDet f p t).finalObs φ)
        ≤ ∑ d_star : DetPolicy E O, (π_star.law d_star).toReal * ((k : ℝ) *
            ∑ φ : E → O, (p φ).toReal * cardStepScore f p ((cardGreedyDet f p t).finalObs φ)) :=
      Finset.sum_le_sum fun d_star _ ↦ hd_le d_star
    _ = (∑ d_star : DetPolicy E O, (π_star.law d_star).toReal) * ((k : ℝ) *
          ∑ φ : E → O, (p φ).toReal * cardStepScore f p ((cardGreedyDet f p t).finalObs φ)) :=
      (Finset.sum_mul _ _ _).symm
    _ = (k : ℝ) * ∑ φ : E → O, (p φ).toReal *
          cardStepScore f p ((cardGreedyDet f p t).finalObs φ) := by rw [hsum_star, one_mul]

private lemma one_sub_inv_pow_le_exp {k : ℕ} (hk : 1 ≤ k) (l : ℕ) :
    (1 - 1 / (k : ℝ)) ^ l ≤ Real.exp (- (l : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have h1k : 0 ≤ 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hk_pos.le
    linarith
  induction l with
  | zero => simp
  | succ l ih =>
    have hexp1 : 1 - 1 / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by
      have h := Real.add_one_le_exp (-(1 / (k : ℝ)))
      linarith
    have hmul : (1 - 1 / (k : ℝ)) ^ (l + 1) ≤
        Real.exp (- (l : ℝ) / (k : ℝ)) * Real.exp (-(1 / (k : ℝ))) := by
      rw [pow_succ]
      exact mul_le_mul ih hexp1 h1k (Real.exp_pos _).le
    refine hmul.trans_eq ?_
    rw [← Real.exp_add]
    congr 1; push_cast; ring

/-- **Golovin–Krause (2011) Theorem 5.2**: for an adaptive submodular and adaptive monotone
`(f, p)` with `0 ≤ emptyExpected f p`, `1 ≤ k`, and any `k`-cardinality feasible policy `π_star`,
running `cardGreedyDet f p l` achieves at least `(1 - e^{-l/k}) * π_star.expectedUtility f p`. -/
theorem mul_expectedUtility_le_cardGreedyDet [Fintype E] [Fintype O]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    (hmono : IsAdaptiveMonotone f p) (hf0 : 0 ≤ emptyExpected f p) {k : ℕ} (hk : 1 ≤ k)
    (l : ℕ) {π_star : AdaptivePolicy E O}
    (hfeas : π_star.IsFeasiblePolicy {S : Finset E | S.card ≤ k} p) :
    (1 - Real.exp (- (l : ℝ) / (k : ℝ))) * π_star.expectedUtility f p ≤
      (AdaptivePolicy.ofDet (cardGreedyDet f p l)).expectedUtility f p := by
  let OPT := π_star.expectedUtility f p
  let g : ℕ → ℝ := fun t ↦ (AdaptivePolicy.ofDet (cardGreedyDet f p t)).expectedUtility f p
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have h1k : 0 ≤ 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hk_pos.le
    linarith
  have hgap : ∀ t : ℕ, OPT - g (t + 1) ≤ (1 - 1 / (k : ℝ)) * (OPT - g t) := fun t ↦ by
    have hstep := expectedUtility_sub_le_mul_cardGreedyDet_step hf hmono hfeas t
    have hmul : (k : ℝ) * (OPT - g (t + 1)) ≤ (k : ℝ) * ((1 - 1 / (k : ℝ)) * (OPT - g t)) := by
      have hrhs : (k : ℝ) * ((1 - 1 / (k : ℝ)) * (OPT - g t)) = ((k : ℝ) - 1) * (OPT - g t) := by
        field_simp
      rw [hrhs]
      linarith
    exact le_of_mul_le_mul_left hmul hk_pos
  have hpow : ∀ t : ℕ, OPT - g t ≤ (1 - 1 / (k : ℝ)) ^ t * (OPT - g 0) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      calc
        OPT - g (t + 1) ≤ (1 - 1 / (k : ℝ)) * (OPT - g t) := hgap t
        _ ≤ (1 - 1 / (k : ℝ)) * ((1 - 1 / (k : ℝ)) ^ t * (OPT - g 0)) :=
          mul_le_mul_of_nonneg_left ih h1k
        _ = (1 - 1 / (k : ℝ)) ^ (t + 1) * (OPT - g 0) := by rw [pow_succ']; ring
  have hg0 : g 0 = emptyExpected f p := by
    change (AdaptivePolicy.ofDet (cardGreedyDet f p 0)).expectedUtility f p = emptyExpected f p
    rw [cardGreedyDet_zero]
    exact AdaptivePolicy.expectedUtility_done f p
  have hOPT_nn : 0 ≤ OPT := hf0.trans (emptyExpected_le_expectedUtility hmono π_star)
  have hexp_bound : OPT - g l ≤ Real.exp (- (l : ℝ) / (k : ℝ)) * OPT := by
    calc
      OPT - g l ≤ (1 - 1 / (k : ℝ)) ^ l * (OPT - g 0) := hpow l
      _ ≤ (1 - 1 / (k : ℝ)) ^ l * OPT := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h1k l)
        linarith [hg0, hf0]
      _ ≤ Real.exp (- (l : ℝ) / (k : ℝ)) * OPT :=
        mul_le_mul_of_nonneg_right (one_sub_inv_pow_le_exp hk l) hOPT_nn
  change (1 - Real.exp (- (l : ℝ) / (k : ℝ))) * OPT ≤ g l
  linarith

/-- `k`-unconditional version of `mul_expectedUtility_le_cardGreedyDet` assuming pointwise
nonnegativity `0 ≤ f S φ` (handles `k = 0` via `-(l : ℝ) / 0 = 0` and `1 - exp 0 = 0`). -/
theorem mul_expectedUtility_le_cardGreedyDet_of_nonneg [Fintype E] [Fintype O]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    (hmono : IsAdaptiveMonotone f p) (hf_nonneg : ∀ S φ, 0 ≤ f S φ) {k : ℕ} (l : ℕ)
    {π_star : AdaptivePolicy E O}
    (hfeas : π_star.IsFeasiblePolicy {S : Finset E | S.card ≤ k} p) :
    (1 - Real.exp (- (l : ℝ) / (k : ℝ))) * π_star.expectedUtility f p ≤
      (AdaptivePolicy.ofDet (cardGreedyDet f p l)).expectedUtility f p := by
  by_cases hk : 1 ≤ k
  · exact mul_expectedUtility_le_cardGreedyDet hf hmono
      (emptyExpected_nonneg p (fun φ ↦ hf_nonneg ∅ φ)) hk l hfeas
  · have hk0 : k = 0 := by omega
    subst hk0
    simp only [Nat.cast_zero, div_zero, Real.exp_zero, sub_self, zero_mul]
    exact AdaptivePolicy.expectedUtility_nonneg hf_nonneg p _

/-- Classic `(1 - e⁻¹)` approximation bound for `k`-step adaptive greedy (`l = k ≥ 1`). -/
theorem one_sub_inv_exp_mul_le_cardGreedyDet [Fintype E] [Fintype O]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    (hmono : IsAdaptiveMonotone f p) (hf0 : 0 ≤ emptyExpected f p) {k : ℕ} (hk : 1 ≤ k)
    {π_star : AdaptivePolicy E O}
    (hfeas : π_star.IsFeasiblePolicy {S : Finset E | S.card ≤ k} p) :
    (1 - (Real.exp 1)⁻¹) * π_star.expectedUtility f p ≤
      (AdaptivePolicy.ofDet (cardGreedyDet f p k)).expectedUtility f p := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbound := mul_expectedUtility_le_cardGreedyDet hf hmono hf0 hk k hfeas
  have hexp : Real.exp (- (k : ℝ) / (k : ℝ)) = (Real.exp 1)⁻¹ := by
    rw [neg_div, div_self hk_ne, Real.exp_neg]
  rwa [hexp] at hbound

end CardGreedy

/-! ### Blockwise meta-round adaptive greedy on partition matroids -/

section BlockGreedy
variable {E O : Type*}

/-- Single-block adaptive greedy decision tree running up to `r` steps inside block `B` from
partial realization `ψ`, then continuing with `cont ψ_end` at the block's terminal leaf `ψ_end`.
-/
noncomputable def blockStepTree [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (B : Finset E) (cont : PartialRealization E O → DetTree E O) :
    ℕ → PartialRealization E O → DetTree E O
  | 0, ψ => cont ψ
  | r + 1, ψ => by
      classical
      exact if h : (B \ ψ.dom).Nonempty then
        let e := argmaxScore (fun x ↦ condMarginal f p x ψ) (B \ ψ.dom) h
        .pick e (fun o ↦ blockStepTree f p B cont r (ψ.extend e o))
      else cont ψ

private lemma blockStepTree_zero [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (B : Finset E) (cont : PartialRealization E O → DetTree E O)
    (ψ : PartialRealization E O) :
    blockStepTree f p B cont 0 ψ = cont ψ := by
  unfold blockStepTree; rfl

private lemma blockStepTree_succ [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (B : Finset E)
    (cont : PartialRealization E O → DetTree E O) (r : ℕ) (ψ : PartialRealization E O) :
    blockStepTree f p B cont (r + 1) ψ =
      if h : (B \ ψ.dom).Nonempty then
        let e := argmaxScore (fun x ↦ condMarginal f p x ψ) (B \ ψ.dom) h
        .pick e (fun o ↦ blockStepTree f p B cont r (ψ.extend e o))
      else cont ψ := by
  cases Subsingleton.elim ‹DecidableEq E› (Classical.typeDecidableEq E)
  rw [blockStepTree.eq_2]
  split_ifs <;> first | rfl | contradiction

/-- Sequential meta-round adaptive greedy tree over `b` blocks `part : Fin b → Finset E` with
round budgets `rounds : Fin b → ℕ`, retaining all observed outcomes across meta-rounds. -/
noncomputable def blockGreedyTree [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) :
    {b : ℕ} → (Fin b → Finset E) → (Fin b → ℕ) → PartialRealization E O → DetTree E O
  | 0, _, _, _ => .done
  | _ + 1, part, rounds, ψ =>
      blockStepTree f p (part 0)
        (blockGreedyTree f p (fun z ↦ part z.succ) (fun z ↦ rounds z.succ))
        (rounds 0) ψ

private lemma isReduced_blockStepTree [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (B : Finset E) (cont : PartialRealization E O → DetTree E O)
    (hcont : ∀ ψ', (cont ψ').IsReduced ψ') (r : ℕ) (ψ : PartialRealization E O) :
    (blockStepTree f p B cont r ψ).IsReduced ψ := by
  classical
  induction r generalizing ψ with
  | zero => rw [blockStepTree_zero]; exact hcont ψ
  | succ r ih =>
    rw [blockStepTree_succ]
    split_ifs with h
    · let e := argmaxScore (fun x ↦ condMarginal f p x ψ) (B \ ψ.dom) h
      exact ⟨(Finset.mem_sdiff.mp (argmaxScore_mem _ _ h)).2, fun o ↦ ih (ψ.extend e o)⟩
    · exact hcont ψ

/-- `blockGreedyTree f p part rounds ψ` is reduced relative to `ψ`. -/
theorem isReduced_blockGreedyTree [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) {b : ℕ} (part : Fin b → Finset E) (rounds : Fin b → ℕ)
    (ψ : PartialRealization E O) :
    (blockGreedyTree f p part rounds ψ).IsReduced ψ := by
  induction b generalizing ψ with
  | zero => unfold blockGreedyTree; exact trivial
  | succ b ih =>
    unfold blockGreedyTree
    exact isReduced_blockStepTree f p (part 0) _ (fun ψ' ↦ ih _ _ ψ') (rounds 0) ψ

/-- Deterministic sequential meta-round adaptive greedy policy on `b` blocks `part` with
per-block round budgets `rounds`, retaining all observations across meta-rounds. -/
noncomputable def blockGreedyDet [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) {b : ℕ} (part : Fin b → Finset E) (rounds : Fin b → ℕ) : DetPolicy E O :=
  ⟨blockGreedyTree f p part rounds ⊥, isReduced_blockGreedyTree f p part rounds ⊥⟩

/-- Definitional formula for `blockGreedyDet`. -/
theorem blockGreedyDet_def [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) {b : ℕ} (part : Fin b → Finset E) (rounds : Fin b → ℕ) :
    blockGreedyDet f p part rounds =
      ⟨blockGreedyTree f p part rounds ⊥, isReduced_blockGreedyTree f p part rounds ⊥⟩ := by
  unfold blockGreedyDet; rfl

/-- Zero-block `blockGreedyDet` equals `DetPolicy.done`. -/
@[simp]
theorem blockGreedyDet_zero [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (part : Fin 0 → Finset E) (rounds : Fin 0 → ℕ) :
    blockGreedyDet f p part rounds = .done := by
  apply DetPolicy.ext
  change blockGreedyTree f p part rounds ⊥ = DetTree.done
  rw [blockGreedyTree.eq_1]

private noncomputable def blockStepEnd [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (B : Finset E) :
    ℕ → PartialRealization E O → (E → O) → PartialRealization E O
  | 0, ψ, _ => ψ
  | r + 1, ψ, φ =>
      if h : (B \ ψ.dom).Nonempty then
        let e := argmaxScore (fun x ↦ condMarginal f p x ψ) (B \ ψ.dom) h
        blockStepEnd f p B r (ψ.extend e (φ e)) φ
      else ψ

private lemma blockStepEnd_mono_consistentWith [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (B : Finset E) (r : ℕ)
    {ψ : PartialRealization E O} {φ : E → O} (hψ : ψ.ConsistentWith φ) :
    ψ ≤ blockStepEnd f p B r ψ φ ∧ (blockStepEnd f p B r ψ φ).ConsistentWith φ := by
  induction r generalizing ψ with
  | zero => exact ⟨le_rfl, hψ⟩
  | succ r ih =>
    dsimp only [blockStepEnd]
    split_ifs with h
    · let e := argmaxScore (fun x ↦ condMarginal f p x ψ) (B \ ψ.dom) h
      have he : e ∉ ψ.dom := (Finset.mem_sdiff.mp (argmaxScore_mem _ _ h)).2
      obtain ⟨hle2, hc2⟩ := ih ((PartialRealization.extend_consistentWith_iff he).mpr ⟨hψ, rfl⟩)
      exact ⟨(PartialRealization.le_extend_of_notMem he (φ e)).trans hle2, hc2⟩
    · exact ⟨le_rfl, hψ⟩

private lemma selectedSet_blockStepTree_subset [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (B : Finset E)
    (cont : PartialRealization E O → DetTree E O) (r : ℕ) (ψ : PartialRealization E O)
    (φ : E → O) :
    (blockStepTree f p B cont r ψ).selectedSet φ ⊆
      B ∪ (cont (blockStepEnd f p B r ψ φ)).selectedSet φ := by
  induction r generalizing ψ with
  | zero => exact Finset.subset_union_right
  | succ r ih =>
    rw [blockStepTree_succ]; dsimp only [blockStepEnd]
    split_ifs with h
    · rw [DetTree.selectedSet_pick]
      exact Finset.insert_subset
        (Finset.mem_union_left _ (Finset.mem_sdiff.mp (argmaxScore_mem _ _ h)).1) (ih _)
    · exact Finset.subset_union_right

private lemma selectedSet_blockGreedyTree_subset [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    ∀ {b : ℕ} (part : Fin b → Finset E) (rounds : Fin b → ℕ) (ψ : PartialRealization E O)
      (φ : E → O),
      (blockGreedyTree f p part rounds ψ).selectedSet φ ⊆ Finset.univ.biUnion part
  | 0, _, _, _, _ => by simp [blockGreedyTree]
  | _ + 1, part, rounds, ψ, φ => by
    have hsub := selectedSet_blockStepTree_subset f p (part 0)
      (blockGreedyTree f p (fun z ↦ part z.succ) (fun z ↦ rounds z.succ)) (rounds 0) ψ φ
    refine hsub.trans (Finset.union_subset ?_ ?_)
    · exact fun x hx ↦ Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, hx⟩
    · refine (selectedSet_blockGreedyTree_subset f p (fun z ↦ part z.succ)
        (fun z ↦ rounds z.succ) _ φ).trans fun x hx ↦ ?_
      rcases Finset.mem_biUnion.mp hx with ⟨z, _, hxz⟩
      exact Finset.mem_biUnion.mpr ⟨z.succ, Finset.mem_univ _, hxz⟩

/-- Every realization path of `blockGreedyDet f p part rounds` selects a subset of
`Finset.univ.biUnion part`. -/
theorem selectedSet_blockGreedyDet_subset [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) {b : ℕ} (part : Fin b → Finset E)
    (rounds : Fin b → ℕ) (φ : E → O) :
    (blockGreedyDet f p part rounds).selectedSet φ ⊆ Finset.univ.biUnion part := by
  rw [DetPolicy.selectedSet_def, blockGreedyDet_def]
  exact selectedSet_blockGreedyTree_subset f p part rounds ⊥ φ

private lemma card_selectedSet_blockStepTree_inter_le [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (B P : Finset E)
    (cont : PartialRealization E O → DetTree E O) (φ : E → O)
    (hcont : ∀ ψ', ((cont ψ').selectedSet φ ∩ P).card = 0) :
    ∀ (r : ℕ) (ψ : PartialRealization E O),
      ((blockStepTree f p B cont r ψ).selectedSet φ ∩ P).card ≤ r
  | 0, ψ => by rw [blockStepTree_zero]; exact (hcont ψ).le
  | r + 1, ψ => by
    rw [blockStepTree_succ]
    split_ifs with h
    · rw [DetTree.selectedSet_pick]
      by_cases heP : argmaxScore (fun x ↦ condMarginal f p x ψ) (B \ ψ.dom) h ∈ P
      · rw [Finset.insert_inter_of_mem heP]
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          (card_selectedSet_blockStepTree_inter_le f p B P cont φ hcont r _) 1)
      · rw [Finset.insert_inter_of_notMem heP]
        exact (card_selectedSet_blockStepTree_inter_le f p B P cont φ hcont r _).trans
          (Nat.le_succ r)
    · exact (hcont ψ).le.trans (Nat.zero_le _)

private lemma card_selectedSet_inter_blockGreedyTree_le [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    ∀ {b : ℕ} (part : Fin b → Finset E), Pairwise (Disjoint on part) →
      ∀ (rounds : Fin b → ℕ) (ψ : PartialRealization E O) (φ : E → O) (z : Fin b),
        ((blockGreedyTree f p part rounds ψ).selectedSet φ ∩ part z).card ≤ rounds z
  | 0, _, _, _, _, _, z => Fin.elim0 z
  | _ + 1, part, hdisj, rounds, ψ, φ, z => by
    refine Fin.cases ?_ ?_ z
    · refine card_selectedSet_blockStepTree_inter_le f p (part 0) (part 0) _ φ
        (fun ψ' ↦ Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_))
        (rounds 0) ψ
      rw [Finset.mem_inter] at hx
      rcases Finset.mem_biUnion.mp (selectedSet_blockGreedyTree_subset f p
        (fun j ↦ part j.succ) (fun j ↦ rounds j.succ) ψ' φ hx.1) with ⟨j, _, hxj⟩
      exact Finset.disjoint_left.mp (hdisj (Fin.succ_ne_zero j)) hxj hx.2
    · intro j
      let tailPart : Fin _ → Finset E := fun i ↦ part i.succ
      let tailRounds : Fin _ → ℕ := fun i ↦ rounds i.succ
      have hsub : (blockGreedyTree f p part rounds ψ).selectedSet φ ∩ part j.succ ⊆
          (blockGreedyTree f p tailPart tailRounds
            (blockStepEnd f p (part 0) (rounds 0) ψ φ)).selectedSet φ ∩ part j.succ := by
        intro x hx
        rw [Finset.mem_inter] at hx ⊢
        rcases Finset.mem_union.mp (selectedSet_blockStepTree_subset f p (part 0)
            (blockGreedyTree f p tailPart tailRounds) (rounds 0) ψ φ hx.1) with hx0 | hxt
        · exact False.elim (Finset.disjoint_left.mp (hdisj (Fin.succ_ne_zero j).symm) hx0 hx.2)
        · exact ⟨hxt, hx.2⟩
      exact (Finset.card_le_card hsub).trans (card_selectedSet_inter_blockGreedyTree_le f p
        tailPart (fun a b hab ↦ hdisj (Fin.succ_injective _ |>.ne hab)) tailRounds _ φ j)

/-- Along every realization `φ` and for every pairwise-disjoint block `part z`, `blockGreedyDet`
selects at most `rounds z` items inside `part z`. -/
theorem card_selectedSet_inter_blockGreedyDet_le [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) {b : ℕ} {part : Fin b → Finset E}
    (hdisj : Pairwise (Disjoint on part)) (rounds : Fin b → ℕ) (φ : E → O) (z : Fin b) :
    ((blockGreedyDet f p part rounds).selectedSet φ ∩ part z).card ≤ rounds z := by
  rw [DetPolicy.selectedSet_def, blockGreedyDet_def]
  exact card_selectedSet_inter_blockGreedyTree_le f p part hdisj rounds ⊥ φ z

private noncomputable def blockGreedyEnd [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    {b : ℕ} → (Fin b → Finset E) → (Fin b → ℕ) →
      PartialRealization E O → (E → O) → PartialRealization E O
  | 0, _, _, ψ, _ => ψ
  | _ + 1, part, rounds, ψ, φ =>
      blockGreedyEnd f p (fun z ↦ part z.succ) (fun z ↦ rounds z.succ)
        (blockStepEnd f p (part 0) (rounds 0) ψ φ) φ

private lemma blockGreedyEnd_mono_consistentWith [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    ∀ {b : ℕ} (part : Fin b → Finset E) (rounds : Fin b → ℕ)
      {ψ : PartialRealization E O} {φ : E → O}, ψ.ConsistentWith φ →
      ψ ≤ blockGreedyEnd f p part rounds ψ φ ∧
        (blockGreedyEnd f p part rounds ψ φ).ConsistentWith φ
  | 0, _, _, _, _, hψ => ⟨le_rfl, hψ⟩
  | _ + 1, part, rounds, ψ, φ, hψ => by
    obtain ⟨hle1, hc1⟩ := blockStepEnd_mono_consistentWith f p (part 0) (rounds 0) hψ
    obtain ⟨hle2, hc2⟩ := blockGreedyEnd_mono_consistentWith f p (fun z ↦ part z.succ)
      (fun z ↦ rounds z.succ) hc1
    exact ⟨hle1.trans hle2, hc2⟩

private lemma blockStepEnd_dom_eq [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (B : Finset E)
    (cont : PartialRealization E O → DetTree E O) :
    ∀ (r : ℕ) (ψ : PartialRealization E O) (φ : E → O),
      ψ.dom ∪ (blockStepTree f p B cont r ψ).selectedSet φ =
        (blockStepEnd f p B r ψ φ).dom ∪ (cont (blockStepEnd f p B r ψ φ)).selectedSet φ
  | 0, _, _ => rfl
  | r + 1, ψ, φ => by
    rw [blockStepTree_succ]; dsimp only [blockStepEnd]
    split_ifs with h
    · rw [DetTree.selectedSet_pick]
      let e := argmaxScore (fun x ↦ condMarginal f p x ψ) (B \ ψ.dom) h
      have ih := blockStepEnd_dom_eq f p B cont r (ψ.extend e (φ e)) φ
      rw [PartialRealization.dom_extend, Finset.insert_union] at ih
      rw [Finset.union_insert]
      exact ih
    · rfl

private lemma blockGreedyEnd_dom_eq [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    ∀ {b : ℕ} (part : Fin b → Finset E) (rounds : Fin b → ℕ)
      (ψ : PartialRealization E O) (φ : E → O),
      ψ.dom ∪ (blockGreedyTree f p part rounds ψ).selectedSet φ =
        (blockGreedyEnd f p part rounds ψ φ).dom
  | 0, _, _, ψ, φ => by simp [blockGreedyTree, blockGreedyEnd]
  | _ + 1, part, rounds, ψ, φ => by
    change ψ.dom ∪ (blockStepTree f p (part 0) _ (rounds 0) ψ).selectedSet φ = _
    rw [blockStepEnd_dom_eq, blockGreedyEnd_dom_eq f p (fun z ↦ part z.succ)
      (fun z ↦ rounds z.succ)]
    rfl

private noncomputable def blockStepGain [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (B : Finset E) :
    ℕ → PartialRealization E O → (E → O) → ℝ
  | 0, _, _ => 0
  | r + 1, ψ, φ =>
      if h : (B \ ψ.dom).Nonempty then
        let e := argmaxScore (fun x ↦ condMarginal f p x ψ) (B \ ψ.dom) h
        condMarginal f p e ψ + blockStepGain f p B r (ψ.extend e (φ e)) φ
      else 0

private lemma blockStepGain_nonneg [Fintype E] [Fintype O] [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hmono : IsAdaptiveMonotone f p)
    (B : Finset E) {φ : E → O} (hφ : φ ∈ p.support) :
    ∀ (r : ℕ) (ψ : PartialRealization E O),
      ψ.ConsistentWith φ → 0 ≤ blockStepGain f p B r ψ φ
  | 0, _, _ => by simp [blockStepGain]
  | r + 1, ψ, hψ => by
    dsimp only [blockStepGain]
    split_ifs with h
    · let e := argmaxScore (fun x ↦ condMarginal f p x ψ) (B \ ψ.dom) h
      have he : e ∉ ψ.dom := (Finset.mem_sdiff.mp (argmaxScore_mem _ _ h)).2
      exact add_nonneg (hmono.condMarginal_nonneg (probConsistent_pos_iff.mpr ⟨φ, hφ, hψ⟩) e)
        (blockStepGain_nonneg hmono B hφ r (ψ.extend e (φ e))
          ((PartialRealization.extend_consistentWith_iff he).mpr ⟨hψ, rfl⟩))
    · exact le_rfl

private noncomputable def blockGreedyGain [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    {b : ℕ} → (Fin b → Finset E) → (Fin b → ℕ) → PartialRealization E O → (E → O) → ℝ
  | 0, _, _, _, _ => 0
  | _ + 1, part, rounds, ψ, φ =>
      blockStepGain f p (part 0) (rounds 0) ψ φ +
        blockGreedyGain f p (fun z ↦ part z.succ) (fun z ↦ rounds z.succ)
          (blockStepEnd f p (part 0) (rounds 0) ψ φ) φ

private lemma blockStepTree_telescoping_cont [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (B : Finset E)
    (cont : PartialRealization E O → DetTree E O) (G : PartialRealization E O → (E → O) → ℝ)
    (hcont : ∀ ψ' : PartialRealization E O,
      (∑ φ : E → O, if ψ'.ConsistentWith φ then (p φ).toReal *
        (f (ψ'.dom ∪ (cont ψ').selectedSet φ) φ - f ψ'.dom φ) else 0) =
      ∑ φ : E → O, if ψ'.ConsistentWith φ then (p φ).toReal * G ψ' φ else 0) :
    ∀ (r : ℕ) (ψ : PartialRealization E O),
      (∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal *
        (f (ψ.dom ∪ (blockStepTree f p B cont r ψ).selectedSet φ) φ - f ψ.dom φ) else 0) =
      ∑ φ : E → O, if ψ.ConsistentWith φ then
        (p φ).toReal * (blockStepGain f p B r ψ φ + G (blockStepEnd f p B r ψ φ) φ) else 0
  | 0, ψ => by
    simp only [blockStepTree_zero, blockStepGain, blockStepEnd, zero_add]
    exact hcont ψ
  | r + 1, ψ => by
    rw [blockStepTree_succ]; dsimp only [blockStepGain, blockStepEnd]
    split_ifs with h
    · let e := argmaxScore (fun x ↦ condMarginal f p x ψ) (B \ ψ.dom) h
      have he : e ∉ ψ.dom := (Finset.mem_sdiff.mp (argmaxScore_mem _ _ h)).2
      have hhead : (∑ φ : E → O, if ψ.ConsistentWith φ then
          (p φ).toReal * (f (insert e ψ.dom) φ - f ψ.dom φ) else 0) =
          ∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal * condMarginal f p e ψ else 0 := by
        rw [← probConsistent_mul_condMarginal, probConsistent_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun φ _ ↦ by split_ifs <;> ring
      have hsplit : (∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal *
          (f (ψ.dom ∪ (DetTree.pick e (fun o ↦
            blockStepTree f p B cont r (ψ.extend e o))).selectedSet φ) φ - f ψ.dom φ) else 0) =
          (∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal * condMarginal f p e ψ else 0) +
          ∑ o : O, ∑ φ : E → O, if (ψ.extend e o).ConsistentWith φ then (p φ).toReal *
            (f ((ψ.extend e o).dom ∪ (blockStepTree f p B cont r (ψ.extend e o)).selectedSet φ)
              φ - f (ψ.extend e o).dom φ) else 0 := by
        rw [← hhead, ← sum_extend_partition he (fun o φ ↦ (p φ).toReal *
          (f ((ψ.extend e o).dom ∪ (blockStepTree f p B cont r (ψ.extend e o)).selectedSet φ)
            φ - f (ψ.extend e o).dom φ)), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun φ _ ↦ ?_
        by_cases hc : ψ.ConsistentWith φ
        · simp only [hc, ↓reduceIte, DetTree.selectedSet_pick, PartialRealization.dom_extend,
            Finset.union_insert, Finset.insert_union, e]; ring
        · simp only [hc, ↓reduceIte, add_zero]
      have hih : (∑ o : O, ∑ φ : E → O, if (ψ.extend e o).ConsistentWith φ then (p φ).toReal *
          (f ((ψ.extend e o).dom ∪ (blockStepTree f p B cont r (ψ.extend e o)).selectedSet φ) φ -
            f (ψ.extend e o).dom φ) else 0) =
          ∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal *
            (blockStepGain f p B r (ψ.extend e (φ e)) φ +
              G (blockStepEnd f p B r (ψ.extend e (φ e)) φ) φ) else 0 := by
        rw [sum_extend_partition he (fun o φ ↦ (p φ).toReal *
          (blockStepGain f p B r (ψ.extend e o) φ + G (blockStepEnd f p B r (ψ.extend e o) φ) φ))]
        exact Finset.sum_congr rfl fun o _ ↦
          blockStepTree_telescoping_cont f p B cont G hcont r (ψ.extend e o)
      rw [hsplit, hih, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun φ _ ↦ by split_ifs <;> ring
    · simp only [zero_add]; exact hcont ψ

private lemma blockGreedyTree_telescoping [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    ∀ {b : ℕ} (part : Fin b → Finset E) (rounds : Fin b → ℕ) (ψ : PartialRealization E O),
      (∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal *
        (f (ψ.dom ∪ (blockGreedyTree f p part rounds ψ).selectedSet φ) φ - f ψ.dom φ) else 0) =
      ∑ φ : E → O, if ψ.ConsistentWith φ then
        (p φ).toReal * blockGreedyGain f p part rounds ψ φ else 0
  | 0, _, _, _ => by simp [blockGreedyTree, blockGreedyGain]
  | _ + 1, part, rounds, ψ =>
    blockStepTree_telescoping_cont f p (part 0)
      (blockGreedyTree f p (fun z ↦ part z.succ) (fun z ↦ rounds z.succ))
      (blockGreedyGain f p (fun z ↦ part z.succ) (fun z ↦ rounds z.succ))
      (fun ψ' ↦ blockGreedyTree_telescoping f p (fun z ↦ part z.succ) (fun z ↦ rounds z.succ) ψ')
      (rounds 0) ψ

private lemma expectedUtility_blockGreedyDet_sub_emptyExpected [Fintype E] [Fintype O]
    [DecidableEq E] (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) {b : ℕ}
    (part : Fin b → Finset E) (rounds : Fin b → ℕ) :
    (AdaptivePolicy.ofDet (blockGreedyDet f p part rounds)).expectedUtility f p -
        emptyExpected f p =
      ∑ φ : E → O, (p φ).toReal * blockGreedyGain f p part rounds ⊥ φ := by
  have htele := blockGreedyTree_telescoping f p part rounds ⊥
  simp only [PartialRealization.bot_consistentWith, ↓reduceIte, PartialRealization.dom_bot,
    Finset.empty_union] at htele
  rw [AdaptivePolicy.expectedUtility_ofDet, emptyExpected_def, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, DetPolicy.selectedSet_def, blockGreedyDet_def]
  exact htele

private lemma mul_condMarginal_le_blockStepGain [Fintype E] [Fintype O] [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    (B : Finset E) {φ : E → O} (hφ : φ ∈ p.support) {ψ_final : PartialRealization E O}
    (hψ_final : 0 < probConsistent p ψ_final) :
    ∀ (r : ℕ) (ψ : PartialRealization E O),
      ψ.ConsistentWith φ → blockStepEnd f p B r ψ φ ≤ ψ_final → ¬ (B ⊆ ψ_final.dom) →
      ∀ e ∈ B \ ψ_final.dom,
        (r : ℝ) * condMarginal f p e ψ_final ≤ blockStepGain f p B r ψ φ
  | 0, _, _, _, _, _, _ => by simp [blockStepGain]
  | r + 1, ψ, hψ, hle_end, hnot_sub, e, he => by
    have hψ_le : ψ ≤ ψ_final :=
      (blockStepEnd_mono_consistentWith f p B (r + 1) hψ).1.trans hle_end
    have hnonempty : (B \ ψ.dom).Nonempty := by
      rw [Finset.not_subset] at hnot_sub
      rcases hnot_sub with ⟨x, hxB, hxnot⟩
      exact ⟨x, Finset.mem_sdiff.mpr ⟨hxB, fun hmem ↦ hxnot (hψ_le.1 hmem)⟩⟩
    dsimp only [blockStepGain]; simp only [hnonempty, ↓reduceDIte]
    let e₀ := argmaxScore (fun x ↦ condMarginal f p x ψ) (B \ ψ.dom) hnonempty
    have he₀_not : e₀ ∉ ψ.dom := (Finset.mem_sdiff.mp (argmaxScore_mem _ _ hnonempty)).2
    have he_cand : e ∈ B \ ψ.dom :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp he).1, fun hm ↦ (Finset.mem_sdiff.mp he).2
        (hψ_le.1 hm)⟩
    have hstep_le : condMarginal f p e ψ_final ≤ condMarginal f p e₀ ψ :=
      (hf.condMarginal_le hψ_le hψ_final (Finset.mem_sdiff.mp he).2).trans
        (score_le_argmaxScore (fun x ↦ condMarginal f p x ψ) (B \ ψ.dom) hnonempty he_cand)
    have hle_next : blockStepEnd f p B r (ψ.extend e₀ (φ e₀)) φ ≤ ψ_final := by
      dsimp only [blockStepEnd] at hle_end; simpa only [hnonempty, ↓reduceDIte] using hle_end
    have hih := mul_condMarginal_le_blockStepGain hf B hφ hψ_final r (ψ.extend e₀ (φ e₀))
      ((PartialRealization.extend_consistentWith_iff he₀_not).mpr ⟨hψ, rfl⟩)
      hle_next hnot_sub e he
    push_cast; linarith

private lemma sum_sdiff_block_le_mul_blockStepGain [Fintype E] [Fintype O] [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    (hmono : IsAdaptiveMonotone f p) (B : Finset E) {φ : E → O} (hφ : φ ∈ p.support)
    {ψ_final : PartialRealization E O} (hψ_final : 0 < probConsistent p ψ_final)
    {r cap : ℕ} {α : ℝ} (hα : 0 ≤ α) (hcap : (cap : ℝ) ≤ α * (r : ℝ))
    {ψ : PartialRealization E O} (hψ : ψ.ConsistentWith φ)
    (hle_end : blockStepEnd f p B r ψ φ ≤ ψ_final)
    {S : Finset E} (hSB : S ⊆ B \ ψ_final.dom) (hScard : S.card ≤ cap) :
    ∑ e ∈ S, condMarginal f p e ψ_final ≤ α * blockStepGain f p B r ψ φ := by
  have hgain_nn : 0 ≤ blockStepGain f p B r ψ φ := blockStepGain_nonneg hmono B hφ r ψ hψ
  by_cases hsub : B ⊆ ψ_final.dom
  · have hS_empty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e heS ↦
      (Finset.mem_sdiff.mp (hSB heS)).2 (hsub (Finset.mem_sdiff.mp (hSB heS)).1)
    rw [hS_empty, Finset.sum_empty]
    exact mul_nonneg hα hgain_nn
  · rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have hcap_nat : cap = 0 := by
        have : (cap : ℝ) = 0 := le_antisymm (by simpa using hcap) (Nat.cast_nonneg cap)
        exact_mod_cast this
      have hS_empty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hcap_nat ▸ hScard))
      rw [hS_empty, Finset.sum_empty]; simp [blockStepGain]
    · have hr_real : (0 : ℝ) < r := by exact_mod_cast hr_pos
      have hmul : (r : ℝ) * ∑ e ∈ S, condMarginal f p e ψ_final ≤
          (r : ℝ) * (α * blockStepGain f p B r ψ φ) := by
        calc
          (r : ℝ) * ∑ e ∈ S, condMarginal f p e ψ_final
              = ∑ e ∈ S, (r : ℝ) * condMarginal f p e ψ_final := Finset.mul_sum _ _ _
          _ ≤ ∑ _e ∈ S, blockStepGain f p B r ψ φ :=
            Finset.sum_le_sum fun e he ↦
              mul_condMarginal_le_blockStepGain hf B hφ hψ_final r ψ hψ hle_end hsub e (hSB he)
          _ = (S.card : ℝ) * blockStepGain f p B r ψ φ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (cap : ℝ) * blockStepGain f p B r ψ φ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) hgain_nn
          _ ≤ (α * (r : ℝ)) * blockStepGain f p B r ψ φ :=
            mul_le_mul_of_nonneg_right hcap hgain_nn
          _ = (r : ℝ) * (α * blockStepGain f p B r ψ φ) := by ring
      exact le_of_mul_le_mul_left hmul hr_real

private lemma sum_eq_sum_inter_of_subset_biUnion [DecidableEq E]
    {b : ℕ} {part : Fin b → Finset E} (hdisj : Pairwise (Disjoint on part))
    {S : Finset E} (hS : S ⊆ Finset.univ.biUnion part) (g : E → ℝ) :
    ∑ e ∈ S, g e = ∑ z : Fin b, ∑ e ∈ S ∩ part z, g e := by
  have hU : S = Finset.univ.biUnion (fun z ↦ S ∩ part z) := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and]
    exact ⟨fun he ↦ let ⟨z, _, hz⟩ := Finset.mem_biUnion.mp (hS he); ⟨z, he, hz⟩,
      fun ⟨_, he, _⟩ ↦ he⟩
  conv_lhs => rw [hU]
  exact Finset.sum_biUnion fun i _ j _ hij ↦
    (hdisj hij).mono Finset.inter_subset_right Finset.inter_subset_right

private lemma sum_sdiff_blocks_le_mul_blockGreedyGain [Fintype E] [Fintype O] [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    (hmono : IsAdaptiveMonotone f p) {φ : E → O} (hφ : φ ∈ p.support)
    {ψ_final : PartialRealization E O} (hψ_final : 0 < probConsistent p ψ_final)
    {α : ℝ} (hα : 0 ≤ α) :
    ∀ {b : ℕ} (part : Fin b → Finset E) (cap rounds : Fin b → ℕ),
      (∀ z : Fin b, (cap z : ℝ) ≤ α * (rounds z : ℝ)) →
      ∀ (ψ : PartialRealization E O),
      ψ.ConsistentWith φ → blockGreedyEnd f p part rounds ψ φ ≤ ψ_final →
      ∀ (S : Finset E), (∀ z : Fin b, S ∩ part z ⊆ part z \ ψ_final.dom) →
        (∀ z : Fin b, (S ∩ part z).card ≤ cap z) →
        ∑ z : Fin b, ∑ e ∈ S ∩ part z, condMarginal f p e ψ_final ≤
          α * blockGreedyGain f p part rounds ψ φ
  | 0, _, _, _, _, _, _, _, _, _, _ => by simp [blockGreedyGain]
  | b + 1, part, cap, rounds, hcap, ψ, hψ, hle_end, S, hS, hScard => by
    let ψ' := blockStepEnd f p (part 0) (rounds 0) ψ φ
    obtain ⟨_, hc'⟩ := blockStepEnd_mono_consistentWith f p (part 0) (rounds 0) hψ
    obtain ⟨hle_tail, _⟩ := blockGreedyEnd_mono_consistentWith f p (fun z ↦ part z.succ)
      (fun z ↦ rounds z.succ) hc'
    have h0_bound : ∑ e ∈ S ∩ part 0, condMarginal f p e ψ_final ≤
        α * blockStepGain f p (part 0) (rounds 0) ψ φ :=
      sum_sdiff_block_le_mul_blockStepGain hf hmono (part 0) hφ hψ_final hα (hcap 0)
        hψ (hle_tail.trans hle_end) (hS 0) (hScard 0)
    have h1_bound : ∑ j : Fin b, ∑ e ∈ S ∩ part j.succ, condMarginal f p e ψ_final ≤
        α * blockGreedyGain f p (fun z ↦ part z.succ) (fun z ↦ rounds z.succ) ψ' φ :=
      sum_sdiff_blocks_le_mul_blockGreedyGain hf hmono hφ hψ_final hα
        (fun z ↦ part z.succ) (fun z ↦ cap z.succ) (fun z ↦ rounds z.succ) (fun z ↦ hcap z.succ)
        ψ' hc' hle_end S (fun j ↦ hS j.succ) (fun j ↦ hScard j.succ)
    calc
      ∑ z : Fin (b + 1), ∑ e ∈ S ∩ part z, condMarginal f p e ψ_final
          = ∑ e ∈ S ∩ part 0, condMarginal f p e ψ_final +
              ∑ j : Fin b, ∑ e ∈ S ∩ part j.succ, condMarginal f p e ψ_final :=
            Fin.sum_univ_succ _
      _ ≤ α * blockStepGain f p (part 0) (rounds 0) ψ φ +
            α * blockGreedyGain f p (fun z ↦ part z.succ) (fun z ↦ rounds z.succ) ψ' φ :=
          add_le_add h0_bound h1_bound
      _ = α * blockGreedyGain f p part rounds ψ φ := by rw [← mul_add]; rfl

/-- **Blockwise Adaptive Charging Bound (Golovin–Krause Lemma 5.3 / Partition Matroid Meta-Round
Charging)**: for an adaptive submodular and adaptive monotone `(f, p)` and a partition-matroid
capacity constraint `cap` with `cap z ≤ α * rounds z` (`0 ≤ α`), the regret of `blockGreedyDet`
relative to any feasible policy `π_star` is at most `α` times the gain of `blockGreedyDet` over
`emptyExpected f p`. -/
theorem expectedUtility_sub_le_mul_blockGreedyDet [Fintype E] [Fintype O] [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    (hmono : IsAdaptiveMonotone f p) {b : ℕ} {part : Fin b → Finset E}
    (hdisj : Pairwise (Disjoint on part)) (cap rounds : Fin b → ℕ) {α : ℝ} (hα : 0 ≤ α)
    (hcap : ∀ z : Fin b, (cap z : ℝ) ≤ α * (rounds z : ℝ))
    {π_star : AdaptivePolicy E O}
    (hfeas : π_star.IsFeasiblePolicy
      {S : Finset E | S ⊆ Finset.univ.biUnion part ∧ ∀ z : Fin b, (S ∩ part z).card ≤ cap z} p) :
    π_star.expectedUtility f p -
        (AdaptivePolicy.ofDet (blockGreedyDet f p part rounds)).expectedUtility f p ≤
      α * ((AdaptivePolicy.ofDet (blockGreedyDet f p part rounds)).expectedUtility f p -
        emptyExpected f p) := by
  let dg := blockGreedyDet f p part rounds
  have hsum_star : ∑ d_star : DetPolicy E O, (π_star.law d_star).toReal = 1 :=
    PMF.sum_toReal_eq_one π_star.law
  refine (expectedUtility_sub_le_sum_condMarginal hf hmono π_star dg).trans ?_
  rw [expectedUtility_blockGreedyDet_sub_emptyExpected f p part rounds]
  have hd_le : ∀ d_star : DetPolicy E O,
      (π_star.law d_star).toReal * ∑ φ : E → O, (p φ).toReal *
          ∑ e ∈ d_star.selectedSet φ \ dg.selectedSet φ, condMarginal f p e (dg.finalObs φ) ≤
        (π_star.law d_star).toReal *
          (α * ∑ φ : E → O, (p φ).toReal * blockGreedyGain f p part rounds ⊥ φ) := by
    intro d_star
    by_cases hd : d_star ∈ π_star.law.support
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun φ _ ↦ ?_
      by_cases hφ : φ ∈ p.support
      · rw [← mul_assoc, mul_comm α (p φ).toReal, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        let ψ_final := dg.finalObs φ
        have hψ_pos : 0 < probConsistent p ψ_final :=
          probConsistent_pos_iff.mpr ⟨φ, hφ, dg.finalObs_consistentWith_self φ⟩
        have hle_end : blockGreedyEnd f p part rounds ⊥ φ ≤ ψ_final := by
          refine PartialRealization.le_of_dom_subset_of_consistentWith ?_
            (blockGreedyEnd_mono_consistentWith f p part rounds
              (PartialRealization.bot_consistentWith φ)).2
            (dg.finalObs_consistentWith_self φ)
          dsimp only [ψ_final, dg]
          rw [DetPolicy.dom_finalObs, DetPolicy.selectedSet_def, blockGreedyDet_def,
            ← blockGreedyEnd_dom_eq]
          simp
        obtain ⟨hsub_star, hcard_star⟩ := hfeas d_star hd φ hφ
        let S := d_star.selectedSet φ \ dg.selectedSet φ
        have hSsub : S ⊆ Finset.univ.biUnion part :=
          Finset.sdiff_subset.trans hsub_star
        have hSblock : ∀ z : Fin b, S ∩ part z ⊆ part z \ ψ_final.dom := fun z e he ↦ by
          rw [Finset.mem_inter] at he
          rw [Finset.mem_sdiff, dg.dom_finalObs φ]
          exact ⟨he.2, (Finset.mem_sdiff.mp he.1).2⟩
        rw [sum_eq_sum_inter_of_subset_biUnion hdisj hSsub]
        exact sum_sdiff_blocks_le_mul_blockGreedyGain hf hmono hφ hψ_pos hα part
          cap rounds hcap ⊥ (PartialRealization.bot_consistentWith φ) hle_end S hSblock fun z ↦
            (Finset.card_le_card (Finset.inter_subset_inter Finset.sdiff_subset
              Finset.Subset.rfl)).trans (hcard_star z)
      · have hz : p φ = 0 := by rwa [PMF.mem_support_iff, not_not] at hφ
        simp [hz]
    · have hz : π_star.law d_star = 0 := by rwa [PMF.mem_support_iff, not_not] at hd
      simp [hz]
  calc
    ∑ d_star : DetPolicy E O, (π_star.law d_star).toReal * ∑ φ : E → O, (p φ).toReal *
        ∑ e ∈ d_star.selectedSet φ \ dg.selectedSet φ, condMarginal f p e (dg.finalObs φ)
        ≤ ∑ d_star : DetPolicy E O, (π_star.law d_star).toReal *
            (α * ∑ φ : E → O, (p φ).toReal * blockGreedyGain f p part rounds ⊥ φ) :=
      Finset.sum_le_sum fun d_star _ ↦ hd_le d_star
    _ = (∑ d_star : DetPolicy E O, (π_star.law d_star).toReal) *
          (α * ∑ φ : E → O, (p φ).toReal * blockGreedyGain f p part rounds ⊥ φ) :=
      (Finset.sum_mul _ _ _).symm
    _ = α * ∑ φ : E → O, (p φ).toReal * blockGreedyGain f p part rounds ⊥ φ := by
      rw [hsum_star, one_mul]

/-- Multiplicative `(1 + α)` approximation bound for `blockGreedyDet` when
`0 ≤ emptyExpected f p`. -/
theorem expectedUtility_le_one_add_mul_blockGreedyDet [Fintype E] [Fintype O] [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    (hmono : IsAdaptiveMonotone f p) (hf0 : 0 ≤ emptyExpected f p) {b : ℕ}
    {part : Fin b → Finset E} (hdisj : Pairwise (Disjoint on part)) (cap rounds : Fin b → ℕ)
    {α : ℝ} (hα : 0 ≤ α) (hcap : ∀ z : Fin b, (cap z : ℝ) ≤ α * (rounds z : ℝ))
    {π_star : AdaptivePolicy E O}
    (hfeas : π_star.IsFeasiblePolicy
      {S : Finset E | S ⊆ Finset.univ.biUnion part ∧ ∀ z : Fin b, (S ∩ part z).card ≤ cap z} p) :
    π_star.expectedUtility f p ≤
      (1 + α) * (AdaptivePolicy.ofDet (blockGreedyDet f p part rounds)).expectedUtility f p := by
  have hdiff := expectedUtility_sub_le_mul_blockGreedyDet hf hmono hdisj cap rounds hα hcap hfeas
  nlinarith

end BlockGreedy

/-! ### Non-degenerate `Fin 2` benchmark for `cardGreedyDet` and `blockGreedyDet` -/

section Benchmark

private def benchBoolPairToFinTwo (q : Bool × Bool) : Fin 2 → Bool :=
  fun i ↦ if i = 0 then q.1 else q.2

private def benchBoolPairEquiv : (Bool × Bool) ≃ (Fin 2 → Bool) where
  toFun := benchBoolPairToFinTwo
  invFun φ := (φ 0, φ 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv φ := by funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private lemma bench_sum_finTwo_bool {M : Type*} [AddCommMonoid M] (g : (Fin 2 → Bool) → M) :
    ∑ φ : Fin 2 → Bool, g φ =
      g (benchBoolPairToFinTwo (false, false)) + g (benchBoolPairToFinTwo (false, true)) +
      g (benchBoolPairToFinTwo (true, false)) + g (benchBoolPairToFinTwo (true, true)) := by
  rw [← benchBoolPairEquiv.sum_comp]
  simp only [benchBoolPairEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool]
  ac_rfl

private noncomputable def benchUniformPMF : PMF (Fin 2 → Bool) :=
  PMF.ofFintype (fun _ ↦ ((4⁻¹ : ℝ≥0) : ℝ≥0∞)) (by
    rw [bench_sum_finTwo_bool]; norm_cast; norm_num)

private def benchMaxUtility (S : Finset (Fin 2)) (φ : Fin 2 → Bool) : ℝ :=
  if (0 : Fin 2) ∈ S ∧ φ 0 = true then 2
  else if (1 : Fin 2) ∈ S ∧ φ 1 = true then 1
  else 0

private lemma bench_finTwo_eq_zero_or_one (e : Fin 2) : e = 0 ∨ e = 1 := by
  match e with | ⟨0, _⟩ => exact Or.inl rfl | ⟨1, _⟩ => exact Or.inr rfl

private lemma bench_monotone (φ : Fin 2 → Bool) : Monotone (fun S ↦ benchMaxUtility S φ) := by
  intro A B hAB; dsimp only [benchMaxUtility]
  by_cases hA0 : (0 : Fin 2) ∈ A ∧ φ 0 = true
  · have hB0 : (0 : Fin 2) ∈ B ∧ φ 0 = true := ⟨hAB hA0.1, hA0.2⟩
    simp [hA0, hB0]
  · by_cases hA1 : (1 : Fin 2) ∈ A ∧ φ 1 = true
    · have hB1 : (1 : Fin 2) ∈ B ∧ φ 1 = true := ⟨hAB hA1.1, hA1.2⟩
      simp only [hA0, hA1, hB1, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [hA0, hA1, ↓reduceIte]
      split_ifs <;> norm_num

private lemma bench_condMarginal_bot (e : Fin 2) :
    condMarginal benchMaxUtility benchUniformPMF e ⊥ = if e = 0 then 1 else 1 / 2 := by
  rcases bench_finTwo_eq_zero_or_one e with rfl | rfl <;> {
    rw [condMarginal_bot, singletonExpected_def, emptyExpected_def, bench_sum_finTwo_bool,
      bench_sum_finTwo_bool]
    simp only [benchUniformPMF, PMF.ofFintype_apply, ENNReal.coe_toReal, NNReal.coe_inv,
      NNReal.coe_ofNat, benchMaxUtility, benchBoolPairToFinTwo, Finset.mem_singleton,
      Finset.notMem_empty]
    norm_num }

private lemma bench_isAdaptiveSubmodular :
    IsAdaptiveSubmodular benchMaxUtility benchUniformPMF := by
  intro ψ ψ' hle _ e he
  have hsub' : ψ'.dom ⊆ {if e = 0 then 1 else 0} := fun x hx ↦ by
    match x, e with
    | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (he hx)
    | ⟨0, _⟩, ⟨1, _⟩ => exact Finset.mem_singleton.mpr rfl
    | ⟨1, _⟩, ⟨0, _⟩ => exact Finset.mem_singleton.mpr rfl
    | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (he hx)
  have hbot : ∀ (a : Fin 2) {η : PartialRealization (Fin 2) Bool}, η.dom ⊆ {a} →
      η = ⊥ ∨ ∃ o : Bool, η = PartialRealization.ofRestrict {a} (fun _ ↦ o) := fun a η ha ↦ by
    by_cases hm : a ∈ η.dom
    · refine Or.inr ⟨η.val ⟨a, hm⟩, PartialRealization.eq_of_dom_eq
        (Finset.Subset.antisymm ha (Finset.singleton_subset_iff.mpr hm)) fun x ↦ ?_⟩
      have hx : x = ⟨a, hm⟩ := Subtype.ext (Finset.mem_singleton.mp (ha x.property))
      rw [hx, PartialRealization.val_ofRestrict]
    · exact Or.inl (PartialRealization.eq_of_le_of_dom_subset bot_le fun x hx ↦
        False.elim (hm (Finset.mem_singleton.mp (ha hx) ▸ hx))).symm
  rcases hbot _ hsub' with rfl | ⟨o', rfl⟩
  · rw [le_bot_iff.mp hle]
  · rcases hbot _ ((PartialRealization.dom_mono hle).trans hsub') with rfl | ⟨o, rfl⟩
    · rw [bench_condMarginal_bot e]
      rcases bench_finTwo_eq_zero_or_one e with rfl | rfl <;> cases o' <;> {
        rw [condMarginal_def, probConsistent_def, bench_sum_finTwo_bool, bench_sum_finTwo_bool]
        simp only [PartialRealization.ofRestrict_consistentWith_iff, Finset.mem_singleton,
          forall_eq, PartialRealization.dom_ofRestrict, benchUniformPMF, PMF.ofFintype_apply,
          ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_ofNat, benchMaxUtility,
          benchBoolPairToFinTwo, Finset.mem_insert, Finset.mem_singleton]
        norm_num }
    · rw [PartialRealization.eq_of_le_of_dom_subset hle Finset.Subset.rfl]

/-- Non-degenerate benchmark on `Fin 2` with `Bool` outcomes under the uniform prior:
demonstrates a strictly submodular (non-modular) adaptive monotone, adaptive submodular objective
where `cardGreedyDet` selects `{0}` with utility `1` and `blockGreedyDet` achieves utility
`5 / 4`, verifying `one_sub_inv_exp_mul_le_cardGreedyDet` and
`expectedUtility_le_one_add_mul_blockGreedyDet`. -/
theorem finTwo_cardinality_block_benchmark :
    ∃ (f : Finset (Fin 2) → (Fin 2 → Bool) → ℝ) (p : PMF (Fin 2 → Bool)),
      IsAdaptiveSubmodular f p ∧ IsAdaptiveMonotone f p ∧ 0 ≤ emptyExpected f p ∧
      (∃ φ A B, f (A ⊔ B) φ + f (A ⊓ B) φ < f A φ + f B φ) ∧
      (AdaptivePolicy.ofDet (cardGreedyDet f p 1)).expectedUtility f p = 1 ∧
      (∀ π_star : AdaptivePolicy (Fin 2) Bool,
        π_star.IsFeasiblePolicy {S : Finset (Fin 2) | S.card ≤ 1} p →
        (1 - (Real.exp 1)⁻¹) * π_star.expectedUtility f p ≤
          (AdaptivePolicy.ofDet (cardGreedyDet f p 1)).expectedUtility f p) ∧
      (let part : Fin 2 → Finset (Fin 2) := fun i ↦ {i}
       let rounds : Fin 2 → ℕ := fun _ ↦ 1
       Pairwise (Disjoint on part) ∧
       (AdaptivePolicy.ofDet (blockGreedyDet f p part rounds)).expectedUtility f p = 5 / 4 ∧
       ∀ π_star : AdaptivePolicy (Fin 2) Bool,
         π_star.IsFeasiblePolicy
           {S : Finset (Fin 2) | S ⊆ Finset.univ.biUnion part ∧ ∀ z, (S ∩ part z).card ≤ 1} p →
         π_star.expectedUtility f p ≤
           2 * (AdaptivePolicy.ofDet (blockGreedyDet f p part rounds)).expectedUtility f p) := by
  have hadapt := bench_isAdaptiveSubmodular
  have hmono := isAdaptiveMonotone_of_forall_monotone benchUniformPMF bench_monotone
  have hf0 := emptyExpected_nonneg (f := benchMaxUtility) benchUniformPMF
    (fun φ ↦ by simp [benchMaxUtility])
  refine ⟨benchMaxUtility, benchUniformPMF, hadapt, hmono, hf0, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ true, {0}, {1}, ?_⟩
    have hu : ({0} ⊔ {1} : Finset (Fin 2)) = {0, 1} := by decide
    have hi : ({0} ⊓ {1} : Finset (Fin 2)) = ∅ := by decide
    rw [hu, hi]; simp [benchMaxUtility]
  · have hne : (Finset.univ \ (⊥ : PartialRealization (Fin 2) Bool).dom).Nonempty := by decide
    let e := argmaxScore (fun x ↦ condMarginal benchMaxUtility benchUniformPMF x ⊥)
      (Finset.univ \ (⊥ : PartialRealization (Fin 2) Bool).dom) hne
    have he0 : e = 0 := by
      by_contra hne0
      rcases bench_finTwo_eq_zero_or_one e with he0' | he1
      · exact absurd he0' hne0
      · have hsc := score_le_argmaxScore
          (fun x ↦ condMarginal benchMaxUtility benchUniformPMF x ⊥)
          (Finset.univ \ (⊥ : PartialRealization (Fin 2) Bool).dom) hne
          (show (0 : Fin 2) ∈ _ by decide)
        change condMarginal benchMaxUtility benchUniformPMF 0 ⊥ ≤
          condMarginal benchMaxUtility benchUniformPMF e ⊥ at hsc
        rw [he1, bench_condMarginal_bot 0, bench_condMarginal_bot 1] at hsc; norm_num at hsc
    have hsel : ∀ φ, (cardGreedyDet benchMaxUtility benchUniformPMF 1).selectedSet φ = {0} :=
      fun φ ↦ by
        rw [DetPolicy.selectedSet_def, cardGreedyDet_def]
        change (cardGreedyTree benchMaxUtility benchUniformPMF 1 ⊥).selectedSet φ = {0}
        rw [cardGreedyTree_succ]; simp only [hne, ↓reduceDIte]
        rw [show argmaxScore _ _ hne = e from rfl, he0, DetTree.selectedSet_pick,
          cardGreedyTree_zero, DetTree.selectedSet_done, Finset.insert_empty]
    rw [AdaptivePolicy.expectedUtility_ofDet]; simp_rw [hsel]; rw [bench_sum_finTwo_bool]
    simp only [benchUniformPMF, PMF.ofFintype_apply, ENNReal.coe_toReal, NNReal.coe_inv,
      NNReal.coe_ofNat, benchMaxUtility, benchBoolPairToFinTwo, Finset.mem_singleton]
    norm_num
  · exact fun _ hfeas ↦
      one_sub_inv_exp_mul_le_cardGreedyDet hadapt hmono hf0 (k := 1) le_rfl hfeas
  · intro part rounds
    have hdisj : Pairwise (Disjoint on part) := fun i j hij ↦ by simp [part, hij]
    have hpart0 : part 0 = {0} := rfl
    have hpart1 : part 1 = {1} := rfl
    have hsel : ∀ φ, (blockGreedyDet benchMaxUtility benchUniformPMF part rounds).selectedSet φ =
        {0, 1} := fun φ ↦ by
      have h0 : (part 0 \ (⊥ : PartialRealization (Fin 2) Bool).dom).Nonempty := by decide
      have he0 : argmaxScore (fun x ↦ condMarginal benchMaxUtility benchUniformPMF x ⊥)
          (part 0 \ (⊥ : PartialRealization (Fin 2) Bool).dom) h0 = 0 :=
        Finset.mem_singleton.mp (hpart0 ▸ (Finset.mem_sdiff.mp (argmaxScore_mem _ _ h0)).1)
      have h1 : (part 1 \
          ((⊥ : PartialRealization (Fin 2) Bool).extend 0 (φ 0)).dom).Nonempty := by
        rw [hpart1, PartialRealization.dom_extend, PartialRealization.dom_bot,
          Finset.insert_empty]; decide
      have he1 : argmaxScore (fun x ↦ condMarginal benchMaxUtility benchUniformPMF x
          ((⊥ : PartialRealization (Fin 2) Bool).extend 0 (φ 0)))
          (part 1 \ ((⊥ : PartialRealization (Fin 2) Bool).extend 0 (φ 0)).dom) h1 = 1 :=
        Finset.mem_singleton.mp (hpart1 ▸ (Finset.mem_sdiff.mp (argmaxScore_mem _ _ h1)).1)
      rw [DetPolicy.selectedSet_def, blockGreedyDet_def]
      change (blockGreedyTree benchMaxUtility benchUniformPMF part rounds ⊥).selectedSet φ =
        {0, 1}
      rw [blockGreedyTree.eq_2, show rounds 0 = 1 from rfl, blockStepTree_succ]
      simp only [h0, ↓reduceDIte, he0, DetTree.selectedSet_pick, blockStepTree_zero]
      rw [blockGreedyTree.eq_2, show Fin.succ (0 : Fin 1) = (1 : Fin 2) from rfl,
        show rounds 1 = 1 from rfl, blockStepTree_succ]
      simp only [h1, ↓reduceDIte, he1, DetTree.selectedSet_pick, blockStepTree_zero]
      rw [blockGreedyTree.eq_1, DetTree.selectedSet_done, Finset.insert_empty]
    refine ⟨hdisj, ?_, ?_⟩
    · rw [AdaptivePolicy.expectedUtility_ofDet]; simp_rw [hsel]; rw [bench_sum_finTwo_bool]
      simp only [benchUniformPMF, PMF.ofFintype_apply, ENNReal.coe_toReal, NNReal.coe_inv,
        NNReal.coe_ofNat, benchMaxUtility, benchBoolPairToFinTwo, Finset.mem_insert,
        Finset.mem_singleton]
      norm_num
    · intro π_star hfeas
      have hbound := expectedUtility_le_one_add_mul_blockGreedyDet hadapt hmono hf0
        hdisj (fun _ ↦ 1) rounds (α := 1) zero_le_one (fun z ↦ by simp [rounds]) hfeas
      linarith

end Benchmark

end AdaptiveSubmodular
