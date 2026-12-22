module

public import PaperLib.Optimization.AdaptiveSubmodular.Policy

/-!
# Adaptive Submodular Telescoping and Disjoint-Range Submodular Differences

This module establishes the conditional telescoping inequalities and three-policy disjoint-range
submodular difference inequality for adaptive submodular objectives over finite ground sets:

* **Conditional adaptive submodular telescoping**: unfiltered deterministic policy telescoping
  `IsAdaptiveSubmodular.sum_consistentWith_det_sub_le`, positive-marginal filtered deterministic
  telescoping `IsAdaptiveSubmodular.sum_consistentWith_concat_sub_le` (applicable without adaptive
  monotonicity), randomized policy conditional telescoping in both unconditional division-free form
  `IsAdaptiveSubmodular.sum_consistentWith_policy_sub_le` and normalized conditional-expectation
  form `IsAdaptiveSubmodular.condExpected_concat_sub_le`, and the adaptive-monotone `policyRange`
  bound `IsAdaptiveSubmodular.condExpected_concat_sub_le_policyRange`.
* **Three-policy disjoint-range submodular difference inequality**:
  `IsAdaptiveSubmodular.expectedUtility_concat_three_sub_le`, bounding the marginal utility of
  appending `πc` after `πa.concat πb` by that of appending `πc` directly after `πa` whenever
  `Disjoint (πb.policyRange p) (πc.policyRange p)`.

## Main declarations

* `AdaptiveSubmodular.IsAdaptiveSubmodular.sum_consistentWith_det_sub_le`,
  `AdaptiveSubmodular.IsAdaptiveSubmodular.sum_consistentWith_concat_sub_le`,
  `AdaptiveSubmodular.IsAdaptiveSubmodular.sum_consistentWith_policy_sub_le`,
  `AdaptiveSubmodular.IsAdaptiveSubmodular.condExpected_concat_sub_le`,
  `AdaptiveSubmodular.IsAdaptiveSubmodular.condExpected_concat_sub_le_policyRange`.
* `AdaptiveSubmodular.IsAdaptiveSubmodular.expectedUtility_concat_three_sub_le`.

## References

* Shaojie Tang, *Beyond Pointwise Submodularity: Non-Monotone Adaptive Submodular Maximization
  subject to Knapsack and $k$-System Constraints*, arXiv:2104.04853 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators NNReal ENNReal

namespace AdaptiveSubmodular

/-! ### Conditional adaptive submodular telescoping -/

section Telescoping
variable {E O : Type*}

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

private lemma sum_consistentWith_tree_unfiltered_sub_le [Fintype E] [Fintype O] [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    (ψ' : PartialRealization E O) :
    ∀ (t : DetTree E O) {ψ : PartialRealization E O}, ψ' ≤ ψ →
      (∑ φ : E → O, if ψ.ConsistentWith φ then
        (p φ).toReal * (f (ψ.dom ∪ t.selectedSet φ) φ - f ψ.dom φ) else 0) ≤
      ∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal *
        (∑ x ∈ t.selectedSet φ \ ψ.dom, condMarginal f p x ψ') else 0
  | .done, ψ, _ => by simp
  | .pick e next, ψ, hle => by
      by_cases he : e ∈ ψ.dom
      · let o₀ : O := ψ.val ⟨e, he⟩
        have hLHS : (∑ φ : E → O, if ψ.ConsistentWith φ then
            (p φ).toReal * (f (ψ.dom ∪ (DetTree.pick e next).selectedSet φ) φ - f ψ.dom φ)
            else 0) = ∑ φ : E → O, if ψ.ConsistentWith φ then
              (p φ).toReal * (f (ψ.dom ∪ (next o₀).selectedSet φ) φ - f ψ.dom φ) else 0 :=
          Finset.sum_congr rfl fun φ _ ↦ by
            by_cases hc : ψ.ConsistentWith φ
            · have hunion : ψ.dom ∪ (DetTree.pick e next).selectedSet φ =
                  ψ.dom ∪ (next o₀).selectedSet φ := by
                rw [DetTree.selectedSet_pick, (hc ⟨e, he⟩).symm, Finset.union_insert,
                  Finset.insert_eq_of_mem (Finset.mem_union_left _ he)]
              simp only [hc, ↓reduceIte, hunion]
            · simp only [hc, ↓reduceIte]
        have hRHS : (∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal *
            (∑ x ∈ (DetTree.pick e next).selectedSet φ \ ψ.dom,
              condMarginal f p x ψ') else 0) =
            ∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal *
              (∑ x ∈ (next o₀).selectedSet φ \ ψ.dom, condMarginal f p x ψ') else 0 :=
          Finset.sum_congr rfl fun φ _ ↦ by
            by_cases hc : ψ.ConsistentWith φ
            · have hsdiff : (DetTree.pick e next).selectedSet φ \ ψ.dom =
                  (next o₀).selectedSet φ \ ψ.dom := by
                rw [DetTree.selectedSet_pick, (hc ⟨e, he⟩).symm, Finset.insert_sdiff_of_mem _ he]
              simp only [hc, ↓reduceIte, hsdiff]
            · simp only [hc, ↓reduceIte]
        rw [hLHS, hRHS]
        exact sum_consistentWith_tree_unfiltered_sub_le hf ψ' (next o₀) hle
      · have hsplitLHS : (∑ φ : E → O, if ψ.ConsistentWith φ then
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
        have hhead : (∑ φ : E → O, if ψ.ConsistentWith φ then
            (p φ).toReal * (f (insert e ψ.dom) φ - f ψ.dom φ) else 0) ≤
            ∑ φ : E → O, if ψ.ConsistentWith φ then
              (p φ).toReal * condMarginal f p e ψ' else 0 := by
          rw [← probConsistent_mul_condMarginal]
          have hrhs_eq : (∑ φ : E → O, if ψ.ConsistentWith φ then
              (p φ).toReal * condMarginal f p e ψ' else 0) =
              probConsistent p ψ * condMarginal f p e ψ' := by
            rw [probConsistent_def, Finset.sum_mul]
            exact Finset.sum_congr rfl fun φ _ ↦ by split_ifs <;> ring
          rw [hrhs_eq]
          rcases (probConsistent_nonneg p ψ).eq_or_lt with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hf.condMarginal_le hle hpos he) (le_of_lt hpos)
        have htail : (∑ φ : E → O, if ψ.ConsistentWith φ then
            (p φ).toReal * (f ((ψ.extend e (φ e)).dom ∪ (next (φ e)).selectedSet φ) φ -
              f (ψ.extend e (φ e)).dom φ) else 0) ≤
            ∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal *
              (∑ x ∈ (next (φ e)).selectedSet φ \ (ψ.extend e (φ e)).dom,
                condMarginal f p x ψ') else 0 := by
          rw [sum_extend_partition he (fun o φ ↦
              (p φ).toReal * (f ((ψ.extend e o).dom ∪ (next o).selectedSet φ) φ -
                f (ψ.extend e o).dom φ)),
            sum_extend_partition he (fun o φ ↦
              (p φ).toReal * (∑ x ∈ (next o).selectedSet φ \ (ψ.extend e o).dom,
                condMarginal f p x ψ'))]
          exact Finset.sum_le_sum fun o _ ↦ sum_consistentWith_tree_unfiltered_sub_le hf ψ' (next o)
            (hle.trans (PartialRealization.le_extend_of_notMem he o))
        rw [hsplitLHS]
        refine (add_le_add hhead htail).trans_eq ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun φ _ ↦ ?_
        by_cases hc : ψ.ConsistentWith φ
        · simp only [hc, ↓reduceIte, ← mul_add, PartialRealization.dom_extend]
          congr 1
          have hset : (DetTree.pick e next).selectedSet φ \ ψ.dom =
              insert e ((next (φ e)).selectedSet φ \ insert e ψ.dom) := by
            ext x
            simp only [DetTree.selectedSet_pick, Finset.mem_sdiff, Finset.mem_insert]
            rcases eq_or_ne x e with rfl | hxe
            · simp [he]
            · simp [hxe]
          have hnotMem : e ∉ (next (φ e)).selectedSet φ \ insert e ψ.dom :=
            Finset.notMem_sdiff_of_mem_right (Finset.mem_insert_self e ψ.dom)
          rw [hset, Finset.sum_insert hnotMem]
        · simp only [hc, ↓reduceIte, add_zero]

/-- **Unfiltered Deterministic Adaptive Submodular Telescoping**: for any adaptive submodular
objective `(f, p)`, partial realization `ψ'`, and deterministic policy `d`, the prior-weighted
expected gain of running `d` after observing `ψ'` is bounded above by the prior-weighted sum of
conditional marginals `condMarginal f p e ψ'` over newly selected items
`e ∈ d.selectedSet φ \ ψ'.dom`. -/
theorem IsAdaptiveSubmodular.sum_consistentWith_det_sub_le [Fintype E] [Fintype O]
    [DecidableEq E] {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf : IsAdaptiveSubmodular f p) (ψ' : PartialRealization E O) (d : DetPolicy E O) :
    (∑ φ : E → O,
      if ψ'.ConsistentWith φ then (p φ).toReal * (f (ψ'.dom ∪ d.selectedSet φ) φ - f ψ'.dom φ)
      else 0) ≤
    ∑ φ : E → O,
      if ψ'.ConsistentWith φ then (p φ).toReal *
        (∑ e ∈ d.selectedSet φ \ ψ'.dom, condMarginal f p e ψ')
      else 0 :=
  sum_consistentWith_tree_unfiltered_sub_le hf ψ' d.tree le_rfl

/-- **Positive-Marginal Deterministic Adaptive Submodular Telescoping**: for any adaptive
submodular objective `(f, p)` (not necessarily monotone), partial realization `ψ'`, and
deterministic policy `d`, the prior-weighted gain of running `d` after observing `ψ'` is bounded
above by the prior-weighted sum of positive conditional marginals `condMarginal f p e ψ'` over
newly selected items `e ∈ d.selectedSet φ \ ψ'.dom`. -/
theorem IsAdaptiveSubmodular.sum_consistentWith_concat_sub_le [Fintype E] [Fintype O]
    [DecidableEq E] {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf : IsAdaptiveSubmodular f p) (ψ' : PartialRealization E O) (d : DetPolicy E O) :
    (∑ φ : E → O,
      if ψ'.ConsistentWith φ then (p φ).toReal * (f (ψ'.dom ∪ d.selectedSet φ) φ - f ψ'.dom φ)
      else 0) ≤
    ∑ φ : E → O,
      if ψ'.ConsistentWith φ then (p φ).toReal *
        (∑ e ∈ (d.selectedSet φ \ ψ'.dom).filter (fun e ↦ 0 < condMarginal f p e ψ'),
          condMarginal f p e ψ')
      else 0 := by
  classical
  refine (hf.sum_consistentWith_det_sub_le ψ' d).trans (Finset.sum_le_sum fun φ _ ↦ ?_)
  split_ifs
  · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    let S := d.selectedSet φ \ ψ'.dom
    rw [← Finset.sum_filter_add_sum_filter_not S (fun e ↦ 0 < condMarginal f p e ψ')]
    have hnonpos :
        ∑ e ∈ S.filter (fun e ↦ ¬ 0 < condMarginal f p e ψ'), condMarginal f p e ψ' ≤ 0 :=
      Finset.sum_nonpos fun e he ↦ not_lt.mp (Finset.mem_filter.mp he).2
    linarith
  · exact le_rfl

/-- **Division-Free Randomized Adaptive Submodular Telescoping**: for any adaptive submodular
objective `(f, p)`, partial realization `ψ`, and randomized adaptive policy `π`, the
`π`-and-`p`-weighted gain of running `π` on realizations consistent with `ψ` is bounded above by
the corresponding weighted sum of conditional marginals `condMarginal f p e ψ` over newly selected
items `e ∈ d.selectedSet φ \ ψ.dom`. -/
theorem IsAdaptiveSubmodular.sum_consistentWith_policy_sub_le [Fintype E] [Fintype O]
    [DecidableEq E] {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf : IsAdaptiveSubmodular f p) (ψ : PartialRealization E O) (π : AdaptivePolicy E O) :
    (∑ d : DetPolicy E O, (π.law d).toReal * ∑ φ : E → O,
      if ψ.ConsistentWith φ then (p φ).toReal * (f (ψ.dom ∪ d.selectedSet φ) φ - f ψ.dom φ)
      else 0) ≤
    ∑ d : DetPolicy E O, (π.law d).toReal * ∑ φ : E → O,
      if ψ.ConsistentWith φ then (p φ).toReal *
        (∑ e ∈ d.selectedSet φ \ ψ.dom, condMarginal f p e ψ)
      else 0 :=
  Finset.sum_le_sum fun d _ ↦
    mul_le_mul_of_nonneg_left (hf.sum_consistentWith_det_sub_le ψ d) ENNReal.toReal_nonneg

/-- **Conditional Expectation Adaptive Submodular Telescoping**: for any adaptive submodular
objective `(f, p)`, partial realization `ψ` with `0 < probConsistent p ψ`, and randomized adaptive
policy `π`, the conditional expected utility increment of running `π` given `ψ` is bounded above by
the conditional expectation of `∑ e ∈ d.selectedSet φ \ ψ.dom, condMarginal f p e ψ` given `ψ`. -/
theorem IsAdaptiveSubmodular.condExpected_concat_sub_le [Fintype E] [Fintype O]
    [DecidableEq E] {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf : IsAdaptiveSubmodular f p) {ψ : PartialRealization E O}
    (hψ : 0 < probConsistent p ψ) (π : AdaptivePolicy E O) :
    (∑ d : DetPolicy E O, (π.law d).toReal * ∑ φ : E → O,
      if ψ.ConsistentWith φ then (p φ).toReal * (f (ψ.dom ∪ d.selectedSet φ) φ - f ψ.dom φ)
      else 0) / probConsistent p ψ ≤
    (∑ d : DetPolicy E O, (π.law d).toReal * ∑ φ : E → O,
      if ψ.ConsistentWith φ then (p φ).toReal *
        (∑ e ∈ d.selectedSet φ \ ψ.dom, condMarginal f p e ψ)
      else 0) / probConsistent p ψ :=
  div_le_div_of_nonneg_right (hf.sum_consistentWith_policy_sub_le ψ π) hψ.le

/-- **Monotone Adaptive Submodular Policy-Range Telescoping Bound**: for any adaptive submodular
and adaptive monotone objective `(f, p)`, partial realization `ψ` with `0 < probConsistent p ψ`,
and randomized adaptive policy `π`, the conditional expected utility increment of running `π` given
`ψ` is at most `∑ e ∈ π.policyRange p \ ψ.dom, condMarginal f p e ψ`. -/
theorem IsAdaptiveSubmodular.condExpected_concat_sub_le_policyRange [Fintype E] [Fintype O]
    [DecidableEq E] {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf : IsAdaptiveSubmodular f p) (hmono : IsAdaptiveMonotone f p)
    {ψ : PartialRealization E O} (hψ : 0 < probConsistent p ψ) (π : AdaptivePolicy E O) :
    (∑ d : DetPolicy E O, (π.law d).toReal * ∑ φ : E → O,
      if ψ.ConsistentWith φ then (p φ).toReal * (f (ψ.dom ∪ d.selectedSet φ) φ - f ψ.dom φ)
      else 0) / probConsistent p ψ ≤
    ∑ e ∈ π.policyRange p \ ψ.dom, condMarginal f p e ψ := by
  let R : ℝ := ∑ e ∈ π.policyRange p \ ψ.dom, condMarginal f p e ψ
  refine (hf.condExpected_concat_sub_le hψ π).trans ?_
  have hnum : (∑ d : DetPolicy E O, (π.law d).toReal * ∑ φ : E → O,
      if ψ.ConsistentWith φ then (p φ).toReal *
        (∑ e ∈ d.selectedSet φ \ ψ.dom, condMarginal f p e ψ)
      else 0) ≤ probConsistent p ψ * R := by
    calc
      (∑ d : DetPolicy E O, (π.law d).toReal * ∑ φ : E → O,
          if ψ.ConsistentWith φ then (p φ).toReal *
            (∑ e ∈ d.selectedSet φ \ ψ.dom, condMarginal f p e ψ)
          else 0)
        ≤ ∑ d : DetPolicy E O, (π.law d).toReal * (probConsistent p ψ * R) := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          by_cases hd : d ∈ π.law.support
          · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            rw [probConsistent_def, Finset.sum_mul]
            refine Finset.sum_le_sum fun φ _ ↦ ?_
            by_cases hc : ψ.ConsistentWith φ
            · simp only [hc, ↓reduceIte]
              by_cases hφ : φ ∈ p.support
              · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_)
                  (fun e _ _ ↦ hmono.condMarginal_nonneg hψ e)
                obtain ⟨hed, heψ⟩ := Finset.mem_sdiff.mp he
                exact Finset.mem_sdiff.mpr
                  ⟨AdaptivePolicy.mem_policyRange_iff.mpr ⟨d, hd, φ, hφ, hed⟩, heψ⟩
              · have hz : p φ = 0 := by rwa [PMF.mem_support_iff, not_not] at hφ
                simp [hz]
            · simp only [hc, ↓reduceIte, zero_mul, le_rfl]
          · have hz : π.law d = 0 := by rwa [PMF.mem_support_iff, not_not] at hd
            simp [hz]
      _ = (∑ d : DetPolicy E O, (π.law d).toReal) * (probConsistent p ψ * R) := by
          rw [← Finset.sum_mul]
      _ = probConsistent p ψ * R := by
          rw [PMF.sum_toReal_eq_one, one_mul]
  exact (div_le_div_of_nonneg_right hnum hψ.le).trans_eq (mul_div_cancel_left₀ R hψ.ne')

/-! ### Three-policy disjoint-range submodular difference inequality -/

private noncomputable def obsJoin (d : DetPolicy E O) (η : PartialRealization E O)
    (φ : E → O) : PartialRealization E O :=
  PartialRealization.joinConsistent (d.finalObs φ) η φ

private lemma obsJoin_consistentWith_iff (d : DetPolicy E O) {η : PartialRealization E O}
    {φ₁ φ₂ : E → O} (hη₁ : η.ConsistentWith φ₁) :
    (obsJoin d η φ₁).ConsistentWith φ₂ ↔ obsJoin d η φ₁ = obsJoin d η φ₂ ∧ η.ConsistentWith φ₂ := by
  constructor
  · intro hc
    have hboth := (PartialRealization.joinConsistent_consistentWith_iff
      (d.finalObs_consistentWith_self φ₁) hη₁).mp hc
    have hfin : d.finalObs φ₁ = d.finalObs φ₂ := d.finalObs_eq_iff_consistentWith.mpr hboth.1
    refine ⟨?_, hboth.2⟩
    dsimp only [obsJoin]; rw [hfin]
    exact PartialRealization.joinConsistent_congr (hfin ▸ d.finalObs_consistentWith_self φ₁) hη₁
      (d.finalObs_consistentWith_self φ₂) hboth.2
  · rintro ⟨heq, hη₂⟩
    rw [heq]
    exact (PartialRealization.joinConsistent_consistentWith_iff
      (d.finalObs_consistentWith_self φ₂) hη₂).mpr ⟨d.finalObs_consistentWith_self φ₂, hη₂⟩

private lemma sum_obsJoin_marginal_eq_condMarginal [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (d : DetPolicy E O)
    (η : PartialRealization E O) (e : E) :
    (∑ φ : E → O, if η.ConsistentWith φ then
      (p φ).toReal * (f (insert e (obsJoin d η φ).dom) φ - f (obsJoin d η φ).dom φ) else 0) =
    ∑ φ : E → O, if η.ConsistentWith φ then
      (p φ).toReal * condMarginal f p e (obsJoin d η φ) else 0 := by
  classical
  let Sη : Finset (E → O) := Finset.univ.filter (fun φ ↦ η.ConsistentWith φ)
  rw [← Finset.sum_filter, ← Finset.sum_filter,
    ← Finset.sum_fiberwise_of_maps_to (g := obsJoin d η) (t := Sη.image (obsJoin d η))
      (fun φ hφ ↦ Finset.mem_image_of_mem _ hφ),
    ← Finset.sum_fiberwise_of_maps_to (g := obsJoin d η) (t := Sη.image (obsJoin d η))
      (fun φ hφ ↦ Finset.mem_image_of_mem _ hφ)]
  refine Finset.sum_congr rfl fun ψ hψ ↦ ?_
  rcases Finset.mem_image.mp hψ with ⟨φ₁, hφ₁, rfl⟩
  have hη₁ : η.ConsistentWith φ₁ := (Finset.mem_filter.mp hφ₁).2
  have hfib : Sη.filter (fun φ ↦ obsJoin d η φ = obsJoin d η φ₁) =
      Finset.univ.filter (fun φ ↦ (obsJoin d η φ₁).ConsistentWith φ) := by
    ext φ
    simp only [Sη, Finset.mem_filter, Finset.mem_univ, true_and, obsJoin_consistentWith_iff d hη₁,
      @eq_comm _ (obsJoin d η φ₁)]
    exact and_comm
  have h1 : (∑ x ∈ Sη.filter (fun φ ↦ obsJoin d η φ = obsJoin d η φ₁),
      (p x).toReal * (f (insert e (obsJoin d η x).dom) x - f (obsJoin d η x).dom x)) =
      ∑ x ∈ Sη.filter (fun φ ↦ obsJoin d η φ = obsJoin d η φ₁),
        (p x).toReal * (f (insert e (obsJoin d η φ₁).dom) x - f (obsJoin d η φ₁).dom x) :=
    Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  have h2 : (∑ x ∈ Sη.filter (fun φ ↦ obsJoin d η φ = obsJoin d η φ₁),
      (p x).toReal * condMarginal f p e (obsJoin d η x)) =
      ∑ x ∈ Sη.filter (fun φ ↦ obsJoin d η φ = obsJoin d η φ₁),
        (p x).toReal * condMarginal f p e (obsJoin d η φ₁) :=
    Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [h1, h2, hfib, Finset.sum_filter, ← probConsistent_mul_condMarginal,
    ← Finset.sum_mul, Finset.sum_filter, ← probConsistent_def]

private lemma det_concat_three_tree_sub_le [Fintype E] [Fintype O] [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    (da db : DetPolicy E O) :
    ∀ (t : DetTree E O) {η : PartialRealization E O}, t.IsReduced η →
      (∀ φ ∈ p.support, η.ConsistentWith φ → Disjoint (db.selectedSet φ) (t.selectedSet φ)) →
      (∑ φ : E → O, if η.ConsistentWith φ then (p φ).toReal *
        (f ((obsJoin (da.concat db) η φ).dom ∪ t.selectedSet φ) φ -
          f (obsJoin (da.concat db) η φ).dom φ) else 0) ≤
      ∑ φ : E → O, if η.ConsistentWith φ then (p φ).toReal *
        (f ((obsJoin da η φ).dom ∪ t.selectedSet φ) φ - f (obsJoin da η φ).dom φ) else 0
  | .done, η, _, _ => by simp
  | .pick e next, η, ⟨heη, hnext⟩, hdisj => by
      let dab := da.concat db
      have hsplit : ∀ d : DetPolicy E O,
          (∑ φ : E → O, if η.ConsistentWith φ then (p φ).toReal *
            (f ((obsJoin d η φ).dom ∪ (DetTree.pick e next).selectedSet φ) φ -
              f (obsJoin d η φ).dom φ) else 0) =
          (∑ φ : E → O, if η.ConsistentWith φ then
            (p φ).toReal * (f (insert e (obsJoin d η φ).dom) φ - f (obsJoin d η φ).dom φ) else 0) +
          ∑ φ : E → O, if η.ConsistentWith φ then (p φ).toReal *
            (f ((obsJoin d (η.extend e (φ e)) φ).dom ∪ (next (φ e)).selectedSet φ) φ -
              f (obsJoin d (η.extend e (φ e)) φ).dom φ) else 0 := fun d ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun φ _ ↦ ?_
        by_cases hc : η.ConsistentWith φ
        · have hdom1 : (obsJoin d (η.extend e (φ e)) φ).dom = insert e (obsJoin d η φ).dom := by
            simp only [obsJoin, PartialRealization.dom_joinConsistent, DetPolicy.dom_finalObs,
              PartialRealization.dom_extend, Finset.union_insert]
          have hdom2 : (obsJoin d η φ).dom ∪ (DetTree.pick e next).selectedSet φ =
              (obsJoin d (η.extend e (φ e)) φ).dom ∪ (next (φ e)).selectedSet φ := by
            rw [DetTree.selectedSet_pick, hdom1, Finset.union_insert, Finset.insert_union]
          simp only [hc, ↓reduceIte, hdom2, hdom1]; ring
        · simp only [hc, ↓reduceIte, add_zero]
      rw [hsplit dab, hsplit da]
      refine add_le_add ?_ ?_
      · rw [sum_obsJoin_marginal_eq_condMarginal, sum_obsJoin_marginal_eq_condMarginal]
        refine Finset.sum_le_sum fun φ _ ↦ ?_
        by_cases hc : η.ConsistentWith φ
        · simp only [hc, ↓reduceIte]
          by_cases hsupp : φ ∈ p.support
          · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have he_not_db : e ∉ db.selectedSet φ :=
              Finset.disjoint_right.mp (hdisj φ hsupp hc) (by simp [DetTree.selectedSet_pick])
            by_cases he_da : e ∈ da.selectedSet φ
            · have hm1 : e ∈ (obsJoin dab η φ).dom := by simp [obsJoin, dab, he_da]
              have hm2 : e ∈ (obsJoin da η φ).dom := by simp [obsJoin, he_da]
              rw [condMarginal_of_mem f p hm1, condMarginal_of_mem f p hm2]
            · have he_not_dab : e ∉ (obsJoin dab η φ).dom := by
                simp [obsJoin, dab, he_da, he_not_db, heη]
              have hle_obs : obsJoin da η φ ≤ obsJoin dab η φ := by
                refine PartialRealization.ofRestrict_mono φ fun x hx ↦ ?_
                have hmem : x ∈ (obsJoin da η φ).dom := hx
                have hgoal : x ∈ (obsJoin dab η φ).dom := by
                  simp only [obsJoin, dab, PartialRealization.dom_joinConsistent,
                    DetPolicy.dom_finalObs, DetPolicy.selectedSet_concat, Finset.mem_union]
                    at hmem ⊢
                  tauto
                exact hgoal
              have hpos : 0 < probConsistent p (obsJoin dab η φ) :=
                probConsistent_pos_iff.mpr
                  ⟨φ, hsupp, PartialRealization.ofRestrict_consistentWith_self _ φ⟩
              exact hf.condMarginal_le hle_obs hpos he_not_dab
          · have hz : p φ = 0 := by rwa [PMF.mem_support_iff, not_not] at hsupp
            simp [hz]
        · simp only [hc, ↓reduceIte, le_rfl]
      · rw [sum_extend_partition heη (fun o φ ↦ (p φ).toReal *
            (f ((obsJoin dab (η.extend e o) φ).dom ∪ (next o).selectedSet φ) φ -
              f (obsJoin dab (η.extend e o) φ).dom φ)),
          sum_extend_partition heη (fun o φ ↦ (p φ).toReal *
            (f ((obsJoin da (η.extend e o) φ).dom ∪ (next o).selectedSet φ) φ -
              f (obsJoin da (η.extend e o) φ).dom φ))]
        refine Finset.sum_le_sum fun o _ ↦
          det_concat_three_tree_sub_le hf da db (next o) (hnext o) fun φ hsupp hcext ↦ ?_
        obtain ⟨hc, hφe⟩ := (PartialRealization.extend_consistentWith_iff heη).mp hcext
        exact (hdisj φ hsupp hc).mono_right fun x hx ↦ by
          rw [DetTree.selectedSet_pick, hφe]; exact Finset.mem_insert_of_mem hx

/-- **Disjoint-Range Adaptive Submodular Difference Inequality**: for any adaptive submodular
objective `(f, p)` and adaptive policies `πa, πb, πc` whose active supports `πb.policyRange p` and
`πc.policyRange p` are disjoint, adjoining `πc` after `πa.concat πb` yields at most the expected
marginal gain of adjoining `πc` directly after `πa`. -/
theorem IsAdaptiveSubmodular.expectedUtility_concat_three_sub_le [Fintype E] [Fintype O]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    {πa πb πc : AdaptivePolicy E O} (hdisj : Disjoint (πb.policyRange p) (πc.policyRange p)) :
    ((πa.concat πb).concat πc).expectedUtility f p - (πa.concat πb).expectedUtility f p ≤
      (πa.concat πc).expectedUtility f p - πa.expectedUtility f p := by
  classical
  have hdet : ∀ {da db dc : DetPolicy E O}, db ∈ πb.law.support → dc ∈ πc.law.support →
      (AdaptivePolicy.ofDet ((da.concat db).concat dc)).expectedUtility f p -
        (AdaptivePolicy.ofDet (da.concat db)).expectedUtility f p ≤
      (AdaptivePolicy.ofDet (da.concat dc)).expectedUtility f p -
        (AdaptivePolicy.ofDet da).expectedUtility f p := by
    intro da db dc hdb hdc
    have hdj : ∀ φ ∈ p.support, (⊥ : PartialRealization E O).ConsistentWith φ →
        Disjoint (db.selectedSet φ) (dc.tree.selectedSet φ) := fun φ hφ _ ↦
      hdisj.mono (fun x hx ↦ AdaptivePolicy.mem_policyRange_iff.mpr ⟨db, hdb, φ, hφ, hx⟩)
        (fun x hx ↦ AdaptivePolicy.mem_policyRange_iff.mpr ⟨dc, hdc, φ, hφ, hx⟩)
    have htree := det_concat_three_tree_sub_le hf da db dc.tree dc.reduced hdj
    simp only [PartialRealization.bot_consistentWith, ↓reduceIte, obsJoin,
      PartialRealization.dom_joinConsistent, PartialRealization.dom_bot, Finset.union_empty,
      DetPolicy.dom_finalObs, DetPolicy.selectedSet_concat, ← dc.selectedSet_def] at htree
    simp only [AdaptivePolicy.expectedUtility_ofDet, DetPolicy.selectedSet_concat,
      ← Finset.sum_sub_distrib, ← mul_sub]
    exact htree
  let gGain (dc : DetPolicy E O) : Finset E → (E → O) → ℝ :=
    fun S φ ↦ f (S ∪ dc.selectedSet φ) φ - f S φ
  have hgain_det : ∀ (d dc : DetPolicy E O),
      (AdaptivePolicy.ofDet (d.concat dc)).expectedUtility f p -
        (AdaptivePolicy.ofDet d).expectedUtility f p =
      (AdaptivePolicy.ofDet d).expectedUtility (gGain dc) p := fun d dc ↦ by
    simp only [AdaptivePolicy.expectedUtility_ofDet, DetPolicy.selectedSet_concat, gGain,
      ← Finset.sum_sub_distrib, ← mul_sub]
  have hgain_pol : ∀ π : AdaptivePolicy E O,
      (π.concat πc).expectedUtility f p - π.expectedUtility f p =
        ∑ dc : DetPolicy E O, (πc.law dc).toReal * π.expectedUtility (gGain dc) p := fun π ↦ by
    have hsumC : ∑ dc : DetPolicy E O, (πc.law dc).toReal = 1 := PMF.sum_toReal_eq_one πc.law
    have hbase : π.expectedUtility f p = ∑ d : DetPolicy E O, ∑ dc : DetPolicy E O,
        (π.law d).toReal * (πc.law dc).toReal * (AdaptivePolicy.ofDet d).expectedUtility f p := by
      rw [AdaptivePolicy.expectedUtility_eq_sum_ofDet]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← mul_one ((π.law d).toReal * (AdaptivePolicy.ofDet d).expectedUtility f p), ← hsumC,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun dc _ ↦ by ring
    rw [AdaptivePolicy.expectedUtility_concat, hbase, ← Finset.sum_sub_distrib]
    have hdiff : (∑ d : DetPolicy E O,
        ((∑ dc : DetPolicy E O, (π.law d).toReal * (πc.law dc).toReal *
            (AdaptivePolicy.ofDet (d.concat dc)).expectedUtility f p) -
          ∑ dc : DetPolicy E O, (π.law d).toReal * (πc.law dc).toReal *
            (AdaptivePolicy.ofDet d).expectedUtility f p)) =
        ∑ d : DetPolicy E O, ∑ dc : DetPolicy E O,
          (πc.law dc).toReal * ((π.law d).toReal *
            (AdaptivePolicy.ofDet d).expectedUtility (gGain dc) p) := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun dc _ ↦ ?_
      rw [← mul_sub, hgain_det d dc]; ring
    rw [hdiff, Finset.sum_comm]
    refine Finset.sum_congr rfl fun dc _ ↦ ?_
    rw [AdaptivePolicy.expectedUtility_eq_sum_ofDet, Finset.mul_sum]
  rw [hgain_pol (πa.concat πb), hgain_pol πa]
  refine Finset.sum_le_sum fun dc _ ↦ ?_
  by_cases hdc : dc ∈ πc.law.support
  · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [AdaptivePolicy.expectedUtility_concat, AdaptivePolicy.expectedUtility_eq_sum_ofDet]
    refine Finset.sum_le_sum fun da _ ↦ ?_
    have hsumB : ∑ db : DetPolicy E O, (πb.law db).toReal = 1 := PMF.sum_toReal_eq_one πb.law
    calc
      ∑ db : DetPolicy E O, (πa.law da).toReal * (πb.law db).toReal *
          (AdaptivePolicy.ofDet (da.concat db)).expectedUtility (gGain dc) p
        ≤ ∑ db : DetPolicy E O, (πa.law da).toReal * (πb.law db).toReal *
            (AdaptivePolicy.ofDet da).expectedUtility (gGain dc) p :=
          Finset.sum_le_sum fun db _ ↦ by
            by_cases hdb : db ∈ πb.law.support
            · have hle := hdet (da := da) hdb hdc
              rw [hgain_det (da.concat db) dc, hgain_det da dc] at hle
              exact mul_le_mul_of_nonneg_left hle
                (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            · have hz : πb.law db = 0 := by rwa [PMF.mem_support_iff, not_not] at hdb
              simp [hz]
      _ = (πa.law da).toReal * (AdaptivePolicy.ofDet da).expectedUtility (gGain dc) p *
            ∑ db : DetPolicy E O, (πb.law db).toReal := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun db _ ↦ by ring
      _ = (πa.law da).toReal * (AdaptivePolicy.ofDet da).expectedUtility (gGain dc) p := by
          rw [hsumB, mul_one]
  · have hz : πc.law dc = 0 := by rwa [PMF.mem_support_iff, not_not] at hdc
    simp [hz]

end Telescoping

end AdaptiveSubmodular
