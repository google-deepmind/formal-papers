module

public import PaperLib.Optimization.AdaptiveSubmodular.GreedyCore

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import PaperLib.Optimization.AdaptiveSubmodular.Telescoping

/-!
# Deferred-Coin Charging, Rejected-Item Bounds, and Dominance for Hereditary Greedy

This module develops the deferred-coin execution trace for `hereditaryGreedyDet` and
`hereditaryGreedySampled`, together with the sharp `(1 - σ)` rejected-item terminal marginal
bound, unconsidered-item prefix dominance, step-score antitonicity, and the master concatenation
inequality:

* **Deferred-coin execution and gain telescoping**: `deferredSelectedList`, `deferredRejectedSet`,
  `deferredPrefixFinset`, `deferredStepItem`, `deferredStepObs`, pathwise equivalence with
  `hereditaryGreedyDet`, and exact gain telescoping
  (`expectedUtility_hereditaryGreedySampled_sub_emptyExpected`).
* **Sharp `(1 - σ)` rejected-item bound**: `mul_rejected_le_one_sub_mul_gain` and
  `mul_rejected_le_gain`.
* **Unconsidered-item dominance, step antitonicity, and master concatenation bound**:
  `insert_notMem_of_notMem_selected_union_rejected`,
  `div_le_step_div_of_notMem_selected_union_rejected`, `antitone_step_score`, and
  `expectedUtility_concat_hereditaryGreedySampled_sub_le`.

## Main declarations

* `AdaptiveSubmodular.deferredSelectedList`, `AdaptiveSubmodular.deferredRejectedSet`,
  `AdaptiveSubmodular.deferredPrefixFinset`, `AdaptiveSubmodular.deferredStepItem`,
  `AdaptiveSubmodular.deferredStepObs`.
* `AdaptiveSubmodular.expectedUtility_hereditaryGreedyDet_sub_emptyExpected`,
  `AdaptiveSubmodular.expectedUtility_hereditaryGreedySampled_sub_emptyExpected`,
  `AdaptiveSubmodular.emptyExpected_le_expectedUtility_hereditaryGreedySampled`.
* `AdaptiveSubmodular.mul_rejected_le_one_sub_mul_gain`, `AdaptiveSubmodular.mul_rejected_le_gain`.
* `AdaptiveSubmodular.insert_notMem_of_notMem_selected_union_rejected`,
  `AdaptiveSubmodular.div_le_step_div_of_notMem_selected_union_rejected`,
  `AdaptiveSubmodular.antitone_step_score`,
  `AdaptiveSubmodular.expectedUtility_concat_hereditaryGreedySampled_sub_le`.

## References

* Shaojie Tang, *Beyond Pointwise Submodularity: Non-Monotone Adaptive Submodular Maximization
  subject to Knapsack and $k$-System Constraints*, arXiv:2104.04853 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators NNReal ENNReal

namespace AdaptiveSubmodular

/-! ### Deferred-decision execution, gain telescoping, and sharp `(1 - σ)` rejected-item bound -/

private lemma ofRestrict_dom_eq_self {α β : Type*} {ψ : PartialRealization α β} {φ : α → β}
    (hψ : ψ.ConsistentWith φ) : PartialRealization.ofRestrict ψ.dom φ = ψ :=
  PartialRealization.eq_of_le_of_dom_subset
    (PartialRealization.le_of_dom_subset_of_consistentWith Finset.Subset.rfl
      (PartialRealization.ofRestrict_consistentWith_self _ φ) hψ)
    Finset.Subset.rfl

section DeferredDecision
variable {E O : Type*} [Fintype E] [Fintype O]

/-- Fuel-bounded auxiliary selected-item trace for deferred-coin greedy execution. -/
noncomputable def deferredSelAux (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) :
    ℕ → Finset E → Finset E → PartialRealization E O → (E → O) → List E
  | 0, _, _, _, _ => []
  | n + 1, U, S, ψ, φ => by
      classical
      exact if hF : (greedyCandidates f p ℱ U ψ).Nonempty then
        let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
        if e ∈ S then e :: deferredSelAux f p ℱ w n (U.erase e) S (ψ.extend e (φ e)) φ
        else deferredSelAux f p ℱ w n (U.erase e) S ψ φ
      else []

/-- Fuel-bounded auxiliary rejected-item set for deferred-coin greedy execution. -/
noncomputable def deferredRejAux (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) :
    ℕ → Finset E → Finset E → PartialRealization E O → (E → O) → Finset E
  | 0, _, _, _, _ => ∅
  | n + 1, U, S, ψ, φ => by
      classical
      exact if hF : (greedyCandidates f p ℱ U ψ).Nonempty then
        let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
        if e ∈ S then deferredRejAux f p ℱ w n (U.erase e) S (ψ.extend e (φ e)) φ
        else insert e (deferredRejAux f p ℱ w n (U.erase e) S ψ φ)
      else ∅

private noncomputable def deferredPoolSel (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (U S : Finset E) (ψ : PartialRealization E O)
    (φ : E → O) : List E :=
  deferredSelAux f p ℱ w U.card U S ψ φ

private noncomputable def deferredPoolRej (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (U S : Finset E) (ψ : PartialRealization E O)
    (φ : E → O) : Finset E :=
  deferredRejAux f p ℱ w U.card U S ψ φ

/-- Ordered list of items selected during the deferred-decision greedy execution on `Finset.univ`
starting at `⊥` under Bernoulli realization `S` and outcome realization `φ`. -/
noncomputable def deferredSelectedList (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O) : List E :=
  deferredSelAux f p ℱ w (Fintype.card E) Finset.univ S ⊥ φ

/-- Finite set of candidate items tested and rejected (`e ∉ S`) during the deferred-decision greedy
execution on `Finset.univ` starting at `⊥`. -/
noncomputable def deferredRejectedSet (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O) : Finset E :=
  deferredRejAux f p ℱ w (Fintype.card E) Finset.univ S ⊥ φ

/-- Prefix `Finset E` of the first `t` items selected along `deferredSelectedList`. -/
noncomputable def deferredPrefixFinset (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O)
    (t : Fin ((deferredSelectedList f p ℱ w S φ).length + 1)) : Finset E := by
  classical
  exact ((deferredSelectedList f p ℱ w S φ).take t.val).toFinset

/-- The `i`-th item selected along `deferredSelectedList`. -/
noncomputable def deferredStepItem (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O)
    (i : Fin (deferredSelectedList f p ℱ w S φ).length) : E :=
  (deferredSelectedList f p ℱ w S φ).get i

/-- Partial realization observed right after the first `t` selected items along
`deferredSelectedList`. -/
noncomputable def deferredStepObs (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O)
    (t : Fin ((deferredSelectedList f p ℱ w S φ).length + 1)) : PartialRealization E O :=
  PartialRealization.ofRestrict (deferredPrefixFinset f p ℱ w S φ t) φ

section PoolHelpers
variable (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ)

private lemma deferredPoolSel_of_not_nonempty (U S : Finset E) (ψ : PartialRealization E O)
    (φ : E → O) (hF : ¬ (greedyCandidates f p ℱ U ψ).Nonempty) :
    deferredPoolSel f p ℱ w U S ψ φ = [] := by
  unfold deferredPoolSel; cases U.card <;> simp [deferredSelAux, hF]

private lemma deferredPoolSel_of_nonempty [DecidableEq E] (U S : Finset E)
    (ψ : PartialRealization E O) (φ : E → O) (hF : (greedyCandidates f p ℱ U ψ).Nonempty) :
    deferredPoolSel f p ℱ w U S ψ φ =
      let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
      if e ∈ S then e :: deferredPoolSel f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ
      else deferredPoolSel f p ℱ w (U.erase e) S ψ φ := by
  let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
  have hcard := (Finset.card_erase_add_one
    (greedyCandidates_subset f p ℱ U ψ (argmaxScore_mem _ _ hF) : e ∈ U)).symm
  unfold deferredPoolSel; conv_lhs => rw [hcard]
  simp only [deferredSelAux, hF, ↓reduceDIte]; convert rfl

private lemma deferredPoolRej_of_not_nonempty (U S : Finset E) (ψ : PartialRealization E O)
    (φ : E → O) (hF : ¬ (greedyCandidates f p ℱ U ψ).Nonempty) :
    deferredPoolRej f p ℱ w U S ψ φ = ∅ := by
  unfold deferredPoolRej; cases U.card <;> simp [deferredRejAux, hF]

private lemma deferredPoolRej_of_nonempty [DecidableEq E] (U S : Finset E)
    (ψ : PartialRealization E O) (φ : E → O) (hF : (greedyCandidates f p ℱ U ψ).Nonempty) :
    deferredPoolRej f p ℱ w U S ψ φ =
      let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
      if e ∈ S then deferredPoolRej f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ
      else insert e (deferredPoolRej f p ℱ w (U.erase e) S ψ φ) := by
  let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
  have hcard := (Finset.card_erase_add_one
    (greedyCandidates_subset f p ℱ U ψ (argmaxScore_mem _ _ hF) : e ∈ U)).symm
  unfold deferredPoolRej; conv_lhs => rw [hcard]
  simp only [deferredRejAux, hF, ↓reduceDIte]; convert rfl

private lemma deferredPool_mem_subset [DecidableEq E] (U S : Finset E)
    (ψ : PartialRealization E O) (φ : E → O) :
    (deferredPoolSel f p ℱ w U S ψ φ).toFinset ⊆ U ∧
      deferredPoolRej f p ℱ w U S ψ φ ⊆ U ∧
      (deferredPoolSel f p ℱ w U S ψ φ).Nodup ∧
      Disjoint (deferredPoolSel f p ℱ w U S ψ φ).toFinset (deferredPoolRej f p ℱ w U S ψ φ) := by
  refine greedyPool_induction f p ℱ w
    (fun U ψ ↦ (deferredPoolSel f p ℱ w U S ψ φ).toFinset ⊆ U ∧
      deferredPoolRej f p ℱ w U S ψ φ ⊆ U ∧ (deferredPoolSel f p ℱ w U S ψ φ).Nodup ∧
      Disjoint (deferredPoolSel f p ℱ w U S ψ φ).toFinset (deferredPoolRej f p ℱ w U S ψ φ))
    (fun U ψ hF ↦ by
      rw [deferredPoolSel_of_not_nonempty f p ℱ w U S ψ φ hF,
        deferredPoolRej_of_not_nonempty f p ℱ w U S ψ φ hF]
      simp)
    (fun U ψ hF heU _ _ ih ↦ ?_) U ψ
  rw [deferredPoolSel_of_nonempty f p ℱ w U S ψ φ hF,
    deferredPoolRej_of_nonempty f p ℱ w U S ψ φ hF]
  let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
  by_cases heS : e ∈ S
  · simp only [e, heS, ↓reduceIte, List.toFinset_cons]
    obtain ⟨hsel, hrej, hnd, hdj⟩ := ih (ψ.extend e (φ e))
    exact ⟨Finset.insert_subset heU (hsel.trans (Finset.erase_subset _ U)),
      hrej.trans (Finset.erase_subset _ U),
      List.nodup_cons.mpr ⟨fun hm ↦ Finset.notMem_erase _ U (hsel (List.mem_toFinset.mpr hm)), hnd⟩,
      Finset.disjoint_insert_left.mpr ⟨fun hm ↦ Finset.notMem_erase _ U (hrej hm), hdj⟩⟩
  · simp only [e, heS, ↓reduceIte]
    obtain ⟨hsel, hrej, hnd, hdj⟩ := ih ψ
    exact ⟨hsel.trans (Finset.erase_subset _ U),
      Finset.insert_subset heU (hrej.trans (Finset.erase_subset _ U)),
      hnd, Finset.disjoint_insert_right.mpr ⟨fun hm ↦ Finset.notMem_erase _ U (hsel hm), hdj⟩⟩

private lemma deferredPool_congr_inter [DecidableEq E] (U : Finset E) {S₁ S₂ : Finset E}
    (hinter : U ∩ S₁ = U ∩ S₂) (ψ : PartialRealization E O) (φ : E → O) :
    deferredPoolSel f p ℱ w U S₁ ψ φ = deferredPoolSel f p ℱ w U S₂ ψ φ ∧
      deferredPoolRej f p ℱ w U S₁ ψ φ = deferredPoolRej f p ℱ w U S₂ ψ φ := by
  refine greedyPool_induction f p ℱ w
    (fun U ψ ↦ U ∩ S₁ = U ∩ S₂ →
      deferredPoolSel f p ℱ w U S₁ ψ φ = deferredPoolSel f p ℱ w U S₂ ψ φ ∧
        deferredPoolRej f p ℱ w U S₁ ψ φ = deferredPoolRej f p ℱ w U S₂ ψ φ)
    (fun U ψ hF _ ↦ by
      rw [deferredPoolSel_of_not_nonempty f p ℱ w U S₁ ψ φ hF,
        deferredPoolSel_of_not_nonempty f p ℱ w U S₂ ψ φ hF,
        deferredPoolRej_of_not_nonempty f p ℱ w U S₁ ψ φ hF,
        deferredPoolRej_of_not_nonempty f p ℱ w U S₂ ψ φ hF]
      exact ⟨rfl, rfl⟩)
    (fun U ψ hF heU _ _ ih hinter ↦ ?_) U ψ hinter
  rw [deferredPoolSel_of_nonempty f p ℱ w U S₁ ψ φ hF,
    deferredPoolSel_of_nonempty f p ℱ w U S₂ ψ φ hF,
    deferredPoolRej_of_nonempty f p ℱ w U S₁ ψ φ hF,
    deferredPoolRej_of_nonempty f p ℱ w U S₂ ψ φ hF]
  let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
  have hiff : e ∈ S₁ ↔ e ∈ S₂ := by
    have h1 : e ∈ U ∩ S₁ ↔ e ∈ U ∩ S₂ := by rw [hinter]
    exact ⟨fun h ↦ (Finset.mem_inter.mp (h1.mp (Finset.mem_inter.mpr ⟨heU, h⟩))).2,
      fun h ↦ (Finset.mem_inter.mp (h1.mpr (Finset.mem_inter.mpr ⟨heU, h⟩))).2⟩
  have hinter' : U.erase e ∩ S₁ = U.erase e ∩ S₂ := by
    ext x; simp only [Finset.mem_inter, Finset.mem_erase]
    by_cases hxe : x = e
    · simp [hxe]
    · have hx1 : x ∈ U ∩ S₁ ↔ x ∈ U ∩ S₂ := by rw [hinter]
      simp only [Finset.mem_inter] at hx1; tauto
  by_cases heS₁ : e ∈ S₁
  · obtain ⟨hs, hr⟩ := ih (ψ.extend e (φ e)) hinter'
    simp [e, heS₁, hiff.mp heS₁, hs, hr]
  · have heS₂ : e ∉ S₂ := fun h ↦ heS₁ (hiff.mpr h)
    obtain ⟨hs, hr⟩ := ih ψ hinter'
    simp [e, heS₁, heS₂, hs, hr]

private lemma deferredPoolSel_toFinset_eq_selectedSet [DecidableEq E]
    (U S : Finset E) (ψ : PartialRealization E O) (φ : E → O) :
    (deferredPoolSel f p ℱ w U S ψ φ).toFinset =
      (hereditaryGreedyTree f p ℱ w (U ∩ S) ψ).selectedSet φ := by
  refine greedyPool_induction f p ℱ w
    (fun U ψ ↦ (deferredPoolSel f p ℱ w U S ψ φ).toFinset =
      (hereditaryGreedyTree f p ℱ w (U ∩ S) ψ).selectedSet φ)
    (fun U ψ hF ↦ by
      have hFS : ¬ (greedyCandidates f p ℱ (U ∩ S) ψ).Nonempty := by
        rw [greedyCandidates_inter]; exact fun ⟨x, hx⟩ ↦ hF ⟨x, (Finset.mem_inter.mp hx).1⟩
      rw [deferredPoolSel_of_not_nonempty f p ℱ w U S ψ φ hF,
        hereditaryGreedyTree_of_not_nonempty f p ℱ w (U ∩ S) ψ hFS]
      simp)
    (fun U ψ hF _ _ _ ih ↦ ?_) U ψ
  rw [deferredPoolSel_of_nonempty f p ℱ w U S ψ φ hF]
  let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
  have he_cand : e ∈ greedyCandidates f p ℱ U ψ := argmaxScore_mem _ _ hF
  by_cases heS : e ∈ S
  · have he_inter : e ∈ greedyCandidates f p ℱ (U ∩ S) ψ := by
      rw [greedyCandidates_inter]; exact Finset.mem_inter.mpr ⟨he_cand, heS⟩
    have hFS : (greedyCandidates f p ℱ (U ∩ S) ψ).Nonempty := ⟨e, he_inter⟩
    have hsub : greedyCandidates f p ℱ (U ∩ S) ψ ⊆ greedyCandidates f p ℱ U ψ := by
      rw [greedyCandidates_inter]; exact Finset.inter_subset_left
    have hiia := argmaxScore_eq_of_subset (fun x ↦ condMarginal f p x ψ / w x) hFS hF hsub he_inter
    have herase_inter : U.erase e ∩ S = (U ∩ S).erase e := by
      ext x; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
    simp only [e, heS, ↓reduceIte, List.toFinset_cons]
    rw [ih (ψ.extend e (φ e)), hereditaryGreedyTree_of_nonempty f p ℱ w (U ∩ S) ψ hFS,
      DetTree.selectedSet_pick]
    simp only [hiia]
    rw [herase_inter]
  · simp only [e, heS, ↓reduceIte]
    have herase_inter : U.erase e ∩ S = U ∩ S := by
      ext x; simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hxU⟩, hxS⟩ ↦ ⟨hxU, hxS⟩,
        fun ⟨hxU, hxS⟩ ↦ ⟨⟨fun hxe ↦ heS (hxe ▸ hxS), hxU⟩, hxS⟩⟩
    rw [ih ψ, herase_inter]

end PoolHelpers

/-- `deferredSelectedList` contains no duplicate items. -/
theorem nodup_deferredSelectedList (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O) :
    (deferredSelectedList f p ℱ w S φ).Nodup := by
  classical
  simpa [deferredSelectedList, deferredPoolSel] using
    (deferredPool_mem_subset f p ℱ w Finset.univ S ⊥ φ).2.2.1

/-- At step `0`, `deferredPrefixFinset` is empty. -/
@[simp] theorem deferredPrefixFinset_zero (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O) :
    deferredPrefixFinset f p ℱ w S φ 0 = ∅ := by
  classical
  unfold deferredPrefixFinset
  simp

/-- `deferredPrefixFinset` is monotone in the prefix index `t`. -/
theorem monotone_deferredPrefixFinset (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O) :
    Monotone (deferredPrefixFinset f p ℱ w S φ) := by
  classical
  intro s t hst x hx
  unfold deferredPrefixFinset at hx ⊢
  have hx' : x ∈ (deferredSelectedList f p ℱ w S φ).take s.val := by convert List.mem_toFinset.mp hx
  exact (by convert List.mem_toFinset.mpr ((List.take_sublist_take_left hst).subset hx'))

/-- The cardinality of `deferredPrefixFinset ... t` equals `t.val`. -/
@[simp] theorem card_deferredPrefixFinset (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O)
    (t : Fin ((deferredSelectedList f p ℱ w S φ).length + 1)) :
    (deferredPrefixFinset f p ℱ w S φ t).card = t.val := by
  classical
  have heq : deferredPrefixFinset f p ℱ w S φ t =
      ((deferredSelectedList f p ℱ w S φ).take t.val).toFinset := by
    unfold deferredPrefixFinset; ext x; simp
  rw [heq, List.toFinset_card_of_nodup (nodup_deferredSelectedList f p ℱ w S φ).take,
    List.length_take_of_le (Nat.lt_succ_iff.mp t.isLt)]

/-- At `Fin.last _`, `deferredPrefixFinset` equals
`(hereditaryGreedyDet f p ℱ w S).selectedSet φ`. -/
theorem deferredPrefixFinset_last (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O) :
    deferredPrefixFinset f p ℱ w S φ (Fin.last _) =
      (hereditaryGreedyDet f p ℱ w S).selectedSet φ := by
  classical
  have heq : deferredPrefixFinset f p ℱ w S φ (Fin.last _) =
      (deferredSelectedList f p ℱ w S φ).toFinset := by unfold deferredPrefixFinset; ext x; simp
  rw [heq, selectedSet_hereditaryGreedyDet_eq]
  simpa [deferredSelectedList, deferredPoolSel] using
    deferredPoolSel_toFinset_eq_selectedSet f p ℱ w Finset.univ S ⊥ φ

private lemma deferredPrefixFinset_castSucc [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O)
    (i : Fin (deferredSelectedList f p ℱ w S φ).length) :
    deferredPrefixFinset f p ℱ w S φ i.castSucc =
      (List.take i.val (deferredPoolSel f p ℱ w Finset.univ S ⊥ φ)).toFinset := by
  unfold deferredPrefixFinset; ext x; simp [Fin.val_castSucc]; rfl

/-- Stepping `deferredPrefixFinset` from `i.castSucc` to `i.succ` inserts
`deferredStepItem ... i`. -/
theorem deferredPrefixFinset_succ [DecidableEq E] (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O)
    (i : Fin (deferredSelectedList f p ℱ w S φ).length) :
    deferredPrefixFinset f p ℱ w S φ i.succ =
      insert (deferredStepItem f p ℱ w S φ i) (deferredPrefixFinset f p ℱ w S φ i.castSucc) := by
  have h1 : deferredPrefixFinset f p ℱ w S φ i.succ =
      ((deferredSelectedList f p ℱ w S φ).take (i.val + 1)).toFinset := by
    unfold deferredPrefixFinset; ext x; simp [Fin.val_succ]
  have h2 : deferredPrefixFinset f p ℱ w S φ i.castSucc =
      ((deferredSelectedList f p ℱ w S φ).take i.val).toFinset := by
    unfold deferredPrefixFinset; ext x; simp [Fin.val_castSucc]
  rw [h1, h2, List.take_succ_eq_append_getElem i.isLt, List.toFinset_append]
  ext x; simp [deferredStepItem, or_comm]

/-- Disjointness between `(hereditaryGreedyDet f p ℱ w S).selectedSet φ` and
`deferredRejectedSet f p ℱ w S φ`. -/
theorem disjoint_selectedSet_deferredRejectedSet (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O) :
    Disjoint ((hereditaryGreedyDet f p ℱ w S).selectedSet φ)
      (deferredRejectedSet f p ℱ w S φ) := by
  classical
  have hdj := (deferredPool_mem_subset f p ℱ w Finset.univ S ⊥ φ).2.2.2
  have hiia := deferredPoolSel_toFinset_eq_selectedSet f p ℱ w Finset.univ S ⊥ φ
  rw [Finset.univ_inter] at hiia
  change Disjoint ((hereditaryGreedyTree f p ℱ w S ⊥).selectedSet φ)
    (deferredPoolRej f p ℱ w Finset.univ S ⊥ φ)
  rwa [← hiia]

private noncomputable def deferredPoolGain [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ) (U S : Finset E)
    (ψ : PartialRealization E O) (φ : E → O) : ℝ :=
  ∑ i : Fin (deferredPoolSel f p ℱ w U S ψ φ).length,
    condMarginal f p ((deferredPoolSel f p ℱ w U S ψ φ).get i)
      (PartialRealization.ofRestrict
        (ψ.dom ∪ ((deferredPoolSel f p ℱ w U S ψ φ).take i.val).toFinset) φ)

private lemma deferredPoolGain_of_not_nonempty [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ) (U S : Finset E)
    (ψ : PartialRealization E O) (φ : E → O) (hF : ¬ (greedyCandidates f p ℱ U ψ).Nonempty) :
    deferredPoolGain f p ℱ w U S ψ φ = 0 := by
  simp [deferredPoolGain, deferredPoolSel_of_not_nonempty f p ℱ w U S ψ φ hF]

private lemma deferredPoolGain_of_nonempty [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ) (U S : Finset E)
    {ψ : PartialRealization E O} {φ : E → O} (hψ : ψ.ConsistentWith φ)
    (hF : (greedyCandidates f p ℱ U ψ).Nonempty) :
    deferredPoolGain f p ℱ w U S ψ φ =
      let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
      if e ∈ S then
        condMarginal f p e ψ + deferredPoolGain f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ
      else deferredPoolGain f p ℱ w (U.erase e) S ψ φ := by
  dsimp only [deferredPoolGain]
  let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
  have hsel := deferredPoolSel_of_nonempty f p ℱ w U S ψ φ hF
  by_cases heS : e ∈ S
  · have hsel_eq : deferredPoolSel f p ℱ w U S ψ φ =
        e :: deferredPoolSel f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ := by
      rw [hsel]; simp [e, heS]
    simp only [e, heS, ↓reduceIte]
    rw [hsel_eq]
    have hsum := Fin.sum_univ_succ (fun i : Fin (e :: deferredPoolSel f p ℱ w (U.erase e) S
        (ψ.extend e (φ e)) φ).length ↦
      condMarginal f p ((e :: deferredPoolSel f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ).get i)
        (PartialRealization.ofRestrict (ψ.dom ∪ ((e :: deferredPoolSel f p ℱ w (U.erase e) S
          (ψ.extend e (φ e)) φ).take i.val).toFinset) φ))
    simp only [List.length_cons] at hsum ⊢
    rw [hsum]
    simp only [List.get_eq_getElem, List.getElem_cons_zero, Fin.val_zero, List.take_zero,
      List.toFinset_nil, Finset.union_empty, ofRestrict_dom_eq_self hψ, Fin.val_succ,
      List.take_succ_cons, List.toFinset_cons, Finset.union_insert, ← Finset.insert_union,
      List.getElem_cons_succ, PartialRealization.dom_extend]
    rfl
  · have hsel_eq : deferredPoolSel f p ℱ w U S ψ φ =
        deferredPoolSel f p ℱ w (U.erase e) S ψ φ := by rw [hsel]; simp [e, heS]
    simp only [e, heS, ↓reduceIte]
    rw [hsel_eq]

private lemma deferredPool_step_info [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ)
    (U S : Finset E) {ψ : PartialRealization E O} {φ : E → O}
    (hψ : ψ.ConsistentWith φ) (hdisj : Disjoint U ψ.dom)
    (i : Fin (deferredPoolSel f p ℱ w U S ψ φ).length) :
    let L := deferredPoolSel f p ℱ w U S ψ φ
    let obs := PartialRealization.ofRestrict (ψ.dom ∪ (L.take i.val).toFinset) φ
    0 < condMarginal f p (L.get i) obs ∧ insert (L.get i) obs.dom ∈ ℱ ∧ L.get i ∉ obs.dom := by
  refine greedyPool_induction f p ℱ w
    (fun U ψ ↦ ψ.ConsistentWith φ → Disjoint U ψ.dom →
      ∀ i : Fin (deferredPoolSel f p ℱ w U S ψ φ).length,
        let L := deferredPoolSel f p ℱ w U S ψ φ
        let obs := PartialRealization.ofRestrict (ψ.dom ∪ (L.take i.val).toFinset) φ
        0 < condMarginal f p (L.get i) obs ∧ insert (L.get i) obs.dom ∈ ℱ ∧ L.get i ∉ obs.dom)
    (fun U ψ hF _ _ i ↦ by
      have hlen : (deferredPoolSel f p ℱ w U S ψ φ).length = 0 := by
        simp [deferredPoolSel_of_not_nonempty f p ℱ w U S ψ φ hF]
      exact False.elim (Nat.not_lt_zero i.val (hlen ▸ i.isLt)))
    (fun U ψ hF heU he_memℱ he_pos ih hψ hdisj i ↦ ?_) U ψ hψ hdisj i
  let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
  have he_not : e ∉ ψ.dom := Finset.disjoint_left.mp hdisj heU
  have hsel := deferredPoolSel_of_nonempty f p ℱ w U S ψ φ hF
  by_cases heS : e ∈ S
  · have hsel_eq : deferredPoolSel f p ℱ w U S ψ φ =
        e :: deferredPoolSel f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ := by
      rw [hsel]; simp [e, heS]
    have hext_cons := (PartialRealization.extend_consistentWith_iff he_not).mpr ⟨hψ, rfl⟩
    have hdisj' : Disjoint (U.erase e) (ψ.extend e (φ e)).dom := by
      rw [PartialRealization.dom_extend, Finset.disjoint_insert_right]
      exact ⟨Finset.notMem_erase e U, hdisj.mono_left (Finset.erase_subset e U)⟩
    revert i; rw [hsel_eq]; intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [List.get_eq_getElem, List.getElem_cons_zero, Fin.val_zero, List.take_zero,
        List.toFinset_nil, Finset.union_empty, ofRestrict_dom_eq_self hψ]
      exact ⟨he_pos, he_memℱ, he_not⟩
    · simpa only [List.get_eq_getElem, List.getElem_cons_succ, Fin.val_succ,
        List.take_succ_cons, List.toFinset_cons, Finset.union_insert, ← Finset.insert_union,
        PartialRealization.dom_extend] using ih (ψ.extend e (φ e)) hext_cons hdisj' j
  · have hsel_eq : deferredPoolSel f p ℱ w U S ψ φ =
        deferredPoolSel f p ℱ w (U.erase e) S ψ φ := by rw [hsel]; simp [e, heS]
    revert i; rw [hsel_eq]; intro i
    exact ih ψ hψ (hdisj.mono_left (Finset.erase_subset e U)) i

private lemma deferredPoolGain_univ_eq [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O) :
    deferredPoolGain f p ℱ w Finset.univ S ⊥ φ =
      ∑ i : Fin (deferredSelectedList f p ℱ w S φ).length,
        condMarginal f p (deferredStepItem f p ℱ w S φ i)
          (deferredStepObs f p ℱ w S φ i.castSucc) := by
  dsimp only [deferredPoolGain]
  change ∑ i : Fin (deferredSelectedList f p ℱ w S φ).length, _ = _
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [deferredStepObs, deferredPrefixFinset_castSucc, PartialRealization.dom_bot,
    Finset.empty_union]
  rfl

/-- Every item selected along `deferredSelectedList` has strictly positive conditional marginal
utility at the moment it is selected. -/
theorem condMarginal_deferredStepItem_pos (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℱ : Set (Finset E)) (w : E → ℝ) (S : Finset E) (φ : E → O)
    (i : Fin (deferredSelectedList f p ℱ w S φ).length) :
    0 < condMarginal f p (deferredStepItem f p ℱ w S φ i)
      (deferredStepObs f p ℱ w S φ i.castSucc) := by
  classical
  have h := (deferredPool_step_info f p ℱ w Finset.univ S
    (PartialRealization.bot_consistentWith φ) (by simp) i).1
  change 0 < condMarginal f p (deferredStepItem f p ℱ w S φ i) _ at h
  rw [deferredStepObs, deferredPrefixFinset_castSucc]
  simpa only [PartialRealization.dom_bot, Finset.empty_union] using h

private lemma sum_extend_partition_greedy [DecidableEq E]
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

private lemma sum_consistentWith_deferredPoolGain_eq [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ)
    (U S : Finset E) (ψ : PartialRealization E O) (hdisj : Disjoint U ψ.dom) :
    (∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal *
      (f (ψ.dom ∪ (deferredPoolSel f p ℱ w U S ψ φ).toFinset) φ - f ψ.dom φ) else 0) =
    ∑ φ : E → O, if ψ.ConsistentWith φ then
      (p φ).toReal * deferredPoolGain f p ℱ w U S ψ φ else 0 := by
  refine greedyPool_induction f p ℱ w
    (fun U ψ ↦ Disjoint U ψ.dom →
      (∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal *
        (f (ψ.dom ∪ (deferredPoolSel f p ℱ w U S ψ φ).toFinset) φ - f ψ.dom φ) else 0) =
      ∑ φ : E → O, if ψ.ConsistentWith φ then
        (p φ).toReal * deferredPoolGain f p ℱ w U S ψ φ else 0)
    (fun U ψ hF _ ↦ by
      simp [deferredPoolSel_of_not_nonempty f p ℱ w U S ψ _ hF,
        deferredPoolGain_of_not_nonempty f p ℱ w U S ψ _ hF])
    (fun U ψ hF heU _ _ ih hdisj ↦ ?_) U ψ hdisj
  let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
  have he_not : e ∉ ψ.dom := Finset.disjoint_left.mp hdisj heU
  by_cases heS : e ∈ S
  · have hsplitL : (∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal *
        (f (ψ.dom ∪ (deferredPoolSel f p ℱ w U S ψ φ).toFinset) φ - f ψ.dom φ) else 0) =
        (∑ φ : E → O, if ψ.ConsistentWith φ then
          (p φ).toReal * (f (insert e ψ.dom) φ - f ψ.dom φ) else 0) +
        ∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal *
          (f ((ψ.extend e (φ e)).dom ∪
            (deferredPoolSel f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ).toFinset) φ -
            f (ψ.extend e (φ e)).dom φ) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      by_cases hc : ψ.ConsistentWith φ
      · rw [deferredPoolSel_of_nonempty f p ℱ w U S ψ φ hF]
        simp only [e, heS, ↓reduceIte, hc, List.toFinset_cons, PartialRealization.dom_extend,
          Finset.union_insert, Finset.insert_union]; ring
      · simp only [hc, ↓reduceIte, add_zero]
    have hsplitR : (∑ φ : E → O, if ψ.ConsistentWith φ then
        (p φ).toReal * deferredPoolGain f p ℱ w U S ψ φ else 0) =
        (∑ φ : E → O, if ψ.ConsistentWith φ then
          (p φ).toReal * condMarginal f p e ψ else 0) +
        ∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal *
          deferredPoolGain f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      by_cases hc : ψ.ConsistentWith φ
      · rw [deferredPoolGain_of_nonempty f p ℱ w U S hc hF]
        simp only [e, heS, ↓reduceIte, hc]; ring
      · simp only [hc, ↓reduceIte, add_zero]
    rw [hsplitL, hsplitR]
    congr 1
    · rw [← probConsistent_mul_condMarginal, probConsistent_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun φ _ ↦ by split_ifs <;> ring
    · rw [sum_extend_partition_greedy he_not (fun o φ ↦ (p φ).toReal *
          (f ((ψ.extend e o).dom ∪
            (deferredPoolSel f p ℱ w (U.erase e) S (ψ.extend e o) φ).toFinset) φ -
            f (ψ.extend e o).dom φ)),
        sum_extend_partition_greedy he_not (fun o φ ↦ (p φ).toReal *
          deferredPoolGain f p ℱ w (U.erase e) S (ψ.extend e o) φ)]
      refine Finset.sum_congr rfl fun o _ ↦ ih (ψ.extend e o) ?_
      rw [PartialRealization.dom_extend, Finset.disjoint_insert_right]
      exact ⟨Finset.notMem_erase e U, hdisj.mono_left (Finset.erase_subset e U)⟩
  · have hL : ∀ φ : E → O, deferredPoolSel f p ℱ w U S ψ φ =
        deferredPoolSel f p ℱ w (U.erase e) S ψ φ := fun φ ↦ by
      rw [deferredPoolSel_of_nonempty f p ℱ w U S ψ φ hF]; simp [e, heS]
    have hR : (∑ φ : E → O, if ψ.ConsistentWith φ then
        (p φ).toReal * deferredPoolGain f p ℱ w U S ψ φ else 0) =
        ∑ φ : E → O, if ψ.ConsistentWith φ then
          (p φ).toReal * deferredPoolGain f p ℱ w (U.erase e) S ψ φ else 0 :=
      Finset.sum_congr rfl fun φ _ ↦ by
        by_cases hc : ψ.ConsistentWith φ
        · simp only [hc, ↓reduceIte]
          rw [deferredPoolGain_of_nonempty f p ℱ w U S hc hF]; simp [e, heS]
        · simp only [hc, ↓reduceIte]
    simp_rw [hL]; rw [hR]
    exact ih ψ (hdisj.mono_left (Finset.erase_subset e U))

/-- Deterministic gain-telescoping identity for `hereditaryGreedyDet f p ℱ w S` along
`deferredSelectedList`. -/
theorem expectedUtility_hereditaryGreedyDet_sub_emptyExpected [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ)
    (S : Finset E) :
    (AdaptivePolicy.ofDet (hereditaryGreedyDet f p ℱ w S)).expectedUtility f p -
        emptyExpected f p =
      ∑ φ : E → O, (p φ).toReal *
        ∑ i : Fin (deferredSelectedList f p ℱ w S φ).length,
          condMarginal f p (deferredStepItem f p ℱ w S φ i)
            (deferredStepObs f p ℱ w S φ i.castSucc) := by
  have htele := sum_consistentWith_deferredPoolGain_eq f p ℱ w Finset.univ S ⊥ (by simp)
  simp only [PartialRealization.bot_consistentWith, ↓reduceIte, PartialRealization.dom_bot,
    Finset.empty_union, deferredPoolGain_univ_eq] at htele
  have hLHS : (AdaptivePolicy.ofDet (hereditaryGreedyDet f p ℱ w S)).expectedUtility f p -
      emptyExpected f p =
      ∑ φ : E → O, (p φ).toReal *
        (f (deferredPoolSel f p ℱ w Finset.univ S ⊥ φ).toFinset φ - f ∅ φ) := by
    rw [AdaptivePolicy.expectedUtility_ofDet, emptyExpected_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    have hiia := deferredPoolSel_toFinset_eq_selectedSet f p ℱ w Finset.univ S ⊥ φ
    rw [Finset.univ_inter] at hiia
    rw [← mul_sub, hiia]; rfl
  rw [hLHS, htele]

/-- Expected gain of `hereditaryGreedySampled f p ℱ w σ` over `emptyExpected f p` equals the
Bernoulli-sampled expectation of the sum of selected-step conditional marginals. -/
theorem expectedUtility_hereditaryGreedySampled_sub_emptyExpected [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ) (σ : ℝ) :
    (hereditaryGreedySampled f p ℱ w σ).expectedUtility f p - emptyExpected f p =
      ∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal *
        ∑ φ : E → O, (p φ).toReal *
          ∑ i : Fin (deferredSelectedList f p ℱ w S φ).length,
            condMarginal f p (deferredStepItem f p ℱ w S φ i)
              (deferredStepObs f p ℱ w S φ i.castSucc) := by
  have hsum1 : ∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal = 1 :=
    PMF.sum_toReal_eq_one (bernoulliSubsetPMF σ)
  have hempty : emptyExpected f p =
      ∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal * emptyExpected f p := by
    rw [← Finset.sum_mul, hsum1, one_mul]
  rw [hereditaryGreedySampled_def, AdaptivePolicy.expectedUtility_bernoulliSample, hempty,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← mul_sub, expectedUtility_hereditaryGreedyDet_sub_emptyExpected]

/-- Because `hereditaryGreedySampled` only selects items with strictly positive conditional
marginal utility, its expected utility is always at least `emptyExpected f p`. -/
theorem emptyExpected_le_expectedUtility_hereditaryGreedySampled
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ) (σ : ℝ) :
    emptyExpected f p ≤ (hereditaryGreedySampled f p ℱ w σ).expectedUtility f p := by
  classical
  rw [← sub_nonneg, expectedUtility_hereditaryGreedySampled_sub_emptyExpected]
  refine Finset.sum_nonneg fun S _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun φ _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun i _ ↦ le_of_lt (condMarginal_deferredStepItem_pos f p ℱ w S φ i)))

end DeferredDecision

section RejectedAndDominance

private def bernPowWeight {α : Type*} (σ : ℝ) (U T : Finset α) : ℝ :=
  σ ^ T.card * (1 - σ) ^ (U.card - T.card)

private lemma bernPowWeight_nonneg {α : Type*} {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1)
    (U T : Finset α) : 0 ≤ bernPowWeight σ U T :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _)

private lemma sum_powerset_bernPowWeight_eq_one {α : Type*} (σ : ℝ) (U : Finset α) :
    ∑ T ∈ U.powerset, bernPowWeight σ U T = 1 := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [bernPowWeight]
  | @insert e U he ih =>
    rw [Finset.sum_powerset_insert he, ← Finset.sum_add_distrib]
    have hstep : ∀ T ∈ U.powerset,
        bernPowWeight σ (insert e U) T + bernPowWeight σ (insert e U) (insert e T) =
          bernPowWeight σ U T := fun T hT ↦ by
      have hTU := Finset.mem_powerset.mp hT
      have heT : e ∉ T := fun h ↦ he (hTU h)
      have hcard := Finset.card_le_card hTU
      have hs1 : (insert e U).card - T.card = (U.card - T.card) + 1 := by
        rw [Finset.card_insert_of_notMem he]; omega
      have hs2 : (insert e U).card - (insert e T).card = U.card - T.card := by
        rw [Finset.card_insert_of_notMem he, Finset.card_insert_of_notMem heT]; omega
      dsimp only [bernPowWeight]
      rw [hs1, hs2, Finset.card_insert_of_notMem heT, pow_succ, pow_succ]; ring
    rw [Finset.sum_congr rfl hstep, ih]

private lemma sum_powerset_bernPowWeight_split {α : Type*} [DecidableEq α] {U : Finset α}
    {e : α} (he : e ∈ U) (σ : ℝ) (G : Finset α → ℝ) :
    ∑ T ∈ U.powerset, bernPowWeight σ U T * G T =
      ∑ T ∈ (U.erase e).powerset, bernPowWeight σ (U.erase e) T *
        ((1 - σ) * G T + σ * G (insert e T)) := by
  conv_lhs => rw [← Finset.insert_erase he]
  rw [Finset.sum_powerset_insert (Finset.notMem_erase e U), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hTU := Finset.mem_powerset.mp hT
  have heT : e ∉ T := fun h ↦ Finset.notMem_erase e U (hTU h)
  have hcard := Finset.card_le_card hTU
  have hUcard : U.card = (U.erase e).card + 1 := (Finset.card_erase_add_one he).symm
  have hs1 : U.card - T.card = ((U.erase e).card - T.card) + 1 := by omega
  have hs2 : U.card - (insert e T).card = (U.erase e).card - T.card := by
    rw [Finset.card_insert_of_notMem heT]; omega
  simp only [bernPowWeight, Finset.insert_erase he]
  rw [hs1, hs2, Finset.card_insert_of_notMem heT, pow_succ, pow_succ]; ring

private lemma sum_bernPowWeight_linear {α O : Type*} [Fintype O] {P : Finset (Finset α)}
    {wt : Finset α → ℝ} (hwt : ∑ T ∈ P, wt T = 1) (c a b : ℝ)
    (R : Finset α → ℝ) (F : O → Finset α → ℝ) :
    (∑ T ∈ P, wt T * (c + a * R T + b * ∑ o : O, F o T)) =
      c + a * (∑ T ∈ P, wt T * R T) + b * ∑ o : O, ∑ T ∈ P, wt T * F o T := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  have h1 : ∑ T ∈ P, wt T * c = c := by rw [← Finset.sum_mul, hwt, one_mul]
  have h2 : ∑ T ∈ P, wt T * (a * R T) = a * ∑ T ∈ P, wt T * R T := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ ↦ by ring
  have h3 : ∑ T ∈ P, wt T * (b * ∑ o : O, F o T) = b * ∑ o : O, ∑ T ∈ P, wt T * F o T := by
    have hinner : ∀ T ∈ P, wt T * (b * ∑ o : O, F o T) = ∑ o : O, b * (wt T * F o T) :=
      fun T _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun o _ ↦ (Finset.mul_sum P (fun T ↦ wt T * F o T) b).symm
  rw [h1, h2, h3]

section Bounds
variable {E O : Type*} [Fintype E] [Fintype O]

private noncomputable def itemRejSum [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (ℱ : Set (Finset E)) (w : E → ℝ) (U T : Finset E)
    (ψ : PartialRealization E O) (φ : E → O) : ℝ :=
  let ψ_end := PartialRealization.ofRestrict
    (ψ.dom ∪ (deferredPoolSel f p ℱ w U T ψ φ).toFinset) φ
  ∑ x ∈ (deferredPoolRej f p ℱ w U T ψ φ).filter (fun x ↦ 0 < condMarginal f p x ψ_end),
    condMarginal f p x ψ_end

private lemma pool_rejected_le_one_sub_mul_gain [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    (ℱ : Set (Finset E)) (w : E → ℝ) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1)
    (U : Finset E) (ψ : PartialRealization E O) (hdisj : Disjoint U ψ.dom) :
    σ * (∑ T ∈ U.powerset, bernPowWeight σ U T *
      ∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal * itemRejSum f p ℱ w U T ψ φ else 0) ≤
    (1 - σ) * (∑ T ∈ U.powerset, bernPowWeight σ U T *
      ∑ φ : E → O, if ψ.ConsistentWith φ then
        (p φ).toReal * deferredPoolGain f p ℱ w U T ψ φ else 0) := by
  let rejFn (U₀ : Finset E) (ψ₀ : PartialRealization E O) (T : Finset E) : ℝ :=
    ∑ φ : E → O, if ψ₀.ConsistentWith φ then (p φ).toReal * itemRejSum f p ℱ w U₀ T ψ₀ φ else 0
  let gainFn (U₀ : Finset E) (ψ₀ : PartialRealization E O) (T : Finset E) : ℝ :=
    ∑ φ : E → O, if ψ₀.ConsistentWith φ then
      (p φ).toReal * deferredPoolGain f p ℱ w U₀ T ψ₀ φ else 0
  change σ * (∑ T ∈ U.powerset, bernPowWeight σ U T * rejFn U ψ T) ≤
    (1 - σ) * (∑ T ∈ U.powerset, bernPowWeight σ U T * gainFn U ψ T)
  refine greedyPool_induction f p ℱ w
    (fun U ψ ↦ Disjoint U ψ.dom →
      σ * (∑ T ∈ U.powerset, bernPowWeight σ U T * rejFn U ψ T) ≤
      (1 - σ) * (∑ T ∈ U.powerset, bernPowWeight σ U T * gainFn U ψ T))
    (fun U ψ hF _ ↦ by
      simp [rejFn, gainFn, itemRejSum, deferredPoolRej_of_not_nonempty f p ℱ w U _ ψ _ hF,
        deferredPoolGain_of_not_nonempty f p ℱ w U _ ψ _ hF])
    (fun U ψ hF heU _ _ ih hdisj ↦ ?_) U ψ hdisj
  let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
  have he_not : e ∉ ψ.dom := Finset.disjoint_left.mp hdisj heU
  rw [sum_powerset_bernPowWeight_split heU σ (rejFn U ψ),
    sum_powerset_bernPowWeight_split heU σ (gainFn U ψ)]
  have hrej_T : ∀ T ∈ (U.erase e).powerset,
      rejFn U ψ T ≤ probConsistent p ψ * condMarginal f p e ψ + rejFn (U.erase e) ψ T := by
    intro T hT
    have heT : e ∉ T := fun h ↦ Finset.notMem_erase e U (Finset.mem_powerset.mp hT h)
    rw [probConsistent_def, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun φ _ ↦ ?_
    by_cases hc : ψ.ConsistentWith φ
    · simp only [hc, ↓reduceIte]
      have hsel : deferredPoolSel f p ℱ w U T ψ φ = deferredPoolSel f p ℱ w (U.erase e) T ψ φ := by
        rw [deferredPoolSel_of_nonempty f p ℱ w U T ψ φ hF]; simp [e, heT]
      have hrej : deferredPoolRej f p ℱ w U T ψ φ =
          insert e (deferredPoolRej f p ℱ w (U.erase e) T ψ φ) := by
        rw [deferredPoolRej_of_nonempty f p ℱ w U T ψ φ hF]; simp [e, heT]
      let ψ_end := PartialRealization.ofRestrict
        (ψ.dom ∪ (deferredPoolSel f p ℱ w (U.erase e) T ψ φ).toFinset) φ
      have he_not_rej : e ∉ deferredPoolRej f p ℱ w (U.erase e) T ψ φ := fun hm ↦
        Finset.notMem_erase e U ((deferredPool_mem_subset f p ℱ w (U.erase e) T ψ φ).2.1 hm)
      have he_not_end : e ∉ ψ_end.dom := by
        simp only [ψ_end, PartialRealization.dom_ofRestrict, Finset.mem_union, not_or]
        exact ⟨he_not, fun hm ↦ Finset.notMem_erase e U
          ((deferredPool_mem_subset f p ℱ w (U.erase e) T ψ φ).1 hm)⟩
      by_cases hsupp : φ ∈ p.support
      · rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hcm_le := hf.condMarginal_le
          (PartialRealization.le_ofRestrict_iff.mpr ⟨Finset.subset_union_left, hc⟩)
          (probConsistent_pos_iff.mpr
            ⟨φ, hsupp, PartialRealization.ofRestrict_consistentWith_self _ φ⟩) he_not_end
        dsimp only [itemRejSum]; simp only [hsel, hrej, Finset.filter_insert]
        split_ifs with hpos_e
        · rw [Finset.sum_insert (fun hm ↦ he_not_rej (Finset.mem_filter.mp hm).1)]; linarith
        · linarith
      · have hz : p φ = 0 := by rwa [PMF.mem_support_iff, not_not] at hsupp
        simp [hz]
    · simp only [hc, ↓reduceIte, zero_mul, add_zero, le_rfl]
  have hinter_ins : ∀ T : Finset E, U.erase e ∩ insert e T = U.erase e ∩ T := fun T ↦ by
    ext x; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_insert]
    by_cases hxe : x = e <;> simp [hxe]
  have hrej_ins : ∀ T ∈ (U.erase e).powerset,
      rejFn U ψ (insert e T) = ∑ o : O, rejFn (U.erase e) (ψ.extend e o) T := fun T _ ↦ by
    have hstep : rejFn U ψ (insert e T) = ∑ φ : E → O, if ψ.ConsistentWith φ then
        (p φ).toReal * itemRejSum f p ℱ w (U.erase e) T (ψ.extend e (φ e)) φ else 0 :=
      Finset.sum_congr rfl fun φ _ ↦ by
        by_cases hc : ψ.ConsistentWith φ
        · obtain ⟨hs_c, hr_c⟩ := deferredPool_congr_inter f p ℱ w (U.erase e)
            (hinter_ins T) (ψ.extend e (φ e)) φ
          have hsel : deferredPoolSel f p ℱ w U (insert e T) ψ φ =
              e :: deferredPoolSel f p ℱ w (U.erase e) T (ψ.extend e (φ e)) φ := by
            rw [deferredPoolSel_of_nonempty f p ℱ w U (insert e T) ψ φ hF]; simp [e, hs_c]
          have hrej : deferredPoolRej f p ℱ w U (insert e T) ψ φ =
              deferredPoolRej f p ℱ w (U.erase e) T (ψ.extend e (φ e)) φ := by
            rw [deferredPoolRej_of_nonempty f p ℱ w U (insert e T) ψ φ hF]; simp [e, hr_c]
          simp only [hc, ↓reduceIte, itemRejSum, hsel, hrej, List.toFinset_cons,
            PartialRealization.dom_extend, Finset.union_insert, Finset.insert_union]
        · simp only [hc, ↓reduceIte]
    rw [hstep, sum_extend_partition_greedy he_not (fun o φ ↦
      (p φ).toReal * itemRejSum f p ℱ w (U.erase e) T (ψ.extend e o) φ)]
  have hgain_T : ∀ T ∈ (U.erase e).powerset, gainFn U ψ T = gainFn (U.erase e) ψ T :=
    fun T hT ↦ Finset.sum_congr rfl fun φ _ ↦ by
      have heT : e ∉ T := fun h ↦ Finset.notMem_erase e U (Finset.mem_powerset.mp hT h)
      by_cases hc : ψ.ConsistentWith φ
      · simp only [hc, ↓reduceIte]
        rw [deferredPoolGain_of_nonempty f p ℱ w U T hc hF]; simp [e, heT]
      · simp only [hc, ↓reduceIte]
  have hgain_ins : ∀ T ∈ (U.erase e).powerset, gainFn U ψ (insert e T) =
      probConsistent p ψ * condMarginal f p e ψ +
        ∑ o : O, gainFn (U.erase e) (ψ.extend e o) T := fun T _ ↦ by
    have hLHS_eq : gainFn U ψ (insert e T) =
        (∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal * condMarginal f p e ψ else 0) +
        ∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal *
          deferredPoolGain f p ℱ w (U.erase e) T (ψ.extend e (φ e)) φ else 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun φ _ ↦ ?_
      by_cases hc : ψ.ConsistentWith φ
      · have hsel_c := (deferredPool_congr_inter f p ℱ w (U.erase e)
          (hinter_ins T) (ψ.extend e (φ e)) φ).1
        have hgain_c : deferredPoolGain f p ℱ w (U.erase e) (insert e T) (ψ.extend e (φ e)) φ =
            deferredPoolGain f p ℱ w (U.erase e) T (ψ.extend e (φ e)) φ := by
          dsimp only [deferredPoolGain]
          revert hsel_c; generalize deferredPoolSel f p ℱ w (U.erase e) (insert e T)
            (ψ.extend e (φ e)) φ = L₁; intro h; subst h; rfl
        rw [deferredPoolGain_of_nonempty f p ℱ w U (insert e T) hc hF]
        simp only [e, Finset.mem_insert_self, ↓reduceIte, hc, hgain_c]; ring
      · simp only [hc, ↓reduceIte, add_zero]
    rw [hLHS_eq, probConsistent_def, Finset.sum_mul,
      sum_extend_partition_greedy he_not (fun o φ ↦ (p φ).toReal *
        deferredPoolGain f p ℱ w (U.erase e) T (ψ.extend e o) φ)]
    congr 1; exact Finset.sum_congr rfl fun φ _ ↦ by split_ifs <;> ring
  have hsum_w1 := sum_powerset_bernPowWeight_eq_one σ (U.erase e)
  let Pset := (U.erase e).powerset
  have hLHS_bound : (∑ T ∈ Pset, bernPowWeight σ (U.erase e) T *
      ((1 - σ) * rejFn U ψ T + σ * rejFn U ψ (insert e T))) ≤
      (1 - σ) * (probConsistent p ψ * condMarginal f p e ψ) +
      (1 - σ) * (∑ T ∈ Pset, bernPowWeight σ (U.erase e) T * rejFn (U.erase e) ψ T) +
      σ * ∑ o : O, ∑ T ∈ Pset,
        bernPowWeight σ (U.erase e) T * rejFn (U.erase e) (ψ.extend e o) T :=
    (Finset.sum_le_sum fun T hT ↦ mul_le_mul_of_nonneg_left (by
      rw [hrej_ins T hT]; linarith [mul_le_mul_of_nonneg_left (hrej_T T hT) (sub_nonneg.mpr h1)])
      (bernPowWeight_nonneg h0 h1 _ T)).trans_eq (sum_bernPowWeight_linear hsum_w1 _ _ _ _ _)
  have hRHS_eq : (∑ T ∈ Pset, bernPowWeight σ (U.erase e) T *
      ((1 - σ) * gainFn U ψ T + σ * gainFn U ψ (insert e T))) =
      σ * (probConsistent p ψ * condMarginal f p e ψ) +
      (1 - σ) * (∑ T ∈ Pset, bernPowWeight σ (U.erase e) T * gainFn (U.erase e) ψ T) +
      σ * ∑ o : O, ∑ T ∈ Pset,
        bernPowWeight σ (U.erase e) T * gainFn (U.erase e) (ψ.extend e o) T := by
    have hcongr : (∑ T ∈ Pset, bernPowWeight σ (U.erase e) T *
        ((1 - σ) * gainFn U ψ T + σ * gainFn U ψ (insert e T))) =
        ∑ T ∈ Pset, bernPowWeight σ (U.erase e) T *
          (σ * (probConsistent p ψ * condMarginal f p e ψ) + (1 - σ) * gainFn (U.erase e) ψ T +
            σ * ∑ o : O, gainFn (U.erase e) (ψ.extend e o) T) :=
      Finset.sum_congr rfl fun T hT ↦ by rw [hgain_T T hT, hgain_ins T hT]; ring
    rw [hcongr]
    exact sum_bernPowWeight_linear hsum_w1 _ _ _ _ _
  have hih_stay := ih ψ (hdisj.mono_left (Finset.erase_subset e U))
  have hsum_ext : σ * (∑ o : O, ∑ T ∈ Pset, bernPowWeight σ (U.erase e) T *
        rejFn (U.erase e) (ψ.extend e o) T) ≤
      (1 - σ) * ∑ o : O, ∑ T ∈ Pset, bernPowWeight σ (U.erase e) T *
        gainFn (U.erase e) (ψ.extend e o) T := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun o _ ↦ ih (ψ.extend e o) ?_
    rw [PartialRealization.dom_extend, Finset.disjoint_insert_right]
    exact ⟨Finset.notMem_erase e U, hdisj.mono_left (Finset.erase_subset e U)⟩
  have hmul_L := mul_le_mul_of_nonneg_left hLHS_bound h0
  dsimp only [Pset] at hLHS_bound hRHS_eq hsum_ext hmul_L
  rw [hRHS_eq]; nlinarith [sub_nonneg.mpr h1]

/-- **Sharp `(1 - σ)` Rejected-Item Terminal Marginal Bound**: for any adaptive submodular `(f, p)`
and `0 ≤ σ ≤ 1`, `σ` times the expected sum of positive terminal marginals over rejected items
`deferredRejectedSet` is at most `(1 - σ)` times the expected gain of `hereditaryGreedySampled`. -/
theorem mul_rejected_le_one_sub_mul_gain [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    (ℱ : Set (Finset E)) (w : E → ℝ) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    σ * (∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal *
      ∑ φ : E → O, (p φ).toReal *
        ∑ e ∈ (deferredRejectedSet f p ℱ w S φ).filter
            (fun e ↦ 0 < condMarginal f p e ((hereditaryGreedyDet f p ℱ w S).finalObs φ)),
          condMarginal f p e ((hereditaryGreedyDet f p ℱ w S).finalObs φ)) ≤
    (1 - σ) * ((hereditaryGreedySampled f p ℱ w σ).expectedUtility f p - emptyExpected f p) := by
  have hmain := pool_rejected_le_one_sub_mul_gain hf ℱ w h0 h1 Finset.univ ⊥ (by simp)
  rw [Finset.powerset_univ] at hmain
  have hLHS : (∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal *
      ∑ φ : E → O, (p φ).toReal *
        ∑ e ∈ (deferredRejectedSet f p ℱ w S φ).filter
            (fun e ↦ 0 < condMarginal f p e ((hereditaryGreedyDet f p ℱ w S).finalObs φ)),
          condMarginal f p e ((hereditaryGreedyDet f p ℱ w S).finalObs φ)) =
      ∑ T : Finset E, bernPowWeight σ Finset.univ T *
        ∑ φ : E → O, if (⊥ : PartialRealization E O).ConsistentWith φ then
          (p φ).toReal * itemRejSum f p ℱ w Finset.univ T ⊥ φ else 0 := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [bernoulliSubsetPMF_toReal h0 h1 S]
    simp only [bernPowWeight, Finset.card_univ, PartialRealization.bot_consistentWith, ↓reduceIte,
      itemRejSum, PartialRealization.dom_bot, Finset.empty_union]
    congr 1; refine Finset.sum_congr rfl fun φ _ ↦ ?_
    have hiia := deferredPoolSel_toFinset_eq_selectedSet f p ℱ w Finset.univ S ⊥ φ
    rw [Finset.univ_inter] at hiia
    have hobs : PartialRealization.ofRestrict
        (deferredPoolSel f p ℱ w Finset.univ S ⊥ φ).toFinset φ =
        (hereditaryGreedyDet f p ℱ w S).finalObs φ := by rw [hiia]; rfl
    rw [hobs]; rfl
  have hRHS : (hereditaryGreedySampled f p ℱ w σ).expectedUtility f p - emptyExpected f p =
      ∑ T : Finset E, bernPowWeight σ Finset.univ T *
        ∑ φ : E → O, if (⊥ : PartialRealization E O).ConsistentWith φ then
          (p φ).toReal * deferredPoolGain f p ℱ w Finset.univ T ⊥ φ else 0 := by
    rw [expectedUtility_hereditaryGreedySampled_sub_emptyExpected]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [bernoulliSubsetPMF_toReal h0 h1 S]
    simp only [bernPowWeight, Finset.card_univ, PartialRealization.bot_consistentWith, ↓reduceIte,
      deferredPoolGain_univ_eq]
  rwa [hLHS, hRHS]

/-- Corollary of `mul_rejected_le_one_sub_mul_gain` dropping the `(1 - σ) ≤ 1` factor. -/
theorem mul_rejected_le_gain [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    (ℱ : Set (Finset E)) (w : E → ℝ) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    σ * (∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal *
      ∑ φ : E → O, (p φ).toReal *
        ∑ e ∈ (deferredRejectedSet f p ℱ w S φ).filter
            (fun e ↦ 0 < condMarginal f p e ((hereditaryGreedyDet f p ℱ w S).finalObs φ)),
          condMarginal f p e ((hereditaryGreedyDet f p ℱ w S).finalObs φ)) ≤
    (hereditaryGreedySampled f p ℱ w σ).expectedUtility f p - emptyExpected f p := by
  have hsharp := mul_rejected_le_one_sub_mul_gain hf ℱ w h0 h1
  have hgain := sub_nonneg.mpr
    (emptyExpected_le_expectedUtility_hereditaryGreedySampled f p ℱ w σ)
  nlinarith

/-! ### Unconsidered-item blocking, step dominance, score antitonicity, and master bound -/

private lemma pool_unconsidered_blocking_and_dominance [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    (ℱ : Set (Finset E)) {w : E → ℝ} (hw : ∀ e, 0 < w e) (U S : Finset E)
    {ψ : PartialRealization E O} {φ : E → O} (hφ : φ ∈ p.support)
    (hψ : ψ.ConsistentWith φ) (hdisj : Disjoint U ψ.dom) {q : E} (hqU : q ∈ U)
    (hq_not : q ∉ (deferredPoolSel f p ℱ w U S ψ φ).toFinset ∪ deferredPoolRej f p ℱ w U S ψ φ)
    (hq_pos : 0 < condMarginal f p q (PartialRealization.ofRestrict
      (ψ.dom ∪ (deferredPoolSel f p ℱ w U S ψ φ).toFinset) φ)) :
    insert q (ψ.dom ∪ (deferredPoolSel f p ℱ w U S ψ φ).toFinset) ∉ ℱ ∧
      ∀ i : Fin (deferredPoolSel f p ℱ w U S ψ φ).length,
        insert q (ψ.dom ∪ ((deferredPoolSel f p ℱ w U S ψ φ).take i.val).toFinset) ∈ ℱ →
        condMarginal f p q (PartialRealization.ofRestrict
          (ψ.dom ∪ (deferredPoolSel f p ℱ w U S ψ φ).toFinset) φ) / w q ≤
        condMarginal f p ((deferredPoolSel f p ℱ w U S ψ φ).get i)
          (PartialRealization.ofRestrict
            (ψ.dom ∪ ((deferredPoolSel f p ℱ w U S ψ φ).take i.val).toFinset) φ) /
          w ((deferredPoolSel f p ℱ w U S ψ φ).get i) := by
  refine greedyPool_induction f p ℱ w
    (fun U ψ ↦ ∀ (hψ : ψ.ConsistentWith φ) (hdisj : Disjoint U ψ.dom) (hqU : q ∈ U),
      q ∉ (deferredPoolSel f p ℱ w U S ψ φ).toFinset ∪ deferredPoolRej f p ℱ w U S ψ φ →
      0 < condMarginal f p q (PartialRealization.ofRestrict
        (ψ.dom ∪ (deferredPoolSel f p ℱ w U S ψ φ).toFinset) φ) →
      insert q (ψ.dom ∪ (deferredPoolSel f p ℱ w U S ψ φ).toFinset) ∉ ℱ ∧
        ∀ i : Fin (deferredPoolSel f p ℱ w U S ψ φ).length,
          insert q (ψ.dom ∪ ((deferredPoolSel f p ℱ w U S ψ φ).take i.val).toFinset) ∈ ℱ →
          condMarginal f p q (PartialRealization.ofRestrict
            (ψ.dom ∪ (deferredPoolSel f p ℱ w U S ψ φ).toFinset) φ) / w q ≤
          condMarginal f p ((deferredPoolSel f p ℱ w U S ψ φ).get i)
            (PartialRealization.ofRestrict
              (ψ.dom ∪ ((deferredPoolSel f p ℱ w U S ψ φ).take i.val).toFinset) φ) /
            w ((deferredPoolSel f p ℱ w U S ψ φ).get i))
    (fun U ψ hF hψ _ hqU _ hq_pos ↦ by
      have hsel_nil := deferredPoolSel_of_not_nonempty f p ℱ w U S ψ φ hF
      simp only [hsel_nil, List.toFinset_nil, Finset.union_empty, ofRestrict_dom_eq_self hψ]
        at hq_pos ⊢
      refine ⟨fun hins ↦ hF ⟨q, mem_greedyCandidates_iff.mpr ⟨hqU, hins, hq_pos⟩⟩, fun i ↦ ?_⟩
      exact False.elim (Nat.not_lt_zero i.val (by simpa [hsel_nil] using i.isLt)))
    (fun U ψ hF heU _ _ ih hψ hdisj hqU hq_not hq_pos ↦ ?_) U ψ hψ hdisj hqU hq_not hq_pos
  let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
  have he_not : e ∉ ψ.dom := Finset.disjoint_left.mp hdisj heU
  have hsel := deferredPoolSel_of_nonempty f p ℱ w U S ψ φ hF
  have hrej := deferredPoolRej_of_nonempty f p ℱ w U S ψ φ hF
  by_cases heS : e ∈ S
  · have hsel_eq : deferredPoolSel f p ℱ w U S ψ φ =
        e :: deferredPoolSel f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ := by
      rw [hsel]; simp [e, heS]
    have hrej_eq : deferredPoolRej f p ℱ w U S ψ φ =
        deferredPoolRej f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ := by
      rw [hrej]; simp [e, heS]
    have hqU' : q ∈ U.erase e :=
      Finset.mem_erase.mpr ⟨fun h ↦ hq_not (by simp [h, hsel_eq]), hqU⟩
    have hq_not' : q ∉ (deferredPoolSel f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ).toFinset ∪
        deferredPoolRej f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ := fun hm ↦ hq_not (by
      simp only [hsel_eq, hrej_eq, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
        at hm ⊢; tauto)
    have hdom_eq : ψ.dom ∪ (deferredPoolSel f p ℱ w U S ψ φ).toFinset =
        (ψ.extend e (φ e)).dom ∪
          (deferredPoolSel f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ).toFinset := by
      simp only [hsel_eq, List.toFinset_cons, PartialRealization.dom_extend,
        Finset.union_insert, Finset.insert_union]
    have hext_cons := (PartialRealization.extend_consistentWith_iff he_not).mpr ⟨hψ, rfl⟩
    have hdisj' : Disjoint (U.erase e) (ψ.extend e (φ e)).dom := by
      rw [PartialRealization.dom_extend, Finset.disjoint_insert_right]
      exact ⟨Finset.notMem_erase e U, hdisj.mono_left (Finset.erase_subset e U)⟩
    have hq_pos' : 0 < condMarginal f p q (PartialRealization.ofRestrict
        ((ψ.extend e (φ e)).dom ∪
          (deferredPoolSel f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ).toFinset) φ) := by
      rwa [← hdom_eq]
    obtain ⟨hblk_ih, hdom_ih⟩ := ih (ψ.extend e (φ e)) hext_cons hdisj' hqU' hq_not' hq_pos'
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [hdom_eq]; exact hblk_ih
    · revert i; rw [hsel_eq]; intro i
      refine Fin.cases ?_ (fun j hj_ins ↦ ?_) i
      · intro hq_ins0
        simp only [List.get_eq_getElem, List.getElem_cons_zero, Fin.val_zero, List.take_zero,
          List.toFinset_nil, Finset.union_empty, ofRestrict_dom_eq_self hψ] at hq_ins0 ⊢
        let ψ_end := PartialRealization.ofRestrict
          (ψ.dom ∪ (e :: deferredPoolSel f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ).toFinset) φ
        have hq_not_end : q ∉ ψ_end.dom := by
          simp only [ψ_end, PartialRealization.dom_ofRestrict, Finset.mem_union, not_or]
          exact ⟨Finset.disjoint_left.mp hdisj hqU,
            by rw [← hsel_eq]; exact fun hm ↦ hq_not (Finset.mem_union_left _ hm)⟩
        have hcm_le := hf.condMarginal_le
          (PartialRealization.le_ofRestrict_iff.mpr ⟨Finset.subset_union_left, hψ⟩)
          (probConsistent_pos_iff.mpr
            ⟨φ, hφ, PartialRealization.ofRestrict_consistentWith_self _ φ⟩) hq_not_end
        have hq_pos_end : 0 < condMarginal f p q ψ_end := by simpa [ψ_end, hsel_eq] using hq_pos
        have hq_cand : q ∈ greedyCandidates f p ℱ U ψ :=
          mem_greedyCandidates_iff.mpr ⟨hqU, hq_ins0, hq_pos_end.trans_le hcm_le⟩
        exact (div_le_div_of_nonneg_right hcm_le (le_of_lt (hw q))).trans
          (score_le_argmaxScore (fun x ↦ condMarginal f p x ψ / w x) _ hF hq_cand)
      · simp only [Fin.val_succ, List.take_succ_cons, List.toFinset_cons, Finset.union_insert,
          ← Finset.insert_union, ← PartialRealization.dom_extend (o := φ e),
          List.get_eq_getElem, List.getElem_cons_succ] at hj_ins ⊢
        have hj_ins' : insert q ((ψ.extend e (φ e)).dom ∪ (List.take j.val
            (deferredPoolSel f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ)).toFinset) ∈ ℱ := by
          simpa only [PartialRealization.dom_extend, Finset.insert_union, Finset.union_insert]
            using hj_ins
        have hres := hdom_ih j hj_ins'
        simpa only [List.get_eq_getElem] using hres
  · have hsel_eq : deferredPoolSel f p ℱ w U S ψ φ =
        deferredPoolSel f p ℱ w (U.erase e) S ψ φ := by rw [hsel]; simp [e, heS]
    have hrej_eq : deferredPoolRej f p ℱ w U S ψ φ =
        insert e (deferredPoolRej f p ℱ w (U.erase e) S ψ φ) := by rw [hrej]; simp [e, heS]
    have hqU' : q ∈ U.erase e := Finset.mem_erase.mpr ⟨fun h ↦ hq_not (by simp [h, hrej_eq]), hqU⟩
    have hq_not' : q ∉ (deferredPoolSel f p ℱ w (U.erase e) S ψ φ).toFinset ∪
        deferredPoolRej f p ℱ w (U.erase e) S ψ φ := fun hm ↦ hq_not (by
      simp only [hsel_eq, hrej_eq, Finset.mem_union, Finset.mem_insert] at hm ⊢; tauto)
    obtain ⟨hblk_ih, hdom_ih⟩ := ih ψ hψ (hdisj.mono_left (Finset.erase_subset e U))
      hqU' hq_not' (hsel_eq ▸ hq_pos)
    refine ⟨hsel_eq.symm ▸ hblk_ih, fun i ↦ ?_⟩
    revert i; rw [hsel_eq]; intro i; exact hdom_ih i

/-- **Unconsidered-Item Blocking**: for any item `q` neither selected nor rejected by the
deferred-decision execution (`q ∉ V_fin ∪ K`) that retains positive terminal marginal utility at
`φ ∈ p.support`, adjoining `q` to the final selected set `V_fin` leaves `ℱ`. -/
theorem insert_notMem_of_notMem_selected_union_rejected [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    (ℱ : Set (Finset E)) {w : E → ℝ} (hw : ∀ e, 0 < w e) (S : Finset E)
    {φ : E → O} (hφ : φ ∈ p.support) {q : E}
    (hq_not : q ∉ (hereditaryGreedyDet f p ℱ w S).selectedSet φ ∪
      deferredRejectedSet f p ℱ w S φ)
    (hq_pos : 0 < condMarginal f p q ((hereditaryGreedyDet f p ℱ w S).finalObs φ)) :
    insert q ((hereditaryGreedyDet f p ℱ w S).selectedSet φ) ∉ ℱ := by
  have hiia := deferredPoolSel_toFinset_eq_selectedSet f p ℱ w Finset.univ S ⊥ φ
  rw [Finset.univ_inter] at hiia
  have hq_not' : q ∉ (deferredPoolSel f p ℱ w Finset.univ S ⊥ φ).toFinset ∪
      deferredPoolRej f p ℱ w Finset.univ S ⊥ φ := by rw [hiia]; exact hq_not
  have hq_pos' : 0 < condMarginal f p q (PartialRealization.ofRestrict
      ((⊥ : PartialRealization E O).dom ∪
        (deferredPoolSel f p ℱ w Finset.univ S ⊥ φ).toFinset) φ) := by
    simpa [hiia, finalObs_hereditaryGreedyDet_eq, selectedSet_hereditaryGreedyDet_eq] using hq_pos
  have h := (pool_unconsidered_blocking_and_dominance hf ℱ hw Finset.univ S hφ
    (PartialRealization.bot_consistentWith φ) (by simp) (Finset.mem_univ q) hq_not' hq_pos').1
  simpa [hiia, selectedSet_hereditaryGreedyDet_eq] using h

/-- **Unconsidered-Item Prefix Score Dominance**: if `q ∉ V_fin ∪ K` has positive terminal marginal
utility at `φ ∈ p.support` and `insert q (deferredPrefixFinset ... i.castSucc) ∈ ℱ`, then `q`'s
terminal density is bounded above by the `i`-th selected step's density. -/
theorem div_le_step_div_of_notMem_selected_union_rejected [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    (ℱ : Set (Finset E)) {w : E → ℝ} (hw : ∀ e, 0 < w e) (S : Finset E)
    {φ : E → O} (hφ : φ ∈ p.support) {q : E}
    (hq_not : q ∉ (hereditaryGreedyDet f p ℱ w S).selectedSet φ ∪
      deferredRejectedSet f p ℱ w S φ)
    (hq_pos : 0 < condMarginal f p q ((hereditaryGreedyDet f p ℱ w S).finalObs φ))
    (i : Fin (deferredSelectedList f p ℱ w S φ).length)
    (hins : insert q (deferredPrefixFinset f p ℱ w S φ i.castSucc) ∈ ℱ) :
    condMarginal f p q ((hereditaryGreedyDet f p ℱ w S).finalObs φ) / w q ≤
      condMarginal f p (deferredStepItem f p ℱ w S φ i)
        (deferredStepObs f p ℱ w S φ i.castSucc) /
      w (deferredStepItem f p ℱ w S φ i) := by
  have hiia := deferredPoolSel_toFinset_eq_selectedSet f p ℱ w Finset.univ S ⊥ φ
  rw [Finset.univ_inter] at hiia
  have hq_not' : q ∉ (deferredPoolSel f p ℱ w Finset.univ S ⊥ φ).toFinset ∪
      deferredPoolRej f p ℱ w Finset.univ S ⊥ φ := by rw [hiia]; exact hq_not
  have hq_pos' : 0 < condMarginal f p q (PartialRealization.ofRestrict
      ((⊥ : PartialRealization E O).dom ∪
        (deferredPoolSel f p ℱ w Finset.univ S ⊥ φ).toFinset) φ) := by
    simpa [hiia, finalObs_hereditaryGreedyDet_eq, selectedSet_hereditaryGreedyDet_eq] using hq_pos
  have hdom := (pool_unconsidered_blocking_and_dominance hf ℱ hw Finset.univ S hφ
    (PartialRealization.bot_consistentWith φ) (by simp) (Finset.mem_univ q) hq_not' hq_pos').2
  have hins' : insert q ((⊥ : PartialRealization E O).dom ∪
      (List.take i.val (deferredPoolSel f p ℱ w Finset.univ S ⊥ φ)).toFinset) ∈ ℱ := by
    rw [PartialRealization.dom_bot, Finset.empty_union, ← deferredPrefixFinset_castSucc]
    exact hins
  have hres := hdom i hins'
  change condMarginal f p q (PartialRealization.ofRestrict ((⊥ : PartialRealization E O).dom ∪
      (deferredPoolSel f p ℱ w Finset.univ S ⊥ φ).toFinset) φ) / w q ≤
      condMarginal f p (deferredStepItem f p ℱ w S φ i)
        (PartialRealization.ofRestrict ((⊥ : PartialRealization E O).dom ∪
          (List.take i.val (deferredPoolSel f p ℱ w Finset.univ S ⊥ φ)).toFinset) φ) /
        w (deferredStepItem f p ℱ w S φ i) at hres
  rw [deferredStepObs, deferredPrefixFinset_castSucc, finalObs_hereditaryGreedyDet_eq]
  have hL : (hereditaryGreedyDet f p ℱ w S).selectedSet φ =
      (deferredPoolSel f p ℱ w Finset.univ S ⊥ φ).toFinset := by
    rw [hiia, selectedSet_hereditaryGreedyDet_eq]
  rw [hL]
  simpa only [PartialRealization.dom_bot, Finset.empty_union] using hres

private lemma pool_step_score_antitone_nat [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    {ℱ : Set (Finset E)} (hℱ : IsLowerSet ℱ) {w : E → ℝ} (hw : ∀ e, 0 < w e)
    (U S : Finset E) {ψ : PartialRealization E O} {φ : E → O} (hφ : φ ∈ p.support)
    (hψ : ψ.ConsistentWith φ) (hdisj : Disjoint U ψ.dom) :
    ∀ (i j : ℕ) (hi : i < (deferredPoolSel f p ℱ w U S ψ φ).length)
      (hj : j < (deferredPoolSel f p ℱ w U S ψ φ).length), i ≤ j →
      condMarginal f p (deferredPoolSel f p ℱ w U S ψ φ)[j]
          (PartialRealization.ofRestrict
            (ψ.dom ∪ ((deferredPoolSel f p ℱ w U S ψ φ).take j).toFinset) φ) /
        w (deferredPoolSel f p ℱ w U S ψ φ)[j] ≤
      condMarginal f p (deferredPoolSel f p ℱ w U S ψ φ)[i]
          (PartialRealization.ofRestrict
            (ψ.dom ∪ ((deferredPoolSel f p ℱ w U S ψ φ).take i).toFinset) φ) /
        w (deferredPoolSel f p ℱ w U S ψ φ)[i] := by
  refine greedyPool_induction f p ℱ w
    (fun U ψ ↦ ∀ (_ : ψ.ConsistentWith φ) (_ : Disjoint U ψ.dom)
      (i j : ℕ) (hi : i < (deferredPoolSel f p ℱ w U S ψ φ).length)
      (hj : j < (deferredPoolSel f p ℱ w U S ψ φ).length), i ≤ j →
      condMarginal f p (deferredPoolSel f p ℱ w U S ψ φ)[j]
          (PartialRealization.ofRestrict
            (ψ.dom ∪ ((deferredPoolSel f p ℱ w U S ψ φ).take j).toFinset) φ) /
        w (deferredPoolSel f p ℱ w U S ψ φ)[j] ≤
      condMarginal f p (deferredPoolSel f p ℱ w U S ψ φ)[i]
          (PartialRealization.ofRestrict
            (ψ.dom ∪ ((deferredPoolSel f p ℱ w U S ψ φ).take i).toFinset) φ) /
        w (deferredPoolSel f p ℱ w U S ψ φ)[i])
    (fun U ψ hF _ _ i _ hi _ _ ↦ by
      have hlen : (deferredPoolSel f p ℱ w U S ψ φ).length = 0 := by
        simp [deferredPoolSel_of_not_nonempty f p ℱ w U S ψ φ hF]
      exact False.elim (Nat.not_lt_zero i (hlen ▸ hi)))
    (fun U ψ hF heU _ _ ih hψ hdisj i j hi hj hij ↦ ?_) U ψ hψ hdisj
  let e := argmaxScore (fun x ↦ condMarginal f p x ψ / w x) (greedyCandidates f p ℱ U ψ) hF
  have he_not : e ∉ ψ.dom := Finset.disjoint_left.mp hdisj heU
  have hsel := deferredPoolSel_of_nonempty f p ℱ w U S ψ φ hF
  by_cases heS : e ∈ S
  · have hsel_eq : deferredPoolSel f p ℱ w U S ψ φ =
        e :: deferredPoolSel f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ := by
      rw [hsel]; simp [e, heS]
    have hext_cons := (PartialRealization.extend_consistentWith_iff he_not).mpr ⟨hψ, rfl⟩
    have hdisj' : Disjoint (U.erase e) (ψ.extend e (φ e)).dom := by
      rw [PartialRealization.dom_extend, Finset.disjoint_insert_right]
      exact ⟨Finset.notMem_erase e U, hdisj.mono_left (Finset.erase_subset e U)⟩
    have hih := ih (ψ.extend e (φ e)) hext_cons hdisj'
    simp only [hsel_eq] at hi hj ⊢
    cases i with
    | zero =>
      cases j with
      | zero => exact le_rfl
      | succ j' =>
        let L' := deferredPoolSel f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ
        have hj' : j' < L'.length := Nat.succ_lt_succ_iff.mp hj
        let x := L'[j']
        let obs_j := PartialRealization.ofRestrict
          ((ψ.extend e (φ e)).dom ∪ (L'.take j').toFinset) φ
        obtain ⟨hx_pos, hx_memℱ, hx_not_dom⟩ :=
          deferredPool_step_info f p ℱ w (U.erase e) S hext_cons hdisj' ⟨j', hj'⟩
        have hxU : x ∈ U := Finset.erase_subset e U ((deferredPool_mem_subset f p ℱ w (U.erase e) S
          (ψ.extend e (φ e)) φ).1 (List.mem_toFinset.mpr (List.getElem_mem hj')))
        have hψ_le_obs : ψ ≤ obs_j := PartialRealization.le_ofRestrict_iff.mpr
          ⟨fun a ha ↦ Finset.mem_union_left _
            (PartialRealization.mem_dom_extend_iff.mpr (Or.inr ha)), hψ⟩
        have hcm_le := hf.condMarginal_le hψ_le_obs
          (probConsistent_pos_iff.mpr
            ⟨φ, hφ, PartialRealization.ofRestrict_consistentWith_self _ φ⟩) hx_not_dom
        have hx_ins0 : insert x ψ.dom ∈ ℱ :=
          hℱ (Finset.insert_subset_insert x (PartialRealization.dom_mono hψ_le_obs)) hx_memℱ
        have hx_cand : x ∈ greedyCandidates f p ℱ U ψ :=
          mem_greedyCandidates_iff.mpr ⟨hxU, hx_ins0, hx_pos.trans_le hcm_le⟩
        have hsc : condMarginal f p x obs_j / w x ≤ condMarginal f p e ψ / w e :=
          (div_le_div_of_nonneg_right hcm_le (le_of_lt (hw x))).trans
            (score_le_argmaxScore (fun y ↦ condMarginal f p y ψ / w y) _ hF hx_cand)
        simpa only [List.getElem_cons_zero, List.getElem_cons_succ, List.take_zero,
          List.take_succ_cons, List.toFinset_nil, List.toFinset_cons, Finset.union_empty,
          ofRestrict_dom_eq_self hψ, Finset.union_insert, ← Finset.insert_union,
          PartialRealization.dom_extend, x, obs_j, L'] using hsc
    | succ i' =>
      cases j with
      | zero => exact False.elim (Nat.not_lt_zero _ hij)
      | succ j' =>
        have hi' : i' < (deferredPoolSel f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ).length :=
          Nat.succ_lt_succ_iff.mp hi
        have hj' : j' < (deferredPoolSel f p ℱ w (U.erase e) S (ψ.extend e (φ e)) φ).length :=
          Nat.succ_lt_succ_iff.mp hj
        simpa only [List.getElem_cons_succ, List.take_succ_cons, List.toFinset_cons,
          Finset.union_insert, ← Finset.insert_union, PartialRealization.dom_extend]
          using hih i' j' hi' hj' (Nat.succ_le_succ_iff.mp hij)
  · have hsel_eq : deferredPoolSel f p ℱ w U S ψ φ =
        deferredPoolSel f p ℱ w (U.erase e) S ψ φ := by rw [hsel]; simp [e, heS]
    simp only [hsel_eq] at hi hj ⊢
    exact ih ψ hψ (hdisj.mono_left (Finset.erase_subset e U)) i j hi hj hij

private lemma pool_step_score_antitone [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    {ℱ : Set (Finset E)} (hℱ : IsLowerSet ℱ) {w : E → ℝ} (hw : ∀ e, 0 < w e)
    (U S : Finset E) {ψ : PartialRealization E O} {φ : E → O} (hφ : φ ∈ p.support)
    (hψ : ψ.ConsistentWith φ) (hdisj : Disjoint U ψ.dom) :
    Antitone (fun i : Fin (deferredPoolSel f p ℱ w U S ψ φ).length ↦
      condMarginal f p ((deferredPoolSel f p ℱ w U S ψ φ).get i)
        (PartialRealization.ofRestrict
          (ψ.dom ∪ ((deferredPoolSel f p ℱ w U S ψ φ).take i.val).toFinset) φ) /
      w ((deferredPoolSel f p ℱ w U S ψ φ).get i)) := fun i j hij ↦ by
  simpa only [List.get_eq_getElem] using
    pool_step_score_antitone_nat hf hℱ hw U S hφ hψ hdisj i.val j.val i.isLt j.isLt hij

/-- **Step-Score Antitonicity**: for a downward-closed family `ℱ`, positive weights `w`,
and `φ ∈ p.support`, the greedy density sequence along `deferredSelectedList` is antitone. -/
theorem antitone_step_score
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    {ℱ : Set (Finset E)} (hℱ : IsLowerSet ℱ) {w : E → ℝ} (hw : ∀ e, 0 < w e)
    (S : Finset E) {φ : E → O} (hφ : φ ∈ p.support) :
    Antitone (fun i : Fin (deferredSelectedList f p ℱ w S φ).length ↦
      condMarginal f p (deferredStepItem f p ℱ w S φ i)
        (deferredStepObs f p ℱ w S φ i.castSucc) /
      w (deferredStepItem f p ℱ w S φ i)) := by
  classical
  intro i j hij
  have h := pool_step_score_antitone hf hℱ hw Finset.univ S hφ
    (PartialRealization.bot_consistentWith φ) (by simp) hij
  change condMarginal f p (deferredStepItem f p ℱ w S φ j)
      (PartialRealization.ofRestrict ((⊥ : PartialRealization E O).dom ∪
        (List.take j.val (deferredPoolSel f p ℱ w Finset.univ S ⊥ φ)).toFinset) φ) /
      w (deferredStepItem f p ℱ w S φ j) ≤
      condMarginal f p (deferredStepItem f p ℱ w S φ i)
        (PartialRealization.ofRestrict ((⊥ : PartialRealization E O).dom ∪
          (List.take i.val (deferredPoolSel f p ℱ w Finset.univ S ⊥ φ)).toFinset) φ) /
        w (deferredStepItem f p ℱ w S φ i) at h
  dsimp only [deferredStepObs]
  rw [deferredPrefixFinset_castSucc, deferredPrefixFinset_castSucc]
  simpa only [PartialRealization.dom_bot, Finset.empty_union] using h

private lemma det_concat_sub_le_pos_marginals [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    (dg ds : DetPolicy E O) :
    (AdaptivePolicy.ofDet (ds.concat dg)).expectedUtility f p -
      (AdaptivePolicy.ofDet dg).expectedUtility f p ≤
    ∑ φ : E → O, (p φ).toReal *
      ∑ e ∈ (ds.selectedSet φ \ dg.selectedSet φ).filter
          (fun e ↦ 0 < condMarginal f p e (dg.finalObs φ)),
        condMarginal f p e (dg.finalObs φ) := by
  classical
  have hcomm : (AdaptivePolicy.ofDet (ds.concat dg)).expectedUtility f p =
      (AdaptivePolicy.ofDet (dg.concat ds)).expectedUtility f p := by
    simp only [AdaptivePolicy.expectedUtility_ofDet, DetPolicy.selectedSet_concat,
      Finset.union_comm]
  rw [hcomm, AdaptivePolicy.expectedUtility_ofDet, AdaptivePolicy.expectedUtility_ofDet,
    ← Finset.sum_sub_distrib]
  simp only [DetPolicy.selectedSet_concat, ← mul_sub]
  rw [← Finset.sum_fiberwise_of_maps_to (g := dg.finalObs)
      (t := Finset.univ.image dg.finalObs) (fun φ hφ ↦ Finset.mem_image_of_mem _ hφ),
    ← Finset.sum_fiberwise_of_maps_to (g := dg.finalObs)
      (t := Finset.univ.image dg.finalObs) (fun φ hφ ↦ Finset.mem_image_of_mem _ hφ)]
  refine Finset.sum_le_sum fun ψ' hψ' ↦ ?_
  rcases Finset.mem_image.mp hψ' with ⟨φ₀, _, rfl⟩
  have hfib : Finset.univ.filter (fun φ ↦ dg.finalObs φ = dg.finalObs φ₀) =
      Finset.univ.filter (fun φ ↦ (dg.finalObs φ₀).ConsistentWith φ) := by
    ext φ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [eq_comm, dg.finalObs_eq_iff_consistentWith]
  have hL : (∑ x ∈ Finset.univ.filter (fun φ ↦ dg.finalObs φ = dg.finalObs φ₀),
      (p x).toReal * (f (dg.selectedSet x ∪ ds.selectedSet x) x - f (dg.selectedSet x) x)) =
      ∑ φ : E → O, if (dg.finalObs φ₀).ConsistentWith φ then
        (p φ).toReal * (f ((dg.finalObs φ₀).dom ∪ ds.selectedSet φ) φ -
          f (dg.finalObs φ₀).dom φ) else 0 := by
    rw [← Finset.sum_filter, ← hfib]; refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hdom : dg.selectedSet x = (dg.finalObs φ₀).dom := by
      rw [← dg.dom_finalObs x, (Finset.mem_filter.mp hx).2]
    rw [hdom]
  have hR : (∑ x ∈ Finset.univ.filter (fun φ ↦ dg.finalObs φ = dg.finalObs φ₀),
      (p x).toReal * ∑ e ∈ (ds.selectedSet x \ dg.selectedSet x).filter
          (fun e ↦ 0 < condMarginal f p e (dg.finalObs x)),
        condMarginal f p e (dg.finalObs x)) =
      ∑ φ : E → O, if (dg.finalObs φ₀).ConsistentWith φ then
        (p φ).toReal * ∑ e ∈ (ds.selectedSet φ \ (dg.finalObs φ₀).dom).filter
            (fun e ↦ 0 < condMarginal f p e (dg.finalObs φ₀)),
          condMarginal f p e (dg.finalObs φ₀) else 0 := by
    rw [← Finset.sum_filter, ← hfib]; refine Finset.sum_congr rfl fun x hx ↦ ?_
    have heq := (Finset.mem_filter.mp hx).2
    have hdom : dg.selectedSet x = (dg.finalObs φ₀).dom := by rw [← dg.dom_finalObs x, heq]
    rw [heq, hdom]
  rw [hL, hR]; exact hf.sum_consistentWith_concat_sub_le (dg.finalObs φ₀) ds

/-- **Master Concatenation Bound for Bernoulli-Sampled Hereditary Greedy**: if `f` is adaptive
submodular with `0 ≤ f ∅ φ`, `0 < σ ≤ 1`, `0 ≤ A`, and for every `d_star ∈ π_star.law.support`,
`S : Finset E`, and `φ ∈ p.support` the sum of positive terminal marginals over unconsidered items
in `d_star.selectedSet φ \ (V_fin ∪ K)` is bounded by `A * GainSteps(S, φ) + B`, then
`(π_star.concat (hereditaryGreedySampled f p ℱ w σ)).expectedUtility f p ≤
(A + 1 / σ) * (hereditaryGreedySampled f p ℱ w σ).expectedUtility f p + B`. -/
theorem expectedUtility_concat_hereditaryGreedySampled_sub_le
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf : IsAdaptiveSubmodular f p)
    (h0 : ∀ φ, 0 ≤ f ∅ φ) (ℱ : Set (Finset E)) (w : E → ℝ)
    {σ A B : ℝ} (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1) (hA : 0 ≤ A)
    (π_star : AdaptivePolicy E O)
    (huncons : ∀ d_star ∈ π_star.law.support, ∀ (S : Finset E), ∀ φ ∈ p.support,
      ∑ q ∈ (by
          classical
          exact (d_star.selectedSet φ \
            ((hereditaryGreedyDet f p ℱ w S).selectedSet φ ∪
              deferredRejectedSet f p ℱ w S φ)).filter
            (fun q ↦ 0 < condMarginal f p q ((hereditaryGreedyDet f p ℱ w S).finalObs φ))),
        condMarginal f p q ((hereditaryGreedyDet f p ℱ w S).finalObs φ) ≤
      A * (∑ i : Fin (deferredSelectedList f p ℱ w S φ).length,
        condMarginal f p (deferredStepItem f p ℱ w S φ i)
          (deferredStepObs f p ℱ w S φ i.castSucc)) + B) :
    (π_star.concat (hereditaryGreedySampled f p ℱ w σ)).expectedUtility f p ≤
      (A + 1 / σ) * (hereditaryGreedySampled f p ℱ w σ).expectedUtility f p + B := by
  classical
  let πg := hereditaryGreedySampled f p ℱ w σ
  let Gain := πg.expectedUtility f p - emptyExpected f p
  have hsum_star := PMF.sum_toReal_eq_one π_star.law
  have hsum_bern := PMF.sum_toReal_eq_one (bernoulliSubsetPMF (E := E) σ)
  have hsum_p := PMF.sum_toReal_eq_one p
  let RejExp : ℝ := ∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal *
    ∑ φ : E → O, (p φ).toReal *
      ∑ e ∈ (deferredRejectedSet f p ℱ w S φ).filter
          (fun e ↦ 0 < condMarginal f p e ((hereditaryGreedyDet f p ℱ w S).finalObs φ)),
        condMarginal f p e ((hereditaryGreedyDet f p ℱ w S).finalObs φ)
  have hRej_le : RejExp ≤ ((1 - σ) / σ) * Gain := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hσ_pos]
    exact mul_rejected_le_one_sub_mul_gain hf ℱ w (le_of_lt hσ_pos) hσ_le
  have hGain_eq := expectedUtility_hereditaryGreedySampled_sub_emptyExpected f p ℱ w σ
  have hdet_ds : ∀ ds ∈ π_star.law.support, ∀ S : Finset E,
      (AdaptivePolicy.ofDet (ds.concat (hereditaryGreedyDet f p ℱ w S))).expectedUtility f p -
        (AdaptivePolicy.ofDet (hereditaryGreedyDet f p ℱ w S)).expectedUtility f p ≤
      (∑ φ : E → O, (p φ).toReal *
        ∑ e ∈ (deferredRejectedSet f p ℱ w S φ).filter
            (fun e ↦ 0 < condMarginal f p e ((hereditaryGreedyDet f p ℱ w S).finalObs φ)),
          condMarginal f p e ((hereditaryGreedyDet f p ℱ w S).finalObs φ)) +
      A * (∑ φ : E → O, (p φ).toReal *
        ∑ i : Fin (deferredSelectedList f p ℱ w S φ).length,
          condMarginal f p (deferredStepItem f p ℱ w S φ i)
            (deferredStepObs f p ℱ w S φ i.castSucc)) + B := by
    intro ds hds S
    let dg := hereditaryGreedyDet f p ℱ w S
    refine (det_concat_sub_le_pos_marginals hf dg ds).trans ?_
    have hB_eq : B = ∑ φ : E → O, (p φ).toReal * B := by rw [← Finset.sum_mul, hsum_p, one_mul]
    rw [hB_eq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun φ _ ↦ ?_
    by_cases hφ : φ ∈ p.support
    · rw [← mul_assoc, mul_comm A (p φ).toReal, mul_assoc, ← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      let P : E → Prop := fun e ↦ 0 < condMarginal f p e (dg.finalObs φ)
      let K := deferredRejectedSet f p ℱ w S φ
      have hsplit_set : (ds.selectedSet φ \ dg.selectedSet φ).filter P ⊆
          K.filter P ∪ (ds.selectedSet φ \ (dg.selectedSet φ ∪ K)).filter P := fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union] at hx ⊢
        by_cases hxK : x ∈ K
        · exact Or.inl ⟨hxK, hx.2⟩
        · exact Or.inr ⟨⟨hx.1.1, fun h ↦ h.elim hx.1.2 hxK⟩, hx.2⟩
      have hdisj_K : Disjoint (K.filter P)
          ((ds.selectedSet φ \ (dg.selectedSet φ ∪ K)).filter P) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2
          (Finset.mem_union_right _ (Finset.mem_filter.mp hx1).1)
      have hsum_sub : ∑ e ∈ (ds.selectedSet φ \ dg.selectedSet φ).filter P,
          condMarginal f p e (dg.finalObs φ) ≤
          (∑ e ∈ K.filter P, condMarginal f p e (dg.finalObs φ)) +
          ∑ q ∈ (ds.selectedSet φ \ (dg.selectedSet φ ∪ K)).filter P,
            condMarginal f p q (dg.finalObs φ) := by
        rw [← Finset.sum_union hdisj_K]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsplit_set fun x hx _ ↦ by
          rcases Finset.mem_union.mp hx with h | h <;> exact le_of_lt (Finset.mem_filter.mp h).2
      have hQ := huncons ds hds S φ hφ
      have hQ_conv : (∑ q ∈ (by
          classical
          exact (ds.selectedSet φ \ (dg.selectedSet φ ∪ K)).filter P),
          condMarginal f p q (dg.finalObs φ)) =
          ∑ q ∈ (ds.selectedSet φ \ (dg.selectedSet φ ∪ K)).filter P,
            condMarginal f p q (dg.finalObs φ) := by congr 1
      rw [hQ_conv] at hQ; linarith
    · have hz : p φ = 0 := by rwa [PMF.mem_support_iff, not_not] at hφ
      simp [hz]
  have hpol_diff : (π_star.concat πg).expectedUtility f p - πg.expectedUtility f p ≤
      RejExp + A * Gain + B := by
    have h1 : (π_star.concat πg).expectedUtility f p =
        ∑ ds : DetPolicy E O, (π_star.law ds).toReal *
          ∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal *
            (AdaptivePolicy.ofDet
              (ds.concat (hereditaryGreedyDet f p ℱ w S))).expectedUtility f p := by
      rw [AdaptivePolicy.expectedUtility_concat]
      refine Finset.sum_congr rfl fun ds _ ↦ ?_
      let f_ds : Finset E → (E → O) → ℝ := fun T φ ↦ f (ds.selectedSet φ ∪ T) φ
      have hf_ds : ∀ d₂ : DetPolicy E O,
          (AdaptivePolicy.ofDet (ds.concat d₂)).expectedUtility f p =
            (AdaptivePolicy.ofDet d₂).expectedUtility f_ds p := fun d₂ ↦ by
        simp [AdaptivePolicy.expectedUtility_ofDet, f_ds]
      simp_rw [mul_assoc, ← Finset.mul_sum, hf_ds, ← AdaptivePolicy.expectedUtility_eq_sum_ofDet,
        show πg = AdaptivePolicy.bernoulliSample σ (hereditaryGreedyDet f p ℱ w) from rfl,
        AdaptivePolicy.expectedUtility_bernoulliSample]
    have h2 : πg.expectedUtility f p =
        ∑ ds : DetPolicy E O, (π_star.law ds).toReal *
          ∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal *
            (AdaptivePolicy.ofDet (hereditaryGreedyDet f p ℱ w S)).expectedUtility f p := by
      rw [show πg = AdaptivePolicy.bernoulliSample σ (hereditaryGreedyDet f p ℱ w) from rfl,
        AdaptivePolicy.expectedUtility_bernoulliSample]
      symm; rw [← Finset.sum_mul, hsum_star, one_mul]
    have h3 : RejExp + A * Gain + B =
        ∑ ds : DetPolicy E O, (π_star.law ds).toReal * (RejExp + A * Gain + B) := by
      rw [← Finset.sum_mul, hsum_star, one_mul]
    rw [h1, h2, h3, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun ds _ ↦ ?_
    by_cases hds : ds ∈ π_star.law.support
    · rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hB_bern : B = ∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal * B := by
        rw [← Finset.sum_mul, hsum_bern, one_mul]
      rw [← Finset.sum_sub_distrib]
      have hGoalEq : RejExp + A * Gain + B = ∑ S : Finset E, (bernoulliSubsetPMF σ S).toReal *
          ((∑ φ : E → O, (p φ).toReal *
            ∑ e ∈ (deferredRejectedSet f p ℱ w S φ).filter
                (fun e ↦ 0 < condMarginal f p e ((hereditaryGreedyDet f p ℱ w S).finalObs φ)),
              condMarginal f p e ((hereditaryGreedyDet f p ℱ w S).finalObs φ)) +
          A * (∑ φ : E → O, (p φ).toReal *
            ∑ i : Fin (deferredSelectedList f p ℱ w S φ).length,
              condMarginal f p (deferredStepItem f p ℱ w S φ i)
                (deferredStepObs f p ℱ w S φ i.castSucc)) + B) := by
        dsimp only [Gain, πg] at hGain_eq ⊢
        rw [hGain_eq, Finset.mul_sum]
        conv_lhs => rw [hB_bern]
        dsimp only [RejExp]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ ↦ by ring
      rw [hGoalEq]
      refine Finset.sum_le_sum fun S _ ↦ ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (hdet_ds ds hds S) ENNReal.toReal_nonneg
    · have hz : π_star.law ds = 0 := by rwa [PMF.mem_support_iff, not_not] at hds
      simp [hz]
  have hempty_nn : 0 ≤ emptyExpected f p := emptyExpected_nonneg p h0
  have hGain_nn := sub_nonneg.mpr
    (emptyExpected_le_expectedUtility_hereditaryGreedySampled f p ℱ w σ)
  have hone_le_inv : 1 ≤ 1 / σ := by rw [le_div_iff₀ hσ_pos, one_mul]; exact hσ_le
  have hcoef : 1 + (1 - σ) / σ + A = A + 1 / σ := by field_simp; ring
  have hπg_split : πg.expectedUtility f p = emptyExpected f p + Gain := by simp [Gain]
  have h1 : (π_star.concat πg).expectedUtility f p ≤
      emptyExpected f p + (A + 1 / σ) * Gain + B := by rw [← hcoef]; linarith
  have h2 : emptyExpected f p ≤ (A + 1 / σ) * emptyExpected f p := by nlinarith
  linarith

end Bounds

end RejectedAndDominance

end AdaptiveSubmodular
