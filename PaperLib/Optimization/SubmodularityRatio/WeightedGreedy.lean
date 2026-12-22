module

public import PaperLib.Optimization.SubmodularityRatio.Greedy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Greedy Set Cover and Knapsack Maximization under Submodularity Ratio

Cost-sensitive and budget-constrained greedy trajectories and approximation guarantees for monotone
set functions under weak submodularity ($\gamma$-submodularity ratio) and global submodularity:

1. **Weighted greedy set cover**: `weightedGreedyCoverStep`, `weightedGreedyCoverSeq`,
   `weightedGreedyCoverTime`, and `weightedGreedyCoverSet`, with coverage termination
   (`weightedGreedyCoverSet_spec`), zero-time cost
   (`weightedGreedyCoverSet_cost_eq_zero_of_time_zero`), general weighted cost bound
   (`weightedGreedyCoverSet_cost_le_weighted`), uniform-cost bound
   (`weightedGreedyCoverSet_cost_le_unit`), and submodular specialization
   (`weightedGreedyCoverSet_cost_le_submodular`).
2. **Unnormalized cardinality-constrained greedy**: `greedyPoolSet_approx_of_weakSubmodular`
   extending the $(1 - e^{-\gamma})$ approximation bound to arbitrary `f ∅`.
3. **One-step overshooting threshold density greedy**: `greedyThresholdStep`, `greedyThresholdSeq`,
   `greedyThresholdTime`, `greedyThresholdSet`, and `greedyThresholdSet_approx`.
4. **Singleton-augmented and 3-subset partial-enumeration knapsack greedy**: `greedyBudgetPrefix`,
   `greedyBudgetAugSet` (`greedyBudgetAugSet_feasible`, `greedyBudgetAugSet_approx`), and
   `greedySeedGreedySet`, `greedyKnapsackEnumSet` (`greedyKnapsackEnumSet_feasible`,
   `greedyKnapsackEnumSet_approx`).

## Main declarations

* `Optimization.weightedGreedyCoverStep`, `Optimization.weightedGreedyCoverSeq`,
  `Optimization.weightedGreedyCoverTime`, `Optimization.weightedGreedyCoverSet`,
  `Optimization.weightedGreedyCoverSet_spec`,
  `Optimization.weightedGreedyCoverSet_cost_eq_zero_of_time_zero`,
  `Optimization.weightedGreedyCoverSet_cost_le_weighted`,
  `Optimization.weightedGreedyCoverSet_cost_le_unit`,
  `Optimization.weightedGreedyCoverSet_cost_le_submodular`.
* `Optimization.greedyPoolSet_approx_of_weakSubmodular`.
* `Optimization.greedyThresholdStep`, `Optimization.greedyThresholdSeq`,
  `Optimization.greedyThresholdTime`, `Optimization.greedyThresholdSet`,
  `Optimization.greedyThresholdSet_approx`.
* `Optimization.greedyBudgetPrefix`, `Optimization.greedyBudgetAugSet`,
  `Optimization.greedyBudgetAugSet_feasible`, `Optimization.greedyBudgetAugSet_approx`.
* `Optimization.greedySeedGreedyCandidates`, `Optimization.greedySeedGreedyStep`,
  `Optimization.greedySeedGreedySeq`, `Optimization.greedySeedGreedySet`,
  `Optimization.greedyKnapsackSeeds`, `Optimization.greedyKnapsackEnumSet`,
  `Optimization.greedyKnapsackEnumSet_feasible`, `Optimization.greedyKnapsackEnumSet_approx`.

## References

* Jayanth Bhargav, Mahsa Ghasemi, Shreyas Sundaram, *Submodular Information Selection for
  Hypothesis Testing with Misclassification Penalties*, arXiv:2405.10930 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

section Helpers

private lemma approx_of_le {E : Type*} {f : Finset E → ℝ} (hf : Monotone f) {γ : ℝ}
    {S_opt S : Finset E} (h : f S_opt ≤ f S) :
    (1 - Real.exp (-γ)) * f S_opt + Real.exp (-γ) * f ∅ ≤ f S := by
  have h0 : 0 ≤ f S_opt - f ∅ := sub_nonneg.mpr (hf (Finset.empty_subset S_opt))
  have hexp : 0 ≤ Real.exp (-γ) := (Real.exp_pos _).le
  nlinarith

variable {E : Type*} [DecidableEq E]

private lemma exists_stop_of_insert_step (D : Finset E) (seq : ℕ → Finset E)
    (h0 : seq 0 = ∅) (hsub : ∀ t, seq t ⊆ D) (P : Finset E → Prop)
    (hstep : ∀ t, P (seq t) → ∃ m ∈ D \ seq t, seq (t + 1) = insert m (seq t)) :
    ∃ t : ℕ, t ≤ D.card ∧ ¬ P (seq t) := by
  by_contra hno
  have hact : ∀ t ≤ D.card, P (seq t) := fun t ht ↦ by by_contra hnot; exact hno ⟨t, ht, hnot⟩
  have hcard : ∀ t ≤ D.card + 1, (seq t).card = t := fun t ht ↦ by
    induction t with
    | zero => rw [h0, Finset.card_empty]
    | succ k ih =>
      have hk := Nat.le_of_succ_le_succ ht
      obtain ⟨m, hm, heq⟩ := hstep k (hact k hk)
      rw [heq, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hm).2, ih (Nat.le_succ_of_le hk)]
  linarith [hcard (D.card + 1) le_rfl, Finset.card_le_card (hsub (D.card + 1))]

private lemma weakSubmodular_of_isSubmodular {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f) :
    ∀ L S : Finset E, Disjoint L S →
      1 * contractSetFn f L S ≤ ∑ x ∈ S, marginalReturn f x L := by
  intro L S _; rw [one_mul]
  refine (submodular_le_sum_singleton (contractSetFn_empty_right f L) (hf.contractSetFn L)
    S).trans_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [contractSetFn_def, marginalReturn_def, Finset.singleton_union]

private lemma density_step_exp_contraction {f : Finset E → ℝ} (hf_mono : Monotone f) {γ : ℝ}
    (hγ : 0 ≤ γ)
    (hsub : ∀ L S : Finset E, Disjoint L S →
      γ * contractSetFn f L S ≤ ∑ x ∈ S, marginalReturn f x L)
    {c : E → ℝ} {S_opt G : Finset E} {m : E} {K_rem : ℝ}
    (hc : ∀ x ∈ S_opt \ G, 0 < c x) (hm_pos : 0 < c m)
    (hm_max : ∀ x ∈ S_opt \ G, (f (insert x G) - f G) / c x ≤ (f (insert m G) - f G) / c m)
    (hK_pos : 0 < K_rem) (hR_cost : ∑ x ∈ S_opt \ G, c x ≤ K_rem) (hfg : f G ≤ f S_opt) :
    f S_opt - f (insert m G) ≤ Real.exp (-γ * c m / K_rem) * (f S_opt - f G) := by
  let R := S_opt \ G
  have hS_le : f S_opt - f G ≤ contractSetFn f G R := by
    rw [contractSetFn_def]
    refine sub_le_sub_right (hf_mono fun x hx ↦ ?_) (f G)
    by_cases hxG : x ∈ G
    · exact Finset.mem_union_right _ hxG
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxG⟩)
  have hweak := (mul_le_mul_of_nonneg_left hS_le hγ).trans (hsub G R Finset.disjoint_sdiff)
  have hgain_nonneg := div_nonneg (sub_nonneg.mpr (hf_mono (Finset.subset_insert m G))) hm_pos.le
  have hsum_le : ∑ x ∈ R, marginalReturn f x G ≤ K_rem * ((f (insert m G) - f G) / c m) := by
    calc
      ∑ x ∈ R, marginalReturn f x G ≤ ∑ x ∈ R, c x * ((f (insert m G) - f G) / c m) := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hcx := hc x hx; rw [marginalReturn_def]
        have hmul := mul_le_mul_of_nonneg_left (hm_max x hx) hcx.le
        rwa [mul_comm (c x), div_mul_cancel₀ _ hcx.ne'] at hmul
      _ = (∑ x ∈ R, c x) * ((f (insert m G) - f G) / c m) := (Finset.sum_mul R c _).symm
      _ ≤ K_rem * ((f (insert m G) - f G) / c m) := mul_le_mul_of_nonneg_right hR_cost hgain_nonneg
  have hmul_cm : γ * c m * (f S_opt - f G) ≤ K_rem * (f (insert m G) - f G) := by
    have h1 := mul_le_mul_of_nonneg_right (hweak.trans hsum_le) hm_pos.le
    rw [mul_assoc K_rem, div_mul_cancel₀ _ hm_pos.ne'] at h1; linarith
  have hstep_gain : γ * c m / K_rem * (f S_opt - f G) ≤ f (insert m G) - f G := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK_pos]; linarith
  have hexp : 1 - γ * c m / K_rem ≤ Real.exp (-γ * c m / K_rem) := by
    have hadd := Real.add_one_le_exp (-γ * c m / K_rem); rw [neg_mul, neg_div] at hadd ⊢; linarith
  exact (show f S_opt - f (insert m G) ≤ (1 - γ * c m / K_rem) * (f S_opt - f G) by linarith).trans
    (mul_le_mul_of_nonneg_right hexp (sub_nonneg.mpr hfg))

private lemma density_step_exp_accum {f : Finset E → ℝ} (hf_mono : Monotone f) {γ : ℝ}
    (hγ : 0 ≤ γ)
    (hsub : ∀ L S : Finset E, Disjoint L S →
      γ * contractSetFn f L S ≤ ∑ x ∈ S, marginalReturn f x L)
    {c : E → ℝ} {S_opt G : Finset E} {m : E} {K_rem W₀ P : ℝ}
    (hc : ∀ x ∈ S_opt \ G, 0 < c x) (hm_pos : 0 < c m) (hm_not : m ∉ G)
    (hm_max : ∀ x ∈ S_opt \ G, (f (insert x G) - f G) / c x ≤ (f (insert m G) - f G) / c m)
    (hK_pos : 0 < K_rem) (hR_cost : ∑ x ∈ S_opt \ G, c x ≤ K_rem) (hfg : f G ≤ f S_opt)
    (hih : f S_opt - f G ≤ Real.exp (-γ * (∑ i ∈ G, c i - W₀) / K_rem) * P) :
    f S_opt - f (insert m G) ≤ Real.exp (-γ * (∑ i ∈ insert m G, c i - W₀) / K_rem) * P := by
  have hstep := density_step_exp_contraction hf_mono hγ hsub hc hm_pos hm_max hK_pos hR_cost hfg
  refine hstep.trans ((mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le).trans_eq ?_)
  rw [← mul_assoc, ← Real.exp_add, Finset.sum_insert hm_not]; congr 2; ring

end Helpers

/-! ### Weighted greedy set cover -/

section WeightedGreedyCover
variable {E : Type*} [DecidableEq E]

/-- One step of weighted greedy set cover over `D` with objective `z` and costs `c`. -/
noncomputable def weightedGreedyCoverStep (z : Finset E → ℝ) (c : E → ℝ)
    (D S : Finset E) : Finset E :=
  @ite (Finset E) (z S < z D) (Classical.propDecidable _)
    (if h : (D \ S).Nonempty then
      insert (Classical.choose
        (Finset.exists_max_image (D \ S) (fun x ↦ (z (insert x S) - z S) / c x) h)) S
    else S) S

/-- When `z S < z D` and `(D \ S).Nonempty`, `weightedGreedyCoverStep` inserts a density
maximizer. -/
theorem exists_mem_weightedGreedyCoverStep {z : Finset E → ℝ} {c : E → ℝ} {D S : Finset E}
    (hz : z S < z D) (hD : (D \ S).Nonempty) :
    ∃ m ∈ D \ S, weightedGreedyCoverStep z c D S = insert m S ∧
      ∀ y ∈ D \ S, (z (insert y S) - z S) / c y ≤ (z (insert m S) - z S) / c m := by
  classical
  let hmax := Finset.exists_max_image (D \ S) (fun x ↦ (z (insert x S) - z S) / c x) hD
  refine ⟨Classical.choose hmax, (Classical.choose_spec hmax).1, ?_, (Classical.choose_spec hmax).2⟩
  rw [weightedGreedyCoverStep]; split_ifs; rfl

/-- When `¬ (z S < z D ∧ (D \ S).Nonempty)`, `weightedGreedyCoverStep` leaves `S` unchanged. -/
theorem weightedGreedyCoverStep_of_not {z : Finset E → ℝ} (c : E → ℝ) {D S : Finset E}
    (h : ¬ (z S < z D ∧ (D \ S).Nonempty)) : weightedGreedyCoverStep z c D S = S := by
  classical
  rw [weightedGreedyCoverStep]; split_ifs with hz hD
  · exact False.elim (h ⟨hz, hD⟩)
  · rfl
  · rfl

/-- Every step `weightedGreedyCoverStep z c D S` contains `S`. -/
theorem subset_weightedGreedyCoverStep (z : Finset E → ℝ) (c : E → ℝ) (D S : Finset E) :
    S ⊆ weightedGreedyCoverStep z c D S := by
  by_cases h : z S < z D ∧ (D \ S).Nonempty
  · obtain ⟨m, _, heq, _⟩ := exists_mem_weightedGreedyCoverStep h.1 h.2
    rw [heq]; exact Finset.subset_insert m S
  · rw [weightedGreedyCoverStep_of_not c h]

/-- If `S ⊆ D`, then `weightedGreedyCoverStep z c D S ⊆ D`. -/
theorem weightedGreedyCoverStep_subset (z : Finset E → ℝ) (c : E → ℝ) {D S : Finset E}
    (hSD : S ⊆ D) : weightedGreedyCoverStep z c D S ⊆ D := by
  by_cases h : z S < z D ∧ (D \ S).Nonempty
  · obtain ⟨m, hm, heq, _⟩ := exists_mem_weightedGreedyCoverStep h.1 h.2
    rw [heq]; exact Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hm).1, hSD⟩
  · rw [weightedGreedyCoverStep_of_not c h]; exact hSD

/-- One step of `weightedGreedyCoverStep` increases cardinality by at most `1`. -/
theorem card_weightedGreedyCoverStep_le (z : Finset E → ℝ) (c : E → ℝ) (D S : Finset E) :
    (weightedGreedyCoverStep z c D S).card ≤ S.card + 1 := by
  by_cases h : z S < z D ∧ (D \ S).Nonempty
  · obtain ⟨m, _, heq, _⟩ := exists_mem_weightedGreedyCoverStep h.1 h.2
    rw [heq]; exact Finset.card_insert_le m S
  · rw [weightedGreedyCoverStep_of_not c h]; exact Nat.le_succ S.card

/-- Iterated weighted greedy set cover sequence starting from `∅`. -/
noncomputable def weightedGreedyCoverSeq (z : Finset E → ℝ) (c : E → ℝ) (D : Finset E) :
    ℕ → Finset E
  | 0 => ∅
  | t + 1 => weightedGreedyCoverStep z c D (weightedGreedyCoverSeq z c D t)

@[simp, grind =]
theorem weightedGreedyCoverSeq_zero (z : Finset E → ℝ) (c : E → ℝ) (D : Finset E) :
    weightedGreedyCoverSeq z c D 0 = ∅ := rfl

/-- Step recurrence unfolding `weightedGreedyCoverSeq z c D (t + 1)`. -/
theorem weightedGreedyCoverSeq_succ (z : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (t : ℕ) :
    weightedGreedyCoverSeq z c D (t + 1) =
      weightedGreedyCoverStep z c D (weightedGreedyCoverSeq z c D t) := rfl

/-- Every iterate `weightedGreedyCoverSeq z c D t` is a subset of `D`. -/
theorem weightedGreedyCoverSeq_subset (z : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (t : ℕ) :
    weightedGreedyCoverSeq z c D t ⊆ D := by
  induction t with
  | zero => exact Finset.empty_subset D
  | succ _ ih => exact weightedGreedyCoverStep_subset z c ih

/-- The weighted greedy cover sequence `weightedGreedyCoverSeq z c D` is monotone under
inclusion. -/
theorem weightedGreedyCoverSeq_mono (z : Finset E → ℝ) (c : E → ℝ) (D : Finset E) :
    Monotone (weightedGreedyCoverSeq z c D) :=
  monotone_nat_of_le_succ fun t ↦
    subset_weightedGreedyCoverStep z c D (weightedGreedyCoverSeq z c D t)

/-- After `t` steps, `weightedGreedyCoverSeq z c D t` has cardinality at most `t`. -/
theorem card_weightedGreedyCoverSeq_le (z : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (t : ℕ) :
    (weightedGreedyCoverSeq z c D t).card ≤ t := by
  induction t with
  | zero => simp
  | succ k ih =>
    exact (card_weightedGreedyCoverStep_le z c D (weightedGreedyCoverSeq z c D k)).trans (by omega)

/-- Stopping time of weighted greedy set cover: least `t ≤ D.card` with `z (seq t) = z D`. -/
noncomputable def weightedGreedyCoverTime (z : Finset E → ℝ) (c : E → ℝ) (D : Finset E) : ℕ :=
  @dite ℕ (∃ t : ℕ, t ≤ D.card ∧ z (weightedGreedyCoverSeq z c D t) = z D)
    (Classical.propDecidable _)
    (fun h ↦ @Nat.find (fun t ↦ t ≤ D.card ∧ z (weightedGreedyCoverSeq z c D t) = z D)
      (Classical.decPred _) h) (fun _ ↦ D.card)

/-- The stopping time `weightedGreedyCoverTime z c D` is always at most `D.card`. -/
theorem weightedGreedyCoverTime_le_card (z : Finset E → ℝ) (c : E → ℝ) (D : Finset E) :
    weightedGreedyCoverTime z c D ≤ D.card := by
  classical
  rw [weightedGreedyCoverTime]; split_ifs with h
  · exact (@Nat.find_spec (fun t ↦ t ≤ D.card ∧ z (weightedGreedyCoverSeq z c D t) = z D)
      (Classical.decPred _) h).1
  · exact le_rfl

@[simp, grind =]
theorem weightedGreedyCoverTime_empty (z : Finset E → ℝ) (c : E → ℝ) :
    weightedGreedyCoverTime z c ∅ = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using weightedGreedyCoverTime_le_card z c ∅)

/-- Output subset `weightedGreedyCoverSeq z c D (weightedGreedyCoverTime z c D)` of weighted greedy
set cover. -/
noncomputable def weightedGreedyCoverSet (z : Finset E → ℝ) (c : E → ℝ) (D : Finset E) :
    Finset E :=
  weightedGreedyCoverSeq z c D (weightedGreedyCoverTime z c D)

/-- The output `weightedGreedyCoverSet z c D` is a subset of `D`. -/
theorem weightedGreedyCoverSet_subset (z : Finset E → ℝ) (c : E → ℝ) (D : Finset E) :
    weightedGreedyCoverSet z c D ⊆ D :=
  weightedGreedyCoverSeq_subset z c D (weightedGreedyCoverTime z c D)

@[simp, grind =]
theorem weightedGreedyCoverSet_empty (z : Finset E → ℝ) (c : E → ℝ) :
    weightedGreedyCoverSet z c ∅ = ∅ := by
  simp [weightedGreedyCoverSet]

private lemma exists_cover_time_of_monotone {z : Finset E → ℝ} (hz : Monotone z) (c : E → ℝ)
    (D : Finset E) : ∃ t : ℕ, t ≤ D.card ∧ z (weightedGreedyCoverSeq z c D t) = z D := by
  simpa only [not_ne_iff] using exists_stop_of_insert_step D (weightedGreedyCoverSeq z c D) rfl
    (weightedGreedyCoverSeq_subset z c D) (fun S ↦ z S ≠ z D) fun t hne ↦ by
      have hlt := lt_of_le_of_ne (hz (weightedGreedyCoverSeq_subset z c D t)) hne
      have hDs : (D \ weightedGreedyCoverSeq z c D t).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp; linarith [hz (Finset.sdiff_eq_empty_iff_subset.mp hemp)]
      obtain ⟨m, hm, heq, _⟩ := exists_mem_weightedGreedyCoverStep (c := c) hlt hDs
      exact ⟨m, hm, heq⟩

/-- **Termination and Coverage Guarantee**: for monotone `z`, weighted greedy set cover terminates
in at most `D.card` steps with `z (weightedGreedyCoverSet z c D) = z D`. -/
theorem weightedGreedyCoverSet_spec {z : Finset E → ℝ} (hz : Monotone z) (c : E → ℝ)
    (D : Finset E) : z (weightedGreedyCoverSet z c D) = z D := by
  classical
  have hex := exists_cover_time_of_monotone hz c D
  rw [weightedGreedyCoverSet, weightedGreedyCoverTime, dite_eq_left_of_eq_true (eq_true hex)]
  exact (@Nat.find_spec (fun t ↦ t ≤ D.card ∧ z (weightedGreedyCoverSeq z c D t) = z D)
    (Classical.decPred _) hex).2

private lemma weightedGreedyCoverSeq_lt_of_lt_time {z : Finset E → ℝ} (hz : Monotone z)
    (c : E → ℝ) (D : Finset E) {t : ℕ} (ht : t < weightedGreedyCoverTime z c D) :
    z (weightedGreedyCoverSeq z c D t) < z D := by
  classical
  have hex := exists_cover_time_of_monotone hz c D
  have ht_le := le_trans (Nat.le_of_lt ht) (weightedGreedyCoverTime_le_card z c D)
  have ht' : t < @Nat.find (fun k ↦ k ≤ D.card ∧ z (weightedGreedyCoverSeq z c D k) = z D)
      (Classical.decPred _) hex := by
    simpa only [weightedGreedyCoverTime, dite_eq_left_of_eq_true (eq_true hex)] using ht
  exact lt_of_le_of_ne (hz (weightedGreedyCoverSeq_subset z c D t)) fun heq ↦
    (@Nat.find_min (fun k ↦ k ≤ D.card ∧ z (weightedGreedyCoverSeq z c D k) = z D)
      (Classical.decPred _) hex t ht') ⟨ht_le, heq⟩

/-- When `weightedGreedyCoverTime z c D = 0`, the cover output is `∅` and its total cost is
`0`. -/
theorem weightedGreedyCoverSet_cost_eq_zero_of_time_zero (z : Finset E → ℝ) (c : E → ℝ)
    (D : Finset E) (hT : weightedGreedyCoverTime z c D = 0) :
    weightedGreedyCoverSet z c D = ∅ ∧ ∑ i ∈ weightedGreedyCoverSet z c D, c i = 0 := by
  rw [weightedGreedyCoverSet, hT, weightedGreedyCoverSeq_zero]; simp

private lemma weightedGreedyCover_step_cost_le {z : Finset E → ℝ} (hz : Monotone z) {γ : ℝ}
    (hγ : 0 < γ)
    (hsub : ∀ L S : Finset E, Disjoint L S →
      γ * contractSetFn z L S ≤ ∑ x ∈ S, marginalReturn z x L)
    {c : E → ℝ} {D : Finset E} (hc : ∀ i ∈ D, 0 < c i) {S_opt : Finset E} (hS_sub : S_opt ⊆ D)
    (hS_eq : z S_opt = z D) {t : ℕ} (ht : t < weightedGreedyCoverTime z c D) :
    ∑ i ∈ weightedGreedyCoverSeq z c D (t + 1), c i -
        ∑ i ∈ weightedGreedyCoverSeq z c D t, c i ≤
      ((∑ i ∈ S_opt, c i) / γ) *
        (((z D - z (weightedGreedyCoverSeq z c D t)) -
            (z D - z (weightedGreedyCoverSeq z c D (t + 1)))) /
          (z D - z (weightedGreedyCoverSeq z c D t))) := by
  let seq := weightedGreedyCoverSeq z c D
  let Δ : ℕ → ℝ := fun k ↦ z D - z (seq k)
  have hzt := weightedGreedyCoverSeq_lt_of_lt_time hz c D ht
  have hΔt_pos : 0 < Δ t := sub_pos.mpr hzt
  have hDs : (D \ seq t).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp; linarith [hz (Finset.sdiff_eq_empty_iff_subset.mp hemp)]
  obtain ⟨m, hm_mem, hm_eq, hm_max⟩ := exists_mem_weightedGreedyCoverStep (c := c) hzt hDs
  have hcm_pos := hc m (Finset.mem_sdiff.mp hm_mem).1
  let R := S_opt \ seq t
  have hΔt_le : Δ t ≤ contractSetFn z (seq t) R := by
    rw [contractSetFn_def]
    have hle := sub_le_sub_right (hz (fun x hx ↦ by
      by_cases hx' : x ∈ seq t
      · exact Finset.mem_union_right _ hx'
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx'⟩) : S_opt ⊆ R ∪ seq t))
      (z (seq t))
    rwa [hS_eq] at hle
  have hweak :=
    (mul_le_mul_of_nonneg_left hΔt_le hγ.le).trans (hsub (seq t) R Finset.disjoint_sdiff)
  have hgain_nonneg : 0 ≤ (Δ t - Δ (t + 1)) / c m :=
    div_nonneg (by dsimp [Δ]; linarith [hz (weightedGreedyCoverSeq_mono z c D (Nat.le_succ t))])
      hcm_pos.le
  have hstep_eq : z (insert m (seq t)) - z (seq t) = Δ t - Δ (t + 1) := by
    dsimp [Δ, seq]; rw [weightedGreedyCoverSeq_succ, hm_eq]; ring
  have hsum_le : ∑ x ∈ R, marginalReturn z x (seq t) ≤
      (∑ i ∈ S_opt, c i) * ((Δ t - Δ (t + 1)) / c m) := by
    calc
      ∑ x ∈ R, marginalReturn z x (seq t) ≤ ∑ x ∈ R, c x * ((Δ t - Δ (t + 1)) / c m) := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hcx := hc x (hS_sub (Finset.mem_sdiff.mp hx).1); rw [marginalReturn_def]
        have hmul := mul_le_mul_of_nonneg_left
          (hm_max x (Finset.sdiff_subset_sdiff hS_sub subset_rfl hx)) hcx.le
        rwa [mul_comm (c x), div_mul_cancel₀ _ hcx.ne', hstep_eq] at hmul
      _ = (∑ x ∈ R, c x) * ((Δ t - Δ (t + 1)) / c m) := (Finset.sum_mul R c _).symm
      _ ≤ (∑ i ∈ S_opt, c i) * ((Δ t - Δ (t + 1)) / c m) := mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun i hi _ ↦ (hc i (hS_sub hi)).le) hgain_nonneg
  have hmul_cm : c m * (γ * Δ t) ≤ (∑ i ∈ S_opt, c i) * (Δ t - Δ (t + 1)) := by
    have h1 := mul_le_mul_of_nonneg_right (hweak.trans hsum_le) hcm_pos.le
    rw [mul_assoc (∑ i ∈ S_opt, c i), div_mul_cancel₀ _ hcm_pos.ne'] at h1; linarith
  change ∑ i ∈ weightedGreedyCoverSeq z c D (t + 1), c i - ∑ i ∈ seq t, c i ≤
    ((∑ i ∈ S_opt, c i) / γ) * ((Δ t - Δ (t + 1)) / Δ t)
  rw [weightedGreedyCoverSeq_succ, hm_eq, Finset.sum_insert (Finset.mem_sdiff.mp hm_mem).2,
    add_sub_cancel_right, div_mul_div_comm, le_div_iff₀ (mul_pos hγ hΔt_pos)]
  exact hmul_cm

private lemma weightedGreedyCover_cost_prefix_le {z : Finset E → ℝ} (hz : Monotone z) {γ : ℝ}
    (hγ : 0 < γ)
    (hsub : ∀ L S : Finset E, Disjoint L S →
      γ * contractSetFn z L S ≤ ∑ x ∈ S, marginalReturn z x L)
    {c : E → ℝ} {D : Finset E} (hc : ∀ i ∈ D, 0 < c i)
    (hT : 0 < weightedGreedyCoverTime z c D) {S_opt : Finset E} (hS_sub : S_opt ⊆ D)
    (hS_eq : z S_opt = z D) :
    ∑ i ∈ weightedGreedyCoverSet z c D, c i ≤
      ((∑ i ∈ S_opt, c i) / γ) * Real.log ((z D - z ∅) /
        (z D - z (weightedGreedyCoverSeq z c D (weightedGreedyCoverTime z c D - 1)))) +
      (∑ i ∈ weightedGreedyCoverSeq z c D (weightedGreedyCoverTime z c D), c i -
        ∑ i ∈ weightedGreedyCoverSeq z c D (weightedGreedyCoverTime z c D - 1), c i) := by
  let T := weightedGreedyCoverTime z c D
  let seq := weightedGreedyCoverSeq z c D
  let Δ : ℕ → ℝ := fun k ↦ z D - z (seq k)
  have hTm1 : T - 1 < T := Nat.sub_lt hT zero_lt_one
  have hΔ_pos : ∀ k < T, 0 < Δ k := fun k hk ↦
    sub_pos.mpr (weightedGreedyCoverSeq_lt_of_lt_time hz c D hk)
  have hstep : ∑ t ∈ Finset.range (T - 1), (∑ i ∈ seq (t + 1), c i - ∑ i ∈ seq t, c i) ≤
      ((∑ i ∈ S_opt, c i) / γ) * ∑ t ∈ Finset.range (T - 1), (Δ t - Δ (t + 1)) / Δ t := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht ↦
      weightedGreedyCover_step_cost_le hz hγ hsub hc hS_sub hS_eq
        ((Finset.mem_range.mp ht).trans hTm1)
  have hlog_sum : ∑ t ∈ Finset.range (T - 1), (Δ t - Δ (t + 1)) / Δ t ≤
      Real.log (Δ 0 / Δ (T - 1)) := by
    calc
      ∑ t ∈ Finset.range (T - 1), (Δ t - Δ (t + 1)) / Δ t
          ≤ ∑ t ∈ Finset.range (T - 1), (Real.log (Δ t) - Real.log (Δ (t + 1))) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have hΔt := hΔ_pos t (by have := Finset.mem_range.mp ht; omega)
            have hΔt1 := hΔ_pos (t + 1) (by have := Finset.mem_range.mp ht; omega)
            have hlog := Real.log_le_sub_one_of_pos (div_pos hΔt1 hΔt)
            rw [Real.log_div hΔt1.ne' hΔt.ne'] at hlog
            have hdiv : (Δ t - Δ (t + 1)) / Δ t = 1 - Δ (t + 1) / Δ t := by
              field_simp [hΔt.ne']
            linarith
      _ = Real.log (Δ 0) - Real.log (Δ (T - 1)) :=
            Finset.sum_range_sub' (fun t ↦ Real.log (Δ t)) (T - 1)
      _ = Real.log (Δ 0 / Δ (T - 1)) :=
            (Real.log_div (hΔ_pos 0 hT).ne' (hΔ_pos (T - 1) hTm1).ne').symm
  have hpref := hstep.trans (mul_le_mul_of_nonneg_left hlog_sum
    (div_nonneg (Finset.sum_nonneg fun i hi ↦ (hc i (hS_sub hi)).le) hγ.le))
  have htel : ∑ i ∈ weightedGreedyCoverSet z c D, c i =
      ∑ t ∈ Finset.range T, (∑ i ∈ seq (t + 1), c i - ∑ i ∈ seq t, c i) := by
    rw [Finset.sum_range_sub (fun t ↦ ∑ i ∈ seq t, c i) T]
    simp [seq, T, weightedGreedyCoverSet]
  have hT_eq : T = (T - 1) + 1 := (Nat.sub_add_cancel hT).symm
  rw [htel, hT_eq, Finset.sum_range_succ, ← hT_eq]
  exact add_le_add hpref le_rfl

/-- **Weighted Greedy Set Cover Cost Guarantee**: under monotonicity, weak submodularity with
`0 < γ`, positive element costs on `D`, and positive cover time
`0 < weightedGreedyCoverTime z c D`, any cover `S_opt ⊆ D` with `z S_opt = z D` satisfies
`c(S_G) ≤ (1 / γ) * (1 + log((z D - z ∅) / (z D - z(S_{T-1})))) * c(S_opt)`. -/
theorem weightedGreedyCoverSet_cost_le_weighted {z : Finset E → ℝ} (hz : Monotone z) {γ : ℝ}
    (hγ : 0 < γ)
    (hsub : ∀ L S : Finset E, Disjoint L S →
      γ * contractSetFn z L S ≤ ∑ x ∈ S, marginalReturn z x L)
    {c : E → ℝ} {D : Finset E} (hc : ∀ i ∈ D, 0 < c i)
    (hT : 0 < weightedGreedyCoverTime z c D) {S_opt : Finset E} (hS_sub : S_opt ⊆ D)
    (hS_eq : z S_opt = z D) :
    ∑ i ∈ weightedGreedyCoverSet z c D, c i ≤
      (1 / γ) * (1 + Real.log ((z D - z ∅) /
        (z D - z (weightedGreedyCoverSeq z c D (weightedGreedyCoverTime z c D - 1))))) *
        (∑ i ∈ S_opt, c i) := by
  let T := weightedGreedyCoverTime z c D
  let seq := weightedGreedyCoverSeq z c D
  have hTm1 : T - 1 < T := Nat.sub_lt hT zero_lt_one
  have hlast : ∑ i ∈ seq T, c i - ∑ i ∈ seq (T - 1), c i ≤ (∑ i ∈ S_opt, c i) / γ := by
    have hstep := weightedGreedyCover_step_cost_le hz hγ hsub hc hS_sub hS_eq hTm1
    have hseq_eq : seq T = weightedGreedyCoverSeq z c D ((T - 1) + 1) := by
      change weightedGreedyCoverSeq z c D T = weightedGreedyCoverSeq z c D ((T - 1) + 1)
      rw [Nat.sub_add_cancel hT]
    have hΔTm1_pos := sub_pos.mpr (weightedGreedyCoverSeq_lt_of_lt_time hz c D hTm1)
    have hΔT_zero : z D - z (seq T) = 0 := by
      dsimp [seq, T]; rw [← weightedGreedyCoverSet, weightedGreedyCoverSet_spec hz c D, sub_self]
    rw [← hseq_eq, hΔT_zero, sub_zero, div_self hΔTm1_pos.ne', mul_one] at hstep
    simpa [hseq_eq] using hstep
  have hpref := weightedGreedyCover_cost_prefix_le hz hγ hsub hc hT hS_sub hS_eq
  linarith [show (1 / γ) * (1 + Real.log ((z D - z ∅) / (z D - z (seq (T - 1))))) *
      (∑ i ∈ S_opt, c i) =
    ((∑ i ∈ S_opt, c i) / γ) * Real.log ((z D - z ∅) / (z D - z (seq (T - 1)))) +
      (∑ i ∈ S_opt, c i) / γ by ring]

/-- **Uniform-Cost Greedy Set Cover Guarantee**: when all elements in `D` have identical positive
cost `c₀`, the final step needs no `1 / γ` factor, tightening the bound to
`(1 + (1 / γ) * log((z D - z ∅) / (z D - z(S_{T-1})))) * c(S_opt)`. -/
theorem weightedGreedyCoverSet_cost_le_unit {z : Finset E → ℝ} (hz : Monotone z) {γ : ℝ}
    (hγ : 0 < γ)
    (hsub : ∀ L S : Finset E, Disjoint L S →
      γ * contractSetFn z L S ≤ ∑ x ∈ S, marginalReturn z x L)
    {c : E → ℝ} {D : Finset E} {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : ∀ i ∈ D, c i = c₀)
    (hT : 0 < weightedGreedyCoverTime z c D) {S_opt : Finset E} (hS_sub : S_opt ⊆ D)
    (hS_eq : z S_opt = z D) :
    ∑ i ∈ weightedGreedyCoverSet z c D, c i ≤
      (1 + (1 / γ) * Real.log ((z D - z ∅) /
        (z D - z (weightedGreedyCoverSeq z c D (weightedGreedyCoverTime z c D - 1))))) *
        (∑ i ∈ S_opt, c i) := by
  let T := weightedGreedyCoverTime z c D
  let seq := weightedGreedyCoverSeq z c D
  have hc_pos : ∀ i ∈ D, 0 < c i := fun i hi ↦ (hc i hi).symm ▸ hc₀
  have hS_ne : S_opt.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]; intro hemp
    have hz0 := weightedGreedyCoverSeq_lt_of_lt_time hz c D hT
    rw [weightedGreedyCoverSeq_zero, ← hemp, hS_eq] at hz0; exact lt_irrefl _ hz0
  have hS_cost : c₀ ≤ ∑ i ∈ S_opt, c i := by
    rw [Finset.sum_congr rfl fun i hi ↦ hc i (hS_sub hi), Finset.sum_const, nsmul_eq_mul]
    exact le_mul_of_one_le_left hc₀.le (by exact_mod_cast hS_ne.card_pos)
  have hTm1 : T - 1 < T := Nat.sub_lt hT zero_lt_one
  have hztm1 : z (seq (T - 1)) < z D := weightedGreedyCoverSeq_lt_of_lt_time hz c D hTm1
  have hDs : (D \ seq (T - 1)).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp; linarith [hz (Finset.sdiff_eq_empty_iff_subset.mp hemp)]
  obtain ⟨m, hm_mem, hm_eq, _⟩ := exists_mem_weightedGreedyCoverStep (c := c) hztm1 hDs
  have hlast_cost : ∑ i ∈ seq T, c i - ∑ i ∈ seq (T - 1), c i ≤ ∑ i ∈ S_opt, c i := by
    have hseq_eq : seq T = weightedGreedyCoverSeq z c D ((T - 1) + 1) := by
      change weightedGreedyCoverSeq z c D T = weightedGreedyCoverSeq z c D ((T - 1) + 1)
      rw [Nat.sub_add_cancel hT]
    rw [hseq_eq, weightedGreedyCoverSeq_succ, hm_eq,
      Finset.sum_insert (Finset.mem_sdiff.mp hm_mem).2,
      add_sub_cancel_right, hc m (Finset.mem_sdiff.mp hm_mem).1]
    exact hS_cost
  have hpref := weightedGreedyCover_cost_prefix_le hz hγ hsub hc_pos hT hS_sub hS_eq
  linarith [show (1 + (1 / γ) * Real.log ((z D - z ∅) / (z D - z (seq (T - 1))))) *
      (∑ i ∈ S_opt, c i) =
    ((∑ i ∈ S_opt, c i) / γ) * Real.log ((z D - z ∅) / (z D - z (seq (T - 1)))) +
      ∑ i ∈ S_opt, c i by ring]

/-- **Submodular Weighted Greedy Set Cover Guarantee**: for a monotone submodular set function
(`γ = 1`), weighted greedy set cover satisfies
`c(S_G) ≤ (1 + log((z D - z ∅) / (z D - z(S_{T-1})))) * c(S_opt)`. -/
theorem weightedGreedyCoverSet_cost_le_submodular {z : Finset E → ℝ} (hz : Monotone z)
    (hz_sub : TauCeti.IsSubmodular z) {c : E → ℝ} {D : Finset E} (hc : ∀ i ∈ D, 0 < c i)
    (hT : 0 < weightedGreedyCoverTime z c D) {S_opt : Finset E} (hS_sub : S_opt ⊆ D)
    (hS_eq : z S_opt = z D) :
    ∑ i ∈ weightedGreedyCoverSet z c D, c i ≤
      (1 + Real.log ((z D - z ∅) /
        (z D - z (weightedGreedyCoverSeq z c D (weightedGreedyCoverTime z c D - 1))))) *
        (∑ i ∈ S_opt, c i) := by
  simpa only [one_div_one, one_mul] using
    weightedGreedyCoverSet_cost_le_weighted hz zero_lt_one
      (weakSubmodular_of_isSubmodular hz_sub) hc hT hS_sub hS_eq

end WeightedGreedyCover

/-! ### Unnormalized cardinality-constrained weak-submodular greedy -/

section UnnormalizedGreedy

/-- **Unnormalized Weak-Submodular Cardinality Guarantee**: for monotone `f` with weak
submodularity ratio `γ ∈ [0, 1]` (without requiring `f ∅ = 0`), `k ≥ 1` greedy steps over `D`
satisfy `(1 - exp(-γ)) * f T + exp(-γ) * f ∅ ≤ f (greedyPoolSet (fun x S ↦ f (insert x S)) D k)`
for all `T ⊆ D` with `T.card ≤ k`. -/
theorem greedyPoolSet_approx_of_weakSubmodular {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} (hf : Monotone f) {γ : ℝ}
    (hsub : ∀ L S : Finset E, Disjoint L S →
      γ * contractSetFn f L S ≤ ∑ x ∈ S, marginalReturn f x L)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {D : Finset E} {k : ℕ} (hk : 1 ≤ k)
    {T : Finset E} (hTD : T ⊆ D) (hTk : T.card ≤ k) :
    (1 - Real.exp (-γ)) * f T + Real.exp (-γ) * f ∅ ≤
      f (greedyPoolSet (fun x S ↦ f (insert x S)) D k) := by
  let score : E → Finset E → ℝ := fun x S ↦ f (insert x S)
  let seq := greedyPoolSeq score D
  let A : ℕ → ℝ := fun i ↦ f (seq (i + 1)) - f (seq i)
  have hsum_eq : ∀ m : ℕ, ∑ j ∈ Finset.range m, A j = f (seq m) - f ∅ := fun m ↦ by
    induction m with
    | zero => simp [seq]
    | succ j ih => rw [Finset.sum_range_succ, ih]; dsimp [A]; ring
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hstep : ∀ i < k, γ / k * ((f T - f ∅) - ∑ j ∈ Finset.range i, A j) ≤ A i := by
    intro i _
    rw [hsum_eq i, show (f T - f ∅) - (f (seq i) - f ∅) = f T - f (seq i) by ring]
    have hAi : 0 ≤ A i := sub_nonneg.mpr (hf (subset_greedyPoolStep score D (seq i)))
    by_cases hrem : f T - f (seq i) ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hγ0 hk_pos.le) hrem).trans hAi
    · push Not at hrem
      let Ri := T \ seq i
      have hRi_ne : Ri.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp; linarith [hf (Finset.sdiff_eq_empty_iff_subset.mp hemp)]
      obtain ⟨m, _, hm_eq, hm_max⟩ := exists_mem_greedyPoolStep
        (score := score) (S := seq i) (hRi_ne.mono (Finset.sdiff_subset.trans hTD))
      have hT_le : f T - f (seq i) ≤ contractSetFn f (seq i) Ri := by
        rw [contractSetFn_def]
        refine sub_le_sub_right (hf fun x hx ↦ ?_) (f (seq i))
        by_cases hx_s : x ∈ seq i
        · exact Finset.mem_union_right _ hx_s
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx_s⟩)
      have hsum_le : ∑ x ∈ Ri, marginalReturn f x (seq i) ≤ (Ri.card : ℝ) * A i := by
        calc
          ∑ x ∈ Ri, marginalReturn f x (seq i) ≤ ∑ _x ∈ Ri, A i := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            have hsc := hm_max x (hTD (Finset.sdiff_subset hx))
            dsimp [A, seq]; rw [greedyPoolSeq_succ, hm_eq, marginalReturn_def]
            exact sub_le_sub_right hsc (f (seq i))
          _ = (Ri.card : ℝ) * A i := by rw [Finset.sum_const, nsmul_eq_mul]
      have hRi_card : (Ri.card : ℝ) ≤ k :=
        Nat.cast_le.mpr ((Finset.card_le_card Finset.sdiff_subset).trans hTk)
      have hmain := (mul_le_mul_of_nonneg_left hT_le hγ0).trans
        ((hsub (seq i) Ri Finset.disjoint_sdiff).trans
          (hsum_le.trans (mul_le_mul_of_nonneg_right hRi_card hAi)))
      rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]; linarith
  have hgain := (greedy_approx_of_step_gain hk (sub_nonneg.mpr (hf (Finset.empty_subset T)))
    (hγ1.trans (by exact_mod_cast hk)) hstep).2
  rw [hsum_eq k] at hgain
  change (1 - Real.exp (-γ)) * (f T - f ∅) ≤ f (greedyPoolSet score D k) - f ∅ at hgain
  linarith

end UnnormalizedGreedy

/-! ### Threshold (one-step overshooting) density greedy -/

section ThresholdGreedy
variable {E : Type*} [DecidableEq E]

/-- One step of threshold (one-step overshooting) density greedy over `D` with budget `K`. -/
noncomputable def greedyThresholdStep (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ)
    (S : Finset E) : Finset E :=
  @ite (Finset E) (∑ i ∈ S, c i ≤ K) (Classical.propDecidable _)
    (if h : (D \ S).Nonempty then
      insert (Classical.choose
        (Finset.exists_max_image (D \ S) (fun x ↦ (f (insert x S) - f S) / c x) h)) S
    else S) S

/-- When `∑ i ∈ S, c i ≤ K` and `(D \ S).Nonempty`, `greedyThresholdStep` inserts a density
maximizer `m ∈ D \ S`. -/
theorem exists_mem_greedyThresholdStep {f : Finset E → ℝ} {c : E → ℝ} {D : Finset E} {K : ℝ}
    {S : Finset E} (hK : ∑ i ∈ S, c i ≤ K) (hD : (D \ S).Nonempty) :
    ∃ m ∈ D \ S, greedyThresholdStep f c D K S = insert m S ∧
      ∀ y ∈ D \ S, (f (insert y S) - f S) / c y ≤ (f (insert m S) - f S) / c m := by
  classical
  let hm := Finset.exists_max_image (D \ S) (fun x ↦ (f (insert x S) - f S) / c x) hD
  refine ⟨Classical.choose hm, (Classical.choose_spec hm).1, ?_, (Classical.choose_spec hm).2⟩
  rw [greedyThresholdStep]; split_ifs; rfl

/-- When `¬ (∑ i ∈ S, c i ≤ K ∧ (D \ S).Nonempty)`, `greedyThresholdStep` leaves `S` unchanged. -/
theorem greedyThresholdStep_of_not (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ)
    {S : Finset E} (h : ¬ (∑ i ∈ S, c i ≤ K ∧ (D \ S).Nonempty)) :
    greedyThresholdStep f c D K S = S := by
  classical
  rw [greedyThresholdStep]; split_ifs with hK hD
  · exact False.elim (h ⟨hK, hD⟩)
  · rfl
  · rfl

/-- Every step `greedyThresholdStep f c D K S` contains `S`. -/
theorem subset_greedyThresholdStep (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ)
    (S : Finset E) : S ⊆ greedyThresholdStep f c D K S := by
  by_cases h : ∑ i ∈ S, c i ≤ K ∧ (D \ S).Nonempty
  · obtain ⟨m, _, heq, _⟩ := exists_mem_greedyThresholdStep h.1 h.2
    rw [heq]; exact Finset.subset_insert m S
  · rw [greedyThresholdStep_of_not f c D K h]

/-- If `S ⊆ D`, then `greedyThresholdStep f c D K S ⊆ D`. -/
theorem greedyThresholdStep_subset (f : Finset E → ℝ) (c : E → ℝ) {D : Finset E} (K : ℝ)
    {S : Finset E} (hSD : S ⊆ D) : greedyThresholdStep f c D K S ⊆ D := by
  by_cases h : ∑ i ∈ S, c i ≤ K ∧ (D \ S).Nonempty
  · obtain ⟨m, hm, heq, _⟩ := exists_mem_greedyThresholdStep h.1 h.2
    rw [heq]; exact Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hm).1, hSD⟩
  · rw [greedyThresholdStep_of_not f c D K h]; exact hSD

/-- Iterated threshold density greedy sequence starting from `∅`. -/
noncomputable def greedyThresholdSeq (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ) :
    ℕ → Finset E
  | 0 => ∅
  | t + 1 => greedyThresholdStep f c D K (greedyThresholdSeq f c D K t)

@[simp, grind =]
theorem greedyThresholdSeq_zero (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ) :
    greedyThresholdSeq f c D K 0 = ∅ := rfl

/-- Step recurrence unfolding `greedyThresholdSeq f c D K (t + 1)`. -/
theorem greedyThresholdSeq_succ (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ) (t : ℕ) :
    greedyThresholdSeq f c D K (t + 1) =
      greedyThresholdStep f c D K (greedyThresholdSeq f c D K t) := rfl

/-- Every iterate `greedyThresholdSeq f c D K t` is contained in `D`. -/
theorem greedyThresholdSeq_subset (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ) (t : ℕ) :
    greedyThresholdSeq f c D K t ⊆ D := by
  induction t with
  | zero => exact Finset.empty_subset D
  | succ _ ih => exact greedyThresholdStep_subset f c K ih

/-- The sequence `greedyThresholdSeq f c D K` is monotone under set inclusion. -/
theorem greedyThresholdSeq_mono (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ) :
    Monotone (greedyThresholdSeq f c D K) :=
  monotone_nat_of_le_succ fun _ ↦ subset_greedyThresholdStep f c D K _

/-- Stopping time for threshold density greedy: least `t ≤ D.card` where budget or pool ends. -/
noncomputable def greedyThresholdTime (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ) : ℕ :=
  @dite ℕ (∃ t : ℕ, t ≤ D.card ∧ ¬ (∑ i ∈ greedyThresholdSeq f c D K t, c i ≤ K ∧
      (D \ greedyThresholdSeq f c D K t).Nonempty))
    (Classical.propDecidable _)
    (fun h ↦ @Nat.find (fun t ↦ t ≤ D.card ∧ ¬ (∑ i ∈ greedyThresholdSeq f c D K t, c i ≤ K ∧
        (D \ greedyThresholdSeq f c D K t).Nonempty)) (Classical.decPred _) h)
    (fun _ ↦ D.card)

/-- The threshold greedy stopping time `greedyThresholdTime f c D K` is at most `D.card`. -/
theorem greedyThresholdTime_le_card (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ) :
    greedyThresholdTime f c D K ≤ D.card := by
  classical
  rw [greedyThresholdTime]; split_ifs with h
  · exact (@Nat.find_spec (fun t ↦ t ≤ D.card ∧ ¬ (∑ i ∈ greedyThresholdSeq f c D K t, c i ≤ K ∧
      (D \ greedyThresholdSeq f c D K t).Nonempty)) (Classical.decPred _) h).1
  · exact le_rfl

@[simp, grind =]
theorem greedyThresholdTime_empty (f : Finset E → ℝ) (c : E → ℝ) (K : ℝ) :
    greedyThresholdTime f c ∅ K = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using greedyThresholdTime_le_card f c ∅ K)

/-- Output subset `greedyThresholdSeq f c D K (greedyThresholdTime f c D K)` of threshold greedy. -/
noncomputable def greedyThresholdSet (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ) :
    Finset E :=
  greedyThresholdSeq f c D K (greedyThresholdTime f c D K)

/-- The threshold greedy output `greedyThresholdSet f c D K` is contained in `D`. -/
theorem greedyThresholdSet_subset (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ) :
    greedyThresholdSet f c D K ⊆ D :=
  greedyThresholdSeq_subset f c D K (greedyThresholdTime f c D K)

@[simp, grind =]
theorem greedyThresholdSet_empty (f : Finset E → ℝ) (c : E → ℝ) (K : ℝ) :
    greedyThresholdSet f c ∅ K = ∅ := by simp [greedyThresholdSet]

private lemma exists_stop_greedyThresholdSeq (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ) :
    ∃ t : ℕ, t ≤ D.card ∧ ¬ (∑ i ∈ greedyThresholdSeq f c D K t, c i ≤ K ∧
      (D \ greedyThresholdSeq f c D K t).Nonempty) :=
  exists_stop_of_insert_step D (greedyThresholdSeq f c D K) rfl (greedyThresholdSeq_subset f c D K)
    (fun S ↦ ∑ i ∈ S, c i ≤ K ∧ (D \ S).Nonempty) fun t hact ↦ by
      obtain ⟨m, hm, heq, _⟩ := exists_mem_greedyThresholdStep hact.1 hact.2; exact ⟨m, hm, heq⟩

private lemma greedyThresholdTime_spec (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ) :
    ¬ (∑ i ∈ greedyThresholdSet f c D K, c i ≤ K ∧
      (D \ greedyThresholdSet f c D K).Nonempty) := by
  classical
  have hex := exists_stop_greedyThresholdSeq f c D K
  rw [greedyThresholdSet, greedyThresholdTime, dite_eq_left_of_eq_true (eq_true hex)]
  exact (@Nat.find_spec (fun t ↦ t ≤ D.card ∧ ¬ (∑ i ∈ greedyThresholdSeq f c D K t, c i ≤ K ∧
    (D \ greedyThresholdSeq f c D K t).Nonempty)) (Classical.decPred _) hex).2

private lemma greedyThresholdSeq_lt_time (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ)
    {t : ℕ} (ht : t < greedyThresholdTime f c D K) :
    ∑ i ∈ greedyThresholdSeq f c D K t, c i ≤ K ∧
      (D \ greedyThresholdSeq f c D K t).Nonempty := by
  classical
  have hex := exists_stop_greedyThresholdSeq f c D K
  have ht_le := le_trans (Nat.le_of_lt ht) (greedyThresholdTime_le_card f c D K)
  have ht' : t < @Nat.find (fun k ↦ k ≤ D.card ∧ ¬ (∑ i ∈ greedyThresholdSeq f c D K k, c i ≤ K ∧
      (D \ greedyThresholdSeq f c D K k).Nonempty)) (Classical.decPred _) hex := by
    simpa only [greedyThresholdTime, dite_eq_left_of_eq_true (eq_true hex)] using ht
  by_contra hnot
  exact (@Nat.find_min (fun k ↦ k ≤ D.card ∧ ¬ (∑ i ∈ greedyThresholdSeq f c D K k, c i ≤ K ∧
    (D \ greedyThresholdSeq f c D K k).Nonempty)) (Classical.decPred _) hex t ht') ⟨ht_le, hnot⟩

/-- **Threshold (One-Step Overshooting) Density Greedy Guarantee**: for monotone `f` with weak
submodularity ratio `0 ≤ γ` and positive costs on `D`, every feasible `S_opt ⊆ D` with
`∑ i ∈ S_opt, c i ≤ K` satisfies
`(1 - exp(-γ)) * f S_opt + exp(-γ) * f ∅ ≤ f (greedyThresholdSet f c D K)`. -/
theorem greedyThresholdSet_approx {f : Finset E → ℝ} (hf : Monotone f) {γ : ℝ} (hγ : 0 ≤ γ)
    (hsub : ∀ L S : Finset E, Disjoint L S →
      γ * contractSetFn f L S ≤ ∑ x ∈ S, marginalReturn f x L)
    {c : E → ℝ} {D : Finset E} (hc : ∀ i ∈ D, 0 < c i) {K : ℝ}
    {S_opt : Finset E} (hS_sub : S_opt ⊆ D) (hS_cost : ∑ i ∈ S_opt, c i ≤ K) :
    (1 - Real.exp (-γ)) * f S_opt + Real.exp (-γ) * f ∅ ≤ f (greedyThresholdSet f c D K) := by
  let T := greedyThresholdTime f c D K
  let seq := greedyThresholdSeq f c D K
  let S_T := greedyThresholdSet f c D K
  by_cases hle : f S_opt ≤ f S_T
  · exact approx_of_le hf hle
  · push Not at hle
    have hDs_ne : (D \ S_T).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp; linarith [hf (hS_sub.trans (Finset.sdiff_eq_empty_iff_subset.mp hemp))]
    have hK_lt : K < ∑ i ∈ S_T, c i := by
      by_contra hnot; exact greedyThresholdTime_spec f c D K ⟨not_lt.mp hnot, hDs_ne⟩
    obtain ⟨x₀, hx₀⟩ : S_opt.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp; rw [hemp] at hle; linarith [hf (Finset.empty_subset S_T)]
    have hK_pos := lt_of_lt_of_le (lt_of_lt_of_le (hc x₀ (hS_sub hx₀))
      (Finset.single_le_sum (fun i hi ↦ (hc i (hS_sub hi)).le) hx₀)) hS_cost
    have hinv : ∀ t ≤ T, f S_opt - f (seq t) ≤
        Real.exp (-γ * (∑ i ∈ seq t, c i - 0) / K) * (f S_opt - f ∅) := fun t ht ↦ by
      induction t with
      | zero => simp [seq]
      | succ k ih =>
        have hkT : k < T := Nat.lt_of_succ_le ht
        have hact := greedyThresholdSeq_lt_time f c D K hkT
        obtain ⟨m, hm_mem, hm_eq, hm_max⟩ := exists_mem_greedyThresholdStep hact.1 hact.2
        have hR_cost : ∑ x ∈ S_opt \ seq k, c x ≤ K :=
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun i hi _ ↦ (hc i (hS_sub hi)).le).trans hS_cost
        have hfk_le := (hf (greedyThresholdSeq_mono f c D K (Nat.le_of_lt hkT))).trans hle.le
        have hseq_succ : seq (k + 1) = insert m (seq k) := by
          change greedyThresholdSeq f c D K (k + 1) = insert m (seq k)
          rw [greedyThresholdSeq_succ, hm_eq]
        rw [hseq_succ]
        exact density_step_exp_accum hf hγ hsub
          (fun x hx ↦ hc x (hS_sub (Finset.mem_sdiff.mp hx).1))
          (hc m (Finset.mem_sdiff.mp hm_mem).1) (Finset.mem_sdiff.mp hm_mem).2
          (fun x hx ↦ hm_max x (Finset.sdiff_subset_sdiff hS_sub subset_rfl hx))
          hK_pos hR_cost hfk_le (ih (Nat.le_of_lt hkT))
    have hexp_le : Real.exp (-γ * (∑ i ∈ S_T, c i - 0) / K) ≤ Real.exp (-γ) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul_le := mul_le_mul_of_nonneg_left ((one_le_div hK_pos).mpr hK_lt.le) hγ
      rw [sub_zero, neg_mul, neg_div, mul_div_assoc]; linarith
    have hfinal : f S_opt - f S_T ≤ Real.exp (-γ) * (f S_opt - f ∅) :=
      (hinv T le_rfl).trans (mul_le_mul_of_nonneg_right hexp_le
        (sub_nonneg.mpr (hf (Finset.empty_subset S_opt))))
    linarith

end ThresholdGreedy

/-! ### Singleton-augmented feasible budgeted greedy -/

section SingletonAugmentedGreedy
variable {E : Type*} [DecidableEq E]

/-- Feasible greedy prefix extracted from `greedyThresholdSet` (or `greedyThresholdSeq ... (T - 1)`
when `greedyThresholdSet` exceeds `K`). -/
noncomputable def greedyBudgetPrefix (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ) :
    Finset E :=
  @ite (Finset E) (∑ i ∈ greedyThresholdSet f c D K, c i ≤ K) (Classical.propDecidable _)
    (greedyThresholdSet f c D K) (greedyThresholdSeq f c D K (greedyThresholdTime f c D K - 1))

/-- Whenever `0 ≤ K`, `greedyBudgetPrefix f c D K` has total cost at most `K`. -/
theorem greedyBudgetPrefix_feasible (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) {K : ℝ}
    (hK : 0 ≤ K) : ∑ i ∈ greedyBudgetPrefix f c D K, c i ≤ K := by
  classical
  rw [greedyBudgetPrefix]; split_ifs with hfit
  · exact hfit
  · have hT_pos : 0 < greedyThresholdTime f c D K := by
      rw [Nat.pos_iff_ne_zero]; intro hT0; apply hfit
      rw [greedyThresholdSet, hT0, greedyThresholdSeq_zero, Finset.sum_empty]; exact hK
    exact (greedyThresholdSeq_lt_time f c D K (Nat.sub_lt hT_pos zero_lt_one)).1

/-- Singleton-augmented feasible budgeted greedy output: the `f`-maximizer among
`greedyBudgetPrefix f c D K` and all budget-feasible singletons `{x}` (`x ∈ D`, `c x ≤ K`). -/
noncomputable def greedyBudgetAugSet (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ) :
    Finset E :=
  let cands := insert (greedyBudgetPrefix f c D K)
    ((@Finset.filter E (fun x ↦ c x ≤ K) (Classical.decPred _) D).image
      (fun x : E ↦ ({x} : Finset E)))
  Classical.choose (Finset.exists_max_image cands f (Finset.insert_nonempty _ _))

/-- Whenever `0 ≤ K`, `greedyBudgetAugSet f c D K` satisfies the knapsack budget constraint
`∑ i ∈ greedyBudgetAugSet f c D K, c i ≤ K`. -/
theorem greedyBudgetAugSet_feasible (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) {K : ℝ}
    (hK : 0 ≤ K) : ∑ i ∈ greedyBudgetAugSet f c D K, c i ≤ K := by
  classical
  let cands := insert (greedyBudgetPrefix f c D K)
    ((@Finset.filter E (fun x ↦ c x ≤ K) (Classical.decPred _) D).image
      (fun x : E ↦ ({x} : Finset E)))
  have hmem : greedyBudgetAugSet f c D K ∈ cands :=
    (Classical.choose_spec (Finset.exists_max_image cands f (Finset.insert_nonempty _ _))).1
  rcases Finset.mem_insert.mp hmem with heq | hsing
  · rw [heq]; exact greedyBudgetPrefix_feasible f c D hK
  · rcases Finset.mem_image.mp hsing with ⟨x, hx, hxeq⟩
    simp only [Finset.mem_filter] at hx; rw [← hxeq, Finset.sum_singleton]; exact hx.2

/-- **Singleton-Augmented Budgeted Greedy Guarantee**: for monotone submodular `f`, costs on `D`
satisfying `0 < c i ≤ K`, and `0 ≤ K`, `greedyBudgetAugSet f c D K` achieves at least
`(1 / 2) * (1 - exp(-1))` of `f S_opt - f ∅` for every feasible `S_opt ⊆ D`. -/
theorem greedyBudgetAugSet_approx {f : Finset E → ℝ} (hf_mono : Monotone f)
    (hf_sub : TauCeti.IsSubmodular f) {c : E → ℝ} {D : Finset E} {K : ℝ}
    (hc : ∀ i ∈ D, 0 < c i ∧ c i ≤ K) (hK : 0 ≤ K)
    {S_opt : Finset E} (hS_sub : S_opt ⊆ D) (hS_cost : ∑ i ∈ S_opt, c i ≤ K) :
    (1 / 2) * (1 - Real.exp (-1)) * (f S_opt - f ∅) ≤
      f (greedyBudgetAugSet f c D K) - f ∅ := by
  classical
  let cands := insert (greedyBudgetPrefix f c D K)
    ((@Finset.filter E (fun x ↦ c x ≤ K) (Classical.decPred _) D).image
      (fun x : E ↦ ({x} : Finset E)))
  have hmax := Classical.choose_spec (Finset.exists_max_image cands f (Finset.insert_nonempty _ _))
  have haug_pref : f (greedyBudgetPrefix f c D K) ≤ f (greedyBudgetAugSet f c D K) :=
    hmax.2 _ (Finset.mem_insert_self _ _)
  have haug_sing : ∀ x ∈ D, c x ≤ K → f {x} ≤ f (greedyBudgetAugSet f c D K) := fun x hxD hxK ↦
    hmax.2 _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, by simp [hxD, hxK], rfl⟩))
  have hthresh := greedyThresholdSet_approx hf_mono zero_le_one
    (weakSubmodular_of_isSubmodular hf_sub) (fun i hi ↦ (hc i hi).1) hS_sub hS_cost
  by_cases hfit : ∑ i ∈ greedyThresholdSet f c D K, c i ≤ K
  · have hpref_eq : greedyBudgetPrefix f c D K = greedyThresholdSet f c D K := by
      rw [greedyBudgetPrefix]; split_ifs; rfl
    rw [hpref_eq] at haug_pref
    have hnonneg : 0 ≤ (1 - Real.exp (-1)) * (f S_opt - f ∅) :=
      mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
        (sub_nonneg.mpr (hf_mono (Finset.empty_subset S_opt)))
    linarith
  · have hT_pos : 0 < greedyThresholdTime f c D K := by
      rw [Nat.pos_iff_ne_zero]; intro hT0; apply hfit
      rw [greedyThresholdSet, hT0, greedyThresholdSeq_zero, Finset.sum_empty]; exact hK
    have hact := greedyThresholdSeq_lt_time f c D K (Nat.sub_lt hT_pos zero_lt_one)
    obtain ⟨m, hm_mem, hm_eq, _⟩ := exists_mem_greedyThresholdStep hact.1 hact.2
    have hmD := (Finset.mem_sdiff.mp hm_mem).1
    let S_prev := greedyThresholdSeq f c D K (greedyThresholdTime f c D K - 1)
    have hST_eq : greedyThresholdSet f c D K = insert m S_prev := by
      have hseq_eq : greedyThresholdSet f c D K =
          greedyThresholdSeq f c D K ((greedyThresholdTime f c D K - 1) + 1) := by
        rw [greedyThresholdSet, Nat.sub_add_cancel hT_pos]
      rw [hseq_eq, greedyThresholdSeq_succ, hm_eq]
    have hpref_eq : greedyBudgetPrefix f c D K = S_prev := by
      rw [greedyBudgetPrefix]; split_ifs; rfl
    have hsub_apply := hf_sub.apply S_prev {m}
    have hunion : S_prev ∪ {m} = greedyThresholdSet f c D K := by
      rw [hST_eq, Finset.union_comm, Finset.singleton_union]
    have hinter : S_prev ∩ {m} = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
      (Finset.disjoint_singleton_right.mpr (Finset.mem_sdiff.mp hm_mem).2)
    change f (S_prev ∪ {m}) + f (S_prev ∩ {m}) ≤ f S_prev + f {m} at hsub_apply
    rw [hunion, hinter] at hsub_apply
    have hm_bound := haug_sing m hmD (hc m hmD).2
    rw [hpref_eq] at haug_pref; linarith

end SingletonAugmentedGreedy

/-! ### 3-subset partial-enumeration feasible budgeted greedy -/

section PartialEnumerationGreedy
variable {E : Type*} [DecidableEq E]

/-- Candidate elements `x ∈ D \ S` whose insertion keeps the total cost within budget `K`. -/
noncomputable def greedySeedGreedyCandidates (c : E → ℝ) (D : Finset E) (K : ℝ)
    (S : Finset E) : Finset E :=
  @Finset.filter E (fun x ↦ ∑ i ∈ S, c i + c x ≤ K) (Classical.decPred _) (D \ S)

@[simp, grind =]
theorem mem_greedySeedGreedyCandidates_iff {c : E → ℝ} {D : Finset E} {K : ℝ} {S : Finset E}
    {x : E} :
    x ∈ greedySeedGreedyCandidates c D K S ↔ x ∈ D ∧ x ∉ S ∧ ∑ i ∈ S, c i + c x ≤ K := by
  classical
  simp [greedySeedGreedyCandidates, and_assoc]

/-- One step of budget-respecting density greedy over `D` with budget `K`. -/
noncomputable def greedySeedGreedyStep (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ)
    (S : Finset E) : Finset E :=
  if h : (greedySeedGreedyCandidates c D K S).Nonempty then
    insert (Classical.choose (Finset.exists_max_image (greedySeedGreedyCandidates c D K S)
      (fun x ↦ (f (insert x S) - f S) / c x) h)) S
  else S

/-- When feasible budget-respecting candidates exist, `greedySeedGreedyStep` inserts a density
maximizer `m ∈ greedySeedGreedyCandidates c D K S`. -/
theorem exists_mem_greedySeedGreedyStep {f : Finset E → ℝ} {c : E → ℝ} {D : Finset E} {K : ℝ}
    {S : Finset E} (h : (greedySeedGreedyCandidates c D K S).Nonempty) :
    ∃ m ∈ greedySeedGreedyCandidates c D K S, greedySeedGreedyStep f c D K S = insert m S ∧
      ∀ y ∈ greedySeedGreedyCandidates c D K S,
        (f (insert y S) - f S) / c y ≤ (f (insert m S) - f S) / c m := by
  let hmax := Finset.exists_max_image (greedySeedGreedyCandidates c D K S)
    (fun x ↦ (f (insert x S) - f S) / c x) h
  refine ⟨Classical.choose hmax, (Classical.choose_spec hmax).1, ?_, (Classical.choose_spec hmax).2⟩
  rw [greedySeedGreedyStep, dite_eq_left_of_eq_true (eq_true h)]

/-- When `greedySeedGreedyCandidates c D K S` is empty, `greedySeedGreedyStep` leaves `S` fixed. -/
theorem greedySeedGreedyStep_of_empty (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ)
    {S : Finset E} (h : greedySeedGreedyCandidates c D K S = ∅) :
    greedySeedGreedyStep f c D K S = S :=
  by rw [greedySeedGreedyStep, dite_eq_right_of_eq_false
    (eq_false (Finset.not_nonempty_iff_eq_empty.mpr h))]

/-- Every step `greedySeedGreedyStep f c D K S` contains `S`. -/
theorem subset_greedySeedGreedyStep (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ)
    (S : Finset E) : S ⊆ greedySeedGreedyStep f c D K S := by
  by_cases h : (greedySeedGreedyCandidates c D K S).Nonempty
  · obtain ⟨m, _, heq, _⟩ := exists_mem_greedySeedGreedyStep (f := f) h
    rw [heq]; exact Finset.subset_insert m S
  · rw [greedySeedGreedyStep_of_empty f c D K (Finset.not_nonempty_iff_eq_empty.mp h)]

/-- Budget-respecting density greedy sequence starting from seed subset `S₀`. -/
noncomputable def greedySeedGreedySeq (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ)
    (S₀ : Finset E) : ℕ → Finset E
  | 0 => S₀
  | t + 1 => greedySeedGreedyStep f c D K (greedySeedGreedySeq f c D K S₀ t)

@[simp, grind =]
theorem greedySeedGreedySeq_zero (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ)
    (S₀ : Finset E) : greedySeedGreedySeq f c D K S₀ 0 = S₀ := rfl

/-- Step recurrence unfolding `greedySeedGreedySeq f c D K S₀ (t + 1)`. -/
theorem greedySeedGreedySeq_succ (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ)
    (S₀ : Finset E) (t : ℕ) :
    greedySeedGreedySeq f c D K S₀ (t + 1) =
      greedySeedGreedyStep f c D K (greedySeedGreedySeq f c D K S₀ t) := rfl

/-- The sequence `greedySeedGreedySeq f c D K S₀` is monotone under set inclusion. -/
theorem greedySeedGreedySeq_mono (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ)
    (S₀ : Finset E) : Monotone (greedySeedGreedySeq f c D K S₀) :=
  monotone_nat_of_le_succ fun _ ↦ subset_greedySeedGreedyStep f c D K _

/-- Budget-respecting density greedy output starting from seed `S₀`, iterated `D.card` steps. -/
noncomputable def greedySeedGreedySet (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ)
    (S₀ : Finset E) : Finset E :=
  greedySeedGreedySeq f c D K S₀ D.card

/-- If `S₀ ⊆ D`, every iterate `greedySeedGreedySeq f c D K S₀ t` stays inside `D`. -/
theorem greedySeedGreedySeq_subset (f : Finset E → ℝ) (c : E → ℝ) {D : Finset E} (K : ℝ)
    {S₀ : Finset E} (hS₀ : S₀ ⊆ D) (t : ℕ) : greedySeedGreedySeq f c D K S₀ t ⊆ D := by
  induction t with
  | zero => exact hS₀
  | succ k ih =>
    by_cases h : (greedySeedGreedyCandidates c D K (greedySeedGreedySeq f c D K S₀ k)).Nonempty
    · obtain ⟨m, hm, heq, _⟩ := exists_mem_greedySeedGreedyStep (f := f) h
      rw [greedySeedGreedySeq_succ, heq]
      exact Finset.insert_subset_iff.mpr ⟨(mem_greedySeedGreedyCandidates_iff.mp hm).1, ih⟩
    · rw [greedySeedGreedySeq_succ,
        greedySeedGreedyStep_of_empty f c D K (Finset.not_nonempty_iff_eq_empty.mp h)]; exact ih

/-- If `S₀ ⊆ D`, then `greedySeedGreedySet f c D K S₀ ⊆ D`. -/
theorem greedySeedGreedySet_subset (f : Finset E → ℝ) (c : E → ℝ) {D : Finset E} (K : ℝ)
    {S₀ : Finset E} (hS₀ : S₀ ⊆ D) : greedySeedGreedySet f c D K S₀ ⊆ D :=
  greedySeedGreedySeq_subset f c K hS₀ D.card

/-- If `∑ i ∈ S₀, c i ≤ K`, then every iterate `greedySeedGreedySeq f c D K S₀ t` has cost
at most `K`. -/
theorem greedySeedGreedySeq_feasible (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) {K : ℝ}
    {S₀ : Finset E} (hS₀ : ∑ i ∈ S₀, c i ≤ K) (t : ℕ) :
    ∑ i ∈ greedySeedGreedySeq f c D K S₀ t, c i ≤ K := by
  induction t with
  | zero => exact hS₀
  | succ k ih =>
    by_cases h : (greedySeedGreedyCandidates c D K (greedySeedGreedySeq f c D K S₀ k)).Nonempty
    · obtain ⟨m, hm, heq, _⟩ := exists_mem_greedySeedGreedyStep (f := f) h
      have hm_mem := mem_greedySeedGreedyCandidates_iff.mp hm
      rw [greedySeedGreedySeq_succ, heq, Finset.sum_insert hm_mem.2.1, add_comm]; exact hm_mem.2.2
    · rw [greedySeedGreedySeq_succ,
        greedySeedGreedyStep_of_empty f c D K (Finset.not_nonempty_iff_eq_empty.mp h)]; exact ih

/-- If `∑ i ∈ S₀, c i ≤ K`, then `greedySeedGreedySet f c D K S₀` has cost at most `K`. -/
theorem greedySeedGreedySet_feasible (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) {K : ℝ}
    {S₀ : Finset E} (hS₀ : ∑ i ∈ S₀, c i ≤ K) :
    ∑ i ∈ greedySeedGreedySet f c D K S₀, c i ≤ K :=
  greedySeedGreedySeq_feasible f c D hS₀ D.card

private lemma greedySeedGreedyCandidates_end_empty (f : Finset E → ℝ) (c : E → ℝ) {D : Finset E}
    (K : ℝ) {S₀ : Finset E} (hS₀ : S₀ ⊆ D) :
    greedySeedGreedyCandidates c D K (greedySeedGreedySet f c D K S₀) = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty]; intro hne
  have hne_all : ∀ t ≤ D.card,
      (greedySeedGreedyCandidates c D K (greedySeedGreedySeq f c D K S₀ t)).Nonempty :=
    fun t ht ↦ by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hstab : ∀ s,
          greedySeedGreedySeq f c D K S₀ (t + s) = greedySeedGreedySeq f c D K S₀ t := fun s ↦ by
        induction s with
        | zero => rfl
        | succ _ ih =>
          rw [← add_assoc, greedySeedGreedySeq_succ, ih, greedySeedGreedyStep_of_empty f c D K hemp]
      have hD_eq : greedySeedGreedySet f c D K S₀ = greedySeedGreedySeq f c D K S₀ t := by
        rw [greedySeedGreedySet, ← Nat.add_sub_of_le ht]; exact hstab (D.card - t)
      rw [hD_eq] at hne; exact hne.ne_empty hemp
  have hcard : ∀ t ≤ D.card, (greedySeedGreedySeq f c D K S₀ t).card = S₀.card + t := fun t ht ↦ by
    induction t with
    | zero => simp
    | succ k ih =>
      have hk := Nat.lt_of_succ_le ht
      obtain ⟨m, hm, heq, _⟩ := exists_mem_greedySeedGreedyStep (f := f) (hne_all k hk.le)
      rw [greedySeedGreedySeq_succ, heq,
        Finset.card_insert_of_notMem (mem_greedySeedGreedyCandidates_iff.mp hm).2.1,
        ih hk.le, add_assoc]
  have hcard_end := hcard D.card le_rfl
  have hle_D := Finset.card_le_card (greedySeedGreedySet_subset f c K hS₀)
  rw [greedySeedGreedySet, hcard_end] at hle_D
  have hS₀_zero : S₀.card = 0 := by omega
  rw [hS₀_zero, zero_add] at hcard_end
  have hD_eq := Finset.eq_of_subset_of_card_le (greedySeedGreedySet_subset f c K hS₀)
    (by rw [greedySeedGreedySet, hcard_end])
  obtain ⟨x, hx⟩ := hne; have hx_mem := mem_greedySeedGreedyCandidates_iff.mp hx
  rw [hD_eq] at hx_mem; exact hx_mem.2.1 hx_mem.1

omit [DecidableEq E] in
/-- Candidate seed family for 3-subset partial enumeration: `S₀ ⊆ D` with `S₀.card ≤ 3`
and `∑ i ∈ S₀, c i ≤ K`. -/
noncomputable def greedyKnapsackSeeds (c : E → ℝ) (D : Finset E) (K : ℝ) : Finset (Finset E) :=
  @Finset.filter (Finset E) (fun S ↦ S.card ≤ 3 ∧ ∑ i ∈ S, c i ≤ K)
    (Classical.decPred _) D.powerset

omit [DecidableEq E] in
@[simp, grind =]
theorem mem_greedyKnapsackSeeds_iff {c : E → ℝ} {D : Finset E} {K : ℝ} {S : Finset E} :
    S ∈ greedyKnapsackSeeds c D K ↔ S ⊆ D ∧ S.card ≤ 3 ∧ ∑ i ∈ S, c i ≤ K := by
  classical
  simp [greedyKnapsackSeeds]

/-- 3-subset partial-enumeration feasible budgeted greedy output over `greedyKnapsackSeeds`. -/
noncomputable def greedyKnapsackEnumSet (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ) :
    Finset E :=
  if h : (greedyKnapsackSeeds c D K).Nonempty then
    greedySeedGreedySet f c D K (Classical.choose (Finset.exists_max_image
      (greedyKnapsackSeeds c D K) (fun S ↦ f (greedySeedGreedySet f c D K S)) h))
  else ∅

/-- The 3-subset partial-enumeration output `greedyKnapsackEnumSet f c D K` is contained in `D`. -/
theorem greedyKnapsackEnumSet_subset (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) (K : ℝ) :
    greedyKnapsackEnumSet f c D K ⊆ D := by
  rw [greedyKnapsackEnumSet]; split_ifs with h
  · exact greedySeedGreedySet_subset f c K (mem_greedyKnapsackSeeds_iff.mp
      (Classical.choose_spec (Finset.exists_max_image (greedyKnapsackSeeds c D K)
        (fun S ↦ f (greedySeedGreedySet f c D K S)) h)).1).1
  · exact Finset.empty_subset D

/-- Whenever `0 ≤ K`, `greedyKnapsackEnumSet f c D K` satisfies the knapsack budget constraint
`∑ i ∈ greedyKnapsackEnumSet f c D K, c i ≤ K`. -/
theorem greedyKnapsackEnumSet_feasible (f : Finset E → ℝ) (c : E → ℝ) (D : Finset E) {K : ℝ}
    (hK : 0 ≤ K) : ∑ i ∈ greedyKnapsackEnumSet f c D K, c i ≤ K := by
  have hne : (greedyKnapsackSeeds c D K).Nonempty :=
    ⟨∅, mem_greedyKnapsackSeeds_iff.mpr ⟨Finset.empty_subset D, by simp, by simp [hK]⟩⟩
  rw [greedyKnapsackEnumSet, dite_eq_left_of_eq_true (eq_true hne)]
  exact greedySeedGreedySet_feasible f c D (mem_greedyKnapsackSeeds_iff.mp
    (Classical.choose_spec (Finset.exists_max_image (greedyKnapsackSeeds c D K)
      (fun S ↦ f (greedySeedGreedySet f c D K S)) hne)).1).2.2

private lemma exists_three_seed_of_four_le {f : Finset E → ℝ} (hf_sub : TauCeti.IsSubmodular f)
    {S_opt : Finset E} (hcard : 4 ≤ S_opt.card) :
    ∃ S₀ ⊆ S_opt, S₀.card = 3 ∧
      ∀ x ∈ S_opt \ S₀, f (insert x S₀) - f S₀ ≤ (1 / 3) * (f S₀ - f ∅) := by
  obtain ⟨e₁, he₁, hmax₁⟩ :=
    Finset.exists_max_image S_opt (fun x ↦ f {x}) (Finset.card_pos.mp (by omega))
  let S₁ := S_opt.erase e₁
  have hcard₁ : S₁.card = S_opt.card - 1 := Finset.card_erase_of_mem he₁
  obtain ⟨e₂, he₂, hmax₂⟩ :=
    Finset.exists_max_image S₁ (fun x ↦ f {e₁, x}) (Finset.card_pos.mp (by omega))
  let S₂ := S₁.erase e₂
  have hcard₂ : S₂.card = S₁.card - 1 := Finset.card_erase_of_mem he₂
  obtain ⟨e₃, he₃, hmax₃⟩ :=
    Finset.exists_max_image S₂ (fun x ↦ f {e₁, e₂, x}) (Finset.card_pos.mp (by omega))
  let S₀ : Finset E := {e₁, e₂, e₃}
  have he₂_ne := (Finset.mem_erase.mp he₂).1
  have he₃_ne₂ := (Finset.mem_erase.mp he₃).1
  have he₃_ne₁ := (Finset.mem_erase.mp (Finset.erase_subset e₂ S₁ he₃)).1
  have hS₀_sub : S₀ ⊆ S_opt := fun y hy ↦ by
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact he₁
    · exact Finset.erase_subset e₁ S_opt he₂
    · exact Finset.erase_subset e₁ S_opt (Finset.erase_subset e₂ S₁ he₃)
  have hS₀_card : S₀.card = 3 := by
    dsimp [S₀]
    rw [Finset.card_insert_of_notMem (by simp [he₂_ne.symm, he₃_ne₁.symm]),
      Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr he₃_ne₂.symm),
      Finset.card_singleton]
  refine ⟨S₀, hS₀_sub, hS₀_card, fun x hx ↦ ?_⟩
  rcases Finset.mem_sdiff.mp hx with ⟨hx_opt, hx_not⟩
  have hxS₁ : x ∈ S₁ := Finset.mem_erase.mpr ⟨fun h ↦ hx_not (by simp [S₀, h]), hx_opt⟩
  have hxS₂ : x ∈ S₂ := Finset.mem_erase.mpr ⟨fun h ↦ hx_not (by simp [S₀, h]), hxS₁⟩
  have hb1 := hf_sub.marginalReturn_le_of_subset (Finset.empty_subset S₀) hx_not
  have hb2 := hf_sub.marginalReturn_le_of_subset
    (Finset.singleton_subset_iff.mpr (by simp [S₀]) : ({e₁} : Finset E) ⊆ S₀) hx_not
  have hsub2 : ({e₁, e₂} : Finset E) ⊆ S₀ := fun y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> simp [S₀]
  have hb3 := hf_sub.marginalReturn_le_of_subset hsub2 hx_not
  have hins1 : ({x, e₁, e₂} : Finset E) = {e₁, e₂, x} := by
    ext y; simp [or_comm, or_left_comm]
  rw [marginalReturn_def, marginalReturn_def] at hb1 hb2 hb3
  change f (insert x S₀) - f S₀ ≤ f {x} - f ∅ at hb1
  rw [Finset.pair_comm x e₁] at hb2; rw [hins1] at hb3
  linarith [hmax₁ x hx_opt, hmax₂ x hxS₁, hmax₃ x hxS₂]

private lemma greedySeedGreedy_four_le_approx {f : Finset E → ℝ} (hf_mono : Monotone f)
    (hf_sub : TauCeti.IsSubmodular f) {c : E → ℝ} {D : Finset E} (hc : ∀ i ∈ D, 0 < c i)
    {K : ℝ} {S_opt S₀ : Finset E} (hS_sub : S_opt ⊆ D) (hS_cost : ∑ i ∈ S_opt, c i ≤ K)
    (hS₀_sub : S₀ ⊆ S_opt) (hS₀_card : S₀.card = 3) (hcard4 : 4 ≤ S_opt.card)
    (hS₀_gain : ∀ x ∈ S_opt \ S₀, f (insert x S₀) - f S₀ ≤ (1 / 3) * (f S₀ - f ∅)) :
    (1 - Real.exp (-1)) * f S_opt + Real.exp (-1) * f ∅ ≤
      f (greedySeedGreedySet f c D K S₀) := by
  let G := greedySeedGreedySeq f c D K S₀
  by_cases hle : f S_opt ≤ f (greedySeedGreedySet f c D K S₀)
  · exact approx_of_le hf_mono hle
  · push Not at hle
    let K' := K - ∑ i ∈ S₀, c i
    have hK'_pos : 0 < K' := by
      obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp
        (show 0 < (S_opt \ S₀).card by rw [Finset.card_sdiff_of_subset hS₀_sub]; omega)
      have hsum_diff := Finset.sum_sdiff hS₀_sub (f := c)
      have hcz₀ := Finset.single_le_sum (fun i hi ↦ (hc i (hS_sub (Finset.mem_sdiff.mp hi).1)).le)
        hz₀
      have hz₀_pos := hc z₀ (hS_sub (Finset.mem_sdiff.mp hz₀).1)
      dsimp [K']; linarith
    let GoodStep : ℕ → Prop := fun t ↦
      (greedySeedGreedyCandidates c D K (G t)).Nonempty ∧
        ∃ m ∈ greedySeedGreedyCandidates c D K (G t), G (t + 1) = insert m (G t) ∧
          ∀ x ∈ S_opt \ G t, (f (insert x (G t)) - f (G t)) / c x ≤
            (f (insert m (G t)) - f (G t)) / c m
    have hex_bad : ∃ t : ℕ, ¬ GoodStep t := ⟨D.card, fun hg ↦
      hg.1.ne_empty (greedySeedGreedyCandidates_end_empty f c K (hS₀_sub.trans hS_sub))⟩
    classical
    let tstar := Nat.find hex_bad
    have htstar_le := Nat.find_min' hex_bad
      (fun hg ↦ hg.1.ne_empty (greedySeedGreedyCandidates_end_empty f c K (hS₀_sub.trans hS_sub)))
    have hR_bound : ∀ S : Finset E, S₀ ⊆ S → ∑ x ∈ S_opt \ S, c x ≤ K' := fun S hS ↦ by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff subset_rfl hS)
        (fun i hi _ ↦ (hc i (hS_sub (Finset.mem_sdiff.mp hi).1)).le)
      have h2 := Finset.sum_sdiff hS₀_sub (f := c); dsimp [K']; linarith
    have hinv : ∀ s ≤ tstar, f S_opt - f (G s) ≤
        Real.exp (-1 * (∑ i ∈ G s, c i - ∑ i ∈ S₀, c i) / K') * (f S_opt - f S₀) :=
      fun s hs ↦ by
        induction s with
        | zero => simp [G]
        | succ k ih =>
          have hk : k < tstar := Nat.lt_of_succ_le hs
          have hgood : GoodStep k := by by_contra hbad; exact Nat.find_min hex_bad hk hbad
          rcases hgood with ⟨_, m, hmC, hGk1, hm_max⟩
          have hm_mem := mem_greedySeedGreedyCandidates_iff.mp hmC
          have hfk_le := (hf_mono (greedySeedGreedySeq_mono f c D K S₀
            (hk.le.trans htstar_le))).trans hle.le
          rw [hGk1]
          exact density_step_exp_accum hf_mono zero_le_one (weakSubmodular_of_isSubmodular hf_sub)
            (fun x hx ↦ hc x (hS_sub (Finset.mem_sdiff.mp hx).1)) (hc m hm_mem.1) hm_mem.2.1
            hm_max hK'_pos (hR_bound (G k) (greedySeedGreedySeq_mono f c D K S₀ (Nat.zero_le k)))
            hfk_le (ih hk.le)
    have hGtstar_lt := lt_of_le_of_lt
      (hf_mono (greedySeedGreedySeq_mono f c D K S₀ htstar_le)) hle
    let O := S_opt \ G tstar
    have hO_ne : O.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp; linarith [hf_mono (Finset.sdiff_eq_empty_iff_subset.mp hemp)]
    let C := greedySeedGreedyCandidates c D K (G tstar)
    have hbad_tstar : ¬ GoodStep tstar := Nat.find_spec hex_bad
    have hGt1 : G (tstar + 1) = greedySeedGreedyStep f c D K (G tstar) := rfl
    have hO_not_sub : ¬ (O ⊆ C) := fun hOC ↦ by
      obtain ⟨m, hmC, hGm, hm_max⟩ := exists_mem_greedySeedGreedyStep (f := f) (hO_ne.mono hOC)
      exact hbad_tstar ⟨hO_ne.mono hOC, m, hmC, hGt1.trans hGm, fun x hx ↦ hm_max x (hOC hx)⟩
    obtain ⟨xstar, hxstar_mem, hxstar_max⟩ := Finset.exists_max_image (O \ C)
      (fun x ↦ (f (insert x (G tstar)) - f (G tstar)) / c x) (Finset.sdiff_nonempty.mpr hO_not_sub)
    have hxstar_opt := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxstar_mem).1).1
    have hxstar_notG := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxstar_mem).1).2
    have hK_lt_xstar : K < ∑ i ∈ G tstar, c i + c xstar := by
      by_contra hnot
      exact (Finset.mem_sdiff.mp hxstar_mem).2 (mem_greedySeedGreedyCandidates_iff.mpr
        ⟨hS_sub hxstar_opt, hxstar_notG, not_lt.mp hnot⟩)
    have hxstar_all : ∀ x ∈ O, (f (insert x (G tstar)) - f (G tstar)) / c x ≤
        (f (insert xstar (G tstar)) - f (G tstar)) / c xstar := fun x hxO ↦ by
      by_cases hxC : x ∈ C
      · obtain ⟨m, hmC, hGm, hm_max⟩ := exists_mem_greedySeedGreedyStep (f := f) ⟨x, hxC⟩
        have hex_y : ∃ y ∈ O, (f (insert m (G tstar)) - f (G tstar)) / c m <
            (f (insert y (G tstar)) - f (G tstar)) / c y := by
          by_contra hno_y; push Not at hno_y
          exact hbad_tstar ⟨⟨x, hxC⟩, m, hmC, hGt1.trans hGm, hno_y⟩
        obtain ⟨y, hyO, hy_gt⟩ := hex_y
        exact (hm_max x hxC).trans (hy_gt.le.trans (hxstar_max y
          (Finset.mem_sdiff.mpr ⟨hyO, fun hyC ↦ by linarith [hm_max y hyC]⟩)))
      · exact hxstar_max x (Finset.mem_sdiff.mpr ⟨hxO, hxC⟩)
    have hS₀_Gt : S₀ ⊆ G tstar := greedySeedGreedySeq_mono f c D K S₀ (Nat.zero_le tstar)
    have hstep_xstar := density_step_exp_accum hf_mono zero_le_one
      (weakSubmodular_of_isSubmodular hf_sub)
      (fun x hx ↦ hc x (hS_sub (Finset.mem_sdiff.mp hx).1)) (hc xstar (hS_sub hxstar_opt))
      hxstar_notG hxstar_all hK'_pos (hR_bound (G tstar) hS₀_Gt) hGtstar_lt.le (hinv tstar le_rfl)
    have hexp_le : Real.exp (-1 * (∑ i ∈ insert xstar (G tstar), c i - ∑ i ∈ S₀, c i) / K') ≤
        Real.exp (-1) := by
      refine Real.exp_le_exp.mpr ?_
      rw [Finset.sum_insert hxstar_notG]
      have h1_le := (one_le_div hK'_pos).mpr (show K' ≤ c xstar + ∑ i ∈ G tstar, c i -
        ∑ i ∈ S₀, c i by dsimp [K']; linarith)
      rw [neg_mul, one_mul, neg_div]; linarith
    have hcomb_exp : f S_opt - f (insert xstar (G tstar)) ≤
        Real.exp (-1) * (f S_opt - f S₀) :=
      hstep_xstar.trans (mul_le_mul_of_nonneg_right hexp_le (sub_nonneg.mpr (hf_mono hS₀_sub)))
    have hdim_xstar : f (insert xstar (G tstar)) - f (G tstar) ≤ (1 / 3) * (f S₀ - f ∅) := by
      have hdim := hf_sub.marginalReturn_le_of_subset hS₀_Gt hxstar_notG
      rw [marginalReturn_def, marginalReturn_def] at hdim
      exact hdim.trans (hS₀_gain xstar
        (Finset.mem_sdiff.mpr ⟨hxstar_opt, fun hmem ↦ hxstar_notG (hS₀_Gt hmem)⟩))
    have hGt_end : f (G tstar) ≤ f (greedySeedGreedySet f c D K S₀) :=
      hf_mono (greedySeedGreedySeq_mono f c D K S₀ htstar_le)
    have hthird_le := mul_le_mul_of_nonneg_right
      (by linarith [Real.exp_neg_one_gt_d9] : (1 / 3 : ℝ) ≤ Real.exp (-1))
      (sub_nonneg.mpr (hf_mono (Finset.empty_subset S₀)))
    linarith

/-- **3-Subset Partial Enumeration Knapsack Greedy Guarantee**: for monotone submodular `f`,
positive costs on `D`, and `0 ≤ K`, every feasible `S_opt ⊆ D` with `∑ i ∈ S_opt, c i ≤ K`
satisfies `(1 - exp(-1)) * f S_opt + exp(-1) * f ∅ ≤ f (greedyKnapsackEnumSet f c D K)`. -/
theorem greedyKnapsackEnumSet_approx {f : Finset E → ℝ} (hf_mono : Monotone f)
    (hf_sub : TauCeti.IsSubmodular f) {c : E → ℝ} {D : Finset E} (hc : ∀ i ∈ D, 0 < c i)
    {K : ℝ} (hK : 0 ≤ K) {S_opt : Finset E} (hS_sub : S_opt ⊆ D)
    (hS_cost : ∑ i ∈ S_opt, c i ≤ K) :
    (1 - Real.exp (-1)) * f S_opt + Real.exp (-1) * f ∅ ≤
      f (greedyKnapsackEnumSet f c D K) := by
  have hseeds_ne : (greedyKnapsackSeeds c D K).Nonempty :=
    ⟨∅, mem_greedyKnapsackSeeds_iff.mpr ⟨Finset.empty_subset D, by simp, by simp [hK]⟩⟩
  have henum_ge : ∀ S₀ ∈ greedyKnapsackSeeds c D K,
      f (greedySeedGreedySet f c D K S₀) ≤ f (greedyKnapsackEnumSet f c D K) := fun S₀ hS₀ ↦ by
    rw [greedyKnapsackEnumSet, dite_eq_left_of_eq_true (eq_true hseeds_ne)]
    exact (Classical.choose_spec (Finset.exists_max_image (greedyKnapsackSeeds c D K)
      (fun S ↦ f (greedySeedGreedySet f c D K S)) hseeds_ne)).2 S₀ hS₀
  by_cases hcard3 : S_opt.card ≤ 3
  · have hsub_end : S_opt ⊆ greedySeedGreedySet f c D K S_opt := by
      simpa [greedySeedGreedySet] using greedySeedGreedySeq_mono f c D K S_opt (Nat.zero_le D.card)
    exact approx_of_le hf_mono ((hf_mono hsub_end).trans
      (henum_ge S_opt (mem_greedyKnapsackSeeds_iff.mpr ⟨hS_sub, hcard3, hS_cost⟩)))
  · have hcard4 : 4 ≤ S_opt.card := by omega
    obtain ⟨S₀, hS₀_sub, hS₀_card, hS₀_gain⟩ := exists_three_seed_of_four_le hf_sub hcard4
    have hS₀_cost := (Finset.sum_le_sum_of_subset_of_nonneg hS₀_sub
      fun i hi _ ↦ (hc i (hS_sub hi)).le).trans hS_cost
    exact (greedySeedGreedy_four_le_approx hf_mono hf_sub hc hS_sub hS_cost
      hS₀_sub hS₀_card hcard4 hS₀_gain).trans
      (henum_ge S₀ (mem_greedyKnapsackSeeds_iff.mpr ⟨hS₀_sub.trans hS_sub, hS₀_card.le, hS₀_cost⟩))

end PartialEnumerationGreedy

end Optimization
