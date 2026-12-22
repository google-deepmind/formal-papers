module

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Antichain

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Non-Dominated Sorting, Crowding Distance, and Environmental Selection

Order-theoretic NSGA-II non-dominated sorting over finite populations in preordered spaces,
Deb et al. (2002) crowding distance in `WithTop ℝ`, and crowded-comparison selection:

- `frontZero`: Pareto-minimal front of `P : Finset U` (`mem_frontZero_iff_isEfficient`,
  `frontZero_antichain`, `frontZero_nonempty_of_nonempty`, `frontZero_eq_self_iff`).
- `nonDominatedLayers`, `nonDominatedRank`: recursive layer peeling by `P.card`, pairwise
  disjointness, `nonDominatedLayers_biUnion_eq`, `exists_dom_in_prev_layer`, and
  `nonDominatedRank_lt_of_lt`.
- `coordCrowding`, `crowdingDistance`: deterministic lexicographic sort refined by
  `[LinearOrder U]`, `⊤` boundaries, zero-range guard, nonnegativity, strict
  extremality/interior finiteness, and `crowdingDistance_affine_invariant`.
- `layerCrowding`, `nsga2Le`, `nsga2Select`: within-layer crowding, `(rank, -crowding, u)`
  order, `card_nsga2Select`, `frontZero_subset_nsga2Select`, `nsga2Select_subset_frontZero`,
  and `frontZero_nsga2Select_eq_of_le`.
- Concrete `Fin 4` bi-objective witnesses: 3-layer decomposition, `⊤` vs finite crowding
  distances, zero-range guard, elitism, and `N < (frontZero R J).card` sharpness.

## Main declarations

`Multiobjective.frontZero`, `Multiobjective.mem_frontZero_iff`,
`Multiobjective.mem_frontZero_iff_isEfficient`, `Multiobjective.frontZero_subset`,
`Multiobjective.frontZero_antichain`, `Multiobjective.frontZero_nonempty_of_nonempty`,
`Multiobjective.frontZero_eq_self_iff`, `Multiobjective.nonDominatedLayers`,
`Multiobjective.nonDominatedRank`, `Multiobjective.nonDominatedLayers_empty`,
`Multiobjective.nonDominatedLayers_nonempty_mem`,
`Multiobjective.nonDominatedLayers_pairwise_disjoint`,
`Multiobjective.nonDominatedLayers_biUnion_eq`, `Multiobjective.nonDominatedLayers_antichain`,
`Multiobjective.nonDominatedLayers_head?`, `Multiobjective.exists_dom_in_prev_layer`,
`Multiobjective.nonDominatedRank_eq_zero_iff`, `Multiobjective.nonDominatedRank_lt_of_lt`,
`Multiobjective.coordSorted`, `Multiobjective.coordCrowding`, `Multiobjective.crowdingDistance`,
`Multiobjective.crowdingDistance_nonneg`, `Multiobjective.crowdingDistance_eq_top_of_strictMin`,
`Multiobjective.crowdingDistance_eq_top_of_strictMax`,
`Multiobjective.crowdingDistance_lt_top_of_strictInterior`,
`Multiobjective.crowdingDistance_affine_invariant`, `Multiobjective.layerCrowding`,
`Multiobjective.nsga2Le`, `Multiobjective.nsga2Select`, `Multiobjective.nsga2Select_subset`,
`Multiobjective.card_nsga2Select`, `Multiobjective.frontZero_subset_nsga2Select`,
`Multiobjective.nsga2Select_subset_frontZero`, `Multiobjective.frontZero_nsga2Select_eq_of_le`,
`Multiobjective.witnessThreeLayerJ`, `Multiobjective.witnessCrowdingJ`,
`Multiobjective.nonDominatedLayers_witnessThreeLayerJ`, `Multiobjective.ranks_witnessThreeLayerJ`,
`Multiobjective.elitism_witnessThreeLayerJ`, `Multiobjective.sharpness_witnessThreeLayerJ`,
`Multiobjective.crowdingDistance_witnessCrowdingJ_zero`,
`Multiobjective.crowdingDistance_witnessCrowdingJ_one`,
`Multiobjective.crowdingDistance_witnessCrowdingJ_two`,
`Multiobjective.crowdingDistance_witnessCrowdingJ_three`,
`Multiobjective.nsga2Select_witnessCrowdingJ_three`.

## References

* Md. Mahfujur Rahman, Alistair Barros, Raja Jurdak, Darshika Koggalahewa, *EVTradeMatch: A
  Mobility-Aware Multi-Objective Matching Framework for EV--EV Energy Trading*, arXiv:2609.10551
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Multiobjective

/-! ### First non-dominated front -/

section FirstFront
variable {U ι α : Type*} [Preorder α]

/-- The first non-dominated front of `P : Finset U` for `J : U → ι → α`. -/
@[expose] noncomputable def frontZero (P : Finset U) (J : U → ι → α) : Finset U := by
  classical exact P.filter fun u ↦ ∀ v ∈ P, ¬ J v < J u

/-- Definitional equality for `Multiobjective.frontZero`. -/
theorem frontZero_def (P : Finset U) (J : U → ι → α) :
    frontZero P J = (by classical exact P.filter fun u ↦ ∀ v ∈ P, ¬ J v < J u) := rfl

/-- Membership characterization for `Multiobjective.frontZero`. -/
@[simp, grind =] theorem mem_frontZero_iff {P : Finset U} {J : U → ι → α} {u : U} :
    u ∈ frontZero P J ↔ u ∈ P ∧ ∀ v ∈ P, ¬ J v < J u := by classical simp [frontZero_def]

/-- Equivalence between `u ∈ frontZero P J` and Pareto efficiency on `(P : Set U)`. -/
theorem mem_frontZero_iff_isEfficient {P : Finset U} {J : U → ι → α} {u : U} :
    u ∈ frontZero P J ↔ IsEfficient (P : Set U) J u := by
  simp only [mem_frontZero_iff, isEfficient_iff, Finset.mem_coe]

/-- The first non-dominated front of `∅` is `∅`. -/
@[simp] theorem frontZero_empty (J : U → ι → α) : frontZero (∅ : Finset U) J = ∅ := by ext u; simp

/-- `frontZero P J` is a subset of `P`. -/
theorem frontZero_subset (P : Finset U) (J : U → ι → α) : frontZero P J ⊆ P :=
  fun _ hu ↦ (mem_frontZero_iff.mp hu).1

/-- No element of `frontZero P J` strictly dominates another element of `frontZero P J`. -/
theorem frontZero_antichain (P : Finset U) (J : U → ι → α) :
    ∀ u ∈ frontZero P J, ∀ v ∈ frontZero P J, ¬ J u < J v :=
  fun u hu _ hv ↦ (mem_frontZero_iff.mp hv).2 u (frontZero_subset P J hu)

/-- `frontZero P J` is an antichain under strict objective dominance. -/
theorem isAntichain_frontZero (P : Finset U) (J : U → ι → α) :
    IsAntichain (fun u v ↦ J u < J v) (frontZero P J : Set U) :=
  fun u hu v hv _ ↦ frontZero_antichain P J u hu v hv

/-- Every nonempty finite population has a nonempty first non-dominated front. -/
theorem frontZero_nonempty_of_nonempty {P : Finset U} (hP : P.Nonempty) (J : U → ι → α) :
    (frontZero P J).Nonempty := by
  obtain ⟨u, huP, hmin⟩ := P.exists_minimalFor J hP
  exact ⟨u, mem_frontZero_iff.mpr ⟨huP, fun _ hv hlt ↦ hlt.not_ge (hmin hv hlt.le)⟩⟩

/-- Every `u ∈ P` outside `frontZero P J` is strictly dominated by some `v ∈ frontZero P J`. -/
theorem exists_dom_in_frontZero {P : Finset U} {J : U → ι → α} {u : U}
    (hu : u ∈ P) (hnot : u ∉ frontZero P J) : ∃ v ∈ frontZero P J, J v < J u := by
  classical
  have hQne : (P.filter fun w ↦ J w < J u).Nonempty := by
    by_contra hQ; rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hQ
    exact hnot (mem_frontZero_iff.mpr ⟨hu, hQ⟩)
  obtain ⟨v, hvQ, hvmin⟩ := (P.filter fun w ↦ J w < J u).exists_minimalFor J hQne
  rw [Finset.mem_filter] at hvQ
  refine ⟨v, mem_frontZero_iff.mpr ⟨hvQ.1, fun w hw hlt ↦ ?_⟩, hvQ.2⟩
  exact hlt.not_ge (hvmin (Finset.mem_filter.mpr ⟨hw, hlt.trans hvQ.2⟩) hlt.le)

/-- External stability of `frontZero`: every `u ∈ P` is dominated by some `v ∈ frontZero P J`. -/
theorem exists_mem_frontZero_le {P : Finset U} {J : U → ι → α} {u : U} (hu : u ∈ P) :
    ∃ v ∈ frontZero P J, J v ≤ J u := by
  by_cases h : u ∈ frontZero P J
  · exact ⟨u, h, le_rfl⟩
  · obtain ⟨v, hv, hlt⟩ := exists_dom_in_frontZero hu h
    exact ⟨v, hv, hlt.le⟩

/-- `frontZero P J = P` iff no member of `P` strictly dominates another. -/
theorem frontZero_eq_self_iff {P : Finset U} {J : U → ι → α} :
    frontZero P J = P ↔ ∀ u ∈ P, ∀ v ∈ P, ¬ J v < J u :=
  ⟨fun h _ hu v hv ↦ (mem_frontZero_iff.mp (h.symm ▸ hu)).2 v hv,
   fun h ↦ Finset.Subset.antisymm (frontZero_subset P J) fun u hu ↦
     mem_frontZero_iff.mpr ⟨hu, h u hu⟩⟩

end FirstFront

/-! ### Recursive non-dominated layer decomposition and rank -/

section NonDominatedLayers
variable {U ι α : Type*} [Preorder α]

private theorem mem_peel_iff {P : Finset U} {J : U → ι → α} {u : U} :
    u ∈ @Finset.filter U (fun x ↦ x ∉ frontZero P J) (Classical.decPred _) P ↔
      u ∈ P ∧ u ∉ frontZero P J := @Finset.mem_filter _ _ (Classical.decPred _) _ _

private theorem peel_subset (P : Finset U) (J : U → ι → α) :
    @Finset.filter U (fun x ↦ x ∉ frontZero P J) (Classical.decPred _) P ⊆ P :=
  @Finset.filter_subset _ _ (Classical.decPred _) _

private theorem card_peel_lt {P : Finset U} (hP : P.Nonempty) (J : U → ι → α) :
    (@Finset.filter U (fun u ↦ u ∉ frontZero P J) (Classical.decPred _) P).card < P.card := by
  obtain ⟨u₀, hu₀⟩ := frontZero_nonempty_of_nonempty hP J
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨peel_subset P J, fun h ↦
    (mem_peel_iff.mp (h.symm ▸ frontZero_subset P J hu₀)).2 hu₀⟩)

/-- Recursive NSGA-II non-dominated layer decomposition of `P : Finset U` ordered from front `0`
(`frontZero P J`) outward, by well-founded recursion on `P.card`. -/
noncomputable def nonDominatedLayers (P : Finset U) (J : U → ι → α) : List (Finset U) :=
  if 0 < P.card then frontZero P J ::
    nonDominatedLayers (@Finset.filter U (fun u ↦ u ∉ frontZero P J) (Classical.decPred _) P) J
  else []
termination_by P.card
decreasing_by
  obtain ⟨u₀, hu₀⟩ := frontZero_nonempty_of_nonempty (Finset.card_pos.mp ‹0 < P.card›) J
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨peel_subset P J, fun heq ↦
    (mem_peel_iff.mp (heq.symm ▸ frontZero_subset P J hu₀)).2 hu₀⟩)

private theorem nonDominatedLayers_cons_peel {P : Finset U} (hP : P.Nonempty) (J : U → ι → α) :
    nonDominatedLayers P J = frontZero P J :: nonDominatedLayers
      (@Finset.filter U (fun u ↦ u ∉ frontZero P J) (Classical.decPred _) P) J := by
  rw [nonDominatedLayers, ite_eq_left (Finset.card_pos.mpr hP)]

/-- The non-dominated layer decomposition of `∅` is `[]`. -/
@[simp] theorem nonDominatedLayers_empty (J : U → ι → α) :
    nonDominatedLayers (∅ : Finset U) J = [] := by rw [nonDominatedLayers, ite_eq_right (by simp)]

/-- Recursive unfolding of `nonDominatedLayers P J` for a nonempty finite population `P`. -/
theorem nonDominatedLayers_of_nonempty [DecidableEq U] {P : Finset U} (hP : P.Nonempty)
    (J : U → ι → α) :
    nonDominatedLayers P J = frontZero P J :: nonDominatedLayers (P \ frontZero P J) J := by
  rw [nonDominatedLayers_cons_peel hP J]; congr 2; ext u; simp

/-- For a nonempty population `P`, the head of `nonDominatedLayers P J` is `frontZero P J`. -/
theorem nonDominatedLayers_head? {P : Finset U} (hP : P.Nonempty) (J : U → ι → α) :
    (nonDominatedLayers P J).head? = some (frontZero P J) := by
  rw [nonDominatedLayers_cons_peel hP J, List.head?_cons]

/-- Peeling the first non-dominated front from `P` yields the tail of `nonDominatedLayers P J`. -/
theorem tail_nonDominatedLayers [DecidableEq U] (P : Finset U) (J : U → ι → α) :
    (nonDominatedLayers P J).tail = nonDominatedLayers (P \ frontZero P J) J := by
  by_cases hP : P.Nonempty
  · rw [nonDominatedLayers_of_nonempty hP J, List.tail_cons]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP, nonDominatedLayers_empty,
      Finset.empty_sdiff, nonDominatedLayers_empty, List.tail_nil]

/-- The number of non-dominated layers of `P` never exceeds `P.card`. -/
theorem length_nonDominatedLayers_le_card (P : Finset U) (J : U → ι → α) :
    (nonDominatedLayers P J).length ≤ P.card := by
  by_cases hP : P.Nonempty
  · rw [nonDominatedLayers_cons_peel hP J, List.length_cons]
    have _hc := card_peel_lt hP J
    have ih := length_nonDominatedLayers_le_card
      (@Finset.filter U (fun u ↦ u ∉ frontZero P J) (Classical.decPred _) P) J
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP, nonDominatedLayers_empty]
    simp
termination_by P.card

private theorem exists_subset_of_mem_nonDominatedLayers {P : Finset U} {J : U → ι → α}
    {F : Finset U} (hF : F ∈ nonDominatedLayers P J) :
    ∃ Q : Finset U, Q.Nonempty ∧ Q ⊆ P ∧ F = frontZero Q J := by
  by_cases hP : P.Nonempty
  · rw [nonDominatedLayers_cons_peel hP J, List.mem_cons] at hF
    rcases hF with rfl | hF
    · exact ⟨P, hP, Finset.Subset.rfl, rfl⟩
    · have _hc := card_peel_lt hP J
      obtain ⟨Q, hQ, hQP, rfl⟩ := exists_subset_of_mem_nonDominatedLayers hF
      exact ⟨Q, hQ, hQP.trans (peel_subset P J), rfl⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP, nonDominatedLayers_empty] at hF; simp at hF
termination_by P.card

/-- Every front in `nonDominatedLayers P J` is nonempty. -/
theorem nonDominatedLayers_nonempty_mem (P : Finset U) (J : U → ι → α) :
    ∀ F ∈ nonDominatedLayers P J, F.Nonempty := fun _ hF ↦ by
  obtain ⟨Q, hQ, -, rfl⟩ := exists_subset_of_mem_nonDominatedLayers hF
  exact frontZero_nonempty_of_nonempty hQ J

/-- Every layer in `nonDominatedLayers P J` is an antichain under strict objective dominance. -/
theorem nonDominatedLayers_antichain (P : Finset U) (J : U → ι → α) :
    ∀ F ∈ nonDominatedLayers P J, ∀ u ∈ F, ∀ v ∈ F, ¬ J u < J v := fun _ hF ↦ by
  obtain ⟨Q, -, -, rfl⟩ := exists_subset_of_mem_nonDominatedLayers hF
  exact frontZero_antichain Q J

/-- Every layer in `nonDominatedLayers P J` is an `IsAntichain` under strict dominance. -/
theorem isAntichain_mem_nonDominatedLayers (P : Finset U) (J : U → ι → α) :
    ∀ F ∈ nonDominatedLayers P J, IsAntichain (fun u v ↦ J u < J v) (F : Set U) :=
  fun F hF _ hu _ hv _ ↦ nonDominatedLayers_antichain P J F hF _ hu _ hv

private theorem subset_of_mem_nonDominatedLayers (P : Finset U) (J : U → ι → α) :
    ∀ F ∈ nonDominatedLayers P J, F ⊆ P := fun _ hF ↦ by
  obtain ⟨Q, -, hQP, rfl⟩ := exists_subset_of_mem_nonDominatedLayers hF
  exact (frontZero_subset Q J).trans hQP

/-- The fronts in `nonDominatedLayers P J` are pairwise disjoint. -/
theorem nonDominatedLayers_pairwise_disjoint (P : Finset U) (J : U → ι → α) :
    (nonDominatedLayers P J).Pairwise Disjoint := by
  by_cases hP : P.Nonempty
  · rw [nonDominatedLayers_cons_peel hP J, List.pairwise_cons]
    refine ⟨fun F hF ↦ Finset.disjoint_left.mpr fun _ huF huG ↦
      (mem_peel_iff.mp (subset_of_mem_nonDominatedLayers _ J F hF huG)).2 huF, ?_⟩
    have _hc := card_peel_lt hP J; exact nonDominatedLayers_pairwise_disjoint _ J
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP, nonDominatedLayers_empty]; exact List.Pairwise.nil
termination_by P.card

/-- Membership in `P` is equivalent to belonging to some layer of `nonDominatedLayers P J`. -/
theorem mem_iff_exists_mem_nonDominatedLayers {P : Finset U} {J : U → ι → α} {u : U} :
    u ∈ P ↔ ∃ F ∈ nonDominatedLayers P J, u ∈ F := by
  by_cases hP : P.Nonempty
  · rw [nonDominatedLayers_cons_peel hP J]
    have _hc := card_peel_lt hP J
    have ih := mem_iff_exists_mem_nonDominatedLayers
      (P := @Finset.filter U (fun u ↦ u ∉ frontZero P J) (Classical.decPred _) P) (J := J) (u := u)
    refine ⟨fun huP ↦ ?_, fun ⟨F, hF, huF⟩ ↦ subset_of_mem_nonDominatedLayers P J F
      (by rw [nonDominatedLayers_cons_peel hP J]; exact hF) huF⟩
    by_cases huF : u ∈ frontZero P J
    · exact ⟨frontZero P J, List.mem_cons_self, huF⟩
    · obtain ⟨F, hF, huF'⟩ := ih.mp (mem_peel_iff.mpr ⟨huP, huF⟩)
      exact ⟨F, List.mem_cons_of_mem _ hF, huF'⟩
  · have hPe : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP; subst hPe; simp
termination_by P.card

/-- The layers in `nonDominatedLayers P J` partition `P`. -/
theorem nonDominatedLayers_biUnion_eq [DecidableEq U] (P : Finset U) (J : U → ι → α) :
    (nonDominatedLayers P J).toFinset.biUnion id = P := by
  ext u; simp only [Finset.mem_biUnion, List.mem_toFinset, id_eq]
  exact mem_iff_exists_mem_nonDominatedLayers.symm

/-- Every element in layer `k + 1` is strictly dominated by at least one element in layer `k`. -/
theorem exists_dom_in_prev_layer {P : Finset U} {J : U → ι → α} {k : ℕ}
    (hk : k + 1 < (nonDominatedLayers P J).length)
    {u : U} (hu : u ∈ (nonDominatedLayers P J)[k + 1]) :
    ∃ v ∈ (nonDominatedLayers P J)[k], J v < J u := by
  by_cases hP : P.Nonempty
  · have hcons := nonDominatedLayers_cons_peel hP J
    cases k with
    | zero =>
      simp only [hcons, List.getElem_cons_succ, List.getElem_cons_zero] at hu ⊢
      obtain ⟨huP, hunot⟩ := mem_peel_iff.mp
        (subset_of_mem_nonDominatedLayers _ J _ (List.getElem_mem _) hu)
      exact exists_dom_in_frontZero huP hunot
    | succ k' =>
      have hk' : k' + 1 < (nonDominatedLayers
          (@Finset.filter U (fun u ↦ u ∉ frontZero P J) (Classical.decPred _) P) J).length := by
        simpa [hcons] using hk
      have _hc := card_peel_lt hP J
      have hu' : u ∈ (nonDominatedLayers
          (@Finset.filter U (fun u ↦ u ∉ frontZero P J) (Classical.decPred _) P) J)[k' + 1] := by
        simpa [hcons] using hu
      simpa [hcons] using exists_dom_in_prev_layer hk' hu'
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP, nonDominatedLayers_empty] at hk; simp at hk
termination_by P.card

/-- Zero-based non-dominated front rank of `u` in `P` (`(nonDominatedLayers P J).length` when
`u ∉ P`). -/
@[expose] noncomputable def nonDominatedRank (P : Finset U) (J : U → ι → α) (u : U) : ℕ := by
  classical exact (nonDominatedLayers P J).findIdx fun F ↦ u ∈ F

/-- Definitional equality for `Multiobjective.nonDominatedRank`. -/
theorem nonDominatedRank_def (P : Finset U) (J : U → ι → α) (u : U) :
    nonDominatedRank P J u =
      (by classical exact (nonDominatedLayers P J).findIdx fun F ↦ u ∈ F) := rfl

private theorem nonDominatedRank_of_nonempty {P : Finset U} (hP : P.Nonempty) (J : U → ι → α)
    (u : U) : nonDominatedRank P J u = (by
      classical
      exact if u ∈ frontZero P J then 0 else nonDominatedRank
        (@Finset.filter U (fun x ↦ x ∉ frontZero P J) (Classical.decPred _) P) J u + 1) := by
  classical simp [nonDominatedRank_def, nonDominatedLayers_cons_peel hP J, List.findIdx_cons]

/-- Any `u ∈ P` has non-dominated rank strictly less than `(nonDominatedLayers P J).length`. -/
theorem nonDominatedRank_lt_length {P : Finset U} {J : U → ι → α} {u : U} (hu : u ∈ P) :
    nonDominatedRank P J u < (nonDominatedLayers P J).length := by
  classical
  obtain ⟨F, hF, huF⟩ := (mem_iff_exists_mem_nonDominatedLayers (P := P) (J := J)).mp hu
  rw [nonDominatedRank_def, List.findIdx_lt_length]; exact ⟨F, hF, decide_eq_true huF⟩

/-- Every `u ∈ P` belongs to the layer indexed by `nonDominatedRank P J u`. -/
theorem getElem_nonDominatedLayers_nonDominatedRank {P : Finset U} {J : U → ι → α} {u : U}
    (hu : u ∈ P) :
    u ∈ (nonDominatedLayers P J)[nonDominatedRank P J u]'(nonDominatedRank_lt_length hu) := by
  classical
  have hget : decide (u ∈ (nonDominatedLayers P J)[
      (nonDominatedLayers P J).findIdx fun F ↦ decide (u ∈ F)]'(by
        simpa [nonDominatedRank_def] using nonDominatedRank_lt_length (P := P) (J := J) hu)) =
      true := List.findIdx_getElem (xs := nonDominatedLayers P J) (p := fun F ↦ decide (u ∈ F))
  exact decide_eq_true_eq.mp hget

/-- If `u` belongs to layer `k` of `nonDominatedLayers P J`, then `nonDominatedRank P J u = k`. -/
theorem nonDominatedRank_eq_of_mem_getElem {P : Finset U} {J : U → ι → α} {u : U} {k : ℕ}
    (hk : k < (nonDominatedLayers P J).length) (hu : u ∈ (nonDominatedLayers P J)[k]) :
    nonDominatedRank P J u = k := by
  have huP : u ∈ P :=
    (mem_iff_exists_mem_nonDominatedLayers (P := P) (J := J)).mpr ⟨_, List.getElem_mem hk, hu⟩
  have hr := nonDominatedRank_lt_length (P := P) (J := J) huP
  have hur := getElem_nonDominatedLayers_nonDominatedRank (J := J) huP
  by_contra hne
  have hdisj := List.pairwise_iff_getElem.mp (nonDominatedLayers_pairwise_disjoint P J)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Finset.disjoint_left.mp (hdisj _ _ hr hk hlt) hur hu
  · exact Finset.disjoint_left.mp (hdisj _ _ hk hr hgt) hu hur

/-- On a nonempty population `P`, `nonDominatedRank P J u = 0` iff `u ∈ frontZero P J`. -/
theorem nonDominatedRank_eq_zero_iff_of_nonempty {P : Finset U} (hP : P.Nonempty)
    {J : U → ι → α} {u : U} : nonDominatedRank P J u = 0 ↔ u ∈ frontZero P J := by
  classical rw [nonDominatedRank_of_nonempty hP]; by_cases h : u ∈ frontZero P J <;> simp [h]

/-- For `u ∈ P`, `nonDominatedRank P J u = 0` iff `u ∈ frontZero P J`. -/
theorem nonDominatedRank_eq_zero_iff {P : Finset U} {J : U → ι → α} {u : U} (hu : u ∈ P) :
    nonDominatedRank P J u = 0 ↔ u ∈ frontZero P J :=
  nonDominatedRank_eq_zero_iff_of_nonempty ⟨u, hu⟩

/-- If `v ∈ P` strictly dominates `u ∈ P`, then `v` has strictly smaller non-dominated rank. -/
theorem nonDominatedRank_lt_of_lt {P : Finset U} {J : U → ι → α} {u v : U}
    (hu : u ∈ P) (hv : v ∈ P) (hlt : J v < J u) :
    nonDominatedRank P J v < nonDominatedRank P J u := by
  classical
  have hP : P.Nonempty := ⟨u, hu⟩
  have huNot : u ∉ frontZero P J := fun h ↦ (mem_frontZero_iff.mp h).2 v hv hlt
  have huPeel : u ∈ @Finset.filter U (fun x ↦ x ∉ frontZero P J) (Classical.decPred _) P :=
    mem_peel_iff.mpr ⟨hu, huNot⟩
  rw [nonDominatedRank_of_nonempty hP J u, nonDominatedRank_of_nonempty hP J v, ite_eq_right huNot]
  by_cases hvF : v ∈ frontZero P J
  · rw [ite_eq_left hvF]; exact Nat.succ_pos _
  · rw [ite_eq_right hvF]
    have hvPeel : v ∈ @Finset.filter U (fun x ↦ x ∉ frontZero P J) (Classical.decPred _) P :=
      mem_peel_iff.mpr ⟨hv, hvF⟩
    have _hc := card_peel_lt hP J
    exact Nat.succ_lt_succ (nonDominatedRank_lt_of_lt huPeel hvPeel hlt)
termination_by P.card

end NonDominatedLayers

/-! ### Coordinatewise and total crowding distance -/

section CrowdingDistance

private theorem coordRel_trans {U : Type*} [LinearOrder U] (g : U → ℝ) {u v w : U}
    (h1 : g u < g v ∨ g u = g v ∧ u ≤ v) (h2 : g v < g w ∨ g v = g w ∧ v ≤ w) :
    g u < g w ∨ g u = g w ∧ u ≤ w := by
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, h1.trans h2⟩

private theorem coordRel_antisymm {U : Type*} [LinearOrder U] (g : U → ℝ) (u v : U)
    (huv : g u < g v ∨ g u = g v ∧ u ≤ v) (hvu : g v < g u ∨ g v = g u ∧ v ≤ u) : u = v := by
  rcases huv with huv | ⟨_, huv⟩ <;> rcases hvu with hvu | ⟨_, hvu⟩
  · exact absurd (huv.trans hvu) (lt_irrefl _)
  · exact absurd huv (by linarith)
  · exact absurd hvu (by linarith)
  · exact le_antisymm huv hvu

private theorem coordRel_total {U : Type*} [LinearOrder U] (g : U → ℝ) (u v : U) :
    (g u < g v ∨ g u = g v ∧ u ≤ v) ∨ (g v < g u ∨ g v = g u ∧ v ≤ u) := by
  rcases lt_trichotomy (g u) (g v) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total u v with hu | hv
    · exact Or.inl (Or.inr ⟨h, hu⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hv⟩)
  · exact Or.inr (Or.inl h)

/-- Deterministic enumeration of `F : Finset U` sorted ascending by `g : U → ℝ` and
tie-broken ascending by `[LinearOrder U]`. -/
@[expose] noncomputable def coordSorted {U : Type*} [LinearOrder U]
    (F : Finset U) (g : U → ℝ) : List U := by
  classical
  exact @Finset.sort U F (fun u v ↦ g u < g v ∨ g u = g v ∧ u ≤ v) (Classical.decRel _)
    ⟨fun _ _ _ h1 h2 ↦ by
      rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
      · exact Or.inl (h1.trans h2)
      · exact Or.inl (e2 ▸ h1)
      · exact Or.inl (e1.symm ▸ h2)
      · exact Or.inr ⟨e1.trans e2, h1.trans h2⟩⟩
    ⟨fun _ _ h1 h2 ↦ by
      rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact absurd h1 (by rw [e2]; exact lt_irrefl _)
      · exact absurd h2 (by rw [e1]; exact lt_irrefl _)
      · exact le_antisymm h1 h2⟩
    ⟨fun u v ↦ by
      rcases lt_trichotomy (g u) (g v) with h | h | h
      · exact Or.inl (Or.inl h)
      · rcases le_total u v with hu | hv
        · exact Or.inl (Or.inr ⟨h, hu⟩)
        · exact Or.inr (Or.inr ⟨h.symm, hv⟩)
      · exact Or.inr (Or.inl h)⟩

@[simp] theorem mem_coordSorted {U : Type*} [LinearOrder U] {F : Finset U} {g : U → ℝ} {u : U} :
    u ∈ coordSorted F g ↔ u ∈ F := by
  classical
  exact @Finset.mem_sort U F (fun x y ↦ g x < g y ∨ g x = g y ∧ x ≤ y) (Classical.decRel _)
    ⟨fun _ _ _ ↦ coordRel_trans g⟩ ⟨coordRel_antisymm g⟩ ⟨coordRel_total g⟩ u

@[simp] theorem length_coordSorted {U : Type*} [LinearOrder U] (F : Finset U) (g : U → ℝ) :
    (coordSorted F g).length = F.card := by
  classical
  exact @Finset.length_sort U F (fun x y ↦ g x < g y ∨ g x = g y ∧ x ≤ y) (Classical.decRel _)
    ⟨fun _ _ _ ↦ coordRel_trans g⟩ ⟨coordRel_antisymm g⟩ ⟨coordRel_total g⟩

theorem nodup_coordSorted {U : Type*} [LinearOrder U] (F : Finset U) (g : U → ℝ) :
    (coordSorted F g).Nodup := by
  classical
  exact @Finset.sort_nodup U F (fun x y ↦ g x < g y ∨ g x = g y ∧ x ≤ y) (Classical.decRel _)
    ⟨fun _ _ _ ↦ coordRel_trans g⟩ ⟨coordRel_antisymm g⟩ ⟨coordRel_total g⟩

theorem pairwise_coordSorted {U : Type*} [LinearOrder U] (F : Finset U) (g : U → ℝ) :
    (coordSorted F g).Pairwise (fun u v ↦ g u < g v ∨ g u = g v ∧ u ≤ v) := by
  classical
  exact @Finset.pairwise_sort U F (fun x y ↦ g x < g y ∨ g x = g y ∧ x ≤ y) (Classical.decRel _)
    ⟨fun _ _ _ ↦ coordRel_trans g⟩ ⟨coordRel_antisymm g⟩ ⟨coordRel_total g⟩

private theorem coordSorted_val_eq {U : Type*} [LinearOrder U] (F : Finset U) (g : U → ℝ) :
    (coordSorted F g : Multiset U) = F.val := by
  classical
  exact @Finset.sort_eq U F (fun x y ↦ g x < g y ∨ g x = g y ∧ x ≤ y) (Classical.decRel _)
    ⟨fun _ _ _ ↦ coordRel_trans g⟩ ⟨coordRel_antisymm g⟩ ⟨coordRel_total g⟩

private theorem coordSorted_eq_of_pairwise {U : Type*} [LinearOrder U]
    {F : Finset U} {g : U → ℝ} {l : List U} (hl : l.Nodup) (hF : l.toFinset = F)
    (hp : l.Pairwise (fun u v ↦ g u < g v ∨ g u = g v ∧ u ≤ v)) : coordSorted F g = l := by
  have hperm : List.Perm (coordSorted F g) l := by
    rw [← Multiset.coe_eq_coe, coordSorted_val_eq, ← hF, List.toFinset_val, hl.dedup]
  exact hperm.eq_of_pairwise (fun a b _ _ ↦ coordRel_antisymm g a b) (pairwise_coordSorted F g) hp

private theorem coordSorted_getElem_le {U : Type*} [LinearOrder U] (F : Finset U) (g : U → ℝ)
    {i j : ℕ} (hi : i < (coordSorted F g).length) (hj : j < (coordSorted F g).length)
    (hij : i ≤ j) : g (coordSorted F g)[i] ≤ g (coordSorted F g)[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · rcases (List.pairwise_iff_getElem.mp (pairwise_coordSorted F g)) i j hi hj hlt with h | h
    · exact h.le
    · exact h.1.le

private theorem coordSorted_affine {U : Type*} [LinearOrder U] (F : Finset U) {g : U → ℝ}
    {a b : ℝ} (ha : 0 < a) : coordSorted F (fun x ↦ a * g x + b) = coordSorted F g := by
  have hrel : ∀ u v : U, (a * g u + b < a * g v + b ∨ a * g u + b = a * g v + b ∧ u ≤ v) ↔
      (g u < g v ∨ g u = g v ∧ u ≤ v) := fun u v ↦ by
    simp only [add_lt_add_iff_right, mul_lt_mul_iff_right₀ ha, add_left_inj,
      mul_eq_mul_left_iff, ha.ne', or_false]
  have hp1 := (pairwise_coordSorted F (fun x ↦ a * g x + b)).imp fun h ↦ (hrel _ _).mp h
  have hperm : List.Perm (coordSorted F (fun x ↦ a * g x + b)) (coordSorted F g) := by
    rw [← Multiset.coe_eq_coe, coordSorted_val_eq, coordSorted_val_eq]
  exact hperm.eq_of_pairwise (fun x y _ _ ↦ coordRel_antisymm g x y) hp1 (pairwise_coordSorted F g)

/-- Deb et al. (2002) coordinatewise crowding distance along `g : U → ℝ` on `F : Finset U`,
assigning `0` outside `F`, `⊤` to extremal sorted elements, and
`(g next - g prev) / (g max - g min)` in the interior (guarded by `0` when `g max ≤ g min`). -/
@[expose] noncomputable def coordCrowding {U : Type*} [LinearOrder U] (F : Finset U) (g : U → ℝ)
    (u : U) : WithTop ℝ := by
  classical
  let L := coordSorted F g; exact if u ∈ F then
    if L.idxOf u = 0 ∨ L.idxOf u + 1 = L.length then ⊤
    else match L[0]?, L[L.length - 1]?, L[L.idxOf u - 1]?, L[L.idxOf u + 1]? with
      | some uMin, some uMax, some uPrev, some uNext => if g uMax ≤ g uMin then (0 : WithTop ℝ)
        else (((g uNext - g uPrev) / (g uMax - g uMin) : ℝ) : WithTop ℝ)
      | _, _, _, _ => 0 else 0

/-- Definitional equality for `Multiobjective.coordCrowding`. -/
theorem coordCrowding_def {U : Type*} [LinearOrder U] (F : Finset U) (g : U → ℝ) (u : U) :
    coordCrowding F g u = (by
      classical
      let L := coordSorted F g; exact if u ∈ F then
        if L.idxOf u = 0 ∨ L.idxOf u + 1 = L.length then ⊤
        else match L[0]?, L[L.length - 1]?, L[L.idxOf u - 1]?, L[L.idxOf u + 1]? with
          | some uMin, some uMax, some uPrev, some uNext => if g uMax ≤ g uMin then (0 : WithTop ℝ)
            else (((g uNext - g uPrev) / (g uMax - g uMin) : ℝ) : WithTop ℝ)
          | _, _, _, _ => 0 else 0) := rfl

/-- Outside `F`, `coordCrowding F g u` vanishes. -/
@[simp, grind =] theorem coordCrowding_of_notMem {U : Type*} [LinearOrder U] {F : Finset U}
    (g : U → ℝ) {u : U} (hu : u ∉ F) : coordCrowding F g u = 0 := by
  classical simp [coordCrowding_def, hu]

private theorem coordCrowding_interior_eq {U : Type*} [LinearOrder U] {F : Finset U}
    {g : U → ℝ} {u : U} (hu : u ∈ F) (hk0 : (coordSorted F g).idxOf u ≠ 0)
    (hkl : (coordSorted F g).idxOf u + 1 ≠ (coordSorted F g).length) :
    let L := coordSorted F g; let k := L.idxOf u
    have hk : k < L.length := List.idxOf_lt_length_of_mem ((mem_coordSorted (g := g)).mpr hu)
    have hlen : 0 < L.length := lt_of_le_of_lt (Nat.zero_le _) hk
    have hprev : k - 1 < L.length := lt_of_le_of_lt (Nat.sub_le _ 1) hk
    have hnext : k + 1 < L.length := lt_of_le_of_ne hk hkl
    have hlast : L.length - 1 < L.length := Nat.sub_lt hlen zero_lt_one
    coordCrowding F g u = if g L[L.length - 1] ≤ g L[0] then (0 : WithTop ℝ)
      else (((g L[k + 1] - g L[k - 1]) / (g L[L.length - 1] - g L[0]) : ℝ) : WithTop ℝ) := by
  classical
  intro L k hk hlen hprev hnext hlast
  rw [coordCrowding_def, ite_eq_left hu, ite_eq_right (not_or.mpr ⟨hk0, hkl⟩)]
  simp only [L, k, List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hlast,
    List.getElem?_eq_getElem hprev, List.getElem?_eq_getElem hnext]

/-- Coordinatewise crowding distance is always nonnegative. -/
theorem coordCrowding_nonneg {U : Type*} [LinearOrder U] (F : Finset U) (g : U → ℝ) (u : U) :
    0 ≤ coordCrowding F g u := by
  classical
  by_cases hu : u ∈ F
  · set L := coordSorted F g
    by_cases hbd : L.idxOf u = 0 ∨ L.idxOf u + 1 = L.length
    · rw [coordCrowding_def, ite_eq_left hu, ite_eq_left hbd]; exact le_top
    · obtain ⟨hk0, hkl⟩ := not_or.mp hbd; rw [coordCrowding_interior_eq hu hk0 hkl]
      split_ifs with hr
      · exact le_rfl
      · push Not at hr
        have hk := List.idxOf_lt_length_of_mem ((mem_coordSorted (g := g)).mpr hu)
        have hle := coordSorted_getElem_le F g (lt_of_le_of_lt (Nat.sub_le _ 1) hk)
          (lt_of_le_of_ne hk hkl) (Nat.sub_le_of_le_add (by omega))
        exact WithTop.coe_le_coe.mpr (div_nonneg (sub_nonneg.mpr hle) (sub_pos.mpr hr).le)
  · rw [coordCrowding_of_notMem g hu]

/-- Finite coordinatewise crowding distance is bounded above by `1`. -/
theorem coordCrowding_le_one_of_ne_top {U : Type*} [LinearOrder U] {F : Finset U} {g : U → ℝ}
    {u : U} (hne : coordCrowding F g u ≠ ⊤) : coordCrowding F g u ≤ 1 := by
  classical
  by_cases hu : u ∈ F
  · set L := coordSorted F g
    by_cases hbd : L.idxOf u = 0 ∨ L.idxOf u + 1 = L.length
    · exfalso; apply hne; rw [coordCrowding_def, ite_eq_left hu, ite_eq_left hbd]
    · obtain ⟨hk0, hkl⟩ := not_or.mp hbd; rw [coordCrowding_interior_eq hu hk0 hkl]
      split_ifs with hr
      · exact WithTop.coe_le_coe.mpr zero_le_one
      · push Not at hr
        have hk := List.idxOf_lt_length_of_mem ((mem_coordSorted (g := g)).mpr hu)
        have hlen := lt_of_le_of_lt (Nat.zero_le _) hk
        have h1 := coordSorted_getElem_le F g hlen (lt_of_le_of_lt (Nat.sub_le _ 1) hk)
          (Nat.zero_le _)
        have h2 := coordSorted_getElem_le F g (lt_of_le_of_ne hk hkl)
          (Nat.sub_lt hlen zero_lt_one) (Nat.le_sub_one_of_lt (lt_of_le_of_ne hk hkl))
        exact WithTop.coe_le_coe.mpr ((div_le_one (sub_pos.mpr hr)).mpr (by linarith))
  · rw [coordCrowding_of_notMem g hu]; exact WithTop.coe_le_coe.mpr zero_le_one

private theorem coordCrowding_eq_top_of_strictMin {U : Type*} [LinearOrder U] {F : Finset U}
    {g : U → ℝ} {u : U} (hu : u ∈ F) (hmin : ∀ v ∈ F, v ≠ u → g u < g v) :
    coordCrowding F g u = ⊤ := by
  classical
  set L := coordSorted F g
  have hk := List.idxOf_lt_length_of_mem ((mem_coordSorted (g := g)).mpr hu)
  have hlen := lt_of_le_of_lt (Nat.zero_le _) hk
  have h0 : L[0] = u := by
    by_contra hne
    have hle := coordSorted_getElem_le F g hlen hk (Nat.zero_le _)
    rw [List.getElem_idxOf hk] at hle
    exact (hmin L[0] ((mem_coordSorted (g := g)).mp (List.getElem_mem hlen)) hne).not_ge hle
  rw [coordCrowding_def, ite_eq_left hu,
    ite_eq_left (Or.inl (by rw [← h0, (nodup_coordSorted F g).idxOf_getElem]))]

private theorem coordCrowding_eq_top_of_strictMax {U : Type*} [LinearOrder U] {F : Finset U}
    {g : U → ℝ} {u : U} (hu : u ∈ F) (hmax : ∀ v ∈ F, v ≠ u → g v < g u) :
    coordCrowding F g u = ⊤ := by
  classical
  set L := coordSorted F g
  have hk := List.idxOf_lt_length_of_mem ((mem_coordSorted (g := g)).mpr hu)
  have hlast_idx := Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) hk) zero_lt_one
  have hlast : L[L.length - 1] = u := by
    by_contra hne
    have hle := coordSorted_getElem_le F g hk hlast_idx (Nat.le_sub_one_of_lt hk)
    rw [List.getElem_idxOf hk] at hle
    exact (hmax L[L.length - 1]
      ((mem_coordSorted (g := g)).mp (List.getElem_mem hlast_idx)) hne).not_ge hle
  have hidx_last : L.idxOf u + 1 = L.length := by
    have heq : L.idxOf u = L.length - 1 := by rw [← hlast, (nodup_coordSorted F g).idxOf_getElem]
    rw [heq]; exact Nat.sub_add_cancel (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hk))
  rw [coordCrowding_def, ite_eq_left hu, ite_eq_left (Or.inr hidx_last)]

private theorem coordCrowding_lt_top_of_strictBetween {U : Type*} [LinearOrder U] {F : Finset U}
    {g : U → ℝ} {u : U} (hu : u ∈ F) (hlo : ∃ v ∈ F, g v < g u) (hhi : ∃ w ∈ F, g u < g w) :
    coordCrowding F g u < ⊤ := by
  classical
  set L := coordSorted F g
  have hk := List.idxOf_lt_length_of_mem ((mem_coordSorted (g := g)).mpr hu)
  obtain ⟨v, hvF, hvlt⟩ := hlo; obtain ⟨w, hwF, hwlt⟩ := hhi
  have hv_idx := List.idxOf_lt_length_of_mem ((mem_coordSorted (g := g)).mpr hvF)
  have hw_idx := List.idxOf_lt_length_of_mem ((mem_coordSorted (g := g)).mpr hwF)
  have hk0 : L.idxOf u ≠ 0 := fun h0 ↦ by
    have hle := coordSorted_getElem_le F g hk hv_idx (h0 ▸ Nat.zero_le _)
    rw [List.getElem_idxOf hk, List.getElem_idxOf hv_idx] at hle; exact hvlt.not_ge hle
  have hkl : L.idxOf u + 1 ≠ L.length := fun hl ↦ by
    have hwl : L.idxOf w < L.idxOf u + 1 := hl ▸ hw_idx
    have hle := coordSorted_getElem_le F g hw_idx hk (Nat.lt_succ_iff.mp hwl)
    rw [List.getElem_idxOf hw_idx, List.getElem_idxOf hk] at hle; exact hwlt.not_ge hle
  rw [coordCrowding_interior_eq hu hk0 hkl]; split_ifs <;> exact WithTop.coe_lt_top _

/-- Positive affine rescaling invariance (`0 < a`) of `coordCrowding`. -/
theorem coordCrowding_affine_invariant {U : Type*} [LinearOrder U] (F : Finset U) (g : U → ℝ)
    {a b : ℝ} (ha : 0 < a) (u : U) :
    coordCrowding F (fun x ↦ a * g x + b) u = coordCrowding F g u := by
  classical
  by_cases hu : u ∈ F
  · have hsort : coordSorted F (fun x ↦ a * g x + b) = coordSorted F g := coordSorted_affine F ha
    set L := coordSorted F g
    by_cases hbd : L.idxOf u = 0 ∨ L.idxOf u + 1 = L.length
    · rw [coordCrowding_def, ite_eq_left hu, ite_eq_left (by rwa [hsort]),
        coordCrowding_def, ite_eq_left hu, ite_eq_left hbd]
    · obtain ⟨hk0, hkl⟩ := not_or.mp hbd
      rw [coordCrowding_interior_eq hu (by rwa [hsort]) (by rwa [hsort]),
        coordCrowding_interior_eq hu hk0 hkl]
      simp only [hsort]
      have hk := List.idxOf_lt_length_of_mem ((mem_coordSorted (g := g)).mpr hu)
      have hlen := lt_of_le_of_lt (Nat.zero_le _) hk
      have hprev := lt_of_le_of_lt (Nat.sub_le _ 1) hk
      have hnext := lt_of_le_of_ne hk hkl
      have hlast := Nat.sub_lt hlen zero_lt_one
      have hr : a * g L[L.length - 1] + b ≤ a * g L[0] + b ↔ g L[L.length - 1] ≤ g L[0] := by
        rw [add_le_add_iff_right, mul_le_mul_iff_right₀ ha]
      simp only [hr]; split_ifs
      · rfl
      · congr 1
        have hlin : ∀ p q r s : ℝ, (a * p + b - (a * q + b)) / (a * r + b - (a * s + b)) =
            (p - q) / (r - s) := fun p q r s ↦ by
          have hp : a * p + b - (a * q + b) = a * (p - q) := by linarith
          have hq : a * r + b - (a * s + b) = a * (r - s) := by linarith
          rw [hp, hq, mul_div_mul_left _ _ ha.ne']
        exact hlin _ _ _ _
  · rw [coordCrowding_of_notMem _ hu, coordCrowding_of_notMem _ hu]

/-- Deb et al. (2002) total crowding distance of `u` in front `F` across criteria `ι`. -/
@[expose] noncomputable def crowdingDistance {U ι : Type*} [LinearOrder U] [Fintype ι]
    (F : Finset U) (J : U → ι → ℝ) (u : U) : WithTop ℝ :=
  ∑ i : ι, coordCrowding F (fun x ↦ J x i) u

/-- Definitional equality for `Multiobjective.crowdingDistance`. -/
theorem crowdingDistance_def {U ι : Type*} [LinearOrder U] [Fintype ι]
    (F : Finset U) (J : U → ι → ℝ) (u : U) :
    crowdingDistance F J u = ∑ i : ι, coordCrowding F (fun x ↦ J x i) u := rfl

/-- Evaluation lemma for `Multiobjective.crowdingDistance`. -/
@[grind =] theorem crowdingDistance_apply {U ι : Type*} [LinearOrder U] [Fintype ι]
    (F : Finset U) (J : U → ι → ℝ) (u : U) :
    crowdingDistance F J u = ∑ i : ι, coordCrowding F (fun x ↦ J x i) u := rfl

/-- Outside `F`, `crowdingDistance F J u` vanishes. -/
@[simp, grind =] theorem crowdingDistance_of_notMem {U ι : Type*} [LinearOrder U] [Fintype ι]
    {F : Finset U} (J : U → ι → ℝ) {u : U} (hu : u ∉ F) : crowdingDistance F J u = 0 := by
  simp [crowdingDistance_apply, coordCrowding_of_notMem _ hu]

/-- Total crowding distance is always nonnegative. -/
theorem crowdingDistance_nonneg {U ι : Type*} [LinearOrder U] [Fintype ι]
    (F : Finset U) (J : U → ι → ℝ) (u : U) : 0 ≤ crowdingDistance F J u :=
  Finset.sum_nonneg fun i _ ↦ coordCrowding_nonneg F (fun x ↦ J x i) u

/-- Any strict minimizer of at least one coordinate in `F` has infinite crowding distance `⊤`. -/
theorem crowdingDistance_eq_top_of_strictMin {U ι : Type*} [LinearOrder U] [Fintype ι]
    {F : Finset U} {J : U → ι → ℝ} {u : U} (hu : u ∈ F) (i₀ : ι)
    (hmin : ∀ v ∈ F, v ≠ u → J u i₀ < J v i₀) : crowdingDistance F J u = ⊤ :=
  WithTop.sum_eq_top.mpr ⟨i₀, Finset.mem_univ i₀, coordCrowding_eq_top_of_strictMin hu hmin⟩

/-- Any strict maximizer of at least one coordinate in `F` has infinite crowding distance `⊤`. -/
theorem crowdingDistance_eq_top_of_strictMax {U ι : Type*} [LinearOrder U] [Fintype ι]
    {F : Finset U} {J : U → ι → ℝ} {u : U} (hu : u ∈ F) (i₀ : ι)
    (hmax : ∀ v ∈ F, v ≠ u → J v i₀ < J u i₀) : crowdingDistance F J u = ⊤ :=
  WithTop.sum_eq_top.mpr ⟨i₀, Finset.mem_univ i₀, coordCrowding_eq_top_of_strictMax hu hmax⟩

/-- If `u ∈ F` lies strictly between members of `F` in every coordinate, then its crowding
distance is finite (`< ⊤`). -/
theorem crowdingDistance_lt_top_of_strictInterior {U ι : Type*} [LinearOrder U] [Fintype ι]
    {F : Finset U} {J : U → ι → ℝ} {u : U} (hu : u ∈ F)
    (hlo : ∀ i : ι, ∃ v ∈ F, J v i < J u i) (hhi : ∀ i : ι, ∃ w ∈ F, J u i < J w i) :
    crowdingDistance F J u < ⊤ :=
  WithTop.sum_lt_top.mpr fun i _ ↦ coordCrowding_lt_top_of_strictBetween hu (hlo i) (hhi i)

/-- Crowding distance is invariant under positive coordinatewise affine rescalings `a i > 0`. -/
theorem crowdingDistance_affine_invariant {U ι : Type*} [LinearOrder U] [Fintype ι]
    (F : Finset U) (J : U → ι → ℝ) {a b : ι → ℝ} (ha : ∀ i, 0 < a i) (u : U) :
    crowdingDistance F (fun x i ↦ a i * J x i + b i) u = crowdingDistance F J u := by
  simp only [crowdingDistance_apply]
  exact Finset.sum_congr rfl fun i _ ↦ coordCrowding_affine_invariant F (fun x ↦ J x i) (ha i) u

end CrowdingDistance

/-! ### Crowded-comparison environmental selection and elitism -/

section NSGA2Selection
variable {U ι : Type*} [LinearOrder U] [Fintype ι]

/-- Crowding distance of `u` within its non-dominated layer in `R` (`0` when `u ∉ R`). -/
@[expose] noncomputable def layerCrowding (R : Finset U) (J : U → ι → ℝ) (u : U) : WithTop ℝ := by
  classical
  exact if u ∈ R then match (nonDominatedLayers R J)[nonDominatedRank R J u]? with
    | some F => crowdingDistance F J u | none => 0 else 0

/-- Definitional equality for `Multiobjective.layerCrowding`. -/
theorem layerCrowding_def (R : Finset U) (J : U → ι → ℝ) (u : U) :
    layerCrowding R J u = (by
      classical
      exact if u ∈ R then match (nonDominatedLayers R J)[nonDominatedRank R J u]? with
        | some F => crowdingDistance F J u | none => 0 else 0) := rfl

/-- Outside `R`, `layerCrowding R J u` vanishes. -/
@[simp, grind =] theorem layerCrowding_of_notMem {R : Finset U} (J : U → ι → ℝ) {u : U}
    (hu : u ∉ R) : layerCrowding R J u = 0 := by classical simp [layerCrowding_def, hu]

/-- Within-layer crowding agrees with `crowdingDistance (frontZero R J) J u` on `frontZero R J`. -/
theorem layerCrowding_eq_crowdingDistance_frontZero {R : Finset U} {J : U → ι → ℝ} {u : U}
    (hu : u ∈ frontZero R J) : layerCrowding R J u = crowdingDistance (frontZero R J) J u := by
  classical
  have huR := frontZero_subset R J hu
  rw [layerCrowding_def, ite_eq_left huR, (nonDominatedRank_eq_zero_iff huR).mpr hu,
    nonDominatedLayers_cons_peel ⟨u, huR⟩ J]
  simp

/-- NSGA-II crowded-comparison total order: lower rank first, higher within-layer crowding
second, and ascending tie-breaker `u ≤ v` third. -/
@[expose] noncomputable def nsga2Le (R : Finset U) (J : U → ι → ℝ) (u v : U) : Prop :=
  nonDominatedRank R J u < nonDominatedRank R J v ∨
    (nonDominatedRank R J u = nonDominatedRank R J v ∧
      (layerCrowding R J v < layerCrowding R J u ∨
        (layerCrowding R J v = layerCrowding R J u ∧ u ≤ v)))

/-- Definitional equality for `Multiobjective.nsga2Le`. -/
theorem nsga2Le_def (R : Finset U) (J : U → ι → ℝ) (u v : U) :
    nsga2Le R J u v = (nonDominatedRank R J u < nonDominatedRank R J v ∨
      (nonDominatedRank R J u = nonDominatedRank R J v ∧
        (layerCrowding R J v < layerCrowding R J u ∨
          (layerCrowding R J v = layerCrowding R J u ∧ u ≤ v)))) := rfl

/-- Logical characterization of `Multiobjective.nsga2Le`. -/
@[simp, grind =] theorem nsga2Le_iff {R : Finset U} {J : U → ι → ℝ} {u v : U} :
    nsga2Le R J u v ↔ nonDominatedRank R J u < nonDominatedRank R J v ∨
      (nonDominatedRank R J u = nonDominatedRank R J v ∧
        (layerCrowding R J v < layerCrowding R J u ∨
          (layerCrowding R J v = layerCrowding R J u ∧ u ≤ v))) := Iff.rfl

/-- Transitivity of `Multiobjective.nsga2Le`. -/
theorem nsga2Le_trans (R : Finset U) (J : U → ι → ℝ) :
    ∀ u v w, nsga2Le R J u v → nsga2Le R J v w → nsga2Le R J u w := by
  intro u v w huv hvw
  rcases huv with huv | ⟨ru, cu | ⟨ecu, hu⟩⟩ <;> rcases hvw with hvw | ⟨rv, cv | ⟨ecv, hv⟩⟩
  · exact Or.inl (huv.trans hvw)
  · exact Or.inl (rv ▸ huv)
  · exact Or.inl (rv ▸ huv)
  · exact Or.inl (ru.symm ▸ hvw)
  · exact Or.inr ⟨ru.trans rv, Or.inl (cv.trans cu)⟩
  · exact Or.inr ⟨ru.trans rv, Or.inl (ecv ▸ cu)⟩
  · exact Or.inl (ru.symm ▸ hvw)
  · exact Or.inr ⟨ru.trans rv, Or.inl (ecu.symm ▸ cv)⟩
  · exact Or.inr ⟨ru.trans rv, Or.inr ⟨ecv.trans ecu, hu.trans hv⟩⟩

/-- Antisymmetry of `Multiobjective.nsga2Le`. -/
theorem nsga2Le_antisymm (R : Finset U) (J : U → ι → ℝ) :
    ∀ u v, nsga2Le R J u v → nsga2Le R J v u → u = v := by
  intro u v huv hvu
  rcases huv with huv | ⟨_, cu | ⟨_, hu⟩⟩ <;> rcases hvu with hvu | ⟨rv, cv | ⟨ev, hv⟩⟩
  · exact absurd (huv.trans hvu) (lt_irrefl _)
  · exact absurd huv (by rw [rv]; exact lt_irrefl _)
  · exact absurd huv (by rw [rv]; exact lt_irrefl _)
  · exact absurd hvu (by omega)
  · exact absurd (cu.trans cv) (lt_irrefl _)
  · exact absurd cu (by rw [ev]; exact lt_irrefl _)
  · exact absurd hvu (by omega)
  · exact absurd cv (by simp_all)
  · exact le_antisymm hu hv

/-- Totality of `Multiobjective.nsga2Le`. -/
theorem nsga2Le_total (R : Finset U) (J : U → ι → ℝ) :
    ∀ u v, nsga2Le R J u v ∨ nsga2Le R J v u := by
  intro u v
  rcases lt_trichotomy (nonDominatedRank R J u) (nonDominatedRank R J v) with hr | hr | hr
  · exact Or.inl (Or.inl hr)
  · rcases lt_trichotomy (layerCrowding R J v) (layerCrowding R J u) with hc | hc | hc
    · exact Or.inl (Or.inr ⟨hr, Or.inl hc⟩)
    · rcases le_total u v with hu | hv
      · exact Or.inl (Or.inr ⟨hr, Or.inr ⟨hc, hu⟩⟩)
      · exact Or.inr (Or.inr ⟨hr.symm, Or.inr ⟨hc.symm, hv⟩⟩)
    · exact Or.inr (Or.inr ⟨hr.symm, Or.inl hc⟩)
  · exact Or.inr (Or.inl hr)

/-- Deterministic enumeration of `R` sorted by the crowded-comparison order `nsga2Le R J`. -/
@[expose] noncomputable def nsga2Sorted (R : Finset U) (J : U → ι → ℝ) : List U := by
  classical
  exact @Finset.sort U R (nsga2Le R J) (Classical.decRel _) ⟨nsga2Le_trans R J⟩
    ⟨nsga2Le_antisymm R J⟩ ⟨nsga2Le_total R J⟩

@[simp] theorem mem_nsga2Sorted {R : Finset U} {J : U → ι → ℝ} {u : U} :
    u ∈ nsga2Sorted R J ↔ u ∈ R := by
  classical
  exact @Finset.mem_sort U R (nsga2Le R J) (Classical.decRel _) ⟨nsga2Le_trans R J⟩
    ⟨nsga2Le_antisymm R J⟩ ⟨nsga2Le_total R J⟩ u

@[simp] theorem length_nsga2Sorted (R : Finset U) (J : U → ι → ℝ) :
    (nsga2Sorted R J).length = R.card := by
  classical
  exact @Finset.length_sort U R (nsga2Le R J) (Classical.decRel _) ⟨nsga2Le_trans R J⟩
    ⟨nsga2Le_antisymm R J⟩ ⟨nsga2Le_total R J⟩

theorem nodup_nsga2Sorted (R : Finset U) (J : U → ι → ℝ) : (nsga2Sorted R J).Nodup := by
  classical
  exact @Finset.sort_nodup U R (nsga2Le R J) (Classical.decRel _) ⟨nsga2Le_trans R J⟩
    ⟨nsga2Le_antisymm R J⟩ ⟨nsga2Le_total R J⟩

theorem pairwise_nsga2Sorted (R : Finset U) (J : U → ι → ℝ) :
    (nsga2Sorted R J).Pairwise (nsga2Le R J) := by
  classical
  exact @Finset.pairwise_sort U R (nsga2Le R J) (Classical.decRel _) ⟨nsga2Le_trans R J⟩
    ⟨nsga2Le_antisymm R J⟩ ⟨nsga2Le_total R J⟩

private theorem nsga2Sorted_eq_of_pairwise {R : Finset U} {J : U → ι → ℝ} {l : List U}
    (hl : l.Nodup) (hR : l.toFinset = R) (hp : l.Pairwise (nsga2Le R J)) :
    nsga2Sorted R J = l := by
  classical
  have hperm : List.Perm (nsga2Sorted R J) l := by
    rw [← Multiset.coe_eq_coe]
    have heq : (nsga2Sorted R J : Multiset U) = R.val :=
      @Finset.sort_eq U R (nsga2Le R J) (Classical.decRel _)
        ⟨nsga2Le_trans R J⟩ ⟨nsga2Le_antisymm R J⟩ ⟨nsga2Le_total R J⟩
    rw [heq, ← hR, List.toFinset_val, hl.dedup]
  exact hperm.eq_of_pairwise (fun a b _ _ ↦ nsga2Le_antisymm R J a b) (pairwise_nsga2Sorted R J) hp

/-- NSGA-II environmental selection retaining the top `min N R.card` elements of `R` ordered by
non-dominated rank ascending, within-layer crowding distance descending, and tie-breaker `u`. -/
@[expose] noncomputable def nsga2Select (R : Finset U) (J : U → ι → ℝ) (N : ℕ) : Finset U := by
  classical exact ((nsga2Sorted R J).take N).toFinset

/-- Definitional equality for `Multiobjective.nsga2Select`. -/
theorem nsga2Select_def (R : Finset U) (J : U → ι → ℝ) (N : ℕ) :
    nsga2Select R J N = (by classical exact ((nsga2Sorted R J).take N).toFinset) := rfl

/-- Every selected individual comes from `R`. -/
theorem nsga2Select_subset (R : Finset U) (J : U → ι → ℝ) (N : ℕ) : nsga2Select R J N ⊆ R := by
  classical intro u hu; rw [nsga2Select_def, List.mem_toFinset] at hu
  exact mem_nsga2Sorted.mp (List.mem_of_mem_take hu)

/-- `nsga2Select R J N` selects exactly `min N R.card` elements. -/
theorem card_nsga2Select (R : Finset U) (J : U → ι → ℝ) (N : ℕ) :
    (nsga2Select R J N).card = min N R.card := by
  classical rw [nsga2Select_def, List.toFinset_card_of_nodup (nodup_nsga2Sorted R J).take,
    List.length_take, length_nsga2Sorted]

/-- When `N` is at least the size of `frontZero R J`, the entire first front is selected. -/
theorem frontZero_subset_nsga2Select {R : Finset U} {J : U → ι → ℝ} {N : ℕ}
    (hN : (frontZero R J).card ≤ N) : frontZero R J ⊆ nsga2Select R J N := by
  classical
  set L := nsga2Sorted R J; intro u hu
  have huR := frontZero_subset R J hu; have huL := (mem_nsga2Sorted (J := J)).mpr huR
  have hk := List.idxOf_lt_length_of_mem huL
  rw [nsga2Select_def, List.mem_toFinset, List.mem_take_iff_idxOf_lt huL]
  by_contra hge; push Not at hge
  have hsub : ((L.take N).toFinset ∪ {u}) ⊆ frontZero R J := by
    intro x hx; rw [Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with hx | rfl
    · rw [List.mem_toFinset] at hx
      have hxL := List.mem_of_mem_take hx; have hxR := mem_nsga2Sorted.mp hxL
      have hxj := (List.mem_take_iff_idxOf_lt hxL).mp hx
      have hxi := lt_of_lt_of_le hxj (le_trans hge hk.le)
      have hle := (List.pairwise_iff_getElem.mp (pairwise_nsga2Sorted R J))
        (L.idxOf x) (L.idxOf u) hxi hk (lt_of_lt_of_le hxj hge)
      rw [List.getElem_idxOf hxi, List.getElem_idxOf hk] at hle
      have hru := (nonDominatedRank_eq_zero_iff huR).mpr hu
      exact (nonDominatedRank_eq_zero_iff hxR).mp (by rcases hle with h | ⟨he, _⟩ <;> omega)
    · exact hu
  have hunmem : u ∉ (L.take N).toFinset := by
    rw [List.mem_toFinset, List.mem_take_iff_idxOf_lt huL]; omega
  have hcard_union : ((L.take N).toFinset ∪ {u}).card = N + 1 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hunmem),
      Finset.card_singleton, List.toFinset_card_of_nodup (nodup_nsga2Sorted R J).take,
      List.length_take, min_eq_left (le_trans hge hk.le)]
  have hle_card := Finset.card_le_card hsub; omega

/-- When `N ≤ (frontZero R J).card`, every selected element belongs to `frontZero R J`. -/
theorem nsga2Select_subset_frontZero {R : Finset U} {J : U → ι → ℝ} {N : ℕ}
    (hN : N ≤ (frontZero R J).card) : nsga2Select R J N ⊆ frontZero R J := by
  classical
  set L := nsga2Sorted R J; intro u hu; rw [nsga2Select_def, List.mem_toFinset] at hu
  have huL := List.mem_of_mem_take hu; have huR := mem_nsga2Sorted.mp huL
  have hi := (List.mem_take_iff_idxOf_lt huL).mp hu
  have hi_len := List.idxOf_lt_length_of_mem huL
  by_contra huF
  have hru : 0 < nonDominatedRank R J u :=
    Nat.pos_of_ne_zero (mt (nonDominatedRank_eq_zero_iff huR).mp huF)
  have hsub : frontZero R J ⊆ (L.take (L.idxOf u)).toFinset := by
    intro v hv; have hvR := frontZero_subset R J hv
    have hvL := (mem_nsga2Sorted (J := J)).mpr hvR
    have hj_len := List.idxOf_lt_length_of_mem hvL
    rw [List.mem_toFinset, List.mem_take_iff_idxOf_lt hvL]
    by_contra hij; push Not at hij
    rcases eq_or_lt_of_le hij with heq | hlt
    · have hopt : L[L.idxOf u]? = L[L.idxOf v]? := congrArg (L[·]?) heq
      rw [List.getElem?_idxOf huL, List.getElem?_idxOf hvL, Option.some.injEq] at hopt
      exact huF (hopt ▸ hv)
    · have hle := (List.pairwise_iff_getElem.mp (pairwise_nsga2Sorted R J))
        (L.idxOf u) (L.idxOf v) hi_len hj_len hlt
      rw [List.getElem_idxOf hi_len, List.getElem_idxOf hj_len] at hle
      have hrv := (nonDominatedRank_eq_zero_iff hvR).mpr hv
      rcases hle with hlt' | ⟨heq', _⟩ <;> omega
  have hcard_le : (frontZero R J).card ≤ L.idxOf u := by
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup (nodup_nsga2Sorted R J).take, List.length_take] at hc
    exact hc.trans (min_le_left _ _)
  exact absurd (lt_of_le_of_lt hN (lt_of_le_of_lt hcard_le hi)) (lt_irrefl _)

/-- Exact elitist preservation of the first non-dominated front for `(frontZero R J).card ≤ N`. -/
theorem frontZero_nsga2Select_eq_of_le {R : Finset U} {J : U → ι → ℝ} {N : ℕ}
    (hN : (frontZero R J).card ≤ N) : frontZero (nsga2Select R J N) J = frontZero R J := by
  ext u
  refine ⟨fun hu ↦ ?_, fun hu ↦ mem_frontZero_iff.mpr
    ⟨frontZero_subset_nsga2Select hN hu, fun v hv hlt ↦
      (mem_frontZero_iff.mp hu).2 v (nsga2Select_subset R J N hv) hlt⟩⟩
  have huR := nsga2Select_subset R J N (frontZero_subset _ J hu)
  by_contra huF; obtain ⟨v, hvF, hlt⟩ := exists_dom_in_frontZero huR huF
  exact (mem_frontZero_iff.mp hu).2 v (frontZero_subset_nsga2Select hN hvF) hlt

end NSGA2Selection

/-! ### Concrete `Fin 4` bi-objective witnesses and sharpness -/

section Witnesses

private theorem pairwise_four {α : Type*} {r : α → α → Prop} {a b c d : α}
    (hab : r a b) (hac : r a c) (had : r a d) (hbc : r b c) (hbd : r b d) (hcd : r c d) :
    [a, b, c, d].Pairwise r := by simp [hab, hac, had, hbc, hbd, hcd]

/-- Four-point bi-objective map on `Fin 4` decomposing into three layers `[{0, 1}, {2}, {3}]`. -/
@[expose] def witnessThreeLayerJ : Fin 4 → Fin 2 → ℝ
  | 0 => ![0, 3] | 1 => ![3, 0] | 2 => ![1, 4] | 3 => ![2, 5]

/-- Four-point Pareto-efficient bi-objective map on `Fin 4` exhibiting infinite boundary and
distinct finite interior crowding distances. -/
@[expose] def witnessCrowdingJ : Fin 4 → Fin 2 → ℝ
  | 0 => ![0, 10] | 1 => ![1, 6] | 2 => ![6, 4] | 3 => ![10, 0]

private theorem witnessThreeLayerJ_frontZero_univ :
    frontZero Finset.univ witnessThreeLayerJ = ({0, 1} : Finset (Fin 4)) := by
  ext u; fin_cases u <;> simp only [mem_frontZero_iff, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Fin.isValue]
  · refine iff_of_true (fun v _ hlt ↦ ?_) (by decide)
    fin_cases v
    · exact lt_irrefl _ hlt
    all_goals (have h0 := (Pi.lt_def.mp hlt).1 0; norm_num [witnessThreeLayerJ] at h0)
  · refine iff_of_true (fun v _ hlt ↦ ?_) (by decide)
    fin_cases v
    · have h1 := (Pi.lt_def.mp hlt).1 1; norm_num [witnessThreeLayerJ] at h1
    · exact lt_irrefl _ hlt
    all_goals (have h1 := (Pi.lt_def.mp hlt).1 1; norm_num [witnessThreeLayerJ] at h1)
  · exact iff_of_false (fun h ↦ h 0 trivial (Pi.lt_def.mpr ⟨fun i ↦ by
      fin_cases i <;> norm_num [witnessThreeLayerJ], 0, by norm_num [witnessThreeLayerJ]⟩))
      (by decide)
  · exact iff_of_false (fun h ↦ h 0 trivial (Pi.lt_def.mpr ⟨fun i ↦ by
      fin_cases i <;> norm_num [witnessThreeLayerJ], 0, by norm_num [witnessThreeLayerJ]⟩))
      (by decide)

private theorem witnessThreeLayerJ_frontZero_two_three :
    frontZero ({2, 3} : Finset (Fin 4)) witnessThreeLayerJ = ({2} : Finset (Fin 4)) := by
  ext u; fin_cases u <;> simp only [mem_frontZero_iff, Finset.mem_insert, Finset.mem_singleton,
    Fin.isValue]
  · simp
  · simp
  · refine iff_of_true ⟨Or.inl rfl, fun v hv hlt ↦ ?_⟩ rfl
    rcases hv with rfl | rfl
    · exact lt_irrefl _ hlt
    · have h0 := (Pi.lt_def.mp hlt).1 0; norm_num [witnessThreeLayerJ] at h0
  · exact iff_of_false (fun h ↦ h.2 2 (Or.inl rfl) (Pi.lt_def.mpr ⟨fun i ↦ by
      fin_cases i <;> norm_num [witnessThreeLayerJ], 0, by norm_num [witnessThreeLayerJ]⟩))
      (by decide)

/-- Exact three-layer non-dominated decomposition `[{0, 1}, {2}, {3}]` on `Fin 4`. -/
theorem nonDominatedLayers_witnessThreeLayerJ :
    nonDominatedLayers (Finset.univ : Finset (Fin 4)) witnessThreeLayerJ =
      [{0, 1}, {2}, {3}] := by
  have hf3 : frontZero ({3} : Finset (Fin 4)) witnessThreeLayerJ = ({3} : Finset (Fin 4)) := by
    rw [frontZero_eq_self_iff]; rintro u hu v hv
    rw [Finset.mem_singleton] at hu hv; subst hu hv; exact lt_irrefl _
  rw [nonDominatedLayers_of_nonempty Finset.univ_nonempty, witnessThreeLayerJ_frontZero_univ,
    show (Finset.univ : Finset (Fin 4)) \ {0, 1} = {2, 3} by decide,
    nonDominatedLayers_of_nonempty (by decide), witnessThreeLayerJ_frontZero_two_three,
    show ({2, 3} : Finset (Fin 4)) \ {2} = {3} by decide,
    nonDominatedLayers_of_nonempty (by decide), hf3,
    show ({3} : Finset (Fin 4)) \ {3} = ∅ by decide, nonDominatedLayers_empty]

/-- Exact ranks `0, 0, 1, 2` for `witnessThreeLayerJ` on `Fin 4`. -/
theorem ranks_witnessThreeLayerJ :
    nonDominatedRank Finset.univ witnessThreeLayerJ 0 = 0 ∧
      nonDominatedRank Finset.univ witnessThreeLayerJ 1 = 0 ∧
      nonDominatedRank Finset.univ witnessThreeLayerJ 2 = 1 ∧
      nonDominatedRank Finset.univ witnessThreeLayerJ 3 = 2 := by
  have hl := nonDominatedLayers_witnessThreeLayerJ
  exact ⟨nonDominatedRank_eq_of_mem_getElem (by rw [hl]; decide) (by simp [hl]),
    nonDominatedRank_eq_of_mem_getElem (by rw [hl]; decide) (by simp [hl]),
    nonDominatedRank_eq_of_mem_getElem (by rw [hl]; decide) (by simp [hl]),
    nonDominatedRank_eq_of_mem_getElem (by rw [hl]; decide) (by simp [hl])⟩

private theorem nsga2Sorted_witnessThreeLayerJ :
    nsga2Sorted (Finset.univ : Finset (Fin 4)) witnessThreeLayerJ = [0, 1, 2, 3] := by
  have hr := ranks_witnessThreeLayerJ
  have h01 : nsga2Le Finset.univ witnessThreeLayerJ 0 1 := by
    rw [nsga2Le_iff, hr.1, hr.2.1]; refine Or.inr ⟨rfl, Or.inr ⟨?_, by decide⟩⟩
    rw [layerCrowding_eq_crowdingDistance_frontZero
      (witnessThreeLayerJ_frontZero_univ.symm ▸ by decide),
      layerCrowding_eq_crowdingDistance_frontZero
      (witnessThreeLayerJ_frontZero_univ.symm ▸ by decide), witnessThreeLayerJ_frontZero_univ]
    have hc0 : crowdingDistance ({0, 1} : Finset (Fin 4)) witnessThreeLayerJ 0 = ⊤ :=
      crowdingDistance_eq_top_of_strictMin (by decide) 0 fun v hv hne ↦ by
        fin_cases v <;> simp_all [witnessThreeLayerJ]
    have hc1 : crowdingDistance ({0, 1} : Finset (Fin 4)) witnessThreeLayerJ 1 = ⊤ :=
      crowdingDistance_eq_top_of_strictMax (by decide) 0 fun v hv hne ↦ by
        fin_cases v <;> simp_all [witnessThreeLayerJ]
    rw [hc0, hc1]
  exact nsga2Sorted_eq_of_pairwise (by decide) (by decide) (pairwise_four h01
    (Or.inl (by simp [hr])) (Or.inl (by simp [hr])) (Or.inl (by simp [hr]))
    (Or.inl (by simp [hr])) (Or.inl (by simp [hr])))

/-- Elitism preservation on `witnessThreeLayerJ` for `N = 2` and `N = 3`. -/
theorem elitism_witnessThreeLayerJ :
    nsga2Select Finset.univ witnessThreeLayerJ 2 = frontZero Finset.univ witnessThreeLayerJ ∧
      frontZero (nsga2Select Finset.univ witnessThreeLayerJ 3) witnessThreeLayerJ =
        frontZero Finset.univ witnessThreeLayerJ := by
  classical
  refine ⟨?_, frontZero_nsga2Select_eq_of_le (by rw [witnessThreeLayerJ_frontZero_univ]; decide)⟩
  rw [nsga2Select_def, nsga2Sorted_witnessThreeLayerJ, witnessThreeLayerJ_frontZero_univ]; decide

/-- Sharpness witness for `N < (frontZero R J).card`: at `N = 1 < 2`, `frontZero` is not
preserved by `nsga2Select`. -/
theorem sharpness_witnessThreeLayerJ :
    1 < (frontZero Finset.univ witnessThreeLayerJ).card ∧
      ¬ frontZero Finset.univ witnessThreeLayerJ ⊆ nsga2Select Finset.univ witnessThreeLayerJ 1 ∧
      frontZero (nsga2Select Finset.univ witnessThreeLayerJ 1) witnessThreeLayerJ ≠
        frontZero Finset.univ witnessThreeLayerJ := by
  classical
  have hsel : nsga2Select Finset.univ witnessThreeLayerJ 1 = ({0} : Finset (Fin 4)) := by
    rw [nsga2Select_def, nsga2Sorted_witnessThreeLayerJ]; decide
  rw [hsel, witnessThreeLayerJ_frontZero_univ]
  refine ⟨by decide, fun h ↦ ?_, ?_⟩
  · have hmem : (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := by decide
    have hmem0 := h hmem; simp at hmem0
  · rw [frontZero_eq_self_iff.mpr fun u hu v hv ↦ by
      rw [Finset.mem_singleton] at hu hv; subst hu hv; exact lt_irrefl _]
    decide

/-- On `witnessCrowdingJ`, every element of `Fin 4` is Pareto efficient. -/
theorem frontZero_witnessCrowdingJ :
    frontZero (Finset.univ : Finset (Fin 4)) witnessCrowdingJ = Finset.univ := by
  rw [frontZero_eq_self_iff]; intro u _ v _ hlt; fin_cases u <;> fin_cases v <;> dsimp at hlt
  all_goals first
    | exact lt_irrefl _ hlt
    | (have h0 := (Pi.lt_def.mp hlt).1 0; have h1 := (Pi.lt_def.mp hlt).1 1
       simp only [witnessCrowdingJ, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1; linarith)

private theorem coordSorted_witnessCrowdingJ_zero :
    coordSorted (Finset.univ : Finset (Fin 4)) (fun x ↦ witnessCrowdingJ x 0) = [0, 1, 2, 3] := by
  refine coordSorted_eq_of_pairwise (by decide) (by decide) (pairwise_four ?_ ?_ ?_ ?_ ?_ ?_)
  all_goals exact Or.inl (by simp only [witnessCrowdingJ, Matrix.cons_val_zero]; norm_num)

private theorem coordSorted_witnessCrowdingJ_one :
    coordSorted (Finset.univ : Finset (Fin 4)) (fun x ↦ witnessCrowdingJ x 1) = [3, 2, 1, 0] := by
  refine coordSorted_eq_of_pairwise (by decide) (by decide) (pairwise_four ?_ ?_ ?_ ?_ ?_ ?_)
  all_goals exact Or.inl (by simp only [witnessCrowdingJ, Matrix.cons_val_one]; norm_num)

private theorem coordCrowding_four_idx1 {g : Fin 4 → ℝ} {a b c d : Fin 4}
    (hsort : coordSorted Finset.univ g = [a, b, c, d]) (hpos : g a < g d) :
    coordCrowding Finset.univ g b = (((g c - g a) / (g d - g a) : ℝ) : WithTop ℝ) := by
  have hnd : ([a, b, c, d] : List (Fin 4)).Nodup := hsort ▸ nodup_coordSorted Finset.univ g
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hab : (a == b) = false := beq_false_of_ne hnd.1.1
  have hidx : ([a, b, c, d] : List (Fin 4)).idxOf b = 1 := by simp [List.idxOf_cons, hab]
  have hk0 : (coordSorted Finset.univ g).idxOf b ≠ 0 := by rw [hsort, hidx]; decide
  have hkl : (coordSorted Finset.univ g).idxOf b + 1 ≠ (coordSorted Finset.univ g).length := by
    rw [hsort, hidx]; simp
  rw [coordCrowding_interior_eq (Finset.mem_univ b) hk0 hkl]
  simp [hsort, hidx, hpos.not_ge]

private theorem coordCrowding_four_idx2 {g : Fin 4 → ℝ} {a b c d : Fin 4}
    (hsort : coordSorted Finset.univ g = [a, b, c, d]) (hpos : g a < g d) :
    coordCrowding Finset.univ g c = (((g d - g b) / (g d - g a) : ℝ) : WithTop ℝ) := by
  have hnd : ([a, b, c, d] : List (Fin 4)).Nodup := hsort ▸ nodup_coordSorted Finset.univ g
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hac : (a == c) = false := beq_false_of_ne hnd.1.2.1
  have hbc : (b == c) = false := beq_false_of_ne hnd.2.1.1
  have hidx : ([a, b, c, d] : List (Fin 4)).idxOf c = 2 := by simp [List.idxOf_cons, hac, hbc]
  have hk0 : (coordSorted Finset.univ g).idxOf c ≠ 0 := by rw [hsort, hidx]; decide
  have hkl : (coordSorted Finset.univ g).idxOf c + 1 ≠ (coordSorted Finset.univ g).length := by
    rw [hsort, hidx]; simp
  rw [coordCrowding_interior_eq (Finset.mem_univ c) hk0 hkl]
  simp [hsort, hidx, hpos.not_ge]

/-- Boundary point `0` in `witnessCrowdingJ` has crowding distance `⊤`. -/
theorem crowdingDistance_witnessCrowdingJ_zero :
    crowdingDistance (Finset.univ : Finset (Fin 4)) witnessCrowdingJ 0 = ⊤ :=
  crowdingDistance_eq_top_of_strictMin (Finset.mem_univ 0) 0 fun v _ hne ↦ by
    fin_cases v <;> simp_all [witnessCrowdingJ]

/-- Boundary point `3` in `witnessCrowdingJ` has crowding distance `⊤`. -/
theorem crowdingDistance_witnessCrowdingJ_three :
    crowdingDistance (Finset.univ : Finset (Fin 4)) witnessCrowdingJ 3 = ⊤ :=
  crowdingDistance_eq_top_of_strictMax (Finset.mem_univ 3) 0 fun v _ hne ↦ by
    fin_cases v <;> simp_all [witnessCrowdingJ]; norm_num

/-- Interior point `1` in `witnessCrowdingJ` has exact finite crowding distance `6 / 5`. -/
theorem crowdingDistance_witnessCrowdingJ_one :
    crowdingDistance (Finset.univ : Finset (Fin 4)) witnessCrowdingJ 1 =
      (((6 / 5 : ℝ) : WithTop ℝ)) := by
  have h0 := coordCrowding_four_idx1 coordSorted_witnessCrowdingJ_zero
    (by simp only [witnessCrowdingJ, Matrix.cons_val_zero]; norm_num)
  have h1 := coordCrowding_four_idx2 coordSorted_witnessCrowdingJ_one
    (by simp only [witnessCrowdingJ, Matrix.cons_val_one]; norm_num)
  rw [crowdingDistance_apply, Fin.sum_univ_two, h0, h1, ← WithTop.coe_add]
  simp only [witnessCrowdingJ, Matrix.cons_val_zero, Matrix.cons_val_one]; congr 1; norm_num

/-- Interior point `2` in `witnessCrowdingJ` has exact finite crowding distance `3 / 2`. -/
theorem crowdingDistance_witnessCrowdingJ_two :
    crowdingDistance (Finset.univ : Finset (Fin 4)) witnessCrowdingJ 2 =
      (((3 / 2 : ℝ) : WithTop ℝ)) := by
  have h0 := coordCrowding_four_idx2 coordSorted_witnessCrowdingJ_zero
    (by simp only [witnessCrowdingJ, Matrix.cons_val_zero]; norm_num)
  have h1 := coordCrowding_four_idx1 coordSorted_witnessCrowdingJ_one
    (by simp only [witnessCrowdingJ, Matrix.cons_val_one]; norm_num)
  rw [crowdingDistance_apply, Fin.sum_univ_two, h0, h1, ← WithTop.coe_add]
  simp only [witnessCrowdingJ, Matrix.cons_val_zero, Matrix.cons_val_one]; congr 1; norm_num

/-- At `N = 3 < 4`, crowded-comparison selection on `witnessCrowdingJ` retains `{0, 2, 3}` and
drops the most crowded interior point `1`, witnessing `N < (frontZero R J).card` sharpness. -/
theorem nsga2Select_witnessCrowdingJ_three :
    nsga2Select Finset.univ witnessCrowdingJ 3 = ({0, 2, 3} : Finset (Fin 4)) ∧
      3 < (frontZero Finset.univ witnessCrowdingJ).card ∧
      ¬ frontZero Finset.univ witnessCrowdingJ ⊆ nsga2Select Finset.univ witnessCrowdingJ 3 := by
  classical
  have hrank : ∀ u : Fin 4, nonDominatedRank Finset.univ witnessCrowdingJ u = 0 := fun u ↦
    (nonDominatedRank_eq_zero_iff (Finset.mem_univ u)).mpr
      (frontZero_witnessCrowdingJ.symm ▸ Finset.mem_univ u)
  have hlcr : ∀ u : Fin 4, layerCrowding Finset.univ witnessCrowdingJ u =
      crowdingDistance Finset.univ witnessCrowdingJ u := fun u ↦ by
    rw [layerCrowding_eq_crowdingDistance_frontZero
      (frontZero_witnessCrowdingJ.symm ▸ Finset.mem_univ u), frontZero_witnessCrowdingJ]
  have hc0 := crowdingDistance_witnessCrowdingJ_zero
  have hc1 := crowdingDistance_witnessCrowdingJ_one
  have hc2 := crowdingDistance_witnessCrowdingJ_two
  have hc3 := crowdingDistance_witnessCrowdingJ_three
  have hpair : ([0, 3, 2, 1] : List (Fin 4)).Pairwise (nsga2Le Finset.univ witnessCrowdingJ) := by
    refine pairwise_four ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [nsga2Le_iff, hrank, hlcr, hc0, hc1, hc2, hc3, lt_self_iff_false,
      false_or, true_and]
    · decide
    · exact Or.inl (WithTop.coe_lt_top _)
    · exact Or.inl (WithTop.coe_lt_top _)
    · exact Or.inl (WithTop.coe_lt_top _)
    · exact Or.inl (WithTop.coe_lt_top _)
    · exact Or.inl (WithTop.coe_lt_coe.mpr (by norm_num))
  have hsel : nsga2Select Finset.univ witnessCrowdingJ 3 = ({0, 2, 3} : Finset (Fin 4)) := by
    rw [nsga2Select_def, nsga2Sorted_eq_of_pairwise (by decide) (by decide) hpair]; decide
  refine ⟨hsel, by rw [frontZero_witnessCrowdingJ]; decide, fun h ↦ ?_⟩
  rw [hsel, frontZero_witnessCrowdingJ] at h
  have hmem := h (Finset.mem_univ (1 : Fin 4)); simp at hmem

-- Zero-range guard witness: on a constant coordinate `g ≡ 5` over `Fin 4`, boundary elements
-- receive `⊤` and interior elements receive `0`.
example :
    coordCrowding (Finset.univ : Finset (Fin 4)) (fun _ ↦ (5 : ℝ)) 0 = ⊤ ∧
      coordCrowding (Finset.univ : Finset (Fin 4)) (fun _ ↦ (5 : ℝ)) 1 = 0 := by
  have hp : ([0, 1, 2, 3] : List (Fin 4)).Pairwise
      (fun u v : Fin 4 ↦ (5 : ℝ) < 5 ∨ (5 : ℝ) = 5 ∧ u ≤ v) := by
    refine pairwise_four ?_ ?_ ?_ ?_ ?_ ?_; all_goals exact Or.inr ⟨rfl, by decide⟩
  have hsort : coordSorted (Finset.univ : Finset (Fin 4)) (fun _ ↦ (5 : ℝ)) = [0, 1, 2, 3] :=
    coordSorted_eq_of_pairwise (by decide) (by decide) hp
  refine ⟨?_, ?_⟩
  · rw [coordCrowding_def, ite_eq_left (Finset.mem_univ 0), hsort]
    have hidx : ([0, 1, 2, 3] : List (Fin 4)).idxOf 0 = 0 := by decide
    rw [ite_eq_left (Or.inl hidx)]
  · have hk0 : (coordSorted Finset.univ (fun _ : Fin 4 ↦ (5 : ℝ))).idxOf 1 ≠ 0 := by
      rw [hsort]; decide
    have hkl : (coordSorted Finset.univ (fun _ : Fin 4 ↦ (5 : ℝ))).idxOf 1 + 1 ≠
        (coordSorted Finset.univ (fun _ : Fin 4 ↦ (5 : ℝ))).length := by
      rw [hsort]; decide
    rw [coordCrowding_interior_eq (Finset.mem_univ 1) hk0 hkl]; simp

end Witnesses

end Multiobjective
