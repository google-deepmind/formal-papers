module

public import PaperLib.Combinatorics.Digraph.Tournament

/-!
# Maximum-Forward Orderings and Feedback-Arc Degree Bounds

This module develops vertex orderings maximizing forward arcs (equivalently, minimizing feedback
arcs) in directed graphs (`Digraph V`), building on `PaperLib.Combinatorics.Digraph.Tournament`:
1. Forward/backward counts (`Digraph.enumForwardArcCount`, `Digraph.enumBackwardArcCount`,
   `Digraph.IsMaxForwardOrdering`) along `e: Fin m ≃ V`.
2. Algebra, monotonicity, `D.reverse`/`Fin.revPerm` duality, `D.arcCount`/`m.choose 2` bounds,
   tournament partition, `Digraph.Iso` invariance, and `Digraph.exists_isMaxForwardOrdering`.
3. `Digraph.moveToEnd`, exact shift formula (`Digraph.enumForwardArcCount_moveToEnd_trans`), and
   local suffix/prefix optimality (`suffix_backward_le_forward`, `prefix_backward_le_forward`).
4. Tournament suffix out-degree bounds (`card_gt_le_two_mul_outDegree`,
   `card_gt_le_two_mul_outDegree_induce`), `Digraph.initSegment`, `Digraph.prefixSet`, minimal
   prefix extraction, and `ncard_sdiff_prefixSet_le_two_mul_outDegree`.
5. `[Nontrivial]` witnesses on `Fin 3` (`Digraph.cycTournamentFinThree` and transitive tournament).

### Boundary regimes
All definitions and shift formulas hold for arbitrary `D: Digraph V` (allowing loops and bidirected
pairs) and every `m: ℕ` (including `m = 0, 1`, where counts are `0` and every ordering is maximal).
On bidirected digraphs `enumForwardArcCount + enumBackwardArcCount` may exceed `m.choose 2`
(`≤ D.arcCount` on finite `V`); tournaments partition all `m.choose 2` pairs into forward and
backward arcs.

## Main declarations
- `Digraph.enumForwardArcCount`, `Digraph.enumBackwardArcCount`, `Digraph.IsMaxForwardOrdering`,
  `Digraph.enumForwardArcCount_reverse`, `Digraph.enumForwardArcCount_le_arcCount`,
  `Digraph.enumForwardArcCount_add_enumBackwardArcCount_of_isTournament`,
  `Digraph.Iso.enumForwardArcCount_eq`, `Digraph.Iso.isMaxForwardOrdering_iff`,
  `Digraph.exists_isMaxForwardOrdering`
- `Digraph.moveToEnd`, `Digraph.enumForwardArcCount_moveToEnd_trans`,
  `Digraph.enumForwardArcCount_moveToEnd_add_ncard`,
  `Digraph.IsMaxForwardOrdering.suffix_backward_le_forward`,
  `Digraph.IsMaxForwardOrdering.prefix_backward_le_forward`
- `Digraph.IsMaxForwardOrdering.card_gt_le_two_mul_outDegree`,
  `Digraph.IsMaxForwardOrdering.card_gt_le_two_mul_outDegree_induce`, `Digraph.initSegment`,
  `Digraph.exists_minimal_initSegment`, `Digraph.prefixSet`, `Digraph.exists_minimal_prefixSet`,
  `Digraph.IsMaxForwardOrdering.ncard_sdiff_prefixSet_le_two_mul_outDegree`
- `Digraph.isMaxForwardOrdering_cycTournamentFinThree_refl`,
  `Digraph.not_isMaxForwardOrdering_cycTournamentFinThree_swap`,
  `Digraph.exists_fin_three_feedbackOrdering_witness`

## References

* António Girão, Freddie Illingworth, Lukas Michel, Michael Savery, Alex Scott, *Flashes and
  rainbows in tournaments*, arXiv:2305.13422 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace Digraph

private lemma ncard_setOf_eq_card_filter {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] : ({x : α | P x} : Set α).ncard = #{x : α | P x} := by
  rw [← Set.ncard_coe_finset]; congr 1; ext; simp

/-! ### 1. Forward and Backward Arc Counts and Maximum Forward Orderings -/

section Definitions
variable {V : Type*}

/-- The number of forward arcs of `D` relative to `e : Fin m ≃ V`:
ordered pairs `(i, j)` with `i < j` and `D.Adj (e i) (e j)`. -/
noncomputable def enumForwardArcCount (D : Digraph V) {m : ℕ} (e : Fin m ≃ V) : ℕ := by
  classical exact #{p : Fin m × Fin m | p.1 < p.2 ∧ D.Adj (e p.1) (e p.2)}

/-- Definitional `Set.ncard` characterization of `Digraph.enumForwardArcCount`. -/
lemma enumForwardArcCount_def (D : Digraph V) {m : ℕ} (e : Fin m ≃ V) :
    D.enumForwardArcCount e =
      ({p : Fin m × Fin m | p.1 < p.2 ∧ D.Adj (e p.1) (e p.2)} : Set (Fin m × Fin m)).ncard := by
  classical exact (ncard_setOf_eq_card_filter _).symm

/-- Decidable `Finset.filter` formula for `Digraph.enumForwardArcCount`. -/
theorem enumForwardArcCount_eq_card_filter (D : Digraph V) [DecidableRel D.Adj] {m : ℕ}
    (e : Fin m ≃ V) :
    D.enumForwardArcCount e = #{p : Fin m × Fin m | p.1 < p.2 ∧ D.Adj (e p.1) (e p.2)} := by
  rw [enumForwardArcCount]; congr

/-- The number of backward (feedback) arcs of `D` relative to `e : Fin m ≃ V`:
ordered pairs `(i, j)` with `i < j` and `D.Adj (e j) (e i)`. -/
noncomputable def enumBackwardArcCount (D : Digraph V) {m : ℕ} (e : Fin m ≃ V) : ℕ := by
  classical exact #{p : Fin m × Fin m | p.1 < p.2 ∧ D.Adj (e p.2) (e p.1)}

/-- Definitional `Set.ncard` characterization of `Digraph.enumBackwardArcCount`. -/
lemma enumBackwardArcCount_def (D : Digraph V) {m : ℕ} (e : Fin m ≃ V) :
    D.enumBackwardArcCount e =
      ({p : Fin m × Fin m | p.1 < p.2 ∧ D.Adj (e p.2) (e p.1)} : Set (Fin m × Fin m)).ncard := by
  classical exact (ncard_setOf_eq_card_filter _).symm

/-- Decidable `Finset.filter` formula for `Digraph.enumBackwardArcCount`. -/
theorem enumBackwardArcCount_eq_card_filter (D : Digraph V) [DecidableRel D.Adj] {m : ℕ}
    (e : Fin m ≃ V) :
    D.enumBackwardArcCount e = #{p : Fin m × Fin m | p.1 < p.2 ∧ D.Adj (e p.2) (e p.1)} := by
  rw [enumBackwardArcCount]; congr

/-- An ordering `e : Fin m ≃ V` maximizes forward arcs in `D` if
`D.enumForwardArcCount e' ≤ D.enumForwardArcCount e` for every `e' : Fin m ≃ V`. -/
def IsMaxForwardOrdering (D : Digraph V) {m : ℕ} (e : Fin m ≃ V) : Prop :=
  ∀ e' : Fin m ≃ V, D.enumForwardArcCount e' ≤ D.enumForwardArcCount e

/-- Definitional unfolding of `Digraph.IsMaxForwardOrdering`. -/
lemma isMaxForwardOrdering_def (D : Digraph V) {m : ℕ} (e : Fin m ≃ V) :
    D.IsMaxForwardOrdering e =
      ∀ e' : Fin m ≃ V, D.enumForwardArcCount e' ≤ D.enumForwardArcCount e := rfl

/-- Characterization of `Digraph.IsMaxForwardOrdering` over all bijections `Fin m ≃ V`. -/
@[simp, grind =] theorem isMaxForwardOrdering_iff {D : Digraph V} {m : ℕ} {e : Fin m ≃ V} :
    D.IsMaxForwardOrdering e ↔
      ∀ e' : Fin m ≃ V, D.enumForwardArcCount e' ≤ D.enumForwardArcCount e := .rfl

/-- Applying maximality of `e : Fin m ≃ V` to any competing ordering `e'`. -/
theorem IsMaxForwardOrdering.le {D : Digraph V} {m : ℕ} {e : Fin m ≃ V}
    (h : D.IsMaxForwardOrdering e) (e' : Fin m ≃ V) :
    D.enumForwardArcCount e' ≤ D.enumForwardArcCount e := h e'

end Definitions

/-! ### 2. Basic Properties, Converse, Bounds, Isomorphism Invariance, and Existence -/

section BasicAndExistence
variable {V : Type*}

private lemma card_fin_prod_lt (m : ℕ) : #{p : Fin m × Fin m | p.1 < p.2} = m.choose 2 := by
  have hsigma : #{p : Fin m × Fin m | p.1 < p.2} =
      #(Finset.univ.sigma fun j : Fin m ↦ Finset.univ.filter fun i : Fin m ↦ i < j) :=
    Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ by simp_all)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Sigma.snd h) (congrArg Sigma.fst h))
      (fun q hq ↦ by
        simp only [mem_sigma, mem_univ, mem_filter, true_and] at hq
        exact ⟨(q.2, q.1), by simp [hq], rfl⟩)
  rw [hsigma, Finset.card_sigma]
  have hcard : ∀ j : Fin m, #{i : Fin m | i < j} = j.val := fun j ↦ by
    rw [← Finset.card_range j.val]
    exact Finset.card_bij (fun i _ ↦ i.val)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) j.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
  simp_rw [hcard]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) m, Finset.sum_range_id, Nat.choose_two_right]

private lemma card_fin_prod_filter_vv [Fintype V] {m : ℕ} (e : Fin m ≃ V)
    (P : V → V → Prop) [DecidableRel P] :
    #{p : Fin m × Fin m | p.1 < p.2 ∧ P (e p.1) (e p.2)} =
      #{q : V × V | e.symm q.1 < e.symm q.2 ∧ P q.1 q.2} :=
  Finset.card_bij (fun p _ ↦ (e p.1, e p.2)) (fun p hp ↦ by simp_all)
    (fun _ _ _ _ h ↦
      Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h)))
    (fun q hq ↦ by
      simp only [mem_filter, mem_univ, true_and] at hq
      exact ⟨(e.symm q.1, e.symm q.2), by simp [hq.1, hq.2], by simp⟩)

private lemma card_fin_prod_filter_swap_vv [Fintype V] {m : ℕ} (e : Fin m ≃ V)
    (P : V → V → Prop) [DecidableRel P] :
    #{p : Fin m × Fin m | p.1 < p.2 ∧ P (e p.2) (e p.1)} =
      #{q : V × V | e.symm q.2 < e.symm q.1 ∧ P q.1 q.2} :=
  Finset.card_bij (fun p _ ↦ (e p.2, e p.1)) (fun p hp ↦ by simp_all)
    (fun _ _ _ _ h ↦
      Prod.ext (e.injective (congrArg Prod.snd h)) (e.injective (congrArg Prod.fst h)))
    (fun q hq ↦ by
      simp only [mem_filter, mem_univ, true_and] at hq
      exact ⟨(e.symm q.2, e.symm q.1), by simp [hq.1, hq.2], by simp⟩)

/-- Reversing all arcs swaps forward and backward arc counts. -/
@[simp] theorem enumForwardArcCount_reverse (D : Digraph V) {m : ℕ} (e : Fin m ≃ V) :
    D.reverse.enumForwardArcCount e = D.enumBackwardArcCount e := by
  classical rw [enumForwardArcCount_eq_card_filter, enumBackwardArcCount_eq_card_filter]; rfl

/-- Reversing all arcs swaps backward and forward arc counts. -/
@[simp] theorem enumBackwardArcCount_reverse (D : Digraph V) {m : ℕ} (e : Fin m ≃ V) :
    D.reverse.enumBackwardArcCount e = D.enumForwardArcCount e := by
  classical rw [enumBackwardArcCount_eq_card_filter, enumForwardArcCount_eq_card_filter]; rfl

/-- The empty digraph `⊥` has `0` forward arcs under every ordering. -/
@[simp] theorem enumForwardArcCount_bot {m : ℕ} (e : Fin m ≃ V) :
    (⊥ : Digraph V).enumForwardArcCount e = 0 := by
  classical rw [enumForwardArcCount_eq_card_filter]; simp

/-- The empty digraph `⊥` has `0` backward arcs under every ordering. -/
@[simp] theorem enumBackwardArcCount_bot {m : ℕ} (e : Fin m ≃ V) :
    (⊥ : Digraph V).enumBackwardArcCount e = 0 := by rw [← enumForwardArcCount_reverse]; simp

/-- The complete digraph `⊤` has `m.choose 2` forward arcs under every ordering `e : Fin m ≃ V`. -/
@[simp] theorem enumForwardArcCount_top {m : ℕ} (e : Fin m ≃ V) :
    (⊤ : Digraph V).enumForwardArcCount e = m.choose 2 := by
  classical rw [enumForwardArcCount_eq_card_filter]; simpa using card_fin_prod_lt m

/-- The complete digraph `⊤` has `m.choose 2` backward arcs under every ordering `e : Fin m ≃ V`. -/
@[simp] theorem enumBackwardArcCount_top {m : ℕ} (e : Fin m ≃ V) :
    (⊤ : Digraph V).enumBackwardArcCount e = m.choose 2 := by
  rw [← enumForwardArcCount_reverse]; simp

/-- On an empty vertex type, every ordering has `0` forward arcs. -/
theorem enumForwardArcCount_of_isEmpty [IsEmpty V] (D : Digraph V) {m : ℕ} (e : Fin m ≃ V) :
    D.enumForwardArcCount e = 0 := by
  have hm : IsEmpty (Fin m) := e.isEmpty
  classical
  rw [enumForwardArcCount_eq_card_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun p _ ↦ hm.false p.1

/-- On an empty vertex type, every ordering has `0` backward arcs. -/
theorem enumBackwardArcCount_of_isEmpty [IsEmpty V] (D : Digraph V) {m : ℕ} (e : Fin m ≃ V) :
    D.enumBackwardArcCount e = 0 := by
  rw [← enumForwardArcCount_reverse]; exact D.reverse.enumForwardArcCount_of_isEmpty e

/-- Forward arc count is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem enumForwardArcCount_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) {m : ℕ}
    (e : Fin m ≃ V) : D₁.enumForwardArcCount e ≤ D₂.enumForwardArcCount e := by
  classical
  rw [enumForwardArcCount_eq_card_filter, enumForwardArcCount_eq_card_filter]
  exact Finset.card_le_card fun p hp ↦ by
    simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact ⟨hp.1, h hp.2⟩

/-- Backward arc count is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem enumBackwardArcCount_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) {m : ℕ}
    (e : Fin m ≃ V) : D₁.enumBackwardArcCount e ≤ D₂.enumBackwardArcCount e := by
  rw [← enumForwardArcCount_reverse, ← enumForwardArcCount_reverse]
  exact enumForwardArcCount_mono (D₁ := D₁.reverse) (D₂ := D₂.reverse) (fun _ _ hadj ↦ h hadj) e

/-- Reversing the ordering `e` via `Fin.revPerm` exchanges forward and backward arc counts. -/
@[simp] theorem enumForwardArcCount_revPerm_trans (D : Digraph V) {m : ℕ} (e : Fin m ≃ V) :
    D.enumForwardArcCount (Fin.revPerm.trans e) = D.enumBackwardArcCount e := by
  classical
  rw [enumForwardArcCount_eq_card_filter, enumBackwardArcCount_eq_card_filter]
  refine Finset.card_bij (fun p _ ↦ (p.2.rev, p.1.rev))
    (fun p hp ↦ by
      simp only [mem_filter, mem_univ, Equiv.trans_apply, Fin.revPerm_apply, true_and] at hp ⊢
      exact ⟨Fin.rev_lt_rev.mpr hp.1, hp.2⟩)
    (fun _ _ _ _ h ↦
      Prod.ext (Fin.rev_inj.mp (congrArg Prod.snd h)) (Fin.rev_inj.mp (congrArg Prod.fst h)))
    (fun q hq ↦ by
      simp only [mem_filter, mem_univ, true_and] at hq
      exact ⟨(q.2.rev, q.1.rev), mem_filter.mpr ⟨mem_univ _, Fin.rev_lt_rev.mpr hq.1,
        by simpa using hq.2⟩, by simp⟩)

/-- Reversing the ordering `e` via `Fin.revPerm` exchanges backward and forward arc counts. -/
@[simp] theorem enumBackwardArcCount_revPerm_trans (D : Digraph V) {m : ℕ} (e : Fin m ≃ V) :
    D.enumBackwardArcCount (Fin.revPerm.trans e) = D.enumForwardArcCount e := by
  rw [← enumForwardArcCount_reverse, enumForwardArcCount_revPerm_trans,
    enumBackwardArcCount_reverse]

/-- Reversing both the digraph and the ordering preserves the forward arc count. -/
theorem enumForwardArcCount_reverse_revPerm_trans (D : Digraph V) {m : ℕ} (e : Fin m ≃ V) :
    D.reverse.enumForwardArcCount (Fin.revPerm.trans e) = D.enumForwardArcCount e := by
  simp

/-- Every ordering maximizes forward arcs in the empty digraph `⊥`. -/
theorem isMaxForwardOrdering_bot {m : ℕ} (e : Fin m ≃ V) :
    (⊥ : Digraph V).IsMaxForwardOrdering e := fun e' ↦ by simp

/-- `Fin.revPerm.trans e` maximizes forward arcs in `D.reverse` iff `e` does in `D`. -/
theorem isMaxForwardOrdering_reverse_revPerm_trans_iff (D : Digraph V) {m : ℕ} (e : Fin m ≃ V) :
    D.reverse.IsMaxForwardOrdering (Fin.revPerm.trans e) ↔ D.IsMaxForwardOrdering e := by
  simp only [Digraph.isMaxForwardOrdering_iff]
  refine ⟨fun h e' ↦ ?_, fun h e' ↦ ?_⟩
  · simpa only [enumForwardArcCount_reverse_revPerm_trans] using h (Fin.revPerm.trans e')
  · rw [enumForwardArcCount_reverse, ← enumForwardArcCount_revPerm_trans,
      enumForwardArcCount_reverse_revPerm_trans]
    exact h (Fin.revPerm.trans e')

/-- On any finite digraph `D`, forward plus backward arcs cannot exceed `D.arcCount`. -/
theorem enumForwardArcCount_add_enumBackwardArcCount_le_arcCount [Fintype V] (D : Digraph V)
    {m : ℕ} (e : Fin m ≃ V) :
    D.enumForwardArcCount e + D.enumBackwardArcCount e ≤ D.arcCount := by
  classical
  rw [enumForwardArcCount_eq_card_filter, enumBackwardArcCount_eq_card_filter,
    arcCount_eq_card_filter, card_fin_prod_filter_vv e D.Adj, card_fin_prod_filter_swap_vv e D.Adj]
  let F := univ.filter fun q : V × V ↦ e.symm q.1 < e.symm q.2 ∧ D.Adj q.1 q.2
  let B := univ.filter fun q : V × V ↦ e.symm q.2 < e.symm q.1 ∧ D.Adj q.1 q.2
  have hdisj : Disjoint F B := by
    rw [Finset.disjoint_filter]; intro q _ h1 h2; exact lt_asymm h1.1 h2.1
  have hsub : F ∪ B ⊆ univ.filter fun q : V × V ↦ D.Adj q.1 q.2 := fun q hq ↦ by
    simp only [mem_union, F, B, mem_filter, mem_univ, true_and] at hq ⊢; exact hq.elim (·.2) (·.2)
  rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hsub

/-- On any finite digraph `D`, `D.enumForwardArcCount e ≤ D.arcCount`. -/
theorem enumForwardArcCount_le_arcCount [Fintype V] (D : Digraph V) {m : ℕ} (e : Fin m ≃ V) :
    D.enumForwardArcCount e ≤ D.arcCount :=
  le_trans (Nat.le_add_right _ _) (D.enumForwardArcCount_add_enumBackwardArcCount_le_arcCount e)

/-- On any finite digraph `D`, `D.enumBackwardArcCount e ≤ D.arcCount`. -/
theorem enumBackwardArcCount_le_arcCount [Fintype V] (D : Digraph V) {m : ℕ} (e : Fin m ≃ V) :
    D.enumBackwardArcCount e ≤ D.arcCount :=
  le_trans (Nat.le_add_left _ _) (D.enumForwardArcCount_add_enumBackwardArcCount_le_arcCount e)

/-- On a finite loopless digraph, forward and backward arc counts sum to `D.arcCount`. -/
theorem IsLoopless.enumForwardArcCount_add_enumBackwardArcCount_eq_arcCount [Fintype V]
    {D : Digraph V} (hD : D.IsLoopless) {m : ℕ} (e : Fin m ≃ V) :
    D.enumForwardArcCount e + D.enumBackwardArcCount e = D.arcCount := by
  classical
  refine le_antisymm (D.enumForwardArcCount_add_enumBackwardArcCount_le_arcCount e) ?_
  rw [enumForwardArcCount_eq_card_filter, enumBackwardArcCount_eq_card_filter,
    arcCount_eq_card_filter, card_fin_prod_filter_vv e D.Adj, card_fin_prod_filter_swap_vv e D.Adj]
  let F := univ.filter fun q : V × V ↦ e.symm q.1 < e.symm q.2 ∧ D.Adj q.1 q.2
  let B := univ.filter fun q : V × V ↦ e.symm q.2 < e.symm q.1 ∧ D.Adj q.1 q.2
  have hsub : univ.filter (fun q : V × V ↦ D.Adj q.1 q.2) ⊆ F ∪ B := fun q hq ↦ by
    have hadj : D.Adj q.1 q.2 := (mem_filter.mp hq).2
    have hne : e.symm q.1 ≠ e.symm q.2 := fun heq ↦ hD.ne_of_adj hadj (e.symm.injective heq)
    simp only [mem_union, F, B, mem_filter, mem_univ, true_and]
    exact (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨h, hadj⟩) (fun h ↦ ⟨h, hadj⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le F B)

/-- In an oriented (asymmetric) digraph, forward plus backward arcs cannot exceed `m.choose 2`. -/
theorem IsOriented.enumForwardArcCount_add_enumBackwardArcCount_le {D : Digraph V}
    (hD : D.IsOriented) {m : ℕ} (e : Fin m ≃ V) :
    D.enumForwardArcCount e + D.enumBackwardArcCount e ≤ m.choose 2 := by
  classical
  rw [enumForwardArcCount_eq_card_filter, enumBackwardArcCount_eq_card_filter, ← card_fin_prod_lt m]
  let F := univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ D.Adj (e p.1) (e p.2)
  let B := univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ D.Adj (e p.2) (e p.1)
  have hdisj : Disjoint F B := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; exact hD.not_adj_symm h1.2 h2.2
  have hsub : F ∪ B ⊆ univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 := fun p hp ↦ by
    simp only [mem_union, F, B, mem_filter, mem_univ, true_and] at hp ⊢; exact hp.elim (·.1) (·.1)
  rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hsub

/-- In an oriented digraph, `D.enumForwardArcCount e ≤ m.choose 2`. -/
theorem IsOriented.enumForwardArcCount_le_choose_two {D : Digraph V} (hD : D.IsOriented) {m : ℕ}
    (e : Fin m ≃ V) : D.enumForwardArcCount e ≤ m.choose 2 :=
  le_trans (Nat.le_add_right _ _) (hD.enumForwardArcCount_add_enumBackwardArcCount_le e)

/-- In a tournament `D`, every ordering `e : Fin m ≃ V` partitions all `m.choose 2` unordered pairs:
`D.enumForwardArcCount e + D.enumBackwardArcCount e = m.choose 2`. -/
theorem enumForwardArcCount_add_enumBackwardArcCount_of_isTournament {D : Digraph V}
    (hD : D.IsTournament) {m : ℕ} (e : Fin m ≃ V) :
    D.enumForwardArcCount e + D.enumBackwardArcCount e = m.choose 2 := by
  classical
  refine le_antisymm (hD.isOriented.enumForwardArcCount_add_enumBackwardArcCount_le e) ?_
  rw [enumForwardArcCount_eq_card_filter, enumBackwardArcCount_eq_card_filter, ← card_fin_prod_lt m]
  let F := univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ D.Adj (e p.1) (e p.2)
  let B := univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ D.Adj (e p.2) (e p.1)
  have hsub : univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2) ⊆ F ∪ B := fun p hp ↦ by
    have hlt : p.1 < p.2 := (mem_filter.mp hp).2
    simp only [mem_union, F, B, mem_filter, mem_univ, true_and]
    exact (hD.adj_or_adj (e.injective.ne hlt.ne)).imp (fun h ↦ ⟨hlt, h⟩) (fun h ↦ ⟨hlt, h⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le F B)

/-- Digraph isomorphisms preserve forward arc counts under postcomposition `e.trans φ.toEquiv`. -/
theorem Iso.enumForwardArcCount_eq {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {m : ℕ} (e : Fin m ≃ V) :
    E.enumForwardArcCount (e.trans φ.toEquiv) = D.enumForwardArcCount e := by
  classical
  rw [enumForwardArcCount_eq_card_filter, enumForwardArcCount_eq_card_filter]
  congr 1; ext p; simp [φ.map_rel_iff]

/-- Digraph isomorphisms preserve backward arc counts under postcomposition `e.trans φ.toEquiv`. -/
theorem Iso.enumBackwardArcCount_eq {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {m : ℕ} (e : Fin m ≃ V) :
    E.enumBackwardArcCount (e.trans φ.toEquiv) = D.enumBackwardArcCount e := by
  classical
  rw [enumBackwardArcCount_eq_card_filter, enumBackwardArcCount_eq_card_filter]
  congr 1; ext p; simp [φ.map_rel_iff]

/-- Digraph isomorphisms preserve and reflect maximum forward-arc orderings. -/
theorem Iso.isMaxForwardOrdering_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {m : ℕ} (e : Fin m ≃ V) :
    E.IsMaxForwardOrdering (e.trans φ.toEquiv) ↔ D.IsMaxForwardOrdering e := by
  simp only [Digraph.isMaxForwardOrdering_iff]
  refine ⟨fun h e' ↦ by simpa [φ.enumForwardArcCount_eq] using h (e'.trans φ.toEquiv),
    fun h e' ↦ ?_⟩
  have h_eq : (e'.trans φ.toEquiv.symm).trans φ.toEquiv = e' := by ext x; simp
  rw [← h_eq, φ.enumForwardArcCount_eq, φ.enumForwardArcCount_eq]; exact h (e'.trans φ.toEquiv.symm)

/-- Whenever `Fin m ≃ V` is nonempty, `D` admits a maximum forward-arc ordering `e : Fin m ≃ V`. -/
theorem exists_isMaxForwardOrdering_of_equiv (D : Digraph V) {m : ℕ} (h : Nonempty (Fin m ≃ V)) :
    ∃ e : Fin m ≃ V, D.IsMaxForwardOrdering e := by
  obtain ⟨e₀⟩ := h
  classical
  obtain ⟨σ, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Equiv.Perm (Fin m)))
    (fun σ ↦ D.enumForwardArcCount (σ.trans e₀)) ⟨1, Finset.mem_univ 1⟩
  refine ⟨σ.trans e₀, fun e' ↦ ?_⟩
  have h_eq : (e'.trans e₀.symm).trans e₀ = e' := by ext x; simp
  rw [← h_eq]; exact hmax (e'.trans e₀.symm) (Finset.mem_univ _)

/-- Every finite digraph admits a maximum forward-arc ordering `e : Fin (Fintype.card V) ≃ V`. -/
theorem exists_isMaxForwardOrdering [Fintype V] (D : Digraph V) :
    ∃ e : Fin (Fintype.card V) ≃ V, D.IsMaxForwardOrdering e :=
  D.exists_isMaxForwardOrdering_of_equiv ⟨(Fintype.equivFin V).symm⟩

end BasicAndExistence

/-! ### 3. Move-to-End Permutation, Exact Shift Formula, and Local Optimality -/

section MoveToEndAndShift
variable {V : Type*}

/-- The permutation of `Fin m` that moves the element at index `i` to the final position
`Fin.last` (when `m = n + 1`) while preserving the relative order of all other indices:
`(moveToEnd i).trans e` places `e i` at `Fin.last n` and `e (i.succAbove x)` at
`Fin.castSucc x`. -/
def moveToEnd : ∀ {m : ℕ}, Fin m → Equiv.Perm (Fin m)
  | 0, i => Fin.elim0 i
  | n + 1, i =>
    { toFun := Fin.lastCases i i.succAbove
      invFun := i.insertNth (Fin.last n) Fin.castSucc
      left_inv := fun j ↦ by refine Fin.lastCases ?_ (fun x ↦ ?_) j <;> simp
      right_inv := fun j ↦ by refine Fin.succAboveCases i ?_ (fun x ↦ ?_) j <;> simp }

/-- Definitional unfolding of `Digraph.moveToEnd` on `Fin (n + 1)`. -/
lemma moveToEnd_def {n : ℕ} (i : Fin (n + 1)) :
    (moveToEnd i : Fin (n + 1) → Fin (n + 1)) = Fin.lastCases i i.succAbove := rfl

/-- At `Fin.last n`, `moveToEnd i` evaluates to `i`. -/
@[simp, grind =] theorem moveToEnd_last {n : ℕ} (i : Fin (n + 1)) :
    moveToEnd i (Fin.last n) = i := by dsimp [moveToEnd]; simp

/-- At `x.castSucc`, `moveToEnd i` evaluates to `i.succAbove x`. -/
@[simp, grind =] theorem moveToEnd_castSucc {n : ℕ} (i : Fin (n + 1)) (x : Fin n) :
    moveToEnd i x.castSucc = i.succAbove x := by dsimp [moveToEnd]; simp

/-- The inverse of `moveToEnd i` maps `i` to `Fin.last n`. -/
@[simp, grind =] theorem moveToEnd_symm_self {n : ℕ} (i : Fin (n + 1)) :
    (moveToEnd i).symm i = Fin.last n :=
  Fin.insertNth_apply_same (α := fun _ ↦ Fin (n + 1)) i (Fin.last n) Fin.castSucc

/-- The inverse of `moveToEnd i` maps `i.succAbove x` to `x.castSucc`. -/
@[simp, grind =] theorem moveToEnd_symm_succAbove {n : ℕ} (i : Fin (n + 1)) (x : Fin n) :
    (moveToEnd i).symm (i.succAbove x) = x.castSucc :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin (n + 1)) i (Fin.last n) Fin.castSucc x

/-- Moving `Fin.last n` to the end is the identity permutation. -/
@[simp] theorem moveToEnd_fin_last (n : ℕ) : moveToEnd (Fin.last n) = 1 := by
  ext j; refine Fin.lastCases ?_ (fun x ↦ ?_) j <;> simp [Fin.succAbove_last]

/-- Exact forward-arc shift formula when moving index `i` to the end of `e`:
the forward arcs lost are precisely `{j | i < j ∧ D.Adj (e i) (e j)}` and the forward arcs gained
are precisely `{j | i < j ∧ D.Adj (e j) (e i)}`. -/
theorem enumForwardArcCount_moveToEnd_trans (D : Digraph V) [DecidableRel D.Adj] {m : ℕ}
    (e : Fin m ≃ V) (i : Fin m) :
    D.enumForwardArcCount ((moveToEnd i).trans e) + #{j : Fin m | i < j ∧ D.Adj (e i) (e j)} =
      D.enumForwardArcCount e + #{j : Fin m | i < j ∧ D.Adj (e j) (e i)} := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    let σ := moveToEnd i
    rw [enumForwardArcCount_eq_card_filter, enumForwardArcCount_eq_card_filter]
    let Fnew := univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦
      p.1 < p.2 ∧ D.Adj (e (σ p.1)) (e (σ p.2))
    let Fold := univ.filter fun q : Fin (n + 1) × Fin (n + 1) ↦ q.1 < q.2 ∧ D.Adj (e q.1) (e q.2)
    let Fother := univ.filter fun q : Fin (n + 1) × Fin (n + 1) ↦
      q.1 < q.2 ∧ q.1 ≠ i ∧ q.2 ≠ i ∧ D.Adj (e q.1) (e q.2)
    let Fpref := univ.filter fun j : Fin (n + 1) ↦ j < i ∧ D.Adj (e j) (e i)
    let FsuffFwd := univ.filter fun j : Fin (n + 1) ↦ i < j ∧ D.Adj (e i) (e j)
    let FsuffBwd := univ.filter fun j : Fin (n + 1) ↦ i < j ∧ D.Adj (e j) (e i)
    have hsplitNew := (Finset.card_filter_add_card_filter_not (s := Fnew)
      (fun p ↦ p.2 < Fin.last n)).symm
    have hNewInit : #(Fnew.filter fun p ↦ p.2 < Fin.last n) = #Fother :=
      Finset.card_bij (fun p _ ↦ (σ p.1, σ p.2))
        (fun p hp ↦ by
          simp only [Fnew, mem_filter, mem_univ, true_and] at hp
          obtain ⟨y, hy⟩ := Fin.exists_castSucc_eq.mpr hp.2.ne
          obtain ⟨x, hx⟩ := Fin.exists_castSucc_eq.mpr (lt_trans hp.1.1 hp.2).ne
          have hlt := hp.1.1; have hadj := hp.1.2
          rw [← hx, ← hy] at hlt hadj; simp only [σ, moveToEnd_castSucc] at hadj
          simp only [Fother, mem_filter, mem_univ, true_and, ← hx, ← hy, σ, moveToEnd_castSucc]
          exact ⟨Fin.succAbove_lt_succAbove_iff.mpr (Fin.castSucc_lt_castSucc_iff.mp hlt),
            Fin.succAbove_ne i x, Fin.succAbove_ne i y, hadj⟩)
        (fun _ _ _ _ h ↦ Prod.ext (σ.injective (congrArg Prod.fst h))
          (σ.injective (congrArg Prod.snd h)))
        (fun q hq ↦ by
          simp only [Fother, mem_filter, mem_univ, true_and] at hq
          obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq hq.2.1
          obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hq.2.2.1
          refine ⟨(x.castSucc, y.castSucc), ?_, by simp [σ, hx, hy]⟩
          simp only [Fnew, mem_filter, mem_univ, true_and, σ, moveToEnd_castSucc]
          exact ⟨⟨Fin.castSucc_lt_castSucc_iff.mpr (Fin.succAbove_lt_succAbove_iff.mp
            (hx ▸ hy ▸ hq.1)), hx ▸ hy ▸ hq.2.2.2⟩, Fin.castSucc_lt_last y⟩)
    have hNewLast : #(Fnew.filter fun p ↦ ¬ p.2 < Fin.last n) = #Fpref + #FsuffBwd := by
      let J := univ.filter fun j : Fin (n + 1) ↦ j ≠ i ∧ D.Adj (e j) (e i)
      have hJ : #(Fnew.filter fun p ↦ ¬ p.2 < Fin.last n) = #J :=
        Finset.card_bij (fun p _ ↦ σ p.1)
          (fun p hp ↦ by
            simp only [Fnew, mem_filter, mem_univ, true_and] at hp
            have hp2 : p.2 = Fin.last n := le_antisymm (Fin.le_last p.2) (not_lt.mp hp.2)
            exact mem_filter.mpr ⟨mem_univ _, fun heq ↦ (hp.1.1.trans_eq hp2).ne
              (σ.injective (heq.trans (moveToEnd_last i).symm)), by simpa [σ, hp2] using hp.1.2⟩)
          (fun p₁ hp₁ p₂ hp₂ h ↦ by
            simp only [Fnew, mem_filter, mem_univ, true_and] at hp₁ hp₂
            exact Prod.ext (σ.injective h) ((le_antisymm (Fin.le_last p₁.2) (not_lt.mp hp₁.2)).trans
              (le_antisymm (Fin.le_last p₂.2) (not_lt.mp hp₂.2)).symm))
          (fun j hj ↦ by
            simp only [J, mem_filter, mem_univ, true_and] at hj
            have hne : σ.symm j ≠ Fin.last n := fun h ↦ hj.1 (by simpa [σ] using congrArg σ h)
            refine ⟨(σ.symm j, Fin.last n), ?_, σ.apply_symm_apply j⟩
            simp only [Fnew, mem_filter, mem_univ, true_and, σ, moveToEnd_last, not_lt, le_refl,
              and_true]
            exact ⟨Fin.lt_last_iff_ne_last.mpr hne, by simpa [σ] using hj.2⟩)
      have hJ1 : J.filter (fun j ↦ j < i) = Fpref := by
        ext j; simp only [J, Fpref, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨⟨_, h⟩, hlt⟩ ↦ ⟨hlt, h⟩, fun ⟨hlt, h⟩ ↦ ⟨⟨hlt.ne, h⟩, hlt⟩⟩
      have hJ2 : J.filter (fun j ↦ ¬ j < i) = FsuffBwd := by
        ext j; simp only [J, FsuffBwd, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨⟨hne, h⟩, hn⟩ ↦ ⟨(lt_or_gt_of_ne hne).resolve_left hn, h⟩,
          fun ⟨hlt, h⟩ ↦ ⟨⟨hlt.ne', h⟩, not_lt.mpr hlt.le⟩⟩
      rw [hJ, ← Finset.card_filter_add_card_filter_not (s := J) (fun j ↦ j < i), hJ1, hJ2]
    have hOldOther : Fold.filter (fun q ↦ q.1 ≠ i ∧ q.2 ≠ i) = Fother := by
      ext q; simp only [Fold, Fother, mem_filter, mem_univ, true_and]; tauto
    have hOldInv : #(Fold.filter fun q ↦ ¬ (q.1 ≠ i ∧ q.2 ≠ i)) = #Fpref + #FsuffFwd := by
      let R := Fold.filter fun q ↦ ¬ (q.1 ≠ i ∧ q.2 ≠ i)
      have hR1 : #(R.filter fun q ↦ q.2 = i) = #Fpref :=
        Finset.card_bij (fun q _ ↦ q.1)
          (fun q hq ↦ by
            simp only [R, Fold, mem_filter, mem_univ, true_and] at hq
            exact mem_filter.mpr ⟨mem_univ _, hq.2 ▸ hq.1.1.1, hq.2 ▸ hq.1.1.2⟩)
          (fun q₁ hq₁ q₂ hq₂ h ↦ by
            simp only [R, mem_filter] at hq₁ hq₂; exact Prod.ext h (hq₁.2.trans hq₂.2.symm))
          (fun j hj ↦ by
            simp only [Fpref, mem_filter, mem_univ, true_and] at hj
            exact ⟨(j, i), by simp [R, Fold, hj.1, hj.2, hj.1.ne], rfl⟩)
      have hR2 : #(R.filter fun q ↦ q.2 ≠ i) = #FsuffFwd :=
        Finset.card_bij (fun q _ ↦ q.2)
          (fun q hq ↦ by
            simp only [R, Fold, mem_filter, mem_univ, true_and] at hq
            have h1 : q.1 = i := by by_contra hne; exact hq.1.2 ⟨hne, hq.2⟩
            exact mem_filter.mpr ⟨mem_univ _, h1 ▸ hq.1.1.1, h1 ▸ hq.1.1.2⟩)
          (fun q₁ hq₁ q₂ hq₂ h ↦ by
            simp only [R, Fold, mem_filter, mem_univ, true_and] at hq₁ hq₂
            have h11 : q₁.1 = i := by by_contra hne; exact hq₁.1.2 ⟨hne, hq₁.2⟩
            have h12 : q₂.1 = i := by by_contra hne; exact hq₂.1.2 ⟨hne, hq₂.2⟩
            exact Prod.ext (h11.trans h12.symm) h)
          (fun j hj ↦ by
            simp only [FsuffFwd, mem_filter, mem_univ, true_and] at hj
            exact ⟨(i, j), by simp [R, Fold, hj.1, hj.2, hj.1.ne'], rfl⟩)
      rw [← Finset.card_filter_add_card_filter_not (s := R) (fun q ↦ q.2 = i), hR1, hR2]
    change #Fnew + #FsuffFwd = #Fold + #FsuffBwd
    rw [hsplitNew, hNewInit, hNewLast,
      ← Finset.card_filter_add_card_filter_not (s := Fold) (fun q ↦ q.1 ≠ i ∧ q.2 ≠ i),
      hOldOther, hOldInv]; omega

/-- Decidability-free `Set.ncard` form of `Digraph.enumForwardArcCount_moveToEnd_trans`. -/
theorem enumForwardArcCount_moveToEnd_add_ncard (D : Digraph V) {m : ℕ} (e : Fin m ≃ V)
    (i : Fin m) :
    D.enumForwardArcCount ((moveToEnd i).trans e) +
        ({j : Fin m | i < j ∧ D.Adj (e i) (e j)} : Set (Fin m)).ncard =
      D.enumForwardArcCount e +
        ({j : Fin m | i < j ∧ D.Adj (e j) (e i)} : Set (Fin m)).ncard := by
  classical
  rw [ncard_setOf_eq_card_filter, ncard_setOf_eq_card_filter]
  exact enumForwardArcCount_moveToEnd_trans D e i

/-- **Local suffix optimality** (`Set.ncard` form): in any maximum forward-arc ordering `e` of
any digraph `D`, for every `i`, the suffix backward count from `i` is at most the forward count. -/
theorem IsMaxForwardOrdering.suffix_backward_ncard_le_forward {D : Digraph V} {m : ℕ}
    {e : Fin m ≃ V} (he : D.IsMaxForwardOrdering e) (i : Fin m) :
    ({j : Fin m | i < j ∧ D.Adj (e j) (e i)} : Set (Fin m)).ncard ≤
      ({j : Fin m | i < j ∧ D.Adj (e i) (e j)} : Set (Fin m)).ncard := by
  have h1 := he.le ((moveToEnd i).trans e)
  have h2 := enumForwardArcCount_moveToEnd_add_ncard D e i
  omega

/-- **Local suffix optimality**: in any maximum forward-arc ordering `e` of any decidable digraph
`D`, `#{j | i < j ∧ D.Adj (e j) (e i)} ≤ #{j | i < j ∧ D.Adj (e i) (e j)}` for all `i`. -/
theorem IsMaxForwardOrdering.suffix_backward_le_forward {D : Digraph V} [DecidableRel D.Adj]
    {m : ℕ} {e : Fin m ≃ V} (he : D.IsMaxForwardOrdering e) (i : Fin m) :
    #{j : Fin m | i < j ∧ D.Adj (e j) (e i)} ≤ #{j : Fin m | i < j ∧ D.Adj (e i) (e j)} := by
  have hmax := he.le ((moveToEnd i).trans e)
  have hshift := enumForwardArcCount_moveToEnd_trans D e i
  omega

private lemma ncard_lt_rev_eq {m : ℕ} (i : Fin m) (P : Fin m → Prop) :
    ({j : Fin m | j < i ∧ P j} : Set (Fin m)).ncard =
      ({j : Fin m | i.rev < j ∧ P j.rev} : Set (Fin m)).ncard := by
  rw [← Set.ncard_image_of_injective _ Fin.rev_injective]
  congr 1; ext j; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨k, ⟨hk, hp⟩, hkj⟩ ↦ ?_, fun ⟨hlt, hp⟩ ↦ ?_⟩
  · subst hkj; exact ⟨Fin.rev_lt_rev.mpr hk, by simpa using hp⟩
  · exact ⟨j.rev, ⟨Fin.rev_lt_rev.mp (by simpa using hlt), hp⟩, Fin.rev_rev j⟩

/-- **Local prefix optimality** (`Set.ncard` form): in any maximum forward-arc ordering `e` of any
digraph `D`, for every `i`, prefix backward count into `i` ≤ prefix forward count into `i`. -/
theorem IsMaxForwardOrdering.prefix_backward_ncard_le_forward {D : Digraph V} {m : ℕ}
    {e : Fin m ≃ V} (he : D.IsMaxForwardOrdering e) (i : Fin m) :
    ({j : Fin m | j < i ∧ D.Adj (e i) (e j)} : Set (Fin m)).ncard ≤
      ({j : Fin m | j < i ∧ D.Adj (e j) (e i)} : Set (Fin m)).ncard := by
  have hrev := (isMaxForwardOrdering_reverse_revPerm_trans_iff D e).mpr he
  have hsuff := hrev.suffix_backward_ncard_le_forward i.rev
  rw [ncard_lt_rev_eq i (fun j ↦ D.Adj (e i) (e j)),
    ncard_lt_rev_eq i (fun j ↦ D.Adj (e j) (e i))]
  simpa only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev, reverse_adj] using hsuff

/-- **Local prefix optimality**: in any maximum forward-arc ordering `e` of any decidable digraph
`D`, `#{j | j < i ∧ D.Adj (e i) (e j)} ≤ #{j | j < i ∧ D.Adj (e j) (e i)}` for all `i`. -/
theorem IsMaxForwardOrdering.prefix_backward_le_forward {D : Digraph V} [DecidableRel D.Adj]
    {m : ℕ} {e : Fin m ≃ V} (he : D.IsMaxForwardOrdering e) (i : Fin m) :
    #{j : Fin m | j < i ∧ D.Adj (e i) (e j)} ≤ #{j : Fin m | j < i ∧ D.Adj (e j) (e i)} := by
  simpa only [ncard_setOf_eq_card_filter] using he.prefix_backward_ncard_le_forward i

end MoveToEndAndShift

/-! ### 4. Tournament Suffix Out-Degree Bounds, Initial Segments, and Minimal Prefix Lemma -/

section TournamentBoundsAndPrefixes
variable {V : Type*}

/-- **Tournament suffix forward-degree bound (`Set.ncard` form)**: in a maximum forward-arc
ordering `e` of a tournament `D`, for all `i ≤ k`,
`#{j | k < j} ≤ 2 * ({j | i < j ∧ D.Adj (e i) (e j)} : Set (Fin m)).ncard`. -/
theorem IsMaxForwardOrdering.card_gt_le_two_mul_suffix_ncard {D : Digraph V} (hD : D.IsTournament)
    {m : ℕ} {e : Fin m ≃ V} (he : D.IsMaxForwardOrdering e) {i k : Fin m} (hik : i ≤ k) :
    #{j : Fin m | k < j} ≤
      2 * ({j : Fin m | i < j ∧ D.Adj (e i) (e j)} : Set (Fin m)).ncard := by
  classical
  let A := univ.filter fun j : Fin m ↦ i < j ∧ D.Adj (e i) (e j)
  let B := univ.filter fun j : Fin m ↦ i < j ∧ D.Adj (e j) (e i)
  let T := univ.filter fun j : Fin m ↦ i < j
  have hKT : (univ.filter fun j : Fin m ↦ k < j) ⊆ T := fun j hj ↦
    mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt hik (mem_filter.mp hj).2⟩
  have hTAB : T ⊆ A ∪ B := fun j hj ↦ by
    have hlt : i < j := (mem_filter.mp hj).2
    simp only [mem_union, A, B, mem_filter, mem_univ, true_and]
    exact (hD.adj_or_adj (e.injective.ne hlt.ne)).imp (fun h ↦ ⟨hlt, h⟩) (fun h ↦ ⟨hlt, h⟩)
  rw [ncard_setOf_eq_card_filter]
  calc #{j : Fin m | k < j} ≤ #T := Finset.card_le_card hKT
    _ ≤ #(A ∪ B) := Finset.card_le_card hTAB
    _ ≤ #A + #B := Finset.card_union_le A B
    _ ≤ #A + #A := Nat.add_le_add_left (he.suffix_backward_le_forward i) #A
    _ = 2 * #A := (two_mul #A).symm

/-- **Tournament suffix forward-degree bound (`Finset.filter` form)**: in a maximum forward-arc
ordering `e` of a decidable tournament `D`, for all `i ≤ k`,
`#{j : Fin m | k < j} ≤ 2 * #{j : Fin m | i < j ∧ D.Adj (e i) (e j)}`. -/
theorem IsMaxForwardOrdering.card_gt_le_two_mul_suffix_filter {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsTournament) {m : ℕ} {e : Fin m ≃ V} (he : D.IsMaxForwardOrdering e)
    {i k : Fin m} (hik : i ≤ k) :
    #{j : Fin m | k < j} ≤ 2 * #{j : Fin m | i < j ∧ D.Adj (e i) (e j)} := by
  simpa [ncard_setOf_eq_card_filter] using he.card_gt_le_two_mul_suffix_ncard hD hik

/-- **Tournament suffix out-neighborhood bound (induced subdigraph)**: if `e : Fin m ≃ S` maximizes
forward arcs in `D.induce S` for a tournament `D`, then for all `i ≤ k`,
`#{j : Fin m | k < j} ≤ 2 * (D.outNeighborSet (e i).1 ∩ S).ncard`. -/
theorem IsMaxForwardOrdering.card_gt_le_two_mul_ncard_inter {D : Digraph V} (hD : D.IsTournament)
    {S : Set V} {m : ℕ} {e : Fin m ≃ S} (he : (D.induce S).IsMaxForwardOrdering e)
    {i k : Fin m} (hik : i ≤ k) :
    #{j : Fin m | k < j} ≤ 2 * (D.outNeighborSet (e i).val ∩ S).ncard := by
  have hsuff := he.card_gt_le_two_mul_suffix_ncard (hD.induce S) hik
  have hinj : ({j : Fin m | i < j ∧ (D.induce S).Adj (e i) (e j)} : Set (Fin m)).ncard ≤
      (D.outNeighborSet (e i).val ∩ S).ncard := by
    rw [← Set.ncard_image_of_injective _ (Subtype.val_injective.comp e.injective)]
    refine Set.ncard_le_ncard (fun v ⟨j, hj, hv⟩ ↦ ?_)
      ((Set.finite_coe_iff.mp (Finite.of_equiv (Fin m) e)).subset Set.inter_subset_right)
    exact hv ▸ ⟨mem_outNeighborSet_iff.mpr (induce_adj.mp hj.2), (e j).property⟩
  exact le_trans hsuff (Nat.mul_le_mul_left 2 hinj)

/-- **Tournament suffix out-degree bound**: in a finite tournament `D`, if `e : Fin m ≃ V` maximizes
forward arcs, then `#{j : Fin m | k < j} ≤ 2 * D.outDegree (e i)` for all `i ≤ k`. -/
theorem IsMaxForwardOrdering.card_gt_le_two_mul_outDegree [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {m : ℕ} {e : Fin m ≃ V} (he : D.IsMaxForwardOrdering e)
    {i k : Fin m} (hik : i ≤ k) : #{j : Fin m | k < j} ≤ 2 * D.outDegree (e i) := by
  have hsuff := he.card_gt_le_two_mul_suffix_ncard hD hik
  have hinj : ({j : Fin m | i < j ∧ D.Adj (e i) (e j)} : Set (Fin m)).ncard ≤
      D.outDegree (e i) := by
    rw [outDegree_def, ← Set.ncard_image_of_injective _ e.injective]
    exact Set.ncard_le_ncard (fun v ⟨j, hj, hv⟩ ↦ hv ▸ mem_outNeighborSet_iff.mpr hj.2)
      (Set.toFinite _)
  exact le_trans hsuff (Nat.mul_le_mul_left 2 hinj)

/-- **Induced tournament suffix out-degree bound**: in a finite tournament `D`, if `e : Fin m ≃ S`
maximizes forward arcs in `D.induce S`, then `#{j : Fin m | k < j} ≤ 2 * D.outDegree (e i).1`
for all `i ≤ k`. -/
theorem IsMaxForwardOrdering.card_gt_le_two_mul_outDegree_induce [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {S : Set V} {m : ℕ} {e : Fin m ≃ S}
    (he : (D.induce S).IsMaxForwardOrdering e) {i k : Fin m} (hik : i ≤ k) :
    #{j : Fin m | k < j} ≤ 2 * D.outDegree (e i).val := by
  have hle : (D.outNeighborSet (e i).val ∩ S).ncard ≤ D.outDegree (e i).val := by
    rw [outDegree_def]; exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
  exact le_trans (he.card_gt_le_two_mul_ncard_inter hD hik) (Nat.mul_le_mul_left 2 hle)

/-- The initial segment of length `min t m` of `e : Fin m ≃ W` (`e j` with `j.1 < t`). -/
def initSegment {W : Type*} {m : ℕ} (e : Fin m ≃ W) (t : ℕ) : Finset W :=
  (Finset.univ.filter fun j : Fin m ↦ j.val < t).map e.toEmbedding

/-- Definitional unfolding of `Digraph.initSegment`. -/
lemma initSegment_def {W : Type*} {m : ℕ} (e : Fin m ≃ W) (t : ℕ) :
    initSegment e t = (Finset.univ.filter fun j : Fin m ↦ j.val < t).map e.toEmbedding := rfl

/-- Membership in `initSegment e t` holds if and only if `(e.symm w).1 < t`. -/
@[simp, grind =] theorem mem_initSegment_iff {W : Type*} {m : ℕ} (e : Fin m ≃ W) (t : ℕ)
    (w : W) : w ∈ initSegment e t ↔ (e.symm w).val < t := by
  simp only [initSegment, mem_map, mem_filter, mem_univ, Equiv.toEmbedding_apply, true_and]
  exact ⟨fun ⟨j, hj, hje⟩ ↦ hje ▸ by simpa using hj, fun h ↦ ⟨e.symm w, h, e.apply_symm_apply w⟩⟩

/-- The length-`0` initial segment of `e` is empty. -/
@[simp] theorem initSegment_zero {W : Type*} {m : ℕ} (e : Fin m ≃ W) : initSegment e 0 = ∅ := by
  ext w; simp

/-- When `m ≤ t`, every element of `W` belongs to `initSegment e t`. -/
@[simp] theorem coe_initSegment_of_le {W : Type*} {m : ℕ} (e : Fin m ≃ W) {t : ℕ} (ht : m ≤ t) :
    (initSegment e t : Set W) = Set.univ := by
  ext w; simp [lt_of_lt_of_le (e.symm w).isLt ht]

/-- When `W` is finite and `m ≤ t`, `initSegment e t = Finset.univ`. -/
@[simp] theorem initSegment_eq_univ {W : Type*} [Fintype W] {m : ℕ} (e : Fin m ≃ W) {t : ℕ}
    (ht : m ≤ t) : initSegment e t = Finset.univ := by
  ext w; simp [lt_of_lt_of_le (e.symm w).isLt ht]

/-- The cardinality of `initSegment e t` equals `min t m`. -/
@[simp] theorem card_initSegment {W : Type*} {m : ℕ} (e : Fin m ≃ W) (t : ℕ) :
    #(initSegment e t) = min t m := by
  rw [initSegment, Finset.card_map, ← Finset.card_range (min t m)]
  refine Finset.card_bij (fun j _ ↦ j.val)
    (fun j hj ↦ Finset.mem_range.mpr (lt_min (Finset.mem_filter.mp hj).2 j.isLt))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) (min_le_right t m)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_lt_of_le (Finset.mem_range.mp hk) (min_le_left t m)⟩, rfl⟩)

/-- When `t ≤ m`, `initSegment e t` has exact cardinality `t`. -/
theorem card_initSegment_of_le {W : Type*} {m : ℕ} (e : Fin m ≃ W) {t : ℕ} (ht : t ≤ m) :
    #(initSegment e t) = t := by rw [card_initSegment, min_eq_left ht]

/-- Initial segments are monotone in the prefix length `t`. -/
theorem initSegment_mono {W : Type*} {m : ℕ} (e : Fin m ≃ W) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    initSegment e t₁ ⊆ initSegment e t₂ := fun w hw ↦
  (mem_initSegment_iff e t₂ w).mpr (lt_of_lt_of_le ((mem_initSegment_iff e t₁ w).mp hw) h)

/-- When `t < m`, `e ⟨t, ht⟩` does not lie in `initSegment e t`. -/
theorem notMem_initSegment_self {W : Type*} {m : ℕ} (e : Fin m ≃ W) {t : ℕ} (ht : t < m) :
    e ⟨t, ht⟩ ∉ initSegment e t := by simp

/-- When `t < m`, advancing the prefix length by `1` inserts `e ⟨t, ht⟩`. -/
theorem initSegment_succ {W : Type*} [DecidableEq W] {m : ℕ} (e : Fin m ≃ W) {t : ℕ}
    (ht : t < m) : initSegment e (t + 1) = insert (e ⟨t, ht⟩) (initSegment e t) := by
  ext w; simp only [mem_insert, mem_initSegment_iff, Nat.lt_succ_iff_lt_or_eq]; rw [or_comm]
  refine or_congr_left ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [← e.apply_symm_apply w]; congr 1; exact Fin.ext h

/-- The number of indices `j : Fin m` strictly exceeding `k` equals `m - (k.1 + 1)`. -/
theorem card_gt_eq_sub {m : ℕ} (k : Fin m) : #{j : Fin m | k < j} = m - (k.val + 1) := by
  have hbij : #{j : Fin m | k < j} = #(Finset.Ico (k.val + 1) m) :=
    Finset.card_bij (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun a ha ↦ ⟨⟨a, (Finset.mem_Ico.mp ha).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp ha).1⟩, rfl⟩)
  rw [hbij, Nat.card_Ico]

/-- **Minimal initial segment lemma**: for any predicate `P : Finset W → Prop` satisfied by
`initSegment e m`, there exists a least `t ≤ m` such that `P (initSegment e t)` holds. -/
theorem exists_minimal_initSegment {W : Type*} {m : ℕ} (e : Fin m ≃ W) (P : Finset W → Prop)
    (hm : P (initSegment e m)) :
    ∃ t ≤ m, P (initSegment e t) ∧ ∀ t' < t, ¬ P (initSegment e t') := by
  classical
  let T : Finset ℕ := (Finset.range (m + 1)).filter fun t ↦ P (initSegment e t)
  have hne : T.Nonempty := ⟨m, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self m), hm⟩⟩
  have hmem := Finset.min'_mem T hne
  have hle : T.min' hne ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hmem).1)
  refine ⟨T.min' hne, hle, (mem_filter.mp hmem).2, fun t' ht' hP ↦ not_lt_of_ge
    (Finset.min'_le T t' (mem_filter.mpr ⟨mem_range.mpr (by omega), hP⟩)) ht'⟩

/-- Positive minimal initial segment lemma: if moreover `¬ P ∅`, then `1 ≤ t ≤ m`. -/
theorem exists_minimal_initSegment_pos {W : Type*} {m : ℕ} (e : Fin m ≃ W) (P : Finset W → Prop)
    (h0 : ¬ P ∅) (hm : P (initSegment e m)) :
    ∃ t, 1 ≤ t ∧ t ≤ m ∧ P (initSegment e t) ∧ ∀ t' < t, ¬ P (initSegment e t') := by
  obtain ⟨t, htm, hP, hmin⟩ := exists_minimal_initSegment e P hm
  refine ⟨t, ?_, htm, hP, hmin⟩
  by_contra hlt; have ht0 : t = 0 := by omega
  rw [ht0, initSegment_zero] at hP; exact h0 hP

/-- The ambient vertex subset `prefixSet e t ⊆ S` corresponding to `initSegment e t`. -/
def prefixSet {S : Set V} {m : ℕ} (e : Fin m ≃ S) (t : ℕ) : Set V :=
  Subtype.val '' (initSegment e t : Set S)

/-- Definitional unfolding of `Digraph.prefixSet`. -/
lemma prefixSet_def {S : Set V} {m : ℕ} (e : Fin m ≃ S) (t : ℕ) :
    prefixSet e t = Subtype.val '' (initSegment e t : Set S) := rfl

/-- Membership characterization for `Digraph.prefixSet`. -/
@[simp, grind =] theorem mem_prefixSet_iff {S : Set V} {m : ℕ} (e : Fin m ≃ S) (t : ℕ) (v : V) :
    v ∈ prefixSet e t ↔ ∃ j : Fin m, j.val < t ∧ (e j).val = v := by
  simp only [prefixSet, Set.mem_image, Finset.mem_coe, mem_initSegment_iff]
  exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨e.symm u, hu, by simp [h]⟩,
    fun ⟨j, hj, h⟩ ↦ ⟨e j, by simpa using hj, h⟩⟩

/-- The length-`0` prefix set is empty. -/
@[simp] theorem prefixSet_zero {S : Set V} {m : ℕ} (e : Fin m ≃ S) : prefixSet e 0 = ∅ := by
  ext v; simp

/-- When `m ≤ t`, `prefixSet e t` equals the entire subset `S`. -/
@[simp] theorem prefixSet_of_le {S : Set V} {m : ℕ} (e : Fin m ≃ S) {t : ℕ} (ht : m ≤ t) :
    prefixSet e t = S := by
  rw [prefixSet_def, coe_initSegment_of_le e ht, Set.image_univ, Subtype.range_val]

/-- Every `prefixSet e t` is contained in `S`. -/
theorem prefixSet_subset {S : Set V} {m : ℕ} (e : Fin m ≃ S) (t : ℕ) : prefixSet e t ⊆ S :=
  fun _ ⟨u, _, h⟩ ↦ h ▸ u.property

/-- Prefix sets are monotone in the prefix length `t`. -/
theorem prefixSet_mono {S : Set V} {m : ℕ} (e : Fin m ≃ S) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    prefixSet e t₁ ⊆ prefixSet e t₂ :=
  Set.image_mono (Finset.coe_subset.mpr (initSegment_mono e h))

/-- The cardinality of `prefixSet e t` equals `min t m`. -/
theorem ncard_prefixSet {S : Set V} {m : ℕ} (e : Fin m ≃ S) (t : ℕ) :
    (prefixSet e t).ncard = min t m := by
  rw [prefixSet_def, Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_coe_finset, card_initSegment]

/-- When `t ≤ m`, `(prefixSet e t).ncard = t`. -/
theorem ncard_prefixSet_of_le {S : Set V} {m : ℕ} (e : Fin m ≃ S) {t : ℕ} (ht : t ≤ m) :
    (prefixSet e t).ncard = t := by rw [ncard_prefixSet, min_eq_left ht]

/-- When `t ≤ m`, the complement `S \ prefixSet e t` has cardinality `m - t`. -/
theorem ncard_sdiff_prefixSet {S : Set V} {m : ℕ} (e : Fin m ≃ S) {t : ℕ} (ht : t ≤ m) :
    (S \ prefixSet e t).ncard = m - t := by
  have hcardS : S.ncard = m := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hadd := Set.ncard_sdiff_add_ncard_of_subset (prefixSet_subset e t)
    (Set.finite_coe_iff.mp (Finite.of_equiv (Fin m) e))
  rw [ncard_prefixSet_of_le e ht, hcardS] at hadd; omega

/-- Minimal prefix set lemma for predicates `P : Set V → Prop` satisfied by `S`. -/
theorem exists_minimal_prefixSet {S : Set V} {m : ℕ} (e : Fin m ≃ S) (P : Set V → Prop)
    (hS : P S) : ∃ t ≤ m, P (prefixSet e t) ∧ ∀ t' < t, ¬ P (prefixSet e t') :=
  exists_minimal_initSegment e (fun A ↦ P (Subtype.val '' (A : Set S)))
    (by simpa [prefixSet_def, coe_initSegment_of_le e le_rfl] using hS)

/-- Positive minimal prefix set lemma: if moreover `¬ P ∅`, then `1 ≤ t ≤ m`. -/
theorem exists_minimal_prefixSet_pos {S : Set V} {m : ℕ} (e : Fin m ≃ S) (P : Set V → Prop)
    (h0 : ¬ P ∅) (hS : P S) :
    ∃ t, 1 ≤ t ∧ t ≤ m ∧ P (prefixSet e t) ∧ ∀ t' < t, ¬ P (prefixSet e t') :=
  exists_minimal_initSegment_pos e (fun A ↦ P (Subtype.val '' (A : Set S)))
    (by simpa using h0) (by simpa [prefixSet_def, coe_initSegment_of_le e le_rfl] using hS)

private lemma sub_le_two_mul_of_gt {m t b : ℕ} {i : Fin m} (hi : i.val < t)
    (h : ∀ k : Fin m, i ≤ k → #{j : Fin m | k < j} ≤ 2 * b) : m - t ≤ 2 * b := by
  by_cases htm : t ≤ m
  · have hgt := h ⟨t - 1, by omega⟩ (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
    rw [card_gt_eq_sub] at hgt; dsimp at hgt; omega
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge htm)]; exact Nat.zero_le _

/-- Suffix-size out-degree bound: if `e : Fin m ≃ V` maximizes forward arcs in a finite tournament
`D` and `i.1 < t`, then `m - t ≤ 2 * D.outDegree (e i)`. -/
theorem IsMaxForwardOrdering.sub_le_two_mul_outDegree [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {m : ℕ} {e : Fin m ≃ V} (he : D.IsMaxForwardOrdering e)
    {t : ℕ} {i : Fin m} (hi : i.val < t) : m - t ≤ 2 * D.outDegree (e i) :=
  sub_le_two_mul_of_gt hi fun _ hik ↦ he.card_gt_le_two_mul_outDegree hD hik

/-- Induced suffix-size out-degree bound: if `e : Fin m ≃ S` maximizes forward arcs in `D.induce S`
for a finite tournament `D` and `i.1 < t`, then `m - t ≤ 2 * D.outDegree (e i).1`. -/
theorem IsMaxForwardOrdering.sub_le_two_mul_outDegree_induce [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {S : Set V} {m : ℕ} {e : Fin m ≃ S}
    (he : (D.induce S).IsMaxForwardOrdering e) {t : ℕ} {i : Fin m} (hi : i.val < t) :
    m - t ≤ 2 * D.outDegree (e i).val :=
  sub_le_two_mul_of_gt hi fun _ hik ↦ he.card_gt_le_two_mul_outDegree_induce hD hik

/-- Additive induced cardinality bound: if `e : Fin m ≃ S` maximizes forward arcs in `D.induce S`
for a finite tournament `D` and `i.1 < t`, then `m ≤ t + 2 * D.outDegree (e i).1`. -/
theorem IsMaxForwardOrdering.card_le_add_two_mul_outDegree_induce [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {S : Set V} {m : ℕ} {e : Fin m ≃ S}
    (he : (D.induce S).IsMaxForwardOrdering e) {t : ℕ} {i : Fin m} (hi : i.val < t) :
    m ≤ t + 2 * D.outDegree (e i).val :=
  Nat.sub_le_iff_le_add'.mp (he.sub_le_two_mul_outDegree_induce hD hi)

/-- Prefix complement bound: for `v ∈ prefixSet e t` (`t ≤ m`),
`(S \ prefixSet e t).ncard ≤ 2 * D.outDegree v`. -/
theorem IsMaxForwardOrdering.ncard_sdiff_prefixSet_le_two_mul_outDegree [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {S : Set V} {m : ℕ} {e : Fin m ≃ S}
    (he : (D.induce S).IsMaxForwardOrdering e) {t : ℕ} (ht : t ≤ m) {v : V}
    (hv : v ∈ prefixSet e t) : (S \ prefixSet e t).ncard ≤ 2 * D.outDegree v := by
  obtain ⟨i, hi, rfl⟩ := (mem_prefixSet_iff e t v).mp hv
  rw [ncard_sdiff_prefixSet e ht]; exact he.sub_le_two_mul_outDegree_induce hD hi

end TournamentBoundsAndPrefixes

/-! ### 5. Concrete `[Nontrivial]` Witnesses on `Fin 3` -/

section Witnesses

/-- Under `Equiv.refl (Fin 3)`, `Digraph.cycTournamentFinThree` has `2` forward arcs. -/
theorem enumForwardArcCount_cycTournamentFinThree_refl :
    cycTournamentFinThree.enumForwardArcCount (Equiv.refl (Fin 3)) = 2 := by
  rw [enumForwardArcCount_eq_card_filter]; decide

/-- Under `Equiv.refl (Fin 3)`, `Digraph.cycTournamentFinThree` has `1` backward arc. -/
theorem enumBackwardArcCount_cycTournamentFinThree_refl :
    cycTournamentFinThree.enumBackwardArcCount (Equiv.refl (Fin 3)) = 1 := by
  rw [enumBackwardArcCount_eq_card_filter]; decide

/-- `Equiv.refl (Fin 3)` maximizes forward arcs in `Digraph.cycTournamentFinThree`. -/
theorem isMaxForwardOrdering_cycTournamentFinThree_refl :
    cycTournamentFinThree.IsMaxForwardOrdering (Equiv.refl (Fin 3)) := by
  intro e'; rw [enumForwardArcCount_cycTournamentFinThree_refl]
  have hle := isTournament_cycTournamentFinThree.isOriented.enumForwardArcCount_le_choose_two e'
  have hch : (3 : ℕ).choose 2 = 3 := by decide
  rw [hch] at hle; by_contra hgt
  have hb0 : cycTournamentFinThree.enumBackwardArcCount e' = 0 := by
    have hsum := enumForwardArcCount_add_enumBackwardArcCount_of_isTournament
      isTournament_cycTournamentFinThree e'
    rw [hch] at hsum; omega
  have hadj : ∀ {a b : Fin 3}, a < b → cycTournamentFinThree.Adj (e' a) (e' b) := fun hab ↦ by
    by_contra hn
    have hba :=
      (isTournament_cycTournamentFinThree.adj_or_adj (e'.injective.ne hab.ne)).resolve_left hn
    rw [enumBackwardArcCount_eq_card_filter, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem] at hb0
    exact hb0 (_, _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hba⟩)
  have h01 := hadj (by decide : (0 : Fin 3) < 1); have h02 := hadj (by decide : (0 : Fin 3) < 2)
  have h12_ne : e' 1 ≠ e' 2 := e'.injective.ne (by decide)
  rw [cycTournamentFinThree_adj] at h01 h02
  rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    rcases h02 with ⟨h0', h2⟩ | ⟨h0', h2⟩ | ⟨h0', h2⟩ <;> simp_all

/-- Under `Equiv.swap (0 : Fin 3) 2`, `Digraph.cycTournamentFinThree` has `1` forward arc. -/
theorem enumForwardArcCount_cycTournamentFinThree_swap :
    cycTournamentFinThree.enumForwardArcCount (Equiv.swap (0 : Fin 3) 2) = 1 := by
  rw [enumForwardArcCount_eq_card_filter]; decide

/-- `Equiv.swap (0 : Fin 3) 2` fails to maximize forward arcs in `Digraph.cycTournamentFinThree`. -/
theorem not_isMaxForwardOrdering_cycTournamentFinThree_swap :
    ¬ cycTournamentFinThree.IsMaxForwardOrdering (Equiv.swap (0 : Fin 3) 2) := by
  intro hmax; have hle := hmax.le (Equiv.refl (Fin 3))
  rw [enumForwardArcCount_cycTournamentFinThree_refl,
    enumForwardArcCount_cycTournamentFinThree_swap] at hle
  omega

/-- Combined `[Nontrivial]` witness on `Fin 3`: `Digraph.cycTournamentFinThree` (`2` vs `1` forward
arcs) and the transitive linear-order tournament (`3` forward, `0` backward arcs). -/
theorem exists_fin_three_feedbackOrdering_witness :
    (∃ (D : Digraph (Fin 3)) (e₁ e₂ : Fin 3 ≃ Fin 3),
      D.IsTournament ∧ D.IsMaxForwardOrdering e₁ ∧ D.enumBackwardArcCount e₁ = 1 ∧
        ¬ D.IsMaxForwardOrdering e₂ ∧ D.enumForwardArcCount e₂ < D.enumForwardArcCount e₁) ∧
    (∃ (T : Digraph (Fin 3)) (e : Fin 3 ≃ Fin 3),
      T.IsTournament ∧ T.IsMaxForwardOrdering e ∧
        T.enumForwardArcCount e = 3 ∧ T.enumBackwardArcCount e = 0) := by
  let T : Digraph (Fin 3) := ofLinearOrder (inferInstance : LinearOrder (Fin 3))
  have hrefl : T.enumForwardArcCount (Equiv.refl (Fin 3)) = 3 := by
    classical
    rw [enumForwardArcCount_eq_card_filter]
    have hcard : #{p : Fin 3 × Fin 3 | p.1 < p.2 ∧
        T.Adj ((Equiv.refl (Fin 3)) p.1) ((Equiv.refl (Fin 3)) p.2)} =
        #{p : Fin 3 × Fin 3 | p.1 < p.2} := by congr 1; ext p; simp [T, ofLinearOrder_adj]
    rw [hcard, card_fin_prod_lt]; decide
  refine ⟨⟨cycTournamentFinThree, Equiv.refl (Fin 3), Equiv.swap (0 : Fin 3) 2,
      isTournament_cycTournamentFinThree, isMaxForwardOrdering_cycTournamentFinThree_refl,
      enumBackwardArcCount_cycTournamentFinThree_refl,
      not_isMaxForwardOrdering_cycTournamentFinThree_swap, ?_⟩,
    ⟨T, Equiv.refl (Fin 3), isTournament_ofLinearOrder _, ?_, hrefl, ?_⟩⟩
  · rw [enumForwardArcCount_cycTournamentFinThree_swap,
      enumForwardArcCount_cycTournamentFinThree_refl]
    decide
  · intro e'; rw [hrefl]
    exact le_trans ((isTournament_ofLinearOrder _).isOriented.enumForwardArcCount_le_choose_two e')
      (by decide)
  · classical
    rw [enumBackwardArcCount_eq_card_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp; simp only [mem_filter, mem_univ, T, ofLinearOrder_adj, true_and] at hp
    exact lt_asymm hp.1 hp.2

end Witnesses
end Digraph
