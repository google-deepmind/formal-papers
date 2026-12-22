module

public import PaperLib.Combinatorics.HypergraphRegularity.AbsorbingHamiltonicity

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum Degrees, Directed Cut Counts, and Three-Parameter Robust Expanders

Foundational degree invariants, directed cut counts, and three-parameter robust expanders for
finite directed graphs (`Digraph V`), extending `Digraph.robustOutNeighborhood` and
`Digraph.IsRobustOutExpander` from
`PaperLib.Combinatorics.HypergraphRegularity.AbsorbingHamiltonicity`:

1. **Degrees and cut counts**: `Digraph.totalDegree`, `Digraph.minOutDegree`,
   `Digraph.minInDegree`, `Digraph.minSemidegree`, `Digraph.minTotalDegree` (`sInf`-based, with
   `[Nonempty V]`-guarded nat/real characterizations), and `Digraph.arcCountBetween` (neighborhood
   sums, reversal duality, monotonicity, oriented density bounds).
2. **Robust in-neighborhoods and three-parameter expanders**: `Digraph.robustInNeighborhood`,
   `Digraph.IsRobustInExpander`, `Digraph.IsRobustParamOutExpander`,
   `Digraph.IsRobustParamInExpander`, `Digraph.IsRobustExpander`, with reversal duality,
   monotonicity, isomorphism invariance, two-parameter equivalences, and large-set lower bounds.
3. **Vertex-deletion resilience**: stability of robust expansion and minimum semidegree under
   deleting a vertex subset `W` of size at most `ε * |V|` (`D.induce (W : Set V)ᶜ`).
4. **DeBiasio's out-to-in transfer**: converting robust `(ν, τ)`-out-expansion plus linear
   minimum semidegree into robust `(ν ^ 2 / 2, 2 * τ)`-in-expansion and two-sided robust
   `(ν ^ 2 / 2, ν ^ 2 / 2, 2 * τ)`-expansion.
5. **Non-vacuity and non-tautology witnesses**: explicit witnesses on `Fin 4` via
   `(⊤ : Digraph (Fin 4)).loopless` and `⊥`.

## Main declarations

- `Digraph.totalDegree`, `Digraph.minOutDegree`, `Digraph.minInDegree`, `Digraph.minSemidegree`,
  `Digraph.minTotalDegree`, `Digraph.arcCountBetween`, `Digraph.arcCountBetween_eq_sum_inNeighbor`,
  `Digraph.arcCountBetween_eq_sum_outNeighbor`, `Digraph.arcCountBetween_add_symm_le_mul`,
  `Digraph.two_mul_arcCountBetween_self_le`
- `Digraph.robustInNeighborhood`, `Digraph.IsRobustInExpander`,
  `Digraph.IsRobustParamOutExpander`, `Digraph.IsRobustParamInExpander`,
  `Digraph.IsRobustExpander`,
  `Digraph.IsRobustParamOutExpander.le_card_robustOutNeighborhood_of_large`,
  `Digraph.IsRobustParamInExpander.le_card_robustInNeighborhood_of_large`
- `Digraph.IsRobustParamOutExpander.induce_compl`,
  `Digraph.IsRobustParamInExpander.induce_compl`, `Digraph.IsRobustExpander.induce_compl`,
  `Digraph.sub_mul_card_le_outDegree_induce_compl`,
  `Digraph.sub_mul_card_le_inDegree_induce_compl`,
  `Digraph.sub_mul_card_le_minSemidegree_induce_compl`,
  `Digraph.sub_mul_card_compl_le_minSemidegree_induce_compl`
- `Digraph.IsRobustOutExpander.isRobustInExpander_of_minDegree`,
  `Digraph.IsRobustOutExpander.isRobustInExpander_of_minSemidegree`,
  `Digraph.IsRobustOutExpander.isRobustExpander_of_minSemidegree`
-/

public section

open Finset

namespace Digraph

/-! ### Section 1: Total Degrees, Minimum Degrees, and Directed Cut Counts -/

section MinDegrees

variable {V : Type*} [Fintype V]

/-- The total degree `d^+(v) + d^-(v)` of a vertex `v` in a finite digraph `D`. -/
noncomputable def totalDegree (D : Digraph V) (v : V) : ℕ := D.outDegree v + D.inDegree v

lemma totalDegree_def (D : Digraph V) (v : V) :
    D.totalDegree v = D.outDegree v + D.inDegree v := by rfl

@[simp] theorem totalDegree_reverse (D : Digraph V) (v : V) :
    D.reverse.totalDegree v = D.totalDegree v := by
  rw [totalDegree_def, totalDegree_def, outDegree_reverse, inDegree_reverse, add_comm]

@[simp] theorem totalDegree_bot (v : V) : (⊥ : Digraph V).totalDegree v = 0 := by
  simp [totalDegree_def]

@[gcongr] theorem totalDegree_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (v : V) :
    D₁.totalDegree v ≤ D₂.totalDegree v := by
  rw [totalDegree_def, totalDegree_def]
  exact Nat.add_le_add (outDegree_mono h v) (inDegree_mono h v)

/-- The minimum outdegree `δ^+(D) = inf_{v ∈ V} d^+(v)` of a finite digraph `D`. -/
noncomputable def minOutDegree (D : Digraph V) : ℕ := sInf (Set.range D.outDegree)

lemma minOutDegree_def (D : Digraph V) : D.minOutDegree = sInf (Set.range D.outDegree) := by rfl

/-- The minimum indegree `δ^-(D) = inf_{v ∈ V} d^-(v)` of a finite digraph `D`. -/
noncomputable def minInDegree (D : Digraph V) : ℕ := sInf (Set.range D.inDegree)

lemma minInDegree_def (D : Digraph V) : D.minInDegree = sInf (Set.range D.inDegree) := by rfl

/-- The minimum semidegree `δ^0(D) = min (δ^+(D), δ^-(D))` of a finite digraph `D`. -/
noncomputable def minSemidegree (D : Digraph V) : ℕ := min D.minOutDegree D.minInDegree

lemma minSemidegree_def (D : Digraph V) :
    D.minSemidegree = min D.minOutDegree D.minInDegree := by rfl

/-- The minimum total degree `δ(D) = inf_{v ∈ V} (d^+(v) + d^-(v))` of a finite digraph `D`. -/
noncomputable def minTotalDegree (D : Digraph V) : ℕ := sInf (Set.range D.totalDegree)

lemma minTotalDegree_def (D : Digraph V) :
    D.minTotalDegree = sInf (Set.range D.totalDegree) := by rfl

/-- Every vertex has outdegree at least `D.minOutDegree`. -/
theorem minOutDegree_le (D : Digraph V) (v : V) : D.minOutDegree ≤ D.outDegree v := by
  rw [minOutDegree_def]; exact Nat.sInf_le ⟨v, rfl⟩

/-- Every vertex has indegree at least `D.minInDegree`. -/
theorem minInDegree_le (D : Digraph V) (v : V) : D.minInDegree ≤ D.inDegree v := by
  rw [minInDegree_def]; exact Nat.sInf_le ⟨v, rfl⟩

/-- Every vertex has total degree at least `D.minTotalDegree`. -/
theorem minTotalDegree_le (D : Digraph V) (v : V) : D.minTotalDegree ≤ D.totalDegree v := by
  rw [minTotalDegree_def]; exact Nat.sInf_le ⟨v, rfl⟩

/-- Every vertex has outdegree at least `D.minSemidegree`. -/
theorem minSemidegree_le_outDegree (D : Digraph V) (v : V) : D.minSemidegree ≤ D.outDegree v := by
  rw [minSemidegree_def]; exact (min_le_left _ _).trans (D.minOutDegree_le v)

/-- Every vertex has indegree at least `D.minSemidegree`. -/
theorem minSemidegree_le_inDegree (D : Digraph V) (v : V) : D.minSemidegree ≤ D.inDegree v := by
  rw [minSemidegree_def]; exact (min_le_right _ _).trans (D.minInDegree_le v)

theorem le_minOutDegree_iff [Nonempty V] {D : Digraph V} {k : ℕ} :
    k ≤ D.minOutDegree ↔ ∀ v : V, k ≤ D.outDegree v := by
  rw [minOutDegree_def, le_csInf_iff (OrderBot.bddBelow _) (Set.range_nonempty _)]; simp

theorem le_minInDegree_iff [Nonempty V] {D : Digraph V} {k : ℕ} :
    k ≤ D.minInDegree ↔ ∀ v : V, k ≤ D.inDegree v := by
  rw [minInDegree_def, le_csInf_iff (OrderBot.bddBelow _) (Set.range_nonempty _)]; simp

theorem le_minSemidegree_iff [Nonempty V] {D : Digraph V} {k : ℕ} :
    k ≤ D.minSemidegree ↔ ∀ v : V, k ≤ D.outDegree v ∧ k ≤ D.inDegree v := by
  rw [minSemidegree_def, le_min_iff, le_minOutDegree_iff, le_minInDegree_iff, forall_and]

theorem le_minTotalDegree_iff [Nonempty V] {D : Digraph V} {k : ℕ} :
    k ≤ D.minTotalDegree ↔ ∀ v : V, k ≤ D.totalDegree v := by
  rw [minTotalDegree_def, le_csInf_iff (OrderBot.bddBelow _) (Set.range_nonempty _)]; simp

theorem real_le_minOutDegree_iff [Nonempty V] {D : Digraph V} {r : ℝ} :
    r ≤ (D.minOutDegree : ℝ) ↔ ∀ v : V, r ≤ (D.outDegree v : ℝ) := by
  refine ⟨fun h v ↦ h.trans (Nat.cast_le.mpr (D.minOutDegree_le v)), fun h ↦ ?_⟩
  obtain ⟨v, hv⟩ := Nat.sInf_mem (Set.range_nonempty D.outDegree)
  rw [minOutDegree_def, ← hv]; exact h v

theorem real_le_minInDegree_iff [Nonempty V] {D : Digraph V} {r : ℝ} :
    r ≤ (D.minInDegree : ℝ) ↔ ∀ v : V, r ≤ (D.inDegree v : ℝ) := by
  refine ⟨fun h v ↦ h.trans (Nat.cast_le.mpr (D.minInDegree_le v)), fun h ↦ ?_⟩
  obtain ⟨v, hv⟩ := Nat.sInf_mem (Set.range_nonempty D.inDegree)
  rw [minInDegree_def, ← hv]; exact h v

theorem real_le_minSemidegree_iff [Nonempty V] {D : Digraph V} {r : ℝ} :
    r ≤ (D.minSemidegree : ℝ) ↔
      ∀ v : V, r ≤ (D.outDegree v : ℝ) ∧ r ≤ (D.inDegree v : ℝ) := by
  rw [minSemidegree_def, Nat.cast_min, le_min_iff, real_le_minOutDegree_iff,
    real_le_minInDegree_iff, forall_and]

theorem real_le_minTotalDegree_iff [Nonempty V] {D : Digraph V} {r : ℝ} :
    r ≤ (D.minTotalDegree : ℝ) ↔ ∀ v : V, r ≤ (D.totalDegree v : ℝ) := by
  refine ⟨fun h v ↦ h.trans (Nat.cast_le.mpr (D.minTotalDegree_le v)), fun h ↦ ?_⟩
  obtain ⟨v, hv⟩ := Nat.sInf_mem (Set.range_nonempty D.totalDegree)
  rw [minTotalDegree_def, ← hv]; exact h v

@[simp] theorem minOutDegree_reverse (D : Digraph V) :
    D.reverse.minOutDegree = D.minInDegree := by
  rw [minOutDegree_def, minInDegree_def,
    show D.reverse.outDegree = D.inDegree from funext (outDegree_reverse D)]

@[simp] theorem minInDegree_reverse (D : Digraph V) :
    D.reverse.minInDegree = D.minOutDegree := by
  rw [minInDegree_def, minOutDegree_def,
    show D.reverse.inDegree = D.outDegree from funext (inDegree_reverse D)]

@[simp] theorem minSemidegree_reverse (D : Digraph V) :
    D.reverse.minSemidegree = D.minSemidegree := by
  rw [minSemidegree_def, minSemidegree_def, minOutDegree_reverse, minInDegree_reverse, min_comm]

@[simp] theorem minTotalDegree_reverse (D : Digraph V) :
    D.reverse.minTotalDegree = D.minTotalDegree := by
  rw [minTotalDegree_def, minTotalDegree_def,
    show D.reverse.totalDegree = D.totalDegree from funext (totalDegree_reverse D)]

@[simp] theorem minOutDegree_bot : (⊥ : Digraph V).minOutDegree = 0 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [minOutDegree_def, Set.range_eq_empty_iff.mpr hV, Nat.sInf_empty]
  · have h := (⊥ : Digraph V).minOutDegree_le (Classical.arbitrary V); simpa using h

@[simp] theorem minInDegree_bot : (⊥ : Digraph V).minInDegree = 0 := by
  rw [← minOutDegree_reverse, reverse_bot, minOutDegree_bot]

@[simp] theorem minSemidegree_bot : (⊥ : Digraph V).minSemidegree = 0 := by
  rw [minSemidegree_def, minOutDegree_bot, minInDegree_bot, min_self]

@[simp] theorem minTotalDegree_bot : (⊥ : Digraph V).minTotalDegree = 0 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [minTotalDegree_def, Set.range_eq_empty_iff.mpr hV, Nat.sInf_empty]
  · have h := (⊥ : Digraph V).minTotalDegree_le (Classical.arbitrary V); simpa using h

end MinDegrees

section ArcCountBetween

variable {V : Type*}

/-- The number `e_D(A, B)` of directed arcs of `D` with tail in `A` and head in `B`. -/
noncomputable def arcCountBetween (D : Digraph V) (A B : Finset V) : ℕ := by
  classical exact #{p ∈ A ×ˢ B | D.Adj p.1 p.2}

lemma arcCountBetween_def (D : Digraph V) (A B : Finset V) :
    D.arcCountBetween A B = (((A : Set V) ×ˢ (B : Set V)) ∩ D.arcSet).ncard := by
  classical rw [arcCountBetween, ← Set.ncard_coe_finset]; congr 1; ext p; simp

/-- On a decidable adjacency relation, `D.arcCountBetween A B` equals
`#{p ∈ A ×ˢ B | D.Adj p.1 p.2}`. -/
theorem arcCountBetween_eq_card_filter (D : Digraph V) [DecidableRel D.Adj] (A B : Finset V) :
    D.arcCountBetween A B = #{p ∈ A ×ˢ B | D.Adj p.1 p.2} := by rw [arcCountBetween]; congr

private lemma card_filter_prod_swap (P : V → V → Prop) [DecidablePred fun p : V × V ↦ P p.1 p.2]
    [DecidablePred fun p : V × V ↦ P p.2 p.1] (A B : Finset V) :
    #{p ∈ B ×ˢ A | P p.1 p.2} = #{p ∈ A ×ˢ B | P p.2 p.1} :=
  Finset.card_bij (fun p _ ↦ p.swap)
    (fun p hp ↦ by simp only [mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
    (fun _ _ _ _ hEq ↦ Prod.swap_injective hEq)
    (fun p hp ↦ by
      simp only [mem_filter, mem_product] at hp
      exact ⟨p.swap, mem_filter.mpr ⟨mem_product.mpr ⟨hp.1.2, hp.1.1⟩, hp.2⟩, by simp⟩)

@[simp] theorem arcCountBetween_reverse (D : Digraph V) (A B : Finset V) :
    D.reverse.arcCountBetween A B = D.arcCountBetween B A := by
  classical
  rw [arcCountBetween_eq_card_filter, arcCountBetween_eq_card_filter]
  simpa [reverse_adj] using (card_filter_prod_swap D.Adj A B).symm

/-- Directed arcs from `A` to `B` equal the sum over `u ∈ A` of out-neighbors of `u` in `B`. -/
theorem arcCountBetween_eq_sum_outNeighbor (D : Digraph V) (A B : Finset V) :
    D.arcCountBetween A B = ∑ u ∈ A, (D.outNeighborSet u ∩ (B : Set V)).ncard := by
  classical
  rw [arcCountBetween_eq_card_filter]
  have hnc : ∀ u : V, (D.outNeighborSet u ∩ (B : Set V)).ncard = #{v ∈ B | D.Adj u v} := fun u ↦ by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [and_comm]
  simp_rw [hnc]; rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩)
    (fun p hp ↦ by simp only [mem_filter, mem_product] at hp; simp [hp.1.1, hp.1.2, hp.2])
    (fun _ _ _ _ h ↦ Prod.ext (Sigma.mk.inj h).1 (eq_of_heq (Sigma.mk.inj h).2))
    (fun q hq ↦ by
      simp only [mem_sigma, mem_filter] at hq
      exact ⟨(q.1, q.2), mem_filter.mpr ⟨mem_product.mpr ⟨hq.1, hq.2.1⟩, hq.2.2⟩, rfl⟩)

/-- Directed arcs from `A` to `B` equal the sum over `v ∈ B` of in-neighbors of `v` in `A`. -/
theorem arcCountBetween_eq_sum_inNeighbor (D : Digraph V) (A B : Finset V) :
    D.arcCountBetween A B = ∑ v ∈ B, (D.inNeighborSet v ∩ (A : Set V)).ncard := by
  simpa [outNeighborSet_reverse] using arcCountBetween_eq_sum_outNeighbor D.reverse B A

@[simp] theorem arcCountBetween_empty_left (D : Digraph V) (B : Finset V) :
    D.arcCountBetween ∅ B = 0 := by rw [arcCountBetween_eq_sum_outNeighbor, sum_empty]

@[simp] theorem arcCountBetween_empty_right (D : Digraph V) (A : Finset V) :
    D.arcCountBetween A ∅ = 0 := by rw [arcCountBetween_eq_sum_inNeighbor, sum_empty]

@[simp] theorem arcCountBetween_bot (A B : Finset V) :
    (⊥ : Digraph V).arcCountBetween A B = 0 := by simp [arcCountBetween_eq_sum_outNeighbor]

@[gcongr] theorem arcCountBetween_mono_left (D : Digraph V) {A₁ A₂ : Finset V} (h : A₁ ⊆ A₂)
    (B : Finset V) : D.arcCountBetween A₁ B ≤ D.arcCountBetween A₂ B := by
  rw [arcCountBetween_eq_sum_outNeighbor, arcCountBetween_eq_sum_outNeighbor]
  exact sum_le_sum_of_subset h

@[gcongr] theorem arcCountBetween_mono_right (D : Digraph V) (A : Finset V) {B₁ B₂ : Finset V}
    (h : B₁ ⊆ B₂) : D.arcCountBetween A B₁ ≤ D.arcCountBetween A B₂ := by
  rw [arcCountBetween_eq_sum_inNeighbor, arcCountBetween_eq_sum_inNeighbor]
  exact sum_le_sum_of_subset h

/-- Summing outgoing arcs from `A` to `univ` equals the sum of outdegrees over `A`. -/
theorem arcCountBetween_univ_right [Fintype V] (D : Digraph V) (A : Finset V) :
    D.arcCountBetween A univ = ∑ u ∈ A, D.outDegree u := by
  rw [arcCountBetween_eq_sum_outNeighbor]
  exact sum_congr rfl fun u _ ↦ by rw [coe_univ, Set.inter_univ, outDegree_def]

/-- Summing incoming arcs from `univ` to `B` equals the sum of indegrees over `B`. -/
theorem arcCountBetween_univ_left [Fintype V] (D : Digraph V) (B : Finset V) :
    D.arcCountBetween univ B = ∑ v ∈ B, D.inDegree v := by
  rw [arcCountBetween_eq_sum_inNeighbor]
  exact sum_congr rfl fun v _ ↦ by rw [coe_univ, Set.inter_univ, inDegree_def]

/-- In an oriented (asymmetric) digraph `D`, the total number of arcs between `A` and `B` in both
directions is at most `#A * #B`. -/
theorem arcCountBetween_add_symm_le_mul {D : Digraph V} (h : D.IsOriented) (A B : Finset V) :
    D.arcCountBetween A B + D.arcCountBetween B A ≤ #A * #B := by
  classical
  rw [arcCountBetween_eq_card_filter, arcCountBetween_eq_card_filter,
    card_filter_prod_swap D.Adj A B]
  have hdisj : Disjoint ((A ×ˢ B).filter fun p ↦ D.Adj p.1 p.2)
      ((A ×ˢ B).filter fun p ↦ D.Adj p.2 p.1) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h.not_adj_symm h1 h2
  rw [← card_union_of_disjoint hdisj]
  exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans_eq
    (card_product A B)

/-- In an oriented (asymmetric) digraph `D`, twice the number of arcs inside `A` is at most
`#A * (#A - 1)`. -/
theorem two_mul_arcCountBetween_self_le {D : Digraph V} (h : D.IsOriented) (A : Finset V) :
    2 * D.arcCountBetween A A ≤ #A * (#A - 1) := by
  classical
  rw [arcCountBetween_eq_card_filter, two_mul]
  conv_lhs => rhs; rw [card_filter_prod_swap D.Adj A A]
  have hdisj : Disjoint ((A ×ˢ A).filter fun p ↦ D.Adj p.1 p.2)
      ((A ×ˢ A).filter fun p ↦ D.Adj p.2 p.1) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h.not_adj_symm h1 h2
  rw [← card_union_of_disjoint hdisj]
  have hsub : ((A ×ˢ A).filter fun p ↦ D.Adj p.1 p.2) ∪
      ((A ×ˢ A).filter fun p ↦ D.Adj p.2 p.1) ⊆ A.offDiag := by
    intro p hp
    simp only [mem_union, mem_filter, mem_product, mem_offDiag] at hp ⊢
    rcases hp with ⟨⟨h1, h2⟩, hadj⟩ | ⟨⟨h1, h2⟩, hadj⟩
    · exact ⟨h1, h2, h.isLoopless.ne_of_adj hadj⟩
    · exact ⟨h1, h2, (h.isLoopless.ne_of_adj hadj).symm⟩
  calc
    #(((A ×ˢ A).filter fun p ↦ D.Adj p.1 p.2) ∪ ((A ×ˢ A).filter fun p ↦ D.Adj p.2 p.1))
        ≤ #A.offDiag := card_le_card hsub
    _ = #A * #A - #A := offDiag_card A
    _ = #A * (#A - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]

end ArcCountBetween

/-! ### Section 2: Robust In-Neighborhoods and Three-Parameter Robust Expanders -/

section ThreeParamExpanders

variable {V : Type*} [Fintype V]

/-- The `ν`-**robust in-neighborhood** `RN^-_{ν, D}(S) = {v : V | |N^+_D(v) ∩ S| ≥ ν * |V|}` of
a vertex subset `S : Finset V` in a finite directed graph `D`, defined as the robust
out-neighborhood of `S` in `D.reverse`. -/
noncomputable def robustInNeighborhood (D : Digraph V) (ν : ℝ) (S : Finset V) : Finset V :=
  D.reverse.robustOutNeighborhood ν S

lemma robustInNeighborhood_def (D : Digraph V) (ν : ℝ) (S : Finset V) :
    D.robustInNeighborhood ν S = D.reverse.robustOutNeighborhood ν S := by rfl

@[simp, grind =] theorem mem_robustInNeighborhood_iff {D : Digraph V} {ν : ℝ}
    {S : Finset V} {v : V} :
    v ∈ D.robustInNeighborhood ν S ↔
      ν * (Fintype.card V : ℝ) ≤ ((D.outNeighborSet v ∩ (S : Set V)).ncard : ℝ) := by
  rw [robustInNeighborhood_def, mem_robustOutNeighborhood_iff, inNeighborSet_reverse]

@[simp] theorem robustInNeighborhood_reverse (D : Digraph V) (ν : ℝ) (S : Finset V) :
    D.reverse.robustInNeighborhood ν S = D.robustOutNeighborhood ν S := by
  rw [robustInNeighborhood_def, reverse_reverse]

@[simp] theorem robustOutNeighborhood_reverse (D : Digraph V) (ν : ℝ) (S : Finset V) :
    D.reverse.robustOutNeighborhood ν S = D.robustInNeighborhood ν S := by rfl

/-- `Digraph.robustOutNeighborhood` is monotone in `D` and `S`, and antitone in `ν`. -/
theorem robustOutNeighborhood_mono {D₁ D₂ : Digraph V} {ν₁ ν₂ : ℝ} {S₁ S₂ : Finset V}
    (hD : D₁ ≤ D₂) (hν : ν₂ ≤ ν₁) (hS : S₁ ⊆ S₂) :
    D₁.robustOutNeighborhood ν₁ S₁ ⊆ D₂.robustOutNeighborhood ν₂ S₂ := by
  intro v hv; rw [mem_robustOutNeighborhood_iff] at hv ⊢
  have hnc : (D₁.inNeighborSet v ∩ (S₁ : Set V)).ncard ≤
      (D₂.inNeighborSet v ∩ (S₂ : Set V)).ncard :=
    Set.ncard_le_ncard (fun _ hu ↦ ⟨hD hu.1, hS hu.2⟩) (Set.toFinite _)
  exact ((mul_le_mul_of_nonneg_right hν (Nat.cast_nonneg _)).trans hv).trans (Nat.cast_le.mpr hnc)

/-- `Digraph.robustInNeighborhood` is monotone in `D` and `S`, and antitone in `ν`. -/
theorem robustInNeighborhood_mono {D₁ D₂ : Digraph V} {ν₁ ν₂ : ℝ} {S₁ S₂ : Finset V}
    (hD : D₁ ≤ D₂) (hν : ν₂ ≤ ν₁) (hS : S₁ ⊆ S₂) :
    D₁.robustInNeighborhood ν₁ S₁ ⊆ D₂.robustInNeighborhood ν₂ S₂ :=
  robustOutNeighborhood_mono (reverse_mono hD) hν hS

/-- A finite directed graph `D` on `V` is a **robust `(ν, τ)`-in-expander** if its converse
`D.reverse` is a robust `(ν, τ)`-out-expander. -/
def IsRobustInExpander (D : Digraph V) (ν τ : ℝ) : Prop := D.reverse.IsRobustOutExpander ν τ

lemma isRobustInExpander_def (D : Digraph V) (ν τ : ℝ) :
    D.IsRobustInExpander ν τ = D.reverse.IsRobustOutExpander ν τ := by rfl

@[simp, grind =] theorem isRobustInExpander_iff {D : Digraph V} {ν τ : ℝ} :
    D.IsRobustInExpander ν τ ↔
      ∀ S : Finset V, τ * (Fintype.card V : ℝ) ≤ (#S : ℝ) →
        (#S : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
        (#S : ℝ) + ν * (Fintype.card V : ℝ) ≤ (#(D.robustInNeighborhood ν S) : ℝ) := by
  rw [isRobustInExpander_def, isRobustOutExpander_iff]; rfl

theorem isRobustInExpander_reverse_iff {D : Digraph V} {ν τ : ℝ} :
    D.reverse.IsRobustInExpander ν τ ↔ D.IsRobustOutExpander ν τ := by
  rw [isRobustInExpander_def, reverse_reverse]

theorem isRobustOutExpander_reverse_iff {D : Digraph V} {ν τ : ℝ} :
    D.reverse.IsRobustOutExpander ν τ ↔ D.IsRobustInExpander ν τ := by rfl

/-- Robust in-expansion is monotone in `D` and `τ`, and antitone in `ν`. -/
theorem IsRobustInExpander.mono {D₁ D₂ : Digraph V} {ν₁ ν₂ τ₁ τ₂ : ℝ}
    (h : D₁.IsRobustInExpander ν₁ τ₁) (hD : D₁ ≤ D₂) (hν : ν₂ ≤ ν₁) (hτ : τ₁ ≤ τ₂) :
    D₂.IsRobustInExpander ν₂ τ₂ :=
  IsRobustOutExpander.mono h (reverse_mono hD) hν hτ

/-- A finite directed graph `D` on `V` is a **robust `(μ, ν, τ)`-out-expander** if every vertex
subset `S : Finset V` with `τ * |V| ≤ |S| ≤ (1 - τ) * |V|` satisfies
`|RN^+_{ν, D}(S)| ≥ |S| + μ * |V|`. -/
def IsRobustParamOutExpander (D : Digraph V) (μ ν τ : ℝ) : Prop :=
  ∀ S : Finset V, τ * (Fintype.card V : ℝ) ≤ (#S : ℝ) →
    (#S : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
    (#S : ℝ) + μ * (Fintype.card V : ℝ) ≤ (#(D.robustOutNeighborhood ν S) : ℝ)

lemma isRobustParamOutExpander_def (D : Digraph V) (μ ν τ : ℝ) :
    D.IsRobustParamOutExpander μ ν τ =
      ∀ S : Finset V, τ * (Fintype.card V : ℝ) ≤ (#S : ℝ) →
        (#S : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
        (#S : ℝ) + μ * (Fintype.card V : ℝ) ≤ (#(D.robustOutNeighborhood ν S) : ℝ) := by rfl

@[simp, grind =] theorem isRobustParamOutExpander_iff {D : Digraph V} {μ ν τ : ℝ} :
    D.IsRobustParamOutExpander μ ν τ ↔
      ∀ S : Finset V, τ * (Fintype.card V : ℝ) ≤ (#S : ℝ) →
        (#S : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
        (#S : ℝ) + μ * (Fintype.card V : ℝ) ≤ (#(D.robustOutNeighborhood ν S) : ℝ) := by rfl

/-- A finite directed graph `D` on `V` is a **robust `(μ, ν, τ)`-in-expander** if its converse
`D.reverse` is a robust `(μ, ν, τ)`-out-expander. -/
def IsRobustParamInExpander (D : Digraph V) (μ ν τ : ℝ) : Prop :=
  D.reverse.IsRobustParamOutExpander μ ν τ

lemma isRobustParamInExpander_def (D : Digraph V) (μ ν τ : ℝ) :
    D.IsRobustParamInExpander μ ν τ = D.reverse.IsRobustParamOutExpander μ ν τ := by rfl

@[simp, grind =] theorem isRobustParamInExpander_iff {D : Digraph V} {μ ν τ : ℝ} :
    D.IsRobustParamInExpander μ ν τ ↔
      ∀ S : Finset V, τ * (Fintype.card V : ℝ) ≤ (#S : ℝ) →
        (#S : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
        (#S : ℝ) + μ * (Fintype.card V : ℝ) ≤ (#(D.robustInNeighborhood ν S) : ℝ) := by rfl

/-- A finite directed graph `D` on `V` is a **robust `(μ, ν, τ)`-expander** if it is both a robust
`(μ, ν, τ)`-out-expander and a robust `(μ, ν, τ)`-in-expander. -/
def IsRobustExpander (D : Digraph V) (μ ν τ : ℝ) : Prop :=
  D.IsRobustParamOutExpander μ ν τ ∧ D.IsRobustParamInExpander μ ν τ

lemma isRobustExpander_def (D : Digraph V) (μ ν τ : ℝ) :
    D.IsRobustExpander μ ν τ =
      (D.IsRobustParamOutExpander μ ν τ ∧ D.IsRobustParamInExpander μ ν τ) := by rfl

@[simp, grind =] theorem isRobustExpander_iff {D : Digraph V} {μ ν τ : ℝ} :
    D.IsRobustExpander μ ν τ ↔
      D.IsRobustParamOutExpander μ ν τ ∧ D.IsRobustParamInExpander μ ν τ := by rfl

theorem isRobustOutExpander_iff_isRobustParamOutExpander {D : Digraph V} {ν τ : ℝ} :
    D.IsRobustOutExpander ν τ ↔ D.IsRobustParamOutExpander ν ν τ := by
  rw [isRobustOutExpander_iff, isRobustParamOutExpander_iff]

theorem isRobustInExpander_iff_isRobustParamInExpander {D : Digraph V} {ν τ : ℝ} :
    D.IsRobustInExpander ν τ ↔ D.IsRobustParamInExpander ν ν τ := by
  rw [isRobustInExpander_iff, isRobustParamInExpander_iff]

theorem isRobustParamInExpander_reverse_iff {D : Digraph V} {μ ν τ : ℝ} :
    D.reverse.IsRobustParamInExpander μ ν τ ↔ D.IsRobustParamOutExpander μ ν τ := by
  rw [isRobustParamInExpander_def, reverse_reverse]

theorem isRobustParamOutExpander_reverse_iff {D : Digraph V} {μ ν τ : ℝ} :
    D.reverse.IsRobustParamOutExpander μ ν τ ↔ D.IsRobustParamInExpander μ ν τ := by rfl

theorem isRobustExpander_reverse_iff {D : Digraph V} {μ ν τ : ℝ} :
    D.reverse.IsRobustExpander μ ν τ ↔ D.IsRobustExpander μ ν τ := by
  rw [isRobustExpander_iff, isRobustExpander_iff, isRobustParamOutExpander_reverse_iff,
    isRobustParamInExpander_reverse_iff, and_comm]

/-- Three-parameter robust out-expansion is monotone in `D` and `τ`, and antitone in `μ` and `ν`. -/
theorem IsRobustParamOutExpander.mono {D₁ D₂ : Digraph V} {μ₁ μ₂ ν₁ ν₂ τ₁ τ₂ : ℝ}
    (h : D₁.IsRobustParamOutExpander μ₁ ν₁ τ₁) (hD : D₁ ≤ D₂) (hμ : μ₂ ≤ μ₁)
    (hν : ν₂ ≤ ν₁) (hτ : τ₁ ≤ τ₂) :
    D₂.IsRobustParamOutExpander μ₂ ν₂ τ₂ := by
  intro S hlow hhigh
  have hn_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hexp := h S ((mul_le_mul_of_nonneg_right hτ hn_nn).trans hlow)
    (hhigh.trans (mul_le_mul_of_nonneg_right (by linarith) hn_nn))
  have hcard_le : (#(D₁.robustOutNeighborhood ν₁ S) : ℝ) ≤
      (#(D₂.robustOutNeighborhood ν₂ S) : ℝ) :=
    Nat.cast_le.mpr (card_le_card (robustOutNeighborhood_mono hD hν Subset.rfl))
  have hμ_le : μ₂ * (Fintype.card V : ℝ) ≤ μ₁ * (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_right hμ hn_nn
  linarith

/-- Three-parameter robust in-expansion is monotone in `D` and `τ`, and antitone in `μ` and `ν`. -/
theorem IsRobustParamInExpander.mono {D₁ D₂ : Digraph V} {μ₁ μ₂ ν₁ ν₂ τ₁ τ₂ : ℝ}
    (h : D₁.IsRobustParamInExpander μ₁ ν₁ τ₁) (hD : D₁ ≤ D₂) (hμ : μ₂ ≤ μ₁)
    (hν : ν₂ ≤ ν₁) (hτ : τ₁ ≤ τ₂) :
    D₂.IsRobustParamInExpander μ₂ ν₂ τ₂ :=
  IsRobustParamOutExpander.mono h (reverse_mono hD) hμ hν hτ

/-- Two-sided robust `(μ, ν, τ)`-expansion is monotone in `D` and `τ`, and antitone in `μ` and `ν`.
-/
theorem IsRobustExpander.mono {D₁ D₂ : Digraph V} {μ₁ μ₂ ν₁ ν₂ τ₁ τ₂ : ℝ}
    (h : D₁.IsRobustExpander μ₁ ν₁ τ₁) (hD : D₁ ≤ D₂) (hμ : μ₂ ≤ μ₁)
    (hν : ν₂ ≤ ν₁) (hτ : τ₁ ≤ τ₂) :
    D₂.IsRobustExpander μ₂ ν₂ τ₂ :=
  ⟨h.1.mono hD hμ hν hτ, h.2.mono hD hμ hν hτ⟩

private lemma isRobustParamOutExpander_of_iso {W : Type*} [Fintype W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {μ ν τ : ℝ}
    (hD : D.IsRobustParamOutExpander μ ν τ) : E.IsRobustParamOutExpander μ ν τ := by
  intro S hlow hhigh
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  let S' : Finset V := S.map φ.symm.toEquiv.toEmbedding
  have hS'_card : #S' = #S := card_map _
  have hexp := hD S' (by rw [hS'_card, hcard]; exact hlow) (by rw [hS'_card, hcard]; exact hhigh)
  have hnc_eq : ∀ v : V,
      (D.inNeighborSet v ∩ (S' : Set V)).ncard = (E.inNeighborSet (φ v) ∩ (S : Set W)).ncard := by
    intro v; rw [← Set.ncard_image_of_injective _ φ.injective]; congr 1; ext y
    simp only [Set.mem_image, Set.mem_inter_iff, mem_inNeighborSet_iff, mem_coe, S', mem_map]
    refine ⟨?_, fun ⟨hy, hyS⟩ ↦
      ⟨φ.symm y, ⟨φ.map_rel_iff.mp (by simpa using hy), ⟨y, hyS, rfl⟩⟩, φ.apply_symm_apply y⟩⟩
    rintro ⟨u, ⟨huv, ⟨b, hbS, hbu⟩⟩, rfl⟩
    have heu : φ u = b := by have h1 : φ.symm b = u := hbu; rw [← h1, φ.apply_symm_apply]
    exact ⟨φ.map_rel_iff.mpr huv, heu ▸ hbS⟩
  have hRN : (D.robustOutNeighborhood ν S').map φ.toEquiv.toEmbedding =
      E.robustOutNeighborhood ν S := by
    ext w; simp only [mem_map, mem_robustOutNeighborhood_iff, Equiv.coe_toEmbedding]
    refine ⟨?_, fun hw ↦ ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩⟩
    · rintro ⟨v, hv, rfl⟩
      change ν * (Fintype.card W : ℝ) ≤ ((E.inNeighborSet (φ v) ∩ (S : Set W)).ncard : ℝ)
      rw [← hcard, ← hnc_eq v]; exact hv
    · rw [hcard, hnc_eq (φ.symm w), φ.apply_symm_apply w]; exact hw
  rwa [show #(D.robustOutNeighborhood ν S') = #(E.robustOutNeighborhood ν S) by
    rw [← hRN, card_map], hS'_card, hcard] at hexp

private def isoReverse {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.reverse.Iso E.reverse where
  toEquiv := φ.toEquiv
  map_rel_iff' := φ.map_rel_iff'

/-- Digraph isomorphisms preserve and reflect three-parameter robust out-expansion. -/
theorem Iso.isRobustParamOutExpander_iff {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {μ ν τ : ℝ} :
    D.IsRobustParamOutExpander μ ν τ ↔ E.IsRobustParamOutExpander μ ν τ :=
  ⟨isRobustParamOutExpander_of_iso φ, isRobustParamOutExpander_of_iso φ.symm⟩

/-- Digraph isomorphisms preserve and reflect three-parameter robust in-expansion. -/
theorem Iso.isRobustParamInExpander_iff {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {μ ν τ : ℝ} :
    D.IsRobustParamInExpander μ ν τ ↔ E.IsRobustParamInExpander μ ν τ :=
  (isoReverse φ).isRobustParamOutExpander_iff

/-- Digraph isomorphisms preserve and reflect robust `(ν, τ)`-in-expansion. -/
theorem Iso.isRobustInExpander_iff {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {ν τ : ℝ} : D.IsRobustInExpander ν τ ↔ E.IsRobustInExpander ν τ :=
  (isoReverse φ).isRobustOutExpander_iff

/-- Digraph isomorphisms preserve and reflect two-sided robust `(μ, ν, τ)`-expansion. -/
theorem Iso.isRobustExpander_iff {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {μ ν τ : ℝ} : D.IsRobustExpander μ ν τ ↔ E.IsRobustExpander μ ν τ :=
  and_congr φ.isRobustParamOutExpander_iff φ.isRobustParamInExpander_iff

/-- **Large-set robust out-neighborhood lower bound**: in a robust `(μ, ν, τ)`-out-expander with
`0 < μ`, `0 ≤ τ`, and `2 * τ * |V| + 1 ≤ |V|`, every subset `S` of size at least `(1 - τ) * |V|`
has robust `ν`-out-neighborhood of size at least `(1 - τ) * |V|`. -/
theorem IsRobustParamOutExpander.le_card_robustOutNeighborhood_of_large {D : Digraph V}
    {μ ν τ : ℝ} (hD : D.IsRobustParamOutExpander μ ν τ) (hμ : 0 < μ) (hτ : 0 ≤ τ)
    (hn : 2 * τ * (Fintype.card V : ℝ) + 1 ≤ (Fintype.card V : ℝ))
    {S : Finset V} (hS : (1 - τ) * (Fintype.card V : ℝ) ≤ (#S : ℝ)) :
    (1 - τ) * (Fintype.card V : ℝ) ≤ (#(D.robustOutNeighborhood ν S) : ℝ) := by
  have hτn_nn : 0 ≤ τ * (Fintype.card V : ℝ) := mul_nonneg hτ (Nat.cast_nonneg _)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
  let k : ℕ := Nat.floor ((1 - τ) * (Fintype.card V : ℝ))
  have hk_le : (k : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) := Nat.floor_le (by linarith)
  have hk_lt : (1 - τ) * (Fintype.card V : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  obtain ⟨S', hS'S, hS'card⟩ := exists_subset_card_eq (Nat.cast_le.mp (hk_le.trans hS))
  have hexp := hD S' (by rw [hS'card]; linarith) (by rw [hS'card]; exact hk_le)
  have hμn_pos : 0 < μ * (Fintype.card V : ℝ) := mul_pos hμ hn_pos
  have hk_lt_r : (k : ℝ) < (#(D.robustOutNeighborhood ν S') : ℝ) := by
    rw [hS'card] at hexp; linarith
  have hk_lt_RN : k < #(D.robustOutNeighborhood ν S') := Nat.cast_lt.mp hk_lt_r
  have hmono : #(D.robustOutNeighborhood ν S') ≤ #(D.robustOutNeighborhood ν S) :=
    card_le_card (robustOutNeighborhood_mono le_rfl le_rfl hS'S)
  have hsucc : (k : ℝ) + 1 ≤ (#(D.robustOutNeighborhood ν S) : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hk_lt_RN).trans hmono
  linarith

/-- **Large-set robust in-neighborhood lower bound**: in a robust `(μ, ν, τ)`-in-expander with
`0 < μ`, `0 ≤ τ`, and `2 * τ * |V| + 1 ≤ |V|`, every subset `S` of size at least `(1 - τ) * |V|`
has robust `ν`-in-neighborhood of size at least `(1 - τ) * |V|`. -/
theorem IsRobustParamInExpander.le_card_robustInNeighborhood_of_large {D : Digraph V}
    {μ ν τ : ℝ} (hD : D.IsRobustParamInExpander μ ν τ) (hμ : 0 < μ) (hτ : 0 ≤ τ)
    (hn : 2 * τ * (Fintype.card V : ℝ) + 1 ≤ (Fintype.card V : ℝ))
    {S : Finset V} (hS : (1 - τ) * (Fintype.card V : ℝ) ≤ (#S : ℝ)) :
    (1 - τ) * (Fintype.card V : ℝ) ≤ (#(D.robustInNeighborhood ν S) : ℝ) :=
  IsRobustParamOutExpander.le_card_robustOutNeighborhood_of_large hD hμ hτ hn hS

end ThreeParamExpanders

/-! ### Section 3: Vertex-Deletion Resilience -/

section VertexDeletion

variable {V : Type*} [Fintype V]

private lemma card_compl_add_card (W : Finset V) [Fintype ↑((W : Set V)ᶜ)] :
    Fintype.card ↑((W : Set V)ᶜ) + #W = Fintype.card V := by
  classical
  have hcard : Fintype.card ↑((W : Set V)ᶜ) = #(univ \ W) := by
    rw [← card_univ]
    refine Finset.card_bij (fun x _ ↦ x.val) (fun x _ ↦ mem_sdiff.mpr ⟨mem_univ x.val, x.property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ⟨⟨v, (mem_sdiff.mp hv).2⟩, mem_univ _, rfl⟩)
  rw [hcard, card_sdiff_of_subset (subset_univ W), card_univ]
  exact Nat.sub_add_cancel (card_le_univ W)

/-- Deleting a vertex subset `W` decreases the outdegree of any surviving vertex by at most `#W`.
-/
theorem outDegree_le_outDegree_induce_compl_add (D : Digraph V) (W : Finset V)
    [Fintype ↑((W : Set V)ᶜ)] (v : ↑((W : Set V)ᶜ)) :
    D.outDegree v.val ≤ (D.induce (W : Set V)ᶜ).outDegree v + #W := by
  classical
  rw [outDegree_def, outDegree_def]
  have hind : ((D.induce (W : Set V)ᶜ).outNeighborSet v).ncard =
      (D.outNeighborSet v.val ∩ (W : Set V)ᶜ).ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]; congr 1; ext u
    simp only [Set.mem_image, mem_outNeighborSet_iff, induce_adj, Set.mem_inter_iff,
      Set.mem_compl_iff, mem_coe]
    exact ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ ⟨hx, x.property⟩, fun ⟨hu, huW⟩ ↦ ⟨⟨u, huW⟩, hu, rfl⟩⟩
  have hsplit : D.outNeighborSet v.val =
      (D.outNeighborSet v.val ∩ (W : Set V)ᶜ) ∪ (D.outNeighborSet v.val ∩ (W : Set V)) := by
    ext u; by_cases hu : u ∈ W <;> simp [hu]
  have hsubW : (D.outNeighborSet v.val ∩ (W : Set V)).ncard ≤ #W :=
    (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans_eq (Set.ncard_coe_finset W)
  calc (D.outNeighborSet v.val).ncard
      = ((D.outNeighborSet v.val ∩ (W : Set V)ᶜ) ∪
          (D.outNeighborSet v.val ∩ (W : Set V))).ncard := by rw [← hsplit]
    _ ≤ (D.outNeighborSet v.val ∩ (W : Set V)ᶜ).ncard +
          (D.outNeighborSet v.val ∩ (W : Set V)).ncard := Set.ncard_union_le _ _
    _ ≤ ((D.induce (W : Set V)ᶜ).outNeighborSet v).ncard + #W := by
          rw [hind]; exact Nat.add_le_add_left hsubW _

/-- Deleting a vertex subset `W` decreases the indegree of any surviving vertex by at most `#W`. -/
theorem inDegree_le_inDegree_induce_compl_add (D : Digraph V) (W : Finset V)
    [Fintype ↑((W : Set V)ᶜ)] (v : ↑((W : Set V)ᶜ)) :
    D.inDegree v.val ≤ (D.induce (W : Set V)ᶜ).inDegree v + #W := by
  simpa [← reverse_induce, outDegree_reverse] using
    outDegree_le_outDegree_induce_compl_add D.reverse W v

/-- Vertex-deletion outdegree lower bound: if `d^+_D(v) ≥ γ * |V|` and `|W| ≤ ε * |V|`, then
`d^+_{D - W}(v) ≥ (γ - ε) * |V|`. -/
theorem sub_mul_card_le_outDegree_induce_compl {D : Digraph V} {W : Finset V}
    [Fintype ↑((W : Set V)ᶜ)] {γ ε : ℝ} {v : ↑((W : Set V)ᶜ)}
    (hdeg : γ * (Fintype.card V : ℝ) ≤ (D.outDegree v.val : ℝ))
    (hW : (#W : ℝ) ≤ ε * (Fintype.card V : ℝ)) :
    (γ - ε) * (Fintype.card V : ℝ) ≤ ((D.induce (W : Set V)ᶜ).outDegree v : ℝ) := by
  have hle : (D.outDegree v.val : ℝ) ≤ ((D.induce (W : Set V)ᶜ).outDegree v : ℝ) + (#W : ℝ) := by
    exact_mod_cast outDegree_le_outDegree_induce_compl_add D W v
  linarith

/-- Vertex-deletion indegree lower bound: if `d^-_D(v) ≥ γ * |V|` and `|W| ≤ ε * |V|`, then
`d^-_{D - W}(v) ≥ (γ - ε) * |V|`. -/
theorem sub_mul_card_le_inDegree_induce_compl {D : Digraph V} {W : Finset V}
    [Fintype ↑((W : Set V)ᶜ)] {γ ε : ℝ} {v : ↑((W : Set V)ᶜ)}
    (hdeg : γ * (Fintype.card V : ℝ) ≤ (D.inDegree v.val : ℝ))
    (hW : (#W : ℝ) ≤ ε * (Fintype.card V : ℝ)) :
    (γ - ε) * (Fintype.card V : ℝ) ≤ ((D.induce (W : Set V)ᶜ).inDegree v : ℝ) := by
  have hle : (D.inDegree v.val : ℝ) ≤ ((D.induce (W : Set V)ᶜ).inDegree v : ℝ) + (#W : ℝ) := by
    exact_mod_cast inDegree_le_inDegree_induce_compl_add D W v
  linarith

/-- Vertex-deletion minimum semidegree lower bound in terms of `|V|`: if `δ^0(D) ≥ γ * |V|` and
`|W| ≤ ε * |V|` with `V \ W` nonempty, then `δ^0(D - W) ≥ (γ - ε) * |V|`. -/
theorem sub_mul_card_le_minSemidegree_induce_compl {D : Digraph V} {W : Finset V}
    [Fintype ↑((W : Set V)ᶜ)] {γ ε : ℝ} (hW_ne : ((W : Set V)ᶜ).Nonempty)
    (hdeg : γ * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hW : (#W : ℝ) ≤ ε * (Fintype.card V : ℝ)) :
    (γ - ε) * (Fintype.card V : ℝ) ≤ ((D.induce (W : Set V)ᶜ).minSemidegree : ℝ) := by
  have : Nonempty ↑((W : Set V)ᶜ) := hW_ne.to_subtype
  rw [real_le_minSemidegree_iff]; intro v
  exact ⟨sub_mul_card_le_outDegree_induce_compl
      (hdeg.trans (Nat.cast_le.mpr (D.minSemidegree_le_outDegree v.val))) hW,
    sub_mul_card_le_inDegree_induce_compl
      (hdeg.trans (Nat.cast_le.mpr (D.minSemidegree_le_inDegree v.val))) hW⟩

/-- Vertex-deletion minimum semidegree lower bound in terms of `|V \ W|`: if `δ^0(D) ≥ γ * |V|`,
`|W| ≤ ε * |V|`, and `ε ≤ γ` with `V \ W` nonempty, then `δ^0(D - W) ≥ (γ - ε) * |V \ W|`. -/
theorem sub_mul_card_compl_le_minSemidegree_induce_compl {D : Digraph V} {W : Finset V}
    [Fintype ↑((W : Set V)ᶜ)] {γ ε : ℝ} (hW_ne : ((W : Set V)ᶜ).Nonempty)
    (hdeg : γ * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hW : (#W : ℝ) ≤ ε * (Fintype.card V : ℝ)) (hεγ : ε ≤ γ) :
    (γ - ε) * (Fintype.card ↑((W : Set V)ᶜ) : ℝ) ≤
      ((D.induce (W : Set V)ᶜ).minSemidegree : ℝ) := by
  have hcard_le : (Fintype.card ↑((W : Set V)ᶜ) : ℝ) ≤ (Fintype.card V : ℝ) := by
    have hsum := card_compl_add_card W
    exact_mod_cast (show Fintype.card ↑((W : Set V)ᶜ) ≤ Fintype.card V by omega)
  exact (mul_le_mul_of_nonneg_left hcard_le (by linarith)).trans
    (sub_mul_card_le_minSemidegree_induce_compl hW_ne hdeg hW)

/-- **Vertex-deletion resilience for robust out-expanders**: if `D` is a robust
`(μ, ν, τ)`-out-expander and `W` is a vertex subset of size at most `ε * |V|` with
`0 ≤ ε < 1`, `ε ≤ μ`, `0 ≤ ν`, and `0 ≤ τ`, then `D.induce (W : Set V)ᶜ` is a robust
`(μ - ε, ν - ε, τ / (1 - ε))`-out-expander. -/
theorem IsRobustParamOutExpander.induce_compl {D : Digraph V} {W : Finset V}
    [Fintype ↑((W : Set V)ᶜ)] {μ ν τ ε : ℝ}
    (hD : D.IsRobustParamOutExpander μ ν τ) (hW : (#W : ℝ) ≤ ε * (Fintype.card V : ℝ))
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hεμ : ε ≤ μ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) :
    (D.induce (W : Set V)ᶜ).IsRobustParamOutExpander (μ - ε) (ν - ε) (τ / (1 - ε)) := by
  classical
  have h1ε : 0 < 1 - ε := by linarith
  have hn'_nn : (0 : ℝ) ≤ (Fintype.card ↑((W : Set V)ᶜ) : ℝ) := Nat.cast_nonneg _
  have hsum : (Fintype.card ↑((W : Set V)ᶜ) : ℝ) + (#W : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast card_compl_add_card W
  have hn'_le : (Fintype.card ↑((W : Set V)ᶜ) : ℝ) ≤ (Fintype.card V : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) #W]
  have hn'_ge : (1 - ε) * (Fintype.card V : ℝ) ≤ (Fintype.card ↑((W : Set V)ᶜ) : ℝ) := by linarith
  intro S' hlow hhigh
  let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hScard : #S = #S' := card_map _
  have hτn_le : τ * (Fintype.card V : ℝ) ≤ (τ / (1 - ε)) * (Fintype.card ↑((W : Set V)ᶜ) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hn'_ge (div_nonneg hτ h1ε.le)
    rwa [← mul_assoc, div_mul_cancel₀ _ h1ε.ne'] at hmul
  have hS_low : τ * (Fintype.card V : ℝ) ≤ (#S : ℝ) := by rw [hScard]; exact hτn_le.trans hlow
  have hS_high : (#S : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) := by
    rw [hScard]
    calc (#S' : ℝ) ≤ (1 - τ / (1 - ε)) * (Fintype.card ↑((W : Set V)ᶜ) : ℝ) := hhigh
      _ = (Fintype.card ↑((W : Set V)ᶜ) : ℝ) -
            (τ / (1 - ε)) * (Fintype.card ↑((W : Set V)ᶜ) : ℝ) := by ring
      _ ≤ (Fintype.card V : ℝ) - τ * (Fintype.card V : ℝ) := by linarith
      _ = (1 - τ) * (Fintype.card V : ℝ) := by ring
  have hexp := hD S hS_low hS_high
  let R : Finset V := D.robustOutNeighborhood ν S
  let R' : Finset ↑((W : Set V)ᶜ) := (D.induce (W : Set V)ᶜ).robustOutNeighborhood (ν - ε) S'
  have hnc_eq : ∀ v : ↑((W : Set V)ᶜ),
      ((D.induce (W : Set V)ᶜ).inNeighborSet v ∩ (S' : Set _)).ncard =
        (D.inNeighborSet v.val ∩ (S : Set V)).ncard := by
    intro v
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]; congr 1; ext u
    simp only [Set.mem_image, Set.mem_inter_iff, mem_inNeighborSet_iff, induce_adj, mem_coe,
      S, mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨x, ⟨hx1, hx2⟩, hxu⟩ ↦ hxu ▸ ⟨hx1, ⟨x, hx2, rfl⟩⟩,
      fun ⟨hu1, ⟨x, hx2, hxu⟩⟩ ↦ ⟨x, ⟨hxu ▸ hu1, hx2⟩, hxu⟩⟩
  have hRW_sub : R \ W ⊆ R'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro v hv
    have hvR : v ∈ R := (mem_sdiff.mp hv).1
    have hvW : v ∈ (W : Set V)ᶜ := (mem_sdiff.mp hv).2
    refine mem_map.mpr ⟨⟨v, hvW⟩, ?_, rfl⟩
    rw [mem_robustOutNeighborhood_iff, hnc_eq ⟨v, hvW⟩]
    have hνn : ν * (Fintype.card V : ℝ) ≤ ((D.inNeighborSet v ∩ (S : Set V)).ncard : ℝ) :=
      mem_robustOutNeighborhood_iff.mp hvR
    have h1 : (ν - ε) * (Fintype.card ↑((W : Set V)ᶜ) : ℝ) ≤
        ν * (Fintype.card ↑((W : Set V)ᶜ) : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hn'_nn
    have h2 : ν * (Fintype.card ↑((W : Set V)ᶜ) : ℝ) ≤ ν * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_left hn'_le hν
    exact (h1.trans h2).trans hνn
  have hRW_le : #(R \ W) ≤ #R' := (card_le_card hRW_sub).trans_eq (card_map _)
  have hR_sub : (#R : ℝ) - (#W : ℝ) ≤ (#R' : ℝ) := by
    have hsdiff : #R ≤ #(R \ W) + #W := by
      have h1 := card_sdiff_add_card_inter R W
      have h2 : #(R ∩ W) ≤ #W := card_le_card inter_subset_right
      omega
    have hr : (#R : ℝ) ≤ (#R' : ℝ) + (#W : ℝ) := by
      exact_mod_cast hsdiff.trans (Nat.add_le_add_right hRW_le #W)
    linarith
  have hμε : (μ - ε) * (Fintype.card ↑((W : Set V)ᶜ) : ℝ) ≤ (μ - ε) * (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_left hn'_le (by linarith)
  change (#S' : ℝ) + (μ - ε) * (Fintype.card ↑((W : Set V)ᶜ) : ℝ) ≤ (#R' : ℝ)
  rw [hScard] at hexp; linarith

/-- **Vertex-deletion resilience for robust in-expanders**: if `D` is a robust
`(μ, ν, τ)`-in-expander and `W` is a vertex subset of size at most `ε * |V|` with
`0 ≤ ε < 1`, `ε ≤ μ`, `0 ≤ ν`, and `0 ≤ τ`, then `D.induce (W : Set V)ᶜ` is a robust
`(μ - ε, ν - ε, τ / (1 - ε))`-in-expander. -/
theorem IsRobustParamInExpander.induce_compl {D : Digraph V} {W : Finset V}
    [Fintype ↑((W : Set V)ᶜ)] {μ ν τ ε : ℝ}
    (hD : D.IsRobustParamInExpander μ ν τ) (hW : (#W : ℝ) ≤ ε * (Fintype.card V : ℝ))
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hεμ : ε ≤ μ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) :
    (D.induce (W : Set V)ᶜ).IsRobustParamInExpander (μ - ε) (ν - ε) (τ / (1 - ε)) := by
  rw [isRobustParamInExpander_def, reverse_induce]
  exact IsRobustParamOutExpander.induce_compl hD hW hε0 hε1 hεμ hν hτ

/-- **Vertex-deletion resilience for robust expanders**: if `D` is a robust `(μ, ν, τ)`-expander
and `W` is a vertex subset of size at most `ε * |V|` with `0 ≤ ε < 1`, `ε ≤ μ`, `0 ≤ ν`, and
`0 ≤ τ`, then `D.induce (W : Set V)ᶜ` is a robust `(μ - ε, ν - ε, τ / (1 - ε))`-expander. -/
theorem IsRobustExpander.induce_compl {D : Digraph V} {W : Finset V}
    [Fintype ↑((W : Set V)ᶜ)] {μ ν τ ε : ℝ}
    (hD : D.IsRobustExpander μ ν τ) (hW : (#W : ℝ) ≤ ε * (Fintype.card V : ℝ))
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hεμ : ε ≤ μ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) :
    (D.induce (W : Set V)ᶜ).IsRobustExpander (μ - ε) (ν - ε) (τ / (1 - ε)) :=
  ⟨hD.1.induce_compl hW hε0 hε1 hεμ hν hτ, hD.2.induce_compl hW hε0 hε1 hεμ hν hτ⟩

end VertexDeletion

/-! ### Section 4: DeBiasio's Out-to-In Robust Expansion Transfer -/

section DeBiasioTransfer

variable {V : Type*} [Fintype V]

private lemma card_robustInNeighborhood_gt_half_mul {D : Digraph V} {ν τ γ : ℝ} {S : Finset V}
    (hdeg : ∀ v : V, γ * (Fintype.card V : ℝ) ≤ (D.inDegree v : ℝ))
    (hn_pos : (0 : ℝ) < (Fintype.card V : ℝ)) (hγ_pos : 0 < γ) (hτ_pos : 0 < τ)
    (hντγ : ν ^ 2 / 2 < τ * γ) (hS_low : 2 * τ * (Fintype.card V : ℝ) ≤ (#S : ℝ)) :
    (γ / 2) * (Fintype.card V : ℝ) < (#(D.robustInNeighborhood (ν ^ 2 / 2) S) : ℝ) := by
  classical
  let R : Finset V := D.robustInNeighborhood (ν ^ 2 / 2) S
  let T : Finset V := univ \ R
  have hT_le_n : (#T : ℝ) ≤ (Fintype.card V : ℝ) :=
    Nat.cast_le.mpr ((card_le_univ T).trans_eq card_univ)
  have he_lb : (#S : ℝ) * (γ * (Fintype.card V : ℝ)) ≤ (D.arcCountBetween univ S : ℝ) := by
    rw [arcCountBetween_univ_left, Nat.cast_sum]
    calc (#S : ℝ) * (γ * (Fintype.card V : ℝ)) = ∑ _v ∈ S, (γ * (Fintype.card V : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ S, (D.inDegree v : ℝ) := sum_le_sum fun v _ ↦ hdeg v
  have he_ub : (D.arcCountBetween univ S : ℝ) ≤
      (#R : ℝ) * (#S : ℝ) + (ν ^ 2 / 2) * (Fintype.card V : ℝ) ^ 2 := by
    rw [arcCountBetween_eq_sum_outNeighbor, Nat.cast_sum,
      ← union_sdiff_of_subset (subset_univ R), sum_union disjoint_sdiff]
    have hsumR : ∑ u ∈ R, ((D.outNeighborSet u ∩ (S : Set V)).ncard : ℝ) ≤ (#R : ℝ) * (#S : ℝ) := by
      calc ∑ u ∈ R, ((D.outNeighborSet u ∩ (S : Set V)).ncard : ℝ)
          ≤ ∑ _u ∈ R, (#S : ℝ) := sum_le_sum fun u _ ↦ by
              exact_mod_cast (Set.ncard_le_ncard Set.inter_subset_right
                (Set.toFinite _)).trans_eq (Set.ncard_coe_finset S)
        _ = (#R : ℝ) * (#S : ℝ) := by rw [sum_const, nsmul_eq_mul]
    have hsumT : ∑ u ∈ T, ((D.outNeighborSet u ∩ (S : Set V)).ncard : ℝ) ≤
        (ν ^ 2 / 2) * (Fintype.card V : ℝ) ^ 2 := by
      have h1 : ∑ u ∈ T, ((D.outNeighborSet u ∩ (S : Set V)).ncard : ℝ) ≤
          (#T : ℝ) * ((ν ^ 2 / 2) * (Fintype.card V : ℝ)) := by
        calc ∑ u ∈ T, ((D.outNeighborSet u ∩ (S : Set V)).ncard : ℝ)
            ≤ ∑ _u ∈ T, ((ν ^ 2 / 2) * (Fintype.card V : ℝ)) := sum_le_sum fun u hu ↦ by
                have huR : u ∉ R := (mem_sdiff.mp hu).2
                rw [mem_robustInNeighborhood_iff, not_le] at huR; exact huR.le
          _ = (#T : ℝ) * ((ν ^ 2 / 2) * (Fintype.card V : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      have h2 : (#T : ℝ) * ((ν ^ 2 / 2) * (Fintype.card V : ℝ)) ≤
          (Fintype.card V : ℝ) * ((ν ^ 2 / 2) * (Fintype.card V : ℝ)) :=
        mul_le_mul_of_nonneg_right hT_le_n (by positivity)
      linarith [show (Fintype.card V : ℝ) * ((ν ^ 2 / 2) * (Fintype.card V : ℝ)) =
        (ν ^ 2 / 2) * (Fintype.card V : ℝ) ^ 2 by ring]
    linarith
  have hS_pos : 0 < (#S : ℝ) := lt_of_lt_of_le (by positivity) hS_low
  have h1 : (ν ^ 2 / 2) * (Fintype.card V : ℝ) ^ 2 < (τ * γ) * (Fintype.card V : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_right hντγ (by positivity)
  have h2 : (2 * τ * (Fintype.card V : ℝ)) * (γ / 2 * (Fintype.card V : ℝ)) ≤
      (#S : ℝ) * (γ / 2 * (Fintype.card V : ℝ)) := mul_le_mul_of_nonneg_right hS_low (by positivity)
  have hhalf : (ν ^ 2 / 2) * (Fintype.card V : ℝ) ^ 2 <
      (#S : ℝ) * (γ / 2 * (Fintype.card V : ℝ)) := by linarith
  nlinarith

/-- **DeBiasio's robust out-to-in expansion transfer** (vertex-degree form): if `D` is a robust
`(ν, τ)`-out-expander on `V` whose every vertex has outdegree and indegree at least `γ * |V|`,
with `0 ≤ τ`, `2 * τ < γ`, `ν ^ 2 / 2 < τ * γ`, `0 ≤ ν`, and `ν < 1 / 2`, then `D` is a robust
`(ν ^ 2 / 2, 2 * τ)`-in-expander. -/
theorem IsRobustOutExpander.isRobustInExpander_of_minDegree {D : Digraph V} {ν τ γ : ℝ}
    (hD : D.IsRobustOutExpander ν τ)
    (hdeg : ∀ v : V, γ * (Fintype.card V : ℝ) ≤ (D.outDegree v : ℝ) ∧
      γ * (Fintype.card V : ℝ) ≤ (D.inDegree v : ℝ))
    (hτ : 0 ≤ τ) (hτγ : 2 * τ < γ) (hντγ : ν ^ 2 / 2 < τ * γ) (hν0 : 0 ≤ ν) (hν : ν < 1 / 2) :
    D.IsRobustInExpander (ν ^ 2 / 2) (2 * τ) := by
  classical
  rw [isRobustInExpander_iff]
  intro S hS_low hS_high
  by_contra hlt; push Not at hlt
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    by_contra hn0
    have hneq : Fintype.card V = 0 :=
      Nat.cast_eq_zero.mp (le_antisymm (not_lt.mp hn0) (Nat.cast_nonneg _))
    have hS0 : #S = 0 := Nat.eq_zero_of_le_zero ((card_le_univ S).trans_eq (by simp [hneq]))
    have hR0 : #(D.robustInNeighborhood (ν ^ 2 / 2) S) = 0 :=
      Nat.eq_zero_of_le_zero ((card_le_univ _).trans_eq (by simp [hneq]))
    simp only [hneq, hS0, hR0, Nat.cast_zero, mul_zero, add_zero] at hlt
    exact lt_irrefl _ hlt
  have hγ_pos : 0 < γ := by linarith
  have hτ_pos : 0 < τ := pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) hντγ) hγ_pos.le
  have hγ_le_one : γ ≤ 1 := by
    have : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hn_pos)
    let v₀ : V := Classical.arbitrary V
    have hout_le : D.outDegree v₀ ≤ Fintype.card V := by
      rw [outDegree_eq_card_filter]; exact (card_filter_le _ _).trans_eq card_univ
    have h1 : γ * (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) :=
      (hdeg v₀).1.trans (Nat.cast_le.mpr hout_le)
    nlinarith
  let R : Finset V := D.robustInNeighborhood (ν ^ 2 / 2) S
  let T : Finset V := univ \ R
  have hT_card : (#T : ℝ) = (Fintype.card V : ℝ) - (#R : ℝ) := by
    have h1 : #T + #R = Fintype.card V := by
      rw [card_sdiff_of_subset (subset_univ R), card_univ]
      exact Nat.sub_add_cancel (card_le_univ R)
    have h2 : (#T : ℝ) + (#R : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast h1
    linarith
  have hT_le_n : (#T : ℝ) ≤ (Fintype.card V : ℝ) :=
    Nat.cast_le.mpr ((card_le_univ T).trans_eq card_univ)
  have hR_lb : (γ / 2) * (Fintype.card V : ℝ) < (#R : ℝ) :=
    card_robustInNeighborhood_gt_half_mul (fun v ↦ (hdeg v).2) hn_pos hγ_pos hτ_pos hντγ hS_low
  have hνsq_lt_τ : ν ^ 2 / 2 < τ :=
    hντγ.trans_le ((mul_le_mul_of_nonneg_left hγ_le_one hτ).trans_eq (mul_one τ))
  have hT_low : τ * (Fintype.card V : ℝ) ≤ (#T : ℝ) := by nlinarith
  have hT_high : (#T : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) := by nlinarith
  have hT_nonempty : T.Nonempty :=
    card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hT_low))
  let U : Finset V := D.robustOutNeighborhood ν T ∩ S
  have heTS_ub : (D.arcCountBetween T S : ℝ) < (#T : ℝ) * ((ν ^ 2 / 2) * (Fintype.card V : ℝ)) := by
    rw [arcCountBetween_eq_sum_outNeighbor, Nat.cast_sum]
    calc ∑ u ∈ T, ((D.outNeighborSet u ∩ (S : Set V)).ncard : ℝ)
        < ∑ _u ∈ T, ((ν ^ 2 / 2) * (Fintype.card V : ℝ)) :=
            sum_lt_sum_of_nonempty hT_nonempty fun u hu ↦
              not_le.mp (mem_robustInNeighborhood_iff.not.mp (mem_sdiff.mp hu).2)
      _ = (#T : ℝ) * ((ν ^ 2 / 2) * (Fintype.card V : ℝ)) := by rw [sum_const, nsmul_eq_mul]
  have heTS_lb : (#U : ℝ) * (ν * (Fintype.card V : ℝ)) ≤ (D.arcCountBetween T S : ℝ) := by
    rw [arcCountBetween_eq_sum_inNeighbor, Nat.cast_sum]
    calc (#U : ℝ) * (ν * (Fintype.card V : ℝ)) = ∑ _v ∈ U, (ν * (Fintype.card V : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ U, ((D.inNeighborSet v ∩ (T : Set V)).ncard : ℝ) := sum_le_sum fun v hv ↦
            mem_robustOutNeighborhood_iff.mp (mem_inter.mp hv).1
      _ ≤ ∑ v ∈ S, ((D.inNeighborSet v ∩ (T : Set V)).ncard : ℝ) :=
            sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ ↦ Nat.cast_nonneg _
  have hν_pos : 0 < ν := (eq_or_lt_of_le hν0).resolve_left fun h0 ↦ by
    subst h0
    have : (0 : ℝ) ≤ (D.arcCountBetween T S : ℝ) := Nat.cast_nonneg _
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul,
      mul_zero] at heTS_ub
    linarith
  have hU_lt : (#U : ℝ) < (ν / 2) * (Fintype.card V : ℝ) := by
    have h1 : (#U : ℝ) * (ν * (Fintype.card V : ℝ)) <
        ((#T : ℝ) * (ν / 2)) * (ν * (Fintype.card V : ℝ)) := by
      linarith [show (#T : ℝ) * ((ν ^ 2 / 2) * (Fintype.card V : ℝ)) =
        ((#T : ℝ) * (ν / 2)) * (ν * (Fintype.card V : ℝ)) by ring]
    linarith [lt_of_mul_lt_mul_right h1 (by positivity),
      mul_le_mul_of_nonneg_right hT_le_n (show (0 : ℝ) ≤ ν / 2 by positivity)]
  have hRN_card : (#(D.robustOutNeighborhood ν T) : ℝ) =
      (#(D.robustOutNeighborhood ν T \ S) : ℝ) + (#U : ℝ) := by
    exact_mod_cast (card_sdiff_add_card_inter (D.robustOutNeighborhood ν T) S).symm
  have hsdiff_le : (#(D.robustOutNeighborhood ν T \ S) : ℝ) ≤ (Fintype.card V : ℝ) - (#S : ℝ) := by
    have hle := card_le_card (sdiff_subset_sdiff (subset_univ (D.robustOutNeighborhood ν T))
      (Subset.refl S))
    rw [card_sdiff_of_subset (subset_univ S), card_univ] at hle
    have hr : (#(D.robustOutNeighborhood ν T \ S) : ℝ) + (#S : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (show #(D.robustOutNeighborhood ν T \ S) + #S ≤ Fintype.card V by
        have := card_le_univ S; omega)
    linarith
  have hRN_ge := isRobustOutExpander_iff.mp hD T hT_low hT_high
  nlinarith

/-- **DeBiasio's robust out-to-in expansion transfer** (minimum-semidegree form): if `D` is a
robust `(ν, τ)`-out-expander on `V` with `γ * |V| ≤ D.minSemidegree`, `0 ≤ τ`, `2 * τ < γ`,
`ν ^ 2 / 2 < τ * γ`, `0 ≤ ν`, and `ν < 1 / 2`, then `D` is a robust
`(ν ^ 2 / 2, 2 * τ)`-in-expander. -/
theorem IsRobustOutExpander.isRobustInExpander_of_minSemidegree {D : Digraph V} {ν τ γ : ℝ}
    (hD : D.IsRobustOutExpander ν τ) (hdeg : γ * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hτ : 0 ≤ τ) (hτγ : 2 * τ < γ) (hντγ : ν ^ 2 / 2 < τ * γ) (hν0 : 0 ≤ ν) (hν : ν < 1 / 2) :
    D.IsRobustInExpander (ν ^ 2 / 2) (2 * τ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [isRobustInExpander_iff]; intro S _ _
    have hS0 : #S = 0 := Nat.eq_zero_of_le_zero ((card_le_univ S).trans_eq (by simp))
    simp [hS0]
  · exact hD.isRobustInExpander_of_minDegree (real_le_minSemidegree_iff.mp hdeg)
      hτ hτγ hντγ hν0 hν

/-- **Two-sided robust expander corollary of DeBiasio's transfer**: every robust
`(ν, τ)`-out-expander with `γ * |V| ≤ D.minSemidegree` and `0 < ν ≤ τ`, `2 * τ < γ`,
`ν ^ 2 / 2 < τ * γ`, `ν < 1 / 2` is a two-sided robust `(ν ^ 2 / 2, ν ^ 2 / 2, 2 * τ)`-expander.
-/
theorem IsRobustOutExpander.isRobustExpander_of_minSemidegree {D : Digraph V} {ν τ γ : ℝ}
    (hD : D.IsRobustOutExpander ν τ) (hdeg : γ * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hν0 : 0 < ν) (hντ : ν ≤ τ) (hτγ : 2 * τ < γ) (hντγ : ν ^ 2 / 2 < τ * γ) (hν : ν < 1 / 2) :
    D.IsRobustExpander (ν ^ 2 / 2) (ν ^ 2 / 2) (2 * τ) := by
  have hτ0 : 0 ≤ τ := hν0.le.trans hντ
  have hsq_le : ν ^ 2 / 2 ≤ ν := by nlinarith
  exact ⟨(isRobustOutExpander_iff_isRobustParamOutExpander.mp hD).mono le_rfl hsq_le hsq_le
      (by linarith),
    isRobustInExpander_iff_isRobustParamInExpander.mp
      (hD.isRobustInExpander_of_minSemidegree hdeg hτ0 hτγ hντγ hν0.le hν)⟩

end DeBiasioTransfer

/-! ### Section 5: Non-Vacuity and Non-Tautology Witnesses on `Fin 4` -/

section Witnesses

/-- Positive non-vacuity witness on `Fin 4`: `(⊤ : Digraph (Fin 4)).loopless` is a robust
`(1 / 4, 1 / 2)`-in-expander. -/
theorem isRobustInExpander_top_loopless_fin4 :
    (⊤ : Digraph (Fin 4)).loopless.IsRobustInExpander (1 / 4) (1 / 2) := by
  rw [isRobustInExpander_def, reverse_loopless, reverse_top]
  exact isRobustOutExpander_top_loopless_fin4

/-- Negative non-tautology witness on `Fin 4`: the empty digraph `⊥` is not a robust
`(1 / 4, 1 / 4)`-in-expander. -/
theorem not_isRobustInExpander_bot_fin4 :
    ¬ (⊥ : Digraph (Fin 4)).IsRobustInExpander (1 / 4) (1 / 4) := by
  rw [isRobustInExpander_def, reverse_bot]
  exact not_isRobustOutExpander_bot_fin4

/-- Positive non-vacuity witness on `Fin 4`: `(⊤ : Digraph (Fin 4)).loopless` is a robust
`(1 / 4, 1 / 4, 1 / 2)`-out-expander. -/
theorem isRobustParamOutExpander_top_loopless_fin4 :
    (⊤ : Digraph (Fin 4)).loopless.IsRobustParamOutExpander (1 / 4) (1 / 4) (1 / 2) :=
  isRobustOutExpander_iff_isRobustParamOutExpander.mp isRobustOutExpander_top_loopless_fin4

/-- Negative non-tautology witness on `Fin 4`: the empty digraph `⊥` is not a robust
`(1 / 4, 1 / 4, 1 / 4)`-out-expander. -/
theorem not_isRobustParamOutExpander_bot_fin4 :
    ¬ (⊥ : Digraph (Fin 4)).IsRobustParamOutExpander (1 / 4) (1 / 4) (1 / 4) := by
  rw [← isRobustOutExpander_iff_isRobustParamOutExpander]
  exact not_isRobustOutExpander_bot_fin4

/-- Positive non-vacuity witness on `Fin 4`: `(⊤ : Digraph (Fin 4)).loopless` is a robust
`(1 / 4, 1 / 4, 1 / 2)`-in-expander. -/
theorem isRobustParamInExpander_top_loopless_fin4 :
    (⊤ : Digraph (Fin 4)).loopless.IsRobustParamInExpander (1 / 4) (1 / 4) (1 / 2) :=
  isRobustInExpander_iff_isRobustParamInExpander.mp isRobustInExpander_top_loopless_fin4

/-- Negative non-tautology witness on `Fin 4`: the empty digraph `⊥` is not a robust
`(1 / 4, 1 / 4, 1 / 4)`-in-expander. -/
theorem not_isRobustParamInExpander_bot_fin4 :
    ¬ (⊥ : Digraph (Fin 4)).IsRobustParamInExpander (1 / 4) (1 / 4) (1 / 4) := by
  rw [← isRobustInExpander_iff_isRobustParamInExpander]
  exact not_isRobustInExpander_bot_fin4

/-- Positive non-vacuity witness on `Fin 4`: `(⊤ : Digraph (Fin 4)).loopless` is a two-sided
robust `(1 / 4, 1 / 4, 1 / 2)`-expander. -/
theorem isRobustExpander_top_loopless_fin4 :
    (⊤ : Digraph (Fin 4)).loopless.IsRobustExpander (1 / 4) (1 / 4) (1 / 2) :=
  ⟨isRobustParamOutExpander_top_loopless_fin4, isRobustParamInExpander_top_loopless_fin4⟩

/-- Negative non-tautology witness on `Fin 4`: the empty digraph `⊥` is not a two-sided robust
`(1 / 4, 1 / 4, 1 / 4)`-expander. -/
theorem not_isRobustExpander_bot_fin4 :
    ¬ (⊥ : Digraph (Fin 4)).IsRobustExpander (1 / 4) (1 / 4) (1 / 4) :=
  fun h ↦ not_isRobustParamOutExpander_bot_fin4 h.1

end Witnesses

end Digraph
