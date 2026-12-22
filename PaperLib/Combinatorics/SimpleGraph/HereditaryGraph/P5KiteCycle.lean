/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HereditaryGraph.P5Kite

import PaperLib.Combinatorics.StructuralDecomposition.Cograph

/-!
# Structural Reductions for `(2K_2, K_3 + K_1)`-Free Graphs Containing `C_5 + K_1`

This module proves the Chudnovsky–Sivaraman / Brause–Geißer structural reduction for finite
`(2K_2, K_3 + K_1)`-free graphs with no dominated pair of non-adjacent vertices that contain an
induced `C_5 + K_1`, decomposing the graph as the join of a smaller induced subgraph and a graph
in `reducedP5KiteGraphClass` with clique number `3` and chromatic number `4`.

## Main results

- `PaperLib.SimpleGraph.reducedP5KiteGraphClass_join`: `reducedP5KiteGraphClass` is closed under
  graph joins.
- `PaperLib.SimpleGraph.neighborSet_subset_of_twoK2_free_k3PlusP1`: an induced `K_3 + K_1` in a
  `(2K_2, kite)`-free graph produces a dominated pair of non-adjacent vertices.
- `PaperLib.SimpleGraph.case3_c5PlusK1_reduction`: reduction step for `(2K_2, K_3 + K_1)`-free
  graphs containing `C_5 + K_1`.

## References

- C. Brause and M. Geißer, *On graphs without an induced path on 5 vertices and without an
  induced dart or kite*, Extended Abstracts of EUROCOMB 2021, *Trends in Mathematics* **14**,
  Birkhäuser (2021), 311–317, doi:10.1007/978-3-030-83823-2_49.
- M. Chudnovsky and V. Sivaraman, *Odd holes in bull-free graphs*, SIAM J. Discrete Math.
  **32** (2018), 951–955, doi:10.1137/17M1131301.
* Shenwei Huang, Yiao Ju, T. Karthick, *Coloring ($P_5$, kite)-free graphs*, arXiv:2204.08631
  (2022) (source licensed under CC BY 4.0).

## Tags

simple graph, hereditary graph class, 2K2-free, chi-binding, modular decomposition
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section JoinClosure

private lemma isInducedSubgraphFree_join_of_compl_connected {V₁ V₂ W : Type*}
    {H₁ : _root_.SimpleGraph V₁} {H₂ : _root_.SimpleGraph V₂} {F : _root_.SimpleGraph W}
    (hFc : Fᶜ.Connected)
    (h1 : H₁.IsInducedSubgraphFree F) (h2 : H₂.IsInducedSubgraphFree F) :
    (H₁.join H₂).IsInducedSubgraphFree F := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  let g : Fᶜ ↪g (H₁ᶜ ⊕g H₂ᶜ) :=
    { toEmbedding := f.toEmbedding
      map_rel_iff' := fun {a b} ↦ by
        have hcomp : (H₁.join H₂)ᶜ = H₁ᶜ ⊕g H₂ᶜ := compl_join_eq_sum_compl H₁ H₂
        change (H₁ᶜ ⊕g H₂ᶜ).Adj (f a) (f b) ↔ Fᶜ.Adj a b
        rw [← hcomp, compl_adj, compl_adj, f.injective.ne_iff, f.map_rel_iff] }
  have hleft_walk : ∀ {a b : W}, Fᶜ.Walk a b →
      (∃ x : V₁, f a = .inl x) → ∃ y : V₁, f b = .inl y := by
    intro a b w ha
    induction w with
    | nil => exact ha
    | @cons u v c huv _ ih =>
      rcases ha with ⟨x, hfu⟩
      have hg : (H₁ᶜ ⊕g H₂ᶜ).Adj (g u) (g v) := g.map_rel_iff.mpr huv
      rcases hv : f v with y | y
      · exact ih ⟨y, hv⟩
      · exfalso
        have hg' : (H₁ᶜ ⊕g H₂ᶜ).Adj (Sum.inl x) (Sum.inr y) := by
          change (H₁ᶜ ⊕g H₂ᶜ).Adj (f u) (f v) at hg
          rwa [hfu, hv] at hg
        exact not_adj_sum_inl_inr x y hg'
  have hright_walk : ∀ {a b : W}, Fᶜ.Walk a b →
      (∃ x : V₂, f a = .inr x) → ∃ y : V₂, f b = .inr y := by
    intro a b w ha
    induction w with
    | nil => exact ha
    | @cons u v c huv _ ih =>
      rcases ha with ⟨x, hfu⟩
      have hg : (H₁ᶜ ⊕g H₂ᶜ).Adj (g u) (g v) := g.map_rel_iff.mpr huv
      rcases hv : f v with y | y
      · exfalso
        have hg' : (H₁ᶜ ⊕g H₂ᶜ).Adj (Sum.inr x) (Sum.inl y) := by
          change (H₁ᶜ ⊕g H₂ᶜ).Adj (f u) (f v) at hg
          rwa [hfu, hv] at hg
        exact not_adj_sum_inl_inr y x hg'.symm
      · exact ih ⟨y, hv⟩
  obtain ⟨u₀⟩ := hFc.nonempty
  rcases hu₀ : f u₀ with x₀ | x₀
  · have hall : ∀ u : W, ∃ x : V₁, f u = .inl x := fun u ↦ by
      obtain ⟨w⟩ := hFc u₀ u
      exact hleft_walk w ⟨x₀, hu₀⟩
    let f₁ : F ↪g H₁ :=
      { toFun := fun u ↦ (hall u).choose
        inj' := fun u v heq ↦ f.injective
          ((hall u).choose_spec.trans ((congrArg Sum.inl heq).trans (hall v).choose_spec.symm))
        map_rel_iff' := fun {u v} ↦ by
          have hadj : (H₁.join H₂).Adj (f u) (f v) ↔ F.Adj u v := f.map_rel_iff
          rw [(hall u).choose_spec, (hall v).choose_spec, join_adj_inl] at hadj
          exact hadj }
    exact (isInducedSubgraphFree_iff H₁ F).mp h1 |>.false f₁
  · have hall : ∀ u : W, ∃ y : V₂, f u = .inr y := fun u ↦ by
      obtain ⟨w⟩ := hFc u₀ u
      exact hright_walk w ⟨x₀, hu₀⟩
    let f₂ : F ↪g H₂ :=
      { toFun := fun u ↦ (hall u).choose
        inj' := fun u v heq ↦ f.injective
          ((hall u).choose_spec.trans ((congrArg Sum.inr heq).trans (hall v).choose_spec.symm))
        map_rel_iff' := fun {u v} ↦ by
          have hadj : (H₁.join H₂).Adj (f u) (f v) ↔ F.Adj u v := f.map_rel_iff
          rw [(hall u).choose_spec, (hall v).choose_spec, join_adj_inr] at hadj
          exact hadj }
    exact (isInducedSubgraphFree_iff H₂ F).mp h2 |>.false f₂

private lemma connected_compl_twoK2Graph : twoK2Graphᶜ.Connected := by
  refine Connected.mk fun u v ↦ ?_
  have hreach : ∀ x : Fin 2 ⊕ Fin 2, twoK2Graphᶜ.Reachable (.inl 0) x := by
    intro x
    rcases x with x | x <;> fin_cases x
    · exact Reachable.refl _
    · have h1 : twoK2Graphᶜ.Adj (.inl 0) (.inr 0) := by decide
      have h2 : twoK2Graphᶜ.Adj (.inr 0) (.inl 1) := by decide
      exact h1.reachable.trans h2.reachable
    · exact (by decide : twoK2Graphᶜ.Adj (.inl 0) (.inr 0)).reachable
    · exact (by decide : twoK2Graphᶜ.Adj (.inl 0) (.inr 1)).reachable
  exact (hreach u).symm.trans (hreach v)

private lemma connected_compl_k3PlusP1Graph : k3PlusP1Graphᶜ.Connected := by
  refine Connected.mk fun u v ↦ ?_
  have hreach : ∀ x : Fin 3 ⊕ Fin 1, k3PlusP1Graphᶜ.Reachable (.inr 0) x := by
    intro x
    rcases x with x | x
    · exact (by simp [compl_adj] : k3PlusP1Graphᶜ.Adj (.inr 0) (.inl x)).reachable
    · fin_cases x; exact Reachable.refl _
  exact (hreach u).symm.trans (hreach v)

private lemma connected_compl_c5PlusK1Graph : c5PlusK1Graphᶜ.Connected := by
  refine Connected.mk fun u v ↦ ?_
  have hreach : ∀ x : Fin 5 ⊕ Fin 1, c5PlusK1Graphᶜ.Reachable (.inr 0) x := by
    intro x
    rcases x with x | x
    · exact (by simp [compl_adj] : c5PlusK1Graphᶜ.Adj (.inr 0) (.inl x)).reachable
    · fin_cases x; exact Reachable.refl _
  exact (hreach u).symm.trans (hreach v)

/-- The hereditary graph class `reducedP5KiteGraphClass` is closed under graph joins. -/
theorem reducedP5KiteGraphClass_join {V₁ V₂ : Type}
    {H₁ : _root_.SimpleGraph V₁} {H₂ : _root_.SimpleGraph V₂}
    (h1 : reducedP5KiteGraphClass H₁) (h2 : reducedP5KiteGraphClass H₂) :
    reducedP5KiteGraphClass (H₁.join H₂) :=
  ⟨isInducedSubgraphFree_join_of_compl_connected connected_compl_twoK2Graph h1.1 h2.1,
    isInducedSubgraphFree_join_of_compl_connected connected_compl_k3PlusP1Graph h1.2.1 h2.2.1,
    isInducedSubgraphFree_join_of_compl_connected connected_compl_c5PlusK1Graph h1.2.2 h2.2.2⟩

end JoinClosure

section TwoK2FreeK3P1

/-- An induced `K_3 + K_1` in a `(2K_2, kite)`-free graph gives a dominated non-adjacent pair. -/
theorem neighborSet_subset_of_twoK2_free_k3PlusP1 {V : Type*} {G : _root_.SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    (e : k3PlusP1Graph ↪g G) :
    G.neighborSet (e (.inr 0)) ⊆ G.neighborSet (e (.inl 0)) := by
  intro x hx
  have h01 : G.Adj (e (.inl 0)) (e (.inl 1)) := e.map_rel_iff.mpr (by decide)
  have h02 : G.Adj (e (.inl 0)) (e (.inl 2)) := e.map_rel_iff.mpr (by decide)
  have h12 : G.Adj (e (.inl 1)) (e (.inl 2)) := e.map_rel_iff.mpr (by decide)
  have h0z : ¬ G.Adj (e (.inl 0)) (e (.inr 0)) := fun h ↦ absurd (e.map_rel_iff.mp h) (by decide)
  have h1z : ¬ G.Adj (e (.inl 1)) (e (.inr 0)) := fun h ↦ absurd (e.map_rel_iff.mp h) (by decide)
  have h2z : ¬ G.Adj (e (.inl 2)) (e (.inr 0)) := fun h ↦ absurd (e.map_rel_iff.mp h) (by decide)
  by_contra hnx0
  by_cases hx1 : G.Adj (e (.inl 1)) x
  · by_cases hx2 : G.Adj (e (.inl 2)) x
    · exact ((isInducedSubgraphFree_iff G kiteGraphP4).mp hKite).false
        (kiteGraphP4Embedding h01 hx1 hx.symm h02 h12 hx2.symm
          hnx0 h0z h1z (fun h ↦ h2z h.symm))
    · exact ((isInducedSubgraphFree_iff G twoK2Graph).mp h2K2).false
        (twoK2GraphEmbedding h02 hx h0z hnx0 h2z hx2)
  · exact ((isInducedSubgraphFree_iff G twoK2Graph).mp h2K2).false
      (twoK2GraphEmbedding h01 hx h0z hnx0 h1z hx1)

end TwoK2FreeK3P1

section CaseC5PlusK1

private lemma cycle5_adj_succ (i : Fin 5) : (cycleGraph 5).Adj i (i + 1) := by
  fin_cases i <;> decide

private lemma cycle5_adj_pred (i : Fin 5) : (cycleGraph 5).Adj i (i - 1) := by
  fin_cases i <;> decide

private lemma cycle5_not_adj_add_two (i : Fin 5) : ¬ (cycleGraph 5).Adj i (i + 2) := by
  fin_cases i <;> decide

private lemma cycle5_not_adj_add_three (i : Fin 5) : ¬ (cycleGraph 5).Adj i (i + 3) := by
  fin_cases i <;> decide

private lemma c5_bool_classify (b0 b1 b2 b3 b4 : Bool)
    (hr1 : ∀ i : Fin 5, let f : Fin 5 → Bool := ![b0, b1, b2, b3, b4]
      f i = true → f (i + 2) = true ∨ f (i + 3) = true)
    (hr2 : ∀ i : Fin 5, let f : Fin 5 → Bool := ![b0, b1, b2, b3, b4]
      f i = true → f (i + 1) = true → f (i + 3) = true) :
    let f : Fin 5 → Bool := ![b0, b1, b2, b3, b4]
    (∀ i : Fin 5, f i = false) ∨
    (∃ i : Fin 5, ∀ j : Fin 5, f j = true ↔ j = i - 1 ∨ j = i + 1) ∨
    (∃ i : Fin 5, ∀ j : Fin 5, f j = true ↔ j ≠ i - 1 ∧ j ≠ i + 1) ∨
    (∀ i : Fin 5, f i = true) := by
  revert b0 b1 b2 b3 b4 hr1 hr2
  decide

private lemma c5_classify_vertex {V : Type*} {G : _root_.SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (f : cycleGraph 5 ↪g G) (v : V) :
    (∀ i : Fin 5, ¬ G.Adj v (f i)) ∨
    (∃ i : Fin 5, ∀ j : Fin 5, G.Adj v (f j) ↔ j = i - 1 ∨ j = i + 1) ∨
    (∃ i : Fin 5, ∀ j : Fin 5, G.Adj v (f j) ↔ j ≠ i - 1 ∧ j ≠ i + 1) ∨
    (∀ i : Fin 5, G.Adj v (f i)) := by
  classical
  let b : Fin 5 → Bool := fun i ↦ decide (G.Adj v (f i))
  have hb_eq : (![b 0, b 1, b 2, b 3, b 4] : Fin 5 → Bool) = b := by
    funext i; fin_cases i <;> rfl
  have hiff : ∀ j : Fin 5, G.Adj v (f j) ↔ b j = true := fun j ↦ by simp [b]
  have hr1 : ∀ i : Fin 5, b i = true → b (i + 2) = true ∨ b (i + 3) = true := by
    intro i hi
    by_contra! hno
    exact ((isInducedSubgraphFree_iff G twoK2Graph).mp h2K2).false
      (twoK2GraphEmbedding ((hiff i).mpr hi)
        (f.map_rel_iff.mpr (by fin_cases i <;> decide : (cycleGraph 5).Adj (i + 2) (i + 3)))
        (fun h ↦ hno.1 ((hiff _).mp h)) (fun h ↦ hno.2 ((hiff _).mp h))
        (fun h ↦ (cycle5_not_adj_add_two i) (f.map_rel_iff.mp h))
        (fun h ↦ (cycle5_not_adj_add_three i) (f.map_rel_iff.mp h)))
  have hr2 : ∀ i : Fin 5, b i = true → b (i + 1) = true → b (i + 3) = true := by
    intro i hi0 hi1
    by_contra hno
    exact ((isInducedSubgraphFree_iff G k3PlusP1Graph).mp hK3P1).false
      (k3PlusP1GraphEmbedding (f.map_rel_iff.mpr (cycle5_adj_succ i))
        ((hiff i).mpr hi0).symm ((hiff (i + 1)).mpr hi1).symm
        (fun h ↦ (cycle5_not_adj_add_three i) (f.map_rel_iff.mp h))
        (fun h ↦ (by fin_cases i <;> decide : ¬ (cycleGraph 5).Adj (i + 1) (i + 3))
          (f.map_rel_iff.mp h))
        (fun h ↦ hno ((hiff (i + 3)).mp h)))
  have hcl := c5_bool_classify (b 0) (b 1) (b 2) (b 3) (b 4)
    (fun i ↦ by rw [hb_eq]; exact hr1 i) (fun i ↦ by rw [hb_eq]; exact hr2 i)
  rw [hb_eq] at hcl
  rcases hcl with h | ⟨i, h⟩ | ⟨i, h⟩ | h
  · exact Or.inl fun i ↦ by simp [hiff, h]
  · exact Or.inr (Or.inl ⟨i, fun j ↦ (hiff j).trans (h j)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, fun j ↦ (hiff j).trans (h j)⟩))
  · exact Or.inr (Or.inr (Or.inr fun i ↦ (hiff i).mpr (h i)))

private lemma c5_z_adj_relations {V : Type*} {G : _root_.SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (f : cycleGraph 5 ↪g G) {z : V} (v : V)
    (hz : ∀ i : Fin 5, ¬ G.Adj z (f i)) :
    ((∀ i : Fin 5, ¬ G.Adj v (f i)) → ¬ G.Adj z v) ∧
    (∀ i : Fin 5, (∀ j : Fin 5, G.Adj v (f j) ↔ j = i - 1 ∨ j = i + 1) → ¬ G.Adj z v) ∧
    (∀ i : Fin 5, (∀ j : Fin 5, G.Adj v (f j) ↔ j ≠ i - 1 ∧ j ≠ i + 1) → G.Adj z v) ∧
    ((∀ i : Fin 5, G.Adj v (f i)) → G.Adj z v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hv hzv
    exact ((isInducedSubgraphFree_iff G twoK2Graph).mp h2K2).false
      (twoK2GraphEmbedding hzv (f.map_rel_iff.mpr (cycle5_adj_succ 0))
        (hz 0) (hz 1) (hv 0) (hv 1))
  · intro i hv hzv
    have hna2 : ¬ G.Adj v (f (i + 2)) := fun h ↦ by
      have := (hv (i + 2)).mp h
      revert this; fin_cases i <;> decide
    have hna3 : ¬ G.Adj v (f (i + 3)) := fun h ↦ by
      have := (hv (i + 3)).mp h
      revert this; fin_cases i <;> decide
    exact ((isInducedSubgraphFree_iff G twoK2Graph).mp h2K2).false
      (twoK2GraphEmbedding hzv (f.map_rel_iff.mpr
          (by fin_cases i <;> decide : (cycleGraph 5).Adj (i + 2) (i + 3)))
        (hz (i + 2)) (hz (i + 3)) hna2 hna3)
  · intro i hv
    by_contra hnz
    have ha2 : G.Adj v (f (i + 2)) := (hv (i + 2)).mpr (by fin_cases i <;> decide)
    have ha3 : G.Adj v (f (i + 3)) := (hv (i + 3)).mpr (by fin_cases i <;> decide)
    exact ((isInducedSubgraphFree_iff G k3PlusP1Graph).mp hK3P1).false
      (k3PlusP1GraphEmbedding ha2 ha3
        (f.map_rel_iff.mpr (by fin_cases i <;> decide : (cycleGraph 5).Adj (i + 2) (i + 3)))
        (fun h ↦ hnz h.symm)
        (fun h ↦ hz (i + 2) h.symm)
        (fun h ↦ hz (i + 3) h.symm))
  · intro hv
    by_contra hnz
    exact ((isInducedSubgraphFree_iff G k3PlusP1Graph).mp hK3P1).false
      (k3PlusP1GraphEmbedding (hv 0) (hv 1) (f.map_rel_iff.mpr (cycle5_adj_succ 0))
        (fun h ↦ hnz h.symm) (fun h ↦ hz 0 h.symm) (fun h ↦ hz 1 h.symm))

private lemma c5_no_Ai_of_no_dominated {V : Type*} {G : _root_.SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (hndom : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ¬ (G.neighborSet u ⊆ G.neighborSet v))
    (f : cycleGraph 5 ↪g G) (z : V) (hz : ∀ i : Fin 5, ¬ G.Adj z (f i))
    (i : Fin 5) (a : V) (ha_ne_i : a ≠ f i)
    (ha : ∀ j : Fin 5, G.Adj a (f j) ↔ j = i - 1 ∨ j = i + 1) :
    False := by
  have ha_not_i : ¬ G.Adj a (f i) := fun h ↦ by
    have := (ha i).mp h
    revert this; fin_cases i <;> decide
  have hsub : G.neighborSet a ⊆ G.neighborSet (f i) := by
    intro w haw
    by_cases hw_range : w ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hw_range
      rcases (ha j).mp haw with rfl | rfl
      · exact f.map_rel_iff.mpr (cycle5_adj_pred i)
      · exact f.map_rel_iff.mpr (cycle5_adj_succ i)
    · have hzr_a := c5_z_adj_relations h2K2 hK3P1 f a hz
      have hzr_w := c5_z_adj_relations h2K2 hK3P1 f w hz
      rcases c5_classify_vertex h2K2 hK3P1 f w with hwZ | ⟨j, hwA⟩ | ⟨j, hwB⟩ | hwU
      · have hw_not_a : ¬ G.Adj a w := fun h ↦
          (c5_z_adj_relations h2K2 hK3P1 f a hwZ).2.1 i ha h.symm
        exact False.elim (hw_not_a haw)
      · have hij : j = i - 1 ∨ j = i + 1 := by
          by_contra hne_j
          by_cases heq : j = i
          · subst heq
            have hna2 : ¬ G.Adj w (f (j + 2)) := fun h ↦ by
              have := (hwA (j + 2)).mp h; revert this; fin_cases j <;> decide
            have hna3 : ¬ G.Adj w (f (j + 3)) := fun h ↦ by
              have := (hwA (j + 3)).mp h; revert this; fin_cases j <;> decide
            have hna2a : ¬ G.Adj a (f (j + 2)) := fun h ↦ by
              have := (ha (j + 2)).mp h; revert this; fin_cases j <;> decide
            have hna3a : ¬ G.Adj a (f (j + 3)) := fun h ↦ by
              have := (ha (j + 3)).mp h; revert this; fin_cases j <;> decide
            exact ((isInducedSubgraphFree_iff G twoK2Graph).mp h2K2).false
              (twoK2GraphEmbedding haw
                (f.map_rel_iff.mpr
                  (by fin_cases j <;> decide : (cycleGraph 5).Adj (j + 2) (j + 3)))
                hna2a hna3a hna2 hna3)
          · have hsub2 : j = i + 2 ∨ j = i + 3 := by
              revert heq hne_j; fin_cases i <;> fin_cases j <;> decide
            rcases hsub2 with rfl | rfl
            · have ha1 : G.Adj (f (i + 1)) a := ((ha (i + 1)).mpr (Or.inr rfl)).symm
              have hw1 : G.Adj (f (i + 1)) w :=
                ((hwA (i + 1)).mpr (Or.inl (by fin_cases i <;> decide))).symm
              have hz1 : ¬ G.Adj (f (i + 1)) z := fun h ↦ hz (i + 1) h.symm
              have hza : ¬ G.Adj a z := fun h ↦ hzr_a.2.1 i ha h.symm
              have hzw : ¬ G.Adj w z := fun h ↦ hzr_w.2.1 (i + 2) hwA h.symm
              exact ((isInducedSubgraphFree_iff G k3PlusP1Graph).mp hK3P1).false
                (k3PlusP1GraphEmbedding ha1 hw1 haw hz1 hza hzw)
            · have ha1 : G.Adj (f (i - 1)) a := ((ha (i - 1)).mpr (Or.inl rfl)).symm
              have hw1 : G.Adj (f (i - 1)) w :=
                ((hwA (i - 1)).mpr (Or.inr (by fin_cases i <;> decide))).symm
              have hz1 : ¬ G.Adj (f (i - 1)) z := fun h ↦ hz (i - 1) h.symm
              have hza : ¬ G.Adj a z := fun h ↦ hzr_a.2.1 i ha h.symm
              have hzw : ¬ G.Adj w z := fun h ↦ hzr_w.2.1 (i + 3) hwA h.symm
              exact ((isInducedSubgraphFree_iff G k3PlusP1Graph).mp hK3P1).false
                (k3PlusP1GraphEmbedding ha1 hw1 haw hz1 hza hzw)
        rcases hij with rfl | rfl
        · exact ((hwA i).mpr (Or.inr (by fin_cases i <;> decide))).symm
        · exact ((hwA i).mpr (Or.inl (by fin_cases i <;> decide))).symm
      · have hji : j ≠ i - 1 ∧ j ≠ i + 1 := by
          constructor <;> rintro rfl
          · have ha_p1 : G.Adj (f (i + 1)) a := ((ha (i + 1)).mpr (Or.inr rfl)).symm
            have hw_p1 : G.Adj (f (i + 1)) w :=
              ((hwB (i + 1)).mpr (by fin_cases i <;> decide)).symm
            have hm2_p1 : ¬ G.Adj (f (i + 1)) (f (i - 2)) := fun h ↦ by
              have := f.map_rel_iff.mp h; revert this; fin_cases i <;> decide
            have hm2_a : ¬ G.Adj a (f (i - 2)) := fun h ↦ by
              have := (ha (i - 2)).mp h; revert this; fin_cases i <;> decide
            have hm2_w : ¬ G.Adj w (f (i - 2)) := fun h ↦ by
              have := (hwB (i - 2)).mp h; revert this; fin_cases i <;> decide
            exact ((isInducedSubgraphFree_iff G k3PlusP1Graph).mp hK3P1).false
              (k3PlusP1GraphEmbedding ha_p1 hw_p1 haw hm2_p1 hm2_a hm2_w)
          · have ha_m1 : G.Adj (f (i - 1)) a := ((ha (i - 1)).mpr (Or.inl rfl)).symm
            have hw_m1 : G.Adj (f (i - 1)) w :=
              ((hwB (i - 1)).mpr (by fin_cases i <;> decide)).symm
            have hp2_m1 : ¬ G.Adj (f (i - 1)) (f (i + 2)) := fun h ↦ by
              have := f.map_rel_iff.mp h; revert this; fin_cases i <;> decide
            have hp2_a : ¬ G.Adj a (f (i + 2)) := fun h ↦ by
              have := (ha (i + 2)).mp h; revert this; fin_cases i <;> decide
            have hp2_w : ¬ G.Adj w (f (i + 2)) := fun h ↦ by
              have := (hwB (i + 2)).mp h; revert this; fin_cases i <;> decide
            exact ((isInducedSubgraphFree_iff G k3PlusP1Graph).mp hK3P1).false
              (k3PlusP1GraphEmbedding ha_m1 hw_m1 haw hp2_m1 hp2_a hp2_w)
        have hij' : i ≠ j - 1 ∧ i ≠ j + 1 := by
          revert hji; fin_cases i <;> fin_cases j <;> decide
        exact ((hwB i).mpr hij').symm
      · exact (hwU i).symm
  exact hndom a (f i) ha_ne_i ha_not_i hsub

private lemma c5_Bi_indep_and_anti {V : Type*} {G : _root_.SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (f : cycleGraph 5 ↪g G) {z : V} (hz : ∀ i : Fin 5, ¬ G.Adj z (f i)) :
    (∀ i : Fin 5, ∀ u v : V,
      (∀ j : Fin 5, G.Adj u (f j) ↔ j ≠ i - 1 ∧ j ≠ i + 1) →
      (∀ j : Fin 5, G.Adj v (f j) ↔ j ≠ i - 1 ∧ j ≠ i + 1) → ¬ G.Adj u v) ∧
    (∀ i : Fin 5, ∀ u v : V,
      (∀ j : Fin 5, G.Adj u (f j) ↔ j ≠ i - 1 ∧ j ≠ i + 1) →
      (∀ j : Fin 5, G.Adj v (f j) ↔ j ≠ (i + 2) - 1 ∧ j ≠ (i + 2) + 1) → ¬ G.Adj u v) ∧
    (∀ i : Fin 5, ∀ u v : V,
      (∀ j : Fin 5, G.Adj u (f j) ↔ j ≠ i - 1 ∧ j ≠ i + 1) →
      (∀ j : Fin 5, G.Adj v (f j) ↔ j ≠ (i + 1) - 1 ∧ j ≠ (i + 1) + 1) → G.Adj u v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i u v hu hv huv
    have hzu : G.Adj z u := (c5_z_adj_relations h2K2 hK3P1 f u hz).2.2.1 i hu
    have hzv : G.Adj z v := (c5_z_adj_relations h2K2 hK3P1 f v hz).2.2.1 i hv
    have hnf_u : ¬ G.Adj u (f (i + 1)) := fun h ↦ ((hu (i + 1)).mp h).2 rfl
    have hnf_v : ¬ G.Adj v (f (i + 1)) := fun h ↦ ((hv (i + 1)).mp h).2 rfl
    exact ((isInducedSubgraphFree_iff G k3PlusP1Graph).mp hK3P1).false
      (k3PlusP1GraphEmbedding huv hzu.symm hzv.symm hnf_u hnf_v (hz (i + 1)))
  · intro i u v hu hv huv
    have hzu : G.Adj z u := (c5_z_adj_relations h2K2 hK3P1 f u hz).2.2.1 i hu
    have hzv : G.Adj z v := (c5_z_adj_relations h2K2 hK3P1 f v hz).2.2.1 (i + 2) hv
    have hnf_u : ¬ G.Adj u (f (i + 1)) := fun h ↦ ((hu (i + 1)).mp h).2 rfl
    have hnf_v : ¬ G.Adj v (f (i + 1)) := fun h ↦ by
      have := (hv (i + 1)).mp h; revert this; fin_cases i <;> decide
    exact ((isInducedSubgraphFree_iff G k3PlusP1Graph).mp hK3P1).false
      (k3PlusP1GraphEmbedding huv hzu.symm hzv.symm hnf_u hnf_v (hz (i + 1)))
  · intro i u v hu hv
    by_contra hnuv
    have hu2 : G.Adj u (f (i + 2)) := (hu (i + 2)).mpr (by fin_cases i <;> decide)
    have hv4 : G.Adj v (f (i - 1)) := (hv (i - 1)).mpr (by fin_cases i <;> decide)
    have hnu4 : ¬ G.Adj u (f (i - 1)) := fun h ↦ ((hu (i - 1)).mp h).1 rfl
    have hnv2 : ¬ G.Adj v (f (i + 2)) := fun h ↦ by
      have := (hv (i + 2)).mp h; revert this; fin_cases i <;> decide
    have hn24 : ¬ G.Adj (f (i + 2)) (f (i - 1)) := fun h ↦ by
      have := f.map_rel_iff.mp h; revert this; fin_cases i <;> decide
    exact ((isInducedSubgraphFree_iff G twoK2Graph).mp h2K2).false
      (twoK2GraphEmbedding hu2 hv4 hnuv hnu4 (fun h ↦ hnv2 h.symm) hn24)

private lemma c5_u_equiv_Bi_add_two {V : Type*} {G : _root_.SimpleGraph V}
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (f : cycleGraph 5 ↪g G) {u b₁ b₂ : V} (hu : ∀ i : Fin 5, G.Adj u (f i))
    (i : Fin 5)
    (hb1 : ∀ j : Fin 5, G.Adj b₁ (f j) ↔ j ≠ i - 1 ∧ j ≠ i + 1)
    (hb2 : ∀ j : Fin 5, G.Adj b₂ (f j) ↔ j ≠ (i + 2) - 1 ∧ j ≠ (i + 2) + 1)
    (hn12 : ¬ G.Adj b₁ b₂) :
    G.Adj u b₁ ↔ G.Adj u b₂ := by
  constructor
  · intro hub1
    by_contra hnub2
    have hbf3 : G.Adj b₁ (f (i + 3)) := (hb1 (i + 3)).mpr (by fin_cases i <;> decide)
    have hnf3 : ¬ G.Adj (f (i + 3)) b₂ := fun h ↦ by
      have := (hb2 (i + 3)).mp h.symm; revert this; fin_cases i <;> decide
    exact ((isInducedSubgraphFree_iff G k3PlusP1Graph).mp hK3P1).false
      (k3PlusP1GraphEmbedding hub1 (hu (i + 3)) hbf3 hnub2 hn12 hnf3)
  · intro hub2
    by_contra hnub1
    have hbf4 : G.Adj b₂ (f (i + 4)) := (hb2 (i + 4)).mpr (by fin_cases i <;> decide)
    have hnf4 : ¬ G.Adj (f (i + 4)) b₁ := fun h ↦ by
      have := (hb1 (i + 4)).mp h.symm; revert this; fin_cases i <;> decide
    exact ((isInducedSubgraphFree_iff G k3PlusP1Graph).mp hK3P1).false
      (k3PlusP1GraphEmbedding hub2 (hu (i + 4)) hbf4 hnub1 (fun h ↦ hn12 h.symm) hnf4)

private lemma c5_bool_rotate (b0 b1 b2 b3 b4 : Bool)
    (hne : ∀ k : Fin 5, let f : Fin 5 → Bool := ![b0, b1, b2, b3, b4]
      f (k - 1) = true ∨ f (k + 1) = true) :
    let f : Fin 5 → Bool := ![b0, b1, b2, b3, b4]
    ∃ r : Fin 5, f r = true ∧ f (r + 1) = true ∧ f (r + 2) = true ∧
      (f (r + 3) = true ∨ (f (r + 3) = false ∧ f (r + 4) = false)) := by
  revert b0 b1 b2 b3 b4 hne
  decide

private lemma c5_fin5_rotate_Bi {ne : Fin 5 → Prop}
    (hne : ∀ k : Fin 5, ne (k - 1) ∨ ne (k + 1)) :
    ∃ r : Fin 5, ne r ∧ ne (r + 1) ∧ ne (r + 2) ∧ (ne (r + 3) ∨ (¬ ne (r + 3) ∧ ¬ ne (r + 4))) := by
  classical
  let b : Fin 5 → Bool := fun i ↦ decide (ne i)
  have hb_eq : (![b 0, b 1, b 2, b 3, b 4] : Fin 5 → Bool) = b := by
    funext i; fin_cases i <;> rfl
  have hb_hne : ∀ k : Fin 5, b (k - 1) = true ∨ b (k + 1) = true := fun k ↦ by
    rcases hne k with h | h <;> simp [b, h]
  have hr := c5_bool_rotate (b 0) (b 1) (b 2) (b 3) (b 4) (fun k ↦ by rw [hb_eq]; exact hb_hne k)
  rw [hb_eq] at hr
  obtain ⟨r, hr0, hr1, hr2, hr3⟩ := hr
  refine ⟨r, of_decide_eq_true hr0, of_decide_eq_true hr1, of_decide_eq_true hr2, ?_⟩
  rcases hr3 with h | ⟨h3, h4⟩
  · exact Or.inl (of_decide_eq_true h)
  · exact Or.inr ⟨of_decide_eq_false h3, of_decide_eq_false h4⟩

private lemma cycle5_shift_adj (r a b : Fin 5) :
    (cycleGraph 5).Adj (r + a) (r + b) ↔ (cycleGraph 5).Adj a b := by
  fin_cases r <;> fin_cases a <;> fin_cases b <;> decide

/-- Structural reduction for `(2K_2, K_3 + K_1)`-free graphs with no dominated pair that
contain an induced `C_5 + K_1`. -/
theorem case3_c5PlusK1_reduction {V : Type*} [Finite V] {G : _root_.SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (hndom : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ¬ (G.neighborSet u ⊆ G.neighborSet v))
    (eC5K1 : c5PlusK1Graph ↪g G)
    (ih : ∀ (S : Set V), Nat.card S < Nat.card V →
      ∃ (W : Type) (_ : Fintype W) (H : _root_.SimpleGraph W),
        reducedP5KiteGraphClass H ∧ H.cliqueNum ≤ (G.induce S).cliqueNum ∧
        (G.induce S).chromaticNumber ≤ H.chromaticNumber) :
    ∃ (W : Type) (_ : Fintype W) (H : _root_.SimpleGraph W),
      reducedP5KiteGraphClass H ∧ H.cliqueNum ≤ G.cliqueNum ∧
        G.chromaticNumber ≤ H.chromaticNumber := by
  classical
  let f₀ : cycleGraph 5 ↪g G :=
    { toFun := fun i ↦ eC5K1 (.inl i)
      inj' := fun a b h ↦ Sum.inl.inj (eC5K1.injective h)
      map_rel_iff' := fun {a b} ↦ eC5K1.map_rel_iff }
  let z : V := eC5K1 (.inr 0)
  have hz₀ : ∀ i : Fin 5, ¬ G.Adj z (f₀ i) := fun i h ↦
    not_c5PlusK1Graph_adj_inr_inl 0 i (eC5K1.map_rel_iff.mp h)
  let inBi : Fin 5 → V → Prop := fun i v ↦ ∀ j : Fin 5, G.Adj v (f₀ j) ↔ j ≠ i - 1 ∧ j ≠ i + 1
  let ne₀ : Fin 5 → Prop := fun i ↦ ∃ b : V, inBi i b
  have hz_ne_fk : ∀ k, z ≠ f₀ k := fun k h ↦ absurd (eC5K1.injective h) (by simp)
  have hne₀ : ∀ k : Fin 5, ne₀ (k - 1) ∨ ne₀ (k + 1) := by
    intro k
    have hsub := hndom z (f₀ k) (hz_ne_fk k) (hz₀ k)
    rw [Set.not_subset] at hsub
    obtain ⟨w, hzw, hwnfk⟩ := hsub
    rcases c5_classify_vertex h2K2 hK3P1 f₀ w with hwZ | ⟨j, hwA⟩ | ⟨j, hwB⟩ | hwU
    · exact False.elim ((c5_z_adj_relations h2K2 hK3P1 f₀ w hz₀).1 hwZ hzw)
    · exact False.elim ((c5_z_adj_relations h2K2 hK3P1 f₀ w hz₀).2.1 j hwA hzw)
    · have hkj : k = j - 1 ∨ k = j + 1 := by
        by_contra hno
        push Not at hno
        exact hwnfk ((hwB k).mpr hno).symm
      have hjk : j = k - 1 ∨ j = k + 1 := by
        revert hkj; fin_cases j <;> fin_cases k <;> decide
      rcases hjk with rfl | rfl
      · exact Or.inl ⟨w, hwB⟩
      · exact Or.inr ⟨w, hwB⟩
    · exact False.elim (hwnfk (hwU k).symm)
  obtain ⟨r, hr0, hr1, hr2, hr34⟩ := c5_fin5_rotate_Bi hne₀
  let f : cycleGraph 5 ↪g G :=
    { toFun := fun i ↦ f₀ (r + i)
      inj' := fun a b h ↦ add_left_cancel (f₀.injective h)
      map_rel_iff' := fun {a b} ↦ f₀.map_rel_iff.trans (cycle5_shift_adj r a b) }
  have hz : ∀ i : Fin 5, ¬ G.Adj z (f i) := fun i ↦ hz₀ (r + i)
  let B : Fin 5 → V → Prop := fun i v ↦ ∀ j : Fin 5, G.Adj v (f j) ↔ j ≠ i - 1 ∧ j ≠ i + 1
  have hB_shift : ∀ (k : Fin 5) {v : V}, inBi (r + k) v → B k v := by
    intro k v hv j
    refine (hv (r + j)).trans ?_
    fin_cases r <;> fin_cases k <;> fin_cases j <;> decide
  obtain ⟨b₀₀, hb₀₀⟩ := hr0
  obtain ⟨b₁₀, hb₁₀⟩ := hr1
  obtain ⟨b₂₀, hb₂₀⟩ := hr2
  have hb₀ : B 0 b₀₀ := hB_shift 0 (by simpa using hb₀₀)
  have hb₁ : B 1 b₁₀ := hB_shift 1 hb₁₀
  have hb₂ : B 2 b₂₀ := hB_shift 2 hb₂₀
  have hBi := c5_Bi_indep_and_anti h2K2 hK3P1 f hz
  have hz_indep : ∀ {a b : V}, (∀ i, ¬ G.Adj a (f i)) → (∀ i, ¬ G.Adj b (f i)) →
      ¬ G.Adj a b := fun ha hb hab ↦
    ((isInducedSubgraphFree_iff G twoK2Graph).mp h2K2).false
      (twoK2GraphEmbedding hab (f.map_rel_iff.mpr (cycle5_adj_succ 0))
        (ha 0) (ha 1) (hb 0) (hb 1))
  let U_top : Set V := {u : V | (∀ j : Fin 5, G.Adj u (f j)) ∧ G.Adj u b₀₀}
  have hu_anti_b0 : ∀ {u : V}, (∀ j : Fin 5, G.Adj u (f j)) → ¬ G.Adj u b₀₀ →
      ∀ {b : V}, B 0 b → ¬ G.Adj u b := fun {u} hu hnub0 {b} hb h ↦ by
    have h1 : G.Adj u b₀₀ ↔ G.Adj u b₂₀ :=
      c5_u_equiv_Bi_add_two hK3P1 f hu 0 hb₀ hb₂ (hBi.2.1 0 _ _ hb₀ hb₂)
    have h2 : G.Adj u b ↔ G.Adj u b₂₀ :=
      c5_u_equiv_Bi_add_two hK3P1 f hu 0 hb hb₂ (hBi.2.1 0 _ _ hb hb₂)
    exact hnub0 (h1.mpr (h2.mp h))
  have hu_anti_b2 : ∀ {u : V}, (∀ j : Fin 5, G.Adj u (f j)) → ¬ G.Adj u b₀₀ →
      ∀ {b : V}, B 2 b → ¬ G.Adj u b := fun {u} hu hnub0 {b} hb h ↦
    hnub0 ((c5_u_equiv_Bi_add_two hK3P1 f hu 0 hb₀ hb (hBi.2.1 0 _ _ hb₀ hb)).mpr h)
  have hu_bot_indep : ∀ {u₁ u₂ : V},
      (∀ j, G.Adj u₁ (f j)) → ¬ G.Adj u₁ b₀₀ →
      (∀ j, G.Adj u₂ (f j)) → ¬ G.Adj u₂ b₀₀ → ¬ G.Adj u₁ u₂ := fun hu₁ hnb₁ hu₂ hnb₂ h12 ↦
    ((isInducedSubgraphFree_iff G k3PlusP1Graph).mp hK3P1).false
      (k3PlusP1GraphEmbedding h12 (hu₁ 1) (hu₂ 1) hnb₁ hnb₂
        (fun h ↦ ((hb₀ 1).mp h.symm).2 rfl))
  have hno_Ai : ∀ {v : V} (i : Fin 5), v ∉ Set.range f →
      (∀ j, G.Adj v (f j) ↔ j = i - 1 ∨ j = i + 1) → False := fun i hnr hv ↦
    c5_no_Ai_of_no_dominated h2K2 hK3P1 hndom f z hz i _ (fun h ↦ hnr ⟨i, h.symm⟩) hv
  have hcol_rest : (G.induce (U_topᶜ : Set V)).Colorable 4 := by
    have hclass : ∀ v ∉ U_top,
        (((∀ j, G.Adj v (f j)) ∧ ¬ G.Adj v b₀₀) ∨ B 0 v ∨ B 2 v) ∨
        B 1 v ∨ B 3 v ∨ B 4 v ∨ (∀ j, ¬ G.Adj v (f j)) ∨
        (v = f 0 ∨ v = f 1 ∨ v = f 2 ∨ v = f 3 ∨ v = f 4) := by
      intro v hv
      by_cases hrf : v ∈ Set.range f
      · obtain ⟨k, rfl⟩ := hrf
        right; right; right; right; right; fin_cases k <;> simp
      · rcases c5_classify_vertex h2K2 hK3P1 f v with hZ | ⟨i, hA⟩ | ⟨i, hB⟩ | hU
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hZ))))
        · exact (hno_Ai i hrf hA).elim
        · fin_cases i
          · exact Or.inl (Or.inr (Or.inl hB))
          · exact Or.inr (Or.inl hB)
          · exact Or.inl (Or.inr (Or.inr hB))
          · exact Or.inr (Or.inr (Or.inl hB))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hB)))
        · exact Or.inl (Or.inl ⟨hU, fun h ↦ hv ⟨hU, h⟩⟩)
    have hpart_0 : ∀ {x y : V}, G.Adj x y →
        (((∀ j, G.Adj x (f j)) ∧ ¬ G.Adj x b₀₀) ∨ B 0 x ∨ B 2 x) →
        (((∀ j, G.Adj y (f j)) ∧ ¬ G.Adj y b₀₀) ∨ B 0 y ∨ B 2 y) → False := by
      intro x y hxy hx hy
      rcases hx with ⟨hx, hxb⟩ | hx | hx <;> rcases hy with ⟨hy, hyb⟩ | hy | hy
      · exact hu_bot_indep hx hxb hy hyb hxy
      · exact hu_anti_b0 hx hxb hy hxy
      · exact hu_anti_b2 hx hxb hy hxy
      · exact hu_anti_b0 hy hyb hx hxy.symm
      · exact hBi.1 0 x y hx hy hxy
      · exact hBi.2.1 0 x y hx hy hxy
      · exact hu_anti_b2 hy hyb hx hxy.symm
      · exact hBi.2.1 0 y x hy hx hxy.symm
      · exact hBi.1 2 x y hx hy hxy
    have hd_Z : ∀ {x y : V}, G.Adj x y →
        ((∀ j, ¬ G.Adj x (f j)) ∨ x = f 1 ∨ x = f 4) →
        ((∀ j, ¬ G.Adj y (f j)) ∨ y = f 1 ∨ y = f 4) → False := by
      intro x y hxy hx hy
      rcases hx with hx | rfl | rfl <;> rcases hy with hy | rfl | rfl
      · exact hz_indep hx hy hxy
      · exact hx 1 hxy
      · exact hx 4 hxy
      · exact hy 1 hxy.symm
      · exact G.loopless.irrefl _ hxy
      · exact (cycle5_not_adj_add_three 1) (f.map_rel_iff.mp hxy)
      · exact hy 4 hxy.symm
      · exact (cycle5_not_adj_add_three 1) (f.map_rel_iff.mp hxy.symm)
      · exact G.loopless.irrefl _ hxy
    have h4col : ∀ (P0 P1 P2 : V → Prop),
        (∀ x y, G.Adj x y → P0 x → P0 y → False) →
        (∀ x y, G.Adj x y → P1 x → P1 y → False) →
        (∀ x y, G.Adj x y → P2 x → P2 y → False) →
        (∀ x y, x ∉ U_top → y ∉ U_top → G.Adj x y →
          ¬ P0 x → ¬ P1 x → ¬ P2 x → ¬ P0 y → ¬ P1 y → ¬ P2 y → False) →
        (G.induce (U_topᶜ : Set V)).Colorable 4 := by
      intro P0 P1 P2 h0 h1 h2 h3
      let col : V → Fin 4 := fun v ↦ if P0 v then 0 else if P1 v then 1 else if P2 v then 2 else 3
      refine ⟨Coloring.mk (fun v ↦ col v.val) fun {u v} huv heq ↦ ?_⟩
      change col u.val = col v.val at heq
      by_cases px0 : P0 u.val <;> by_cases py0 : P0 v.val
      · exact h0 u.val v.val huv px0 py0
      · simp only [col, px0, py0, ↓reduceIte] at heq; split_ifs at heq <;> contradiction
      · simp only [col, px0, py0, ↓reduceIte] at heq; split_ifs at heq <;> contradiction
      · by_cases px1 : P1 u.val <;> by_cases py1 : P1 v.val
        · exact h1 u.val v.val huv px1 py1
        · simp only [col, px0, py0, px1, py1, ↓reduceIte] at heq; split_ifs at heq <;> contradiction
        · simp only [col, px0, py0, px1, py1, ↓reduceIte] at heq; split_ifs at heq <;> contradiction
        · by_cases px2 : P2 u.val <;> by_cases py2 : P2 v.val
          · exact h2 u.val v.val huv px2 py2
          · simp [col, px0, py0, px1, py1, px2, py2] at heq
          · simp [col, px0, py0, px1, py1, px2, py2] at heq
          · exact h3 u.val v.val u.property v.property huv px0 px1 px2 py0 py1 py2
    rcases hr34 with _ | ⟨hn3, hn4⟩
    · refine h4col
        (fun v ↦ ((∀ j, G.Adj v (f j)) ∧ ¬ G.Adj v b₀₀) ∨ B 0 v ∨ B 2 v)
        (fun v ↦ B 1 v ∨ B 3 v ∨ v = f 2)
        (fun v ↦ B 4 v ∨ v = f 0 ∨ v = f 3)
        (fun x y hxy ↦ hpart_0 hxy)
        (fun x y hxy hx hy ↦ by
          rcases hx with hx | hx | rfl <;> rcases hy with hy | hy | rfl
          · exact hBi.1 1 x y hx hy hxy
          · exact hBi.2.1 1 x y hx hy hxy
          · exact ((hx 2).mp hxy).2 (by decide)
          · exact hBi.2.1 1 y x hy hx hxy.symm
          · exact hBi.1 3 x y hx hy hxy
          · exact ((hx 2).mp hxy).1 (by decide)
          · exact ((hy 2).mp hxy.symm).2 (by decide)
          · exact ((hy 2).mp hxy.symm).1 (by decide)
          · exact G.loopless.irrefl _ hxy)
        (fun x y hxy hx hy ↦ by
          rcases hx with hx | rfl | rfl <;> rcases hy with hy | rfl | rfl
          · exact hBi.1 4 x y hx hy hxy
          · exact ((hx 0).mp hxy).2 (by decide)
          · exact ((hx 3).mp hxy).1 (by decide)
          · exact ((hy 0).mp hxy.symm).2 (by decide)
          · exact G.loopless.irrefl _ hxy
          · exact (cycle5_not_adj_add_three 0) (f.map_rel_iff.mp hxy)
          · exact ((hy 3).mp hxy.symm).1 (by decide)
          · exact (cycle5_not_adj_add_three 0) (f.map_rel_iff.mp hxy.symm)
          · exact G.loopless.irrefl _ hxy)
        (fun x y hxU hyU hxy n0x n1x n2x n0y n1y n2y ↦ by
          have to3 : ∀ v ∉ U_top,
              ¬ (((∀ j, G.Adj v (f j)) ∧ ¬ G.Adj v b₀₀) ∨ B 0 v ∨ B 2 v) →
              ¬ (B 1 v ∨ B 3 v ∨ v = f 2) → ¬ (B 4 v ∨ v = f 0 ∨ v = f 3) →
              (∀ j, ¬ G.Adj v (f j)) ∨ v = f 1 ∨ v = f 4 := by
            intro v hv n0 n1 n2
            rcases hclass v hv with h0 | h1 | h3 | h4 | hZ | hf
            · exact (n0 h0).elim
            · exact (n1 (Or.inl h1)).elim
            · exact (n1 (Or.inr (Or.inl h3))).elim
            · exact (n2 (Or.inl h4)).elim
            · exact Or.inl hZ
            · rcases hf with rfl | rfl | rfl | rfl | rfl
              · exact (n2 (Or.inr (Or.inl rfl))).elim
              · exact Or.inr (Or.inl rfl)
              · exact (n1 (Or.inr (Or.inr rfl))).elim
              · exact (n2 (Or.inr (Or.inr rfl))).elim
              · exact Or.inr (Or.inr rfl)
          exact hd_Z hxy (to3 x hxU n0x n1x n2x) (to3 y hyU n0y n1y n2y))
    · have hnoB3 : ∀ v, ¬ B 3 v := fun v hv ↦ hn3 ⟨v, fun j ↦ by
        have h := hv (j - r)
        have hf_eq : f (j - r) = f₀ j := congrArg f₀ (by fin_cases r <;> fin_cases j <;> decide)
        rw [hf_eq] at h
        refine h.trans ?_
        fin_cases r <;> fin_cases j <;> decide⟩
      have hnoB4 : ∀ v, ¬ B 4 v := fun v hv ↦ hn4 ⟨v, fun j ↦ by
        have h := hv (j - r)
        have hf_eq : f (j - r) = f₀ j := congrArg f₀ (by fin_cases r <;> fin_cases j <;> decide)
        rw [hf_eq] at h
        refine h.trans ?_
        fin_cases r <;> fin_cases j <;> decide⟩
      refine h4col
        (fun v ↦ ((∀ j, G.Adj v (f j)) ∧ ¬ G.Adj v b₀₀) ∨ B 0 v ∨ B 2 v)
        (fun v ↦ B 1 v ∨ v = f 0 ∨ v = f 2)
        (fun v ↦ (∀ j, ¬ G.Adj v (f j)) ∨ v = f 1 ∨ v = f 3)
        (fun x y hxy ↦ hpart_0 hxy)
        (fun x y hxy hx hy ↦ by
          rcases hx with hx | rfl | rfl <;> rcases hy with hy | rfl | rfl
          · exact hBi.1 1 x y hx hy hxy
          · exact ((hx 0).mp hxy).1 (by decide)
          · exact ((hx 2).mp hxy).2 (by decide)
          · exact ((hy 0).mp hxy.symm).1 (by decide)
          · exact G.loopless.irrefl _ hxy
          · exact (cycle5_not_adj_add_two 0) (f.map_rel_iff.mp hxy)
          · exact ((hy 2).mp hxy.symm).2 (by decide)
          · exact (cycle5_not_adj_add_two 0) (f.map_rel_iff.mp hxy.symm)
          · exact G.loopless.irrefl _ hxy)
        (fun x y hxy hx hy ↦ by
          rcases hx with hx | rfl | rfl <;> rcases hy with hy | rfl | rfl
          · exact hz_indep hx hy hxy
          · exact hx 1 hxy
          · exact hx 3 hxy
          · exact hy 1 hxy.symm
          · exact G.loopless.irrefl _ hxy
          · exact (cycle5_not_adj_add_two 1) (f.map_rel_iff.mp hxy)
          · exact hy 3 hxy.symm
          · exact (cycle5_not_adj_add_two 1) (f.map_rel_iff.mp hxy.symm)
          · exact G.loopless.irrefl _ hxy)
        (fun x y hxU hyU hxy n0x n1x n2x n0y n1y n2y ↦ by
          have to3 : ∀ v ∉ U_top,
              ¬ (((∀ j, G.Adj v (f j)) ∧ ¬ G.Adj v b₀₀) ∨ B 0 v ∨ B 2 v) →
              ¬ (B 1 v ∨ v = f 0 ∨ v = f 2) → ¬ ((∀ j, ¬ G.Adj v (f j)) ∨ v = f 1 ∨ v = f 3) →
              v = f 4 := by
            intro v hv n0 n1 n2
            rcases hclass v hv with h0 | h1 | h3 | h4 | hZ | hf
            · exact (n0 h0).elim
            · exact (n1 (Or.inl h1)).elim
            · exact (hnoB3 v h3).elim
            · exact (hnoB4 v h4).elim
            · exact (n2 (Or.inl hZ)).elim
            · rcases hf with rfl | rfl | rfl | rfl | rfl
              · exact (n1 (Or.inr (Or.inl rfl))).elim
              · exact (n2 (Or.inr (Or.inl rfl))).elim
              · exact (n1 (Or.inr (Or.inr rfl))).elim
              · exact (n2 (Or.inr (Or.inr rfl))).elim
              · rfl
          rw [to3 x hxU n0x n1x n2x, to3 y hyU n0y n1y n2y] at hxy
          exact G.loopless.irrefl _ hxy)
  have htri_b02 : G.Adj b₀₀ (f 2) := (hb₀ 2).mpr (by decide)
  have htri_b03 : G.Adj b₀₀ (f 3) := (hb₀ 3).mpr (by decide)
  have htri_23 : G.Adj (f 2) (f 3) := f.map_rel_iff.mpr (cycle5_adj_succ 2)
  let H_rest : _root_.SimpleGraph ((Fin 1 × Fin 5) ⊕ Unit) := (complSumCycleFive 1).join ⊤
  have hHrest_mem : reducedP5KiteGraphClass H_rest :=
    reducedP5KiteGraphClass_complSumCycleFiveJoinUnit 1
  have hHrest_ω : H_rest.cliqueNum = 3 := by
    simpa [H_rest] using cliqueNum_complSumCycleFiveJoinUnit 1
  have hHrest_χ : H_rest.chromaticNumber = 4 := by
    simpa [H_rest] using chromaticNumber_complSumCycleFiveJoinUnit 1
  by_cases hUempty : U_top = ∅
  · refine ⟨_, inferInstance, H_rest, hHrest_mem, ?_, ?_⟩
    · rw [hHrest_ω]
      let T3 : Finset V := {b₀₀, f 2, f 3}
      have hne_23 : f 2 ≠ f 3 := G.ne_of_adj htri_23
      have hne_b2 : b₀₀ ≠ f 2 := G.ne_of_adj htri_b02
      have hne_b3 : b₀₀ ≠ f 3 := G.ne_of_adj htri_b03
      have hT3_card : T3.card = 3 := by
        simp [T3, Finset.card_insert_of_notMem, hne_b2, hne_b3, hne_23]
      have hT3_clq : G.IsClique (T3 : Set V) := by
        intro a ha b hb hab
        simp only [T3, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact htri_b02
        · exact htri_b03
        · exact htri_b02.symm
        · exact (hab rfl).elim
        · exact htri_23
        · exact htri_b03.symm
        · exact htri_23.symm
        · exact (hab rfl).elim
      exact hT3_card ▸ hT3_clq.card_le_cliqueNum
    · rw [hHrest_χ]
      obtain ⟨col⟩ := hcol_rest
      have hGcol : G.Colorable 4 := ⟨Coloring.mk
        (fun v ↦ col ⟨v, by simp [hUempty]⟩) fun {u v} huv ↦ col.valid huv⟩
      exact hGcol.chromaticNumber_le
  · have hlt_card : Nat.card U_top < Nat.card V := by
      let _ : Fintype V := Fintype.ofFinite V
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact @Fintype.card_lt_of_injective_of_notMem _ _ _ _ (Subtype.val : ↥U_top → V)
        Subtype.coe_injective (b := z) (by rintro ⟨⟨u, hu⟩, heq⟩; exact hz 0 (heq ▸ hu.1 0))
    obtain ⟨W₁, _, H₁, hH₁_mem, hH₁_ω, hH₁_χ⟩ := ih U_top hlt_card
    refine ⟨W₁ ⊕ ((Fin 1 × Fin 5) ⊕ Unit), inferInstance, H₁.join H_rest,
      reducedP5KiteGraphClass_join hH₁_mem hHrest_mem, ?_, ?_⟩
    · have hb0_notU : b₀₀ ∉ U_top := fun h ↦ G.loopless.irrefl b₀₀ h.2
      have hf2_notU : f 2 ∉ U_top := fun h ↦
        (cycle5_not_adj_add_two 0) (f.map_rel_iff.mp (h.1 0).symm)
      have hf3_notU : f 3 ∉ U_top := fun h ↦
        (cycle5_not_adj_add_three 0) (f.map_rel_iff.mp (h.1 0).symm)
      have hclq_plus3 : (G.induce U_top).cliqueNum + 3 ≤ G.cliqueNum := by
        obtain ⟨K, hK_clq, hK_card⟩ := (G.induce U_top).exists_isNClique_cliqueNum
        let K' : Finset V := insert b₀₀ (insert (f 2) (insert (f 3) (K.image Subtype.val)))
        have hnot_img : ∀ {x : V}, x ∉ U_top → x ∉ K.image Subtype.val := fun hx hmem ↦ by
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hmem; exact hx y.property
        have hne_23 : f 2 ≠ f 3 := G.ne_of_adj htri_23
        have hne_b2 : b₀₀ ≠ f 2 := G.ne_of_adj htri_b02
        have hne_b3 : b₀₀ ≠ f 3 := G.ne_of_adj htri_b03
        have hK'_card : K'.card = K.card + 3 := by
          have hb : b₀₀ ∉ insert (f 2) (insert (f 3) (K.image Subtype.val)) := by
            simp [hne_b2, hne_b3, hnot_img hb0_notU]
          have h2 : f 2 ∉ insert (f 3) (K.image Subtype.val) := by
            simp [hne_23, hnot_img hf2_notU]
          have h3 : f 3 ∉ K.image Subtype.val := hnot_img hf3_notU
          rw [Finset.card_insert_of_notMem hb, Finset.card_insert_of_notMem h2,
            Finset.card_insert_of_notMem h3, Finset.card_image_of_injective _ Subtype.coe_injective]
        have hK'_clq : G.IsClique (K' : Set V) := by
          intro a ha b hb hab
          simp only [K', Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
            Set.mem_image, Finset.mem_coe, Subtype.exists] at ha hb
          rcases ha with rfl | rfl | rfl | ⟨a', ha'U, ha'K, rfl⟩ <;>
            rcases hb with rfl | rfl | rfl | ⟨b', hb'U, hb'K, rfl⟩
          · exact (hab rfl).elim
          · exact htri_b02
          · exact htri_b03
          · exact hb'U.2.symm
          · exact htri_b02.symm
          · exact (hab rfl).elim
          · exact htri_23
          · exact (hb'U.1 2).symm
          · exact htri_b03.symm
          · exact htri_23.symm
          · exact (hab rfl).elim
          · exact (hb'U.1 3).symm
          · exact ha'U.2
          · exact ha'U.1 2
          · exact ha'U.1 3
          · exact hK_clq ha'K hb'K fun h ↦ hab (congrArg Subtype.val h)
        rw [← hK_card, ← hK'_card]
        exact hK'_clq.card_le_cliqueNum
      rw [cliqueNum_join, hHrest_ω]
      omega
    · have hH₁_ne_top : H₁.chromaticNumber ≠ ⊤ := ne_top_of_lt (by
        calc H₁.chromaticNumber ≤ (Fintype.card W₁ : ℕ∞) :=
          H₁.colorable_of_fintype.chromaticNumber_le
          _ < ⊤ := WithTop.coe_lt_top _)
      let c₁ : ℕ := H₁.chromaticNumber.toNat
      have hc₁_eq : H₁.chromaticNumber = c₁ := (ENat.natCast_toNat hH₁_ne_top).symm
      have hGU_col : (G.induce U_top).Colorable c₁ :=
        chromaticNumber_le_iff_colorable.mp (hH₁_χ.trans hc₁_eq.le)
      obtain ⟨colU⟩ := hGU_col
      obtain ⟨colR⟩ := hcol_rest
      let col : V → Fin c₁ ⊕ Fin 4 := fun v ↦
        if hv : v ∈ U_top then Sum.inl (colU ⟨v, hv⟩) else Sum.inr (colR ⟨v, hv⟩)
      have hG_col : G.Colorable (c₁ + 4) := by
        let e : Fin c₁ ⊕ Fin 4 ≃ Fin (c₁ + 4) := finSumFinEquiv
        refine ⟨Coloring.mk (fun v ↦ e (col v)) fun {a b} hab heq ↦ ?_⟩
        have hcol_ne := e.injective heq
        by_cases ha : a ∈ U_top <;> by_cases hb : b ∈ U_top
        · simp only [col, ha, hb, ↓reduceDIte, Sum.inl.injEq] at hcol_ne
          exact colU.valid (show (G.induce U_top).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab) hcol_ne
        · simp [col, ha, hb] at hcol_ne
        · simp [col, ha, hb] at hcol_ne
        · simp only [col, ha, hb, ↓reduceDIte, Sum.inr.injEq] at hcol_ne
          exact colR.valid (show (G.induce (U_topᶜ : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab) hcol_ne
      rw [chromaticNumber_join, hc₁_eq, hHrest_χ]
      exact hG_col.chromaticNumber_le.trans (by norm_cast)

end CaseC5PlusK1

end PaperLib.SimpleGraph
