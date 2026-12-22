module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic.Linarith

/-!
# Locally Sparse Graphs, Host-Induced Copies, and Relative Extremal Numbers

This module develops foundational definitions and basic API for locally sparse graphs, host-induced
subgraph copies, and relative extremal numbers in `SimpleGraph`:

1. **Locally sparse graphs (`SimpleGraph.IsLocallySparse`)**: permanence under parameter
   monotonicity, spanning subgraphs, injective homomorphisms, induced subgraphs, graph
   isomorphisms, edgeless graphs (`⊥`), edge thresholds (`1 < t`), and neighborhood /
   non-neighborhood sieving bounds.
2. **Biclique characterization**: `SimpleGraph.completeBipartiteGraph_free_iff_isLocallySparse`
   equates `K_{k, k}`-freeness (`1 ≤ k`) with `(1 / k ^ 2, k)`-local sparseness.
3. **Host-induced copies and relative extremal numbers (`SimpleGraph.HasHostInducedCopy`,
   `SimpleGraph.relativeExtremalNumber`, `SimpleGraph.inducedRelativeExtremalNumber`)**: subgraph
   and embedding transfer, and agreement of `(⊤ : SimpleGraph (Fin n)).relativeExtremalNumber` for
   `H.Free` with `SimpleGraph.extremalNumber n H`.
4. **Clique-cluster benchmark witnesses (`SimpleGraph.cliqueClusterGraph`)**: positive local
   sparseness and cycle-freeness witnesses together with `K_4` as a negative witness.

## Main declarations

- `SimpleGraph.IsLocallySparse`, `SimpleGraph.isLocallySparse_def`,
  `SimpleGraph.isLocallySparse_iff`, `SimpleGraph.ncard_adj_prod_eq_card_interedges`,
  `SimpleGraph.isLocallySparse_iff_card_interedges`,
  `SimpleGraph.IsLocallySparse.card_interedges_le`, `SimpleGraph.IsLocallySparse.mono_c`,
  `SimpleGraph.IsLocallySparse.mono_t`, `SimpleGraph.IsLocallySparse.mono`,
  `SimpleGraph.IsLocallySparse.of_hom_injective`, `SimpleGraph.IsLocallySparse.of_embedding`,
  `SimpleGraph.IsLocallySparse.induce`, `SimpleGraph.Iso.isLocallySparse_iff`,
  `SimpleGraph.isLocallySparse_bot`, `SimpleGraph.IsLocallySparse.eq_bot_of_le_one`,
  `SimpleGraph.IsLocallySparse.one_lt_of_adj`,
  `SimpleGraph.IsLocallySparse.card_lt_of_forall_many_neighbors`,
  `SimpleGraph.IsLocallySparse.card_lt_of_forall_few_nonNeighbors`,
  `SimpleGraph.IsLocallySparse.card_lt_of_disjoint_forall_few_nonNeighbors`.
- `SimpleGraph.completeBipartiteGraph_free_iff_isLocallySparse`.
- `SimpleGraph.HasHostInducedCopy`, `SimpleGraph.hasHostInducedCopy_def`,
  `SimpleGraph.hasHostInducedCopy_iff`, `SimpleGraph.hasHostInducedCopy_self`,
  `SimpleGraph.HasHostInducedCopy.mono_left`, `SimpleGraph.HasHostInducedCopy.of_induce`,
  `SimpleGraph.HasHostInducedCopy.of_embedding_left`, `SimpleGraph.Iso.hasHostInducedCopy_iff`,
  `SimpleGraph.relativeExtremalNumber`, `SimpleGraph.relativeExtremalNumber_def`,
  `SimpleGraph.inducedRelativeExtremalNumber`, `SimpleGraph.inducedRelativeExtremalNumber_def`,
  `SimpleGraph.relativeExtremalNumber_le_iff`,
  `SimpleGraph.inducedRelativeExtremalNumber_le_iff`,
  `SimpleGraph.card_edgeFinset_le_relativeExtremalNumber`,
  `SimpleGraph.card_edgeFinset_le_inducedRelativeExtremalNumber`,
  `SimpleGraph.relativeExtremalNumber_top_free_eq_extremalNumber`.
- `SimpleGraph.cliqueClusterGraph`, `SimpleGraph.instDecidableRelCliqueClusterGraphAdj`,
  `SimpleGraph.cliqueClusterGraph_adj`, `SimpleGraph.isLocallySparse_cliqueClusterGraph`,
  `SimpleGraph.not_isIndContained_cycleGraph_cliqueClusterGraph`,
  `SimpleGraph.not_isLocallySparse_top_fin_four`.

## References

* Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, Shumin Sun, *Induced even cycles in locally
  sparse graphs*, arXiv:2411.12659 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Locally Sparse Graphs, Permanence, and Neighborhood Sieving -/

section LocallySparse

/-- A simple graph `G` on `V` is `(c, t)`-locally sparse (`G.IsLocallySparse c t`) if every pair of
finite vertex subsets `A, B ⊆ V` with `t ≤ #A` and `t ≤ #B` spans at most `(1 - c) * #A * #B`
ordered adjacent pairs `(a, b) ∈ A × B`. -/
def IsLocallySparse {V : Type*} (G : SimpleGraph V) (c t : ℝ) : Prop :=
  ∀ A B : Finset V, t ≤ (#A : ℝ) → t ≤ (#B : ℝ) →
    ({p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}.ncard : ℝ) ≤ (1 - c) * (#A : ℝ) * (#B : ℝ)

/-- Definitional expansion of `SimpleGraph.IsLocallySparse`. -/
theorem isLocallySparse_def {V : Type*} (G : SimpleGraph V) (c t : ℝ) :
    G.IsLocallySparse c t ↔
      ∀ A B : Finset V, t ≤ (#A : ℝ) → t ≤ (#B : ℝ) →
        ({p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}.ncard : ℝ) ≤
          (1 - c) * (#A : ℝ) * (#B : ℝ) :=
  Iff.rfl

@[simp, grind =]
theorem isLocallySparse_iff {V : Type*} {G : SimpleGraph V} {c t : ℝ} :
    G.IsLocallySparse c t ↔
      ∀ A B : Finset V, t ≤ (#A : ℝ) → t ≤ (#B : ℝ) →
        ({p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}.ncard : ℝ) ≤
          (1 - c) * (#A : ℝ) * (#B : ℝ) :=
  Iff.rfl

/-- For finite vertex subsets `A` and `B`, the `Set.ncard` of ordered `G`-adjacent pairs in
`A × B` equals `#(G.interedges A B)`. -/
theorem ncard_adj_prod_eq_card_interedges {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    {p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}.ncard = #(G.interedges A B) := by
  have hset : {p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2} =
      (G.interedges A B : Set (V × V)) := by
    ext p
    simp [G.mem_interedges_iff]
  rw [hset, Set.ncard_coe_finset]

/-- Characterization of `G.IsLocallySparse c t` in terms of `#(G.interedges A B)` when `G.Adj` is
decidable. -/
theorem isLocallySparse_iff_card_interedges {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {c t : ℝ} :
    G.IsLocallySparse c t ↔
      ∀ A B : Finset V, t ≤ (#A : ℝ) → t ≤ (#B : ℝ) →
        (#(G.interedges A B) : ℝ) ≤ (1 - c) * (#A : ℝ) * (#B : ℝ) := by
  simp_rw [isLocallySparse_def, ncard_adj_prod_eq_card_interedges]

/-- In a `(c, t)`-locally sparse graph `G`, any two finsets `A, B` of size at least `t` span at
most `(1 - c) * #A * #B` ordered interedges. -/
theorem IsLocallySparse.card_interedges_le {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {c t : ℝ} (h : G.IsLocallySparse c t) {A B : Finset V}
    (hA : t ≤ (#A : ℝ)) (hB : t ≤ (#B : ℝ)) :
    (#(G.interedges A B) : ℝ) ≤ (1 - c) * (#A : ℝ) * (#B : ℝ) :=
  isLocallySparse_iff_card_interedges.mp h A B hA hB

private lemma adj_prod_finite {V : Type*} (G : SimpleGraph V) (A B : Finset V) :
    {p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}.Finite :=
  ((A ×ˢ B : Finset (V × V)).finite_toSet).subset fun _ hp ↦
    mem_coe.mpr (mem_product.mpr ⟨hp.1, hp.2.1⟩)

/-- Local sparseness is antitone in the non-edge density parameter `c`: if `c₁ ≤ c₂` and `G` is
`(c₂, t)`-locally sparse, then `G` is `(c₁, t)`-locally sparse. -/
theorem IsLocallySparse.mono_c {V : Type*} {G : SimpleGraph V} {c₁ c₂ t : ℝ}
    (hc : c₁ ≤ c₂) (h : G.IsLocallySparse c₂ t) : G.IsLocallySparse c₁ t := by
  rw [isLocallySparse_iff] at h ⊢
  exact fun A B hA hB ↦ (h A B hA hB).trans <| by gcongr

/-- Local sparseness is monotone in the subset size threshold `t`: if `t₁ ≤ t₂` and `G` is
`(c, t₁)`-locally sparse, then `G` is `(c, t₂)`-locally sparse. -/
theorem IsLocallySparse.mono_t {V : Type*} {G : SimpleGraph V} {c t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) (h : G.IsLocallySparse c t₁) : G.IsLocallySparse c t₂ := by
  rw [isLocallySparse_iff] at h ⊢
  exact fun A B hA hB ↦ h A B (ht.trans hA) (ht.trans hB)

/-- Every spanning subgraph `H ≤ G` of a `(c, t)`-locally sparse graph `G` is `(c, t)`-locally
sparse. -/
theorem IsLocallySparse.mono {V : Type*} {G H : SimpleGraph V} {c t : ℝ}
    (hle : H ≤ G) (h : G.IsLocallySparse c t) : H.IsLocallySparse c t := by
  rw [isLocallySparse_iff] at h ⊢
  intro A B hA hB
  refine (Nat.cast_le.mpr ?_).trans (h A B hA hB)
  exact Set.ncard_le_ncard (fun p hp ↦ ⟨hp.1, hp.2.1, hle hp.2.2⟩) (adj_prod_finite G A B)

/-- Local sparseness pulls back along any injective graph homomorphism `f : H →g G`. -/
theorem IsLocallySparse.of_hom_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {c t : ℝ} (h : G.IsLocallySparse c t) (f : H →g G) (hf : Function.Injective f) :
    H.IsLocallySparse c t := by
  rw [isLocallySparse_iff] at h ⊢
  intro A B hA hB
  let emb : W ↪ V := ⟨f, hf⟩
  let A' : Finset V := A.map emb
  let B' : Finset V := B.map emb
  have hA' : (#A' : ℝ) = (#A : ℝ) := by simp [A']
  have hB' : (#B' : ℝ) = (#B : ℝ) := by simp [B']
  have hle : {p : W × W | p.1 ∈ A ∧ p.2 ∈ B ∧ H.Adj p.1 p.2}.ncard ≤
      {q : V × V | q.1 ∈ A' ∧ q.2 ∈ B' ∧ G.Adj q.1 q.2}.ncard := by
    rw [← Set.ncard_image_of_injective _ (hf.prodMap hf)]
    refine Set.ncard_le_ncard ?_ (adj_prod_finite G A' B')
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb, hadj⟩, rfl⟩
    exact ⟨mem_map_of_mem emb ha, mem_map_of_mem emb hb, f.map_adj hadj⟩
  calc
    ({p : W × W | p.1 ∈ A ∧ p.2 ∈ B ∧ H.Adj p.1 p.2}.ncard : ℝ)
      ≤ ({q : V × V | q.1 ∈ A' ∧ q.2 ∈ B' ∧ G.Adj q.1 q.2}.ncard : ℝ) := Nat.cast_le.mpr hle
    _ ≤ (1 - c) * (#A' : ℝ) * (#B' : ℝ) := h A' B' (hA' ▸ hA) (hB' ▸ hB)
    _ = (1 - c) * (#A : ℝ) * (#B : ℝ) := by rw [hA', hB']

/-- Local sparseness pulls back along any induced graph embedding `f : H ↪g G`. -/
theorem IsLocallySparse.of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {c t : ℝ} (h : G.IsLocallySparse c t) (f : H ↪g G) : H.IsLocallySparse c t :=
  h.of_hom_injective f.toHom f.injective

/-- Every induced subgraph `G.induce s` of a `(c, t)`-locally sparse graph `G` is `(c, t)`-locally
sparse. -/
theorem IsLocallySparse.induce {V : Type*} {G : SimpleGraph V} {c t : ℝ}
    (h : G.IsLocallySparse c t) (s : Set V) : (G.induce s).IsLocallySparse c t :=
  h.of_embedding (Embedding.induce s)

/-- Graph isomorphisms preserve `(c, t)`-local sparseness. -/
theorem Iso.isLocallySparse_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {c t : ℝ} : G.IsLocallySparse c t ↔ H.IsLocallySparse c t :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- For `c ≤ 1`, the edgeless graph `⊥` on `V` is `(c, t)`-locally sparse for every `t : ℝ`. -/
theorem isLocallySparse_bot {V : Type*} {c t : ℝ} (hc : c ≤ 1) :
    (⊥ : SimpleGraph V).IsLocallySparse c t := by
  rw [isLocallySparse_iff]
  intro A B _ _
  have hc' : 0 ≤ 1 - c := sub_nonneg.mpr hc
  simpa using mul_nonneg (mul_nonneg hc' (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- Any `(c, t)`-locally sparse graph with `0 < c` and `t ≤ 1` is edgeless (`G = ⊥`). -/
theorem IsLocallySparse.eq_bot_of_le_one {V : Type*} {G : SimpleGraph V} {c t : ℝ}
    (h : G.IsLocallySparse c t) (hc : 0 < c) (ht : t ≤ 1) : G = ⊥ := by
  rw [isLocallySparse_iff] at h
  ext u v
  simp only [bot_adj, iff_false]
  intro hadj
  have h1 := h {u} {v} (by simpa using ht) (by simpa using ht)
  have hset : {p : V × V | p.1 ∈ ({u} : Finset V) ∧ p.2 ∈ ({v} : Finset V) ∧ G.Adj p.1 p.2} =
      {(u, v)} := by
    ext ⟨a, b⟩
    simpa [Prod.ext_iff] using fun ha hb ↦ ha ▸ hb ▸ hadj
  rw [hset, Set.ncard_singleton] at h1
  simp only [card_singleton, Nat.cast_one, mul_one] at h1
  linarith

/-- If a `(c, t)`-locally sparse graph with `0 < c` has at least one edge `G.Adj u v`, then
`1 < t`. -/
theorem IsLocallySparse.one_lt_of_adj {V : Type*} {G : SimpleGraph V} {c t : ℝ} {u v : V}
    (h : G.IsLocallySparse c t) (hc : 0 < c) (hadj : G.Adj u v) : 1 < t := by
  by_contra! ht
  exact absurd (h.eq_bot_of_le_one hc ht ▸ hadj) (by simp)

private lemma card_interedges_eq_sum_filter_adj {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    #(G.interedges A B) = ∑ a ∈ A, #(B.filter (G.Adj a)) := by
  simp_rw [interedges_def, card_filter, sum_product]

/-- Neighborhood sieving bound: in a `(c, t)`-locally sparse graph `G` with `0 < t`, if `W` has
size `t ≤ #W` and every `z ∈ Z` has strictly more than `(1 - c) * #W` neighbors in `W`, then
`#Z < t`. -/
theorem IsLocallySparse.card_lt_of_forall_many_neighbors {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {c t : ℝ} (h : G.IsLocallySparse c t) {W Z : Finset V}
    (htW : t ≤ (#W : ℝ)) (ht0 : 0 < t)
    (hZ : ∀ z ∈ Z, (1 - c) * (#W : ℝ) < (#(W.filter (G.Adj z)) : ℝ)) :
    (#Z : ℝ) < t := by
  by_contra! htZ
  have hZpos : 0 < #Z := Nat.cast_pos.mp (ht0.trans_le htZ)
  have hsum : ∑ _z ∈ Z, ((1 - c) * (#W : ℝ)) < ∑ z ∈ Z, (#(W.filter (G.Adj z)) : ℝ) :=
    sum_lt_sum_of_nonempty (card_pos.mp hZpos) hZ
  have hinter : (#(G.interedges Z W) : ℝ) = ∑ z ∈ Z, (#(W.filter (G.Adj z)) : ℝ) := by
    rw [card_interedges_eq_sum_filter_adj, Nat.cast_sum]
  have hle := h.card_interedges_le htZ htW
  simp only [sum_const, nsmul_eq_mul] at hsum
  linarith

/-- Non-neighborhood sieving bound (general `Z` and `W`, accounting for the diagonal `w = z`): in
a `(c, t)`-locally sparse graph `G` with `0 < c` and `0 < t`, if `t ≤ #W`, `2 / c ≤ #W`, and every
`z ∈ Z` has strictly fewer than `(c / 2) * #W` non-neighbors `w ≠ z` in `W`, then `#Z < t`. -/
theorem IsLocallySparse.card_lt_of_forall_few_nonNeighbors {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c t : ℝ} (h : G.IsLocallySparse c t) (hc : 0 < c)
    (ht : 0 < t) {W Z : Finset V} (htW : t ≤ (#W : ℝ)) (hcW : 2 / c ≤ (#W : ℝ))
    (hZ : ∀ z ∈ Z, (#(W.filter fun w ↦ w ≠ z ∧ ¬ G.Adj z w) : ℝ) < (c / 2) * (#W : ℝ)) :
    (#Z : ℝ) < t := by
  refine h.card_lt_of_forall_many_neighbors htW ht fun z hz ↦ ?_
  have hcW' : 1 ≤ (c / 2) * (#W : ℝ) := by
    have h2 : 2 ≤ (#W : ℝ) * c := (div_le_iff₀ hc).mp hcW
    linarith
  have hsub : W ⊆ (W.filter (G.Adj z) ∪ W.filter fun w ↦ w ≠ z ∧ ¬ G.Adj z w) ∪ {z} := by
    intro w hw
    simp only [mem_union, mem_filter, mem_singleton]
    by_cases hadj : G.Adj z w
    · exact Or.inl (Or.inl ⟨hw, hadj⟩)
    · by_cases hwz : w = z
      · exact Or.inr hwz
      · exact Or.inl (Or.inr ⟨hw, hwz, hadj⟩)
  have hcard : #W ≤ #(W.filter (G.Adj z)) + #(W.filter fun w ↦ w ≠ z ∧ ¬ G.Adj z w) + 1 := by
    calc
      #W ≤ #((W.filter (G.Adj z) ∪ W.filter fun w ↦ w ≠ z ∧ ¬ G.Adj z w) ∪ {z}) :=
        card_le_card hsub
      _ ≤ #(W.filter (G.Adj z) ∪ W.filter fun w ↦ w ≠ z ∧ ¬ G.Adj z w) + #({z} : Finset V) :=
        card_union_le _ _
      _ ≤ #(W.filter (G.Adj z)) + #(W.filter fun w ↦ w ≠ z ∧ ¬ G.Adj z w) + 1 := by
        rw [card_singleton]
        gcongr
        exact card_union_le _ _
  have hcardR :
      (#W : ℝ) ≤ (#(W.filter (G.Adj z)) : ℝ) +
        (#(W.filter fun w ↦ w ≠ z ∧ ¬ G.Adj z w) : ℝ) + 1 := by
    exact_mod_cast hcard
  have hZz := hZ z hz
  linarith

/-- Non-neighborhood sieving bound for `¬ G.Adj z w` (in particular when `Z` and `W` are disjoint
so `{w ∈ W | ¬ G.Adj z w}` is the exact non-neighborhood of `z` in `W`): in a `(c, t)`-locally
sparse graph `G` with `0 < t`, if `t ≤ #W` and every `z ∈ Z` satisfies
`#(W.filter fun w ↦ ¬ G.Adj z w) < c * #W`, then `#Z < t`. -/
theorem IsLocallySparse.card_lt_of_disjoint_forall_few_nonNeighbors {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {c t : ℝ} (h : G.IsLocallySparse c t) (ht : 0 < t)
    {W Z : Finset V} (htW : t ≤ (#W : ℝ))
    (hZ : ∀ z ∈ Z, (#(W.filter fun w ↦ ¬ G.Adj z w) : ℝ) < c * (#W : ℝ)) :
    (#Z : ℝ) < t := by
  refine h.card_lt_of_forall_many_neighbors htW ht fun z hz ↦ ?_
  have hpartNat : #(W.filter (G.Adj z)) + #(W.filter fun w ↦ ¬ G.Adj z w) = #W := by
    classical
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁),
      filter_union_filter_not_eq]
  have hpart : (#(W.filter (G.Adj z)) : ℝ) + (#(W.filter fun w ↦ ¬ G.Adj z w) : ℝ) = (#W : ℝ) := by
    exact_mod_cast hpartNat
  have hZz := hZ z hz
  linarith

end LocallySparse

/-! ### 2. Biclique Characterization of Local Sparseness -/

section Biclique

private lemma card_powersetCard_filter_mem {V : Type*} [DecidableEq V] {A : Finset V} {a : V}
    (ha : a ∈ A) {k : ℕ} (hk : 1 ≤ k) :
    #((A.powersetCard k).filter (a ∈ ·)) = (#A - 1).choose (k - 1) := by
  rw [← card_erase_of_mem ha, ← card_powersetCard (k - 1) (A.erase a)]
  refine card_bij (fun A' _ ↦ A'.erase a) ?_ ?_ ?_
  · intro A' hA'
    rw [mem_filter, mem_powersetCard] at hA'
    rw [mem_powersetCard]
    exact ⟨erase_subset_erase a hA'.1.1, by rw [card_erase_of_mem hA'.2, hA'.1.2]⟩
  · intro A₁ hA₁ A₂ hA₂ heq
    rw [mem_filter] at hA₁ hA₂
    rw [← insert_erase hA₁.2, ← insert_erase hA₂.2, heq]
  · intro S hS
    rw [mem_powersetCard] at hS
    have haS : a ∉ S := fun h ↦ notMem_erase a A (hS.1 h)
    refine ⟨insert a S, ?_, erase_insert haS⟩
    rw [mem_filter, mem_powersetCard]
    refine ⟨⟨insert_subset ha (hS.1.trans (erase_subset a A)), ?_⟩, mem_insert_self a S⟩
    rw [card_insert_of_notMem haS, hS.2]
    omega

/-- A simple graph `G` is `K_{k, k}`-free (`1 ≤ k`) if and only if `G` is
`(1 / k ^ 2, k)`-locally sparse. -/
theorem completeBipartiteGraph_free_iff_isLocallySparse {V : Type*} {k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph V) :
    (completeBipartiteGraph (Fin k) (Fin k)).Free G ↔
      G.IsLocallySparse (1 / (k : ℝ) ^ 2) (k : ℝ) := by
  classical
  rw [isLocallySparse_iff_card_interedges]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hksq_pos : 0 < (k : ℝ) ^ 2 := by positivity
  constructor
  · intro hfree A B hA hB
    have hkA : k ≤ #A := Nat.cast_le.mp hA
    have hkB : k ≤ #B := Nat.cast_le.mp hB
    have hk2 : 1 ≤ k ^ 2 := by nlinarith
    have hsub_bound : ∀ A' ∈ A.powersetCard k, ∀ B' ∈ B.powersetCard k,
        #(G.interedges A' B') ≤ k ^ 2 - 1 := by
      intro A' hA' B' hB'
      rw [mem_powersetCard] at hA' hB'
      have hprod_card : #(A' ×ˢ B') = k ^ 2 := by
        rw [card_product, hA'.2, hB'.2, sq]
      by_contra! hgt
      have hle : #(G.interedges A' B') ≤ k ^ 2 :=
        (G.card_interedges_le_mul A' B').trans_eq (by rw [hA'.2, hB'.2, sq])
      have heq : #(G.interedges A' B') = #(A' ×ˢ B') := by omega
      have hfull : G.interedges A' B' = A' ×ˢ B' :=
        eq_of_subset_of_card_le (filter_subset _ _) heq.ge
      refine hfree (completeBipartiteGraph_isContained_iff.mpr ⟨A', B', ?_, ?_, ?_⟩)
      · simpa using hA'.2
      · simpa using hB'.2
      · intro a ha b hb
        have hmem : (a, b) ∈ G.interedges A' B' := by
          rw [hfull, mem_product]
          exact ⟨ha, hb⟩
        exact (G.mk_mem_interedges_iff.mp hmem).2.2
    let PA := A.powersetCard k
    let PB := B.powersetCard k
    have hsum_le : ∑ Q ∈ PA ×ˢ PB, #(G.interedges Q.1 Q.2) ≤
        (#A).choose k * (#B).choose k * (k ^ 2 - 1) := by
      calc
        ∑ Q ∈ PA ×ˢ PB, #(G.interedges Q.1 Q.2)
          ≤ ∑ _Q ∈ PA ×ˢ PB, (k ^ 2 - 1) :=
            sum_le_sum fun Q hQ ↦ hsub_bound Q.1 (mem_product.mp hQ).1 Q.2 (mem_product.mp hQ).2
        _ = #(PA ×ˢ PB) * (k ^ 2 - 1) := by rw [sum_const, smul_eq_mul]
        _ = (#A).choose k * (#B).choose k * (k ^ 2 - 1) := by
            rw [card_product, card_powersetCard, card_powersetCard]
    have hsum_eq : ∑ Q ∈ PA ×ˢ PB, #(G.interedges Q.1 Q.2) =
        #(G.interedges A B) * ((#A - 1).choose (k - 1) * (#B - 1).choose (k - 1)) := by
      have hpoint : ∀ Q ∈ PA ×ˢ PB,
          #(G.interedges Q.1 Q.2) =
            ∑ p ∈ G.interedges A B, if p.1 ∈ Q.1 ∧ p.2 ∈ Q.2 then 1 else 0 := by
        intro Q hQ
        rcases mem_product.mp hQ with ⟨hQ1, hQ2⟩
        rw [mem_powersetCard] at hQ1 hQ2
        rw [← card_filter]
        congr 1
        ext p
        simp only [G.mem_interedges_iff, mem_filter]
        exact ⟨fun hp ↦ ⟨⟨hQ1.1 hp.1, hQ2.1 hp.2.1, hp.2.2⟩, hp.1, hp.2.1⟩,
          fun hp ↦ ⟨hp.2.1, hp.2.2, hp.1.2.2⟩⟩
      rw [sum_congr rfl hpoint, sum_comm]
      have hp_fiber : ∀ p ∈ G.interedges A B,
          (∑ Q ∈ PA ×ˢ PB, if p.1 ∈ Q.1 ∧ p.2 ∈ Q.2 then 1 else 0) =
            (#A - 1).choose (k - 1) * (#B - 1).choose (k - 1) := by
        intro p hp
        rcases G.mem_interedges_iff.mp hp with ⟨hpA, hpB, -⟩
        rw [← card_filter]
        have hprod_filt :
            (PA ×ˢ PB).filter (fun Q ↦ p.1 ∈ Q.1 ∧ p.2 ∈ Q.2) =
              PA.filter (p.1 ∈ ·) ×ˢ PB.filter (p.2 ∈ ·) := by
          ext Q
          simp [mem_product, mem_filter]
          tauto
        rw [hprod_filt, card_product, card_powersetCard_filter_mem hpA hk,
          card_powersetCard_filter_mem hpB hk]
      rw [sum_congr rfl hp_fiber, sum_const, smul_eq_mul]
    rw [hsum_eq] at hsum_le
    have habsA : (#A).choose k * k = #A * (#A - 1).choose (k - 1) := by
      have h1 := (Nat.add_one_mul_choose_eq (#A - 1) (k - 1)).symm
      rwa [show #A - 1 + 1 = #A by omega, show k - 1 + 1 = k by omega] at h1
    have habsB : (#B).choose k * k = #B * (#B - 1).choose (k - 1) := by
      have h1 := (Nat.add_one_mul_choose_eq (#B - 1) (k - 1)).symm
      rwa [show #B - 1 + 1 = #B by omega, show k - 1 + 1 = k by omega] at h1
    let M := (#A - 1).choose (k - 1) * (#B - 1).choose (k - 1)
    have hM_pos : 0 < M :=
      mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
    have hmul_nat : (k ^ 2 * #(G.interedges A B)) * M ≤ ((k ^ 2 - 1) * #A * #B) * M := by
      calc
        (k ^ 2 * #(G.interedges A B)) * M
          = k * k * (#(G.interedges A B) * M) := by ring
        _ ≤ k * k * ((#A).choose k * (#B).choose k * (k ^ 2 - 1)) :=
            Nat.mul_le_mul_left (k * k) hsum_le
        _ = ((#A).choose k * k) * ((#B).choose k * k) * (k ^ 2 - 1) := by ring
        _ = (#A * (#A - 1).choose (k - 1)) * (#B * (#B - 1).choose (k - 1)) * (k ^ 2 - 1) := by
            rw [habsA, habsB]
        _ = ((k ^ 2 - 1) * #A * #B) * M := by dsimp [M]; ring
    have hnat : k ^ 2 * #(G.interedges A B) ≤ (k ^ 2 - 1) * #A * #B :=
      Nat.le_of_mul_le_mul_right hmul_nat hM_pos
    have hreal : (k : ℝ) ^ 2 * (#(G.interedges A B) : ℝ) ≤
        ((k : ℝ) ^ 2 - 1) * (#A : ℝ) * (#B : ℝ) := by
      have hcast : (((k ^ 2 - 1 : ℕ) : ℝ)) = (k : ℝ) ^ 2 - 1 := by
        rw [Nat.cast_sub hk2, Nat.cast_pow, Nat.cast_one]
      have hnatR : ((k ^ 2 * #(G.interedges A B) : ℕ) : ℝ) ≤
          (((k ^ 2 - 1) * #A * #B : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      simpa [Nat.cast_mul, Nat.cast_pow, hcast] using hnatR
    have hksq_cancel : (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ) ^ 2) = (k : ℝ) ^ 2 - 1 := by
      rw [one_div, mul_sub, mul_one, mul_inv_cancel₀ hksq_pos.ne']
    have hgoal : (k : ℝ) ^ 2 * (#(G.interedges A B) : ℝ) ≤
        (k : ℝ) ^ 2 * ((1 - 1 / (k : ℝ) ^ 2) * (#A : ℝ) * (#B : ℝ)) := by
      have hid : (k : ℝ) ^ 2 * ((1 - 1 / (k : ℝ) ^ 2) * (#A : ℝ) * (#B : ℝ)) =
          ((k : ℝ) ^ 2 - 1) * (#A : ℝ) * (#B : ℝ) := by
        calc
          (k : ℝ) ^ 2 * ((1 - 1 / (k : ℝ) ^ 2) * (#A : ℝ) * (#B : ℝ))
            = ((k : ℝ) ^ 2 * (1 - 1 / (k : ℝ) ^ 2)) * (#A : ℝ) * (#B : ℝ) := by ring
          _ = ((k : ℝ) ^ 2 - 1) * (#A : ℝ) * (#B : ℝ) := by rw [hksq_cancel]
      linarith
    exact le_of_mul_le_mul_left hgoal hksq_pos
  · intro hsparse hcopy
    obtain ⟨A, B, hA, hB, hab⟩ := completeBipartiteGraph_isContained_iff.mp hcopy
    rw [Fintype.card_fin] at hA hB
    have hfull : G.interedges A B = A ×ˢ B := by
      rw [interedges_def, filter_true_of_mem]
      intro p hp
      rcases mem_product.mp hp with ⟨hp1, hp2⟩
      exact hab hp1 hp2
    have hinter : (#(G.interedges A B) : ℝ) = (k : ℝ) ^ 2 := by
      rw [hfull, card_product, hA, hB]
      push_cast
      ring
    have hbound := hsparse A B (by simp [hA]) (by simp [hB])
    rw [hinter, hA, hB] at hbound
    have hid : (1 - 1 / (k : ℝ) ^ 2) * (k : ℝ) * (k : ℝ) = (k : ℝ) ^ 2 - 1 := by
      calc
        (1 - 1 / (k : ℝ) ^ 2) * (k : ℝ) * (k : ℝ)
          = (1 - ((k : ℝ) ^ 2)⁻¹) * (k : ℝ) ^ 2 := by rw [one_div]; ring
        _ = (k : ℝ) ^ 2 - 1 := by rw [sub_mul, one_mul, inv_mul_cancel₀ hksq_pos.ne']
    linarith

end Biclique

/-! ### 3. Host-Induced Copies and Relative Extremal Numbers -/

section HostInducedAndExtremal

/-- Given simple graphs `G` and `Γ` on `V` and a pattern graph `H` on `W`,
`HasHostInducedCopy H G Γ` asserts the existence of an induced embedding `f : H ↪g Γ` into the host
`Γ` that also maps every edge of `H` to an edge of `G`. -/
def HasHostInducedCopy {W V : Type*} (H : SimpleGraph W) (G Γ : SimpleGraph V) : Prop :=
  ∃ f : H ↪g Γ, ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (f u) (f v)

/-- Definitional expansion of `SimpleGraph.HasHostInducedCopy`. -/
theorem hasHostInducedCopy_def {W V : Type*} (H : SimpleGraph W) (G Γ : SimpleGraph V) :
    HasHostInducedCopy H G Γ ↔ ∃ f : H ↪g Γ, ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (f u) (f v) :=
  Iff.rfl

@[simp, grind =]
theorem hasHostInducedCopy_iff {W V : Type*} {H : SimpleGraph W} {G Γ : SimpleGraph V} :
    HasHostInducedCopy H G Γ ↔ ∃ f : H ↪g Γ, ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (f u) (f v) :=
  Iff.rfl

/-- When `G = Γ`, a `Γ`-induced copy of `H` in `Γ` is simply an induced copy `H ⊴ Γ`. -/
@[simp high]
theorem hasHostInducedCopy_self {W V : Type*} {H : SimpleGraph W} {Γ : SimpleGraph V} :
    HasHostInducedCopy H Γ Γ ↔ H ⊴ Γ := by
  rw [hasHostInducedCopy_iff]
  exact ⟨fun ⟨f, _⟩ ↦ ⟨f⟩, fun ⟨f⟩ ↦ ⟨f, fun _ _ hadj ↦ f.map_rel_iff.mpr hadj⟩⟩

/-- `HasHostInducedCopy H G Γ` is monotone in the spanning subgraph `G`. -/
theorem HasHostInducedCopy.mono_left {W V : Type*} {H : SimpleGraph W}
    {G₁ G₂ Γ : SimpleGraph V} (hle : G₁ ≤ G₂) (h : HasHostInducedCopy H G₁ Γ) :
    HasHostInducedCopy H G₂ Γ := by
  rw [hasHostInducedCopy_iff] at h ⊢
  rcases h with ⟨f, hf⟩
  exact ⟨f, fun _ _ hadj ↦ hle (hf hadj)⟩

/-- A host-induced copy inside simultaneously induced subgraphs `(G.induce s, Γ.induce s)` lifts to
a host-induced copy in `(G, Γ)`. -/
theorem HasHostInducedCopy.of_induce {W V : Type*} {H : SimpleGraph W} {G Γ : SimpleGraph V}
    {s : Set V} (h : HasHostInducedCopy H (G.induce s) (Γ.induce s)) :
    HasHostInducedCopy H G Γ := by
  rw [hasHostInducedCopy_iff] at h ⊢
  rcases h with ⟨f, hf⟩
  exact ⟨(Embedding.induce s).comp f, fun _ _ hadj ↦ hf hadj⟩

/-- Pulling back a host-induced copy along an induced embedding `i : H₁ ↪g H₂` of the pattern
graph. -/
theorem HasHostInducedCopy.of_embedding_left {W₁ W₂ V : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {G Γ : SimpleGraph V} (i : H₁ ↪g H₂)
    (h : HasHostInducedCopy H₂ G Γ) : HasHostInducedCopy H₁ G Γ := by
  rw [hasHostInducedCopy_iff] at h ⊢
  rcases h with ⟨f, hf⟩
  exact ⟨f.comp i, fun _ _ hadj ↦ hf (i.map_rel_iff.mpr hadj)⟩

/-- Isomorphic pattern graphs `H₁ ≃g H₂` have the same host-induced copies in `(G, Γ)`. -/
theorem Iso.hasHostInducedCopy_iff {W₁ W₂ V : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) {G Γ : SimpleGraph V} :
    HasHostInducedCopy H₁ G Γ ↔ HasHostInducedCopy H₂ G Γ :=
  ⟨fun h ↦ h.of_embedding_left e.symm.toEmbedding, fun h ↦ h.of_embedding_left e.toEmbedding⟩

/-- The relative extremal number `Γ.relativeExtremalNumber P` of a finite host graph `Γ` on `V` and
a graph property `P` is the maximum number of edges `#G.edgeFinset` among all spanning subgraphs
`G ≤ Γ` satisfying `P G` (or `0` if none exist). -/
noncomputable def relativeExtremalNumber {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    (P : SimpleGraph V → Prop) : ℕ := by
  classical exact (Finset.univ.filter fun G : SimpleGraph V ↦ G ≤ Γ ∧ P G).sup fun G ↦ #G.edgeFinset

/-- Definitional expansion of `SimpleGraph.relativeExtremalNumber`. -/
theorem relativeExtremalNumber_def {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    (P : SimpleGraph V → Prop) :
    Γ.relativeExtremalNumber P = by
      classical
      exact (Finset.univ.filter fun G : SimpleGraph V ↦ G ≤ Γ ∧ P G).sup fun G ↦ #G.edgeFinset := by
  rfl

/-- The induced relative extremal number `Γ.inducedRelativeExtremalNumber H` is the maximum number
of edges in a spanning subgraph `G ≤ Γ` containing no induced copy of `H` (`¬ (H ⊴ G)`). -/
noncomputable def inducedRelativeExtremalNumber {V W : Type*} [Fintype V] (Γ : SimpleGraph V)
    (H : SimpleGraph W) : ℕ :=
  Γ.relativeExtremalNumber fun G ↦ ¬ (H ⊴ G)

/-- Definitional expansion of `SimpleGraph.inducedRelativeExtremalNumber`. -/
theorem inducedRelativeExtremalNumber_def {V W : Type*} [Fintype V] (Γ : SimpleGraph V)
    (H : SimpleGraph W) :
    Γ.inducedRelativeExtremalNumber H = Γ.relativeExtremalNumber fun G ↦ ¬ (H ⊴ G) := by
  rfl

/-- `Γ.relativeExtremalNumber P ≤ m` if and only if every spanning subgraph `G ≤ Γ` satisfying `P G`
has at most `m` edges. -/
theorem relativeExtremalNumber_le_iff {V : Type*} [Fintype V] {Γ : SimpleGraph V}
    {P : SimpleGraph V → Prop} {m : ℕ} :
    Γ.relativeExtremalNumber P ≤ m ↔
      ∀ ⦃G : SimpleGraph V⦄ [DecidableRel G.Adj], G ≤ Γ → P G → #G.edgeFinset ≤ m := by
  classical
  rw [relativeExtremalNumber_def, Finset.sup_le_iff]
  simp only [mem_filter, mem_univ, true_and, and_imp]
  exact ⟨fun h G _ hle hP ↦ by convert h G hle hP,
    fun h G hle hP ↦ by convert @h G (Classical.decRel G.Adj) hle hP⟩

/-- `Γ.inducedRelativeExtremalNumber H ≤ m` if and only if every spanning subgraph `G ≤ Γ` with
`¬ (H ⊴ G)` has at most `m` edges. -/
theorem inducedRelativeExtremalNumber_le_iff {V W : Type*} [Fintype V] {Γ : SimpleGraph V}
    {H : SimpleGraph W} {m : ℕ} :
    Γ.inducedRelativeExtremalNumber H ≤ m ↔
      ∀ ⦃G : SimpleGraph V⦄ [DecidableRel G.Adj], G ≤ Γ → ¬ (H ⊴ G) → #G.edgeFinset ≤ m := by
  rw [inducedRelativeExtremalNumber_def]
  exact relativeExtremalNumber_le_iff

/-- Every spanning subgraph `G ≤ Γ` satisfying `P G` has at most `Γ.relativeExtremalNumber P`
edges. -/
theorem card_edgeFinset_le_relativeExtremalNumber {V : Type*} [Fintype V] {Γ G : SimpleGraph V}
    [DecidableRel G.Adj] {P : SimpleGraph V → Prop} (hle : G ≤ Γ) (hP : P G) :
    #G.edgeFinset ≤ Γ.relativeExtremalNumber P :=
  relativeExtremalNumber_le_iff.mp le_rfl hle hP

/-- Every spanning subgraph `G ≤ Γ` with no induced copy of `H` has at most
`Γ.inducedRelativeExtremalNumber H` edges. -/
theorem card_edgeFinset_le_inducedRelativeExtremalNumber {V W : Type*} [Fintype V]
    {Γ G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}
    (hle : G ≤ Γ) (hH : ¬ (H ⊴ G)) :
    #G.edgeFinset ≤ Γ.inducedRelativeExtremalNumber H :=
  card_edgeFinset_le_relativeExtremalNumber hle hH

/-- On the complete host graph `⊤ : SimpleGraph (Fin n)`, the relative extremal number for `H.Free`
coincides with the classical Turán extremal number `extremalNumber n H`. -/
theorem relativeExtremalNumber_top_free_eq_extremalNumber {n : ℕ} {W : Type*}
    (H : SimpleGraph W) :
    (⊤ : SimpleGraph (Fin n)).relativeExtremalNumber H.Free = extremalNumber n H := by
  apply le_antisymm
  · rw [relativeExtremalNumber_le_iff]
    intro G _ _ hfree
    simpa using card_edgeFinset_le_extremalNumber hfree
  · have hiff :=
      extremalNumber_le_iff (V := Fin n) H ((⊤ : SimpleGraph (Fin n)).relativeExtremalNumber H.Free)
    rw [Fintype.card_fin] at hiff
    exact hiff.mpr fun G _ hfree ↦ card_edgeFinset_le_relativeExtremalNumber le_top hfree

end HostInducedAndExtremal

/-! ### 4. Clique-Cluster Locally Sparse Benchmark Witnesses -/

section Witnesses

/-- Disjoint union of `r` cliques of order `s` on `Fin r × Fin s`, where two vertices are adjacent
if and only if they belong to the same cluster (`p.1 = q.1`) and have distinct within-cluster
indices (`p.2 ≠ q.2`). -/
def cliqueClusterGraph (r s : ℕ) : SimpleGraph (Fin r × Fin s) where
  Adj p q := p.1 = q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Adjacency in `cliqueClusterGraph r s` is decidable. -/
instance instDecidableRelCliqueClusterGraphAdj (r s : ℕ) :
    DecidableRel (cliqueClusterGraph r s).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (p.1 = q.1 ∧ p.2 ≠ q.2))

@[simp, grind =]
theorem cliqueClusterGraph_adj {r s : ℕ} {p q : Fin r × Fin s} :
    (cliqueClusterGraph r s).Adj p q ↔ p.1 = q.1 ∧ p.2 ≠ q.2 :=
  Iff.rfl

/-- Whenever `0 < t` and `(s : ℝ) ≤ (1 - c) * t`, the disjoint union `cliqueClusterGraph r s` of
`r` cliques of order `s` is `(c, t)`-locally sparse. -/
theorem isLocallySparse_cliqueClusterGraph {r s : ℕ} {c t : ℝ} (ht : 0 < t)
    (hs : (s : ℝ) ≤ (1 - c) * t) :
    (cliqueClusterGraph r s).IsLocallySparse c t := by
  rw [isLocallySparse_iff_card_interedges]
  intro A B _ hB
  have h1c_nonneg : 0 ≤ 1 - c := by
    have hs0 : (0 : ℝ) ≤ (1 - c) * t := (Nat.cast_nonneg s).trans hs
    exact nonneg_of_mul_nonneg_left hs0 ht
  have hsB : (s : ℝ) ≤ (1 - c) * (#B : ℝ) :=
    hs.trans (mul_le_mul_of_nonneg_left hB h1c_nonneg)
  have hdeg : ∀ a ∈ A, #(B.filter ((cliqueClusterGraph r s).Adj a)) ≤ s := by
    intro a _
    let cl : Finset (Fin r × Fin s) :=
      univ.map ⟨fun j : Fin s ↦ (a.1, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have hsub : B.filter ((cliqueClusterGraph r s).Adj a) ⊆ cl := by
      intro b hb
      rcases mem_filter.mp hb with ⟨_, h1, _⟩
      exact mem_map.mpr ⟨b.2, mem_univ _, Prod.ext h1 rfl⟩
    exact (card_le_card hsub).trans_eq (by simp [cl])
  have hnat : #((cliqueClusterGraph r s).interedges A B) ≤ #A * s := by
    rw [card_interedges_eq_sum_filter_adj]
    calc
      ∑ a ∈ A, #(B.filter ((cliqueClusterGraph r s).Adj a))
        ≤ ∑ _a ∈ A, s := sum_le_sum hdeg
      _ = #A * s := by rw [sum_const, smul_eq_mul]
  calc
    (#((cliqueClusterGraph r s).interedges A B) : ℝ)
      ≤ (#A : ℝ) * (s : ℝ) := by exact_mod_cast hnat
    _ ≤ (#A : ℝ) * ((1 - c) * (#B : ℝ)) := by gcongr
    _ = (1 - c) * (#A : ℝ) * (#B : ℝ) := by ring

/-- For every `k ≥ 4`, the clique-cluster graph `cliqueClusterGraph r s` contains no induced copy
of the cycle graph `cycleGraph k`. -/
theorem not_isIndContained_cycleGraph_cliqueClusterGraph {k r s : ℕ} (hk : 4 ≤ k) :
    ¬ (cycleGraph k ⊴ cliqueClusterGraph r s) := by
  rintro ⟨f⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 4 := ⟨k - 4, by omega⟩
  let v₀ : Fin (n + 4) := ⟨0, by omega⟩
  let v₁ : Fin (n + 4) := ⟨1, by omega⟩
  let v₂ : Fin (n + 4) := ⟨2, by omega⟩
  have hadj01 : (cycleGraph (n + 4)).Adj v₁ v₀ := by
    rw [cycleGraph_adj']
    left
    rw [Fin.sub_val_of_le (show v₀ ≤ v₁ by simp [v₀, v₁])]
    rfl
  have hadj12 : (cycleGraph (n + 4)).Adj v₂ v₁ := by
    rw [cycleGraph_adj']
    left
    rw [Fin.sub_val_of_le (Fin.mk_le_mk.mpr (by decide))]
    rfl
  have hf01 : (f v₁).1 = (f v₀).1 := (f.map_rel_iff.mpr hadj01).1
  have hf12 : (f v₂).1 = (f v₁).1 := (f.map_rel_iff.mpr hadj12).1
  have hcl : (f v₀).1 = (f v₂).1 := (hf12.trans hf01).symm
  have hne02 : v₀ ≠ v₂ := by simp [v₀, v₂]
  have hfne02 : f v₀ ≠ f v₂ := f.injective.ne hne02
  have h2ne : (f v₀).2 ≠ (f v₂).2 := fun h2 ↦ hfne02 (Prod.ext hcl h2)
  have hadj02 : (cycleGraph (n + 4)).Adj v₀ v₂ := f.map_rel_iff.mp ⟨hcl, h2ne⟩
  rw [cycleGraph_adj'] at hadj02
  have hsub1 : (v₀ - v₂).val = n + 2 := by
    rw [Fin.coe_sub_iff_lt.mpr (show v₀ < v₂ by simp [v₀, v₂, Fin.lt_def])]
    dsimp [v₀, v₂]
    omega
  have hsub2 : (v₂ - v₀).val = 2 := by
    rw [Fin.sub_val_of_le (show v₀ ≤ v₂ by simp [v₀, v₂])]
    rfl
  rcases hadj02 with h | h <;> omega

/-- The complete graph `K_4` on `Fin 4` is not `(1 / 2, 2)`-locally sparse. -/
theorem not_isLocallySparse_top_fin_four :
    ¬ (⊤ : SimpleGraph (Fin 4)).IsLocallySparse (1 / 2) 2 := by
  intro h
  let A : Finset (Fin 4) := {0, 1}
  let B : Finset (Fin 4) := {2, 3}
  have hcardA : #A = 2 := by decide
  have hcardB : #B = 2 := by decide
  have hinter : #((⊤ : SimpleGraph (Fin 4)).interedges A B) = 4 := by decide
  have hle := h.card_interedges_le (A := A) (B := B)
    (by simp [hcardA]) (by simp [hcardB])
  rw [hinter, hcardA, hcardB] at hle
  norm_num at hle

end Witnesses

end SimpleGraph
