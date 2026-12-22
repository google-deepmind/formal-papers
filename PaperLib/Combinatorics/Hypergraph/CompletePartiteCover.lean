module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases

/-!
# Complete-Partite Partitions and Odd Covers of Graphs and Uniform Hypergraphs

This module develops complete bipartite subgraphs (bicliques), complete `r`-partite `r`-uniform
hypergraphs, vertex links, complete-partite edge partitions, complete-partite odd covers, and
the associated extremal partition and odd-cover invariants `bicliquePartitionNumber`,
`bicliqueOddCoverNumber`, `completePartitePartitionNumber`, and `oddCoverNumber`.

## Main declarations

- `SimpleGraph.biclique`, `SimpleGraph.IsBicliquePartition`, `SimpleGraph.IsBicliqueOddCover`,
  `SimpleGraph.bicliquePartitionNumber`, `SimpleGraph.bicliqueOddCoverNumber`: biclique subgraphs,
  edge partitions, odd covers, and extremal invariants on complete graphs `K_n`.
- `TauCeti.UniformHypergraph.completePartiteOfParts`,
  `TauCeti.UniformHypergraph.completePartiteLink`,
  `TauCeti.UniformHypergraph.vertexLinkHypergraph`: complete `r`-partite `r`-uniform hypergraphs
  induced by `r`-tuples of vertex parts and vertex-link reductions.
- `TauCeti.UniformHypergraph.IsCompletePartitePartition`,
  `TauCeti.UniformHypergraph.IsCompletePartiteOddCover`,
  `TauCeti.UniformHypergraph.completePartitePartitionNumber`,
  `TauCeti.UniformHypergraph.oddCoverNumber`: complete-`r`-partite edge partitions, odd covers,
  and extremal invariants `f_r(n)` and `b_r(n)` on `K_n^{(r)}`.
- `TauCeti.UniformHypergraph.oddCoverNumber_le_completePartitePartitionNumber`,
  `TauCeti.UniformHypergraph.oddCoverNumber_le_oddCoverNumber_succ`,
  `TauCeti.UniformHypergraph.completePartitePartitionNumber_le_succ`,
  `TauCeti.UniformHypergraph.oddCoverNumber_mono_left`,
  `SimpleGraph.bicliquePartitionNumber_eq_completePartitePartitionNumber`,
  `SimpleGraph.bicliqueOddCoverNumber_eq_oddCoverNumber`: partition-to-odd-cover bound,
  vertex-link inequalities, vertex-count monotonicity, and the `r = 2` graph-hypergraph bridge.

## References

* Imre Leader, Ta Sheng Tan, *Odd Covers of Complete Graphs and Hypergraphs*, arXiv:2408.05053
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

section Biclique

variable {V : Type*}

/-- The complete bipartite graph (biclique) `K(A, B)` on ambient vertex type `V` induced by two
subsets `A, B ⊆ V`. When `Disjoint A B`, two vertices are adjacent iff one lies in `A` and the
other lies in `B`; if `A` and `B` are not disjoint, `biclique A B` is `⊥`. -/
def biclique (A B : Set V) : SimpleGraph V where
  Adj u v := Disjoint A B ∧ ((u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B))
  symm := ⟨fun _ _ h ↦ ⟨h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨hdisj, ⟨huA, huB⟩ | ⟨huA, huB⟩⟩ <;>
      exact Set.disjoint_left.mp hdisj huA huB⟩

/-- Definitional unfolding of `SimpleGraph.biclique`. -/
lemma biclique_def (A B : Set V) :
    biclique A B =
      { Adj := fun u v ↦ Disjoint A B ∧ ((u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B))
        symm := ⟨fun _ _ h ↦ ⟨h.1, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ by
          rcases h with ⟨hdisj, ⟨huA, huB⟩ | ⟨huA, huB⟩⟩ <;>
            exact Set.disjoint_left.mp hdisj huA huB⟩ } := rfl

/-- Adjacency characterization in `SimpleGraph.biclique A B`. -/
@[simp, grind =]
theorem biclique_adj {A B : Set V} {u v : V} :
    (biclique A B).Adj u v ↔ Disjoint A B ∧ ((u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B)) := Iff.rfl

/-- Symmetry of `SimpleGraph.biclique` in its two vertex parts. -/
theorem biclique_comm (A B : Set V) : biclique A B = biclique B A := by
  ext u v
  simp only [biclique_adj, disjoint_comm]
  tauto

/-- A biclique with empty left part is `⊥`. -/
@[simp]
theorem biclique_empty_left (B : Set V) : biclique (∅ : Set V) B = ⊥ := by
  ext u v
  simp

/-- A biclique with empty right part is `⊥`. -/
@[simp]
theorem biclique_empty_right (A : Set V) : biclique A (∅ : Set V) = ⊥ := by
  ext u v
  simp

/-- Every biclique is a subgraph of `⊤`. -/
theorem biclique_le_top (A B : Set V) : biclique A B ≤ ⊤ := le_top

end Biclique

section BicliqueCovers

variable {V : Type*} [DecidableEq V]

/-- A finite indexed family `(A_i, B_i)_{i ∈ s}` of disjoint pairs of vertex subsets is a
*biclique partition* of `G` if every edge of `G` belongs to a unique `K(A_i, B_i)` and every
non-edge belongs to none. -/
def IsBicliquePartition {ι : Type*} (s : Finset ι) (A B : ι → Finset V)
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∀ i ∈ s, Disjoint (A i) (B i)) ∧
    ∀ u v : V, u ≠ v →
      #{i ∈ s | (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)} = if G.Adj u v then 1 else 0

/-- Definitional unfolding of `SimpleGraph.IsBicliquePartition`. -/
lemma isBicliquePartition_def {ι : Type*} (s : Finset ι) (A B : ι → Finset V)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsBicliquePartition s A B G ↔
      (∀ i ∈ s, Disjoint (A i) (B i)) ∧
        ∀ u v : V, u ≠ v →
          #{i ∈ s | (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)} = if G.Adj u v then 1 else 0 :=
  Iff.rfl

/-- A finite indexed family `(A_i, B_i)_{i ∈ s}` of disjoint pairs of vertex subsets is a
*biclique odd cover* of `G` if every edge of `G` belongs to an odd number of `K(A_i, B_i)` and
every non-edge belongs to an even number of them. -/
def IsBicliqueOddCover {ι : Type*} (s : Finset ι) (A B : ι → Finset V)
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∀ i ∈ s, Disjoint (A i) (B i)) ∧
    ∀ u v : V, u ≠ v →
      #{i ∈ s | (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)} % 2 = if G.Adj u v then 1 else 0

/-- Definitional unfolding of `SimpleGraph.IsBicliqueOddCover`. -/
lemma isBicliqueOddCover_def {ι : Type*} (s : Finset ι) (A B : ι → Finset V)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsBicliqueOddCover s A B G ↔
      (∀ i ∈ s, Disjoint (A i) (B i)) ∧
        ∀ u v : V, u ≠ v →
          #{i ∈ s | (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)} % 2 = if G.Adj u v then 1 else 0 :=
  Iff.rfl

/-- Every biclique partition of `G` is a biclique odd cover of `G`. -/
theorem IsBicliquePartition.isBicliqueOddCover {ι : Type*} {s : Finset ι} {A B : ι → Finset V}
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : IsBicliquePartition s A B G) :
    IsBicliqueOddCover s A B G := by
  refine ⟨h.1, fun u v huv ↦ ?_⟩
  rw [h.2 u v huv]
  split_ifs <;> decide

/-- Transporting a biclique partition along a graph isomorphism `e : G ≃g H`. -/
theorem IsBicliquePartition.mapIso {W : Type*} [DecidableEq W]
    {ι : Type*} {s : Finset ι} {A B : ι → Finset V} {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (h : IsBicliquePartition s A B G) (e : G ≃g H) :
    IsBicliquePartition s (fun i ↦ (A i).map e.toEquiv.toEmbedding)
      (fun i ↦ (B i).map e.toEquiv.toEmbedding) H := by
  refine ⟨fun i hi ↦ (Finset.disjoint_map e.toEquiv.toEmbedding).mpr (h.1 i hi), fun x y hxy ↦ ?_⟩
  have hne : e.symm x ≠ e.symm y := e.symm.injective.ne hxy
  have hcard :
      #{i ∈ s | (x ∈ (A i).map e.toEquiv.toEmbedding ∧ y ∈ (B i).map e.toEquiv.toEmbedding) ∨
        (y ∈ (A i).map e.toEquiv.toEmbedding ∧ x ∈ (B i).map e.toEquiv.toEmbedding)} =
      #{i ∈ s | (e.symm x ∈ A i ∧ e.symm y ∈ B i) ∨ (e.symm y ∈ A i ∧ e.symm x ∈ B i)} := by
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hi, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩ | ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩⟩
      · exact ⟨hi, Or.inl ⟨by simpa using ha, by simpa using hb⟩⟩
      · exact ⟨hi, Or.inr ⟨by simpa using ha, by simpa using hb⟩⟩
    · rintro ⟨hi, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · exact ⟨hi, Or.inl ⟨⟨e.symm x, ha, e.apply_symm_apply x⟩,
          ⟨e.symm y, hb, e.apply_symm_apply y⟩⟩⟩
      · exact ⟨hi, Or.inr ⟨⟨e.symm y, ha, e.apply_symm_apply y⟩,
          ⟨e.symm x, hb, e.apply_symm_apply x⟩⟩⟩
  rw [hcard, h.2 (e.symm x) (e.symm y) hne]
  have hadj : H.Adj x y ↔ G.Adj (e.symm x) (e.symm y) := by
    simpa using e.map_rel_iff (a := e.symm x) (b := e.symm y)
  by_cases hG : G.Adj (e.symm x) (e.symm y)
  · simp [hadj.mpr hG, hG]
  · have hH : ¬ H.Adj x y := fun h' ↦ hG (hadj.mp h')
    simp [hG, hH]

/-- Transporting a biclique odd cover along a graph isomorphism `e : G ≃g H`. -/
theorem IsBicliqueOddCover.mapIso {W : Type*} [DecidableEq W]
    {ι : Type*} {s : Finset ι} {A B : ι → Finset V} {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (h : IsBicliqueOddCover s A B G) (e : G ≃g H) :
    IsBicliqueOddCover s (fun i ↦ (A i).map e.toEquiv.toEmbedding)
      (fun i ↦ (B i).map e.toEquiv.toEmbedding) H := by
  refine ⟨fun i hi ↦ (Finset.disjoint_map e.toEquiv.toEmbedding).mpr (h.1 i hi), fun x y hxy ↦ ?_⟩
  have hne : e.symm x ≠ e.symm y := e.symm.injective.ne hxy
  have hcard :
      #{i ∈ s | (x ∈ (A i).map e.toEquiv.toEmbedding ∧ y ∈ (B i).map e.toEquiv.toEmbedding) ∨
        (y ∈ (A i).map e.toEquiv.toEmbedding ∧ x ∈ (B i).map e.toEquiv.toEmbedding)} =
      #{i ∈ s | (e.symm x ∈ A i ∧ e.symm y ∈ B i) ∨ (e.symm y ∈ A i ∧ e.symm x ∈ B i)} := by
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hi, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩ | ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩⟩
      · exact ⟨hi, Or.inl ⟨by simpa using ha, by simpa using hb⟩⟩
      · exact ⟨hi, Or.inr ⟨by simpa using ha, by simpa using hb⟩⟩
    · rintro ⟨hi, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · exact ⟨hi, Or.inl ⟨⟨e.symm x, ha, e.apply_symm_apply x⟩,
          ⟨e.symm y, hb, e.apply_symm_apply y⟩⟩⟩
      · exact ⟨hi, Or.inr ⟨⟨e.symm y, ha, e.apply_symm_apply y⟩,
          ⟨e.symm x, hb, e.apply_symm_apply x⟩⟩⟩
  rw [hcard, h.2 (e.symm x) (e.symm y) hne]
  have hadj : H.Adj x y ↔ G.Adj (e.symm x) (e.symm y) := by
    simpa using e.map_rel_iff (a := e.symm x) (b := e.symm y)
  by_cases hG : G.Adj (e.symm x) (e.symm y)
  · simp [hadj.mpr hG, hG]
  · have hH : ¬ H.Adj x y := fun h' ↦ hG (hadj.mp h')
    simp [hG, hH]

end BicliqueCovers

section BicliqueNumbers

/-- The *biclique partition number* `f_2(n)` of `K_n`: the minimum number of complete bipartite
subgraphs partitioning the edge set of `⊤ : SimpleGraph (Fin n)`. -/
noncomputable def bicliquePartitionNumber (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ A B : Fin m → Finset (Fin n),
    IsBicliquePartition Finset.univ A B (⊤ : SimpleGraph (Fin n))}

/-- Definitional unfolding of `SimpleGraph.bicliquePartitionNumber`. -/
lemma bicliquePartitionNumber_def (n : ℕ) :
    bicliquePartitionNumber n =
      sInf {m : ℕ | ∃ A B : Fin m → Finset (Fin n),
        IsBicliquePartition Finset.univ A B (⊤ : SimpleGraph (Fin n))} := rfl

/-- The *biclique odd cover number* `b(n)` of `K_n`: the minimum number of complete bipartite
subgraphs covering every edge of `⊤ : SimpleGraph (Fin n)` an odd number of times. -/
noncomputable def bicliqueOddCoverNumber (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ A B : Fin m → Finset (Fin n),
    IsBicliqueOddCover Finset.univ A B (⊤ : SimpleGraph (Fin n))}

/-- Definitional unfolding of `SimpleGraph.bicliqueOddCoverNumber`. -/
lemma bicliqueOddCoverNumber_def (n : ℕ) :
    bicliqueOddCoverNumber n =
      sInf {m : ℕ | ∃ A B : Fin m → Finset (Fin n),
        IsBicliqueOddCover Finset.univ A B (⊤ : SimpleGraph (Fin n))} := rfl

/-- Every finite complete graph `K_n` admits a biclique partition of size `n`. -/
theorem exists_isBicliquePartition_top (n : ℕ) :
    ∃ A B : Fin n → Finset (Fin n),
      IsBicliquePartition Finset.univ A B (⊤ : SimpleGraph (Fin n)) := by
  refine ⟨fun i ↦ {i}, fun i ↦ Finset.univ.filter (i < ·), ?_⟩
  refine ⟨fun i _ ↦ ?_, fun u v huv ↦ ?_⟩
  · simp
  · split_ifs with htop
    · have hmin : Finset.univ.filter
          (fun i : Fin n ↦ (u ∈ ({i} : Finset (Fin n)) ∧ v ∈ Finset.univ.filter (i < ·)) ∨
            (v ∈ ({i} : Finset (Fin n)) ∧ u ∈ Finset.univ.filter (i < ·))) = {min u v} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
        rcases lt_trichotomy u v with hlt | rfl | hgt
        · rw [min_eq_left hlt.le]
          constructor
          · rintro (⟨hiu, _⟩ | ⟨hiv, hvu⟩)
            · exact hiu.symm
            · rw [← hiv] at hvu
              exact absurd hvu (lt_asymm hlt)
          · rintro rfl
            exact Or.inl ⟨rfl, hlt⟩
        · exact absurd rfl huv
        · rw [min_eq_right hgt.le]
          constructor
          · rintro (⟨hiu, huv'⟩ | ⟨hiv, _⟩)
            · rw [← hiu] at huv'
              exact absurd huv' (lt_asymm hgt)
            · exact hiv.symm
          · rintro rfl
            exact Or.inr ⟨rfl, hgt⟩
      rw [hmin, Finset.card_singleton]
    · exact absurd huv htop

/-- Realization of `bicliquePartitionNumber n` by an explicit biclique partition of `K_n`. -/
theorem exists_isBicliquePartition_bicliquePartitionNumber (n : ℕ) :
    ∃ A B : Fin (bicliquePartitionNumber n) → Finset (Fin n),
      IsBicliquePartition Finset.univ A B (⊤ : SimpleGraph (Fin n)) := by
  obtain ⟨A, B, hpart⟩ := exists_isBicliquePartition_top n
  have hne : {m : ℕ | ∃ A B : Fin m → Finset (Fin n),
      IsBicliquePartition Finset.univ A B (⊤ : SimpleGraph (Fin n))}.Nonempty :=
    ⟨n, A, B, hpart⟩
  exact Nat.sInf_mem hne

/-- Realization of `bicliqueOddCoverNumber n` by an explicit biclique odd cover of `K_n`. -/
theorem exists_isBicliqueOddCover_bicliqueOddCoverNumber (n : ℕ) :
    ∃ A B : Fin (bicliqueOddCoverNumber n) → Finset (Fin n),
      IsBicliqueOddCover Finset.univ A B (⊤ : SimpleGraph (Fin n)) := by
  obtain ⟨A, B, hpart⟩ := exists_isBicliquePartition_top n
  have hne : {m : ℕ | ∃ A B : Fin m → Finset (Fin n),
      IsBicliqueOddCover Finset.univ A B (⊤ : SimpleGraph (Fin n))}.Nonempty :=
    ⟨n, A, B, hpart.isBicliqueOddCover⟩
  exact Nat.sInf_mem hne

private def topIso {V W : Type*} (e : V ≃ W) :
    (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph W) where
  toEquiv := e
  map_rel_iff' := e.injective.ne_iff

/-- Upper bound `bicliquePartitionNumber n ≤ m` from a biclique partition of `⊤` on `V` with
`Fintype.card V = n`. -/
theorem bicliquePartitionNumber_le_of_isBicliquePartition {V : Type*} [Fintype V] [DecidableEq V]
    {m n : ℕ} (hn : Fintype.card V = n) {A B : Fin m → Finset V}
    (h : IsBicliquePartition Finset.univ A B (⊤ : SimpleGraph V)) :
    bicliquePartitionNumber n ≤ m := by
  let e : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin n)) :=
    topIso (Fintype.equivFinOfCardEq hn)
  exact Nat.sInf_le (show m ∈ _ from ⟨_, _, h.mapIso e⟩)

/-- Upper bound `bicliqueOddCoverNumber n ≤ m` from a biclique odd cover of `⊤` on `V` with
`Fintype.card V = n`. -/
theorem bicliqueOddCoverNumber_le_of_isBicliqueOddCover {V : Type*} [Fintype V] [DecidableEq V]
    {m n : ℕ} (hn : Fintype.card V = n) {A B : Fin m → Finset V}
    (h : IsBicliqueOddCover Finset.univ A B (⊤ : SimpleGraph V)) :
    bicliqueOddCoverNumber n ≤ m := by
  let e : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin n)) :=
    topIso (Fintype.equivFinOfCardEq hn)
  exact Nat.sInf_le (show m ∈ _ from ⟨_, _, h.mapIso e⟩)

/-- The biclique odd cover number never exceeds the biclique partition number: `b(n) ≤ f_2(n)`. -/
theorem bicliqueOddCoverNumber_le_bicliquePartitionNumber (n : ℕ) :
    bicliqueOddCoverNumber n ≤ bicliquePartitionNumber n := by
  obtain ⟨A, B, hpart⟩ := exists_isBicliquePartition_bicliquePartitionNumber n
  exact Nat.sInf_le (show bicliquePartitionNumber n ∈ _ from ⟨A, B, hpart.isBicliqueOddCover⟩)

/-- Deleting a vertex gives `b(n) ≤ b(n + 1)`. -/
theorem bicliqueOddCoverNumber_le_succ (n : ℕ) :
    bicliqueOddCoverNumber n ≤ bicliqueOddCoverNumber (n + 1) := by
  obtain ⟨A, B, hcov⟩ := exists_isBicliqueOddCover_bicliqueOddCoverNumber (n + 1)
  refine Nat.sInf_le (show bicliqueOddCoverNumber (n + 1) ∈ _ from
    ⟨fun i ↦ (A i).preimage Fin.castSucc (Fin.castSucc_injective n).injOn,
      fun i ↦ (B i).preimage Fin.castSucc (Fin.castSucc_injective n).injOn, ?_⟩)
  refine ⟨fun i _ ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [Finset.mem_preimage] at hxA hxB
    exact Finset.disjoint_left.mp (hcov.1 i (Finset.mem_univ i)) hxA hxB
  · have hne : u.castSucc ≠ v.castSucc := (Fin.castSucc_injective n).ne huv
    simpa [Finset.mem_preimage, top_adj, huv, hne] using hcov.2 u.castSucc v.castSucc hne

/-- Adding a new vertex and a star at that vertex gives `b(n + 1) ≤ b(n) + 1`. -/
theorem bicliqueOddCoverNumber_succ_le_succ (n : ℕ) :
    bicliqueOddCoverNumber (n + 1) ≤ bicliqueOddCoverNumber n + 1 := by
  obtain ⟨A, B, hcov⟩ := exists_isBicliqueOddCover_bicliqueOddCoverNumber n
  let m := bicliqueOddCoverNumber n
  let A' : Fin (m + 1) → Finset (Fin (n + 1)) :=
    Fin.lastCases {Fin.last n} (fun i ↦ (A i).map Fin.castSuccEmb)
  let B' : Fin (m + 1) → Finset (Fin (n + 1)) :=
    Fin.lastCases (Finset.univ.erase (Fin.last n)) (fun i ↦ (B i).map Fin.castSuccEmb)
  refine Nat.sInf_le (show m + 1 ∈ _ from ⟨A', B', ?_⟩)
  refine ⟨fun i _ ↦ ?_, fun u v huv ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp [A', B']
    · simp only [A', B', Fin.lastCases_castSucc]
      exact (Finset.disjoint_map Fin.castSuccEmb).mpr (hcov.1 i (Finset.mem_univ i))
  · split_ifs with htop
    · have huniv : (Finset.univ : Finset (Fin (m + 1))) =
          insert (Fin.last m) (Finset.univ.map Fin.castSuccEmb) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
        exact Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i
      have hnotmem : Fin.last m ∉ (Finset.univ.map Fin.castSuccEmb).filter
          (fun i : Fin (m + 1) ↦ (u ∈ A' i ∧ v ∈ B' i) ∨ (v ∈ A' i ∧ u ∈ B' i)) := by
        simp [Fin.castSucc_ne_last]
      have hmapcard :
          #((Finset.univ.map Fin.castSuccEmb).filter
              (fun i : Fin (m + 1) ↦ (u ∈ A' i ∧ v ∈ B' i) ∨ (v ∈ A' i ∧ u ∈ B' i))) =
            #{i : Fin m | (u ∈ A' i.castSucc ∧ v ∈ B' i.castSucc) ∨
              (v ∈ A' i.castSucc ∧ u ∈ B' i.castSucc)} := by
        rw [Finset.filter_map, Finset.card_map]
        rfl
      have hsplit :
          #{i : Fin (m + 1) | (u ∈ A' i ∧ v ∈ B' i) ∨ (v ∈ A' i ∧ u ∈ B' i)} =
            (if (u ∈ A' (Fin.last m) ∧ v ∈ B' (Fin.last m)) ∨
                (v ∈ A' (Fin.last m) ∧ u ∈ B' (Fin.last m)) then 1 else 0) +
            #{i : Fin m | (u ∈ A' i.castSucc ∧ v ∈ B' i.castSucc) ∨
                (v ∈ A' i.castSucc ∧ u ∈ B' i.castSucc)} := by
        rw [huniv, Finset.filter_insert]
        split_ifs with hcond
        · rw [Finset.card_insert_of_notMem hnotmem, hmapcard, Nat.add_comm]
        · rw [hmapcard, zero_add]
      rw [hsplit]
      have hu : u = Fin.last n ∨ ∃ u₀ : Fin n, u₀.castSucc = u :=
        Fin.lastCases (Or.inl rfl) (fun u₀ ↦ Or.inr ⟨u₀, rfl⟩) u
      have hv : v = Fin.last n ∨ ∃ v₀ : Fin n, v₀.castSucc = v :=
        Fin.lastCases (Or.inl rfl) (fun v₀ ↦ Or.inr ⟨v₀, rfl⟩) v
      rcases hu with rfl | ⟨u₀, rfl⟩
      · have hv_ne : v ≠ Fin.last n := huv.symm
        have hlast : (Fin.last n ∈ A' (Fin.last m) ∧ v ∈ B' (Fin.last m)) ∨
            (v ∈ A' (Fin.last m) ∧ Fin.last n ∈ B' (Fin.last m)) := by
          simp [A', B', hv_ne]
        have hcast : ∀ i : Fin m, ¬((Fin.last n ∈ A' i.castSucc ∧ v ∈ B' i.castSucc) ∨
            (v ∈ A' i.castSucc ∧ Fin.last n ∈ B' i.castSucc)) := by
          intro i
          simp [A', B', Fin.castSucc_ne_last]
        simp [hlast, hcast]
      · rcases hv with rfl | ⟨v₀, rfl⟩
        · have hu_ne : u₀.castSucc ≠ Fin.last n := Fin.castSucc_ne_last u₀
          have hlast : (u₀.castSucc ∈ A' (Fin.last m) ∧ Fin.last n ∈ B' (Fin.last m)) ∨
              (Fin.last n ∈ A' (Fin.last m) ∧ u₀.castSucc ∈ B' (Fin.last m)) := by
            simp [A', B', hu_ne]
          have hcast : ∀ i : Fin m, ¬((u₀.castSucc ∈ A' i.castSucc ∧ Fin.last n ∈ B' i.castSucc) ∨
              (Fin.last n ∈ A' i.castSucc ∧ u₀.castSucc ∈ B' i.castSucc)) := by
            intro i
            simp [A', B', Fin.castSucc_ne_last]
          simp [hlast, hcast]
        · have hlast : ¬((u₀.castSucc ∈ A' (Fin.last m) ∧ v₀.castSucc ∈ B' (Fin.last m)) ∨
              (v₀.castSucc ∈ A' (Fin.last m) ∧ u₀.castSucc ∈ B' (Fin.last m))) := by
            simp [A', B', Fin.castSucc_ne_last]
          have h0 : u₀ ≠ v₀ := fun h ↦ huv (congrArg Fin.castSucc h)
          have hcard :
              #{i : Fin m | (u₀.castSucc ∈ A' i.castSucc ∧ v₀.castSucc ∈ B' i.castSucc) ∨
                  (v₀.castSucc ∈ A' i.castSucc ∧ u₀.castSucc ∈ B' i.castSucc)} =
                #{i : Fin m | (u₀ ∈ A i ∧ v₀ ∈ B i) ∨ (v₀ ∈ A i ∧ u₀ ∈ B i)} := by
            congr 1
            ext i
            simp [A', B']
          split_ifs
          rw [zero_add, hcard]
          simpa [top_adj, h0] using hcov.2 u₀ v₀ h0
    · exact absurd huv htop

/-- Witness: `b(3) ≤ 2` (in fact `b(3) = 2`). -/
theorem bicliqueOddCoverNumber_three_le : bicliqueOddCoverNumber 3 ≤ 2 := by
  let A : Fin 2 → Finset (Fin 3) := fun i ↦ if i = 0 then {0} else {1}
  let B : Fin 2 → Finset (Fin 3) := fun i ↦ if i = 0 then {1, 2} else {2}
  refine Nat.sInf_le (show 2 ∈ _ from ⟨A, B, ?_⟩)
  refine ⟨fun i _ ↦ ?_, fun u v huv ↦ ?_⟩
  · fin_cases i <;> decide
  · fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | decide

/-- Witness: `f_2(3) ≤ 2` (in fact `f_2(3) = 2`). -/
theorem bicliquePartitionNumber_three_le : bicliquePartitionNumber 3 ≤ 2 := by
  let A : Fin 2 → Finset (Fin 3) := fun i ↦ if i = 0 then {0} else {1}
  let B : Fin 2 → Finset (Fin 3) := fun i ↦ if i = 0 then {1, 2} else {2}
  refine Nat.sInf_le (show 2 ∈ _ from ⟨A, B, ?_⟩)
  refine ⟨fun i _ ↦ ?_, fun u v huv ↦ ?_⟩
  · fin_cases i <;> decide
  · fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | decide

end BicliqueNumbers

end SimpleGraph

namespace TauCeti.UniformHypergraph

section CompletePartite

variable {r : ℕ} {V : Type*}

/-- The complete `r`-partite `r`-uniform hypergraph on a finite vertex type `V` induced by an
`r`-tuple `A : Fin r → Finset V` of vertex subsets: when `A` is pairwise disjoint, its hyperedges
are all `r`-element subsets meeting every part `A i`; otherwise it is empty. -/
noncomputable def completePartiteOfParts [Fintype V] [DecidableEq V] (A : Fin r → Finset V) :
    UniformHypergraph r V := by
  classical
  exact
    { edges := Finset.univ.powersetCard r |>.filter fun e ↦
        Pairwise (Function.onFun Disjoint A) ∧ ∀ i : Fin r, (e ∩ A i).Nonempty
      edge_card := fun _ he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2 }

/-- Definitional unfolding of `TauCeti.UniformHypergraph.completePartiteOfParts`. -/
lemma completePartiteOfParts_def [Fintype V] [DecidableEq V] (A : Fin r → Finset V) :
    (completePartiteOfParts A).edges =
      @Finset.filter (Finset V)
        (fun e ↦ Pairwise (Function.onFun Disjoint A) ∧ ∀ i : Fin r, (e ∩ A i).Nonempty)
        (Classical.decPred _) (Finset.univ.powersetCard r) := by
  ext e
  simp [completePartiteOfParts]

/-- Membership characterization for hyperedges of `completePartiteOfParts A`. -/
@[simp, grind =]
theorem mem_completePartiteOfParts_edges [Fintype V] [DecidableEq V] {A : Fin r → Finset V}
    {e : Finset V} :
    e ∈ (completePartiteOfParts A).edges ↔
      e.card = r ∧ Pairwise (Function.onFun Disjoint A) ∧ ∀ i : Fin r, (e ∩ A i).Nonempty := by
  classical
  simp [completePartiteOfParts]

/-- For `r ≥ 1`, `completePartiteOfParts (fun _ : Fin (r + 1) ↦ (∅ : Finset V))` is
`empty (r + 1) V`. -/
@[simp]
theorem completePartiteOfParts_const_empty [Fintype V] [DecidableEq V] (r : ℕ) :
    completePartiteOfParts (fun _ : Fin (r + 1) ↦ (∅ : Finset V)) = empty (r + 1) V := by
  ext e
  simp

/-- If `e ∈ (completePartiteOfParts A).edges`, then `e` meets each part `A i` in a unique vertex. -/
theorem completePartiteOfParts_card_inter_eq_one [Fintype V] [DecidableEq V] {A : Fin r → Finset V}
    {e : Finset V} (he : e ∈ (completePartiteOfParts A).edges) (i : Fin r) :
    #(e ∩ A i) = 1 := by
  rw [mem_completePartiteOfParts_edges] at he
  obtain ⟨hcard, hdisjA, hne⟩ := he
  have hdisj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
      (fun j ↦ e ∩ A j) := by
    intro j _ k _ hjk
    exact (hdisjA hjk).mono Finset.inter_subset_right Finset.inter_subset_right
  have hbiUnion_sub : Finset.univ.biUnion (fun j ↦ e ∩ A j) ⊆ e := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩
    exact (Finset.mem_inter.mp hxj).1
  have hsum_le : ∑ j : Fin r, #(e ∩ A j) ≤ r := by
    have hle : #(Finset.univ.biUnion fun j ↦ e ∩ A j) ≤ #e :=
      Finset.card_le_card hbiUnion_sub
    rw [Finset.card_biUnion hdisj, hcard] at hle
    exact hle
  have hpos : ∀ j : Fin r, 1 ≤ #(e ∩ A j) :=
    fun j ↦ Finset.card_pos.mpr (hne j)
  have hle_one : #(e ∩ A i) ≤ 1 := by
    have hrest : ∑ j ∈ Finset.univ.erase i, 1 ≤ ∑ j ∈ Finset.univ.erase i, #(e ∩ A j) :=
      Finset.sum_le_sum fun j _ ↦ hpos j
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at hrest
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ #(e ∩ A j)) (Finset.mem_univ i)
    omega
  exact le_antisymm hle_one (hpos i)

/-- Every hyperedge of `completePartiteOfParts A` is contained in `⋃ i, A i`. -/
theorem completePartiteOfParts_subset_biUnion [Fintype V] [DecidableEq V] {A : Fin r → Finset V}
    {e : Finset V} (he : e ∈ (completePartiteOfParts A).edges) :
    e ⊆ Finset.univ.biUnion A := by
  have hcard : e.card = r := (mem_completePartiteOfParts_edges.mp he).1
  have hdisjA : Pairwise (Function.onFun Disjoint A) := (mem_completePartiteOfParts_edges.mp he).2.1
  have hdisj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
      (fun j ↦ e ∩ A j) := by
    intro j _ k _ hjk
    exact (hdisjA hjk).mono Finset.inter_subset_right Finset.inter_subset_right
  have hbiUnion_sub : Finset.univ.biUnion (fun j ↦ e ∩ A j) ⊆ e := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩
    exact (Finset.mem_inter.mp hxj).1
  have hcard_eq : #(Finset.univ.biUnion (fun j ↦ e ∩ A j)) = #e := by
    rw [Finset.card_biUnion hdisj, hcard]
    simp [completePartiteOfParts_card_inter_eq_one he]
  have heq : Finset.univ.biUnion (fun j ↦ e ∩ A j) = e :=
    Finset.eq_of_subset_of_card_le hbiUnion_sub (by omega)
  intro x hx
  rw [← heq] at hx
  rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, (Finset.mem_inter.mp hxj).2⟩

/-- Vertex link of an `(r + 2)`-tuple `A : Fin (r + 2) → Finset V` at `v : V`, dropping the color
class containing `v` if present and returning `fun _ ↦ ∅` otherwise. -/
noncomputable def completePartiteLink [DecidableEq V] (A : Fin (r + 2) → Finset V) (v : V) :
    Fin (r + 1) → Finset V := by
  classical
  exact if h : ∃ i : Fin (r + 2), v ∈ A i then
    fun j ↦ A ((Fin.succAbove (Classical.choose h)) j)
  else
    fun _ ↦ ∅

/-- `completePartiteLink A v` preserves pairwise disjointness of parts. -/
theorem pairwise_disjoint_completePartiteLink [DecidableEq V] {A : Fin (r + 2) → Finset V}
    (hdisj : Pairwise (Function.onFun Disjoint A)) (v : V) :
    Pairwise (Function.onFun Disjoint (completePartiteLink A v)) := by
  classical
  simp only [completePartiteLink]
  split_ifs with h
  · exact fun j k hjk ↦ hdisj ((Fin.succAbove_right_injective).ne hjk)
  · exact fun _ _ _ ↦ Finset.disjoint_empty_left ∅

/-- Fundamental link identity for `completePartiteOfParts`: for `v ∉ e'`, `e'` is an edge of
`completePartiteOfParts (completePartiteLink A v)` iff `insert v e'` is an edge of
`completePartiteOfParts A`. -/
theorem mem_completePartiteLink_edges_iff [Fintype V] [DecidableEq V]
    {A : Fin (r + 2) → Finset V} (hdisj : Pairwise (Function.onFun Disjoint A))
    {v : V} {e' : Finset V} (hv : v ∉ e') :
    e' ∈ (completePartiteOfParts (completePartiteLink A v)).edges ↔
      insert v e' ∈ (completePartiteOfParts A).edges := by
  classical
  simp only [completePartiteLink]
  split_ifs with h
  · set i₀ := Classical.choose h
    have hvi₀ : v ∈ A i₀ := Classical.choose_spec h
    simp only [mem_completePartiteOfParts_edges, Finset.card_insert_of_notMem hv, Nat.succ_inj]
    refine and_congr_right fun _ ↦ ?_
    refine ⟨fun ⟨_, hall⟩ ↦ ⟨hdisj, fun i ↦ ?_⟩, fun ⟨_, hall⟩ ↦
      ⟨fun j k hjk ↦ hdisj ((Fin.succAbove_right_injective).ne hjk), fun j ↦ ?_⟩⟩
    · rcases eq_or_ne i i₀ with rfl | hne
      · exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self v e', hvi₀⟩⟩
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        obtain ⟨w, hw⟩ := hall j
        rcases Finset.mem_inter.mp hw with ⟨hwe', hwp⟩
        exact ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hwe', hwp⟩⟩
    · obtain ⟨w, hw⟩ := hall (i₀.succAbove j)
      rcases Finset.mem_inter.mp hw with ⟨hwins, hwp⟩
      rcases Finset.mem_insert.mp hwins with rfl | hwe'
      · exact absurd (Finset.disjoint_left.mp (hdisj (Fin.succAbove_ne i₀ j)) hwp hvi₀) id
      · exact ⟨w, Finset.mem_inter.mpr ⟨hwe', hwp⟩⟩
  · push Not at h
    rw [completePartiteOfParts_const_empty]
    simp only [edges_empty, Finset.notMem_empty, false_iff,
      mem_completePartiteOfParts_edges, not_and]
    intro hcard hdisj' hall
    have hsub : insert v e' ⊆ Finset.univ.biUnion A :=
      completePartiteOfParts_subset_biUnion
        (mem_completePartiteOfParts_edges.mpr ⟨hcard, hdisj', hall⟩)
    have hvmem := hsub (Finset.mem_insert_self v e')
    rcases Finset.mem_biUnion.mp hvmem with ⟨i, _, hvi⟩
    exact h i hvi

/-- The vertex link `link_v(H)` of an `(r + 1)`-uniform hypergraph `H` at vertex `v : V`,
consisting of all `r`-sets `e'` with `v ∉ e'` and `insert v e' ∈ H.edges`. -/
def vertexLinkHypergraph [DecidableEq V] (H : UniformHypergraph (r + 1) V) (v : V) :
    UniformHypergraph r V where
  edges := (H.edges.filter (v ∈ ·)).image (·.erase v)
  edge_card := by
    intro e' he'
    rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
    rcases Finset.mem_filter.mp he with ⟨heH, hve⟩
    rw [Finset.card_erase_of_mem hve, H.edge_card e heH, Nat.add_sub_cancel]

/-- Membership characterization for `vertexLinkHypergraph H v`. -/
@[simp, grind =]
theorem mem_vertexLinkHypergraph_edges [DecidableEq V] {H : UniformHypergraph (r + 1) V} {v : V}
    {e' : Finset V} :
    e' ∈ (vertexLinkHypergraph H v).edges ↔ v ∉ e' ∧ insert v e' ∈ H.edges := by
  simp only [vertexLinkHypergraph, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨heH, hve⟩, rfl⟩
    exact ⟨Finset.notMem_erase v e, by rwa [Finset.insert_erase hve]⟩
  · rintro ⟨hv, hins⟩
    exact ⟨insert v e', ⟨hins, Finset.mem_insert_self v e'⟩, Finset.erase_insert hv⟩

/-- The vertex link of the complete `(r + 1)`-uniform hypergraph on `V` has edges equal to all
`r`-element subsets of `V \ {v}`. -/
theorem mem_vertexLinkHypergraph_complete_edges [Fintype V] [DecidableEq V] {v : V}
    {e' : Finset V} :
    e' ∈ (vertexLinkHypergraph (complete (r + 1) V) v).edges ↔ e'.card = r ∧ v ∉ e' := by
  rw [mem_vertexLinkHypergraph_edges, mem_edges_complete]
  constructor
  · rintro ⟨hv, hcard⟩
    rw [Finset.card_insert_of_notMem hv] at hcard
    exact ⟨Nat.succ.inj hcard, hv⟩
  · rintro ⟨hcard, hv⟩
    exact ⟨hv, by rw [Finset.card_insert_of_notMem hv, hcard]⟩

end CompletePartite

section PartiteCovers

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite indexed family `(A_i)_{i ∈ s}` of pairwise-disjoint `r`-tuples of subsets of `V` is a
*complete-`r`-partite partition* of `H : UniformHypergraph r V` if every hyperedge of `H` lies in
a unique `completePartiteOfParts (A i)` and every non-edge lies in none. -/
def IsCompletePartitePartition {ι : Type*} (s : Finset ι) (A : ι → Fin r → Finset V)
    (H : UniformHypergraph r V) : Prop :=
  (∀ i ∈ s, Pairwise (Function.onFun Disjoint (A i))) ∧
    ∀ e : Finset V,
      #{i ∈ s | e ∈ (completePartiteOfParts (A i)).edges} = if e ∈ H.edges then 1 else 0

/-- Definitional unfolding of `IsCompletePartitePartition`. -/
lemma isCompletePartitePartition_def {ι : Type*} (s : Finset ι) (A : ι → Fin r → Finset V)
    (H : UniformHypergraph r V) :
    IsCompletePartitePartition s A H ↔
      (∀ i ∈ s, Pairwise (Function.onFun Disjoint (A i))) ∧
        ∀ e : Finset V,
          #{i ∈ s | e ∈ (completePartiteOfParts (A i)).edges} = if e ∈ H.edges then 1 else 0 :=
  Iff.rfl

/-- A finite indexed family `(A_i)_{i ∈ s}` of pairwise-disjoint `r`-tuples of subsets of `V` is a
*complete-`r`-partite odd cover* of `H : UniformHypergraph r V` if every hyperedge of `H` lies in
an odd number of `completePartiteOfParts (A i)` and every non-edge lies in an even number of
them. -/
def IsCompletePartiteOddCover {ι : Type*} (s : Finset ι) (A : ι → Fin r → Finset V)
    (H : UniformHypergraph r V) : Prop :=
  (∀ i ∈ s, Pairwise (Function.onFun Disjoint (A i))) ∧
    ∀ e : Finset V,
      #{i ∈ s | e ∈ (completePartiteOfParts (A i)).edges} % 2 = if e ∈ H.edges then 1 else 0

/-- Definitional unfolding of `IsCompletePartiteOddCover`. -/
lemma isCompletePartiteOddCover_def {ι : Type*} (s : Finset ι) (A : ι → Fin r → Finset V)
    (H : UniformHypergraph r V) :
    IsCompletePartiteOddCover s A H ↔
      (∀ i ∈ s, Pairwise (Function.onFun Disjoint (A i))) ∧
        ∀ e : Finset V,
          #{i ∈ s | e ∈ (completePartiteOfParts (A i)).edges} % 2 = if e ∈ H.edges then 1 else 0 :=
  Iff.rfl

/-- Every complete-`r`-partite partition of `H` is a complete-`r`-partite odd cover of `H`. -/
theorem IsCompletePartitePartition.isCompletePartiteOddCover {ι : Type*} {s : Finset ι}
    {A : ι → Fin r → Finset V} {H : UniformHypergraph r V}
    (h : IsCompletePartitePartition s A H) :
    IsCompletePartiteOddCover s A H := by
  refine ⟨h.1, fun e ↦ ?_⟩
  rw [h.2 e]
  split_ifs <;> decide

private lemma mem_map_completePartite_edges {W : Type*} [Fintype W] [DecidableEq W]
    (P : Fin r → Finset V) (e : V ≃ W) (f : Finset W) :
    f ∈ (completePartiteOfParts (fun j ↦ (P j).map e.toEmbedding)).edges ↔
      f.preimage e e.injective.injOn ∈ (completePartiteOfParts P).edges := by
  simp only [mem_completePartiteOfParts_edges, Finset.card_preimage, e.surjective.range_eq,
    Set.mem_univ, Finset.filter_true]
  refine and_congr_right fun _ ↦ and_congr ?_ (forall_congr' fun j ↦ ?_)
  · constructor
    · intro hdisj a b hab
      exact (Finset.disjoint_map e.toEmbedding).mp (hdisj hab)
    · intro hdisj a b hab
      exact (Finset.disjoint_map e.toEmbedding).mpr (hdisj hab)
  · constructor
    · rintro ⟨w, hw⟩
      rcases Finset.mem_inter.mp hw with ⟨hwf, hwmap⟩
      rcases Finset.mem_map.mp hwmap with ⟨v, hvp, rfl⟩
      exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_preimage.mpr hwf, hvp⟩⟩
    · rintro ⟨v, hv⟩
      rcases Finset.mem_inter.mp hv with ⟨hvpre, hvp⟩
      exact ⟨e v, Finset.mem_inter.mpr ⟨Finset.mem_preimage.mp hvpre,
        Finset.mem_map.mpr ⟨v, hvp, rfl⟩⟩⟩

/-- Transporting a complete-`r`-partite partition along a vertex bijection `e : V ≃ W`. -/
theorem IsCompletePartitePartition.mapEquiv {W : Type*} [Fintype W] [DecidableEq W]
    {ι : Type*} {s : Finset ι} {A : ι → Fin r → Finset V}
    (h : IsCompletePartitePartition s A (complete r V)) (e : V ≃ W) :
    IsCompletePartitePartition s (fun i j ↦ (A i j).map e.toEmbedding) (complete r W) := by
  refine ⟨fun i hi a b hab ↦ (Finset.disjoint_map e.toEmbedding).mpr (h.1 i hi hab), fun f ↦ ?_⟩
  have hcard : #{i ∈ s | f ∈ (completePartiteOfParts (fun j ↦ (A i j).map e.toEmbedding)).edges} =
      #{i ∈ s | f.preimage e e.injective.injOn ∈ (completePartiteOfParts (A i)).edges} := by
    congr 1
    ext i
    simp only [Finset.mem_filter, mem_map_completePartite_edges]
  rw [hcard, h.2 (f.preimage e e.injective.injOn)]
  simp [Finset.card_preimage, e.surjective.range_eq]

/-- Transporting a complete-`r`-partite odd cover along a vertex bijection `e : V ≃ W`. -/
theorem IsCompletePartiteOddCover.mapEquiv {W : Type*} [Fintype W] [DecidableEq W]
    {ι : Type*} {s : Finset ι} {A : ι → Fin r → Finset V}
    (h : IsCompletePartiteOddCover s A (complete r V)) (e : V ≃ W) :
    IsCompletePartiteOddCover s (fun i j ↦ (A i j).map e.toEmbedding) (complete r W) := by
  refine ⟨fun i hi a b hab ↦ (Finset.disjoint_map e.toEmbedding).mpr (h.1 i hi hab), fun f ↦ ?_⟩
  have hcard : #{i ∈ s | f ∈ (completePartiteOfParts (fun j ↦ (A i j).map e.toEmbedding)).edges} =
      #{i ∈ s | f.preimage e e.injective.injOn ∈ (completePartiteOfParts (A i)).edges} := by
    congr 1
    ext i
    simp only [Finset.mem_filter, mem_map_completePartite_edges]
  rw [hcard, h.2 (f.preimage e e.injective.injOn)]
  simp [Finset.card_preimage, e.surjective.range_eq]

end PartiteCovers

section PartiteNumbers

/-- The *complete-`r`-partite partition number* `f_r(n)` of `K_n^{(r)}`: the minimum number of
complete `r`-partite `r`-uniform hypergraphs partitioning `complete r (Fin n)`. -/
noncomputable def completePartitePartitionNumber (r n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ A : Fin m → Fin r → Finset (Fin n),
    IsCompletePartitePartition Finset.univ A (complete r (Fin n))}

/-- Definitional unfolding of `completePartitePartitionNumber`. -/
lemma completePartitePartitionNumber_def (r n : ℕ) :
    completePartitePartitionNumber r n =
      sInf {m : ℕ | ∃ A : Fin m → Fin r → Finset (Fin n),
        IsCompletePartitePartition Finset.univ A (complete r (Fin n))} := rfl

/-- The *odd cover number* `b_r(n)` of `K_n^{(r)}`: the minimum number of complete `r`-partite
`r`-uniform hypergraphs covering every `r`-subset of `Fin n` an odd number of times. -/
noncomputable def oddCoverNumber (r n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ A : Fin m → Fin r → Finset (Fin n),
    IsCompletePartiteOddCover Finset.univ A (complete r (Fin n))}

/-- Definitional unfolding of `oddCoverNumber`. -/
lemma oddCoverNumber_def (r n : ℕ) :
    oddCoverNumber r n =
      sInf {m : ℕ | ∃ A : Fin m → Fin r → Finset (Fin n),
        IsCompletePartiteOddCover Finset.univ A (complete r (Fin n))} := rfl

/-- Single-hyperedge complete `r`-partite tuple induced by an `r`-element finset `e`. -/
private noncomputable def singletonParts {r n : ℕ} (e : Finset (Fin n)) (he : e.card = r) :
    Fin r → Finset (Fin n) :=
  fun j ↦ {((Finset.equivFinOfCardEq he).symm j).val}

private lemma pairwise_disjoint_singletonParts {r n : ℕ} (e : Finset (Fin n)) (he : e.card = r) :
    Pairwise (Function.onFun Disjoint (singletonParts e he)) := by
  intro j k hjk
  simp only [Function.onFun, singletonParts, Finset.disjoint_singleton]
  exact fun h ↦ hjk ((Finset.equivFinOfCardEq he).symm.injective (Subtype.ext h))

private lemma mem_singletonParts_edges_iff {r n : ℕ} {e f : Finset (Fin n)} (he : e.card = r) :
    f ∈ (completePartiteOfParts (singletonParts e he)).edges ↔ f = e := by
  rw [mem_completePartiteOfParts_edges]
  constructor
  · rintro ⟨hf, _, hall⟩
    have hsub : e ⊆ f := by
      intro x hx
      let j := (Finset.equivFinOfCardEq he) ⟨x, hx⟩
      obtain ⟨w, hw⟩ := hall j
      rcases Finset.mem_inter.mp hw with ⟨hwf, hws⟩
      simp only [singletonParts, j, Equiv.symm_apply_apply, Finset.mem_singleton] at hws
      exact hws ▸ hwf
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  · rintro rfl
    refine ⟨he, pairwise_disjoint_singletonParts f he, fun j ↦ ?_⟩
    refine ⟨((Finset.equivFinOfCardEq he).symm j).val, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact ((Finset.equivFinOfCardEq he).symm j).property
    · simp [singletonParts]

/-- Every finite complete `r`-uniform hypergraph `K_n^{(r)}` admits a trivial complete-`r`-partite
partition into `#(complete r (Fin n)).edges` single-hyperedge parts. -/
theorem exists_isCompletePartitePartition_complete (r n : ℕ) :
    ∃ (m : ℕ) (A : Fin m → Fin r → Finset (Fin n)),
      IsCompletePartitePartition Finset.univ A (complete r (Fin n)) := by
  let edges := (complete r (Fin n)).edges
  let equiv := edges.equivFin
  refine ⟨#edges, fun idx ↦
    singletonParts (equiv.symm idx).val (mem_edges_complete.mp (equiv.symm idx).property),
    fun idx _ ↦ pairwise_disjoint_singletonParts (equiv.symm idx).val
      (mem_edges_complete.mp (equiv.symm idx).property), fun f ↦ ?_⟩
  by_cases hf : f ∈ edges
  · have hset :
        Finset.univ.filter (fun idx : Fin #edges ↦
          f ∈ (completePartiteOfParts (singletonParts (equiv.symm idx).val
            (mem_edges_complete.mp (equiv.symm idx).property))).edges) =
          {equiv ⟨f, hf⟩} := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_singletonParts_edges_iff,
        Finset.mem_singleton]
      exact ⟨fun h ↦ equiv.symm_apply_eq.mp (Subtype.ext h.symm),
        fun h ↦ by rw [h, equiv.symm_apply_apply]⟩
    have hf' : f ∈ (complete r (Fin n)).edges := hf
    simp only [hf', ↓reduceIte, hset, Finset.card_singleton]
  · have hnot : ∀ idx : Fin #edges,
        f ∉ (completePartiteOfParts (singletonParts (equiv.symm idx).val
          (mem_edges_complete.mp (equiv.symm idx).property))).edges := by
      intro idx hmem
      rw [mem_singletonParts_edges_iff] at hmem
      exact hf (hmem ▸ (equiv.symm idx).property)
    have hf' : f ∉ (complete r (Fin n)).edges := hf
    have hemp : Finset.univ.filter (fun idx : Fin #edges ↦
        f ∈ (completePartiteOfParts (singletonParts (equiv.symm idx).val
          (mem_edges_complete.mp (equiv.symm idx).property))).edges) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun idx _ ↦ hnot idx
    simp only [hf', ↓reduceIte, hemp, Finset.card_empty]

/-- Realization of `completePartitePartitionNumber r n` by an explicit partition of `K_n^{(r)}`. -/
theorem exists_isCompletePartitePartition_completePartitePartitionNumber (r n : ℕ) :
    ∃ A : Fin (completePartitePartitionNumber r n) → Fin r → Finset (Fin n),
      IsCompletePartitePartition Finset.univ A (complete r (Fin n)) := by
  obtain ⟨m, A, hpart⟩ := exists_isCompletePartitePartition_complete r n
  have hne : {m : ℕ | ∃ A : Fin m → Fin r → Finset (Fin n),
      IsCompletePartitePartition Finset.univ A (complete r (Fin n))}.Nonempty :=
    ⟨m, A, hpart⟩
  exact Nat.sInf_mem hne

/-- Realization of `oddCoverNumber r n` by an explicit odd cover of `K_n^{(r)}`. -/
theorem exists_isCompletePartiteOddCover_oddCoverNumber (r n : ℕ) :
    ∃ A : Fin (oddCoverNumber r n) → Fin r → Finset (Fin n),
      IsCompletePartiteOddCover Finset.univ A (complete r (Fin n)) := by
  obtain ⟨m, A, hpart⟩ := exists_isCompletePartitePartition_complete r n
  have hne : {m : ℕ | ∃ A : Fin m → Fin r → Finset (Fin n),
      IsCompletePartiteOddCover Finset.univ A (complete r (Fin n))}.Nonempty :=
    ⟨m, A, hpart.isCompletePartiteOddCover⟩
  exact Nat.sInf_mem hne

/-- Upper bound `completePartitePartitionNumber r n ≤ m` from a partition of `complete r V` on
any `Fintype V` with `Fintype.card V = n`. -/
theorem completePartitePartitionNumber_le_of_isCompletePartitePartition {V : Type*} [Fintype V]
    [DecidableEq V] {m r n : ℕ} (hn : Fintype.card V = n) {A : Fin m → Fin r → Finset V}
    (h : IsCompletePartitePartition Finset.univ A (complete r V)) :
    completePartitePartitionNumber r n ≤ m :=
  Nat.sInf_le (show m ∈ _ from ⟨_, h.mapEquiv (Fintype.equivFinOfCardEq hn)⟩)

/-- Upper bound `oddCoverNumber r n ≤ m` from an odd cover of `complete r V` on any `Fintype V`
with `Fintype.card V = n`. -/
theorem oddCoverNumber_le_of_isCompletePartiteOddCover {V : Type*} [Fintype V] [DecidableEq V]
    {m r n : ℕ} (hn : Fintype.card V = n) {A : Fin m → Fin r → Finset V}
    (h : IsCompletePartiteOddCover Finset.univ A (complete r V)) :
    oddCoverNumber r n ≤ m :=
  Nat.sInf_le (show m ∈ _ from ⟨_, h.mapEquiv (Fintype.equivFinOfCardEq hn)⟩)

/-- For all `r, n : ℕ`, `b_r(n) ≤ f_r(n)`. -/
theorem oddCoverNumber_le_completePartitePartitionNumber (r n : ℕ) :
    oddCoverNumber r n ≤ completePartitePartitionNumber r n := by
  obtain ⟨A, hpart⟩ := exists_isCompletePartitePartition_completePartitePartitionNumber r n
  exact Nat.sInf_le (show completePartitePartitionNumber r n ∈ _ from
    ⟨A, hpart.isCompletePartiteOddCover⟩)

private lemma pairwise_disjoint_preimage_castSucc {r n : ℕ}
    {P : Fin r → Finset (Fin (n + 1))} (hdisj : Pairwise (Function.onFun Disjoint P)) :
    Pairwise (Function.onFun Disjoint
      (fun j ↦ (P j).preimage Fin.castSucc (Fin.castSucc_injective n).injOn)) := by
  intro a b hab
  have hp : Disjoint (P a) (P b) := hdisj hab
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left] at hp ⊢
  intro x hxa hxb
  exact hp (Finset.mem_preimage.mp hxa) (Finset.mem_preimage.mp hxb)

private lemma mem_preimage_castSucc_completePartite_edges {r n : ℕ}
    {P : Fin r → Finset (Fin (n + 1))} (hdisj : Pairwise (Function.onFun Disjoint P))
    (e : Finset (Fin n)) :
    e ∈ (completePartiteOfParts
        (fun j ↦ (P j).preimage Fin.castSucc (Fin.castSucc_injective n).injOn)).edges ↔
      e.map Fin.castSuccEmb ∈ (completePartiteOfParts P).edges := by
  rw [mem_completePartiteOfParts_edges, mem_completePartiteOfParts_edges,
    Finset.card_map Fin.castSuccEmb]
  refine and_congr_right fun _ ↦ ?_
  refine ⟨fun ⟨_, hall⟩ ↦ ⟨hdisj, fun j ↦ ?_⟩,
    fun ⟨_, hall⟩ ↦ ⟨pairwise_disjoint_preimage_castSucc hdisj, fun j ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := hall j
    rcases Finset.mem_inter.mp hx with ⟨hxe, hxpre⟩
    exact ⟨x.castSucc, Finset.mem_inter.mpr
      ⟨Finset.mem_map_of_mem _ hxe, Finset.mem_preimage.mp hxpre⟩⟩
  · obtain ⟨y, hy⟩ := hall j
    rcases Finset.mem_inter.mp hy with ⟨hymap, hyp⟩
    rcases Finset.mem_map.mp hymap with ⟨x, hxe, rfl⟩
    exact ⟨x, Finset.mem_inter.mpr ⟨hxe, Finset.mem_preimage.mpr hyp⟩⟩

/-- Vertex-link inequality for odd covers: `b_{r + 1}(n) ≤ b_{r + 2}(n + 1)`. -/
theorem oddCoverNumber_le_oddCoverNumber_succ (r n : ℕ) :
    oddCoverNumber (r + 1) n ≤ oddCoverNumber (r + 2) (n + 1) := by
  obtain ⟨A, hcov⟩ := exists_isCompletePartiteOddCover_oddCoverNumber (r + 2) (n + 1)
  let v : Fin (n + 1) := Fin.last n
  let A' : Fin (oddCoverNumber (r + 2) (n + 1)) → Fin (r + 1) → Finset (Fin n) :=
    fun i j ↦ (completePartiteLink (A i) v j).preimage Fin.castSucc
      (Fin.castSucc_injective n).injOn
  refine Nat.sInf_le (show oddCoverNumber (r + 2) (n + 1) ∈ _ from
    ⟨A', fun i _ ↦ pairwise_disjoint_preimage_castSucc
      (pairwise_disjoint_completePartiteLink (hcov.1 i (Finset.mem_univ i)) v), fun e ↦ ?_⟩)
  have hv_notMem : v ∉ e.map Fin.castSuccEmb := by
    simp [v, Fin.castSucc_ne_last]
  have hcard : #{i | e ∈ (completePartiteOfParts (A' i)).edges} =
      #{i | insert v (e.map Fin.castSuccEmb) ∈ (completePartiteOfParts (A i)).edges} := by
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mem_preimage_castSucc_completePartite_edges
      (pairwise_disjoint_completePartiteLink (hcov.1 i (Finset.mem_univ i)) v),
      mem_completePartiteLink_edges_iff (hcov.1 i (Finset.mem_univ i)) hv_notMem]
  rw [hcard, hcov.2 (insert v (e.map Fin.castSuccEmb))]
  simp [Finset.card_insert_of_notMem hv_notMem]

/-- Vertex-link inequality for partitions: `f_{r + 1}(n) ≤ f_{r + 2}(n + 1)`. -/
theorem completePartitePartitionNumber_le_succ (r n : ℕ) :
    completePartitePartitionNumber (r + 1) n ≤ completePartitePartitionNumber (r + 2) (n + 1) := by
  obtain ⟨A, hpart⟩ :=
    exists_isCompletePartitePartition_completePartitePartitionNumber (r + 2) (n + 1)
  let v : Fin (n + 1) := Fin.last n
  let A' : Fin (completePartitePartitionNumber (r + 2) (n + 1)) →
      Fin (r + 1) → Finset (Fin n) :=
    fun i j ↦ (completePartiteLink (A i) v j).preimage Fin.castSucc
      (Fin.castSucc_injective n).injOn
  refine Nat.sInf_le (show completePartitePartitionNumber (r + 2) (n + 1) ∈ _ from
    ⟨A', fun i _ ↦ pairwise_disjoint_preimage_castSucc
      (pairwise_disjoint_completePartiteLink (hpart.1 i (Finset.mem_univ i)) v), fun e ↦ ?_⟩)
  have hv_notMem : v ∉ e.map Fin.castSuccEmb := by
    simp [v, Fin.castSucc_ne_last]
  have hcard : #{i | e ∈ (completePartiteOfParts (A' i)).edges} =
      #{i | insert v (e.map Fin.castSuccEmb) ∈ (completePartiteOfParts (A i)).edges} := by
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mem_preimage_castSucc_completePartite_edges
      (pairwise_disjoint_completePartiteLink (hpart.1 i (Finset.mem_univ i)) v),
      mem_completePartiteLink_edges_iff (hpart.1 i (Finset.mem_univ i)) hv_notMem]
  rw [hcard, hpart.2 (insert v (e.map Fin.castSuccEmb))]
  simp [Finset.card_insert_of_notMem hv_notMem]

/-- Removing a vertex from the ground set gives `b_r(n) ≤ b_r(n + 1)`. -/
theorem oddCoverNumber_le_oddCoverNumber_vertex_succ (r n : ℕ) :
    oddCoverNumber r n ≤ oddCoverNumber r (n + 1) := by
  obtain ⟨A, hcov⟩ := exists_isCompletePartiteOddCover_oddCoverNumber r (n + 1)
  let A' : Fin (oddCoverNumber r (n + 1)) → Fin r → Finset (Fin n) :=
    fun i j ↦ (A i j).preimage Fin.castSucc (Fin.castSucc_injective n).injOn
  refine Nat.sInf_le (show oddCoverNumber r (n + 1) ∈ _ from
    ⟨A', fun i _ ↦ pairwise_disjoint_preimage_castSucc (hcov.1 i (Finset.mem_univ i)), fun e ↦ ?_⟩)
  have hcard : #{i | e ∈ (completePartiteOfParts (A' i)).edges} =
      #{i | e.map Fin.castSuccEmb ∈ (completePartiteOfParts (A i)).edges} := by
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mem_preimage_castSucc_completePartite_edges (hcov.1 i (Finset.mem_univ i)) e
  rw [hcard, hcov.2 (e.map Fin.castSuccEmb)]
  simp

/-- Monotonicity of `b_r(n)` in the number of vertices: if `m ≤ n`, then `b_r(m) ≤ b_r(n)`. -/
theorem oddCoverNumber_mono_left {r m n : ℕ} (hmn : m ≤ n) :
    oddCoverNumber r m ≤ oddCoverNumber r n := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (oddCoverNumber_le_oddCoverNumber_vertex_succ r _)

/-- Small-order exact value: `b_3(3) = 1`. -/
theorem oddCoverNumber_three_three : oddCoverNumber 3 3 = 1 := by
  let P : Fin 3 → Finset (Fin 3) := fun i ↦ if i = 0 then {0} else if i = 1 then {1} else {2}
  have hdisj : Pairwise (Function.onFun Disjoint P) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hex1 : IsCompletePartiteOddCover Finset.univ (fun _ : Fin 1 ↦ P) (complete 3 (Fin 3)) := by
    refine ⟨fun _ _ ↦ hdisj, fun e ↦ ?_⟩
    by_cases hc : e.card = 3
    · have he : e = Finset.univ := Finset.eq_univ_of_card e (by simp [hc])
      subst he
      have hmem : (Finset.univ : Finset (Fin 3)) ∈ (completePartiteOfParts P).edges := by
        rw [mem_completePartiteOfParts_edges]
        refine ⟨by decide, hdisj, fun i ↦ ?_⟩
        fin_cases i <;> decide
      simp [hmem]
    · have hnot : e ∉ (completePartiteOfParts P).edges := by
        rw [mem_completePartiteOfParts_edges]
        exact fun h ↦ hc h.1
      simp [hc, hnot]
  apply le_antisymm
  · exact Nat.sInf_le (show 1 ∈ _ from ⟨fun _ ↦ P, hex1⟩)
  · refine le_csInf ⟨1, fun _ ↦ P, hex1⟩ ?_
    rintro m ⟨F, hcov⟩
    by_contra hm
    have hm0 : m = 0 := by omega
    subst hm0
    have h0 := hcov.2 Finset.univ
    simp at h0

end PartiteNumbers

end TauCeti.UniformHypergraph

namespace SimpleGraph

section GraphHypergraphBridge

/-- Helper constructing a `2`-tuple of vertex parts from two finsets `A` and `B`. -/
def bicliqueParts {V : Type*} (A B : Finset V) : Fin 2 → Finset V :=
  fun j ↦ if j = 0 then A else B

private lemma pairwise_disjoint_bicliqueParts {V : Type*} {A B : Finset V} (hdisj : Disjoint A B) :
    Pairwise (Function.onFun Disjoint (bicliqueParts A B)) := by
  intro j k hjk
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · exact hdisj
  · exact hdisj.symm
  · exact absurd rfl hjk

private lemma mem_twoParts_pair_iff {V : Type*} [Fintype V] [DecidableEq V]
    {P : Fin 2 → Finset V} (hdisj : Pairwise (Function.onFun Disjoint P))
    {u v : V} (huv : u ≠ v) :
    {u, v} ∈ (TauCeti.UniformHypergraph.completePartiteOfParts P).edges ↔
      (u ∈ P 0 ∧ v ∈ P 1) ∨ (v ∈ P 0 ∧ u ∈ P 1) := by
  have hd01 : Disjoint (P 0) (P 1) := hdisj (by decide)
  rw [TauCeti.UniformHypergraph.mem_completePartiteOfParts_edges]
  constructor
  · rintro ⟨_, _, hall⟩
    obtain ⟨x, hx⟩ := hall 0
    obtain ⟨y, hy⟩ := hall 1
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with ⟨rfl | rfl, hx0⟩ <;> rcases hy with ⟨rfl | rfl, hy1⟩
    · exact absurd (Finset.disjoint_left.mp hd01 hx0 hy1) id
    · exact Or.inl ⟨hx0, hy1⟩
    · exact Or.inr ⟨hx0, hy1⟩
    · exact absurd (Finset.disjoint_left.mp hd01 hx0 hy1) id
  · rintro (⟨hu0, hv1⟩ | ⟨hv0, hu1⟩)
    · refine ⟨Finset.card_pair huv, hdisj, fun j ↦ ?_⟩
      fin_cases j
      · exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_insert_self u {v}, hu0⟩⟩
      · exact ⟨v, Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self v), hv1⟩⟩
    · refine ⟨Finset.card_pair huv, hdisj, fun j ↦ ?_⟩
      fin_cases j
      · exact ⟨v, Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self v), hv0⟩⟩
      · exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_insert_self u {v}, hu1⟩⟩

private lemma mem_bicliqueParts_pair_iff {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Finset V} (hdisj : Disjoint A B) {u v : V} (huv : u ≠ v) :
    {u, v} ∈ (TauCeti.UniformHypergraph.completePartiteOfParts (bicliqueParts A B)).edges ↔
      (u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B) := by
  rw [mem_twoParts_pair_iff (pairwise_disjoint_bicliqueParts hdisj) huv]
  simp [bicliqueParts]

/-- Equivalence between biclique odd covers on `⊤ : SimpleGraph V` and complete-`2`-partite odd
covers on `TauCeti.UniformHypergraph.complete 2 V`. -/
theorem isBicliqueOddCover_top_iff_twoUniform {V : Type*} [Fintype V] [DecidableEq V]
    {ι : Type*} {s : Finset ι} {A B : ι → Finset V} :
    IsBicliqueOddCover s A B (⊤ : SimpleGraph V) ↔
      TauCeti.UniformHypergraph.IsCompletePartiteOddCover s
        (fun i ↦ bicliqueParts (A i) (B i))
        (TauCeti.UniformHypergraph.complete 2 V) := by
  constructor
  · rintro ⟨hdisj, hcov⟩
    refine ⟨fun i hi ↦ pairwise_disjoint_bicliqueParts (hdisj i hi), fun e ↦ ?_⟩
    by_cases hcard : e.card = 2
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
      have heq : #{i ∈ s | {u, v} ∈
            (TauCeti.UniformHypergraph.completePartiteOfParts (bicliqueParts (A i) (B i))).edges} =
          #{i ∈ s | (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)} := by
        congr 1
        ext i
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hi, hmem⟩
          rw [mem_bicliqueParts_pair_iff (hdisj i hi) huv] at hmem
          exact ⟨hi, hmem⟩
        · rintro ⟨hi, hpair⟩
          refine ⟨hi, ?_⟩
          rwa [mem_bicliqueParts_pair_iff (hdisj i hi) huv]
      rw [heq]
      simpa [top_adj, huv] using hcov u v huv
    · have hnot_edge : e ∉ (TauCeti.UniformHypergraph.complete 2 V).edges := by
        simp [hcard]
      have hemp : #{i ∈ s | e ∈
          (TauCeti.UniformHypergraph.completePartiteOfParts
            (bicliqueParts (A i) (B i))).edges} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hmem
        exact hcard (TauCeti.UniformHypergraph.mem_completePartiteOfParts_edges.mp hmem).1
      simp only [hnot_edge, ↓reduceIte]
      exact congrArg (· % 2) hemp
  · rintro ⟨hdisj, hcov⟩
    have hdisjAB : ∀ i ∈ s, Disjoint (A i) (B i) := fun i hi ↦ by
      have h01 : Disjoint (bicliqueParts (A i) (B i) 0) (bicliqueParts (A i) (B i) 1) :=
        hdisj i hi (by decide : (0 : Fin 2) ≠ 1)
      simpa [bicliqueParts] using h01
    refine ⟨hdisjAB, fun u v huv ↦ ?_⟩
    have hcov2 := hcov {u, v}
    have hmem2 : ({u, v} : Finset V) ∈ (TauCeti.UniformHypergraph.complete 2 V).edges := by
      simp [Finset.card_pair huv]
    simp only [hmem2, ↓reduceIte] at hcov2
    have heq :
        #{i ∈ s | (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)} =
          #{i ∈ s | {u, v} ∈
            (TauCeti.UniformHypergraph.completePartiteOfParts
              (bicliqueParts (A i) (B i))).edges} := by
      congr 1
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi, hpair⟩
        refine ⟨hi, ?_⟩
        rwa [mem_bicliqueParts_pair_iff (hdisjAB i hi) huv]
      · rintro ⟨hi, hmem⟩
        rw [mem_bicliqueParts_pair_iff (hdisjAB i hi) huv] at hmem
        exact ⟨hi, hmem⟩
    rw [heq, hcov2]
    simp [top_adj, huv]

/-- Equality of `SimpleGraph.bicliqueOddCoverNumber n` and
`TauCeti.UniformHypergraph.oddCoverNumber 2 n`. -/
theorem bicliqueOddCoverNumber_eq_oddCoverNumber (n : ℕ) :
    bicliqueOddCoverNumber n = TauCeti.UniformHypergraph.oddCoverNumber 2 n := by
  apply le_antisymm
  · obtain ⟨F, hcov⟩ :=
      TauCeti.UniformHypergraph.exists_isCompletePartiteOddCover_oddCoverNumber 2 n
    let A : Fin (TauCeti.UniformHypergraph.oddCoverNumber 2 n) → Finset (Fin n) :=
      fun i ↦ F i 0
    let B : Fin (TauCeti.UniformHypergraph.oddCoverNumber 2 n) → Finset (Fin n) :=
      fun i ↦ F i 1
    have hpeq : ∀ i, bicliqueParts (A i) (B i) = F i := fun i ↦ by
      ext j x
      fin_cases j <;> simp [bicliqueParts, A, B]
    refine Nat.sInf_le (show TauCeti.UniformHypergraph.oddCoverNumber 2 n ∈ _ from
      ⟨A, B, isBicliqueOddCover_top_iff_twoUniform.mpr ⟨fun i hi ↦ by
        dsimp only
        rw [hpeq i]
        exact hcov.1 i hi, fun e ↦ ?_⟩⟩)
    have hcongr :
        #{i ∈ Finset.univ | e ∈
            (TauCeti.UniformHypergraph.completePartiteOfParts
              (bicliqueParts (A i) (B i))).edges} =
          #{i ∈ Finset.univ | e ∈
            (TauCeti.UniformHypergraph.completePartiteOfParts (F i)).edges} := by
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpeq i]
    rw [hcongr]
    exact hcov.2 e
  · obtain ⟨A, B, hcov⟩ := exists_isBicliqueOddCover_bicliqueOddCoverNumber n
    exact Nat.sInf_le (show bicliqueOddCoverNumber n ∈ _ from
      ⟨_, isBicliqueOddCover_top_iff_twoUniform.mp hcov⟩)

/-- Equality of `SimpleGraph.bicliquePartitionNumber n` and
`TauCeti.UniformHypergraph.completePartitePartitionNumber 2 n`. -/
theorem bicliquePartitionNumber_eq_completePartitePartitionNumber (n : ℕ) :
    bicliquePartitionNumber n = TauCeti.UniformHypergraph.completePartitePartitionNumber 2 n := by
  apply le_antisymm
  · obtain ⟨F, hpart⟩ :=
      TauCeti.UniformHypergraph.exists_isCompletePartitePartition_completePartitePartitionNumber 2 n
    let A : Fin (TauCeti.UniformHypergraph.completePartitePartitionNumber 2 n) → Finset (Fin n) :=
      fun i ↦ F i 0
    let B : Fin (TauCeti.UniformHypergraph.completePartitePartitionNumber 2 n) → Finset (Fin n) :=
      fun i ↦ F i 1
    refine Nat.sInf_le (show TauCeti.UniformHypergraph.completePartitePartitionNumber 2 n ∈ _ from
      ⟨A, B, ⟨fun i _ ↦ hpart.1 i (Finset.mem_univ i) (by decide), fun u v huv ↦ ?_⟩⟩)
    have hcongr :
        #{i ∈ Finset.univ | (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)} =
          #{i ∈ Finset.univ | ({u, v} : Finset (Fin n)) ∈
            (TauCeti.UniformHypergraph.completePartiteOfParts (F i)).edges} := by
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        mem_twoParts_pair_iff (hpart.1 i (Finset.mem_univ i)) huv]
      rfl
    rw [hcongr, hpart.2 {u, v}]
    simp [top_adj, huv, Finset.card_pair huv]
  · obtain ⟨A, B, hpart⟩ := exists_isBicliquePartition_bicliquePartitionNumber n
    refine Nat.sInf_le (show bicliquePartitionNumber n ∈ _ from
      ⟨fun i ↦ bicliqueParts (A i) (B i),
        fun i _ ↦ pairwise_disjoint_bicliqueParts (hpart.1 i (Finset.mem_univ i)), fun e ↦ ?_⟩)
    by_cases hcard : e.card = 2
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
      have hcongr :
          #{i ∈ Finset.univ | {u, v} ∈
              (TauCeti.UniformHypergraph.completePartiteOfParts
                (bicliqueParts (A i) (B i))).edges} =
            #{i ∈ Finset.univ | (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)} := by
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          mem_bicliqueParts_pair_iff (hpart.1 i (Finset.mem_univ i)) huv]
      rw [hcongr]
      simpa [top_adj, huv, Finset.card_pair huv] using hpart.2 u v huv
    · simp [hcard]

end GraphHypergraphBridge

end SimpleGraph
