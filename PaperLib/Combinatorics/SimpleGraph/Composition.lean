module

public import PaperLib.Combinatorics.BoardTiling.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Order.Partition.Finpartition

import Mathlib.Data.Nat.Choose.Sum

/-!
# Graph Compositions, Clique-Boundary Deletion, and Path-Graph Enumeration

This module develops the structural and enumerative theory of *graph compositions* of a finite
vertex subset `s : Finset V` in a simple graph `G : SimpleGraph V`: finite set partitions
`P : Finpartition s` whose parts all induce connected subgraphs of `G`.

## Main declarations

- **Graph compositions and extremal specializations**: `SimpleGraph.IsComposition`,
  `SimpleGraph.isComposition_def`, `SimpleGraph.isComposition_iff`,
  `SimpleGraph.IsComposition.mono`, `SimpleGraph.IsComposition.connected_mem_parts`,
  `SimpleGraph.IsComposition.connected_part`, `SimpleGraph.isComposition_empty`,
  `SimpleGraph.isComposition_bot`, `SimpleGraph.isComposition_top_iff`,
  `SimpleGraph.isComposition_bot_graph_iff`, `SimpleGraph.isComposition_top_graph`.
- **Finite families and part-count decomposition**: `SimpleGraph.compositions`,
  `SimpleGraph.compositions_def`, `SimpleGraph.mem_compositions`, `SimpleGraph.compositionsExact`,
  `SimpleGraph.compositionsExact_def`, `SimpleGraph.mem_compositionsExact`,
  `SimpleGraph.compositions_mono`, `SimpleGraph.compositionsExact_mono`,
  `SimpleGraph.compositions_empty`, `SimpleGraph.compositions_bot_graph`,
  `SimpleGraph.compositions_top_graph`, `SimpleGraph.compositionsExact_eq_empty_of_lt`,
  `SimpleGraph.compositionsExact_zero_of_nonempty`, `SimpleGraph.compositionsExact_zero_empty`,
  `SimpleGraph.card_compositions_eq_sum_card_compositionsExact`.
- **Clique-boundary and simplicial-vertex deletion**:
  `SimpleGraph.Connected.induce_sdiff_of_isClique_inter_boundary`,
  `SimpleGraph.Connected.induce_sdiff_of_isClique_boundary`,
  `SimpleGraph.Connected.induce_sdiff_singleton_of_isClique_inter`,
  `SimpleGraph.Connected.induce_sdiff_singleton_of_isClique`,
  `SimpleGraph.IsComposition.restrict_sdiff_of_isClique_inter`,
  `SimpleGraph.IsComposition.restrict_sdiff_of_isClique_boundary`,
  `SimpleGraph.IsComposition.restrict_erase_of_isClique_inter`,
  `SimpleGraph.IsComposition.restrict_erase_of_isClique`.
- **Functorial transport**: `SimpleGraph.Embedding.mapFinpartition`,
  `SimpleGraph.Embedding.isComposition_map`,
  `SimpleGraph.Embedding.isComposition_mapFinpartition_iff`,
  `SimpleGraph.Embedding.isComposition_comap_iff`, `SimpleGraph.Iso.isComposition_comap_iff`,
  `SimpleGraph.Iso.compositionsEquiv`, `SimpleGraph.Iso.compositionsEquiv_apply`,
  `SimpleGraph.Iso.compositionsEquiv_symm_apply`, `SimpleGraph.Iso.card_parts_compositionsEquiv`,
  `SimpleGraph.Iso.card_compositionsExact_eq`, `SimpleGraph.Iso.card_compositions_eq`.
- **Path-graph compositions and concrete witnesses**: `SimpleGraph.connected_induce_pathGraph_iff`,
  `SimpleGraph.pathGraphCompositionsEquivBoardTilings`,
  `SimpleGraph.card_parts_pathGraphCompositionsEquivBoardTilings`,
  `SimpleGraph.card_compositionsExact_pathGraph`, `SimpleGraph.card_compositions_pathGraph`,
  `SimpleGraph.card_compositionsExact_pathGraph_three`,
  `SimpleGraph.card_compositions_pathGraph_three`, `SimpleGraph.compositions_bot_fin_three`,
  `SimpleGraph.card_compositions_top_fin_three`,
  `SimpleGraph.not_connected_induce_sdiff_of_non_clique`.

## References

* Tomislav Došlić, Luka Podrug, *Sweet division problems: from chocolate bars to honeycomb
  strips and back*, arXiv:2304.12121 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Graph Compositions and Extremal Specializations -/

section IsComposition

variable {V : Type*} [DecidableEq V]

/-- A finite partition `P : Finpartition s` of `s : Finset V` is a *graph composition* in `G` if
every part `B ∈ P.parts` induces a connected subgraph `G.induce (B : Set V)`. -/
def IsComposition (G : SimpleGraph V) {s : Finset V} (P : Finpartition s) : Prop :=
  ∀ B ∈ P.parts, (G.induce (B : Set V)).Connected

/-- Definitional unfolding of `SimpleGraph.IsComposition`. -/
theorem isComposition_def (G : SimpleGraph V) {s : Finset V} (P : Finpartition s) :
    G.IsComposition P = ∀ B ∈ P.parts, (G.induce (B : Set V)).Connected := rfl

@[grind =]
theorem isComposition_iff {G : SimpleGraph V} {s : Finset V} {P : Finpartition s} :
    G.IsComposition P ↔ ∀ B ∈ P.parts, (G.induce (B : Set V)).Connected := Iff.rfl

/-- Adding edges to `G` preserves `SimpleGraph.IsComposition`. -/
theorem IsComposition.mono {G H : SimpleGraph V} {s : Finset V} {P : Finpartition s}
    (hle : G ≤ H) (hP : G.IsComposition P) : H.IsComposition P :=
  fun B hB ↦ (hP B hB).mono (SimpleGraph.comap_monotone _ hle)

/-- Every block `B ∈ P.parts` of a `G`-composition induces a connected subgraph. -/
theorem IsComposition.connected_mem_parts {G : SimpleGraph V} {s : Finset V} {P : Finpartition s}
    (hP : G.IsComposition P) {B : Finset V} (hB : B ∈ P.parts) :
    (G.induce (B : Set V)).Connected := hP B hB

/-- For any `v ∈ s`, the block `P.part v` of a `G`-composition induces a connected subgraph. -/
theorem IsComposition.connected_part {G : SimpleGraph V} {s : Finset V} {P : Finpartition s}
    (hP : G.IsComposition P) {v : V} (hv : v ∈ s) :
    (G.induce (P.part v : Set V)).Connected := hP (P.part v) (P.part_mem.mpr hv)

/-- Every finite partition of `∅` is vacuously a `G`-composition. -/
theorem isComposition_empty (G : SimpleGraph V) (P : Finpartition (∅ : Finset V)) :
    G.IsComposition P := fun B hB ↦
  (Finset.notMem_empty B (P.parts_eq_empty_iff.mpr rfl ▸ hB)).elim

/-- The discrete partition `⊥ : Finpartition s` is a `G`-composition for all `G` and `s`. -/
@[simp]
theorem isComposition_bot (G : SimpleGraph V) (s : Finset V) :
    G.IsComposition (⊥ : Finpartition s) := fun B hB ↦ by
  rcases Finpartition.mem_bot_iff.mp hB with ⟨v, _, rfl⟩
  have : Nonempty ↑(({v} : Finset V) : Set V) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
  have : Subsingleton ↑(({v} : Finset V) : Set V) := ⟨fun a b ↦ Subtype.ext
    ((Finset.mem_singleton.mp a.property).trans (Finset.mem_singleton.mp b.property).symm)⟩
  exact Connected.of_subsingleton

/-- For a nonempty finset `s`, the indiscrete one-block partition `⊤ : Finpartition s` is a
`G`-composition if and only if `G.induce (s : Set V)` is connected. -/
theorem isComposition_top_iff {G : SimpleGraph V} {s : Finset V} (hs : s.Nonempty) :
    G.IsComposition (⊤ : Finpartition s) ↔ (G.induce (s : Set V)).Connected := by
  rw [isComposition_iff, Finpartition.parts_top hs.ne_empty]; simp

/-- In the edgeless graph `⊥ : SimpleGraph V`, a partition `P` is a composition if and only if
`P = ⊥` (the discrete singleton partition). -/
theorem isComposition_bot_graph_iff {s : Finset V} {P : Finpartition s} :
    (⊥ : SimpleGraph V).IsComposition P ↔ P = ⊥ := by
  refine ⟨fun hP ↦ le_bot_iff.mp fun B hB ↦ ?_, fun h ↦ h ▸ isComposition_bot _ _⟩
  rcases P.nonempty_of_mem_parts hB with ⟨v, hv⟩
  have hconn : (⊥ : SimpleGraph ↑(B : Set V)).Connected := by
    simpa [SimpleGraph.induce_bot] using hP B hB
  have hsub : Subsingleton ↑(B : Set V) := (connected_bot_iff.mp hconn).1
  have hBeq : B = {v} := Finset.ext fun x ↦
    ⟨fun hx ↦ Finset.mem_singleton.mpr (congrArg Subtype.val (hsub.elim ⟨x, hx⟩ ⟨v, hv⟩)),
      fun hx ↦ Finset.mem_singleton.mp hx ▸ hv⟩
  exact ⟨{v}, Finpartition.mem_bot_iff.mpr ⟨v, P.subset hB hv, rfl⟩, hBeq.le⟩

/-- In the complete graph `⊤ : SimpleGraph V`, every finite partition `P : Finpartition s` is a
composition. -/
theorem isComposition_top_graph {s : Finset V} (P : Finpartition s) :
    (⊤ : SimpleGraph V).IsComposition P := fun B hB ↦ by
  rcases P.nonempty_of_mem_parts hB with ⟨v, hv⟩
  have hne : Nonempty ↑(B : Set V) := ⟨⟨v, hv⟩⟩
  rw [SimpleGraph.induce_top]; exact connected_top

end IsComposition

/-! ### 2. Finite Sets of Graph Compositions and Part-Count Grading -/

section CompositionsFinset

variable {V : Type*} [DecidableEq V]

private lemma finpartition_empty_eq_bot (P : Finpartition (∅ : Finset V)) : P = ⊥ :=
  Finpartition.ext (by
    rw [P.parts_eq_empty_iff.mpr rfl, (⊥ : Finpartition (∅ : Finset V)).parts_eq_empty_iff.mpr rfl])

/-- The finite set of all `G`-compositions of `s : Finset V`. -/
noncomputable def compositions (G : SimpleGraph V) (s : Finset V) : Finset (Finpartition s) :=
  @Finset.filter _ (fun P : Finpartition s ↦ G.IsComposition P) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `SimpleGraph.compositions`. -/
theorem compositions_def (G : SimpleGraph V) (s : Finset V) :
    G.compositions s =
      @Finset.filter _ (fun P : Finpartition s ↦ G.IsComposition P)
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_compositions {G : SimpleGraph V} {s : Finset V} {P : Finpartition s} :
    P ∈ G.compositions s ↔ G.IsComposition P := by
  simp only [compositions, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The finite set of all `G`-compositions of `s : Finset V` having exactly `k` blocks. -/
noncomputable def compositionsExact (G : SimpleGraph V) (s : Finset V) (k : ℕ) :
    Finset (Finpartition s) :=
  (G.compositions s).filter fun P ↦ #P.parts = k

/-- Definitional unfolding of `SimpleGraph.compositionsExact`. -/
theorem compositionsExact_def (G : SimpleGraph V) (s : Finset V) (k : ℕ) :
    G.compositionsExact s k = (G.compositions s).filter fun P ↦ #P.parts = k := rfl

@[simp, grind =]
theorem mem_compositionsExact {G : SimpleGraph V} {s : Finset V} {k : ℕ} {P : Finpartition s} :
    P ∈ G.compositionsExact s k ↔ G.IsComposition P ∧ #P.parts = k := by
  simp only [compositionsExact, Finset.mem_filter, mem_compositions]

/-- Every `k`-block `G`-composition belongs to `G.compositions s`. -/
theorem compositionsExact_subset_compositions (G : SimpleGraph V) (s : Finset V) (k : ℕ) :
    G.compositionsExact s k ⊆ G.compositions s := Finset.filter_subset _ _

/-- Monotonicity of `SimpleGraph.compositions` with respect to subgraph inclusion `G ≤ H`. -/
theorem compositions_mono {G H : SimpleGraph V} (hle : G ≤ H) (s : Finset V) :
    G.compositions s ⊆ H.compositions s :=
  fun _ hP ↦ mem_compositions.mpr ((mem_compositions.mp hP).mono hle)

/-- Monotonicity of `SimpleGraph.compositionsExact` with respect to subgraph inclusion `G ≤ H`. -/
theorem compositionsExact_mono {G H : SimpleGraph V} (hle : G ≤ H) (s : Finset V) (k : ℕ) :
    G.compositionsExact s k ⊆ H.compositionsExact s k :=
  fun _ hP ↦ mem_compositionsExact.mpr
    ⟨(mem_compositionsExact.mp hP).1.mono hle, (mem_compositionsExact.mp hP).2⟩

/-- The discrete singleton partition `⊥` always belongs to `G.compositions s`. -/
theorem bot_mem_compositions (G : SimpleGraph V) (s : Finset V) :
    (⊥ : Finpartition s) ∈ G.compositions s := mem_compositions.mpr (isComposition_bot G s)

/-- `G.compositions s` is nonempty for every graph `G` and every `s : Finset V`. -/
theorem compositions_nonempty (G : SimpleGraph V) (s : Finset V) : (G.compositions s).Nonempty :=
  ⟨⊥, G.bot_mem_compositions s⟩

/-- On the empty vertex set `∅`, `⊥` is the unique `G`-composition. -/
@[simp]
theorem compositions_empty (G : SimpleGraph V) : G.compositions (∅ : Finset V) = {⊥} :=
  Finset.ext fun P ↦ by
    simp only [mem_compositions, Finset.mem_singleton]
    exact ⟨fun _ ↦ finpartition_empty_eq_bot P, fun h ↦ h ▸ isComposition_empty G ⊥⟩

/-- For `⊥ : SimpleGraph V`, the discrete partition `⊥` is the unique composition of `s`. -/
@[simp]
theorem compositions_bot_graph (s : Finset V) : (⊥ : SimpleGraph V).compositions s = {⊥} :=
  Finset.ext fun _ ↦ by simp only [mem_compositions, isComposition_bot_graph_iff, mem_singleton]

/-- For `⊤ : SimpleGraph V`, every partition of `s` is a composition. -/
@[simp]
theorem compositions_top_graph (s : Finset V) : (⊤ : SimpleGraph V).compositions s = Finset.univ :=
  Finset.ext fun P ↦ by
    simp only [mem_compositions, mem_univ, iff_true]; exact isComposition_top_graph P

/-- No `G`-composition of `s` can have strictly more than `#s` blocks. -/
theorem compositionsExact_eq_empty_of_lt {G : SimpleGraph V} {s : Finset V} {k : ℕ}
    (hk : #s < k) : G.compositionsExact s k = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦ by
    have := P.card_parts_le_card; have := (mem_compositionsExact.mp hP).2; omega

/-- On a nonempty subset `s`, there are no `0`-block `G`-compositions. -/
theorem compositionsExact_zero_of_nonempty {G : SimpleGraph V} {s : Finset V}
    (hs : s.Nonempty) : G.compositionsExact s 0 = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦
    hs.ne_empty (P.parts_eq_empty_iff.mp (Finset.card_eq_zero.mp (mem_compositionsExact.mp hP).2))

/-- On the empty vertex subset `∅`, the unique `0`-block composition is `⊥`. -/
@[simp]
theorem compositionsExact_zero_empty (G : SimpleGraph V) :
    G.compositionsExact (∅ : Finset V) 0 = {⊥} := by
  ext P; simp only [mem_compositionsExact, Finset.mem_singleton]
  exact ⟨fun _ ↦ finpartition_empty_eq_bot P,
    fun h ↦ h ▸ ⟨isComposition_empty G ⊥, Finpartition.card_bot ∅⟩⟩

/-- Grading identity: the total number of `G`-compositions of `s` is the sum of the numbers of
`k`-block `G`-compositions for `0 ≤ k ≤ #s`. -/
theorem card_compositions_eq_sum_card_compositionsExact (G : SimpleGraph V) (s : Finset V) :
    #(G.compositions s) = ∑ k ∈ Finset.range (#s + 1), #(G.compositionsExact s k) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun P : Finpartition s ↦ #P.parts)
    (t := Finset.range (#s + 1))
    (fun P _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le P.card_parts_le_card))]
  rfl

end CompositionsFinset

/-! ### 3. Clique-Boundary Deletion and Simplicial-Vertex Deletion -/

section CliqueBoundaryDeletion

variable {V : Type*}

/-- Along any walk in `G.induce B` starting in `S` and ending outside `S`, there is a step exiting
`S` into `B \ S` followed by a strictly shorter suffix walk to the destination. -/
private lemma exists_exit_step_of_walk_induce {G : SimpleGraph V} {B S : Set V}
    {a b : ↑B} (p : (G.induce B).Walk a b) (ha : a.val ∈ S) (hb : b.val ∉ S) :
    ∃ (x : ↑B) (y : ↑(B \ S)) (p' : (G.induce B).Walk ⟨y.val, y.property.1⟩ b),
      x.val ∈ S ∧ G.Adj x.val y.val ∧ p'.length < p.length := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u z _ hadj q ih =>
    by_cases hz : z.val ∈ S
    · obtain ⟨x, y, p', hxS, hxy, hlen⟩ := ih hz hb
      exact ⟨x, y, p', hxS, hxy, Nat.lt_succ_of_lt hlen⟩
    · exact ⟨u, ⟨z.val, z.property, hz⟩, q, ha, hadj, Nat.lt_succ_self q.length⟩

/-- **Local clique-boundary deletion lemma**: if `G.induce B` is connected, every edge inside `B`
between `B \ S` and `B ∩ S` lands in `N` on the `B \ S` side, `(B \ S) ∩ N` is a clique in `G`,
and `B \ S` is nonempty, then `G.induce (B \ S)` is connected. -/
theorem Connected.induce_sdiff_of_isClique_inter_boundary {G : SimpleGraph V} {B S N : Set V}
    (hB : (G.induce B).Connected)
    (hbdy : ∀ ⦃x s⦄, x ∈ B \ S → s ∈ B ∩ S → G.Adj x s → x ∈ N)
    (hN : G.IsClique ((B \ S) ∩ N)) (hne : (B \ S).Nonempty) :
    (G.induce (B \ S)).Connected := by
  have hreach : ∀ (n : ℕ) (a b : ↑B) (w : (G.induce B).Walk a b) (ha : a.val ∉ S) (hb : b.val ∉ S),
      w.length ≤ n →
          (G.induce (B \ S)).Reachable ⟨a.val, a.property, ha⟩ ⟨b.val, b.property, hb⟩ := by
    intro n; induction n with
    | zero =>
      intro a b w ha hb hw; cases w with
      | nil => exact Reachable.rfl
      | cons _ _ => simp at hw
    | succ m ih =>
      intro a b w ha hb hw; cases w with
      | nil => exact Reachable.rfl
      | @cons _ mid _ hadj rest =>
        simp only [Walk.length_cons, Nat.add_le_add_iff_right] at hw
        let u : ↑(B \ S) := ⟨a.val, a.property, ha⟩; let v : ↑(B \ S) := ⟨b.val, b.property, hb⟩
        change (G.induce (B \ S)).Reachable u v
        by_cases hmid : mid.val ∈ S
        · obtain ⟨x, y, p', hxS, hxy, hplen⟩ := exists_exit_step_of_walk_induce rest hmid hb
          have huN : u.val ∈ (B \ S) ∩ N := ⟨u.property, hbdy u.property ⟨mid.property, hmid⟩ hadj⟩
          have hyN : y.val ∈ (B \ S) ∩ N := ⟨y.property, hbdy y.property ⟨x.property, hxS⟩ hxy.symm⟩
          have hy_v : (G.induce (B \ S)).Reachable y v :=
            ih ⟨y.val, y.property.1⟩ b p' y.property.2 hb (Nat.le_of_lt (lt_of_lt_of_le hplen hw))
          rcases eq_or_ne u y with h_eq | huy
          · rw [h_eq]; exact hy_v
          · exact (show (G.induce (B \ S)).Adj u y from
              hN huN hyN (Subtype.coe_ne_coe.mpr huy)).reachable.trans hy_v
        · exact (show (G.induce
            (B \ S)).Adj u ⟨mid.val, mid.property, hmid⟩ from hadj).reachable.trans
            (ih mid b rest hmid hb hw)
  refine (connected_iff _).mpr ⟨fun u v ↦ ?_, hne.to_subtype⟩
  obtain ⟨w⟩ := hB ⟨u.val, u.property.1⟩ ⟨v.val, v.property.1⟩
  exact hreach w.length ⟨u.val, u.property.1⟩ ⟨v.val, v.property.1⟩ w u.property.2 v.property.2
      le_rfl

/-- **Clique-boundary deletion lemma**: if `G.induce B` is connected, every edge from `V \ S` to
`S` has its exterior endpoint in a clique `N` of `G`, and `B \ S` is nonempty, then
`G.induce (B \ S)` is connected. -/
theorem Connected.induce_sdiff_of_isClique_boundary {G : SimpleGraph V} {B S N : Set V}
    (hB : (G.induce B).Connected)
    (hbdy : ∀ ⦃x s⦄, x ∉ S → s ∈ S → G.Adj x s → x ∈ N)
    (hN : G.IsClique N) (hne : (B \ S).Nonempty) :
    (G.induce (B \ S)).Connected :=
  hB.induce_sdiff_of_isClique_inter_boundary (fun _ _ hx hs ↦ hbdy hx.2 hs.2)
    (IsClique.subset Set.inter_subset_right hN) hne

/-- Deleting a vertex `v` whose neighbors inside `B` form a clique preserves connectedness of
`G.induce B` whenever `B \ {v}` is nonempty. -/
theorem Connected.induce_sdiff_singleton_of_isClique_inter {G : SimpleGraph V} {B : Set V} {v : V}
    (hB : (G.induce B).Connected) (hClique : G.IsClique (B ∩ G.neighborSet v))
    (hne : (B \ {v}).Nonempty) : (G.induce (B \ {v})).Connected :=
  hB.induce_sdiff_of_isClique_inter_boundary (N := G.neighborSet v)
    (fun _ _ _ hs hadj ↦ (Set.mem_singleton_iff.mp hs.2 ▸ hadj).symm)
    (IsClique.subset (s := B ∩ G.neighborSet v) (t := (B \ {v}) ∩ G.neighborSet v)
      (fun _ hx ↦ ⟨hx.1.1, hx.2⟩) hClique) hne

/-- **Simplicial-vertex deletion lemma**: deleting a simplicial vertex `v` (one whose open
neighborhood `G.neighborSet v` is a clique in `G`) from a connected induced subgraph `G.induce B`
preserves connectedness whenever `B \ {v}` is nonempty. -/
theorem Connected.induce_sdiff_singleton_of_isClique {G : SimpleGraph V} {B : Set V} {v : V}
    (hB : (G.induce B).Connected) (hClique : G.IsClique (G.neighborSet v))
    (hne : (B \ {v}).Nonempty) : (G.induce (B \ {v})).Connected :=
  hB.induce_sdiff_singleton_of_isClique_inter
    (IsClique.subset Set.inter_subset_right hClique) hne

section RestrictComposition

variable [DecidableEq V]

/-- Restricting a `G`-composition `P` of `s` to `s \ S` yields a `G`-composition whenever `N`
contains the `S`-boundary inside each block and `(B : Set V) ∩ N` is a clique for every
`B ∈ P.parts`. -/
theorem IsComposition.restrict_sdiff_of_isClique_inter {G : SimpleGraph V} {s S : Finset V}
    {N : Set V} {P : Finpartition s} (hP : G.IsComposition P)
    (hbdy : ∀ B ∈ P.parts, ∀ ⦃x y⦄,
      x ∈ (B : Set V) \ (S : Set V) → y ∈ (B : Set V) ∩ (S : Set V) → G.Adj x y → x ∈ N)
    (hClique : ∀ B ∈ P.parts, G.IsClique ((B : Set V) ∩ N)) :
    G.IsComposition (P.restrict (Finset.sdiff_subset : s \ S ⊆ s)) := by
  intro C hC
  rw [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image] at hC
  rcases hC with ⟨hCne, B, hB, rfl⟩
  have hBS : B ⊓ (s \ S) = B \ S := Finset.ext fun x ↦ by
    have hBs := P.subset hB
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun hx ↦ ⟨hx.1, hx.2.2⟩, fun hx ↦ ⟨hx.1, hBs hx.1, hx.2⟩⟩
  rw [hBS, Finset.coe_sdiff]
  have hne : ((B : Set V) \ (S : Set V)).Nonempty := by
    rw [← Finset.coe_sdiff, Finset.coe_nonempty, ← Finset.ne_empty_iff_nonempty]; rwa [hBS] at hCne
  exact (hP B hB).induce_sdiff_of_isClique_inter_boundary (hbdy B hB)
    (IsClique.subset (s := (B : Set V) ∩ N) (t := ((B : Set V) \ (S : Set V)) ∩ N)
      (fun _ hx ↦ ⟨hx.1.1, hx.2⟩) (hClique B hB)) hne

/-- Restricting a `G`-composition `P` of `s` to `s \ S` yields a `G`-composition whenever the
exterior boundary of `S` is contained in a global clique `N` of `G`. -/
theorem IsComposition.restrict_sdiff_of_isClique_boundary {G : SimpleGraph V} {s S : Finset V}
    {N : Set V} {P : Finpartition s} (hP : G.IsComposition P)
    (hbdy : ∀ ⦃x y⦄, x ∉ (S : Set V) → y ∈ (S : Set V) → G.Adj x y → x ∈ N)
    (hN : G.IsClique N) :
    G.IsComposition (P.restrict (Finset.sdiff_subset : s \ S ⊆ s)) :=
  hP.restrict_sdiff_of_isClique_inter (fun _ _ _ _ hx hy ↦ hbdy hx.2 hy.2)
    (fun _ _ ↦ IsClique.subset Set.inter_subset_right hN)

/-- Restricting a `G`-composition `P` of `s` to `s.erase v` yields a `G`-composition whenever
`G.neighborSet v` restricts to a clique inside every block of `P`. -/
theorem IsComposition.restrict_erase_of_isClique_inter {G : SimpleGraph V} {s : Finset V} {v : V}
    {P : Finpartition s} (hP : G.IsComposition P)
    (hClique : ∀ B ∈ P.parts, G.IsClique ((B : Set V) ∩ G.neighborSet v)) :
    G.IsComposition (P.restrict (Finset.erase_subset v s)) := by
  have heq : s.erase v = s \ {v} := (Finset.sdiff_singleton_eq_erase v s).symm
  have hcomp : G.IsComposition (P.restrict (Finset.sdiff_subset : s \ {v} ⊆ s)) :=
    hP.restrict_sdiff_of_isClique_inter (N := G.neighborSet v)
      (fun _ _ _ _ _ hy hadj ↦
        (Set.mem_singleton_iff.mp (Finset.coe_singleton v ▸ hy.2) ▸ hadj).symm) hClique
  exact fun C hC ↦ hcomp C (by simpa only [Finpartition.parts_restrict, heq] using hC)

/-- Restricting a `G`-composition `P` of `s` to `s.erase v` yields a `G`-composition whenever `v`
is a simplicial vertex of `G`. -/
theorem IsComposition.restrict_erase_of_isClique {G : SimpleGraph V} {s : Finset V} {v : V}
    {P : Finpartition s} (hP : G.IsComposition P) (hClique : G.IsClique (G.neighborSet v)) :
    G.IsComposition (P.restrict (Finset.erase_subset v s)) :=
  hP.restrict_erase_of_isClique_inter fun _ _ ↦ IsClique.subset Set.inter_subset_right hClique

end RestrictComposition

end CliqueBoundaryDeletion

/-! ### 4. Functorial Transport Along Graph Embeddings and Isomorphisms -/

section Functorial

variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W}

/-- A graph embedding `f : G ↪g H` restricts to a graph isomorphism between `G.induce (B : Set V)`
and `H.induce (B.map f.toEmbedding : Set W)` for any finite subset `B : Finset V`. -/
private noncomputable def Embedding.induceMapIso (f : G ↪g H) (B : Finset V) :
    G.induce (B : Set V) ≃g H.induce (B.map f.toEmbedding : Set W) where
  toFun x := ⟨f x.val, Finset.mem_coe.mpr (Finset.mem_map_of_mem f.toEmbedding x.property)⟩
  invFun y :=
    let hmem : ∃ a ∈ B, f a = y.val := Finset.mem_map.mp (Finset.mem_coe.mp y.property)
    ⟨hmem.choose, hmem.choose_spec.1⟩
  left_inv x := Subtype.ext <| f.injective (⟨x.val, x.property, rfl⟩ : ∃ a ∈ B, f a =
      f x.val).choose_spec.2
  right_inv y := Subtype.ext (Finset.mem_map.mp (Finset.mem_coe.mp y.property)).choose_spec.2
  map_rel_iff' := by simp [f.map_adj_iff]

/-- Push forward a finite partition `P : Finpartition s` along a graph embedding `f : G ↪g H` to a
finite partition of `s.map f.toEmbedding`, mapping each block `B` to `B.map f.toEmbedding`. -/
def Embedding.mapFinpartition (f : G ↪g H) {s : Finset V} (P : Finpartition s) :
    Finpartition (s.map f.toEmbedding) where
  parts := P.parts.map (Finset.mapEmbedding f.toEmbedding).toEmbedding
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ by
    rcases Finset.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
    rcases Finset.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
    exact (Finset.disjoint_map f.toEmbedding).mpr (P.disjoint hA₀ hB₀ fun h ↦ hAB (congrArg _ h))
  sup_parts := Finset.ext fun w ↦ by
    simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_map,
      RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, id_eq]
    refine ⟨fun ⟨_, ⟨B, hB, rfl⟩, hw⟩ ↦ ?_, fun ⟨v, hv, hvw⟩ ↦ ?_⟩
    · rcases Finset.mem_map.mp hw with ⟨v, hvB, rfl⟩; exact ⟨v, P.subset hB hvB, rfl⟩
    · rcases P.exists_mem hv with ⟨B, hB, hvB⟩
      exact ⟨B.map f.toEmbedding, ⟨B, hB, rfl⟩, hvw ▸ Finset.mem_map_of_mem f.toEmbedding hvB⟩
  bot_notMem hbot := by
    rcases Finset.mem_map.mp hbot with ⟨B, hB, hBeq⟩
    exact P.ne_empty hB (Finset.map_eq_empty.mp (Finset.bot_eq_empty ▸ hBeq))

@[simp]
theorem Embedding.parts_mapFinpartition (f : G ↪g H) {s : Finset V} (P : Finpartition s) :
    (f.mapFinpartition P).parts =
      P.parts.map (Finset.mapEmbedding f.toEmbedding).toEmbedding := rfl

/-- Pushing forward along a graph embedding preserves the number of blocks. -/
theorem Embedding.card_parts_mapFinpartition (f : G ↪g H) {s : Finset V} (P : Finpartition s) :
    #(f.mapFinpartition P).parts = #P.parts := Finset.card_map _

/-- Pushing a partition `P` forward along a graph embedding `f : G ↪g H` preserves and reflects
`SimpleGraph.IsComposition`. -/
@[simp]
theorem Embedding.isComposition_mapFinpartition_iff (f : G ↪g H) {s : Finset V}
    {P : Finpartition s} :
    H.IsComposition (f.mapFinpartition P) ↔ G.IsComposition P := by
  simp only [isComposition_iff, parts_mapFinpartition, Finset.forall_mem_map,
    RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
  exact ⟨fun h B hB ↦ (f.induceMapIso B).connected_iff.mpr (h B hB),
    fun h B hB ↦ (f.induceMapIso B).connected_iff.mp (h B hB)⟩

/-- Pushing a `G`-composition of `s` forward along a graph embedding `f : G ↪g H` yields an
`H`-composition of `s.map f.toEmbedding`. -/
theorem Embedding.isComposition_map (f : G ↪g H) {s : Finset V} {P : Finpartition s}
    (hP : G.IsComposition P) : H.IsComposition (f.mapFinpartition P) :=
  (f.isComposition_mapFinpartition_iff).mpr hP

/-- Pulling back a partition `P : Finpartition (s.image f)` along a graph embedding `f : G ↪g H`
via `Finpartition.comap` preserves and reflects `SimpleGraph.IsComposition`. -/
theorem Embedding.isComposition_comap_iff (f : G ↪g H) {s : Finset V}
    {P : Finpartition (s.image f)} :
    G.IsComposition (P.comap f) ↔ H.IsComposition P := by
  simp only [isComposition_iff, Finpartition.parts_comap, Finset.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  have hmap (C : Finset W) (hC : C ∈ P.parts) :
      {x ∈ s | f x ∈ C}.map f.toEmbedding = C :=
    (Finset.ext fun y ↦ by simp).trans (Finpartition.image_filter_mem_of_mem_parts hC)
  refine ⟨fun h C hC ↦ ?_, fun h C hC ↦ ?_⟩
  · have hconn := (f.induceMapIso {x ∈ s | f x ∈ C}).connected_iff.mp (h C hC)
    rwa [hmap C hC] at hconn
  · have hC' := h C hC; rw [← hmap C hC] at hC'
    exact (f.induceMapIso {x ∈ s | f x ∈ C}).connected_iff.mpr hC'

/-- Pulling back a partition `P : Finpartition (s.image e)` along a graph isomorphism `e : G ≃g H`
via `Finpartition.comap` preserves and reflects `SimpleGraph.IsComposition`. -/
theorem Iso.isComposition_comap_iff (e : G ≃g H) {s : Finset V}
    {P : Finpartition (s.image e)} :
    G.IsComposition (P.comap e) ↔ H.IsComposition P :=
  e.toEmbedding.isComposition_comap_iff

section IsoFintype

variable [Fintype V] [Fintype W]

/-- Canonical equivalence between the `G`-compositions of `Finset.univ` and the `H`-compositions of
`Finset.univ` induced by a graph isomorphism `e : G ≃g H`. -/
noncomputable def Iso.compositionsEquiv (e : G ≃g H) :
    G.compositions Finset.univ ≃ H.compositions Finset.univ where
  toFun P := ⟨(e.toEmbedding.mapFinpartition P.val).copy (by ext w; simp), by
    rw [mem_compositions, isComposition_iff, Finpartition.copy_parts, ← isComposition_iff,
      Embedding.isComposition_mapFinpartition_iff]; exact mem_compositions.mp P.property⟩
  invFun Q := ⟨(e.symm.toEmbedding.mapFinpartition Q.val).copy (by ext v; simp), by
    rw [mem_compositions, isComposition_iff, Finpartition.copy_parts, ← isComposition_iff,
      Embedding.isComposition_mapFinpartition_iff]; exact mem_compositions.mp Q.property⟩
  left_inv P := Subtype.ext <| Finpartition.ext <| Finset.ext fun B ↦ by
    simp only [Finpartition.copy_parts, Embedding.parts_mapFinpartition, Finset.mem_map,
      RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
    have hmap (A : Finset V) :
        (A.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = A := Finset.ext fun x ↦ by
      simp only [Finset.mem_map_equiv]; change e.symm (e x) ∈ A ↔ x ∈ A; simp
    exact ⟨fun ⟨_, ⟨A, hA, rfl⟩, hAB⟩ ↦ hAB ▸ (hmap A).symm ▸ hA,
      fun hB ↦ ⟨_, ⟨B, hB, rfl⟩, hmap B⟩⟩
  right_inv Q := Subtype.ext <| Finpartition.ext <| Finset.ext fun C ↦ by
    simp only [Finpartition.copy_parts, Embedding.parts_mapFinpartition, Finset.mem_map,
      RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
    have hmap (B : Finset W) :
        (B.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding = B := Finset.ext fun y ↦ by
      simp only [Finset.mem_map_equiv]; change e (e.symm y) ∈ B ↔ y ∈ B; simp
    exact ⟨fun ⟨_, ⟨B, hB, rfl⟩, hBC⟩ ↦ hBC ▸ (hmap B).symm ▸ hB,
      fun hC ↦ ⟨_, ⟨C, hC, rfl⟩, hmap C⟩⟩

@[simp]
theorem Iso.compositionsEquiv_apply (e : G ≃g H) (P : G.compositions Finset.univ) :
    (e.compositionsEquiv P : Finpartition (Finset.univ : Finset W)).parts =
      P.val.parts.map (Finset.mapEmbedding e.toEmbedding.toEmbedding).toEmbedding := rfl

@[simp]
theorem Iso.compositionsEquiv_symm_apply (e : G ≃g H) (Q : H.compositions Finset.univ) :
    (e.compositionsEquiv.symm Q : Finpartition (Finset.univ : Finset V)).parts =
      Q.val.parts.map (Finset.mapEmbedding e.symm.toEmbedding.toEmbedding).toEmbedding := rfl

/-- `SimpleGraph.Iso.compositionsEquiv` preserves the number of blocks of every composition. -/
theorem Iso.card_parts_compositionsEquiv (e : G ≃g H) (P : G.compositions Finset.univ) :
    #(e.compositionsEquiv P).val.parts = #P.val.parts := by
  rw [compositionsEquiv_apply, Finset.card_map]

/-- Isomorphic finite graphs have the same number of `k`-block compositions for every `k : ℕ`. -/
theorem Iso.card_compositionsExact_eq (e : G ≃g H) (k : ℕ) :
    #(G.compositionsExact Finset.univ k) = #(H.compositionsExact Finset.univ k) := by
  refine Finset.card_bij
    (fun P hP ↦ (e.compositionsEquiv ⟨P, compositionsExact_subset_compositions _ _ _ hP⟩).val)
    (fun P hP ↦ ?_) (fun P₁ hP₁ P₂ hP₂ heq ↦ ?_) (fun Q hQ ↦ ?_)
  · rcases mem_compositionsExact.mp hP with ⟨hcomp, hcard⟩
    exact mem_compositionsExact.mpr
      ⟨mem_compositions.mp (e.compositionsEquiv ⟨P, mem_compositions.mpr hcomp⟩).property,
        (e.card_parts_compositionsEquiv ⟨P, mem_compositions.mpr hcomp⟩).trans hcard⟩
  · exact congrArg Subtype.val (e.compositionsEquiv.injective (Subtype.ext heq))
  · rcases mem_compositionsExact.mp hQ with ⟨hcomp, hcard⟩
    let Q' : H.compositions Finset.univ := ⟨Q, mem_compositions.mpr hcomp⟩
    refine ⟨(e.compositionsEquiv.symm Q').val,
      mem_compositionsExact.mpr ⟨mem_compositions.mp (e.compositionsEquiv.symm Q').property, ?_⟩,
      congrArg Subtype.val (e.compositionsEquiv.apply_symm_apply Q')⟩
    have hsymm := e.card_parts_compositionsEquiv (e.compositionsEquiv.symm Q')
    rw [Equiv.apply_symm_apply] at hsymm; exact hsymm.symm.trans hcard

/-- Isomorphic finite graphs have the same total number of compositions. -/
theorem Iso.card_compositions_eq (e : G ≃g H) :
    #(G.compositions Finset.univ) = #(H.compositions Finset.univ) := by
  rw [← Fintype.card_coe (G.compositions Finset.univ),
    ← Fintype.card_coe (H.compositions Finset.univ)]
  exact Fintype.card_congr e.compositionsEquiv

end IsoFintype

end Functorial

/-! ### 5. Path-Graph Compositions and Exact Enumeration -/

section PathGraphCompositions

private lemma inj_fin_succ (n : ℕ) : Function.Injective (fun i : Fin n ↦ i.val + 1) :=
  fun _ _ h ↦ Fin.ext (Nat.succ.inj h)

/-- A subset `B : Finset (Fin n)` induces a connected subgraph of `pathGraph n` if and only if its
shifted image `B.image (fun i ↦ i.1 + 1)` is a contiguous positive-integer interval. -/
theorem connected_induce_pathGraph_iff {n : ℕ} {B : Finset (Fin n)} :
    ((pathGraph n).induce (B : Set (Fin n))).Connected ↔
      Finpartition.IsContiguousInterval (B.image fun i : Fin n ↦ i.val + 1) := by
  refine ⟨fun hConn ↦ ?_, fun hInt ↦ ?_⟩
  · obtain ⟨⟨u₀, hu₀⟩⟩ := hConn.nonempty
    have hBne : B.Nonempty := ⟨u₀, hu₀⟩
    let u := B.min' hBne; let v := B.max' hBne
    obtain ⟨w₀⟩ := hConn ⟨u, B.min'_mem hBne⟩ ⟨v, B.max'_mem hBne⟩
    have hBIcc : B = Finset.Icc u v := Finset.ext fun x ↦ by
      simp only [Finset.mem_Icc]
      refine ⟨fun hx ↦ ⟨B.min'_le x hx, B.le_max' x hx⟩, fun ⟨hux, hxv⟩ ↦ ?_⟩
      have hxsupp : x ∈ (Walk.support (G := pathGraph n)
          (w₀.map (SimpleGraph.Embedding.induce (B : Set (Fin n))).toHom)) :=
        Walk.mem_support_hasse_of_ge_of_le
          (w₀.map (SimpleGraph.Embedding.induce (B : Set (Fin n))).toHom) hux hxv
      rw [Walk.support_map, List.mem_map] at hxsupp
      rcases hxsupp with ⟨z, _, rfl⟩; exact z.property
    refine Finpartition.isContiguousInterval_iff.mpr
      ⟨u.val + 1, v.val +
          1, Nat.succ_pos u.val, Nat.add_le_add_right (B.min'_le v (B.max'_mem hBne)) 1,
        ?_⟩
    rw [hBIcc]; ext m
    simp only [Finset.mem_image, Finset.mem_Icc, Fin.le_iff_val_le_val]
    exact ⟨fun ⟨i, ⟨hiu, hiv⟩, hm⟩ ↦ ⟨by omega, by omega⟩,
      fun ⟨hm1, hm2⟩ ↦ ⟨⟨m - 1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, by dsimp; omega⟩⟩
  · rcases Finpartition.isContiguousInterval_iff.mp hInt with ⟨a, b, ha, hab, hBeq⟩
    have hmem_iff (i : Fin n) : i ∈ B ↔ a ≤ i.val + 1 ∧ i.val + 1 ≤ b := by
      rw [← Finset.mem_Icc, ← hBeq, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨i, hi, rfl⟩, fun ⟨j, hj, hji⟩ ↦ inj_fin_succ n hji ▸ hj⟩
    obtain ⟨u₀, hu₀, _⟩ : ∃ i ∈ B, i.val + 1 = a :=
      Finset.mem_image.mp (hBeq ▸ Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
    have hstep : ∀ (d : ℕ) (x y : ↑(B : Set (Fin n))), x.val.val ≤ y.val.val →
        y.val.val - x.val.val = d →
        ((pathGraph n).induce (B : Set (Fin n))).Reachable x y := by
      intro d; induction d with
      | zero => intro x y _ _; obtain rfl : x = y := Subtype.ext (Fin.ext (by omega)); rfl
      | succ m ih =>
        intro x y _ _; have hxB := (hmem_iff x.val).mp x.property; have hyB :=
            (hmem_iff y.val).mp y.property
        let z₀ : Fin n := ⟨x.val.val + 1, by omega⟩
        let z : ↑(B : Set (Fin n)) := ⟨z₀, (hmem_iff z₀).mpr ⟨by dsimp [z₀]; omega,
          by dsimp [z₀]; omega⟩⟩
        exact (show ((pathGraph n).induce (B : Set (Fin n))).Adj x z from
          pathGraph_adj.mpr (Or.inl rfl)).reachable.trans
          (ih z y (by dsimp [z, z₀]; omega) (by dsimp [z, z₀]; omega))
    refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨u₀, hu₀⟩⟩⟩
    rcases le_total x.val.val y.val.val with hxy | hyx
    exacts [hstep (y.val.val - x.val.val) x y hxy rfl, (hstep (x.val.val -
        y.val.val) y x hyx rfl).symm]

/-- Canonical equivalence between the `(pathGraph n)`-compositions of `Finset.univ` and the
unrestricted interval board tilings `Finpartition.boardTilings Set.univ n` of `Finset.Icc 1 n`,
induced by shifting `i : Fin n` to `i.1 + 1`. -/
noncomputable def pathGraphCompositionsEquivBoardTilings (n : ℕ) :
    (pathGraph n).compositions Finset.univ ≃ Finpartition.boardTilings Set.univ n where
  toFun P :=
    ⟨(P.val.pushforward (fun i : Fin n ↦ i.val + 1) (fun B hB ↦ by
        rw [Finpartition.parts_comap, Finset.mem_image] at hB; rcases hB with ⟨C, hC, rfl⟩
        rcases Finpartition.mem_bot_iff.mp hC with ⟨_, hm, rfl⟩
        rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
        refine ⟨P.val.part i, P.val.part_mem.mpr (Finset.mem_univ i), fun j hj ↦ ?_⟩
        rw [Finset.mem_filter, Finset.mem_singleton] at hj
        obtain rfl : j = i := Fin.ext (Nat.succ.inj hj.2)
        exact P.val.mem_part_self.mpr (Finset.mem_univ j))).copy
        (Finset.ext fun m ↦ by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
          exact ⟨fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩,
            fun ⟨_, _⟩ ↦ ⟨⟨m - 1, by omega⟩, by dsimp; omega⟩⟩), by
      rw [Finpartition.mem_boardTilings, Finpartition.isBoardTiling_iff]; intro I hI
      rw [Finpartition.copy_parts, Finpartition.parts_pushforward, Finset.mem_image] at hI
      rcases hI with ⟨B, hB, rfl⟩
      exact ⟨connected_induce_pathGraph_iff.mp
          ((mem_compositions.mp P.property) B hB), Set.mem_univ _⟩⟩
  invFun T :=
    ⟨(T.val.copy (Finset.ext fun m ↦ by
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, _⟩ ↦ ⟨⟨m - 1, by omega⟩, by dsimp; omega⟩,
            fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩⟩)).comap (fun i : Fin n ↦ i.val + 1), by
      let hIcc : Finset.Icc 1 n =
          (Finset.univ : Finset (Fin n)).image (fun i : Fin n ↦ i.val + 1) :=
        Finset.ext fun m ↦ by
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, _⟩ ↦ ⟨⟨m - 1, by omega⟩, by dsimp; omega⟩,
            fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩⟩
      rw [mem_compositions, isComposition_iff]; intro B hB
      rw [Finpartition.parts_comap, Finpartition.copy_parts, Finset.mem_image] at hB
      rcases hB with ⟨I, hI, rfl⟩
      rw [connected_induce_pathGraph_iff,
        Finpartition.image_filter_mem_of_mem_parts (f := fun i : Fin n ↦ i.val + 1)
          (P := T.val.copy hIcc) hI]
      exact ((Finpartition.isBoardTiling_iff.mp
          (Finpartition.mem_boardTilings.mp T.property)) I hI).1⟩
  left_inv P := Subtype.ext <| Finpartition.ext <| by
    have h := congrArg Finpartition.parts
      (Finpartition.comap_pushforward (f := fun i : Fin n ↦ i.val + 1) (Q := P.val) (fun B hB ↦ by
        rw [Finpartition.parts_comap, Finset.mem_image] at hB; rcases hB with ⟨C, hC, rfl⟩
        rcases Finpartition.mem_bot_iff.mp hC with ⟨_, hm, rfl⟩
        rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
        refine ⟨P.val.part i, P.val.part_mem.mpr (Finset.mem_univ i), fun j hj ↦ ?_⟩
        rw [Finset.mem_filter, Finset.mem_singleton] at hj
        obtain rfl : j = i := Fin.ext (Nat.succ.inj hj.2)
        exact P.val.mem_part_self.mpr (Finset.mem_univ j)))
    simpa only [Finpartition.parts_comap, Finpartition.copy_parts,
      Finpartition.parts_pushforward] using h
  right_inv T := Subtype.ext <| Finpartition.ext <| by
    let hIcc : Finset.Icc 1 n = (Finset.univ : Finset (Fin n)).image (fun i : Fin n ↦ i.val + 1) :=
      Finset.ext fun m ↦ by
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, _⟩ ↦ ⟨⟨m - 1, by omega⟩, by dsimp; omega⟩,
          fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩⟩
    let T' := T.val.copy hIcc
    have h := congrArg Finpartition.parts
      (Finpartition.pushforward_comap (f := fun i : Fin n ↦ i.val + 1) T' (fun B hB ↦ by
        rw [Finpartition.parts_comap, Finset.mem_image] at hB; rcases hB with ⟨C, hC, rfl⟩
        rcases Finpartition.mem_bot_iff.mp hC with ⟨_, hm, rfl⟩
        rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
        refine ⟨(T'.comap _).part i, (T'.comap _).part_mem.mpr (Finset.mem_univ i), fun j hj ↦ ?_⟩
        rw [Finset.mem_filter, Finset.mem_singleton] at hj
        obtain rfl : j = i := Fin.ext (Nat.succ.inj hj.2)
        exact (T'.comap _).mem_part_self.mpr (Finset.mem_univ j)))
    simpa only [T', Finpartition.copy_parts, Finpartition.parts_pushforward,
      Finpartition.parts_comap] using h

/-- `SimpleGraph.pathGraphCompositionsEquivBoardTilings` preserves block counts. -/
@[simp]
theorem card_parts_pathGraphCompositionsEquivBoardTilings (n : ℕ)
    (P : (pathGraph n).compositions Finset.univ) :
    #(pathGraphCompositionsEquivBoardTilings n P).val.parts = #P.val.parts := by
  have hparts : (pathGraphCompositionsEquivBoardTilings n P).val.parts =
      P.val.parts.image (Finset.image fun i : Fin n ↦ i.val + 1) := by
    dsimp [pathGraphCompositionsEquivBoardTilings]
    rw [Finpartition.copy_parts, Finpartition.parts_pushforward]
  rw [hparts]; exact Finset.card_image_of_injective _ (Finset.image_injective (inj_fin_succ n))

@[simp]
theorem card_parts_pathGraphCompositionsEquivBoardTilings_symm (n : ℕ)
    (T : Finpartition.boardTilings Set.univ n) :
    #((pathGraphCompositionsEquivBoardTilings n).symm T).val.parts = #T.val.parts := by
  have h := card_parts_pathGraphCompositionsEquivBoardTilings n
    ((pathGraphCompositionsEquivBoardTilings n).symm T)
  rw [Equiv.apply_symm_apply] at h; exact h.symm

private lemma card_parts_boardTilingOfComposition {n : ℕ} (c : Composition n) :
    #(Finpartition.boardTilingOfComposition c).parts = c.length := by
  have hparts : (Finpartition.boardTilingOfComposition c).parts =
      Finset.univ.image (fun i : Fin c.length ↦
        Finset.Icc (c.sizeUpTo i + 1) (c.sizeUpTo (i + 1))) := by
    ext I; simp [Finpartition.mem_parts_boardTilingOfComposition, eq_comm]
  rw [hparts, Finset.card_image_of_injective, Finset.card_fin]
  intro i j hij; dsimp only at hij
  have hi_mem : c.sizeUpTo i + 1 ∈ Finset.Icc (c.sizeUpTo j + 1) (c.sizeUpTo (j + 1)) := by
    rw [← hij]; exact Finset.mem_Icc.mpr ⟨le_rfl, c.sizeUpTo_strict_mono i.isLt⟩
  have hj_mem : c.sizeUpTo j + 1 ∈ Finset.Icc (c.sizeUpTo i + 1) (c.sizeUpTo (i + 1)) := by
    rw [hij]; exact Finset.mem_Icc.mpr ⟨le_rfl, c.sizeUpTo_strict_mono j.isLt⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have := c.monotone_sizeUpTo (show (i : ℕ) + 1 ≤ j from Fin.lt_def.mp hlt)
    have := (Finset.mem_Icc.mp hj_mem).2; omega
  · rfl
  · have := c.monotone_sizeUpTo (show (j : ℕ) + 1 ≤ i from Fin.lt_def.mp hgt)
    have := (Finset.mem_Icc.mp hi_mem).2; omega

private def interiorBoundaryEmb (n : ℕ) : Fin (n - 1) ↪ Fin (n + 1) :=
  ⟨fun j ↦ ⟨j.val + 1, by omega⟩, fun _ _ h ↦ Fin.ext (by
    have hv := congrArg Fin.val h; dsimp at hv; omega)⟩

@[simp]
private lemma val_interiorBoundaryEmb (n : ℕ) (j : Fin (n - 1)) :
    (interiorBoundaryEmb n j : ℕ) = j.val + 1 := rfl

private def compositionAsSetEquivFinsetOfOneLe {n : ℕ} (hn : 1 ≤ n) :
    CompositionAsSet n ≃ Finset (Fin (n - 1)) where
  toFun d := Finset.univ.filter fun j : Fin (n - 1) ↦ interiorBoundaryEmb n j ∈ d.boundaries
  invFun s :=
    { boundaries := insert 0 (insert (Fin.last n) (s.map (interiorBoundaryEmb n)))
      zero_mem := Finset.mem_insert_self _ _
      getLast_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _) }
  left_inv d := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases hx with rfl | rfl | ⟨j, hj, rfl⟩; exacts [d.zero_mem, d.getLast_mem, hj]
    · by_cases hx0 : x = 0
      · exact Or.inl hx0
      · by_cases hxn : x = Fin.last n
        · exact Or.inr (Or.inl hxn)
        · have hxpos : 1 ≤ x.val := Nat.pos_of_ne_zero fun h ↦ hx0 (Fin.ext h)
          have hxlt : x.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ x.isLt) fun h ↦ hxn (Fin.ext h)
          have hjx : interiorBoundaryEmb n ⟨x.val - 1, by omega⟩ = x := Fin.ext (by simp; omega)
          exact Or.inr (Or.inr ⟨⟨x.val - 1, by omega⟩, hjx.symm ▸ hx, hjx⟩)
  right_inv s := Finset.ext fun j ↦ by
    have h0 : interiorBoundaryEmb n j ≠ 0 := fun h ↦ by have hv := congrArg Fin.val h; simp at hv
    have hlast : interiorBoundaryEmb n j ≠ Fin.last n := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega
    simp [h0, hlast]

private lemma length_compositionAsSetEquivFinsetOfOneLe_symm {n : ℕ} (hn : 1 ≤ n)
    (s : Finset (Fin (n - 1))) :
    ((compositionAsSetEquivFinsetOfOneLe hn).symm s).length = #s + 1 := by
  have h0 : (0 : Fin (n + 1)) ∉ insert (Fin.last n) (s.map (interiorBoundaryEmb n)) := by
    simp only [Finset.mem_insert, Finset.mem_map, not_or, not_exists, not_and]
    exact ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega,
      fun j _ h ↦ by have hv := congrArg Fin.val h; simp at hv⟩
  have hlast : Fin.last n ∉ s.map (interiorBoundaryEmb n) := by
    simp only [Finset.mem_map, not_exists, not_and]
    intro j _ h; have hv := congrArg Fin.val h; simp at hv; omega
  have hcard : #((compositionAsSetEquivFinsetOfOneLe hn).symm s).boundaries = #s + 2 := by
    change #(insert 0 (insert (Fin.last n) (s.map (interiorBoundaryEmb n)))) = #s + 2
    rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem hlast, Finset.card_map]
  have := ((compositionAsSetEquivFinsetOfOneLe hn).symm s).card_boundaries_eq_succ_length; omega

/-- For `1 ≤ k ≤ n`, the path graph `pathGraph n` has exactly `(n - 1).choose (k - 1)` compositions
into `k` connected blocks. -/
theorem card_compositionsExact_pathGraph {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    #((pathGraph n).compositionsExact Finset.univ k) = (n - 1).choose (k - 1) := by
  have hn : 1 ≤ n := hk.trans hkn
  let e₁ := pathGraphCompositionsEquivBoardTilings n
  let e₂ := Finpartition.boardTilingsEquivComposition Set.univ n
  let e₃ := compositionEquiv n; let e₄ := compositionAsSetEquivFinsetOfOneLe hn
  have hbij : #((pathGraph n).compositionsExact Finset.univ k) =
      #((Finset.univ : Finset (Fin (n - 1))).powersetCard (k - 1)) := by
    refine Finset.card_bij
      (fun P hP ↦ e₄ (e₃ (e₂ ⟨(e₁ ⟨P, compositionsExact_subset_compositions _ _ _ hP⟩).val,
        Finpartition.mem_boardTilings.mp
          (e₁ ⟨P, compositionsExact_subset_compositions _ _ _ hP⟩).property⟩).val))
      (fun P hP ↦ ?_) (fun P₁ hP₁ P₂ hP₂ heq ↦ ?_) (fun s hs ↦ ?_)
    · rcases mem_compositionsExact.mp hP with ⟨hcomp, hcard⟩
      let P' : (pathGraph n).compositions Finset.univ := ⟨P, mem_compositions.mpr hcomp⟩
      let T : {T : Finpartition (Finset.Icc 1 n) // T.IsBoardTiling Set.univ} :=
        ⟨(e₁ P').val, Finpartition.mem_boardTilings.mp (e₁ P').property⟩
      have hlenT : #T.val.parts = (e₂ T).val.length := by
        have hrec := Finpartition.boardTilingOfComposition_compositionOfBoardTiling T.property
        have hcoe : (e₂ T).val = Finpartition.compositionOfBoardTiling T.val :=
          Finpartition.coe_boardTilingsEquivComposition_apply T
        rw [← hcoe] at hrec; have hc := card_parts_boardTilingOfComposition (e₂ T).val
        rwa [hrec] at hc
      have hlen4 : (e₃ (e₂ T).val).length = #(e₄ (e₃ (e₂ T).val)) + 1 := by
        have h := length_compositionAsSetEquivFinsetOfOneLe_symm hn (e₄ (e₃ (e₂ T).val))
        rwa [Equiv.symm_apply_apply] at h
      have hlen3 : (e₃ (e₂ T).val).length = (e₂ T).val.length :=
          Composition.toCompositionAsSet_length _
      have hpcard : #T.val.parts = k :=
        (card_parts_pathGraphCompositionsEquivBoardTilings n P').trans hcard
      rw [Finset.mem_powersetCard]; refine ⟨Finset.subset_univ _, ?_⟩
      change #(e₄ (e₃ (e₂ T).val)) = k - 1; omega
    · have h₂ := e₂.injective (Subtype.ext (e₃.injective (e₄.injective heq)))
      have hval : (e₁ ⟨P₁, compositionsExact_subset_compositions _ _ _ hP₁⟩).val =
          (e₁ ⟨P₂, compositionsExact_subset_compositions _ _ _ hP₂⟩).val :=
        @congrArg {T : Finpartition (Finset.Icc 1 n) // T.IsBoardTiling Set.univ} _ _ _
          Subtype.val h₂
      exact congrArg Subtype.val (e₁.injective (Subtype.ext hval))
    · rw [Finset.mem_powersetCard] at hs
      let d := e₄.symm s; let c := e₃.symm d
      let T := e₂.symm ⟨c, fun _ _ ↦ Set.mem_univ _⟩
      let P' := e₁.symm ⟨T.val, Finpartition.mem_boardTilings.mpr T.property⟩
      refine ⟨P'.val, mem_compositionsExact.mpr ⟨mem_compositions.mp P'.property, ?_⟩, ?_⟩
      · rw [card_parts_pathGraphCompositionsEquivBoardTilings_symm]
        have hTcoe : T.val = Finpartition.boardTilingOfComposition c :=
          Finpartition.coe_boardTilingsEquivComposition_symm_apply ⟨c, fun _ _ ↦ Set.mem_univ _⟩
        change #T.val.parts = k; rw [hTcoe, card_parts_boardTilingOfComposition]
        have hcd : c.length = d.length := CompositionAsSet.toComposition_length d
        have hds : d.length = #s + 1 := length_compositionAsSetEquivFinsetOfOneLe_symm hn s
        have hscard : #s = k - 1 := hs.2; omega
      · simp [P', T, c, d, e₁, e₂, e₃, e₄,
          Finpartition.compositionOfBoardTiling_boardTilingOfComposition]
  rw [hbij, Finset.card_powersetCard, Finset.card_fin]

/-- For `1 ≤ n`, the path graph `pathGraph n` has exactly `2 ^ (n - 1)` compositions in total. -/
theorem card_compositions_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    #((pathGraph n).compositions Finset.univ) = 2 ^ (n - 1) := by
  rw [card_compositions_eq_sum_card_compositionsExact, Finset.card_fin, Finset.sum_range_succ']
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [compositionsExact_zero_of_nonempty hne, Finset.card_empty, add_zero]
  have hsum : ∑ j ∈ Finset.range n, #((pathGraph n).compositionsExact Finset.univ (j + 1)) =
      ∑ j ∈ Finset.range n, (n - 1).choose j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.mem_range] at hj
      simpa using card_compositionsExact_pathGraph (n := n) (k := j + 1) (by omega) (by omega)
  rw [hsum, show Finset.range n = Finset.range ((n - 1) + 1) from congrArg Finset.range (by omega),
    Nat.sum_range_choose]

end PathGraphCompositions

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- `pathGraph 3` has exactly `2` compositions into `2` connected blocks (`{{0, 1}, {2}}` and
`{{0}, {1, 2}}`). -/
theorem card_compositionsExact_pathGraph_three :
    #((pathGraph 3).compositionsExact Finset.univ 2) = 2 :=
  (card_compositionsExact_pathGraph (n := 3) (k := 2) (by omega) (by omega)).trans (by decide)

/-- `pathGraph 3` has `4` compositions in total. -/
theorem card_compositions_pathGraph_three :
    #((pathGraph 3).compositions Finset.univ) = 4 :=
  (card_compositions_pathGraph (n := 3) (by omega)).trans (by norm_num)

/-- The edgeless graph `⊥ : SimpleGraph (Fin 3)` has `{⊥}` as its unique composition. -/
theorem compositions_bot_fin_three :
    (⊥ : SimpleGraph (Fin 3)).compositions Finset.univ = {⊥} :=
  compositions_bot_graph Finset.univ

/-- The complete graph `⊤ : SimpleGraph (Fin 3)` has `5` compositions (all `B_3 = 5` set partitions
of `Fin 3`, strictly exceeding the `4` compositions of `pathGraph 3` by `{{0, 2}, {1}}`). -/
theorem card_compositions_top_fin_three :
    #((⊤ : SimpleGraph (Fin 3)).compositions Finset.univ) = 5 := by
  let P₀₂ : Finpartition (Finset.univ : Finset (Fin 3)) :=
    Finpartition.pairPartition Finset.univ 0 2 (Finset.subset_univ _)
  have hnot : P₀₂ ∉ (pathGraph 3).compositions Finset.univ := by
    rw [mem_compositions, isComposition_iff]; intro hP
    have h02 : ({0, 2} : Finset (Fin 3)) ∈ P₀₂.parts :=
      Finpartition.mem_parts_pairPartition.mpr (Or.inl rfl)
    rcases Finpartition.isContiguousInterval_iff.mp
      (connected_induce_pathGraph_iff.mp (hP _ h02)) with ⟨a, b, _, _, heq⟩
    have h1 : 1 ∈ Finset.Icc a b := heq ▸ Finset.mem_image.mpr ⟨0, by simp, rfl⟩
    have h3 : 3 ∈ Finset.Icc a b := heq ▸ Finset.mem_image.mpr ⟨2, by simp, rfl⟩
    have h2 : 2 ∈ (({0, 2} : Finset (Fin 3)).image fun i : Fin 3 ↦ i.val + 1) := by
      rw [heq]; rw [Finset.mem_Icc] at h1 h3 ⊢; omega
    revert h2; decide
  have heq : (⊤ : SimpleGraph (Fin 3)).compositions Finset.univ =
      insert P₀₂ ((pathGraph 3).compositions Finset.univ) := Finset.ext fun P ↦ by
    simp only [compositions_top_graph, Finset.mem_univ, Finset.mem_insert, mem_compositions,
      true_iff]
    by_cases hcomp : (pathGraph 3).IsComposition P
    · exact Or.inr hcomp
    · refine Or.inl ?_; rw [isComposition_iff] at hcomp; push Not at hcomp
      rcases hcomp with ⟨B, hB, hnotConn⟩; rw [connected_induce_pathGraph_iff] at hnotConn
      have hB02 : B = {0, 2} := by
        have hcheck : ∀ C : Finset (Fin 3), C.Nonempty → C ≠ {0, 2} →
            Finpartition.IsContiguousInterval (C.image fun i : Fin 3 ↦ i.val + 1) := by decide
        by_contra hne; exact hnotConn (hcheck B (P.nonempty_of_mem_parts hB) hne)
      subst hB02; ext C; rw [Finpartition.mem_parts_pairPartition]
      refine ⟨fun hC ↦ ?_, fun hC ↦ ?_⟩
      · by_cases hC02 : C = {0, 2}
        · exact Or.inl hC02
        · rcases P.nonempty_of_mem_parts hC with ⟨x, hxC⟩
          have hxnot : x ∉ ({0, 2} : Finset (Fin 3)) := fun hx02 ↦
            hC02 (P.eq_of_mem_parts hC hB hxC hx02)
          have hx1 : x = 1 := by fin_cases x <;> simp_all
          subst hx1
          refine Or.inr ⟨1, by decide, Finset.ext fun y ↦ ⟨fun hy1 ↦
            Finset.mem_singleton.mp hy1 ▸ hxC, fun hyC ↦ ?_⟩⟩
          have hynot : y ∉ ({0, 2} : Finset (Fin 3)) := fun hy02 ↦
            hC02 (P.eq_of_mem_parts hC hB hyC hy02)
          fin_cases y <;> simp_all
      · rcases hC with rfl | ⟨k, hk, rfl⟩
        · exact hB
        · have hk1 : k = 1 := by fin_cases k <;> simp_all
          subst hk1
          rcases P.exists_mem (Finset.mem_univ (1 : Fin 3)) with ⟨D, hD, h1D⟩
          have hDne : D ≠ {0, 2} := fun h ↦ by subst h; simp at h1D
          have hDeq : D = {1} := Finset.ext fun y ↦ ⟨fun hyD ↦ by
            have hynot : y ∉ ({0, 2} : Finset (Fin 3)) := fun hy02 ↦
              hDne (P.eq_of_mem_parts hD hB hyD hy02)
            fin_cases y <;> simp_all, fun hy1 ↦ Finset.mem_singleton.mp hy1 ▸ h1D⟩
          exact hDeq ▸ hD
  rw [heq, Finset.card_insert_of_notMem hnot, card_compositions_pathGraph_three]

/-- **Sharpness counterexample** for `Connected.induce_sdiff_of_isClique_boundary`: in `pathGraph 3`
with `B = Set.univ`, `S = {1}`, and `N = {0, 2}`, `(pathGraph 3).induce B` is connected, `S` and `N`
are disjoint, every edge exiting `S` lands in `N`, and `B \ S` is nonempty, yet `N` is not a clique
and `(pathGraph 3).induce (B \ S)` is disconnected. -/
theorem not_connected_induce_sdiff_of_non_clique :
    ((pathGraph 3).induce (Set.univ : Set (Fin 3))).Connected ∧
      Disjoint ({(1 : Fin 3)} : Set (Fin 3)) ({(0 : Fin 3), (2 : Fin 3)} : Set (Fin 3)) ∧
      (∀ ⦃x s : Fin 3⦄, x ∉ ({(1 : Fin 3)} : Set (Fin 3)) →
        s ∈ ({(1 : Fin 3)} : Set (Fin 3)) → (pathGraph 3).Adj x s →
        x ∈ ({(0 : Fin 3), (2 : Fin 3)} : Set (Fin 3))) ∧
      ((Set.univ : Set (Fin 3)) \ {(1 : Fin 3)}).Nonempty ∧
      ¬(pathGraph 3).IsClique ({(0 : Fin 3), (2 : Fin 3)} : Set (Fin 3)) ∧
      ¬((pathGraph 3).induce ((Set.univ : Set (Fin 3)) \ {(1 : Fin 3)})).Connected := by
  refine ⟨(induceUnivIso (pathGraph 3)).connected_iff.mpr (connected_pathGraph_add_one 2),
    by simp, ?_, ⟨0, by simp⟩, ?_, ?_⟩
  · intro x s hx hs hadj; fin_cases x <;> fin_cases s <;> simp_all [pathGraph_adj]
  · intro hClique
    have hadj := hClique (by simp : (0 : Fin 3) ∈ ({0, 2} : Set (Fin 3)))
      (by simp : (2 : Fin 3) ∈ ({0, 2} : Set (Fin 3))) (by decide)
    simp [pathGraph_adj] at hadj
  · intro hConn
    obtain ⟨w₀⟩ := hConn ⟨0, by simp⟩ ⟨2, by simp⟩
    have h1 : (1 : Fin 3) ∈ (Walk.support (G := pathGraph 3)
        (w₀.map (SimpleGraph.Embedding.induce ((Set.univ : Set (Fin 3)) \ {(1 : Fin 3)})).toHom)) :=
      Walk.mem_support_hasse_of_ge_of_le
        (w₀.map (SimpleGraph.Embedding.induce ((Set.univ : Set (Fin 3)) \ {(1 : Fin 3)})).toHom)
        (x := (1 : Fin 3)) (by decide) (by decide)
    rw [Walk.support_map, List.mem_map] at h1
    rcases h1 with ⟨z, _, hz⟩
    have hz' : z.val = 1 := hz; have hz2 := z.property; rw [hz'] at hz2; simp at hz2

end Witnesses

end SimpleGraph
