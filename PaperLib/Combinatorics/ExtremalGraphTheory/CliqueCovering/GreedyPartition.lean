module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Greedy Clique Partitions of Finite Graphs

This module formalizes greedy clique partitions of finite simple graphs, following Lovász (1968),
Dau, Milenkovic, and Puleo (2020), and Chen, He, and Xie (2025). A greedy clique partition of a
graph `G` is an ordered list `L = [A₀, A₁, ..., A_{p-1}]` of nonempty pairwise disjoint vertex
cliques covering `V` such that each block `Aᵢ` achieves the maximum cardinality among all cliques in
`G` disjoint from `A₀, ..., A_{i-1}`.

## Main definitions

- `PaperLib.SimpleGraph.IsGreedyCliquePartition`: greedy clique partition predicate on
  `L : List (Finset V)`, with `PaperLib.SimpleGraph.isGreedyCliquePartition_def`,
  `PaperLib.SimpleGraph.isGreedyCliquePartition_iff`,
  `PaperLib.SimpleGraph.isGreedyCliquePartition_nil_iff`, and
  `PaperLib.SimpleGraph.Iso.isGreedyCliquePartition_iff`.

## Main results

- Partition and monotonicity API: `PaperLib.SimpleGraph.IsGreedyCliquePartition.disjoint_getElem`,
  `PaperLib.SimpleGraph.IsGreedyCliquePartition.card_antitone`,
  `PaperLib.SimpleGraph.IsGreedyCliquePartition.card_le_cliqueFree`,
  `PaperLib.SimpleGraph.IsGreedyCliquePartition.sum_card_eq`,
  `PaperLib.SimpleGraph.IsGreedyCliquePartition.length_eq_zero_iff`,
  `PaperLib.SimpleGraph.IsGreedyCliquePartition.length_pos`.
- Existence: `PaperLib.SimpleGraph.exists_isGreedyCliquePartition`.
- Structural properties (Dau–Milenkovic–Puleo Lemma 1 / Chen–He–Xie Proposition 3.2):
  `PaperLib.SimpleGraph.IsGreedyCliquePartition.exists_not_adj_of_lt`,
  `PaperLib.SimpleGraph.IsGreedyCliquePartition.card_neighborFinset_inter_lt`,
  `PaperLib.SimpleGraph.IsGreedyCliquePartition.length_le_card_sub_minDegree`,
  `PaperLib.SimpleGraph.IsGreedyCliquePartition.cliqueFree_induce_tail`,
  `PaperLib.SimpleGraph.IsGreedyCliquePartition.cliqueFree_induce_tail_of_lt`.
- Concrete witnesses on `cycleGraph 4` and `cycleGraph 5`:
  `PaperLib.SimpleGraph.isGreedyCliquePartition_cycleGraph_four`,
  `PaperLib.SimpleGraph.not_isGreedyCliquePartition_cycleGraph_four_singletons`,
  `PaperLib.SimpleGraph.not_isGreedyCliquePartition_cycleGraph_four_nonadj`,
  `PaperLib.SimpleGraph.isGreedyCliquePartition_cycleGraph_five`,
  `PaperLib.SimpleGraph.not_isGreedyCliquePartition_cycleGraph_five_reversed`.

## References

- Paul Erdős, A. W. Goodman, and Louis Pósa, *The Representation of a Graph by Set Intersections*,
  Canadian Journal of Mathematics (1966), DOI: 10.4153/cjm-1966-014-3.
- James Orlin, *Contentment in graph theory: Covering graphs with cliques*,
  Indagationes Mathematicae (1977), DOI: 10.1016/1385-7258(77)90055-5.
- Béla Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics 184, Springer (1998),
  DOI: 10.1007/978-1-4612-0619-4.
- Reinhard Diestel, *Graph Theory*, Graduate Texts in Mathematics 173, Springer (2025),
  DOI: 10.1007/978-3-662-70107-2.
* Yihan Chen, Jialin He, Tianying Xie, *On the $4$-clique cover number of graphs*,
  arXiv:2506.10478 (2025) (source licensed under CC BY 4.0).

## Tags

combinatorics, extremal graph theory, simple graph, clique covering, greedy clique partition
-/

public section

open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Definition and Basic Partition API -/

section Basic

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A **greedy clique partition** of a simple graph `G` is an ordered list `L` of nonempty,
pairwise disjoint finite cliques covering `V` such that each `L[i]` has maximum cardinality among
all finite cliques disjoint from `L[0], ..., L[i - 1]`. -/
@[ext] structure IsGreedyCliquePartition (G : SimpleGraph V) (L : List (Finset V)) : Prop where
  /-- Every block in `L` is nonempty. -/
  nonempty_mem : ∀ A ∈ L, A.Nonempty
  /-- Every block in `L` induces a clique in `G`. -/
  isClique_mem : ∀ A ∈ L, G.IsClique (A : Set V)
  /-- Blocks at distinct list indices are disjoint. -/
  pairwise_disjoint : L.Pairwise Disjoint
  /-- Every vertex of `G` lies in at least one block of `L`. -/
  mem_exists : ∀ v : V, ∃ A ∈ L, v ∈ A
  /-- Each block `L[i]` achieves the maximum size among cliques disjoint from earlier blocks. -/
  maximal_step : ∀ (i : Fin L.length) (C : Finset V),
    (∀ j : Fin L.length, j < i → Disjoint C L[j]) → G.IsClique (C : Set V) → C.card ≤ L[i].card

/-- Characterization of `PaperLib.SimpleGraph.IsGreedyCliquePartition` as a conjunction of its
five axioms. -/
lemma isGreedyCliquePartition_def (G : SimpleGraph V) (L : List (Finset V)) :
    IsGreedyCliquePartition G L ↔
      (∀ A ∈ L, A.Nonempty) ∧
      (∀ A ∈ L, G.IsClique (A : Set V)) ∧
      L.Pairwise Disjoint ∧
      (∀ v : V, ∃ A ∈ L, v ∈ A) ∧
      (∀ (i : Fin L.length) (C : Finset V),
        (∀ j : Fin L.length, j < i → Disjoint C L[j]) →
          G.IsClique (C : Set V) → C.card ≤ L[i].card) :=
  ⟨fun h ↦ ⟨h.nonempty_mem, h.isClique_mem, h.pairwise_disjoint, h.mem_exists, h.maximal_step⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Logical characterization of `PaperLib.SimpleGraph.IsGreedyCliquePartition`. -/
@[grind =]
theorem isGreedyCliquePartition_iff {L : List (Finset V)} :
    IsGreedyCliquePartition G L ↔
      (∀ A ∈ L, A.Nonempty) ∧
      (∀ A ∈ L, G.IsClique (A : Set V)) ∧
      L.Pairwise Disjoint ∧
      (∀ v : V, ∃ A ∈ L, v ∈ A) ∧
      (∀ (i : Fin L.length) (C : Finset V),
        (∀ j : Fin L.length, j < i → Disjoint C L[j]) →
          G.IsClique (C : Set V) → C.card ≤ L[i].card) :=
  isGreedyCliquePartition_def G L

/-- The empty list is a greedy clique partition of `G` if and only if `V` is empty. -/
@[simp]
theorem isGreedyCliquePartition_nil_iff : IsGreedyCliquePartition G [] ↔ IsEmpty V := by
  refine ⟨fun h ↦ ⟨fun v ↦ ?_⟩, fun h ↦ ⟨by simp, by simp, List.Pairwise.nil, fun v ↦ h.elim v,
    fun i ↦ Fin.elim0 i⟩⟩
  obtain ⟨_, hmem, _⟩ := h.mem_exists v
  exact List.not_mem_nil hmem

/-- Every indexed block `L[i]` of a greedy clique partition is nonempty. -/
theorem IsGreedyCliquePartition.nonempty_getElem {L : List (Finset V)}
    (hL : IsGreedyCliquePartition G L) (i : Fin L.length) : L[i].Nonempty :=
  hL.nonempty_mem L[i] (List.getElem_mem i.isLt)

/-- Every indexed block `L[i]` of a greedy clique partition is a clique in `G`. -/
theorem IsGreedyCliquePartition.isClique_getElem {L : List (Finset V)}
    (hL : IsGreedyCliquePartition G L) (i : Fin L.length) : G.IsClique (L[i] : Set V) :=
  hL.isClique_mem L[i] (List.getElem_mem i.isLt)

/-- Every block of a greedy clique partition has positive cardinality. -/
theorem IsGreedyCliquePartition.card_pos_getElem {L : List (Finset V)}
    (hL : IsGreedyCliquePartition G L) (i : Fin L.length) : 0 < L[i].card :=
  (hL.nonempty_getElem i).card_pos

/-- Distinct positions in a greedy clique partition carry disjoint vertex finsets. -/
theorem IsGreedyCliquePartition.disjoint_getElem {L : List (Finset V)}
    (hL : IsGreedyCliquePartition G L) {i j : Fin L.length} (hij : i ≠ j) :
    Disjoint L[i] L[j] := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact List.pairwise_iff_getElem.mp hL.pairwise_disjoint i.val j.val i.isLt j.isLt hlt
  · exact (List.pairwise_iff_getElem.mp hL.pairwise_disjoint j.val i.val j.isLt i.isLt hgt).symm

/-- Every vertex belongs to `L[i]` for some index `i : Fin L.length`. -/
theorem IsGreedyCliquePartition.exists_fin_mem {L : List (Finset V)}
    (hL : IsGreedyCliquePartition G L) (v : V) : ∃ i : Fin L.length, v ∈ L[i] := by
  obtain ⟨A, hA, hv⟩ := hL.mem_exists v
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
  exact ⟨⟨i, hi⟩, hv⟩

/-- Block cardinalities in a greedy clique partition are antitone with respect to list index. -/
theorem IsGreedyCliquePartition.card_antitone {L : List (Finset V)}
    (hL : IsGreedyCliquePartition G L) {i j : Fin L.length} (hij : i ≤ j) :
    L[j].card ≤ L[i].card :=
  hL.maximal_step i L[j]
    (fun k hki ↦ hL.disjoint_getElem (ne_of_gt (lt_of_lt_of_le hki hij)))
    (hL.isClique_getElem j)

/-- The initial block `L[0]` of a nonempty greedy clique partition bounds every finite clique's
size. -/
theorem IsGreedyCliquePartition.card_le_head {L : List (Finset V)}
    (hL : IsGreedyCliquePartition G L) (h0 : 0 < L.length) {C : Finset V}
    (hC : G.IsClique (C : Set V)) : C.card ≤ L[0].card :=
  hL.maximal_step ⟨0, h0⟩ C (fun j hj ↦ absurd hj (Nat.not_lt_zero j.val)) hC

/-- If `G` is `r`-clique-free, every block in a greedy clique partition has size strictly less
than `r`. -/
theorem IsGreedyCliquePartition.card_le_cliqueFree {L : List (Finset V)}
    (hL : IsGreedyCliquePartition G L) {r : ℕ} (hr : G.CliqueFree r) :
    ∀ A ∈ L, A.card < r := by
  intro A hA
  by_contra! hge
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq hge
  exact hr B ⟨(hL.isClique_mem A hA).subset hBA, hBcard⟩

/-- On an empty vertex type, any greedy clique partition has length `0`. -/
theorem IsGreedyCliquePartition.length_eq_zero_iff [IsEmpty V] {L : List (Finset V)}
    (hL : IsGreedyCliquePartition G L) : L.length = 0 ↔ True := by
  simp only [iff_true, List.length_eq_zero_iff]
  by_contra hne
  obtain ⟨A, hA⟩ := List.exists_mem_of_ne_nil L hne
  obtain ⟨v, _⟩ := hL.nonempty_mem A hA
  exact IsEmpty.false v

/-- On a nonempty vertex type, any greedy clique partition has positive length. -/
theorem IsGreedyCliquePartition.length_pos [Nonempty V] {L : List (Finset V)}
    (hL : IsGreedyCliquePartition G L) : 0 < L.length := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨i, _⟩ := hL.exists_fin_mem v
  exact Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt

private lemma sum_attach_fin_eq_sum_map {α : Type*} (L : List α) (f : α → ℕ) :
    (∑ i : Fin L.length, f L[i]) = (L.map f).sum := by simp

/-- The block sizes of a greedy clique partition of a finite graph sum to `Fintype.card V`. -/
theorem IsGreedyCliquePartition.sum_card_eq [Fintype V] {L : List (Finset V)}
    (hL : IsGreedyCliquePartition G L) : (L.map Finset.card).sum = Fintype.card V := by
  classical
  rw [← sum_attach_fin_eq_sum_map L Finset.card]
  have hpw : Set.Pairwise (↑(Finset.univ : Finset (Fin L.length)))
      (fun i j : Fin L.length ↦ Disjoint L[i] L[j]) :=
    fun _ _ _ _ hij ↦ hL.disjoint_getElem hij
  rw [← Finset.card_biUnion hpw]
  have huniv : (Finset.univ : Finset (Fin L.length)).biUnion (fun i ↦ L[i]) = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hL.exists_fin_mem v
  rw [huniv, Finset.card_univ]

/-- Graph isomorphisms transport greedy clique partitions via `Finset.map e.toEquiv.toEmbedding`. -/
theorem Iso.isGreedyCliquePartition_iff (e : G ≃g H) {L : List (Finset V)} :
    IsGreedyCliquePartition G L ↔
      IsGreedyCliquePartition H (L.map (Finset.map e.toEquiv.toEmbedding)) := by
  let f : V ↪ W := e.toEquiv.toEmbedding
  let finv : W ↪ V := e.symm.toEquiv.toEmbedding
  have hClique : ∀ C : Finset V, G.IsClique (C : Set V) ↔ H.IsClique (C.map f : Set W) := by
    intro C
    refine ⟨fun h x hx y hy hne ↦ ?_, fun h x hx y hy hne ↦ ?_⟩
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
      exact e.map_adj_iff.mpr (h hx' hy' fun hEq ↦ hne (congrArg f hEq))
    · exact e.map_adj_iff.mp (h (Finset.mem_map_of_mem f hx) (Finset.mem_map_of_mem f hy)
        (f.injective.ne hne))
  have hDisj : ∀ A B : Finset V, Disjoint (A.map f) (B.map f) ↔ Disjoint A B := by
    intro A B
    refine ⟨fun h ↦ Finset.disjoint_left.mpr fun x hxA hxB ↦
      Finset.disjoint_left.mp h (Finset.mem_map_of_mem f hxA) (Finset.mem_map_of_mem f hxB),
      fun h ↦ Finset.disjoint_left.mpr fun w hwA hwB ↦ ?_⟩
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_map.mp hwA
    obtain ⟨y, hyB, hfy⟩ := Finset.mem_map.mp hwB
    exact Finset.disjoint_left.mp h hxA (f.injective hfy ▸ hyB)
  refine ⟨fun hL ↦ ⟨fun B hB ↦ ?_, fun B hB ↦ ?_, ?_, fun w ↦ ?_, fun i D hD hDcl ↦ ?_⟩,
    fun hL ↦ ⟨fun A hA ↦ ?_, fun A hA ↦ ?_, ?_, fun v ↦ ?_, fun i C hC hCcl ↦ ?_⟩⟩
  · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB; exact (hL.nonempty_mem A hA).map
  · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB; exact (hClique A).mp (hL.isClique_mem A hA)
  · rw [List.pairwise_map]; exact hL.pairwise_disjoint.imp fun {A B} hAB ↦ (hDisj A B).mpr hAB
  · obtain ⟨A, hA, hw⟩ := hL.mem_exists (e.symm w)
    have hfw : f (e.symm w) = w := e.apply_symm_apply w
    exact ⟨A.map f, List.mem_map_of_mem hA, hfw ▸ Finset.mem_map_of_mem f hw⟩
  · let i' : Fin L.length := ⟨i.val, List.length_map (f := Finset.map f) ▸ i.isLt⟩
    have hmap : (D.map finv).map f = D := by
      ext w; simp only [Finset.mem_map, f, finv, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨u, ⟨z, hz, hzu⟩, huw⟩ ↦ by rw [← huw, ← hzu, e.apply_symm_apply]; exact hz,
        fun hw ↦ ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩⟩
    have hD'cl : G.IsClique (D.map finv : Set V) := by rw [hClique, hmap]; exact hDcl
    have hD'disj : ∀ j : Fin L.length, j < i' → Disjoint (D.map finv) L[j] := fun j hj ↦ by
      rw [← hDisj, hmap]
      simpa using hD ⟨j.val, (List.length_map (f := Finset.map f)).symm ▸ j.isLt⟩ hj
    simpa using hL.maximal_step i' (D.map finv) hD'disj hD'cl
  · obtain ⟨w, hw⟩ := hL.nonempty_mem (A.map f) (List.mem_map_of_mem hA)
    obtain ⟨v, hv, _⟩ := Finset.mem_map.mp hw; exact ⟨v, hv⟩
  · exact (hClique A).mpr (hL.isClique_mem (A.map f) (List.mem_map_of_mem hA))
  · have hpw := hL.pairwise_disjoint; rw [List.pairwise_map] at hpw
    exact hpw.imp fun {A B} hAB ↦ (hDisj A B).mp hAB
  · obtain ⟨B, hB, hv⟩ := hL.mem_exists (e v); obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    obtain ⟨u, hu, hEq⟩ := Finset.mem_map.mp hv; exact ⟨A, hA, e.injective hEq ▸ hu⟩
  · let i' : Fin (L.map (Finset.map f)).length :=
      ⟨i.val, (List.length_map (f := Finset.map f)).symm ▸ i.isLt⟩
    have hC'disj : ∀ j : Fin (L.map (Finset.map f)).length, j < i' →
        Disjoint (C.map f) (L.map (Finset.map f))[j] := fun j hj ↦ by
      simpa [hDisj] using hC ⟨j.val, List.length_map (f := Finset.map f) ▸ j.isLt⟩ hj
    simpa using hL.maximal_step i' (C.map f) hC'disj ((hClique C).mp hCcl)

end Basic

/-! ### 2. Existence for Every Finite Simple Graph -/

section Existence

private lemma exists_max_clique_subset {V : Type*} (G : SimpleGraph V)
    {S : Finset V} (hS : S.Nonempty) :
    ∃ A : Finset V, A ⊆ S ∧ A.Nonempty ∧ G.IsClique (A : Set V) ∧
      ∀ C : Finset V, C ⊆ S → G.IsClique (C : Set V) → C.card ≤ A.card := by
  classical
  let cliques : Finset (Finset V) := S.powerset.filter fun C ↦ G.IsClique (C : Set V)
  obtain ⟨v, hv⟩ := hS
  have hmem_v : ({v} : Finset V) ∈ cliques :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hv), by simp⟩
  obtain ⟨A, hA, hmax⟩ := cliques.exists_max_image Finset.card ⟨{v}, hmem_v⟩
  obtain ⟨hAS, hAcl⟩ := Finset.mem_filter.mp hA
  have hAS' : A ⊆ S := Finset.mem_powerset.mp hAS
  have hpos : 1 ≤ A.card := by simpa using hmax {v} hmem_v
  refine ⟨A, hAS', Finset.card_pos.mp hpos, hAcl, fun C hCS hCcl ↦ ?_⟩
  exact hmax C (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCS, hCcl⟩)

private lemma exists_greedy_on_finset {V : Type*} (G : SimpleGraph V) :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n →
      ∃ L : List (Finset V),
        (∀ A ∈ L, A.Nonempty) ∧
        (∀ A ∈ L, G.IsClique (A : Set V)) ∧
        L.Pairwise Disjoint ∧
        (∀ v : V, v ∈ S ↔ ∃ A ∈ L, v ∈ A) ∧
        (∀ (i : Fin L.length) (C : Finset V), C ⊆ S →
          (∀ j : Fin L.length, j < i → Disjoint C L[j]) →
          G.IsClique (C : Set V) → C.card ≤ L[i].card) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hScard
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨[], by simp, by simp, List.Pairwise.nil, by simp, fun i ↦ Fin.elim0 i⟩
    · obtain ⟨A, hAS, hAne, hAcl, hAmax⟩ := exists_max_clique_subset G hSne
      have hcard_lt : (S \ A).card < n := by
        rw [← hScard, Finset.card_sdiff_of_subset hAS]
        have h1 : 0 < A.card := hAne.card_pos
        have h2 : A.card ≤ S.card := Finset.card_le_card hAS
        omega
      obtain ⟨L', hL'ne, hL'cl, hL'pw, hL'cov, hL'max⟩ := ih (S \ A).card hcard_lt (S \ A) rfl
      refine ⟨A :: L', ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨hAne, hL'ne⟩
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨hAcl, hL'cl⟩
      · rw [List.pairwise_cons]
        refine ⟨fun B hB ↦ Finset.disjoint_left.mpr fun x hxA hxB ↦ ?_, hL'pw⟩
        have hxSA : x ∈ S \ A := (hL'cov x).mpr ⟨B, hB, hxB⟩
        exact (Finset.mem_sdiff.mp hxSA).2 hxA
      · intro v
        simp only [List.mem_cons, exists_eq_or_imp]
        refine ⟨fun hvS ↦ ?_, fun h ↦ ?_⟩
        · by_cases hvA : v ∈ A
          · exact Or.inl hvA
          · exact Or.inr ((hL'cov v).mp (Finset.mem_sdiff.mpr ⟨hvS, hvA⟩))
        · rcases h with hvA | hB
          · exact hAS hvA
          · exact (Finset.mem_sdiff.mp ((hL'cov v).mpr hB)).1
      · intro i C hCS hCdisj hCcl
        rcases i with ⟨_ | k, hk⟩
        · exact hAmax C hCS hCcl
        · have hk' : k < L'.length := Nat.lt_of_succ_lt_succ hk
          have hCA : Disjoint C A := hCdisj ⟨0, Nat.zero_lt_succ _⟩ (Nat.zero_lt_succ k)
          have hCSA : C ⊆ S \ A := fun x hxC ↦
            Finset.mem_sdiff.mpr ⟨hCS hxC, Finset.disjoint_left.mp hCA hxC⟩
          exact hL'max ⟨k, hk'⟩ C hCSA
            (fun j hj ↦ hCdisj ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Nat.succ_lt_succ hj)) hCcl

/-- Every simple graph on a finite vertex type admits a greedy clique partition. -/
theorem exists_isGreedyCliquePartition {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ L : List (Finset V), IsGreedyCliquePartition G L := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨L, hne, hcl, hpw, hcov, hmax⟩ :=
    exists_greedy_on_finset G (Fintype.card V) Finset.univ Finset.card_univ
  exact ⟨L, hne, hcl, hpw, fun v ↦ (hcov v).mp (Finset.mem_univ v),
    fun i C hdisj hCcl ↦ hmax i C (Finset.subset_univ C) hdisj hCcl⟩

end Existence

/-! ### 3. Structural Properties (Dau–Milenkovic–Puleo Lemma 1 / Chen–He–Xie Proposition 3.2) -/

section Structural

variable {V : Type*} {G : SimpleGraph V}

/-- **Dau–Milenkovic–Puleo Lemma 1(a) / Chen–He–Xie Proposition 3.2(a)**: in any greedy clique
partition `L` of `G`, for `i < j`, every vertex `v ∈ L[j]` has at least one non-neighbor in
`L[i]`. Otherwise `insert v L[i]` would be a larger clique disjoint from `L[0], ..., L[i - 1]`. -/
theorem IsGreedyCliquePartition.exists_not_adj_of_lt {L : List (Finset V)}
    (hL : IsGreedyCliquePartition G L) {i j : Fin L.length} (hij : i < j)
    {v : V} (hv : v ∈ L[j]) : ∃ u ∈ L[i], ¬ G.Adj u v := by
  classical
  by_contra! hadj
  have hv_notMem : v ∉ L[i] :=
    Finset.disjoint_right.mp (hL.disjoint_getElem (ne_of_lt hij)) hv
  let C : Finset V := insert v L[i]
  have hCcl : G.IsClique (C : Set V) := by
    rw [Finset.coe_insert]
    exact (hL.isClique_getElem i).insert fun u hu _ ↦ (hadj u hu).symm
  have hCdisj : ∀ k : Fin L.length, k < i → Disjoint C L[k] := by
    intro k hki
    rw [Finset.disjoint_insert_left]
    refine ⟨?_, (hL.disjoint_getElem (ne_of_lt hki)).symm⟩
    exact Finset.disjoint_right.mp (hL.disjoint_getElem (ne_of_lt (hki.trans hij))) hv
  have hle : C.card ≤ L[i].card := hL.maximal_step i C hCdisj hCcl
  rw [Finset.card_insert_of_notMem hv_notMem] at hle
  omega

/-- For `i < j` and `v ∈ L[j]`, `v` has at most `L[i].card - 1` neighbors in `L[i]`. -/
theorem IsGreedyCliquePartition.card_neighborFinset_inter_lt [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {L : List (Finset V)} (hL : IsGreedyCliquePartition G L)
    {i j : Fin L.length} (hij : i < j) {v : V} (hv : v ∈ L[j]) :
    (G.neighborFinset v ∩ L[i]).card ≤ L[i].card - 1 := by
  obtain ⟨u, hu, hnadj⟩ := hL.exists_not_adj_of_lt hij hv
  have hsub : G.neighborFinset v ∩ L[i] ⊆ L[i].erase u := by
    intro w hw
    obtain ⟨hwN, hwL⟩ := Finset.mem_inter.mp hw
    refine Finset.mem_erase.mpr ⟨fun hwu ↦ hnadj ?_, hwL⟩
    rw [← hwu]
    exact ((mem_neighborFinset G v w).mp hwN).symm
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hu)

/-- **Dau–Milenkovic–Puleo Lemma 1(b) / Chen–He–Xie Proposition 3.2(b)**: the number of blocks in
any greedy clique partition `L` of a finite simple graph `G` satisfies
`L.length ≤ Fintype.card V - G.minDegree`. -/
theorem IsGreedyCliquePartition.length_le_card_sub_minDegree [Fintype V] [DecidableRel G.Adj]
    {L : List (Finset V)} (hL : IsGreedyCliquePartition G L) :
    L.length ≤ Fintype.card V - G.minDegree := by
  classical
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · have h0 : L.length = 0 := hL.length_eq_zero_iff.mpr trivial
    omega
  · have hpos : 0 < L.length := hL.length_pos
    let lastIdx : Fin L.length := ⟨L.length - 1, Nat.sub_lt hpos Nat.one_pos⟩
    obtain ⟨v, hv⟩ := hL.nonempty_getElem lastIdx
    have hpw_fin : Set.Pairwise (↑(Finset.univ : Finset (Fin L.length)))
        (fun i j : Fin L.length ↦ Disjoint (G.neighborFinset v ∩ L[i])
          (G.neighborFinset v ∩ L[j])) :=
      fun _ _ _ _ hij ↦ (hL.disjoint_getElem hij).mono inf_le_right inf_le_right
    have hdeg_eq : G.degree v = ∑ i : Fin L.length, (G.neighborFinset v ∩ L[i]).card := by
      rw [← card_neighborFinset_eq_degree, ← Finset.card_biUnion hpw_fin]
      congr 1
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and]
      exact ⟨fun hw ↦ (hL.exists_fin_mem w).imp fun _ hi ↦ ⟨hw, hi⟩,
        fun ⟨_, hw, _⟩ ↦ hw⟩
    have hterm : ∀ i : Fin L.length, (G.neighborFinset v ∩ L[i]).card + 1 ≤ L[i].card := by
      intro i
      have hcard_pos : 1 ≤ L[i].card := hL.card_pos_getElem i
      rcases lt_trichotomy i lastIdx with hlt | rfl | hgt
      · have h1 := hL.card_neighborFinset_inter_lt hlt hv
        omega
      · have hsub : G.neighborFinset v ∩ L[lastIdx] ⊆ L[lastIdx].erase v := by
          intro w hw
          obtain ⟨hwN, hwL⟩ := Finset.mem_inter.mp hw
          exact Finset.mem_erase.mpr ⟨((mem_neighborFinset G v w).mp hwN).ne', hwL⟩
        have h1 : (G.neighborFinset v ∩ L[lastIdx]).card ≤ L[lastIdx].card - 1 :=
          (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hv)
        omega
      · exfalso
        have : i.val < L.length := i.isLt
        have hlast : lastIdx.val = L.length - 1 := rfl
        have : lastIdx.val < i.val := hgt
        omega
    have hsum_le : G.degree v + L.length ≤ Fintype.card V := by
      calc G.degree v + L.length
          = (∑ i : Fin L.length, (G.neighborFinset v ∩ L[i]).card) +
              ∑ _i : Fin L.length, 1 := by
            rw [hdeg_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        _ = ∑ i : Fin L.length, ((G.neighborFinset v ∩ L[i]).card + 1) :=
            Finset.sum_add_distrib.symm
        _ ≤ ∑ i : Fin L.length, L[i].card := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (L.map Finset.card).sum := sum_attach_fin_eq_sum_map L Finset.card
        _ = Fintype.card V := hL.sum_card_eq
    have hmin : G.minDegree ≤ G.degree v := G.minDegree_le_degree v
    omega

/-- If `0 < r` and every block from index `k` onward has cardinality strictly less than `r`, then
the induced subgraph on the tail union `{v : V | ∃ i : Fin L.length, k ≤ i.1 ∧ v ∈ L[i]}` is
`r`-clique-free. (Note `0 < r` guards the `k ≥ L.length` empty-tail boundary since `CliqueFree 0`
is always false.) -/
theorem IsGreedyCliquePartition.cliqueFree_induce_tail {L : List (Finset V)}
    (hL : IsGreedyCliquePartition G L) {k r : ℕ} (hr : 0 < r)
    (hk : ∀ i : Fin L.length, k ≤ i.val → L[i].card < r) :
    (G.induce {v : V | ∃ i : Fin L.length, k ≤ i.val ∧ v ∈ L[i]}).CliqueFree r := by
  classical
  rw [cliqueFree_induce_iff]
  intro C hCU hCr
  have hCne : C.Nonempty := Finset.card_pos.mp (hCr.card_eq ▸ hr)
  obtain ⟨v₀, hv₀C⟩ := hCne
  obtain ⟨i₀, hk_i₀, _⟩ := hCU hv₀C
  have hi₀_lt : k < L.length := lt_of_le_of_lt hk_i₀ i₀.isLt
  let idx : Fin L.length := ⟨k, hi₀_lt⟩
  have hdisj : ∀ j : Fin L.length, j < idx → Disjoint C L[j] := by
    intro j hj
    refine Finset.disjoint_left.mpr fun x hxC hxLj ↦ ?_
    obtain ⟨i, hki, hxLi⟩ := hCU hxC
    have hij : j ≠ i := by
      intro hEq
      have hj_lt : j.val < k := hj
      rw [hEq] at hj_lt
      omega
    exact Finset.disjoint_left.mp (hL.disjoint_getElem hij) hxLj hxLi
  have hle : C.card ≤ L[idx].card := hL.maximal_step idx C hdisj hCr.isClique
  have hlt : L[idx].card < r := hk idx le_rfl
  exact absurd (hCr.card_eq ▸ hle) (not_le_of_gt hlt)

/-- Specialization of `PaperLib.SimpleGraph.IsGreedyCliquePartition.cliqueFree_induce_tail` when
`k < L.length` (which automatically forces `0 < r` via `0 < L[k].card < r`). -/
theorem IsGreedyCliquePartition.cliqueFree_induce_tail_of_lt {L : List (Finset V)}
    (hL : IsGreedyCliquePartition G L) {k r : ℕ} (hk_lt : k < L.length)
    (hk : ∀ i : Fin L.length, k ≤ i.val → L[i].card < r) :
    (G.induce {v : V | ∃ i : Fin L.length, k ≤ i.val ∧ v ∈ L[i]}).CliqueFree r :=
  hL.cliqueFree_induce_tail
    (lt_trans (hL.card_pos_getElem ⟨k, hk_lt⟩) (hk ⟨k, hk_lt⟩ le_rfl)) hk

end Structural

/-! ### 4. Concrete Positive and Negative Witnesses on `cycleGraph 4` and `cycleGraph 5` -/

section Witnesses

private lemma cliqueFree_three_cycleGraph_four : (cycleGraph 4).CliqueFree 3 := by
  intro C ⟨hCcl, hCcard⟩
  obtain ⟨a, b, c, hab_ne, hac_ne, hbc_ne, rfl⟩ := Finset.card_eq_three.mp hCcard
  have hab : (cycleGraph 4).Adj a b := hCcl (by simp) (by simp) hab_ne
  have hac : (cycleGraph 4).Adj a c := hCcl (by simp) (by simp) hac_ne
  have hbc : (cycleGraph 4).Adj b c := hCcl (by simp) (by simp) hbc_ne
  revert hab hac hbc a b c; decide

private lemma cliqueFree_three_cycleGraph_five : (cycleGraph 5).CliqueFree 3 := by
  intro C ⟨hCcl, hCcard⟩
  obtain ⟨a, b, c, hab_ne, hac_ne, hbc_ne, rfl⟩ := Finset.card_eq_three.mp hCcard
  have hab : (cycleGraph 5).Adj a b := hCcl (by simp) (by simp) hab_ne
  have hac : (cycleGraph 5).Adj a c := hCcl (by simp) (by simp) hac_ne
  have hbc : (cycleGraph 5).Adj b c := hCcl (by simp) (by simp) hbc_ne
  revert hab hac hbc a b c; decide

private lemma card_le_two_of_isClique_cycleGraph_four {C : Finset (Fin 4)}
    (hC : (cycleGraph 4).IsClique (C : Set (Fin 4))) : C.card ≤ 2 := by
  by_contra! hgt
  obtain ⟨B, hBC, hBcard⟩ := Finset.exists_subset_card_eq hgt
  exact cliqueFree_three_cycleGraph_four B ⟨hC.subset hBC, hBcard⟩

private lemma card_le_two_of_isClique_cycleGraph_five {C : Finset (Fin 5)}
    (hC : (cycleGraph 5).IsClique (C : Set (Fin 5))) : C.card ≤ 2 := by
  by_contra! hgt
  obtain ⟨B, hBC, hBcard⟩ := Finset.exists_subset_card_eq hgt
  exact cliqueFree_three_cycleGraph_five B ⟨hC.subset hBC, hBcard⟩

/-- Positive witness on `cycleGraph 4`: the two opposite edges `[{0, 1}, {2, 3}]` form a greedy
clique partition of `C₄` of length `2 = 4 - minDegree (C₄)`. -/
theorem isGreedyCliquePartition_cycleGraph_four :
    IsGreedyCliquePartition (cycleGraph 4)
      [({0, 1} : Finset (Fin 4)), ({2, 3} : Finset (Fin 4))] := by
  refine ⟨by decide, by decide, by decide, by decide, fun ⟨k, hk⟩ C _ hCcl ↦ ?_⟩
  have hle := card_le_two_of_isClique_cycleGraph_four hCcl
  have hk_len : k < 2 := hk
  match k with
  | 0 => exact hle
  | 1 => exact hle
  | _ + 2 => omega

/-- Negative witness on `cycleGraph 4` (violating `maximal_step`): the partition into four
singletons `[{0}, {1}, {2}, {3}]` is a valid clique partition with non-increasing block sizes,
but is not greedy because `{0, 1}` is a clique of size `2 > 1`. -/
theorem not_isGreedyCliquePartition_cycleGraph_four_singletons :
    ¬ IsGreedyCliquePartition (cycleGraph 4)
      [({0} : Finset (Fin 4)), {1}, {2}, {3}] := by
  intro hL
  have hcl : (cycleGraph 4).IsClique (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by decide
  have hle := hL.maximal_step ⟨0, by decide⟩ {0, 1} (fun j hj ↦ absurd hj (Nat.not_lt_zero _)) hcl
  revert hle
  decide

/-- Negative witness on `cycleGraph 4` (violating `isClique_mem`): the diagonal antipodal partition
`[{0, 2}, {1, 3}]` has size `2` blocks covering `Fin 4`, but is not a greedy clique partition
because `{0, 2}` is an independent set rather than a clique. -/
theorem not_isGreedyCliquePartition_cycleGraph_four_nonadj :
    ¬ IsGreedyCliquePartition (cycleGraph 4)
      [({0, 2} : Finset (Fin 4)), ({1, 3} : Finset (Fin 4))] := by
  intro hL
  have hcl := hL.isClique_mem {0, 2} (by simp)
  have hadj : (cycleGraph 4).Adj 0 2 := hcl (by simp) (by simp) (by decide)
  revert hadj
  decide

/-- Positive witness on `cycleGraph 5`: the list `[{0, 1}, {2, 3}, {4}]` is a greedy clique
partition of `C₅` of length `3 = 5 - minDegree (C₅)`, attaining the Dau–Milenkovic–Puleo bound
with equality. -/
theorem isGreedyCliquePartition_cycleGraph_five :
    IsGreedyCliquePartition (cycleGraph 5)
      [({0, 1} : Finset (Fin 5)), ({2, 3} : Finset (Fin 5)), ({4} : Finset (Fin 5))] := by
  refine ⟨by decide, by decide, by decide, by decide, fun ⟨k, hk⟩ C hdisj hCcl ↦ ?_⟩
  have hle := card_le_two_of_isClique_cycleGraph_five hCcl
  have hk_len : k < 3 := hk
  match k with
  | 0 => exact hle
  | 1 => exact hle
  | 2 =>
    have hsub : C ⊆ ({4} : Finset (Fin 5)) := by
      intro x hxC
      have hx01 : x ∉ ({0, 1} : Finset (Fin 5)) :=
        Finset.disjoint_left.mp (hdisj ⟨0, by decide⟩ (Fin.mk_lt_mk.mpr (by omega))) hxC
      have hx23 : x ∉ ({2, 3} : Finset (Fin 5)) :=
        Finset.disjoint_left.mp (hdisj ⟨1, by decide⟩ (Fin.mk_lt_mk.mpr (by omega))) hxC
      have hmem : ∀ y : Fin 5, y ∉ ({0, 1} : Finset (Fin 5)) →
          y ∉ ({2, 3} : Finset (Fin 5)) → y ∈ ({4} : Finset (Fin 5)) := by decide
      exact hmem x hx01 hx23
    have hc4 : ({4} : Finset (Fin 5)).card = 1 := by decide
    have hcardC : C.card ≤ 1 := hc4 ▸ Finset.card_le_card hsub
    exact hcardC
  | _ + 3 => omega

/-- Negative witness on `cycleGraph 5` (order sensitivity of greedy clique partitions): reversing
`[{0, 1}, {2, 3}, {4}]` to `[{4}, {2, 3}, {0, 1}]` partitions `C₅` into the exact same three
disjoint cliques, yet fails `IsGreedyCliquePartition` because `{4}` is not maximum at step `0`. -/
theorem not_isGreedyCliquePartition_cycleGraph_five_reversed :
    ¬ IsGreedyCliquePartition (cycleGraph 5)
      [({4} : Finset (Fin 5)), ({2, 3} : Finset (Fin 5)), ({0, 1} : Finset (Fin 5))] := by
  intro hL
  have hcl : (cycleGraph 5).IsClique (({0, 1} : Finset (Fin 5)) : Set (Fin 5)) := by decide
  have hle := hL.maximal_step ⟨0, by decide⟩ {0, 1} (fun j hj ↦ absurd hj (Nat.not_lt_zero _)) hcl
  revert hle
  decide

end Witnesses

end PaperLib.SimpleGraph
