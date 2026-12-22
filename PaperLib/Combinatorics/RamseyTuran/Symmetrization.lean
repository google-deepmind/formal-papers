module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.Hall.Finite

/-!
# Matchability, Vertex Isolation, and Generalised Zykov Symmetrisation

Bipartite matchings between disjoint vertex classes, matchability of independent sets into maximum
independent sets, independence-number preservation under isolating unmatched vertices, saturating
maximum matchings in bipartite graphs, and generalised Zykov symmetrisation (`\mathrm{GZS}`) on
canonical Mathlib `SimpleGraph` and `SimpleGraph.Subgraph` carriers.

## Main declarations

- **Bipartite matchings and matchability**:
  `SimpleGraph.Subgraph.IsBipartiteMatchingBetween`,
  `SimpleGraph.Subgraph.IsMaxBipartiteMatchingBetween`,
  `SimpleGraph.exists_isMaxBipartiteMatchingBetween`,
  `SimpleGraph.IsMatchableInto`,
  `SimpleGraph.isMatchableInto_iff_exists_injOn`,
  `SimpleGraph.isMatchableInto_iff_forall_ncard_le`.
- **Matchability of independent sets into maximum independent sets**:
  `SimpleGraph.IsIndepSet.isMatchableInto_of_card_eq_indepNum`.
- **Vertex isolation and independence number**:
  `SimpleGraph.isolateSet`,
  `SimpleGraph.indepNum_isolateSet_sdiff_verts_eq`,
  `SimpleGraph.indepNum_isolateSet_eq_of_subset`.
- **Saturating maximum matchings**:
  `SimpleGraph.exists_isMaxBipartiteMatchingBetween_subset_verts`,
  `SimpleGraph.IsBipartiteWith.exists_isMatching_ncard_edgeSet_eq_subset_verts`.
- **Generalised Zykov symmetrisation**:
  `SimpleGraph.genZykovSymm`,
  `SimpleGraph.induce_compl_genZykovSymm`,
  `SimpleGraph.card_edgeFinset_genZykovSymm_add_sum_degree`,
  `SimpleGraph.card_edgeFinset_le_genZykovSymm`,
  `SimpleGraph.card_edgeFinset_genZykovSymm_eq_iff`,
  `SimpleGraph.card_edgeFinset_lt_genZykovSymm`,
  `SimpleGraph.CliqueFree.genZykovSymm`,
  `SimpleGraph.CliqueFree.genZykovSymm_three`,
  `SimpleGraph.indepNum_genZykovSymm_eq_of_union`,
  `SimpleGraph.indepNum_genZykovSymm_eq`.
- **Nontrivial and sharpness witnesses**:
  `SimpleGraph.card_edgeFinset_lt_and_indepNum_eq_genZykovSymm_pathGraph_four`,
  `SimpleGraph.cycleGraph_five_genZykovSymm_witness`,
  `SimpleGraph.not_cliqueFree_three_genZykovSymm_edge_fin_three`,
  `SimpleGraph.indepNum_lt_genZykovSymm_cycleGraph_five_full`.

## References

* Tomasz Łuczak, Joanna Polcyn, Christian Reiher, *On the Ramsey-Turán density of triangles*,
  arXiv:2001.11474 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function
open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Bipartite Matchings Between Vertex Classes and Matchability -/

section BipartiteMatchingBetween

variable {V : Type*} {G : SimpleGraph V}

/-- A subgraph `M` of `G` is a bipartite matching between vertex classes `R` and `S` if `R` and
`S` are disjoint, `M` is a matching, `M.verts ⊆ R ∪ S`, and every edge of `M` joins a vertex of
`R` to a vertex of `S`. -/
def Subgraph.IsBipartiteMatchingBetween (M : G.Subgraph) (R S : Set V) : Prop :=
  Disjoint R S ∧ M.IsMatching ∧ M.verts ⊆ R ∪ S ∧
    ∀ ⦃u v : V⦄, M.Adj u v → (u ∈ R ∧ v ∈ S) ∨ (u ∈ S ∧ v ∈ R)

/-- Unfolding characterization of `Subgraph.IsBipartiteMatchingBetween`. -/
theorem Subgraph.isBipartiteMatchingBetween_def (M : G.Subgraph) (R S : Set V) :
    M.IsBipartiteMatchingBetween R S ↔
      Disjoint R S ∧ M.IsMatching ∧ M.verts ⊆ R ∪ S ∧
        ∀ ⦃u v : V⦄, M.Adj u v → (u ∈ R ∧ v ∈ S) ∨ (u ∈ S ∧ v ∈ R) :=
  Iff.rfl

/-- Disjointness of the vertex classes in `Subgraph.IsBipartiteMatchingBetween`. -/
theorem Subgraph.IsBipartiteMatchingBetween.disjoint {M : G.Subgraph} {R S : Set V}
    (hM : M.IsBipartiteMatchingBetween R S) : Disjoint R S :=
  hM.1

/-- Underlying matching property of `Subgraph.IsBipartiteMatchingBetween`. -/
theorem Subgraph.IsBipartiteMatchingBetween.isMatching {M : G.Subgraph} {R S : Set V}
    (hM : M.IsBipartiteMatchingBetween R S) : M.IsMatching :=
  hM.2.1

/-- Vertex-set inclusion `M.verts ⊆ R ∪ S` of `Subgraph.IsBipartiteMatchingBetween`. -/
theorem Subgraph.IsBipartiteMatchingBetween.verts_subset {M : G.Subgraph} {R S : Set V}
    (hM : M.IsBipartiteMatchingBetween R S) : M.verts ⊆ R ∪ S :=
  hM.2.2.1

/-- Endpoint bipartition property of `Subgraph.IsBipartiteMatchingBetween`. -/
theorem Subgraph.IsBipartiteMatchingBetween.mem_of_adj {M : G.Subgraph} {R S : Set V}
    (hM : M.IsBipartiteMatchingBetween R S) {u v : V} (hadj : M.Adj u v) :
    (u ∈ R ∧ v ∈ S) ∨ (u ∈ S ∧ v ∈ R) :=
  hM.2.2.2 hadj

/-- An `M`-neighbor of a vertex in `R` lies in `S`. -/
theorem Subgraph.IsBipartiteMatchingBetween.mem_right_of_adj {M : G.Subgraph} {R S : Set V}
    (hM : M.IsBipartiteMatchingBetween R S) {u v : V} (hu : u ∈ R) (hadj : M.Adj u v) : v ∈ S :=
  (hM.mem_of_adj hadj).elim And.right fun h ↦ absurd h.1 (Set.disjoint_left.mp hM.disjoint hu)

/-- An `M`-neighbor of a vertex in `S` lies in `R`. -/
theorem Subgraph.IsBipartiteMatchingBetween.mem_left_of_adj {M : G.Subgraph} {R S : Set V}
    (hM : M.IsBipartiteMatchingBetween R S) {u v : V} (hv : v ∈ S) (hadj : M.Adj u v) : u ∈ R :=
  (hM.mem_of_adj hadj).elim And.left fun h ↦ absurd h.2 (Set.disjoint_right.mp hM.disjoint hv)

/-- Symmetry of `Subgraph.IsBipartiteMatchingBetween` in the two vertex classes. -/
theorem Subgraph.IsBipartiteMatchingBetween.symm {M : G.Subgraph} {R S : Set V}
    (hM : M.IsBipartiteMatchingBetween R S) : M.IsBipartiteMatchingBetween S R :=
  ⟨hM.disjoint.symm, hM.isMatching, hM.verts_subset.trans (Set.union_comm R S).subset,
    fun _ _ hadj ↦ (hM.mem_of_adj hadj).symm⟩

/-- Swapping `R` and `S` preserves `Subgraph.IsBipartiteMatchingBetween`. -/
theorem Subgraph.isBipartiteMatchingBetween_comm {M : G.Subgraph} {R S : Set V} :
    M.IsBipartiteMatchingBetween R S ↔ M.IsBipartiteMatchingBetween S R :=
  ⟨Subgraph.IsBipartiteMatchingBetween.symm, Subgraph.IsBipartiteMatchingBetween.symm⟩

/-- The empty subgraph `⊥` is a bipartite matching between `R` and `S` iff `Disjoint R S`. -/
@[simp]
theorem Subgraph.isBipartiteMatchingBetween_bot_iff {R S : Set V} :
    (⊥ : G.Subgraph).IsBipartiteMatchingBetween R S ↔ Disjoint R S :=
  ⟨Subgraph.IsBipartiteMatchingBetween.disjoint, fun h ↦
    ⟨h, fun _ hv ↦ False.elim hv, Set.empty_subset _, fun _ _ hadj ↦ False.elim hadj⟩⟩

/-- Enlarging `R` preserves `Subgraph.IsBipartiteMatchingBetween` when disjointness holds. -/
theorem Subgraph.IsBipartiteMatchingBetween.mono_left {M : G.Subgraph} {R R' S : Set V}
    (hM : M.IsBipartiteMatchingBetween R' S) (hR' : R' ⊆ R) (hRS : Disjoint R S) :
    M.IsBipartiteMatchingBetween R S :=
  ⟨hRS, hM.isMatching, hM.verts_subset.trans (Set.union_subset_union_left S hR'),
    fun _ _ hadj ↦ (hM.mem_of_adj hadj).imp (fun h ↦ ⟨hR' h.1, h.2⟩) (fun h ↦ ⟨h.1, hR' h.2⟩)⟩

/-- Enlarging `S` preserves `Subgraph.IsBipartiteMatchingBetween` when disjointness holds. -/
theorem Subgraph.IsBipartiteMatchingBetween.mono_right {M : G.Subgraph} {R S S' : Set V}
    (hM : M.IsBipartiteMatchingBetween R S') (hS' : S' ⊆ S) (hRS : Disjoint R S) :
    M.IsBipartiteMatchingBetween R S :=
  (hM.symm.mono_left hS' hRS.symm).symm

/-- On a graph `H` satisfying `H.IsBipartiteWith R S`, a subgraph is a bipartite matching between
`R` and `S` if and only if it is a matching. -/
theorem IsBipartiteWith.isBipartiteMatchingBetween_iff {H : SimpleGraph V} {R S : Set V}
    (hbip : H.IsBipartiteWith R S) {M : H.Subgraph} :
    M.IsBipartiteMatchingBetween R S ↔ M.IsMatching := by
  refine ⟨Subgraph.IsBipartiteMatchingBetween.isMatching, fun hM ↦ ⟨hbip.disjoint, hM, ?_, ?_⟩⟩
  · rw [← hM.support_eq_verts]
    exact fun v ⟨w, hadj⟩ ↦ isBipartiteWith_support_subset hbip ⟨w, M.adj_sub hadj⟩
  · exact fun _ _ hadj ↦ hbip.mem_of_adj (M.adj_sub hadj)

/-- Equivalence between `M.verts ∩ R` and `M.edgeSet` sending each matched vertex in `R` to its
unique incident edge in `M`. -/
noncomputable def Subgraph.IsBipartiteMatchingBetween.vertsInterLeftEquivEdgeSet
    {M : G.Subgraph} {R S : Set V} (hM : M.IsBipartiteMatchingBetween R S) :
    ↥(M.verts ∩ R) ≃ ↥M.edgeSet := by
  refine Equiv.ofBijective (fun x ↦ hM.isMatching.toEdge ⟨x.val, x.property.1⟩) ⟨?_, ?_⟩
  · intro x y heq
    obtain ⟨vx, hvx, -⟩ := hM.isMatching x.property.1
    obtain ⟨vy, hvy, -⟩ := hM.isMatching y.property.1
    dsimp only at heq
    rw [hM.isMatching.toEdge_eq_of_adj hvx, hM.isMatching.toEdge_eq_of_adj hvy] at heq
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨hxy, -⟩ | ⟨-, hyv⟩
    · exact Subtype.ext hxy
    · exact absurd (hyv ▸ hM.mem_right_of_adj x.property.2 hvx)
        (Set.disjoint_left.mp hM.disjoint y.property.2)
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : M.Adj u v := he
      rcases hM.mem_of_adj hadj with ⟨huR, _⟩ | ⟨_, hvR⟩
      · let x : ↥(M.verts ∩ R) := ⟨u, ⟨hadj.fst_mem, huR⟩⟩
        exact ⟨x, hM.isMatching.toEdge_eq_of_adj hadj⟩
      · let x : ↥(M.verts ∩ R) := ⟨v, ⟨hadj.snd_mem, hvR⟩⟩
        refine ⟨x, ?_⟩
        dsimp only
        rw [hM.isMatching.toEdge_eq_of_adj hadj.symm]
        exact Subtype.ext Sym2.eq_swap

/-- For a bipartite matching `M` between `R` and `S`, the number of matched vertices in `R` equals
the number of edges of `M`. -/
theorem Subgraph.IsBipartiteMatchingBetween.ncard_verts_inter_left {M : G.Subgraph}
    {R S : Set V} (hM : M.IsBipartiteMatchingBetween R S) :
    (M.verts ∩ R).ncard = M.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr hM.vertsInterLeftEquivEdgeSet

/-- For a bipartite matching `M` between `R` and `S`, the number of matched vertices in `S` equals
the number of edges of `M`. -/
theorem Subgraph.IsBipartiteMatchingBetween.ncard_verts_inter_right {M : G.Subgraph}
    {R S : Set V} (hM : M.IsBipartiteMatchingBetween R S) :
    (M.verts ∩ S).ncard = M.edgeSet.ncard :=
  hM.symm.ncard_verts_inter_left

/-- On a finite vertex type, a bipartite matching between `R` and `S` has at most `R.ncard`
edges. -/
theorem Subgraph.IsBipartiteMatchingBetween.ncard_edgeSet_le_left [Finite V] {M : G.Subgraph}
    {R S : Set V} (hM : M.IsBipartiteMatchingBetween R S) :
    M.edgeSet.ncard ≤ R.ncard :=
  hM.ncard_verts_inter_left ▸ Set.ncard_le_ncard Set.inter_subset_right

/-- On a finite vertex type, a bipartite matching between `R` and `S` has at most `S.ncard`
edges. -/
theorem Subgraph.IsBipartiteMatchingBetween.ncard_edgeSet_le_right [Finite V] {M : G.Subgraph}
    {R S : Set V} (hM : M.IsBipartiteMatchingBetween R S) :
    M.edgeSet.ncard ≤ S.ncard :=
  hM.symm.ncard_edgeSet_le_left

/-- A subgraph `M` is a maximum-size bipartite matching between `R` and `S` if it is a bipartite
matching between `R` and `S` of largest `edgeSet.ncard`. -/
def Subgraph.IsMaxBipartiteMatchingBetween (M : G.Subgraph) (R S : Set V) : Prop :=
  M.IsBipartiteMatchingBetween R S ∧
    ∀ M' : G.Subgraph, M'.IsBipartiteMatchingBetween R S → M'.edgeSet.ncard ≤ M.edgeSet.ncard

/-- Unfolding characterization of `Subgraph.IsMaxBipartiteMatchingBetween`. -/
theorem Subgraph.isMaxBipartiteMatchingBetween_def (M : G.Subgraph) (R S : Set V) :
    M.IsMaxBipartiteMatchingBetween R S ↔
      M.IsBipartiteMatchingBetween R S ∧
        ∀ M' : G.Subgraph,
          M'.IsBipartiteMatchingBetween R S → M'.edgeSet.ncard ≤ M.edgeSet.ncard :=
  Iff.rfl

/-- Underlying bipartite-matching property of `Subgraph.IsMaxBipartiteMatchingBetween`. -/
theorem Subgraph.IsMaxBipartiteMatchingBetween.isBipartiteMatchingBetween {M : G.Subgraph}
    {R S : Set V} (hM : M.IsMaxBipartiteMatchingBetween R S) :
    M.IsBipartiteMatchingBetween R S :=
  hM.1

/-- Edge-count optimality of `Subgraph.IsMaxBipartiteMatchingBetween`. -/
theorem Subgraph.IsMaxBipartiteMatchingBetween.ncard_edgeSet_le {M M' : G.Subgraph}
    {R S : Set V} (hM : M.IsMaxBipartiteMatchingBetween R S)
    (hM' : M'.IsBipartiteMatchingBetween R S) :
    M'.edgeSet.ncard ≤ M.edgeSet.ncard :=
  hM.2 M' hM'

/-- Symmetry of `Subgraph.IsMaxBipartiteMatchingBetween` in `R` and `S`. -/
theorem Subgraph.IsMaxBipartiteMatchingBetween.symm {M : G.Subgraph} {R S : Set V}
    (hM : M.IsMaxBipartiteMatchingBetween R S) :
    M.IsMaxBipartiteMatchingBetween S R :=
  ⟨hM.1.symm, fun M' hM' ↦ hM.2 M' hM'.symm⟩

/-- Every pair of disjoint vertex sets in a finite simple graph admits a maximum-size bipartite
matching between them. -/
theorem exists_isMaxBipartiteMatchingBetween [Finite V] (G : SimpleGraph V) {R S : Set V}
    (hRS : Disjoint R S) :
    ∃ M : G.Subgraph, M.IsMaxBipartiteMatchingBetween R S := by
  let K : Set ℕ :=
    {k : ℕ | ∃ M : G.Subgraph, M.IsBipartiteMatchingBetween R S ∧ M.edgeSet.ncard = k}
  have hne : K.Nonempty := ⟨0, ⊥, Subgraph.isBipartiteMatchingBetween_bot_iff.mpr hRS, by simp⟩
  have hbdd : BddAbove K := ⟨R.ncard, by rintro _ ⟨M, hM, rfl⟩; exact hM.ncard_edgeSet_le_left⟩
  obtain ⟨M, hM, hcard⟩ := Nat.sSup_mem hne hbdd
  exact ⟨M, hM, fun M' hM' ↦ hcard ▸ le_csSup hbdd ⟨M', hM', rfl⟩⟩

/-- A vertex set `A` is matchable into `B` in `G` if `A` and `B` are disjoint and there is a
bipartite matching between `A` and `B` in `G` saturating every vertex of `A`. -/
def IsMatchableInto (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∃ M : G.Subgraph, M.IsBipartiteMatchingBetween A B ∧ A ⊆ M.verts

/-- Unfolding characterization of `SimpleGraph.IsMatchableInto`. -/
theorem isMatchableInto_def (G : SimpleGraph V) (A B : Set V) :
    G.IsMatchableInto A B ↔ ∃ M : G.Subgraph, M.IsBipartiteMatchingBetween A B ∧ A ⊆ M.verts :=
  Iff.rfl

/-- Disjointness of `A` and `B` from `G.IsMatchableInto A B`. -/
theorem IsMatchableInto.disjoint {A B : Set V} (h : G.IsMatchableInto A B) : Disjoint A B :=
  let ⟨_, hM, _⟩ := h
  hM.disjoint

/-- The empty vertex set is matchable into every vertex set. -/
@[simp]
theorem isMatchableInto_empty_left (G : SimpleGraph V) (B : Set V) : G.IsMatchableInto ∅ B :=
  ⟨⊥, Subgraph.isBipartiteMatchingBetween_bot_iff.mpr (Set.empty_disjoint B), Set.empty_subset _⟩

/-- Injective-map characterization of `IsMatchableInto`: `A` is matchable into `B` in `G` if and
only if `A` and `B` are disjoint and there is an injection `f` from `A` into `B` sending every
`a ∈ A` to a `G`-neighbor `f a ∈ B`. -/
theorem isMatchableInto_iff_exists_injOn {A B : Set V} :
    G.IsMatchableInto A B ↔
      Disjoint A B ∧ ∃ f : V → V, Set.MapsTo f A B ∧ Set.InjOn f A ∧ ∀ a ∈ A, G.Adj a (f a) := by
  classical
  constructor
  · rintro ⟨M, hM, hAM⟩
    let f : V → V := fun x ↦ if hx : x ∈ A then (hM.isMatching (hAM hx)).choose else x
    have hadjM : ∀ a (ha : a ∈ A), M.Adj a (f a) := by
      intro a ha
      simp only [f, ha, ↓reduceDIte]
      exact (hM.isMatching (hAM ha)).choose_spec.1
    refine ⟨hM.disjoint, f, fun a ha ↦ hM.mem_right_of_adj ha (hadjM a ha), ?_,
      fun a ha ↦ M.adj_sub (hadjM a ha)⟩
    intro a₁ ha₁ a₂ ha₂ heq
    exact hM.isMatching.eq_of_adj_right (hadjM a₁ ha₁) (heq ▸ hadjM a₂ ha₂)
  · rintro ⟨hAB, f, hfB, hfinj, hfadj⟩
    let M : G.Subgraph :=
      { verts := A ∪ f '' A
        Adj := fun u v ↦ (u ∈ A ∧ f u = v) ∨ (v ∈ A ∧ f v = u)
        adj_sub := by rintro u v (⟨hu, rfl⟩ | ⟨hv, rfl⟩); exacts [hfadj u hu, (hfadj v hv).symm]
        edge_vert := by
          rintro u v (⟨hu, _⟩ | ⟨hv, rfl⟩); exacts [Or.inl hu, Or.inr ⟨v, hv, rfl⟩]
        symm := ⟨fun _ _ h ↦ h.symm⟩ }
    refine ⟨M, ⟨hAB, ?_, Set.union_subset Set.subset_union_left
      (hfB.image_subset.trans Set.subset_union_right), ?_⟩, Set.subset_union_left⟩
    · rintro x (hxA | ⟨a, haA, rfl⟩)
      · refine ⟨f x, Or.inl ⟨hxA, rfl⟩, fun y hy ↦ ?_⟩
        rcases hy with ⟨_, rfl⟩ | ⟨hyA, hfy⟩
        · rfl
        · exact absurd (hfy ▸ hfB hyA) (Set.disjoint_left.mp hAB hxA)
      · refine ⟨a, Or.inr ⟨haA, rfl⟩, fun y hy ↦ ?_⟩
        rcases hy with ⟨hfaA, _⟩ | ⟨hyA, hfy⟩
        · exact absurd (hfB haA) (Set.disjoint_left.mp hAB hfaA)
        · exact hfinj hyA haA hfy
    · rintro u v (⟨huA, rfl⟩ | ⟨hvA, rfl⟩)
      exacts [Or.inl ⟨huA, hfB huA⟩, Or.inr ⟨hfB hvA, hvA⟩]

/-- Hall's Marriage Theorem characterization of `IsMatchableInto` on a finite vertex type: `A` is
matchable into `B` in `G` iff `Disjoint A B` and every subset `S ⊆ A` has at least `S.ncard`
neighbors inside `B`. -/
theorem isMatchableInto_iff_forall_ncard_le [Finite V] {A B : Set V} :
    G.IsMatchableInto A B ↔
      Disjoint A B ∧ ∀ S ⊆ A, S.ncard ≤ (B ∩ ⋃ x ∈ S, G.neighborSet x).ncard := by
  have := Fintype.ofFinite V
  classical
  rw [isMatchableInto_iff_exists_injOn]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨f, hfB, hfinj, hfadj⟩ S hSA
    rw [← (hfinj.mono hSA).ncard_image]
    refine Set.ncard_le_ncard ?_
    rintro _ ⟨x, hxS, rfl⟩
    exact ⟨hfB (hSA hxS), Set.mem_biUnion hxS (hfadj x (hSA hxS))⟩
  · intro hHall
    let t : ↥A → Finset V := fun x ↦ (B ∩ G.neighborSet x.val).toFinset
    have ht : ∀ s : Finset ↥A, s.card ≤ (s.biUnion t).card := by
      intro s
      let S : Set V := Subtype.val '' (s : Set ↥A)
      have hSA : S ⊆ A := by rintro _ ⟨x, _, rfl⟩; exact x.property
      have hScard : S.ncard = s.card := by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
      have hU : ((s.biUnion t : Finset V) : Set V) = B ∩ ⋃ x ∈ S, G.neighborSet x := by
        ext y
        simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, Set.mem_inter_iff,
          Set.mem_toFinset, t, S, Set.mem_image]
        constructor
        · rintro ⟨x, hx, hyB, hyN⟩
          exact ⟨hyB, x.val, ⟨x, hx, rfl⟩, hyN⟩
        · rintro ⟨hyB, _, ⟨x, hx, rfl⟩, hyN⟩
          exact ⟨x, hx, hyB, hyN⟩
      rw [← hScard, ← Set.ncard_coe_finset (s.biUnion t), hU]
      exact hHall S hSA
    obtain ⟨g, hginj, hgt⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp ht
    let f : V → V := fun v ↦ if hv : v ∈ A then g ⟨v, hv⟩ else v
    refine ⟨f, ?_, ?_, ?_⟩
    · intro a ha
      simp only [f, ha, ↓reduceDIte]
      exact (Set.mem_toFinset.mp (hgt ⟨a, ha⟩)).1
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [f, ha₁, ha₂, ↓reduceDIte] at heq
      exact congrArg Subtype.val (hginj heq)
    · intro a ha
      simp only [f, ha, ↓reduceDIte]
      exact (Set.mem_toFinset.mp (hgt ⟨a, ha⟩)).2

/-- Monotonicity of `IsMatchableInto` upon shrinking the source set `A`. -/
theorem IsMatchableInto.mono_left {A A' B : Set V} (hA' : A' ⊆ A) (h : G.IsMatchableInto A B) :
    G.IsMatchableInto A' B := by
  rw [isMatchableInto_iff_exists_injOn] at h ⊢
  obtain ⟨hAB, f, hfB, hfinj, hfadj⟩ := h
  exact ⟨hAB.mono_left hA', f, hfB.mono_left hA', hfinj.mono hA', fun a ha ↦ hfadj a (hA' ha)⟩

/-- Monotonicity of `IsMatchableInto` upon enlarging the target set `B` while preserving
disjointness with `A`. -/
theorem IsMatchableInto.mono_right {A B B' : Set V} (hB' : B ⊆ B') (hAB' : Disjoint A B')
    (h : G.IsMatchableInto A B) : G.IsMatchableInto A B' := by
  rw [isMatchableInto_iff_exists_injOn] at h ⊢
  obtain ⟨_, f, hfB, hfinj, hfadj⟩ := h
  exact ⟨hAB', f, hfB.mono_right hB', hfinj, hfadj⟩

/-- Monotonicity of `IsMatchableInto` upon adding edges to the ambient graph. -/
theorem IsMatchableInto.mono_graph {G' : SimpleGraph V} {A B : Set V} (hle : G ≤ G')
    (h : G.IsMatchableInto A B) : G'.IsMatchableInto A B := by
  rw [isMatchableInto_iff_exists_injOn] at h ⊢
  obtain ⟨hAB, f, hfB, hfinj, hfadj⟩ := h
  exact ⟨hAB, f, hfB, hfinj, fun a ha ↦ hle (hfadj a ha)⟩

/-- Complete-bipartite sufficiency for `IsMatchableInto`: on a finite vertex type, if `A` and `B`
are disjoint with `A.ncard ≤ B.ncard` and every vertex of `A` is adjacent to every vertex of `B`,
then `A` is matchable into `B`. -/
theorem isMatchableInto_of_ncard_le_of_forall_adj [Finite V] {A B : Set V} (hAB : Disjoint A B)
    (hcard : A.ncard ≤ B.ncard) (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    G.IsMatchableInto A B := by
  rw [isMatchableInto_iff_forall_ncard_le]
  refine ⟨hAB, fun S hSA ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hxS⟩
  · simp
  · refine (Set.ncard_le_ncard hSA).trans (hcard.trans (Set.ncard_le_ncard ?_))
    exact fun b hb ↦ ⟨hb, Set.mem_biUnion hxS (hadj x (hSA hxS) b hb)⟩

end BipartiteMatchingBetween

/-! ### 2. Matchability of Independent Sets into Maximum Independent Sets -/

section IndepMatchable

/-- Every independent set `Y` disjoint from a maximum independent set `A` of a finite simple graph
`G` (`A.card = G.indepNum`) is matchable into `A` in `G`. -/
theorem IsIndepSet.isMatchableInto_of_card_eq_indepNum {V : Type*} [Finite V]
    {G : SimpleGraph V} {A Y : Finset V} (hAY : Disjoint A Y)
    (hA : G.IsIndepSet (A : Set V)) (hY : G.IsIndepSet (Y : Set V))
    (hcard : A.card = G.indepNum) :
    G.IsMatchableInto (Y : Set V) (A : Set V) := by
  have := Fintype.ofFinite V
  classical
  rw [isMatchableInto_iff_forall_ncard_le]
  refine ⟨Finset.disjoint_coe.mpr hAY.symm, fun D hDY ↦ ?_⟩
  let D' : Finset V := D.toFinset
  let N : Finset V := A.filter fun a ↦ ∃ d ∈ D', G.Adj d a
  have hD'_card : D.ncard = D'.card := by
    rw [← Set.coe_toFinset D, Set.ncard_coe_finset]
  have hN_coe : (N : Set V) = (A : Set V) ∩ ⋃ x ∈ D, G.neighborSet x := by
    ext a
    simp only [N, D', Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_coe,
      Set.mem_iUnion, mem_neighborSet, Set.mem_toFinset, exists_prop]
  have hN_card : ((A : Set V) ∩ ⋃ x ∈ D, G.neighborSet x).ncard = N.card := by
    rw [← hN_coe, Set.ncard_coe_finset]
  rw [hD'_card, hN_card]
  have hD'Y : D' ⊆ Y := by rw [← Finset.coe_subset, Set.coe_toFinset]; exact hDY
  have hdisj : Disjoint D' (A \ N) := Disjoint.mono hD'Y sdiff_subset hAY.symm
  have hind : G.IsIndepSet ((D' ∪ (A \ N) : Finset V) : Set V) := by
    intro u hu v hv hne hadj
    rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe,
      Finset.mem_sdiff] at hu hv
    rcases hu with huD | ⟨huA, huN⟩ <;> rcases hv with hvD | ⟨hvA, hvN⟩
    · exact hY (hD'Y huD) (hD'Y hvD) hne hadj
    · exact hvN (Finset.mem_filter.mpr ⟨hvA, u, huD, hadj⟩)
    · exact huN (Finset.mem_filter.mpr ⟨huA, v, hvD, hadj.symm⟩)
    · exact hA huA hvA hne hadj
  have hle : (D' ∪ (A \ N)).card ≤ A.card := hcard ▸ hind.card_le_indepNum
  rw [Finset.card_union_of_disjoint hdisj] at hle
  have hpart : (A \ N).card + N.card = A.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A)
  lia

end IndepMatchable

/-! ### 3. Isolating Unmatched Vertices of a Maximum Independent Set -/

section IsolateSet

variable {V : Type*}

/-- The spanning subgraph of `G` obtained by isolating every vertex in `S`, i.e., deleting all
edges incident with `S`. -/
def isolateSet (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj u v := u ∉ S ∧ v ∉ S ∧ G.Adj u v
  symm.symm _ _ h := ⟨h.2.1, h.1, h.2.2.symm⟩
  loopless.irrefl _ h := G.loopless.irrefl _ h.2.2

/-- Unfolding equality for `SimpleGraph.isolateSet`. -/
theorem isolateSet_def (G : SimpleGraph V) (S : Set V) :
    G.isolateSet S =
      ⟨fun u v ↦ u ∉ S ∧ v ∉ S ∧ G.Adj u v,
        ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩,
        ⟨fun _ h ↦ G.loopless.irrefl _ h.2.2⟩⟩ :=
  rfl

/-- Decidability of adjacency in `G.isolateSet S`. -/
instance instDecidableRelIsolateSetAdj (G : SimpleGraph V) (S : Set V)
    [DecidablePred (· ∈ S)] [DecidableRel G.Adj] :
    DecidableRel (G.isolateSet S).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ∉ S ∧ v ∉ S ∧ G.Adj u v))

/-- Adjacency in `G.isolateSet S`. -/
@[simp]
theorem isolateSet_adj {G : SimpleGraph V} {S : Set V} {u v : V} :
    (G.isolateSet S).Adj u v ↔ u ∉ S ∧ v ∉ S ∧ G.Adj u v :=
  Iff.rfl

/-- `G.isolateSet S` is a spanning subgraph of `G`. -/
theorem isolateSet_le (G : SimpleGraph V) (S : Set V) : G.isolateSet S ≤ G :=
  fun _ _ h ↦ h.2.2

/-- Isolating the empty set leaves `G` unchanged. -/
@[simp]
theorem isolateSet_empty (G : SimpleGraph V) : G.isolateSet ∅ = G := by
  ext u v; simp

/-- Antitonicity of `isolateSet` in the isolated set `S`. -/
theorem isolateSet_anti (G : SimpleGraph V) {S T : Set V} (hST : S ⊆ T) :
    G.isolateSet T ≤ G.isolateSet S :=
  fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨fun h ↦ hu (hST h), fun h ↦ hv (hST h), hadj⟩

private lemma indepNum_anti [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    G₂.indepNum ≤ G₁.indepNum := by
  obtain ⟨s, hs, hcard⟩ := G₂.exists_isNIndepSet_indepNum
  have hs₁ : G₁.IsIndepSet (s : Set V) := fun u hu v hv hne hadj ↦ hs hu hv hne (hle hadj)
  exact hcard ▸ hs₁.card_le_indepNum

/-- For a maximum independent set `A` (`A.card = G.indepNum`) in a finite simple graph `G` and a
maximum-size bipartite matching `M` between `Aᶜ` and `A`, isolating all unmatched vertices
`(A : Set V) \ M.verts` of `A` preserves the independence number of `G`. -/
theorem indepNum_isolateSet_sdiff_verts_eq [Finite V] {G : SimpleGraph V}
    {A : Finset V} (hA : G.IsIndepSet (A : Set V)) (hcard : A.card = G.indepNum)
    {M : G.Subgraph} (hM : M.IsMaxBipartiteMatchingBetween (A : Set V)ᶜ (A : Set V)) :
    (G.isolateSet ((A : Set V) \ M.verts)).indepNum = G.indepNum := by
  have := Fintype.ofFinite V
  classical
  set G' : SimpleGraph V := G.isolateSet ((A : Set V) \ M.verts)
  refine le_antisymm ?_ (indepNum_anti (G.isolateSet_le _))
  obtain ⟨U, hU, hUcard⟩ := G'.exists_isNIndepSet_indepNum
  rw [← hUcard, ← hcard]
  have hU_A : G.IsIndepSet ((U \ A : Finset V) : Set V) := by
    intro u hu v hv hne hadj
    rw [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_coe] at hu hv
    exact hU hu.1 hv.1 hne ⟨fun h ↦ hu.2 h.1, fun h ↦ hv.2 h.1, hadj⟩
  obtain ⟨N, hN, hUN⟩ := hA.isMatchableInto_of_card_eq_indepNum Finset.disjoint_sdiff hU_A hcard
  have hMB := hM.isBipartiteMatchingBetween
  let P : V → Prop := fun x ↦ x ∈ (A : Set V) ∧ x ∈ (U : Set V)
  let M₀ : G.Subgraph :=
    { verts := {x ∈ M.verts | P x ∨ ∃ a, P a ∧ M.Adj x a}
      Adj := fun x y ↦ M.Adj x y ∧ (P x ∨ P y)
      adj_sub := fun h ↦ M.adj_sub h.1
      edge_vert := by
        rintro x y ⟨hxy, hP | hP⟩
        exacts [⟨hxy.fst_mem, Or.inl hP⟩, ⟨hxy.fst_mem, Or.inr ⟨y, hP, hxy⟩⟩]
      symm := ⟨fun _ _ ⟨hxy, hP⟩ ↦ ⟨hxy.symm, hP.symm⟩⟩ }
  have hM₀_bip : M₀.IsBipartiteMatchingBetween (A : Set V)ᶜ (A : Set V) := by
    refine ⟨disjoint_compl_left, ?_,
      fun x hx ↦ hMB.verts_subset hx.1, fun u v hadj ↦ hMB.mem_of_adj hadj.1⟩
    rintro x ⟨hxM, hxP | ⟨a, haP, hxa⟩⟩
    · obtain ⟨y, hxy, hyuniq⟩ := hMB.isMatching hxM
      exact ⟨y, ⟨hxy, Or.inl hxP⟩, fun z hz ↦ hyuniq z hz.1⟩
    · exact ⟨a, ⟨hxa, Or.inr haP⟩, fun z hz ↦ hMB.isMatching.eq_of_adj_right hz.1.symm hxa.symm⟩
  have hM₀_verts_inter :
      M₀.verts ∩ (A : Set V) = M.verts ∩ ((A ∩ U : Finset V) : Set V) := by
    ext x
    simp only [M₀, P, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.coe_inter, Finset.mem_coe]
    refine ⟨?_, fun ⟨hxM, hxA, hxU⟩ ↦ ⟨⟨hxM, Or.inl ⟨hxA, hxU⟩⟩, hxA⟩⟩
    rintro ⟨⟨hxM, ⟨_, hxU⟩ | ⟨a, ⟨haA, _⟩, hxa⟩⟩, hxA⟩
    · exact ⟨hxM, hxA, hxU⟩
    · exact absurd hxA (hMB.mem_left_of_adj haA hxa)
  have hN_bip : N.IsBipartiteMatchingBetween (A : Set V)ᶜ (A : Set V) :=
    hN.mono_left (by simp [Finset.coe_sdiff, Set.sdiff_eq]) disjoint_compl_left
  have hdisj_verts : Disjoint M₀.verts N.verts := by
    rw [Set.disjoint_left]
    intro x hxM₀ hxN
    obtain ⟨y, hxy, -⟩ := hN.isMatching hxN
    rcases hN.mem_of_adj hxy with ⟨hxUA, _⟩ | ⟨hxA, hyUA⟩
    · rw [Finset.coe_sdiff, Set.mem_sdiff] at hxUA
      rcases hxM₀.2 with ⟨hxA, _⟩ | ⟨a, ⟨_, haU⟩, hxa⟩
      · exact hxUA.2 hxA
      · exact hU hxUA.1 haU (M.adj_sub hxa).ne
          ⟨fun h ↦ hxUA.2 h.1, fun h ↦ h.2 hxa.snd_mem, M.adj_sub hxa⟩
    · rw [Finset.coe_sdiff, Set.mem_sdiff] at hyUA
      have hxAU : x ∈ M.verts ∩ ((A ∩ U : Finset V) : Set V) := hM₀_verts_inter ▸ ⟨hxM₀, hxA⟩
      have hxU : x ∈ (U : Set V) := (Finset.mem_inter.mp hxAU.2).2
      exact hU hxU hyUA.1 (N.adj_sub hxy).ne
        ⟨fun h ↦ h.2 hxAU.1, fun h ↦ hyUA.2 h.1, N.adj_sub hxy⟩
  have hM'_bip : (M₀ ⊔ N).IsBipartiteMatchingBetween (A : Set V)ᶜ (A : Set V) := by
    refine ⟨disjoint_compl_left, ?_, Set.union_subset hM₀_bip.verts_subset hN_bip.verts_subset,
      fun u v hadj ↦ hadj.elim hM₀_bip.mem_of_adj hN_bip.mem_of_adj⟩
    refine hM₀_bip.isMatching.sup hN_bip.isMatching ?_
    rwa [hM₀_bip.isMatching.support_eq_verts, hN_bip.isMatching.support_eq_verts]
  have hdisj_edges : Disjoint M₀.edgeSet N.edgeSet := by
    rw [Set.disjoint_left]
    intro e he₀ heN
    induction e using Sym2.ind with | _ u v =>
      exact Set.disjoint_left.mp hdisj_verts he₀.fst_mem heN.fst_mem
  have hcard_M' : (M₀ ⊔ N).edgeSet.ncard = M₀.edgeSet.ncard + N.edgeSet.ncard := by
    rw [Subgraph.edgeSet_sup, Set.ncard_union_eq hdisj_edges]
  have hN_card : N.edgeSet.ncard = (U \ A).card := by
    rw [← hN.ncard_verts_inter_left, Set.inter_eq_right.mpr hUN, Set.ncard_coe_finset]
  have hM₀_card : M₀.edgeSet.ncard = (M.verts ∩ ((A ∩ U : Finset V) : Set V)).ncard := by
    rw [← hM₀_bip.ncard_verts_inter_right, hM₀_verts_inter]
  have hM_split :
      M.edgeSet.ncard =
        (M.verts ∩ ((A ∩ U : Finset V) : Set V)).ncard +
          (M.verts ∩ ((A \ U : Finset V) : Set V)).ncard := by
    rw [← hMB.ncard_verts_inter_right, ← Set.ncard_union_eq]
    · congr 1; ext x
      simp only [Set.mem_inter_iff, Set.mem_union, Finset.coe_inter, Finset.coe_sdiff,
        Set.mem_sdiff, Finset.mem_coe]
      tauto
    · rw [Set.disjoint_left]
      rintro x ⟨_, hx⟩ ⟨_, hx'⟩
      exact (Finset.mem_sdiff.mp hx').2 (Finset.mem_inter.mp hx).2
  have hmax : (M₀ ⊔ N).edgeSet.ncard ≤ M.edgeSet.ncard := hM.ncard_edgeSet_le hM'_bip
  have hdiff_le : (M.verts ∩ ((A \ U : Finset V) : Set V)).ncard ≤ (A \ U).card :=
    (Set.ncard_le_ncard Set.inter_subset_right).trans_eq (Set.ncard_coe_finset _)
  rw [hcard_M', hM₀_card, hN_card, hM_split] at hmax
  have hU_eq : (U \ A).card + (A ∩ U).card = U.card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter U A
  have hA_eq : (A \ U).card + (A ∩ U).card = A.card := Finset.card_sdiff_add_card_inter A U
  lia

/-- Isolating any subset `S ⊆ (A : Set V) \ M.verts` of unmatched vertices of a maximum
independent set `A` preserves the independence number of `G`. -/
theorem indepNum_isolateSet_eq_of_subset [Finite V] {G : SimpleGraph V}
    {A : Finset V} (hA : G.IsIndepSet (A : Set V)) (hcard : A.card = G.indepNum)
    {M : G.Subgraph} (hM : M.IsMaxBipartiteMatchingBetween (A : Set V)ᶜ (A : Set V))
    {S : Set V} (hS : S ⊆ (A : Set V) \ M.verts) :
    (G.isolateSet S).indepNum = G.indepNum :=
  le_antisymm
    ((indepNum_anti (G.isolateSet_anti hS)).trans_eq
      (indepNum_isolateSet_sdiff_verts_eq hA hcard hM))
    (indepNum_anti (G.isolateSet_le S))

end IsolateSet

/-! ### 4. Saturating Maximum Matchings in Bipartite Graphs -/

section SaturatingMaxMatching

private lemma isMatching_subgraphOfAdj {V : Type*} {G : SimpleGraph V} {x z : V}
    (hxz : G.Adj x z) : (G.subgraphOfAdj hxz).IsMatching := by
  intro v hv
  simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl
  · refine ⟨z, rfl, fun w hw ↦ ?_⟩
    rcases Sym2.eq_iff.mp hw with ⟨_, hwz⟩ | ⟨_, hzx⟩
    · exact hwz.symm
    · exact absurd hzx.symm hxz.ne
  · refine ⟨x, Sym2.eq_swap, fun w hw ↦ ?_⟩
    rcases Sym2.eq_iff.mp hw with ⟨hxz_eq, _⟩ | ⟨hxw, _⟩
    · exact absurd hxz_eq hxz.ne
    · exact hxw.symm

/-- In a finite simple graph `G` with disjoint vertex classes `R` and `S`, if `R' ⊆ R` is
matchable into `S`, then there exists a maximum-size bipartite matching between `R` and `S` in `G`
that saturates `R'`. -/
theorem exists_isMaxBipartiteMatchingBetween_subset_verts {V : Type*} [Finite V]
    {G : SimpleGraph V} {R S R' : Set V} (hRS : Disjoint R S) (hR' : R' ⊆ R)
    (hm : G.IsMatchableInto R' S) :
    ∃ M : G.Subgraph, M.IsMaxBipartiteMatchingBetween R S ∧ R' ⊆ M.verts := by
  classical
  obtain ⟨N, hN, hR'N⟩ := hm
  obtain ⟨M₀, hM₀⟩ := exists_isMaxBipartiteMatchingBetween G hRS
  let K : Set ℕ :=
    {k : ℕ | ∃ M : G.Subgraph,
      M.IsMaxBipartiteMatchingBetween R S ∧ (M.edgeSet ∩ N.edgeSet).ncard = k}
  have hne : K.Nonempty := ⟨(M₀.edgeSet ∩ N.edgeSet).ncard, M₀, hM₀, rfl⟩
  have hbdd : BddAbove K :=
    ⟨N.edgeSet.ncard, by rintro _ ⟨M, _, rfl⟩; exact Set.ncard_le_ncard Set.inter_subset_right⟩
  obtain ⟨M, hM, hKmax⟩ := Nat.sSup_mem hne hbdd
  refine ⟨M, hM, ?_⟩
  by_contra hnot
  obtain ⟨x, hxR', hxM⟩ := Set.not_subset.mp hnot
  have hxR : x ∈ R := hR' hxR'
  obtain ⟨z, hxz, -⟩ := hN.isMatching (hR'N hxR')
  have hzS : z ∈ S := hN.mem_right_of_adj hxR' hxz
  have hGxz : G.Adj x z := N.adj_sub hxz
  have hMB := hM.isBipartiteMatchingBetween
  have hzM : z ∈ M.verts := by
    by_contra hzM
    let E₁ : G.Subgraph := G.subgraphOfAdj hGxz
    have hE₁_match : E₁.IsMatching := isMatching_subgraphOfAdj hGxz
    have hdisj₁ : Disjoint M.verts E₁.verts := by
      rw [Set.disjoint_left]
      intro v hvM hvE
      simp only [E₁, subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hvE
      rcases hvE with rfl | rfl <;> [exact hxM hvM; exact hzM hvM]
    have hM₁_bip : (M ⊔ E₁).IsBipartiteMatchingBetween R S := by
      refine ⟨hRS, ?_, Set.union_subset hMB.verts_subset ?_, ?_⟩
      · refine hMB.isMatching.sup hE₁_match ?_
        rwa [hMB.isMatching.support_eq_verts, hE₁_match.support_eq_verts]
      · intro v hv
        simp only [E₁, subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl <;> [exact Or.inl hxR; exact Or.inr hzS]
      · rintro a b (hab | hab)
        · exact hMB.mem_of_adj hab
        · rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [Or.inl ⟨hxR, hzS⟩, Or.inr ⟨hzS, hxR⟩]
    have hxz_not_M : s(x, z) ∉ M.edgeSet := fun h ↦ hxM h.fst_mem
    have hE₁_edges : E₁.edgeSet = {s(x, z)} := by
      ext e; induction e using Sym2.ind with | _ a b =>
        simp only [Subgraph.mem_edgeSet, E₁, subgraphOfAdj_adj, Set.mem_singleton_iff, eq_comm]
    have hcard₁ : (M ⊔ E₁).edgeSet.ncard = M.edgeSet.ncard + 1 := by
      rw [Subgraph.edgeSet_sup, hE₁_edges, Set.union_singleton,
        Set.ncard_insert_of_notMem hxz_not_M]
    have hle₁ := hM.ncard_edgeSet_le hM₁_bip
    lia
  obtain ⟨u, hzu, hu_uniq⟩ := hMB.isMatching hzM
  have huz : M.Adj u z := hzu.symm
  have hux : u ≠ x := fun h ↦ hxM (h ▸ huz.fst_mem)
  have huz_not_N : s(u, z) ∉ N.edgeSet := fun huzN ↦
    hux (hN.isMatching.eq_of_adj_right huzN hxz)
  have hxz_not_M : s(x, z) ∉ M.edgeSet := fun h ↦ hxM h.fst_mem
  let M' : G.Subgraph :=
    { verts := insert x (M.verts \ {u})
      Adj := fun a b ↦ (M.Adj a b ∧ a ≠ u ∧ b ≠ u) ∨ s(x, z) = s(a, b)
      adj_sub := by
        rintro a b (⟨hab, -, -⟩ | hab)
        exacts [M.adj_sub hab, (G.adj_congr_of_sym2 hab).mp hGxz]
      edge_vert := by
        rintro a b (⟨hab, hau, -⟩ | hab)
        · exact Set.mem_insert_of_mem _ ⟨hab.fst_mem, hau⟩
        · rcases Sym2.eq_iff.mp hab with ⟨hxa, _⟩ | ⟨_, hza⟩
          · exact hxa ▸ Set.mem_insert x _
          · exact hza ▸ Set.mem_insert_of_mem _ ⟨hzM, huz.ne.symm⟩
      symm := ⟨fun a b h ↦ h.imp (fun ⟨hab, hau, hbu⟩ ↦ ⟨hab.symm, hbu, hau⟩)
        (fun hab ↦ hab.trans Sym2.eq_swap)⟩ }
  have hM'_match : M'.IsMatching := by
    intro v hv
    rcases eq_or_ne v x with rfl | hvx
    · refine ⟨z, Or.inr rfl, fun y hy ↦ ?_⟩
      rcases hy with ⟨hxy, -, -⟩ | hxy
      · exact False.elim (hxM hxy.fst_mem)
      · rcases Sym2.eq_iff.mp hxy with ⟨-, hzy⟩ | ⟨hxy_eq, hzx⟩
        · exact hzy.symm
        · exact absurd hzx.symm hGxz.ne
    · have hvM_diff : v ∈ M.verts \ {u} := Set.mem_of_mem_insert_of_ne hv hvx
      rcases eq_or_ne v z with rfl | hvz
      · refine ⟨x, Or.inr Sym2.eq_swap, fun y hy ↦ ?_⟩
        rcases hy with ⟨hzy, -, hyu⟩ | hzy
        · exact False.elim (hyu (hu_uniq y hzy))
        · rcases Sym2.eq_iff.mp hzy with ⟨hxz_eq, -⟩ | ⟨hxy_eq, -⟩
          · exact absurd hxz_eq hGxz.ne
          · exact hxy_eq.symm
      · obtain ⟨w, hvw, hw_uniq⟩ := hMB.isMatching hvM_diff.1
        have hwu : w ≠ u := fun h ↦
          hvz (hMB.isMatching.eq_of_adj_right (h ▸ hvw) huz.symm)
        refine ⟨w, Or.inl ⟨hvw, hvM_diff.2, hwu⟩, fun y hy ↦ ?_⟩
        rcases hy with ⟨hvy, -, -⟩ | hvy
        · exact hw_uniq y hvy
        · rcases Sym2.eq_iff.mp hvy with ⟨hxv, -⟩ | ⟨-, hzv⟩
          · exact absurd hxv.symm hvx
          · exact absurd hzv.symm hvz
  have hM'_bip : M'.IsBipartiteMatchingBetween R S := by
    refine ⟨hRS, hM'_match, ?_, ?_⟩
    · rintro v (rfl | hv)
      exacts [Or.inl hxR, hMB.verts_subset hv.1]
    · rintro a b (⟨hab, -, -⟩ | hab)
      · exact hMB.mem_of_adj hab
      · rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inl ⟨hxR, hzS⟩, Or.inr ⟨hzS, hxR⟩]
  have hM'_edges : M'.edgeSet = insert s(x, z) (M.edgeSet \ {s(u, z)}) := by
    ext e
    induction e using Sym2.ind with | _ a b =>
      simp only [Subgraph.mem_edgeSet, M', Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff]
      rw [or_comm]
      refine or_congr ⟨Eq.symm, Eq.symm⟩ ⟨?_, ?_⟩
      · rintro ⟨hab, hau, hbu⟩
        refine ⟨hab, fun heq ↦ ?_⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨-, rfl⟩
        exacts [hau rfl, hbu rfl]
      · rintro ⟨hab, hne_uz⟩
        refine ⟨hab, fun hau ↦ ?_, fun hbu ↦ ?_⟩
        · subst hau
          have hbz : b = z := hMB.isMatching.eq_of_adj_right hab.symm huz.symm
          exact hne_uz (hbz ▸ rfl)
        · subst hbu
          have haz : a = z := hMB.isMatching.eq_of_adj_right hab huz.symm
          exact hne_uz (haz ▸ Sym2.eq_swap)
  have huz_mem_M : s(u, z) ∈ M.edgeSet := huz
  have hxz_not_diff : s(x, z) ∉ M.edgeSet \ {s(u, z)} := fun h ↦ hxz_not_M h.1
  have hM'_card : M'.edgeSet.ncard = M.edgeSet.ncard := by
    rw [hM'_edges, Set.ncard_insert_of_notMem hxz_not_diff]
    exact Set.ncard_sdiff_singleton_add_one huz_mem_M
  have hM'_max : M'.IsMaxBipartiteMatchingBetween R S :=
    ⟨hM'_bip, fun M'' hM'' ↦ (hM.ncard_edgeSet_le hM'').trans_eq hM'_card.symm⟩
  have hinter_eq : M'.edgeSet ∩ N.edgeSet = insert s(x, z) (M.edgeSet ∩ N.edgeSet) := by
    ext e
    rw [hM'_edges]
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    have hxz_N : s(x, z) ∈ N.edgeSet := hxz
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | ⟨heM, _⟩, heN⟩
      exacts [Or.inl rfl, Or.inr ⟨heM, heN⟩]
    · rintro (rfl | ⟨heM, heN⟩)
      exacts [⟨Or.inl rfl, hxz_N⟩, ⟨Or.inr ⟨heM, fun heq ↦ huz_not_N (heq ▸ heN)⟩, heN⟩]
  have hxz_not_inter : s(x, z) ∉ M.edgeSet ∩ N.edgeSet := fun h ↦ hxz_not_M h.1
  have hM'_inter_card : (M'.edgeSet ∩ N.edgeSet).ncard = sSup K + 1 := by
    rw [hinter_eq, Set.ncard_insert_of_notMem hxz_not_inter, hKmax]
  have hle_sup : (M'.edgeSet ∩ N.edgeSet).ncard ≤ sSup K :=
    le_csSup hbdd ⟨M', hM'_max, rfl⟩
  lia

/-- In a finite bipartite graph `H` with bipartition `(R, S)` (`H.IsBipartiteWith R S`) and
maximum matching size `m`, if `R' ⊆ R` is matchable into `S` in `H`, then `H` contains a matching
`M` of size `m` saturating `R'`. -/
theorem IsBipartiteWith.exists_isMatching_ncard_edgeSet_eq_subset_verts {V : Type*} [Finite V]
    {H : SimpleGraph V} {R S R' : Set V} (hbip : H.IsBipartiteWith R S) {m : ℕ}
    (hm_max : IsGreatest {k : ℕ | ∃ M : H.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k} m)
    (hR' : R' ⊆ R) (hm : H.IsMatchableInto R' S) :
    ∃ M : H.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = m ∧ R' ⊆ M.verts := by
  obtain ⟨M, hM, hR'M⟩ := exists_isMaxBipartiteMatchingBetween_subset_verts hbip.disjoint hR' hm
  have hM_match : M.IsMatching := hM.isBipartiteMatchingBetween.isMatching
  refine ⟨M, hM_match, le_antisymm (hm_max.2 ⟨M, hM_match, rfl⟩) ?_, hR'M⟩
  obtain ⟨M₁, hM₁_match, rfl⟩ := hm_max.1
  exact hM.ncard_edgeSet_le (hbip.isBipartiteMatchingBetween_iff.mpr hM₁_match)

end SaturatingMaxMatching

/-! ### 5. Generalised Zykov Symmetrisation (`\mathrm{GZS}`) -/

section GenZykovSymm

/-- Generalised Zykov symmetrisation `G.genZykovSymm A B` (`\mathrm{GZS}(G \mid A, B)`): the
simple graph on `V` obtained from `G` by deleting all edges incident with `B` and adding all edges
between distinct vertices of `A` and `B`. -/
def genZykovSymm {V : Type*} (G : SimpleGraph V) (A B : Set V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u ∉ B ∧ v ∉ B ∧ G.Adj u v) ∨ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
  symm.symm _ _ h :=
    ⟨h.1.symm, by
      rcases h.2 with ⟨hu, hv, hadj⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
      exacts [Or.inl ⟨hv, hu, hadj.symm⟩, Or.inr (Or.inr ⟨hv, hu⟩), Or.inr (Or.inl ⟨hv, hu⟩)]⟩
  loopless.irrefl _ h := h.1 rfl

/-- Decomposition of `G.genZykovSymm A B` as `G.isolateSet B ⊔ (⊤ : SimpleGraph V).between A B`. -/
theorem genZykovSymm_def {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    G.genZykovSymm A B = G.isolateSet B ⊔ (⊤ : SimpleGraph V).between A B := by
  ext u v
  simp only [genZykovSymm, sup_adj, isolateSet_adj, between_adj, top_adj]
  exact ⟨fun ⟨hne, h⟩ ↦ h.imp id (fun h' ↦ ⟨hne, h'⟩),
    fun h ↦ h.elim (fun h' ↦ ⟨h'.2.2.ne, Or.inl h'⟩) (fun ⟨hne, h'⟩ ↦ ⟨hne, Or.inr h'⟩)⟩

/-- Decidability of adjacency in `G.genZykovSymm A B`. -/
instance instDecidableRelGenZykovSymmAdj {V : Type*} (G : SimpleGraph V) (A B : Set V)
    [DecidableEq V] [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] [DecidableRel G.Adj] :
    DecidableRel (G.genZykovSymm A B).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (u ≠ v ∧ ((u ∉ B ∧ v ∉ B ∧ G.Adj u v) ∨ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))))

/-- Adjacency characterization in `G.genZykovSymm A B`. -/
@[simp]
theorem genZykovSymm_adj {V : Type*} {G : SimpleGraph V} {A B : Set V} {u v : V} :
    (G.genZykovSymm A B).Adj u v ↔
      u ≠ v ∧ ((u ∉ B ∧ v ∉ B ∧ G.Adj u v) ∨ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :=
  Iff.rfl

/-- Simplified adjacency characterization in `G.genZykovSymm A B` when `Disjoint A B`. -/
theorem genZykovSymm_adj_of_disjoint {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hAB : Disjoint A B) {u v : V} :
    (G.genZykovSymm A B).Adj u v ↔
      (u ∉ B ∧ v ∉ B ∧ G.Adj u v) ∨ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
  rw [genZykovSymm_adj, and_iff_right_iff_imp]
  rintro (⟨_, _, hadj⟩ | ⟨huA, hvB⟩ | ⟨huB, hvA⟩)
  · exact hadj.ne
  · exact fun h ↦ Set.disjoint_left.mp hAB huA (h ▸ hvB)
  · exact fun h ↦ Set.disjoint_right.mp hAB huB (h ▸ hvA)

/-- Symmetrising with `B = ∅` leaves `G` unchanged. -/
@[simp]
theorem genZykovSymm_empty_right {V : Type*} (G : SimpleGraph V) (A : Set V) :
    G.genZykovSymm A ∅ = G := by
  ext u v
  simp only [genZykovSymm_adj, Set.mem_empty_iff_false, not_false_eq_true, true_and, and_false,
    false_and, or_false, and_iff_right_iff_imp]
  exact Adj.ne

/-- Symmetrising with `A = ∅` isolates `B`. -/
@[simp]
theorem genZykovSymm_empty_left {V : Type*} (G : SimpleGraph V) (B : Set V) :
    G.genZykovSymm ∅ B = G.isolateSet B := by
  ext u v
  simp only [genZykovSymm_adj, isolateSet_adj, Set.mem_empty_iff_false, false_and, and_false,
    or_false, and_iff_right_iff_imp]
  exact fun h ↦ h.2.2.ne

/-- Every vertex `b ∈ B` has neighbor set equal to `A` in `G.genZykovSymm A B` when
`Disjoint A B`. -/
theorem neighborSet_genZykovSymm_of_mem_right {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hAB : Disjoint A B) {b : V} (hb : b ∈ B) :
    (G.genZykovSymm A B).neighborSet b = A := by
  ext v
  rw [mem_neighborSet, genZykovSymm_adj_of_disjoint hAB]
  have hbA : b ∉ A := Set.disjoint_right.mp hAB hb
  simp [hb, hbA]

/-- Every vertex `b ∈ B` has neighbor finset equal to `A` in
`G.genZykovSymm (A : Set V) (B : Set V)` when `Disjoint A B`. -/
theorem neighborFinset_genZykovSymm_of_mem_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} (hAB : Disjoint A B)
    {b : V} (hb : b ∈ B) :
    (G.genZykovSymm (A : Set V) (B : Set V)).neighborFinset b = A := by
  ext v
  rw [mem_neighborFinset, ← mem_neighborSet,
    neighborSet_genZykovSymm_of_mem_right (Finset.disjoint_coe.mpr hAB) hb, Finset.mem_coe]

/-- Deleting `A` from `G.genZykovSymm A B` yields `(G.induce Aᶜ).isolateSet (Subtype.val ⁻¹' B)`. -/
theorem induce_compl_genZykovSymm {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    (G.genZykovSymm A B).induce Aᶜ = (G.induce Aᶜ).isolateSet (Subtype.val ⁻¹' B) := by
  ext ⟨u, huA⟩ ⟨v, hvA⟩
  rw [Set.mem_compl_iff] at huA hvA
  simp only [induce_adj, genZykovSymm_adj, isolateSet_adj, Set.mem_preimage, huA, hvA,
    false_and, and_false, or_false, and_iff_right_iff_imp]
  exact fun h ↦ h.2.2.ne

/-- Deleting `B` from `G.genZykovSymm A B` yields `G.induce Bᶜ`. -/
theorem induce_compl_right_genZykovSymm {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    (G.genZykovSymm A B).induce Bᶜ = G.induce Bᶜ := by
  ext ⟨u, huB⟩ ⟨v, hvB⟩
  rw [Set.mem_compl_iff] at huB hvB
  simp only [induce_adj, genZykovSymm_adj, huB, hvB, not_false_eq_true, true_and, and_false,
    false_and, or_false, and_iff_right_iff_imp]
  exact Adj.ne

/-- If `A` is independent in `G` and disjoint from `B`, then `A` remains independent in
`G.genZykovSymm A B`. -/
theorem IsIndepSet.genZykovSymm_left {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hA : G.IsIndepSet A) (hAB : Disjoint A B) :
    (G.genZykovSymm A B).IsIndepSet A := by
  intro u huA v hvA hne hadj
  rw [genZykovSymm_adj_of_disjoint hAB] at hadj
  rcases hadj with ⟨_, _, hG⟩ | ⟨_, hvB⟩ | ⟨huB, _⟩
  · exact hA huA hvA hne hG
  · exact Set.disjoint_left.mp hAB hvA hvB
  · exact Set.disjoint_left.mp hAB huA huB

/-- When `Disjoint A B`, `B` is an independent set in `G.genZykovSymm A B`. -/
theorem isIndepSet_genZykovSymm_right {V : Type*} (G : SimpleGraph V) {A B : Set V}
    (hAB : Disjoint A B) :
    (G.genZykovSymm A B).IsIndepSet B := by
  intro u huB v hvB _ hadj
  rw [genZykovSymm_adj_of_disjoint hAB] at hadj
  rcases hadj with ⟨huB', _, _⟩ | ⟨huA, _⟩ | ⟨_, hvA⟩
  · exact huB' huB
  · exact Set.disjoint_left.mp hAB huA huB
  · exact Set.disjoint_left.mp hAB hvA hvB

/-- An independent set `U` of `G.genZykovSymm A B` disjoint from `B` is independent in `G`. -/
theorem IsIndepSet.of_genZykovSymm_of_disjoint_right {V : Type*} {G : SimpleGraph V}
    {A B U : Set V} (hU : (G.genZykovSymm A B).IsIndepSet U) (hd : Disjoint U B) :
    G.IsIndepSet U := fun _ huU _ hvU hne hadj ↦
  hU huU hvU hne ⟨hne, Or.inl ⟨Set.disjoint_left.mp hd huU, Set.disjoint_left.mp hd hvU, hadj⟩⟩

/-- If `U` is independent in `G.genZykovSymm A B` with `Disjoint A B` and `U ∩ A` is nonempty,
then `U` is disjoint from `B`. -/
theorem IsIndepSet.disjoint_right_of_genZykovSymm {V : Type*} {G : SimpleGraph V}
    {A B U : Set V} (hU : (G.genZykovSymm A B).IsIndepSet U) (hAB : Disjoint A B)
    (hUA : (U ∩ A).Nonempty) :
    Disjoint U B := by
  obtain ⟨a, haU, haA⟩ := hUA
  rw [Set.disjoint_left]
  intro b hbU hbB
  have hab : a ≠ b := fun h ↦ Set.disjoint_left.mp hAB haA (h ▸ hbB)
  exact hU haU hbU hab ((genZykovSymm_adj_of_disjoint hAB).mpr (Or.inr (Or.inl ⟨haA, hbB⟩)))

/-! ### 5a. Edge Counts and Clique-Freeness under Generalised Zykov Symmetrisation -/

/-- Exact edge-count identity for generalised Zykov symmetrisation: for disjoint `A B : Finset V`,
`#(G.genZykovSymm A B).edgeFinset + ∑ b ∈ B, G.degree b =
  #G.edgeFinset + B.card * A.card + #(G.induce B).edgeFinset`. -/
theorem card_edgeFinset_genZykovSymm_add_sum_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} (hAB : Disjoint A B) :
    #(G.genZykovSymm (A : Set V) (B : Set V)).edgeFinset + ∑ b ∈ B, G.degree b =
      #G.edgeFinset + B.card * A.card + #(G.induce (B : Set V)).edgeFinset := by
  set G₀ : SimpleGraph V := G.isolateSet (B : Set V)
  set G_cut : SimpleGraph V := G.between (B : Set V) (B : Set V)ᶜ
  set K_AB : SimpleGraph V := (⊤ : SimpleGraph V).between (A : Set V) (B : Set V)
  have hG'_ef : (G.genZykovSymm (A : Set V) (B : Set V)).edgeFinset =
      G₀.edgeFinset ∪ K_AB.edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ u v =>
      simp [G.genZykovSymm_def (A : Set V) (B : Set V), G₀, K_AB]
  have hdisj_G₀_KAB : Disjoint G₀.edgeFinset K_AB.edgeFinset := by
    rw [disjoint_edgeFinset, SimpleGraph.disjoint_left]
    rintro u v ⟨huB, hvB, _⟩ ⟨_, ⟨_, hvB'⟩ | ⟨huB', _⟩⟩
    exacts [hvB hvB', huB huB']
  have hcard_KAB : #K_AB.edgeFinset = B.card * A.card := by
    have hK_eq : K_AB.edgeFinset = (B ×ˢ A).image (fun p ↦ s(p.1, p.2)) := by
      ext e
      induction e using Sym2.ind with | _ u v =>
        simp only [mem_edgeFinset, mem_edgeSet, K_AB, between_adj, top_adj, Finset.mem_coe,
          Finset.mem_image, Finset.mem_product, Prod.exists, Sym2.eq_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨huA, hvB⟩ | ⟨huB, hvA⟩⟩
          exacts [⟨v, u, ⟨hvB, huA⟩, Or.inr ⟨rfl, rfl⟩⟩, ⟨u, v, ⟨huB, hvA⟩, Or.inl ⟨rfl, rfl⟩⟩]
        · rintro ⟨b, a, ⟨hbB, haA⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨fun h ↦ Finset.disjoint_right.mp hAB hbB (h ▸ haA), Or.inr ⟨hbB, haA⟩⟩
          · exact ⟨fun h ↦ Finset.disjoint_left.mp hAB haA (h ▸ hbB), Or.inl ⟨haA, hbB⟩⟩
    rw [hK_eq, Finset.card_image_of_injOn, Finset.card_product]
    rintro ⟨b₁, a₁⟩ h₁ ⟨b₂, a₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h₁.1 (Finset.disjoint_left.mp hAB h₂.2)
  have hG'_card : #(G.genZykovSymm (A : Set V) (B : Set V)).edgeFinset =
      #G₀.edgeFinset + B.card * A.card := by
    rw [hG'_ef, Finset.card_union_of_disjoint hdisj_G₀_KAB, hcard_KAB]
  let embB : Sym2 ↥(B : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let E_BB : Finset (Sym2 V) := (G.induce (B : Set V)).edgeFinset.map embB
  have hmem_EBB : ∀ u v : V, s(u, v) ∈ E_BB ↔ u ∈ B ∧ v ∈ B ∧ G.Adj u v := by
    intro u v
    simp only [E_BB, embB, Finset.mem_map, Function.Embedding.coeFn_mk, mem_edgeFinset]
    refine ⟨?_, fun ⟨huB, hvB, hadj⟩ ↦ ⟨s(⟨u, huB⟩, ⟨v, hvB⟩), hadj, rfl⟩⟩
    rintro ⟨e, he, heq⟩
    induction e using Sym2.ind with | _ x y =>
      rw [Sym2.map_mk] at heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨x.property, y.property, he⟩, ⟨y.property, x.property, he.symm⟩]
  have hG_part : G.edgeFinset = (G₀.edgeFinset ∪ G_cut.edgeFinset) ∪ E_BB := by
    ext e
    induction e using Sym2.ind with | _ u v =>
      simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, hmem_EBB, G₀, isolateSet_adj,
        G_cut, between_adj, Set.mem_compl_iff, Finset.mem_coe]
      by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B <;> tauto
  have hdisj_0_cut : Disjoint G₀.edgeFinset G_cut.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he₀ hec
    induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at he₀ hec
      exact hec.2.elim (fun h ↦ he₀.1 h.1) (fun h ↦ he₀.2.1 h.2)
  have hdisj_0cut_BB : Disjoint (G₀.edgeFinset ∪ G_cut.edgeFinset) E_BB := by
    rw [Finset.disjoint_left]
    intro e he heBB
    induction e using Sym2.ind with | _ u v =>
      rw [hmem_EBB] at heBB
      rcases Finset.mem_union.mp he with he₀ | hec
      · rw [mem_edgeFinset, mem_edgeSet] at he₀; exact he₀.1 heBB.1
      · rw [mem_edgeFinset, mem_edgeSet] at hec
        exact hec.2.elim (fun h ↦ h.2 heBB.2.1) (fun h ↦ h.1 heBB.1)
  have hG_card :
      #G.edgeFinset = #G₀.edgeFinset + #G_cut.edgeFinset + #(G.induce (B : Set V)).edgeFinset := by
    rw [hG_part, Finset.card_union_of_disjoint hdisj_0cut_BB,
      Finset.card_union_of_disjoint hdisj_0_cut, Finset.card_map embB]
  have hbip_cut : G_cut.IsBipartiteWith (B : Set V) ((Bᶜ : Finset V) : Set V) := by
    simpa only [Finset.coe_compl] using G.between_isBipartiteWith disjoint_compl_right
  have hsum_cut : ∑ b ∈ B, G_cut.degree b = #G_cut.edgeFinset :=
    isBipartiteWith_sum_degrees_eq_card_edges hbip_cut
  have hsum_ind :
      ∑ b ∈ B, #(G.neighborFinset b ∩ B) = 2 * #(G.induce (B : Set V)).edgeFinset := by
    rw [← sum_degrees_eq_twice_card_edges (G.induce (B : Set V)), ← Finset.sum_coe_sort B]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_inter.mp hv).2⟩) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_inter, mem_neighborFinset] at hv
      exact (mem_neighborFinset _ _ _).mpr hv.1
    · exact fun _ _ _ _ h ↦ congrArg Subtype.val h
    · intro ⟨v, hvB⟩ hv
      rw [mem_neighborFinset] at hv
      exact ⟨v, Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hv, hvB⟩, rfl⟩
  have hdeg_split : ∀ b ∈ B, G.degree b = G_cut.degree b + #(G.neighborFinset b ∩ B) := by
    intro b hb
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    have hpart : G.neighborFinset b = G_cut.neighborFinset b ∪ (G.neighborFinset b ∩ B) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset, G_cut, between_adj,
        Set.mem_compl_iff, Finset.mem_coe]
      by_cases hvB : v ∈ B <;> simp [hb, hvB]
    have hdisj : Disjoint (G_cut.neighborFinset b) (G.neighborFinset b ∩ B) := by
      rw [Finset.disjoint_left]
      intro v hv_cut hv_in
      rw [mem_neighborFinset] at hv_cut
      exact hv_cut.2.elim (fun h ↦ h.2 (Finset.mem_inter.mp hv_in).2) (fun h ↦ h.1 hb)
    conv_lhs => rw [hpart]
    exact Finset.card_union_of_disjoint hdisj
  have hsum_deg :
      ∑ b ∈ B, G.degree b = #G_cut.edgeFinset + 2 * #(G.induce (B : Set V)).edgeFinset := by
    rw [Finset.sum_congr rfl hdeg_split, Finset.sum_add_distrib, hsum_cut, hsum_ind]
  lia

/-- If `Disjoint A B` and every `b ∈ B` satisfies `G.degree b ≤ A.card`, then generalised Zykov
symmetrisation does not decrease the number of edges:
`#G.edgeFinset ≤ #(G.genZykovSymm A B).edgeFinset`. -/
theorem card_edgeFinset_le_genZykovSymm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} (hAB : Disjoint A B)
    (hdeg : ∀ b ∈ B, G.degree b ≤ A.card) :
    #G.edgeFinset ≤ #(G.genZykovSymm (A : Set V) (B : Set V)).edgeFinset := by
  have hid := card_edgeFinset_genZykovSymm_add_sum_degree (G := G) hAB
  have hsum_le : ∑ b ∈ B, G.degree b ≤ B.card * A.card :=
    (Finset.sum_le_sum hdeg).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
  lia

/-- Under `Disjoint A B` and `∀ b ∈ B, G.degree b ≤ A.card`, generalised Zykov symmetrisation
preserves `#G.edgeFinset` if and only if every `b ∈ B` has degree `A.card` in `G` and `B` is an
independent set in `G`. -/
theorem card_edgeFinset_genZykovSymm_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} (hAB : Disjoint A B)
    (hdeg : ∀ b ∈ B, G.degree b ≤ A.card) :
    #(G.genZykovSymm (A : Set V) (B : Set V)).edgeFinset = #G.edgeFinset ↔
      (∀ b ∈ B, G.degree b = A.card) ∧ G.IsIndepSet (B : Set V) := by
  have hid := card_edgeFinset_genZykovSymm_add_sum_degree (G := G) hAB
  have hsum_le : ∑ b ∈ B, G.degree b ≤ B.card * A.card :=
    (Finset.sum_le_sum hdeg).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
  have hind_zero : #(G.induce (B : Set V)).edgeFinset = 0 ↔ G.IsIndepSet (B : Set V) := by
    rw [Finset.card_eq_zero, edgeFinset_eq_empty]
    refine ⟨fun h u hu v hv _ hadj ↦ ?_, fun h ↦ ?_⟩
    · have hadj' : (G.induce (B : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
      rw [h] at hadj'; exact hadj'
    · ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [induce_adj, bot_adj, iff_false]
      exact fun hadj ↦ h hu hv hadj.ne hadj
  have hsum_eq_iff : ∑ b ∈ B, G.degree b = B.card * A.card ↔ ∀ b ∈ B, G.degree b = A.card := by
    have hconst : B.card * A.card = ∑ _b ∈ B, A.card := by rw [Finset.sum_const, smul_eq_mul]
    rw [hconst, Finset.sum_eq_sum_iff_of_le hdeg]
  rw [← hind_zero, ← hsum_eq_iff]
  lia

/-- Strict edge-count increase under generalised Zykov symmetrisation when `Disjoint A B`,
`∀ b ∈ B, G.degree b ≤ A.card`, and either some `b ∈ B` has `G.degree b < A.card` or `B` is not
independent in `G`. -/
theorem card_edgeFinset_lt_genZykovSymm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} (hAB : Disjoint A B)
    (hdeg : ∀ b ∈ B, G.degree b ≤ A.card)
    (hstrict : (∃ b ∈ B, G.degree b < A.card) ∨ ¬ G.IsIndepSet (B : Set V)) :
    #G.edgeFinset < #(G.genZykovSymm (A : Set V) (B : Set V)).edgeFinset := by
  refine lt_of_le_of_ne (card_edgeFinset_le_genZykovSymm hAB hdeg) fun heq ↦ ?_
  obtain ⟨hdeg_eq, hind⟩ := (card_edgeFinset_genZykovSymm_eq_iff hAB hdeg).mp heq.symm
  exact hstrict.elim (fun ⟨b, hb, hlt⟩ ↦ (hdeg_eq b hb ▸ hlt).false) (fun hnot ↦ hnot hind)

/-- Generalised Zykov symmetrisation preserves `CliqueFree r` for every `r ≥ 3` whenever `A` and
`B` are disjoint and `A` is an independent set in `G`. -/
theorem CliqueFree.genZykovSymm {V : Type*} {G : SimpleGraph V} {A B : Set V} {r : ℕ}
    (hG : G.CliqueFree r) (hAB : Disjoint A B) (hA : G.IsIndepSet A) (hr : 3 ≤ r) :
    (G.genZykovSymm A B).CliqueFree r := by
  classical
  intro K ⟨hK_clique, hK_card⟩
  by_cases hKB : ∃ b ∈ K, b ∈ B
  · obtain ⟨b, hbK, hbB⟩ := hKB
    have herase_card : 2 ≤ (K.erase b).card := by
      rw [Finset.card_erase_of_mem hbK, hK_card]; lia
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp herase_card
    rw [Finset.mem_erase] at hu hv
    have huA : u ∈ A := by
      rw [← neighborSet_genZykovSymm_of_mem_right hAB hbB, mem_neighborSet]
      exact hK_clique hbK hu.2 hu.1.symm
    have hvA : v ∈ A := by
      rw [← neighborSet_genZykovSymm_of_mem_right hAB hbB, mem_neighborSet]
      exact hK_clique hbK hv.2 hv.1.symm
    exact (hA.genZykovSymm_left hAB) huA hvA huv (hK_clique hu.2 hv.2 huv)
  · push Not at hKB
    refine hG K ⟨fun u hu v hv hne ↦ ?_, hK_card⟩
    rcases (genZykovSymm_adj_of_disjoint hAB).mp (hK_clique hu hv hne) with
      ⟨_, _, hGadj⟩ | ⟨_, hvB⟩ | ⟨huB, _⟩
    · exact hGadj
    · exact absurd hvB (hKB v hv)
    · exact absurd huB (hKB u hu)

/-- Generalised Zykov symmetrisation preserves triangle-freeness (`CliqueFree 3`) whenever `A` and
`B` are disjoint and `A` is an independent set in `G`. -/
theorem CliqueFree.genZykovSymm_three {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hG : G.CliqueFree 3) (hAB : Disjoint A B) (hA : G.IsIndepSet A) :
    (G.genZykovSymm A B).CliqueFree 3 :=
  hG.genZykovSymm hAB hA le_rfl

/-! ### 5b. Independence-Number Preservation under Generalised Zykov Symmetrisation -/

/-- Set-union form of independence-number preservation under generalised Zykov symmetrisation,
avoiding any `DecidableEq V` assumption: for disjoint maximum independent sets `A` and `B` in a
finite graph `G`, a maximum bipartite matching `M` between `((A : Set V) ∪ (B : Set V))ᶜ` and `B`,
and any `B' ⊆ (B : Set V) \ M.verts`, `(G.genZykovSymm A B').indepNum = G.indepNum`. -/
theorem indepNum_genZykovSymm_eq_of_union {V : Type*} [Finite V] {G : SimpleGraph V}
    {A B : Finset V} (hAB : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hcardA : A.card = G.indepNum) (hcardB : B.card = G.indepNum)
    {M : G.Subgraph}
    (hM : M.IsMaxBipartiteMatchingBetween ((A : Set V) ∪ (B : Set V))ᶜ (B : Set V))
    {B' : Set V} (hB' : B' ⊆ (B : Set V) \ M.verts) :
    (G.genZykovSymm (A : Set V) B').indepNum = G.indepNum := by
  classical
  have hAB_coe : Disjoint (A : Set V) (B : Set V) := Finset.disjoint_coe.mpr hAB
  have hAB' : Disjoint (A : Set V) B' := hAB_coe.mono_right (hB'.trans Set.sdiff_subset)
  set G' : SimpleGraph V := G.genZykovSymm (A : Set V) B'
  refine le_antisymm ?_ (hcardA ▸ (hA.genZykovSymm_left hAB').card_le_indepNum)
  obtain ⟨U, hU, hUcard⟩ := G'.exists_isNIndepSet_indepNum
  rw [← hUcard]
  by_cases hUA : ((U : Set V) ∩ (A : Set V)).Nonempty
  · exact (hU.of_genZykovSymm_of_disjoint_right
      (hU.disjoint_right_of_genZykovSymm hAB' hUA)).card_le_indepNum
  · rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hUA
    let W : Type _ := ↥((A : Set V)ᶜ)
    let H : SimpleGraph W := G.induce (A : Set V)ᶜ
    have hB_sub : (B : Set V) ⊆ (A : Set V)ᶜ := Set.disjoint_right.mp hAB_coe
    let B_H : Finset W := B.subtype (· ∈ (A : Set V)ᶜ)
    have hBH_card : B_H.card = B.card := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem (fun b hb ↦ hB_sub hb)]
    have hBH_ind : H.IsIndepSet (B_H : Set W) := by
      intro x hx y hy hne hadj
      exact hB (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hy)
        (Subtype.coe_ne_coe.mpr hne) hadj
    have hH_indepNum : H.indepNum = G.indepNum := by
      refine le_antisymm ?_ (hcardB ▸ hBH_card ▸ hBH_ind.card_le_indepNum)
      obtain ⟨I, hI, hIcard⟩ := H.exists_isNIndepSet_indepNum
      let I_G : Finset V := I.map (Embedding.subtype _)
      have hIG_ind : G.IsIndepSet (I_G : Set V) := by
        intro u hu v hv hne hadj
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
        exact hI hx hy (Subtype.ext_iff.not.mpr hne) hadj
      simpa only [I_G, Finset.card_map, hIcard] using hIG_ind.card_le_indepNum
    have hMB := hM.isBipartiteMatchingBetween
    have hM_verts_sub : M.verts ⊆ (A : Set V)ᶜ := fun v hv ↦
      (hMB.verts_subset hv).elim (fun hvAB hvA ↦ hvAB (Or.inl hvA)) (fun hvB ↦ hB_sub hvB)
    let M_H : H.Subgraph :=
      { verts := Subtype.val ⁻¹' M.verts
        Adj := fun x y ↦ M.Adj x.val y.val
        adj_sub := fun h ↦ M.adj_sub h
        edge_vert := fun h ↦ h.fst_mem
        symm := ⟨fun _ _ h ↦ h.symm⟩ }
    have hMH_bip : M_H.IsBipartiteMatchingBetween (B_H : Set W)ᶜ (B_H : Set W) := by
      refine ⟨disjoint_compl_left, ?_, fun x _ ↦ (em (x ∈ (B_H : Set W))).symm, ?_⟩
      · intro x hx
        obtain ⟨v, hxv, hv_uniq⟩ := hMB.isMatching hx
        exact ⟨⟨v, hM_verts_sub hxv.snd_mem⟩, hxv, fun y hy ↦ Subtype.ext (hv_uniq y.val hy)⟩
      · intro x y hxy
        rcases hMB.mem_of_adj hxy with ⟨hxAB, hyB⟩ | ⟨hxB, hyAB⟩
        · exact Or.inl ⟨fun hxBH ↦ hxAB (Or.inr (Finset.mem_subtype.mp hxBH)),
            Finset.mem_subtype.mpr hyB⟩
        · exact Or.inr ⟨Finset.mem_subtype.mpr hxB,
            fun hyBH ↦ hyAB (Or.inr (Finset.mem_subtype.mp hyBH))⟩
    have hMH_card : M_H.edgeSet.ncard = M.edgeSet.ncard := by
      rw [← hMH_bip.ncard_verts_inter_right, ← hMB.ncard_verts_inter_right,
        ← Set.ncard_image_of_injective _ (Subtype.val_injective (p := (· ∈ (A : Set V)ᶜ)))]
      congr 1; ext v
      simp only [M_H, B_H, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Finset.mem_coe,
        Finset.mem_subtype]
      exact ⟨fun ⟨x, ⟨hxM, hxB⟩, hxv⟩ ↦ hxv ▸ ⟨hxM, hxB⟩,
        fun ⟨hvM, hvB⟩ ↦ ⟨⟨v, hM_verts_sub hvM⟩, ⟨hvM, hvB⟩, rfl⟩⟩
    have hMH_max : M_H.IsMaxBipartiteMatchingBetween (B_H : Set W)ᶜ (B_H : Set W) := by
      refine ⟨hMH_bip, fun N_H hNH ↦ ?_⟩
      let N_G : G.Subgraph :=
        { verts := Subtype.val '' N_H.verts
          Adj := fun u v ↦ ∃ (hu : u ∈ (A : Set V)ᶜ) (hv : v ∈ (A : Set V)ᶜ),
            N_H.Adj ⟨u, hu⟩ ⟨v, hv⟩
          adj_sub := by rintro _ _ ⟨_, _, h⟩; exact N_H.adj_sub h
          edge_vert := by rintro u _ ⟨hu, _, h⟩; exact ⟨⟨u, hu⟩, h.fst_mem, rfl⟩
          symm := ⟨by rintro _ _ ⟨hu, hv, h⟩; exact ⟨hv, hu, h.symm⟩⟩ }
      have hdisj_AB_B : Disjoint ((A : Set V) ∪ (B : Set V))ᶜ (B : Set V) :=
        disjoint_compl_left.mono_left (Set.compl_subset_compl.mpr Set.subset_union_right)
      have hNG_bip :
          N_G.IsBipartiteMatchingBetween ((A : Set V) ∪ (B : Set V))ᶜ (B : Set V) := by
        refine ⟨hdisj_AB_B, ?_, ?_, ?_⟩
        · rintro _ ⟨x, hx, rfl⟩
          obtain ⟨y, hxy, hy_uniq⟩ := hNH.isMatching hx
          refine ⟨y.val, ⟨x.property, y.property, hxy⟩, ?_⟩
          rintro v ⟨_, hv, hxv⟩
          exact congrArg Subtype.val (hy_uniq ⟨v, hv⟩ hxv)
        · rintro _ ⟨x, hx, rfl⟩
          rcases hNH.verts_subset hx with hxBc | hxB
          · exact Or.inl fun h ↦ h.elim x.property fun hB' ↦ hxBc (Finset.mem_subtype.mpr hB')
          · exact Or.inr (Finset.mem_subtype.mp hxB)
        · rintro u v ⟨hu, hv, huv⟩
          rcases hNH.mem_of_adj huv with ⟨huBc, hvB⟩ | ⟨huB, hvBc⟩
          · exact Or.inl ⟨fun h ↦ h.elim hu fun hB' ↦ huBc (Finset.mem_subtype.mpr hB'),
              Finset.mem_subtype.mp hvB⟩
          · exact Or.inr ⟨Finset.mem_subtype.mp huB,
              fun h ↦ h.elim hv fun hB' ↦ hvBc (Finset.mem_subtype.mpr hB')⟩
      have hNG_card : N_H.edgeSet.ncard = N_G.edgeSet.ncard := by
        rw [← hNH.ncard_verts_inter_right, ← hNG_bip.ncard_verts_inter_right,
          ← Set.ncard_image_of_injective _ (Subtype.val_injective (p := (· ∈ (A : Set V)ᶜ)))]
        congr 1; ext v
        simp only [N_G, B_H, Set.mem_image, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_subtype]
        exact ⟨fun ⟨x, ⟨hxN, hxB⟩, hxv⟩ ↦ hxv ▸ ⟨⟨x, hxN, rfl⟩, hxB⟩,
          fun ⟨⟨x, hxN, hxv⟩, hvB⟩ ↦ ⟨x, ⟨hxN, hxv.symm ▸ hvB⟩, hxv⟩⟩
      rw [hMH_card, hNG_card]
      exact hM.ncard_edgeSet_le hNG_bip
    have hB'_sub : Subtype.val ⁻¹' B' ⊆ (B_H : Set W) \ M_H.verts := fun x hx ↦
      ⟨Finset.mem_subtype.mpr (hB' hx).1, (hB' hx).2⟩
    have hcard_BH : B_H.card = H.indepNum := (hBH_card.trans hcardB).trans hH_indepNum.symm
    have hiso_eq : (H.isolateSet (Subtype.val ⁻¹' B')).indepNum = G.indepNum := by
      rw [indepNum_isolateSet_eq_of_subset hBH_ind hcard_BH hMH_max hB'_sub, hH_indepNum]
    have hU_sub : (U : Set V) ⊆ (A : Set V)ᶜ := Set.disjoint_left.mp hUA
    let U_H : Finset W := U.subtype (· ∈ (A : Set V)ᶜ)
    have hUH_card : U_H.card = U.card := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem (fun u hu ↦ hU_sub hu)]
    have hUH_ind : (H.isolateSet (Subtype.val ⁻¹' B')).IsIndepSet (U_H : Set W) := by
      rw [← induce_compl_genZykovSymm G (A : Set V) B']
      intro x hx y hy hne hadj
      exact hU (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hy)
        (Subtype.coe_ne_coe.mpr hne) hadj
    rw [← hUH_card, ← hiso_eq]
    exact hUH_ind.card_le_indepNum

/-- For disjoint maximum independent sets `A` and `B` (`A.card = G.indepNum` and
`B.card = G.indepNum`) in a finite simple graph `G`, a maximum-size bipartite matching `M` between
`(A ∪ B)ᶜ` and `B`, and any subset `B' ⊆ (B : Set V) \ M.verts`, the generalised Zykov
symmetrisation `G.genZykovSymm A B'` has the same independence number as `G`. -/
theorem indepNum_genZykovSymm_eq {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hAB : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hcardA : A.card = G.indepNum) (hcardB : B.card = G.indepNum)
    {M : G.Subgraph}
    (hM : M.IsMaxBipartiteMatchingBetween (((A ∪ B : Finset V) : Set V)ᶜ) (B : Set V))
    {B' : Set V} (hB' : B' ⊆ (B : Set V) \ M.verts) :
    (G.genZykovSymm (A : Set V) B').indepNum = G.indepNum := by
  rw [Finset.coe_union] at hM
  exact indepNum_genZykovSymm_eq_of_union hAB hA hB hcardA hcardB hM hB'

end GenZykovSymm

/-! ### 6. Nontrivial and Sharpness Witnesses -/

section Witnesses

private lemma indepNum_pathGraph_four : (pathGraph 4).indepNum = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs, hcard⟩ := (pathGraph 4).exists_isNIndepSet_indepNum
    rw [← hcard]
    by_contra! hgt
    obtain ⟨t, hts, ht3⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
    have hno3 : ∀ t : Finset (Fin 4), t.card = 3 → ¬ (pathGraph 4).IsIndepSet (t : Set (Fin 4)) :=
      by decide
    exact hno3 t ht3 (hs.mono (Finset.coe_subset.mpr hts))
  · have hind : (pathGraph 4).IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by decide
    simpa using hind.card_le_indepNum

/-- Joint non-vacuity witness on the 4-vertex path `pathGraph 4`: for disjoint maximum independent
sets `A = {0, 2}` and `B = {1, 3}` (each of size `indepNum = 2`), generalised Zykov symmetrisation
strictly increases the edge count (`3 < 4`) while preserving `CliqueFree 3` and `indepNum = 2`. -/
theorem card_edgeFinset_lt_and_indepNum_eq_genZykovSymm_pathGraph_four :
    let G := pathGraph 4
    let A : Finset (Fin 4) := {0, 2}
    let B : Finset (Fin 4) := {1, 3}
    G.CliqueFree 3 ∧
      #(G.edgeFinset) < #(G.genZykovSymm (A : Set (Fin 4)) (B : Set (Fin 4))).edgeFinset ∧
      (G.genZykovSymm (A : Set (Fin 4)) (B : Set (Fin 4))).CliqueFree 3 ∧
      (G.genZykovSymm (A : Set (Fin 4)) (B : Set (Fin 4))).indepNum = G.indepNum := by
  dsimp only
  have hAB : Disjoint ({0, 2} : Finset (Fin 4)) {1, 3} := by decide
  have hA : (pathGraph 4).IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by decide
  have hB : (pathGraph 4).IsIndepSet (({1, 3} : Finset (Fin 4)) : Set (Fin 4)) := by decide
  have hcf : (pathGraph 4).CliqueFree 3 := by rw [← cliqueFinset_eq_empty_iff]; decide
  have hdeg : ∀ b ∈ ({1, 3} : Finset (Fin 4)),
      (pathGraph 4).degree b ≤ ({0, 2} : Finset (Fin 4)).card := by decide
  have hstrict : ∃ b ∈ ({1, 3} : Finset (Fin 4)),
      (pathGraph 4).degree b < ({0, 2} : Finset (Fin 4)).card := ⟨3, by decide, by decide⟩
  have hM : (⊥ : (pathGraph 4).Subgraph).IsMaxBipartiteMatchingBetween
      ((({0, 2} ∪ {1, 3} : Finset (Fin 4)) : Set (Fin 4))ᶜ)
      (({1, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    have hempty : ((({0, 2} ∪ {1, 3} : Finset (Fin 4)) : Set (Fin 4))ᶜ) = ∅ := by
      ext x; fin_cases x <;> simp
    rw [hempty]
    exact ⟨Subgraph.isBipartiteMatchingBetween_bot_iff.mpr (Set.empty_disjoint _),
      fun M' hM' ↦ by simpa using hM'.ncard_edgeSet_le_left⟩
  have hcardA : ({0, 2} : Finset (Fin 4)).card = (pathGraph 4).indepNum := by
    rw [indepNum_pathGraph_four]; decide
  have hcardB : ({1, 3} : Finset (Fin 4)).card = (pathGraph 4).indepNum := by
    rw [indepNum_pathGraph_four]; decide
  exact ⟨hcf, card_edgeFinset_lt_genZykovSymm hAB hdeg (Or.inl hstrict),
    hcf.genZykovSymm_three (Finset.disjoint_coe.mpr hAB) hA,
    indepNum_genZykovSymm_eq hAB hA hB hcardA hcardB hM (by simp)⟩

private lemma indepNum_cycleGraph_five : (cycleGraph 5).indepNum = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs, hcard⟩ := (cycleGraph 5).exists_isNIndepSet_indepNum
    rw [← hcard]
    by_contra! hgt
    obtain ⟨t, hts, ht3⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
    have hno3 : ∀ t : Finset (Fin 5), t.card = 3 → ¬ (cycleGraph 5).IsIndepSet (t : Set (Fin 5)) :=
      by decide
    exact hno3 t ht3 (hs.mono (Finset.coe_subset.mpr hts))
  · have hind : (cycleGraph 5).IsIndepSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) := by decide
    simpa using hind.card_le_indepNum

/-- Joint non-vacuity witness on the non-bipartite 5-cycle `cycleGraph 5` with a nonempty outside
vertex set `(A ∪ B)ᶜ = {4}` and a nonempty maximum bipartite matching `M` (matching `4` to `3`):
for `A = {0, 2}`, `B = {1, 3}`, and unmatched subset `B' = {1} = B \ M.verts`, `genZykovSymm`
preserves both `CliqueFree 3` and `indepNum = 2`, and `B` is matchable into `A`. -/
theorem cycleGraph_five_genZykovSymm_witness :
    let G := cycleGraph 5
    let A : Finset (Fin 5) := {0, 2}
    let B : Finset (Fin 5) := {1, 3}
    G.CliqueFree 3 ∧
      G.IsMatchableInto (B : Set (Fin 5)) (A : Set (Fin 5)) ∧
      (G.genZykovSymm (A : Set (Fin 5)) ({1} : Set (Fin 5))).CliqueFree 3 ∧
      (G.genZykovSymm (A : Set (Fin 5)) ({1} : Set (Fin 5))).indepNum = G.indepNum := by
  dsimp only
  have hAB : Disjoint ({0, 2} : Finset (Fin 5)) {1, 3} := by decide
  have hA : (cycleGraph 5).IsIndepSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) := by decide
  have hB : (cycleGraph 5).IsIndepSet (({1, 3} : Finset (Fin 5)) : Set (Fin 5)) := by decide
  have hcf : (cycleGraph 5).CliqueFree 3 := by rw [← cliqueFinset_eq_empty_iff]; decide
  have hadj43 : (cycleGraph 5).Adj 4 3 := by decide
  let M : (cycleGraph 5).Subgraph := (cycleGraph 5).subgraphOfAdj hadj43
  have hcompl : ((({0, 2} ∪ {1, 3} : Finset (Fin 5)) : Set (Fin 5))ᶜ) = {(4 : Fin 5)} := by
    ext x; fin_cases x <;> simp
  have hM_bip : M.IsBipartiteMatchingBetween
      ((({0, 2} ∪ {1, 3} : Finset (Fin 5)) : Set (Fin 5))ᶜ)
      (({1, 3} : Finset (Fin 5)) : Set (Fin 5)) := by
    rw [hcompl]
    refine ⟨by simp, isMatching_subgraphOfAdj hadj43, ?_, ?_⟩
    · intro v hv
      simp only [M, subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl <;> simp
    · intro u v huv
      rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hM_card : M.edgeSet.ncard = 1 := by
    have hedges : M.edgeSet = {s((4 : Fin 5), 3)} := by
      ext e; induction e using Sym2.ind with | _ a b =>
        simp only [Subgraph.mem_edgeSet, M, subgraphOfAdj_adj, Set.mem_singleton_iff, eq_comm]
    rw [hedges, Set.ncard_singleton]
  have hM_max : M.IsMaxBipartiteMatchingBetween
      ((({0, 2} ∪ {1, 3} : Finset (Fin 5)) : Set (Fin 5))ᶜ)
      (({1, 3} : Finset (Fin 5)) : Set (Fin 5)) := by
    refine ⟨hM_bip, fun M' hM' ↦ ?_⟩
    rw [hM_card]
    exact hM'.ncard_edgeSet_le_left.trans (by rw [hcompl, Set.ncard_singleton])
  have hcardA : ({0, 2} : Finset (Fin 5)).card = (cycleGraph 5).indepNum := by
    rw [indepNum_cycleGraph_five]; decide
  have hcardB : ({1, 3} : Finset (Fin 5)).card = (cycleGraph 5).indepNum := by
    rw [indepNum_cycleGraph_five]; decide
  refine ⟨hcf, hA.isMatchableInto_of_card_eq_indepNum hAB hB hcardA,
    hcf.genZykovSymm_three (by simp) hA,
    indepNum_genZykovSymm_eq hAB hA hB hcardA hcardB hM_max ?_⟩
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  simp [M]

/-- Sharpness of the `G.IsIndepSet A` hypothesis in `CliqueFree.genZykovSymm_three`: on `Fin 3`,
the single-edge graph `edge 0 1` is triangle-free (`CliqueFree 3`), `A = {0, 1}` and `B = {2}` are
disjoint, and `A` is not independent; `genZykovSymm` creates a triangle and fails `CliqueFree 3`. -/
theorem not_cliqueFree_three_genZykovSymm_edge_fin_three :
    let G := SimpleGraph.edge (0 : Fin 3) 1
    let A : Set (Fin 3) := {0, 1}
    let B : Set (Fin 3) := {2}
    G.CliqueFree 3 ∧ Disjoint A B ∧ ¬ (G.genZykovSymm A B).CliqueFree 3 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro K ⟨hK, hcard⟩
    have hle : K.card ≤ Fintype.card (Fin 3) := Finset.card_le_univ K
    rw [Fintype.card_fin] at hle
    have huniv : K = Finset.univ :=
      Finset.eq_univ_of_card K ((Fintype.card_fin 3).symm ▸ hcard)
    subst huniv
    have h02 : (SimpleGraph.edge (0 : Fin 3) 1).Adj 0 2 := hK (by simp) (by simp) (by decide)
    simp [SimpleGraph.edge_adj] at h02
  · rw [Set.disjoint_left]
    intro x hx hxB
    rw [Set.mem_singleton_iff] at hxB
    subst hxB
    simp at hx
  · intro hcf
    refine hcf {0, 1, 2} (is3Clique_triple_iff.mpr ⟨?_, by simp, by simp⟩)
    simp [SimpleGraph.edge_adj]

/-- Sharpness of the `B' ⊆ (B : Set V) \ M.verts` hypothesis in `indepNum_genZykovSymm_eq`: on
`cycleGraph 5` with disjoint maximum independent sets `A = {0, 2}` and `B = {1, 3}`, symmetrising
all of `B` (including the vertex `3` matched into `(A ∪ B)ᶜ = {4}`) strictly increases `indepNum`
from `2` to at least `3` (`{1, 3, 4}` becomes independent). -/
theorem indepNum_lt_genZykovSymm_cycleGraph_five_full :
    (cycleGraph 5).indepNum <
      ((cycleGraph 5).genZykovSymm ({0, 2} : Set (Fin 5)) ({1, 3} : Set (Fin 5))).indepNum := by
  rw [indepNum_cycleGraph_five]
  let S : Finset (Fin 5) := {1, 3, 4}
  have hind : ((cycleGraph 5).genZykovSymm
      (({0, 2} : Finset (Fin 5)) : Set (Fin 5))
      (({1, 3} : Finset (Fin 5)) : Set (Fin 5))).IsIndepSet (S : Set (Fin 5)) := by decide
  simp only [Finset.coe_insert, Finset.coe_singleton] at hind
  have hle := hind.card_le_indepNum
  have hcard : S.card = 3 := by decide
  lia

end Witnesses

end SimpleGraph
