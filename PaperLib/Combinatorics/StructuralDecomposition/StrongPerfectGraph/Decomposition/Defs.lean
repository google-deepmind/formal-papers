/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Proper 2-joins, homogeneous pairs and skew partitions

The decomposition theorem for Berge graphs uses three ways to cut a graph into pieces. A proper
2-join splits the vertices into two sides so that the edges between the sides form two complete
bipartite graphs. A proper homogeneous pair is a pair of disjoint sets `A, B` such that every other
vertex is complete or anticomplete to each of them, with all four combinations present. A skew
partition splits the vertices into a set that is not connected and a set that is not anticonnected,
and it is balanced if the pair is balanced. This file defines these decompositions and star cutsets.

## Main definitions

* `IsProper2Join`: proper 2-joins
* `AdmitsProper2Join`: the graph has a proper 2-join
* `IsProperHomogeneousPair`: proper homogeneous pairs
* `AdmitsProperHomogeneousPair`: the graph has a proper homogeneous pair
* `IsSkewPartition`: skew partitions
* `AdmitsSkewPartition`: the graph has a skew partition
* `IsBalancedSkewPartition`: balanced skew partitions
* `AdmitsBalancedSkewPartition`: the graph has a balanced skew partition
* `IsStarCutset`: star cutsets
* `AdmitsStarCutset`: the graph has a star cutset

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* G. Cornuéjols, W. H. Cunningham, *Compositions for perfect graphs*, Discrete Math. 55 (1985)
  245–254, doi:10.1016/S0012-365X(85)80001-7
* V. Chvátal, N. Sbihi, *Bull-free Berge graphs are perfect*, Graphs Combin. 3 (1987) 127–139,
  doi:10.1007/BF01788536
* V. Chvátal, *Star-cutsets and perfect graphs*, J. Combin. Theory Ser. B 39 (1985) 189–199,
  doi:10.1016/0095-8956(85)90049-8
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Proper 2-joins -/

/-- The partition `(X₁, X₂)` of the vertices is a proper 2-join. There are disjoint nonempty sets
`A₁, B₁ ⊆ X₁` and `A₂, B₂ ⊆ X₂` such that a vertex of `X₁` and a vertex of `X₂` are adjacent exactly
when both lie in the `A`-sets or both lie in the `B`-sets. Every component of `Xᵢ` meets both `Aᵢ`
and `Bᵢ`. If `Aᵢ = {a}` and `Bᵢ = {b}`, then every path from `a` to `b` with vertex set `Xᵢ` has odd
length at least three. -/
@[expose] def IsProper2Join (G : SimpleGraph V) (X₁ X₂ : Set V) : Prop :=
  X₁ ∪ X₂ = Set.univ ∧ Disjoint X₁ X₂ ∧
  ∃ A₁ B₁ A₂ B₂ : Set V,
    -- `Aᵢ, Bᵢ ⊆ Xᵢ`
    A₁ ⊆ X₁ ∧ B₁ ⊆ X₁ ∧ A₂ ⊆ X₂ ∧ B₂ ⊆ X₂ ∧
    -- nonempty
    A₁.Nonempty ∧ B₁.Nonempty ∧ A₂.Nonempty ∧ B₂.Nonempty ∧
    -- disjoint (`Aᵢ` from `Bᵢ`)
    Disjoint A₁ B₁ ∧ Disjoint A₂ B₂ ∧
    -- `A₁` is complete to `A₂`, `B₁` is complete to `B₂`, and no other edges cross between
    -- `X₁` and `X₂`
    (∀ u ∈ X₁, ∀ v ∈ X₂, G.Adj u v ↔ ((u ∈ A₁ ∧ v ∈ A₂) ∨ (u ∈ B₁ ∧ v ∈ B₂))) ∧
    -- every component of `G|Xᵢ` meets both `Aᵢ` and `Bᵢ`
    (∀ C : Set V, IsComponent G X₁ C → (C ∩ A₁).Nonempty ∧ (C ∩ B₁).Nonempty) ∧
    (∀ C : Set V, IsComponent G X₂ C → (C ∩ A₂).Nonempty ∧ (C ∩ B₂).Nonempty) ∧
    -- if `|Aᵢ| = |Bᵢ| = 1` and `G|Xᵢ` is a path joining their members,
    -- then that path has odd length `≥ 3`
    (∀ a b : V, A₁ = {a} → B₁ = {b} → ∀ p : List V, IsPathFrom G p a b →
        {v : V | v ∈ p} = X₁ → Odd (pathLength p) ∧ 3 ≤ pathLength p) ∧
    (∀ a b : V, A₂ = {a} → B₂ = {b} → ∀ p : List V, IsPathFrom G p a b →
        {v : V | v ∈ p} = X₂ → Odd (pathLength p) ∧ 3 ≤ pathLength p)

/-- The graph `G` admits a proper 2-join: some partition of its vertices is a proper 2-join. -/
@[expose] def AdmitsProper2Join (G : SimpleGraph V) : Prop :=
  ∃ X₁ X₂ : Set V, IsProper2Join G X₁ X₂

/-! ### Proper homogeneous pairs -/

/-- The pair `(A, B)` is a proper homogeneous pair. The sets are disjoint and nonempty, and every
vertex outside `A ∪ B` is complete or anticomplete to `A`, and complete or anticomplete to `B`. Some
vertices are complete to both sets, some are complete to `A` and anticomplete to `B`, some are
anticomplete to `A` and complete to `B`, and some are anticomplete to both. -/
@[expose] def IsProperHomogeneousPair (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
  -- `A₁ ∪ A₂ = V(G) \ (A ∪ B)`, with `A₁, A₂` taken over `V(G) \ A`
  {v : V | VertexComplete G v A} ∪ {v : V | v ∉ A ∧ VertexAnticomplete G v A}
    = (A ∪ B)ᶜ ∧
  -- `B₁ ∪ B₂ = V(G) \ (A ∪ B)`, with `B₁, B₂` taken over `V(G) \ B`
  {v : V | VertexComplete G v B} ∪ {v : V | v ∉ B ∧ VertexAnticomplete G v B}
    = (A ∪ B)ᶜ ∧
  -- `A₁ ∩ B₁` is nonempty
  ({v : V | VertexComplete G v A} ∩ {v : V | VertexComplete G v B}).Nonempty ∧
  -- `A₁ ∩ B₂` is nonempty
  ({v : V | VertexComplete G v A} ∩ {v : V | VertexAnticomplete G v B}).Nonempty ∧
  -- `A₂ ∩ B₁` is nonempty
  ({v : V | VertexAnticomplete G v A} ∩ {v : V | VertexComplete G v B}).Nonempty ∧
  -- `A₂ ∩ B₂` is nonempty
  ({v : V | VertexAnticomplete G v A} ∩ {v : V | VertexAnticomplete G v B}).Nonempty

/-- The graph `G` admits a proper homogeneous pair. -/
@[expose] def AdmitsProperHomogeneousPair (G : SimpleGraph V) : Prop :=
  ∃ A B : Set V, IsProperHomogeneousPair G A B

/-! ### Skew partitions -/

/-- The pair `(A, B)` is a skew partition: `A` and `B` partition the vertices, `A` is not connected,
and `B` is not anticonnected. Since the empty set is connected, both sets are nonempty. -/
@[expose] def IsSkewPartition (G : SimpleGraph V) (A B : Set V) : Prop :=
  A ∪ B = Set.univ ∧ Disjoint A B ∧ ¬ ConnectedSet G A ∧ ¬ AnticonnectedSet G B

/-- The graph `G` admits a skew partition. -/
@[expose] def AdmitsSkewPartition (G : SimpleGraph V) : Prop :=
  ∃ A B : Set V, IsSkewPartition G A B

/-- The pair `(A, B)` is a balanced skew partition: a skew partition such that no odd path joins two
nonadjacent vertices of `B` with interior in `A`, and no odd antipath joins two adjacent vertices of
`A` with interior in `B`. -/
@[expose] def IsBalancedSkewPartition (G : SimpleGraph V) (A B : Set V) : Prop :=
  IsSkewPartition G A B ∧ Balanced G A B

/-- The graph `G` admits a balanced skew partition. -/
@[expose] def AdmitsBalancedSkewPartition (G : SimpleGraph V) : Prop :=
  ∃ A B : Set V, IsBalancedSkewPartition G A B

/-! ### Star cutsets -/

/-- The pair `(A, B)` is a star cutset: a skew partition in which some vertex of `B` is adjacent to
all other vertices of `B`. -/
@[expose] def IsStarCutset (G : SimpleGraph V) (A B : Set V) : Prop :=
  IsSkewPartition G A B ∧ ∃ v ∈ B, ∀ u ∈ B, u ≠ v → G.Adj v u

/-- The graph `G` admits a star cutset. -/
@[expose] def AdmitsStarCutset (G : SimpleGraph V) : Prop :=
  ∃ A B : Set V, IsStarCutset G A B

/-! ### Examples -/

section Examples

/-- If every vertex of `X` other than `c` is adjacent to `c ∈ X`, then `X` is connected. -/
private theorem connectedSet_of_star {W : Type*} {H : SimpleGraph W} {X : Set W} {c : W}
    (hc : c ∈ X) (h : ∀ x ∈ X, x ≠ c → H.Adj x c) : ConnectedSet H X := by
  have hr : ∀ x : X, (H.induce X).Reachable x ⟨c, hc⟩ := fun ⟨x, hx⟩ => by
    by_cases hxc : x = c
    · subst hxc; rfl
    · exact SimpleGraph.Adj.reachable (by simpa using h x hx hxc)
  exact fun x y => (hr x).trans (hr y).symm

/-- Two distinct nonadjacent vertices do not form a connected set. -/
private theorem not_connectedSet_pair {W : Type*} {H : SimpleGraph W} {a b : W} (hab : a ≠ b)
    (hn : ¬ H.Adj a b) : ¬ ConnectedSet H {a, b} := by
  intro hc
  obtain ⟨w⟩ := hc ⟨a, by simp⟩ ⟨b, by simp⟩
  obtain ⟨d, -, hd, hd'⟩ := w.exists_boundary_dart {⟨a, by simp⟩} rfl (by simpa using hab.symm)
  rw [Set.mem_singleton_iff] at hd hd'
  have hadj := d.adj
  rw [hd, SimpleGraph.induce_adj] at hadj
  rcases d.snd.2 with h | h
  · exact hd' (Subtype.ext h)
  · exact hn (h ▸ hadj)

/-- A path that starts and ends at the same vertex has length zero, so its length is not odd. -/
private theorem not_odd_pathLength_of_isPathFrom_self {W : Type*} {H : SimpleGraph W} {p : List W}
    {u : W} (hp : IsPathFrom H p u u) : ¬ Odd (pathLength p) := by
  obtain ⟨⟨hne, hnd, -⟩, hh, hl⟩ := hp
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain rfl : a = u := by simpa using hh
  cases l with
  | nil => simp [pathLength]
  | cons b l =>
    rw [List.getLast?_cons_cons] at hl
    exact absurd (List.mem_of_getLast? hl) (List.nodup_cons.1 hnd).1

/-- The graph used in the 2-join witness below. The side `X₁ = {0, 1, 2}` has the edges `02` and
`12`, the side `X₂ = {3, 4, 5}` has the edges `35` and `45`, and the edges between the sides join
`{0, 1}` to `{3, 4}` and `2` to `5`. -/
private def twoJoinWitness : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈
    [(0, 2), (1, 2), (3, 5), (4, 5), (0, 3), (0, 4), (1, 3), (1, 4), (2, 5)]

private instance : DecidableRel twoJoinWitness.Adj := fun x y => by
  unfold twoJoinWitness; infer_instance

/-- If `X` is connected, then every component of `X` is `X` itself, so it meets every set that `X`
meets. -/
private theorem inter_nonempty_of_isComponent {W : Type*} {H : SimpleGraph W} {X A B C : Set W}
    (hX : ConnectedSet H X) (hC : IsComponent H X C) (hA : (X ∩ A).Nonempty)
    (hB : (X ∩ B).Nonempty) : (C ∩ A).Nonempty ∧ (C ∩ B).Nonempty := by
  rw [← hC.2.2 X hC.1 subset_rfl hX]
  exact ⟨hA, hB⟩

/-- A set with two distinct elements is not a singleton. -/
private theorem pair_ne_singleton {W : Type*} {a b c : W} (hab : a ≠ b) :
    ({a, b} : Set W) ≠ {c} :=
  fun h => hab ((h.subset (by simp)).trans (h.subset (by simp : b ∈ _)).symm)

/-- The sides `{0, 1, 2}` and `{3, 4, 5}` form a proper 2-join with `A₁ = {0, 1}`, `B₁ = {2}`,
`A₂ = {3, 4}` and `B₂ = {5}`. Each side is connected, so it is its own only component. The path
conditions hold vacuously since `A₁` and `A₂` have two vertices each. -/
example : IsProper2Join twoJoinWitness {0, 1, 2} {3, 4, 5} := by
  have h₁ : ConnectedSet twoJoinWitness {0, 1, 2} := connectedSet_of_star (c := 2) (by simp)
    (by decide)
  have h₂ : ConnectedSet twoJoinWitness {3, 4, 5} := connectedSet_of_star (c := 5) (by simp)
    (by decide)
  refine ⟨by ext v; revert v; decide, Set.disjoint_left.2 fun v hv hv' => ?_, {0, 1}, {2}, {3, 4},
    {5}, by intro v; revert v; decide, by intro v; revert v; decide, by intro v; revert v; decide,
    by intro v; revert v; decide, ⟨0, by simp⟩, ⟨2, rfl⟩, ⟨3, by simp⟩, ⟨5, rfl⟩,
    Set.disjoint_left.2 fun v hv hv' => ?_, Set.disjoint_left.2 fun v hv hv' => ?_,
    by decide, fun C hC => inter_nonempty_of_isComponent h₁ hC ⟨0, by simp⟩ ⟨2, by simp⟩,
    fun C hC => inter_nonempty_of_isComponent h₂ hC ⟨3, by simp⟩ ⟨5, by simp⟩,
    fun a b hA => absurd hA (pair_ne_singleton (by decide)),
    fun a b hA => absurd hA (pair_ne_singleton (by decide))⟩ <;>
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hv' <;>
  omega

/-- The graph used in the homogeneous pair witness below: `A = {0, 1}` and `B = {2, 3}` with the
edges `02` and `13`, and four more vertices `4, 5, 6, 7` that see both sets, only `A`, only `B`,
and neither. -/
private def homogeneousPairWitness : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈
    [(0, 2), (1, 3), (4, 0), (4, 1), (4, 2), (4, 3), (5, 0), (5, 1), (6, 2), (6, 3)]

private instance : DecidableRel homogeneousPairWitness.Adj := fun x y => by
  unfold homogeneousPairWitness; infer_instance

/-- The sets `{0, 1}` and `{2, 3}` form a proper homogeneous pair. -/
example : IsProperHomogeneousPair homogeneousPairWitness {0, 1} {2, 3} := by
  refine ⟨Set.disjoint_left.2 ?_, ⟨0, by simp⟩, ⟨2, by simp⟩, ?_, ?_, ⟨4, ?_⟩, ⟨5, ?_⟩, ⟨6, ?_⟩,
    ⟨7, ?_⟩⟩
  · intro v hv hv'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hv'
    omega
  all_goals simp only [VertexComplete, VertexAnticomplete]
  · ext v; revert v; decide
  · ext v; revert v; decide
  all_goals decide

/-- The graph `K₄` minus the edge `02`. -/
private def skewWitness : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ [(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)]

private instance : DecidableRel skewWitness.Adj := fun x y => by
  unfold skewWitness; infer_instance

/-- In `K₄` minus the edge `02`, the pair `({0, 2}, {1, 3})` is a skew partition: `0` and `2` are
not adjacent, and `1` and `3` are. -/
private theorem isSkewPartition_skewWitness : IsSkewPartition skewWitness {0, 2} {1, 3} := by
  refine ⟨?_, Set.disjoint_left.2 ?_, not_connectedSet_pair (by decide) (by decide),
    not_connectedSet_pair (by decide) (by decide)⟩
  · ext v; fin_cases v <;> simp
  · intro v hv hv'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hv'
    omega

/-- The skew partition of `K₄` minus an edge is balanced. The two vertices of `{1, 3}` are
adjacent, so an odd path between nonadjacent vertices of `{1, 3}` would start and end at the same
vertex. The same holds for antipaths and `{0, 2}`. -/
example : IsBalancedSkewPartition skewWitness {0, 2} {1, 3} := by
  refine ⟨isSkewPartition_skewWitness, fun u v p hu hv huv hp _ => ?_,
    fun u v p hu hv huv hp _ => ?_⟩ <;>
  · obtain rfl : u = v := by
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | rfl | exact absurd huv (by decide)
    exact not_odd_pathLength_of_isPathFrom_self hp

/-- In `K₄` minus the edge `02`, the skew partition `({0, 2}, {1, 3})` is a star cutset with centre
`1`. -/
example : IsStarCutset skewWitness {0, 2} {1, 3} :=
  ⟨isSkewPartition_skewWitness, 1, by simp, fun u hu hu1 => by
    rcases hu with rfl | rfl
    · exact absurd rfl hu1
    · decide⟩

end Examples

end PaperLib.PerfectGraph
