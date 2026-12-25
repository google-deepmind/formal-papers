/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# Proper 2-joins, homogeneous pairs and skew partitions

The decomposition theorem for Berge graphs uses three ways to cut a graph into pieces. A proper
2-join splits the vertices into two sides so that the edges between the sides form two complete
bipartite graphs. A proper homogeneous pair is a pair of disjoint sets `A, B` such that every other
vertex is complete or anticomplete to each of them, with all four combinations present. A skew
partition splits the vertices into a set that is not connected and a set that is not anticonnected,
and it is balanced if the pair is balanced. This file defines these decompositions and star cutsets.

## Main definitions

* `IsProper2JoinSide`: the conditions on one side of a proper 2-join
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

## Main results

* `IsProperHomogeneousPair.compl`: a proper homogeneous pair is also one of the complement
* `IsStarCutset.isSkewPartition`: a star cutset with at least two vertices gives a skew partition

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

variable {V : Type*}

/-! ### Proper 2-joins -/

/-- The conditions on one side `X` of a proper 2-join, with its sets `A` and `B`. The sets `A` and
`B` are disjoint nonempty subsets of `X`, and every component of `X` meets both. If `A = {a}` and
`B = {b}`, then every path from `a` to `b` with vertex set `X` has odd length at least three. -/
structure IsProper2JoinSide (G : SimpleGraph V) (X A B : Set V) : Prop where
  /-- The set `A` lies in `X`. -/
  left_subset : A ⊆ X
  /-- The set `B` lies in `X`. -/
  right_subset : B ⊆ X
  /-- The set `A` is nonempty. -/
  left_nonempty : A.Nonempty
  /-- The set `B` is nonempty. -/
  right_nonempty : B.Nonempty
  /-- The sets `A` and `B` are disjoint. -/
  disjoint : Disjoint A B
  /-- Every component of `X` meets `A` and `B`. -/
  component_meets : ∀ C, IsComponent G X C → (C ∩ A).Nonempty ∧ (C ∩ B).Nonempty
  /-- If `A` and `B` are single vertices and `X` is the vertex set of a path between them, then this
  path has odd length at least three. -/
  odd_of_path : ∀ a b, A = {a} → B = {b} → ∀ p, IsPathFrom G p a b → {v | v ∈ p} = X →
    Odd (pathLength p) ∧ 3 ≤ pathLength p

/-- The partition `(X₁, X₂)` of the vertices is a proper 2-join, with the sets `A₁, B₁ ⊆ X₁` and
`A₂, B₂ ⊆ X₂`. Every vertex of `A₁` is adjacent to every vertex of `A₂`, every vertex of `B₁` is
adjacent to every vertex of `B₂`, and there are no other edges between `X₁` and `X₂`. Both sides
satisfy the conditions of `IsProper2JoinSide`. -/
structure IsProper2Join (G : SimpleGraph V) (X₁ A₁ B₁ X₂ A₂ B₂ : Set V) : Prop where
  /-- The sets `X₁` and `X₂` partition the vertices. -/
  isCompl : IsCompl X₁ X₂
  /-- The sets `A₁, B₁ ⊆ X₁` satisfy the conditions for a side. -/
  side₁ : IsProper2JoinSide G X₁ A₁ B₁
  /-- The sets `A₂, B₂ ⊆ X₂` satisfy the conditions for a side. -/
  side₂ : IsProper2JoinSide G X₂ A₂ B₂
  /-- The edges between `X₁` and `X₂` are the pairs in `A₁ × A₂` and in `B₁ × B₂`. -/
  adj_iff : ∀ u ∈ X₁, ∀ v ∈ X₂, G.Adj u v ↔ (u ∈ A₁ ∧ v ∈ A₂) ∨ (u ∈ B₁ ∧ v ∈ B₂)

/-- The graph `G` admits a proper 2-join: some partition of its vertices is a proper 2-join. -/
@[expose] def AdmitsProper2Join (G : SimpleGraph V) : Prop :=
  ∃ X₁ A₁ B₁ X₂ A₂ B₂ : Set V, IsProper2Join G X₁ A₁ B₁ X₂ A₂ B₂

/-- If every vertex of `X` reaches both `A` and `B` inside `X`, then every component of `X` meets
`A` and `B`, so the component condition for a side of a proper 2-join holds. -/
theorem IsProper2JoinSide.of_reachableIn {G : SimpleGraph V} {X A B : Set V} (hAX : A ⊆ X)
    (hBX : B ⊆ X) (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B)
    (h : ∀ v ∈ X, (∃ a ∈ A, ReachableIn G X v a) ∧ ∃ b ∈ B, ReachableIn G X v b)
    (hodd : ∀ a b, A = {a} → B = {b} → ∀ p, IsPathFrom G p a b → {v | v ∈ p} = X →
      Odd (pathLength p) ∧ 3 ≤ pathLength p) : IsProper2JoinSide G X A B :=
  ⟨hAX, hBX, hA, hB, hAB, fun _ hC => ⟨hC.inter_nonempty (hA.mono hAX) fun v hv => (h v hv).1,
    hC.inter_nonempty (hA.mono hAX) fun v hv => (h v hv).2⟩, hodd⟩

/-- If `X` is connected, then its only component is `X`, and this component meets `A` and `B`. So
the component condition for a side of a proper 2-join holds. -/
theorem IsProper2JoinSide.of_connectedSet {G : SimpleGraph V} {X A B : Set V}
    (hX : ConnectedSet G X) (hAX : A ⊆ X) (hBX : B ⊆ X) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : Disjoint A B)
    (hodd : ∀ a b, A = {a} → B = {b} → ∀ p, IsPathFrom G p a b → {v | v ∈ p} = X →
      Odd (pathLength p) ∧ 3 ≤ pathLength p) : IsProper2JoinSide G X A B :=
  .of_reachableIn hAX hBX hA hB hAB (fun _ hv =>
    ⟨hA.imp fun _ ha => ⟨ha, hX.reachableIn subset_rfl hv (hAX ha)⟩,
      hB.imp fun _ hb => ⟨hb, hX.reachableIn subset_rfl hv (hBX hb)⟩⟩) hodd

/-- Exchanging the two sides of a proper 2-join gives a proper 2-join. -/
theorem IsProper2Join.symm {G : SimpleGraph V} {X₁ A₁ B₁ X₂ A₂ B₂ : Set V}
    (h : IsProper2Join G X₁ A₁ B₁ X₂ A₂ B₂) : IsProper2Join G X₂ A₂ B₂ X₁ A₁ B₁ :=
  ⟨h.isCompl.symm, h.side₂, h.side₁, fun u hu v hv => by
    rw [G.adj_comm, h.adj_iff v hv u hu, and_comm, @and_comm (v ∈ B₁)]⟩

/-! ### Proper homogeneous pairs -/

/-- The pair `(A, B)` is a proper homogeneous pair. The sets are disjoint and nonempty. The vertices
outside `A ∪ B` are exactly the vertices complete to `A` together with the vertices outside `A` that
are anticomplete to `A`, and the same holds for `B`. Some vertices are complete to both sets, some
are complete to `A` and anticomplete to `B`, some are anticomplete to `A` and complete to `B`, and
some are anticomplete to both.

The words "outside `A`" matter. Without them the definition also asks that every vertex of `A` has a
neighbour in `A`, and the same for `B`. -/
structure IsProperHomogeneousPair (G : SimpleGraph V) (A B : Set V) : Prop where
  /-- The sets `A` and `B` are disjoint. -/
  disjoint : Disjoint A B
  /-- The set `A` is nonempty. -/
  left_nonempty : A.Nonempty
  /-- The set `B` is nonempty. -/
  right_nonempty : B.Nonempty
  /-- A vertex lies outside `A ∪ B` exactly when it is complete to `A`, or it is outside `A` and
  anticomplete to `A`. -/
  notMem_iff_left : ∀ v, v ∉ A ∪ B ↔ VertexComplete G v A ∨ v ∉ A ∧ VertexAnticomplete G v A
  /-- A vertex lies outside `A ∪ B` exactly when it is complete to `B`, or it is outside `B` and
  anticomplete to `B`. -/
  notMem_iff_right : ∀ v, v ∉ A ∪ B ↔ VertexComplete G v B ∨ v ∉ B ∧ VertexAnticomplete G v B
  /-- Some vertex is complete to `A` and to `B`. -/
  exists_complete_complete : ∃ v, VertexComplete G v A ∧ VertexComplete G v B
  /-- Some vertex is complete to `A` and anticomplete to `B`. -/
  exists_complete_anticomplete : ∃ v, VertexComplete G v A ∧ VertexAnticomplete G v B
  /-- Some vertex is anticomplete to `A` and complete to `B`. -/
  exists_anticomplete_complete : ∃ v, VertexAnticomplete G v A ∧ VertexComplete G v B
  /-- Some vertex is anticomplete to `A` and to `B`. -/
  exists_anticomplete_anticomplete : ∃ v, VertexAnticomplete G v A ∧ VertexAnticomplete G v B

/-- The graph `G` admits a proper homogeneous pair. -/
@[expose] def AdmitsProperHomogeneousPair (G : SimpleGraph V) : Prop :=
  ∃ A B : Set V, IsProperHomogeneousPair G A B

/-- Exchanging the two sets of a proper homogeneous pair gives a proper homogeneous pair. -/
theorem IsProperHomogeneousPair.symm {G : SimpleGraph V} {A B : Set V}
    (h : IsProperHomogeneousPair G A B) : IsProperHomogeneousPair G B A where
  disjoint := h.disjoint.symm
  left_nonempty := h.right_nonempty
  right_nonempty := h.left_nonempty
  notMem_iff_left := Set.union_comm A B ▸ h.notMem_iff_right
  notMem_iff_right := Set.union_comm A B ▸ h.notMem_iff_left
  exists_complete_complete := h.exists_complete_complete.imp fun _ => And.symm
  exists_complete_anticomplete := h.exists_anticomplete_complete.imp fun _ => And.symm
  exists_anticomplete_complete := h.exists_complete_anticomplete.imp fun _ => And.symm
  exists_anticomplete_anticomplete := h.exists_anticomplete_anticomplete.imp fun _ => And.symm

/-- A proper homogeneous pair of `G` is also one of the complement. -/
theorem IsProperHomogeneousPair.compl {G : SimpleGraph V} {A B : Set V}
    (h : IsProperHomogeneousPair G A B) : IsProperHomogeneousPair Gᶜ A B := by
  have hc : ∀ (S : Set V) v, VertexComplete Gᶜ v S ↔ v ∉ S ∧ VertexAnticomplete G v S := by
    simp only [VertexComplete, VertexAnticomplete, SimpleGraph.compl_adj]
    grind
  have ha : ∀ (S : Set V) v, v ∉ S ∧ VertexAnticomplete Gᶜ v S ↔ VertexComplete G v S := by
    simp only [VertexComplete, VertexAnticomplete, SimpleGraph.compl_adj]
    grind [G.irrefl]
  have hdisj := Set.disjoint_left.mp h.disjoint
  have hA := h.notMem_iff_left
  have hB := h.notMem_iff_right
  exact ⟨h.disjoint, h.left_nonempty, h.right_nonempty, fun v => by rw [hA, hc, ha, or_comm],
    fun v => by rw [hB, hc, ha, or_comm], h.exists_anticomplete_anticomplete.imp (by grind),
    h.exists_anticomplete_complete.imp (by grind), h.exists_complete_anticomplete.imp (by grind),
    h.exists_complete_complete.imp (by grind)⟩

/-! ### Skew partitions -/

/-- The pair `(A, B)` is a skew partition: `A` and `B` partition the vertices, `A` is not connected,
and `B` is not anticonnected. Since the empty set is connected, both sets are nonempty. -/
structure IsSkewPartition (G : SimpleGraph V) (A B : Set V) : Prop where
  /-- The sets `A` and `B` partition the vertices. -/
  isCompl : IsCompl A B
  /-- The set `A` is not connected. -/
  not_connectedSet : ¬ ConnectedSet G A
  /-- The set `B` is not anticonnected. -/
  not_anticonnectedSet : ¬ AnticonnectedSet G B

/-- The graph `G` admits a skew partition. -/
@[expose] def AdmitsSkewPartition (G : SimpleGraph V) : Prop :=
  ∃ A B : Set V, IsSkewPartition G A B

/-- The pair `(A, B)` is a balanced skew partition: a skew partition such that no odd path joins two
nonadjacent vertices of `B` with interior in `A`, and no odd antipath joins two adjacent vertices of
`A` with interior in `B`. -/
structure IsBalancedSkewPartition (G : SimpleGraph V) (A B : Set V) : Prop
    extends IsSkewPartition G A B where
  /-- The pair `(A, B)` is balanced. -/
  isBalanced : IsBalanced G A B

/-- The graph `G` admits a balanced skew partition. -/
@[expose] def AdmitsBalancedSkewPartition (G : SimpleGraph V) : Prop :=
  ∃ A B : Set V, IsBalancedSkewPartition G A B

/-! ### Star cutsets -/

/-- The pair `(A, B)` is a star cutset: `A` and `B` partition the vertices, `A` is not connected,
and some vertex of `B` is adjacent to all other vertices of `B`. The set `B` may be a single
vertex. -/
structure IsStarCutset (G : SimpleGraph V) (A B : Set V) : Prop where
  /-- The sets `A` and `B` partition the vertices. -/
  isCompl : IsCompl A B
  /-- The set `A` is not connected. -/
  not_connectedSet : ¬ ConnectedSet G A
  /-- Some vertex of `B` is adjacent to all other vertices of `B`. -/
  exists_adj_of_ne : ∃ v ∈ B, ∀ u ∈ B, u ≠ v → G.Adj v u

/-- The graph `G` admits a star cutset. -/
@[expose] def AdmitsStarCutset (G : SimpleGraph V) : Prop :=
  ∃ A B : Set V, IsStarCutset G A B

/-- A star cutset `(A, B)` in which `B` has at least two vertices is a skew partition. Chudnovsky,
Robertson, Seymour and Thomas only use the term for star cutsets of this kind. -/
theorem IsStarCutset.isSkewPartition {G : SimpleGraph V} {A B : Set V}
    (h : IsStarCutset G A B) (hB : B.Nontrivial) : IsSkewPartition G A B := by
  obtain ⟨v, hv, hstar⟩ := h.exists_adj_of_ne
  obtain ⟨u, hu, huv⟩ := hB.exists_ne v
  exact ⟨h.isCompl, h.not_connectedSet, not_connectedSet_of_isolated hv hu huv.symm fun z hz hvz =>
    hvz.2 (hstar z hz hvz.ne')⟩

/-! ### Examples -/

section Examples

/-- If every vertex of `X` other than `c` is adjacent to `c ∈ X`, then `X` is connected. -/
private theorem connectedSet_of_star {H : SimpleGraph V} {X : Set V} {c : V}
    (hc : c ∈ X) (h : ∀ x ∈ X, x ≠ c → H.Adj x c) : ConnectedSet H X := by
  refine connectedSet_of_reachableIn (b := c) fun x hx => ?_
  rcases eq_or_ne x c with rfl | hxc
  exacts [.refl hx, .of_adj hx hc (h x hx hxc)]

/-- The graph used in the 2-join witness below. The side `X₁ = {0, 1, 2}` has the edges `02` and
`12`, the side `X₂ = {3, 4, 5}` has the edges `35` and `45`, and the edges between the sides join
`{0, 1}` to `{3, 4}` and `2` to `5`. -/
private def twoJoinWitness : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈
    [(0, 2), (1, 2), (3, 5), (4, 5), (0, 3), (0, 4), (1, 3), (1, 4), (2, 5)]

private instance : DecidableRel twoJoinWitness.Adj := fun x y => by
  unfold twoJoinWitness; infer_instance

/-- The sides `{0, 1, 2}` and `{3, 4, 5}` form a proper 2-join with `A₁ = {0, 1}`, `B₁ = {2}`,
`A₂ = {3, 4}` and `B₂ = {5}`. Each side is connected, so it is its own only component. The path
conditions hold vacuously since `A₁` and `A₂` have two vertices each. -/
private theorem isProper2Join_twoJoinWitness :
    IsProper2Join twoJoinWitness {0, 1, 2} {0, 1} {2} {3, 4, 5} {3, 4} {5} where
  isCompl := ⟨Set.disjoint_left.2 (by decide), codisjoint_iff.2
    (Set.eq_univ_of_forall (by decide))⟩
  side₁ := .of_connectedSet (connectedSet_of_star (c := 2) (by simp) (by decide)) (by simp)
    (by simp) ⟨0, by simp⟩ ⟨2, rfl⟩ (by simp)
    fun a b hA => absurd hA (Set.nontrivial_pair (by decide)).ne_singleton
  side₂ := .of_connectedSet (connectedSet_of_star (c := 5) (by simp) (by decide)) (by simp)
    (by simp) ⟨3, by simp⟩ ⟨5, rfl⟩ (by simp)
    fun a b hA => absurd hA (Set.nontrivial_pair (by decide)).ne_singleton
  adj_iff := by decide

/-- In `twoJoinWitness`, the set `{0, 1, 2}` with its subsets `{0, 1}` and `{2}` is a side of a
proper 2-join. -/
example : IsProper2JoinSide twoJoinWitness {0, 1, 2} {0, 1} {2} :=
  isProper2Join_twoJoinWitness.side₁

/-- The graph `twoJoinWitness` admits a proper 2-join. -/
example : AdmitsProper2Join twoJoinWitness :=
  ⟨_, _, _, _, _, _, isProper2Join_twoJoinWitness⟩

/-- The graph used in the homogeneous pair witness below: `A = {0, 1}` and `B = {2, 3}` with the
edges `02` and `13`, and four more vertices `4, 5, 6, 7` that see both sets, only `A`, only `B`,
and neither. -/
private def homogeneousPairWitness : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈
    [(0, 2), (1, 3), (4, 0), (4, 1), (4, 2), (4, 3), (5, 0), (5, 1), (6, 2), (6, 3)]

private instance : DecidableRel homogeneousPairWitness.Adj := fun x y => by
  unfold homogeneousPairWitness; infer_instance

/-- The sets `{0, 1}` and `{2, 3}` form a proper homogeneous pair. -/
private theorem isProperHomogeneousPair_homogeneousPairWitness :
    IsProperHomogeneousPair homogeneousPairWitness {0, 1} {2, 3} := by
  refine ⟨by simp, ⟨0, by simp⟩, ⟨2, by simp⟩, ?_, ?_, ⟨4, ?_⟩, ⟨5, ?_⟩, ⟨6, ?_⟩, ⟨7, ?_⟩⟩ <;>
  simp only [VertexComplete, VertexAnticomplete] <;> decide

/-- The graph `homogeneousPairWitness` admits a proper homogeneous pair. -/
example : AdmitsProperHomogeneousPair homogeneousPairWitness :=
  ⟨_, _, isProperHomogeneousPair_homogeneousPairWitness⟩

/-- The graph `K₄` minus the edge `02`. -/
private def skewWitness : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ [(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)]

private instance : DecidableRel skewWitness.Adj := fun x y => by
  unfold skewWitness; infer_instance

/-- In `K₄` minus the edge `02`, the pair `({0, 2}, {1, 3})` is a skew partition: `0` and `2` are
not adjacent, and `1` and `3` are. -/
private theorem isSkewPartition_skewWitness : IsSkewPartition skewWitness {0, 2} {1, 3} := by
  refine ⟨⟨Set.disjoint_left.2 (by decide), codisjoint_iff.2 (Set.eq_univ_of_forall (by decide))⟩,
    not_connectedSet_pair (by decide) (by decide), not_connectedSet_pair (by decide) (by decide)⟩

/-- The skew partition of `K₄` minus an edge is balanced. The two vertices of `{1, 3}` are
adjacent, so an odd path between nonadjacent vertices of `{1, 3}` would start and end at the same
vertex. The same holds for antipaths and `{0, 2}`. -/
private theorem isBalancedSkewPartition_skewWitness :
    IsBalancedSkewPartition skewWitness {0, 2} {1, 3} := by
  refine ⟨isSkewPartition_skewWitness, fun u v p hu hv huv hp _ => ?_,
    fun u v p hu hv huv hp _ => ?_⟩ <;>
  · obtain rfl : u = v := by
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | rfl | exact absurd huv (by decide)
    exact hp.not_odd_pathLength_of_ends_eq

/-- The graph `K₄` minus an edge admits a balanced skew partition. -/
example : AdmitsBalancedSkewPartition skewWitness := ⟨_, _, isBalancedSkewPartition_skewWitness⟩

/-- In `K₄` minus the edge `02`, the skew partition `({0, 2}, {1, 3})` is a star cutset with centre
`1`. -/
example : IsStarCutset skewWitness {0, 2} {1, 3} := by
  refine ⟨isSkewPartition_skewWitness.isCompl, isSkewPartition_skewWitness.not_connectedSet, 1,
    by simp, fun u hu hu1 => ?_⟩
  rcases hu with rfl | rfl
  · exact absurd rfl hu1
  · decide

/-- The path with vertices `0, 1, 2` in order. -/
private def cutVertexWitness : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ [(0, 1), (1, 2)]

private instance : DecidableRel cutVertexWitness.Adj := fun x y => by
  unfold cutVertexWitness; infer_instance

/-- The middle vertex of a path with three vertices is a star cutset on its own. -/
private theorem isStarCutset_cutVertexWitness : IsStarCutset cutVertexWitness {0, 2} {1} :=
  ⟨⟨by simp, codisjoint_iff.2 (Set.eq_univ_of_forall (by decide))⟩,
    not_connectedSet_pair (by decide) (by decide), 1, rfl, fun _ hu hu1 => absurd hu hu1⟩

/-- The path with three vertices admits a star cutset. -/
example : AdmitsStarCutset cutVertexWitness := ⟨_, _, isStarCutset_cutVertexWitness⟩

end Examples

end PaperLib.PerfectGraph
