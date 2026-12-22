module

public import PaperLib.Combinatorics.TrianglePacking.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.ExtremalGraphTheory.TuranStability
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-!
# Bipartite Edit Distance, Max-Cut, Erdős–Simonovits Stability, and Triangle Removal

This module develops finite-graph cut combinatorics, bipartite edit distance, Erdős–Simonovits
stability for triangle-free graphs, and Ruzsa–Szemerédi triangle-removal decompositions on
canonical `Mathlib` `SimpleGraph` carriers:

1. **Relative neighborhoods, inner degrees, and isolated vertices**: `neighborFinsetIn`,
   `degreeIn`, `induceMaxDegree`, `isolatedVertsIn`, and induced handshaking.
2. **Bipartitions, cuts, max-cut, and bipartite edit distance**: `IsBipartition`, `cutEdgeCount`,
   `maxCutSize`, `IsMaxCut` (including the max-cut degree property), `bipartiteDist`, and
   `IsCloseToBipartite`, with `isCloseToBipartite_iff_bipartiteDist_le`.
3. **Erdős–Simonovits stability**: quantitative and asymptotic triangle-free stability
   (`bipartiteDist_le_of_cliqueFree_three_nat`, `bipartiteDist_le_of_cliqueFree_three`,
   `erdos_simonovits_stability`) from Mantel edge-deletion stability.
4. **Ruzsa–Szemerédi triangle-removal decomposition**: `IsTriangleRemovalDecomposition` and
   `ruzsa_szemeredi_triangle_removal_decomposition`.
5. **Non-vacuity and non-tautology witnesses** on `Fin 4` and `cycleGraph 5`.

## Main declarations

- `SimpleGraph.neighborFinsetIn`, `SimpleGraph.degreeIn`, `SimpleGraph.induceMaxDegree`,
  `SimpleGraph.isolatedVertsIn`, `SimpleGraph.sum_degreeIn_eq_two_mul_card_edgeFinset_induce`.
- `SimpleGraph.IsBipartition`, `SimpleGraph.cutEdgeCount`, `SimpleGraph.maxCutSize`,
  `SimpleGraph.IsMaxCut`, `SimpleGraph.exists_isMaxCut`,
  `SimpleGraph.IsMaxCut.degreeIn_le_degreeIn_other`.
- `SimpleGraph.bipartiteDist`, `SimpleGraph.IsCloseToBipartite`,
  `SimpleGraph.isCloseToBipartite_iff_bipartiteDist_le`,
  `SimpleGraph.bipartiteDist_eq_zero_iff_isBipartite`.
- `SimpleGraph.bipartiteDist_le_of_cliqueFree_three_nat`,
  `SimpleGraph.bipartiteDist_le_of_cliqueFree_three`, `SimpleGraph.erdos_simonovits_stability`.
- `SimpleGraph.IsTriangleRemovalDecomposition`,
  `SimpleGraph.ruzsa_szemeredi_triangle_removal_decomposition`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

private lemma card_edgeFinset_congr_fintype {V : Type*} (G : SimpleGraph V)
    (h1 h2 : Fintype G.edgeSet) :
    (@edgeFinset V G h1).card = (@edgeFinset V G h2).card := by
  rw [Subsingleton.elim h1 h2]

/-! ### 1. Relative Neighborhoods, Inner Degrees, and Isolated Vertices -/

section RelativeNeighborhood

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The finset of neighbors of `v` in `G` belonging to a finite vertex subset `X`. -/
def neighborFinsetIn (X : Finset V) (v : V) : Finset V :=
  X.filter (G.Adj v)

theorem neighborFinsetIn_def (X : Finset V) (v : V) :
    G.neighborFinsetIn X v = X.filter (G.Adj v) := rfl

variable {G} in
@[simp, grind =]
theorem mem_neighborFinsetIn {X : Finset V} {v w : V} :
    w ∈ G.neighborFinsetIn X v ↔ w ∈ X ∧ G.Adj v w :=
  Finset.mem_filter

/-- The relative neighborhood `G.neighborFinsetIn X v` is a subset of `X`. -/
theorem neighborFinsetIn_subset (X : Finset V) (v : V) : G.neighborFinsetIn X v ⊆ X :=
  Finset.filter_subset _ _

@[simp, grind =]
theorem neighborFinsetIn_empty (v : V) : G.neighborFinsetIn ∅ v = ∅ :=
  Finset.filter_empty _

/-- On a finite vertex type with decidable equality, `G.neighborFinsetIn X v` equals
`G.neighborFinset v ∩ X`. -/
theorem neighborFinsetIn_eq_inter [Fintype V] [DecidableEq V] (X : Finset V) (v : V) :
    G.neighborFinsetIn X v = G.neighborFinset v ∩ X := by
  ext w; simp only [mem_neighborFinsetIn, Finset.mem_inter, mem_neighborFinset, and_comm]

/-- The number of neighbors of `v` in `G` that belong to `X`. -/
def degreeIn (X : Finset V) (v : V) : ℕ :=
  (G.neighborFinsetIn X v).card

theorem degreeIn_def (X : Finset V) (v : V) :
    G.degreeIn X v = (G.neighborFinsetIn X v).card := rfl

@[simp, grind =]
theorem degreeIn_empty (v : V) : G.degreeIn ∅ v = 0 := by
  rw [degreeIn_def, neighborFinsetIn_empty, Finset.card_empty]

/-- The inner degree of `v` in `X` is at most `#X`. -/
theorem degreeIn_le_card (X : Finset V) (v : V) : G.degreeIn X v ≤ X.card :=
  Finset.card_le_card (G.neighborFinsetIn_subset X v)

@[simp, grind =]
theorem degreeIn_univ [Fintype V] (v : V) : G.degreeIn Finset.univ v = G.degree v := by
  rw [degreeIn_def, ← G.card_neighborFinset_eq_degree]
  congr 1; ext w; simp only [mem_neighborFinsetIn, Finset.mem_univ, true_and, mem_neighborFinset]

/-- Inner degrees are monotone in the target vertex subset. -/
theorem degreeIn_mono_set {X Y : Finset V} (h : X ⊆ Y) (v : V) :
    G.degreeIn X v ≤ G.degreeIn Y v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- Erasing `v` from `X` does not change `G.degreeIn X v`, since simple graphs are loopless. -/
theorem degreeIn_erase_self [DecidableEq V] (X : Finset V) (v : V) :
    G.degreeIn (X.erase v) v = G.degreeIn X v := by
  rw [degreeIn_def, degreeIn_def]
  congr 1; ext w
  simp only [mem_neighborFinsetIn, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hwX⟩, hadj⟩ ↦ ⟨hwX, hadj⟩, fun ⟨hwX, hadj⟩ ↦ ⟨⟨hadj.ne', hwX⟩, hadj⟩⟩

/-- For disjoint finite vertex sets `X` and `Y`, inner degrees add over `X ∪ Y`. -/
theorem degreeIn_union [DecidableEq V] {X Y : Finset V} (h : Disjoint X Y) (v : V) :
    G.degreeIn (X ∪ Y) v = G.degreeIn X v + G.degreeIn Y v := by
  rw [degreeIn_def, degreeIn_def, degreeIn_def, neighborFinsetIn_def, neighborFinsetIn_def,
    neighborFinsetIn_def, Finset.filter_union, Finset.card_union_of_disjoint]
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- For `v ∈ X`, `G.degreeIn X v` equals the degree of `⟨v, hv⟩` in `G.induce (X : Set V)`. -/
theorem degreeIn_eq_degree_induce {X : Finset V} {v : V} (hv : v ∈ X) :
    G.degreeIn X v = (G.induce (X : Set V)).degree ⟨v, hv⟩ := by
  rw [degreeIn_def, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w hw ↦ ⟨w, (mem_neighborFinsetIn.mp hw).1⟩) ?_ ?_ ?_
  · intro w hw
    exact ((G.induce (X : Set V)).mem_neighborFinset ..).mpr (mem_neighborFinsetIn.mp hw).2
  · intro _ _ _ _ h; exact congrArg Subtype.val h
  · intro w hw
    have hadj := ((G.induce (X : Set V)).mem_neighborFinset ..).mp hw
    exact ⟨w.val, mem_neighborFinsetIn.mpr ⟨w.property, hadj⟩, rfl⟩

/-- Handshaking lemma for induced subgraphs: the sum of `G.degreeIn X v` over `v ∈ X` equals
twice the number of edges of `G.induce (X : Set V)`. -/
theorem sum_degreeIn_eq_two_mul_card_edgeFinset_induce (X : Finset V) :
    ∑ v ∈ X, G.degreeIn X v = 2 * (G.induce (X : Set V)).edgeFinset.card := by
  rw [← (G.induce (X : Set V)).sum_degrees_eq_twice_card_edges,
    ← Finset.sum_attach X (fun v ↦ G.degreeIn X v)]
  refine Finset.sum_bij (fun v _ ↦ (⟨v.val, v.property⟩ : (X : Set V)))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (congrArg Subtype.val h))
    (fun v _ ↦ ⟨⟨v.val, v.property⟩, Finset.mem_attach _ _, rfl⟩)
    (fun v _ ↦ G.degreeIn_eq_degree_induce v.property)

/-- The maximum degree of the subgraph of `G` induced on a finite vertex subset `X`. -/
def induceMaxDegree (X : Finset V) : ℕ :=
  X.sup (G.degreeIn X)

theorem induceMaxDegree_def (X : Finset V) :
    G.induceMaxDegree X = X.sup (G.degreeIn X) := rfl

@[simp, grind =]
theorem induceMaxDegree_empty : G.induceMaxDegree ∅ = 0 :=
  Finset.sup_empty

variable {G} in
/-- Every vertex `v ∈ X` has inner degree at most `G.induceMaxDegree X`. -/
theorem degreeIn_le_induceMaxDegree {X : Finset V} {v : V} (hv : v ∈ X) :
    G.degreeIn X v ≤ G.induceMaxDegree X :=
  Finset.le_sup (f := G.degreeIn X) hv

variable {G} in
/-- `G.induceMaxDegree X ≤ d` iff every vertex `v ∈ X` has inner degree at most `d`. -/
theorem induceMaxDegree_le_iff {X : Finset V} {d : ℕ} :
    G.induceMaxDegree X ≤ d ↔ ∀ v ∈ X, G.degreeIn X v ≤ d :=
  Finset.sup_le_iff

/-- The finset of vertices of `X` that are isolated in the subgraph induced by `X`. -/
def isolatedVertsIn (X : Finset V) : Finset V :=
  X.filter fun v ↦ G.degreeIn X v = 0

theorem isolatedVertsIn_def (X : Finset V) :
    G.isolatedVertsIn X = X.filter fun v ↦ G.degreeIn X v = 0 := rfl

variable {G} in
@[simp, grind =]
theorem mem_isolatedVertsIn {X : Finset V} {v : V} :
    v ∈ G.isolatedVertsIn X ↔ v ∈ X ∧ G.degreeIn X v = 0 :=
  Finset.mem_filter

/-- Isolated vertices in `X` form a subset of `X`. -/
theorem isolatedVertsIn_subset (X : Finset V) : G.isolatedVertsIn X ⊆ X :=
  Finset.filter_subset _ _

@[simp, grind =]
theorem isolatedVertsIn_empty : G.isolatedVertsIn ∅ = ∅ :=
  Finset.filter_empty _

end RelativeNeighborhood

/-! ### 2. Bipartitions, Cuts, Max-Cut, and Bipartite Edit Distance -/

section Bipartition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two finite vertex subsets `X` and `Y` form a *bipartition* of `V` if they are disjoint and
their union is all of `V`. -/
def IsBipartition (X Y : Finset V) : Prop :=
  Disjoint X Y ∧ X ∪ Y = Finset.univ

/-- Decidability instance for `SimpleGraph.IsBipartition`. -/
instance instDecidableIsBipartition (X Y : Finset V) : Decidable (IsBipartition X Y) :=
  inferInstanceAs (Decidable (Disjoint X Y ∧ X ∪ Y = Finset.univ))

theorem isBipartition_def (X Y : Finset V) :
    IsBipartition X Y ↔ Disjoint X Y ∧ X ∪ Y = Finset.univ := Iff.rfl

@[simp, grind =]
theorem isBipartition_iff {X Y : Finset V} :
    IsBipartition X Y ↔ Disjoint X Y ∧ X ∪ Y = Finset.univ := Iff.rfl

/-- Symmetry of a vertex bipartition. -/
theorem IsBipartition.symm {X Y : Finset V} (h : IsBipartition X Y) : IsBipartition Y X :=
  ⟨h.1.symm, by rw [Finset.union_comm, h.2]⟩

/-- The part cardinalities of a bipartition sum to `Fintype.card V`. -/
theorem IsBipartition.card_add_card {X Y : Finset V} (h : IsBipartition X Y) :
    X.card + Y.card = Fintype.card V := by
  rw [← Finset.card_union_of_disjoint h.1, h.2, Finset.card_univ]

/-- In a bipartition `(X, Y)`, the complement `Xᶜ` equals `Y`. -/
theorem IsBipartition.compl_eq {X Y : Finset V} (h : IsBipartition X Y) : Xᶜ = Y := by
  ext v
  rw [Finset.mem_compl]
  exact ⟨fun hv ↦ (Finset.mem_union.mp (h.2 ▸ Finset.mem_univ v)).resolve_left hv,
    fun hv ↦ Finset.disjoint_right.mp h.1 hv⟩

/-- Every finite vertex subset `X` and its complement `Xᶜ` form a bipartition. -/
theorem isBipartition_compl (X : Finset V) : IsBipartition X Xᶜ :=
  ⟨disjoint_compl_right, Finset.union_compl X⟩

/-- Every vertex belongs to one of the two parts of a bipartition. -/
theorem IsBipartition.mem_or_mem {X Y : Finset V} (h : IsBipartition X Y) (v : V) :
    v ∈ X ∨ v ∈ Y :=
  Finset.mem_union.mp (h.2 ▸ Finset.mem_univ v)

/-- In a bipartition `(X, Y)`, the degree of every vertex splits as `degreeIn X + degreeIn Y`. -/
theorem IsBipartition.degreeIn_add_degreeIn {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} (h : IsBipartition X Y) (v : V) :
    G.degreeIn X v + G.degreeIn Y v = G.degree v := by
  rw [← G.degreeIn_union h.1, h.2, G.degreeIn_univ]

end Bipartition

section Cut

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of edges of `G` with one endpoint in `X` and the other in `Y`, defined as the
cardinality of `G.interedges X Y`. -/
def cutEdgeCount (X Y : Finset V) : ℕ :=
  (G.interedges X Y).card

theorem cutEdgeCount_def (X Y : Finset V) :
    G.cutEdgeCount X Y = (G.interedges X Y).card := rfl

/-- Symmetry of `SimpleGraph.cutEdgeCount` in its two vertex sets. -/
theorem cutEdgeCount_comm (X Y : Finset V) : G.cutEdgeCount X Y = G.cutEdgeCount Y X := by
  have := G.symm
  exact Rel.card_interedges_comm (r := G.Adj) X Y

/-- `G.cutEdgeCount X Y` equals the sum of `G.degreeIn Y v` over `v ∈ X`. -/
theorem cutEdgeCount_eq_sum_degreeIn_left (X Y : Finset V) :
    G.cutEdgeCount X Y = ∑ v ∈ X, G.degreeIn Y v := by
  rw [cutEdgeCount_def, interedges_def, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [degreeIn_def, neighborFinsetIn_def, Finset.card_filter]

/-- `G.cutEdgeCount X Y` equals the sum of `G.degreeIn X v` over `v ∈ Y`. -/
theorem cutEdgeCount_eq_sum_degreeIn_right (X Y : Finset V) :
    G.cutEdgeCount X Y = ∑ v ∈ Y, G.degreeIn X v := by
  rw [cutEdgeCount_comm, cutEdgeCount_eq_sum_degreeIn_left]

/-- Additivity of `SimpleGraph.cutEdgeCount` over disjoint unions in the left argument. -/
theorem cutEdgeCount_union_left [DecidableEq V] {X₁ X₂ : Finset V} (h : Disjoint X₁ X₂)
    (Y : Finset V) : G.cutEdgeCount (X₁ ∪ X₂) Y = G.cutEdgeCount X₁ Y + G.cutEdgeCount X₂ Y := by
  rw [cutEdgeCount_eq_sum_degreeIn_left, Finset.sum_union h,
    ← cutEdgeCount_eq_sum_degreeIn_left, ← cutEdgeCount_eq_sum_degreeIn_left]

/-- Additivity of `SimpleGraph.cutEdgeCount` over disjoint unions in the right argument. -/
theorem cutEdgeCount_union_right [DecidableEq V] (X : Finset V) {Y₁ Y₂ : Finset V}
    (h : Disjoint Y₁ Y₂) :
    G.cutEdgeCount X (Y₁ ∪ Y₂) = G.cutEdgeCount X Y₁ + G.cutEdgeCount X Y₂ := by
  rw [cutEdgeCount_comm, cutEdgeCount_union_left G h, cutEdgeCount_comm, cutEdgeCount_comm G Y₂ X]

/-- For a bipartition `(X, Y)` of `V`, the edges of `G` partition into cut edges between `X` and
`Y`, edges inside `X`, and edges inside `Y`. -/
theorem cutEdgeCount_add_induce_eq_card_edgeFinset [Fintype V] [DecidableEq V]
    {X Y : Finset V} (h : IsBipartition X Y) :
    G.cutEdgeCount X Y + (G.induce (X : Set V)).edgeFinset.card +
        (G.induce (Y : Set V)).edgeFinset.card = G.edgeFinset.card := by
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hsplit : ∑ v : V, G.degree v =
      (∑ v ∈ X, G.degreeIn X v) + (∑ v ∈ X, G.degreeIn Y v) +
        (∑ v ∈ Y, G.degreeIn X v) + (∑ v ∈ Y, G.degreeIn Y v) := by
    rw [← h.2, Finset.sum_union h.1]
    have hpart : ∀ S : Finset V, ∑ v ∈ S, G.degree v =
        (∑ v ∈ S, G.degreeIn X v) + ∑ v ∈ S, G.degreeIn Y v := fun S ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ (h.degreeIn_add_degreeIn v).symm
    rw [hpart X, hpart Y]; omega
  rw [G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce X,
    G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce Y,
    ← G.cutEdgeCount_eq_sum_degreeIn_left X Y,
    ← G.cutEdgeCount_eq_sum_degreeIn_right X Y, hsum] at hsplit
  omega

/-- For any disjoint finite sets `X` and `Y`, the number of cut edges between `X` and `Y` is at
most `#G.edgeFinset`. -/
theorem cutEdgeCount_le_card_edgeFinset [Fintype V] {X Y : Finset V} (h : Disjoint X Y) :
    G.cutEdgeCount X Y ≤ G.edgeFinset.card := by
  classical
  have hsub : Y ⊆ Xᶜ := Finset.subset_compl_iff_disjoint_left.mpr h
  have hle : G.cutEdgeCount X Y ≤ G.cutEdgeCount X Xᶜ := by
    rw [cutEdgeCount_eq_sum_degreeIn_left, cutEdgeCount_eq_sum_degreeIn_left]
    exact Finset.sum_le_sum fun v _ ↦ G.degreeIn_mono_set hsub v
  have htot := G.cutEdgeCount_add_induce_eq_card_edgeFinset (isBipartition_compl X)
  omega

/-- For disjoint vertex sets `X` and `Y`, `G.cutEdgeCount X Y` equals the number of edges in
`G.between (X : Set V) (Y : Set V)`. -/
theorem cutEdgeCount_eq_card_edgeFinset_between [Fintype V] [DecidableEq V]
    {X Y : Finset V} (h : Disjoint X Y) :
    G.cutEdgeCount X Y = (G.between (X : Set V) (Y : Set V)).edgeFinset.card := by
  have hbip : (G.between (X : Set V) (Y : Set V)).IsBipartiteWith X Y :=
    between_isBipartiteWith (Finset.disjoint_coe.mpr h)
  rw [← isBipartiteWith_sum_degrees_eq_card_edges hbip, cutEdgeCount_eq_sum_degreeIn_left]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [degreeIn_def, ← card_neighborFinset_eq_degree]
  congr 1; ext w
  rw [mem_neighborFinsetIn, mem_neighborFinset, between_adj]
  have hvY : v ∉ Y := Finset.disjoint_left.mp h hv
  simp only [Finset.mem_coe, hv, hvY, true_and, false_and, or_false, and_comm]

end Cut

section MaxCut

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The maximum number of edges crossing any bipartition of a finite graph `G`. -/
def maxCutSize : ℕ :=
  (Finset.univ : Finset (Finset V)).sup fun X ↦ G.cutEdgeCount X Xᶜ

theorem maxCutSize_def :
    G.maxCutSize = (Finset.univ : Finset (Finset V)).sup fun X ↦ G.cutEdgeCount X Xᶜ := rfl

/-- The cut size of any `(X, Xᶜ)` is at most `G.maxCutSize`. -/
theorem cutEdgeCount_compl_le_maxCutSize (X : Finset V) : G.cutEdgeCount X Xᶜ ≤ G.maxCutSize :=
  Finset.le_sup (f := fun S : Finset V ↦ G.cutEdgeCount S Sᶜ) (Finset.mem_univ X)

/-- The cut size of any bipartition `(X, Y)` is at most `G.maxCutSize`. -/
theorem cutEdgeCount_le_maxCutSize {X Y : Finset V} (h : IsBipartition X Y) :
    G.cutEdgeCount X Y ≤ G.maxCutSize :=
  h.compl_eq ▸ G.cutEdgeCount_compl_le_maxCutSize X

/-- The max-cut size of `G` is at most the total number of edges of `G`. -/
theorem maxCutSize_le_card_edgeFinset : G.maxCutSize ≤ G.edgeFinset.card :=
  Finset.sup_le fun _ _ ↦ G.cutEdgeCount_le_card_edgeFinset disjoint_compl_right

/-- A bipartition `(X, Y)` of `V` is a *maximum cut* of `G` if no bipartition has strictly more
crossing edges. -/
def IsMaxCut (X Y : Finset V) : Prop :=
  IsBipartition X Y ∧ ∀ A B : Finset V, IsBipartition A B → G.cutEdgeCount A B ≤ G.cutEdgeCount X Y

theorem isMaxCut_def (X Y : Finset V) :
    G.IsMaxCut X Y ↔
      IsBipartition X Y ∧
        ∀ A B : Finset V, IsBipartition A B → G.cutEdgeCount A B ≤ G.cutEdgeCount X Y :=
  Iff.rfl

variable {G} in
@[simp, grind =]
theorem isMaxCut_iff {X Y : Finset V} :
    G.IsMaxCut X Y ↔
      IsBipartition X Y ∧
        ∀ A B : Finset V, IsBipartition A B → G.cutEdgeCount A B ≤ G.cutEdgeCount X Y :=
  Iff.rfl

/-- A bipartition `(X, Y)` is a max-cut iff its cut size equals `G.maxCutSize`. -/
theorem isMaxCut_iff_cutEdgeCount_eq_maxCutSize {X Y : Finset V} :
    G.IsMaxCut X Y ↔ IsBipartition X Y ∧ G.cutEdgeCount X Y = G.maxCutSize :=
  ⟨fun h ↦ ⟨h.1, le_antisymm (G.cutEdgeCount_le_maxCutSize h.1)
      (Finset.sup_le fun A _ ↦ h.2 A Aᶜ (isBipartition_compl A))⟩,
   fun ⟨hXY, heq⟩ ↦ ⟨hXY, fun _ _ hAB ↦ heq ▸ G.cutEdgeCount_le_maxCutSize hAB⟩⟩

variable {G} in
/-- Symmetry of `SimpleGraph.IsMaxCut` in its two parts. -/
theorem IsMaxCut.symm {X Y : Finset V} (h : G.IsMaxCut X Y) : G.IsMaxCut Y X :=
  ⟨h.1.symm, fun A B hAB ↦ (h.2 A B hAB).trans_eq (G.cutEdgeCount_comm X Y)⟩

/-- Every finite graph admits a maximum cut. -/
theorem exists_isMaxCut : ∃ X Y : Finset V, G.IsMaxCut X Y := by
  obtain ⟨X, _, hsup⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Finset V))
    Finset.univ_nonempty (fun S ↦ G.cutEdgeCount S Sᶜ)
  exact ⟨X, Xᶜ, (G.isMaxCut_iff_cutEdgeCount_eq_maxCutSize).mpr ⟨isBipartition_compl X, hsup.symm⟩⟩

variable {G} in
/-- **Max-cut degree property (left part).** In any maximum cut `(X, Y)` of `G`, every vertex
`v ∈ X` has at most as many neighbors inside `X` as in `Y`. -/
theorem IsMaxCut.degreeIn_le_degreeIn_other {X Y : Finset V} (h : G.IsMaxCut X Y) {v : V}
    (hv : v ∈ X) : G.degreeIn X v ≤ G.degreeIn Y v := by
  let X' : Finset V := X.erase v
  let Y' : Finset V := insert v Y
  have hvY : v ∉ Y := Finset.disjoint_left.mp h.1.1 hv
  have hbip' : IsBipartition X' Y' := by
    refine ⟨Finset.disjoint_left.mpr fun w hwX' hwY' ↦ ?_, ?_⟩
    · rw [Finset.mem_erase] at hwX'; rw [Finset.mem_insert] at hwY'
      exact hwY'.elim (fun h' ↦ hwX'.1 h') (Finset.disjoint_left.mp h.1.1 hwX'.2)
    · ext w
      simp only [X', Y', Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_univ,
        iff_true]
      by_cases hwv : w = v
      · exact Or.inr (Or.inl hwv)
      · exact (h.1.mem_or_mem w).elim (fun hx ↦ Or.inl ⟨hwv, hx⟩) (fun hy ↦ Or.inr (Or.inr hy))
  have hcut_orig : G.cutEdgeCount X Y = G.degreeIn Y v + G.cutEdgeCount X' Y := by
    rw [cutEdgeCount_eq_sum_degreeIn_left, cutEdgeCount_eq_sum_degreeIn_left,
      ← Finset.add_sum_erase X (G.degreeIn Y) hv]
  have hcut_new : G.cutEdgeCount X' Y' = G.cutEdgeCount X' Y + G.degreeIn X v := by
    have hY'eq : Y' = Y ∪ {v} := by
      ext w; simp only [Y', Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, or_comm]
    rw [hY'eq, G.cutEdgeCount_union_right X' (Finset.disjoint_singleton_right.mpr hvY),
      cutEdgeCount_eq_sum_degreeIn_right G X' {v}, Finset.sum_singleton, G.degreeIn_erase_self X v]
  have hmax := h.2 X' Y' hbip'
  omega

variable {G} in
/-- **Max-cut degree property (right part).** In any maximum cut `(X, Y)` of `G`, every vertex
`v ∈ Y` has at most as many neighbors inside `Y` as in `X`. -/
theorem IsMaxCut.degreeIn_le_degreeIn_other_right {X Y : Finset V} (h : G.IsMaxCut X Y) {v : V}
    (hv : v ∈ Y) : G.degreeIn Y v ≤ G.degreeIn X v :=
  h.symm.degreeIn_le_degreeIn_other hv

end MaxCut

section BipartiteDistance

variable {V : Type*}

private lemma card_edgeFinset_induce_le_add_of_le_sup {G A B : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel A.Adj] [DecidableRel B.Adj]
    (h : G ≤ A ⊔ B) (S : Finset V) :
    (G.induce (S : Set V)).edgeFinset.card ≤
      (A.induce (S : Set V)).edgeFinset.card + (B.induce (S : Set V)).edgeFinset.card := by
  classical
  have hsub : (G.induce (S : Set V)).edgeFinset ⊆
      (A.induce (S : Set V)).edgeFinset ∪ (B.induce (S : Set V)).edgeFinset := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset] at he
    rw [Finset.mem_union, mem_edgeFinset, mem_edgeFinset]
    exact h he
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

section FiniteDist

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The *bipartite edit distance* of a finite graph `G`: the minimum number of edges that must be
deleted to make `G` bipartite, computed as `#G.edgeFinset - G.maxCutSize`. -/
def bipartiteDist : ℕ :=
  G.edgeFinset.card - G.maxCutSize

theorem bipartiteDist_def : G.bipartiteDist = G.edgeFinset.card - G.maxCutSize := rfl

/-- `G.bipartiteDist + G.maxCutSize = #G.edgeFinset`. -/
theorem bipartiteDist_add_maxCutSize : G.bipartiteDist + G.maxCutSize = G.edgeFinset.card :=
  Nat.sub_add_cancel G.maxCutSize_le_card_edgeFinset

/-- For any bipartition `(X, Y)`, `G.bipartiteDist` is at most the number of edges inside `X` plus
the number of edges inside `Y`. -/
theorem bipartiteDist_le_card_edgeFinset_induce_add {X Y : Finset V} (h : IsBipartition X Y) :
    G.bipartiteDist ≤
      (G.induce (X : Set V)).edgeFinset.card + (G.induce (Y : Set V)).edgeFinset.card := by
  have htot := G.cutEdgeCount_add_induce_eq_card_edgeFinset h
  have hle := G.cutEdgeCount_le_maxCutSize h
  have hadd := G.bipartiteDist_add_maxCutSize
  omega

variable {G} in
/-- For any maximum cut `(X, Y)` of `G`, the sum of edge counts inside `X` and `Y` equals
`G.bipartiteDist`. -/
theorem IsMaxCut.card_edgeFinset_induce_add_eq_bipartiteDist {X Y : Finset V} (h : G.IsMaxCut X Y) :
    (G.induce (X : Set V)).edgeFinset.card + (G.induce (Y : Set V)).edgeFinset.card =
      G.bipartiteDist := by
  have htot := G.cutEdgeCount_add_induce_eq_card_edgeFinset h.1
  have heq := ((G.isMaxCut_iff_cutEdgeCount_eq_maxCutSize).mp h).2
  have hadd := G.bipartiteDist_add_maxCutSize
  omega

/-- A finite graph has bipartite edit distance `0` if and only if it is bipartite. -/
theorem bipartiteDist_eq_zero_iff_isBipartite : G.bipartiteDist = 0 ↔ G.IsBipartite := by
  constructor
  · intro h0
    obtain ⟨X, Y, hXY⟩ := G.exists_isMaxCut
    have hsum := hXY.card_edgeFinset_induce_add_eq_bipartiteDist
    rw [h0] at hsum
    have hX0 : (G.induce (X : Set V)).edgeFinset = ∅ := Finset.card_eq_zero.mp (by omega)
    have hY0 : (G.induce (Y : Set V)).edgeFinset = ∅ := Finset.card_eq_zero.mp (by omega)
    refine IsBipartiteWith.isBipartite (s := (X : Set V)) (t := (Y : Set V))
      ⟨Finset.disjoint_coe.mpr hXY.1.1, fun u v huv ↦ ?_⟩
    rcases hXY.1.mem_or_mem u with huX | huY <;> rcases hXY.1.mem_or_mem v with hvX | hvY
    · have hmem : s((⟨u, huX⟩ : (X : Set V)), (⟨v, hvX⟩ : (X : Set V))) ∈
          (G.induce (X : Set V)).edgeFinset := mem_edgeFinset.mpr huv
      exact (Finset.notMem_empty _ (hX0 ▸ hmem)).elim
    · exact Or.inl ⟨huX, hvY⟩
    · exact Or.inr ⟨huY, hvX⟩
    · have hmem : s((⟨u, huY⟩ : (Y : Set V)), (⟨v, hvY⟩ : (Y : Set V))) ∈
          (G.induce (Y : Set V)).edgeFinset := mem_edgeFinset.mpr huv
      exact (Finset.notMem_empty _ (hY0 ▸ hmem)).elim
  · intro hbip
    classical
    obtain ⟨s, t, hst⟩ := isBipartite_iff_exists_isBipartiteWith.mp hbip
    let X : Finset V := s.toFinset
    have hle := G.bipartiteDist_le_card_edgeFinset_induce_add (isBipartition_compl X)
    have hX0 : (G.induce (X : Set V)).edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset] at he
      exact Set.disjoint_left.mp hst.disjoint (Set.mem_toFinset.mp v.property)
        (hst.mem_of_mem_adj (Set.mem_toFinset.mp u.property) he)
    have hY0 : (G.induce ((Xᶜ : Finset V) : Set V)).edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset] at he
      have hu : u.val ∉ s := by simpa [X] using u.property
      have hv : v.val ∉ s := by simpa [X] using v.property
      exact (hst.mem_of_adj he).elim (fun h' ↦ hu h'.1) (fun h' ↦ hv h'.2)
    simp only [hX0, hY0, Finset.card_empty, add_zero] at hle
    omega

end FiniteDist

/-- Bipartite edit distance is monotone under the subgraph order. -/
theorem bipartiteDist_mono [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G ≤ H) : G.bipartiteDist ≤ H.bipartiteDist := by
  obtain ⟨X, Y, hXY⟩ := H.exists_isMaxCut
  have hleX : (G.induce (X : Set V)).edgeFinset.card ≤ (H.induce (X : Set V)).edgeFinset.card :=
    Finset.card_le_card (edgeFinset_mono fun _ _ hadj ↦ h hadj)
  have hleY : (G.induce (Y : Set V)).edgeFinset.card ≤ (H.induce (Y : Set V)).edgeFinset.card :=
    Finset.card_le_card (edgeFinset_mono fun _ _ hadj ↦ h hadj)
  have hG := G.bipartiteDist_le_card_edgeFinset_induce_add hXY.1
  have hH := hXY.card_edgeFinset_induce_add_eq_bipartiteDist
  omega

/-- Subadditivity of bipartite edit distance under graph union: if `G ≤ A ⊔ B`, then
`G.bipartiteDist ≤ A.bipartiteDist + #B.edgeFinset`. -/
theorem bipartiteDist_le_add_of_le_sup [Fintype V] [DecidableEq V] {G A B : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel A.Adj] [DecidableRel B.Adj] (h : G ≤ A ⊔ B) :
    G.bipartiteDist ≤ A.bipartiteDist + B.edgeFinset.card := by
  obtain ⟨X, Y, hXY⟩ := A.exists_isMaxCut
  have hG := G.bipartiteDist_le_card_edgeFinset_induce_add hXY.1
  have hX := card_edgeFinset_induce_le_add_of_le_sup h X
  have hY := card_edgeFinset_induce_le_add_of_le_sup h Y
  have hA := hXY.card_edgeFinset_induce_add_eq_bipartiteDist
  have hB := B.cutEdgeCount_add_induce_eq_card_edgeFinset hXY.1
  omega

/-- A simple graph `G` is `t`-*close to bipartite* if deleting at most `t` edges makes it
bipartite. -/
def IsCloseToBipartite (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ s : Finset (Sym2 V), s.card ≤ t ∧ (G.deleteEdges (s : Set (Sym2 V))).IsBipartite

theorem isCloseToBipartite_def (G : SimpleGraph V) (t : ℕ) :
    G.IsCloseToBipartite t ↔
      ∃ s : Finset (Sym2 V), s.card ≤ t ∧ (G.deleteEdges (s : Set (Sym2 V))).IsBipartite :=
  Iff.rfl

@[simp, grind =]
theorem isCloseToBipartite_iff {G : SimpleGraph V} {t : ℕ} :
    G.IsCloseToBipartite t ↔
      ∃ s : Finset (Sym2 V), s.card ≤ t ∧ (G.deleteEdges (s : Set (Sym2 V))).IsBipartite :=
  Iff.rfl

/-- `IsCloseToBipartite` is monotone in the edit-budget `t`. -/
theorem IsCloseToBipartite.mono_right {G : SimpleGraph V} {t₁ t₂ : ℕ}
    (h : G.IsCloseToBipartite t₁) (hle : t₁ ≤ t₂) : G.IsCloseToBipartite t₂ := by
  obtain ⟨s, hs, hbip⟩ := h
  exact ⟨s, hs.trans hle, hbip⟩

/-- `IsCloseToBipartite` is antitone in the graph (monotone under passing to a subgraph). -/
theorem IsCloseToBipartite.mono_graph {G H : SimpleGraph V} {t : ℕ}
    (h : H.IsCloseToBipartite t) (hle : G ≤ H) : G.IsCloseToBipartite t := by
  obtain ⟨s, hs, ⟨c⟩⟩ := h
  exact ⟨s, hs, ⟨c.comp (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_mono hle))⟩⟩

/-- A graph is `0`-close to bipartite if and only if it is bipartite. -/
theorem isCloseToBipartite_zero_iff (G : SimpleGraph V) :
    G.IsCloseToBipartite 0 ↔ G.IsBipartite := by
  refine ⟨fun ⟨s, hs, hbip⟩ ↦ ?_, fun hbip ↦ ⟨∅, le_rfl, by simpa [deleteEdges_empty] using hbip⟩⟩
  have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hs)
  subst hs0
  simpa [SimpleGraph.deleteEdges_empty] using hbip

/-- A finite graph `G` is `t`-close to bipartite if and only if `G.bipartiteDist ≤ t`. -/
theorem isCloseToBipartite_iff_bipartiteDist_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    G.IsCloseToBipartite t ↔ G.bipartiteDist ≤ t := by
  constructor
  · rintro ⟨s, hs, hbip⟩
    let B : SimpleGraph V := fromEdgeSet (s : Set (Sym2 V))
    have hH0 : (G.deleteEdges (s : Set (Sym2 V))).bipartiteDist = 0 :=
      (bipartiteDist_eq_zero_iff_isBipartite _).mpr hbip
    have hle : G ≤ G.deleteEdges (s : Set (Sym2 V)) ⊔ B := by
      rw [sup_comm]; exact (deleteEdges_le_iff _ _).mp le_rfl
    have hdist := bipartiteDist_le_add_of_le_sup hle
    have hcard : B.edgeFinset.card ≤ s.card := by
      refine Finset.card_le_card fun e he ↦ ?_
      rw [mem_edgeFinset, edgeSet_fromEdgeSet] at he
      exact Finset.mem_coe.mp he.1
    rw [card_edgeFinset_congr_fintype B B.fintypeEdgeSet _] at hdist
    omega
  · intro hle
    obtain ⟨X, Y, hXY⟩ := G.exists_isMaxCut
    let H : SimpleGraph V := G.between (X : Set V) (Y : Set V)
    let s : Finset (Sym2 V) := G.edgeFinset \ H.edgeFinset
    have hsub : H.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono between_le
    have hscard : s.card ≤ t := by
      rw [Finset.card_sdiff_of_subset hsub,
        ← G.cutEdgeCount_eq_card_edgeFinset_between hXY.1.1,
        ((G.isMaxCut_iff_cutEdgeCount_eq_maxCutSize).mp hXY).2]
      exact hle
    have hdel : G.deleteEdges (s : Set (Sym2 V)) = H := by
      have hs_coe : (s : Set (Sym2 V)) = G.edgeSet \ H.edgeSet := by
        simp [s, Finset.coe_sdiff, coe_edgeFinset]
      rw [hs_coe]
      exact deleteEdges_sdiff_eq_of_le between_le
    exact ⟨s, hscard, hdel ▸ between_isBipartite (Finset.disjoint_coe.mpr hXY.1.1)⟩

/-- Every finite graph `G` is `G.bipartiteDist`-close to bipartite. -/
theorem isCloseToBipartite_bipartiteDist [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsCloseToBipartite G.bipartiteDist :=
  (G.isCloseToBipartite_iff_bipartiteDist_le G.bipartiteDist).mpr le_rfl

end BipartiteDistance

/-! ### 3. Erdős–Simonovits Stability for Triangle-Free Graphs -/

section ErdosSimonovitsStability

/-- **Quantitative Mantel stability (natural-number form).** Every `n`-vertex triangle-free graph
with at least `⌊n² / 4⌋ - k` edges has bipartite edit distance at most `k`. -/
theorem bipartiteDist_le_of_cliqueFree_three_nat {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hG : G.CliqueFree 3) (he : Fintype.card V ^ 2 / 4 - k ≤ G.edgeFinset.card) :
    G.bipartiteDist ≤ k := by
  obtain ⟨s, _, hs, hbip⟩ := exists_deleteEdges_isBipartite_of_cliqueFree_three G k hG he
  exact (G.isCloseToBipartite_iff_bipartiteDist_le k).mp ⟨s, hs, hbip⟩

/-- **Quantitative Mantel stability (real-deficit form).** Every `n`-vertex triangle-free graph
with at least `n² / 4 - r` edges (`r ≥ 0`) has bipartite edit distance at most `⌊r⌋₊` (and in
particular at most `r`). -/
theorem bipartiteDist_le_of_cliqueFree_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℝ}
    (hG : G.CliqueFree 3) (hr : 0 ≤ r)
    (he : (Fintype.card V : ℝ) ^ 2 / 4 - r ≤ G.edgeFinset.card) :
    G.bipartiteDist ≤ ⌊r⌋₊ ∧ (G.bipartiteDist : ℝ) ≤ r := by
  have hm_le : ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 4 := by
    have h4r : (4 : ℝ) * ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
      exact_mod_cast Nat.mul_div_le (Fintype.card V ^ 2) 4
    linarith
  have hr_lt : r < (⌊r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one r
  have hnat_lt : Fintype.card V ^ 2 / 4 < G.edgeFinset.card + ⌊r⌋₊ + 1 := by
    have hreal : ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) <
        ((G.edgeFinset.card + ⌊r⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hreal
  have hdist : G.bipartiteDist ≤ ⌊r⌋₊ :=
    bipartiteDist_le_of_cliqueFree_three_nat hG (by omega)
  exact ⟨hdist, (Nat.cast_le.mpr hdist).trans (Nat.floor_le hr)⟩

/-- **Erdős–Simonovits stability for triangle-free graphs.** For every `ε > 0` there exist `δ > 0`
and `n₀` such that every triangle-free graph on `n > n₀` vertices with at least
`(1/4 - δ) n²` edges is `⌊ε n²⌋₊`-close to bipartite (and has `bipartiteDist ≤ ε n²`). -/
theorem erdos_simonovits_stability {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ n₀ : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      n₀ < Fintype.card V → G.CliqueFree 3 →
      (Fintype.card V : ℝ) ^ 2 / 4 - δ * (Fintype.card V : ℝ) ^ 2 ≤ G.edgeFinset.card →
      G.IsCloseToBipartite ⌊ε * (Fintype.card V : ℝ) ^ 2⌋₊ ∧
        (G.bipartiteDist : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  refine ⟨ε, hε, 0, fun V _ _ G _ _ hcf he ↦ ?_⟩
  have h := bipartiteDist_le_of_cliqueFree_three hcf (by positivity) he
  exact ⟨(G.isCloseToBipartite_iff_bipartiteDist_le _).mpr h.1, h.2⟩

end ErdosSimonovitsStability

/-! ### 4. Ruzsa–Szemerédi Triangle-Removal Decomposition -/

section TriangleRemovalDecomposition

variable {V : Type*}

/-- A decomposition `F = A ⊔ B` is an `ε`-*triangle-removal decomposition* if `A` and `B` are
edge-disjoint, `A` is triangle-free, and `B` has at most `ε n²` edges. -/
def IsTriangleRemovalDecomposition (F A B : SimpleGraph V) [Fintype V] (ε : ℝ) : Prop :=
  F = A ⊔ B ∧ Disjoint A.edgeSet B.edgeSet ∧ A.CliqueFree 3 ∧
    (Set.ncard B.edgeSet : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2

theorem isTriangleRemovalDecomposition_def (F A B : SimpleGraph V) [Fintype V] (ε : ℝ) :
    IsTriangleRemovalDecomposition F A B ε ↔
      F = A ⊔ B ∧ Disjoint A.edgeSet B.edgeSet ∧ A.CliqueFree 3 ∧
        (Set.ncard B.edgeSet : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 :=
  Iff.rfl

@[simp, grind =]
theorem isTriangleRemovalDecomposition_iff {F A B : SimpleGraph V} [Fintype V] {ε : ℝ} :
    IsTriangleRemovalDecomposition F A B ε ↔
      F = A ⊔ B ∧ Disjoint A.edgeSet B.edgeSet ∧ A.CliqueFree 3 ∧
        (Set.ncard B.edgeSet : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 :=
  Iff.rfl

/-- The triangle-free part `A` of a triangle-removal decomposition is a subgraph of `F`. -/
theorem IsTriangleRemovalDecomposition.left_le {F A B : SimpleGraph V} [Fintype V]
    {ε : ℝ} (h : IsTriangleRemovalDecomposition F A B ε) : A ≤ F :=
  h.1 ▸ le_sup_left

/-- The sparse remainder `B` of a triangle-removal decomposition is a subgraph of `F`. -/
theorem IsTriangleRemovalDecomposition.right_le {F A B : SimpleGraph V} [Fintype V]
    {ε : ℝ} (h : IsTriangleRemovalDecomposition F A B ε) : B ≤ F :=
  h.1 ▸ le_sup_right

/-- When `B.Adj` is decidable, the `edgeFinset` cardinality of `B` is at most `ε n²`. -/
theorem IsTriangleRemovalDecomposition.card_edgeFinset_right_le {F A B : SimpleGraph V}
    [Fintype V] [DecidableRel B.Adj] {ε : ℝ} (h : IsTriangleRemovalDecomposition F A B ε) :
    (B.edgeFinset.card : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  have hnc : Set.ncard B.edgeSet = B.edgeFinset.card := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  simpa [hnc] using h.2.2.2

/-- The edge count of `F` equals the sum of the edge counts of `A` and `B`. -/
theorem IsTriangleRemovalDecomposition.card_edgeFinset_eq_add {F A B : SimpleGraph V}
    [Fintype V] [DecidableRel F.Adj] [DecidableRel A.Adj] [DecidableRel B.Adj] {ε : ℝ}
    (h : IsTriangleRemovalDecomposition F A B ε) :
    F.edgeFinset.card = A.edgeFinset.card + B.edgeFinset.card := by
  classical
  have hunion : F.edgeFinset = A.edgeFinset ∪ B.edgeFinset := by
    ext e; simp only [mem_edgeFinset, Finset.mem_union, h.1, edgeSet_sup, Set.mem_union]
  have hdisj : Disjoint A.edgeFinset B.edgeFinset := by
    rw [← Finset.disjoint_coe, coe_edgeFinset, coe_edgeFinset]; exact h.2.1
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Removing the `ε n²`-edge remainder `B` leaves at least `#F.edgeFinset - ε n²` edges in `A`. -/
theorem IsTriangleRemovalDecomposition.sub_le_card_edgeFinset_left {F A B : SimpleGraph V}
    [Fintype V] [DecidableRel F.Adj] [DecidableRel A.Adj] {ε : ℝ}
    (h : IsTriangleRemovalDecomposition F A B ε) :
    (F.edgeFinset.card : ℝ) - ε * (Fintype.card V : ℝ) ^ 2 ≤ A.edgeFinset.card := by
  classical
  have hadd : (F.edgeFinset.card : ℝ) = (A.edgeFinset.card : ℝ) + (B.edgeFinset.card : ℝ) := by
    exact_mod_cast h.card_edgeFinset_eq_add
  linarith [h.card_edgeFinset_right_le]

/-- If `A` is `k`-close to bipartite and `k + ε n² ≤ t`, then `F` is `t`-close to bipartite. -/
theorem IsTriangleRemovalDecomposition.isCloseToBipartite_of_le {F A B : SimpleGraph V}
    [Fintype V] {ε : ℝ} (h : IsTriangleRemovalDecomposition F A B ε)
    {k t : ℕ} (hA : A.IsCloseToBipartite k)
    (ht : (k : ℝ) + ε * (Fintype.card V : ℝ) ^ 2 ≤ t) : F.IsCloseToBipartite t := by
  classical
  obtain ⟨s, hs, ⟨c⟩⟩ := hA
  refine ⟨s ∪ B.edgeFinset, ?_, ⟨c.comp (SimpleGraph.Hom.ofLE fun u v huv ↦ ?_)⟩⟩
  · have hreal : ((s ∪ B.edgeFinset).card : ℝ) ≤ (t : ℝ) := by
      have hcard : ((s ∪ B.edgeFinset).card : ℝ) ≤ (s.card : ℝ) + (B.edgeFinset.card : ℝ) := by
        exact_mod_cast Finset.card_union_le s B.edgeFinset
      have hsr : (s.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hs
      linarith [h.card_edgeFinset_right_le]
    exact_mod_cast hreal
  · rw [deleteEdges_adj, Finset.mem_coe, Finset.mem_union, not_or, mem_edgeFinset] at huv
    rw [deleteEdges_adj]
    exact ((h.1 ▸ huv.1 : (A ⊔ B).Adj u v)).elim (fun hAuv ↦ ⟨hAuv, huv.2.1⟩)
      (fun hBuv ↦ (huv.2.2 hBuv).elim)

/-- **Ruzsa–Szemerédi triangle-removal decomposition.** For every `ε > 0` there exist `δ > 0`
and `n₀` such that every graph on `n > n₀` vertices with at most `δ n³` triangles admits an
`ε`-triangle-removal decomposition `G = A ⊔ B`. -/
theorem ruzsa_szemeredi_triangle_removal_decomposition {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ n₀ : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      n₀ < Fintype.card V →
      (G.triangleCount : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 3 →
      ∃ A B : SimpleGraph V, IsTriangleRemovalDecomposition G A B ε := by
  have hpos : 0 < triangleRemovalBound ε := triangleRemovalBound_pos hε
  refine ⟨triangleRemovalBound ε / 2, by positivity, 0, fun V _ _ G _ hn htri ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hn) 3
  have hlt : ((G.cliqueFinset 3).card : ℝ) < triangleRemovalBound ε * (Fintype.card V : ℝ) ^ 3 := by
    rw [← G.triangleCount_def]
    linarith [mul_lt_mul_of_pos_right (show triangleRemovalBound ε / 2 < triangleRemovalBound ε by
      linarith) hn_pos]
  obtain ⟨A, hAG, hdecA, hcard, hAcf⟩ := SimpleGraph.triangle_removal hlt
  let B : SimpleGraph V := G \ A
  refine ⟨A, B, ?_, ?_, hAcf, ?_⟩
  · ext u v
    simp only [B, sup_adj, sdiff_adj]
    exact ⟨fun h ↦ if hA : A.Adj u v then Or.inl hA else Or.inr ⟨h, hA⟩,
      fun h ↦ h.elim (fun hA ↦ hAG hA) And.left⟩
  · refine Set.disjoint_left.mpr fun e heA heB ↦ ?_
    rw [edgeSet_sdiff] at heB; exact heB.2 heA
  · have hB_eq : B.edgeFinset = G.edgeFinset \ A.edgeFinset := by
      ext e; simp only [B, mem_edgeFinset, Finset.mem_sdiff, edgeSet_sdiff, Set.mem_sdiff]
    have hsub : A.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hAG
    have hBcard : (B.edgeFinset.card : ℝ) = (G.edgeFinset.card : ℝ) - (A.edgeFinset.card : ℝ) := by
      rw [hB_eq, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    have hcast : ((Fintype.card V ^ 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) ^ 2 := by push_cast; rfl
    have hnc : Set.ncard B.edgeSet = B.edgeFinset.card := by
      rw [← B.coe_edgeFinset, Set.ncard_coe_finset]
    rw [hnc, hBcard]
    linarith [hcast ▸ hcard]

end TriangleRemovalDecomposition

/-! ### 5. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Positive witness for `SimpleGraph.IsBipartition` on the nontrivial carrier `Fin 4`. -/
theorem isBipartition_witness_pos : IsBipartition ({0, 1} : Finset (Fin 4)) {2, 3} := by
  decide

/-- Negative witness for `SimpleGraph.IsBipartition` on the nontrivial carrier `Fin 4`. -/
theorem isBipartition_witness_neg : ¬ IsBipartition ({0, 1} : Finset (Fin 4)) {1, 2} := by
  decide

/-- Positive witness for `SimpleGraph.IsMaxCut`: a balanced bipartition is a maximum cut of the
complete graph `K₄` on `Fin 4`. -/
theorem isMaxCut_witness_pos : (⊤ : SimpleGraph (Fin 4)).IsMaxCut {0, 1} {2, 3} := by
  refine ⟨by decide, fun A B hAB ↦ ?_⟩
  have hcut : (⊤ : SimpleGraph (Fin 4)).cutEdgeCount {0, 1} {2, 3} = 4 := by decide
  rw [hcut]
  have hAB_cut : (⊤ : SimpleGraph (Fin 4)).cutEdgeCount A B ≤ A.card * B.card :=
    (⊤ : SimpleGraph (Fin 4)).card_interedges_le_mul A B
  have hsum : (A.card : ℤ) + (B.card : ℤ) = 4 := by exact_mod_cast hAB.card_add_card
  have hprod : (A.card : ℤ) * (B.card : ℤ) ≤ 4 := by
    nlinarith [sq_nonneg ((A.card : ℤ) - (B.card : ℤ))]
  exact hAB_cut.trans (by exact_mod_cast hprod)

/-- Negative witness for `SimpleGraph.IsMaxCut`: an unbalanced `(1, 3)` bipartition is not a
maximum cut of `K₄`. -/
theorem isMaxCut_witness_neg : ¬ (⊤ : SimpleGraph (Fin 4)).IsMaxCut {0} {1, 2, 3} := by
  intro h
  have hle := h.2 {0, 1} {2, 3} isBipartition_witness_pos
  have h1 : (⊤ : SimpleGraph (Fin 4)).cutEdgeCount {0, 1} {2, 3} = 4 := by decide
  have h2 : (⊤ : SimpleGraph (Fin 4)).cutEdgeCount {0} {1, 2, 3} = 3 := by decide
  omega

private lemma not_isBipartite_cycleGraph_five : ¬ (cycleGraph 5).IsBipartite := by
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide)
  have h12 : c 1 ≠ c 2 := c.valid (by decide)
  have h23 : c 2 ≠ c 3 := c.valid (by decide)
  have h34 : c 3 ≠ c 4 := c.valid (by decide)
  have h40 : c 4 ≠ c 0 := c.valid (by decide)
  have := (c 0).isLt; have := (c 1).isLt; have := (c 2).isLt
  have := (c 3).isLt; have := (c 4).isLt
  omega

/-- Positive witness for `SimpleGraph.IsCloseToBipartite`: `cycleGraph 5` is `1`-close to
bipartite (deleting one edge leaves a bipartite path). -/
theorem isCloseToBipartite_witness_pos : (cycleGraph 5).IsCloseToBipartite 1 := by
  refine ⟨{s(0, 4)}, by decide, ⟨SimpleGraph.Coloring.mk
      (fun i : Fin 5 ↦ ⟨i.val % 2, by omega⟩) ?_⟩⟩
  intro u v huv
  rw [deleteEdges_adj, Finset.mem_coe, Finset.mem_singleton] at huv
  revert u v huv; decide

/-- Negative witness for `SimpleGraph.IsCloseToBipartite`: `cycleGraph 5` is not `0`-close to
bipartite. -/
theorem isCloseToBipartite_witness_neg : ¬ (cycleGraph 5).IsCloseToBipartite 0 := by
  rw [isCloseToBipartite_zero_iff]
  exact not_isBipartite_cycleGraph_five

/-- Positive witness for `SimpleGraph.IsTriangleRemovalDecomposition` on `K₄`: decomposing `K₄`
into the balanced complete bipartite graph `K_{2,2}` and a `2`-edge remainder. -/
theorem isTriangleRemovalDecomposition_witness_pos :
    ∃ A B : SimpleGraph (Fin 4),
      IsTriangleRemovalDecomposition (⊤ : SimpleGraph (Fin 4)) A B (1 / 8) := by
  let A : SimpleGraph (Fin 4) := {
    Adj := fun u v ↦ u.val / 2 ≠ v.val / 2
    symm := ⟨fun _ _ h ↦ h.symm⟩
    loopless := ⟨fun _ h ↦ h rfl⟩
  }
  let B : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)) \ A
  let decA : DecidableRel A.Adj := fun u v ↦ inferInstanceAs (Decidable (u.val / 2 ≠ v.val / 2))
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · ext u v
    simp only [B, sup_adj, sdiff_adj, top_adj]
    exact ⟨fun h ↦ if hA : A.Adj u v then Or.inl hA else Or.inr ⟨h, hA⟩,
      fun h ↦ h.elim (fun hA ↦ by intro hEq; subst hEq; exact hA rfl) And.left⟩
  · refine Set.disjoint_left.mpr fun e heA heB ↦ ?_
    rw [edgeSet_sdiff] at heB; exact heB.2 heA
  · intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
    have h1 : a.val / 2 ≠ b.val / 2 := hab
    have h2 : a.val / 2 ≠ c.val / 2 := hac
    have h3 : b.val / 2 ≠ c.val / 2 := hbc
    have := a.isLt; have := b.isLt; have := c.isLt
    omega
  · have hB_eq : B.edgeFinset = {s(0, 1), s(2, 3)} := by
      ext e
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset, edgeSet_sdiff, Set.mem_sdiff, mem_edgeSet, mem_edgeSet, top_adj]
      simp only [A, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      revert u v; decide
    have hcard : B.edgeFinset.card = 2 := by rw [hB_eq]; decide
    have hnc : Set.ncard B.edgeSet = B.edgeFinset.card := by
      rw [← B.coe_edgeFinset, Set.ncard_coe_finset]
    rw [hnc, hcard, Fintype.card_fin]
    norm_num

/-- Negative witness for `SimpleGraph.IsTriangleRemovalDecomposition`: `K₄` cannot serve as its
own triangle-free part. -/
theorem isTriangleRemovalDecomposition_witness_neg :
    ¬ IsTriangleRemovalDecomposition (⊤ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 4)) ⊥ 1 := by
  intro h
  exact h.2.2.1 {0, 1, 2} (by decide)

end Witnesses

end SimpleGraph
