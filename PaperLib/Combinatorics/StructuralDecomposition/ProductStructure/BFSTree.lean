module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Breadth-First Search Spanning Trees

This module formalizes breadth-first search (BFS) spanning trees of simple graphs on canonical
`SimpleGraph` carriers:

1. **BFS spanning trees (`SimpleGraph.IsBFSTree`)**: a spanning tree `T ≤ G` preserving
   shortest-path distances `T.dist root u = G.dist root u` from a root vertex `root : V`, together
   with definitional and projection API (`isBFSTree_def`, `isBFSTree_iff`, `IsBFSTree.isTree`,
   `IsBFSTree.le`, `IsBFSTree.dist_eq`, `IsBFSTree.self`).
2. **Structural properties**: any graph admitting a BFS spanning tree is connected
   (`IsBFSTree.connected`), and every vertex at distance `n + 1` from the root has a parent in `T`
   at distance `n` (`IsBFSTree.exists_parent_of_dist_eq_succ`).
3. **Concrete `[Nontrivial]` witnesses**: `pathGraph 4` and `starGraph (0 : Fin 5)` are BFS trees
   of themselves rooted at `0`.

## Main definitions

- `SimpleGraph.IsBFSTree`, `SimpleGraph.isBFSTree_def`, `SimpleGraph.isBFSTree_iff`,
  `SimpleGraph.IsBFSTree.isTree`, `SimpleGraph.IsBFSTree.le`, `SimpleGraph.IsBFSTree.dist_eq`,
  `SimpleGraph.IsBFSTree.self`

## Main results

- `SimpleGraph.IsBFSTree.connected`
- `SimpleGraph.IsBFSTree.exists_parent_of_dist_eq_succ`
- `SimpleGraph.isBFSTree_pathGraph_zero`
- `SimpleGraph.isBFSTree_starGraph_zero`

## References

* Sergey Pupyrev, *A Gap in the 42-Queue Layout Algorithm for Planar Graphs*, arXiv:2608.05508
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section BFSTree

variable {V : Type*}

/-- A spanning subgraph `T` of a simple graph `G` is a *breadth-first search (BFS) tree* rooted at
`root : V` if `T` is a tree, `T ≤ G`, and `T.dist root u = G.dist root u` for every `u : V`. -/
@[expose] def IsBFSTree (G T : SimpleGraph V) (root : V) : Prop :=
  T.IsTree ∧ T ≤ G ∧ ∀ u : V, T.dist root u = G.dist root u

/-- Definitional expansion of `SimpleGraph.IsBFSTree`. -/
theorem isBFSTree_def (G T : SimpleGraph V) (root : V) :
    IsBFSTree G T root = (T.IsTree ∧ T ≤ G ∧ ∀ u : V, T.dist root u = G.dist root u) := rfl

/-- Logical characterization of `SimpleGraph.IsBFSTree`. -/
@[simp, grind =]
theorem isBFSTree_iff {G T : SimpleGraph V} {root : V} :
    IsBFSTree G T root ↔ T.IsTree ∧ T ≤ G ∧ ∀ u : V, T.dist root u = G.dist root u := Iff.rfl

/-- Extract the tree property from `SimpleGraph.IsBFSTree`. -/
theorem IsBFSTree.isTree {G T : SimpleGraph V} {root : V} (h : IsBFSTree G T root) : T.IsTree :=
  h.1

/-- Extract the spanning-subgraph relation from `SimpleGraph.IsBFSTree`. -/
theorem IsBFSTree.le {G T : SimpleGraph V} {root : V} (h : IsBFSTree G T root) : T ≤ G :=
  h.2.1

/-- Extract shortest-path distance preservation from `SimpleGraph.IsBFSTree`. -/
theorem IsBFSTree.dist_eq {G T : SimpleGraph V} {root : V} (h : IsBFSTree G T root) (u : V) :
    T.dist root u = G.dist root u :=
  h.2.2 u

/-- Every tree is a BFS tree of itself from any root vertex. -/
theorem IsBFSTree.self {T : SimpleGraph V} (hT : T.IsTree) (root : V) : IsBFSTree T T root :=
  ⟨hT, le_rfl, fun _ ↦ rfl⟩

/-- Any graph admitting a BFS spanning tree is connected. -/
theorem IsBFSTree.connected {G T : SimpleGraph V} {root : V} (h : IsBFSTree G T root) :
    G.Connected :=
  h.isTree.connected.mono h.le

/-- Every vertex at positive distance `n + 1` from the root in a graph with a BFS spanning tree `T`
has a parent vertex adjacent in `T` at distance `n` from the root. -/
theorem IsBFSTree.exists_parent_of_dist_eq_succ {G T : SimpleGraph V} {root : V}
    (h : IsBFSTree G T root) {n : ℕ} {v : V} (hv : G.dist root v = n + 1) :
    ∃ p : V, T.Adj p v ∧ G.dist root p = n := by
  have hvT : T.dist root v = n + 1 := (h.dist_eq v).trans hv
  obtain ⟨w, _, hw_len⟩ := h.isTree.connected.exists_path_of_dist root v
  have hne : root ≠ v := by
    rintro rfl
    simp at hvT
  have hnil : ¬w.Nil := Walk.not_nil_of_ne hne
  have hadj : T.Adj w.penultimate v := w.adj_penultimate hnil
  refine ⟨w.penultimate, hadj, ?_⟩
  have hconcat := w.concat_dropLast hadj
  have hlen_concat := congrArg Walk.length hconcat
  rw [Walk.length_concat, hw_len, hvT] at hlen_concat
  have hlen : w.dropLast.length = n := by omega
  have hle : T.dist root w.penultimate ≤ n := hlen ▸ T.dist_le w.dropLast
  have hadj_dist : T.dist w.penultimate v ≤ 1 := T.dist_le hadj.toWalk
  have htri : T.dist root v ≤ T.dist root w.penultimate + T.dist w.penultimate v :=
    h.isTree.connected.dist_triangle
  have hdist_T : T.dist root w.penultimate = n := by omega
  exact (h.dist_eq w.penultimate).symm.trans hdist_T

end BFSTree

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- `pathGraph 4` is a BFS tree of itself rooted at `0`. -/
theorem isBFSTree_pathGraph_zero : IsBFSTree (pathGraph 4) (pathGraph 4) 0 :=
  IsBFSTree.self (isTree_pathGraph_add_one 3) 0

/-- `starGraph (0 : Fin 5)` is a BFS tree of itself rooted at `0`. -/
theorem isBFSTree_starGraph_zero :
    IsBFSTree (starGraph (0 : Fin 5)) (starGraph (0 : Fin 5)) 0 :=
  IsBFSTree.self (isTree_starGraph (0 : Fin 5)) 0

end Witnesses

end SimpleGraph
