module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Distance
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.FiniteGraph
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Triangle
import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Structural
import TauCeti.Combinatorics.DenseGraphLimits.Kernel.Integral
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Ext

/-!
# Rooted Tree Moments and Tree Profile Laws for Graphons

This module develops syntactic finite rooted trees (`RootedTree`), their realization as finite
simple trees (`RootedTree.toGraph`, `RootedTree.isTree_toGraph`), fractional isomorphism of
graphons (`AreFractionallyIsomorphic`), rooted tree homomorphism density profiles
(`RootedTree.treeDensity`, `Graphon.treeProfile`), and the induced pushforward profile laws
(`Graphon.treeProfileLaw`) on the compact Polish cube `RootedTree → I`, together with concrete
regularity and separation witnesses.

## Main declarations

- `DenseGraphLimits.RootedTree`, `DenseGraphLimits.RootedTree.children`,
  `DenseGraphLimits.RootedTree.leaf`, `DenseGraphLimits.RootedTree.size`,
  `DenseGraphLimits.RootedTree.numEdges`, `DenseGraphLimits.RootedTree.merge`,
  `DenseGraphLimits.RootedTree.Vertex`, `DenseGraphLimits.RootedTree.root`,
  `DenseGraphLimits.RootedTree.toGraph`, `DenseGraphLimits.RootedTree.isTree_toGraph`:
  syntactic finite rooted trees with `Encodable`, `Countable`, and `DecidableEq` instances and
  canonical realization as `SimpleGraph.IsTree`.
- `DenseGraphLimits.AreFractionallyIsomorphic`,
  `DenseGraphLimits.AreFractionallyIsomorphic.homDensity_eq`,
  `DenseGraphLimits.AreFractionallyIsomorphic.homDensity_toGraph_eq`:
  fractional isomorphism of graphons on arbitrary probability spaces.
- `DenseGraphLimits.RootedTree.treeDensity`,
  `DenseGraphLimits.RootedTree.integral_treeDensity_eq_homDensity`,
  `DenseGraphLimits.RootedTree.integral_prod_treeDensity_mul_eq_homDensity`:
  pointwise rooted tree homomorphism density profile and integral/Fubini moment identities.
- `TauCeti.DenseGraphLimits.Graphon.treeProfile`,
  `TauCeti.DenseGraphLimits.Graphon.treeProfileLaw`,
  `DenseGraphLimits.treeProfileLaw_eq_of_areFractionallyIsomorphic`:
  tree profile map and pushforward Borel probability law on `RootedTree → I`, with uniqueness under
  fractional isomorphism.
- `DenseGraphLimits.RootedTree.treeDensity_of_forall_integral_eq`,
  `DenseGraphLimits.homDensity_fin_isTree_of_forall_integral_eq`,
  `DenseGraphLimits.areFractionallyIsomorphic_const_half_finiteGraphGraphon_top_two`,
  `DenseGraphLimits.treeProfileLaw_const_half_eq_finiteGraphGraphon_top_two`,
  `DenseGraphLimits.cutDist_const_half_finiteGraphGraphon_top_two`,
  `DenseGraphLimits.cutDist_const_half_finiteGraphGraphon_top_two_pos`,
  `DenseGraphLimits.not_areFractionallyIsomorphic_const_zero_half`:
  regular tree-density evaluation and concrete non-vacuity and separation witnesses comparing the
  constant `1/2` graphon, the complete `K₂` graphon, and the constant `0` graphon.

## References

* Jan Hladký, Daniel Iľkovič, Jared León, Xichao Shu, *On cospectral graphons*, arXiv:2411.13229
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set SimpleGraph
open scoped unitInterval Topology ENNReal

namespace DenseGraphLimits

open TauCeti.DenseGraphLimits

/-- Syntactic finite rooted trees, represented as a root together with an ordered list of
rooted subtrees. -/
inductive RootedTree : Type
  | node : List RootedTree → RootedTree

namespace RootedTree

/-- Explicit injection of `RootedTree` into `ℕ`, viewing `.node (c :: cs)` as a binary branching. -/
def encode : RootedTree → ℕ
  | .node [] => 0
  | .node (c :: cs) => Nat.pair (encode c) (encode (.node cs)) + 1

/-- Explicit partial inverse of `RootedTree.encode`. -/
def decode : ℕ → Option RootedTree
  | 0 => some (.node [])
  | v + 1 =>
    let p := Nat.unpair v
    match decode p.1, decode p.2 with
    | some c, some (.node cs) => some (.node (c :: cs))
    | _, _ => none
  termination_by n => n
  decreasing_by
    · exact Nat.lt_succ_of_le (Nat.unpair_left_le v)
    · exact Nat.lt_succ_of_le (Nat.unpair_right_le v)

/-- `RootedTree.decode` is a left inverse to `RootedTree.encode`. -/
theorem decode_encode (T : RootedTree) : decode (encode T) = some T := by
  match T with
  | .node [] => rw [encode, decode]
  | .node (c :: cs) =>
    have ih1 := decode_encode c
    have ih2 := decode_encode (.node cs)
    rw [encode, decode]
    simp [Nat.unpair_pair, ih1, ih2]

/-- Canonical `Encodable` instance on `RootedTree`. -/
instance instEncodable : Encodable RootedTree where
  encode := encode
  decode := decode
  encodek := decode_encode

/-- `RootedTree` is countable via `RootedTree.instEncodable`. -/
instance instCountable : Countable RootedTree := Encodable.countable

/-- Decidable equality on `RootedTree` inherited from `RootedTree.instEncodable`. -/
instance instDecidableEq : DecidableEq RootedTree := Encodable.decidableEqOfEncodable RootedTree

/-- The ordered list of child subtrees of the root of a `RootedTree`. -/
def children : RootedTree → List RootedTree
  | .node cs => cs

@[simp]
theorem children_node (cs : List RootedTree) : (RootedTree.node cs).children = cs := by
  rfl

/-- The single-vertex rooted tree. -/
def leaf : RootedTree := .node []

/-- Definitional characterization of `RootedTree.leaf`. -/
theorem leaf_def : leaf = .node [] := by rfl

@[simp]
theorem children_leaf : leaf.children = [] := by rfl

/-- Number of vertices of a `RootedTree`. -/
def size : RootedTree → ℕ
  | .node [] => 1
  | .node (c :: cs) => size c + size (.node cs)

@[simp]
theorem size_node_nil : (RootedTree.node []).size = 1 := by rw [size]

/-- Recursive size decomposition on `node (c :: cs)`. -/
theorem size_node_cons (c : RootedTree) (cs : List RootedTree) :
    (RootedTree.node (c :: cs)).size = c.size + (RootedTree.node cs).size := by
  rw [size]

/-- Total vertex count of `node cs` as one plus the sum of subtree sizes. -/
theorem size_node (cs : List RootedTree) :
    (RootedTree.node cs).size = 1 + (cs.map size).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [size_node_cons, ih, List.map_cons, List.sum_cons]
    omega

/-- Number of edges of a `RootedTree`. -/
def numEdges : RootedTree → ℕ
  | .node [] => 0
  | .node (c :: cs) => 1 + numEdges c + numEdges (.node cs)

@[simp]
theorem numEdges_node_nil : (RootedTree.node []).numEdges = 0 := by rw [numEdges]

/-- Recursive edge-count decomposition on `node (c :: cs)`. -/
theorem numEdges_node_cons (c : RootedTree) (cs : List RootedTree) :
    (RootedTree.node (c :: cs)).numEdges = 1 + c.numEdges + (RootedTree.node cs).numEdges := by
  rw [numEdges]

/-- Total edge count of `node cs` as the number of children plus child subtree edge counts. -/
theorem numEdges_node (cs : List RootedTree) :
    (RootedTree.node cs).numEdges = cs.length + (cs.map numEdges).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [numEdges_node_cons, ih, List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- A `RootedTree` has one fewer edge than vertex. -/
theorem numEdges_add_one_eq_size (T : RootedTree) : T.numEdges + 1 = T.size := by
  match T with
  | .node [] => simp
  | .node (c :: cs) =>
    have ih1 := numEdges_add_one_eq_size c
    have ih2 := numEdges_add_one_eq_size (.node cs)
    rw [numEdges_node_cons, size_node_cons]
    omega

/-- Root-merging of a list of rooted trees, gluing their roots into a single root. -/
def merge (ts : List RootedTree) : RootedTree :=
  .node (ts.flatMap children)

/-- Definitional unfolding of `RootedTree.merge`. -/
theorem merge_def (ts : List RootedTree) : merge ts = .node (ts.flatMap children) := by rfl

@[simp]
theorem merge_nil : merge [] = .node [] := by rfl

/-- Merging a cons list prepends the head tree's children before the remaining merged children. -/
theorem merge_cons (T : RootedTree) (ts : List RootedTree) :
    merge (T :: ts) = .node (T.children ++ (merge ts).children) := by rfl

/-- Vertex type of the graph realization of a `RootedTree`. -/
inductive Vertex : RootedTree → Type
  | root (cs : List RootedTree) : Vertex (.node cs)
  | child {cs : List RootedTree} (i : Fin cs.length) : Vertex cs[i] → Vertex (.node cs)

/-- The distinguished root vertex of `T.Vertex`. -/
def root : (T : RootedTree) → T.Vertex
  | .node cs => Vertex.root cs

@[simp]
theorem root_node (cs : List RootedTree) : root (.node cs) = Vertex.root cs := by rfl

/-- Every `RootedTree.Vertex` type is nonempty via its root. -/
instance instNonemptyVertex (T : RootedTree) : Nonempty T.Vertex := ⟨T.root⟩

/-- Canonical sum decomposition of the vertices of `(RootedTree.node cs)`. -/
def vertexNodeEquiv (cs : List RootedTree) :
    (RootedTree.node cs).Vertex ≃ Unit ⊕ Σ i : Fin cs.length, (cs[i]).Vertex where
  toFun
    | .root _ => Sum.inl ()
    | .child i v => Sum.inr ⟨i, v⟩
  invFun
    | Sum.inl () => .root cs
    | Sum.inr ⟨i, v⟩ => .child i v
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨i, v⟩ <;> rfl

@[simp]
theorem vertexNodeEquiv_root (cs : List RootedTree) :
    vertexNodeEquiv cs (.root cs) = Sum.inl () := by rfl

@[simp]
theorem vertexNodeEquiv_child (cs : List RootedTree) (i : Fin cs.length) (v : (cs[i]).Vertex) :
    vertexNodeEquiv cs (.child i v) = Sum.inr ⟨i, v⟩ := by rfl

@[simp]
theorem vertexNodeEquiv_symm_inl (cs : List RootedTree) :
    (vertexNodeEquiv cs).symm (Sum.inl ()) = .root cs := by rfl

@[simp]
theorem vertexNodeEquiv_symm_inr (cs : List RootedTree) (i : Fin cs.length) (v : (cs[i]).Vertex) :
    (vertexNodeEquiv cs).symm (Sum.inr ⟨i, v⟩) = .child i v := by rfl

private theorem sizeOf_getElem_lt_node (cs : List RootedTree) (i : Fin cs.length) :
    sizeOf cs[i] < sizeOf (RootedTree.node cs) := by
  have hmem : cs[i] ∈ cs := List.getElem_mem i.isLt
  have h1 : sizeOf cs[i] < sizeOf cs := List.sizeOf_lt_of_mem hmem
  have h2 : sizeOf cs < sizeOf (RootedTree.node cs) := by simp_wf
  exact Nat.lt_trans h1 h2

/-- Finite enumeration of `T.Vertex` by recursion on `T`. -/
instance instFintypeVertex (T : RootedTree) : Fintype T.Vertex :=
  match T with
  | .node cs =>
    let _ : ∀ i : Fin cs.length, Fintype (cs[i]).Vertex := fun i ↦ instFintypeVertex cs[i]
    Fintype.ofEquiv (Unit ⊕ Σ i : Fin cs.length, (cs[i]).Vertex) (vertexNodeEquiv cs).symm
  termination_by sizeOf T
  decreasing_by exact sizeOf_getElem_lt_node cs i

/-- Decidable equality on `T.Vertex` by recursion on `T`. -/
instance instDecidableEqVertex (T : RootedTree) : DecidableEq T.Vertex :=
  match T with
  | .node cs =>
    let _ : ∀ i : Fin cs.length, DecidableEq (cs[i]).Vertex := fun i ↦ instDecidableEqVertex cs[i]
    Equiv.decidableEq (vertexNodeEquiv cs)
  termination_by sizeOf T
  decreasing_by exact sizeOf_getElem_lt_node cs i

private theorem sum_fin_getElem (l : List RootedTree) (f : RootedTree → ℕ) :
    (∑ i : Fin l.length, f l[i]) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (∑ i : Fin (l.length + 1), f (a :: l)[i]) = f a + (l.map f).sum
    rw [Fin.sum_univ_succ]
    simp

/-- The vertex cardinality of `T.Vertex` equals `T.size`. -/
theorem card_vertex_eq_size (T : RootedTree) : Fintype.card T.Vertex = T.size := by
  match T with
  | .node cs =>
    have ih : ∀ i : Fin cs.length, Fintype.card (cs[i]).Vertex = (cs[i]).size := fun i ↦
      card_vertex_eq_size cs[i]
    rw [Fintype.card_congr (vertexNodeEquiv cs), Fintype.card_sum, Fintype.card_unit,
      Fintype.card_sigma, size_node]
    simp_rw [ih]
    rw [sum_fin_getElem]
  termination_by sizeOf T
  decreasing_by exact sizeOf_getElem_lt_node cs i

/-- Adjacency relation for the graph realization of a `RootedTree`. -/
inductive VertexAdj : ∀ {T : RootedTree}, T.Vertex → T.Vertex → Prop
  | root_child {cs : List RootedTree} (i : Fin cs.length) :
      VertexAdj (.root cs) (.child i (root cs[i]))
  | child_root {cs : List RootedTree} (i : Fin cs.length) :
      VertexAdj (.child i (root cs[i])) (.root cs)
  | child_child {cs : List RootedTree} (i : Fin cs.length) {u v : (cs[i]).Vertex} :
      VertexAdj u v → VertexAdj (.child i u) (.child i v)

private theorem vertexAdj_symm {T : RootedTree} ⦃u v : T.Vertex⦄ (h : VertexAdj u v) :
    VertexAdj v u := by
  induction h with
  | root_child i => exact .child_root i
  | child_root i => exact .root_child i
  | child_child i _ ih => exact .child_child i ih

private theorem vertexAdj_loopless {T : RootedTree} (u : T.Vertex) : ¬ VertexAdj u u := by
  intro h
  induction u with
  | root cs => cases h
  | child i u ih =>
    cases h with
    | child_child _ h' => exact ih h'

/-- Realization of a syntactic `RootedTree` as a finite `SimpleGraph` on `T.Vertex`. -/
def toGraph (T : RootedTree) : SimpleGraph T.Vertex where
  Adj := VertexAdj
  symm := ⟨fun _ _ h ↦ vertexAdj_symm h⟩
  loopless := ⟨vertexAdj_loopless⟩

/-- Definitional characterization of adjacency in `RootedTree.toGraph`. -/
theorem toGraph_adj_def {T : RootedTree} (u v : T.Vertex) :
    T.toGraph.Adj u v ↔ VertexAdj u v := by rfl

/-- The root vertex is not adjacent to itself in `RootedTree.toGraph`. -/
theorem toGraph_adj_root_root (cs : List RootedTree) :
    ¬ (RootedTree.node cs).toGraph.Adj (.root cs) (.root cs) :=
  fun h ↦ by cases h

@[simp]
theorem toGraph_adj_root_child (cs : List RootedTree) (i : Fin cs.length) (w : (cs[i]).Vertex) :
    (RootedTree.node cs).toGraph.Adj (.root cs) (.child i w) ↔ w = (cs[i]).root := by
  constructor
  · intro h
    cases h with
    | root_child _ => rfl
  · rintro rfl
    exact VertexAdj.root_child i

@[simp]
theorem toGraph_adj_child_root (cs : List RootedTree) (i : Fin cs.length) (w : (cs[i]).Vertex) :
    (RootedTree.node cs).toGraph.Adj (.child i w) (.root cs) ↔ w = (cs[i]).root := by
  constructor
  · intro h
    cases h with
    | child_root _ => rfl
  · rintro rfl
    exact VertexAdj.child_root i

/-- Adjacency between two child vertices forces them to lie in the same child subtree. -/
theorem eq_of_toGraph_adj_child_child {cs : List RootedTree} {i j : Fin cs.length}
    {u : (cs[i]).Vertex} {v : (cs[j]).Vertex}
    (h : (RootedTree.node cs).toGraph.Adj (.child i u) (.child j v)) : i = j := by
  cases h
  rfl

@[simp]
theorem toGraph_adj_child_child_same (cs : List RootedTree) (i : Fin cs.length)
    (u v : (cs[i]).Vertex) :
    (RootedTree.node cs).toGraph.Adj (.child i u) (.child i v) ↔ (cs[i]).toGraph.Adj u v := by
  constructor
  · intro hadj
    cases hadj with
    | child_child _ h => exact h
  · intro h
    exact VertexAdj.child_child i h

/-- Decidable adjacency relation for `T.toGraph`. -/
instance instDecidableRelToGraphAdj (T : RootedTree) : DecidableRel T.toGraph.Adj :=
  match T with
  | .node cs => by
    have : ∀ i : Fin cs.length, DecidableRel (cs[i]).toGraph.Adj :=
      fun i ↦ instDecidableRelToGraphAdj cs[i]
    intro u v
    cases u with
    | root _ =>
      cases v with
      | root _ => exact isFalse (toGraph_adj_root_root cs)
      | child j w => rw [toGraph_adj_root_child]; infer_instance
    | child i u' =>
      cases v with
      | root _ => rw [toGraph_adj_child_root]; infer_instance
      | child j v' =>
        by_cases hij : i = j
        · subst hij
          rw [toGraph_adj_child_child_same]
          infer_instance
        · exact isFalse fun hadj ↦ hij (eq_of_toGraph_adj_child_child hadj)
  termination_by sizeOf T
  decreasing_by exact sizeOf_getElem_lt_node cs i

/-- Canonical graph embedding of the `i`-th child subtree into `(.node cs).toGraph`. -/
def childHom (cs : List RootedTree) (i : Fin cs.length) :
    (cs[i]).toGraph →g (RootedTree.node cs).toGraph where
  toFun := .child i
  map_rel' h := (toGraph_adj_child_child_same cs i _ _).2 h

/-- Evaluating `childHom cs i` at `w` yields `.child i w`. -/
theorem childHom_apply (cs : List RootedTree) (i : Fin cs.length) (w : (cs[i]).Vertex) :
    childHom cs i w = .child i w := by rfl

private def edgeClassifier (cs : List RootedTree) :
    (RootedTree.node cs).Vertex → (RootedTree.node cs).Vertex →
      Option (Fin cs.length ⊕ Σ i : Fin cs.length, (cs[i]).toGraph.edgeSet)
  | .root _, .child i _ => some (Sum.inl i)
  | .child i _, .root _ => some (Sum.inl i)
  | .child i u, .child j v =>
    if h : i = j then
      let v' : (cs[i]).Vertex := h.symm ▸ v
      if hadj : (cs[i]).toGraph.Adj u v' then
        some (Sum.inr ⟨i, ⟨s(u, v'), (cs[i]).toGraph.mem_edgeSet.2 hadj⟩⟩)
      else none
    else none
  | .root _, .root _ => none

private theorem edgeClassifier_child_of_adj (cs : List RootedTree) (i : Fin cs.length)
    {u v : (cs[i]).Vertex} (hadj : (cs[i]).toGraph.Adj u v) :
    edgeClassifier cs (.child i u) (.child i v) =
      some (Sum.inr ⟨i, ⟨s(u, v), (cs[i]).toGraph.mem_edgeSet.2 hadj⟩⟩) := by
  simp only [edgeClassifier, ↓reduceDIte]
  exact dite_eq_left hadj

private theorem edgeClassifier_child_of_not_adj (cs : List RootedTree) (i : Fin cs.length)
    {u v : (cs[i]).Vertex} (hadj : ¬ (cs[i]).toGraph.Adj u v) :
    edgeClassifier cs (.child i u) (.child i v) = none := by
  simp only [edgeClassifier, ↓reduceDIte]
  exact dite_eq_right hadj

private theorem edgeClassifier_child_of_ne (cs : List RootedTree) {i j : Fin cs.length}
    (hij : i ≠ j) (u : (cs[i]).Vertex) (v : (cs[j]).Vertex) :
    edgeClassifier cs (.child i u) (.child j v) = none := by
  simp only [edgeClassifier]
  exact dite_eq_right hij

private theorem edgeClassifier_symm (cs : List RootedTree)
    (u v : (RootedTree.node cs).Vertex) :
    edgeClassifier cs u v = edgeClassifier cs v u := by
  cases u with
  | root _ =>
    cases v with
    | root _ => rfl
    | child _ _ => rfl
  | child i u' =>
    cases v with
    | root _ => rfl
    | child j v' =>
      by_cases hij : i = j
      · subst hij
        by_cases hadj : (cs[i]).toGraph.Adj u' v'
        · rw [edgeClassifier_child_of_adj cs i hadj,
            edgeClassifier_child_of_adj cs i hadj.symm]
          congr 3
          exact Subtype.ext Sym2.eq_swap
        · have hadj' : ¬ (cs[i]).toGraph.Adj v' u' := fun h ↦ hadj h.symm
          rw [edgeClassifier_child_of_not_adj cs i hadj,
            edgeClassifier_child_of_not_adj cs i hadj']
      · rw [edgeClassifier_child_of_ne cs hij, edgeClassifier_child_of_ne cs (Ne.symm hij)]

private theorem edgeClassifier_isSome (cs : List RootedTree)
    {e : Sym2 (RootedTree.node cs).Vertex} (he : e ∈ (RootedTree.node cs).toGraph.edgeSet) :
    (Sym2.lift ⟨edgeClassifier cs, edgeClassifier_symm cs⟩ e).isSome := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.lift_mk]
    cases u with
    | root _ =>
      cases v with
      | root _ => exact False.elim ((toGraph_adj_root_root cs) he)
      | child _ _ => rfl
    | child i u' =>
      cases v with
      | root _ => rfl
      | child j v' =>
        have hij : i = j := eq_of_toGraph_adj_child_child he
        subst hij
        have hadj : (cs[i]).toGraph.Adj u' v' := (toGraph_adj_child_child_same cs i u' v').1 he
        change (edgeClassifier cs (.child i u') (.child i v')).isSome
        rw [edgeClassifier_child_of_adj cs i hadj]
        rfl

/-- Edge decomposition of `(RootedTree.node cs).toGraph`: each edge is either an edge from the
root to a child's root, or an edge inside one of the child subtrees. -/
def edgeSetNodeEquiv (cs : List RootedTree) :
    (RootedTree.node cs).toGraph.edgeSet ≃
      Fin cs.length ⊕ (Σ i : Fin cs.length, (cs[i]).toGraph.edgeSet) where
  toFun e := (Sym2.lift ⟨edgeClassifier cs, edgeClassifier_symm cs⟩ e.val).get
    (edgeClassifier_isSome cs e.property)
  invFun
    | Sum.inl i =>
      ⟨s(.root cs, .child i (cs[i]).root), (toGraph_adj_root_child cs i _).2 rfl⟩
    | Sum.inr ⟨i, ⟨e, he⟩⟩ =>
      ⟨Sym2.map (childHom cs i) e, by
        induction e using Sym2.ind with
        | _ a b => exact (childHom cs i).map_rel he⟩
  left_inv e := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      cases u with
      | root _ =>
        cases v with
        | root _ => exact False.elim ((toGraph_adj_root_root cs) he)
        | child j v' =>
          have hw : v' = (cs[j]).root := (toGraph_adj_root_child cs j v').1 he
          subst hw
          rfl
      | child i u' =>
        cases v with
        | root _ =>
          have hw : u' = (cs[i]).root := (toGraph_adj_child_root cs i u').1 he
          subst hw
          ext1
          exact Sym2.eq_swap
        | child j v' =>
          have hij : i = j := eq_of_toGraph_adj_child_child he
          subst hij
          have hadj : (cs[i]).toGraph.Adj u' v' := (toGraph_adj_child_child_same cs i u' v').1 he
          simp only [Sym2.lift_mk, edgeClassifier_child_of_adj cs i hadj, Option.get_some,
            Sym2.map_mk, childHom_apply]
  right_inv x := by
    rcases x with i | ⟨i, ⟨e, he⟩⟩
    · rfl
    · induction e using Sym2.ind with
      | _ a b =>
        have hadj : (cs[i]).toGraph.Adj a b := he
        simp only [Sym2.map_mk, childHom_apply, Sym2.lift_mk,
          edgeClassifier_child_of_adj cs i hadj, Option.get_some]

/-- The edge count of `T.toGraph` equals `T.numEdges`. -/
theorem card_edgeSet_toGraph_eq_numEdges (T : RootedTree) :
    Nat.card T.toGraph.edgeSet = T.numEdges := by
  match T with
  | .node cs =>
    have ih : ∀ i : Fin cs.length, Nat.card (cs[i]).toGraph.edgeSet = (cs[i]).numEdges :=
      fun i ↦ card_edgeSet_toGraph_eq_numEdges cs[i]
    rw [Nat.card_congr (edgeSetNodeEquiv cs), Nat.card_sum, Nat.card_sigma,
      Nat.card_eq_fintype_card, Fintype.card_fin, numEdges_node]
    simp_rw [ih]
    rw [sum_fin_getElem]
  termination_by sizeOf T
  decreasing_by exact sizeOf_getElem_lt_node cs i

/-- Every syntactic `RootedTree` realizes a connected graph. -/
theorem connected_toGraph (T : RootedTree) : T.toGraph.Connected := by
  match T with
  | .node cs =>
    have ih : ∀ i : Fin cs.length, (cs[i]).toGraph.Connected := fun i ↦ connected_toGraph cs[i]
    refine ⟨fun u v ↦ ?_⟩
    have hreach : ∀ w : (RootedTree.node cs).Vertex,
        (RootedTree.node cs).toGraph.Reachable (.root cs) w := by
      intro w
      cases w with
      | root _ => exact Reachable.refl _
      | child i w' =>
        have h1 : (RootedTree.node cs).toGraph.Adj (.root cs) (.child i (cs[i]).root) :=
          (toGraph_adj_root_child cs i _).2 rfl
        have h2 : (cs[i]).toGraph.Reachable (cs[i]).root w' := (ih i) (cs[i]).root w'
        exact h1.reachable.trans (h2.map (childHom cs i))
    exact (hreach u).symm.trans (hreach v)
  termination_by sizeOf T
  decreasing_by exact sizeOf_getElem_lt_node cs i

/-- Every syntactic `RootedTree` realizes a `SimpleGraph.IsTree`. -/
theorem isTree_toGraph (T : RootedTree) : T.toGraph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨connected_toGraph T, ?_⟩
  rw [card_edgeSet_toGraph_eq_numEdges, Nat.card_eq_fintype_card, card_vertex_eq_size,
    numEdges_add_one_eq_size]

end RootedTree

/-! ### Fractional Isomorphism and Tree Homomorphism Profiles -/

section FractionalIsomorphism

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

/-- Two graphons on possibly different probability spaces are **fractionally isomorphic** if they
have the same homomorphism density for every finite tree. -/
def AreFractionallyIsomorphic (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) : Prop :=
  ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
    F.IsTree → homDensity F U = homDensity F W

/-- Definitional unfolding of `AreFractionallyIsomorphic`. -/
theorem areFractionallyIsomorphic_def (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) :
    AreFractionallyIsomorphic U W ↔
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
        F.IsTree → homDensity F U = homDensity F W := by rfl

/-- Characterization of fractional isomorphism via finite tree homomorphism densities. -/
@[simp, grind =]
theorem areFractionallyIsomorphic_iff (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) :
    AreFractionallyIsomorphic U W ↔
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
        F.IsTree → homDensity F U = homDensity F W := by rfl

/-- Every graphon is fractionally isomorphic to itself. -/
theorem AreFractionallyIsomorphic.refl (U : Graphon Ω₁ μ₁) :
    AreFractionallyIsomorphic U U := fun _ _ _ _ ↦ rfl

/-- Fractional isomorphism is symmetric across arbitrary probability carriers. -/
theorem AreFractionallyIsomorphic.symm {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂}
    (h : AreFractionallyIsomorphic U W) : AreFractionallyIsomorphic W U :=
  fun n F _ hF ↦ (h n F hF).symm

/-- Fractional isomorphism is transitive across arbitrary probability carriers. -/
theorem AreFractionallyIsomorphic.trans {Ω₃ : Type*} [MeasurableSpace Ω₃]
    {μ₃ : Measure Ω₃} [IsProbabilityMeasure μ₃]
    {U : Graphon Ω₁ μ₁} {V : Graphon Ω₂ μ₂} {W : Graphon Ω₃ μ₃}
    (hUV : AreFractionallyIsomorphic U V) (hVW : AreFractionallyIsomorphic V W) :
    AreFractionallyIsomorphic U W :=
  fun n F _ hF ↦ (hUV n F hF).trans (hVW n F hF)

private def isoMapEquiv {V W : Type*} (F : SimpleGraph V) (e : V ≃ W) :
    F ≃g F.map e.toEmbedding where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    simp only [SimpleGraph.map_adj, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨u, v, huv, hu, hv⟩ ↦ e.injective hu ▸ e.injective hv ▸ huv,
      fun hab ↦ ⟨a, b, hab, rfl, rfl⟩⟩

/-- Fractionally isomorphic graphons have equal homomorphism density for every finite tree on an
arbitrary `[Fintype V]` vertex type. -/
theorem AreFractionallyIsomorphic.homDensity_eq {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂}
    (h : AreFractionallyIsomorphic U W) {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hF : F.IsTree) :
    homDensity F U = homDensity F W := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let φ := isoMapEquiv F e
  have hF' : (F.map e.toEmbedding).IsTree := φ.isTree_iff.mp hF
  rw [← homDensity_eq_of_iso φ U, ← homDensity_eq_of_iso φ W]
  exact h (Fintype.card V) (F.map e.toEmbedding) hF'

/-- Fractionally isomorphic graphons agree on the homomorphism density of every syntactic
`RootedTree`. -/
theorem AreFractionallyIsomorphic.homDensity_toGraph_eq {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂}
    (h : AreFractionallyIsomorphic U W) (T : RootedTree) :
    homDensity T.toGraph U = homDensity T.toGraph W :=
  h.homDensity_eq T.toGraph T.isTree_toGraph

end FractionalIsomorphism

namespace RootedTree

section TreeDensity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem mul_mem_Icc_of_mem_Icc {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    a * b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩

/-- The **rooted tree density** `t_x(T, W)` of a syntactic rooted tree `T` at a point `x : Ω`
in a graphon `W`, defined recursively by integrating over children. -/
def treeDensity (T : RootedTree) (W : Graphon Ω μ) (x : Ω) : ℝ :=
  match T with
  | .node [] => 1
  | .node (c :: cs) => (∫ y, W x y * c.treeDensity W y ∂μ) * (RootedTree.node cs).treeDensity W x

@[simp]
theorem treeDensity_leaf (W : Graphon Ω μ) (x : Ω) :
    (RootedTree.node []).treeDensity W x = 1 := by
  rw [treeDensity]

/-- Recursive expansion of `treeDensity` on `node (c :: cs)`. -/
theorem treeDensity_cons (c : RootedTree) (cs : List RootedTree) (W : Graphon Ω μ) (x : Ω) :
    (RootedTree.node (c :: cs)).treeDensity W x =
      (∫ y, W x y * c.treeDensity W y ∂μ) * (RootedTree.node cs).treeDensity W x := by
  rw [treeDensity]

/-- Product-over-children expansion of `treeDensity` on `node cs`. -/
theorem treeDensity_node (cs : List RootedTree) (W : Graphon Ω μ) (x : Ω) :
    (RootedTree.node cs).treeDensity W x =
      (cs.map fun c ↦ ∫ y, W x y * c.treeDensity W y ∂μ).prod := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [treeDensity_cons, ih, List.map_cons, List.prod_cons]

/-- Multiplicativity of `treeDensity` under appending child lists at the root. -/
theorem treeDensity_append (cs₁ cs₂ : List RootedTree) (W : Graphon Ω μ) (x : Ω) :
    (RootedTree.node (cs₁ ++ cs₂)).treeDensity W x =
      (RootedTree.node cs₁).treeDensity W x * (RootedTree.node cs₂).treeDensity W x := by
  rw [treeDensity_node, treeDensity_node, treeDensity_node, List.map_append, List.prod_append]

/-- The rooted tree density of `merge ts` equals the product of the rooted tree densities of the
trees in `ts`. -/
theorem treeDensity_merge (ts : List RootedTree) (W : Graphon Ω μ) (x : Ω) :
    (merge ts).treeDensity W x = (ts.map fun T ↦ T.treeDensity W x).prod := by
  induction ts with
  | nil => simp
  | cons T ts ih =>
    rcases T with ⟨cs⟩
    rw [merge_cons, children_node, treeDensity_append, merge_def, children_node, ← merge_def,
      ih, List.map_cons, List.prod_cons]

private theorem measurable_and_mem_Icc_treeDensity (T : RootedTree) (W : Graphon Ω μ) :
    Measurable (T.treeDensity W) ∧ ∀ x, T.treeDensity W x ∈ Set.Icc (0 : ℝ) 1 := by
  match T with
  | .node [] =>
    refine ⟨?_, fun _ ↦ ?_⟩
    · have h0 : (RootedTree.node []).treeDensity W = fun _ ↦ 1 :=
        funext (treeDensity_leaf W)
      rw [h0]
      exact measurable_const
    · simp
  | .node (c :: cs) =>
    have ⟨hc_meas, hc_mem⟩ := measurable_and_mem_Icc_treeDensity c W
    have ⟨hcs_meas, hcs_mem⟩ := measurable_and_mem_Icc_treeDensity (.node cs) W
    have hstep_meas : Measurable (fun x ↦ ∫ y, W x y * c.treeDensity W y ∂μ) := by
      have hpart : (fun x ↦ ∫ y, W x y * c.treeDensity W y ∂μ) =
          W.toSymmKernel.partialIntegral μ (c.treeDensity W) := by
        funext x
        rw [SymmKernel.partialIntegral_def]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [Graphon.coe_toSymmKernel, mul_comm]
      rw [hpart]
      exact W.toSymmKernel.measurable_partialIntegral μ hc_meas
    have hstep_mem : ∀ x, (∫ y, W x y * c.treeDensity W y ∂μ) ∈ Set.Icc (0 : ℝ) 1 := by
      intro x
      have hint : Integrable (fun y ↦ W x y * c.treeDensity W y) μ := by
        refine (integrable_const (1 : ℝ)).mono'
          ((W.measurable.comp measurable_prodMk_left).mul hc_meas).aestronglyMeasurable
          (ae_of_all _ fun y ↦ ?_)
        have hm := mul_mem_Icc_of_mem_Icc (W.mem_Icc x y) (hc_mem y)
        rw [Real.norm_eq_abs, abs_of_nonneg hm.1]
        exact hm.2
      refine ⟨integral_nonneg fun y ↦ (mul_mem_Icc_of_mem_Icc (W.mem_Icc x y) (hc_mem y)).1, ?_⟩
      calc
        (∫ y, W x y * c.treeDensity W y ∂μ) ≤ ∫ _ : Ω, (1 : ℝ) ∂μ :=
          integral_mono hint (integrable_const 1) fun y ↦
            (mul_mem_Icc_of_mem_Icc (W.mem_Icc x y) (hc_mem y)).2
        _ = 1 := by simp
    refine ⟨?_, fun x ↦ ?_⟩
    · have hfun : (RootedTree.node (c :: cs)).treeDensity W =
          fun x ↦ (∫ y, W x y * c.treeDensity W y ∂μ) * (RootedTree.node cs).treeDensity W x :=
        funext (treeDensity_cons c cs W)
      rw [hfun]
      exact hstep_meas.mul hcs_meas
    · rw [treeDensity_cons]
      exact mul_mem_Icc_of_mem_Icc (hstep_mem x) (hcs_mem x)

/-- Every rooted tree density function `x ↦ T.treeDensity W x` is measurable. -/
theorem measurable_treeDensity (T : RootedTree) (W : Graphon Ω μ) :
    Measurable (T.treeDensity W) :=
  (measurable_and_mem_Icc_treeDensity T W).1

/-- Every rooted tree density takes values in `[0, 1]`. -/
theorem treeDensity_mem_Icc (T : RootedTree) (W : Graphon Ω μ) (x : Ω) :
    T.treeDensity W x ∈ Set.Icc (0 : ℝ) 1 :=
  (measurable_and_mem_Icc_treeDensity T W).2 x

/-- Every rooted tree density is nonnegative. -/
theorem treeDensity_nonneg (T : RootedTree) (W : Graphon Ω μ) (x : Ω) :
    0 ≤ T.treeDensity W x :=
  (T.treeDensity_mem_Icc W x).1

/-- Every rooted tree density is at most `1`. -/
theorem treeDensity_le_one (T : RootedTree) (W : Graphon Ω μ) (x : Ω) :
    T.treeDensity W x ≤ 1 :=
  (T.treeDensity_mem_Icc W x).2

private def nonRootEquiv (cs : List RootedTree) :
    {v : (RootedTree.node cs).Vertex // v ≠ .root cs} ≃
      Σ i : Fin cs.length, (cs[i]).Vertex where
  toFun
    | ⟨.root _, h⟩ => False.elim (h rfl)
    | ⟨.child i w, _⟩ => ⟨i, w⟩
  invFun p := ⟨.child p.1 p.2, fun h ↦ by cases h⟩
  left_inv v := by
    rcases v with ⟨v, hv⟩
    cases v with
    | root _ => exact False.elim (hv rfl)
    | child i w => rfl
  right_inv p := by rcases p with ⟨i, w⟩; rfl

private theorem prod_fin_getElem (l : List RootedTree) (f : RootedTree → ℝ) :
    (∏ i : Fin l.length, f l[i]) = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (∏ i : Fin (l.length + 1), f (a :: l)[i]) = f a * (l.map f).prod
    rw [Fin.prod_univ_succ]
    simp

/-- Pointwise integral representation of `treeDensity`: `T.treeDensity W x₀` equals the
homomorphism-density integral over all non-root vertices of `T` with the root pinned at `x₀`. -/
theorem treeDensity_eq_integral (T : RootedTree) (W : Graphon Ω μ) (x₀ : Ω) :
    T.treeDensity W x₀ =
      ∫ y : {v : T.Vertex // v ≠ T.root} → Ω,
        ∏ e ∈ T.toGraph.edgeFinset,
          edgeFactor W ((Equiv.piSplitAt T.root (fun _ : T.Vertex ↦ Ω)).symm (x₀, y)) e
        ∂(Measure.pi fun _ ↦ μ) := by
  match T with
  | .node cs =>
    have ih : ∀ (i : Fin cs.length) (y₀ : Ω),
        (cs[i]).treeDensity W y₀ =
          ∫ z' : {w : (cs[i]).Vertex // w ≠ (cs[i]).root} → Ω,
            ∏ e ∈ (cs[i]).toGraph.edgeFinset,
              edgeFactor W
                ((Equiv.piSplitAt (cs[i]).root (fun _ : (cs[i]).Vertex ↦ Ω)).symm (y₀, z')) e
            ∂(Measure.pi fun _ ↦ μ) :=
      fun i y₀ ↦ treeDensity_eq_integral cs[i] W y₀
    let eCongr :
        ({v : (RootedTree.node cs).Vertex // v ≠ .root cs} → Ω) ≃ᵐ
          ((Σ i : Fin cs.length, (cs[i]).Vertex) → Ω) :=
      MeasurableEquiv.piCongrLeft (fun _ : Σ i : Fin cs.length, (cs[i]).Vertex ↦ Ω)
        (nonRootEquiv cs)
    let eCurry :
        ((Σ i : Fin cs.length, (cs[i]).Vertex) → Ω) ≃ᵐ
          (∀ i : Fin cs.length, (cs[i]).Vertex → Ω) :=
      MeasurableEquiv.piCurry (fun (i : Fin cs.length) (_ : (cs[i]).Vertex) ↦ Ω)
    have hCongr : MeasurePreserving eCongr
        (Measure.pi fun _ : {v : (RootedTree.node cs).Vertex // v ≠ .root cs} ↦ μ)
        (Measure.pi fun _ : (Σ i : Fin cs.length, (cs[i]).Vertex) ↦ μ) :=
      (measurePreserving_piCongrLeft (fun _ : Σ i : Fin cs.length, (cs[i]).Vertex ↦ μ)
        (nonRootEquiv cs))
    have hCurry : MeasurePreserving eCurry
        (Measure.pi fun _ : (Σ i : Fin cs.length, (cs[i]).Vertex) ↦ μ)
        (Measure.pi fun i : Fin cs.length ↦ Measure.pi fun _ : (cs[i]).Vertex ↦ μ) :=
      TauCeti.measurePreserving_piCurry (fun _ _ ↦ μ)
    let eAll := eCongr.trans eCurry
    have hmpAll : MeasurePreserving eAll
        (Measure.pi fun _ : {v : (RootedTree.node cs).Vertex // v ≠ .root cs} ↦ μ)
        (Measure.pi fun i : Fin cs.length ↦ Measure.pi fun _ : (cs[i]).Vertex ↦ μ) :=
      hCurry.comp hCongr
    have hsplit : ∀ (z : ∀ i : Fin cs.length, (cs[i]).Vertex → Ω),
        (∏ e ∈ (RootedTree.node cs).toGraph.edgeFinset,
            edgeFactor W
              ((MeasurableEquiv.piSplitAt (.root cs) (fun _ ↦ Ω)).symm (x₀, eAll.symm z)) e) =
          ∏ i : Fin cs.length,
            (W x₀ (z i (cs[i]).root) *
              ∏ e ∈ (cs[i]).toGraph.edgeFinset, edgeFactor W (z i) e) := by
      intro z
      let φ : (RootedTree.node cs).Vertex → Ω :=
        (MeasurableEquiv.piSplitAt (.root cs) (fun _ ↦ Ω)).symm (x₀, eAll.symm z)
      have hφ_root : φ (.root cs) = x₀ := MeasurableEquiv.piSplitAt_symm_apply_self _ _
      have hφ_child : ∀ (i : Fin cs.length) (w : (cs[i]).Vertex),
          φ (.child i w) = z i w := by
        intro i w
        have hne : Vertex.child i w ≠ Vertex.root cs := fun h ↦ by cases h
        have h1 : φ (.child i w) = (eAll.symm z) ⟨.child i w, hne⟩ :=
          MeasurableEquiv.piSplitAt_symm_apply_ne _ _ _ hne
        rw [h1]
        rfl
      rw [Finset.prod_subtype (RootedTree.node cs).toGraph.edgeFinset
          (fun _ ↦ SimpleGraph.mem_edgeFinset) (fun e ↦ edgeFactor W φ e)]
      rw [← Fintype.prod_equiv (edgeSetNodeEquiv cs).symm _ _ fun s ↦ rfl]
      rw [Fintype.prod_sum_type, Fintype.prod_sigma, Finset.prod_mul_distrib]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        change edgeFactor W φ s(.root cs, .child i (cs[i]).root) = W x₀ (z i (cs[i]).root)
        rw [edgeFactor_mk, hφ_root, hφ_child]
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        conv_rhs =>
          rw [Finset.prod_subtype (cs[i]).toGraph.edgeFinset
            (fun _ ↦ SimpleGraph.mem_edgeFinset) (fun e ↦ edgeFactor W (z i) e)]
        refine Finset.prod_congr rfl fun e _ ↦ ?_
        change edgeFactor W φ (Sym2.map (childHom cs i) e.val) = edgeFactor W (z i) e.val
        rw [edgeFactor_map]
        refine edgeFactor_congr W fun w _ ↦ ?_
        exact hφ_child i w
    let childIntegrand : ∀ i : Fin cs.length, ((cs[i]).Vertex → Ω) → ℝ := fun i zᵢ ↦
      W x₀ (zᵢ (cs[i]).root) * ∏ e ∈ (cs[i]).toGraph.edgeFinset, edgeFactor W zᵢ e
    calc
      (RootedTree.node cs).treeDensity W x₀
          = (cs.map fun c ↦ ∫ y₀, W x₀ y₀ * c.treeDensity W y₀ ∂μ).prod := treeDensity_node cs W x₀
      _ = ∏ i : Fin cs.length, ∫ y₀, W x₀ y₀ * (cs[i]).treeDensity W y₀ ∂μ :=
          (prod_fin_getElem cs (fun c ↦ ∫ y₀, W x₀ y₀ * c.treeDensity W y₀ ∂μ)).symm
      _ = ∏ i : Fin cs.length, ∫ zᵢ : (cs[i]).Vertex → Ω, childIntegrand i zᵢ
              ∂(Measure.pi fun _ ↦ μ) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hmp := TauCeti.measurePreserving_piSplitAt (fun _ : (cs[i]).Vertex ↦ μ) (cs[i]).root
          let eSplit := MeasurableEquiv.piSplitAt (cs[i]).root (fun _ : (cs[i]).Vertex ↦ Ω)
          let g : Ω × ({w : (cs[i]).Vertex // w ≠ (cs[i]).root} → Ω) → ℝ := fun p ↦
            W x₀ p.1 * ∏ e ∈ (cs[i]).toGraph.edgeFinset, edgeFactor W (eSplit.symm p) e
          have hg_meas : Measurable g :=
            ((W.measurable.comp measurable_prodMk_left).comp measurable_fst).mul
              ((measurable_prod_edgeFactor _ _).comp eSplit.symm.measurable)
          have hg_int : Integrable g (μ.prod (Measure.pi fun _ ↦ μ)) := by
            refine (integrable_const (1 : ℝ)).mono' hg_meas.aestronglyMeasurable
              (ae_of_all _ fun p ↦ ?_)
            have hm := mul_mem_Icc_of_mem_Icc (W.mem_Icc x₀ p.1)
              ⟨homDensity_integrand_nonneg (cs[i]).toGraph W (eSplit.symm p),
                homDensity_integrand_le_one (cs[i]).toGraph W (eSplit.symm p)⟩
            rw [Real.norm_eq_abs, abs_of_nonneg hm.1]
            exact hm.2
          have hcomp : ∀ zᵢ : (cs[i]).Vertex → Ω, g (eSplit zᵢ) = childIntegrand i zᵢ := by
            intro zᵢ
            simp only [g, childIntegrand, MeasurableEquiv.symm_apply_apply]
            rw [show (eSplit zᵢ).1 = zᵢ (cs[i]).root by
              simp [eSplit, MeasurableEquiv.piSplitAt_apply]]
          simp_rw [← hcomp]
          rw [hmp.integral_comp' g, integral_prod _ hg_int]
          refine integral_congr_ae (ae_of_all _ fun y₀ ↦ ?_)
          have heq_symm : ∀ z', eSplit.symm (y₀, z') =
              (Equiv.piSplitAt (cs[i]).root (fun _ : (cs[i]).Vertex ↦ Ω)).symm (y₀, z') :=
            fun z' ↦ congrArg (fun e ↦ e.symm (y₀, z'))
              (MeasurableEquiv.piSplitAt_toEquiv (cs[i]).root (fun _ : (cs[i]).Vertex ↦ Ω))
          simp only [g, ih i y₀, integral_const_mul, heq_symm]
      _ = ∫ z : ∀ i : Fin cs.length, (cs[i]).Vertex → Ω, ∏ i : Fin cs.length, childIntegrand i (z i)
            ∂(Measure.pi fun i : Fin cs.length ↦ Measure.pi fun _ : (cs[i]).Vertex ↦ μ) :=
          (@MeasureTheory.integral_fintype_prod_eq_prod ℝ (Fin cs.length) _ _
            (fun i : Fin cs.length ↦ (cs[i]).Vertex → Ω) childIntegrand
            (fun _ ↦ MeasurableSpace.pi)
            (fun i : Fin cs.length ↦ Measure.pi fun _ : (cs[i]).Vertex ↦ μ)
            (fun i ↦ MeasureTheory.Measure.pi.sigmaFinite _)).symm
      _ = ∫ y : {v : (RootedTree.node cs).Vertex // v ≠ .root cs} → Ω,
            ∏ e ∈ (RootedTree.node cs).toGraph.edgeFinset,
              edgeFactor W ((Equiv.piSplitAt (.root cs) (fun _ ↦ Ω)).symm (x₀, y)) e
            ∂(Measure.pi fun _ ↦ μ) := by
          have : ∀ i : Fin cs.length, SigmaFinite (Measure.pi fun _ : (cs[i]).Vertex ↦ μ) :=
            fun i ↦ MeasureTheory.Measure.pi.sigmaFinite _
          have heq_symm : ∀ y,
              (MeasurableEquiv.piSplitAt (Vertex.root cs) (fun _ ↦ Ω)).symm (x₀, y) =
                (Equiv.piSplitAt (Vertex.root cs) (fun _ ↦ Ω)).symm (x₀, y) :=
            fun y ↦ congrArg (fun e ↦ e.symm (x₀, y))
              (MeasurableEquiv.piSplitAt_toEquiv (Vertex.root cs) (fun _ ↦ Ω))
          simp_rw [childIntegrand, ← hsplit, heq_symm]
          rw [← hmpAll.symm.integral_comp']
  termination_by sizeOf T
  decreasing_by exact sizeOf_getElem_lt_node cs i

/-- Integrating a rooted tree density over the root variable yields the graphon homomorphism
density of the corresponding tree `T.toGraph`. -/
theorem integral_treeDensity_eq_homDensity (T : RootedTree) (W : Graphon Ω μ) :
    ∫ x, T.treeDensity W x ∂μ = homDensity T.toGraph W := by
  have hmp := TauCeti.measurePreserving_piSplitAt (fun _ : T.Vertex ↦ μ) T.root
  let eSplit := MeasurableEquiv.piSplitAt T.root (fun _ : T.Vertex ↦ Ω)
  let g : Ω × ({v : T.Vertex // v ≠ T.root} → Ω) → ℝ := fun p ↦
    ∏ e ∈ T.toGraph.edgeFinset, edgeFactor W (eSplit.symm p) e
  have hg_meas : Measurable g :=
    (measurable_prod_edgeFactor T.toGraph.edgeFinset fun _ ↦ W).comp eSplit.symm.measurable
  have hg_int : Integrable g (μ.prod (Measure.pi fun _ ↦ μ)) := by
    refine (integrable_const (1 : ℝ)).mono' hg_meas.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (homDensity_integrand_nonneg _ W _)]
    exact homDensity_integrand_le_one _ W _
  calc
    ∫ x, T.treeDensity W x ∂μ
        = ∫ x, ∫ y, g (x, y) ∂(Measure.pi fun _ ↦ μ) ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          have heq_symm : ∀ y, eSplit.symm (x, y) =
              (Equiv.piSplitAt T.root (fun _ : T.Vertex ↦ Ω)).symm (x, y) :=
            fun y ↦ congrArg (fun e ↦ e.symm (x, y))
              (MeasurableEquiv.piSplitAt_toEquiv T.root (fun _ : T.Vertex ↦ Ω))
          simpa only [g, heq_symm] using T.treeDensity_eq_integral W x
    _ = ∫ p, g p ∂(μ.prod (Measure.pi fun _ ↦ μ)) := (integral_prod _ hg_int).symm
    _ = ∫ z, g (eSplit z) ∂(Measure.pi fun _ ↦ μ) := (hmp.integral_comp' g).symm
    _ = homDensity T.toGraph W := by
        rw [homDensity_def]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        simp only [g, MeasurableEquiv.symm_apply_apply]

/-- Product-integral formula for joining two rooted trees along a single root-to-root edge. -/
theorem integral_prod_treeDensity_mul_eq_homDensity (cs₁ cs₂ : List RootedTree)
    (W : Graphon Ω μ) :
    ∫ p : Ω × Ω,
        (RootedTree.node cs₁).treeDensity W p.1 * W p.1 p.2 *
          (RootedTree.node cs₂).treeDensity W p.2 ∂(μ.prod μ) =
      homDensity (RootedTree.node ((RootedTree.node cs₂) :: cs₁)).toGraph W := by
  let F : Ω × Ω → ℝ := fun p ↦
    (RootedTree.node cs₁).treeDensity W p.1 * W p.1 p.2 * (RootedTree.node cs₂).treeDensity W p.2
  have hF_meas : Measurable F :=
    (((measurable_treeDensity (.node cs₁) W).comp measurable_fst).mul W.measurable).mul
      ((measurable_treeDensity (.node cs₂) W).comp measurable_snd)
  have hF_int : Integrable F (μ.prod μ) := by
    refine (integrable_const (1 : ℝ)).mono' hF_meas.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    have hm1 := mul_mem_Icc_of_mem_Icc
      (treeDensity_mem_Icc (.node cs₁) W p.1) (W.mem_Icc p.1 p.2)
    have hm2 := mul_mem_Icc_of_mem_Icc hm1 (treeDensity_mem_Icc (.node cs₂) W p.2)
    rw [Real.norm_eq_abs, abs_of_nonneg hm2.1]
    exact hm2.2
  calc
    ∫ p : Ω × Ω, F p ∂(μ.prod μ)
        = ∫ x, ∫ y, F (x, y) ∂μ ∂μ := integral_prod _ hF_int
    _ = ∫ x, (RootedTree.node ((RootedTree.node cs₂) :: cs₁)).treeDensity W x ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        rw [treeDensity_cons]
        have hmul : ∀ y, F (x, y) =
            (RootedTree.node cs₁).treeDensity W x *
              (W x y * (RootedTree.node cs₂).treeDensity W y) := fun y ↦ by
          dsimp only [F]
          ring
        simp_rw [hmul, integral_const_mul]
        ring
    _ = homDensity (RootedTree.node ((RootedTree.node cs₂) :: cs₁)).toGraph W :=
        integral_treeDensity_eq_homDensity _ W

end TreeDensity

end RootedTree

end DenseGraphLimits

namespace TauCeti.DenseGraphLimits

open _root_.DenseGraphLimits

section TreeProfile

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The **tree profile** of a point `x : Ω` in a graphon `W`, mapping each syntactic rooted tree
`T` to its rooted tree density `T.treeDensity W x ∈ [0, 1]`. -/
def Graphon.treeProfile (W : Graphon Ω μ) (x : Ω) : RootedTree → I :=
  fun T ↦ ⟨T.treeDensity W x, T.treeDensity_mem_Icc W x⟩

/-- Definitional unfolding of `Graphon.treeProfile`. -/
theorem Graphon.treeProfile_def (W : Graphon Ω μ) (x : Ω) :
    W.treeProfile x = fun T ↦ ⟨T.treeDensity W x, T.treeDensity_mem_Icc W x⟩ := by rfl

@[simp]
theorem Graphon.treeProfile_apply (W : Graphon Ω μ) (x : Ω) (T : RootedTree) :
    (W.treeProfile x T : ℝ) = T.treeDensity W x := by rfl

/-- The tree profile map `W.treeProfile : Ω → (RootedTree → I)` is measurable. -/
theorem Graphon.measurable_treeProfile (W : Graphon Ω μ) : Measurable W.treeProfile :=
  measurable_pi_iff.mpr fun T ↦ (T.measurable_treeDensity W).subtype_mk

/-- The **tree profile law** of a graphon `W`: the pushforward of `μ` along `W.treeProfile` to a
Borel probability measure on the compact Polish space `RootedTree → I`. -/
def Graphon.treeProfileLaw (W : Graphon Ω μ) : Measure (RootedTree → I) :=
  μ.map W.treeProfile

/-- Definitional unfolding of `Graphon.treeProfileLaw`. -/
theorem Graphon.treeProfileLaw_def (W : Graphon Ω μ) :
    W.treeProfileLaw = μ.map W.treeProfile := by rfl

/-- The tree profile law of any graphon is a Borel probability measure on `RootedTree → I`. -/
instance Graphon.instIsProbabilityMeasureTreeProfileLaw (W : Graphon Ω μ) :
    IsProbabilityMeasure W.treeProfileLaw :=
  ⟨by rw [Graphon.treeProfileLaw_def, Measure.map_apply W.measurable_treeProfile .univ]; simp⟩

end TreeProfile

end TauCeti.DenseGraphLimits

namespace DenseGraphLimits

open TauCeti.DenseGraphLimits

section TreeProfileLawEq

open BoundedContinuousFunction

private def treeCoordBCF (T : RootedTree) : (RootedTree → I) →ᵇ ℝ :=
  mkOfBound ⟨fun φ ↦ (φ T : ℝ), continuous_subtypeVal.comp (continuous_apply T)⟩ 1 fun φ ψ ↦
    Real.dist_le_of_mem_Icc_01 (φ T).property (ψ T).property

private theorem treeCoordBCF_apply (T : RootedTree) (φ : RootedTree → I) :
    treeCoordBCF T φ = (φ T : ℝ) := by rfl

private theorem integral_listProd_treeProfileLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : Graphon Ω μ) (ts : List RootedTree) :
    ∫ φ, (ts.map fun T ↦ (φ T : ℝ)).prod ∂W.treeProfileLaw =
      homDensity (RootedTree.merge ts).toGraph W := by
  have hmeas : Measurable (fun φ : RootedTree → I ↦ (ts.map fun T ↦ (φ T : ℝ)).prod) := by
    induction ts with
    | nil => simp [measurable_const]
    | cons T ts ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (continuous_subtypeVal.comp (continuous_apply T)).measurable.mul ih
  rw [Graphon.treeProfileLaw_def, integral_map W.measurable_treeProfile.aemeasurable
    hmeas.aestronglyMeasurable]
  have heq : (fun x ↦ (ts.map fun T ↦ (W.treeProfile x T : ℝ)).prod) =
      (RootedTree.merge ts).treeDensity W := by
    funext x
    simp_rw [Graphon.treeProfile_apply]
    exact (RootedTree.treeDensity_merge ts W x).symm
  rw [heq]
  exact RootedTree.integral_treeDensity_eq_homDensity (RootedTree.merge ts) W

/-- **Equality of tree profile laws.** Fractionally isomorphic graphons induce the exact same
pushforward probability measure on `RootedTree → I`. -/
theorem treeProfileLaw_eq_of_areFractionallyIsomorphic
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂} (h : AreFractionallyIsomorphic U W) :
    U.treeProfileLaw = W.treeProfileLaw := by
  let S : Submonoid ((RootedTree → I) →ᵇ ℝ) := Submonoid.closure (Set.range treeCoordBCF)
  refine TauCeti.MeasureTheory.ext_of_forall_mem_submonoid_integral_eq_of_polish (S := S) ?_ ?_
  · intro φ₁ φ₂ hne
    obtain ⟨T, hT⟩ := Function.ne_iff.mp hne
    refine ⟨treeCoordBCF T, Submonoid.subset_closure ⟨T, rfl⟩, ?_⟩
    simpa [treeCoordBCF_apply] using Subtype.coe_injective.ne hT
  · intro g hg
    have hrep : ∃ ts : List RootedTree, ∀ φ, g φ = (ts.map fun T ↦ (φ T : ℝ)).prod := by
      induction hg using Submonoid.closure_induction with
      | mem f hf =>
        obtain ⟨T, rfl⟩ := hf
        exact ⟨[T], fun φ ↦ by simp [treeCoordBCF_apply]⟩
      | one => exact ⟨[], fun _ ↦ by simp⟩
      | mul a b _ _ ha hb =>
        obtain ⟨ts₁, hts₁⟩ := ha
        obtain ⟨ts₂, hts₂⟩ := hb
        exact ⟨ts₁ ++ ts₂, fun φ ↦ by simp [hts₁ φ, hts₂ φ]⟩
    obtain ⟨ts, hts⟩ := hrep
    simp_rw [hts, integral_listProd_treeProfileLaw]
    exact h.homDensity_toGraph_eq (RootedTree.merge ts)

end TreeProfileLawEq

/-! ### Regular Tree Moments and Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- In an everywhere `c`-regular graphon, the rooted tree density of any `T : RootedTree` equals
`c ^ T.numEdges` at every point. -/
theorem RootedTree.treeDensity_of_forall_integral_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : Graphon Ω μ) {c : ℝ} (hdeg : ∀ x, ∫ y, W x y ∂μ = c)
    (T : RootedTree) (x : Ω) :
    T.treeDensity W x = c ^ T.numEdges := by
  match T with
  | .node [] => simp
  | .node (c' :: cs) =>
    have ih1 : ∀ y, c'.treeDensity W y = c ^ c'.numEdges :=
      treeDensity_of_forall_integral_eq W hdeg c'
    have ih2 : (RootedTree.node cs).treeDensity W x = c ^ (RootedTree.node cs).numEdges :=
      treeDensity_of_forall_integral_eq W hdeg (.node cs) x
    rw [RootedTree.treeDensity_cons, ih2, RootedTree.numEdges_node_cons]
    simp_rw [ih1, integral_mul_const, hdeg x]
    ring

/-- Every tree homomorphism density in an everywhere `c`-regular graphon equals `c ^ e(F)`. -/
theorem homDensity_fin_isTree_of_forall_integral_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : Graphon Ω μ) {c : ℝ}
    (hdeg : ∀ x, ∫ y, W x y ∂μ = c) :
    ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
      F.IsTree → homDensity F W = c ^ F.edgeFinset.card := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F _ hF
    have hpos : 0 < n := by
      have : Nonempty (Fin n) := hF.connected.nonempty
      simpa using Fintype.card_pos (α := Fin n)
    rcases le_or_gt n 1 with hn1 | hn2
    · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn1
      have hbot : F = ⊥ := by
        ext a b
        simp only [bot_adj, iff_false]
        intro hadj
        exact F.ne_of_adj hadj (Subsingleton.elim a b)
      have hed : F.edgeFinset = ∅ := by
        ext e
        induction e using Sym2.ind
        simp [hbot]
      rw [hed, Finset.card_empty, pow_zero, homDensity_def, hed]
      simp
    · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn2
      obtain ⟨v, hv⟩ := hF.exists_vert_degree_one_of_nontrivial
      obtain ⟨u, hadj_vu, hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
      have huv : u ≠ v := (F.ne_of_adj hadj_vu).symm
      let F' : SimpleGraph {w : Fin n // w ≠ v} := F.induce {v}ᶜ
      have hF' : F'.IsTree :=
        ⟨hF.connected.induce_compl_singleton_of_degree_eq_one hv, hF.isAcyclic.induce {v}ᶜ⟩
      have hcardS : Fintype.card {w : Fin n // w ≠ v} < n := by
        calc
          Fintype.card {w : Fin n // w ≠ v} < Fintype.card (Fin n) :=
            Fintype.card_subtype_lt (x := v) (by simp)
          _ = n := Fintype.card_fin n
      let eS : {w : Fin n // w ≠ v} ≃ Fin (Fintype.card {w : Fin n // w ≠ v}) :=
        Fintype.equivFin _
      let φ := isoMapEquiv F' eS
      have hF'' : (F'.map eS.toEmbedding).IsTree := φ.isTree_iff.mp hF'
      have hih : homDensity F' W = c ^ F'.edgeFinset.card := by
        rw [← homDensity_eq_of_iso φ W,
          ih (Fintype.card {w : Fin n // w ≠ v}) hcardS (F'.map eS.toEmbedding) hF'']
        congr 1
        rw [SimpleGraph.edgeFinset_map, Finset.card_map]
      let ι : Sym2 {w : Fin n // w ≠ v} ↪ Sym2 (Fin n) :=
        ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.coe_injective⟩
      have hnotMem : s(v, u) ∉ F'.edgeFinset.map ι := by
        simp only [Finset.mem_map, not_exists, not_and]
        intro e' _ heq
        have hvin : v ∈ ι e' := heq ▸ by simp
        dsimp only [ι, Function.Embedding.coeFn_mk] at hvin
        rw [Sym2.mem_map] at hvin
        obtain ⟨w, _, hw⟩ := hvin
        exact w.property hw
      have hedge_eq : F.edgeFinset = insert s(v, u) (F'.edgeFinset.map ι) := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
            Finset.mem_map, ι, Function.Embedding.coeFn_mk]
          constructor
          · intro hab
            by_cases ha : a = v
            · subst ha
              left
              have hb : b = u := hu b hab
              subst hb
              rfl
            · by_cases hb : b = v
              · subst hb
                left
                have ha' : a = u := hu a hab.symm
                subst ha'
                exact Sym2.eq_swap
              · right
                refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩
          · rintro (heq | ⟨e', he', heq⟩)
            · have h1 : (a = v ∧ b = u) ∨ (a = u ∧ b = v) := by
                simpa [Sym2.eq_iff] using heq
              rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hadj_vu
              · exact hadj_vu.symm
            · induction e' using Sym2.ind with
              | _ a' b' =>
                simp only [Sym2.map_mk, Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact he'
                · exact he'.symm
      have hcard_edge : F.edgeFinset.card = F'.edgeFinset.card + 1 := by
        rw [hedge_eq, Finset.card_insert_of_notMem hnotMem, Finset.card_map]
      let hmp := TauCeti.measurePreserving_piSplitAt (fun _ : Fin n ↦ μ) v
      let g : Ω × ({w : Fin n // w ≠ v} → Ω) → ℝ := fun p ↦
        W p.1 (p.2 ⟨u, huv⟩) *
          ∏ e' ∈ F'.edgeFinset, edgeFactor W p.2 e'
      have hg_meas : Measurable g :=
        (W.measurable.comp (measurable_fst.prodMk
          ((measurable_pi_apply (⟨u, huv⟩ : {w : Fin n // w ≠ v})).comp measurable_snd))).mul
          ((measurable_prod_edgeFactor F'.edgeFinset fun _ ↦ W).comp measurable_snd)
      have hg_int : Integrable g (μ.prod (Measure.pi fun _ : {w : Fin n // w ≠ v} ↦ μ)) := by
        refine (integrable_const (1 : ℝ)).mono' hg_meas.aestronglyMeasurable
          (ae_of_all _ fun p ↦ ?_)
        have h0 : 0 ≤ g p := mul_nonneg (W.nonneg _ _) (homDensity_integrand_nonneg F' W _)
        have h1 : g p ≤ 1 :=
          (mul_le_of_le_one_left (homDensity_integrand_nonneg F' W _) (W.le_one _ _)).trans
            (homDensity_integrand_le_one F' W _)
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        exact h1
      have hprod_eq : ∀ z : Fin n → Ω,
          (∏ e ∈ F.edgeFinset, edgeFactor W z e) =
            g (MeasurableEquiv.piSplitAt v (fun _ : Fin n ↦ Ω) z) := by
        intro z
        rw [hedge_eq, Finset.prod_insert hnotMem, Finset.prod_map]
        simp only [g, ι, Function.Embedding.coeFn_mk, edgeFactor_mk,
          MeasurableEquiv.piSplitAt_apply]
        simp_rw [edgeFactor_map]
        rfl
      rw [homDensity_def]
      simp_rw [hprod_eq]
      rw [hmp.integral_comp' g, integral_prod_symm _ hg_int]
      have hinner : ∀ z' : {w : Fin n // w ≠ v} → Ω,
          (∫ x : Ω, g (x, z') ∂μ) =
            c * ∏ e' ∈ F'.edgeFinset, edgeFactor W z' e' := by
        intro z'
        simp only [g, integral_mul_const]
        have hsymm : (fun x : Ω ↦ W x (z' ⟨u, huv⟩)) = fun x : Ω ↦ W (z' ⟨u, huv⟩) x :=
          funext fun x ↦ W.symm x _
        rw [hsymm, hdeg (z' ⟨u, huv⟩)]
      simp_rw [hinner, integral_const_mul]
      rw [← homDensity_def F' W, hih, hcard_edge, pow_succ']

private theorem integral_const_graphon {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (p : I) (x : Ω) :
    ∫ y, Graphon.const μ p x y ∂μ = (p : ℝ) := by
  simp [Graphon.const_apply]

private theorem integral_finiteGraphGraphon_top_two (x : I) :
    ∫ y, finiteGraphGraphon (⊤ : SimpleGraph (Fin 2)) x y ∂volume = 1 / 2 := by
  have hfn : (fun y : I ↦ finiteGraphGraphon (⊤ : SimpleGraph (Fin 2)) x y) =
      fun y : I ↦ finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))
        (TauCeti.unitInterval.cellFin 2 x) (TauCeti.unitInterval.cellFin 2 y) := by
    funext y
    rw [finiteGraphGraphon_eq_comap, Graphon.comap_apply]
  rw [hfn]
  have hmp : MeasurePreserving (TauCeti.unitInterval.cellFin 2)
      (volume : Measure I) (ProbabilityTheory.uniformOn Set.univ) :=
    TauCeti.unitInterval.measurePreserving_cellFin
  have hint : Integrable (fun j : Fin 2 ↦
      finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2)) (TauCeti.unitInterval.cellFin 2 x) j)
      (ProbabilityTheory.uniformOn Set.univ) := Integrable.of_finite
  rw [← integral_map hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hint.aestronglyMeasurable), hmp.map_eq,
    integral_fintype Integrable.of_finite]
  have hpt : ∀ j : Fin 2, (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))).real {j} =
      1 / 2 := by
    intro j
    simp [measureReal_def, ProbabilityTheory.uniformOn_univ, ENNReal.toReal_inv]
  simp_rw [hpt, smul_eq_mul, finiteGraphGraphonOnFin_apply]
  rw [Fin.sum_univ_two]
  by_cases h0 : TauCeti.unitInterval.cellFin 2 x = 0
  · simp [h0]
  · have h1 : TauCeti.unitInterval.cellFin 2 x = 1 := by
      ext
      have hlt := (TauCeti.unitInterval.cellFin 2 x).isLt
      have hne : (TauCeti.unitInterval.cellFin 2 x).val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
      omega
    simp [h1]

/-- **Positive separation witness (tree moments vs cut distance).** The constant `1/2` graphon and
the bipartite finite-graph graphon `W_{K₂}` are fractionally isomorphic (both are `1/2`-regular, so
every finite tree `F` has density `(1/2)^{e(F)}` in both). -/
theorem areFractionallyIsomorphic_const_half_finiteGraphGraphon_top_two :
    AreFractionallyIsomorphic
      (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩)
      (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))) := by
  intro n F _ hF
  rw [homDensity_fin_isTree_of_forall_integral_eq _ (integral_const_graphon _) n F hF,
    homDensity_fin_isTree_of_forall_integral_eq _ integral_finiteGraphGraphon_top_two n F hF]

/-- The constant `1/2` graphon and `W_{K₂}` induce the exact same tree profile law. -/
theorem treeProfileLaw_const_half_eq_finiteGraphGraphon_top_two :
    (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩).treeProfileLaw =
      (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))).treeProfileLaw :=
  treeProfileLaw_eq_of_areFractionallyIsomorphic
    areFractionallyIsomorphic_const_half_finiteGraphGraphon_top_two

/-- **Fractional isomorphism does not imply weak isomorphism.** The constant `1/2` graphon and
`W_{K₂}` are fractionally isomorphic yet lie at cut distance `1/8`. -/
theorem cutDist_const_half_finiteGraphGraphon_top_two :
    cutDist
      (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩)
      (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))) = 1 / 8 := by
  have hconst :
      Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩ =
        Graphon.const (volume : Measure I) ⟨2⁻¹, by norm_num, by norm_num⟩ := by
    congr 1
    exact Subtype.ext (by norm_num)
  rw [hconst, finiteGraphGraphon_eq_comap (⊤ : SimpleGraph (Fin 2)),
    cutDist_comap_right _ _ TauCeti.unitInterval.measurePreserving_cellFin, cutDist_comm,
    cutDist_finiteGraphGraphonOnFin_top_two_const_half]

/-- The constant `1/2` graphon and `W_{K₂}` are strictly separated in cut distance
(`cutDist > 0`). -/
theorem cutDist_const_half_finiteGraphGraphon_top_two_pos :
    0 < cutDist
      (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩)
      (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))) := by
  rw [cutDist_const_half_finiteGraphGraphon_top_two]
  norm_num

/-- **Negative witness for fractional isomorphism.** The constant `0` and constant `1/2` graphons
are not fractionally isomorphic, being separated by the two-vertex tree `K₂`. -/
theorem not_areFractionallyIsomorphic_const_zero_half :
    ¬ AreFractionallyIsomorphic
      (Graphon.const (volume : Measure I) 0)
      (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩) := by
  intro h
  have hk2 : (⊤ : SimpleGraph (Fin 2)).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨SimpleGraph.connected_top, ?_⟩
    have hcard : Nat.card (⊤ : SimpleGraph (Fin 2)).edgeSet = 1 := by
      rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
      decide
    rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fin]
  have heq := h 2 (⊤ : SimpleGraph (Fin 2)) hk2
  have he : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  rw [homDensity_const, homDensity_const, he] at heq
  norm_num at heq

end Witnesses

end DenseGraphLimits
