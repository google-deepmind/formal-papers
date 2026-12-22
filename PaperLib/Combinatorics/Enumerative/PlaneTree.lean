/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.WellQuasiOrder.Kruskal
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Rooted Plane Trees, Preorder Traversals, and Catalan Enumeration

This module develops the enumerative combinatorics of finite ordered rooted trees (rooted plane
trees), represented on the canonical carrier `Order.RoseTree α`:

1. **Decidable equality, preorder traversal, and underlying shape**: constructive `DecidableEq` on
   `Order.RoseTree α`, depth-first preorder label traversal `PaperLib.Order.RoseTree.preorder`, and
   underlying unlabeled plane tree shape `PaperLib.Order.RoseTree.shape`, together with length,
   head, first-child entry, naturality, membership, and shape-invariance identities.
2. **Shape–preorder reconstruction equivalence**: uniqueness of a labeled plane tree from its
   underlying shape and preorder word (`PaperLib.Order.RoseTree.eq_of_shape_eq_of_preorder_eq`),
   recursive label filling (`PaperLib.Order.RoseTree.fillLabelsForest`,
   `PaperLib.Order.RoseTree.fillLabels`), and the exact product equivalence
   `PaperLib.Order.RoseTree.equivShapeProdPreorder` identifying size-`m` `α`-labeled plane trees
   with pairs of a size-`m` unlabeled shape and a length-`m` word over `α`.
3. **First-child / right-sibling rotation and Catalan enumeration**: the classical rotation
   bijections `PaperLib.Order.RoseTree.forestEquivBinaryTree` and
   `PaperLib.Order.RoseTree.equivBinaryTree` onto `BinaryTree Unit`, internal-node size transfer,
   `Fintype` instances on fixed-size labeled and unlabeled plane trees, Catalan enumeration
   `PaperLib.Order.RoseTree.card_unit_size_succ` (Stanley, *Catalan Numbers*, Theorem 1.5.1) and
   finite-alphabet enumeration `PaperLib.Order.RoseTree.card_size_succ`, and small-size evaluations
   for $n \in \{0, 1, 2, 3\}$ together with explicit separation of the two size-$3$ unlabeled
   plane trees.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Order.RoseTree.decEqForest`, `PaperLib.Order.RoseTree.instDecidableEq`: constructive
  decidable equality on ordered forests and `Order.RoseTree α` for `[DecidableEq α]`.
- `PaperLib.Order.RoseTree.preorder`, `PaperLib.Order.RoseTree.shape`: depth-first preorder
  vertex traversal and underlying unlabeled plane tree shape.
- `PaperLib.Order.RoseTree.fillLabelsForest`, `PaperLib.Order.RoseTree.fillLabels`,
  `PaperLib.Order.RoseTree.equivShapeProdPreorder`: recursive label filling and product
  decomposition equivalence between size-`m` `α`-labeled plane trees and `(shape, preorder)` pairs.
- `PaperLib.Order.RoseTree.forestToBinaryTree`, `PaperLib.Order.RoseTree.binaryTreeToForest`,
  `PaperLib.Order.RoseTree.forestEquivBinaryTree`, `PaperLib.Order.RoseTree.equivBinaryTree`,
  `PaperLib.Order.RoseTree.equivTreesOfNumNodesEq`: first-child / right-sibling rotation
  equivalences with `BinaryTree Unit` and restriction to fixed node counts.
- `PaperLib.Order.RoseTree.instIsEmptySizeZero`, `PaperLib.Order.RoseTree.fintypeUnitSizeSucc`,
  `PaperLib.Order.RoseTree.instFintypeSize`, `PaperLib.Order.RoseTree.instFiniteSize`: emptiness
  at size `0` and finiteness instances on fixed-size labeled and unlabeled plane trees.

## Main results

- `PaperLib.Order.RoseTree.length_preorder`, `PaperLib.Order.RoseTree.preorder_map`,
  `PaperLib.Order.RoseTree.mem_preorder_iff`, `PaperLib.Order.RoseTree.size_shape`,
  `PaperLib.Order.RoseTree.shape_map`, `PaperLib.Order.RoseTree.shape_unit`: structural identities
  for preorder traversals and underlying shapes.
- `PaperLib.Order.RoseTree.eq_of_shape_eq_of_preorder_eq`,
  `PaperLib.Order.RoseTree.preorder_fillLabels`,
  `PaperLib.Order.RoseTree.fillLabels_shape_preorder`: shape–preorder uniqueness and
  reconstruction identities.
- `PaperLib.Order.RoseTree.numNodes_forestEquivBinaryTree`,
  `PaperLib.Order.RoseTree.numNodes_equivBinaryTree_add_one`: node-count preservation under
  first-child / right-sibling rotation.
- `PaperLib.Order.RoseTree.card_unit_size_succ`, `PaperLib.Order.RoseTree.card_size_zero`,
  `PaperLib.Order.RoseTree.card_size_succ`: Catalan enumeration of unlabeled rooted plane trees and
  finite-alphabet labeled plane trees.
- `PaperLib.Order.RoseTree.card_unit_size_one`, `PaperLib.Order.RoseTree.card_unit_size_two`,
  `PaperLib.Order.RoseTree.card_unit_size_three`, `PaperLib.Order.RoseTree.card_unit_size_four`,
  `PaperLib.Order.RoseTree.node_chain_three_ne_cherry`: small-size evaluations and explicit
  separation of the two size-`3` unlabeled plane trees.

## References

* R. P. Stanley, *Catalan Numbers*, Cambridge University Press, 2015, Theorem 1.5.1,
  `doi:10.1017/cbo9781139871495`.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  `doi:10.1017/cbo9780511801655`.
* G. N. Raney, *Functional composition patterns and power series reversion*, Transactions of the
  American Mathematical Society 94 (1960), 441–451, `doi:10.1090/s0002-9947-1960-0114765-9`.
* C. Krattenthaler, *Permutations with restricted patterns and Dyck paths*, Advances in Applied
  Mathematics 27 (2001), 510–530, `doi:10.1006/aama.2001.0747`.
* Luz Grisales, Antoine Labelle, Rodrigo Posada, Stoyan Dimitrov, *Digraphs with exactly one
  Eulerian tour*, arXiv:2104.10734 (2021) (source licensed under CC BY 4.0).

## Tags

rooted plane tree, rose tree, preorder traversal, Catalan number, binary tree rotation
-/

public section

open scoped BinaryTree

namespace PaperLib.Order.RoseTree

open _root_.Order (RoseTree)
open _root_.Order.RoseTree

/-! ### Decidable equality on `Order.RoseTree` -/

section DecidableEq

/-- Decision procedure for equality of ordered forests `List (Order.RoseTree α)` when `α` has
decidable equality. -/
@[expose]
def decEqForest {α : Type*} [DecidableEq α] :
    (cs₁ cs₂ : List (RoseTree α)) → Decidable (cs₁ = cs₂)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun h ↦ nomatch h)
  | _ :: _, [] => isFalse (fun h ↦ nomatch h)
  | .node a₁ kids₁ :: sibs₁, .node a₂ kids₂ :: sibs₂ =>
    if ha : a₁ = a₂ then
      match decEqForest kids₁ kids₂, decEqForest sibs₁ sibs₂ with
      | isTrue hk, isTrue hs => isTrue (by rw [ha, hk, hs])
      | isFalse hk, _ => isFalse (fun h ↦ hk (by injection h with ht _; injection ht))
      | _, isFalse hs => isFalse (fun h ↦ hs (by injection h))
    else isFalse (fun h ↦ ha (by injection h with ht _; injection ht))
termination_by cs₁ => (cs₁.map size).sum
decreasing_by all_goals simp only [List.map_cons, List.sum_cons, size_node]; omega

/-- Equality of finite labeled rose trees is decidable whenever equality on the label type `α` is
decidable. -/
instance instDecidableEq {α : Type*} [DecidableEq α] : DecidableEq (RoseTree α)
  | .node a₁ cs₁, .node a₂ cs₂ =>
    if ha : a₁ = a₂ then
      match decEqForest cs₁ cs₂ with
      | isTrue hcs => isTrue (by rw [ha, hcs])
      | isFalse hcs => isFalse (fun h ↦ hcs (by injection h))
    else isFalse (fun h ↦ ha (by injection h))

end DecidableEq

/-! ### Preorder vertex traversal and underlying shape -/

section PreorderAndShape

variable {α β : Type*}

/-- Depth-first preorder vertex label list of a finite rose tree `t : Order.RoseTree α`, visiting
the root label followed from left to right by the preorder traversals of its immediate child
subtrees. -/
def preorder : RoseTree α → List α
  | .node a cs => a :: cs.flatMap preorder
termination_by t => t.size
decreasing_by exact size_lt_node_of_mem a ‹_›

/-- Constructor evaluation of `PaperLib.Order.RoseTree.preorder` on `RoseTree.node a cs`. -/
@[simp, grind =]
theorem preorder_node (a : α) (cs : List (RoseTree α)) :
    preorder (node a cs) = a :: cs.flatMap preorder := by rw [preorder]

/-- Definitional recurrence for `PaperLib.Order.RoseTree.preorder` in terms of `label` and
`children`. -/
theorem preorder_def (t : RoseTree α) :
    preorder t = t.label :: t.children.flatMap preorder := by cases t; exact preorder_node _ _

/-- The length of the preorder traversal of `t` equals its node count `t.size`. -/
@[simp, grind =]
theorem length_preorder (t : RoseTree α) : (preorder t).length = t.size := by
  induction t using induction_on with
  | node a cs ih =>
    rw [preorder_node, size_node, List.length_cons, List.length_flatMap, Nat.add_comm 1]
    exact congrArg (· + 1) (congrArg List.sum (List.map_congr_left ih))

/-- The preorder traversal of a finite rose tree is always nonempty. -/
@[simp, grind .]
theorem preorder_ne_nil (t : RoseTree α) : preorder t ≠ [] := by
  rw [preorder_def]; exact List.cons_ne_nil _ _

/-- The index-`0` entry of `preorder t` is `some t.label`. -/
@[simp, grind =]
theorem getElem?_zero_preorder (t : RoseTree α) : (preorder t)[0]? = some t.label := by
  rw [preorder_def]; rfl

/-- `List.head?` of `preorder t` equals `some t.label`. -/
@[simp, grind =]
theorem head?_preorder (t : RoseTree α) : (preorder t).head? = some t.label := by
  rw [preorder_def]; rfl

/-- `List.head` of `preorder t` equals the root label `t.label`. -/
@[simp, grind =]
theorem head_preorder (t : RoseTree α) (h : preorder t ≠ [] := preorder_ne_nil t) :
    (preorder t).head h = t.label := by cases t; simp

/-- When `t.children = c :: cs`, the second entry (index `1`) of `preorder t` is `some c.label`. -/
theorem getElem?_one_preorder_of_children_cons {t c : RoseTree α} {cs : List (RoseTree α)}
    (h : t.children = c :: cs) : (preorder t)[1]? = some c.label := by
  rw [preorder_def, h, List.flatMap_cons, preorder_def c]; rfl

/-- Preorder traversal commutes with `Order.RoseTree.map`. -/
@[simp, grind =]
theorem preorder_map (φ : α → β) (t : RoseTree α) :
    preorder (t.map φ) = (preorder t).map φ := by
  induction t using induction_on with
  | node a cs ih =>
    simp only [map_node, preorder_node, List.map_cons, List.flatMap_map, List.map_flatMap]
    exact congrArg (φ a :: ·) (List.flatMap_congr ih)

/-- A label `x` appears in `preorder t` if and only if `x` is the root label `t.label` or `x`
appears in `preorder c` for some immediate child `c ∈ t.children`. -/
theorem mem_preorder_iff {x : α} {t : RoseTree α} :
    x ∈ preorder t ↔ x = t.label ∨ ∃ c ∈ t.children, x ∈ preorder c := by
  rw [preorder_def, List.mem_cons, List.mem_flatMap]

/-- Underlying unlabeled plane tree shape of `t : Order.RoseTree α`, obtained by replacing every
vertex label with `() : Unit`. -/
@[expose]
def shape (t : RoseTree α) : RoseTree Unit := t.map (fun _ ↦ ())

/-- Definitional unfolding of `PaperLib.Order.RoseTree.shape` as `t.map (fun _ ↦ ())`. -/
theorem shape_def (t : RoseTree α) : shape t = t.map (fun _ ↦ ()) := rfl

/-- Constructor unfolding of `PaperLib.Order.RoseTree.shape` on `RoseTree.node a cs`. -/
theorem shape_node (a : α) (cs : List (RoseTree α)) :
    shape (node a cs) = node () (cs.map shape) := map_node (fun _ ↦ ()) a cs

/-- Immediate children of `shape t` are the shapes of `t.children`. -/
theorem children_shape (t : RoseTree α) : (shape t).children = t.children.map shape :=
  children_map (fun _ ↦ ()) t

/-- Taking the underlying shape preserves the vertex count `Order.RoseTree.size`. -/
@[simp, grind =]
theorem size_shape (t : RoseTree α) : (shape t).size = t.size := size_map (fun _ ↦ ()) t

/-- Taking the underlying shape is invariant under `Order.RoseTree.map`. -/
@[simp, grind =]
theorem shape_map (φ : α → β) (t : RoseTree α) : shape (t.map φ) = shape t := by
  rw [shape_def, shape_def, map_map]

/-- On unlabeled plane trees `Order.RoseTree Unit`, `PaperLib.Order.RoseTree.shape` is the
identity. -/
@[simp, grind =]
theorem shape_unit (u : RoseTree Unit) : shape u = u := map_id u

end PreorderAndShape

/-! ### Shape–preorder uniqueness, label filling, and product decomposition -/

section ShapePreorderEquiv

variable {α : Type*}

private theorem eq_of_map_shape_eq_of_flatMap_preorder_eq :
    ∀ {cs₁ cs₂ : List (RoseTree α)},
      (∀ c₁ ∈ cs₁, ∀ c₂ : RoseTree α, shape c₁ = shape c₂ → preorder c₁ = preorder c₂ → c₁ = c₂) →
      cs₁.map shape = cs₂.map shape → cs₁.flatMap preorder = cs₂.flatMap preorder → cs₁ = cs₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hsh, _ => by simp at hsh
  | _ :: _, [], _, hsh, _ => by simp at hsh
  | c₁ :: rest₁, c₂ :: rest₂, ih, hsh, hpre => by
    simp only [List.map_cons, List.cons.injEq] at hsh
    simp only [List.flatMap_cons] at hpre
    have hlen : (preorder c₁).length = (preorder c₂).length := by
      rw [length_preorder, length_preorder, ← size_shape c₁, ← size_shape c₂, hsh.1]
    obtain ⟨hpre₁, hpre₂⟩ := List.append_inj hpre hlen
    rw [ih c₁ List.mem_cons_self c₂ hsh.1 hpre₁,
      eq_of_map_shape_eq_of_flatMap_preorder_eq
        (fun x hx ↦ ih x (List.mem_cons_of_mem c₁ hx)) hsh.2 hpre₂]

/-- Two labeled rose trees with the same underlying shape and the same preorder label list are
equal. -/
theorem eq_of_shape_eq_of_preorder_eq {t₁ t₂ : RoseTree α}
    (hsh : shape t₁ = shape t₂) (hpre : preorder t₁ = preorder t₂) : t₁ = t₂ := by
  induction t₁ using induction_on generalizing t₂ with
  | node a₁ cs₁ ih =>
    cases t₂ with | node a₂ cs₂ =>
      rw [shape_node, shape_node, ext_iff] at hsh
      simp only [preorder_node, List.cons.injEq] at hpre
      rw [hpre.1, eq_of_map_shape_eq_of_flatMap_preorder_eq ih hsh.2 hpre.2]

/-- Recursively fill an ordered forest `cs : List (Order.RoseTree Unit)` of unlabeled plane trees in
preorder using the first `(cs.map size).sum` entries of `ls : List α`. -/
def fillLabelsForest :
    (cs : List (RoseTree Unit)) → (ls : List α) → (cs.map size).sum ≤ ls.length → List (RoseTree α)
  | [], _, _ => []
  | .node () kids :: sibs, a :: rest, hl =>
    have hkids : (kids.map size).sum ≤ rest.length := by
      simp only [List.map_cons, List.sum_cons, size_node, List.length_cons] at hl; omega
    have hsibs : (sibs.map size).sum ≤ (rest.drop (kids.map size).sum).length := by
      simp only [List.map_cons, List.sum_cons, size_node, List.length_cons,
        List.length_drop] at hl ⊢; omega
    node a (fillLabelsForest kids rest hkids) ::
      fillLabelsForest sibs (rest.drop (kids.map size).sum) hsibs
  | .node () _ :: _, [], hl => absurd hl (by simp [size_node])
termination_by cs => (cs.map size).sum
decreasing_by all_goals simp only [List.map_cons, List.sum_cons, size_node]; omega

/-- Recursively fill the vertices of an unlabeled plane tree `u : Order.RoseTree Unit` in preorder
using the first `u.size` entries of `ls : List α`. -/
def fillLabels : (u : RoseTree Unit) → (ls : List α) → u.size ≤ ls.length → RoseTree α
  | .node () cs, a :: rest, hl =>
    node a (fillLabelsForest cs rest (by simp only [size_node, List.length_cons] at hl; omega))
  | .node () _, [], hl => absurd hl (by simp [size_node])

/-- Root-and-forest unfolding of `PaperLib.Order.RoseTree.fillLabels` on `node () cs` and
`a :: rest`. -/
theorem fillLabels_def (cs : List (RoseTree Unit)) (a : α) (rest : List α)
    (hl : (node () cs).size ≤ (a :: rest).length) :
    fillLabels (node () cs) (a :: rest) hl =
      node a (fillLabelsForest cs rest
        (by simp only [size_node, List.length_cons] at hl; omega)) := by rw [fillLabels]

/-- Filling an empty forest yields `[]`. -/
@[simp, grind =]
theorem fillLabelsForest_nil (ls : List α)
    (hl : (([] : List (RoseTree Unit)).map size).sum ≤ ls.length) :
    fillLabelsForest [] ls hl = [] := by rw [fillLabelsForest]

private theorem fillLabelsForest_congr {cs : List (RoseTree Unit)} {l₁ l₂ : List α}
    (hl : l₁ = l₂) (h₁ : (cs.map size).sum ≤ l₁.length) (h₂ : (cs.map size).sum ≤ l₂.length) :
    fillLabelsForest cs l₁ h₁ = fillLabelsForest cs l₂ h₂ := by subst hl; rfl

/-- Filling a nonempty forest `u :: us` fills `u` from `ls` and `us` from `ls.drop u.size`. -/
@[simp, grind =]
theorem fillLabelsForest_cons (u : RoseTree Unit) (us : List (RoseTree Unit)) (ls : List α)
    (hl : ((u :: us).map size).sum ≤ ls.length) :
    fillLabelsForest (u :: us) ls hl =
      fillLabels u ls (by simp only [List.map_cons, List.sum_cons] at hl; omega) ::
        fillLabelsForest us (ls.drop u.size)
          (by simp only [List.map_cons, List.sum_cons, List.length_drop] at hl ⊢; omega) := by
  cases u with | node lbl kids =>
    cases lbl; rcases ls with _ | ⟨a, rest⟩
    · exact absurd hl (by simp [size_node])
    · rw [fillLabelsForest, fillLabels]; dsimp only; congr 1
      exact fillLabelsForest_congr (by rw [size_node, Nat.add_comm 1, List.drop_succ_cons]) _ _

/-- Mapping `shape` across `fillLabelsForest cs ls hl` recovers `cs`. -/
@[simp, grind =]
theorem map_shape_fillLabelsForest :
    (cs : List (RoseTree Unit)) → (ls : List α) → (hl : (cs.map size).sum ≤ ls.length) →
      (fillLabelsForest cs ls hl).map shape = cs
  | [], _, hl => by rw [fillLabelsForest_nil, List.map_nil]
  | .node () kids :: sibs, a :: rest, hl => by
    rw [fillLabelsForest, List.map_cons, shape_node,
      map_shape_fillLabelsForest kids, map_shape_fillLabelsForest sibs]
  | .node () _ :: _, [], hl => absurd hl (by simp [size_node])
termination_by cs => (cs.map size).sum
decreasing_by all_goals simp only [List.map_cons, List.sum_cons, size_node]; omega

/-- Filling labels into an unlabeled plane tree `u` recovers `u` as the underlying shape. -/
@[simp, grind =]
theorem shape_fillLabels (u : RoseTree Unit) (ls : List α) (hl : u.size ≤ ls.length) :
    shape (fillLabels u ls hl) = u := by
  cases u with | node lbl cs =>
    cases lbl; rcases ls with _ | ⟨a, rest⟩
    · exact absurd hl (by simp [size_node])
    · rw [fillLabels_def, shape_node, map_shape_fillLabelsForest]

/-- Filling labels into `u` preserves the vertex count `u.size`. -/
@[simp, grind =]
theorem size_fillLabels (u : RoseTree Unit) (ls : List α) (hl : u.size ≤ ls.length) :
    (fillLabels u ls hl).size = u.size := by rw [← size_shape, shape_fillLabels]

/-- Concatenating `preorder` across `fillLabelsForest cs ls hl` gives `ls.take (cs.map size).sum`.
-/
@[simp, grind =]
theorem flatMap_preorder_fillLabelsForest :
    (cs : List (RoseTree Unit)) → (ls : List α) → (hl : (cs.map size).sum ≤ ls.length) →
      (fillLabelsForest cs ls hl).flatMap preorder = ls.take (cs.map size).sum
  | [], _, hl => by
    rw [fillLabelsForest_nil, List.flatMap_nil, List.map_nil, List.sum_nil, List.take_zero]
  | .node () kids :: sibs, a :: rest, hl => by
    rw [fillLabelsForest, List.flatMap_cons, preorder_node,
      flatMap_preorder_fillLabelsForest kids, flatMap_preorder_fillLabelsForest sibs,
      List.map_cons, List.sum_cons, size_node, Nat.add_assoc, Nat.add_comm 1,
      List.take_succ_cons, List.cons_append, List.take_add]
  | .node () _ :: _, [], hl => absurd hl (by simp [size_node])
termination_by cs => (cs.map size).sum
decreasing_by all_goals simp only [List.map_cons, List.sum_cons, size_node]; omega

/-- The preorder traversal of `fillLabels u ls hl` is the prefix `ls.take u.size`. -/
@[simp, grind =]
theorem preorder_fillLabels (u : RoseTree Unit) (ls : List α) (hl : u.size ≤ ls.length) :
    preorder (fillLabels u ls hl) = ls.take u.size := by
  cases u with | node lbl cs =>
    cases lbl; rcases ls with _ | ⟨a, rest⟩
    · exact absurd hl (by simp [size_node])
    · rw [fillLabels_def, preorder_node, flatMap_preorder_fillLabelsForest, size_node,
        Nat.add_comm 1, List.take_succ_cons]

/-- When `ls.length = u.size`, the preorder traversal of `fillLabels u ls _` equals `ls`. -/
theorem preorder_fillLabels_of_length_eq {u : RoseTree Unit} {ls : List α}
    (hl : ls.length = u.size) :
    preorder (fillLabels u ls (Nat.le_of_eq hl.symm)) = ls := by
  rw [preorder_fillLabels, ← hl, List.take_length]

/-- Reconstructing a labeled tree `t` by filling `preorder t` into `shape t` recovers `t`. -/
@[simp, grind =]
theorem fillLabels_shape_preorder (t : RoseTree α)
    (hl : (shape t).size ≤ (preorder t).length := by simp) :
    fillLabels (shape t) (preorder t) hl = t := by
  refine eq_of_shape_eq_of_preorder_eq (shape_fillLabels _ _ _) ?_
  rw [preorder_fillLabels, size_shape, ← length_preorder, List.take_length]

/-- Equivalence between `α`-labeled rooted plane trees of size `m` and pairs consisting of an
unlabeled plane tree shape of size `m` together with a preorder label list of length `m`. -/
@[expose]
def equivShapeProdPreorder (α : Type*) (m : ℕ) :
    { t : RoseTree α // t.size = m } ≃
      { u : RoseTree Unit // u.size = m } × { ls : List α // ls.length = m } where
  toFun t :=
    (⟨shape t.val, by rw [size_shape, t.property]⟩,
     ⟨preorder t.val, by rw [length_preorder, t.property]⟩)
  invFun p :=
    ⟨fillLabels p.1.val p.2.val (by rw [p.1.property, p.2.property]),
      by rw [size_fillLabels, p.1.property]⟩
  left_inv t := Subtype.ext (fillLabels_shape_preorder t.val _)
  right_inv p := Prod.ext (Subtype.ext (shape_fillLabels _ _ _))
    (Subtype.ext (preorder_fillLabels_of_length_eq (p.2.property.trans p.1.property.symm)))

/-- First component of `equivShapeProdPreorder α m t` is `shape t.val`. -/
@[simp, grind =]
theorem equivShapeProdPreorder_fst_coe (α : Type*) (m : ℕ)
    (t : { t : RoseTree α // t.size = m }) :
    (equivShapeProdPreorder α m t).1.val = shape t.val := rfl

/-- Second component of `equivShapeProdPreorder α m t` is `preorder t.val`. -/
@[simp, grind =]
theorem equivShapeProdPreorder_snd_coe (α : Type*) (m : ℕ)
    (t : { t : RoseTree α // t.size = m }) :
    (equivShapeProdPreorder α m t).2.val = preorder t.val := rfl

/-- Underlying labeled tree reconstructed by `(equivShapeProdPreorder α m).symm`. -/
theorem equivShapeProdPreorder_symm_coe (α : Type*) (m : ℕ)
    (u : { u : RoseTree Unit // u.size = m }) (ls : { ls : List α // ls.length = m }) :
    ((equivShapeProdPreorder α m).symm (u, ls)).val =
      fillLabels u.val ls.val (by rw [u.property, ls.property]) := rfl

/-- Underlying shape of the tree reconstructed by `(equivShapeProdPreorder α m).symm p`. -/
@[simp, grind =]
theorem shape_equivShapeProdPreorder_symm (α : Type*) (m : ℕ)
    (p : { u : RoseTree Unit // u.size = m } × { ls : List α // ls.length = m }) :
    shape ((equivShapeProdPreorder α m).symm p).val = p.1.val := shape_fillLabels _ _ _

/-- Preorder label list of the tree reconstructed by `(equivShapeProdPreorder α m).symm p`. -/
@[simp, grind =]
theorem preorder_equivShapeProdPreorder_symm (α : Type*) (m : ℕ)
    (p : { u : RoseTree Unit // u.size = m } × { ls : List α // ls.length = m }) :
    preorder ((equivShapeProdPreorder α m).symm p).val = p.2.val :=
  preorder_fillLabels_of_length_eq (p.2.property.trans p.1.property.symm)

end ShapePreorderEquiv

/-! ### First-child / right-sibling bijection with `BinaryTree Unit` and Catalan enumeration -/

section BinaryTreeAndCatalan

/-- Recursive map rotating an ordered forest of unlabeled plane trees `List (Order.RoseTree Unit)`
to a `BinaryTree Unit`. -/
def forestToBinaryTree : List (RoseTree Unit) → BinaryTree Unit
  | [] => .nil
  | .node () kids :: sibs => forestToBinaryTree kids △ forestToBinaryTree sibs
termination_by cs => (cs.map size).sum
decreasing_by all_goals simp only [List.map_cons, List.sum_cons, size_node]; omega

/-- Inverse rotation map sending a `BinaryTree Unit` to an ordered forest of unlabeled plane trees.
-/
@[expose]
def binaryTreeToForest : BinaryTree Unit → List (RoseTree Unit)
  | .nil => []
  | .node () l r => node () (binaryTreeToForest l) :: binaryTreeToForest r

/-- Rotating an unlabeled plane forest to a binary tree and back recovers the forest. -/
theorem binaryTreeToForest_forestToBinaryTree :
    ∀ cs : List (RoseTree Unit), binaryTreeToForest (forestToBinaryTree cs) = cs
  | [] => by rw [forestToBinaryTree, binaryTreeToForest]
  | .node () kids :: sibs => by
    rw [forestToBinaryTree, binaryTreeToForest,
      binaryTreeToForest_forestToBinaryTree kids, binaryTreeToForest_forestToBinaryTree sibs]
termination_by cs => (cs.map size).sum
decreasing_by all_goals simp only [List.map_cons, List.sum_cons, size_node]; omega

/-- Converting a binary tree to an unlabeled plane forest and rotating back recovers the binary
tree. -/
theorem forestToBinaryTree_binaryTreeToForest (b : BinaryTree Unit) :
    forestToBinaryTree (binaryTreeToForest b) = b := by
  induction b using BinaryTree.unitRecOn with
  | base => rw [binaryTreeToForest, forestToBinaryTree]
  | ind l r ihl ihr => rw [binaryTreeToForest, forestToBinaryTree, ihl, ihr]

/-- First-child / right-sibling rotation equivalence between ordered forests of unlabeled plane
trees `List (Order.RoseTree Unit)` and unlabeled binary trees `BinaryTree Unit`, sending `[]` to
`BinaryTree.nil` and `node () kids :: sibs` to
`forestEquivBinaryTree kids △ forestEquivBinaryTree sibs`. -/
@[expose]
def forestEquivBinaryTree : List (RoseTree Unit) ≃ BinaryTree Unit where
  toFun := forestToBinaryTree
  invFun := binaryTreeToForest
  left_inv := binaryTreeToForest_forestToBinaryTree
  right_inv := forestToBinaryTree_binaryTreeToForest

/-- `forestEquivBinaryTree` sends the empty forest `[]` to `BinaryTree.nil`. -/
@[simp, grind =]
theorem forestEquivBinaryTree_nil : forestEquivBinaryTree [] = .nil := by
  change forestToBinaryTree [] = .nil; rw [forestToBinaryTree]

/-- `forestEquivBinaryTree` rotates `u :: sibs` to the binary node with left child
`forestEquivBinaryTree u.children` and right child `forestEquivBinaryTree sibs`. -/
@[simp, grind =]
theorem forestEquivBinaryTree_cons (u : RoseTree Unit) (sibs : List (RoseTree Unit)) :
    forestEquivBinaryTree (u :: sibs) =
      forestEquivBinaryTree u.children △ forestEquivBinaryTree sibs := by
  cases u with | node lbl kids =>
    cases lbl
    change forestToBinaryTree (node () kids :: sibs) =
      forestToBinaryTree kids △ forestToBinaryTree sibs
    rw [forestToBinaryTree]

/-- Constructor specialization of `PaperLib.Order.RoseTree.forestEquivBinaryTree` on
`node () kids :: sibs`. -/
theorem forestEquivBinaryTree_node_cons (kids sibs : List (RoseTree Unit)) :
    forestEquivBinaryTree (node () kids :: sibs) =
      forestEquivBinaryTree kids △ forestEquivBinaryTree sibs := by simp

/-- `forestEquivBinaryTree.symm` sends `BinaryTree.nil` to `[]`. -/
@[simp, grind =]
theorem forestEquivBinaryTree_symm_nil : forestEquivBinaryTree.symm .nil = [] := rfl

/-- `forestEquivBinaryTree.symm` sends `l △ r` to
`node () (forestEquivBinaryTree.symm l) :: forestEquivBinaryTree.symm r`. -/
@[simp, grind =]
theorem forestEquivBinaryTree_symm_node (l r : BinaryTree Unit) :
    forestEquivBinaryTree.symm (l △ r) =
      node () (forestEquivBinaryTree.symm l) :: forestEquivBinaryTree.symm r := rfl

/-- First-child / right-sibling forest rotation preserves total node count: the number of internal
nodes of `forestEquivBinaryTree cs` equals `(cs.map size).sum`. -/
@[simp, grind =]
theorem numNodes_forestEquivBinaryTree :
    ∀ cs : List (RoseTree Unit), (forestEquivBinaryTree cs).numNodes = (cs.map size).sum
  | [] => by simp
  | .node () kids :: sibs => by
    rw [forestEquivBinaryTree_node_cons, BinaryTree.numNodes,
      numNodes_forestEquivBinaryTree kids, numNodes_forestEquivBinaryTree sibs,
      List.map_cons, List.sum_cons, size_node]
    omega
termination_by cs => (cs.map size).sum
decreasing_by all_goals simp only [List.map_cons, List.sum_cons, size_node]; omega

/-- Total vertex count of `forestEquivBinaryTree.symm b` equals `b.numNodes`. -/
@[simp, grind =]
theorem sum_map_size_forestEquivBinaryTree_symm (b : BinaryTree Unit) :
    ((forestEquivBinaryTree.symm b).map size).sum = b.numNodes := by
  rw [← numNodes_forestEquivBinaryTree, forestEquivBinaryTree.apply_symm_apply]

/-- First-child / right-sibling rotation equivalence between unlabeled rooted plane trees
`Order.RoseTree Unit` and unlabeled binary trees `BinaryTree Unit`, sending `node () cs` to
`forestEquivBinaryTree cs`. -/
@[expose]
def equivBinaryTree : RoseTree Unit ≃ BinaryTree Unit where
  toFun u := forestEquivBinaryTree u.children
  invFun b := node () (forestEquivBinaryTree.symm b)
  left_inv u := by cases u with | node lbl cs => cases lbl; simp
  right_inv b := by simp

/-- Definitional unfolding of `PaperLib.Order.RoseTree.equivBinaryTree` in terms of `children`. -/
theorem equivBinaryTree_def (u : RoseTree Unit) :
    equivBinaryTree u = forestEquivBinaryTree u.children := rfl

/-- `equivBinaryTree` evaluates on `node () cs` to `forestEquivBinaryTree cs`. -/
@[simp, grind =]
theorem equivBinaryTree_node (cs : List (RoseTree Unit)) :
    equivBinaryTree (node () cs) = forestEquivBinaryTree cs := rfl

/-- `equivBinaryTree.symm` wraps `forestEquivBinaryTree.symm b` under a single unlabeled root. -/
@[simp, grind =]
theorem equivBinaryTree_symm_apply (b : BinaryTree Unit) :
    equivBinaryTree.symm b = node () (forestEquivBinaryTree.symm b) := rfl

/-- Immediate children of `equivBinaryTree.symm b` equal `forestEquivBinaryTree.symm b`. -/
@[simp, grind =]
theorem children_equivBinaryTree_symm (b : BinaryTree Unit) :
    (equivBinaryTree.symm b).children = forestEquivBinaryTree.symm b := rfl

/-- Rotating an unlabeled rooted plane tree `u` to a binary tree decreases the count by the single
stripped root: `(equivBinaryTree u).numNodes + 1 = u.size`. -/
theorem numNodes_equivBinaryTree_add_one (u : RoseTree Unit) :
    (equivBinaryTree u).numNodes + 1 = u.size := by
  cases u with | node _ cs =>
    rw [equivBinaryTree_node, numNodes_forestEquivBinaryTree, size_node, Nat.add_comm]

/-- Vertex count of `equivBinaryTree.symm b` equals `b.numNodes + 1`. -/
@[grind =]
theorem size_equivBinaryTree_symm (b : BinaryTree Unit) :
    (equivBinaryTree.symm b).size = b.numNodes + 1 := by
  rw [equivBinaryTree_symm_apply, size_node, sum_map_size_forestEquivBinaryTree_symm, Nat.add_comm]

/-- Equivalence between unlabeled rooted plane trees of size `n + 1` and the finite set
`BinaryTree.treesOfNumNodesEq n` of unlabeled binary trees with `n` internal nodes. -/
@[expose]
def equivTreesOfNumNodesEq (n : ℕ) :
    { u : RoseTree Unit // u.size = n + 1 } ≃ BinaryTree.treesOfNumNodesEq n where
  toFun u := ⟨equivBinaryTree u.val, BinaryTree.mem_treesOfNumNodesEq.mpr
    (by have := numNodes_equivBinaryTree_add_one u.val; omega)⟩
  invFun b := ⟨equivBinaryTree.symm b.val,
    by rw [size_equivBinaryTree_symm, BinaryTree.mem_treesOfNumNodesEq.mp b.property]⟩
  left_inv u := Subtype.ext (equivBinaryTree.symm_apply_apply u.val)
  right_inv b := Subtype.ext (equivBinaryTree.apply_symm_apply b.val)

/-- Coercion of `equivTreesOfNumNodesEq n u` to `BinaryTree Unit` is `equivBinaryTree u.val`. -/
@[simp, grind =]
theorem equivTreesOfNumNodesEq_coe (n : ℕ) (u : { u : RoseTree Unit // u.size = n + 1 }) :
    (equivTreesOfNumNodesEq n u : BinaryTree Unit) = equivBinaryTree u.val := rfl

/-- Underlying plane tree of `(equivTreesOfNumNodesEq n).symm b` is
`equivBinaryTree.symm b.val`. -/
@[simp, grind =]
theorem equivTreesOfNumNodesEq_symm_coe (n : ℕ) (b : BinaryTree.treesOfNumNodesEq n) :
    ((equivTreesOfNumNodesEq n).symm b).val = equivBinaryTree.symm b.val := rfl

/-- No finite rose tree has size `0`. -/
instance instIsEmptySizeZero {α : Type*} : IsEmpty { t : RoseTree α // t.size = 0 } :=
  ⟨fun t ↦ t.val.size_ne_zero t.property⟩

/-- Explicit `Fintype` structure on unlabeled rooted plane trees of size `n + 1`, transported from
`BinaryTree.treesOfNumNodesEq n` along `PaperLib.Order.RoseTree.equivTreesOfNumNodesEq`. -/
@[instance_reducible]
def fintypeUnitSizeSucc (n : ℕ) : Fintype { u : RoseTree Unit // u.size = n + 1 } :=
  Fintype.ofEquiv (BinaryTree.treesOfNumNodesEq n) (equivTreesOfNumNodesEq n).symm

/-- For every finite label type `α` and every `m : ℕ`, the subtype
`{ t : RoseTree α // t.size = m }` of `α`-labeled rooted plane trees of size `m` is finite (empty
for `m = 0`, and equivalent to `{ u : RoseTree Unit // u.size = n + 1 } × List.Vector α (n + 1)`
for `m = n + 1`). -/
instance instFintypeSize {α : Type*} [Fintype α] :
    (m : ℕ) → Fintype { t : RoseTree α // t.size = m }
  | 0 => Fintype.ofIsEmpty
  | n + 1 =>
    @Fintype.ofEquiv _ _
      (@instFintypeProd _ _ (fintypeUnitSizeSucc n) inferInstance)
      ((Equiv.prodCongr (Equiv.refl _)
          (Equiv.refl _ : List.Vector α (n + 1) ≃ { ls : List α // ls.length = n + 1 })).trans
        (equivShapeProdPreorder α (n + 1)).symm)

/-- For every `[Finite α]` and `m : ℕ`, `{ t : RoseTree α // t.size = m }` is `Finite`. -/
instance instFiniteSize {α : Type*} [Finite α] (m : ℕ) :
    Finite { t : RoseTree α // t.size = m } := by cases nonempty_fintype α; infer_instance

/-- **Catalan enumeration of unlabeled rooted plane trees** (Stanley, *Catalan Numbers*): the
number of unlabeled rooted plane trees on `n + 1` vertices equals the `n`-th Catalan number
`catalan n`. -/
theorem card_unit_size_succ (n : ℕ) :
    Fintype.card { u : RoseTree Unit // u.size = n + 1 } = catalan n := by
  rw [Fintype.card_congr (equivTreesOfNumNodesEq n), Fintype.card_coe,
    BinaryTree.treesOfNumNodesEq_card_eq_catalan]

/-- There are `0` rooted plane trees of size `0` over a finite label type `α`. -/
@[grind =]
theorem card_size_zero (α : Type*) [Fintype α] :
    Fintype.card { t : RoseTree α // t.size = 0 } = 0 := Fintype.card_eq_zero

/-- Over a finite label type `α`, the number of `α`-labeled rooted plane trees on `n + 1` vertices
is `catalan n * Fintype.card α ^ (n + 1)`. -/
theorem card_size_succ (α : Type*) [Fintype α] (n : ℕ) :
    Fintype.card { t : RoseTree α // t.size = n + 1 } =
      catalan n * Fintype.card α ^ (n + 1) := by
  let eVec : { ls : List α // ls.length = n + 1 } ≃ List.Vector α (n + 1) := Equiv.refl _
  rw [Fintype.card_congr ((equivShapeProdPreorder α (n + 1)).trans
      (Equiv.prodCongr (Equiv.refl _) eVec)),
    Fintype.card_prod, card_unit_size_succ, card_vector]

/-! ### Small-size evaluations and explicit size-`3` benchmark separation -/

/-- There is a unique unlabeled rooted plane tree on `1` vertex (`catalan 0 = 1`). -/
theorem card_unit_size_one : Fintype.card { u : RoseTree Unit // u.size = 1 } = 1 := by
  rw [card_unit_size_succ 0, catalan_zero]

/-- There is a unique unlabeled rooted plane tree on `2` vertices (`catalan 1 = 1`). -/
theorem card_unit_size_two : Fintype.card { u : RoseTree Unit // u.size = 2 } = 1 := by
  rw [card_unit_size_succ 1, catalan_one]

/-- There are `2` unlabeled rooted plane trees on `3` vertices (`catalan 2 = 2`). -/
theorem card_unit_size_three : Fintype.card { u : RoseTree Unit // u.size = 3 } = 2 := by
  rw [card_unit_size_succ 2, catalan_two]

/-- There are `5` unlabeled rooted plane trees on `4` vertices (`catalan 3 = 5`). -/
theorem card_unit_size_four : Fintype.card { u : RoseTree Unit // u.size = 4 } = 5 := by
  rw [card_unit_size_succ 3, catalan_three]

/-- Explicit benchmark separation at size `3`: the three-vertex chain
`node () [node () [node () []]]` and the two-leaf cherry `node () [node () [], node () []]` are
distinct unlabeled rooted plane trees. -/
theorem node_chain_three_ne_cherry :
    node () [node () [node () []]] ≠ node () [node () [], node () []] := by
  intro h; have hlen := congrArg (fun u ↦ u.children.length) h; simp at hlen

end BinaryTreeAndCatalan

end PaperLib.Order.RoseTree
