/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fintype.Pi

import Mathlib.Tactic.FinCases

/-!
# Layered Binary Decision Diagrams and Path Evaluation

Foundational theory of layered binary decision diagrams (`DecisionDiagram n`) of depth `n`,
root-to-terminal paths (`RTPath`), suffix subpaths (`SubpathFrom`), deterministic path evaluation,
exact and relaxed solution sets, node equivalence, reducedness (`IsReduced`), and diagram
isomorphisms (`DecisionDiagram.Iso`).

## Main definitions

- `PaperLib.Combinatorics.pathNode`, `PaperLib.Combinatorics.IsRawRTPath`: node sequence along an
  `n`-arc path and raw root-to-terminal path consistency.
- `PaperLib.Combinatorics.DecisionDiagram`: layered binary decision diagram of depth `n` with
  unique layer-`0` root, unique layer-`n` terminal, layer-incrementing arcs, unique outgoing
  `0`-arcs at non-terminal nodes, at most one outgoing `1`-arc per node, and path coverage of all
  nodes and arcs.
- `PaperLib.Combinatorics.DecisionDiagram.RTPath`,
  `PaperLib.Combinatorics.DecisionDiagram.RTPath.node`,
  `PaperLib.Combinatorics.DecisionDiagram.RTPath.eval`: root-to-terminal paths, layer tracking,
  and deterministic path evaluation.
- `PaperLib.Combinatorics.DecisionDiagram.solSet`,
  `PaperLib.Combinatorics.DecisionDiagram.solFinset`,
  `PaperLib.Combinatorics.DecisionDiagram.rtPathEquivSol`,
  `PaperLib.Combinatorics.DecisionDiagram.IsExactFor`,
  `PaperLib.Combinatorics.DecisionDiagram.IsRelaxedFor`: solution sets and exact/relaxed
  representations.
- `PaperLib.Combinatorics.DecisionDiagram.SubpathFrom`,
  `PaperLib.Combinatorics.DecisionDiagram.SubpathFrom.eval`,
  `PaperLib.Combinatorics.DecisionDiagram.AreEquivalentNodes`,
  `PaperLib.Combinatorics.DecisionDiagram.IsReduced`: suffix subpaths, node equivalence, and
  reduced diagrams.
- `PaperLib.Combinatorics.DecisionDiagram.Iso`, `PaperLib.Combinatorics.DecisionDiagram.Iso.symm`:
  diagram isomorphisms and their inverses.

## Main results

- `PaperLib.Combinatorics.DecisionDiagram.tail_ne_terminal`,
  `PaperLib.Combinatorics.DecisionDiagram.layer_tail_lt`,
  `PaperLib.Combinatorics.DecisionDiagram.arc_ext_of_tail_label`,
  `PaperLib.Combinatorics.DecisionDiagram.root_eq_terminal_of_zero`,
  `PaperLib.Combinatorics.DecisionDiagram.root_ne_terminal_of_pos`: core structural lemmas.
- `PaperLib.Combinatorics.DecisionDiagram.RTPath.eval_injective`,
  `PaperLib.Combinatorics.DecisionDiagram.SubpathFrom.eval_injective`: injectivity of path and
  subpath evaluation.
- `PaperLib.Combinatorics.DecisionDiagram.Iso.solSet_eq`,
  `PaperLib.Combinatorics.DecisionDiagram.Iso.isReduced_iff`: invariance of solution sets and
  reducedness under diagram isomorphisms.

## References

- D. Bergman, A. A. Cire, W.-J. van Hoeve, and J. N. Hooker, *Discrete Optimization with Decision
  Diagrams*, INFORMS J. Comput. **28**(1) (2016), 47–66, DOI: `10.1287/ijoc.2015.0648`.
- W.-J. van Hoeve, *Graph coloring with decision diagrams*, Math. Program. **192** (2021),
  631–674, DOI: `10.1007/s10107-021-01662-x`.
- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, John Wiley & Sons,
  1988, DOI: `10.1002/9781118627372`.
* Timo Brand, Stephan Held, *Fractional Chromatic Numbers from Exact Decision Diagrams*,
  arXiv:2411.03003 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics

section PathNodes

/-- Sequence of `n + 1` nodes visited along `arcs : Fin n → Arc` starting at `root` and following
`head`. -/
def pathNode {Node Arc : Type} {n : ℕ} (root : Node) (head : Arc → Node)
    (arcs : Fin n → Arc) : Fin (n + 1) → Node :=
  Fin.cases root (fun k ↦ head (arcs k))

/-- At index `0`, `pathNode` evaluates to `root`. -/
@[simp, grind =]
theorem pathNode_zero {Node Arc : Type} {n : ℕ} (root : Node) (head : Arc → Node)
    (arcs : Fin n → Arc) :
    pathNode root head arcs 0 = root := by
  rfl

/-- At index `k.succ`, `pathNode` evaluates to `head (arcs k)`. -/
@[simp, grind =]
theorem pathNode_succ {Node Arc : Type} {n : ℕ} (root : Node) (head : Arc → Node)
    (arcs : Fin n → Arc) (k : Fin n) :
    pathNode root head arcs k.succ = head (arcs k) := by
  rfl

/-- Predicate stating that `arcs : Fin n → Arc` forms a valid directed path from `root` to
`terminal` with respect to `tail` and `head`. -/
@[expose]
def IsRawRTPath {Node Arc : Type} (n : ℕ) (root terminal : Node) (tail head : Arc → Node)
    (arcs : Fin n → Arc) : Prop :=
  (∀ j : Fin n, tail (arcs j) = pathNode root head arcs j.castSucc) ∧
    pathNode root head arcs (Fin.last n) = terminal

/-- Definitional unfolding of `IsRawRTPath`. -/
theorem isRawRTPath_def {Node Arc : Type} (n : ℕ) (root terminal : Node)
    (tail head : Arc → Node) (arcs : Fin n → Arc) :
    IsRawRTPath n root terminal tail head arcs =
      ((∀ j : Fin n, tail (arcs j) = pathNode root head arcs j.castSucc) ∧
        pathNode root head arcs (Fin.last n) = terminal) :=
  rfl

private theorem isRawRTPath_one_iff {Node Arc : Type} (root terminal : Node)
    (tail head : Arc → Node) (arcs : Fin 1 → Arc) :
    IsRawRTPath 1 root terminal tail head arcs ↔
      tail (arcs 0) = root ∧ head (arcs 0) = terminal := by
  rw [isRawRTPath_def, Fin.forall_fin_one]
  rfl

private theorem isRawRTPath_two_iff {Node Arc : Type} (root terminal : Node)
    (tail head : Arc → Node) (arcs : Fin 2 → Arc) :
    IsRawRTPath 2 root terminal tail head arcs ↔
      tail (arcs 0) = root ∧ tail (arcs 1) = head (arcs 0) ∧ head (arcs 1) = terminal := by
  rw [isRawRTPath_def, Fin.forall_fin_two, and_assoc]
  rfl

end PathNodes

/-- A layered binary decision diagram of depth `n`, with finite node and arc sets, layer
assignments in `Fin (n + 1)`, unique root at layer `0`, unique terminal at layer `n`,
layer-incrementing arcs, deterministic `0`- and `1`-out-arcs, and full path coverage. -/
structure DecisionDiagram (n : ℕ) where
  /-- Type of vertices (nodes) in the diagram. -/
  Node : Type
  /-- Type of directed edges (arcs) in the diagram. -/
  Arc : Type
  /-- Finiteness witness for the node type. -/
  [fintypeNode : Fintype Node]
  /-- Decidable equality witness for the node type. -/
  [decEqNode : DecidableEq Node]
  /-- Finiteness witness for the arc type. -/
  [fintypeArc : Fintype Arc]
  /-- Decidable equality witness for the arc type. -/
  [decEqArc : DecidableEq Arc]
  /-- Layer index of each node in `{0, ..., n}`. -/
  layer : Node → Fin (n + 1)
  /-- Distinguished root node at layer `0`. -/
  root : Node
  /-- Distinguished terminal node at layer `n`. -/
  terminal : Node
  /-- Source node of each arc. -/
  tail : Arc → Node
  /-- Target node of each arc. -/
  head : Arc → Node
  /-- Boolean decision label (`false` or `true`) carried by each arc. -/
  label : Arc → Bool
  /-- The root lies at layer `0`. -/
  layer_root : layer root = 0
  /-- `root` is the unique node at layer `0`. -/
  eq_root_of_layer_zero : ∀ u : Node, layer u = 0 → u = root
  /-- The terminal lies at layer `n`. -/
  layer_terminal : layer terminal = Fin.last n
  /-- `terminal` is the unique node at layer `n`. -/
  eq_terminal_of_layer_last : ∀ u : Node, layer u = Fin.last n → u = terminal
  /-- Every arc advances the layer index by `1`. -/
  layer_head : ∀ a : Arc, (layer (head a)).val = (layer (tail a)).val + 1
  /-- Every non-terminal node has a unique outgoing `0`-arc. -/
  existsUnique_zero_arc : ∀ u : Node, u ≠ terminal → ∃! a : Arc, tail a = u ∧ label a = false
  /-- Every node has at most one outgoing `1`-arc. -/
  unique_one_arc : ∀ u : Node, ∀ a₁ a₂ : Arc,
    tail a₁ = u → label a₁ = true → tail a₂ = u → label a₂ = true → a₁ = a₂
  /-- Every node lies on at least one root-to-terminal path. -/
  node_on_path : ∀ u : Node, ∃ arcs : Fin n → Arc,
    IsRawRTPath n root terminal tail head arcs ∧ ∃ i : Fin (n + 1), pathNode root head arcs i = u
  /-- Every arc lies on at least one root-to-terminal path. -/
  arc_on_path : ∀ a : Arc, ∃ arcs : Fin n → Arc,
    IsRawRTPath n root terminal tail head arcs ∧ ∃ j : Fin n, arcs j = a

attribute [instance] DecisionDiagram.fintypeNode DecisionDiagram.decEqNode
  DecisionDiagram.fintypeArc DecisionDiagram.decEqArc

namespace DecisionDiagram

section CoreLemmas

/-- No arc in `D` has `D.terminal` as its tail. -/
theorem tail_ne_terminal {n : ℕ} (D : DecisionDiagram n) (a : D.Arc) :
    D.tail a ≠ D.terminal := by
  intro h
  have hhead := D.layer_head a
  have hlt := (D.layer (D.head a)).isLt
  rw [h, D.layer_terminal, Fin.val_last] at hhead
  omega

/-- The layer of the tail of any arc in `D` is strictly less than `n`. -/
theorem layer_tail_lt {n : ℕ} (D : DecisionDiagram n) (a : D.Arc) :
    (D.layer (D.tail a)).val < n := by
  have hhead := D.layer_head a
  have _hlt := (D.layer (D.head a)).isLt
  omega

/-- Two arcs in `D` with equal tails and equal labels are identical. -/
theorem arc_ext_of_tail_label {n : ℕ} (D : DecisionDiagram n) {a₁ a₂ : D.Arc}
    (ht : D.tail a₁ = D.tail a₂) (hl : D.label a₁ = D.label a₂) :
    a₁ = a₂ := by
  cases hb : D.label a₁ with
  | false =>
    obtain ⟨a, _, ha_uniq⟩ :=
      D.existsUnique_zero_arc (D.tail a₁) (D.tail_ne_terminal a₁)
    have h₁ : a₁ = a := ha_uniq a₁ ⟨rfl, hb⟩
    have h₂ : a₂ = a := ha_uniq a₂ ⟨ht.symm, hl.symm.trans hb⟩
    exact h₁.trans h₂.symm
  | true =>
    exact D.unique_one_arc (D.tail a₁) a₁ a₂ rfl hb ht.symm (hl.symm.trans hb)

/-- In a depth-`0` decision diagram, `root` and `terminal` coincide. -/
theorem root_eq_terminal_of_zero (D : DecisionDiagram 0) : D.root = D.terminal := by
  apply (D.eq_root_of_layer_zero D.terminal _).symm
  rw [D.layer_terminal]
  rfl

/-- In a decision diagram of positive depth `n > 0`, `root` is distinct from `terminal`. -/
theorem root_ne_terminal_of_pos {n : ℕ} (D : DecisionDiagram n) (hn : 0 < n) :
    D.root ≠ D.terminal := by
  intro h
  have hr : (D.layer D.root).val = 0 := by rw [D.layer_root]; rfl
  have ht : (D.layer D.terminal).val = n := by rw [D.layer_terminal, Fin.val_last]
  rw [h] at hr
  omega

end CoreLemmas

private theorem rawRTPath_arcs_eq_of_label_eq {n m : ℕ} (D : DecisionDiagram n) (u : D.Node)
    {arcs₁ arcs₂ : Fin m → D.Arc}
    (h₁ : IsRawRTPath m u D.terminal D.tail D.head arcs₁)
    (h₂ : IsRawRTPath m u D.terminal D.tail D.head arcs₂)
    (hl : ∀ j : Fin m, D.label (arcs₁ j) = D.label (arcs₂ j)) :
    arcs₁ = arcs₂ := by
  have hval : ∀ (k : ℕ) (hk : k < m), arcs₁ ⟨k, hk⟩ = arcs₂ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro h0
      let j₀ : Fin m := ⟨0, h0⟩
      have ht₁ : D.tail (arcs₁ j₀) = u := by simpa [j₀] using h₁.1 j₀
      have ht₂ : D.tail (arcs₂ j₀) = u := by simpa [j₀] using h₂.1 j₀
      exact D.arc_ext_of_tail_label (ht₁.trans ht₂.symm) (hl j₀)
    | succ k ih =>
      intro hk1
      have hk : k < m := Nat.lt_of_succ_lt hk1
      let j₁ : Fin m := ⟨k + 1, hk1⟩
      let j₀ : Fin m := ⟨k, hk⟩
      have hcast : j₁.castSucc = j₀.succ := Fin.ext rfl
      have ht₁ : D.tail (arcs₁ j₁) = D.head (arcs₁ j₀) := by
        rw [h₁.1 j₁, hcast, pathNode_succ]
      have ht₂ : D.tail (arcs₂ j₁) = D.head (arcs₂ j₀) := by
        rw [h₂.1 j₁, hcast, pathNode_succ]
      have hprev : arcs₁ j₀ = arcs₂ j₀ := ih hk
      exact D.arc_ext_of_tail_label (ht₁.trans (by rw [hprev, ht₂])) (hl j₁)
  funext j
  exact hval j.val j.isLt

section PathsAndSolutions

/-- A root-to-terminal path of length `n` in `D`. -/
@[ext]
structure RTPath {n : ℕ} (D : DecisionDiagram n) where
  /-- Sequence of `n` arcs traversed from `D.root` to `D.terminal`. -/
  arcs : Fin n → D.Arc
  /-- Path consistency from `D.root` to `D.terminal`. -/
  isRaw : IsRawRTPath n D.root D.terminal D.tail D.head arcs

instance instDecidableEqRTPath {n : ℕ} (D : DecisionDiagram n) : DecidableEq (D.RTPath) :=
  fun p q ↦ decidable_of_iff (p.arcs = q.arcs) RTPath.ext_iff.symm

instance instFintypeRTPath {n : ℕ} (D : DecisionDiagram n) : Fintype (D.RTPath) :=
  Fintype.ofEquiv
    { arcs : Fin n → D.Arc //
      (∀ j : Fin n, D.tail (arcs j) = pathNode D.root D.head arcs j.castSucc) ∧
        pathNode D.root D.head arcs (Fin.last n) = D.terminal }
    { toFun := fun s ↦ ⟨s.val, s.property⟩
      invFun := fun p ↦ ⟨p.arcs, p.isRaw⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

instance instMembershipArcRTPath {n : ℕ} {D : DecisionDiagram n} :
    Membership D.Arc D.RTPath where
  mem p a := ∃ j : Fin n, p.arcs j = a

/-- Membership of an arc in a root-to-terminal path. -/
@[grind =]
theorem mem_rtPath_iff {n : ℕ} {D : DecisionDiagram n} (a : D.Arc) (p : D.RTPath) :
    a ∈ p ↔ ∃ j : Fin n, p.arcs j = a :=
  Iff.rfl

namespace RTPath

/-- The `i`-th node along a root-to-terminal path `p`, for `i : Fin (n + 1)`. -/
def node {n : ℕ} {D : DecisionDiagram n} (p : D.RTPath) (i : Fin (n + 1)) : D.Node :=
  pathNode D.root D.head p.arcs i

/-- The initial node of `p` is `D.root`. -/
@[simp, grind =]
theorem node_zero {n : ℕ} {D : DecisionDiagram n} (p : D.RTPath) :
    p.node 0 = D.root := by
  rfl

/-- The `(j + 1)`-th node of `p` is the head of `p.arcs j`. -/
@[simp, grind =]
theorem node_succ {n : ℕ} {D : DecisionDiagram n} (p : D.RTPath) (j : Fin n) :
    p.node j.succ = D.head (p.arcs j) := by
  rfl

/-- The final node of `p` is `D.terminal`. -/
@[simp, grind =]
theorem node_last {n : ℕ} {D : DecisionDiagram n} (p : D.RTPath) :
    p.node (Fin.last n) = D.terminal :=
  p.isRaw.2

/-- The tail of the `j`-th arc of `p` is `p.node j.castSucc`. -/
@[simp, grind =]
theorem tail_arcs {n : ℕ} {D : DecisionDiagram n} (p : D.RTPath) (j : Fin n) :
    D.tail (p.arcs j) = p.node j.castSucc :=
  p.isRaw.1 j

/-- The `i`-th node along `p` lies in layer `i`. -/
@[simp, grind =]
theorem layer_node {n : ℕ} {D : DecisionDiagram n} (p : D.RTPath) (i : Fin (n + 1)) :
    D.layer (p.node i) = i := by
  induction i using Fin.induction with
  | zero => simp [D.layer_root]
  | succ j ih =>
    apply Fin.ext
    rw [p.node_succ, D.layer_head, p.tail_arcs, ih, Fin.val_castSucc, Fin.val_succ]

/-- The tail of the `j`-th arc of `p` lies in layer `j.castSucc`. -/
@[grind =]
theorem layer_tail_arcs {n : ℕ} {D : DecisionDiagram n} (p : D.RTPath) (j : Fin n) :
    D.layer (D.tail (p.arcs j)) = j.castSucc := by
  rw [p.tail_arcs, p.layer_node]

/-- The head of the `j`-th arc of `p` lies in layer `j.succ`. -/
theorem layer_head_arcs {n : ℕ} {D : DecisionDiagram n} (p : D.RTPath) (j : Fin n) :
    D.layer (D.head (p.arcs j)) = j.succ := by
  rw [← p.node_succ, p.layer_node]

/-- Each layer `j : Fin n` has a unique arc in `p` whose tail lies at layer `j.castSucc`. -/
theorem existsUnique_arc_at_layer {n : ℕ} {D : DecisionDiagram n} (p : D.RTPath) (j : Fin n) :
    ∃! a : D.Arc, a ∈ p ∧ D.layer (D.tail a) = j.castSucc := by
  refine ⟨p.arcs j, ⟨⟨j, rfl⟩, p.layer_tail_arcs j⟩, ?_⟩
  rintro a ⟨⟨k, rfl⟩, hk⟩
  rw [p.layer_tail_arcs k] at hk
  exact congrArg p.arcs (Fin.castSucc_inj.mp hk)

/-- The Boolean assignment `Fin n → Bool` determined by the arc labels along `p`. -/
def eval {n : ℕ} {D : DecisionDiagram n} (p : D.RTPath) : Fin n → Bool :=
  fun j ↦ D.label (p.arcs j)

/-- Characterization of `RTPath.eval` at coordinate `j : Fin n`. -/
@[simp, grind =]
theorem eval_apply {n : ℕ} {D : DecisionDiagram n} (p : D.RTPath) (j : Fin n) :
    p.eval j = D.label (p.arcs j) := by
  rfl

/-- Deterministic branching makes path evaluation injective on `D.RTPath`. -/
theorem eval_injective {n : ℕ} (D : DecisionDiagram n) :
    Function.Injective (RTPath.eval (D := D)) := by
  intro p₁ p₂ h
  exact RTPath.ext (rawRTPath_arcs_eq_of_label_eq D D.root p₁.isRaw p₂.isRaw
    (fun j ↦ congr_fun h j))

end RTPath

/-- The set of Boolean vectors `Fin n → Bool` realized by root-to-terminal paths in `D`. -/
def solSet {n : ℕ} (D : DecisionDiagram n) : Set (Fin n → Bool) :=
  Set.range (RTPath.eval (D := D))

/-- The finite set of Boolean vectors `Fin n → Bool` realized by root-to-terminal paths in `D`. -/
def solFinset {n : ℕ} (D : DecisionDiagram n) : Finset (Fin n → Bool) :=
  Finset.univ.image (RTPath.eval (D := D))

/-- Membership in `D.solFinset` coincides with membership in `D.solSet`. -/
@[simp, grind =]
theorem mem_solFinset_iff {n : ℕ} (D : DecisionDiagram n) (x : Fin n → Bool) :
    x ∈ D.solFinset ↔ x ∈ D.solSet := by
  simp [solFinset, solSet]

/-- Equivalence between root-to-terminal paths of `D` and elements of `D.solFinset`. -/
noncomputable def rtPathEquivSol {n : ℕ} (D : DecisionDiagram n) : D.RTPath ≃ D.solFinset :=
  Equiv.ofBijective
    (fun p : D.RTPath ↦ (⟨p.eval, (D.mem_solFinset_iff p.eval).mpr ⟨p, rfl⟩⟩ : D.solFinset))
    ⟨fun p₁ p₂ h ↦ RTPath.eval_injective D (congrArg Subtype.val h),
     fun ⟨x, hx⟩ ↦ by
       obtain ⟨p, hp⟩ := (D.mem_solFinset_iff x).mp hx
       exact ⟨p, Subtype.ext hp⟩⟩

/-- Applying `D.rtPathEquivSol` to a path yields its evaluation vector. -/
@[simp, grind =]
theorem rtPathEquivSol_apply {n : ℕ} (D : DecisionDiagram n) (p : D.RTPath) :
    (D.rtPathEquivSol p : Fin n → Bool) = p.eval := by
  rfl

/-- `D` is **exact** for `S : Set (Fin n → Bool)` when its solution set equals `S`. -/
def IsExactFor {n : ℕ} (D : DecisionDiagram n) (S : Set (Fin n → Bool)) : Prop :=
  D.solSet = S

/-- Definitional unfolding of `DecisionDiagram.IsExactFor`. -/
theorem isExactFor_def {n : ℕ} (D : DecisionDiagram n) (S : Set (Fin n → Bool)) :
    D.IsExactFor S = (D.solSet = S) := by
  rfl

/-- `D` is **relaxed** for `S : Set (Fin n → Bool)` when `S` is a subset of `D.solSet`. -/
def IsRelaxedFor {n : ℕ} (D : DecisionDiagram n) (S : Set (Fin n → Bool)) : Prop :=
  S ⊆ D.solSet

/-- Definitional unfolding of `DecisionDiagram.IsRelaxedFor`. -/
theorem isRelaxedFor_def {n : ℕ} (D : DecisionDiagram n) (S : Set (Fin n → Bool)) :
    D.IsRelaxedFor S = (S ⊆ D.solSet) := by
  rfl

/-- Every diagram exact for `S` is also relaxed for `S`. -/
theorem IsExactFor.isRelaxedFor {n : ℕ} {D : DecisionDiagram n} {S : Set (Fin n → Bool)}
    (h : D.IsExactFor S) : D.IsRelaxedFor S :=
  h.symm.subset

end PathsAndSolutions

section SubpathsAndIsomorphism

/-- A suffix path in `D` starting at `u : D.Node` and ending at `D.terminal`, having length
`n - (D.layer u).val`. -/
@[ext]
structure SubpathFrom {n : ℕ} (D : DecisionDiagram n) (u : D.Node) where
  /-- Sequence of arcs along the subpath from `u` to `D.terminal`. -/
  arcs : Fin (n - (D.layer u).val) → D.Arc
  /-- Path consistency from `u` to `D.terminal`. -/
  isRaw : IsRawRTPath (n - (D.layer u).val) u D.terminal D.tail D.head arcs

namespace SubpathFrom

/-- Suffix bit-vector of arc labels along a subpath from `u` to `D.terminal`. -/
def eval {n : ℕ} {D : DecisionDiagram n} {u : D.Node} (q : D.SubpathFrom u) :
    Fin (n - (D.layer u).val) → Bool :=
  fun j ↦ D.label (q.arcs j)

/-- Characterization of `SubpathFrom.eval` at coordinate `j`. -/
@[simp, grind =]
theorem eval_apply {n : ℕ} {D : DecisionDiagram n} {u : D.Node} (q : D.SubpathFrom u)
    (j : Fin (n - (D.layer u).val)) :
    q.eval j = D.label (q.arcs j) := by
  rfl

/-- Evaluation of subpaths from any fixed node `u` is injective. -/
theorem eval_injective {n : ℕ} (D : DecisionDiagram n) (u : D.Node) :
    Function.Injective (SubpathFrom.eval (D := D) (u := u)) := by
  intro q₁ q₂ h
  exact SubpathFrom.ext (rawRTPath_arcs_eq_of_label_eq D u q₁.isRaw q₂.isRaw
    (fun j ↦ congr_fun h j))

end SubpathFrom

/-- Two nodes `u` and `v` in `D` are **equivalent** if they lie in the same layer and induce the
same set of suffix bit-vectors to `D.terminal`. -/
def AreEquivalentNodes {n : ℕ} (D : DecisionDiagram n) (u v : D.Node) : Prop :=
  ∃ h : D.layer u = D.layer v,
    Set.range (SubpathFrom.eval (D := D) (u := u)) =
      (fun (f : Fin (n - (D.layer v).val) → Bool) (i : Fin (n - (D.layer u).val)) ↦
        f ⟨i.val, by rw [← h]; exact i.isLt⟩) ''
        Set.range (SubpathFrom.eval (D := D) (u := v))

/-- Definitional unfolding of `DecisionDiagram.AreEquivalentNodes`. -/
theorem areEquivalentNodes_def {n : ℕ} (D : DecisionDiagram n) (u v : D.Node) :
    D.AreEquivalentNodes u v =
      (∃ h : D.layer u = D.layer v,
        Set.range (SubpathFrom.eval (D := D) (u := u)) =
          (fun (f : Fin (n - (D.layer v).val) → Bool) (i : Fin (n - (D.layer u).val)) ↦
            f ⟨i.val, by rw [← h]; exact i.isLt⟩) ''
            Set.range (SubpathFrom.eval (D := D) (u := v))) := by
  rfl

/-- Elementwise characterization of `DecisionDiagram.AreEquivalentNodes`. -/
theorem areEquivalentNodes_iff {n : ℕ} (D : DecisionDiagram n) (u v : D.Node) :
    D.AreEquivalentNodes u v ↔
      ∃ h : D.layer u = D.layer v,
        (∀ q₁ : D.SubpathFrom u, ∃ q₂ : D.SubpathFrom v,
          ∀ i : Fin (n - (D.layer u).val),
            q₁.eval i = q₂.eval ⟨i.val, by rw [← h]; exact i.isLt⟩) ∧
        (∀ q₂ : D.SubpathFrom v, ∃ q₁ : D.SubpathFrom u,
          ∀ i : Fin (n - (D.layer u).val),
            q₁.eval i = q₂.eval ⟨i.val, by rw [← h]; exact i.isLt⟩) := by
  constructor
  · rintro ⟨h, hr⟩
    refine ⟨h, fun q₁ ↦ ?_, fun q₂ ↦ ?_⟩
    · have hmem : q₁.eval ∈ Set.range (SubpathFrom.eval (D := D) (u := u)) := ⟨q₁, rfl⟩
      rw [hr] at hmem
      obtain ⟨g, ⟨q₂, rfl⟩, hg⟩ := hmem
      exact ⟨q₂, fun i ↦ (congr_fun hg i).symm⟩
    · have hmem :
          (fun i : Fin (n - (D.layer u).val) ↦ q₂.eval ⟨i.val, by rw [← h]; exact i.isLt⟩) ∈
            Set.range (SubpathFrom.eval (D := D) (u := u)) := by
        rw [hr]
        exact ⟨q₂.eval, ⟨q₂, rfl⟩, rfl⟩
      obtain ⟨q₁, hq⟩ := hmem
      exact ⟨q₁, fun i ↦ congr_fun hq i⟩
  · rintro ⟨h, h₁, h₂⟩
    refine ⟨h, Set.ext fun x ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨q₁, rfl⟩
      obtain ⟨q₂, hq⟩ := h₁ q₁
      exact ⟨q₂.eval, ⟨q₂, rfl⟩, funext fun i ↦ (hq i).symm⟩
    · rintro ⟨g, ⟨q₂, rfl⟩, rfl⟩
      obtain ⟨q₁, hq⟩ := h₂ q₂
      exact ⟨q₁, funext hq⟩

/-- A decision diagram `D` is **reduced** if no two distinct nodes are equivalent. -/
def IsReduced {n : ℕ} (D : DecisionDiagram n) : Prop :=
  ∀ u v : D.Node, D.AreEquivalentNodes u v → u = v

/-- Definitional unfolding of `DecisionDiagram.IsReduced`. -/
theorem isReduced_def {n : ℕ} (D : DecisionDiagram n) :
    D.IsReduced = (∀ u v : D.Node, D.AreEquivalentNodes u v → u = v) := by
  rfl

/-- An isomorphism between two depth-`n` binary decision diagrams `D₁` and `D₂`, given by
bijections on nodes and arcs preserving layers, root, terminal, tails, heads, and labels. -/
@[ext]
structure Iso {n : ℕ} (D₁ D₂ : DecisionDiagram n) where
  /-- Bijection between the node types. -/
  nodeEquiv : D₁.Node ≃ D₂.Node
  /-- Bijection between the arc types. -/
  arcEquiv : D₁.Arc ≃ D₂.Arc
  /-- Preservation of node layers. -/
  layer_nodeEquiv : ∀ u : D₁.Node, D₂.layer (nodeEquiv u) = D₁.layer u
  /-- Preservation of the root node. -/
  nodeEquiv_root : nodeEquiv D₁.root = D₂.root
  /-- Preservation of the terminal node. -/
  nodeEquiv_terminal : nodeEquiv D₁.terminal = D₂.terminal
  /-- Preservation of arc tails. -/
  tail_arcEquiv : ∀ a : D₁.Arc, D₂.tail (arcEquiv a) = nodeEquiv (D₁.tail a)
  /-- Preservation of arc heads. -/
  head_arcEquiv : ∀ a : D₁.Arc, D₂.head (arcEquiv a) = nodeEquiv (D₁.head a)
  /-- Preservation of arc labels. -/
  label_arcEquiv : ∀ a : D₁.Arc, D₂.label (arcEquiv a) = D₁.label a

namespace Iso

/-- Inverse of a decision diagram isomorphism. -/
def symm {n : ℕ} {D₁ D₂ : DecisionDiagram n} (e : D₁.Iso D₂) : D₂.Iso D₁ where
  nodeEquiv := e.nodeEquiv.symm
  arcEquiv := e.arcEquiv.symm
  layer_nodeEquiv u := by
    rw [← e.layer_nodeEquiv (e.nodeEquiv.symm u), e.nodeEquiv.apply_symm_apply]
  nodeEquiv_root := by
    rw [← e.nodeEquiv_root, e.nodeEquiv.symm_apply_apply]
  nodeEquiv_terminal := by
    rw [← e.nodeEquiv_terminal, e.nodeEquiv.symm_apply_apply]
  tail_arcEquiv a := by
    apply e.nodeEquiv.injective
    rw [e.nodeEquiv.apply_symm_apply, ← e.tail_arcEquiv, e.arcEquiv.apply_symm_apply]
  head_arcEquiv a := by
    apply e.nodeEquiv.injective
    rw [e.nodeEquiv.apply_symm_apply, ← e.head_arcEquiv, e.arcEquiv.apply_symm_apply]
  label_arcEquiv a := by
    rw [← e.label_arcEquiv (e.arcEquiv.symm a), e.arcEquiv.apply_symm_apply]

private theorem pathNode_map {n m : ℕ} {D₁ D₂ : DecisionDiagram n} (e : D₁.Iso D₂)
    (u : D₁.Node) (arcs : Fin m → D₁.Arc) (i : Fin (m + 1)) :
    pathNode (e.nodeEquiv u) D₂.head (fun k ↦ e.arcEquiv (arcs k)) i =
      e.nodeEquiv (pathNode u D₁.head arcs i) := by
  induction i using Fin.cases with
  | zero => rfl
  | succ k => exact e.head_arcEquiv (arcs k)

private theorem isRawRTPath_map {n m : ℕ} {D₁ D₂ : DecisionDiagram n} (e : D₁.Iso D₂)
    {u : D₁.Node} {arcs : Fin m → D₁.Arc}
    (h : IsRawRTPath m u D₁.terminal D₁.tail D₁.head arcs) :
    IsRawRTPath m (e.nodeEquiv u) D₂.terminal D₂.tail D₂.head (fun k ↦ e.arcEquiv (arcs k)) := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [e.tail_arcEquiv, h.1 j, pathNode_map]
  · rw [pathNode_map, h.2, e.nodeEquiv_terminal]

private theorem isRawRTPath_cast {Node Arc : Type} {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (root terminal : Node) (tail head : Arc → Node) {arcs : Fin m₁ → Arc}
    (h : IsRawRTPath m₁ root terminal tail head arcs) :
    IsRawRTPath m₂ root terminal tail head (fun k ↦ arcs (Fin.cast hm.symm k)) := by
  subst hm
  exact h

private def mapRTPath {n : ℕ} {D₁ D₂ : DecisionDiagram n} (e : D₁.Iso D₂)
    (p : D₁.RTPath) : D₂.RTPath where
  arcs := fun j ↦ e.arcEquiv (p.arcs j)
  isRaw := by
    rw [← e.nodeEquiv_root]
    exact isRawRTPath_map e p.isRaw

private theorem solSet_subset {n : ℕ} {D₁ D₂ : DecisionDiagram n} (e : D₁.Iso D₂) :
    D₁.solSet ⊆ D₂.solSet := by
  rintro x ⟨p, rfl⟩
  refine ⟨e.mapRTPath p, funext fun j ↦ ?_⟩
  simp [mapRTPath, e.label_arcEquiv]

/-- Isomorphic decision diagrams have identical solution sets. -/
theorem solSet_eq {n : ℕ} {D₁ D₂ : DecisionDiagram n} (e : D₁.Iso D₂) :
    D₁.solSet = D₂.solSet :=
  Set.Subset.antisymm (solSet_subset e) (solSet_subset e.symm)

private def mapSubpath {n : ℕ} {D₁ D₂ : DecisionDiagram n} (e : D₁.Iso D₂)
    {u₁ : D₁.Node} {u₂ : D₂.Node} (hu : e.nodeEquiv u₁ = u₂)
    (q : D₁.SubpathFrom u₁) : D₂.SubpathFrom u₂ where
  arcs k := e.arcEquiv (q.arcs (Fin.cast (by rw [← hu, e.layer_nodeEquiv u₁]) k))
  isRaw := by
    subst hu
    exact isRawRTPath_cast (by rw [e.layer_nodeEquiv u₁])
      (e.nodeEquiv u₁) D₂.terminal D₂.tail D₂.head (isRawRTPath_map e q.isRaw)

private theorem mapSubpath_eval {n : ℕ} {D₁ D₂ : DecisionDiagram n} (e : D₁.Iso D₂)
    {u₁ : D₁.Node} {u₂ : D₂.Node} (hu : e.nodeEquiv u₁ = u₂)
    (q : D₁.SubpathFrom u₁) (k : Fin (n - (D₂.layer u₂).val)) :
    (e.mapSubpath hu q).eval k =
      q.eval (Fin.cast (by rw [← hu, e.layer_nodeEquiv u₁]) k) := by
  subst hu
  exact e.label_arcEquiv _

private theorem areEquivalentNodes_of {n : ℕ} {D₁ D₂ : DecisionDiagram n} (e : D₁.Iso D₂)
    {u₁ v₁ : D₁.Node} (heq : D₁.AreEquivalentNodes u₁ v₁) :
    D₂.AreEquivalentNodes (e.nodeEquiv u₁) (e.nodeEquiv v₁) := by
  obtain ⟨h, h₁, h₂⟩ := (D₁.areEquivalentNodes_iff u₁ v₁).mp heq
  have hlayer : D₂.layer (e.nodeEquiv u₁) = D₂.layer (e.nodeEquiv v₁) := by
    rw [e.layer_nodeEquiv, e.layer_nodeEquiv, h]
  refine (D₂.areEquivalentNodes_iff (e.nodeEquiv u₁) (e.nodeEquiv v₁)).mpr
    ⟨hlayer, fun q₁' ↦ ?_, fun q₂' ↦ ?_⟩
  · let q₁ := e.symm.mapSubpath (e.nodeEquiv.symm_apply_apply u₁) q₁'
    obtain ⟨q₂, hq⟩ := h₁ q₁
    refine ⟨e.mapSubpath rfl q₂, fun i ↦ ?_⟩
    let i₁ : Fin (n - (D₁.layer u₁).val) := Fin.cast (by rw [e.layer_nodeEquiv]) i
    have e₁ : q₁'.eval i = q₁.eval i₁ :=
      (e.symm.mapSubpath_eval (e.nodeEquiv.symm_apply_apply u₁) q₁' i₁).symm
    have e₂ : (e.mapSubpath rfl q₂).eval ⟨i.val, by rw [← hlayer]; exact i.isLt⟩ =
        q₂.eval ⟨i₁.val, by rw [← h]; exact i₁.isLt⟩ :=
      e.mapSubpath_eval rfl q₂ ⟨i.val, by rw [← hlayer]; exact i.isLt⟩
    exact e₁.trans ((hq i₁).trans e₂.symm)
  · let q₂ := e.symm.mapSubpath (e.nodeEquiv.symm_apply_apply v₁) q₂'
    obtain ⟨q₁, hq⟩ := h₂ q₂
    refine ⟨e.mapSubpath rfl q₁, fun i ↦ ?_⟩
    let i₁ : Fin (n - (D₁.layer u₁).val) := Fin.cast (by rw [e.layer_nodeEquiv]) i
    let j₁ : Fin (n - (D₁.layer v₁).val) := ⟨i₁.val, by rw [← h]; exact i₁.isLt⟩
    have e₁ : (e.mapSubpath rfl q₁).eval i = q₁.eval i₁ :=
      e.mapSubpath_eval rfl q₁ i
    have e₂ : q₂'.eval ⟨i.val, by rw [← hlayer]; exact i.isLt⟩ = q₂.eval j₁ :=
      (e.symm.mapSubpath_eval (e.nodeEquiv.symm_apply_apply v₁) q₂' j₁).symm
    exact e₁.trans ((hq i₁).trans e₂.symm)

private theorem isReduced_of_isReduced {n : ℕ} {D₁ D₂ : DecisionDiagram n} (e : D₁.Iso D₂)
    (h₁ : D₁.IsReduced) : D₂.IsReduced := by
  intro u₂ v₂ heq
  have h1eq : D₁.AreEquivalentNodes (e.nodeEquiv.symm u₂) (e.nodeEquiv.symm v₂) :=
    areEquivalentNodes_of e.symm heq
  exact e.nodeEquiv.symm.injective (h₁ _ _ h1eq)

/-- Isomorphic decision diagrams preserve reducedness. -/
theorem isReduced_iff {n : ℕ} {D₁ D₂ : DecisionDiagram n} (e : D₁.Iso D₂) :
    D₁.IsReduced ↔ D₂.IsReduced :=
  ⟨isReduced_of_isReduced e, isReduced_of_isReduced e.symm⟩

end Iso

end SubpathsAndIsomorphism

section Witnesses

/-- A concrete `4`-node, `5`-arc reduced binary decision diagram of depth `2` representing
`{f : Fin 2 → Bool | f 0 = true ∨ f 1 = false}`. -/
abbrev exampleReducedDiagram : DecisionDiagram 2 where
  Node := Fin 4
  Arc := Fin 5
  layer := fun | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2
  root := 0
  terminal := 3
  tail := fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 2
  head := fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 3 | 4 => 3
  label := fun | 0 => false | 1 => true | 2 => false | 3 => false | 4 => true
  layer_root := rfl
  eq_root_of_layer_zero := by decide
  layer_terminal := rfl
  eq_terminal_of_layer_last := by decide
  layer_head := by decide
  existsUnique_zero_arc := by dsimp only [ExistsUnique]; decide
  unique_one_arc := by decide
  node_on_path u := by
    fin_cases u
    · exact ⟨fun | 0 => 0 | 1 => 2, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩, 0, rfl⟩
    · exact ⟨fun | 0 => 0 | 1 => 2, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩, 1, rfl⟩
    · exact ⟨fun | 0 => 1 | 1 => 3, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩, 1, rfl⟩
    · exact ⟨fun | 0 => 0 | 1 => 2, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩, 2, rfl⟩
  arc_on_path a := by
    fin_cases a
    · exact ⟨fun | 0 => 0 | 1 => 2, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩, 0, rfl⟩
    · exact ⟨fun | 0 => 1 | 1 => 3, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩, 0, rfl⟩
    · exact ⟨fun | 0 => 0 | 1 => 2, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩, 1, rfl⟩
    · exact ⟨fun | 0 => 1 | 1 => 3, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩, 1, rfl⟩
    · exact ⟨fun | 0 => 1 | 1 => 4, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩, 1, rfl⟩

/-- `exampleReducedDiagram` is exact for `{f : Fin 2 → Bool | f 0 = true ∨ f 1 = false}`. -/
theorem exampleReducedDiagram_isExactFor :
    exampleReducedDiagram.IsExactFor {f : Fin 2 → Bool | f 0 = true ∨ f 1 = false} := by
  ext f
  simp only [DecisionDiagram.solSet, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, rfl⟩
    have ht0 : exampleReducedDiagram.tail (p.arcs 0) = 0 := p.tail_arcs 0
    have ht1 : exampleReducedDiagram.tail (p.arcs 1) =
        exampleReducedDiagram.head (p.arcs 0) := p.tail_arcs 1
    generalize ha0 : p.arcs 0 = a0 at ht0 ht1 ⊢
    generalize ha1 : p.arcs 1 = a1 at ht1 ⊢
    fin_cases a0 <;> fin_cases a1 <;> simp_all [RTPath.eval]
  · intro hf
    cases hf0 : f 0 <;> cases hf1 : f 1
    · refine ⟨⟨fun | 0 => 0 | 1 => 2, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩⟩, ?_⟩
      ext j; fin_cases j <;> simp [RTPath.eval, hf0, hf1]
    · simp_all
    · refine ⟨⟨fun | 0 => 1 | 1 => 3, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩⟩, ?_⟩
      ext j; fin_cases j <;> simp [RTPath.eval, hf0, hf1]
    · refine ⟨⟨fun | 0 => 1 | 1 => 4, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩⟩, ?_⟩
      ext j; fin_cases j <;> simp [RTPath.eval, hf0, hf1]

private theorem subpathFrom_depth1_arc {D : DecisionDiagram 2} {u : D.Node}
    (q : D.SubpathFrom u) (hu : (D.layer u).val = 1) :
    ∃ a : D.Arc, D.tail a = u ∧ q.eval ⟨0, by omega⟩ = D.label a := by
  let idx : Fin (2 - (D.layer u).val) := ⟨0, by omega⟩
  refine ⟨q.arcs idx, ?_, rfl⟩
  have h0 := q.isRaw.1 idx
  have hcast : idx.castSucc = 0 := Fin.ext rfl
  rw [hcast, pathNode_zero] at h0
  exact h0

/-- `exampleReducedDiagram` is reduced. -/
theorem exampleReducedDiagram_isReduced : exampleReducedDiagram.IsReduced := by
  intro u v huv
  change Fin 4 at u v
  obtain ⟨hl, h₁, h₂⟩ := (exampleReducedDiagram.areEquivalentNodes_iff u v).mp huv
  have hlayer : ∀ x y : Fin 4, exampleReducedDiagram.layer x = exampleReducedDiagram.layer y →
      x = y ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := by decide
  rcases hlayer u v hl with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · let q₂ : exampleReducedDiagram.SubpathFrom (2 : Fin 4) :=
      ⟨fun _ ↦ 4, (isRawRTPath_one_iff ..).mpr ⟨rfl, rfl⟩⟩
    obtain ⟨q₁, hq⟩ := h₂ q₂
    have _hq0 : q₁.eval ⟨0, by decide⟩ = q₂.eval ⟨0, by decide⟩ := hq ⟨0, by decide⟩
    obtain ⟨a, htail, heval⟩ := subpathFrom_depth1_arc q₁ rfl
    fin_cases a <;> simp_all [SubpathFrom.eval]
  · let q₁ : exampleReducedDiagram.SubpathFrom (2 : Fin 4) :=
      ⟨fun _ ↦ 4, (isRawRTPath_one_iff ..).mpr ⟨rfl, rfl⟩⟩
    obtain ⟨q₂, hq⟩ := h₁ q₁
    have _hq0 : q₁.eval ⟨0, by decide⟩ = q₂.eval ⟨0, by decide⟩ := hq ⟨0, by decide⟩
    obtain ⟨a, htail, heval⟩ := subpathFrom_depth1_arc q₂ rfl
    fin_cases a <;> simp_all [SubpathFrom.eval]

/-- `exampleReducedDiagram` is not exact for `Set.univ`. -/
theorem exampleReducedDiagram_not_isExactFor_univ :
    ¬ exampleReducedDiagram.IsExactFor Set.univ := by
  intro h
  have hmem : (fun | (0 : Fin 2) => false | 1 => true) ∈
      ({f : Fin 2 → Bool | f 0 = true ∨ f 1 = false} : Set (Fin 2 → Bool)) := by
    rw [← exampleReducedDiagram_isExactFor, h]
    trivial
  simp at hmem

/-- A concrete `3`-node, `3`-arc reduced binary decision diagram of depth `2` representing
`{f : Fin 2 → Bool | f 1 = false}`. -/
abbrev exampleCompactReducedDiagram : DecisionDiagram 2 where
  Node := Fin 3
  Arc := Fin 3
  layer := fun x ↦ x
  root := 0
  terminal := 2
  tail := fun | 0 => 0 | 1 => 0 | 2 => 1
  head := fun | 0 => 1 | 1 => 1 | 2 => 2
  label := fun | 0 => false | 1 => true | 2 => false
  layer_root := rfl
  eq_root_of_layer_zero := fun _ h ↦ h
  layer_terminal := rfl
  eq_terminal_of_layer_last := fun _ h ↦ h
  layer_head := by decide
  existsUnique_zero_arc := by dsimp only [ExistsUnique]; decide
  unique_one_arc := by decide
  node_on_path u := by
    fin_cases u
    · exact ⟨fun | 0 => 0 | 1 => 2, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩, 0, rfl⟩
    · exact ⟨fun | 0 => 0 | 1 => 2, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩, 1, rfl⟩
    · exact ⟨fun | 0 => 0 | 1 => 2, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩, 2, rfl⟩
  arc_on_path a := by
    fin_cases a
    · exact ⟨fun | 0 => 0 | 1 => 2, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩, 0, rfl⟩
    · exact ⟨fun | 0 => 1 | 1 => 2, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩, 0, rfl⟩
    · exact ⟨fun | 0 => 0 | 1 => 2, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩, 1, rfl⟩

/-- `exampleCompactReducedDiagram` is reduced. -/
theorem exampleCompactReducedDiagram_isReduced : exampleCompactReducedDiagram.IsReduced := by
  intro u v ⟨h, _⟩
  exact h

/-- A concrete `4`-node, `4`-arc unreduced binary decision diagram of depth `2` representing the
same solution set `{f : Fin 2 → Bool | f 1 = false}` as `exampleCompactReducedDiagram`. -/
abbrev exampleUnreducedDiagram : DecisionDiagram 2 where
  Node := Fin 4
  Arc := Fin 4
  layer := fun | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2
  root := 0
  terminal := 3
  tail := fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2
  head := fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 3
  label := fun | 0 => false | 1 => true | 2 => false | 3 => false
  layer_root := rfl
  eq_root_of_layer_zero := by decide
  layer_terminal := rfl
  eq_terminal_of_layer_last := by decide
  layer_head := by decide
  existsUnique_zero_arc := by dsimp only [ExistsUnique]; decide
  unique_one_arc := by decide
  node_on_path u := by
    fin_cases u
    · exact ⟨fun | 0 => 0 | 1 => 2, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩, 0, rfl⟩
    · exact ⟨fun | 0 => 0 | 1 => 2, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩, 1, rfl⟩
    · exact ⟨fun | 0 => 1 | 1 => 3, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩, 1, rfl⟩
    · exact ⟨fun | 0 => 0 | 1 => 2, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩, 2, rfl⟩
  arc_on_path a := by
    fin_cases a
    · exact ⟨fun | 0 => 0 | 1 => 2, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩, 0, rfl⟩
    · exact ⟨fun | 0 => 1 | 1 => 3, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩, 0, rfl⟩
    · exact ⟨fun | 0 => 0 | 1 => 2, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩, 1, rfl⟩
    · exact ⟨fun | 0 => 1 | 1 => 3, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩, 1, rfl⟩

/-- `exampleCompactReducedDiagram` is exact for `{f : Fin 2 → Bool | f 1 = false}`. -/
theorem exampleCompactReducedDiagram_isExactFor :
    exampleCompactReducedDiagram.IsExactFor {f : Fin 2 → Bool | f 1 = false} := by
  ext f
  simp only [DecisionDiagram.solSet, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, rfl⟩
    have ht1 : exampleCompactReducedDiagram.tail (p.arcs 1) =
        exampleCompactReducedDiagram.head (p.arcs 0) := p.tail_arcs 1
    generalize ha0 : p.arcs 0 = a0 at ht1 ⊢
    generalize ha1 : p.arcs 1 = a1 at ht1 ⊢
    fin_cases a0 <;> fin_cases a1 <;> simp_all [RTPath.eval]
  · intro hf
    cases hf0 : f 0
    · refine ⟨⟨fun | 0 => 0 | 1 => 2, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩⟩, ?_⟩
      ext j; fin_cases j <;> simp [RTPath.eval, hf0, hf]
    · refine ⟨⟨fun | 0 => 1 | 1 => 2, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩⟩, ?_⟩
      ext j; fin_cases j <;> simp [RTPath.eval, hf0, hf]

/-- `exampleUnreducedDiagram` is exact for `{f : Fin 2 → Bool | f 1 = false}`. -/
theorem exampleUnreducedDiagram_isExactFor :
    exampleUnreducedDiagram.IsExactFor {f : Fin 2 → Bool | f 1 = false} := by
  ext f
  simp only [DecisionDiagram.solSet, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, rfl⟩
    have ht1 : exampleUnreducedDiagram.tail (p.arcs 1) =
        exampleUnreducedDiagram.head (p.arcs 0) := p.tail_arcs 1
    generalize ha0 : p.arcs 0 = a0 at ht1 ⊢
    generalize ha1 : p.arcs 1 = a1 at ht1 ⊢
    fin_cases a0 <;> fin_cases a1 <;> simp_all [RTPath.eval]
  · intro hf
    cases hf0 : f 0
    · refine ⟨⟨fun | 0 => 0 | 1 => 2, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩⟩, ?_⟩
      ext j; fin_cases j <;> simp [RTPath.eval, hf0, hf]
    · refine ⟨⟨fun | 0 => 1 | 1 => 3, (isRawRTPath_two_iff ..).mpr ⟨rfl, rfl, rfl⟩⟩, ?_⟩
      ext j; fin_cases j <;> simp [RTPath.eval, hf0, hf]

/-- `exampleUnreducedDiagram` is not reduced, as nodes `1` and `2` are distinct yet equivalent. -/
theorem exampleUnreducedDiagram_not_isReduced : ¬ exampleUnreducedDiagram.IsReduced := by
  intro hred
  have h12 : (1 : Fin 4) = 2 := by
    apply hred
    refine (exampleUnreducedDiagram.areEquivalentNodes_iff 1 2).mpr
      ⟨rfl, fun q₁ ↦ ?_, fun q₂ ↦ ?_⟩
    · refine ⟨⟨fun _ ↦ 3, (isRawRTPath_one_iff ..).mpr ⟨rfl, rfl⟩⟩, fun i ↦ ?_⟩
      obtain ⟨a, htail, heval⟩ := subpathFrom_depth1_arc q₁ rfl
      have hi : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      fin_cases a <;> simp_all [SubpathFrom.eval]
    · refine ⟨⟨fun _ ↦ 2, (isRawRTPath_one_iff ..).mpr ⟨rfl, rfl⟩⟩, fun i ↦ ?_⟩
      obtain ⟨a, htail, heval⟩ := subpathFrom_depth1_arc q₂ rfl
      have hi : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      fin_cases a <;> simp_all [SubpathFrom.eval]
  exact absurd h12 (by decide)

end Witnesses

end DecisionDiagram

end PaperLib.Combinatorics
