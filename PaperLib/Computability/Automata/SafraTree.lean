module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# Safra Trees and Their Six-Step Deterministic Update

Formalizes ordered finite Safra trees over an arbitrary finite state space `Q`, their six
structural invariants, node-count bound `nodeCount ≤ Fintype.card Q`, initial tree, six-step
deterministic update (`unmark`, `spawn`, `powersetStep`, `horizontalMerge`, `pruneEmpty`,
`verticalMerge`) with full unfolding APIs and invariant preservation, finiteness
(`Fintype (SafraTree Q)`), and a concrete `Bool` non-vacuity witness.

## Main declarations

- **Nodes & queries**: `Computability.SafraNode`, `ext`, `decEqNodeList`, `decEqNode`,
  `instDecidableEq`, `induction_on`, `names`, `nodeCount`, `height`, `childrenUnion`,
  `containsName`, `labelOf`, `isMarked` (with `_def`, `_mk`, and membership lemmas).
- **Well-formedness & node bound**: `Computability.SafraNode.IsWellFormed`, `isWellFormed_iff`,
  `IsWellFormed.nodeCount_le_card_label`, `IsWellFormed.nodeCount_le_card`.
- **Safra trees**: `Computability.SafraTree`, `empty`, `root?`, `ext`, `isWellFormed_root`,
  `containsName`, `labelOf`, `isMarked`, `nodeCount`, `nodeCount_le_card`, `init`.
- **Six-step update**: `SafraNode.{unmark,nextFresh,spawnAux,spawnAuxList,spawn,powersetStep,
  removeStates,horizontalMerge,horizMergeAux,pruneEmpty,verticalMerge,WillBeMarkedAt}`,
  `SafraTree.{step,step_empty,root?_step,step_eq_empty_iff,step_isMarked_iff}`.
- **Finiteness & witness**: `SafraTree.{finite_safraTree,instFintype,
  exists_wellFormed_and_step_witness}`.

## References

* Michaël Cadilhac, Guillermo A. Pérez, *Acacia-Bonsai: A Modern Implementation of Downset-Based
  LTL Realizability*, arXiv:2204.06079 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Computability

/-! ### Ordered Safra Nodes and Structural Operations -/

/-- An ordered finite Safra tree node labeled by subsets of `Q`, carrying a positive integer
`name`, an acceptance marker `marked`, and an ordered list of children from oldest (left) to
youngest (right). -/
structure SafraNode (Q : Type*) where
  /-- Integer node identifier. -/
  name : ℕ
  /-- Subset of automaton states labeling this node. -/
  label : Finset Q
  /-- Acceptance flag indicating that a vertical merge occurred at this node. -/
  marked : Bool
  /-- Ordered list of immediate child subtrees from oldest to youngest. -/
  children : List (SafraNode Q)

namespace SafraNode

variable {Q : Type*}

@[ext]
theorem ext {t₁ t₂ : SafraNode Q} (hn : t₁.name = t₂.name) (hl : t₁.label = t₂.label)
    (hm : t₁.marked = t₂.marked) (hc : t₁.children = t₂.children) : t₁ = t₂ := by
  cases t₁; cases t₂; simp only at hn hl hm hc; subst hn hl hm hc; rfl

section
@[expose] public section

mutual
/-- Structural equality decision procedure for lists of `SafraNode Q`. -/
def decEqNodeList [DecidableEq Q] : (l₁ l₂ : List (SafraNode Q)) → Decidable (l₁ = l₂)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro h; cases h)
  | _ :: _, [] => isFalse (by intro h; cases h)
  | a :: l₁, b :: l₂ =>
    match decEqNode a b, decEqNodeList l₁ l₂ with
    | isTrue ha, isTrue hl => isTrue (by rw [ha, hl])
    | isFalse ha, _ => isFalse (by intro h; cases h; exact ha rfl)
    | _, isFalse hl => isFalse (by intro h; cases h; exact hl rfl)

/-- Structural equality decision procedure for `SafraNode Q`. -/
def decEqNode [DecidableEq Q] : (a b : SafraNode Q) → Decidable (a = b)
  | ⟨n₁, l₁, m₁, cs₁⟩, ⟨n₂, l₂, m₂, cs₂⟩ =>
    if hn : n₁ = n₂ then
      if hl : l₁ = l₂ then
        if hm : m₁ = m₂ then
          match decEqNodeList cs₁ cs₂ with
          | isTrue hcs => isTrue (by subst hn hl hm hcs; rfl)
          | isFalse hcs => isFalse (by intro h; cases h; exact hcs rfl)
        else isFalse (by intro h; cases h; exact hm rfl)
      else isFalse (by intro h; cases h; exact hl rfl)
    else isFalse (by intro h; cases h; exact hn rfl)
end

end
end

/-- Definitional unfolding of `SafraNode.decEqNodeList`. -/
theorem decEqNodeList_def [DecidableEq Q] (l₁ l₂ : List (SafraNode Q)) :
    decEqNodeList l₁ l₂ =
      match l₁, l₂ with
      | [], [] => isTrue rfl
      | [], _ :: _ => isFalse (by intro h; cases h)
      | _ :: _, [] => isFalse (by intro h; cases h)
      | a :: l₁, b :: l₂ =>
        match decEqNode a b, decEqNodeList l₁ l₂ with
        | isTrue ha, isTrue hl => isTrue (by rw [ha, hl])
        | isFalse ha, _ => isFalse (by intro h; cases h; exact ha rfl)
        | _, isFalse hl => isFalse (by intro h; cases h; exact hl rfl) := by
  cases l₁ <;> cases l₂ <;> rw [decEqNodeList]

/-- Definitional unfolding of `SafraNode.decEqNode`. -/
theorem decEqNode_def [DecidableEq Q] (a b : SafraNode Q) :
    decEqNode a b =
      if hn : a.name = b.name then
        if hl : a.label = b.label then
          if hm : a.marked = b.marked then
            match decEqNodeList a.children b.children with
            | isTrue hcs => isTrue (SafraNode.ext hn hl hm hcs)
            | isFalse hcs => isFalse (by intro h; cases h; exact hcs rfl)
          else isFalse (by intro h; cases h; exact hm rfl)
        else isFalse (by intro h; cases h; exact hl rfl)
      else isFalse (by intro h; cases h; exact hn rfl) := by
  cases a with | mk n₁ l₁ m₁ cs₁ =>
  cases b with | mk n₂ l₂ m₂ cs₂ =>
  rw [decEqNode]; dsimp only; split_ifs <;> first | rfl | (cases decEqNodeList cs₁ cs₂ <;> rfl)

/-- Decidable equality on `SafraNode Q`. -/
instance instDecidableEq [DecidableEq Q] : DecidableEq (SafraNode Q) := decEqNode

/-- Structural induction principle for `SafraNode Q`. -/
theorem induction_on {motive : SafraNode Q → Prop} (t : SafraNode Q)
    (mk : ∀ (name : ℕ) (label : Finset Q) (marked : Bool) (children : List (SafraNode Q)),
      (∀ c ∈ children, motive c) → motive ⟨name, label, marked, children⟩) :
    motive t :=
  @SafraNode.rec Q motive (fun cs ↦ ∀ c ∈ cs, motive c) (fun n l m cs ih ↦ mk n l m cs ih)
    (by simp) (fun _ _ ihc ihcs x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ ihc) (ihcs x)) t

private theorem sum_map_le {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))

mutual
/-- Preorder list of node names in the subtree rooted at `t`. -/
def names : SafraNode Q → List ℕ
  | ⟨n, _, _, cs⟩ => n :: namesList cs

private def namesList : List (SafraNode Q) → List ℕ
  | [] => []
  | c :: cs => c.names ++ namesList cs
end

private theorem namesList_eq (cs : List (SafraNode Q)) : namesList cs = cs.flatMap names := by
  induction cs <;> simp [namesList, List.flatMap_cons, *]

theorem names_def (t : SafraNode Q) : t.names = t.name :: t.children.flatMap names := by
  cases t; simp [names, namesList_eq]

@[simp, grind =]
theorem names_mk (n : ℕ) (l : Finset Q) (m : Bool) (cs : List (SafraNode Q)) :
    (⟨n, l, m, cs⟩ : SafraNode Q).names = n :: cs.flatMap names := names_def _

@[simp] theorem name_mem_names (t : SafraNode Q) : t.name ∈ t.names := by
  rw [names_def]; exact List.mem_cons_self

theorem mem_names_iff {t : SafraNode Q} {j : ℕ} :
    j ∈ t.names ↔ j = t.name ∨ ∃ c ∈ t.children, j ∈ c.names := by
  rw [names_def, List.mem_cons, List.mem_flatMap]

mutual
/-- Total number of nodes in the subtree rooted at `t`. -/
def nodeCount : SafraNode Q → ℕ
  | ⟨_, _, _, cs⟩ => 1 + nodeCountList cs

private def nodeCountList : List (SafraNode Q) → ℕ
  | [] => 0
  | c :: cs => c.nodeCount + nodeCountList cs
end

private theorem nodeCountList_eq (cs : List (SafraNode Q)) :
    nodeCountList cs = (cs.map nodeCount).sum := by induction cs <;> simp [nodeCountList, *]

theorem nodeCount_def (t : SafraNode Q) : t.nodeCount = 1 + (t.children.map nodeCount).sum := by
  cases t; simp [nodeCount, nodeCountList_eq]

@[simp, grind =]
theorem nodeCount_mk (n : ℕ) (l : Finset Q) (m : Bool) (cs : List (SafraNode Q)) :
    (⟨n, l, m, cs⟩ : SafraNode Q).nodeCount = 1 + (cs.map nodeCount).sum := nodeCount_def _

/-- `t.nodeCount` equals `t.names.length`. -/
theorem nodeCount_eq_names_length (t : SafraNode Q) : t.nodeCount = t.names.length := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [nodeCount_mk, names_mk, List.length_cons, List.length_flatMap,
      List.map_congr_left fun c hc ↦ (ih c hc).symm, Nat.add_comm]

theorem one_le_nodeCount (t : SafraNode Q) : 1 ≤ t.nodeCount := by rw [nodeCount_def]; omega

theorem children_length_lt_nodeCount (t : SafraNode Q) : t.children.length < t.nodeCount := by
  have hsum : ∀ cs : List (SafraNode Q), cs.length ≤ (cs.map nodeCount).sum := by
    intro cs; induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := one_le_nodeCount c; omega
  have := hsum t.children; rw [nodeCount_def t]; omega

mutual
/-- Height of the subtree rooted at `t` (`1` for a leaf, `1 + max` child height otherwise). -/
def height : SafraNode Q → ℕ
  | ⟨_, _, _, cs⟩ => 1 + heightList cs

private def heightList : List (SafraNode Q) → ℕ
  | [] => 0
  | c :: cs => max c.height (heightList cs)
end

private theorem heightList_eq (cs : List (SafraNode Q)) :
    heightList cs = (cs.map height).foldr max 0 := by induction cs <;> simp [heightList, *]

theorem height_def (t : SafraNode Q) :
    t.height = 1 + (t.children.map height).foldr max 0 := by cases t; simp [height, heightList_eq]

@[simp, grind =]
theorem height_mk (n : ℕ) (l : Finset Q) (m : Bool) (cs : List (SafraNode Q)) :
    (⟨n, l, m, cs⟩ : SafraNode Q).height = 1 + (cs.map height).foldr max 0 := height_def _

theorem height_leaf (n : ℕ) (l : Finset Q) (m : Bool) :
    (⟨n, l, m, []⟩ : SafraNode Q).height = 1 := by simp

theorem one_le_height (t : SafraNode Q) : 1 ≤ t.height := by rw [height_def]; omega

/-- Union of the `label` sets of all immediate children of `t`. -/
def childrenUnion [DecidableEq Q] (t : SafraNode Q) : Finset Q :=
  t.children.foldl (fun acc c ↦ acc ∪ c.label) ∅

theorem childrenUnion_def [DecidableEq Q] (t : SafraNode Q) :
    t.childrenUnion = t.children.foldl (fun acc c ↦ acc ∪ c.label) ∅ := by rfl

@[simp, grind =]
theorem childrenUnion_mk [DecidableEq Q] (n : ℕ) (l : Finset Q) (m : Bool)
    (cs : List (SafraNode Q)) :
    (⟨n, l, m, cs⟩ : SafraNode Q).childrenUnion =
      cs.foldl (fun acc c ↦ acc ∪ c.label) ∅ := by rfl

private theorem foldl_union_eq [DecidableEq Q] (cs : List (SafraNode Q)) (init : Finset Q) :
    cs.foldl (fun acc c ↦ acc ∪ c.label) init =
      init ∪ cs.foldl (fun acc c ↦ acc ∪ c.label) ∅ := by
  induction cs generalizing init with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, Finset.empty_union]
    rw [ih (init ∪ c.label), ih c.label, Finset.union_assoc]

private theorem mem_foldl_union_iff [DecidableEq Q] (cs : List (SafraNode Q)) (q : Q) :
    q ∈ cs.foldl (fun acc c ↦ acc ∪ c.label) ∅ ↔ ∃ c ∈ cs, q ∈ c.label := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons, Finset.empty_union, foldl_union_eq, Finset.mem_union, ih]
    simp only [List.mem_cons, exists_eq_or_imp]

@[simp, grind =]
theorem mem_childrenUnion_iff [DecidableEq Q] {t : SafraNode Q} {q : Q} :
    q ∈ t.childrenUnion ↔ ∃ c ∈ t.children, q ∈ c.label := by
  rw [childrenUnion_def]; exact mem_foldl_union_iff t.children q

theorem childrenUnion_leaf [DecidableEq Q] (n : ℕ) (l : Finset Q) (m : Bool) :
    (⟨n, l, m, []⟩ : SafraNode Q).childrenUnion = ∅ := by rfl

mutual
private def find? : SafraNode Q → ℕ → Option (SafraNode Q)
  | ⟨n, l, m, cs⟩, j => if n = j then some ⟨n, l, m, cs⟩ else findList? j cs

private def findList? (j : ℕ) : List (SafraNode Q) → Option (SafraNode Q)
  | [] => none
  | c :: cs => match c.find? j with | some u => some u | none => findList? j cs
end

private theorem findList?_eq (j : ℕ) (cs : List (SafraNode Q)) :
    findList? j cs = cs.findSome? (fun c ↦ c.find? j) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [findList?, List.findSome?_cons]; cases c.find? j <;> simp [ih]

private theorem find?_mk (n : ℕ) (l : Finset Q) (m : Bool) (cs : List (SafraNode Q)) (j : ℕ) :
    (⟨n, l, m, cs⟩ : SafraNode Q).find? j =
      if n = j then some ⟨n, l, m, cs⟩ else cs.findSome? (fun c ↦ c.find? j) := by
  rw [find?, findList?_eq]

private theorem findSome_find?_isSome (cs : List (SafraNode Q)) (j : ℕ) :
    (cs.findSome? (fun c ↦ c.find? j)).isSome = cs.any (fun c ↦ (c.find? j).isSome) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.findSome?_cons, List.any_cons]; cases c.find? j <;> simp [ih]

private theorem find?_isSome_iff (t : SafraNode Q) (j : ℕ) :
    (t.find? j).isSome ↔ j ∈ t.names := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [find?_mk, names_mk, List.mem_cons]; by_cases h : n = j
    · subst h; simp
    · simp only [h, ↓reduceIte, Ne.symm h, false_or, findSome_find?_isSome, List.any_eq_true,
        List.mem_flatMap]
      exact exists_congr fun c ↦ and_congr_right fun hc ↦ ih c hc

private theorem find?_none_of_not_mem {t : SafraNode Q} {j : ℕ} (hj : j ∉ t.names) :
    t.find? j = none := by
  by_contra h; exact hj ((find?_isSome_iff t j).mp (Option.ne_none_iff_isSome.mp h))

private theorem find?_eq_self {t : SafraNode Q} : t.find? t.name = some t := by
  cases t; simp [find?_mk]

/-- Boolean membership test for node identifier `j` in the subtree `t`. -/
def containsName (t : SafraNode Q) (j : ℕ) : Bool := (t.find? j).isSome

private theorem findSome_find?_eq (cs : List (SafraNode Q)) (j : ℕ) :
    cs.findSome? (fun c ↦ c.find? j) =
      (cs.find? (fun c ↦ c.containsName j)).bind (fun c ↦ c.find? j) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.findSome?_cons, List.find?_cons]
    cases hc : c.find? j <;> simp [containsName, hc, ih]

theorem containsName_def (t : SafraNode Q) (j : ℕ) :
    t.containsName j = (decide (t.name = j) || t.children.any (fun c ↦ c.containsName j)) := by
  rw [containsName]; cases t with | mk n l m cs =>
  rw [find?_mk]; by_cases h : n = j <;> simp [h, findSome_find?_isSome, containsName]

@[simp, grind =] theorem containsName_eq_true_iff (t : SafraNode Q) (j : ℕ) :
    t.containsName j = true ↔ j ∈ t.names := find?_isSome_iff t j

@[simp] theorem containsName_self (t : SafraNode Q) : t.containsName t.name = true :=
  (containsName_eq_true_iff t t.name).mpr (name_mem_names t)

/-- State label of the node named `j` in `t`, or `∅` if absent. -/
def labelOf (t : SafraNode Q) (j : ℕ) : Finset Q :=
  match t.find? j with | some u => u.label | none => ∅

theorem labelOf_def (t : SafraNode Q) (j : ℕ) :
    t.labelOf j =
      if t.name = j then t.label
      else match t.children.find? (fun c ↦ c.containsName j) with
        | some c => c.labelOf j | none => ∅ := by
  rw [labelOf]; cases t with | mk n l m cs =>
  rw [find?_mk, findSome_find?_eq]
  split_ifs <;> [rfl; cases cs.find? (fun c ↦ c.containsName j) <;> simp [labelOf]]

@[simp, grind =] theorem labelOf_self (t : SafraNode Q) : t.labelOf t.name = t.label := by
  rw [labelOf, find?_eq_self]

theorem labelOf_eq_empty_of_not_mem_names {t : SafraNode Q} {j : ℕ} (hj : j ∉ t.names) :
    t.labelOf j = ∅ := by rw [labelOf, find?_none_of_not_mem hj]

/-- Acceptance mark of the node named `j` in `t`, or `false` if absent. -/
def isMarked (t : SafraNode Q) (j : ℕ) : Bool :=
  match t.find? j with | some u => u.marked | none => false

theorem isMarked_def (t : SafraNode Q) (j : ℕ) :
    t.isMarked j =
      if t.name = j then t.marked
      else match t.children.find? (fun c ↦ c.containsName j) with
        | some c => c.isMarked j | none => false := by
  rw [isMarked]; cases t with | mk n l m cs =>
  rw [find?_mk, findSome_find?_eq]
  split_ifs <;> [rfl; cases cs.find? (fun c ↦ c.containsName j) <;> simp [isMarked]]

@[simp, grind =] theorem isMarked_self (t : SafraNode Q) : t.isMarked t.name = t.marked := by
  rw [isMarked, find?_eq_self]

theorem isMarked_eq_false_of_not_mem_names {t : SafraNode Q} {j : ℕ} (hj : j ∉ t.names) :
    t.isMarked j = false := by rw [isMarked, find?_none_of_not_mem hj]

/-! ### Well-Formedness Invariants and Subtree Cardinality Bound -/

/-- Well-formedness predicate for a Safra node with name bound `maxName`: names lie in
`[1, maxName]` without duplicates, labels are nonempty, each node's label strictly contains the
union of its children's labels, sibling labels are pairwise disjoint, and children are
well-formed. -/
inductive IsWellFormed [DecidableEq Q] (maxName : ℕ) : SafraNode Q → Prop where
  | mk {t : SafraNode Q}
      (hpos : 1 ≤ t.name) (hle : t.name ≤ maxName) (hnodup : t.names.Nodup)
      (hne : t.label.Nonempty) (hsub : t.childrenUnion ⊂ t.label)
      (hpair : t.children.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.label c₂.label))
      (hcs : ∀ c ∈ t.children, IsWellFormed maxName c) :
      IsWellFormed maxName t

theorem isWellFormed_iff [DecidableEq Q] {maxName : ℕ} {t : SafraNode Q} :
    t.IsWellFormed maxName ↔
      1 ≤ t.name ∧ t.name ≤ maxName ∧ t.names.Nodup ∧ t.label.Nonempty ∧
        t.childrenUnion ⊂ t.label ∧
        t.children.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.label c₂.label) ∧
        ∀ c ∈ t.children, c.IsWellFormed maxName :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

private theorem card_foldl_union_of_pairwise [DecidableEq Q] (cs : List (SafraNode Q))
    (hpair : cs.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.label c₂.label)) :
    (cs.foldl (fun acc c ↦ acc ∪ c.label) (∅ : Finset Q)).card =
      (cs.map (fun c ↦ c.label.card)).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.pairwise_cons] at hpair
    rw [List.foldl_cons, Finset.empty_union, foldl_union_eq, List.map_cons, List.sum_cons]
    have hdisj : Disjoint c.label (cs.foldl (fun acc d ↦ acc ∪ d.label) ∅) := by
      rw [Finset.disjoint_left]; intro q hqc hqcs
      rcases (mem_foldl_union_iff cs q).mp hqcs with ⟨d, hd, hqd⟩
      exact Finset.disjoint_left.mp (hpair.1 d hd) hqc hqd
    rw [Finset.card_union_of_disjoint hdisj, ih hpair.2]

/-- In any well-formed Safra tree node, `t.nodeCount ≤ t.label.card`. -/
theorem IsWellFormed.nodeCount_le_card_label [DecidableEq Q] {maxName : ℕ} {t : SafraNode Q}
    (ht : t.IsWellFormed maxName) : t.nodeCount ≤ t.label.card := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [isWellFormed_iff] at ht; rw [nodeCount_mk]
    have hsum_le := sum_map_le cs nodeCount (fun c ↦ c.label.card) fun c hc ↦
      ih c hc (ht.2.2.2.2.2.2 c hc)
    have hcard_eq : (⟨n, l, m, cs⟩ : SafraNode Q).childrenUnion.card =
        (cs.map (fun c ↦ c.label.card)).sum := by
      rw [childrenUnion_mk]; exact card_foldl_union_of_pairwise cs ht.2.2.2.2.2.1
    have hlt := Finset.card_lt_card ht.2.2.2.2.1
    dsimp only at hlt ⊢; rw [hcard_eq] at hlt; omega

/-- Over a finite state space `Q`, any well-formed Safra tree node has
`t.nodeCount ≤ Fintype.card Q`. -/
theorem IsWellFormed.nodeCount_le_card [Fintype Q] [DecidableEq Q] {maxName : ℕ}
    {t : SafraNode Q} (ht : t.IsWellFormed maxName) : t.nodeCount ≤ Fintype.card Q :=
  le_trans ht.nodeCount_le_card_label (Finset.card_le_univ t.label)

/-! ### Six-Step Deterministic Update on Safra Nodes -/

mutual
private def everyNode (P : SafraNode Q → Prop) : SafraNode Q → Prop
  | ⟨n, l, m, cs⟩ => P ⟨n, l, m, cs⟩ ∧ everyNodeList P cs

private def everyNodeList (P : SafraNode Q → Prop) : List (SafraNode Q) → Prop
  | [] => True
  | c :: cs => everyNode P c ∧ everyNodeList P cs
end

private theorem everyNodeList_iff (P : SafraNode Q → Prop) (cs : List (SafraNode Q)) :
    everyNodeList P cs ↔ ∀ c ∈ cs, everyNode P c := by
  induction cs <;> simp [everyNodeList, List.mem_cons, *]

private theorem everyNode_iff {P : SafraNode Q → Prop} {t : SafraNode Q} :
    everyNode P t ↔ P t ∧ ∀ c ∈ t.children, everyNode P c := by
  cases t; rw [everyNode, everyNodeList_iff]

private theorem everyNode_mono {P₁ P₂ : SafraNode Q → Prop} (h : ∀ u, P₁ u → P₂ u)
    {t : SafraNode Q} (ht : everyNode P₁ t) : everyNode P₂ t := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [everyNode_iff] at ht ⊢; exact ⟨h _ ht.1, fun c hc ↦ ih c hc (ht.2 c hc)⟩

private abbrev PowersetInv (maxName : ℕ) (u : SafraNode Q) : Prop :=
  1 ≤ u.name ∧ u.name ≤ maxName ∧ (∀ c ∈ u.children, c.label ⊆ u.label) ∧ u.marked = false

private abbrev UnmarkInv (maxName : ℕ) (u : SafraNode Q) : Prop :=
  PowersetInv maxName u ∧ u.label.Nonempty

private abbrev MergeInv (maxName : ℕ) (u : SafraNode Q) : Prop :=
  PowersetInv maxName u ∧ u.children.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.label c₂.label)

private abbrev PruneInv (maxName : ℕ) (u : SafraNode Q) : Prop :=
  MergeInv maxName u ∧ u.label.Nonempty

private theorem isWellFormed_of_everyNode [DecidableEq Q] {maxName : ℕ} {t : SafraNode Q}
    (hnodup : t.names.Nodup)
    (hevery : everyNode (fun u ↦ 1 ≤ u.name ∧ u.name ≤ maxName ∧ u.label.Nonempty ∧
      u.childrenUnion ⊂ u.label ∧
      u.children.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.label c₂.label)) t) :
    t.IsWellFormed maxName := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [everyNode_iff] at hevery; rw [isWellFormed_iff]
    refine ⟨hevery.1.1, hevery.1.2.1, hnodup, hevery.1.2.2.1, hevery.1.2.2.2.1,
      hevery.1.2.2.2.2, fun c hc ↦ ?_⟩
    rw [names_mk, List.nodup_cons] at hnodup
    exact ih c hc ((List.nodup_flatMap.mp hnodup.2).1 c hc) (hevery.2 c hc)

private theorem nodup_isMarked_iff {t : SafraNode Q} (hnodup : t.names.Nodup) (j : ℕ) :
    t.isMarked j = true ↔
      (t.name = j ∧ t.marked = true) ∨ (t.name ≠ j ∧ ∃ c ∈ t.children, c.isMarked j = true) := by
  cases t with | mk n l m cs =>
  rw [isMarked_def]; dsimp only
  split_ifs with hnj
  · simp [hnj]
  · simp only [hnj, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    rw [names_mk, List.nodup_cons] at hnodup
    have hflat : (cs.flatMap names).Nodup := hnodup.2
    clear hnodup hnj
    induction cs with
    | nil => simp
    | cons c cs ih =>
      rw [List.flatMap_cons, List.nodup_append] at hflat
      simp only [List.find?_cons, List.mem_cons, exists_eq_or_imp]
      by_cases hcj : c.containsName j = true
      · simp only [hcj]
        have hjc : j ∈ c.names := (containsName_eq_true_iff c j).mp hcj
        have hnot : ∀ d ∈ cs, d.isMarked j = false := fun d hd ↦
          isMarked_eq_false_of_not_mem_names fun hjd ↦
            hflat.2.2 j hjc j (List.mem_flatMap.mpr ⟨d, hd, hjd⟩) rfl
        constructor
        · exact Or.inl
        · rintro (h | ⟨d, hd, hdm⟩)
          · exact h
          · simp [hnot d hd] at hdm
      · have hcm : c.isMarked j = false :=
          isMarked_eq_false_of_not_mem_names fun hjc ↦ hcj ((containsName_eq_true_iff c j).mpr hjc)
        simp [Bool.eq_false_iff.mpr hcj, hcm, ih hflat.2.1]

/-- Step (1): clear all acceptance marks `marked := false` throughout `t`. -/
def unmark : SafraNode Q → SafraNode Q
  | ⟨n, l, _, cs⟩ => ⟨n, l, false, cs.map unmark⟩

@[simp, grind =]
theorem unmark_mk (n : ℕ) (l : Finset Q) (m : Bool) (cs : List (SafraNode Q)) :
    (⟨n, l, m, cs⟩ : SafraNode Q).unmark = ⟨n, l, false, cs.map unmark⟩ := by rw [unmark]

private theorem names_unmark (t : SafraNode Q) : t.unmark.names = t.names := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih => simp only [unmark_mk, names_mk, List.flatMap_map, List.flatMap_congr ih]

private theorem unmark_inv [DecidableEq Q] {maxName : ℕ} {t : SafraNode Q}
    (ht : t.IsWellFormed maxName) : everyNode (UnmarkInv maxName) t.unmark := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [isWellFormed_iff] at ht; rw [everyNode_iff]; simp only [unmark_mk, List.mem_map]
    refine ⟨⟨⟨ht.1, ht.2.1, fun c' hc' ↦ ?_, rfl⟩, ht.2.2.2.1⟩, fun c' ⟨c, hc, hce⟩ ↦
      hce ▸ ih c hc (ht.2.2.2.2.2.2 c hc)⟩
    rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
    have hlab : c.unmark.label = c.label := by cases c; rw [unmark_mk]
    rw [hlab]
    have hmem : ∀ q ∈ c.label, q ∈ (⟨n, l, m, cs⟩ : SafraNode Q).childrenUnion :=
      fun q hq ↦ mem_childrenUnion_iff.mpr ⟨c, hc, hq⟩
    exact fun q hq ↦ (le_of_lt ht.2.2.2.2.1) (hmem q hq)

/-- Smallest unused positive identifier in `[1, M] \ used`, or `0` if none exists. -/
def nextFresh (M : ℕ) (used : Finset ℕ) : ℕ :=
  if h : (Finset.Icc 1 M \ used).Nonempty then (Finset.Icc 1 M \ used).min' h else 0

theorem nextFresh_def (M : ℕ) (used : Finset ℕ) :
    nextFresh M used =
      if h : (Finset.Icc 1 M \ used).Nonempty then (Finset.Icc 1 M \ used).min' h else 0 := by rfl

theorem nextFresh_spec {M : ℕ} {used : Finset ℕ} (hlt : used.card < M) :
    1 ≤ nextFresh M used ∧ nextFresh M used ≤ M ∧ nextFresh M used ∉ used := by
  have hne : (Finset.Icc 1 M \ used).Nonempty := by
    rw [← Finset.card_pos]
    have hc : (Finset.Icc 1 M).card = M := by simp [Nat.card_Icc]
    have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 M \ used ∪ used := fun x hx ↦ by
      by_cases hx' : x ∈ used <;> simp [hx, hx']
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    omega
  have hmem : nextFresh M used ∈ Finset.Icc 1 M \ used := by
    simp only [nextFresh, hne, ↓reduceDIte]; exact Finset.min'_mem _ hne
  rw [Finset.mem_sdiff, Finset.mem_Icc] at hmem
  exact ⟨hmem.1.1, hmem.1.2, hmem.2⟩

mutual
/-- Recursive preorder helper for `spawn`, threading the set `used` of allocated names. -/
def spawnAux [DecidableEq Q] (maxName : ℕ) (accept : Finset Q) (used : Finset ℕ) :
    SafraNode Q → SafraNode Q × Finset ℕ
  | ⟨n, l, m, cs⟩ =>
    if (l ∩ accept).Nonempty then
      let x := nextFresh maxName used
      let (cs', used₂) := spawnAuxList maxName accept (insert x used) cs
      (⟨n, l, m, cs' ++ [⟨x, l ∩ accept, false, []⟩]⟩, used₂)
    else
      let (cs', used₂) := spawnAuxList maxName accept used cs
      (⟨n, l, m, cs'⟩, used₂)

/-- List recursion companion for `spawnAux`. -/
def spawnAuxList [DecidableEq Q] (maxName : ℕ) (accept : Finset Q) (used : Finset ℕ) :
    List (SafraNode Q) → List (SafraNode Q) × Finset ℕ
  | [] => ([], used)
  | c :: cs =>
    let (c', used₁) := spawnAux maxName accept used c
    let (cs', used₂) := spawnAuxList maxName accept used₁ cs
    (c' :: cs', used₂)
end

@[simp] theorem spawnAux_mk [DecidableEq Q] (M : ℕ) (accept : Finset Q) (used : Finset ℕ)
    (n : ℕ) (l : Finset Q) (m : Bool) (cs : List (SafraNode Q)) :
    spawnAux M accept used ⟨n, l, m, cs⟩ =
      if (l ∩ accept).Nonempty then
        let x := nextFresh M used
        let (cs', used₂) := spawnAuxList M accept (insert x used) cs
        (⟨n, l, m, cs' ++ [⟨x, l ∩ accept, false, []⟩]⟩, used₂)
      else
        let (cs', used₂) := spawnAuxList M accept used cs
        (⟨n, l, m, cs'⟩, used₂) := by rfl

@[simp] theorem spawnAuxList_nil [DecidableEq Q] (M : ℕ) (accept : Finset Q) (used : Finset ℕ) :
    spawnAuxList M accept used [] = ([], used) := by rfl

@[simp] theorem spawnAuxList_cons [DecidableEq Q] (M : ℕ) (accept : Finset Q) (used : Finset ℕ)
    (c : SafraNode Q) (cs : List (SafraNode Q)) :
    spawnAuxList M accept used (c :: cs) =
      let (c', used₁) := spawnAux M accept used c
      let (cs', used₂) := spawnAuxList M accept used₁ cs
      (c' :: cs', used₂) := by rfl

/-- Step (2): sequentially spawn a youngest child `⟨x, label ∩ accept, false, []⟩` at every
node with `(label ∩ accept).Nonempty`, picking the smallest unused name `x ∈ [1, maxName]`. -/
def spawn [DecidableEq Q] (maxName : ℕ) (accept : Finset Q) (t : SafraNode Q) : SafraNode Q :=
  (spawnAux maxName accept t.names.toFinset t).1

theorem spawn_def [DecidableEq Q] (maxName : ℕ) (accept : Finset Q) (t : SafraNode Q) :
    t.spawn maxName accept = (spawnAux maxName accept t.names.toFinset t).1 := by rfl

theorem label_spawn [DecidableEq Q] (M : ℕ) (accept : Finset Q) (t : SafraNode Q) :
    (t.spawn M accept).label = t.label := by
  cases t; simp only [spawn, spawnAux]; split_ifs <;> rfl

private theorem spawnAux_spec [DecidableEq Q] (M : ℕ) (accept : Finset Q) (t : SafraNode Q) :
    ∀ used, (∀ k ∈ t.names, k ∈ used) → (∀ k ∈ used, 1 ≤ k ∧ k ≤ M) → t.names.Nodup →
      used.card + t.nodeCount ≤ M → everyNode (UnmarkInv M) t →
      let (t', used') := spawnAux M accept used t
      used ⊆ used' ∧ (∀ k ∈ used', 1 ≤ k ∧ k ≤ M) ∧ used'.card ≤ used.card + t.nodeCount ∧
      t'.names.Nodup ∧ (∀ k ∈ t'.names, k ∈ t.names ∨ (k ∈ used' ∧ k ∉ used)) ∧
      t'.label = t.label ∧ everyNode (UnmarkInv M) t' := by
  refine @SafraNode.rec Q
    (fun t ↦ ∀ used, (∀ k ∈ t.names, k ∈ used) → (∀ k ∈ used, 1 ≤ k ∧ k ≤ M) → t.names.Nodup →
      used.card + t.nodeCount ≤ M → everyNode (UnmarkInv M) t →
      let (t', used') := spawnAux M accept used t
      used ⊆ used' ∧ (∀ k ∈ used', 1 ≤ k ∧ k ≤ M) ∧ used'.card ≤ used.card + t.nodeCount ∧
      t'.names.Nodup ∧ (∀ k ∈ t'.names, k ∈ t.names ∨ (k ∈ used' ∧ k ∉ used)) ∧
      t'.label = t.label ∧ everyNode (UnmarkInv M) t')
    (fun cs ↦ ∀ used, (∀ c ∈ cs, ∀ k ∈ c.names, k ∈ used) → (∀ k ∈ used, 1 ≤ k ∧ k ≤ M) →
      (cs.flatMap names).Nodup → used.card + (cs.map nodeCount).sum ≤ M →
      (∀ c ∈ cs, everyNode (UnmarkInv M) c) →
      let (cs', used') := spawnAuxList M accept used cs
      used ⊆ used' ∧ (∀ k ∈ used', 1 ≤ k ∧ k ≤ M) ∧
      used'.card ≤ used.card + (cs.map nodeCount).sum ∧ (cs'.flatMap names).Nodup ∧
      (∀ k ∈ cs'.flatMap names, k ∈ cs.flatMap names ∨ (k ∈ used' ∧ k ∉ used)) ∧
      (∀ c' ∈ cs', ∃ c ∈ cs, c'.label = c.label) ∧ (∀ c' ∈ cs', everyNode (UnmarkInv M) c'))
    ?_ ?_ ?_ t
  · intro n l m cs ihcs used hsub hbnd hnd hcap hev
    rw [everyNode_iff] at hev; rw [names_mk, List.nodup_cons] at hnd; rw [nodeCount_mk] at hcap
    have hsub_cs : ∀ c ∈ cs, ∀ k ∈ c.names, k ∈ used :=
      fun c hc k hk ↦ hsub k (mem_names_iff.mpr (Or.inr ⟨c, hc, hk⟩))
    have hn_used : n ∈ used := hsub n (name_mem_names ⟨n, l, m, cs⟩)
    simp only [spawnAux]
    by_cases hinter : (l ∩ accept).Nonempty
    · simp only [hinter, ↓reduceIte]
      set x := nextFresh M used
      obtain ⟨hx1, hxM, hx_not⟩ := nextFresh_spec (by omega : used.card < M)
      have hcard_u1 : (insert x used).card = used.card + 1 := Finset.card_insert_of_notMem hx_not
      have hb1 : ∀ k ∈ insert x used, 1 ≤ k ∧ k ≤ M := fun k hk ↦
        (Finset.mem_insert.mp hk).elim (fun h ↦ h ▸ ⟨hx1, hxM⟩) (hbnd k)
      have hres := ihcs (insert x used)
        (fun c hc k hk ↦ Finset.mem_insert_of_mem (hsub_cs c hc k hk)) hb1 hnd.2 (by omega) hev.2
      rcases hsp : spawnAuxList M accept (insert x used) cs with ⟨cs', used₂⟩
      dsimp only at hres ⊢; simp only [hsp] at hres
      rcases hres with ⟨hu12, hb2, hcard2, hndcs', hkcs', hlabcs', hevcs'⟩
      have hn_not : n ∉ cs'.flatMap names := fun hn ↦
        (hkcs' n hn).elim hnd.1 fun h ↦ h.2 (Finset.mem_insert_of_mem hn_used)
      have hx_not_cs' : x ∉ cs'.flatMap names := fun hx ↦
        (hkcs' x hx).elim
          (fun h ↦ hx_not (hsub x (by rw [names_mk, List.mem_cons]; exact Or.inr h)))
          fun h ↦ h.2 (Finset.mem_insert_self x used)
      refine ⟨Finset.Subset.trans (Finset.subset_insert x used) hu12, hb2,
        by rw [nodeCount_mk]; omega, ?_, ?_, trivial, ?_⟩
      · rw [names_mk, List.nodup_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, names_mk, List.flatMap_nil, List.nodup_append]
        exact ⟨fun h ↦ (List.mem_append.mp h).elim hn_not
          (fun h2 ↦ by rw [List.mem_singleton] at h2; subst h2; exact hx_not hn_used),
          hndcs', List.nodup_singleton x,
          fun a ha b hb hab ↦ by
            subst hab; rw [List.mem_singleton.mp hb] at ha; exact hx_not_cs' ha⟩
      · intro k hk
        rw [names_mk, List.mem_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, names_mk, List.flatMap_nil, List.mem_append, List.mem_singleton] at hk
        rcases hk with rfl | hcs' | rfl
        · exact Or.inl (name_mem_names _)
        · exact (hkcs' k hcs').imp (fun h ↦ by rw [names_mk, List.mem_cons]; exact Or.inr h)
            (fun h ↦ ⟨h.1, fun hku ↦ h.2 (Finset.mem_insert_of_mem hku)⟩)
        · exact Or.inr ⟨hu12 (Finset.mem_insert_self x used), hx_not⟩
      · rw [everyNode_iff]
        refine ⟨⟨⟨hev.1.1.1, hev.1.1.2.1, fun d hd ↦ ?_, hev.1.1.2.2.2⟩, hev.1.2⟩, fun d hd ↦ ?_⟩
        · rcases List.mem_append.mp hd with hd' | hd'
          · rcases hlabcs' d hd' with ⟨c, hc, hlc⟩; rw [hlc]; exact hev.1.1.2.2.1 c hc
          · rw [List.mem_singleton.mp hd']; exact Finset.inter_subset_left
        · rcases List.mem_append.mp hd with hd' | hd'
          · exact hevcs' d hd'
          · rw [List.mem_singleton.mp hd', everyNode_iff]
            exact ⟨⟨⟨hx1, hxM, by simp, rfl⟩, hinter⟩, by simp⟩
    · simp only [hinter, ↓reduceIte]
      have hres := ihcs used hsub_cs hbnd hnd.2 (by omega) hev.2
      rcases hsp : spawnAuxList M accept used cs with ⟨cs', used₂⟩
      dsimp only at hres ⊢; simp only [hsp] at hres
      rcases hres with ⟨hu12, hb2, hcard2, hndcs', hkcs', hlabcs', hevcs'⟩
      have hn_not : n ∉ cs'.flatMap names := fun hn ↦
        (hkcs' n hn).elim hnd.1 fun h ↦ h.2 hn_used
      refine ⟨hu12, hb2, by rw [nodeCount_mk]; omega,
        by rw [names_mk, List.nodup_cons]; exact ⟨hn_not, hndcs'⟩, fun k hk ↦ ?_, trivial, ?_⟩
      · rw [names_mk, List.mem_cons] at hk; rcases hk with rfl | hcs'
        · exact Or.inl (name_mem_names _)
        · exact (hkcs' k hcs').imp (fun h ↦ by rw [names_mk, List.mem_cons]; exact Or.inr h) id
      · rw [everyNode_iff]
        refine ⟨⟨⟨hev.1.1.1, hev.1.1.2.1, fun d hd ↦ ?_, hev.1.1.2.2.2⟩, hev.1.2⟩, hevcs'⟩
        rcases hlabcs' d hd with ⟨c, hc, hlc⟩; rw [hlc]; exact hev.1.1.2.2.1 c hc
  · intro u _ hb _ _ _
    exact ⟨Finset.Subset.refl _, hb, by simp, List.nodup_nil, by simp, by simp, by simp⟩
  · intro c cs ihc ihcs u₀ hsub0 hb0 hnd0 hcap0 hev0
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, spawnAuxList] at hnd0 hcap0 ⊢
    rw [List.nodup_append] at hnd0
    have h1 := ihc u₀ (hsub0 c List.mem_cons_self) hb0 hnd0.1 (by omega) (hev0 c List.mem_cons_self)
    rcases hsp1 : spawnAux M accept u₀ c with ⟨c', u₁⟩; simp only [hsp1] at h1 ⊢
    rcases h1 with ⟨hu01, hb1, hc1, hndc', hkc', hlabc', hevc'⟩
    have h2 := ihcs u₁ (fun d hd k hk ↦ hu01 (hsub0 d (List.mem_cons_of_mem c hd) k hk)) hb1
      hnd0.2.1 (by omega) (fun d hd ↦ hev0 d (List.mem_cons_of_mem c hd))
    rcases hsp2 : spawnAuxList M accept u₁ cs with ⟨cs', u₂⟩
    simp only [hsp2] at h2 ⊢
    rcases h2 with ⟨hu12, hb2, hc2, hndcs', hkcs', hlabcs', hevcs'⟩
    refine ⟨Finset.Subset.trans hu01 hu12, hb2, by omega, ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hndc', hndcs', fun k hkc k' hkcs hne ↦ ?_⟩; subst hne
      rcases hkc' k hkc with hk1 | ⟨hku1, hkn0⟩ <;> rcases hkcs' k hkcs with hk2 | ⟨_, hkn1⟩
      · exact hnd0.2.2 k hk1 k hk2 rfl
      · exact hkn1 (hu01 (hsub0 c List.mem_cons_self k hk1))
      · rcases List.mem_flatMap.mp hk2 with ⟨d, hd, hkd⟩
        exact hkn0 (hsub0 d (List.mem_cons_of_mem c hd) k hkd)
      · exact hkn1 hku1
    · intro k hk; rw [List.mem_append] at hk; rcases hk with hkc | hkcs
      · exact (hkc' k hkc).imp (List.mem_append_left _) (fun h ↦ ⟨hu12 h.1, h.2⟩)
      · exact (hkcs' k hkcs).imp (List.mem_append_right _)
          (fun h ↦ ⟨h.1, fun hku0 ↦ h.2 (hu01 hku0)⟩)
    · intro d hd; rcases List.mem_cons.mp hd with rfl | hdr
      · exact ⟨c, List.mem_cons_self, hlabc'⟩
      · rcases hlabcs' d hdr with ⟨e, he, hle⟩; exact ⟨e, List.mem_cons_of_mem c he, hle⟩
    · intro d hd; rcases List.mem_cons.mp hd with rfl | hdr; exacts [hevc', hevcs' d hdr]

/-- Step (3): powerset transition replacing each node's `label` with `label.biUnion succ`. -/
def powersetStep [DecidableEq Q] (succ : Q → Finset Q) : SafraNode Q → SafraNode Q
  | ⟨n, l, m, cs⟩ => ⟨n, l.biUnion succ, m, cs.map (powersetStep succ)⟩

@[simp, grind =]
theorem powersetStep_mk [DecidableEq Q] (succ : Q → Finset Q) (n : ℕ) (l : Finset Q)
    (m : Bool) (cs : List (SafraNode Q)) :
    (⟨n, l, m, cs⟩ : SafraNode Q).powersetStep succ =
      ⟨n, l.biUnion succ, m, cs.map (powersetStep succ)⟩ := by rw [powersetStep]

private theorem names_powersetStep [DecidableEq Q] (succ : Q → Finset Q) (t : SafraNode Q) :
    (t.powersetStep succ).names = t.names := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih => simp only [powersetStep_mk, names_mk, List.flatMap_map, List.flatMap_congr ih]

private theorem powersetStep_inv [DecidableEq Q] {maxName : ℕ} (succ : Q → Finset Q)
    {t : SafraNode Q} (hev : everyNode (UnmarkInv maxName) t) :
    everyNode (PowersetInv maxName) (t.powersetStep succ) := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [everyNode_iff] at hev ⊢; rw [powersetStep_mk]; dsimp only
    refine ⟨⟨hev.1.1.1, hev.1.1.2.1, fun c' hc' ↦ ?_, hev.1.1.2.2.2⟩, fun c' hc' ↦ ?_⟩
    · rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
      have hlab : (c.powersetStep succ).label = c.label.biUnion succ := by
        cases c; rw [powersetStep_mk]
      rw [hlab]; exact Finset.biUnion_subset_biUnion_of_subset_left succ (hev.1.1.2.2.1 c hc)
    · rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩; exact ih c hc (hev.2 c hc)

/-- Recursively delete every state in `S` from the label of `t` and all its descendants. -/
def removeStates [DecidableEq Q] (S : Finset Q) : SafraNode Q → SafraNode Q
  | ⟨n, l, m, cs⟩ => ⟨n, l \ S, m, cs.map (removeStates S)⟩

@[simp] theorem removeStates_mk [DecidableEq Q] (S : Finset Q) (n : ℕ) (l : Finset Q) (m : Bool)
    (cs : List (SafraNode Q)) :
    removeStates S ⟨n, l, m, cs⟩ = ⟨n, l \ S, m, cs.map (removeStates S)⟩ := by rw [removeStates]

theorem names_removeStates [DecidableEq Q] (S : Finset Q) (t : SafraNode Q) :
    (removeStates S t).names = t.names := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [removeStates_mk]; simp only [names_mk, List.flatMap_map, List.flatMap_congr ih]

@[simp] theorem label_removeStates [DecidableEq Q] (S : Finset Q) (t : SafraNode Q) :
    (removeStates S t).label = t.label \ S := by cases t; rw [removeStates_mk]

private theorem removeStates_inv [DecidableEq Q] {maxName : ℕ} (S : Finset Q) {t : SafraNode Q}
    (hev : everyNode (MergeInv maxName) t) : everyNode (MergeInv maxName) (removeStates S t) := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [everyNode_iff] at hev; rw [removeStates_mk, everyNode_iff]; dsimp only
    refine ⟨⟨⟨hev.1.1.1, hev.1.1.2.1, fun c' hc' ↦ ?_, hev.1.1.2.2.2⟩, ?_⟩, fun c' hc' ↦ ?_⟩
    · rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩; rw [label_removeStates]
      exact Finset.sdiff_subset_sdiff (hev.1.1.2.2.1 c hc) (Finset.Subset.refl S)
    · rw [List.pairwise_map]
      exact hev.1.2.imp fun hab ↦ by
        rw [label_removeStates, label_removeStates]
        exact hab.mono Finset.sdiff_subset Finset.sdiff_subset
    · rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩; exact ih c hc (hev.2 c hc)

mutual
/-- Step (4): left-to-right horizontal merge across sibling subtrees, removing any state in an
older sibling's label from younger siblings and all their descendants. -/
def horizontalMerge [DecidableEq Q] : SafraNode Q → SafraNode Q
  | ⟨n, l, m, cs⟩ => ⟨n, l, m, horizMergeAux ∅ cs⟩

/-- Left-to-right sibling horizontal-merge pass accumulating older siblings' states in `seen`. -/
def horizMergeAux [DecidableEq Q] (seen : Finset Q) :
    List (SafraNode Q) → List (SafraNode Q)
  | [] => []
  | c :: cs =>
    let c' := removeStates seen (horizontalMerge c)
    c' :: horizMergeAux (seen ∪ c'.label) cs
end

@[simp] theorem horizontalMerge_mk [DecidableEq Q] (n : ℕ) (l : Finset Q) (m : Bool)
    (cs : List (SafraNode Q)) :
    (⟨n, l, m, cs⟩ : SafraNode Q).horizontalMerge = ⟨n, l, m, horizMergeAux ∅ cs⟩ := by rfl

@[simp] theorem horizMergeAux_nil [DecidableEq Q] (seen : Finset Q) :
    horizMergeAux seen ([] : List (SafraNode Q)) = [] := by rfl

@[simp] theorem horizMergeAux_cons [DecidableEq Q] (seen : Finset Q) (c : SafraNode Q)
    (cs : List (SafraNode Q)) :
    horizMergeAux seen (c :: cs) =
      let c' := removeStates seen (horizontalMerge c)
      c' :: horizMergeAux (seen ∪ c'.label) cs := by rfl

@[simp] theorem label_horizontalMerge [DecidableEq Q] (t : SafraNode Q) :
    t.horizontalMerge.label = t.label := by cases t; rfl

private theorem horizMerge_spec [DecidableEq Q] {maxName : ℕ} (t : SafraNode Q) :
    everyNode (PowersetInv maxName) t →
      t.horizontalMerge.names = t.names ∧ everyNode (MergeInv maxName) t.horizontalMerge := by
  refine @SafraNode.rec Q
    (fun t ↦ everyNode (PowersetInv maxName) t →
      t.horizontalMerge.names = t.names ∧ everyNode (MergeInv maxName) t.horizontalMerge)
    (fun cs ↦ ∀ seen : Finset Q, (∀ c ∈ cs, everyNode (PowersetInv maxName) c) →
      (horizMergeAux seen cs).flatMap names = cs.flatMap names ∧
      (∀ c' ∈ horizMergeAux seen cs, Disjoint seen c'.label) ∧
      (∀ c' ∈ horizMergeAux seen cs, ∃ c ∈ cs, c'.label ⊆ c.label) ∧
      (horizMergeAux seen cs).Pairwise (fun c₁ c₂ ↦ Disjoint c₁.label c₂.label) ∧
      (∀ c' ∈ horizMergeAux seen cs, everyNode (MergeInv maxName) c'))
    ?_ ?_ ?_ t
  · intro n l m cs ihcs hev; rw [everyNode_iff] at hev
    obtain ⟨hnames, _, hsub, hpair, hevcs⟩ := ihcs ∅ hev.2
    refine ⟨by simp [horizontalMerge, names_mk, hnames], ?_⟩
    rw [horizontalMerge, everyNode_iff]
    refine ⟨⟨⟨hev.1.1, hev.1.2.1, fun c' hc' ↦ ?_, hev.1.2.2.2⟩, hpair⟩, hevcs⟩
    rcases hsub c' hc' with ⟨c, hc, hlc⟩; exact Finset.Subset.trans hlc (hev.1.2.2.1 c hc)
  · intro _ _; exact ⟨rfl, by simp [horizMergeAux], by simp [horizMergeAux],
      List.Pairwise.nil, by simp [horizMergeAux]⟩
  · intro c cs ihc ihcs seen hevl
    simp only [horizMergeAux, List.flatMap_cons]
    obtain ⟨hc_names, hc_ev⟩ := ihc (hevl c List.mem_cons_self)
    set c' := removeStates seen (horizontalMerge c)
    have hc'_disj : Disjoint seen c'.label := by
      rw [label_removeStates]; exact disjoint_sdiff_self_right
    have hc'_sub : c'.label ⊆ c.label := by
      rw [label_removeStates, label_horizontalMerge]; exact Finset.sdiff_subset
    obtain ⟨hrest_n, hrest_d, hrest_s, hrest_p, hrest_e⟩ :=
      ihcs (seen ∪ c'.label) fun d hd ↦ hevl d (List.mem_cons_of_mem c hd)
    refine ⟨by rw [names_removeStates, hc_names, hrest_n], ?_, ?_, ?_, ?_⟩
    · intro d hd; rcases List.mem_cons.mp hd with rfl | hdr
      exacts [hc'_disj, (Finset.disjoint_union_left.mp (hrest_d d hdr)).1]
    · intro d hd; rcases List.mem_cons.mp hd with rfl | hdr
      · exact ⟨c, List.mem_cons_self, hc'_sub⟩
      · rcases hrest_s d hdr with ⟨e, he, hle⟩; exact ⟨e, List.mem_cons_of_mem c he, hle⟩
    · rw [List.pairwise_cons]
      exact ⟨fun d hd ↦ (Finset.disjoint_union_left.mp (hrest_d d hd)).2, hrest_p⟩
    · intro d hd; rcases List.mem_cons.mp hd with rfl | hdr
      exacts [removeStates_inv seen hc_ev, hrest_e d hdr]

mutual
/-- Step (5): recursively prune every node whose `label` is empty. -/
def pruneEmpty [DecidableEq Q] : SafraNode Q → Option (SafraNode Q)
  | ⟨n, l, m, cs⟩ => if l.Nonempty then some ⟨n, l, m, pruneEmptyList cs⟩ else none

private def pruneEmptyList [DecidableEq Q] : List (SafraNode Q) → List (SafraNode Q)
  | [] => []
  | c :: cs =>
    match c.pruneEmpty with | some c' => c' :: pruneEmptyList cs | none => pruneEmptyList cs
end

private theorem pruneEmptyList_eq [DecidableEq Q] (cs : List (SafraNode Q)) :
    pruneEmptyList cs = cs.filterMap pruneEmpty := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases hc : c.pruneEmpty <;> simp [pruneEmptyList, hc, ih]

@[simp] theorem pruneEmpty_mk [DecidableEq Q] (n : ℕ) (l : Finset Q) (m : Bool)
    (cs : List (SafraNode Q)) :
    (⟨n, l, m, cs⟩ : SafraNode Q).pruneEmpty =
      if l.Nonempty then some ⟨n, l, m, cs.filterMap pruneEmpty⟩ else none := by
  simp [pruneEmpty, pruneEmptyList_eq]

theorem pruneEmpty_eq_none_iff [DecidableEq Q] (t : SafraNode Q) :
    t.pruneEmpty = none ↔ t.label = ∅ := by
  cases t; simp [pruneEmpty, Finset.not_nonempty_iff_eq_empty]

private theorem pruneEmpty_spec [DecidableEq Q] {maxName : ℕ} (t : SafraNode Q) :
    everyNode (MergeInv maxName) t → ∀ t', t.pruneEmpty = some t' →
      t'.label = t.label ∧ List.Sublist t'.names t.names ∧ everyNode (PruneInv maxName) t' := by
  refine @SafraNode.rec Q
    (fun t ↦ everyNode (MergeInv maxName) t → ∀ t', t.pruneEmpty = some t' →
      t'.label = t.label ∧ List.Sublist t'.names t.names ∧ everyNode (PruneInv maxName) t')
    (fun cs ↦ (∀ c ∈ cs, everyNode (MergeInv maxName) c) →
      cs.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.label c₂.label) →
      List.Sublist ((pruneEmptyList cs).flatMap names) (cs.flatMap names) ∧
      (∀ c' ∈ pruneEmptyList cs, ∃ c ∈ cs, c'.label = c.label) ∧
      (pruneEmptyList cs).Pairwise (fun c₁ c₂ ↦ Disjoint c₁.label c₂.label) ∧
      (∀ c' ∈ pruneEmptyList cs, everyNode (PruneInv maxName) c'))
    ?_ ?_ ?_ t
  · intro n l m cs ihcs hev t' ht'
    rw [everyNode_iff] at hev; simp only [pruneEmpty] at ht'; split_ifs at ht' with hl
    obtain rfl : ⟨n, l, m, pruneEmptyList cs⟩ = t' := Option.some.inj ht'
    obtain ⟨hsub, hlab, hpair, hevcs'⟩ := ihcs hev.2 hev.1.2
    refine ⟨rfl, by rw [names_mk, names_mk]; exact List.Sublist.cons_cons n hsub, ?_⟩
    rw [everyNode_iff]
    refine ⟨⟨⟨⟨hev.1.1.1, hev.1.1.2.1, fun c' hc' ↦ ?_, hev.1.1.2.2.2⟩, hpair⟩, hl⟩, hevcs'⟩
    rcases hlab c' hc' with ⟨c, hc, hlc⟩; rw [hlc]; exact hev.1.1.2.2.1 c hc
  · intro _ _; exact ⟨List.Sublist.refl _, by simp [pruneEmptyList], List.Pairwise.nil,
      by simp [pruneEmptyList]⟩
  · intro c cs ihc ihcs hevl hpair
    rw [List.pairwise_cons] at hpair
    obtain ⟨hsub_r, hlab_r, hpair_r, hev_r⟩ :=
      ihcs (fun d hd ↦ hevl d (List.mem_cons_of_mem c hd)) hpair.2
    simp only [pruneEmptyList, List.flatMap_cons]
    cases hpc : c.pruneEmpty with
    | none =>
      refine ⟨List.Sublist.trans hsub_r (List.sublist_append_right _ _), ?_, hpair_r, hev_r⟩
      intro d hd; rcases hlab_r d hd with ⟨e, he, hle⟩; exact ⟨e, List.mem_cons_of_mem c he, hle⟩
    | some c' =>
      obtain ⟨hlc', hnames_c', hev_c'⟩ := ihc (hevl c List.mem_cons_self) c' hpc
      refine ⟨List.Sublist.append hnames_c' hsub_r, ?_, ?_, ?_⟩
      · intro d hd; rcases List.mem_cons.mp hd with rfl | hdr
        · exact ⟨c, List.mem_cons_self, hlc'⟩
        · rcases hlab_r d hdr with ⟨e, he, hle⟩; exact ⟨e, List.mem_cons_of_mem c he, hle⟩
      · rw [List.pairwise_cons]
        exact ⟨fun d hd ↦ by
          rcases hlab_r d hd with ⟨e, he, hle⟩; rw [hlc', hle]; exact hpair.1 e he, hpair_r⟩
      · intro d hd; rcases List.mem_cons.mp hd with rfl | hdr; exacts [hev_c', hev_r d hdr]

/-- Step (6): vertically merge every node whose nonempty surviving children cover its label,
collapsing its children to `[]` and setting `marked := true`. -/
def verticalMerge [DecidableEq Q] : SafraNode Q → SafraNode Q
  | ⟨n, l, m, cs⟩ =>
    let cs' := cs.map verticalMerge
    if !cs'.isEmpty && (cs'.foldl (fun acc c ↦ acc ∪ c.label) ∅ == l) then
      ⟨n, l, true, []⟩
    else ⟨n, l, m, cs'⟩

@[simp, grind =]
theorem verticalMerge_mk [DecidableEq Q] (n : ℕ) (l : Finset Q) (m : Bool)
    (cs : List (SafraNode Q)) :
    (⟨n, l, m, cs⟩ : SafraNode Q).verticalMerge =
      let cs' := cs.map verticalMerge
      if !cs'.isEmpty && (cs'.foldl (fun acc c ↦ acc ∪ c.label) ∅ == l) then
        ⟨n, l, true, []⟩
      else ⟨n, l, m, cs'⟩ := by rw [verticalMerge]

theorem label_verticalMerge [DecidableEq Q] (t : SafraNode Q) :
    t.verticalMerge.label = t.label := by
  cases t; rw [verticalMerge_mk]; dsimp only; split_ifs <;> rfl

private theorem names_verticalMerge_sublist [DecidableEq Q] (t : SafraNode Q) :
    List.Sublist t.verticalMerge.names t.names := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [verticalMerge_mk]; dsimp only; split_ifs
    · rw [names_mk, names_mk]; exact List.Sublist.cons_cons n (List.nil_sublist _)
    · rw [names_mk, names_mk]; refine List.Sublist.cons_cons n ?_
      clear ‹¬(!_ && _) = true›
      induction cs with
      | nil => simp
      | cons c cs ihcs =>
        simp only [List.map_cons, List.flatMap_cons]
        exact List.Sublist.append (ih c List.mem_cons_self)
          (ihcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd))

private theorem verticalMerge_isWellFormed [DecidableEq Q] {maxName : ℕ} {t : SafraNode Q}
    (hnodup : t.names.Nodup) (hev : everyNode (PruneInv maxName) t) :
    t.verticalMerge.IsWellFormed maxName := by
  refine isWellFormed_of_everyNode (hnodup.sublist (names_verticalMerge_sublist t)) ?_
  clear hnodup
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [everyNode_iff] at hev; rw [verticalMerge_mk]; dsimp only
    set cs' := cs.map verticalMerge
    by_cases hcond : (!cs'.isEmpty && (cs'.foldl (fun acc c ↦ acc ∪ c.label) ∅ == l)) = true
    · simp only [hcond, ↓reduceIte]; rw [everyNode_iff]
      refine ⟨⟨hev.1.1.1.1, hev.1.1.1.2.1, hev.1.2, ?_, List.Pairwise.nil⟩, by simp⟩
      rw [childrenUnion_leaf]; exact Finset.empty_ssubset.mpr hev.1.2
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; rw [everyNode_iff]
      have hsub_u : (⟨n, l, m, cs'⟩ : SafraNode Q).childrenUnion ⊆ l := by
        intro q hq; rw [mem_childrenUnion_iff] at hq
        rcases hq with ⟨c', hc', hqc⟩; rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
        rw [label_verticalMerge] at hqc; exact hev.1.1.1.2.2.1 c hc hqc
      have hne_u : (⟨n, l, m, cs'⟩ : SafraNode Q).childrenUnion ≠ l := by
        intro heq; cases hcs : cs' with
        | nil => rw [childrenUnion_mk, hcs] at heq; exact hev.1.2.ne_empty heq.symm
        | cons _ _ =>
          apply hcond
          rw [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq]
          exact ⟨by rw [hcs]; simp, by simpa [childrenUnion_mk] using heq⟩
      have hpair' : cs'.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.label c₂.label) := by
        rw [List.pairwise_map]
        exact hev.1.1.2.imp fun hab ↦ by rw [label_verticalMerge, label_verticalMerge]; exact hab
      refine ⟨⟨hev.1.1.1.1, hev.1.1.1.2.1, hev.1.2,
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub_u, hne_u⟩, hpair'⟩, fun c' hc' ↦ ?_⟩
      rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩; exact ih c hc (hev.2 c hc)

mutual
/-- Predicate characterizing which surviving node identifiers `j` receive `marked := true`
during vertical merge when all nodes start unmarked: `j` is the name of a node whose nonempty
children union equals its label, with no strict ancestor satisfying that merge condition. -/
def WillBeMarkedAt [DecidableEq Q] (j : ℕ) : SafraNode Q → Prop
  | ⟨n, l, _, cs⟩ =>
    if !cs.isEmpty ∧ (⟨n, l, false, cs⟩ : SafraNode Q).childrenUnion = l then n = j
    else willBeMarkedAtList j cs

private def willBeMarkedAtList [DecidableEq Q] (j : ℕ) : List (SafraNode Q) → Prop
  | [] => False
  | c :: cs => c.WillBeMarkedAt j ∨ willBeMarkedAtList j cs
end

private theorem willBeMarkedAtList_iff [DecidableEq Q] (j : ℕ) (cs : List (SafraNode Q)) :
    willBeMarkedAtList j cs ↔ ∃ c ∈ cs, c.WillBeMarkedAt j := by
  induction cs <;> simp [willBeMarkedAtList, List.mem_cons, *]

theorem willBeMarkedAt_iff [DecidableEq Q] (j : ℕ) (t : SafraNode Q) :
    t.WillBeMarkedAt j ↔
      if !t.children.isEmpty ∧ t.childrenUnion = t.label then t.name = j
      else ∃ c ∈ t.children, c.WillBeMarkedAt j := by
  cases t; simp [WillBeMarkedAt, willBeMarkedAtList_iff, childrenUnion_mk]

private theorem isMarked_verticalMerge_iff [DecidableEq Q] {t : SafraNode Q}
    (hnodup : t.names.Nodup) (hunm : everyNode (fun u ↦ u.marked = false) t) (j : ℕ) :
    t.verticalMerge.isMarked j = true ↔ t.WillBeMarkedAt j := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [everyNode_iff] at hunm; obtain rfl : m = false := hunm.1
    have hnd_v : (⟨n, l, false, cs⟩ : SafraNode Q).verticalMerge.names.Nodup :=
      hnodup.sublist (names_verticalMerge_sublist ⟨n, l, false, cs⟩)
    rw [willBeMarkedAt_iff]; rw [verticalMerge_mk] at hnd_v ⊢; dsimp only at hnd_v ⊢
    set cs' := cs.map verticalMerge
    have hfold : cs'.foldl (fun acc c ↦ acc ∪ c.label) (∅ : Finset Q) =
        (⟨n, l, false, cs⟩ : SafraNode Q).childrenUnion := by
      ext q; rw [childrenUnion_mk, mem_foldl_union_iff, mem_foldl_union_iff]
      simp only [cs', List.mem_map, exists_exists_and_eq_and, label_verticalMerge]
    have hcond_eq : (!cs'.isEmpty && (cs'.foldl (fun acc c ↦ acc ∪ c.label) ∅ == l)) = true ↔
        !cs.isEmpty ∧ (⟨n, l, false, cs⟩ : SafraNode Q).childrenUnion = l := by
      rw [Bool.and_eq_true, beq_iff_eq, hfold]; simp only [cs', List.isEmpty_map]
    split_ifs with h1 h2 h2
    · rw [isMarked_def]; dsimp only; split_ifs with h <;> simp [h]
    · exact absurd (hcond_eq.mp h1) h2
    · exact absurd (hcond_eq.mpr h2) h1
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hnd_v
      rw [nodup_isMarked_iff hnd_v]
      simp only [Bool.false_eq_true, and_false, false_or, ne_eq]
      rw [names_mk, List.nodup_cons] at hnodup
      constructor
      · rintro ⟨_, c', hc', hcm'⟩; rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
        exact ⟨c, hc, (ih c hc ((List.nodup_flatMap.mp hnodup.2).1 c hc) (hunm.2 c hc)).mp hcm'⟩
      · rintro ⟨c, hc, hwc⟩
        have hcm' := (ih c hc ((List.nodup_flatMap.mp hnodup.2).1 c hc) (hunm.2 c hc)).mpr hwc
        have hmem_j : j ∈ c.verticalMerge.names := by
          by_contra hnot; rw [isMarked_eq_false_of_not_mem_names hnot] at hcm'; cases hcm'
        have hnj : n ≠ j := fun h ↦ by
          subst h; exact hnodup.1
            (List.mem_flatMap.mpr ⟨c, hc, (names_verticalMerge_sublist c).mem hmem_j⟩)
        exact ⟨hnj, c.verticalMerge, List.mem_map_of_mem hc, hcm'⟩

mutual
private def encodePre : SafraNode Q → List (ℕ × Finset Q × Bool × ℕ)
  | ⟨n, l, m, cs⟩ => (n, l, m, cs.length) :: encodePreList cs

private def encodePreList : List (SafraNode Q) → List (ℕ × Finset Q × Bool × ℕ)
  | [] => []
  | c :: cs => encodePre c ++ encodePreList cs
end

private theorem encodePreList_eq (cs : List (SafraNode Q)) :
    encodePreList cs = cs.flatMap encodePre := by
  induction cs <;> simp [encodePreList, List.flatMap_cons, *]

private theorem encodePre_length (t : SafraNode Q) : t.encodePre.length = t.nodeCount := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    rw [encodePre, encodePreList_eq, List.length_cons, List.length_flatMap, nodeCount_mk,
      List.map_congr_left fun c hc ↦ ih c hc, Nat.add_comm]

private theorem encodePre_injective {t₁ t₂ : SafraNode Q} (h : t₁.encodePre = t₂.encodePre) :
    t₁ = t₂ := by
  have haux : ∀ t₁ : SafraNode Q, ∀ t₂ rest₁ rest₂,
      t₁.encodePre ++ rest₁ = t₂.encodePre ++ rest₂ → t₁ = t₂ ∧ rest₁ = rest₂ := by
    refine @SafraNode.rec Q
      (fun t₁ ↦ ∀ t₂ rest₁ rest₂,
        t₁.encodePre ++ rest₁ = t₂.encodePre ++ rest₂ → t₁ = t₂ ∧ rest₁ = rest₂)
      (fun cs₁ ↦ ∀ cs₂ rest₁ rest₂, cs₁.length = cs₂.length →
        encodePreList cs₁ ++ rest₁ = encodePreList cs₂ ++ rest₂ → cs₁ = cs₂ ∧ rest₁ = rest₂)
      ?_ ?_ ?_
    · intro n₁ l₁ m₁ cs₁ ihcs ⟨n₂, l₂, m₂, cs₂⟩ rest₁ rest₂ heq
      simp only [encodePre, List.cons_append, List.cons.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl, rfl, hlen⟩, htail⟩
      obtain ⟨rfl, rfl⟩ := ihcs cs₂ rest₁ rest₂ hlen htail; exact ⟨rfl, rfl⟩
    · intro cs₂ rest₁ rest₂ hlen htail; cases cs₂ with
      | nil => simpa [encodePreList] using htail | cons _ _ => simp at hlen
    · intro c₁ cs₁ ihc ihcs cs₂ rest₁ rest₂ hlen htail; cases cs₂ with
      | nil => simp at hlen
      | cons c₂ cs₂ =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [encodePreList, List.append_assoc] at htail
        obtain ⟨rfl, htail'⟩ :=
          ihc c₂ (encodePreList cs₁ ++ rest₁) (encodePreList cs₂ ++ rest₂) htail
        obtain ⟨rfl, rfl⟩ := ihcs cs₂ rest₁ rest₂ hlen htail'; exact ⟨rfl, rfl⟩
  exact (haux t₁ t₂ [] [] (by simpa using h)).1

private theorem encodePre_bounds [Fintype Q] [DecidableEq Q] {t : SafraNode Q}
    (ht : t.IsWellFormed (2 * Fintype.card Q)) :
    ∀ p ∈ t.encodePre, p.1 < 2 * Fintype.card Q + 1 ∧ p.2.2.2 < Fintype.card Q + 1 := by
  induction t using SafraNode.induction_on with
  | mk n l m cs ih =>
    intro p hp; rw [encodePre, encodePreList_eq, List.mem_cons, List.mem_flatMap] at hp
    rw [isWellFormed_iff] at ht
    rcases hp with rfl | ⟨c, hc, hpc⟩
    · have hlt := children_length_lt_nodeCount ⟨n, l, m, cs⟩
      have hcard := (isWellFormed_iff.mpr ht).nodeCount_le_card
      dsimp only at ht hlt hcard ⊢; exact ⟨by omega, by omega⟩
    · exact ih c hc (ht.2.2.2.2.2.2 c hc) p hpc

end SafraNode

/-! ### Safra Trees, Initial Tree, Transition Step, Finiteness, and Non-Vacuity -/

/-- The type of finite well-formed Safra trees over finite state space `Q`. Here `none`
represents the empty Safra tree (`0` nodes, arising from an empty initial state set or after
all nodes are pruned during a transition), while `some ⟨t, ht⟩` pairs a root `SafraNode Q` with
its well-formedness proof for name bound `2 * Fintype.card Q`. -/
@[expose]
def SafraTree (Q : Type*) [Fintype Q] [DecidableEq Q] : Type _ :=
  Option { t : SafraNode Q // t.IsWellFormed (2 * Fintype.card Q) }

namespace SafraTree

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The empty Safra tree (`0` nodes). -/
def empty : SafraTree Q := none

instance instInhabited : Inhabited (SafraTree Q) := ⟨empty⟩

instance instDecidableEq : DecidableEq (SafraTree Q) :=
  inferInstanceAs (DecidableEq (Option { t : SafraNode Q // t.IsWellFormed (2 * Fintype.card Q) }))

/-- Extract the optional underlying `SafraNode Q` root of a Safra tree. -/
def root? (T : SafraTree Q) : Option (SafraNode Q) := T.map Subtype.val

theorem root?_def (T : SafraTree Q) : T.root? = T.map Subtype.val := by rfl

@[simp, grind =] theorem root?_empty : (empty : SafraTree Q).root? = none := by rfl

@[ext] theorem ext {T₁ T₂ : SafraTree Q} (h : T₁.root? = T₂.root?) : T₁ = T₂ := by
  rcases T₁ with _ | ⟨t₁, ht₁⟩ <;> rcases T₂ with _ | ⟨t₂, ht₂⟩
  · rfl
  · simp [root?] at h
  · simp [root?] at h
  · simp only [root?, Option.map_some, Option.some.injEq] at h; subst h; rfl

/-- Every root node extracted from `T.root?` satisfies
`SafraNode.IsWellFormed (2 * Fintype.card Q)`. -/
theorem isWellFormed_root {T : SafraTree Q} {t : SafraNode Q} (ht : T.root? = some t) :
    t.IsWellFormed (2 * Fintype.card Q) := by
  cases T with
  | none => simp [root?] at ht
  | some s => simp only [root?, Option.map_some,
    Option.some.injEq] at ht; subst ht; exact s.property

/-- Whether node identifier `j` occurs in the Safra tree `T`. -/
def containsName (T : SafraTree Q) (j : ℕ) : Bool :=
  match T.root? with | none => false | some t => t.containsName j

theorem containsName_def (T : SafraTree Q) (j : ℕ) :
    T.containsName j = match T.root? with | none => false | some t => t.containsName j := by rfl

@[simp] theorem containsName_empty (j : ℕ) :
    (empty : SafraTree Q).containsName j = false := by rfl

/-- State label of node `j` in `T`, or `∅` if `T` is empty or `j` is absent. -/
def labelOf (T : SafraTree Q) (j : ℕ) : Finset Q :=
  match T.root? with | none => ∅ | some t => t.labelOf j

theorem labelOf_def (T : SafraTree Q) (j : ℕ) :
    T.labelOf j = match T.root? with | none => ∅ | some t => t.labelOf j := by rfl

@[simp] theorem labelOf_empty (j : ℕ) : (empty : SafraTree Q).labelOf j = ∅ := by rfl

/-- Acceptance marker of node `j` in `T`, or `false` if `T` is empty or `j` is absent. -/
def isMarked (T : SafraTree Q) (j : ℕ) : Bool :=
  match T.root? with | none => false | some t => t.isMarked j

theorem isMarked_def (T : SafraTree Q) (j : ℕ) :
    T.isMarked j = match T.root? with | none => false | some t => t.isMarked j := by rfl

@[simp] theorem isMarked_empty (j : ℕ) : (empty : SafraTree Q).isMarked j = false := by rfl

/-- Total number of nodes in `T` (`0` for `SafraTree.empty`). -/
def nodeCount (T : SafraTree Q) : ℕ :=
  match T.root? with | none => 0 | some t => t.nodeCount

theorem nodeCount_def (T : SafraTree Q) :
    T.nodeCount = match T.root? with | none => 0 | some t => t.nodeCount := by rfl

@[simp] theorem nodeCount_empty : (empty : SafraTree Q).nodeCount = 0 := by rfl

/-- Any Safra tree over `Q` has at most `Fintype.card Q` nodes. -/
theorem nodeCount_le_card (T : SafraTree Q) : T.nodeCount ≤ Fintype.card Q := by
  rw [nodeCount_def]; cases hr : T.root? with
  | none => exact Nat.zero_le _ | some t => exact (isWellFormed_root hr).nodeCount_le_card

/-- Initial Safra tree for initial state set `Q_in`: an unmarked single root named `1` with
label `Q_in` when `Q_in.Nonempty`, and `SafraTree.empty` when `Q_in = ∅`. -/
def init (Q_in : Finset Q) : SafraTree Q :=
  if h : Q_in.Nonempty then
    some ⟨⟨1, Q_in, false, []⟩, by
      have hcard := le_trans (Finset.card_pos.mpr h) (Finset.card_le_univ Q_in)
      rw [SafraNode.isWellFormed_iff]; dsimp only
      refine ⟨le_rfl, by omega, by simp, h, Finset.empty_ssubset.mpr h, by simp, by simp⟩⟩
  else none

theorem init_def (Q_in : Finset Q) :
    (init Q_in).root? = if Q_in.Nonempty then some ⟨1, Q_in, false, []⟩ else none := by
  by_cases h : Q_in.Nonempty <;> simp [init, root?, h]

@[simp] theorem init_empty : init (∅ : Finset Q) = empty := by ext; simp [init_def]

@[simp] theorem init_nonempty {Q_in : Finset Q} (h : Q_in.Nonempty) :
    (init Q_in).root? = some ⟨1, Q_in, false, []⟩ := by simp [init_def, h]

@[simp] theorem containsName_init (Q_in : Finset Q) (j : ℕ) :
    (init Q_in).containsName j = (decide Q_in.Nonempty && decide (j = 1)) := by
  rw [containsName_def, init_def]; by_cases h : Q_in.Nonempty
  · simp only [h, ↓reduceIte, decide_true, Bool.true_and]
    rw [SafraNode.containsName_def]; simp [eq_comm]
  · simp [h]

@[simp] theorem isMarked_init (Q_in : Finset Q) (j : ℕ) : (init Q_in).isMarked j = false := by
  rw [isMarked_def, init_def]; by_cases h : Q_in.Nonempty
  · simp only [h, ↓reduceIte]; rw [SafraNode.isMarked_def]; split_ifs <;> simp
  · simp [h]

private theorem stepRaw_inv (succ : Q → Finset Q) (accept : Finset Q)
    {t : SafraNode Q} (ht : t.IsWellFormed (2 * Fintype.card Q)) (t' : SafraNode Q)
    (ht' : (((t.unmark.spawn (2 * Fintype.card Q) accept).powersetStep
      succ).horizontalMerge.pruneEmpty) = some t') :
    t'.names.Nodup ∧ SafraNode.everyNode (SafraNode.PruneInv (2 * Fintype.card Q)) t' := by
  have h1 := SafraNode.unmark_inv ht
  have hnd1 : t.unmark.names.Nodup := by
    rw [SafraNode.names_unmark]; exact (SafraNode.isWellFormed_iff.mp ht).2.2.1
  have hbnd_aux : ∀ (u : SafraNode Q) (k : ℕ), u.IsWellFormed (2 * Fintype.card Q) →
      k ∈ u.names → 1 ≤ k ∧ k ≤ 2 * Fintype.card Q := by
    intro u; induction u using SafraNode.induction_on with
    | mk n l m cs ih =>
      intro k hu hku; rw [SafraNode.isWellFormed_iff] at hu
      rw [SafraNode.names_mk, List.mem_cons] at hku; rcases hku with rfl | hm
      · exact ⟨hu.1, hu.2.1⟩
      · rcases List.mem_flatMap.mp hm with ⟨c, hc, hkc⟩
        exact ih c hc k (hu.2.2.2.2.2.2 c hc) hkc
  have hbnd1 : ∀ k ∈ t.unmark.names, 1 ≤ k ∧ k ≤ 2 * Fintype.card Q := fun k hk ↦ by
    rw [SafraNode.names_unmark] at hk; exact hbnd_aux t k ht hk
  have hle1 : t.unmark.names.toFinset.card ≤ t.unmark.names.length := List.toFinset_card_le _
  have hnc1 : t.unmark.nodeCount = t.nodeCount := by
    rw [SafraNode.nodeCount_eq_names_length, SafraNode.names_unmark,
      ← SafraNode.nodeCount_eq_names_length]
  have hle2 := ht.nodeCount_le_card; rw [← SafraNode.nodeCount_eq_names_length] at hle1
  have hcard1 : t.unmark.names.toFinset.card + t.unmark.nodeCount ≤ 2 * Fintype.card Q := by omega
  have hsp := SafraNode.spawnAux_spec (2 * Fintype.card Q) accept t.unmark
    t.unmark.names.toFinset (fun k hk ↦ List.mem_toFinset.mpr hk)
    (fun k hk ↦ hbnd1 k (List.mem_toFinset.mp hk)) hnd1 hcard1 h1
  rcases hsp_eq :
      SafraNode.spawnAux (2 * Fintype.card Q) accept t.unmark.names.toFinset t.unmark with
    ⟨t₂, used₂⟩
  rw [hsp_eq] at hsp
  have ht2_eq : t.unmark.spawn (2 * Fintype.card Q) accept = t₂ := by rw [SafraNode.spawn, hsp_eq]
  rw [ht2_eq] at ht'
  have h3 := SafraNode.powersetStep_inv succ hsp.2.2.2.2.2.2
  have hnd3 : (t₂.powersetStep succ).names.Nodup := by
    rw [SafraNode.names_powersetStep]; exact hsp.2.2.2.1
  obtain ⟨hnames4, h4⟩ := SafraNode.horizMerge_spec (t₂.powersetStep succ) h3
  have hnd4 : (t₂.powersetStep succ).horizontalMerge.names.Nodup := by rw [hnames4]; exact hnd3
  have h5 := SafraNode.pruneEmpty_spec _ h4 t' ht'
  exact ⟨hnd4.sublist h5.2.1, h5.2.2⟩

/-- Exact six-step deterministic Safra tree update for transition relation `succ` and accepting
state set `accept`: (1) unmark all nodes, (2) spawn youngest children for nodes meeting `accept`,
(3) apply the powerset transition `succ`, (4) horizontally merge siblings left-to-right, (5) prune
empty-label nodes (returning `SafraTree.empty` if the root becomes empty), and (6) vertically
merge surviving nodes whose nonempty children cover their label. -/
def step (succ : Q → Finset Q) (accept : Finset Q) (T : SafraTree Q) : SafraTree Q :=
  match T with
  | none => none
  | some ⟨t, ht⟩ =>
    match h : (((t.unmark.spawn (2 * Fintype.card Q) accept).powersetStep
        succ).horizontalMerge.pruneEmpty) with
    | none => none
    | some t' =>
      let hi := stepRaw_inv succ accept ht t' h
      some ⟨t'.verticalMerge, SafraNode.verticalMerge_isWellFormed hi.1 hi.2⟩

@[simp] theorem step_empty (succ : Q → Finset Q) (accept : Finset Q) :
    (empty : SafraTree Q).step succ accept = empty := by rfl

theorem root?_step (succ : Q → Finset Q) (accept : Finset Q) (T : SafraTree Q) :
    (T.step succ accept).root? =
      T.root?.bind fun t ↦
        ((((t.unmark.spawn (2 * Fintype.card Q) accept).powersetStep
          succ).horizontalMerge.pruneEmpty).map SafraNode.verticalMerge) := by
  cases T with
  | none => rfl
  | some s => simp only [step, root?, Option.map_some, Option.bind_some]; split <;> simp_all

theorem step_eq_empty_iff (succ : Q → Finset Q) (accept : Finset Q) (T : SafraTree Q) :
    T.step succ accept = empty ↔
      T = empty ∨ ∃ t, T.root? = some t ∧ t.label.biUnion succ = ∅ := by
  have hext : ∀ A B : SafraTree Q, A = B ↔ A.root? = B.root? := fun A B ↦ ⟨congrArg root?, ext⟩
  rw [hext (T.step succ accept) empty, hext T empty, root?_empty, root?_step]
  cases hr : T.root? with
  | none => simp
  | some t =>
    simp only [Option.bind_some, Option.map_eq_none_iff, SafraNode.pruneEmpty_eq_none_iff,
      reduceCtorEq, false_or]
    have hlab : (((t.unmark.spawn (2 * Fintype.card Q) accept).powersetStep
        succ).horizontalMerge.label) = t.label.biUnion succ := by
      have h1 : t.unmark.label = t.label := by cases t; rw [SafraNode.unmark_mk]
      have h2 := SafraNode.label_spawn (2 * Fintype.card Q) accept t.unmark
      have h3 : ((t.unmark.spawn (2 * Fintype.card Q) accept).powersetStep succ).label =
          (t.unmark.spawn (2 * Fintype.card Q) accept).label.biUnion succ := by
        cases t.unmark.spawn (2 * Fintype.card Q) accept; rw [SafraNode.powersetStep_mk]
      rw [SafraNode.label_horizontalMerge, h3, h2, h1]
    rw [hlab]; refine ⟨fun h ↦ ⟨t, rfl, h⟩, fun ⟨_, ht', he⟩ ↦ ?_⟩
    injection ht' with ht'; subst ht'; exact he

theorem step_isMarked_iff (succ : Q → Finset Q) (accept : Finset Q) (T : SafraTree Q) (j : ℕ) :
    (T.step succ accept).isMarked j = true ↔
      ∃ t t', T.root? = some t ∧
        (((t.unmark.spawn (2 * Fintype.card Q) accept).powersetStep
          succ).horizontalMerge.pruneEmpty) = some t' ∧
        t'.WillBeMarkedAt j := by
  rw [isMarked_def, root?_step]
  cases T with
  | none => simp [root?]
  | some s =>
    rcases s with ⟨t, ht⟩
    cases hp : (((t.unmark.spawn (2 * Fintype.card Q) accept).powersetStep
        succ).horizontalMerge.pruneEmpty) with
    | none => simp [root?, hp]
    | some t' =>
      simp only [root?, Option.map_some, Option.bind_some]; rw [hp]; simp only [Option.map_some]
      have hi := stepRaw_inv succ accept ht t' hp
      have hvm := SafraNode.isMarked_verticalMerge_iff hi.1
        (SafraNode.everyNode_mono (fun u hu ↦ hu.1.1.2.2.2) hi.2) j
      rw [hvm]; simp [hp]

/-! ### Finiteness and Non-Vacuity Witnesses -/

private def packTree (t : SafraNode Q) (i : Fin (Fintype.card Q)) :
    Option (Fin (2 * Fintype.card Q + 1) × Finset Q × Bool × Fin (Fintype.card Q + 1)) :=
  t.encodePre[i.val]?.map fun p ↦
    (Fin.ofNat (2 * Fintype.card Q + 1) p.1, p.2.1, p.2.2.1,
      Fin.ofNat (Fintype.card Q + 1) p.2.2.2)

/-- Finiteness of `SafraTree Q` as a `Finite` typeclass witness. -/
theorem finite_safraTree : Finite (SafraTree Q) := by
  let pack : { t : SafraNode Q // t.IsWellFormed (2 * Fintype.card Q) } →
      Fin (Fintype.card Q) →
        Option (Fin (2 * Fintype.card Q + 1) × Finset Q × Bool × Fin (Fintype.card Q + 1)) :=
    fun s ↦ packTree s.val
  have hinj : Function.Injective pack := by
    intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
    apply Subtype.ext; apply SafraNode.encodePre_injective; apply List.ext_getElem?; intro i
    by_cases hi : i < Fintype.card Q
    · have hci := congr_fun heq ⟨i, hi⟩; dsimp only [pack, packTree] at hci
      rcases h1 : t₁.encodePre[i]? with _ | p₁ <;> rcases h2 : t₂.encodePre[i]? with _ | p₂
      · rfl
      · simp_all
      · simp_all
      · rw [h1, h2, Option.map_some, Option.map_some, Option.some.injEq] at hci
        have hb1 := SafraNode.encodePre_bounds ht₁ p₁ (List.mem_of_getElem? h1)
        have hb2 := SafraNode.encodePre_bounds ht₂ p₂ (List.mem_of_getElem? h2)
        have hfst := congrArg (fun x ↦ x.1.val) hci
        have hlst := congrArg (fun x ↦ x.2.2.2.val) hci
        simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hb1.1, Nat.mod_eq_of_lt hb2.1,
          Nat.mod_eq_of_lt hb1.2, Nat.mod_eq_of_lt hb2.2] at hfst hlst
        have hmid1 := congrArg (fun x ↦ x.2.1) hci
        have hmid2 := congrArg (fun x ↦ x.2.2.1) hci
        rcases p₁ with ⟨a₁, b₁, c₁, d₁⟩; rcases p₂ with ⟨a₂, b₂, c₂, d₂⟩
        simp only at hfst hmid1 hmid2 hlst; subst hfst hmid1 hmid2 hlst; rfl
    · have hl1 : t₁.encodePre.length ≤ i := by
        rw [SafraNode.encodePre_length]; exact le_trans ht₁.nodeCount_le_card (Nat.le_of_not_lt hi)
      have hl2 : t₂.encodePre.length ≤ i := by
        rw [SafraNode.encodePre_length]; exact le_trans ht₂.nodeCount_le_card (Nat.le_of_not_lt hi)
      rw [List.getElem?_eq_none hl1, List.getElem?_eq_none hl2]
  have : Finite { t : SafraNode Q // t.IsWellFormed (2 * Fintype.card Q) } :=
    Finite.of_injective pack hinj
  dsimp only [SafraTree]; exact inferInstance

/-- Finiteness of the type `SafraTree Q` of well-formed Safra trees over finite state space `Q`. -/
noncomputable instance instFintype : Fintype (SafraTree Q) :=
  @Fintype.ofFinite (SafraTree Q) finite_safraTree

/-- Non-vacuity witness on `Bool`: starting from `SafraTree.init {false}` yields a vertical
merge marking root `1` with updated label `{false, true}` (contrasting with `SafraTree.empty`),
while starting from `SafraTree.init {false, true}` spawns a surviving child `2` labeled
`{true}`. -/
theorem exists_wellFormed_and_step_witness :
    ∃ (T₁ T₂ : SafraTree Bool) (succ₁ succ₂ : Bool → Finset Bool) (accept₁ accept₂ : Finset Bool),
      T₁ = init {false} ∧ T₁ ≠ empty ∧ (empty : SafraTree Bool).step succ₁ accept₁ = empty ∧
      T₁.isMarked 1 = false ∧ (T₁.step succ₁ accept₁).isMarked 1 = true ∧
      (T₁.step succ₁ accept₁).labelOf 1 = {false, true} ∧
      T₂ = init {false, true} ∧ T₂.nodeCount = 1 ∧ (T₂.step succ₂ accept₂).nodeCount = 2 ∧
      (T₂.step succ₂ accept₂).containsName 2 = true ∧
      (T₂.step succ₂ accept₂).labelOf 2 = {true} := by
  let succ₁ : Bool → Finset Bool := fun _ ↦ {false, true}
  let succ₂ : Bool → Finset Bool := fun b ↦ {b}
  have hnf : SafraNode.nextFresh (2 * Fintype.card Bool) {1} = 2 := by
    have hne : (Finset.Icc 1 (2 * Fintype.card Bool) \ {1}).Nonempty := ⟨2, by simp⟩
    have hmem2 : (2 : ℕ) ∈ Finset.Icc 1 (2 * Fintype.card Bool) \ {1} := by simp
    simp only [SafraNode.nextFresh, hne, ↓reduceDIte]
    exact le_antisymm (Finset.min'_le _ 2 hmem2)
      (Finset.le_min' _ hne 2 fun y hy ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton] at hy; omega)
  have hstep1 : ((init {false}).step succ₁ {false}).root? =
      some ⟨1, {false, true}, true, []⟩ := by
    rw [root?_step, init_nonempty (by simp), Option.bind_some]
    simp only [SafraNode.unmark_mk, List.map_nil, SafraNode.spawn, SafraNode.names_mk,
      List.flatMap_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, SafraNode.spawnAux]
    have hi1 : (({false} : Finset Bool) ∩ {false}).Nonempty := ⟨false, by simp⟩
    simp only [hi1, ↓reduceIte, SafraNode.spawnAuxList, List.nil_append, hnf]
    have hinter1 : ({false} : Finset Bool) ∩ {false} = {false} := Finset.inter_self _
    have hbu1 : (({false} : Finset Bool).biUnion succ₁) = {false, true} := by ext b; simp [succ₁]
    simp only [hinter1, SafraNode.powersetStep_mk, List.map_cons, List.map_nil, hbu1,
      SafraNode.horizontalMerge, SafraNode.horizMergeAux, SafraNode.removeStates,
      Finset.sdiff_empty, SafraNode.pruneEmpty, SafraNode.pruneEmptyList]
    have hne1 : (({false, true} : Finset Bool)).Nonempty := ⟨false, by simp⟩
    simp only [hne1, ↓reduceIte, Option.map_some, SafraNode.verticalMerge_mk,
      List.map_cons, List.map_nil, List.isEmpty_nil, List.isEmpty_cons, Bool.not_true,
      Bool.not_false, Bool.false_and, Bool.false_eq_true, List.foldl_cons, Finset.empty_union,
      List.foldl_nil, Bool.true_and, beq_self_eq_true, ↓reduceIte]
  have hstep2 : ((init ({false, true} : Finset Bool)).step succ₂ {true}).root? =
      some ⟨1, {false, true}, false, [⟨2, {true}, false, []⟩]⟩ := by
    rw [root?_step, init_nonempty (by simp), Option.bind_some]
    simp only [SafraNode.unmark_mk, List.map_nil, SafraNode.spawn, SafraNode.names_mk,
      List.flatMap_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, SafraNode.spawnAux]
    have hi2 : (({false, true} : Finset Bool) ∩ {true}).Nonempty := ⟨true, by simp⟩
    simp only [hi2, ↓reduceIte, SafraNode.spawnAuxList, List.nil_append, hnf]
    have hinter2 : ({false, true} : Finset Bool) ∩ {true} = {true} := by ext b; simp
    have hbu1 : (({false, true} : Finset Bool).biUnion succ₂) = {false, true} := by
      ext b; simp [succ₂]
    have hbu2 : (({true} : Finset Bool).biUnion succ₂) = {true} := by ext b; simp [succ₂]
    simp only [hinter2, SafraNode.powersetStep_mk, List.map_cons, List.map_nil, hbu1, hbu2,
      SafraNode.horizontalMerge, SafraNode.horizMergeAux, SafraNode.removeStates,
      Finset.sdiff_empty, SafraNode.pruneEmpty, SafraNode.pruneEmptyList]
    have hne1 : ({false, true} : Finset Bool).Nonempty := ⟨false, by simp⟩
    have hne2 : ({true} : Finset Bool).Nonempty := ⟨true, by simp⟩
    simp only [hne1, hne2, ↓reduceIte, Option.map_some, Option.some.injEq,
      SafraNode.verticalMerge_mk, List.map_cons, List.map_nil, List.isEmpty_nil, List.isEmpty_cons,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true, List.foldl_cons,
      Finset.empty_union, List.foldl_nil, Bool.true_and, beq_iff_eq]
    split_ifs with h
    · exfalso; have : false ∈ ({true} : Finset Bool) := h ▸ (by simp); simp at this
    · rfl
  refine ⟨init {false}, init {false, true}, succ₁, succ₂, {false}, {true},
    rfl, ?_, step_empty _ _, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg root? h; simp at this
  · simp
  · rw [isMarked_def, hstep1]; exact SafraNode.isMarked_self _
  · rw [labelOf_def, hstep1]; exact SafraNode.labelOf_self _
  · simp [nodeCount_def]
  · rw [nodeCount_def, hstep2]; simp
  · rw [containsName_def, hstep2]; dsimp only; rw [SafraNode.containsName_def]; simp
  · rw [labelOf_def, hstep2]; dsimp only; rw [SafraNode.labelOf_def]; dsimp only
    have h12 : ¬((1 : ℕ) = 2) := by decide
    simp only [h12, ↓reduceIte, List.find?_cons]
    exact SafraNode.labelOf_self _

end SafraTree

end Computability

end
