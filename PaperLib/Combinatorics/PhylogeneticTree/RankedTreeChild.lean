module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Rooted Binary Phylogenetic Networks and Ranked Tree-Child Forward Histories

This module develops the combinatorial and probabilistic foundations of rooted binary phylogenetic
networks on finite acyclic directed graphs, the tree-child condition, and the forward evolutionary
construction of ranked tree-child networks (Bienvenu, Lambert, and Steel, *Random Structures &
Algorithms* 60(4):653–689, 2022), culminating in the canonical realization of every forward
history as a genuine rooted binary tree-child phylogenetic network under standard Lean axioms.

## Main declarations

* `PhylogeneticTree.PhylogeneticNetwork`, `PhylogeneticTree.PhylogeneticNetwork.IsLeaf`,
  `PhylogeneticTree.PhylogeneticNetwork.IsTreeNode`,
  `PhylogeneticTree.PhylogeneticNetwork.IsReticNode`,
  `PhylogeneticTree.PhylogeneticNetwork.IsTreeChild`,
  `PhylogeneticTree.PhylogeneticNetwork.adj_irrefl`: rooted binary phylogenetic networks on
  `Digraph V` with `Digraph.IsAcyclic` and the tree-child property.
* `PhylogeneticTree.LineageSlot`, `PhylogeneticTree.Lineage`, `PhylogeneticTree.EventRecord`,
  `PhylogeneticTree.ForwardHistory`, `PhylogeneticTree.ForwardHistory.card_forwardHistory`,
  `PhylogeneticTree.ForwardHistory.extLineages`, `PhylogeneticTree.ForwardHistory.events`:
  forward-construction evolutionary histories, cardinality `((n - 1)!)^2`, and structural
  invariants.
* `PhylogeneticTree.ForwardHistory.RawVertex`, `PhylogeneticTree.ForwardHistory.isValidVertex`,
  `PhylogeneticTree.ForwardHistory.ForwardVertex`, `PhylogeneticTree.ForwardHistory.srcRaw`,
  `PhylogeneticTree.ForwardHistory.rawEdge`, `PhylogeneticTree.ForwardHistory.consumes`,
  `PhylogeneticTree.ForwardHistory.lineage_unique_consumer`,
  `PhylogeneticTree.ForwardHistory.rawVertexRank`,
  `PhylogeneticTree.ForwardHistory.rawEdge_rank_lt`,
  `PhylogeneticTree.ForwardHistory.toPhylogeneticNetwork`,
  `PhylogeneticTree.ForwardHistory.toPhylogeneticNetwork_isTreeChild`: canonical DAG realization
  of a forward history as a rooted binary tree-child phylogenetic network.
* `PhylogeneticTree.forwardMeasure`, `PhylogeneticTree.instIsProbabilityMeasureForwardMeasure`,
  `PhylogeneticTree.integral_forwardMeasure_eq_sum`: uniform probability measure on
  `ForwardHistory n.1` for `2 ≤ n.1`.

## References

* Michael Fuchs, Hexuan Liu, Tsan-Cheng Yu, *Limit Theorems for Patterns in Ranked Tree-Child
  Networks*, arXiv:2204.07676 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PhylogeneticTree

/-! ### 1. Rooted Binary Phylogenetic Networks and the Tree-Child Condition -/

/-- A rooted, binary phylogenetic network on a finite vertex type `V` with `n` labeled leaves:
a finite acyclic directed graph (`Digraph V` without parallel arcs) in which every vertex is either
the unique root (indegree `0`, outdegree `1`), a leaf (indegree `1`, outdegree `0`), a tree node
(indegree `1`, outdegree `2`), or a reticulation node (indegree `2`, outdegree `1`), with leaves
bijectively labeled by `Fin n`. -/
structure PhylogeneticNetwork (V : Type*) [Fintype V] [DecidableEq V] (n : ℕ) where
  /-- Underlying directed graph of the phylogenetic network. -/
  digraph : Digraph V
  /-- Decidability of directed adjacency. -/
  [decAdj : DecidableRel digraph.Adj]
  /-- Directed acyclicity: no vertex reaches itself along a positive-length directed walk. -/
  acyclic : digraph.IsAcyclic
  /-- The unique root vertex. -/
  root : V
  /-- The root has indegree `0` and outdegree `1`. -/
  root_deg : digraph.inDegree root = 0 ∧ digraph.outDegree root = 1
  /-- The root is the unique vertex of indegree `0` and outdegree `1`. -/
  root_unique : ∀ v : V, digraph.inDegree v = 0 ∧ digraph.outDegree v = 1 → v = root
  /-- Every vertex is a root, leaf, tree node, or reticulation node. -/
  deg_dichotomy :
    ∀ v : V,
      (digraph.inDegree v = 0 ∧ digraph.outDegree v = 1) ∨
        (digraph.inDegree v = 1 ∧ digraph.outDegree v = 0) ∨
        (digraph.inDegree v = 1 ∧ digraph.outDegree v = 2) ∨
        (digraph.inDegree v = 2 ∧ digraph.outDegree v = 1)
  /-- Bijective labeling of the leaves by `Fin n`. -/
  leafEquiv : {v : V // digraph.inDegree v = 1 ∧ digraph.outDegree v = 0} ≃ Fin n

attribute [instance] PhylogeneticNetwork.decAdj

namespace PhylogeneticNetwork

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- A vertex is a leaf if it has indegree `1` and outdegree `0`. -/
def IsLeaf (N : PhylogeneticNetwork V n) (v : V) : Prop :=
  N.digraph.inDegree v = 1 ∧ N.digraph.outDegree v = 0

/-- Unfolding characterization of `PhylogeneticNetwork.IsLeaf`. -/
theorem isLeaf_def (N : PhylogeneticNetwork V n) (v : V) :
    N.IsLeaf v = (N.digraph.inDegree v = 1 ∧ N.digraph.outDegree v = 0) := by rfl

@[simp, grind =]
theorem isLeaf_iff (N : PhylogeneticNetwork V n) (v : V) :
    N.IsLeaf v ↔ N.digraph.inDegree v = 1 ∧ N.digraph.outDegree v = 0 := by rfl

/-- A vertex is a tree node if it has indegree `1` and outdegree `2`. -/
def IsTreeNode (N : PhylogeneticNetwork V n) (v : V) : Prop :=
  N.digraph.inDegree v = 1 ∧ N.digraph.outDegree v = 2

/-- Unfolding characterization of `PhylogeneticNetwork.IsTreeNode`. -/
theorem isTreeNode_def (N : PhylogeneticNetwork V n) (v : V) :
    N.IsTreeNode v = (N.digraph.inDegree v = 1 ∧ N.digraph.outDegree v = 2) := by rfl

@[simp, grind =]
theorem isTreeNode_iff (N : PhylogeneticNetwork V n) (v : V) :
    N.IsTreeNode v ↔ N.digraph.inDegree v = 1 ∧ N.digraph.outDegree v = 2 := by rfl

/-- A vertex is a reticulation node if it has indegree `2` and outdegree `1`. -/
def IsReticNode (N : PhylogeneticNetwork V n) (v : V) : Prop :=
  N.digraph.inDegree v = 2 ∧ N.digraph.outDegree v = 1

/-- Unfolding characterization of `PhylogeneticNetwork.IsReticNode`. -/
theorem isReticNode_def (N : PhylogeneticNetwork V n) (v : V) :
    N.IsReticNode v = (N.digraph.inDegree v = 2 ∧ N.digraph.outDegree v = 1) := by rfl

@[simp, grind =]
theorem isReticNode_iff (N : PhylogeneticNetwork V n) (v : V) :
    N.IsReticNode v ↔ N.digraph.inDegree v = 2 ∧ N.digraph.outDegree v = 1 := by rfl

/-- A phylogenetic network satisfies the tree-child property if every non-leaf vertex has at least
one child that is not a reticulation node. -/
def IsTreeChild (N : PhylogeneticNetwork V n) : Prop :=
  ∀ v : V, ¬ N.IsLeaf v → ∃ w : V, N.digraph.Adj v w ∧ ¬ N.IsReticNode w

/-- Unfolding characterization of `PhylogeneticNetwork.IsTreeChild`. -/
theorem isTreeChild_def (N : PhylogeneticNetwork V n) :
    N.IsTreeChild = ∀ v : V, ¬ N.IsLeaf v → ∃ w : V, N.digraph.Adj v w ∧ ¬ N.IsReticNode w := by
  rfl

@[simp, grind =]
theorem isTreeChild_iff (N : PhylogeneticNetwork V n) :
    N.IsTreeChild ↔ ∀ v : V, ¬ N.IsLeaf v → ∃ w : V, N.digraph.Adj v w ∧ ¬ N.IsReticNode w := by
  rfl

/-- The directed adjacency relation of any phylogenetic network is irreflexive. -/
theorem adj_irrefl (N : PhylogeneticNetwork V n) (v : V) : ¬ N.digraph.Adj v v :=
  N.acyclic.isLoopless.not_adj_self v

end PhylogeneticNetwork

/-! ### 2. Lineages, Events, and Forward-Construction Evolutionary Histories -/

/-- Outgoing lineage slot of an evolutionary event: `b0` and `b1` are the two outgoing lineages of
a branching event, whereas `o0`, `mid`, and `o1` are the left outer, middle (reticulation-child),
and right outer outgoing lineages of a reticulation event. -/
inductive LineageSlot : Type
  | b0 | b1 | o0 | mid | o1
  deriving DecidableEq, Repr

/-- `Fintype` instance on `LineageSlot`. -/
instance LineageSlot.instFintype : Fintype LineageSlot where
  elems := {.b0, .b1, .o0, .mid, .o1}
  complete s := by cases s <;> simp

/-- Whether a lineage slot is one of the two outer slots (`o0` or `o1`) of a reticulation event. -/
@[expose] def LineageSlot.isOuter : LineageSlot → Bool
  | .o0 | .o1 => true
  | _ => false

/-- Whether a lineage slot is the middle slot (`mid`) of a reticulation event. -/
@[expose] def LineageSlot.isMid : LineageSlot → Bool
  | .mid => true
  | _ => false

@[simp] theorem LineageSlot.isOuter_b0 : LineageSlot.b0.isOuter = false := rfl

@[simp] theorem LineageSlot.isOuter_b1 : LineageSlot.b1.isOuter = false := rfl

@[simp] theorem LineageSlot.isOuter_o0 : LineageSlot.o0.isOuter = true := rfl

@[simp] theorem LineageSlot.isOuter_mid : LineageSlot.mid.isOuter = false := rfl

@[simp] theorem LineageSlot.isOuter_o1 : LineageSlot.o1.isOuter = true := rfl

@[simp] theorem LineageSlot.isMid_b0 : LineageSlot.b0.isMid = false := rfl

@[simp] theorem LineageSlot.isMid_b1 : LineageSlot.b1.isMid = false := rfl

@[simp] theorem LineageSlot.isMid_o0 : LineageSlot.o0.isMid = false := rfl

@[simp] theorem LineageSlot.isMid_mid : LineageSlot.mid.isMid = true := rfl

@[simp] theorem LineageSlot.isMid_o1 : LineageSlot.o1.isMid = false := rfl

/-- A lineage in a forward-constructed evolutionary history, identified by the rank of its
producing event and its outgoing slot. -/
abbrev Lineage : Type := ℕ × LineageSlot

/-- An evolutionary event in the forward construction: the initial branching event at rank `0`,
a subsequent branching event attached to a parent lineage, or a reticulation event attached to two
parent lineages. -/
inductive EventRecord : Type
  | initBranch
  | branch (parent : Lineage)
  | retic (parent1 parent2 : Lineage)
  deriving DecidableEq, Repr

/-- Whether an event is a branching event (initial or subsequent). -/
@[expose] def EventRecord.isBranch : EventRecord → Bool
  | .initBranch | .branch _ => true
  | .retic _ _ => false

/-- Whether an event is a reticulation event. -/
@[expose] def EventRecord.isRetic : EventRecord → Bool
  | .retic _ _ => true
  | _ => false

/-- The list of outgoing lineage slots produced by an event. -/
@[expose] def EventRecord.outSlots : EventRecord → List LineageSlot
  | .initBranch | .branch _ => [.b0, .b1]
  | .retic _ _ => [.o0, .mid, .o1]

/-- Whether slot `s` is a valid outgoing slot of event `ev`. -/
@[expose] def EventRecord.validSlot (ev : EventRecord) (s : LineageSlot) : Bool :=
  s ∈ ev.outSlots

/-- The list of parent lineages consumed by an event. -/
@[expose] def EventRecord.parents : EventRecord → List Lineage
  | .initBranch => []
  | .branch p => [p]
  | .retic p1 p2 => [p1, p2]

@[simp] theorem EventRecord.isBranch_initBranch : EventRecord.initBranch.isBranch = true := rfl

@[simp] theorem EventRecord.isBranch_branch (p : Lineage) :
    (EventRecord.branch p).isBranch = true := rfl

@[simp] theorem EventRecord.isBranch_retic (p1 p2 : Lineage) :
    (EventRecord.retic p1 p2).isBranch = false := rfl

@[simp] theorem EventRecord.isRetic_initBranch : EventRecord.initBranch.isRetic = false := rfl

@[simp] theorem EventRecord.isRetic_branch (p : Lineage) :
    (EventRecord.branch p).isRetic = false := rfl

@[simp] theorem EventRecord.isRetic_retic (p1 p2 : Lineage) :
    (EventRecord.retic p1 p2).isRetic = true := rfl

/-- Valid outgoing slots of a branching event are `.b0` and `.b1`. -/
theorem EventRecord.validSlot_of_isBranch {ev : EventRecord} (h : ev.isBranch = true)
    {s : LineageSlot} (hs : s = .b0 ∨ s = .b1) : ev.validSlot s = true := by
  cases ev <;> rcases hs with rfl | rfl <;> simp [isBranch, validSlot, outSlots] at h ⊢

/-- Valid outgoing slots of a reticulation event are `.o0`, `.mid`, and `.o1`. -/
theorem EventRecord.validSlot_of_isRetic {ev : EventRecord} (h : ev.isRetic = true)
    {s : LineageSlot} (hs : s = .o0 ∨ s = .mid ∨ s = .o1) : ev.validSlot s = true := by
  cases ev <;> rcases hs with rfl | rfl | rfl <;> simp [isRetic, validSlot, outSlots] at h ⊢

/-- A forward-construction evolutionary history producing `n` external lineages. Starting from
`init` (the initial branching event with `2` external lineages), each `step h (i, j)` attaches a
branching event to lineage `i` when `i = j`, or a reticulation event to the ordered pair `(i, j)`
of distinct lineages when `i ≠ j`. -/
inductive ForwardHistory : ℕ → Type
  | init : ForwardHistory 2
  | step {k : ℕ} (h : ForwardHistory k) (p : Fin k × Fin k) : ForwardHistory (k + 1)
  deriving DecidableEq

namespace ForwardHistory

/-- Every forward history has at least `2` external lineages. -/
theorem two_le {n : ℕ} (h : ForwardHistory n) : 2 ≤ n := by
  induction h with
  | init => exact le_rfl
  | step _ _ ih => exact Nat.le_succ_of_le ih

/-- There are no forward histories with `0` external lineages. -/
instance instIsEmptyZero : IsEmpty (ForwardHistory 0) := ⟨fun h ↦ by have := h.two_le; omega⟩

/-- There are no forward histories with `1` external lineage. -/
instance instIsEmptyOne : IsEmpty (ForwardHistory 1) := ⟨fun h ↦ by have := h.two_le; omega⟩

/-- Equivalence between `ForwardHistory 2` and `Unit`. -/
def initEquiv : ForwardHistory 2 ≃ Unit where
  toFun _ := ()
  invFun _ := .init
  left_inv h := by cases h with | init => rfl | step h' _ => exact absurd h'.two_le (by omega)
  right_inv _ := rfl

@[simp] theorem initEquiv_apply (h : ForwardHistory 2) : initEquiv h = () := by rfl

@[simp] theorem initEquiv_symm_apply (u : Unit) : initEquiv.symm u = .init := by rfl

/-- Recursive decomposition of `ForwardHistory (k + 1)` for `2 ≤ k`. -/
def stepEquiv {k : ℕ} (hk : 2 ≤ k) :
    ForwardHistory (k + 1) ≃ ForwardHistory k × (Fin k × Fin k) where
  toFun h := match k, h, hk with | _, .step h' p, _ => (h', p) | 1, .init, hk => by omega
  invFun x := .step x.1 x.2
  left_inv h := by cases h with | init => omega | step _ _ => rfl
  right_inv _ := rfl

@[simp]
theorem stepEquiv_apply_step {k : ℕ} (hk : 2 ≤ k) (h : ForwardHistory k) (p : Fin k × Fin k) :
    stepEquiv hk (.step h p) = (h, p) := by rfl

@[simp]
theorem stepEquiv_symm_apply {k : ℕ} (hk : 2 ≤ k) (x : ForwardHistory k × (Fin k × Fin k)) :
    (stepEquiv hk).symm x = .step x.1 x.2 := by rfl

/-- `Fintype` instance on `ForwardHistory n` for every `n : ℕ`. -/
@[instance_reducible] def instFintype : ∀ n : ℕ, Fintype (ForwardHistory n)
  | 0 => Fintype.ofIsEmpty
  | 1 => Fintype.ofIsEmpty
  | 2 => Fintype.ofEquiv Unit initEquiv.symm
  | k + 3 =>
    have := instFintype (k + 2)
    Fintype.ofEquiv (ForwardHistory (k + 2) × (Fin (k + 2) × Fin (k + 2)))
      (stepEquiv (k := k + 2) (by omega)).symm

attribute [instance] instFintype

/-- `ForwardHistory (n + 2)` is nonempty for every `n : ℕ`. -/
instance instNonempty (n : ℕ) : Nonempty (ForwardHistory (n + 2)) := by
  induction n with
  | zero => exact ⟨.init⟩
  | succ k ih => obtain ⟨h⟩ := ih; exact ⟨.step h (⟨0, by omega⟩, ⟨0, by omega⟩)⟩

/-- `ForwardHistory n` is nonempty whenever `2 ≤ n`. -/
theorem nonempty_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nonempty (ForwardHistory n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact inferInstance

/-- The number of forward-construction evolutionary histories with `n ≥ 2` external lineages is
`((n - 1)!)^2`. -/
theorem card_forwardHistory (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (ForwardHistory n) = (n - 1).factorial ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => change Fintype.card (ForwardHistory 2) = 1; rw [Fintype.card_congr initEquiv]; simp
  | succ k ih =>
    have hcard :
        Fintype.card (ForwardHistory (k + 3)) =
          Fintype.card (ForwardHistory (k + 2)) * (k + 2) ^ 2 := by
      rw [Fintype.card_congr (stepEquiv (k := k + 2) (by omega)), Fintype.card_prod,
        Fintype.card_prod, Fintype.card_fin, sq]
    rw [hcard, ih (by omega)]
    have hsub : k + 3 - 1 = k + 2 := by omega
    have hsub' : k + 2 - 1 = k + 1 := by omega
    rw [hsub, hsub', Nat.factorial_succ (k + 1), mul_pow, mul_comm]

/-- The `n` external lineages of a forward history `h : ForwardHistory n`. -/
@[expose] def extLineages : {n : ℕ} → ForwardHistory n → Fin n → Lineage
  | _, .init => fun i ↦ if i.val = 0 then (0, .b0) else (0, .b1)
  | _, .step (k := k) h (i, j) =>
    Fin.lastCases (if i = j then (k - 1, .b1) else (k - 1, .mid)) fun m ↦
      if i = j then if m = i then (k - 1, .b0) else h.extLineages m
      else if m = i then (k - 1, .o0) else if m = j then (k - 1, .o1) else h.extLineages m

/-- The sequence of `n - 1` evolutionary events in `h : ForwardHistory n`, ordered by rank. -/
@[expose] def events : {n : ℕ} → ForwardHistory n → Fin (n - 1) → EventRecord
  | _, .init => fun _ ↦ .initBranch
  | _, .step (k := k) h (i, j) => fun e ↦
    if he : e.val < k - 1 then h.events ⟨e.val, he⟩
    else if i = j then .branch (h.extLineages i)
    else .retic (h.extLineages i) (h.extLineages j)

@[simp] theorem extLineages_init_zero : init.extLineages 0 = (0, .b0) := rfl

@[simp] theorem extLineages_init_one : init.extLineages 1 = (0, .b1) := rfl

@[simp] theorem extLineages_step_last {k : ℕ} (h : ForwardHistory k) (i j : Fin k) :
    (step h (i, j)).extLineages (Fin.last k) =
      if i = j then (k - 1, .b1) else (k - 1, .mid) := by simp [extLineages]

@[simp] theorem extLineages_step_castSucc {k : ℕ} (h : ForwardHistory k) (i j m : Fin k) :
    (step h (i, j)).extLineages (Fin.castSucc m) =
      if i = j then if m = i then (k - 1, .b0) else h.extLineages m
      else if m = i then (k - 1, .o0) else if m = j then (k - 1, .o1) else h.extLineages m := by
  simp [extLineages]

@[simp] theorem events_init (e : Fin 1) : init.events e = .initBranch := rfl

@[simp] theorem events_step_lt {k : ℕ} (h : ForwardHistory k) (i j : Fin k) (e : Fin k)
    (he : e.val < k - 1) : (step h (i, j)).events e = h.events ⟨e.val, he⟩ := by simp [events, he]

@[simp] theorem events_step_last {k : ℕ} (h : ForwardHistory k) (i j : Fin k) :
    (step h (i, j)).events ⟨k - 1, by have := h.two_le; omega⟩ =
      if i = j then .branch (h.extLineages i) else .retic (h.extLineages i) (h.extLineages j) := by
  simp [events]

/-- Every external lineage of `h : ForwardHistory n` originates from an event of rank `< n - 1`. -/
theorem extLineages_fst_lt {n : ℕ} (h : ForwardHistory n) (x : Fin n) :
    (h.extLineages x).1 < n - 1 := by
  induction h with
  | init => rcases x with ⟨v, hv⟩; simp only [extLineages]; split_ifs <;> omega
  | @step k h p ih =>
    rcases p with ⟨i, j⟩; have hk := h.two_le
    refine Fin.lastCases ?_ (fun m ↦ ?_) x
    · simp only [extLineages_step_last]; split_ifs <;> omega
    · simp only [extLineages_step_castSucc]; have hm := ih m; split_ifs <;> omega

/-- All `n` external lineages of a forward history `h : ForwardHistory n` are pairwise distinct. -/
theorem extLineages_injective {n : ℕ} (h : ForwardHistory n) :
    Function.Injective h.extLineages := by
  induction h with
  | init =>
    intro a b hab; rcases a with ⟨va, hva⟩; rcases b with ⟨vb, hvb⟩
    simp only [extLineages] at hab
    by_cases ha : va = 0 <;> by_cases hb : vb = 0 <;> simp [ha, hb] at hab ⊢; omega
  | @step k h p ih =>
    rcases p with ⟨i, j⟩
    have hne : ∀ (m : Fin k) (s : LineageSlot), h.extLineages m ≠ (k - 1, s) := fun m s hc ↦ by
      have hlt := h.extLineages_fst_lt m; rw [hc] at hlt; exact Nat.lt_irrefl _ hlt
    intro a b
    refine Fin.lastCases ?_ (fun m ↦ ?_) a <;> refine Fin.lastCases ?_ (fun m' ↦ ?_) b <;> intro hab
    · rfl
    · simp only [extLineages_step_last, extLineages_step_castSucc] at hab
      split_ifs at hab <;> first | cases hab | exact (hne m' _ hab.symm).elim
    · simp only [extLineages_step_last, extLineages_step_castSucc] at hab
      split_ifs at hab <;> first | cases hab | exact (hne m _ hab).elim
    · simp only [extLineages_step_castSucc] at hab
      refine congrArg Fin.castSucc ?_
      split_ifs at hab <;> first
        | (subst_vars; rfl) | cases hab
        | exact (hne _ _ hab).elim | exact (hne _ _ hab.symm).elim | exact ih hab

/-- Every external lineage carries a valid outgoing slot for its producing event. -/
theorem extLineages_validSlot {n : ℕ} (h : ForwardHistory n) (x : Fin n) :
    (h.events ⟨(h.extLineages x).1, h.extLineages_fst_lt x⟩).validSlot
      (h.extLineages x).2 = true := by
  induction h with
  | init =>
    rcases x with ⟨v, hv⟩
    simp only [extLineages, events, EventRecord.validSlot, EventRecord.outSlots]
    split_ifs <;> simp
  | @step k h p ih =>
    rcases p with ⟨i, j⟩
    refine Fin.lastCases ?_ (fun m ↦ ?_) x
    · simp only [extLineages_step_last]
      split_ifs with hij <;> simp [events, EventRecord.validSlot, EventRecord.outSlots, hij]
    · simp only [extLineages_step_castSucc]
      split_ifs with hij hmi hmj
      · simp [events, EventRecord.validSlot, EventRecord.outSlots, hij]
      · simpa [events, h.extLineages_fst_lt m] using ih m
      · simp [events, EventRecord.validSlot, EventRecord.outSlots, hij]
      · simp [events, EventRecord.validSlot, EventRecord.outSlots, hij]
      · simpa [events, h.extLineages_fst_lt m] using ih m

/-- Event `0` is always the initial branching event, and no later event is `initBranch`. -/
theorem events_eq_initBranch_iff {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1)) :
    h.events e = .initBranch ↔ e.val = 0 := by
  induction h with
  | init => rcases e with ⟨v, hv⟩; simp only [events, true_iff]; omega
  | @step k h p ih =>
    rcases p with ⟨i, j⟩; have hk := h.two_le; have helt : e.val < k := e.isLt
    by_cases he : e.val < k - 1
    · rw [events_step_lt h i j e he]; exact ih ⟨e.val, he⟩
    · have heq : e = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq, events_step_last]; split_ifs <;> simp <;> omega

/-- Every parent lineage of an event `e` originates from an event of strictly smaller rank. -/
theorem event_parent_lt {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1)) {l : Lineage}
    (hl : l ∈ (h.events e).parents) : l.1 < e.val := by
  induction h with
  | init => simp [EventRecord.parents] at hl
  | @step k h p ih =>
    rcases p with ⟨i, j⟩; have hk := h.two_le; have helt : e.val < k := e.isLt
    by_cases he : e.val < k - 1
    · rw [events_step_lt h i j e he] at hl; exact ih ⟨e.val, he⟩ hl
    · have heq : e = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq, events_step_last] at hl; rw [heq]
      split_ifs at hl
      · simp only [EventRecord.parents, List.mem_singleton] at hl
        subst hl; exact h.extLineages_fst_lt i
      · simp only [EventRecord.parents, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> exact h.extLineages_fst_lt _

/-- Every parent lineage of an event `e` carries a valid outgoing slot of its producing event. -/
theorem event_parent_validSlot {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1)) {l : Lineage}
    (hl : l ∈ (h.events e).parents) :
    (h.events ⟨l.1, Nat.lt_trans (h.event_parent_lt e hl) e.isLt⟩).validSlot l.2 = true := by
  induction h with
  | init => simp [EventRecord.parents] at hl
  | @step k h p ih =>
    rcases p with ⟨i, j⟩; have hk := h.two_le; have helt : e.val < k := e.isLt
    by_cases he : e.val < k - 1
    · rw [events_step_lt h i j e he] at hl
      have hlt : l.1 < k - 1 := Nat.lt_trans (h.event_parent_lt ⟨e.val, he⟩ hl) he
      rw [events_step_lt h i j _ hlt]; exact ih ⟨e.val, he⟩ hl
    · have heq : e = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq, events_step_last] at hl
      split_ifs at hl
      · simp only [EventRecord.parents, List.mem_singleton] at hl
        subst hl; rw [events_step_lt h i j _ (h.extLineages_fst_lt i)]
        exact h.extLineages_validSlot i
      · simp only [EventRecord.parents, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · rw [events_step_lt h i j _ (h.extLineages_fst_lt i)]; exact h.extLineages_validSlot i
        · rw [events_step_lt h i j _ (h.extLineages_fst_lt j)]; exact h.extLineages_validSlot j

/-- The two parent lineages of any reticulation event in `h` are distinct. -/
theorem event_retic_parents_ne {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1))
    {p1 p2 : Lineage} (he : h.events e = .retic p1 p2) : p1 ≠ p2 := by
  induction h with
  | init => simp at he
  | @step k h p ih =>
    rcases p with ⟨i, j⟩; have hk := h.two_le; have helt : e.val < k := e.isLt
    by_cases hlt : e.val < k - 1
    · rw [events_step_lt h i j e hlt] at he; exact ih ⟨e.val, hlt⟩ he
    · have heq : e = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq, events_step_last] at he
      by_cases hij : i = j
      · simp [hij] at he
      · simp only [hij, ↓reduceIte, EventRecord.retic.injEq] at he
        rcases he with ⟨rfl, rfl⟩; exact fun hEq ↦ hij (h.extLineages_injective hEq)

/-! ### 3. Canonical DAG Realization as a Tree-Child Phylogenetic Network -/

/-- Ambient vertex type for the DAG realization of a forward history with `n` leaves: the root,
`n` leaves, one tree node per branching event, and two parent tree nodes plus one reticulation
node per reticulation event. -/
inductive RawVertex (n : ℕ) : Type
  | root
  | leaf (i : Fin n)
  | branchNode (e : Fin (n - 1))
  | reticLeft (e : Fin (n - 1))
  | reticRight (e : Fin (n - 1))
  | reticMid (e : Fin (n - 1))
  deriving DecidableEq

/-- `Fintype` instance on `RawVertex n`. -/
instance instFintypeRawVertex (n : ℕ) : Fintype (RawVertex n) :=
  Fintype.ofEquiv
    (Unit ⊕ Fin n ⊕ Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin (n - 1))
    { toFun
        | Sum.inl () => .root
        | Sum.inr (Sum.inl i) => .leaf i
        | Sum.inr (Sum.inr (Sum.inl e)) => .branchNode e
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl e))) => .reticLeft e
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))) => .reticRight e
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr e)))) => .reticMid e
      invFun
        | .root => Sum.inl ()
        | .leaf i => Sum.inr (Sum.inl i)
        | .branchNode e => Sum.inr (Sum.inr (Sum.inl e))
        | .reticLeft e => Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))
        | .reticRight e => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl e))))
        | .reticMid e => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr e))))
      left_inv x := by rcases x with _ | _ | _ | _ | _ | _ <;> rfl
      right_inv v := by cases v <;> rfl }

/-- Predicate picking out the vertices of `RawVertex n` present in the network realized by `h`. -/
@[expose] def isValidVertex {n : ℕ} (h : ForwardHistory n) : RawVertex n → Bool
  | .root | .leaf _ => true
  | .branchNode e => (h.events e).isBranch
  | .reticLeft e | .reticRight e | .reticMid e => (h.events e).isRetic

/-- The vertex type of the phylogenetic network realized by a forward history `h`. -/
abbrev ForwardVertex {n : ℕ} (h : ForwardHistory n) : Type :=
  {v : RawVertex n // h.isValidVertex v = true}

/-- The source vertex of a lineage `l` in `RawVertex n`, or `none` if `l.1 ≥ n - 1`. -/
@[expose] def srcRaw (n : ℕ) (l : Lineage) : Option (RawVertex n) :=
  if hl : l.1 < n - 1 then
    let e : Fin (n - 1) := ⟨l.1, hl⟩
    match l.2 with
    | .b0 | .b1 => some (.branchNode e)
    | .o0 => some (.reticLeft e)
    | .o1 => some (.reticRight e)
    | .mid => some (.reticMid e)
  else none

/-- The directed arc relation on `RawVertex n` induced by `h : ForwardHistory n`. -/
@[expose] def rawEdge {n : ℕ} (h : ForwardHistory n) (u v : RawVertex n) : Prop :=
  match v with
  | .root => False
  | .leaf i => srcRaw n (h.extLineages i) = some u
  | .branchNode e =>
    match h.events e with
    | .initBranch => u = .root
    | .branch p => srcRaw n p = some u
    | .retic _ _ => False
  | .reticLeft e =>
    match h.events e with | .retic p1 _ => srcRaw n p1 = some u | _ => False
  | .reticRight e =>
    match h.events e with | .retic _ p2 => srcRaw n p2 = some u | _ => False
  | .reticMid e => (h.events e).isRetic = true ∧ (u = .reticLeft e ∨ u = .reticRight e)

/-- Decidability of `rawEdge h`. -/
instance instDecidableRelRawEdge {n : ℕ} (h : ForwardHistory n) : DecidableRel h.rawEdge := by
  intro u v
  cases v with
  | root => exact isFalse id
  | leaf _ | reticMid _ => dsimp only [rawEdge]; infer_instance
  | branchNode e | reticLeft e | reticRight e =>
    dsimp only [rawEdge]; cases h.events e <;> infer_instance

/-- Whether a vertex `v : ForwardVertex h` consumes the lineage `l` (either as a leaf or as a
parent input of an event). -/
@[expose] def consumes {n : ℕ} (h : ForwardHistory n) (l : Lineage) (v : ForwardVertex h) : Prop :=
  match v.val with
  | .leaf i => h.extLineages i = l
  | .branchNode e => h.events e = .branch l
  | .reticLeft e => ∃ p2, h.events e = .retic l p2
  | .reticRight e => ∃ p1, h.events e = .retic p1 l
  | _ => False

/-- A vertex consumes at most one lineage. -/
theorem consumes_unique_lineage {n : ℕ} (h : ForwardHistory n) {l1 l2 : Lineage}
    {v : ForwardVertex h} (h1 : h.consumes l1 v) (h2 : h.consumes l2 v) : l1 = l2 := by
  rcases v with ⟨vr, _⟩
  cases vr with
  | root | reticMid _ => exact False.elim h1
  | leaf _ => exact h1.symm.trans h2
  | branchNode _ => dsimp [consumes] at h1 h2; rw [h1] at h2; injection h2
  | reticLeft _ | reticRight _ =>
    rcases h1 with ⟨_, hp1⟩; rcases h2 with ⟨_, hp2⟩; rw [hp1] at hp2; injection hp2

/-- No reticulation node consumes a lineage directly (its parents are `reticLeft` and
`reticRight`). -/
theorem not_consumes_reticMid {n : ℕ} (h : ForwardHistory n) (l : Lineage) (e : Fin (n - 1))
    (he : h.isValidVertex (.reticMid e) = true) : ¬ h.consumes l ⟨.reticMid e, he⟩ := id

private def stepConsumer {k : ℕ} (h : ForwardHistory k) (i j : Fin k)
    (v : ForwardVertex h) : ForwardVertex (step h (i, j)) :=
  have hk := h.two_le
  match v with
  | ⟨.root, _⟩ => ⟨.root, rfl⟩
  | ⟨.leaf m, _⟩ =>
    if hij : i = j then
      if m = i then ⟨.branchNode ⟨k - 1, by omega⟩, by simp [isValidVertex, hij]⟩
      else ⟨.leaf (Fin.castSucc m), rfl⟩
    else
      if m = i then ⟨.reticLeft ⟨k - 1, by omega⟩, by simp [isValidVertex, hij]⟩
      else if m = j then ⟨.reticRight ⟨k - 1, by omega⟩, by simp [isValidVertex, hij]⟩
      else ⟨.leaf (Fin.castSucc m), rfl⟩
  | ⟨.branchNode e, hv⟩ => ⟨.branchNode ⟨e.val, by omega⟩, by
      dsimp [isValidVertex] at hv ⊢; rw [events_step_lt h i j _ e.isLt]; exact hv⟩
  | ⟨.reticLeft e, hv⟩ => ⟨.reticLeft ⟨e.val, by omega⟩, by
      dsimp [isValidVertex] at hv ⊢; rw [events_step_lt h i j _ e.isLt]; exact hv⟩
  | ⟨.reticRight e, hv⟩ => ⟨.reticRight ⟨e.val, by omega⟩, by
      dsimp [isValidVertex] at hv ⊢; rw [events_step_lt h i j _ e.isLt]; exact hv⟩
  | ⟨.reticMid e, hv⟩ => ⟨.reticMid ⟨e.val, by omega⟩, by
      dsimp [isValidVertex] at hv ⊢; rw [events_step_lt h i j _ e.isLt]; exact hv⟩

private theorem step_consumes_iff {k : ℕ} (h : ForwardHistory k) (i j : Fin k)
    {l : Lineage} (hl : l.1 < k - 1) (v : ForwardVertex (step h (i, j))) :
    (step h (i, j)).consumes l v ↔
      ∃ v0 : ForwardVertex h, h.consumes l v0 ∧ v = stepConsumer h i j v0 := by
  have hk := h.two_le
  constructor
  · intro hv; rcases v with ⟨vr, _⟩
    cases vr with
    | root | reticMid _ => exact False.elim hv
    | leaf x =>
      refine Fin.lastCases (fun hc ↦ ?_) (fun m hc ↦ ?_) x hv
      · simp only [consumes, extLineages_step_last] at hc
        split_ifs at hc <;> cases hc <;> omega
      · simp only [consumes, extLineages_step_castSucc] at hc
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte] at hc
          by_cases hmi : m = j
          · simp only [hmi, ↓reduceIte] at hc; cases hc; omega
          · simp only [hmi, ↓reduceIte] at hc
            exact ⟨⟨.leaf m, rfl⟩, hc, by ext; simp [stepConsumer, hij, hmi]⟩
        · simp only [hij, ↓reduceIte] at hc
          by_cases hmi : m = i
          · simp only [hmi, ↓reduceIte] at hc; cases hc; omega
          · simp only [hmi, ↓reduceIte] at hc
            by_cases hmj : m = j
            · simp only [hmj, ↓reduceIte] at hc; cases hc; omega
            · simp only [hmj, ↓reduceIte] at hc
              exact ⟨⟨.leaf m, rfl⟩, hc, by ext; simp [stepConsumer, hij, hmi, hmj]⟩
    | branchNode e =>
      have helt : e.val < k := e.isLt
      by_cases he : e.val < k - 1
      · dsimp [consumes] at hv; rw [events_step_lt h i j e he] at hv
        exact ⟨⟨.branchNode ⟨e.val, he⟩, by simp [isValidVertex, hv]⟩, hv, Subtype.ext rfl⟩
      · have heq : e = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        dsimp [consumes] at hv; rw [heq, events_step_last] at hv
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte, EventRecord.branch.injEq] at hv
          exact ⟨⟨.leaf j, rfl⟩, hv, Subtype.ext (by simp [stepConsumer, hij, heq])⟩
        · simp [hij] at hv
    | reticLeft e =>
      have helt : e.val < k := e.isLt
      by_cases he : e.val < k - 1
      · rcases hv with ⟨p2, hp⟩; rw [events_step_lt h i j e he] at hp
        exact ⟨⟨.reticLeft ⟨e.val, he⟩, by simp [isValidVertex, hp]⟩, ⟨p2, hp⟩, Subtype.ext rfl⟩
      · have heq : e = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rcases hv with ⟨_, hp⟩; rw [heq, events_step_last] at hp
        by_cases hij : i = j
        · simp [hij] at hp
        · simp only [hij, ↓reduceIte, EventRecord.retic.injEq] at hp
          exact ⟨⟨.leaf i, rfl⟩, hp.1, Subtype.ext (by simp [stepConsumer, hij, heq])⟩
    | reticRight e =>
      have helt : e.val < k := e.isLt
      by_cases he : e.val < k - 1
      · rcases hv with ⟨p1, hp⟩; rw [events_step_lt h i j e he] at hp
        exact ⟨⟨.reticRight ⟨e.val, he⟩, by simp [isValidVertex, hp]⟩, ⟨p1, hp⟩, Subtype.ext rfl⟩
      · have heq : e = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rcases hv with ⟨_, hp⟩; rw [heq, events_step_last] at hp
        by_cases hij : i = j
        · simp [hij] at hp
        · simp only [hij, ↓reduceIte, EventRecord.retic.injEq] at hp
          exact ⟨⟨.leaf j, rfl⟩, hp.2, Subtype.ext (by simp [stepConsumer, hij, Ne.symm hij, heq])⟩
  · rintro ⟨⟨v0r, _⟩, hv0, rfl⟩
    cases v0r with
    | root | reticMid _ => exact False.elim hv0
    | leaf m =>
      have hm_eq : h.extLineages m = l := hv0
      dsimp only [stepConsumer]
      by_cases hij : i = j
      · simp only [hij, ↓reduceDIte]
        by_cases hmi : m = j
        · simp only [hmi, ↓reduceIte, consumes]; rw [events_step_last]
          simp [hij, ← hmi, hm_eq]
        · simp only [hmi, ↓reduceIte, consumes, extLineages_step_castSucc, hij, hm_eq]
      · simp only [hij, ↓reduceDIte]
        by_cases hmi : m = i
        · subst hmi; simp only [↓reduceIte]; exact ⟨h.extLineages j, by simp [hij, hm_eq]⟩
        · simp only [hmi, ↓reduceIte]
          by_cases hmj : m = j
          · subst hmj; simp only [↓reduceIte]; exact ⟨h.extLineages i, by simp [hij, hm_eq]⟩
          · simp only [hmj, ↓reduceIte, consumes, extLineages_step_castSucc, hij, hmi, hm_eq]
    | branchNode e | reticLeft e | reticRight e =>
      dsimp [stepConsumer, consumes] at hv0 ⊢; rw [events_step_lt h i j _ e.isLt]; exact hv0

/-- Every valid outgoing lineage `(e, s)` of `h : ForwardHistory n` is consumed by a unique vertex
of `ForwardVertex h`: either a unique leaf or a unique input node of a unique later event. -/
theorem lineage_unique_consumer {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1))
    (s : LineageSlot) (hs : (h.events e).validSlot s = true) :
    ∃! v : ForwardVertex h, h.consumes (e.val, s) v := by
  induction h with
  | init =>
    have he0 : e.val = 0 := by omega
    rw [he0]
    have hinit : ∀ (x : Fin 2) (s0 : LineageSlot), init.extLineages x = (0, s0) →
        ∃! v : ForwardVertex init, init.consumes (0, s0) v := by
      intro x s0 hx; refine ⟨⟨.leaf x, rfl⟩, hx, fun v hv ↦ ?_⟩
      rcases v with ⟨vr, _⟩
      cases vr with
      | root | reticMid _ => exact False.elim hv
      | leaf y =>
        exact Subtype.ext (congrArg RawVertex.leaf (init.extLineages_injective (hv.trans hx.symm)))
      | branchNode _ => simp [consumes] at hv
      | reticLeft _ | reticRight _ => rcases hv with ⟨_, hc⟩; simp at hc
    cases s <;> simp [EventRecord.validSlot, EventRecord.outSlots] at hs
    · exact hinit 0 .b0 rfl
    · exact hinit 1 .b1 rfl
  | @step k h p ih =>
    rcases p with ⟨i, j⟩; have hk := h.two_le; have helt : e.val < k := e.isLt
    by_cases he : e.val < k - 1
    · rw [events_step_lt h i j e he] at hs
      obtain ⟨v0, hv0, huniq0⟩ := ih ⟨e.val, he⟩ hs
      refine ⟨stepConsumer h i j v0, (step_consumes_iff h i j he _).mpr ⟨v0, hv0, rfl⟩, ?_⟩
      intro v hv
      obtain ⟨v', hv', rfl⟩ := (step_consumes_iff h i j he v).mp hv
      exact congrArg (stepConsumer h i j) (huniq0 v' hv')
    · have heq : e = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq] at hs ⊢; rw [events_step_last] at hs
      have h_leaf_uniq : ∀ (x : Fin (k + 1)), (step h (i, j)).extLineages x = (k - 1, s) →
          ∃! v : ForwardVertex (step h (i, j)), (step h (i, j)).consumes (k - 1, s) v := by
        intro x hx; refine ⟨⟨.leaf x, rfl⟩, hx, fun v hv ↦ ?_⟩
        rcases v with ⟨vr, _⟩
        cases vr with
        | root | reticMid _ => exact False.elim hv
        | leaf y => exact Subtype.ext (congrArg RawVertex.leaf
            ((step h (i, j)).extLineages_injective (hv.trans hx.symm)))
        | branchNode e' =>
          have hmem : (k - 1, s) ∈ ((step h (i, j)).events e').parents := by
            dsimp [consumes] at hv; rw [hv]; simp [EventRecord.parents]
          have hlt := (step h (i, j)).event_parent_lt e' hmem; omega
        | reticLeft e' | reticRight e' =>
          rcases hv with ⟨_, hp⟩
          have hlt := (step h (i, j)).event_parent_lt e' (l := (k - 1, s))
            (by simp [hp, EventRecord.parents])
          omega
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte] at hs
        cases s <;> simp [EventRecord.validSlot, EventRecord.outSlots] at hs
        · exact h_leaf_uniq (Fin.castSucc i) (by simp [hij])
        · exact h_leaf_uniq (Fin.last k) (by simp [hij])
      · simp only [hij, ↓reduceIte] at hs
        cases s <;> simp [EventRecord.validSlot, EventRecord.outSlots] at hs
        · exact h_leaf_uniq (Fin.castSucc i) (by simp [hij])
        · exact h_leaf_uniq (Fin.last k) (by simp [hij])
        · exact h_leaf_uniq (Fin.castSucc j) (by simp [hij, Ne.symm hij])

private theorem srcRaw_eq_some_iff {n : ℕ} {l : Lineage} {u : RawVertex n} :
    srcRaw n l = some u ↔
      match u with
      | .branchNode e => l = (e.val, .b0) ∨ l = (e.val, .b1)
      | .reticLeft e => l = (e.val, .o0)
      | .reticRight e => l = (e.val, .o1)
      | .reticMid e => l = (e.val, .mid)
      | .root | .leaf _ => False := by
  rcases l with ⟨k, s⟩
  cases u with
  | root | leaf _ =>
    simp only [iff_false]; unfold srcRaw; split_ifs; · cases s <;> simp
    · simp
  | branchNode e =>
    refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h | h <;> cases h <;> simp [srcRaw]⟩
    unfold srcRaw at h; split_ifs at h with hk
    cases s <;> simp only [Option.some.injEq, RawVertex.branchNode.injEq, reduceCtorEq] at h
    · exact Or.inl (Prod.ext (congrArg Fin.val h) rfl)
    · exact Or.inr (Prod.ext (congrArg Fin.val h) rfl)
  | reticLeft e =>
    refine ⟨fun h ↦ ?_, fun h ↦ by cases h; simp [srcRaw]⟩
    unfold srcRaw at h; split_ifs at h with hk
    cases s <;> simp only [Option.some.injEq, RawVertex.reticLeft.injEq, reduceCtorEq] at h
    exact Prod.ext (congrArg Fin.val h) rfl
  | reticRight e =>
    refine ⟨fun h ↦ ?_, fun h ↦ by cases h; simp [srcRaw]⟩
    unfold srcRaw at h; split_ifs at h with hk
    cases s <;> simp only [Option.some.injEq, RawVertex.reticRight.injEq, reduceCtorEq] at h
    exact Prod.ext (congrArg Fin.val h) rfl
  | reticMid e =>
    refine ⟨fun h ↦ ?_, fun h ↦ by cases h; simp [srcRaw]⟩
    unfold srcRaw at h; split_ifs at h with hk
    cases s <;> simp only [Option.some.injEq, RawVertex.reticMid.injEq, reduceCtorEq] at h
    exact Prod.ext (congrArg Fin.val h) rfl

private def srcVertex {n : ℕ} (h : ForwardHistory n) :
    (l : Lineage) → (hl : l.1 < n - 1) →
    ((h.events ⟨l.1, hl⟩).validSlot l.2 = true) → ForwardVertex h
  | (k, .b0), hl, hs | (k, .b1), hl, hs => ⟨.branchNode ⟨k, hl⟩, by
      cases hev : h.events ⟨k, hl⟩ <;>
        simp [isValidVertex, EventRecord.validSlot, EventRecord.outSlots, hev] at hs ⊢⟩
  | (k, .o0), hl, hs => ⟨.reticLeft ⟨k, hl⟩, by
      cases hev : h.events ⟨k, hl⟩ <;>
        simp [isValidVertex, EventRecord.validSlot, EventRecord.outSlots, hev] at hs ⊢⟩
  | (k, .o1), hl, hs => ⟨.reticRight ⟨k, hl⟩, by
      cases hev : h.events ⟨k, hl⟩ <;>
        simp [isValidVertex, EventRecord.validSlot, EventRecord.outSlots, hev] at hs ⊢⟩
  | (k, .mid), hl, hs => ⟨.reticMid ⟨k, hl⟩, by
      cases hev : h.events ⟨k, hl⟩ <;>
        simp [isValidVertex, EventRecord.validSlot, EventRecord.outSlots, hev] at hs ⊢⟩

/-- Strictly increasing topological rank function on `RawVertex n` certifying DAG acyclicity. -/
@[expose] def rawVertexRank (n : ℕ) : RawVertex n → ℕ
  | .root => 0
  | .branchNode e | .reticLeft e | .reticRight e => 3 * e.val + 1
  | .reticMid e => 3 * e.val + 2
  | .leaf _ => 3 * (n - 1) + 1

private theorem rawVertexRank_of_srcRaw {n : ℕ} {l : Lineage} {u : RawVertex n}
    (hu : srcRaw n l = some u) : rawVertexRank n u ≤ 3 * l.1 + 2 := by
  rcases l with ⟨k, s⟩; unfold srcRaw at hu; split_ifs at hu with hl
  cases s <;> simp only [Option.some.injEq] at hu <;> subst hu <;> simp [rawVertexRank]

/-- Every directed arc of `h.rawEdge` strictly increases `rawVertexRank`. -/
theorem rawEdge_rank_lt {n : ℕ} (h : ForwardHistory n) {u v : RawVertex n}
    (he : h.rawEdge u v) : rawVertexRank n u < rawVertexRank n v := by
  cases v with
  | root => exact False.elim he
  | leaf i =>
    have h1 := rawVertexRank_of_srcRaw he; have h2 := h.extLineages_fst_lt i
    change rawVertexRank n u < 3 * (n - 1) + 1; omega
  | branchNode e =>
    dsimp [rawEdge] at he
    cases hev : h.events e with
    | initBranch => rw [hev] at he; subst he; simp [rawVertexRank]
    | branch p =>
      rw [hev] at he; have h1 := rawVertexRank_of_srcRaw he
      have h2 := h.event_parent_lt e (l := p) (by simp [hev, EventRecord.parents])
      change rawVertexRank n u < 3 * e.val + 1; omega
    | retic _ _ => rw [hev] at he; exact False.elim he
  | reticLeft e =>
    dsimp [rawEdge] at he
    cases hev : h.events e with
    | initBranch | branch _ => rw [hev] at he; exact False.elim he
    | retic p1 _ =>
      rw [hev] at he; have h1 := rawVertexRank_of_srcRaw he
      have h2 := h.event_parent_lt e (l := p1) (by simp [hev, EventRecord.parents])
      change rawVertexRank n u < 3 * e.val + 1; omega
  | reticRight e =>
    dsimp [rawEdge] at he
    cases hev : h.events e with
    | initBranch | branch _ => rw [hev] at he; exact False.elim he
    | retic _ p2 =>
      rw [hev] at he; have h1 := rawVertexRank_of_srcRaw he
      have h2 := h.event_parent_lt e (l := p2) (by simp [hev, EventRecord.parents])
      change rawVertexRank n u < 3 * e.val + 1; omega
  | reticMid e => rcases he with ⟨_, rfl | rfl⟩ <;> simp [rawVertexRank]

private theorem rawEdge_from_iff {n : ℕ} (h : ForwardHistory n) (u v : ForwardVertex h) :
    h.rawEdge u.val v.val ↔
      match u.val with
      | .root => v.val = .branchNode ⟨0, by have := h.two_le; omega⟩
      | .leaf _ => False
      | .branchNode e => h.consumes (e.val, .b0) v ∨ h.consumes (e.val, .b1) v
      | .reticLeft e => v.val = .reticMid e ∨ h.consumes (e.val, .o0) v
      | .reticRight e => v.val = .reticMid e ∨ h.consumes (e.val, .o1) v
      | .reticMid e => h.consumes (e.val, .mid) v := by
  rcases u with ⟨ur, hur⟩; rcases v with ⟨vr, _⟩
  cases ur with
  | root =>
    cases vr with
    | root | reticMid _ => simp [rawEdge]
    | leaf _ => simp [rawEdge, srcRaw_eq_some_iff]
    | branchNode e =>
      dsimp [rawEdge]
      cases hev : h.events e with
      | initBranch => simp [Fin.ext_iff, (h.events_eq_initBranch_iff e).mp hev]
      | branch _ | retic _ _ =>
        have hne : e.val ≠ 0 := fun h0 ↦ by
          have := (h.events_eq_initBranch_iff e).mpr h0; rw [hev] at this; cases this
        simp [srcRaw_eq_some_iff, Fin.ext_iff, hne]
    | reticLeft e | reticRight e => dsimp [rawEdge]; cases h.events e <;> simp [srcRaw_eq_some_iff]
  | leaf _ =>
    cases vr with
    | root | reticMid _ => simp [rawEdge]
    | leaf _ => simp [rawEdge, srcRaw_eq_some_iff]
    | branchNode e | reticLeft e | reticRight e =>
      dsimp [rawEdge]; cases h.events e <;> simp [srcRaw_eq_some_iff]
  | branchNode e | reticMid e =>
    cases vr with
    | root | reticMid _ => simp [rawEdge, consumes]
    | leaf _ => simp [rawEdge, consumes, srcRaw_eq_some_iff]
    | branchNode e' | reticLeft e' | reticRight e' =>
      dsimp [rawEdge, consumes]; cases h.events e' <;> simp [srcRaw_eq_some_iff]
  | reticLeft e =>
    cases vr with
    | root => simp [rawEdge, consumes]
    | leaf _ => simp [rawEdge, consumes, srcRaw_eq_some_iff]
    | branchNode e' | reticLeft e' | reticRight e' =>
      dsimp [rawEdge, consumes]; cases h.events e' <;> simp [srcRaw_eq_some_iff]
    | reticMid e' =>
      simp only [rawEdge, consumes, RawVertex.reticLeft.injEq, reduceCtorEq, or_false,
        RawVertex.reticMid.injEq]
      exact ⟨fun ⟨_, h'⟩ ↦ h'.symm, fun h' ↦ ⟨h' ▸ hur, h'.symm⟩⟩
  | reticRight e =>
    cases vr with
    | root => simp [rawEdge, consumes]
    | leaf _ => simp [rawEdge, consumes, srcRaw_eq_some_iff]
    | branchNode e' | reticLeft e' | reticRight e' =>
      dsimp [rawEdge, consumes]; cases h.events e' <;> simp [srcRaw_eq_some_iff]
    | reticMid e' =>
      simp only [rawEdge, consumes, RawVertex.reticRight.injEq, reduceCtorEq, false_or,
        RawVertex.reticMid.injEq, or_false]
      exact ⟨fun ⟨_, h'⟩ ↦ h'.symm, fun h' ↦ ⟨h' ▸ hur, h'.symm⟩⟩

private theorem card_filter_eq_one_of_unique {α : Type*} [Fintype α]
    {p : α → Prop} [DecidablePred p] (a : α) (h : ∀ x, p x ↔ x = a) :
    (Finset.univ.filter p).card = 1 := by
  classical
  have heq : Finset.univ.filter p = {a} := by ext x; simp [h]
  rw [heq, Finset.card_singleton]

private theorem card_filter_eq_two_of_pair {α : Type*} [Fintype α]
    {p : α → Prop} [DecidablePred p] {a b : α} (hab : a ≠ b) (h : ∀ x, p x ↔ x = a ∨ x = b) :
    (Finset.univ.filter p).card = 2 := by
  classical
  have heq : Finset.univ.filter p = {a, b} := by ext x; simp [h]
  rw [heq, Finset.card_pair hab]

private theorem card_srcRaw_eq_one {n : ℕ} (h : ForwardHistory n) (l : Lineage)
    (hl : l.1 < n - 1) (hs : (h.events ⟨l.1, hl⟩).validSlot l.2 = true) :
    (Finset.univ.filter (fun u : ForwardVertex h ↦ srcRaw n l = some u.val)).card = 1 := by
  let u0 := h.srcVertex l hl hs
  have hsrc : srcRaw n l = some u0.val := by
    rcases l with ⟨k, s⟩; cases s <;> simp [srcRaw, u0, srcVertex, hl]
  exact card_filter_eq_one_of_unique u0 fun u ↦ by simp [hsrc, Subtype.ext_iff, eq_comm]

private theorem forward_inDeg {n : ℕ} (h : ForwardHistory n) (v : ForwardVertex h) :
    ({ Adj := fun u w : ForwardVertex h ↦ h.rawEdge u.val w.val } :
      Digraph (ForwardVertex h)).inDegree v =
      match v.val with
      | .root => 0
      | .leaf _ | .branchNode _ | .reticLeft _ | .reticRight _ => 1
      | .reticMid _ => 2 := by
  let D : Digraph (ForwardVertex h) := { Adj u w := h.rawEdge u.val w.val }
  have _ : DecidableRel D.Adj := fun u w ↦ h.instDecidableRelRawEdge u.val w.val
  rw [D.inDegree_eq_card_filter v]
  rcases v with ⟨vr, hvr⟩
  cases vr with
  | root =>
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro u _; simp [D, rawEdge]
  | leaf i =>
    have hf : Finset.univ.filter (fun u : ForwardVertex h ↦ D.Adj u ⟨.leaf i, hvr⟩) =
        Finset.univ.filter (fun u : ForwardVertex h ↦ srcRaw n (h.extLineages i) = some u.val) := by
      ext u; rw [Finset.mem_filter, Finset.mem_filter]; simp [D, rawEdge]
    rw [hf]
    exact h.card_srcRaw_eq_one (h.extLineages i)
      (h.extLineages_fst_lt i) (h.extLineages_validSlot i)
  | branchNode e =>
    dsimp [isValidVertex] at hvr
    cases hev : h.events e with
    | initBranch =>
      exact card_filter_eq_one_of_unique ⟨.root, rfl⟩ fun u ↦ by
        simp [D, rawEdge, hev, Subtype.ext_iff]
    | branch p =>
      have hmem : p ∈ (h.events e).parents := by simp [hev, EventRecord.parents]
      simpa [D, rawEdge, hev] using h.card_srcRaw_eq_one p
        (Nat.lt_trans (h.event_parent_lt e hmem) e.isLt) (h.event_parent_validSlot e hmem)
    | retic _ _ => simp [hev] at hvr
  | reticLeft e =>
    dsimp [isValidVertex] at hvr
    cases hev : h.events e with
    | initBranch | branch _ => simp [hev] at hvr
    | retic p1 _ =>
      have hmem : p1 ∈ (h.events e).parents := by simp [hev, EventRecord.parents]
      simpa [D, rawEdge, hev] using h.card_srcRaw_eq_one p1
        (Nat.lt_trans (h.event_parent_lt e hmem) e.isLt) (h.event_parent_validSlot e hmem)
  | reticRight e =>
    dsimp [isValidVertex] at hvr
    cases hev : h.events e with
    | initBranch | branch _ => simp [hev] at hvr
    | retic _ p2 =>
      have hmem : p2 ∈ (h.events e).parents := by simp [hev, EventRecord.parents]
      simpa [D, rawEdge, hev] using h.card_srcRaw_eq_one p2
        (Nat.lt_trans (h.event_parent_lt e hmem) e.isLt) (h.event_parent_validSlot e hmem)
  | reticMid e =>
    dsimp [isValidVertex] at hvr
    let uL : ForwardVertex h := ⟨.reticLeft e, hvr⟩
    let uR : ForwardVertex h := ⟨.reticRight e, hvr⟩
    have hne : uL ≠ uR := fun hc ↦ by cases congrArg Subtype.val hc
    exact card_filter_eq_two_of_pair hne fun u ↦ by simp [D, rawEdge, hvr, uL, uR, Subtype.ext_iff]

private theorem forward_outDeg {n : ℕ} (h : ForwardHistory n) (u : ForwardVertex h) :
    ({ Adj := fun x w : ForwardVertex h ↦ h.rawEdge x.val w.val } :
      Digraph (ForwardVertex h)).outDegree u =
      match u.val with
      | .root | .reticMid _ => 1
      | .leaf _ => 0
      | .branchNode _ | .reticLeft _ | .reticRight _ => 2 := by
  let D : Digraph (ForwardVertex h) := { Adj x w := h.rawEdge x.val w.val }
  have _ : DecidableRel D.Adj := fun x w ↦ h.instDecidableRelRawEdge x.val w.val
  rw [D.outDegree_eq_card_filter u]
  rcases u with ⟨ur, hur⟩
  cases ur with
  | root =>
    have h0 : 0 < n - 1 := by have := h.two_le; omega
    have hv0 : h.isValidVertex (.branchNode ⟨0, h0⟩) = true := by
      simp [isValidVertex, (h.events_eq_initBranch_iff ⟨0, h0⟩).mpr rfl]
    exact card_filter_eq_one_of_unique ⟨.branchNode ⟨0, h0⟩, hv0⟩ fun w ↦ by
      change h.rawEdge RawVertex.root w.val ↔ _
      rw [h.rawEdge_from_iff ⟨.root, hur⟩ w, Subtype.ext_iff]
  | leaf i =>
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _; change ¬ h.rawEdge (RawVertex.leaf i) w.val
    rw [h.rawEdge_from_iff ⟨.leaf i, hur⟩ w]; exact id
  | branchNode e =>
    obtain ⟨w0, hw0, huniq0⟩ := h.lineage_unique_consumer e .b0
      (EventRecord.validSlot_of_isBranch hur (Or.inl rfl))
    obtain ⟨w1, hw1, huniq1⟩ := h.lineage_unique_consumer e .b1
      (EventRecord.validSlot_of_isBranch hur (Or.inr rfl))
    have hne : w0 ≠ w1 := fun hEq ↦ by
      subst hEq; have := h.consumes_unique_lineage hw0 hw1; simp at this
    exact card_filter_eq_two_of_pair hne fun w ↦ by
      change h.rawEdge (RawVertex.branchNode e) w.val ↔ _
      rw [h.rawEdge_from_iff ⟨.branchNode e, hur⟩ w]
      exact ⟨fun hw ↦ hw.elim (fun h' ↦ Or.inl (huniq0 w h')) (fun h' ↦ Or.inr (huniq1 w h')),
        fun hw ↦ hw.elim (fun h' ↦ Or.inl (h' ▸ hw0)) (fun h' ↦ Or.inr (h' ▸ hw1))⟩
  | reticLeft e =>
    obtain ⟨w0, hw0, huniq0⟩ := h.lineage_unique_consumer e .o0
      (EventRecord.validSlot_of_isRetic hur (Or.inl rfl))
    let wm : ForwardVertex h := ⟨.reticMid e, hur⟩
    have hne : wm ≠ w0 := fun hEq ↦ by rw [← hEq] at hw0; exact h.not_consumes_reticMid _ e hur hw0
    exact card_filter_eq_two_of_pair hne fun w ↦ by
      change h.rawEdge (RawVertex.reticLeft e) w.val ↔ _
      rw [h.rawEdge_from_iff ⟨.reticLeft e, hur⟩ w]
      exact ⟨fun hw ↦ hw.elim (fun h' ↦ Or.inl (Subtype.ext h')) (fun h' ↦ Or.inr (huniq0 w h')),
        fun hw ↦ hw.elim (fun h' ↦ Or.inl (congrArg Subtype.val h')) (fun h' ↦ Or.inr (h' ▸ hw0))⟩
  | reticRight e =>
    obtain ⟨w1, hw1, huniq1⟩ := h.lineage_unique_consumer e .o1
      (EventRecord.validSlot_of_isRetic hur (Or.inr (Or.inr rfl)))
    let wm : ForwardVertex h := ⟨.reticMid e, hur⟩
    have hne : wm ≠ w1 := fun hEq ↦ by rw [← hEq] at hw1; exact h.not_consumes_reticMid _ e hur hw1
    exact card_filter_eq_two_of_pair hne fun w ↦ by
      change h.rawEdge (RawVertex.reticRight e) w.val ↔ _
      rw [h.rawEdge_from_iff ⟨.reticRight e, hur⟩ w]
      exact ⟨fun hw ↦ hw.elim (fun h' ↦ Or.inl (Subtype.ext h')) (fun h' ↦ Or.inr (huniq1 w h')),
        fun hw ↦ hw.elim (fun h' ↦ Or.inl (congrArg Subtype.val h')) (fun h' ↦ Or.inr (h' ▸ hw1))⟩
  | reticMid e =>
    obtain ⟨wm, hwm, huniqm⟩ := h.lineage_unique_consumer e .mid
      (EventRecord.validSlot_of_isRetic hur (Or.inr (Or.inl rfl)))
    exact card_filter_eq_one_of_unique wm fun w ↦ by
      change h.rawEdge (RawVertex.reticMid e) w.val ↔ _
      rw [h.rawEdge_from_iff ⟨.reticMid e, hur⟩ w]; exact ⟨huniqm w, fun h' ↦ h' ▸ hwm⟩

/-- Canonical realization of a forward-construction history `h : ForwardHistory n` as a genuine
rooted binary `PhylogeneticNetwork` on `ForwardVertex h` with `n` labeled leaves. -/
def toPhylogeneticNetwork {n : ℕ} (h : ForwardHistory n) :
    PhylogeneticNetwork (ForwardVertex h) n where
  digraph := { Adj u v := h.rawEdge u.val v.val }
  decAdj u v := h.instDecidableRelRawEdge u.val v.val
  acyclic := Digraph.isAcyclic_iff.mpr fun v hpath ↦ by
    have hlt : ∀ {a b : ForwardVertex h},
        Relation.TransGen (fun u w : ForwardVertex h ↦ h.rawEdge u.val w.val) a b →
        rawVertexRank n a.val < rawVertexRank n b.val := by
      intro a b hab
      induction hab with
      | single h1 => exact h.rawEdge_rank_lt h1
      | tail _ h2 ih => exact Nat.lt_trans ih (h.rawEdge_rank_lt h2)
    exact Nat.lt_irrefl _ (hlt hpath)
  root := ⟨.root, rfl⟩
  root_deg := ⟨h.forward_inDeg ⟨.root, rfl⟩, h.forward_outDeg ⟨.root, rfl⟩⟩
  root_unique v hv := by
    rw [h.forward_inDeg v, h.forward_outDeg v] at hv
    rcases v with ⟨vr, _⟩; cases vr <;> simp_all
  deg_dichotomy v := by
    rw [h.forward_inDeg v, h.forward_outDeg v]; cases v.val <;> simp
  leafEquiv :=
    { toFun := fun v ↦
        match hv : v.val.val with
        | .leaf i => i
        | .root | .branchNode _ | .reticLeft _ | .reticRight _ | .reticMid _ =>
          False.elim (by have hout :=
              v.property.2; rw [h.forward_outDeg v.val, hv] at hout; cases hout)
      invFun := fun i ↦
        ⟨⟨.leaf i, rfl⟩, h.forward_inDeg ⟨.leaf i, rfl⟩, h.forward_outDeg ⟨.leaf i, rfl⟩⟩
      left_inv := fun ⟨⟨vr, hvr⟩, hin, hout⟩ ↦ by
        rw [h.forward_outDeg ⟨vr, hvr⟩] at hout; cases vr <;> simp_all
      right_inv := fun _ ↦ rfl }

/-- Underlying directed graph of `ForwardHistory.toPhylogeneticNetwork`. -/
theorem toPhylogeneticNetwork_digraph {n : ℕ} (h : ForwardHistory n) :
    h.toPhylogeneticNetwork.digraph = { Adj u v := h.rawEdge u.val v.val } := by rfl

@[simp]
theorem toPhylogeneticNetwork_adj {n : ℕ} (h : ForwardHistory n) (u v : ForwardVertex h) :
    h.toPhylogeneticNetwork.digraph.Adj u v ↔ h.rawEdge u.val v.val := by rfl

@[simp]
theorem toPhylogeneticNetwork_root {n : ℕ} (h : ForwardHistory n) :
    h.toPhylogeneticNetwork.root = ⟨.root, rfl⟩ := by rfl

/-- Every forward-construction history realizes a tree-child phylogenetic network. -/
theorem toPhylogeneticNetwork_isTreeChild {n : ℕ} (h : ForwardHistory n) :
    h.toPhylogeneticNetwork.IsTreeChild := by
  rw [PhylogeneticNetwork.isTreeChild_iff]
  intro v hnotleaf
  have hretic_iff : ∀ w : ForwardVertex h,
      h.toPhylogeneticNetwork.IsReticNode w ↔ ∃ e, w.val = .reticMid e := by
    intro w
    rw [PhylogeneticNetwork.isReticNode_iff, toPhylogeneticNetwork_digraph,
      h.forward_inDeg w, h.forward_outDeg w]
    cases w.val <;> simp
  have hnr : ∀ {l : Lineage} {w : ForwardVertex h},
      h.consumes l w → ¬ h.toPhylogeneticNetwork.IsReticNode w := by
    intro l w hw hr
    obtain ⟨e, he⟩ := (hretic_iff w).mp hr
    rcases w with ⟨wr, hwr⟩; dsimp at he; subst he; exact h.not_consumes_reticMid l e hwr hw
  rcases v with ⟨vr, hvr⟩
  cases vr with
  | root =>
    have h0 : 0 < n - 1 := by have := h.two_le; omega
    let w : ForwardVertex h :=
      ⟨.branchNode ⟨0, h0⟩, by simp [isValidVertex, (h.events_eq_initBranch_iff ⟨0, h0⟩).mpr rfl]⟩
    refine ⟨w, (h.rawEdge_from_iff ⟨.root, hvr⟩ w).mpr rfl, ?_⟩
    rw [hretic_iff]; rintro ⟨_, hc⟩; cases hc
  | leaf i =>
    refine (hnotleaf ?_).elim
    rw [PhylogeneticNetwork.isLeaf_iff, toPhylogeneticNetwork_digraph,
      h.forward_inDeg ⟨.leaf i, hvr⟩, h.forward_outDeg ⟨.leaf i, hvr⟩]
    exact ⟨rfl, rfl⟩
  | branchNode e =>
    obtain ⟨w, hw, _⟩ := h.lineage_unique_consumer e .b0
      (EventRecord.validSlot_of_isBranch hvr (Or.inl rfl))
    exact ⟨w, (h.rawEdge_from_iff ⟨.branchNode e, hvr⟩ w).mpr (Or.inl hw), hnr hw⟩
  | reticLeft e =>
    obtain ⟨w, hw, _⟩ := h.lineage_unique_consumer e .o0
      (EventRecord.validSlot_of_isRetic hvr (Or.inl rfl))
    exact ⟨w, (h.rawEdge_from_iff ⟨.reticLeft e, hvr⟩ w).mpr (Or.inr hw), hnr hw⟩
  | reticRight e =>
    obtain ⟨w, hw, _⟩ := h.lineage_unique_consumer e .o1
      (EventRecord.validSlot_of_isRetic hvr (Or.inr (Or.inr rfl)))
    exact ⟨w, (h.rawEdge_from_iff ⟨.reticRight e, hvr⟩ w).mpr (Or.inr hw), hnr hw⟩
  | reticMid e =>
    obtain ⟨w, hw, _⟩ := h.lineage_unique_consumer e .mid
      (EventRecord.validSlot_of_isRetic hvr (Or.inr (Or.inl rfl)))
    exact ⟨w, (h.rawEdge_from_iff ⟨.reticMid e, hvr⟩ w).mpr hw, hnr hw⟩

end ForwardHistory

/-! ### 4. Uniform Probability Measure on Forward Histories -/

/-- Discrete measurable space on `ForwardHistory n`. -/
instance ForwardHistory.instMeasurableSpace (n : ℕ) : MeasurableSpace (ForwardHistory n) := ⊤

/-- Discrete measurable singletons on `ForwardHistory n`. -/
instance ForwardHistory.instMeasurableSingletonClass (n : ℕ) :
    MeasurableSingletonClass (ForwardHistory n) := ⟨fun _ ↦ trivial⟩

/-- Uniform probability measure on `ForwardHistory n.1` for `n : {m : ℕ // 2 ≤ m}`. -/
noncomputable def forwardMeasure (n : {m : ℕ // 2 ≤ m}) : Measure (ForwardHistory n.val) :=
  Measure.uniformOfFinset (Finset.univ : Finset (ForwardHistory n.val))

/-- Unfolding characterization of `forwardMeasure`. -/
theorem forwardMeasure_def (n : {m : ℕ // 2 ≤ m}) :
    forwardMeasure n = Measure.uniformOfFinset (Finset.univ : Finset (ForwardHistory n.val)) := by
  rfl

/-- `forwardMeasure n` is a probability measure for every `n : {m : ℕ // 2 ≤ m}`. -/
instance instIsProbabilityMeasureForwardMeasure (n : {m : ℕ // 2 ≤ m}) :
    IsProbabilityMeasure (forwardMeasure n) where
  measure_univ := by
    have hne : Nonempty (ForwardHistory n.val) := ForwardHistory.nonempty_of_two_le n.property
    have hcard : (Fintype.card (ForwardHistory n.val) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    rw [forwardMeasure_def, Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
    exact ENNReal.div_self hcard (ENNReal.natCast_ne_top _)

/-- Expectation of a real-valued function under `forwardMeasure n` as the uniform finite average
over `ForwardHistory n.1`. -/
theorem integral_forwardMeasure_eq_sum (n : {m : ℕ // 2 ≤ m}) (f : ForwardHistory n.val → ℝ) :
    ∫ h, f h ∂(forwardMeasure n) =
      (∑ h : ForwardHistory n.val, f h) / (Fintype.card (ForwardHistory n.val) : ℝ) := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Measure.real, forwardMeasure_def,
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), Finset.card_univ,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ (div_eq_inv_mul _ _).symm

end PhylogeneticTree
