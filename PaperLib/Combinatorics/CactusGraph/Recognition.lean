/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.CactusGraph.FundamentalCycles

import Mathlib.Tactic.FinCases

/-!
# Linear-Time DFS Recognition of Cactus Graphs

Formalizes adjacency-list representations on `Fin n`, a linear-time $O(|V| + |E|)$ depth-first
search (DFS) cycle-marking decider for cactus graphs, its `Decidable` instance on
`SimpleGraph (Fin n)`, and concrete positive and negative benchmark witnesses:

1. **Adjacency-list representation (`SimpleGraph.IsAdjList`, `SimpleGraph.CactusAdjListGraph`,
   `SimpleGraph.toAdjList`)**: duplicate-free adjacency lists on `Fin n` of total length `2 * |E|`.
2. **Linear-time DFS cycle-marking decider (`SimpleGraph.isCactusDFS`,
   `SimpleGraph.isCactusDFSSteps`, `SimpleGraph.instDecidableIsCactusFin`)**: iterative DFS
   spanning-tree and back-edge cycle marking with `isCactusDFSSteps n adj ≤ 3 * (n + |E| + 1)`
   (`SimpleGraph.isCactusDFSSteps_le`,
   `SimpleGraph.CactusAdjListGraph.isCactusDFSSteps_le_inputSize`)
   and exact correctness (`SimpleGraph.isCactusDFS_eq_true_iff`).
3. **Concrete benchmark witnesses**: `cycleGraph 4` and `twoTriangleCactusFin5` (`true`), and
   `diamondGraph` and `completeGraph (Fin 4)` (`false`).

## Main declarations

- `SimpleGraph.IsAdjList`, `SimpleGraph.CactusAdjListGraph`, `SimpleGraph.toAdjList`,
  `SimpleGraph.IsAdjList.sum_length_eq_two_mul_card_edgeFinset`,
  `SimpleGraph.toCactusAdjListGraph`.
- `SimpleGraph.isCactusDFS`, `SimpleGraph.isCactusDFSSteps`, `SimpleGraph.isCactusDFSSteps_le`,
  `SimpleGraph.isCactusDFS_eq_true_iff`,
  `SimpleGraph.CactusAdjListGraph.isCactusDFS_eq_true_iff`,
  `SimpleGraph.CactusAdjListGraph.isCactusDFSSteps_le_inputSize`,
  `SimpleGraph.instDecidableIsCactusFin`.
- `SimpleGraph.twoTriangleCactusFin5`, `SimpleGraph.isCactusDFS_cycleGraph_four`,
  `SimpleGraph.isCactusDFS_twoTriangleCactusFin5`, `SimpleGraph.isCactusDFS_diamondGraph`,
  `SimpleGraph.isCactusDFS_completeGraph_four`.

## Formalization notes

None.

## References

* René Brandenberg, Paul Stursberg, *Extremal solutions for Network Flow with Differential
  Constraints -- A Generalization of Spanning Trees*, arXiv:2308.07396 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Adjacency-List Graph Representation -/

section AdjListRepresentation

/-- Duplicate-free adjacency-list predicate for `G : SimpleGraph (Fin n)`. -/
def IsAdjList {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n → List (Fin n)) : Prop :=
  (∀ u : Fin n, (adj u).Nodup) ∧ ∀ u v : Fin n, v ∈ adj u ↔ G.Adj u v

theorem isAdjList_def {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n → List (Fin n)) :
    G.IsAdjList adj = ((∀ u : Fin n, (adj u).Nodup) ∧ ∀ u v : Fin n, v ∈ adj u ↔ G.Adj u v) :=
  rfl

@[simp, grind =]
theorem isAdjList_iff {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n → List (Fin n)) :
    G.IsAdjList adj ↔ (∀ u : Fin n, (adj u).Nodup) ∧ ∀ u v : Fin n, v ∈ adj u ↔ G.Adj u v :=
  Iff.rfl

/-- Total adjacency-list length equals `2 * G.edgeFinset.card`. -/
theorem IsAdjList.sum_length_eq_two_mul_card_edgeFinset {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {adj : Fin n → List (Fin n)} (hadj : G.IsAdjList adj) :
    ∑ u : Fin n, (adj u).length = 2 * G.edgeFinset.card := by
  have hdeg : ∀ u : Fin n, (adj u).length = G.degree u := fun u ↦ by
    rw [← List.toFinset_card_of_nodup (hadj.1 u), ← G.card_neighborFinset_eq_degree]
    congr 1; ext v; simp [hadj.2 u v]
  simp_rw [hdeg]; exact G.sum_degrees_eq_twice_card_edges

/-- Canonical computable adjacency list for any decidable finite simple graph on `Fin n`. -/
def toAdjList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun v ↦ decide (G.Adj u v))

theorem isAdjList_toAdjList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.IsAdjList G.toAdjList :=
  ⟨fun u ↦ (List.nodup_finRange n).filter _, fun u v ↦ by simp [toAdjList]⟩

/-- Concrete adjacency-list graph carrier on `Fin numVerts`. -/
structure CactusAdjListGraph : Type where
  /-- Number of vertices `|V|`. -/
  numVerts : ℕ
  /-- Adjacency list of each vertex. -/
  adj : Fin numVerts → List (Fin numVerts)
  /-- Each vertex's adjacency list has no duplicate entries. -/
  nodup : ∀ u, (adj u).Nodup
  /-- No vertex appears in its own adjacency list. -/
  loopless : ∀ u, u ∉ adj u
  /-- Adjacency lists are symmetric across endpoints. -/
  symm : ∀ u v, v ∈ adj u → u ∈ adj v

/-- Underlying `SimpleGraph` determined by a `CactusAdjListGraph`. -/
def CactusAdjListGraph.toSimpleGraph (G : CactusAdjListGraph) : SimpleGraph (Fin G.numVerts) where
  Adj u v := v ∈ G.adj u
  symm := ⟨fun u v h ↦ G.symm u v h⟩
  loopless := ⟨fun u h ↦ G.loopless u h⟩

instance CactusAdjListGraph.instDecidableRelAdj (G : CactusAdjListGraph) :
    DecidableRel G.toSimpleGraph.Adj := fun u v ↦ inferInstanceAs (Decidable (v ∈ G.adj u))

theorem CactusAdjListGraph.isAdjList (G : CactusAdjListGraph) : G.toSimpleGraph.IsAdjList G.adj :=
  ⟨G.nodup, fun _ _ ↦ Iff.rfl⟩

/-- Input size `|V| + 2|E|` of a `CactusAdjListGraph`. -/
def CactusAdjListGraph.inputSize (G : CactusAdjListGraph) : ℕ :=
  G.numVerts + ∑ u : Fin G.numVerts, (G.adj u).length

theorem CactusAdjListGraph.inputSize_eq (G : CactusAdjListGraph) :
    G.inputSize = G.numVerts + 2 * G.toSimpleGraph.edgeFinset.card := by
  rw [CactusAdjListGraph.inputSize, G.isAdjList.sum_length_eq_two_mul_card_edgeFinset]

/-- Converts a decidable `SimpleGraph (Fin n)` to its canonical `CactusAdjListGraph`. -/
def toCactusAdjListGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    CactusAdjListGraph where
  numVerts := n
  adj := G.toAdjList
  nodup := (G.isAdjList_toAdjList).1
  loopless u h := G.loopless.irrefl u ((G.isAdjList_toAdjList).2 u u |>.mp h)
  symm u v h := (G.isAdjList_toAdjList).2 v u |>.mpr (((G.isAdjList_toAdjList).2 u v |>.mp h).symm)

@[simp]
theorem toCactusAdjListGraph_toSimpleGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (toCactusAdjListGraph G).toSimpleGraph = G := by
  ext u v; exact (G.isAdjList_toAdjList).2 u v

end AdjListRepresentation

/-! ### Section 3: Linear-Time DFS Cycle-Marking Recognition Algorithm -/

section DFSCactusRecognition

/-- Vertex visitation state during iterative DFS. -/
inductive DFSColor : Type
  | unvisited | active | finished
  deriving DecidableEq, Repr

/-- Iterative DFS state with parent tree, depths, call stack, back-edges, visited count, and
step counter. -/
structure CactusDFSState (n : ℕ) : Type where
  /-- Current visitation color of each vertex. -/
  color : Fin n → DFSColor
  /-- DFS tree parent of each non-root visited vertex. -/
  parent : Fin n → Option (Fin n)
  /-- DFS tree depth of each visited vertex. -/
  depth : Fin n → ℕ
  /-- Explicit call stack of `(vertex, remainingNeighbors)` frames. -/
  stack : List (Fin n × List (Fin n))
  /-- Collected directed back-edges `(u, w)` discovered during traversal. -/
  backEdges : List (Fin n × Fin n)
  /-- Number of visited vertices discovered so far. -/
  visitedCount : ℕ
  /-- Elementary step counter for linear-time complexity accounting. -/
  steps : ℕ

/-- Initial DFS state starting from root `r : Fin n`. -/
def cactusDfsInit {n : ℕ} (adj : Fin n → List (Fin n)) (r : Fin n) : CactusDFSState n where
  color := fun v ↦ if v = r then .active else .unvisited
  parent := fun _ ↦ none
  depth := fun _ ↦ 0
  stack := [(r, adj r)]
  backEdges := []
  visitedCount := 1
  steps := 1

/-- Single $O(1)$ transition step of iterative DFS on adjacency lists `adj`. -/
def cactusDfsStep {n : ℕ} (adj : Fin n → List (Fin n)) (st : CactusDFSState n) : CactusDFSState n :=
  match st.stack with
  | [] => st
  | (u, []) :: rest =>
    { st with color := Function.update st.color u .finished, stack := rest, steps := st.steps + 1 }
  | (u, w :: ws) :: rest =>
    match st.color w with
    | .unvisited =>
      { color := Function.update st.color w .active
        parent := Function.update st.parent w (some u)
        depth := Function.update st.depth w (st.depth u + 1)
        stack := (w, adj w) :: (u, ws) :: rest
        backEdges := st.backEdges
        visitedCount := st.visitedCount + 1
        steps := st.steps + 1 }
    | .active =>
      let be' := if st.parent u = some w then st.backEdges else (u, w) :: st.backEdges
      { st with stack := (u, ws) :: rest, backEdges := be', steps := st.steps + 1 }
    | .finished => { st with stack := (u, ws) :: rest, steps := st.steps + 1 }

/-- Fuel-bounded iterative DFS loop terminating as soon as `st.stack` is empty. -/
def dfsRunFuel {n : ℕ} (adj : Fin n → List (Fin n)) : ℕ → CactusDFSState n → CactusDFSState n
  | 0, st => st
  | fuel + 1, st => if st.stack.isEmpty then st else dfsRunFuel adj fuel (cactusDfsStep adj st)

/-- Sufficient linear DFS fuel `2 * n + ∑ u, (adj u).length + 1`. -/
def dfsFuel {n : ℕ} (adj : Fin n → List (Fin n)) : ℕ :=
  2 * n + ∑ u : Fin n, (adj u).length + 1

/-- Walks up `parent` pointers from `curr` to `target`, marking traversed tree edges in
`marked` and halting immediately on any overlap. -/
def markPathLoop {n : ℕ} (parent : Fin n → Option (Fin n)) (target : Fin n) :
    ℕ → Fin n → (Fin n → Bool) → ℕ → Bool × (Fin n → Bool) × ℕ
  | 0, _, marked, steps => (false, marked, steps)
  | fuel + 1, curr, marked, steps =>
    if curr = target then (true, marked, steps + 1)
    else match parent curr with
      | none => (false, marked, steps + 1)
      | some p =>
        if marked curr then (false, marked, steps + 1)
        else markPathLoop parent target fuel p (Function.update marked curr true) (steps + 1)

/-- Iterates `markPathLoop` over all back-edges, halting on the first edge conflict. -/
def markBackEdgesLoop {n : ℕ} (parent : Fin n → Option (Fin n)) :
    List (Fin n × Fin n) → (Fin n → Bool) → ℕ → Bool × (Fin n → Bool) × ℕ
  | [], marked, steps => (true, marked, steps)
  | (u, w) :: rest, marked, steps =>
    let res := markPathLoop parent w (n + 1) u marked steps
    if res.1 then markBackEdgesLoop parent rest res.2.1 res.2.2 else res

/-- Combined DFS tree construction and cycle-marking cactus decider returning `(isCactus, steps)`.
-/
def isCactusDFSRun : ∀ (n : ℕ), (Fin n → List (Fin n)) → Bool × ℕ
  | 0, _ => (false, 1)
  | n + 1, adj =>
    let stFinal := dfsRunFuel adj (dfsFuel adj) (cactusDfsInit adj 0)
    if stFinal.visitedCount != n + 1 then (false, stFinal.steps + 1)
    else
      let res := markBackEdgesLoop stFinal.parent stFinal.backEdges (fun _ ↦ false)
        (stFinal.steps + 1)
      (res.1, res.2.2)

/-- Linear-time DFS cactus recognition decider on adjacency lists `adj : Fin n → List (Fin n)`. -/
def isCactusDFS (n : ℕ) (adj : Fin n → List (Fin n)) : Bool := (isCactusDFSRun n adj).1

/-- Total elementary operations executed by `isCactusDFS`. -/
def isCactusDFSSteps (n : ℕ) (adj : Fin n → List (Fin n)) : ℕ := (isCactusDFSRun n adj).2

/-! #### DFS Invariants, Linear Step Bound, and Correctness -/

private def IsParentAncestor {n : ℕ} (parent : Fin n → Option (Fin n)) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (fun x y ↦ parent y = some x)

private def dfsPotential {n : ℕ} (adj : Fin n → List (Fin n)) (st : CactusDFSState n) : ℕ :=
  st.stack.length + (st.stack.map (fun p ↦ p.2.length)).sum +
    ∑ v : Fin n, if st.color v = .unvisited then (adj v).length + 2 else 0

private lemma dfsPotential_pos_of_stack_nonempty {n : ℕ} {adj : Fin n → List (Fin n)}
    {st : CactusDFSState n} (h : st.stack ≠ []) : 0 < dfsPotential adj st := by
  have := List.length_pos_of_ne_nil h; unfold dfsPotential; omega

private lemma sum_ite_update_active {n : ℕ} (adj : Fin n → List (Fin n))
    (c : Fin n → DFSColor) {w : Fin n} (hw : c w = .unvisited) :
    (∑ v : Fin n, if Function.update c w .active v = .unvisited then (adj v).length + 2 else 0) +
        ((adj w).length + 2) =
      ∑ v : Fin n, if c v = .unvisited then (adj v).length + 2 else 0 := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun v : Fin n ↦ if c v = .unvisited then (adj v).length + 2 else 0) (Finset.mem_univ w)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun v : Fin n ↦
      if Function.update c w .active v = .unvisited then (adj v).length + 2 else 0)
    (Finset.mem_univ w)
  have heq : ∑ v ∈ Finset.univ.erase w,
      (if Function.update c w .active v = .unvisited then (adj v).length + 2 else 0) =
    ∑ v ∈ Finset.univ.erase w, (if c v = .unvisited then (adj v).length + 2 else 0) :=
    Finset.sum_congr rfl fun v hv ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  rw [← h1, ← h2, hw, Function.update_self, heq]; simp [add_comm]

private lemma sum_ite_update_finished {n : ℕ} (adj : Fin n → List (Fin n))
    (c : Fin n → DFSColor) {u : Fin n} (hu : c u ≠ .unvisited) :
    (∑ v : Fin n,
        if Function.update c u .finished v = .unvisited then (adj v).length + 2 else 0) =
      ∑ v : Fin n, if c v = .unvisited then (adj v).length + 2 else 0 :=
  Finset.sum_congr rfl fun v _ ↦ by by_cases hv : v = u <;> simp [hv, hu]

private structure DFSInv {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n → List (Fin n))
    (r : Fin n) (st : CactusDFSState n) : Prop where
  root_vis : st.color r ≠ .unvisited
  root_parent : st.parent r = none
  root_depth : st.depth r = 0
  active_iff : ∀ u, st.color u = .active ↔ ∃ rem, (u, rem) ∈ st.stack
  stack_nodup : (st.stack.map Prod.fst).Nodup
  stack_chain : st.stack.IsChain (fun a b ↦ st.parent a.1 = some b.1)
  stack_sub : ∀ p ∈ st.stack, p.2 ⊆ adj p.1 ∧ p.2.Nodup
  parent_adj : ∀ u p, st.parent u = some p →
    G.Adj u p ∧ st.color u ≠ .unvisited ∧ st.color p ≠ .unvisited ∧ st.depth u = st.depth p + 1
  parent_some_iff : ∀ u, st.parent u ≠ none ↔ st.color u ≠ .unvisited ∧ u ≠ r
  backEdges_spec : ∀ p ∈ st.backEdges,
    G.Adj p.1 p.2 ∧ st.parent p.1 ≠ some p.2 ∧ st.depth p.2 < st.depth p.1 ∧
      IsParentAncestor st.parent p.2 p.1 ∧ st.color p.1 ≠ .unvisited ∧ st.color p.2 ≠ .unvisited
  backEdges_not_rem : ∀ p ∈ st.backEdges, ∀ rem, (p.1, rem) ∈ st.stack → p.2 ∉ rem
  backEdges_nodup : (st.backEdges.map (fun p ↦ s(p.1, p.2))).Nodup
  inspected_cov : ∀ u w, st.color u ≠ .unvisited → w ∈ adj u →
    (∀ rem, (u, rem) ∈ st.stack → w ∉ rem) → st.color w ≠ .unvisited ∧
      (st.parent w = some u ∨ st.parent u = some w ∨ (u, w) ∈ st.backEdges ∨ (w, u) ∈ st.backEdges)
  visitedCount_eq : st.visitedCount = (Finset.univ.filter fun v ↦ st.color v ≠ .unvisited).card

private lemma dfsInv_init {n : ℕ} {G : SimpleGraph (Fin n)} {adj : Fin n → List (Fin n)}
    (hadj : G.IsAdjList adj) (r : Fin n) : DFSInv G adj r (cactusDfsInit adj r) where
  root_vis := by simp [cactusDfsInit]
  root_parent := rfl
  root_depth := rfl
  active_iff u := by
    simp only [cactusDfsInit, List.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h; by_cases hur : u = r
      · subst hur; exact ⟨adj u, rfl, rfl⟩
      · simp [hur] at h
    · rintro ⟨_, rfl, _⟩; simp
  stack_nodup := by simp [cactusDfsInit]
  stack_chain := by simp [cactusDfsInit]
  stack_sub p hp := by
    simp only [cactusDfsInit, List.mem_singleton] at hp; rw [hp]
    exact ⟨List.Subset.refl _, hadj.1 r⟩
  parent_adj u p h := by simp [cactusDfsInit] at h
  parent_some_iff u := by
    simp only [cactusDfsInit, ne_eq, not_true_eq_false, false_iff, not_and]
    intro h hne; simp [hne] at h
  backEdges_spec p hp := by simp [cactusDfsInit] at hp
  backEdges_not_rem p hp := by simp [cactusDfsInit] at hp
  backEdges_nodup := by simp [cactusDfsInit]
  inspected_cov u w hu hw hrem := by
    have hur : u = r := by by_contra hne; simp [cactusDfsInit, hne] at hu
    subst hur; exact (hrem (adj u) (by simp [cactusDfsInit]) hw).elim
  visitedCount_eq := by
    rw [show (Finset.univ.filter fun v : Fin n ↦
        (cactusDfsInit adj r).color v ≠ .unvisited) = {r} by
      ext v; by_cases h : v = r <;> simp [cactusDfsInit, h], Finset.card_singleton]; rfl

private lemma isParentAncestor_and_depth_lt_of_mem_stack_tail {n : ℕ} {st : CactusDFSState n}
    (hadj : ∀ u p, st.parent u = some p → st.depth u = st.depth p + 1) :
    ∀ (L : List (Fin n × List (Fin n))), L.IsChain (fun a b ↦ st.parent a.1 = some b.1) →
      ∀ a ∈ L.tail, IsParentAncestor st.parent a.1 (L.head?.getD a).1 ∧
        ∀ hd ∈ L.head?, st.depth a.1 < st.depth hd.1
  | [], _, _, ha => by simp at ha
  | hd :: tl, hL, a, ha => by
    rw [List.tail_cons] at ha; cases tl with
    | nil => simp at ha
    | cons nxt tl' =>
      rw [List.isChain_cons_cons] at hL; have hpar := hL.1; have hd_eq := hadj hd.1 nxt.1 hpar
      rcases List.mem_cons.mp ha with rfl | ha_tl'
      · exact ⟨Relation.ReflTransGen.single hpar, fun _ hmem ↦ by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hmem; subst hmem; omega⟩
      · obtain ⟨hanc, hlt⟩ := isParentAncestor_and_depth_lt_of_mem_stack_tail hadj (nxt :: tl')
          hL.2 a (by simpa using ha_tl')
        exact ⟨hanc.trans (Relation.ReflTransGen.single hpar), fun _ hmem ↦ by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hmem
          subst hmem; have := hlt nxt (by simp); omega⟩

private lemma isParentAncestor_update_of_unvisited {n : ℕ} {st : CactusDFSState n}
    (hpar_some : ∀ u, st.parent u ≠ none → st.color u ≠ .unvisited)
    {w u : Fin n} (hw : st.color w = .unvisited) {a b : Fin n}
    (hanc : IsParentAncestor st.parent a b) :
    IsParentAncestor (Function.update st.parent w (some u)) a b := by
  induction hanc with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z _ hyz ih =>
    have hne : z ≠ w := fun h ↦ (hpar_some z (by simp [hyz])) (h.symm ▸ hw)
    exact Relation.ReflTransGen.tail ih (by rw [Function.update_of_ne hne]; exact hyz)

private lemma dfsInv_pop_frame {n : ℕ} {G : SimpleGraph (Fin n)} {adj : Fin n → List (Fin n)}
    {r : Fin n} {st : CactusDFSState n} (hinv : DFSInv G adj r st)
    {u : Fin n} {rest : List (Fin n × List (Fin n))} (hstk : st.stack = (u, []) :: rest) :
    DFSInv G adj r
      { st with
        color := Function.update st.color u .finished
        stack := rest
        steps := st.steps + 1 } :=
  let hu_vis : st.color u ≠ .unvisited := by
    rw [(hinv.active_iff u).mpr ⟨[], hstk ▸ List.mem_cons_self⟩]; decide
  have hnd_u : (u :: rest.map Prod.fst).Nodup := by simpa [hstk] using hinv.stack_nodup
  have hu_not_rest : ∀ rem', (u, rem') ∈ rest → False := fun rem' hm ↦
    (List.nodup_cons.mp hnd_u).1 (List.mem_map.mpr ⟨(u, rem'), hm, rfl⟩)
  { root_vis := by dsimp only; by_cases hur : r = u <;> simp [hur, hinv.root_vis]
    root_parent := hinv.root_parent
    root_depth := hinv.root_depth
    active_iff := fun x ↦ by
      dsimp only; by_cases hxu : x = u
      · subst hxu
        simp only [Function.update_self, reduceCtorEq, false_iff, not_exists]; exact hu_not_rest
      · rw [Function.update_of_ne hxu, hinv.active_iff x, hstk]
        simp only [List.mem_cons, Prod.mk.injEq]
        exact ⟨fun ⟨rem', h⟩ ↦ ⟨rem', h.resolve_left (fun ⟨h1, _⟩ ↦ hxu h1)⟩,
          fun ⟨rem', h⟩ ↦ ⟨rem', Or.inr h⟩⟩
    stack_nodup := (List.nodup_cons.mp hnd_u).2
    stack_chain := by have h := hinv.stack_chain; rw [hstk] at h; exact h.tail
    stack_sub := fun p hp ↦ hinv.stack_sub p (hstk ▸ List.mem_cons_of_mem _ hp)
    parent_adj := fun x p hxp ↦ by
      dsimp only at hxp ⊢; obtain ⟨h1, h2, h3, h4⟩ := hinv.parent_adj x p hxp
      exact ⟨h1, by by_cases hx : x = u <;> simp [hx, h2],
        by by_cases hp : p = u <;> simp [hp, h3], h4⟩
    parent_some_iff := fun x ↦ by
      dsimp only; rw [hinv.parent_some_iff x]; by_cases hx : x = u <;> simp [hx, hu_vis]
    backEdges_spec := fun p hp ↦ by
      dsimp only; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv.backEdges_spec p hp
      exact ⟨h1, h2, h3, h4, by by_cases hp1 : p.1 = u <;> simp [hp1, h5],
        by by_cases hp2 : p.2 = u <;> simp [hp2, h6]⟩
    backEdges_not_rem := fun p hp rem' hm ↦
      hinv.backEdges_not_rem p hp rem' (hstk ▸ List.mem_cons_of_mem _ hm)
    backEdges_nodup := hinv.backEdges_nodup
    inspected_cov := fun x w hx hw hrem ↦ by
      dsimp only at hx hrem ⊢
      have hx' : st.color x ≠ .unvisited := by
        by_cases hxu : x = u
        · subst hxu; exact hu_vis
        · rwa [Function.update_of_ne hxu] at hx
      have hrem' : ∀ rem', (x, rem') ∈ st.stack → w ∉ rem' := fun rem' hm ↦
        (List.mem_cons.mp (hstk ▸ hm)).elim (fun h_eq ↦ by cases h_eq; simp) (hrem rem')
      obtain ⟨hw1, hw2⟩ := hinv.inspected_cov x w hx' hw hrem'
      exact ⟨by by_cases hwu : w = u <;> simp [hwu, hw1], hw2⟩
    visitedCount_eq := by
      dsimp only; rw [hinv.visitedCount_eq]; congr 1; ext v
      by_cases hvu : v = u <;> simp [hvu, hu_vis] }

private lemma dfsInv_push_child {n : ℕ} {G : SimpleGraph (Fin n)} {adj : Fin n → List (Fin n)}
    (hadj : G.IsAdjList adj) {r : Fin n} {st : CactusDFSState n} (hinv : DFSInv G adj r st)
    {u w : Fin n} {ws : List (Fin n)} {rest : List (Fin n × List (Fin n))}
    (hstk : st.stack = (u, w :: ws) :: rest) (huw : G.Adj u w) (hwcol : st.color w = .unvisited) :
    DFSInv G adj r
      { color := Function.update st.color w .active, parent := Function.update st.parent w (some u)
        depth := Function.update st.depth w (st.depth u + 1)
        stack := (w, adj w) :: (u, ws) :: rest, backEdges := st.backEdges
        visitedCount := st.visitedCount + 1, steps := st.steps + 1 } :=
  let hu_mem : (u, w :: ws) ∈ st.stack := hstk ▸ List.mem_cons_self
  have hu_vis : st.color u ≠ .unvisited := by
    rw [(hinv.active_iff u).mpr ⟨w :: ws, hu_mem⟩]; decide
  have hwr : w ≠ r := fun h ↦ hinv.root_vis (h ▸ hwcol)
  have hwu : w ≠ u := fun h ↦ hu_vis (h ▸ hwcol)
  have hw_not_stk : ∀ rem', (w, rem') ∈ st.stack → False := fun rem' hm ↦ by
    have := (hinv.active_iff w).mpr ⟨rem', hm⟩; rw [hwcol] at this; cases this
  { root_vis := by dsimp only; rw [Function.update_of_ne hwr.symm]; exact hinv.root_vis
    root_parent := by dsimp only; rw [Function.update_of_ne hwr.symm]; exact hinv.root_parent
    root_depth := by dsimp only; rw [Function.update_of_ne hwr.symm]; exact hinv.root_depth
    active_iff := fun x ↦ by
      dsimp only; by_cases hxw : x = w
      · subst hxw; simp only [Function.update_self, true_iff]; exact ⟨adj x, List.mem_cons_self⟩
      · rw [Function.update_of_ne hxw, hinv.active_iff x, hstk]
        simp only [List.mem_cons, Prod.mk.injEq]
        exact ⟨fun ⟨rem', h⟩ ↦ h.elim (fun ⟨h1, _⟩ ↦ ⟨ws, Or.inr (Or.inl ⟨h1, rfl⟩)⟩)
            (fun h2 ↦ ⟨rem', Or.inr (Or.inr h2)⟩),
          fun ⟨rem', h⟩ ↦ h.elim (fun ⟨h1, _⟩ ↦ absurd h1 hxw)
            (fun h2 ↦ h2.elim (fun ⟨h1, _⟩ ↦ ⟨w :: ws, Or.inl ⟨h1, rfl⟩⟩)
              (fun h3 ↦ ⟨rem', Or.inr h3⟩))⟩
    stack_nodup := by
      dsimp only; rw [List.map_cons, List.map_cons]; dsimp only; rw [List.nodup_cons]
      have hnd := hinv.stack_nodup; rw [hstk, List.map_cons] at hnd; dsimp only at hnd
      refine ⟨fun hmem ↦ ?_, hnd⟩
      rcases (List.mem_cons.mp hmem) with hwu' | hmem'
      · exact hwu hwu'
      · obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hmem'
        exact hw_not_stk p.2 (hstk ▸ List.mem_cons_of_mem _ (by rw [← hpeq]; exact hp))
    stack_chain := by
      dsimp only; have hch := hinv.stack_chain; rw [hstk] at hch
      have hch' : ((u, w :: ws) :: rest).IsChain
          (fun a b ↦ Function.update st.parent w (some u) a.1 = some b.1) := by
        refine hch.imp_of_mem_imp fun a b ha _ hab ↦ ?_
        have haw : a.1 ≠ w := fun h ↦ hw_not_stk a.2 <| by
          have hpair : (w, a.2) = a := Prod.ext h.symm rfl
          rw [hstk, hpair]; exact ha
        rw [Function.update_of_ne haw]; exact hab
      rw [List.isChain_cons_cons]; refine ⟨by simp, ?_⟩
      cases rest with
      | nil => simp
      | cons _ _ => rw [List.isChain_cons_cons] at hch' ⊢; exact hch'
    stack_sub := fun p hp ↦ by
      dsimp only at hp; rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨List.Subset.refl _, hadj.1 _⟩
      · rcases List.mem_cons.mp hp' with rfl | hp''
        · obtain ⟨hsub, hnd⟩ := hinv.stack_sub (u, w :: ws) hu_mem
          exact ⟨List.Subset.trans (List.subset_cons_self w ws) hsub, hnd.of_cons⟩
        · exact hinv.stack_sub p (hstk ▸ List.mem_cons_of_mem _ hp'')
    parent_adj := fun x p hxp ↦ by
      dsimp only at hxp ⊢; by_cases hxw : x = w
      · subst hxw; rw [Function.update_self, Option.some.injEq] at hxp; subst hxp
        exact ⟨huw.symm, by simp, by rw [Function.update_of_ne hwu.symm]; exact hu_vis,
          by rw [Function.update_self, Function.update_of_ne hwu.symm]⟩
      · rw [Function.update_of_ne hxw] at hxp; obtain ⟨h1, h2, h3, h4⟩ := hinv.parent_adj x p hxp
        have hpw : p ≠ w := fun h ↦ h3 (h.symm ▸ hwcol)
        exact ⟨h1, by rw [Function.update_of_ne hxw]; exact h2,
          by rw [Function.update_of_ne hpw]; exact h3,
          by rw [Function.update_of_ne hxw, Function.update_of_ne hpw]; exact h4⟩
    parent_some_iff := fun x ↦ by
      dsimp only; by_cases hxw : x = w
      · subst hxw; simp [hwr]
      · rw [Function.update_of_ne hxw, Function.update_of_ne hxw, hinv.parent_some_iff x]
    backEdges_spec := fun p hp ↦ by
      dsimp only at hp ⊢; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv.backEdges_spec p hp
      have hp1w : p.1 ≠ w := fun h ↦ h5 (h.symm ▸ hwcol)
      have hp2w : p.2 ≠ w := fun h ↦ h6 (h.symm ▸ hwcol)
      exact ⟨h1, by rw [Function.update_of_ne hp1w]; exact h2,
        by rw [Function.update_of_ne hp2w, Function.update_of_ne hp1w]; exact h3,
        isParentAncestor_update_of_unvisited (fun z hz ↦ (hinv.parent_some_iff z).mp hz |>.1)
          hwcol h4,
        by rw [Function.update_of_ne hp1w]; exact h5, by rw [Function.update_of_ne hp2w]; exact h6⟩
    backEdges_not_rem := fun p hp rem' hm ↦ by
      dsimp only at hp hm; rcases List.mem_cons.mp hm with heq | hm'
      · obtain ⟨rfl, _⟩ := Prod.mk.inj heq; exact absurd hwcol (hinv.backEdges_spec p hp).2.2.2.2.1
      · rcases List.mem_cons.mp hm' with heq | hm''
        · rcases Prod.mk.inj heq with ⟨rfl, hrem_eq⟩
          intro hmem; exact hinv.backEdges_not_rem p hp (w :: ws) hu_mem
            (List.mem_cons_of_mem _ (hrem_eq ▸ hmem))
        · exact hinv.backEdges_not_rem p hp rem' (hstk ▸ List.mem_cons_of_mem _ hm'')
    backEdges_nodup := hinv.backEdges_nodup
    inspected_cov := fun x y hx hy hrem ↦ by
      dsimp only at hx hrem ⊢
      have hxw : x ≠ w := fun h ↦ hrem (adj x) (h ▸ List.mem_cons_self) hy
      rw [Function.update_of_ne hxw] at hx
      by_cases hxy : x = u ∧ y = w
      · rcases hxy with ⟨rfl, rfl⟩; exact ⟨by simp, Or.inl (by simp)⟩
      · have hrem' : ∀ rem', (x, rem') ∈ st.stack → y ∉ rem' := fun rem' hm ↦ by
          rw [hstk, List.mem_cons] at hm; rcases hm with h_eq | h_rest
          · rcases Prod.mk.inj h_eq with ⟨rfl, hrem_eq⟩
            intro hy_mem; rw [hrem_eq] at hy_mem
            rcases List.mem_cons.mp hy_mem with rfl | hy_ws
            · exact hxy ⟨rfl, rfl⟩
            · exact hrem ws (List.mem_cons_of_mem _ List.mem_cons_self) hy_ws
          · exact hrem rem' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h_rest))
        obtain ⟨hy1, hy2⟩ := hinv.inspected_cov x y hx hy hrem'
        have hyw : y ≠ w := fun h ↦ hy1 (h.symm ▸ hwcol)
        refine ⟨by rw [Function.update_of_ne hyw]; exact hy1, ?_⟩
        rcases hy2 with h | h | h | h <;>
          first
          | exact Or.inl (by rwa [Function.update_of_ne hyw])
          | exact Or.inr (Or.inl (by rwa [Function.update_of_ne hxw]))
          | exact Or.inr (Or.inr (Or.inl h))
          | exact Or.inr (Or.inr (Or.inr h))
    visitedCount_eq := by
      dsimp only; rw [hinv.visitedCount_eq]
      rw [show (Finset.univ.filter fun v : Fin n ↦
          Function.update st.color w .active v ≠ .unvisited) =
          insert w (Finset.univ.filter fun v : Fin n ↦ st.color v ≠ .unvisited) from by
        ext v; by_cases hvw : v = w <;> simp [hvw]]
      rw [Finset.card_insert_of_notMem (by simp [hwcol]), add_comm] }

private lemma dfsInv_pop_neighbor {n : ℕ} {G : SimpleGraph (Fin n)} {adj : Fin n → List (Fin n)}
    {r : Fin n} {st : CactusDFSState n} (hinv : DFSInv G adj r st)
    {u w : Fin n} {ws : List (Fin n)} {rest : List (Fin n × List (Fin n))}
    (hstk : st.stack = (u, w :: ws) :: rest) (hw_vis : st.color w ≠ .unvisited)
    (be' : List (Fin n × Fin n))
    (hbe_spec : ∀ p ∈ be', G.Adj p.1 p.2 ∧ st.parent p.1 ≠ some p.2 ∧
      st.depth p.2 < st.depth p.1 ∧ IsParentAncestor st.parent p.2 p.1 ∧
      st.color p.1 ≠ .unvisited ∧ st.color p.2 ≠ .unvisited)
    (hbe_not_rem : ∀ p ∈ be', ∀ rem', (p.1, rem') ∈ (u, ws) :: rest → p.2 ∉ rem')
    (hbe_nd : (be'.map (fun p ↦ s(p.1, p.2))).Nodup)
    (hbe_sub : ∀ p ∈ st.backEdges, p ∈ be')
    (hcov_uw : st.parent w = some u ∨ st.parent u = some w ∨ (u, w) ∈ be' ∨ (w, u) ∈ be') :
    DFSInv G adj r
      { st with stack := (u, ws) :: rest, backEdges := be', steps := st.steps + 1 } where
  root_vis := hinv.root_vis
  root_parent := hinv.root_parent
  root_depth := hinv.root_depth
  active_iff x := by
    rw [hinv.active_iff x, hstk]; simp only [List.mem_cons, Prod.mk.injEq]
    exact ⟨fun ⟨r', h⟩ ↦ h.elim (fun ⟨h1, _⟩ ↦ ⟨ws, Or.inl ⟨h1, rfl⟩⟩) (fun h' ↦ ⟨r', Or.inr h'⟩),
      fun ⟨r', h⟩ ↦ h.elim (fun ⟨h1, _⟩ ↦ ⟨w :: ws, Or.inl ⟨h1, rfl⟩⟩) (fun h' ↦ ⟨r', Or.inr h'⟩)⟩
  stack_nodup := by have h := hinv.stack_nodup; rw [hstk] at h; exact h
  stack_chain := by
    have hch := hinv.stack_chain; rw [hstk] at hch
    cases rest with | nil => simp | cons _ _ => rw [List.isChain_cons_cons] at hch ⊢; exact hch
  stack_sub p hp := by
    rcases List.mem_cons.mp hp with rfl | hp'
    · obtain ⟨hsub, hnd⟩ := hinv.stack_sub (u, w :: ws) (hstk ▸ List.mem_cons_self)
      exact ⟨List.Subset.trans (List.subset_cons_self w ws) hsub, hnd.of_cons⟩
    · exact hinv.stack_sub p (hstk ▸ List.mem_cons_of_mem _ hp')
  parent_adj := hinv.parent_adj
  parent_some_iff := hinv.parent_some_iff
  backEdges_spec := hbe_spec
  backEdges_not_rem := hbe_not_rem
  backEdges_nodup := hbe_nd
  inspected_cov x y hx hy hrem := by
    by_cases hxy : x = u ∧ y = w
    · rcases hxy with ⟨rfl, rfl⟩; exact ⟨hw_vis, hcov_uw⟩
    · have hrem' : ∀ rem', (x, rem') ∈ st.stack → y ∉ rem' := fun rem' hm ↦ by
        rw [hstk, List.mem_cons] at hm; rcases hm with h_eq | h_rest
        · rcases Prod.mk.inj h_eq with ⟨rfl, hrem_eq⟩; intro hy_mem; rw [hrem_eq] at hy_mem
          rcases List.mem_cons.mp hy_mem with rfl | hy_ws
          · exact hxy ⟨rfl, rfl⟩
          · exact hrem ws List.mem_cons_self hy_ws
        · exact hrem rem' (List.mem_cons_of_mem _ h_rest)
      obtain ⟨hy1, hy2⟩ := hinv.inspected_cov x y hx hy hrem'
      refine ⟨hy1, ?_⟩
      rcases hy2 with h | h | h | h <;> simp [h, hbe_sub]
  visitedCount_eq := hinv.visitedCount_eq

private lemma dfsStep_preserves_inv {n : ℕ} {G : SimpleGraph (Fin n)} {adj : Fin n → List (Fin n)}
    (hadj : G.IsAdjList adj) {r : Fin n} {st : CactusDFSState n} (hinv : DFSInv G adj r st) :
    DFSInv G adj r (cactusDfsStep adj st) := by
  cases hstk : st.stack with
  | nil => rw [cactusDfsStep, hstk]; exact hinv
  | cons top rest =>
    rcases top with ⟨u, rem⟩
    have hu_mem : (u, rem) ∈ st.stack := hstk ▸ List.mem_cons_self
    have hnd_u : (u :: rest.map Prod.fst).Nodup := by
      have h := hinv.stack_nodup; rw [hstk, List.map_cons] at h; exact h
    have hu_not_rest : ∀ rem', (u, rem') ∈ rest → False := fun rem' hm ↦
      (List.nodup_cons.mp hnd_u).1 (List.mem_map.mpr ⟨(u, rem'), hm, rfl⟩)
    cases rem with
    | nil => rw [cactusDfsStep, hstk]; exact dfsInv_pop_frame hinv hstk
    | cons w ws =>
      obtain ⟨hsub_u, hnd_ws⟩ := hinv.stack_sub (u, w :: ws) hu_mem
      have huw : G.Adj u w := (hadj.2 u w).mp (hsub_u List.mem_cons_self)
      have hw_not_ws : w ∉ ws := (List.nodup_cons.mp hnd_ws).1
      rw [cactusDfsStep, hstk]; dsimp only
      cases hwcol : st.color w with
      | unvisited => dsimp only; exact dfsInv_push_child hadj hinv hstk huw hwcol
      | active =>
        dsimp only
        have hu_vis : st.color u ≠ .unvisited := by
          rw [(hinv.active_iff u).mpr ⟨w :: ws, hu_mem⟩]; decide
        have hw_vis : st.color w ≠ .unvisited := by rw [hwcol]; decide
        obtain ⟨rem_w, hw_stk⟩ := (hinv.active_iff w).mp hwcol
        have hw_rest : (w, rem_w) ∈ rest :=
          (List.mem_cons.mp (hstk ▸ hw_stk)).resolve_left
            (fun heq ↦ huw.ne.symm (Prod.mk.inj heq).1)
        have hw_anc_depth : IsParentAncestor st.parent w u ∧ st.depth w < st.depth u := by
          have hch := hinv.stack_chain; rw [hstk] at hch
          obtain ⟨hanc, hlt⟩ := isParentAncestor_and_depth_lt_of_mem_stack_tail
            (fun x p h ↦ (hinv.parent_adj x p h).2.2.2) ((u, w :: ws) :: rest) hch
            (w, rem_w) (by simpa using hw_rest)
          exact ⟨hanc, hlt (u, w :: ws) (by simp)⟩
        have hnot_rem_old : ∀ p ∈ st.backEdges, ∀ rem', (p.1, rem') ∈ (u, ws) :: rest →
            p.2 ∉ rem' := fun p hp rem' hm ↦ by
          rcases List.mem_cons.mp hm with heq | hm_r
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            intro hm_ws; exact hinv.backEdges_not_rem p hp (w :: rem') hu_mem
              (List.mem_cons_of_mem _ hm_ws)
          · exact hinv.backEdges_not_rem p hp rem' (hstk ▸ List.mem_cons_of_mem _ hm_r)
        by_cases hpar : st.parent u = some w
        · simp only [hpar, ↓reduceIte]
          exact dfsInv_pop_neighbor hinv hstk hw_vis st.backEdges hinv.backEdges_spec hnot_rem_old
            hinv.backEdges_nodup (fun _ h ↦ h) (Or.inr (Or.inl hpar))
        · simp only [hpar, ↓reduceIte]
          refine dfsInv_pop_neighbor hinv hstk hw_vis ((u, w) :: st.backEdges) ?_ ?_ ?_
            (fun _ h ↦ List.mem_cons_of_mem _ h) (Or.inr (Or.inr (Or.inl List.mem_cons_self)))
          · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨huw, hpar, hw_anc_depth.2, hw_anc_depth.1, hu_vis, hw_vis⟩
            · exact hinv.backEdges_spec p hp'
          · intro p hp rem' hm; rcases List.mem_cons.mp hp with rfl | hp'
            · rcases List.mem_cons.mp hm with heq | hm_r
              · obtain ⟨_, rfl⟩ := Prod.mk.inj heq; exact hw_not_ws
              · exact (hu_not_rest rem' hm_r).elim
            · exact hnot_rem_old p hp' rem' hm
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hmem ↦ ?_, hinv.backEdges_nodup⟩
            obtain ⟨⟨a, b⟩, hab, heq⟩ := List.mem_map.mp hmem
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hinv.backEdges_not_rem (a, b) hab (b :: ws) hu_mem List.mem_cons_self
            · have := (hinv.backEdges_spec (a, b) hab).2.2.1; have := hw_anc_depth.2; omega
      | finished =>
        dsimp only
        have hw_vis : st.color w ≠ .unvisited := by rw [hwcol]; decide
        have hw_not_stk : ∀ rem', (w, rem') ∈ st.stack → False := fun rem' hm ↦ by
          have := (hinv.active_iff w).mpr ⟨rem', hm⟩; rw [hwcol] at this; cases this
        have hwu_cov := hinv.inspected_cov w u hw_vis ((hadj.2 w u).mpr huw.symm)
          (fun rem' hm ↦ (hw_not_stk rem' hm).elim)
        refine dfsInv_pop_neighbor hinv hstk hw_vis st.backEdges hinv.backEdges_spec ?_
          hinv.backEdges_nodup (fun _ h ↦ h) (by rcases hwu_cov.2 with h | h | h | h <;> tauto)
        intro p hp rem' hm; rcases List.mem_cons.mp hm with heq | hm_r
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          intro hm_ws; exact hinv.backEdges_not_rem p hp (w :: rem') hu_mem
            (List.mem_cons_of_mem _ hm_ws)
        · exact hinv.backEdges_not_rem p hp rem' (hstk ▸ List.mem_cons_of_mem _ hm_r)

private lemma dfsStep_potential_and_steps {n : ℕ} (adj : Fin n → List (Fin n))
    {st : CactusDFSState n}
    (hact : ∀ p ∈ st.stack, st.color p.1 = .active) (hne : st.stack ≠ []) :
    dfsPotential adj (cactusDfsStep adj st) + 1 ≤ dfsPotential adj st ∧
      (cactusDfsStep adj st).steps = st.steps + 1 := by
  cases hstk : st.stack with
  | nil => exact (hne hstk).elim
  | cons top rest =>
    rcases top with ⟨u, rem⟩
    have hu_vis : st.color u ≠ .unvisited := by
      rw [hact (u, rem) (hstk ▸ List.mem_cons_self)]; decide
    cases rem with
    | nil =>
      rw [cactusDfsStep, hstk]; dsimp only; refine ⟨?_, rfl⟩; unfold dfsPotential
      rw [hstk, sum_ite_update_finished adj st.color hu_vis]
      simp only [List.map_cons, List.length_nil, List.sum_cons, List.length_cons, zero_add]; omega
    | cons w ws =>
      rw [cactusDfsStep, hstk]; dsimp only
      cases hw : st.color w with
      | unvisited =>
        dsimp only; refine ⟨?_, rfl⟩; unfold dfsPotential; rw [hstk]
        have hsum := sum_ite_update_active adj st.color hw
        simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum ⊢; omega
      | active | finished =>
        dsimp only; refine ⟨?_, rfl⟩; unfold dfsPotential; rw [hstk]
        simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

private lemma dfsRunFuel_inv_and_steps {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj : Fin n → List (Fin n)} (hadj : G.IsAdjList adj) (r : Fin n) :
    ∀ (fuel : ℕ) (st : CactusDFSState n), DFSInv G adj r st →
      DFSInv G adj r (dfsRunFuel adj fuel st) ∧
        (dfsRunFuel adj fuel st).steps + dfsPotential adj (dfsRunFuel adj fuel st) ≤
          st.steps + dfsPotential adj st ∧
        (dfsPotential adj st ≤ fuel → (dfsRunFuel adj fuel st).stack = [])
  | 0, st, hinv => by
    dsimp only [dfsRunFuel]; refine ⟨hinv, le_rfl, fun hle ↦ ?_⟩
    by_contra hne; have := dfsPotential_pos_of_stack_nonempty (adj := adj) hne; omega
  | fuel + 1, st, hinv => by
    dsimp only [dfsRunFuel]
    cases hemp : st.stack.isEmpty with
    | true => simp only [↓reduceIte]; exact ⟨hinv, le_rfl, fun _ ↦ List.isEmpty_iff.mp hemp⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : st.stack ≠ [] := fun h ↦ by simp [h] at hemp
      obtain ⟨hpot, hstep⟩ := dfsStep_potential_and_steps adj
        (fun p hp ↦ (hinv.active_iff p.1).mpr ⟨p.2, hp⟩) hne
      obtain ⟨h1, h2, h3⟩ :=
        dfsRunFuel_inv_and_steps hadj r fuel (cactusDfsStep adj st)
          (dfsStep_preserves_inv hadj hinv)
      exact ⟨h1, by omega, fun hle ↦ h3 (by omega)⟩

private lemma dfsPotential_dfsInit_add_one {n : ℕ} (adj : Fin n → List (Fin n)) (r : Fin n) :
    dfsPotential adj (cactusDfsInit adj r) + 1 = 2 * n + ∑ u : Fin n, (adj u).length := by
  unfold dfsPotential cactusDfsInit
  simp only [List.length_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]
  have h1 : (∑ v : Fin n, if (if v = r then DFSColor.active else .unvisited) = .unvisited then
      (adj v).length + 2 else 0) + ((adj r).length + 2) = ∑ v : Fin n, ((adj v).length + 2) := by
    rw [← Finset.add_sum_erase Finset.univ (fun v : Fin n ↦ (adj v).length + 2)
      (Finset.mem_univ r), add_comm ((adj r).length + 2)]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ (fun v : Fin n ↦
      if (if v = r then DFSColor.active else .unvisited) = .unvisited then (adj v).length + 2
      else 0) (Finset.mem_univ r)]
    simp only [↓reduceIte, reduceCtorEq, zero_add]
    exact Finset.sum_congr rfl fun v hv ↦ by simp [Finset.ne_of_mem_erase hv]
  have h2 : ∑ v : Fin n, ((adj v).length + 2) = (∑ v : Fin n, (adj v).length) + 2 * n := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin,
      mul_comm]
  omega

private def unmarkedVerts {n : ℕ} (marked : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun v : Fin n ↦ marked v = false).card

private lemma unmarkedVerts_le {n : ℕ} (marked : Fin n → Bool) : unmarkedVerts marked ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)

private lemma unmarkedVerts_update_true {n : ℕ} (marked : Fin n → Bool) {curr : Fin n}
    (hc : marked curr = false) :
    unmarkedVerts (Function.update marked curr true) + 1 = unmarkedVerts marked := by
  unfold unmarkedVerts
  have hfilt : (Finset.univ.filter fun v : Fin n ↦ marked v = false) =
      insert curr (Finset.univ.filter fun v : Fin n ↦
        Function.update marked curr true v = false) := by
    ext v; by_cases hv : v = curr <;> simp [hv, hc]
  rw [hfilt, Finset.card_insert_of_notMem (by simp), add_comm]

private lemma markPathLoop_steps {n : ℕ} (parent : Fin n → Option (Fin n)) (target : Fin n) :
    ∀ (fuel : ℕ) (curr : Fin n) (marked : Fin n → Bool) (steps : ℕ),
      let res := markPathLoop parent target fuel curr marked steps
      res.2.2 + unmarkedVerts res.2.1 ≤ steps + unmarkedVerts marked + 1
  | 0, _, _, _ => by simp [markPathLoop]
  | fuel + 1, curr, marked, steps => by
    dsimp [markPathLoop]; by_cases hct : curr = target
    · simp [hct]; omega
    · simp only [hct, ↓reduceIte]; rcases hpar : parent curr with _ | p
      · simp; omega
      · dsimp only; by_cases hmk : marked curr = true
        · simp [hmk]; omega
        · have hmF : marked curr = false := Bool.eq_false_iff.mpr hmk
          have ih := markPathLoop_steps parent target fuel p
            (Function.update marked curr true) (steps + 1)
          have hu := unmarkedVerts_update_true marked hmF
          simp only [hmF, Bool.false_eq_true, ↓reduceIte]; omega

private lemma markBackEdgesLoop_steps {n : ℕ} (parent : Fin n → Option (Fin n)) :
    ∀ (L : List (Fin n × Fin n)) (marked : Fin n → Bool) (steps : ℕ),
      let res := markBackEdgesLoop parent L marked steps
      res.2.2 + unmarkedVerts res.2.1 ≤ steps + unmarkedVerts marked + L.length
  | [], _, _ => by simp [markBackEdgesLoop]
  | (u, w) :: rest, marked, steps => by
    dsimp [markBackEdgesLoop]; have h1 := markPathLoop_steps parent w (n + 1) u marked steps
    split_ifs
    · have h2 := markBackEdgesLoop_steps parent rest
        (markPathLoop parent w (n + 1) u marked steps).2.1
        (markPathLoop parent w (n + 1) u marked steps).2.2; omega
    · omega

private lemma length_backEdges_le_card_edgeFinset {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {adj : Fin n → List (Fin n)} (r : Fin n)
    {st : CactusDFSState n} (hinv : DFSInv G adj r st) :
    st.backEdges.length ≤ G.edgeFinset.card := by
  have hsub : (st.backEdges.map (fun p ↦ s(p.1, p.2))).toFinset ⊆ G.edgeFinset := by
    intro e he; rcases List.mem_map.mp (List.mem_toFinset.mp he) with ⟨p, hp, rfl⟩
    exact G.mem_edgeFinset.mpr (hinv.backEdges_spec p hp).1
  have hcard : (st.backEdges.map (fun p ↦ s(p.1, p.2))).toFinset.card = st.backEdges.length := by
    rw [List.toFinset_card_of_nodup hinv.backEdges_nodup, List.length_map]
  rw [← hcard]; exact Finset.card_le_card hsub

/-- **Linear-Time Operation-Count Bound**: for any finite simple graph `G : SimpleGraph (Fin n)`
represented by valid adjacency lists `adj : Fin n → List (Fin n)` (`G.IsAdjList adj`),
`isCactusDFS n adj` terminates in at most `3 * (n + |E(G)| + 1)` elementary steps. -/
theorem isCactusDFSSteps_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {adj : Fin n → List (Fin n)} (hadj : G.IsAdjList adj) :
    isCactusDFSSteps n adj ≤ 3 * (n + G.edgeFinset.card + 1) := by
  cases n with
  | zero => simp [isCactusDFSSteps, isCactusDFSRun]; omega
  | succ m =>
    dsimp only [isCactusDFSSteps, isCactusDFSRun]
    let stFinal := dfsRunFuel adj (dfsFuel adj) (cactusDfsInit adj 0)
    obtain ⟨hinv, hrun, _⟩ := dfsRunFuel_inv_and_steps hadj (0 : Fin (m + 1)) (dfsFuel adj)
      (cactusDfsInit adj 0) (dfsInv_init hadj 0)
    have hinit_pot := dfsPotential_dfsInit_add_one adj (0 : Fin (m + 1))
    have hinit_steps : (cactusDfsInit adj (0 : Fin (m + 1))).steps = 1 := rfl
    have hlen_sum := hadj.sum_length_eq_two_mul_card_edgeFinset
    have hst_steps : stFinal.steps ≤ 2 * (m + 1) + 2 * G.edgeFinset.card := by
      dsimp only [stFinal]; omega
    split_ifs <;> dsimp
    · omega
    · have hm := markBackEdgesLoop_steps stFinal.parent stFinal.backEdges (fun _ ↦ false)
        (stFinal.steps + 1)
      have hu : unmarkedVerts (fun _ : Fin (m + 1) ↦ false) ≤ m + 1 := unmarkedVerts_le _
      have hbe := length_backEdges_le_card_edgeFinset 0 hinv
      dsimp only [stFinal] at hm hbe hst_steps; omega

private def dfsTree {n : ℕ} (parent : Fin n → Option (Fin n)) (hn : ∀ x, parent x ≠ some x) :
    SimpleGraph (Fin n) where
  Adj u v := parent u = some v ∨ parent v = some u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ h.elim (hn x) (hn x)⟩

private lemma dfsTree_le_and_isTree {n : ℕ} {G : SimpleGraph (Fin n)} {adj : Fin n → List (Fin n)}
    (r : Fin n) {st : CactusDFSState n} (hinv : DFSInv G adj r st)
    (hall : ∀ v : Fin n, st.color v ≠ .unvisited) :
    let hno : ∀ x, st.parent x ≠ some x := fun x hx ↦
      G.ne_of_adj (hinv.parent_adj x x hx).1 rfl
    dfsTree st.parent hno ≤ G ∧ (dfsTree st.parent hno).IsTree := by
  intro hno; let T := dfsTree st.parent hno
  have hTG : T ≤ G := fun u v huv ↦ huv.elim (fun h ↦ (hinv.parent_adj u v h).1)
    (fun h ↦ (hinv.parent_adj v u h).1.symm)
  have hacyc : T.IsAcyclic := by
    rw [isAcyclic_iff_forall_not_isCycle]
    intro v₀ c hc
    obtain ⟨v, hv, hmax⟩ := c.support.toFinset.exists_max_image st.depth ⟨v₀, by simp⟩
    rw [List.mem_toFinset] at hv
    have hc' := hc.rotate hv
    have hle : ∀ i, st.depth ((c.rotate v hv).getVert i) ≤ st.depth v := fun i ↦
      hmax _ (List.mem_toFinset.mpr ((c.mem_support_rotate_iff v hv).mp
        ((c.rotate v hv).getVert_mem_support i)))
    have hvu : T.Adj v (c.rotate v hv).snd := (c.rotate v hv).adj_snd hc'.not_nil
    have hvw : T.Adj v (c.rotate v hv).penultimate :=
      ((c.rotate v hv).adj_penultimate hc'.not_nil).symm
    have hdu : st.depth (c.rotate v hv).snd ≤ st.depth v := hle 1
    have hdw : st.depth (c.rotate v hv).penultimate ≤ st.depth v := hle _
    have hpu : st.parent v = some (c.rotate v hv).snd :=
      hvu.elim id fun h ↦ by have := (hinv.parent_adj _ v h).2.2.2; omega
    have hpw : st.parent v = some (c.rotate v hv).penultimate :=
      hvw.elim id fun h ↦ by have := (hinv.parent_adj _ v h).2.2.2; omega
    exact hc'.snd_ne_penultimate (Option.some.inj (hpu.symm.trans hpw))
  have hreach : ∀ v : Fin n, T.Reachable r v := fun v ↦ by
    have hstrong : ∀ d (x : Fin n), st.depth x = d → T.Reachable r x := by
      intro d; induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro x _; by_cases hxr : x = r
        · subst hxr; exact Reachable.refl x
        · have hne : st.parent x ≠ none := (hinv.parent_some_iff x).mpr ⟨hall x, hxr⟩
          rcases hpx : st.parent x with _ | p
          · exact (hne hpx).elim
          · have := (hinv.parent_adj x p hpx).2.2.2
            exact (ih (st.depth p) (by omega) p rfl).trans (Adj.reachable (Or.inr hpx))
    exact hstrong (st.depth v) v rfl
  have : Nonempty (Fin n) := ⟨r⟩
  exact ⟨hTG, ⟨⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩, hacyc⟩⟩

private lemma parent_path_of_isParentAncestor {n : ℕ} {parent : Fin n → Option (Fin n)}
    {depth : Fin n → ℕ} {hn : ∀ x, parent x ≠ some x}
    (hdp : ∀ u p, parent u = some p → depth u = depth p + 1) :
    ∀ {target curr : Fin n}, IsParentAncestor parent target curr →
      ∃ q : (dfsTree parent hn).Walk curr target,
        q.IsPath ∧ ∀ z ∈ q.support, depth z ≤ depth curr := by
  intro target curr hanc; induction hanc with
  | refl => exact ⟨.nil, Walk.IsPath.nil, fun z hz ↦ by simp_all⟩
  | @tail p c _ hpc ih =>
    obtain ⟨q, hq_path, hq_le⟩ := ih
    have hdc := hdp c p hpc
    have hc_not : c ∉ q.support := fun hm ↦ by have := hq_le c hm; omega
    let hadj : (dfsTree parent hn).Adj c p := Or.inl hpc
    refine ⟨Walk.cons hadj q, hq_path.cons hc_not, fun z hz ↦ ?_⟩
    rw [Walk.support_cons hadj q, List.mem_cons] at hz
    rcases hz with rfl | hzq <;> [exact le_rfl; exact (hq_le z hzq).trans (by omega)]

private lemma depth_lt_of_dfsInv {n : ℕ} {G : SimpleGraph (Fin n)} {adj : Fin n → List (Fin n)}
    {r : Fin n} {st : CactusDFSState n} (hinv : DFSInv G adj r st)
    (hall : ∀ v : Fin n, st.color v ≠ .unvisited) (u : Fin n) :
    st.depth u < n := by
  have hno : ∀ x, st.parent x ≠ some x := fun x hx ↦
    G.ne_of_adj (hinv.parent_adj x x hx).1 rfl
  have hanc : ∀ d (x : Fin n), st.depth x = d → IsParentAncestor st.parent r x := by
    intro d; induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro x _; by_cases hxr : x = r
      · subst hxr; exact Relation.ReflTransGen.refl
      · have hne : st.parent x ≠ none := (hinv.parent_some_iff x).mpr ⟨hall x, hxr⟩
        rcases hpx : st.parent x with _ | p
        · exact (hne hpx).elim
        · have := (hinv.parent_adj x p hpx).2.2.2
          exact Relation.ReflTransGen.tail (ih (st.depth p) (by omega) p rfl) hpx
  obtain ⟨q, hq_path, _⟩ := parent_path_of_isParentAncestor
    (fun x p h ↦ (hinv.parent_adj x p h).2.2.2) (hanc (st.depth u) u rfl)
  have hcard : q.support.length ≤ n := by
    simpa [Fintype.card_fin] using hq_path.support_nodup.length_le_card
  have hdist : st.depth u ≤ q.length := by
    have hq_len_fn : ∀ {a b : Fin n} (w : (dfsTree st.parent hno).Walk a b),
        st.depth a ≤ st.depth b + w.length := fun w ↦ by
      induction w with
      | nil => exact le_rfl
      | @cons x y z hxy w' ih =>
        rw [Walk.length_cons]
        rcases hxy with h | h <;> have := (hinv.parent_adj _ _ h).2.2.2 <;> omega
    simpa [hinv.root_depth] using hq_len_fn q
  rw [Walk.length_support] at hcard; omega

private lemma uniquePath_cons_of_parent {n : ℕ} {parent : Fin n → Option (Fin n)}
    {depth : Fin n → ℕ} {hn : ∀ x, parent x ≠ some x}
    (hdp : ∀ u p, parent u = some p → depth u = depth p + 1)
    (hT : (dfsTree parent hn).IsTree) {target curr p : Fin n}
    (hanc : IsParentAncestor parent target p) (hpc : parent curr = some p) :
    (hT.uniquePath curr target).edges = s(curr, p) :: (hT.uniquePath p target).edges ∧
      curr ∉ (hT.uniquePath p target).support := by
  obtain ⟨q, hq_path, hq_le⟩ := parent_path_of_isParentAncestor hdp hanc
  have hq_eq : q = hT.uniquePath p target := hT.uniquePath_eq_of_isPath hq_path
  have hdc := hdp curr p hpc
  have hcurr_not : curr ∉ (hT.uniquePath p target).support := by
    rw [← hq_eq]; intro hm; have := hq_le curr hm; omega
  let hadj : (dfsTree parent hn).Adj curr p := Or.inl hpc
  have heq : hT.uniquePath curr target = Walk.cons hadj (hT.uniquePath p target) :=
    (hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath p target).cons hcurr_not)).symm
  exact ⟨by rw [heq, Walk.edges_cons hadj _], hcurr_not⟩

private def MarkedEdge {n : ℕ} (parent : Fin n → Option (Fin n)) (marked : Fin n → Bool)
    (e : Sym2 (Fin n)) : Prop :=
  ∃ x p, parent x = some p ∧ marked x = true ∧ e = s(x, p)

private lemma markedEdge_update_iff {n : ℕ} (parent : Fin n → Option (Fin n))
    (marked : Fin n → Bool) {curr p : Fin n} (hpar : parent curr = some p) (e : Sym2 (Fin n)) :
    MarkedEdge parent (Function.update marked curr true) e ↔
      MarkedEdge parent marked e ∨ e = s(curr, p) := by
  constructor
  · rintro ⟨x, p', hpx, hmk, rfl⟩; by_cases hxc : x = curr
    · subst hxc; rw [hpar, Option.some.injEq] at hpx; subst hpx; exact Or.inr rfl
    · rw [Function.update_of_ne hxc] at hmk; exact Or.inl ⟨x, p', hpx, hmk, rfl⟩
  · rintro (⟨x, p', hpx, hmk, rfl⟩ | rfl)
    · by_cases hxc : x = curr
      · subst hxc; exact ⟨x, p', hpx, by simp, rfl⟩
      · exact ⟨x, p', hpx, by rw [Function.update_of_ne hxc]; exact hmk, rfl⟩
    · exact ⟨curr, p, hpar, by simp, rfl⟩

private lemma markPathLoop_spec {n : ℕ} {parent : Fin n → Option (Fin n)} {depth : Fin n → ℕ}
    {hn : ∀ x, parent x ≠ some x} (hdp : ∀ u p, parent u = some p → depth u = depth p + 1)
    (hT : (dfsTree parent hn).IsTree) (target : Fin n) :
    ∀ (fuel : ℕ) (curr : Fin n) (marked : Fin n → Bool) (steps : ℕ),
      IsParentAncestor parent target curr → depth curr < fuel →
      let res := markPathLoop parent target fuel curr marked steps
      (res.1 = true ↔ ∀ e ∈ (hT.uniquePath curr target).edges, ¬ MarkedEdge parent marked e) ∧
        (res.1 = true → ∀ e, MarkedEdge parent res.2.1 e ↔
          MarkedEdge parent marked e ∨ e ∈ (hT.uniquePath curr target).edges)
  | 0, _, _, _, _, hlt => (Nat.not_lt_zero _ hlt).elim
  | fuel + 1, curr, marked, steps, hanc, hlt => by
    dsimp only [markPathLoop]; by_cases hct : curr = target
    · subst hct; simp
    · simp only [hct, ↓reduceIte]
      obtain ⟨p, hanc_p, hpar⟩ := hanc.cases_tail.resolve_left hct
      rw [hpar]; dsimp only
      obtain ⟨hedges, hnot_supp⟩ := uniquePath_cons_of_parent hdp hT hanc_p hpar
      have hnot_edge : s(curr, p) ∉ (hT.uniquePath p target).edges := fun hm ↦
        hnot_supp (Walk.fst_mem_support_of_mem_edges _ hm)
      by_cases hmk : marked curr = true
      · simp only [hmk, ↓reduceIte, Bool.false_eq_true, false_iff, not_forall, not_not,
          IsEmpty.forall_iff, and_true]
        exact ⟨s(curr, p), by rw [hedges]; exact List.mem_cons_self, ⟨curr, p, hpar, hmk, rfl⟩⟩
      · have hmkF : marked curr = false := Bool.eq_false_iff.mpr hmk
        simp only [hmkF, Bool.false_eq_true, ↓reduceIte]
        have hdp_lt : depth p < fuel := by have := hdp curr p hpar; omega
        obtain ⟨ih1, ih2⟩ := markPathLoop_spec hdp hT target fuel p
          (Function.update marked curr true) (steps + 1) hanc_p hdp_lt
        constructor
        · rw [ih1]; constructor
          · intro hall e he; rw [hedges, List.mem_cons] at he
            rcases he with rfl | hep
            · rintro ⟨x, p', hpx, hmkx, heq⟩
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [hmkx] at hmkF; cases hmkF
              · have := hdp p curr hpx; have := hdp curr p hpar; omega
            · exact fun hmk_e ↦
                hall e hep ((markedEdge_update_iff parent marked hpar e).mpr (Or.inl hmk_e))
          · intro hall e he; rw [markedEdge_update_iff parent marked hpar e]
            rintro (hmk_e | rfl)
            · exact hall e (by rw [hedges]; exact List.mem_cons_of_mem _ he) hmk_e
            · exact hnot_edge he
        · intro hok e
          rw [ih2 hok e, markedEdge_update_iff parent marked hpar e, hedges, List.mem_cons]; tauto

private lemma markBackEdgesLoop_spec {n : ℕ} {parent : Fin n → Option (Fin n)} {depth : Fin n → ℕ}
    {hn : ∀ x, parent x ≠ some x} (hdp : ∀ u p, parent u = some p → depth u = depth p + 1)
    (hT : (dfsTree parent hn).IsTree) :
    ∀ (L : List (Fin n × Fin n)) (marked : Fin n → Bool) (steps : ℕ),
      (∀ p ∈ L, IsParentAncestor parent p.2 p.1 ∧ depth p.1 < n + 1) →
      (L.map (fun p ↦ s(p.1, p.2))).Nodup →
      ((markBackEdgesLoop parent L marked steps).1 = true ↔
        (∀ p ∈ L, ∀ e ∈ (hT.uniquePath p.1 p.2).edges, ¬ MarkedEdge parent marked e) ∧
        (∀ p₁ ∈ L, ∀ p₂ ∈ L, ∀ e,
          e ∈ (hT.uniquePath p₁.1 p₁.2).edges → e ∈ (hT.uniquePath p₂.1 p₂.2).edges →
            s(p₁.1, p₁.2) = s(p₂.1, p₂.2)))
  | [], _, _, _, _ => by simp [markBackEdgesLoop]
  | (u, w) :: rest, marked, steps, hL, hnd => by
    dsimp only [markBackEdgesLoop]; rw [List.map_cons, List.nodup_cons] at hnd
    have hu_spec := hL (u, w) List.mem_cons_self
    have hrest_spec : ∀ p ∈ rest, IsParentAncestor parent p.2 p.1 ∧ depth p.1 < n + 1 :=
      fun p hp ↦ hL p (List.mem_cons_of_mem _ hp)
    obtain ⟨h1, h2⟩ := markPathLoop_spec hdp hT w (n + 1) u marked steps hu_spec.1 hu_spec.2
    split_ifs with hok
    · rw [markBackEdgesLoop_spec hdp hT rest _ _ hrest_spec hnd.2]
      have hmk_hd : ∀ e ∈ (hT.uniquePath u w).edges, ¬ MarkedEdge parent marked e := h1.mp hok
      constructor
      · rintro ⟨hrest_mk, hrest_disj⟩
        refine ⟨fun p hp e he ↦ ?_, fun p₁ hp₁ p₂ hp₂ e he₁ he₂ ↦ ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp_r
          · exact hmk_hd e he
          · exact fun hmk_e ↦ hrest_mk p hp_r e he ((h2 hok e).mpr (Or.inl hmk_e))
        · rcases List.mem_cons.mp hp₁ with rfl | hp₁_r <;>
            rcases List.mem_cons.mp hp₂ with rfl | hp₂_r <;>
            first
            | rfl
            | exact (hrest_mk _ hp₂_r e he₂ ((h2 hok e).mpr (Or.inr he₁))).elim
            | exact (hrest_mk _ hp₁_r e he₁ ((h2 hok e).mpr (Or.inr he₂))).elim
            | exact hrest_disj _ hp₁_r _ hp₂_r e he₁ he₂
      · rintro ⟨hall_mk, hall_disj⟩
        refine ⟨fun p hp e he hmk_e ↦ ?_, fun p₁ hp₁ p₂ hp₂ e he₁ he₂ ↦
          hall_disj p₁ (List.mem_cons_of_mem _ hp₁) p₂ (List.mem_cons_of_mem _ hp₂) e he₁ he₂⟩
        rcases (h2 hok e).mp hmk_e with hmk₀ | he_uw
        · exact hall_mk p (List.mem_cons_of_mem _ hp) e he hmk₀
        · exact hnd.1 (List.mem_map.mpr ⟨p, hp,
            hall_disj p (List.mem_cons_of_mem _ hp) (u, w) List.mem_cons_self e he he_uw⟩)
    · exact ⟨fun hf ↦ absurd hf hok,
        fun ⟨hall_mk, _⟩ ↦ absurd (h1.mpr (hall_mk (u, w) List.mem_cons_self)) hok⟩

/-- **Soundness and Completeness of `isCactusDFS`**: for any finite simple graph
`G : SimpleGraph (Fin n)` represented by valid adjacency lists `adj : Fin n → List (Fin n)`
(`G.IsAdjList adj`), `isCactusDFS n adj = true` if and only if `G.IsCactus`. -/
theorem isCactusDFS_eq_true_iff {n : ℕ} {G : SimpleGraph (Fin n)} {adj : Fin n → List (Fin n)}
    (hadj : G.IsAdjList adj) :
    isCactusDFS n adj = true ↔ G.IsCactus := by
  cases n with
  | zero =>
    simp only [isCactusDFS, isCactusDFSRun]
    exact ⟨fun h ↦ (by cases h), fun hG ↦ Fin.elim0 hG.1.nonempty.some⟩
  | succ m =>
    dsimp only [isCactusDFS, isCactusDFSRun]
    let stFinal := dfsRunFuel adj (dfsFuel adj) (cactusDfsInit adj 0)
    obtain ⟨hinv, _, hstack_fn⟩ := dfsRunFuel_inv_and_steps hadj (0 : Fin (m + 1)) (dfsFuel adj)
      (cactusDfsInit adj 0) (dfsInv_init hadj 0)
    have hinit_pot := dfsPotential_dfsInit_add_one adj (0 : Fin (m + 1))
    have hstack_empty : stFinal.stack = [] := hstack_fn (by dsimp [dfsFuel]; omega)
    have hall_iff :
        stFinal.visitedCount = m + 1 ↔ ∀ v : Fin (m + 1), stFinal.color v ≠ .unvisited := by
      rw [hinv.visitedCount_eq]; constructor
      · intro hcard v
        exact (Finset.mem_filter.mp (Finset.eq_univ_iff_forall.mp
          (Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard)) v)).2
      · intro hall
        rw [show (Finset.univ.filter fun x : Fin (m + 1) ↦ stFinal.color x ≠ .unvisited) =
            Finset.univ from by ext v; simp [hall v], Finset.card_univ, Fintype.card_fin]
    split_ifs with hvis
    · simp only [bne_iff_ne, ne_eq] at hvis; simp only [false_iff]
      intro hG; apply hvis; rw [hall_iff]; intro v; obtain ⟨p⟩ := hG.1.preconnected 0 v
      suffices ∀ {a b : Fin (m + 1)} (q : G.Walk a b),
          stFinal.color a ≠ .unvisited → stFinal.color b ≠ .unvisited from this p hinv.root_vis
      intro a b q; induction q with
      | nil => exact id
      | @cons a b c hab _ ih =>
        intro ha; apply ih
        exact (hinv.inspected_cov a b ha ((hadj.2 a b).mpr hab)
          (fun rem hm ↦ by rw [hstack_empty] at hm; cases hm)).1
    · simp only [bne_iff_ne, ne_eq, not_not] at hvis; dsimp only
      have hall : ∀ v, stFinal.color v ≠ .unvisited := hall_iff.mp hvis
      have hno : ∀ x, stFinal.parent x ≠ some x := fun x hx ↦
        G.ne_of_adj (hinv.parent_adj x x hx).1 rfl
      obtain ⟨hTG, hT⟩ := dfsTree_le_and_isTree 0 hinv hall; let T := dfsTree stFinal.parent hno
      have hL_spec : ∀ p ∈ stFinal.backEdges,
          IsParentAncestor stFinal.parent p.2 p.1 ∧ stFinal.depth p.1 < m + 2 :=
        fun p hp ↦ ⟨(hinv.backEdges_spec p hp).2.2.2.1,
          Nat.lt_succ_of_lt (depth_lt_of_dfsInv hinv hall p.1)⟩
      rw [markBackEdgesLoop_spec (fun u p h ↦ (hinv.parent_adj u p h).2.2.2) hT
        stFinal.backEdges (fun _ ↦ false) (stFinal.steps + 1) hL_spec hinv.backEdges_nodup]
      have hno_marked : ∀ p ∈ stFinal.backEdges, ∀ e ∈ (hT.uniquePath p.1 p.2).edges,
          ¬ MarkedEdge stFinal.parent (fun _ ↦ false) e := fun p _ e _ ⟨_, _, _, hmk, _⟩ ↦
        Bool.noConfusion hmk
      rw [iff_true_intro hno_marked, true_and, isCactus_iff_hasDisjointFundamentalPaths hTG hT]
      constructor
      · intro hdisj u₁ v₁ u₂ v₂ hc₁ hc₂ e he₁ he₂
        have hcov : ∀ {a b : Fin (m + 1)}, (G.coTree T).Adj a b →
            (a, b) ∈ stFinal.backEdges ∨ (b, a) ∈ stFinal.backEdges := fun {a b} hab ↦ by
          have h2 := (hinv.inspected_cov a b (hall a) ((hadj.2 a b).mpr hab.1)
            (fun rem hm ↦ by rw [hstack_empty] at hm; cases hm)).2
          rcases h2 with h | h | h | h <;>
            first | exact (hab.2 (Or.inr h)).elim | exact (hab.2 (Or.inl h)).elim |
              exact Or.inl h | exact Or.inr h
        have hpath_symm : ∀ {a b : Fin (m + 1)} (e : Sym2 (Fin (m + 1))),
            e ∈ (hT.uniquePath a b).edges ↔ e ∈ (hT.uniquePath b a).edges := fun {a b} e ↦ by
          rw [← hT.uniquePath_reverse b a, Walk.edges_reverse, List.mem_reverse]
        rcases hcov hc₁ with h1 | h1 <;> rcases hcov hc₂ with h2 | h2
        · exact hdisj (u₁, v₁) h1 (u₂, v₂) h2 e he₁ he₂
        · exact (hdisj (u₁, v₁) h1 (v₂, u₂) h2 e he₁ ((hpath_symm e).mp he₂)).trans Sym2.eq_swap
        · exact Sym2.eq_swap.trans (hdisj (v₁, u₁) h1 (u₂, v₂) h2 e ((hpath_symm e).mp he₁) he₂)
        · exact Sym2.eq_swap.trans ((hdisj (v₁, u₁) h1 (v₂, u₂) h2 e
            ((hpath_symm e).mp he₁) ((hpath_symm e).mp he₂)).trans Sym2.eq_swap)
      · intro hdisj p₁ hp₁ p₂ hp₂ e he₁ he₂
        have hco : ∀ p ∈ stFinal.backEdges, (G.coTree T).Adj p.1 p.2 := fun p hp ↦ by
          obtain ⟨hadj_p, hpar_p, _, _⟩ := hinv.backEdges_spec p hp
          refine ⟨hadj_p, ?_⟩; rintro (h | h)
          · exact hpar_p h
          · have := (hinv.parent_adj p.2 p.1 h).2.2.2; omega
        exact hdisj (hco p₁ hp₁) (hco p₂ hp₂) he₁ he₂

/-- Computable `Decidable` instance for `G.IsCactus` on `SimpleGraph (Fin n)` powered by the
linear-time DFS decider `isCactusDFS`. -/
instance instDecidableIsCactusFin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Decidable G.IsCactus :=
  decidable_of_iff (isCactusDFS n G.toAdjList = true)
    (isCactusDFS_eq_true_iff G.isAdjList_toAdjList)

/-- Correctness of `isCactusDFS` on `CactusAdjListGraph`. -/
theorem CactusAdjListGraph.isCactusDFS_eq_true_iff (G : CactusAdjListGraph) :
    isCactusDFS G.numVerts G.adj = true ↔ G.toSimpleGraph.IsCactus :=
  SimpleGraph.isCactusDFS_eq_true_iff G.isAdjList

/-- Linear step bound of `isCactusDFS` on `CactusAdjListGraph` in terms of `G.inputSize`:
`isCactusDFSSteps G.numVerts G.adj ≤ 3 * (G.inputSize + 1)`. -/
theorem CactusAdjListGraph.isCactusDFSSteps_le_inputSize (G : CactusAdjListGraph) :
    isCactusDFSSteps G.numVerts G.adj ≤ 3 * (G.inputSize + 1) := by
  have h1 := isCactusDFSSteps_le G.isAdjList; have h2 := G.inputSize_eq; omega

end DFSCactusRecognition

/-! ### Section 4: Concrete Benchmark Witnesses -/

section RecognitionWitnesses

/-- Boolean adjacency predicate for the two-triangle cactus on `Fin 5`. -/
def twoTriangleAdjBool (u v : Fin 5) : Bool :=
  (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) ||
  (u == 1 && (v == 0 || v == 2)) || (u == 2 && (v == 0 || v == 1)) ||
  (u == 3 && (v == 0 || v == 4)) || (u == 4 && (v == 0 || v == 3))

/-- Concrete `Fin 5` realization of `twoTriangleCactus` (two triangles sharing vertex `0`). -/
def twoTriangleCactusFin5 : SimpleGraph (Fin 5) where
  Adj u v := twoTriangleAdjBool u v = true
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all [twoTriangleAdjBool]⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all [twoTriangleAdjBool]⟩

/-- Computable decidable adjacency instance for `twoTriangleCactusFin5`. -/
instance instDecidableRelTwoTriangleCactusFin5 : DecidableRel twoTriangleCactusFin5.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (twoTriangleAdjBool u v = true))

/-- Canonical graph isomorphism between `twoTriangleCactus` and `twoTriangleCactusFin5`. -/
def twoTriangleCactusIsoFin5 : twoTriangleCactus ≃g twoTriangleCactusFin5 where
  toEquiv := finSumFinEquiv (m := 3) (n := 2)
  map_rel_iff' := fun {a b} ↦ by
    rw [twoTriangleCactus_def]
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [attachGraph_adj_inl_inl, attachGraph_adj_inr_inr,
        attachGraph_adj_inl_inr, attachGraph_adj_inr_inl, Set.mem_univ, and_true,
        cycleGraph_adj, pathGraph_adj] <;>
      fin_cases a <;> fin_cases b <;> decide

theorem isCactus_twoTriangleCactusFin5 : twoTriangleCactusFin5.IsCactus :=
  twoTriangleCactusIsoFin5.isCactus_iff.mpr isCactus_twoTriangleCactus

/-- Positive witness: `isCactusDFS` accepts `cycleGraph 4` in linear time. -/
theorem isCactusDFS_cycleGraph_four :
    isCactusDFS 4 (cycleGraph 4).toAdjList = true ∧
      isCactusDFSSteps 4 (cycleGraph 4).toAdjList ≤ 3 * (4 + (cycleGraph 4).edgeFinset.card + 1) :=
  ⟨(isCactusDFS_eq_true_iff (isAdjList_toAdjList _)).mpr isUniformCactus_cycleGraph_four.isCactus,
   isCactusDFSSteps_le (isAdjList_toAdjList _)⟩

/-- Positive witness: `isCactusDFS` accepts `twoTriangleCactusFin5` (`|V| = 5, |E| = 6`). -/
theorem isCactusDFS_twoTriangleCactusFin5 :
    isCactusDFS 5 twoTriangleCactusFin5.toAdjList = true ∧
      isCactusDFSSteps 5 twoTriangleCactusFin5.toAdjList ≤
        3 * (5 + twoTriangleCactusFin5.edgeFinset.card + 1) :=
  ⟨(isCactusDFS_eq_true_iff (isAdjList_toAdjList _)).mpr isCactus_twoTriangleCactusFin5,
   isCactusDFSSteps_le (isAdjList_toAdjList _)⟩

/-- Negative witness: `isCactusDFS` rejects `diamondGraph` in linear time. -/
theorem isCactusDFS_diamondGraph :
    isCactusDFS 4 diamondGraph.toAdjList = false ∧
      isCactusDFSSteps 4 diamondGraph.toAdjList ≤ 3 * (4 + diamondGraph.edgeFinset.card + 1) :=
  ⟨Bool.eq_false_iff.mpr ((isCactusDFS_eq_true_iff (isAdjList_toAdjList _)).not.mpr
    not_isCactus_diamondGraph), isCactusDFSSteps_le (isAdjList_toAdjList _)⟩

/-- Negative witness: `isCactusDFS` rejects `completeGraph (Fin 4)` (`⊤ : SimpleGraph (Fin 4)`). -/
theorem isCactusDFS_completeGraph_four :
    isCactusDFS 4 (⊤ : SimpleGraph (Fin 4)).toAdjList = false ∧
      isCactusDFSSteps 4 (⊤ : SimpleGraph (Fin 4)).toAdjList ≤
        3 * (4 + (⊤ : SimpleGraph (Fin 4)).edgeFinset.card + 1) :=
  ⟨Bool.eq_false_iff.mpr ((isCactusDFS_eq_true_iff (isAdjList_toAdjList _)).not.mpr
    not_isCactus_completeGraph_four), isCactusDFSSteps_le (isAdjList_toAdjList _)⟩

/-- `CactusAdjListGraph` benchmark instance for `cycleGraph 4`. -/
def cycleFourAdjList : CactusAdjListGraph := toCactusAdjListGraph (cycleGraph 4)

/-- `CactusAdjListGraph` benchmark instance for `twoTriangleCactusFin5`. -/
def twoTriangleCactusAdjList : CactusAdjListGraph := toCactusAdjListGraph twoTriangleCactusFin5

/-- `CactusAdjListGraph` benchmark instance for `diamondGraph`. -/
def diamondAdjList : CactusAdjListGraph := toCactusAdjListGraph diamondGraph

/-- `CactusAdjListGraph` benchmark instance for `completeGraph (Fin 4)`. -/
def completeFourAdjList : CactusAdjListGraph := toCactusAdjListGraph (⊤ : SimpleGraph (Fin 4))

theorem cactusAdjListGraph_witnesses :
    isCactusDFS cycleFourAdjList.numVerts cycleFourAdjList.adj = true ∧
    isCactusDFS twoTriangleCactusAdjList.numVerts twoTriangleCactusAdjList.adj = true ∧
    isCactusDFS diamondAdjList.numVerts diamondAdjList.adj = false ∧
    isCactusDFS completeFourAdjList.numVerts completeFourAdjList.adj = false :=
  ⟨isCactusDFS_cycleGraph_four.1, isCactusDFS_twoTriangleCactusFin5.1,
   isCactusDFS_diamondGraph.1, isCactusDFS_completeGraph_four.1⟩

end RecognitionWitnesses

end SimpleGraph
