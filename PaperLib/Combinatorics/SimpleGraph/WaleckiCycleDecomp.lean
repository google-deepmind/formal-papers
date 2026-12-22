/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Combinatorics.Graph.Degree

import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Delete

/-!
# Walecki's Cycle Decomposition of the Doubled Complete Graph

This module formalizes Walecki's unified cycle decomposition of the doubled complete graph
$2K_n$ into $n$ cycles of length $n - 1$ (one avoiding each vertex) for all $n \ge 4$
(both even and odd), together with its multigraph formulation on `Graph.twoCompleteGraph`
for all $n \ge 3$ (combining the $n \ge 4$ Walecki family with the $n = 3$ 2-cycle
decomposition) and the sharp $n = 2$ impossibility boundaries on both `SimpleGraph` and
`Graph.twoCompleteGraph`.

## Main declarations

* `SimpleGraph.waleckiZigzagVertex`, `SimpleGraph.waleckiBaseCycleGraph`,
  `SimpleGraph.waleckiZeroCycleGraph`, `SimpleGraph.waleckiCycleGraph`: the unified
  Walecki cycle family on `Option (ZMod m)` for $m = n - 1 \ge 3$.
* `SimpleGraph.isCycle_waleckiBaseCycleGraph`, `SimpleGraph.isCycle_waleckiZeroCycleGraph`,
  `SimpleGraph.isCycle_waleckiCycleGraph`, `SimpleGraph.neighborSet_waleckiCycleGraph_self`,
  `SimpleGraph.encard_neighborSet_waleckiCycleGraph`: cycle structure, vertex support,
  and vertex degrees of each Walecki subgraph.
* `SimpleGraph.ncard_waleckiCycleGraph_adj`: every unordered pair of distinct vertices in
  `Option (ZMod m)` is an edge of `SimpleGraph.waleckiCycleGraph m p` for exactly `2` values
  of `p`.
* `SimpleGraph.exists_doubleComplete_cycleDecomposition`: Walecki's cycle double
  decomposition of $K_V$ into $|V|$ cycles of length $|V| - 1$ avoiding each vertex for any
  finite type `V` with `4 ≤ Fintype.card V`.
* `Graph.twoCompleteGraph`, `Graph.exists_doubleComplete_cycleDecomposition`,
  `Graph.exists_doubleComplete_cycleDecomposition_of_three_le`: the doubled complete
  multigraph $2K_V$ and its partition into $|V|$ spanning subgraphs consisting of
  edge-disjoint cycles of length $|V| - 1$ avoiding each vertex for `4 ≤ Fintype.card V`
  and for all `3 ≤ Fintype.card V`.
* `Graph.exists_doubleComplete_cycleDecomposition_fin_three`,
  `Graph.not_exists_doubleComplete_cycleDecomposition_fin_two`,
  `SimpleGraph.not_exists_doubleComplete_cycleDecomposition_fin_two`: sharp small-$n$
  boundary witnesses on `Fin 3` (2-cycle multigraph decomposition) and `Fin 2`.

## References

* Stacie Baumann, Mika Olufemi, Stafford Yerger, *Embedding equitable (s,p)-edge-colorings of
  $K_n$*, arXiv:2610.07546 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Function
open scoped Graph Sym2

universe u v

namespace SimpleGraph

/-! ### Walecki Model Cycle Family on `Option (ZMod m)` -/

section ModelDefinitions

/-- The `j`-th vertex in `(ZMod m) \ {0}` of Walecki's zigzag Hamiltonian cycle, alternating
between `+1, -1, +2, -2, ...` modulo `m`. -/
def waleckiZigzagVertex (m : ℕ) (j : ℕ) : ZMod m :=
  if Even j then ((j / 2 + 1 : ℕ) : ZMod m) else -((j / 2 + 1 : ℕ) : ZMod m)

/-- Unfolding characterization of `SimpleGraph.waleckiZigzagVertex`. -/
theorem waleckiZigzagVertex_def (m : ℕ) (j : ℕ) :
    waleckiZigzagVertex m j =
      if Even j then ((j / 2 + 1 : ℕ) : ZMod m) else -((j / 2 + 1 : ℕ) : ZMod m) := (rfl)

/-- The star-avoiding base cycle on `Option (ZMod m)` spanning `{some x | x : ZMod m}` with
step `±1`, leaving `none` isolated. -/
def waleckiBaseCycleGraph (m : ℕ) : SimpleGraph (Option (ZMod m)) :=
  SimpleGraph.fromEdgeSet {e | ∃ x : ZMod m, e = s(some x, some (x + 1))}

/-- Unfolding characterization of `SimpleGraph.waleckiBaseCycleGraph`. -/
theorem waleckiBaseCycleGraph_def (m : ℕ) :
    waleckiBaseCycleGraph m =
      SimpleGraph.fromEdgeSet {e | ∃ x : ZMod m, e = s(some x, some (x + 1))} := (rfl)

/-- The base zigzag cycle on `Option (ZMod m)` spanning `Option (ZMod m) \ {some 0}` through
`none` and `some (waleckiZigzagVertex m j)` for `0 ≤ j ≤ m - 2`. -/
def waleckiZeroCycleGraph (m : ℕ) : SimpleGraph (Option (ZMod m)) :=
  SimpleGraph.fromEdgeSet
    ({s(none, some (waleckiZigzagVertex m 0)), s(none, some (waleckiZigzagVertex m (m - 2)))} ∪
      {e | ∃ j : Fin (m - 2),
        e = s(some (waleckiZigzagVertex m j.val), some (waleckiZigzagVertex m (j.val + 1)))})

/-- Unfolding characterization of `SimpleGraph.waleckiZeroCycleGraph`. -/
theorem waleckiZeroCycleGraph_def (m : ℕ) :
    waleckiZeroCycleGraph m =
      SimpleGraph.fromEdgeSet
        ({s(none, some (waleckiZigzagVertex m 0)),
          s(none, some (waleckiZigzagVertex m (m - 2)))} ∪
          {e | ∃ j : Fin (m - 2),
            e = s(some (waleckiZigzagVertex m j.val),
              some (waleckiZigzagVertex m (j.val + 1)))}) := (rfl)

/-- The Walecki cycle family on `Option (ZMod m)` indexed by the omitted vertex `p`:
`waleckiCycleGraph m none` is `waleckiBaseCycleGraph m`, while `waleckiCycleGraph m (some t)`
translates `waleckiZeroCycleGraph m` by `x ↦ x + t`. -/
def waleckiCycleGraph (m : ℕ) : Option (ZMod m) → SimpleGraph (Option (ZMod m))
  | none => waleckiBaseCycleGraph m
  | some t => Equiv.simpleGraph (Equiv.optionCongr (Equiv.addRight t)) (waleckiZeroCycleGraph m)

/-- At `p = none`, `SimpleGraph.waleckiCycleGraph` evaluates to `waleckiBaseCycleGraph m`. -/
@[simp, grind =]
theorem waleckiCycleGraph_none (m : ℕ) :
    waleckiCycleGraph m none = waleckiBaseCycleGraph m := (rfl)

/-- At `p = some t`, `SimpleGraph.waleckiCycleGraph` is the `t`-translate of
`waleckiZeroCycleGraph m`. -/
@[simp, grind =]
theorem waleckiCycleGraph_some (m : ℕ) (t : ZMod m) :
    waleckiCycleGraph m (some t) =
      Equiv.simpleGraph (Equiv.optionCongr (Equiv.addRight t)) (waleckiZeroCycleGraph m) := (rfl)

end ModelDefinitions

/-! ### Zigzag Arithmetic and Cycle Structure on `Option (ZMod m)` -/

section ModelProperties

private theorem val_natCast_ne_zero {m k : ℕ} (hm : 3 ≤ m) (hk0 : 0 < k) (hkm : k < m) :
    (k : ZMod m) ≠ 0 := by
  let _ : NeZero m := ⟨by omega⟩
  intro h0
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkm, ZMod.val_zero] at hv
  omega

private theorem val_waleckiZigzagVertex {m j : ℕ} (hm : 3 ≤ m) (hj : j < m - 1) :
    (waleckiZigzagVertex m j).val =
      if Even j then j / 2 + 1 else m - (j / 2 + 1) := by
  let _ : NeZero m := ⟨by omega⟩
  have hlt : j / 2 + 1 < m := by omega
  rw [waleckiZigzagVertex_def]
  split_ifs with he
  · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  · let _ : NeZero ((j / 2 + 1 : ℕ) : ZMod m) := ⟨val_natCast_ne_zero hm (by omega) hlt⟩
    rw [ZMod.val_neg_of_ne_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private theorem waleckiZigzagVertex_ne_zero {m j : ℕ} (hm : 3 ≤ m) (hj : j < m - 1) :
    waleckiZigzagVertex m j ≠ 0 := by
  intro h0
  have hv := congrArg ZMod.val h0
  rw [val_waleckiZigzagVertex hm hj, ZMod.val_zero] at hv
  by_cases he : Even j <;> simp only [he, ↓reduceIte] at hv <;> omega

private theorem waleckiZigzagVertex_inj {m i j : ℕ} (hm : 3 ≤ m)
    (hi : i < m - 1) (hj : j < m - 1)
    (heq : waleckiZigzagVertex m i = waleckiZigzagVertex m j) : i = j := by
  have hv := congrArg ZMod.val heq
  rw [val_waleckiZigzagVertex hm hi, val_waleckiZigzagVertex hm hj] at hv
  by_cases hei : Even i <;> by_cases hej : Even j <;>
    simp only [hei, hej, ↓reduceIte] at hv
  · have := Nat.even_iff.mp hei; have := Nat.even_iff.mp hej; omega
  · have := Nat.even_iff.mp hei; have := Nat.not_even_iff.mp hej; omega
  · have := Nat.not_even_iff.mp hei; have := Nat.even_iff.mp hej; omega
  · have := Nat.not_even_iff.mp hei; have := Nat.not_even_iff.mp hej; omega

private theorem waleckiZigzagVertex_succ_sub (m j : ℕ) :
    waleckiZigzagVertex m (j + 1) - waleckiZigzagVertex m j =
      if Even j then -((j + 2 : ℕ) : ZMod m) else ((j + 2 : ℕ) : ZMod m) := by
  by_cases he : Even j
  · have ho : ¬ Even (j + 1) := by rw [Nat.even_add_one, not_not]; exact he
    have hj2 := Nat.even_iff.mp he
    have h2 : j / 2 + 1 + (j / 2 + 1) = j + 2 := by omega
    simp only [waleckiZigzagVertex_def, he, ho, ↓reduceIte]
    rw [show (j + 1) / 2 = j / 2 by omega, ← h2]
    push_cast; ring
  · have he' : Even (j + 1) := Nat.even_add_one.mpr he
    have hj2 := Nat.not_even_iff.mp he
    have h2 : j / 2 + 1 + 1 + (j / 2 + 1) = j + 2 := by omega
    simp only [waleckiZigzagVertex_def, he, he', ↓reduceIte]
    rw [show (j + 1) / 2 = j / 2 + 1 by omega, sub_neg_eq_add, ← Nat.cast_add, h2]

private theorem waleckiBaseCycleGraph_adj_iff {m : ℕ} (hm : 3 ≤ m) (u v : Option (ZMod m)) :
    (waleckiBaseCycleGraph m).Adj u v ↔ ∃ x : ZMod m, s(u, v) = s(some x, some (x + 1)) := by
  rw [waleckiBaseCycleGraph_def, fromEdgeSet_adj]
  refine ⟨fun ⟨h, _⟩ ↦ h, fun ⟨x, hx⟩ ↦ ⟨⟨x, hx⟩, fun huv ↦ ?_⟩⟩
  subst huv
  rcases Sym2.eq_iff.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    have h12 := Option.some.inj (h1.symm.trans h2)
  · exact val_natCast_ne_zero hm (k := 1) (by omega) (by omega)
      (by rw [Nat.cast_one]; linear_combination -h12)
  · exact val_natCast_ne_zero hm (k := 1) (by omega) (by omega)
      (by rw [Nat.cast_one]; linear_combination h12)

private def baseChainWalk (m : ℕ) (hm : 3 ≤ m) :
    (k : ℕ) → (waleckiBaseCycleGraph m).Walk (some (k : ZMod m)) (some ((0 : ℕ) : ZMod m))
  | 0 => .nil
  | k + 1 =>
    .cons ((waleckiBaseCycleGraph_adj_iff hm _ _).mpr
      ⟨(k : ZMod m), by rw [Nat.cast_add, Nat.cast_one, Sym2.eq_swap]⟩) (baseChainWalk m hm k)

private theorem length_baseChainWalk (m : ℕ) (hm : 3 ≤ m) (k : ℕ) :
    (baseChainWalk m hm k).length = k := by
  induction k with | zero => rfl | succ k ih => rw [baseChainWalk, Walk.length_cons, ih]

private theorem getVert_baseChainWalk (m : ℕ) (hm : 3 ≤ m) (k i : ℕ) (hi : i ≤ k) :
    (baseChainWalk m hm k).getVert i = some ((k - i : ℕ) : ZMod m) := by
  induction k generalizing i with
  | zero => cases Nat.eq_zero_of_le_zero hi; rfl
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [baseChainWalk, Walk.getVert_cons_succ, ih i (by omega), Nat.succ_sub_succ_eq_sub]

private theorem mem_edges_baseChainWalk (m : ℕ) (hm : 3 ≤ m) (k j : ℕ) (hj : j < k) :
    s(some ((j + 1 : ℕ) : ZMod m), some (j : ZMod m)) ∈ (baseChainWalk m hm k).edges := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [baseChainWalk, Walk.edges_cons, List.mem_cons]
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
    exacts [Or.inl rfl, Or.inr (ih hlt)]

/-- `waleckiBaseCycleGraph m` (`3 ≤ m`) is a single cycle of length `m` spanning
`{q | q ≠ none}`. -/
theorem isCycle_waleckiBaseCycleGraph {m : ℕ} (hm : 3 ≤ m) :
    ∃ (u : Option (ZMod m)) (w : (waleckiBaseCycleGraph m).Walk u u),
      w.IsCycle ∧ w.length = m ∧
      (∀ q, q ∈ w.support ↔ q ≠ none) ∧
      ∀ x y, (waleckiBaseCycleGraph m).Adj x y ↔ s(x, y) ∈ w.edges := by
  let _ : NeZero m := ⟨by omega⟩
  have hclose : (waleckiBaseCycleGraph m).Adj
      (some ((0 : ℕ) : ZMod m)) (some ((m - 1 : ℕ) : ZMod m)) := by
    refine (waleckiBaseCycleGraph_adj_iff hm _ _).mpr ⟨((m - 1 : ℕ) : ZMod m), ?_⟩
    rw [Nat.cast_zero, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega), ZMod.natCast_self,
      Sym2.eq_swap]
  let p := baseChainWalk m hm (m - 1)
  let w : (waleckiBaseCycleGraph m).Walk
      (some ((0 : ℕ) : ZMod m)) (some ((0 : ℕ) : ZMod m)) := .cons hclose p
  have hlen : w.length = m := by rw [Walk.length_cons, length_baseChainWalk]; omega
  have hp_path : p.IsPath := by
    refine (Walk.isPath_iff_injective_get_support p).mpr fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_
    have hi' : i ≤ m - 1 := by
      have h := p.length_support; rw [length_baseChainWalk] at h; omega
    have hj' : j ≤ m - 1 := by
      have h := p.length_support; rw [length_baseChainWalk] at h; omega
    simp only [List.get_eq_getElem, Walk.support_getElem_eq_getVert, p] at hij
    rw [getVert_baseChainWalk m hm (m - 1) i hi',
      getVert_baseChainWalk m hm (m - 1) j hj'] at hij
    have hv := congrArg ZMod.val (Option.some.inj hij)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
    exact Fin.ext (by dsimp only; omega)
  have htail : w.tail.IsPath :=
    (Walk.tail_cons hclose p).symm ▸ (Walk.isPath_copy p _ _).mpr hp_path
  refine ⟨some ((0 : ℕ) : ZMod m), w,
    Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨htail, by omega⟩,
    hlen, fun q ↦ ?_, fun x y ↦ ?_⟩
  · cases q with
    | none =>
      refine ⟨fun hmem ↦ ?_, fun hne ↦ absurd rfl hne⟩
      obtain ⟨i, hget, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
      cases i with
      | zero => simp [w] at hget
      | succ i =>
        rw [hlen] at hi
        simp only [w, p, Walk.getVert_cons_succ,
          getVert_baseChainWalk m hm (m - 1) i (by omega), reduceCtorEq] at hget
    | some x =>
      refine ⟨fun _ ↦ Option.some_ne_none x, fun _ ↦ ?_⟩
      have hxlt : x.val < m := ZMod.val_lt x
      refine Walk.mem_support_iff_exists_getVert.mpr ⟨m - x.val, ?_, by rw [hlen]; omega⟩
      cases hxv : x.val with
      | zero =>
        rw [show m - 0 = (m - 1) + 1 by omega]
        simp only [w, p, Walk.getVert_cons_succ,
          getVert_baseChainWalk m hm (m - 1) (m - 1) le_rfl, Nat.sub_self]
        exact congrArg some (ZMod.val_injective m (by rw [ZMod.val_natCast, Nat.zero_mod, hxv]))
      | succ k =>
        have hkm : k + 1 < m := by omega
        rw [show m - (k + 1) = (m - 2 - k) + 1 by omega]
        simp only [w, p, Walk.getVert_cons_succ,
          getVert_baseChainWalk m hm (m - 1) (m - 2 - k) (by omega)]
        rw [show m - 1 - (m - 2 - k) = k + 1 by omega, ← hxv, ZMod.natCast_zmod_val]
  · refine ⟨fun hadj ↦ ?_, fun he ↦ w.adj_of_mem_edges he⟩
    obtain ⟨a, ha⟩ := (waleckiBaseCycleGraph_adj_iff hm x y).mp hadj
    rw [ha]
    have halt : a.val < m := ZMod.val_lt a
    rcases Nat.lt_or_eq_of_le (show a.val ≤ m - 1 by omega) with hlt | heq
    · have hmem := mem_edges_baseChainWalk m hm (m - 1) a.val hlt
      have ha1 : (((a.val + 1 : ℕ) : ZMod m)) = a + 1 := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [ha1, ZMod.natCast_zmod_val, Sym2.eq_swap] at hmem
      exact List.mem_cons_of_mem _ hmem
    · have haeq : a = ((m - 1 : ℕ) : ZMod m) := by rw [← heq, ZMod.natCast_zmod_val]
      have ha1 : a + 1 = ((0 : ℕ) : ZMod m) := by
        rw [haeq, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega), ZMod.natCast_self,
          Nat.cast_zero]
      rw [ha1, haeq, Sym2.eq_swap]
      exact List.mem_cons_self

private theorem waleckiZeroCycleGraph_adj_iff {m : ℕ} (hm : 3 ≤ m) (u v : Option (ZMod m)) :
    (waleckiZeroCycleGraph m).Adj u v ↔
      s(u, v) = s(none, some (waleckiZigzagVertex m 0)) ∨
      s(u, v) = s(none, some (waleckiZigzagVertex m (m - 2))) ∨
      ∃ j : Fin (m - 2),
        s(u, v) = s(some (waleckiZigzagVertex m j.val), some (waleckiZigzagVertex m (j.val +
            1))) := by
  rw [waleckiZeroCycleGraph_def, fromEdgeSet_adj]
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, ne_eq]
  refine ⟨fun ⟨h, _⟩ ↦ by tauto, fun h ↦ ⟨by tauto, fun huv ↦ ?_⟩⟩
  subst huv
  rcases h with h | h | ⟨j, h⟩
  · rcases Sym2.eq_iff.mp h with ⟨⟨⟩, ⟨⟩⟩ | ⟨⟨⟩, ⟨⟩⟩
  · rcases Sym2.eq_iff.mp h with ⟨⟨⟩, ⟨⟩⟩ | ⟨⟨⟩, ⟨⟩⟩
  · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (waleckiZigzagVertex_inj hm (i := j.val) (j := j.val + 1)
        (by omega) (by omega) (Option.some.inj (h1.symm.trans h2))) (by omega)
    · exact absurd (waleckiZigzagVertex_inj hm (i := j.val + 1) (j := j.val)
        (by omega) (by omega) (Option.some.inj (h1.symm.trans h2))) (by omega)

private def zigzagDownWalk (m : ℕ) (hm : 3 ≤ m) :
    (k : ℕ) → (hk : k ≤ m - 2) →
      (waleckiZeroCycleGraph m).Walk (some (waleckiZigzagVertex m k))
        (some (waleckiZigzagVertex m 0))
  | 0, _ => .nil
  | k + 1, hk =>
    .cons ((waleckiZeroCycleGraph_adj_iff hm _ _).mpr
      (Or.inr (Or.inr ⟨⟨k, by omega⟩, Sym2.eq_swap⟩))) (zigzagDownWalk m hm k (by omega))

private theorem length_zigzagDownWalk (m : ℕ) (hm : 3 ≤ m) (k : ℕ) (hk : k ≤ m - 2) :
    (zigzagDownWalk m hm k hk).length = k := by
  induction k with | zero => rfl | succ k ih => rw [zigzagDownWalk, Walk.length_cons, ih]

private theorem getVert_zigzagDownWalk (m : ℕ) (hm : 3 ≤ m) (k : ℕ) (hk : k ≤ m - 2)
    (i : ℕ) (hi : i ≤ k) :
    (zigzagDownWalk m hm k hk).getVert i = some (waleckiZigzagVertex m (k - i)) := by
  induction k generalizing i with
  | zero => cases Nat.eq_zero_of_le_zero hi; rfl
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [zigzagDownWalk, Walk.getVert_cons_succ, ih (by omega) i (by omega),
        Nat.succ_sub_succ_eq_sub]

private theorem mem_edges_zigzagDownWalk (m : ℕ) (hm : 3 ≤ m) (k : ℕ) (hk : k ≤ m - 2)
    (j : ℕ) (hj : j < k) :
    s(some (waleckiZigzagVertex m (j + 1)), some (waleckiZigzagVertex m j)) ∈
      (zigzagDownWalk m hm k hk).edges := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [zigzagDownWalk, Walk.edges_cons, List.mem_cons]
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
    exacts [Or.inl rfl, Or.inr (ih (by omega) hlt)]

/-- `waleckiZeroCycleGraph m` (`3 ≤ m`) is a single cycle of length `m` spanning
`{q | q ≠ some 0}`. -/
theorem isCycle_waleckiZeroCycleGraph {m : ℕ} (hm : 3 ≤ m) :
    ∃ (u : Option (ZMod m)) (w : (waleckiZeroCycleGraph m).Walk u u),
      w.IsCycle ∧ w.length = m ∧
      (∀ q, q ∈ w.support ↔ q ≠ some 0) ∧
      ∀ x y, (waleckiZeroCycleGraph m).Adj x y ↔ s(x, y) ∈ w.edges := by
  have hfirst : (waleckiZeroCycleGraph m).Adj none (some (waleckiZigzagVertex m (m - 2))) :=
    (waleckiZeroCycleGraph_adj_iff hm _ _).mpr (Or.inr (Or.inl rfl))
  have hlast : (waleckiZeroCycleGraph m).Adj (some (waleckiZigzagVertex m 0)) none :=
    (waleckiZeroCycleGraph_adj_iff hm _ _).mpr (Or.inl Sym2.eq_swap)
  let p := (zigzagDownWalk m hm (m - 2) le_rfl).append (.cons hlast .nil)
  let w : (waleckiZeroCycleGraph m).Walk none none := .cons hfirst p
  have hlenp : p.length = m - 1 := by
    rw [Walk.length_append, length_zigzagDownWalk, Walk.length_cons, Walk.length_nil]; omega
  have hlen : w.length = m := by rw [Walk.length_cons, hlenp]; omega
  have hget : ∀ i < m, p.getVert i =
      if i ≤ m - 2 then some (waleckiZigzagVertex m (m - 2 - i)) else none := by
    intro i hi
    rw [Walk.getVert_append, length_zigzagDownWalk m hm (m - 2) le_rfl]
    by_cases hlt : i < m - 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_of_lt hlt) h]
      exact getVert_zigzagDownWalk m hm (m - 2) le_rfl i (Nat.le_of_lt hlt)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hlt) with rfl | hgt
      · simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), show i - (m - 2) = 1 by omega]; rfl
  have hp_path : p.IsPath := by
    refine (Walk.isPath_iff_injective_get_support p).mpr fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_
    have hi' : i < m := by have h := p.length_support; omega
    have hj' : j < m := by have h := p.length_support; omega
    simp only [List.get_eq_getElem, Walk.support_getElem_eq_getVert] at hij
    rw [hget i hi', hget j hj'] at hij
    by_cases hlei : i ≤ m - 2 <;> by_cases hlej : j ≤ m - 2 <;>
      simp only [hlei, hlej, ↓reduceIte] at hij
    · have hinj := waleckiZigzagVertex_inj hm (by omega) (by omega) (Option.some.inj hij)
      exact Fin.ext (by dsimp only; omega)
    · cases hij
    · cases hij
    · exact Fin.ext (by dsimp only; omega)
  have htail : w.tail.IsPath :=
    (Walk.tail_cons hfirst p).symm ▸ (Walk.isPath_copy p _ _).mpr hp_path
  refine ⟨none, w, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨htail, by omega⟩,
    hlen, fun q ↦ ?_, fun x y ↦ ?_⟩
  · cases q with
    | none => exact ⟨fun _ ↦ by simp, fun _ ↦ Walk.start_mem_support w⟩
    | some x =>
      refine ⟨fun hmem h0 ↦ ?_, fun hne ↦ ?_⟩
      · obtain rfl := Option.some.inj h0
        obtain ⟨i, hget0, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
        cases i with
        | zero => simp [w] at hget0
        | succ i =>
          rw [hlen] at hi
          rw [Walk.getVert_cons_succ, hget i (by omega)] at hget0
          split_ifs at hget0 with hle
          exact waleckiZigzagVertex_ne_zero hm (by omega) (Option.some.inj hget0)
      · let _ : NeZero m := ⟨by omega⟩
        have hx0 : x ≠ 0 := fun h ↦ hne (congrArg some h)
        have hxv_pos : 0 < x.val := Nat.pos_of_ne_zero fun hv ↦
          hx0 (ZMod.val_injective m (hv.trans ZMod.val_zero.symm))
        have hxv_lt : x.val < m := ZMod.val_lt x
        let j : ℕ := if x.val ≤ m / 2 then 2 * (x.val - 1) else 2 * (m - x.val) - 1
        have hjlt : j < m - 1 := by dsimp only [j]; split_ifs <;> omega
        have hzj : waleckiZigzagVertex m j = x := by
          apply ZMod.val_injective m
          by_cases hle : x.val ≤ m / 2
          · have hj_eq : j = 2 * (x.val - 1) := by simp [j, hle]
            have hev : Even (2 * (x.val - 1)) := even_two_mul _
            rw [hj_eq, val_waleckiZigzagVertex hm (hj_eq ▸ hjlt),
              ite_eq_left_iff.mpr fun h ↦ absurd hev h]; omega
          · have hj_eq : j = 2 * (m - x.val) - 1 := by simp [j, hle]
            have hod : ¬ Even (2 * (m - x.val) - 1) := by rw [Nat.not_even_iff]; omega
            rw [hj_eq, val_waleckiZigzagVertex hm (hj_eq ▸ hjlt),
              ite_eq_right_iff.mpr fun h ↦ absurd h hod]; omega
        refine Walk.mem_support_iff_exists_getVert.mpr ⟨(m - 2 - j) + 1, ?_, by rw [hlen]; omega⟩
        rw [Walk.getVert_cons_succ, hget (m - 2 - j) (by omega),
          ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
          show m - 2 - (m - 2 - j) = j by omega, hzj]
  · refine ⟨fun hadj ↦ ?_, fun he ↦ w.adj_of_mem_edges he⟩
    simp only [w, p, Walk.edges_cons, Walk.edges_append, Walk.edges_nil, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false]
    rcases (waleckiZeroCycleGraph_adj_iff hm x y).mp hadj with h0 | hm2 | ⟨j, hj⟩
    · exact Or.inr (Or.inr (h0.trans Sym2.eq_swap))
    · exact Or.inl hm2
    · rw [hj, Sym2.eq_swap]
      exact Or.inr (Or.inl (mem_edges_zigzagDownWalk m hm (m - 2) le_rfl j.val j.isLt))

/-- Every graph `waleckiCycleGraph m p` (`3 ≤ m`) is a single cycle of length `m` spanning
`{q | q ≠ p}`. -/
theorem isCycle_waleckiCycleGraph {m : ℕ} (hm : 3 ≤ m) (p : Option (ZMod m)) :
    ∃ (u : Option (ZMod m)) (w : (waleckiCycleGraph m p).Walk u u),
      w.IsCycle ∧ w.length = m ∧
      (∀ q, q ∈ w.support ↔ q ≠ p) ∧
      ∀ x y, (waleckiCycleGraph m p).Adj x y ↔ s(x, y) ∈ w.edges := by
  cases p with
  | none => exact isCycle_waleckiBaseCycleGraph hm
  | some t =>
    obtain ⟨u₀, w₀, hcyc₀, hlen₀, hsupp₀, hedges₀⟩ := isCycle_waleckiZeroCycleGraph hm
    let τ : Option (ZMod m) ≃ Option (ZMod m) := Equiv.optionCongr (Equiv.addRight t)
    let φ : waleckiZeroCycleGraph m ≃g waleckiCycleGraph m (some t) :=
      (Iso.comap τ.symm (waleckiZeroCycleGraph m)).symm
    have hφ_apply : ∀ z, φ z = τ z := fun _ ↦ rfl
    have hτ0 : φ (some 0) = some t := by simp [hφ_apply, τ]
    let w := w₀.map φ.toHom
    refine ⟨φ u₀, w, hcyc₀.map φ.injective, by simpa [w] using hlen₀, fun q ↦ ?_, fun x y ↦ ?_⟩
    · rw [Walk.support_map, List.mem_map]
      refine ⟨?_, fun hne ↦ ⟨φ.symm q, (hsupp₀ (φ.symm q)).mpr ?_, φ.apply_symm_apply q⟩⟩
      · rintro ⟨z, hz, rfl⟩ h0
        exact (hsupp₀ z).mp hz (φ.injective (h0.trans hτ0.symm))
      · intro h0; apply hne; rw [← φ.apply_symm_apply q, h0]; exact hτ0
    · refine ⟨fun hadj ↦ ?_, fun he ↦ w.adj_of_mem_edges he⟩
      have hadj₀ : (waleckiZeroCycleGraph m).Adj (φ.symm x) (φ.symm y) :=
        φ.symm.map_adj_iff.mpr hadj
      rw [Walk.edges_map, List.mem_map]
      exact ⟨s(φ.symm x, φ.symm y), (hedges₀ _ _).mp hadj₀, by simp⟩

/-- The omitted vertex `p` has empty neighbor set in `waleckiCycleGraph m p`. -/
theorem neighborSet_waleckiCycleGraph_self {m : ℕ} (hm : 3 ≤ m) (p : Option (ZMod m)) :
    (waleckiCycleGraph m p).neighborSet p = ∅ := by
  ext q
  simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
  obtain ⟨_, w, _, _, hsupp, hedges⟩ := isCycle_waleckiCycleGraph hm p
  exact fun hadj ↦ (hsupp p).mp (Walk.fst_mem_support_of_mem_edges w ((hedges p q).mp hadj)) rfl

/-- Every active vertex `q ≠ p` has `2` neighbors in `waleckiCycleGraph m p`. -/
theorem encard_neighborSet_waleckiCycleGraph {m : ℕ} (hm : 3 ≤ m)
    {p q : Option (ZMod m)} (hqp : q ≠ p) :
    ((waleckiCycleGraph m p).neighborSet q).encard = 2 := by
  classical
  obtain ⟨_, w, hcyc, _, hsupp, hedges⟩ := isCycle_waleckiCycleGraph hm p
  have hq : q ∈ w.support := (hsupp q).mpr hqp
  let w' := w.rotate q hq
  have hw'_cyc : w'.IsCycle := hcyc.rotate hq
  cases hw'_eq : w' with
  | nil => exact absurd hw'_eq hw'_cyc.ne_nil
  | @cons _ y₁ _ hadj₁ p₁ =>
    have hw'_cyc' : (Walk.cons hadj₁ p₁).IsCycle := hw'_eq ▸ hw'_cyc
    have hp₁_path : p₁.IsPath := ((Walk.cons_isCycle_iff p₁ hadj₁).mp hw'_cyc').1
    have hp₁_len : 2 ≤ p₁.length := by
      have h3 := hw'_cyc'.three_le_length; rw [Walk.length_cons] at h3; omega
    have hp₁_not_nil : ¬ p₁.Nil := by rw [← Walk.length_eq_zero_iff]; omega
    let y₂ := p₁.penultimate
    have hadj₂ : (waleckiCycleGraph m p).Adj y₂ q := Walk.adj_penultimate hp₁_not_nil
    let p' : (waleckiCycleGraph m p).Walk y₁ y₂ := p₁.dropLast
    have hp₁_eq : p'.concat hadj₂ = p₁ := Walk.concat_dropLast hadj₂
    obtain ⟨hp'_path, hq_notMem⟩ := (Walk.isPath_concat hadj₂).mp (hp₁_eq.symm ▸ hp₁_path)
    have hne : y₁ ≠ y₂ := by
      intro hy
      have h0 : p'.length = 0 := Walk.length_eq_zero_iff.mpr (hp'_path.nil_iff_eq.mpr hy)
      have hlen_c := Walk.length_concat p' hadj₂
      rw [hp₁_eq, h0] at hlen_c; omega
    have hnb : (waleckiCycleGraph m p).neighborSet q = {y₁, y₂} := by
      ext z
      rw [mem_neighborSet, hedges, ← (w.rotate_edges q hq).mem_iff]
      change s(q, z) ∈ w'.edges ↔ z ∈ ({y₁, y₂} : Set (Option (ZMod m)))
      rw [hw'_eq, ← hp₁_eq, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append,
        List.mem_cons, List.mem_append, List.mem_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro (h | h | h)
        · rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨h1, _⟩
          exacts [Or.inl rfl, absurd h1 hadj₁.ne]
        · exact absurd (Walk.fst_mem_support_of_mem_edges p' h) hq_notMem
        · rcases Sym2.eq_iff.mp h with ⟨h2, _⟩ | ⟨_, rfl⟩
          exacts [absurd h2.symm hadj₂.ne, Or.inr rfl]
      · rintro (rfl | rfl)
        exacts [Or.inl rfl, Or.inr (Or.inr Sym2.eq_swap)]
    rw [hnb, Set.encard_pair hne]

/-! ### Double-Covering of Every Edge in `Option (ZMod m)` -/

private theorem ncard_waleckiCycleGraph_none_some {m : ℕ} (hm : 3 ≤ m) (x : ZMod m) :
    {p : Option (ZMod m) | (waleckiCycleGraph m p).Adj none (some x)}.ncard = 2 := by
  have hset : {p : Option (ZMod m) | (waleckiCycleGraph m p).Adj none (some x)} =
      {some (x - waleckiZigzagVertex m 0), some (x - waleckiZigzagVertex m (m - 2))} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    cases p with
    | none =>
      simp only [waleckiCycleGraph_none, reduceCtorEq, or_self, iff_false]
      rw [waleckiBaseCycleGraph_adj_iff hm]
      rintro ⟨a, ha⟩
      rcases Sym2.eq_iff.mp ha with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    | some t =>
      simp only [waleckiCycleGraph_some, Equiv.simpleGraph_apply, comap_adj,
        ← Equiv.optionCongr_symm, Equiv.optionCongr_apply, Option.map_none, Option.map_some,
        Equiv.addRight_symm, Equiv.coe_addRight, waleckiZeroCycleGraph_adj_iff hm,
        Option.some.injEq]
      refine ⟨?_, ?_⟩
      · rintro (h | h | ⟨j, hj⟩)
        · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · have h2' : x + -t = waleckiZigzagVertex m 0 := Option.some.inj h2
            exact Or.inl (by linear_combination -h2')
          · cases h1
        · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · have h2' : x + -t = waleckiZigzagVertex m (m - 2) := Option.some.inj h2
            exact Or.inr (by linear_combination -h2')
          · cases h1
        · rcases Sym2.eq_iff.mp hj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
      · rintro (rfl | rfl)
        · exact Or.inl (by congr 2; ring)
        · exact Or.inr (Or.inl (by congr 2; ring))
  have hne : (some (x - waleckiZigzagVertex m 0) : Option (ZMod m)) ≠
      some (x - waleckiZigzagVertex m (m - 2)) := by
    intro heq
    have h0 := waleckiZigzagVertex_inj hm (i := 0) (j := m - 2) (by omega) (by omega)
      (by linear_combination -Option.some.inj heq)
    omega
  rw [hset, Set.ncard_pair hne]

private theorem count_zigzag_diff_plus_neg {m : ℕ} (hm : 3 ≤ m) {d : ZMod m} (hd : d ≠ 0) :
    ((Finset.univ.filter fun j : Fin (m - 2) ↦
        waleckiZigzagVertex m (j.val + 1) - waleckiZigzagVertex m j.val = d).card +
     (Finset.univ.filter fun j : Fin (m - 2) ↦
        waleckiZigzagVertex m (j.val + 1) - waleckiZigzagVertex m j.val = -d).card) =
      if d = 1 ∨ d = -1 then 1 else 2 := by
  classical
  let _ : NeZero m := ⟨by omega⟩
  have hdv_pos : 0 < d.val := Nat.pos_of_ne_zero fun hv ↦
    hd (ZMod.val_injective m (hv.trans ZMod.val_zero.symm))
  have hdv_lt : d.val < m := ZMod.val_lt d
  let _ : NeZero d := ⟨hd⟩
  have hndv : (-d).val = m - d.val := ZMod.val_neg_of_ne_zero d
  have hsum_eq :
      ((Finset.univ.filter fun j : Fin (m - 2) ↦
          waleckiZigzagVertex m (j.val + 1) - waleckiZigzagVertex m j.val = d).card +
       (Finset.univ.filter fun j : Fin (m - 2) ↦
          waleckiZigzagVertex m (j.val + 1) - waleckiZigzagVertex m j.val = -d).card) =
      ((Finset.univ.filter fun j : Fin (m - 2) ↦ j.val + 2 = d.val).card +
       (Finset.univ.filter fun j : Fin (m - 2) ↦ j.val + 2 = m - d.val).card) := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let r : ZMod m := ((j.val + 2 : ℕ) : ZMod m)
    have hr_val : r.val = j.val + 2 := by
      dsimp only [r]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hrd : (r = d) ↔ (j.val + 2 = d.val) := by rw [← (ZMod.val_injective m).eq_iff, hr_val]
    have hrnd : (r = -d) ↔ (j.val + 2 = m - d.val) := by
      rw [← (ZMod.val_injective m).eq_iff, hr_val, hndv]
    rw [waleckiZigzagVertex_succ_sub]
    change (if (if Even j.val then -r else r) = d then 1 else 0) +
        (if (if Even j.val then -r else r) = -d then 1 else 0) = _
    by_cases he : Even j.val
    · simp only [he, ↓reduceIte, neg_eq_iff_eq_neg, neg_neg, hrd, hrnd]; exact add_comm _ _
    · simp only [he, ↓reduceIte, hrd, hrnd]
  rw [hsum_eq]
  have hcount : ∀ v : ℕ, 1 ≤ v → v < m →
      (Finset.univ.filter fun j : Fin (m - 2) ↦ j.val + 2 = v).card = if v = 1 then 0 else 1 := by
    intro v hv1 hvm
    split_ifs with hv_eq
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j _; omega
    · refine Finset.card_eq_one.mpr ⟨⟨v - 2, by omega⟩, Finset.ext fun j ↦ ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
  rw [hcount d.val hdv_pos hdv_lt, hcount (m - d.val) (by omega) (by omega)]
  have h1_ne : (1 : ZMod m) ≠ 0 := by
    simpa only [Nat.cast_one] using val_natCast_ne_zero hm (k := 1) (by omega) (by omega)
  let _ : NeZero (1 : ZMod m) := ⟨h1_ne⟩
  have h1_val : (1 : ZMod m).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hd_pm1 : (d = 1 ∨ d = -1) ↔ d.val = 1 ∨ d.val = m - 1 := by
    rw [← (ZMod.val_injective m).eq_iff, ← (ZMod.val_injective m).eq_iff,
      ZMod.val_neg_of_ne_zero, h1_val]
  by_cases h1 : d = 1 ∨ d = -1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    have hm1 : m - 1 ≠ 1 := by omega
    rcases hd_pm1.mp h1 with hv1 | hvm1
    · simp [hv1, hm1]
    · simp [hvm1, hm1, show m - (m - 1) = 1 by omega]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    have hnot : ¬ (d.val = 1 ∨ d.val = m - 1) := mt hd_pm1.mpr h1
    simp [show d.val ≠ 1 from fun h ↦ hnot (Or.inl h), show m - d.val ≠ 1 by omega]

private theorem ncard_waleckiCycleGraph_some_some {m : ℕ} (hm : 3 ≤ m)
    {x y : ZMod m} (hxy : x ≠ y) :
    {p : Option (ZMod m) | (waleckiCycleGraph m p).Adj (some x) (some y)}.ncard = 2 := by
  classical
  let d : ZMod m := y - x
  have hd : d ≠ 0 := sub_ne_zero.mpr hxy.symm
  let S₁ := Finset.univ.filter fun j : Fin (m - 2) ↦
    waleckiZigzagVertex m (j.val + 1) - waleckiZigzagVertex m j.val = d
  let S₂ := Finset.univ.filter fun j : Fin (m - 2) ↦
    waleckiZigzagVertex m (j.val + 1) - waleckiZigzagVertex m j.val = -d
  let T : Finset (ZMod m) :=
    S₁.image (fun j ↦ x - waleckiZigzagVertex m j.val) ∪
    S₂.image (fun j ↦ x - waleckiZigzagVertex m (j.val + 1))
  have hinj₁ : Set.InjOn (fun j : Fin (m - 2) ↦ x - waleckiZigzagVertex m j.val) S₁ :=
    fun j₁ _ j₂ _ heq ↦ Fin.ext
      (waleckiZigzagVertex_inj hm (by omega) (by omega) (by linear_combination -heq))
  have hinj₂ : Set.InjOn (fun j : Fin (m - 2) ↦ x - waleckiZigzagVertex m (j.val + 1)) S₂ := by
    intro j₁ _ j₂ _ heq
    have h1 := waleckiZigzagVertex_inj hm (i := j₁.val + 1) (j := j₂.val + 1) (by omega) (by omega)
      (by dsimp only at heq; linear_combination -heq)
    exact Fin.ext (by omega)
  have hdisj : Disjoint (S₁.image (fun j ↦ x - waleckiZigzagVertex m j.val))
      (S₂.image (fun j ↦ x - waleckiZigzagVertex m (j.val + 1))) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp ht1
    obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp ht2
    have hidx : j₁.val = j₂.val + 1 := waleckiZigzagVertex_inj hm (i := j₁.val) (j := j₂.val + 1)
      (by omega) (by omega) (by linear_combination heq)
    have hsum : (waleckiZigzagVertex m (j₁.val + 1) - waleckiZigzagVertex m j₁.val) +
        (waleckiZigzagVertex m (j₂.val + 1) - waleckiZigzagVertex m j₂.val) = 0 := by
      rw [(Finset.mem_filter.mp hj₁).2, (Finset.mem_filter.mp hj₂).2, add_neg_cancel]
    rw [hidx, waleckiZigzagVertex_succ_sub, waleckiZigzagVertex_succ_sub] at hsum
    by_cases he : Even j₂.val
    · have ho : ¬ Even (j₂.val + 1) := by rw [Nat.even_add_one, not_not]; exact he
      simp only [he, ho, ↓reduceIte] at hsum
      rw [← sub_eq_add_neg, show ((j₂.val + 1 + 2 : ℕ) : ZMod m) - ((j₂.val + 2 : ℕ) : ZMod m) = 1
        by push_cast; ring] at hsum
      exact val_natCast_ne_zero hm (k := 1) (by omega) (by omega) (by rw [Nat.cast_one]; exact hsum)
    · have he' : Even (j₂.val + 1) := Nat.even_add_one.mpr he
      simp only [he, he', ↓reduceIte] at hsum
      rw [show -((j₂.val + 1 + 2 : ℕ) : ZMod m) + ((j₂.val + 2 : ℕ) : ZMod m) = -1
        by push_cast; ring] at hsum
      exact val_natCast_ne_zero hm (k := 1) (by omega) (by omega)
        (by rw [Nat.cast_one]; linear_combination -hsum)
  have hT_card : T.card = if d = 1 ∨ d = -1 then 1 else 2 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj₁,
      Finset.card_image_of_injOn hinj₂]
    exact count_zigzag_diff_plus_neg hm hd
  have hsome_mem : ∀ t : ZMod m,
      (waleckiCycleGraph m (some t)).Adj (some x) (some y) ↔ t ∈ T := by
    intro t
    simp only [waleckiCycleGraph_some, Equiv.simpleGraph_apply, comap_adj,
      ← Equiv.optionCongr_symm, Equiv.optionCongr_apply, Option.map_some,
      Equiv.addRight_symm, Equiv.coe_addRight, waleckiZeroCycleGraph_adj_iff hm,
      T, S₁, S₂, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro (h | h | ⟨j, hj⟩)
      · rcases Sym2.eq_iff.mp h with ⟨⟨⟩, _⟩ | ⟨_, ⟨⟩⟩
      · rcases Sym2.eq_iff.mp h with ⟨⟨⟩, _⟩ | ⟨_, ⟨⟩⟩
      · rcases Sym2.eq_iff.mp hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hx1 := Option.some.inj h1; have hy1 := Option.some.inj h2
          exact Or.inl ⟨j, by dsimp only [d]; linear_combination -hy1 + hx1,
            by linear_combination hx1⟩
        · have hx1 := Option.some.inj h1; have hy1 := Option.some.inj h2
          exact Or.inr ⟨j, by dsimp only [d]; linear_combination -hx1 + hy1,
            by linear_combination hx1⟩
    · rintro (⟨j, hδ, rfl⟩ | ⟨j, hδ, rfl⟩)
      · refine Or.inr (Or.inr ⟨j, ?_⟩)
        rw [show x + -(x - waleckiZigzagVertex m j.val) = waleckiZigzagVertex m j.val by ring,
          show y + -(x - waleckiZigzagVertex m j.val) = waleckiZigzagVertex m (j.val + 1) by
            dsimp only [d] at hδ; linear_combination -hδ]
      · refine Or.inr (Or.inr ⟨j, ?_⟩)
        rw [show x + -(x - waleckiZigzagVertex m (j.val + 1)) =
              waleckiZigzagVertex m (j.val + 1) by ring,
          show y + -(x - waleckiZigzagVertex m (j.val + 1)) = waleckiZigzagVertex m j.val by
            dsimp only [d] at hδ; linear_combination hδ, Sym2.eq_swap]
  have hbase_iff : (waleckiBaseCycleGraph m).Adj (some x) (some y) ↔ d = 1 ∨ d = -1 := by
    rw [waleckiBaseCycleGraph_adj_iff hm]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha⟩
      rcases Sym2.eq_iff.mp ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; have hx1 := Option.some.inj h1; have hy1 := Option.some.inj h2
        dsimp only [d]; linear_combination hy1 - hx1
      · right; have hx1 := Option.some.inj h1; have hy1 := Option.some.inj h2
        dsimp only [d]; linear_combination -hx1 + hy1
    · rintro (hd1 | hdm1)
      · exact ⟨x, by congr 2; dsimp only [d] at hd1; linear_combination hd1⟩
      · exact ⟨y, by rw [Sym2.eq_swap]; congr 2; dsimp only [d] at hdm1; linear_combination -hdm1⟩
  by_cases h1 : d = 1 ∨ d = -1
  · have hset : {p : Option (ZMod m) | (waleckiCycleGraph m p).Adj (some x) (some y)} =
        insert none ((T.image some : Finset (Option (ZMod m))) : Set (Option (ZMod m))) := by
      ext p; cases p with
      | none => simp [hbase_iff, h1]
      | some t =>
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, reduceCtorEq, false_or, Finset.mem_coe,
          Finset.mem_image, Option.some.injEq, exists_eq_right, hsome_mem]
    rw [hset, Set.ncard_insert_of_notMem (by simp), Set.ncard_coe_finset,
      Finset.card_image_of_injective _ (Option.some_injective _), hT_card,
      ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
  · have hset : {p : Option (ZMod m) | (waleckiCycleGraph m p).Adj (some x) (some y)} =
        ((T.image some : Finset (Option (ZMod m))) : Set (Option (ZMod m))) := by
      ext p; cases p with
      | none => simp [hbase_iff, h1]
      | some t =>
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Option.some.injEq,
          exists_eq_right, hsome_mem]
    rw [hset, Set.ncard_coe_finset,
      Finset.card_image_of_injective _ (Option.some_injective _), hT_card,
      ite_eq_right_iff.mpr fun h ↦ absurd h h1]

/-- Every pair of distinct vertices `u ≠ v` in `Option (ZMod m)` (`3 ≤ m`) is adjacent in
`waleckiCycleGraph m p` for exactly `2` values of `p`. -/
theorem ncard_waleckiCycleGraph_adj {m : ℕ} (hm : 3 ≤ m)
    {u v : Option (ZMod m)} (huv : u ≠ v) :
    {p : Option (ZMod m) | (waleckiCycleGraph m p).Adj u v}.ncard = 2 := by
  cases u with
  | none =>
    cases v with
    | none => exact absurd rfl huv
    | some x => exact ncard_waleckiCycleGraph_none_some hm x
  | some x =>
    cases v with
    | none =>
      have hcomm : {p : Option (ZMod m) | (waleckiCycleGraph m p).Adj (some x) none} =
          {p : Option (ZMod m) | (waleckiCycleGraph m p).Adj none (some x)} :=
        Set.ext fun p ↦ (waleckiCycleGraph m p).adj_comm (some x) none
      rw [hcomm]; exact ncard_waleckiCycleGraph_none_some hm x
    | some y => exact ncard_waleckiCycleGraph_some_some hm fun h ↦ huv (congrArg some h)

/-! ### Walecki's Simple-Graph Double Cycle Decomposition for `n ≥ 4` -/

/-- **Walecki's Cycle Double Decomposition Theorem (Simple-Graph Form)**: for any finite vertex
type `V : Type u` with `4 ≤ Fintype.card V`, there exists a `V`-indexed family
`C : V → SimpleGraph V` of simple cycles of length `Fintype.card V - 1`, where `C p` spans
`V \ {p}` (leaving `p` isolated and every `q ≠ p` of degree `2`) and every pair of distinct
vertices `u ≠ v` is adjacent in `C p` for exactly `2` vertices `p : V`. -/
theorem exists_doubleComplete_cycleDecomposition {V : Type u} [Fintype V]
    (hV : 4 ≤ Fintype.card V) :
    ∃ C : V → SimpleGraph V,
      (∀ p, ∃ (u : V) (w : (C p).Walk u u),
        w.IsCycle ∧ w.length = Fintype.card V - 1 ∧
        (∀ q, q ∈ w.support ↔ q ≠ p) ∧
        ∀ x y, (C p).Adj x y ↔ s(x, y) ∈ w.edges) ∧
      (∀ p, (C p).neighborSet p = ∅) ∧
      (∀ p q, q ≠ p → ((C p).neighborSet q).encard = 2) ∧
      (∀ ⦃u v : V⦄, u ≠ v → {p : V | (C p).Adj u v}.ncard = 2) := by
  let m : ℕ := Fintype.card V - 1
  have hm : 3 ≤ m := by omega
  let _ : NeZero m := ⟨by omega⟩
  have hcard : Fintype.card (Option (ZMod m)) = Fintype.card V := by
    rw [Fintype.card_option, ZMod.card]; omega
  let e : Option (ZMod m) ≃ V := Fintype.equivOfCardEq hcard
  let C : V → SimpleGraph V := fun p ↦ Equiv.simpleGraph e (waleckiCycleGraph m (e.symm p))
  refine ⟨C, fun p ↦ ?_, fun p ↦ ?_, fun p q hqp ↦ ?_, fun u v huv ↦ ?_⟩
  · obtain ⟨u₀, w₀, hcyc₀, hlen₀, hsupp₀, hedges₀⟩ := isCycle_waleckiCycleGraph hm (e.symm p)
    let φ : waleckiCycleGraph m (e.symm p) ≃g C p :=
      (Iso.comap e.symm (waleckiCycleGraph m (e.symm p))).symm
    have hφ_apply : ∀ z, φ z = e z := fun _ ↦ rfl
    let w := w₀.map φ.toHom
    refine ⟨φ u₀, w, hcyc₀.map φ.injective, by simpa [w] using hlen₀, fun q ↦ ?_, fun x y ↦ ?_⟩
    · rw [Walk.support_map, List.mem_map]
      refine ⟨?_, fun hqp ↦ ⟨φ.symm q, (hsupp₀ (φ.symm q)).mpr ?_, φ.apply_symm_apply q⟩⟩
      · rintro ⟨z, hz, rfl⟩ hpz
        exact (hsupp₀ z).mp hz (by simpa [hφ_apply] using congrArg e.symm hpz)
      · exact fun h0 ↦ hqp (e.symm.injective h0)
    · refine ⟨fun hadj ↦ ?_, fun he ↦ w.adj_of_mem_edges he⟩
      rw [Walk.edges_map, List.mem_map]
      exact ⟨s(φ.symm x, φ.symm y), (hedges₀ _ _).mp (φ.symm.map_adj_iff.mpr hadj), by simp⟩
  · ext q
    simp only [C, mem_neighborSet, Equiv.simpleGraph_apply, comap_adj,
      Set.mem_empty_iff_false, iff_false]
    intro hadj
    have hmem : e.symm q ∈ (waleckiCycleGraph m (e.symm p)).neighborSet (e.symm p) := hadj
    rwa [neighborSet_waleckiCycleGraph_self hm (e.symm p)] at hmem
  · have hbij : (waleckiCycleGraph m (e.symm p)).neighborSet (e.symm q) ≃ (C p).neighborSet q :=
      { toFun := fun ⟨z, hz⟩ ↦ ⟨e z, by
          simpa only [C, mem_neighborSet, Equiv.simpleGraph_apply, comap_adj,
            e.symm_apply_apply] using hz⟩
        invFun := fun ⟨z, hz⟩ ↦ ⟨e.symm z, hz⟩
        left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (e.symm_apply_apply z)
        right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (e.apply_symm_apply z) }
    rw [← Set.encard_congr hbij]
    exact encard_neighborSet_waleckiCycleGraph hm (e.symm.injective.ne hqp)
  · have hbij : {p' : Option (ZMod m) | (waleckiCycleGraph m p').Adj (e.symm u) (e.symm v)} ≃
        {p : V | (C p).Adj u v} :=
      { toFun := fun ⟨p', hp'⟩ ↦ ⟨e p', by
          simpa only [C, Set.mem_ofPred_eq, Equiv.simpleGraph_apply, comap_adj,
            e.symm_apply_apply] using hp'⟩
        invFun := fun ⟨p, hp⟩ ↦ ⟨e.symm p, hp⟩
        left_inv := fun ⟨p', _⟩ ↦ Subtype.ext (e.symm_apply_apply p')
        right_inv := fun ⟨p, _⟩ ↦ Subtype.ext (e.apply_symm_apply p) }
    rw [← Set.ncard_congr' hbij]
    exact ncard_waleckiCycleGraph_adj hm (e.symm.injective.ne huv)

end ModelProperties

end SimpleGraph

/-! ### Multigraph Formulation on `Graph.twoCompleteGraph` and Small-`n` Boundaries -/

namespace Graph

section TwoCompleteGraph

/-- The doubled complete multigraph $2K_V$ on vertex type `V`, with vertex set `Set.univ`
and two parallel edges `(s(x, y), 0)` and `(s(x, y), 1)` for each unordered pair of distinct
vertices `x ≠ y`. -/
def twoCompleteGraph (V : Type u) : Graph V (Sym2 V × Fin 2) where
  vertexSet := Set.univ
  edgeSet := {e : Sym2 V × Fin 2 | ¬ e.1.IsDiag}
  IsLink e x y := e.1 = s(x, y) ∧ x ≠ y
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1.trans Sym2.eq_swap, h.2.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases Sym2.eq_iff.mp (h1.1.symm.trans h2.1) with ⟨rfl, _⟩ | ⟨rfl, _⟩
    exacts [Or.inl rfl, Or.inr rfl]
  edge_mem_iff_exists_isLink e := by
    rcases e with ⟨s, _⟩
    induction s using Sym2.ind with
    | mk x y =>
      simp only [Set.mem_ofPred_eq, Sym2.mk_isDiag_iff]
      refine ⟨fun hne ↦ ⟨x, y, rfl, hne⟩, fun ⟨u, v, heq, huv⟩ ↦ ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [huv, huv.symm]
  left_mem_of_isLink _ _ _ _ := trivial

/-- Unfolding characterization of `Graph.twoCompleteGraph`. -/
theorem twoCompleteGraph_def (V : Type u) :
    (twoCompleteGraph V).IsLink = fun e x y ↦ e.1 = s(x, y) ∧ x ≠ y := (rfl)

/-- The vertex set of `Graph.twoCompleteGraph V` is `Set.univ`. -/
@[simp, grind =]
theorem twoCompleteGraph_vertexSet (V : Type u) : V(twoCompleteGraph V) = Set.univ := (rfl)

/-- The edge set of `Graph.twoCompleteGraph V` consists of all non-diagonal pairs in
`Sym2 V × Fin 2`. -/
@[simp, grind =]
theorem twoCompleteGraph_edgeSet (V : Type u) :
    E(twoCompleteGraph V) = {e : Sym2 V × Fin 2 | ¬ e.1.IsDiag} := (rfl)

/-- Link relation of `Graph.twoCompleteGraph V`. -/
@[simp, grind =]
theorem twoCompleteGraph_isLink {V : Type u} (e : Sym2 V × Fin 2) (x y : V) :
    (twoCompleteGraph V).IsLink e x y ↔ e.1 = s(x, y) ∧ x ≠ y := Iff.rfl

/-- Adjacency in `Graph.twoCompleteGraph V` is inequality of vertices. -/
@[simp, grind =]
theorem twoCompleteGraph_adj {V : Type u} (x y : V) :
    (twoCompleteGraph V).Adj x y ↔ x ≠ y :=
  ⟨fun ⟨_, he⟩ ↦ he.2, fun hxy ↦ ⟨(s(x, y), 0), rfl, hxy⟩⟩

/-- `Graph.twoCompleteGraph V` is loopless. -/
instance twoCompleteGraph_loopless (V : Type u) : (twoCompleteGraph V).Loopless where
  not_isLoopAt _ _ h := h.2 rfl

/-- On a finite vertex type `V`, every vertex of `Graph.twoCompleteGraph V` has degree
`2 * (Fintype.card V - 1)`. -/
theorem twoCompleteGraph_degree {V : Type u} [Fintype V] (x : V) :
    (twoCompleteGraph V).degree x = 2 * (Fintype.card V - 1) := by
  classical
  let S : Finset (Sym2 V × Fin 2) :=
    (Finset.univ.filter (fun y : V ↦ y ≠ x) ×ˢ (Finset.univ : Finset (Fin 2))).image
      (fun p : V × Fin 2 ↦ (s(x, p.1), p.2))
  have hinc : (twoCompleteGraph V).incidenceSet x = (S : Set (Sym2 V × Fin 2)) := by
    ext ⟨s, i⟩
    simp only [S, mem_incidenceSet, Finset.coe_image, Finset.coe_product, Finset.coe_filter,
      Finset.mem_univ, true_and, Finset.coe_univ, Set.mem_image, Set.mem_prod,
      Set.mem_ofPred_eq, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hxy⟩
      rw [twoCompleteGraph_isLink] at hxy
      exact ⟨(y, i), ⟨hxy.2.symm, trivial⟩, hxy.1.symm, rfl⟩
    · rintro ⟨⟨y, j⟩, ⟨hyx, _⟩, hsy, rfl⟩
      exact ⟨y, (twoCompleteGraph_isLink _ _ _).mpr ⟨hsy.symm, hyx.symm⟩⟩
  have hinj : Set.InjOn (fun p : V × Fin 2 ↦ (s(x, p.1), p.2))
      ↑(Finset.univ.filter (fun y : V ↦ y ≠ x) ×ˢ (Finset.univ : Finset (Fin 2))) := by
    rintro ⟨y₁, i₁⟩ _ ⟨y₂, i₂⟩ _ heq
    rw [Prod.mk.injEq] at heq
    rcases Sym2.eq_iff.mp heq.1 with ⟨_, hy⟩ | ⟨h1, hy2⟩
    exacts [Prod.ext hy heq.2, Prod.ext (hy2.trans h1) heq.2]
  rw [(twoCompleteGraph V).degree_eq_incidenceCount x, incidenceCount_def, hinc,
    Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, Finset.card_product,
    Finset.card_univ, Fintype.card_fin, Finset.filter_ne',
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, mul_comm]

/-- On a finite vertex type `V`, the edge count of `Graph.twoCompleteGraph V` is
`Fintype.card V * (Fintype.card V - 1)`. -/
theorem twoCompleteGraph_ncard_edgeSet {V : Type u} [Fintype V] :
    E(twoCompleteGraph V).ncard = Fintype.card V * (Fintype.card V - 1) := by
  classical
  let _ : Fintype V(twoCompleteGraph V) := Fintype.ofFinite _
  have hsum := (twoCompleteGraph V).sum_degree_eq_two_mul_ncard_edgeSet
  have hcardV : Fintype.card V(twoCompleteGraph V) = Fintype.card V :=
    Fintype.card_congr ((Equiv.Set.univ V).trans (Equiv.refl V))
  have hdeg : ∑ x : V(twoCompleteGraph V), (twoCompleteGraph V).degree x =
      Fintype.card V * (2 * (Fintype.card V - 1)) := by
    rw [Finset.sum_congr rfl (fun x _ ↦ twoCompleteGraph_degree x.val), Finset.sum_const,
      Finset.card_univ, hcardV, smul_eq_mul]
  rw [hdeg, mul_left_comm] at hsum; omega

private noncomputable def liftSimpleWalk {V : Type u} {G : SimpleGraph V}
    {H : Graph V (Sym2 V × Fin 2)} (hH : H ≤s twoCompleteGraph V)
    (hlift : ∀ ⦃x y : V⦄, G.Adj x y → ∃ i : Fin 2, (s(x, y), i) ∈ E(H)) :
    {x y : V} → G.Walk x y → H.Walk x y
  | _, _, .nil => .nil
  | _, _, .cons hadj p =>
    .cons (s(_, _), (hlift hadj).choose)
      ((hH.le.isLink_iff (hlift hadj).choose_spec).mpr ⟨rfl, hadj.ne⟩)
      (liftSimpleWalk hH hlift p)

private theorem length_liftSimpleWalk {V : Type u} {G : SimpleGraph V}
    {H : Graph V (Sym2 V × Fin 2)} (hH : H ≤s twoCompleteGraph V)
    (hlift : ∀ ⦃x y : V⦄, G.Adj x y → ∃ i : Fin 2, (s(x, y), i) ∈ E(H))
    {x y : V} (p : G.Walk x y) : (liftSimpleWalk hH hlift p).length = p.length := by
  induction p with
  | nil => simp [liftSimpleWalk]
  | cons _ _ ih => rw [liftSimpleWalk, Walk.length_cons, SimpleGraph.Walk.length_cons, ih]

private theorem support_liftSimpleWalk {V : Type u} {G : SimpleGraph V}
    {H : Graph V (Sym2 V × Fin 2)} (hH : H ≤s twoCompleteGraph V)
    (hlift : ∀ ⦃x y : V⦄, G.Adj x y → ∃ i : Fin 2, (s(x, y), i) ∈ E(H))
    {x y : V} (p : G.Walk x y) : (liftSimpleWalk hH hlift p).support = p.support := by
  induction p with
  | nil => simp [liftSimpleWalk]
  | cons _ _ ih => rw [liftSimpleWalk, Walk.support_cons, SimpleGraph.Walk.support_cons, ih]

private theorem map_fst_edges_liftSimpleWalk {V : Type u} {G : SimpleGraph V}
    {H : Graph V (Sym2 V × Fin 2)} (hH : H ≤s twoCompleteGraph V)
    (hlift : ∀ ⦃x y : V⦄, G.Adj x y → ∃ i : Fin 2, (s(x, y), i) ∈ E(H))
    {x y : V} (p : G.Walk x y) : (liftSimpleWalk hH hlift p).edges.map Prod.fst = p.edges := by
  induction p with
  | nil => simp [liftSimpleWalk]
  | cons _ _ ih =>
    rw [liftSimpleWalk, Walk.edges_cons, List.map_cons, SimpleGraph.Walk.edges_cons, ih]

/-- **Walecki's Cycle Double Decomposition Theorem (Multigraph Form on $2K_V$, $n \ge 4$)**: for
any finite vertex type `V : Type u` with `4 ≤ Fintype.card V`, the edge set of
`Graph.twoCompleteGraph V` partitions into `|V|` spanning subgraphs `H p ≤s twoCompleteGraph V`
indexed by `p : V`, where each `H p` consists of a single cycle of length `Fintype.card V - 1`
spanning `V \ {p}`. -/
theorem exists_doubleComplete_cycleDecomposition {V : Type u} [Fintype V]
    (hV : 4 ≤ Fintype.card V) :
    ∃ H : V → Graph V (Sym2 V × Fin 2),
      (∀ p, H p ≤s twoCompleteGraph V) ∧
      Pairwise (Disjoint on fun p ↦ E(H p)) ∧
      (⋃ p, E(H p)) = E(twoCompleteGraph V) ∧
      ∀ p, ∃ (u : V) (w : (H p).Walk u u),
        w.IsCycle ∧ w.length = Fintype.card V - 1 ∧
        (∀ q, q ∈ w.support ↔ q ≠ p) ∧
        {e | e ∈ w.edges} = E(H p) := by
  classical
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨C, hC_cyc, _, _, hC_cov⟩ := SimpleGraph.exists_doubleComplete_cycleDecomposition hV
  have hex_equiv : ∀ s : Sym2 V, ¬ s.IsDiag →
      ∃ _ : Fin 2 ≃ {p : V | s ∈ (C p).edgeSet}, True := by
    intro s hs
    induction s using Sym2.ind with
    | mk u v =>
      rw [Sym2.mk_isDiag_iff] at hs
      have hfc : Fintype.card {p : V | s(u, v) ∈ (C p).edgeSet} = 2 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        simpa only [SimpleGraph.mem_edgeSet] using hC_cov hs
      exact ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin, hfc]), trivial⟩
  let owner : Sym2 V × Fin 2 → V := fun e ↦
    if hs : ¬ e.1.IsDiag then ((hex_equiv e.1 hs).choose e.2).val else Classical.arbitrary V
  have howner_mem : ∀ {s : Sym2 V} (hs : ¬ s.IsDiag) (i : Fin 2),
      s ∈ (C (owner (s, i))).edgeSet := by
    intro s hs i
    dsimp only [owner]
    rw [dite_eq_left_of_eq_true (eq_true hs)]
    exact ((hex_equiv s hs).choose i).property
  have howner_unique : ∀ {s : Sym2 V} (hs : ¬ s.IsDiag) {p : V},
      s ∈ (C p).edgeSet → ∃! i : Fin 2, owner (s, i) = p := by
    intro s hs p hp
    let eqv := (hex_equiv s hs).choose
    refine ⟨eqv.symm ⟨p, hp⟩, ?_, fun i hi ↦ ?_⟩
    · dsimp only [owner]
      rw [dite_eq_left_of_eq_true (eq_true hs)]
      exact congrArg Subtype.val (eqv.apply_symm_apply ⟨p, hp⟩)
    · dsimp only [owner] at hi
      rw [dite_eq_left_of_eq_true (eq_true hs)] at hi
      exact (eqv.symm_apply_eq.mpr (Subtype.ext hi.symm)).symm
  let H : V → Graph V (Sym2 V × Fin 2) := fun p ↦
    (twoCompleteGraph V).deleteEdges
      (E(twoCompleteGraph V) \ {e ∈ E(twoCompleteGraph V) | owner e = p})
  have hH_span : ∀ p, H p ≤s twoCompleteGraph V := fun p ↦
    (twoCompleteGraph V).deleteEdges_isSpanningSubgraph _
  have hH_edges : ∀ p, E(H p) = {e ∈ E(twoCompleteGraph V) | owner e = p} := by
    intro p; rw [edgeSet_deleteEdges]; ext e; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]; tauto
  refine ⟨H, hH_span, fun p₁ p₂ hne ↦ ?_, ?_, fun p ↦ ?_⟩
  · rw [Function.onFun, Set.disjoint_left]
    intro e he₁ he₂; rw [hH_edges] at he₁ he₂; exact hne (he₁.2.symm.trans he₂.2)
  · ext e; simp only [Set.mem_iUnion, hH_edges, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, he, _⟩ ↦ he, fun he ↦ ⟨owner e, he, rfl⟩⟩
  · obtain ⟨u, w, hcyc, hlen, hsupp, hedges⟩ := hC_cyc p
    have hlift : ∀ ⦃x y : V⦄, (C p).Adj x y → ∃ i : Fin 2, (s(x, y), i) ∈ E(H p) := by
      intro x y hadj
      have hs : ¬ s(x, y).IsDiag := by rw [Sym2.mk_isDiag_iff]; exact hadj.ne
      obtain ⟨i, hi, _⟩ := howner_unique hs ((C p).mem_edgeSet.mpr hadj)
      rw [hH_edges]; exact ⟨i, hs, hi⟩
    let w' := liftSimpleWalk (hH_span p) hlift w
    have hcyc' : w'.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨fun hnil ↦ ?_, ?_, by rw [support_liftSimpleWalk]; exact hcyc.support_nodup⟩
      · have h0 : w'.length = 0 := by rw [hnil, Walk.length_nil]
        rw [length_liftSimpleWalk, hlen] at h0; omega
      · exact ((map_fst_edges_liftSimpleWalk (hH_span p) hlift w).symm ▸
          hcyc.edges_nodup).of_map Prod.fst
    refine ⟨u, w', hcyc', (length_liftSimpleWalk (hH_span p) hlift w).trans hlen,
      fun q ↦ by rw [support_liftSimpleWalk]; exact hsupp q, Set.ext fun e ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, hH_edges]
    refine ⟨fun he ↦ by have heH := w'.edges_subset_edgeSet he; rwa [hH_edges] at heH,
      fun ⟨hs, hown⟩ ↦ ?_⟩
    rcases e with ⟨s, i⟩
    induction s using Sym2.ind with
    | mk x y =>
      rw [twoCompleteGraph_edgeSet, Set.mem_ofPred_eq] at hs
      have hadj : (C p).Adj x y := by
        have hm := howner_mem hs i; rw [hown] at hm; exact (C p).mem_edgeSet.mp hm
      have hs_mem : s(x, y) ∈ w.edges := (hedges x y).mp hadj
      rw [← map_fst_edges_liftSimpleWalk (hH_span p) hlift w, List.mem_map] at hs_mem
      obtain ⟨⟨s', j⟩, hmem', heq_s⟩ := hs_mem
      dsimp only at heq_s; subst heq_s
      have hj_own : owner (s(x, y), j) = p :=
        ((hH_edges p).subset (w'.edges_subset_edgeSet hmem')).2
      obtain ⟨_, _, huniq⟩ := howner_unique hs ((C p).mem_edgeSet.mpr hadj)
      have hij : i = j := (huniq i hown).trans (huniq j hj_own).symm
      subst hij; exact hmem'

/-! ### Small-`n` Boundary Witnesses and Unified `n ≥ 3` Multigraph Theorem -/

/-- **Positive `n = 3` Multigraph Boundary Witness**: `Graph.twoCompleteGraph (Fin 3)`
decomposes into three edge-disjoint 2-cycles (each of length `3 - 1 = 2`), one avoiding each
vertex of `Fin 3`. -/
theorem exists_doubleComplete_cycleDecomposition_fin_three :
    ∃ H : Fin 3 → Graph (Fin 3) (Sym2 (Fin 3) × Fin 2),
      (∀ p, H p ≤s twoCompleteGraph (Fin 3)) ∧
      Pairwise (Disjoint on fun p ↦ E(H p)) ∧
      (⋃ p, E(H p)) = E(twoCompleteGraph (Fin 3)) ∧
      ∀ p, ∃ (u : Fin 3) (w : (H p).Walk u u),
        w.IsCycle ∧ w.length = Fintype.card (Fin 3) - 1 ∧
        (∀ q, q ∈ w.support ↔ q ≠ p) ∧
        {e | e ∈ w.edges} = E(H p) := by
  let pairOf : Fin 3 → Sym2 (Fin 3) | 0 => s(1, 2) | 1 => s(0, 2) | 2 => s(0, 1)
  let baseOf : Fin 3 → Fin 3 | 0 => 1 | 1 => 0 | 2 => 0
  let otherOf : Fin 3 → Fin 3 | 0 => 2 | 1 => 2 | 2 => 1
  let H : Fin 3 → Graph (Fin 3) (Sym2 (Fin 3) × Fin 2) := fun p ↦
    (twoCompleteGraph (Fin 3)).deleteEdges
      (E(twoCompleteGraph (Fin 3)) \ {(pairOf p, 0), (pairOf p, 1)})
  have hH_span : ∀ p, H p ≤s twoCompleteGraph (Fin 3) := fun p ↦
    (twoCompleteGraph (Fin 3)).deleteEdges_isSpanningSubgraph _
  have hH_edges : ∀ p, E(H p) = {(pairOf p, 0), (pairOf p, 1)} := by
    intro p; rw [edgeSet_deleteEdges]; ext ⟨s, i⟩
    induction s using Sym2.ind with
    | mk x y =>
      simp only [Set.mem_sdiff, twoCompleteGraph_edgeSet, Set.mem_ofPred_eq, Sym2.mk_isDiag_iff,
        Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      fin_cases p <;> fin_cases x <;> fin_cases y <;> fin_cases i <;> decide
  refine ⟨H, hH_span, fun p₁ p₂ hne ↦ ?_, ?_, fun p ↦ ?_⟩
  · rw [Function.onFun, Set.disjoint_left]
    intro ⟨s, i⟩ he₁ he₂; rw [hH_edges] at he₁ he₂
    induction s using Sym2.ind with
    | mk x y =>
      fin_cases p₁ <;> fin_cases p₂ <;> fin_cases x <;> fin_cases y <;> fin_cases i <;>
        simp_all [pairOf]
  · ext ⟨s, i⟩
    induction s using Sym2.ind with
    | mk x y =>
      simp only [Set.mem_iUnion, hH_edges, twoCompleteGraph_edgeSet, Set.mem_ofPred_eq,
        Sym2.mk_isDiag_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      fin_cases x <;> fin_cases y <;> fin_cases i <;> decide
  · have hlink₀ : (H p).IsLink (pairOf p, 0) (baseOf p) (otherOf p) := by
      rw [(hH_span p).le.isLink_iff (by rw [hH_edges]; exact Set.mem_insert _ _),
        twoCompleteGraph_isLink]
      fin_cases p <;> decide
    have hlink₁ : (H p).IsLink (pairOf p, 1) (otherOf p) (baseOf p) := by
      rw [(hH_span p).le.isLink_iff (by rw [hH_edges]; exact Set.mem_insert_of_mem _ rfl),
        twoCompleteGraph_isLink]
      fin_cases p <;> decide
    let w : (H p).Walk (baseOf p) (baseOf p) :=
      .cons (pairOf p, 0) hlink₀ (.cons (pairOf p, 1) hlink₁ .nil)
    refine ⟨baseOf p, w, ?_, by simp [w], fun q ↦ ?_, Set.ext fun e ↦ ?_⟩
    · rw [Walk.isCycle_def]
      refine ⟨by simp [w], by simp [w], ?_⟩
      simp only [w, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_singleton]
      fin_cases p <;> decide
    · simp only [w, Walk.support_cons, Walk.support_nil, List.mem_cons]
      fin_cases p <;> fin_cases q <;> decide
    · simp only [w, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
        Set.mem_ofPred_eq, hH_edges, Set.mem_insert_iff, Set.mem_singleton_iff]

private def sym2ProdFinTwoEquiv {U : Type u} {V : Type v} (e : U ≃ V) :
    Sym2 U × Fin 2 ≃ Sym2 V × Fin 2 :=
  ({ toFun := Sym2.map e, invFun := Sym2.map e.symm
     left_inv := fun s ↦ by induction s using Sym2.ind; simp
     right_inv := fun s ↦ by induction s using Sym2.ind; simp } : Sym2 U ≃ Sym2 V).prodCongr
    (Equiv.refl (Fin 2))

private theorem mem_twoCompleteGraph_edgeSet_sym2ProdFinTwoEquiv {U : Type u} {V : Type v}
    (e : U ≃ V) (ed : Sym2 U × Fin 2) :
    sym2ProdFinTwoEquiv e ed ∈ E(twoCompleteGraph V) ↔ ed ∈ E(twoCompleteGraph U) := by
  rcases ed with ⟨s, i⟩
  induction s using Sym2.ind with | mk x y =>
    simp [sym2ProdFinTwoEquiv, Sym2.mk_isDiag_iff, e.injective.eq_iff]

private def twoCompleteGraphIso {U : Type u} {V : Type v} (e : U ≃ V) :
    (twoCompleteGraph U).Iso (twoCompleteGraph V) where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨e x.val, trivial⟩, invFun := fun y ↦ ⟨e.symm y.val, trivial⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val) }
  edgeEquiv :=
    { toFun := fun ed ↦ ⟨sym2ProdFinTwoEquiv e ed.val,
        (mem_twoCompleteGraph_edgeSet_sym2ProdFinTwoEquiv e ed.val).mpr ed.property⟩
      invFun := fun ed ↦ ⟨(sym2ProdFinTwoEquiv e).symm ed.val, by
        have h := (mem_twoCompleteGraph_edgeSet_sym2ProdFinTwoEquiv e
          ((sym2ProdFinTwoEquiv e).symm ed.val)).mp
        rw [(sym2ProdFinTwoEquiv e).apply_symm_apply] at h; exact h ed.property⟩
      left_inv := fun ed ↦ Subtype.ext ((sym2ProdFinTwoEquiv e).symm_apply_apply ed.val)
      right_inv := fun ed ↦ Subtype.ext ((sym2ProdFinTwoEquiv e).apply_symm_apply ed.val) }
  map_isLink_iff ed x y := by
    rcases ed with ⟨⟨s, i⟩, _⟩
    induction s using Sym2.ind with | mk a b =>
      simp [sym2ProdFinTwoEquiv, twoCompleteGraph_isLink, e.injective.eq_iff]

private theorem edgeSet_deleteEdges_sdiff_of_subset {α β : Type*} {G : Graph α β} {M : Set β}
    (hM : M ⊆ E(G)) : E(G.deleteEdges (E(G) \ M)) = M := by
  rw [edgeSet_deleteEdges]; ext ed
  exact ⟨fun ⟨hedG, hnot⟩ ↦ by by_contra hm; exact hnot ⟨hedG, hm⟩,
    fun hm ↦ ⟨hM hm, fun ⟨_, hnm⟩ ↦ hnm hm⟩⟩

private def twoCompleteGraphSpanningIso {U : Type u} {V : Type v} (e : U ≃ V)
    {H₀ : Graph U (Sym2 U × Fin 2)} (hH₀ : H₀ ≤s twoCompleteGraph U) :
    H₀.Iso ((twoCompleteGraph V).deleteEdges
      (E(twoCompleteGraph V) \ ((twoCompleteGraphIso e).mapEdgeSet E(H₀)))) where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨e x.val, by rw [vertexSet_deleteEdges]; trivial⟩
      invFun := fun y ↦ ⟨e.symm y.val, by rw [hH₀.vertexSet_eq]; trivial⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val) }
  edgeEquiv :=
    have hsub := (twoCompleteGraphIso e).mapEdgeSet_subset_edgeSet E(H₀)
    have hE' := edgeSet_deleteEdges_sdiff_of_subset hsub
    { toFun := fun ed ↦
        let ed' := (twoCompleteGraphIso e).edgeEquiv
          ⟨ed.val, Set.mem_of_mem_of_subset ed.property hH₀.le.edgeSet_mono⟩
        ⟨ed'.val, Set.mem_of_mem_of_subset
          (((twoCompleteGraphIso e).mem_mapEdgeSet_iff E(H₀) ed').mpr
            (by rw [Equiv.symm_apply_apply]; exact ed.property))
          hE'.symm.subset⟩
      invFun := fun ed ↦
        have hm : ed.val ∈ (twoCompleteGraphIso e).mapEdgeSet E(H₀) :=
          Set.mem_of_mem_of_subset ed.property hE'.subset
        let edV : E(twoCompleteGraph V) := ⟨ed.val, Set.mem_of_mem_of_subset hm hsub⟩
        ⟨((twoCompleteGraphIso e).edgeEquiv.symm edV).val,
          ((twoCompleteGraphIso e).mem_mapEdgeSet_iff E(H₀) edV).mp hm⟩
      left_inv := fun ed ↦ Subtype.ext ((sym2ProdFinTwoEquiv e).symm_apply_apply ed.val)
      right_inv := fun ed ↦ Subtype.ext ((sym2ProdFinTwoEquiv e).apply_symm_apply ed.val) }
  map_isLink_iff ed x y := by
    have hsub := (twoCompleteGraphIso e).mapEdgeSet_subset_edgeSet E(H₀)
    have hspan' := (twoCompleteGraph V).deleteEdges_isSpanningSubgraph
      (E(twoCompleteGraph V) \ ((twoCompleteGraphIso e).mapEdgeSet E(H₀)))
    let edU : E(twoCompleteGraph U) :=
        ⟨ed.val, Set.mem_of_mem_of_subset ed.property hH₀.le.edgeSet_mono⟩
    let edV := (twoCompleteGraphIso e).edgeEquiv edU
    have hed' : edV.val ∈ E((twoCompleteGraph V).deleteEdges
        (E(twoCompleteGraph V) \ ((twoCompleteGraphIso e).mapEdgeSet E(H₀)))) :=
      Set.mem_of_mem_of_subset
        (((twoCompleteGraphIso e).mem_mapEdgeSet_iff E(H₀) edV).mpr
          (by rw [Equiv.symm_apply_apply]; exact ed.property))
        (edgeSet_deleteEdges_sdiff_of_subset hsub).symm.subset
    exact (hspan'.le.isLink_iff hed').trans
      (((twoCompleteGraphIso e).map_isLink_iff edU ⟨x.val, trivial⟩ ⟨y.val, trivial⟩).trans
        (hH₀.le.isLink_iff ed.property).symm)

/-- **Walecki's Cycle Decomposition Theorem on $2K_V$ for All $n \ge 3$**: for every finite
vertex type `V : Type u` with `3 ≤ Fintype.card V`, the edge set of `Graph.twoCompleteGraph V`
partitions into `|V|` spanning subgraphs `H p ≤s twoCompleteGraph V` indexed by `p : V`, where
each `H p` consists of a single cycle of length `Fintype.card V - 1` spanning `V \ {p}`. -/
theorem exists_doubleComplete_cycleDecomposition_of_three_le {V : Type u} [Fintype V]
    (hV : 3 ≤ Fintype.card V) :
    ∃ H : V → Graph V (Sym2 V × Fin 2),
      (∀ p, H p ≤s twoCompleteGraph V) ∧
      Pairwise (Disjoint on fun p ↦ E(H p)) ∧
      (⋃ p, E(H p)) = E(twoCompleteGraph V) ∧
      ∀ p, ∃ (u : V) (w : (H p).Walk u u),
        w.IsCycle ∧ w.length = Fintype.card V - 1 ∧
        (∀ q, q ∈ w.support ↔ q ≠ p) ∧
        {e | e ∈ w.edges} = E(H p) := by
  rcases Nat.eq_or_lt_of_le hV with hcard3 | hV4
  · obtain ⟨H₀, hH₀_span, hH₀_disj, hH₀_union, hH₀_cyc⟩ :=
      exists_doubleComplete_cycleDecomposition_fin_three
    have hcard : Fintype.card (Fin 3) = Fintype.card V := by rw [Fintype.card_fin, hcard3]
    let e : Fin 3 ≃ V := Fintype.equivOfCardEq hcard
    let Φ := twoCompleteGraphIso e
    let H : V → Graph V (Sym2 V × Fin 2) := fun p ↦
      (twoCompleteGraph V).deleteEdges (E(twoCompleteGraph V) \ Φ.mapEdgeSet E(H₀ (e.symm p)))
    have hH_span : ∀ p, H p ≤s twoCompleteGraph V := fun p ↦
      (twoCompleteGraph V).deleteEdges_isSpanningSubgraph _
    have hH_edges : ∀ p, E(H p) = Φ.mapEdgeSet E(H₀ (e.symm p)) := fun p ↦
      edgeSet_deleteEdges_sdiff_of_subset (Φ.mapEdgeSet_subset_edgeSet E(H₀ (e.symm p)))
    refine ⟨H, hH_span, fun p₁ p₂ hne ↦ ?_, ?_, fun p ↦ ?_⟩
    · rw [Function.onFun, Set.disjoint_left]
      intro ed hed₁ hed₂; rw [hH_edges] at hed₁ hed₂
      have hedV : ed ∈ E(twoCompleteGraph V) := Φ.mapEdgeSet_subset_edgeSet _ hed₁
      exact Set.disjoint_left.mp (hH₀_disj (e.symm.injective.ne hne))
        ((Φ.mem_mapEdgeSet_iff _ ⟨ed, hedV⟩).mp hed₁)
        ((Φ.mem_mapEdgeSet_iff _ ⟨ed, hedV⟩).mp hed₂)
    · ext ed; simp only [Set.mem_iUnion, hH_edges]
      refine ⟨fun ⟨p, hp⟩ ↦ Φ.mapEdgeSet_subset_edgeSet _ hp, fun hed ↦ ?_⟩
      let ed₀ := Φ.edgeEquiv.symm ⟨ed, hed⟩
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (hH₀_union.symm.subset ed₀.property)
      exact ⟨e q, by rw [e.symm_apply_apply]; exact (Φ.mem_mapEdgeSet_iff _ ⟨ed, hed⟩).mpr hq⟩
    · obtain ⟨u₀, w₀, hcyc₀, hlen₀, hsupp₀, hedges₀⟩ := hH₀_cyc (e.symm p)
      let Ψ := twoCompleteGraphSpanningIso e (hH₀_span (e.symm p))
      let u₀' : V(H₀ (e.symm p)) := ⟨u₀, by rw [(hH₀_span (e.symm p)).vertexSet_eq]; trivial⟩
      refine ⟨(Ψ.vertexEquiv u₀' : V), Ψ.mapWalk (x := u₀') (y := u₀') w₀,
        (Ψ.isCycle_mapWalk (x := u₀') w₀).mpr hcyc₀,
        (Ψ.length_mapWalk (x := u₀') (y := u₀') w₀).trans (hlen₀.trans (by rw [hcard])),
        fun q ↦ ?_, Set.ext fun ed ↦ ?_⟩
      · let q₀ : V(H₀ (e.symm p)) :=
          ⟨e.symm q, by rw [(hH₀_span (e.symm p)).vertexSet_eq]; trivial⟩
        have hΨq : (Ψ.vertexEquiv q₀ : V) = q := e.apply_symm_apply q
        rw [← hΨq, Ψ.vertexEquiv_mem_support_mapWalk_iff (x := u₀') (y := u₀') w₀ q₀,
          hsupp₀ (e.symm q), ne_eq, e.symm.injective.eq_iff, hΨq]
      · simp only [Set.mem_ofPred_eq]
        refine ⟨fun hed ↦ (Ψ.mapWalk (x := u₀') (y := u₀') w₀).edges_subset_edgeSet hed,
          fun hed ↦ ?_⟩
        let ed₀ : E(H₀ (e.symm p)) := Ψ.edgeEquiv.symm ⟨ed, hed⟩
        have hmem := (Ψ.edgeEquiv_mem_edges_mapWalk_iff (x := u₀') (y := u₀') w₀ ed₀).mpr
          (hedges₀.symm.subset ed₀.property)
        rwa [Ψ.edgeEquiv.apply_symm_apply] at hmem
  · exact exists_doubleComplete_cycleDecomposition hV4

/-- **Negative `n = 2` Multigraph Boundary Witness**: `Graph.twoCompleteGraph (Fin 2)` admits no
decomposition into spanning subgraphs consisting of cycles of length
`Fintype.card (Fin 2) - 1 = 1` avoiding each vertex, because `twoCompleteGraph (Fin 2)` is
loopless whereas any multigraph cycle walk of length `1` is a loop. -/
theorem not_exists_doubleComplete_cycleDecomposition_fin_two :
    ¬ ∃ H : Fin 2 → Graph (Fin 2) (Sym2 (Fin 2) × Fin 2),
      (∀ p, H p ≤s twoCompleteGraph (Fin 2)) ∧ Pairwise (Disjoint on fun p ↦ E(H p)) ∧
      (⋃ p, E(H p)) = E(twoCompleteGraph (Fin 2)) ∧
      ∀ p, ∃ (u : Fin 2) (w : (H p).Walk u u),
        w.IsCycle ∧ w.length = Fintype.card (Fin 2) - 1 ∧
        (∀ q, q ∈ w.support ↔ q ≠ p) ∧ {e | e ∈ w.edges} = E(H p) := by
  rintro ⟨H, hH_span, _, _, hcyc⟩
  obtain ⟨u, w, _, hlen, _, _⟩ := hcyc 0
  have hloop : ∀ {x y : Fin 2} (p : (H 0).Walk x y), p.length = 1 → x = y → False := by
    rintro x y (_ | ⟨e, hlink, w₁⟩) hp hxy
    · simp at hp
    · rw [Walk.length_cons] at hp
      have hy := w₁.eq_of_length_eq_zero (by omega)
      subst hxy; subst hy
      exact (twoCompleteGraph_loopless (Fin 2)).not_isLoopAt e _ (hlink.mono (hH_span 0).le)
  exact hloop w (by simpa only [Fintype.card_fin] using hlen) rfl

end TwoCompleteGraph

end Graph

namespace SimpleGraph

/-- **Negative `n = 2` Boundary Witness**: on `Fin 2`, `K_2` admits no decomposition into two
simple cycles of length `Fintype.card (Fin 2) - 1 = 1` avoiding each vertex, since every simple
cycle has length at least `3`. -/
theorem not_exists_doubleComplete_cycleDecomposition_fin_two :
    ¬ ∃ C : Fin 2 → SimpleGraph (Fin 2),
      (∀ p, ∃ (u : Fin 2) (w : (C p).Walk u u),
        w.IsCycle ∧ w.length = Fintype.card (Fin 2) - 1 ∧ (∀ q, q ∈ w.support ↔ q ≠ p)) ∧
      (∀ p, (C p).neighborSet p = ∅) ∧
      (∀ ⦃u v : Fin 2⦄, u ≠ v → {p : Fin 2 | (C p).Adj u v}.ncard = 2) := by
  rintro ⟨C, hcyc, _, _⟩
  obtain ⟨u, w, hw, hlen, _⟩ := hcyc 0
  have h3 := hw.three_le_length
  simp only [Fintype.card_fin] at hlen; omega

end SimpleGraph
