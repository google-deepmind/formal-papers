/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Directed Graph Closed Neighborhoods, Bounded-Diameter Connectivity, and Max-Min Flooding

This module develops graph-theoretic primitives over `Digraph V` under standard Lean axioms for
distributed consensus and extremum propagation over directed communication networks:

- **Closed neighborhoods and out-neighbor degree identity**: `Digraph.closedInNeighbors` and
  `Digraph.closedOutNeighbors`, together with `_def`, `@[simp]` membership characterizations,
  nonemptiness, and `Digraph.card_closedOutNeighbors_eq_add_one_loopless_outDegree`
  ($|N^+(i) \cup \{i\}| = 1 + d^+_{\mathrm{strict}}(i)$).
- **Fixed-length directed walks and bounded-diameter strong connectivity**: `Digraph.IsWalkLen`,
  `Digraph.IsStronglyConnectedWithin`, and
  `Digraph.exists_isStronglyConnectedWithin_of_stronglyConnected` (every reflexive strongly
  connected digraph on a finite vertex type satisfies diameter bound $\max(1, |V| - 1)$).
- **Synchronous max-consensus and min-consensus flooding**: `Digraph.maxFloodStep`,
  `Digraph.minFloodStep`, `Digraph.iterate_maxFloodStep_eq_sup'`, and
  `Digraph.iterate_minFloodStep_eq_inf'` (exact consensus on the global maximum and minimum after
  `D` synchronous flooding steps).
- **Non-vacuity and diameter-sharpness witness**: on the reflexive directed $3$-cycle on `Fin 3`,
  diameter bound $D = 2$ achieves global max/min consensus in $2$ steps while $1$ step does not.

## Main declarations

- `Digraph.closedInNeighbors`, `Digraph.closedInNeighbors_def`, `Digraph.mem_closedInNeighbors_iff`
- `Digraph.closedOutNeighbors`, `Digraph.closedOutNeighbors_def`,
  `Digraph.mem_closedOutNeighbors_iff`,
  `Digraph.card_closedOutNeighbors_eq_add_one_loopless_outDegree`
- `Digraph.IsWalkLen`, `Digraph.IsStronglyConnectedWithin`, `Digraph.isStronglyConnectedWithin_def`,
  `Digraph.isStronglyConnectedWithin_iff`,
  `Digraph.exists_isStronglyConnectedWithin_of_stronglyConnected`
- `Digraph.maxFloodStep`, `Digraph.maxFloodStep_def`, `Digraph.minFloodStep`,
  `Digraph.minFloodStep_def`
- `Digraph.iterate_maxFloodStep_eq_sup'`, `Digraph.iterate_minFloodStep_eq_inf'`
- `Digraph.directedThreeCycle`, `Digraph.isStronglyConnectedWithin_directedThreeCycle`,
  `Digraph.not_maxFloodStep_eq_sup_directedThreeCycle_step_one`

## References

* Ruochen Wu, Xu Du, Mohammadreza Doostmohammadian, Karl H. Johansson, Apostolos I. Rikos,
  *Distributed Optimization with Nesterov Momentum and Finite-Time Quantized Averaging over
  Directed Networks: Extended Version*, arXiv:2604.16906 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace Digraph

section NeighborhoodsAndWalks

variable {V : Type*}

/-- Closed in-neighborhood `N⁻(i) ∪ {i}` of vertex `i` in digraph `G`. -/
def closedInNeighbors (G : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (i : V) : Finset V :=
  insert i (Finset.univ.filter fun j ↦ G.Adj j i)

/-- Defining formula for `Digraph.closedInNeighbors`. -/
theorem closedInNeighbors_def (G : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (i : V) :
    G.closedInNeighbors i = insert i (Finset.univ.filter fun j ↦ G.Adj j i) := by
  rfl

/-- Closed out-neighborhood `N⁺(i) ∪ {i}` of vertex `i` in digraph `G`. -/
def closedOutNeighbors (G : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (i : V) : Finset V :=
  insert i (Finset.univ.filter fun l ↦ G.Adj i l)

/-- Defining formula for `Digraph.closedOutNeighbors`. -/
theorem closedOutNeighbors_def (G : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (i : V) :
    G.closedOutNeighbors i = insert i (Finset.univ.filter fun l ↦ G.Adj i l) := by
  rfl

/-- Membership characterization for `Digraph.closedInNeighbors`. -/
@[simp, grind =]
theorem mem_closedInNeighbors_iff (G : Digraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (i j : V) :
    j ∈ G.closedInNeighbors i ↔ j = i ∨ G.Adj j i := by
  simp [closedInNeighbors_def]

/-- Membership characterization for `Digraph.closedOutNeighbors`. -/
@[simp, grind =]
theorem mem_closedOutNeighbors_iff (G : Digraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (i l : V) :
    l ∈ G.closedOutNeighbors i ↔ l = i ∨ G.Adj i l := by
  simp [closedOutNeighbors_def]

/-- The closed in-neighborhood `G.closedInNeighbors i` always contains `i`. -/
theorem closedInNeighbors_nonempty (G : Digraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (i : V) :
    (G.closedInNeighbors i).Nonempty :=
  ⟨i, (G.mem_closedInNeighbors_iff i i).2 (Or.inl rfl)⟩

/-- The closed out-neighborhood `G.closedOutNeighbors i` always contains `i`. -/
theorem closedOutNeighbors_nonempty (G : Digraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (i : V) :
    (G.closedOutNeighbors i).Nonempty :=
  ⟨i, (G.mem_closedOutNeighbors_iff i i).2 (Or.inl rfl)⟩

/-- The cardinality of `G.closedOutNeighbors i` equals `1 + G.loopless.outDegree i`. -/
theorem card_closedOutNeighbors_eq_add_one_loopless_outDegree (G : Digraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (i : V) :
    (G.closedOutNeighbors i).card = 1 + G.loopless.outDegree i := by
  classical
  have heq :
      G.closedOutNeighbors i = insert i (Finset.univ.filter fun l ↦ G.loopless.Adj i l) := by
    ext l
    simp only [mem_closedOutNeighbors_iff, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and, loopless_adj]
    by_cases hli : l = i
    · simp [hli]
    · simp [hli, Ne.symm hli]
  have hnotMem : i ∉ Finset.univ.filter (fun l ↦ G.loopless.Adj i l) := by
    simp [loopless_adj]
  rw [heq, Finset.card_insert_of_notMem hnotMem, G.loopless.outDegree_eq_card_filter i, add_comm]

/-- Existence of a directed walk of exact length `k` from `u` to `v` in `G`. -/
def IsWalkLen (G : Digraph V) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w : V, G.Adj u w ∧ G.IsWalkLen k w v

/-- Length-zero directed walks are vertex equalities. -/
@[simp, grind =]
theorem isWalkLen_zero (G : Digraph V) (u v : V) :
    G.IsWalkLen 0 u v ↔ u = v :=
  Iff.rfl

/-- Unfolding characterization of a positive-length directed walk `G.IsWalkLen (k + 1) u v`. -/
theorem isWalkLen_succ (G : Digraph V) (k : ℕ) (u v : V) :
    G.IsWalkLen (k + 1) u v ↔ ∃ w : V, G.Adj u w ∧ G.IsWalkLen k w v :=
  Iff.rfl

/-- Every directed edge `G.Adj u v` defines a directed walk of length `1`. -/
theorem isWalkLen_one_of_adj (G : Digraph V) {u v : V} (h : G.Adj u v) :
    G.IsWalkLen 1 u v :=
  ⟨v, h, rfl⟩

/-- Concatenation of directed walks of lengths `k₁` and `k₂` yields a walk of length `k₁ + k₂`. -/
theorem IsWalkLen.trans {G : Digraph V} {k₁ k₂ : ℕ} {u w v : V}
    (h₁ : G.IsWalkLen k₁ u w) (h₂ : G.IsWalkLen k₂ w v) :
    G.IsWalkLen (k₁ + k₂) u v := by
  induction k₁ generalizing u with
  | zero =>
    rw [isWalkLen_zero] at h₁
    subst h₁
    simpa using h₂
  | succ k₁ ih =>
    rw [isWalkLen_succ] at h₁
    rcases h₁ with ⟨x, hux, hxw⟩
    rw [Nat.succ_add, isWalkLen_succ]
    exact ⟨x, hux, ih hxw⟩

/-- On a reflexive digraph, any walk of length `k ≤ D` pads to a walk of exact length `D`. -/
theorem IsWalkLen.pad_left {G : Digraph V} (hrefl : ∀ x : V, G.Adj x x)
    {k D : ℕ} {u v : V} (hk : G.IsWalkLen k u v) (hkD : k ≤ D) :
    G.IsWalkLen D u v := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, D = m + k := ⟨D - k, by omega⟩
  clear hkD
  have hloop : G.IsWalkLen m u u := by
    induction m with
    | zero => rfl
    | succ m ih => exact ⟨u, hrefl u, ih⟩
  exact hloop.trans hk

private theorem isWalkLen_split {V : Type*} {G : Digraph V} :
    ∀ {k m : ℕ} {u v : V}, G.IsWalkLen k u v → m ≤ k →
      ∃ x : V, G.IsWalkLen m u x ∧ G.IsWalkLen (k - m) x v
  | k, 0, u, v, hk, _ => ⟨u, rfl, by simpa using hk⟩
  | 0, m + 1, _, _, _, hm => by omega
  | k + 1, m + 1, u, v, hk, hm => by
    rw [isWalkLen_succ] at hk
    rcases hk with ⟨y, huy, hyk⟩
    obtain ⟨x, hyx, hxv⟩ := isWalkLen_split hyk (Nat.le_of_succ_le_succ hm)
    refine ⟨x, ⟨y, huy, hyx⟩, ?_⟩
    have hsub : k + 1 - (m + 1) = k - m := by omega
    rw [hsub]
    exact hxv

/-- Any reachable pair `Relation.ReflTransGen G.Adj u v` in a finite digraph admits a directed
walk of length strictly less than `Fintype.card V`. -/
theorem exists_isWalkLen_lt_card_of_reflTransGen [Fintype V] {G : Digraph V}
    {u v : V} (h : Relation.ReflTransGen G.Adj u v) :
    ∃ k : ℕ, k < Fintype.card V ∧ G.IsWalkLen k u v := by
  classical
  have hwalk : ∃ k : ℕ, G.IsWalkLen k u v := by
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih =>
      rcases ih with ⟨k, hk⟩
      exact ⟨k + 1, hk.trans (G.isWalkLen_one_of_adj hbc)⟩
  let k := Nat.find hwalk
  have hk : G.IsWalkLen k u v := Nat.find_spec hwalk
  refine ⟨k, ?_, hk⟩
  by_contra! hge
  choose f hf1 hf2 using fun i : Fin (k + 1) ↦
    isWalkLen_split hk (Nat.lt_succ_iff.1 i.isLt)
  have hlt_card : Fintype.card V < Fintype.card (Fin (k + 1)) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt_card
  wlog hij_lt : i.val < j.val generalizing i j
  · exact this j i hij.symm hfeq.symm (by omega)
  have hshort : G.IsWalkLen (i.val + (k - j.val)) u v :=
    (hf1 i).trans (hfeq ▸ hf2 j)
  have hlt_k : i.val + (k - j.val) < k := by omega
  exact Nat.find_min hwalk hlt_k hshort

/-- Reflexive strong connectivity with diameter bound `D ≥ 1`: every node has a self-loop and
every ordered pair of vertices is connected by a directed walk of exact length `D`. -/
def IsStronglyConnectedWithin (G : Digraph V) (D : ℕ) : Prop :=
  (∀ i : V, G.Adj i i) ∧ 1 ≤ D ∧ ∀ u v : V, G.IsWalkLen D u v

/-- Defining condition for `Digraph.IsStronglyConnectedWithin`. -/
theorem isStronglyConnectedWithin_def (G : Digraph V) (D : ℕ) :
    G.IsStronglyConnectedWithin D =
      ((∀ i : V, G.Adj i i) ∧ 1 ≤ D ∧ ∀ u v : V, G.IsWalkLen D u v) := by
  rfl

/-- Logical equivalence unfolding `Digraph.IsStronglyConnectedWithin`. -/
@[simp, grind =]
theorem isStronglyConnectedWithin_iff {G : Digraph V} {D : ℕ} :
    G.IsStronglyConnectedWithin D ↔
      (∀ i : V, G.Adj i i) ∧ 1 ≤ D ∧ ∀ u v : V, G.IsWalkLen D u v :=
  Iff.rfl

/-- Every reflexive strongly connected digraph on a finite vertex set satisfies
`G.IsStronglyConnectedWithin (max 1 (Fintype.card V - 1))`. -/
theorem exists_isStronglyConnectedWithin_of_stronglyConnected [Fintype V]
    {G : Digraph V} (hrefl : ∀ i : V, G.Adj i i)
    (hconn : ∀ u v : V, Relation.ReflTransGen G.Adj u v) :
    G.IsStronglyConnectedWithin (max 1 (Fintype.card V - 1)) := by
  refine ⟨hrefl, le_max_left 1 _, fun u v ↦ ?_⟩
  obtain ⟨k, hk_lt, hwalk⟩ := exists_isWalkLen_lt_card_of_reflTransGen (hconn u v)
  exact hwalk.pad_left hrefl (le_trans (by omega) (le_max_right 1 _))

end NeighborhoodsAndWalks

section MaxMinFlooding

variable {V : Type*}

/-- Synchronous max-consensus flooding step over closed in-neighbors `N⁻(i) ∪ {i}`. -/
def maxFloodStep (G : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (M : V → ℤ) (i : V) : ℤ :=
  (G.closedInNeighbors i).sup' (G.closedInNeighbors_nonempty i) M

/-- Defining formula for `Digraph.maxFloodStep`. -/
theorem maxFloodStep_def (G : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (M : V → ℤ) (i : V) :
    G.maxFloodStep M i = (G.closedInNeighbors i).sup' (G.closedInNeighbors_nonempty i) M := by
  rfl

/-- Synchronous min-consensus flooding step over closed in-neighbors `N⁻(i) ∪ {i}`. -/
def minFloodStep (G : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (m : V → ℤ) (i : V) : ℤ :=
  (G.closedInNeighbors i).inf' (G.closedInNeighbors_nonempty i) m

/-- Defining formula for `Digraph.minFloodStep`. -/
theorem minFloodStep_def (G : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (m : V → ℤ) (i : V) :
    G.minFloodStep m i = (G.closedInNeighbors i).inf' (G.closedInNeighbors_nonempty i) m := by
  rfl

/-- One-step monotonicity of `G.maxFloodStep` along closed in-neighbors. -/
theorem le_maxFloodStep_of_adj (G : Digraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (M : V → ℤ) {j i : V} (h : j = i ∨ G.Adj j i) :
    M j ≤ G.maxFloodStep M i :=
  Finset.le_sup' M ((G.mem_closedInNeighbors_iff i j).2 h)

/-- One-step anti-monotonicity of `G.minFloodStep` along closed in-neighbors. -/
theorem minFloodStep_le_of_adj (G : Digraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (m : V → ℤ) {j i : V} (h : j = i ∨ G.Adj j i) :
    G.minFloodStep m i ≤ m j :=
  Finset.inf'_le m ((G.mem_closedInNeighbors_iff i j).2 h)

/-- Global upper bound on one `G.maxFloodStep` update. -/
theorem maxFloodStep_le_sup' [Fintype V] [Nonempty V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (M : V → ℤ) (i : V) :
    G.maxFloodStep M i ≤ Finset.univ.sup' Finset.univ_nonempty M := by
  rw [maxFloodStep_def]
  exact Finset.sup'_le _ _ fun j _ ↦ Finset.le_sup' M (Finset.mem_univ j)

/-- Global lower bound on one `G.minFloodStep` update. -/
theorem inf'_le_minFloodStep [Fintype V] [Nonempty V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (m : V → ℤ) (i : V) :
    Finset.univ.inf' Finset.univ_nonempty m ≤ G.minFloodStep m i := by
  rw [minFloodStep_def]
  exact Finset.le_inf' _ _ fun j _ ↦ Finset.inf'_le m (Finset.mem_univ j)

/-- Propagation of values along directed walks of length `t` under `G.maxFloodStep^[t]`. -/
theorem le_iterate_maxFloodStep_of_isWalkLen (G : Digraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (M : V → ℤ) (t : ℕ) {j i : V} (hwalk : G.IsWalkLen t j i) :
    M j ≤ (G.maxFloodStep^[t]) M i := by
  induction t generalizing M j with
  | zero =>
    rw [isWalkLen_zero] at hwalk
    subst hwalk
    rfl
  | succ t ih =>
    rw [isWalkLen_succ] at hwalk
    rcases hwalk with ⟨w, hjw, hwi⟩
    rw [Function.iterate_succ_apply]
    exact (G.le_maxFloodStep_of_adj M (Or.inr hjw)).trans (ih (G.maxFloodStep M) hwi)

/-- Propagation of values along directed walks of length `t` under `G.minFloodStep^[t]`. -/
theorem iterate_minFloodStep_le_of_isWalkLen (G : Digraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (m : V → ℤ) (t : ℕ) {j i : V} (hwalk : G.IsWalkLen t j i) :
    (G.minFloodStep^[t]) m i ≤ m j := by
  induction t generalizing m j with
  | zero =>
    rw [isWalkLen_zero] at hwalk
    subst hwalk
    rfl
  | succ t ih =>
    rw [isWalkLen_succ] at hwalk
    rcases hwalk with ⟨w, hjw, hwi⟩
    rw [Function.iterate_succ_apply]
    exact (ih (G.minFloodStep m) hwi).trans (G.minFloodStep_le_of_adj m (Or.inr hjw))

/-- Global upper bound on iterated `G.maxFloodStep^[t]`. -/
theorem iterate_maxFloodStep_le_sup' [Fintype V] [Nonempty V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (M : V → ℤ) (t : ℕ) (i : V) :
    (G.maxFloodStep^[t]) M i ≤ Finset.univ.sup' Finset.univ_nonempty M := by
  induction t generalizing i with
  | zero => exact Finset.le_sup' M (Finset.mem_univ i)
  | succ t ih =>
    rw [Function.iterate_succ_apply', maxFloodStep_def]
    exact Finset.sup'_le _ _ fun j _ ↦ ih j

/-- Global lower bound on iterated `G.minFloodStep^[t]`. -/
theorem inf'_le_iterate_minFloodStep [Fintype V] [Nonempty V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (m : V → ℤ) (t : ℕ) (i : V) :
    Finset.univ.inf' Finset.univ_nonempty m ≤ (G.minFloodStep^[t]) m i := by
  induction t generalizing i with
  | zero => exact Finset.inf'_le m (Finset.mem_univ i)
  | succ t ih =>
    rw [Function.iterate_succ_apply', minFloodStep_def]
    exact Finset.le_inf' _ _ fun j _ ↦ ih j

/-- After `D` synchronous max-flooding steps on a strongly connected digraph with diameter bound
`D`, every node holds the global maximum `Finset.univ.sup' Finset.univ_nonempty M`. -/
theorem iterate_maxFloodStep_eq_sup' [Fintype V] [Nonempty V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] {D : ℕ} (hG : G.IsStronglyConnectedWithin D) (M : V → ℤ) (i : V) :
    (G.maxFloodStep^[D]) M i = Finset.univ.sup' Finset.univ_nonempty M := by
  refine le_antisymm (G.iterate_maxFloodStep_le_sup' M D i) ?_
  exact Finset.sup'_le _ _ fun j _ ↦ G.le_iterate_maxFloodStep_of_isWalkLen M D (hG.2.2 j i)

/-- After `D` synchronous min-flooding steps on a strongly connected digraph with diameter bound
`D`, every node holds the global minimum `Finset.univ.inf' Finset.univ_nonempty m`. -/
theorem iterate_minFloodStep_eq_inf' [Fintype V] [Nonempty V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] {D : ℕ} (hG : G.IsStronglyConnectedWithin D) (m : V → ℤ) (i : V) :
    (G.minFloodStep^[D]) m i = Finset.univ.inf' Finset.univ_nonempty m := by
  refine le_antisymm ?_ (G.inf'_le_iterate_minFloodStep m D i)
  exact Finset.le_inf' _ _ fun j _ ↦ G.iterate_minFloodStep_le_of_isWalkLen m D (hG.2.2 j i)

end MaxMinFlooding

section Witnesses

/-- Reflexive directed $3$-cycle on `Fin 3` with arcs $0 \to 1 \to 2 \to 0$ and self-loops. -/
def directedThreeCycle : Digraph (Fin 3) where
  Adj u v := u = v ∨ v = u + 1

/-- Adjacency characterization for `Digraph.directedThreeCycle`. -/
@[simp, grind =]
theorem directedThreeCycle_adj (u v : Fin 3) :
    directedThreeCycle.Adj u v ↔ u = v ∨ v = u + 1 :=
  Iff.rfl

/-- Decidable adjacency instance for `Digraph.directedThreeCycle`. -/
instance instDecidableRelDirectedThreeCycleAdj : DecidableRel directedThreeCycle.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u = v ∨ v = u + 1))

/-- `Digraph.directedThreeCycle` is asymmetric (`0 → 1` holds, while `1 → 0` does not). -/
theorem not_isSymmetric_directedThreeCycle : ¬ directedThreeCycle.IsSymmetric := by
  rw [isSymmetric_iff]
  push Not
  exact ⟨0, 1, Or.inr rfl, by decide⟩

/-- `Digraph.directedThreeCycle` is strongly connected within diameter $D = 2$. -/
theorem isStronglyConnectedWithin_directedThreeCycle :
    directedThreeCycle.IsStronglyConnectedWithin 2 := by
  refine ⟨fun i ↦ Or.inl rfl, by omega, fun u v ↦ ?_⟩
  fin_cases u <;> fin_cases v
  · exact ⟨0, Or.inl rfl, 0, Or.inl rfl, rfl⟩
  · exact ⟨0, Or.inl rfl, 1, Or.inr rfl, rfl⟩
  · exact ⟨1, Or.inr rfl, 2, Or.inr rfl, rfl⟩
  · exact ⟨2, Or.inr rfl, 0, Or.inr rfl, rfl⟩
  · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, rfl⟩
  · exact ⟨1, Or.inl rfl, 2, Or.inr rfl, rfl⟩
  · exact ⟨2, Or.inl rfl, 0, Or.inr rfl, rfl⟩
  · exact ⟨0, Or.inr rfl, 1, Or.inr rfl, rfl⟩
  · exact ⟨2, Or.inl rfl, 2, Or.inl rfl, rfl⟩

/-- Diameter-sharpness witness on `Digraph.directedThreeCycle`: for $M = (10, 0, 0)$, one step of
`maxFloodStep` fails to reach the global maximum $10$ at node $2$, whereas two steps succeed. -/
theorem not_maxFloodStep_eq_sup_directedThreeCycle_step_one :
    let M : Fin 3 → ℤ := ![10, 0, 0]
    directedThreeCycle.maxFloodStep M 2 ≠ Finset.univ.sup' Finset.univ_nonempty M ∧
      (directedThreeCycle.maxFloodStep^[2]) M 2 = Finset.univ.sup' Finset.univ_nonempty M := by
  intro M
  refine ⟨?_, directedThreeCycle.iterate_maxFloodStep_eq_sup'
    isStronglyConnectedWithin_directedThreeCycle M 2⟩
  have h1 : directedThreeCycle.maxFloodStep M 2 = 0 := by
    rw [maxFloodStep_def]
    decide
  have hsup : Finset.univ.sup' Finset.univ_nonempty M = 10 := by decide
  omega

end Witnesses

end Digraph

end
