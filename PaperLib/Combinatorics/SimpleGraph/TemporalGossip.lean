/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sym
public import Mathlib.Logic.Relation

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Temporal Gossiping and Conference-Call Schedules

This module formalizes the sequential telephone gossiping process on a vertex type `V`, the
characterization of gossip transmission via increasing-time temporal walks, time-reversal duality,
invariance under swapping consecutive vertex-disjoint calls, and $k$-uniform conference-call
gossiping schedules.

## Main declarations

- `SimpleGraph.gossipStep`, `SimpleGraph.gossipState`: single-call and multi-call knowledge updates
  for two-person calls `Sym2 V`.
- `SimpleGraph.hearersOf`, `SimpleGraph.hearersCard`, `SimpleGraph.knownCard`,
  `SimpleGraph.totalGossip`: hearer sets $A(v)$, per-vertex counts $a_v, b_v$, and total gossip
  knowledge $N = \sum_{v \in V} |K(v)|$.
- `SimpleGraph.HasTemporalWalk`, `SimpleGraph.mem_gossipState_iff_hasTemporalWalk`: increasing-time
  temporal walk predicate and its equivalence with gossip transmission.
- `SimpleGraph.hasTemporalWalk_reverse_iff`, `SimpleGraph.mem_gossipState_reverse_iff`,
  `SimpleGraph.hearersOf_reverse`, `SimpleGraph.gossipState_reverse`,
  `SimpleGraph.hearersCard_reverse`, `SimpleGraph.knownCard_reverse`,
  `SimpleGraph.totalGossip_reverse`: time-reversal duality exchanging hearer sets and known sets
  while preserving total gossip knowledge.
- `SimpleGraph.DisjointSwapStep`, `SimpleGraph.DisjointSwapEquiv`,
  `SimpleGraph.DisjointSwapEquiv.gossipState_eq`, `SimpleGraph.DisjointSwapEquiv.totalGossip_eq`:
  invariance of gossip knowledge under transpositions of consecutive vertex-disjoint calls.
- `SimpleGraph.confGossipStep`, `SimpleGraph.confGossipState`, `SimpleGraph.confTotalGossip`,
  `SimpleGraph.IsUniformCallSeq`, `SimpleGraph.IsGreedyConfStep`,
  `SimpleGraph.IsGreedyConfCallSeq`, `SimpleGraph.exists_isGreedyConfStep`,
  `SimpleGraph.exists_isGreedyConfCallSeq`, `SimpleGraph.CanCompleteConfGossipIn`,
  `SimpleGraph.ConferenceGreedyGossipConjectureAt`,
  `SimpleGraph.ConferenceGreedyGossipConjecture`: $k$-person conference-call gossiping and the
  Conference-Call Greedy Gossiping Conjecture (Williams 2025), together with unconditional base
  cases `SimpleGraph.conferenceGreedyGossipConjectureAt_zero` and
  `SimpleGraph.conferenceGreedyGossipConjectureAt_one`.

## References

* R. Tijdeman, *On a telephone problem*, Nieuw Arch. Wisk. (3) 19 (1971), 188--192.
* B. Baker and R. Shostak, *Gossips and telephones*, Discrete Math. 2 (1972), 191--193.
* A. Hajnal, E. C. Milner, and E. Szemerédi, *A cure for the telephone disease*, Canad. Math.
  Bull. 15 (1972), 447--450.
* D. J. Kleitman and J. B. Shearer, *Further gossip problems*, Discrete Math. 30 (1980), 151--156.
* K. K. Williams, *Greedy Gossiping*, 2025.
* Kada Williams, *Greedy Gossiping*, arXiv:2506.17804 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Finset

variable {V : Type*}

/-! ### Backward Gossip Propagation -/

/-- When tracing back the knowledge of the target vertices across a call, include every
participant if any of them is a target; otherwise the call cannot affect this query. -/
private def gossipBackStep [DecidableEq V] (targets call : Finset V) : Finset V :=
  if Disjoint targets call then targets else targets ∪ call

private theorem biUnion_gossipBackStep [DecidableEq V] (state : V → Finset V)
    (targets call : Finset V) :
    targets.biUnion (fun w ↦ if w ∈ call then call.biUnion state else state w) =
      (gossipBackStep targets call).biUnion state := by
  ext x
  by_cases h : Disjoint targets call
  · rw [gossipBackStep, ite_eq_left h]
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨w, hw, hx⟩
      rw [ite_eq_right (Finset.disjoint_left.mp h hw)] at hx
      exact ⟨w, hw, hx⟩
    · rintro ⟨w, hw, hx⟩
      exact ⟨w, hw, by rw [ite_eq_right (Finset.disjoint_left.mp h hw)]; exact hx⟩
  · rw [gossipBackStep, ite_eq_right h]
    obtain ⟨v, hv, hvc⟩ := Finset.not_disjoint_iff.mp h
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨w, hw, hx⟩
      by_cases hwc : w ∈ call
      · rw [ite_eq_left hwc] at hx
        obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx
        exact ⟨u, Finset.mem_union_right _ hu, hxu⟩
      · rw [ite_eq_right hwc] at hx
        exact ⟨w, Finset.mem_union_left _ hw, hx⟩
    · rintro ⟨w, hw, hx⟩
      rcases Finset.mem_union.mp hw with ht | hc
      · by_cases hwc : w ∈ call
        · exact ⟨w, ht, by
            rw [ite_eq_left hwc]
            exact Finset.mem_biUnion.mpr ⟨w, hwc, hx⟩⟩
        · exact ⟨w, ht, by rw [ite_eq_right hwc]; exact hx⟩
      · exact ⟨v, hv, by
          rw [ite_eq_left hvc]
          exact Finset.mem_biUnion.mpr ⟨w, hc, hx⟩⟩

private theorem biUnion_gossipFoldr {C : Type*} [DecidableEq V]
    (callSet : C → Finset V) (step : (V → Finset V) → C → V → Finset V)
    (hstep : ∀ state c w, step state c w =
      if w ∈ callSet c then (callSet c).biUnion state else state w)
    (calls : List C) (state : V → Finset V) (targets : Finset V) :
    targets.biUnion (calls.foldl step state) =
      (calls.foldr (fun c s ↦ gossipBackStep s (callSet c)) targets).biUnion state := by
  induction calls generalizing state targets with
  | nil => rfl
  | cons c calls ih =>
    simp only [List.foldl_cons, List.foldr_cons]
    rw [ih, funext (hstep state c)]
    exact biUnion_gossipBackStep state _ _

private theorem biUnion_singletonState [DecidableEq V] (targets : Finset V) :
    targets.biUnion (fun v ↦ {v}) = targets := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hx
    exact ⟨x, hx, rfl⟩

/-! ### Two-Person Gossiping State and Total Knowledge -/

section TwoPersonGossip

variable [DecidableEq V]

/-- Single two-person call update: upon call `e = s(u, v)`, both participants `u` and `v` update
their known gossip set to `state u ∪ state v`, while all other vertices retain their prior set
. -/
def gossipStep (state : V → Finset V) (e : Sym2 V) (w : V) : Finset V :=
  Sym2.lift
    ⟨fun u v ↦ if w = u ∨ w = v then state u ∪ state v else state w,
      fun u v ↦ by simp only [or_comm, Finset.union_comm]⟩
    e

lemma gossipStep_def (state : V → Finset V) (e : Sym2 V) (w : V) :
    gossipStep state e w =
      Sym2.lift
        ⟨fun u v ↦ if w = u ∨ w = v then state u ∪ state v else state w,
          fun u v ↦ by simp only [or_comm, Finset.union_comm]⟩
        e := by rfl

@[simp, grind =]
lemma gossipStep_mk (state : V → Finset V) (u v w : V) :
    gossipStep state s(u, v) w = if w = u ∨ w = v then state u ∪ state v else state w := by rfl

lemma gossipStep_of_not_mem (state : V → Finset V) {e : Sym2 V} {w : V} (hw : w ∉ e) :
    gossipStep state e w = state w := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.mem_iff, not_or] at hw
    simp [hw.1, hw.2]

lemma gossipStep_mk_left (state : V → Finset V) (u v : V) :
    gossipStep state s(u, v) u = state u ∪ state v := by
  simp

lemma gossipStep_mk_right (state : V → Finset V) (u v : V) :
    gossipStep state s(u, v) v = state u ∪ state v := by
  simp

lemma gossipStep_diag (state : V → Finset V) (u w : V) :
    gossipStep state s(u, u) w = state w := by
  simp only [gossipStep_mk, or_self, union_self]
  split_ifs with h
  · subst h; rfl
  · rfl

lemma subset_gossipStep (state : V → Finset V) (e : Sym2 V) (w : V) :
    state w ⊆ gossipStep state e w := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [gossipStep_mk]
    split_ifs with h
    · rcases h with rfl | rfl
      · exact subset_union_left
      · exact subset_union_right
    · exact Subset.rfl

/-- Gossip knowledge state after a sequence of two-person calls `calls: List (Sym2 V)`, starting
from the initial state `fun v ↦ {v}` in which each vertex knows only its own item of gossip
. -/
def gossipState (calls : List (Sym2 V)) : V → Finset V :=
  let rev := calls.reverse
  fun w ↦ rev.foldl (fun targets e ↦ gossipBackStep targets e.toFinset) {w}

lemma gossipState_def (calls : List (Sym2 V)) :
    gossipState calls = calls.foldl gossipStep fun v ↦ {v} := by
  have hstep (state : V → Finset V) (e : Sym2 V) (w : V) :
      gossipStep state e w =
        if w ∈ e.toFinset then e.toFinset.biUnion state else state w := by
    induction e using Sym2.ind with
    | _ u v =>
      ext x
      simp [gossipStep_mk, Sym2.toFinset_mk_eq]
  funext w
  have h := biUnion_gossipFoldr Sym2.toFinset gossipStep hstep calls (fun v ↦ {v}) {w}
  rw [Finset.singleton_biUnion, biUnion_singletonState] at h
  simpa only [gossipState, List.foldl_reverse] using h.symm

@[simp, grind =]
lemma gossipState_nil (v : V) : gossipState ([] : List (Sym2 V)) v = {v} := by rfl

lemma gossipState_append (calls₁ calls₂ : List (Sym2 V)) :
    gossipState (calls₁ ++ calls₂) = calls₂.foldl gossipStep (gossipState calls₁) := by
  simp only [gossipState_def, List.foldl_append]

lemma gossipState_concat (calls : List (Sym2 V)) (e : Sym2 V) :
    gossipState (calls ++ [e]) = gossipStep (gossipState calls) e := by
  exact gossipState_append calls [e]

lemma self_mem_gossipState (calls : List (Sym2 V)) (v : V) :
    v ∈ gossipState calls v := by
  induction calls using List.reverseRecOn with
  | nil => simp
  | append_singleton calls e ih =>
    rw [gossipState_concat]
    exact subset_gossipStep (gossipState calls) e v ih

lemma gossipState_subset_append (calls₁ calls₂ : List (Sym2 V)) (v : V) :
    gossipState calls₁ v ⊆ gossipState (calls₁ ++ calls₂) v := by
  induction calls₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton calls₂ e ih =>
    rw [← List.append_assoc, gossipState_concat]
    exact ih.trans (subset_gossipStep _ e v)

/-- The number of items of gossip known by participant `v` after `calls` ($b_v$ in the gossiping
literature; ). -/
def knownCard (calls : List (Sym2 V)) (v : V) : ℕ :=
  (gossipState calls v).card

lemma knownCard_def (calls : List (Sym2 V)) (v : V) :
    knownCard calls v = (gossipState calls v).card := by rfl

@[simp, grind =]
lemma knownCard_nil (v : V) : knownCard ([] : List (Sym2 V)) v = 1 := by
  simp [knownCard]

lemma one_le_knownCard (calls : List (Sym2 V)) (v : V) :
    1 ≤ knownCard calls v :=
  Finset.card_pos.mpr ⟨v, self_mem_gossipState calls v⟩

section Fintype

variable [Fintype V]

/-- The set of participants who know the gossip of `v` after `calls`
. -/
def hearersOf (calls : List (Sym2 V)) (v : V) : Finset V :=
  Finset.univ.filter fun u ↦ v ∈ gossipState calls u

lemma hearersOf_def (calls : List (Sym2 V)) (v : V) :
    hearersOf calls v = Finset.univ.filter fun u ↦ v ∈ gossipState calls u := by rfl

@[simp, grind =]
lemma mem_hearersOf_iff (calls : List (Sym2 V)) (v u : V) :
    u ∈ hearersOf calls v ↔ v ∈ gossipState calls u := by
  simp [hearersOf]

@[simp, grind =]
lemma hearersOf_nil (v : V) : hearersOf ([] : List (Sym2 V)) v = {v} := by
  ext u
  simp [eq_comm]

lemma self_mem_hearersOf (calls : List (Sym2 V)) (v : V) :
    v ∈ hearersOf calls v := by
  simp [self_mem_gossipState]

/-- The number of participants who know the gossip of `v` after `calls` ($a_v$ in the gossiping
literature; ). -/
def hearersCard (calls : List (Sym2 V)) (v : V) : ℕ :=
  (hearersOf calls v).card

lemma hearersCard_def (calls : List (Sym2 V)) (v : V) :
    hearersCard calls v = (hearersOf calls v).card := by rfl

@[simp, grind =]
lemma hearersCard_nil (v : V) : hearersCard ([] : List (Sym2 V)) v = 1 := by
  simp [hearersCard]

lemma one_le_hearersCard (calls : List (Sym2 V)) (v : V) :
    1 ≤ hearersCard calls v :=
  Finset.card_pos.mpr ⟨v, self_mem_hearersOf calls v⟩

lemma hearersCard_le_card (calls : List (Sym2 V)) (v : V) :
    hearersCard calls v ≤ Fintype.card V :=
  card_le_univ _

lemma knownCard_le_card (calls : List (Sym2 V)) (v : V) :
    knownCard calls v ≤ Fintype.card V :=
  card_le_univ _

/-- Total number of items of gossip known across all participants after `calls`:
$N = \sum_{v \in V} |K(v)|$. -/
def totalGossip (calls : List (Sym2 V)) : ℕ :=
  ∑ v : V, (gossipState calls v).card

lemma totalGossip_def (calls : List (Sym2 V)) :
    totalGossip calls = ∑ v : V, (gossipState calls v).card := by rfl

@[simp, grind =]
lemma totalGossip_nil : totalGossip ([] : List (Sym2 V)) = Fintype.card V := by
  simp [totalGossip]

lemma sum_knownCard_eq_totalGossip (calls : List (Sym2 V)) :
    ∑ v : V, knownCard calls v = totalGossip calls := by rfl

lemma sum_hearersCard_eq_totalGossip (calls : List (Sym2 V)) :
    ∑ v : V, hearersCard calls v = totalGossip calls := by
  simp only [hearersCard, hearersOf, totalGossip]
  have hcard : ∀ s : Finset V, s.card = ∑ u : V, if u ∈ s then 1 else 0 := by
    intro s
    simp
  simp_rw [hcard, mem_filter, mem_univ, true_and]
  exact Finset.sum_comm

lemma totalGossip_le_card_sq (calls : List (Sym2 V)) :
    totalGossip calls ≤ Fintype.card V ^ 2 := by
  calc
    totalGossip calls = ∑ v : V, (gossipState calls v).card := by rfl
    _ ≤ ∑ _v : V, Fintype.card V := Finset.sum_le_sum fun v _ ↦ card_le_univ _
    _ = Fintype.card V ^ 2 := by simp [sq]

end Fintype

end TwoPersonGossip

/-! ### Temporal Walks and Equivalence with Gossip State -/

section TemporalWalk

/-- An increasing-time temporal walk from `u` to `v` in `calls: List (Sym2 V)`: a vertex sequence
`w: Fin (k + 1) → V` from `u` to `v` and strictly increasing call indices
`t: Fin k → Fin calls.length` such that `calls[t r] = s(w r.castSucc, w r.succ)` for all `r`
. -/
def HasTemporalWalk (calls : List (Sym2 V)) (u v : V) : Prop :=
  ∃ (k : ℕ) (w : Fin (k + 1) → V) (t : Fin k → Fin calls.length),
    w 0 = u ∧ w (Fin.last k) = v ∧ StrictMono t ∧
      ∀ r : Fin k, calls[t r] = s(w r.castSucc, w r.succ)

lemma hasTemporalWalk_def (calls : List (Sym2 V)) (u v : V) :
    HasTemporalWalk calls u v =
      ∃ (k : ℕ) (w : Fin (k + 1) → V) (t : Fin k → Fin calls.length),
        w 0 = u ∧ w (Fin.last k) = v ∧ StrictMono t ∧
          ∀ r : Fin k, calls[t r] = s(w r.castSucc, w r.succ) := by rfl

lemma hasTemporalWalk_iff (calls : List (Sym2 V)) (u v : V) :
    HasTemporalWalk calls u v ↔
      ∃ (k : ℕ) (w : Fin (k + 1) → V) (t : Fin k → Fin calls.length),
        w 0 = u ∧ w (Fin.last k) = v ∧ StrictMono t ∧
          ∀ r : Fin k, calls[t r] = s(w r.castSucc, w r.succ) := by rfl

lemma HasTemporalWalk.refl (calls : List (Sym2 V)) (u : V) :
    HasTemporalWalk calls u u :=
  ⟨0, fun _ ↦ u, Fin.elim0, rfl, rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

@[simp, grind =]
lemma hasTemporalWalk_nil_iff (u v : V) :
    HasTemporalWalk ([] : List (Sym2 V)) u v ↔ u = v := by
  constructor
  · rintro ⟨k, w, t, rfl, rfl, -, -⟩
    cases k with
    | zero => rfl
    | succ k => exact Fin.elim0 (t 0)
  · rintro rfl
    exact HasTemporalWalk.refl [] u

private lemma hasTemporalWalk_append_singleton_of_left {calls : List (Sym2 V)} {e : Sym2 V}
    {u v : V} (h : HasTemporalWalk calls u v) :
    HasTemporalWalk (calls ++ [e]) u v := by
  rcases h with ⟨k, w, t, hw0, hwk, hmono, hedge⟩
  have hlen : (calls ++ [e]).length = calls.length + 1 := by simp
  refine ⟨k, w, fun r ↦ (t r).castSucc.cast hlen.symm, hw0, hwk, ?_, ?_⟩
  · intro a b hab
    exact hmono hab
  · intro r
    have hlt : (t r : ℕ) < calls.length := (t r).isLt
    change (calls ++ [e])[(t r : ℕ)] = s(w r.castSucc, w r.succ)
    rw [List.getElem_append_left hlt]
    exact hedge r

private lemma hasTemporalWalk_append_singleton_step {calls : List (Sym2 V)} {e : Sym2 V}
    {u x y : V} (h : HasTemporalWalk calls u x) (he : e = s(x, y)) :
    HasTemporalWalk (calls ++ [e]) u y := by
  rcases h with ⟨k, w, t, hw0, hwk, hmono, hedge⟩
  have hlen : (calls ++ [e]).length = calls.length + 1 := by simp
  let w' : Fin (k + 2) → V := Fin.snoc w y
  let t' : Fin (k + 1) → Fin (calls ++ [e]).length :=
    Fin.snoc (fun r ↦ (t r).castSucc.cast hlen.symm)
      (Fin.last calls.length |>.cast hlen.symm)
  refine ⟨k + 1, w', t', ?_, ?_, ?_, ?_⟩
  · simp [w', hw0]
  · simp [w']
  · intro a b hab
    rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
      · have hab' : a' < b' := Fin.castSucc_lt_castSucc_iff.mp hab
        change (t' a'.castSucc : ℕ) < (t' b'.castSucc : ℕ)
        simp only [t', Fin.snoc_castSucc, Fin.val_cast, Fin.val_castSucc]
        exact hmono hab'
      · exact absurd hab (not_lt_of_ge (Fin.le_last b'.castSucc))
    · rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
      · change (t' a'.castSucc : ℕ) < (t' (Fin.last k) : ℕ)
        simp only [t', Fin.snoc_castSucc, Fin.snoc_last, Fin.val_cast, Fin.val_castSucc,
          Fin.val_last]
        exact (t a').isLt
      · exact absurd hab (lt_irrefl _)
  · intro r
    rcases Fin.eq_castSucc_or_eq_last r with ⟨r', rfl⟩ | rfl
    · change (calls ++ [e])[(t' r'.castSucc : ℕ)] = s(w' r'.castSucc.castSucc, w' r'.castSucc.succ)
      have h1 : w' r'.castSucc.castSucc = w r'.castSucc := by
        simp [w']
      have h2 : w' r'.castSucc.succ = w r'.succ := by
        have hidx : r'.castSucc.succ = r'.succ.castSucc := Fin.ext rfl
        rw [hidx]
        simp only [w', Fin.snoc_castSucc]
      have ht : (t' r'.castSucc : ℕ) = (t r' : ℕ) := by
        simp [t']
      simp only [ht, h1, h2]
      rw [List.getElem_append_left (t r').isLt]
      exact hedge r'
    · change (calls ++ [e])[(t' (Fin.last k) : ℕ)] =
        s(w' (Fin.last k).castSucc, w' (Fin.last k).succ)
      have h1 : w' (Fin.last k).castSucc = x := by
        simp [w', hwk]
      have h2 : w' (Fin.last k).succ = y := by
        simp [w']
      have ht : (t' (Fin.last k) : ℕ) = calls.length := by
        simp [t']
      simp only [ht, h1, h2]
      rw [List.getElem_append_right (le_refl _)]
      simp [he]

private lemma hasTemporalWalk_append_singleton_iff {calls : List (Sym2 V)} {x y u v : V} :
    HasTemporalWalk (calls ++ [s(x, y)]) u v ↔
      HasTemporalWalk calls u v ∨
        (v = x ∧ (HasTemporalWalk calls u x ∨ HasTemporalWalk calls u y)) ∨
        (v = y ∧ (HasTemporalWalk calls u x ∨ HasTemporalWalk calls u y)) := by
  constructor
  · rintro ⟨k, w, t, hw0, hwk, hmono, hedge⟩
    cases k with
    | zero =>
      have huv : u = v := hw0.symm.trans hwk
      subst huv
      exact Or.inl (HasTemporalWalk.refl calls u)
    | succ k =>
      by_cases hlast : (t (Fin.last k) : ℕ) < calls.length
      · refine Or.inl ⟨k + 1, w, fun r ↦ ⟨(t r : ℕ), ?_⟩, hw0, hwk, ?_, ?_⟩
        · exact lt_of_le_of_lt (hmono.monotone (Fin.le_last r)) hlast
        · intro a b hab
          exact hmono hab
        · intro r
          have hr : (t r : ℕ) < calls.length :=
            lt_of_le_of_lt (hmono.monotone (Fin.le_last r)) hlast
          have hget := hedge r
          rw [Fin.getElem_fin, List.getElem_append_left hr] at hget
          exact hget
      · have hlen : (calls ++ [s(x, y)]).length = calls.length + 1 := by simp
        have heq : (t (Fin.last k) : ℕ) = calls.length := by
          have hlt := (t (Fin.last k)).isLt
          omega
        have hprev : ∀ r : Fin k, (t r.castSucc : ℕ) < calls.length := by
          intro r
          have hlt : t r.castSucc < t (Fin.last k) := hmono (Fin.castSucc_lt_last r)
          change (t r.castSucc : ℕ) < (t (Fin.last k) : ℕ) at hlt
          omega
        have hwalk_prev : HasTemporalWalk calls u (w (Fin.last k).castSucc) := by
          refine ⟨k, fun r ↦ w r.castSucc, fun r ↦ ⟨(t r.castSucc : ℕ), hprev r⟩, hw0, rfl,
            fun a b hab ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hab), fun r ↦ ?_⟩
          have hget := hedge r.castSucc
          rw [Fin.getElem_fin, List.getElem_append_left (hprev r)] at hget
          exact hget
        have hlast_edge := hedge (Fin.last k)
        rw [Fin.getElem_fin, List.getElem_append_right (by omega)] at hlast_edge
        simp only [heq, Nat.sub_self, List.getElem_cons_zero, Fin.succ_last, hwk] at hlast_edge
        have hpair := Sym2.eq_iff.mp hlast_edge.symm
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨rfl, Or.inl hwalk_prev⟩)
        · exact Or.inr (Or.inl ⟨rfl, Or.inr hwalk_prev⟩)
  · rintro (h | ⟨rfl, hx | hy⟩ | ⟨rfl, hx | hy⟩)
    · exact hasTemporalWalk_append_singleton_of_left h
    · exact hasTemporalWalk_append_singleton_of_left hx
    · exact hasTemporalWalk_append_singleton_step hy Sym2.eq_swap
    · exact hasTemporalWalk_append_singleton_step hx rfl
    · exact hasTemporalWalk_append_singleton_of_left hy

/-- Participant `v` knows the gossip of `u` after `calls` if and only if there is an
increasing-time temporal walk from `u` to `v` in `calls`
. -/
theorem mem_gossipState_iff_hasTemporalWalk [DecidableEq V] (calls : List (Sym2 V)) (u v : V) :
    u ∈ gossipState calls v ↔ HasTemporalWalk calls u v := by
  induction calls using List.reverseRecOn generalizing v with
  | nil =>
    rw [gossipState_nil, mem_singleton, hasTemporalWalk_nil_iff]
  | append_singleton calls e ih =>
    induction e using Sym2.ind with
    | _ x y =>
      rw [gossipState_concat, gossipStep_mk, hasTemporalWalk_append_singleton_iff]
      split_ifs with h
      · simp only [mem_union, ih]
        rcases h with rfl | rfl
        · exact ⟨fun h' ↦ Or.inr (Or.inl ⟨rfl, h'⟩),
            fun h' ↦ h'.elim Or.inl fun h'' ↦ h''.elim And.right And.right⟩
        · exact ⟨fun h' ↦ Or.inr (Or.inr ⟨rfl, h'⟩),
            fun h' ↦ h'.elim Or.inr fun h'' ↦ h''.elim And.right And.right⟩
      · simp only [not_or] at h
        simp [ih, h.1, h.2]

/-- Reversing the call sequence reverses every temporal walk
. -/
theorem hasTemporalWalk_reverse_iff (calls : List (Sym2 V)) (u v : V) :
    HasTemporalWalk calls.reverse u v ↔ HasTemporalWalk calls v u := by
  suffices ∀ (L : List (Sym2 V)) (a b : V), HasTemporalWalk L a b → HasTemporalWalk L.reverse b a by
    refine ⟨fun h ↦ ?_, fun h ↦ this calls v u h⟩
    simpa using this calls.reverse u v h
  intro L a b ⟨k, w, t, hw0, hwk, hmono, hedge⟩
  have hlen : L.reverse.length = L.length := List.length_reverse
  let w' : Fin (k + 1) → V := fun r ↦ w r.rev
  let t' : Fin k → Fin L.reverse.length := fun r ↦ (t r.rev).rev.cast hlen.symm
  refine ⟨k, w', t', ?_, ?_, ?_, ?_⟩
  · simp [w', hwk]
  · simp [w', hw0]
  · intro i j hij
    rw [Fin.lt_def]
    simp only [t', Fin.val_cast, ← Fin.lt_def, Fin.rev_lt_rev]
    exact hmono (Fin.rev_lt_rev.mpr hij)
  · intro r
    have hlt : (t r.rev : ℕ) < L.length := (t r.rev).isLt
    have ht' : (t' r : ℕ) = L.length - 1 - (t r.rev : ℕ) := by
      simp only [t', Fin.val_cast, Fin.val_rev]
      omega
    rw [Fin.getElem_fin, List.getElem_reverse]
    have hsub : L.length - 1 - (t' r : ℕ) = (t r.rev : ℕ) := by omega
    have hidx : L[L.length - 1 - (t' r : ℕ)] = L[t r.rev] := by
      rw [Fin.getElem_fin]
      congr 1
    rw [hidx, hedge r.rev]
    simp [w', Fin.rev_castSucc, Fin.rev_succ, Sym2.eq_swap]

/-- Time-reversal duality for gossip knowledge: `u` is known by `v` after `calls.reverse` if and
only if `v` is known by `u` after `calls`. -/
theorem mem_gossipState_reverse_iff [DecidableEq V] (calls : List (Sym2 V)) (u v : V) :
    u ∈ gossipState calls.reverse v ↔ v ∈ gossipState calls u := by
  rw [mem_gossipState_iff_hasTemporalWalk, hasTemporalWalk_reverse_iff,
    ← mem_gossipState_iff_hasTemporalWalk]

/-- Time-reversal exchanges the hearer set of `v` with the known set of `v`
. -/
@[simp, grind =]
theorem hearersOf_reverse [Fintype V] [DecidableEq V] (calls : List (Sym2 V)) (v : V) :
    hearersOf calls.reverse v = gossipState calls v := by
  ext u
  rw [mem_hearersOf_iff, mem_gossipState_reverse_iff]

/-- Time-reversal exchanges the known set of `v` with the hearer set of `v`
. -/
@[simp, grind =]
theorem gossipState_reverse [Fintype V] [DecidableEq V] (calls : List (Sym2 V)) (v : V) :
    gossipState calls.reverse v = hearersOf calls v := by
  ext u
  rw [mem_gossipState_reverse_iff, mem_hearersOf_iff]

/-- Time-reversal exchanges `hearersCard` ($a_v$) and `knownCard` ($b_v$)
. -/
@[simp, grind =]
theorem hearersCard_reverse [Fintype V] [DecidableEq V] (calls : List (Sym2 V)) (v : V) :
    hearersCard calls.reverse v = knownCard calls v := by
  simp [hearersCard, knownCard]

/-- Time-reversal exchanges `knownCard` ($b_v$) and `hearersCard` ($a_v$)
. -/
@[simp, grind =]
theorem knownCard_reverse [Fintype V] [DecidableEq V] (calls : List (Sym2 V)) (v : V) :
    knownCard calls.reverse v = hearersCard calls v := by
  simp [hearersCard, knownCard]

/-- Time-reversal preserves total gossip knowledge $N$
. -/
@[simp, grind =]
theorem totalGossip_reverse [Fintype V] [DecidableEq V] (calls : List (Sym2 V)) :
    totalGossip calls.reverse = totalGossip calls := by
  rw [← sum_knownCard_eq_totalGossip]
  simp only [knownCard_reverse]
  exact sum_hearersCard_eq_totalGossip calls

end TemporalWalk

/-! ### Disjoint Call Swaps -/

section DisjointSwaps

/-- Two consecutive vertex-disjoint calls commute in `gossipStep`. -/
theorem gossipStep_comm_of_disjoint [DecidableEq V] (state : V → Finset V) {e₁ e₂ : Sym2 V}
    (hdisj : ∀ x : V, ¬ (x ∈ e₁ ∧ x ∈ e₂)) :
    gossipStep (gossipStep state e₁) e₂ = gossipStep (gossipStep state e₂) e₁ := by
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      have hu₁ : u₁ ≠ u₂ ∧ u₁ ≠ v₂ := by
        have h := hdisj u₁
        simp only [Sym2.mem_iff, true_or, true_and, not_or] at h
        exact h
      have hv₁ : v₁ ≠ u₂ ∧ v₁ ≠ v₂ := by
        have h := hdisj v₁
        simp only [Sym2.mem_iff, or_true, true_and, not_or] at h
        exact h
      ext w x
      simp only [gossipStep_mk]
      by_cases hw₁ : w = u₁ ∨ w = v₁
      · have hw₂ : ¬ (w = u₂ ∨ w = v₂) := by
          rcases hw₁ with rfl | rfl <;> simp [hu₁.1, hu₁.2, hv₁.1, hv₁.2]
        simp [hw₁, hw₂, hu₁.1, hu₁.2, hv₁.1, hv₁.2]
      · by_cases hw₂ : w = u₂ ∨ w = v₂
        · simp [hw₁, hw₂, Ne.symm hu₁.1, Ne.symm hu₁.2, Ne.symm hv₁.1, Ne.symm hv₁.2]
        · simp [hw₁, hw₂]

/-- Single elementary swap of two consecutive vertex-disjoint calls in a call schedule
. -/
inductive DisjointSwapStep : List (Sym2 V) → List (Sym2 V) → Prop
  | swap (pre suf : List (Sym2 V)) (e₁ e₂ : Sym2 V)
      (hdisj : ∀ x : V, ¬ (x ∈ e₁ ∧ x ∈ e₂)) :
      DisjointSwapStep (pre ++ e₁ :: e₂ :: suf) (pre ++ e₂ :: e₁ :: suf)

/-- Reflexive-transitive closure of elementary swaps of consecutive vertex-disjoint calls
. -/
def DisjointSwapEquiv (calls₁ calls₂ : List (Sym2 V)) : Prop :=
  Relation.ReflTransGen DisjointSwapStep calls₁ calls₂

lemma disjointSwapEquiv_def (calls₁ calls₂ : List (Sym2 V)) :
    DisjointSwapEquiv calls₁ calls₂ =
      Relation.ReflTransGen DisjointSwapStep calls₁ calls₂ := by rfl

lemma disjointSwapEquiv_iff (calls₁ calls₂ : List (Sym2 V)) :
    DisjointSwapEquiv calls₁ calls₂ ↔
      Relation.ReflTransGen DisjointSwapStep calls₁ calls₂ := by rfl

lemma DisjointSwapEquiv.refl (calls : List (Sym2 V)) : DisjointSwapEquiv calls calls :=
  Relation.ReflTransGen.refl

lemma DisjointSwapEquiv.trans {c₁ c₂ c₃ : List (Sym2 V)}
    (h₁₂ : DisjointSwapEquiv c₁ c₂) (h₂₃ : DisjointSwapEquiv c₂ c₃) :
    DisjointSwapEquiv c₁ c₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

lemma DisjointSwapStep.symm {c₁ c₂ : List (Sym2 V)} (h : DisjointSwapStep c₁ c₂) :
    DisjointSwapStep c₂ c₁ := by
  rcases h with ⟨pre, suf, e₁, e₂, hdisj⟩
  exact DisjointSwapStep.swap pre suf e₂ e₁ fun x hx ↦ hdisj x ⟨hx.2, hx.1⟩

lemma DisjointSwapEquiv.symm {c₁ c₂ : List (Sym2 V)} (h : DisjointSwapEquiv c₁ c₂) :
    DisjointSwapEquiv c₂ c₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih

lemma DisjointSwapStep.perm {c₁ c₂ : List (Sym2 V)} (h : DisjointSwapStep c₁ c₂) :
    c₁.Perm c₂ := by
  rcases h with ⟨pre, suf, e₁, e₂, -⟩
  exact List.Perm.append_left pre (List.Perm.swap e₂ e₁ suf)

lemma DisjointSwapEquiv.perm {c₁ c₂ : List (Sym2 V)} (h : DisjointSwapEquiv c₁ c₂) :
    c₁.Perm c₂ := by
  induction h with
  | refl => exact List.Perm.refl _
  | tail _ hstep ih => exact ih.trans hstep.perm

lemma DisjointSwapEquiv.length_eq {c₁ c₂ : List (Sym2 V)} (h : DisjointSwapEquiv c₁ c₂) :
    c₁.length = c₂.length :=
  h.perm.length_eq

/-- Swapping consecutive vertex-disjoint calls preserves `gossipState`
. -/
theorem DisjointSwapEquiv.gossipState_eq [DecidableEq V] {c₁ c₂ : List (Sym2 V)}
    (h : DisjointSwapEquiv c₁ c₂) :
    gossipState c₁ = gossipState c₂ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rw [ih]
    rcases hstep with ⟨pre, suf, e₁, e₂, hdisj⟩
    simp only [gossipState_def, List.foldl_append, List.foldl_cons]
    rw [gossipStep_comm_of_disjoint _ hdisj]

/-- Swapping consecutive vertex-disjoint calls preserves total gossip knowledge $N$
. -/
theorem DisjointSwapEquiv.totalGossip_eq [Fintype V] [DecidableEq V] {c₁ c₂ : List (Sym2 V)}
    (h : DisjointSwapEquiv c₁ c₂) :
    totalGossip c₁ = totalGossip c₂ := by
  simp [totalGossip, h.gossipState_eq]

end DisjointSwaps

/-! ### Conference-Call ($k$-Uniform Hypergraph) Gossiping and Greedy Gossiping Conjecture -/

section ConferenceGossip

/-- A conference-call schedule is $k$-uniform if every call has cardinality $k$
. -/
def IsUniformCallSeq (k : ℕ) (calls : List (Finset V)) : Prop :=
  ∀ c ∈ calls, c.card = k

lemma isUniformCallSeq_def (k : ℕ) (calls : List (Finset V)) :
    IsUniformCallSeq k calls = ∀ c ∈ calls, c.card = k := by rfl

lemma isUniformCallSeq_iff (k : ℕ) (calls : List (Finset V)) :
    IsUniformCallSeq k calls ↔ ∀ c ∈ calls, c.card = k := by rfl

lemma isUniformCallSeq_nil (k : ℕ) : IsUniformCallSeq k ([] : List (Finset V)) := by
  simp [IsUniformCallSeq]

variable [DecidableEq V]

/-- Single conference-call update: upon call `call: Finset V`, every participant `w ∈ call`
learns the union of `state x` over all `x ∈ call`, while participants outside `call` retain
`state w`. -/
def confGossipStep (state : V → Finset V) (call : Finset V) (w : V) : Finset V :=
  if w ∈ call then call.biUnion state else state w

lemma confGossipStep_def (state : V → Finset V) (call : Finset V) (w : V) :
    confGossipStep state call w = if w ∈ call then call.biUnion state else state w := by rfl

lemma confGossipStep_apply (state : V → Finset V) (call : Finset V) (w : V) :
    confGossipStep state call w = if w ∈ call then call.biUnion state else state w := by rfl

/-- Gossip knowledge state after a sequence of conference calls `calls: List (Finset V)`
. -/
def confGossipState (calls : List (Finset V)) : V → Finset V :=
  let rev := calls.reverse
  fun w ↦ rev.foldl gossipBackStep {w}

lemma confGossipState_def (calls : List (Finset V)) :
    confGossipState calls = calls.foldl confGossipStep fun v ↦ {v} := by
  funext w
  have h := biUnion_gossipFoldr id confGossipStep (fun _ _ _ ↦ rfl) calls (fun v ↦ {v}) {w}
  rw [Finset.singleton_biUnion, biUnion_singletonState] at h
  simpa only [confGossipState, List.foldl_reverse, id_eq] using h.symm

@[simp, grind =]
lemma confGossipState_nil (v : V) : confGossipState ([] : List (Finset V)) v = {v} := by rfl

lemma confGossipState_append (calls₁ calls₂ : List (Finset V)) :
    confGossipState (calls₁ ++ calls₂) = calls₂.foldl confGossipStep (confGossipState calls₁) := by
  simp only [confGossipState_def, List.foldl_append]

lemma confGossipState_concat (calls : List (Finset V)) (c : Finset V) :
    confGossipState (calls ++ [c]) = confGossipStep (confGossipState calls) c := by
  exact confGossipState_append calls [c]

/-- Total number of items of gossip known across all participants after a conference-call schedule
. -/
def confTotalGossip [Fintype V] (calls : List (Finset V)) : ℕ :=
  ∑ v : V, (confGossipState calls v).card

lemma confTotalGossip_def [Fintype V] (calls : List (Finset V)) :
    confTotalGossip calls = ∑ v : V, (confGossipState calls v).card := by rfl

@[simp, grind =]
lemma confTotalGossip_nil [Fintype V] :
    confTotalGossip ([] : List (Finset V)) = Fintype.card V := by
  simp [confTotalGossip]

/-- Converting a two-person call `e: Sym2 V` to `e.toFinset` produces the exact same step update
. -/
@[simp, grind =]
lemma confGossipStep_toFinset (state : V → Finset V) (e : Sym2 V) :
    confGossipStep state e.toFinset = gossipStep state e := by
  induction e using Sym2.ind with
  | _ u v =>
    ext w x
    simp [confGossipStep, Sym2.toFinset_mk_eq]

/-- Converting a two-person call schedule `calls: List (Sym2 V)` to a conference-call schedule
via `Sym2.toFinset` preserves the gossip state of every vertex
. -/
@[simp, grind =]
theorem confGossipState_map_toFinset (calls : List (Sym2 V)) :
    confGossipState (calls.map Sym2.toFinset) = gossipState calls := by
  induction calls using List.reverseRecOn with
  | nil => rfl
  | append_singleton calls e ih =>
    simp [confGossipState_concat, gossipState_concat, ih]

/-- Converting a two-person call schedule `calls: List (Sym2 V)` to a conference-call schedule
via `Sym2.toFinset` preserves the total gossip knowledge
. -/
@[simp, grind =]
theorem confTotalGossip_map_toFinset [Fintype V] (calls : List (Sym2 V)) :
    confTotalGossip (calls.map Sym2.toFinset) = totalGossip calls := by
  simp [confTotalGossip, totalGossip]

/-- A $k$-person conference call `c` is greedy from `state` if `c.card = k` and `c` maximizes the
resulting total gossip knowledge among all $k$-element subsets `c'`
. -/
def IsGreedyConfStep [Fintype V] (k : ℕ) (state : V → Finset V) (c : Finset V) : Prop :=
  c.card = k ∧
    ∀ c' : Finset V, c'.card = k →
      (∑ v : V, (confGossipStep state c' v).card) ≤ ∑ v : V, (confGossipStep state c v).card

lemma isGreedyConfStep_def [Fintype V] (k : ℕ) (state : V → Finset V) (c : Finset V) :
    IsGreedyConfStep k state c =
      (c.card = k ∧
        ∀ c' : Finset V, c'.card = k →
          (∑ v : V, (confGossipStep state c' v).card) ≤
            ∑ v : V, (confGossipStep state c v).card) := by rfl

lemma isGreedyConfStep_iff [Fintype V] (k : ℕ) (state : V → Finset V) (c : Finset V) :
    IsGreedyConfStep k state c ↔
      c.card = k ∧
        ∀ c' : Finset V, c'.card = k →
          (∑ v : V, (confGossipStep state c' v).card) ≤
            ∑ v : V, (confGossipStep state c v).card := by rfl

/-- A conference-call schedule `calls` is a $k$-uniform greedy call sequence if each call `calls[t]`
maximizes the new gossip overheard from the state `confGossipState (calls.take t)`
. -/
def IsGreedyConfCallSeq [Fintype V] (k : ℕ) (calls : List (Finset V)) : Prop :=
  ∀ t : Fin calls.length, IsGreedyConfStep k (confGossipState (calls.take t)) calls[t]

lemma isGreedyConfCallSeq_def [Fintype V] (k : ℕ) (calls : List (Finset V)) :
    IsGreedyConfCallSeq k calls =
      ∀ t : Fin calls.length,
        IsGreedyConfStep k (confGossipState (calls.take t)) calls[t] := by rfl

lemma isGreedyConfCallSeq_iff [Fintype V] (k : ℕ) (calls : List (Finset V)) :
    IsGreedyConfCallSeq k calls ↔
      ∀ t : Fin calls.length,
        IsGreedyConfStep k (confGossipState (calls.take t)) calls[t] := by rfl

lemma isGreedyConfCallSeq_nil [Fintype V] (k : ℕ) :
    IsGreedyConfCallSeq k ([] : List (Finset V)) := fun t ↦ Fin.elim0 t

lemma IsGreedyConfCallSeq.isUniformCallSeq [Fintype V] {k : ℕ} {calls : List (Finset V)}
    (h : IsGreedyConfCallSeq k calls) :
    IsUniformCallSeq k calls := by
  intro c hc
  rcases List.getElem_of_mem hc with ⟨i, hi, rfl⟩
  exact (h ⟨i, hi⟩).1

/-- For any finite vertex set `V` with `k ≤ Fintype.card V` and any gossip state, there exists a
greedy $k$-person conference call from `state`. -/
theorem exists_isGreedyConfStep [Fintype V] {k : ℕ} (hk : k ≤ Fintype.card V)
    (state : V → Finset V) :
    ∃ c : Finset V, IsGreedyConfStep k state c := by
  let S : Finset (Finset V) := (Finset.univ : Finset V).powersetCard k
  have hS : S.Nonempty := by
    rcases Finset.exists_subset_card_eq (by simpa using hk : k ≤ (Finset.univ : Finset V).card)
      with ⟨c, _, hc⟩
    exact ⟨c, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ c, hc⟩⟩
  rcases Finset.exists_max_image S (fun c ↦ ∑ v : V, (confGossipStep state c v).card) hS with
    ⟨c, hcS, hcmax⟩
  refine ⟨c, (Finset.mem_powersetCard.mp hcS).2, fun c' hc' ↦ ?_⟩
  exact hcmax c' (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ c', hc'⟩)

/-- For any finite vertex set `V` with `k ≤ Fintype.card V` and any length `m`, there exists a
greedy $k$-uniform conference-call sequence of length `m`
. -/
theorem exists_isGreedyConfCallSeq [Fintype V] {k : ℕ} (hk : k ≤ Fintype.card V) (m : ℕ) :
    ∃ greedy : List (Finset V), greedy.length = m ∧ IsGreedyConfCallSeq k greedy := by
  induction m with
  | zero => exact ⟨[], rfl, isGreedyConfCallSeq_nil k⟩
  | succ m ih =>
    rcases ih with ⟨prev, hlen, hgreedy⟩
    rcases exists_isGreedyConfStep hk (confGossipState prev) with ⟨c, hc⟩
    refine ⟨prev ++ [c], by simp [hlen], ?_⟩
    intro t
    have hlt : (t : ℕ) < prev.length + 1 := by simpa using t.isLt
    by_cases ht : (t : ℕ) < prev.length
    · have htake : (prev ++ [c]).take (t : ℕ) = prev.take (t : ℕ) :=
        List.take_append_of_le_length (le_of_lt ht)
      have hget : (prev ++ [c])[t] = prev[t] := by
        change (prev ++ [c])[(t : ℕ)] = prev[(t : ℕ)]
        exact List.getElem_append_left ht
      rw [htake, hget]
      exact hgreedy ⟨(t : ℕ), ht⟩
    · have heq : (t : ℕ) = prev.length := by omega
      have htake : (prev ++ [c]).take (t : ℕ) = prev := by
        rw [heq, List.take_append_of_le_length (le_refl _), List.take_of_length_le (le_refl _)]
      have hget : (prev ++ [c])[t] = c := by
        change (prev ++ [c])[(t : ℕ)] = c
        simp [heq]
      rw [htake, hget]
      exact hc

/-- Whether all $n$ participants can learn all $n$ items of gossip (reaching total knowledge $n^2$)
in $m$ conference calls of $k$ people. -/
def CanCompleteConfGossipIn (n k m : ℕ) : Prop :=
  ∃ calls : List (Finset (Fin n)),
    calls.length = m ∧ IsUniformCallSeq k calls ∧ confTotalGossip calls = n ^ 2

lemma canCompleteConfGossipIn_def (n k m : ℕ) :
    CanCompleteConfGossipIn n k m =
      ∃ calls : List (Finset (Fin n)),
        calls.length = m ∧ IsUniformCallSeq k calls ∧ confTotalGossip calls = n ^ 2 := by rfl

lemma canCompleteConfGossipIn_iff (n k m : ℕ) :
    CanCompleteConfGossipIn n k m ↔
      ∃ calls : List (Finset (Fin n)),
        calls.length = m ∧ IsUniformCallSeq k calls ∧ confTotalGossip calls = n ^ 2 := by rfl

/-- Parameterized $(n, k, m)$ instance of the **Conference-Call Greedy Gossiping Conjecture**
(Kada Williams, *Greedy Gossiping*, 2025, Conjecture 8;
 ): when $n$ dons gossip in conference calls of $k$ people
($2 \le k \le n$) and $m$ is a fixed number of calls strictly less than the minimal number of
calls needed for all $n$ dons to know all the gossip
($\neg \text{CanCompleteConfGossipIn } n\;k\;m$),
every $k$-uniform greedy conference-call sequence of length $m$ achieves the maximum total gossip
knowledge among all $k$-uniform conference-call sequences of length $m$. -/
def ConferenceGreedyGossipConjectureAt (n k m : ℕ) : Prop :=
  2 ≤ k → k ≤ n → ¬ CanCompleteConfGossipIn n k m →
    ∀ greedy : List (Finset (Fin n)),
      greedy.length = m → IsGreedyConfCallSeq k greedy →
        ∀ calls : List (Finset (Fin n)),
          calls.length = m → IsUniformCallSeq k calls →
            confTotalGossip calls ≤ confTotalGossip greedy

lemma conferenceGreedyGossipConjectureAt_def (n k m : ℕ) :
    ConferenceGreedyGossipConjectureAt n k m =
      (2 ≤ k → k ≤ n → ¬ CanCompleteConfGossipIn n k m →
        ∀ greedy : List (Finset (Fin n)),
          greedy.length = m → IsGreedyConfCallSeq k greedy →
            ∀ calls : List (Finset (Fin n)),
              calls.length = m → IsUniformCallSeq k calls →
                confTotalGossip calls ≤ confTotalGossip greedy) := by rfl

lemma conferenceGreedyGossipConjectureAt_iff (n k m : ℕ) :
    ConferenceGreedyGossipConjectureAt n k m ↔
      (2 ≤ k → k ≤ n → ¬ CanCompleteConfGossipIn n k m →
        ∀ greedy : List (Finset (Fin n)),
          greedy.length = m → IsGreedyConfCallSeq k greedy →
            ∀ calls : List (Finset (Fin n)),
              calls.length = m → IsUniformCallSeq k calls →
                confTotalGossip calls ≤ confTotalGossip greedy) := by rfl

/-- The **Conference-Call Greedy Gossiping Conjecture** (Kada Williams, *Greedy Gossiping*, 2025,
Conjecture 8; ): for all $n, k, m \in \mathbb{N}$ with
$2 \le k \le n$ and $m$ strictly less than the minimal number of $k$-person calls required for
complete gossiping, every greedy conference-call sequence of length $m$ achieves the maximum total
gossip knowledge after $m$ calls. -/
def ConferenceGreedyGossipConjecture : Prop :=
  ∀ n k m : ℕ, ConferenceGreedyGossipConjectureAt n k m

lemma conferenceGreedyGossipConjecture_def :
    ConferenceGreedyGossipConjecture =
      ∀ n k m : ℕ, ConferenceGreedyGossipConjectureAt n k m := by rfl

lemma conferenceGreedyGossipConjecture_iff :
    ConferenceGreedyGossipConjecture ↔
      ∀ n k m : ℕ, ConferenceGreedyGossipConjectureAt n k m := by rfl

/-- Conditional instantiation of `SimpleGraph.ConferenceGreedyGossipConjecture` at $(n, k, m)$. -/
theorem ConferenceGreedyGossipConjecture.at_params
    (h : ConferenceGreedyGossipConjecture) (n k m : ℕ) :
    ConferenceGreedyGossipConjectureAt n k m :=
  h n k m

/-- Unconditional base case $m = 0$ of the Conference-Call Greedy Gossiping Conjecture
. -/
theorem conferenceGreedyGossipConjectureAt_zero (n k : ℕ) :
    ConferenceGreedyGossipConjectureAt n k 0 := by
  intro _ _ _ greedy hglen _ calls hclen _
  rw [List.length_eq_zero_iff.mp hglen, List.length_eq_zero_iff.mp hclen]

private lemma sum_card_confGossipStep_init [Fintype V] (c : Finset V) :
    (∑ v : V, (confGossipStep (fun u : V ↦ ({u} : Finset V)) c v).card) =
      c.card * c.card + (Fintype.card V - c.card) := by
  have hbiUnion : c.biUnion (fun u : V ↦ ({u} : Finset V)) = c := by
    ext x
    simp
  simp only [confGossipStep, hbiUnion]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· ∈ c))]
  have h1 : (Finset.univ.filter (· ∈ c)) = c := by
    ext x
    simp
  have h2 : (Finset.univ.filter (· ∉ c)) = Finset.univ \ c := by
    ext x
    simp
  rw [h1, h2]
  have hsum1 : (∑ v ∈ c, (if v ∈ c then c else {v}).card) = c.card * c.card := by
    have hcongr : ∀ v ∈ c, (if v ∈ c then c else {v}).card = c.card := by
      intro v hv
      simp [hv]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  have hsum2 : (∑ v ∈ Finset.univ \ c, (if v ∈ c then c else {v}).card) =
      Fintype.card V - c.card := by
    have hcongr : ∀ v ∈ Finset.univ \ c, (if v ∈ c then c else {v}).card = 1 := by
      intro v hv
      rw [mem_sdiff] at hv
      simp [hv.2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_one,
      card_sdiff_of_subset (subset_univ c), card_univ]
  rw [hsum1, hsum2]

/-- Unconditional base case $m = 1$ of the Conference-Call Greedy Gossiping Conjecture: in the
first call, every $k$-person conference call achieves the same total knowledge $k^2 + (n - k)$, so
every greedy 1-call schedule is optimal. -/
theorem conferenceGreedyGossipConjectureAt_one (n k : ℕ) :
    ConferenceGreedyGossipConjectureAt n k 1 := by
  intro _ _ _ greedy hglen hgreedy calls hclen hunif
  rcases List.length_eq_one_iff.mp hglen with ⟨c₀, rfl⟩
  rcases List.length_eq_one_iff.mp hclen with ⟨c, rfl⟩
  have hc₀ : c₀.card = k := hgreedy.isUniformCallSeq c₀ (by simp)
  have hc : c.card = k := hunif c (by simp)
  simp only [confTotalGossip_def, confGossipState_def, List.foldl_cons, List.foldl_nil]
  rw [sum_card_confGossipStep_init, sum_card_confGossipStep_init, hc₀, hc]

end ConferenceGossip

end SimpleGraph
