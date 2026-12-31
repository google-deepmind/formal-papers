/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Relation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Functional Digraphs, Switch Graphs, and Switching Flows

This module develops the combinatorial theory of finite out-degree-at-most-one (*functional*)
directed graphs and applies it to the **switch graphs** and **switching flows** of Dohrau,
Gärtner, Kohler, Matoušek, and Welzl (2017) and Gärtner, Hansen, Hubáček, Král, Mosaad, and
Slívová (2018), proved completely under standard Lean axioms.

A switch graph `G : PaperLib.SwitchGraph V` assigns two outgoing transitions `s0, s1 : V → V` to
each vertex `v : V`. A token traverses `G` deterministically by keeping a local switch bit
`q v : Bool` at every vertex, following `s0 v` when `q v = false` and `s1 v` when `q v = true`,
and flipping `q v` upon each departure. Edge-traversal counts up to time `t` form an integer-flow
and parity-constrained *switching flow* (`IsSwitchingFlow`), and a switching flow arises from a
(necessarily unique) run prefix if and only if its functional *last-used-edge* graph is either
acyclic or contains a unique directed cycle passing through the current vertex
(`existsUnique_runProfile_eq_iff`). Combining this characterization with a state-space pigeonhole
bound (`|V| · 2^{|V|} ≤ 2^{2|V|}`) yields short run-like switching-flow witnesses for both
termination at a dead end and non-termination.

## Main definitions

* `PaperLib.FuncDigraph.Step`, `PaperLib.FuncDigraph.iter`, `PaperLib.FuncDigraph.OnCycle`,
  `PaperLib.FuncDigraph.IsAcyclic`, `PaperLib.FuncDigraph.IsSimpleCycle`,
  `PaperLib.FuncDigraph.HasUniqueCycleThrough`, `PaperLib.FuncDigraph.IsLueValid`: edge relation,
  iterated walks, cycles, acyclicity, and the at-most-one-cycle-through-`d` condition on any
  out-degree-`≤ 1` graph `next : V → Option V`.
* `PaperLib.SwitchGraph`: a switch graph `(s0, s1)` on a vertex type `V`.
* `PaperLib.SwitchGraph.step`, `PaperLib.SwitchGraph.run`, `PaperLib.SwitchGraph.TerminatesAt`,
  `PaperLib.SwitchGraph.Terminates`, `PaperLib.SwitchGraph.terminationTime`,
  `PaperLib.SwitchGraph.Hits`, `PaperLib.SwitchGraph.deadEnds`: deterministic switching dynamics.
* `PaperLib.SwitchGraph.IsSwitchingFlow`, `PaperLib.SwitchGraph.runProfile`,
  `PaperLib.SwitchGraph.IsRunLike`, `PaperLib.SwitchGraph.lueNext`,
  `PaperLib.SwitchGraph.lueEdges`: switching flows, run profiles, and last-used-edge graphs.
* `PaperLib.SwitchGraph.witnessPoly`: the linear polynomial `2 X` bounding binary lengths of
  switching-flow witnesses.

## Main results

* `PaperLib.FuncDigraph.isLueValid_update_some`, `PaperLib.FuncDigraph.isLueValid_update_pred`,
  `PaperLib.FuncDigraph.existsUnique_cycle_pred`,
  `PaperLib.FuncDigraph.hasUniqueCycleThrough_iff_simpleCycle`: cycle-update and
  unique-predecessor laws for out-degree-`≤ 1` digraphs.
* `PaperLib.SwitchGraph.runProfile_isSwitchingFlow`: every run profile is a switching flow.
* `PaperLib.SwitchGraph.existsUnique_runProfile_eq_iff`: Gärtner et al. last-used-edge
  characterization of run-like switching flows.
* `PaperLib.SwitchGraph.lastUsedEdge_spec`: Gärtner et al. unique last-used-edge recovery for
  non-empty run profiles.
* `PaperLib.SwitchGraph.terminatesAt_iff_exists_bounded_runLike`,
  `PaperLib.SwitchGraph.not_terminates_iff_exists_overflow_runLike`: Dohrau–Gärtner polynomially
  bit-bounded run-like switching-flow characterizations of termination and non-termination.

## References

* J. Dohrau, B. Gärtner, M. Kohler, J. Matoušek, and E. Welzl, *ARRIVAL: A zero-player graph game
  in NP ∩ coNP*, in *A Journey Through Discrete Mathematics: A Tribute to Jiří Matoušek*,
  Springer, 2017, 367–374, doi:10.1007/978-3-319-44479-6_14.
* B. Gärtner, T. D. Hansen, P. Hubáček, K. Král, H. Mosaad, and V. Slívová, *ARRIVAL: Next Stop in
  CLS*, in 45th International Colloquium on Automata, Languages, and Programming (ICALP 2018),
  LIPIcs 107, 60:1–60:13, doi:10.4230/LIPIcs.ICALP.2018.60.
* Thomas Webster, *The Recursive Arrival Problem*, arXiv:2310.01004 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib

universe u

/-! ### 1. Functional (Out-Degree at Most One) Digraphs -/

namespace FuncDigraph

section General

variable {V : Type u}

/-- Directed edge relation of a functional (out-degree-`≤ 1`) digraph `next : V → Option V`. -/
@[expose]
def Step (next : V → Option V) (u v : V) : Prop :=
  next u = some v

/-- Iterated walk in a functional digraph: `iter next k u = some v` iff the unique directed walk
of length `k` starting at `u` stays defined and ends at `v`. -/
@[expose]
def iter (next : V → Option V) : ℕ → V → Option V
  | 0, u => some u
  | k + 1, u => (iter next k u).bind next

@[simp]
theorem iter_zero (next : V → Option V) (u : V) : iter next 0 u = some u :=
  rfl

@[simp]
theorem iter_succ (next : V → Option V) (k : ℕ) (u : V) :
    iter next (k + 1) u = (iter next k u).bind next :=
  rfl

/-- Addition law for functional-digraph iteration. -/
theorem iter_add (next : V → Option V) (m k : ℕ) (u : V) :
    iter next (m + k) u = (iter next m u).bind (iter next k) := by
  induction k with
  | zero => cases iter next m u <;> rfl
  | succ k ih =>
    rw [← Nat.add_assoc, iter_succ, ih]
    cases iter next m u <;> rfl

/-- One step followed by `k` steps equals `k + 1` steps. -/
theorem iter_succ' (next : V → Option V) (k : ℕ) (u : V) :
    iter next (k + 1) u = (next u).bind (iter next k) := by
  simpa only [Nat.one_add, iter_succ, iter_zero, Option.bind_some] using iter_add next 1 k u

/-- Reflexive-transitive reachability in `Step next` corresponds to `iter next k u = some v`. -/
theorem reflTransGen_iff_exists_iter {next : V → Option V} {u v : V} :
    Relation.ReflTransGen (Step next) u v ↔ ∃ k : ℕ, iter next k u = some v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail a b _ hab ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, by simp only [iter_succ, hk, Option.bind_some]; exact hab⟩
  · rintro ⟨k, hk⟩
    induction k generalizing v with
    | zero =>
      simp only [iter_zero, Option.some.injEq] at hk
      exact hk ▸ .refl
    | succ k ih =>
      simp only [iter_succ, Option.bind_eq_some_iff] at hk
      obtain ⟨a, ha, hab⟩ := hk
      exact (ih ha).tail hab

/-- Positive-length reachability in `Step next` corresponds to `iter next k u = some v` with
`1 ≤ k`. -/
theorem transGen_iff_exists_iter {next : V → Option V} {u v : V} :
    Relation.TransGen (Step next) u v ↔ ∃ k : ℕ, 1 ≤ k ∧ iter next k u = some v := by
  constructor
  · intro h
    induction h with
    | single huv => exact ⟨1, le_rfl, huv⟩
    | @tail a b _ hab ih =>
      obtain ⟨k, hk1, hka⟩ := ih
      exact ⟨k + 1, by omega, by rw [iter_succ, hka, Option.bind_some]; exact hab⟩
  · rintro ⟨k, hk, hiter⟩
    induction k generalizing v with
    | zero => omega
    | succ k ih =>
      rw [iter_succ, Option.bind_eq_some_iff] at hiter
      obtain ⟨a, hua, hav⟩ := hiter
      rcases k with _ | k
      · simp only [iter_zero, Option.some.injEq] at hua
        exact .single (hua ▸ hav)
      · exact (ih (by omega) hua).tail hav

/-- If `iter next m d = some d`, then iterating `next` from `d` is periodic with period `m`. -/
theorem iter_mod_of_period {next : V → Option V} {d : V} {m : ℕ}
    (hm : iter next m d = some d) (k : ℕ) :
    iter next k d = iter next (k % m) d := by
  have hmul : ∀ q : ℕ, iter next (m * q) d = some d := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, iter_add, ih, Option.bind_some, hm]
  conv_lhs => rw [← Nat.div_add_mod k m]
  rw [iter_add, hmul (k / m), Option.bind_some]

/-- Vertex `v` lies on a directed cycle of `next` (`v →⁺ v`). -/
@[expose] def OnCycle (next : V → Option V) (v : V) : Prop := Relation.TransGen (Step next) v v

/-- The functional digraph `next` is acyclic (contains no directed cycle). -/
@[expose] def IsAcyclic (next : V → Option V) : Prop := ∀ v, ¬OnCycle next v

/-- The functional digraph `next` has a unique directed cycle, and `d` lies on that cycle. -/
@[expose] def HasUniqueCycleThrough (next : V → Option V) (d : V) : Prop :=
  OnCycle next d ∧ ∀ v, OnCycle next v → Relation.ReflTransGen (Step next) d v

/-- Last-used-edge validity at `d`: `next` is acyclic or has a unique cycle containing `d`. -/
@[expose] def IsLueValid (next : V → Option V) (d : V) : Prop :=
  IsAcyclic next ∨ HasUniqueCycleThrough next d

/-- Acyclicity and having a unique cycle through `d` are mutually exclusive. -/
theorem not_isAcyclic_and_hasUniqueCycleThrough (next : V → Option V) (d : V) :
    ¬(IsAcyclic next ∧ HasUniqueCycleThrough next d) :=
  fun ⟨hac, hcd, _⟩ => hac d hcd

/-- On a cycle containing `d`, every vertex reachable from `d` reaches `d` back and itself lies on
the cycle. -/
theorem reaches_back_of_onCycle {next : V → Option V} {d v : V}
    (hd : OnCycle next d) (hdv : Relation.ReflTransGen (Step next) d v) :
    Relation.ReflTransGen (Step next) v d ∧ OnCycle next v := by
  obtain ⟨m, hm1, hmd⟩ := transGen_iff_exists_iter.mp hd
  obtain ⟨k, hkd⟩ := reflTransGen_iff_exists_iter.mp hdv
  have hmod := (iter_mod_of_period hmd k).symm.trans hkd
  have hlt : k % m < m := Nat.mod_lt k (by omega)
  have hback : iter next (m - k % m) v = some d := by
    have := iter_add next (k % m) (m - k % m) d
    rw [Nat.add_sub_cancel' hlt.le, hmd, hmod, Option.bind_some] at this
    exact this.symm
  have hcyc : iter next m v = some v := by
    rw [show m = (m - k % m) + k % m by omega, iter_add, hback, Option.bind_some, hmod]
  exact ⟨reflTransGen_iff_exists_iter.mpr ⟨m - k % m, hback⟩,
    transGen_iff_exists_iter.mpr ⟨m, hm1, hcyc⟩⟩

/-- A nonempty subset `C : Set V` is a *simple directed cycle* of `next` if every pair of vertices
in `C` is connected by a positive-length directed walk in `next` (which forces `C` to be closed
under `next` and minimal). -/
@[expose] def IsSimpleCycle (next : V → Option V) (C : Set V) : Prop :=
  C.Nonempty ∧ (∀ u ∈ C, ∀ v, Step next u v → v ∈ C) ∧
    ∀ u ∈ C, ∀ v ∈ C, Relation.TransGen (Step next) u v

/-- The simple cycle generated by a cycle vertex `d` is the set of vertices reachable from `d`. -/
theorem isSimpleCycle_reachable_of_onCycle {next : V → Option V} {d : V} (hd : OnCycle next d) :
    IsSimpleCycle next {v | Relation.ReflTransGen (Step next) d v} := by
  refine ⟨⟨d, .refl⟩, fun u hu v huv => hu.tail huv, fun u hu v hv => ?_⟩
  obtain ⟨hud, hcu⟩ := reaches_back_of_onCycle hd hu
  have huv : Relation.ReflTransGen (Step next) u v := hud.trans hv
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp huv with rfl | hpos
  · exact hcu
  · exact hpos

/-- Every simple cycle containing `d` equals `{v | Relation.ReflTransGen (Step next) d v}`. -/
theorem eq_reachable_of_isSimpleCycle {next : V → Option V} {C : Set V} {d : V}
    (hC : IsSimpleCycle next C) (hd : d ∈ C) :
    C = {v | Relation.ReflTransGen (Step next) d v} := by
  ext v
  refine ⟨fun hv => (hC.2.2 d hd v hv).to_reflTransGen, fun hdv => ?_⟩
  induction hdv with
  | refl => exact hd
  | @tail a b _ hab ih => exact hC.2.1 a ih b hab

/-- `IsAcyclic next` holds iff `next` has no simple directed cycle. -/
theorem isAcyclic_iff_no_simpleCycle {next : V → Option V} :
    IsAcyclic next ↔ ∀ C, ¬IsSimpleCycle next C :=
  ⟨fun hac _ ⟨⟨v, hv⟩, _, htr⟩ => hac v (htr v hv v hv),
   fun hno _ hv => hno _ (isSimpleCycle_reachable_of_onCycle hv)⟩

/-- `HasUniqueCycleThrough next d` holds iff `next` contains a unique simple directed cycle and `d`
lies on that cycle. -/
theorem hasUniqueCycleThrough_iff_simpleCycle {next : V → Option V} {d : V} :
    HasUniqueCycleThrough next d ↔
      ∃ C, IsSimpleCycle next C ∧ d ∈ C ∧ ∀ C', IsSimpleCycle next C' → C' = C := by
  constructor
  · rintro ⟨hd, hall⟩
    refine ⟨{v | Relation.ReflTransGen (Step next) d v},
      isSimpleCycle_reachable_of_onCycle hd, .refl, fun C' hC' => ?_⟩
    obtain ⟨v, hv⟩ := hC'.1
    have hdv : Relation.ReflTransGen (Step next) d v := hall v (hC'.2.2 v hv v hv)
    have hdC' : d ∈ C' := by
      have hvd := (reaches_back_of_onCycle hd hdv).1
      rw [eq_reachable_of_isSimpleCycle hC' hv]
      exact hvd
    exact eq_reachable_of_isSimpleCycle hC' hdC'
  · rintro ⟨C, hC, hdC, huniq⟩
    refine ⟨hC.2.2 d hdC d hdC, fun v hv => ?_⟩
    have hCv := huniq _ (isSimpleCycle_reachable_of_onCycle hv)
    have hvC : v ∈ C := hCv ▸ Relation.ReflTransGen.refl
    exact (hC.2.2 d hdC v hvC).to_reflTransGen

/-- **Unique predecessor on a cycle:** every vertex `d` on a cycle of `next` has a unique incoming
edge `u → d` with `u` also on a cycle. -/
theorem existsUnique_cycle_pred {next : V → Option V} {d : V} (hd : OnCycle next d) :
    ∃! u : V, OnCycle next u ∧ Step next u d := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ iter next m d = some d := transGen_iff_exists_iter.mp hd
  let m := Nat.find hex
  have hm_spec : 1 ≤ m ∧ iter next m d = some d := Nat.find_spec hex
  have hm_min : ∀ k : ℕ, 1 ≤ k → iter next k d = some d → m ≤ k :=
    fun k hk1 hkd => Nat.find_min' hex ⟨hk1, hkd⟩
  have hpred : (iter next (m - 1) d).bind next = some d := by
    rw [← iter_succ, show m - 1 + 1 = m by omega, hm_spec.2]
  obtain ⟨u, hdu, hud⟩ := Option.bind_eq_some_iff.mp hpred
  have hu_cyc : OnCycle next u :=
    (reaches_back_of_onCycle hd (reflTransGen_iff_exists_iter.mpr ⟨m - 1, hdu⟩)).2
  refine ⟨u, ⟨hu_cyc, hud⟩, fun u' ⟨hu'_cyc, hu'd⟩ => ?_⟩
  obtain ⟨k, hku'⟩ := reflTransGen_iff_exists_iter.mp
    (reaches_back_of_onCycle hu'_cyc (Relation.ReflTransGen.single hu'd)).1
  have hr_u' : iter next (k % m) d = some u' :=
    (iter_mod_of_period hm_spec.2 k).symm.trans hku'
  have hr_lt : k % m < m := Nat.mod_lt k (by omega)
  have hr1 : iter next (k % m + 1) d = some d := by
    rw [iter_succ, hr_u', Option.bind_some]; exact hu'd
  have hge : m ≤ k % m + 1 := hm_min (k % m + 1) (by omega) hr1
  have hreq : k % m = m - 1 := by omega
  rw [hreq, hdu] at hr_u'
  exact Option.some_injective V hr_u'.symm

/-- **Pigeonhole cycle existence:** in a finite functional digraph, if every vertex reachable from
`u₀` has a defined outgoing edge, then `u₀` reaches a cycle vertex. -/
theorem exists_onCycle_of_closed [Finite V] {next : V → Option V} {u₀ : V}
    (hclosed : ∀ w, Relation.ReflTransGen (Step next) u₀ w → (next w).isSome = true) :
    ∃ c, Relation.ReflTransGen (Step next) u₀ c ∧ OnCycle next c := by
  have htot : ∀ k : ℕ, ∃ w, iter next k u₀ = some w := by
    intro k
    induction k with
    | zero => exact ⟨u₀, rfl⟩
    | succ k ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp
        (hclosed w (reflTransGen_iff_exists_iter.mpr ⟨k, hw⟩))
      exact ⟨w', by rw [iter_succ, hw, Option.bind_some, hw']⟩
  choose seq hseq using htot
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (by omega)
  refine ⟨seq i, reflTransGen_iff_exists_iter.mpr ⟨i, hseq i⟩,
    transGen_iff_exists_iter.mpr ⟨j - i, by omega, ?_⟩⟩
  have hadd := iter_add next i (j - i) u₀
  rw [Nat.add_sub_cancel' hlt.le, hseq j, hseq i, Option.bind_some, ← heq] at hadd
  exact hadd.symm

/-- If a walk in `Function.update next u opt` avoids departing from `u`, it lifts to `next`. -/
private theorem iter_eq_of_forall_ne [DecidableEq V] {next : V → Option V} {u : V}
    {opt : Option V} :
    ∀ {k : ℕ} {a b : V}, iter (Function.update next u opt) k a = some b →
      (∀ r < k, iter (Function.update next u opt) r a ≠ some u) →
      iter next k a = some b
  | 0, a, b, h, _ => h
  | k + 1, a, b, h, hne => by
    rw [iter_succ, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, hcb⟩ := h
    have hcu : c ≠ u := fun hcu => hne k (by omega) (hcu ▸ hc)
    rw [Function.update_of_ne hcu] at hcb
    rw [iter_succ, iter_eq_of_forall_ne hc (fun r hr => hne r (by omega)),
      Option.bind_some, hcb]

/-- Deleting the outgoing edge of `u` from an `IsLueValid next u` graph leaves it acyclic. -/
theorem isAcyclic_update_none [DecidableEq V] {next : V → Option V} {u : V}
    (h : IsLueValid next u) : IsAcyclic (Function.update next u none) := by
  intro v hv
  obtain ⟨k, hk1, hkv⟩ := transGen_iff_exists_iter.mp hv
  have hne : ∀ r < k, iter (Function.update next u none) r v ≠ some u := by
    intro r hr hru
    have hadd := iter_add (Function.update next u none) r (k - r) v
    rw [Nat.add_sub_cancel' hr.le, hkv, hru, Option.bind_some] at hadd
    obtain ⟨t, ht⟩ : ∃ t, k - r = t + 1 := ⟨k - r - 1, by omega⟩
    rw [ht, iter_succ', Function.update_self, Option.bind_none] at hadd
    cases hadd
  have hv_orig : OnCycle next v :=
    transGen_iff_exists_iter.mpr ⟨k, hk1, iter_eq_of_forall_ne hkv hne⟩
  rcases h with hac | ⟨hcu, hall⟩
  · exact hac v hv_orig
  · obtain ⟨m, hvu⟩ :=
    reflTransGen_iff_exists_iter.mp (reaches_back_of_onCycle hcu (hall v hv_orig)).1
    have hmod_ne : iter (Function.update next u none) (m % k) v ≠ some u :=
      hne (m % k) (Nat.mod_lt m (by omega))
    have hmod_orig : iter next (m % k) v = iter (Function.update next u none) (m % k) v := by
      cases hz : iter (Function.update next u none) (m % k) v with
      | none =>
        have hadd := iter_add (Function.update next u none) (m % k) (k - m % k) v
        have hlt : m % k < k := Nat.mod_lt m (by omega)
        rw [Nat.add_sub_cancel' hlt.le, hkv, hz, Option.bind_none] at hadd
        cases hadd
      | some x =>
        exact iter_eq_of_forall_ne hz fun r hr => hne r (hr.trans (Nat.mod_lt m (by omega)))
    have hkv_orig : iter next k v = some v := iter_eq_of_forall_ne hkv hne
    have hmu : iter next (m % k) v = some u := (iter_mod_of_period hkv_orig m).symm.trans hvu
    exact hmod_ne (hmod_orig.symm.trans hmu)

/-- Setting a single edge `u → w` in an acyclic functional graph produces a graph valid at both `u`
and `w`: any cycle created must traverse `u → w`. -/
theorem isLueValid_update_some_of_isAcyclic [DecidableEq V] {next : V → Option V} {u w : V}
    (hac : IsAcyclic (Function.update next u none)) :
    IsLueValid (Function.update next u (some w)) u ∧
      IsLueValid (Function.update next u (some w)) w := by
  let next' := Function.update next u (some w)
  by_cases hex : ∃ v, OnCycle next' v
  · have hpass : ∀ v, OnCycle next' v →
        Relation.ReflTransGen (Step next') v u ∧ Relation.ReflTransGen (Step next') w v := by
      intro v hv
      obtain ⟨k, hk1, hkv⟩ := transGen_iff_exists_iter.mp hv
      by_cases hhit : ∃ r < k, iter next' r v = some u
      · obtain ⟨r, hr, hru⟩ := hhit
        have hvu : Relation.ReflTransGen (Step next') v u :=
          reflTransGen_iff_exists_iter.mpr ⟨r, hru⟩
        have hadd := iter_add next' r (k - r) v
        rw [Nat.add_sub_cancel' hr.le, hkv, hru, Option.bind_some] at hadd
        obtain ⟨t, ht⟩ : ∃ t, k - r = t + 1 := ⟨k - r - 1, by omega⟩
        rw [ht, iter_succ', show next' u = some w from Function.update_self u (some w) next,
          Option.bind_some] at hadd
        exact ⟨hvu, reflTransGen_iff_exists_iter.mpr ⟨t, hadd.symm⟩⟩
      · exfalso
        push Not at hhit
        have heq : next' = Function.update (Function.update next u none) u (some w) := by
          simp only [next', Function.update_idem]
        rw [heq] at hkv hhit
        exact hac v (transGen_iff_exists_iter.mpr ⟨k, hk1, iter_eq_of_forall_ne hkv hhit⟩)
    obtain ⟨v₀, hv₀⟩ := hex
    obtain ⟨hv₀u, hwv₀⟩ := hpass v₀ hv₀
    have huw : Step next' u w := by simp only [Step, next', Function.update_self]
    have hwu : Relation.ReflTransGen (Step next') w u := hwv₀.trans hv₀u
    have hcu : OnCycle next' u := Relation.TransGen.head' huw hwu
    have hcw : OnCycle next' w := Relation.TransGen.tail' hwu huw
    exact ⟨.inr ⟨hcu, fun v hv => (Relation.ReflTransGen.single huw).trans (hpass v hv).2⟩,
      .inr ⟨hcw, fun v hv => (hpass v hv).2⟩⟩
  · push Not at hex
    exact ⟨.inl hex, .inl hex⟩

/-- **Forward edge update:** advancing from `u` along `u → w` transfers `IsLueValid` from `u` to
`w`. -/
theorem isLueValid_update_some [DecidableEq V] {next : V → Option V} {u w : V}
    (h : IsLueValid next u) : IsLueValid (Function.update next u (some w)) w :=
  (isLueValid_update_some_of_isAcyclic (isAcyclic_update_none h)).2

/-- **Backward edge update:** reversing a step `u → d` (where `u` is on the cycle whenever `d` is)
and restoring any previous outgoing choice `opt` at `u` transfers `IsLueValid` from `d` to `u`. -/
theorem isLueValid_update_pred [DecidableEq V] {next : V → Option V} {u d : V}
    (h : IsLueValid next d) (hcyc : OnCycle next d → OnCycle next u) (opt : Option V) :
    IsLueValid (Function.update next u opt) u := by
  have hu : IsLueValid next u := by
    rcases h with hac | ⟨hcd, hall⟩
    · exact .inl hac
    · have hcu := hcyc hcd
      have hud := (reaches_back_of_onCycle hcd (hall u hcu)).1
      exact .inr ⟨hcu, fun v hv => hud.trans (hall v hv)⟩
  have hac := isAcyclic_update_none hu
  cases opt with
  | none => exact .inl hac
  | some w => exact (isLueValid_update_some_of_isAcyclic hac).1

end General

section FiniteDecidable

variable {V : Type u} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- In a finite functional digraph, `Relation.ReflTransGen (Step next) u v` holds iff
`iter next k u = some v` for some `k < Fintype.card V + 1`. -/
theorem reflTransGen_iff_bounded {next : V → Option V} {u v : V} :
    Relation.ReflTransGen (Step next) u v ↔
      ∃ k ∈ Finset.range (Fintype.card V + 1), iter next k u = some v := by
  refine ⟨fun huv => ?_, fun ⟨k, _, hk⟩ => reflTransGen_iff_exists_iter.mpr ⟨k, hk⟩⟩
  classical
  have hex := reflTransGen_iff_exists_iter.mp huv
  let m := Nat.find hex
  have hm : iter next m u = some v := Nat.find_spec hex
  refine ⟨m, Finset.mem_range.mpr ?_, hm⟩
  by_contra hgt; push Not at hgt
  have htot : ∀ i : Fin (m + 1), ∃ w, iter next i.val u = some w := fun i => by
    cases hz : iter next i.val u with
    | none =>
      have hadd := iter_add next i.val (m - i.val) u
      rw [Nat.add_sub_cancel' (by omega), hm, hz, Option.bind_none] at hadd; cases hadd
    | some w => exact ⟨w, rfl⟩
  choose f hf using htot
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f (by simp only [Fintype.card_fin]; omega)
  have ⟨a, b, hab, hbm, ha, hb⟩ : ∃ a b, a < b ∧ b ≤ m ∧
      iter next a u = some (f i) ∧ iter next b u = some (f i) :=
    (Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).elim
      (fun h => ⟨i.val, j.val, h, by omega, hf i, heq ▸ hf j⟩)
      (fun h => ⟨j.val, i.val, h, by omega, heq ▸ hf j, hf i⟩)
  have hadd := iter_add next b (m - b) u
  rw [Nat.add_sub_cancel' hbm, hm, hb, Option.bind_some] at hadd
  have hsh : iter next (a + (m - b)) u = some v := by rw [iter_add, ha, Option.bind_some, ← hadd]
  have hmin : m ≤ a + (m - b) := Nat.find_min' hex hsh
  omega

omit [DecidableEq V] in
/-- In a finite functional digraph, `OnCycle next v` holds iff `iter next k v = some v` for some
`1 ≤ k ≤ Fintype.card V`. -/
theorem onCycle_iff_bounded {next : V → Option V} {v : V} :
    OnCycle next v ↔ ∃ k ∈ Finset.Icc 1 (Fintype.card V), iter next k v = some v := by
  refine ⟨fun hv => ?_, fun ⟨k, hk, hkv⟩ =>
    transGen_iff_exists_iter.mpr ⟨k, (Finset.mem_Icc.mp hk).1, hkv⟩⟩
  classical
  have hex := transGen_iff_exists_iter.mp hv
  let m := Nat.find hex
  have hm : 1 ≤ m ∧ iter next m v = some v := Nat.find_spec hex
  refine ⟨m, Finset.mem_Icc.mpr ⟨hm.1, ?_⟩, hm.2⟩
  by_contra hgt; push Not at hgt
  have htot : ∀ i : Fin m, ∃ w, iter next i.val v = some w := fun i => by
    cases hz : iter next i.val v with
    | none =>
      have hadd := iter_add next i.val (m - i.val) v
      rw [Nat.add_sub_cancel' i.isLt.le, hm.2, hz, Option.bind_none] at hadd; cases hadd
    | some w => exact ⟨w, rfl⟩
  choose f hf using htot
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f (by simp only [Fintype.card_fin]; exact hgt)
  have ⟨a, b, hab, hbm, ha, hb⟩ : ∃ a b, a < b ∧ b < m ∧
      iter next a v = some (f i) ∧ iter next b v = some (f i) :=
    (Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).elim
      (fun h => ⟨i.val, j.val, h, j.isLt, hf i, heq ▸ hf j⟩)
      (fun h => ⟨j.val, i.val, h, i.isLt, heq ▸ hf j, hf i⟩)
  have hadd := iter_add next b (m - b) v
  rw [Nat.add_sub_cancel' hbm.le, hm.2, hb, Option.bind_some] at hadd
  have hmin := Nat.find_min' hex ⟨show 1 ≤ a + (m - b) by omega,
    by rw [iter_add, ha, Option.bind_some, ← hadd]⟩
  omega

/-- Computable Boolean check for `OnCycle next v` on a finite type. -/
def onCycleBool (next : V → Option V) (v : V) : Bool :=
  (List.range (Fintype.card V)).any fun k => decide (iter next (k + 1) v = some v)

theorem onCycleBool_eq_true_iff {next : V → Option V} {v : V} :
    onCycleBool next v = true ↔ OnCycle next v := by
  rw [onCycle_iff_bounded]
  simp only [onCycleBool, List.any_eq_true, List.mem_range, decide_eq_true_eq, Finset.mem_Icc]
  exact ⟨fun ⟨k, hk, h⟩ => ⟨k + 1, ⟨by omega, by omega⟩, h⟩,
    fun ⟨k, ⟨h1, h2⟩, h⟩ => ⟨k - 1, by omega, by rwa [show k - 1 + 1 = k by omega]⟩⟩

/-- Computable `Decidable` instance for `OnCycle`. -/
instance instDecidableOnCycle (next : V → Option V) (v : V) : Decidable (OnCycle next v) :=
  decidable_of_iff (onCycleBool next v = true) onCycleBool_eq_true_iff

/-- Computable `Decidable` instance for `IsAcyclic`. -/
instance instDecidableIsAcyclic (next : V → Option V) : Decidable (IsAcyclic next) :=
  inferInstanceAs (Decidable (∀ v, ¬OnCycle next v))

/-- Computable `Decidable` instance for `HasUniqueCycleThrough`. -/
instance instDecidableHasUniqueCycleThrough (next : V → Option V) (d : V) :
    Decidable (HasUniqueCycleThrough next d) :=
  decidable_of_iff
    (OnCycle next d ∧ ∀ v, OnCycle next v →
      (List.range (Fintype.card V + 1)).any (fun k => decide (iter next k d = some v)) = true)
    (by simp only [HasUniqueCycleThrough, List.any_eq_true, List.mem_range, decide_eq_true_eq,
      reflTransGen_iff_bounded, Finset.mem_range])

/-- Computable `Decidable` instance for `IsLueValid`. -/
instance instDecidableIsLueValid (next : V → Option V) (d : V) :
    Decidable (IsLueValid next d) :=
  inferInstanceAs (Decidable (IsAcyclic next ∨ HasUniqueCycleThrough next d))

end FiniteDecidable

end FuncDigraph

/-! ### 2. Switch Graphs and Deterministic Switching Dynamics -/

/-- A **switch graph** `G = (V, s⁰, s¹)` (Dohrau et al., 2017): each vertex `v : V` carries two
outgoing transitions `s0 v` (label `0` / `false`) and `s1 v` (label `1` / `true`), with self-loops
and parallel transitions `s0 v = s1 v` allowed. -/
@[ext]
structure SwitchGraph (V : Type u) where
  /-- First outgoing transition `s⁰ : V → V`. -/
  s0 : V → V
  /-- Second outgoing transition `s¹ : V → V`. -/
  s1 : V → V

namespace SwitchGraph

section Dynamics

variable {V : Type u}

/-- Outgoing transition indexed by a switch bit `σ : Bool` (`false` for `s⁰`, `true` for `s¹`). -/
@[expose] def succ (G : SwitchGraph V) : Bool → V → V
  | false => G.s0
  | true => G.s1

@[simp] theorem succ_false (G : SwitchGraph V) : G.succ false = G.s0 := rfl

@[simp] theorem succ_true (G : SwitchGraph V) : G.succ true = G.s1 := rfl

/-- Edges of `G` with specific switch label `σ : Bool`: `E_σ = {(v, s^σ(v)) | v ∈ V}`. -/
def edgesOf (G : SwitchGraph V) (σ : Bool) : Set (V × V) := {e | e.2 = G.succ σ e.1}

/-- A labeled edge ends at the successor for that label. -/
theorem mem_edgesOf_iff {G : SwitchGraph V} {σ : Bool} {e : V × V} :
    e ∈ G.edgesOf σ ↔ e.2 = G.succ σ e.1 := Iff.rfl

/-- Directed edge set `E = E₀ ∪ E₁ = {(v, s⁰(v)) | v ∈ V} ∪ {(v, s¹(v)) | v ∈ V}`. -/
def edges (G : SwitchGraph V) : Set (V × V) := G.edgesOf false ∪ G.edgesOf true

theorem mem_edges_iff {G : SwitchGraph V} {u w : V} :
    (u, w) ∈ G.edges ↔ w = G.s0 u ∨ w = G.s1 u := Iff.rfl

/-- A switch position `q : V → Bool` recording the current outgoing edge (`false` for `0`, `true`
for `1`) at each vertex of `V`. -/
abbrev SwitchPos (V : Type u) : Type u := V → Bool

/-- Initial switch position `q⁰`, assigning `0` (`false`) to every vertex. -/
@[expose] def initSwitch : SwitchPos V := fun _ => false

@[simp] theorem initSwitch_apply (v : V) : (initSwitch : SwitchPos V) v = false := rfl

/-- Flip action `flip(v, q)`: toggles the switch bit at `v` and leaves all other vertices
unchanged. -/
@[expose]
def flip [DecidableEq V] (v : V) (q : SwitchPos V) : SwitchPos V :=
  Function.update q v (!q v)

@[simp] theorem flip_self [DecidableEq V] (v : V) (q : SwitchPos V) : flip v q v = !q v := by
  simp only [flip, Function.update_self]

@[simp] theorem flip_of_ne [DecidableEq V] {v u : V} (h : u ≠ v) (q : SwitchPos V) :
    flip v q u = q u := by
  simp only [flip, Function.update_of_ne h]

/-- A state `(v, q) ∈ V × Q` of a switch graph. -/
abbrev State (V : Type u) : Type u := V × SwitchPos V

/-- Deterministic one-step transition `δ(v, q) = (s^{q(v)}(v), flip(v, q))`. -/
@[expose] def step [DecidableEq V] (G : SwitchGraph V) (γ : State V) : State V :=
  (G.succ (γ.2 γ.1) γ.1, flip γ.1 γ.2)

/-- Infinite run `RUN^∞(G, γ₀)` starting at initial state `γ₀`, given by `γ_t = δ^t(γ₀)`. -/
@[expose] def run [DecidableEq V] (G : SwitchGraph V) (γ₀ : State V) (t : ℕ) : State V :=
  G.step^[t] γ₀

@[simp]
theorem run_zero [DecidableEq V] (G : SwitchGraph V) (γ₀ : State V) :
    G.run γ₀ 0 = γ₀ := rfl

theorem run_succ [DecidableEq V] (G : SwitchGraph V) (γ₀ : State V) (t : ℕ) :
    G.run γ₀ (t + 1) = G.step (G.run γ₀ t) :=
  Function.iterate_succ_apply' G.step t γ₀

/-- Canonical run from vertex `o` at initial switch position `q⁰`. -/
def runFrom [DecidableEq V] (G : SwitchGraph V) (o : V) (t : ℕ) : State V :=
  G.run (o, initSwitch) t

/-- Each consecutive pair of vertices along any run is a directed edge of `G`. -/
theorem run_edge [DecidableEq V] (G : SwitchGraph V) (γ₀ : State V) (t : ℕ) :
    ((G.run γ₀ t).1, (G.run γ₀ (t + 1)).1) ∈ G.edges := by
  rw [run_succ, step,
    mem_edges_iff]; cases (G.run γ₀ t).2 (G.run γ₀ t).1 <;> [exact .inl rfl; exact .inr rfl]

/-- The run from `γ₀` *terminates at* `v` if `∃ t, ∀ i ≥ t, (run γ₀ i).1 = v`. -/
@[expose] def TerminatesAt [DecidableEq V] (G : SwitchGraph V) (γ₀ : State V) (v : V) : Prop :=
  ∃ t : ℕ, ∀ i ≥ t, (G.run γ₀ i).1 = v

/-- The run from `γ₀` *terminates* if it terminates at some vertex `v : V`. -/
@[expose] def Terminates [DecidableEq V] (G : SwitchGraph V) (γ₀ : State V) : Prop :=
  ∃ v : V, G.TerminatesAt γ₀ v

/-- Termination time `T = inf {t | ∀ i ≥ t, v_i = v_t} ∈ ℕ∞`, with `inf ∅ = ⊤`. -/
noncomputable def terminationTime [DecidableEq V] (G : SwitchGraph V) (γ₀ : State V) : ℕ∞ :=
  sInf {(t : ℕ∞) | ∃ n : ℕ, t = n ∧ ∀ i ≥ n, (G.run γ₀ i).1 = (G.run γ₀ n).1}

/-- The run's vertex stabilizes strictly before `b` iff the termination time is less than `b`. -/
theorem terminationTime_lt_iff [DecidableEq V] {G : SwitchGraph V} {γ₀ : State V} {b : ℕ∞} :
    G.terminationTime γ₀ < b ↔
      ∃ n : ℕ, (n : ℕ∞) < b ∧ ∀ i ≥ n, (G.run γ₀ i).1 = (G.run γ₀ n).1 := by
  delta terminationTime; rw [sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨n, rfl, hn⟩, hnb⟩; exact ⟨n, hnb, hn⟩
  · rintro ⟨n, hnb, hn⟩; exact ⟨n, ⟨n, rfl, hn⟩, hnb⟩

/-- The run from `γ₀` *hits* `v` if `(run γ₀ t).1 = v` for some `t : ℕ`. -/
def Hits [DecidableEq V] (G : SwitchGraph V) (γ₀ : State V) (v : V) : Prop :=
  ∃ t : ℕ, (G.run γ₀ t).1 = v

/-- Set of *dead ends* `DE = {v ∈ V | s⁰(v) = v ∧ s¹(v) = v}`. -/
def deadEnds (G : SwitchGraph V) : Set V := {v | G.s0 v = v ∧ G.s1 v = v}

theorem mem_deadEnds_iff {G : SwitchGraph V} {v : V} :
    v ∈ G.deadEnds ↔ G.s0 v = v ∧ G.s1 v = v := Iff.rfl

/-- Once a run visits a dead end `d ∈ DE` at time `t`, it remains at `d` for all `i ≥ t`. -/
theorem run_fst_eq_of_mem_deadEnds [DecidableEq V] {G : SwitchGraph V} {γ₀ : State V} {d : V}
    (hd : d ∈ G.deadEnds) {t i : ℕ} (ht : (G.run γ₀ t).1 = d) (hi : t ≤ i) :
    (G.run γ₀ i).1 = d := by
  induction i, hi using Nat.le_induction with
  | base => exact ht
  | succ k _ ih =>
    rw [run_succ, step]; dsimp only; rw [ih]; cases (G.run γ₀ k).2 d <;> [exact hd.1; exact hd.2]

/-- A run can terminate only at a dead end `v ∈ DE`. -/
theorem mem_deadEnds_of_terminatesAt [DecidableEq V] {G : SwitchGraph V} {γ₀ : State V} {v : V}
    (h : G.TerminatesAt γ₀ v) : v ∈ G.deadEnds := by
  obtain ⟨t, ht⟩ := h
  have h0 := ht t le_rfl; have h1 := ht (t + 1) (by omega); have h2 := ht (t + 2) (by omega)
  rw [run_succ, step] at h1
  rw [show t + 2 = (t + 1) + 1 by omega, run_succ, run_succ, step, step] at h2
  dsimp only at h1 h2
  have hq1 : flip (G.run γ₀ t).1 (G.run γ₀ t).2
      (G.succ ((G.run γ₀ t).2 (G.run γ₀ t).1) (G.run γ₀ t).1) = !(G.run γ₀ t).2 v := by
    rw [h1, h0, flip_self]
  rw [hq1, h1] at h2; rw [h0] at h1
  cases hqv : (G.run γ₀ t).2 v <;> rw [hqv] at h1 h2 <;> [exact ⟨h1, h2⟩; exact ⟨h2, h1⟩]

/-- A run terminates at a dead end `d ∈ DE` iff it hits `d`. -/
theorem terminatesAt_iff_hits_of_mem_deadEnds [DecidableEq V] {G : SwitchGraph V} {γ₀ : State V}
    {d : V} (hd : d ∈ G.deadEnds) : G.TerminatesAt γ₀ d ↔ G.Hits γ₀ d :=
  ⟨fun ⟨t, ht⟩ => ⟨t, ht t le_rfl⟩,
   fun ⟨t, ht⟩ => ⟨t, fun _ hi => run_fst_eq_of_mem_deadEnds hd ht hi⟩⟩

/-- Termination vertex is unique whenever a run terminates. -/
theorem terminatesAt_unique [DecidableEq V] {G : SwitchGraph V} {γ₀ : State V} {v₁ v₂ : V}
    (h₁ : G.TerminatesAt γ₀ v₁) (h₂ : G.TerminatesAt γ₀ v₂) : v₁ = v₂ := by
  obtain ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ := h₁, h₂
  exact (ht₁ (max t₁ t₂) (le_max_left _ _)).symm.trans (ht₂ (max t₁ t₂) (le_max_right _ _))

/-- Zero-or-more-step directed reachability `u →* v` in `(V, E)`. -/
def ReachesStar (G : SwitchGraph V) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b => (a, b) ∈ G.edges) u v

/-- One-or-more-step directed reachability `u →⁺ v` in `(V, E)`. -/
def ReachesPlus (G : SwitchGraph V) (u v : V) : Prop :=
  Relation.TransGen (fun a b => (a, b) ∈ G.edges) u v

/-- Positive reachability is the transitive closure of taking either outgoing transition. -/
theorem reachesPlus_iff_transGen {G : SwitchGraph V} {u v : V} :
    G.ReachesPlus u v ↔ Relation.TransGen (fun a b : V ↦ b = G.s0 a ∨ b = G.s1 a) u v := Iff.rfl

/-- If a run starting at `(v, q)` hits `w`, then `v →* w`. -/
theorem reachesStar_of_hits [DecidableEq V] {G : SwitchGraph V} {v w : V} {q : SwitchPos V}
    (h : G.Hits (v, q) w) : G.ReachesStar v w := by
  obtain ⟨t, rfl⟩ := h
  induction t with | zero => exact .refl | succ s ih => exact ih.tail (G.run_edge (v, q) s)

end Dynamics

/-! ### 3. Switching Flows, Run Profiles, and the Last-Used-Edge Characterization -/

section SwitchingFlow

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Finite set of directed edges of `G`. -/
def edgeFinset (G : SwitchGraph V) : Finset (V × V) :=
  Finset.univ.image (fun v => (v, G.s0 v)) ∪ Finset.univ.image (fun v => (v, G.s1 v))

@[simp]
theorem mem_edgeFinset {G : SwitchGraph V} {e : V × V} :
    e ∈ G.edgeFinset ↔ e ∈ G.edges := by
  rcases e with ⟨u, w⟩
  simp only [edgeFinset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, Prod.mk.injEq,
    true_and, exists_eq_left, mem_edges_iff]
  exact ⟨fun h => h.elim (.inl ∘ Eq.symm) (.inr ∘ Eq.symm),
    fun h => h.elim (.inl ∘ Eq.symm) (.inr ∘ Eq.symm)⟩

/-- Incoming flow `∑_{e = (u, v) ∈ E} x_e` into vertex `v`. -/
def inFlow (G : SwitchGraph V) (x : V × V → ℕ) (v : V) : ℕ :=
  ∑ e ∈ G.edgeFinset with e.2 = v, x e

/-- Outgoing flow `∑_{e = (v, w) ∈ E} x_e` out of vertex `v`. -/
def outFlow (G : SwitchGraph V) (x : V × V → ℕ) (v : V) : ℕ :=
  ∑ e ∈ G.edgeFinset with e.1 = v, x e

/-- Total flow `∑_{e ∈ E} x_e`. -/
def totalFlow (G : SwitchGraph V) (x : V × V → ℕ) : ℕ :=
  ∑ e ∈ G.edgeFinset, x e

/-- Explicit formula for `outFlow G x v`: either `x(v, s⁰(v))` when `s⁰(v) = s¹(v)`, or
`x(v, s⁰(v)) + x(v, s¹(v))` when `s⁰(v) ≠ s¹(v)`. -/
theorem outFlow_eq (G : SwitchGraph V) (x : V × V → ℕ) (v : V) :
    G.outFlow x v =
      if G.s0 v = G.s1 v then x (v, G.s0 v) else x (v, G.s0 v) + x (v, G.s1 v) := by
  have hfilt : G.edgeFinset.filter (fun e => e.1 = v) = {(v, G.s0 v), (v, G.s1 v)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, mem_edgeFinset, mem_edges_iff, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨hb, ha⟩ => hb.elim (fun h => .inl ⟨ha, ha ▸ h⟩) (fun h => .inr ⟨ha, ha ▸ h⟩),
      fun h => h.elim (fun ⟨ha, hb⟩ => ⟨.inl (ha.symm ▸ hb), ha⟩)
        (fun ⟨ha, hb⟩ => ⟨.inr (ha.symm ▸ hb), ha⟩)⟩
  rw [outFlow, hfilt]
  split_ifs with heq
  · rw [heq, Finset.pair_eq_singleton, Finset.sum_singleton]
  · rw [Finset.sum_pair fun h => heq (Prod.mk.inj h).2]

/-- Indicator `𝕀{a = b}` valued in `ℤ`. -/
@[expose] def indicator (a b : V) : ℤ := if a = b then 1 else 0

/-- **Switching flow** on `G` from `o` to `d` (Dohrau et al., 2017, Definition 2): a vector of
edge weights `x` supported on `G.edges` satisfying flow conservation and the switching parity
condition at every vertex `v ∈ V`. -/
structure IsSwitchingFlow (G : SwitchGraph V) (o d : V) (x : V × V → ℕ) : Prop where
  /-- Edge weights vanish outside `G.edges` (identifying `x` with `(x_e | e ∈ E)`). -/
  supported : ∀ e, e ∉ G.edges → x e = 0
  /-- Flow conservation: `(∑_{e=(u,v)∈E} x_e) - (∑_{e=(v,w)∈E} x_e) = 𝕀{v=d} - 𝕀{v=o}`. -/
  flow_conservation : ∀ v : V,
    (G.inFlow x v : ℤ) - (G.outFlow x v : ℤ) = indicator v d - indicator v o
  /-- Parity condition: `x_{(v, s¹(v))} ≤ x_{(v, s⁰(v))} ≤ x_{(v, s¹(v))} + 1`. -/
  parity : ∀ v : V, x (v, G.s1 v) ≤ x (v, G.s0 v) ∧ x (v, G.s0 v) ≤ x (v, G.s1 v) + 1

/-- The current vertex `d` of a switching flow from `o` is uniquely determined by `G`, `o`, and
`x`. -/
theorem IsSwitchingFlow.currentVertex_unique {G : SwitchGraph V} {o d₁ d₂ : V} {x : V × V → ℕ}
    (h₁ : G.IsSwitchingFlow o d₁ x) (h₂ : G.IsSwitchingFlow o d₂ x) : d₁ = d₂ := by
  by_contra hne
  have hc := (h₁.flow_conservation d₁).symm.trans (h₂.flow_conservation d₁)
  simp only [indicator, ↓reduceIte, hne, sub_left_inj] at hc
  omega

/-- Unit vector `1_e` on a single edge `e`. -/
@[expose] def unitEdge (e : V × V) : V × V → ℕ := fun e' => if e' = e then 1 else 0

theorem inFlow_add_unit (G : SwitchGraph V) (x : V × V → ℕ) {e : V × V} (he : e ∈ G.edges)
    (v : V) :
    G.inFlow (fun e' => x e' + unitEdge e e') v = G.inFlow x v + if v = e.2 then 1 else 0 := by
  simp only [inFlow, Finset.sum_add_distrib, unitEdge]
  congr 1
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, mem_edgeFinset, he, true_and, eq_comm]

theorem outFlow_add_unit (G : SwitchGraph V) (x : V × V → ℕ) {e : V × V} (he : e ∈ G.edges)
    (v : V) :
    G.outFlow (fun e' => x e' + unitEdge e e') v = G.outFlow x v + if v = e.1 then 1 else 0 := by
  simp only [outFlow, Finset.sum_add_distrib, unitEdge]
  congr 1
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, mem_edgeFinset, he, true_and, eq_comm]

theorem totalFlow_add_unit (G : SwitchGraph V) (x : V × V → ℕ) {e : V × V} (he : e ∈ G.edges) :
    G.totalFlow (fun e' => x e' + unitEdge e e') = G.totalFlow x + 1 := by
  simp only [totalFlow, Finset.sum_add_distrib, unitEdge, Finset.sum_ite_eq', mem_edgeFinset, he,
    ↓reduceIte]

/-- **Run profile** `run(o, t)_e = |{i ∈ [t] | (v_{i-1}, v_i) = e}|` counting edge traversals up
to time `t` along the run from `(o, q⁰)`. -/
def runProfile (G : SwitchGraph V) (o : V) (t : ℕ) (e : V × V) : ℕ :=
  ((Finset.range t).filter fun i =>
    ((G.runFrom o i).1, (G.runFrom o (i + 1)).1) = e).card

omit [Fintype V] in
@[simp]
theorem runProfile_zero (G : SwitchGraph V) (o : V) :
    G.runProfile o 0 = fun _ => 0 := by
  ext e; simp only [runProfile, Finset.range_zero, Finset.filter_empty, Finset.card_empty]

omit [Fintype V] in
theorem runProfile_succ (G : SwitchGraph V) (o : V) (t : ℕ) :
    G.runProfile o (t + 1) = fun e =>
      G.runProfile o t e + unitEdge ((G.runFrom o t).1, (G.runFrom o (t + 1)).1) e := by
  ext e
  simp only [runProfile, Finset.range_add_one, Finset.filter_insert, unitEdge, eq_comm]
  split_ifs <;> simp only [Finset.mem_filter, Finset.mem_range, lt_irrefl, false_and,
    not_false_eq_true, Finset.card_insert_of_notMem, add_zero]

/-- Total flow of `runProfile o t` equals `t`. -/
theorem totalFlow_runProfile (G : SwitchGraph V) (o : V) (t : ℕ) :
    G.totalFlow (G.runProfile o t) = t := by
  induction t with
  | zero => simp only [runProfile_zero, totalFlow, Finset.sum_const_zero]
  | succ t ih =>
    have he : ((G.runFrom o t).1, (G.runFrom o (t + 1)).1) ∈ G.edges :=
      G.run_edge (o, initSwitch) t
    rw [runProfile_succ, totalFlow_add_unit G _ he, ih]

omit [Fintype V] in
private theorem runProfile_switch_inv (G : SwitchGraph V) (o : V) (t : ℕ) (v : V)
    (hne : G.s0 v ≠ G.s1 v) :
    if (G.runFrom o t).2 v = false then
      G.runProfile o t (v, G.s0 v) = G.runProfile o t (v, G.s1 v)
    else
      G.runProfile o t (v, G.s0 v) = G.runProfile o t (v, G.s1 v) + 1 := by
  induction t with
  | zero => simp only [runFrom, run_zero, initSwitch_apply, ↓reduceIte, runProfile_zero]
  | succ t ih =>
    rw [runProfile_succ]
    have hstep : G.runFrom o (t + 1) = G.step (G.runFrom o t) := G.run_succ (o, initSwitch) t
    by_cases hv : (G.runFrom o t).1 = v
    · have hq : (G.runFrom o (t + 1)).2 v = !(G.runFrom o t).2 v := by
        rw [hstep, step]; dsimp only; rw [hv, flip_self]
      have hw : (G.runFrom o (t + 1)).1 = G.succ ((G.runFrom o t).2 v) v := by
        rw [hstep, step]; dsimp only; rw [hv]
      rw [hq, hw, hv]
      cases hqb : (G.runFrom o t).2 v <;>
        simp only [hqb, Bool.not_false, Bool.not_true, Bool.true_eq_false, ↓reduceIte, succ_false,
          succ_true, unitEdge, Prod.mk.injEq, true_and, hne, hne.symm] at ih ⊢ <;> omega
    · have hq : (G.runFrom o (t + 1)).2 v = (G.runFrom o t).2 v := by
        rw [hstep, step]; exact flip_of_ne (Ne.symm hv) _
      rw [hq]
      simp only [unitEdge, Prod.mk.injEq, Ne.symm hv, false_and, ↓reduceIte, add_zero]
      exact ih

/-- **Observation 1 of Dohrau et al. (2017):** for every `o : V` and `t : ℕ`, `runProfile o t` is
a switching flow from `o` to the vertex `v_t = (runFrom o t).1`. -/
theorem runProfile_isSwitchingFlow (G : SwitchGraph V) (o : V) (t : ℕ) :
    G.IsSwitchingFlow o (G.runFrom o t).1 (G.runProfile o t) := by
  induction t with
  | zero =>
    refine ⟨fun _ _ => by simp only [runProfile_zero], fun v => ?_,
      fun _ => by simp only [runProfile_zero]; exact ⟨le_rfl, Nat.zero_le 1⟩⟩
    simp only [runProfile_zero, inFlow, outFlow, Finset.sum_const_zero, Nat.cast_zero, sub_self,
      runFrom, run_zero]
  | succ t ih =>
    have hedge : ((G.runFrom o t).1, (G.runFrom o (t + 1)).1) ∈ G.edges :=
      G.run_edge (o, initSwitch) t
    refine ⟨fun e he => ?_, fun v => ?_, fun v => ?_⟩
    · rw [runProfile_succ]
      have hne : e ≠ ((G.runFrom o t).1, (G.runFrom o (t + 1)).1) := fun h => he (h ▸ hedge)
      simp only [ih.supported e he, unitEdge, hne, ↓reduceIte, add_zero]
    · rw [runProfile_succ, inFlow_add_unit G _ hedge, outFlow_add_unit G _ hedge]
      have hc := ih.flow_conservation v
      simp only [indicator, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hc ⊢
      split_ifs at hc ⊢ <;> (subst_vars; omega)
    · by_cases hne : G.s0 v = G.s1 v
      · rw [hne]; exact ⟨le_rfl, Nat.le_succ _⟩
      · have hinv := G.runProfile_switch_inv o (t + 1) v hne
        split_ifs at hinv <;> omega

/-- A switching flow `x` from `o` is *run-like* if `x = runProfile o t` for some `t : ℕ`. -/
def IsRunLike (G : SwitchGraph V) (o : V) (x : V × V → ℕ) : Prop :=
  ∃ t : ℕ, x = G.runProfile o t

/-- Functional outgoing map of the **last-used-edge graph** `G*_x`: at `v`, selects `s⁰(v)` if
`x(v, s⁰(v)) ≠ x(v, s¹(v))`, `s¹(v)` if `x(v, s⁰(v)) = x(v, s¹(v)) > 0`, and `none` otherwise. -/
@[expose] def lueNext (G : SwitchGraph V) (x : V × V → ℕ) (v : V) : Option V :=
  if x (v, G.s0 v) ≠ x (v, G.s1 v) then some (G.s0 v)
  else if 0 < x (v, G.s0 v) then some (G.s1 v)
  else none

/-- Edge set `E*_x` of the last-used-edge graph `G*_x = (V, E*_x)`. -/
def lueEdges (G : SwitchGraph V) (x : V × V → ℕ) : Set (V × V) :=
  {e | e.2 = G.s0 e.1 ∧ x (e.1, G.s0 e.1) ≠ x (e.1, G.s1 e.1)} ∪
    {e | e.2 = G.s1 e.1 ∧ x (e.1, G.s0 e.1) = x (e.1, G.s1 e.1) ∧ 0 < x (e.1, G.s1 e.1)}

omit [Fintype V] [DecidableEq V] in
/-- `lueEdges` coincides with the edge relation `FuncDigraph.Step (G.lueNext x)`. -/
theorem mem_lueEdges_iff_step {G : SwitchGraph V} {x : V × V → ℕ} {u w : V} :
    (u, w) ∈ G.lueEdges x ↔ FuncDigraph.Step (G.lueNext x) u w := by
  change (w = G.s0 u ∧ x (u, G.s0 u) ≠ x (u, G.s1 u)) ∨
      (w = G.s1 u ∧ x (u, G.s0 u) = x (u, G.s1 u) ∧ 0 < x (u, G.s1 u)) ↔
    G.lueNext x u = some w
  unfold lueNext
  split_ifs with hne hpos
  · simp only [Option.some.injEq]
    exact ⟨fun h => h.elim (·.1.symm) fun h2 => (hne h2.2.1).elim, fun h => .inl ⟨h.symm, hne⟩⟩
  · have heq : x (u, G.s0 u) = x (u, G.s1 u) := Classical.not_not.mp hne
    simp only [Option.some.injEq]
    exact ⟨fun h => h.elim (fun h1 => (h1.2 heq).elim) (·.1.symm),
      fun h => .inr ⟨h.symm, heq, heq ▸ hpos⟩⟩
  · have heq : x (u, G.s0 u) = x (u, G.s1 u) := Classical.not_not.mp hne
    simp only [iff_false]
    rintro (⟨_, h1⟩ | ⟨_, _, h2⟩)
    · exact h1 heq
    · exact hpos (heq.symm ▸ h2)

/-- Every edge of `G*_x` is a positive-weight edge of `G`. -/
theorem IsSwitchingFlow.lueNext_pos_and_mem {G : SwitchGraph V} {o d : V} {x : V × V → ℕ}
    (hx : G.IsSwitchingFlow o d x) {u w : V} (h : G.lueNext x u = some w) :
    (u, w) ∈ G.edges ∧ 0 < x (u, w) := by
  have hp := hx.parity u
  unfold lueNext at h
  split_ifs at h with hne hpos
  · cases Option.some_injective _ h
    exact ⟨mem_edges_iff.mpr (.inl rfl), by omega⟩
  · cases Option.some_injective _ h
    have heq : x (u, G.s0 u) = x (u, G.s1 u) := Classical.not_not.mp hne
    exact ⟨mem_edges_iff.mpr (.inr rfl), heq ▸ hpos⟩

/-- Under the parity condition, `lueNext x v` is defined iff `0 < outFlow G x v`. -/
theorem IsSwitchingFlow.lueNext_isSome_iff {G : SwitchGraph V} {o d : V} {x : V × V → ℕ}
    (hx : G.IsSwitchingFlow o d x) (v : V) :
    (G.lueNext x v).isSome = true ↔ 0 < G.outFlow x v := by
  have hp := hx.parity v
  rw [outFlow_eq]
  unfold lueNext
  split_ifs <;> simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, true_iff,
    false_iff] at * <;> omega

omit [Fintype V] in
private theorem lueNext_runProfile_succ (G : SwitchGraph V) (o : V) (t : ℕ) :
    G.lueNext (G.runProfile o (t + 1)) =
      Function.update (G.lueNext (G.runProfile o t)) (G.runFrom o t).1
        (some (G.runFrom o (t + 1)).1) := by
  ext v
  have hstep : G.runFrom o (t + 1) = G.step (G.runFrom o t) := G.run_succ (o, initSwitch) t
  by_cases hv : v = (G.runFrom o t).1
  · rw [hv, Function.update_self]
    have hval : ∀ z, G.runProfile o (t + 1) ((G.runFrom o t).1, z) =
        G.runProfile o t ((G.runFrom o t).1, z) +
          if z = (G.runFrom o (t + 1)).1 then 1 else 0 := fun z => by
      rw [runProfile_succ]; simp only [unitEdge, Prod.mk.injEq, true_and]
    have hw : (G.runFrom o (t + 1)).1 = G.succ ((G.runFrom o t).2 (G.runFrom o t).1)
        (G.runFrom o t).1 := by rw [hstep, step]
    unfold lueNext
    simp only [hval]
    by_cases hne : G.s0 (G.runFrom o t).1 = G.s1 (G.runFrom o t).1
    · have hw1 : (G.runFrom o (t + 1)).1 = G.s1 (G.runFrom o t).1 := by
        rw [hw]; cases (G.runFrom o t).2 (G.runFrom o t).1 <;> [exact hne; rfl]
      simp only [hne, hw1, ↓reduceIte, ne_eq, not_true_eq_false, Nat.add_pos_right _ Nat.one_pos]
    · have hinv := G.runProfile_switch_inv o t (G.runFrom o t).1 hne
      cases hqb : (G.runFrom o t).2 (G.runFrom o t).1 <;> rw [hqb] at hinv hw
      · simp only [↓reduceIte, succ_false] at hinv hw
        simp only [hw, ↓reduceIte, Ne.symm hne, add_zero, hinv]
        have hne' : G.runProfile o t ((G.runFrom o t).1, G.s1 (G.runFrom o t).1) + 1 ≠
            G.runProfile o t ((G.runFrom o t).1, G.s1 (G.runFrom o t).1) := by omega
        simp only [ne_eq, hne', not_false_eq_true, ↓reduceIte]
      · simp only [Bool.true_eq_false, ↓reduceIte, succ_true] at hinv hw
        simp only [hw, hne, ↓reduceIte, add_zero, hinv, ne_eq, not_true_eq_false,
          Nat.add_pos_right _ Nat.one_pos]
  · rw [Function.update_of_ne hv]
    have hval : ∀ z, G.runProfile o (t + 1) (v, z) = G.runProfile o t (v, z) := fun z => by
      rw [runProfile_succ]; simp only [unitEdge, Prod.mk.injEq, hv, false_and, ↓reduceIte, add_zero]
    simp only [lueNext, hval]

omit [Fintype V] in
/-- Every run profile `runProfile o t` satisfies `IsLueValid` at `v_t`. -/
theorem runProfile_isLueValid (G : SwitchGraph V) (o : V) (t : ℕ) :
    FuncDigraph.IsLueValid (G.lueNext (G.runProfile o t)) (G.runFrom o t).1 := by
  induction t with
  | zero =>
    refine .inl fun v hv => ?_
    obtain ⟨_ | k, hk, hiter⟩ := FuncDigraph.transGen_iff_exists_iter.mp hv
    · omega
    · rw [FuncDigraph.iter_succ'] at hiter
      simp only [runProfile_zero, lueNext, ne_eq, not_true_eq_false, lt_self_iff_false,
        ↓reduceIte, Option.bind_none, reduceCtorEq] at hiter
  | succ t ih =>
    rw [lueNext_runProfile_succ]
    exact FuncDigraph.isLueValid_update_some ih

/-- If `x` is a non-zero switching flow from `o` to `d` and `lueNext x` is acyclic, then `d` has
no outgoing flow, `inFlow G x d = 1`, and there is a unique incoming edge `(u, d) ∈ lueEdges x`. -/
theorem existsUnique_lue_pred_of_isAcyclic {G : SwitchGraph V} {o d : V} {x : V × V → ℕ}
    (hx : G.IsSwitchingFlow o d x) (hac : FuncDigraph.IsAcyclic (G.lueNext x))
    (hne : ∃ e, 0 < x e) :
    ∃! u : V, G.lueNext x u = some d := by
  -- Helper: any walk in `lueNext x` from a vertex with positive outflow cannot avoid hitting `d`
  have hflow_step : ∀ w, w ≠ d → 0 < G.inFlow x w → (G.lueNext x w).isSome = true := by
    intro w hwd hin
    rw [hx.lueNext_isSome_iff]
    have hc := hx.flow_conservation w
    simp only [indicator, hwd, ↓reduceIte] at hc
    split_ifs at hc <;> omega
  have hmust_hit_d : ∀ u₀, (G.lueNext x u₀).isSome = true →
      ∃ k ≥ 1, FuncDigraph.iter (G.lueNext x) k u₀ = some d := by
    intro u₀ hu₀
    by_contra hno
    push Not at hno
    obtain ⟨u₁, hu₁⟩ := Option.isSome_iff_exists.mp hu₀
    have hclosed : ∀ w, Relation.ReflTransGen (FuncDigraph.Step (G.lueNext x)) u₁ w →
        (G.lueNext x w).isSome = true := by
      intro w hw
      obtain ⟨k, hk⟩ := FuncDigraph.reflTransGen_iff_exists_iter.mp hw
      have hk1 : FuncDigraph.iter (G.lueNext x) (k + 1) u₀ = some w := by
        rw [FuncDigraph.iter_succ', hu₁, Option.bind_some, hk]
      have hwd : w ≠ d := fun h => hno (k + 1) (by omega) (h ▸ hk1)
      have hin : 0 < G.inFlow x w := by
        rw [FuncDigraph.iter_succ, Option.bind_eq_some_iff] at hk1
        obtain ⟨a, -, haw⟩ := hk1
        obtain ⟨ha_mem, ha_pos⟩ := hx.lueNext_pos_and_mem haw
        exact lt_of_lt_of_le ha_pos (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr ha_mem, rfl⟩))
      exact hflow_step w hwd hin
    obtain ⟨c, -, hc⟩ := FuncDigraph.exists_onCycle_of_closed hclosed
    exact hac c hc
  -- `d` has no outgoing edge in `lueNext x` (otherwise it reaches `d` in ≥ 1 steps, a cycle!)
  have hd_out_zero : G.outFlow x d = 0 := by
    by_contra hpos
    have hs := (hx.lueNext_isSome_iff d).mpr (Nat.pos_of_ne_zero hpos)
    obtain ⟨k, hk1, hkd⟩ := hmust_hit_d d hs
    exact hac d (FuncDigraph.transGen_iff_exists_iter.mpr ⟨k, hk1, hkd⟩)
  -- `d ≠ o` (if `d = o`, then `inFlow d = 0`, contradicting non-zeroness of `x`)
  have hdo : d ≠ o := by
    rintro rfl
    have hd_in_zero : G.inFlow x d = 0 := by
      have hc := hx.flow_conservation d
      simp only [hd_out_zero, Nat.cast_zero, sub_zero, sub_self, Nat.cast_eq_zero] at hc
      exact hc
    obtain ⟨⟨a, b⟩, hab_pos⟩ := hne
    have hab_mem : (a, b) ∈ G.edges := by
      by_contra hnm; exact absurd (hx.supported _ hnm) (by omega)
    have ha_out : 0 < G.outFlow x a :=
      lt_of_lt_of_le hab_pos (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hab_mem, rfl⟩))
    obtain ⟨k, hk1, hkd⟩ := hmust_hit_d a ((hx.lueNext_isSome_iff a).mpr ha_out)
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [FuncDigraph.iter_succ, Option.bind_eq_some_iff] at hkd
    obtain ⟨p, -, hpd⟩ := hkd
    obtain ⟨hp_mem, hp_pos⟩ := hx.lueNext_pos_and_mem hpd
    have : 0 < G.inFlow x d := lt_of_lt_of_le hp_pos (Finset.single_le_sum
      (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hp_mem, rfl⟩))
    omega
  -- Hence `inFlow G x d = 1`
  have hd_in_one : G.inFlow x d = 1 := by
    have hc := hx.flow_conservation d
    simp only [indicator, ↓reduceIte, hdo, hd_out_zero, Nat.cast_zero] at hc
    omega
  -- Pick any edge with positive flow (e.g. from `hne`) and follow `lueNext` to hit `d`
  obtain ⟨⟨a, b⟩, hab_pos⟩ := hne
  have hab_mem : (a, b) ∈ G.edges := by
    by_contra hnm; exact absurd (hx.supported _ hnm) (by omega)
  have ha_out : 0 < G.outFlow x a :=
    lt_of_lt_of_le hab_pos (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hab_mem, rfl⟩))
  obtain ⟨k, hk1, hkd⟩ := hmust_hit_d a ((hx.lueNext_isSome_iff a).mpr ha_out)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [FuncDigraph.iter_succ, Option.bind_eq_some_iff] at hkd
  obtain ⟨u, -, hud⟩ := hkd
  refine ⟨u, hud, fun u' hu'd => ?_⟩
  by_contra hne_u
  obtain ⟨hu_mem, hu_pos⟩ := hx.lueNext_pos_and_mem hud
  obtain ⟨hu'_mem, hu'_pos⟩ := hx.lueNext_pos_and_mem hu'd
  have hsum : x (u, d) + x (u', d) ≤ G.inFlow x d := by
    have hpair_ne : (u, d) ≠ (u', d) := fun h => hne_u (Prod.mk.inj h).1.symm
    rw [← Finset.sum_pair hpair_ne]
    refine Finset.sum_le_sum_of_subset fun e he => ?_
    rcases Finset.mem_insert.mp he with rfl | h2
    · exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hu_mem, rfl⟩
    · rw [Finset.mem_singleton.mp h2]
      exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hu'_mem, rfl⟩
  omega

/-- Decrementing a switching flow `x` from `o` to `d` along an edge `(u, d)` with
`lueNext x u = some d` yields a switching flow `x'` from `o` to `u` whose `lueNext` agrees with
`lueNext x` outside `u`, and stepping from `u` in `x'` picks `d`. -/
private theorem decrement_lue_edge {G : SwitchGraph V} {o d u : V} {x : V × V → ℕ}
    (hx : G.IsSwitchingFlow o d x) (hud : G.lueNext x u = some d) :
    let x' : V × V → ℕ := fun e => x e - unitEdge (u, d) e
    G.IsSwitchingFlow o u x' ∧
      (∀ e, x e = x' e + unitEdge (u, d) e) ∧
      G.totalFlow x = G.totalFlow x' + 1 ∧
      (∃ opt, G.lueNext x' = Function.update (G.lueNext x) u opt) ∧
      (G.s0 u ≠ G.s1 u →
        (x' (u, G.s0 u) = x' (u, G.s1 u) → d = G.s0 u) ∧
        (x' (u, G.s0 u) = x' (u, G.s1 u) + 1 → d = G.s1 u)) := by
  obtain ⟨hmem, hpos⟩ := hx.lueNext_pos_and_mem hud
  intro x'
  have hadd : ∀ e, x e = x' e + unitEdge (u, d) e := by
    intro e; simp only [x', unitEdge]; split_ifs with h
    · subst h; omega
    · omega
  have hx_eq : x = fun e => x' e + unitEdge (u, d) e := funext hadd
  have hsf : G.IsSwitchingFlow o u x' := by
    refine ⟨fun e he => by simp only [x', hx.supported e he, Nat.zero_sub], fun v => ?_,
      fun v => ?_⟩
    · have hc := hx.flow_conservation v
      rw [hx_eq, inFlow_add_unit G x' hmem, outFlow_add_unit G x' hmem] at hc
      simp only [indicator, Nat.cast_add] at hc ⊢
      split_ifs at hc ⊢ <;> omega
    · by_cases hv : v = u
      · subst hv
        by_cases hsame : G.s0 v = G.s1 v
        · rw [hsame]; exact ⟨le_rfl, by omega⟩
        · have hp := hx.parity v
          simp only [lueNext] at hud
          split_ifs at hud with hne hpos0
          · simp only [Option.some.injEq] at hud; subst hud
            simp only [x', unitEdge, Prod.mk.injEq, true_and, ↓reduceIte, Ne.symm hsame]
            omega
          · simp only [Option.some.injEq] at hud; subst hud
            push Not at hne
            simp only [x', unitEdge, Prod.mk.injEq, true_and, ↓reduceIte, hsame]; omega
      · simpa only [x', unitEdge, Prod.mk.injEq, hv, false_and, ↓reduceIte, Nat.sub_zero]
          using hx.parity v
  have htot : G.totalFlow x = G.totalFlow x' + 1 := by
    rw [hx_eq, totalFlow_add_unit G x' hmem]
  have hlue : ∃ opt, G.lueNext x' = Function.update (G.lueNext x) u opt :=
    ⟨G.lueNext x' u, funext fun v => by
      by_cases hv : v = u
      · subst hv; simp only [Function.update_self]
      · simp only [Function.update_of_ne hv, lueNext, x', unitEdge, Prod.mk.injEq, hv, false_and,
          ↓reduceIte, Nat.sub_zero]⟩
  have hnext : G.s0 u ≠ G.s1 u →
      (x' (u, G.s0 u) = x' (u, G.s1 u) → d = G.s0 u) ∧
      (x' (u, G.s0 u) = x' (u, G.s1 u) + 1 → d = G.s1 u) := by
    intro hsame; have hp := hx.parity u; simp only [lueNext] at hud
    split_ifs at hud with hne hpos0
    · simp only [Option.some.injEq] at hud
      exact ⟨fun _ => hud.symm, fun h1 => by
        subst hud; simp only [x', unitEdge, Prod.mk.injEq, true_and, ↓reduceIte,
          Ne.symm hsame] at h1; omega⟩
    · simp only [Option.some.injEq] at hud; push Not at hne
      exact ⟨fun h0 => by
        subst hud; simp only [x', unitEdge, Prod.mk.injEq, true_and, ↓reduceIte, hsame] at h0
        omega, fun _ => hud.symm⟩
  exact ⟨hsf, hadd, htot, hlue, hnext⟩

/-- Every switching flow `x` from `o` to `d` satisfying `IsLueValid (lueNext x) d` equals
`runProfile o (totalFlow G x)` (and `v_t = d`). -/
private theorem eq_runProfile_of_isLueValid {G : SwitchGraph V} {o : V} :
    ∀ (t : ℕ) {d : V} {x : V × V → ℕ},
      G.totalFlow x = t → G.IsSwitchingFlow o d x →
      FuncDigraph.IsLueValid (G.lueNext x) d →
      x = G.runProfile o t ∧ (G.runFrom o t).1 = d
  | 0, d, x, ht, hx, _ => by
    have hx0 : x = fun _ => 0 := funext fun e => by
      by_cases he : e ∈ G.edges
      · exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp ht e
          (mem_edgeFinset.mpr he)
      · exact hx.supported e he
    have h0 : G.IsSwitchingFlow o o x := by
      rw [hx0, ← G.runProfile_zero o]; exact G.runProfile_isSwitchingFlow o 0
    obtain rfl : o = d := h0.currentVertex_unique hx
    exact ⟨hx0.trans (G.runProfile_zero o).symm, rfl⟩
  | t + 1, d, x, ht, hx, hlue => by
    have hne : ∃ e, 0 < x e := by
      by_contra hall; push Not at hall
      have h0 : G.totalFlow x = 0 :=
        Finset.sum_eq_zero fun e _ => Nat.eq_zero_of_le_zero (hall e)
      omega
    obtain ⟨u, hud, hcyc⟩ : ∃ u, G.lueNext x u = some d ∧
        (FuncDigraph.OnCycle (G.lueNext x) d → FuncDigraph.OnCycle (G.lueNext x) u) :=
      hlue.elim
        (fun hac => let ⟨u, h, _⟩ := existsUnique_lue_pred_of_isAcyclic hx hac hne
          ⟨u, h, fun hc => (hac d hc).elim⟩)
        (fun ⟨hcd, _⟩ => let ⟨u, ⟨hcu, h⟩, _⟩ := FuncDigraph.existsUnique_cycle_pred hcd
          ⟨u, h, fun _ => hcu⟩)
    obtain ⟨hsf', hadd, htot, ⟨opt, hopt⟩, hnext⟩ := decrement_lue_edge hx hud
    have hlue' : FuncDigraph.IsLueValid (G.lueNext fun e => x e - unitEdge (u, d) e) u := by
      rw [hopt]; exact FuncDigraph.isLueValid_update_pred hlue hcyc opt
    obtain ⟨hx', hvt⟩ := eq_runProfile_of_isLueValid t (by omega) hsf' hlue'
    have hvt1 : (G.runFrom o (t + 1)).1 = d := by
      have hsr : G.runFrom o (t + 1) = G.step (G.runFrom o t) := G.run_succ (o, initSwitch) t
      rw [hsr]; simp only [step, hvt]
      by_cases hsame : G.s0 u = G.s1 u
      · obtain ⟨hmem, -⟩ := hx.lueNext_pos_and_mem hud
        rcases mem_edges_iff.mp hmem with rfl | rfl
        · cases (G.runFrom o t).2 u <;> [rfl; exact hsame.symm]
        · cases (G.runFrom o t).2 u <;> [exact hsame; rfl]
      · have hinv := G.runProfile_switch_inv o t u hsame
        rw [← hx'] at hinv
        obtain ⟨hn0, hn1⟩ := hnext hsame
        cases hqb : (G.runFrom o t).2 u <;> rw [hqb] at hinv
        · simp only [↓reduceIte] at hinv; exact (hn0 hinv).symm
        · simp only [Bool.true_eq_false, ↓reduceIte] at hinv; exact (hn1 hinv).symm
    refine ⟨funext fun e => ?_, hvt1⟩
    rw [runProfile_succ, hvt, hvt1, ← hx', hadd e]

/-- **Gärtner et al. run-like switching-flow characterization (ICALP 2018):** for a switching flow
`x` on `G` from `o` to `d`, there exists a unique `t : ℕ` with `x = runProfile o t` if and only if
the last-used-edge graph `G*_x` is either acyclic or contains a unique directed cycle and `d` lies
on this cycle (two mutually exclusive conditions). -/
theorem existsUnique_runProfile_eq_iff {G : SwitchGraph V} {o d : V} {x : V × V → ℕ}
    (hx : G.IsSwitchingFlow o d x) :
    (∃! t : ℕ, x = G.runProfile o t) ↔ FuncDigraph.IsLueValid (G.lueNext x) d := by
  constructor
  · rintro ⟨t, rfl, -⟩
    have hd : d = (G.runFrom o t).1 :=
      hx.currentVertex_unique (G.runProfile_isSwitchingFlow o t)
    subst hd
    exact G.runProfile_isLueValid o t
  · intro hlue
    refine ⟨G.totalFlow x, (eq_runProfile_of_isLueValid (G.totalFlow x) rfl hx hlue).1,
      fun t' ht' => ?_⟩
    rw [ht', G.totalFlow_runProfile]

/-- `IsRunLike` coincides with `IsLueValid` for any switching flow `x` from `o` to `d`. -/
theorem isRunLike_iff_isLueValid {G : SwitchGraph V} {o d : V} {x : V × V → ℕ}
    (hx : G.IsSwitchingFlow o d x) :
    G.IsRunLike o x ↔ FuncDigraph.IsLueValid (G.lueNext x) d := by
  rw [← existsUnique_runProfile_eq_iff hx]
  exact ⟨fun ⟨t, ht⟩ => ⟨t, ht, fun t' ht' => by
      simpa only [totalFlow_runProfile] using congrArg G.totalFlow (ht'.symm.trans ht)⟩,
    fun ⟨t, ht, _⟩ => ⟨t, ht⟩⟩

omit [Fintype V] in
/-- **Gärtner et al. last-used-edge theorem (ICALP 2018, Lemma 16):** for any positive time
`1 ≤ t`, letting `x = runProfile o t`, `u = v_{t-1}`, and `d = v_t`, the edge `(u, d)` belongs to
`lueEdges x`, and either `(u, d)` is the unique incoming edge to `d` in `lueEdges x` or `G*_x`
contains a unique directed cycle and `(u, d)` is the unique edge incoming to `d` on that cycle. -/
theorem lastUsedEdge_spec [Finite V] (G : SwitchGraph V) (o : V) {t : ℕ} (ht : 1 ≤ t) :
    let x := G.runProfile o t
    let u := (G.runFrom o (t - 1)).1
    let d := (G.runFrom o t).1
    (u, d) ∈ G.lueEdges x ∧
      ((∀ u', (u', d) ∈ G.lueEdges x → u' = u) ∨
        (FuncDigraph.HasUniqueCycleThrough (G.lueNext x) d ∧
          FuncDigraph.OnCycle (G.lueNext x) u ∧
          ∀ u', FuncDigraph.OnCycle (G.lueNext x) u' → (u', d) ∈ G.lueEdges x → u' = u)) := by
  let _ := Fintype.ofFinite V
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set x := G.runProfile o (m + 1)
  set u := (G.runFrom o m).1
  set d := (G.runFrom o (m + 1)).1
  have hud_step : G.lueNext x u = some d := by
    change G.lueNext (G.runProfile o (m + 1)) u = some d
    rw [G.lueNext_runProfile_succ o m, Function.update_self]
  refine ⟨mem_lueEdges_iff_step.mpr hud_step, ?_⟩
  rcases G.runProfile_isLueValid o (m + 1) with hac | hcyc
  · left
    have hne : ∃ e, 0 < x e := by
      by_contra hall; push Not at hall
      have h0 : G.totalFlow x = 0 := Finset.sum_eq_zero fun e _ => Nat.eq_zero_of_le_zero (hall e)
      have h1 : G.totalFlow x = m + 1 := G.totalFlow_runProfile o (m + 1)
      omega
    obtain ⟨u₀, _, huniq⟩ :=
      existsUnique_lue_pred_of_isAcyclic (G.runProfile_isSwitchingFlow o (m + 1)) hac hne
    intro u' hu'
    exact (huniq u' (mem_lueEdges_iff_step.mp hu')).trans (huniq u hud_step).symm
  · right
    have hu_on : FuncDigraph.OnCycle (G.lueNext x) u := by
      have hac0 : FuncDigraph.IsAcyclic (Function.update (G.lueNext (G.runProfile o m)) u none) :=
        FuncDigraph.isAcyclic_update_none (G.runProfile_isLueValid o m)
      have hdu : Relation.ReflTransGen (FuncDigraph.Step (G.lueNext x)) d u := by
        obtain ⟨k, hk1, hkd⟩ := FuncDigraph.transGen_iff_exists_iter.mp hcyc.1
        have heq_next : G.lueNext x =
            Function.update (Function.update (G.lueNext (G.runProfile o m)) u none) u (some d) := by
          simp only [x, lueNext_runProfile_succ, Function.update_idem, u, d]
        by_cases hhit : ∃ r < k, FuncDigraph.iter (G.lueNext x) r d = some u
        · obtain ⟨r, -, hru⟩ := hhit
          exact FuncDigraph.reflTransGen_iff_exists_iter.mpr ⟨r, hru⟩
        · exfalso
          push Not at hhit
          rw [heq_next] at hkd hhit
          exact hac0 d (FuncDigraph.transGen_iff_exists_iter.mpr
            ⟨k, hk1, FuncDigraph.iter_eq_of_forall_ne hkd hhit⟩)
      exact Relation.TransGen.head' hud_step hdu
    obtain ⟨u₀, -, huniq⟩ := FuncDigraph.existsUnique_cycle_pred hcyc.1
    refine ⟨hcyc, hu_on, fun u' hu'_cyc hu'_edge => ?_⟩
    exact (huniq u' ⟨hu'_cyc, mem_lueEdges_iff_step.mp hu'_edge⟩).trans
      (huniq u ⟨hu_on, hud_step⟩).symm

/-- Polynomial `p(n) = 2n` bounding binary bit-lengths of run-like switching-flow witnesses. -/
noncomputable def witnessPoly : Polynomial ℕ := 2 * Polynomial.X

@[simp]
theorem witnessPoly_eval (n : ℕ) : witnessPoly.eval n = 2 * n := by
  simp only [witnessPoly, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]

/-- State-space cardinality bound `n · 2^n ≤ 2^{2n}`. -/
theorem card_state_le_two_pow_witnessPoly (n : ℕ) : n * 2 ^ n ≤ 2 ^ (2 * n) := by
  calc n * 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]

/-- If a deterministic sequence `run γ₀` runs for more than `|V| · 2^{|V|}` steps without hitting
any dead end, it repeats a state and therefore never terminates. -/
theorem not_terminates_of_not_deadEnd_at (G : SwitchGraph V) (γ₀ : State V) {t : ℕ}
    (ht : Fintype.card V * 2 ^ Fintype.card V < t)
    (hnd : (G.run γ₀ t).1 ∉ G.deadEnds) :
    ¬G.Terminates γ₀ := by
  have hcard : Fintype.card (State V) = Fintype.card V * 2 ^ Fintype.card V := by
    simp only [State, SwitchPos, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool]
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card (State V) + 1) => G.run γ₀ k.val)
    (by simp only [Fintype.card_fin]; omega)
  have hpair : ∃ a b : ℕ, a < b ∧ b ≤ t ∧ G.run γ₀ a = G.run γ₀ b := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact ⟨i.val, j.val, h, by omega, heq⟩
    · exact ⟨j.val, i.val, h, by omega, heq.symm⟩
  obtain ⟨a, b, hab, hbt, hab_eq⟩ := hpair
  have hperiod : ∀ s : ℕ, G.run γ₀ (a + s) = G.run γ₀ (a + s % (b - a)) := by
    have hstep : ∀ s : ℕ, G.run γ₀ (a + (s + (b - a))) = G.run γ₀ (a + s) := fun s => by
      have hab' : G.step^[b] γ₀ = G.step^[a] γ₀ := hab_eq.symm
      simp only [run]
      rw [show a + (s + (b - a)) = s + b by omega, Function.iterate_add_apply,
        hab', ← Function.iterate_add_apply, show s + a = a + s by omega]
    intro s
    have hmul : ∀ q r : ℕ, G.run γ₀ (a + ((b - a) * q + r)) = G.run γ₀ (a + r) := by
      intro q r
      induction q with
      | zero => simp only [Nat.mul_zero, zero_add]
      | succ q ih =>
        rw [show (b - a) * (q + 1) + r = ((b - a) * q + r) + (b - a) by ring, hstep, ih]
    conv_lhs => rw [← Nat.div_add_mod s (b - a)]
    exact hmul (s / (b - a)) (s % (b - a))
  rintro ⟨w, hw⟩
  have hw_de : w ∈ G.deadEnds := mem_deadEnds_of_terminatesAt hw
  obtain ⟨s, hs⟩ := hw
  let m := max s a
  have hwm : (G.run γ₀ m).1 = w := hs m (le_max_left _ _)
  have hma : a ≤ m := le_max_right _ _
  have hrep : G.run γ₀ m = G.run γ₀ (a + (m - a) % (b - a)) := by
    simpa only [Nat.add_sub_cancel' hma] using hperiod (m - a)
  have hr_lt : (m - a) % (b - a) < b - a := Nat.mod_lt (m - a) (by omega)
  have hwt := run_fst_eq_of_mem_deadEnds hw_de (show _ = w from hrep ▸ hwm) (i := t) (by omega)
  exact hnd (hwt ▸ hw_de)

/-- **Dohrau–Gärtner termination witness theorem (part 1):** for any switch graph `G` and vertices
`o, d ∈ V` with `d ∈ DE`, the run from `(o, q⁰)` terminates at `d` iff there exists a run-like
switching flow `x` on `G` from `o` to `d` with `x e ≤ 2 ^ (2 * |V|)` for every `e ∈ E`. -/
theorem terminatesAt_iff_exists_bounded_runLike (G : SwitchGraph V) (o d : V)
    (hd : d ∈ G.deadEnds) :
    G.TerminatesAt (o, initSwitch) d ↔
      ∃ x : V × V → ℕ, G.IsSwitchingFlow o d x ∧ G.IsRunLike o x ∧
        ∀ e ∈ G.edges, x e ≤ 2 ^ witnessPoly.eval (Fintype.card V) := by
  constructor
  · intro hterm
    classical
    have hex : ∃ t : ℕ, (G.runFrom o t).1 = d :=
      (terminatesAt_iff_hits_of_mem_deadEnds hd).mp hterm
    let T := Nat.find hex
    have hT : (G.runFrom o T).1 = d := Nat.find_spec hex
    have hT_le : T ≤ Fintype.card V * 2 ^ Fintype.card V := by
      by_contra hgt
      have hcard : Fintype.card (State V) = Fintype.card V * 2 ^ Fintype.card V := by
        simp only [State, SwitchPos, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool]
      obtain ⟨i, j, hij, heq'⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun k : Fin (Fintype.card (State V) + 1) => G.runFrom o k.val)
        (by simp only [Fintype.card_fin]; omega)
      have hsh : ∀ a b : ℕ, a < b → b ≤ T → G.runFrom o a = G.runFrom o b → False := by
        intro a b hab hbT hab_eq
        have hs : G.runFrom o (T - (b - a)) = G.runFrom o T := by
          unfold runFrom run at hab_eq ⊢
          calc G.step^[T - (b - a)] (o, initSwitch)
              = G.step^[T - b] (G.step^[a] (o, initSwitch)) := by
                rw [← Function.iterate_add_apply, show T - b + a = T - (b - a) by omega]
            _ = G.step^[T - b] (G.step^[b] (o, initSwitch)) := congrArg _ hab_eq
            _ = G.step^[T] (o, initSwitch) := by
                rw [← Function.iterate_add_apply, show T - b + b = T by omega]
        exact Nat.find_min hex (by omega) ((congrArg Prod.fst hs).trans hT)
      have hgt' : Fintype.card V * 2 ^ Fintype.card V < T := lt_of_not_ge hgt
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · exact hsh i.val j.val h (by omega) heq'
      · exact hsh j.val i.val h (by omega) heq'.symm
    refine ⟨G.runProfile o T, hT ▸ G.runProfile_isSwitchingFlow o T, ⟨T, rfl⟩, fun e he => ?_⟩
    rw [witnessPoly_eval]
    have hle_tot : G.runProfile o T e ≤ G.totalFlow (G.runProfile o T) :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_edgeFinset.mpr he)
    rw [G.totalFlow_runProfile] at hle_tot
    exact hle_tot.trans (hT_le.trans (card_state_le_two_pow_witnessPoly _))
  · rintro ⟨x, hsf, ⟨t, rfl⟩, -⟩
    have hvt : (G.runFrom o t).1 = d :=
      (G.runProfile_isSwitchingFlow o t).currentVertex_unique hsf
    exact (terminatesAt_iff_hits_of_mem_deadEnds hd).mpr ⟨t, hvt⟩

/-- **Dohrau–Gärtner non-termination witness theorem (part 2):** for any switch graph `G` and start
vertex `o ∈ V`, the run from `(o, q⁰)` fails to terminate iff there exist `d' ∈ V \ DE`, a
run-like switching flow `x` from `o` to `d'`, and an incoming edge `e' = (u, d') ∈ E` such that
`x e' = 2 ^ (2 * |V|) + 1` and `x e ≤ 2 ^ (2 * |V|)` for all `e ∈ E \ {e'}`. -/
theorem not_terminates_iff_exists_overflow_runLike (G : SwitchGraph V) (o : V) :
    ¬G.Terminates (o, initSwitch) ↔
      ∃ (d' : V) (x : V × V → ℕ) (u : V),
        d' ∉ G.deadEnds ∧ G.IsSwitchingFlow o d' x ∧ G.IsRunLike o x ∧
        (u, d') ∈ G.edges ∧
        x (u, d') = 2 ^ witnessPoly.eval (Fintype.card V) + 1 ∧
        ∀ e ∈ G.edges, e ≠ (u, d') → x e ≤ 2 ^ witnessPoly.eval (Fintype.card V) := by
  set B := 2 ^ witnessPoly.eval (Fintype.card V)
  constructor
  · intro hnt
    classical
    have hex : ∃ t : ℕ, ∃ e ∈ G.edgeFinset, B + 1 ≤ G.runProfile o t e := by
      let T := G.edgeFinset.card * B + 1
      refine ⟨T, ?_⟩
      by_contra hall
      push Not at hall
      have hsum : G.totalFlow (G.runProfile o T) ≤ G.edgeFinset.card * B := by
        simpa only [totalFlow, Finset.sum_const, smul_eq_mul] using
          Finset.sum_le_sum fun e he => Nat.le_of_lt_succ (hall e he)
      rw [G.totalFlow_runProfile] at hsum
      omega
    let T := Nat.find hex
    have hTspec : ∃ e ∈ G.edgeFinset, B + 1 ≤ G.runProfile o T e := Nat.find_spec hex
    obtain ⟨e₀, he₀, hBe₀⟩ := hTspec
    have hTpos : 0 < T := Nat.pos_of_ne_zero fun h0 => by
      have hBe0' : B + 1 ≤ G.runProfile o 0 e₀ := by simpa only [h0] using hBe₀
      rw [show G.runProfile o 0 e₀ = 0 from congrFun (G.runProfile_zero o) e₀] at hBe0'
      exact Nat.not_succ_le_zero B hBe0'
    obtain ⟨m, hm⟩ : ∃ m, T = m + 1 := ⟨T - 1, by omega⟩
    have hprev : ∀ e ∈ G.edgeFinset, G.runProfile o m e ≤ B := fun e he => by
      by_contra hgt
      exact Nat.find_min hex (show m < T by omega) ⟨e, he, by omega⟩
    let u := (G.runFrom o m).1
    let d' := (G.runFrom o (m + 1)).1
    have he₀_eq : e₀ = (u, d') := by
      by_contra hne
      have hval : G.runProfile o T e₀ = G.runProfile o m e₀ := by
        rw [hm, runProfile_succ]; simp only [unitEdge, hne, ↓reduceIte, add_zero, u, d']
      have hp0 : G.runProfile o m e₀ ≤ B := hprev e₀ he₀
      omega
    have hval_ud : G.runProfile o (m + 1) (u, d') = B + 1 := by
      have hle := hprev (u, d') (he₀_eq ▸ he₀)
      have hge : B + 1 ≤ G.runProfile o (m + 1) (u, d') := by rw [← hm, ← he₀_eq]; exact hBe₀
      have hinc : G.runProfile o (m + 1) (u, d') = G.runProfile o m (u, d') + 1 := by
        rw [runProfile_succ]; simp only [unitEdge, ↓reduceIte, u, d']
      omega
    have hd'_nd : d' ∉ G.deadEnds := fun hde =>
      hnt ⟨d', (terminatesAt_iff_hits_of_mem_deadEnds hde).mpr ⟨m + 1, rfl⟩⟩
    refine ⟨d', G.runProfile o (m + 1), u, hd'_nd, G.runProfile_isSwitchingFlow o (m + 1),
      ⟨m + 1, rfl⟩, G.run_edge (o, initSwitch) m, hval_ud, fun e he hne => ?_⟩
    rw [runProfile_succ]
    simp only [unitEdge, hne, ↓reduceIte, add_zero, u, d']
    exact hprev e (mem_edgeFinset.mpr he)
  · rintro ⟨d', x, u, hd'_nd, hsf, ⟨t, rfl⟩, hud_mem, hx_ud, _⟩
    have hvt : (G.runFrom o t).1 = d' := (G.runProfile_isSwitchingFlow o t).currentVertex_unique hsf
    have ht_ge : B + 1 ≤ t := by
      rw [← G.totalFlow_runProfile o t, ← hx_ud]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_edgeFinset.mpr hud_mem)
    have hcard_le : Fintype.card V * 2 ^ Fintype.card V ≤ B := by
      simp only [B, witnessPoly_eval]; exact card_state_le_two_pow_witnessPoly (Fintype.card V)
    exact not_terminates_of_not_deadEnd_at G (o, initSwitch) (t := t) (by omega) (hvt ▸ hd'_nd)

/-- Concrete non-vacuity check on a 3-vertex switch graph whose run flips vertex `0` before
terminating at dead end `2`. -/
example :
    let G : SwitchGraph (Fin 3) :=
      { s0 := fun i => if i = 0 then 1 else if i = 1 then 0 else 2
        s1 := fun i => if i = 0 then 2 else if i = 1 then 0 else 2 }
    G.TerminatesAt (0, initSwitch) 2 ∧ (2 : Fin 3) ∈ G.deadEnds := by
  intro G
  have hde : (2 : Fin 3) ∈ G.deadEnds := ⟨rfl, rfl⟩
  exact ⟨(terminatesAt_iff_hits_of_mem_deadEnds hde).mpr ⟨3, rfl⟩, hde⟩

end SwitchingFlow

end SwitchGraph

end PaperLib
