/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.EdgeEnds

/-!
# Infinite Eulerian Trails, Necessary Conditions, and Double-Line Counterexamples

This module introduces one-way (`ℕ`-indexed) and two-way (`ℤ`-indexed) infinite Eulerian trails on
multigraphs (`Graph.IsOneWayEulerianTrail`, `Graph.HasOneWayEulerianTrail`,
`Graph.IsTwoWayEulerianTrail`, `Graph.HasTwoWayEulerianTrail`), relates their finite prefixes and
intervals to finite trails (`Graph.oneWayPrefixWalk`, `Graph.twoWayIntervalWalk`), formulates the
Erdős--Grünwald--Vázsonyi degree, edge-end, and even-subgraph non-separation conditions
(`Graph.SatisfiesEulerOne`, `Graph.SatisfiesEulerTwo`) together with their locally finite
specializations, proves complete necessity of these conditions for connected multigraphs, and
constructs domain-authentic witnesses (`Graph.bouquet` on `ℕ`, `Graph.intLineGraph`, and the
even two-ended `Graph.doubleIntLineGraph` admitting no two-way Eulerian trail).

## Main declarations

* `Graph.IsOneWayEulerianTrail`, `Graph.HasOneWayEulerianTrail`, `Graph.oneWayPrefixWalk`:
  `ℕ`-indexed infinite Eulerian trails and finite prefix trail extraction.
* `Graph.IsTwoWayEulerianTrail`, `Graph.HasTwoWayEulerianTrail`, `Graph.twoWayIntervalWalk`:
  `ℤ`-indexed bi-infinite Eulerian trails and finite interval trail extraction.
* `Graph.SatisfiesEulerOne`, `Graph.SatisfiesEulerTwo`,
  `Graph.satisfiesEulerOne_iff_of_locallyFinite`, `Graph.satisfiesEulerTwo_iff_of_locallyFinite`:
  Erdős--Grünwald--Vázsonyi structural conditions and locally finite simplifications.
* `Graph.IsOneWayEulerianTrail.satisfiesEulerOne`, `Graph.HasOneWayEulerianTrail.satisfiesEulerOne`,
  `Graph.IsTwoWayEulerianTrail.satisfiesEulerTwo`,
  `Graph.HasTwoWayEulerianTrail.satisfiesEulerTwo`: necessity of `SatisfiesEulerOne` and
  `SatisfiesEulerTwo` on connected multigraphs.
* `Graph.hasOneWayEulerianTrail_bouquet_nat_univ`, `Graph.hasTwoWayEulerianTrail_bouquet_nat_univ`,
  `Graph.intLineGraph`, `Graph.hasTwoWayEulerianTrail_intLineGraph`,
  `Graph.not_hasOneWayEulerianTrail_intLineGraph`, `Graph.doubleIntLineGraph`,
  `Graph.not_satisfiesEulerTwo_doubleIntLineGraph`,
  `Graph.not_hasTwoWayEulerianTrail_doubleIntLineGraph`: positive and sharpness witnesses.

## References

* Nicanor Carrasco-Vargas, Valentino Delle Rose, Cristóbal Rojas, *Paths, Ends and The
  Separation Problem for Infinite Graphs*, arXiv:2409.03113 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Set Function
open scoped Graph SimpleGraph Sym2

universe u v

namespace Graph

/-! ### 1. One-Way and Two-Way Infinite Eulerian Trails and Finite Subtrails -/

variable {α : Type u} {β : Type v}

/-- `(v, e)` is a one-way (`ℕ`-indexed) infinite Eulerian trail of `G` if each `e n` links `v n` to
`v (n + 1)` in `G`, `e` is injective, and `Set.range e = E(G)`. -/
def IsOneWayEulerianTrail (G : Graph α β) (v : ℕ → α) (e : ℕ → β) : Prop :=
  (∀ n : ℕ, G.IsLink (e n) (v n) (v (n + 1))) ∧ Function.Injective e ∧ Set.range e = E(G)

/-- Unfolding characterization of `Graph.IsOneWayEulerianTrail`. -/
theorem isOneWayEulerianTrail_def (G : Graph α β) (v : ℕ → α) (e : ℕ → β) :
    G.IsOneWayEulerianTrail v e ↔
      (∀ n : ℕ, G.IsLink (e n) (v n) (v (n + 1))) ∧ Function.Injective e ∧ Set.range e = E(G) :=
  Iff.rfl

/-- `G` admits a one-way infinite Eulerian trail if some `(v, e)` satisfies
`G.IsOneWayEulerianTrail v e`. -/
def HasOneWayEulerianTrail (G : Graph α β) : Prop :=
  ∃ (v : ℕ → α) (e : ℕ → β), G.IsOneWayEulerianTrail v e

/-- Unfolding characterization of `Graph.HasOneWayEulerianTrail`. -/
theorem hasOneWayEulerianTrail_def (G : Graph α β) :
    G.HasOneWayEulerianTrail ↔ ∃ (v : ℕ → α) (e : ℕ → β), G.IsOneWayEulerianTrail v e := Iff.rfl

/-- Finite prefix walk from `v 0` to `v N` of an `ℕ`-indexed edge-vertex sequence. -/
def oneWayPrefixWalk {G : Graph α β} {v : ℕ → α} {e : ℕ → β}
    (hl : ∀ n : ℕ, G.IsLink (e n) (v n) (v (n + 1))) : (N : ℕ) → G.Walk (v 0) (v N)
  | 0 => .nil
  | N + 1 => (oneWayPrefixWalk hl N).append (hl N).toWalk

@[simp, grind =] theorem oneWayPrefixWalk_zero {G : Graph α β} {v : ℕ → α} {e : ℕ → β}
    (hl : ∀ n : ℕ, G.IsLink (e n) (v n) (v (n + 1))) : oneWayPrefixWalk hl 0 = .nil := (rfl)

@[simp, grind =] theorem oneWayPrefixWalk_succ {G : Graph α β} {v : ℕ → α} {e : ℕ → β}
    (hl : ∀ n : ℕ, G.IsLink (e n) (v n) (v (n + 1))) (N : ℕ) :
    oneWayPrefixWalk hl (N + 1) = (oneWayPrefixWalk hl N).append (hl N).toWalk := (rfl)

@[simp, grind =] theorem edges_oneWayPrefixWalk {G : Graph α β} {v : ℕ → α} {e : ℕ → β}
    (hl : ∀ n : ℕ, G.IsLink (e n) (v n) (v (n + 1))) (N : ℕ) :
    (oneWayPrefixWalk hl N).edges = (List.range N).map e := by
  induction N with
  | zero => simp
  | succ N ih => rw [oneWayPrefixWalk_succ, Walk.edges_append, ih, IsLink.edges_toWalk,
      List.range_succ, List.map_append, List.map_singleton]

@[simp, grind =] theorem length_oneWayPrefixWalk {G : Graph α β} {v : ℕ → α} {e : ℕ → β}
    (hl : ∀ n : ℕ, G.IsLink (e n) (v n) (v (n + 1))) (N : ℕ) :
    (oneWayPrefixWalk hl N).length = N := by
  rw [← Walk.length_edges, edges_oneWayPrefixWalk, List.length_map, List.length_range]

/-- Every finite prefix of an injective `ℕ`-indexed walk is a trail. -/
theorem isTrail_oneWayPrefixWalk {G : Graph α β} {v : ℕ → α} {e : ℕ → β}
    (hl : ∀ n : ℕ, G.IsLink (e n) (v n) (v (n + 1))) (hinj : Function.Injective e) (N : ℕ) :
    (oneWayPrefixWalk hl N).IsTrail :=
  (Walk.isTrail_def _).mpr <| (edges_oneWayPrefixWalk hl N) ▸ (List.nodup_range.map hinj)

/-- `(v, e)` is a two-way (`ℤ`-indexed) infinite Eulerian trail of `G` if each `e n` links `v n` to
`v (n + 1)` in `G`, `e` is injective, and `Set.range e = E(G)`. -/
def IsTwoWayEulerianTrail (G : Graph α β) (v : ℤ → α) (e : ℤ → β) : Prop :=
  (∀ n : ℤ, G.IsLink (e n) (v n) (v (n + 1))) ∧ Function.Injective e ∧ Set.range e = E(G)

/-- Unfolding characterization of `Graph.IsTwoWayEulerianTrail`. -/
theorem isTwoWayEulerianTrail_def (G : Graph α β) (v : ℤ → α) (e : ℤ → β) :
    G.IsTwoWayEulerianTrail v e ↔
      (∀ n : ℤ, G.IsLink (e n) (v n) (v (n + 1))) ∧ Function.Injective e ∧ Set.range e = E(G) :=
  Iff.rfl

/-- `G` admits a two-way infinite Eulerian trail if some `(v, e)` satisfies
`G.IsTwoWayEulerianTrail v e`. -/
def HasTwoWayEulerianTrail (G : Graph α β) : Prop :=
  ∃ (v : ℤ → α) (e : ℤ → β), G.IsTwoWayEulerianTrail v e

/-- Unfolding characterization of `Graph.HasTwoWayEulerianTrail`. -/
theorem hasTwoWayEulerianTrail_def (G : Graph α β) :
    G.HasTwoWayEulerianTrail ↔ ∃ (v : ℤ → α) (e : ℤ → β), G.IsTwoWayEulerianTrail v e := Iff.rfl

private def twoWayStepWalk {G : Graph α β} {v : ℤ → α} {e : ℤ → β}
    (hl : ∀ n : ℤ, G.IsLink (e n) (v n) (v (n + 1))) (a : ℤ) : (k : ℕ) → G.Walk (v a) (v (a + k))
  | 0 => (.nil : G.Walk (v a) (v a)).copy rfl (by simp)
  | k + 1 =>
    ((twoWayStepWalk hl a k).append (hl (a + k)).toWalk).copy rfl (congrArg v (by push_cast; omega))

private theorem edges_twoWayStepWalk {G : Graph α β} {v : ℤ → α} {e : ℤ → β}
    (hl : ∀ n : ℤ, G.IsLink (e n) (v n) (v (n + 1))) (a : ℤ) (k : ℕ) :
    (twoWayStepWalk hl a k).edges = (List.range k).map fun i : ℕ ↦ e (a + i) := by
  induction k with
  | zero => simp [twoWayStepWalk]
  | succ k ih => rw [twoWayStepWalk, Walk.edges_copy, Walk.edges_append, ih, IsLink.edges_toWalk,
      List.range_succ, List.map_append, List.map_singleton]

/-- Finite interval walk from `v a` to `v b` (`a ≤ b` in `ℤ`) of a `ℤ`-indexed walk. -/
def twoWayIntervalWalk {G : Graph α β} {v : ℤ → α} {e : ℤ → β}
    (hl : ∀ n : ℤ, G.IsLink (e n) (v n) (v (n + 1))) {a b : ℤ} (hab : a ≤ b) :
    G.Walk (v a) (v b) :=
  (twoWayStepWalk hl a (b - a).toNat).copy rfl (congrArg v (by omega))

@[simp, grind =] theorem edges_twoWayIntervalWalk {G : Graph α β} {v : ℤ → α} {e : ℤ → β}
    (hl : ∀ n : ℤ, G.IsLink (e n) (v n) (v (n + 1))) {a b : ℤ} (hab : a ≤ b) :
    (twoWayIntervalWalk hl hab).edges =
      (List.range (b - a).toNat).map fun i : ℕ ↦ e (a + i) := by
  rw [twoWayIntervalWalk, Walk.edges_copy, edges_twoWayStepWalk]

@[simp, grind =] theorem length_twoWayIntervalWalk {G : Graph α β} {v : ℤ → α} {e : ℤ → β}
    (hl : ∀ n : ℤ, G.IsLink (e n) (v n) (v (n + 1))) {a b : ℤ} (hab : a ≤ b) :
    (twoWayIntervalWalk hl hab).length = (b - a).toNat := by
  rw [← Walk.length_edges, edges_twoWayIntervalWalk, List.length_map, List.length_range]

theorem mem_edges_twoWayIntervalWalk_iff {G : Graph α β} {v : ℤ → α} {e : ℤ → β}
    (hl : ∀ n : ℤ, G.IsLink (e n) (v n) (v (n + 1))) {a b : ℤ} (hab : a ≤ b) {f : β} :
    f ∈ (twoWayIntervalWalk hl hab).edges ↔ ∃ n : ℤ, a ≤ n ∧ n < b ∧ e n = f := by
  rw [edges_twoWayIntervalWalk, List.mem_map]
  refine ⟨fun ⟨i, hi, heq⟩ ↦ ?_, fun ⟨n, han, hnb, heq⟩ ↦ ?_⟩
  · have hi' := List.mem_range.mp hi; exact ⟨a + i, by omega, by omega, heq⟩
  · exact ⟨(n - a).toNat, List.mem_range.mpr (by omega),
      (congrArg e (show a + ((n - a).toNat : ℤ) = n by omega)).trans heq⟩

/-- Every finite interval walk `[a, b]` of an injective `ℤ`-indexed walk is a trail. -/
theorem isTrail_twoWayIntervalWalk {G : Graph α β} {v : ℤ → α} {e : ℤ → β}
    (hl : ∀ n : ℤ, G.IsLink (e n) (v n) (v (n + 1))) (hinj : Function.Injective e)
    {a b : ℤ} (hab : a ≤ b) : (twoWayIntervalWalk hl hab).IsTrail := by
  rw [Walk.isTrail_def, edges_twoWayIntervalWalk]
  exact List.nodup_range.map fun i j hij ↦ by have := hinj hij; omega

theorem IsOneWayEulerianTrail.infinite_edgeSet {G : Graph α β} {v : ℕ → α} {e : ℕ → β}
    (h : G.IsOneWayEulerianTrail v e) : E(G).Infinite :=
  h.2.2 ▸ Set.infinite_range_of_injective h.2.1

theorem IsOneWayEulerianTrail.countable_edgeSet {G : Graph α β} {v : ℕ → α} {e : ℕ → β}
    (h : G.IsOneWayEulerianTrail v e) : E(G).Countable := h.2.2 ▸ Set.countable_range e

theorem IsTwoWayEulerianTrail.infinite_edgeSet {G : Graph α β} {v : ℤ → α} {e : ℤ → β}
    (h : G.IsTwoWayEulerianTrail v e) : E(G).Infinite :=
  h.2.2 ▸ Set.infinite_range_of_injective h.2.1

theorem IsTwoWayEulerianTrail.countable_edgeSet {G : Graph α β} {v : ℤ → α} {e : ℤ → β}
    (h : G.IsTwoWayEulerianTrail v e) : E(G).Countable := h.2.2 ▸ Set.countable_range e

/-! ### 2. Erdős--Grünwald--Vázsonyi Structural Conditions -/

/-- **Erdős--Grünwald--Vázsonyi One-Way Condition**: `G` is connected with countable edge set,
`G.edgeEndCount = 1`, and either `G` has a unique vertex of finite odd degree (with all other
finite-incidence vertices of even degree) or `G` has at least one vertex of infinite incidence and
every finite-incidence vertex has even degree. -/
def SatisfiesEulerOne (G : Graph α β) : Prop :=
  G.Connected ∧ E(G).Countable ∧ G.edgeEndCount = 1 ∧
    ((∃! x, x ∈ V(G) ∧ (G.incidenceSet x).Finite ∧ Odd (G.degree x)) ∨
      ((∃ x ∈ V(G), (G.incidenceSet x).Infinite) ∧
        ∀ x ∈ V(G), (G.incidenceSet x).Finite → Even (G.degree x)))

/-- Unfolding characterization of `Graph.SatisfiesEulerOne`. -/
theorem satisfiesEulerOne_def (G : Graph α β) :
    G.SatisfiesEulerOne ↔
      G.Connected ∧ E(G).Countable ∧ G.edgeEndCount = 1 ∧
        ((∃! x, x ∈ V(G) ∧ (G.incidenceSet x).Finite ∧ Odd (G.degree x)) ∨
          ((∃ x ∈ V(G), (G.incidenceSet x).Infinite) ∧
            ∀ x ∈ V(G), (G.incidenceSet x).Finite → Even (G.degree x))) := Iff.rfl

/-- **Erdős--Grünwald--Vázsonyi Two-Way Condition**: `G` is connected with countable edge set, every
finite-incidence vertex has even degree, `G.edgeEndCount` is `1` or `2`, and deleting any finite
edge set `F ⊆ E(G)` whose induced subgraph `G.edgeInduce F` is even leaves a single infinite-edge
component (`G.infCompCount F = 1`). -/
def SatisfiesEulerTwo (G : Graph α β) : Prop :=
  G.Connected ∧ E(G).Countable ∧ (∀ x ∈ V(G), (G.incidenceSet x).Finite → Even (G.degree x)) ∧
    (G.edgeEndCount = 1 ∨ G.edgeEndCount = 2) ∧
    ∀ F : Set β, F ⊆ E(G) → F.Finite → (G.edgeInduce F).IsEven → G.infCompCount F = 1

/-- Unfolding characterization of `Graph.SatisfiesEulerTwo`. -/
theorem satisfiesEulerTwo_def (G : Graph α β) :
    G.SatisfiesEulerTwo ↔
      G.Connected ∧ E(G).Countable ∧ (∀ x ∈ V(G), (G.incidenceSet x).Finite → Even (G.degree x)) ∧
        (G.edgeEndCount = 1 ∨ G.edgeEndCount = 2) ∧
        ∀ F : Set β, F ⊆ E(G) → F.Finite → (G.edgeInduce F).IsEven → G.infCompCount F = 1 :=
  Iff.rfl

/-- On a locally finite multigraph, `SatisfiesEulerOne` reduces to connectedness, countable edge
set, `edgeEndCount = 1`, and a unique odd-degree vertex. -/
theorem satisfiesEulerOne_iff_of_locallyFinite {G : Graph α β}
    (hloc : ∀ x ∈ V(G), (G.incidenceSet x).Finite) :
    G.SatisfiesEulerOne ↔
      G.Connected ∧ E(G).Countable ∧ G.edgeEndCount = 1 ∧ ∃! x, x ∈ V(G) ∧ Odd (G.degree x) := by
  rw [satisfiesEulerOne_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hnoInf : ¬ ∃ x ∈ V(G), (G.incidenceSet x).Infinite := fun ⟨x, hx, hinf⟩ ↦ hinf (hloc x hx)
  have heq : (∃! x, x ∈ V(G) ∧ (G.incidenceSet x).Finite ∧ Odd (G.degree x)) ↔
      ∃! x, x ∈ V(G) ∧ Odd (G.degree x) :=
    existsUnique_congr fun x ↦
      ⟨fun ⟨hx, _, hodd⟩ ↦ ⟨hx, hodd⟩, fun ⟨hx, hodd⟩ ↦ ⟨hx, hloc x hx, hodd⟩⟩
  simp [hnoInf, heq]

/-- On a locally finite multigraph, `SatisfiesEulerTwo` reduces to connectedness, countable edge
set, `G.IsEven`, `edgeEndCount ∈ {1, 2}`, and even-subgraph non-separation. -/
theorem satisfiesEulerTwo_iff_of_locallyFinite {G : Graph α β}
    (hloc : ∀ x ∈ V(G), (G.incidenceSet x).Finite) :
    G.SatisfiesEulerTwo ↔
      G.Connected ∧ E(G).Countable ∧ G.IsEven ∧ (G.edgeEndCount = 1 ∨ G.edgeEndCount = 2) ∧
        ∀ F : Set β, F ⊆ E(G) → F.Finite → (G.edgeInduce F).IsEven → G.infCompCount F = 1 := by
  rw [satisfiesEulerTwo_def, isEven_def]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun h x hx ↦ ⟨hloc x hx, h x hx (hloc x hx)⟩, fun h x hx _ ↦ (h x hx).2⟩

/-! ### 3. Necessity of the Erdős--Grünwald--Vázsonyi Conditions -/

private theorem degree_parity_of_trail_covering_incidenceSet {G : Graph α β} {a b : α}
    {w : G.Walk a b} (hw : w.IsTrail) (hpos : 0 < w.length) :
    (∀ x : α, G.incidenceSet x ⊆ {f | f ∈ w.edges} → x ≠ a → x ≠ b → Even (G.degree x)) ∧
      (a ≠ b → G.incidenceSet a ⊆ {f | f ∈ w.edges} → Odd (G.degree a)) := by
  classical
  let Fw : Set β := {f | f ∈ w.edges}
  have hFw_fin : Fw.Finite :=
    w.edges.toFinset.finite_toSet.subset fun _ hf ↦ List.mem_toFinset.mpr hf
  let H := G.edgeInduce Fw
  let _ : Finite V(H) := (G.finite_vertexSet_edgeInduce hFw_fin).to_subtype
  let _ : Finite E(H) := (G.finite_edgeSet_edgeInduce hFw_fin).to_subtype
  have hmemH : ∀ e, e ∈ w.edges → e ∈ E(H) := fun e he ↦
    (G.edgeSet_edgeInduce Fw).symm ▸ ⟨w.edges_subset_edgeSet he, he⟩
  let wH : H.Walk a b := w.transfer (G.edgeInduce_le Fw) hmemH
  have hwH_eul : wH.IsEulerianTrail := wH.isEulerianTrail_def.mpr
    ⟨(Walk.isTrail_transfer _ w hmemH).mpr hw, fun e he ↦ by
      rw [Walk.edges_transfer]; exact ((G.edgeSet_edgeInduce Fw) ▸ he).2⟩
  have hdeg_eq : ∀ {x : α}, G.incidenceSet x ⊆ Fw → H.degree x = G.degree x := fun {x} hsub ↦ by
    have hfinG : (G.incidenceSet x).Finite := hFw_fin.subset hsub
    have hincH : H.incidenceSet x = G.incidenceSet x := by
      rw [incidenceSet_edgeInduce_eq_inter, inter_eq_left.mpr hsub]
    have hloopH : H.loopSet x = G.loopSet x := by
      rw [loopSet_edgeInduce_eq_inter,
        inter_eq_left.mpr ((G.loopSet_subset_incidenceSet x).trans hsub)]
    rw [H.degree_eq_ncard_add_ncard (hincH ▸ hfinG), G.degree_eq_ncard_add_ncard hfinG,
      hincH, hloopH]
  refine ⟨fun x hsub hxa hxb ↦ ?_, fun hab hsub ↦ ?_⟩
  · rw [← hdeg_eq hsub]
    by_cases hab : a = b
    · subst hab
      have haV : a ∈ V(H) := wH.support_subset_vertexSet_of_pos
        ((Walk.length_transfer _ w hmemH).symm ▸ hpos) a wH.start_mem_support
      have hEven : H.IsEven :=
        (H.hasEulerianCircuit_iff.mp (H.hasEulerianCircuit_def.mpr ⟨a, haV, wH, hwH_eul⟩)).2.2
      by_cases hxH : x ∈ V(H)
      · exact (H.isEven_def.mp hEven x hxH).2
      · rw [H.degree_eq_zero_of_notMem hxH]; exact Even.zero
    · have hoddSet := (H.exists_isEulerianTrail_iff_of_ne hab).mp ⟨wH, hwH_eul⟩ |>.2
      by_cases hxH : x ∈ V(H)
      · by_contra hnotEven
        have hxMem : x ∈ ({a, b} : Set α) := hoddSet ▸ ⟨hxH, Nat.not_even_iff_odd.mp hnotEven⟩
        rcases hxMem with rfl | rfl <;> contradiction
      · rw [H.degree_eq_zero_of_notMem hxH]; exact Even.zero
  · rw [← hdeg_eq hsub]
    have hoddSet := (H.exists_isEulerianTrail_iff_of_ne hab).mp ⟨wH, hwH_eul⟩ |>.2
    exact (hoddSet.symm ▸ mem_insert a {b} : a ∈ {z ∈ V(H) | Odd (H.degree z)}).2

private theorem reachable_deleteEdges_oneWay_tail {G : Graph α β} {v : ℕ → α} {e : ℕ → β}
    (hl : ∀ n : ℕ, G.IsLink (e n) (v n) (v (n + 1))) {F : Set β} {N : ℕ}
    (hNF : ∀ n ≥ N, e n ∉ F) :
    ∀ k : ℕ, (G.deleteEdges F).Reachable (v N) (v (N + k))
  | 0 => Reachable.refl ((vertexSet_deleteEdges G F).symm ▸ (hl N).left_mem)
  | k + 1 => (reachable_deleteEdges_oneWay_tail hl hNF k).trans
      (IsLink.reachable ((deleteEdges_isLink ..).mpr ⟨hl (N + k), hNF (N + k) (by omega)⟩))

/-- **Necessity for One-Way Infinite Eulerian Trails**: if `G` is connected and `(v, e)` is a
one-way infinite Eulerian trail of `G`, then `G.SatisfiesEulerOne`. -/
theorem IsOneWayEulerianTrail.satisfiesEulerOne {G : Graph α β} {v : ℕ → α} {e : ℕ → β}
    (hG : G.Connected) (h : G.IsOneWayEulerianTrail v e) : G.SatisfiesEulerOne := by
  classical
  obtain ⟨hl, hinj, hrange⟩ := h
  have hE_inf : E(G).Infinite := hrange ▸ Set.infinite_range_of_injective hinj
  have hex_bound : ∀ {S : Set β}, S ⊆ E(G) → S.Finite → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, e n ∉ S := by
    intro S _ hSfin; obtain ⟨B, hB⟩ := (hSfin.preimage hinj.injOn).bddAbove
    exact ⟨B + 1, by omega, fun n hn hmem ↦ by have := hB hmem; omega⟩
  have hEnd : G.edgeEndCount = 1 := by
    refine le_antisymm (edgeEndCount_le_iff.mpr fun F hFE hF ↦ ?_) (hG.one_le_edgeEndCount hE_inf)
    obtain ⟨N, _, hNF⟩ := hex_bound hFE hF
    have hvN : v N ∈ V(G.deleteEdges F) := (vertexSet_deleteEdges G F).symm ▸ (hl N).left_mem
    let C₀ := (G.deleteEdges F).connectedComponentOf (v N) hvN
    have htail_mem : ∀ n ≥ N, e n ∈ E(C₀.val) := fun n hn ↦ by
      have hr0 := reachable_deleteEdges_oneWay_tail hl hNF (n - N)
      have hr : (G.deleteEdges F).Reachable (v N) (v n) := by rwa [Nat.add_sub_of_le hn] at hr0
      exact C₀.property.isClosedSubgraph.closed
          ((deleteEdges_inc ..).mpr ⟨(hl n).inc_left, hNF n hn⟩)
        (((G.deleteEdges F).mem_vertexSet_connectedComponentOf_iff hvN).mpr hr)
    have heqC₀ : ∀ C : (G.deleteEdges F).ConnectedComponent, E(C.val).Infinite → C = C₀ := by
      intro C hCinf; by_contra hne
      have hsubC : E(C.val) ⊆ e '' {n : ℕ | n < N} := fun f hf ↦ by
        obtain ⟨n, rfl⟩ := hrange ▸ ((edgeSet_deleteEdges G F) ▸ C.property.le.edgeSet_mono hf).1
        refine ⟨n, ?_, rfl⟩; by_contra hn; simp only [mem_ofPred_eq, not_lt] at hn
        obtain ⟨u, _, hu⟩ := C.val.exists_isLink_of_mem_edgeSet hf
        obtain ⟨u', _, hu'⟩ := C₀.val.exists_isLink_of_mem_edgeSet (htail_mem n hn)
        rcases (hu.mono (C.property.le.trans deleteEdges_le)).left_eq_or_eq
          (hu'.mono (C₀.property.le.trans deleteEdges_le)) with h1 | h2
        · exact hne (ConnectedComponent.eq_of_mem_of_mem hu.left_mem (h1 ▸ hu'.left_mem))
        · exact hne (ConnectedComponent.eq_of_mem_of_mem hu.left_mem (h2 ▸ hu'.right_mem))
      exact hCinf (((finite_lt_nat N).image e).subset hsubC)
    have _ : Subsingleton {C : (G.deleteEdges F).ConnectedComponent // E(C.val).Infinite} :=
      ⟨fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ↦ Subtype.ext ((heqC₀ C₁ h₁).trans (heqC₀ C₂ h₂).symm)⟩
    rw [infCompCount_def]; exact ENat.card_le_one
  have heven_ne : ∀ x ∈ V(G), x ≠ v 0 → (G.incidenceSet x).Finite → Even (G.degree x) := by
    intro x _ hx0 hxfin
    obtain ⟨N, hN1, hNx⟩ := hex_bound (G.incidenceSet_subset_edgeSet x) hxfin
    have hsub : G.incidenceSet x ⊆ {f | f ∈ (oneWayPrefixWalk hl N).edges} := fun f hf ↦ by
      obtain ⟨n, rfl⟩ := hrange ▸ G.incidenceSet_subset_edgeSet x hf
      have hn : n < N := by by_contra hge; exact hNx n (not_lt.mp hge) hf
      rw [mem_ofPred_eq, edges_oneWayPrefixWalk]
      exact List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩
    have hxvN : x ≠ v N := fun heq ↦ hNx N le_rfl (heq ▸ (hl N).inc_left)
    exact (degree_parity_of_trail_covering_incidenceSet (isTrail_oneWayPrefixWalk hl hinj N)
      ((length_oneWayPrefixWalk hl N).symm ▸ hN1)).1 x hsub hx0 hxvN
  refine ⟨hG, hrange ▸ Set.countable_range e, hEnd, ?_⟩
  by_cases hv0_fin : (G.incidenceSet (v 0)).Finite
  · left
    obtain ⟨N, hN1, hNv0⟩ := hex_bound (G.incidenceSet_subset_edgeSet (v 0)) hv0_fin
    have hsub0 : G.incidenceSet (v 0) ⊆ {f | f ∈ (oneWayPrefixWalk hl N).edges} := fun f hf ↦ by
      obtain ⟨n, rfl⟩ := hrange ▸ G.incidenceSet_subset_edgeSet (v 0) hf
      have hn : n < N := by by_contra hge; exact hNv0 n (not_lt.mp hge) hf
      rw [mem_ofPred_eq, edges_oneWayPrefixWalk]
      exact List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩
    have hv0N : v 0 ≠ v N := fun heq ↦ hNv0 N le_rfl (heq ▸ (hl N).inc_left)
    have hodd0 : Odd (G.degree (v 0)) :=
      (degree_parity_of_trail_covering_incidenceSet (isTrail_oneWayPrefixWalk hl hinj N)
        ((length_oneWayPrefixWalk hl N).symm ▸ hN1)).2 hv0N hsub0
    refine ⟨v 0, ⟨(hl 0).left_mem, hv0_fin, hodd0⟩, fun x ⟨hxV, hxfin, hxodd⟩ ↦ ?_⟩
    by_contra hne; exact (Nat.not_even_iff_odd.mpr hxodd) (heven_ne x hxV hne hxfin)
  · right
    exact ⟨⟨v 0, (hl 0).left_mem, hv0_fin⟩, fun x hxV hxfin ↦
      heven_ne x hxV (fun heq ↦ hv0_fin (heq ▸ hxfin)) hxfin⟩

/-- Existential form of one-way necessity: `G.Connected → G.HasOneWayEulerianTrail →
G.SatisfiesEulerOne`. -/
theorem HasOneWayEulerianTrail.satisfiesEulerOne {G : Graph α β} (hG : G.Connected)
    (h : G.HasOneWayEulerianTrail) : G.SatisfiesEulerOne :=
  let ⟨_, _, ht⟩ := h; ht.satisfiesEulerOne hG

private theorem reachable_deleteEdges_twoWay_pos {G : Graph α β} {v : ℤ → α} {e : ℤ → β}
    (hl : ∀ n : ℤ, G.IsLink (e n) (v n) (v (n + 1))) {F : Set β} (M : ℤ)
    (hMF : ∀ n : ℤ, M ≤ n → e n ∉ F) :
    ∀ k : ℕ, (G.deleteEdges F).Reachable (v M) (v (M + k))
  | 0 => by
    have hv : v (M + (0 : ℕ)) ∈ V(G.deleteEdges F) := by
      simp [vertexSet_deleteEdges, (hl M).left_mem]
    simpa using Reachable.refl hv
  | k + 1 => by
    have hr := (reachable_deleteEdges_twoWay_pos hl M hMF k).trans
      (IsLink.reachable ((deleteEdges_isLink ..).mpr ⟨hl (M + k), hMF (M + k) (by omega)⟩))
    simpa [add_assoc] using hr

private theorem reachable_deleteEdges_twoWay_neg {G : Graph α β} {v : ℤ → α} {e : ℤ → β}
    (hl : ∀ n : ℤ, G.IsLink (e n) (v n) (v (n + 1))) {F : Set β} (M : ℤ)
    (hMF : ∀ n : ℤ, n < -M → e n ∉ F) :
    ∀ k : ℕ, (G.deleteEdges F).Reachable (v (-M)) (v (-M - k))
  | 0 => by
    have hv : v (-M - (0 : ℕ)) ∈ V(G.deleteEdges F) := by
      simp [vertexSet_deleteEdges, (hl (-M)).left_mem]
    simpa using Reachable.refl hv
  | k + 1 => by
    have hlink : G.IsLink (e (-M - (k : ℤ) - 1)) (v (-M - k)) (v (-M - (k + 1 : ℕ))) := by
      have h1 := (hl (-M - (k : ℤ) - 1)).symm
      convert h1 using 2 <;> push_cast <;> omega
    exact (reachable_deleteEdges_twoWay_neg hl M hMF k).trans
      (IsLink.reachable ((deleteEdges_isLink ..).mpr ⟨hlink, hMF _ (by omega)⟩))

/-- **Necessity for Two-Way Infinite Eulerian Trails**: if `G` is connected and `(v, e)` is a
two-way infinite Eulerian trail of `G`, then `G.SatisfiesEulerTwo`. -/
theorem IsTwoWayEulerianTrail.satisfiesEulerTwo {G : Graph α β} {v : ℤ → α} {e : ℤ → β}
    (hG : G.Connected) (h : G.IsTwoWayEulerianTrail v e) : G.SatisfiesEulerTwo := by
  classical
  obtain ⟨hl, hinj, hrange⟩ := h
  have hE_inf : E(G).Infinite := hrange ▸ Set.infinite_range_of_injective hinj
  have hex_int_bound : ∀ {S : Set β}, S ⊆ E(G) → S.Finite →
      ∃ M : ℕ, 1 ≤ M ∧ ∀ n : ℤ, e n ∈ S → -(M : ℤ) ≤ n ∧ n < (M : ℤ) := by
    intro S _ hSfin
    obtain ⟨B, hB⟩ := ((hSfin.preimage hinj.injOn).image Int.natAbs).bddAbove
    exact ⟨B + 1, by omega, fun n hn ↦ by have hle : n.natAbs ≤ B := hB ⟨n, hn, rfl⟩; omega⟩
  have heven_all : ∀ x ∈ V(G), (G.incidenceSet x).Finite → Even (G.degree x) := by
    intro x _ hxfin
    obtain ⟨M, hM1, hMx⟩ := hex_int_bound (G.incidenceSet_subset_edgeSet x) hxfin
    have hab : -(M : ℤ) ≤ (M : ℤ) := by omega
    have hsub : G.incidenceSet x ⊆ {f | f ∈ (twoWayIntervalWalk hl hab).edges} := fun f hf ↦ by
      obtain ⟨n, rfl⟩ := hrange ▸ G.incidenceSet_subset_edgeSet x hf
      obtain ⟨h1, h2⟩ := hMx n hf
      exact (mem_edges_twoWayIntervalWalk_iff hl hab).mpr ⟨n, h1, h2, rfl⟩
    have hxL : x ≠ v (-(M : ℤ)) := fun heq ↦ by
      have := hMx (-(M : ℤ) - 1) (by simpa [heq] using (hl (-(M : ℤ) - 1)).inc_right); omega
    have hxR : x ≠ v (M : ℤ) := fun heq ↦ by
      have := hMx (M : ℤ) (heq ▸ (hl (M : ℤ)).inc_left); omega
    exact (degree_parity_of_trail_covering_incidenceSet (isTrail_twoWayIntervalWalk hl hinj hab)
      ((length_twoWayIntervalWalk hl hab).symm ▸ by omega)).1 x hsub hxL hxR
  have htails : ∀ {F : Set β}, F ⊆ E(G) → F.Finite →
      ∃ (M : ℕ) (Cneg Cpos : (G.deleteEdges F).ConnectedComponent),
        1 ≤ M ∧ (∀ n : ℤ, e n ∈ F → -(M : ℤ) ≤ n ∧ n < (M : ℤ)) ∧
        v (-(M : ℤ)) ∈ V(Cneg.val) ∧ v (M : ℤ) ∈ V(Cpos.val) ∧
        ∀ C : (G.deleteEdges F).ConnectedComponent, E(C.val).Infinite → C = Cneg ∨ C = Cpos := by
    intro F hFE hF
    obtain ⟨M, hM1, hMF⟩ := hex_int_bound hFE hF
    have hvNeg : v (-(M : ℤ)) ∈ V(G.deleteEdges F) :=
      (vertexSet_deleteEdges G F).symm ▸ (hl (-(M : ℤ))).left_mem
    have hvPos : v (M : ℤ) ∈ V(G.deleteEdges F) :=
      (vertexSet_deleteEdges G F).symm ▸ (hl (M : ℤ)).left_mem
    let Cneg := (G.deleteEdges F).connectedComponentOf (v (-(M : ℤ))) hvNeg
    let Cpos := (G.deleteEdges F).connectedComponentOf (v (M : ℤ)) hvPos
    have hpos_mem : ∀ n : ℤ, (M : ℤ) ≤ n → e n ∈ E(Cpos.val) := fun n hn ↦ by
      have hr0 := reachable_deleteEdges_twoWay_pos hl (M : ℤ)
        (fun m _ hmem ↦ by have := (hMF m hmem).2; omega) (n - (M : ℤ)).toNat
      have hr : (G.deleteEdges F).Reachable (v (M : ℤ)) (v n) := by
        rwa [show (M : ℤ) + ((n - (M : ℤ)).toNat : ℤ) = n by omega] at hr0
      exact Cpos.property.isClosedSubgraph.closed ((deleteEdges_inc ..).mpr
        ⟨(hl n).inc_left, fun hmem ↦ by have := (hMF n hmem).2; omega⟩)
        (((G.deleteEdges F).mem_vertexSet_connectedComponentOf_iff hvPos).mpr hr)
    have hneg_mem : ∀ n : ℤ, n < -(M : ℤ) → e n ∈ E(Cneg.val) := fun n hn ↦ by
      have hr0 := reachable_deleteEdges_twoWay_neg hl (M : ℤ)
        (fun m _ hmem ↦ by have := (hMF m hmem).1; omega) (-(M : ℤ) - (n + 1)).toNat
      have hr : (G.deleteEdges F).Reachable (v (-(M : ℤ))) (v (n + 1)) := by
        rwa [show -(M : ℤ) - ((-(M : ℤ) - (n + 1)).toNat : ℤ) = n + 1 by omega] at hr0
      exact Cneg.property.isClosedSubgraph.closed ((deleteEdges_inc ..).mpr
        ⟨(hl n).inc_right, fun hmem ↦ by have := (hMF n hmem).1; omega⟩)
        (((G.deleteEdges F).mem_vertexSet_connectedComponentOf_iff hvNeg).mpr hr)
    refine ⟨M, Cneg, Cpos, hM1, hMF,
      (G.deleteEdges F).mem_vertexSet_connectedComponentOf_self hvNeg,
      (G.deleteEdges F).mem_vertexSet_connectedComponentOf_self hvPos, fun C hCinf ↦ ?_⟩
    by_contra hneither; push Not at hneither
    have hsubIco : E(C.val) ⊆ e '' Set.Ico (-(M : ℤ)) (M : ℤ) := fun f hf ↦ by
      obtain ⟨n, rfl⟩ := hrange ▸ ((edgeSet_deleteEdges G F) ▸ C.property.le.edgeSet_mono hf).1
      refine ⟨n, ?_, rfl⟩; rw [mem_Ico]; by_contra hnotIco
      obtain ⟨u, _, hu⟩ := C.val.exists_isLink_of_mem_edgeSet hf
      rcases lt_or_ge n (-(M : ℤ)) with hlt | hge
      · obtain ⟨u', _, hu'⟩ := Cneg.val.exists_isLink_of_mem_edgeSet (hneg_mem n hlt)
        rcases (hu.mono (C.property.le.trans deleteEdges_le)).left_eq_or_eq
          (hu'.mono (Cneg.property.le.trans deleteEdges_le)) with h1 | h2
        · exact hneither.1 (ConnectedComponent.eq_of_mem_of_mem hu.left_mem (h1 ▸ hu'.left_mem))
        · exact hneither.1 (ConnectedComponent.eq_of_mem_of_mem hu.left_mem (h2 ▸ hu'.right_mem))
      · obtain ⟨u', _, hu'⟩ := Cpos.val.exists_isLink_of_mem_edgeSet (hpos_mem n (by omega))
        rcases (hu.mono (C.property.le.trans deleteEdges_le)).left_eq_or_eq
          (hu'.mono (Cpos.property.le.trans deleteEdges_le)) with h1 | h2
        · exact hneither.2 (ConnectedComponent.eq_of_mem_of_mem hu.left_mem (h1 ▸ hu'.left_mem))
        · exact hneither.2 (ConnectedComponent.eq_of_mem_of_mem hu.left_mem (h2 ▸ hu'.right_mem))
    exact hCinf (((Set.finite_Ico (-(M : ℤ)) (M : ℤ)).image e).subset hsubIco)
  have hEndLe : G.edgeEndCount ≤ 2 := edgeEndCount_le_iff.mpr fun F hFE hF ↦ by
    obtain ⟨_, Cneg, _, -, -, -, -, hor⟩ := htails hFE hF
    let idx : {C : (G.deleteEdges F).ConnectedComponent // E(C.val).Infinite} → Bool :=
      fun C ↦ decide (C.val = Cneg)
    have hinj_idx : Function.Injective idx := fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ heq ↦ by
      dsimp only [idx] at heq
      by_cases hc₁ : C₁ = Cneg
      · rw [decide_eq_true hc₁] at heq
        exact Subtype.ext (hc₁.trans (of_decide_eq_true heq.symm).symm)
      · rw [decide_eq_false hc₁] at heq
        exact Subtype.ext (((hor C₁ h₁).resolve_left hc₁).trans
          ((hor C₂ h₂).resolve_left (of_decide_eq_false heq.symm)).symm)
    rw [infCompCount_def]; exact (ENat.card_le_card_of_injective hinj_idx).trans (by simp)
  have hEnd12 : G.edgeEndCount = 1 ∨ G.edgeEndCount = 2 := by
    have hge1 : 1 ≤ G.edgeEndCount := hG.one_le_edgeEndCount hE_inf
    lift G.edgeEndCount to ℕ using
      (lt_of_le_of_lt hEndLe (show (2 : ℕ∞) < ⊤ by decide)).ne_top with k hk
    norm_cast at hge1 hEndLe ⊢; omega
  refine ⟨hG, hrange ▸ Set.countable_range e, heven_all, hEnd12, fun F hFE hF hFeven ↦ ?_⟩
  refine le_antisymm ?_ (hG.one_le_infCompCount hE_inf hF)
  obtain ⟨M, Cneg, Cpos, hM1, hMF, hvNegC, hvPosC, hor⟩ := htails hFE hF
  suffices hEq : Cneg = Cpos by
    have _ : Subsingleton {C : (G.deleteEdges F).ConnectedComponent // E(C.val).Infinite} :=
      ⟨fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ↦ Subtype.ext <|
        ((hor C₁ h₁).elim (·.trans hEq) id).trans ((hor C₂ h₂).elim (·.trans hEq) id).symm⟩
    rw [infCompCount_def]; exact ENat.card_le_one
  by_contra hNe
  let S : Set α := V(Cneg.val)
  have hvPos_notS : v (M : ℤ) ∉ S := fun hm ↦ hNe (ConnectedComponent.eq_of_mem_of_mem hm hvPosC)
  have hCutDel : (G.deleteEdges F).edgeCut S = ∅ := by
    rw [edgeCut_eq_empty_iff_forall_reachable]; intro x y hxy hxS
    dsimp only [S] at hxS ⊢
    rw [Cneg.eq_connectedComponentOf hxS, mem_vertexSet_connectedComponentOf_iff]; exact hxy
  have hCutSubF : G.edgeCut S ⊆ F := fun f hf ↦ by
    by_contra hfF
    have hfDel : f ∈ (G.deleteEdges F).edgeCut S := by
      rw [G.edgeCut_deleteEdges F S]; exact ⟨hf, hfF⟩
    rw [hCutDel] at hfDel; exact notMem_empty f hfDel
  let HF := G.edgeInduce F
  let _ : Finite V(HF) := (G.finite_vertexSet_edgeInduce hF).to_subtype
  let _ : Finite E(HF) := (G.finite_edgeSet_edgeInduce hF).to_subtype
  have hCutEqHF : HF.edgeCut S = G.edgeCut S := by
    ext f; simp only [HF, mem_edgeCut_iff, edgeInduce_isLink]
    refine ⟨fun ⟨x, y, ⟨_, hxy⟩, hxS, hyS⟩ ↦ ⟨x, y, hxy, hxS, hyS⟩, fun hf ↦ ?_⟩
    have hfCut : f ∈ G.edgeCut S := mem_edgeCut_iff.mpr hf
    rcases hf with ⟨x, y, hxy, hxS, hyS⟩; exact ⟨x, y, ⟨hCutSubF hfCut, hxy⟩, hxS, hyS⟩
  have hEvenCut : Even (G.edgeCut S).ncard :=
    hCutEqHF ▸ HF.isEven_iff_forall_even_ncard_edgeCut.mp hFeven S
  have hab : -(M : ℤ) ≤ (M : ℤ) := by omega
  let w := twoWayIntervalWalk hl hab
  have hInterEq : {f | f ∈ w.edges} ∩ G.edgeCut S = G.edgeCut S :=
    inter_eq_right.mpr fun f hf ↦ by
      obtain ⟨n, rfl⟩ := hrange ▸ G.edgeCut_subset_edgeSet hf
      obtain ⟨h1, h2⟩ := hMF n (hCutSubF hf)
      exact (mem_edges_twoWayIntervalWalk_iff hl hab).mpr ⟨n, h1, h2, rfl⟩
  have hOddCut : ¬ Even ({f | f ∈ w.edges} ∩ G.edgeCut S).ncard := by
    rw [(isTrail_twoWayIntervalWalk hl hinj hab).even_ncard_setOf_mem_edges_inter_edgeCut_iff S]
    exact fun hiff ↦ hvPos_notS (hiff.mp hvNegC)
  rw [hInterEq] at hOddCut; exact hOddCut hEvenCut

/-- Existential form of two-way necessity: `G.Connected → G.HasTwoWayEulerianTrail →
G.SatisfiesEulerTwo`. -/
theorem HasTwoWayEulerianTrail.satisfiesEulerTwo {G : Graph α β} (hG : G.Connected)
    (h : G.HasTwoWayEulerianTrail) : G.SatisfiesEulerTwo :=
  let ⟨_, _, ht⟩ := h; ht.satisfiesEulerTwo hG

/-! ### 4. Concrete Positive and Sharpness Witnesses -/

/-- The infinite bouquet `Graph.bouquet (0 : ℕ) Set.univ` admits a one-way Eulerian trail. -/
theorem hasOneWayEulerianTrail_bouquet_nat_univ :
    (Graph.bouquet (0 : ℕ) (Set.univ : Set ℕ)).HasOneWayEulerianTrail :=
  ⟨fun _ ↦ 0, id, fun _ ↦ by simp, Function.injective_id, by simp⟩

private def intToNatBij (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.toNat else 2 * (-z - 1).toNat + 1

private theorem bijective_intToNatBij : Function.Bijective intToNatBij := by
  refine ⟨fun x y hxy ↦ ?_, fun n ↦ ?_⟩
  · simp only [intToNatBij] at hxy; split_ifs at hxy <;> omega
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact ⟨(k : ℤ), by simp [intToNatBij]⟩
    · exact ⟨-(k : ℤ) - 1, by simp [intToNatBij]; omega⟩

/-- The infinite bouquet `Graph.bouquet (0 : ℕ) Set.univ` admits a two-way Eulerian trail. -/
theorem hasTwoWayEulerianTrail_bouquet_nat_univ :
    (Graph.bouquet (0 : ℕ) (Set.univ : Set ℕ)).HasTwoWayEulerianTrail :=
  ⟨fun _ ↦ 0, intToNatBij, fun _ ↦ by simp, bijective_intToNatBij.1,
    Set.range_eq_univ.mpr bijective_intToNatBij.2⟩

/-- The bi-infinite single-edge integer line multigraph on vertex set `ℤ` and edge set `ℤ`, where
edge `n : ℤ` links `n` and `n + 1`. -/
def intLineGraph : Graph ℤ ℤ where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink n x y := (x = n ∧ y = n + 1) ∨ (x = n + 1 ∧ y = n)
  isLink_symm _ _ :=
    { symm _ _ h := h.elim (fun ⟨h1, h2⟩ ↦ .inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ .inl ⟨h2, h1⟩) }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  edge_mem_iff_exists_isLink n := ⟨fun _ ↦ ⟨n, n + 1, .inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

@[simp] theorem vertexSet_intLineGraph : V(intLineGraph) = Set.univ := (rfl)

@[simp] theorem edgeSet_intLineGraph : E(intLineGraph) = Set.univ := (rfl)

@[simp] theorem intLineGraph_isLink {n x y : ℤ} :
    intLineGraph.IsLink n x y ↔ (x = n ∧ y = n + 1) ∨ (x = n + 1 ∧ y = n) := Iff.rfl

private theorem reach_zero_intLineGraph : ∀ z : ℤ, intLineGraph.Reachable 0 z := fun z ↦ by
  have hpos : ∀ k : ℕ, intLineGraph.Reachable 0 (k : ℤ) := fun k ↦ by
    induction k with
    | zero => exact Reachable.refl trivial
    | succ k ih => exact ih.trans (IsLink.reachable (e := (k : ℤ))
        (intLineGraph_isLink.mpr (.inl ⟨rfl, by push_cast; rfl⟩)))
  have hneg : ∀ k : ℕ, intLineGraph.Reachable 0 (-(k : ℤ)) := fun k ↦ by
    induction k with
    | zero => exact Reachable.refl trivial
    | succ k ih => exact ih.trans (IsLink.reachable (e := -(k : ℤ) - 1)
        (intLineGraph_isLink.mpr (.inr ⟨by omega, by push_cast; omega⟩)))
  rcases le_or_gt 0 z with hz | hz
  · exact (show (z.toNat : ℤ) = z by omega) ▸ hpos z.toNat
  · exact (show -(((-z).toNat : ℤ)) = z by omega) ▸ hneg (-z).toNat

/-- `intLineGraph` is connected. -/
theorem connected_intLineGraph : intLineGraph.Connected :=
  connected_iff_forall_reachable.mpr ⟨⟨0, trivial⟩, fun x y _ _ ↦
    (reach_zero_intLineGraph x).symm.trans (reach_zero_intLineGraph y)⟩

/-- `intLineGraph` admits the canonical two-way Eulerian trail `v n = n`, `e n = n`. -/
theorem hasTwoWayEulerianTrail_intLineGraph : intLineGraph.HasTwoWayEulerianTrail :=
  ⟨id, id, fun _ ↦ .inl ⟨rfl, rfl⟩, Function.injective_id, Set.range_id⟩

/-- `intLineGraph` has combinatorial edge-end count `2` and admits no one-way Eulerian trail. -/
theorem edgeEndCount_intLineGraph_and_not_hasOneWayEulerianTrail :
    intLineGraph.edgeEndCount = 2 ∧ ¬ intLineGraph.HasOneWayEulerianTrail := by
  have hinc : ∀ x : ℤ, intLineGraph.incidenceSet x = {x - 1, x} := fun x ↦ by
    ext m; simp only [intLineGraph.mem_incidenceSet, Inc, intLineGraph_isLink, mem_insert_iff,
      mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨h1, _⟩ ↦ by omega) (fun ⟨h1, _⟩ ↦ by omega),
      fun h ↦ h.elim (fun hm ↦ ⟨x - 1, .inr ⟨by omega, hm.symm⟩⟩)
        (fun hm ↦ ⟨x + 1, .inl ⟨hm.symm, by omega⟩⟩)⟩
  have hloc : ∀ x ∈ V(intLineGraph), (intLineGraph.incidenceSet x).Finite :=
    fun x _ ↦ hinc x ▸ ((finite_singleton x).insert (x - 1))
  have hend : intLineGraph.endCount = 2 :=
    (endCount_eq_of_toSimpleGraph_eq (M₂ := Graph.ofSimpleGraph (SimpleGraph.hasse ℤ)) (by simp)
      fun u v _ _ _ ↦ by
        rw [ofSimpleGraph_adj_iff, SimpleGraph.adj_hasse_int_iff]
        simp only [Adj, intLineGraph_isLink]
        exact ⟨fun ⟨_, h⟩ ↦
            h.elim (fun ⟨h1, h2⟩ ↦ .inl (by omega)) (fun ⟨h1, h2⟩ ↦ .inr (by omega)),
          fun h ↦ h.elim (fun h1 ↦ ⟨u, .inl ⟨rfl, h1.symm⟩⟩)
            (fun h2 ↦ ⟨v, .inr ⟨h2.symm, rfl⟩⟩)⟩).trans
      (by rw [endCount_ofSimpleGraph, SimpleGraph.endCount_hasse_int])
  have hedge : intLineGraph.edgeEndCount = 2 :=
    (edgeEndCount_eq_endCount_of_locallyFinite hloc).trans hend
  exact ⟨hedge, fun h1 ↦ by
    have hs := (h1.satisfiesEulerOne connected_intLineGraph).2.2.1
    rw [hedge] at hs; exact absurd hs (by decide)⟩

/-- Negative witness: `intLineGraph` admits no one-way Eulerian trail. -/
theorem not_hasOneWayEulerianTrail_intLineGraph : ¬ intLineGraph.HasOneWayEulerianTrail :=
  edgeEndCount_intLineGraph_and_not_hasOneWayEulerianTrail.2

/-- The bi-infinite double-edge integer line multigraph on vertex set `ℤ` and edge set `ℤ × Bool`,
where both `(n, false)` and `(n, true)` link `n` and `n + 1`. -/
def doubleIntLineGraph : Graph ℤ (ℤ × Bool) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink p x y := (x = p.1 ∧ y = p.1 + 1) ∨ (x = p.1 + 1 ∧ y = p.1)
  isLink_symm _ _ :=
    { symm _ _ h := h.elim (fun ⟨h1, h2⟩ ↦ .inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ .inl ⟨h2, h1⟩) }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  edge_mem_iff_exists_isLink p := ⟨fun _ ↦ ⟨p.1, p.1 + 1, .inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

@[simp] theorem vertexSet_doubleIntLineGraph : V(doubleIntLineGraph) = Set.univ := (rfl)

@[simp] theorem edgeSet_doubleIntLineGraph : E(doubleIntLineGraph) = Set.univ := (rfl)

@[simp] theorem doubleIntLineGraph_isLink {p : ℤ × Bool} {x y : ℤ} :
    doubleIntLineGraph.IsLink p x y ↔ (x = p.1 ∧ y = p.1 + 1) ∨ (x = p.1 + 1 ∧ y = p.1) := Iff.rfl

instance instLooplessDoubleIntLineGraph : doubleIntLineGraph.Loopless where
  not_isLoopAt _ _ h := by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private theorem incidenceSet_doubleIntLineGraph (x : ℤ) :
    doubleIntLineGraph.incidenceSet x =
      {(x - 1, false), (x - 1, true), (x, false), (x, true)} := by
  ext ⟨m, b⟩; rw [doubleIntLineGraph.mem_incidenceSet x (m, b)]
  simp only [Inc, doubleIntLineGraph_isLink, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · cases b <;> rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact .inr (.inr (.inl ⟨by omega, rfl⟩))
    · exact .inl ⟨by omega, rfl⟩
    · exact .inr (.inr (.inr ⟨by omega, rfl⟩))
    · exact .inr (.inl ⟨by omega, rfl⟩)
  · rcases h with ⟨hm, rfl⟩ | ⟨hm, rfl⟩ | ⟨hm, rfl⟩ | ⟨hm, rfl⟩
    · exact ⟨x - 1, .inr ⟨by omega, hm.symm⟩⟩
    · exact ⟨x - 1, .inr ⟨by omega, hm.symm⟩⟩
    · exact ⟨x + 1, .inl ⟨hm.symm, by omega⟩⟩
    · exact ⟨x + 1, .inl ⟨hm.symm, by omega⟩⟩

private theorem reach_zero_doubleIntLineGraph : ∀ z : ℤ, doubleIntLineGraph.Reachable 0 z :=
    fun z ↦ by
  have hpos : ∀ k : ℕ, doubleIntLineGraph.Reachable 0 (k : ℤ) := fun k ↦ by
    induction k with
    | zero => exact Reachable.refl trivial
    | succ k ih => exact ih.trans (IsLink.reachable (e := ((k : ℤ), false))
        (doubleIntLineGraph_isLink.mpr (.inl ⟨rfl, by push_cast; rfl⟩)))
  have hneg : ∀ k : ℕ, doubleIntLineGraph.Reachable 0 (-(k : ℤ)) := fun k ↦ by
    induction k with
    | zero => exact Reachable.refl trivial
    | succ k ih => exact ih.trans (IsLink.reachable (e := (-(k : ℤ) - 1, false))
        (doubleIntLineGraph_isLink.mpr (.inr ⟨by omega, by push_cast; omega⟩)))
  rcases le_or_gt 0 z with hz | hz
  · exact (show (z.toNat : ℤ) = z by omega) ▸ hpos z.toNat
  · exact (show -(((-z).toNat : ℤ)) = z by omega) ▸ hneg (-z).toNat

/-- `doubleIntLineGraph` is connected. -/
theorem connected_doubleIntLineGraph : doubleIntLineGraph.Connected :=
  connected_iff_forall_reachable.mpr ⟨⟨0, trivial⟩, fun x y _ _ ↦
    (reach_zero_doubleIntLineGraph x).symm.trans (reach_zero_doubleIntLineGraph y)⟩

/-- Every vertex of `doubleIntLineGraph` has even degree `4`, so `doubleIntLineGraph.IsEven`. -/
theorem isEven_doubleIntLineGraph : doubleIntLineGraph.IsEven := by
  rw [isEven_def]; intro x _
  have hfin : (doubleIntLineGraph.incidenceSet x).Finite :=
    incidenceSet_doubleIntLineGraph x ▸ ((((finite_singleton _).insert _).insert _).insert _)
  refine ⟨hfin, ?_⟩
  rw [degree_eq_incidenceCount, incidenceCount_def, incidenceSet_doubleIntLineGraph x]
  have h1 : (x - 1, false) ∉ ({(x - 1, true), (x, false), (x, true)} : Set (ℤ × Bool)) := by
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
    rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> [exact Bool.false_ne_true h; omega; omega]
  have h2 : (x - 1, true) ∉ ({(x, false), (x, true)} : Set (ℤ × Bool)) := by
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
  have h3 : (x, false) ∉ ({(x, true)} : Set (ℤ × Bool)) := by
    simp only [mem_singleton_iff, Prod.mk.injEq]; rintro ⟨_, h⟩; exact Bool.false_ne_true h
  rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2,
    Set.ncard_insert_of_notMem h3, Set.ncard_singleton]
  exact ⟨2, rfl⟩

/-- `doubleIntLineGraph` has combinatorial edge-end count `2`. -/
theorem edgeEndCount_doubleIntLineGraph : doubleIntLineGraph.edgeEndCount = 2 := by
  have hloc : ∀ x ∈ V(doubleIntLineGraph), (doubleIntLineGraph.incidenceSet x).Finite :=
    fun x hx ↦ (doubleIntLineGraph.isEven_def.mp isEven_doubleIntLineGraph x hx).1
  refine (edgeEndCount_eq_endCount_of_locallyFinite hloc).trans <|
    (endCount_eq_of_toSimpleGraph_eq (M₂ := Graph.ofSimpleGraph (SimpleGraph.hasse ℤ)) (by simp)
      fun u v _ _ _ ↦ by
        rw [ofSimpleGraph_adj_iff, SimpleGraph.adj_hasse_int_iff]
        simp only [Adj, doubleIntLineGraph_isLink]
        exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inl (by omega))
            (fun ⟨h1, h2⟩ ↦ .inr (by omega)),
          fun h ↦ h.elim (fun h1 ↦ ⟨(u, false), .inl ⟨rfl, h1.symm⟩⟩)
            (fun h2 ↦ ⟨(v, false), .inr ⟨h2.symm, rfl⟩⟩)⟩).trans
      (by rw [endCount_ofSimpleGraph, SimpleGraph.endCount_hasse_int])

/-- **Sharpness of Even-Subgraph Non-Separation**: `doubleIntLineGraph` is connected, countable,
even, and two-ended, yet fails `SatisfiesEulerTwo` because deleting the even two-edge parallel pair
`{(0, false), (0, true)}` splits it into two infinite-edge components. -/
theorem not_satisfiesEulerTwo_doubleIntLineGraph : ¬ doubleIntLineGraph.SatisfiesEulerTwo := by
  intro hsat
  let G := doubleIntLineGraph
  let F : Set (ℤ × Bool) := {(0, false), (0, true)}
  have hFfin : F.Finite := (finite_singleton _).insert _
  have hFeven : (G.edgeInduce F).IsEven := by
    rw [isEven_def]; intro x hx
    have hx01 : x = 0 ∨ x = 1 := by
      obtain ⟨⟨n, b⟩, heF, _, h⟩ := (G.mem_vertexSet_edgeInduce_iff F).mp hx
      have hn : n = 0 := by rcases heF with h' | h' <;> exact congrArg Prod.fst h'
      subst hn
      rcases doubleIntLineGraph_isLink.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have hloop : (G.edgeInduce F).loopSet x = ∅ := by
      let _ : (G.edgeInduce F).Loopless := instLooplessDoubleIntLineGraph.anti (G.edgeInduce_le F)
      exact (G.edgeInduce F).loopSet_eq_empty x
    have hincEq : (G.edgeInduce F).incidenceSet x = F := by
      rw [incidenceSet_edgeInduce_eq_inter, inter_eq_right]
      rintro ⟨n, b⟩ heF
      have hn : n = 0 := by rcases heF with h | h <;> exact congrArg Prod.fst h
      subst hn; rcases hx01 with rfl | rfl
      · exact (G.mem_incidenceSet 0 (0, b)).mpr ⟨1, doubleIntLineGraph_isLink.mpr (.inl ⟨rfl, rfl⟩)⟩
      · exact (G.mem_incidenceSet 1 (0, b)).mpr ⟨0, doubleIntLineGraph_isLink.mpr (.inr ⟨rfl, rfl⟩)⟩
    have hfinI : ((G.edgeInduce F).incidenceSet x).Finite := by rw [hincEq]; exact hFfin
    refine ⟨hfinI, ?_⟩
    rw [(G.edgeInduce F).degree_eq_ncard_add_ncard hfinI, hincEq, hloop, ncard_empty, add_zero,
      Set.ncard_pair (by decide)]
    exact ⟨1, rfl⟩
  have h1 := hsat.2.2.2.2 F (subset_univ F) hFfin hFeven
  let Sneg : Set ℤ := {z : ℤ | z ≤ 0}
  have hCutEmpty : (G.deleteEdges F).edgeCut Sneg = ∅ := by
    ext ⟨n, b⟩
    simp only [mem_edgeCut_iff, deleteEdges_isLink, G, doubleIntLineGraph_isLink, F,
      mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or, Sneg, mem_ofPred_eq,
      mem_empty_iff_false, iff_false, not_exists, not_and]
    rintro x y ⟨hlink, hn0f, hn0t⟩ hx hy
    have hn0 : n ≠ 0 := by cases b <;> [exact fun h ↦ hn0f h rfl; exact fun h ↦ hn0t h rfl]
    rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  let C0 := (G.deleteEdges F).connectedComponentOf 0 trivial
  let C1 := (G.deleteEdges F).connectedComponentOf 1 trivial
  have hne01 : C0 ≠ C1 := fun heq ↦ by
    have hr : (G.deleteEdges F).Reachable 0 1 :=
      ((G.deleteEdges F).connectedComponentOf_eq_connectedComponentOf_iff trivial trivial).mp heq
    have h1S : (1 : ℤ) ∈ Sneg := hr.mem_of_edgeCut_eq_empty hCutEmpty (by simp [Sneg])
    simp [Sneg] at h1S
  have hC0_inf : E(C0.val).Infinite := by
    have hreach : ∀ k : ℕ, (G.deleteEdges F).Reachable 0 (-(k : ℤ)) := fun k ↦ by
      induction k with
      | zero => exact Reachable.refl trivial
      | succ k ih =>
        have hl : (G.deleteEdges F).IsLink (-(k : ℤ) - 1, false) (-(k : ℤ)) (-(↑(k + 1) : ℤ)) :=
          (deleteEdges_isLink ..).mpr
            ⟨doubleIntLineGraph_isLink.mpr (.inr ⟨by omega, by push_cast; omega⟩),
              by simp [F]; omega⟩
        exact ih.trans hl.reachable
    have hsub : (fun k : ℕ ↦ (-(k : ℤ) - 1, false)) '' Set.univ ⊆ E(C0.val) := by
      rintro _ ⟨k, -, rfl⟩
      have hl : (G.deleteEdges F).IsLink (-(k : ℤ) - 1, false) (-(k : ℤ)) (-(k : ℤ) - 1) :=
        (deleteEdges_isLink ..).mpr
          ⟨doubleIntLineGraph_isLink.mpr (.inr ⟨by omega, rfl⟩), by simp [F]; omega⟩
      exact C0.property.isClosedSubgraph.closed hl.inc_left
        (((G.deleteEdges F).mem_vertexSet_connectedComponentOf_iff trivial).mpr (hreach k))
    have hinj0 : Function.Injective (fun k : ℕ ↦ (-(k : ℤ) - 1, false)) :=
      fun a b h ↦ by dsimp only at h; have := congrArg Prod.fst h; omega
    exact (Set.infinite_univ.image hinj0.injOn).mono hsub
  have hC1_inf : E(C1.val).Infinite := by
    have hreach : ∀ k : ℕ, (G.deleteEdges F).Reachable 1 (1 + (k : ℤ)) := fun k ↦ by
      induction k with
      | zero => simpa using Reachable.refl (G := G.deleteEdges F) (x := 1) trivial
      | succ k ih =>
        have hl : (G.deleteEdges F).IsLink (1 + (k : ℤ), false)
            (1 + (k : ℤ)) (1 + (↑(k + 1) : ℤ)) :=
          (deleteEdges_isLink ..).mpr
            ⟨doubleIntLineGraph_isLink.mpr (.inl ⟨rfl, by push_cast; omega⟩), by simp [F]; omega⟩
        exact ih.trans hl.reachable
    have hsub : (fun k : ℕ ↦ (1 + (k : ℤ), false)) '' Set.univ ⊆ E(C1.val) := by
      rintro _ ⟨k, -, rfl⟩
      have hl : (G.deleteEdges F).IsLink (1 + (k : ℤ), false) (1 + (k : ℤ)) (1 + (k : ℤ) + 1) :=
        (deleteEdges_isLink ..).mpr
          ⟨doubleIntLineGraph_isLink.mpr (.inl ⟨rfl, rfl⟩), by simp [F]; omega⟩
      exact C1.property.isClosedSubgraph.closed hl.inc_left
        (((G.deleteEdges F).mem_vertexSet_connectedComponentOf_iff trivial).mpr (hreach k))
    have hinj1 : Function.Injective (fun k : ℕ ↦ (1 + (k : ℤ), false)) :=
      fun a b h ↦ by dsimp only at h; have := congrArg Prod.fst h; omega
    exact (Set.infinite_univ.image hinj1.injOn).mono hsub
  have hinj2 : Function.Injective
      (fun b : Bool ↦ if b then (⟨C0, hC0_inf⟩ : {C : (G.deleteEdges F).ConnectedComponent //
        E(C.val).Infinite}) else ⟨C1, hC1_inf⟩) := by
    intro b₁ b₂ heq; cases b₁ <;> cases b₂
    · rfl
    · exact absurd (Subtype.mk.inj heq).symm hne01
    · exact absurd (Subtype.mk.inj heq) hne01
    · rfl
  have hge2 : (2 : ℕ∞) ≤ G.infCompCount F := by
    rw [infCompCount_def]; calc (2 : ℕ∞) = ENat.card Bool := by simp
      _ ≤ _ := ENat.card_le_card_of_injective hinj2
  rw [h1] at hge2; exact absurd hge2 (by decide)

/-- `doubleIntLineGraph` admits no two-way Eulerian trail. -/
theorem not_hasTwoWayEulerianTrail_doubleIntLineGraph :
    ¬ doubleIntLineGraph.HasTwoWayEulerianTrail := fun h ↦
  not_satisfiesEulerTwo_doubleIntLineGraph (h.satisfiesEulerTwo connected_doubleIntLineGraph)

end Graph
