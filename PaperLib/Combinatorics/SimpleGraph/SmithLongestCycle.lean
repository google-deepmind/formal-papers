/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CommonCycle

import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases

/-!
# Longest Cycles and Smith's Conjecture

This module defines longest cycles in a simple graph, states **Smith's longest cycle conjecture**
(1984), and proves the foundational structural theory and unconditional cases in Lean with
standard axioms:

1. **Longest cycles (`SimpleGraph.IsLongestCycle`)**: definition, `_def`/`@[simp, grind =]` `_iff`
   API, length bounds and equality, rotation invariance, graph-isomorphism invariance, support
   cardinality equality, and existence of cycles and longest cycles in finite `k`-vertex-connected
   graphs (`2 ≤ k`).
2. **Smith's conjecture (`SimpleGraph.SmithLongestCycleConjecture`)**: canonical open-conjecture
   predicate asserting that in every finite `k`-vertex-connected simple graph (`2 ≤ k`), any two
   longest cycles share at least `k` vertices, together with its universe-polymorphic equivalence
   over arbitrary finite vertex types and conditional corollaries.
3. **Unconditional `k = 2` base case
   (`SimpleGraph.IsVertexConnected.two_le_ncard_inter_of_isLongestCycle`)**:
   any two longest cycles in a finite `2`-vertex-connected simple graph share at least `2` vertices
   (via set-to-set Menger's theorem when disjoint, and deletion-connectivity plus path trimming
   when sharing at most one vertex).
4. **Complete graphs (`SimpleGraph.smith_completeGraph`)**: every longest cycle in a complete graph
   is spanning, so any two longest cycles in a finite complete graph share all `Nat.card V`
   vertices.
5. **Tightness and sharpness witnesses**: exact intersection `2` on the `2`-vertex-connected
   complete bipartite graph `K_{2, 4}` on `Fin 6`
   (`SimpleGraph.exists_isVertexConnected_two_longestCycles_inter_eq_two`), and disjoint longest
   cycles (`0` shared vertices) on a `1`-vertex-connected graph on `Fin 6` showing sharpness of
   `2 ≤ k` (`SimpleGraph.exists_isVertexConnected_one_longestCycles_disjoint`).

## Main declarations

- `SimpleGraph.IsLongestCycle`, `SimpleGraph.isLongestCycle_def`, `SimpleGraph.isLongestCycle_iff`,
  `SimpleGraph.IsLongestCycle.isCycle`, `SimpleGraph.IsLongestCycle.length_le`,
  `SimpleGraph.IsLongestCycle.length_eq`, `SimpleGraph.IsLongestCycle.rotate`,
  `SimpleGraph.Iso.isLongestCycle_map_iff`, `SimpleGraph.IsLongestCycle.three_le_length`,
  `SimpleGraph.IsLongestCycle.ncard_support_eq_length`,
  `SimpleGraph.IsVertexConnected.exists_isCycle`,
  `SimpleGraph.IsVertexConnected.exists_isLongestCycle`.
- `SimpleGraph.SmithLongestCycleConjecture`, `SimpleGraph.smithLongestCycleConjecture_def`,
  `SimpleGraph.smithLongestCycleConjecture_iff_univ`,
  `SimpleGraph.SmithLongestCycleConjecture.le_ncard_inter`,
  `SimpleGraph.SmithLongestCycleConjecture.exists_finset_card_eq_subset_inter`.
- `SimpleGraph.IsVertexConnected.two_le_ncard_inter_of_isLongestCycle`.
- `SimpleGraph.IsLongestCycle.mem_support_top`, `SimpleGraph.ncard_inter_top_of_isLongestCycle`,
  `SimpleGraph.smith_completeGraph`.
- `SimpleGraph.exists_isVertexConnected_two_longestCycles_inter_eq_two`,
  `SimpleGraph.exists_isVertexConnected_one_longestCycles_disjoint`.

## References

* Sean McGuinness, *Skew circuits and circumference in a binary matroid*, arXiv:2406.13861
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Longest Cycles and Existence in `k`-Vertex-Connected Graphs -/

section LongestCycle

variable {V : Type*} {G : SimpleGraph V}

/-- A closed walk `p` in `G` is a **longest cycle** if `p` is a cycle and every cycle `q` in `G`
satisfies `q.length ≤ p.length`. -/
def IsLongestCycle (G : SimpleGraph V) {u : V} (p : G.Walk u u) : Prop :=
  p.IsCycle ∧ ∀ ⦃v : V⦄ (q : G.Walk v v), q.IsCycle → q.length ≤ p.length

/-- Definitional expansion of `SimpleGraph.IsLongestCycle`. -/
lemma isLongestCycle_def (G : SimpleGraph V) {u : V} (p : G.Walk u u) :
    G.IsLongestCycle p =
      (p.IsCycle ∧ ∀ ⦃v : V⦄ (q : G.Walk v v), q.IsCycle → q.length ≤ p.length) :=
  rfl

/-- Characterization of `SimpleGraph.IsLongestCycle`. -/
@[simp, grind =]
theorem isLongestCycle_iff {u : V} (p : G.Walk u u) :
    G.IsLongestCycle p ↔
      p.IsCycle ∧ ∀ ⦃v : V⦄ (q : G.Walk v v), q.IsCycle → q.length ≤ p.length :=
  Iff.rfl

/-- Every longest cycle is a cycle. -/
theorem IsLongestCycle.isCycle {u : V} {p : G.Walk u u} (hp : G.IsLongestCycle p) :
    p.IsCycle :=
  hp.1

/-- Every cycle in `G` has length at most that of any longest cycle in `G`. -/
theorem IsLongestCycle.length_le {u v : V} {p : G.Walk u u} {q : G.Walk v v}
    (hp : G.IsLongestCycle p) (hq : q.IsCycle) : q.length ≤ p.length :=
  hp.2 q hq

/-- Any two longest cycles in `G` have equal length. -/
theorem IsLongestCycle.length_eq {u v : V} {p : G.Walk u u} {q : G.Walk v v}
    (hp : G.IsLongestCycle p) (hq : G.IsLongestCycle q) : p.length = q.length :=
  le_antisymm (hq.length_le hp.isCycle) (hp.length_le hq.isCycle)

/-- Rotating a longest cycle to start at any vertex in its support yields a longest cycle. -/
theorem IsLongestCycle.rotate [DecidableEq V] {u v : V} {p : G.Walk u u}
    (hp : G.IsLongestCycle p) (hv : v ∈ p.support) : G.IsLongestCycle (p.rotate v hv) :=
  ⟨hp.isCycle.rotate hv, fun _ q hq ↦ by simpa using hp.length_le hq⟩

namespace Iso

/-- Graph isomorphisms preserve and reflect longest cycles. -/
theorem isLongestCycle_map_iff {W : Type*} {H : SimpleGraph W} (e : G ≃g H)
    {u : V} (p : G.Walk u u) :
    H.IsLongestCycle (p.map e.toHom) ↔ G.IsLongestCycle p := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · refine ⟨(Walk.isCycle_map_iff_of_injective e.injective).mp hp.isCycle, fun v q hq ↦ ?_⟩
    have hq' : (q.map e.toHom).IsCycle :=
      (Walk.isCycle_map_iff_of_injective e.injective).mpr hq
    simpa using hp.length_le hq'
  · refine ⟨(Walk.isCycle_map_iff_of_injective e.injective).mpr hp.isCycle, fun w q hq ↦ ?_⟩
    have hq' : (q.map e.symm.toHom).IsCycle :=
      (Walk.isCycle_map_iff_of_injective e.symm.injective).mpr hq
    simpa using hp.length_le hq'

end Iso

/-- Every longest cycle has length at least `3`. -/
theorem IsLongestCycle.three_le_length {u : V} {p : G.Walk u u} (hp : G.IsLongestCycle p) :
    3 ≤ p.length :=
  hp.isCycle.three_le_length

private lemma ncard_support_eq_length_of_isCycle {u : V} {p : G.Walk u u} (hp : p.IsCycle) :
    {x : V | x ∈ p.support}.ncard = p.length := by
  classical
  have hmem : ∀ x : V, x ∈ p.support ↔ x ∈ p.support.tail := fun x ↦ by
    rw [Walk.mem_support_iff]
    exact ⟨fun hx ↦ hx.elim (fun hxu ↦ hxu ▸ p.end_mem_tail_support hp.not_nil) id, Or.inr⟩
  have hset : {x : V | x ∈ p.support} = (p.support.tail.toFinset : Set V) := by
    ext x
    simp [hmem x]
  have hlen : p.support.tail.length = p.length := by
    have hcons := congrArg List.length (Walk.cons_tail_support p)
    rw [List.length_cons, Walk.length_support] at hcons
    omega
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.support_nodup, hlen]

/-- The vertex set of a longest cycle has cardinality equal to its length. -/
theorem IsLongestCycle.ncard_support_eq_length {u : V} {p : G.Walk u u}
    (hp : G.IsLongestCycle p) : {x : V | x ∈ p.support}.ncard = p.length :=
  ncard_support_eq_length_of_isCycle hp.isCycle

/-- Every finite `k`-vertex-connected simple graph (`2 ≤ k`) contains a cycle. -/
theorem IsVertexConnected.exists_isCycle [Finite V] {k : ℕ} (hk : 2 ≤ k)
    (hG : G.IsVertexConnected k) : ∃ (u : V) (p : G.Walk u u), p.IsCycle := by
  have h2 : G.IsVertexConnected 2 := hG.anti (by exact_mod_cast hk)
  have hcard : 3 ≤ Nat.card V := h2.add_one_le_natCard
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨c, hc, -⟩ := h2.exists_isCycle_mem_support huv
  exact ⟨u, c, hc⟩

/-- Every finite `k`-vertex-connected simple graph (`2 ≤ k`) contains a longest cycle. -/
theorem IsVertexConnected.exists_isLongestCycle [Finite V] {k : ℕ} (hk : 2 ≤ k)
    (hG : G.IsVertexConnected k) : ∃ (u : V) (p : G.Walk u u), G.IsLongestCycle p := by
  obtain ⟨u₀, p₀, hp₀⟩ := hG.exists_isCycle hk
  let S : Set ℕ := {n : ℕ | ∃ (v : V) (q : G.Walk v v), q.IsCycle ∧ q.length = n}
  have hSfin : S.Finite := (Set.finite_le_nat (Nat.card V)).subset fun n ⟨_, _, hq, hn⟩ ↦ by
    rw [← hn, ← ncard_support_eq_length_of_isCycle hq, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
  obtain ⟨m, hm, hmax⟩ := hSfin.exists_maximal ⟨p₀.length, u₀, p₀, hp₀, rfl⟩
  obtain ⟨u, p, hp, rfl⟩ := hm
  refine ⟨u, p, hp, fun v q hq ↦ ?_⟩
  by_contra! hlt
  exact (hmax ⟨v, q, hq, rfl⟩ hlt.le).not_gt hlt

end LongestCycle

/-! ### 2. Smith's Longest Cycle Conjecture -/

section Conjecture

universe u

private lemma ncard_inter_support_map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {a b : V} (p : G.Walk a a) (q : G.Walk b b) :
    {y : W | y ∈ (p.map e.toHom).support ∧ y ∈ (q.map e.toHom).support}.ncard =
      {x : V | x ∈ p.support ∧ x ∈ q.support}.ncard := by
  have himg : {y : W | y ∈ (p.map e.toHom).support ∧ y ∈ (q.map e.toHom).support} =
      e '' {x : V | x ∈ p.support ∧ x ∈ q.support} := by
    ext y
    simp only [Set.mem_ofPred_eq, Walk.support_map, List.mem_map, Set.mem_image]
    constructor
    · rintro ⟨⟨x, hxp, rfl⟩, ⟨x', hxq, hxx'⟩⟩
      exact ⟨x, ⟨hxp, e.injective hxx' ▸ hxq⟩, rfl⟩
    · rintro ⟨x, ⟨hxp, hxq⟩, rfl⟩
      exact ⟨⟨x, hxp, rfl⟩, ⟨x, hxq, rfl⟩⟩
  rw [himg, Set.ncard_image_of_injective _ e.injective]

/-- **Smith's Longest Cycle Conjecture (1984)** (open): for every `k ≥ 2`, any two longest cycles
in a finite `k`-vertex-connected simple graph share at least `k` vertices. -/
def SmithLongestCycleConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) {k : ℕ}, 2 ≤ k → G.IsVertexConnected k →
    ∀ ⦃u v : Fin n⦄ {p : G.Walk u u} {q : G.Walk v v},
      G.IsLongestCycle p → G.IsLongestCycle q →
        k ≤ {x : Fin n | x ∈ p.support ∧ x ∈ q.support}.ncard

/-- Definitional expansion of `SimpleGraph.SmithLongestCycleConjecture`. -/
lemma smithLongestCycleConjecture_def :
    SmithLongestCycleConjecture =
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) {k : ℕ}, 2 ≤ k → G.IsVertexConnected k →
        ∀ ⦃u v : Fin n⦄ {p : G.Walk u u} {q : G.Walk v v},
          G.IsLongestCycle p → G.IsLongestCycle q →
            k ≤ {x : Fin n | x ∈ p.support ∧ x ∈ q.support}.ncard) :=
  rfl

/-- `SimpleGraph.SmithLongestCycleConjecture` holds if and only if it holds for all finite simple
graphs on arbitrary vertex types in universe `u`. -/
theorem smithLongestCycleConjecture_iff_univ :
    SmithLongestCycleConjecture ↔
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V) {k : ℕ}, 2 ≤ k → G.IsVertexConnected k →
        ∀ ⦃u v : V⦄ {p : G.Walk u u} {q : G.Walk v v},
          G.IsLongestCycle p → G.IsLongestCycle q →
            k ≤ {x : V | x ∈ p.support ∧ x ∈ q.support}.ncard := by
  constructor
  · intro h V _ G k hk hG u v p q hp hq
    let e := Finite.equivFin V
    let φ : G ≃g G.map e := Iso.map e G
    have hbound := h (Nat.card V) (G.map e) hk (φ.isVertexConnected_iff.mpr hG)
      ((φ.isLongestCycle_map_iff p).mpr hp) ((φ.isLongestCycle_map_iff q).mpr hq)
    rwa [ncard_inter_support_map_iso φ p q] at hbound
  · intro h n G k hk hG u v p q hp hq
    let φ : G ≃g G.map Equiv.ulift.{u}.symm := Iso.map Equiv.ulift.{u}.symm G
    have hbound := h (G.map Equiv.ulift.{u}.symm) hk (φ.isVertexConnected_iff.mpr hG)
      ((φ.isLongestCycle_map_iff p).mpr hp) ((φ.isLongestCycle_map_iff q).mpr hq)
    rwa [ncard_inter_support_map_iso φ p q] at hbound

/-- Conditional on `SimpleGraph.SmithLongestCycleConjecture`, any two longest cycles in a finite
`k`-vertex-connected simple graph (`2 ≤ k`) share at least `k` vertices. -/
theorem SmithLongestCycleConjecture.le_ncard_inter {V : Type u} [Finite V]
    (hc : SmithLongestCycleConjecture) {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (hG : G.IsVertexConnected k) {u v : V} {p : G.Walk u u} {q : G.Walk v v}
    (hp : G.IsLongestCycle p) (hq : G.IsLongestCycle q) :
    k ≤ {x : V | x ∈ p.support ∧ x ∈ q.support}.ncard :=
  smithLongestCycleConjecture_iff_univ.{u}.mp hc G hk hG hp hq

/-- Conditional on `SimpleGraph.SmithLongestCycleConjecture`, any two longest cycles in a finite
`k`-vertex-connected simple graph (`2 ≤ k`) share a `k`-element vertex finset. -/
theorem SmithLongestCycleConjecture.exists_finset_card_eq_subset_inter {V : Type u} [Finite V]
    (hc : SmithLongestCycleConjecture) {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (hG : G.IsVertexConnected k) {u v : V} {p : G.Walk u u} {q : G.Walk v v}
    (hp : G.IsLongestCycle p) (hq : G.IsLongestCycle q) :
    ∃ S : Finset V, #S = k ∧ ∀ x ∈ S, x ∈ p.support ∧ x ∈ q.support := by
  classical
  have hle : k ≤ ({x : V | x ∈ p.support ∧ x ∈ q.support} : Set V).ncard :=
    hc.le_ncard_inter hk hG hp hq
  let T : Finset V := p.support.toFinset ∩ q.support.toFinset
  have hTset : (T : Set V) = {x : V | x ∈ p.support ∧ x ∈ q.support} := by
    ext x
    simp [T]
  rw [← hTset, Set.ncard_coe_finset] at hle
  obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨S, hScard, fun x hx ↦ by simpa [T] using hST hx⟩

end Conjecture

/-! ### 3. Unconditional `k = 2` Base Case -/

section TwoConnected

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_longer_arc_of_isCycle {u x : V} {p : G.Walk u u}
    (hp : p.IsCycle) (hx : x ∈ p.support) (hux : x ≠ u) :
    ∃ r : G.Walk u x, r.IsPath ∧ (∀ z ∈ r.support, z ∈ p.support) ∧ p.length ≤ 2 * r.length := by
  classical
  let p₁ : G.Walk u x := p.takeUntil x hx
  let p₂ : G.Walk x u := p.dropUntil x hx
  have hspec : p₁.append p₂ = p := p.take_spec hx
  have hpcyc : (p₁.append p₂).IsCycle := hspec ▸ hp
  have hp₁ : p₁.IsPath := hpcyc.isPath_of_append_left (Walk.not_nil_of_ne hux)
  have hp₂ : p₂.IsPath := hpcyc.isPath_of_append_right (Walk.not_nil_of_ne hux.symm)
  have hlen : p₁.length + p₂.length = p.length := by
    rw [← Walk.length_append, hspec]
  by_cases hcmp : p₂.length ≤ p₁.length
  · exact ⟨p₁, hp₁, fun z hz ↦ p.support_takeUntil_subset_support hx hz, by omega⟩
  · refine ⟨p₂.reverse, hp₂.reverse, fun z hz ↦ ?_, by simp only [Walk.length_reverse]; omega⟩
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact p.support_dropUntil_subset_support hx hz

private lemma two_le_ncard_inter_of_isLongestCycle_aux_disjoint [Finite V]
    (hG : G.IsVertexConnected 2) {u v : V} {p : G.Walk u u} {q : G.Walk v v}
    (hp : G.IsLongestCycle p) (hq : G.IsLongestCycle q)
    (hdisj : ∀ z, z ∈ p.support → z ∉ q.support) : False := by
  classical
  let A : Finset V := p.support.toFinset
  let B : Finset V := q.support.toFinset
  have hAcard : #A = p.length := by
    have hAset : (A : Set V) = {x : V | x ∈ p.support} := by ext x; simp [A]
    rw [← Set.ncard_coe_finset, hAset, hp.ncard_support_eq_length]
  have hBcard : #B = q.length := by
    have hBset : (B : Set V) = {x : V | x ∈ q.support} := by ext x; simp [B]
    rw [← Set.ncard_coe_finset, hBset, hq.ncard_support_eq_length]
  have hA2 : 2 ≤ #A := by rw [hAcard]; have := hp.three_le_length; omega
  have hB2 : 2 ≤ #B := by rw [hBcard]; have := hq.three_le_length; omega
  obtain ⟨a, b, P, ha, hb, hP, hint, hPdisj⟩ :=
    (forall_exists_walk_iff_exists_paths (G := G) A B 2).mp fun X hX ↦ by
      obtain ⟨a₀, ha₀, ha₀X⟩ := exists_mem_notMem_of_card_lt_card (hX.trans_le hA2)
      obtain ⟨b₀, hb₀, hb₀X⟩ := exists_mem_notMem_of_card_lt_card (hX.trans_le hB2)
      have hpre := (isVertexConnected_iff.mp hG).2 (s := (X : Set V))
        (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hX)
      obtain ⟨w, hw⟩ := reachable_induce_iff.mp (hpre ⟨a₀, ha₀X⟩ ⟨b₀, hb₀X⟩)
      exact ⟨a₀, ha₀, b₀, hb₀, w, fun z hz ↦ by simpa using hw z hz⟩
  have ha0 : a 0 ∈ p.support := by simpa [A] using ha 0
  have ha1 : a 1 ∈ p.support := by simpa [A] using ha 1
  have hb0 : b 0 ∈ q.support := by simpa [B] using hb 0
  have hb1 : b 1 ∈ q.support := by simpa [B] using hb 1
  have ha01 : a 0 ≠ a 1 := fun heq ↦ hPdisj (by decide : (0 : Fin 2) ≠ 1)
    (P 0).start_mem_support (by rw [heq]; exact (P 1).start_mem_support)
  have hb01 : b 0 ≠ b 1 := fun heq ↦ hPdisj (by decide : (0 : Fin 2) ≠ 1)
    (P 0).end_mem_support (by rw [heq]; exact (P 1).end_mem_support)
  have hP0_len : 1 ≤ (P 0).length := Walk.not_nil_iff_lt_length.mp
    (Walk.not_nil_of_ne fun heq ↦ hdisj (a 0) ha0 (by rw [heq]; exact hb0))
  have hP1_len : 1 ≤ (P 1).length := Walk.not_nil_iff_lt_length.mp
    (Walk.not_nil_of_ne fun heq ↦ hdisj (a 1) ha1 (by rw [heq]; exact hb1))
  let p' : G.Walk (a 0) (a 0) := p.rotate (a 0) ha0
  let q' : G.Walk (b 1) (b 1) := q.rotate (b 1) hb1
  have hp' : G.IsLongestCycle p' := hp.rotate ha0
  have hq' : G.IsLongestCycle q' := hq.rotate hb1
  have ha1' : a 1 ∈ p'.support := (p.mem_support_rotate_iff (a 0) ha0).mpr ha1
  have hb0' : b 0 ∈ q'.support := (q.mem_support_rotate_iff (b 1) hb1).mpr hb0
  obtain ⟨Ap, hAp_path, hAp_supp, hAp_len⟩ :=
    exists_longer_arc_of_isCycle hp'.isCycle ha1' ha01.symm
  obtain ⟨Aq, hAq_path, hAq_supp, hAq_len⟩ :=
    exists_longer_arc_of_isCycle hq'.isCycle hb0' hb01
  have hAp_p : ∀ z ∈ Ap.support, z ∈ p.support := fun z hz ↦
    (p.mem_support_rotate_iff (a 0) ha0).mp (hAp_supp z hz)
  have hAq_q : ∀ z ∈ Aq.support, z ∈ q.support := fun z hz ↦
    (q.mem_support_rotate_iff (b 1) hb1).mp (hAq_supp z hz)
  let R : G.Walk (a 1) (b 0) := (P 1).append Aq
  have hR_path : R.IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hP 1, hAq_path.tail, fun z hzP hzAq ↦ ?_⟩
    have hzB : z ∈ B := by simpa [B] using hAq_q z (List.mem_of_mem_tail hzAq)
    by_cases hza1 : z = a 1
    · exact hdisj z (hza1 ▸ ha1) (by simpa [B] using hzB)
    · by_cases hzb1 : z = b 1
      · exact hAq_path.start_notMem_tail_support (hzb1 ▸ hzAq)
      · exact (hint 1 z hzP hza1 hzb1).2 hzB
  have hb0_ne_a1 : b 0 ≠ a 1 := fun heq ↦ hdisj (a 1) ha1 (heq ▸ hb0)
  have hC : ((Ap.append R).append (P 0).reverse).IsCycle := by
    refine (hP 0).isCycle_append_append_reverse hAp_path hR_path hb0_ne_a1 ?_ ?_ ?_
    · intro z hzP hzAp
      have hzA : z ∈ A := by simpa [A] using hAp_p z hzAp
      by_contra hza0
      by_cases hzb0 : z = b 0
      · exact hdisj z (by simpa [A] using hzA) (hzb0 ▸ hb0)
      · exact (hint 0 z hzP hza0 hzb0).1 hzA
    · intro z hzP hzR
      rw [Walk.mem_support_append_iff] at hzR
      rcases hzR with hzP1 | hzAq
      · exact (hPdisj (by decide : (0 : Fin 2) ≠ 1) hzP hzP1).elim
      · have hzB : z ∈ B := by simpa [B] using hAq_q z hzAq
        by_contra hzb0
        by_cases hza0 : z = a 0
        · exact hdisj z (hza0 ▸ ha0) (by simpa [B] using hzB)
        · exact (hint 0 z hzP hza0 hzb0).2 hzB
    · intro z hzAp hzR
      rw [Walk.mem_support_append_iff] at hzR
      rcases hzR with hzP1 | hzAq
      · have hzA : z ∈ A := by simpa [A] using hAp_p z hzAp
        by_contra hza1
        by_cases hzb1 : z = b 1
        · exact hdisj z (by simpa [A] using hzA) (hzb1 ▸ hb1)
        · exact (hint 1 z hzP1 hza1 hzb1).1 hzA
      · exact (hdisj z (hAp_p z hzAp) (hAq_q z hzAq)).elim
  have hlen_eq : p.length = q.length := hp.length_eq hq
  have hp'_len : p'.length = p.length := Walk.length_rotate p (a 0) ha0
  have hq'_len : q'.length = q.length := Walk.length_rotate q (b 1) hb1
  have hC_len : p.length + 2 ≤ ((Ap.append R).append (P 0).reverse).length := by
    simp only [R, Walk.length_append, Walk.length_reverse]
    omega
  have hle := hp.length_le hC
  omega

private lemma two_le_ncard_inter_of_isLongestCycle_aux_single
    (hG : G.IsVertexConnected 2) {u v s : V} {p : G.Walk u u} {q : G.Walk v v}
    (hp : G.IsLongestCycle p) (hq : G.IsLongestCycle q)
    (hsp : s ∈ p.support) (hsq : s ∈ q.support)
    (huniq : ∀ z, z ∈ p.support → z ∈ q.support → z = s) : False := by
  classical
  let p' : G.Walk s s := p.rotate s hsp
  let q' : G.Walk s s := q.rotate s hsq
  have hp' : G.IsLongestCycle p' := hp.rotate hsp
  have hq' : G.IsLongestCycle q' := hq.rotate hsq
  let a₀ : V := p'.snd
  let b₀ : V := q'.snd
  have ha₀_supp : a₀ ∈ p'.support := p'.getVert_mem_support 1
  have hb₀_supp : b₀ ∈ q'.support := q'.getVert_mem_support 1
  have ha₀_ne : a₀ ≠ s := (p'.adj_snd hp'.isCycle.not_nil).ne.symm
  have hb₀_ne : b₀ ≠ s := (q'.adj_snd hq'.isCycle.not_nil).ne.symm
  have hpre := (isVertexConnected_iff.mp hG).2 (s := ({s} : Set V)) (by simp)
  obtain ⟨w₀, hw₀⟩ := reachable_induce_iff.mp (hpre ⟨a₀, ha₀_ne⟩ ⟨b₀, hb₀_ne⟩)
  let w : G.Walk a₀ b₀ := w₀.bypass
  have hw_path : w.IsPath := w₀.bypass_isPath
  have hsw : s ∉ w.support := fun hs ↦ hw₀ s (w₀.support_bypass_subset_support hs) rfl
  obtain ⟨x, B₁, W₁, hwrev, hx_mem, hB₁_avoid, -⟩ :=
    Walk.exists_eq_append_of_exists_mem_support p'.support.toFinset w.reverse
      ⟨a₀, w.reverse.end_mem_support, by simpa using ha₀_supp⟩
  have hx : x ∈ p'.support := by simpa using hx_mem
  let r₁ : G.Walk x b₀ := B₁.reverse
  have hr₁_path : r₁.IsPath := by
    have hB₁ : B₁.IsPath := (hwrev ▸ hw_path.reverse).of_append_left
    exact hB₁.reverse
  have hsr₁ : s ∉ r₁.support := fun hs ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at hs
    have hmem : s ∈ w.reverse.support := by
      rw [hwrev, Walk.mem_support_append_iff]; exact .inl hs
    rw [Walk.support_reverse, List.mem_reverse] at hmem
    exact hsw hmem
  have hr₁_avoid : ∀ z ∈ r₁.support, z ≠ x → z ∉ p'.support := fun z hz hzx ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at hz
    simpa using hB₁_avoid z hz hzx
  obtain ⟨y, r, W₂, hr₁eq, hy_mem, hr_avoid, -⟩ :=
    Walk.exists_eq_append_of_exists_mem_support q'.support.toFinset r₁
      ⟨b₀, r₁.end_mem_support, by simpa using hb₀_supp⟩
  have hy : y ∈ q'.support := by simpa using hy_mem
  have hr_path : r.IsPath := (hr₁eq ▸ hr₁_path).of_append_left
  have hr_sub : r.support ⊆ r₁.support := fun z hz ↦ by
    rw [hr₁eq, Walk.mem_support_append_iff]; exact .inl hz
  have hsr : s ∉ r.support := fun hs ↦ hsr₁ (hr_sub hs)
  have hxs : x ≠ s := fun heq ↦ hsr (heq ▸ r.start_mem_support)
  have hys : y ≠ s := fun heq ↦ hsr (heq ▸ r.end_mem_support)
  have hyx : y ≠ x := fun heq ↦ by
    have hxp : x ∈ p.support := (p.mem_support_rotate_iff s hsp).mp hx
    have hxq : x ∈ q.support := (q.mem_support_rotate_iff s hsq).mp (heq ▸ hy)
    exact hxs (huniq x hxp hxq)
  obtain ⟨P, hP_path, hP_supp, hP_len⟩ := exists_longer_arc_of_isCycle hp'.isCycle hx hxs
  obtain ⟨Q, hQ_path, hQ_supp, hQ_len⟩ := exists_longer_arc_of_isCycle hq'.isCycle hy hys
  have hC : ((P.append r).append Q.reverse).IsCycle := by
    refine hQ_path.isCycle_append_append_reverse hP_path hr_path hyx ?_ ?_ ?_
    · intro z hzQ hzP
      exact huniq z ((p.mem_support_rotate_iff s hsp).mp (hP_supp z hzP))
        ((q.mem_support_rotate_iff s hsq).mp (hQ_supp z hzQ))
    · intro z hzQ hzr
      by_contra hzy
      exact (hr_avoid z hzr hzy) (by simpa using hQ_supp z hzQ)
    · intro z hzP hzr
      by_contra hzx
      exact hr₁_avoid z (hr_sub hzr) hzx (hP_supp z hzP)
  have hr_len : 1 ≤ r.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hyx.symm)
  have hlen_eq : p.length = q.length := hp.length_eq hq
  have hp'_len : p'.length = p.length := Walk.length_rotate p s hsp
  have hq'_len : q'.length = q.length := Walk.length_rotate q s hsq
  have hC_len : p.length + 1 ≤ ((P.append r).append Q.reverse).length := by
    simp only [Walk.length_append, Walk.length_reverse]
    omega
  have hle := hp.length_le hC
  omega

/-- **Base case `k = 2` of Smith's conjecture**: in any finite `2`-vertex-connected simple graph,
any two longest cycles share at least `2` vertices. -/
theorem IsVertexConnected.two_le_ncard_inter_of_isLongestCycle [Finite V]
    (hG : G.IsVertexConnected 2) {u v : V} {p : G.Walk u u} {q : G.Walk v v}
    (hp : G.IsLongestCycle p) (hq : G.IsLongestCycle q) :
    2 ≤ {x : V | x ∈ p.support ∧ x ∈ q.support}.ncard := by
  classical
  by_contra! hlt
  let I : Finset V := p.support.toFinset ∩ q.support.toFinset
  have hIset : (I : Set V) = {x : V | x ∈ p.support ∧ x ∈ q.support} := by ext x; simp [I]
  have hIcard : #I ≤ 1 := by
    have hlt' := hlt
    rw [← hIset, Set.ncard_coe_finset] at hlt'
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hIcard with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    refine two_le_ncard_inter_of_isLongestCycle_aux_disjoint hG hp hq fun z hzp hzq ↦ ?_
    have hzI : z ∈ I := Finset.mem_inter.mpr ⟨by simpa using hzp, by simpa using hzq⟩
    rw [h0] at hzI
    exact absurd hzI (Finset.notMem_empty z)
  · obtain ⟨s, hsI⟩ := Finset.card_eq_one.mp h1
    have hsmem : s ∈ I := hsI ▸ Finset.mem_singleton_self s
    rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at hsmem
    refine two_le_ncard_inter_of_isLongestCycle_aux_single hG hp hq hsmem.1 hsmem.2
      fun z hzp hzq ↦ ?_
    have hzI : z ∈ I := Finset.mem_inter.mpr ⟨by simpa using hzp, by simpa using hzq⟩
    rw [hsI, Finset.mem_singleton] at hzI
    exact hzI

end TwoConnected

/-! ### 4. Complete Graphs -/

section CompleteGraph

variable {V : Type*}

/-- Every longest cycle in the complete graph `⊤ : SimpleGraph V` visits every vertex of `V`. -/
theorem IsLongestCycle.mem_support_top {u : V} {p : (⊤ : SimpleGraph V).Walk u u}
    (hp : (⊤ : SimpleGraph V).IsLongestCycle p) (x : V) : x ∈ p.support := by
  by_contra hx
  cases hcons : p with
  | nil => exact hp.isCycle.not_nil (hcons ▸ Walk.Nil.nil)
  | @cons _ w _ huw rest =>
    have hw_mem : w ∈ p.support := by rw [hcons]; simp
    have hux : u ≠ x := fun heq ↦ hx (heq ▸ p.start_mem_support)
    have hxw : x ≠ w := fun heq ↦ hx (heq ▸ hw_mem)
    have hx_rest : x ∉ rest.support := fun hmem ↦ hx (by rw [hcons, Walk.support_cons]; simp [hmem])
    have hrest_cyc : (Walk.cons huw rest).IsCycle := hcons ▸ hp.isCycle
    have hrest_path : rest.IsPath := ((Walk.cons_isCycle_iff rest huw).mp hrest_cyc).1
    let p' : (⊤ : SimpleGraph V).Walk u u := Walk.cons hux (Walk.cons hxw rest)
    have hp'_cyc : p'.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨(Walk.cons_isPath_iff hxw rest).mpr ⟨hrest_path, hx_rest⟩, ?_⟩
      rw [Walk.edges_cons, List.mem_cons, not_or]
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · have hmem : u ∈ s(x, w) := heq ▸ Sym2.mem_mk_left u x
        rw [Sym2.mem_iff] at hmem
        exact hmem.elim hux (fun huw_eq ↦ huw.ne huw_eq)
      · exact hx_rest (rest.snd_mem_support_of_mem_edges heq)
    have hlen := hp.length_le hp'_cyc
    have hlen' : p'.length = p.length + 1 := by
      rw [hcons]; simp [p']
    omega

/-- In a complete graph `⊤ : SimpleGraph V`, any two longest cycles share all `Nat.card V`
vertices. -/
theorem ncard_inter_top_of_isLongestCycle {u v : V}
    {p : (⊤ : SimpleGraph V).Walk u u} {q : (⊤ : SimpleGraph V).Walk v v}
    (hp : (⊤ : SimpleGraph V).IsLongestCycle p) (hq : (⊤ : SimpleGraph V).IsLongestCycle q) :
    {x : V | x ∈ p.support ∧ x ∈ q.support}.ncard = Nat.card V := by
  have huniv : {x : V | x ∈ p.support ∧ x ∈ q.support} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ ⟨hp.mem_support_top x, hq.mem_support_top x⟩
  rw [huniv, Set.ncard_univ]

/-- **Complete graph case of Smith's conjecture**: in any finite complete graph `⊤ : SimpleGraph V`
that is `k`-vertex-connected, any two longest cycles share at least `k` vertices (in fact all
`Nat.card V` vertices). -/
theorem smith_completeGraph [Finite V] {k : ℕ} (hG : (⊤ : SimpleGraph V).IsVertexConnected k)
    {u v : V} {p : (⊤ : SimpleGraph V).Walk u u} {q : (⊤ : SimpleGraph V).Walk v v}
    (hp : (⊤ : SimpleGraph V).IsLongestCycle p) (hq : (⊤ : SimpleGraph V).IsLongestCycle q) :
    k ≤ {x : V | x ∈ p.support ∧ x ∈ q.support}.ncard := by
  rw [ncard_inter_top_of_isLongestCycle hp hq]
  have := hG.add_one_le_natCard
  omega

end CompleteGraph

/-! ### 5. Tightness and Sharpness Witnesses -/

section Witnesses

private def k24Graph : SimpleGraph (Fin 6) where
  Adj u v := (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)
  symm.symm _ _ h := h.elim (fun ⟨h1, h2⟩ ↦ .inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ .inl ⟨h2, h1⟩)
  loopless.irrefl _ h := by omega

private lemma k24Graph_adj (u v : Fin 6) :
    k24Graph.Adj u v ↔ (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2) :=
  Iff.rfl

private lemma isVertexConnected_k24Graph : k24Graph.IsVertexConnected 2 := by
  rw [isVertexConnected_iff]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact_mod_cast (by omega : 2 + 1 ≤ 6)
  have hs1 : s.encard ≤ 1 := Order.le_of_lt_add_one hs
  have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp hs1
  have hleft : ∃ c₀ : Fin 6, c₀.val < 2 ∧ c₀ ∉ s := by
    by_cases h0 : (0 : Fin 6) ∈ s
    · exact ⟨1, by decide, fun h1 ↦ by
        have := hsub h0 h1
        exact (by decide : (0 : Fin 6) ≠ 1) this⟩
    · exact ⟨0, by decide, h0⟩
  have hright : ∃ c₁ : Fin 6, 2 ≤ c₁.val ∧ c₁ ∉ s := by
    by_cases h2 : (2 : Fin 6) ∈ s
    · exact ⟨3, by decide, fun h3 ↦ by
        have := hsub h2 h3
        exact (by decide : (2 : Fin 6) ≠ 3) this⟩
    · exact ⟨2, by decide, h2⟩
  obtain ⟨c₀, hc₀, hc₀s⟩ := hleft
  obtain ⟨c₁, hc₁, hc₁s⟩ := hright
  have hc01 : (k24Graph.induce sᶜ).Adj ⟨c₀, hc₀s⟩ ⟨c₁, hc₁s⟩ := by
    rw [induce_adj, k24Graph_adj]
    exact .inl ⟨hc₀, hc₁⟩
  have hreach : ∀ v : ↑sᶜ, (k24Graph.induce sᶜ).Reachable ⟨c₀, hc₀s⟩ v := fun v ↦ by
    by_cases hv : v.val.val < 2
    · have hadj : (k24Graph.induce sᶜ).Adj ⟨c₁, hc₁s⟩ v := by
        rw [induce_adj, k24Graph_adj]
        exact .inr ⟨hc₁, hv⟩
      exact hc01.reachable.trans hadj.reachable
    · have hadj : (k24Graph.induce sᶜ).Adj ⟨c₀, hc₀s⟩ v := by
        rw [induce_adj, k24Graph_adj]
        exact .inl ⟨hc₀, by omega⟩
      exact hadj.reachable
  intro a b
  exact (hreach a).symm.trans (hreach b)

private lemma length_le_four_of_isCycle_k24Graph {u : Fin 6} {c : k24Graph.Walk u u}
    (hc : c.IsCycle) : c.length ≤ 4 := by
  have hstep : ∀ i : ℕ, i ≤ c.length →
      ((c.getVert i).val < 2 ↔ (i % 2 = 0 ↔ (c.getVert 0).val < 2)) := by
    intro i hi
    induction i with
    | zero => simp
    | succ k ih =>
      have hk := ih (by omega)
      have hadj := c.adj_getVert_succ (by omega : k < c.length)
      rw [k24Graph_adj] at hadj
      have hflip : (c.getVert (k + 1)).val < 2 ↔ ¬ (c.getVert k).val < 2 := by omega
      rw [hflip, hk]
      omega
  have heven : c.length % 2 = 0 := by
    have hl := hstep c.length le_rfl
    rw [Walk.getVert_length, Walk.getVert_zero] at hl
    omega
  by_contra! hgt
  have h5 : 6 ≤ c.length := by omega
  have hinj := hc.getVert_injOn'
  let p3 : ℕ → Fin 6 := fun i ↦ c.getVert i
  have hne : ∀ i j : ℕ, i ≤ 5 → j ≤ 5 → i ≠ j → (p3 i).val ≠ (p3 j).val := fun i j hi hj hij hEq ↦
    hij (hinj (by simp; omega) (by simp; omega)
      (Fin.ext hEq))
  by_cases h0 : (c.getVert 0).val < 2
  · have ha : (p3 0).val < 2 := h0
    have hb : (p3 2).val < 2 := (hstep 2 (by omega)).mpr ⟨fun _ ↦ h0, fun _ ↦ by decide⟩
    have hc4 : (p3 4).val < 2 := (hstep 4 (by omega)).mpr ⟨fun _ ↦ h0, fun _ ↦ by decide⟩
    have h02 := hne 0 2 (by omega) (by omega) (by omega)
    have h04 := hne 0 4 (by omega) (by omega) (by omega)
    have h24 := hne 2 4 (by omega) (by omega) (by omega)
    omega
  · have ha : (p3 1).val < 2 := (hstep 1 (by omega)).mpr
      ⟨fun h1 ↦ absurd h1 (by decide), fun hc0 ↦ absurd hc0 h0⟩
    have hb : (p3 3).val < 2 := (hstep 3 (by omega)).mpr
      ⟨fun h3 ↦ absurd h3 (by decide), fun hc0 ↦ absurd hc0 h0⟩
    have hc5 : (p3 5).val < 2 := (hstep 5 (by omega)).mpr
      ⟨fun h5' ↦ absurd h5' (by decide), fun hc0 ↦ absurd hc0 h0⟩
    have h13 := hne 1 3 (by omega) (by omega) (by omega)
    have h15 := hne 1 5 (by omega) (by omega) (by omega)
    have h35 := hne 3 5 (by omega) (by omega) (by omega)
    omega

/-- **Tightness witness for `k = 2`**: on the complete bipartite graph `K_{2, 4}` realized on
`Fin 6`, `G.IsVertexConnected 2` holds and two longest cycles (of length `4`) meet in
**exactly `2` vertices**. -/
theorem exists_isVertexConnected_two_longestCycles_inter_eq_two :
    ∃ (G : SimpleGraph (Fin 6)) (u v : Fin 6) (p : G.Walk u u) (q : G.Walk v v),
      G.IsVertexConnected 2 ∧ G.IsLongestCycle p ∧ G.IsLongestCycle q ∧
        {x : Fin 6 | x ∈ p.support ∧ x ∈ q.support}.ncard = 2 := by
  let p : k24Graph.Walk 0 0 :=
    Walk.cons (by simp [k24Graph_adj] : k24Graph.Adj 0 2)
      (Walk.cons (by simp [k24Graph_adj] : k24Graph.Adj 2 1)
        (Walk.cons (by simp [k24Graph_adj] : k24Graph.Adj 1 3)
          (Walk.cons (by simp [k24Graph_adj] : k24Graph.Adj 3 0) Walk.nil)))
  let q : k24Graph.Walk 0 0 :=
    Walk.cons (by simp [k24Graph_adj] : k24Graph.Adj 0 4)
      (Walk.cons (by simp [k24Graph_adj] : k24Graph.Adj 4 1)
        (Walk.cons (by simp [k24Graph_adj] : k24Graph.Adj 1 5)
          (Walk.cons (by simp [k24Graph_adj] : k24Graph.Adj 5 0) Walk.nil)))
  have hp_cyc : p.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨by simp [p]⟩, by simp [p], by simp [p]⟩
  have hq_cyc : q.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨by simp [q]⟩, by simp [q], by simp [q]⟩
  have hp_long : k24Graph.IsLongestCycle p :=
    ⟨hp_cyc, fun _ c hc ↦ (length_le_four_of_isCycle_k24Graph hc).trans (by simp [p])⟩
  have hq_long : k24Graph.IsLongestCycle q :=
    ⟨hq_cyc, fun _ c hc ↦ (length_le_four_of_isCycle_k24Graph hc).trans (by simp [q])⟩
  have hinter : {x : Fin 6 | x ∈ p.support ∧ x ∈ q.support} = ({0, 1} : Set (Fin 6)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, p, q,
      Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
    fin_cases x <;> decide
  refine ⟨k24Graph, 0, 0, p, q, isVertexConnected_k24Graph, hp_long, hq_long, ?_⟩
  rw [hinter, Set.ncard_pair (by decide : (0 : Fin 6) ≠ 1)]

private def twoTrianglesBridgeGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val))) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm.symm u v h := by
    rcases h with ⟨hne, hside⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨hne.symm, hside.elim (fun ⟨h1, h2⟩ ↦ .inl ⟨h2, h1⟩)
        (fun ⟨h1, h2⟩ ↦ .inr ⟨h2, h1⟩)⟩
    · exact .inr (.inr ⟨rfl, rfl⟩)
    · exact .inr (.inl ⟨rfl, rfl⟩)
  loopless.irrefl u h := by
    rcases h with ⟨hne, -⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact hne rfl
    · exact (by decide : (2 : Fin 6) ≠ 3) h
    · exact (by decide : (3 : Fin 6) ≠ 2) h

private lemma twoTrianglesBridgeGraph_adj (u v : Fin 6) :
    twoTrianglesBridgeGraph.Adj u v ↔
      (u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val))) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) :=
  Iff.rfl

private lemma isVertexConnected_twoTrianglesBridgeGraph :
    twoTrianglesBridgeGraph.IsVertexConnected 1 := by
  rw [isVertexConnected_one]
  refine ⟨(connected_iff_exists_forall_reachable twoTrianglesBridgeGraph).mpr ⟨2, fun v ↦ ?_⟩,
    inferInstance⟩
  have h23 : twoTrianglesBridgeGraph.Reachable 2 3 :=
    Adj.reachable (by simp [twoTrianglesBridgeGraph_adj])
  by_cases hv : v.val < 3
  · by_cases hv2 : v = 2
    · subst hv2; rfl
    · exact Adj.reachable (by simp [twoTrianglesBridgeGraph_adj, Ne.symm hv2, hv])
  · by_cases hv3 : v = 3
    · subst hv3; exact h23
    · have hadj : twoTrianglesBridgeGraph.Adj 3 v := by
        simp [twoTrianglesBridgeGraph_adj, Ne.symm hv3, show 3 ≤ v.val by omega]
      exact h23.trans hadj.reachable

private lemma isBridge_twoTrianglesBridgeGraph :
    twoTrianglesBridgeGraph.IsBridge s(2, 3) := by
  rw [isBridge_iff]
  rintro ⟨w⟩
  have hstay : ∀ {a b : Fin 6} (p : (twoTrianglesBridgeGraph.deleteEdges {s(2, 3)}).Walk a b),
      a.val < 3 → b.val < 3 := by
    intro a b p ha
    induction p with
    | nil => exact ha
    | @cons x y z hxy _ ih =>
      rw [deleteEdges_adj, Set.mem_singleton_iff, twoTrianglesBridgeGraph_adj] at hxy
      rcases hxy.1 with ⟨-, ⟨-, hy⟩ | ⟨hx, -⟩⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ih hy
      · omega
      · exact absurd rfl hxy.2
      · omega
  exact (by decide : ¬ (3 : Fin 6).val < 3) (hstay w (by decide))

private lemma length_le_three_of_isCycle_twoTrianglesBridgeGraph {u : Fin 6}
    {c : twoTrianglesBridgeGraph.Walk u u} (hc : c.IsCycle) : c.length ≤ 3 := by
  have hnobridge : s(2, 3) ∉ c.edges := isBridge_twoTrianglesBridgeGraph.notMem_edges_of_isCycle hc
  have hside_adj : ∀ {a b : Fin 6}, twoTrianglesBridgeGraph.Adj a b → s(a, b) ≠ s(2, 3) →
      (a.val < 3 ↔ b.val < 3) := by
    intro a b hadj hne
    rw [twoTrianglesBridgeGraph_adj] at hadj
    rcases hadj with ⟨-, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [ha, hb]
    · omega
    · exact (hne rfl).elim
    · exact (hne (Sym2.eq_swap)).elim
  have hwalk : ∀ {a b : Fin 6} (p : twoTrianglesBridgeGraph.Walk a b),
      s(2, 3) ∉ p.edges → ∀ z ∈ p.support, (z.val < 3 ↔ a.val < 3) := by
    intro a b p hp z hz
    induction p with
    | nil => simp_all
    | @cons x y w hxy q ih =>
      rw [Walk.edges_cons, List.mem_cons, not_or] at hp
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hzq
      · rfl
      · have hxy' : s(x, y) ≠ s(2, 3) := fun heq ↦ hp.1 heq.symm
        exact (ih hp.2 hzq).trans (hside_adj hxy hxy').symm
  have htail : ∀ z ∈ c.support.tail, z.val < 3 ↔ u.val < 3 := fun z hz ↦
    hwalk c hnobridge z (Walk.cons_tail_support c ▸ List.mem_cons_of_mem u hz)
  have hcard_tail : c.support.tail.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hc.support_nodup]
    have hcons := congrArg List.length (Walk.cons_tail_support c)
    rw [List.length_cons, Walk.length_support] at hcons
    omega
  rw [← hcard_tail]
  by_cases hu : u.val < 3
  · have hsub : c.support.tail.toFinset ⊆ ({0, 1, 2} : Finset (Fin 6)) := by
      intro z hz
      have hzu := (htail z (List.mem_toFinset.mp hz)).mpr hu
      fin_cases z <;> simp_all
    exact (Finset.card_le_card hsub).trans (by decide)
  · have hsub : c.support.tail.toFinset ⊆ ({3, 4, 5} : Finset (Fin 6)) := by
      intro z hz
      have hzu : ¬ z.val < 3 := fun hz' ↦ hu ((htail z (List.mem_toFinset.mp hz)).mp hz')
      fin_cases z <;> simp_all
    exact (Finset.card_le_card hsub).trans (by decide)

/-- **Sharpness of `2 ≤ k` in Smith's conjecture**: on the `1`-vertex-connected graph of two
disjoint triangles on `Fin 6` joined by a single bridge edge, two longest cycles (of length `3`)
are completely vertex-disjoint (`0` shared vertices). -/
theorem exists_isVertexConnected_one_longestCycles_disjoint :
    ∃ (G : SimpleGraph (Fin 6)) (u v : Fin 6) (p : G.Walk u u) (q : G.Walk v v),
      G.IsVertexConnected 1 ∧ G.IsLongestCycle p ∧ G.IsLongestCycle q ∧
        {x : Fin 6 | x ∈ p.support ∧ x ∈ q.support}.ncard = 0 := by
  let p : twoTrianglesBridgeGraph.Walk 0 0 :=
    Walk.cons (by simp [twoTrianglesBridgeGraph_adj] : twoTrianglesBridgeGraph.Adj 0 1)
      (Walk.cons (by simp [twoTrianglesBridgeGraph_adj] : twoTrianglesBridgeGraph.Adj 1 2)
        (Walk.cons (by simp [twoTrianglesBridgeGraph_adj] : twoTrianglesBridgeGraph.Adj 2 0)
          Walk.nil))
  let q : twoTrianglesBridgeGraph.Walk 3 3 :=
    Walk.cons (by simp [twoTrianglesBridgeGraph_adj] : twoTrianglesBridgeGraph.Adj 3 4)
      (Walk.cons (by simp [twoTrianglesBridgeGraph_adj] : twoTrianglesBridgeGraph.Adj 4 5)
        (Walk.cons (by simp [twoTrianglesBridgeGraph_adj] : twoTrianglesBridgeGraph.Adj 5 3)
          Walk.nil))
  have hp_cyc : p.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨by simp [p]⟩, by simp [p], by simp [p]⟩
  have hq_cyc : q.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨by simp [q]⟩, by simp [q], by simp [q]⟩
  have hp_long : twoTrianglesBridgeGraph.IsLongestCycle p :=
    ⟨hp_cyc, fun _ c hc ↦
      (length_le_three_of_isCycle_twoTrianglesBridgeGraph hc).trans (by simp [p])⟩
  have hq_long : twoTrianglesBridgeGraph.IsLongestCycle q :=
    ⟨hq_cyc, fun _ c hc ↦
      (length_le_three_of_isCycle_twoTrianglesBridgeGraph hc).trans (by simp [q])⟩
  have hinter : {x : Fin 6 | x ∈ p.support ∧ x ∈ q.support} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, p, q, Walk.support_cons,
      Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
    fin_cases x <;> decide
  refine ⟨twoTrianglesBridgeGraph, 0, 3, p, q, isVertexConnected_twoTrianglesBridgeGraph,
    hp_long, hq_long, ?_⟩
  rw [hinter, Set.ncard_empty]

end Witnesses

end SimpleGraph
