module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteVine
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import TauCeti.Combinatorics.SimpleGraph.Connectivity.CommonCycle

/-!
# Jackson's Long-Cycle Theorem for Asymmetric 2-Connected Bipartite Graphs

This module proves Bill Jackson's asymmetric long-cycle theorem for `2`-vertex-connected finite
bipartite graphs under standard Lean axioms: if `G` is a `2`-vertex-connected finite simple graph
with covering bipartition `(A, B)` satisfying `#B ≤ #A`, every vertex in `A` has degree at least
`s`, and every vertex in `B` has degree at least `t`, then `G` contains a simple cycle of length at
least `2 * min #B (min (s + t - 1) (2 * s - 2))`.

The proof combines three main ingredients:
1. Parameter reduction to `3 ≤ s`, `2 ≤ t`, and `t ≤ s - 1` using `2`-connectivity (`4 ≤ c₀.length`
   for an initial cycle `c₀`, and `2 ≤ G.degree v` at every vertex).
2. A Dulmage–Mendelsohn Hall-deficiency decomposition `B = B₀ ⊔ T`, `A = A₀ ⊔ N_G(T)` where `T ⊆ B`
   has minimum cardinality among subsets maximizing `#S - #(N_G(S))`, yielding injective Hall
   matchings `M₀ : B₀ → A₀` and `M₁ : N_G(T) → T` with `B₀.Nonempty`.
3. Score-maximal `(M₀, M₁)`-good paths, which saturate all neighbors at both endpoints so that
   `SimpleGraph.IsBipartiteWith.exists_isCycle_two_mul_le_or_eq_card_inter_of_isPath` applies; in
   the `B`-spanning second branch, cyclic parity forces the cycle into `A₀ ∪ B₀`, re-matching `B₀`
   along the cycle and bridging to `B \ S_C` forces `#(S_C ∩ B) = #B`.

## Main declarations

* `SimpleGraph.IsBipartiteWith.exists_isCycle_two_mul_min_le_length`: Jackson's asymmetric
  bipartite long-cycle theorem (B. Jackson, *J. Combin. Theory Ser. B* 38 (1985), 118–131).
* `SimpleGraph.exists_isCycle_completeBipartiteGraph_three_two_tight`: tightness on
  `completeBipartiteGraph (Fin 3) (Fin 2)` with `(#A, #B, s, t) = (3, 2, 2, 3)`, where every cycle
  has length `4 = 2 * min 2 (min 4 2)`.
* `SimpleGraph.exists_isCycle_completeBipartiteGraph_four_three_tight`: tightness in the `3 ≤ s`
  regime on `completeBipartiteGraph (Fin 4) (Fin 3)` with `(#A, #B, s, t) = (4, 3, 3, 4)`, where
  the bound `6 = 2 * min 3 (min 6 4)` matches the maximum cycle length.

## References

* Rao Li, *The First Zagreb Index Conditions for Some Hamiltonian Properties of Graphs*,
  arXiv:2409.02593 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### Walk parity, cycle indexing, and rotation helpers -/

section WalkCycleHelpers

private lemma walk_adj_getVert_succ {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {i : ℕ}, i < p.length → G.Adj (p.getVert i) (p.getVert (i + 1))
  | _, _, .nil, _, hi => absurd hi (Nat.not_lt_zero _)
  | _, _, .cons hadj _, 0, _ => by simpa using hadj
  | _, _, .cons _ q, i + 1, hi => walk_adj_getVert_succ q (Nat.lt_of_succ_lt_succ hi)

private lemma isPath_injOn_getVert {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  have hi' : i < p.support.length := by rw [p.length_support]; omega
  have hj' : j < p.support.length := by rw [p.length_support]; omega
  have hgi : p.support.get ⟨i, hi'⟩ = p.getVert i :=
    (congr_fun p.getVert_comp_val_eq_get_support ⟨i, hi'⟩).symm
  have hgj : p.support.get ⟨j, hj'⟩ = p.getVert j :=
    (congr_fun p.getVert_comp_val_eq_get_support ⟨j, hj'⟩).symm
  exact Fin.mk.inj ((List.nodup_iff_injective_get.mp hp.support_nodup)
    (hgi.trans (heq.trans hgj.symm)))

private lemma isPath_image_getVert {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} :
    (range (p.length + 1)).image p.getVert = p.support.toFinset := by
  ext x
  simp only [mem_image, mem_range, List.mem_toFinset]
  refine ⟨fun ⟨i, _, h⟩ ↦ h ▸ p.getVert_mem_support i, fun hx ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact ⟨i, by rw [← p.length_support]; exact hi,
    congr_fun p.getVert_comp_val_eq_get_support ⟨i, hi⟩⟩

private lemma isPath_append_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x z y : V} {q : G.Walk x z} (hq : q.IsPath) (hadj : G.Adj z y)
    (hy : y ∉ q.support.toFinset) :
    ∃ q' : G.Walk x y, q'.IsPath ∧ q'.length = q.length + 1 ∧
      q'.support.toFinset = insert y q.support.toFinset := by
  let q' : G.Walk x y := q.append (.cons hadj .nil)
  have hsup : q'.support = q.support ++ [y] := by simp [q', Walk.support_append]
  have hy' : y ∉ q.support := fun hm ↦ hy (List.mem_toFinset.mpr hm)
  have hnd : q'.support.Nodup := by
    rw [hsup, List.nodup_append]
    exact ⟨hq.support_nodup, List.nodup_singleton y,
      fun a ha b hb hab ↦ by obtain rfl := List.mem_singleton.mp hb; exact hy' (hab ▸ ha)⟩
  refine ⟨q', Walk.IsPath.mk' hnd, by simp [q'], ?_⟩
  ext v
  simp only [hsup, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
    insert_empty_eq, mem_union, mem_insert, mem_singleton]
  tauto

private lemma isPath_append_two_edges {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x z y₁ y₂ : V} {q : G.Walk x z} (hq : q.IsPath) (h₁ : G.Adj z y₁) (h₂ : G.Adj y₁ y₂)
    (hy₁ : y₁ ∉ q.support.toFinset) (hy₂ : y₂ ∉ q.support.toFinset) (hne : y₁ ≠ y₂) :
    ∃ q' : G.Walk x y₂, q'.IsPath ∧ q'.length = q.length + 2 ∧
      q'.support.toFinset = insert y₂ (insert y₁ q.support.toFinset) := by
  obtain ⟨q₁, hq₁, hlen₁, hsup₁⟩ := isPath_append_edge hq h₁ hy₁
  have hy₂' : y₂ ∉ q₁.support.toFinset := by
    rw [hsup₁, mem_insert, not_or]; exact ⟨hne.symm, hy₂⟩
  obtain ⟨q₂, hq₂, hlen₂, hsup₂⟩ := isPath_append_edge hq₁ h₂ hy₂'
  exact ⟨q₂, hq₂, by omega, by rw [hsup₂, hsup₁]⟩

private lemma walk_getVert_bipartite_iff {V : Type*} {G : SimpleGraph V} {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V)) (hcov : ∀ v : V, v ∈ A ∨ v ∈ B) :
    ∀ {u v : V} (p : G.Walk u v) (k : ℕ), k ≤ p.length →
      (p.getVert k ∈ A ↔ (u ∈ A ↔ Even k)) ∧ (p.getVert k ∈ B ↔ (u ∈ B ↔ Even k))
  | _, _, .nil, k, hk => by obtain rfl : k = 0 := (by simpa using hk); simp
  | _, _, .cons _ _, 0, _ => by simp
  | _, _, .cons (v := w) hadj q, k + 1, hk => by
    have hk' : k ≤ q.length := Nat.le_of_succ_le_succ hk
    have hdisj : ∀ x, x ∈ A → x ∈ B → False := fun x hxA hxB ↦
      Set.disjoint_left.mp hbip.disjoint hxA hxB
    obtain ⟨ihA, ihB⟩ := walk_getVert_bipartite_iff hbip hcov q k hk'
    rcases hbip.mem_of_adj hadj with ⟨huA, hwB⟩ | ⟨huB, hwA⟩
    · have hu_nB : ¬(_ ∈ B) := hdisj _ huA
      have hw_nA : w ∉ A := fun h ↦ hdisj w h hwB
      simp only [Walk.getVert_cons_succ, mem_coe] at *; rw [ihA, ihB, Nat.even_add_one]; tauto
    · have hu_nA : ¬(_ ∈ A) := fun h ↦ hdisj _ h huB
      have hw_nB : w ∉ B := hdisj w hwA
      simp only [Walk.getVert_cons_succ, mem_coe] at *; rw [ihA, ihB, Nat.even_add_one]; tauto

private lemma not_both_endpoints_mem_B {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hcov : ∀ v : V, v ∈ A ∨ v ∈ B) {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hcard : #(p.support.toFinset ∩ B) ≤ #(p.support.toFinset ∩ A))
    (huB : u ∈ B) (hvB : v ∈ B) : False := by
  have hpar := walk_getVert_bipartite_iff hbip hcov p
  have hlast := (hpar p.length le_rfl).2
  rw [Walk.getVert_length] at hlast
  rcases (hlast.mp hvB).mp huB with ⟨m, hm⟩
  have htot : #p.support.toFinset = 2 * m + 1 := by
    rw [← isPath_image_getVert (p := p), card_image_of_injOn, card_range]
    · omega
    · exact fun i hi j hj ↦ isPath_injOn_getVert hp
        (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))
  have hdisj : Disjoint (p.support.toFinset ∩ A) (p.support.toFinset ∩ B) :=
    Finset.disjoint_left.mpr fun x hxA hxB ↦
      Set.disjoint_left.mp hbip.disjoint (mem_inter.mp hxA).2 (mem_inter.mp hxB).2
  have hunion : (p.support.toFinset ∩ A) ∪ (p.support.toFinset ∩ B) = p.support.toFinset := by
    ext x; simp only [mem_union, mem_inter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hx ↦ (hcov x).imp (fun hA ↦ ⟨hx, hA⟩) (fun hB ↦ ⟨hx, hB⟩)⟩
  have hsum : #(p.support.toFinset ∩ A) + #(p.support.toFinset ∩ B) = 2 * m + 1 := by
    rw [← card_union_of_disjoint hdisj, hunion, htot]
  have hsub : (range (m + 1)).image (fun j ↦ p.getVert (2 * j)) ⊆ p.support.toFinset ∩ B := by
    intro x hx; obtain ⟨j, hj, rfl⟩ := mem_image.mp hx; have hj' := mem_range.mp hj
    exact mem_inter.mpr ⟨List.mem_toFinset.mpr (p.getVert_mem_support _),
      (hpar (2 * j) (by omega)).2.mpr ⟨fun _ ↦ ⟨j, by omega⟩, fun _ ↦ huB⟩⟩
  have hci : #((range (m + 1)).image (fun j ↦ p.getVert (2 * j))) = m + 1 := by
    rw [card_image_of_injOn, card_range]; intro j₁ hj₁ j₂ hj₂ heq
    rw [mem_coe, mem_range] at hj₁ hj₂
    have := isPath_injOn_getVert hp (i := 2 * j₁) (j := 2 * j₂) (by omega) (by omega) heq; omega
  have := hci ▸ card_le_card hsub; omega

private lemma isCycle_injOn_getVert {V : Type*} {G : SimpleGraph V} {w₀ : V}
    {c : G.Walk w₀ w₀} (hc : c.IsCycle) {i j : ℕ} (hi : i < c.length) (hj : j < c.length)
    (heq : c.getVert i = c.getVert j) : i = j := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  cases c with
  | nil => simp at h3
  | cons hadj q =>
    have hq : q.IsPath := by simpa using (Walk.isCycle_iff_isPath_tail_and_le_length.mp hc).1
    simp only [Walk.length_cons] at hi hj h3
    have h0 : ∀ k, k < q.length → w₀ = q.getVert k → False := fun k hk hwk ↦ by
      have := isPath_injOn_getVert hq le_rfl (Nat.le_of_lt hk) (q.getVert_length.trans hwk)
      omega
    rcases i with _ | i' <;> rcases j with _ | j'
    · rfl
    · exact absurd (by simpa using heq) (h0 j' (by omega))
    · exact absurd (by simpa using heq.symm) (h0 i' (by omega))
    · simp only [Walk.getVert_cons_succ] at heq
      exact congr_arg Nat.succ (isPath_injOn_getVert hq (by omega) (by omega) heq)

private lemma isCycle_image_getVert {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w₀ : V} {c : G.Walk w₀ w₀} (hc : c.IsCycle) :
    (range c.length).image c.getVert = c.support.toFinset := by
  have hpos : 0 < c.length := by have := hc.three_le_length; omega
  ext x; simp only [mem_image, mem_range, List.mem_toFinset]
  refine ⟨fun ⟨i, _, h⟩ ↦ h ▸ c.getVert_mem_support i, fun hx ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hsup : c.support.length = c.length + 1 := c.length_support
  have hgi : c.support[i] = c.getVert i :=
    (congr_fun c.getVert_comp_val_eq_get_support ⟨i, hi⟩).symm
  rw [hgi]
  by_cases hilt : i < c.length
  · exact ⟨i, hilt, rfl⟩
  · exact ⟨0, hpos, by rw [show i = c.length by omega, Walk.getVert_length, Walk.getVert_zero]⟩

private lemma isCycle_adj_mod {V : Type*} {G : SimpleGraph V} {w₀ : V}
    {c : G.Walk w₀ w₀} {i : ℕ} (hi : i < c.length) :
    G.Adj (c.getVert i) (c.getVert ((i + 1) % c.length)) := by
  have hadj := walk_adj_getVert_succ c hi
  by_cases hlt : i + 1 < c.length
  · rwa [Nat.mod_eq_of_lt hlt]
  · have heq : i + 1 = c.length := by omega
    rw [heq, Nat.mod_self, Walk.getVert_zero]
    rwa [heq, Walk.getVert_length] at hadj

private lemma isCycle_card_inter_parts {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hcov : ∀ v : V, v ∈ A ∨ v ∈ B) {w₀ : V} {c : G.Walk w₀ w₀} (hc : c.IsCycle)
    {m : ℕ} (hlen : c.length = 2 * m) :
    #(c.support.toFinset ∩ A) = m ∧ #(c.support.toFinset ∩ B) = m := by
  have hcard_tot : #c.support.toFinset = 2 * m := by
    rw [← isCycle_image_getVert hc, card_image_of_injOn, card_range, hlen]
    exact fun i hi j hj heq ↦ isCycle_injOn_getVert hc (mem_range.mp hi) (mem_range.mp hj) heq
  have hdisj : Disjoint (c.support.toFinset ∩ A) (c.support.toFinset ∩ B) :=
    Finset.disjoint_left.mpr fun x hxA hxB ↦
      Set.disjoint_left.mp hbip.disjoint (mem_inter.mp hxA).2 (mem_inter.mp hxB).2
  have hunion : (c.support.toFinset ∩ A) ∪ (c.support.toFinset ∩ B) = c.support.toFinset := by
    ext x; simp only [mem_union, mem_inter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hx ↦ (hcov x).imp (fun hA ↦ ⟨hx, hA⟩) (fun hB ↦ ⟨hx, hB⟩)⟩
  have hsum : #(c.support.toFinset ∩ A) + #(c.support.toFinset ∩ B) = 2 * m := by
    rw [← card_union_of_disjoint hdisj, hunion, hcard_tot]
  have hpar := walk_getVert_bipartite_iff hbip hcov c
  have hsub_r : ∀ (r : ℕ) (P : Finset V), r < 2 →
      (∀ j < m, c.getVert (2 * j + r) ∈ P) → m ≤ #(c.support.toFinset ∩ P) := by
    intro r P hr hP
    have hsub : (range m).image (fun j ↦ c.getVert (2 * j + r)) ⊆ c.support.toFinset ∩ P := by
      intro x hx; obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      exact mem_inter.mpr ⟨List.mem_toFinset.mpr (c.getVert_mem_support _),
        hP j (mem_range.mp hj)⟩
    have hci : #((range m).image (fun j ↦ c.getVert (2 * j + r))) = m := by
      rw [card_image_of_injOn, card_range]; intro j₁ hj₁ j₂ hj₂ heq
      rw [mem_coe, mem_range] at hj₁ hj₂
      have := isCycle_injOn_getVert hc (i := 2 * j₁ + r) (j := 2 * j₂ + r)
        (by omega) (by omega) heq; omega
    exact hci ▸ card_le_card hsub
  rcases hcov w₀ with hwA | hwB
  · have hw_nB : w₀ ∉ B := fun h ↦ Set.disjoint_left.mp hbip.disjoint hwA h
    have hmA := hsub_r 0 A (by omega) fun j hj ↦
      (hpar (2 * j) (by omega)).1.mpr ⟨fun _ ↦ ⟨j, by omega⟩, fun _ ↦ hwA⟩
    have hmB := hsub_r 1 B (by omega) fun j hj ↦ (hpar (2 * j + 1) (by omega)).2.mpr
      ⟨fun h ↦ absurd h hw_nB, fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨j, rfl⟩)⟩
    omega
  · have hw_nA : w₀ ∉ A := fun h ↦ Set.disjoint_left.mp hbip.disjoint h hwB
    have hmB := hsub_r 0 B (by omega) fun j hj ↦
      (hpar (2 * j) (by omega)).2.mpr ⟨fun _ ↦ ⟨j, by omega⟩, fun _ ↦ hwB⟩
    have hmA := hsub_r 1 A (by omega) fun j hj ↦ (hpar (2 * j + 1) (by omega)).1.mpr
      ⟨fun h ↦ absurd h hw_nA, fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨j, rfl⟩)⟩
    omega

private lemma spanning_path_of_mem_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w₀ z₀ : V} {c : G.Walk w₀ w₀} (hc : c.IsCycle) (hz₀ : z₀ ∈ c.support.toFinset) :
    ∃ (x_C : V) (p_C : G.Walk x_C z₀),
      p_C.IsPath ∧ 1 ≤ p_C.length ∧ p_C.support.toFinset = c.support.toFinset := by
  have hz₀' : z₀ ∈ c.support := List.mem_toFinset.mp hz₀
  have h3 : 3 ≤ c.length := hc.three_le_length
  let c' := c.rotate z₀ hz₀'
  have hc'_len : c'.length = c.length := Walk.length_rotate c z₀ hz₀'
  have hrot_sup : c'.support.tail ~r c.support.tail := Walk.support_rotate c z₀ hz₀'
  cases hc' : c' with
  | nil => have : c'.length = 0 := (by simp [hc']); omega
  | cons hadj p_C =>
    have hp_sup : p_C.support = c'.support.tail := by simp [hc']
    have hp_nd : p_C.support.Nodup := hp_sup ▸ hrot_sup.nodup_iff.mpr hc.support_nodup
    have hp_len : 1 ≤ p_C.length := by
      have : c'.length = p_C.length + 1 := (by simp [hc']); omega
    refine ⟨_, p_C, Walk.IsPath.mk' hp_nd, hp_len, ?_⟩
    ext v
    rw [List.mem_toFinset, List.mem_toFinset, hp_sup, hrot_sup.mem_iff]
    cases hcs : c with
    | nil => have : c.length = 0 := (by simp [hcs]); omega
    | cons hadj0 q0 =>
      simp only [Walk.support_cons, List.tail_cons, List.mem_cons]
      exact ⟨Or.inr, fun h ↦ h.elim (fun hv ↦ hv ▸ q0.end_mem_support) id⟩

end WalkCycleHelpers

/-! ### Basic 2-connectivity and Dulmage–Mendelsohn Hall decomposition -/

section Decomposition

private lemma two_le_degree_of_isVertexConnected_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.IsVertexConnected 2) (v : V) :
    2 ≤ G.degree v := by
  classical
  have h3 : 3 ≤ Fintype.card V := by
    have h := hconn.add_one_le_natCard
    rwa [Nat.card_eq_fintype_card] at h
  obtain ⟨_, hconn_iff⟩ := isVertexConnected_iff.mp hconn
  have hGconn : G.Connected := hconn.connected (by decide)
  obtain ⟨w₀, hw₀⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
  obtain ⟨v₁, hv₁_adj⟩ : ∃ v₁, G.Adj v v₁ := by
    obtain ⟨W⟩ := hGconn.preconnected v w₀
    cases W with
    | nil => exact absurd rfl hw₀.symm
    | cons hadj _ => exact ⟨_, hadj⟩
  by_contra hlt2
  have hv₁_mem : v₁ ∈ G.neighborFinset v := (G.mem_neighborFinset v v₁).mpr hv₁_adj
  have hdeg_pos : 0 < G.degree v := card_pos.mpr ⟨v₁, hv₁_mem⟩
  have hdeg1 : #(G.neighborFinset v) = 1 := by change G.degree v = 1; omega
  obtain ⟨z₀, hz₀_eq⟩ := card_eq_one.mp hdeg1
  have hv₁_eq_z₀ : v₁ = z₀ := mem_singleton.mp (hz₀_eq ▸ hv₁_mem)
  subst hv₁_eq_z₀
  have hcard_pair : #({v, v₁} : Finset V) < Fintype.card V := by
    have : #({v, v₁} : Finset V) ≤ 2 := card_insert_le v {v₁}; omega
  obtain ⟨v₂, _, hv₂_not⟩ := exists_mem_notMem_of_card_lt_card
    (by simpa using hcard_pair : #({v, v₁} : Finset V) < #univ)
  simp only [mem_insert, mem_singleton, not_or] at hv₂_not
  have hs1 : ({v₁} : Set V).encard < 2 := by simp
  obtain ⟨W_ind⟩ := hconn_iff hs1 ⟨v, show v ∉ ({v₁} : Set V) by simp [hv₁_adj.ne]⟩
    ⟨v₂, show v₂ ∉ ({v₁} : Set V) by simp [hv₂_not.2]⟩
  cases W_ind with
  | nil => exact hv₂_not.1 rfl
  | cons hadj_ind _ =>
    rename_i u_next _
    have hu_mem : u_next.val ∈ G.neighborFinset v :=
        (G.mem_neighborFinset v u_next.val).mpr hadj_ind
    rw [hz₀_eq, mem_singleton] at hu_mem
    exact u_next.property (by simp [hu_mem])

private lemma exists_dm_decomposition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} {s : ℕ}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hcard : #B ≤ #A) (hB2 : 2 ≤ #B) (hs3 : 3 ≤ s)
    (hdegA : ∀ x ∈ A, s ≤ G.degree x) :
    ∃ (A₀ A₁ B₀ T : Finset V) (M₀ M₁ : V → V),
      A₀ ∪ A₁ = A ∧ Disjoint A₀ A₁ ∧
      B₀ ∪ T = B ∧ Disjoint B₀ T ∧
      B₀.Nonempty ∧
      (∀ y ∈ T, ∀ x, G.Adj y x → x ∈ A₁) ∧
      (∀ x ∈ A₀, ∀ y, G.Adj x y → y ∈ B₀) ∧
      Set.InjOn M₀ B₀ ∧ (∀ b ∈ B₀, M₀ b ∈ A₀ ∧ G.Adj b (M₀ b)) ∧
      Set.InjOn M₁ A₁ ∧ (∀ a ∈ A₁, M₁ a ∈ T ∧ G.Adj a (M₁ a)) := by
  let N : Finset V → Finset V := fun S ↦ S.biUnion fun y ↦ G.neighborFinset y
  have hNB : ∀ S ⊆ B, N S ⊆ A := by
    intro S hSB x hx
    obtain ⟨y, hyS, hxy⟩ := mem_biUnion.mp hx
    rcases hbip.mem_of_adj ((G.mem_neighborFinset y x).mp hxy) with ⟨hyA, _⟩ | ⟨_, hxA⟩
    · exact absurd (hSB hyS) (Set.disjoint_left.mp hbip.disjoint hyA)
    · exact hxA
  obtain ⟨S_max, hS_max_mem, hS_max⟩ :=
    B.powerset.exists_max_image (fun S ↦ #S - #(N S)) ⟨∅, by simp⟩
  let d := #S_max - #(N S_max)
  have hd_max : ∀ S ⊆ B, #S - #(N S) ≤ d := fun S hS ↦ hS_max S (mem_powerset.mpr hS)
  let P_max := B.powerset.filter (fun S ↦ #S - #(N S) = d)
  obtain ⟨T, hT_mem, hT_min⟩ :=
    P_max.exists_min_image Finset.card ⟨S_max, mem_filter.mpr ⟨hS_max_mem, rfl⟩⟩
  obtain ⟨hTB_pow, hTd⟩ := mem_filter.mp hT_mem
  have hTB : T ⊆ B := mem_powerset.mp hTB_pow
  let B₀ := B \ T
  let A₁ := N T
  let A₀ := A \ A₁
  have hTd_A₁ : #T - #A₁ = d := hTd
  have hA_union : A₀ ∪ A₁ = A := sdiff_union_of_subset (hNB T hTB)
  have hA_disj : Disjoint A₀ A₁ := disjoint_sdiff_self_left
  have hB_union : B₀ ∪ T = B := sdiff_union_of_subset hTB
  have hB_disj : Disjoint B₀ T := disjoint_sdiff_self_left
  have hT_edges : ∀ y ∈ T, ∀ x, G.Adj y x → x ∈ A₁ := fun y hyT x hyx ↦
    mem_biUnion.mpr ⟨y, hyT, (G.mem_neighborFinset y x).mpr hyx⟩
  have hA₀_edges : ∀ x ∈ A₀, ∀ y, G.Adj x y → y ∈ B₀ := by
    intro x hxA₀ y hxy
    obtain ⟨hxA, hx_nA₁⟩ := mem_sdiff.mp hxA₀
    have hyB : y ∈ B := by
      rcases hbip.mem_of_adj hxy with ⟨_, hyB⟩ | ⟨hxB, _⟩
      · exact hyB
      · exact absurd hxB (Set.disjoint_left.mp hbip.disjoint hxA)
    exact mem_sdiff.mpr ⟨hyB, fun hyT ↦ hx_nA₁ (hT_edges y hyT x hxy.symm)⟩
  have hcard_T : #A₁ + d = #T := by
    by_cases hd0 : d = 0
    · have h0_mem : ∅ ∈ P_max := mem_filter.mpr ⟨by simp, by simp [N, hd0]⟩
      have hT0 : #T ≤ 0 := by simpa using hT_min ∅ h0_mem
      have hTeq : T = ∅ := card_eq_zero.mp (by omega)
      simp [A₁, N, hTeq, hd0]
    · omega
  have hall_M₀ : ∀ s : Finset B₀,
      #s ≤ #(s.biUnion fun b ↦ G.neighborFinset b.val ∩ A₀) := by
    intro s
    let X := s.image Subtype.val
    have hX_card : #X = #s := card_image_of_injective s Subtype.val_injective
    have hXB₀ : X ⊆ B₀ := fun x hx ↦ by obtain ⟨b, _, rfl⟩ := mem_image.mp hx; exact b.property
    have hXT_disj : Disjoint X T := Finset.disjoint_left.mpr fun x hxX hxT ↦
      (mem_sdiff.mp (hXB₀ hxX)).2 hxT
    have hXTB : X ∪ T ⊆ B := union_subset (hXB₀.trans sdiff_subset) hTB
    have hbiU_eq : (s.biUnion fun b ↦ G.neighborFinset b.val ∩ A₀) = N X ∩ A₀ := by
      ext x; simp only [mem_biUnion, mem_inter, X, mem_image, N]
      exact ⟨fun ⟨b, hbs, hxn, hxA₀⟩ ↦ ⟨⟨b.val, ⟨b, hbs, rfl⟩, hxn⟩, hxA₀⟩,
        fun ⟨⟨_, ⟨b, hbs, rfl⟩, hxn⟩, hxA₀⟩ ↦ ⟨b, hbs, hxn, hxA₀⟩⟩
    have hN_union : N (X ∪ T) = (N X ∩ A₀) ∪ A₁ := by
      have hNX_A : N X ⊆ A := hNB X (hXB₀.trans sdiff_subset)
      ext x; dsimp only [N, A₀, A₁]; simp only [mem_biUnion, mem_union, mem_inter, mem_sdiff]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hyX | hyT, hxy⟩
        · exact if hxT' : ∃ z ∈ T, x ∈ G.neighborFinset z then Or.inr hxT'
            else Or.inl ⟨⟨y, hyX, hxy⟩, hNX_A (mem_biUnion.mpr ⟨y, hyX, hxy⟩), hxT'⟩
        · exact Or.inr ⟨y, hyT, hxy⟩
      · rintro (⟨⟨y, hyX, hxy⟩, _, _⟩ | ⟨y, hyT, hxy⟩)
        · exact ⟨y, Or.inl hyX, hxy⟩
        · exact ⟨y, Or.inr hyT, hxy⟩
    have hN_disj : Disjoint (N X ∩ A₀) A₁ :=
      Finset.disjoint_left.mpr fun x hx0 hx1 ↦ (mem_sdiff.mp (mem_inter.mp hx0).2).2 hx1
    have hd_ineq := hd_max (X ∪ T) hXTB
    rw [card_union_of_disjoint hXT_disj, hN_union, card_union_of_disjoint hN_disj] at hd_ineq
    rw [hbiU_eq, ← hX_card]
    omega
  obtain ⟨f₀, hf₀_inj, hf₀_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun b : B₀ ↦ G.neighborFinset b.val ∩ A₀)).mp hall_M₀
  let M₀ : V → V := fun v ↦ if hv : v ∈ B₀ then f₀ ⟨v, hv⟩ else v
  have hM₀_inj : Set.InjOn M₀ B₀ := by
    intro b₁ hb₁ b₂ hb₂ heq
    simp only [mem_coe] at hb₁ hb₂; simp only [M₀, hb₁, hb₂, ↓reduceDIte] at heq
    exact congr_arg Subtype.val (hf₀_inj heq)
  have hM₀_spec : ∀ b ∈ B₀, M₀ b ∈ A₀ ∧ G.Adj b (M₀ b) := by
    intro b hb
    simp only [M₀, hb, ↓reduceDIte]
    obtain ⟨hn, hA₀_m⟩ := mem_inter.mp (hf₀_mem ⟨b, hb⟩)
    exact ⟨hA₀_m, (G.mem_neighborFinset b _).mp hn⟩
  have hall_M₁ : ∀ s_A : Finset A₁,
      #s_A ≤ #(s_A.biUnion fun a ↦ G.neighborFinset a.val ∩ T) := by
    intro s_A
    by_cases hs_ne : s_A.Nonempty
    · let Y := s_A.image Subtype.val
      have hY_card : #Y = #s_A := card_image_of_injective s_A Subtype.val_injective
      have hYA₁ : Y ⊆ A₁ := fun x hx ↦ by obtain ⟨a, _, rfl⟩ := mem_image.mp hx; exact a.property
      obtain ⟨a₀, ha₀_s⟩ := hs_ne
      obtain ⟨t₀, ht₀_T, ht₀_adj⟩ := mem_biUnion.mp a₀.property
      let T' := T.filter fun y ↦ Disjoint (G.neighborFinset y) Y
      have hT'_sub : T' ⊆ T := filter_subset _ T
      have ht₀_not : t₀ ∉ T' := fun ht' ↦
        Finset.disjoint_left.mp (mem_filter.mp ht').2 ht₀_adj (mem_image_of_mem _ ha₀_s)
      have hT'_lt : #T' < #T := card_lt_card ⟨hT'_sub, fun hsub ↦ ht₀_not (hsub ht₀_T)⟩
      have hd1 : 1 ≤ d := by
        by_contra hd0
        have h0_mem : ∅ ∈ P_max := mem_filter.mpr ⟨by simp, by simp [N, show d = 0 by omega]⟩
        have hT0 : #T ≤ 0 := by simpa using hT_min ∅ h0_mem
        have : 0 < #T := card_pos.mpr ⟨t₀, ht₀_T⟩
        omega
      have hT'_def_lt : #T' - #(N T') < d := by
        have hle := hd_max T' (hT'_sub.trans hTB)
        by_contra hge
        have := hT_min T' (mem_filter.mpr ⟨mem_powerset.mpr (hT'_sub.trans hTB), by omega⟩)
        omega
      have hNT'_sub : N T' ⊆ A₁ \ Y := by
        intro x hx
        obtain ⟨y, hyT', hxy⟩ := mem_biUnion.mp hx
        obtain ⟨hyT, hdisj_y⟩ := mem_filter.mp hyT'
        exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨y, hyT, hxy⟩, Finset.disjoint_left.mp hdisj_y hxy⟩
      have hNT'_Y : #(N T') + #Y ≤ #A₁ := by
        have := card_le_card hNT'_sub
        have := card_sdiff_add_card_eq_card hYA₁
        omega
      have hT_split : #(T \ T') + #T' = #T := card_sdiff_add_card_eq_card hT'_sub
      have hT_sdiff_sub : T \ T' ⊆ s_A.biUnion fun a ↦ G.neighborFinset a.val ∩ T := by
        intro y hy
        obtain ⟨hyT, hy_nT'⟩ := mem_sdiff.mp hy
        rw [mem_filter, not_and] at hy_nT'
        obtain ⟨x, hx_nbr, hxY⟩ := Finset.not_disjoint_iff.mp (hy_nT' hyT)
        obtain ⟨a, ha_s, rfl⟩ := mem_image.mp hxY
        exact mem_biUnion.mpr ⟨a, ha_s, mem_inter.mpr
          ⟨(G.mem_neighborFinset a.val y).mpr ((G.mem_neighborFinset y a.val).mp hx_nbr).symm, hyT⟩⟩
      have := card_le_card hT_sdiff_sub
      omega
    · simp [not_nonempty_iff_eq_empty.mp hs_ne]
  obtain ⟨f₁, hf₁_inj, hf₁_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun a : A₁ ↦ G.neighborFinset a.val ∩ T)).mp hall_M₁
  let M₁ : V → V := fun v ↦ if hv : v ∈ A₁ then f₁ ⟨v, hv⟩ else v
  have hM₁_inj : Set.InjOn M₁ A₁ := by
    intro a₁ ha₁ a₂ ha₂ heq
    simp only [mem_coe] at ha₁ ha₂; simp only [M₁, ha₁, ha₂, ↓reduceDIte] at heq
    exact congr_arg Subtype.val (hf₁_inj heq)
  have hM₁_spec : ∀ a ∈ A₁, M₁ a ∈ T ∧ G.Adj a (M₁ a) := by
    intro a ha
    simp only [M₁, ha, ↓reduceDIte]
    obtain ⟨hn, hT_m⟩ := mem_inter.mp (hf₁_mem ⟨a, ha⟩)
    exact ⟨hT_m, (G.mem_neighborFinset a _).mp hn⟩
  have hB₀_ne : B₀.Nonempty := by
    by_contra hB₀_emp
    rw [not_nonempty_iff_eq_empty] at hB₀_emp
    have hTB_eq : T = B := by rw [← hB_union, hB₀_emp, empty_union]
    have hT2 : 2 ≤ #T := hTB_eq ▸ hB2
    have hd1 : 1 ≤ d := by
      by_contra hd0
      have h0_mem : ∅ ∈ P_max := mem_filter.mpr ⟨by simp, by simp [N, show d = 0 by omega]⟩
      have hT0 : #T ≤ 0 := by simpa using hT_min ∅ h0_mem
      omega
    have hA_card : #A₀ + #A₁ = #A := by rw [← card_union_of_disjoint hA_disj, hA_union]
    have hT_eq_B : #T = #B := congr_arg card hTB_eq
    obtain ⟨a₀, ha₀⟩ := card_pos.mp (by omega : 0 < #A₀)
    have ha₀_deg : s ≤ #(G.neighborFinset a₀) := hdegA a₀ (sdiff_subset ha₀)
    obtain ⟨b₀, hb₀_nbr⟩ := card_pos.mp (by omega : 0 < #(G.neighborFinset a₀))
    have hb₀_B₀ : b₀ ∈ B₀ := hA₀_edges a₀ ha₀ b₀ ((G.mem_neighborFinset a₀ b₀).mp hb₀_nbr)
    exact notMem_empty b₀ (hB₀_emp ▸ hb₀_B₀)
  exact ⟨A₀, A₁, B₀, T, M₀, M₁, hA_union, hA_disj, hB_union, hB_disj, hB₀_ne,
    hT_edges, hA₀_edges, hM₀_inj, hM₀_spec, hM₁_inj, hM₁_spec⟩

end Decomposition

/-! ### Good vertex sets, index-shift endpoint exclusion, and path-extension moves -/

section GoodPaths

private def IsB0Matching {V : Type*} (G : SimpleGraph V) (A₀ B₀ : Finset V) (M₀ : V → V) : Prop :=
  Set.InjOn M₀ B₀ ∧ ∀ b ∈ B₀, M₀ b ∈ A₀ ∧ G.Adj b (M₀ b)

private def IsGoodSet {V : Type*} [DecidableEq V] (A₀ A₁ B₀ T : Finset V)
    (M₁ M₀ : V → V) (S : Finset V) : Prop :=
  (S ∩ A₀).Nonempty ∧
    (∀ b ∈ B₀, b ∈ S ↔ M₀ b ∈ S) ∧
    (∀ a ∈ A₁, a ∈ S ↔ M₁ a ∈ S) ∧
    (∀ y ∈ T, y ∈ S → ∃ a ∈ A₁, M₁ a = y)

private lemma isGoodSet_card_parts {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B A₀ A₁ B₀ T : Finset V} {M₁ M₀ : V → V} {S : Finset V}
    (hA_u : A₀ ∪ A₁ = A) (hA_d : Disjoint A₀ A₁)
    (hB_u : B₀ ∪ T = B) (hB_d : Disjoint B₀ T)
    (hM₁_inj : Set.InjOn M₁ A₁) (hM₁_spec : ∀ a ∈ A₁, M₁ a ∈ T ∧ G.Adj a (M₁ a))
    (hM₀ : IsB0Matching G A₀ B₀ M₀) (hgood : IsGoodSet A₀ A₁ B₀ T M₁ M₀ S) :
    #(S ∩ A₁) = #(S ∩ T) ∧ #(S ∩ B₀) ≤ #(S ∩ A₀) ∧ #(S ∩ B) ≤ #(S ∩ A) := by
  have hB₀_le : #(S ∩ B₀) ≤ #(S ∩ A₀) := by
    have hsub : (S ∩ B₀).image M₀ ⊆ S ∩ A₀ := fun x hx ↦ by
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      obtain ⟨hbS, hbB₀⟩ := mem_inter.mp hb
      exact mem_inter.mpr ⟨(hgood.2.1 b hbB₀).mp hbS, (hM₀.2 b hbB₀).1⟩
    rw [← card_image_of_injOn (hM₀.1.mono fun _ hx ↦ (mem_inter.mp hx).2)]
    exact card_le_card hsub
  have hA₁_eq_T : #(S ∩ A₁) = #(S ∩ T) := by
    have himg : (S ∩ A₁).image M₁ = S ∩ T := by
      ext y; simp only [mem_image, mem_inter]
      refine ⟨fun ⟨a, ⟨haS, haA₁⟩, h⟩ ↦ h ▸ ⟨(hgood.2.2.1 a haA₁).mp haS, (hM₁_spec a haA₁).1⟩,
        fun ⟨hyS, hyT⟩ ↦ ?_⟩
      obtain ⟨a, haA₁, rfl⟩ := hgood.2.2.2 y hyT hyS
      exact ⟨a, ⟨(hgood.2.2.1 a haA₁).mpr hyS, haA₁⟩, rfl⟩
    rw [← himg, card_image_of_injOn (hM₁_inj.mono fun _ hx ↦ (mem_inter.mp hx).2)]
  have hSB : #(S ∩ B) = #(S ∩ B₀) + #(S ∩ T) := by
    rw [← hB_u, inter_union_distrib_left, card_union_of_disjoint]
    exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      Finset.disjoint_left.mp hB_d (mem_inter.mp hx1).2 (mem_inter.mp hx2).2
  have hSA : #(S ∩ A) = #(S ∩ A₀) + #(S ∩ A₁) := by
    rw [← hA_u, inter_union_distrib_left, card_union_of_disjoint]
    exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      Finset.disjoint_left.mp hA_d (mem_inter.mp hx1).2 (mem_inter.mp hx2).2
  exact ⟨hA₁_eq_T, hB₀_le, by omega⟩

private lemma endpoint_not_mem_A₁ {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B A₀ A₁ B₀ T : Finset V} {M₁ M₀ : V → V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hA_u : A₀ ∪ A₁ = A) (hA_d : Disjoint A₀ A₁)
    (hB_u : B₀ ∪ T = B) (hB_d : Disjoint B₀ T)
    (hT_edges : ∀ y ∈ T, ∀ x, G.Adj y x → x ∈ A₁)
    (hM₁_inj : Set.InjOn M₁ A₁) (hM₁_spec : ∀ a ∈ A₁, M₁ a ∈ T ∧ G.Adj a (M₁ a))
    (hM₀ : IsB0Matching G A₀ B₀ M₀)
    {x y : V} {q : G.Walk x y} (hq : q.IsPath)
    (hgood : IsGoodSet A₀ A₁ B₀ T M₁ M₀ q.support.toFinset) :
    x ∉ A₁ := by
  intro hxA₁
  let ℓ := q.length
  let w : ℕ → V := q.getVert
  let I_T := (range (ℓ + 1)).filter fun i ↦ w i ∈ T
  let I_A1 := (range (ℓ + 1)).filter fun i ↦ w i ∈ A₁
  have hcard_idx : ∀ P : Finset V,
      #((range (ℓ + 1)).filter fun i ↦ w i ∈ P) = #(q.support.toFinset ∩ P) := by
    intro P
    refine Finset.card_bij (fun i _ ↦ w i)
      (fun i hi ↦ mem_inter.mpr ⟨List.mem_toFinset.mpr (q.getVert_mem_support i),
        (mem_filter.mp hi).2⟩)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun v hv ↦ ?_)
    · have h1 := mem_range.mp (mem_filter.mp hi₁).1
      have h2 := mem_range.mp (mem_filter.mp hi₂).1
      exact isPath_injOn_getVert hq (by omega) (by omega) heq
    · obtain ⟨hvS, hvP⟩ := mem_inter.mp hv
      rw [← isPath_image_getVert, mem_image] at hvS
      obtain ⟨i, hi, rfl⟩ := hvS
      exact ⟨i, mem_filter.mpr ⟨hi, hvP⟩, rfl⟩
  have hIT_eq_IA1 : #I_T = #I_A1 := by
    rw [hcard_idx T, hcard_idx A₁]
    exact (isGoodSet_card_parts hA_u hA_d hB_u hB_d hM₁_inj hM₁_spec hM₀ hgood).1.symm
  have hA₁T_disj : ∀ z, z ∈ A₁ → z ∈ T → False := fun z hzA₁ hzT ↦
    Set.disjoint_left.mp hbip.disjoint
      (hA_u ▸ mem_union_right A₀ hzA₁) (hB_u ▸ mem_union_right B₀ hzT)
  have h0_mem : 0 ∈ I_A1 := mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa [w] using hxA₁⟩
  have hIT_pos : ∀ i ∈ I_T, 1 ≤ i := fun i hi ↦ by
    by_contra hi0
    exact hA₁T_disj x hxA₁ (by simpa [w, show i = 0 by omega] using (mem_filter.mp hi).2)
  have hshift_sub : I_T.image (· - 1) ⊆ I_A1 := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have hi1 : 1 ≤ i := hIT_pos i hi
    obtain ⟨hi_r, hiT⟩ := mem_filter.mp hi
    have hi_le : i ≤ ℓ := by have := mem_range.mp hi_r; omega
    have hadj : G.Adj (w (i - 1)) (w i) := by
      have h := walk_adj_getVert_succ q (i := i - 1) (by omega)
      rwa [show i - 1 + 1 = i by omega] at h
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hT_edges (w i) hiT (w (i - 1)) hadj.symm⟩
  have hshift_card : #(I_T.image (· - 1)) = #I_T := by
    apply card_image_of_injOn
    intro i₁ hi₁ i₂ hi₂ heq
    rw [mem_coe] at hi₁ hi₂
    have := hIT_pos i₁ hi₁; have := hIT_pos i₂ hi₂; dsimp only at heq; omega
  have hshift_eq : I_T.image (· - 1) = I_A1 :=
    eq_of_subset_of_card_le hshift_sub (by rw [hshift_card, hIT_eq_IA1])
  have hall : ∀ n ≤ ℓ, n ∈ I_A1 ∨ n ∈ I_T := by
    intro n
    induction n with
    | zero => exact fun _ ↦ Or.inl h0_mem
    | succ n ih =>
      intro hn
      rcases ih (by omega) with hnA | hnT
      · rw [← hshift_eq, mem_image] at hnA
        obtain ⟨i, hiT, hi_eq⟩ := hnA
        have := hIT_pos i hiT
        exact Or.inr ((show n + 1 = i by omega) ▸ hiT)
      · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),
          hT_edges (w n) (mem_filter.mp hnT).2 (w (n + 1)) (walk_adj_getVert_succ q (by omega))⟩)
  obtain ⟨z, hz⟩ := hgood.1
  obtain ⟨hzS, hzA₀⟩ := mem_inter.mp hz
  rw [← isPath_image_getVert, mem_image] at hzS
  obtain ⟨k, hk_r, rfl⟩ := hzS
  rcases hall k (by have := mem_range.mp hk_r; omega) with hkA₁ | hkT
  · exact Finset.disjoint_left.mp hA_d hzA₀ (mem_filter.mp hkA₁).2
  · exact Set.disjoint_left.mp hbip.disjoint
      (hA_u ▸ mem_union_left A₁ hzA₀) (hB_u ▸ mem_union_right B₀ (mem_filter.mp hkT).2)

private lemma inter_insert_of_notMem {α : Type*} [DecidableEq α] {S B : Finset α}
    {x : α} (hx : x ∉ B) : insert x S ∩ B = S ∩ B := by
  ext z; simp only [mem_inter, mem_insert]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left fun heq ↦ hx (heq ▸ h2), h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩

private lemma card_inter_insert_of_mem_notMem {α : Type*} [DecidableEq α] {S B : Finset α}
    {y : α} (hyB : y ∈ B) (hyS : y ∉ S) : #(insert y S ∩ B) = #(S ∩ B) + 1 := by
  have heq : insert y S ∩ B = insert y (S ∩ B) := by
    ext z; simp only [mem_inter, mem_insert]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl fun hS ↦ Or.inr ⟨hS, h2⟩,
      fun h ↦ h.elim (fun hy ↦ ⟨Or.inl hy, hy ▸ hyB⟩) fun ⟨hS, hB⟩ ↦ ⟨Or.inr hS, hB⟩⟩
  rw [heq, card_insert_of_notMem fun h ↦ hyS (mem_inter.mp h).1]

private lemma isGoodSet_insert_B0_pair {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B A₀ A₁ B₀ T S : Finset V} {M₁ M₀ : V → V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hA_u : A₀ ∪ A₁ = A) (hA_d : Disjoint A₀ A₁)
    (hB_u : B₀ ∪ T = B) (hB_d : Disjoint B₀ T)
    (hM₁_spec : ∀ a ∈ A₁, M₁ a ∈ T ∧ G.Adj a (M₁ a))
    (hM₀ : IsB0Matching G A₀ B₀ M₀)
    (hB0_cl : ∀ b' ∈ B₀, b' ∈ S ↔ M₀ b' ∈ S)
    (hA1_cl : ∀ a' ∈ A₁, a' ∈ S ↔ M₁ a' ∈ S)
    (hT_cl : ∀ y ∈ T, y ∈ S → ∃ a' ∈ A₁, M₁ a' = y)
    {b : V} (hb : b ∈ B₀) :
    IsGoodSet A₀ A₁ B₀ T M₁ M₀ (insert (M₀ b) (insert b S)) := by
  have ha₀ : M₀ b ∈ A₀ := (hM₀.2 b hb).1
  have hAB : ∀ x, x ∈ A → x ∈ B → False := fun x hxA hxB ↦
    Set.disjoint_left.mp hbip.disjoint hxA hxB
  have hb_nA : b ∉ A := fun h ↦ hAB b h (hB_u ▸ mem_union_left T hb)
  have ha_nB : M₀ b ∉ B := fun h ↦ hAB (M₀ b) (hA_u ▸ mem_union_left A₁ ha₀) h
  refine ⟨⟨M₀ b, mem_inter.mpr ⟨mem_insert_self _ _, ha₀⟩⟩, ?_, ?_, ?_⟩
  · intro b' hb'; simp only [mem_insert]
    have hb'_ne_a : b' ≠ M₀ b := fun heq ↦ ha_nB (heq ▸ (hB_u ▸ mem_union_left T hb'))
    have ha'_ne_b : M₀ b' ≠ b := fun heq ↦
      hb_nA (heq ▸ (hA_u ▸ mem_union_left A₁ (hM₀.2 b' hb').1))
    have hinj : M₀ b' = M₀ b ↔ b' = b := ⟨fun h ↦ hM₀.1 hb' hb h, congr_arg M₀⟩
    have := hB0_cl b' hb'; tauto
  · intro a' ha'
    have hm_T : M₁ a' ∈ T := (hM₁_spec a' ha').1
    have h1 : a' ≠ M₀ b := fun heq ↦ Finset.disjoint_left.mp hA_d ha₀ (heq ▸ ha')
    have h2 : a' ≠ b := fun heq ↦ hb_nA (heq ▸ (hA_u ▸ mem_union_right A₀ ha'))
    have h3 : M₁ a' ≠ M₀ b := fun heq ↦ ha_nB (heq ▸ (hB_u ▸ mem_union_right B₀ hm_T))
    have h4 : M₁ a' ≠ b := fun heq ↦ Finset.disjoint_left.mp hB_d hb (heq ▸ hm_T)
    simp only [mem_insert, h1, h2, h3, h4, false_or]; exact hA1_cl a' ha'
  · intro y hyT hy_mem
    have h1 : y ≠ M₀ b := fun heq ↦ ha_nB (heq ▸ (hB_u ▸ mem_union_right B₀ hyT))
    have h2 : y ≠ b := fun heq ↦ Finset.disjoint_left.mp hB_d hb (heq ▸ hyT)
    simp only [mem_insert, h1, h2, false_or] at hy_mem; exact hT_cl y hyT hy_mem

private lemma isGoodSet_insert_A1_pair {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B A₀ A₁ B₀ T S : Finset V} {M₁ M₀ : V → V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hA_u : A₀ ∪ A₁ = A) (hA_d : Disjoint A₀ A₁)
    (hB_u : B₀ ∪ T = B) (hB_d : Disjoint B₀ T)
    (hM₁_inj : Set.InjOn M₁ A₁) (hM₁_spec : ∀ a ∈ A₁, M₁ a ∈ T ∧ G.Adj a (M₁ a))
    (hM₀ : IsB0Matching G A₀ B₀ M₀) (hgood : IsGoodSet A₀ A₁ B₀ T M₁ M₀ S)
    {a : V} (ha : a ∈ A₁) :
    IsGoodSet A₀ A₁ B₀ T M₁ M₀ (insert (M₁ a) (insert a S)) := by
  have hm_T : M₁ a ∈ T := (hM₁_spec a ha).1
  have hAB : ∀ x, x ∈ A → x ∈ B → False := fun x hxA hxB ↦
    Set.disjoint_left.mp hbip.disjoint hxA hxB
  have ha_nB : a ∉ B := fun h ↦ hAB a (hA_u ▸ mem_union_right A₀ ha) h
  have hm_nA : M₁ a ∉ A := fun h ↦ hAB (M₁ a) h (hB_u ▸ mem_union_right B₀ hm_T)
  obtain ⟨z₀, hz₀⟩ := hgood.1
  refine ⟨⟨z₀, mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_inter.mp hz₀).1),
    (mem_inter.mp hz₀).2⟩⟩, ?_, ?_, ?_⟩
  · intro b' hb'
    have h1 : b' ≠ M₁ a := fun heq ↦ Finset.disjoint_left.mp hB_d hb' (heq ▸ hm_T)
    have h2 : b' ≠ a := fun heq ↦ ha_nB (heq ▸ (hB_u ▸ mem_union_left T hb'))
    have h3 : M₀ b' ≠ M₁ a := fun heq ↦
      hm_nA (heq ▸ (hA_u ▸ mem_union_left A₁ (hM₀.2 b' hb').1))
    have h4 : M₀ b' ≠ a := fun heq ↦ Finset.disjoint_left.mp hA_d (hM₀.2 b' hb').1 (heq ▸ ha)
    simp only [mem_insert, h1, h2, h3, h4, false_or]; exact hgood.2.1 b' hb'
  · intro a' ha'; simp only [mem_insert]
    have h1 : a' ≠ M₁ a := fun heq ↦ hm_nA (heq ▸ (hA_u ▸ mem_union_right A₀ ha'))
    have h2 : M₁ a' ≠ a := fun heq ↦
      ha_nB (heq ▸ (hB_u ▸ mem_union_right B₀ (hM₁_spec a' ha').1))
    have hinj : M₁ a' = M₁ a ↔ a' = a := ⟨fun h ↦ hM₁_inj ha' ha h, congr_arg M₁⟩
    have := hgood.2.2.1 a' ha'; tauto
  · intro y hyT hy_mem
    have hy_ne_a : y ≠ a := fun heq ↦ ha_nB (heq ▸ (hB_u ▸ mem_union_right B₀ hyT))
    simp only [mem_insert, hy_ne_a, false_or] at hy_mem
    exact hy_mem.elim (fun hy ↦ ⟨a, ha, hy.symm⟩) (hgood.2.2.2 y hyT)

private lemma isGoodSet_insert_A0_unmatched {V : Type*} [DecidableEq V]
    {A B A₀ A₁ B₀ T S : Finset V} {G : SimpleGraph V} {M₁ M₀ : V → V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hA_u : A₀ ∪ A₁ = A) (hA_d : Disjoint A₀ A₁) (hB_u : B₀ ∪ T = B)
    (hM₁_spec : ∀ a ∈ A₁, M₁ a ∈ T ∧ G.Adj a (M₁ a))
    (hgood : IsGoodSet A₀ A₁ B₀ T M₁ M₀ S)
    {a : V} (ha : a ∈ A₀) (hunm : ∀ b ∈ B₀, M₀ b ≠ a) :
    IsGoodSet A₀ A₁ B₀ T M₁ M₀ (insert a S) := by
  have ha_nB : a ∉ B := fun h ↦
    Set.disjoint_left.mp hbip.disjoint (hA_u ▸ mem_union_left A₁ ha) h
  refine ⟨⟨a, mem_inter.mpr ⟨mem_insert_self _ _, ha⟩⟩, ?_, ?_, ?_⟩
  · intro b' hb'
    have h1 : b' ≠ a := fun heq ↦ ha_nB (heq ▸ (hB_u ▸ mem_union_left T hb'))
    simp only [mem_insert, h1, hunm b' hb', false_or]; exact hgood.2.1 b' hb'
  · intro a' ha'
    have h1 : a' ≠ a := fun heq ↦ Finset.disjoint_left.mp hA_d ha (heq ▸ ha')
    have h2 : M₁ a' ≠ a := fun heq ↦
      ha_nB (heq ▸ (hB_u ▸ mem_union_right B₀ (hM₁_spec a' ha').1))
    simp only [mem_insert, h1, h2, false_or]; exact hgood.2.2.1 a' ha'
  · intro y hyT hy_mem
    have h1 : y ≠ a := fun heq ↦ ha_nB (heq ▸ (hB_u ▸ mem_union_right B₀ hyT))
    simp only [mem_insert, h1, false_or] at hy_mem; exact hgood.2.2.2 y hyT hy_mem

private lemma extend_from_A0_endpoint {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B A₀ A₁ B₀ T : Finset V} {M₁ M₀ : V → V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hA_u : A₀ ∪ A₁ = A) (hA_d : Disjoint A₀ A₁)
    (hB_u : B₀ ∪ T = B) (hB_d : Disjoint B₀ T)
    (hM₁_spec : ∀ a ∈ A₁, M₁ a ∈ T ∧ G.Adj a (M₁ a))
    (hM₀ : IsB0Matching G A₀ B₀ M₀)
    {x z : V} {q : G.Walk x z} (hq : q.IsPath)
    (hgood : IsGoodSet A₀ A₁ B₀ T M₁ M₀ q.support.toFinset)
    {b : V} (hb : b ∈ B₀) (hadj : G.Adj z b) (hb_not : b ∉ q.support.toFinset) :
    ∃ (w' : V) (q' : G.Walk x w'),
      q'.IsPath ∧ 1 ≤ q'.length ∧
      IsGoodSet A₀ A₁ B₀ T M₁ M₀ q'.support.toFinset ∧
      #(q'.support.toFinset ∩ B) = #(q.support.toFinset ∩ B) + 1 := by
  have hm_spec := hM₀.2 b hb
  have hm_not : M₀ b ∉ q.support.toFinset := fun h ↦ hb_not ((hgood.2.1 b hb).mpr h)
  obtain ⟨q', hq', hlen', hsup'⟩ :=
    isPath_append_two_edges hq hadj hm_spec.2 hb_not hm_not hm_spec.2.ne
  have hgood' : IsGoodSet A₀ A₁ B₀ T M₁ M₀ q'.support.toFinset := by
    rw [hsup']
    exact isGoodSet_insert_B0_pair hbip hA_u hA_d hB_u hB_d hM₁_spec hM₀
      hgood.2.1 hgood.2.2.1 hgood.2.2.2 hb
  have ha_nB : M₀ b ∉ B := fun h ↦
    Set.disjoint_left.mp hbip.disjoint (hA_u ▸ mem_union_left A₁ hm_spec.1) h
  have hcard' : #(q'.support.toFinset ∩ B) = #(q.support.toFinset ∩ B) + 1 := by
    rw [hsup', inter_insert_of_notMem ha_nB,
      card_inter_insert_of_mem_notMem (hB_u ▸ mem_union_left T hb) hb_not]
  exact ⟨M₀ b, q', hq', by omega, hgood', hcard'⟩

private lemma extend_via_A_neighbor {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B A₀ A₁ B₀ T : Finset V} {M₁ M₀ : V → V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hA_u : A₀ ∪ A₁ = A) (hA_d : Disjoint A₀ A₁)
    (hB_u : B₀ ∪ T = B) (hB_d : Disjoint B₀ T)
    (hM₁_inj : Set.InjOn M₁ A₁) (hM₁_spec : ∀ a ∈ A₁, M₁ a ∈ T ∧ G.Adj a (M₁ a))
    (hM₀ : IsB0Matching G A₀ B₀ M₀)
    {x z : V} {q : G.Walk x z} (hq : q.IsPath)
    (hgood : IsGoodSet A₀ A₁ B₀ T M₁ M₀ q.support.toFinset)
    {a : V} (ha : a ∈ A) (hadj : G.Adj z a) (ha_not : a ∉ q.support.toFinset) :
    (∃ (w' : V) (q' : G.Walk x w'),
      q'.IsPath ∧ 1 ≤ q'.length ∧
      IsGoodSet A₀ A₁ B₀ T M₁ M₀ q'.support.toFinset ∧
      #(q'.support.toFinset ∩ B) = #(q.support.toFinset ∩ B) + 1) ∨
    (a ∈ A₀ ∧ (∀ b ∈ B₀, M₀ b ≠ a) ∧
      ∃ q₁ : G.Walk x a, q₁.IsPath ∧ q₁.length = q.length + 1 ∧
        q₁.support.toFinset = insert a q.support.toFinset ∧
        IsGoodSet A₀ A₁ B₀ T M₁ M₀ q₁.support.toFinset ∧
        #(q₁.support.toFinset ∩ B) = #(q.support.toFinset ∩ B)) := by
  have ha_nB : a ∉ B := fun h ↦ Set.disjoint_left.mp hbip.disjoint ha h
  rcases mem_union.mp (hA_u.symm ▸ ha) with ha₀ | ha₁
  · by_cases hmatch : ∃ b ∈ B₀, M₀ b = a
    · obtain ⟨b, hb, hMb⟩ := hmatch
      have hb_not : b ∉ q.support.toFinset := fun h ↦ ha_not (hMb ▸ (hgood.2.1 b hb).mp h)
      have hadj_ab : G.Adj a b := hMb ▸ (hM₀.2 b hb).2.symm
      obtain ⟨q', hq', hlen', hsup'⟩ :=
        isPath_append_two_edges hq hadj hadj_ab ha_not hb_not hadj_ab.ne
      have hgood' : IsGoodSet A₀ A₁ B₀ T M₁ M₀ q'.support.toFinset := by
        rw [hsup', ← hMb, Finset.insert_comm]
        exact isGoodSet_insert_B0_pair hbip hA_u hA_d hB_u hB_d hM₁_spec hM₀
          hgood.2.1 hgood.2.2.1 hgood.2.2.2 hb
      have hb_not_ins : b ∉ insert a q.support.toFinset := by
        rw [mem_insert, not_or]; exact ⟨hadj_ab.ne.symm, hb_not⟩
      have hcard' : #(q'.support.toFinset ∩ B) = #(q.support.toFinset ∩ B) + 1 := by
        rw [hsup', card_inter_insert_of_mem_notMem (hB_u ▸ mem_union_left T hb) hb_not_ins,
          inter_insert_of_notMem ha_nB]
      exact Or.inl ⟨b, q', hq', by omega, hgood', hcard'⟩
    · push Not at hmatch
      obtain ⟨q₁, hq₁, hlen₁, hsup₁⟩ := isPath_append_edge hq hadj ha_not
      have hgood₁ : IsGoodSet A₀ A₁ B₀ T M₁ M₀ q₁.support.toFinset := by
        rw [hsup₁]
        exact isGoodSet_insert_A0_unmatched hbip hA_u hA_d hB_u hM₁_spec hgood ha₀ hmatch
      exact Or.inr ⟨ha₀, hmatch, q₁, hq₁, hlen₁, hsup₁, hgood₁,
        by rw [hsup₁, inter_insert_of_notMem ha_nB]⟩
  · have hm_spec := hM₁_spec a ha₁
    have hm_not : M₁ a ∉ q.support.toFinset := fun h ↦ ha_not ((hgood.2.2.1 a ha₁).mpr h)
    obtain ⟨q', hq', hlen', hsup'⟩ :=
      isPath_append_two_edges hq hadj hm_spec.2 ha_not hm_not hm_spec.2.ne
    have hgood' : IsGoodSet A₀ A₁ B₀ T M₁ M₀ q'.support.toFinset := by
      rw [hsup']
      exact isGoodSet_insert_A1_pair hbip hA_u hA_d hB_u hB_d hM₁_inj hM₁_spec hM₀ hgood ha₁
    have hm_not_ins : M₁ a ∉ insert a q.support.toFinset := by
      rw [mem_insert, not_or]; exact ⟨hm_spec.2.ne.symm, hm_not⟩
    have hcard' : #(q'.support.toFinset ∩ B) = #(q.support.toFinset ∩ B) + 1 := by
      rw [hsup', card_inter_insert_of_mem_notMem (hB_u ▸ mem_union_right B₀ hm_spec.1) hm_not_ins,
        inter_insert_of_notMem ha_nB]
    exact Or.inl ⟨M₁ a, q', hq', by omega, hgood', hcard'⟩

end GoodPaths

/-! ### Score-maximal good path, cycle parity closure, and reduced long-cycle proof -/

section ReducedTheorem

private def pathScore {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (B : Finset V) {u v : V} (p : G.Walk u v) : ℕ :=
  (Fintype.card V + 1) * #(p.support.toFinset ∩ B) + p.length

private lemma pathScore_le_bound {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {B : Finset V} {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    pathScore B p ≤ (Fintype.card V + 1) * Fintype.card V + Fintype.card V := by
  have hB : #(p.support.toFinset ∩ B) ≤ Fintype.card V := card_le_univ _
  have hlen : p.length ≤ Fintype.card V := by
    have := hp.support_nodup.length_le_card; have := p.length_support; omega
  have hmul := Nat.mul_le_mul_left (Fintype.card V + 1) hB
  unfold pathScore; omega

private lemma pathScore_lt_of_card_inter_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {B : Finset V} {u v u' v' : V} {p : G.Walk u v} {q : G.Walk u' v'}
    (hp : p.IsPath) (hcard : #(p.support.toFinset ∩ B) < #(q.support.toFinset ∩ B)) :
    pathScore B p < pathScore B q := by
  have hp_len : p.length < Fintype.card V := by
    have := hp.support_nodup.length_le_card; have := p.length_support; omega
  have hmul : (Fintype.card V + 1) * (#(p.support.toFinset ∩ B) + 1) ≤
      (Fintype.card V + 1) * #(q.support.toFinset ∩ B) := Nat.mul_le_mul_left _ hcard
  rw [Nat.mul_add_one] at hmul
  unfold pathScore; omega

private lemma exists_adj_boundary_of_walk {V : Type*} {G : SimpleGraph V} {U : Set V} :
    ∀ {x y : V} (_W : G.Walk x y), x ∈ U → y ∉ U → ∃ u₁ u₂ : V, u₁ ∈ U ∧ u₂ ∉ U ∧ G.Adj u₁ u₂
  | _, _, .nil, hx, hy => absurd hx hy
  | _, _, .cons (v := z) hadj W', hx, hy => by
    by_cases hz : z ∈ U
    · exact exists_adj_boundary_of_walk W' hz hy
    · exact ⟨_, z, hx, hz, hadj⟩

private lemma degree_le_card_filter_of_subset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {x : V} {k : ℕ}
    (hdeg : k ≤ G.degree x) (hsub : G.neighborFinset x ⊆ S) :
    k ≤ #(S.filter (G.Adj x)) := by
  have heq : G.neighborFinset x = S.filter (G.Adj x) := by
    ext y; simp only [G.mem_neighborFinset x y, mem_filter]
    exact ⟨fun h ↦ ⟨hsub ((G.mem_neighborFinset x y).mpr h), h⟩, And.right⟩
  change k ≤ #(G.neighborFinset x) at hdeg; rwa [heq] at hdeg

private lemma cycle_disjoint_T_and_A1 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B A₀ A₁ B₀ T : Finset V} {M₁ M₀ : V → V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V)) (hcov : ∀ v : V, v ∈ A ∨ v ∈ B)
    (hA_u : A₀ ∪ A₁ = A) (hA_d : Disjoint A₀ A₁) (hB_u : B₀ ∪ T = B) (hB_d : Disjoint B₀ T)
    (hT_edges : ∀ y ∈ T, ∀ x, G.Adj y x → x ∈ A₁)
    (hA₀_edges : ∀ x ∈ A₀, ∀ y, G.Adj x y → y ∈ B₀)
    (hM₁_inj : Set.InjOn M₁ A₁) (hM₁_spec : ∀ a ∈ A₁, M₁ a ∈ T ∧ G.Adj a (M₁ a))
    (hM₀ : IsB0Matching G A₀ B₀ M₀)
    {u v w₀ : V} {p : G.Walk u v} (hp_len : 1 ≤ p.length)
    (hgood : IsGoodSet A₀ A₁ B₀ T M₁ M₀ p.support.toFinset)
    {c : G.Walk w₀ w₀} (hc : c.IsCycle) (hsub : c.support.toFinset ⊆ p.support.toFinset)
    {m : ℕ} (hm : m = #(p.support.toFinset ∩ B)) (hlen : c.length = 2 * m) :
    Disjoint c.support.toFinset T ∧ Disjoint c.support.toFinset A₁ := by
  have hm2 : 2 ≤ m := by have := (hbip.four_le_length_of_isCycle hc).2; omega
  have hparts := isCycle_card_inter_parts hbip hcov hc hlen
  have hSC_B : c.support.toFinset ∩ B = p.support.toFinset ∩ B :=
    eq_of_subset_of_card_le (inter_subset_inter_right hsub) (by rw [hparts.2, ← hm])
  have hSC_T_eq : c.support.toFinset ∩ T = p.support.toFinset ∩ T := by
    have hTB : T ⊆ B := hB_u ▸ subset_union_right
    rw [← inter_eq_right.mpr hTB, ← inter_assoc, ← inter_assoc, hSC_B]
  have hcard_A1_le_T : #(c.support.toFinset ∩ A₁) ≤ #(c.support.toFinset ∩ T) := by
    have h1 : #(c.support.toFinset ∩ A₁) ≤ #(p.support.toFinset ∩ A₁) :=
      card_le_card (inter_subset_inter_right hsub)
    rwa [hSC_T_eq, ← (isGoodSet_card_parts hA_u hA_d hB_u hB_d hM₁_inj hM₁_spec hM₀ hgood).1]
  have h2m_pos : 0 < 2 * m := by omega
  let succMod : ℕ → ℕ := fun i ↦ (i + 1) % (2 * m)
  let predMod : ℕ → ℕ := fun i ↦ (i + (2 * m - 1)) % (2 * m)
  have hsucc_pred : ∀ j < 2 * m, predMod j < 2 * m ∧ succMod (predMod j) = j := by
    intro j hj; refine ⟨Nat.mod_lt _ h2m_pos, ?_⟩
    by_cases hj0 : j = 0
    · subst hj0; rw [show predMod 0 = 2 * m - 1 by simp [predMod]]
      dsimp only [succMod]; rw [show 2 * m - 1 + 1 = 2 * m by omega, Nat.mod_self]
    · have h1 : predMod j = j - 1 := by
        dsimp only [predMod]
        rw [show j + (2 * m - 1) = (j - 1) + 2 * m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1]; dsimp only [succMod]; rw [show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hj]
  have hpred_succ : ∀ i < 2 * m, predMod (succMod i) = i := by
    intro i hi; by_cases hlt : i + 1 < 2 * m
    · rw [show succMod i = i + 1 from Nat.mod_eq_of_lt hlt]; dsimp only [predMod]
      rw [show i + 1 + (2 * m - 1) = i + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have h1 : succMod i = 0 := by
        dsimp only [succMod]; rw [show i + 1 = 2 * m by omega, Nat.mod_self]
      rw [h1]; dsimp only [predMod]; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hcard_idx : ∀ P : Finset V,
      #((range (2 * m)).filter fun i ↦ c.getVert i ∈ P) = #(c.support.toFinset ∩ P) := fun P ↦
    Finset.card_bij (fun i _ ↦ c.getVert i)
      (fun i hi ↦ mem_inter.mpr ⟨List.mem_toFinset.mpr (c.getVert_mem_support i),
        (mem_filter.mp hi).2⟩)
      (fun _ hi₁ _ hi₂ heq ↦ isCycle_injOn_getVert hc
        (by have := mem_range.mp (mem_filter.mp hi₁).1; omega)
        (by have := mem_range.mp (mem_filter.mp hi₂).1; omega) heq)
      (fun x hx ↦ by
        obtain ⟨hxSC, hxP⟩ := mem_inter.mp hx
        rw [← isCycle_image_getVert hc, hlen, mem_image] at hxSC
        obtain ⟨i, hi, rfl⟩ := hxSC; exact ⟨i, mem_filter.mpr ⟨hi, hxP⟩, rfl⟩)
  let I_T := (range (2 * m)).filter fun i ↦ c.getVert i ∈ T
  let I_A1 := (range (2 * m)).filter fun i ↦ c.getVert i ∈ A₁
  have hIA1_le_IT : #I_A1 ≤ #I_T := by rw [hcard_idx A₁, hcard_idx T]; exact hcard_A1_le_T
  have hsucc_sub : I_T.image succMod ⊆ I_A1 := by
    intro j hj; obtain ⟨i, hi, rfl⟩ := mem_image.mp hj; obtain ⟨hi_r, hiT⟩ := mem_filter.mp hi
    have hi_lt : i < 2 * m := mem_range.mp hi_r
    have hadj : G.Adj (c.getVert i) (c.getVert (succMod i)) := by
      have h := isCycle_adj_mod (c := c) (by omega : i < c.length); rwa [hlen] at h
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ h2m_pos), hT_edges _ hiT _ hadj⟩
  have hsucc_card : #(I_T.image succMod) = #I_T := card_image_of_injOn fun i₁ hi₁ i₂ hi₂ heq ↦ by
    have := congr_arg predMod heq
    rwa [hpred_succ i₁ (mem_range.mp (mem_filter.mp hi₁).1),
      hpred_succ i₂ (mem_range.mp (mem_filter.mp hi₂).1)] at this
  have hIT_eq_IA1 : #I_T = #I_A1 :=
    le_antisymm (hsucc_card ▸ card_le_card hsucc_sub) hIA1_le_IT
  have hpred_sub : I_T.image predMod ⊆ I_A1 := by
    intro j hj; obtain ⟨i, hi, rfl⟩ := mem_image.mp hj; obtain ⟨hi_r, hiT⟩ := mem_filter.mp hi
    obtain ⟨hp_lt, hp_eq⟩ := hsucc_pred i (mem_range.mp hi_r)
    have hadj : G.Adj (c.getVert (predMod i)) (c.getVert i) := by
      have h := isCycle_adj_mod (c := c) (by omega : predMod i < c.length)
      rwa [hlen, show (predMod i + 1) % (2 * m) = succMod (predMod i) from rfl, hp_eq] at h
    exact mem_filter.mpr ⟨mem_range.mpr hp_lt, hT_edges _ hiT _ hadj.symm⟩
  have hpred_card : #(I_T.image predMod) = #I_T := card_image_of_injOn fun i₁ hi₁ i₂ hi₂ heq ↦ by
    have := congr_arg succMod heq
    rwa [(hsucc_pred i₁ (mem_range.mp (mem_filter.mp hi₁).1)).2,
      (hsucc_pred i₂ (mem_range.mp (mem_filter.mp hi₂).1)).2] at this
  have hpred_eq : I_T.image predMod = I_A1 :=
    eq_of_subset_of_card_le hpred_sub (by rw [hpred_card, hIT_eq_IA1])
  have hstep2 : ∀ i ∈ I_T, (i + 2) % (2 * m) ∈ I_T := by
    intro i hi; have hs_mem : succMod i ∈ I_A1 := hsucc_sub (mem_image_of_mem succMod hi)
    rw [← hpred_eq, mem_image] at hs_mem; obtain ⟨j, hjT, hj_eq⟩ := hs_mem
    have hss : succMod (succMod i) = j := by
      rw [← hj_eq, (hsucc_pred j (mem_range.mp (mem_filter.mp hjT).1)).2]
    have hmod2 : succMod (succMod i) = (i + 2) % (2 * m) := by
      dsimp only [succMod]; rw [Nat.mod_add_mod, show i + 1 + 1 = i + 2 by omega]
    rwa [← hmod2, hss]
  have hstep2k : ∀ (k : ℕ) {i : ℕ}, i ∈ I_T → (i + 2 * k) % (2 * m) ∈ I_T := fun k ↦ by
    induction k with
    | zero =>
      intro i hi; simpa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hi).1)] using hi
    | succ k ih =>
      intro i hi; have h1 := hstep2 _ (ih hi)
      rwa [Nat.mod_add_mod, show i + 2 * k + 2 = i + 2 * (k + 1) by omega] at h1
  have hIT_empty : I_T = ∅ := by
    by_contra hne
    obtain ⟨i₀, hi₀⟩ := ne_empty_iff_nonempty.mp hne
    have hi₀_lt : i₀ < 2 * m := mem_range.mp (mem_filter.mp hi₀).1
    have hi₀_B : c.getVert i₀ ∈ B := hB_u ▸ mem_union_right B₀ (mem_filter.mp hi₀).2
    have hpar := walk_getVert_bipartite_iff hbip hcov c
    have hSC_B_sub_T : c.support.toFinset ∩ B ⊆ T := by
      intro b hb; obtain ⟨hbSC, hbB⟩ := mem_inter.mp hb
      rw [← isCycle_image_getVert hc, hlen, mem_image] at hbSC
      obtain ⟨j, hj_r, rfl⟩ := hbSC; have hj_lt : j < 2 * m := mem_range.mp hj_r
      have hev_iff : Even i₀ ↔ Even j := by
        have := (hpar i₀ (by omega)).2.mp hi₀_B; have := (hpar j (by omega)).2.mp hbB; tauto
      obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, (i₀ + 2 * k) % (2 * m) = j := by
        rcases Nat.even_or_odd i₀ with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
          rcases Nat.even_or_odd j with ⟨b', rfl⟩ | ⟨b', rfl⟩
        · by_cases hab : a ≤ b'
          · exact ⟨b' - a, by
              rw [show a + a + 2 * (b' - a) = b' + b' by omega, Nat.mod_eq_of_lt hj_lt]⟩
          · exact ⟨m + b' - a, by
              rw [show a + a + 2 * (m + b' - a) = (b' + b') + 2 * m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]⟩
        · exact absurd (hev_iff.mp ⟨a, rfl⟩) (Nat.not_even_iff_odd.mpr ⟨b', rfl⟩)
        · exact absurd (hev_iff.mpr ⟨b', rfl⟩) (Nat.not_even_iff_odd.mpr ⟨a, rfl⟩)
        · by_cases hab : a ≤ b'
          · exact ⟨b' - a, by
              rw [show 2 * a + 1 + 2 * (b' - a) = 2 * b' + 1 by omega, Nat.mod_eq_of_lt hj_lt]⟩
          · exact ⟨m + b' - a, by
              rw [show 2 * a + 1 + 2 * (m + b' - a) = (2 * b' + 1) + 2 * m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]⟩
      have hj_IT : j ∈ I_T := hk_eq ▸ hstep2k k hi₀
      exact (mem_filter.mp hj_IT).2
    obtain ⟨x₀, hx₀⟩ := hgood.1; obtain ⟨hx₀S, hx₀A₀⟩ := mem_inter.mp hx₀
    rw [← isPath_image_getVert, mem_image] at hx₀S; obtain ⟨idx, hidx_r, rfl⟩ := hx₀S
    have hidx_le : idx ≤ p.length := by have := mem_range.mp hidx_r; omega
    obtain ⟨y₀, hy₀S, hy₀_adj⟩ : ∃ y₀ ∈ p.support.toFinset, G.Adj (p.getVert idx) y₀ := by
      by_cases hlt : idx < p.length
      · exact ⟨p.getVert (idx + 1), List.mem_toFinset.mpr (p.getVert_mem_support _),
          walk_adj_getVert_succ p hlt⟩
      · refine ⟨p.getVert (idx - 1), List.mem_toFinset.mpr (p.getVert_mem_support _), ?_⟩
        have h := walk_adj_getVert_succ p (i := idx - 1) (by omega)
        rw [show idx - 1 + 1 = idx by omega] at h; exact h.symm
    have hy₀_B₀ : y₀ ∈ B₀ := hA₀_edges _ hx₀A₀ y₀ hy₀_adj
    have hy₀_SB : y₀ ∈ c.support.toFinset ∩ B := by
      rw [hSC_B]; exact mem_inter.mpr ⟨hy₀S, hB_u ▸ mem_union_left T hy₀_B₀⟩
    exact Finset.disjoint_left.mp hB_d hy₀_B₀ (hSC_B_sub_T hy₀_SB)
  have h0T : #(c.support.toFinset ∩ T) = 0 := (hcard_idx T).symm.trans (card_eq_zero.mpr hIT_empty)
  have hIA1_empty : I_A1 = ∅ := card_eq_zero.mp (hIT_eq_IA1 ▸ card_eq_zero.mpr hIT_empty)
  have h0A1 : #(c.support.toFinset ∩ A₁) = 0 :=
    (hcard_idx A₁).symm.trans (card_eq_zero.mpr hIA1_empty)
  exact ⟨disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0T),
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0A1)⟩

private lemma exists_isCycle_reduced {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} {s t : ℕ}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V)) (hcov : A ∪ B = Finset.univ)
    (hconn : G.IsVertexConnected 2) (hcard : #B ≤ #A) (hB2 : 2 ≤ #B)
    (hs3 : 3 ≤ s) (ht2 : 2 ≤ t) (hts : t ≤ s - 1)
    (hdegA : ∀ x ∈ A, s ≤ G.degree x) (hdegB : ∀ y ∈ B, t ≤ G.degree y) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ 2 * min #B (s + t - 1) ≤ c.length := by
  classical
  have hcov_fn : ∀ v : V, v ∈ A ∨ v ∈ B := fun v ↦ mem_union.mp (hcov ▸ mem_univ v)
  obtain ⟨A₀, A₁, B₀, T, M₀_init, M₁, hA_u, hA_d, hB_u, hB_d, hB₀_ne,
    hT_edges, hA₀_edges, hM₀_inj, hM₀_spec, hM₁_inj, hM₁_spec⟩ :=
    exists_dm_decomposition hbip hcard hB2 hs3 hdegA
  let Adm : ℕ → Prop := fun k ↦
    ∃ (M₀ : V → V) (u v : V) (p : G.Walk u v),
      IsB0Matching G A₀ B₀ M₀ ∧ p.IsPath ∧ 1 ≤ p.length ∧
      IsGoodSet A₀ A₁ B₀ T M₁ M₀ p.support.toFinset ∧ pathScore B p = k
  let K_max := (Fintype.card V + 1) * Fintype.card V + Fintype.card V
  let Ks := (range (K_max + 1)).filter Adm
  have hKs_ne : Ks.Nonempty := by
    obtain ⟨b₀, hb₀⟩ := hB₀_ne
    have hM₀_b : IsB0Matching G A₀ B₀ M₀_init := ⟨hM₀_inj, hM₀_spec⟩
    have hadj₀ : G.Adj (M₀_init b₀) b₀ := (hM₀_spec b₀ hb₀).2.symm
    let p₀ : G.Walk (M₀_init b₀) b₀ := .cons hadj₀ .nil
    have hp₀ : p₀.IsPath := Walk.IsPath.mk' (by simp [p₀, hadj₀.ne])
    have hsup₀ : p₀.support.toFinset = insert (M₀_init b₀) (insert b₀ ∅) := by ext x; simp [p₀]
    have hgood₀ : IsGoodSet A₀ A₁ B₀ T M₁ M₀_init p₀.support.toFinset := by
      rw [hsup₀]
      exact isGoodSet_insert_B0_pair hbip hA_u hA_d hB_u hB_d hM₁_spec hM₀_b
        (by simp) (by simp) (by simp) hb₀
    refine ⟨pathScore B p₀, mem_filter.mpr ⟨mem_range.mpr ?_,
      M₀_init, M₀_init b₀, b₀, p₀, hM₀_b, hp₀, by simp [p₀], hgood₀, rfl⟩⟩
    have := pathScore_le_bound (B := B) hp₀; omega
  let k_opt := Ks.max' hKs_ne
  have hk_max : ∀ (M₀' : V → V) (u' v' : V) (q : G.Walk u' v'),
      IsB0Matching G A₀ B₀ M₀' → q.IsPath → 1 ≤ q.length →
      IsGoodSet A₀ A₁ B₀ T M₁ M₀' q.support.toFinset → pathScore B q ≤ k_opt := by
    intro M₀' u' v' q hM₀' hq hq_len hgood_q
    apply le_max' Ks (pathScore B q)
    refine mem_filter.mpr ⟨mem_range.mpr ?_, M₀', u', v', q, hM₀', hq, hq_len, hgood_q, rfl⟩
    have := pathScore_le_bound (B := B) hq; omega
  obtain ⟨M₀, u₀, v₀, p₀, hM₀_raw, hp₀_raw, hlen₀_raw, hgood₀_raw, hscore₀_raw⟩ :=
    (mem_filter.mp (max'_mem Ks hKs_ne)).2
  obtain ⟨u, v, p, hp, hlen_p, hgood, hscore_p, huA⟩ :
      ∃ (u v : V) (p : G.Walk u v),
        p.IsPath ∧ 1 ≤ p.length ∧ IsGoodSet A₀ A₁ B₀ T M₁ M₀ p.support.toFinset ∧
        pathScore B p = k_opt ∧ u ∈ A := by
    rcases hcov_fn u₀ with hu₀A | hu₀B
    · exact ⟨u₀, v₀, p₀, hp₀_raw, hlen₀_raw, hgood₀_raw, hscore₀_raw, hu₀A⟩
    · rcases hcov_fn v₀ with hv₀A | hv₀B
      · have hsup_rev : p₀.reverse.support.toFinset = p₀.support.toFinset := by ext x; simp
        refine ⟨v₀, u₀, p₀.reverse, hp₀_raw.reverse, by simpa using hlen₀_raw,
          hsup_rev ▸ hgood₀_raw, ?_, hv₀A⟩
        unfold pathScore; rw [hsup_rev, Walk.length_reverse]; exact hscore₀_raw
      · exact False.elim (not_both_endpoints_mem_B hbip hcov_fn hp₀_raw
          (isGoodSet_card_parts hA_u hA_d hB_u hB_d hM₁_inj hM₁_spec hM₀_raw hgood₀_raw).2.2
          hu₀B hv₀B)
  have hsat_end_A : ∀ {x z : V} (q : G.Walk x z), q.IsPath →
      q.support.toFinset = p.support.toFinset → z ∈ A →
      G.neighborFinset z ⊆ p.support.toFinset := by
    intro x z q hq hq_sup hzA b hb_nbr
    by_contra hb_not
    have hq_rev_sup : q.reverse.support.toFinset = p.support.toFinset := by
      rw [← hq_sup]; ext y; simp
    have hz_nA₁ : z ∉ A₁ := endpoint_not_mem_A₁ hbip hA_u hA_d hB_u hB_d hT_edges
      hM₁_inj hM₁_spec hM₀_raw hq.reverse (hq_rev_sup ▸ hgood)
    have hzA₀ : z ∈ A₀ := (mem_union.mp (hA_u.symm ▸ hzA)).resolve_right hz_nA₁
    have hadj_zb : G.Adj z b := (G.mem_neighborFinset z b).mp hb_nbr
    obtain ⟨w', q', hq', hq'_len, hgood', hcard'⟩ :=
      extend_from_A0_endpoint hbip hA_u hA_d hB_u hB_d hM₁_spec hM₀_raw hq (hq_sup ▸ hgood)
        (hA₀_edges z hzA₀ b hadj_zb) hadj_zb (hq_sup ▸ hb_not)
    have hlt := pathScore_lt_of_card_inter_lt hp (by rw [hcard', hq_sup]; omega)
    have hle := hk_max M₀ x w' q' hM₀_raw hq' hq'_len hgood'
    omega
  have hsup_rev : p.reverse.support.toFinset = p.support.toFinset := by ext x; simp
  have hdegu : s ≤ #(p.support.toFinset.filter (G.Adj u)) :=
    degree_le_card_filter_of_subset (hdegA u huA) (hsat_end_A p.reverse hp.reverse hsup_rev huA)
  have hdegv : (v ∈ B ∧ t ≤ #(p.support.toFinset.filter (G.Adj v))) ∨
      (v ∈ A ∧ s ≤ #(p.support.toFinset.filter (G.Adj v))) := by
    rcases hcov_fn v with hvA | hvB
    · exact Or.inr ⟨hvA, degree_le_card_filter_of_subset (hdegA v hvA) (hsat_end_A p hp rfl hvA)⟩
    · refine Or.inl ⟨hvB, degree_le_card_filter_of_subset (hdegB v hvB) fun a ha_nbr ↦ ?_⟩
      by_contra ha_not
      have hadj_va : G.Adj v a := (G.mem_neighborFinset v a).mp ha_nbr
      have haA : a ∈ A := by
        rcases hbip.mem_of_adj hadj_va with ⟨hvA', _⟩ | ⟨_, haA'⟩
        · exact absurd hvB (Set.disjoint_left.mp hbip.disjoint hvA')
        · exact haA'
      rcases extend_via_A_neighbor hbip hA_u hA_d hB_u hB_d hM₁_inj hM₁_spec hM₀_raw
        hp hgood haA hadj_va ha_not with
        ⟨w', q', hq', hq'_len, hgood', hcard'⟩ | ⟨_, _, q₁, hq₁, hlen₁, _, hgood₁, hcard₁⟩
      · have hlt := pathScore_lt_of_card_inter_lt hp (by rw [hcard']; omega)
        have hle := hk_max M₀ u w' q' hM₀_raw hq' hq'_len hgood'; omega
      · have hle := hk_max M₀ u a q₁ hM₀_raw hq₁ (by omega) hgood₁
        unfold pathScore at hle hscore_p
        rw [hcard₁, hlen₁] at hle; omega
  rcases hbip.exists_isCycle_two_mul_le_or_eq_card_inter_of_isPath hcov_fn hconn
    hs3 ht2 hts hp huA hdegu hdegv with
    ⟨w₀, c, hc, hlen⟩ | ⟨w₀, c, hc, hsub, hlen⟩
  · exact ⟨w₀, c, hc, le_trans (Nat.mul_le_mul_left 2 (Nat.min_le_right _ _)) hlen⟩
  · let m := #(p.support.toFinset ∩ B)
    have hm_le_B : m ≤ #B := card_le_card inter_subset_right
    by_cases hm_eq : m = #B
    · refine ⟨w₀, c, hc, ?_⟩
      change c.length = 2 * m at hlen; rw [hlen, hm_eq]
      exact Nat.mul_le_mul_left 2 (Nat.min_le_left _ _)
    · exfalso
      have hm_lt_B : m < #B := by omega
      have hlen_m : c.length = 2 * m := hlen
      have hm2 : 2 ≤ m := by have := (hbip.four_le_length_of_isCycle hc).2; omega
      obtain ⟨hdisj_SCT, hdisj_SCA1⟩ :=
        cycle_disjoint_T_and_A1 hbip hcov_fn hA_u hA_d hB_u hB_d hT_edges hA₀_edges
          hM₁_inj hM₁_spec hM₀_raw hlen_p hgood hc hsub rfl hlen_m
      have hparts := isCycle_card_inter_parts hbip hcov_fn hc hlen_m
      have hSC_B : c.support.toFinset ∩ B = p.support.toFinset ∩ B :=
        eq_of_subset_of_card_le (inter_subset_inter_right hsub) (by rw [hparts.2])
      have hSC_A_sub_A0 : c.support.toFinset ∩ A ⊆ A₀ := fun x hx ↦
        (mem_union.mp (hA_u.symm ▸ (mem_inter.mp hx).2)).resolve_right
          (Finset.disjoint_left.mp hdisj_SCA1 (mem_inter.mp hx).1)
      have h2m_pos : 0 < 2 * m := by omega
      let M₀' : V → V := fun b ↦
        if h : ∃ i < 2 * m, c.getVert i = b then
          c.getVert ((Classical.choose h + 1) % (2 * m))
        else M₀ b
      have hSC_iff_ex : ∀ x, x ∈ c.support.toFinset ↔ ∃ i < 2 * m, c.getVert i = x := fun x ↦ by
        rw [← isCycle_image_getVert hc, hlen_m, mem_image]; simp only [mem_range]
      have hM₀'_in : ∀ b ∈ B₀, b ∈ c.support.toFinset →
          M₀' b ∈ c.support.toFinset ∧ M₀' b ∈ A₀ ∧ G.Adj b (M₀' b) := by
        intro b hb hbSC
        have hex : ∃ i < 2 * m, c.getVert i = b := (hSC_iff_ex b).mp hbSC
        have hdef : M₀' b = c.getVert ((Classical.choose hex + 1) % (2 * m)) := by
          simp only [M₀', hex, ↓reduceDIte]
        have hi_lt : Classical.choose hex < 2 * m := (Classical.choose_spec hex).1
        have hi_eq : c.getVert (Classical.choose hex) = b := (Classical.choose_spec hex).2
        have hadj_raw : G.Adj (c.getVert (Classical.choose hex))
            (c.getVert ((Classical.choose hex + 1) % (2 * m))) := by
          have h := isCycle_adj_mod (c := c) (by omega : Classical.choose hex < c.length)
          rwa [hlen_m] at h
        have hadj_b : G.Adj b (M₀' b) := by rwa [hi_eq, ← hdef] at hadj_raw
        have hm_SC : M₀' b ∈ c.support.toFinset :=
          (hSC_iff_ex _).mpr ⟨_, Nat.mod_lt _ h2m_pos, hdef.symm⟩
        have hm_A : M₀' b ∈ A := by
          rcases hbip.mem_of_adj hadj_b with ⟨hbA, _⟩ | ⟨_, hmA⟩
          · exact absurd (hB_u ▸ mem_union_left T hb) (Set.disjoint_left.mp hbip.disjoint hbA)
          · exact hmA
        exact ⟨hm_SC, hSC_A_sub_A0 (mem_inter.mpr ⟨hm_SC, hm_A⟩), hadj_b⟩
      have hM₀'_out : ∀ b ∈ B₀, b ∉ c.support.toFinset →
          M₀' b = M₀ b ∧ M₀' b ∉ c.support.toFinset := by
        intro b hb hb_nSC
        have hnex : ¬∃ i < 2 * m, c.getVert i = b := fun hex ↦ hb_nSC ((hSC_iff_ex b).mpr hex)
        have hdef : M₀' b = M₀ b := by simp only [M₀', hnex, ↓reduceDIte]
        have hb_nS : b ∉ p.support.toFinset := fun hbS ↦ hb_nSC (mem_inter.mp (by
          rw [hSC_B]; exact mem_inter.mpr ⟨hbS, hB_u ▸ mem_union_left T hb⟩)).1
        have hm_nS : M₀ b ∉ p.support.toFinset := fun h ↦ hb_nS ((hgood.2.1 b hb).mpr h)
        exact ⟨hdef, fun h ↦ hm_nS (hsub (hdef ▸ h))⟩
      have hM₀'_match : IsB0Matching G A₀ B₀ M₀' := by
        refine ⟨?_, fun b hb ↦ ?_⟩
        · intro b₁ hb₁ b₂ hb₂ heq
          simp only [mem_coe] at hb₁ hb₂
          by_cases h1 : b₁ ∈ c.support.toFinset <;> by_cases h2 : b₂ ∈ c.support.toFinset
          · have hex1 := (hSC_iff_ex b₁).mp h1; have hex2 := (hSC_iff_ex b₂).mp h2
            simp only [M₀', hex1, hex2, ↓reduceDIte] at heq
            have hi1 := (Classical.choose_spec hex1).1; have hi2 := (Classical.choose_spec hex2).1
            have hmod_eq := isCycle_injOn_getVert hc
              (by have := Nat.mod_lt (Classical.choose hex1 + 1) h2m_pos; omega)
              (by have := Nat.mod_lt (Classical.choose hex2 + 1) h2m_pos; omega) heq
            have hij : Classical.choose hex1 = Classical.choose hex2 := by
              by_cases hc1 : Classical.choose hex1 + 1 < 2 * m <;>
                by_cases hc2 : Classical.choose hex2 + 1 < 2 * m
              · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hmod_eq; omega
              · rw [Nat.mod_eq_of_lt hc1, show Classical.choose hex2 + 1 = 2 * m by omega,
                  Nat.mod_self] at hmod_eq; omega
              · rw [show Classical.choose hex1 + 1 = 2 * m by omega, Nat.mod_self,
                  Nat.mod_eq_of_lt hc2] at hmod_eq; omega
              · omega
            rw [← (Classical.choose_spec hex1).2, ← (Classical.choose_spec hex2).2, hij]
          · exact absurd (heq ▸ (hM₀'_in b₁ hb₁ h1).1) (hM₀'_out b₂ hb₂ h2).2
          · exact absurd (heq.symm ▸ (hM₀'_in b₂ hb₂ h2).1) (hM₀'_out b₁ hb₁ h1).2
          · rw [(hM₀'_out b₁ hb₁ h1).1, (hM₀'_out b₂ hb₂ h2).1] at heq
            exact hM₀_raw.1 hb₁ hb₂ heq
        · by_cases hbSC : b ∈ c.support.toFinset
          · exact ⟨(hM₀'_in b hb hbSC).2.1, (hM₀'_in b hb hbSC).2.2⟩
          · rw [(hM₀'_out b hb hbSC).1]; exact hM₀_raw.2 b hb
      have hgood_SC : IsGoodSet A₀ A₁ B₀ T M₁ M₀' c.support.toFinset := by
        obtain ⟨a₀, ha₀_mem⟩ :=
          card_pos.mp (by rw [hparts.1]; omega : 0 < #(c.support.toFinset ∩ A))
        refine ⟨⟨a₀, mem_inter.mpr ⟨(mem_inter.mp ha₀_mem).1, hSC_A_sub_A0 ha₀_mem⟩⟩, ?_, ?_, ?_⟩
        · intro b hb
          by_cases hbSC : b ∈ c.support.toFinset
          · exact ⟨fun _ ↦ (hM₀'_in b hb hbSC).1, fun _ ↦ hbSC⟩
          · exact ⟨fun h ↦ absurd h hbSC, fun h ↦ absurd h (hM₀'_out b hb hbSC).2⟩
        · intro a ha₁
          exact ⟨fun h ↦ absurd h (Finset.disjoint_left.mp hdisj_SCA1.symm ha₁),
            fun h ↦ absurd h (Finset.disjoint_left.mp hdisj_SCT.symm (hM₁_spec a ha₁).1)⟩
        · exact fun y hyT hySC ↦ absurd hySC (Finset.disjoint_left.mp hdisj_SCT.symm hyT)
      obtain ⟨b_goal, hb_goal_B, hb_goal_not⟩ :=
        exists_mem_notMem_of_card_lt_card (by rwa [hparts.2] : #(c.support.toFinset ∩ B) < #B)
      let U : Set V := {x | x ∈ c.support.toFinset ∨
        (x ∈ A ∧ x ∉ c.support.toFinset ∧ ∃ z₀ ∈ c.support.toFinset, G.Adj z₀ x)}
      have hw₀_U : w₀ ∈ U := Or.inl (List.mem_toFinset.mpr c.start_mem_support)
      have hb_goal_nU : b_goal ∉ U := fun h ↦ h.elim
        (fun hSC ↦ hb_goal_not (mem_inter.mpr ⟨hSC, hb_goal_B⟩))
        (fun ⟨hA, _, _⟩ ↦ Set.disjoint_left.mp hbip.disjoint hA hb_goal_B)
      obtain ⟨W_goal⟩ := (hconn.connected (by decide)).preconnected w₀ b_goal
      obtain ⟨u₁, u₂, hu₁_U, hu₂_nU, hadj₁₂⟩ :=
        exists_adj_boundary_of_walk W_goal hw₀_U hb_goal_nU
      have hu₂_nSC : u₂ ∉ c.support.toFinset := fun h ↦ hu₂_nU (Or.inl h)
      rcases hu₁_U with hu₁_SC | ⟨hu₁_A, hu₁_nSC, z₀, hz₀_SC, hadj_z₀⟩
      · have hu₂_nA : u₂ ∉ A := fun hA ↦ hu₂_nU (Or.inr ⟨hA, hu₂_nSC, u₁, hu₁_SC, hadj₁₂⟩)
        have hu₁_A : u₁ ∈ A := (hbip.mem_of_adj hadj₁₂).elim And.left fun h ↦ absurd h.2 hu₂_nA
        have hu₁_A₀ : u₁ ∈ A₀ := hSC_A_sub_A0 (mem_inter.mpr ⟨hu₁_SC, hu₁_A⟩)
        obtain ⟨x_C, p_C, hp_C, _, hp_C_sup⟩ := spanning_path_of_mem_cycle hc hu₁_SC
        obtain ⟨w', q', hq', hq'_len, hgood', hcard'⟩ :=
          extend_from_A0_endpoint hbip hA_u hA_d hB_u hB_d hM₁_spec hM₀'_match hp_C
            (hp_C_sup.symm ▸ hgood_SC) (hA₀_edges u₁ hu₁_A₀ u₂ hadj₁₂) hadj₁₂
            (hp_C_sup.symm ▸ hu₂_nSC)
        have hlt := pathScore_lt_of_card_inter_lt hp (by rw [hcard', hp_C_sup, hparts.2]; omega)
        have hle := hk_max M₀' x_C w' q' hM₀'_match hq' hq'_len hgood'; omega
      · obtain ⟨x_C, p_C, hp_C, _, hp_C_sup⟩ := spanning_path_of_mem_cycle hc hz₀_SC
        rcases extend_via_A_neighbor hbip hA_u hA_d hB_u hB_d hM₁_inj hM₁_spec hM₀'_match
          hp_C (hp_C_sup.symm ▸ hgood_SC) hu₁_A hadj_z₀ (hp_C_sup.symm ▸ hu₁_nSC) with
          ⟨w', q', hq', hq'_len, hgood', hcard'⟩ |
          ⟨hu₁_A₀, _, q₁, hq₁, _, hsup₁, hgood₁, hcard₁⟩
        · have hlt := pathScore_lt_of_card_inter_lt hp (by rw [hcard', hp_C_sup, hparts.2]; omega)
          have hle := hk_max M₀' x_C w' q' hM₀'_match hq' hq'_len hgood'; omega
        · have hu₂_not_q₁ : u₂ ∉ q₁.support.toFinset := by
            rw [hsup₁, hp_C_sup, mem_insert, not_or]; exact ⟨hadj₁₂.ne.symm, hu₂_nSC⟩
          obtain ⟨w', q', hq', hq'_len, hgood', hcard'⟩ :=
            extend_from_A0_endpoint hbip hA_u hA_d hB_u hB_d hM₁_spec hM₀'_match hq₁
              hgood₁ (hA₀_edges u₁ hu₁_A₀ u₂ hadj₁₂) hadj₁₂ hu₂_not_q₁
          have hlt := pathScore_lt_of_card_inter_lt hp
            (by rw [hcard', hcard₁, hp_C_sup, hparts.2]; omega)
          have hle := hk_max M₀' x_C w' q' hM₀'_match hq' hq'_len hgood'; omega

end ReducedTheorem

/-! ### Jackson's main bipartite long-cycle theorem and tightness witnesses -/

/-- **Jackson's Bipartite Long-Cycle Theorem** (B. Jackson, *J. Combin. Theory Ser. B* 38 (1985),
118–131, Theorem 1): in any `2`-vertex-connected finite simple graph `G` equipped with a covering
bipartition `(A, B)` satisfying `#B ≤ #A`, if every vertex in `A` has degree at least `s` and
every vertex in `B` has degree at least `t`, then `G` contains a simple cycle of length at least
`2 * min #B (min (s + t - 1) (2 * s - 2))`. -/
theorem IsBipartiteWith.exists_isCycle_two_mul_min_le_length
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} {s t : ℕ}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hcov : A ∪ B = Finset.univ)
    (hconn : G.IsVertexConnected 2)
    (hcard : #B ≤ #A)
    (hdegA : ∀ x ∈ A, s ≤ G.degree x)
    (hdegB : ∀ y ∈ B, t ≤ G.degree y) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧
      2 * min #B (min (s + t - 1) (2 * s - 2)) ≤ c.length := by
  have hcardV : 3 ≤ Fintype.card V := by
    have h := hconn.add_one_le_natCard; rwa [Nat.card_eq_fintype_card] at h
  have hAB_disj : Disjoint A B :=
    Finset.disjoint_left.mpr fun x hxA hxB ↦ Set.disjoint_left.mp hbip.disjoint hxA hxB
  have hsum : #A + #B = Fintype.card V := by
    rw [← card_union_of_disjoint hAB_disj, hcov, card_univ]
  obtain ⟨a₀, ha₀⟩ := card_pos.mp (by omega : 0 < #A)
  have ha₀_deg2 : 2 ≤ G.degree a₀ := two_le_degree_of_isVertexConnected_two hconn a₀
  have ha₀_sub : G.neighborFinset a₀ ⊆ B := fun y hy ↦
    (hbip.mem_of_adj ((G.mem_neighborFinset a₀ y).mp hy)).elim And.right
      fun h ↦ absurd h.1 (Set.disjoint_left.mp hbip.disjoint ha₀)
  have hB2 : 2 ≤ #B := le_trans ha₀_deg2 (card_le_card ha₀_sub)
  by_cases hs2 : s ≤ 2
  · obtain ⟨b₀, hb₀⟩ := card_pos.mp (by change 0 < G.degree a₀; omega)
    obtain ⟨c₀, hc₀, _⟩ := hconn.exists_isCycle_mem_support ((G.mem_neighborFinset a₀ b₀).mp hb₀).ne
    have h4 := (hbip.four_le_length_of_isCycle hc₀).2
    exact ⟨a₀, c₀, hc₀, by omega⟩
  · have hdegB' : ∀ y ∈ B, min (max t 2) (s - 1) ≤ G.degree y := fun y hy ↦ by
      have := hdegB y hy; have := two_le_degree_of_isVertexConnected_two hconn y; omega
    obtain ⟨u, c, hc, hlen⟩ := exists_isCycle_reduced hbip hcov hconn hcard hB2
      (by omega) (by omega) (Nat.min_le_right _ _) hdegA hdegB'
    exact ⟨u, c, hc, le_trans (by omega) hlen⟩

section TightnessWitnesses

private lemma completeBipartiteGraph_fin_props (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    (completeBipartiteGraph (Fin m) (Fin n)).IsBipartiteWith
      ((univ.image Sum.inl : Finset (Fin m ⊕ Fin n)) : Set (Fin m ⊕ Fin n))
      ((univ.image Sum.inr : Finset (Fin m ⊕ Fin n)) : Set (Fin m ⊕ Fin n)) ∧
    (univ.image Sum.inl : Finset (Fin m ⊕ Fin n)) ∪ univ.image Sum.inr = univ ∧
    #(univ.image Sum.inl : Finset (Fin m ⊕ Fin n)) = m ∧
    #(univ.image Sum.inr : Finset (Fin m ⊕ Fin n)) = n ∧
    (∀ x ∈ (univ.image Sum.inl : Finset (Fin m ⊕ Fin n)),
      n ≤ (completeBipartiteGraph (Fin m) (Fin n)).degree x) ∧
    (∀ y ∈ (univ.image Sum.inr : Finset (Fin m ⊕ Fin n)),
      m ≤ (completeBipartiteGraph (Fin m) (Fin n)).degree y) ∧
    (∀ (w : Fin m ⊕ Fin n) (c : (completeBipartiteGraph (Fin m) (Fin n)).Walk w w),
      c.IsCycle → c.length ≤ 2 * n) := by
  have hbip : (completeBipartiteGraph (Fin m) (Fin n)).IsBipartiteWith
      ((univ.image Sum.inl : Finset (Fin m ⊕ Fin n)) : Set (Fin m ⊕ Fin n))
      ((univ.image Sum.inr : Finset (Fin m ⊕ Fin n)) : Set (Fin m ⊕ Fin n)) := by
    refine ⟨Set.disjoint_left.mpr fun x hxA hxB ↦ ?_, fun u v hadj ↦ ?_⟩
    · simp only [mem_coe, mem_image, mem_univ, true_and] at hxA hxB
      rcases hxA with ⟨a, rfl⟩; rcases hxB with ⟨b, h⟩; exact Sum.inr_ne_inl h
    · rcases u with a | b <;> rcases v with a' | b' <;> simp [completeBipartiteGraph_adj] at hadj ⊢
  have hcov : (univ.image Sum.inl : Finset (Fin m ⊕ Fin n)) ∪ univ.image Sum.inr = univ := by
    ext x; simp only [mem_union, mem_univ, iff_true, mem_image, true_and]
    rcases x with a | b <;> [exact Or.inl ⟨a, rfl⟩; exact Or.inr ⟨b, rfl⟩]
  have hcA : #(univ.image Sum.inl : Finset (Fin m ⊕ Fin n)) = m := by
    simp [card_image_of_injective _ Sum.inl_injective]
  have hcB : #(univ.image Sum.inr : Finset (Fin m ⊕ Fin n)) = n := by
    simp [card_image_of_injective _ Sum.inr_injective]
  refine ⟨hbip, hcov, hcA, hcB, fun x hx ↦ ?_, fun y hy ↦ ?_, fun w c hc ↦ ?_⟩
  · obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    have hsub : (univ.image Sum.inr : Finset (Fin m ⊕ Fin n)) ⊆
        (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (Sum.inl a) := by
      intro z hz; obtain ⟨b, _, rfl⟩ := mem_image.mp hz; simp [completeBipartiteGraph_adj]
    have hle := card_le_card hsub
    change _ ≤ (completeBipartiteGraph (Fin m) (Fin n)).degree _ at hle; omega
  · obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    have hsub : (univ.image Sum.inl : Finset (Fin m ⊕ Fin n)) ⊆
        (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (Sum.inr b) := by
      intro z hz; obtain ⟨a, _, rfl⟩ := mem_image.mp hz; simp [completeBipartiteGraph_adj]
    have hle := card_le_card hsub
    change _ ≤ (completeBipartiteGraph (Fin m) (Fin n)).degree _ at hle; omega
  · rcases (hbip.four_le_length_of_isCycle hc).1 with ⟨k, hk⟩
    have hcov_fn : ∀ v : Fin m ⊕ Fin n, v ∈ (univ.image Sum.inl : Finset _) ∨
        v ∈ (univ.image Sum.inr : Finset _) := fun v ↦ mem_union.mp (hcov ▸ mem_univ v)
    have hparts := isCycle_card_inter_parts hbip hcov_fn hc (by omega : c.length = 2 * k)
    have hle : #(c.support.toFinset ∩ univ.image Sum.inr) ≤
        #(univ.image Sum.inr : Finset (Fin m ⊕ Fin n)) := card_le_card inter_subset_right
    omega

/-- Tightness of `IsBipartiteWith.exists_isCycle_two_mul_min_le_length` on
`completeBipartiteGraph (Fin 3) (Fin 2)` with `(#A, #B, s, t) = (3, 2, 2, 3)`: the graph is
`2`-vertex-connected, satisfies all hypotheses, contains a `4`-cycle matching the bound
`2 * min 2 (min (2 + 3 - 1) (2 * 2 - 2)) = 4`, and every simple cycle has length exactly `4`. -/
theorem exists_isCycle_completeBipartiteGraph_three_two_tight :
    (∃ (u : Fin 3 ⊕ Fin 2) (c : (completeBipartiteGraph (Fin 3) (Fin 2)).Walk u u),
      c.IsCycle ∧ c.length = 2 * min 2 (min (2 + 3 - 1) (2 * 2 - 2))) ∧
    (∀ (u : Fin 3 ⊕ Fin 2) (c : (completeBipartiteGraph (Fin 3) (Fin 2)).Walk u u),
      c.IsCycle → c.length = 4) := by
  classical
  obtain ⟨hbip, hcov, hcA, hcB, hdegA, hdegB, hmax⟩ := completeBipartiteGraph_fin_props 3 2
  obtain ⟨u, c, hc, _⟩ := hbip.exists_isCycle_two_mul_min_le_length hcov
    isVertexConnected_two_completeBipartiteGraph (by omega) hdegA hdegB
  have hall4 : ∀ (w : Fin 3 ⊕ Fin 2)
      (c' : (completeBipartiteGraph (Fin 3) (Fin 2)).Walk w w), c'.IsCycle → c'.length = 4 := by
    intro w c' hc'
    have h1 := (hbip.four_le_length_of_isCycle hc').2; have h2 := hmax w c' hc'; omega
  exact ⟨⟨u, c, hc, by rw [hall4 u c hc]; decide⟩, hall4⟩

/-- Tightness of `IsBipartiteWith.exists_isCycle_two_mul_min_le_length` in the `3 ≤ s` regime on
`completeBipartiteGraph (Fin 4) (Fin 3)` with `(#A, #B, s, t) = (4, 3, 3, 4)`: the theorem yields a
cycle of length `6 = 2 * min 3 (min (3 + 4 - 1) (2 * 3 - 2))`, and no simple cycle has length
strictly greater than `6`. -/
theorem exists_isCycle_completeBipartiteGraph_four_three_tight :
    (∃ (u : Fin 4 ⊕ Fin 3) (c : (completeBipartiteGraph (Fin 4) (Fin 3)).Walk u u),
      c.IsCycle ∧ c.length = 2 * min 3 (min (3 + 4 - 1) (2 * 3 - 2))) ∧
    (∀ (u : Fin 4 ⊕ Fin 3) (c : (completeBipartiteGraph (Fin 4) (Fin 3)).Walk u u),
      c.IsCycle → c.length ≤ 6) := by
  classical
  obtain ⟨hbip, hcov, hcA, hcB, hdegA, hdegB, hmax⟩ := completeBipartiteGraph_fin_props 4 3
  obtain ⟨u, c, hc, hlen⟩ := hbip.exists_isCycle_two_mul_min_le_length hcov
    isVertexConnected_two_completeBipartiteGraph (by omega) hdegA hdegB
  have hle6 := hmax u c hc
  rw [hcB] at hlen
  exact ⟨⟨u, c, hc, by omega⟩, hmax⟩

end TightnessWitnesses

end SimpleGraph
