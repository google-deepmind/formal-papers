/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-!
# Walk Edge Multiplicities and Hop-Constrained Weighted Distances

This module introduces undirected edge multiplicities along simple-graph walks and hop-constrained
weighted walk distances taking values in `WithTop ℝ`.

## Main declarations

- `SimpleGraph.Walk.edgeCount`: multiplicity of an undirected edge `e : Sym2 V` in `p.edges`.
- `SimpleGraph.Walk.IsPath.edgeCount_le_one`, `SimpleGraph.Walk.sum_edgeCount_eq_length`,
  `SimpleGraph.Walk.weight_eq_sum_edgeCount`: path multiplicity bound, total multiplicity sum, and
  edge-multiplicity expansion of `SimpleGraph.Walk.weight` on finite graphs.
- `SimpleGraph.Walk.le_sum_edgeCount_mul_of_mem_support`: triangle-inequality walk edge
  decomposition for subadditive vertex functionals `F : V → V → ℝ` along walks supported in a
  subset `S : Set V`.
- `SimpleGraph.hopWeightedDist`: infimum of `p.weight w` over walks `p : G.Walk u v` of length at
  most `h`, returning `⊤ : WithTop ℝ` when `G.edist u v > h`.
- `SimpleGraph.hopWeightedDist_ne_top_iff_edist`, `SimpleGraph.hopWeightedDist_triangle`,
  `SimpleGraph.coe_weightedDist_le_hopWeightedDist`,
  `SimpleGraph.exists_isPath_length_le_weight_eq_hopWeightedDist`: reachability characterization,
  hop-additive triangle inequality, comparison with `SimpleGraph.weightedDist`, and finite-graph
  path attainment.
- Concrete witnesses on `SimpleGraph.cycleGraph 4` and `completeGraph (Fin 3)` separating
  hop-constrained and unconstrained weighted distances and demonstrating `⊤` vs finite values.

## References

* Mohsen Ghaffari, Bernhard Haeupler, Goran Zuzic, *Hop-Constrained Oblivious Routing*,
  arXiv:2011.10446 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section WalkEdgeCount

variable {V : Type*}

/-- Multiplicity of an undirected edge `e : Sym2 V` along a walk `p : G.Walk u v`. -/
noncomputable def Walk.edgeCount {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (e : Sym2 V) :
    ℕ := by
  classical exact p.edges.count e

lemma Walk.edgeCount_def {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (e : Sym2 V) :
    p.edgeCount e = by classical exact p.edges.count e := rfl

private lemma Walk.edgeCount_eq_count [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (e : Sym2 V) : p.edgeCount e = p.edges.count e := by
  rw [Walk.edgeCount_def]
  convert rfl

@[simp, grind =]
lemma Walk.edgeCount_nil {G : SimpleGraph V} (u : V) (e : Sym2 V) :
    (Walk.nil : G.Walk u u).edgeCount e = 0 := by
  classical
  simp [Walk.edgeCount_def]

@[simp, grind =]
lemma Walk.edgeCount_cons [DecidableEq V] {G : SimpleGraph V} {u v z : V}
    (h : G.Adj u v) (p : G.Walk v z) (e : Sym2 V) :
    (Walk.cons h p).edgeCount e = p.edgeCount e + if s(u, v) = e then 1 else 0 := by
  simp [Walk.edgeCount_eq_count, Walk.edges_cons, List.count_cons]

@[simp, grind =]
lemma Walk.edgeCount_append {G : SimpleGraph V} {u v z : V}
    (p : G.Walk u v) (q : G.Walk v z) (e : Sym2 V) :
    (p.append q).edgeCount e = p.edgeCount e + q.edgeCount e := by
  classical
  simp [Walk.edgeCount_def, Walk.edges_append, List.count_append]

@[simp, grind =]
lemma Walk.edgeCount_concat [DecidableEq V] {G : SimpleGraph V} {u v z : V}
    (p : G.Walk u v) (h : G.Adj v z) (e : Sym2 V) :
    (p.concat h).edgeCount e = p.edgeCount e + if s(v, z) = e then 1 else 0 := by
  rw [Walk.concat_eq_append, Walk.edgeCount_append, Walk.edgeCount_cons, Walk.edgeCount_nil,
    zero_add]

@[simp]
lemma Walk.edgeCount_reverse {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (e : Sym2 V) :
    p.reverse.edgeCount e = p.edgeCount e := by
  classical
  simp [Walk.edgeCount_def, Walk.edges_reverse, List.count_reverse]

/-- Removing cycles via `SimpleGraph.Walk.bypass` does not increase any edge multiplicity. -/
theorem Walk.edgeCount_bypass_le [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (e : Sym2 V) : p.bypass.edgeCount e ≤ p.edgeCount e := by
  rw [Walk.edgeCount_eq_count, Walk.edgeCount_eq_count]
  exact p.edges_bypass_sublist_edges.count_le e

/-- Non-edges of `G` have edge multiplicity `0` along every walk in `G`. -/
theorem Walk.edgeCount_eq_zero_of_notMem_edgeSet {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {e : Sym2 V} (he : e ∉ G.edgeSet) : p.edgeCount e = 0 := by
  classical
  rw [Walk.edgeCount_eq_count, List.count_eq_zero]
  exact fun hmem ↦ he (p.edges_subset_edgeSet hmem)

/-- Every simple path visits each undirected edge at most once. -/
theorem Walk.IsPath.edgeCount_le_one {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (e : Sym2 V) : p.edgeCount e ≤ 1 := by
  classical
  rw [Walk.edgeCount_eq_count]
  exact hp.isTrail.count_edges_le_one e

/-- On a finite graph, the sum of edge multiplicities of a walk over `G.edgeFinset` equals the
walk length. -/
theorem Walk.sum_edgeCount_eq_length [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (p : G.Walk u v) :
    ∑ e ∈ G.edgeFinset, p.edgeCount e = p.length := by
  classical
  induction p with
  | nil => simp
  | @cons u w v hadj q ih =>
    have hmem : s(u, w) ∈ G.edgeFinset := mem_edgeFinset.mpr hadj
    simp only [Walk.edgeCount_cons, Finset.sum_add_distrib, ih, Walk.length_cons,
      Finset.sum_ite_eq, hmem, ↓reduceIte]

/-- On a finite graph, if an edge weight `w : V → V → ℝ` factors through an undirected edge function
`g : Sym2 V → ℝ` along edges of `G`, then `p.weight w` equals
`∑ e ∈ G.edgeFinset, p.edgeCount e * g e`. -/
theorem Walk.weight_eq_sum_edgeCount [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {g : Sym2 V → ℝ} (hwg : ∀ ⦃x y : V⦄, G.Adj x y → w x y = g s(x, y))
    {u v : V} (p : G.Walk u v) :
    p.weight w = ∑ e ∈ G.edgeFinset, (p.edgeCount e : ℝ) * g e := by
  classical
  induction p with
  | nil => simp
  | @cons u x v hadj q ih =>
    have hmem : s(u, x) ∈ G.edgeFinset := mem_edgeFinset.mpr hadj
    rw [Walk.weight_cons, hwg hadj, ih]
    simp only [Walk.edgeCount_cons, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, hmem,
      ↓reduceIte, add_comm]

private lemma Walk.le_weight_of_mem_support {G : SimpleGraph V} {S : Set V} {F : V → V → ℝ}
    {w : V → V → ℝ} (h_self : ∀ a ∈ S, F a a ≤ 0)
    (h_tri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, F a c ≤ F a b + F b c)
    (h_adj : ∀ ⦃a b : V⦄, G.Adj a b → a ∈ S → b ∈ S → F a b ≤ w a b)
    {u v : V} (p : G.Walk u v) (hp : ∀ x ∈ p.support, x ∈ S) :
    F u v ≤ p.weight w := by
  induction p with
  | nil =>
    rw [Walk.weight_nil]
    exact h_self _ (hp _ (Walk.start_mem_support _))
  | @cons u x v hadj q ih =>
    have hu : u ∈ S := hp u (Walk.start_mem_support _)
    have hx : x ∈ S := hp x (by simp)
    have hv : v ∈ S := hp v (by simp)
    have hq : ∀ y ∈ q.support, y ∈ S := fun y hy ↦ hp y (by simp [hy])
    have htri := h_tri u hu x hx v hv
    have hadj_le := h_adj hadj hu hx
    have hq_le := ih hq
    rw [Walk.weight_cons]
    linarith

/-- **Triangle-inequality walk edge decomposition**: if `F : V → V → ℝ` satisfies `F a a ≤ 0` and
the triangle inequality `F a c ≤ F a b + F b c` on `S : Set V`, and `F a b ≤ g s(a, b)` on edges
of `G` with endpoints in `S`, then any walk `p : G.Walk u v` whose support lies in `S` satisfies
`F u v ≤ ∑ e ∈ G.edgeFinset, (p.edgeCount e : ℝ) * g e`. -/
theorem Walk.le_sum_edgeCount_mul_of_mem_support [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} {F : V → V → ℝ} {g : Sym2 V → ℝ}
    (h_self : ∀ a ∈ S, F a a ≤ 0)
    (h_tri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, F a c ≤ F a b + F b c)
    (h_adj : ∀ ⦃a b : V⦄, G.Adj a b → a ∈ S → b ∈ S → F a b ≤ g s(a, b))
    {u v : V} (p : G.Walk u v) (hp : ∀ x ∈ p.support, x ∈ S) :
    F u v ≤ ∑ e ∈ G.edgeFinset, (p.edgeCount e : ℝ) * g e := by
  have h1 := Walk.le_weight_of_mem_support (w := fun a b ↦ g s(a, b)) h_self h_tri h_adj p hp
  have h2 := p.weight_eq_sum_edgeCount (w := fun a b ↦ g s(a, b)) (g := g) fun _ _ _ ↦ rfl
  exact h1.trans_eq h2

end WalkEdgeCount

section HopWeightedDist

variable {V : Type*}

/-- Hop-constrained weighted walk distance between `u` and `v` in `G` with hop budget `h : ℕ`:
the infimum of `p.weight w` over walks `p : G.Walk u v` of length at most `h`, or `⊤ : WithTop ℝ`
when no such walk exists. -/
noncomputable def hopWeightedDist (G : SimpleGraph V) (w : V → V → ℝ) (h : ℕ) (u v : V) :
    WithTop ℝ := by
  classical
  exact if ∃ p : G.Walk u v, p.length ≤ h then
    ↑(sInf {r : ℝ | ∃ p : G.Walk u v, p.length ≤ h ∧ p.weight w = r})
  else ⊤

lemma hopWeightedDist_def (G : SimpleGraph V) (w : V → V → ℝ) (h : ℕ) (u v : V) :
    G.hopWeightedDist w h u v = by
      classical
      exact if ∃ p : G.Walk u v, p.length ≤ h then
        ↑(sInf {r : ℝ | ∃ p : G.Walk u v, p.length ≤ h ∧ p.weight w = r})
      else ⊤ := rfl

/-- `G.hopWeightedDist w h u v = ⊤` if and only if no walk from `u` to `v` has length `≤ h`. -/
theorem hopWeightedDist_eq_top_iff (G : SimpleGraph V) (w : V → V → ℝ) (h : ℕ) (u v : V) :
    G.hopWeightedDist w h u v = ⊤ ↔ ¬ ∃ p : G.Walk u v, p.length ≤ h := by
  classical
  rw [hopWeightedDist_def]
  split_ifs with hex <;> simp [hex]

/-- `G.hopWeightedDist w h u v ≠ ⊤` if and only if `G.edist u v ≤ h`. -/
theorem hopWeightedDist_ne_top_iff_edist (G : SimpleGraph V) (w : V → V → ℝ) (h : ℕ) (u v : V) :
    G.hopWeightedDist w h u v ≠ ⊤ ↔ G.edist u v ≤ h := by
  rw [ne_eq, hopWeightedDist_eq_top_iff, not_not]
  constructor
  · rintro ⟨p, hp⟩
    exact p.edist_le.trans (Nat.cast_le.mpr hp)
  · intro hed
    have hne : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top h) hed
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
    refine ⟨p, Nat.cast_le.mp (hp.symm ▸ hed)⟩

/-- `G.hopWeightedDist w h u v = ⊤` if and only if `(h : ℕ∞) < G.edist u v`. -/
theorem hopWeightedDist_eq_top_iff_lt_edist (G : SimpleGraph V) (w : V → V → ℝ) (h : ℕ)
    (u v : V) : G.hopWeightedDist w h u v = ⊤ ↔ (h : ℕ∞) < G.edist u v := by
  rw [← not_iff_not, ← ne_eq, hopWeightedDist_ne_top_iff_edist, not_lt]

/-- With `0` hops allowed, `hopWeightedDist` vanishes when the endpoints coincide. -/
theorem hopWeightedDist_zero_of_eq (G : SimpleGraph V) (w : V → V → ℝ) {u v : V} (h : u = v) :
    G.hopWeightedDist w 0 u v = 0 := by
  subst h
  classical
  have hex : ∃ p : G.Walk u u, p.length ≤ 0 := ⟨Walk.nil, le_rfl⟩
  simp only [hopWeightedDist_def, hex, ↓reduceIte]
  have hs : {r : ℝ | ∃ p : G.Walk u u, p.length ≤ 0 ∧ p.weight w = r} = {0} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.le_zero]
    constructor
    · rintro ⟨p, hp, rfl⟩
      cases p with
      | nil => exact Walk.weight_nil w u
      | cons _ _ => simp at hp
    · rintro rfl
      exact ⟨Walk.nil, rfl, Walk.weight_nil w u⟩
  rw [hs, csInf_singleton, WithTop.coe_zero]

/-- With `0` hops allowed, `hopWeightedDist` equals `⊤` between distinct vertices. -/
theorem hopWeightedDist_zero_of_ne (G : SimpleGraph V) (w : V → V → ℝ) {u v : V} (h : u ≠ v) :
    G.hopWeightedDist w 0 u v = ⊤ := by
  rw [hopWeightedDist_eq_top_iff]
  rintro ⟨p, hp⟩
  exact h (Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hp))

private lemma bddBelow_hopWalkWeight_set {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (h : ℕ) (u v : V) :
    BddBelow {r : ℝ | ∃ p : G.Walk u v, p.length ≤ h ∧ p.weight w = r} :=
  ⟨0, by rintro _ ⟨p, _, rfl⟩; exact p.weight_nonneg hw⟩

/-- Hop-constrained weighted walk distance is nonnegative under nonnegative edge weights. -/
theorem hopWeightedDist_nonneg {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (h : ℕ) (u v : V) :
    0 ≤ G.hopWeightedDist w h u v := by
  classical
  rw [hopWeightedDist_def]
  split_ifs with hex
  · exact WithTop.coe_nonneg.mpr (Real.sInf_nonneg fun _ ⟨p, _, hp⟩ ↦ hp ▸ p.weight_nonneg hw)
  · exact le_top

/-- The hop-constrained weighted distance is at most the weight of any walk respecting the hop
bound, under nonnegative edge weights. -/
theorem hopWeightedDist_le_weight {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {h : ℕ} {u v : V}
    (p : G.Walk u v) (hp : p.length ≤ h) :
    G.hopWeightedDist w h u v ≤ ↑(p.weight w) := by
  classical
  have hex : ∃ q : G.Walk u v, q.length ≤ h := ⟨p, hp⟩
  simp only [hopWeightedDist_def, hex, ↓reduceIte, WithTop.coe_le_coe]
  exact csInf_le (bddBelow_hopWalkWeight_set hw h u v) ⟨p, hp, rfl⟩

/-- Under nonnegative edge weights, `hopWeightedDist` from a vertex to itself is `0`. -/
@[simp, grind =]
theorem hopWeightedDist_self {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (h : ℕ) (u : V) :
    G.hopWeightedDist w h u u = 0 :=
  le_antisymm
    ((hopWeightedDist_le_weight hw (Walk.nil : G.Walk u u) (Nat.zero_le h)).trans_eq
      (by rw [Walk.weight_nil, WithTop.coe_zero]))
    (hopWeightedDist_nonneg hw h u u)

/-- Under nonnegative edge weights, increasing the hop bound does not increase `hopWeightedDist`. -/
theorem hopWeightedDist_anti_hop {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) (u v : V) :
    G.hopWeightedDist w h₂ u v ≤ G.hopWeightedDist w h₁ u v := by
  classical
  rw [hopWeightedDist_def, hopWeightedDist_def]
  split_ifs with hex₂ hex₁ hex₁
  · rw [WithTop.coe_le_coe]
    obtain ⟨p, hp⟩ := hex₁
    exact csInf_le_csInf (bddBelow_hopWalkWeight_set hw h₂ u v) ⟨p.weight w, p, hp, rfl⟩
      fun _ ⟨q, hq, hr⟩ ↦ ⟨q, hq.trans hle, hr⟩
  · exact le_top
  · obtain ⟨p, hp⟩ := hex₁
    exact absurd ⟨p, hp.trans hle⟩ hex₂
  · exact le_rfl

/-- Unconstrained `SimpleGraph.weightedDist` is bounded above by every hop-constrained
`SimpleGraph.hopWeightedDist` under nonnegative edge weights. -/
theorem coe_weightedDist_le_hopWeightedDist {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (h : ℕ) (u v : V) :
    (G.weightedDist w u v : WithTop ℝ) ≤ G.hopWeightedDist w h u v := by
  classical
  rw [hopWeightedDist_def]
  split_ifs with hex
  · rw [WithTop.coe_le_coe]
    obtain ⟨p, hp⟩ := hex
    refine le_csInf ⟨p.weight w, p, hp, rfl⟩ ?_
    rintro _ ⟨q, _, rfl⟩
    exact weightedDist_le_weight hw q
  · exact le_top

/-- Across a single edge `G.Adj u v`, the `1`-hop weighted distance equals `↑(w u v)`. -/
theorem hopWeightedDist_eq_coe_of_adj_one {G : SimpleGraph V} (w : V → V → ℝ) {u v : V}
    (huv : G.Adj u v) : G.hopWeightedDist w 1 u v = ↑(w u v) := by
  classical
  have hex : ∃ p : G.Walk u v, p.length ≤ 1 := ⟨huv.toWalk, huv.length_toWalk.le⟩
  simp only [hopWeightedDist_def, hex, ↓reduceIte]
  have hs : {r : ℝ | ∃ p : G.Walk u v, p.length ≤ 1 ∧ p.weight w = r} = {w u v} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [Walk.eq_of_length_le_one hp huv.length_toWalk.le]
      simp [Adj.toWalk]
    · rintro rfl
      exact ⟨huv.toWalk, huv.length_toWalk.le, by simp [Adj.toWalk]⟩
  rw [hs, csInf_singleton]

/-- Hop-constrained weighted distance is symmetric when the edge weight `w` is symmetric. -/
theorem hopWeightedDist_symm {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ x y, w x y = w y x) (h : ℕ) (u v : V) :
    G.hopWeightedDist w h u v = G.hopWeightedDist w h v u := by
  classical
  rw [hopWeightedDist_def, hopWeightedDist_def]
  have hex : (∃ p : G.Walk u v, p.length ≤ h) ↔ ∃ q : G.Walk v u, q.length ≤ h :=
    ⟨fun ⟨p, hp⟩ ↦ ⟨p.reverse, by simpa using hp⟩,
      fun ⟨q, hq⟩ ↦ ⟨q.reverse, by simpa using hq⟩⟩
  have hset : {r : ℝ | ∃ p : G.Walk u v, p.length ≤ h ∧ p.weight w = r} =
      {r : ℝ | ∃ q : G.Walk v u, q.length ≤ h ∧ q.weight w = r} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨p, hp, hr⟩ ↦ ⟨p.reverse, by simpa using hp, hr ▸ p.weight_reverse hw⟩,
      fun ⟨q, hq, hr⟩ ↦ ⟨q.reverse, by simpa using hq, hr ▸ q.weight_reverse hw⟩⟩
  split_ifs with h1 h2 h2
  · rw [hset]
  · exact absurd (hex.mp h1) h2
  · exact absurd (hex.mpr h2) h1
  · rfl

/-- Hop-additive triangle inequality for `SimpleGraph.hopWeightedDist` under nonnegative edge
weights:
`G.hopWeightedDist w (h₁ + h₂) u z ≤ G.hopWeightedDist w h₁ u v + G.hopWeightedDist w h₂ v z`. -/
theorem hopWeightedDist_triangle {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (h₁ h₂ : ℕ) (u v z : V) :
    G.hopWeightedDist w (h₁ + h₂) u z ≤
      G.hopWeightedDist w h₁ u v + G.hopWeightedDist w h₂ v z := by
  classical
  by_cases huv : ∃ p : G.Walk u v, p.length ≤ h₁
  · by_cases hvz : ∃ q : G.Walk v z, q.length ≤ h₂
    · obtain ⟨p₀, hp₀⟩ := huv
      obtain ⟨q₀, hq₀⟩ := hvz
      have huz : ∃ r : G.Walk u z, r.length ≤ h₁ + h₂ :=
        ⟨p₀.append q₀, by rw [Walk.length_append]; exact Nat.add_le_add hp₀ hq₀⟩
      have hex₁ : ∃ p : G.Walk u v, p.length ≤ h₁ := ⟨p₀, hp₀⟩
      have hex₂ : ∃ q : G.Walk v z, q.length ≤ h₂ := ⟨q₀, hq₀⟩
      simp only [hopWeightedDist_def, huz, hex₁, hex₂, ↓reduceIte, ← WithTop.coe_add,
        WithTop.coe_le_coe]
      set S₁ := {r : ℝ | ∃ p : G.Walk u v, p.length ≤ h₁ ∧ p.weight w = r}
      set S₂ := {r : ℝ | ∃ q : G.Walk v z, q.length ≤ h₂ ∧ q.weight w = r}
      set S₃ := {r : ℝ | ∃ r' : G.Walk u z, r'.length ≤ h₁ + h₂ ∧ r'.weight w = r}
      have hstep1 : ∀ p : G.Walk u v, p.length ≤ h₁ → sInf S₃ - p.weight w ≤ sInf S₂ := by
        intro p hp
        refine le_csInf ⟨q₀.weight w, q₀, hq₀, rfl⟩ ?_
        rintro _ ⟨q, hq, rfl⟩
        have hle : sInf S₃ ≤ (p.append q).weight w :=
          csInf_le (bddBelow_hopWalkWeight_set hw (h₁ + h₂) u z)
            ⟨p.append q, by rw [Walk.length_append]; exact Nat.add_le_add hp hq, rfl⟩
        rw [Walk.weight_append] at hle
        linarith
      have hstep2 : sInf S₃ - sInf S₂ ≤ sInf S₁ := by
        refine le_csInf ⟨p₀.weight w, p₀, hp₀, rfl⟩ ?_
        rintro _ ⟨p, hp, rfl⟩
        linarith [hstep1 p hp]
      linarith
    · rw [(hopWeightedDist_eq_top_iff G w h₂ v z).mpr hvz, WithTop.add_top]
      exact le_top
  · rw [(hopWeightedDist_eq_top_iff G w h₁ u v).mpr huv, WithTop.top_add]
    exact le_top

/-- **Finite-Graph Hop-Constrained Geodesic Attainment**: on a finite graph with nonnegative edge
weights, whenever `u` and `v` are connected by a walk of length at most `h`, the infimum
`G.hopWeightedDist w h u v` is attained by a simple path `p : G.Walk u v` of length at most `h`. -/
theorem exists_isPath_length_le_weight_eq_hopWeightedDist {G : SimpleGraph V} [Finite V]
    {w : V → V → ℝ} (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {h : ℕ} {u v : V}
    (hex : ∃ p : G.Walk u v, p.length ≤ h) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length ≤ h ∧ G.hopWeightedDist w h u v = ↑(p.weight w) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨p₀, hp₀⟩ := hex
  let P : Set (G.Walk u v) := {p : G.Walk u v | p.IsPath ∧ p.length ≤ h}
  have hp₀_byp : p₀.bypass ∈ P :=
    ⟨p₀.bypass_isPath, (Walk.length_bypass_le_length p₀).trans hp₀⟩
  have hP_fin : P.Finite := by
    refine (Set.finite_range (Subtype.val : G.Path u v → G.Walk u v)).subset ?_
    rintro p ⟨hp_path, _⟩
    exact ⟨⟨p, hp_path⟩, rfl⟩
  let W_fin : Finset ℝ := (hP_fin.image (Walk.weight w)).toFinset
  have hW_ne : W_fin.Nonempty :=
    ⟨p₀.bypass.weight w, (hP_fin.image _).mem_toFinset.mpr ⟨p₀.bypass, hp₀_byp, rfl⟩⟩
  obtain ⟨p_min, hp_min, hp_min_eq⟩ :=
    (hP_fin.image (Walk.weight w)).mem_toFinset.mp (W_fin.min'_mem hW_ne)
  refine ⟨p_min, hp_min.1, hp_min.2, ?_⟩
  have hex' : ∃ p : G.Walk u v, p.length ≤ h := ⟨p₀, hp₀⟩
  simp only [hopWeightedDist_def, hex', ↓reduceIte]
  congr 1
  refine le_antisymm
    (csInf_le (bddBelow_hopWalkWeight_set hw h u v) ⟨p_min, hp_min.2, rfl⟩) ?_
  refine le_csInf ⟨p₀.bypass.weight w, p₀.bypass, hp₀_byp.2, rfl⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  have hq_byp : q.bypass ∈ P :=
    ⟨q.bypass_isPath, (Walk.length_bypass_le_length q).trans hq⟩
  have hmem : q.bypass.weight w ∈ W_fin :=
    (hP_fin.image _).mem_toFinset.mpr ⟨q.bypass, hq_byp, rfl⟩
  have hmin : p_min.weight w ≤ q.bypass.weight w :=
    hp_min_eq ▸ W_fin.min'_le _ hmem
  exact hmin.trans (q.weight_bypass_le hw)

end HopWeightedDist

section Witnesses

private lemma walk_weight_const_one {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.weight (fun _ _ ↦ (1 : ℝ)) = (p.length : ℝ) := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih, add_comm]

/-- Negative reachability witness on the `4`-cycle `cycleGraph 4`: antipodal vertices `0` and `2`
have no walk of length at most `1`, so `hopWeightedDist` at `h = 1` equals `⊤`. -/
theorem hopWeightedDist_cycleGraph_four_one_eq_top :
    (cycleGraph 4).hopWeightedDist (fun _ _ ↦ (1 : ℝ)) 1 0 2 = ⊤ := by
  rw [hopWeightedDist_eq_top_iff]
  rintro ⟨p, hp⟩
  have hnadj : ¬ (cycleGraph 4).Adj 0 2 := by decide
  cases p with
  | @cons _ w _ hadj q =>
    cases q with
    | nil => exact hnadj hadj
    | cons _ _ => simp at hp

/-- Positive reachability witness on the `4`-cycle `cycleGraph 4`: antipodal vertices `0` and `2`
become finitely reachable at `h = 2` with exact `2`-hop distance `2`. -/
theorem hopWeightedDist_cycleGraph_four_two_eq :
    (cycleGraph 4).hopWeightedDist (fun _ _ ↦ (1 : ℝ)) 2 0 2 = ((2 : ℝ) : WithTop ℝ) := by
  have h01 : (cycleGraph 4).Adj 0 1 := by decide
  have h12 : (cycleGraph 4).Adj 1 2 := by decide
  let p₂ : (cycleGraph 4).Walk 0 2 := Walk.cons h01 (Walk.cons h12 Walk.nil)
  have hw : ∀ ⦃x y : Fin 4⦄, (cycleGraph 4).Adj x y → (0 : ℝ) ≤ 1 := fun _ _ _ ↦ zero_le_one
  refine le_antisymm ?_ ?_
  · refine (hopWeightedDist_le_weight hw p₂ le_rfl).trans_eq ?_
    simp only [p₂, Walk.weight_cons, Walk.weight_nil, add_zero]
    norm_num
  · classical
    have hex : ∃ q : (cycleGraph 4).Walk 0 2, q.length ≤ 2 := ⟨p₂, le_rfl⟩
    simp only [hopWeightedDist_def, hex, ↓reduceIte, WithTop.coe_le_coe]
    refine le_csInf ⟨(p₂.length : ℝ), p₂, le_rfl, walk_weight_const_one p₂⟩ ?_
    rintro _ ⟨q, _, rfl⟩
    rw [walk_weight_const_one]
    norm_cast
    have hnadj : ¬ (cycleGraph 4).Adj 0 2 := by decide
    cases q with
    | cons hadj q' =>
      cases q' with
      | nil => exact absurd hadj hnadj
      | cons _ _ => simp

private lemma completeGraph_three_weight_nonneg :
    ∀ ⦃x y : Fin 3⦄, (completeGraph (Fin 3)).Adj x y →
      (0 : ℝ) ≤ if s(x, y) = s((0 : Fin 3), 1) then 5 else 1 := by
  intro x y _
  split_ifs <;> norm_num

private lemma two_le_completeGraph_three_walk_weight (p : (completeGraph (Fin 3)).Walk 0 1) :
    (2 : ℝ) ≤ p.weight (fun x y : Fin 3 ↦ if s(x, y) = s((0 : Fin 3), 1) then (5 : ℝ) else 1) := by
  cases p with
  | @cons _ a _ _ q =>
    cases q with
    | nil =>
      simp only [Walk.weight_cons, Walk.weight_nil, add_zero, ↓reduceIte]
      norm_num
    | @cons _ b _ _ q' =>
      have h1 : (1 : ℝ) ≤
          if s((0 : Fin 3), a) = s((0 : Fin 3), 1) then (5 : ℝ) else 1 := by
        split_ifs <;> norm_num
      have h2 : (1 : ℝ) ≤
          if s(a, b) = s((0 : Fin 3), 1) then (5 : ℝ) else 1 := by
        split_ifs <;> norm_num
      have hq : (0 : ℝ) ≤ q'.weight
          (fun x y : Fin 3 ↦ if s(x, y) = s((0 : Fin 3), 1) then (5 : ℝ) else 1) :=
        q'.weight_nonneg completeGraph_three_weight_nonneg
      rw [Walk.weight_cons, Walk.weight_cons]
      linarith

/-- Exact `1`-hop distance on the weighted triangle `completeGraph (Fin 3)` with edge `s(0, 1)` of
weight `5` and the remaining two edges of weight `1`: `hopWeightedDist` at `h = 1` equals `5`. -/
theorem hopWeightedDist_completeGraph_three_one_eq :
    (completeGraph (Fin 3)).hopWeightedDist
      (fun x y : Fin 3 ↦ if s(x, y) = s((0 : Fin 3), 1) then (5 : ℝ) else 1) 1 0 1 =
      ((5 : ℝ) : WithTop ℝ) := by
  have hadj : (completeGraph (Fin 3)).Adj 0 1 := by decide
  simpa using hopWeightedDist_eq_coe_of_adj_one
    (fun x y : Fin 3 ↦ if s(x, y) = s((0 : Fin 3), 1) then (5 : ℝ) else 1) hadj

/-- Exact `2`-hop distance on the weighted triangle `completeGraph (Fin 3)`: detouring through
vertex `2` drops the `2`-hop distance between `0` and `1` to `2`. -/
theorem hopWeightedDist_completeGraph_three_two_eq :
    (completeGraph (Fin 3)).hopWeightedDist
      (fun x y : Fin 3 ↦ if s(x, y) = s((0 : Fin 3), 1) then (5 : ℝ) else 1) 2 0 1 =
      ((2 : ℝ) : WithTop ℝ) := by
  let w₃ : Fin 3 → Fin 3 → ℝ := fun x y ↦ if s(x, y) = s((0 : Fin 3), 1) then 5 else 1
  have h02 : (completeGraph (Fin 3)).Adj 0 2 := by decide
  have h21 : (completeGraph (Fin 3)).Adj 2 1 := by decide
  let p₂ : (completeGraph (Fin 3)).Walk 0 1 := Walk.cons h02 (Walk.cons h21 Walk.nil)
  have hp₂_wt : p₂.weight w₃ = 2 := by
    simp [p₂, w₃]
    norm_num
  refine le_antisymm ?_ ?_
  · exact (hopWeightedDist_le_weight completeGraph_three_weight_nonneg p₂ le_rfl).trans_eq
      (by rw [hp₂_wt])
  · classical
    have hex : ∃ q : (completeGraph (Fin 3)).Walk 0 1, q.length ≤ 2 := ⟨p₂, le_rfl⟩
    simp only [hopWeightedDist_def, hex, ↓reduceIte, WithTop.coe_le_coe]
    refine le_csInf ⟨p₂.weight w₃, p₂, le_rfl, rfl⟩ ?_
    rintro _ ⟨q, _, rfl⟩
    exact two_le_completeGraph_three_walk_weight q

/-- Strict separation between unconstrained `weightedDist` and `1`-hop `hopWeightedDist` on the
weighted triangle `completeGraph (Fin 3)`. -/
theorem weightedDist_completeGraph_three_lt_hopWeightedDist :
    ((completeGraph (Fin 3)).weightedDist
      (fun x y : Fin 3 ↦ if s(x, y) = s((0 : Fin 3), 1) then (5 : ℝ) else 1) 0 1 : WithTop ℝ) <
      (completeGraph (Fin 3)).hopWeightedDist
        (fun x y : Fin 3 ↦ if s(x, y) = s((0 : Fin 3), 1) then (5 : ℝ) else 1) 1 0 1 := by
  let w₃ : Fin 3 → Fin 3 → ℝ := fun x y ↦ if s(x, y) = s((0 : Fin 3), 1) then 5 else 1
  have h02 : (completeGraph (Fin 3)).Adj 0 2 := by decide
  have h21 : (completeGraph (Fin 3)).Adj 2 1 := by decide
  let p₂ : (completeGraph (Fin 3)).Walk 0 1 := Walk.cons h02 (Walk.cons h21 Walk.nil)
  have hp₂_wt : p₂.weight w₃ = 2 := by
    simp [p₂, w₃]
    norm_num
  have hwd : (completeGraph (Fin 3)).weightedDist w₃ 0 1 ≤ 2 :=
    (weightedDist_le_weight completeGraph_three_weight_nonneg p₂).trans_eq hp₂_wt
  rw [hopWeightedDist_completeGraph_three_one_eq, WithTop.coe_lt_coe]
  linarith

end Witnesses

end SimpleGraph
