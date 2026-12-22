/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases

/-!
# Graphs of Metric Dimension Two and Resolving Pairs

This module formalizes, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), the Khuller--Raghavachari--Rosenfeld structural characterization of two-element
metric generators (resolving pairs `{s, t}`) and two-element metric bases in connected simple
graphs:

1. **Injectivity of the distance-pair map**:
   `PaperLib.SimpleGraph.Connected.isMetricGenerator_pair_iff_injective` shows that on a connected
   graph `G`, `{s, t}` is a metric generator if and only if `x ↦ (G.dist s x, G.dist t x)` is
   injective.
2. **Endpoint degree bound**:
   `PaperLib.SimpleGraph.Connected.degree_le_three_of_isMetricGenerator_pair` proves
   `G.degree s ≤ 3 ∧ G.degree t ≤ 3` whenever `{s, t}` is a metric generator of a connected graph
   `G` (with finite neighbor sets at `s` and `t`).
3. **Unique shortest walk and path**:
   `PaperLib.SimpleGraph.Connected.existsUnique_walk_length_eq_dist_of_isMetricGenerator_pair` and
   `PaperLib.SimpleGraph.Connected.existsUnique_path_length_eq_dist_of_isMetricGenerator_pair`
   establish uniqueness of the shortest `(s, t)`-walk and shortest `(s, t)`-path.
4. **Internal vertex degree bound**:
   `PaperLib.SimpleGraph.Connected.degree_le_five_of_mem_support_of_isMetricGenerator_pair` proves
   `G.degree v ≤ 5` for every internal vertex `v` (`v ≠ s`, `v ≠ t`) on a shortest `(s, t)`-walk,
   together with the geodesic-interval corollaries
   `PaperLib.SimpleGraph.Connected.mem_support_of_dist_add_dist_eq_of_isMetricGenerator_pair` and
   `PaperLib.SimpleGraph.Connected.degree_le_five_of_dist_add_dist_eq_of_isMetricGenerator_pair`.
5. **Bundled characterizations and concrete sharpness evaluations**:
   `PaperLib.SimpleGraph.Connected.isMetricGenerator_pair_spec`,
   `PaperLib.SimpleGraph.Connected.isMetricBasis_pair_spec`, and explicit positive and negative
   evaluations on `cycleGraph 4`, `cycleGraph 5`, and `completeGraph (Fin 5)`.

## Main results

* `PaperLib.SimpleGraph.Connected.isMetricGenerator_pair_iff_injective`: injectivity
  characterization of two-element metric generators on connected graphs.
* `PaperLib.SimpleGraph.Connected.degree_le_three_of_isMetricGenerator_pair`: degree bound `≤ 3`
  on the landmarks `s` and `t`.
* `PaperLib.SimpleGraph.Connected.existsUnique_walk_length_eq_dist_of_isMetricGenerator_pair`,
  `PaperLib.SimpleGraph.Connected.existsUnique_path_length_eq_dist_of_isMetricGenerator_pair`:
  uniqueness of the shortest `(s, t)`-walk and `(s, t)`-path.
* `PaperLib.SimpleGraph.Connected.degree_le_five_of_mem_support_of_isMetricGenerator_pair`,
  `PaperLib.SimpleGraph.Connected.mem_support_of_dist_add_dist_eq_of_isMetricGenerator_pair`,
  `PaperLib.SimpleGraph.Connected.degree_le_five_of_dist_add_dist_eq_of_isMetricGenerator_pair`:
  internal-vertex degree bound `≤ 5` on the unique shortest walk and geodesic interval.
* `PaperLib.SimpleGraph.Connected.isMetricGenerator_pair_spec`,
  `PaperLib.SimpleGraph.Connected.isMetricBasis_pair_spec`: bundled
  Khuller--Raghavachari--Rosenfeld characterizations for two-element metric generators and metric
  bases.
* `PaperLib.SimpleGraph.isMetricGenerator_cycleGraph_four_zero_one`,
  `PaperLib.SimpleGraph.metricDim_cycleGraph_four`,
  `PaperLib.SimpleGraph.isMetricBasis_cycleGraph_four_zero_one`,
  `PaperLib.SimpleGraph.not_isMetricGenerator_cycleGraph_four_zero_two`,
  `PaperLib.SimpleGraph.isMetricGenerator_cycleGraph_five_zero_two`,
  `PaperLib.SimpleGraph.not_isMetricGenerator_completeGraph_fin_five_pair`: positive and negative
  evaluations on `cycleGraph 4`, `cycleGraph 5`, and `completeGraph (Fin 5)`.

## References

* S. Khuller, B. Raghavachari, and A. Rosenfeld, *Landmarks in graphs*, Discrete Applied
  Mathematics **70** (1996), no. 3, 217–229, `doi:10.1016/0166-218x(95)00106-2`.
* G. Chartrand, L. Eroh, M. A. Johnson, and O. R. Oellermann, *Resolvability in graphs and the
  metric dimension of a graph*, Discrete Applied Mathematics **105** (2000), no. 1–3, 99–113,
  `doi:10.1016/s0166-218x(00)00198-0`.
* G. Chartrand, L. Lesniak, and P. Zhang, *Graphs & Digraphs*, 6th ed., Chapman and Hall/CRC,
  2015, `doi:10.1201/b19731`.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics **244**,
  Springer, 2007, `doi:10.1007/978-1-84628-970-5`.
* S. Prabhu, D. Sagaya Rani Jeba, Paul Manuel, Akbar Davoodi, *Metric Dimension of Villarceau
  Grids*, arXiv:2410.08662 (2024) (source licensed under CC BY 4.0).

## Tags

simple graph, metric dimension, resolving pair, metric basis, shortest path, degree bound
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Distance-Pair Injectivity and Endpoint Degree Bound -/

section KhullerCharacterization

variable {V : Type*} {G : SimpleGraph V}

/-- In a connected simple graph, a pair `{s, t}` is a metric generator if and only if the
distance-pair map `x ↦ (G.dist s x, G.dist t x)` is injective. -/
theorem Connected.isMetricGenerator_pair_iff_injective (hconn : G.Connected) (s t : V) :
    G.IsMetricGenerator ({s, t} : Set V) ↔
      Function.Injective fun x : V ↦ (G.dist s x, G.dist t x) := by
  rw [hconn.isMetricGenerator_iff_dist]
  refine ⟨fun h x y hxy ↦ by_contra fun hne ↦ ?_, fun hinj x y hne ↦ ?_⟩
  · obtain ⟨v, hv, hdiff⟩ := h hne
    rcases hv with rfl | rfl
    · exact hdiff (Prod.ext_iff.mp hxy).1
    · exact hdiff (Prod.ext_iff.mp hxy).2
  · by_contra hnot
    push Not at hnot
    exact hne (hinj (Prod.ext (hnot s (by simp)) (hnot t (by simp))))

private lemma Connected.degree_le_three_left (hconn : G.Connected) {s t : V}
    (hgen : G.IsMetricGenerator ({s, t} : Set V)) [Fintype (G.neighborSet s)] :
    G.degree s ≤ 3 := by
  by_contra hlt
  have hdeg : 4 ≤ (G.neighborFinset s).card := by
    rw [card_neighborFinset_eq_degree]
    omega
  let target : Finset ℕ := {G.dist t s - 1, G.dist t s, G.dist t s + 1}
  have htarget_card : target.card ≤ 3 := by
    calc target.card
        ≤ ({G.dist t s, G.dist t s + 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({G.dist t s + 1} : Finset ℕ).card + 1) + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 3 := by simp
  have hlt_card : target.card < (G.neighborFinset s).card := by omega
  have hmaps : ∀ x ∈ G.neighborFinset s, G.dist t x ∈ target := by
    intro x hx
    have hadj : G.Adj s x := (G.mem_neighborFinset s x).mp hx
    rcases hadj.diff_dist_adj (u := t) with h | h | h <;> simp [target, h]
  obtain ⟨x, hx, y, hy, hxy, hdt⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card hmaps
  have hdsx : G.dist s x = 1 := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset s x).mp hx)
  have hdsy : G.dist s y = 1 := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset s y).mp hy)
  exact hxy ((Connected.isMetricGenerator_pair_iff_injective hconn s t).mp hgen
    (Prod.ext (hdsx.trans hdsy.symm) hdt))

/-- In a connected simple graph, if `{s, t}` is a metric generator and `s` and `t` have finite
neighbor sets, then both `s` and `t` have degree at most `3`. -/
theorem Connected.degree_le_three_of_isMetricGenerator_pair (hconn : G.Connected) {s t : V}
    (hgen : G.IsMetricGenerator ({s, t} : Set V))
    [Fintype (G.neighborSet s)] [Fintype (G.neighborSet t)] :
    G.degree s ≤ 3 ∧ G.degree t ≤ 3 :=
  ⟨Connected.degree_le_three_left hconn hgen,
    Connected.degree_le_three_left hconn (by rw [Set.pair_comm]; exact hgen)⟩

/-! ### 2. Unique Shortest Walk and Shortest Path -/

private lemma dist_getVert_eq_of_length_eq_dist {s t : V} {p : G.Walk s t}
    (hp : p.length = G.dist s t) {k : ℕ} (hk : k ≤ p.length) :
    G.dist s (p.getVert k) = k ∧ G.dist t (p.getVert k) = G.dist s t - k := by
  refine ⟨?_, ?_⟩
  · have hsub := length_eq_dist_of_subwalk hp (Walk.isSubwalk_take p k)
    rw [Walk.take_length, min_eq_left hk] at hsub
    exact hsub.symm
  · have hsub := length_eq_dist_of_subwalk hp (Walk.isSubwalk_drop p k)
    rw [Walk.drop_length, hp] at hsub
    exact dist_comm.trans hsub.symm

/-- In a connected simple graph, if `{s, t}` is a metric generator, then there is a unique walk
from `s` to `t` of length `G.dist s t`. -/
theorem Connected.existsUnique_walk_length_eq_dist_of_isMetricGenerator_pair
    (hconn : G.Connected) {s t : V} (hgen : G.IsMetricGenerator ({s, t} : Set V)) :
    ∃! p : G.Walk s t, p.length = G.dist s t := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist s t
  refine ⟨p, hp, fun q hq ↦ Walk.ext_getVert_le_length (hq.trans hp.symm) fun k hk ↦ ?_⟩
  have h1 := dist_getVert_eq_of_length_eq_dist hq hk
  have h2 := dist_getVert_eq_of_length_eq_dist hp (hk.trans (hq.trans hp.symm).le)
  exact (Connected.isMetricGenerator_pair_iff_injective hconn s t).mp hgen
    (Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm))

/-- In a connected simple graph, if `{s, t}` is a metric generator, then there is a unique path
from `s` to `t` of length `G.dist s t`. -/
theorem Connected.existsUnique_path_length_eq_dist_of_isMetricGenerator_pair
    (hconn : G.Connected) {s t : V} (hgen : G.IsMetricGenerator ({s, t} : Set V)) :
    ∃! p : G.Walk s t, p.IsPath ∧ p.length = G.dist s t := by
  obtain ⟨p, hp, huniq⟩ :=
    Connected.existsUnique_walk_length_eq_dist_of_isMetricGenerator_pair hconn hgen
  exact ⟨p, ⟨p.isPath_of_length_eq_dist hp, hp⟩, fun q ⟨_, hq⟩ ↦ huniq q hq⟩

/-! ### 3. Internal Vertex Degree Bound and Geodesic Interval -/

private lemma exists_internal_getVert_of_mem_support {s t : V} {p : G.Walk s t} {v : V}
    (hv : v ∈ p.support) (hvs : v ≠ s) (hvt : v ≠ t) :
    ∃ i : ℕ, p.getVert i = v ∧ 1 ≤ i ∧ i + 1 ≤ p.length := by
  obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  have hi_pos : 1 ≤ i := by
    by_contra hlt
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [Walk.getVert_zero] at hi_eq
    exact hvs hi_eq.symm
  have hi_lt : i + 1 ≤ p.length := by
    by_contra hlt
    have hil : i = p.length := by omega
    subst hil
    simp only [Walk.getVert_length] at hi_eq
    exact hvt hi_eq.symm
  exact ⟨i, hi_eq, hi_pos, hi_lt⟩

private lemma dist_pair_mem_internal_target (hconn : G.Connected) {s t v pred succ x : V}
    (hinj : Function.Injective fun z : V ↦ (G.dist s z, G.dist t z))
    {i : ℕ} (hi : 1 ≤ i) (hid : i + 1 ≤ G.dist s t)
    (hdv : G.dist s v = i ∧ G.dist t v = G.dist s t - i)
    (hd_pred : G.dist s pred = i - 1 ∧ G.dist t pred = G.dist s t - (i - 1))
    (hd_succ : G.dist s succ = i + 1 ∧ G.dist t succ = G.dist s t - (i + 1))
    (hadj : G.Adj v x) (hx_pred : x ≠ pred) (hx_succ : x ≠ succ) :
    (G.dist s x, G.dist t x) ∈
      ({(i, G.dist s t - i + 1), (i + 1, G.dist s t - i),
        (i + 1, G.dist s t - i + 1)} : Finset (ℕ × ℕ)) := by
  set d : ℕ := G.dist s t
  have hdvx : G.dist v x = 1 := dist_eq_one_iff_adj.mpr hadj
  have htri_st : d ≤ G.dist s x + G.dist t x := by
    simpa [dist_comm (u := x) (v := t)] using hconn.dist_triangle (u := s) (v := x) (w := t)
  have hne_sp : G.dist s x ≠ i - 1 := by
    intro hds
    have htri : G.dist t x ≤ G.dist t v + G.dist v x :=
      hconn.dist_triangle (u := t) (v := v) (w := x)
    have hdt_eq : G.dist t x = d - (i - 1) := by omega
    exact hx_pred (hinj (Prod.ext (hds.trans hd_pred.1.symm) (hdt_eq.trans hd_pred.2.symm)))
  have hne_ts : G.dist t x ≠ (d - i) - 1 := by
    intro hdt
    have htri : G.dist s x ≤ G.dist s v + G.dist v x :=
      hconn.dist_triangle (u := s) (v := v) (w := x)
    have hds_eq : G.dist s x = i + 1 := by omega
    have hdt_eq : G.dist t x = d - (i + 1) := by omega
    exact hx_succ (hinj (Prod.ext (hds_eq.trans hd_succ.1.symm) (hdt_eq.trans hd_succ.2.symm)))
  have hne_mid : ¬ (G.dist s x = i ∧ G.dist t x = d - i) := by
    rintro ⟨hds, hdt⟩
    exact hadj.ne.symm (hinj (Prod.ext (hds.trans hdv.1.symm) (hdt.trans hdv.2.symm)))
  have hds_cases := hadj.diff_dist_adj (u := s)
  have hdt_cases := hadj.diff_dist_adj (u := t)
  rw [hdv.1] at hds_cases
  rw [hdv.2] at hdt_cases
  rcases hds_cases with hds | hds | hds
  · rcases hdt_cases with hdt | hdt | hdt
    · exact (hne_mid ⟨hds, hdt⟩).elim
    · simp [d, hds, hdt]
    · exact (hne_ts hdt).elim
  · rcases hdt_cases with hdt | hdt | hdt
    · simp [d, hds, hdt]
    · simp [d, hds, hdt]
    · exact (hne_ts hdt).elim
  · exact (hne_sp hds).elim

/-- In a connected simple graph, if `{s, t}` is a metric generator and `p : G.Walk s t` has length
`G.dist s t`, then every internal vertex `v ∈ p.support` (`v ≠ s`, `v ≠ t`) with finite neighbor
set has degree at most `5`. -/
theorem Connected.degree_le_five_of_mem_support_of_isMetricGenerator_pair
    (hconn : G.Connected) {s t : V} (hgen : G.IsMetricGenerator ({s, t} : Set V))
    {p : G.Walk s t} (hp : p.length = G.dist s t) {v : V} [Fintype (G.neighborSet v)]
    (hv : v ∈ p.support) (hvs : v ≠ s) (hvt : v ≠ t) :
    G.degree v ≤ 5 := by
  let N := G.neighborFinset v
  classical
  -- Step 1: Locate `v = p.getVert i` with `1 ≤ i` and `i + 1 ≤ p.length`, and record the
  -- distance pairs of `v`, its predecessor `pred`, and its successor `succ` on `p`.
  obtain ⟨i, hi_eq, hi_pos, hi_lt⟩ := exists_internal_getVert_of_mem_support hv hvs hvt
  have hi_le : i ≤ p.length := Nat.le_of_succ_le hi_lt
  set d : ℕ := G.dist s t
  have hid : i + 1 ≤ d := hp ▸ hi_lt
  have hdv : G.dist s v = i ∧ G.dist t v = d - i := by
    simpa only [hi_eq] using dist_getVert_eq_of_length_eq_dist hp hi_le
  let pred : V := p.getVert (i - 1)
  let succ : V := p.getVert (i + 1)
  have hd_pred : G.dist s pred = i - 1 ∧ G.dist t pred = d - (i - 1) :=
    dist_getVert_eq_of_length_eq_dist hp (by omega)
  have hd_succ : G.dist s succ = i + 1 ∧ G.dist t succ = d - (i + 1) :=
    dist_getVert_eq_of_length_eq_dist hp hi_lt
  -- Step 2: Inject `N \ {pred, succ}` via `x ↦ (G.dist s x, G.dist t x)` into the 3-element set
  -- `{(i, d - i + 1), (i + 1, d - i), (i + 1, d - i + 1)}`.
  have hinj := (Connected.isMetricGenerator_pair_iff_injective hconn s t).mp hgen
  let rem : Finset V := N \ {pred, succ}
  let target : Finset (ℕ × ℕ) := {(i, d - i + 1), (i + 1, d - i), (i + 1, d - i + 1)}
  have htarget_card : target.card ≤ 3 := by
    calc target.card
        ≤ ({(i + 1, d - i), (i + 1, d - i + 1)} : Finset (ℕ × ℕ)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (({(i + 1, d - i + 1)} : Finset (ℕ × ℕ)).card + 1) + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 3 := by simp
  have hmaps : ∀ x ∈ rem, (G.dist s x, G.dist t x) ∈ target := fun x hx ↦ by
    have hx_mem : x ∈ N := (Finset.mem_sdiff.mp hx).1
    have hx_not : x ∉ ({pred, succ} : Finset V) := (Finset.mem_sdiff.mp hx).2
    exact dist_pair_mem_internal_target hconn hinj hi_pos hid hdv hd_pred hd_succ
      ((G.mem_neighborFinset v x).mp hx_mem) (fun h ↦ hx_not (by simp [h]))
      (fun h ↦ hx_not (by simp [h]))
  -- Step 3: Conclude `|N| ≤ |rem| + |{pred, succ}| ≤ 3 + 2 = 5`.
  have hrem_card : rem.card ≤ 3 := by
    rw [← Finset.card_image_of_injective rem hinj]
    exact (Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)).trans htarget_card
  have hsub : N ⊆ rem ∪ {pred, succ} := fun x hx ↦ by
    by_cases h : x ∈ ({pred, succ} : Finset V)
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
  calc G.degree v
      = N.card := rfl
    _ ≤ (rem ∪ {pred, succ}).card := Finset.card_le_card hsub
    _ ≤ rem.card + ({pred, succ} : Finset V).card := Finset.card_union_le _ _
    _ ≤ 3 + 2 := Nat.add_le_add hrem_card Finset.card_le_two
    _ = 5 := rfl

/-- In a connected simple graph where `{s, t}` is a metric generator, any vertex `v` satisfying
`G.dist s v + G.dist v t = G.dist s t` lies in the support of every shortest `(s, t)`-walk. -/
theorem Connected.mem_support_of_dist_add_dist_eq_of_isMetricGenerator_pair
    (hconn : G.Connected) {s t : V} (hgen : G.IsMetricGenerator ({s, t} : Set V))
    {p : G.Walk s t} (hp : p.length = G.dist s t) {v : V}
    (hd : G.dist s v + G.dist v t = G.dist s t) :
    v ∈ p.support := by
  obtain ⟨p₁, hp₁⟩ := hconn.exists_walk_length_eq_dist s v
  obtain ⟨p₂, hp₂⟩ := hconn.exists_walk_length_eq_dist v t
  have happ_len : (p₁.append p₂).length = G.dist s t := by
    rw [Walk.length_append, hp₁, hp₂, hd]
  obtain ⟨_, _, huniq⟩ :=
    Connected.existsUnique_walk_length_eq_dist_of_isMetricGenerator_pair hconn hgen
  have heq : p₁.append p₂ = p := (huniq (p₁.append p₂) happ_len).trans (huniq p hp).symm
  rw [← heq]
  exact Walk.support_subset_support_append_left p₁ p₂ p₁.end_mem_support

/-- In a connected simple graph where `{s, t}` is a metric generator, every vertex `v ∉ {s, t}`
on the geodesic interval `G.dist s v + G.dist v t = G.dist s t` has degree at most `5`. -/
theorem Connected.degree_le_five_of_dist_add_dist_eq_of_isMetricGenerator_pair
    (hconn : G.Connected) {s t : V} (hgen : G.IsMetricGenerator ({s, t} : Set V))
    {v : V} [Fintype (G.neighborSet v)] (hd : G.dist s v + G.dist v t = G.dist s t)
    (hvs : v ≠ s) (hvt : v ≠ t) :
    G.degree v ≤ 5 := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist s t
  exact Connected.degree_le_five_of_mem_support_of_isMetricGenerator_pair hconn hgen hp
    (Connected.mem_support_of_dist_add_dist_eq_of_isMetricGenerator_pair hconn hgen hp hd) hvs hvt

/-! ### 4. Bundled Structural Specifications -/

/-- Khuller--Raghavachari--Rosenfeld structural specification for a two-element metric generator
`{s, t}` in a locally finite connected simple graph: `s` and `t` have degree at most `3`, there
is a unique shortest walk from `s` to `t`, and every internal vertex on that shortest walk has
degree at most `5`. -/
theorem Connected.isMetricGenerator_pair_spec (hconn : G.Connected) [G.LocallyFinite] {s t : V}
    (hgen : G.IsMetricGenerator ({s, t} : Set V)) :
    (G.degree s ≤ 3 ∧ G.degree t ≤ 3) ∧
      (∃! p : G.Walk s t, p.length = G.dist s t) ∧
      (∀ {p : G.Walk s t}, p.length = G.dist s t →
        ∀ {v : V}, v ∈ p.support → v ≠ s → v ≠ t → G.degree v ≤ 5) :=
  ⟨Connected.degree_le_three_of_isMetricGenerator_pair hconn hgen,
    Connected.existsUnique_walk_length_eq_dist_of_isMetricGenerator_pair hconn hgen,
    fun {_p} hp {_v} hv hvs hvt ↦
      Connected.degree_le_five_of_mem_support_of_isMetricGenerator_pair hconn hgen hp hv hvs hvt⟩

/-- Khuller--Raghavachari--Rosenfeld structural specification for a two-element metric basis
`{s, t}` in a locally finite connected simple graph. -/
theorem Connected.isMetricBasis_pair_spec (hconn : G.Connected) [G.LocallyFinite] {s t : V}
    (hbasis : G.IsMetricBasis ({s, t} : Set V)) :
    (G.degree s ≤ 3 ∧ G.degree t ≤ 3) ∧
      (∃! p : G.Walk s t, p.length = G.dist s t) ∧
      (∀ {p : G.Walk s t}, p.length = G.dist s t →
        ∀ {v : V}, v ∈ p.support → v ≠ s → v ≠ t → G.degree v ≤ 5) :=
  Connected.isMetricGenerator_pair_spec hconn hbasis.2.1

end KhullerCharacterization

/-! ### 5. Positive and Negative Sharpness Witnesses -/

section Witnesses

private lemma dist_eq_two_of_common_neighbor {V : Type*} {G : SimpleGraph V} {u v : V} (w : V)
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    G.dist u v = 2 := by
  have hed : G.edist u v = 2 := edist_eq_two_iff.mpr ⟨hne, hnadj, ⟨w, huw, hvw⟩⟩
  simp [_root_.SimpleGraph.dist, hed]

private lemma cycleGraph_four_dist_zero (v : Fin 4) :
    (cycleGraph 4).dist 0 v = match v with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 := by
  fin_cases v
  · exact dist_self
  · exact dist_eq_one_iff_adj.mpr (by decide)
  · exact dist_eq_two_of_common_neighbor 1 (by decide) (by decide) (by decide) (by decide)
  · exact dist_eq_one_iff_adj.mpr (by decide)

private lemma cycleGraph_four_dist_one (v : Fin 4) :
    (cycleGraph 4).dist 1 v = match v with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 2 := by
  fin_cases v
  · exact dist_eq_one_iff_adj.mpr (by decide)
  · exact dist_self
  · exact dist_eq_one_iff_adj.mpr (by decide)
  · exact dist_eq_two_of_common_neighbor 0 (by decide) (by decide) (by decide) (by decide)

/-- Positive witness: `{0, 1}` is a metric generator of `cycleGraph 4`. -/
theorem isMetricGenerator_cycleGraph_four_zero_one :
    (cycleGraph 4).IsMetricGenerator ({0, 1} : Set (Fin 4)) := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  rw [Connected.isMetricGenerator_pair_iff_injective hconn 0 1]
  intro x y hxy
  dsimp only at hxy
  rw [cycleGraph_four_dist_zero x, cycleGraph_four_dist_one x,
    cycleGraph_four_dist_zero y, cycleGraph_four_dist_one y] at hxy
  fin_cases x <;> fin_cases y <;> simp at hxy ⊢

/-- Exact metric dimension of `cycleGraph 4`: `(cycleGraph 4).metricDim = 2`. -/
theorem metricDim_cycleGraph_four : (cycleGraph 4).metricDim = 2 := by
  apply le_antisymm
  · exact (metricDim_le_of_isMetricGenerator (S := {0, 1})
      (by simpa using isMetricGenerator_cycleGraph_four_zero_one)).trans_eq (by decide)
  · obtain ⟨S, hcard, hS⟩ := (cycleGraph 4).exists_finset_card_eq_metricDim
    rw [← hcard]
    by_contra hlt
    have hle1 : S.card ≤ 1 := by omega
    rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨w, hw⟩
    have hne : w - 1 ≠ w + 1 := by fin_cases w <;> decide
    obtain ⟨v, hvS, hdiff⟩ := hS hne
    have hvw : v = w := Finset.mem_singleton.mp (hw hvS)
    subst hvw
    have h1 : (cycleGraph 4).edist v (v - 1) = 1 :=
      edist_eq_one_iff_adj.mpr (by fin_cases v <;> decide)
    have h2 : (cycleGraph 4).edist v (v + 1) = 1 :=
      edist_eq_one_iff_adj.mpr (by fin_cases v <;> decide)
    exact hdiff (h1.trans h2.symm)

/-- Positive metric-basis witness: `{0, 1}` is a metric basis of `cycleGraph 4`. -/
theorem isMetricBasis_cycleGraph_four_zero_one :
    (cycleGraph 4).IsMetricBasis ({0, 1} : Set (Fin 4)) := by
  have hcoe : ({0, 1} : Set (Fin 4)) = (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by simp
  rw [hcoe, isMetricBasis_coe_finset_iff]
  refine ⟨by simpa using isMetricGenerator_cycleGraph_four_zero_one, ?_⟩
  rw [metricDim_cycleGraph_four]
  decide

/-- Bundled positive witness on `cycleGraph 4`: connected graph with metric basis `{0, 1}`,
endpoint degrees `2 ≤ 3`, and a unique shortest walk from `0` to `1`. -/
private theorem cycleGraph_four_witness :
    (cycleGraph 4).Connected ∧
      (cycleGraph 4).IsMetricBasis ({0, 1} : Set (Fin 4)) ∧
      (cycleGraph 4).degree 0 = 2 ∧
      (cycleGraph 4).degree 1 = 2 ∧
      ∃! p : (cycleGraph 4).Walk 0 1, p.length = (cycleGraph 4).dist 0 1 := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  exact ⟨hconn, isMetricBasis_cycleGraph_four_zero_one,
    cycleGraph_degree_three_le (n := 1) (v := 0),
    cycleGraph_degree_three_le (n := 1) (v := 1),
    Connected.existsUnique_walk_length_eq_dist_of_isMetricGenerator_pair hconn
      isMetricGenerator_cycleGraph_four_zero_one⟩

/-- Negative witness on `cycleGraph 4`: `{0, 2}` is not a metric generator because `0 - 1 - 2`
and `0 - 3 - 2` are two distinct shortest walks of length `2 = (cycleGraph 4).dist 0 2`. -/
theorem not_isMetricGenerator_cycleGraph_four_zero_two :
    ¬ (cycleGraph 4).IsMetricGenerator ({0, 2} : Set (Fin 4)) := by
  intro hgen
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  have hd02 : (cycleGraph 4).dist 0 2 = 2 :=
    dist_eq_two_of_common_neighbor 1 (by decide) (by decide) (by decide) (by decide)
  let p₁ : (cycleGraph 4).Walk 0 2 :=
    Walk.cons (by decide : (cycleGraph 4).Adj 0 1)
      (Walk.cons (by decide : (cycleGraph 4).Adj 1 2) Walk.nil)
  let p₂ : (cycleGraph 4).Walk 0 2 :=
    Walk.cons (by decide : (cycleGraph 4).Adj 0 3)
      (Walk.cons (by decide : (cycleGraph 4).Adj 3 2) Walk.nil)
  obtain ⟨_, _, huniq⟩ :=
    Connected.existsUnique_walk_length_eq_dist_of_isMetricGenerator_pair hconn hgen
  have hp12 : p₁ = p₂ :=
    (huniq p₁ hd02.symm).trans (huniq p₂ hd02.symm).symm
  have hv1 : p₁.getVert 1 = p₂.getVert 1 := congrArg (fun p ↦ p.getVert 1) hp12
  exact absurd hv1 (by decide)

private lemma cycleGraph_five_dist_zero (v : Fin 5) :
    (cycleGraph 5).dist 0 v =
      match v with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 1 := by
  fin_cases v
  · exact dist_self
  · exact dist_eq_one_iff_adj.mpr (by decide)
  · exact dist_eq_two_of_common_neighbor 1 (by decide) (by decide) (by decide) (by decide)
  · exact dist_eq_two_of_common_neighbor 4 (by decide) (by decide) (by decide) (by decide)
  · exact dist_eq_one_iff_adj.mpr (by decide)

private lemma cycleGraph_five_dist_two (v : Fin 5) :
    (cycleGraph 5).dist 2 v =
      match v with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 2 := by
  fin_cases v
  · exact dist_eq_two_of_common_neighbor 1 (by decide) (by decide) (by decide) (by decide)
  · exact dist_eq_one_iff_adj.mpr (by decide)
  · exact dist_self
  · exact dist_eq_one_iff_adj.mpr (by decide)
  · exact dist_eq_two_of_common_neighbor 3 (by decide) (by decide) (by decide) (by decide)

/-- Positive witness on `cycleGraph 5`: `{0, 2}` is a metric generator of `cycleGraph 5`. -/
theorem isMetricGenerator_cycleGraph_five_zero_two :
    (cycleGraph 5).IsMetricGenerator ({0, 2} : Set (Fin 5)) := by
  have hconn : (cycleGraph 5).Connected := connected_cycleGraph_add_one (n := 4)
  rw [Connected.isMetricGenerator_pair_iff_injective hconn 0 2]
  intro x y hxy
  dsimp only at hxy
  rw [cycleGraph_five_dist_zero x, cycleGraph_five_dist_two x,
    cycleGraph_five_dist_zero y, cycleGraph_five_dist_two y] at hxy
  fin_cases x <;> fin_cases y <;> simp at hxy ⊢

/-- Internal-vertex witness on `cycleGraph 5`: `{0, 2}` is a metric generator whose unique shortest
walk `0 - 1 - 2` has internal vertex `1` of degree `2 ≤ 5`. -/
private theorem cycleGraph_five_internal_witness :
    (cycleGraph 5).Connected ∧
      (cycleGraph 5).IsMetricGenerator ({0, 2} : Set (Fin 5)) ∧
      (1 : Fin 5) ∈ (Walk.cons (by decide : (cycleGraph 5).Adj 0 1)
        (Walk.cons (by decide : (cycleGraph 5).Adj 1 2) Walk.nil)).support ∧
      (Walk.cons (by decide : (cycleGraph 5).Adj 0 1)
        (Walk.cons (by decide : (cycleGraph 5).Adj 1 2) Walk.nil)).length =
          (cycleGraph 5).dist 0 2 ∧
      (cycleGraph 5).degree 1 = 2 := by
  have hd02 : (cycleGraph 5).dist 0 2 = 2 :=
    dist_eq_two_of_common_neighbor 1 (by decide) (by decide) (by decide) (by decide)
  exact ⟨connected_cycleGraph_add_one (n := 4), isMetricGenerator_cycleGraph_five_zero_two,
    by simp, hd02.symm, cycleGraph_degree_three_le (n := 2) (v := 1)⟩

/-- Negative witness on `completeGraph (Fin 5)`: because every vertex has degree `4 > 3`, no
pair `{s, t}` is a metric generator of `completeGraph (Fin 5)`. -/
theorem not_isMetricGenerator_completeGraph_fin_five_pair (s t : Fin 5) :
    ¬ (completeGraph (Fin 5)).IsMetricGenerator ({s, t} : Set (Fin 5)) := by
  intro hgen
  have hle :=
    (Connected.degree_le_three_of_isMetricGenerator_pair
      (connected_top : (completeGraph (Fin 5)).Connected) hgen).1
  rw [complete_graph_degree] at hle
  simp at hle

/-- Bundled negative witness on `completeGraph (Fin 5)`: connected graph with degree `4 > 3`
where `{0, 1}` fails to be a metric generator. -/
private theorem completeGraph_fin_five_witness :
    (completeGraph (Fin 5)).Connected ∧
      (completeGraph (Fin 5)).degree 0 = 4 ∧
      ¬ (completeGraph (Fin 5)).IsMetricGenerator ({0, 1} : Set (Fin 5)) :=
  ⟨connected_top, by simp [complete_graph_degree],
    not_isMetricGenerator_completeGraph_fin_five_pair 0 1⟩

end Witnesses

end PaperLib.SimpleGraph
