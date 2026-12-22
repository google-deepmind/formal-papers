/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Geodesic Intervals, Betweenness, Collinearity, and the Interval Index

Foundational theory of geodesic intervals, geodesic betweenness, collinear triples, and the
interval index of a simple graph `G : SimpleGraph V`.

## Main declarations

- **Geodesic intervals**:
  `PaperLib.SimpleGraph.geodesicInterval`, `PaperLib.SimpleGraph.geodesicInterval_def`,
  `PaperLib.SimpleGraph.mem_geodesicInterval`,
  `PaperLib.SimpleGraph.mem_geodesicInterval_iff_dist`,
  `PaperLib.SimpleGraph.geodesicInterval_comm`,
  `PaperLib.SimpleGraph.left_mem_geodesicInterval_iff`,
  `PaperLib.SimpleGraph.right_mem_geodesicInterval_iff`,
  `PaperLib.SimpleGraph.geodesicInterval_eq_empty_of_not_reachable`,
  `PaperLib.SimpleGraph.geodesicInterval_self`, `PaperLib.SimpleGraph.geodesicInterval_of_adj`,
  `PaperLib.SimpleGraph.mem_geodesicInterval_iff_exists_walk_length_eq_dist`.
- **Geodesic betweenness and collinear triples**:
  `PaperLib.SimpleGraph.IsGeodesicBetween`, `PaperLib.SimpleGraph.isGeodesicBetween_def`,
  `PaperLib.SimpleGraph.isGeodesicBetween_iff_mem_geodesicInterval`,
  `PaperLib.SimpleGraph.isGeodesicBetween_iff_dist`,
  `PaperLib.SimpleGraph.not_isGeodesicBetween_self_left`,
  `PaperLib.SimpleGraph.not_isGeodesicBetween_self_right`,
  `PaperLib.SimpleGraph.not_isGeodesicBetween_self_outer`,
  `PaperLib.SimpleGraph.IsGeodesicBetween.symm`, `PaperLib.SimpleGraph.isGeodesicBetween_comm`,
  `PaperLib.SimpleGraph.IsGeodesicBetween.not_adj`,
  `PaperLib.SimpleGraph.IsGeodesicBetween.not_between_left`,
  `PaperLib.SimpleGraph.IsGeodesicBetween.not_between_right`,
  `PaperLib.SimpleGraph.IsCollinearTriple`, `PaperLib.SimpleGraph.isCollinearTriple_def`,
  `PaperLib.SimpleGraph.isCollinearTriple_iff`,
  `PaperLib.SimpleGraph.IsCollinearTriple.ncard_eq_three`,
  `PaperLib.SimpleGraph.IsCollinearTriple.existsUnique_middle`,
  `PaperLib.SimpleGraph.isCollinearTriple_triple_iff_between`,
  `PaperLib.SimpleGraph.isCollinearTriple_triple_iff_dist`,
  `PaperLib.SimpleGraph.isCollinearTriple_triple_iff_add_or_diff`,
  `PaperLib.SimpleGraph.IsCollinearTriple.not_isClique_three`.
- **Finite counting and interval index**:
  `PaperLib.SimpleGraph.intervalIndex`, `PaperLib.SimpleGraph.intervalIndex_def`,
  `PaperLib.SimpleGraph.collinearTriples`, `PaperLib.SimpleGraph.collinearTriples_def`,
  `PaperLib.SimpleGraph.mem_collinearTriples`, `PaperLib.SimpleGraph.noncollinearTriples`,
  `PaperLib.SimpleGraph.noncollinearTriples_def`,
  `PaperLib.SimpleGraph.mem_noncollinearTriples`, `PaperLib.SimpleGraph.collinearCount`,
  `PaperLib.SimpleGraph.collinearCount_def`, `PaperLib.SimpleGraph.noncollinearCount`,
  `PaperLib.SimpleGraph.noncollinearCount_def`,
  `PaperLib.SimpleGraph.two_mul_intervalIndex_eq_sum`,
  `PaperLib.SimpleGraph.collinearCount_add_noncollinearCount`,
  `PaperLib.SimpleGraph.Connected.intervalIndex_eq_choose_add_collinearCount`,
  `PaperLib.SimpleGraph.Connected.intervalIndex_add_noncollinearCount`,
  `PaperLib.SimpleGraph.Connected.intervalIndex_eq_choose_sub_noncollinearCount`.
- **Isomorphism invariance and nontrivial witnesses**:
  `PaperLib.SimpleGraph.Iso.geodesicInterval`,
  `PaperLib.SimpleGraph.Iso.isGeodesicBetween_iff`,
  `PaperLib.SimpleGraph.Iso.isCollinearTriple_iff`,
  `PaperLib.SimpleGraph.Iso.intervalIndex_eq`, `PaperLib.SimpleGraph.Iso.collinearCount_eq`,
  `PaperLib.SimpleGraph.Iso.noncollinearCount_eq`,
  `PaperLib.SimpleGraph.isGeodesicBetween_pathGraph_three`,
  `PaperLib.SimpleGraph.not_isGeodesicBetween_top_fin_three`,
  `PaperLib.SimpleGraph.isCollinearTriple_pathGraph_three_univ`,
  `PaperLib.SimpleGraph.not_isCollinearTriple_top_fin_three_univ`.

## References

* A. E. Brouwer, A. M. Cohen, and A. Neumaier, *Distance-Regular Graphs*, Springer, Berlin, 1989,
  `doi:10.1007/978-3-642-74341-2`.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer, New York, 1998,
  `doi:10.1007/978-1-4612-0619-4`.
* M. Farber and R. E. Jamison, "Convexity in Graphs and Hypergraphs",
  *SIAM Journal on Algebraic Discrete Methods* (1986), `doi:10.1137/0607049`.
* M. Mulder, "The structure of median graphs", *Discrete Mathematics* (1978),
  `doi:10.1016/0012-365x(78)90199-1`.
* F. Harary and J. Nieminen, "Convexity in graphs", *Journal of Differential Geometry* (1981),
  `doi:10.4310/jdg/1214436096`.
* Carlos Salvatierra, Pedro Huidobro, Raquel Fernandez-Peralta, *A lattice-theoretic framework
  for hesitant fuzzy convexity beyond scalar observables*, arXiv:2606.12466 (2026) (source
  licensed under CC BY 4.0).

## Tags

simple graph, geodesic interval, geodesic betweenness, collinear triple, interval index
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section GeodesicInterval

variable {V : Type*} (G : SimpleGraph V)

/-- The geodesic interval `I_G(u, v)` between two vertices `u` and `v` in `G`, consisting of all
vertices lying on at least one shortest `u`–`v` walk (and empty when `u` and `v` lie in different
connected components). -/
@[expose] def geodesicInterval (u v : V) : Set V :=
  {w | G.Reachable u v ∧ G.edist u w + G.edist w v = G.edist u v}

theorem geodesicInterval_def (u v : V) :
    geodesicInterval G u v = {w | G.Reachable u v ∧ G.edist u w + G.edist w v = G.edist u v} :=
  rfl

variable {G}

@[simp, grind =]
theorem mem_geodesicInterval {u v w : V} :
    w ∈ geodesicInterval G u v ↔ G.Reachable u v ∧ G.edist u w + G.edist w v = G.edist u v :=
  Iff.rfl

/-- Membership in a geodesic interval in terms of `ℕ`-valued graph distance, with explicit
reachability guards to avoid the totalized `G.dist = 0` default on disconnected pairs. -/
theorem mem_geodesicInterval_iff_dist {u v w : V} :
    w ∈ geodesicInterval G u v ↔
      G.Reachable u w ∧ G.Reachable w v ∧ G.dist u w + G.dist w v = G.dist u v := by
  constructor
  · rintro ⟨huv, hed⟩
    have huv_top : G.edist u v ≠ ⊤ := edist_ne_top_iff_reachable.mpr huv
    have hsum_top : G.edist u w + G.edist w v ≠ ⊤ := hed ▸ huv_top
    have huw : G.Reachable u w :=
      edist_ne_top_iff_reachable.mp (WithTop.add_ne_top.mp hsum_top).1
    have hwv : G.Reachable w v :=
      edist_ne_top_iff_reachable.mp (WithTop.add_ne_top.mp hsum_top).2
    refine ⟨huw, hwv, ?_⟩
    rw [← huw.coe_dist_eq_edist, ← hwv.coe_dist_eq_edist, ← huv.coe_dist_eq_edist,
      ← Nat.cast_add] at hed
    exact Nat.cast_injective hed
  · rintro ⟨huw, hwv, hd⟩
    have huv : G.Reachable u v := huw.trans hwv
    refine ⟨huv, ?_⟩
    rw [← huw.coe_dist_eq_edist, ← hwv.coe_dist_eq_edist, ← huv.coe_dist_eq_edist,
      ← Nat.cast_add, hd]

theorem geodesicInterval_comm (G : SimpleGraph V) (u v : V) :
    geodesicInterval G u v = geodesicInterval G v u := by
  ext w
  simp [reachable_comm, edist_comm, add_comm]

theorem left_mem_geodesicInterval_iff {u v : V} :
    u ∈ geodesicInterval G u v ↔ G.Reachable u v := by
  simp

theorem right_mem_geodesicInterval_iff {u v : V} :
    v ∈ geodesicInterval G u v ↔ G.Reachable u v := by
  simp

theorem geodesicInterval_eq_empty_of_not_reachable {u v : V} (h : ¬ G.Reachable u v) :
    geodesicInterval G u v = ∅ := by
  ext w
  simp [h]

@[simp]
theorem geodesicInterval_self (G : SimpleGraph V) (u : V) :
    geodesicInterval G u u = {u} := by
  ext w
  simp only [mem_geodesicInterval, Reachable.refl, true_and, edist_self, Set.mem_singleton_iff]
  constructor
  · intro h
    have h0 : G.edist u w = 0 := (add_eq_zero.mp h).1
    exact (edist_eq_zero_iff.mp h0).symm
  · rintro rfl
    simp

/-- The geodesic interval between adjacent vertices consists precisely of those two endpoints. -/
theorem geodesicInterval_of_adj {u v : V} (h : G.Adj u v) :
    geodesicInterval G u v = {u, v} := by
  ext w
  rw [mem_geodesicInterval_iff_dist]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨huw, hwv, hd⟩
    rw [dist_eq_one_iff_adj.mpr h] at hd
    have h0 : G.dist u w = 0 ∨ G.dist w v = 0 := by omega
    rcases h0 with h0 | h0
    · left
      exact (huw.dist_eq_zero_iff.mp h0).symm
    · right
      exact hwv.dist_eq_zero_iff.mp h0
  · rintro (rfl | rfl)
    · exact ⟨Reachable.refl _, h.reachable, by simp⟩
    · exact ⟨h.reachable, Reachable.refl _, by simp⟩

/-- A vertex `w` belongs to `geodesicInterval G u v` if and only if it lies on some shortest
`u`–`v` walk in `G`. -/
theorem mem_geodesicInterval_iff_exists_walk_length_eq_dist {u v w : V} :
    w ∈ geodesicInterval G u v ↔
      ∃ p : G.Walk u v, p.length = G.dist u v ∧ w ∈ p.support := by
  rw [mem_geodesicInterval_iff_dist]
  constructor
  · rintro ⟨huw, hwv, hd⟩
    obtain ⟨p₁, hp₁⟩ := huw.exists_walk_length_eq_dist
    obtain ⟨p₂, hp₂⟩ := hwv.exists_walk_length_eq_dist
    refine ⟨p₁.append p₂, ?_, ?_⟩
    · rw [Walk.length_append, hp₁, hp₂, hd]
    · rw [Walk.support_append]
      exact List.mem_append_left _ p₁.end_mem_support
  · rintro ⟨p, hp, hw⟩
    classical
    let p₁ := p.takeUntil w hw
    let p₂ := p.dropUntil w hw
    have huw : G.Reachable u w := ⟨p₁⟩
    have hwv : G.Reachable w v := ⟨p₂⟩
    have hlen : p₁.length + p₂.length = G.dist u v := by
      rw [← Walk.length_append, Walk.take_spec, hp]
    have h1 : G.dist u w ≤ p₁.length := dist_le p₁
    have h2 : G.dist w v ≤ p₂.length := dist_le p₂
    have htri : G.dist u v ≤ G.dist u w + G.dist w v := huw.dist_triangle_left v
    exact ⟨huw, hwv, by omega⟩

end GeodesicInterval

section BetweennessAndCollinearity

variable {V : Type*} (G : SimpleGraph V)

/-- Strict geodesic betweenness: `y` lies strictly between `x` and `z` in `G` if `x, y, z` are
pairwise distinct, `x` and `z` are reachable, and `G.edist x y + G.edist y z = G.edist x z`. -/
@[expose] def IsGeodesicBetween (x y z : V) : Prop :=
  x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ G.Reachable x z ∧ G.edist x y + G.edist y z = G.edist x z

theorem isGeodesicBetween_def (x y z : V) :
    IsGeodesicBetween G x y z ↔
      x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ G.Reachable x z ∧ G.edist x y + G.edist y z = G.edist x z :=
  Iff.rfl

variable {G}

theorem isGeodesicBetween_iff_mem_geodesicInterval {x y z : V} :
    IsGeodesicBetween G x y z ↔ x ≠ z ∧ y ∈ geodesicInterval G x z \ {x, z} := by
  simp only [isGeodesicBetween_def, Set.mem_sdiff, mem_geodesicInterval, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or]
  constructor
  · rintro ⟨hxy, hyz, hxz, hr, hed⟩
    exact ⟨hxz, ⟨hr, hed⟩, Ne.symm hxy, hyz⟩
  · rintro ⟨hxz, ⟨hr, hed⟩, hyx, hyz⟩
    exact ⟨Ne.symm hyx, hyz, hxz, hr, hed⟩

/-- Geodesic betweenness in terms of `ℕ`-valued graph distance with reachability guards. -/
theorem isGeodesicBetween_iff_dist {x y z : V} :
    IsGeodesicBetween G x y z ↔
      x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ G.Reachable x y ∧ G.Reachable y z ∧
        G.dist x y + G.dist y z = G.dist x z := by
  rw [isGeodesicBetween_iff_mem_geodesicInterval, Set.mem_sdiff, mem_geodesicInterval_iff_dist]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  constructor
  · rintro ⟨hxz, ⟨hxy, hyz, hd⟩, hyx, hyz'⟩
    exact ⟨Ne.symm hyx, hyz', hxz, hxy, hyz, hd⟩
  · rintro ⟨hxy, hyz, hxz, hrxy, hryz, hd⟩
    exact ⟨hxz, ⟨hrxy, hryz, hd⟩, Ne.symm hxy, hyz⟩

@[simp]
theorem not_isGeodesicBetween_self_left (x z : V) : ¬ IsGeodesicBetween G x x z :=
  fun h ↦ h.1 rfl

@[simp]
theorem not_isGeodesicBetween_self_right (x z : V) : ¬ IsGeodesicBetween G x z z :=
  fun h ↦ h.2.1 rfl

@[simp]
theorem not_isGeodesicBetween_self_outer (x y : V) : ¬ IsGeodesicBetween G x y x :=
  fun h ↦ h.2.2.1 rfl

theorem IsGeodesicBetween.symm {x y z : V} (h : IsGeodesicBetween G x y z) :
    IsGeodesicBetween G z y x := by
  rcases h with ⟨hxy, hyz, hxz, hr, hed⟩
  refine ⟨hyz.symm, hxy.symm, hxz.symm, hr.symm, ?_⟩
  rw [edist_comm, add_comm, edist_comm (u := y), edist_comm (u := z)]
  exact hed

theorem isGeodesicBetween_comm {x y z : V} :
    IsGeodesicBetween G x y z ↔ IsGeodesicBetween G z y x :=
  ⟨IsGeodesicBetween.symm, IsGeodesicBetween.symm⟩

/-- The outer vertices of a strict geodesic betweenness relation cannot be adjacent. -/
theorem IsGeodesicBetween.not_adj {x y z : V} (h : IsGeodesicBetween G x y z) :
    ¬ G.Adj x z := by
  rw [isGeodesicBetween_iff_dist] at h
  rcases h with ⟨hxy, hyz, -, hrxy, hryz, hd⟩
  intro hadj
  have h1 : 0 < G.dist x y := hrxy.pos_dist_of_ne hxy
  have h2 : 0 < G.dist y z := hryz.pos_dist_of_ne hyz
  have h3 : G.dist x z = 1 := dist_eq_one_iff_adj.mpr hadj
  omega

/-- Uniqueness of geodesic betweenness (left endpoint): if `y` lies strictly between `x` and `z`,
then `x` cannot lie strictly between `y` and `z`. -/
theorem IsGeodesicBetween.not_between_left {x y z : V} (h : IsGeodesicBetween G x y z) :
    ¬ IsGeodesicBetween G y x z := by
  intro h'
  rw [isGeodesicBetween_iff_dist] at h h'
  rcases h with ⟨hxy, -, -, hrxy, -, hd⟩
  rcases h' with ⟨-, -, -, -, -, hd'⟩
  have hpos : 0 < G.dist x y := hrxy.pos_dist_of_ne hxy
  rw [dist_comm (u := y) (v := x)] at hd'
  omega

/-- Uniqueness of geodesic betweenness (right endpoint): if `y` lies strictly between `x` and `z`,
then `z` cannot lie strictly between `x` and `y`. -/
theorem IsGeodesicBetween.not_between_right {x y z : V} (h : IsGeodesicBetween G x y z) :
    ¬ IsGeodesicBetween G x z y :=
  fun h' ↦ h.symm.not_between_left h'.symm

/-- A vertex set `s` is a collinear triple in `G` if it consists of three vertices one of which
lies strictly geodesically between the other two. -/
@[expose] def IsCollinearTriple (G : SimpleGraph V) (s : Set V) : Prop :=
  ∃ x y z, s = {x, y, z} ∧ IsGeodesicBetween G x y z

theorem isCollinearTriple_def (G : SimpleGraph V) (s : Set V) :
    IsCollinearTriple G s ↔ ∃ x y z, s = {x, y, z} ∧ IsGeodesicBetween G x y z :=
  Iff.rfl

theorem isCollinearTriple_iff (G : SimpleGraph V) (s : Set V) :
    IsCollinearTriple G s ↔
      ∃ x y z, s = {x, y, z} ∧ x ≠ z ∧ y ∈ geodesicInterval G x z \ {x, z} := by
  simp only [isCollinearTriple_def, isGeodesicBetween_iff_mem_geodesicInterval]

/-- Every collinear triple has cardinality three. -/
theorem IsCollinearTriple.ncard_eq_three {s : Set V} (hs : IsCollinearTriple G s) :
    s.ncard = 3 := by
  rcases hs with ⟨x, y, z, rfl, hxy, hyz, hxz, -, -⟩
  rw [Set.ncard_insert_of_notMem (by simp [hxy, hxz]),
    Set.ncard_insert_of_notMem (by simp [hyz]), Set.ncard_singleton]

private lemma eq_pair_of_triple_eq {a b c a' b' : V} (hset : ({a', a, b'} : Set V) = {a, b, c})
    (ha'a : a' ≠ a) (hab' : a ≠ b') (ha'b' : a' ≠ b') :
    (a' = b ∧ b' = c) ∨ (a' = c ∧ b' = b) := by
  have ha'_mem : a' ∈ ({a, b, c} : Set V) := hset ▸ by simp
  have hb'_mem : b' ∈ ({a, b, c} : Set V) := hset ▸ by simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha'_mem hb'_mem
  rcases ha'_mem with rfl | rfl | rfl
  · exact (ha'a rfl).elim
  · rcases hb'_mem with rfl | rfl | rfl
    · exact (hab' rfl).elim
    · exact (ha'b' rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
  · rcases hb'_mem with rfl | rfl | rfl
    · exact (hab' rfl).elim
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (ha'b' rfl).elim

/-- Every collinear triple has a unique middle vertex lying strictly between the other two. -/
theorem IsCollinearTriple.existsUnique_middle {s : Set V} (hs : IsCollinearTriple G s) :
    ∃! y, ∃ x z, s = {x, y, z} ∧ IsGeodesicBetween G x y z := by
  rcases hs with ⟨x, y, z, rfl, hxyz⟩
  refine ⟨y, ⟨x, z, rfl, hxyz⟩, ?_⟩
  rintro y' ⟨x', z', hset, h'⟩
  have hy'_mem : y' ∈ ({x, y, z} : Set V) := hset ▸ by simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy'_mem
  rcases hy'_mem with hy' | hy' | hy'
  · subst hy'
    have hpair := eq_pair_of_triple_eq hset.symm h'.1 h'.2.1 h'.2.2.1
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hxyz.not_between_left h').elim
    · exact (hxyz.not_between_left h'.symm).elim
  · exact hy'
  · subst hy'
    have hset' : ({x', y', z'} : Set V) = {y', x, y} := by
      rw [← hset]
      ext u
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hpair := eq_pair_of_triple_eq hset' h'.1 h'.2.1 h'.2.2.1
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hxyz.not_between_right h').elim
    · exact (hxyz.not_between_right h'.symm).elim

/-- A triple of pairwise distinct vertices is collinear if and only if one of its three vertices
lies strictly geodesically between the other two. -/
theorem isCollinearTriple_triple_iff_between {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    IsCollinearTriple G {a, b, c} ↔
      IsGeodesicBetween G a b c ∨ IsGeodesicBetween G b a c ∨ IsGeodesicBetween G a c b := by
  constructor
  · rintro ⟨x, y, z, hset, hxyz⟩
    have hy_mem : y ∈ ({a, b, c} : Set V) := hset ▸ by simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy_mem
    rcases hy_mem with hy | hy | hy
    · subst hy
      have hpair := eq_pair_of_triple_eq hset.symm hxyz.1 hxyz.2.1 hxyz.2.2.1
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl hxyz)
      · exact Or.inr (Or.inl hxyz.symm)
    · subst hy
      have hset' : ({x, y, z} : Set V) = {y, a, c} := by
        rw [← hset]
        ext u
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      have hpair := eq_pair_of_triple_eq hset' hxyz.1 hxyz.2.1 hxyz.2.2.1
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hxyz
      · exact Or.inl hxyz.symm
    · subst hy
      have hset' : ({x, y, z} : Set V) = {y, a, b} := by
        rw [← hset]
        ext u
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      have hpair := eq_pair_of_triple_eq hset' hxyz.1 hxyz.2.1 hxyz.2.2.1
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr hxyz)
      · exact Or.inr (Or.inr hxyz.symm)
  · rintro (h | h | h)
    · exact ⟨a, b, c, rfl, h⟩
    · refine ⟨b, a, c, ?_, h⟩
      ext u
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · refine ⟨a, c, b, ?_, h⟩
      ext u
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto

/-- **Apex criterion** for collinear triples: three mutually reachable pairwise distinct vertices
`z, w, w'` form a collinear triple if and only if the distance between `w` and `w'` equals either
the sum or the absolute difference of their distances from `z`. -/
theorem isCollinearTriple_triple_iff_dist {z w w' : V}
    (hzw : z ≠ w) (hww' : w ≠ w') (hzw' : z ≠ w')
    (hrzw : G.Reachable z w) (hrzw' : G.Reachable z w') :
    IsCollinearTriple G {z, w, w'} ↔
      G.dist z w + G.dist z w' = G.dist w w' ∨
        Int.natAbs ((G.dist z w : ℤ) - G.dist z w') = G.dist w w' := by
  have hrww' : G.Reachable w w' := hrzw.symm.trans hrzw'
  rw [isCollinearTriple_triple_iff_between hzw hww' hzw']
  simp only [isGeodesicBetween_iff_dist, hzw, hzw.symm, hww', hww'.symm, hzw',
    hrzw, hrzw.symm, hrzw', hrww', hrww'.symm, ne_eq, not_false_eq_true, true_and]
  rw [dist_comm (u := w) (v := z), dist_comm (u := w') (v := w)]
  constructor
  · rintro (h | h | h)
    · right
      omega
    · left
      exact h
    · right
      omega
  · rintro (h | h)
    · exact Or.inr (Or.inl h)
    · have hor : G.dist z w + G.dist w w' = G.dist z w' ∨
          G.dist z w' + G.dist w w' = G.dist z w := by omega
      rcases hor with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inr h2)

/-- Natural-number `max`/`min` form of the apex criterion for collinear triples. -/
theorem isCollinearTriple_triple_iff_add_or_diff {z w w' : V}
    (hzw : z ≠ w) (hww' : w ≠ w') (hzw' : z ≠ w')
    (hrzw : G.Reachable z w) (hrzw' : G.Reachable z w') :
    IsCollinearTriple G {z, w, w'} ↔
      G.dist z w + G.dist z w' = G.dist w w' ∨
        max (G.dist z w) (G.dist z w') - min (G.dist z w) (G.dist z w') = G.dist w w' := by
  rw [isCollinearTriple_triple_iff_dist hzw hww' hzw' hrzw hrzw']
  have heq :
      Int.natAbs ((G.dist z w : ℤ) - G.dist z w') =
        max (G.dist z w) (G.dist z w') - min (G.dist z w) (G.dist z w') := by
    omega
  rw [heq]

/-- No collinear triple can be a clique (in particular, triangles are non-collinear). -/
theorem IsCollinearTriple.not_isClique_three {s : Set V} (hs : IsCollinearTriple G s) :
    ¬ G.IsClique s := by
  rcases hs with ⟨x, y, z, rfl, hxyz⟩
  intro hcl
  exact hxyz.not_adj (hcl (by simp) (by simp) hxyz.2.2.1)

end BetweennessAndCollinearity

section FiniteTriples

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The finset of 3-element vertex subsets forming collinear triples in `G`. -/
noncomputable def collinearTriples : Finset (Finset V) :=
  @Finset.filter (Finset V) (fun t ↦ IsCollinearTriple G (t : Set V)) (Classical.decPred _)
    ((Finset.univ : Finset V).powersetCard 3)

theorem collinearTriples_def :
    collinearTriples G =
      @Finset.filter (Finset V) (fun t ↦ IsCollinearTriple G (t : Set V)) (Classical.decPred _)
        ((Finset.univ : Finset V).powersetCard 3) := by
  rfl

/-- The finset of 3-element vertex subsets forming non-collinear triples in `G`. -/
noncomputable def noncollinearTriples : Finset (Finset V) :=
  @Finset.filter (Finset V) (fun t ↦ ¬ IsCollinearTriple G (t : Set V)) (Classical.decPred _)
    ((Finset.univ : Finset V).powersetCard 3)

theorem noncollinearTriples_def :
    noncollinearTriples G =
      @Finset.filter (Finset V) (fun t ↦ ¬ IsCollinearTriple G (t : Set V)) (Classical.decPred _)
        ((Finset.univ : Finset V).powersetCard 3) := by
  rfl

/-- The number of collinear triples in a finite simple graph `G`. -/
noncomputable def collinearCount : ℕ :=
  (collinearTriples G).card

theorem collinearCount_def : collinearCount G = (collinearTriples G).card := by
  rfl

/-- The number of non-collinear triples in a finite simple graph `G`. -/
noncomputable def noncollinearCount : ℕ :=
  (noncollinearTriples G).card

theorem noncollinearCount_def : noncollinearCount G = (noncollinearTriples G).card := by
  rfl

variable {G}

@[simp, grind =]
theorem mem_collinearTriples {t : Finset V} :
    t ∈ collinearTriples G ↔ t.card = 3 ∧ IsCollinearTriple G (t : Set V) := by
  simp [collinearTriples_def]

@[simp, grind =]
theorem mem_noncollinearTriples {t : Finset V} :
    t ∈ noncollinearTriples G ↔ t.card = 3 ∧ ¬ IsCollinearTriple G (t : Set V) := by
  simp [noncollinearTriples_def]

/-- The collinear and non-collinear triple counts sum to `|V|.choose 3`. -/
theorem collinearCount_add_noncollinearCount (G : SimpleGraph V) :
    collinearCount G + noncollinearCount G = (Fintype.card V).choose 3 := by
  classical
  rw [collinearCount_def, noncollinearCount_def]
  have hdisj : Disjoint (collinearTriples G) (noncollinearTriples G) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    exact (mem_noncollinearTriples.mp ht2).2 (mem_collinearTriples.mp ht1).2
  have hunion : collinearTriples G ∪ noncollinearTriples G =
      (Finset.univ : Finset V).powersetCard 3 := by
    ext t
    simp only [Finset.mem_union, mem_collinearTriples, mem_noncollinearTriples,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_powersetCard, Finset.card_univ]

end FiniteTriples

section IntervalIndex

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- The interval index `ii(G)` of a finite simple graph `G`, defined as the sum of
`|I_G(u, v)| - 1` over all unordered pairs `{u, v}` of distinct vertices. -/
noncomputable def intervalIndex : ℕ :=
  ∑ p ∈ (Finset.univ : Finset (Sym2 V)).filter (fun p ↦ ¬ p.IsDiag),
    Sym2.lift ⟨fun u v ↦ (geodesicInterval G u v).ncard - 1, fun u v ↦ by
      dsimp only
      rw [geodesicInterval_comm]⟩ p

theorem intervalIndex_def :
    intervalIndex G =
      ∑ p ∈ (Finset.univ : Finset (Sym2 V)).filter (fun p ↦ ¬ p.IsDiag),
        Sym2.lift ⟨fun u v ↦ (geodesicInterval G u v).ncard - 1, fun u v ↦ by
          dsimp only
          rw [geodesicInterval_comm]⟩ p := by
  rfl

variable {G}

/-- Twice the interval index equals the ordered double sum of `|I_G(u, v)| - 1` over all
distinct pairs `(u, v)`. -/
theorem two_mul_intervalIndex_eq_sum (G : SimpleGraph V) :
    2 * intervalIndex G =
      ∑ u : V, ∑ v ∈ Finset.univ.erase u, ((geodesicInterval G u v).ncard - 1) := by
  let f : Sym2 V → ℕ :=
    Sym2.lift ⟨fun u v ↦ (geodesicInterval G u v).ncard - 1, fun u v ↦ by
      dsimp only
      rw [geodesicInterval_comm]⟩
  have hfib :
      ∑ x ∈ (Finset.univ : Finset V).offDiag, f s(x.1, x.2) =
        ∑ p ∈ (Finset.univ : Finset (Sym2 V)).filter (fun p ↦ ¬ p.IsDiag),
          ∑ x ∈ ((Finset.univ : Finset V).offDiag).filter (fun x ↦ s(x.1, x.2) = p),
            f s(x.1, x.2) := by
    refine (Finset.sum_fiberwise_of_maps_to (fun x hx ↦ ?_) _).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
    exact (Finset.mem_offDiag.mp hx).2.2
  have hinner :
      ∀ p ∈ (Finset.univ : Finset (Sym2 V)).filter (fun p ↦ ¬ p.IsDiag),
        ∑ x ∈ ((Finset.univ : Finset V).offDiag).filter (fun x ↦ s(x.1, x.2) = p),
          f s(x.1, x.2) = 2 * f p := by
    intro p hp
    induction p using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hp
      have hset :
          ((Finset.univ : Finset V).offDiag).filter (fun x ↦ s(x.1, x.2) = s(u, v)) =
            {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨-, h⟩
          exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.sum_pair (by simp [huv])]
      have hswap : f s(v, u) = f s(u, v) := by rw [Sym2.eq_swap]
      rw [hswap, two_mul]
  have hsum_off :
      ∑ x ∈ (Finset.univ : Finset V).offDiag, f s(x.1, x.2) =
        ∑ u : V, ∑ v ∈ Finset.univ.erase u, ((geodesicInterval G u v).ncard - 1) := by
    have hoff :
        (Finset.univ : Finset V).offDiag =
          ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter (fun x ↦ x.1 ≠ x.2) := by
      ext ⟨u, v⟩
      simp
    rw [hoff, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset V).filter (fun v ↦ u ≠ v) = Finset.univ.erase u := by
      ext v
      simp [ne_comm]
    rw [hfilt]
    rfl
  rw [← hsum_off, hfib, Finset.sum_congr rfl hinner, ← Finset.mul_sum, intervalIndex_def]

private lemma card_not_isDiag_eq_choose_two :
    ((Finset.univ : Finset (Sym2 V)).filter (fun p ↦ ¬ p.IsDiag)).card =
      (Fintype.card V).choose 2 := by
  have hbij :
      ((Finset.univ : Finset (Sym2 V)).filter (fun p ↦ ¬ p.IsDiag)).card =
        ((Finset.univ : Finset V).powersetCard 2).card := by
    refine Finset.card_bij
      (fun p _ ↦ Sym2.lift ⟨fun u v ↦ ({u, v} : Finset V), fun u v ↦ Finset.pair_comm u v⟩ p)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun s hs ↦ ?_)
    · induction p using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hp
        simp [Finset.mem_powersetCard, Finset.card_pair huv]
    · induction p₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction p₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have h1 : u₁ ≠ v₁ := by simpa [Sym2.mk_isDiag_iff] using hp₁
          simp only [Sym2.lift_mk] at h
          have hmem : u₁ ∈ ({u₂, v₂} : Finset V) ∧ v₁ ∈ ({u₂, v₂} : Finset V) := by
            rw [← h]
            simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with ⟨rfl | rfl, rfl | rfl⟩
          · exact (h1 rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (h1 rfl).elim
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      exact ⟨s(u, v), by simp [Sym2.mk_isDiag_iff, huv], rfl⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ]

omit [DecidableEq V] in
private lemma ncard_geodesicInterval_sub_one_eq {u v : V} (huv : u ≠ v)
    (hreach : G.Reachable u v) :
    (geodesicInterval G u v).ncard - 1 =
      1 + ((Finset.univ : Finset V).filter
        (fun y ↦ @Decidable.decide (IsGeodesicBetween G u y v) (Classical.dec _))).card := by
  have hsub : ({u, v} : Set V) ⊆ geodesicInterval G u v := by
    intro w hw
    rcases hw with rfl | rfl
    · exact left_mem_geodesicInterval_iff.mpr hreach
    · exact right_mem_geodesicInterval_iff.mpr hreach
  have hunion :
      (geodesicInterval G u v \ {u, v}) ∪ {u, v} = geodesicInterval G u v :=
    Set.sdiff_union_of_subset hsub
  have hcard :
      (geodesicInterval G u v).ncard =
        (geodesicInterval G u v \ {u, v}).ncard + ({u, v} : Set V).ncard := by
    calc (geodesicInterval G u v).ncard
        = ((geodesicInterval G u v \ {u, v}) ∪ {u, v}).ncard := by rw [hunion]
      _ = (geodesicInterval G u v \ {u, v}).ncard + ({u, v} : Set V).ncard :=
          Set.ncard_union_eq Set.disjoint_sdiff_left (Set.toFinite _) (Set.toFinite _)
  have hpair : ({u, v} : Set V).ncard = 2 := by
    rw [Set.ncard_insert_of_notMem (by simp [huv]), Set.ncard_singleton]
  have hdiff :
      (geodesicInterval G u v \ {u, v}).ncard =
        ((Finset.univ : Finset V).filter
          (fun y ↦ @Decidable.decide (IsGeodesicBetween G u y v) (Classical.dec _))).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      decide_eq_true_iff]
    rw [isGeodesicBetween_iff_mem_geodesicInterval]
    exact ⟨fun hy ↦ ⟨huv, hy⟩, fun hy ↦ hy.2⟩
  omega

/-- Fundamental interval-index identity for connected finite graphs: the interval index equals
`|V|.choose 2` plus the number of collinear triples. -/
theorem Connected.intervalIndex_eq_choose_add_collinearCount (hG : G.Connected) :
    intervalIndex G = (Fintype.card V).choose 2 + collinearCount G := by
  classical
  let P : Finset (Sym2 V) := (Finset.univ : Finset (Sym2 V)).filter (fun p ↦ ¬ p.IsDiag)
  let between : Sym2 V → V → Prop :=
    Sym2.lift ⟨fun u v y ↦ IsGeodesicBetween G u y v, fun u v ↦ by
      funext y
      exact propext isGeodesicBetween_comm⟩
  have hterm :
      ∀ p ∈ P,
        Sym2.lift ⟨fun u v ↦ (geodesicInterval G u v).ncard - 1, fun u v ↦ by
          dsimp only
          rw [geodesicInterval_comm]⟩ p =
          1 + ((Finset.univ : Finset V).filter (fun y ↦ between p y)).card := by
    intro p hp
    induction p using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [P, Sym2.mk_isDiag_iff] using hp
      have h := ncard_geodesicInterval_sub_one_eq huv (hG u v)
      simp only [Sym2.lift_mk]
      rw [h]
      congr 2
  rw [intervalIndex_def, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul, mul_one, card_not_isDiag_eq_choose_two, collinearCount_def]
  congr 1
  let S : Finset (Sym2 V × V) := (P ×ˢ (Finset.univ : Finset V)).filter (fun q ↦ between q.1 q.2)
  have hsum_card :
      ∑ p ∈ P, ((Finset.univ : Finset V).filter (fun y ↦ between p y)).card = S.card := by
    symm
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
  rw [hsum_card]
  refine Finset.card_bij
    (fun q _ ↦ Sym2.lift
      ⟨fun u v ↦ ({u, q.2, v} : Finset V), fun u v ↦ by
        ext w
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto⟩ q.1)
    (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_) (fun t ht ↦ ?_)
  · rcases q with ⟨p, y⟩
    induction p using Sym2.ind with
    | _ u v =>
      have hbet : IsGeodesicBetween G u y v := (Finset.mem_filter.mp hq).2
      rw [mem_collinearTriples]
      simp only [Sym2.lift_mk]
      refine ⟨?_, u, y, v, by simp, hbet⟩
      rw [Finset.card_insert_of_notMem (by simp [hbet.1, hbet.2.2.1]),
        Finset.card_insert_of_notMem (by simp [hbet.2.1]), Finset.card_singleton]
  · rcases q₁ with ⟨p₁, y₁⟩
    rcases q₂ with ⟨p₂, y₂⟩
    induction p₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction p₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hbet₁ : IsGeodesicBetween G u₁ y₁ v₁ := (Finset.mem_filter.mp hq₁).2
        have hbet₂ : IsGeodesicBetween G u₂ y₂ v₂ := (Finset.mem_filter.mp hq₂).2
        simp only [Sym2.lift_mk] at heq
        have hset : ({u₁, y₁, v₁} : Set V) = {u₂, y₂, v₂} := by
          simpa using congrArg (fun s : Finset V ↦ (s : Set V)) heq
        have hcol : IsCollinearTriple G ({u₁, y₁, v₁} : Set V) := ⟨u₁, y₁, v₁, rfl, hbet₁⟩
        have hy : y₁ = y₂ :=
          hcol.existsUnique_middle.unique ⟨u₁, v₁, rfl, hbet₁⟩ ⟨u₂, v₂, hset, hbet₂⟩
        subst hy
        have hpair : (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
          have hset' : ({u₁, y₁, v₁} : Set V) = {y₁, u₂, v₂} := by
            rw [hset]
            ext w
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            tauto
          exact eq_pair_of_triple_eq hset' hbet₁.1 hbet₁.2.1 hbet₁.2.2.1
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Prod.ext Sym2.eq_swap rfl
  · rw [mem_collinearTriples] at ht
    rcases ht.2 with ⟨x, y, z, hset, hxyz⟩
    refine ⟨(s(x, z), y), ?_, ?_⟩
    · simp only [S, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        and_true, Sym2.mk_isDiag_iff]
      exact ⟨hxyz.2.2.1, hxyz⟩
    · ext w
      have hw : w ∈ (t : Set V) ↔ w ∈ ({x, y, z} : Set V) := by rw [hset]
      simpa using hw.symm

/-- For a connected finite graph `G`, the sum of the interval index and the number of
non-collinear triples equals `|V|.choose 2 + |V|.choose 3`. -/
theorem Connected.intervalIndex_add_noncollinearCount (hG : G.Connected) :
    intervalIndex G + noncollinearCount G =
      (Fintype.card V).choose 2 + (Fintype.card V).choose 3 := by
  rw [Connected.intervalIndex_eq_choose_add_collinearCount hG, add_assoc,
    collinearCount_add_noncollinearCount]

/-- Subtraction form of the interval-index identity for connected finite graphs. -/
theorem Connected.intervalIndex_eq_choose_sub_noncollinearCount (hG : G.Connected) :
    intervalIndex G =
      (Fintype.card V).choose 2 + (Fintype.card V).choose 3 - noncollinearCount G := by
  have h := Connected.intervalIndex_add_noncollinearCount hG
  omega

end IntervalIndex

section Isomorphism

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphisms map geodesic intervals to geodesic intervals. -/
@[simp]
theorem Iso.geodesicInterval (e : G ≃g H) (u v : V) :
    geodesicInterval H (e u) (e v) = e '' geodesicInterval G u v := by
  ext w
  obtain ⟨y, rfl⟩ := e.surjective w
  simp [Iso.reachable_iff, e.injective.mem_set_image]

/-- Graph isomorphisms preserve and reflect strict geodesic betweenness. -/
@[simp]
theorem Iso.isGeodesicBetween_iff (e : G ≃g H) (x y z : V) :
    IsGeodesicBetween H (e x) (e y) (e z) ↔ IsGeodesicBetween G x y z := by
  simp [isGeodesicBetween_def, e.injective.eq_iff, Iso.reachable_iff]

/-- Graph isomorphisms preserve and reflect collinear triples. -/
@[simp]
theorem Iso.isCollinearTriple_iff (e : G ≃g H) (s : Set V) :
    IsCollinearTriple H (e '' s) ↔ IsCollinearTriple G s := by
  constructor
  · rintro ⟨x', y', z', hset, hbet⟩
    obtain ⟨x, rfl⟩ := e.surjective x'
    obtain ⟨y, rfl⟩ := e.surjective y'
    obtain ⟨z, rfl⟩ := e.surjective z'
    refine ⟨x, y, z, ?_, (Iso.isGeodesicBetween_iff e x y z).mp hbet⟩
    apply e.injective.image_injective
    simpa [Set.image_insert_eq, Set.image_singleton] using hset
  · rintro ⟨x, y, z, rfl, hbet⟩
    refine ⟨e x, e y, e z, ?_, (Iso.isGeodesicBetween_iff e x y z).mpr hbet⟩
    simp [Set.image_insert_eq, Set.image_singleton]

/-- Graph isomorphisms preserve the interval index. -/
theorem Iso.intervalIndex_eq (e : G ≃g H) [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] :
    intervalIndex H = intervalIndex G := by
  rw [intervalIndex_def, intervalIndex_def]
  refine (Finset.sum_nbij (Sym2.map e) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
    (fun q hq ↦ ?_) (fun p _ ↦ ?_)).symm
  · induction p using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.map_mk,
        Sym2.mk_isDiag_iff] at hp ⊢
      exact e.injective.ne hp
  · exact Sym2.map.injective e.injective h
  · induction q using Sym2.ind with
    | _ u' v' =>
      obtain ⟨u, rfl⟩ := e.surjective u'
      obtain ⟨v, rfl⟩ := e.surjective v'
      have huv : u ≠ v := by
        simpa [Sym2.mk_isDiag_iff, e.injective.eq_iff] using hq
      exact ⟨s(u, v), by simp [Sym2.mk_isDiag_iff, huv], rfl⟩
  · induction p using Sym2.ind with
    | _ u v =>
      simp only [Sym2.map_mk, Sym2.lift_mk, Iso.geodesicInterval e,
        Set.ncard_image_of_injective _ e.injective]

/-- Graph isomorphisms preserve the number of collinear triples. -/
theorem Iso.collinearCount_eq (e : G ≃g H) [Fintype V] [Fintype W] :
    collinearCount H = collinearCount G := by
  rw [collinearCount_def, collinearCount_def]
  refine (Finset.card_bij (fun t _ ↦ t.map e.toEquiv.toEmbedding)
    (fun t ht ↦ ?_) (fun t₁ _ t₂ _ h ↦ ?_) (fun s hs ↦ ?_)).symm
  · rw [mem_collinearTriples] at ht ⊢
    refine ⟨by simpa using ht.1, ?_⟩
    simpa [Finset.coe_map] using (Iso.isCollinearTriple_iff e (t : Set V)).mpr ht.2
  · exact Finset.map_injective _ h
  · rw [mem_collinearTriples] at hs
    refine ⟨s.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · rw [mem_collinearTriples]
      refine ⟨by simpa using hs.1, ?_⟩
      have hcol := (Iso.isCollinearTriple_iff e.symm (s : Set W)).mpr hs.2
      simpa [Finset.coe_map] using hcol
    · ext w
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨v, ⟨w', hw', rfl⟩, rfl⟩
        simpa using hw'
      · intro hw
        exact ⟨e.symm w, ⟨w, hw, rfl⟩, by simp⟩

/-- Graph isomorphisms preserve the number of non-collinear triples. -/
theorem Iso.noncollinearCount_eq (e : G ≃g H) [Fintype V] [Fintype W] :
    noncollinearCount H = noncollinearCount G := by
  have hG := collinearCount_add_noncollinearCount G
  have hH := collinearCount_add_noncollinearCount H
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hcol := Iso.collinearCount_eq e
  rw [hcard] at hG
  omega

end Isomorphism

section Witnesses

/-- Positive witness for `IsGeodesicBetween` on the nontrivial carrier `Fin 3`: vertex `1` lies
strictly between `0` and `2` in `pathGraph 3`. -/
theorem isGeodesicBetween_pathGraph_three :
    IsGeodesicBetween (pathGraph 3) 0 1 2 := by
  have h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  have h02 : ¬ (pathGraph 3).Adj 0 2 := by simp [pathGraph_adj]
  have hd01 : (pathGraph 3).dist 0 1 = 1 := dist_eq_one_iff_adj.mpr h01
  have hd12 : (pathGraph 3).dist 1 2 = 1 := dist_eq_one_iff_adj.mpr h12
  have hd02_le : (pathGraph 3).dist 0 2 ≤ 2 :=
    dist_le (Walk.cons h01 (Walk.cons h12 Walk.nil))
  have hd02_gt : 1 < (pathGraph 3).dist 0 2 :=
    (h01.reachable.trans h12.reachable).one_lt_dist_of_ne_of_not_adj (by decide) h02
  rw [isGeodesicBetween_iff_dist]
  refine ⟨by decide, by decide, by decide, h01.reachable, h12.reachable, by omega⟩

/-- Negative witness for `IsGeodesicBetween` on `Fin 3`: no vertex lies strictly between `0` and
`2` in the complete graph `⊤ : SimpleGraph (Fin 3)`. -/
theorem not_isGeodesicBetween_top_fin_three :
    ¬ IsGeodesicBetween (⊤ : SimpleGraph (Fin 3)) 0 1 2 :=
  fun h ↦ h.not_adj (by simp)

/-- Positive witness for `IsCollinearTriple` on `Fin 3`: all three vertices of `pathGraph 3`
form a collinear triple. -/
theorem isCollinearTriple_pathGraph_three_univ :
    IsCollinearTriple (pathGraph 3) Set.univ := by
  refine ⟨0, 1, 2, ?_, isGeodesicBetween_pathGraph_three⟩
  ext x
  fin_cases x <;> simp

/-- Negative witness for `IsCollinearTriple` on `Fin 3`: the three vertices of the complete graph
`⊤ : SimpleGraph (Fin 3)` do not form a collinear triple. -/
theorem not_isCollinearTriple_top_fin_three_univ :
    ¬ IsCollinearTriple (⊤ : SimpleGraph (Fin 3)) Set.univ := by
  rintro ⟨x, y, z, -, h⟩
  exact h.not_adj h.2.2.1

end Witnesses

end PaperLib.SimpleGraph
