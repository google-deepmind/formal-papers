/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.BlockGraph.Basic
public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension

/-!
# Maximal Neighbors, Mixed Metric Generators, and Block Graphs

This module develops maximal neighbors of vertices in simple graphs
(`PaperLib.SimpleGraph.IsMaximalNeighbor` and `PaperLib.SimpleGraph.HasMaximalNeighbor`), their
closed-neighborhood and simplicial characterizations, cut-vertex and degree-one obstructions, the
exact characterization of graphs whose mixed metric dimension equals `|V|` (Kelenc, Kuziak,
Taranenko, and Yero), and the resulting dichotomy between cut vertices and simplicial vertices with
maximal neighbors in block graphs, all proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.SimpleGraph.IsMaximalNeighbor`: `y` is a maximal neighbor of `x` in `G` if `G.Adj x y`
  and every neighbor `z ≠ y` of `x` is also adjacent to `y`.
* `PaperLib.SimpleGraph.HasMaximalNeighbor`: `x` possesses at least one maximal neighbor in `G`.

## Main results

* `PaperLib.SimpleGraph.isMaximalNeighbor_iff_neighborSet_subset_closedNeighborSet`,
  `PaperLib.SimpleGraph.isMaximalNeighbor_iff_closedNeighborSet_subset_closedNeighborSet`,
  `PaperLib.SimpleGraph.IsSimplicial.isMaximalNeighbor_of_adj`,
  `PaperLib.SimpleGraph.not_hasMaximalNeighbor_of_adj_degree_one`.
* `PaperLib.SimpleGraph.IsCutVertex.not_hasMaximalNeighbor`: no cut vertex has a maximal neighbor.
* `PaperLib.SimpleGraph.mem_of_isMixedMetricGenerator_of_hasMaximalNeighbor`,
  `PaperLib.SimpleGraph.isMixedMetricGenerator_compl_singleton_of_not_hasMaximalNeighbor`,
  `PaperLib.SimpleGraph.mixedMetricDim_eq_card_iff_forall_hasMaximalNeighbor`.
* `PaperLib.SimpleGraph.IsBlockGraph.isSimplicial_of_not_isCutVertex`,
  `PaperLib.SimpleGraph.IsBlockGraph.hasMaximalNeighbor_of_not_isCutVertex`,
  `PaperLib.SimpleGraph.IsBlockGraph.hasMaximalNeighbor_iff_not_isCutVertex`,
  `PaperLib.SimpleGraph.IsBlockGraph.eq_top_iff_forall_not_isCutVertex`,
  `PaperLib.SimpleGraph.IsBlockGraph.mixedMetricDim_eq_card_iff_forall_not_isCutVertex`,
  `PaperLib.SimpleGraph.IsBlockGraph.mixedMetricDim_eq_card_iff_eq_top`.

## References

* A. Kelenc, D. Kuziak, A. Taranenko, and I. G. Yero, "Mixed metric dimension of graphs,"
  *Applied Mathematics and Computation* **314** (2017), 429–438,
  doi:10.1016/j.amc.2017.07.027.
* J. Sedlar and R. Škrekovski, "Mixed metric dimension of graphs with edge disjoint cycles,"
  *Discrete Applied Mathematics* **300** (2021), 1–8, doi:10.1016/j.dam.2021.05.004.
* G. Chartrand, L. Eroh, M. A. Johnson, and O. R. Oellermann, "Resolvability in graphs and the
  metric dimension of a graph," *Discrete Applied Mathematics* **105** (2000), 99–113,
  doi:10.1016/s0166-218x(00)00198-0.
* Ali Ghalavand, Sandi Klavžar, Mostafa Tavakoli, *Graphs whose mixed metric dimension is equal
  to their order*, arXiv:2305.19620 (2023) (source licensed under CC BY 4.0).

## Tags

simple graph, maximal neighbor, mixed metric dimension, cut vertex, block graph, simplicial vertex
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Maximal Neighbors -/

section MaximalNeighbor

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A vertex `y` is a **maximal neighbor** of `x` in `G` if `x` and `y` are adjacent and every
neighbor `z ≠ y` of `x` is also adjacent to `y` (equivalently, `N_G[x] ⊆ N_G[y]`). -/
@[expose]
def IsMaximalNeighbor (G : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∧ ∀ ⦃z : V⦄, G.Adj x z → z ≠ y → G.Adj y z

/-- Definitional expansion of `PaperLib.SimpleGraph.IsMaximalNeighbor`. -/
theorem isMaximalNeighbor_def (G : SimpleGraph V) (x y : V) :
    IsMaximalNeighbor G x y = (G.Adj x y ∧ ∀ ⦃z : V⦄, G.Adj x z → z ≠ y → G.Adj y z) :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsMaximalNeighbor`. -/
@[grind =]
theorem isMaximalNeighbor_iff {x y : V} :
    IsMaximalNeighbor G x y ↔ G.Adj x y ∧ ∀ ⦃z : V⦄, G.Adj x z → z ≠ y → G.Adj y z :=
  Iff.rfl

/-- A vertex `x` has a **maximal neighbor** in `G` if some neighbor `y` of `x` satisfies
`IsMaximalNeighbor G x y`. -/
@[expose]
def HasMaximalNeighbor (G : SimpleGraph V) (x : V) : Prop :=
  ∃ y : V, IsMaximalNeighbor G x y

/-- Definitional expansion of `PaperLib.SimpleGraph.HasMaximalNeighbor`. -/
theorem hasMaximalNeighbor_def (G : SimpleGraph V) (x : V) :
    HasMaximalNeighbor G x = ∃ y : V, IsMaximalNeighbor G x y :=
  rfl

-- `@[simp]` omitted on `hasMaximalNeighbor_iff` so `not_hasMaximalNeighbor_bot` stays in `simpNF`.
/-- Logical characterization of `PaperLib.SimpleGraph.HasMaximalNeighbor`. -/
@[grind =]
theorem hasMaximalNeighbor_iff {x : V} :
    HasMaximalNeighbor G x ↔ ∃ y : V, IsMaximalNeighbor G x y :=
  Iff.rfl

/-- A maximal neighbor `y` of `x` is adjacent to `x`. -/
theorem IsMaximalNeighbor.adj {x y : V} (h : IsMaximalNeighbor G x y) : G.Adj x y :=
  h.1

/-- If `y` is a maximal neighbor of `x`, every neighbor `z ≠ y` of `x` is adjacent to `y`. -/
theorem IsMaximalNeighbor.adj_of_adj_ne {x y z : V} (h : IsMaximalNeighbor G x y)
    (hxz : G.Adj x z) (hzy : z ≠ y) : G.Adj y z :=
  h.2 hxz hzy

/-- A vertex is distinct from any of its maximal neighbors. -/
theorem IsMaximalNeighbor.ne {x y : V} (h : IsMaximalNeighbor G x y) : x ≠ y :=
  h.adj.ne

/-- A vertex `y` is a maximal neighbor of `x` if and only if `G.Adj x y` and the open neighborhood
`G.neighborSet x` is contained in the closed neighborhood `G.closedNeighborSet y`. -/
theorem isMaximalNeighbor_iff_neighborSet_subset_closedNeighborSet {x y : V} :
    IsMaximalNeighbor G x y ↔ G.Adj x y ∧ G.neighborSet x ⊆ G.closedNeighborSet y := by
  rw [isMaximalNeighbor_iff, Set.subset_def]
  refine and_congr_right fun _ ↦ ⟨fun h z hxz ↦ ?_, fun h z hxz hzy ↦ ?_⟩
  · rw [mem_closedNeighborSet]
    by_cases hzy : z = y
    · exact Or.inl hzy
    · exact Or.inr (h ((mem_neighborSet G x z).mp hxz) hzy)
  · rcases (mem_closedNeighborSet G y z).mp (h z ((mem_neighborSet G x z).mpr hxz)) with rfl | hyz
    · exact (hzy rfl).elim
    · exact hyz

/-- A vertex `y` is a maximal neighbor of `x` if and only if `G.Adj x y` and the closed
neighborhood `G.closedNeighborSet x` is contained in `G.closedNeighborSet y`. -/
theorem isMaximalNeighbor_iff_closedNeighborSet_subset_closedNeighborSet {x y : V} :
    IsMaximalNeighbor G x y ↔ G.Adj x y ∧ G.closedNeighborSet x ⊆ G.closedNeighborSet y := by
  rw [isMaximalNeighbor_iff_neighborSet_subset_closedNeighborSet]
  refine and_congr_right fun hxy ↦ ⟨fun hsub z hz ↦ ?_,
    fun hsub ↦ (G.neighborSet_subset_closedNeighborSet x).trans hsub⟩
  rcases (mem_closedNeighborSet G x z).mp hz with rfl | hxz
  · exact (mem_closedNeighborSet G y _).mpr (Or.inr hxy.symm)
  · exact hsub ((mem_neighborSet G _ z).mpr hxz)

/-- If `y` is a maximal neighbor of `x`, then `G.closedNeighborSet x ⊆ G.closedNeighborSet y`. -/
theorem IsMaximalNeighbor.closedNeighborSet_subset {x y : V} (h : IsMaximalNeighbor G x y) :
    G.closedNeighborSet x ⊆ G.closedNeighborSet y :=
  (isMaximalNeighbor_iff_closedNeighborSet_subset_closedNeighborSet.mp h).2

/-- Graph isomorphisms preserve and reflect maximal neighbors. -/
theorem Iso.isMaximalNeighbor_iff (e : G ≃g H) {x y : V} :
    IsMaximalNeighbor H (e x) (e y) ↔ IsMaximalNeighbor G x y := by
  refine ⟨fun h ↦ ⟨e.map_adj_iff.mp h.1, fun z hxz hzy ↦
    e.map_adj_iff.mp (h.2 (e.map_adj_iff.mpr hxz) (e.injective.ne hzy))⟩, fun h ↦ ?_⟩
  refine ⟨e.map_adj_iff.mpr h.1, fun w hxw hwy ↦ ?_⟩
  obtain ⟨z, rfl⟩ := e.surjective w
  exact e.map_adj_iff.mpr (h.2 (e.map_adj_iff.mp hxw) fun hzy ↦ hwy (congrArg e hzy))

/-- Graph isomorphisms preserve and reflect the existence of a maximal neighbor. -/
theorem Iso.hasMaximalNeighbor_iff (e : G ≃g H) {x : V} :
    HasMaximalNeighbor H (e x) ↔ HasMaximalNeighbor G x := by
  rw [PaperLib.SimpleGraph.hasMaximalNeighbor_iff, PaperLib.SimpleGraph.hasMaximalNeighbor_iff]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ⟨e y, (Iso.isMaximalNeighbor_iff e).mpr hy⟩⟩
  obtain ⟨y, rfl⟩ := e.surjective w
  exact ⟨y, (Iso.isMaximalNeighbor_iff e).mp hw⟩

/-- Every vertex of the complete graph `⊤` on a nontrivial vertex type has a maximal neighbor. -/
theorem hasMaximalNeighbor_top_of_nontrivial [Nontrivial V] (x : V) :
    HasMaximalNeighbor (⊤ : SimpleGraph V) x := by
  obtain ⟨y, hyx⟩ := exists_ne x
  exact ⟨y, (top_adj x y).mpr hyx.symm, fun z _ hzy ↦ (top_adj y z).mpr hzy.symm⟩

/-- No vertex of the edgeless graph `⊥` has a maximal neighbor. -/
@[simp]
theorem not_hasMaximalNeighbor_bot (x : V) : ¬ HasMaximalNeighbor (⊥ : SimpleGraph V) x := by
  rintro ⟨y, hy⟩
  exact (bot_adj x y).mp hy.adj

/-- Every neighbor of a simplicial vertex is a maximal neighbor of that vertex. -/
theorem IsSimplicial.isMaximalNeighbor_of_adj {x y : V} (hx : G.IsSimplicial x)
    (hxy : G.Adj x y) : IsMaximalNeighbor G x y :=
  ⟨hxy, fun _ hxz hzy ↦ isSimplicial_iff.mp hx hxy hxz hzy.symm⟩

/-- A simplicial vertex possessing at least one neighbor has a maximal neighbor. -/
theorem IsSimplicial.hasMaximalNeighbor_of_adj {x y : V} (hx : G.IsSimplicial x)
    (hxy : G.Adj x y) : HasMaximalNeighbor G x :=
  ⟨y, IsSimplicial.isMaximalNeighbor_of_adj hx hxy⟩

/-- In a locally finite graph, a vertex `v` of degree at least `2` adjacent to a leaf `u` of degree
`1` has no maximal neighbor. -/
theorem not_hasMaximalNeighbor_of_adj_degree_one [G.LocallyFinite] {v u : V}
    (hvu : G.Adj v u) (hu : G.degree u = 1) (hv : 2 ≤ G.degree v) :
    ¬ HasMaximalNeighbor G v := by
  rintro ⟨y, hy⟩
  obtain ⟨w₀, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hu
  have hv_eq : v = w₀ := huniq v hvu.symm
  by_cases huy : u = y
  · subst huy
    have hlt : 1 < (G.neighborFinset v).card := by
      rw [card_neighborFinset_eq_degree]
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
    have hneq : ∃ z ∈ G.neighborFinset v, z ≠ u := by
      by_cases hau : a = u
      · exact ⟨b, hb, fun hbu ↦ hab (hau.trans hbu.symm)⟩
      · exact ⟨a, ha, hau⟩
    obtain ⟨z, hz, hzu⟩ := hneq
    have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp hz
    have huz : G.Adj u z := hy.adj_of_adj_ne hvz hzu
    exact hvz.ne' ((huniq z huz).trans hv_eq.symm)
  · have hyu : G.Adj y u := hy.adj_of_adj_ne hvu huy
    exact hy.ne (hv_eq.trans (huniq y hyu.symm).symm)

end MaximalNeighbor

/-! ### 2. Cut Vertices Have No Maximal Neighbor -/

section CutVertex

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_walk_avoid_of_adj_of_isMaximalNeighbor {v y a w : V}
    (hy : IsMaximalNeighbor G v y) (hav : G.Adj a v) (hvw : G.Adj v w) :
    ∃ r : G.Walk a w, v ∉ r.support := by
  by_cases haw : a = w
  · subst haw
    exact ⟨.nil, by simp [hav.ne']⟩
  · by_cases hay : a = y
    · subst hay
      have hyw : G.Adj a w := hy.adj_of_adj_ne hvw (Ne.symm haw)
      exact ⟨hyw.toWalk, by simp [hav.ne', hvw.ne]⟩
    · by_cases hwy : w = y
      · subst hwy
        have hay_adj : G.Adj a w := (hy.adj_of_adj_ne hav.symm hay).symm
        exact ⟨hay_adj.toWalk, by simp [hav.ne', hvw.ne]⟩
      · have hay_adj : G.Adj a y := (hy.adj_of_adj_ne hav.symm hay).symm
        have hyw_adj : G.Adj y w := hy.adj_of_adj_ne hvw hwy
        exact ⟨Walk.cons hay_adj (Walk.cons hyw_adj .nil), by simp [hav.ne', hy.ne, hvw.ne]⟩

private lemma exists_walk_notMem_support_aux {v y : V} (hy : IsMaximalNeighbor G v y) :
    ∀ (n : ℕ) {a b : V} (p : G.Walk a b),
      p.length = n → a ≠ v → b ≠ v → ∃ q : G.Walk a b, v ∉ q.support := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b p hlen hav hbv
    cases p with
    | nil => exact ⟨.nil, by simp [hav.symm]⟩
    | @cons _ u _ hau p₁ =>
      by_cases huv : u = v
      · subst huv
        cases p₁ with
        | nil => exact (hbv rfl).elim
        | @cons _ w _ hvw p₂ =>
          have hlt : p₂.length < n := by
            simp only [Walk.length_cons] at hlen
            omega
          obtain ⟨q₂, hq₂⟩ := ih p₂.length hlt p₂ rfl hvw.ne' hbv
          obtain ⟨r, hr⟩ := exists_walk_avoid_of_adj_of_isMaximalNeighbor hy hau hvw
          exact ⟨r.append q₂, fun hmem ↦ ((Walk.mem_support_append_iff r q₂).mp hmem).elim hr hq₂⟩
      · have hlt : p₁.length < n := by
          simp only [Walk.length_cons] at hlen
          omega
        obtain ⟨q₁, hq₁⟩ := ih p₁.length hlt p₁ rfl huv hbv
        exact ⟨Walk.cons hau q₁, by simp [hav.symm, hq₁]⟩

/-- No cut vertex of a simple graph has a maximal neighbor. -/
theorem IsCutVertex.not_hasMaximalNeighbor {v : V} (hv : G.IsCutVertex v) :
    ¬ HasMaximalNeighbor G v := by
  rintro ⟨y, hy⟩
  obtain ⟨a, b, hav, hbv, ⟨p⟩, hall⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hv
  obtain ⟨q, hq⟩ := exists_walk_notMem_support_aux hy p.length p rfl hav hbv
  exact hq (hall q)

end CutVertex

/-! ### 3. Mixed Metric Generators and Full Mixed Metric Dimension -/

section MixedMetricGenerator

variable {V : Type*}

private lemma edist_le_of_isMaximalNeighbor {G : SimpleGraph V} {v y w : V}
    (hy : IsMaximalNeighbor G v y) (hwv : w ≠ v) : G.edist w y ≤ G.edist w v := by
  by_cases htop : G.edist w v = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    obtain ⟨p, hp⟩ := G.exists_walk_of_edist_eq_coe hn.symm
    have hrev : p.reverse.length = n := by simpa using hp
    cases hprev : p.reverse with
    | nil => exact (hwv rfl).elim
    | @cons _ u _ hvu q =>
      rw [hprev, Walk.length_cons] at hrev
      rw [← hn]
      by_cases huy : u = y
      · subst huy
        calc
          G.edist w u ≤ (q.reverse.length : ℕ∞) := G.edist_le q.reverse
          _ = (q.length : ℕ∞) := by simp
          _ ≤ (n : ℕ∞) := Nat.cast_le.mpr (by omega)
      · have hyu : G.Adj y u := hy.adj_of_adj_ne hvu huy
        calc
          G.edist w y ≤ ((Walk.cons hyu q).reverse.length : ℕ∞) :=
            G.edist_le (Walk.cons hyu q).reverse
          _ = (n : ℕ∞) := by simp [hrev]

/-- Every vertex possessing a maximal neighbor belongs to every mixed metric generator of `G`. -/
theorem mem_of_isMixedMetricGenerator_of_hasMaximalNeighbor {G : SimpleGraph V} {v : V}
    (hv : HasMaximalNeighbor G v) {S : Set V} (hS : G.IsMixedMetricGenerator S) : v ∈ S := by
  obtain ⟨y, hy⟩ := hv
  let e : G.edgeSet := ⟨s(v, y), hy.adj⟩
  obtain ⟨w, hwS, hdiff⟩ := (G.isMixedMetricGenerator_def S).mp hS
    (Sum.inl_ne_inr (a := y) (b := e))
  have hwv : w = v := by
    by_contra hne
    exact hdiff (by simp [e, min_eq_right (edist_le_of_isMaximalNeighbor hy hne)])
  exact hwv ▸ hwS

private lemma sep_vertex_edge_of_not_hasMaximalNeighbor {G : SimpleGraph V} {v : V}
    (hv : ¬ HasMaximalNeighbor G v) (a : V) (e : G.edgeSet) :
    ∃ w ∈ ({v}ᶜ : Set V), G.elemEDist w (.inl a) ≠ G.elemEDist w (.inr e) := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ p q =>
    have hpq : G.Adj p q := hs
    by_cases hae : a ∈ s(p, q)
    · have hex : ∃ b : V, G.Adj a b ∧ s(p, q) = s(a, b) := by
        rcases Sym2.mem_iff.mp hae with rfl | rfl
        · exact ⟨q, hpq, rfl⟩
        · exact ⟨p, hpq.symm, Sym2.eq_swap⟩
      obtain ⟨b, hab, heq⟩ := hex
      by_cases hbv : b = v
      · subst hbv
        have hnmax : ¬ IsMaximalNeighbor G b a := fun h ↦ hv ⟨a, h⟩
        rw [isMaximalNeighbor_iff] at hnmax
        push Not at hnmax
        obtain ⟨z, hbz, hza, hnadj⟩ := hnmax hab.symm
        have h1 : 1 ≤ G.edist z a := Order.one_le_iff_pos.mpr (edist_pos_of_ne hza)
        have hne1 : G.edist z a ≠ 1 :=
          mt edist_eq_one_iff_adj.mp fun hza_adj ↦ hnadj hza_adj.symm
        have hzb : G.edist z b = 1 := edist_eq_one_iff_adj.mpr hbz.symm
        exact ⟨z, hbz.ne', by simp [heq, hzb, min_eq_right h1, hne1]⟩
      · refine ⟨b, hbv, ?_⟩
        simp [heq, (edist_pos_of_ne hab.ne').ne']
    · by_cases hav : a = v
      · subst hav
        have hpv : p ≠ a := fun hpa ↦ hae (by simp [hpa])
        exact ⟨p, hpv, by simp [(edist_pos_of_ne hpv).ne']⟩
      · refine ⟨a, hav, ?_⟩
        simp only [elemEDist_inl, edist_self, elemEDist_inr, ne_eq]
        exact fun h ↦ hae ((G.edgeEDist_eq_zero_iff).mp h.symm)

private lemma exists_ne_mem_xor_of_ne_edgeSet {G : SimpleGraph V} (v : V) {e₁ e₂ : G.edgeSet}
    (hne : e₁ ≠ e₂) :
    ∃ w : V, w ≠ v ∧ ((w ∈ e₁.val ∧ w ∉ e₂.val) ∨ (w ∈ e₂.val ∧ w ∉ e₁.val)) := by
  by_contra hnot
  have hiff : ∀ w : V, w ≠ v → (w ∈ e₁.val ↔ w ∈ e₂.val) := by
    intro w hwv
    exact ⟨fun h1 ↦ by_contra fun h2 ↦ hnot ⟨w, hwv, Or.inl ⟨h1, h2⟩⟩,
      fun h2 ↦ by_contra fun h1 ↦ hnot ⟨w, hwv, Or.inr ⟨h2, h1⟩⟩⟩
  have hthree : ∀ {s₁ s₂ : Sym2 V}, s₁ ∈ G.edgeSet → s₂ ∈ G.edgeSet →
      v ∈ s₁ → v ∉ s₂ → (∀ w, w ≠ v → (w ∈ s₁ ↔ w ∈ s₂)) → False := by
    intro s₁ s₂ _ hs₂ hv₁ hv₂ hsame
    induction s₁ using Sym2.ind with
    | _ a b =>
      induction s₂ using Sym2.ind with
      | _ c d =>
        have hcd : c ≠ d := hs₂.ne
        have hcv : c ≠ v := fun h ↦ hv₂ (by simp [h])
        have hdv : d ≠ v := fun h ↦ hv₂ (by simp [h])
        have hc₁ : c = a ∨ c = b := Sym2.mem_iff.mp ((hsame c hcv).mpr (by simp))
        have hd₁ : d = a ∨ d = b := Sym2.mem_iff.mp ((hsame d hdv).mpr (by simp))
        have hv₁' : v = a ∨ v = b := Sym2.mem_iff.mp hv₁
        rcases hc₁ with rfl | rfl <;> rcases hd₁ with rfl | rfl <;> rcases hv₁' with rfl | rfl
        all_goals first | exact hcd rfl | exact hcv rfl | exact hdv rfl
  apply hne
  apply Subtype.ext
  apply Sym2.ext
  intro w
  by_cases hwv : w = v
  · subst hwv
    exact ⟨fun hv₁ ↦ by_contra fun hv₂ ↦ hthree e₁.property e₂.property hv₁ hv₂ hiff,
      fun hv₂ ↦ by_contra fun hv₁ ↦ hthree e₂.property e₁.property hv₂ hv₁ fun u hu ↦
          (hiff u hu).symm⟩
  · exact hiff w hwv

/-- If `v` has no maximal neighbor in `G`, then `{v}ᶜ` is a mixed metric generator of `G`. -/
theorem isMixedMetricGenerator_compl_singleton_of_not_hasMaximalNeighbor {G : SimpleGraph V}
    {v : V} (hv : ¬ HasMaximalNeighbor G v) : G.IsMixedMetricGenerator ({v}ᶜ : Set V) := by
  rw [isMixedMetricGenerator_def]
  rintro (a | e₁) (b | e₂) hxy
  · have hab : a ≠ b := fun h ↦ hxy (congrArg Sum.inl h)
    by_cases hav : a = v
    · subst hav
      exact ⟨b, hab.symm, by simp [(edist_pos_of_ne hab.symm).ne']⟩
    · exact ⟨a, hav, by simp [(edist_pos_of_ne hab).ne]⟩
  · exact sep_vertex_edge_of_not_hasMaximalNeighbor hv a e₂
  · obtain ⟨w, hw, hdiff⟩ := sep_vertex_edge_of_not_hasMaximalNeighbor hv b e₁
    exact ⟨w, hw, hdiff.symm⟩
  · have hne : e₁ ≠ e₂ := fun h ↦ hxy (congrArg Sum.inr h)
    obtain ⟨w, hwv, (⟨hw₁, hw₂⟩ | ⟨hw₂, hw₁⟩)⟩ := exists_ne_mem_xor_of_ne_edgeSet v hne
    · refine ⟨w, hwv, ?_⟩
      simp only [elemEDist_inr, (G.edgeEDist_eq_zero_iff).mpr hw₁, ne_eq]
      exact fun h ↦ hw₂ ((G.edgeEDist_eq_zero_iff).mp h.symm)
    · refine ⟨w, hwv, ?_⟩
      simp only [elemEDist_inr, (G.edgeEDist_eq_zero_iff).mpr hw₂, ne_eq]
      exact fun h ↦ hw₁ ((G.edgeEDist_eq_zero_iff).mp h)

/-- On any finite vertex type `V`, a simple graph `G` satisfies `G.mixedMetricDim = Fintype.card V`
if and only if every vertex of `G` has a maximal neighbor. -/
theorem mixedMetricDim_eq_card_iff_forall_hasMaximalNeighbor [Fintype V] (G : SimpleGraph V) :
    G.mixedMetricDim = Fintype.card V ↔ ∀ v : V, HasMaximalNeighbor G v := by
  refine ⟨fun hdim v ↦ by_contra fun hv ↦ ?_, fun hall ↦ le_antisymm G.mixedMetricDim_le_card ?_⟩
  · classical
    have hcoe : ((Finset.univ.erase v : Finset V) : Set V) = ({v}ᶜ : Set V) := by
      ext x
      simp
    have hgen : G.IsMixedMetricGenerator ((Finset.univ.erase v : Finset V) : Set V) :=
      hcoe ▸ isMixedMetricGenerator_compl_singleton_of_not_hasMaximalNeighbor hv
    have hle := mixedMetricDim_le_of_isMixedMetricGenerator hgen
    rw [hdim, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hle
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  · obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_mixedMetricDim
    have hsub : Finset.univ ⊆ S := fun v _ ↦
      mem_of_isMixedMetricGenerator_of_hasMaximalNeighbor (hall v) hS
    simpa [hcard] using Finset.card_le_card hsub

end MixedMetricGenerator

/-! ### 4. Simplicial Non-Cut Vertices and Maximal Neighbors in Block Graphs -/

section BlockGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Every non-cut vertex of a block graph is simplicial. -/
theorem IsBlockGraph.isSimplicial_of_not_isCutVertex (hG : IsBlockGraph G) {v : V}
    (hv : ¬ G.IsCutVertex v) : G.IsSimplicial v := by
  rw [isSimplicial_iff]
  obtain ⟨B, ⟨hB, _⟩, huniq⟩ := not_isCutVertex_iff_existsUnique_isBlock_mem.mp hv
  intro x hx y hy hxy
  obtain ⟨B₁, hB₁, hvx⟩ := ((mem_neighborSet G v x).mp hx).exists_isBlock_superset_pair
  obtain ⟨B₂, hB₂, hvy⟩ := ((mem_neighborSet G v y).mp hy).exists_isBlock_superset_pair
  have hB₁_eq : B₁ = B := huniq B₁ ⟨hB₁, hvx (Set.mem_insert v {x})⟩
  have hB₂_eq : B₂ = B := huniq B₂ ⟨hB₂, hvy (Set.mem_insert v {y})⟩
  have hxB : x ∈ B := hB₁_eq ▸ hvx (Set.mem_insert_of_mem v (Set.mem_singleton x))
  have hyB : y ∈ B := hB₂_eq ▸ hvy (Set.mem_insert_of_mem v (Set.mem_singleton y))
  exact hG.isClique_of_isBlock hB hxB hyB hxy

/-- On a nontrivial vertex type, every non-cut vertex of a block graph has a maximal neighbor. -/
theorem IsBlockGraph.hasMaximalNeighbor_of_not_isCutVertex [Nontrivial V]
    (hG : IsBlockGraph G) {v : V} (hv : ¬ G.IsCutVertex v) : HasMaximalNeighbor G v := by
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨p⟩ := hG.connected v u
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ y _ hvy _ =>
    exact IsSimplicial.hasMaximalNeighbor_of_adj
      (IsBlockGraph.isSimplicial_of_not_isCutVertex hG hv) hvy

/-- On a nontrivial vertex type, a vertex of a block graph has a maximal neighbor if and only if
it is not a cut vertex. -/
theorem IsBlockGraph.hasMaximalNeighbor_iff_not_isCutVertex [Nontrivial V]
    (hG : IsBlockGraph G) {v : V} : HasMaximalNeighbor G v ↔ ¬ G.IsCutVertex v :=
  ⟨fun h hv ↦ IsCutVertex.not_hasMaximalNeighbor hv h,
    IsBlockGraph.hasMaximalNeighbor_of_not_isCutVertex hG⟩

/-- A block graph equals the complete graph `⊤` if and only if it has no cut vertices. -/
theorem IsBlockGraph.eq_top_iff_forall_not_isCutVertex (hG : IsBlockGraph G) :
    G = ⊤ ↔ ∀ v : V, ¬ G.IsCutVertex v := by
  refine ⟨?_, fun hall ↦ ?_⟩
  · rintro rfl v hv
    obtain ⟨a, _, hav, -⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hv
    have : Nontrivial V := ⟨⟨a, v, hav⟩⟩
    exact IsCutVertex.not_hasMaximalNeighbor hv (hasMaximalNeighbor_top_of_nontrivial v)
  · ext x y
    refine ⟨fun hxy ↦ (top_adj x y).mpr hxy.ne, fun hxy ↦ ?_⟩
    have hne : x ≠ y := (top_adj x y).mp hxy
    obtain ⟨p, _, hlen⟩ := hG.connected.exists_path_of_dist x y
    cases p with
    | nil => exact (hne rfl).elim
    | @cons _ v _ hxv q =>
      cases q with
      | nil => exact hxv
      | @cons _ w _ hvw r =>
        have hsim : G.IsSimplicial v := IsBlockGraph.isSimplicial_of_not_isCutVertex hG (hall v)
        have hxw_ne : x ≠ w := fun heq ↦ by
          have hle := dist_le (r.copy heq.symm rfl)
          simp only [Walk.length_cons, Walk.length_copy] at hlen hle
          omega
        have hxw : G.Adj x w := isSimplicial_iff.mp hsim hxv.symm hvw hxw_ne
        have hle := dist_le (Walk.cons hxw r)
        simp only [Walk.length_cons] at hlen hle
        omega

/-- On a nontrivial finite vertex type, a block graph `G` satisfies
`G.mixedMetricDim = Fintype.card V` if and only if no vertex of `G` is a cut vertex. -/
theorem IsBlockGraph.mixedMetricDim_eq_card_iff_forall_not_isCutVertex [Fintype V] [Nontrivial V]
    (hG : IsBlockGraph G) :
    G.mixedMetricDim = Fintype.card V ↔ ∀ v : V, ¬ G.IsCutVertex v := by
  rw [mixedMetricDim_eq_card_iff_forall_hasMaximalNeighbor G]
  exact forall_congr' fun _ ↦ IsBlockGraph.hasMaximalNeighbor_iff_not_isCutVertex hG

/-- On a nontrivial finite vertex type, a block graph `G` satisfies
`G.mixedMetricDim = Fintype.card V` if and only if `G = ⊤`. -/
theorem IsBlockGraph.mixedMetricDim_eq_card_iff_eq_top [Fintype V] [Nontrivial V]
    (hG : IsBlockGraph G) : G.mixedMetricDim = Fintype.card V ↔ G = ⊤ :=
  (IsBlockGraph.mixedMetricDim_eq_card_iff_forall_not_isCutVertex hG).trans
    (IsBlockGraph.eq_top_iff_forall_not_isCutVertex hG).symm

end BlockGraph

/-! ### 5. Concrete Witnesses -/

section ConcreteWitnesses

variable {V : Type*}

/-- On any nontrivial finite vertex type `V`, the complete graph `completeGraph V` has mixed metric
dimension `Fintype.card V`. -/
theorem mixedMetricDim_completeGraph [Fintype V] [Nontrivial V] :
    (completeGraph V).mixedMetricDim = Fintype.card V :=
  (mixedMetricDim_eq_card_iff_forall_hasMaximalNeighbor (completeGraph V)).mpr
    hasMaximalNeighbor_top_of_nontrivial

/-- The complete graph `completeGraph (Fin 3)` has mixed metric dimension `3`. -/
theorem mixedMetricDim_completeGraph_fin_three :
    (completeGraph (Fin 3)).mixedMetricDim = 3 := by
  simpa using mixedMetricDim_completeGraph (V := Fin 3)

/-- In `pathGraph 3`, vertex `1` is a maximal neighbor of the leaf `0`. -/
theorem isMaximalNeighbor_pathGraph_three_zero_one :
    IsMaximalNeighbor (pathGraph 3) 0 1 := by
  have hobs : ∀ z : Fin 3, (pathGraph 3).Adj 0 z → z ≠ 1 → (pathGraph 3).Adj 1 z := by
    decide
  exact ⟨by decide, fun _ hz hne ↦ hobs _ hz hne⟩

/-- In `pathGraph 3`, the internal vertex `1 : Fin 3` has no maximal neighbor. -/
theorem not_hasMaximalNeighbor_pathGraph_three_one :
    ¬ HasMaximalNeighbor (pathGraph 3) (1 : Fin 3) := by
  rintro ⟨y, hy⟩
  have hobs : ∀ b : Fin 3, (pathGraph 3).Adj 1 b →
      ∃ c : Fin 3, (pathGraph 3).Adj 1 c ∧ c ≠ b ∧ ¬ (pathGraph 3).Adj b c := by
    decide
  obtain ⟨z, h1z, hzy, hnz⟩ := hobs y hy.adj
  exact hnz (hy.adj_of_adj_ne h1z hzy)

/-- The `3`-vertex path `pathGraph 3` has mixed metric dimension strictly less than `3`. -/
theorem mixedMetricDim_pathGraph_three_lt : (pathGraph 3).mixedMetricDim < 3 := by
  have hle : (pathGraph 3).mixedMetricDim ≤ 3 := by
    simpa using (pathGraph 3).mixedMetricDim_le_card
  have hne : (pathGraph 3).mixedMetricDim ≠ 3 := fun hEq ↦
    not_hasMaximalNeighbor_pathGraph_three_one
      ((mixedMetricDim_eq_card_iff_forall_hasMaximalNeighbor (pathGraph 3)).mp
        (by simpa using hEq) 1)
  omega

/-- The `3`-vertex path `pathGraph 3` has mixed metric dimension `2`. -/
theorem mixedMetricDim_pathGraph_three : (pathGraph 3).mixedMetricDim = 2 := by
  have hlt := mixedMetricDim_pathGraph_three_lt
  have hge : 2 ≤ (pathGraph 3).mixedMetricDim :=
    two_le_mixedMetricDim_of_exists_adj ⟨0, 1, by decide⟩
  omega

/-- No vertex of the `4`-cycle `cycleGraph 4` has a maximal neighbor. -/
theorem not_hasMaximalNeighbor_cycleGraph_four :
    ∀ v : Fin 4, ¬ HasMaximalNeighbor (cycleGraph 4) v := by
  intro v ⟨y, hy⟩
  have hobs : ∀ a b : Fin 4, (cycleGraph 4).Adj a b →
      ∃ c : Fin 4, (cycleGraph 4).Adj a c ∧ c ≠ b ∧ ¬ (cycleGraph 4).Adj b c := by
    decide
  obtain ⟨z, haz, hzy, hnz⟩ := hobs v y hy.adj
  exact hnz (hy.adj_of_adj_ne haz hzy)

end ConcreteWitnesses

end PaperLib.SimpleGraph
