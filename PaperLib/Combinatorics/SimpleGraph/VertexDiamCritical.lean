module

public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Vertex-Diameter-Critical Simple Graphs, Closed-Neighborhood Metrics, and Kneser Diameter

Reusable structural and extremal theory for vertex-diameter-critical simple graphs ($G - x$
increases extended diameter), closed-neighborhood characterizations of distances $\le 2$ and
iterated closed-neighborhood balls, and exact diameter and vertex-diameter-$2$-criticality of
Kneser graphs `SimpleGraph.kneserGraph`.

## Main declarations

- **Vertex-diameter-`$d$`-criticality**: `SimpleGraph.IsVertexDiamCritical`,
  `SimpleGraph.isVertexDiamCritical_def`, `SimpleGraph.IsVertexDiamCritical.connected`,
  `SimpleGraph.IsVertexDiamCritical.ediam_eq`, `SimpleGraph.IsVertexDiamCritical.diam_eq`,
  `SimpleGraph.IsVertexDiamCritical.succ_le_ediam_deleteVertex`,
  `SimpleGraph.IsVertexDiamCritical.lt_ediam_deleteVertex`,
  `SimpleGraph.IsVertexDiamCritical.nontrivial`, `SimpleGraph.IsVertexDiamCritical.map_iso`,
  `SimpleGraph.Iso.isVertexDiamCritical_iff`.
- **Closed-neighborhood distance characterizations**:
  `SimpleGraph.edist_le_two_iff_not_disjoint_closedNeighborSet`,
  `SimpleGraph.two_lt_edist_iff_disjoint_closedNeighborSet`,
  `SimpleGraph.three_le_edist_iff_disjoint_closedNeighborSet`,
  `SimpleGraph.ediam_le_two_iff_not_disjoint_closedNeighborSet`,
  `SimpleGraph.three_le_edist_deleteVertex_iff`,
  `SimpleGraph.three_le_edist_deleteVertex_iff_inter_eq_singleton`,
  `SimpleGraph.inter_closedNeighborSet_eq_singleton_iff`,
  `SimpleGraph.isVertexDiamCritical_two_iff_closedNeighborSet`,
  `SimpleGraph.edist_le_iff_mem_iterate_finsetClosedNeighborFinset`.
- **Kneser graph diameter and vertex-diameter-`$2$`-criticality**:
  `SimpleGraph.ediam_kneserGraph_of_one`,
  `SimpleGraph.not_isVertexDiamCritical_two_kneserGraph_one`,
  `SimpleGraph.ediam_kneserGraph_eq_two`,
  `SimpleGraph.isVertexDiamCritical_two_kneserGraph_iff`.
- **Concrete benchmark witnesses**:
  `SimpleGraph.isVertexDiamCritical_two_cycleGraph_five`,
  `SimpleGraph.not_isVertexDiamCritical_two_cycleGraph_four`,
  `SimpleGraph.not_isVertexDiamCritical_two_top_fin_one`,
  `SimpleGraph.not_isVertexDiamCritical_two_top_fin_three`,
  `SimpleGraph.isVertexDiamCritical_two_kneserGraph_fin_five_two`,
  `SimpleGraph.not_isVertexDiamCritical_two_kneserGraph_fin_six_two`.

## References

* Ha Thi Thu Hien, Thanh Vu, *Associated primes of the second power of closed neighborhood
  ideals of graphs*, arXiv:2507.08777 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

private lemma iso_ediam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.ediam = H.ediam :=
  le_antisymm (ediam_le_of_edist_le fun u v ↦ e.edist_eq u v ▸ edist_le_ediam)
    (ediam_le_of_edist_le fun u v ↦ e.symm.edist_eq u v ▸ edist_le_ediam)

/-! ### 1. Vertex-Diameter-`d`-Critical Simple Graphs -/

section VertexDiamCritical

variable {V W : Type*}

/-- A simple graph `G` is **vertex-diameter-`d`-critical** if `G` is connected, `G.ediam = d`, and
deleting any vertex `x` strictly increases the extended diameter to at least `(d : ℕ∞) + 1`. -/
def IsVertexDiamCritical (G : SimpleGraph V) (d : ℕ) : Prop :=
  G.Connected ∧ G.ediam = d ∧ ∀ x : V, (d : ℕ∞) + 1 ≤ (G.deleteVertex x).ediam

/-- Definitional unfolding of `SimpleGraph.IsVertexDiamCritical`. -/
theorem isVertexDiamCritical_def (G : SimpleGraph V) (d : ℕ) :
    G.IsVertexDiamCritical d ↔
      G.Connected ∧ G.ediam = d ∧ ∀ x : V, (d : ℕ∞) + 1 ≤ (G.deleteVertex x).ediam :=
  Iff.rfl

/-- Every vertex-diameter-`d`-critical graph is connected. -/
theorem IsVertexDiamCritical.connected {G : SimpleGraph V} {d : ℕ}
    (h : G.IsVertexDiamCritical d) : G.Connected := h.1

/-- Every vertex-diameter-`d`-critical graph has extended diameter `(d : ℕ∞)`. -/
theorem IsVertexDiamCritical.ediam_eq {G : SimpleGraph V} {d : ℕ}
    (h : G.IsVertexDiamCritical d) : G.ediam = d := h.2.1

/-- Every vertex-diameter-`d`-critical graph has integer-valued diameter `d`. -/
theorem IsVertexDiamCritical.diam_eq {G : SimpleGraph V} {d : ℕ}
    (h : G.IsVertexDiamCritical d) : G.diam = d := by
  rw [diam, h.ediam_eq, ENat.toNat_natCast]

/-- Deleting any vertex from a vertex-diameter-`d`-critical graph yields extended diameter at least
`(d : ℕ∞) + 1`. -/
theorem IsVertexDiamCritical.succ_le_ediam_deleteVertex {G : SimpleGraph V} {d : ℕ}
    (h : G.IsVertexDiamCritical d) (x : V) : (d : ℕ∞) + 1 ≤ (G.deleteVertex x).ediam :=
  h.2.2 x

/-- Deleting any vertex from a vertex-diameter-`d`-critical graph strictly increases extended
diameter above `(d : ℕ∞)`. -/
theorem IsVertexDiamCritical.lt_ediam_deleteVertex {G : SimpleGraph V} {d : ℕ}
    (h : G.IsVertexDiamCritical d) (x : V) : (d : ℕ∞) < (G.deleteVertex x).ediam :=
  ENat.natCast_add_one_le_iff.mp (h.succ_le_ediam_deleteVertex x)

/-- Every vertex-diameter-`d`-critical graph has a nontrivial vertex type (`|V| ≥ 2`). -/
theorem IsVertexDiamCritical.nontrivial {G : SimpleGraph V} {d : ℕ}
    (h : G.IsVertexDiamCritical d) : Nontrivial V := by
  have : Nonempty V := h.connected.nonempty
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  obtain ⟨x⟩ := ‹Nonempty V›
  have : Subsingleton {v : V // v ≠ x} :=
      ⟨fun v _ ↦ False.elim (v.property (Subsingleton.elim v.val x))⟩
  have hediam : (G.deleteVertex x).ediam = 0 := ediam_eq_zero_of_subsingleton
  have hle := h.succ_le_ediam_deleteVertex x
  rw [hediam] at hle
  exact not_lt_of_ge hle (add_pos_of_right zero_lt_one (d : ℕ∞))

/-- Vertex-diameter-`d`-criticality transfers forward along graph isomorphisms. -/
theorem IsVertexDiamCritical.map_iso {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (hG : G.IsVertexDiamCritical d) (e : G ≃g H) : H.IsVertexDiamCritical d := by
  refine ⟨e.connected_iff.mp hG.connected, (iso_ediam_eq e).symm.trans hG.ediam_eq, fun y ↦ ?_⟩
  let x := e.symm y
  have hx : e x = y := e.apply_symm_apply y
  have hiso : G.deleteVertex x ≃g H.deleteVertex y := hx ▸ e.deleteVertex x
  exact (iso_ediam_eq hiso) ▸ hG.succ_le_ediam_deleteVertex x

/-- Vertex-diameter-`d`-criticality is invariant under graph isomorphism. -/
theorem Iso.isVertexDiamCritical_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {d : ℕ} : G.IsVertexDiamCritical d ↔ H.IsVertexDiamCritical d :=
  ⟨fun h ↦ h.map_iso e, fun h ↦ h.map_iso e.symm⟩

end VertexDiamCritical

/-! ### 2. Closed-Neighborhood Characterizations of Distance and Diameter `2` -/

section ClosedNeighborhoodDistance

variable {V : Type*}

/-- Two vertices `u` and `v` have extended distance at most `2` in `G` iff their closed
neighborhoods intersect. -/
theorem edist_le_two_iff_not_disjoint_closedNeighborSet {G : SimpleGraph V} {u v : V} :
    G.edist u v ≤ 2 ↔ (G.closedNeighborSet u ∩ G.closedNeighborSet v).Nonempty := by
  constructor
  · intro hle
    by_cases huv : u = v
    · subst huv
      exact ⟨u, G.self_mem_closedNeighborSet u, G.self_mem_closedNeighborSet u⟩
    · by_cases hadj : G.Adj u v
      · exact ⟨v, Or.inr hadj, Or.inl rfl⟩
      · have hnotlt : ¬ 2 < G.edist u v := not_lt.mpr hle
        rw [two_lt_edist_iff] at hnotlt
        push Not at hnotlt
        obtain ⟨w, hw⟩ := hnotlt huv hadj
        obtain ⟨huw, hvw⟩ := G.mem_commonNeighbors.mp hw
        exact ⟨w, Or.inr huw, Or.inr hvw⟩
  · rintro ⟨w, hwu, hwv⟩
    rw [mem_closedNeighborSet] at hwu hwv
    rcases hwu with rfl | huw
    · rcases hwv with rfl | hvw
      · simp
      · exact (edist_eq_one_iff_adj.mpr hvw.symm).le.trans (by norm_num)
    · rcases hwv with rfl | hvw
      · exact (edist_eq_one_iff_adj.mpr huw).le.trans (by norm_num)
      · exact (Walk.edist_le (Walk.cons huw (Walk.cons hvw.symm Walk.nil))).trans (by simp)

/-- Two vertices `u` and `v` have extended distance strictly greater than `2` iff their closed
neighborhoods are disjoint. -/
theorem two_lt_edist_iff_disjoint_closedNeighborSet {G : SimpleGraph V} {u v : V} :
    2 < G.edist u v ↔ Disjoint (G.closedNeighborSet u) (G.closedNeighborSet v) := by
  rw [← not_le, edist_le_two_iff_not_disjoint_closedNeighborSet, Set.not_nonempty_iff_eq_empty,
    Set.disjoint_iff_inter_eq_empty]

/-- Two vertices `u` and `v` have extended distance at least `3` iff their closed neighborhoods are
disjoint. -/
theorem three_le_edist_iff_disjoint_closedNeighborSet {G : SimpleGraph V} {u v : V} :
    (3 : ℕ∞) ≤ G.edist u v ↔ Disjoint (G.closedNeighborSet u) (G.closedNeighborSet v) := by
  have h3 : (3 : ℕ∞) = (2 : ℕ) + 1 := rfl
  rw [h3, ENat.natCast_add_one_le_iff, Nat.cast_ofNat, two_lt_edist_iff_disjoint_closedNeighborSet]

/-- A simple graph has extended diameter at most `2` iff every two closed neighborhoods
intersect. -/
theorem ediam_le_two_iff_not_disjoint_closedNeighborSet {G : SimpleGraph V} :
    G.ediam ≤ 2 ↔ ∀ u v : V, (G.closedNeighborSet u ∩ G.closedNeighborSet v).Nonempty := by
  rw [ediam_le_iff]
  exact forall₂_congr fun _ _ ↦ edist_le_two_iff_not_disjoint_closedNeighborSet

/-- In the vertex-deleted graph `G.deleteVertex x`, two vertices `j` and `k` lie at extended
distance at least `3` iff `N_G[j] ∩ N_G[k] ⊆ {x}`. -/
theorem three_le_edist_deleteVertex_iff {G : SimpleGraph V} {x : V}
    {j k : {v : V // v ≠ x}} :
    (3 : ℕ∞) ≤ (G.deleteVertex x).edist j k ↔
      G.closedNeighborSet j.val ∩ G.closedNeighborSet k.val ⊆ {x} := by
  rw [three_le_edist_iff_disjoint_closedNeighborSet, Set.disjoint_iff_inter_eq_empty,
    Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h w ⟨hwj, hwk⟩
    by_contra hwx
    refine h ⟨w, hwx⟩ ⟨?_, ?_⟩
    · rw [mem_closedNeighborSet] at hwj ⊢
      exact hwj.imp (fun heq ↦ Subtype.ext heq) id
    · rw [mem_closedNeighborSet] at hwk ⊢
      exact hwk.imp (fun heq ↦ Subtype.ext heq) id
  · intro h w ⟨hwj, hwk⟩
    have hwmem : w.val ∈ G.closedNeighborSet j.val ∩ G.closedNeighborSet k.val := by
      refine ⟨?_, ?_⟩
      · rw [mem_closedNeighborSet] at hwj ⊢
        exact hwj.imp (congrArg Subtype.val) id
      · rw [mem_closedNeighborSet] at hwk ⊢
        exact hwk.imp (congrArg Subtype.val) id
    exact w.property (Set.mem_singleton_iff.mp (h hwmem))

/-- When `G.ediam ≤ 2`, two vertices `j, k ≠ x` satisfy `3 ≤ (G.deleteVertex x).edist j k` iff
`N_G[j] ∩ N_G[k] = {x}`. -/
theorem three_le_edist_deleteVertex_iff_inter_eq_singleton {G : SimpleGraph V}
    (hd : G.ediam ≤ 2) {x : V} {j k : {v : V // v ≠ x}} :
    (3 : ℕ∞) ≤ (G.deleteVertex x).edist j k ↔
      G.closedNeighborSet j.val ∩ G.closedNeighborSet k.val = {x} := by
  rw [three_le_edist_deleteVertex_iff]
  obtain ⟨w, hw⟩ := ediam_le_two_iff_not_disjoint_closedNeighborSet.mp hd j.val k.val
  exact ⟨fun hsub ↦ Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr
    (Set.mem_singleton_iff.mp (hsub hw) ▸ hw)), fun heq ↦ heq.subset⟩

/-- For vertices `j₁, j₂ ≠ x`, `N_G[j₁] ∩ N_G[j₂] = {x}` iff `x` is adjacent to both `j₁` and
`j₂`, `G.edist j₁ j₂ = 2`, and `(G.deleteVertex x).edist ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ ≥ 3`. -/
theorem inter_closedNeighborSet_eq_singleton_iff {G : SimpleGraph V} {j₁ j₂ x : V}
    (hj₁ : j₁ ≠ x) (hj₂ : j₂ ≠ x) :
    G.closedNeighborSet j₁ ∩ G.closedNeighborSet j₂ = {x} ↔
      G.Adj x j₁ ∧ G.Adj x j₂ ∧ G.edist j₁ j₂ = 2 ∧
        (3 : ℕ∞) ≤ (G.deleteVertex x).edist ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ := by
  constructor
  · intro heq
    have hx_mem : x ∈ G.closedNeighborSet j₁ ∩ G.closedNeighborSet j₂ :=
      heq ▸ Set.mem_singleton x
    obtain ⟨hx₁, hx₂⟩ := hx_mem
    have hadj₁ : G.Adj x j₁ :=
      (((G.mem_closedNeighborSet j₁ x).mp hx₁).resolve_left hj₁.symm).symm
    have hadj₂ : G.Adj x j₂ :=
      (((G.mem_closedNeighborSet j₂ x).mp hx₂).resolve_left hj₂.symm).symm
    have hne₁₂ : j₁ ≠ j₂ := fun h ↦ by
      subst h
      have hj₁_mem : j₁ ∈ G.closedNeighborSet j₁ ∩ G.closedNeighborSet j₁ :=
        ⟨G.self_mem_closedNeighborSet j₁, G.self_mem_closedNeighborSet j₁⟩
      exact hj₁ (Set.mem_singleton_iff.mp (heq ▸ hj₁_mem))
    have hnadj₁₂ : ¬ G.Adj j₁ j₂ := fun hadj ↦ by
      have hj₂_mem : j₂ ∈ G.closedNeighborSet j₁ ∩ G.closedNeighborSet j₂ :=
        ⟨Or.inr hadj, G.self_mem_closedNeighborSet j₂⟩
      exact hj₂ (Set.mem_singleton_iff.mp (heq ▸ hj₂_mem))
    have hedist₂ : G.edist j₁ j₂ = 2 := edist_eq_two_iff.mpr
      ⟨hne₁₂, hnadj₁₂, ⟨x, G.mem_commonNeighbors.mpr ⟨hadj₁.symm, hadj₂.symm⟩⟩⟩
    have hdel : (3 : ℕ∞) ≤ (G.deleteVertex x).edist ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ :=
      three_le_edist_deleteVertex_iff.mpr heq.subset
    exact ⟨hadj₁, hadj₂, hedist₂, hdel⟩
  · rintro ⟨hadj₁, hadj₂, _, hdel⟩
    refine Set.Subset.antisymm (three_le_edist_deleteVertex_iff.mp hdel) ?_
    rw [Set.singleton_subset_iff]
    exact ⟨Or.inr hadj₁.symm, Or.inr hadj₂.symm⟩

/-- On a nontrivial vertex type, `G` is vertex-diameter-`2`-critical iff `G.ediam ≤ 2` and every
vertex `x : V` is the unique element of `N_G[j] ∩ N_G[k]` for some `j, k ≠ x`. -/
theorem isVertexDiamCritical_two_iff_closedNeighborSet [Nontrivial V] {G : SimpleGraph V} :
    G.IsVertexDiamCritical 2 ↔
      G.ediam ≤ 2 ∧
        ∀ x : V, ∃ j k : V, j ≠ x ∧ k ≠ x ∧
          G.closedNeighborSet j ∩ G.closedNeighborSet k = {x} := by
  constructor
  · intro hG
    have hd : G.ediam ≤ 2 := hG.ediam_eq.le
    refine ⟨hd, fun x ↦ ?_⟩
    have hlt : (2 : ℕ∞) < (G.deleteVertex x).ediam := hG.lt_ediam_deleteVertex x
    rw [← not_le, ediam_le_iff] at hlt
    push Not at hlt
    obtain ⟨j, k, hjk⟩ := hlt
    have h3 : (3 : ℕ∞) ≤ (G.deleteVertex x).edist j k := by
      have h3' : (3 : ℕ∞) = (2 : ℕ) + 1 := rfl
      rw [h3', ENat.natCast_add_one_le_iff]
      exact hjk
    exact ⟨j.val, k.val, j.property, k.property,
      (three_le_edist_deleteVertex_iff_inter_eq_singleton hd).mp h3⟩
  · rintro ⟨hd, hwit⟩
    have hconn : G.Connected :=
      G.connected_of_ediam_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hd)
    obtain ⟨x₀⟩ := (inferInstance : Nonempty V)
    obtain ⟨j₀, k₀, hj₀, hk₀, heq₀⟩ := hwit x₀
    obtain ⟨_, _, hedist₂, _⟩ := (inter_closedNeighborSet_eq_singleton_iff hj₀ hk₀).mp heq₀
    have hediam : G.ediam = 2 :=
      le_antisymm hd (hedist₂ ▸ edist_le_ediam)
    refine ⟨hconn, hediam, fun x ↦ ?_⟩
    obtain ⟨j, k, hj, hk, heq⟩ := hwit x
    obtain ⟨_, _, _, hdel⟩ := (inter_closedNeighborSet_eq_singleton_iff hj hk).mp heq
    exact hdel.trans edist_le_ediam

/-- In a finite simple graph, `G.edist u v ≤ k` iff `v` belongs to the `k`-fold iterated closed
neighborhood finset `(G.finsetClosedNeighborFinset^[k] {u})`. -/
theorem edist_le_iff_mem_iterate_finsetClosedNeighborFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {u v : V} :
    G.edist u v ≤ k ↔ v ∈ (G.finsetClosedNeighborFinset^[k] {u}) := by
  induction k generalizing v with
  | zero =>
    simp only [Nat.cast_zero, nonpos_iff_eq_zero, edist_eq_zero_iff, Function.iterate_zero, id_eq,
      Finset.mem_singleton]
    exact eq_comm
  | succ k ih =>
    rw [Function.iterate_succ_apply', mem_finsetClosedNeighborFinset, ← ih]
    constructor
    · intro hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl (ENat.lt_natCast_add_one_iff.mp hlt)
      · obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe heq
        let w := p.getVert k
        have hvw : G.Adj w v := by
          have hlast : p.getVert p.length = v := p.getVert_length
          have hksucc : k + 1 = p.length := hp.symm
          rw [← hlast, ← hksucc]
          exact p.adj_getVert_succ (by omega)
        have huw : G.edist u w ≤ k := by
          have htake : (p.take k).length = k := by
            rw [Walk.take_length]
            omega
          exact (Walk.edist_le (p.take k)).trans (by simp [htake])
        exact Or.inr ⟨w, ih.mp huw, hvw⟩
    · rintro (hle | ⟨w, hw, hvw⟩)
      · exact hle.trans (Nat.cast_le.mpr (Nat.le_succ k))
      · calc
          G.edist u v ≤ G.edist u w + G.edist w v := G.edist_triangle
          _ ≤ (k : ℕ∞) + 1 := add_le_add (ih.mpr hw) (edist_eq_one_iff_adj.mpr hvw).le
          _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rfl

end ClosedNeighborhoodDistance

/-! ### 3. Kneser Graph Diameter and Vertex-Diameter-`2`-Criticality -/

section KneserDiameter

variable {V : Type*}

/-- When `2 ≤ Fintype.card V`, the Kneser graph `kneserGraph V 1` (isomorphic to `⊤`) has extended
diameter `1`. -/
theorem ediam_kneserGraph_of_one [Fintype V] (h2 : 2 ≤ Fintype.card V) :
    (kneserGraph V 1).ediam = 1 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [iso_ediam_eq (kneserGraphOneIsoTop V), ediam_top]

/-- For every type `V`, `kneserGraph V 1` is not vertex-diameter-`2`-critical. -/
theorem not_isVertexDiamCritical_two_kneserGraph_one :
    ¬ (kneserGraph V 1).IsVertexDiamCritical 2 := by
  intro hcrit
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have : Subsingleton {s : Finset V // s.card = 1} :=
      (kneserGraphOneIsoTop V).toEquiv.subsingleton
    have := hcrit.nontrivial
    exact false_of_nontrivial_of_subsingleton {s : Finset V // s.card = 1}
  · have h1 : (kneserGraph V 1).ediam = 1 := by
      rw [iso_ediam_eq (kneserGraphOneIsoTop V), ediam_top]
    rw [hcrit.ediam_eq] at h1
    norm_num at h1

private lemma exists_disjoint_finset_of_le_card [Fintype V] [DecidableEq V] {s : Finset V} {k : ℕ}
    (hk : k ≤ (Finset.univ \ s).card) :
    ∃ t : Finset V, t.card = k ∧ Disjoint s t := by
  obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq hk
  refine ⟨t, htcard, Finset.disjoint_left.mpr fun x hxs hxt ↦ ?_⟩
  exact (Finset.mem_sdiff.mp (htsub hxt)).2 hxs

private lemma exists_mem_ne_of_two_le_card {s : Finset V} (hs : 2 ≤ s.card)
    (a : V) : ∃ c ∈ s, c ≠ a := by
  obtain ⟨x, hxs, y, hys, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  by_cases hxa : x = a
  · exact ⟨y, hys, fun hya ↦ hxy (hxa.trans hya.symm)⟩
  · exact ⟨x, hxs, hxa⟩

/-- For `2 ≤ k` and `3 * k - 1 ≤ Fintype.card V`, the Kneser graph `kneserGraph V k` has extended
diameter `2`. -/
theorem ediam_kneserGraph_eq_two [Fintype V] {k : ℕ} (hk : 2 ≤ k)
    (hn : 3 * k - 1 ≤ Fintype.card V) :
    (kneserGraph V k).ediam = 2 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [ediam_le_two_iff_not_disjoint_closedNeighborSet]
    intro s t
    by_cases hst : s = t
    · subst hst; exact ⟨s, self_mem_closedNeighborSet _ s, self_mem_closedNeighborSet _ s⟩
    · by_cases hadj : (kneserGraph V k).Adj s t
      · exact ⟨t, Or.inr hadj, Or.inl rfl⟩
      · have hnotdisj : ¬ Disjoint s.val t.val := fun hdisj ↦
          hadj ((kneserGraph_adj_iff_disjoint (by omega) s t).mpr hdisj)
        rw [Finset.not_disjoint_iff] at hnotdisj
        obtain ⟨v, hvs, hvt⟩ := hnotdisj
        have hinter_pos : 1 ≤ (s.val ∩ t.val).card :=
          Finset.one_le_card.mpr ⟨v, Finset.mem_inter.mpr ⟨hvs, hvt⟩⟩
        have hunion_le : (s.val ∪ t.val).card ≤ 2 * k - 1 := by
          have hcard := Finset.card_union_add_card_inter s.val t.val
          rw [s.property, t.property] at hcard
          omega
        have hsdiff_ge : k ≤ (Finset.univ \ (s.val ∪ t.val)).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
          omega
        obtain ⟨w, hwcard, hwdisj⟩ := exists_disjoint_finset_of_le_card hsdiff_ge
        rw [Finset.disjoint_union_left] at hwdisj
        exact ⟨⟨w, hwcard⟩,
          Or.inr ((kneserGraph_adj_iff_disjoint (by omega) s ⟨w, hwcard⟩).mpr hwdisj.1),
          Or.inr ((kneserGraph_adj_iff_disjoint (by omega) t ⟨w, hwcard⟩).mpr hwdisj.2)⟩
  · have hk_le : k ≤ (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
    obtain ⟨s₀, _, hs₀⟩ := Finset.exists_subset_card_eq hk_le
    obtain ⟨a, has₀⟩ : s₀.Nonempty := Finset.card_pos.mp (by omega)
    have hcomp_nonempty : (Finset.univ \ s₀).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hempty
      have hcard : (Finset.univ \ s₀).card = 0 := by rw [hempty, Finset.card_empty]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hs₀] at hcard
      omega
    obtain ⟨b, hb⟩ := hcomp_nonempty
    obtain ⟨_, hbs₀⟩ := Finset.mem_sdiff.mp hb
    let t₀ : Finset V := insert b (s₀.erase a)
    have ht₀_card : t₀.card = k := by
      have hb_not_erase : b ∉ s₀.erase a := fun h ↦ hbs₀ (Finset.erase_subset a s₀ h)
      rw [Finset.card_insert_of_notMem hb_not_erase, Finset.card_erase_of_mem has₀]
      omega
    have hne_st : (⟨s₀, hs₀⟩ : {s : Finset V // s.card = k}) ≠ ⟨t₀, ht₀_card⟩ := by
      intro heq
      have hb_mem : b ∈ t₀ := Finset.mem_insert_self b _
      rw [← Subtype.mk.inj heq] at hb_mem
      exact hbs₀ hb_mem
    obtain ⟨c, hcs₀, hca⟩ := exists_mem_ne_of_two_le_card (hs₀ ▸ hk) a
    have hc_mem_t₀ : c ∈ t₀ := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hca, hcs₀⟩)
    have hnadj_st : ¬ (kneserGraph V k).Adj ⟨s₀, hs₀⟩ ⟨t₀, ht₀_card⟩ := by
      rw [kneserGraph_adj_iff_disjoint (by omega)]
      exact Finset.not_disjoint_iff.mpr ⟨c, hcs₀, hc_mem_t₀⟩
    have hunion_st : (s₀ ∪ t₀).card ≤ 2 * k - 1 := by
      have hinter_pos : 1 ≤ (s₀ ∩ t₀).card :=
        Finset.one_le_card.mpr ⟨c, Finset.mem_inter.mpr ⟨hcs₀, hc_mem_t₀⟩⟩
      have hcard := Finset.card_union_add_card_inter s₀ t₀
      rw [hs₀, ht₀_card] at hcard
      omega
    have hsdiff_st : k ≤ (Finset.univ \ (s₀ ∪ t₀)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    obtain ⟨w₀, hw₀_card, hw₀_disj⟩ := exists_disjoint_finset_of_le_card hsdiff_st
    rw [Finset.disjoint_union_left] at hw₀_disj
    have hedist : (kneserGraph V k).edist ⟨s₀, hs₀⟩ ⟨t₀, ht₀_card⟩ = 2 := by
      refine edist_eq_two_iff.mpr ⟨hne_st, hnadj_st, ⟨⟨w₀, hw₀_card⟩, ?_⟩⟩
      rw [mem_commonNeighbors]
      exact ⟨(kneserGraph_adj_iff_disjoint (by omega) _ _).mpr hw₀_disj.1,
        (kneserGraph_adj_iff_disjoint (by omega) _ _).mpr hw₀_disj.2⟩
    exact hedist ▸ edist_le_ediam

/-- Classification of vertex-diameter-`2`-critical Kneser graphs of diameter at most `2`:
for `1 ≤ k` and `3 * k - 1 ≤ Fintype.card V`, `(kneserGraph V k).IsVertexDiamCritical 2` iff
`2 ≤ k` and `Fintype.card V = 3 * k - 1`. -/
theorem isVertexDiamCritical_two_kneserGraph_iff [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (hn : 3 * k - 1 ≤ Fintype.card V) :
    (kneserGraph V k).IsVertexDiamCritical 2 ↔ 2 ≤ k ∧ Fintype.card V = 3 * k - 1 := by
  classical
  constructor
  · intro hcrit
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      exact not_isVertexDiamCritical_two_kneserGraph_one hcrit
    refine ⟨hk2, le_antisymm ?_ hn⟩
    by_contra hgt
    have hn_ge : 3 * k ≤ Fintype.card V := by omega
    have hk_le : k ≤ (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_subset_card_eq hk_le
    let x : {s : Finset V // s.card = k} := ⟨x₀, hx₀⟩
    have hle_two : ((kneserGraph V k).deleteVertex x).ediam ≤ 2 := by
      rw [ediam_le_two_iff_not_disjoint_closedNeighborSet]
      intro s t
      by_cases hst : s = t
      · subst hst; exact ⟨s, self_mem_closedNeighborSet _ s, self_mem_closedNeighborSet _ s⟩
      · by_cases hadj : ((kneserGraph V k).deleteVertex x).Adj s t
        · exact ⟨t, Or.inr hadj, Or.inl rfl⟩
        · have hnadj_G : ¬ (kneserGraph V k).Adj s.val t.val := hadj
          have hnotdisj : ¬ Disjoint s.val.val t.val.val := fun hdisj ↦
            hnadj_G ((kneserGraph_adj_iff_disjoint (by omega) s.val t.val).mpr hdisj)
          rw [Finset.not_disjoint_iff] at hnotdisj
          obtain ⟨v, hvs, hvt⟩ := hnotdisj
          have hinter_pos : 1 ≤ (s.val.val ∩ t.val.val).card :=
            Finset.one_le_card.mpr ⟨v, Finset.mem_inter.mpr ⟨hvs, hvt⟩⟩
          have hunion_le : (s.val.val ∪ t.val.val).card ≤ 2 * k - 1 := by
            have hcard := Finset.card_union_add_card_inter s.val.val t.val.val
            rw [s.val.property, t.val.property] at hcard
            omega
          let C : Finset V := Finset.univ \ (s.val.val ∪ t.val.val)
          have hC_card : k + 1 ≤ C.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
            omega
          obtain ⟨w₁, hw₁sub, hw₁card⟩ := Finset.exists_subset_card_eq (Nat.le_of_succ_le hC_card)
          by_cases hw₁x : (⟨w₁, hw₁card⟩ : {u : Finset V // u.card = k}) = x
          · have hdiff_pos : (C \ w₁).Nonempty := by
              rw [← Finset.ne_empty_iff_nonempty]
              intro hempty
              have hc0 : (C \ w₁).card = 0 := by rw [hempty, Finset.card_empty]
              rw [Finset.card_sdiff_of_subset hw₁sub, hw₁card] at hc0
              omega
            obtain ⟨z, hz⟩ := hdiff_pos
            obtain ⟨hzC, hzw₁⟩ := Finset.mem_sdiff.mp hz
            obtain ⟨y, hyw₁⟩ : w₁.Nonempty := Finset.card_pos.mp (by omega)
            let w₂ : Finset V := insert z (w₁.erase y)
            have hw₂card : w₂.card = k := by
              have hz_not_erase : z ∉ w₁.erase y := fun h ↦ hzw₁ (Finset.erase_subset y w₁ h)
              rw [Finset.card_insert_of_notMem hz_not_erase, Finset.card_erase_of_mem hyw₁]
              omega
            have hw₂sub : w₂ ⊆ C :=
              Finset.insert_subset hzC ((Finset.erase_subset y w₁).trans hw₁sub)
            have hw₂x : (⟨w₂, hw₂card⟩ : {u : Finset V // u.card = k}) ≠ x := by
              intro heq
              have hz_mem : z ∈ w₂ := Finset.mem_insert_self z _
              rw [Subtype.mk.inj heq, ← Subtype.mk.inj hw₁x] at hz_mem
              exact hzw₁ hz_mem
            have hw₂disj : Disjoint (s.val.val ∪ t.val.val) w₂ :=
              Finset.disjoint_left.mpr fun a ha hau ↦ (Finset.mem_sdiff.mp (hw₂sub hau)).2 ha
            rw [Finset.disjoint_union_left] at hw₂disj
            exact ⟨⟨⟨w₂, hw₂card⟩, hw₂x⟩,
              Or.inr ((kneserGraph_adj_iff_disjoint (by omega) _ _).mpr hw₂disj.1),
              Or.inr ((kneserGraph_adj_iff_disjoint (by omega) _ _).mpr hw₂disj.2)⟩
          · have hw₁disj : Disjoint (s.val.val ∪ t.val.val) w₁ :=
              Finset.disjoint_left.mpr fun a ha hau ↦ (Finset.mem_sdiff.mp (hw₁sub hau)).2 ha
            rw [Finset.disjoint_union_left] at hw₁disj
            exact ⟨⟨⟨w₁, hw₁card⟩, hw₁x⟩,
              Or.inr ((kneserGraph_adj_iff_disjoint (by omega) _ _).mpr hw₁disj.1),
              Or.inr ((kneserGraph_adj_iff_disjoint (by omega) _ _).mpr hw₁disj.2)⟩
    exact not_lt_of_ge hle_two (hcrit.lt_ediam_deleteVertex x)
  · rintro ⟨hk2, hcard⟩
    have hediam : (kneserGraph V k).ediam = 2 := ediam_kneserGraph_eq_two hk2 hn
    have hnt : Nontrivial {s : Finset V // s.card = k} :=
      nontrivial_of_ediam_ne_zero (by rw [hediam]; norm_num)
    rw [isVertexDiamCritical_two_iff_closedNeighborSet]
    refine ⟨hediam.le, fun x ↦ ?_⟩
    have hcomp_card : (Finset.univ \ x.val).card = 2 * k - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, x.property, hcard]
      omega
    let C : Finset V := Finset.univ \ x.val
    have hk_le_C : k ≤ C.card := by change k ≤ (Finset.univ \ x.val).card; omega
    obtain ⟨j₀, hj₀sub, hj₀card⟩ := Finset.exists_subset_card_eq hk_le_C
    have hrem_card : (C \ j₀).card = k - 1 := by
      rw [Finset.card_sdiff_of_subset hj₀sub, hcomp_card, hj₀card]
      omega
    obtain ⟨a, haj₀⟩ : j₀.Nonempty := Finset.card_pos.mp (by omega)
    let k₀ : Finset V := insert a (C \ j₀)
    have ha_not_rem : a ∉ C \ j₀ := fun h ↦ (Finset.mem_sdiff.mp h).2 haj₀
    have hk₀card : k₀.card = k := by
      rw [Finset.card_insert_of_notMem ha_not_rem, hrem_card]
      omega
    have hk₀sub : k₀ ⊆ C := Finset.insert_subset (hj₀sub haj₀) Finset.sdiff_subset
    have hunion_jk : j₀ ∪ k₀ = C := by
      ext v
      simp only [k₀, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun hv ↦ hj₀sub hv)
          (fun hv ↦ hv.elim (fun hva ↦ hva ▸ hj₀sub haj₀) And.left),
        fun hvC ↦ if hvj : v ∈ j₀ then Or.inl hvj else Or.inr (Or.inr ⟨hvC, hvj⟩)⟩
    let j : {s : Finset V // s.card = k} := ⟨j₀, hj₀card⟩
    let k' : {s : Finset V // s.card = k} := ⟨k₀, hk₀card⟩
    have hj_disj_x : Disjoint j.val x.val :=
      Finset.disjoint_left.mpr fun v hvj hvx ↦ (Finset.mem_sdiff.mp (hj₀sub hvj)).2 hvx
    have hk_disj_x : Disjoint k'.val x.val :=
      Finset.disjoint_left.mpr fun v hvk hvx ↦ (Finset.mem_sdiff.mp (hk₀sub hvk)).2 hvx
    have hj_adj_x : (kneserGraph V k).Adj j x :=
      (kneserGraph_adj_iff_disjoint (by omega) j x).mpr hj_disj_x
    have hk_adj_x : (kneserGraph V k).Adj k' x :=
      (kneserGraph_adj_iff_disjoint (by omega) k' x).mpr hk_disj_x
    have hj_ne_k : j ≠ k' := by
      intro heq
      obtain ⟨b, hbj₀, hba⟩ := exists_mem_ne_of_two_le_card (hj₀card ▸ hk2) a
      have hb_k₀ : b ∈ k₀ := by rw [← Subtype.mk.inj heq]; exact hbj₀
      rcases Finset.mem_insert.mp hb_k₀ with rfl | hb_rem
      · exact hba rfl
      · exact (Finset.mem_sdiff.mp hb_rem).2 hbj₀
    have hnadj_jk : ¬ (kneserGraph V k).Adj j k' := by
      rw [kneserGraph_adj_iff_disjoint (by omega)]
      exact Finset.not_disjoint_iff.mpr ⟨a, haj₀, Finset.mem_insert_self a _⟩
    refine ⟨j, k', hj_adj_x.ne, hk_adj_x.ne, ?_⟩
    ext w
    simp only [Set.mem_inter_iff, mem_closedNeighborSet, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hjw, hkw⟩
      rcases hjw with h1 | hjw
      · rcases hkw with h2 | hkw
        · exact absurd (h1.symm.trans h2) hj_ne_k
        · exact absurd (h1 ▸ hkw).symm hnadj_jk
      · rcases hkw with h2 | hkw
        · exact absurd (h2 ▸ hjw) hnadj_jk
        · have hw_disj_j : Disjoint j.val w.val :=
            (kneserGraph_adj_iff_disjoint (by omega) j w).mp hjw
          have hw_disj_k : Disjoint k'.val w.val :=
            (kneserGraph_adj_iff_disjoint (by omega) k' w).mp hkw
          have hw_disj_C : Disjoint C w.val := by
            rw [← hunion_jk, Finset.disjoint_union_left]
            exact ⟨hw_disj_j, hw_disj_k⟩
          have hw_sub_x : w.val ⊆ x.val := by
            intro v hvw
            by_contra hvx
            have hvC : v ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvx⟩
            exact Finset.disjoint_left.mp hw_disj_C hvC hvw
          exact Subtype.ext (Finset.eq_of_subset_of_card_le hw_sub_x
              (by rw [x.property, w.property]))
    · rintro rfl
      exact ⟨Or.inr hj_adj_x, Or.inr hk_adj_x⟩

end KneserDiameter

/-! ### 4. Concrete Benchmark Witnesses -/

section BenchmarkWitnesses

/-- The `5`-cycle `cycleGraph 5` is vertex-diameter-`2`-critical. -/
theorem isVertexDiamCritical_two_cycleGraph_five :
    (cycleGraph 5).IsVertexDiamCritical 2 := by
  rw [isVertexDiamCritical_two_iff_closedNeighborSet,
    ediam_le_two_iff_not_disjoint_closedNeighborSet]
  refine ⟨?_, ?_⟩
  · intro u v
    have hex : ∃ w : Fin 5, (w = u ∨ (cycleGraph 5).Adj u w) ∧
        (w = v ∨ (cycleGraph 5).Adj v w) := by
      revert u v; decide
    obtain ⟨w, hwu, hwv⟩ := hex
    exact ⟨w, hwu, hwv⟩
  · intro x
    refine ⟨x - 1, x + 1, by revert x; decide, by revert x; decide, ?_⟩
    rw [Set.ext_iff]
    simp only [Set.mem_inter_iff, mem_closedNeighborSet, Set.mem_singleton_iff]
    revert x; decide

/-- The `4`-cycle `cycleGraph 4` is not vertex-diameter-`2`-critical (deleting a vertex leaves a
`3`-vertex path of diameter `2`). -/
theorem not_isVertexDiamCritical_two_cycleGraph_four :
    ¬ (cycleGraph 4).IsVertexDiamCritical 2 := by
  rw [isVertexDiamCritical_two_iff_closedNeighborSet]
  rintro ⟨_, hwit⟩
  obtain ⟨j, k, hj, hk, heq⟩ := hwit 0
  rw [Set.ext_iff] at heq
  simp only [Set.mem_inter_iff, mem_closedNeighborSet, Set.mem_singleton_iff] at heq
  revert j k hj hk heq
  decide

/-- The `1`-vertex complete graph `(⊤ : SimpleGraph (Fin 1))` is not
vertex-diameter-`2`-critical. -/
theorem not_isVertexDiamCritical_two_top_fin_one :
    ¬ (⊤ : SimpleGraph (Fin 1)).IsVertexDiamCritical 2 := fun h ↦ by
  have := h.nontrivial
  exact false_of_nontrivial_of_subsingleton (Fin 1)

/-- The `3`-vertex complete graph `(⊤ : SimpleGraph (Fin 3))` is not
vertex-diameter-`2`-critical. -/
theorem not_isVertexDiamCritical_two_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsVertexDiamCritical 2 := by
  intro h
  have h1 : (⊤ : SimpleGraph (Fin 3)).ediam = 1 := ediam_top
  rw [h.ediam_eq] at h1
  norm_num at h1

/-- The Petersen graph `kneserGraph (Fin 5) 2` is vertex-diameter-`2`-critical. -/
theorem isVertexDiamCritical_two_kneserGraph_fin_five_two :
    (kneserGraph (Fin 5) 2).IsVertexDiamCritical 2 :=
  (isVertexDiamCritical_two_kneserGraph_iff (by omega) (by decide)).mpr ⟨by omega, by decide⟩

/-- The Kneser graph `kneserGraph (Fin 6) 2` has diameter `2` but is not
vertex-diameter-`2`-critical (`6 > 3 * 2 - 1`). -/
theorem not_isVertexDiamCritical_two_kneserGraph_fin_six_two :
    ¬ (kneserGraph (Fin 6) 2).IsVertexDiamCritical 2 := by
  rw [isVertexDiamCritical_two_kneserGraph_iff (by omega) (by decide)]
  decide

end BenchmarkWitnesses

end SimpleGraph
