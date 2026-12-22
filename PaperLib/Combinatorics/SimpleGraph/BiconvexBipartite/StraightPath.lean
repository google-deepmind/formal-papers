module

public import PaperLib.Combinatorics.SimpleGraph.BiconvexBipartite.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Shortest Straight Paths and Monotonicity in Biconvex Bipartite Graphs

Reusable simple-graph theory under standard Lean axioms for shortest `S`-paths (straight walks)
and strict order monotonicity along simple `S`-paths in graphs admitting a biconvex `S`-ordering
(`SimpleGraph.IsBiconvexSOrdering`).

## Main declarations

* **Bipartite walk parity**: `SimpleGraph.IsBipartiteWith.even_length_of_mem_left`,
  `SimpleGraph.IsBipartiteWith.even_length_of_mem_right`,
  `SimpleGraph.IsBipartiteWith.even_dist_of_mem_left`,
  `SimpleGraph.IsBipartiteWith.even_dist_of_mem_right`,
  `SimpleGraph.IsBipartiteWith.dist_ne_three_of_mem_left`,
  `SimpleGraph.IsBipartiteWith.dist_ne_three_of_mem_right`,
  `SimpleGraph.IsBipartiteWith.getVert_mem_left_of_even`,
  `SimpleGraph.IsBipartiteWith.getVert_mem_right_of_odd`,
  `SimpleGraph.IsBipartiteWith.getVert_mem_right_of_even`,
  `SimpleGraph.IsBipartiteWith.getVert_mem_left_of_odd`.
* **Shortest `S`-paths (`dist ≠ 3` and same-part vertices)**:
  `SimpleGraph.IsBiconvexSOrdering.isSPath_of_length_eq_dist_ne_three`,
  `SimpleGraph.Walk.IsSPath.exists_shortest_walk_isSPath_of_dist_ne_three`,
  `SimpleGraph.Walk.IsSPath.exists_shortest_path_isSPath_of_dist_ne_three`,
  `SimpleGraph.Walk.IsSPath.exists_shortest_walk_isSPath_of_mem_left`,
  `SimpleGraph.Walk.IsSPath.exists_shortest_walk_isSPath_of_mem_right`,
  `SimpleGraph.Walk.IsSPath.exists_shortest_path_isSPath_of_mem_left`,
  `SimpleGraph.Walk.IsSPath.exists_shortest_path_isSPath_of_mem_right`.
* **Strict monotonicity along simple `S`-paths**:
  `SimpleGraph.Walk.IsSPath.strictMono_even_odd_of_isSPath`,
  `SimpleGraph.IsBiconvexSOrdering.strictMono_even_odd_of_isSPath`,
  `SimpleGraph.Walk.IsSPath.strictMono_odd_even_of_isSPath`,
  `SimpleGraph.IsBiconvexSOrdering.strictMono_odd_even_of_isSPath`,
  `SimpleGraph.Walk.IsSPath.exists_bipartite_alternating_isSPath_even`.
* **Sharpness at distance `3` on `pathGraph 4`**:
  `SimpleGraph.isBiconvexSOrdering_pathGraph_four_dualRight`,
  `SimpleGraph.dist_zero_three_pathGraph_four`,
  `SimpleGraph.not_exists_isSPath_shortest_pathGraph_four`,
  `SimpleGraph.exists_biconvexSOrdering_and_not_exists_shortest_isSPath_dist_three`,
  `SimpleGraph.exists_connected_biconvexSOrdering_not_exists_shortest_isSPath`.

## References

* Dhanyamol Antony, Anita Das, Shirish Gosavi, Dalu Jacob, Shashanka Kulamarva, *Spanning
  caterpillar in biconvex bipartite graphs*, arXiv:2312.10956 (2023) (source licensed under CC
  BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Bipartite Walk Parity -/

section BipartiteWalkParity

variable {V : Type*} {G : SimpleGraph V} {A B : Set V}

private lemma walk_parity_mem (hb : G.IsBipartiteWith A B) :
    ∀ {u v : V} (p : G.Walk u v),
      (u ∈ A → (Even p.length → v ∈ A) ∧ (Odd p.length → v ∈ B)) ∧
      (u ∈ B → (Even p.length → v ∈ B) ∧ (Odd p.length → v ∈ A))
  | _, _, .nil => by
    refine ⟨fun hu ↦ ⟨fun _ ↦ hu, fun h ↦ False.elim (Nat.not_odd_zero h)⟩,
      fun hu ↦ ⟨fun _ ↦ hu, fun h ↦ False.elim (Nat.not_odd_zero h)⟩⟩
  | _, _, .cons hadj q => by
    have ih := walk_parity_mem hb q
    refine ⟨fun hu ↦ ⟨fun he ↦ ?_, fun ho ↦ ?_⟩, fun hu ↦ ⟨fun he ↦ ?_, fun ho ↦ ?_⟩⟩
    · exact (ih.2 (hb.mem_of_mem_adj hu hadj)).2 (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp he))
    · exact (ih.2 (hb.mem_of_mem_adj hu hadj)).1 (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp ho))
    · exact (ih.1 (hb.mem_of_mem_adj' hu hadj.symm)).2
        (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp he))
    · exact (ih.1 (hb.mem_of_mem_adj' hu hadj.symm)).1
        (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp ho))

/-- Any walk between two vertices of the left part `A` of a bipartition has even length. -/
theorem IsBipartiteWith.even_length_of_mem_left (hb : G.IsBipartiteWith A B)
    {u v : V} (hu : u ∈ A) (hv : v ∈ A) (p : G.Walk u v) : Even p.length := by
  rcases Nat.even_or_odd p.length with he | ho
  · exact he
  · exact False.elim (Set.disjoint_left.mp hb.disjoint hv ((walk_parity_mem hb p).1 hu |>.2 ho))

/-- Any walk between two vertices of the right part `B` of a bipartition has even length. -/
theorem IsBipartiteWith.even_length_of_mem_right (hb : G.IsBipartiteWith A B)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) (p : G.Walk u v) : Even p.length :=
  hb.symm.even_length_of_mem_left hu hv p

/-- Any two vertices in the left part `A` of a bipartition have even graph distance. -/
theorem IsBipartiteWith.even_dist_of_mem_left (hb : G.IsBipartiteWith A B)
    {u v : V} (hu : u ∈ A) (hv : v ∈ A) : Even (G.dist u v) := by
  by_cases hr : G.Reachable u v
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    exact hp ▸ hb.even_length_of_mem_left hu hv p
  · rw [dist_eq_zero_of_not_reachable hr]
    exact Even.zero

/-- Any two vertices in the right part `B` of a bipartition have even graph distance. -/
theorem IsBipartiteWith.even_dist_of_mem_right (hb : G.IsBipartiteWith A B)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) : Even (G.dist u v) :=
  hb.symm.even_dist_of_mem_left hu hv

/-- Two vertices in the left part `A` of a bipartition cannot have graph distance `3`. -/
theorem IsBipartiteWith.dist_ne_three_of_mem_left (hb : G.IsBipartiteWith A B)
    {u v : V} (hu : u ∈ A) (hv : v ∈ A) : G.dist u v ≠ 3 := by
  intro h
  have he := hb.even_dist_of_mem_left hu hv
  rw [h] at he
  exact (by decide : ¬ Even 3) he

/-- Two vertices in the right part `B` of a bipartition cannot have graph distance `3`. -/
theorem IsBipartiteWith.dist_ne_three_of_mem_right (hb : G.IsBipartiteWith A B)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) : G.dist u v ≠ 3 :=
  hb.symm.dist_ne_three_of_mem_left hu hv

/-- Along any walk starting in `A`, vertices at even indices `i ≤ p.length` lie in `A`. -/
theorem IsBipartiteWith.getVert_mem_left_of_even (hb : G.IsBipartiteWith A B)
    {u v : V} (hu : u ∈ A) {p : G.Walk u v} {i : ℕ} (hi : i ≤ p.length) (he : Even i) :
    p.getVert i ∈ A := by
  have hlen : (p.take i).length = i := by rw [Walk.take_length, Nat.min_eq_left hi]
  exact (walk_parity_mem hb (p.take i)).1 hu |>.1 (by rw [hlen]; exact he)

/-- Along any walk starting in `A`, vertices at odd indices `i ≤ p.length` lie in `B`. -/
theorem IsBipartiteWith.getVert_mem_right_of_odd (hb : G.IsBipartiteWith A B)
    {u v : V} (hu : u ∈ A) {p : G.Walk u v} {i : ℕ} (hi : i ≤ p.length) (ho : Odd i) :
    p.getVert i ∈ B := by
  have hlen : (p.take i).length = i := by rw [Walk.take_length, Nat.min_eq_left hi]
  exact (walk_parity_mem hb (p.take i)).1 hu |>.2 (by rw [hlen]; exact ho)

/-- Along any walk starting in `B`, vertices at even indices `i ≤ p.length` lie in `B`. -/
theorem IsBipartiteWith.getVert_mem_right_of_even (hb : G.IsBipartiteWith A B)
    {u v : V} (hu : u ∈ B) {p : G.Walk u v} {i : ℕ} (hi : i ≤ p.length) (he : Even i) :
    p.getVert i ∈ B :=
  hb.symm.getVert_mem_left_of_even hu hi he

/-- Along any walk starting in `B`, vertices at odd indices `i ≤ p.length` lie in `A`. -/
theorem IsBipartiteWith.getVert_mem_left_of_odd (hb : G.IsBipartiteWith A B)
    {u v : V} (hu : u ∈ B) {p : G.Walk u v} {i : ℕ} (hi : i ≤ p.length) (ho : Odd i) :
    p.getVert i ∈ A :=
  hb.symm.getVert_mem_right_of_odd hu hi ho

end BipartiteWalkParity

/-! ### 2. Shortest Walks of Length `≠ 3` Are `S`-Paths -/

section ShortestSPath

variable {V : Type*} {G : SimpleGraph V} {A B : Set V}

private lemma dist_getVert_eq_sub {u v : V} {p : G.Walk u v} (hp : p.length = G.dist u v)
    {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ p.length) :
    G.dist (p.getVert r) (p.getVert s) = s - r := by
  have hsub : ((p.take s).drop r).IsSubwalk p :=
    (Walk.isSubwalk_drop _ r).trans (Walk.isSubwalk_take p s)
  have hlen := length_eq_dist_of_subwalk hp hsub
  rw [Walk.drop_length, Walk.take_length, Nat.min_eq_left hs,
    Walk.take_getVert, Nat.min_eq_right hrs] at hlen
  exact hlen.symm

private lemma adj_getVert_imp_eq_add_one {u v : V} {p : G.Walk u v} (hp : p.length = G.dist u v)
    {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ p.length) (hadj : G.Adj (p.getVert r) (p.getVert s)) :
    s = r + 1 := by
  have h1 : G.dist (p.getVert r) (p.getVert s) = 1 := dist_eq_one_iff_adj.mpr hadj
  have h2 := dist_getVert_eq_sub hp hrs hs
  omega

private lemma not_adj_getVert_of_add_two_le {u v : V} {p : G.Walk u v}
    (hp : p.length = G.dist u v) {r s : ℕ} (hrs : r + 2 ≤ s) (hs : s ≤ p.length) :
    ¬ G.Adj (p.getVert r) (p.getVert s) := by
  intro hadj
  have := adj_getVert_imp_eq_add_one hp (by omega) hs hadj
  omega

private lemma not_cross_at_length_sub_prefix [LinearOrder A] [LinearOrder B]
    (hG : G.IsBiconvexSOrdering A B) {u v : V} {p : G.Walk u v} (hp : p.length = G.dist u v)
    {i : ℕ} (hi0 : 0 < i) (hi3 : i + 3 ≤ p.length)
    {a₁ a₂ : A} {b₁ b₂ : B} (ha : a₁ < a₂) (hb : b₁ < b₂)
    (hv0 : p.getVert i = a₁.val) (hv1 : p.getVert (i + 1) = b₂.val)
    (hv2 : p.getVert (i + 2) = a₂.val) (hv3 : p.getVert (i + 3) = b₁.val) : False := by
  let k : ℕ := i - 1
  have hik : i = k + 1 := by omega
  have hadj_k : G.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ (by omega)
  have hk1_a1 : p.getVert (k + 1) = a₁.val := hik ▸ hv0
  have hb0_mem : p.getVert k ∈ B :=
    hG.isBipartiteWith.mem_of_mem_adj (hk1_a1 ▸ a₁.property) hadj_k.symm
  let b₀ : B := ⟨p.getVert k, hb0_mem⟩
  have hpath : p.IsPath := p.isPath_of_length_eq_dist hp
  have hb0_ne_b1 : b₀ ≠ b₁ := by
    intro heq
    have hval : p.getVert k = p.getVert (i + 3) := by
      simpa [b₀, hv3] using congrArg Subtype.val heq
    have hinj := hpath.getVert_injOn (by simp; omega) (by simp; omega) hval
    omega
  have hadj_a1_b0 : G.Adj a₁.val b₀.val := by simpa [b₀, hk1_a1] using hadj_k.symm
  have hadj_a1_b2 : G.Adj a₁.val b₂.val := by
    simpa [hv0, hv1] using p.adj_getVert_succ (i := i) (by omega)
  have hadj_a2_b1 : G.Adj a₂.val b₁.val := by
    simpa [hv2, hv3] using p.adj_getVert_succ (i := i + 2) (by omega)
  have hnot_a1_b1 : ¬ G.Adj a₁.val b₁.val := by
    rw [← hv0, ← hv3]
    exact not_adj_getVert_of_add_two_le hp (by omega) hi3
  have hnot_a2_b0 : ¬ G.Adj a₂.val b₀.val := by
    intro hadj
    rw [← hv2] at hadj
    exact not_adj_getVert_of_add_two_le hp (r := k) (s := i + 2) (by omega) (by omega) hadj.symm
  rcases lt_trichotomy b₀ b₁ with h01 | h01 | h10
  · exact hnot_a1_b1 (hG.isBiconvexOrdering.adj_of_lt_of_lt_right h01 hb hadj_a1_b0 hadj_a1_b2)
  · exact hb0_ne_b1 h01
  · rcases hG.adj_or_adj_of_cross ha h10 hadj_a1_b0 hadj_a2_b1 with h | h
    · exact hnot_a1_b1 h
    · exact hnot_a2_b0 h

private lemma not_cross_ordered_step [LinearOrder A] [LinearOrder B]
    (hG : G.IsBiconvexSOrdering A B) {u v : V} {p : G.Walk u v}
    (hp : p.length = G.dist u v) (hne : G.dist u v ≠ 3)
    {a₁ a₂ : A} {b₁ b₂ : B} (ha : a₁ < a₂) (hb : b₁ < b₂)
    {i j : ℕ} (hij : i < j) (hj : j < p.length)
    (hi0 : p.getVert i = a₁.val) (hi1 : p.getVert (i + 1) = b₂.val)
    (hj_edge : s(p.getVert j, p.getVert (j + 1)) = s(a₂.val, b₁.val)) : False := by
  have hadj_i : G.Adj a₁.val b₂.val := by
    simpa [hi0, hi1] using p.adj_getVert_succ (i := i) (by omega)
  rcases Sym2.eq_iff.mp hj_edge with ⟨hj0, hj1⟩ | ⟨hj0, hj1⟩
  · have hij2 : i + 2 ≤ j := by
      by_contra hlt
      have heq : j = i + 1 := by omega
      have hcontra : a₂.val = b₂.val := hj0 ▸ (heq ▸ hi1)
      exact Set.disjoint_left.mp hG.disjoint a₂.property (hcontra ▸ b₂.property)
    have hadj_j : G.Adj a₂.val b₁.val := by
      simpa [hj0, hj1] using p.adj_getVert_succ (i := j) hj
    rcases hG.adj_or_adj_of_cross ha hb hadj_i hadj_j with h11 | h22
    · rw [← hi0, ← hj1] at h11
      have := adj_getVert_imp_eq_add_one hp (by omega) (by omega) h11
      omega
    · have hj_eq : j = i + 2 := by
        rw [← hj0, ← hi1] at h22
        exact adj_getVert_imp_eq_add_one hp (by omega) (by omega) h22.symm
      subst hj_eq
      have hlen4 : 4 ≤ p.length := by omega
      by_cases hi_pos : 0 < i
      · exact not_cross_at_length_sub_prefix hG hp hi_pos (by omega) ha hb hi0 hi1 hj0 hj1
      · let q := p.reverse
        have hq : q.length = G.dist v u := by simp [q, hp, G.dist_comm]
        let i' := p.length - (i + 3)
        have hi'_pos : 0 < i' := by omega
        have hi'3 : i' + 3 ≤ q.length := by simp [q]; omega
        have hq0 : q.getVert i' = b₁.val := by
          simp [q, Walk.getVert_reverse, i', show p.length - (p.length - (i + 3)) = i + 3 by omega,
            hj1]
        have hq1 : q.getVert (i' + 1) = a₂.val := by
          simp [q, Walk.getVert_reverse, i',
            show p.length - (p.length - (i + 3) + 1) = i + 2 by omega, hj0]
        have hq2 : q.getVert (i' + 2) = b₂.val := by
          simp [q, Walk.getVert_reverse, i',
            show p.length - (p.length - (i + 3) + 2) = i + 1 by omega, hi1]
        have hq3 : q.getVert (i' + 3) = a₁.val := by
          simp [q, Walk.getVert_reverse, i',
            show p.length - (p.length - (i + 3) + 3) = i by omega, hi0]
        exact not_cross_at_length_sub_prefix hG.symm hq hi'_pos hi'3 hb ha hq0 hq1 hq2 hq3
  · have hij1 : j ≠ i + 1 := by
      rintro rfl
      exact hb.ne (Subtype.ext (hj0 ▸ hi1))
    have hij2 : j ≠ i + 2 := by
      rintro rfl
      have hadj_i1 : G.Adj (p.getVert (i + 1)) (p.getVert (i + 2)) :=
        p.adj_getVert_succ (by omega)
      have ha2 : p.getVert (i + 2) ∈ A :=
        hG.isBipartiteWith.mem_of_mem_adj' (hi1 ▸ b₂.property) hadj_i1.symm
      exact Set.disjoint_left.mp hG.disjoint ha2 (hj0 ▸ b₁.property)
    have hadj_j : G.Adj a₂.val b₁.val := by
      simpa [hj0, hj1] using (p.adj_getVert_succ (i := j) hj).symm
    rcases hG.adj_or_adj_of_cross ha hb hadj_i hadj_j with h11 | h22
    · rw [← hi0, ← hj0] at h11
      have := adj_getVert_imp_eq_add_one hp (by omega) (by omega) h11
      omega
    · rw [← hi1, ← hj1] at h22
      have := adj_getVert_imp_eq_add_one hp (by omega) (by omega) h22.symm
      omega

/-- Under a biconvex `S`-ordering, every shortest walk whose length is not `3` is an `S`-path. -/
theorem IsBiconvexSOrdering.isSPath_of_length_eq_dist_ne_three
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexSOrdering A B)
    {u v : V} {p : G.Walk u v} (hp : p.length = G.dist u v) (hne : G.dist u v ≠ 3) :
    p.IsSPath A B := by
  intro a₁ a₂ b₁ b₂ ha hb ⟨h1, h2⟩
  obtain ⟨i, hi_len, hi_edge⟩ := (Walk.mk_mem_edges_iff_exists p).mp h1
  obtain ⟨j, hj_len, hj_edge⟩ := (Walk.mk_mem_edges_iff_exists p).mp h2
  have hij_ne : i ≠ j := by
    rintro rfl
    rcases Sym2.eq_iff.mp (hi_edge.symm.trans hj_edge) with ⟨haeq, _⟩ | ⟨habeq, _⟩
    · exact ha.ne (Subtype.ext haeq)
    · exact Set.disjoint_left.mp hG.disjoint a₁.property (habeq ▸ b₁.property)
  rcases lt_trichotomy i j with hij | heq | hji
  · rcases Sym2.eq_iff.mp hi_edge with ⟨hi0, hi1⟩ | ⟨hi0, hi1⟩
    · exact not_cross_ordered_step hG hp hne ha hb hij hj_len hi0 hi1 hj_edge
    · exact @not_cross_ordered_step V G B A (dualLinearOrder B) (dualLinearOrder A)
        hG.symm.dual _ _ p hp hne b₂ b₁ a₂ a₁ hb ha i j hij hj_len hi0 hi1
        (hj_edge.trans Sym2.eq_swap)
  · exact hij_ne heq
  · rcases Sym2.eq_iff.mp hj_edge with ⟨hj0, hj1⟩ | ⟨hj0, hj1⟩
    · exact @not_cross_ordered_step V G A B (dualLinearOrder A) (dualLinearOrder B)
        hG.dual _ _ p hp hne a₂ a₁ b₂ b₁ ha hb j i hji hi_len hj0 hj1 hi_edge
    · exact @not_cross_ordered_step V G B A ‹_› ‹_› hG.symm _ _ p hp hne b₁ b₂ a₁ a₂
        hb ha j i hji hi_len hj0 hj1 (hi_edge.trans Sym2.eq_swap)

/-- In a graph with a biconvex `S`-ordering, any two reachable vertices at distance `≠ 3` are
joined by a shortest walk that is both a simple path and an `S`-path. -/
theorem Walk.IsSPath.exists_shortest_walk_isSPath_of_dist_ne_three
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexSOrdering A B)
    {u v : V} (hr : G.Reachable u v) (hne : G.dist u v ≠ 3) :
    ∃ p : G.Walk u v, p.length = G.dist u v ∧ p.IsPath ∧ p.IsSPath A B := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  exact ⟨p, hp, p.isPath_of_length_eq_dist hp,
    hG.isSPath_of_length_eq_dist_ne_three hp hne⟩

/-- In a graph with a biconvex `S`-ordering, any two reachable vertices at distance `≠ 3` are
joined by a shortest simple `S`-path (`p.IsPath ∧ p.length = G.dist u v ∧ p.IsSPath A B`). -/
theorem Walk.IsSPath.exists_shortest_path_isSPath_of_dist_ne_three
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexSOrdering A B)
    {u v : V} (hr : G.Reachable u v) (hne : G.dist u v ≠ 3) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = G.dist u v ∧ p.IsSPath A B := by
  obtain ⟨p, hlen, hpath, hs⟩ :=
    Walk.IsSPath.exists_shortest_walk_isSPath_of_dist_ne_three hG hr hne
  exact ⟨p, hpath, hlen, hs⟩

/-- Any two reachable vertices in the left part `A` of a biconvex `S`-ordering are joined by a
shortest walk that is both a simple path and an `S`-path. -/
theorem Walk.IsSPath.exists_shortest_walk_isSPath_of_mem_left
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexSOrdering A B)
    {u v : V} (hr : G.Reachable u v) (hu : u ∈ A) (hv : v ∈ A) :
    ∃ p : G.Walk u v, p.length = G.dist u v ∧ p.IsPath ∧ p.IsSPath A B :=
  Walk.IsSPath.exists_shortest_walk_isSPath_of_dist_ne_three hG hr
    (hG.isBipartiteWith.dist_ne_three_of_mem_left hu hv)

/-- Any two reachable vertices in the right part `B` of a biconvex `S`-ordering are joined by a
shortest walk that is both a simple path and an `S`-path. -/
theorem Walk.IsSPath.exists_shortest_walk_isSPath_of_mem_right
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexSOrdering A B)
    {u v : V} (hr : G.Reachable u v) (hu : u ∈ B) (hv : v ∈ B) :
    ∃ p : G.Walk u v, p.length = G.dist u v ∧ p.IsPath ∧ p.IsSPath A B :=
  Walk.IsSPath.exists_shortest_walk_isSPath_of_dist_ne_three hG hr
    (hG.isBipartiteWith.dist_ne_three_of_mem_right hu hv)

/-- Any two reachable vertices in the left part `A` of a biconvex `S`-ordering are joined by a
shortest simple `S`-path. -/
theorem Walk.IsSPath.exists_shortest_path_isSPath_of_mem_left
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexSOrdering A B)
    {u v : V} (hr : G.Reachable u v) (hu : u ∈ A) (hv : v ∈ A) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = G.dist u v ∧ p.IsSPath A B :=
  Walk.IsSPath.exists_shortest_path_isSPath_of_dist_ne_three hG hr
    (hG.isBipartiteWith.dist_ne_three_of_mem_left hu hv)

/-- Any two reachable vertices in the right part `B` of a biconvex `S`-ordering are joined by a
shortest simple `S`-path. -/
theorem Walk.IsSPath.exists_shortest_path_isSPath_of_mem_right
    [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexSOrdering A B)
    {u v : V} (hr : G.Reachable u v) (hu : u ∈ B) (hv : v ∈ B) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = G.dist u v ∧ p.IsSPath A B :=
  Walk.IsSPath.exists_shortest_path_isSPath_of_dist_ne_three hG hr
    (hG.isBipartiteWith.dist_ne_three_of_mem_right hu hv)

end ShortestSPath

/-! ### 3. Strict Monotonicity on Simple `S`-Paths -/

section StrictMonotonicity

variable {V : Type*} {G : SimpleGraph V} {A B : Set V}

private lemma step_odd_of_step_even [LinearOrder A] [LinearOrder B]
    (hb : G.IsBipartiteWith A B) {u v : V} (hu : u ∈ B) {p : G.Walk u v}
    (hp : p.IsPath) (hs : p.IsSPath A B) {k : ℕ}
    (hk1 : 2 * (k + 1) ≤ p.length) (hk2 : 2 * (k + 1) + 1 ≤ p.length)
    (hb_lt : (⟨p.getVert (2 * k), hb.getVert_mem_right_of_even hu (by omega) ⟨k, by omega⟩⟩ : B) <
      ⟨p.getVert (2 * (k + 1)), hb.getVert_mem_right_of_even hu hk1 ⟨k + 1, by omega⟩⟩) :
    (⟨p.getVert (2 * k + 1), hb.getVert_mem_left_of_odd hu (by omega) ⟨k, rfl⟩⟩ : A) <
      ⟨p.getVert (2 * (k + 1) + 1),
        hb.getVert_mem_left_of_odd hu hk2 ⟨k + 1, rfl⟩⟩ := by
  let a₀ : A := ⟨p.getVert (2 * k + 1), hb.getVert_mem_left_of_odd hu (by omega) ⟨k, rfl⟩⟩
  let a₁ : A := ⟨p.getVert (2 * (k + 1) + 1), hb.getVert_mem_left_of_odd hu hk2 ⟨k + 1, rfl⟩⟩
  let b₀ : B := ⟨p.getVert (2 * k), hb.getVert_mem_right_of_even hu (by omega) ⟨k, by omega⟩⟩
  let b₁ : B := ⟨p.getVert (2 * (k + 1)), hb.getVert_mem_right_of_even hu hk1 ⟨k + 1, by omega⟩⟩
  by_contra hle
  have hne : a₁ ≠ a₀ := by
    intro heq
    have hinj := hp.getVert_injOn (by simp; omega) (by simp; omega) (congrArg Subtype.val heq)
    omega
  have ha_lt : a₁ < a₀ := lt_of_le_of_ne (not_lt.mp hle) hne
  have he1 : s(a₀.val, b₀.val) ∈ p.edges :=
    (Walk.mk_mem_edges_iff_exists p).mpr ⟨2 * k, by omega, Sym2.eq_swap⟩
  have he2 : s(a₁.val, b₁.val) ∈ p.edges :=
    (Walk.mk_mem_edges_iff_exists p).mpr ⟨2 * (k + 1), by omega, Sym2.eq_swap⟩
  exact hs.not_and_mem_edges ha_lt hb_lt ⟨he2, he1⟩

private lemma step_even_of_step_odd [LinearOrder A] [LinearOrder B]
    (hb : G.IsBipartiteWith A B) {u v : V} (hu : u ∈ B) {p : G.Walk u v}
    (hp : p.IsPath) (hs : p.IsSPath A B) {k : ℕ}
    (hk1 : 2 * (k + 1) + 1 ≤ p.length) (hk2 : 2 * (k + 2) ≤ p.length)
    (ha_lt : (⟨p.getVert (2 * k + 1), hb.getVert_mem_left_of_odd hu (by omega) ⟨k, rfl⟩⟩ : A) <
      ⟨p.getVert (2 * (k + 1) + 1), hb.getVert_mem_left_of_odd hu hk1 ⟨k + 1, rfl⟩⟩) :
    (⟨p.getVert (2 * (k + 1)), hb.getVert_mem_right_of_even hu (by omega) ⟨k + 1, by omega⟩⟩ : B) <
      ⟨p.getVert (2 * (k + 2)), hb.getVert_mem_right_of_even hu hk2 ⟨k + 2, by omega⟩⟩ := by
  let a₀ : A := ⟨p.getVert (2 * k + 1), hb.getVert_mem_left_of_odd hu (by omega) ⟨k, rfl⟩⟩
  let a₁ : A := ⟨p.getVert (2 * (k + 1) + 1), hb.getVert_mem_left_of_odd hu hk1 ⟨k + 1, rfl⟩⟩
  let b₁ : B :=
    ⟨p.getVert (2 * (k + 1)), hb.getVert_mem_right_of_even hu (by omega) ⟨k + 1, by omega⟩⟩
  let b₂ : B := ⟨p.getVert (2 * (k + 2)), hb.getVert_mem_right_of_even hu hk2 ⟨k + 2, by omega⟩⟩
  by_contra hle
  have hne : b₂ ≠ b₁ := by
    intro heq
    have hinj := hp.getVert_injOn (by simp; omega) (by simp; omega) (congrArg Subtype.val heq)
    omega
  have hb_lt : b₂ < b₁ := lt_of_le_of_ne (not_lt.mp hle) hne
  have he1 : s(a₀.val, b₁.val) ∈ p.edges :=
    (Walk.mk_mem_edges_iff_exists p).mpr ⟨2 * k + 1, by omega, rfl⟩
  have he2 : s(a₁.val, b₂.val) ∈ p.edges :=
    (Walk.mk_mem_edges_iff_exists p).mpr ⟨2 * (k + 1) + 1, by omega, rfl⟩
  exact hs.not_and_mem_edges ha_lt hb_lt ⟨he1, he2⟩

private lemma step_mono_of_first_step [LinearOrder A] [LinearOrder B]
    (hb : G.IsBipartiteWith A B) {u v : V} (hu : u ∈ B) {p : G.Walk u v}
    (hp : p.IsPath) (hs : p.IsSPath A B) (h2 : 2 ≤ p.length)
    (h01 : (⟨p.getVert 0, hb.getVert_mem_right_of_even hu (by omega) Even.zero⟩ : B) <
      ⟨p.getVert 2, hb.getVert_mem_right_of_even hu h2 ⟨1, rfl⟩⟩) :
    ∀ k : ℕ,
      (∀ hk : 2 * (k + 1) ≤ p.length,
        (⟨p.getVert (2 * k), hb.getVert_mem_right_of_even hu (by omega) ⟨k, by omega⟩⟩ : B) <
          ⟨p.getVert (2 * (k + 1)), hb.getVert_mem_right_of_even hu hk ⟨k + 1, by omega⟩⟩) ∧
      (∀ hk : 2 * (k + 1) + 1 ≤ p.length,
        (⟨p.getVert (2 * k + 1), hb.getVert_mem_left_of_odd hu (by omega) ⟨k, rfl⟩⟩ : A) <
          ⟨p.getVert (2 * (k + 1) + 1),
            hb.getVert_mem_left_of_odd hu hk ⟨k + 1, rfl⟩⟩) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ ↦ h01, fun hk ↦ step_odd_of_step_even hb hu hp hs h2 hk h01⟩
  | succ k ih =>
    have hbe : ∀ hk : 2 * (k + 2) ≤ p.length,
        (⟨p.getVert (2 * (k + 1)),
          hb.getVert_mem_right_of_even hu (by omega) ⟨k + 1, by omega⟩⟩ : B) <
        ⟨p.getVert (2 * (k + 2)), hb.getVert_mem_right_of_even hu hk ⟨k + 2, by omega⟩⟩ := by
      intro hk
      exact step_even_of_step_odd hb hu hp hs (by omega) hk (ih.2 (by omega))
    refine ⟨hbe, fun hk ↦ step_odd_of_step_even hb hu hp hs (by omega) hk (hbe (by omega))⟩

private lemma chain_even_lt [LinearOrder B]
    (hb : G.IsBipartiteWith A B) {u v : V} (hu : u ∈ B) {p : G.Walk u v}
    (hstep : ∀ k : ℕ, ∀ hk : 2 * (k + 1) ≤ p.length,
      (⟨p.getVert (2 * k), hb.getVert_mem_right_of_even hu (by omega) ⟨k, by omega⟩⟩ : B) <
        ⟨p.getVert (2 * (k + 1)), hb.getVert_mem_right_of_even hu hk ⟨k + 1, by omega⟩⟩)
    {i j : ℕ} (hij : i < j) (hj : 2 * j ≤ p.length) :
    ∃ (hi : p.getVert (2 * i) ∈ B) (hj' : p.getVert (2 * j) ∈ B),
      (⟨p.getVert (2 * i), hi⟩ : B) < ⟨p.getVert (2 * j), hj'⟩ := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hij' | rfl
    · obtain ⟨hi, hjB, hlt⟩ := ih hij' (by omega)
      exact ⟨hi, hb.getVert_mem_right_of_even hu hj ⟨j + 1, by omega⟩,
        lt_trans hlt (hstep j hj)⟩
    · exact ⟨hb.getVert_mem_right_of_even hu (by omega) ⟨i, by omega⟩,
        hb.getVert_mem_right_of_even hu hj ⟨i + 1, by omega⟩, hstep i hj⟩

private lemma chain_odd_lt [LinearOrder A]
    (hb : G.IsBipartiteWith A B) {u v : V} (hu : u ∈ B) {p : G.Walk u v}
    (hstep : ∀ k : ℕ, ∀ hk : 2 * (k + 1) + 1 ≤ p.length,
      (⟨p.getVert (2 * k + 1), hb.getVert_mem_left_of_odd hu (by omega) ⟨k, rfl⟩⟩ : A) <
        ⟨p.getVert (2 * (k + 1) + 1), hb.getVert_mem_left_of_odd hu hk ⟨k + 1, rfl⟩⟩)
    {i j : ℕ} (hij : i < j) (hj : 2 * j + 1 ≤ p.length) :
    ∃ (hi : p.getVert (2 * i + 1) ∈ A) (hj' : p.getVert (2 * j + 1) ∈ A),
      (⟨p.getVert (2 * i + 1), hi⟩ : A) < ⟨p.getVert (2 * j + 1), hj'⟩ := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hij' | rfl
    · obtain ⟨hi, hjA, hlt⟩ := ih hij' (by omega)
      exact ⟨hi, hb.getVert_mem_left_of_odd hu hj ⟨j + 1, rfl⟩,
        lt_trans hlt (hstep j hj)⟩
    · exact ⟨hb.getVert_mem_left_of_odd hu (by omega) ⟨i, rfl⟩,
        hb.getVert_mem_left_of_odd hu hj ⟨i + 1, rfl⟩, hstep i hj⟩

/-- Along any simple `S`-path between `u, v ∈ B` with `u < v` in `B`, all even-indexed vertices
(in `B`) strictly increase in `B` and all odd-indexed vertices (in `A`) strictly increase in `A`. -/
theorem Walk.IsSPath.strictMono_even_odd_of_isSPath [LinearOrder A] [LinearOrder B]
    (hb : G.IsBipartiteWith A B) {u v : V} (hu : u ∈ B) (hv : v ∈ B)
    (huv : (⟨u, hu⟩ : B) < ⟨v, hv⟩) {p : G.Walk u v} (hp : p.IsPath) (hs : p.IsSPath A B) :
    (∀ ⦃i j : ℕ⦄, i < j → 2 * j ≤ p.length →
      ∃ (hi : p.getVert (2 * i) ∈ B) (hj : p.getVert (2 * j) ∈ B),
        (⟨p.getVert (2 * i), hi⟩ : B) < ⟨p.getVert (2 * j), hj⟩) ∧
    (∀ ⦃i j : ℕ⦄, i < j → 2 * j + 1 ≤ p.length →
      ∃ (hi : p.getVert (2 * i + 1) ∈ A) (hj : p.getVert (2 * j + 1) ∈ A),
        (⟨p.getVert (2 * i + 1), hi⟩ : A) < ⟨p.getVert (2 * j + 1), hj⟩) := by
  have hne : u ≠ v := fun h ↦ huv.ne (Subtype.ext h)
  have hpos : 0 < p.length :=
    Nat.pos_of_ne_zero fun h ↦ hne (Walk.Nil.eq (Walk.length_eq_zero_iff.mp h))
  obtain ⟨m, hm⟩ := hb.even_length_of_mem_right hu hv p
  have hlen2 : 2 ≤ p.length := by omega
  let b0 : B := ⟨p.getVert 0, hb.getVert_mem_right_of_even hu (by omega) Even.zero⟩
  let b1 : B := ⟨p.getVert 2, hb.getVert_mem_right_of_even hu hlen2 ⟨1, rfl⟩⟩
  have hb01_ne : b0 ≠ b1 := by
    intro heq
    have hinj := hp.getVert_injOn (by simp) (by simp [hlen2]) (congrArg Subtype.val heq)
    omega
  have h01_lt : b0 < b1 := by
    rcases lt_trichotomy b0 b1 with h | h | h
    · exact h
    · exact False.elim (hb01_ne h)
    · have hdual := @step_mono_of_first_step V G A B (dualLinearOrder A) (dualLinearOrder B)
        hb u v hu p hp hs.dual hlen2 h
      have hchain := @chain_even_lt V G A B (dualLinearOrder B)
        hb u v hu p (fun k hk ↦ (hdual k).1 hk) 0 m (by omega) (by omega)
      obtain ⟨h0', hm', hlt⟩ := hchain
      have huv_rev : (⟨v, hv⟩ : B) < ⟨u, hu⟩ := by
        simpa [dualLinearOrder_lt_iff, show 2 * m = p.length by omega] using hlt
      exact False.elim (lt_asymm huv huv_rev)
  have hstep := step_mono_of_first_step hb hu hp hs hlen2 h01_lt
  exact ⟨fun _ _ hij hj ↦ chain_even_lt hb hu (fun k hk ↦ (hstep k).1 hk) hij hj,
    fun _ _ hij hj ↦ chain_odd_lt hb hu (fun k hk ↦ (hstep k).2 hk) hij hj⟩

/-- Under a biconvex `S`-ordering, any simple `S`-path between `u, v ∈ B` with `u < v` in `B`
has strictly increasing even-indexed vertices in `B` and strictly increasing odd-indexed vertices
in `A`. -/
theorem IsBiconvexSOrdering.strictMono_even_odd_of_isSPath [LinearOrder A] [LinearOrder B]
    (hG : G.IsBiconvexSOrdering A B) {u v : V} (hu : u ∈ B) (hv : v ∈ B)
    (huv : (⟨u, hu⟩ : B) < ⟨v, hv⟩) {p : G.Walk u v} (hp : p.IsPath) (hs : p.IsSPath A B) :
    (∀ ⦃i j : ℕ⦄, i < j → 2 * j ≤ p.length →
      ∃ (hi : p.getVert (2 * i) ∈ B) (hj : p.getVert (2 * j) ∈ B),
        (⟨p.getVert (2 * i), hi⟩ : B) < ⟨p.getVert (2 * j), hj⟩) ∧
    (∀ ⦃i j : ℕ⦄, i < j → 2 * j + 1 ≤ p.length →
      ∃ (hi : p.getVert (2 * i + 1) ∈ A) (hj : p.getVert (2 * j + 1) ∈ A),
        (⟨p.getVert (2 * i + 1), hi⟩ : A) < ⟨p.getVert (2 * j + 1), hj⟩) :=
  Walk.IsSPath.strictMono_even_odd_of_isSPath hG.isBipartiteWith hu hv huv hp hs

/-- Along any simple `S`-path between `u, v ∈ A` with `u < v` in `A`, all odd-indexed vertices
(in `B`) strictly increase in `B` and all even-indexed vertices (in `A`) strictly increase
in `A`. -/
theorem Walk.IsSPath.strictMono_odd_even_of_isSPath [LinearOrder A] [LinearOrder B]
    (hb : G.IsBipartiteWith A B) {u v : V} (hu : u ∈ A) (hv : v ∈ A)
    (huv : (⟨u, hu⟩ : A) < ⟨v, hv⟩) {p : G.Walk u v} (hp : p.IsPath) (hs : p.IsSPath A B) :
    (∀ ⦃i j : ℕ⦄, i < j → 2 * j + 1 ≤ p.length →
      ∃ (hi : p.getVert (2 * i + 1) ∈ B) (hj : p.getVert (2 * j + 1) ∈ B),
        (⟨p.getVert (2 * i + 1), hi⟩ : B) < ⟨p.getVert (2 * j + 1), hj⟩) ∧
    (∀ ⦃i j : ℕ⦄, i < j → 2 * j ≤ p.length →
      ∃ (hi : p.getVert (2 * i) ∈ A) (hj : p.getVert (2 * j) ∈ A),
        (⟨p.getVert (2 * i), hi⟩ : A) < ⟨p.getVert (2 * j), hj⟩) := by
  have h := Walk.IsSPath.strictMono_even_odd_of_isSPath hb.symm hu hv huv hp hs.symm
  exact ⟨h.2, h.1⟩

/-- Under a biconvex `S`-ordering, any simple `S`-path between `u, v ∈ A` with `u < v` in `A`
has strictly increasing odd-indexed vertices in `B` and strictly increasing even-indexed vertices
in `A`. -/
theorem IsBiconvexSOrdering.strictMono_odd_even_of_isSPath [LinearOrder A] [LinearOrder B]
    (hG : G.IsBiconvexSOrdering A B) {u v : V} (hu : u ∈ A) (hv : v ∈ A)
    (huv : (⟨u, hu⟩ : A) < ⟨v, hv⟩) {p : G.Walk u v} (hp : p.IsPath) (hs : p.IsSPath A B) :
    (∀ ⦃i j : ℕ⦄, i < j → 2 * j + 1 ≤ p.length →
      ∃ (hi : p.getVert (2 * i + 1) ∈ B) (hj : p.getVert (2 * j + 1) ∈ B),
        (⟨p.getVert (2 * i + 1), hi⟩ : B) < ⟨p.getVert (2 * j + 1), hj⟩) ∧
    (∀ ⦃i j : ℕ⦄, i < j → 2 * j ≤ p.length →
      ∃ (hi : p.getVert (2 * i) ∈ A) (hj : p.getVert (2 * j) ∈ A),
        (⟨p.getVert (2 * i), hi⟩ : A) < ⟨p.getVert (2 * j), hj⟩) :=
  Walk.IsSPath.strictMono_odd_even_of_isSPath hG.isBipartiteWith hu hv huv hp hs

/-- Given two reachable vertices `u, v ∈ B` with `u < v` in `B` under a biconvex `S`-ordering,
there exists a shortest alternating simple `S`-path `p` of even length `2 * m ≥ 2` whose
even-indexed vertices in `B` and odd-indexed vertices in `A` are both strictly increasing. -/
theorem Walk.IsSPath.exists_bipartite_alternating_isSPath_even [LinearOrder A] [LinearOrder B]
    (hG : G.IsBiconvexSOrdering A B) {u v : V} (hr : G.Reachable u v)
    (hu : u ∈ B) (hv : v ∈ B) (huv : (⟨u, hu⟩ : B) < ⟨v, hv⟩) :
    ∃ (m : ℕ) (p : G.Walk u v) (b : Fin (m + 1) → B) (a : Fin m → A),
      1 ≤ m ∧
      p.IsPath ∧
      p.length = G.dist u v ∧
      p.length = 2 * m ∧
      p.IsSPath A B ∧
      StrictMono b ∧
      StrictMono a ∧
      b 0 = ⟨u, hu⟩ ∧
      b (Fin.last m) = ⟨v, hv⟩ ∧
      (∀ i : Fin (m + 1), (b i).val = p.getVert (2 * i.val)) ∧
      (∀ i : Fin m, (a i).val = p.getVert (2 * i.val + 1)) ∧
      (∀ i : Fin m, G.Adj (b i.castSucc).val (a i).val ∧ G.Adj (a i).val (b i.succ).val) := by
  obtain ⟨p, hlen, hpath, hs⟩ :=
    Walk.IsSPath.exists_shortest_walk_isSPath_of_mem_right hG hr hu hv
  have hne : u ≠ v := fun h ↦ huv.ne (Subtype.ext h)
  have hpos : 0 < p.length :=
    Nat.pos_of_ne_zero fun h ↦ hne (Walk.Nil.eq (Walk.length_eq_zero_iff.mp h))
  obtain ⟨m, hm⟩ := hG.isBipartiteWith.even_length_of_mem_right hu hv p
  have hm_eq : p.length = 2 * m := by omega
  have hm1 : 1 ≤ m := by omega
  let b : Fin (m + 1) → B := fun i ↦
    ⟨p.getVert (2 * i.val),
      hG.isBipartiteWith.getVert_mem_right_of_even hu (by omega) ⟨i.val, by omega⟩⟩
  let a : Fin m → A := fun i ↦
    ⟨p.getVert (2 * i.val + 1),
      hG.isBipartiteWith.getVert_mem_left_of_odd hu (by omega) ⟨i.val, rfl⟩⟩
  obtain ⟨hb_mono, ha_mono⟩ := hG.strictMono_even_odd_of_isSPath hu hv huv hpath hs
  refine ⟨m, p, b, a, hm1, hpath, hlen, hm_eq, hs, ?_, ?_, ?_, ?_, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  · intro i j hij
    obtain ⟨_, _, hlt⟩ := hb_mono hij (by omega)
    exact hlt
  · intro i j hij
    obtain ⟨_, _, hlt⟩ := ha_mono hij (by omega)
    exact hlt
  · apply Subtype.ext; simp [b]
  · apply Subtype.ext
    simpa [b, hm_eq] using Walk.getVert_length p
  · intro i
    refine ⟨?_, ?_⟩
    · simpa [b, a] using p.adj_getVert_succ (i := 2 * i.val) (by omega)
    · simpa [b, a, show 2 * (i.val + 1) = 2 * i.val + 1 + 1 by omega] using
        p.adj_getVert_succ (i := 2 * i.val + 1) (by omega)

end StrictMonotonicity

/-! ### 4. Sharpness at Distance `3` on `pathGraph 4` -/

section Sharpness

/-- Equipping `A = {0, 2}` (`0 < 2`) and `B = {1, 3}` with the reversed order `3 < 1` via
`dualLinearOrder` still yields a biconvex `S`-ordering of `pathGraph 4`. -/
theorem isBiconvexSOrdering_pathGraph_four_dualRight :
    @IsBiconvexSOrdering (Fin 4) (pathGraph 4) ({0, 2} : Set (Fin 4)) ({1, 3} : Set (Fin 4))
      inferInstance (dualLinearOrder ({1, 3} : Set (Fin 4))) := by
  refine ⟨isBiconvexSOrdering_pathGraph_four.isBiconvexOrdering.dual_right, ?_⟩
  rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ ha hb _ _
  have ha1' : a₁ = 0 ∨ a₁ = 2 := by simpa using ha₁
  have ha2' : a₂ = 0 ∨ a₂ = 2 := by simpa using ha₂
  have hb1' : b₁ = 1 ∨ b₁ = 3 := by simpa using hb₁
  have hb2' : b₂ = 1 ∨ b₂ = 3 := by simpa using hb₂
  have ha_lt : a₁ < a₂ := ha
  have hb_lt : b₂ < b₁ := hb
  have ha2_eq : a₂ = 2 := by
    rcases ha1' with h1 | h1 <;> rcases ha2' with h2 | h2 <;>
      simp only [h1, h2] at ha_lt ⊢ <;> revert ha_lt <;> decide
  have hb2_eq : b₂ = 1 := by
    rcases hb1' with h1 | h1 <;> rcases hb2' with h2 | h2 <;>
      simp only [h1, h2] at hb_lt ⊢ <;> revert hb_lt <;> decide
  exact Or.inr (by simp only [ha2_eq, hb2_eq]; decide)

/-- The distance between `0` and `3` in `pathGraph 4` is `3`. -/
theorem dist_zero_three_pathGraph_four : (pathGraph 4).dist 0 3 = 3 := by
  let p03 : (pathGraph 4).Walk 0 3 :=
    .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (by decide) .nil))
  have hle : (pathGraph 4).dist 0 3 ≤ 3 := by simpa [p03] using dist_le p03
  have hge : 3 ≤ (pathGraph 4).dist 0 3 := by
    obtain ⟨p, hp⟩ := (connected_pathGraph_add_one 3 0 3).exists_walk_length_eq_dist
    rw [← hp]
    cases p with
    | @cons _ w _ h0w p1 =>
      have hw : w = 1 := by clear p1 hp; revert w h0w; decide
      subst hw
      cases p1 with
      | @cons _ z _ h1z p2 =>
        cases p2 with
        | nil =>
          exact False.elim ((by decide : ¬ (pathGraph 4).Adj 1 3) h1z)
        | cons _ _ => simp
  omega

/-- Under the biconvex `S`-ordering `A = {0, 2}` (`0 < 2`) and `B = {1, 3}` (`3 < 1`) of
`pathGraph 4`, no shortest walk from `0` to `3` is an `S`-path. -/
theorem not_exists_isSPath_shortest_pathGraph_four :
    ¬ ∃ p : (pathGraph 4).Walk 0 3,
      p.length = (pathGraph 4).dist 0 3 ∧
      @Walk.IsSPath (Fin 4) (pathGraph 4) ({0, 2} : Set (Fin 4)) ({1, 3} : Set (Fin 4))
        inferInstance (dualLinearOrder ({1, 3} : Set (Fin 4))) 0 3 p := by
  rintro ⟨p, hlen, hs⟩
  rw [dist_zero_three_pathGraph_four] at hlen
  have hedges : s((0 : Fin 4), 1) ∈ p.edges ∧ s((2 : Fin 4), 3) ∈ p.edges := by
    cases p with
    | @cons _ w _ h0w p1 =>
      have hw : w = 1 := by clear p1 hlen hs; revert w h0w; decide
      subst hw
      cases p1 with
      | @cons _ z _ h1z p2 =>
        cases p2 with
        | nil => simp at hlen
        | @cons _ t _ hzt p3 =>
          cases p3 with
          | nil =>
            have hz : z = 2 := by
              have hz' : z = 0 ∨ z = 2 := by clear hzt hlen hs; revert z h1z; decide
              rcases hz' with rfl | rfl
              · exact False.elim ((by decide : ¬ (pathGraph 4).Adj 0 3) hzt)
              · rfl
            subst hz
            simp [Walk.edges_cons]
          | cons _ _ => simp at hlen
  let a₁ : ({0, 2} : Set (Fin 4)) := ⟨0, by simp⟩
  let a₂ : ({0, 2} : Set (Fin 4)) := ⟨2, by simp⟩
  let b₁ : ({1, 3} : Set (Fin 4)) := ⟨3, by simp⟩
  let b₂ : ({1, 3} : Set (Fin 4)) := ⟨1, by simp⟩
  have ha : a₁ < a₂ := by decide
  have hb : @LT.lt ({1, 3} : Set (Fin 4)) (dualLinearOrder ({1, 3} : Set (Fin 4))).toLT b₁ b₂ :=
    by decide
  exact hs ha hb hedges

/-- Sharpness of the `dist ≠ 3` condition on `pathGraph 4`: `pathGraph 4` is connected and
admits a biconvex `S`-ordering (`A = {0, 2}`, `0 < 2`; `B = {1, 3}`, `3 < 1`) with
`(pathGraph 4).dist 0 3 = 3` and no shortest `(0, 3)`-`S`-path. -/
theorem exists_biconvexSOrdering_and_not_exists_shortest_isSPath_dist_three :
    ∃ (A B : Set (Fin 4)) (_ : LinearOrder A) (_ : LinearOrder B),
      (pathGraph 4).Connected ∧
        (pathGraph 4).IsBiconvexSOrdering A B ∧
        (pathGraph 4).dist 0 3 = 3 ∧
        ¬ ∃ p : (pathGraph 4).Walk 0 3, p.length = (pathGraph 4).dist 0 3 ∧ p.IsSPath A B :=
  ⟨{0, 2}, {1, 3}, inferInstance, dualLinearOrder ({1, 3} : Set (Fin 4)),
    connected_pathGraph_add_one 3,
    isBiconvexSOrdering_pathGraph_four_dualRight,
    dist_zero_three_pathGraph_four,
    not_exists_isSPath_shortest_pathGraph_four⟩

/-- General sharpness witness for the `dist ≠ 3` hypothesis in
`SimpleGraph.Walk.IsSPath.exists_shortest_walk_isSPath_of_dist_ne_three`. -/
theorem exists_connected_biconvexSOrdering_not_exists_shortest_isSPath :
    ∃ (V : Type) (G : SimpleGraph V) (A B : Set V) (_ : LinearOrder A) (_ : LinearOrder B)
      (u v : V),
      G.Connected ∧ G.IsBiconvexSOrdering A B ∧ G.dist u v = 3 ∧
        ¬ ∃ p : G.Walk u v, p.length = G.dist u v ∧ p.IsSPath A B :=
  let ⟨A, B, ordA, ordB, hconn, hS, hdist, hno⟩ :=
    exists_biconvexSOrdering_and_not_exists_shortest_isSPath_dist_three
  ⟨Fin 4, pathGraph 4, A, B, ordA, ordB, 0, 3, hconn, hS, hdist, hno⟩

end Sharpness

end SimpleGraph

end
