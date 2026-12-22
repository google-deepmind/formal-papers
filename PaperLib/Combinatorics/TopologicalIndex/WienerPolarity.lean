/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
public import PaperLib.Combinatorics.TopologicalIndex.HyperZagreb
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Girth

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth

/-!
# Distance-Pair Counts and the Wiener Polarity Index

Theory (under standard Lean axioms) of distance-`k` vertex-pair counts $d(G, k)$ and the Wiener
polarity index $W_P(G) = d(G, 3)$ on finite simple graphs `G : SimpleGraph V` (`[Fintype V]`):

1. **Distance-`k` pair counts and Wiener polarity index** (`SimpleGraph.distPairCount`,
   `SimpleGraph.wienerPolarityIndex`, Wiener 1947): decidability-free definition on `[Fintype V]`
   via extended graph distance `SimpleGraph.edist`, ordered-pair parity identity
   `2 * d(G, k) = #{(u, v) | k ≠ 0 ∧ edist(u, v) = k}`, connected off-diagonal and strict-order
   formulas in terms of `SimpleGraph.dist`, isomorphism invariance, diameter vanishing above
   `ediam` and `diam`, edge-count evaluation $d(G, 1) = |E(G)|$, and connected distance-layer
   partition identities across `Finset.Icc 1 G.diam` (valid for all finite connected graphs,
   including subsingleton vertex types).
2. **Gutman–Das distance-two identity** (Gutman–Das 2004): for every finite $\{C_3, C_4\}$-free
   simple graph, $d(G, 2) = \frac{1}{2} M_1(G) - |E(G)|$.
3. **Liu–Liu sharp Zagreb bound on the Wiener polarity index** (Liu–Liu 2011; Du–Li–Shi 2009):
   for every finite simple graph $G$,
   $$W_P(G) \le RM_2(G) = M_2(G) - M_1(G) + |E(G)|,$$
   with equality if and only if $7 \le \mathrm{egirth}(G)$, and for connected $G$ if and only if
   $G$ is a tree or $7 \le \mathrm{girth}(G)$.
4. **Path, cycle, and sharpness benchmarks**: exact formulas $W_P(P_l) = l - 3$ for all
   $l \in \mathbb{N}$ and $W_P(C_m) = m$ for $m \ge 7$, together with concrete evaluations on
   $P_4$ ($1 = 1$), $C_6$ ($3 < 6$), and $C_7$ ($7 = 7$).

## Main declarations

- **Distance-`k` pair counts and basic API**: `SimpleGraph.distPairCount`,
  `SimpleGraph.distPairCount_def`, `SimpleGraph.wienerPolarityIndex`,
  `SimpleGraph.wienerPolarityIndex_def`, `SimpleGraph.distPairCount_zero`,
  `SimpleGraph.distPairCount_bot`, `SimpleGraph.wienerPolarityIndex_bot`,
  `SimpleGraph.distPairCount_eq_zero_of_ediam_lt`, `SimpleGraph.wienerPolarityIndex_top`,
  `SimpleGraph.two_mul_distPairCount_eq_card_filter`,
  `SimpleGraph.Connected.two_mul_distPairCount_eq_card_offDiag`,
  `SimpleGraph.Connected.distPairCount_eq_card_lt`, `SimpleGraph.Iso.distPairCount_eq`,
  `SimpleGraph.Iso.wienerPolarityIndex_eq`,
  `SimpleGraph.Connected.distPairCount_eq_zero_of_diam_lt`,
  `SimpleGraph.distPairCount_one_eq_card_edgeFinset`,
  `SimpleGraph.Connected.sum_erase_dist_eq_two_mul_sum_distPairCount`,
  `SimpleGraph.Connected.two_mul_sum_distPairCount_eq`.
- **Gutman–Das distance-two formula**:
  `SimpleGraph.distPairCount_two_eq_half_firstZagrebIndex_sub_edges`.
- **Liu–Liu Wiener polarity bound and equality characterization**:
  `SimpleGraph.wienerPolarityIndex_le_reducedSecondZagrebIndex`,
  `SimpleGraph.wienerPolarityIndex_le`,
  `SimpleGraph.wienerPolarityIndex_eq_reducedSecondZagrebIndex_iff`,
  `SimpleGraph.wienerPolarityIndex_eq_iff_seven_le_egirth`,
  `SimpleGraph.Connected.wienerPolarityIndex_eq_iff`.
- **Path, cycle, and benchmark evaluations**:
  `SimpleGraph.wienerPolarityIndex_pathGraph`,
  `SimpleGraph.wienerPolarityIndex_cycleGraph_of_seven_le`,
  `SimpleGraph.wienerPolarityIndex_pathGraph_four`,
  `SimpleGraph.reducedSecondZagrebIndex_pathGraph_four`,
  `SimpleGraph.wienerPolarityIndex_eq_reducedSecondZagrebIndex_pathGraph_four`,
  `SimpleGraph.wienerPolarityIndex_cycleGraph_six`,
  `SimpleGraph.reducedSecondZagrebIndex_cycleGraph_six`,
  `SimpleGraph.wienerPolarityIndex_lt_reducedSecondZagrebIndex_cycleGraph_six`,
  `SimpleGraph.wienerPolarityIndex_cycleGraph_seven`,
  `SimpleGraph.reducedSecondZagrebIndex_cycleGraph_seven`,
  `SimpleGraph.wienerPolarityIndex_eq_reducedSecondZagrebIndex_cycleGraph_seven`.

## References

* Sanju Vaidya, Cheng Chang, *Vulnerability Measures and Zagreb Indices of Graphs*,
  arXiv:2505.24707 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Distance-`k` Vertex Pair Count and Wiener Polarity Index -/

section DistPairCount

private lemma card_filter_symm_irrefl {α : Type*} [Fintype α] [LinearOrder α]
    (P : α → α → Prop) [DecidableRel P] (hirr : ∀ a, ¬ P a a)
    (hsym : ∀ a b, P a b → P b a) :
    #(Finset.univ.filter (fun p : α × α ↦ P p.1 p.2)) =
      2 * #(Finset.univ.filter (fun p : α × α ↦ p.1 < p.2 ∧ P p.1 p.2)) := by
  let s := Finset.univ.filter (fun p : α × α ↦ P p.1 p.2)
  let s₁ := Finset.univ.filter (fun p : α × α ↦ p.1 < p.2 ∧ P p.1 p.2)
  let s₂ := Finset.univ.filter (fun p : α × α ↦ p.2 < p.1 ∧ P p.1 p.2)
  have hunion : s = s₁ ∪ s₂ := by
    ext ⟨a, b⟩
    simp only [s, s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hp ↦ ?_, fun h ↦ h.elim And.right And.right⟩
    have hne : a ≠ b := fun hab ↦ hirr a (hab ▸ hp)
    exact (lt_or_gt_of_ne hne).elim (fun hlt ↦ .inl ⟨hlt, hp⟩) (fun hgt ↦ .inr ⟨hgt, hp⟩)
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h₁ h₂
    simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact lt_asymm h₁.1 h₂.1
  have hswap : #s₂ = #s₁ :=
    Finset.card_bij (fun p _ ↦ p.swap)
      (fun ⟨a, b⟩ h ↦ by
        simp only [s₂, s₁, Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap_prod_mk] at h ⊢
        exact ⟨h.1, hsym a b h.2⟩)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun ⟨a, b⟩ h ↦ ⟨(b, a), by
        simp only [s₂, s₁, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
        exact ⟨h.1, hsym a b h.2⟩, rfl⟩)
  change #s = 2 * #s₁
  rw [hunion, Finset.card_union_of_disjoint hdisj, hswap, two_mul]

/-- The **distance-`k` vertex pair count** $d(G, k)$ of a finite simple graph `G`, defined for
`k : ℕ` as the number of unordered pairs of vertices at extended graph distance `k` (with
`d(G, 0) = 0`). -/
noncomputable def distPairCount {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  #(Finset.univ.filter (fun p : V × V ↦ k ≠ 0 ∧ G.edist p.1 p.2 = (k : ℕ∞))) / 2

/-- Definitional expansion of `SimpleGraph.distPairCount`. -/
theorem distPairCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.distPairCount k =
      #(Finset.univ.filter (fun p : V × V ↦ k ≠ 0 ∧ G.edist p.1 p.2 = (k : ℕ∞))) / 2 := by
  rfl

/-- The **Wiener polarity index** $W_P(G) = d(G, 3)$ of a finite simple graph `G`, counting
unordered pairs of vertices at shortest-path distance `3`. -/
noncomputable def wienerPolarityIndex {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  G.distPairCount 3

/-- Definitional expansion of `SimpleGraph.wienerPolarityIndex` as `G.distPairCount 3`. -/
theorem wienerPolarityIndex_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.wienerPolarityIndex = G.distPairCount 3 := by
  rfl

/-- At distance `0`, `SimpleGraph.distPairCount` vanishes by convention. -/
@[simp, grind =]
theorem distPairCount_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.distPairCount 0 = 0 := by
  simp [distPairCount]

/-- Every distance-`k` pair count of the edgeless graph `⊥` vanishes. -/
@[simp, grind =]
theorem distPairCount_bot {V : Type*} [Fintype V] (k : ℕ) :
    (⊥ : SimpleGraph V).distPairCount k = 0 := by
  rw [distPairCount_def]
  suffices Finset.univ.filter
      (fun p : V × V ↦ k ≠ 0 ∧ (⊥ : SimpleGraph V).edist p.1 p.2 = (k : ℕ∞)) = ∅ by
    simp [this]
  ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
    not_and]
  intro hk
  by_cases huv : u = v
  · subst huv
    rw [edist_self]
    exact fun h ↦ hk (Nat.cast_eq_zero.mp h.symm)
  · rw [edist_bot_of_ne huv]
    exact (ENat.natCast_ne_top k).symm

/-- The Wiener polarity index of the edgeless graph `⊥` is `0`. -/
@[simp, grind =]
theorem wienerPolarityIndex_bot {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).wienerPolarityIndex = 0 := by
  rw [wienerPolarityIndex_def, distPairCount_bot]

/-- If the extended diameter of `G` is strictly less than `k`, then `G` has no vertex pairs at
distance `k`. -/
theorem distPairCount_eq_zero_of_ediam_lt {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : G.ediam < (k : ℕ∞)) : G.distPairCount k = 0 := by
  rw [distPairCount_def]
  suffices Finset.univ.filter (fun p : V × V ↦ k ≠ 0 ∧ G.edist p.1 p.2 = (k : ℕ∞)) = ∅ by
    simp [this]
  ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
    not_and]
  intro _ heq
  exact (edist_le_ediam.trans_lt h).ne heq

/-- The Wiener polarity index of the complete graph `⊤` is `0`. -/
@[simp, grind =]
theorem wienerPolarityIndex_top {V : Type*} [Fintype V] :
    (⊤ : SimpleGraph V).wienerPolarityIndex = 0 := by
  rw [wienerPolarityIndex_def]
  refine distPairCount_eq_zero_of_ediam_lt ?_
  have hle : (⊤ : SimpleGraph V).ediam ≤ 1 := by
    refine ediam_le_of_edist_le fun u v ↦ ?_
    by_cases huv : u = v
    · simp [huv]
    · simp [edist_top_of_ne huv]
  exact hle.trans_lt (by decide)

/-- Twice `G.distPairCount k` equals the number of ordered vertex pairs `(u, v)` with `k ≠ 0` and
`G.edist u v = k`. -/
theorem two_mul_distPairCount_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) :
    2 * G.distPairCount k =
      #(Finset.univ.filter (fun p : V × V ↦ k ≠ 0 ∧ G.edist p.1 p.2 = (k : ℕ∞))) := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  let P : Fin (Fintype.card V) → Fin (Fintype.card V) → Prop :=
    fun i j ↦ k ≠ 0 ∧ G.edist (e.symm i) (e.symm j) = (k : ℕ∞)
  have hirr : ∀ i, ¬ P i i := by
    rintro i ⟨hk, heq⟩
    rw [edist_self] at heq
    exact hk (Nat.cast_eq_zero.mp heq.symm)
  have hsym : ∀ i j, P i j → P j i := fun i j ⟨hk, heq⟩ ↦ ⟨hk, by rwa [edist_comm]⟩
  have hcard :
      #(Finset.univ.filter (fun p : V × V ↦ k ≠ 0 ∧ G.edist p.1 p.2 = (k : ℕ∞))) =
        #(Finset.univ.filter (fun q : Fin (Fintype.card V) × Fin (Fintype.card V) ↦ P q.1 q.2)) :=
    Finset.card_bij (fun p _ ↦ (e p.1, e p.2))
      (fun ⟨u, v⟩ h ↦ by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at h ⊢
        exact h)
      (fun ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h ↦ by
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
        exact Prod.ext (e.injective h₁) (e.injective h₂))
      (fun ⟨i, j⟩ h ↦ ⟨(e.symm i, e.symm j), by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
        exact h, by simp⟩)
  rw [distPairCount_def, hcard, card_filter_symm_irrefl P hirr hsym,
    Nat.mul_div_right _ (by decide)]

/-- In a connected finite graph, twice `G.distPairCount k` (`1 ≤ k`) equals the number of distinct
ordered pairs `(u, v)` at `ℕ`-valued distance `G.dist u v = k`. -/
theorem Connected.two_mul_distPairCount_eq_card_offDiag {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {k : ℕ} (hk : 1 ≤ k) :
    2 * G.distPairCount k =
      #(Finset.univ.offDiag.filter (fun p : V × V ↦ G.dist p.1 p.2 = k)) := by
  rw [G.two_mul_distPairCount_eq_card_filter k]
  congr 1
  ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag]
  have hreach : G.Reachable u v := hG u v
  rw [← hreach.coe_dist_eq_edist, Nat.cast_inj]
  refine ⟨fun ⟨hk0, hd⟩ ↦ ⟨?_, hd⟩, fun ⟨_, hd⟩ ↦ ⟨by omega, hd⟩⟩
  rintro rfl
  rw [dist_self] at hd
  exact hk0 hd.symm

/-- In a connected finite graph on a linearly ordered vertex type, `G.distPairCount k` (`1 ≤ k`)
counts ordered pairs `(u, v)` with `u < v` and `G.dist u v = k`. -/
theorem Connected.distPairCount_eq_card_lt {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.Connected) {k : ℕ} (hk : 1 ≤ k) :
    G.distPairCount k =
      #(Finset.univ.filter (fun p : V × V ↦ p.1 < p.2 ∧ G.dist p.1 p.2 = k)) := by
  have h2 := hG.two_mul_distPairCount_eq_card_offDiag hk
  have hoff : Finset.univ.offDiag.filter (fun p : V × V ↦ G.dist p.1 p.2 = k) =
      Finset.univ.filter (fun p : V × V ↦ G.dist p.1 p.2 = k) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
    refine ⟨And.right, fun hd ↦ ⟨?_, hd⟩⟩
    rintro rfl
    rw [dist_self] at hd
    omega
  have hirr : ∀ a : V, ¬ G.dist a a = k := fun a h ↦ by
    rw [dist_self] at h
    omega
  have hsym : ∀ a b : V, G.dist a b = k → G.dist b a = k := fun a b h ↦ by rwa [dist_comm]
  rw [hoff, card_filter_symm_irrefl (fun a b ↦ G.dist a b = k) hirr hsym] at h2
  omega

/-- Graph isomorphisms preserve `SimpleGraph.distPairCount`. -/
theorem Iso.distPairCount_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.distPairCount k = H.distPairCount k := by
  rw [distPairCount_def, distPairCount_def]
  congr 1
  refine Finset.card_bij (fun p _ ↦ (e p.1, e p.2))
    (fun ⟨u, v⟩ h ↦ ?_)
    (fun ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h ↦ ?_)
    (fun ⟨x, y⟩ h ↦ ⟨(e.symm x, e.symm y), ?_, by simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    rwa [e.edist_eq]
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext (e.injective h₁) (e.injective h₂)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    simpa using (e.symm.edist_eq x y).trans h.2 |> And.intro h.1

/-- Graph isomorphisms preserve `SimpleGraph.wienerPolarityIndex`. -/
theorem Iso.wienerPolarityIndex_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.wienerPolarityIndex = H.wienerPolarityIndex :=
  e.distPairCount_eq 3

/-- In a connected finite graph, `G.distPairCount k` vanishes whenever `G.diam < k`. -/
theorem Connected.distPairCount_eq_zero_of_diam_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {k : ℕ} (hk : G.diam < k) : G.distPairCount k = 0 := by
  have : Nonempty V := hG.nonempty
  have hntop : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hG
  have hdiam : (G.diam : ℕ∞) = G.ediam := natCast_diam_eq_ediam_iff.mpr hntop
  exact distPairCount_eq_zero_of_ediam_lt (hdiam ▸ Nat.cast_lt.mpr hk)

/-- The number of vertex pairs at distance `1` in a finite simple graph equals `#G.edgeFinset`. -/
theorem distPairCount_one_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.distPairCount 1 = #G.edgeFinset := by
  have h2 := G.two_mul_distPairCount_eq_card_filter 1
  have hcard :
      #(Finset.univ.filter (fun p : V × V ↦ 1 ≠ 0 ∧ G.edist p.1 p.2 = ((1 : ℕ) : ℕ∞))) =
        ∑ u : V, G.degree u := by
    have hfilt :
        #(Finset.univ.filter (fun p : V × V ↦ 1 ≠ 0 ∧ G.edist p.1 p.2 = ((1 : ℕ) : ℕ∞))) =
          #(Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2)) := by
      congr 1
      ext ⟨u, v⟩
      simp [edist_eq_one_iff_adj]
    rw [hfilt, Finset.card_eq_sum_ones, ← Finset.univ_product_univ, Finset.sum_filter,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, ← G.card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp [mem_neighborFinset]
  rw [hcard, G.sum_degrees_eq_twice_card_edges] at h2
  omega

/-- Distance-layer decomposition for any distance-dependent weight `w : ℕ → ℝ` on a connected
finite simple graph (valid unconditionally, including subsingleton vertex types). -/
theorem Connected.sum_erase_dist_eq_two_mul_sum_distPairCount {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected) (w : ℕ → ℝ) :
    (∑ u : V, ∑ v ∈ Finset.univ.erase u, w (G.dist u v)) =
      2 * ∑ k ∈ Finset.Icc 1 G.diam, (G.distPairCount k : ℝ) * w k := by
  have : Nonempty V := hG.nonempty
  have hntop : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hG
  have hoff : (∑ u : V, ∑ v ∈ Finset.univ.erase u, w (G.dist u v)) =
      ∑ p ∈ (Finset.univ : Finset V).offDiag, w (G.dist p.1 p.2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset V).offDiag)
      (t := Finset.univ) (g := Prod.fst) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hset : ((Finset.univ : Finset V).offDiag.filter fun p ↦ p.1 = u) =
        (Finset.univ.erase u).map ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_map, Finset.mem_erase]
      constructor
      · rintro ⟨hab, rfl⟩
        exact ⟨b, ⟨hab.symm, trivial⟩, rfl⟩
      · rintro ⟨v, ⟨hvu, _⟩, hpair⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact ⟨hvu.symm, rfl⟩
    rw [hset, Finset.sum_map]
    rfl
  have hmaps : ∀ p ∈ (Finset.univ : Finset V).offDiag,
      G.dist p.1 p.2 ∈ Finset.Icc 1 G.diam := by
    intro ⟨u, v⟩ hp
    have huv : u ≠ v := (Finset.mem_offDiag.mp hp).2.2
    exact Finset.mem_Icc.mpr ⟨(hG u v).pos_dist_of_ne huv, G.dist_le_diam hntop⟩
  rw [hoff, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [Finset.sum_congr rfl (g := fun _ ↦ w k) (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]),
    Finset.sum_const, nsmul_eq_mul, ← hG.two_mul_distPairCount_eq_card_offDiag hk1]
  push_cast
  ring

/-- Distance-layer partition identity on any connected finite simple graph: summing
`2 * d(G, k)` over `1 ≤ k ≤ G.diam` yields `|V| * (|V| - 1)`. -/
theorem Connected.two_mul_sum_distPairCount_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    2 * ∑ k ∈ Finset.Icc 1 G.diam, (G.distPairCount k : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  classical
  have : Nonempty V := hG.nonempty
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have h := (hG.sum_erase_dist_eq_two_mul_sum_distPairCount (fun _ ↦ (1 : ℝ))).symm
  simp only [mul_one, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, nsmul_eq_mul] at h
  rwa [Nat.cast_sub hpos, Nat.cast_one] at h

end DistPairCount

/-! ### 2. Gutman–Das Theorem: Distance-Two Pairs in $\{C_3, C_4\}$-Free Graphs -/

section GutmanDas

/-- **Gutman–Das Theorem** (2004): in any finite triangle-free and $C_4$-free simple graph `G`,
the number of unordered vertex pairs at distance `2` satisfies
$d(G, 2) = \frac{1}{2} M_1(G) - |E(G)|$. -/
theorem distPairCount_two_eq_half_firstZagrebIndex_sub_edges {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htri : G.CliqueFree 3)
    (hquad : (cycleGraph 4).Free G) :
    (G.distPairCount 2 : ℝ) = G.firstZagrebIndex / 2 - (#G.edgeFinset : ℝ) := by
  classical
  let W : Finset (V × V × V) :=
    Finset.univ.filter (fun t ↦ t.2.1 ≠ t.2.2 ∧ G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2)
  let S₂ : Finset (V × V) :=
    Finset.univ.filter (fun p : V × V ↦ 2 ≠ 0 ∧ G.edist p.1 p.2 = ((2 : ℕ) : ℕ∞))
  have hc4 := free_cycleGraph_four_iff_card_commonNeighbors_le_one.mp hquad
  have hbij : #W = #S₂ :=
    Finset.card_bij (fun t _ ↦ t.2)
      (fun ⟨w, u, v⟩ ht ↦ by
        simp only [W, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_ofNat] at ht ⊢
        rcases ht with ⟨huv, hwu, hwv⟩
        have hnot_adj : ¬ G.Adj u v := fun hadj ↦
          htri {w, u, v} (is3Clique_triple_iff.mpr ⟨hwu, hwv, hadj⟩)
        refine ⟨by decide, G.edist_eq_two_iff.mpr ⟨huv, hnot_adj, ⟨w, ?_⟩⟩⟩
        exact G.mem_commonNeighbors.mpr ⟨hwu.symm, hwv.symm⟩)
      (fun ⟨w₁, u₁, v₁⟩ ht₁ ⟨w₂, u₂, v₂⟩ ht₂ heq ↦ by
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hw₁ : w₁ ∈ G.neighborFinset u₁ ∩ G.neighborFinset v₁ :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ w₁).mpr ht₁.2.1.symm,
            (G.mem_neighborFinset v₁ w₁).mpr ht₁.2.2.symm⟩
        have hw₂ : w₂ ∈ G.neighborFinset u₁ ∩ G.neighborFinset v₁ :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ w₂).mpr ht₂.2.1.symm,
            (G.mem_neighborFinset v₁ w₂).mpr ht₂.2.2.symm⟩
        have hw : w₁ = w₂ := Finset.card_le_one_iff.mp (hc4 ht₁.1) hw₁ hw₂
        exact Prod.ext hw rfl)
      (fun ⟨u, v⟩ hp ↦ by
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_ofNat] at hp
        obtain ⟨huv, _, ⟨w, hw⟩⟩ := G.edist_eq_two_iff.mp hp.2
        obtain ⟨huw, hvw⟩ := G.mem_commonNeighbors.mp hw
        exact ⟨(w, u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, huw.symm, hvw.symm⟩,
          rfl⟩)
  have hcount : (#W : ℝ) = G.firstZagrebIndex - 2 * (#G.edgeFinset : ℝ) := by
    have hfib : #W = ∑ w : V, #(G.neighborFinset w).offDiag := by
      have htot := (Finset.sum_card_fiberwise_eq_card_filter W Finset.univ Prod.fst).symm
      simp only [Finset.mem_univ, Finset.filter_true] at htot
      rw [htot]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hset : W.filter (fun t ↦ t.1 = w) =
          ((G.neighborFinset w).offDiag).map
            ⟨fun p ↦ (w, p), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
        ext ⟨w', u, v⟩
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_offDiag, mem_neighborFinset]
        constructor
        · rintro ⟨⟨huv, hwu, hwv⟩, rfl⟩
          exact ⟨(u, v), ⟨hwu, hwv, huv⟩, rfl⟩
        · rintro ⟨⟨u', v'⟩, ⟨hwu, hwv, huv⟩, heq⟩
          obtain ⟨rfl, hpair⟩ := Prod.mk.inj heq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          exact ⟨⟨huv, hwu, hwv⟩, rfl⟩
      rw [hset, Finset.card_map]
    have hdeg_term : ∀ d : ℕ, ((d * d - d : ℕ) : ℝ) = (d : ℝ) ^ 2 - (d : ℝ) := fun d ↦ by
      have hle : d ≤ d * d := Nat.le_mul_self d
      rw [Nat.cast_sub hle, Nat.cast_mul, sq]
    rw [hfib, Nat.cast_sum]
    simp only [Finset.offDiag_card, G.card_neighborFinset_eq_degree, hdeg_term,
      Finset.sum_sub_distrib, ← G.firstZagrebIndex_eq_sum_degree_sq]
    have hedges : (∑ x : V, (G.degree x : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    rw [hedges]
  have h2 : (2 : ℝ) * (G.distPairCount 2 : ℝ) = (#S₂ : ℝ) := by
    exact_mod_cast G.two_mul_distPairCount_eq_card_filter 2
  have hW_eq : (#W : ℝ) = (#S₂ : ℝ) := by exact_mod_cast hbij
  linarith

end GutmanDas

/-! ### 3. Liu–Liu Theorem: Sharp Zagreb Bound on the Wiener Polarity Index -/

section LiuLiu

private def polarityWitnessFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset ((V × V) × G.Dart) :=
  Finset.univ.filter (fun q ↦
    G.Adj q.1.1 q.2.fst ∧ q.1.1 ≠ q.2.snd ∧ G.Adj q.2.snd q.1.2 ∧ q.1.2 ≠ q.2.fst)

private lemma card_polarityWitnessFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (#(polarityWitnessFinset G) : ℝ) = 2 * G.reducedSecondZagrebIndex := by
  have hfib : #(polarityWitnessFinset G) =
      ∑ d : G.Dart, (G.degree d.fst - 1) * (G.degree d.snd - 1) := by
    have htot := (Finset.sum_card_fiberwise_eq_card_filter
      (polarityWitnessFinset G) Finset.univ Prod.snd).symm
    simp only [Finset.mem_univ, Finset.filter_true] at htot
    rw [htot]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hset : (polarityWitnessFinset G).filter (fun q ↦ q.2 = d) =
        (((G.neighborFinset d.fst).erase d.snd) ×ˢ
          ((G.neighborFinset d.snd).erase d.fst)).map
          ⟨fun p ↦ (p, d), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
      ext ⟨⟨x, y⟩, d'⟩
      simp only [polarityWitnessFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map, Finset.mem_product, Finset.mem_erase, mem_neighborFinset]
      constructor
      · rintro ⟨⟨hxu, hxv, hvy, hyu⟩, rfl⟩
        exact ⟨(x, y), ⟨⟨hxv, hxu.symm⟩, ⟨hyu, hvy⟩⟩, rfl⟩
      · rintro ⟨⟨x', y'⟩, ⟨⟨hxv, hux⟩, ⟨hyu, hvy⟩⟩, heq⟩
        obtain ⟨hpair, rfl⟩ := Prod.mk.inj heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact ⟨⟨hux.symm, hxv, hvy, hyu⟩, rfl⟩
    have hmem₁ : d.snd ∈ G.neighborFinset d.fst :=
      (G.mem_neighborFinset d.fst d.snd).mpr d.adj
    have hmem₂ : d.fst ∈ G.neighborFinset d.snd :=
      (G.mem_neighborFinset d.snd d.fst).mpr d.adj.symm
    rw [hset, Finset.card_map, Finset.card_product,
      Finset.card_erase_of_mem hmem₁, Finset.card_erase_of_mem hmem₂,
      G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree]
  rw [hfib, Nat.cast_sum]
  have hcast : ∀ d : G.Dart,
      (((G.degree d.fst - 1) * (G.degree d.snd - 1) : ℕ) : ℝ) =
        ((G.degree d.fst : ℝ) - 1) * ((G.degree d.snd : ℝ) - 1) := fun d ↦ by
    have h1 : 1 ≤ G.degree d.fst := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.one_le_card.mpr ⟨d.snd, (G.mem_neighborFinset _ _).mpr d.adj⟩
    have h2 : 1 ≤ G.degree d.snd := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.one_le_card.mpr ⟨d.fst, (G.mem_neighborFinset _ _).mpr d.adj.symm⟩
    rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]
  simp_rw [hcast]
  rw [reducedSecondZagrebIndex_def, edgeDegreeSum_def, edgeWeightSum_def, Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := Dart.edge) (t := G.edgeFinset)
      (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem)]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    have hpair : (Finset.univ.filter fun d : G.Dart ↦ d.edge = s(u, v)) =
        {⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} := by
      ext ⟨⟨a, b⟩, hab⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun h ↦ (Sym2.eq_iff.mp h).elim
          (fun ⟨ha, hb⟩ ↦ by subst ha hb; exact .inl rfl)
          (fun ⟨ha, hb⟩ ↦ by subst ha hb; exact .inr rfl),
        fun h ↦ h.elim (fun h' ↦ by cases h'; rfl) (fun h' ↦ by cases h'; exact Sym2.eq_swap)⟩
    have hne : (⟨(u, v), huv⟩ : G.Dart) ≠ ⟨(v, u), huv.symm⟩ := fun h ↦
      G.ne_of_adj huv (congrArg (fun d : G.Dart ↦ d.fst) h)
    rw [hpair, Finset.sum_pair hne]
    change ((G.degree u : ℝ) - 1) * ((G.degree v : ℝ) - 1) +
        ((G.degree v : ℝ) - 1) * ((G.degree u : ℝ) - 1) =
      2 * (((G.degree u : ℝ) - 1) * ((G.degree v : ℝ) - 1))
    ring

private lemma edist_three_subset_image_polarityWitness {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset.univ.filter (fun p : V × V ↦ 3 ≠ 0 ∧ G.edist p.1 p.2 = ((3 : ℕ) : ℕ∞)) ⊆
      (polarityWitnessFinset G).image Prod.fst := by
  intro ⟨x, y⟩ hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨w, hw⟩ := G.exists_walk_of_edist_eq_coe (k := 3) hp.2
  have hxu : G.Adj x (w.getVert 1) := by
    simpa using w.adj_getVert_succ (by omega : 0 < w.length)
  have huv : G.Adj (w.getVert 1) (w.getVert 2) := by
    simpa using w.adj_getVert_succ (by omega : 1 < w.length)
  have hvy : G.Adj (w.getVert 2) y := by
    have h3 : w.getVert (2 + 1) = y := by
      have hlen : 2 + 1 = w.length := hw.symm
      rw [hlen, w.getVert_length]
    simpa [h3] using w.adj_getVert_succ (by omega : 2 < w.length)
  have hxv : x ≠ w.getVert 2 := by
    intro hxv
    rw [← hxv] at hvy
    have hle : G.edist x y ≤ 1 := by simpa using hvy.toWalk.edist_le
    rw [hp.2] at hle
    exact absurd hle (by decide)
  have hyu : y ≠ w.getVert 1 := by
    intro hyu
    rw [← hyu] at hxu
    have hle : G.edist x y ≤ 1 := by simpa using hxu.toWalk.edist_le
    rw [hp.2] at hle
    exact absurd hle (by decide)
  exact Finset.mem_image.mpr ⟨((x, y), ⟨(w.getVert 1, w.getVert 2), huv⟩),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu, hxv, hvy, hyu⟩, rfl⟩

/-- **Liu–Liu Inequality** (2011): in any finite simple graph `G`, the Wiener polarity index is at
most the reduced second Zagreb index $RM_2(G) = \sum_{\{u, v\} \in E(G)} (d_u - 1)(d_v - 1)$. -/
theorem wienerPolarityIndex_le_reducedSecondZagrebIndex {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.wienerPolarityIndex : ℝ) ≤ G.reducedSecondZagrebIndex := by
  classical
  have hsub := Finset.card_le_card (edist_three_subset_image_polarityWitness G)
  have himg : #((polarityWitnessFinset G).image Prod.fst) ≤ #(polarityWitnessFinset G) :=
    Finset.card_image_le
  have hnat : 2 * G.wienerPolarityIndex ≤ #(polarityWitnessFinset G) := by
    rw [wienerPolarityIndex_def, G.two_mul_distPairCount_eq_card_filter 3]
    exact hsub.trans himg
  have hreal : (2 : ℝ) * (G.wienerPolarityIndex : ℝ) ≤ (#(polarityWitnessFinset G) : ℝ) := by
    exact_mod_cast hnat
  rw [card_polarityWitnessFinset_eq G] at hreal
  linarith

/-- **Liu–Liu Zagreb Upper Bound** (2011): in any finite simple graph `G`,
$W_P(G) \le M_2(G) - M_1(G) + |E(G)|$. -/
theorem wienerPolarityIndex_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.wienerPolarityIndex : ℝ) ≤
      G.secondZagrebIndex - G.firstZagrebIndex + (#G.edgeFinset : ℝ) := by
  rw [← G.reducedSecondZagrebIndex_eq]
  exact G.wienerPolarityIndex_le_reducedSecondZagrebIndex

private lemma not_free_cycleGraph_three {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ¬ (cycleGraph 3).Free G := by
  let f : Fin 3 → V | 0 => a | 1 => b | 2 => c
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij ⊢
    all_goals first | exact False.elim (G.ne_of_adj hab hij) |
      exact False.elim (G.ne_of_adj hab.symm hij) | exact False.elim (G.ne_of_adj hbc hij) |
      exact False.elim (G.ne_of_adj hbc.symm hij) | exact False.elim (G.ne_of_adj hca hij) |
      exact False.elim (G.ne_of_adj hca.symm hij)
  have hcopy : (cycleGraph 3).Copy G := ⟨⟨f, by
    intro i j hadj
    fin_cases i <;> fin_cases j
    all_goals first
      | exact False.elim ((by decide : ¬ (cycleGraph 3).Adj _ _) hadj)
      | exact hab | exact hab.symm | exact hbc | exact hbc.symm
      | exact hca | exact hca.symm⟩, hinj⟩
  exact fun hfree ↦ hfree hcopy.isContained

private lemma not_free_cycleGraph_four {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ¬ (cycleGraph 4).Free G := by
  let f : Fin 4 → V | 0 => a | 1 => b | 2 => c | 3 => d
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij ⊢
    all_goals first | exact False.elim (hac hij) | exact False.elim (hac hij.symm) |
      exact False.elim (hbd hij) | exact False.elim (hbd hij.symm) |
      exact False.elim (G.ne_of_adj hab hij) | exact False.elim (G.ne_of_adj hab.symm hij) |
      exact False.elim (G.ne_of_adj hbc hij) | exact False.elim (G.ne_of_adj hbc.symm hij) |
      exact False.elim (G.ne_of_adj hcd hij) | exact False.elim (G.ne_of_adj hcd.symm hij) |
      exact False.elim (G.ne_of_adj hda hij) | exact False.elim (G.ne_of_adj hda.symm hij)
  have hcopy : (cycleGraph 4).Copy G := ⟨⟨f, by
    intro i j hadj
    fin_cases i <;> fin_cases j
    all_goals first
      | exact False.elim ((by decide : ¬ (cycleGraph 4).Adj _ _) hadj)
      | exact hab | exact hab.symm | exact hbc | exact hbc.symm
      | exact hcd | exact hcd.symm | exact hda | exact hda.symm⟩, hinj⟩
  exact fun hfree ↦ hfree hcopy.isContained

private lemma not_free_cycleGraph_five {V : Type*} {G : SimpleGraph V} {a b c d e : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hea : G.Adj e a)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) :
    ¬ (cycleGraph 5).Free G := by
  let f : Fin 5 → V | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij ⊢
    all_goals first |
      exact False.elim (hac hij) | exact False.elim (hac hij.symm) |
      exact False.elim (had hij) | exact False.elim (had hij.symm) |
      exact False.elim (hbd hij) | exact False.elim (hbd hij.symm) |
      exact False.elim (hbe hij) | exact False.elim (hbe hij.symm) |
      exact False.elim (hce hij) | exact False.elim (hce hij.symm) |
      exact False.elim (G.ne_of_adj hab hij) | exact False.elim (G.ne_of_adj hab.symm hij) |
      exact False.elim (G.ne_of_adj hbc hij) | exact False.elim (G.ne_of_adj hbc.symm hij) |
      exact False.elim (G.ne_of_adj hcd hij) | exact False.elim (G.ne_of_adj hcd.symm hij) |
      exact False.elim (G.ne_of_adj hde hij) | exact False.elim (G.ne_of_adj hde.symm hij) |
      exact False.elim (G.ne_of_adj hea hij) | exact False.elim (G.ne_of_adj hea.symm hij)
  have hcopy : (cycleGraph 5).Copy G := ⟨⟨f, by
    intro i j hadj
    fin_cases i <;> fin_cases j
    all_goals first
      | exact False.elim ((by decide : ¬ (cycleGraph 5).Adj _ _) hadj)
      | exact hab | exact hab.symm | exact hbc | exact hbc.symm
      | exact hcd | exact hcd.symm | exact hde | exact hde.symm
      | exact hea | exact hea.symm⟩, hinj⟩
  exact fun hfree ↦ hfree hcopy.isContained

private lemma not_free_cycleGraph_six {V : Type*} {G : SimpleGraph V} {a b c d e z : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (hez : G.Adj e z) (hza : G.Adj z a)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hbz : b ≠ z)
    (hce : c ≠ e) (hcz : c ≠ z) (hdz : d ≠ z) :
    ¬ (cycleGraph 6).Free G := by
  let f : Fin 6 → V | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => z
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij ⊢
    all_goals first |
      exact False.elim (hac hij) | exact False.elim (hac hij.symm) |
      exact False.elim (had hij) | exact False.elim (had hij.symm) |
      exact False.elim (hae hij) | exact False.elim (hae hij.symm) |
      exact False.elim (hbd hij) | exact False.elim (hbd hij.symm) |
      exact False.elim (hbe hij) | exact False.elim (hbe hij.symm) |
      exact False.elim (hbz hij) | exact False.elim (hbz hij.symm) |
      exact False.elim (hce hij) | exact False.elim (hce hij.symm) |
      exact False.elim (hcz hij) | exact False.elim (hcz hij.symm) |
      exact False.elim (hdz hij) | exact False.elim (hdz hij.symm) |
      exact False.elim (G.ne_of_adj hab hij) | exact False.elim (G.ne_of_adj hab.symm hij) |
      exact False.elim (G.ne_of_adj hbc hij) | exact False.elim (G.ne_of_adj hbc.symm hij) |
      exact False.elim (G.ne_of_adj hcd hij) | exact False.elim (G.ne_of_adj hcd.symm hij) |
      exact False.elim (G.ne_of_adj hde hij) | exact False.elim (G.ne_of_adj hde.symm hij) |
      exact False.elim (G.ne_of_adj hez hij) | exact False.elim (G.ne_of_adj hez.symm hij) |
      exact False.elim (G.ne_of_adj hza hij) | exact False.elim (G.ne_of_adj hza.symm hij)
  have hcopy : (cycleGraph 6).Copy G := ⟨⟨f, by
    intro i j hadj
    fin_cases i <;> fin_cases j
    all_goals first
      | exact False.elim ((by decide : ¬ (cycleGraph 6).Adj _ _) hadj)
      | exact hab | exact hab.symm | exact hbc | exact hbc.symm
      | exact hcd | exact hcd.symm | exact hde | exact hde.symm
      | exact hez | exact hez.symm | exact hza | exact hza.symm⟩, hinj⟩
  exact fun hfree ↦ hfree hcopy.isContained

private lemma enat_eq_three_of_le_three {e : ℕ∞} (hle : e ≤ 3) (h0 : e ≠ 0) (h1 : e ≠ 1)
    (h2 : e ≠ 2) : e = 3 := by
  have hntop : e ≠ ⊤ := (hle.trans_lt (by decide)).ne
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp hntop
  have hk3 : k ≤ 3 := Nat.cast_le.mp (show (k : ℕ∞) ≤ ((3 : ℕ) : ℕ∞) from hle)
  have hk0 : k ≠ 0 := fun h ↦ h0 (by simp [h])
  have hk1 : k ≠ 1 := fun h ↦ h1 (by simp [h])
  have hk2 : k ≠ 2 := fun h ↦ h2 (by simp [h])
  have hk_eq : k = 3 := by omega
  simp [hk_eq]

private lemma enat_eq_two_of_le_two_of_three_le_add_one {e : ℕ∞} (hle : e ≤ 2) (hge : 3 ≤ e + 1) :
    e = 2 := by
  have hntop : e ≠ ⊤ := (hle.trans_lt (by decide)).ne
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp hntop
  have hk2 : k ≤ 2 := Nat.cast_le.mp (show (k : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) from hle)
  have hk_ge : 3 ≤ k + 1 :=
    Nat.cast_le.mp (show ((3 : ℕ) : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) by simpa using hge)
  have hk_eq : k = 2 := by omega
  simp [hk_eq]

private lemma edist_eq_three_of_mem_polarityWitness {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hg : (7 : ℕ∞) ≤ G.egirth)
    {q : (V × V) × G.Dart} (hq : q ∈ polarityWitnessFinset G) :
    G.edist q.1.1 q.1.2 = 3 := by
  rcases q with ⟨⟨x, y⟩, ⟨⟨u, v⟩, huv⟩⟩
  simp only [polarityWitnessFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  rcases hq with ⟨hxu, hxv, hvy, hyu⟩
  have hg' : ((7 : ℕ) : ℕ∞) ≤ G.egirth := hg
  have hfree := le_egirth_iff_forall_free_cycleGraph.mp hg'
  have h3 := hfree 3 (by decide) (by decide)
  have h4 := hfree 4 (by decide) (by decide)
  have h5 := hfree 5 (by decide) (by decide)
  have hle3 : G.edist x y ≤ 3 := by
    simpa using (Walk.cons hxu (Walk.cons huv (Walk.cons hvy Walk.nil))).edist_le
  have hne0 : G.edist x y ≠ 0 := by
    intro h0
    have hxy : x = y := edist_eq_zero_iff.mp h0
    subst hxy
    exact not_free_cycleGraph_three hxu huv hvy h3
  have hne1 : G.edist x y ≠ 1 := by
    intro h1
    have hxy : G.Adj x y := edist_eq_one_iff_adj.mp h1
    exact not_free_cycleGraph_four hxu huv hvy hxy.symm hxv hyu.symm h4
  have hne2 : G.edist x y ≠ 2 := by
    intro h2
    obtain ⟨hxy, _, ⟨t, ht⟩⟩ := G.edist_eq_two_iff.mp h2
    obtain ⟨hxt, hyt⟩ := G.mem_commonNeighbors.mp ht
    have hut : u ≠ t := by
      rintro rfl
      exact not_free_cycleGraph_three huv hvy hyt h3
    have hvt : v ≠ t := by
      rintro rfl
      exact not_free_cycleGraph_three hxu huv hxt.symm h3
    exact not_free_cycleGraph_five hxu huv hvy hyt hxt.symm hxv hxy hyu.symm hut hvt h5
  exact enat_eq_three_of_le_three hle3 hne0 hne1 hne2

private lemma injOn_fst_polarityWitness {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hg : (7 : ℕ∞) ≤ G.egirth) :
    Set.InjOn Prod.fst (polarityWitnessFinset G : Set ((V × V) × G.Dart)) := by
  intro ⟨⟨x₁, y₁⟩, ⟨⟨u₁, v₁⟩, huv₁⟩⟩ hq₁ ⟨⟨x₂, y₂⟩, ⟨⟨u₂, v₂⟩, huv₂⟩⟩ hq₂ heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (heq : (x₁, y₁) = (x₂, y₂))
  have hed : G.edist x₁ y₁ = 3 := edist_eq_three_of_mem_polarityWitness hg hq₁
  simp only [Finset.mem_coe, polarityWitnessFinset, Finset.mem_filter, Finset.mem_univ,
    true_and] at hq₁ hq₂
  rcases hq₁ with ⟨hxu₁, hxv₁, hvy₁, hyu₁⟩
  rcases hq₂ with ⟨hxu₂, hxv₂, hvy₂, hyu₂⟩
  have hg' : ((7 : ℕ) : ℕ∞) ≤ G.egirth := hg
  have hfree := le_egirth_iff_forall_free_cycleGraph.mp hg'
  have h4 := hfree 4 (by decide) (by decide)
  have h6 := hfree 6 (by decide) (by decide)
  have hdu₁ : G.edist x₁ u₁ = 1 := edist_eq_one_iff_adj.mpr hxu₁
  have hdu₂ : G.edist x₁ u₂ = 1 := edist_eq_one_iff_adj.mpr hxu₂
  have hdv₁ : G.edist x₁ v₁ = 2 := by
    have hle : G.edist x₁ v₁ ≤ 2 := by
      simpa using (Walk.cons hxu₁ (Walk.cons huv₁ Walk.nil)).edist_le
    have htri := G.edist_triangle (u := x₁) (v := v₁) (w := y₁)
    rw [hed, edist_eq_one_iff_adj.mpr hvy₁] at htri
    exact enat_eq_two_of_le_two_of_three_le_add_one hle htri
  have hdv₂ : G.edist x₁ v₂ = 2 := by
    have hle : G.edist x₁ v₂ ≤ 2 := by
      simpa using (Walk.cons hxu₂ (Walk.cons huv₂ Walk.nil)).edist_le
    have htri := G.edist_triangle (u := x₁) (v := v₂) (w := y₁)
    rw [hed, edist_eq_one_iff_adj.mpr hvy₂] at htri
    exact enat_eq_two_of_le_two_of_three_le_add_one hle htri
  have ne_of_edist {a b : V} (hne : G.edist x₁ a ≠ G.edist x₁ b) : a ≠ b :=
    fun hab ↦ hne (hab ▸ rfl)
  by_cases hu : u₁ = u₂ <;> by_cases hv : v₁ = v₂
  · subst hu hv
    rfl
  · subst hu
    exact False.elim (not_free_cycleGraph_four huv₁ hvy₁ hvy₂.symm huv₂.symm hyu₁.symm hv h4)
  · subst hv
    exact False.elim (not_free_cycleGraph_four hxu₁ huv₁ huv₂.symm hxu₂.symm hxv₁ hu h4)
  · exfalso
    refine not_free_cycleGraph_six hxu₁ huv₁ hvy₁ hvy₂.symm huv₂.symm hxu₂.symm
      hxv₁ (ne_of_edist (by rw [edist_self, hed]; decide))
      (ne_of_edist (by rw [edist_self, hdv₂]; decide))
      hyu₁.symm (ne_of_edist (by rw [hdu₁, hdv₂]; decide)) hu
      hv (ne_of_edist (by rw [hdv₁, hdu₂]; decide))
      (ne_of_edist (by rw [hed, hdu₂]; decide)) h6

private lemma seven_le_egirth_of_polarity_conditions {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hedist : ∀ q ∈ polarityWitnessFinset G, G.edist q.1.1 q.1.2 = 3)
    (hinj : Set.InjOn Prod.fst (polarityWitnessFinset G : Set ((V × V) × G.Dart))) :
    (7 : ℕ∞) ≤ G.egirth := by
  change ((7 : ℕ) : ℕ∞) ≤ G.egirth
  rw [le_egirth_iff_forall_free_cycleGraph]
  intro m hm3 hm7
  by_contra hnot_free
  obtain ⟨c⟩ := hnot_free
  have hm_cases : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl
  · have hq : ((c 0, c 0), ⟨(c 1, c 2), c.toHom.map_adj (by decide)⟩) ∈
        polarityWitnessFinset G :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.toHom.map_adj (by decide),
        c.injective.ne (by decide), c.toHom.map_adj (by decide), c.injective.ne (by decide)⟩
    have h3 := hedist _ hq
    simp at h3
  · have hq : ((c 0, c 3), ⟨(c 1, c 2), c.toHom.map_adj (by decide)⟩) ∈
        polarityWitnessFinset G :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.toHom.map_adj (by decide),
        c.injective.ne (by decide), c.toHom.map_adj (by decide), c.injective.ne (by decide)⟩
    have h3 := hedist _ hq
    have h1 : G.edist (c 0) (c 3) = 1 :=
      edist_eq_one_iff_adj.mpr (c.toHom.map_adj (by decide))
    rw [h1] at h3
    exact absurd h3 (by decide)
  · have hq : ((c 0, c 3), ⟨(c 1, c 2), c.toHom.map_adj (by decide)⟩) ∈
        polarityWitnessFinset G :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.toHom.map_adj (by decide),
        c.injective.ne (by decide), c.toHom.map_adj (by decide), c.injective.ne (by decide)⟩
    have h3 := hedist _ hq
    have hle2 : G.edist (c 0) (c 3) ≤ 2 := by
      simpa using (Walk.cons (c.toHom.map_adj (by decide : (cycleGraph 5).Adj 0 4))
        (Walk.cons (c.toHom.map_adj (by decide : (cycleGraph 5).Adj 4 3)) Walk.nil)).edist_le
    rw [h3] at hle2
    exact absurd hle2 (by decide)
  · let q₁ : (V × V) × G.Dart := ((c 0, c 3), ⟨(c 1, c 2), c.toHom.map_adj (by decide)⟩)
    let q₂ : (V × V) × G.Dart := ((c 0, c 3), ⟨(c 5, c 4), c.toHom.map_adj (by decide)⟩)
    have hq₁ : q₁ ∈ polarityWitnessFinset G :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.toHom.map_adj (by decide),
        c.injective.ne (by decide), c.toHom.map_adj (by decide), c.injective.ne (by decide)⟩
    have hq₂ : q₂ ∈ polarityWitnessFinset G :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.toHom.map_adj (by decide),
        c.injective.ne (by decide), c.toHom.map_adj (by decide), c.injective.ne (by decide)⟩
    have heq := hinj hq₁ hq₂ rfl
    have h15 : c 1 = c 5 := congrArg (fun q : (V × V) × G.Dart ↦ q.2.fst) heq
    exact c.injective.ne (by decide : (1 : Fin 6) ≠ 5) h15

/-- Equality characterization for `SimpleGraph.wienerPolarityIndex_le_reducedSecondZagrebIndex`:
$W_P(G) = RM_2(G)$ if and only if $(7 : \mathbb{N}_\infty) \le \mathrm{egirth}(G)$. -/
theorem wienerPolarityIndex_eq_reducedSecondZagrebIndex_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.wienerPolarityIndex : ℝ) = G.reducedSecondZagrebIndex ↔ (7 : ℕ∞) ≤ G.egirth := by
  classical
  let S₃ := Finset.univ.filter (fun p : V × V ↦ 3 ≠ 0 ∧ G.edist p.1 p.2 = ((3 : ℕ) : ℕ∞))
  let Q := polarityWitnessFinset G
  have hsub_set : S₃ ⊆ Q.image Prod.fst := edist_three_subset_image_polarityWitness G
  have hle₁ : #S₃ ≤ #(Q.image Prod.fst) := Finset.card_le_card hsub_set
  have hle₂ : #(Q.image Prod.fst) ≤ #Q := Finset.card_image_le
  have hbridge : ((G.wienerPolarityIndex : ℝ) = G.reducedSecondZagrebIndex) ↔ #S₃ = #Q := by
    have hQ := card_polarityWitnessFinset_eq G
    have hS : 2 * G.wienerPolarityIndex = #S₃ := by
      rw [wienerPolarityIndex_def, G.two_mul_distPairCount_eq_card_filter 3]
    constructor
    · intro hreal
      have hcast : (#S₃ : ℝ) = (#Q : ℝ) := by
        have hS' : (#S₃ : ℝ) = 2 * (G.wienerPolarityIndex : ℝ) := by exact_mod_cast hS.symm
        linarith
      exact_mod_cast hcast
    · intro hnat
      have hcast : (#S₃ : ℝ) = (#Q : ℝ) := by exact_mod_cast hnat
      have hS' : (#S₃ : ℝ) = 2 * (G.wienerPolarityIndex : ℝ) := by exact_mod_cast hS.symm
      linarith
  rw [hbridge]
  constructor
  · intro heq
    have heq₁ : #S₃ = #(Q.image Prod.fst) := by omega
    have heq₂ : #(Q.image Prod.fst) = #Q := by omega
    have himg_eq : S₃ = Q.image Prod.fst := Finset.eq_of_subset_of_card_le hsub_set heq₁.ge
    have hedist : ∀ q ∈ Q, G.edist q.1.1 q.1.2 = 3 := by
      intro q hq
      have hmem : q.1 ∈ S₃ := himg_eq ▸ Finset.mem_image_of_mem Prod.fst hq
      simpa using (Finset.mem_filter.mp hmem).2.2
    have hinj : Set.InjOn Prod.fst (Q : Set ((V × V) × G.Dart)) :=
      Finset.card_image_iff.mp heq₂
    exact seven_le_egirth_of_polarity_conditions hedist hinj
  · intro hg
    have himg_sub : Q.image Prod.fst ⊆ S₃ := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by decide, edist_eq_three_of_mem_polarityWitness hg hq⟩
    have heq₁ : #S₃ = #(Q.image Prod.fst) := by
      rw [Finset.Subset.antisymm hsub_set himg_sub]
    have heq₂ : #(Q.image Prod.fst) = #Q :=
      Finset.card_image_iff.mpr (injOn_fst_polarityWitness hg)
    omega

/-- **Liu–Liu Theorem** (2011): in any finite simple graph `G`,
$W_P(G) = M_2(G) - M_1(G) + |E(G)|$ if and only if `G` has extended girth at least `7` (i.e., `G`
contains no cycle of length `3`, `4`, `5`, or `6`). -/
theorem wienerPolarityIndex_eq_iff_seven_le_egirth {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.wienerPolarityIndex : ℝ) =
      G.secondZagrebIndex - G.firstZagrebIndex + (#G.edgeFinset : ℝ) ↔
      (7 : ℕ∞) ≤ G.egirth := by
  rw [← G.reducedSecondZagrebIndex_eq, G.wienerPolarityIndex_eq_reducedSecondZagrebIndex_iff]

/-- Connected specialization of `SimpleGraph.wienerPolarityIndex_eq_iff_seven_le_egirth`: a
connected finite simple graph satisfies $W_P(G) = M_2(G) - M_1(G) + |E(G)|$ if and only if `G` is
a tree or `7 ≤ G.girth`. -/
theorem Connected.wienerPolarityIndex_eq_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (G.wienerPolarityIndex : ℝ) =
      G.secondZagrebIndex - G.firstZagrebIndex + (#G.edgeFinset : ℝ) ↔
      G.IsTree ∨ 7 ≤ G.girth := by
  rw [G.wienerPolarityIndex_eq_iff_seven_le_egirth]
  by_cases hacyc : G.IsAcyclic
  · have htree : G.IsTree := ⟨hG, hacyc⟩
    simp [hacyc.egirth_eq_top, htree]
  · have hnot_tree : ¬ G.IsTree := fun ht ↦ hacyc ht.isAcyclic
    rw [egirth_eq_coe_girth_of_not_isAcyclic hacyc]
    have hcast : ((7 : ℕ∞) ≤ (G.girth : ℕ∞)) ↔ 7 ≤ G.girth :=
      Nat.cast_le (α := ℕ∞) (m := 7) (n := G.girth)
    rw [hcast]
    simp [hnot_tree]

end LiuLiu

/-! ### 4. Path, Cycle, and Sharpness Benchmarks -/

section Benchmarks

/-- For every `l : ℕ`, the Wiener polarity index of `pathGraph l` equals `l - 3`. -/
@[simp, grind =]
theorem wienerPolarityIndex_pathGraph (l : ℕ) : (pathGraph l).wienerPolarityIndex = l - 3 := by
  have heg : (7 : ℕ∞) ≤ (pathGraph l).egirth := by
    rw [(isAcyclic_pathGraph l).egirth_eq_top]
    exact le_top
  have heq := (wienerPolarityIndex_eq_reducedSecondZagrebIndex_iff (pathGraph l)).mpr heg
  rcases lt_or_ge l 3 with hl3 | hl3
  · have hcases : l ≤ 1 ∨ l = 2 := by omega
    rcases hcases with hl1 | rfl
    · rw [reducedSecondZagrebIndex_pathGraph_of_le_one hl1] at heq
      have h0 : (pathGraph l).wienerPolarityIndex = 0 := by exact_mod_cast heq
      omega
    · rw [reducedSecondZagrebIndex_pathGraph_two] at heq
      exact_mod_cast heq
  · rw [reducedSecondZagrebIndex_pathGraph hl3] at heq
    have hsub : ((l - 3 : ℕ) : ℝ) = (l : ℝ) - 3 := by
      rw [Nat.cast_sub hl3]
      norm_num
    rw [← hsub] at heq
    exact_mod_cast heq

/-- For every `m ≥ 7`, the Wiener polarity index of `cycleGraph m` equals `m`. -/
theorem wienerPolarityIndex_cycleGraph_of_seven_le {m : ℕ} (hm : 7 ≤ m) :
    (cycleGraph m).wienerPolarityIndex = m := by
  have heg : (7 : ℕ∞) ≤ (cycleGraph m).egirth := by
    rw [egirth_cycleGraph_of_three_le (by omega)]
    exact_mod_cast hm
  have heq := (wienerPolarityIndex_eq_reducedSecondZagrebIndex_iff (cycleGraph m)).mpr heg
  rw [reducedSecondZagrebIndex_cycleGraph (by omega)] at heq
  exact_mod_cast heq

/-- Concrete benchmark: $W_P(P_4) = 1$. -/
theorem wienerPolarityIndex_pathGraph_four : (pathGraph 4).wienerPolarityIndex = 1 := by
  simp

/-- Concrete benchmark: $RM_2(P_4) = 1$. -/
theorem reducedSecondZagrebIndex_pathGraph_four :
    (pathGraph 4).reducedSecondZagrebIndex = 1 := by
  rw [reducedSecondZagrebIndex_pathGraph (by decide)]
  norm_num

/-- Equality witness on $P_4$: $W_P(P_4) = RM_2(P_4) = 1$. -/
theorem wienerPolarityIndex_eq_reducedSecondZagrebIndex_pathGraph_four :
    ((pathGraph 4).wienerPolarityIndex : ℝ) = (pathGraph 4).reducedSecondZagrebIndex := by
  rw [wienerPolarityIndex_pathGraph_four, reducedSecondZagrebIndex_pathGraph_four]
  norm_num

private lemma edist_cycleGraph_six_eq_three_iff (i j : Fin 6) :
    (cycleGraph 6).edist i j = 3 ↔ j = i + 3 := by
  constructor
  · intro h
    by_contra hij
    have hcases : j = i ∨ (cycleGraph 6).Adj i j ∨ j = i + 2 ∨ j = i + 4 := by
      fin_cases i <;> fin_cases j <;>
        first | exact False.elim (hij rfl) | decide
    rcases hcases with rfl | hadj | rfl | rfl
    · simp at h
    · rw [edist_eq_one_iff_adj.mpr hadj] at h
      exact absurd h (by decide)
    · have hle : (cycleGraph 6).edist i (i + 2) ≤ 2 := by
        have h1 : (cycleGraph 6).Adj i (i + 1) := by fin_cases i <;> decide
        have h2 : (cycleGraph 6).Adj (i + 1) (i + 2) := by fin_cases i <;> decide
        simpa using (Walk.cons h1 (Walk.cons h2 Walk.nil)).edist_le
      rw [h] at hle
      exact absurd hle (by decide)
    · have hle : (cycleGraph 6).edist i (i + 4) ≤ 2 := by
        have h1 : (cycleGraph 6).Adj i (i + 5) := by fin_cases i <;> decide
        have h2 : (cycleGraph 6).Adj (i + 5) (i + 4) := by fin_cases i <;> decide
        simpa using (Walk.cons h1 (Walk.cons h2 Walk.nil)).edist_le
      rw [h] at hle
      exact absurd hle (by decide)
  · rintro rfl
    have hle : (cycleGraph 6).edist i (i + 3) ≤ 3 := by
      have h1 : (cycleGraph 6).Adj i (i + 1) := by fin_cases i <;> decide
      have h2 : (cycleGraph 6).Adj (i + 1) (i + 2) := by fin_cases i <;> decide
      have h3 : (cycleGraph 6).Adj (i + 2) (i + 3) := by fin_cases i <;> decide
      simpa using (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))).edist_le
    have hgt : 2 < (cycleGraph 6).edist i (i + 3) := by
      rw [two_lt_edist_iff]
      refine ⟨by fin_cases i <;> decide, by fin_cases i <;> decide, ?_⟩
      ext k
      simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and]
      fin_cases i <;> fin_cases k <;> decide
    exact enat_eq_three_of_le_three hle (fun h ↦ by rw [h] at hgt; exact absurd hgt (by decide))
      (fun h ↦ by rw [h] at hgt; exact absurd hgt (by decide))
      (fun h ↦ by rw [h] at hgt; exact absurd hgt (by decide))

/-- Concrete benchmark on `cycleGraph 6`: $W_P(C_6) = 3$. -/
theorem wienerPolarityIndex_cycleGraph_six : (cycleGraph 6).wienerPolarityIndex = 3 := by
  rw [wienerPolarityIndex_def, distPairCount_def]
  have hfilt : Finset.univ.filter
      (fun p : Fin 6 × Fin 6 ↦ 3 ≠ 0 ∧ (cycleGraph 6).edist p.1 p.2 = ((3 : ℕ) : ℕ∞)) =
      Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦ p.2 = p.1 + 3) := by
    ext ⟨i, j⟩
    simp [edist_cycleGraph_six_eq_three_iff]
  rw [hfilt]
  decide

/-- Concrete benchmark on `cycleGraph 6`: $RM_2(C_6) = 6$. -/
theorem reducedSecondZagrebIndex_cycleGraph_six :
    (cycleGraph 6).reducedSecondZagrebIndex = 6 := by
  simpa using reducedSecondZagrebIndex_cycleGraph (m := 6) (by decide)

/-- Strict inequality witness on `cycleGraph 6` (girth `6 < 7`):
$W_P(C_6) = 3 < 6 = RM_2(C_6)$. -/
theorem wienerPolarityIndex_lt_reducedSecondZagrebIndex_cycleGraph_six :
    ((cycleGraph 6).wienerPolarityIndex : ℝ) < (cycleGraph 6).reducedSecondZagrebIndex := by
  rw [wienerPolarityIndex_cycleGraph_six, reducedSecondZagrebIndex_cycleGraph_six]
  norm_num

/-- Concrete benchmark on `cycleGraph 7`: $W_P(C_7) = 7$. -/
theorem wienerPolarityIndex_cycleGraph_seven : (cycleGraph 7).wienerPolarityIndex = 7 :=
  wienerPolarityIndex_cycleGraph_of_seven_le (by decide)

/-- Concrete benchmark on `cycleGraph 7`: $RM_2(C_7) = 7$. -/
theorem reducedSecondZagrebIndex_cycleGraph_seven :
    (cycleGraph 7).reducedSecondZagrebIndex = 7 := by
  simpa using reducedSecondZagrebIndex_cycleGraph (m := 7) (by decide)

/-- Sharpness equality witness on `cycleGraph 7` (girth `7`):
$W_P(C_7) = RM_2(C_7) = 7$. -/
theorem wienerPolarityIndex_eq_reducedSecondZagrebIndex_cycleGraph_seven :
    ((cycleGraph 7).wienerPolarityIndex : ℝ) = (cycleGraph 7).reducedSecondZagrebIndex := by
  rw [wienerPolarityIndex_cycleGraph_seven, reducedSecondZagrebIndex_cycleGraph_seven]
  norm_num

end Benchmarks

end SimpleGraph
