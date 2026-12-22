module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph
public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeCriticalStability
public import PaperLib.Combinatorics.MinDegreeThreshold.Removal

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStone

/-!
# Color-Critical Graphs and General Erdős–Simonovits Stability

This module develops Simonovits's theory of color-critical graphs (graphs possessing a critical edge
whose deletion strictly reduces the chromatic number) and proves the general Erdős–Simonovits
stability theorem for `H`-free graphs when `χ(H) = r + 1 ≥ 2`.

## Main declarations

- `SimpleGraph.IsColorCritical`, `SimpleGraph.isColorCritical_def`,
  `SimpleGraph.isColorCritical_iff`, `SimpleGraph.Iso.isCriticalEdge_iff`,
  `SimpleGraph.Iso.isColorCritical_iff`, `SimpleGraph.IsColorCritical.chromaticNumber_pos`,
  `SimpleGraph.coloring_eq_of_deleteEdges_singleton`,
  `SimpleGraph.IsColorCritical.exists_adj_deleteEdges_colorable`,
  `SimpleGraph.IsColorCritical.isContained_of_completeMultipartite_add_edge`.
- `SimpleGraph.isColorCritical_top_fin`, `SimpleGraph.isColorCritical_genBookGraph`,
  `SimpleGraph.isColorCritical_cycleGraph_odd`, `SimpleGraph.not_isColorCritical_bot`,
  `SimpleGraph.not_isColorCritical_cycleGraph_four`,
  `SimpleGraph.not_isColorCritical_top_sum_top`.
- `SimpleGraph.erdos_simonovits_stability_of_chromaticNumber`,
  `SimpleGraph.exists_deleteEdges_colorable_of_free_turanNumber`,
  `SimpleGraph.exists_partition_internal_edges_le_of_free`,
  `SimpleGraph.exists_partition_internal_edges_le_of_free_turanNumber`,
  `SimpleGraph.turanGraph_satisfies_erdos_simonovits_stability`.

## References

* Noga Alon, Peter Frankl, *Tur\'an graphs with bounded matching number*, arXiv:2210.15076
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Color-Critical Graphs and Complete-Multipartite Plus One Edge Embedding -/

section ColorCritical

variable {V W W' : Type*}

/-- Following Simonovits (1968), a simple graph `H` is **color-critical** if it possesses at least
one critical edge (`SimpleGraph.IsCriticalEdge`), i.e., an edge `e ∈ H.edgeSet` whose deletion
strictly decreases `H.chromaticNumber`. -/
@[expose] def IsColorCritical (H : SimpleGraph W) : Prop :=
  H.IsEdgeCritical

/-- Definitional unfolding of `SimpleGraph.IsColorCritical`. -/
theorem isColorCritical_def (H : SimpleGraph W) :
    H.IsColorCritical = ∃ e : Sym2 W, H.IsCriticalEdge e := rfl

/-- Logical characterization of `SimpleGraph.IsColorCritical`. -/
@[simp, grind =]
theorem isColorCritical_iff {H : SimpleGraph W} :
    H.IsColorCritical ↔ ∃ e : Sym2 W, H.IsCriticalEdge e := Iff.rfl

private def deleteEdgesSingletonIso {H : SimpleGraph W} {H' : SimpleGraph W'}
    (φ : H ≃g H') (e : Sym2 W) :
    H.deleteEdges {e} ≃g H'.deleteEdges {Sym2.map φ e} where
  toFun := φ
  invFun := φ.symm
  left_inv := φ.left_inv
  right_inv := φ.right_inv
  map_rel_iff' := by
    intro a b
    have hmap : s(φ a, φ b) = Sym2.map φ s(a, b) := rfl
    rw [deleteEdges_adj, deleteEdges_adj, Set.mem_singleton_iff, Set.mem_singleton_iff]
    change H'.Adj (φ a) (φ b) ∧ ¬s(φ a, φ b) = Sym2.map φ e ↔ H.Adj a b ∧ ¬s(a, b) = e
    rw [hmap, (Sym2.map.injective φ.injective).eq_iff, φ.map_rel_iff]

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsCriticalEdge`. -/
theorem Iso.isCriticalEdge_iff {H : SimpleGraph W} {H' : SimpleGraph W'}
    (φ : H ≃g H') {e : Sym2 W} :
    H.IsCriticalEdge e ↔ H'.IsCriticalEdge (Sym2.map φ e) := by
  induction e using Sym2.ind with | _ u v =>
  have hiso := deleteEdgesSingletonIso φ s(u, v)
  rw [H.isCriticalEdge_def, H'.isCriticalEdge_def]
  change H.Adj u v ∧ (H.deleteEdges {s(u, v)}).chromaticNumber < H.chromaticNumber ↔
    H'.Adj (φ u) (φ v) ∧
      (H'.deleteEdges {Sym2.map φ s(u, v)}).chromaticNumber < H'.chromaticNumber
  rw [φ.map_rel_iff, chromaticNumber_congr hiso, chromaticNumber_congr φ]

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsColorCritical`. -/
theorem Iso.isColorCritical_iff {H : SimpleGraph W} {H' : SimpleGraph W'} (φ : H ≃g H') :
    H.IsColorCritical ↔ H'.IsColorCritical :=
  isEdgeCritical_congr φ

/-- Every color-critical graph has strictly positive chromatic number (`0 < χ(H)`). -/
theorem IsColorCritical.chromaticNumber_pos {H : SimpleGraph W} (hH : H.IsColorCritical) :
    0 < H.chromaticNumber := by
  obtain ⟨e, _, hlt⟩ := hH
  exact lt_of_le_of_lt (by positivity) hlt

/-- If `H` is not `r`-colorable, then any proper `r`-coloring `C` of `H.deleteEdges {s(u, v)}`
assigns the same color to `u` and `v`. -/
theorem coloring_eq_of_deleteEdges_singleton {H : SimpleGraph W} {r : ℕ}
    (hnot : ¬ H.Colorable r) {u v : W}
    (C : (H.deleteEdges ({s(u, v)} : Set (Sym2 W))).Coloring (Fin r)) :
    C u = C v := by
  by_contra hne
  apply hnot
  refine ⟨Coloring.mk C fun {a b} hab ↦ ?_⟩
  by_cases he : s(a, b) = s(u, v)
  · rw [Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact Ne.symm hne
  · exact C.valid (deleteEdges_adj.mpr ⟨hab, Set.mem_singleton_iff.not.mpr he⟩)

/-- If `H` is color-critical with `χ(H) = r + 1`, then there exists an edge `u ~ v` in `H` such that
`H.deleteEdges {s(u, v)}` admits a proper `r`-coloring, and every proper `r`-coloring of
`H.deleteEdges {s(u, v)}` identifies `u` and `v`. -/
theorem IsColorCritical.exists_adj_deleteEdges_colorable {H : SimpleGraph W} {r : ℕ}
    (hH : H.IsColorCritical) (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) :
    ∃ u v : W, H.Adj u v ∧
      Nonempty ((H.deleteEdges ({s(u, v)} : Set (Sym2 W))).Coloring (Fin r)) ∧
      ∀ C : (H.deleteEdges ({s(u, v)} : Set (Sym2 W))).Coloring (Fin r), C u = C v := by
  obtain ⟨u, v, huv, hcol⟩ := (isEdgeCritical_iff_exists_adj_colorable hχ).mp hH
  have hnot : ¬ H.Colorable r := fun hc ↦ by
    have hle : H.chromaticNumber ≤ (r : ℕ∞) := hc.chromaticNumber_le
    rw [hχ] at hle
    norm_cast at hle
    omega
  exact ⟨u, v, huv, hcol, fun C ↦ coloring_eq_of_deleteEdges_singleton hnot C⟩

/-- **Blowup plus single-edge embedding for color-critical graphs.** Let `H` be a finite
color-critical graph with `χ(H) = r + 1`. If a host graph `G` contains `r` pairwise
disjoint vertex classes `A 0, …, A (r - 1)` each of size at least `|W|` that are completely joined
between distinct classes, and at least one class `A i₀` contains an internal edge of `G`, then `G`
contains a copy of `H` (`H ⊑ G`). -/
theorem IsColorCritical.isContained_of_completeMultipartite_add_edge [Fintype W]
    {H : SimpleGraph W} {r : ℕ} (hH : H.IsColorCritical)
    (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞))
    {G : SimpleGraph V} {A : Fin r → Finset V}
    (hdisj : Pairwise (Disjoint on A))
    (hcard : ∀ i : Fin r, Fintype.card W ≤ #(A i))
    (hcomp : ∀ ⦃i j : Fin r⦄, i ≠ j → ∀ ⦃x : V⦄, x ∈ A i → ∀ ⦃y : V⦄, y ∈ A j → G.Adj x y)
    (hedge : ∃ i₀ : Fin r, ∃ x ∈ A i₀, ∃ y ∈ A i₀, G.Adj x y) :
    H ⊑ G := by
  obtain ⟨u, v, huv, hcol⟩ := (isEdgeCritical_iff_exists_adj_colorable hχ).mp hH
  obtain ⟨i₀, x, hx, y, hy, hxy⟩ := hedge
  exact isContained_of_colorable_deleteEdges huv hcol A hdisj hcard
    (fun _ _ hij _ hx' _ hy' ↦ hcomp hij hx' hy') hx hy hxy

end ColorCritical

/-! ### 2. Concrete Color-Critical and Non-Color-Critical Witnesses -/

section Witnesses

/-- Every complete graph `K_{r + 2}` (`⊤ : SimpleGraph (Fin (r + 2))`) is color-critical. -/
theorem isColorCritical_top_fin (r : ℕ) : (⊤ : SimpleGraph (Fin (r + 2))).IsColorCritical := by
  let G : SimpleGraph (Fin (r + 2)) := ⊤
  let e : Sym2 (Fin (r + 2)) := s(⟨0, by omega⟩, ⟨1, by omega⟩)
  refine ⟨e, ?_, ?_⟩
  · simp [e]
  · rw [chromaticNumber_top, Fintype.card_fin]
    let f : Fin (r + 2) → Fin (r + 1) := fun i ↦ if i.val = 0 then 0 else ⟨i.val - 1, by omega⟩
    have hcol : (G.deleteEdges {e}).Colorable (r + 1) := by
      refine ⟨Coloring.mk f ?_⟩
      intro u v huv
      obtain ⟨hne, hne_e⟩ := deleteEdges_adj.mp huv
      have huv_ne : u ≠ v := by simpa [G] using hne
      intro hfeq
      dsimp only [f] at hfeq
      split_ifs at hfeq with hu hv hv
      · exact huv_ne (Fin.ext (by omega))
      · have hv1 : v.val = 1 := by
          have := congrArg Fin.val hfeq
          dsimp at this
          omega
        exact hne_e (Set.mem_singleton_iff.mpr (by
          have hu' : u = ⟨0, by omega⟩ := Fin.ext hu
          have hv' : v = ⟨1, by omega⟩ := Fin.ext hv1
          rw [hu', hv']))
      · have hu1 : u.val = 1 := by
          have := congrArg Fin.val hfeq
          dsimp at this
          omega
        exact hne_e (Set.mem_singleton_iff.mpr (by
          have hu' : u = ⟨1, by omega⟩ := Fin.ext hu1
          have hv' : v = ⟨0, by omega⟩ := Fin.ext hv
          rw [hu', hv', Sym2.eq_swap]))
      · have := congrArg Fin.val hfeq
        dsimp at this
        exact huv_ne (Fin.ext (by omega))
    exact lt_of_le_of_lt hcol.chromaticNumber_le (by norm_cast; omega)

/-- Every generalized book graph `B_{r, k}` (`2 ≤ r`, `1 ≤ k`) is color-critical. -/
theorem isColorCritical_genBookGraph {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    (genBookGraph r k).IsColorCritical := by
  let e₀ : Sym2 (Fin r ⊕ Fin k) := s(Sum.inl ⟨0, by omega⟩, Sum.inl ⟨1, by omega⟩)
  refine ⟨e₀, ?_, ?_⟩
  · simp [e₀]
  · rw [chromaticNumber_genBookGraph (r := r) (k := k) hk,
      chromaticNumber_genBookGraph_deleteSpineEdge hr hk]
    exact_mod_cast Nat.lt_succ_self r

/-- Every odd cycle `C_{2k + 3}` is color-critical. -/
theorem isColorCritical_cycleGraph_odd (k : ℕ) :
    (cycleGraph (2 * k + 3)).IsColorCritical := by
  let m : ℕ := 2 * k + 3
  have hm3 : 3 ≤ m := by omega
  let e : Sym2 (Fin m) := s(⟨0, by omega⟩, ⟨m - 1, by omega⟩)
  refine ⟨e, ?_, ?_⟩
  · simp only [mem_edgeSet, e, cycleGraph_adj]
    left
    apply sub_eq_of_eq_add'
    apply Fin.ext
    change (0 : ℕ) = ((m - 1) + 1) % m
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  · have hχ : (cycleGraph m).chromaticNumber = 3 :=
      chromaticNumber_cycleGraph_of_odd m (by omega) ⟨k + 1, by omega⟩
    change ((cycleGraph m).deleteEdges {e}).chromaticNumber < (cycleGraph m).chromaticNumber
    rw [hχ]
    let f : Fin m → Fin 2 := fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩
    have hcol : ((cycleGraph m).deleteEdges {e}).Colorable 2 := by
      refine ⟨Coloring.mk f ?_⟩
      intro u v huv
      obtain ⟨huv_adj, hne_e⟩ := deleteEdges_adj.mp huv
      rw [cycleGraph_adj] at huv_adj
      intro hfeq
      have hmod : u.val % 2 = v.val % 2 := congrArg Fin.val hfeq
      have hdiff : ¬ (u.val + 1 = v.val ∨ v.val + 1 = u.val) := by
        rintro (h | h) <;> omega
      rcases huv_adj with huv1 | huv1
      · have h_add : v + 1 = u := add_eq_of_eq_sub' huv1.symm
        have hval := congrArg Fin.val h_add
        change (v.val + 1) % m = u.val at hval
        by_cases hu0 : u.val = 0
        · have hv_eq : v.val = m - 1 := by
            have hvlt : v.val < m := v.isLt
            by_contra hv_ne
            rw [Nat.mod_eq_of_lt (by omega)] at hval
            omega
          apply hne_e
          rw [Set.mem_singleton_iff, Sym2.eq_iff]
          exact Or.inl ⟨Fin.ext hu0, Fin.ext hv_eq⟩
        · have hsub1 : v.val + 1 = u.val := by
            have hvlt : v.val < m := v.isLt
            have hne_m : v.val + 1 ≠ m := fun h ↦ by
              rw [h, Nat.mod_self] at hval
              exact hu0 hval.symm
            rw [Nat.mod_eq_of_lt (by omega)] at hval
            exact hval
          exact hdiff (Or.inr hsub1)
      · have h_add : u + 1 = v := add_eq_of_eq_sub' huv1.symm
        have hval := congrArg Fin.val h_add
        change (u.val + 1) % m = v.val at hval
        by_cases hv0 : v.val = 0
        · have hu_eq : u.val = m - 1 := by
            have hult : u.val < m := u.isLt
            by_contra hu_ne
            rw [Nat.mod_eq_of_lt (by omega)] at hval
            omega
          apply hne_e
          rw [Set.mem_singleton_iff, Sym2.eq_iff]
          exact Or.inr ⟨Fin.ext hu_eq, Fin.ext hv0⟩
        · have hsub1 : u.val + 1 = v.val := by
            have hult : u.val < m := u.isLt
            have hne_m : u.val + 1 ≠ m := fun h ↦ by
              rw [h, Nat.mod_self] at hval
              exact hv0 hval.symm
            rw [Nat.mod_eq_of_lt (by omega)] at hval
            exact hval
          exact hdiff (Or.inl hsub1)
    have h2lt3 : (2 : ℕ∞) < 3 := by decide
    exact lt_of_le_of_lt hcol.chromaticNumber_le h2lt3

/-- The edgeless graph `⊥` on any vertex type is not color-critical. -/
theorem not_isColorCritical_bot (V : Type*) : ¬ (⊥ : SimpleGraph V).IsColorCritical := by
  rintro ⟨e, he, _⟩
  simp at he

/-- The `4`-cycle `C₄` is not color-critical (deleting any edge leaves `P₄`, still
`2`-chromatic). -/
theorem not_isColorCritical_cycleGraph_four : ¬ (cycleGraph 4).IsColorCritical :=
  not_isEdgeCritical_cycleGraph_four

/-- The disjoint union `K₃ ⊕g K₃` is not color-critical (it has chromatic number `3` and two
disjoint triangles, so deleting any single edge leaves a triangle). -/
theorem not_isColorCritical_top_sum_top :
    ¬ ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))).IsColorCritical :=
  not_isEdgeCritical_sum_top_fin_three

end Witnesses

/-! ### 3. General Erdős–Simonovits Stability Theorem -/

section ErdosSimonovitsStability

/-- **General Erdős–Simonovits stability theorem (edge-deletion form).** Let `H` be a finite
graph with `χ(H) = r + 1` (`1 ≤ r`). For every `ε > 0`, there exist `δ > 0` and `N : ℕ` such that
every `H`-free finite simple graph `G` on `n ≥ N` vertices with at least
`(1 - 1 / r - δ) * (n² / 2)` edges can be made `r`-colorable by deleting at most `ε * n²` edges. -/
theorem erdos_simonovits_stability_of_chromaticNumber.{u, v}
    {W : Type u} [Finite W] {H : SimpleGraph W} {r : ℕ} (hr : 1 ≤ r)
    (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {V : Type v} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → H.Free G →
      (1 - 1 / (r : ℝ) - δ) * ((Fintype.card V : ℝ) ^ 2 / 2) ≤ (G.edgeFinset.card : ℝ) →
      ∃ E : Finset (Sym2 V), (E : Set (Sym2 V)) ⊆ G.edgeSet ∧
        (E.card : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 ∧
        (G.deleteEdges (E : Set (Sym2 V))).Colorable r := by
  classical
  obtain ⟨δ₀, hδ₀, N₀, hstab⟩ :=
    exists_colorable_sub_of_free_card_edgeFinset_ge.{v, u} H hr hχ hε
  let δ : ℝ := if r = 1 then δ₀ else min δ₀ (1 / 2 : ℝ)
  have hδ_pos : 0 < δ := by dsimp only [δ]; split_ifs <;> positivity
  refine ⟨δ, hδ_pos, N₀, fun {V} _ G _ hn hfree hedges ↦ ?_⟩
  have hstab_edges :
      (1 - 1 / (r : ℝ) - δ₀) * ((Fintype.card V).choose 2 : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
    rcases eq_or_lt_of_le hr with rfl | hr2
    · have hneg : 1 - 1 / ((1 : ℕ) : ℝ) - δ₀ ≤ 0 := by norm_num; linarith
      exact (mul_nonpos_of_nonpos_of_nonneg hneg (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
    · have hδ_le : δ ≤ δ₀ := by
        dsimp only [δ]; split_ifs <;> [omega; exact min_le_left _ _]
      have hδ_half : δ ≤ 1 / 2 := by
        dsimp only [δ]; split_ifs <;> [omega; exact min_le_right _ _]
      have hr2_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      have h1r_nonneg : 0 ≤ 1 - 1 / (r : ℝ) - δ := by
        have : 1 / (r : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr2_real
        linarith
      have hchoose_le : ((Fintype.card V).choose 2 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 2 := by
        have hnat : 2 * (Fintype.card V).choose 2 ≤ Fintype.card V ^ 2 := by
          rw [Nat.choose_two_right, mul_comm 2, sq]
          exact (Nat.div_mul_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        have hreal : (2 : ℝ) * ((Fintype.card V).choose 2 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
          exact_mod_cast hnat
        linarith
      calc (1 - 1 / (r : ℝ) - δ₀) * ((Fintype.card V).choose 2 : ℝ)
          ≤ (1 - 1 / (r : ℝ) - δ) * ((Fintype.card V).choose 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        _ ≤ (1 - 1 / (r : ℝ) - δ) * ((Fintype.card V : ℝ) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hchoose_le h1r_nonneg
        _ ≤ (G.edgeFinset.card : ℝ) := hedges
  obtain ⟨G', _, hG'_le, hG'_col, hG'_del⟩ := hstab G hn hfree hstab_edges
  refine ⟨G.edgeFinset \ G'.edgeFinset, ?_, hG'_del, hG'_col.of_hom ⟨id, fun {x y} hxy ↦ ?_⟩⟩
  · intro e he
    exact G.mem_edgeFinset.mp (mem_sdiff.mp (mem_coe.mp he)).1
  · rw [deleteEdges_adj, mem_coe, mem_sdiff] at hxy
    by_contra hnot
    exact hxy.2 ⟨G.mem_edgeFinset.mpr hxy.1, fun hmem ↦ hnot (G'.mem_edgeFinset.mp hmem)⟩

/-- **General Erdős–Simonovits stability theorem (Turán-number form).** Let `H` be a finite graph
with `χ(H) = r + 1` (`1 ≤ r`). For every `ε > 0`, there exist `δ > 0` and `N : ℕ` such that every
`H`-free finite simple graph `G` on `n ≥ N` vertices with at least `e(T(n, r)) - δ * n²` edges
can be made `r`-colorable by deleting at most `ε * n²` edges. -/
theorem exists_deleteEdges_colorable_of_free_turanNumber
    {W : Type*} [Finite W] {H : SimpleGraph W} {r : ℕ} (hr : 1 ≤ r)
    (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → H.Free G →
      ((turanGraph (Fintype.card V) r).edgeFinset.card : ℝ) -
          δ * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) →
      ∃ E : Finset (Sym2 V), (E : Set (Sym2 V)) ⊆ G.edgeSet ∧
        (E.card : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 ∧
        (G.deleteEdges (E : Set (Sym2 V))).Colorable r := by
  obtain ⟨δ₀, hδ₀_pos, N₀, hstab⟩ :=
    erdos_simonovits_stability_of_chromaticNumber hr hχ hε
  let δ : ℝ := δ₀ / 4
  let N : ℕ := max N₀ ⌈Real.sqrt ((r : ℝ) / (2 * δ₀))⌉₊
  refine ⟨δ, by positivity, N, fun {V} _ G _ hn hfree hedges ↦ ?_⟩
  have hn₀ : N₀ ≤ Fintype.card V := (le_max_left _ _).trans hn
  have hsqrt_le : Real.sqrt ((r : ℝ) / (2 * δ₀)) ≤ (Fintype.card V : ℝ) := by
    have h1 : Real.sqrt ((r : ℝ) / (2 * δ₀)) ≤
        (⌈Real.sqrt ((r : ℝ) / (2 * δ₀))⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.sqrt ((r : ℝ) / (2 * δ₀))⌉₊ : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (le_max_right N₀ _).trans hn
    exact h1.trans h2
  have hr_surplus : (r : ℝ) / 8 ≤ (δ₀ / 4) * (Fintype.card V : ℝ) ^ 2 := by
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ (r : ℝ) / (2 * δ₀) by positivity)
    have hle_sq : (r : ℝ) / (2 * δ₀) ≤ (Fintype.card V : ℝ) ^ 2 := by
      calc (r : ℝ) / (2 * δ₀) = (Real.sqrt ((r : ℝ) / (2 * δ₀))) ^ 2 := hsq.symm
        _ ≤ (Fintype.card V : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    have hmul := mul_le_mul_of_nonneg_left hle_sq (show (0 : ℝ) ≤ δ₀ / 4 by positivity)
    have hcancel : (δ₀ / 4) * ((r : ℝ) / (2 * δ₀)) = (r : ℝ) / 8 := by
      field_simp [hδ₀_pos.ne']
      ring
    linarith
  have hturan := sub_le_card_edgeFinset_turanGraph_real (Fintype.card V) r hr
  have hdens :
      (1 - 1 / (r : ℝ) - δ₀) * ((Fintype.card V : ℝ) ^ 2 / 2) ≤ (G.edgeFinset.card : ℝ) := by
    have hn2_nn : 0 ≤ (Fintype.card V : ℝ) ^ 2 := sq_nonneg _
    dsimp [δ] at hedges
    linarith
  exact hstab G hn₀ hfree hdens

/-- **General Erdős–Simonovits stability theorem (vertex-partition form).** Let `H` be a finite
graph with `χ(H) = r + 1` (`1 ≤ r`). For every `ε > 0`, there exist `δ > 0` and `N : ℕ` such that
every `H`-free finite simple graph `G` on `n ≥ N` vertices with at least
`(1 - 1 / r - δ) * (n² / 2)` edges admits a vertex `r`-coloring `c : V → Fin r` with at most
`ε * n²` monochromatic edges (equivalently, internal edges inside color classes). -/
theorem exists_partition_internal_edges_le_of_free
    {W : Type*} [Finite W] {H : SimpleGraph W} {r : ℕ} (hr : 1 ≤ r)
    (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → H.Free G →
      (1 - 1 / (r : ℝ) - δ) * ((Fintype.card V : ℝ) ^ 2 / 2) ≤ (G.edgeFinset.card : ℝ) →
      ∃ c : V → Fin r,
        ((G.edgeFinset.filter (fun e ↦ Sym2.lift ⟨fun x y ↦ decide (c x = c y),
          fun _ _ ↦ by simp [eq_comm]⟩ e = true)).card : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  classical
  obtain ⟨δ, hδ_pos, N, hstab⟩ :=
    erdos_simonovits_stability_of_chromaticNumber hr hχ hε
  refine ⟨δ, hδ_pos, N, fun {V} _ G _ hn hfree hedges ↦ ?_⟩
  obtain ⟨E, _, hE_card, ⟨C⟩⟩ := hstab G hn hfree hedges
  refine ⟨C, ?_⟩
  have hsub : G.edgeFinset.filter (fun e ↦ Sym2.lift ⟨fun x y ↦ decide (C x = C y),
      fun _ _ ↦ by simp [eq_comm]⟩ e = true) ⊆ E := by
    intro e he
    rw [mem_filter] at he
    induction e using Sym2.ind with | _ x y =>
    simp only [Sym2.lift_mk, decide_eq_true_eq] at he
    by_contra hnot
    have hadj : (G.deleteEdges (E : Set (Sym2 V))).Adj x y :=
      deleteEdges_adj.mpr ⟨G.mem_edgeFinset.mp he.1, by simpa [mem_coe] using hnot⟩
    exact C.valid hadj he.2
  have hcard_le : (G.edgeFinset.filter (fun e ↦ Sym2.lift ⟨fun x y ↦ decide (C x = C y),
      fun _ _ ↦ by simp [eq_comm]⟩ e = true)).card ≤ E.card := card_le_card hsub
  exact (Nat.cast_le.mpr hcard_le).trans hE_card

/-- **General Erdős–Simonovits stability theorem (vertex-partition form, Turán-number threshold).**
Let `H` be a finite graph with `χ(H) = r + 1` (`1 ≤ r`). For every `ε > 0`, there exist `δ > 0`
and `N : ℕ` such that every `H`-free finite simple graph `G` on `n ≥ N` vertices with at least
`e(T(n, r)) - δ * n²` edges admits a vertex `r`-coloring `c : V → Fin r` with at most `ε * n²`
monochromatic edges. -/
theorem exists_partition_internal_edges_le_of_free_turanNumber
    {W : Type*} [Finite W] {H : SimpleGraph W} {r : ℕ} (hr : 1 ≤ r)
    (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → H.Free G →
      ((turanGraph (Fintype.card V) r).edgeFinset.card : ℝ) -
          δ * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) →
      ∃ c : V → Fin r,
        ((G.edgeFinset.filter (fun e ↦ Sym2.lift ⟨fun x y ↦ decide (c x = c y),
          fun _ _ ↦ by simp [eq_comm]⟩ e = true)).card : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  classical
  obtain ⟨δ, hδ_pos, N, hstab⟩ :=
    exists_deleteEdges_colorable_of_free_turanNumber hr hχ hε
  refine ⟨δ, hδ_pos, N, fun {V} _ G _ hn hfree hedges ↦ ?_⟩
  obtain ⟨E, _, hE_card, ⟨C⟩⟩ := hstab G hn hfree hedges
  refine ⟨C, ?_⟩
  have hsub : G.edgeFinset.filter (fun e ↦ Sym2.lift ⟨fun x y ↦ decide (C x = C y),
      fun _ _ ↦ by simp [eq_comm]⟩ e = true) ⊆ E := by
    intro e he
    rw [mem_filter] at he
    induction e using Sym2.ind with | _ x y =>
    simp only [Sym2.lift_mk, decide_eq_true_eq] at he
    by_contra hnot
    have hadj : (G.deleteEdges (E : Set (Sym2 V))).Adj x y :=
      deleteEdges_adj.mpr ⟨G.mem_edgeFinset.mp he.1, by simpa [mem_coe] using hnot⟩
    exact C.valid hadj he.2
  have hcard_le : (G.edgeFinset.filter (fun e ↦ Sym2.lift ⟨fun x y ↦ decide (C x = C y),
      fun _ _ ↦ by simp [eq_comm]⟩ e = true)).card ≤ E.card := card_le_card hsub
  exact (Nat.cast_le.mpr hcard_le).trans hE_card

/-- **Canonical Turán witness for Erdős–Simonovits stability.** For any graph `H` with
`χ(H) = r + 1` (`1 ≤ r`) and any `n : ℕ`, the Turán graph `turanGraph n r` is `H`-free and
already `r`-colorable (so `E = ∅` witnesses stability for every `0 ≤ ε`). -/
theorem turanGraph_satisfies_erdos_simonovits_stability
    {W : Type*} {H : SimpleGraph W} {r : ℕ} (hr : 1 ≤ r)
    (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    H.Free (turanGraph n r) ∧
      ∃ E : Finset (Sym2 (Fin n)), (E : Set (Sym2 (Fin n))) ⊆ (turanGraph n r).edgeSet ∧
        (E.card : ℝ) ≤ ε * (n : ℝ) ^ 2 ∧
        ((turanGraph n r).deleteEdges (E : Set (Sym2 (Fin n)))).Colorable r := by
  have : NeZero r := ⟨by omega⟩
  refine ⟨free_turanGraph_of_chromaticNumber_eq hr hχ n, ∅, by simp, ?_, ?_⟩
  · simpa using mul_nonneg hε (sq_nonneg (n : ℝ))
  · simpa using Colorable.turanGraph n r

end ErdosSimonovitsStability

end SimpleGraph
