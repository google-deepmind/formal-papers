module

public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Data.Finset.Sort

/-!
# Light Edges in Outerplanar and Non-Crossing Interval Graphs

Proves the existence of light edges in finite outerplanar simple graphs and non-crossing interval
graphs:
- In any non-crossing interval graph on `Fin m` ($m \ge 3$) with closing edge $0 \sim m - 1$,
  there exists an edge $xy$ avoiding vertex $0$ with $\deg(x) = 2$ and $\deg(y) \le 4$
  (`SimpleGraph.HasNoncrossingEdges.exists_lightEdge_avoiding`).
- In any finite connected outerplanar simple graph on at least $3$ vertices where every vertex
  other than a prescribed vertex $c$ has degree at least $2$, there exists an edge $xy$ avoiding
  $c$ with $\deg(x) = 2$ and $\deg(y) \le 4$
  (`SimpleGraph.IsOuterplanar.exists_lightEdge_avoiding`).
- Every finite nonempty outerplanar simple graph of minimum degree at least $2$ contains an edge
  with endpoints of degrees $2$ and at most $4$
  (`SimpleGraph.IsOuterplanar.exists_lightEdge_of_minDegree_ge_two`), and every finite outerplanar
  simple graph with at least one edge contains either a leaf edge ($\deg(x) = 1$) or an edge
  with $\deg(x) = 2$ and $\deg(y) \le 4$ (`SimpleGraph.IsOuterplanar.exists_lightEdge`).

## Main declarations

- **Non-crossing interval light-edge theorem**:
  `SimpleGraph.HasNoncrossingEdges.exists_lightEdge_avoiding`.
- **Outerplanar light-edge theorems**:
  `SimpleGraph.IsOuterplanar.exists_lightEdge_avoiding`,
  `SimpleGraph.IsOuterplanar.exists_lightEdge_of_minDegree_ge_two`,
  `SimpleGraph.IsOuterplanar.exists_lightEdge`.
- **Witnesses and sharpness**:
  `SimpleGraph.outerplanarSunSix`, `SimpleGraph.outerplanarSunSix_def`,
  `SimpleGraph.outerplanarSunSix_adj`, `SimpleGraph.instDecidableRelOuterplanarSunSixAdj`,
  `SimpleGraph.witness_lightEdge_cycleGraph_four`,
  `SimpleGraph.witness_lightEdge_pathGraph_four`,
  `SimpleGraph.witness_lightEdge_pathGraph_two`,
  `SimpleGraph.sharpness_lightEdge_not_isOuterplanar_completeGraph_four`,
  `SimpleGraph.sharpness_lightEdge_degree_four_tight`.

## References

* Daniel W. Cranston, Hudson LaFayette, *The $t$-Tone Chromatic Number of Classes of Sparse
  Graphs*, arXiv:2212.00610 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Light Edges Avoiding `0` in Non-Crossing Interval Graphs -/

section NoncrossingLightEdges

private lemma fin_sub_val_lt {m : ℕ} (a b : Fin m) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else m + a.val - b.val := by
  change (m - b.val + a.val) % m = _
  have ha := a.isLt
  have hb := b.isLt
  split_ifs with hba
  · have hge : m ≤ m - b.val + a.val := by omega
    rw [Nat.mod_eq_sub_mod hge, show m - b.val + a.val - m = a.val - b.val by omega,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

private lemma cycleGraph_le_of_isNoncrossingInterval_adj_last {m : ℕ} {H : SimpleGraph (Fin m)}
    (hm : 3 ≤ m) (hNI : H.IsNoncrossingInterval)
    (hclose : H.Adj ⟨0, by omega⟩ ⟨m - 1, by omega⟩) :
    cycleGraph m ≤ H := by
  have step : ∀ u v : Fin m, (v - u).val = 1 → H.Adj u v := by
    intro u v hvu
    rw [fin_sub_val_lt] at hvu
    have hu := u.isLt
    have hv := v.isLt
    split_ifs at hvu with huv
    · have hu1 : u.val + 1 < m := by omega
      have hv_eq : v = ⟨u.val + 1, hu1⟩ := Fin.ext (by dsimp; omega)
      rw [hv_eq]
      exact hNI.adj_succ u hu1
    · have hu_eq : u = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hv_eq : v = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hu_eq, hv_eq]
      exact hclose.symm
  intro u v huv
  rw [cycleGraph_adj'] at huv
  rcases huv with h1 | h1
  · exact (step v u h1).symm
  · exact step u v h1

private lemma neighborFinset_eq_cycleGraph_of_degree_eq_two {m : ℕ} {H : SimpleGraph (Fin m)}
    [DecidableRel H.Adj] (hm : 3 ≤ m) (hNI : H.IsNoncrossingInterval)
    (hclose : H.Adj ⟨0, by omega⟩ ⟨m - 1, by omega⟩) {z : Fin m} (hz : H.degree z = 2) :
    H.neighborFinset z = (cycleGraph m).neighborFinset z := by
  have hle : cycleGraph m ≤ H := cycleGraph_le_of_isNoncrossingInterval_adj_last hm hNI hclose
  have hsub : (cycleGraph m).neighborFinset z ⊆ H.neighborFinset z := by
    intro w hw
    rw [mem_neighborFinset] at hw ⊢
    exact hle hw
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have hcard : (H.neighborFinset z).card ≤ ((cycleGraph (k + 3)).neighborFinset z).card := by
    rw [card_neighborFinset_eq_degree, hz, card_neighborFinset_eq_degree,
      cycleGraph_degree_three_le]
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

private lemma mem_cycle_neighbors_of_adj_degree_two {m : ℕ} {H : SimpleGraph (Fin m)}
    [DecidableRel H.Adj] (hm : 3 ≤ m) (hNI : H.IsNoncrossingInterval)
    (hclose : H.Adj ⟨0, by omega⟩ ⟨m - 1, by omega⟩) {y z : Fin m}
    (hz : H.degree z = 2) (hyz : H.Adj y z) :
    z ∈ (cycleGraph m).neighborFinset y := by
  have hmem : y ∈ H.neighborFinset z := (H.mem_neighborFinset z y).mpr hyz.symm
  rw [neighborFinset_eq_cycleGraph_of_degree_eq_two hm hNI hclose hz, mem_neighborFinset] at hmem
  exact ((cycleGraph m).mem_neighborFinset y z).mpr hmem.symm

private lemma two_le_degree_of_isNoncrossingInterval_adj_last {m : ℕ} {H : SimpleGraph (Fin m)}
    [DecidableRel H.Adj] (hm : 3 ≤ m) (hNI : H.IsNoncrossingInterval)
    (hclose : H.Adj ⟨0, by omega⟩ ⟨m - 1, by omega⟩) (v : Fin m) :
    2 ≤ H.degree v := by
  have hle : cycleGraph m ≤ H := cycleGraph_le_of_isNoncrossingInterval_adj_last hm hNI hclose
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  calc 2 = (cycleGraph (k + 3)).degree v := (cycleGraph_degree_three_le).symm
    _ ≤ H.degree v := degree_le_of_le hle

private lemma exists_ne_zero_degree_eq_two_of_isNoncrossingInterval {m : ℕ}
    {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] (hm : 3 ≤ m)
    (hNI : H.IsNoncrossingInterval) :
    ∃ w : Fin m, w ≠ ⟨0, by omega⟩ ∧ H.degree w = 2 := by
  by_cases hch : H.IsChordlessInterval
  · refine ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
    have hset : H.neighborFinset ⟨1, by omega⟩ = {⟨0, by omega⟩, ⟨2, by omega⟩} := by
      ext z
      simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hadj
        have hz_lt := z.isLt
        by_cases hz0 : z.val = 0
        · exact Or.inl (Fin.ext hz0)
        · by_cases hz1 : z.val = 1
          · exact False.elim (hadj.ne (Fin.ext (by dsimp; omega)))
          · by_cases hz2 : z.val = 2
            · exact Or.inr (Fin.ext hz2)
            · exact False.elim (hch ⟨1, by omega⟩ z (by dsimp; omega) (by dsimp; omega) hadj)
      · rintro (rfl | rfl)
        · exact (hNI.adj_succ ⟨0, by omega⟩ (by dsimp; omega)).symm
        · exact hNI.adj_succ ⟨1, by omega⟩ (by dsimp; omega)
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_pair]
    intro h
    have := congrArg Fin.val h
    dsimp at this
    omega
  · let C : Finset (Fin m × Fin m) := Finset.univ.filter fun e ↦
      e.1.val + 2 ≤ e.2.val ∧ ¬ (e.1.val = 0 ∧ e.2.val + 1 = m) ∧ H.Adj e.1 e.2
    have hC_ne : C.Nonempty := by
      simp only [isChordlessInterval_iff, not_forall, not_not] at hch
      obtain ⟨p, q, hpq1, hpq2, hpq3⟩ := hch
      exact ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq1, hpq2, hpq3⟩⟩
    obtain ⟨e, heC, hmin⟩ := C.exists_min_image (fun e ↦ e.2.val - e.1.val) hC_ne
    rcases e with ⟨p, q⟩
    obtain ⟨_, hpq_span, hpq_not, hpq_adj⟩ := Finset.mem_filter.mp heC
    dsimp only at hpq_span hpq_not hpq_adj
    have hq_lt := q.isLt
    let w : Fin m := ⟨p.val + 1, by omega⟩
    let wPlus : Fin m := ⟨p.val + 2, by omega⟩
    refine ⟨w, fun h ↦ by have := congrArg Fin.val h; dsimp [w] at this; omega, ?_⟩
    have hset : H.neighborFinset w = {p, wPlus} := by
      ext z
      simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hadj
        have hz_lt := z.isLt
        have hpw : p < w := Fin.lt_def.mpr (by dsimp [w]; omega)
        have hwq : w < q := Fin.lt_def.mpr (by dsimp [w]; omega)
        by_cases hzp : z < p
        · exact False.elim (hNI.hasNoncrossingEdges.not_adj_of_chord hpq_adj
            (Or.inl hzp) ⟨hpw, hwq⟩ hadj.symm)
        · by_cases hzp_eq : z.val = p.val
          · exact Or.inl (Fin.ext hzp_eq)
          · by_cases hzw : z.val = p.val + 1
            · exact False.elim (hadj.ne (Fin.ext (by dsimp [w]; omega)))
            · by_cases hzw2 : z.val = p.val + 2
              · exact Or.inr (Fin.ext (by dsimp [wPlus]; omega))
              · by_cases hzq : z ≤ q
                · have hmem : (w, z) ∈ C := Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, by dsimp [w]; omega, by dsimp [w]; omega, hadj⟩
                  have hle := hmin (w, z) hmem
                  dsimp [w] at hle
                  have hzq_val : z.val ≤ q.val := hzq
                  omega
                · have hqz : q < z := not_le.mp hzq
                  exact False.elim (hNI.hasNoncrossingEdges.not_adj_of_chord hpq_adj
                    (Or.inr hqz) ⟨hpw, hwq⟩ hadj.symm)
      · rintro (hz | hz)
        · rw [hz]; exact (hNI.adj_succ p (by omega)).symm
        · rw [hz]; exact hNI.adj_succ w (by dsimp [w]; omega)
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_pair]
    intro h
    have := congrArg Fin.val h
    dsimp [wPlus] at this
    omega

/-- In any non-crossing interval graph $H$ on `Fin m` ($m \ge 3$) containing the closing edge
$0 \sim_H m - 1$, there exists an edge $xy$ avoiding $0$ with $\deg_H(x) = 2$ and
$\deg_H(y) \le 4$. -/
theorem HasNoncrossingEdges.exists_lightEdge_avoiding {m : ℕ} {H : SimpleGraph (Fin m)}
    [DecidableRel H.Adj] (hm : 3 ≤ m) (hNI : H.IsNoncrossingInterval)
    (hclose : H.Adj ⟨0, by omega⟩ ⟨m - 1, by omega⟩) :
    ∃ x y : Fin m, H.Adj x y ∧ x ≠ ⟨0, by omega⟩ ∧ y ≠ ⟨0, by omega⟩ ∧
      H.degree x = 2 ∧ H.degree y ≤ 4 := by
  let zeroFin : Fin m := ⟨0, by omega⟩
  let S : Finset (Fin m) := Finset.univ.filter fun v : Fin m ↦ v ≠ zeroFin ∧ H.degree v = 2
  by_cases hadjS : ∃ x ∈ S, ∃ y ∈ S, H.Adj x y
  · obtain ⟨x, hxS, y, hyS, hxy⟩ := hadjS
    obtain ⟨hx0, hx2⟩ := (Finset.mem_filter.mp hxS).2
    obtain ⟨hy0, hy2⟩ := (Finset.mem_filter.mp hyS).2
    exact ⟨x, y, hxy, hx0, hy0, hx2, by omega⟩
  · push Not at hadjS
    let Vstar : Finset (Fin m) := Finset.univ \ S
    have h0_mem : zeroFin ∈ Vstar := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [S]⟩
    have h12_adj : H.Adj ⟨1, by omega⟩ ⟨2, by omega⟩ :=
      hNI.adj_succ ⟨1, by omega⟩ (by dsimp; omega)
    have h1_or_2 : ⟨1, by omega⟩ ∈ Vstar ∨ ⟨2, by omega⟩ ∈ Vstar := by
      by_cases h1 : ⟨1, by omega⟩ ∈ S
      · right
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h2 ↦ hadjS _ h1 _ h2 h12_adj⟩
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩)
    have hVstar_two : 2 ≤ Vstar.card := by
      rcases h1_or_2 with hmem | hmem
      · have hpair : ({zeroFin, ⟨1, by omega⟩} : Finset (Fin m)) ⊆ Vstar := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact h0_mem
          · rw [Finset.mem_singleton.mp hz']; exact hmem
        have hne : zeroFin ≠ ⟨1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp [zeroFin] at this; omega
        have hle := Finset.card_le_card hpair
        rwa [Finset.card_pair hne] at hle
      · have hpair : ({zeroFin, ⟨2, by omega⟩} : Finset (Fin m)) ⊆ Vstar := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact h0_mem
          · rw [Finset.mem_singleton.mp hz']; exact hmem
        have hne : zeroFin ≠ ⟨2, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp [zeroFin] at this; omega
        have hle := Finset.card_le_card hpair
        rwa [Finset.card_pair hne] at hle
    have card_inter_S_le : ∀ y : Fin m, (H.neighborFinset y ∩ S).card ≤ 2 := by
      intro y
      have hsub : H.neighborFinset y ∩ S ⊆ (cycleGraph m).neighborFinset y := by
        intro z hz
        obtain ⟨hyz, hzS⟩ := Finset.mem_inter.mp hz
        rw [mem_neighborFinset] at hyz
        exact mem_cycle_neighbors_of_adj_degree_two hm hNI hclose
          (Finset.mem_filter.mp hzS).2.2 hyz
      have hle := Finset.card_le_card hsub
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      rwa [card_neighborFinset_eq_degree, cycleGraph_degree_three_le] at hle
    have split_neighbors : ∀ y : Fin m,
        H.degree y = (H.neighborFinset y ∩ Vstar).card + (H.neighborFinset y ∩ S).card := by
      intro y
      rw [← card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint]
      · congr 1
        ext z
        simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset, Vstar, Finset.mem_sdiff,
          Finset.mem_univ, true_and]
        tauto
      · rw [Finset.disjoint_left]
        intro z hz1 hz2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz1).2).2 (Finset.mem_inter.mp hz2).2
    by_cases hVstar_eq2 : Vstar.card = 2
    · obtain ⟨a, b, hab, hV_pair⟩ := Finset.card_eq_two.mp hVstar_eq2
      have h0_ab : zeroFin = a ∨ zeroFin = b := by
        simpa [hV_pair] using h0_mem
      obtain ⟨y, hyV, hy0, hV_eq⟩ :
          ∃ y : Fin m, y ∈ Vstar ∧ y ≠ zeroFin ∧ Vstar = {zeroFin, y} := by
        rcases h0_ab with rfl | rfl
        · exact ⟨b, hV_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b),
            hab.symm, hV_pair⟩
        · exact ⟨a, hV_pair ▸ Finset.mem_insert_self a _, hab,
            by rw [hV_pair, Finset.pair_comm]⟩
      have hsub_V : H.neighborFinset y ∩ Vstar ⊆ {zeroFin} := by
        intro z hz
        obtain ⟨hyz, hzV⟩ := Finset.mem_inter.mp hz
        rw [mem_neighborFinset] at hyz
        rw [hV_eq, Finset.mem_insert, Finset.mem_singleton] at hzV
        rcases hzV with rfl | rfl
        · exact Finset.mem_singleton_self _
        · exact False.elim (hyz.ne rfl)
      have hcard_V : (H.neighborFinset y ∩ Vstar).card ≤ 1 := by
        have := Finset.card_le_card hsub_V
        rwa [Finset.card_singleton] at this
      have hdeg_y_le : H.degree y ≤ 3 := by
        rw [split_neighbors y]
        have := card_inter_S_le y
        omega
      have hdeg_y_ge : 2 ≤ H.degree y :=
        two_le_degree_of_isNoncrossingInterval_adj_last hm hNI hclose y
      have hS_ne : (H.neighborFinset y ∩ S).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        have h0 : (H.neighborFinset y ∩ S).card = 0 := by rw [hemp, Finset.card_empty]
        rw [split_neighbors y, h0, add_zero] at hdeg_y_ge
        omega
      obtain ⟨x, hx⟩ := hS_ne
      obtain ⟨hyx, hxS⟩ := Finset.mem_inter.mp hx
      rw [mem_neighborFinset] at hyx
      obtain ⟨hx0, hx2⟩ := (Finset.mem_filter.mp hxS).2
      exact ⟨x, y, hyx.symm, hx0, hy0, hx2, by omega⟩
    · have hk3 : 3 ≤ Vstar.card := by omega
      let k := Vstar.card
      let emb : Fin k ↪o Fin m := Vstar.orderEmbOfFin rfl
      let Hstar : SimpleGraph (Fin k) := (H.comap emb.toEmbedding) ⊔ cycleGraph k
      have hemb_zero : emb ⟨0, by omega⟩ = zeroFin := by
        rw [Finset.orderEmbOfFin_zero (s := Vstar) rfl (by omega)]
        exact (Finset.min'_eq_iff Vstar ⟨zeroFin, h0_mem⟩ zeroFin).mpr
          ⟨h0_mem, fun z _ ↦ Fin.le_def.mpr (Nat.zero_le z.val)⟩
      have hNC_star : Hstar.HasNoncrossingEdges := by
        rintro ⟨i, j, l₁, l₂, hij, hjl₁, hl₁l₂, hil₁, hjl₂⟩
        have hi_lt : i.val + 2 ≤ l₁.val := by
          rw [Fin.lt_def] at hij hjl₁; omega
        have hl₁_lt : l₁.val + 1 < k := by
          rw [Fin.lt_def] at hl₁l₂; have := l₂.isLt; omega
        have hj_pos : 0 < j.val := by
          rw [Fin.lt_def] at hij; omega
        have hj_lt : j.val + 2 ≤ l₂.val := by
          rw [Fin.lt_def] at hjl₁ hl₁l₂; omega
        have hil₁_cyc : ¬ (cycleGraph k).Adj i l₁ :=
          isChordlessInterval_cycleGraph k i l₁ hi_lt (by omega)
        have hjl₂_cyc : ¬ (cycleGraph k).Adj j l₂ :=
          isChordlessInterval_cycleGraph k j l₂ hj_lt (by omega)
        have hil₁_H : H.Adj (emb i) (emb l₁) := by
          rcases hil₁ with h | h
          · exact h
          · exact False.elim (hil₁_cyc h)
        have hjl₂_H : H.Adj (emb j) (emb l₂) := by
          rcases hjl₂ with h | h
          · exact h
          · exact False.elim (hjl₂_cyc h)
        exact hNI.hasNoncrossingEdges.not_adj_of_lt
          (emb.strictMono hij) (emb.strictMono hjl₁) (emb.strictMono hl₁l₂) hil₁_H hjl₂_H
      have hNI_star : Hstar.IsNoncrossingInterval := by
        refine ⟨by omega, hNC_star, fun i hi ↦ ?_⟩
        exact Or.inr ((isNoncrossingInterval_cycleGraph (by omega)).adj_succ i hi)
      obtain ⟨y_star, hy_star_ne, hy_star_deg⟩ :=
        exists_ne_zero_degree_eq_two_of_isNoncrossingInterval hk3 hNI_star
      let y : Fin m := emb y_star
      have hyV : y ∈ Vstar := Vstar.orderEmbOfFin_mem rfl y_star
      have hy0 : y ≠ zeroFin := fun h ↦ hy_star_ne (emb.injective (h.trans hemb_zero.symm))
      have hy_notS : y ∉ S := (Finset.mem_sdiff.mp hyV).2
      have hdeg_y_ne2 : H.degree y ≠ 2 := fun h2 ↦
        hy_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0, h2⟩)
      have hdeg_y_ge3 : 3 ≤ H.degree y := by
        have := two_le_degree_of_isNoncrossingInterval_adj_last hm hNI hclose y
        omega
      have hsub_V : H.neighborFinset y ∩ Vstar ⊆ (Hstar.neighborFinset y_star).image emb := by
        intro z hz
        obtain ⟨hyz, hzV⟩ := Finset.mem_inter.mp hz
        rw [mem_neighborFinset] at hyz
        have hz_range : z ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]
          exact hzV
        obtain ⟨z_star, rfl⟩ := hz_range
        refine Finset.mem_image.mpr ⟨z_star, ?_, rfl⟩
        rw [mem_neighborFinset]
        exact Or.inl hyz
      have hcard_V : (H.neighborFinset y ∩ Vstar).card ≤ 2 := by
        calc (H.neighborFinset y ∩ Vstar).card
            ≤ ((Hstar.neighborFinset y_star).image emb).card := Finset.card_le_card hsub_V
          _ ≤ (Hstar.neighborFinset y_star).card := Finset.card_image_le
          _ = Hstar.degree y_star := card_neighborFinset_eq_degree _ _
          _ = 2 := hy_star_deg
      have hdeg_y_le4 : H.degree y ≤ 4 := by
        rw [split_neighbors y]
        have := card_inter_S_le y
        omega
      have hS_ne : (H.neighborFinset y ∩ S).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        have h0 : (H.neighborFinset y ∩ S).card = 0 := by rw [hemp, Finset.card_empty]
        rw [split_neighbors y, h0, add_zero] at hdeg_y_ge3
        omega
      obtain ⟨x, hx⟩ := hS_ne
      obtain ⟨hyx, hxS⟩ := Finset.mem_inter.mp hx
      rw [mem_neighborFinset] at hyx
      obtain ⟨hx0, hx2⟩ := (Finset.mem_filter.mp hxS).2
      exact ⟨x, y, hyx.symm, hx0, hy0, hx2, hdeg_y_le4⟩

end NoncrossingLightEdges

/-! ### 2. Outerplanar Light-Edge Theorems -/

section OuterplanarLightEdges

private lemma mem_side_of_adj_of_ne {V : Type*} {G : SimpleGraph V} {S₁ S₂ : Set V} {v : V}
    (hcov : S₁ ∪ S₂ = Set.univ) (hint : S₁ ∩ S₂ = {v})
    (hno_cross : ∀ x ∈ S₁ \ {v}, ∀ y ∈ S₂ \ {v}, ¬ G.Adj x y)
    {x y : V} (hx : x ∈ S₁) (hxv : x ≠ v) (hxy : G.Adj x y) : y ∈ S₁ := by
  by_contra hy_not
  have hy₂ : y ∈ S₂ := (Set.eq_univ_iff_forall.mp hcov y).resolve_left hy_not
  have hv₁ : v ∈ S₁ := ((Set.ext_iff.mp hint v).mpr rfl).1
  have hyv : y ≠ v := fun h ↦ hy_not (h ▸ hv₁)
  exact hno_cross x ⟨hx, hxv⟩ y ⟨hy₂, hyv⟩ hxy

private lemma degree_induce_eq_of_subset {V : Type*} {G : SimpleGraph V} {S : Set V}
    (x : S) [Fintype (G.neighborSet x.val)] [Fintype ((G.induce S).neighborSet x)]
    (hsub : G.neighborSet x.val ⊆ S) :
    (G.induce S).degree x = G.degree x.val := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun y ↦ ⟨y.val.val, y.property⟩
      invFun := fun y ↦ ⟨⟨y.val, hsub y.property⟩, y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma degree_induce_eq_of_vertex_cut {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S₁ S₂ : Set V} {v : V}
    (hcov : S₁ ∪ S₂ = Set.univ) (hint : S₁ ∩ S₂ = {v})
    (hno_cross : ∀ x ∈ S₁ \ {v}, ∀ y ∈ S₂ \ {v}, ¬ G.Adj x y)
    (x : S₁) [Fintype ((G.induce S₁).neighborSet x)] (hxv : x.val ≠ v) :
    (G.induce S₁).degree x = G.degree x.val :=
  degree_induce_eq_of_subset x fun _ hy ↦ mem_side_of_adj_of_ne hcov hint hno_cross x.property hxv
      hy

private lemma card_subtype_lt_of_not_mem {V : Type*} [Fintype V] {S : Set V} [Fintype S]
    {y : V} (hy : y ∉ S) : Fintype.card S < Fintype.card V :=
  Fintype.card_lt_of_injective_of_notMem (Subtype.val : S → V) Subtype.val_injective
    (b := y) fun ⟨⟨z, hz⟩, heq⟩ ↦ hy (by dsimp at heq; exact heq ▸ hz)

private lemma exists_lightEdge_avoiding_card :
    ∀ (n : ℕ) {V : Type*} [Fintype V], Fintype.card V = n →
      ∀ {G : SimpleGraph V} [DecidableRel G.Adj],
      G.IsOuterplanar → G.Connected → ∀ c : V, (∀ v ≠ c, 2 ≤ G.degree v) →
      3 ≤ Fintype.card V →
      ∃ x y : V, G.Adj x y ∧ x ≠ c ∧ y ≠ c ∧ G.degree x = 2 ∧ G.degree y ≤ 4 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ hn G _ hO hconn c hc hcard3
    by_cases hex_cut : ∃ v : V, G.IsCutVertex v
    · obtain ⟨v, hv⟩ := hex_cut
      obtain ⟨S₁, S₂, hcov, hint, hne₁, hne₂, hnc, hconn_sides⟩ := hv.exists_vertex_cut_union
      obtain ⟨hconn₁, hconn₂⟩ := hconn_sides hconn
      obtain ⟨S, T, hST_cov, hST_int, hS_ne, hT_ne, hST_nc, hS_conn, hc_not⟩ :
          ∃ S T : Set V, S ∪ T = Set.univ ∧ S ∩ T = {v} ∧
            (S \ {v}).Nonempty ∧ (T \ {v}).Nonempty ∧
            (∀ x ∈ S \ {v}, ∀ y ∈ T \ {v}, ¬ G.Adj x y) ∧
            (G.induce S).Connected ∧ c ∉ S \ {v} := by
        by_cases hc₁ : c ∈ S₁ \ {v}
        · have hc₂ : c ∉ S₂ \ {v} := fun hc2 ↦ by
            have hcv : c ∈ ({v} : Set V) := hint ▸ ⟨hc₁.1, hc2.1⟩
            exact hc₁.2 hcv
          exact ⟨S₂, S₁, Set.union_comm S₁ S₂ ▸ hcov, Set.inter_comm S₁ S₂ ▸ hint,
            hne₂, hne₁, fun a ha b hb h ↦ hnc b hb a ha h.symm, hconn₂, hc₂⟩
        · exact ⟨S₁, S₂, hcov, hint, hne₁, hne₂, hnc, hconn₁, hc₁⟩
      have hvS : v ∈ S := ((Set.ext_iff.mp hST_int v).mpr rfl).1
      let _ : Fintype S := Fintype.ofFinite S
      have hcard_lt : Fintype.card S < n := by
        obtain ⟨t, htT, htv⟩ := hT_ne
        have ht_notS : t ∉ S := fun htS ↦ htv (Set.mem_singleton_iff.mp (hST_int ▸ ⟨htS, htT⟩))
        rw [← hn]
        exact card_subtype_lt_of_not_mem ht_notS
      have hdeg_S : ∀ w : S, w ≠ ⟨v, hvS⟩ → (G.induce S).degree w = G.degree w.val := fun w hw ↦
        degree_induce_eq_of_vertex_cut hST_cov hST_int hST_nc w fun h ↦ hw (Subtype.ext h)
      have hcard_S3 : 3 ≤ Fintype.card S := by
        obtain ⟨u, huS, huv⟩ := hS_ne
        have huc : u ≠ c := fun h ↦ hc_not ⟨h ▸ huS, h ▸ huv⟩
        have hdeg_u : 2 ≤ (G.induce S).degree ⟨u, huS⟩ := by
          rw [hdeg_S ⟨u, huS⟩ (fun h ↦ huv (congrArg Subtype.val h))]
          exact hc u huc
        exact Nat.lt_of_le_of_lt hdeg_u ((G.induce S).degree_lt_card_verts ⟨u, huS⟩)
      have hc_S : ∀ w : S, w ≠ ⟨v, hvS⟩ → 2 ≤ (G.induce S).degree w := fun w hw ↦ by
        rw [hdeg_S w hw]
        have hwv : w.val ≠ v := fun h ↦ hw (Subtype.ext h)
        exact hc w.val fun hwc ↦ hc_not ⟨hwc ▸ w.property, hwc ▸ hwv⟩
      obtain ⟨x', y', hxy', hx'v, hy'v, hx'2, hy'4⟩ :=
        ih (Fintype.card S) hcard_lt rfl (hO.induce S) hS_conn ⟨v, hvS⟩ hc_S hcard_S3
      have hxv : x'.val ≠ v := fun h ↦ hx'v (Subtype.ext h)
      have hyv : y'.val ≠ v := fun h ↦ hy'v (Subtype.ext h)
      refine ⟨x'.val, y'.val, hxy', fun hxc ↦ hc_not ⟨hxc ▸ x'.property, hxc ▸ hxv⟩,
        fun hyc ↦ hc_not ⟨hyc ▸ y'.property, hyc ▸ hyv⟩, ?_, ?_⟩
      · rw [← hdeg_S x' hx'v]; exact hx'2
      · rw [← hdeg_S y' hy'v]; exact hy'4
    · push Not at hex_cut
      have hm_eq : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
      obtain ⟨e, he0, hNI, hclose⟩ :=
        hO.exists_noncrossingInterval_equiv_of_not_isCutVertex hconn hex_cut
          (hm_eq.symm ▸ hcard3) c
      let H := G.comap e.toEmbedding
      obtain ⟨x', y', hxy', hx'0, hy'0, hx'2, hy'4⟩ :=
        HasNoncrossingEdges.exists_lightEdge_avoiding (hm_eq.symm ▸ hcard3) hNI hclose
      let iso : H ≃g G := Iso.comap e G
      refine ⟨e x', e y', hxy', fun h ↦ hx'0 (e.injective (h.trans he0.symm)),
        fun h ↦ hy'0 (e.injective (h.trans he0.symm)), ?_, ?_⟩
      · change G.degree (iso x') = 2
        rw [iso.degree_eq x']
        exact hx'2
      · change G.degree (iso y') ≤ 4
        rw [iso.degree_eq y']
        exact hy'4

/-- **Avoiding light-edge theorem for connected outerplanar graphs**: in any finite connected
outerplanar simple graph $G$ on at least $3$ vertices where every vertex other than $c$ has degree
at least $2$, there exists an edge $xy$ with $x \ne c$, $y \ne c$, $\deg_G(x) = 2$, and
$\deg_G(y) \le 4$. -/
theorem IsOuterplanar.exists_lightEdge_avoiding {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hO : G.IsOuterplanar) (hconn : G.Connected) (c : V)
    (hc : ∀ v ≠ c, 2 ≤ G.degree v) (hcard : 3 ≤ Fintype.card V) :
    ∃ x y : V, G.Adj x y ∧ x ≠ c ∧ y ≠ c ∧ G.degree x = 2 ∧ G.degree y ≤ 4 :=
  exists_lightEdge_avoiding_card (Fintype.card V) rfl hO hconn c hc hcard

private lemma degree_induce_supp_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (K : G.ConnectedComponent) [Fintype K.supp] (w : K.supp) :
    (G.induce K.supp).degree w = G.degree w.val := by
  refine degree_induce_eq_of_subset w fun y hy ↦ ?_
  exact K.mem_supp_of_adj_mem_supp w.property hy

/-- **Light-edge theorem for outerplanar graphs with minimum degree at least $2$**: every finite
nonempty outerplanar simple graph $G$ satisfying $\deg_G(v) \ge 2$ for all $v$ contains an edge
$xy$ with $\deg_G(x) = 2$ and $\deg_G(y) \le 4$. -/
theorem IsOuterplanar.exists_lightEdge_of_minDegree_ge_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] (hO : G.IsOuterplanar)
    (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    ∃ x y : V, G.Adj x y ∧ G.degree x = 2 ∧ G.degree y ≤ 4 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let K := G.connectedComponentMk v₀
  let _ : Fintype K.supp := Fintype.ofFinite K.supp
  let c : K.supp := ⟨v₀, rfl⟩
  have hK_conn : (G.induce K.supp).Connected := K.connected_toSimpleGraph
  have hdeg_K : ∀ w : K.supp, 2 ≤ (G.induce K.supp).degree w := fun w ↦ by
    rw [degree_induce_supp_eq K w]
    exact hdeg w.val
  have hcard_K : 3 ≤ Fintype.card K.supp :=
    Nat.lt_of_le_of_lt (hdeg_K c) ((G.induce K.supp).degree_lt_card_verts c)
  obtain ⟨x', y', hxy', _, _, hx'2, hy'4⟩ :=
    (hO.induce K.supp).exists_lightEdge_avoiding hK_conn c (fun w _ ↦ hdeg_K w) hcard_K
  refine ⟨x'.val, y'.val, hxy', ?_, ?_⟩
  · rw [← degree_induce_supp_eq K x']; exact hx'2
  · rw [← degree_induce_supp_eq K y']; exact hy'4

/-- **General light-edge theorem for outerplanar graphs**: every finite outerplanar simple graph $G$
containing at least one edge has an edge $xy$ such that either $\deg_G(x) = 1$, or
$\deg_G(x) = 2$ and $\deg_G(y) \le 4$. -/
theorem IsOuterplanar.exists_lightEdge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hO : G.IsOuterplanar) (hedge : ∃ u v : V, G.Adj u v) :
    ∃ x y : V, G.Adj x y ∧ (G.degree x = 1 ∨ (G.degree x = 2 ∧ G.degree y ≤ 4)) := by
  obtain ⟨u₀, v₀, huv₀⟩ := hedge
  let K := G.connectedComponentMk u₀
  let _ : Fintype K.supp := Fintype.ofFinite K.supp
  have hv₀_mem : v₀ ∈ K.supp := K.mem_supp_of_adj_mem_supp rfl huv₀
  have hnt_K : Nontrivial K.supp := ⟨⟨⟨u₀, rfl⟩, ⟨v₀, hv₀_mem⟩,
    fun h ↦ huv₀.ne (congrArg Subtype.val h)⟩⟩
  have hK_conn : (G.induce K.supp).Connected := K.connected_toSimpleGraph
  have hpos_K : ∀ w : K.supp, 1 ≤ (G.induce K.supp).degree w := fun w ↦
    hK_conn.preconnected.degree_pos_of_nontrivial w
  by_cases h1 : ∃ w : K.supp, (G.induce K.supp).degree w = 1
  · obtain ⟨w, hw1⟩ := h1
    have hw_pos : 0 < G.degree w.val := by
      rw [← degree_induce_supp_eq K w, hw1]; exact Nat.zero_lt_one
    obtain ⟨y, hwy⟩ := (G.degree_pos_iff_exists_adj w.val).mp hw_pos
    exact ⟨w.val, y, hwy, Or.inl (by rw [← degree_induce_supp_eq K w, hw1])⟩
  · push Not at h1
    have hdeg2 : ∀ w : K.supp, 2 ≤ (G.induce K.supp).degree w := fun w ↦ by
      have := hpos_K w
      have := h1 w
      omega
    obtain ⟨x', y', hxy', hx'2, hy'4⟩ :=
      (hO.induce K.supp).exists_lightEdge_of_minDegree_ge_two hdeg2
    refine ⟨x'.val, y'.val, hxy', Or.inr ⟨?_, ?_⟩⟩
    · rw [← degree_induce_supp_eq K x']; exact hx'2
    · rw [← degree_induce_supp_eq K y']; exact hy'4

end OuterplanarLightEdges

/-! ### 3. Concrete Base Cases and Sharpness Witnesses -/

section LightEdgeWitnesses

/-- The $6$-vertex outerplanar sun graph obtained from `cycleGraph 6` by adding the inner triangle
of chords $\{1, 3\}$, $\{3, 5\}$, and $\{1, 5\}$, in which vertices $0, 2, 4$ have degree $2$ and
vertices $1, 3, 5$ have degree $4$. -/
@[expose] def outerplanarSunSix : SimpleGraph (Fin 6) where
  Adj u v := (cycleGraph 6).Adj u v ∨
    (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
    (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨
    (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1)
  symm.symm u v h := by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  loopless.irrefl u h := by
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact h.ne rfl
    all_goals exact absurd h (by decide)

/-- Definitional expansion of `SimpleGraph.outerplanarSunSix`. -/
lemma outerplanarSunSix_def (u v : Fin 6) :
    outerplanarSunSix.Adj u v = ((cycleGraph 6).Adj u v ∨
      (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
      (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨
      (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1)) := rfl

/-- Adjacency characterization of `SimpleGraph.outerplanarSunSix`. -/
@[simp, grind =]
lemma outerplanarSunSix_adj (u v : Fin 6) :
    outerplanarSunSix.Adj u v ↔ (cycleGraph 6).Adj u v ∨
      (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
      (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨
      (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1) := Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.outerplanarSunSix`. -/
instance instDecidableRelOuterplanarSunSixAdj : DecidableRel outerplanarSunSix.Adj :=
  fun u v ↦ decidable_of_iff' _ (outerplanarSunSix_adj u v)

/-- **Base witness (`cycleGraph 4`)**: the $4$-cycle is outerplanar, connected, and $2$-regular,
admitting a light edge avoiding $0$ with endpoint degrees $2$ and at most $4$. -/
theorem witness_lightEdge_cycleGraph_four :
    (cycleGraph 4).IsOuterplanar ∧
    (cycleGraph 4).Connected ∧
    (∀ v : Fin 4, 2 ≤ (cycleGraph 4).degree v) ∧
    ∃ x y : Fin 4, (cycleGraph 4).Adj x y ∧ x ≠ 0 ∧ y ≠ 0 ∧
      (cycleGraph 4).degree x = 2 ∧ (cycleGraph 4).degree y ≤ 4 := by
  have hO : (cycleGraph 4).IsOuterplanar := isOuterplanar_cycleGraph 4
  have hconn : (cycleGraph 4).Connected := by
    have h01 : (cycleGraph 4).Adj 0 1 := by decide
    have h12 : (cycleGraph 4).Adj 1 2 := by decide
    have h23 : (cycleGraph 4).Adj 2 3 := by decide
    have hreach : ∀ i : Fin 4, (cycleGraph 4).Reachable 0 i := fun i ↦ by
      fin_cases i
      · exact Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
    exact ⟨fun i j ↦ (hreach i).symm.trans (hreach j)⟩
  have hdeg : ∀ v : Fin 4, 2 ≤ (cycleGraph 4).degree v := fun v ↦ by
    rw [cycleGraph_degree_three_le (n := 1)]
  exact ⟨hO, hconn, hdeg, hO.exists_lightEdge_avoiding hconn 0 (fun v _ ↦ hdeg v) (by decide)⟩

/-- **Base witness (`pathGraph 4`)**: the $4$-vertex path graph is outerplanar and connected with
edges, violates $\delta(G) \ge 2$ at its leaves, and satisfies `IsOuterplanar.exists_lightEdge`
via both a leaf edge $(0, 1)$ and an internal $(2, 2)$ edge $(1, 2)$. -/
theorem witness_lightEdge_pathGraph_four :
    (pathGraph 4).IsOuterplanar ∧
    (pathGraph 4).Connected ∧
    (∃ u v : Fin 4, (pathGraph 4).Adj u v) ∧
    (¬ ∀ v : Fin 4, 2 ≤ (pathGraph 4).degree v) ∧
    (∃ x y : Fin 4, (pathGraph 4).Adj x y ∧ (pathGraph 4).degree x = 1) ∧
    (∃ x y : Fin 4, (pathGraph 4).Adj x y ∧
      (pathGraph 4).degree x = 2 ∧ (pathGraph 4).degree y ≤ 4) := by
  have hO : (pathGraph 4).IsOuterplanar :=
    (isOuterplanar_cycleGraph 4).mono pathGraph_le_cycleGraph
  have hconn : (pathGraph 4).Connected := connected_pathGraph.mpr (by decide)
  refine ⟨hO, hconn, ⟨0, 1, by decide⟩, fun h ↦ by have := h 0; revert this; decide,
    ⟨0, 1, by decide, by decide⟩, ⟨1, 2, by decide, by decide, by decide⟩⟩

/-- **Necessity of the degree-$1$ alternative (`pathGraph 2`)**: the single-edge outerplanar graph
`pathGraph 2` satisfies `IsOuterplanar.exists_lightEdge` only through the $\deg(x) = 1$ branch, as
it has no degree-$2$ vertices. -/
theorem witness_lightEdge_pathGraph_two :
    (pathGraph 2).IsOuterplanar ∧
    (pathGraph 2).Connected ∧
    (∃ u v : Fin 2, (pathGraph 2).Adj u v) ∧
    ¬ ∃ x y : Fin 2, (pathGraph 2).Adj x y ∧
      (pathGraph 2).degree x = 2 ∧ (pathGraph 2).degree y ≤ 4 := by
  refine ⟨isOuterplanar_of_card_le_three _ (by decide), connected_pathGraph.mpr (by decide),
    ⟨0, 1, by decide⟩, ?_⟩
  decide

/-- **Sharpness of outerplanarity (`completeGraph (Fin 4)`)**: $K_4$ is connected on $4 \ge 3$
vertices with minimum degree $3 \ge 2$, yet is not outerplanar and contains no edge with an
endpoint of degree $1$ or $2$. -/
theorem sharpness_lightEdge_not_isOuterplanar_completeGraph_four :
    (completeGraph (Fin 4)).Connected ∧
    (∀ v : Fin 4, 2 ≤ (completeGraph (Fin 4)).degree v) ∧
    3 ≤ Fintype.card (Fin 4) ∧
    ¬ (completeGraph (Fin 4)).IsOuterplanar ∧
    ¬ ∃ x y : Fin 4, (completeGraph (Fin 4)).Adj x y ∧
      ((completeGraph (Fin 4)).degree x = 1 ∨
        ((completeGraph (Fin 4)).degree x = 2 ∧ (completeGraph (Fin 4)).degree y ≤ 4)) := by
  refine ⟨connected_completeGraph_fin 4, by decide, by decide,
    not_isOuterplanar_completeGraph_fin4, by decide⟩

/-- **Tightness of the degree bound $4$ (`outerplanarSunSix`)**: `outerplanarSunSix` is
connected, outerplanar, and has minimum degree $2$, admits the light edge $(2, 1)$ avoiding $0$
with degrees $(2, 4)$, and has no edge $(x, y)$ with $\deg(x) = 2$ and $\deg(y) \le 3$. -/
theorem sharpness_lightEdge_degree_four_tight :
    outerplanarSunSix.IsOuterplanar ∧
    outerplanarSunSix.Connected ∧
    (∀ v : Fin 6, 2 ≤ outerplanarSunSix.degree v) ∧
    (∃ x y : Fin 6, outerplanarSunSix.Adj x y ∧ x ≠ 0 ∧ y ≠ 0 ∧
      outerplanarSunSix.degree x = 2 ∧ outerplanarSunSix.degree y = 4) ∧
    ¬ ∃ x y : Fin 6, outerplanarSunSix.Adj x y ∧
      outerplanarSunSix.degree x = 2 ∧ outerplanarSunSix.degree y ≤ 3 := by
  have hNC : outerplanarSunSix.HasNoncrossingEdges := by
    have hno : ∀ i j k l : Fin 6, i < j → j < k → k < l →
        ¬ (outerplanarSunSix.Adj i k ∧ outerplanarSunSix.Adj j l) := by decide
    rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
    exact hno i j k l hij hjk hkl ⟨hik, hjl⟩
  have hconn : outerplanarSunSix.Connected := by
    have h01 : outerplanarSunSix.Adj 0 1 := by decide
    have h12 : outerplanarSunSix.Adj 1 2 := by decide
    have h23 : outerplanarSunSix.Adj 2 3 := by decide
    have h34 : outerplanarSunSix.Adj 3 4 := by decide
    have h45 : outerplanarSunSix.Adj 4 5 := by decide
    have hreach : ∀ i : Fin 6, outerplanarSunSix.Reachable 0 i := fun i ↦ by
      fin_cases i
      · exact Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
      · exact h01.reachable.trans (h12.reachable.trans (h23.reachable.trans h34.reachable))
      · exact h01.reachable.trans
          (h12.reachable.trans (h23.reachable.trans (h34.reachable.trans h45.reachable)))
    exact ⟨fun i j ↦ (hreach i).symm.trans (hreach j)⟩
  exact ⟨hNC.isOuterplanar, hconn, by decide, ⟨2, 1, by decide, by decide, by decide, by decide,
    by decide⟩, by decide⟩

end LightEdgeWitnesses

end SimpleGraph
