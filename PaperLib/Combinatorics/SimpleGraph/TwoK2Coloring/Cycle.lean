module

public import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
public import PaperLib.Combinatorics.SimpleGraph.VertexCritical

import PaperLib.Combinatorics.SimpleGraph.TwoK2Coloring.C5Base

/-!
# Four-Colorability of $(2K_2, K_4, W_5)$-Free Graphs Containing a $5$-Cycle

This module proves the $W_5$-free $C_5$-containing cases (Cases 2b, 2c, 2d) of the Gaspers–Huang
theorem strictly under standard Lean axioms: every finite $(2K_2, K_4)$-free simple graph that
contains an induced $5$-cycle $C_5$ but no induced $5$-wheel $W_5$ is $4$-colorable.

## Main declarations

- `colorable_four_of_twoK2Graph_free_of_cliqueFree_four_of_exists_cycleFive_of_not_wheelFive`
  (in `PaperLib.SimpleGraph`: the $W_5$-free, $C_5$-containing case of Gaspers–Huang)

## Proof overview

Given a `(2K_2, K_4)`-free graph `G` with no induced `W_5` and an induced `5`-cycle `f`:
1. **Case 2b** (`∃ g : cycleGraph 5 ↪g G, ∃ i, (c5F g i).Nonempty`): rotate `g` so `F_0 ≠ ∅`
   and `F_2 = F_3 = F_4 = ∅`, fix `f0 ∈ F_0`, and partition all vertices by their relation to `g`
   and `f0` into four explicit independent sets.
2. **Case 2c** (no induced `C_5` has a `4`-neighbor, but some `g` has `(c5T g i).Nonempty`):
   rotate and reflect so `T_0 ≠ ∅` and `T_3_Y = A_3_N = ∅` relative to a fixed `t0 ∈ T_0`.
   Show that `Z_Y ≠ ∅ → T_3_N = ∅ ∨ T_4_Y = ∅`, giving two explicit `4`-colorings covering all
   remaining subcases.
3. **Case 2d** (no induced `C_5` has a vertex with `≥ 3` neighbors): `Z` is isolated, and
   splitting `A_2` along `N(X_4)` where `X_4 = {x ∈ A_4 | N(x) ∩ A_1 ≠ ∅ ∧ N(x) ∩ A_2 ≠ ∅}` yields
   an explicit `4`-coloring.

## References

- S. Gaspers and S. Huang, *$(2P_2, K_4)$-free graphs are $4$-colorable*, *SIAM Journal on
  Discrete Mathematics* **33**(2) (2019), 1095–1120, doi:10.1137/18M1170667.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section CycleFiveHelpers

variable {V : Type*}

/-- Build an induced `5`-cycle embedding from five vertices with the `5` cycle edges and `5`
non-edges. -/
private def mkC5 {G : SimpleGraph V} {v0 v1 v2 v3 v4 : V}
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e40 : G.Adj v4 v0)
    (n02 : ¬ G.Adj v0 v2) (n03 : ¬ G.Adj v0 v3)
    (n13 : ¬ G.Adj v1 v3) (n14 : ¬ G.Adj v1 v4)
    (n24 : ¬ G.Adj v2 v4) : cycleGraph 5 ↪g G where
  toFun := ![v0, v1, v2, v3, v4]
  inj' i j hij := by
    have h02 : v0 ≠ v2 := fun h ↦ n03 (h ▸ e23)
    have h03 : v0 ≠ v3 := fun h ↦ n02 (h ▸ e23.symm)
    have h13 : v1 ≠ v3 := fun h ↦ n14 (h ▸ e34)
    have h14 : v1 ≠ v4 := fun h ↦ n13 (h ▸ e34.symm)
    have h24 : v2 ≠ v4 := fun h ↦ n02 (h ▸ e40.symm)
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl | exact absurd hij e01.ne | exact absurd hij e12.ne | exact absurd hij e23.ne
      | exact absurd hij e34.ne | exact absurd hij e40.ne
      | exact absurd hij e01.ne.symm | exact absurd hij e12.ne.symm
      | exact absurd hij e23.ne.symm | exact absurd hij e34.ne.symm
      | exact absurd hij e40.ne.symm
      | exact absurd hij h02 | exact absurd hij h02.symm
      | exact absurd hij h03 | exact absurd hij h03.symm
      | exact absurd hij h13 | exact absurd hij h13.symm
      | exact absurd hij h14 | exact absurd hij h14.symm
      | exact absurd hij h24 | exact absurd hij h24.symm
  map_rel_iff' {i j} := by
    change G.Adj (![v0, v1, v2, v3, v4] i) (![v0, v1, v2, v3, v4] j) ↔ (cycleGraph 5).Adj i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact iff_of_false (G.loopless.irrefl _) (by decide)
      | exact iff_of_true e01 (by decide) | exact iff_of_true e01.symm (by decide)
      | exact iff_of_true e12 (by decide) | exact iff_of_true e12.symm (by decide)
      | exact iff_of_true e23 (by decide) | exact iff_of_true e23.symm (by decide)
      | exact iff_of_true e34 (by decide) | exact iff_of_true e34.symm (by decide)
      | exact iff_of_true e40 (by decide) | exact iff_of_true e40.symm (by decide)
      | exact iff_of_false n02 (by decide)
      | exact iff_of_false (fun h ↦ n02 h.symm) (by decide)
      | exact iff_of_false n03 (by decide)
      | exact iff_of_false (fun h ↦ n03 h.symm) (by decide)
      | exact iff_of_false n13 (by decide)
      | exact iff_of_false (fun h ↦ n13 h.symm) (by decide)
      | exact iff_of_false n14 (by decide)
      | exact iff_of_false (fun h ↦ n14 h.symm) (by decide)
      | exact iff_of_false n24 (by decide)
      | exact iff_of_false (fun h ↦ n24 h.symm) (by decide)

private lemma not_W5_of_mkC5 {G : SimpleGraph V}
    (hNoW5 : ¬ ∃ (g : cycleGraph 5 ↪g G) (u : V), ∀ i : Fin 5, G.Adj u (g i))
    {u v0 v1 v2 v3 v4 : V}
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e40 : G.Adj v4 v0)
    (n02 : ¬ G.Adj v0 v2) (n03 : ¬ G.Adj v0 v3)
    (n13 : ¬ G.Adj v1 v3) (n14 : ¬ G.Adj v1 v4)
    (n24 : ¬ G.Adj v2 v4)
    (u0 : G.Adj u v0) (u1 : G.Adj u v1) (u2 : G.Adj u v2)
    (u3 : G.Adj u v3) (u4 : G.Adj u v4) : False :=
  hNoW5 ⟨mkC5 e01 e12 e23 e34 e40 n02 n03 n13 n14 n24, u, fun i ↦ by
    fin_cases i <;> assumption⟩

private lemma not_ge4_of_mkC5 {G : SimpleGraph V}
    (hNoW5 : ¬ ∃ (g : cycleGraph 5 ↪g G) (u : V), ∀ i : Fin 5, G.Adj u (g i))
    (hNoF : ∀ g : cycleGraph 5 ↪g G, ∀ i : Fin 5, c5F g i = ∅)
    {u v0 v1 v2 v3 v4 : V}
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e40 : G.Adj v4 v0)
    (n02 : ¬ G.Adj v0 v2) (n03 : ¬ G.Adj v0 v3)
    (n13 : ¬ G.Adj v1 v3) (n14 : ¬ G.Adj v1 v4)
    (n24 : ¬ G.Adj v2 v4)
    (u0 : G.Adj u v0) (u1 : G.Adj u v1) (u2 : G.Adj u v2) (u3 : G.Adj u v3) : False := by
  let g := mkC5 e01 e12 e23 e34 e40 n02 n03 n13 n14 n24
  by_cases u4 : G.Adj u v4
  · exact hNoW5 ⟨g, u, fun i ↦ by fin_cases i <;> assumption⟩
  · have huF : u ∈ c5F g 4 := ⟨u4, fun j hj ↦ by
      fin_cases j
      · exact u0
      · exact u1
      · exact u2
      · exact u3
      · exact (hj rfl).elim⟩
    rw [hNoF g 4] at huF
    exact huF

private lemma not_W5_replaceOne {G : SimpleGraph V}
    (hNoW5 : ¬ ∃ (g : cycleGraph 5 ↪g G) (u : V), ∀ i : Fin 5, G.Adj u (g i))
    (f : cycleGraph 5 ↪g G) {i : Fin 5} {x a : V}
    (hx : x ∈ c5F f i) (ha : a ∈ c5A f i) : ¬ G.Adj x a := fun hxa ↦
  hNoW5 ⟨replaceOne f i ha, x, fun k ↦ by
    change G.Adj x (if k = i then a else f k)
    by_cases hk : k = i
    · subst hk; simp only [↓reduceIte]; exact hxa
    · simp only [hk, ↓reduceIte]; exact hx.2 k hk⟩

private lemma c5Z_nadj_c5A {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (f : cycleGraph 5 ↪g G) {i : Fin 5} {z a : V}
    (hz : z ∈ c5Z f) (ha : a ∈ c5A f i) : ¬ G.Adj z a := fun hza ↦
  not_twoK2 h2K2 hza (f_adj_two_three f i) (hz (i + 2)) (hz (i - 2)) ha.2.2.2.1 ha.2.2.2.2

/-! ### Case 2b: `W_5`-Free, Some Induced `C_5` Has a `4`-Neighbor -/

private lemma color_case_2b {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    (hNoW5 : ¬ ∃ (g : cycleGraph 5 ↪g G) (u : V), ∀ i : Fin 5, G.Adj u (g i))
    {f : cycleGraph 5 ↪g G} (hF234 : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → c5F f j = ∅)
    {f0 : V} (hf0 : f0 ∈ c5F f 0) : G.Colorable 4 := by
  have hU_e : ∀ x, x ∉ c5U f := fun x hx ↦ hNoW5 ⟨f, x, hx⟩
  have hA0_nF0 : ∀ x ∈ c5F f 0, ∀ a ∈ c5A f 0, ¬ G.Adj x a :=
    fun _ hx _ ha ↦ not_W5_replaceOne hNoW5 f hx ha
  -- Split A2_N and A3_N by adjacency to T3 ∪ A4 and T2 ∪ A1
  let A2Y : Set V := {a | a ∈ c5A f 2 ∧ G.Adj f0 a}
  let A2N_c1 : Set V := {a | a ∈ c5A f 2 ∧ ¬ G.Adj f0 a ∧
    (∀ y ∈ c5T f 3, ¬ G.Adj a y) ∧ (∀ y ∈ c5A f 4, ¬ G.Adj a y)}
  let A2N_c2 : Set V := {a | a ∈ c5A f 2 ∧ ¬ G.Adj f0 a ∧
    ((∃ y ∈ c5T f 3, G.Adj a y) ∨ (∃ y ∈ c5A f 4, G.Adj a y))}
  let A3Y : Set V := {a | a ∈ c5A f 3 ∧ G.Adj f0 a}
  let A3N_c0 : Set V := {a | a ∈ c5A f 3 ∧ ¬ G.Adj f0 a ∧
    (∀ y ∈ c5T f 2, ¬ G.Adj a y) ∧ (∀ y ∈ c5A f 1, ¬ G.Adj a y)}
  let A3N_c3 : Set V := {a | a ∈ c5A f 3 ∧ ¬ G.Adj f0 a ∧
    ((∃ y ∈ c5T f 2, G.Adj a y) ∨ (∃ y ∈ c5A f 1, G.Adj a y))}
  let Z_nT2 : Set V := {z | z ∈ c5Z f ∧ ∀ y ∈ c5T f 2, ¬ G.Adj z y}
  let Z_nT3 : Set V := {z | z ∈ c5Z f ∧ ∀ y ∈ c5T f 3, ¬ G.Adj z y}
  let Z_nF0 : Set V := {z | z ∈ c5Z f ∧ ∀ x ∈ c5F f 0, ¬ G.Adj z x}
  -- Z splits into Z_nT2 ∪ Z_nT3 ∪ Z_nF0
  have hZ_split : ∀ z ∈ c5Z f, z ∈ Z_nT2 ∨ z ∈ Z_nT3 ∨ z ∈ Z_nF0 := by
    intro z hz
    by_contra h; push Not at h
    obtain ⟨t2, ht2, hzt2⟩ : ∃ y ∈ c5T f 2, G.Adj z y := by
      by_contra h1; push Not at h1; exact h.1 ⟨hz, h1⟩
    obtain ⟨t3, ht3, hzt3⟩ : ∃ y ∈ c5T f 3, G.Adj z y := by
      by_contra h1; push Not at h1; exact h.2.1 ⟨hz, h1⟩
    obtain ⟨x, hx, hzx⟩ : ∃ x ∈ c5F f 0, G.Adj z x := by
      by_contra h1; push Not at h1; exact h.2.2 ⟨hz, h1⟩
    exact not_K4 hK4 hzt2 hzt3 hzx (c5T_adj_succ h2K2 f ht2 ht3)
      (c5F_adj_c5T_two h2K2 f hx ht2).symm (c5F_adj_c5T_three h2K2 f hx ht3).symm
  -- Key non-adjacencies
  have hF0_nA2c2 : ∀ x ∈ c5F f 0, ∀ a ∈ A2N_c2, ¬ G.Adj x a := by
    intro x hx a ha hxa
    rcases ha.2.2 with ⟨y, hy, hay⟩ | ⟨y, hy, hay⟩
    · exact not_K4 hK4 hxa (c5F_adj_c5T_three h2K2 f hx hy) (hx.2 3 (by decide))
        hay ha.1.2.1 hy.1
    · exact not_K4 hK4 hxa (c5F_adj_c5A_pred h2K2 f hx hy) (hx.2 3 (by decide))
        hay ha.1.2.1 hy.1
  have hA0_nT1 : ∀ a ∈ c5A f 0, ∀ t ∈ c5T f 1, ¬ G.Adj a t := fun a ha t ht hat ↦
    not_twoK2 h2K2 hat (hf0.2 2 (by decide))
      (fun h ↦ hA0_nF0 f0 hf0 a ha h.symm) ha.2.2.2.1
      (fun h ↦ c5F_nadj_c5T_succ hK4 f hf0 ht h.symm) ht.2.2.2.2
  have hA0_nA2N : ∀ a ∈ c5A f 0, ∀ b ∈ A2N_c2, ¬ G.Adj a b := fun a ha b hb hab ↦
    not_twoK2 h2K2 hab (hf0.2 2 (by decide))
      (fun h ↦ hA0_nF0 f0 hf0 a ha h.symm) ha.2.2.2.1
      (fun h ↦ hb.2.1 h.symm) hb.1.2.2.1
  have hT1_nA2N : ∀ t ∈ c5T f 1, ∀ b ∈ A2N_c2, ¬ G.Adj t b := fun t ht b hb htb ↦
    not_twoK2 h2K2 htb (hf0.2 2 (by decide))
      (fun h ↦ c5F_nadj_c5T_succ hK4 f hf0 ht h.symm) ht.2.2.2.2
      (fun h ↦ hb.2.1 h.symm) hb.1.2.2.1
  have hZnF0_nT1 : ∀ z ∈ Z_nF0, ∀ t ∈ c5T f 1, ¬ G.Adj z t := fun z hz t ht hzt ↦
    not_twoK2 h2K2 hzt (hf0.2 2 (by decide))
      (hz.2 f0 hf0) (hz.1 2) (fun h ↦ c5F_nadj_c5T_succ hK4 f hf0 ht h.symm) ht.2.2.2.2
  have hF1_nT4 : ∀ x ∈ c5F f 1, ∀ t ∈ c5T f 4, ¬ G.Adj x t := fun x hx t ht hxt ↦
    not_W5_of_mkC5 hNoW5
      (hf0.2 1 (by decide)).symm (hf0.2 3 (by decide))
      (hx.2 3 (by decide)).symm hxt ht.2.1
      (f_nadj f (by decide)) (fun h ↦ hx.1 h.symm)
      (c5F_nadj_c5F_succ hK4 f hf0 hx) (c5F_nadj_c5T_pred hK4 f hf0 ht)
      (fun h ↦ ht.2.2.2.1 h.symm)
      (f_adj_succ f 1).symm (hf0.2 2 (by decide)).symm (f_adj_succ f 2)
      (hx.2 2 (by decide)).symm ht.2.2.1.symm
  have hT0_nT4 : ∀ x ∈ c5T f 0, ∀ t ∈ c5T f 4, ¬ G.Adj x t := fun x hx t ht hxt ↦
    not_W5_of_mkC5 hNoW5
      (hf0.2 1 (by decide)).symm (hf0.2 3 (by decide))
      hx.2.2.1.symm hxt ht.2.1
      (f_nadj f (by decide)) (fun h ↦ hx.2.2.2.2 h.symm)
      (c5F_nadj_c5T_same hK4 f hf0 hx) (c5F_nadj_c5T_pred hK4 f hf0 ht)
      (fun h ↦ ht.2.2.2.1 h.symm)
      (f_adj_succ f 1).symm (hf0.2 2 (by decide)).symm (f_adj_succ f 2)
      hx.2.1.symm ht.2.2.1.symm
  have hF1_nA3N : ∀ x ∈ c5F f 1, ∀ a ∈ A3N_c3, ¬ G.Adj x a := fun x hx a ha hxa ↦
    not_twoK2 h2K2 hxa (hf0.2 1 (by decide))
      (fun h ↦ c5F_nadj_c5F_succ hK4 f hf0 hx h.symm) hx.1
      (fun h ↦ ha.2.1 h.symm) ha.1.2.2.2.2
  have hT0_nA3N : ∀ x ∈ c5T f 0, ∀ a ∈ A3N_c3, ¬ G.Adj x a := fun x hx a ha hxa ↦
    not_twoK2 h2K2 hxa (hf0.2 1 (by decide))
      (fun h ↦ c5F_nadj_c5T_same hK4 f hf0 hx h.symm) hx.2.2.2.2
      (fun h ↦ ha.2.1 h.symm) ha.1.2.2.2.2
  have hT4_nA3N : ∀ x ∈ c5T f 4, ∀ a ∈ A3N_c3, ¬ G.Adj x a := fun x hx a ha hxa ↦
    not_twoK2 h2K2 hxa (hf0.2 3 (by decide))
      (fun h ↦ c5F_nadj_c5T_pred hK4 f hf0 hx h.symm) hx.2.2.2.1
      (fun h ↦ ha.2.1 h.symm) ha.1.2.2.1
  let C0 : Set V := {v | v ∈ c5T f 2 ∨ v ∈ c5A f 1 ∨ v ∈ A3Y ∨ v ∈ A3N_c0 ∨ v ∈ Z_nT2}
  let C1 : Set V := {v | v ∈ c5T f 3 ∨ v ∈ c5A f 4 ∨ v ∈ A2Y ∨ v ∈ A2N_c1 ∨ v ∈ Z_nT3}
  let C2 : Set V := {v | v ∈ c5F f 0 ∨ v ∈ c5A f 0 ∨ v ∈ c5T f 1 ∨ v ∈ A2N_c2 ∨ v ∈ Z_nF0}
  let C3 : Set V := {v | v ∈ c5F f 1 ∨ v ∈ c5T f 0 ∨ v ∈ c5T f 4 ∨ v ∈ A3N_c3}
  refine colorable_four_of_cover (C0 := C0) (C1 := C1) (C2 := C2) (C3 := C3) ?_ ?_ ?_ ?_ ?_
  · intro v
    rcases c5_partition h2K2 f v with hvZ | ⟨i, hvA⟩ | ⟨i, hvT⟩ | ⟨i, hvF⟩ | hvU
    · rcases hZ_split v hvZ with h | h | h
      · exact .inl (.inr (.inr (.inr (.inr h))))
      · exact .inr (.inl (.inr (.inr (.inr (.inr h)))))
      · exact .inr (.inr (.inl (.inr (.inr (.inr (.inr h))))))
    · rcases fin5_cases_rel 0 i with rfl | rfl | rfl | rfl | rfl
      · exact .inr (.inr (.inl (.inr (.inl hvA))))
      · exact .inl (.inr (.inl hvA))
      · by_cases hf0v : G.Adj f0 v
        · exact .inr (.inl (.inr (.inr (.inl ⟨hvA, hf0v⟩))))
        · by_cases hnbr : (∃ y ∈ c5T f 3, G.Adj v y) ∨ (∃ y ∈ c5A f 4, G.Adj v y)
          · exact .inr (.inr (.inl (.inr (.inr (.inr (.inl ⟨hvA, hf0v, hnbr⟩))))))
          · push Not at hnbr
            exact .inr (.inl (.inr (.inr (.inr (.inl ⟨hvA, hf0v, hnbr.1, hnbr.2⟩)))))
      · by_cases hf0v : G.Adj f0 v
        · exact .inl (.inr (.inr (.inl ⟨hvA, hf0v⟩)))
        · by_cases hnbr : (∃ y ∈ c5T f 2, G.Adj v y) ∨ (∃ y ∈ c5A f 1, G.Adj v y)
          · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨hvA, hf0v, hnbr⟩)))))
          · push Not at hnbr
            exact .inl (.inr (.inr (.inr (.inl ⟨hvA, hf0v, hnbr.1, hnbr.2⟩))))
      · exact .inr (.inl (.inr (.inl hvA)))
    · rcases fin5_cases_rel 0 i with rfl | rfl | rfl | rfl | rfl
      · exact .inr (.inr (.inr (.inr (.inl hvT))))
      · exact .inr (.inr (.inl (.inr (.inr (.inl hvT)))))
      · exact .inl (.inl hvT)
      · exact .inr (.inl (.inl hvT))
      · exact .inr (.inr (.inr (.inr (.inr (.inl hvT)))))
    · rcases fin5_cases_rel 0 i with rfl | rfl | rfl | rfl | rfl
      · exact .inr (.inr (.inl (.inl hvF)))
      · exact .inr (.inr (.inr (.inl hvF)))
      · rw [hF234 (0 + 2) (by decide) (by decide)] at hvF; exact hvF.elim
      · rw [hF234 (0 - 2) (by decide) (by decide)] at hvF; exact hvF.elim
      · rw [hF234 (0 - 1) (by decide) (by decide)] at hvF; exact hvF.elim
    · exact (hU_e v hvU).elim
  · -- C0 independent
    rintro x (hx | hx | hx | hx | hx) y (hy | hy | hy | hy | hy) hne hxy
    · exact c5T_indep hK4 f 2 hx hy hne hxy
    · exact c5T_nadj_c5A_of_c5F_two h2K2 hK4 f hf0 hx hy hxy
    · exact not_K4 hK4 hxy (c5F_adj_c5T_two h2K2 f hf0 hx).symm hx.1 hy.2.symm hy.1.1
        (hf0.2 2 (by decide))
    · exact hy.2.2.1 x hx hxy.symm
    · exact hy.2 x hx hxy.symm
    · exact c5T_nadj_c5A_of_c5F_two h2K2 hK4 f hf0 hy hx hxy.symm
    · exact c5A_indep h2K2 f 1 hx hy hne hxy
    · exact not_K4 hK4 hxy (c5F_adj_c5A_succ h2K2 f hf0 hx).symm hx.2.1 hy.2.symm hy.1.1
        (hf0.2 2 (by decide))
    · exact hy.2.2.2 x hx hxy.symm
    · exact c5Z_nadj_c5A h2K2 f hy.1 hx hxy.symm
    · exact not_K4 hK4 hxy.symm (c5F_adj_c5T_two h2K2 f hf0 hy).symm hy.1 hx.2.symm hx.1.1
        (hf0.2 2 (by decide))
    · exact not_K4 hK4 hxy.symm (c5F_adj_c5A_succ h2K2 f hf0 hy).symm hy.2.1 hx.2.symm hx.1.1
        (hf0.2 2 (by decide))
    · exact c5A_indep h2K2 f 3 hx.1 hy.1 hne hxy
    · exact c5A_indep h2K2 f 3 hx.1 hy.1 hne hxy
    · exact c5Z_nadj_c5A h2K2 f hy.1 hx.1 hxy.symm
    · exact hx.2.2.1 y hy hxy
    · exact hx.2.2.2 y hy hxy
    · exact c5A_indep h2K2 f 3 hx.1 hy.1 hne hxy
    · exact c5A_indep h2K2 f 3 hx.1 hy.1 hne hxy
    · exact c5Z_nadj_c5A h2K2 f hy.1 hx.1 hxy.symm
    · exact hx.2 y hy hxy
    · exact c5Z_nadj_c5A h2K2 f hx.1 hy hxy
    · exact c5Z_nadj_c5A h2K2 f hx.1 hy.1 hxy
    · exact c5Z_nadj_c5A h2K2 f hx.1 hy.1 hxy
    · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
  · -- C1 independent
    rintro x (hx | hx | hx | hx | hx) y (hy | hy | hy | hy | hy) hne hxy
    · exact c5T_indep hK4 f 3 hx hy hne hxy
    · exact c5T_nadj_c5A_of_c5F_three h2K2 hK4 f hf0 hx hy hxy
    · exact not_K4 hK4 hxy (c5F_adj_c5T_three h2K2 f hf0 hx).symm hx.1 hy.2.symm hy.1.2.1
        (hf0.2 3 (by decide))
    · exact hy.2.2.1 x hx hxy.symm
    · exact hy.2 x hx hxy.symm
    · exact c5T_nadj_c5A_of_c5F_three h2K2 hK4 f hf0 hy hx hxy.symm
    · exact c5A_indep h2K2 f 4 hx hy hne hxy
    · exact not_K4 hK4 hxy (c5F_adj_c5A_pred h2K2 f hf0 hx).symm hx.1 hy.2.symm hy.1.2.1
        (hf0.2 3 (by decide))
    · exact hy.2.2.2 x hx hxy.symm
    · exact c5Z_nadj_c5A h2K2 f hy.1 hx hxy.symm
    · exact not_K4 hK4 hxy.symm (c5F_adj_c5T_three h2K2 f hf0 hy).symm hy.1 hx.2.symm hx.1.2.1
        (hf0.2 3 (by decide))
    · exact not_K4 hK4 hxy.symm (c5F_adj_c5A_pred h2K2 f hf0 hy).symm hy.1 hx.2.symm hx.1.2.1
        (hf0.2 3 (by decide))
    · exact c5A_indep h2K2 f 2 hx.1 hy.1 hne hxy
    · exact c5A_indep h2K2 f 2 hx.1 hy.1 hne hxy
    · exact c5Z_nadj_c5A h2K2 f hy.1 hx.1 hxy.symm
    · exact hx.2.2.1 y hy hxy
    · exact hx.2.2.2 y hy hxy
    · exact c5A_indep h2K2 f 2 hx.1 hy.1 hne hxy
    · exact c5A_indep h2K2 f 2 hx.1 hy.1 hne hxy
    · exact c5Z_nadj_c5A h2K2 f hy.1 hx.1 hxy.symm
    · exact hx.2 y hy hxy
    · exact c5Z_nadj_c5A h2K2 f hx.1 hy hxy
    · exact c5Z_nadj_c5A h2K2 f hx.1 hy.1 hxy
    · exact c5Z_nadj_c5A h2K2 f hx.1 hy.1 hxy
    · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
  · -- C2 independent
    rintro x (hx | hx | hx | hx | hx) y (hy | hy | hy | hy | hy) hne hxy
    · exact c5F_indep hK4 f 0 hx hy hne hxy
    · exact hA0_nF0 x hx y hy hxy
    · exact c5F_nadj_c5T_succ hK4 f hx hy hxy
    · exact hF0_nA2c2 x hx y hy hxy
    · exact hy.2 x hx hxy.symm
    · exact hA0_nF0 y hy x hx hxy.symm
    · exact c5A_indep h2K2 f 0 hx hy hne hxy
    · exact hA0_nT1 x hx y hy hxy
    · exact hA0_nA2N x hx y hy hxy
    · exact c5Z_nadj_c5A h2K2 f hy.1 hx hxy.symm
    · exact c5F_nadj_c5T_succ hK4 f hy hx hxy.symm
    · exact hA0_nT1 y hy x hx hxy.symm
    · exact c5T_indep hK4 f 1 hx hy hne hxy
    · exact hT1_nA2N x hx y hy hxy
    · exact hZnF0_nT1 y hy x hx hxy.symm
    · exact hF0_nA2c2 y hy x hx hxy.symm
    · exact hA0_nA2N y hy x hx hxy.symm
    · exact hT1_nA2N y hy x hx hxy.symm
    · exact c5A_indep h2K2 f 2 hx.1 hy.1 hne hxy
    · exact c5Z_nadj_c5A h2K2 f hy.1 hx.1 hxy.symm
    · exact hx.2 y hy hxy
    · exact c5Z_nadj_c5A h2K2 f hx.1 hy hxy
    · exact hZnF0_nT1 x hx y hy hxy
    · exact c5Z_nadj_c5A h2K2 f hx.1 hy.1 hxy
    · exact c5Z_indep h2K2 f hx.1 hy.1 hne hxy
  · -- C3 independent
    rintro x (hx | hx | hx | hx) y (hy | hy | hy | hy) hne hxy
    · exact c5F_indep hK4 f 1 hx hy hne hxy
    · exact c5F_nadj_c5T_pred hK4 f hx hy hxy
    · exact hF1_nT4 x hx y hy hxy
    · exact hF1_nA3N x hx y hy hxy
    · exact c5F_nadj_c5T_pred hK4 f hy hx hxy.symm
    · exact c5T_indep hK4 f 0 hx hy hne hxy
    · exact hT0_nT4 x hx y hy hxy
    · exact hT0_nA3N x hx y hy hxy
    · exact hF1_nT4 y hy x hx hxy.symm
    · exact hT0_nT4 y hy x hx hxy.symm
    · exact c5T_indep hK4 f 4 hx hy hne hxy
    · exact hT4_nA3N x hx y hy hxy
    · exact hF1_nA3N y hy x hx hxy.symm
    · exact hT0_nA3N y hy x hx hxy.symm
    · exact hT4_nA3N y hy x hx hxy.symm
    · exact c5A_indep h2K2 f 3 hx.1 hy.1 hne hxy

/-! ### Case 2c: `(W_5, C_5 + F)`-Free, Some Induced `C_5` Has a `3`-Neighbor -/

private lemma color_case_2c_norm {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    (hNoW5 : ¬ ∃ (g : cycleGraph 5 ↪g G) (u : V), ∀ i : Fin 5, G.Adj u (g i))
    (hNoF : ∀ g : cycleGraph 5 ↪g G, ∀ i : Fin 5, c5F g i = ∅)
    {f : cycleGraph 5 ↪g G} {t0 : V} (ht0 : t0 ∈ c5T f 0)
    (hT3Y_e : ∀ x ∈ c5T f 3, ¬ G.Adj t0 x)
    (hA3N_e : ∀ x ∈ c5A f 3, G.Adj t0 x) : G.Colorable 4 := by
  have hU_e : ∀ x, x ∉ c5U f := fun x hx ↦ hNoW5 ⟨f, x, hx⟩
  -- Forced relations with t0
  have hA0_Y : ∀ a ∈ c5A f 0, G.Adj t0 a := fun a ha ↦ by
    by_contra h
    exact not_twoK2 h2K2 ha.2.1 ht0.2.2.1 (fun h' ↦ h h'.symm) ha.2.2.2.2
      (fun h' ↦ ht0.2.2.2.2 h'.symm) (f_nadj f (by decide))
  have hA1_N : ∀ a ∈ c5A f 1, ¬ G.Adj t0 a := fun a ha h ↦
    not_ge4_of_mkC5 hNoW5 hNoF
      ha.1.symm ha.2.1 (f_adj_succ f 2) (f_adj_succ f 3) (f_adj_succ f 4)
      (f_nadj f (by decide)) (f_nadj f (by decide)) (fun h' ↦ ha.2.2.2.1 h')
      (fun h' ↦ ha.2.2.2.2 h') (f_nadj f (by decide))
      ht0.1 h ht0.2.1 ht0.2.2.1
  have hA4_N : ∀ a ∈ c5A f 4, ¬ G.Adj t0 a := fun a ha h ↦
    not_ge4_of_mkC5 hNoW5 hNoF
      (f_adj_succ f 2) ha.1.symm ha.2.1 (f_adj_succ f 0) (f_adj_succ f 1)
      (fun h' ↦ ha.2.2.2.2 h'.symm) (f_nadj f (by decide)) (f_nadj f (by decide))
      (f_nadj f (by decide)) (fun h' ↦ ha.2.2.2.1 h')
      ht0.2.1 ht0.2.2.1 h ht0.1
  have hT0_N : ∀ t ∈ c5T f 0, ¬ G.Adj t0 t := fun t ht h ↦
    c5T_indep hK4 f 0 ht0 ht h.ne h
  have hT1_Y : ∀ t ∈ c5T f 1, G.Adj t0 t := fun t ht ↦ c5T_adj_succ h2K2 f ht0 ht
  have hT4_Y : ∀ t ∈ c5T f 4, G.Adj t0 t := fun t ht ↦ (c5T_adj_succ h2K2 f ht ht0).symm
  -- Pairwise non-adjacencies from C5+F / K4 / 2K2
  have hA0_nT1 : ∀ a ∈ c5A f 0, ∀ t ∈ c5T f 1, ¬ G.Adj a t := fun a ha t ht hat ↦
    not_ge4_of_mkC5 hNoW5 hNoF
      (f_adj_succ f 3) ha.1.symm ha.2.1 (f_adj_succ f 1) (f_adj_succ f 2)
      (fun h ↦ ha.2.2.2.2 h.symm) (f_nadj f (by decide)) (f_nadj f (by decide))
      (f_nadj f (by decide)) ha.2.2.2.1
      ht.2.1 ht.2.2.1 hat.symm ht.1
  have hA0_nT4 : ∀ a ∈ c5A f 0, ∀ t ∈ c5T f 4, ¬ G.Adj a t := fun a ha t ht hat ↦
    not_ge4_of_mkC5 hNoW5 hNoF
      ha.1.symm ha.2.1 (f_adj_succ f 1) (f_adj_succ f 2) (f_adj_succ f 3)
      (f_nadj f (by decide)) (f_nadj f (by decide)) ha.2.2.2.1 ha.2.2.2.2 (f_nadj f (by decide))
      ht.1 hat.symm ht.2.1 ht.2.2.1
  have hA2Y_nT3N : ∀ a ∈ c5A f 2, G.Adj t0 a → ∀ t ∈ c5T f 3, ¬ G.Adj a t := fun a ha _ t ht hat ↦
    not_ge4_of_mkC5 hNoW5 hNoF
      (f_adj_succ f 0) ha.1.symm ha.2.1 (f_adj_succ f 3) (f_adj_succ f 4)
      (fun h ↦ ha.2.2.2.2 h.symm) (f_nadj f (by decide)) (f_nadj f (by decide))
      (f_nadj f (by decide)) (fun h ↦ ha.2.2.2.1 h)
      ht.2.1 ht.2.2.1 hat.symm ht.1
  have hA2N_nT3N : ∀ a ∈ c5A f 2, ¬ G.Adj t0 a → ∀ t ∈ c5T f 3, ¬ G.Adj a t :=
    fun a ha hna t ht hat ↦
      not_twoK2 h2K2 hat ht0.2.1 (fun h ↦ hna h.symm) ha.2.2.1
        (fun h ↦ hT3Y_e t ht h.symm) ht.2.2.2.1
  have hA2N_nA4 : ∀ a ∈ c5A f 2, ¬ G.Adj t0 a → ∀ b ∈ c5A f 4, ¬ G.Adj a b :=
    fun a ha hna b hb hab ↦
      not_twoK2 h2K2 hab ht0.2.1 (fun h ↦ hna h.symm) ha.2.2.1
        (fun h ↦ hA4_N b hb h.symm) hb.2.2.2.2
  have hT3N_nA4 : ∀ t ∈ c5T f 3, ∀ b ∈ c5A f 4, ¬ G.Adj t b := fun t ht b hb htb ↦
    not_twoK2 h2K2 htb ht0.2.1 (fun h ↦ hT3Y_e t ht h.symm) ht.2.2.2.1
      (fun h ↦ hA4_N b hb h.symm) hb.2.2.2.2
  have hT3N_nZN : ∀ t ∈ c5T f 3, ∀ z ∈ c5Z f, ¬ G.Adj t0 z → ¬ G.Adj t z :=
    fun t ht z hz hnz htz ↦
      not_twoK2 h2K2 htz ht0.2.1 (fun h ↦ hT3Y_e t ht h.symm) ht.2.2.2.1
        (fun h ↦ hnz h.symm) (hz 2)
  have hA3_nT2 : ∀ a ∈ c5A f 3, ∀ t ∈ c5T f 2, ¬ G.Adj a t := fun a ha t ht hat ↦
    not_ge4_of_mkC5 hNoW5 hNoF
      ha.1.symm ha.2.1 (f_adj_succ f 4) (f_adj_succ f 0) (f_adj_succ f 1)
      (f_nadj f (by decide)) (f_nadj f (by decide)) ha.2.2.2.1 ha.2.2.2.2 (f_nadj f (by decide))
      ht.1 hat.symm ht.2.1 ht.2.2.1
  have hA3_nT4 : ∀ a ∈ c5A f 3, ∀ t ∈ c5T f 4, ¬ G.Adj a t := fun a ha t ht hat ↦
    not_K4 hK4 hat (hA3N_e a ha).symm ha.1 (hT4_Y t ht).symm ht.2.2.1 ht0.2.1
  have hT2Y_nT4 : ∀ t2 ∈ c5T f 2, G.Adj t0 t2 → ∀ t4 ∈ c5T f 4, ¬ G.Adj t2 t4 :=
    fun t2 ht2 ht02 t4 ht4 h24 ↦
      not_K4 hK4 h24 ht02.symm ht2.1 (hT4_Y t4 ht4).symm ht4.2.2.1 ht0.2.1
  have hT0_nA1 : ∀ t ∈ c5T f 0, ∀ a ∈ c5A f 1, ¬ G.Adj t a := fun t ht a ha hta ↦
    not_ge4_of_mkC5 hNoW5 hNoF
      ha.1.symm ha.2.1 (f_adj_succ f 2) (f_adj_succ f 3) (f_adj_succ f 4)
      (f_nadj f (by decide)) (f_nadj f (by decide)) ha.2.2.2.1 ha.2.2.2.2 (f_nadj f (by decide))
      ht.1 hta ht.2.1 ht.2.2.1
  have hT0_nA4 : ∀ t ∈ c5T f 0, ∀ a ∈ c5A f 4, ¬ G.Adj t a := fun t ht a ha hta ↦
    not_ge4_of_mkC5 hNoW5 hNoF
      (f_adj_succ f 2) ha.1.symm ha.2.1 (f_adj_succ f 0) (f_adj_succ f 1)
      (fun h ↦ ha.2.2.2.2 h.symm) (f_nadj f (by decide)) (f_nadj f (by decide))
      (f_nadj f (by decide)) ha.2.2.2.1
      ht.2.1 ht.2.2.1 hta ht.1
  -- Key dichotomy: Z_Y ≠ ∅ → T_3 = ∅ ∨ T_4 = ∅
  have hZY_dich : (∃ z ∈ c5Z f, G.Adj t0 z) → c5T f 3 = ∅ ∨ c5T f 4 = ∅ := by
    rintro ⟨z, hz, ht0z⟩
    by_contra h; push Not at h
    obtain ⟨⟨t3, ht3⟩, ⟨t4, ht4⟩⟩ := h
    have hzt3 : G.Adj z t3 := by
      by_contra h'
      exact not_twoK2 h2K2 ht0z ht3.2.2.1 (hT3Y_e t3 ht3) ht0.2.2.2.2 h' (hz 1)
    have ht34 : G.Adj t3 t4 := c5T_adj_succ h2K2 f ht3 ht4
    exact not_ge4_of_mkC5 hNoW5 hNoF
      ht3.2.2.1 (f_adj_succ f 1) ht0.2.1.symm ht0z hzt3
      ht3.2.2.2.1 (fun h1 ↦ hT3Y_e t3 ht3 h1.symm)
      (fun h1 ↦ ht0.2.2.2.2 h1.symm) (fun h1 ↦ hz 1 h1.symm) (fun h1 ↦ hz 2 h1.symm)
      ht34.symm ht4.2.1 ht4.2.2.1 (hT4_Y t4 ht4).symm
  -- Coloring A: works whenever (∀ z ∈ c5Z f, ¬ G.Adj t0 z) ∨ c5T f 3 = ∅
  by_cases hColA : (∀ z ∈ c5Z f, ¬ G.Adj t0 z) ∨ c5T f 3 = ∅
  · let T4_nT1 : Set V := {t | t ∈ c5T f 4 ∧ ∀ t1 ∈ c5T f 1, ¬ G.Adj t t1}
    let T4_nT2 : Set V := {t | t ∈ c5T f 4 ∧ ∀ t2 ∈ c5T f 2, ¬ G.Adj t t2}
    let A4_nA2Y : Set V := {a | a ∈ c5A f 4 ∧ ∀ b ∈ c5A f 2, G.Adj t0 b → ¬ G.Adj a b}
    let A4_nA1 : Set V := {a | a ∈ c5A f 4 ∧ ∀ b ∈ c5A f 1, ¬ G.Adj a b}
    have hT4_split : ∀ t ∈ c5T f 4, t ∈ T4_nT1 ∨ t ∈ T4_nT2 := by
      intro t ht; by_contra h; push Not at h
      obtain ⟨t1, ht1, htt1⟩ : ∃ t1 ∈ c5T f 1, G.Adj t t1 := by
        by_contra h1; push Not at h1; exact h.1 ⟨ht, h1⟩
      obtain ⟨t2, ht2, htt2⟩ : ∃ t2 ∈ c5T f 2, G.Adj t t2 := by
        by_contra h1; push Not at h1; exact h.2 ⟨ht, h1⟩
      exact not_K4 hK4 htt1 htt2 ht.1 (c5T_adj_succ h2K2 f ht1 ht2) ht1.2.2.1 ht2.2.1
    have hA4_split : ∀ a ∈ c5A f 4, a ∈ A4_nA2Y ∨ a ∈ A4_nA1 := by
      intro a ha; by_contra h; push Not at h
      obtain ⟨a2, ha2, ht02, haa2⟩ : ∃ b ∈ c5A f 2, G.Adj t0 b ∧ G.Adj a b := by
        by_contra h1; push Not at h1; exact h.1 ⟨ha, h1⟩
      obtain ⟨a1, ha1, haa1⟩ : ∃ b ∈ c5A f 1, G.Adj a b := by
        by_contra h1; push Not at h1; exact h.2 ⟨ha, h1⟩
      have ha12 : G.Adj a1 a2 := by
        by_contra h12
        exact not_twoK2 h2K2 ha1.1 ha2.2.1 h12 ha1.2.2.2.1
          (fun h' ↦ ha2.2.2.2.2 h'.symm) (f_nadj f (by decide))
      exact not_ge4_of_mkC5 hNoW5 hNoF
        ha1.1.symm ha12 ha2.2.1 (f_adj_succ f 3) (f_adj_succ f 4)
        (fun h' ↦ ha2.2.2.2.2 h'.symm) (f_nadj f (by decide)) ha1.2.2.2.1 ha1.2.2.2.2
        ha2.2.2.2.1 ha.2.1 haa1 haa2 ha.1
    have hT3_nZ : ∀ t ∈ c5T f 3, ∀ z ∈ c5Z f, ¬ G.Adj t z := fun t ht z hz ↦ by
      rcases hColA with hZN | hT3e
      · exact hT3N_nZN t ht z hz (hZN z hz)
      · rw [hT3e] at ht; exact ht.elim
    let C0 : Set V := {v | v ∈ c5A f 0 ∨ v ∈ c5T f 1 ∨ v ∈ T4_nT1}
    let C1 : Set V := {v | v ∈ c5A f 2 ∨ v ∈ c5T f 3 ∨ v ∈ c5Z f ∨ v ∈ A4_nA2Y}
    let C2 : Set V := {v | v ∈ c5A f 3 ∨ v ∈ c5T f 2 ∨ v ∈ T4_nT2}
    let C3 : Set V := {v | v ∈ c5T f 0 ∨ v ∈ c5A f 1 ∨ v ∈ A4_nA1}
    refine colorable_four_of_cover (C0 := C0) (C1 := C1) (C2 := C2) (C3 := C3) ?_ ?_ ?_ ?_ ?_
    · intro v
      rcases c5_partition h2K2 f v with hvZ | ⟨i, hvA⟩ | ⟨i, hvT⟩ | ⟨i, hvF⟩ | hvU
      · exact .inr (.inl (.inr (.inr (.inl hvZ))))
      · rcases fin5_cases_rel 0 i with rfl | rfl | rfl | rfl | rfl
        · exact .inl (.inl hvA)
        · exact .inr (.inr (.inr (.inr (.inl hvA))))
        · exact .inr (.inl (.inl hvA))
        · exact .inr (.inr (.inl (.inl hvA)))
        · rcases hA4_split v hvA with h | h
          · exact .inr (.inl (.inr (.inr (.inr h))))
          · exact .inr (.inr (.inr (.inr (.inr h))))
      · rcases fin5_cases_rel 0 i with rfl | rfl | rfl | rfl | rfl
        · exact .inr (.inr (.inr (.inl hvT)))
        · exact .inl (.inr (.inl hvT))
        · exact .inr (.inr (.inl (.inr (.inl hvT))))
        · exact .inr (.inl (.inr (.inl hvT)))
        · rcases hT4_split v hvT with h | h
          · exact .inl (.inr (.inr h))
          · exact .inr (.inr (.inl (.inr (.inr h))))
      · rw [hNoF f i] at hvF; exact hvF.elim
      · exact (hU_e v hvU).elim
    · -- C0 independent
      rintro x (hx | hx | hx) y (hy | hy | hy) hne hxy
      · exact c5A_indep h2K2 f 0 hx hy hne hxy
      · exact hA0_nT1 x hx y hy hxy
      · exact hA0_nT4 x hx y hy.1 hxy
      · exact hA0_nT1 y hy x hx hxy.symm
      · exact c5T_indep hK4 f 1 hx hy hne hxy
      · exact hy.2 x hx hxy.symm
      · exact hA0_nT4 y hy x hx.1 hxy.symm
      · exact hx.2 y hy hxy
      · exact c5T_indep hK4 f 4 hx.1 hy.1 hne hxy
    · -- C1 independent
      rintro x (hx | hx | hx | hx) y (hy | hy | hy | hy) hne hxy
      · exact c5A_indep h2K2 f 2 hx hy hne hxy
      · by_cases ht0x : G.Adj t0 x
        · exact hA2Y_nT3N x hx ht0x y hy hxy
        · exact hA2N_nT3N x hx ht0x y hy hxy
      · exact c5Z_nadj_c5A h2K2 f hy hx hxy.symm
      · by_cases ht0x : G.Adj t0 x
        · exact hy.2 x hx ht0x hxy.symm
        · exact hA2N_nA4 x hx ht0x y hy.1 hxy
      · by_cases ht0y : G.Adj t0 y
        · exact hA2Y_nT3N y hy ht0y x hx hxy.symm
        · exact hA2N_nT3N y hy ht0y x hx hxy.symm
      · exact c5T_indep hK4 f 3 hx hy hne hxy
      · exact hT3_nZ x hx y hy hxy
      · exact hT3N_nA4 x hx y hy.1 hxy
      · exact c5Z_nadj_c5A h2K2 f hx hy hxy
      · exact hT3_nZ y hy x hx hxy.symm
      · exact c5Z_indep h2K2 f hx hy hne hxy
      · exact c5Z_nadj_c5A h2K2 f hx hy.1 hxy
      · by_cases ht0y : G.Adj t0 y
        · exact hx.2 y hy ht0y hxy
        · exact hA2N_nA4 y hy ht0y x hx.1 hxy.symm
      · exact hT3N_nA4 y hy x hx.1 hxy.symm
      · exact c5Z_nadj_c5A h2K2 f hy hx.1 hxy.symm
      · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
    · -- C2 independent
      rintro x (hx | hx | hx) y (hy | hy | hy) hne hxy
      · exact c5A_indep h2K2 f 3 hx hy hne hxy
      · exact hA3_nT2 x hx y hy hxy
      · exact hA3_nT4 x hx y hy.1 hxy
      · exact hA3_nT2 y hy x hx hxy.symm
      · exact c5T_indep hK4 f 2 hx hy hne hxy
      · exact hy.2 x hx hxy.symm
      · exact hA3_nT4 y hy x hx.1 hxy.symm
      · exact hx.2 y hy hxy
      · exact c5T_indep hK4 f 4 hx.1 hy.1 hne hxy
    · -- C3 independent
      rintro x (hx | hx | hx) y (hy | hy | hy) hne hxy
      · exact c5T_indep hK4 f 0 hx hy hne hxy
      · exact hT0_nA1 x hx y hy hxy
      · exact hT0_nA4 x hx y hy.1 hxy
      · exact hT0_nA1 y hy x hx hxy.symm
      · exact c5A_indep h2K2 f 1 hx hy hne hxy
      · exact hy.2 x hx hxy.symm
      · exact hT0_nA4 y hy x hx.1 hxy.symm
      · exact hx.2 y hy hxy
      · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
  · -- Coloring B: Z_Y ≠ ∅ and T_3 ≠ ∅, so T_4 = ∅ and A_2_N = ∅
    push Not at hColA
    obtain ⟨⟨z0, hz0, ht0z0⟩, hT3ne⟩ := hColA
    have hT4_e : c5T f 4 = ∅ :=
      (hZY_dich ⟨z0, hz0, ht0z0⟩).resolve_left (Set.ne_empty_iff_nonempty.mpr hT3ne)
    have hA2_Y : ∀ a ∈ c5A f 2, G.Adj t0 a := fun a ha ↦ by
      by_contra h
      exact not_twoK2 h2K2 ht0z0 ha.1 h ht0.2.2.2.2
        (c5Z_nadj_c5A h2K2 f hz0 ha) (hz0 1)
    have hT1_nA2 : ∀ t ∈ c5T f 1, ∀ a ∈ c5A f 2, ¬ G.Adj t a := fun t ht a ha hta ↦
      not_K4 hK4 hta (hT1_Y t ht).symm ht.2.1 (hA2_Y a ha).symm ha.2.1 ht0.2.2.1
    have hT2_nA1 : ∀ t ∈ c5T f 2, ∀ a ∈ c5A f 1, ¬ G.Adj t a := fun t ht a ha hta ↦
      not_ge4_of_mkC5 hNoW5 hNoF
        (f_adj_succ f 4) ha.1.symm ha.2.1 (f_adj_succ f 2) (f_adj_succ f 3)
        (fun h ↦ ha.2.2.2.2 h.symm) (f_nadj f (by decide)) (f_nadj f (by decide))
        (f_nadj f (by decide)) ha.2.2.2.1
        ht.2.1 ht.2.2.1 hta ht.1
    let A0_nA2 : Set V := {a | a ∈ c5A f 0 ∧ ∀ b ∈ c5A f 2, ¬ G.Adj a b}
    let A0_nA3 : Set V := {a | a ∈ c5A f 0 ∧ ∀ b ∈ c5A f 3, ¬ G.Adj a b}
    let T0_nT2 : Set V := {t | t ∈ c5T f 0 ∧ ∀ y ∈ c5T f 2, ¬ G.Adj t y}
    let T0_nT3 : Set V := {t | t ∈ c5T f 0 ∧ ∀ y ∈ c5T f 3, ¬ G.Adj t y}
    have hA0_split : ∀ a ∈ c5A f 0, a ∈ A0_nA2 ∨ a ∈ A0_nA3 := by
      intro a ha; by_contra h; push Not at h
      obtain ⟨a2, ha2, haa2⟩ : ∃ b ∈ c5A f 2, G.Adj a b := by
        by_contra h1; push Not at h1; exact h.1 ⟨ha, h1⟩
      obtain ⟨a3, ha3, haa3⟩ : ∃ b ∈ c5A f 3, G.Adj a b := by
        by_contra h1; push Not at h1; exact h.2 ⟨ha, h1⟩
      have ha23 : G.Adj a2 a3 := by
        by_contra h23
        exact not_twoK2 h2K2 ha2.1 ha3.2.1 h23 ha2.2.2.2.1
          (fun h' ↦ ha3.2.2.2.2 h'.symm) (f_nadj f (by decide))
      exact not_K4 hK4 (hA0_Y a ha) (hA2_Y a2 ha2) (hA3N_e a3 ha3) haa2 haa3 ha23
    have hT0_split : ∀ t ∈ c5T f 0, t ∈ T0_nT2 ∨ t ∈ T0_nT3 := by
      intro t ht; by_contra h; push Not at h
      obtain ⟨t2, ht2, htt2⟩ : ∃ y ∈ c5T f 2, G.Adj t y := by
        by_contra h1; push Not at h1; exact h.1 ⟨ht, h1⟩
      obtain ⟨t3, ht3, htt3⟩ : ∃ y ∈ c5T f 3, G.Adj t y := by
        by_contra h1; push Not at h1; exact h.2 ⟨ht, h1⟩
      exact not_K4 hK4 htt2 htt3 ht.1 (c5T_adj_succ h2K2 f ht2 ht3) ht2.2.2.1 ht3.2.1
    let C0 : Set V := {v | v ∈ c5T f 1 ∨ v ∈ A0_nA2 ∨ v ∈ c5A f 2}
    let C1 : Set V := {v | v ∈ c5T f 2 ∨ v ∈ T0_nT2 ∨ v ∈ c5A f 1}
    let C2 : Set V := {v | v ∈ c5A f 3 ∨ v ∈ A0_nA3 ∨ v ∈ c5Z f}
    let C3 : Set V := {v | v ∈ T0_nT3 ∨ v ∈ c5A f 4 ∨ v ∈ c5T f 3}
    refine colorable_four_of_cover (C0 := C0) (C1 := C1) (C2 := C2) (C3 := C3) ?_ ?_ ?_ ?_ ?_
    · intro v
      rcases c5_partition h2K2 f v with hvZ | ⟨i, hvA⟩ | ⟨i, hvT⟩ | ⟨i, hvF⟩ | hvU
      · exact .inr (.inr (.inl (.inr (.inr hvZ))))
      · rcases fin5_cases_rel 0 i with rfl | rfl | rfl | rfl | rfl
        · rcases hA0_split v hvA with h | h
          · exact .inl (.inr (.inl h))
          · exact .inr (.inr (.inl (.inr (.inl h))))
        · exact .inr (.inl (.inr (.inr hvA)))
        · exact .inl (.inr (.inr hvA))
        · exact .inr (.inr (.inl (.inl hvA)))
        · exact .inr (.inr (.inr (.inr (.inl hvA))))
      · rcases fin5_cases_rel 0 i with rfl | rfl | rfl | rfl | rfl
        · rcases hT0_split v hvT with h | h
          · exact .inr (.inl (.inr (.inl h)))
          · exact .inr (.inr (.inr (.inl h)))
        · exact .inl (.inl hvT)
        · exact .inr (.inl (.inl hvT))
        · exact .inr (.inr (.inr (.inr (.inr hvT))))
        · change v ∈ c5T f 4 at hvT; rw [hT4_e] at hvT; exact hvT.elim
      · rw [hNoF f i] at hvF; exact hvF.elim
      · exact (hU_e v hvU).elim
    · -- C0 independent
      rintro x (hx | hx | hx) y (hy | hy | hy) hne hxy
      · exact c5T_indep hK4 f 1 hx hy hne hxy
      · exact hA0_nT1 y hy.1 x hx hxy.symm
      · exact hT1_nA2 x hx y hy hxy
      · exact hA0_nT1 x hx.1 y hy hxy
      · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
      · exact hx.2 y hy hxy
      · exact hT1_nA2 y hy x hx hxy.symm
      · exact hy.2 x hx hxy.symm
      · exact c5A_indep h2K2 f 2 hx hy hne hxy
    · -- C1 independent
      rintro x (hx | hx | hx) y (hy | hy | hy) hne hxy
      · exact c5T_indep hK4 f 2 hx hy hne hxy
      · exact hy.2 x hx hxy.symm
      · exact hT2_nA1 x hx y hy hxy
      · exact hx.2 y hy hxy
      · exact c5T_indep hK4 f 0 hx.1 hy.1 hne hxy
      · exact hT0_nA1 x hx.1 y hy hxy
      · exact hT2_nA1 y hy x hx hxy.symm
      · exact hT0_nA1 y hy.1 x hx hxy.symm
      · exact c5A_indep h2K2 f 1 hx hy hne hxy
    · -- C2 independent
      rintro x (hx | hx | hx) y (hy | hy | hy) hne hxy
      · exact c5A_indep h2K2 f 3 hx hy hne hxy
      · exact hy.2 x hx hxy.symm
      · exact c5Z_nadj_c5A h2K2 f hy hx hxy.symm
      · exact hx.2 y hy hxy
      · exact c5A_indep h2K2 f 0 hx.1 hy.1 hne hxy
      · exact c5Z_nadj_c5A h2K2 f hy hx.1 hxy.symm
      · exact c5Z_nadj_c5A h2K2 f hx hy hxy
      · exact c5Z_nadj_c5A h2K2 f hx hy.1 hxy
      · exact c5Z_indep h2K2 f hx hy hne hxy
    · -- C3 independent
      rintro x (hx | hx | hx) y (hy | hy | hy) hne hxy
      · exact c5T_indep hK4 f 0 hx.1 hy.1 hne hxy
      · exact hT0_nA4 x hx.1 y hy hxy
      · exact hx.2 y hy hxy
      · exact hT0_nA4 y hy.1 x hx hxy.symm
      · exact c5A_indep h2K2 f 4 hx hy hne hxy
      · exact hT3N_nA4 y hy x hx hxy.symm
      · exact hy.2 x hx hxy.symm
      · exact hT3N_nA4 x hx y hy hxy
      · exact c5T_indep hK4 f 3 hx hy hne hxy

private lemma color_case_2c {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    (hNoW5 : ¬ ∃ (g : cycleGraph 5 ↪g G) (u : V), ∀ i : Fin 5, G.Adj u (g i))
    (hNoF : ∀ g : cycleGraph 5 ↪g G, ∀ i : Fin 5, c5F g i = ∅)
    {f : cycleGraph 5 ↪g G} {t0 : V} (ht0 : t0 ∈ c5T f 0) : G.Colorable 4 := by
  -- Incompatibilities between {T2_Y, A2_N} and {T3_Y, A3_N}
  have hT2Y_T3Y : ∀ x ∈ c5T f 2, G.Adj t0 x → ∀ y ∈ c5T f 3, G.Adj t0 y → False :=
    fun _ hx ht0x _ hy ht0y ↦
      not_K4 hK4 ht0x ht0y ht0.1 (c5T_adj_succ h2K2 f hx hy) hx.2.2.1 hy.2.1
  have hA2N_A3N : ∀ x ∈ c5A f 2, ¬ G.Adj t0 x → ∀ y ∈ c5A f 3, ¬ G.Adj t0 y → False :=
    fun x hx hnx y hy hny ↦ by
      by_cases hxy : G.Adj x y
      · exact not_twoK2 h2K2 hxy ht0.1 (fun h ↦ hnx h.symm) hx.2.2.2.2
          (fun h ↦ hny h.symm) hy.2.2.2.1
      · exact not_twoK2 h2K2 hx.1 hy.2.1 hxy hx.2.2.2.1 (fun h ↦ hy.2.2.2.2 h.symm)
          (f_nadj f (by decide))
  have hT2Y_A3N : ∀ x ∈ c5T f 2, G.Adj t0 x → ∀ y ∈ c5A f 3, ¬ G.Adj t0 y → False :=
    fun x hx ht0x y hy hny ↦ by
      by_cases hxy : G.Adj x y
      · exact not_ge4_of_mkC5 hNoW5 hNoF
          hy.1.symm hy.2.1 (f_adj_succ f 4) (f_adj_succ f 0) (f_adj_succ f 1)
          (f_nadj f (by decide)) (f_nadj f (by decide)) hy.2.2.2.1 hy.2.2.2.2 (f_nadj f (by decide))
          hx.1 hxy hx.2.1 hx.2.2.1
      · exact not_ge4_of_mkC5 hNoW5 hNoF
          (f_adj_succ f 4) ht0.1.symm ht0.2.1 hy.1.symm hy.2.1
          (fun h ↦ ht0.2.2.2.1 h.symm) (f_nadj f (by decide)) (f_nadj f (by decide))
          (fun h ↦ hy.2.2.2.1 h.symm) hny
          hx.2.1 hx.2.2.1 ht0x.symm hx.1
  have hT3Y_A2N : ∀ x ∈ c5T f 3, G.Adj t0 x → ∀ y ∈ c5A f 2, ¬ G.Adj t0 y → False :=
    fun x hx ht0x y hy hny ↦ by
      by_cases hxy : G.Adj x y
      · exact not_ge4_of_mkC5 hNoW5 hNoF
          (f_adj_succ f 0) hy.1.symm hy.2.1 (f_adj_succ f 3) (f_adj_succ f 4)
          (fun h ↦ hy.2.2.2.2 h.symm) (f_nadj f (by decide)) (f_nadj f (by decide))
          (f_nadj f (by decide)) hy.2.2.2.1
          hx.2.1 hx.2.2.1 hxy hx.1
      · exact not_ge4_of_mkC5 hNoW5 hNoF
          ht0.2.2.1.symm ht0.1 (f_adj_succ f 0) hy.1.symm hy.2.1
          (f_nadj f (by decide)) (f_nadj f (by decide)) ht0.2.2.2.2 hny
          (fun h ↦ hy.2.2.2.2 h.symm)
          hx.1 ht0x.symm hx.2.1 hx.2.2.1
  by_cases hside : (∀ x ∈ c5T f 3, ¬ G.Adj t0 x) ∧ (∀ x ∈ c5A f 3, G.Adj t0 x)
  · exact color_case_2c_norm h2K2 hK4 hNoW5 hNoF ht0 hside.1 hside.2
  · -- Reflect via refl5 so 2 ↔ 3
    have hside2 : (∀ x ∈ c5T f 2, ¬ G.Adj t0 x) ∧ (∀ x ∈ c5A f 2, G.Adj t0 x) := by
      push Not at hside
      refine ⟨fun x hx ht0x ↦ ?_, fun x hx ↦ ?_⟩
      · by_cases h3 : ∃ y ∈ c5T f 3, G.Adj t0 y
        · obtain ⟨y, hy, ht0y⟩ := h3; exact hT2Y_T3Y x hx ht0x y hy ht0y
        · push Not at h3
          obtain ⟨y, hy, hny⟩ := hside h3
          exact hT2Y_A3N x hx ht0x y hy hny
      · by_contra hnx
        by_cases h3 : ∃ y ∈ c5T f 3, G.Adj t0 y
        · obtain ⟨y, hy, ht0y⟩ := h3; exact hT3Y_A2N y hy ht0y x hx hnx
        · push Not at h3
          obtain ⟨y, hy, hny⟩ := hside h3
          exact hA2N_A3N x hx hnx y hy hny
    refine color_case_2c_norm (f := refl5 f) h2K2 hK4 hNoW5 hNoF
      (by rw [c5T_refl5, neg_zero]; exact ht0)
      (fun x hx ↦ by rw [c5T_refl5] at hx; exact hside2.1 x hx)
      (fun x hx ↦ hside2.2 x ⟨hx.2.1, hx.1, hx.2.2.1, hx.2.2.2.2, hx.2.2.2.1⟩)

/-! ### Case 2d: `(W_5, C_5 + F, C_5 + T)`-Free -/

private lemma color_case_2d {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    (hNoW5 : ¬ ∃ (g : cycleGraph 5 ↪g G) (u : V), ∀ i : Fin 5, G.Adj u (g i))
    (hNoF : ∀ g : cycleGraph 5 ↪g G, ∀ i : Fin 5, c5F g i = ∅)
    (hNoT : ∀ g : cycleGraph 5 ↪g G, ∀ i : Fin 5, c5T g i = ∅)
    (f : cycleGraph 5 ↪g G) : G.Colorable 4 := by
  have hU_e : ∀ x, x ∉ c5U f := fun x hx ↦ hNoW5 ⟨f, x, hx⟩
  let A4_nA1 : Set V := {x | x ∈ c5A f 4 ∧ ∀ a ∈ c5A f 1, ¬ G.Adj x a}
  let A4_yA1 : Set V := {x | x ∈ c5A f 4 ∧ ∃ a ∈ c5A f 1, G.Adj x a}
  let A2_yX4 : Set V := {a | a ∈ c5A f 2 ∧ ∃ x ∈ A4_yA1, G.Adj x a}
  let A2_nX4 : Set V := {a | a ∈ c5A f 2 ∧ ∀ x ∈ A4_yA1, ¬ G.Adj x a}
  have hA0_nA2y : ∀ a0 ∈ c5A f 0, ∀ a2 ∈ A2_yX4, ¬ G.Adj a0 a2 := by
    intro a0 ha0 a2 ha2 h02
    obtain ⟨x4, ⟨hx4, a1, ha1, h41⟩, h42⟩ := ha2.2
    have h12 : G.Adj a1 a2 := by
      by_contra h
      exact not_twoK2 h2K2 ha1.1 ha2.1.2.1 h ha1.2.2.2.1
        (fun h' ↦ ha2.1.2.2.2.2 h'.symm) (f_nadj f (by decide))
    have h04 : G.Adj a0 x4 := by
      by_contra h
      exact not_twoK2 h2K2 ha0.2.1 hx4.1 h ha0.2.2.2.2
        (fun h' ↦ hx4.2.2.2.1 h'.symm) (f_nadj f (by decide))
    have h01 : G.Adj a0 a1 := by
      by_contra h
      exact not_twoK2 h2K2 ha1.2.1 ha0.1 (fun h' ↦ h h'.symm) ha1.2.2.2.2
        (fun h' ↦ ha0.2.2.2.1 h'.symm) (f_nadj f (by decide))
    exact not_K4 hK4 h01 h02 h04 h12 h41.symm h42.symm
  let C0 : Set V := {v | v ∈ c5A f 0 ∨ v ∈ A2_yX4 ∨ v ∈ c5Z f}
  let C1 : Set V := {v | v ∈ c5A f 1 ∨ v ∈ A4_nA1}
  let C2 : Set V := {v | v ∈ A2_nX4 ∨ v ∈ A4_yA1}
  let C3 : Set V := c5A f 3
  refine colorable_four_of_cover (C0 := C0) (C1 := C1) (C2 := C2) (C3 := C3) ?_ ?_ ?_ ?_
    (c5A_indep h2K2 f 3)
  · intro v
    rcases c5_partition h2K2 f v with hvZ | ⟨i, hvA⟩ | ⟨i, hvT⟩ | ⟨i, hvF⟩ | hvU
    · exact .inl (.inr (.inr hvZ))
    · rcases fin5_cases_rel 0 i with rfl | rfl | rfl | rfl | rfl
      · exact .inl (.inl hvA)
      · exact .inr (.inl (.inl hvA))
      · by_cases h : ∃ x ∈ A4_yA1, G.Adj x v
        · exact .inl (.inr (.inl ⟨hvA, h⟩))
        · push Not at h; exact .inr (.inr (.inl (.inl ⟨hvA, h⟩)))
      · exact .inr (.inr (.inr hvA))
      · by_cases h : ∃ a ∈ c5A f 1, G.Adj v a
        · exact .inr (.inr (.inl (.inr ⟨hvA, h⟩)))
        · push Not at h; exact .inr (.inl (.inr ⟨hvA, h⟩))
    · rw [hNoT f i] at hvT; exact hvT.elim
    · rw [hNoF f i] at hvF; exact hvF.elim
    · exact (hU_e v hvU).elim
  · rintro x (hx | hx | hx) y (hy | hy | hy) hne hxy
    · exact c5A_indep h2K2 f 0 hx hy hne hxy
    · exact hA0_nA2y x hx y hy hxy
    · exact c5Z_nadj_c5A h2K2 f hy hx hxy.symm
    · exact hA0_nA2y y hy x hx hxy.symm
    · exact c5A_indep h2K2 f 2 hx.1 hy.1 hne hxy
    · exact c5Z_nadj_c5A h2K2 f hy hx.1 hxy.symm
    · exact c5Z_nadj_c5A h2K2 f hx hy hxy
    · exact c5Z_nadj_c5A h2K2 f hx hy.1 hxy
    · exact c5Z_indep h2K2 f hx hy hne hxy
  · rintro x (hx | hx) y (hy | hy) hne hxy
    · exact c5A_indep h2K2 f 1 hx hy hne hxy
    · exact hy.2 x hx hxy.symm
    · exact hx.2 y hy hxy
    · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy
  · rintro x (hx | hx) y (hy | hy) hne hxy
    · exact c5A_indep h2K2 f 2 hx.1 hy.1 hne hxy
    · exact hx.2 y hy hxy.symm
    · exact hy.2 x hx hxy
    · exact c5A_indep h2K2 f 4 hx.1 hy.1 hne hxy

end CycleFiveHelpers

/-- Every `(2K_2, K_4)`-free simple graph containing an induced `5`-cycle `C_5` and no induced
`5`-wheel `W_5` is `4`-colorable (Gaspers–Huang 2019, Cases 2b–2d). -/
theorem colorable_four_of_twoK2Graph_free_of_cliqueFree_four_of_exists_cycleFive_of_not_wheelFive
    {V : Type*} {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    (hC5 : Nonempty (cycleGraph 5 ↪g G))
    (hNoW5 : ¬ ∃ (f : cycleGraph 5 ↪g G) (u : V), ∀ i : Fin 5, G.Adj u (f i)) :
    G.Colorable 4 := by
  by_cases hF : ∃ (g : cycleGraph 5 ↪g G) (i : Fin 5), (c5F g i).Nonempty
  · obtain ⟨g, i, x, hx⟩ := hF
    obtain ⟨k, hF234⟩ := exists_rot_c5F_subset h2K2 hK4 g
    let g' := rot5 k g
    have hF01 : (c5F g' 0).Nonempty ∨ (c5F g' 1).Nonempty := by
      have hx' : x ∈ c5F g' (i - k) := by
        rw [c5F_rot5]; have heq : i - k + k = i := (by fin_cases i <;> fin_cases k <;> decide)
        rwa [heq]
      rcases fin5_cases_rel 0 (i - k) with h | h | h | h | h
      · exact .inl ⟨x, by simpa [h] using hx'⟩
      · exact .inr ⟨x, by simpa [h] using hx'⟩
      · rw [h, hF234 (0 + 2) (by decide) (by decide)] at hx'; exact hx'.elim
      · rw [h, hF234 (0 - 2) (by decide) (by decide)] at hx'; exact hx'.elim
      · rw [h, hF234 (0 - 1) (by decide) (by decide)] at hx'; exact hx'.elim
    rcases hF01 with ⟨f0, hf0⟩ | ⟨f1, hf1⟩
    · exact color_case_2b h2K2 hK4 hNoW5 hF234 hf0
    · by_cases hF0 : (c5F g' 0).Nonempty
      · exact color_case_2b h2K2 hK4 hNoW5 hF234 hF0.choose_spec
      · rw [Set.not_nonempty_iff_eq_empty] at hF0
        refine color_case_2b (f := rot5 1 g') h2K2 hK4 hNoW5 ?_ (by rw [c5F_rot5]; simpa using hf1)
        intro j hj0 hj1; rw [c5F_rot5]
        rcases fin5_cases_rel 0 j with rfl | rfl | rfl | rfl | rfl
        · exact (hj0 rfl).elim
        · exact (hj1 rfl).elim
        · exact hF234 (0 + 2 + 1) (by decide) (by decide)
        · exact hF234 (0 - 2 + 1) (by decide) (by decide)
        · exact hF0
  · push Not at hF
    by_cases hT : ∃ (g : cycleGraph 5 ↪g G) (i : Fin 5), (c5T g i).Nonempty
    · obtain ⟨g, i, t, ht⟩ := hT
      exact color_case_2c (f := rot5 i g) h2K2 hK4 hNoW5 hF
        (by rw [c5T_rot5, zero_add]; exact ht)
    · push Not at hT
      obtain ⟨f⟩ := hC5
      exact color_case_2d h2K2 hK4 hNoW5 hF hT f

end PaperLib.SimpleGraph
