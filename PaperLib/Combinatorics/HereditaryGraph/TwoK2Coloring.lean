module

public import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
public import PaperLib.Combinatorics.SimpleGraph.VertexCritical

import PaperLib.Combinatorics.SimpleGraph.Mycielski.Coloring
import PaperLib.Combinatorics.SimpleGraph.OddGirth
import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
import PaperLib.Combinatorics.SimpleGraph.TwoK2Coloring.C5Base
import PaperLib.Combinatorics.SimpleGraph.TwoK2Coloring.Cycle
import PaperLib.Combinatorics.SimpleGraph.TwoK2Coloring.Wheel
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph

/-!
# Colorability of $(2K_2, K_4)$-Free Graphs (Gaspers–Huang Theorem)

This module develops base cases and sharpness witnesses (under standard Lean axioms) together with
a full proof of the **Gaspers–Huang theorem** (2019) on Mathlib `SimpleGraph` carriers as a
consequence of the Strong Perfect Graph Theorem (`SimpleGraph.IsBerge.isPerfect_of_finite`), all
under standard Lean axioms:

1. **Base cases and sharpness witnesses (under standard Lean axioms)**:
   - `SimpleGraph.colorable_three_of_twoK2Graph_free_of_cliqueFree_three`: every
     `(2K_2, K_3)`-free graph is `3`-colorable (proved directly via `(2K_2, K_3, C_5)`-free
     bipartiteness in the absence of `C_5` and non-neighbor bipartiteness around a `C_5`,
     strictly under standard Lean axioms).
   - `SimpleGraph.not_colorable_three_compl_cycleGraph_seven`: `(cycleGraph 7)ᶜ` is
     `(2K_2, K_4)`-free yet not `3`-colorable, proving tightness of `4` under standard Lean
     axioms.
   - `SimpleGraph.not_colorable_four_top_fin_five`: `⊤ : SimpleGraph (Fin 5)` is `2K_2`-free yet
     not `4`-colorable, proving sharpness of the `CliqueFree 4` hypothesis.
   - `SimpleGraph.not_colorable_four_mycielski_cycleGraph_five`: applying two Mycielski
     iterations to `cycleGraph 5` yields a finite `K_3`-free (hence `K_4`-free) graph that is not
     `4`-colorable, proving sharpness of the `2K_2`-freeness hypothesis.
2. **Gaspers–Huang theorem and corollaries (from SPGT)**:
   - `SimpleGraph.colorable_four_of_twoK2Graph_free_of_cliqueFree_four`: every finite
     `(2K_2, K_4)`-free simple graph is `4`-colorable (Gaspers–Huang, *SIAM J. Discrete Math.*
     **33**(2) (2019), 1095–1120). Proved by combining:
     - Case 1a (`C_5`-free, `C_7ᶜ`-free): Berge graph, hence `3`-colorable by SPGT;
     - Case 1b (`C_5`-free containing `C_7ᶜ`): explicit `4`-coloring of the `C_7ᶜ` blow-up;
     - Case 2a (containing `W_5`): `TwoK2Coloring.Wheel`;
     - Cases 2b–2d (containing `C_5`, `W_5`-free): `TwoK2Coloring.Cycle`.
   - `SimpleGraph.chromaticNumber_le_four_of_twoK2Graph_free_of_cliqueFree_four`,
     `SimpleGraph.colorable_four_of_twoK2Graph_free_of_cliqueNum_le_three`.

## Main declarations

- `SimpleGraph.colorable_three_of_twoK2Graph_free_of_cliqueFree_three`
- `SimpleGraph.not_colorable_three_compl_cycleGraph_seven`
- `SimpleGraph.not_colorable_four_top_fin_five`
- `SimpleGraph.not_colorable_four_mycielski_cycleGraph_five`
- `SimpleGraph.colorable_four_of_twoK2Graph_free_of_cliqueFree_four`
- `SimpleGraph.chromaticNumber_le_four_of_twoK2Graph_free_of_cliqueFree_four`,
  `SimpleGraph.colorable_four_of_twoK2Graph_free_of_cliqueNum_le_three`

## References

* Shenwei Huang, Yiao Ju, T. Karthick, *Coloring ($P_5$, kite)-free graphs*, arXiv:2204.08631
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Base Case and Sharpness Witnesses (under standard Lean axioms) -/

section BaseAndSharpness

variable {V : Type*}

private def cycleGraph_five_embedding_of_chordless_five {G : SimpleGraph V}
    {v₀ v₁ v₂ v₃ v₄ : V} (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃) (hn13 : ¬ G.Adj v₁ v₃)
    (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) :
    cycleGraph 5 ↪g G :=
  let f : Fin 5 → V := ![v₀, v₁, v₂, v₃, v₄]
  { toFun := f
    inj' := by
      have h02 : v₀ ≠ v₂ := fun h ↦ hn03 (h ▸ h23)
      have h03 : v₀ ≠ v₃ := fun h ↦ hn02 (h ▸ h23.symm)
      have h13 : v₁ ≠ v₃ := fun h ↦ hn14 (h ▸ h34)
      have h14 : v₁ ≠ v₄ := fun h ↦ hn13 (h ▸ h34.symm)
      have h24 : v₂ ≠ v₄ := fun h ↦ hn02 (h ▸ h40.symm)
      rintro i j heq
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd heq (by
            dsimp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            first
            | exact h01.ne | exact h01.ne.symm | exact h12.ne | exact h12.ne.symm
            | exact h23.ne | exact h23.ne.symm | exact h34.ne | exact h34.ne.symm
            | exact h40.ne | exact h40.ne.symm | exact h02 | exact h02.symm
            | exact h03 | exact h03.symm | exact h13 | exact h13.symm
            | exact h14 | exact h14.symm | exact h24 | exact h24.symm)
    map_rel_iff' {i j} := by
      have h10 := h01.symm; have h21 := h12.symm; have h32 := h23.symm
      have h43 := h34.symm; have h04 := h40.symm
      have hn20 : ¬ G.Adj v₂ v₀ := fun h ↦ hn02 h.symm
      have hn30 : ¬ G.Adj v₃ v₀ := fun h ↦ hn03 h.symm
      have hn31 : ¬ G.Adj v₃ v₁ := fun h ↦ hn13 h.symm
      have hn41 : ¬ G.Adj v₄ v₁ := fun h ↦ hn14 h.symm
      have hn42 : ¬ G.Adj v₄ v₂ := fun h ↦ hn24 h.symm
      by_cases hij : i = j
      · subst hij; exact iff_of_false (G.loopless.irrefl _) ((cycleGraph 5).loopless.irrefl _)
      · fin_cases i <;> fin_cases j
        all_goals
          first
          | exact absurd rfl hij
          | exact iff_of_true h01 (by decide)
          | exact iff_of_true h10 (by decide)
          | exact iff_of_true h12 (by decide)
          | exact iff_of_true h21 (by decide)
          | exact iff_of_true h23 (by decide)
          | exact iff_of_true h32 (by decide)
          | exact iff_of_true h34 (by decide)
          | exact iff_of_true h43 (by decide)
          | exact iff_of_true h40 (by decide)
          | exact iff_of_true h04 (by decide)
          | exact iff_of_false hn02 (by decide)
          | exact iff_of_false hn20 (by decide)
          | exact iff_of_false hn03 (by decide)
          | exact iff_of_false hn30 (by decide)
          | exact iff_of_false hn13 (by decide)
          | exact iff_of_false hn31 (by decide)
          | exact iff_of_false hn14 (by decide)
          | exact iff_of_false hn41 (by decide)
          | exact iff_of_false hn24 (by decide)
          | exact iff_of_false hn42 (by decide) }

private lemma isBipartite_of_twoK2_free_of_cliqueFree_three_of_c5_free {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3 : G.CliqueFree 3)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) :
    G.IsBipartite := by
  classical
  rw [isBipartite_iff_not_exists_odd_isCycle]
  rintro ⟨u, c, hc, hodd⟩
  suffices hmin : ∀ m : ℕ,
      (∃ (x : V) (w : G.Walk x x), w.IsCycle ∧ Odd w.length ∧ w.length = m) → False from
    hmin c.length ⟨u, c, hc, hodd, rfl⟩
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rintro ⟨x, w, hw, hwodd, rfl⟩
    have h3 : 3 ≤ w.length := hw.three_le_length
    have not_tri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c := by
      intro a b c hab hbc hac
      refine hK3 {a, b, c} ⟨?_, by
        rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne]),
          Finset.card_pair hbc.ne]⟩
      intro p hp q hq hpq
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact absurd rfl hpq
      · exact hab
      · exact hac
      · exact hab.symm
      · exact absurd rfl hpq
      · exact hbc
      · exact hac.symm
      · exact hbc.symm
      · exact absurd rfl hpq
    have hne3 : w.length ≠ 3 := by
      intro hlen
      have ha01 : G.Adj (w.getVert 0) (w.getVert 1) := Walk.adj_getVert_succ w (by omega)
      have ha12 : G.Adj (w.getVert 1) (w.getVert 2) := Walk.adj_getVert_succ w (by omega)
      have ha20 : G.Adj (w.getVert 2) (w.getVert 0) := by
        have h := Walk.adj_getVert_succ w (i := 2) (by omega)
        have h3' : w.getVert (2 + 1) = w.getVert 0 := by
          rw [show (2 + 1 : ℕ) = w.length by omega, Walk.getVert_length, Walk.getVert_zero]
        rwa [h3'] at h
      exact not_tri _ _ _ ha01 ha12 ha20.symm
    have hge5 : 5 ≤ w.length := by
      rcases hwodd with ⟨k, hk⟩
      omega
    have hnochord : ∀ i j : ℕ, i + 1 < j → j < w.length → ¬ (i = 0 ∧ j = w.length - 1) →
        ¬ G.Adj (w.getVert i) (w.getVert j) := by
      intro i j hij hjl hwrap hadj
      have subwalk : ∀ a b : ℕ, a ≤ b → b ≤ w.length →
          ∃ p : G.Walk (w.getVert a) (w.getVert b), p.length = b - a := by
        intro a b hab hb
        induction b, hab using Nat.le_induction with
        | base => exact ⟨.nil, by simp⟩
        | succ b' hle ihb =>
          obtain ⟨q, hq⟩ := ihb (by omega)
          exact ⟨q.concat (Walk.adj_getVert_succ w (by omega)), by simp [hq]; omega⟩
      obtain ⟨q₁, hq₁⟩ := subwalk i j (by omega) (by omega)
      obtain ⟨q₂, hq₂⟩ := subwalk 0 i (by omega) (by omega)
      obtain ⟨q₃, hq₃⟩ := subwalk j w.length (by omega) le_rfl
      let q₂' : G.Walk x (w.getVert i) := q₂.copy (Walk.getVert_zero w) rfl
      let q₃' : G.Walk (w.getVert j) x := q₃.copy rfl (Walk.getVert_length w)
      let c₁ : G.Walk (w.getVert i) (w.getVert i) := q₁.concat hadj.symm
      let c₂ : G.Walk (w.getVert j) (w.getVert j) := (q₃'.append q₂').concat hadj
      have hc₁_len : c₁.length = j - i + 1 := by simp [c₁, hq₁]
      have hq₃_len : q₃'.length = w.length - j := by simp [q₃', hq₃]
      have hq₂_len : q₂'.length = i := by simp [q₂', hq₂]
      have hc₂_len : c₂.length = w.length - j + i + 1 := by
        simp only [c₂, Walk.length_concat, Walk.length_append, hq₃_len, hq₂_len]
      have hlt₁ : c₁.length < w.length := by omega
      have hlt₂ : c₂.length < w.length := by omega
      have hsum : c₁.length + c₂.length = w.length + 2 := by omega
      have hodd_or : Odd c₁.length ∨ Odd c₂.length := by
        by_contra! hneven
        have hev := hneven.1.add hneven.2
        rw [hsum] at hev
        have hevw : Even w.length := by rcases hev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
        exact Nat.not_even_iff_odd.mpr hwodd hevw
      rcases hodd_or with hc₁odd | hc₂odd
      · obtain ⟨v', cyc, hcyc, hcodd, hcle, _⟩ := c₁.exists_isCycle_odd_length_le hc₁odd
        exact ih cyc.length (by omega) ⟨v', cyc, hcyc, hcodd, rfl⟩
      · obtain ⟨v', cyc, hcyc, hcodd, hcle, _⟩ := c₂.exists_isCycle_odd_length_le hc₂odd
        exact ih cyc.length (by omega) ⟨v', cyc, hcyc, hcodd, rfl⟩
    have h01 : G.Adj (w.getVert 0) (w.getVert 1) := Walk.adj_getVert_succ w (by omega)
    have h12 : G.Adj (w.getVert 1) (w.getVert 2) := Walk.adj_getVert_succ w (by omega)
    have h23 : G.Adj (w.getVert 2) (w.getVert 3) := Walk.adj_getVert_succ w (by omega)
    have h34 : G.Adj (w.getVert 3) (w.getVert 4) := Walk.adj_getVert_succ w (by omega)
    rcases eq_or_lt_of_le hge5 with hlen5 | hge6
    · have h40 : G.Adj (w.getVert 4) (w.getVert 0) := by
        have h := Walk.adj_getVert_succ w (i := 4) (by omega)
        have h5 : w.getVert (4 + 1) = w.getVert 0 := by
          rw [show (4 + 1 : ℕ) = w.length by omega, Walk.getVert_length, Walk.getVert_zero]
        rwa [h5] at h
      have hn02 := hnochord 0 2 (by omega) (by omega) (by omega)
      have hn03 := hnochord 0 3 (by omega) (by omega) (by omega)
      have hn13 := hnochord 1 3 (by omega) (by omega) (by omega)
      have hn14 := hnochord 1 4 (by omega) (by omega) (by omega)
      have hn24 := hnochord 2 4 (by omega) (by omega) (by omega)
      exact (isInducedSubgraphFree_iff _ _).mp hC5 |>.false
        (cycleGraph_five_embedding_of_chordless_five
          h01 h12 h23 h34 h40 hn02 hn03 hn13 hn14 hn24)
    · have hge7 : 7 ≤ w.length := by rcases hwodd with ⟨k, hk⟩; omega
      have hn03 := hnochord 0 3 (by omega) (by omega) (by omega)
      have hn04 := hnochord 0 4 (by omega) (by omega) (by omega)
      have hn13 := hnochord 1 3 (by omega) (by omega) (by omega)
      have hn14 := hnochord 1 4 (by omega) (by omega) (by omega)
      exact (isInducedSubgraphFree_iff _ _).mp h2K2 |>.false
        (twoK2GraphEmbedding h01 h34 hn03 hn04 hn13 hn14)

/-- Base case (under standard Lean axioms): every `(2K_2, K_3)`-free simple graph (even
infinite) is `3`-colorable. -/
theorem colorable_three_of_twoK2Graph_free_of_cliqueFree_three {V : Type*}
    {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK3 : G.CliqueFree 3) :
    G.Colorable 3 := by
  classical
  by_cases hC5 : G.IsInducedSubgraphFree (cycleGraph 5)
  · exact ((isBipartite_of_twoK2_free_of_cliqueFree_three_of_c5_free h2K2 hK3 hC5).mono
      (by decide))
  · rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at hC5
    obtain ⟨f⟩ := hC5
    have hK3_not : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c := by
      intro a b c hab hbc hac
      refine hK3 {a, b, c} ⟨?_, by
        rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne]),
          Finset.card_pair hbc.ne]⟩
      intro p hp q hq hpq
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact absurd rfl hpq
      · exact hab
      · exact hac
      · exact hab.symm
      · exact absurd rfl hpq
      · exact hbc
      · exact hac.symm
      · exact hbc.symm
      · exact absurd rfl hpq
    let Z : Set V := {u | ∀ i : Fin 5, ¬ G.Adj u (f i)}
    let A : Fin 5 → Set V := fun i ↦
      {u | G.Adj u (f (i - 1)) ∧ G.Adj u (f (i + 1)) ∧
        ¬ G.Adj u (f i) ∧ ¬ G.Adj u (f (i + 2)) ∧ ¬ G.Adj u (f (i - 2))}
    have hcycle_adj : ∀ i : Fin 5, G.Adj (f i) (f (i + 1)) := fun i ↦
      f.map_rel_iff.mpr (by fin_cases i <;> decide)
    have hcycle_nadj : ∀ i j : Fin 5, ¬ (cycleGraph 5).Adj i j → ¬ G.Adj (f i) (f j) :=
      fun i j hna hadj ↦ hna (f.map_rel_iff.mp hadj)
    have hpart : ∀ u : V, u ∈ Z ∨ ∃ i : Fin 5, u ∈ A i := by
      intro u
      by_cases hz : u ∈ Z
      · exact .inl hz
      · right
        simp only [Z, Set.mem_ofPred_eq, not_forall, not_not] at hz
        obtain ⟨k, huk⟩ := hz
        have hadj_other : ∃ j : Fin 5, j ≠ k ∧ G.Adj u (f j) := by
          by_contra! honly
          have hm1 : (cycleGraph 5).Adj (k + 2) (k - 2) := by fin_cases k <;> decide
          have hna1 : ¬ G.Adj u (f (k + 2)) := honly (k + 2) (by fin_cases k <;> decide)
          have hna2 : ¬ G.Adj u (f (k - 2)) := honly (k - 2) (by fin_cases k <;> decide)
          have hna3 : ¬ G.Adj (f k) (f (k + 2)) :=
            hcycle_nadj k (k + 2) (by fin_cases k <;> decide)
          have hna4 : ¬ G.Adj (f k) (f (k - 2)) :=
            hcycle_nadj k (k - 2) (by fin_cases k <;> decide)
          exact (isInducedSubgraphFree_iff _ _).mp h2K2 |>.false
            (twoK2GraphEmbedding huk (f.map_rel_iff.mpr hm1) hna1 hna2 hna3 hna4)
        obtain ⟨j, hjk, huj⟩ := hadj_other
        have hnk1 : ¬ G.Adj (f k) (f j) := fun h ↦ hK3_not u (f k) (f j) huk h huj
        have hm : ∀ a b : Fin 5, a ≠ b → ¬ (cycleGraph 5).Adj a b →
            ∃ i : Fin 5, (a = i - 1 ∧ b = i + 1) ∨ (b = i - 1 ∧ a = i + 1) := by decide
        obtain ⟨i, hpair⟩ := hm k j hjk.symm fun h ↦ hnk1 (f.map_rel_iff.mpr h)
        have hum1 : G.Adj u (f (i - 1)) := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hup1 : G.Adj u (f (i + 1)) := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        refine ⟨i, hum1, hup1, ?_, ?_, ?_⟩
        · intro h
          have hadj : G.Adj (f (i - 1)) (f i) := by
            have := hcycle_adj (i - 1)
            rwa [sub_add_cancel] at this
          exact hK3_not u (f (i - 1)) (f i) hum1 hadj h
        · intro h
          have hadj := hcycle_adj (i + 1)
          have hadj' : G.Adj (f (i + 1)) (f (i + 2)) := by
            have heq : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
            rwa [heq] at hadj
          exact hK3_not u (f (i + 1)) (f (i + 2)) hup1 hadj' h
        · intro h
          have hadj : G.Adj (f (i - 2)) (f (i - 1)) := by
            have := hcycle_adj (i - 2)
            have heq : i - 2 + 1 = i - 1 := by fin_cases i <;> decide
            rwa [heq] at this
          exact hK3_not u (f (i - 2)) (f (i - 1)) h hadj hum1
    have hZ_iso : ∀ u ∈ Z, ∀ w : V, ¬ G.Adj u w := by
      intro u hu w huw
      rcases hpart w with hwZ | ⟨i, hwA⟩
      · have hna : ∀ a b : Fin 5, a = 0 → b = 1 →
            ¬ G.Adj u (f a) ∧ ¬ G.Adj u (f b) ∧ ¬ G.Adj w (f a) ∧ ¬ G.Adj w (f b) := by
          rintro a b rfl rfl
          exact ⟨hu 0, hu 1, hwZ 0, hwZ 1⟩
        obtain ⟨h1, h2, h3, h4⟩ := hna 0 1 rfl rfl
        exact (isInducedSubgraphFree_iff _ _).mp h2K2 |>.false
          (twoK2GraphEmbedding huw (hcycle_adj 0) h1 h2 h3 h4)
      · have hadj23 : G.Adj (f (i + 2)) (f (i - 2)) := by
          have h := hcycle_adj (i + 2)
          have heq : i + 2 + 1 = i - 2 := by fin_cases i <;> decide
          rwa [heq] at h
        exact (isInducedSubgraphFree_iff _ _).mp h2K2 |>.false
          (twoK2GraphEmbedding huw hadj23 (hu (i + 2)) (hu (i - 2))
            hwA.2.2.2.1 hwA.2.2.2.2)
    have hA_indep : ∀ i : Fin 5, G.IsIndepSet (A i) := fun i x hx y hy _ hxy ↦
      hK3_not x y (f (i - 1)) hxy hy.1 hx.1
    have hA_anti : ∀ i : Fin 5, G.IsAntiCompleteBetween (A i) (A (i + 2)) := by
      intro i x hx y hy hxy
      have hy' : G.Adj y (f (i + 1)) := by
        have h := hy.1
        have heq : i + 2 - 1 = i + 1 := by fin_cases i <;> decide
        rwa [heq] at h
      exact hK3_not x y (f (i + 1)) hxy hy' hx.2.1
    let C0 : Set V := A 0 ∪ A 2 ∪ Z
    let C1 : Set V := A 1 ∪ A 3
    let C2 : Set V := A 4
    have hC0 : G.IsIndepSet C0 := by
      rintro x (hx | hxZ) y (hy | hyZ) hne hadj
      · rcases hx with hx0 | hx2 <;> rcases hy with hy0 | hy2
        · exact hA_indep 0 hx0 hy0 hne hadj
        · exact hA_anti 0 hx0 hy2 hadj
        · exact hA_anti 0 hy0 hx2 hadj.symm
        · exact hA_indep 2 hx2 hy2 hne hadj
      · exact hZ_iso y hyZ x hadj.symm
      · exact hZ_iso x hxZ y hadj
      · exact hZ_iso x hxZ y hadj
    have hC1 : G.IsIndepSet C1 := by
      rintro x (hx1 | hx3) y (hy1 | hy3) hne hadj
      · exact hA_indep 1 hx1 hy1 hne hadj
      · exact hA_anti 1 hx1 hy3 hadj
      · exact hA_anti 1 hy1 hx3 hadj.symm
      · exact hA_indep 3 hx3 hy3 hne hadj
    have hC2 : G.IsIndepSet C2 := hA_indep 4
    refine ⟨Coloring.mk (fun v ↦
      if v ∈ C0 then 0 else if v ∈ C1 then 1 else 2) ?_⟩
    intro u v huv heq
    have hc : u ∈ C0 ∨ u ∈ C1 ∨ u ∈ C2 := by
      rcases hpart u with hZ | ⟨i, hi⟩
      · exact .inl (.inr hZ)
      · fin_cases i
        · exact .inl (.inl (.inl hi))
        · exact .inr (.inl (.inl hi))
        · exact .inl (.inl (.inr hi))
        · exact .inr (.inl (.inr hi))
        · exact .inr (.inr hi)
    have hc' : v ∈ C0 ∨ v ∈ C1 ∨ v ∈ C2 := by
      rcases hpart v with hZ | ⟨i, hi⟩
      · exact .inl (.inr hZ)
      · fin_cases i
        · exact .inl (.inl (.inl hi))
        · exact .inr (.inl (.inl hi))
        · exact .inl (.inl (.inr hi))
        · exact .inr (.inl (.inr hi))
        · exact .inr (.inr hi)
    by_cases hu0 : u ∈ C0 <;> by_cases hv0 : v ∈ C0
    · exact hC0 hu0 hv0 huv.ne huv
    · simp only [hu0, hv0, ↓reduceIte] at heq
      split_ifs at heq <;> cases heq
    · simp only [hu0, hv0, ↓reduceIte] at heq
      split_ifs at heq <;> cases heq
    · by_cases hu1 : u ∈ C1 <;> by_cases hv1 : v ∈ C1
      · exact hC1 hu1 hv1 huv.ne huv
      · simp only [hu0, hv0, hu1, hv1, ↓reduceIte] at heq
        exact absurd heq (by decide)
      · simp only [hu0, hv0, hu1, hv1, ↓reduceIte] at heq
        exact absurd heq (by decide)
      · have hu2 : u ∈ C2 := hc.resolve_left hu0 |>.resolve_left hu1
        have hv2 : v ∈ C2 := hc'.resolve_left hv0 |>.resolve_left hv1
        exact hC2 hu2 hv2 huv.ne huv

open PaperLib.SimpleGraph in
/-- Sharpness witness (tightness of `4`): `(cycleGraph 7)ᶜ` is `(2K_2, K_4)`-free and yet not
`3`-colorable. -/
theorem not_colorable_three_compl_cycleGraph_seven :
    (cycleGraph 7)ᶜ.IsInducedSubgraphFree twoK2Graph ∧
    (cycleGraph 7)ᶜ.CliqueFree 4 ∧
    ¬ (cycleGraph 7)ᶜ.Colorable 3 := by
  refine ⟨?_, ?_, not_colorable_compl_cycleGraph_of_odd_five_le (k := 3) (by decide)⟩
  · rw [isInducedSubgraphFree_iff, isEmpty_twoK2Graph_embedding_iff_isEmpty_cycleGraph_four_compl,
      compl_compl]
    refine ⟨fun f ↦ ?_⟩
    have ha01 : (cycleGraph 7).Adj (f 0) (f 1) := f.map_rel_iff.mpr (by decide)
    have ha12 : (cycleGraph 7).Adj (f 1) (f 2) := f.map_rel_iff.mpr (by decide)
    have ha23 : (cycleGraph 7).Adj (f 2) (f 3) := f.map_rel_iff.mpr (by decide)
    have ha30 : (cycleGraph 7).Adj (f 3) (f 0) := f.map_rel_iff.mpr (by decide)
    have hn02 : ¬ (cycleGraph 7).Adj (f 0) (f 2) := fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
    have hn13 : ¬ (cycleGraph 7).Adj (f 1) (f 3) := fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
    have hfin : ∀ a b c d : Fin 7,
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (cycleGraph 7).Adj a b → (cycleGraph 7).Adj b c →
        (cycleGraph 7).Adj c d → (cycleGraph 7).Adj d a →
        (cycleGraph 7).Adj a c ∨ (cycleGraph 7).Adj b d := by decide
    rcases hfin (f 0) (f 1) (f 2) (f 3)
        (f.injective.ne (by decide)) (f.injective.ne (by decide))
        (f.injective.ne (by decide)) (f.injective.ne (by decide))
        (f.injective.ne (by decide)) (f.injective.ne (by decide))
        ha01 ha12 ha23 ha30 with h | h
    · exact hn02 h
    · exact hn13 h
  · intro s hs
    have hle := hs.isClique.card_le_cliqueNum
    rw [hs.card_eq, cliqueNum_compl_cycleGraph_seven] at hle
    omega

/-- Sharpness witness (necessity of `CliqueFree 4`): `⊤ : SimpleGraph (Fin 5)` is `2K_2`-free
yet not `4`-colorable. -/
theorem not_colorable_four_top_fin_five :
    (⊤ : SimpleGraph (Fin 5)).IsInducedSubgraphFree twoK2Graph ∧
    ¬ (⊤ : SimpleGraph (Fin 5)).Colorable 4 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [isInducedSubgraphFree_iff]
    refine ⟨fun f ↦ ?_⟩
    have hadj : (⊤ : SimpleGraph (Fin 5)).Adj (f (.inl 0)) (f (.inr 0)) :=
      f.injective.ne (by decide)
    exact absurd (f.map_rel_iff.mp hadj) (by decide)
  · have hle : ((5 : ℕ) : ℕ∞) ≤ (4 : ℕ) := by
      have h1 := chromaticNumber_le_iff_colorable.mpr h
      simpa [chromaticNumber_top] using h1
    exact absurd hle (by decide)

/-- Sharpness witness (necessity of `IsInducedSubgraphFree twoK2Graph`): iterating Mycielski's
construction twice from `cycleGraph 5` yields a finite `K_3`-free (hence `K_4`-free) simple
graph that is not `4`-colorable. -/
theorem not_colorable_four_mycielski_cycleGraph_five :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
      G.CliqueFree 4 ∧ ¬ G.Colorable 4 := by
  let M1 := PaperLib.SimpleGraph.mycielski (cycleGraph 5)
  let M2 := PaperLib.SimpleGraph.mycielski M1
  refine ⟨_, inferInstance, M2, ?_, ?_⟩
  · have hc5_k3 : (cycleGraph 5).CliqueFree 3 := by
      intro s hs
      have htri : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
          (cycleGraph 5).Adj a b → (cycleGraph 5).Adj a c → ¬ (cycleGraph 5).Adj b c := by decide
      obtain ⟨t, hts, ht3⟩ := Finset.exists_subset_card_eq (by rw [hs.card_eq] : 3 ≤ s.card)
      rcases Finset.card_eq_three.mp ht3 with ⟨a, b, c, hab, hac, hbc, rfl⟩
      exact htri a b c hab hac hbc
        (hs.isClique (hts (by simp)) (hts (by simp)) hab)
        (hs.isClique (hts (by simp)) (hts (by simp)) hac)
        (hs.isClique (hts (by simp)) (hts (by simp)) hbc)
    exact (PaperLib.SimpleGraph.CliqueFree.mycielski
      (PaperLib.SimpleGraph.CliqueFree.mycielski hc5_k3 (by decide)) (by decide)).mono (by decide)
  · have hc5_nc2 : ¬ (cycleGraph 5).Colorable 2 := by
      intro ⟨c⟩
      have hn : ∀ c0 c1 c2 c3 c4 : Fin 2,
          c0 = c1 ∨ c1 = c2 ∨ c2 = c3 ∨ c3 = c4 ∨ c4 = c0 := by decide
      rcases hn (c 0) (c 1) (c 2) (c 3) (c 4) with h01 | h12 | h23 | h34 | h40
      · exact c.valid (by decide : (cycleGraph 5).Adj 0 1) h01
      · exact c.valid (by decide : (cycleGraph 5).Adj 1 2) h12
      · exact c.valid (by decide : (cycleGraph 5).Adj 2 3) h23
      · exact c.valid (by decide : (cycleGraph 5).Adj 3 4) h34
      · exact c.valid (by decide : (cycleGraph 5).Adj 4 0) h40
    exact fun h ↦ hc5_nc2
      (PaperLib.SimpleGraph.Colorable.of_mycielski_succ
        (PaperLib.SimpleGraph.Colorable.of_mycielski_succ h))

end BaseAndSharpness

/-! ### 2. Case 1: $C_5$-Free $(2K_2, K_4)$-Free Graphs -/

section CaseOneC5Free

variable {V : Type*}

private lemma cycleGraph_adj_succ {n : ℕ} {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : a + 1 = b) : (cycleGraph n).Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
  cycleGraph_adj'.mpr (.inr (by
    rw [Fin.sub_val_of_le (Fin.le_def.mpr (by simp; omega))]; simp; omega))

private lemma cycleGraph_not_adj_gap {n : ℕ} {a b : ℕ} (ha : a < n) (hb : b < n)
    (h1 : a + 2 ≤ b) (h2 : b + 2 ≤ a + n) : ¬ (cycleGraph n).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  intro hadj
  rcases cycleGraph_adj'.mp hadj with h | h
  · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by simp; omega))] at h; simp at h; omega
  · rw [Fin.sub_val_of_le (Fin.le_def.mpr (by simp; omega))] at h; simp at h; omega

open PaperLib.SimpleGraph in
private lemma isBerge_of_c5_free_of_c7bar_free {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5))
    (hC7bar : IsEmpty ((cycleGraph 7)ᶜ ↪g G)) : IsBerge G := by
  rw [isBerge_iff_forall_isEmpty_cycleGraph_embedding]
  intro n hodd hn
  constructor
  · refine ⟨fun e ↦ ?_⟩
    by_cases hn5 : n = 5
    · subst hn5; exact ((isInducedSubgraphFree_iff _ _).mp hC5).false e
    · have hn7 : 7 ≤ n := by obtain ⟨k, rfl⟩ := hodd; omega
      exact PaperLib.SimpleGraph.not_twoK2 h2K2
        (e.map_adj_iff.mpr (cycleGraph_adj_succ (by omega) (by omega) rfl))
        (e.map_adj_iff.mpr (cycleGraph_adj_succ (a := 3) (b := 4) (by omega) (by omega) rfl))
        (fun h ↦ cycleGraph_not_adj_gap (a := 0) (b := 3) (by omega) (by omega) (by omega)
          (by omega) (e.map_adj_iff.mp h))
        (fun h ↦ cycleGraph_not_adj_gap (a := 0) (b := 4) (by omega) (by omega) (by omega)
          (by omega) (e.map_adj_iff.mp h))
        (fun h ↦ cycleGraph_not_adj_gap (a := 1) (b := 3) (by omega) (by omega) (by omega)
          (by omega) (e.map_adj_iff.mp h))
        (fun h ↦ cycleGraph_not_adj_gap (a := 1) (b := 4) (by omega) (by omega) (by omega)
          (by omega) (e.map_adj_iff.mp h))
  · refine ⟨fun e ↦ ?_⟩
    by_cases hn5 : n = 5
    · subst hn5
      have hadj : ∀ i j : Fin 5, i ≠ j → ¬ (cycleGraph 5).Adj i j → G.Adj (e i) (e j) := by
        intro i j hij hnadj
        by_contra h
        exact hnadj (e.map_adj_iff.mp ⟨e.injective.ne hij, h⟩)
      have hnadj : ∀ i j : Fin 5, (cycleGraph 5).Adj i j → ¬ G.Adj (e i) (e j) :=
        fun i j h ↦ (e.map_adj_iff.mpr h).2
      exact ((isInducedSubgraphFree_iff _ _).mp hC5).false
        (cycleGraph_five_embedding_of_chordless_five
          (hadj 0 2 (by decide) (by decide)) (hadj 2 4 (by decide) (by decide))
          (hadj 4 1 (by decide) (by decide)) (hadj 1 3 (by decide) (by decide))
          (hadj 3 0 (by decide) (by decide))
          (hnadj 0 4 (by decide)) (hnadj 0 1 (by decide)) (hnadj 2 1 (by decide))
          (hnadj 2 3 (by decide)) (hnadj 4 3 (by decide)))
    · by_cases hn7 : n = 7
      · subst hn7
        refine hC7bar.false ⟨⟨e, e.injective⟩, ?_⟩
        intro i j
        by_cases hij : i = j
        · subst hij
          exact iff_of_false (G.loopless.irrefl _) ((cycleGraph 7)ᶜ.loopless.irrefl _)
        · have he := e.map_rel_iff (a := i) (b := j)
          simp only [compl_adj, ne_eq, e.injective.ne hij, hij, not_false_eq_true, true_and] at he ⊢
          tauto
      · have hn9 : 9 ≤ n := by obtain ⟨k, rfl⟩ := hodd; omega
        have mkAdj : ∀ a b : ℕ, (ha : a < n) → (hb : b < n) → a + 2 ≤ b → b + 2 ≤ a + n →
            G.Adj (e ⟨a, ha⟩) (e ⟨b, hb⟩) := by
          intro a b ha hb h1 h2
          by_contra h
          have hne : (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ := by intro heq; simp at heq; omega
          exact cycleGraph_not_adj_gap ha hb h1 h2 (e.map_adj_iff.mp ⟨e.injective.ne hne, h⟩)
        exact PaperLib.SimpleGraph.not_K4 hK4
          (mkAdj 0 2 (by omega) (by omega) (by omega) (by omega))
          (mkAdj 0 4 (by omega) (by omega) (by omega) (by omega))
          (mkAdj 0 6 (by omega) (by omega) (by omega) (by omega))
          (mkAdj 2 4 (by omega) (by omega) (by omega) (by omega))
          (mkAdj 2 6 (by omega) (by omega) (by omega) (by omega))
          (mkAdj 4 6 (by omega) (by omega) (by omega) (by omega))

private def c7Rot {G : SimpleGraph V} (k : Fin 7) (f : (cycleGraph 7)ᶜ ↪g G) :
    (cycleGraph 7)ᶜ ↪g G where
  toFun i := f (i + k)
  inj' _ _ hij := add_right_cancel (f.injective hij)
  map_rel_iff' {i j} := f.map_rel_iff.trans (by revert i j k; decide)

private def c7Z {G : SimpleGraph V} (f : (cycleGraph 7)ᶜ ↪g G) : Set V :=
  {v | ∀ i : Fin 7, ¬ G.Adj v (f i)}

private def c7B {G : SimpleGraph V} (f : (cycleGraph 7)ᶜ ↪g G) (k : Fin 7) : Set V :=
  {v | ∀ i : Fin 7, G.Adj v (f i) ↔ i = k ∨ i = k + 1 ∨ i = k + 2}

private def c7C {G : SimpleGraph V} (f : (cycleGraph 7)ᶜ ↪g G) (k : Fin 7) : Set V :=
  {v | ∀ i : Fin 7, G.Adj v (f i) ↔ i = k ∨ i = k + 1 ∨ i = k + 2 ∨ i = k + 3}

private lemma c7B_rot {G : SimpleGraph V} (f : (cycleGraph 7)ᶜ ↪g G) (k r : Fin 7) :
    c7B (c7Rot r f) k = c7B f (k + r) := by
  ext v
  change (∀ i : Fin 7, G.Adj v (f (i + r)) ↔ i = k ∨ i = k + 1 ∨ i = k + 2) ↔
    (∀ i : Fin 7, G.Adj v (f i) ↔ i = k + r ∨ i = k + r + 1 ∨ i = k + r + 2)
  constructor
  · intro h i
    have hi := h (i - r)
    have h1 : i - r + r = i := (by fin_cases i <;> fin_cases r <;> decide)
    rw [h1] at hi
    exact hi.trans (by fin_cases i <;> fin_cases k <;> fin_cases r <;> decide)
  · intro h i
    exact (h (i + r)).trans (by fin_cases i <;> fin_cases k <;> fin_cases r <;> decide)

private def adj7 (a b : Fin 7) : Bool :=
  decide (a ≠ b ∧ a - b ≠ 1 ∧ b - a ≠ 1)

private lemma adj7_iff (a b : Fin 7) : adj7 a b = true ↔ (cycleGraph 7)ᶜ.Adj a b := by
  revert a b; decide

private lemma fin7_mask_valid :
    ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
      let m : Fin 7 → Bool := ![b0, b1, b2, b3, b4, b5, b6]
      (∀ i, m i = false) ∨
      (∃ k : Fin 7, ∀ i, m i = decide (i = k ∨ i = k + 1 ∨ i = k + 2)) ∨
      (∃ k : Fin 7, ∀ i, m i = decide (i = k ∨ i = k + 1 ∨ i = k + 2 ∨ i = k + 3)) ∨
      (∃ a b c : Fin 7, m a = true ∧ m b = true ∧ m c = true ∧
        adj7 a b = true ∧ adj7 b c = true ∧ adj7 a c = true) ∨
      (∃ a b c : Fin 7, m a = true ∧ m b = false ∧ m c = false ∧
        adj7 b c = true ∧ adj7 a b = false ∧ adj7 a c = false) ∨
      (∃ a b c d : Fin 7, m a = true ∧ m b = true ∧ m c = false ∧ m d = false ∧
        adj7 a b = false ∧ a ≠ b ∧
        adj7 a c = true ∧ adj7 c d = true ∧ adj7 d b = true ∧
        adj7 b c = false ∧ adj7 a d = false) := by
  decide

private lemma fin7_indep_rot :
    ∀ s0 s1 s2 s3 s4 s5 s6 : Bool,
      let S : Fin 7 → Bool := ![s0, s1, s2, s3, s4, s5, s6]
      (∀ k : Fin 7, ¬ (S k = true ∧ S (k + 3) = true)) →
      ∃ r : Fin 7, ∀ k : Fin 7, S (k + r) = true → k = 0 ∨ k = 1 ∨ k = 2 := by
  decide

private lemma c7_partition {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5))
    (f : (cycleGraph 7)ᶜ ↪g G) (v : V) :
    v ∈ c7Z f ∨ (∃ k : Fin 7, v ∈ c7B f k) ∨ (∃ k : Fin 7, v ∈ c7C f k) := by
  classical
  by_cases hv : ∃ x : Fin 7, v = f x
  · obtain ⟨x, rfl⟩ := hv
    refine .inr (.inr ⟨x + 2, fun i ↦ f.map_adj_iff.trans (by revert x i; decide)⟩)
  · push Not at hv
    let m : Fin 7 → Bool := fun i ↦ decide (G.Adj v (f i))
    have hm : ∀ i : Fin 7,
        (![m 0, m 1, m 2, m 3, m 4, m 5, m 6] : Fin 7 → Bool) i = decide (G.Adj v (f i)) := by
      intro i; fin_cases i <;> rfl
    rcases fin7_mask_valid (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) with
      hZ | ⟨k, hB⟩ | ⟨k, hC⟩ | ⟨a, b, c, ha, hb, hc, hab, hbc, hac⟩ |
      ⟨a, b, c, ha, hb, hc, hbc, hnab, hnac⟩ |
      ⟨a, b, c, d, ha, hb, hc, hd, hnab, _, hac, hcd, hdb, hnbc, hnad⟩
    · refine .inl fun i ↦ ?_
      have hi := hZ i; rw [hm] at hi; exact of_decide_eq_false hi
    · refine .inr (.inl ⟨k, fun i ↦ ?_⟩)
      have hi := hB i; rw [hm] at hi; exact decide_eq_decide.mp hi
    · refine .inr (.inr ⟨k, fun i ↦ ?_⟩)
      have hi := hC i; rw [hm] at hi; exact decide_eq_decide.mp hi
    · rw [hm] at ha hb hc
      exact (PaperLib.SimpleGraph.not_K4 hK4 (of_decide_eq_true ha) (of_decide_eq_true hb)
        (of_decide_eq_true hc) (f.map_adj_iff.mpr ((adj7_iff a b).mp hab))
        (f.map_adj_iff.mpr ((adj7_iff a c).mp hac))
        (f.map_adj_iff.mpr ((adj7_iff b c).mp hbc))).elim
    · rw [hm] at ha hb hc
      exact (PaperLib.SimpleGraph.not_twoK2 h2K2 (of_decide_eq_true ha)
        (f.map_adj_iff.mpr ((adj7_iff b c).mp hbc))
        (of_decide_eq_false hb) (of_decide_eq_false hc)
        (fun h ↦ by
          have := (adj7_iff a b).mpr (f.map_adj_iff.mp h); simp [hnab] at this)
        (fun h ↦ by
          have := (adj7_iff a c).mpr (f.map_adj_iff.mp h); simp [hnac] at this)).elim
    · rw [hm] at ha hb hc hd
      exact (((isInducedSubgraphFree_iff _ _).mp hC5).false
        (cycleGraph_five_embedding_of_chordless_five
          (of_decide_eq_true ha) (f.map_adj_iff.mpr ((adj7_iff a c).mp hac))
          (f.map_adj_iff.mpr ((adj7_iff c d).mp hcd))
          (f.map_adj_iff.mpr ((adj7_iff d b).mp hdb)) (of_decide_eq_true hb).symm
          (of_decide_eq_false hc) (of_decide_eq_false hd)
          (fun h ↦ by
            have := (adj7_iff a d).mpr (f.map_adj_iff.mp h); simp [hnad] at this)
          (fun h ↦ by
            have := (adj7_iff a b).mpr (f.map_adj_iff.mp h); simp [hnab] at this)
          (fun h ↦ by
            have := (adj7_iff b c).mpr (f.map_adj_iff.mp h).symm; simp [hnbc] at this))).elim

private lemma c7B_not_both_add_three {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hC5 : G.IsInducedSubgraphFree (cycleGraph 5))
    (f : (cycleGraph 7)ᶜ ↪g G) (k : Fin 7) :
    ¬ ((c7B f k).Nonempty ∧ (c7B f (k + 3)).Nonempty) := by
  rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  have h1 : G.Adj u (f (k + 2)) := (hu (k + 2)).mpr (by simp)
  have h2 : ¬ G.Adj u (f (k + 3)) := by rw [hu]; fin_cases k <;> decide
  have h3 : ¬ G.Adj u (f (k + 6)) := by rw [hu]; fin_cases k <;> decide
  have h4 : G.Adj v (f (k + 3)) := (hv (k + 3)).mpr (by simp)
  have h5 : ¬ G.Adj v (f (k + 2)) := by rw [hv]; fin_cases k <;> decide
  have h6 : ¬ G.Adj v (f (k + 6)) := by rw [hv]; fin_cases k <;> decide
  have hf36 : G.Adj (f (k + 3)) (f (k + 6)) := f.map_adj_iff.mpr (by fin_cases k <;> decide)
  have hf62 : G.Adj (f (k + 6)) (f (k + 2)) := f.map_adj_iff.mpr (by fin_cases k <;> decide)
  have hnf23 : ¬ G.Adj (f (k + 2)) (f (k + 3)) :=
    fun h ↦ (by fin_cases k <;> decide : ¬ (cycleGraph 7)ᶜ.Adj (k + 2) (k + 3))
      (f.map_adj_iff.mp h)
  by_cases huv : G.Adj u v
  · exact ((isInducedSubgraphFree_iff _ _).mp hC5).false
      (cycleGraph_five_embedding_of_chordless_five huv h4 hf36 hf62 h1.symm
        h2 h3 h6 h5 (fun h ↦ hnf23 h.symm))
  · exact PaperLib.SimpleGraph.not_twoK2 h2K2 h1 h4 huv h2 (fun h ↦ h5 h.symm) hnf23

private lemma colorable_four_of_exists_compl_cycleSeven {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5))
    (f₀ : (cycleGraph 7)ᶜ ↪g G) : G.Colorable 4 := by
  classical
  let S : Fin 7 → Bool := fun k ↦ decide (c7B f₀ k).Nonempty
  have hS : ∀ k : Fin 7,
      (![S 0, S 1, S 2, S 3, S 4, S 5, S 6] : Fin 7 → Bool) k = decide (c7B f₀ k).Nonempty := by
    intro k; fin_cases k <;> rfl
  obtain ⟨r, hr⟩ := fin7_indep_rot (S 0) (S 1) (S 2) (S 3) (S 4) (S 5) (S 6) (fun k ⟨h1, h2⟩ ↦ by
    rw [hS] at h1 h2
    exact c7B_not_both_add_three h2K2 hC5 f₀ k ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩)
  let f := c7Rot r f₀
  have hB_sub : ∀ k : Fin 7, (c7B f k).Nonempty → k = 0 ∨ k = 1 ∨ k = 2 := by
    intro k hk
    rw [c7B_rot] at hk
    exact hr k (by rw [hS]; exact decide_eq_true hk)
  have hZ_nadj : ∀ u ∈ c7Z f, ∀ v : V, ¬ G.Adj u v := by
    intro u hu v huv
    rcases c7_partition h2K2 hK4 hC5 f v with hvZ | ⟨k, hvB⟩ | ⟨k, hvC⟩
    · exact PaperLib.SimpleGraph.not_twoK2 h2K2 huv
        (f.map_adj_iff.mpr (by decide : (cycleGraph 7)ᶜ.Adj 0 2))
        (hu 0) (hu 2) (hvZ 0) (hvZ 2)
    · exact PaperLib.SimpleGraph.not_twoK2 h2K2 huv
        (f.map_adj_iff.mpr (by fin_cases k <;> decide : (cycleGraph 7)ᶜ.Adj (k + 3) (k + 5)))
        (hu (k + 3)) (hu (k + 5))
        (by rw [hvB]; fin_cases k <;> decide) (by rw [hvB]; fin_cases k <;> decide)
    · exact PaperLib.SimpleGraph.not_twoK2 h2K2 huv
        (f.map_adj_iff.mpr (by fin_cases k <;> decide : (cycleGraph 7)ᶜ.Adj (k + 4) (k + 6)))
        (hu (k + 4)) (hu (k + 6))
        (by rw [hvC]; fin_cases k <;> decide) (by rw [hvC]; fin_cases k <;> decide)
  have hB_self : ∀ k : Fin 7, G.IsIndepSet (c7B f k) := by
    intro k u hu v hv _ huv
    exact PaperLib.SimpleGraph.not_K4 hK4 huv
      ((hu k).mpr (by simp)) ((hu (k + 2)).mpr (by simp))
      ((hv k).mpr (by simp)) ((hv (k + 2)).mpr (by simp))
      (f.map_adj_iff.mpr (by fin_cases k <;> decide))
  have hB_succ : ∀ k : Fin 7, ∀ u ∈ c7B f k, ∀ v ∈ c7B f (k + 1), ¬ G.Adj u v := by
    intro k u hu v hv huv
    exact PaperLib.SimpleGraph.not_twoK2 h2K2 huv
      (f.map_adj_iff.mpr (by fin_cases k <;> decide : (cycleGraph 7)ᶜ.Adj (k + 4) (k + 6)))
      (by rw [hu]; fin_cases k <;> decide) (by rw [hu]; fin_cases k <;> decide)
      (by rw [hv]; fin_cases k <;> decide) (by rw [hv]; fin_cases k <;> decide)
  have hBC_same : ∀ k : Fin 7, ∀ u ∈ c7B f k, ∀ v ∈ c7C f k, ¬ G.Adj u v := by
    intro k u hu v hv huv
    exact PaperLib.SimpleGraph.not_K4 hK4 huv
      ((hu k).mpr (by simp)) ((hu (k + 2)).mpr (by simp))
      ((hv k).mpr (by simp)) ((hv (k + 2)).mpr (by simp))
      (f.map_adj_iff.mpr (by fin_cases k <;> decide))
  have hBC_pred : ∀ k : Fin 7, ∀ u ∈ c7B f (k + 1), ∀ v ∈ c7C f k, ¬ G.Adj u v := by
    intro k u hu v hv huv
    exact PaperLib.SimpleGraph.not_K4 hK4 huv
      ((hu (k + 1)).mpr (by simp)) ((hu (k + 3)).mpr (by fin_cases k <;> decide))
      ((hv (k + 1)).mpr (by simp)) ((hv (k + 3)).mpr (by simp))
      (f.map_adj_iff.mpr (by fin_cases k <;> decide))
  have hC_self : ∀ k : Fin 7, G.IsIndepSet (c7C f k) := by
    intro k u hu v hv _ huv
    exact PaperLib.SimpleGraph.not_K4 hK4 huv
      ((hu k).mpr (by simp)) ((hu (k + 2)).mpr (by simp))
      ((hv k).mpr (by simp)) ((hv (k + 2)).mpr (by simp))
      (f.map_adj_iff.mpr (by fin_cases k <;> decide))
  have hC_succ : ∀ k : Fin 7, ∀ u ∈ c7C f k, ∀ v ∈ c7C f (k + 1), ¬ G.Adj u v := by
    intro k u hu v hv huv
    exact PaperLib.SimpleGraph.not_K4 hK4 huv
      ((hu (k + 1)).mpr (by simp)) ((hu (k + 3)).mpr (by simp))
      ((hv (k + 1)).mpr (by simp)) ((hv (k + 3)).mpr (by fin_cases k <;> decide))
      (f.map_adj_iff.mpr (by fin_cases k <;> decide))
  refine PaperLib.SimpleGraph.colorable_four_of_cover
    (C0 := (c7B f 0 ∪ c7B f 1) ∪ c7C f 0)
    (C1 := c7B f 2 ∪ (c7C f 1 ∪ c7C f 2))
    (C2 := (c7C f 3 ∪ c7C f 4) ∪ c7Z f)
    (C3 := c7C f 5 ∪ c7C f 6) ?_ ?_ ?_ ?_ ?_
  · intro v
    rcases c7_partition h2K2 hK4 hC5 f v with hvZ | ⟨k, hvB⟩ | ⟨k, hvC⟩
    · exact .inr (.inr (.inl (.inr hvZ)))
    · rcases hB_sub k ⟨v, hvB⟩ with rfl | rfl | rfl
      · exact .inl (.inl (.inl hvB))
      · exact .inl (.inl (.inr hvB))
      · exact .inr (.inl (.inl hvB))
    · fin_cases k
      · exact .inl (.inr hvC)
      · exact .inr (.inl (.inr (.inl hvC)))
      · exact .inr (.inl (.inr (.inr hvC)))
      · exact .inr (.inr (.inl (.inl (.inl hvC))))
      · exact .inr (.inr (.inl (.inl (.inr hvC))))
      · exact .inr (.inr (.inr (.inl hvC)))
      · exact .inr (.inr (.inr (.inr hvC)))
  · exact PaperLib.SimpleGraph.isIndepSet_union
      (PaperLib.SimpleGraph.isIndepSet_union (hB_self 0) (hB_self 1) (hB_succ 0))
      (hC_self 0) (fun x hx y hy ↦ hx.elim (fun h ↦ hBC_same 0 x h y hy)
        (fun h ↦ hBC_pred 0 x h y hy))
  · exact PaperLib.SimpleGraph.isIndepSet_union (hB_self 2)
      (PaperLib.SimpleGraph.isIndepSet_union (hC_self 1) (hC_self 2) (hC_succ 1))
      (fun x hx y hy ↦ hy.elim (fun h ↦ hBC_pred 1 x hx y h) (fun h ↦ hBC_same 2 x hx y h))
  · exact PaperLib.SimpleGraph.isIndepSet_union
      (PaperLib.SimpleGraph.isIndepSet_union (hC_self 3) (hC_self 4) (hC_succ 3))
      (fun u hu v _ _ huv ↦ hZ_nadj u hu v huv)
      (fun x _ y hy hxy ↦ hZ_nadj y hy x hxy.symm)
  · exact PaperLib.SimpleGraph.isIndepSet_union (hC_self 5) (hC_self 6) (hC_succ 5)

end CaseOneC5Free

/-! ### 3. Gaspers–Huang Theorem and Corollaries -/

section GaspersHuang

open PaperLib.SimpleGraph in
/-- **Gaspers–Huang theorem** (S. Gaspers and S. Huang, *$(2P_2, K_4)$-free graphs are
4-colorable*, *SIAM J. Discrete Math.* **33**(2) (2019), 1095–1120): every finite `(2K_2, K_4)`-free
simple graph is `4`-colorable. -/
theorem colorable_four_of_twoK2Graph_free_of_cliqueFree_four {V : Type*} [Finite V]
    {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4) :
    G.Colorable 4 := by
  by_cases hC5 : Nonempty (cycleGraph 5 ↪g G)
  · by_cases hW5 : ∃ (f : cycleGraph 5 ↪g G) (u : V), ∀ i : Fin 5, G.Adj u (f i)
    · exact colorable_four_of_twoK2Graph_free_of_cliqueFree_four_of_exists_wheelFive
        h2K2 hK4 hW5
    · exact
        colorable_four_of_twoK2Graph_free_of_cliqueFree_four_of_exists_cycleFive_of_not_wheelFive
          h2K2 hK4 hC5 hW5
  · have hC5free : G.IsInducedSubgraphFree (cycleGraph 5) :=
      (isInducedSubgraphFree_iff _ _).mpr (not_nonempty_iff.mp hC5)
    by_cases hC7bar : Nonempty ((cycleGraph 7)ᶜ ↪g G)
    · exact colorable_four_of_exists_compl_cycleSeven h2K2 hK4 hC5free hC7bar.some
    · have hBerge : IsBerge G :=
        isBerge_of_c5_free_of_c7bar_free h2K2 hK4 hC5free (not_nonempty_iff.mp hC7bar)
      have hω : G.cliqueNum ≤ 4 := by
        refine csSup_le ⟨0, ∅, by simp⟩ fun n ⟨s, hs⟩ ↦ ?_
        by_contra hgt; push Not at hgt
        obtain ⟨t, hts, ht4⟩ :=
          Finset.exists_subset_card_eq (by rw [hs.card_eq]; omega : 4 ≤ s.card)
        exact hK4 t ⟨hs.isClique.subset hts, ht4⟩
      exact hBerge.colorable_cliqueNum.mono hω

/-- Chromatic number bound from the Gaspers–Huang theorem: every finite `(2K_2, K_4)`-free graph
has chromatic number at most `4`. -/
theorem chromaticNumber_le_four_of_twoK2Graph_free_of_cliqueFree_four {V : Type*} [Finite V]
    {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK4 : G.CliqueFree 4) :
    G.chromaticNumber ≤ 4 :=
  chromaticNumber_le_iff_colorable.mpr
    (colorable_four_of_twoK2Graph_free_of_cliqueFree_four h2K2 hK4)

/-- Clique-number reformulation of the Gaspers–Huang theorem: every finite `2K_2`-free graph with
clique number at most `3` is `4`-colorable. -/
theorem colorable_four_of_twoK2Graph_free_of_cliqueNum_le_three {V : Type*} [Finite V]
    {G : SimpleGraph V} (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hω : G.cliqueNum ≤ 3) :
    G.Colorable 4 := by
  refine colorable_four_of_twoK2Graph_free_of_cliqueFree_four h2K2 fun s hs ↦ ?_
  have hle := hs.isClique.card_le_cliqueNum
  rw [hs.card_eq] at hle
  omega

end GaspersHuang

end SimpleGraph
