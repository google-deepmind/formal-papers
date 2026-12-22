/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ChromaticCritical
public import PaperLib.Combinatorics.SimpleGraph.Mycielskian

import PaperLib.Combinatorics.SimpleGraph.OddGirth

/-!
# Minimum Order of Triangle-Free Graphs with Given Chromatic Number

This module defines `SimpleGraph.minTriangleFreeOrder` (`f(k)`), the minimum number of vertices
of a finite triangle-free simple graph with chromatic number at least `k`, and establishes its
basic API, exact small values `f(0) = 0`, `f(1) = 1`, `f(2) = 2`, `f(3) = 5`, and **Chvátal's
theorem** (`f(4) = 11`: every finite triangle-free simple graph on at most `10` vertices is
`3`-colorable, with the Grötzsch graph `(cycleGraph 5).mycielskian` attaining order `11`).

## Main declarations

- `SimpleGraph.minTriangleFreeOrder`, `SimpleGraph.minTriangleFreeOrder_def`,
  `SimpleGraph.exists_cliqueFree_three_chromaticNumber_ge_of_minTriangleFreeOrder`,
  `SimpleGraph.minTriangleFreeOrder_le_card`, `SimpleGraph.minTriangleFreeOrder_mono`,
  `SimpleGraph.le_minTriangleFreeOrder`.
- `SimpleGraph.minTriangleFreeOrder_zero`, `SimpleGraph.minTriangleFreeOrder_one`,
  `SimpleGraph.minTriangleFreeOrder_two`,
  `SimpleGraph.colorable_two_of_cliqueFree_three_of_card_le_four`,
  `SimpleGraph.minTriangleFreeOrder_three`.
- `SimpleGraph.colorable_three_of_cliqueFree_three_of_card_le_ten`,
  `SimpleGraph.eleven_le_minTriangleFreeOrder_four`, `SimpleGraph.minTriangleFreeOrder_four`.

## References

* Saieed Akbari, Arash Beikmohammadi, *Bounds for the Vertex Chromatic Number of Connected
  Triangle-Free Graphs*, arXiv:2609.07014 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Definition and Basic API -/

section Basic

/-- The minimum number of vertices `f(k)` of a finite triangle-free simple graph with chromatic
number at least `k`. -/
noncomputable def minTriangleFreeOrder (k : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ (k : ℕ∞) ≤ G.chromaticNumber}

/-- Definitional unfolding of `SimpleGraph.minTriangleFreeOrder`. -/
lemma minTriangleFreeOrder_def (k : ℕ) :
    minTriangleFreeOrder k =
      sInf {n : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ (k : ℕ∞) ≤ G.chromaticNumber} := by
  rfl

/-- For every `k : ℕ`, there exists a triangle-free graph on `Fin (minTriangleFreeOrder k)` with
chromatic number at least `k`. -/
theorem exists_cliqueFree_three_chromaticNumber_ge_of_minTriangleFreeOrder (k : ℕ) :
    ∃ G : SimpleGraph (Fin (minTriangleFreeOrder k)),
      G.CliqueFree 3 ∧ (k : ℕ∞) ≤ G.chromaticNumber := by
  obtain ⟨n, G, hcf, hchi⟩ := exists_finite_cliqueFree_three_chromaticNumber_eq k
  have hne :
      {m : ℕ | ∃ H : SimpleGraph (Fin m), H.CliqueFree 3 ∧ (k : ℕ∞) ≤ H.chromaticNumber}.Nonempty :=
    ⟨n, G, hcf, le_of_eq hchi.symm⟩
  rw [minTriangleFreeOrder_def]
  exact Nat.sInf_mem hne

/-- Any finite triangle-free simple graph of chromatic number at least `k` has at least
`minTriangleFreeOrder k` vertices. -/
theorem minTriangleFreeOrder_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hcf : G.CliqueFree 3) (hchi : (k : ℕ∞) ≤ G.chromaticNumber) :
    minTriangleFreeOrder k ≤ Fintype.card V := by
  let e := G.overFinIso (rfl : Fintype.card V = Fintype.card V)
  have hcf' : (G.overFin rfl).CliqueFree 3 := hcf.comap e.symm.toEmbedding.isContained
  have hchi' : (k : ℕ∞) ≤ (G.overFin rfl).chromaticNumber := by
    rw [← chromaticNumber_congr e]
    exact hchi
  rw [minTriangleFreeOrder_def]
  exact Nat.sInf_le ⟨G.overFin rfl, hcf', hchi'⟩

/-- `SimpleGraph.minTriangleFreeOrder` is monotone in `k`. -/
theorem minTriangleFreeOrder_mono : Monotone minTriangleFreeOrder := by
  intro j k hjk
  obtain ⟨G, hcf, hchi⟩ := exists_cliqueFree_three_chromaticNumber_ge_of_minTriangleFreeOrder k
  have hle : (j : ℕ∞) ≤ G.chromaticNumber := (ENat.natCast_le_natCast.mpr hjk).trans hchi
  simpa using minTriangleFreeOrder_le_card hcf hle

/-- Any `k`-chromatic graph needs at least `k` vertices, so `k ≤ minTriangleFreeOrder k`. -/
theorem le_minTriangleFreeOrder (k : ℕ) : k ≤ minTriangleFreeOrder k := by
  obtain ⟨G, _, hchi⟩ := exists_cliqueFree_three_chromaticNumber_ge_of_minTriangleFreeOrder k
  have hle : (k : ℕ∞) ≤ (minTriangleFreeOrder k : ℕ∞) := by
    calc (k : ℕ∞) ≤ G.chromaticNumber := hchi
      _ ≤ Fintype.card (Fin (minTriangleFreeOrder k)) := G.chromaticNumber_le_card
      _ = minTriangleFreeOrder k := by simp
  exact ENat.natCast_le_natCast.mp hle

end Basic

/-! ### 2. Small Values (`k ≤ 3`) and Bipartiteness on `≤ 4` Vertices -/

section SmallValues

/-- `minTriangleFreeOrder 0 = 0`. -/
theorem minTriangleFreeOrder_zero : minTriangleFreeOrder 0 = 0 := by
  refine le_antisymm ?_ (Nat.zero_le _)
  have hle := minTriangleFreeOrder_le_card (V := Fin 0) (G := ⊥) (k := 0)
    (cliqueFree_bot (by decide)) (by simp)
  simpa using hle

/-- `minTriangleFreeOrder 1 = 1`. -/
theorem minTriangleFreeOrder_one : minTriangleFreeOrder 1 = 1 := by
  refine le_antisymm ?_ (le_minTriangleFreeOrder 1)
  have hle := minTriangleFreeOrder_le_card (V := Fin 1) (G := ⊥) (k := 1)
    (cliqueFree_bot (by decide)) (by simp [chromaticNumber_bot])
  simpa using hle

/-- `minTriangleFreeOrder 2 = 2`. -/
theorem minTriangleFreeOrder_two : minTriangleFreeOrder 2 = 2 := by
  refine le_antisymm ?_ (le_minTriangleFreeOrder 2)
  have hcf : (⊤ : SimpleGraph (Fin 2)).CliqueFree 3 :=
    cliqueFree_of_chromaticNumber_lt (by rw [chromaticNumber_top]; decide)
  have hchi : (2 : ℕ∞) ≤ (⊤ : SimpleGraph (Fin 2)).chromaticNumber := by simp
  have hle := minTriangleFreeOrder_le_card hcf hchi
  simpa using hle

/-- Every finite triangle-free simple graph on at most `4` vertices is `2`-colorable (bipartite).
-/
theorem colorable_two_of_cliqueFree_three_of_card_le_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcf : G.CliqueFree 3) (hcard : Fintype.card V ≤ 4) :
    G.Colorable 2 := by
  have heog : 5 ≤ G.eoddGirth := cliqueFree_three_iff_five_le_eoddGirth.mp hcf
  have hlt : ((Set.univ : Set V).ncard : ℕ∞) < G.eoddGirth := by
    have hncard : (Set.univ : Set V).ncard = Fintype.card V := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    rw [hncard]
    exact lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (by omega : Fintype.card V < 5)) heog
  exact (colorable_congr (induceUnivIso G)).mp (isBipartite_induce_of_ncard_lt_eoddGirth hlt)

/-- `minTriangleFreeOrder 3 = 5`, witnessed by the `5`-cycle `C₅`. -/
theorem minTriangleFreeOrder_three : minTriangleFreeOrder 3 = 5 := by
  refine le_antisymm ?_ ?_
  · have hcf : (cycleGraph 5).CliqueFree 3 :=
      cliqueFree_three_iff_five_le_eoddGirth.mpr eoddGirth_cycleGraph_five.ge
    have hchi : (3 : ℕ∞) ≤ (cycleGraph 5).chromaticNumber := by
      rw [chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)]
    simpa using minTriangleFreeOrder_le_card hcf hchi
  · by_contra hlt
    push Not at hlt
    obtain ⟨G, hcf, hchi⟩ := exists_cliqueFree_three_chromaticNumber_ge_of_minTriangleFreeOrder 3
    have hcol : G.Colorable 2 :=
      colorable_two_of_cliqueFree_three_of_card_le_four hcf (by simp; omega)
    have hle : (3 : ℕ∞) ≤ 2 := hchi.trans hcol.chromaticNumber_le
    exact absurd (ENat.natCast_le_natCast.mp hle) (by decide)

end SmallValues

/-! ### 3. Chvátal's Theorem (`f(4) = 11`) -/

section Chvatal

private lemma colorable_three_of_colorable_two_induce_compl_insert_neighborSet {W : Type*}
    {H : SimpleGraph W} (hcf : H.CliqueFree 3) (v : W)
    (hc : (H.induce (insert v (H.neighborSet v))ᶜ).Colorable 2) : H.Colorable 3 := by
  classical
  obtain ⟨C⟩ := hc
  have hN_ind : H.IsIndepSet (H.neighborSet v) := H.isIndepSet_neighborSet_of_triangleFree hcf v
  refine ⟨Coloring.mk
    (fun x ↦ if hx : x = v then 0 else if hxN : x ∈ H.neighborSet v then 2
      else (C ⟨x, fun hmem ↦ (Set.mem_insert_iff.mp hmem).elim hx hxN⟩).castSucc)
    ?_⟩
  intro x y hxy
  by_cases hxv : x = v <;> by_cases hyv : y = v
  · exact absurd (hxv.trans hyv.symm) hxy.ne
  · subst hxv
    have hyN : y ∈ H.neighborSet x := hxy
    simp only [↓reduceDIte, hyv, hyN]
    decide
  · subst hyv
    have hxN : x ∈ H.neighborSet y := hxy.symm
    simp only [hxv, hxN, ↓reduceDIte]
    decide
  · by_cases hxN : x ∈ H.neighborSet v <;> by_cases hyN : y ∈ H.neighborSet v
    · exact absurd hxy (hN_ind hxN hyN hxy.ne)
    · simp only [hxv, hyv, hxN, hyN, ↓reduceDIte]
      exact (Fin.castSucc_lt_last _).ne'
    · simp only [hxv, hyv, hxN, hyN, ↓reduceDIte]
      exact (Fin.castSucc_lt_last _).ne
    · simp only [hxv, hyv, hxN, hyN, ↓reduceDIte]
      exact (Fin.castSucc_injective 2).ne (C.valid hxy)

private lemma exists_c0_not_adj_both_of_card_four {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hcf : H.CliqueFree 3) (v : W) (hdeg_v : H.degree v = 4)
    (u : Fin 5 ≃ ((insert v (H.neighborSet v))ᶜ : Set W))
    (hu_adj : ∀ i : Fin 5, H.Adj (u i).val (u (i + 1)).val) :
    ∃ c₀ : Fin 5, ∀ x ∈ H.neighborFinset v,
      ¬ (H.Adj x (u (c₀ - 1)).val ∧ H.Adj x (u (c₀ + 1)).val) := by
  classical
  have hN_card : (H.neighborFinset v).card = 4 := by
    rw [card_neighborFinset_eq_degree, hdeg_v]
  let adjSet : W → Finset (Fin 5) := fun x ↦ Finset.univ.filter fun i : Fin 5 ↦ H.Adj x (u i).val
  have hno_consec : ∀ (x : W) (i : Fin 5), ¬ (i ∈ adjSet x ∧ i + 1 ∈ adjSet x) := by
    rintro x i ⟨hi, hi1⟩
    simp only [adjSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi1
    exact hcf {x, (u i).val, (u (i + 1)).val} (is3Clique_triple_iff.mpr ⟨hi, hi1, hu_adj i⟩)
  let badPair : Fin 5 → Finset (Fin 5) := fun c ↦ {c - 1, c + 1}
  have hbad_inj : Function.Injective badPair := by
    have hdec : ∀ a b : Fin 5, ({a - 1, a + 1} : Finset (Fin 5)) = {b - 1, b + 1} → a = b := by
      decide
    exact fun _ _ h ↦ hdec _ _ h
  have h4_eq : ∀ a : Fin 5, a + 4 = a - 1 := by decide
  have h31_eq : ∀ a : Fin 5, (a + 3) + 1 = a - 1 := by decide
  have hsub_eq : ∀ (x : W) (c : Fin 5), badPair c ⊆ adjSet x → adjSet x = badPair c := by
    intro x c hsub
    have hc_sub : c - 1 ∈ adjSet x := hsub (Finset.mem_insert_self _ _)
    have hc_add : c + 1 ∈ adjSet x := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    refine Finset.Subset.antisymm (fun j hj ↦ ?_) hsub
    have hstep : ∀ d : Fin 5, c + d ∈ adjSet x → c + d = c - 1 ∨ c + d = c + 1 := by
      intro d hd
      fin_cases d
      · exact absurd ⟨by simpa using hd, hc_add⟩ (hno_consec x c)
      · exact Or.inr rfl
      · exact absurd ⟨hc_add, by simpa [add_assoc] using hd⟩ (hno_consec x (c + 1))
      · change c + 3 ∈ adjSet x at hd
        exact absurd ⟨hd, h31_eq c ▸ hc_sub⟩ (hno_consec x (c + 3))
      · change c + 4 = c - 1 ∨ c + 4 = c + 1
        exact Or.inl (h4_eq c)
    have hmem := hstep (j - c) (by simpa using hj)
    simp only [add_sub_cancel] at hmem
    rcases hmem with h1 | h2
    · rw [h1]
      exact Finset.mem_insert_self _ _
    · rw [h2]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hcard_lt : ((H.neighborFinset v).image adjSet).card < (Finset.univ.image badPair).card := by
    rw [Finset.card_image_of_injective _ hbad_inj, Finset.card_univ, Fintype.card_fin]
    exact Finset.card_image_le.trans_lt (by omega)
  obtain ⟨S₀, hS₀_mem, hS₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  obtain ⟨c₀, _, rfl⟩ := Finset.mem_image.mp hS₀_mem
  refine ⟨c₀, fun x hx ⟨h1, h2⟩ ↦ hS₀_not ?_⟩
  have hsub : badPair c₀ ⊆ adjSet x := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · simpa [adjSet] using h1
    · rw [Finset.mem_singleton.mp hi']
      simpa [adjSet] using h2
  rw [← hsub_eq x c₀ hsub]
  exact Finset.mem_image_of_mem adjSet hx

private lemma five_cycle_adj_eq_succ_or_pred {W : Type*} {H : SimpleGraph W}
    (hcf : H.CliqueFree 3) (v : W)
    (u : Fin 5 ≃ ((insert v (H.neighborSet v))ᶜ : Set W))
    (hu_adj : ∀ i : Fin 5, H.Adj (u i).val (u (i + 1)).val)
    (i j : Fin 5) (hij : H.Adj (u i).val (u j).val) : j = i + 1 ∨ j = i - 1 := by
  classical
  have h4_eq : ∀ a : Fin 5, a + 4 = a - 1 := by decide
  have h34_eq : ∀ a : Fin 5, (a + 3) + 1 = a + 4 := by decide
  have h41_eq : ∀ a : Fin 5, (a + 4) + 1 = a := by decide
  have hd : ∀ d : Fin 5, H.Adj (u i).val (u (i + d)).val → i + d = i + 1 ∨ i + d = i - 1 := by
    intro d hd_adj
    fin_cases d
    · simp at hd_adj
    · exact Or.inl rfl
    · exact absurd
        (is3Clique_triple_iff.mpr
          ⟨hu_adj i, hd_adj, by simpa [add_assoc] using hu_adj (i + 1)⟩)
        (hcf {(u i).val, (u (i + 1)).val, (u (i + 2)).val})
    · change H.Adj (u i).val (u (i + 3)).val at hd_adj
      exact absurd
        (is3Clique_triple_iff.mpr
          ⟨hd_adj, (h41_eq i ▸ hu_adj (i + 4)).symm, h34_eq i ▸ hu_adj (i + 3)⟩)
        (hcf {(u i).val, (u (i + 3)).val, (u (i + 4)).val})
    · change i + 4 = i + 1 ∨ i + 4 = i - 1
      exact Or.inr (h4_eq i)
  have hres := hd (j - i) (by simpa using hij)
  simpa only [add_sub_cancel] using hres

private lemma colorable_three_of_five_cycle_compl {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hcf : H.CliqueFree 3) (v : W) (hdeg_v : H.degree v = 4)
    (u : Fin 5 ≃ ((insert v (H.neighborSet v))ᶜ : Set W))
    (hu_adj : ∀ i : Fin 5, H.Adj (u i).val (u (i + 1)).val) : H.Colorable 3 := by
  classical
  let N_fin : Finset W := H.neighborFinset v
  have h4_eq : ∀ a : Fin 5, a + 4 = a - 1 := by decide
  have h34_eq : ∀ a : Fin 5, (a + 3) + 1 = a + 4 := by decide
  obtain ⟨c₀, hc₀⟩ := exists_c0_not_adj_both_of_card_four hcf v hdeg_v u hu_adj
  let off : Fin 5 → Fin 3 := ![2, 0, 1, 0, 1]
  have hoff_step : ∀ d : Fin 5, off d ≠ off (d + 1) := by decide
  have hoff_step' : ∀ d : Fin 5, off d ≠ off (d - 1) := by decide
  have hcycle_adj := five_cycle_adj_eq_succ_or_pred hcf v u hu_adj
  let col : W → Fin 3 := fun x ↦
    if hx : x = v then 2
    else if hxN : x ∈ H.neighborSet v then
      if H.Adj x (u (c₀ + 1)).val ∨ H.Adj x (u (c₀ + 3)).val then 1 else 0
    else off (u.symm ⟨x, fun hmem ↦ (Set.mem_insert_iff.mp hmem).elim hx hxN⟩ - c₀)
  have hcol_v : col v = 2 := by simp [col]
  have hcol_N : ∀ x ∈ H.neighborSet v,
      col x = if H.Adj x (u (c₀ + 1)).val ∨ H.Adj x (u (c₀ + 3)).val then 1 else 0 := by
    intro x hxN
    have hxv : x ≠ v := H.ne_of_adj hxN.symm
    have hxN' : H.Adj v x := hxN
    simp only [col, hxv, hxN', ↓reduceDIte, mem_neighborSet]
  have hcol_u : ∀ i : Fin 5, col (u i).val = off (i - c₀) := by
    intro i
    have hnot : (u i).val ∉ insert v (H.neighborSet v) := (u i).property
    have hne : (u i).val ≠ v := fun heq ↦ hnot (by rw [heq]; exact Set.mem_insert _ _)
    have hnotN : (u i).val ∉ H.neighborSet v := fun hmem ↦ hnot (Set.mem_insert_of_mem _ hmem)
    simp only [col, hne, hnotN, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hN_ind : H.IsIndepSet (H.neighborSet v) := H.isIndepSet_neighborSet_of_triangleFree hcf v
  have hN_compl : ∀ (x : W), x ∈ H.neighborSet v → ∀ (i : Fin 5), H.Adj x (u i).val →
      col x ≠ col (u i).val := by
    intro x hxN i hxi
    have hx_fin : x ∈ N_fin := (mem_neighborFinset H v x).mpr hxN
    rw [hcol_N x hxN, hcol_u i]
    obtain ⟨d, hd⟩ : ∃ d : Fin 5, i - c₀ = d := ⟨_, rfl⟩
    have hi : i = c₀ + d := by rw [← hd, add_sub_cancel]
    rw [hi] at hxi
    rw [hd]
    fin_cases d
    · change (if H.Adj x (u (c₀ + 1)).val ∨
        H.Adj x (u (c₀ + 3)).val then (1 : Fin 3) else 0) ≠ off 0
      split_ifs <;> decide
    · have hcond : H.Adj x (u (c₀ + 1)).val ∨ H.Adj x (u (c₀ + 3)).val := Or.inl hxi
      simp only [hcond, ↓reduceIte]
      decide
    · change H.Adj x (u (c₀ + 2)).val at hxi
      have hnot1 : ¬ H.Adj x (u (c₀ + 1)).val := fun h1 ↦
        hcf {x, (u (c₀ + 1)).val, (u (c₀ + 2)).val}
          (is3Clique_triple_iff.mpr ⟨h1, hxi, by simpa [add_assoc] using hu_adj (c₀ + 1)⟩)
      have hnot3 : ¬ H.Adj x (u (c₀ + 3)).val := fun h3 ↦
        hcf {x, (u (c₀ + 2)).val, (u (c₀ + 3)).val}
          (is3Clique_triple_iff.mpr ⟨hxi, h3, by simpa [add_assoc] using hu_adj (c₀ + 2)⟩)
      simp only [hnot1, hnot3, or_self, ↓reduceIte]
      decide
    · have hcond : H.Adj x (u (c₀ + 3)).val := hxi
      simp only [hcond, or_true, ↓reduceIte]
      decide
    · change H.Adj x (u (c₀ + 4)).val at hxi
      have hnot1 : ¬ H.Adj x (u (c₀ + 1)).val := fun h1 ↦
        hc₀ x hx_fin ⟨by simpa only [h4_eq c₀] using hxi, h1⟩
      have hnot3 : ¬ H.Adj x (u (c₀ + 3)).val := fun h3 ↦
        hcf {x, (u (c₀ + 3)).val, (u (c₀ + 4)).val}
          (is3Clique_triple_iff.mpr ⟨h3, hxi, h34_eq c₀ ▸ hu_adj (c₀ + 3)⟩)
      simp only [hnot1, hnot3, or_self, ↓reduceIte]
      decide
  refine ⟨Coloring.mk col ?_⟩
  intro x y hxy
  by_cases hxv : x = v
  · subst hxv
    rw [hcol_v, hcol_N y hxy]
    split_ifs <;> decide
  · by_cases hyv : y = v
    · subst hyv
      rw [hcol_v, hcol_N x hxy.symm]
      split_ifs <;> decide
    · by_cases hxN : x ∈ H.neighborSet v <;> by_cases hyN : y ∈ H.neighborSet v
      · exact absurd hxy (hN_ind hxN hyN hxy.ne)
      · have hyS : y ∈ (insert v (H.neighborSet v))ᶜ := fun hmem ↦
          (Set.mem_insert_iff.mp hmem).elim hyv hyN
        set j : Fin 5 := u.symm ⟨y, hyS⟩
        have hy_eq : y = (u j).val := (congrArg Subtype.val (u.apply_symm_apply ⟨y, hyS⟩)).symm
        exact hy_eq ▸ hN_compl x hxN j (hy_eq ▸ hxy)
      · have hxS : x ∈ (insert v (H.neighborSet v))ᶜ := fun hmem ↦
          (Set.mem_insert_iff.mp hmem).elim hxv hxN
        set i : Fin 5 := u.symm ⟨x, hxS⟩
        have hx_eq : x = (u i).val := (congrArg Subtype.val (u.apply_symm_apply ⟨x, hxS⟩)).symm
        exact (hx_eq ▸ hN_compl y hyN i (hx_eq ▸ hxy.symm)).symm
      · have hxS : x ∈ (insert v (H.neighborSet v))ᶜ := fun hmem ↦
          (Set.mem_insert_iff.mp hmem).elim hxv hxN
        have hyS : y ∈ (insert v (H.neighborSet v))ᶜ := fun hmem ↦
          (Set.mem_insert_iff.mp hmem).elim hyv hyN
        set i : Fin 5 := u.symm ⟨x, hxS⟩
        set j : Fin 5 := u.symm ⟨y, hyS⟩
        have hx_eq : x = (u i).val := (congrArg Subtype.val (u.apply_symm_apply ⟨x, hxS⟩)).symm
        have hy_eq : y = (u j).val := (congrArg Subtype.val (u.apply_symm_apply ⟨y, hyS⟩)).symm
        rw [hx_eq, hy_eq, hcol_u i, hcol_u j]
        rcases hcycle_adj i j (hx_eq ▸ hy_eq ▸ hxy) with hij | hij
        · rw [hij, add_sub_right_comm]
          exact hoff_step (i - c₀)
        · rw [hij, sub_right_comm]
          exact hoff_step' (i - c₀)

/-- **Chvátal's theorem**: every finite triangle-free simple graph on at most `10` vertices is
`3`-colorable. -/
theorem colorable_three_of_cliqueFree_three_of_card_le_ten {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcf : G.CliqueFree 3) (hcard : Fintype.card V ≤ 10) :
    G.Colorable 3 := by
  classical
  by_contra hnc
  have h4le : ((4 : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
    rw [le_chromaticNumber_iff_colorable]
    intro m hm
    by_contra hlt
    push Not at hlt
    exact hnc (hm.mono (by omega))
  obtain ⟨H, hH⟩ := exists_subgraph_isChromaticCritical h4le
  have : Fintype H.verts := Fintype.ofFinite H.verts
  have hH_cf : H.coe.CliqueFree 3 := hcf.comap H.coe_isContained
  have hH_card : Fintype.card H.verts ≤ 10 :=
    (Fintype.card_subtype_le (· ∈ H.verts)).trans hcard
  have hH_nc : ¬ H.coe.Colorable 3 := fun hc ↦ by
    have hle : (4 : ℕ∞) ≤ 3 := by simpa [hH.chromaticNumber_eq] using hc.chromaticNumber_le
    exact absurd hle (by decide)
  by_cases hdeg : ∀ v : H.verts, H.coe.degree v ≤ 3
  · exact hH_nc (colorable_of_forall_degree_le_of_cliqueFree (k := 3) le_rfl
      (fun v ↦ by convert hdeg v) (hH_cf.mono (by decide)))
  · push Not at hdeg
    obtain ⟨v, hv⟩ := hdeg
    let S : Set H.verts := insert v (H.coe.neighborSet v)
    let R := H.coe.induce Sᶜ
    have hR_nb : ¬ R.IsBipartite := fun hR ↦
      hH_nc (colorable_three_of_colorable_two_induce_compl_insert_neighborSet hH_cf v hR)
    have hR_cf : R.CliqueFree 3 := hH_cf.comap (Embedding.induce Sᶜ).isContained
    have hSc_ge : 5 ≤ Fintype.card (Sᶜ : Set H.verts) := by
      by_contra hlt
      push Not at hlt
      exact hR_nb (colorable_two_of_cliqueFree_three_of_card_le_four hR_cf (by omega))
    have hv_not : v ∉ H.coe.neighborFinset v := by simp
    have hcard_S : Fintype.card S = H.coe.degree v + 1 := by
      rw [← Set.toFinset_card, show S.toFinset = insert v (H.coe.neighborFinset v) from by
        ext x; simp [S]]
      rw [Finset.card_insert_of_notMem hv_not, card_neighborFinset_eq_degree]
    have hcard_sum : Fintype.card S + Fintype.card (Sᶜ : Set H.verts) = Fintype.card H.verts := by
      rw [← Set.toFinset_card, ← Set.toFinset_card, Set.toFinset_compl,
        Finset.card_add_card_compl]
    have hSc_card : Fintype.card (Sᶜ : Set H.verts) = 5 := by omega
    have hdeg_v : H.coe.degree v = 4 := by omega
    obtain ⟨a, c, hc_cyc, _, h_og⟩ := exists_oddGirth_eq_length hR_nb
    have hog_le : R.oddGirth ≤ 5 := hSc_card ▸ oddGirth_le_card hR_nb
    have h5_le_eog : (5 : ℕ∞) ≤ R.eoddGirth := cliqueFree_three_iff_five_le_eoddGirth.mp hR_cf
    have h5_le_og : 5 ≤ R.oddGirth := by
      rw [← natCast_oddGirth_eq_eoddGirth hR_nb] at h5_le_eog
      exact ENat.natCast_le_natCast.mp (by simpa using h5_le_eog)
    have hlen : c.length = 5 := by omega
    let uFun : Fin 5 → (Sᶜ : Set H.verts) := fun i ↦ c.getVert i.val
    have hu_inj : Function.Injective uFun := fun i j hij ↦ by
      have hi : i.val < c.length := by omega
      have hj : j.val < c.length := by omega
      exact Fin.ext (hc_cyc.getVert_injOn' hi hj hij)
    have hu_bij : Function.Bijective uFun :=
      (Fintype.bijective_iff_injective_and_card uFun).mpr ⟨hu_inj, by simp [hSc_card]⟩
    let u : Fin 5 ≃ (Sᶜ : Set H.verts) := Equiv.ofBijective uFun hu_bij
    have hu_adj : ∀ i : Fin 5, H.coe.Adj (u i).val (u (i + 1)).val := fun i ↦ by
      change R.Adj (c.getVert i.val) (c.getVert (i + 1).val)
      by_cases hi : i.val + 1 < 5
      · have h1 : (i + 1).val = i.val + 1 := by
          rw [Fin.val_add, Fin.val_one' 5, Nat.mod_eq_of_lt (by omega : i.val + 1 < 5)]
        rw [h1]
        exact c.adj_getVert_succ (by omega : i.val < c.length)
      · have hi4 : i.val = 4 := by omega
        have hi0 : (i + 1).val = 0 := by rw [Fin.val_add]; simp [hi4]
        have h50 : c.getVert 5 = c.getVert 0 := by
          rw [← hlen, c.getVert_length, c.getVert_zero]
        rw [hi4, hi0, ← h50]
        exact c.adj_getVert_succ (by omega : 4 < c.length)
    exact hH_nc (colorable_three_of_five_cycle_compl hH_cf v (by convert hdeg_v) u hu_adj)

/-- Lower bound for Chvátal's theorem: `11 ≤ minTriangleFreeOrder 4`. -/
theorem eleven_le_minTriangleFreeOrder_four : 11 ≤ minTriangleFreeOrder 4 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨G, hcf, hchi⟩ := exists_cliqueFree_three_chromaticNumber_ge_of_minTriangleFreeOrder 4
  have hcol : G.Colorable 3 :=
    colorable_three_of_cliqueFree_three_of_card_le_ten hcf (by simp; omega)
  have hle : (4 : ℕ∞) ≤ 3 := hchi.trans hcol.chromaticNumber_le
  exact absurd (ENat.natCast_le_natCast.mp hle) (by decide)

/-- **Chvátal's theorem**: `minTriangleFreeOrder 4 = 11`, with the Grötzsch graph
`(cycleGraph 5).mycielskian` realizing order `11`. -/
theorem minTriangleFreeOrder_four : minTriangleFreeOrder 4 = 11 := by
  refine le_antisymm ?_ eleven_le_minTriangleFreeOrder_four
  have hle := minTriangleFreeOrder_le_card cliqueFree_three_mycielskian_cycleGraph_five
    (le_of_eq chromaticNumber_mycielskian_cycleGraph_five.symm)
  have hcard : Fintype.card (Fin 5 ⊕ Fin 5 ⊕ Unit) = 11 := by decide
  simpa [hcard] using hle

end Chvatal

end SimpleGraph
