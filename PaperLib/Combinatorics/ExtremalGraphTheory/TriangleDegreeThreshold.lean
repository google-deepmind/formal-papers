module

public import PaperLib.Combinatorics.Hypergraph.PositiveCodegree.Families

import Mathlib.Tactic.Linarith

/-!
# Minimum-Degree Threshold Constructions for the Generalized Triangle (`F_5`)

This module establishes exact vertex-degree and minimum-degree calculations for the canonical
extremal `3`-uniform hypergraphs associated with the `4 / 45` minimum-degree threshold for the
generalized triangle `F_5` (`generalizedTriangle`), under standard Lean axioms:

1. **Small-order non-tripartite example (`K_4^{(3)}`)**:
   - `PaperLib.Combinatorics.ExtremalGraphTheory.not_isTripartite3_complete_fin4`:
     the complete `3`-graph on `Fin 4` is `F_5`-free and satisfies
     `4 * |V| ^ 2 < 45 * δ(H)` (`64 < 135`), yet is not `3`-partite.
2. **Exact degree regularity and threshold sharpness of balanced `5`-wheel blowups**:
   - `degree_wheelFiveHypergraphBlowup_three_balanced`,
     `minDegree_wheelFiveHypergraphBlowup_three_balanced`,
     and `not_isTripartite3_wheelFive_degree_threshold`
     (in `PaperLib.Combinatorics.ExtremalGraphTheory`):
     for every `m ≥ 1`, the blowup `W_5^3[5m; 2m, 2m, 2m, 2m, 2m]` on `15 * m` vertices is
     `F_5`-free, `20 * m ^ 2`-regular, and non-tripartite with `45 * δ(H) = 4 * |V| ^ 2`,
     showing that the `4 / 45` threshold cannot be weakened to `≤` for arbitrarily large orders.
3. **Exact minimum degree of balanced complete tripartite `3`-graphs**:
   - `PaperLib.Combinatorics.ExtremalGraphTheory.degree_balancedTripartite3_three_mul`,
     `PaperLib.Combinatorics.ExtremalGraphTheory.minDegree_balancedTripartite3_three_mul`, and
     `PaperLib.Combinatorics.ExtremalGraphTheory.balancedTripartite3_three_mul_minDegree_gt`:
     for every `m ≥ 1`, the balanced complete `3`-partite `3`-graph on `3 * m` vertices is
     `F_5`-free, `3`-partite, `m ^ 2`-regular with minimum degree `m ^ 2`, and strictly exceeds
     the `4 / 45` minimum-degree threshold (`4 * (3 * m) ^ 2 < 45 * m ^ 2`).

## Main declarations

- `PaperLib.Combinatorics.ExtremalGraphTheory.not_isTripartite3_complete_fin4`
- `PaperLib.Combinatorics.ExtremalGraphTheory.degree_wheelFiveHypergraphBlowup_three_balanced`
- `PaperLib.Combinatorics.ExtremalGraphTheory.minDegree_wheelFiveHypergraphBlowup_three_balanced`
- `PaperLib.Combinatorics.ExtremalGraphTheory.not_isTripartite3_wheelFive_degree_threshold`
- `PaperLib.Combinatorics.ExtremalGraphTheory.degree_balancedTripartite3_three_mul`
- `PaperLib.Combinatorics.ExtremalGraphTheory.minDegree_balancedTripartite3_three_mul`
- `PaperLib.Combinatorics.ExtremalGraphTheory.balancedTripartite3_three_mul_minDegree_gt`

## References

- B. Bollobás, *Three-graphs without two triples whose symmetric difference is contained in a
  third*, Discrete Math. **8** (1974), 21–24.
- P. Frankl and Z. Füredi, *A new generalization of the Erdős–Ko–Rado theorem*, Combinatorica
  **3** (1983), 341–349.
- P. Keevash and D. Mubayi, *Stability theorems for cancellative hypergraphs*, J. Combin. Theory
  Ser. B **92** (2004), 163–175.
* Xizhi Liu, Sijie Ren, Jian Wang, *Positive codegree Andr\'{a}sfai--Erd\H{o}s--S\'{o}s theorem
  for the generalized triangle*, arXiv:2411.07090 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics.ExtremalGraphTheory

open Finset

/-! ### 1. Small-Order Non-Tripartite Witness `K_4^{(3)}` -/

/-- The complete `3`-uniform hypergraph `K_4^{(3)}` on `Fin 4` is `F_5`-free and satisfies
`4 * |V| ^ 2 < 45 * δ(H)` (`64 < 135`), yet is not `3`-partite, demonstrating that small-order
`F_5`-free `3`-graphs can exceed the asymptotic `4 / 45` minimum-degree threshold without being
`3`-partite. -/
theorem not_isTripartite3_complete_fin4 :
    ¬ TauCeti.UniformHypergraph.generalizedTriangle.Embeds
        (TauCeti.UniformHypergraph.complete 3 (Fin 4)) ∧
      4 * (Fintype.card (Fin 4)) ^ 2 <
        45 * (TauCeti.UniformHypergraph.complete 3 (Fin 4)).minDegree ∧
      ¬ (TauCeti.UniformHypergraph.complete 3 (Fin 4)).IsTripartite3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [TauCeti.UniformHypergraph.embeds_iff]
    rintro ⟨f, hf⟩
    have hcard := Fintype.card_le_of_injective f
      (TauCeti.UniformHypergraph.isEmbed_iff.mp hf).1
    simp at hcard
  · have hdeg : 3 ≤ (TauCeti.UniformHypergraph.complete 3 (Fin 4)).minDegree := by
      refine TauCeti.UniformHypergraph.le_minDegree_of_forall_le_degree fun v ↦ ?_
      have hinc : (TauCeti.UniformHypergraph.complete 3 (Fin 4)).incEdges v =
          ((univ : Finset (Fin 4)).powersetCard 3).filter (v ∈ ·) := by
        ext e
        simp [TauCeti.UniformHypergraph.mem_incEdges_iff,
          TauCeti.UniformHypergraph.mem_edges_complete, mem_powersetCard]
      rw [TauCeti.UniformHypergraph.degree_def, hinc]
      fin_cases v <;> decide
    rw [Fintype.card_fin]
    omega
  · rw [← TauCeti.UniformHypergraph.isRPartite_three_iff_isTripartite3]
    exact TauCeti.UniformHypergraph.not_isRPartite_complete (by decide) (by decide)

/-! ### 2. Balanced `5`-Wheel Blowup Degree Regularity and Sharpness -/

private lemma fin5_cycle_edge_index_eq {j₁ j₂ : Fin 5}
    (h1 : j₁ = j₂ ∨ j₁ = j₂ + 1) (h2 : j₁ + 1 = j₂ ∨ j₁ + 1 = j₂ + 1) : j₁ = j₂ := by
  revert j₁ j₂
  decide

private lemma fin5_ne_add_one (j : Fin 5) : j ≠ j + 1 := by
  revert j
  decide

private lemma fin5_ne_sub_one (j : Fin 5) : j ≠ j - 1 := by
  revert j
  decide

private lemma fin5_sub_one_ne_add_one (j : Fin 5) : j - 1 ≠ j + 1 := by
  revert j
  decide

/-- Every vertex of the balanced `5`-wheel blowup `W_5^3[5m; 2m, 2m, 2m, 2m, 2m]` has degree
`20 * m ^ 2`. -/
theorem degree_wheelFiveHypergraphBlowup_three_balanced (m : ℕ)
    (v : (Σ i : Fin (3 - 2), Fin ((fun _ : Fin (3 - 2) ↦ 5 * m) i)) ⊕
      (Σ j : Fin 5, Fin ((fun _ : Fin 5 ↦ 2 * m) j))) :
    (TauCeti.UniformHypergraph.wheelFiveHypergraphBlowup 3
      (fun _ ↦ 5 * m) (fun _ ↦ 2 * m)).degree v = 20 * m ^ 2 := by
  let x : Fin (3 - 2) → ℕ := fun _ ↦ 5 * m
  let y : Fin 5 → ℕ := fun _ ↦ 2 * m
  let H := TauCeti.UniformHypergraph.wheelFiveHypergraphBlowup 3 x y
  let V := (Σ i : Fin (3 - 2), Fin (x i)) ⊕ (Σ j : Fin 5, Fin (y j))
  change H.degree v = 20 * m ^ 2
  rw [TauCeti.UniformHypergraph.degree_def]
  rcases v with ⟨i₀, a₀⟩ | ⟨j₀, b₀⟩
  · have hi₀ : i₀ = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi₀
    let f : Fin 5 × Fin (2 * m) × Fin (2 * m) → Finset V := fun p ↦
      {Sum.inl ⟨⟨0, by decide⟩, a₀⟩, Sum.inr ⟨p.1, p.2.1⟩, Sum.inr ⟨p.1 + 1, p.2.2⟩}
    have hf_card : ∀ p, #(f p) = 3 := fun p ↦ by
      have hne23 : (Sum.inr ⟨p.1, p.2.1⟩ : V) ≠ Sum.inr ⟨p.1 + 1, p.2.2⟩ := fun h ↦
        fin5_ne_add_one p.1 (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
      rw [card_insert_of_notMem (by simp), card_pair hne23]
    refine Eq.trans ?_
      (show #(univ : Finset (Fin 5 × Fin (2 * m) × Fin (2 * m))) = 20 * m ^ 2 by
        simp [Fintype.card_prod]; ring)
    symm
    refine card_bij (fun p _ ↦ f p) (fun p _ ↦ ?_) (fun p₁ _ p₂ _ hEq ↦ ?_) (fun E hE ↦ ?_)
    · refine TauCeti.UniformHypergraph.mem_incEdges_iff.mpr ⟨?_, mem_insert_self _ _⟩
      rw [TauCeti.UniformHypergraph.mem_edges_wheelFiveHypergraphBlowup_iff]
      refine ⟨by decide, hf_card p, fun i ↦ ?_, p.1, ⟨p.2.1, ?_⟩, ⟨p.2.2, ?_⟩⟩
      · have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
        subst hi
        exact ⟨a₀, mem_insert_self _ _⟩
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    · rcases p₁ with ⟨j₁, b₁, c₁⟩
      rcases p₂ with ⟨j₂, b₂, c₂⟩
      have hb₁_mem : Sum.inr ⟨j₁, b₁⟩ ∈ f (j₂, b₂, c₂) :=
        hEq ▸ mem_insert_of_mem (mem_insert_self _ _)
      have hc₁_mem : Sum.inr ⟨j₁ + 1, c₁⟩ ∈ f (j₂, b₂, c₂) :=
        hEq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      have hj1 : j₁ = j₂ ∨ j₁ = j₂ + 1 := by
        simp only [f, mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq,
          Sigma.mk.inj_iff, false_or] at hb₁_mem
        rcases hb₁_mem with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
      have hj2 : j₁ + 1 = j₂ ∨ j₁ + 1 = j₂ + 1 := by
        simp only [f, mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq,
          Sigma.mk.inj_iff, false_or] at hc₁_mem
        rcases hc₁_mem with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
      have hj : j₁ = j₂ := fin5_cycle_edge_index_eq hj1 hj2
      subst hj
      have hne_jj1 : j₁ ≠ j₁ + 1 := fin5_ne_add_one j₁
      have hb : b₁ = b₂ := by
        simp only [f, mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq,
          Sigma.mk.inj_iff, false_or] at hb₁_mem
        rcases hb₁_mem with ⟨_, hb'⟩ | ⟨h, _⟩
        · exact eq_of_heq hb'
        · exact absurd h hne_jj1
      have hc : c₁ = c₂ := by
        simp only [f, mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq,
          Sigma.mk.inj_iff, false_or] at hc₁_mem
        rcases hc₁_mem with ⟨h, _⟩ | ⟨_, hc'⟩
        · exact absurd h.symm hne_jj1
        · exact eq_of_heq hc'
      subst hb hc
      rfl
    · rcases TauCeti.UniformHypergraph.mem_incEdges_iff.mp hE with ⟨hEH, ha₀E⟩
      rcases TauCeti.UniformHypergraph.mem_edges_wheelFiveHypergraphBlowup_iff.mp hEH with
        ⟨_, hEcard, _, j, ⟨b, hbE⟩, ⟨c, hcE⟩⟩
      refine ⟨(j, b, c), mem_univ _, ?_⟩
      refine eq_of_subset_of_card_le ?_ (by rw [hf_card, hEcard])
      intro z hz
      simp only [f, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
  · let g : Bool × Fin (5 * m) × Fin (2 * m) → Finset V := fun p ↦
      if p.1 then
        {Sum.inl ⟨⟨0, by decide⟩, p.2.1⟩, Sum.inr ⟨j₀, b₀⟩, Sum.inr ⟨j₀ + 1, p.2.2⟩}
      else
        {Sum.inl ⟨⟨0, by decide⟩, p.2.1⟩, Sum.inr ⟨j₀ - 1, p.2.2⟩, Sum.inr ⟨j₀, b₀⟩}
    have hg_card : ∀ p, #(g p) = 3 := fun p ↦ by
      rcases p with ⟨_ | _, a, c⟩
      · have h23 : (Sum.inr ⟨j₀ - 1, c⟩ : V) ≠ Sum.inr ⟨j₀, b₀⟩ := fun h ↦
          fin5_ne_sub_one j₀ (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1.symm
        dsimp [g]
        rw [card_insert_of_notMem (by simp), card_pair h23]
      · have h23 : (Sum.inr ⟨j₀, b₀⟩ : V) ≠ Sum.inr ⟨j₀ + 1, c⟩ := fun h ↦
          fin5_ne_add_one j₀ (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
        dsimp [g]
        rw [card_insert_of_notMem (by simp), card_pair h23]
    refine Eq.trans ?_
      (show #(univ : Finset (Bool × Fin (5 * m) × Fin (2 * m))) = 20 * m ^ 2 by
        simp [Fintype.card_prod]; ring)
    symm
    refine card_bij (fun p _ ↦ g p) (fun p _ ↦ ?_) (fun p₁ _ p₂ _ hEq ↦ ?_) (fun E hE ↦ ?_)
    · refine TauCeti.UniformHypergraph.mem_incEdges_iff.mpr ⟨?_, ?_⟩
      · rw [TauCeti.UniformHypergraph.mem_edges_wheelFiveHypergraphBlowup_iff]
        rcases p with ⟨_ | _, a, c⟩
        · have hcard0 := hg_card (false, a, c)
          dsimp [g] at hcard0 ⊢
          refine ⟨by decide, hcard0, fun i ↦ ?_,
            j₀ - 1, ⟨c, mem_insert_of_mem (mem_insert_self _ _)⟩, ⟨b₀, ?_⟩⟩
          · have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega); subst hi
            exact ⟨a, mem_insert_self _ _⟩
          · rw [sub_add_cancel]
            exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
        · have hcard0 := hg_card (true, a, c)
          dsimp [g] at hcard0 ⊢
          refine ⟨by decide, hcard0, fun i ↦ ?_,
            j₀, ⟨b₀, mem_insert_of_mem (mem_insert_self _ _)⟩,
            ⟨c, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩⟩
          · have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega); subst hi
            exact ⟨a, mem_insert_self _ _⟩
      · rcases p with ⟨_ | _, a, c⟩ <;> simp [g]
    · rcases p₁ with ⟨s₁, a₁, c₁⟩
      rcases p₂ with ⟨s₂, a₂, c₂⟩
      have hne_p1 : j₀ ≠ j₀ + 1 := fin5_ne_add_one j₀
      have hne_m1 : j₀ ≠ j₀ - 1 := fin5_ne_sub_one j₀
      have hne_mp : j₀ - 1 ≠ j₀ + 1 := fin5_sub_one_ne_add_one j₀
      have ha : a₁ = a₂ := by
        have ha₁_mem : Sum.inl ⟨⟨0, by decide⟩, a₁⟩ ∈ g (s₂, a₂, c₂) := by
          have : Sum.inl ⟨⟨0, by decide⟩, a₁⟩ ∈ g (s₁, a₁, c₁) := by cases s₁ <;> simp [g]
          exact hEq ▸ this
        cases s₂ <;> simpa [g] using ha₁_mem
      subst ha
      cases s₁ <;> cases s₂ <;> dsimp [g] at hEq
      · have hc₁_mem : Sum.inr ⟨j₀ - 1, c₁⟩ ∈
            ({Sum.inl ⟨⟨0, by decide⟩, a₁⟩, Sum.inr ⟨j₀ - 1, c₂⟩,
              Sum.inr ⟨j₀, b₀⟩} : Finset V) :=
          hEq ▸ mem_insert_of_mem (mem_insert_self _ _)
        simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq,
          Sigma.mk.inj_iff, false_or] at hc₁_mem
        rcases hc₁_mem with ⟨_, hc⟩ | ⟨h, _⟩
        · rw [eq_of_heq hc]
        · exact absurd h hne_m1.symm
      · have hc₁_mem : Sum.inr ⟨j₀ - 1, c₁⟩ ∈
            ({Sum.inl ⟨⟨0, by decide⟩, a₁⟩, Sum.inr ⟨j₀, b₀⟩,
              Sum.inr ⟨j₀ + 1, c₂⟩} : Finset V) :=
          hEq ▸ mem_insert_of_mem (mem_insert_self _ _)
        simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq,
          Sigma.mk.inj_iff, false_or] at hc₁_mem
        rcases hc₁_mem with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h hne_m1.symm
        · exact absurd h hne_mp
      · have hc₁_mem : Sum.inr ⟨j₀ + 1, c₁⟩ ∈
            ({Sum.inl ⟨⟨0, by decide⟩, a₁⟩, Sum.inr ⟨j₀ - 1, c₂⟩,
              Sum.inr ⟨j₀, b₀⟩} : Finset V) :=
          hEq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
        simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq,
          Sigma.mk.inj_iff, false_or] at hc₁_mem
        rcases hc₁_mem with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h hne_mp.symm
        · exact absurd h hne_p1.symm
      · have hc₁_mem : Sum.inr ⟨j₀ + 1, c₁⟩ ∈
            ({Sum.inl ⟨⟨0, by decide⟩, a₁⟩, Sum.inr ⟨j₀, b₀⟩,
              Sum.inr ⟨j₀ + 1, c₂⟩} : Finset V) :=
          hEq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
        simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq,
          Sigma.mk.inj_iff, false_or] at hc₁_mem
        rcases hc₁_mem with ⟨h, _⟩ | ⟨_, hc⟩
        · exact absurd h hne_p1.symm
        · rw [eq_of_heq hc]
    · rcases TauCeti.UniformHypergraph.mem_incEdges_iff.mp hE with ⟨hEH, hb₀E⟩
      rcases TauCeti.UniformHypergraph.mem_edges_wheelFiveHypergraphBlowup_iff.mp hEH with
        ⟨_, hEcard, hhub, j, ⟨a, haE⟩, ⟨b, hbE⟩⟩
      obtain ⟨a₀, ha₀E⟩ := hhub ⟨0, by decide⟩
      have hj₀ : j₀ = j ∨ j₀ = j + 1 := by
        have hmem : Sum.inr ⟨j₀, b₀⟩ ∈
            ({Sum.inl ⟨⟨0, by decide⟩, a₀⟩, Sum.inr ⟨j, a⟩,
              Sum.inr ⟨j + 1, b⟩} : Finset V) := by
          have hsub : {Sum.inl ⟨⟨0, by decide⟩, a₀⟩, Sum.inr ⟨j, a⟩, Sum.inr ⟨j + 1, b⟩} =
              E := by
            refine eq_of_subset_of_card_le ?_ (by
              have h23 : (Sum.inr ⟨j, a⟩ : V) ≠ Sum.inr ⟨j + 1, b⟩ := fun h ↦
                fin5_ne_add_one j (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
              rw [card_insert_of_notMem (by simp), card_pair h23, hEcard])
            intro z hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          exact hsub.symm ▸ hb₀E
        simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq,
          Sigma.mk.inj_iff, false_or] at hmem
        rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
      rcases hj₀ with rfl | hj_succ
      · refine ⟨(true, a₀, b), mem_univ _, ?_⟩
        refine eq_of_subset_of_card_le ?_ (by rw [hg_card, hEcard])
        intro z hz
        simp only [g, ↓reduceIte, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · refine ⟨(false, a₀, a), mem_univ _, ?_⟩
        have hj_eq : j = j₀ - 1 := by rw [hj_succ, add_sub_cancel_right]
        have hb_eq : b = b₀ := by
          have hmem' : Sum.inr ⟨j₀, b₀⟩ ∈
              ({Sum.inl ⟨⟨0, by decide⟩, a₀⟩, Sum.inr ⟨j, a⟩,
                Sum.inr ⟨j₀, b⟩} : Finset V) := by
            have hsub : {Sum.inl ⟨⟨0, by decide⟩, a₀⟩, Sum.inr ⟨j, a⟩,
                Sum.inr ⟨j₀, b⟩} = E := by
              rw [hj_succ]
              refine eq_of_subset_of_card_le ?_ (by
                have h23 : (Sum.inr ⟨j, a⟩ : V) ≠ Sum.inr ⟨j + 1, b⟩ := fun h ↦
                  fin5_ne_add_one j (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
                rw [card_insert_of_notMem (by simp), card_pair h23, hEcard])
              intro z hz
              simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            exact hsub.symm ▸ hb₀E
          simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq,
            Sigma.mk.inj_iff, false_or] at hmem'
          rcases hmem' with ⟨h, _⟩ | ⟨_, hb'⟩
          · exact absurd (h.symm.trans hj_succ) (fin5_ne_add_one j)
          · exact (eq_of_heq hb').symm
        have hcard_g := hg_card (false, a₀, a)
        dsimp [g] at hcard_g ⊢
        refine eq_of_subset_of_card_le ?_ (by rw [hcard_g, hEcard])
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact ha₀E
        · rw [← hj_eq]; exact haE
        · rw [← hb_eq, hj_succ]; exact hbE

/-- The minimum degree of the nonempty balanced `5`-wheel blowup `W_5^3[5m; 2m, 2m, 2m, 2m, 2m]`
equals `20 * m ^ 2`. -/
theorem minDegree_wheelFiveHypergraphBlowup_three_balanced (m : ℕ)
    [Nonempty ((Σ i : Fin (3 - 2), Fin ((fun _ : Fin (3 - 2) ↦ 5 * m) i)) ⊕
      (Σ j : Fin 5, Fin ((fun _ : Fin 5 ↦ 2 * m) j)))] :
    (TauCeti.UniformHypergraph.wheelFiveHypergraphBlowup 3
      (fun _ ↦ 5 * m) (fun _ ↦ 2 * m)).minDegree = 20 * m ^ 2 := by
  let H := TauCeti.UniformHypergraph.wheelFiveHypergraphBlowup 3
    (fun _ ↦ 5 * m) (fun _ ↦ 2 * m)
  obtain ⟨v₀⟩ := ‹Nonempty _›
  refine le_antisymm ?_
    (TauCeti.UniformHypergraph.le_minDegree_of_forall_le_degree fun v ↦
      (degree_wheelFiveHypergraphBlowup_three_balanced m v).ge)
  exact (H.minDegree_le_degree v₀).trans
    (degree_wheelFiveHypergraphBlowup_three_balanced m v₀).le

/-- **Exact minimum-degree threshold sharpness for `F_5`**: for every `m ≥ 1`, the blowup
`W_5^3[5m; 2m, 2m, 2m, 2m, 2m]` is an `F_5`-free `3`-graph on `15 * m` vertices satisfying
`45 * δ(H) = 4 * |V| ^ 2` that is not `3`-partite. This shows that the strict threshold
`4 * |V| ^ 2 < 45 * δ(H)` cannot be relaxed to `≤` for arbitrarily large vertex counts. -/
theorem not_isTripartite3_wheelFive_degree_threshold (m : ℕ) (hm : 1 ≤ m) :
    let x : Fin (3 - 2) → ℕ := fun _ ↦ 5 * m
    let y : Fin 5 → ℕ := fun _ ↦ 2 * m
    let H := TauCeti.UniformHypergraph.wheelFiveHypergraphBlowup 3 x y
    let instNE : Nonempty ((Σ i : Fin (3 - 2), Fin (x i)) ⊕ (Σ j : Fin 5, Fin (y j))) :=
      ⟨Sum.inr ⟨0, ⟨0, by dsimp [y]; omega⟩⟩⟩
    Fintype.card ((Σ i : Fin (3 - 2), Fin (x i)) ⊕ (Σ j : Fin 5, Fin (y j))) = 15 * m ∧
      ¬ TauCeti.UniformHypergraph.generalizedTriangle.Embeds H ∧
      45 * (@TauCeti.UniformHypergraph.minDegree 3 _ _ _ instNE H) = 4 * (15 * m) ^ 2 ∧
      ¬ H.IsTripartite3 := by
  intro x y H instNE
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [TauCeti.UniformHypergraph.card_wheelFiveHypergraphBlowup_verts 3 x y]
    simp only [x, y, sum_const, card_fin, smul_eq_mul]
    omega
  · rw [← TauCeti.UniformHypergraph.genTriangle_three_eq_generalizedTriangle]
    exact TauCeti.UniformHypergraph.not_embeds_genTriangle_wheelFiveHypergraphBlowup
      (by decide) x y
  · rw [@minDegree_wheelFiveHypergraphBlowup_three_balanced m instNE]
    ring
  · rw [← TauCeti.UniformHypergraph.isRPartite_three_iff_isTripartite3]
    exact TauCeti.UniformHypergraph.not_isRPartite_wheelFiveHypergraphBlowup (by decide)
      (fun _ ↦ by dsimp [x]; omega) (fun _ ↦ by dsimp [y]; omega)

/-! ### 3. Balanced Complete Tripartite `3`-Graph Degree Regularity -/

/-- Every vertex of the balanced complete `3`-partite `3`-uniform hypergraph on `3 * m` vertices
has degree `m ^ 2`. -/
theorem degree_balancedTripartite3_three_mul (m : ℕ) (v : Fin (3 * m)) :
    (TauCeti.UniformHypergraph.balancedTripartite3 (3 * m)).degree v = m ^ 2 := by
  let H := TauCeti.UniformHypergraph.balancedTripartite3 (3 * m)
  let P (r : ℕ) : Finset (Fin (3 * m)) := univ.filter fun x ↦ x.val % 3 = r
  have hP_card : ∀ r < 3, #(P r) = m := fun r hr ↦ by
    refine Eq.trans ?_ (card_range m)
    refine card_bij (fun x _ ↦ x.val / 3) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ hEq ↦ ?_) fun k hk ↦ ?_
    · rw [mem_filter] at hx
      rw [mem_range]
      have hxlt := x.isLt
      omega
    · rw [mem_filter] at hx₁ hx₂
      exact Fin.ext (by omega)
    · rw [mem_range] at hk
      exact ⟨⟨3 * k + r, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
        by dsimp; omega⟩
  change H.degree v = m ^ 2
  rw [TauCeti.UniformHypergraph.degree_def]
  let r₀ := v.val % 3
  let r₁ := (r₀ + 1) % 3
  let r₂ := (r₀ + 2) % 3
  have hr₀ : r₀ < 3 := Nat.mod_lt v.val (by decide)
  have hr₁ : r₁ < 3 := Nat.mod_lt _ (by decide)
  have hr₂ : r₂ < 3 := Nat.mod_lt _ (by decide)
  have hr01 : r₀ ≠ r₁ := by omega
  have hr02 : r₀ ≠ r₂ := by omega
  have hr12 : r₁ ≠ r₂ := by omega
  have hcard_prod : #(P r₁ ×ˢ P r₂) = m ^ 2 := by
    rw [card_product, hP_card r₁ hr₁, hP_card r₂ hr₂, sq]
  rw [← hcard_prod]
  symm
  refine card_bij (fun p _ ↦ ({v, p.1, p.2} : Finset (Fin (3 * m))))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_) (fun e he ↦ ?_)
  · rcases mem_product.mp hp with ⟨ha, hb⟩
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    have hva : v ≠ p.1 := fun h ↦ hr01 (by dsimp [r₀]; rw [h]; exact ha')
    have hvb : v ≠ p.2 := fun h ↦ hr02 (by dsimp [r₀]; rw [h]; exact hb')
    have hab : p.1 ≠ p.2 := fun h ↦ hr12 (ha'.symm.trans (h ▸ hb'))
    refine TauCeti.UniformHypergraph.mem_incEdges_iff.mpr ⟨?_, mem_insert_self _ _⟩
    rw [TauCeti.UniformHypergraph.mem_balancedTripartite3_edges_iff]
    refine ⟨by rw [card_insert_of_notMem (by simp [hva, hvb]), card_pair hab], ?_⟩
    intro x hx y hy hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | (simp only [ha', hb'] at *; omega)
  · rcases mem_product.mp hp₁ with ⟨ha₁, hb₁⟩
    rcases mem_product.mp hp₂ with ⟨ha₂, hb₂⟩
    have ha₁' := (mem_filter.mp ha₁).2
    have hb₁' := (mem_filter.mp hb₁).2
    have ha₂' := (mem_filter.mp ha₂).2
    have hb₂' := (mem_filter.mp hb₂).2
    have ha_eq : p₁.1 = p₂.1 := by
      have hm : p₁.1 ∈ ({v, p₂.1, p₂.2} : Finset (Fin (3 * m))) :=
        hEq ▸ mem_insert_of_mem (mem_insert_self _ _)
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | h | h
      · exact absurd ((congrArg (fun x : Fin (3 * m) ↦ x.val % 3) h.symm).trans ha₁') hr01
      · exact h
      · exact absurd (ha₁'.symm.trans (h ▸ hb₂')) hr12
    have hb_eq : p₁.2 = p₂.2 := by
      have hm : p₁.2 ∈ ({v, p₂.1, p₂.2} : Finset (Fin (3 * m))) :=
        hEq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | h | h
      · exact absurd ((congrArg (fun x : Fin (3 * m) ↦ x.val % 3) h.symm).trans hb₁') hr02
      · exact absurd (hb₁'.symm.trans (h ▸ ha₂')) hr12.symm
      · exact h
    exact Prod.ext ha_eq hb_eq
  · rcases TauCeti.UniformHypergraph.mem_incEdges_iff.mp he with ⟨he_edges, hv_mem⟩
    rcases TauCeti.UniformHypergraph.mem_balancedTripartite3_edges_iff.mp he_edges with
      ⟨he_card, he_mod⟩
    have he_erase : #(e.erase v) = 2 := by rw [card_erase_of_mem hv_mem, he_card]
    obtain ⟨x, y, hxy, h_erase⟩ := card_eq_two.mp he_erase
    have hx_mem : x ∈ e := (mem_erase.mp (h_erase.symm ▸ mem_insert_self x {y})).2
    have hy_mem : y ∈ e :=
      (mem_erase.mp (h_erase.symm ▸ mem_insert_of_mem (mem_singleton_self y))).2
    have hxv : x ≠ v := (mem_erase.mp (h_erase.symm ▸ mem_insert_self x {y})).1
    have hyv : y ≠ v :=
      (mem_erase.mp (h_erase.symm ▸ mem_insert_of_mem (mem_singleton_self y))).1
    have hm_xv : x.val % 3 ≠ v.val % 3 := he_mod x hx_mem v hv_mem hxv
    have hm_yv : y.val % 3 ≠ v.val % 3 := he_mod y hy_mem v hv_mem hyv
    have hm_xy : x.val % 3 ≠ y.val % 3 := he_mod x hx_mem y hy_mem hxy
    have hx_cases : x.val % 3 = r₁ ∨ x.val % 3 = r₂ := by omega
    have he_eq : ∀ a b : Fin (3 * m), a ∈ e → b ∈ e → a ≠ b → a ≠ v → b ≠ v →
        ({v, a, b} : Finset (Fin (3 * m))) = e := fun a b haE hbE hab hav hbv ↦ by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · rw [he_card, card_insert_of_notMem (by simp [hav.symm, hbv.symm]), card_pair hab]
    rcases hx_cases with hx1 | hx2
    · have hy2 : y.val % 3 = r₂ := by omega
      exact ⟨(x, y), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx1⟩,
        mem_filter.mpr ⟨mem_univ _, hy2⟩⟩, he_eq x y hx_mem hy_mem hxy hxv hyv⟩
    · have hy1 : y.val % 3 = r₁ := by omega
      exact ⟨(y, x), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy1⟩,
        mem_filter.mpr ⟨mem_univ _, hx2⟩⟩, he_eq y x hy_mem hx_mem hxy.symm hyv hxv⟩

/-- The minimum degree of the nonempty balanced complete `3`-partite `3`-graph on `3 * m` vertices
equals `m ^ 2`. -/
theorem minDegree_balancedTripartite3_three_mul (m : ℕ) [Nonempty (Fin (3 * m))] :
    (TauCeti.UniformHypergraph.balancedTripartite3 (3 * m)).minDegree = m ^ 2 := by
  let H := TauCeti.UniformHypergraph.balancedTripartite3 (3 * m)
  obtain ⟨v₀⟩ := ‹Nonempty (Fin (3 * m))›
  refine le_antisymm ?_
    (TauCeti.UniformHypergraph.le_minDegree_of_forall_le_degree fun v ↦
      (degree_balancedTripartite3_three_mul m v).ge)
  exact (H.minDegree_le_degree v₀).trans (degree_balancedTripartite3_three_mul m v₀).le

/-- For every `m ≥ 1`, the balanced complete `3`-partite `3`-graph on `3 * m` vertices is
`F_5`-free, has minimum degree `m ^ 2`, strictly exceeds the `4 / 45` minimum-degree threshold
(`4 * (3 * m) ^ 2 < 45 * δ(H)`), and is `3`-partite. -/
theorem balancedTripartite3_three_mul_minDegree_gt (m : ℕ) (hm : 1 ≤ m) :
    let _ : Nonempty (Fin (3 * m)) := ⟨⟨0, by omega⟩⟩
    let H := TauCeti.UniformHypergraph.balancedTripartite3 (3 * m)
    ¬ TauCeti.UniformHypergraph.generalizedTriangle.Embeds H ∧
      H.minDegree = m ^ 2 ∧
      4 * (Fintype.card (Fin (3 * m))) ^ 2 < 45 * H.minDegree ∧
      H.IsTripartite3 := by
  intro _ H
  have hmin : H.minDegree = m ^ 2 := minDegree_balancedTripartite3_three_mul m
  refine ⟨TauCeti.UniformHypergraph.not_embeds_generalizedTriangle_balancedTripartite3 (3 * m),
    hmin, ?_, TauCeti.UniformHypergraph.isTripartite3_balancedTripartite3 (3 * m)⟩
  rw [Fintype.card_fin, hmin]
  have hm_pos : 0 < m * m := Nat.mul_pos (by omega) (by omega)
  nlinarith

end PaperLib.Combinatorics.ExtremalGraphTheory
