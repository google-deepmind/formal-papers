/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTriangleExtend
public import PaperLib.Combinatorics.Hypergraph.PSpectralRadius

import Mathlib.Tactic.Positivity

/-!
# Complete 3-Partite 3-Graphs, Their `p`-Spectral Radius, and Hypergraph Link/Shadow Graphs

This module develops complete $3$-partite $3$-uniform hypergraphs, their exact $p$-spectral
radius, and link and shadow simple graphs of uniform hypergraphs:

1. **Complete $3$-partite $3$-graphs and their $p$-spectral radius**:
   `TauCeti.UniformHypergraph.IsCompleteTripartite3`,
   `IsCompleteTripartite3.isTripartite3`, `IsCompleteTripartite3.isCancellative`,
   `isCompleteTripartite3_balancedTripartite3`,
   `IsCompleteTripartite3.isIso_balancedTripartite3_of_card_edges_eq`, and
   `IsCompleteTripartite3.pSpectralRadius_eq` (`λ^{(p)}(H) = (27 |E(H)|)^{1 - 1/p} / 9` for
   `1 < p`).
2. **Link and shadow simple graphs of uniform hypergraphs**:
   `TauCeti.UniformHypergraph.linkGraph`, `TauCeti.UniformHypergraph.shadowGraph`,
   `TauCeti.UniformHypergraph.card_edgeFinset_linkGraph`,
   triangle-freeness of link graphs (`IsCancellative.cliqueFree_three_linkGraph`), and edge
   disjointness of link graphs of adjacent vertices
   (`IsCancellative.disjoint_edgeFinset_linkGraph`).

## Main declarations

- `TauCeti.UniformHypergraph.IsCompleteTripartite3`, `isCompleteTripartite3_def`,
  `isCompleteTripartite3_iff`, `IsCompleteTripartite3.isTripartite3`,
  `IsCompleteTripartite3.isCancellative`, `isCompleteTripartite3_balancedTripartite3`,
  `IsCompleteTripartite3.isIso_balancedTripartite3_of_card_edges_eq`,
  `IsCompleteTripartite3.pSpectralRadius_eq`
- `TauCeti.UniformHypergraph.linkGraph`, `TauCeti.UniformHypergraph.linkGraph_def`,
  `TauCeti.UniformHypergraph.linkGraph_adj`,
  `TauCeti.UniformHypergraph.not_linkGraph_adj_self_left`,
  `TauCeti.UniformHypergraph.not_linkGraph_adj_self_right`,
  `TauCeti.UniformHypergraph.card_edgeFinset_linkGraph`
- `TauCeti.UniformHypergraph.shadowGraph`, `TauCeti.UniformHypergraph.shadowGraph_def`,
  `TauCeti.UniformHypergraph.shadowGraph_adj`
- `TauCeti.UniformHypergraph.IsCancellative.cliqueFree_three_linkGraph`,
  `TauCeti.UniformHypergraph.IsCancellative.disjoint_edgeFinset_linkGraph`

## References

- P. Keevash, J. Lenz, and D. Mubayi, *Spectral extremal problems for hypergraphs*, SIAM J.
  Discrete Math. **28** (2014), no. 4, 1838–1854.
- V. Nikiforov, *Analytic methods for uniform hypergraphs*, Linear Algebra Appl. **457**
  (2014), 455–535.
* Zhenyu Ni, Lele Liu, Liying Kang, *Spectral Tur\'an Type Problems on Cancellative
  Hypergraphs*, arXiv:2207.03271 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### 1. Complete 3-Partite 3-Graphs and Their `p`-Spectral Radius -/

section CompleteTripartite3

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A 3-uniform hypergraph `H` on `V` is **complete 3-partite** (`H.IsCompleteTripartite3`) if
there exists a vertex tripartition `(U₁, U₂, U₃)` of `V` whose cross triples form the exact
hyperedge set of `H`. -/
def IsCompleteTripartite3 (H : UniformHypergraph 3 V) : Prop :=
  ∃ U₁ U₂ U₃ : Finset V, IsTripartition U₁ U₂ U₃ ∧
    H.edges = (univ.powersetCard 3).filter (IsCrossTriple U₁ U₂ U₃)

/-- Definitional unfolding of `H.IsCompleteTripartite3`. -/
lemma isCompleteTripartite3_def (H : UniformHypergraph 3 V) :
    H.IsCompleteTripartite3 =
      (∃ U₁ U₂ U₃ : Finset V, IsTripartition U₁ U₂ U₃ ∧
        H.edges = (univ.powersetCard 3).filter (IsCrossTriple U₁ U₂ U₃)) := rfl

/-- Normal-form characterization of `H.IsCompleteTripartite3`. -/
@[simp, grind =]
lemma isCompleteTripartite3_iff {H : UniformHypergraph 3 V} :
    H.IsCompleteTripartite3 ↔
      ∃ U₁ U₂ U₃ : Finset V, IsTripartition U₁ U₂ U₃ ∧
        H.edges = (univ.powersetCard 3).filter (IsCrossTriple U₁ U₂ U₃) := Iff.rfl

/-- Every complete 3-partite 3-graph is tripartite. -/
theorem IsCompleteTripartite3.isTripartite3 {H : UniformHypergraph 3 V}
    (hH : H.IsCompleteTripartite3) : H.IsTripartite3 := by
  rcases isCompleteTripartite3_iff.mp hH with ⟨U₁, U₂, U₃, hpart, hedges⟩
  refine isTripartite3_iff.mpr ⟨U₁, U₂, U₃, hpart, fun e he ↦ ?_⟩
  rw [hedges, mem_filter] at he
  exact he.2

/-- Every complete 3-partite 3-graph is cancellative. -/
theorem IsCompleteTripartite3.isCancellative {H : UniformHypergraph 3 V}
    (hH : H.IsCompleteTripartite3) : H.IsCancellative :=
  (isCancellative_iff_not_embeds H).mpr
    ⟨not_embeds_generalizedTriangle_of_isTripartite3 hH.isTripartite3, fun hemb ↦ by
      rcases isTripartite3_iff.mp hH.isTripartite3 with ⟨U₁, U₂, U₃, hpart, hcross⟩
      rcases isTripartition_iff.mp hpart with ⟨d12, d13, d23, hunion⟩
      rcases (embeds_tetrahedronMinus3_iff H).mp hemb with
        ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3⟩
      have hc1 := isCrossTriple_iff.mp (hcross _ h1)
      have hc2 := isCrossTriple_iff.mp (hcross _ h2)
      have hc3 := isCrossTriple_iff.mp (hcross _ h3)
      have ha_not_in : ∀ U U' : Finset V, Disjoint U U' →
          #(({a, b, c} : Finset V) ∩ U) = 1 → #(({a, b, d} : Finset V) ∩ U) = 1 →
          #(({a, c, d} : Finset V) ∩ U) = 1 →
          #(({a, b, c} : Finset V) ∩ U') = 1 → #(({a, b, d} : Finset V) ∩ U') = 1 →
          #(({a, c, d} : Finset V) ∩ U') = 1 →
          a ∉ U := fun U U' dUU' hU1 hU2 hU3 hU'1 hU'2 hU'3 haU ↦ by
        have hnot_mem : ∀ x : V, x ≠ a → x ∈ ({a, b, c} : Finset V) → x ∉ U := fun x hxa hx hxU ↦ by
          have h2le : 2 ≤ #(({a, b, c} : Finset V) ∩ U) := by
            have hsub : ({a, x} : Finset V) ⊆ ({a, b, c} : Finset V) ∩ U := fun w hw ↦ by
              simp only [mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl
              exacts [mem_inter.mpr ⟨by simp, haU⟩, mem_inter.mpr ⟨hx, hxU⟩]
            exact (card_pair hxa.symm).symm.le.trans (card_le_card hsub)
          omega
        have hbU : b ∉ U := hnot_mem b hab.symm (by simp)
        have hcU : c ∉ U := hnot_mem c hac.symm (by simp)
        have hdU : d ∉ U := by
          intro hdU
          have h2le : 2 ≤ #(({a, b, d} : Finset V) ∩ U) := by
            have hsub : ({d, a} : Finset V) ⊆ ({a, b, d} : Finset V) ∩ U := fun w hw ↦ by
              simp only [mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl
              exacts [mem_inter.mpr ⟨by simp, hdU⟩, mem_inter.mpr ⟨by simp, haU⟩]
            exact (card_pair had.symm).symm.le.trans (card_le_card hsub)
          omega
        have haU' : a ∉ U' := Finset.disjoint_left.mp dUU' haU
        have hpair_U' : ∀ x y : V, x ≠ y → #(({a, x, y} : Finset V) ∩ U') = 1 →
            (x ∈ U' ∧ y ∉ U') ∨ (x ∉ U' ∧ y ∈ U') := fun x y hxy h1 ↦ by
          by_cases hxU' : x ∈ U' <;> by_cases hyU' : y ∈ U'
          · have h2le : 2 ≤ #(({a, x, y} : Finset V) ∩ U') := by
              have hsub : ({x, y} : Finset V) ⊆ ({a, x, y} : Finset V) ∩ U' := fun w hw ↦ by
                simp only [mem_insert, mem_singleton] at hw
                rcases hw with rfl | rfl
                exacts [mem_inter.mpr ⟨by simp, hxU'⟩, mem_inter.mpr ⟨by simp, hyU'⟩]
              exact (card_pair hxy).symm.le.trans (card_le_card hsub)
            omega
          · exact Or.inl ⟨hxU', hyU'⟩
          · exact Or.inr ⟨hxU', hyU'⟩
          · have hemp : ({a, x, y} : Finset V) ∩ U' = ∅ := by
              ext w
              simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
              rintro (rfl | rfl | rfl)
              exacts [haU', hxU', hyU']
            rw [hemp, card_empty] at h1; omega
        have pbc := hpair_U' b c hbc hU'1
        have pbd := hpair_U' b d hbd hU'2
        have pcd := hpair_U' c d hcd hU'3
        rcases pbc with ⟨hb, hc⟩ | ⟨hb, hc⟩ <;> rcases pbd with ⟨_, hd⟩ | ⟨_, hd⟩ <;>
          rcases pcd with ⟨hc2, hd2⟩ | ⟨hc2, hd2⟩ <;> contradiction
      have haU : a ∈ U₁ ∪ U₂ ∪ U₃ := hunion.symm ▸ mem_univ a
      simp only [mem_union] at haU
      rcases haU with (ha1 | ha2) | ha3
      exacts [ha_not_in U₁ U₂ d12 hc1.1 hc2.1 hc3.1 hc1.2.1 hc2.2.1 hc3.2.1 ha1,
        ha_not_in U₂ U₃ d23 hc1.2.1 hc2.2.1 hc3.2.1 hc1.2.2 hc2.2.2 hc3.2.2 ha2,
        ha_not_in U₃ U₁ d13.symm hc1.2.2 hc2.2.2 hc3.2.2 hc1.1 hc2.1 hc3.1 ha3]⟩

/-- The balanced complete tripartite 3-graph `balancedTripartite3 n` is complete 3-partite. -/
theorem isCompleteTripartite3_balancedTripartite3 (n : ℕ) :
    (balancedTripartite3 n).IsCompleteTripartite3 := by
  let P : ℕ → Finset (Fin n) := fun r ↦ univ.filter fun x ↦ x.val % 3 = r
  have hpart : IsTripartition (P 0) (P 1) (P 2) := isTripartition_iff.mpr
    ⟨Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [P, mem_filter] at h1 h2; omega,
     Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [P, mem_filter] at h1 h2; omega,
     Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [P, mem_filter] at h1 h2; omega,
     by ext x; simp only [P, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega⟩
  refine isCompleteTripartite3_iff.mpr ⟨P 0, P 1, P 2, hpart, ?_⟩
  ext e
  simp only [mem_balancedTripartite3_edges_iff, mem_filter, mem_powersetCard, subset_univ, true_and]
  refine ⟨fun ⟨hcard, hmod⟩ ↦ ⟨hcard, ?_⟩, fun ⟨hcard, hcr⟩ ↦ ⟨hcard, fun x hx y hy hxy ↦ ?_⟩⟩
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hcard
    have := hmod x (by simp) y (by simp) hxy
    have := hmod x (by simp) z (by simp) hxz
    have := hmod y (by simp) z (by simp) hyz
    have hpick : ∀ r < 3, ∃ v ∈ ({x, y, z} : Finset (Fin n)), v ∈ P r := fun r _ ↦ by
      by_cases hx : x.val % 3 = r; · exact ⟨x, by simp, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
      by_cases hy : y.val % 3 = r; · exact ⟨y, by simp, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
      exact ⟨z, by simp, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
    obtain ⟨a, ha_m, ha0⟩ := hpick 0 (by decide)
    obtain ⟨b, hb_m, hb1⟩ := hpick 1 (by decide)
    obtain ⟨c, hc_m, hc2⟩ := hpick 2 (by decide)
    have hab : a ≠ b := fun h ↦ by simp only [P, mem_filter] at ha0 hb1; omega
    have hac : a ≠ c := fun h ↦ by simp only [P, mem_filter] at ha0 hc2; omega
    have hbc : b ≠ c := fun h ↦ by simp only [P, mem_filter] at hb1 hc2; omega
    have heq : ({a, b, c} : Finset (Fin n)) = {x, y, z} :=
      eq_of_subset_of_card_le (fun w hw ↦ by
        simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl <;> assumption)
        (by rw [hcard, card_insert_of_notMem (by simp [hab, hac]), card_pair hbc])
    exact heq ▸ (isCrossTriple_iff_exists_mem hpart).mpr ⟨a, ha0, b, hb1, c, hc2, rfl⟩
  · obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := (isCrossTriple_iff_exists_mem hpart).mp hcr
    simp only [P, mem_filter] at ha hb hc
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> omega

/-- A complete 3-partite 3-graph on `Fin n` with `balancedTripartiteCount n` hyperedges is
isomorphic to `balancedTripartite3 n`. -/
theorem IsCompleteTripartite3.isIso_balancedTripartite3_of_card_edges_eq {n : ℕ}
    {H : UniformHypergraph 3 (Fin n)} (hH : H.IsCompleteTripartite3)
    (hcard : #H.edges = balancedTripartiteCount n) :
    H.IsIso (balancedTripartite3 n) :=
  isIso_balancedTripartite3_of_isTripartite3_card_edges_eq hH.isTripartite3 hcard

private lemma areEquivalent_of_mem_part {H : UniformHypergraph 3 V} {U₁ U₂ U₃ : Finset V}
    (hpart : IsTripartition U₁ U₂ U₃)
    (hedges : H.edges = (univ.powersetCard 3).filter (IsCrossTriple U₁ U₂ U₃))
    {u v : V} (huv : (u ∈ U₁ ∧ v ∈ U₁) ∨ (u ∈ U₂ ∧ v ∈ U₂) ∨ (u ∈ U₃ ∧ v ∈ U₃)) :
    H.AreEquivalent u v := by
  intro e he
  rw [hedges, mem_filter, mem_powersetCard] at he ⊢
  refine ⟨⟨subset_univ _, by simpa using he.1.2⟩, ?_⟩
  have hinter : ∀ U : Finset V, (u ∈ U ↔ v ∈ U) →
      #((e.map (Equiv.swap u v).toEmbedding) ∩ U) = #(e ∩ U) := fun U hiff ↦
    card_bij (fun x _ ↦ Equiv.swap u v x)
      (fun x hx ↦ by
        rcases mem_inter.mp hx with ⟨hxe, hxU⟩
        rcases Finset.mem_map.mp hxe with ⟨y, hye, rfl⟩
        rw [Equiv.coe_toEmbedding] at hxU
        rw [Equiv.coe_toEmbedding, Equiv.swap_apply_self]
        refine mem_inter.mpr ⟨hye, ?_⟩
        by_cases hyu : y = u
        · subst hyu; rw [Equiv.swap_apply_left] at hxU; exact hiff.mpr hxU
        · by_cases hyv : y = v
          · subst hyv; rw [Equiv.swap_apply_right] at hxU; exact hiff.mp hxU
          · rwa [Equiv.swap_apply_of_ne_of_ne hyu hyv] at hxU)
      (fun _ _ _ _ h ↦ (Equiv.swap u v).injective h)
      (fun y hy ↦ by
        rcases mem_inter.mp hy with ⟨hye, hyU⟩
        refine ⟨Equiv.swap u v y, mem_inter.mpr ⟨Finset.mem_map.mpr ⟨y, hye, rfl⟩, ?_⟩,
          Equiv.swap_apply_self u v y⟩
        by_cases hyu : y = u
        · subst hyu; rw [Equiv.swap_apply_left]; exact hiff.mp hyU
        · by_cases hyv : y = v
          · subst hyv; rw [Equiv.swap_apply_right]; exact hiff.mpr hyU
          · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]; exact hyU)
  rcases isTripartition_iff.mp hpart with ⟨d12, d13, d23, _⟩
  have h1 : u ∈ U₁ ↔ v ∈ U₁ := by
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · exact ⟨fun h ↦ absurd h (Finset.disjoint_right.mp d12 h1),
        fun h ↦ absurd h (Finset.disjoint_right.mp d12 h2)⟩
    · exact ⟨fun h ↦ absurd h (Finset.disjoint_right.mp d13 h1),
        fun h ↦ absurd h (Finset.disjoint_right.mp d13 h2)⟩
  have h2 : u ∈ U₂ ↔ v ∈ U₂ := by
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun h ↦ absurd h (Finset.disjoint_left.mp d12 h1),
        fun h ↦ absurd h (Finset.disjoint_left.mp d12 h2)⟩
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · exact ⟨fun h ↦ absurd h (Finset.disjoint_right.mp d23 h1),
        fun h ↦ absurd h (Finset.disjoint_right.mp d23 h2)⟩
  have h3 : u ∈ U₃ ↔ v ∈ U₃ := by
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun h ↦ absurd h (Finset.disjoint_left.mp d13 h1),
        fun h ↦ absurd h (Finset.disjoint_left.mp d13 h2)⟩
    · exact ⟨fun h ↦ absurd h (Finset.disjoint_left.mp d23 h1),
        fun h ↦ absurd h (Finset.disjoint_left.mp d23 h2)⟩
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
  rcases isCrossTriple_iff.mp he.2 with ⟨c1, c2, c3⟩
  exact isCrossTriple_iff.mpr ⟨(hinter U₁ h1).trans c1, (hinter U₂ h2).trans c2,
    (hinter U₃ h3).trans c3⟩

private lemma polyForm_completeTripartite3_of_const {H : UniformHypergraph 3 V}
    {U₁ U₂ U₃ : Finset V} (hpart : IsTripartition U₁ U₂ U₃)
    (hedges : H.edges = (univ.powersetCard 3).filter (IsCrossTriple U₁ U₂ U₃))
    {x : V → ℝ} {a₁ a₂ a₃ : ℝ}
    (hx1 : ∀ v ∈ U₁, x v = a₁) (hx2 : ∀ v ∈ U₂, x v = a₂) (hx3 : ∀ v ∈ U₃, x v = a₃) :
    H.polyForm x = 3 * ((#U₁ : ℝ) * (#U₂ : ℝ) * (#U₃ : ℝ) * (a₁ * a₂ * a₃)) := by
  rw [polyForm_def, hedges]
  have hbij : ∑ e ∈ (univ.powersetCard 3).filter (IsCrossTriple U₁ U₂ U₃), ∏ v ∈ e, x v =
      ∑ t ∈ (U₁ ×ˢ U₂) ×ˢ U₃, a₁ * a₂ * a₃ := by
    symm
    refine sum_bij (fun (t : (V × V) × V) _ ↦ ({t.1.1, t.1.2, t.2} : Finset V)) ?_ ?_ ?_ ?_
    · rintro ⟨⟨u, v⟩, w⟩ ht
      rcases mem_product.mp ht with ⟨huv, hw⟩; rcases mem_product.mp huv with ⟨hu, hv⟩
      rcases isTripartition_iff.mp hpart with ⟨d12, d13, d23, _⟩
      have h12 : u ≠ v := fun h ↦ Finset.disjoint_left.mp d12 hu (h ▸ hv)
      have h13 : u ≠ w := fun h ↦ Finset.disjoint_left.mp d13 hu (h ▸ hw)
      have h23 : v ≠ w := fun h ↦ Finset.disjoint_left.mp d23 hv (h ▸ hw)
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
        (isCrossTriple_iff_exists_mem hpart).mpr ⟨u, hu, v, hv, w, hw, rfl⟩⟩
      rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
    · rintro ⟨⟨u₁, v₁⟩, w₁⟩ ht₁ ⟨⟨u₂, v₂⟩, w₂⟩ ht₂ hEq
      rcases mem_product.mp ht₁ with ⟨huv₁, hw₁⟩; rcases mem_product.mp huv₁ with ⟨hu₁, hv₁⟩
      rcases mem_product.mp ht₂ with ⟨huv₂, hw₂⟩; rcases mem_product.mp huv₂ with ⟨hu₂, hv₂⟩
      rcases isTripartition_iff.mp hpart with ⟨d12, d13, d23, _⟩
      have hu_eq : u₁ = u₂ := by
        have hm : u₁ ∈ ({u₂, v₂, w₂} : Finset V) := hEq ▸ by simp
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        exacts [rfl, absurd hv₂ (Finset.disjoint_left.mp d12 hu₁),
          absurd hw₂ (Finset.disjoint_left.mp d13 hu₁)]
      have hv_eq : v₁ = v₂ := by
        have hm : v₁ ∈ ({u₂, v₂, w₂} : Finset V) := hEq ▸ by simp
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        exacts [absurd hu₂ (Finset.disjoint_right.mp d12 hv₁), rfl,
          absurd hw₂ (Finset.disjoint_left.mp d23 hv₁)]
      have hw_eq : w₁ = w₂ := by
        have hm : w₁ ∈ ({u₂, v₂, w₂} : Finset V) := hEq ▸ by simp
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        exacts [absurd hu₂ (Finset.disjoint_right.mp d13 hw₁),
          absurd hv₂ (Finset.disjoint_right.mp d23 hw₁), rfl]
      exact Prod.ext (Prod.ext hu_eq hv_eq) hw_eq
    · intro e he
      obtain ⟨u, hu, v, hv, w, hw, rfl⟩ :=
        (isCrossTriple_iff_exists_mem hpart).mp (mem_filter.mp he).2
      exact ⟨((u, v), w), mem_product.mpr ⟨mem_product.mpr ⟨hu, hv⟩, hw⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, w⟩ ht
      rcases mem_product.mp ht with ⟨huv, hw⟩; rcases mem_product.mp huv with ⟨hu, hv⟩
      rcases isTripartition_iff.mp hpart with ⟨d12, d13, d23, _⟩
      have h12 : u ≠ v := fun h ↦ Finset.disjoint_left.mp d12 hu (h ▸ hv)
      have h13 : u ≠ w := fun h ↦ Finset.disjoint_left.mp d13 hu (h ▸ hw)
      have h23 : v ≠ w := fun h ↦ Finset.disjoint_left.mp d23 hv (h ▸ hw)
      rw [prod_insert (by simp [h12, h13]), prod_pair h23, hx1 u hu, hx2 v hv, hx3 w hw, mul_assoc]
  rw [hbij, sum_const, card_product, card_product, nsmul_eq_mul]
  push_cast; ring

/-- **Exact `p`-spectral radius of complete 3-partite 3-graphs** (`1 < p`):
`λ^{(p)}(H) = (27 * #H.edges) ^ (1 - 1 / p) / 9`. -/
theorem IsCompleteTripartite3.pSpectralRadius_eq {p : ℝ} (hp : 1 < p)
    {H : UniformHypergraph 3 V} (hH : H.IsCompleteTripartite3) :
    H.pSpectralRadius p = ((27 : ℝ) * (#H.edges : ℝ)) ^ (1 - 1 / p) / 9 := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have h1p_pos : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp_pos).mpr hp)
  rcases isCompleteTripartite3_iff.mp hH with ⟨U₁, U₂, U₃, hpart, hedges⟩
  have hcardE : #H.edges = #U₁ * #U₂ * #U₃ := by
    rw [hedges, card_crossTriples_eq_mul_mul hpart]
  by_cases hemp : U₁ = ∅ ∨ U₂ = ∅ ∨ U₃ = ∅
  · have hE0 : H.edges = ∅ := by
      rw [← card_eq_zero, hcardE]
      rcases hemp with rfl | rfl | rfl <;> simp
    have hH0 : H = empty 3 V := by ext e; simp [hE0]
    rw [hH0, pSpectralRadius_empty, edges_empty, card_empty, Nat.cast_zero, mul_zero,
      Real.zero_rpow h1p_pos.ne', zero_div]
  · simp only [not_or, ne_empty_iff_nonempty] at hemp
    rcases hemp with ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, ⟨v₃, hv₃⟩⟩
    have : Nonempty V := ⟨v₁⟩
    rcases isTripartition_iff.mp hpart with ⟨d12, d13, d23, hunion⟩
    have hE_ne : H.edges.Nonempty := by
      rw [← card_pos, hcardE]
      exact Nat.mul_pos (Nat.mul_pos (card_pos.mpr ⟨v₁, hv₁⟩) (card_pos.mpr ⟨v₂, hv₂⟩))
        (card_pos.mpr ⟨v₃, hv₃⟩)
    have hlam_pos : 0 < H.pSpectralRadius p :=
      H.pSpectralRadius_pos_of_edges_nonempty (by decide) hp_pos hE_ne
    obtain ⟨x, hx_mem, hx_eq⟩ := H.exists_isMaxOn_polyForm_lpSphereNonneg hp_pos
    have heig : H.IsPEigenvector p x :=
      ⟨lpSphereNonneg_subset_lpSphere p V hx_mem, hx_eq⟩
    have hx_const1 : ∀ u ∈ U₁, x u = x v₁ := fun u hu ↦
      H.eq_of_areEquivalent_of_isPEigenvector_nonneg (by decide) hp hE_ne
        (areEquivalent_of_mem_part hpart hedges (Or.inl ⟨hu, hv₁⟩)) hx_mem.1 heig
    have hx_const2 : ∀ u ∈ U₂, x u = x v₂ := fun u hu ↦
      H.eq_of_areEquivalent_of_isPEigenvector_nonneg (by decide) hp hE_ne
        (areEquivalent_of_mem_part hpart hedges (Or.inr (Or.inl ⟨hu, hv₂⟩))) hx_mem.1 heig
    have hx_const3 : ∀ u ∈ U₃, x u = x v₃ := fun u hu ↦
      H.eq_of_areEquivalent_of_isPEigenvector_nonneg (by decide) hp hE_ne
        (areEquivalent_of_mem_part hpart hedges (Or.inr (Or.inr ⟨hu, hv₃⟩))) hx_mem.1 heig
    set n₁ : ℝ := (#U₁ : ℝ); set n₂ : ℝ := (#U₂ : ℝ); set n₃ : ℝ := (#U₃ : ℝ)
    set a₁ : ℝ := x v₁; set a₂ : ℝ := x v₂; set a₃ : ℝ := x v₃
    set lam : ℝ := H.pSpectralRadius p
    have hn1_pos : 0 < n₁ := Nat.cast_pos.mpr (card_pos.mpr ⟨v₁, hv₁⟩)
    have hn2_pos : 0 < n₂ := Nat.cast_pos.mpr (card_pos.mpr ⟨v₂, hv₂⟩)
    have hn3_pos : 0 < n₃ := Nat.cast_pos.mpr (card_pos.mpr ⟨v₃, hv₃⟩)
    have hlam_eq : lam = 3 * (n₁ * n₂ * n₃ * (a₁ * a₂ * a₃)) := by
      rw [← hx_eq, polyForm_completeTripartite3_of_const hpart hedges hx_const1 hx_const2 hx_const3]
    have ha1_pos : 0 < a₁ := by
      refine lt_of_le_of_ne (hx_mem.1 v₁) fun h0 ↦ ?_
      rw [← h0, zero_mul, zero_mul, mul_zero, mul_zero] at hlam_eq
      linarith
    have ha2_pos : 0 < a₂ := by
      refine lt_of_le_of_ne (hx_mem.1 v₂) fun h0 ↦ ?_
      rw [← h0, mul_zero, zero_mul, mul_zero, mul_zero] at hlam_eq
      linarith
    have ha3_pos : 0 < a₃ := by
      refine lt_of_le_of_ne (hx_mem.1 v₃) fun h0 ↦ ?_
      rw [← h0, mul_zero, mul_zero, mul_zero] at hlam_eq
      linarith
    have hsum_parts : n₁ * a₁ ^ p + n₂ * a₂ ^ p + n₃ * a₃ ^ p = 1 := by
      have h1 := hx_mem.2
      rw [← hunion, sum_union (disjoint_union_left.mpr ⟨d13, d23⟩), sum_union d12] at h1
      have hs1 : ∑ u ∈ U₁, x u ^ p = n₁ * a₁ ^ p := by
        rw [sum_congr rfl fun u hu ↦ by rw [hx_const1 u hu], sum_const, nsmul_eq_mul]
      have hs2 : ∑ u ∈ U₂, x u ^ p = n₂ * a₂ ^ p := by
        rw [sum_congr rfl fun u hu ↦ by rw [hx_const2 u hu], sum_const, nsmul_eq_mul]
      have hs3 : ∑ u ∈ U₃, x u ^ p = n₃ * a₃ ^ p := by
        rw [sum_congr rfl fun u hu ↦ by rw [hx_const3 u hu], sum_const, nsmul_eq_mul]
      rw [hs1, hs2, hs3] at h1; exact h1
    have heig1 : lam * a₁ ^ (p - 1) = n₂ * n₃ * (a₂ * a₃) := by
      have h := H.eigenequation_of_isPEigenvector_nonneg (by decide) hp_pos hx_mem.1 heig ha1_pos
      have hbij : ∑ e ∈ H.incEdges v₁, ∏ v ∈ e.erase v₁, x v = ∑ t ∈ U₂ ×ˢ U₃, a₂ * a₃ := by
        symm
        refine sum_bij (fun (t : V × V) _ ↦ ({v₁, t.1, t.2} : Finset V)) ?_ ?_ ?_ ?_
        · rintro ⟨u, w⟩ ht; rcases mem_product.mp ht with ⟨hu, hw⟩
          have h12 : v₁ ≠ u := fun h ↦ Finset.disjoint_left.mp d12 hv₁ (h ▸ hu)
          have h13 : v₁ ≠ w := fun h ↦ Finset.disjoint_left.mp d13 hv₁ (h ▸ hw)
          have h23 : u ≠ w := fun h ↦ Finset.disjoint_left.mp d23 hu (h ▸ hw)
          refine mem_incEdges_iff.mpr ⟨?_, by simp⟩
          rw [hedges]; refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
            (isCrossTriple_iff_exists_mem hpart).mpr ⟨v₁, hv₁, u, hu, w, hw, rfl⟩⟩
          rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
        · rintro ⟨u₁, w₁⟩ ht₁ ⟨u₂, w₂⟩ ht₂ hEq
          rcases mem_product.mp ht₁ with ⟨hu₁, hw₁⟩; rcases mem_product.mp ht₂ with ⟨hu₂, hw₂⟩
          have hu_eq : u₁ = u₂ := by
            have hm : u₁ ∈ ({v₁, u₂, w₂} : Finset V) := hEq ▸ by simp
            simp only [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            exacts [absurd hu₁ (Finset.disjoint_left.mp d12 hv₁), rfl,
              absurd hw₂ (Finset.disjoint_left.mp d23 hu₁)]
          have hw_eq : w₁ = w₂ := by
            have hm : w₁ ∈ ({v₁, u₂, w₂} : Finset V) := hEq ▸ by simp
            simp only [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            exacts [absurd hw₁ (Finset.disjoint_left.mp d13 hv₁),
              absurd hu₂ (Finset.disjoint_right.mp d23 hw₁), rfl]
          exact Prod.ext hu_eq hw_eq
        · intro e he
          rcases mem_incEdges_iff.mp he with ⟨heH, hv1e⟩
          rw [hedges] at heH
          obtain ⟨u, hu, w, hw, z, hz, rfl⟩ :=
            (isCrossTriple_iff_exists_mem hpart).mp (mem_filter.mp heH).2
          have hu_eq : u = v₁ := by
            simp only [mem_insert, mem_singleton] at hv1e
            rcases hv1e with rfl | rfl | rfl
            exacts [rfl, absurd hw (Finset.disjoint_left.mp d12 hv₁),
              absurd hz (Finset.disjoint_left.mp d13 hv₁)]
          subst hu_eq
          exact ⟨(w, z), mem_product.mpr ⟨hw, hz⟩, rfl⟩
        · rintro ⟨u, w⟩ ht; rcases mem_product.mp ht with ⟨hu, hw⟩
          have h12 : v₁ ≠ u := fun h ↦ Finset.disjoint_left.mp d12 hv₁ (h ▸ hu)
          have h13 : v₁ ≠ w := fun h ↦ Finset.disjoint_left.mp d13 hv₁ (h ▸ hw)
          have h23 : u ≠ w := fun h ↦ Finset.disjoint_left.mp d23 hu (h ▸ hw)
          have her : ({v₁, u, w} : Finset V).erase v₁ = {u, w} := by
            ext z; simp only [mem_erase, mem_insert, mem_singleton]
            refine ⟨fun ⟨hz1, hz⟩ ↦ hz.resolve_left hz1, fun hz ↦ ?_⟩
            rcases hz with rfl | rfl
            exacts [⟨h12.symm, Or.inr (Or.inl rfl)⟩, ⟨h13.symm, Or.inr (Or.inr rfl)⟩]
          rw [her, prod_pair h23, hx_const2 u hu, hx_const3 w hw]
      rw [hbij, sum_const, card_product, nsmul_eq_mul] at h
      push_cast at h; exact h
    have heig2 : lam * a₂ ^ (p - 1) = n₁ * n₃ * (a₁ * a₃) := by
      have h := H.eigenequation_of_isPEigenvector_nonneg (by decide) hp_pos hx_mem.1 heig ha2_pos
      have hbij : ∑ e ∈ H.incEdges v₂, ∏ v ∈ e.erase v₂, x v = ∑ t ∈ U₁ ×ˢ U₃, a₁ * a₃ := by
        symm
        refine sum_bij (fun (t : V × V) _ ↦ ({t.1, v₂, t.2} : Finset V)) ?_ ?_ ?_ ?_
        · rintro ⟨u, w⟩ ht; rcases mem_product.mp ht with ⟨hu, hw⟩
          have h12 : u ≠ v₂ := fun h ↦ Finset.disjoint_left.mp d12 hu (h ▸ hv₂)
          have h13 : u ≠ w := fun h ↦ Finset.disjoint_left.mp d13 hu (h ▸ hw)
          have h23 : v₂ ≠ w := fun h ↦ Finset.disjoint_left.mp d23 hv₂ (h ▸ hw)
          refine mem_incEdges_iff.mpr ⟨?_, by simp⟩
          rw [hedges]; refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
            (isCrossTriple_iff_exists_mem hpart).mpr ⟨u, hu, v₂, hv₂, w, hw, rfl⟩⟩
          rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
        · rintro ⟨u₁, w₁⟩ ht₁ ⟨u₂, w₂⟩ ht₂ hEq
          rcases mem_product.mp ht₁ with ⟨hu₁, hw₁⟩; rcases mem_product.mp ht₂ with ⟨hu₂, hw₂⟩
          have hu_eq : u₁ = u₂ := by
            have hm : u₁ ∈ ({u₂, v₂, w₂} : Finset V) := hEq ▸ by simp
            simp only [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            exacts [rfl, absurd hv₂ (Finset.disjoint_left.mp d12 hu₁),
              absurd hw₂ (Finset.disjoint_left.mp d13 hu₁)]
          have hw_eq : w₁ = w₂ := by
            have hm : w₁ ∈ ({u₂, v₂, w₂} : Finset V) := hEq ▸ by simp
            simp only [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            exacts [absurd hu₂ (Finset.disjoint_right.mp d13 hw₁),
              absurd hw₁ (Finset.disjoint_left.mp d23 hv₂), rfl]
          exact Prod.ext hu_eq hw_eq
        · intro e he
          rcases mem_incEdges_iff.mp he with ⟨heH, hv2e⟩
          rw [hedges] at heH
          obtain ⟨u, hu, w, hw, z, hz, rfl⟩ :=
            (isCrossTriple_iff_exists_mem hpart).mp (mem_filter.mp heH).2
          have hw_eq : w = v₂ := by
            simp only [mem_insert, mem_singleton] at hv2e
            rcases hv2e with rfl | rfl | rfl
            exacts [absurd hv₂ (Finset.disjoint_left.mp d12 hu), rfl,
              absurd hz (Finset.disjoint_left.mp d23 hv₂)]
          subst hw_eq
          exact ⟨(u, z), mem_product.mpr ⟨hu, hz⟩, rfl⟩
        · rintro ⟨u, w⟩ ht; rcases mem_product.mp ht with ⟨hu, hw⟩
          have h12 : u ≠ v₂ := fun h ↦ Finset.disjoint_left.mp d12 hu (h ▸ hv₂)
          have h13 : u ≠ w := fun h ↦ Finset.disjoint_left.mp d13 hu (h ▸ hw)
          have h23 : v₂ ≠ w := fun h ↦ Finset.disjoint_left.mp d23 hv₂ (h ▸ hw)
          have her : ({u, v₂, w} : Finset V).erase v₂ = {u, w} := by
            ext z; simp only [mem_erase, mem_insert, mem_singleton]
            refine ⟨fun ⟨hz2, hz⟩ ↦ ?_, fun hz ↦ ?_⟩
            · rcases hz with rfl | rfl | rfl; exacts [Or.inl rfl, absurd rfl hz2, Or.inr rfl]
            · rcases hz with rfl | rfl; exacts [⟨h12, Or.inl rfl⟩, ⟨h23.symm, Or.inr (Or.inr rfl)⟩]
          rw [her, prod_pair h13, hx_const1 u hu, hx_const3 w hw]
      rw [hbij, sum_const, card_product, nsmul_eq_mul] at h
      push_cast at h; exact h
    have heig3 : lam * a₃ ^ (p - 1) = n₁ * n₂ * (a₁ * a₂) := by
      have h := H.eigenequation_of_isPEigenvector_nonneg (by decide) hp_pos hx_mem.1 heig ha3_pos
      have hbij : ∑ e ∈ H.incEdges v₃, ∏ v ∈ e.erase v₃, x v = ∑ t ∈ U₁ ×ˢ U₂, a₁ * a₂ := by
        symm
        refine sum_bij (fun (t : V × V) _ ↦ ({t.1, t.2, v₃} : Finset V)) ?_ ?_ ?_ ?_
        · rintro ⟨u, w⟩ ht; rcases mem_product.mp ht with ⟨hu, hw⟩
          have h12 : u ≠ w := fun h ↦ Finset.disjoint_left.mp d12 hu (h ▸ hw)
          have h13 : u ≠ v₃ := fun h ↦ Finset.disjoint_left.mp d13 hu (h ▸ hv₃)
          have h23 : w ≠ v₃ := fun h ↦ Finset.disjoint_left.mp d23 hw (h ▸ hv₃)
          refine mem_incEdges_iff.mpr ⟨?_, by simp⟩
          rw [hedges]; refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
            (isCrossTriple_iff_exists_mem hpart).mpr ⟨u, hu, w, hw, v₃, hv₃, rfl⟩⟩
          rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
        · rintro ⟨u₁, w₁⟩ ht₁ ⟨u₂, w₂⟩ ht₂ hEq
          rcases mem_product.mp ht₁ with ⟨hu₁, hw₁⟩; rcases mem_product.mp ht₂ with ⟨hu₂, hw₂⟩
          have hu_eq : u₁ = u₂ := by
            have hm : u₁ ∈ ({u₂, w₂, v₃} : Finset V) := hEq ▸ by simp
            simp only [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            exacts [rfl, absurd hw₂ (Finset.disjoint_left.mp d12 hu₁),
              absurd hv₃ (Finset.disjoint_left.mp d13 hu₁)]
          have hw_eq : w₁ = w₂ := by
            have hm : w₁ ∈ ({u₂, w₂, v₃} : Finset V) := hEq ▸ by simp
            simp only [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            exacts [absurd hu₂ (Finset.disjoint_right.mp d12 hw₁), rfl,
              absurd hv₃ (Finset.disjoint_left.mp d23 hw₁)]
          exact Prod.ext hu_eq hw_eq
        · intro e he
          rcases mem_incEdges_iff.mp he with ⟨heH, hv3e⟩
          rw [hedges] at heH
          obtain ⟨u, hu, w, hw, z, hz, rfl⟩ :=
            (isCrossTriple_iff_exists_mem hpart).mp (mem_filter.mp heH).2
          have hz_eq : z = v₃ := by
            simp only [mem_insert, mem_singleton] at hv3e
            rcases hv3e with rfl | rfl | rfl
            exacts [absurd hv₃ (Finset.disjoint_left.mp d13 hu),
              absurd hv₃ (Finset.disjoint_left.mp d23 hw), rfl]
          subst hz_eq
          exact ⟨(u, w), mem_product.mpr ⟨hu, hw⟩, rfl⟩
        · rintro ⟨u, w⟩ ht; rcases mem_product.mp ht with ⟨hu, hw⟩
          have h12 : u ≠ w := fun h ↦ Finset.disjoint_left.mp d12 hu (h ▸ hw)
          have h13 : u ≠ v₃ := fun h ↦ Finset.disjoint_left.mp d13 hu (h ▸ hv₃)
          have h23 : w ≠ v₃ := fun h ↦ Finset.disjoint_left.mp d23 hw (h ▸ hv₃)
          have her : ({u, w, v₃} : Finset V).erase v₃ = {u, w} := by
            ext z; simp only [mem_erase, mem_insert, mem_singleton]
            refine ⟨fun ⟨hz3, hz⟩ ↦ ?_, fun hz ↦ ?_⟩
            · rcases hz with rfl | rfl | rfl; exacts [Or.inl rfl, Or.inr rfl, absurd rfl hz3]
            · rcases hz with rfl | rfl; exacts [⟨h13, Or.inl rfl⟩, ⟨h23, Or.inr (Or.inl rfl)⟩]
          rw [her, prod_pair h12, hx_const1 u hu, hx_const2 w hw]
      rw [hbij, sum_const, card_product, nsmul_eq_mul] at h
      push_cast at h; exact h
    have hlam_ne : lam ≠ 0 := hlam_pos.ne'
    have hprod1_eq : n₁ * a₁ ^ p = 1 / 3 := by
      have ha1p : a₁ ^ p = a₁ ^ (p - 1) * a₁ := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add ha1_pos, Real.rpow_one]
      calc n₁ * a₁ ^ p = n₁ * (lam * a₁ ^ (p - 1)) * a₁ / lam := by
            rw [ha1p]; field_simp [hlam_ne]
        _ = n₁ * (n₂ * n₃ * (a₂ * a₃)) * a₁ / lam := by rw [heig1]
        _ = (3 * (n₁ * n₂ * n₃ * (a₁ * a₂ * a₃))) / (3 * lam) := by ring
        _ = lam / (3 * lam) := by rw [← hlam_eq]
        _ = 1 / 3 := by field_simp [hlam_ne]
    have hprod2_eq : n₂ * a₂ ^ p = 1 / 3 := by
      have ha2p : a₂ ^ p = a₂ ^ (p - 1) * a₂ := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add ha2_pos, Real.rpow_one]
      calc n₂ * a₂ ^ p = n₂ * (lam * a₂ ^ (p - 1)) * a₂ / lam := by
            rw [ha2p]; field_simp [hlam_ne]
        _ = n₂ * (n₁ * n₃ * (a₁ * a₃)) * a₂ / lam := by rw [heig2]
        _ = (3 * (n₁ * n₂ * n₃ * (a₁ * a₂ * a₃))) / (3 * lam) := by ring
        _ = lam / (3 * lam) := by rw [← hlam_eq]
        _ = 1 / 3 := by field_simp [hlam_ne]
    have hprod3_eq : n₃ * a₃ ^ p = 1 / 3 := by
      have ha3p : a₃ ^ p = a₃ ^ (p - 1) * a₃ := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add ha3_pos, Real.rpow_one]
      calc n₃ * a₃ ^ p = n₃ * (lam * a₃ ^ (p - 1)) * a₃ / lam := by
            rw [ha3p]; field_simp [hlam_ne]
        _ = n₃ * (n₁ * n₂ * (a₁ * a₂)) * a₃ / lam := by rw [heig3]
        _ = (3 * (n₁ * n₂ * n₃ * (a₁ * a₂ * a₃))) / (3 * lam) := by ring
        _ = lam / (3 * lam) := by rw [← hlam_eq]
        _ = 1 / 3 := by field_simp [hlam_ne]
    have ha1_eq : a₁ = (3 * n₁) ^ (-(1 : ℝ) / p) := by
      have h1 : a₁ ^ p = (3 * n₁)⁻¹ := by
        field_simp [hn1_pos.ne'] at hprod1_eq ⊢; linarith
      calc a₁ = (a₁ ^ p) ^ ((1 : ℝ) / p) := by
            rw [← Real.rpow_mul ha1_pos.le, mul_one_div_cancel hp_ne, Real.rpow_one]
        _ = ((3 * n₁)⁻¹) ^ ((1 : ℝ) / p) := by rw [h1]
        _ = (3 * n₁) ^ (-(1 : ℝ) / p) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_mul (by positivity)]; congr 1; ring
    have ha2_eq : a₂ = (3 * n₂) ^ (-(1 : ℝ) / p) := by
      have h1 : a₂ ^ p = (3 * n₂)⁻¹ := by
        have : n₂ * a₂ ^ p = 1 / 3 := by linarith
        field_simp [hn2_pos.ne'] at this ⊢; linarith
      calc a₂ = (a₂ ^ p) ^ ((1 : ℝ) / p) := by
            rw [← Real.rpow_mul ha2_pos.le, mul_one_div_cancel hp_ne, Real.rpow_one]
        _ = ((3 * n₂)⁻¹) ^ ((1 : ℝ) / p) := by rw [h1]
        _ = (3 * n₂) ^ (-(1 : ℝ) / p) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_mul (by positivity)]; congr 1; ring
    have ha3_eq : a₃ = (3 * n₃) ^ (-(1 : ℝ) / p) := by
      have h1 : a₃ ^ p = (3 * n₃)⁻¹ := by
        have : n₃ * a₃ ^ p = 1 / 3 := by linarith
        field_simp [hn3_pos.ne'] at this ⊢; linarith
      calc a₃ = (a₃ ^ p) ^ ((1 : ℝ) / p) := by
            rw [← Real.rpow_mul ha3_pos.le, mul_one_div_cancel hp_ne, Real.rpow_one]
        _ = ((3 * n₃)⁻¹) ^ ((1 : ℝ) / p) := by rw [h1]
        _ = (3 * n₃) ^ (-(1 : ℝ) / p) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_mul (by positivity)]; congr 1; ring
    have hE_cast : (#H.edges : ℝ) = n₁ * n₂ * n₃ := by
      rw [hcardE]; push_cast; ring
    have hpos_prod : 0 < 27 * (n₁ * n₂ * n₃) := by positivity
    rw [hE_cast]
    calc lam = 3 * (n₁ * n₂ * n₃ * (a₁ * a₂ * a₃)) := hlam_eq
      _ = 3 * (n₁ * n₂ * n₃ * ((3 * n₁) ^ (-(1 : ℝ) / p) *
            (3 * n₂) ^ (-(1 : ℝ) / p) * (3 * n₃) ^ (-(1 : ℝ) / p))) := by
          rw [ha1_eq, ha2_eq, ha3_eq]
      _ = 3 * (n₁ * n₂ * n₃ * ((27 * (n₁ * n₂ * n₃)) ^ (-(1 : ℝ) / p))) := by
          have hmul1 : (3 * n₁) ^ (-(1 : ℝ) / p) * (3 * n₂) ^ (-(1 : ℝ) / p) =
              ((3 * n₁) * (3 * n₂)) ^ (-(1 : ℝ) / p) :=
            (Real.mul_rpow (by positivity) (by positivity)).symm
          have hmul2 : ((3 * n₁) * (3 * n₂)) ^ (-(1 : ℝ) / p) * (3 * n₃) ^ (-(1 : ℝ) / p) =
              (((3 * n₁) * (3 * n₂)) * (3 * n₃)) ^ (-(1 : ℝ) / p) :=
            (Real.mul_rpow (by positivity) (by positivity)).symm
          have h27 : ((3 * n₁) * (3 * n₂)) * (3 * n₃) = 27 * (n₁ * n₂ * n₃) := by ring
          rw [hmul1, hmul2, h27]
      _ = (27 * (n₁ * n₂ * n₃)) * (27 * (n₁ * n₂ * n₃)) ^ (-(1 : ℝ) / p) / 9 := by ring
      _ = ((27 * (n₁ * n₂ * n₃)) ^ (1 : ℝ) * (27 * (n₁ * n₂ * n₃)) ^ (-(1 : ℝ) / p)) / 9 := by
          rw [Real.rpow_one]
      _ = (27 * (n₁ * n₂ * n₃)) ^ ((1 : ℝ) + -(1 : ℝ) / p) / 9 := by
          rw [← Real.rpow_add hpos_prod]
      _ = (27 * (n₁ * n₂ * n₃)) ^ (1 - 1 / p) / 9 := by
          congr 2; ring

end CompleteTripartite3

/-! ### 2. Link and Shadow Simple Graphs of Uniform Hypergraphs -/

section LinkAndShadow

variable {V : Type*} [DecidableEq V]

/-- The **link simple graph** `L_H(v)` of a vertex `v` in a 3-uniform hypergraph `H`: two
vertices `a ≠ b` are adjacent iff `{v, a, b} ∈ H.edges`. -/
def linkGraph (H : UniformHypergraph 3 V) (v : V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ({v, a, b} : Finset V) ∈ H.edges
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    convert h.2 using 1; ext w; simp only [mem_insert, mem_singleton]; tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `H.linkGraph v`. -/
lemma linkGraph_def (H : UniformHypergraph 3 V) (v : V) :
    (H.linkGraph v).Adj = fun a b ↦ a ≠ b ∧ ({v, a, b} : Finset V) ∈ H.edges := rfl

/-- Adjacency characterization in `H.linkGraph v`. -/
@[simp, grind =]
lemma linkGraph_adj {H : UniformHypergraph 3 V} {v a b : V} :
    (H.linkGraph v).Adj a b ↔ a ≠ b ∧ ({v, a, b} : Finset V) ∈ H.edges := Iff.rfl

/-- No vertex is adjacent to `v` in `H.linkGraph v`. -/
lemma not_linkGraph_adj_self_left (H : UniformHypergraph 3 V) (v b : V) :
    ¬ (H.linkGraph v).Adj v b := by
  rintro ⟨hvb, he⟩
  have hcard := H.edge_card _ he
  have hle : #({v, v, b} : Finset V) ≤ 2 := by
    rw [insert_eq_of_mem (by simp)]; exact (card_pair hvb).le
  omega

/-- No vertex is adjacent to `v` on the right in `H.linkGraph v`. -/
lemma not_linkGraph_adj_self_right (H : UniformHypergraph 3 V) (v a : V) :
    ¬ (H.linkGraph v).Adj a v :=
  fun h ↦ H.not_linkGraph_adj_self_left v a h.symm

/-- The number of edges of `H.linkGraph v` equals `H.degree v`. -/
theorem card_edgeFinset_linkGraph [Fintype V] (H : UniformHypergraph 3 V) (v : V)
    [DecidableRel (H.linkGraph v).Adj] :
    #(H.linkGraph v).edgeFinset = H.degree v := by
  rw [degree_def]
  refine card_bij (fun e _ ↦ insert v e.toFinset) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with | _ a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, linkGraph_adj] at he
    rw [Sym2.toFinset_mk_eq]
    exact mem_incEdges_iff.mpr ⟨he.2, by simp⟩
  · intro e₁ he₁ e₂ he₂ hEq
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, linkGraph_adj] at he₁ he₂
    rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at hEq
    have hv1 : v ∉ ({a₁, b₁} : Finset V) := by
      simp only [mem_insert, mem_singleton]; rintro (rfl | rfl)
      · exact H.not_linkGraph_adj_self_left v b₁ he₁
      · exact H.not_linkGraph_adj_self_right v a₁ he₁
    have hv2 : v ∉ ({a₂, b₂} : Finset V) := by
      simp only [mem_insert, mem_singleton]; rintro (rfl | rfl)
      · exact H.not_linkGraph_adj_self_left v b₂ he₂
      · exact H.not_linkGraph_adj_self_right v a₂ he₂
    have her : ({a₁, b₁} : Finset V) = {a₂, b₂} := by
      have := congrArg (·.erase v) hEq
      rwa [erase_insert hv1, erase_insert hv2] at this
    rw [Sym2.eq_iff]
    have ha1 : a₁ ∈ ({a₂, b₂} : Finset V) := her ▸ by simp
    have hb1 : b₁ ∈ ({a₂, b₂} : Finset V) := her ▸ by simp
    simp only [mem_insert, mem_singleton] at ha1 hb1
    rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
    · exact absurd rfl he₁.1
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl he₁.1
  · intro e he
    rcases mem_incEdges_iff.mp he with ⟨heH, hve⟩
    obtain ⟨a, b, hab, her⟩ := card_eq_two.mp (by rw [card_erase_of_mem hve, H.edge_card e heH])
    have he_eq : ({v, a, b} : Finset V) = e := by
      rw [← insert_erase hve, her]
    refine ⟨s(a, b), ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, linkGraph_adj]
      exact ⟨hab, he_eq.symm ▸ heH⟩
    · simp only [Sym2.toFinset_mk_eq]; exact he_eq

/-- The **shadow simple graph** `∂(H)` of an `r`-uniform hypergraph `H`: two distinct vertices
`u ≠ v` are adjacent iff `{u, v}` is contained in some hyperedge of `H`. -/
def shadowGraph {r : ℕ} (H : UniformHypergraph r V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ H.edges, ({u, v} : Finset V) ⊆ e
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    rcases h.2 with ⟨e, he, hsub⟩
    exact ⟨e, he, fun w hw ↦ hsub (by simp only [mem_insert, mem_singleton] at hw ⊢; tauto)⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `H.shadowGraph`. -/
lemma shadowGraph_def {r : ℕ} (H : UniformHypergraph r V) :
    H.shadowGraph.Adj = fun u v ↦ u ≠ v ∧ ∃ e ∈ H.edges, ({u, v} : Finset V) ⊆ e := rfl

/-- Adjacency characterization in `H.shadowGraph`. -/
@[simp, grind =]
lemma shadowGraph_adj {r : ℕ} {H : UniformHypergraph r V} {u v : V} :
    H.shadowGraph.Adj u v ↔ u ≠ v ∧ ∃ e ∈ H.edges, ({u, v} : Finset V) ⊆ e := Iff.rfl

/-- In a cancellative 3-graph `H`, every link graph `H.linkGraph v` is triangle-free. -/
theorem IsCancellative.cliqueFree_three_linkGraph {H : UniformHypergraph 3 V}
    (hcan : H.IsCancellative) (v : V) :
    (H.linkGraph v).CliqueFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp ht.card_eq
  have hcl := ht.isClique
  have hab_e : ({v, a, b} : Finset V) ∈ H.edges :=
    (hcl (by simp) (by simp) hab).2
  have hac_e : ({v, a, c} : Finset V) ∈ H.edges :=
    (hcl (by simp) (by simp) hac).2
  have hbc_e : ({v, b, c} : Finset V) ∈ H.edges :=
    (hcl (by simp) (by simp) hbc).2
  have hva : v ≠ a := fun h ↦ by
    subst h; exact H.not_linkGraph_adj_self_left v b (hcl (by simp) (by simp) hab)
  have hvb : v ≠ b := fun h ↦ by
    subst h; exact H.not_linkGraph_adj_self_right v a (hcl (by simp) (by simp) hab)
  have hvc : v ≠ c := fun h ↦ by
    subst h; exact H.not_linkGraph_adj_self_right v a (hcl (by simp) (by simp) hac)
  refine (isCancellative_def H).mp hcan ({v, a, b} : Finset V) hab_e
    ({v, a, c} : Finset V) hac_e ({v, b, c} : Finset V) hbc_e ?_ ?_
  · intro hEq
    have hb : b ∈ ({v, a, c} : Finset V) := hEq ▸ by simp
    simp [hvb.symm, hab.symm, hbc] at hb
  · intro x hx
    rw [mem_symmDiff] at hx
    simp only [mem_insert, mem_singleton] at hx ⊢
    rcases hx with ⟨rfl | rfl | rfl, hnot⟩ | ⟨rfl | rfl | rfl, hnot⟩ <;> simp_all

/-- In a cancellative 3-graph `H`, if `u` and `v` are adjacent in `H.shadowGraph`, then
`H.linkGraph u` and `H.linkGraph v` are edge-disjoint. -/
theorem IsCancellative.disjoint_edgeFinset_linkGraph [Fintype V] {H : UniformHypergraph 3 V}
    (hcan : H.IsCancellative) {u v : V} (hadj : H.shadowGraph.Adj u v)
    [DecidableRel (H.linkGraph u).Adj] [DecidableRel (H.linkGraph v).Adj] :
    Disjoint (H.linkGraph u).edgeFinset (H.linkGraph v).edgeFinset := by
  refine Finset.disjoint_left.mpr fun e heu hev ↦ ?_
  induction e using Sym2.ind with | _ a b =>
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, linkGraph_adj] at heu hev
  rcases hadj with ⟨huv, e₁, he₁, hsub₁⟩
  have hua : u ≠ a := fun h ↦ by subst h; exact H.not_linkGraph_adj_self_left u b heu
  have hub : u ≠ b := fun h ↦ by subst h; exact H.not_linkGraph_adj_self_right u a heu
  have hva : v ≠ a := fun h ↦ by subst h; exact H.not_linkGraph_adj_self_left v b hev
  have hvb : v ≠ b := fun h ↦ by subst h; exact H.not_linkGraph_adj_self_right v a hev
  refine (isCancellative_def H).mp hcan ({u, a, b} : Finset V) heu.2
    ({v, a, b} : Finset V) hev.2 e₁ he₁ ?_ ?_
  · intro hEq
    have hu : u ∈ ({v, a, b} : Finset V) := hEq ▸ by simp
    simp [huv, hua, hub] at hu
  · intro x hx
    rw [mem_symmDiff] at hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with ⟨rfl | rfl | rfl, hnot⟩ | ⟨rfl | rfl | rfl, hnot⟩
    · exact hsub₁ (by simp)
    · exact absurd (Or.inr (Or.inl rfl)) hnot
    · exact absurd (Or.inr (Or.inr rfl)) hnot
    · exact hsub₁ (by simp)
    · exact absurd (Or.inr (Or.inl rfl)) hnot
    · exact absurd (Or.inr (Or.inr rfl)) hnot

end LinkAndShadow

end TauCeti.UniformHypergraph
