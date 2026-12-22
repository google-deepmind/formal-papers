/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.FinCases

/-!
# Line Graphs and Krausz's Clique-Partition Characterization

This module develops the line-graph recognition predicate `PaperLib.SimpleGraph.IsLineGraph`,
Krausz clique-partition decompositions `PaperLib.SimpleGraph.IsKrauszPartition` on arbitrary
vertex types, the finite `Finset`-based decidable variant
`PaperLib.SimpleGraph.IsFinsetKrauszPartition`, and Krausz's characterization theorem:

1. **Line-graph predicate (`PaperLib.SimpleGraph.IsLineGraph`)**: existence of a root graph `F`
   on a vertex type in the same universe with `H ≃g F.lineGraph`, together with cross-universe
   transfer (`PaperLib.SimpleGraph.isLineGraph_iff_exists_iso_lineGraph`,
   `PaperLib.SimpleGraph.isLineGraph_of_iso_lineGraph`), isomorphism invariance
   (`PaperLib.SimpleGraph.Iso.isLineGraph_iff`), hereditary closure under induced subgraphs
   (`PaperLib.SimpleGraph.IsLineGraph.induce`), and empty-graph recognition
   (`PaperLib.SimpleGraph.isLineGraph_bot`).
2. **Krausz clique partitions (`PaperLib.SimpleGraph.IsKrauszPartition`)**: families
   `ℐ : Set (Set V)` of cliques covering every edge uniquely and every vertex at most twice, with
   `_def`, `_iff`, triple-equality reformulation, isomorphism transfer, nontrivial-clique
   filtering, and induced restriction APIs.
3. **Krausz's characterization (`PaperLib.SimpleGraph.isLineGraph_iff_exists_isKrauszPartition`)**:
   a simple graph `H` on an arbitrary vertex type `V` is a line graph if and only if it admits a
   Krausz clique partition, proved constructively via root-vertex star cliques and the
   clique-incidence root graph.
4. **Decidable finite characterization (`PaperLib.SimpleGraph.IsFinsetKrauszPartition`,
   `PaperLib.SimpleGraph.isLineGraph_iff_exists_finset_krauszPartition`)**: finite
   `Finset (Finset V)` clique partitions with cliques of cardinality at least `2` and computable
   decidability.
5. **Star cliques and triangle dichotomy in line graphs (`PaperLib.SimpleGraph.starEdges`,
   `PaperLib.SimpleGraph.triangle_lineGraph_cases`,
   `PaperLib.SimpleGraph.clique_lineGraph_subset_starEdges_of_four_le`)**: general star-clique
   structure, `K_3`-vs-star triangle dichotomy, and `3`/`4`-clique-freeness criteria for line
   graphs.
6. **Nontrivial witnesses**: `completeGraph V` is always a line graph (and in particular
   `completeGraph (Fin 3) ≃g (starGraph (0 : Fin 4)).lineGraph`), while `starGraph (0 : Fin 4)`
   and `completeBipartiteGraph Unit (Fin 3)` (models of $K_{1,3}$) are not line graphs.

## Main declarations

- `PaperLib.SimpleGraph.IsLineGraph`, `PaperLib.SimpleGraph.isLineGraph_def`,
  `PaperLib.SimpleGraph.isLineGraph_iff`, `PaperLib.SimpleGraph.isLineGraph_lineGraph`,
  `PaperLib.SimpleGraph.isLineGraph_of_iso_lineGraph`,
  `PaperLib.SimpleGraph.isLineGraph_iff_exists_iso_lineGraph`,
  `PaperLib.SimpleGraph.Iso.isLineGraph_iff`, `PaperLib.SimpleGraph.IsLineGraph.induce`,
  `PaperLib.SimpleGraph.isLineGraph_bot`.
- `PaperLib.SimpleGraph.IsKrauszPartition`, `PaperLib.SimpleGraph.isKrauszPartition_def`,
  `PaperLib.SimpleGraph.isKrauszPartition_iff`,
  `PaperLib.SimpleGraph.isKrauszPartition_iff_triple`,
  `PaperLib.SimpleGraph.isKrauszPartition_empty`,
  `PaperLib.SimpleGraph.IsKrauszPartition.filter_nontrivial`,
  `PaperLib.SimpleGraph.IsKrauszPartition.induce`,
  `PaperLib.SimpleGraph.Iso.isKrauszPartition_image_iff`.
- `PaperLib.SimpleGraph.exists_isKrauszPartition_lineGraph`,
  `PaperLib.SimpleGraph.IsKrauszPartition.exists_iso_lineGraph`,
  `PaperLib.SimpleGraph.isLineGraph_iff_exists_isKrauszPartition`.
- `PaperLib.SimpleGraph.IsFinsetKrauszPartition`,
  `PaperLib.SimpleGraph.isFinsetKrauszPartition_def`,
  `PaperLib.SimpleGraph.isFinsetKrauszPartition_iff`,
  `PaperLib.SimpleGraph.isLineGraph_iff_exists_finset_krauszPartition`.
- `PaperLib.SimpleGraph.starEdges`, `PaperLib.SimpleGraph.triangle_lineGraph_cases`,
  `PaperLib.SimpleGraph.clique_lineGraph_subset_starEdges_of_star_triangle`,
  `PaperLib.SimpleGraph.clique_lineGraph_subset_starEdges_of_four_le`,
  `PaperLib.SimpleGraph.cliqueFree_lineGraph_four_of_forall_encard_le_three`,
  `PaperLib.SimpleGraph.cliqueFree_lineGraph_three_of_cliqueFree_of_encard_le_two`,
  `PaperLib.SimpleGraph.Connected.lineGraph`,
  `PaperLib.SimpleGraph.ConnectedComponent.lineGraphEquiv`,
  `PaperLib.SimpleGraph.ConnectedComponent.lineGraphIso`,
  `PaperLib.SimpleGraph.natCard_edgeSet_lineGraph`,
  `PaperLib.SimpleGraph.two_mul_natCard_edgeSet_lineGraph`.
- `PaperLib.SimpleGraph.completeGraphIsoLineGraphStarGraph`,
  `PaperLib.SimpleGraph.isLineGraph_completeGraph`,
  `PaperLib.SimpleGraph.isLineGraph_completeGraph_fin_three`,
  `PaperLib.SimpleGraph.not_isLineGraph_starGraph_of_three_leaves`,
  `PaperLib.SimpleGraph.not_isLineGraph_starGraph_fin_four`,
  `PaperLib.SimpleGraph.not_isLineGraph_completeBipartiteGraph_unit_fin_three`.

## References

* Frank Harary and C. St. J. A. Nash-Williams, *On Eulerian and Hamiltonian Graphs and Line
  Graphs*, Canadian Mathematical Bulletin (1965), DOI `10.4153/cmb-1965-051-3`.
* D. K. Ray-Chaudhuri, *Characterization of line graphs*, Journal of Combinatorial Theory
  (1967), DOI `10.1016/s0021-9800(67)80068-1`.
* Hassler Whitney, *Congruent Graphs and the Connectivity of Graphs*, American Journal of
  Mathematics (1932), DOI `10.2307/2371086`.
* Reinhard Diestel, *Graph Theory*, Graduate Texts in Mathematics, Springer Berlin Heidelberg
  (2017), DOI `10.1007/978-3-662-53622-3`.
* Lowell W. Beineke and Jay S. Bagga, *Line Graphs and Line Digraphs*, Developments in
  Mathematics, Springer International Publishing (2021), DOI `10.1007/978-3-030-81386-4`.
* Haochen Liu, *Finite deletion-induced saturation for every non-complete graph*,
  arXiv:2609.21388 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u v

/-! ### 1. Line-Graph Predicate -/

section LineGraphDef

/-- A simple graph `H : SimpleGraph V` (`V : Type u`) is a *line graph* if there exist a root
vertex type `W : Type u` and a simple graph `F : SimpleGraph W` such that `H ≃g F.lineGraph`. -/
@[expose] def IsLineGraph {V : Type u} (H : SimpleGraph V) : Prop :=
  ∃ (W : Type u) (F : SimpleGraph W), Nonempty (H ≃g F.lineGraph)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsLineGraph`. -/
lemma isLineGraph_def {V : Type u} (H : SimpleGraph V) :
    IsLineGraph H = (∃ (W : Type u) (F : SimpleGraph W), Nonempty (H ≃g F.lineGraph)) :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsLineGraph`. -/
theorem isLineGraph_iff {V : Type u} (H : SimpleGraph V) :
    IsLineGraph H ↔ ∃ (W : Type u) (F : SimpleGraph W), Nonempty (H ≃g F.lineGraph) :=
  Iff.rfl

/-- Every line graph `F.lineGraph` satisfies `PaperLib.SimpleGraph.IsLineGraph`. -/
@[simp]
theorem isLineGraph_lineGraph {W : Type u} (F : SimpleGraph W) : IsLineGraph F.lineGraph :=
  ⟨W, F, ⟨_root_.SimpleGraph.Iso.refl⟩⟩

end LineGraphDef

/-! ### 2. Krausz Clique Partitions -/

section KrauszPartition

variable {V : Type u} {W : Type v}

private lemma encard_le_two_iff_triple {α : Type*} {s : Set α} :
    s.encard ≤ 2 ↔ ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a = b ∨ a = c ∨ b = c := by
  classical
  constructor
  · intro hs a ha b hb c hc
    by_contra! hne
    rcases hne with ⟨hab, hac, hbc⟩
    have hsub : ({a, b, c} : Set α) ⊆ s := by
      intro x hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard : ({a, b, c} : Set α).encard = 3 := by
      rw [Set.encard_insert_of_notMem (by simp [hab, hac]), Set.encard_pair hbc]
      rfl
    have hle : (3 : ℕ∞) ≤ 2 := hcard ▸ (Set.encard_le_encard hsub).trans hs
    exact absurd (ENat.natCast_le_natCast.mp hle) (by decide)
  · intro h
    by_cases hne : s.Nonempty
    · obtain ⟨a, ha⟩ := hne
      by_cases hsub : ∃ b ∈ s, b ≠ a
      · obtain ⟨b, hb, hba⟩ := hsub
        have hs_sub : s ⊆ {a, b} := by
          intro c hc
          rcases h a ha b hb c hc with rfl | rfl | rfl
          · exact False.elim (hba rfl)
          · exact Set.mem_insert a {b}
          · exact Set.mem_insert_of_mem a rfl
        calc
          s.encard ≤ ({a, b} : Set α).encard := Set.encard_le_encard hs_sub
          _ = 2 := Set.encard_pair hba.symm
      · push Not at hsub
        have hs_sub : s ⊆ {a} := fun c hc ↦ Set.mem_singleton_iff.mpr (hsub c hc)
        calc
          s.encard ≤ ({a} : Set α).encard := Set.encard_le_encard hs_sub
          _ = 1 := Set.encard_singleton a
          _ ≤ 2 := one_le_two
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [hne]

/-- A family `ℐ : Set (Set V)` is a *Krausz partition* of `H : SimpleGraph V` if every member of
`ℐ` is a clique of `H`, every edge of `H` belongs to a unique member of `ℐ`, and every vertex of
`H` lies in at most two members of `ℐ`. -/
@[expose] def IsKrauszPartition (H : SimpleGraph V) (ℐ : Set (Set V)) : Prop :=
  (∀ C ∈ ℐ, H.IsClique C) ∧
    (∀ ⦃u v : V⦄, H.Adj u v → ∃! C, C ∈ ℐ ∧ u ∈ C ∧ v ∈ C) ∧
    (∀ v : V, ({C | C ∈ ℐ ∧ v ∈ C}).encard ≤ 2)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsKrauszPartition`. -/
lemma isKrauszPartition_def (H : SimpleGraph V) (ℐ : Set (Set V)) :
    IsKrauszPartition H ℐ =
      ((∀ C ∈ ℐ, H.IsClique C) ∧
        (∀ ⦃u v : V⦄, H.Adj u v → ∃! C, C ∈ ℐ ∧ u ∈ C ∧ v ∈ C) ∧
        (∀ v : V, ({C | C ∈ ℐ ∧ v ∈ C}).encard ≤ 2)) :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsKrauszPartition`. -/
@[grind =]
theorem isKrauszPartition_iff {H : SimpleGraph V} {ℐ : Set (Set V)} :
    IsKrauszPartition H ℐ ↔
      (∀ C ∈ ℐ, H.IsClique C) ∧
        (∀ ⦃u v : V⦄, H.Adj u v → ∃! C, C ∈ ℐ ∧ u ∈ C ∧ v ∈ C) ∧
        (∀ v : V, ({C | C ∈ ℐ ∧ v ∈ C}).encard ≤ 2) :=
  Iff.rfl

/-- Every member of a Krausz partition of `H` is a clique in `H`. -/
theorem IsKrauszPartition.isClique {H : SimpleGraph V} {ℐ : Set (Set V)}
    (h : IsKrauszPartition H ℐ) {C : Set V} (hC : C ∈ ℐ) : H.IsClique C :=
  h.1 C hC

/-- Every edge of `H` lies in a unique member of a Krausz partition `ℐ`. -/
theorem IsKrauszPartition.existsUnique_mem {H : SimpleGraph V} {ℐ : Set (Set V)}
    (h : IsKrauszPartition H ℐ) {u v : V} (hadj : H.Adj u v) :
    ∃! C, C ∈ ℐ ∧ u ∈ C ∧ v ∈ C :=
  h.2.1 hadj

/-- Two members of a Krausz partition containing both endpoints of an edge must coincide. -/
theorem IsKrauszPartition.unique_of_adj {H : SimpleGraph V} {ℐ : Set (Set V)}
    (h : IsKrauszPartition H ℐ) {u v : V} (hadj : H.Adj u v) {C₁ C₂ : Set V}
    (hC₁ : C₁ ∈ ℐ) (hu₁ : u ∈ C₁) (hv₁ : v ∈ C₁)
    (hC₂ : C₂ ∈ ℐ) (hu₂ : u ∈ C₂) (hv₂ : v ∈ C₂) : C₁ = C₂ := by
  obtain ⟨C, _, huniq⟩ := h.existsUnique_mem hadj
  exact (huniq C₁ ⟨hC₁, hu₁, hv₁⟩).trans (huniq C₂ ⟨hC₂, hu₂, hv₂⟩).symm

/-- Every vertex belongs to at most two members of a Krausz partition (cardinal form). -/
theorem IsKrauszPartition.encard_mem_le_two {H : SimpleGraph V} {ℐ : Set (Set V)}
    (h : IsKrauszPartition H ℐ) (v : V) : ({C | C ∈ ℐ ∧ v ∈ C}).encard ≤ 2 :=
  h.2.2 v

/-- Among any three members of a Krausz partition containing `v`, at least two are equal. -/
theorem IsKrauszPartition.mem_triple_eq {H : SimpleGraph V} {ℐ : Set (Set V)}
    (h : IsKrauszPartition H ℐ) {v : V} {C₁ C₂ C₃ : Set V}
    (h₁ : C₁ ∈ ℐ) (hv₁ : v ∈ C₁) (h₂ : C₂ ∈ ℐ) (hv₂ : v ∈ C₂) (h₃ : C₃ ∈ ℐ) (hv₃ : v ∈ C₃) :
    C₁ = C₂ ∨ C₁ = C₃ ∨ C₂ = C₃ :=
  encard_le_two_iff_triple.mp (h.encard_mem_le_two v) C₁ ⟨h₁, hv₁⟩ C₂ ⟨h₂, hv₂⟩ C₃ ⟨h₃, hv₃⟩

/-- Triple-equality characterization of `PaperLib.SimpleGraph.IsKrauszPartition`. -/
theorem isKrauszPartition_iff_triple {H : SimpleGraph V} {ℐ : Set (Set V)} :
    IsKrauszPartition H ℐ ↔
      (∀ C ∈ ℐ, H.IsClique C) ∧
        (∀ ⦃u v : V⦄, H.Adj u v → ∃! C, C ∈ ℐ ∧ u ∈ C ∧ v ∈ C) ∧
        (∀ v : V, ∀ C₁ ∈ ℐ, ∀ C₂ ∈ ℐ, ∀ C₃ ∈ ℐ,
          v ∈ C₁ → v ∈ C₂ → v ∈ C₃ → C₁ = C₂ ∨ C₁ = C₃ ∨ C₂ = C₃) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun v C₁ h₁ C₂ h₂ C₃ h₃ hv₁ hv₂ hv₃ ↦
    h.mem_triple_eq h₁ hv₁ h₂ hv₂ h₃ hv₃⟩, fun ⟨hc, hex, htr⟩ ↦ ⟨hc, hex, fun v ↦ ?_⟩⟩
  exact encard_le_two_iff_triple.mpr fun C₁ ⟨h₁, hv₁⟩ C₂ ⟨h₂, hv₂⟩ C₃ ⟨h₃, hv₃⟩ ↦
    htr v C₁ h₁ C₂ h₂ C₃ h₃ hv₁ hv₂ hv₃

/-- The empty family is a Krausz partition of `H` if and only if `H = ⊥`. -/
theorem isKrauszPartition_empty {H : SimpleGraph V} :
    IsKrauszPartition H ∅ ↔ H = ⊥ := by
  simp only [isKrauszPartition_iff, Set.mem_empty_iff_false, false_imp_iff, implies_true,
    false_and, existsUnique_false, imp_false, Set.ofPred_false, Set.encard_empty,
    zero_le, and_true, true_and]
  exact ⟨fun h ↦ by
    ext u v
    simpa using h (u := u) (v := v),
    fun h u v hadj ↦ by subst h; simp at hadj⟩

/-- The empty family is a Krausz partition of the edgeless graph `⊥`. -/
theorem isKrauszPartition_bot_empty : IsKrauszPartition (⊥ : SimpleGraph V) ∅ :=
  isKrauszPartition_empty.mpr rfl

/-- Omitting cliques with fewer than two vertices from a Krausz partition preserves the Krausz
partition property. -/
theorem IsKrauszPartition.filter_nontrivial {H : SimpleGraph V} {ℐ : Set (Set V)}
    (h : IsKrauszPartition H ℐ) : IsKrauszPartition H {C | C ∈ ℐ ∧ C.Nontrivial} := by
  refine ⟨fun C hC ↦ h.isClique hC.1, fun u v hadj ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨C, ⟨hC, hu, hv⟩, huniq⟩ := h.existsUnique_mem hadj
    have hntC : C.Nontrivial := ⟨u, hu, v, hv, hadj.ne⟩
    refine ⟨C, ⟨⟨hC, hntC⟩, hu, hv⟩, ?_⟩
    intro C' ⟨hC', hu', hv'⟩
    exact huniq C' ⟨hC'.1, hu', hv'⟩
  · refine (Set.encard_le_encard ?_).trans (h.encard_mem_le_two v)
    intro C hCv
    exact ⟨hCv.1.1, hCv.2⟩

/-- Restricting a Krausz partition of `H` to a vertex subset `s : Set V` yields a Krausz
partition of `H.induce s`. -/
theorem IsKrauszPartition.induce {H : SimpleGraph V} {ℐ : Set (Set V)}
    (h : IsKrauszPartition H ℐ) (s : Set V) :
    IsKrauszPartition (H.induce s) ((fun C ↦ ((↑) : s → V) ⁻¹' C) '' ℐ) := by
  rw [isKrauszPartition_iff_triple]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨C, hC, rfl⟩ x hx y hy hxy
    exact h.isClique hC hx hy (Subtype.coe_ne_coe.mpr hxy)
  · intro x y hxy
    obtain ⟨C, ⟨hC, hx, hy⟩, huniq⟩ := h.existsUnique_mem hxy
    refine ⟨((↑) : s → V) ⁻¹' C, ⟨⟨C, hC, rfl⟩, hx, hy⟩, ?_⟩
    rintro _ ⟨⟨C', hC', rfl⟩, hx', hy'⟩
    rw [huniq C' ⟨hC', hx', hy'⟩]
  · rintro v _ ⟨C₁, h₁, rfl⟩ _ ⟨C₂, h₂, rfl⟩ _ ⟨C₃, h₃, rfl⟩ hv₁ hv₂ hv₃
    rcases h.mem_triple_eq h₁ hv₁ h₂ hv₂ h₃ hv₃ with rfl | rfl | rfl <;> simp

/-- Pushing a Krausz partition forward along a graph isomorphism `e : H₁ ≃g H₂` preserves the
Krausz partition property. -/
theorem IsKrauszPartition.image {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} {ℐ : Set (Set V)}
    (e : H₁ ≃g H₂) (h : IsKrauszPartition H₁ ℐ) :
    IsKrauszPartition H₂ ((fun C ↦ e '' C) '' ℐ) := by
  rw [isKrauszPartition_iff_triple]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨C, hC, rfl⟩ _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    exact (e.map_adj_iff).mpr (h.isClique hC hu hv (ne_of_apply_ne e huv))
  · intro u v huv
    have hadj : H₁.Adj (e.symm u) (e.symm v) := by
      simpa [e.symm.map_adj_iff] using huv
    obtain ⟨C, ⟨hC, hu, hv⟩, huniq⟩ := h.existsUnique_mem hadj
    refine ⟨e '' C, ⟨⟨C, hC, rfl⟩, ⟨e.symm u, hu, by simp⟩, ⟨e.symm v, hv, by simp⟩⟩, ?_⟩
    rintro _ ⟨⟨C', hC', rfl⟩, ⟨u', hu', hu'eq⟩, ⟨v', hv', hv'eq⟩⟩
    have hu_mem : e.symm u ∈ C' := by simpa [← hu'eq] using hu'
    have hv_mem : e.symm v ∈ C' := by simpa [← hv'eq] using hv'
    rw [huniq C' ⟨hC', hu_mem, hv_mem⟩]
  · rintro w _ ⟨C₁, h₁, rfl⟩ _ ⟨C₂, h₂, rfl⟩ _ ⟨C₃, h₃, rfl⟩ ⟨u₁, hu₁, h1⟩ ⟨u₂, hu₂, h2⟩
      ⟨u₃, hu₃, h3⟩
    have hs₁ : e.symm w ∈ C₁ := by simpa [← h1] using hu₁
    have hs₂ : e.symm w ∈ C₂ := by simpa [← h2] using hu₂
    have hs₃ : e.symm w ∈ C₃ := by simpa [← h3] using hu₃
    rcases h.mem_triple_eq h₁ hs₁ h₂ hs₂ h₃ hs₃ with rfl | rfl | rfl <;> simp

/-- A family `e '' · '' ℐ` is a Krausz partition of `H₂` if and only if `ℐ` is a Krausz partition
of `H₁` for `e : H₁ ≃g H₂`. -/
theorem Iso.isKrauszPartition_image_iff {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (e : H₁ ≃g H₂) {ℐ : Set (Set V)} :
    IsKrauszPartition H₂ ((fun C ↦ e '' C) '' ℐ) ↔ IsKrauszPartition H₁ ℐ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image e⟩
  have h' := h.image e.symm
  have himg : ((fun D ↦ e.symm '' D) '' ((fun C ↦ e '' C) '' ℐ)) = ℐ := by
    ext C
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨C', hC', rfl⟩, rfl⟩
      have heq : (e.symm '' (e '' C')) = C' := by
        ext x
        simp
      rwa [heq]
    · intro hC
      refine ⟨e '' C, ⟨C, hC, rfl⟩, ?_⟩
      ext x
      simp
  rwa [himg] at h'

/-- Existence of a Krausz partition is invariant under graph isomorphism. -/
theorem Iso.exists_isKrauszPartition_iff {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (e : H₁ ≃g H₂) :
    (∃ ℐ, IsKrauszPartition H₁ ℐ) ↔ (∃ ℐ, IsKrauszPartition H₂ ℐ) :=
  ⟨fun ⟨_, h⟩ ↦ ⟨_, h.image e⟩, fun ⟨_, h⟩ ↦ ⟨_, h.image e.symm⟩⟩

end KrauszPartition

/-! ### 3. Krausz's Characterization Theorem -/

section KrauszTheorem

variable {V : Type*}

/-- The *star clique* of `v : V` inside `G.lineGraph`, consisting of all edges of `G` incident
with `v`. -/
@[expose] def starEdges (G : SimpleGraph V) (v : V) : Set G.edgeSet :=
  {e : G.edgeSet | v ∈ (e : Sym2 V)}

/-- Definitional expansion of `PaperLib.SimpleGraph.starEdges`. -/
lemma starEdges_def (G : SimpleGraph V) (v : V) :
    starEdges G v = {e : G.edgeSet | v ∈ (e : Sym2 V)} :=
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.starEdges`. -/
@[simp, grind =]
theorem mem_starEdges_iff {G : SimpleGraph V} {v : V} {e : G.edgeSet} :
    e ∈ starEdges G v ↔ v ∈ (e : Sym2 V) :=
  Iff.rfl

/-- Every vertex star `starEdges G v` forms a clique in `G.lineGraph`. -/
theorem isClique_starEdges (G : SimpleGraph V) (v : V) : G.lineGraph.IsClique (starEdges G v) :=
  fun _ he₁ _ he₂ hne ↦ ⟨hne, ⟨v, he₁, he₂⟩⟩

/-- For distinct vertices `u ≠ v`, `starEdges G u ∩ starEdges G v` contains at most the edge
`s(u, v)`. -/
theorem starEdges_inter_subset {G : SimpleGraph V} {u v : V} (hne : u ≠ v) :
    starEdges G u ∩ starEdges G v ⊆ {e : G.edgeSet | (e : Sym2 V) = s(u, v)} := by
  intro e ⟨hu, hv⟩
  exact (Sym2.mem_and_mem_iff hne).mp ⟨hu, hv⟩

/-- For distinct vertices `u ≠ v`, two star cliques `starEdges G u` and `starEdges G v` intersect
if and only if `G.Adj u v`. -/
theorem starEdges_inter_nonempty_iff {G : SimpleGraph V} {u v : V} (hne : u ≠ v) :
    (starEdges G u ∩ starEdges G v).Nonempty ↔ G.Adj u v := by
  constructor
  · rintro ⟨e, heu, hev⟩
    have heq : (e : Sym2 V) = s(u, v) := starEdges_inter_subset hne ⟨heu, hev⟩
    simpa [heq] using e.property
  · intro hadj
    exact ⟨⟨s(u, v), hadj⟩, Sym2.mem_mk_left u v, Sym2.mem_mk_right u v⟩

/-- Equivalence between `starEdges G v` and `G.incidenceSet v`. -/
@[expose] def starEdgesEquivIncidenceSet (G : SimpleGraph V) (v : V) :
    starEdges G v ≃ G.incidenceSet v where
  toFun e := ⟨e.val.val, e.val.property, e.property⟩
  invFun e := ⟨⟨e.val, e.property.1⟩, e.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The cardinality of `starEdges G v` in `ℕ∞` equals that of `G.neighborSet v`. -/
theorem encard_starEdges (G : SimpleGraph V) (v : V) :
    (starEdges G v).encard = (G.neighborSet v).encard := by
  classical
  let eqv := (starEdgesEquivIncidenceSet G v).trans (G.incidenceSetEquivNeighborSet v)
  rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
  exact ENat.card_congr eqv

/-- The cardinality of `starEdges G v` in `ℕ` equals that of `G.neighborSet v`. -/
theorem ncard_starEdges (G : SimpleGraph V) (v : V) :
    (starEdges G v).ncard = (G.neighborSet v).ncard := by
  rw [Set.ncard_def, Set.ncard_def, encard_starEdges]

/-- Two star cliques of size at least `2` have equal vertex sets only when their centers coincide.
-/
theorem starEdges_eq_implies_eq_of_two_le {G : SimpleGraph V} {u v : V}
    (hu : 2 ≤ (G.neighborSet u).ncard) (heq : starEdges G u = starEdges G v) : u = v := by
  by_contra hne
  have hsub : starEdges G u ⊆ {e : G.edgeSet | (e : Sym2 V) = s(u, v)} := by
    intro e he
    have he' : e ∈ starEdges G u ∩ starEdges G v := ⟨he, heq ▸ he⟩
    exact starEdges_inter_subset hne he'
  have hle : (starEdges G u).encard ≤ 1 := by
    have hle1 : ({e : G.edgeSet | (e : Sym2 V) = s(u, v)}).encard ≤ 1 :=
      Set.encard_le_one_iff.mpr fun _ _ h₁ h₂ ↦ Subtype.ext (h₁.trans h₂.symm)
    exact (Set.encard_le_encard hsub).trans hle1
  rw [encard_starEdges] at hle
  have hnc : (G.neighborSet u).ncard ≤ 1 := by
    rw [Set.ncard_def, ← ENat.natCast_le_natCast]
    exact (ENat.natCast_toNat_le_self _).trans hle
  omega

/-- Every line graph `F.lineGraph` admits a Krausz partition given by the root-vertex star
cliques `starEdges F w`. -/
theorem exists_isKrauszPartition_lineGraph {W : Type v} (F : SimpleGraph W) :
    ∃ ℐ, IsKrauszPartition F.lineGraph ℐ := by
  refine ⟨Set.range (starEdges F), ?_, ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact isClique_starEdges F w
  · intro e₁ e₂ hadj
    obtain ⟨hne, w, hw₁, hw₂⟩ := lineGraph_adj_iff_exists.mp hadj
    refine ⟨starEdges F w, ⟨⟨w, rfl⟩, hw₁, hw₂⟩, ?_⟩
    rintro _ ⟨⟨w', rfl⟩, hw₁', hw₂'⟩
    by_cases hww' : w = w'
    · rw [hww']
    · have hsub := starEdges_inter_subset (G := F) hww'
      exact False.elim (hne (Subtype.ext ((hsub ⟨hw₁, hw₁'⟩).trans (hsub ⟨hw₂, hw₂'⟩).symm)))
  · intro e
    obtain ⟨e_val, he_mem⟩ := e
    induction e_val using Sym2.ind with
    | _ a b =>
      have hsub : {C | C ∈ Set.range (starEdges F) ∧ ⟨s(a, b), he_mem⟩ ∈ C} ⊆
          {starEdges F a, starEdges F b} := by
        rintro _ ⟨⟨w, rfl⟩, hw⟩
        have hmem : w = a ∨ w = b := Sym2.mem_iff.mp hw
        rcases hmem with rfl | rfl
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ rfl
      calc
        ({C | C ∈ Set.range (starEdges F) ∧ ⟨s(a, b), he_mem⟩ ∈ C}).encard
            ≤ ({starEdges F a, starEdges F b} : Set (Set F.edgeSet)).encard :=
              Set.encard_le_encard hsub
        _ ≤ ({starEdges F b} : Set (Set F.edgeSet)).encard + 1 := Set.encard_insert_le _ _
        _ = 2 := by rw [Set.encard_singleton]; rfl

private noncomputable def krauszRootPair {V : Type u} (ℐ : Set (Set V)) (v : V) :
    Sym2 (↥ℐ ⊕ (V × Bool)) := by
  classical
  exact if h2 : ∃ C₁ C₂ : ↥ℐ, C₁ ≠ C₂ ∧ v ∈ (C₁ : Set V) ∧ v ∈ (C₂ : Set V) then
    s(Sum.inl h2.choose, Sum.inl h2.choose_spec.choose)
  else if h1 : ∃ C : ↥ℐ, v ∈ (C : Set V) then
    s(Sum.inl h1.choose, Sum.inr (v, false))
  else
    s(Sum.inr (v, false), Sum.inr (v, true))

private lemma krauszRootPair_not_isDiag {V : Type u} (ℐ : Set (Set V)) (v : V) :
    ¬ (krauszRootPair ℐ v).IsDiag := by
  classical
  dsimp [krauszRootPair]
  split_ifs with h2 h1
  · simpa using h2.choose_spec.choose_spec.1
  · simp
  · simp

private lemma mem_krauszRootPair_inl_iff {V : Type u} {H : SimpleGraph V} {ℐ : Set (Set V)}
    (h : IsKrauszPartition H ℐ) (v : V) (C : ↥ℐ) :
    Sum.inl C ∈ krauszRootPair ℐ v ↔ v ∈ (C : Set V) := by
  classical
  dsimp [krauszRootPair]
  split_ifs with h2 h1
  · have hC₁ : C = h2.choose ∨ C = h2.choose_spec.choose → v ∈ (C : Set V) := by
      rintro (rfl | rfl)
      · exact h2.choose_spec.choose_spec.2.1
      · exact h2.choose_spec.choose_spec.2.2
    refine ⟨fun hmem ↦ ?_, fun hv ↦ ?_⟩
    · simp only [Sym2.mem_iff, Sum.inl.injEq] at hmem
      exact hC₁ hmem
    · have htri := h.mem_triple_eq h2.choose.property h2.choose_spec.choose_spec.2.1
        h2.choose_spec.choose.property h2.choose_spec.choose_spec.2.2 C.property hv
      rcases htri with h12 | h13 | h23
      · exact False.elim (h2.choose_spec.choose_spec.1 (Subtype.ext h12))
      · have heq : C = h2.choose := Subtype.ext h13.symm
        simp [heq]
      · have heq : C = h2.choose_spec.choose := Subtype.ext h23.symm
        simp [heq]
  · refine ⟨fun hmem ↦ ?_, fun hv ↦ ?_⟩
    · simp only [Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at hmem
      simpa [hmem] using h1.choose_spec
    · have hCeq : C = h1.choose := by
        by_contra hne
        exact h2 ⟨C, h1.choose, hne, hv, h1.choose_spec⟩
      simp [hCeq]
  · constructor
    · simp
    · intro hv
      exact False.elim (h1 ⟨C, hv⟩)

private lemma mem_krauszRootPair_inr_fst {V : Type u} (ℐ : Set (Set V)) {v w : V} {b : Bool}
    (hw : Sum.inr (w, b) ∈ krauszRootPair ℐ v) : w = v := by
  classical
  dsimp [krauszRootPair] at hw
  split_ifs at hw with h2 h1
  · simp at hw
  · simp only [Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq, false_or] at hw
    exact hw.1
  · simp only [Sym2.mem_iff, Sum.inr.injEq, Prod.mk.injEq] at hw
    rcases hw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl

private lemma exists_inr_mem_krauszRootPair_of_not_two {V : Type u} (ℐ : Set (Set V)) {v : V}
    (h2 : ¬ ∃ C₁ C₂ : ↥ℐ, C₁ ≠ C₂ ∧ v ∈ (C₁ : Set V) ∧ v ∈ (C₂ : Set V)) :
    ∃ b : Bool, Sum.inr (v, b) ∈ krauszRootPair ℐ v := by
  classical
  dsimp [krauszRootPair]
  split_ifs with h2' h1
  · exact False.elim (h2 h2')
  · exact ⟨false, Sym2.mem_mk_right _ _⟩
  · exact ⟨false, Sym2.mem_mk_left _ _⟩

private lemma krauszRootPair_injective {V : Type u} {H : SimpleGraph V} {ℐ : Set (Set V)}
    (h : IsKrauszPartition H ℐ) : Function.Injective (krauszRootPair ℐ) := by
  intro u v huv
  by_contra hne
  classical
  by_cases hu2 : ∃ C₁ C₂ : ↥ℐ, C₁ ≠ C₂ ∧ u ∈ (C₁ : Set V) ∧ u ∈ (C₂ : Set V)
  · rcases hu2 with ⟨C₁, C₂, h12, hu₁, hu₂⟩
    have hm₁ : Sum.inl C₁ ∈ krauszRootPair ℐ v := by
      rw [← huv, mem_krauszRootPair_inl_iff h]
      exact hu₁
    have hm₂ : Sum.inl C₂ ∈ krauszRootPair ℐ v := by
      rw [← huv, mem_krauszRootPair_inl_iff h]
      exact hu₂
    rw [mem_krauszRootPair_inl_iff h] at hm₁ hm₂
    have hadj : H.Adj u v := h.isClique C₁.property hu₁ hm₁ hne
    exact h12 (Subtype.ext (h.unique_of_adj hadj C₁.property hu₁ hm₁ C₂.property hu₂ hm₂))
  · obtain ⟨b, hb⟩ := exists_inr_mem_krauszRootPair_of_not_two ℐ hu2
    rw [huv] at hb
    exact hne (mem_krauszRootPair_inr_fst ℐ hb)

private lemma krauszRootPair_inter_nonempty_iff {V : Type u} {H : SimpleGraph V} {ℐ : Set (Set V)}
    (h : IsKrauszPartition H ℐ) {u v : V} (hne : u ≠ v) :
    ((krauszRootPair ℐ u : Set (↥ℐ ⊕ (V × Bool))) ∩ krauszRootPair ℐ v).Nonempty ↔
      H.Adj u v := by
  constructor
  · rintro ⟨x, hxu, hxv⟩
    rcases x with C | ⟨w, b⟩
    · rw [SetLike.mem_coe, mem_krauszRootPair_inl_iff h] at hxu hxv
      exact h.isClique C.property hxu hxv hne
    · have hwu : w = u := mem_krauszRootPair_inr_fst ℐ hxu
      have hwv : w = v := mem_krauszRootPair_inr_fst ℐ hxv
      exact False.elim (hne (hwu.symm.trans hwv))
  · intro hadj
    obtain ⟨C, ⟨hC, hu, hv⟩, _⟩ := h.existsUnique_mem hadj
    refine ⟨Sum.inl ⟨C, hC⟩, ?_, ?_⟩
    · exact (mem_krauszRootPair_inl_iff h u ⟨C, hC⟩).mpr hu
    · exact (mem_krauszRootPair_inl_iff h v ⟨C, hC⟩).mpr hv

private def krauszRootGraph {V : Type u} (ℐ : Set (Set V)) :
    SimpleGraph (↥ℐ ⊕ (V × Bool)) where
  Adj x y := ∃ v : V, krauszRootPair ℐ v = s(x, y)
  symm := ⟨fun _ _ ⟨v, hv⟩ ↦ ⟨v, hv.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ ⟨v, hv⟩ ↦ krauszRootPair_not_isDiag ℐ v (by simp [hv])⟩

private lemma krauszRootPair_mem_edgeSet {V : Type u} (ℐ : Set (Set V)) (v : V) :
    krauszRootPair ℐ v ∈ (krauszRootGraph ℐ).edgeSet := by
  have hmem : ∀ p : Sym2 (↥ℐ ⊕ (V × Bool)),
      (∃ u : V, krauszRootPair ℐ u = p) → p ∈ (krauszRootGraph ℐ).edgeSet :=
    fun p ↦ Sym2.ind (fun _ _ hp ↦ hp) p
  exact hmem _ ⟨v, rfl⟩

private lemma exists_krauszRootPair_of_mem_edgeSet {V : Type u} (ℐ : Set (Set V))
    {e : Sym2 (↥ℐ ⊕ (V × Bool))} (he : e ∈ (krauszRootGraph ℐ).edgeSet) :
    ∃ v : V, krauszRootPair ℐ v = e := by
  induction e using Sym2.ind with
  | _ x y => exact he

/-- **Converse of Krausz's theorem**: any Krausz clique partition `ℐ` of `H : SimpleGraph V`
gives a root graph in the same universe whose line graph is isomorphic to `H`. -/
theorem IsKrauszPartition.exists_iso_lineGraph {V : Type u} {H : SimpleGraph V} {ℐ : Set (Set V)}
    (h : IsKrauszPartition H ℐ) : IsLineGraph H := by
  classical
  refine ⟨↥ℐ ⊕ (V × Bool), krauszRootGraph ℐ, ⟨?_⟩⟩
  refine
    { toFun := fun v ↦ ⟨krauszRootPair ℐ v, krauszRootPair_mem_edgeSet ℐ v⟩
      invFun := fun e ↦ (exists_krauszRootPair_of_mem_edgeSet ℐ e.property).choose
      left_inv := fun v ↦ by
        apply krauszRootPair_injective h
        exact (exists_krauszRootPair_of_mem_edgeSet ℐ (krauszRootPair_mem_edgeSet ℐ v)).choose_spec
      right_inv := fun e ↦ by
        apply Subtype.ext
        exact (exists_krauszRootPair_of_mem_edgeSet ℐ e.property).choose_spec
      map_rel_iff' := fun {u v} ↦ by
        by_cases huv : u = v
        · subst huv
          simp
        · have hne : (⟨krauszRootPair ℐ u, krauszRootPair_mem_edgeSet ℐ u⟩ :
              (krauszRootGraph ℐ).edgeSet) ≠
              ⟨krauszRootPair ℐ v, krauszRootPair_mem_edgeSet ℐ v⟩ := by
            intro heq
            exact huv (krauszRootPair_injective h (congrArg Subtype.val heq))
          rw [lineGraph_adj_iff_exists]
          constructor
          · rintro ⟨_, w, hwu, hwv⟩
            exact (krauszRootPair_inter_nonempty_iff h huv).mp ⟨w, hwu, hwv⟩
          · intro hadj
            obtain ⟨w, hwu, hwv⟩ := (krauszRootPair_inter_nonempty_iff h huv).mpr hadj
            exact ⟨hne, w, hwu, hwv⟩ }

/-- Any graph isomorphic to `F.lineGraph` for a root graph `F` in an arbitrary universe `Type v`
is a line graph in the sense of `PaperLib.SimpleGraph.IsLineGraph`. -/
theorem isLineGraph_of_iso_lineGraph {V : Type u} {W : Type v} {H : SimpleGraph V}
    {F : SimpleGraph W} (e : H ≃g F.lineGraph) : IsLineGraph H := by
  obtain ⟨ℐ, hℐ⟩ := exists_isKrauszPartition_lineGraph F
  exact (hℐ.image e.symm).exists_iso_lineGraph

/-- Cross-universe characterization of `PaperLib.SimpleGraph.IsLineGraph`: a graph `H` on
`V : Type u` is a line graph if and only if it is isomorphic to the line graph of some graph on
`W : Type (max u v)`. -/
theorem isLineGraph_iff_exists_iso_lineGraph {V : Type u} (H : SimpleGraph V) :
    IsLineGraph H ↔
      ∃ (W : Type (max u v)) (F : SimpleGraph W), Nonempty (H ≃g F.lineGraph) := by
  constructor
  · rintro ⟨W, F, ⟨e⟩⟩
    refine ⟨ULift.{v} W, F.comap Equiv.ulift, ⟨?_⟩⟩
    exact e.trans (_root_.SimpleGraph.Iso.comap Equiv.ulift F).lineGraph.symm
  · rintro ⟨W, F, ⟨e⟩⟩
    exact isLineGraph_of_iso_lineGraph e

/-- **Krausz's characterization theorem**: an arbitrary simple graph `H : SimpleGraph V` is a line
graph if and only if its edges can be partitioned into cliques such that every vertex belongs to at
most two of the cliques. -/
theorem isLineGraph_iff_exists_isKrauszPartition {V : Type u} (H : SimpleGraph V) :
    IsLineGraph H ↔ ∃ ℐ, IsKrauszPartition H ℐ := by
  constructor
  · rintro ⟨W, F, ⟨e⟩⟩
    obtain ⟨ℐ, hℐ⟩ := exists_isKrauszPartition_lineGraph F
    exact ⟨_, hℐ.image e.symm⟩
  · rintro ⟨ℐ, hℐ⟩
    exact hℐ.exists_iso_lineGraph

/-- Being a line graph is invariant under graph isomorphism (across arbitrary universes). -/
theorem Iso.isLineGraph_iff {V₁ : Type u} {V₂ : Type v} {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} (e : H₁ ≃g H₂) :
    IsLineGraph H₁ ↔ IsLineGraph H₂ := by
  constructor
  · rintro ⟨W, F, ⟨φ⟩⟩
    exact isLineGraph_of_iso_lineGraph (e.symm.trans φ)
  · rintro ⟨W, F, ⟨φ⟩⟩
    exact isLineGraph_of_iso_lineGraph (e.trans φ)

/-- Being a line graph is hereditary under induced subgraphs. -/
theorem IsLineGraph.induce {V : Type u} {H : SimpleGraph V} (hH : IsLineGraph H) (s : Set V) :
    IsLineGraph (H.induce s) := by
  rw [isLineGraph_iff_exists_isKrauszPartition] at hH ⊢
  obtain ⟨ℐ, hℐ⟩ := hH
  exact ⟨_, hℐ.induce s⟩

/-- Every edgeless graph `⊥ : SimpleGraph V` is a line graph. -/
@[simp]
theorem isLineGraph_bot {V : Type u} : IsLineGraph (⊥ : SimpleGraph V) :=
  (isLineGraph_iff_exists_isKrauszPartition (⊥ : SimpleGraph V)).mpr
    ⟨∅, isKrauszPartition_bot_empty⟩

end KrauszTheorem

/-! ### 4. Finite `Finset`-Based Decidable Krausz Characterization -/

section FinsetKrausz

open Finset

variable {V : Type u}

/-- A finite `Finset`-based Krausz partition of `H : SimpleGraph V`: every member of `ℐ` is a
clique of cardinality at least `2`, every edge of `H` lies in a unique member of `ℐ`, and every
vertex belongs to at most two members of `ℐ`. -/
@[expose] def IsFinsetKrauszPartition [DecidableEq V] (H : SimpleGraph V)
    (ℐ : Finset (Finset V)) : Prop :=
  (∀ C ∈ ℐ, 2 ≤ C.card ∧ H.IsClique (C : Set V)) ∧
    (∀ ⦃u v : V⦄, H.Adj u v → ∃! C, C ∈ ℐ ∧ u ∈ C ∧ v ∈ C) ∧
    (∀ v : V, #{C ∈ ℐ | v ∈ C} ≤ 2)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsFinsetKrauszPartition`. -/
lemma isFinsetKrauszPartition_def [DecidableEq V] (H : SimpleGraph V)
    (ℐ : Finset (Finset V)) :
    IsFinsetKrauszPartition H ℐ =
      ((∀ C ∈ ℐ, 2 ≤ C.card ∧ H.IsClique (C : Set V)) ∧
        (∀ ⦃u v : V⦄, H.Adj u v → ∃! C, C ∈ ℐ ∧ u ∈ C ∧ v ∈ C) ∧
        (∀ v : V, #{C ∈ ℐ | v ∈ C} ≤ 2)) :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsFinsetKrauszPartition`. -/
@[grind =]
theorem isFinsetKrauszPartition_iff [DecidableEq V] {H : SimpleGraph V}
    {ℐ : Finset (Finset V)} :
    IsFinsetKrauszPartition H ℐ ↔
      (∀ C ∈ ℐ, 2 ≤ C.card ∧ H.IsClique (C : Set V)) ∧
        (∀ ⦃u v : V⦄, H.Adj u v → ∃! C, C ∈ ℐ ∧ u ∈ C ∧ v ∈ C) ∧
        (∀ v : V, #{C ∈ ℐ | v ∈ C} ≤ 2) :=
  Iff.rfl

private lemma existsUnique_mem_finset_iff {ℐ : Finset (Finset V)} {u v : V} :
    (∃! C, C ∈ ℐ ∧ u ∈ C ∧ v ∈ C) ↔
      ∃ C ∈ ℐ, (u ∈ C ∧ v ∈ C) ∧ ∀ C' ∈ ℐ, u ∈ C' ∧ v ∈ C' → C' = C := by
  constructor
  · rintro ⟨C, ⟨hC, hu, hv⟩, huniq⟩
    exact ⟨C, hC, ⟨hu, hv⟩, fun C' hC' hmem ↦ huniq C' ⟨hC', hmem.1, hmem.2⟩⟩
  · rintro ⟨C, hC, ⟨hu, hv⟩, huniq⟩
    exact ⟨C, ⟨hC, hu, hv⟩, fun C' ⟨hC', hu', hv'⟩ ↦ huniq C' hC' ⟨hu', hv'⟩⟩

/-- Decidability of `PaperLib.SimpleGraph.IsFinsetKrauszPartition` on finite vertex types. -/
instance instDecidableIsFinsetKrauszPartition [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (ℐ : Finset (Finset V)) :
    Decidable (IsFinsetKrauszPartition H ℐ) :=
  decidable_of_iff
    ((∀ C ∈ ℐ, 2 ≤ C.card ∧ H.IsClique (C : Set V)) ∧
      (∀ u v : V, H.Adj u v →
        ∃ C ∈ ℐ, (u ∈ C ∧ v ∈ C) ∧ ∀ C' ∈ ℐ, u ∈ C' ∧ v ∈ C' → C' = C) ∧
      (∀ v : V, #{C ∈ ℐ | v ∈ C} ≤ 2))
    (by
      rw [isFinsetKrauszPartition_iff]
      refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
      simp [existsUnique_mem_finset_iff])

/-- **Finite decidable Krausz characterization**: for a finite vertex type `V`, `IsLineGraph H`
holds if and only if `H` admits a `Finset (Finset V)` Krausz partition with cliques of size at
least `2`. -/
theorem isLineGraph_iff_exists_finset_krauszPartition [Finite V] [DecidableEq V]
    (H : SimpleGraph V) :
    IsLineGraph H ↔ ∃ ℐ : Finset (Finset V), IsFinsetKrauszPartition H ℐ := by
  classical
  have hfinV := Fintype.ofFinite V
  rw [isLineGraph_iff_exists_isKrauszPartition]
  constructor
  · rintro ⟨ℐ, hℐ⟩
    have hnt := hℐ.filter_nontrivial
    let ℐ₀ := {C | C ∈ ℐ ∧ C.Nontrivial}
    have hfin : ℐ₀.Finite := Set.toFinite ℐ₀
    refine ⟨hfin.toFinset.image (fun S : Set V ↦ S.toFinset), ?_, ?_, ?_⟩
    · intro C hC
      rw [Finset.mem_image] at hC
      obtain ⟨S, hS, rfl⟩ := hC
      have hS₀ : S ∈ ℐ₀ := hfin.mem_toFinset.mp hS
      refine ⟨?_, ?_⟩
      · obtain ⟨a, ha, b, hb, hab⟩ := hS₀.2
        have hsub : {a, b} ⊆ S.toFinset := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Set.mem_toFinset.mpr ‹_›
        simpa [Finset.card_pair hab] using Finset.card_le_card hsub
      · simpa using hnt.isClique hS₀
    · intro u v hadj
      obtain ⟨S, ⟨hS, hu, hv⟩, huniq⟩ := hnt.existsUnique_mem hadj
      refine ⟨S.toFinset, ⟨Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hS),
        Set.mem_toFinset.mpr hu, Set.mem_toFinset.mpr hv⟩, ?_⟩
      rintro C ⟨hC, hu', hv'⟩
      rw [Finset.mem_image] at hC
      obtain ⟨S', hS', rfl⟩ := hC
      have hS'₀ : S' ∈ ℐ₀ := hfin.mem_toFinset.mp hS'
      have hSeq : S' = S :=
        huniq S' ⟨hS'₀, Set.mem_toFinset.mp hu', Set.mem_toFinset.mp hv'⟩
      subst hSeq
      rfl
    · intro v
      have hsub : (hfin.toFinset.image (fun S : Set V ↦ S.toFinset)).filter (fun C ↦ v ∈ C) ⊆
          (hfin.toFinset.filter (fun S ↦ v ∈ S)).image (fun S : Set V ↦ S.toFinset) := by
        intro C hC
        simp only [Finset.mem_filter, Finset.mem_image] at hC ⊢
        rcases hC with ⟨⟨S, hS, rfl⟩, hv⟩
        exact ⟨S, ⟨hS, Set.mem_toFinset.mp hv⟩, rfl⟩
      have hle_fin := (Finset.card_le_card hsub).trans Finset.card_image_le
      have hle_set : (hfin.toFinset.filter (fun S ↦ v ∈ S)).card ≤ 2 := by
        have hset : ((hfin.toFinset.filter (fun S ↦ v ∈ S) : Finset (Set V)) : Set (Set V)) =
            {S | S ∈ ℐ₀ ∧ v ∈ S} := by
          ext S
          simp [ℐ₀]
        have henc : ({S | S ∈ ℐ₀ ∧ v ∈ S}).encard ≤ 2 := hnt.encard_mem_le_two v
        rw [← hset, Set.encard_coe_eq_coe_finsetCard] at henc
        exact Nat.cast_le.mp henc
      exact hle_fin.trans hle_set
  · rintro ⟨ℐ, hcl, hex, hdeg⟩
    refine ⟨((↑) : Finset V → Set V) '' (ℐ : Set (Finset V)), ?_, ?_, ?_⟩
    · rintro _ ⟨C, hC, rfl⟩
      exact (hcl C hC).2
    · intro u v hadj
      obtain ⟨C, ⟨hC, hu, hv⟩, huniq⟩ := hex hadj
      refine ⟨(C : Set V), ⟨Set.mem_image_of_mem _ hC, hu, hv⟩, ?_⟩
      rintro _ ⟨⟨C', hC', rfl⟩, hu', hv'⟩
      rw [huniq C' ⟨hC', hu', hv'⟩]
    · intro v
      have himg : {S | S ∈ ((↑) : Finset V → Set V) '' (ℐ : Set (Finset V)) ∧ v ∈ S} =
          ((↑) : Finset V → Set V) '' ({C ∈ ℐ | v ∈ C} : Finset (Finset V)) := by
        ext S
        simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter]
        constructor
        · rintro ⟨⟨C, hC, rfl⟩, hv⟩
          exact ⟨C, ⟨hC, hv⟩, rfl⟩
        · rintro ⟨C, ⟨hC, hv⟩, rfl⟩
          exact ⟨⟨C, hC, rfl⟩, hv⟩
      rw [himg, Finset.coe_image.symm, Set.encard_coe_eq_coe_finsetCard,
        Finset.card_image_of_injective _ Finset.coe_injective]
      exact Nat.cast_le.mpr (hdeg v)

/-- Decidability of `PaperLib.SimpleGraph.IsLineGraph` on finite vertex types. -/
instance instDecidableIsLineGraph [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] : Decidable (IsLineGraph H) :=
  decidable_of_iff (∃ ℐ : Finset (Finset V), IsFinsetKrauszPartition H ℐ)
    (isLineGraph_iff_exists_finset_krauszPartition H).symm

end FinsetKrausz

/-! ### 5. Triangle Dichotomy and Clique-Freeness in Line Graphs -/

section LineGraphCliques

variable {V : Type*}

/-- Every triangle in `G.lineGraph` is either a star triangle (all three edges share a vertex
`v : V`) or a `K_3`-triangle (formed by the three edges of a triangle `{a, b, c}` in `G`). -/
theorem triangle_lineGraph_cases {G : SimpleGraph V} {T : Finset G.edgeSet}
    (hT : G.lineGraph.IsNClique 3 T) :
    (∃ v : V, (T : Set G.edgeSet) ⊆ starEdges G v) ∨
      (∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
        ∀ e : G.edgeSet, e ∈ T ↔
          (e : Sym2 V) = s(a, b) ∨ (e : Sym2 V) = s(a, c) ∨ (e : Sym2 V) = s(b, c)) := by
  classical
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, rfl⟩ := is3Clique_iff.mp hT
  obtain ⟨hne12, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.mp h12
  obtain ⟨a, ha⟩ := Sym2.mem_iff_exists.mp hv₁
  obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp hv₂
  have hva : G.Adj v a := by simpa [ha] using e₁.property
  have hvb : G.Adj v b := by simpa [hb] using e₂.property
  have hab : a ≠ b := by rintro rfl; exact hne12 (Subtype.ext (ha.trans hb.symm))
  by_cases hv₃ : v ∈ (e₃ : Sym2 V)
  · left
    refine ⟨v, fun e he ↦ ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl <;> simpa [mem_starEdges_iff]
  · right
    obtain ⟨_, x, hx₁, hx₃⟩ := lineGraph_adj_iff_exists.mp h13
    obtain ⟨_, y, hy₂, hy₃⟩ := lineGraph_adj_iff_exists.mp h23
    have hxa : x = a := by
      rcases Sym2.mem_iff.mp (ha ▸ hx₁) with rfl | rfl
      · exact False.elim (hv₃ hx₃)
      · rfl
    have hyb : y = b := by
      rcases Sym2.mem_iff.mp (hb ▸ hy₂) with rfl | rfl
      · exact False.elim (hv₃ hy₃)
      · rfl
    have he₃ : (e₃ : Sym2 V) = s(a, b) :=
      (Sym2.mem_and_mem_iff hab).mp ⟨hxa ▸ hx₃, hyb ▸ hy₃⟩
    have hab_adj : G.Adj a b := by simpa [he₃] using e₃.property
    refine ⟨v, a, b, hva.ne, hvb.ne, hab, hva, hvb, hab_adj, fun e ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, ha, hb, he₃]

/-- Any clique in `G.lineGraph` containing a star triangle at `v` is contained in `starEdges G v`.
-/
theorem clique_lineGraph_subset_starEdges_of_star_triangle {G : SimpleGraph V}
    {C : Set G.edgeSet} (hC : G.lineGraph.IsClique C) {v : V} {e₁ e₂ e₃ : G.edgeSet}
    (he₁ : e₁ ∈ C) (he₂ : e₂ ∈ C) (he₃ : e₃ ∈ C)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hv₁ : e₁ ∈ starEdges G v) (hv₂ : e₂ ∈ starEdges G v) (hv₃ : e₃ ∈ starEdges G v) :
    C ⊆ starEdges G v := by
  obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp hv₁
  obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp hv₂
  obtain ⟨w₃, hw₃⟩ := Sym2.mem_iff_exists.mp hv₃
  have hne12 : w₁ ≠ w₂ := fun h ↦ h12 (Subtype.ext (by rw [hw₁, hw₂, h]))
  have hne13 : w₁ ≠ w₃ := fun h ↦ h13 (Subtype.ext (by rw [hw₁, hw₃, h]))
  have hne23 : w₂ ≠ w₃ := fun h ↦ h23 (Subtype.ext (by rw [hw₂, hw₃, h]))
  intro e he
  by_cases hv : v ∈ (e : Sym2 V)
  · exact hv
  · have hmem_w : ∀ {e' : G.edgeSet} {w : V}, e' ∈ C → e' ∈ starEdges G v →
        (e' : Sym2 V) = s(v, w) → w ∈ (e : Sym2 V) := by
      intro e' w he' hve' hwe'
      obtain ⟨-, x, hxe, hxe'⟩ := lineGraph_adj_iff_exists.mp (hC he he' (fun h ↦ hv (h ▸ hve')))
      rw [hwe', Sym2.mem_iff] at hxe'
      exact hxe'.elim (fun h ↦ False.elim (hv (h ▸ hxe))) (fun h ↦ h ▸ hxe)
    have hmem1 := hmem_w he₁ hv₁ hw₁
    have hmem2 := hmem_w he₂ hv₂ hw₂
    have hmem3 := hmem_w he₃ hv₃ hw₃
    have he12 : (e : Sym2 V) = s(w₁, w₂) := (Sym2.mem_and_mem_iff hne12).mp ⟨hmem1, hmem2⟩
    rw [he12, Sym2.mem_iff] at hmem3
    exact False.elim (hmem3.elim hne13.symm hne23.symm)

private lemma exists_four_distinct_of_four_le_encard {α : Type*} {C : Set α} (h : 4 ≤ C.encard) :
    ∃ a b c d : α, a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ d ∈ C ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  classical
  have step : ∀ s : Finset α, s.card ≤ 3 → (C \ (s : Set α)).Nonempty := by
    intro s hs
    refine Set.ne_empty_iff_nonempty.mp fun he ↦ ?_
    have hle : C.encard ≤ 3 :=
      (Set.encard_le_encard (Set.sdiff_eq_empty.mp he)).trans
        (by rw [Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_le.mpr hs)
    exact absurd (ENat.natCast_le_natCast.mp (h.trans hle)) (by decide)
  obtain ⟨a, ha, -⟩ := step ∅ (by simp)
  obtain ⟨b, hb, hba⟩ := step {a} (by simp)
  obtain ⟨c, hc, hcab⟩ := step {a, b} (Finset.card_insert_le _ _ |>.trans (by simp))
  have h3card : ({a, b, c} : Finset α).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_insert_le _ _ |>.trans (by simp)))
  obtain ⟨d, hd, hdabc⟩ := step {a, b, c} h3card
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] at hba hcab hdabc
  exact ⟨a, b, c, d, ha, hb, hc, hd, Ne.symm hba, Ne.symm hcab.1, Ne.symm hdabc.1,
    Ne.symm hcab.2, Ne.symm hdabc.2.1, Ne.symm hdabc.2.2⟩

/-- Every clique of `G.lineGraph` of cardinality at least `4` is contained in a star clique
`starEdges G v`. -/
theorem clique_lineGraph_subset_starEdges_of_four_le {G : SimpleGraph V} {C : Set G.edgeSet}
    (hC : G.lineGraph.IsClique C) (hcard : 4 ≤ C.encard) :
    ∃ v : V, C ⊆ starEdges G v := by
  classical
  obtain ⟨e₁, e₂, e₃, e₄, he₁, he₂, he₃, he₄, h12, h13, h14, h23, h24, h34⟩ :=
    exists_four_distinct_of_four_le_encard hcard
  have hT : G.lineGraph.IsNClique 3 {e₁, e₂, e₃} := by
    rw [is3Clique_triple_iff]
    exact ⟨hC he₁ he₂ h12, hC he₁ he₃ h13, hC he₂ he₃ h23⟩
  rcases triangle_lineGraph_cases hT with ⟨v, hv⟩ |
      ⟨a, b, c, hab, hac, hbc, hadj1, hadj2, hadj3, hT_eq⟩
  · refine ⟨v, clique_lineGraph_subset_starEdges_of_star_triangle hC
        he₁ he₂ he₃ h12 h13 h23 ?_ ?_ ?_⟩
    · exact hv (by simp)
    · exact hv (by simp)
    · exact hv (by simp)
  · let eab : G.edgeSet := ⟨s(a, b), hadj1⟩
    let eac : G.edgeSet := ⟨s(a, c), hadj2⟩
    let ebc : G.edgeSet := ⟨s(b, c), hadj3⟩
    have hadj_tri : ∀ {e' : G.edgeSet}, e' ∈ ({e₁, e₂, e₃} : Finset G.edgeSet) →
        G.lineGraph.Adj e₄ e' := by
      intro e' he'
      simp only [Finset.mem_insert, Finset.mem_singleton] at he'
      rcases he' with rfl | rfl | rfl
      · exact hC he₄ he₁ h14.symm
      · exact hC he₄ he₂ h24.symm
      · exact hC he₄ he₃ h34.symm
    have hm1 := hadj_tri ((hT_eq eab).mpr (Or.inl rfl))
    have hm2 := hadj_tri ((hT_eq eac).mpr (Or.inr (Or.inl rfl)))
    have hm3 := hadj_tri ((hT_eq ebc).mpr (Or.inr (Or.inr rfl)))
    obtain ⟨_, x, hxe, hxab⟩ := lineGraph_adj_iff_exists.mp hm1
    obtain ⟨_, y, hye, hyac⟩ := lineGraph_adj_iff_exists.mp hm2
    obtain ⟨_, z, hze, hzbc⟩ := lineGraph_adj_iff_exists.mp hm3
    simp only [eab, eac, ebc, Sym2.mem_iff] at hxab hyac hzbc
    have hne_mem : ¬ (a ∈ (e₄ : Sym2 V) ∧ b ∈ (e₄ : Sym2 V)) ∧
        ¬ (a ∈ (e₄ : Sym2 V) ∧ c ∈ (e₄ : Sym2 V)) ∧
        ¬ (b ∈ (e₄ : Sym2 V) ∧ c ∈ (e₄ : Sym2 V)) :=
      ⟨fun ⟨ha, hb⟩ ↦ hm1.ne (Subtype.ext ((Sym2.mem_and_mem_iff hab).mp ⟨ha, hb⟩)),
       fun ⟨ha, hc⟩ ↦ hm2.ne (Subtype.ext ((Sym2.mem_and_mem_iff hac).mp ⟨ha, hc⟩)),
       fun ⟨hb, hc⟩ ↦ hm3.ne (Subtype.ext ((Sym2.mem_and_mem_iff hbc).mp ⟨hb, hc⟩))⟩
    rcases hxab with rfl | rfl <;> rcases hyac with rfl | rfl <;> rcases hzbc with rfl | rfl
    · exact False.elim (hne_mem.1 ⟨hxe, hze⟩)
    · exact False.elim (hne_mem.2.1 ⟨hxe, hze⟩)
    · exact False.elim (hne_mem.1 ⟨hxe, hze⟩)
    · exact False.elim (hne_mem.2.1 ⟨hxe, hye⟩)
    · exact False.elim (hne_mem.1 ⟨hye, hxe⟩)
    · exact False.elim (hne_mem.2.1 ⟨hye, hze⟩)
    · exact False.elim (hne_mem.2.2 ⟨hxe, hye⟩)
    · exact False.elim (hne_mem.2.2 ⟨hxe, hye⟩)

/-- If every vertex of `G` has at most `3` neighbors, then `G.lineGraph` is `4`-clique-free. -/
theorem cliqueFree_lineGraph_four_of_forall_encard_le_three {G : SimpleGraph V}
    (hdeg : ∀ v : V, (G.neighborSet v).encard ≤ 3) : G.lineGraph.CliqueFree 4 := by
  intro T hT
  have hcard : (4 : ℕ∞) ≤ (T : Set G.edgeSet).encard := by
    rw [Set.encard_coe_eq_coe_finsetCard, hT.card_eq]
    rfl
  obtain ⟨v, hv⟩ := clique_lineGraph_subset_starEdges_of_four_le hT.isClique hcard
  have hle : (4 : ℕ∞) ≤ 3 :=
    hcard.trans ((Set.encard_le_encard hv).trans ((encard_starEdges G v).symm ▸ hdeg v))
  exact absurd (ENat.natCast_le_natCast.mp hle) (by decide)

/-- If `G` is triangle-free and every vertex has at most `2` neighbors, then `G.lineGraph` is
triangle-free. -/
theorem cliqueFree_lineGraph_three_of_cliqueFree_of_encard_le_two {G : SimpleGraph V}
    (h3 : G.CliqueFree 3) (hdeg : ∀ v : V, (G.neighborSet v).encard ≤ 2) :
    G.lineGraph.CliqueFree 3 := by
  classical
  intro T hT
  rcases triangle_lineGraph_cases hT with ⟨v, hv⟩ | ⟨a, b, c, _, _, _, hadj1, hadj2, hadj3, _⟩
  · have hcard : (3 : ℕ∞) ≤ (T : Set G.edgeSet).encard := by
      rw [Set.encard_coe_eq_coe_finsetCard, hT.card_eq]
      rfl
    have hle : (3 : ℕ∞) ≤ 2 :=
      hcard.trans ((Set.encard_le_encard hv).trans ((encard_starEdges G v).symm ▸ hdeg v))
    exact absurd (ENat.natCast_le_natCast.mp hle) (by decide)
  · exact h3 {a, b, c} (is3Clique_triple_iff.mpr ⟨hadj1, hadj2, hadj3⟩)

end LineGraphCliques

/-! ### 6. Connected Components of Line Graphs -/

section LineGraphComponents

variable {V : Type*}

private lemma lineGraph_reachable_of_walk {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    {e₁ e₂ : G.edgeSet} (h₁ : a ∈ (e₁ : Sym2 V)) (h₂ : b ∈ (e₂ : Sym2 V)) :
    G.lineGraph.Reachable e₁ e₂ := by
  induction p generalizing e₁ with
  | nil =>
    by_cases he : e₁ = e₂
    · rw [he]
    · exact Adj.reachable ⟨he, ⟨_, h₁, h₂⟩⟩
  | @cons u v _ huv _ ih =>
    let e' : G.edgeSet := ⟨s(u, v), huv⟩
    have hr1 : G.lineGraph.Reachable e₁ e' := by
      by_cases he : e₁ = e'
      · rw [he]
      · exact Adj.reachable ⟨he, ⟨u, h₁, Sym2.mem_mk_left u v⟩⟩
    exact hr1.trans (ih (Sym2.mem_mk_right u v) h₂)

/-- The line graph of a connected graph with at least one edge is connected. -/
theorem Connected.lineGraph {G : SimpleGraph V} (hG : G.Connected)
    (hne : G.edgeSet.Nonempty) : G.lineGraph.Connected where
  nonempty := hne.to_subtype
  preconnected e₁ e₂ := by
    rcases e₁ with ⟨e₁v, h₁⟩
    induction e₁v using Sym2.ind with
    | _ a _ =>
      rcases e₂ with ⟨e₂v, h₂⟩
      induction e₂v using Sym2.ind with
      | _ b _ =>
        obtain ⟨p⟩ := hG a b
        exact lineGraph_reachable_of_walk p (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)

private lemma connectedComponentMk_eq_of_mem_edge {G : SimpleGraph V} (e : G.edgeSet)
    {u v : V} (hu : u ∈ (e : Sym2 V)) (hv : v ∈ (e : Sym2 V)) :
    G.connectedComponentMk u = G.connectedComponentMk v := by
  rcases e with ⟨e_val, he⟩
  induction e_val using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rfl
    · exact _root_.SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj he
    · exact _root_.SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj he.symm
    · rfl

private lemma out_fst_mem_sym2 {α : Type*} (e : Sym2 α) : (Quot.out e).1 ∈ e := by
  generalize hx : (Quot.out e).1 = x
  have h : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
  have hm : x ∈ s((Quot.out e).1, (Quot.out e).2) := hx ▸ Sym2.mem_mk_left _ _
  rwa [h] at hm

private lemma edgeToComp_eq_of_mem {G : SimpleGraph V} (e : G.edgeSet) {v : V}
    (hv : v ∈ (e : Sym2 V)) : G.connectedComponentMk (Quot.out e.val).1 =
      G.connectedComponentMk v :=
  connectedComponentMk_eq_of_mem_edge e (out_fst_mem_sym2 e.val) hv

/-- For a simple graph `G` with no isolated vertices, there is a canonical bijection between
`G.ConnectedComponent` and `G.lineGraph.ConnectedComponent`. -/
noncomputable def ConnectedComponent.lineGraphEquiv (G : SimpleGraph V)
    (hG : ∀ v : V, (G.neighborSet v).Nonempty) :
    G.ConnectedComponent ≃ G.lineGraph.ConnectedComponent :=
  let edgeComp : G.edgeSet → G.ConnectedComponent :=
    fun e ↦ G.connectedComponentMk (Quot.out e.val).1
  let walkEq : ∀ {e₁ e₂ : G.edgeSet}, G.lineGraph.Walk e₁ e₂ → edgeComp e₁ = edgeComp e₂ := by
    intro e₁ e₂ p
    induction p with
    | nil => rfl
    | @cons ea eb _ hab _ ih =>
      obtain ⟨-, v, hva, hvb⟩ := lineGraph_adj_iff_exists.mp hab
      exact ((edgeToComp_eq_of_mem ea hva).trans (edgeToComp_eq_of_mem eb hvb).symm).trans ih
  let toG : G.lineGraph.ConnectedComponent → G.ConnectedComponent :=
    _root_.SimpleGraph.ConnectedComponent.lift edgeComp fun _ _ p _ ↦ walkEq p
  let hbij : Function.Bijective toG := by
    refine ⟨?_, ?_⟩
    · refine _root_.SimpleGraph.ConnectedComponent.ind₂ fun e₁ e₂ h ↦ ?_
      have hreach : G.Reachable (Quot.out e₁.val).1 (Quot.out e₂.val).1 :=
        _root_.SimpleGraph.ConnectedComponent.exact h
      obtain ⟨p⟩ := hreach
      exact _root_.SimpleGraph.ConnectedComponent.sound
        (lineGraph_reachable_of_walk p (out_fst_mem_sym2 e₁.val) (out_fst_mem_sym2 e₂.val))
    · refine _root_.SimpleGraph.ConnectedComponent.ind fun v ↦ ?_
      obtain ⟨u, hu⟩ := hG v
      refine ⟨G.lineGraph.connectedComponentMk ⟨s(v, u), hu⟩, ?_⟩
      exact edgeToComp_eq_of_mem ⟨s(v, u), hu⟩ (Sym2.mem_mk_left v u)
  (Equiv.ofBijective toG hbij).symm

@[simp]
theorem ConnectedComponent.lineGraphEquiv_symm_mk (G : SimpleGraph V)
    (hG : ∀ v : V, (G.neighborSet v).Nonempty) {a b : V} (hab : G.Adj a b) :
    (ConnectedComponent.lineGraphEquiv G hG).symm
        (G.lineGraph.connectedComponentMk ⟨s(a, b), hab⟩) =
      G.connectedComponentMk a :=
  edgeToComp_eq_of_mem ⟨s(a, b), hab⟩ (Sym2.mem_mk_left a b)

/-- For each connected component `c` of a graph `G` with no isolated vertices, the line graph
`(c.toSimpleGraph).lineGraph` is isomorphic to the corresponding connected component
`(ConnectedComponent.lineGraphEquiv G hG c).toSimpleGraph` of `G.lineGraph`. -/
@[expose] noncomputable def ConnectedComponent.lineGraphIso (G : SimpleGraph V)
    (hG : ∀ v : V, (G.neighborSet v).Nonempty) (c : G.ConnectedComponent) :
    (c.toSimpleGraph).lineGraph ≃g (ConnectedComponent.lineGraphEquiv G hG c).toSimpleGraph :=
  let toEdge : (c.toSimpleGraph).edgeSet →
      (ConnectedComponent.lineGraphEquiv G hG c).supp :=
    fun e ↦ ⟨⟨e.val.map Subtype.val, by
        rcases e with ⟨e_val, he⟩
        induction e_val using Sym2.ind with
        | _ a b => exact (c.toSimpleGraph_adj a.property b.property).mp he⟩, by
      rcases e with ⟨e_val, he⟩
      induction e_val using Sym2.ind with
      | _ a b =>
        rw [_root_.SimpleGraph.ConnectedComponent.mem_supp_iff]
        apply (ConnectedComponent.lineGraphEquiv G hG).symm.injective
        rw [Equiv.symm_apply_apply]
        have hadj : G.Adj a.val b.val := (c.toSimpleGraph_adj a.property b.property).mp he
        change (ConnectedComponent.lineGraphEquiv G hG).symm
          (G.lineGraph.connectedComponentMk ⟨s(a.val, b.val), hadj⟩) = c
        rw [ConnectedComponent.lineGraphEquiv_symm_mk]
        exact (_root_.SimpleGraph.ConnectedComponent.mem_supp_iff c a.val).mp a.property⟩
  let hbij : Function.Bijective toEdge := by
    refine ⟨?_, ?_⟩
    · intro e₁ e₂ heq
      apply Subtype.ext
      exact Sym2.map.injective Subtype.val_injective (congrArg (Subtype.val ∘ Subtype.val) heq)
    · rintro ⟨⟨f_val, hf⟩, hfc⟩
      induction f_val using Sym2.ind with
      | _ a b =>
        have hcomp : G.connectedComponentMk a = c := by
          have h1 := congrArg ((ConnectedComponent.lineGraphEquiv G hG).symm)
            ((_root_.SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hfc)
          rwa [ConnectedComponent.lineGraphEquiv_symm_mk G hG hf, Equiv.symm_apply_apply] at h1
        have ha : a ∈ c.supp :=
          (_root_.SimpleGraph.ConnectedComponent.mem_supp_iff c a).mpr hcomp
        have hb : b ∈ c.supp := (_root_.SimpleGraph.ConnectedComponent.mem_supp_iff c b).mpr
          ((_root_.SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hf.symm).trans
            hcomp)
        refine ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), hf⟩, Subtype.ext (Subtype.ext rfl)⟩
  { toEquiv := Equiv.ofBijective toEdge hbij
    map_rel_iff' := by
      intro e₁ e₂
      rw [_root_.SimpleGraph.ConnectedComponent.toSimpleGraph_adj, lineGraph_adj_iff_exists,
        lineGraph_adj_iff_exists]
      constructor
      · rintro ⟨hne, v, hv₁, hv₂⟩
        have hv₁' : v ∈ e₁.val.map Subtype.val := hv₁
        have hv₂' : v ∈ e₂.val.map Subtype.val := hv₂
        obtain ⟨u₁, hu1_mem, hu1_eq⟩ := Sym2.mem_map.mp hv₁'
        obtain ⟨u₂, hu2_mem, hu2_eq⟩ := Sym2.mem_map.mp hv₂'
        have hne' : e₁ ≠ e₂ := fun h ↦ hne (by rw [h])
        have hu12 : u₁ = u₂ := Subtype.ext (hu1_eq.trans hu2_eq.symm)
        exact ⟨hne', u₁, hu1_mem, hu12 ▸ hu2_mem⟩
      · rintro ⟨hne, u, hu₁, hu₂⟩
        refine ⟨fun h ↦ hne (Subtype.ext (Sym2.map.injective Subtype.val_injective
          (congrArg Subtype.val h))), u.val, ?_, ?_⟩
        · exact Sym2.mem_map.mpr ⟨u, hu₁, rfl⟩
        · exact Sym2.mem_map.mpr ⟨u, hu₂, rfl⟩ }

/-- The number of edges of `G.lineGraph` equals `∑ v, (G.neighborSet v).ncard.choose 2`. -/
theorem natCard_edgeSet_lineGraph [Fintype V] (G : SimpleGraph V) :
    Nat.card G.lineGraph.edgeSet = ∑ v : V, (G.neighborSet v).ncard.choose 2 := by
  classical
  let f : (Σ v : V, (⊤ : SimpleGraph (G.incidenceSet v)).edgeSet) → G.lineGraph.edgeSet :=
    fun ⟨v, p⟩ ↦
      ⟨p.val.map (fun x : G.incidenceSet v ↦ (⟨x.val, x.property.1⟩ : G.edgeSet)), by
        rcases p with ⟨e_val, hp⟩
        induction e_val using Sym2.ind with
        | _ x y =>
          rw [mem_edgeSet, top_adj] at hp
          have hne : (⟨x.val, x.property.1⟩ : G.edgeSet) ≠ ⟨y.val, y.property.1⟩ := fun h ↦
            hp (Subtype.ext (congrArg (Subtype.val : G.edgeSet → Sym2 V) h))
          exact ⟨hne, ⟨v, x.property.2, y.property.2⟩⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨v₁, p₁⟩ ⟨v₂, p₂⟩ hp
      rcases p₁ with ⟨e₁_val, hp₁⟩
      rcases p₂ with ⟨e₂_val, hp₂⟩
      induction e₁_val using Sym2.ind with
      | _ x₁ y₁ =>
        induction e₂_val using Sym2.ind with
        | _ x₂ y₂ =>
          have hsym : s((⟨x₁.val, x₁.property.1⟩ : G.edgeSet), ⟨y₁.val, y₁.property.1⟩) =
              s(⟨x₂.val, x₂.property.1⟩, ⟨y₂.val, y₂.property.1⟩) := congrArg Subtype.val hp
          have hv : v₁ = v₂ := by
            by_contra hne
            have hmem1 : (⟨x₁.val, x₁.property.1⟩ : G.edgeSet) = ⟨x₂.val, x₂.property.1⟩ ∧
                (⟨y₁.val, y₁.property.1⟩ : G.edgeSet) = ⟨y₂.val, y₂.property.1⟩ ∨
                (⟨x₁.val, x₁.property.1⟩ : G.edgeSet) = ⟨y₂.val, y₂.property.1⟩ ∧
                (⟨y₁.val, y₁.property.1⟩ : G.edgeSet) = ⟨x₂.val, x₂.property.1⟩ :=
                  Sym2.eq_iff.mp hsym
            have h12 : x₁.val = s(v₁, v₂) := by
              rcases hmem1 with ⟨hx, _⟩ | ⟨hx, _⟩
              · exact (Sym2.mem_and_mem_iff hne).mp ⟨x₁.property.2,
                (congrArg Subtype.val hx) ▸ x₂.property.2⟩
              · exact (Sym2.mem_and_mem_iff hne).mp ⟨x₁.property.2,
                (congrArg Subtype.val hx) ▸ y₂.property.2⟩
            have hy12 : y₁.val = s(v₁, v₂) := by
              rcases hmem1 with ⟨_, hy⟩ | ⟨_, hy⟩
              · exact (Sym2.mem_and_mem_iff hne).mp ⟨y₁.property.2,
                (congrArg Subtype.val hy) ▸ y₂.property.2⟩
              · exact (Sym2.mem_and_mem_iff hne).mp ⟨y₁.property.2,
                (congrArg Subtype.val hy) ▸ x₂.property.2⟩
            exact hp₁ (Subtype.ext (h12.trans hy12.symm))
          subst hv
          refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
          simpa [Sym2.eq_iff, Subtype.ext_iff] using hsym
    · rintro ⟨e_val, he⟩
      induction e_val using Sym2.ind with
      | _ e₁ e₂ =>
        obtain ⟨hne, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.mp he
        have hp : s(⟨e₁.val, e₁.property, hv₁⟩, ⟨e₂.val, e₂.property, hv₂⟩) ∈
            (⊤ : SimpleGraph (G.incidenceSet v)).edgeSet := by
          rw [mem_edgeSet, top_adj]
          exact fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : G.incidenceSet v → Sym2 V) h))
        exact ⟨⟨v, ⟨_, hp⟩⟩, Subtype.ext rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_sigma]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Nat.card_eq_fintype_card, card_edgeSet, card_edgeFinset_top_eq_card_choose_two,
    G.card_incidenceSet_eq_degree, G.ncard_neighborSet]

/-- Twice the number of edges of `G.lineGraph` equals
`∑ v, (G.neighborSet v).ncard * ((G.neighborSet v).ncard - 1)`. -/
theorem two_mul_natCard_edgeSet_lineGraph [Fintype V] (G : SimpleGraph V) :
    2 * Nat.card G.lineGraph.edgeSet =
      ∑ v : V, (G.neighborSet v).ncard * ((G.neighborSet v).ncard - 1) := by
  rw [natCard_edgeSet_lineGraph, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Nat.choose_two_right, Nat.mul_div_cancel']
  exact (Nat.even_mul_pred_self (G.neighborSet v).ncard).two_dvd

/-- For any finite simple graph `G`, `Nat.card G.edgeSet ≤ (Fintype.card V).choose 2`. -/
theorem card_edgeSet_le_choose_two [Fintype V] (G : SimpleGraph V) :
    Nat.card G.edgeSet ≤ (Fintype.card V).choose 2 := by
  classical
  rw [Nat.card_eq_fintype_card, card_edgeSet]
  exact G.card_edgeFinset_le_card_choose_two

/-- If `G.lineGraph` is `k`-clique-free, every vertex of `G` has degree strictly less than `k`. -/
theorem degree_le_of_cliqueFree_lineGraph_succ [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : G.lineGraph.CliqueFree k) (v : V) :
    G.degree v < k := by
  classical
  by_contra! hle
  have hle' : k ≤ (starEdges G v).ncard := by
    rw [ncard_starEdges, G.ncard_neighborSet]; exact hle
  have hfin : (starEdges G v).Finite := Set.toFinite _
  have hfin_k : k ≤ hfin.toFinset.card := by
    simpa [Set.ncard_eq_toFinset_card _ hfin] using hle'
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq hfin_k
  refine hk t ⟨fun e₁ he₁ e₂ he₂ hne ↦ isClique_starEdges G v
    (hfin.mem_toFinset.mp (hts he₁)) (hfin.mem_toFinset.mp (hts he₂)) hne, ht⟩

/-- A finite simple graph missing exactly one edge from `⊤` has a unique non-adjacent pair
of distinct vertices. -/
theorem exists_unique_nonedge_of_card_edgeFinset [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : G.edgeFinset.card + 1 = (Fintype.card V).choose 2) :
    ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b ∧
      ∀ x y : V, G.Adj x y ↔ x ≠ y ∧ s(x, y) ≠ s(a, b) := by
  classical
  let diff := (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset
  have hdiff_card : diff.card = 1 := by
    rw [Finset.card_sdiff_of_subset (edgeFinset_mono le_top),
      card_edgeFinset_top_eq_card_choose_two]
    omega
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hdiff_card
  have he_mem : e ∈ diff := he ▸ Finset.mem_singleton_self e
  have he_top : e ∈ (⊤ : SimpleGraph V).edgeFinset := (Finset.mem_sdiff.mp he_mem).1
  have he_notG : e ∉ G.edgeFinset := (Finset.mem_sdiff.mp he_mem).2
  induction e using Sym2.ind with
  | _ a b =>
    refine ⟨a, b, by simpa using he_top, by simpa using he_notG, fun x y ↦ ⟨fun hxy ↦ ?_, ?_⟩⟩
    · exact ⟨hxy.ne, fun h ↦ he_notG (h ▸ mem_edgeFinset.mpr hxy)⟩
    · rintro ⟨hxy, hne⟩
      by_contra hnot
      have hdiff : s(x, y) ∈ diff :=
        Finset.mem_sdiff.mpr ⟨by simpa using hxy, by simpa using hnot⟩
      rw [he, Finset.mem_singleton] at hdiff
      exact hne hdiff

/-- A finite simple graph with `(Fintype.card V).choose 2` edges equals `⊤`. -/
theorem eq_top_of_card_edgeFinset_eq_choose_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : G.edgeFinset.card = (Fintype.card V).choose 2) : G = ⊤ := by
  classical
  exact edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le (edgeFinset_mono le_top)
    (by rw [card_edgeFinset_top_eq_card_choose_two, hcard]))

/-- Upper bound on `2 * |E(L(G))|` for finite graphs with degrees bounded in `[1, k]`. -/
theorem sum_degree_mul_pred_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : ∀ v : V, G.degree v ≤ k) (h1 : ∀ v : V, 1 ≤ G.degree v) :
    2 * Nat.card G.lineGraph.edgeSet + k * Fintype.card V ≤ k * ∑ v : V, G.degree v := by
  rw [two_mul_natCard_edgeSet_lineGraph]; simp_rw [G.ncard_neighborSet]
  have hterm : ∑ v : V, G.degree v * (G.degree v - 1) ≤ ∑ v : V, k * (G.degree v - 1) :=
    Finset.sum_le_sum fun v _ ↦ Nat.mul_le_mul_right _ (hk v)
  have hsub : ∑ v : V, (G.degree v - 1) + Fintype.card V = ∑ v : V, G.degree v := by
    have hc : Fintype.card V = ∑ _v : V, 1 := by simp
    rw [hc, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (h1 v)
  rw [← Finset.mul_sum] at hterm
  have hmul : k * (∑ v : V, (G.degree v - 1)) + k * Fintype.card V = k * ∑ v : V, G.degree v := by
    rw [← Nat.mul_add, hsub]
  omega

/-- Construct a graph isomorphism `G ≃g F` from an injection `f : Fin n → V` preserving and
reflecting adjacency when `Fintype.card V = n`. -/
theorem nonempty_iso_of_fin_adj [Fintype V] {n : ℕ} {G : SimpleGraph V}
    {F : SimpleGraph (Fin n)} (hn : Fintype.card V = n) (f : Fin n → V)
    (hinj : Function.Injective f) (hadj : ∀ i j : Fin n, F.Adj i j ↔ G.Adj (f i) (f j)) :
    Nonempty (G ≃g F) := by
  let eqv := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hn]⟩)
  exact ⟨RelIso.symm ⟨eqv, fun {i j} ↦ (hadj i j).symm⟩⟩

/-- Injectivity of a `3`-element vector `![a, b, c]` from pairwise distinctness. -/
lemma fin3_vec_inj {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a, b, c] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- Injectivity of a `4`-element vector `![a, b, c, d]` from pairwise distinctness. -/
lemma fin4_vec_inj {α : Type*} {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Function.Injective ![a, b, c, d] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- In a `4`-element type, any pair of distinct vertices misses a third vertex. -/
lemma fin4_compl_pair [Fintype V] (hV : Fintype.card V = 4)
    {a b : V} (hab : a ≠ b) : ∃ c : V, c ≠ a ∧ c ≠ b := by
  classical
  have hc : 0 < ({a, b} : Finset V)ᶜ.card := by
    rw [Finset.card_compl, Finset.card_pair hab, hV]; decide
  obtain ⟨c, hc'⟩ := Finset.card_pos.mp hc
  exact ⟨c, by simpa [not_or, ← ne_eq] using hc'⟩

/-- In a `4`-element type, any triple of pairwise distinct vertices misses a fourth vertex. -/
lemma fin4_compl_triple [Fintype V] (hV : Fintype.card V = 4)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d : V, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  classical
  have hd : 0 < ({a, b, c} : Finset V)ᶜ.card := by
    rw [Finset.card_compl, Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_pair hbc, hV]; decide
  obtain ⟨d, hd'⟩ := Finset.card_pos.mp hd
  exact ⟨d, by simpa [not_or, ← ne_eq] using hd'⟩

end LineGraphComponents

/-! ### 7. Positive and Negative `[Nontrivial]` Witnesses -/

section Witnesses

/-- Explicit graph isomorphism `completeGraph (Fin 3) ≃g (completeGraph (Fin 3)).lineGraph`. -/
@[expose] noncomputable def completeGraphFinThreeIsoLineGraph :
    completeGraph (Fin 3) ≃g (completeGraph (Fin 3)).lineGraph :=
  let toEdge : Fin 3 → (completeGraph (Fin 3)).edgeSet :=
    ![⟨s(1, 2), by decide⟩, ⟨s(0, 2), by decide⟩, ⟨s(0, 1), by decide⟩]
  let hbij : Function.Bijective toEdge :=
    (Fintype.bijective_iff_injective_and_card toEdge).mpr ⟨fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [toEdge], by
      rw [card_edgeSet, card_edgeFinset_top_eq_card_choose_two]; decide⟩
  { toEquiv := Equiv.ofBijective toEdge hbij
    map_rel_iff' := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [toEdge, lineGraph_adj_iff_exists] }

/-- Every complete graph `completeGraph V` is isomorphic to the line graph of the star graph
`starGraph (Sum.inl () : Unit ⊕ V)`. -/
@[expose] noncomputable def completeGraphIsoLineGraphStarGraph (V : Type u) :
    completeGraph V ≃g (starGraph (Sum.inl () : Unit ⊕ V)).lineGraph :=
  let toEdge : V → (starGraph (Sum.inl () : Unit ⊕ V)).edgeSet :=
    fun v ↦ ⟨s(Sum.inl (), Sum.inr v), by simp⟩
  let hbij : Function.Bijective toEdge := by
    refine ⟨fun a b hab ↦ ?_, fun e ↦ ?_⟩
    · have hsym : (s(Sum.inl (), Sum.inr a) : Sym2 (Unit ⊕ V)) = s(Sum.inl (), Sum.inr b) :=
        congrArg Subtype.val hab
      simp only [Sym2.eq_iff, reduceCtorEq, and_false, or_false, Sum.inr.injEq] at hsym
      exact hsym.2
    · rcases e with ⟨e_val, he⟩
      induction e_val using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet, starGraph_adj] at he
        rcases he with ⟨hne, rfl | rfl⟩
        · rcases y with ⟨⟩ | v
          · exact False.elim (hne rfl)
          · exact ⟨v, rfl⟩
        · rcases x with ⟨⟩ | v
          · exact False.elim (hne rfl)
          · exact ⟨v, Subtype.ext Sym2.eq_swap⟩
  { toEquiv := Equiv.ofBijective toEdge hbij
    map_rel_iff' := by
      intro a b
      rw [lineGraph_adj_iff_exists]
      constructor
      · rintro ⟨hne, -⟩ hab
        subst hab
        exact hne rfl
      · intro hab
        refine ⟨fun heq ↦ hab ?_, Sum.inl (), Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
        have hsym : (s(Sum.inl (), Sum.inr a) : Sym2 (Unit ⊕ V)) = s(Sum.inl (), Sum.inr b) :=
          congrArg Subtype.val heq
        simp only [Sym2.eq_iff, reduceCtorEq, and_false, or_false, Sum.inr.injEq] at hsym
        exact hsym.2 }

/-- Every complete graph `completeGraph V` is a line graph. -/
theorem isLineGraph_completeGraph (V : Type u) : IsLineGraph (completeGraph V) :=
  isLineGraph_of_iso_lineGraph (completeGraphIsoLineGraphStarGraph V)

/-- Explicit graph isomorphism `completeGraph (Fin 3) ≃g (starGraph (0 : Fin 4)).lineGraph`. -/
@[expose] noncomputable def completeGraphFinThreeIsoLineGraphStarGraphFinFour :
    completeGraph (Fin 3) ≃g (starGraph (0 : Fin 4)).lineGraph :=
  let eEquiv : Unit ⊕ Fin 3 ≃ Fin 4 :=
    { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
      invFun := Fin.cases (Sum.inl ()) Sum.inr
      left_inv := fun x ↦ by rcases x with ⟨⟩ | i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let eStar : starGraph (Sum.inl () : Unit ⊕ Fin 3) ≃g starGraph (0 : Fin 4) :=
    { toEquiv := eEquiv
      map_rel_iff' := fun {x y} ↦ by
        simp only [starGraph_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
        have hx : eEquiv x = 0 ↔ x = Sum.inl () := by
          rcases x with ⟨⟩ | i <;> simp [eEquiv, Fin.succ_ne_zero]
        have hy : eEquiv y = 0 ↔ y = Sum.inl () := by
          rcases y with ⟨⟩ | j <;> simp [eEquiv, Fin.succ_ne_zero]
        rw [hx, hy] }
  (completeGraphIsoLineGraphStarGraph (Fin 3)).trans eStar.lineGraph

/-- Positive `[Nontrivial]` witness: `completeGraph (Fin 3)` is a line graph. -/
theorem isLineGraph_completeGraph_fin_three :
    Nontrivial (Fin 3) ∧ IsLineGraph (completeGraph (Fin 3)) :=
  ⟨inferInstance, isLineGraph_completeGraph (Fin 3)⟩

/-- Any star graph with at least three leaves (`K_{1,3}` or larger) fails to be a line graph. -/
theorem not_isLineGraph_starGraph_of_three_leaves {V : Type u} (r a b c : V)
    (har : a ≠ r) (hbr : b ≠ r) (hcr : c ≠ r) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ IsLineGraph (starGraph r) := by
  rw [isLineGraph_iff_exists_isKrauszPartition]
  rintro ⟨ℐ, hℐ⟩
  obtain ⟨Ca, ⟨hCa, hCa_r, hCa_a⟩, -⟩ := hℐ.existsUnique_mem (starGraph_center_adj har.symm)
  obtain ⟨Cb, ⟨hCb, hCb_r, hCb_b⟩, -⟩ := hℐ.existsUnique_mem (starGraph_center_adj hbr.symm)
  obtain ⟨Cc, ⟨hCc, hCc_r, hCc_c⟩, -⟩ := hℐ.existsUnique_mem (starGraph_center_adj hcr.symm)
  have hCab : Ca ≠ Cb := by
    intro heq
    have hadj := hℐ.isClique hCa hCa_a (heq ▸ hCb_b) hab
    rw [starGraph_adj] at hadj
    exact hadj.2.elim har hbr
  have hCac : Ca ≠ Cc := by
    intro heq
    have hadj := hℐ.isClique hCa hCa_a (heq ▸ hCc_c) hac
    rw [starGraph_adj] at hadj
    exact hadj.2.elim har hcr
  have hCbc : Cb ≠ Cc := by
    intro heq
    have hadj := hℐ.isClique hCb hCb_b (heq ▸ hCc_c) hbc
    rw [starGraph_adj] at hadj
    exact hadj.2.elim hbr hcr
  rcases hℐ.mem_triple_eq hCa hCa_r hCb hCb_r hCc hCc_r with h1 | h2 | h3
  · exact hCab h1
  · exact hCac h2
  · exact hCbc h3

/-- Negative `[Nontrivial]` witness: `starGraph (0 : Fin 4)` ($K_{1,3}$) is not a line graph. -/
theorem not_isLineGraph_starGraph_fin_four :
    Nontrivial (Fin 4) ∧ ¬ IsLineGraph (starGraph (0 : Fin 4)) :=
  ⟨inferInstance, not_isLineGraph_starGraph_of_three_leaves (0 : Fin 4) 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Negative `[Nontrivial]` witness: `completeBipartiteGraph Unit (Fin 3)` ($K_{1,3}$) is not a
line graph. -/
theorem not_isLineGraph_completeBipartiteGraph_unit_fin_three :
    Nontrivial (Unit ⊕ Fin 3) ∧ ¬ IsLineGraph (completeBipartiteGraph Unit (Fin 3)) := by
  refine ⟨inferInstance, ?_⟩
  rw [← starGraph_inl_unitMk]
  exact not_isLineGraph_starGraph_of_three_leaves (Sum.inl ()) (Sum.inr 0) (Sum.inr 1)
    (Sum.inr 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Witnesses

end PaperLib.SimpleGraph
