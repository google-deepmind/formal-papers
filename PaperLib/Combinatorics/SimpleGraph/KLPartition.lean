/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.StructuralDecomposition.Split

import PaperLib.Combinatorics.StructuralDecomposition.Cograph

/-!
# `(k, ℓ)`-Partitions, Partition Recognition for Substitutions and Joins, and Join Invariants

This module develops reusable infrastructure on canonical `SimpleGraph` carriers for:

1. **`(k, ℓ)`-partitions and `(k, ℓ)`-graphs**:
   `SimpleGraph.IsKLPartition` and `SimpleGraph.IsKLGraph`, with unfolding lemmas, part projections,
   nonemptiness, complement duality (`SimpleGraph.isKLPartition_compl_iff`,
   `SimpleGraph.isKLGraph_compl_iff`), isomorphism transport (`SimpleGraph.Iso.isKLPartition_iff`,
   `SimpleGraph.Iso.isKLGraph_iff`), base complete and edgeless graphs
   (`SimpleGraph.isKLGraph_zero_one_of_eq_top`, `SimpleGraph.isKLGraph_one_zero_of_eq_bot`), the
   relation with split graphs (`SimpleGraph.IsKLGraph.isSplit_of_one_one`,
   `SimpleGraph.IsSplitPartition.isKLGraph_one_one`, `SimpleGraph.isKLGraph_one_one_join_top_bot`),
   and finite-partition graph substitutions with edgeless and complete fibers
   (`SimpleGraph.isKLGraph_subst_of_finset`).
2. **Partition recognition and substitution congruence**:
   `SimpleGraph.substIsoOfPartition` (recognizing `G` as `H.subst Γ` from a disjoint covering
   partition with induced fiber isomorphisms and uniform inter-part adjacency matching `H`),
   `SimpleGraph.joinIsoOfPartition` (recognizing `G` as `G₁.join G₂` from a disjoint
   complete-between bipartition), `SimpleGraph.Iso.substFibers`, and
   `SimpleGraph.Iso.substCongr`.
3. **Degree and clique-number invariants for joins**:
   re-exporting `SimpleGraph.degree_join_inl` and `SimpleGraph.degree_join_inr` from
   `PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin`, together with
   `SimpleGraph.degree_join_inr_eq_card_add`, `SimpleGraph.cliqueNum_join_top_right`, and
   `SimpleGraph.cliqueNum_join_bot_right`.
4. **Concrete examples and separation results**:
   `SimpleGraph.isKLGraph_one_one_diamondGraph`, `SimpleGraph.diamondGraphIsoJoinTopBot`,
   `SimpleGraph.not_isKLGraph_one_one_cycleGraph_four`,
   `SimpleGraph.isKLGraph_two_zero_cycleGraph_four`, and
   `SimpleGraph.not_isKLGraph_one_zero_top_fin_two`.

## Main definitions

* `SimpleGraph.IsKLPartition`, `SimpleGraph.IsKLGraph`: partitions `(I, C)` of `V` into `k`
  nonempty independent sets and `ℓ` nonempty cliques, and `(k, ℓ)`-graphs (`0 < k + ℓ`).
* `SimpleGraph.substIsoOfPartition`: recognition isomorphism `G ≃g H.subst Γ` from a disjoint
  covering partition with fiber isomorphisms and uniform cross-part adjacency.
* `SimpleGraph.joinIsoOfPartition`: recognition isomorphism `G ≃g G₁.join G₂` from a complete
  bipartition.
* `SimpleGraph.Iso.substFibers`, `SimpleGraph.Iso.substCongr`: fiberwise and full congruence
  isomorphisms for graph substitutions `H.subst Γ`.
* `SimpleGraph.diamondGraphIsoJoinTopBot`: explicit join recognition isomorphism
  `diamondGraph ≃g (⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 2))`.

## Main results

* `SimpleGraph.IsKLPartition.compl`, `SimpleGraph.isKLPartition_compl_iff`,
  `SimpleGraph.Iso.isKLPartition_iff`, `SimpleGraph.IsKLPartition.map`: complement duality and
  isomorphism invariance for `(k, ℓ)`-partitions.
* `SimpleGraph.IsKLGraph.compl`, `SimpleGraph.isKLGraph_compl_iff`,
  `SimpleGraph.Iso.isKLGraph_iff`, `SimpleGraph.isKLGraph_zero_one_of_eq_top`,
  `SimpleGraph.isKLGraph_one_zero_of_eq_bot`, `SimpleGraph.IsKLGraph.isSplit_of_one_one`,
  `SimpleGraph.IsSplitPartition.isKLGraph_one_one`, `SimpleGraph.isKLGraph_one_one_join_top_bot`,
  `SimpleGraph.isKLGraph_subst_of_finset`: complement duality, isomorphism invariance, relation
  with split graphs, and substitution realization for `(k, ℓ)`-graphs.
* `SimpleGraph.substIsoOfPartition_apply`, `SimpleGraph.substIsoOfPartition_symm_apply`,
  `SimpleGraph.joinIsoOfPartition_apply_left`, `SimpleGraph.joinIsoOfPartition_apply_right`,
  `SimpleGraph.joinIsoOfPartition_symm_apply_inl`,
  `SimpleGraph.joinIsoOfPartition_symm_apply_inr`, `SimpleGraph.Iso.substFibers_apply`,
  `SimpleGraph.Iso.substFibers_symm`, `SimpleGraph.Iso.substCongr_apply`,
  `SimpleGraph.Iso.substCongr_symm_apply`: evaluation and inversion API for substitution and join
  recognition isomorphisms.
* `SimpleGraph.degree_join_inl`, `SimpleGraph.degree_join_inr`,
  `SimpleGraph.degree_join_inr_eq_card_add`, `SimpleGraph.cliqueNum_join_top_right`,
  `SimpleGraph.cliqueNum_join_bot_right`: degree and clique-number formulas for complete joins.
* `SimpleGraph.isKLGraph_one_one_diamondGraph`,
  `SimpleGraph.not_isKLGraph_one_one_cycleGraph_four`,
  `SimpleGraph.isKLGraph_two_zero_cycleGraph_four`,
  `SimpleGraph.not_isKLGraph_one_zero_top_fin_two`: concrete examples and separation results.

## Implementation notes

`IsKLPartition` enforces strict nonemptiness of every independent set `I i` and clique `C j`
alongside `0 < k + ℓ` in `IsKLGraph`. Unlike Brandstädt's (1996) hereditary `(k, ℓ)`-graph
convention—which allows empty parts so that `(k, ℓ)`-graphs are closed under induced subgraphs and
`(1, 1)`-graphs coincide unconditionally with split graphs—this strict convention excludes empty
vertex types and identifies `(1, 1)`-partitions with split partitions whose clique and independent
parts are both nonempty. `isKLPartition_iff` and `isKLGraph_iff` omit `@[simp]` and `@[grind =]` so
that `isKLPartition_compl_iff` and `isKLGraph_compl_iff` remain in `simpNF` and to avoid eager
unfolding of quantified partition definitions.

## References

* A. Brandstädt, *Partitions of graphs into one or two independent sets and cliques*, Discrete
  Math. 152 (1996), 47–54, `doi:10.1016/0012-365x(94)00296-u`.
* G. A. Dirac, *On rigid circuit graphs*, Abh. Math. Sem. Univ. Hamburg 25 (1961), 71–76,
  `doi:10.1007/bf02992776`.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Grad. Texts in Math. 244, Springer, 2008,
  `doi:10.1007/978-1-84628-970-5`.
* R. Diestel, *Graph Theory*, 5th ed., Grad. Texts in Math. 173, Springer, 2017,
  `doi:10.1007/978-3-662-53622-3`.
* Ravi Ranjan, Shubh N. Singh, *On prime coprime graphs of certain finite groups*,
  arXiv:2507.15993 (2025) (source licensed under CC BY 4.0).

## Tags

simple graph, kl-partition, split graph, graph substitution, complete join, clique number
-/

public section

namespace SimpleGraph

/-! ### 1. `(k, ℓ)`-partitions and `(k, ℓ)`-graphs -/

section KLPartitionDefs

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A pair of indexed families `(I, C)` with `I : Fin k → Set V` and `C : Fin ℓ → Set V` is a
*`(k, ℓ)`-partition* of `G : SimpleGraph V` if every part is nonempty, all `k + ℓ` parts are
pairwise disjoint, their union is `Set.univ`, each `I i` is an independent set in `G`, and each
`C j` is a clique in `G`. -/
@[expose] def IsKLPartition (G : SimpleGraph V) {k ℓ : ℕ} (I : Fin k → Set V) (C : Fin ℓ → Set V) :
    Prop :=
  (∀ i, (I i).Nonempty) ∧ (∀ j, (C j).Nonempty) ∧
    Pairwise (fun i₁ i₂ ↦ Disjoint (I i₁) (I i₂)) ∧
    Pairwise (fun j₁ j₂ ↦ Disjoint (C j₁) (C j₂)) ∧
    (∀ i j, Disjoint (I i) (C j)) ∧
    ((⋃ i, I i) ∪ (⋃ j, C j) = Set.univ) ∧
    (∀ i, G.IsIndepSet (I i)) ∧ (∀ j, G.IsClique (C j))

/-- Definitional unfolding of `SimpleGraph.IsKLPartition`. -/
theorem isKLPartition_def (G : SimpleGraph V) {k ℓ : ℕ}
    (I : Fin k → Set V) (C : Fin ℓ → Set V) :
    G.IsKLPartition I C =
      ((∀ i, (I i).Nonempty) ∧ (∀ j, (C j).Nonempty) ∧
        Pairwise (fun i₁ i₂ ↦ Disjoint (I i₁) (I i₂)) ∧
        Pairwise (fun j₁ j₂ ↦ Disjoint (C j₁) (C j₂)) ∧
        (∀ i j, Disjoint (I i) (C j)) ∧
        ((⋃ i, I i) ∪ (⋃ j, C j) = Set.univ) ∧
        (∀ i, G.IsIndepSet (I i)) ∧ (∀ j, G.IsClique (C j))) := rfl

/-- Logical characterization of `SimpleGraph.IsKLPartition`. -/
theorem isKLPartition_iff {k ℓ : ℕ} {I : Fin k → Set V} {C : Fin ℓ → Set V} :
    G.IsKLPartition I C ↔
      (∀ i, (I i).Nonempty) ∧ (∀ j, (C j).Nonempty) ∧
        Pairwise (fun i₁ i₂ ↦ Disjoint (I i₁) (I i₂)) ∧
        Pairwise (fun j₁ j₂ ↦ Disjoint (C j₁) (C j₂)) ∧
        (∀ i j, Disjoint (I i) (C j)) ∧
        ((⋃ i, I i) ∪ (⋃ j, C j) = Set.univ) ∧
        (∀ i, G.IsIndepSet (I i)) ∧ (∀ j, G.IsClique (C j)) := Iff.rfl

/-- Every independent part `I i` of a `(k, ℓ)`-partition is nonempty. -/
theorem IsKLPartition.nonempty_indep {k ℓ : ℕ} {I : Fin k → Set V} {C : Fin ℓ → Set V}
    (h : G.IsKLPartition I C) (i : Fin k) : (I i).Nonempty := h.1 i

/-- Every clique part `C j` of a `(k, ℓ)`-partition is nonempty. -/
theorem IsKLPartition.nonempty_clique {k ℓ : ℕ} {I : Fin k → Set V} {C : Fin ℓ → Set V}
    (h : G.IsKLPartition I C) (j : Fin ℓ) : (C j).Nonempty := h.2.1 j

/-- The independent parts of a `(k, ℓ)`-partition are pairwise disjoint. -/
theorem IsKLPartition.pairwise_disjoint_indep {k ℓ : ℕ} {I : Fin k → Set V} {C : Fin ℓ → Set V}
    (h : G.IsKLPartition I C) : Pairwise (fun i₁ i₂ ↦ Disjoint (I i₁) (I i₂)) := h.2.2.1

/-- Distinct independent parts `I i₁` and `I i₂` (`i₁ ≠ i₂`) are disjoint. -/
theorem IsKLPartition.disjoint_indep {k ℓ : ℕ} {I : Fin k → Set V} {C : Fin ℓ → Set V}
    (h : G.IsKLPartition I C) {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) : Disjoint (I i₁) (I i₂) :=
  h.2.2.1 hne

/-- The clique parts of a `(k, ℓ)`-partition are pairwise disjoint. -/
theorem IsKLPartition.pairwise_disjoint_clique {k ℓ : ℕ} {I : Fin k → Set V} {C : Fin ℓ → Set V}
    (h : G.IsKLPartition I C) : Pairwise (fun j₁ j₂ ↦ Disjoint (C j₁) (C j₂)) := h.2.2.2.1

/-- Distinct clique parts `C j₁` and `C j₂` (`j₁ ≠ j₂`) are disjoint. -/
theorem IsKLPartition.disjoint_clique {k ℓ : ℕ} {I : Fin k → Set V} {C : Fin ℓ → Set V}
    (h : G.IsKLPartition I C) {j₁ j₂ : Fin ℓ} (hne : j₁ ≠ j₂) : Disjoint (C j₁) (C j₂) :=
  h.2.2.2.1 hne

/-- Every independent part `I i` is disjoint from every clique part `C j`. -/
theorem IsKLPartition.disjoint_indep_clique {k ℓ : ℕ} {I : Fin k → Set V} {C : Fin ℓ → Set V}
    (h : G.IsKLPartition I C) (i : Fin k) (j : Fin ℓ) : Disjoint (I i) (C j) :=
  h.2.2.2.2.1 i j

/-- The union of all parts of a `(k, ℓ)`-partition covers `Set.univ`. -/
theorem IsKLPartition.iUnion_eq_univ {k ℓ : ℕ} {I : Fin k → Set V} {C : Fin ℓ → Set V}
    (h : G.IsKLPartition I C) : (⋃ i, I i) ∪ (⋃ j, C j) = Set.univ :=
  h.2.2.2.2.2.1

/-- Each part `I i` of a `(k, ℓ)`-partition is an independent set in `G`. -/
theorem IsKLPartition.isIndepSet {k ℓ : ℕ} {I : Fin k → Set V} {C : Fin ℓ → Set V}
    (h : G.IsKLPartition I C) (i : Fin k) : G.IsIndepSet (I i) :=
  h.2.2.2.2.2.2.1 i

/-- Each part `C j` of a `(k, ℓ)`-partition is a clique in `G`. -/
theorem IsKLPartition.isClique {k ℓ : ℕ} {I : Fin k → Set V} {C : Fin ℓ → Set V}
    (h : G.IsKLPartition I C) (j : Fin ℓ) : G.IsClique (C j) :=
  h.2.2.2.2.2.2.2 j

/-- Every vertex belongs to either some `I i` or some `C j` in a `(k, ℓ)`-partition. -/
theorem IsKLPartition.mem_or_mem {k ℓ : ℕ} {I : Fin k → Set V} {C : Fin ℓ → Set V}
    (h : G.IsKLPartition I C) (v : V) : (∃ i, v ∈ I i) ∨ (∃ j, v ∈ C j) := by
  have hv : v ∈ (⋃ i, I i) ∪ (⋃ j, C j) := h.iUnion_eq_univ.symm ▸ Set.mem_univ v
  simpa only [Set.mem_union, Set.mem_iUnion] using hv

/-- Any graph admitting a `(k, ℓ)`-partition with `0 < k + ℓ` has a nonempty vertex type. -/
theorem IsKLPartition.nonempty {k ℓ : ℕ} {I : Fin k → Set V} {C : Fin ℓ → Set V}
    (h : G.IsKLPartition I C) (hpos : 0 < k + ℓ) : Nonempty V := by
  by_cases hk : 0 < k
  · obtain ⟨v, _⟩ := h.nonempty_indep ⟨0, hk⟩; exact ⟨v⟩
  · have hℓ : 0 < ℓ := by omega
    obtain ⟨v, _⟩ := h.nonempty_clique ⟨0, hℓ⟩; exact ⟨v⟩

/-- Swapping `(I, C) ↦ (C, I)` sends a `(k, ℓ)`-partition of `G` to an `(ℓ, k)`-partition of
`Gᶜ`. -/
theorem IsKLPartition.compl {k ℓ : ℕ} {I : Fin k → Set V} {C : Fin ℓ → Set V}
    (h : G.IsKLPartition I C) : Gᶜ.IsKLPartition C I :=
  ⟨h.nonempty_clique, h.nonempty_indep, h.pairwise_disjoint_clique, h.pairwise_disjoint_indep,
    fun j i ↦ (h.disjoint_indep_clique i j).symm,
    (Set.union_comm _ _).trans h.iUnion_eq_univ,
    fun j ↦ G.isIndepSet_compl.mpr (h.isClique j),
    fun i ↦ G.isClique_compl.mpr (h.isIndepSet i)⟩

/-- `(C, I)` is an `(ℓ, k)`-partition of `Gᶜ` if and only if `(I, C)` is a `(k, ℓ)`-partition of
`G`. -/
@[simp]
theorem isKLPartition_compl_iff {k ℓ : ℕ} {I : Fin k → Set V} {C : Fin ℓ → Set V} :
    Gᶜ.IsKLPartition C I ↔ G.IsKLPartition I C :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, IsKLPartition.compl⟩

/-- Transporting a `(k, ℓ)`-partition `(I, C)` of `G` forward along a graph isomorphism `e : G ≃g H`
produces a `(k, ℓ)`-partition of `H`. -/
theorem IsKLPartition.map {k ℓ : ℕ} {I : Fin k → Set V} {C : Fin ℓ → Set V}
    (h : G.IsKLPartition I C) (e : G ≃g H) :
    H.IsKLPartition (fun i ↦ e '' I i) (fun j ↦ e '' C j) := by
  refine ⟨fun i ↦ (h.nonempty_indep i).image e, fun j ↦ (h.nonempty_clique j).image e,
    fun _ _ hne ↦ Set.disjoint_image_of_injective e.injective (h.disjoint_indep hne),
    fun _ _ hne ↦ Set.disjoint_image_of_injective e.injective (h.disjoint_clique hne),
    fun i j ↦ Set.disjoint_image_of_injective e.injective (h.disjoint_indep_clique i j), ?_, ?_, ?_⟩
  · rw [← Set.image_iUnion, ← Set.image_iUnion, ← Set.image_union, h.iUnion_eq_univ,
      Set.image_univ, e.surjective.range_eq]
  · rintro i _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne hadj
    exact h.isIndepSet i hu hv (fun h' ↦ hne (congrArg e h')) (e.map_adj_iff.mp hadj)
  · rintro j _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    exact e.map_adj_iff.mpr (h.isClique j hu hv (fun h' ↦ hne (congrArg e h')))

/-- A graph isomorphism `e : G ≃g H` preserves and reflects `(k, ℓ)`-partitions via direct image. -/
theorem Iso.isKLPartition_iff (e : G ≃g H) {k ℓ : ℕ} {I : Fin k → Set V} {C : Fin ℓ → Set V} :
    H.IsKLPartition (fun i ↦ e '' I i) (fun j ↦ e '' C j) ↔ G.IsKLPartition I C := by
  refine ⟨fun hH ↦ ?_, fun hG ↦ hG.map e⟩
  have hG := hH.map e.symm
  have hI : (fun i ↦ e.symm '' (e '' I i)) = I := by
    ext i v
    exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, huv⟩ ↦ by rw [e.symm_apply_apply] at huv; exact huv ▸ hu,
      fun hv ↦ ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩⟩
  have hC : (fun j ↦ e.symm '' (e '' C j)) = C := by
    ext j v
    exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, huv⟩ ↦ by rw [e.symm_apply_apply] at huv; exact huv ▸ hu,
      fun hv ↦ ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩⟩
  rwa [hI, hC] at hG

/-- A simple graph `G : SimpleGraph V` is a *`(k, ℓ)`-graph* if `0 < k + ℓ` and `G` admits a
`(k, ℓ)`-partition `(I, C)`. -/
@[expose] def IsKLGraph (G : SimpleGraph V) (k ℓ : ℕ) : Prop :=
  0 < k + ℓ ∧ ∃ (I : Fin k → Set V) (C : Fin ℓ → Set V), G.IsKLPartition I C

/-- Definitional unfolding of `SimpleGraph.IsKLGraph`. -/
theorem isKLGraph_def (G : SimpleGraph V) (k ℓ : ℕ) :
    G.IsKLGraph k ℓ =
      (0 < k + ℓ ∧ ∃ (I : Fin k → Set V) (C : Fin ℓ → Set V), G.IsKLPartition I C) := rfl

/-- Logical characterization of `SimpleGraph.IsKLGraph`. -/
theorem isKLGraph_iff {k ℓ : ℕ} :
    G.IsKLGraph k ℓ ↔
      0 < k + ℓ ∧ ∃ (I : Fin k → Set V) (C : Fin ℓ → Set V), G.IsKLPartition I C := Iff.rfl

/-- Every `(k, ℓ)`-graph satisfies `0 < k + ℓ`. -/
theorem IsKLGraph.pos {k ℓ : ℕ} (h : G.IsKLGraph k ℓ) : 0 < k + ℓ := h.1

/-- Every `(k, ℓ)`-graph has a nonempty vertex type. -/
theorem IsKLGraph.nonempty {k ℓ : ℕ} (h : G.IsKLGraph k ℓ) : Nonempty V :=
  let ⟨_, _, hP⟩ := h.2
  hP.nonempty h.1

/-- The complement `Gᶜ` of a `(k, ℓ)`-graph is an `(ℓ, k)`-graph. -/
theorem IsKLGraph.compl {k ℓ : ℕ} (h : G.IsKLGraph k ℓ) : Gᶜ.IsKLGraph ℓ k :=
  ⟨by have := h.1; omega, let ⟨I, C, hP⟩ := h.2; ⟨C, I, hP.compl⟩⟩

/-- `Gᶜ` is an `(ℓ, k)`-graph if and only if `G` is a `(k, ℓ)`-graph. -/
@[simp]
theorem isKLGraph_compl_iff {k ℓ : ℕ} : Gᶜ.IsKLGraph ℓ k ↔ G.IsKLGraph k ℓ :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, IsKLGraph.compl⟩

/-- Graph isomorphisms preserve and reflect the `(k, ℓ)`-graph property. -/
theorem Iso.isKLGraph_iff (e : G ≃g H) {k ℓ : ℕ} : G.IsKLGraph k ℓ ↔ H.IsKLGraph k ℓ :=
  ⟨fun ⟨hpos, _, _, hP⟩ ↦ ⟨hpos, _, _, hP.map e⟩,
   fun ⟨hpos, _, _, hP⟩ ↦ ⟨hpos, _, _, hP.map e.symm⟩⟩

/-- Every complete graph on a nonempty vertex type is a `(0, 1)`-graph. -/
theorem isKLGraph_zero_one_of_eq_top [Nonempty V] (hG : G = ⊤) : G.IsKLGraph 0 1 := by
  refine ⟨by decide, Fin.elim0, fun _ ↦ Set.univ,
    fun i ↦ i.elim0, fun _ ↦ Set.univ_nonempty,
    fun i ↦ i.elim0, fun j₁ j₂ hne ↦ absurd (Subsingleton.elim j₁ j₂) hne,
    fun i ↦ i.elim0, ?_, fun i ↦ i.elim0, fun _ ↦ isClique_univ.mpr hG⟩
  ext v
  simp only [Set.iUnion_of_empty, Set.empty_union, Set.iUnion_const, Set.mem_univ]

/-- Every edgeless graph on a nonempty vertex type is a `(1, 0)`-graph. -/
theorem isKLGraph_one_zero_of_eq_bot [Nonempty V] (hG : G = ⊥) : G.IsKLGraph 1 0 :=
  isKLGraph_compl_iff.mp (isKLGraph_zero_one_of_eq_top (by rw [hG, compl_bot]))

/-- Every `(1, 1)`-graph is a split graph. -/
theorem IsKLGraph.isSplit_of_one_one (h : G.IsKLGraph 1 1) : G.IsSplit := by
  obtain ⟨_, I, C, hP⟩ := h
  refine isSplit_iff.mpr ⟨C 0, I 0, (hP.disjoint_indep_clique 0 0).symm, ?_,
    hP.isClique 0, hP.isIndepSet 0⟩
  have hU := hP.iUnion_eq_univ
  have hI : (⋃ i, I i) = I 0 := by
    ext v; exact ⟨fun hv ↦ by obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv; rwa [Fin.eq_zero i] at hi,
      fun hv ↦ Set.mem_iUnion.mpr ⟨0, hv⟩⟩
  have hC : (⋃ j, C j) = C 0 := by
    ext v; exact ⟨fun hv ↦ by obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv; rwa [Fin.eq_zero j] at hj,
      fun hv ↦ Set.mem_iUnion.mpr ⟨0, hv⟩⟩
  rw [hI, hC, Set.union_comm] at hU
  exact hU

/-- Every split partition `(K, I)` whose clique part `K` and independent part `I` are both
nonempty witnesses that `G` is a `(1, 1)`-graph. -/
theorem IsSplitPartition.isKLGraph_one_one {K I : Set V} (h : G.IsSplitPartition K I)
    (hK : K.Nonempty) (hI : I.Nonempty) : G.IsKLGraph 1 1 := by
  refine ⟨by decide, fun _ ↦ I, fun _ ↦ K, fun _ ↦ hI, fun _ ↦ hK,
    fun i₁ i₂ hne ↦ absurd (Subsingleton.elim i₁ i₂) hne,
    fun j₁ j₂ hne ↦ absurd (Subsingleton.elim j₁ j₂) hne,
    fun _ _ ↦ h.disjoint.symm, ?_, fun _ ↦ h.isIndepSet, fun _ ↦ h.isClique⟩
  ext v
  simp only [Set.iUnion_const, Set.mem_union, Set.mem_univ, iff_true]
  exact (h.mem_or_mem v).symm

/-- The complete join `(⊤ : SimpleGraph V).join (⊥ : SimpleGraph W)` of nonempty complete and
edgeless graphs is a `(1, 1)`-graph. -/
theorem isKLGraph_one_one_join_top_bot [Nonempty V] [Nonempty W] :
    ((⊤ : SimpleGraph V).join (⊥ : SimpleGraph W)).IsKLGraph 1 1 := by
  have hdisj : Disjoint (Set.range (Sum.inl : V → V ⊕ W)) (Set.range Sum.inr) :=
    Set.disjoint_left.mpr fun _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ Sum.inl_ne_inr (h₁.trans h₂.symm)
  have hsplit : ((⊤ : SimpleGraph V).join (⊥ : SimpleGraph W)).IsSplitPartition
      (Set.range Sum.inl) (Set.range Sum.inr) := by
    refine ⟨hdisj, Set.range_inl_union_range_inr, ?_, ?_⟩
    · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hne
      exact join_adj_inl.mpr (Sum.inl_injective.ne_iff.mp hne)
    · rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ _ hadj
      exact join_adj_inr.mp hadj
  exact hsplit.isKLGraph_one_one (Set.range_nonempty _) (Set.range_nonempty _)

/-- A graph substitution `H.subst Γ` over a finite index type `ι` with nonempty fibers admits a
`(k, ℓ)`-partition whenever `ι` splits into `ind` of size `k` (with edgeless fibers `Γ i = ⊥`)
and its complement `Finset.univ \ ind` of size `ℓ` (with complete fibers `Γ j = ⊤`), provided
`0 < k + ℓ`. -/
theorem isKLGraph_subst_of_finset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : SimpleGraph ι) {V : ι → Type*} (Γ : ∀ i, SimpleGraph (V i))
    (hV : ∀ i, Nonempty (V i)) (ind : Finset ι) {k ℓ : ℕ}
    (hk : ind.card = k) (hℓ : (Finset.univ \ ind).card = ℓ) (hpos : 0 < k + ℓ)
    (hind : ∀ i ∈ ind, Γ i = ⊥) (hcli : ∀ j ∉ ind, Γ j = ⊤) :
    (H.subst Γ).IsKLGraph k ℓ := by
  -- Reindex `ind` and its complement by `Fin k` and `Fin ℓ`, and form fiber parts.
  let e₁ : Fin k ≃ ind := (ind.equivFinOfCardEq hk).symm
  let e₂ : Fin ℓ ≃ (Finset.univ \ ind : Finset ι) := ((Finset.univ \ ind).equivFinOfCardEq hℓ).symm
  let I : Fin k → Set (Σ i : ι, V i) := fun a ↦ {x | x.1 = (e₁ a).val}
  let C : Fin ℓ → Set (Σ i : ι, V i) := fun b ↦ {x | x.1 = (e₂ b).val}
  refine ⟨hpos, I, C, fun a ↦ ?_, fun b ↦ ?_, fun a₁ a₂ hne ↦ ?_, fun b₁ b₂ hne ↦ ?_,
    fun a b ↦ ?_, ?_, fun a ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨v⟩ := hV (e₁ a).val; exact ⟨⟨(e₁ a).val, v⟩, rfl⟩
  · obtain ⟨v⟩ := hV (e₂ b).val; exact ⟨⟨(e₂ b).val, v⟩, rfl⟩
  · refine Set.disjoint_left.mpr fun ⟨i, _⟩ h₁ h₂ ↦ ?_
    exact hne (e₁.injective (Subtype.ext ((h₁.symm.trans h₂) : (e₁ a₁).val = (e₁ a₂).val)))
  · refine Set.disjoint_left.mpr fun ⟨i, _⟩ h₁ h₂ ↦ ?_
    exact hne (e₂.injective (Subtype.ext ((h₁.symm.trans h₂) : (e₂ b₁).val = (e₂ b₂).val)))
  · refine Set.disjoint_left.mpr fun ⟨i, _⟩ h₁ h₂ ↦ ?_
    exact (Finset.mem_sdiff.mp (e₂ b).property).2 (((h₁.symm.trans h₂) : (e₁ a).val =
        (e₂ b).val) ▸ (e₁ a).property)
  -- Verify covering of `Σ i, V i` by splitting on `i ∈ ind`.
  · ext ⟨i, v⟩
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true, I, C]
    by_cases hi : i ∈ ind
    · exact Or.inl ⟨e₁.symm ⟨i, hi⟩, congrArg Subtype.val (e₁.apply_symm_apply ⟨i, hi⟩).symm⟩
    · refine Or.inr ⟨e₂.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩, ?_⟩
      exact congrArg Subtype.val (e₂.apply_symm_apply ⟨i, _⟩).symm
  -- Each `I a` has fiber `Γ i = ⊥` (independent set), and each `C b` has `Γ j = ⊤` (clique).
  · rintro ⟨i₁, u⟩ hx ⟨i₂, v⟩ hy _ hadj
    change i₁ = (e₁ a).val at hx; change i₂ = (e₁ a).val at hy
    have heq : i₁ = i₂ := hx.trans hy.symm
    cases heq
    rw [subst_adj_mk_same, hind i₁ (hx ▸ (e₁ a).property)] at hadj
    exact hadj
  · rintro ⟨i₁, u⟩ hx ⟨i₂, v⟩ hy hne
    change i₁ = (e₂ b).val at hx; change i₂ = (e₂ b).val at hy
    have heq : i₁ = i₂ := hx.trans hy.symm
    cases heq
    rw [subst_adj_mk_same, hcli i₁ (hx ▸ (Finset.mem_sdiff.mp (e₂ b).property).2), top_adj]
    exact fun huv ↦ hne (congrArg (Sigma.mk i₁) huv)

end KLPartitionDefs

/-! ### 2. Partition recognition for `SimpleGraph.subst` and `SimpleGraph.join` -/

section PartitionRecognition

private lemma subst_mk_eq_of_eq {ι : Type*} {V : ι → Type*} {W : Type*}
    {S : ι → Set W} {G : SimpleGraph W} {Γ : ∀ i : ι, SimpleGraph (V i)}
    (e : ∀ i, G.induce (S i) ≃g Γ i) {i j : ι} (hij : i = j) {w : W}
    (hi : w ∈ S i) (hj : w ∈ S j) :
    (⟨i, e i ⟨w, hi⟩⟩ : Σ k : ι, V k) = ⟨j, e j ⟨w, hj⟩⟩ := by
  subst hij; rfl

/-- Recognize `G : SimpleGraph W` as a graph substitution `H.subst Γ` from a pairwise disjoint
covering partition `S : ι → Set W` whose induced subgraphs `G.induce (S i)` are isomorphic to
`Γ i` via `e i` and whose inter-part adjacency between `i ≠ j` matches `H.Adj i j`. -/
@[expose] noncomputable def substIsoOfPartition {W ι : Type*} {V : ι → Type*}
    (G : SimpleGraph W) (H : SimpleGraph ι) (Γ : ∀ i : ι, SimpleGraph (V i))
    (S : ι → Set W) (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hcov : (⋃ i, S i) = Set.univ) (e : ∀ i, G.induce (S i) ≃g Γ i)
    (hadj : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃u⦄, u ∈ S i → ∀ ⦃v⦄, v ∈ S j →
      (G.Adj u v ↔ H.Adj i j)) :
    G ≃g H.subst Γ :=
  { toFun := fun w ↦
      let hex : ∃ i : ι, w ∈ S i := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ w)
      ⟨hex.choose, e hex.choose ⟨w, hex.choose_spec⟩⟩
    invFun := fun x ↦ ((e x.1).symm x.2).val
    left_inv := fun w ↦ by simp only [RelIso.symm_apply_apply]
    right_inv := fun ⟨i, v⟩ ↦ by
      dsimp only
      have hex : ∃ j : ι, ((e i).symm v).val ∈ S j :=
        Set.mem_iUnion.mp (hcov ▸ Set.mem_univ _)
      have hii' : (Set.mem_iUnion.mp (hcov ▸ Set.mem_univ ((e i).symm v).val)).choose = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) hex.choose_spec ((e i).symm v).property
      rw [subst_mk_eq_of_eq e hii' _
          ((e i).symm v).property, Subtype.coe_eta, RelIso.apply_symm_apply]
    map_rel_iff' := fun {u v} ↦ by
      dsimp only
      let i : ι := (Set.mem_iUnion.mp (hcov ▸ Set.mem_univ u)).choose
      let j : ι := (Set.mem_iUnion.mp (hcov ▸ Set.mem_univ v)).choose
      have hu : u ∈ S i := (Set.mem_iUnion.mp (hcov ▸ Set.mem_univ u)).choose_spec
      have hv : v ∈ S j := (Set.mem_iUnion.mp (hcov ▸ Set.mem_univ v)).choose_spec
      change (H.subst Γ).Adj ⟨i, e i ⟨u, hu⟩⟩ ⟨j, e j ⟨v, hv⟩⟩ ↔ G.Adj u v
      rcases eq_or_ne i j with hij | hij
      · rw [subst_mk_eq_of_eq e hij hu (hij ▸ hu), subst_adj_mk_same, (e j).map_adj_iff]
        rfl
      · rw [subst_adj_mk_of_ne hij]
        exact (hadj hij hu hv).symm }

/-- Evaluating `(G.substIsoOfPartition ...).symm` on `x : Σ i : ι, V i`. -/
@[simp]
theorem substIsoOfPartition_symm_apply {W ι : Type*} {V : ι → Type*}
    (G : SimpleGraph W) (H : SimpleGraph ι) (Γ : ∀ i : ι, SimpleGraph (V i))
    (S : ι → Set W) (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hcov : (⋃ i, S i) = Set.univ) (e : ∀ i, G.induce (S i) ≃g Γ i)
    (hadj : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃u⦄, u ∈ S i → ∀ ⦃v⦄, v ∈ S j →
      (G.Adj u v ↔ H.Adj i j))
    (x : Σ i : ι, V i) :
    (G.substIsoOfPartition H Γ S hdisj hcov e hadj).symm x = ((e x.1).symm x.2).val := rfl

/-- Evaluating `SimpleGraph.substIsoOfPartition` on a vertex `w ∈ S i`. -/
theorem substIsoOfPartition_apply {W ι : Type*} {V : ι → Type*}
    (G : SimpleGraph W) (H : SimpleGraph ι) (Γ : ∀ i : ι, SimpleGraph (V i))
    (S : ι → Set W) (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hcov : (⋃ i, S i) = Set.univ) (e : ∀ i, G.induce (S i) ≃g Γ i)
    (hadj : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃u⦄, u ∈ S i → ∀ ⦃v⦄, v ∈ S j →
      (G.Adj u v ↔ H.Adj i j))
    {i : ι} {w : W} (hw : w ∈ S i) :
    G.substIsoOfPartition H Γ S hdisj hcov e hadj w = ⟨i, e i ⟨w, hw⟩⟩ := by
  have heq : (G.substIsoOfPartition H Γ S hdisj hcov e hadj) w =
      (G.substIsoOfPartition H Γ S hdisj hcov e hadj)
        ((G.substIsoOfPartition H Γ S hdisj hcov e hadj).symm ⟨i, e i ⟨w, hw⟩⟩) := by
    rw [substIsoOfPartition_symm_apply, RelIso.symm_apply_apply]
  rw [heq]
  exact (G.substIsoOfPartition H Γ S hdisj hcov e hadj).apply_symm_apply ⟨i, e i ⟨w, hw⟩⟩

/-- Recognize `G : SimpleGraph W` as a complete join `G₁.join G₂` from a disjoint bipartition
`S₁, S₂ : Set W` covering `Set.univ` with `G.induce S₁ ≃g G₁`, `G.induce S₂ ≃g G₂`, and
`G.IsCompleteBetween S₁ S₂`. -/
@[expose] noncomputable def joinIsoOfPartition {W V₁ V₂ : Type*}
    (G : SimpleGraph W) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (S₁ S₂ : Set W) (hdisj : Disjoint S₁ S₂) (hcov : S₁ ∪ S₂ = Set.univ)
    (e₁ : G.induce S₁ ≃g G₁) (e₂ : G.induce S₂ ≃g G₂)
    (hcomp : G.IsCompleteBetween S₁ S₂) : G ≃g G₁.join G₂ :=
  have hmem₂ : ∀ {w : W}, w ∉ S₁ → w ∈ S₂ := fun {w} hw₁ ↦
    (hcov ▸ Set.mem_univ w : w ∈ S₁ ∪ S₂).resolve_left hw₁
  let eqv : W ≃ V₁ ⊕ V₂ :=
    { toFun := fun w ↦
        @dite (V₁ ⊕ V₂) (w ∈ S₁) (Classical.propDecidable _)
          (fun hw ↦ .inl (e₁ ⟨w, hw⟩)) (fun hw ↦ .inr (e₂ ⟨w, hmem₂ hw⟩))
      invFun := fun
        | .inl u => (e₁.symm u).val
        | .inr v => (e₂.symm v).val
      left_inv := fun w ↦ by
        by_cases hw : w ∈ S₁
        · simp only [hw, ↓reduceDIte, RelIso.symm_apply_apply]
        · simp only [hw, ↓reduceDIte, RelIso.symm_apply_apply]
      right_inv := fun
        | .inl u => by
          simp only [(e₁.symm u).property, ↓reduceDIte, Subtype.coe_eta, RelIso.apply_symm_apply]
        | .inr v => by
          have hv : (e₂.symm v).val ∉ S₁ := Set.disjoint_right.mp hdisj (e₂.symm v).property
          simp only [hv, ↓reduceDIte, Subtype.coe_eta, RelIso.apply_symm_apply] }
  { toEquiv := eqv
    map_rel_iff' := fun {u v} ↦ by
      change (G₁.join G₂).Adj (eqv u) (eqv v) ↔ G.Adj u v
      by_cases hu : u ∈ S₁ <;> by_cases hv : v ∈ S₁
      · simp only [eqv, Equiv.coe_fn_mk, hu, ↓reduceDIte, hv, join_adj_inl, e₁.map_adj_iff]
        rfl
      · have hv₂ : v ∈ S₂ := hmem₂ hv
        simp only [eqv, Equiv.coe_fn_mk, hu, ↓reduceDIte, hv, join_adj_inl_inr, true_iff]
        exact hcomp hu hv₂
      · have hu₂ : u ∈ S₂ := hmem₂ hu
        simp only [eqv, Equiv.coe_fn_mk, hu, ↓reduceDIte, hv, join_adj_inr_inl, true_iff]
        exact (hcomp hv hu₂).symm
      · simp only [eqv, Equiv.coe_fn_mk, hu, ↓reduceDIte, hv, join_adj_inr, e₂.map_adj_iff]
        rfl }

/-- Evaluating `SimpleGraph.joinIsoOfPartition` on `w ∈ S₁`. -/
theorem joinIsoOfPartition_apply_left {W V₁ V₂ : Type*}
    (G : SimpleGraph W) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (S₁ S₂ : Set W) (hdisj : Disjoint S₁ S₂) (hcov : S₁ ∪ S₂ = Set.univ)
    (e₁ : G.induce S₁ ≃g G₁) (e₂ : G.induce S₂ ≃g G₂)
    (hcomp : G.IsCompleteBetween S₁ S₂) {w : W} (hw : w ∈ S₁) :
    G.joinIsoOfPartition G₁ G₂ S₁ S₂ hdisj hcov e₁ e₂ hcomp w = .inl (e₁ ⟨w, hw⟩) := by
  have heq : (G.joinIsoOfPartition G₁ G₂ S₁ S₂ hdisj hcov e₁ e₂ hcomp) w =
      (G.joinIsoOfPartition G₁ G₂ S₁ S₂ hdisj hcov e₁ e₂ hcomp)
        ((G.joinIsoOfPartition G₁ G₂ S₁ S₂ hdisj hcov e₁ e₂ hcomp).symm (.inl (e₁ ⟨w, hw⟩))) := by
    change _ = G.joinIsoOfPartition G₁ G₂ S₁ S₂ hdisj hcov e₁ e₂ hcomp (e₁.symm (e₁ ⟨w, hw⟩)).val
    rw [RelIso.symm_apply_apply]
  rw [heq]
  exact (G.joinIsoOfPartition G₁ G₂ S₁ S₂ hdisj hcov e₁ e₂ hcomp).apply_symm_apply
    (.inl (e₁ ⟨w, hw⟩))

/-- Evaluating `SimpleGraph.joinIsoOfPartition` on `w ∈ S₂`. -/
theorem joinIsoOfPartition_apply_right {W V₁ V₂ : Type*}
    (G : SimpleGraph W) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (S₁ S₂ : Set W) (hdisj : Disjoint S₁ S₂) (hcov : S₁ ∪ S₂ = Set.univ)
    (e₁ : G.induce S₁ ≃g G₁) (e₂ : G.induce S₂ ≃g G₂)
    (hcomp : G.IsCompleteBetween S₁ S₂) {w : W} (hw : w ∈ S₂) :
    G.joinIsoOfPartition G₁ G₂ S₁ S₂ hdisj hcov e₁ e₂ hcomp w = .inr (e₂ ⟨w, hw⟩) := by
  have heq : (G.joinIsoOfPartition G₁ G₂ S₁ S₂ hdisj hcov e₁ e₂ hcomp) w =
      (G.joinIsoOfPartition G₁ G₂ S₁ S₂ hdisj hcov e₁ e₂ hcomp)
        ((G.joinIsoOfPartition G₁ G₂ S₁ S₂ hdisj hcov e₁ e₂ hcomp).symm (.inr (e₂ ⟨w, hw⟩))) := by
    change _ = G.joinIsoOfPartition G₁ G₂ S₁ S₂ hdisj hcov e₁ e₂ hcomp (e₂.symm (e₂ ⟨w, hw⟩)).val
    rw [RelIso.symm_apply_apply]
  rw [heq]
  exact (G.joinIsoOfPartition G₁ G₂ S₁ S₂ hdisj hcov e₁ e₂ hcomp).apply_symm_apply
    (.inr (e₂ ⟨w, hw⟩))

/-- Evaluating `(G.joinIsoOfPartition ...).symm` on `Sum.inl u`. -/
@[simp]
theorem joinIsoOfPartition_symm_apply_inl {W V₁ V₂ : Type*}
    (G : SimpleGraph W) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (S₁ S₂ : Set W) (hdisj : Disjoint S₁ S₂) (hcov : S₁ ∪ S₂ = Set.univ)
    (e₁ : G.induce S₁ ≃g G₁) (e₂ : G.induce S₂ ≃g G₂)
    (hcomp : G.IsCompleteBetween S₁ S₂) (u : V₁) :
    (G.joinIsoOfPartition G₁ G₂ S₁ S₂ hdisj hcov e₁ e₂ hcomp).symm (.inl u) = (e₁.symm u).val :=
  rfl

/-- Evaluating `(G.joinIsoOfPartition ...).symm` on `Sum.inr v`. -/
@[simp]
theorem joinIsoOfPartition_symm_apply_inr {W V₁ V₂ : Type*}
    (G : SimpleGraph W) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (S₁ S₂ : Set W) (hdisj : Disjoint S₁ S₂) (hcov : S₁ ∪ S₂ = Set.univ)
    (e₁ : G.induce S₁ ≃g G₁) (e₂ : G.induce S₂ ≃g G₂)
    (hcomp : G.IsCompleteBetween S₁ S₂) (v : V₂) :
    (G.joinIsoOfPartition G₁ G₂ S₁ S₂ hdisj hcov e₁ e₂ hcomp).symm (.inr v) = (e₂.symm v).val :=
  rfl

/-- Congruence isomorphism `H.subst Γ₁ ≃g H.subst Γ₂` induced by fiberwise isomorphisms
`eΓ : ∀ i, Γ₁ i ≃g Γ₂ i`. -/
@[expose] def Iso.substFibers {ι : Type*} {V₁ V₂ : ι → Type*} (H : SimpleGraph ι)
    {Γ₁ : ∀ i, SimpleGraph (V₁ i)} {Γ₂ : ∀ i, SimpleGraph (V₂ i)}
    (eΓ : ∀ i, Γ₁ i ≃g Γ₂ i) : H.subst Γ₁ ≃g H.subst Γ₂ where
  toEquiv := Equiv.sigmaCongrRight fun i ↦ (eΓ i).toEquiv
  map_rel_iff' {x y} := by
    rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
    change (H.subst Γ₂).Adj ⟨i, eΓ i u⟩ ⟨j, eΓ j v⟩ ↔ (H.subst Γ₁).Adj ⟨i, u⟩ ⟨j, v⟩
    rcases eq_or_ne i j with rfl | hij
    · simp only [subst_adj_mk_same, (eΓ i).map_adj_iff]
    · simp only [subst_adj_mk_of_ne hij]

/-- Evaluating `SimpleGraph.Iso.substFibers` on `x : Σ i, V₁ i`. -/
@[simp]
theorem Iso.substFibers_apply {ι : Type*} {V₁ V₂ : ι → Type*} (H : SimpleGraph ι)
    {Γ₁ : ∀ i, SimpleGraph (V₁ i)} {Γ₂ : ∀ i, SimpleGraph (V₂ i)}
    (eΓ : ∀ i, Γ₁ i ≃g Γ₂ i) (x : Σ i, V₁ i) :
    Iso.substFibers H eΓ x = ⟨x.1, eΓ x.1 x.2⟩ := rfl

/-- The inverse of `SimpleGraph.Iso.substFibers H eΓ` equals `SimpleGraph.Iso.substFibers`
for the fiberwise inverses `fun i ↦ (eΓ i).symm`. -/
@[simp]
theorem Iso.substFibers_symm {ι : Type*} {V₁ V₂ : ι → Type*} (H : SimpleGraph ι)
    {Γ₁ : ∀ i, SimpleGraph (V₁ i)} {Γ₂ : ∀ i, SimpleGraph (V₂ i)}
    (eΓ : ∀ i, Γ₁ i ≃g Γ₂ i) :
    (Iso.substFibers H eΓ).symm = Iso.substFibers H fun i ↦ (eΓ i).symm := rfl

/-- Full congruence isomorphism `H₁.subst Γ₁ ≃g H₂.subst Γ₂` induced by an index-graph
isomorphism `eH : H₁ ≃g H₂` and fiberwise isomorphisms `eΓ : ∀ i, Γ₁ i ≃g Γ₂ (eH i)`. -/
@[expose] def Iso.substCongr {ι₁ ι₂ : Type*} {V₁ : ι₁ → Type*} {V₂ : ι₂ → Type*}
    {H₁ : SimpleGraph ι₁} {H₂ : SimpleGraph ι₂}
    {Γ₁ : ∀ i, SimpleGraph (V₁ i)} {Γ₂ : ∀ j, SimpleGraph (V₂ j)}
    (eH : H₁ ≃g H₂) (eΓ : ∀ i, Γ₁ i ≃g Γ₂ (eH i)) : H₁.subst Γ₁ ≃g H₂.subst Γ₂ where
  toEquiv := Equiv.sigmaCongr eH.toEquiv fun i ↦ (eΓ i).toEquiv
  map_rel_iff' {x y} := by
    rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
    change (H₂.subst Γ₂).Adj ⟨eH i, eΓ i u⟩ ⟨eH j, eΓ j v⟩ ↔ (H₁.subst Γ₁).Adj ⟨i, u⟩ ⟨j, v⟩
    rcases eq_or_ne i j with rfl | hij
    · simp only [subst_adj_mk_same, (eΓ i).map_adj_iff]
    · have he : eH i ≠ eH j := eH.injective.ne hij
      rw [subst_adj_mk_of_ne he, subst_adj_mk_of_ne hij, eH.map_adj_iff]

/-- Evaluating `SimpleGraph.Iso.substCongr` on `⟨i, u⟩` in fiber `i : ι₁`. -/
@[simp]
theorem Iso.substCongr_apply {ι₁ ι₂ : Type*} {V₁ : ι₁ → Type*} {V₂ : ι₂ → Type*}
    {H₁ : SimpleGraph ι₁} {H₂ : SimpleGraph ι₂}
    {Γ₁ : ∀ i, SimpleGraph (V₁ i)} {Γ₂ : ∀ j, SimpleGraph (V₂ j)}
    (eH : H₁ ≃g H₂) (eΓ : ∀ i, Γ₁ i ≃g Γ₂ (eH i)) (i : ι₁) (u : V₁ i) :
    eH.substCongr eΓ ⟨i, u⟩ = ⟨eH i, eΓ i u⟩ := rfl

/-- Evaluating the inverse of `SimpleGraph.Iso.substCongr` on `⟨j, v⟩` in the target fiber
`j : ι₂`. -/
theorem Iso.substCongr_symm_apply {ι₁ ι₂ : Type*} {V₁ : ι₁ → Type*} {V₂ : ι₂ → Type*}
    {H₁ : SimpleGraph ι₁} {H₂ : SimpleGraph ι₂}
    {Γ₁ : ∀ i, SimpleGraph (V₁ i)} {Γ₂ : ∀ j, SimpleGraph (V₂ j)}
    (eH : H₁ ≃g H₂) (eΓ : ∀ i, Γ₁ i ≃g Γ₂ (eH i)) (j : ι₂) (v : V₂ j) :
    (eH.substCongr eΓ).symm ⟨j, v⟩ =
      ⟨eH.symm j, (eΓ (eH.symm j)).symm (cast (congrArg V₂ (eH.apply_symm_apply j).symm) v)⟩ := by
  have heq : ⟨j, v⟩ = eH.substCongr eΓ
      ⟨eH.symm j, (eΓ (eH.symm j)).symm (cast (congrArg V₂ (eH.apply_symm_apply j).symm) v)⟩ := by
    rw [Iso.substCongr_apply, (eΓ (eH.symm j)).apply_symm_apply]
    exact Sigma.ext (eH.apply_symm_apply j).symm (cast_heq _ v).symm
  conv_lhs => rw [heq, RelIso.symm_apply_apply]

end PartitionRecognition

/-! ### 3. Degree and clique-number invariants for joins -/

section JoinInvariants

/-- Commuted right-summand degree formula for a complete join:
`(G₁.join G₂).degree (.inr w) = Fintype.card V + G₂.degree w`. -/
theorem degree_join_inr_eq_card_add {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (w : W) :
    (G₁.join G₂).degree (.inr w) = Fintype.card V + G₂.degree w := by
  rw [degree_join_inr, add_comm]

/-- The clique number of `G.join (⊤ : SimpleGraph (Fin n))` equals `G.cliqueNum + n`. -/
theorem cliqueNum_join_top_right {V : Type*} [Finite V] (G : SimpleGraph V) (n : ℕ) :
    (G.join (⊤ : SimpleGraph (Fin n))).cliqueNum = G.cliqueNum + n := by
  rw [cliqueNum_join, cliqueNum_top, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The clique number of `G.join (⊥ : SimpleGraph W)` for finite nonempty `W` equals
`G.cliqueNum + 1`. -/
theorem cliqueNum_join_bot_right {V W : Type*} [Finite V] [Finite W] [Nonempty W]
    (G : SimpleGraph V) :
    (G.join (⊥ : SimpleGraph W)).cliqueNum = G.cliqueNum + 1 := by
  rw [cliqueNum_join, cliqueNum_bot]

end JoinInvariants

/-! ### 4. Concrete examples and separation results -/

section Witnesses

/-- The `4`-vertex diamond graph `diamondGraph` is a `(1, 1)`-graph. -/
theorem isKLGraph_one_one_diamondGraph : diamondGraph.IsKLGraph 1 1 :=
  isSplitPartition_diamondGraph.isKLGraph_one_one ⟨1, by simp⟩ ⟨0, by simp⟩

/-- Explicit join recognition isomorphism identifying `diamondGraph` with
`(⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 2))`. -/
@[expose] noncomputable def diamondGraphIsoJoinTopBot :
    diamondGraph ≃g (⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 2)) :=
  let pairIso {a b : Fin 4} (hab : a ≠ b) (H : SimpleGraph (Fin 2))
      (hadj : diamondGraph.Adj a b ↔ H.Adj 0 1) :
      diamondGraph.induce ({a, b} : Set (Fin 4)) ≃g H :=
    { toFun := fun ⟨x, _⟩ ↦ if x = a then 0 else 1
      invFun := fun i ↦ if i = 0 then ⟨a, Or.inl rfl⟩ else ⟨b, Or.inr rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by rcases hx with rfl | rfl <;> simp [hab.symm]
      right_inv := fun i ↦ by fin_cases i <;> simp [hab.symm]
      map_rel_iff' {u v} := by
        rcases u with ⟨x, hx⟩; rcases v with ⟨y, hy⟩
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · simp [SimpleGraph.irrefl]
        · simpa [hab.symm] using hadj.symm
        · simpa [hab.symm, adj_comm] using hadj.symm
        · simp [hab.symm, SimpleGraph.irrefl] }
  diamondGraph.joinIsoOfPartition ⊤ ⊥ {1, 2} {0, 3}
    isSplitPartition_diamondGraph.disjoint
    isSplitPartition_diamondGraph.union_eq_univ
    (pairIso (by decide) ⊤ (by decide))
    (pairIso (by decide) ⊥ (by decide))
    (fun x hx y hy ↦ by rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide)

/-- The `4`-cycle `cycleGraph 4` is not a `(1, 1)`-graph (separating `(2, 0)`-graphs from
`(1, 1)`-graphs). -/
theorem not_isKLGraph_one_one_cycleGraph_four : ¬ (cycleGraph 4).IsKLGraph 1 1 :=
  fun h ↦ not_isSplit_cycleGraph_four h.isSplit_of_one_one

/-- The `4`-cycle `cycleGraph 4` is a `(2, 0)`-graph via the bipartition `{0, 2}`, `{1, 3}`. -/
theorem isKLGraph_two_zero_cycleGraph_four : (cycleGraph 4).IsKLGraph 2 0 := by
  let I : Fin 2 → Set (Fin 4)
    | 0 => {0, 2}
    | 1 => {1, 3}
  refine ⟨by decide, I, Fin.elim0, fun i ↦ ?_, fun j ↦ j.elim0, fun i₁ i₂ hne ↦ ?_,
    fun j₁ ↦ j₁.elim0, fun _ j ↦ j.elim0, ?_, fun i ↦ ?_, fun j ↦ j.elim0⟩
  · fin_cases i
    · exact ⟨0, Or.inl rfl⟩
    · exact ⟨1, Or.inl rfl⟩
  · dsimp only
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    fin_cases i₁ <;> fin_cases i₂
    · exact hne rfl
    · rcases hx₁ with rfl | rfl <;> simp only [I, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.reduceEq, or_self] at hx₂
    · rcases hx₁ with rfl | rfl <;> simp only [I, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.reduceEq, or_self] at hx₂
    · exact hne rfl
  · ext x
    fin_cases x <;>
      simp only [Set.iUnion_of_empty, Set.union_empty, Set.mem_iUnion, Set.mem_univ, iff_true]
    · exact ⟨0, Or.inl rfl⟩
    · exact ⟨1, Or.inl rfl⟩
    · exact ⟨0, Or.inr rfl⟩
    · exact ⟨1, Or.inr rfl⟩
  · fin_cases i <;> intro x hx y hy hne <;>
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact absurd rfl hne | decide

/-- The complete graph `(⊤ : SimpleGraph (Fin 2))` is not a `(1, 0)`-graph. -/
theorem not_isKLGraph_one_zero_top_fin_two : ¬ (⊤ : SimpleGraph (Fin 2)).IsKLGraph 1 0 := by
  rintro ⟨_, I, C, hP⟩
  have hU : I 0 = Set.univ := by
    have hu := hP.iUnion_eq_univ
    have hI : (⋃ i, I i) = I 0 := by
      ext v; exact ⟨fun hv ↦ by obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv; rwa [Fin.eq_zero i] at hi,
        fun hv ↦ Set.mem_iUnion.mpr ⟨0, hv⟩⟩
    have hC : (⋃ j, C j) = ∅ := Set.iUnion_of_empty C
    rwa [hI, hC, Set.union_empty] at hu
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  exact hP.isIndepSet 0 (hU ▸ Set.mem_univ 0) (hU ▸ Set.mem_univ 1) (by decide) hadj

end Witnesses

end SimpleGraph
