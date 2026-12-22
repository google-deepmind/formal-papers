module

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.TrianglePacking.CliqueDecomposition

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Clique-Decompositions, Intersection Graphs, and Monochromatic-Clique Colorings

This module develops the theory of nontrivial edge-disjoint clique-decompositions `(H, 𝒟)` on
Mathlib `SimpleGraph` carriers (`SimpleGraph.IsEdgeDisjointCliqueDecomp` from
`PaperLib.Combinatorics.TrianglePacking.CliqueDecomposition`):

1. **Unique-edge characterization and intersection graph (`cliqueDecompIntersectionGraph`,
   `cliqueDecompAtVertex`)**: equivalence between pairwise-linear edge coverage and unique edge
   partitioning, the intersection graph `I(𝒟)` on `↥𝒟`, vertex incidence cliques `𝒟_w`,
   neighborhood partitions $N_H(w) = \bigsqcup_{D \in \mathcal{D}_w} (D \setminus \{w\})$, degree
   bounds $|\mathcal{D}_w| \le d_H(w)$, and global size bounds $|\mathcal{D}| \le |E(H)| \le
   \binom{|W|}{2}$.
2. **Monochromatic-clique edge colorings (`SimpleGraph.IsCliqueDecompEdgeColoring`)**:
   equivalence between colorings of `I(𝒟)` (`(cliqueDecompIntersectionGraph 𝒟).Coloring C`) and
   `𝒟`-compatible edge colorings of `H` (`SimpleGraph.equivCliqueDecompColoring`),
   together with the all-`2`-clique specialization `𝒟 = H.singleEdgeCliqueDecomp` identifying
   `I(E(H)) ≃g H.lineGraph` and `𝒟`-compatible edge colorings with proper edge colorings.
3. **Completion to complete graphs**: adjoining all non-edges of `H` (`Hᶜ.singleEdgeCliqueDecomp`)
   as `2`-cliques yields a clique-decomposition of `⊤ : SimpleGraph W` into which `I(𝒟)` embeds as
   an induced subgraph.
4. **Sharpness witnesses**: the sunflower decomposition `{Finset.univ}` (`χ = 1`) and the
   near-pencil decomposition on `Fin n` (`n ≥ 3`) with `I(𝒟_np) ≃g K_n` and `χ = n`.

## Main declarations

- `SimpleGraph.isEdgeDisjointCliqueDecomp_iff_existsUnique`,
  `SimpleGraph.cliqueDecompIntersectionGraph`, `SimpleGraph.cliqueDecompIntersectionGraph_def`,
  `SimpleGraph.cliqueDecompIntersectionGraph_adj`,
  `SimpleGraph.cliqueDecompIntersectionGraph_adj_iff_not_disjoint`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp.intersectionGraph_adj_iff_ncard_eq_one`,
  `SimpleGraph.cliqueDecompAtVertex`, `SimpleGraph.cliqueDecompAtVertex_def`,
  `SimpleGraph.mem_cliqueDecompAtVertex`, `SimpleGraph.isClique_cliqueDecompAtVertex`.
- `SimpleGraph.IsEdgeDisjointCliqueDecomp.neighborFinset_eq_biUnion`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp.card_cliqueDecompAtVertex_le_degree`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp.card_le_card_edgeFinset`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp.card_le_choose_two`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp.eq_empty_iff_eq_bot`.
- `SimpleGraph.IsCliqueDecompEdgeColoring`, `SimpleGraph.isCliqueDecompEdgeColoring_def`,
  `SimpleGraph.isCliqueDecompEdgeColoring_iff`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp.exists_edge_in_clique`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp.isCliqueDecompEdgeColoring_iff_incident`,
  `SimpleGraph.equivCliqueDecompColoring`, `SimpleGraph.equivCliqueDecompColoring_apply`,
  `SimpleGraph.equivCliqueDecompColoring_symm_apply`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp.colorable_intersectionGraph_iff_exists_edgeColoring`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp.all_card_eq_two_iff_eq_singleEdgeCliqueDecomp`,
  `SimpleGraph.singleEdgeIntersectionGraphIsoLineGraph`,
  `SimpleGraph.isCliqueDecompEdgeColoring_singleEdgeCliqueDecomp_iff`.
- `SimpleGraph.IsEdgeDisjointCliqueDecomp.disjoint_compl_singleEdgeCliqueDecomp`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp.union_compl_singleEdgeCliqueDecomp`,
  `SimpleGraph.intersectionGraphUnionComplEmb`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp.colorable_of_colorable_union_compl`.
- `SimpleGraph.sunflowerCliqueDecomp`,
  `SimpleGraph.isEdgeDisjointCliqueDecomp_top_sunflowerCliqueDecomp`,
  `SimpleGraph.chromaticNumber_cliqueDecompIntersectionGraph_sunflowerCliqueDecomp`,
  `SimpleGraph.nearPencilLast`, `SimpleGraph.nearPencilCliqueDecomp`,
  `SimpleGraph.isEdgeDisjointCliqueDecomp_top_nearPencilCliqueDecomp`,
  `SimpleGraph.nearPencilIntersectionGraphIsoTop`,
  `SimpleGraph.colorable_cliqueDecompIntersectionGraph_nearPencilCliqueDecomp`,
  `SimpleGraph.not_colorable_cliqueDecompIntersectionGraph_nearPencilCliqueDecomp_sub_one`,
  `SimpleGraph.chromaticNumber_cliqueDecompIntersectionGraph_nearPencilCliqueDecomp`.

## References

* John Baptist Gauci, Jean Paul Zerafa, *The Erd\H{o}s--Faber--Lov\'{a}sz Conjecture revisited*,
  arXiv:2103.00875 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Unique-Edge Characterization, Intersection Graphs, and Vertex Incidence -/

section Foundations

variable {W : Type*}

/-- An edge-disjoint clique decomposition `(H, 𝒟)` is equivalently a collection of nontrivial
cliques of `H` such that every edge of `H` lies in a unique clique of `𝒟`. -/
theorem isEdgeDisjointCliqueDecomp_iff_existsUnique [DecidableEq W] {H : SimpleGraph W}
    {𝒟 : Finset (Finset W)} :
    H.IsEdgeDisjointCliqueDecomp 𝒟 ↔
      (∀ D ∈ 𝒟, H.IsClique (D : Set W) ∧ 2 ≤ D.card) ∧
      ∀ ⦃u v : W⦄, H.Adj u v → ∃! D, D ∈ 𝒟 ∧ u ∈ D ∧ v ∈ D := by
  constructor
  · intro h𝒟
    exact ⟨h𝒟.1, fun {_ _} huv ↦ h𝒟.unique_mem_of_adj huv⟩
  · rintro ⟨hcl, huniq⟩
    refine ⟨hcl, fun D₁ h₁ D₂ h₂ hne ↦ ?_, fun {u v} huv ↦ ?_⟩
    · dsimp only
      rw [Finset.card_le_one]
      intro u hu v hv
      rw [Finset.mem_inter] at hu hv
      by_contra huv
      have hadj : H.Adj u v := (hcl D₁ h₁).1 hu.1 hv.1 huv
      obtain ⟨D, _, hDuniq⟩ := huniq hadj
      exact hne ((hDuniq D₁ ⟨h₁, hu.1, hv.1⟩).trans (hDuniq D₂ ⟨h₂, hu.2, hv.2⟩).symm)
    · obtain ⟨D, hD, _⟩ := huniq huv
      exact ⟨D, hD⟩

/-- The **intersection graph** `I(𝒟)` of a family `𝒟 : Finset (Finset W)`: two distinct cliques in
`𝒟` are adjacent iff they intersect nonemptily. -/
@[expose] def cliqueDecompIntersectionGraph (𝒟 : Finset (Finset W)) : SimpleGraph ↥𝒟 where
  Adj D₁ D₂ := D₁ ≠ D₂ ∧ ((D₁.val : Set W) ∩ (D₂.val : Set W)).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [Set.inter_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.cliqueDecompIntersectionGraph`. -/
lemma cliqueDecompIntersectionGraph_def (𝒟 : Finset (Finset W)) :
    cliqueDecompIntersectionGraph 𝒟 =
      { Adj := fun D₁ D₂ : ↥𝒟 ↦ D₁ ≠ D₂ ∧ ((D₁.val : Set W) ∩ (D₂.val : Set W)).Nonempty
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [Set.inter_comm] using h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

/-- Adjacency characterization of `SimpleGraph.cliqueDecompIntersectionGraph`. -/
@[simp, grind =]
theorem cliqueDecompIntersectionGraph_adj {𝒟 : Finset (Finset W)} (D₁ D₂ : ↥𝒟) :
    (cliqueDecompIntersectionGraph 𝒟).Adj D₁ D₂ ↔
      D₁ ≠ D₂ ∧ ((D₁.val : Set W) ∩ (D₂.val : Set W)).Nonempty :=
  Iff.rfl

/-- Adjacency in `SimpleGraph.cliqueDecompIntersectionGraph` via `Finset.Disjoint`. -/
theorem cliqueDecompIntersectionGraph_adj_iff_not_disjoint
    {𝒟 : Finset (Finset W)} (D₁ D₂ : ↥𝒟) :
    (cliqueDecompIntersectionGraph 𝒟).Adj D₁ D₂ ↔ D₁ ≠ D₂ ∧ ¬ Disjoint D₁.val D₂.val := by
  rw [cliqueDecompIntersectionGraph_adj, Finset.not_disjoint_iff]
  rfl

/-- In an edge-disjoint clique decomposition `(H, 𝒟)`, distinct cliques are adjacent in `I(𝒟)`
iff they share exactly one vertex (`ncard = 1`). -/
theorem IsEdgeDisjointCliqueDecomp.intersectionGraph_adj_iff_ncard_eq_one [DecidableEq W]
    {H : SimpleGraph W} {𝒟 : Finset (Finset W)} (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟)
    (D₁ D₂ : ↥𝒟) :
    (cliqueDecompIntersectionGraph 𝒟).Adj D₁ D₂ ↔
      D₁ ≠ D₂ ∧ ((D₁.val : Set W) ∩ (D₂.val : Set W)).ncard = 1 := by
  rw [cliqueDecompIntersectionGraph_adj]
  refine and_congr_right fun hne ↦ ?_
  have hle : #(D₁.val ∩ D₂.val) ≤ 1 :=
      h𝒟.card_inter_le_one D₁.property D₂.property (fun h ↦ hne (Subtype.ext h))
  have hncard : ((D₁.val : Set W) ∩ (D₂.val : Set W)).ncard = #(D₁.val ∩ D₂.val) := by
    rw [← Finset.coe_inter, Set.ncard_coe_finset]
  rw [hncard]
  constructor
  · rintro ⟨w, hw₁, hw₂⟩
    have hpos : 0 < #(D₁.val ∩ D₂.val) := Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hw₁, hw₂⟩⟩
    omega
  · intro h1
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < #(D₁.val ∩ D₂.val))
    exact ⟨w, Finset.mem_inter.mp hw⟩

/-- The finset `𝒟_w` of cliques in `𝒟` containing a vertex `w`. -/
@[expose] def cliqueDecompAtVertex [DecidableEq W] (𝒟 : Finset (Finset W)) (w : W) :
    Finset (Finset W) :=
  𝒟.filter (fun D ↦ w ∈ D)

/-- Definitional expansion of `SimpleGraph.cliqueDecompAtVertex`. -/
lemma cliqueDecompAtVertex_def [DecidableEq W] (𝒟 : Finset (Finset W)) (w : W) :
    cliqueDecompAtVertex 𝒟 w = 𝒟.filter (fun D ↦ w ∈ D) :=
  rfl

/-- Membership characterization of `SimpleGraph.cliqueDecompAtVertex`. -/
@[simp, grind =]
theorem mem_cliqueDecompAtVertex [DecidableEq W] {𝒟 : Finset (Finset W)} {w : W}
    {D : Finset W} :
    D ∈ cliqueDecompAtVertex 𝒟 w ↔ D ∈ 𝒟 ∧ w ∈ D := by
  rw [cliqueDecompAtVertex_def, Finset.mem_filter]

/-- The cliques of `𝒟` containing a common vertex `w` form a clique in
`cliqueDecompIntersectionGraph 𝒟`. -/
theorem isClique_cliqueDecompAtVertex (𝒟 : Finset (Finset W)) (w : W) :
    (cliqueDecompIntersectionGraph 𝒟).IsClique { D : ↥𝒟 | w ∈ D.val } := by
  intro D₁ h₁ D₂ h₂ hne
  exact ⟨hne, w, h₁, h₂⟩

end Foundations

/-! ### 2. Structural Properties of Clique-Decompositions -/

section StructuralProperties

variable {W : Type*} {H : SimpleGraph W} {𝒟 : Finset (Finset W)}

/-- In a clique-decomposition `(H, 𝒟)`, the neighborhood `H.neighborFinset w` decomposes as the
disjoint union of `D.erase w` over all `D ∈ cliqueDecompAtVertex 𝒟 w`. -/
theorem IsEdgeDisjointCliqueDecomp.neighborFinset_eq_biUnion [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟) (w : W) :
    H.neighborFinset w = (cliqueDecompAtVertex 𝒟 w).biUnion (fun D ↦ D.erase w) ∧
      (cliqueDecompAtVertex 𝒟 w : Set (Finset W)).PairwiseDisjoint (fun D ↦ D.erase w) := by
  refine ⟨?_, ?_⟩
  · ext z
    simp only [mem_neighborFinset, Finset.mem_biUnion, mem_cliqueDecompAtVertex, Finset.mem_erase]
    constructor
    · intro hwz
      obtain ⟨D, hD𝒟, hwD, hzD⟩ := h𝒟.2.2 hwz
      exact ⟨D, ⟨hD𝒟, hwD⟩, hwz.ne', hzD⟩
    · rintro ⟨D, ⟨hD𝒟, hwD⟩, hzw, hzD⟩
      exact h𝒟.isClique hD𝒟 hwD hzD hzw.symm
  · intro D₁ h₁ D₂ h₂ hne
    rw [Finset.mem_coe, mem_cliqueDecompAtVertex] at h₁ h₂
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rw [Finset.mem_erase] at hz₁ hz₂
    have hle := h𝒟.card_inter_le_one h₁.1 h₂.1 hne
    have hsub : ({w, z} : Finset W) ⊆ D₁ ∩ D₂ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_inter.mpr ⟨h₁.2, h₂.2⟩
      · rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_inter.mpr ⟨hz₁.2, hz₂.2⟩
    have h2 : 2 ≤ #(D₁ ∩ D₂) := (Finset.card_pair hz₁.1.symm).symm ▸ Finset.card_le_card hsub
    omega

/-- For every vertex `w`, `#(cliqueDecompAtVertex 𝒟 w) ≤ H.degree w`. -/
theorem IsEdgeDisjointCliqueDecomp.card_cliqueDecompAtVertex_le_degree [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟) (w : W) :
    #(cliqueDecompAtVertex 𝒟 w) ≤ H.degree w := by
  obtain ⟨hunion, hdisj⟩ := h𝒟.neighborFinset_eq_biUnion w
  have hdeg : H.degree w = ∑ D ∈ cliqueDecompAtVertex 𝒟 w, #(D.erase w) := by
    rw [← card_neighborFinset_eq_degree, hunion, Finset.card_biUnion hdisj]
  rw [hdeg, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun D hD ↦ ?_
  obtain ⟨hD𝒟, hwD⟩ := mem_cliqueDecompAtVertex.mp hD
  have h2 := h𝒟.two_le_card hD𝒟
  rw [Finset.card_erase_of_mem hwD]
  omega

/-- Every clique decomposition `(H, 𝒟)` satisfies `#𝒟 ≤ #H.edgeFinset`. -/
theorem IsEdgeDisjointCliqueDecomp.card_le_card_edgeFinset [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟) : #𝒟 ≤ #H.edgeFinset := by
  rw [h𝒟.card_edgeFinset_eq_sum_choose_two, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun D hD ↦ ?_
  have h2 := h𝒟.two_le_card hD
  calc 1 = Nat.choose 2 2 := rfl
    _ ≤ D.card.choose 2 := Nat.choose_le_choose 2 h2

/-- Every clique decomposition `(H, 𝒟)` on `W` satisfies `#𝒟 ≤ (Fintype.card W).choose 2`. -/
theorem IsEdgeDisjointCliqueDecomp.card_le_choose_two [Fintype W] [DecidableEq W]
    (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟) : #𝒟 ≤ (Fintype.card W).choose 2 := by
  classical
  calc #𝒟 ≤ #H.edgeFinset := h𝒟.card_le_card_edgeFinset
    _ ≤ #(⊤ : SimpleGraph W).edgeFinset := Finset.card_le_card (edgeFinset_mono le_top)
    _ = (Fintype.card W).choose 2 := card_edgeFinset_top_eq_card_choose_two

/-- A clique decomposition `(H, 𝒟)` is empty iff `H = ⊥`. -/
theorem IsEdgeDisjointCliqueDecomp.eq_empty_iff_eq_bot [DecidableEq W]
    (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟) : 𝒟 = ∅ ↔ H = ⊥ := by
  constructor
  · rintro rfl
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    obtain ⟨D, hD, _⟩ := h𝒟.2.2 huv
    exact Finset.notMem_empty D hD
  · rintro rfl
    exact isEdgeDisjointCliqueDecomp_bot_iff.mp h𝒟

end StructuralProperties

/-! ### 3. Monochromatic-Clique Edge Colorings and the All-2-Clique Specialization -/

section EdgeColoring

variable {W C : Type*}

/-- An edge labeling `ψ : H.EdgeLabeling C` is **`𝒟`-compatible**
(`H.IsCliqueDecompEdgeColoring 𝒟 ψ`) if every clique `D ∈ 𝒟` is monochromatic under `ψ` and any
two distinct intersecting cliques `D₁, D₂ ∈ 𝒟` receive distinct edge colors. -/
@[expose] def IsCliqueDecompEdgeColoring (H : SimpleGraph W) (𝒟 : Finset (Finset W))
    (ψ : H.EdgeLabeling C) : Prop :=
  (∀ D ∈ 𝒟, ∀ e₁ e₂ : H.edgeSet,
    (∀ v ∈ (e₁ : Sym2 W), v ∈ D) → (∀ v ∈ (e₂ : Sym2 W), v ∈ D) → ψ e₁ = ψ e₂) ∧
  (∀ D₁ ∈ 𝒟, ∀ D₂ ∈ 𝒟, D₁ ≠ D₂ → ¬ Disjoint D₁ D₂ →
    ∀ e₁ e₂ : H.edgeSet,
      (∀ v ∈ (e₁ : Sym2 W), v ∈ D₁) → (∀ v ∈ (e₂ : Sym2 W), v ∈ D₂) → ψ e₁ ≠ ψ e₂)

/-- Definitional expansion of `SimpleGraph.IsCliqueDecompEdgeColoring`. -/
lemma isCliqueDecompEdgeColoring_def (H : SimpleGraph W) (𝒟 : Finset (Finset W))
    (ψ : H.EdgeLabeling C) :
    H.IsCliqueDecompEdgeColoring 𝒟 ψ ↔
      (∀ D ∈ 𝒟, ∀ e₁ e₂ : H.edgeSet,
        (∀ v ∈ (e₁ : Sym2 W), v ∈ D) → (∀ v ∈ (e₂ : Sym2 W), v ∈ D) → ψ e₁ = ψ e₂) ∧
      (∀ D₁ ∈ 𝒟, ∀ D₂ ∈ 𝒟, D₁ ≠ D₂ → ¬ Disjoint D₁ D₂ →
        ∀ e₁ e₂ : H.edgeSet,
          (∀ v ∈ (e₁ : Sym2 W), v ∈ D₁) → (∀ v ∈ (e₂ : Sym2 W), v ∈ D₂) → ψ e₁ ≠ ψ e₂) :=
  Iff.rfl

/-- Logical characterization of `SimpleGraph.IsCliqueDecompEdgeColoring`. -/
theorem isCliqueDecompEdgeColoring_iff {H : SimpleGraph W} {𝒟 : Finset (Finset W)}
    {ψ : H.EdgeLabeling C} :
    H.IsCliqueDecompEdgeColoring 𝒟 ψ ↔
      (∀ D ∈ 𝒟, ∀ e₁ e₂ : H.edgeSet,
        (∀ v ∈ (e₁ : Sym2 W), v ∈ D) → (∀ v ∈ (e₂ : Sym2 W), v ∈ D) → ψ e₁ = ψ e₂) ∧
      (∀ D₁ ∈ 𝒟, ∀ D₂ ∈ 𝒟, D₁ ≠ D₂ → ¬ Disjoint D₁ D₂ →
        ∀ e₁ e₂ : H.edgeSet,
          (∀ v ∈ (e₁ : Sym2 W), v ∈ D₁) → (∀ v ∈ (e₂ : Sym2 W), v ∈ D₂) → ψ e₁ ≠ ψ e₂) :=
  Iff.rfl

private lemma exists_clique_of_edge [DecidableEq W] {H : SimpleGraph W} {𝒟 : Finset (Finset W)}
    (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟) (e : H.edgeSet) :
    ∃ D ∈ 𝒟, ∀ v ∈ (e : Sym2 W), v ∈ D := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  obtain ⟨D, hD, hu, hv⟩ := h𝒟.2.2 he
  exact ⟨D, hD, fun w hw ↦ by
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩

private noncomputable def edgeCliqueOf [DecidableEq W] {H : SimpleGraph W} {𝒟 : Finset (Finset W)}
    (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟) (e : H.edgeSet) : ↥𝒟 :=
  ⟨(exists_clique_of_edge h𝒟 e).choose, (exists_clique_of_edge h𝒟 e).choose_spec.1⟩

private lemma edgeCliqueOf_mem_forall [DecidableEq W] {H : SimpleGraph W} {𝒟 : Finset (Finset W)}
    (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟) (e : H.edgeSet) :
    ∀ v ∈ (e : Sym2 W), v ∈ (edgeCliqueOf h𝒟 e).val :=
  (exists_clique_of_edge h𝒟 e).choose_spec.2

private lemma edgeCliqueOf_eq_of_subset [DecidableEq W] {H : SimpleGraph W} {𝒟 : Finset (Finset W)}
    (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟) {e : H.edgeSet} {D : ↥𝒟}
    (hsub : ∀ v ∈ (e : Sym2 W), v ∈ D.val) : edgeCliqueOf h𝒟 e = D := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  have huv : H.Adj u v := he
  have h1 : (edgeCliqueOf h𝒟 ⟨s(u, v), he⟩).val ∈ 𝒟 ∧
      u ∈ (edgeCliqueOf h𝒟 ⟨s(u, v), he⟩).val ∧
      v ∈ (edgeCliqueOf h𝒟 ⟨s(u, v), he⟩).val :=
    ⟨(edgeCliqueOf h𝒟 ⟨s(u, v), he⟩).property,
      edgeCliqueOf_mem_forall h𝒟 ⟨s(u, v), he⟩ u (Sym2.mem_mk_left u v),
      edgeCliqueOf_mem_forall h𝒟 ⟨s(u, v), he⟩ v (Sym2.mem_mk_right u v)⟩
  have h2 : D.val ∈ 𝒟 ∧ u ∈ D.val ∧ v ∈ D.val :=
    ⟨D.property, hsub u (Sym2.mem_mk_left u v), hsub v (Sym2.mem_mk_right u v)⟩
  obtain ⟨D₀, _, huniq⟩ := h𝒟.unique_mem_of_adj huv
  exact Subtype.ext ((huniq _ h1).trans (huniq _ h2).symm)

/-- Every clique `D ∈ 𝒟` in an edge-disjoint clique decomposition of `H` contains at least one
edge of `H`. -/
theorem IsEdgeDisjointCliqueDecomp.exists_edge_in_clique [DecidableEq W] {H : SimpleGraph W}
    {𝒟 : Finset (Finset W)} (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟) (D : ↥𝒟) :
    ∃ e : H.edgeSet, ∀ v ∈ (e : Sym2 W), v ∈ D.val := by
  have h2 : 1 < D.val.card := by
    have := h𝒟.two_le_card D.property
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h2
  refine ⟨⟨s(u, v), h𝒟.isClique D.property hu hv huv⟩, fun w hw ↦ ?_⟩
  rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption

private lemma exists_edge_at_vertex_in_clique [DecidableEq W] {H : SimpleGraph W}
    {𝒟 : Finset (Finset W)} (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟) (D : ↥𝒟) {w : W}
    (hw : w ∈ D.val) :
    ∃ e : H.edgeSet, w ∈ (e : Sym2 W) ∧ ∀ v ∈ (e : Sym2 W), v ∈ D.val := by
  have h2 : 2 ≤ D.val.card := h𝒟.two_le_card D.property
  have hne : (D.val.erase w).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hw]
    omega
  obtain ⟨u, hu⟩ := hne
  rw [Finset.mem_erase] at hu
  refine ⟨⟨s(w, u), h𝒟.isClique D.property hw hu.2 hu.1.symm⟩, Sym2.mem_mk_left w u, fun v hv ↦ ?_⟩
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact hw
  · exact hu.2

/-- Under monochromaticity on every clique `D ∈ 𝒟`, separation of intersecting cliques is
equivalent to requiring incident edges from distinct cliques of `𝒟` to receive distinct colors. -/
theorem IsEdgeDisjointCliqueDecomp.isCliqueDecompEdgeColoring_iff_incident [DecidableEq W]
    {H : SimpleGraph W} {𝒟 : Finset (Finset W)} (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟)
    {ψ : H.EdgeLabeling C} :
    H.IsCliqueDecompEdgeColoring 𝒟 ψ ↔
      (∀ D ∈ 𝒟, ∀ e₁ e₂ : H.edgeSet,
        (∀ v ∈ (e₁ : Sym2 W), v ∈ D) → (∀ v ∈ (e₂ : Sym2 W), v ∈ D) → ψ e₁ = ψ e₂) ∧
      ∀ e₁ e₂ : H.edgeSet, ¬ Disjoint (e₁ : Sym2 W).toFinset (e₂ : Sym2 W).toFinset →
        (∀ D ∈ 𝒟, (∀ v ∈ (e₁ : Sym2 W), v ∈ D) → ∃ v ∈ (e₂ : Sym2 W), v ∉ D) → ψ e₁ ≠ ψ e₂ := by
  constructor
  · intro hψ
    refine ⟨hψ.1, fun e₁ e₂ hnd hnot ↦ ?_⟩
    let D₁ := edgeCliqueOf h𝒟 e₁
    let D₂ := edgeCliqueOf h𝒟 e₂
    have hne : D₁.val ≠ D₂.val := by
      intro heq
      obtain ⟨v, hvnot⟩ := hnot D₁.val D₁.property (edgeCliqueOf_mem_forall h𝒟 e₁)
      exact hvnot.2 (heq ▸ edgeCliqueOf_mem_forall h𝒟 e₂ v hvnot.1)
    have hinter : ¬ Disjoint D₁.val D₂.val := by
      rw [Finset.not_disjoint_iff] at hnd ⊢
      obtain ⟨w, hw₁, hw₂⟩ := hnd
      exact ⟨w, edgeCliqueOf_mem_forall h𝒟 e₁ w (Sym2.mem_toFinset.mp hw₁),
        edgeCliqueOf_mem_forall h𝒟 e₂ w (Sym2.mem_toFinset.mp hw₂)⟩
    exact hψ.2 D₁.val D₁.property D₂.val D₂.property hne hinter e₁ e₂
      (edgeCliqueOf_mem_forall h𝒟 e₁) (edgeCliqueOf_mem_forall h𝒟 e₂)
  · rintro ⟨hmono, hsep⟩
    refine ⟨hmono, fun D₁ h₁ D₂ h₂ hne hinter e₁ e₂ he₁ he₂ ↦ ?_⟩
    obtain ⟨w, hw₁, hw₂⟩ := Finset.not_disjoint_iff.mp hinter
    obtain ⟨e₁', hw₁', he₁'⟩ := exists_edge_at_vertex_in_clique h𝒟 ⟨D₁, h₁⟩ hw₁
    obtain ⟨e₂', hw₂', he₂'⟩ := exists_edge_at_vertex_in_clique h𝒟 ⟨D₂, h₂⟩ hw₂
    have hinc : ¬ Disjoint (e₁' : Sym2 W).toFinset (e₂' : Sym2 W).toFinset :=
      Finset.not_disjoint_iff.mpr ⟨w, Sym2.mem_toFinset.mpr hw₁', Sym2.mem_toFinset.mpr hw₂'⟩
    have hnot : ∀ D ∈ 𝒟, (∀ v ∈ (e₁' : Sym2 W), v ∈ D) → ∃ v ∈ (e₂' : Sym2 W), v ∉ D := by
      intro D hD hsub₁
      have hD_eq : D = D₁ :=
        (congrArg Subtype.val (edgeCliqueOf_eq_of_subset h𝒟 (D := ⟨D, hD⟩) hsub₁)).symm.trans
          (congrArg Subtype.val (edgeCliqueOf_eq_of_subset h𝒟 (D := ⟨D₁, h₁⟩) he₁'))
      subst hD_eq
      by_contra hsub₂
      push Not at hsub₂
      have hD₂_eq : D₂ = D :=
        (congrArg Subtype.val (edgeCliqueOf_eq_of_subset h𝒟 (D := ⟨D₂, h₂⟩) he₂')).symm.trans
          (congrArg Subtype.val (edgeCliqueOf_eq_of_subset h𝒟 (D := ⟨D, h₁⟩) hsub₂))
      exact hne hD₂_eq.symm
    rw [hmono D₁ h₁ e₁ e₁' he₁ he₁', hmono D₂ h₂ e₂ e₂' he₂ he₂']
    exact hsep e₁' e₂' hinc hnot

private lemma unique_mem_of_adj_symm [DecidableEq W] {H : SimpleGraph W} {𝒟 : Finset (Finset W)}
    (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟) (u v : W) (h : H.Adj u v) :
    (⟨(h𝒟.unique_mem_of_adj h.symm).exists.choose,
      (h𝒟.unique_mem_of_adj h.symm).exists.choose_spec.1⟩ : ↥𝒟) =
    ⟨(h𝒟.unique_mem_of_adj h).exists.choose,
      (h𝒟.unique_mem_of_adj h).exists.choose_spec.1⟩ :=
  Subtype.ext ((h𝒟.unique_mem_of_adj h.symm).unique
    (h𝒟.unique_mem_of_adj h.symm).exists.choose_spec
    ⟨(h𝒟.unique_mem_of_adj h).exists.choose_spec.1,
      (h𝒟.unique_mem_of_adj h).exists.choose_spec.2.2,
      (h𝒟.unique_mem_of_adj h).exists.choose_spec.2.1⟩)

/-- Canonical equivalence between `𝒟`-compatible edge colorings of `H` with palette `C` and
proper vertex colorings of the intersection graph `cliqueDecompIntersectionGraph 𝒟`. -/
noncomputable def equivCliqueDecompColoring [DecidableEq W] {H : SimpleGraph W}
    {𝒟 : Finset (Finset W)} (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟) (C : Type*) :
    { ψ : H.EdgeLabeling C // H.IsCliqueDecompEdgeColoring 𝒟 ψ } ≃
      (cliqueDecompIntersectionGraph 𝒟).Coloring C where
  toFun ψ := by
    refine Coloring.mk (fun D ↦ ψ.val (h𝒟.exists_edge_in_clique D).choose) ?_
    intro D₁ D₂ hadj
    rw [cliqueDecompIntersectionGraph_adj_iff_not_disjoint] at hadj
    exact ψ.property.2 D₁.val D₁.property D₂.val D₂.property (fun h ↦ hadj.1 (Subtype.ext h)) hadj.2
      (h𝒟.exists_edge_in_clique D₁).choose (h𝒟.exists_edge_in_clique D₂).choose
      (h𝒟.exists_edge_in_clique D₁).choose_spec (h𝒟.exists_edge_in_clique D₂).choose_spec
  invFun γ := by
    refine ⟨EdgeLabeling.mk (fun u v h ↦ γ ⟨(h𝒟.unique_mem_of_adj h).exists.choose,
        (h𝒟.unique_mem_of_adj h).exists.choose_spec.1⟩)
        (fun u v h ↦ congrArg γ (unique_mem_of_adj_symm h𝒟 u v h)), ?_⟩
    refine ⟨fun D hD e₁ e₂ he₁ he₂ ↦ ?_, fun D₁ h₁ D₂ h₂ hne hinter e₁ e₂ he₁ he₂ ↦ ?_⟩
    · rcases e₁ with ⟨e₁, he₁'⟩; rcases e₂ with ⟨e₂, he₂'⟩
      induction e₁ using Sym2.ind with | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      change γ ⟨(h𝒟.unique_mem_of_adj he₁').exists.choose, _⟩ =
        γ ⟨(h𝒟.unique_mem_of_adj he₂').exists.choose, _⟩
      have hd₁ : (h𝒟.unique_mem_of_adj he₁').exists.choose = D :=
        (h𝒟.unique_mem_of_adj he₁').unique
          (h𝒟.unique_mem_of_adj he₁').exists.choose_spec
          ⟨hD, he₁ u₁ (Sym2.mem_mk_left u₁ v₁), he₁ v₁ (Sym2.mem_mk_right u₁ v₁)⟩
      have hd₂ : (h𝒟.unique_mem_of_adj he₂').exists.choose = D :=
        (h𝒟.unique_mem_of_adj he₂').unique
          (h𝒟.unique_mem_of_adj he₂').exists.choose_spec
          ⟨hD, he₂ u₂ (Sym2.mem_mk_left u₂ v₂), he₂ v₂ (Sym2.mem_mk_right u₂ v₂)⟩
      congr 2; exact hd₁.trans hd₂.symm
    · rcases e₁ with ⟨e₁, he₁'⟩; rcases e₂ with ⟨e₂, he₂'⟩
      induction e₁ using Sym2.ind with | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      change γ ⟨(h𝒟.unique_mem_of_adj he₁').exists.choose, _⟩ ≠
        γ ⟨(h𝒟.unique_mem_of_adj he₂').exists.choose, _⟩
      have hd₁ : (h𝒟.unique_mem_of_adj he₁').exists.choose = D₁ :=
        (h𝒟.unique_mem_of_adj he₁').unique
          (h𝒟.unique_mem_of_adj he₁').exists.choose_spec
          ⟨h₁, he₁ u₁ (Sym2.mem_mk_left u₁ v₁), he₁ v₁ (Sym2.mem_mk_right u₁ v₁)⟩
      have hd₂ : (h𝒟.unique_mem_of_adj he₂').exists.choose = D₂ :=
        (h𝒟.unique_mem_of_adj he₂').unique
          (h𝒟.unique_mem_of_adj he₂').exists.choose_spec
          ⟨h₂, he₂ u₂ (Sym2.mem_mk_left u₂ v₂), he₂ v₂ (Sym2.mem_mk_right u₂ v₂)⟩
      have heq₁ : (⟨(h𝒟.unique_mem_of_adj he₁').exists.choose,
          (h𝒟.unique_mem_of_adj he₁').exists.choose_spec.1⟩ : ↥𝒟) = ⟨D₁, h₁⟩ :=
        Subtype.ext hd₁
      have heq₂ : (⟨(h𝒟.unique_mem_of_adj he₂').exists.choose,
          (h𝒟.unique_mem_of_adj he₂').exists.choose_spec.1⟩ : ↥𝒟) = ⟨D₂, h₂⟩ :=
        Subtype.ext hd₂
      rw [heq₁, heq₂]
      exact γ.valid ((cliqueDecompIntersectionGraph_adj_iff_not_disjoint
        ⟨D₁, h₁⟩ ⟨D₂, h₂⟩).mpr ⟨fun h ↦ hne (congrArg Subtype.val h), hinter⟩)
  left_inv ψ := by
    apply Subtype.ext
    ext u v h
    let D₀ : ↥𝒟 := ⟨(h𝒟.unique_mem_of_adj h).exists.choose,
      (h𝒟.unique_mem_of_adj h).exists.choose_spec.1⟩
    have hex := (h𝒟.exists_edge_in_clique D₀).choose_spec
    have huvD : ∀ w ∈ (⟨s(u, v), h⟩ : H.edgeSet).val, w ∈ D₀.val := fun w hw ↦ by
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact (h𝒟.unique_mem_of_adj h).exists.choose_spec.2.1
      · exact (h𝒟.unique_mem_of_adj h).exists.choose_spec.2.2
    exact ψ.property.1 D₀.val D₀.property _ ⟨s(u, v), h⟩ hex huvD
  right_inv γ := by
    ext D
    have he := (h𝒟.exists_edge_in_clique D).choose_spec
    rcases hch : (h𝒟.exists_edge_in_clique D).choose with ⟨e', he'⟩
    induction e' using Sym2.ind with | _ u v =>
    have he'' : ∀ w ∈ (⟨s(u, v), he'⟩ : H.edgeSet).val, w ∈ D.val := fun w hw ↦ he w (hch ▸ hw)
    let lab : H.EdgeLabeling C := EdgeLabeling.mk
      (fun u v h ↦ γ ⟨(h𝒟.unique_mem_of_adj h).exists.choose,
        (h𝒟.unique_mem_of_adj h).exists.choose_spec.1⟩)
      (fun u v h ↦ congrArg γ (unique_mem_of_adj_symm h𝒟 u v h))
    have hlhs : lab (h𝒟.exists_edge_in_clique D).choose =
        γ ⟨(h𝒟.unique_mem_of_adj he').exists.choose,
          (h𝒟.unique_mem_of_adj he').exists.choose_spec.1⟩ := by
      rw [hch]; rfl
    exact hlhs.trans (congrArg γ (Subtype.ext ((h𝒟.unique_mem_of_adj he').unique
      (h𝒟.unique_mem_of_adj he').exists.choose_spec
      ⟨D.property, he'' u (Sym2.mem_mk_left u v), he'' v (Sym2.mem_mk_right u v)⟩)))

/-- Evaluation of `SimpleGraph.equivCliqueDecompColoring` on a clique `D ∈ 𝒟` agrees with `ψ` on
every edge inside `D`. -/
theorem equivCliqueDecompColoring_apply [DecidableEq W] {H : SimpleGraph W}
    {𝒟 : Finset (Finset W)} (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟) (C : Type*)
    (ψ : { ψ : H.EdgeLabeling C // H.IsCliqueDecompEdgeColoring 𝒟 ψ })
    (D : ↥𝒟) {e : H.edgeSet} (he : ∀ v ∈ (e : Sym2 W), v ∈ D.val) :
    equivCliqueDecompColoring h𝒟 C ψ D = ψ.val e := by
  unfold equivCliqueDecompColoring
  exact ψ.property.1 D.val D.property _ e (h𝒟.exists_edge_in_clique D).choose_spec he

/-- Evaluation of `(SimpleGraph.equivCliqueDecompColoring h𝒟 C).symm` on an edge `e` inside `D`
equals `γ D`. -/
theorem equivCliqueDecompColoring_symm_apply [DecidableEq W] {H : SimpleGraph W}
    {𝒟 : Finset (Finset W)} (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟) (C : Type*)
    (γ : (cliqueDecompIntersectionGraph 𝒟).Coloring C)
    {e : H.edgeSet} {D : ↥𝒟} (he : ∀ v ∈ (e : Sym2 W), v ∈ D.val) :
    ((equivCliqueDecompColoring h𝒟 C).symm γ).val e = γ D := by
  unfold equivCliqueDecompColoring
  rcases e with ⟨e', he'⟩
  induction e' using Sym2.ind with | _ u v =>
  dsimp only [Equiv.coe_fn_symm_mk]
  apply congrArg γ
  apply Subtype.ext
  exact (h𝒟.unique_mem_of_adj he').unique
    (h𝒟.unique_mem_of_adj he').exists.choose_spec
    ⟨D.property, he u (Sym2.mem_mk_left u v), he v (Sym2.mem_mk_right u v)⟩

/-- `(H, 𝒟)` is `k`-colorable iff `H` admits a `𝒟`-compatible edge coloring with `Fin k`. -/
theorem IsEdgeDisjointCliqueDecomp.colorable_intersectionGraph_iff_exists_edgeColoring
    [DecidableEq W] {H : SimpleGraph W} {𝒟 : Finset (Finset W)}
    (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟) (k : ℕ) :
    (cliqueDecompIntersectionGraph 𝒟).Colorable k ↔
      ∃ ψ : H.EdgeLabeling (Fin k), H.IsCliqueDecompEdgeColoring 𝒟 ψ :=
  ⟨fun ⟨γ⟩ ↦ ⟨((equivCliqueDecompColoring h𝒟 (Fin k)).symm γ).val,
      ((equivCliqueDecompColoring h𝒟 (Fin k)).symm γ).property⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨equivCliqueDecompColoring h𝒟 (Fin k) ⟨ψ, hψ⟩⟩⟩

/-- In a clique decomposition `(H, 𝒟)` of a finite graph `H`, every clique in `𝒟` has size `2`
iff `𝒟 = H.singleEdgeCliqueDecomp`. -/
theorem IsEdgeDisjointCliqueDecomp.all_card_eq_two_iff_eq_singleEdgeCliqueDecomp [Fintype W]
    [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj] {𝒟 : Finset (Finset W)}
    (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟) :
    (∀ D ∈ 𝒟, D.card = 2) ↔ 𝒟 = H.singleEdgeCliqueDecomp := by
  constructor
  · intro h2
    ext D
    rw [mem_singleEdgeCliqueDecomp_iff]
    constructor
    · intro hD
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (h2 D hD)
      refine ⟨s(u, v), mem_edgeFinset.mpr ?_, by rw [Sym2.toFinset_mk_eq]⟩
      exact h𝒟.isClique hD (Finset.mem_insert_self u {v})
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv
    · rintro ⟨e, he, rfl⟩
      induction e using Sym2.ind with | _ u v =>
      obtain ⟨D₀, hD₀, hu, hv⟩ := h𝒟.2.2 (mem_edgeFinset.mp he)
      have hcard : D₀.card = 2 := h2 D₀ hD₀
      have hsub : s(u, v).toFinset ⊆ D₀ := by
        intro w hw
        rw [Sym2.mem_toFinset, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl <;> assumption
      have hsub_card : s(u, v).toFinset.card = 2 := H.card_toFinset_mem_edgeFinset ⟨s(u, v), he⟩
      have heq : s(u, v).toFinset = D₀ := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact heq ▸ hD₀
  · rintro rfl D hD
    obtain ⟨e, he, rfl⟩ := mem_singleEdgeCliqueDecomp_iff.mp hD
    exact H.card_toFinset_mem_edgeFinset ⟨e, he⟩

/-- When `𝒟 = H.singleEdgeCliqueDecomp`, the intersection graph `cliqueDecompIntersectionGraph 𝒟`
is canonically isomorphic to the line graph `H.lineGraph`. -/
noncomputable def singleEdgeIntersectionGraphIsoLineGraph [Fintype W]
    [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    cliqueDecompIntersectionGraph H.singleEdgeCliqueDecomp ≃g H.lineGraph :=
  let eqv : ↥H.singleEdgeCliqueDecomp ≃ H.edgeSet :=
    { toFun := fun D ↦
        let hex : ∃ e ∈ H.edgeFinset, e.toFinset = D.val :=
            mem_singleEdgeCliqueDecomp_iff.mp D.property
        ⟨hex.choose, mem_edgeFinset.mp hex.choose_spec.1⟩
      invFun := fun e ↦
        ⟨e.val.toFinset, mem_singleEdgeCliqueDecomp_iff.mpr ⟨e.val, mem_edgeFinset.mpr e.property,
            rfl⟩⟩
      left_inv := fun D ↦ by
        have hex : ∃ e ∈ H.edgeFinset, e.toFinset = D.val :=
            mem_singleEdgeCliqueDecomp_iff.mp D.property
        exact Subtype.ext hex.choose_spec.2
      right_inv := fun e ↦ by
        refine Subtype.ext ?_
        let D : ↥H.singleEdgeCliqueDecomp :=
          ⟨e.val.toFinset, mem_singleEdgeCliqueDecomp_iff.mpr ⟨e.val, mem_edgeFinset.mpr
              e.property, rfl⟩⟩
        have hex : ∃ e' ∈ H.edgeFinset, e'.toFinset = D.val :=
            mem_singleEdgeCliqueDecomp_iff.mp D.property
        ext w
        rw [← Sym2.mem_toFinset, hex.choose_spec.2, Sym2.mem_toFinset] }
  { toEquiv := eqv
    map_rel_iff' := by
      intro D₁ D₂
      have hval₁ : (eqv D₁).val.toFinset = D₁.val :=
        (mem_singleEdgeCliqueDecomp_iff.mp D₁.property).choose_spec.2
      have hval₂ : (eqv D₂).val.toFinset = D₂.val :=
        (mem_singleEdgeCliqueDecomp_iff.mp D₂.property).choose_spec.2
      rw [lineGraph_adj_iff_exists, cliqueDecompIntersectionGraph_adj]
      refine and_congr eqv.injective.ne_iff ?_
      simp only [Set.Nonempty, Set.mem_inter_iff, Finset.mem_coe, ← hval₁, ← hval₂,
        Sym2.mem_toFinset] }

/-- For `𝒟 = H.singleEdgeCliqueDecomp`, a `𝒟`-compatible edge coloring of `H` is precisely a
proper edge coloring of `H`. -/
theorem isCliqueDecompEdgeColoring_singleEdgeCliqueDecomp_iff [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {ψ : H.EdgeLabeling C} :
    H.IsCliqueDecompEdgeColoring H.singleEdgeCliqueDecomp ψ ↔ H.IsProperEdgeColoring ψ := by
  rw [isCliqueDecompEdgeColoring_def, isProperEdgeColoring_iff]
  constructor
  · rintro ⟨_, hsep⟩ e₁ e₂ hadj
    obtain ⟨hne, w, hw₁, hw₂⟩ := lineGraph_adj_iff_exists.mp hadj
    have hD₁ : e₁.val.toFinset ∈ H.singleEdgeCliqueDecomp :=
      mem_singleEdgeCliqueDecomp_iff.mpr ⟨e₁.val, mem_edgeFinset.mpr e₁.property, rfl⟩
    have hD₂ : e₂.val.toFinset ∈ H.singleEdgeCliqueDecomp :=
      mem_singleEdgeCliqueDecomp_iff.mpr ⟨e₂.val, mem_edgeFinset.mpr e₂.property, rfl⟩
    have hneD : e₁.val.toFinset ≠ e₂.val.toFinset := fun heq ↦ by
      apply hne
      ext x
      rw [← Sym2.mem_toFinset, heq, Sym2.mem_toFinset]
    have hnd : ¬ Disjoint e₁.val.toFinset e₂.val.toFinset :=
      Finset.not_disjoint_iff.mpr ⟨w, Sym2.mem_toFinset.mpr hw₁, Sym2.mem_toFinset.mpr hw₂⟩
    exact hsep _ hD₁ _ hD₂ hneD hnd e₁ e₂ (fun v hv ↦ Sym2.mem_toFinset.mpr hv)
      (fun v hv ↦ Sym2.mem_toFinset.mpr hv)
  · intro hprop
    refine ⟨fun D hD e₁ e₂ he₁ he₂ ↦ ?_, fun D₁ h₁ D₂ h₂ hne hinter e₁ e₂ he₁ he₂ ↦ ?_⟩
    · obtain ⟨e, he, rfl⟩ := mem_singleEdgeCliqueDecomp_iff.mp hD
      have hcard : #e.toFinset = 2 := H.card_toFinset_mem_edgeFinset ⟨e, he⟩
      have heq₁ : e₁ = ⟨e, mem_edgeFinset.mp he⟩ := by
        apply Subtype.ext
        have hsub₁ : e₁.val.toFinset ⊆ e.toFinset := fun v hv ↦ he₁ v (Sym2.mem_toFinset.mp hv)
        have hc₁ : #e₁.val.toFinset = 2 :=
          H.card_toFinset_mem_edgeFinset ⟨e₁.val, mem_edgeFinset.mpr e₁.property⟩
        have hfin : e₁.val.toFinset = e.toFinset := Finset.eq_of_subset_of_card_le hsub₁ (by omega)
        ext v; rw [← Sym2.mem_toFinset, hfin, Sym2.mem_toFinset]
      have heq₂ : e₂ = ⟨e, mem_edgeFinset.mp he⟩ := by
        apply Subtype.ext
        have hsub₂ : e₂.val.toFinset ⊆ e.toFinset := fun v hv ↦ he₂ v (Sym2.mem_toFinset.mp hv)
        have hc₂ : #e₂.val.toFinset = 2 :=
          H.card_toFinset_mem_edgeFinset ⟨e₂.val, mem_edgeFinset.mpr e₂.property⟩
        have hfin : e₂.val.toFinset = e.toFinset := Finset.eq_of_subset_of_card_le hsub₂ (by omega)
        ext v; rw [← Sym2.mem_toFinset, hfin, Sym2.mem_toFinset]
      rw [heq₁, heq₂]
    · obtain ⟨w, hw₁, hw₂⟩ := Finset.not_disjoint_iff.mp hinter
      obtain ⟨a₁, ha₁, rfl⟩ := mem_singleEdgeCliqueDecomp_iff.mp h₁
      obtain ⟨a₂, ha₂, rfl⟩ := mem_singleEdgeCliqueDecomp_iff.mp h₂
      have heq₁ : e₁.val = a₁ := by
        have hc1 : #e₁.val.toFinset = 2 :=
          H.card_toFinset_mem_edgeFinset ⟨e₁.val, mem_edgeFinset.mpr e₁.property⟩
        have hc2 : #a₁.toFinset = 2 := H.card_toFinset_mem_edgeFinset ⟨a₁, ha₁⟩
        have hfin : e₁.val.toFinset = a₁.toFinset :=
          Finset.eq_of_subset_of_card_le (fun v hv ↦ he₁ v (Sym2.mem_toFinset.mp hv)) (by omega)
        ext v; rw [← Sym2.mem_toFinset, hfin, Sym2.mem_toFinset]
      have heq₂ : e₂.val = a₂ := by
        have hc1 : #e₂.val.toFinset = 2 :=
          H.card_toFinset_mem_edgeFinset ⟨e₂.val, mem_edgeFinset.mpr e₂.property⟩
        have hc2 : #a₂.toFinset = 2 := H.card_toFinset_mem_edgeFinset ⟨a₂, ha₂⟩
        have hfin : e₂.val.toFinset = a₂.toFinset :=
          Finset.eq_of_subset_of_card_le (fun v hv ↦ he₂ v (Sym2.mem_toFinset.mp hv)) (by omega)
        ext v; rw [← Sym2.mem_toFinset, hfin, Sym2.mem_toFinset]
      have hne_e : e₁ ≠ e₂ := fun h ↦ hne (by rw [← heq₁, ← heq₂, h])
      refine hprop (lineGraph_adj_iff_exists.mpr ⟨hne_e, w, ?_, ?_⟩)
      · rw [heq₁]; exact Sym2.mem_toFinset.mp hw₁
      · rw [heq₂]; exact Sym2.mem_toFinset.mp hw₂

end EdgeColoring

/-! ### 4. Completion of a Clique-Decomposition to the Complete Graph -/

section Completion

section CompletionDecomp

variable {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  {𝒟 : Finset (Finset W)}

/-- A clique decomposition `𝒟` of `H` is disjoint from the single-edge decomposition of `Hᶜ`. -/
theorem IsEdgeDisjointCliqueDecomp.disjoint_compl_singleEdgeCliqueDecomp
    (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟) :
    Disjoint 𝒟 Hᶜ.singleEdgeCliqueDecomp := by
  rw [Finset.disjoint_left]
  intro D hD hDc
  obtain ⟨e, he, rfl⟩ := mem_singleEdgeCliqueDecomp_iff.mp hDc
  induction e using Sym2.ind with | _ u v =>
  have huv_compl : Hᶜ.Adj u v := mem_edgeFinset.mp he
  have hadj : H.Adj u v := h𝒟.isClique hD (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
    (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v)) huv_compl.ne
  exact huv_compl.2 hadj

/-- Completing a clique decomposition `(H, 𝒟)` by adding all non-edges of `H` as `2`-cliques
yields a clique decomposition of the complete graph `⊤ : SimpleGraph W`. -/
theorem IsEdgeDisjointCliqueDecomp.union_compl_singleEdgeCliqueDecomp
    (h𝒟 : H.IsEdgeDisjointCliqueDecomp 𝒟) :
    (⊤ : SimpleGraph W).IsEdgeDisjointCliqueDecomp (𝒟 ∪ Hᶜ.singleEdgeCliqueDecomp) := by
  have hcompl := isEdgeDisjointCliqueDecomp_singleEdgeCliqueDecomp Hᶜ
  rw [isEdgeDisjointCliqueDecomp_def]
  refine ⟨fun D hD ↦ ?_, fun D₁ h₁ D₂ h₂ hne ↦ ?_, fun {u v} huv ↦ ?_⟩
  · rcases Finset.mem_union.mp hD with hD𝒟 | hDc
    · exact ⟨IsClique.top _, h𝒟.two_le_card hD𝒟⟩
    · exact ⟨IsClique.top _, hcompl.two_le_card hDc⟩
  · rcases Finset.mem_union.mp h₁ with h₁𝒟 | h₁c <;>
        rcases Finset.mem_union.mp h₂ with h₂𝒟 | h₂c
    · exact h𝒟.card_inter_le_one h₁𝒟 h₂𝒟 hne
    · obtain ⟨e, he, rfl⟩ := mem_singleEdgeCliqueDecomp_iff.mp h₂c
      induction e using Sym2.ind with | _ u v =>
      have huv : Hᶜ.Adj u v := mem_edgeFinset.mp he
      have hcard : #s(u, v).toFinset = 2 := Hᶜ.card_toFinset_mem_edgeFinset ⟨s(u, v), he⟩
      by_contra! hgt
      have hsub : s(u, v).toFinset ⊆ D₁ := by
        have heq : D₁ ∩ s(u, v).toFinset = s(u, v).toFinset :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact heq ▸ Finset.inter_subset_left
      exact huv.2 (h𝒟.isClique h₁𝒟 (hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v)))
        (hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v))) huv.ne)
    · obtain ⟨e, he, rfl⟩ := mem_singleEdgeCliqueDecomp_iff.mp h₁c
      induction e using Sym2.ind with | _ u v =>
      have huv : Hᶜ.Adj u v := mem_edgeFinset.mp he
      have hcard : #s(u, v).toFinset = 2 := Hᶜ.card_toFinset_mem_edgeFinset ⟨s(u, v), he⟩
      by_contra! hgt
      have hsub : s(u, v).toFinset ⊆ D₂ := by
        have heq : s(u, v).toFinset ∩ D₂ = s(u, v).toFinset :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        exact heq ▸ Finset.inter_subset_right
      exact huv.2 (h𝒟.isClique h₂𝒟 (hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v)))
        (hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v))) huv.ne)
    · exact hcompl.card_inter_le_one h₁c h₂c hne
  · by_cases hadj : H.Adj u v
    · obtain ⟨D, hD, hu, hv⟩ := h𝒟.2.2 hadj
      exact ⟨D, Finset.mem_union_left _ hD, hu, hv⟩
    · have hadjc : Hᶜ.Adj u v := ⟨huv, hadj⟩
      obtain ⟨D, hD, hu, hv⟩ := hcompl.2.2 hadjc
      exact ⟨D, Finset.mem_union_right _ hD, hu, hv⟩

end CompletionDecomp

section CompletionEmbedding

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Canonical graph embedding of `cliqueDecompIntersectionGraph 𝒟` into
`cliqueDecompIntersectionGraph (𝒟 ∪ Hᶜ.singleEdgeCliqueDecomp)`. -/
@[expose] def intersectionGraphUnionComplEmb
    (𝒟 : Finset (Finset W)) (H : SimpleGraph W) [DecidableRel H.Adj] :
    cliqueDecompIntersectionGraph 𝒟 ↪g
      cliqueDecompIntersectionGraph (𝒟 ∪ Hᶜ.singleEdgeCliqueDecomp) :=
  let f : ↥𝒟 → ↥(𝒟 ∪ Hᶜ.singleEdgeCliqueDecomp) :=
      fun D ↦ ⟨D.val, Finset.mem_union_left _ D.property⟩
  have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  { toFun := f
    inj' := hf
    map_rel_iff' := by
      intro D₁ D₂
      simp only [cliqueDecompIntersectionGraph_adj]
      exact and_congr hf.ne_iff Iff.rfl }

/-- Any `k`-coloring of the completion `(K_W, 𝒟 ∪ Hᶜ.singleEdgeCliqueDecomp)` restricts to a
`k`-coloring of `(H, 𝒟)`. -/
theorem IsEdgeDisjointCliqueDecomp.colorable_of_colorable_union_compl
    (𝒟 : Finset (Finset W)) (H : SimpleGraph W) [DecidableRel H.Adj] {k : ℕ}
    (hcol : (cliqueDecompIntersectionGraph (𝒟 ∪ Hᶜ.singleEdgeCliqueDecomp)).Colorable k) :
    (cliqueDecompIntersectionGraph 𝒟).Colorable k :=
  hcol.of_hom (intersectionGraphUnionComplEmb 𝒟 H).toHom

end CompletionEmbedding

end Completion

/-! ### 5. Sunflower and Near-Pencil Sharpness Witnesses on `K_n` -/

section SharpnessWitnesses

/-- The sunflower clique-decomposition `{Finset.univ}` of `K_n` (for `n ≥ 2`). -/
@[expose] def sunflowerCliqueDecomp (n : ℕ) : Finset (Finset (Fin n)) :=
  {Finset.univ}

/-- For `n ≥ 2`, `sunflowerCliqueDecomp n` is an edge-disjoint clique decomposition of `K_n`. -/
theorem isEdgeDisjointCliqueDecomp_top_sunflowerCliqueDecomp {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).IsEdgeDisjointCliqueDecomp (sunflowerCliqueDecomp n) := by
  rw [isEdgeDisjointCliqueDecomp_def, sunflowerCliqueDecomp]
  refine ⟨fun D hD ↦ ?_, by simp, fun {u v} _ ↦
    ⟨Finset.univ, Finset.mem_singleton_self _, Finset.mem_univ u, Finset.mem_univ v⟩⟩
  rw [Finset.mem_singleton.mp hD]
  exact ⟨IsClique.top _, by simpa using hn⟩

/-- For any `n`, the intersection graph of `sunflowerCliqueDecomp n` has chromatic number `1`. -/
theorem chromaticNumber_cliqueDecompIntersectionGraph_sunflowerCliqueDecomp {n : ℕ} :
    (cliqueDecompIntersectionGraph (sunflowerCliqueDecomp n)).chromaticNumber = 1 := by
  have : Subsingleton ↥(sunflowerCliqueDecomp n) :=
    ⟨fun ⟨_, h₁⟩ ⟨_, h₂⟩ ↦
      Subtype.ext ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)⟩
  have hle : (cliqueDecompIntersectionGraph (sunflowerCliqueDecomp n)).chromaticNumber ≤ 1 :=
    chromaticNumber_le_one_of_subsingleton _
  refine le_antisymm hle ?_
  by_contra hlt
  have h0 : (cliqueDecompIntersectionGraph (sunflowerCliqueDecomp n)).chromaticNumber ≤ 0 :=
    Order.le_of_lt_add_one (by simpa using hlt)
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp h0
  exact (c ⟨Finset.univ, Finset.mem_singleton_self _⟩).elim0

/-- The distinguished vertex `n - 1 : Fin n` used as the apex of the near-pencil decomposition. -/
@[expose] def nearPencilLast {n : ℕ} (hn : 3 ≤ n) : Fin n :=
  ⟨n - 1, by omega⟩

/-- The near-pencil clique-decomposition of `K_n` (for `n ≥ 3`): one `(n - 1)`-clique
`D₀ = {0, ..., n - 2}` together with the `n - 1` edges `{i, n - 1}` (`0 ≤ i < n - 1`). -/
@[expose] def nearPencilCliqueDecomp {n : ℕ} (hn : 3 ≤ n) : Finset (Finset (Fin n)) :=
  insert (Finset.univ.erase (nearPencilLast hn))
    ((Finset.univ.erase (nearPencilLast hn)).image (fun i ↦ {i, nearPencilLast hn}))

/-- For `n ≥ 3`, `nearPencilCliqueDecomp hn` is an edge-disjoint clique decomposition of `K_n`. -/
theorem isEdgeDisjointCliqueDecomp_top_nearPencilCliqueDecomp {n : ℕ} (hn : 3 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).IsEdgeDisjointCliqueDecomp (nearPencilCliqueDecomp hn) := by
  have hcard_base : #(Finset.univ.erase (nearPencilLast hn)) = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  rw [isEdgeDisjointCliqueDecomp_def, nearPencilCliqueDecomp]
  refine ⟨fun D hD ↦ ?_, fun D₁ h₁ D₂ h₂ hne ↦ ?_, fun {u v} huv ↦ ?_⟩
  · rcases Finset.mem_insert.mp hD with rfl | hmem
    · rw [hcard_base]; exact ⟨IsClique.top _, by omega⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hmem
      have hil : i ≠ nearPencilLast hn := (Finset.mem_erase.mp hi).1
      exact ⟨IsClique.top _, by rw [Finset.card_pair hil]⟩
  · have hsub_erase : ∀ {i : Fin n}, i ≠ nearPencilLast hn →
        #((Finset.univ.erase (nearPencilLast hn)) ∩
          ({i, nearPencilLast hn} : Finset (Fin n))) ≤ 1 := by
      intro i hil
      have heq : (Finset.univ.erase (nearPencilLast hn)) ∩
          ({i, nearPencilLast hn} : Finset (Fin n)) = {i} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxl, rfl | rfl⟩
          · rfl
          · exact False.elim (hxl rfl)
        · rintro rfl
          exact ⟨hil, Or.inl rfl⟩
      rw [heq, Finset.card_singleton]
    dsimp only
    rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
        rcases Finset.mem_insert.mp h₂ with rfl | h₂'
    · exact False.elim (hne rfl)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h₂'
      exact hsub_erase (Finset.mem_erase.mp hi).1
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h₁'
      rw [Finset.inter_comm]
      exact hsub_erase (Finset.mem_erase.mp hi).1
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h₁'
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h₂'
      have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
      have heq : ({i, nearPencilLast hn} : Finset (Fin n)) ∩ {j, nearPencilLast hn} =
          {nearPencilLast hn} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          rcases hx.1 with rfl | rfl <;> rcases hx.2 with h2 | h2
          · exact False.elim (hij h2)
          · exact False.elim ((Finset.mem_erase.mp hi).1 h2)
          · exact False.elim ((Finset.mem_erase.mp hj).1 h2.symm)
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, Or.inr rfl⟩
      rw [heq, Finset.card_singleton]
  · by_cases hu : u = nearPencilLast hn
    · refine ⟨{v, nearPencilLast hn}, Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨v, Finset.mem_erase.mpr ⟨fun h ↦ huv (hu.trans h.symm), Finset.mem_univ _⟩, rfl⟩), ?_, ?_⟩
      · rw [hu]; simp
      · simp
    · by_cases hv : v = nearPencilLast hn
      · refine ⟨{u, nearPencilLast hn}, Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩, rfl⟩), ?_, ?_⟩
        · simp
        · rw [hv]; simp
      · exact ⟨Finset.univ.erase (nearPencilLast hn), Finset.mem_insert_self _ _,
          Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩,
          Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩⟩

private def nearPencilMap {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : ↥(nearPencilCliqueDecomp hn) :=
  if h : i = nearPencilLast hn then
    ⟨Finset.univ.erase (nearPencilLast hn), Finset.mem_insert_self _ _⟩
  else
    ⟨{i, nearPencilLast hn}, Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩, rfl⟩)⟩

private lemma nearPencilMap_bijective {n : ℕ} (hn : 3 ≤ n) :
    Function.Bijective (nearPencilMap hn) := by
  have hne_base : ∀ {i : Fin n}, i ≠ nearPencilLast hn →
      ({i, nearPencilLast hn} : Finset (Fin n)) ≠ Finset.univ.erase (nearPencilLast hn) := by
    intro i _ heq
    have hmem : nearPencilLast hn ∈ ({i, nearPencilLast hn} : Finset (Fin n)) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [heq] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  have hinj : Function.Injective (nearPencilMap hn) := by
    intro i j hij
    have hval := congrArg Subtype.val hij
    by_cases hi : i = nearPencilLast hn <;> by_cases hj : j = nearPencilLast hn
    · exact hi.trans hj.symm
    · simp only [nearPencilMap, hi, hj, ↓reduceDIte] at hval
      exact False.elim (hne_base hj hval.symm)
    · simp only [nearPencilMap, hi, hj, ↓reduceDIte] at hval
      exact False.elim (hne_base hi hval)
    · simp only [nearPencilMap, hi, hj, ↓reduceDIte] at hval
      have hmem : i ∈ ({j, nearPencilLast hn} : Finset (Fin n)) :=
        hval ▸ Finset.mem_insert_self i {nearPencilLast hn}
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · rfl
      · exact False.elim (hi (Finset.mem_singleton.mp hmem'))
  have hsurj : Function.Surjective (nearPencilMap hn) := by
    rintro ⟨D, hD⟩
    rcases Finset.mem_insert.mp hD with rfl | hmem
    · refine ⟨nearPencilLast hn, Subtype.ext ?_⟩
      simp [nearPencilMap]
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hmem
      have hil : i ≠ nearPencilLast hn := (Finset.mem_erase.mp hi).1
      refine ⟨i, Subtype.ext ?_⟩
      simp [nearPencilMap, hil]
  exact ⟨hinj, hsurj⟩

/-- For `n ≥ 3`, the intersection graph of the near-pencil decomposition `nearPencilCliqueDecomp hn`
is isomorphic to the complete graph `K_n`. -/
noncomputable def nearPencilIntersectionGraphIsoTop {n : ℕ}
    (hn : 3 ≤ n) :
    cliqueDecompIntersectionGraph (nearPencilCliqueDecomp hn) ≃g (⊤ : SimpleGraph (Fin n)) :=
  let eqv : Fin n ≃ ↥(nearPencilCliqueDecomp hn) :=
    Equiv.ofBijective (nearPencilMap hn) (nearPencilMap_bijective hn)
  Iso.symm
    { toEquiv := eqv
      map_rel_iff' := by
        intro i j
        rw [top_adj, cliqueDecompIntersectionGraph_adj]
        refine ⟨fun ⟨hne, _⟩ ↦ eqv.injective.ne_iff.mp hne,
          fun hij ↦ ⟨eqv.injective.ne hij, ?_⟩⟩
        by_cases hi : i = nearPencilLast hn <;> by_cases hj : j = nearPencilLast hn
        · exact False.elim (hij (hi.trans hj.symm))
        · refine ⟨j, ?_, ?_⟩
          · simp only [eqv, Equiv.ofBijective_apply, nearPencilMap, hi, ↓reduceDIte,
              Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
            exact hj
          · simp [eqv, nearPencilMap, hj]
        · refine ⟨i, ?_, ?_⟩
          · simp [eqv, nearPencilMap, hi]
          · simp only [eqv, Equiv.ofBijective_apply, nearPencilMap, hj, ↓reduceDIte,
              Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
            exact hi
        · refine ⟨nearPencilLast hn, ?_, ?_⟩
          · simp [eqv, nearPencilMap, hi]
          · simp [eqv, nearPencilMap, hj] }

/-- For `n ≥ 3`, `nearPencilCliqueDecomp hn` is `n`-colorable. -/
theorem colorable_cliqueDecompIntersectionGraph_nearPencilCliqueDecomp {n : ℕ} (hn : 3 ≤ n) :
    (cliqueDecompIntersectionGraph (nearPencilCliqueDecomp hn)).Colorable n := by
  have htop : (⊤ : SimpleGraph (Fin n)).Colorable n := by
    simpa using (⊤ : SimpleGraph (Fin n)).colorable_of_fintype
  exact htop.of_hom (nearPencilIntersectionGraphIsoTop hn).toHom

/-- For `n ≥ 3`, `nearPencilCliqueDecomp hn` is not `(n - 1)`-colorable. -/
theorem not_colorable_cliqueDecompIntersectionGraph_nearPencilCliqueDecomp_sub_one {n : ℕ}
    (hn : 3 ≤ n) :
    ¬ (cliqueDecompIntersectionGraph (nearPencilCliqueDecomp hn)).Colorable (n - 1) := by
  intro hcol
  have htop : (⊤ : SimpleGraph (Fin n)).Colorable (n - 1) :=
    hcol.of_hom (nearPencilIntersectionGraphIsoTop hn).symm.toHom
  have hle := htop.card_le_of_pairwise_adj id (fun _ _ h ↦ h)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  omega

/-- For `n ≥ 3`, the chromatic number of `cliqueDecompIntersectionGraph (nearPencilCliqueDecomp hn)`
equals `n`. -/
theorem chromaticNumber_cliqueDecompIntersectionGraph_nearPencilCliqueDecomp {n : ℕ}
    (hn : 3 ≤ n) :
    (cliqueDecompIntersectionGraph (nearPencilCliqueDecomp hn)).chromaticNumber = n := by
  rw [chromaticNumber_congr (nearPencilIntersectionGraphIsoTop hn)]
  simp

end SharpnessWitnesses

end SimpleGraph
