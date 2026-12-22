module

public import PaperLib.Combinatorics.Hypergraph.LinearBerge

import Mathlib.Tactic.FinCases

/-!
# Grid and Triangular-Prism Linear `3`-Uniform Hypergraphs

This module develops embedding transport helpers for `TauCeti.UniformHypergraph`, the general
`r × r` grid hypergraph `gridHypergraph r`, the `3`-uniform triangular-prism hypergraph
`prismHypergraph`, the `2`-core edge-count lower bound and `6`-edge classification on `9` vertices,
and a `7`-edge linear `3`-uniform `2`-core witness embedding neither `gridHypergraph 3` nor
`prismHypergraph`:

1. **Isomorphism transport and embedding cardinality bounds**: `Iso.embeds_iff`, `IsIso.embeds_iff`,
   `Embeds.card_edges_le`, and `Embeds.card_le`.
2. **General `r × r` grid hypergraphs (`gridHypergraph r`)**: `rowEdge r i` and `colEdge r j` on
   `Fin r × Fin r`, intersection and disjointness (`rowEdge_inter_colEdge_eq_singleton`,
   `rowEdge_ne_colEdge_of_two_le`), edge count `2 * r` (`card_edges_gridHypergraph`), linearity
   (`isLinear_gridHypergraph`), `2`-regularity (`degree_gridHypergraph`,
   `minDegree_gridHypergraph`), and the absence of three pairwise-intersecting distinct hyperedges.
3. **Triangular-prism hypergraph (`prismHypergraph`)**: explicit `6`-edge linear `2`-regular
   `3`-uniform hypergraph on `Fin 9`, together with `not_isIso_gridHypergraph_three_prismHypergraph`
   witnessed by a triangle of pairwise-intersecting hyperedges.
4. **Linear `3`-uniform `2`-core lower bound and `6`-edge classification**: any `3`-uniform
   hypergraph on `≥ 9` vertices with all degrees `≥ 2` has at least `6` hyperedges
   (`six_le_card_edges_of_forall_two_le_degree`, `six_le_card_edges_of_two_le_minDegree`), and any
   linear `3`-uniform `2`-core on `9` vertices with `6` hyperedges is isomorphic to either
   `gridHypergraph 3` or `prismHypergraph`
   (`exists_iso_gridHypergraph_three_or_prismHypergraph`,
   `exists_iso_gridHypergraph_three_or_prismHypergraph_of_minDegree`), proved via the `3`-regular
   edge-intersection simple graph on its `6` hyperedges.
5. **Non-embedding `7`-edge `2`-core witness**: `sevenEdgeLinearTwoCore` on `Fin 9` is linear with
   `7` edges and minimum degree `2`, yet no `6`-edge `3`-uniform `2`-core on `≥ 9` vertices embeds
   into it (`not_embeds_of_card_edges_eq_six_of_forall_two_le_degree`,
   `not_embeds_gridHypergraph_three_sevenEdgeLinearTwoCore`,
   `not_embeds_prismHypergraph_sevenEdgeLinearTwoCore`).

## Main declarations

- `TauCeti.UniformHypergraph.Iso.embeds_iff`, `IsIso.embeds_iff`, `Embeds.card_edges_le`,
  `Embeds.card_le`
- `TauCeti.UniformHypergraph.rowEdge`, `colEdge`, `mem_rowEdge_iff`, `mem_colEdge_iff`,
  `card_rowEdge`, `card_colEdge`, `rowEdge_inter_colEdge_eq_singleton`,
  `rowEdge_ne_colEdge_of_two_le`, `gridHypergraph`, `mem_edges_gridHypergraph_iff`,
  `card_edges_gridHypergraph`, `isLinear_gridHypergraph`, `degree_gridHypergraph`,
  `minDegree_gridHypergraph`, `not_exists_three_pairwise_inter_gridHypergraph`
- `TauCeti.UniformHypergraph.prismHypergraph`, `edges_prismHypergraph`,
  `card_edges_prismHypergraph`, `isLinear_prismHypergraph`, `degree_prismHypergraph`,
  `minDegree_prismHypergraph`, `not_isIso_gridHypergraph_three_prismHypergraph`
- `TauCeti.UniformHypergraph.six_le_card_edges_of_forall_two_le_degree`,
  `six_le_card_edges_of_two_le_minDegree`,
  `exists_iso_gridHypergraph_three_or_prismHypergraph`,
  `exists_iso_gridHypergraph_three_or_prismHypergraph_of_minDegree`
- `TauCeti.UniformHypergraph.sevenEdgeLinearTwoCore`, `edges_sevenEdgeLinearTwoCore`,
  `card_edges_sevenEdgeLinearTwoCore`, `isLinear_sevenEdgeLinearTwoCore`,
  `two_le_minDegree_sevenEdgeLinearTwoCore`,
  `not_embeds_of_card_edges_eq_six_of_forall_two_le_degree`,
  `not_embeds_gridHypergraph_three_sevenEdgeLinearTwoCore`,
  `not_embeds_prismHypergraph_sevenEdgeLinearTwoCore`

## References

* Jozsef Solymosi, *On the Turán number of the $G_{3\times 3}$ in linear hypergraphs*,
  arXiv:2504.16973 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Isomorphism invariance and cardinality bounds for embeddings -/

section EmbeddingHelpers

variable {r : ℕ} {U U₁ U₂ V : Type*}

private lemma embeds_of_iso {F₁ : UniformHypergraph r U₁} {F₂ : UniformHypergraph r U₂}
    {H : UniformHypergraph r V} [DecidableEq V] (φ : F₁.Iso F₂) (hemb : F₂.Embeds H) :
    F₁.Embeds H := by
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  refine embeds_iff.mpr ⟨f ∘ φ, isEmbed_iff.mpr ⟨hfinj.comp (EquivLike.injective φ),
    isHom_iff.mpr fun e he ↦ ?_⟩⟩
  have himg : e.image (f ∘ φ) = (e.map φ.toEquiv.toEmbedding).image f := by
    ext w
    simp only [mem_image, Function.comp_apply, mem_map, Equiv.coe_toEmbedding, Iso.coe_toEquiv]
    exact ⟨fun ⟨u, hu, hw⟩ ↦ ⟨φ u, ⟨u, hu, rfl⟩, hw⟩,
      fun ⟨_, ⟨u, hu, rfl⟩, hw⟩ ↦ ⟨u, hu, hw⟩⟩
  rw [himg]
  exact (isHom_iff.mp hfhom) _ (φ.map_mem_edges_iff.mpr he)

/-- An isomorphism `φ : F₁.Iso F₂` induces an equivalence between embeddings of `F₁` and `F₂`
into `H`. -/
theorem Iso.embeds_iff [DecidableEq V] {F₁ : UniformHypergraph r U₁}
    {F₂ : UniformHypergraph r U₂} {H : UniformHypergraph r V} (φ : F₁.Iso F₂) :
    F₁.Embeds H ↔ F₂.Embeds H :=
  ⟨fun h ↦ embeds_of_iso φ.symm h, fun h ↦ embeds_of_iso φ h⟩

/-- Isomorphic `r`-uniform hypergraphs embed into the same target hypergraphs. -/
theorem IsIso.embeds_iff [DecidableEq V] {F₁ : UniformHypergraph r U₁}
    {F₂ : UniformHypergraph r U₂} {H : UniformHypergraph r V} (hiso : F₁.IsIso F₂) :
    F₁.Embeds H ↔ F₂.Embeds H :=
  let ⟨φ⟩ := isIso_iff.mp hiso
  φ.embeds_iff

/-- An embedding `F.Embeds H` implies `#F.edges ≤ #H.edges`. -/
theorem Embeds.card_edges_le [DecidableEq V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (h : F.Embeds H) : #F.edges ≤ #H.edges := by
  rcases embeds_iff.mp h with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  exact card_le_card_of_injOn (fun e ↦ e.image f) (fun e he ↦ (isHom_iff.mp hhom) e he)
    (fun _ _ _ _ hEq ↦ image_injective hinj hEq)

/-- On finite vertex types, `F.Embeds H` implies `Fintype.card U ≤ Fintype.card V`. -/
theorem Embeds.card_le [Fintype U] [Fintype V] [DecidableEq V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (h : F.Embeds H) : Fintype.card U ≤ Fintype.card V := by
  rcases embeds_iff.mp h with ⟨f, hf⟩
  exact Fintype.card_le_of_injective f (isEmbed_iff.mp hf).1

end EmbeddingHelpers

/-! ### General `r × r` grid hypergraphs -/

section GridHypergraph

/-- The `i`-th row hyperedge `{(i, j) | j : Fin r}` of the `r × r` grid on `Fin r × Fin r`. -/
def rowEdge (r : ℕ) (i : Fin r) : Finset (Fin r × Fin r) := univ.image (fun j ↦ (i, j))

/-- Definitional unfolding of `rowEdge r i`. -/
lemma rowEdge_def (r : ℕ) (i : Fin r) : rowEdge r i = univ.image (fun j ↦ (i, j)) := by rfl

/-- The `j`-th column hyperedge `{(i, j) | i : Fin r}` of the `r × r` grid on `Fin r × Fin r`. -/
def colEdge (r : ℕ) (j : Fin r) : Finset (Fin r × Fin r) := univ.image (fun i ↦ (i, j))

/-- Definitional unfolding of `colEdge r j`. -/
lemma colEdge_def (r : ℕ) (j : Fin r) : colEdge r j = univ.image (fun i ↦ (i, j)) := by rfl

/-- A grid vertex `v : Fin r × Fin r` lies in `rowEdge r i` iff `v.1 = i`. -/
@[simp, grind =]
theorem mem_rowEdge_iff {r : ℕ} {i : Fin r} {v : Fin r × Fin r} :
    v ∈ rowEdge r i ↔ v.1 = i := by
  rcases v with ⟨a, b⟩; rw [rowEdge_def]
  simp only [mem_image, mem_univ, true_and, Prod.mk.injEq]
  exact ⟨fun ⟨_, hi, _⟩ ↦ hi.symm, fun h ↦ ⟨b, h.symm, rfl⟩⟩

/-- A grid vertex `v : Fin r × Fin r` lies in `colEdge r j` iff `v.2 = j`. -/
@[simp, grind =]
theorem mem_colEdge_iff {r : ℕ} {j : Fin r} {v : Fin r × Fin r} :
    v ∈ colEdge r j ↔ v.2 = j := by
  rcases v with ⟨a, b⟩; rw [colEdge_def]
  simp only [mem_image, mem_univ, true_and, Prod.mk.injEq]
  exact ⟨fun ⟨_, _, hj⟩ ↦ hj.symm, fun h ↦ ⟨a, rfl, h.symm⟩⟩

/-- Every row hyperedge `rowEdge r i` has cardinality `r`. -/
@[simp, grind =]
theorem card_rowEdge {r : ℕ} (i : Fin r) : #(rowEdge r i) = r := by
  rw [rowEdge_def, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.injEq .. |>.mp h).2),
    card_univ, Fintype.card_fin]

/-- Every column hyperedge `colEdge r j` has cardinality `r`. -/
@[simp, grind =]
theorem card_colEdge {r : ℕ} (j : Fin r) : #(colEdge r j) = r := by
  rw [colEdge_def, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.injEq .. |>.mp h).1),
    card_univ, Fintype.card_fin]

/-- Each row hyperedge and each column hyperedge intersect in a unique grid vertex `(i, j)`. -/
theorem rowEdge_inter_colEdge_eq_singleton {r : ℕ} (i j : Fin r) :
    rowEdge r i ∩ colEdge r j = {(i, j)} := by ext v; simp [Prod.ext_iff]

/-- Distinct row indices produce disjoint row hyperedges. -/
theorem disjoint_rowEdge {r : ℕ} {i₁ i₂ : Fin r} (h : i₁ ≠ i₂) :
    Disjoint (rowEdge r i₁) (rowEdge r i₂) :=
  disjoint_left.mpr fun _ hv₁ hv₂ ↦
    h ((mem_rowEdge_iff.mp hv₁).symm.trans (mem_rowEdge_iff.mp hv₂))

/-- Distinct column indices produce disjoint column hyperedges. -/
theorem disjoint_colEdge {r : ℕ} {j₁ j₂ : Fin r} (h : j₁ ≠ j₂) :
    Disjoint (colEdge r j₁) (colEdge r j₂) :=
  disjoint_left.mpr fun _ hv₁ hv₂ ↦
    h ((mem_colEdge_iff.mp hv₁).symm.trans (mem_colEdge_iff.mp hv₂))

/-- The row-edge map `rowEdge r` is injective. -/
theorem rowEdge_injective (r : ℕ) : Function.Injective (rowEdge r) := fun i₁ _ hEq ↦
  mem_rowEdge_iff.mp (hEq ▸ mem_rowEdge_iff.mpr rfl : (i₁, i₁) ∈ _)

/-- The column-edge map `colEdge r` is injective. -/
theorem colEdge_injective (r : ℕ) : Function.Injective (colEdge r) := fun j₁ _ hEq ↦
  mem_colEdge_iff.mp (hEq ▸ mem_colEdge_iff.mpr rfl : (j₁, j₁) ∈ _)

/-- When `2 ≤ r`, no row hyperedge equals any column hyperedge. -/
theorem rowEdge_ne_colEdge_of_two_le {r : ℕ} (hr : 2 ≤ r) (i j : Fin r) :
    rowEdge r i ≠ colEdge r j := by
  intro hEq
  have hc : #(rowEdge r i) = #(rowEdge r i ∩ colEdge r j) := by rw [hEq, inter_self]
  rw [card_rowEdge, rowEdge_inter_colEdge_eq_singleton, card_singleton] at hc
  omega

/-- The **`r × r` grid `r`-uniform hypergraph** on `Fin r × Fin r`, whose hyperedges are the `r`
row lines and the `r` column lines. -/
def gridHypergraph (r : ℕ) : UniformHypergraph r (Fin r × Fin r) where
  edges := univ.image (rowEdge r) ∪ univ.image (colEdge r)
  edge_card e he := by
    rcases mem_union.mp he with h | h
    · rcases mem_image.mp h with ⟨i, _, rfl⟩; exact card_rowEdge i
    · rcases mem_image.mp h with ⟨j, _, rfl⟩; exact card_colEdge j

/-- Definitional unfolding of `gridHypergraph r`. -/
lemma gridHypergraph_def (r : ℕ) :
    (gridHypergraph r).edges = univ.image (rowEdge r) ∪ univ.image (colEdge r) := by rfl

/-- Membership characterization for hyperedges of `gridHypergraph r`. -/
@[simp, grind =]
theorem mem_edges_gridHypergraph_iff {r : ℕ} {e : Finset (Fin r × Fin r)} :
    e ∈ (gridHypergraph r).edges ↔
      (∃ i : Fin r, e = rowEdge r i) ∨ (∃ j : Fin r, e = colEdge r j) := by
  rw [gridHypergraph_def, mem_union, mem_image, mem_image]
  simp only [mem_univ, true_and, eq_comm]

/-- For `2 ≤ r`, the `r × r` grid hypergraph has exactly `2 * r` hyperedges. -/
theorem card_edges_gridHypergraph {r : ℕ} (hr : 2 ≤ r) :
    #(gridHypergraph r).edges = 2 * r := by
  have hdisj : Disjoint (univ.image (rowEdge r)) (univ.image (colEdge r)) :=
    disjoint_left.mpr fun _ he₁ he₂ ↦ by
      rcases mem_image.mp he₁ with ⟨i, _, rfl⟩
      rcases mem_image.mp he₂ with ⟨j, _, hEq⟩
      exact rowEdge_ne_colEdge_of_two_le hr i j hEq.symm
  rw [gridHypergraph_def, card_union_of_disjoint hdisj,
    card_image_of_injective _ (rowEdge_injective r),
    card_image_of_injective _ (colEdge_injective r), card_univ, Fintype.card_fin, two_mul]

/-- Every `r × r` grid hypergraph `gridHypergraph r` is linear. -/
theorem isLinear_gridHypergraph (r : ℕ) : (gridHypergraph r).IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  rcases mem_edges_gridHypergraph_iff.mp he₁ with ⟨i₁, rfl⟩ | ⟨j₁, rfl⟩ <;>
    rcases mem_edges_gridHypergraph_iff.mp he₂ with ⟨i₂, rfl⟩ | ⟨j₂, rfl⟩
  · rw [disjoint_iff_inter_eq_empty.mp (disjoint_rowEdge fun h ↦ hne (by rw [h])), card_empty]
    exact Nat.zero_le 1
  · rw [rowEdge_inter_colEdge_eq_singleton, card_singleton]
  · rw [inter_comm, rowEdge_inter_colEdge_eq_singleton, card_singleton]
  · rw [disjoint_iff_inter_eq_empty.mp (disjoint_colEdge fun h ↦ hne (by rw [h])), card_empty]
    exact Nat.zero_le 1

/-- For `2 ≤ r`, every vertex of `gridHypergraph r` has degree `2`. -/
theorem degree_gridHypergraph {r : ℕ} (hr : 2 ≤ r) (v : Fin r × Fin r) :
    (gridHypergraph r).degree v = 2 := by
  rcases v with ⟨i, j⟩
  have hinc : (gridHypergraph r).incEdges (i, j) = {rowEdge r i, colEdge r j} := by
    ext e
    rw [mem_incEdges_iff, mem_edges_gridHypergraph_iff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨i', rfl⟩ | ⟨j', rfl⟩, hv⟩
      · left; exact congrArg (rowEdge r) (mem_rowEdge_iff.mp hv).symm
      · right; exact congrArg (colEdge r) (mem_colEdge_iff.mp hv).symm
    · rintro (rfl | rfl)
      · exact ⟨Or.inl ⟨i, rfl⟩, mem_rowEdge_iff.mpr rfl⟩
      · exact ⟨Or.inr ⟨j, rfl⟩, mem_colEdge_iff.mpr rfl⟩
  rw [degree_def, hinc, card_pair (rowEdge_ne_colEdge_of_two_le hr i j)]

/-- For `2 ≤ r`, the minimum degree of `gridHypergraph r` is `2`. -/
theorem minDegree_gridHypergraph {r : ℕ} [NeZero r] (hr : 2 ≤ r) :
    (gridHypergraph r).minDegree = 2 :=
  le_antisymm ((minDegree_le_degree _ (0, 0)).trans_eq (degree_gridHypergraph hr (0, 0)))
    (le_minDegree_of_forall_le_degree fun v ↦ (degree_gridHypergraph hr v).ge)

private lemma false_of_disjoint_nonempty_inter {α : Type*} [DecidableEq α] {s t : Finset α}
    (hd : Disjoint s t) (hne : (s ∩ t).Nonempty) : False :=
  let ⟨_, hx⟩ := hne
  disjoint_left.mp hd (mem_inter.mp hx).1 (mem_inter.mp hx).2

/-- The `r × r` grid hypergraph `gridHypergraph r` contains no three pairwise distinct,
pairwise-intersecting hyperedges. -/
theorem not_exists_three_pairwise_inter_gridHypergraph (r : ℕ) :
    ¬ ∃ e₁ e₂ e₃ : Finset (Fin r × Fin r),
      e₁ ∈ (gridHypergraph r).edges ∧ e₂ ∈ (gridHypergraph r).edges ∧
      e₃ ∈ (gridHypergraph r).edges ∧ e₁ ≠ e₂ ∧ e₂ ≠ e₃ ∧ e₁ ≠ e₃ ∧
      (e₁ ∩ e₂).Nonempty ∧ (e₂ ∩ e₃).Nonempty ∧ (e₁ ∩ e₃).Nonempty := by
  rintro ⟨e₁, e₂, e₃, he₁, he₂, he₃, h12, h23, h13, i12, i23, i13⟩
  rcases mem_edges_gridHypergraph_iff.mp he₁ with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
    rcases mem_edges_gridHypergraph_iff.mp he₂ with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩ <;>
    rcases mem_edges_gridHypergraph_iff.mp he₃ with ⟨a₃, rfl⟩ | ⟨b₃, rfl⟩
  · exact false_of_disjoint_nonempty_inter (disjoint_rowEdge fun h ↦ h12 (by rw [h])) i12
  · exact false_of_disjoint_nonempty_inter (disjoint_rowEdge fun h ↦ h12 (by rw [h])) i12
  · exact false_of_disjoint_nonempty_inter (disjoint_rowEdge fun h ↦ h13 (by rw [h])) i13
  · exact false_of_disjoint_nonempty_inter (disjoint_colEdge fun h ↦ h23 (by rw [h])) i23
  · exact false_of_disjoint_nonempty_inter (disjoint_rowEdge fun h ↦ h23 (by rw [h])) i23
  · exact false_of_disjoint_nonempty_inter (disjoint_colEdge fun h ↦ h13 (by rw [h])) i13
  · exact false_of_disjoint_nonempty_inter (disjoint_colEdge fun h ↦ h12 (by rw [h])) i12
  · exact false_of_disjoint_nonempty_inter (disjoint_colEdge fun h ↦ h12 (by rw [h])) i12

end GridHypergraph

/-! ### Triangular prism `3`-uniform hypergraph -/

section PrismHypergraph

private def prismEdge : Fin 6 → Finset (Fin 9)
  | 0 => {0, 1, 2} | 1 => {2, 5, 8} | 2 => {1, 4, 5}
  | 3 => {0, 3, 6} | 4 => {6, 7, 8} | 5 => {3, 4, 7}

private lemma prismEdge_injective : Function.Injective prismEdge := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- The **triangular-prism `3`-uniform hypergraph** on `Fin 9`, with `6` hyperedges forming two
disjoint edge-triangles `{0,1,2}, {2,5,8}, {1,4,5}` and `{0,3,6}, {6,7,8}, {3,4,7}` joined by a
perfect matching. -/
def prismHypergraph : UniformHypergraph 3 (Fin 9) where
  edges := {{0, 1, 2}, {0, 3, 6}, {2, 5, 8}, {6, 7, 8}, {1, 4, 5}, {3, 4, 7}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Definitional unfolding of `prismHypergraph`. -/
lemma prismHypergraph_def : prismHypergraph.edges =
    {{0, 1, 2}, {0, 3, 6}, {2, 5, 8}, {6, 7, 8}, {1, 4, 5}, {3, 4, 7}} := by rfl

/-- The hyperedge finset of `prismHypergraph`. -/
@[simp]
lemma edges_prismHypergraph : prismHypergraph.edges =
    {{0, 1, 2}, {0, 3, 6}, {2, 5, 8}, {6, 7, 8}, {1, 4, 5}, {3, 4, 7}} := by rfl

private lemma isLinear_of_edges_eq_image {n : ℕ} {H : UniformHypergraph 3 (Fin 9)}
    {f : Fin n → Finset (Fin 9)} (hEq : H.edges = univ.image f)
    (h : ∀ a b : Fin n, a ≠ b → #(f a ∩ f b) ≤ 1) : H.IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  rw [hEq] at he₁ he₂
  rcases mem_image.mp he₁ with ⟨i, _, rfl⟩
  rcases mem_image.mp he₂ with ⟨j, _, rfl⟩
  exact h i j fun hEq' ↦ hne (congrArg f hEq')

private lemma degree_of_edges_eq_image {n : ℕ} {H : UniformHypergraph 3 (Fin 9)}
    {f : Fin n → Finset (Fin 9)} (hEq : H.edges = univ.image f) (hinj : Function.Injective f)
    (v : Fin 9) : H.degree v = #(univ.filter fun i ↦ v ∈ f i) := by
  rw [degree_def, incEdges_def, hEq, filter_image, card_image_of_injOn hinj.injOn]

private lemma edges_prismHypergraph_eq_image : prismHypergraph.edges = univ.image prismEdge := by
  ext e
  simp only [edges_prismHypergraph, mem_insert, mem_singleton, mem_image, mem_univ, true_and]
  refine ⟨?_, fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [prismEdge]⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [⟨0, rfl⟩, ⟨3, rfl⟩, ⟨1, rfl⟩, ⟨4, rfl⟩, ⟨2, rfl⟩, ⟨5, rfl⟩]

/-- `prismHypergraph` has exactly `6` hyperedges. -/
theorem card_edges_prismHypergraph : #prismHypergraph.edges = 6 := by
  rw [edges_prismHypergraph_eq_image, card_image_of_injective _ prismEdge_injective,
    card_univ, Fintype.card_fin]

/-- `prismHypergraph` is linear. -/
theorem isLinear_prismHypergraph : prismHypergraph.IsLinear :=
  isLinear_of_edges_eq_image edges_prismHypergraph_eq_image (by decide)

/-- Every vertex of `prismHypergraph` has degree `2`. -/
theorem degree_prismHypergraph (v : Fin 9) : prismHypergraph.degree v = 2 := by
  rw [degree_of_edges_eq_image edges_prismHypergraph_eq_image prismEdge_injective]
  fin_cases v <;> decide

/-- The minimum degree of `prismHypergraph` is `2`. -/
theorem minDegree_prismHypergraph : prismHypergraph.minDegree = 2 :=
  le_antisymm ((minDegree_le_degree _ 0).trans_eq (degree_prismHypergraph 0))
    (le_minDegree_of_forall_le_degree fun v ↦ (degree_prismHypergraph v).ge)

/-- `gridHypergraph 3` and `prismHypergraph` are not isomorphic: `prismHypergraph` contains three
pairwise-intersecting distinct hyperedges, whereas `gridHypergraph 3` does not. -/
theorem not_isIso_gridHypergraph_three_prismHypergraph :
    ¬ (gridHypergraph 3).IsIso prismHypergraph := by
  intro hiso
  rcases isIso_iff.mp hiso with ⟨φ⟩
  refine not_exists_three_pairwise_inter_gridHypergraph 3 ?_
  let f : Finset (Fin 9) → Finset (Fin 3 × Fin 3) := fun e ↦ e.map φ.symm.toEquiv.toEmbedding
  have hf_mem : ∀ {e}, e ∈ prismHypergraph.edges → f e ∈ (gridHypergraph 3).edges :=
    fun he ↦ φ.symm.map_mem_edges_iff.mpr he
  have hf_inj : Function.Injective f := Finset.map_injective φ.symm.toEquiv.toEmbedding
  have hf_inter : ∀ {e₁ e₂ : Finset (Fin 9)}, (e₁ ∩ e₂).Nonempty → (f e₁ ∩ f e₂).Nonempty :=
    fun ⟨v, hv⟩ ↦ ⟨φ.symm v, mem_inter.mpr
      ⟨mem_map.mpr ⟨v, (mem_inter.mp hv).1, rfl⟩, mem_map.mpr ⟨v, (mem_inter.mp hv).2, rfl⟩⟩⟩
  refine ⟨f {0, 1, 2}, f {2, 5, 8}, f {1, 4, 5}, hf_mem (by decide), hf_mem (by decide),
    hf_mem (by decide),
    fun h ↦ (by decide : ({0, 1, 2} : Finset (Fin 9)) ≠ {2, 5, 8}) (hf_inj h),
    fun h ↦ (by decide : ({2, 5, 8} : Finset (Fin 9)) ≠ {1, 4, 5}) (hf_inj h),
    fun h ↦ (by decide : ({0, 1, 2} : Finset (Fin 9)) ≠ {1, 4, 5}) (hf_inj h),
    hf_inter (by decide), hf_inter (by decide), hf_inter (by decide)⟩

end PrismHypergraph

/-! ### `2`-Core lower bound and `6`-edge classification on `9` vertices -/

section TwoCoreClassification

/-- **Edge lower bound for `3`-uniform `2`-cores on at least `9` vertices**: any `3`-uniform
hypergraph on `V` with `9 ≤ Fintype.card V` and `∀ v : V, 2 ≤ H.degree v` has at least `6`
hyperedges. -/
theorem six_le_card_edges_of_forall_two_le_degree {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hV : 9 ≤ Fintype.card V) (hmin : ∀ v : V, 2 ≤ H.degree v) :
    6 ≤ #H.edges := by
  have hsum : 2 * Fintype.card V ≤ 3 * #H.edges := by
    rw [← H.sum_degree_eq_mul_card_edges]
    calc 2 * Fintype.card V = ∑ _v : V, 2 := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ v : V, H.degree v := sum_le_sum fun v _ ↦ hmin v
  omega

/-- Minimum-degree formulation of `six_le_card_edges_of_forall_two_le_degree`. -/
theorem six_le_card_edges_of_two_le_minDegree {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {H : UniformHypergraph 3 V} (hV : 9 ≤ Fintype.card V) (hmin : 2 ≤ H.minDegree) :
    6 ≤ #H.edges :=
  six_le_card_edges_of_forall_two_le_degree hV fun v ↦ hmin.trans (H.minDegree_le_degree v)

private def interGraph {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V) :
    SimpleGraph H.edges where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ (e₁.val ∩ e₂.val).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelInterGraphAdj {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) : DecidableRel (interGraph H).Adj :=
  fun e₁ e₂ ↦ decidable_of_iff' (e₁ ≠ e₂ ∧ (e₁.val ∩ e₂.val).Nonempty) Iff.rfl

private def k33Graph : SimpleGraph (Fin 3 ⊕ Fin 3) where
  Adj
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _, _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> simp⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

private def prismGraph : SimpleGraph (Fin 3 ⊕ Fin 3) where
  Adj
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inr i, Sum.inr j => i ≠ j
    | Sum.inl i, Sum.inr j => i = j
    | Sum.inr i, Sum.inl j => i = j
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h.symm⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h rfl⟩

private instance instDecidableRelPrismGraphAdj : DecidableRel prismGraph.Adj
  | Sum.inl i, Sum.inl j => inferInstanceAs (Decidable (i ≠ j))
  | Sum.inr i, Sum.inr j => inferInstanceAs (Decidable (i ≠ j))
  | Sum.inl i, Sum.inr j => inferInstanceAs (Decidable (i = j))
  | Sum.inr i, Sum.inl j => inferInstanceAs (Decidable (i = j))

private lemma commonVerts_nonempty {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (s : (interGraph H).edgeSet) :
    ((H.edges.biUnion id).filter (fun v : V ↦ ∀ e : H.edges, e ∈ s.val → v ∈ e.val)).Nonempty := by
  rcases s with ⟨s, hs⟩
  revert hs
  refine Sym2.ind (fun e₁ e₂ hadj ↦ ?_) s
  rcases (interGraph H).mem_edgeSet.mp hadj with ⟨_, ⟨v, hv⟩⟩
  refine ⟨v, mem_filter.mpr ⟨mem_biUnion.mpr ⟨e₁.val, e₁.property,
      (mem_inter.mp hv).1⟩, fun e he ↦ ?_⟩⟩
  rcases Sym2.mem_iff.mp he with rfl | rfl
  · exact (mem_inter.mp hv).1
  · exact (mem_inter.mp hv).2

private noncomputable def vertOfEdge {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (s : (interGraph H).edgeSet) : V :=
  (commonVerts_nonempty s).choose

private lemma vertOfEdge_mem {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (s : (interGraph H).edgeSet) {e : H.edges} (he : e ∈ s.val) :
    vertOfEdge s ∈ e.val :=
  (mem_filter.mp (commonVerts_nonempty s).choose_spec).2 e he

private lemma eq_vertOfEdge_of_mem {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (hlin : H.IsLinear) (s : (interGraph H).edgeSet)
    {v : V} (hv : ∀ e : H.edges, e ∈ s.val → v ∈ e.val) : v = vertOfEdge s := by
  rcases s with ⟨s, hs⟩
  revert hs hv
  refine Sym2.ind (fun e₁ e₂ hadj hv ↦ ?_) s
  rcases (interGraph H).mem_edgeSet.mp hadj with ⟨hne, _⟩
  by_contra hne_v
  exact hne (Subtype.ext (hlin.eq_of_mem_of_ne hne_v e₁.property e₂.property
    (hv e₁ (Sym2.mem_mk_left e₁ e₂)) (vertOfEdge_mem _ (Sym2.mem_mk_left e₁ e₂))
    (hv e₂ (Sym2.mem_mk_right e₁ e₂)) (vertOfEdge_mem _ (Sym2.mem_mk_right e₁ e₂))))

private lemma mem_edge_iff_vertOfEdge_mem {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (hreg : ∀ v : V, H.degree v = 2)
    (s : (interGraph H).edgeSet) (e : H.edges) : e ∈ s.val ↔ vertOfEdge s ∈ e.val := by
  refine ⟨fun he ↦ vertOfEdge_mem s he, fun hve ↦ ?_⟩
  rcases s with ⟨s, hs⟩
  revert hs hve
  refine Sym2.ind (fun e₁ e₂ hadj hve ↦ ?_) s
  rcases (interGraph H).mem_edgeSet.mp hadj with ⟨hne, _⟩
  let u := vertOfEdge ⟨s(e₁, e₂), hadj⟩
  have h1 : e₁.val ∈ H.incEdges u :=
    mem_incEdges_iff.mpr ⟨e₁.property, vertOfEdge_mem _ (Sym2.mem_mk_left e₁ e₂)⟩
  have h2 : e₂.val ∈ H.incEdges u :=
    mem_incEdges_iff.mpr ⟨e₂.property, vertOfEdge_mem _ (Sym2.mem_mk_right e₁ e₂)⟩
  have heq2 : H.incEdges u = {e₁.val, e₂.val} := (eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩)
    (by rw [card_pair (fun h ↦ hne (Subtype.ext h)), ← degree_def, hreg u])).symm
  have he_inc : e.val ∈ H.incEdges u := mem_incEdges_iff.mpr ⟨e.property, hve⟩
  rw [heq2, mem_insert, mem_singleton] at he_inc
  rcases he_inc with h | h
  · exact Sym2.mem_iff.mpr (Or.inl (Subtype.ext h))
  · exact Sym2.mem_iff.mpr (Or.inr (Subtype.ext h))

private noncomputable def vertOfEdgeEquiv {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (hlin : H.IsLinear) (hreg : ∀ v : V, H.degree v = 2) :
    (interGraph H).edgeSet ≃ V := by
  refine Equiv.ofBijective vertOfEdge ⟨fun s₁ s₂ hEq ↦ ?_, fun v ↦ ?_⟩
  · apply Subtype.ext; ext e
    rw [mem_edge_iff_vertOfEdge_mem hreg s₁ e, mem_edge_iff_vertOfEdge_mem hreg s₂ e, hEq]
  · rcases card_eq_two.mp ((degree_def H v).symm.trans (hreg v)) with ⟨e₁, e₂, hne, hinc⟩
    have hm₁ := mem_incEdges_iff.mp (hinc ▸ mem_insert_self e₁ {e₂})
    have hm₂ := mem_incEdges_iff.mp (hinc ▸ mem_insert_of_mem (mem_singleton_self e₂))
    have hadj : (interGraph H).Adj ⟨e₁, hm₁.1⟩ ⟨e₂, hm₂.1⟩ :=
      ⟨fun h ↦ hne (congrArg Subtype.val h), ⟨v, mem_inter.mpr ⟨hm₁.2, hm₂.2⟩⟩⟩
    refine ⟨⟨s(⟨e₁, hm₁.1⟩, ⟨e₂, hm₂.1⟩), (interGraph H).mem_edgeSet.mpr hadj⟩,
      (eq_vertOfEdge_of_mem hlin _ fun e he ↦ ?_).symm⟩
    rcases Sym2.mem_iff.mp he with rfl | rfl
    · exact hm₁.2
    · exact hm₂.2

private lemma iso_of_interGraphIso {r : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (hFlin : F.IsLinear) (hFreg : ∀ u : U, F.degree u = 2)
    (hHlin : H.IsLinear) (hHreg : ∀ v : V, H.degree v = 2)
    (ψ : interGraph F ≃g interGraph H) : F.IsIso H := by
  let eEdge : (interGraph F).edgeSet ≃ (interGraph H).edgeSet :=
    ⟨ψ.toCopy.mapEdgeSet, ψ.symm.toCopy.mapEdgeSet,
      fun s ↦ Subtype.ext (by
        change Sym2.map ψ.symm (Sym2.map ψ s.val) = s.val
        rw [Sym2.map_map, show ψ.symm ∘ ψ = id from funext ψ.symm_apply_apply, Sym2.map_id]; rfl),
      fun s ↦ Subtype.ext (by
        change Sym2.map ψ (Sym2.map ψ.symm s.val) = s.val
        rw [Sym2.map_map, show ψ ∘ ψ.symm = id from funext ψ.apply_symm_apply, Sym2.map_id]; rfl)⟩
  let φ : U ≃ V := (vertOfEdgeEquiv hFlin hFreg).symm.trans
    (eEdge.trans (vertOfEdgeEquiv hHlin hHreg))
  have hmap_vert : ∀ (u : U) (e : F.edges), φ u ∈ (ψ e).val ↔ u ∈ e.val := by
    intro u e
    rw [show φ u = vertOfEdge (eEdge ((vertOfEdgeEquiv hFlin hFreg).symm u)) from rfl,
      ← mem_edge_iff_vertOfEdge_mem hHreg]
    have h2 : ψ e ∈ (eEdge ((vertOfEdgeEquiv hFlin hFreg).symm u)).val ↔
        e ∈ ((vertOfEdgeEquiv hFlin hFreg).symm u).val := by
      change ψ e ∈ Sym2.map ψ ((vertOfEdgeEquiv hFlin hFreg).symm u).val ↔ _
      rw [Sym2.mem_map]
      exact ⟨fun ⟨e', he', hEq⟩ ↦ ψ.injective hEq ▸ he', fun he ↦ ⟨e, he, rfl⟩⟩
    rw [h2, mem_edge_iff_vertOfEdge_mem hFreg]
    change vertOfEdge ((vertOfEdgeEquiv hFlin hFreg).symm u) ∈ e.val ↔ _
    rw [show vertOfEdge ((vertOfEdgeEquiv hFlin hFreg).symm u) = u from
      (vertOfEdgeEquiv hFlin hFreg).apply_symm_apply u]
  have hmap_edge : ∀ e : F.edges, e.val.map φ.toEmbedding = (ψ e).val := fun e ↦ by
    ext v; rw [mem_map]
    refine ⟨?_, fun hv ↦ ⟨φ.symm v, ?_, φ.apply_symm_apply v⟩⟩
    · rintro ⟨u, hu, rfl⟩; exact (hmap_vert u e).mpr hu
    · rw [← hmap_vert (φ.symm v) e, φ.apply_symm_apply]; exact hv
  rw [isIso_iff]
  refine ⟨⟨φ, fun e _ ↦ ⟨fun he ↦ ?_, fun heH ↦ ?_⟩⟩⟩
  · rw [hmap_edge ⟨e, he⟩]; exact (ψ ⟨e, he⟩).property
  · have heq : e.map φ.toEmbedding =
        ((ψ.symm ⟨e.map φ.toEmbedding, heH⟩).val).map φ.toEmbedding := by
      rw [hmap_edge (ψ.symm ⟨e.map φ.toEmbedding, heH⟩)]; simp
    rw [Finset.map_injective φ.toEmbedding heq]
    exact (ψ.symm ⟨e.map φ.toEmbedding, heH⟩).property

private lemma interGraph_degree_eq_three {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hlin : H.IsLinear) (hreg : ∀ v : V, H.degree v = 2)
    (e : H.edges) : (interGraph H).degree e = 3 := by
  have hex : ∀ v ∈ e.val, ∃! e' : H.edges, e' ≠ e ∧ v ∈ e'.val := by
    intro v hv
    rcases card_eq_two.mp ((degree_def H v).symm.trans (hreg v)) with ⟨a, b, hab, hinc⟩
    have hma := mem_incEdges_iff.mp (hinc ▸ mem_insert_self a {b})
    have hmb := mem_incEdges_iff.mp (hinc ▸ mem_insert_of_mem (mem_singleton_self b))
    have huniq : ∀ x y : Finset V, x ≠ y → (hx : x ∈ H.edges) → (hy : y ∈ H.edges) →
        H.incEdges v = {x, y} → x = e.val → v ∈ y → ∃! e' : H.edges, e' ≠ e ∧ v ∈ e'.val :=
      fun x y hxy _ hy hxy_inc hx_eq hvy ↦
        ⟨⟨y, hy⟩, ⟨fun hEq ↦ hxy (hx_eq.trans (congrArg Subtype.val hEq).symm), hvy⟩,
          fun ⟨c, hc⟩ ⟨hcne, hvc⟩ ↦ by
            have hcinc : c ∈ H.incEdges v := mem_incEdges_iff.mpr ⟨hc, hvc⟩
            rw [hxy_inc, mem_insert, mem_singleton] at hcinc
            rcases hcinc with rfl | rfl
            · exact absurd (Subtype.ext hx_eq) hcne
            · rfl⟩
    have heinc : e.val ∈ H.incEdges v := mem_incEdges_iff.mpr ⟨e.property, hv⟩
    rw [hinc, mem_insert, mem_singleton] at heinc
    rcases heinc with h | h
    · exact huniq a b hab hma.1 hmb.1 hinc h.symm hmb.2
    · exact huniq b a hab.symm hmb.1 hma.1 (by rw [hinc, pair_comm]) h.symm hma.2
  choose f hf hf_uniq using hex
  have he3 : #e.val = 3 := H.edge_card e.val e.property
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (card_bij (fun v hv ↦ f v hv) ?_ ?_ ?_).symm.trans he3
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset]
    exact ⟨(hf v hv).1.symm, ⟨v, mem_inter.mpr ⟨hv, (hf v hv).2⟩⟩⟩
  · intro v₁ hv₁ v₂ hv₂ hEq
    by_contra hne
    exact (fun h ↦ (hf v₁ hv₁).1 (Subtype.ext h)) (hlin.eq_of_mem_of_ne hne
        (f v₁ hv₁).property e.property
      (hf v₁ hv₁).2 (hEq ▸ (hf v₂ hv₂).2) hv₁ hv₂)
  · intro e' he'
    rw [SimpleGraph.mem_neighborFinset] at he'
    rcases he' with ⟨hne, ⟨v, hv⟩⟩
    exact ⟨v, (mem_inter.mp hv).1, (hf_uniq v (mem_inter.mp hv).1 e'
      ⟨hne.symm, (mem_inter.mp hv).2⟩).symm⟩

private lemma k33Graph_iso_of_triangle_free {α : Type*} [Fintype α]
    {Γ : SimpleGraph α} [DecidableRel Γ.Adj] (hcard : Fintype.card α = 6)
    (hreg : ∀ x : α, Γ.degree x = 3)
    (htf : ¬ ∃ a b c : α, Γ.Adj a b ∧ Γ.Adj b c ∧ Γ.Adj a c) :
    Nonempty (k33Graph ≃g Γ) := by
  classical
  rcases Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α) with ⟨x₀⟩
  let B : Finset α := Γ.neighborFinset x₀
  let A : Finset α := univ \ B
  have hBcard : #B = 3 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x₀]
  have hAcard : #A = 3 := by
    rw [card_sdiff_of_subset (subset_univ B), card_univ, hcard, hBcard]
  have hno_B : ∀ b ∈ B, ∀ b' ∈ B, ¬ Γ.Adj b b' := fun b hb b' hb' hbb' ↦
    htf ⟨x₀, b, b', (SimpleGraph.mem_neighborFinset _ _ _).mp hb, hbb',
      (SimpleGraph.mem_neighborFinset _ _ _).mp hb'⟩
  have hNB : ∀ b ∈ B, Γ.neighborFinset b = A := fun b hb ↦ eq_of_subset_of_card_le
    (fun y hy ↦ mem_sdiff.mpr ⟨mem_univ y, fun hyB ↦
      hno_B b hb y hyB ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)⟩)
    (by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg b, hAcard])
  have hNA : ∀ a ∈ A, Γ.neighborFinset a = B := fun a ha ↦ (eq_of_subset_of_card_le
    (fun b hb ↦ (SimpleGraph.mem_neighborFinset _ _ _).mpr
      (((SimpleGraph.mem_neighborFinset _ _ _).mp (hNB b hb ▸ ha)).symm))
    (by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg a, hBcard])).symm
  let eA : A ≃ Fin 3 := Fintype.equivFinOfCardEq (by simp [hAcard])
  let eB : B ≃ Fin 3 := Fintype.equivFinOfCardEq (by simp [hBcard])
  let toFun : Fin 3 ⊕ Fin 3 → α
    | Sum.inl i => (eA.symm i).val
    | Sum.inr j => (eB.symm j).val
  let invFun : α → Fin 3 ⊕ Fin 3 := fun x ↦
    if hx : x ∈ A then Sum.inl (eA ⟨x, hx⟩)
    else Sum.inr (eB ⟨x, by by_contra hxB; exact hx (mem_sdiff.mpr ⟨mem_univ x, hxB⟩)⟩)
  refine ⟨⟨⟨toFun, invFun, ?_, fun x ↦ by by_cases hx : x ∈ A <;> simp [toFun, invFun, hx]⟩, ?_⟩⟩
  · rintro (i | j)
    · simp [toFun, invFun, (eA.symm i).property]
    · have hj : (eB.symm j).val ∉ A := fun h ↦ (mem_sdiff.mp h).2 (eB.symm j).property
      simp [toFun, invFun, hj]
  · rintro (i₁ | j₁) (i₂ | j₂)
    · have hnot : ¬ Γ.Adj (eA.symm i₁).val (eA.symm i₂).val := fun hadj ↦ by
        have hmem := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
        rw [hNA _ (eA.symm i₁).property] at hmem
        exact (mem_sdiff.mp (eA.symm i₂).property).2 hmem
      simp [toFun, k33Graph, hnot]
    · have hadj : Γ.Adj (eA.symm i₁).val (eB.symm j₂).val := by
        rw [← SimpleGraph.mem_neighborFinset, hNA _ (eA.symm i₁).property]; exact
            (eB.symm j₂).property
      simp [toFun, k33Graph, hadj]
    · have hadj : Γ.Adj (eB.symm j₁).val (eA.symm i₂).val := by
        rw [← SimpleGraph.mem_neighborFinset, hNB _ (eB.symm j₁).property]; exact
            (eA.symm i₂).property
      simp [toFun, k33Graph, hadj]
    · simp [toFun, k33Graph, hno_B _ (eB.symm j₁).property _ (eB.symm j₂).property]

private lemma prismGraph_iso_of_triangle {α : Type*} [Fintype α]
    {Γ : SimpleGraph α} [DecidableRel Γ.Adj] (hcard : Fintype.card α = 6)
    (hreg : ∀ x : α, Γ.degree x = 3)
    (htri : ∃ a b c : α, Γ.Adj a b ∧ Γ.Adj b c ∧ Γ.Adj a c) :
    Nonempty (prismGraph ≃g Γ) := by
  classical
  rcases htri with ⟨a₀, a₁, a₂, h01, h12, h02⟩
  have ha01 : a₀ ≠ a₁ := Γ.ne_of_adj h01
  have ha12 : a₁ ≠ a₂ := Γ.ne_of_adj h12
  have ha02 : a₀ ≠ a₂ := Γ.ne_of_adj h02
  let T : Finset α := {a₀, a₁, a₂}
  let B : Finset α := univ \ T
  have hTcard : #T = 3 := by
    rw [card_insert_of_notMem (by simp [ha01, ha02]), card_pair ha12]
  have hBcard : #B = 3 := by
    rw [card_sdiff_of_subset (subset_univ T), card_univ, hcard, hTcard]
  have hT_adj : ∀ a ∈ T, ∀ x ∈ T, a ≠ x → Γ.Adj a x := by
    intro a ha x hx hax
    simp only [T, mem_insert, mem_singleton] at ha hx
    rcases ha with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;>
      first | exact absurd rfl hax | exact h01 | exact h02 | exact h12 |
        exact h01.symm | exact h02.symm | exact h12.symm
  have hT_deg : ∀ a ∈ T, #(Γ.neighborFinset a ∩ T) = 2 := fun a ha ↦ by
    have hsplit : Γ.neighborFinset a ∩ T = T.erase a := by
      ext x; simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_erase]
      exact ⟨fun ⟨hadj, hx⟩ ↦ ⟨(Γ.ne_of_adj hadj).symm, hx⟩,
        fun ⟨hne, hx⟩ ↦ ⟨hT_adj a ha x hx hne.symm, hx⟩⟩
    rw [hsplit, card_erase_of_mem ha, hTcard]
  have hsplit_card : ∀ x : α,
      #(Γ.neighborFinset x ∩ T) + #(Γ.neighborFinset x ∩ B) = 3 := fun x ↦ by
    have hdisj : Disjoint (Γ.neighborFinset x ∩ T) (Γ.neighborFinset x ∩ B) :=
      Disjoint.mono inter_subset_right inter_subset_right disjoint_sdiff_self_right
    have hunion : Γ.neighborFinset x ∩ T ∪ Γ.neighborFinset x ∩ B = Γ.neighborFinset x := by
      ext y; simp only [B, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    rw [← card_union_of_disjoint hdisj, hunion, SimpleGraph.card_neighborFinset_eq_degree, hreg x]
  have hTB_card : ∀ a ∈ T, #(Γ.neighborFinset a ∩ B) = 1 := fun a ha ↦ by
    have hs := hsplit_card a; rw [hT_deg a ha] at hs; omega
  have hsum_eq : ∑ a ∈ T, #(Γ.neighborFinset a ∩ B) = ∑ b ∈ B, #(Γ.neighborFinset b ∩ T) := by
    have hL : ∀ a ∈ T, #(Γ.neighborFinset a ∩ B) = ∑ b ∈ B, if Γ.Adj a b then 1 else 0 :=
      fun a _ ↦ by rw [← sum_filter, ← card_eq_sum_ones]; congr 1; ext b; simp [and_comm]
    have hR : ∀ b ∈ B, #(Γ.neighborFinset b ∩ T) = ∑ a ∈ T, if Γ.Adj a b then 1 else 0 :=
      fun b _ ↦ by
        rw [← sum_filter, ← card_eq_sum_ones]; congr 1; ext a; simp [Γ.adj_comm, and_comm]
    rw [sum_congr rfl hL, sum_congr rfl hR, sum_comm]
  have hB_ge : ∀ b ∈ B, 1 ≤ #(Γ.neighborFinset b ∩ T) := fun b hb ↦ by
    have hs := hsplit_card b
    have hBB : #(Γ.neighborFinset b ∩ B) ≤ 2 := (card_le_card fun y hy ↦ by
      rcases mem_inter.mp hy with ⟨hyN, hyB⟩
      exact mem_erase.mpr ⟨(Γ.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hyN)).symm,
        hyB⟩).trans (by rw [card_erase_of_mem hb, hBcard])
    omega
  have hBT_card : ∀ b ∈ B, #(Γ.neighborFinset b ∩ T) = 1 := by
    have hsum3 : ∑ b ∈ B, #(Γ.neighborFinset b ∩ T) = 3 := by
      rw [← hsum_eq, sum_congr rfl hTB_card, sum_const, smul_eq_mul, hTcard, mul_one]
    intro b hb; by_contra hne1
    have hgt : 2 ≤ #(Γ.neighborFinset b ∩ T) := by have := hB_ge b hb; omega
    have hlt : 3 < ∑ b' ∈ B, #(Γ.neighborFinset b' ∩ T) :=
      (by rw [sum_const, smul_eq_mul, hBcard, mul_one] :
        3 = ∑ _b' ∈ B, 1).symm ▸ sum_lt_sum hB_ge ⟨b, hb, hgt⟩
    omega
  have hBB_adj : ∀ b ∈ B, ∀ b' ∈ B, Γ.Adj b b' ↔ b ≠ b' := fun b hb b' hb' ↦ by
    have hBB2 : #(Γ.neighborFinset b ∩ B) = 2 := by
      have hs := hsplit_card b; rw [hBT_card b hb] at hs; omega
    have heq : Γ.neighborFinset b ∩ B = B.erase b := eq_of_subset_of_card_le (fun y hy ↦ by
      rcases mem_inter.mp hy with ⟨hyN, hyB⟩
      exact mem_erase.mpr ⟨(Γ.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hyN)).symm, hyB⟩)
      (by rw [hBB2, card_erase_of_mem hb, hBcard])
    exact ⟨fun h ↦ Γ.ne_of_adj h, fun hne ↦ (SimpleGraph.mem_neighborFinset _ _ _).mp
      (mem_inter.mp (heq ▸ mem_erase.mpr ⟨hne.symm, hb'⟩)).1⟩
  let t : Fin 3 → α := ![a₀, a₁, a₂]
  have ht_mem : ∀ i : Fin 3, t i ∈ T := fun i ↦ by fin_cases i <;> simp [t, T]
  have ht_inj : Function.Injective t := fun i j hEq ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [t] at hEq <;>
      first | rfl | exact absurd hEq ha01 | exact absurd hEq ha02 | exact absurd hEq ha12 |
        exact absurd hEq.symm ha01 | exact absurd hEq.symm ha02 | exact absurd hEq.symm ha12
  have hmate_ex : ∀ i : Fin 3, ∃ b ∈ B, Γ.neighborFinset (t i) ∩ B = {b} := fun i ↦
    let ⟨b, hb⟩ := card_eq_one.mp (hTB_card (t i) (ht_mem i))
    ⟨b, (mem_inter.mp (hb ▸ mem_singleton_self b)).2, hb⟩
  choose mate hmate_B hmate_eq using hmate_ex
  have hmate_adj : ∀ i : Fin 3, ∀ b ∈ B, Γ.Adj (t i) b ↔ b = mate i := fun i b hb ↦
    ⟨fun h ↦ mem_singleton.mp (hmate_eq i ▸
      mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, hb⟩),
     fun h ↦ (SimpleGraph.mem_neighborFinset _ _ _).mp
       (mem_inter.mp (hmate_eq i ▸ mem_singleton.mpr h)).1⟩
  have hmate_inj : Function.Injective mate := fun i j hEq ↦ by
    by_contra hne
    have h1 : t i ∈ Γ.neighborFinset (mate i) ∩ T := mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ((hmate_adj i (mate i) (hmate_B i)).mpr rfl).symm,
        ht_mem i⟩
    have h2 : t j ∈ Γ.neighborFinset (mate i) ∩ T := mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((hmate_adj j (mate i) (hmate_B i)).mpr hEq).symm, ht_mem j⟩
    exact hne (ht_inj ((card_le_one.mp (hBT_card (mate i) (hmate_B i)).le) (t i) h1 (t j) h2))
  let toFun : Fin 3 ⊕ Fin 3 → α | Sum.inl i => t i | Sum.inr j => mate j
  have htoFun_inj : Function.Injective toFun := by
    rintro (i₁ | j₁) (i₂ | j₂) hEq <;> dsimp [toFun] at hEq
    · exact congrArg Sum.inl (ht_inj hEq)
    · exact False.elim ((mem_sdiff.mp (hmate_B j₂)).2 (hEq ▸ ht_mem i₁))
    · exact False.elim ((mem_sdiff.mp (hmate_B j₁)).2 (hEq.symm ▸ ht_mem i₂))
    · exact congrArg Sum.inr (hmate_inj hEq)
  refine ⟨⟨Equiv.ofBijective toFun
    ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨htoFun_inj, by simp [hcard]⟩), ?_⟩⟩
  rintro (i | i) (j | j) <;> simp only [Equiv.ofBijective_apply, toFun, prismGraph]
  · fin_cases i <;> fin_cases j <;> simp [t, h01, h01.symm, h02, h02.symm, h12, h12.symm]
  · rw [hmate_adj i (mate j) (hmate_B j)]; exact ⟨fun h ↦ (hmate_inj h).symm, fun h ↦ by rw [h]⟩
  · rw [Γ.adj_comm, hmate_adj j (mate i) (hmate_B i)]
    exact ⟨fun h ↦ hmate_inj h, fun h ↦ by rw [h]⟩
  · rw [hBB_adj (mate i) (hmate_B i) (mate j) (hmate_B j)]; exact hmate_inj.ne_iff

private lemma interGraph_gridHypergraph_three_iso :
    Nonempty (k33Graph ≃g interGraph (gridHypergraph 3)) := by
  let toFun : Fin 3 ⊕ Fin 3 → (gridHypergraph 3).edges
    | Sum.inl i => ⟨rowEdge 3 i, mem_edges_gridHypergraph_iff.mpr (Or.inl ⟨i, rfl⟩)⟩
    | Sum.inr j => ⟨colEdge 3 j, mem_edges_gridHypergraph_iff.mpr (Or.inr ⟨j, rfl⟩)⟩
  have hinj : Function.Injective toFun := by
    rintro (i₁ | j₁) (i₂ | j₂) hEq
    · exact congrArg Sum.inl (rowEdge_injective 3 (congrArg Subtype.val hEq))
    · exact absurd (congrArg Subtype.val hEq) (rowEdge_ne_colEdge_of_two_le (by decide) i₁ j₂)
    · exact absurd (congrArg Subtype.val hEq).symm (rowEdge_ne_colEdge_of_two_le (by decide) i₂ j₁)
    · exact congrArg Sum.inr (colEdge_injective 3 (congrArg Subtype.val hEq))
  have hbij : Function.Bijective toFun :=
    (Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe,
        card_edges_gridHypergraph (by decide)]⟩
  refine ⟨⟨Equiv.ofBijective toFun hbij, ?_⟩⟩
  rintro (i | i) (j | j) <;> simp only [Equiv.ofBijective_apply, toFun, k33Graph, interGraph,
    ne_eq, Subtype.mk.injEq]
  · simp only [iff_false, not_and]
    intro hne ⟨v, hv⟩; rw [mem_inter] at hv
    exact hne (congrArg (rowEdge 3)
      ((mem_rowEdge_iff.mp hv.1).symm.trans (mem_rowEdge_iff.mp hv.2)))
  · simp only [iff_true]
    refine ⟨rowEdge_ne_colEdge_of_two_le (by decide) i j, ⟨(i, j), ?_⟩⟩
    rw [rowEdge_inter_colEdge_eq_singleton]; exact mem_singleton_self (i, j)
  · simp only [iff_true]
    refine ⟨(rowEdge_ne_colEdge_of_two_le (by decide) j i).symm, ⟨(j, i), ?_⟩⟩
    rw [inter_comm, rowEdge_inter_colEdge_eq_singleton]; exact mem_singleton_self (j, i)
  · simp only [iff_false, not_and]
    intro hne ⟨v, hv⟩; rw [mem_inter] at hv
    exact hne (congrArg (colEdge 3)
      ((mem_colEdge_iff.mp hv.1).symm.trans (mem_colEdge_iff.mp hv.2)))

private lemma interGraph_prismHypergraph_iso :
    Nonempty (prismGraph ≃g interGraph prismHypergraph) := by
  let idx : Fin 3 ⊕ Fin 3 → Fin 6
    | Sum.inl i => i.castAdd 3 | Sum.inr j => j.natAdd 3
  have hidx_inj : Function.Injective idx := by
    rintro (i₁ | j₁) (i₂ | j₂) hEq <;> have hv := congrArg Fin.val hEq <;>
      simp only [idx, Fin.val_castAdd, Fin.val_natAdd] at hv
    · exact congrArg Sum.inl (Fin.ext hv)
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  let toFun : Fin 3 ⊕ Fin 3 → prismHypergraph.edges := fun x ↦
    ⟨prismEdge (idx x), edges_prismHypergraph_eq_image ▸ mem_image_of_mem prismEdge (mem_univ _)⟩
  have hbij : Function.Bijective toFun :=
    (Fintype.bijective_iff_injective_and_card toFun).mpr
      ⟨fun _ _ h ↦ hidx_inj (prismEdge_injective (congrArg Subtype.val h)), by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, card_edges_prismHypergraph]⟩
  refine ⟨⟨Equiv.ofBijective toFun hbij, ?_⟩⟩
  have hadj_check : ∀ x y : Fin 3 ⊕ Fin 3,
      (prismEdge (idx x) ≠ prismEdge (idx y) ∧
        (prismEdge (idx x) ∩ prismEdge (idx y)).Nonempty) ↔ prismGraph.Adj x y := by decide
  intro x y
  simpa only [Equiv.ofBijective_apply, toFun, interGraph, ne_eq, Subtype.mk.injEq] using
    hadj_check x y

/-- **Classification of `6`-edge linear `3`-uniform `2`-cores on `9` vertices**: any linear
`3`-uniform hypergraph `H` on `9` vertices with `6` hyperedges and all vertex degrees `≥ 2` is
isomorphic either to the `3 × 3` grid `gridHypergraph 3` or to the triangular prism
`prismHypergraph`. -/
theorem exists_iso_gridHypergraph_three_or_prismHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hV : Fintype.card V = 9) (hlin : H.IsLinear)
    (hmin : ∀ v : V, 2 ≤ H.degree v) (hcard : #H.edges = 6) :
    (gridHypergraph 3).IsIso H ∨ prismHypergraph.IsIso H := by
  have hreg : ∀ v : V, H.degree v = 2 := by
    have hsum : ∑ v : V, H.degree v = 18 := by rw [H.sum_degree_eq_mul_card_edges, hcard]
    intro v
    by_contra hne
    have hlt : 18 < ∑ w : V, H.degree w := by
      calc 18 = ∑ _w : V, 2 := by rw [sum_const, card_univ, hV, smul_eq_mul]
        _ < ∑ w : V, H.degree w :=
          sum_lt_sum (fun w _ ↦ hmin w) ⟨v, mem_univ v, Nat.lt_of_le_of_ne (hmin v) (Ne.symm hne)⟩
    omega
  have hΓ_card : Fintype.card H.edges = 6 := by rw [Fintype.card_coe, hcard]
  have hΓ_reg : ∀ e : H.edges, (interGraph H).degree e = 3 :=
    interGraph_degree_eq_three hlin hreg
  by_cases htri : ∃ a b c : H.edges,
      (interGraph H).Adj a b ∧ (interGraph H).Adj b c ∧ (interGraph H).Adj a c
  · right
    rcases prismGraph_iso_of_triangle hΓ_card hΓ_reg htri, interGraph_prismHypergraph_iso with
      ⟨⟨ψ₁⟩, ⟨ψ₂⟩⟩
    exact iso_of_interGraphIso isLinear_prismHypergraph degree_prismHypergraph hlin hreg
      (ψ₂.symm.trans ψ₁)
  · left
    rcases k33Graph_iso_of_triangle_free hΓ_card hΓ_reg htri, interGraph_gridHypergraph_three_iso
      with ⟨⟨ψ₁⟩, ⟨ψ₂⟩⟩
    exact iso_of_interGraphIso (isLinear_gridHypergraph 3) (degree_gridHypergraph (by decide))
      hlin hreg (ψ₂.symm.trans ψ₁)

/-- Minimum-degree formulation of `exists_iso_gridHypergraph_three_or_prismHypergraph`. -/
theorem exists_iso_gridHypergraph_three_or_prismHypergraph_of_minDegree {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {H : UniformHypergraph 3 V} (hV : Fintype.card V = 9)
    (hlin : H.IsLinear) (hmin : 2 ≤ H.minDegree) (hcard : #H.edges = 6) :
    (gridHypergraph 3).IsIso H ∨ prismHypergraph.IsIso H :=
  exists_iso_gridHypergraph_three_or_prismHypergraph hV hlin
    (fun v ↦ hmin.trans (H.minDegree_le_degree v)) hcard

end TwoCoreClassification

/-! ### `7`-Edge linear `3`-uniform `2`-core non-embedding witness -/

section SevenEdgeWitness

private def sevenEdge : Fin 7 → Finset (Fin 9)
  | 0 => {0, 1, 3} | 1 => {1, 2, 4} | 2 => {1, 5, 6} | 3 => {0, 4, 7}
  | 4 => {0, 5, 8} | 5 => {2, 3, 7} | 6 => {2, 6, 8}

private lemma sevenEdge_injective : Function.Injective sevenEdge := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- A concrete `7`-edge linear `3`-uniform `2`-core on `Fin 9` that avoids both the `3 × 3` grid
and the triangular prism. -/
def sevenEdgeLinearTwoCore : UniformHypergraph 3 (Fin 9) where
  edges := {{0, 1, 3}, {1, 2, 4}, {1, 5, 6}, {0, 4, 7}, {0, 5, 8}, {2, 3, 7}, {2, 6, 8}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Definitional unfolding of `sevenEdgeLinearTwoCore`. -/
lemma sevenEdgeLinearTwoCore_def : sevenEdgeLinearTwoCore.edges =
    {{0, 1, 3}, {1, 2, 4}, {1, 5, 6}, {0, 4, 7}, {0, 5, 8}, {2, 3, 7}, {2, 6, 8}} := by rfl

/-- The hyperedge finset of `sevenEdgeLinearTwoCore`. -/
@[simp]
lemma edges_sevenEdgeLinearTwoCore : sevenEdgeLinearTwoCore.edges =
    {{0, 1, 3}, {1, 2, 4}, {1, 5, 6}, {0, 4, 7}, {0, 5, 8}, {2, 3, 7}, {2, 6, 8}} := by rfl

private lemma edges_sevenEdgeLinearTwoCore_eq_image :
    sevenEdgeLinearTwoCore.edges = univ.image sevenEdge := by
  ext e
  simp only [edges_sevenEdgeLinearTwoCore, mem_insert, mem_singleton, mem_image, mem_univ, true_and]
  refine ⟨?_, fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [sevenEdge]⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩]

/-- `sevenEdgeLinearTwoCore` has `7` hyperedges. -/
theorem card_edges_sevenEdgeLinearTwoCore : #sevenEdgeLinearTwoCore.edges = 7 := by
  rw [edges_sevenEdgeLinearTwoCore_eq_image, card_image_of_injective _ sevenEdge_injective,
    card_univ, Fintype.card_fin]

/-- `sevenEdgeLinearTwoCore` is linear. -/
theorem isLinear_sevenEdgeLinearTwoCore : sevenEdgeLinearTwoCore.IsLinear :=
  isLinear_of_edges_eq_image edges_sevenEdgeLinearTwoCore_eq_image (by decide)

/-- Every vertex of `sevenEdgeLinearTwoCore` has degree at least `2`. -/
theorem two_le_minDegree_sevenEdgeLinearTwoCore : 2 ≤ sevenEdgeLinearTwoCore.minDegree := by
  refine le_minDegree_of_forall_le_degree fun v ↦ ?_
  rw [degree_of_edges_eq_image edges_sevenEdgeLinearTwoCore_eq_image sevenEdge_injective]
  fin_cases v <;> decide

private lemma exists_mem_degree_eq_two_sevenEdgeLinearTwoCore :
    ∀ e ∈ sevenEdgeLinearTwoCore.edges, ∃ v ∈ e, sevenEdgeLinearTwoCore.degree v = 2 := by
  intro e he
  rw [edges_sevenEdgeLinearTwoCore_eq_image] at he
  rcases mem_image.mp he with ⟨i, _, rfl⟩
  have hall : ∀ a : Fin 7,
      ∃ v ∈ sevenEdge a, #(univ.filter (fun b : Fin 7 ↦ v ∈ sevenEdge b)) = 2 := by decide
  rcases hall i with ⟨v, hv, hcard⟩
  refine ⟨v, hv, ?_⟩
  rw [degree_of_edges_eq_image edges_sevenEdgeLinearTwoCore_eq_image sevenEdge_injective]
  exact hcard

/-- No `6`-edge `3`-uniform `2`-core on at least `9` vertices embeds into
`sevenEdgeLinearTwoCore`. -/
theorem not_embeds_of_card_edges_eq_six_of_forall_two_le_degree {U : Type*} [Fintype U]
    [DecidableEq U] {F : UniformHypergraph 3 U} (hU : 9 ≤ Fintype.card U)
    (hmin : ∀ u : U, 2 ≤ F.degree u) (hcard : #F.edges = 6) :
    ¬ F.Embeds sevenEdgeLinearTwoCore := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hfinj, by simpa using le_antisymm (by simpa using hemb.card_le) hU⟩
  let S : Finset (Finset (Fin 9)) := F.edges.image (·.image f)
  have hS_sub : S ⊆ sevenEdgeLinearTwoCore.edges := fun _ he' ↦ by
    rcases mem_image.mp he' with ⟨e, heF, rfl⟩; exact (isHom_iff.mp hfhom) e heF
  have hdiff_ne : (sevenEdgeLinearTwoCore.edges \ S).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hS_sub, card_edges_sevenEdgeLinearTwoCore,
      card_image_of_injective F.edges (image_injective hfinj), hcard]
    decide
  rcases hdiff_ne with ⟨e₀, he₀⟩
  rcases mem_sdiff.mp he₀ with ⟨he₀_mem, he₀_notS⟩
  rcases exists_mem_degree_eq_two_sevenEdgeLinearTwoCore e₀ he₀_mem with ⟨v₀, hv₀e₀, hv₀deg⟩
  rcases hf_bij.surjective v₀ with ⟨u₀, hu₀⟩
  let T : Finset (Finset (Fin 9)) := (F.incEdges u₀).image (·.image f)
  have hT_sub : T ⊆ sevenEdgeLinearTwoCore.incEdges v₀ := fun _ he' ↦ by
    rcases mem_image.mp he' with ⟨e, he_inc, rfl⟩
    rcases mem_incEdges_iff.mp he_inc with ⟨heF, hu₀e⟩
    exact mem_incEdges_iff.mpr ⟨(isHom_iff.mp hfhom) e heF, mem_image.mpr ⟨u₀, hu₀e, hu₀⟩⟩
  have he₀_notT : e₀ ∉ T := fun he₀T ↦
    he₀_notS (image_subset_image (by rw [incEdges_def]; exact filter_subset _ _) he₀T)
  have hT_card : #T = F.degree u₀ := by
    rw [card_image_of_injective _ (image_injective hfinj), degree_def]
  have hle : F.degree u₀ + 1 ≤ sevenEdgeLinearTwoCore.degree v₀ := by
    rw [degree_def sevenEdgeLinearTwoCore v₀, ← hT_card, ← card_insert_of_notMem he₀_notT]
    exact card_le_card (insert_subset_iff.mpr ⟨mem_incEdges_iff.mpr ⟨he₀_mem, hv₀e₀⟩, hT_sub⟩)
  have hu₀_ge := hmin u₀
  omega

/-- The `3 × 3` grid `gridHypergraph 3` does not embed into `sevenEdgeLinearTwoCore`. -/
theorem not_embeds_gridHypergraph_three_sevenEdgeLinearTwoCore :
    ¬ (gridHypergraph 3).Embeds sevenEdgeLinearTwoCore :=
  not_embeds_of_card_edges_eq_six_of_forall_two_le_degree
    (by simp) (fun v ↦ (degree_gridHypergraph (r := 3) (by decide) v).ge)
    (card_edges_gridHypergraph (by decide))

/-- The triangular prism `prismHypergraph` does not embed into `sevenEdgeLinearTwoCore`. -/
theorem not_embeds_prismHypergraph_sevenEdgeLinearTwoCore :
    ¬ prismHypergraph.Embeds sevenEdgeLinearTwoCore :=
  not_embeds_of_card_edges_eq_six_of_forall_two_le_degree
    (by simp) (fun v ↦ (degree_prismHypergraph v).ge) card_edges_prismHypergraph

end SevenEdgeWitness

end TauCeti.UniformHypergraph
