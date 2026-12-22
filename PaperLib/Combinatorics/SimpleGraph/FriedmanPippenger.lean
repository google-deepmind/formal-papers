module

public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Tactic.Linarith

/-!
# Vertex Expansion, Friedman–Pippenger Rollbacks, and Large Tree Embeddings

This module develops subset vertex neighborhoods, `(s, K)`-vertex expansion, `(s, D)`-good graph
copies and submodularity of their goodness margin, successive leaf extensions and rollback
preservation of `(s, D)`-goodness, the Friedman–Pippenger extension theorem (Friedman–Pippenger
1987; Draganić–Krivelevich–Nenadov 2022), and the Balogh–Csaba–Pei–Samotij / Haxell large
bounded-degree tree embedding theorem (Haxell 2001; Balogh–Csaba–Pei–Samotij 2010).

## Main declarations

* **Neighborhoods & expansion**: `SimpleGraph.inclusiveNeighbors`, `SimpleGraph.externalNeighbors`,
  `SimpleGraph.inclusiveNeighborsIn`, `SimpleGraph.externalNeighborsIn`,
  `SimpleGraph.inclusiveNeighbors_union`, `SimpleGraph.inclusiveNeighbors_inter_subset`,
  `SimpleGraph.disjoint_externalNeighbors_self`,
  `SimpleGraph.map_subtype_inclusiveNeighbors_induce`,
  `SimpleGraph.map_subtype_externalNeighbors_induce`, `SimpleGraph.IsVertexExpanding`,
  `SimpleGraph.Iso.isVertexExpanding_iff`, `SimpleGraph.isVertexExpanding_induce_iff`.
* **Good copies & submodular margin**: `SimpleGraph.Copy.imageFinset`, `SimpleGraph.Copy.invDegree`,
  `SimpleGraph.Copy.IsGood`, `SimpleGraph.Copy.isGood_iff`, `SimpleGraph.Copy.goodnessMargin`,
  `SimpleGraph.Copy.goodnessMargin_union_add_inter_le`.
* **Leaf extensions & rollbacks**: `SimpleGraph.CanGrowByLeaves`,
  `SimpleGraph.IsSuccessiveLeafExtension`, `SimpleGraph.IsSuccessiveLeafExtension.comp`,
  `SimpleGraph.IsAcyclic.canGrowByLeaves_of_component_connected`,
  `SimpleGraph.IsTree.canGrowByLeaves_singleton`,
  `SimpleGraph.IsTree.isSuccessiveLeafExtension_of_connected`,
  `SimpleGraph.Copy.IsGood.restrict_of_canGrowByLeaves`,
  `SimpleGraph.Copy.IsGood.comp_of_isSuccessiveLeafExtension`.
* **Extension engine, Friedman–Pippenger & BCPS**:
  `SimpleGraph.Copy.IsGood.exists_extendAttachLeaf_isGood`,
  `SimpleGraph.CanGrowByLeaves.exists_isGood_copy`,
  `SimpleGraph.IsSuccessiveLeafExtension.exists_isGood_copy`,
  `SimpleGraph.IsTree.exists_isGood_copy_of_isVertexExpanding`,
  `SimpleGraph.exists_isGood_copy_of_isTree_of_bcps_expansion`,
  `SimpleGraph.nonempty_copy_of_isTree_of_bcps_expansion`,
  `SimpleGraph.isContained_of_isTree_of_bcps_expansion`.
* **Benchmarks & sharpness**: `SimpleGraph.isVertexExpanding_top_of_le`,
  `SimpleGraph.isVertexExpanding_top_fin_eight`, `SimpleGraph.exists_isGood_copy_cycleGraph_four`,
  `SimpleGraph.not_isGood_comp_delete_degree_two`,
  `SimpleGraph.not_isContained_path_five_disjoint_cliques`.

## References

* Michael Krivelevich, *Crowns in pseudo-random graphs and Hamilton cycles in their squares*,
  arXiv:2305.08442 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Subset Neighborhoods -/

section SubsetNeighborhoods
variable {V W : Type*}

/-- Inclusive neighborhood of `X` inside `W`: all `w ∈ W` adjacent in `G` to some `x ∈ X`. -/
noncomputable def inclusiveNeighborsIn (G : SimpleGraph V) (X W : Finset V) : Finset V :=
  @Finset.filter V (fun w ↦ ∃ x ∈ X, G.Adj x w) (Classical.decPred _) W

/-- External neighborhood of `X` inside `W`: all `w ∈ W \ X` adjacent in `G` to some `x ∈ X`. -/
noncomputable def externalNeighborsIn (G : SimpleGraph V) (X W : Finset V) : Finset V :=
  @Finset.filter V (fun w ↦ w ∉ X ∧ ∃ x ∈ X, G.Adj x w) (Classical.decPred _) W

theorem inclusiveNeighborsIn_def (G : SimpleGraph V) (X W : Finset V) :
    G.inclusiveNeighborsIn X W =
      @Finset.filter V (fun w ↦ ∃ x ∈ X, G.Adj x w) (Classical.decPred _) W := rfl
theorem externalNeighborsIn_def (G : SimpleGraph V) (X W : Finset V) :
    G.externalNeighborsIn X W =
      @Finset.filter V (fun w ↦ w ∉ X ∧ ∃ x ∈ X, G.Adj x w) (Classical.decPred _) W := rfl
@[simp, grind =] theorem mem_inclusiveNeighborsIn {G : SimpleGraph V} {X W : Finset V} {w : V} :
    w ∈ G.inclusiveNeighborsIn X W ↔ w ∈ W ∧ ∃ x ∈ X, G.Adj x w := by
  simp [inclusiveNeighborsIn_def]
@[simp, grind =] theorem mem_externalNeighborsIn {G : SimpleGraph V} {X W : Finset V} {w : V} :
    w ∈ G.externalNeighborsIn X W ↔ w ∈ W ∧ w ∉ X ∧ ∃ x ∈ X, G.Adj x w := by
  simp [externalNeighborsIn_def]
@[simp] theorem inclusiveNeighborsIn_empty_left (G : SimpleGraph V) (W : Finset V) :
    G.inclusiveNeighborsIn ∅ W = ∅ := by ext; simp
@[simp] theorem inclusiveNeighborsIn_empty_right (G : SimpleGraph V) (X : Finset V) :
    G.inclusiveNeighborsIn X ∅ = ∅ := by ext; simp
@[simp] theorem externalNeighborsIn_empty_left (G : SimpleGraph V) (W : Finset V) :
    G.externalNeighborsIn ∅ W = ∅ := by ext; simp
@[simp] theorem externalNeighborsIn_empty_right (G : SimpleGraph V) (X : Finset V) :
    G.externalNeighborsIn X ∅ = ∅ := by ext; simp
theorem externalNeighborsIn_eq_sdiff [DecidableEq V] (G : SimpleGraph V) (X W : Finset V) :
    G.externalNeighborsIn X W = G.inclusiveNeighborsIn X W \ X := by
  ext w; simp only [mem_externalNeighborsIn, Finset.mem_sdiff, mem_inclusiveNeighborsIn]; tauto
theorem externalNeighborsIn_subset_inclusiveNeighborsIn (G : SimpleGraph V) (X W : Finset V) :
    G.externalNeighborsIn X W ⊆ G.inclusiveNeighborsIn X W :=
  fun _ hw ↦ mem_inclusiveNeighborsIn.mpr ⟨(mem_externalNeighborsIn.mp hw).1,
    (mem_externalNeighborsIn.mp hw).2.2⟩
theorem disjoint_externalNeighborsIn_self (G : SimpleGraph V) (X W : Finset V) :
    Disjoint (G.externalNeighborsIn X W) X :=
  Finset.disjoint_left.mpr fun _ hw hx ↦ (mem_externalNeighborsIn.mp hw).2.1 hx
@[simp] theorem inclusiveNeighborsIn_union_left [DecidableEq V] (G : SimpleGraph V)
    (X Y W : Finset V) :
    G.inclusiveNeighborsIn (X ∪ Y) W =
      G.inclusiveNeighborsIn X W ∪ G.inclusiveNeighborsIn Y W := by
  ext w; simp [or_and_right, exists_or, and_or_left]
theorem inclusiveNeighborsIn_mono_left {G : SimpleGraph V} {X Y : Finset V} (h : X ⊆ Y)
    (W : Finset V) : G.inclusiveNeighborsIn X W ⊆ G.inclusiveNeighborsIn Y W :=
  fun _ hw ↦ let ⟨hwW, x, hx, hxw⟩ := mem_inclusiveNeighborsIn.mp hw
    mem_inclusiveNeighborsIn.mpr ⟨hwW, x, h hx, hxw⟩

/-- Inclusive neighborhood $\Gamma_G(X)$ of `X : Finset V` in a finite simple graph `G`. -/
noncomputable def inclusiveNeighbors [Fintype V] (G : SimpleGraph V) (X : Finset V) : Finset V :=
  @Finset.filter V (fun v ↦ ∃ x ∈ X, G.Adj x v) (Classical.decPred _) Finset.univ

/-- External neighborhood $N_G(X)$ of `X : Finset V` in a finite simple graph `G`. -/
noncomputable def externalNeighbors [Fintype V] (G : SimpleGraph V) (X : Finset V) : Finset V :=
  @Finset.filter V (fun v ↦ v ∉ X ∧ ∃ x ∈ X, G.Adj x v) (Classical.decPred _) Finset.univ

theorem inclusiveNeighbors_def [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    G.inclusiveNeighbors X =
      @Finset.filter V (fun v ↦ ∃ x ∈ X, G.Adj x v) (Classical.decPred _) Finset.univ := rfl
theorem externalNeighbors_def [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    G.externalNeighbors X =
      @Finset.filter V (fun v ↦ v ∉ X ∧ ∃ x ∈ X, G.Adj x v) (Classical.decPred _) Finset.univ :=
  rfl
@[simp, grind =] theorem mem_inclusiveNeighbors [Fintype V] {G : SimpleGraph V} {X : Finset V}
    {v : V} : v ∈ G.inclusiveNeighbors X ↔ ∃ x ∈ X, G.Adj x v := by simp [inclusiveNeighbors_def]
@[simp, grind =] theorem mem_externalNeighbors [Fintype V] {G : SimpleGraph V} {X : Finset V}
    {v : V} : v ∈ G.externalNeighbors X ↔ v ∉ X ∧ ∃ x ∈ X, G.Adj x v := by
  simp [externalNeighbors_def]
theorem inclusiveNeighbors_eq_filter [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) :
    G.inclusiveNeighbors X = Finset.univ.filter fun v ↦ ∃ x ∈ X, G.Adj x v := by ext; simp
theorem externalNeighbors_eq_filter [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) :
    G.externalNeighbors X = Finset.univ.filter fun v ↦ v ∉ X ∧ ∃ x ∈ X, G.Adj x v := by ext; simp

@[simp] theorem inclusiveNeighborsIn_univ [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    G.inclusiveNeighborsIn X Finset.univ = G.inclusiveNeighbors X := rfl
@[simp] theorem externalNeighborsIn_univ [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    G.externalNeighborsIn X Finset.univ = G.externalNeighbors X := rfl
@[simp] theorem inclusiveNeighbors_empty [Fintype V] (G : SimpleGraph V) :
    G.inclusiveNeighbors ∅ = ∅ := by ext; simp
@[simp] theorem externalNeighbors_empty [Fintype V] (G : SimpleGraph V) :
    G.externalNeighbors ∅ = ∅ := by ext; simp
@[simp] theorem externalNeighbors_univ [Fintype V] (G : SimpleGraph V) :
    G.externalNeighbors Finset.univ = ∅ := by ext; simp
theorem externalNeighbors_eq_sdiff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (X : Finset V) : G.externalNeighbors X = G.inclusiveNeighbors X \ X := by ext v; simp [and_comm]
theorem inclusiveNeighborsIn_eq_inter [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (X W : Finset V) : G.inclusiveNeighborsIn X W = G.inclusiveNeighbors X ∩ W := by
  ext w; simp [and_comm]
theorem externalNeighborsIn_eq_inter [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (X W : Finset V) : G.externalNeighborsIn X W = G.externalNeighbors X ∩ W := by
  ext w; simp only [mem_externalNeighborsIn, Finset.mem_inter, mem_externalNeighbors]; tauto
theorem inclusiveNeighbors_singleton [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : G.inclusiveNeighbors {v} = G.neighborFinset v := by ext w; simp
theorem externalNeighbors_singleton [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : G.externalNeighbors {v} = G.neighborFinset v := by
  ext w; simp only [mem_externalNeighbors, Finset.mem_singleton, exists_eq_left, mem_neighborFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩

/-- Inclusive neighborhood distributes over finite union. -/
@[simp] theorem inclusiveNeighbors_union [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (X Y : Finset V) :
    G.inclusiveNeighbors (X ∪ Y) = G.inclusiveNeighbors X ∪ G.inclusiveNeighbors Y := by
  ext v; simp [or_and_right, exists_or]

theorem inclusiveNeighbors_mono [Fintype V] {G : SimpleGraph V} {X Y : Finset V} (h : X ⊆ Y) :
    G.inclusiveNeighbors X ⊆ G.inclusiveNeighbors Y :=
  G.inclusiveNeighborsIn_mono_left h Finset.univ

/-- Inclusive neighborhood of an intersection lies in the intersection of inclusive
neighborhoods. -/
theorem inclusiveNeighbors_inter_subset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (X Y : Finset V) :
    G.inclusiveNeighbors (X ∩ Y) ⊆ G.inclusiveNeighbors X ∩ G.inclusiveNeighbors Y :=
  Finset.subset_inter (G.inclusiveNeighbors_mono Finset.inter_subset_left)
    (G.inclusiveNeighbors_mono Finset.inter_subset_right)

/-- The external neighborhood of `X` is disjoint from `X`. -/
theorem disjoint_externalNeighbors_self [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    Disjoint (G.externalNeighbors X) X :=
  G.disjoint_externalNeighborsIn_self X Finset.univ

theorem externalNeighbors_subset_inclusiveNeighbors [Fintype V] (G : SimpleGraph V)
    (X : Finset V) : G.externalNeighbors X ⊆ G.inclusiveNeighbors X :=
  G.externalNeighborsIn_subset_inclusiveNeighborsIn X Finset.univ

theorem externalNeighbors_mono_graph [Fintype V] {G G' : SimpleGraph V} (h : G ≤ G')
    (X : Finset V) : G.externalNeighbors X ⊆ G'.externalNeighbors X :=
  fun _ hv ↦ let ⟨hvX, x, hx, hxv⟩ := mem_externalNeighbors.mp hv
    mem_externalNeighbors.mpr ⟨hvX, x, hx, h hxv⟩

theorem Iso.externalNeighbors_map [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (X : Finset V) :
    H.externalNeighbors (X.map e.toEquiv.toEmbedding) =
      (G.externalNeighbors X).map e.toEquiv.toEmbedding := by
  ext w; simp only [mem_externalNeighbors, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨hnot, _, ⟨x, hx, rfl⟩, hxw⟩
    exact ⟨e.symm w, ⟨fun hmem ↦ hnot ⟨e.symm w, hmem, e.apply_symm_apply w⟩, x, hx,
      e.map_rel_iff.mp (by simpa using hxw)⟩, e.apply_symm_apply w⟩
  · rintro ⟨v, ⟨hvX, x, hx, hxv⟩, rfl⟩
    refine ⟨?_, e x, ⟨x, hx, rfl⟩, e.map_rel_iff.mpr hxv⟩
    rintro ⟨v', hv', heq⟩; exact hvX (e.injective heq ▸ hv')

/-- Mapping the inclusive neighborhood in `G.induce (U : Set V)` into `V` recovers
`G.inclusiveNeighborsIn _ U`. -/
theorem map_subtype_inclusiveNeighbors_induce (G : SimpleGraph V) (U : Finset V)
    (X : Finset (U : Set V)) :
    ((G.induce (U : Set V)).inclusiveNeighbors X).map (Function.Embedding.subtype _) =
      G.inclusiveNeighborsIn (X.map (Function.Embedding.subtype _)) U := by
  ext v; simp only [Finset.mem_map, Function.Embedding.subtype_apply, mem_inclusiveNeighbors,
    induce_adj, mem_inclusiveNeighborsIn, Subtype.exists, Finset.mem_coe]
  constructor
  · rintro ⟨u, huU, ⟨x, hxU, hxX, hxu⟩, rfl⟩; exact ⟨huU, x, ⟨x, hxU, hxX, rfl⟩, hxu⟩
  · rintro ⟨hvU, _, ⟨x, hxU, hxX, rfl⟩, hxv⟩; exact ⟨v, hvU, ⟨x, hxU, hxX, hxv⟩, rfl⟩

/-- Mapping the external neighborhood in `G.induce (U : Set V)` into `V` recovers
`G.externalNeighborsIn _ U`. -/
theorem map_subtype_externalNeighbors_induce (G : SimpleGraph V) (U : Finset V)
    (X : Finset (U : Set V)) :
    ((G.induce (U : Set V)).externalNeighbors X).map (Function.Embedding.subtype _) =
      G.externalNeighborsIn (X.map (Function.Embedding.subtype _)) U := by
  ext v; simp only [Finset.mem_map, Function.Embedding.subtype_apply, mem_externalNeighbors,
    induce_adj, mem_externalNeighborsIn, Subtype.exists, Finset.mem_coe]
  constructor
  · rintro ⟨u, huU, ⟨hnot, x, hxU, hxX, hxu⟩, rfl⟩
    refine ⟨huU, ?_, x, ⟨x, hxU, hxX, rfl⟩, hxu⟩
    rintro ⟨_, _, hyX, rfl⟩; exact hnot hyX
  · rintro ⟨hvU, hnot, _, ⟨x, hxU, hxX, rfl⟩, hxv⟩
    exact ⟨v, hvU, ⟨fun hvX ↦ hnot ⟨v, hvU, hvX, rfl⟩, x, hxU, hxX, hxv⟩, rfl⟩

theorem card_externalNeighbors_induce (G : SimpleGraph V) (U : Finset V)
    (X : Finset (U : Set V)) :
    #((G.induce (U : Set V)).externalNeighbors X) =
      #(G.externalNeighborsIn (X.map (Function.Embedding.subtype _)) U) := by
  rw [← map_subtype_externalNeighbors_induce, Finset.card_map]

end SubsetNeighborhoods

/-! ### 2. Vertex Expansion -/

section VertexExpansion
variable {V W : Type*}

/-- A finite simple graph `G` is **`(s, K)`-vertex-expanding** if every `X ⊆ V` with `#X ≤ s`
satisfies `K * #X ≤ #(G.externalNeighbors X)`. -/
def IsVertexExpanding [Fintype V] (G : SimpleGraph V) (s : ℕ) (K : ℝ) : Prop :=
  ∀ X : Finset V, #X ≤ s → K * (#X : ℝ) ≤ (#(G.externalNeighbors X) : ℝ)

theorem isVertexExpanding_def [Fintype V] (G : SimpleGraph V) (s : ℕ) (K : ℝ) :
    G.IsVertexExpanding s K =
      (∀ X : Finset V, #X ≤ s → K * (#X : ℝ) ≤ (#(G.externalNeighbors X) : ℝ)) := rfl
@[grind =] theorem isVertexExpanding_iff [Fintype V] {G : SimpleGraph V} {s : ℕ} {K : ℝ} :
    G.IsVertexExpanding s K ↔
      ∀ X : Finset V, #X ≤ s → K * (#X : ℝ) ≤ (#(G.externalNeighbors X) : ℝ) := Iff.rfl
/-- Vertex expansion is antitone in the subset size bound `s`. -/
theorem IsVertexExpanding.anti_size [Fintype V] {G : SimpleGraph V} {s₁ s₂ : ℕ} {K : ℝ}
    (hG : G.IsVertexExpanding s₂ K) (hs : s₁ ≤ s₂) : G.IsVertexExpanding s₁ K :=
  fun X hX ↦ hG X (hX.trans hs)
/-- Vertex expansion is antitone in the expansion factor `K`. -/
theorem IsVertexExpanding.anti_factor [Fintype V] {G : SimpleGraph V} {s : ℕ} {K₁ K₂ : ℝ}
    (hG : G.IsVertexExpanding s K₂) (hK : K₁ ≤ K₂) : G.IsVertexExpanding s K₁ :=
  fun X hX ↦ (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg #X)).trans (hG X hX)
/-- Vertex expansion is monotone with respect to adding edges to `G`. -/
theorem IsVertexExpanding.mono_graph [Fintype V] {G G' : SimpleGraph V} {s : ℕ} {K : ℝ}
    (hG : G.IsVertexExpanding s K) (hle : G ≤ G') : G'.IsVertexExpanding s K :=
  fun X hX ↦ (hG X hX).trans (Nat.cast_le.mpr (Finset.card_le_card
    (externalNeighbors_mono_graph hle X)))
private theorem Iso.isVertexExpanding_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {s : ℕ} {K : ℝ} (hH : H.IsVertexExpanding s K) :
    G.IsVertexExpanding s K := fun X hX ↦ by
  have hex := hH (X.map e.toEquiv.toEmbedding) ((Finset.card_map _).trans_le hX)
  rwa [Finset.card_map, e.externalNeighbors_map X, Finset.card_map] at hex
/-- Graph isomorphisms preserve and reflect `(s, K)`-vertex expansion. -/
theorem Iso.isVertexExpanding_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {s : ℕ} {K : ℝ} :
    G.IsVertexExpanding s K ↔ H.IsVertexExpanding s K :=
  ⟨e.symm.isVertexExpanding_of_iso, e.isVertexExpanding_of_iso⟩

/-- Characterization of `(s, K)`-vertex expansion on `G.induce (U : Set V)` via
`G.externalNeighborsIn X U` over subsets `X ⊆ U`. -/
theorem isVertexExpanding_induce_iff (G : SimpleGraph V) (U : Finset V) (s : ℕ) (K : ℝ) :
    (G.induce (U : Set V)).IsVertexExpanding s K ↔
      ∀ X : Finset V, X ⊆ U → #X ≤ s → K * (#X : ℝ) ≤ (#(G.externalNeighborsIn X U) : ℝ) := by
  classical
  constructor
  · intro hind X hXU hXs
    let X' : Finset (U : Set V) := X.subtype (· ∈ (U : Set V))
    have hmap : X'.map (Function.Embedding.subtype _) = X := by
      ext v; simp only [X', Finset.mem_map, Finset.mem_subtype, Function.Embedding.subtype_apply,
        Subtype.exists, Finset.mem_coe]
      exact ⟨fun ⟨_, _, hx, heq⟩ ↦ heq ▸ hx, fun hx ↦ ⟨v, hXU hx, hx, rfl⟩⟩
    have hcard : #X' = #X := by rw [← hmap, Finset.card_map]
    have h := hind X' (hcard.trans_le hXs)
    rwa [hcard, card_externalNeighbors_induce, hmap] at h
  · intro h X' hX's
    let X := X'.map (Function.Embedding.subtype _)
    have hXU : X ⊆ U := fun _ hv ↦ let ⟨u, _, heq⟩ := Finset.mem_map.mp hv; heq ▸ u.property
    have hex := h X hXU ((Finset.card_map _).trans_le hX's)
    rwa [Finset.card_map, ← card_externalNeighbors_induce] at hex
end VertexExpansion

/-! ### 3. `(s, D)`-Good Copies and Submodularity of the Goodness Margin -/

namespace Copy
section GoodCopy
variable {W W' V : Type*} {F : SimpleGraph W} {F' : SimpleGraph W'} {G : SimpleGraph V}

/-- The vertex image `φ(W) ⊆ V` of a copy `φ : F.Copy G` of a finite graph `F`. -/
def imageFinset [Fintype W] (φ : F.Copy G) : Finset V := Finset.univ.map φ.toEmbedding

theorem imageFinset_def [Fintype W] (φ : F.Copy G) :
    φ.imageFinset = Finset.univ.map φ.toEmbedding := rfl

@[simp, grind =] theorem mem_imageFinset [Fintype W] {φ : F.Copy G} {v : V} :
    v ∈ φ.imageFinset ↔ ∃ u : W, φ u = v := by simp [imageFinset_def, Copy.toEmbedding]

/-- Every image vertex `φ u` belongs to `φ.imageFinset`. -/
theorem apply_mem_imageFinset [Fintype W] (φ : F.Copy G) (u : W) : φ u ∈ φ.imageFinset :=
  mem_imageFinset.mpr ⟨u, rfl⟩
@[simp] theorem card_imageFinset [Fintype W] (φ : F.Copy G) : #φ.imageFinset = Fintype.card W := by
  simp [imageFinset_def]
theorem imageFinset_comp_iso [Fintype W] [Fintype W'] (φ : F.Copy G) (e : F' ≃g F) :
    (φ.comp e.toCopy).imageFinset = φ.imageFinset := by
  ext v; simp only [mem_imageFinset, comp_apply]
  exact ⟨fun ⟨u', hu'⟩ ↦ ⟨e u', hu'⟩, fun ⟨u, hu⟩ ↦ ⟨e.symm u, by simpa using hu⟩⟩
@[simp] theorem imageFinset_bot [Fintype W] (f : W ↪ V) :
    (Copy.bot f : (⊥ : SimpleGraph W).Copy G).imageFinset = Finset.univ.map f := by
  ext v; simp [Copy.bot]

/-- Pullback degree along `φ : F.Copy G`: equals `F.degree u` when `φ u = v`, and `0` when
`v ∉ φ.imageFinset`. Defined without decidability assumptions via `Set.ncard`. -/
noncomputable def invDegree (φ : F.Copy G) (v : V) : ℕ :=
  @dite ℕ (∃ u : W, φ u = v) (Classical.dec _) (fun h ↦ (F.neighborSet h.choose).ncard) fun _ ↦ 0

theorem invDegree_def (φ : F.Copy G) (v : V) :
    φ.invDegree v =
      @dite ℕ (∃ u : W, φ u = v) (Classical.dec _)
        (fun h ↦ (F.neighborSet h.choose).ncard) (fun _ ↦ 0) := rfl
theorem invDegree_apply_ncard (φ : F.Copy G) (u : W) :
    φ.invDegree (φ u) = (F.neighborSet u).ncard := by
  have hex : ∃ u' : W, φ u' = φ u := ⟨u, rfl⟩
  simp [invDegree_def, hex, φ.injective hex.choose_spec]
@[simp] theorem invDegree_apply [Fintype W] [DecidableRel F.Adj] (φ : F.Copy G) (u : W) :
    φ.invDegree (φ u) = F.degree u := by rw [invDegree_apply_ncard, ncard_neighborSet]
theorem invDegree_of_notMem [Fintype W] {φ : F.Copy G} {v : V} (hv : v ∉ φ.imageFinset) :
    φ.invDegree v = 0 := by
  have hnot : ¬∃ u : W, φ u = v := by rwa [mem_imageFinset] at hv
  simp [invDegree_def, hnot]
theorem invDegree_eq_sum [Fintype W] [DecidableEq V] [DecidableRel F.Adj] (φ : F.Copy G)
    (v : V) : φ.invDegree v = ∑ u : W, if φ u = v then F.degree u else 0 := by
  by_cases hv : v ∈ φ.imageFinset
  · obtain ⟨u, rfl⟩ := mem_imageFinset.mp hv
    symm
    rw [Finset.sum_eq_single u
      (fun u' _ hne ↦ by simp only [ite_eq_right_iff]; exact fun h ↦ (hne (φ.injective h)).elim)
      (fun h ↦ (h (Finset.mem_univ u)).elim), invDegree_apply]
    simp
  · rw [invDegree_of_notMem hv, Finset.sum_eq_zero]
    intro u _; have hne : φ u ≠ v := fun h ↦ hv (h ▸ φ.apply_mem_imageFinset u); simp [hne]
@[simp] theorem invDegree_bot (f : W ↪ V) (v : V) :
    (Copy.bot f : (⊥ : SimpleGraph W).Copy G).invDegree v = 0 := by
  by_cases hv : ∃ u : W, (Copy.bot f : (⊥ : SimpleGraph W).Copy G) u = v
  · obtain ⟨u, rfl⟩ := hv; rw [invDegree_apply_ncard]; simp
  · simp [invDegree_def, hv]
theorem invDegree_comp_iso (φ : F.Copy G) (e : F' ≃g F) (v : V) :
    (φ.comp e.toCopy).invDegree v = φ.invDegree v := by
  by_cases hv : ∃ u : W, φ u = v
  · obtain ⟨u, rfl⟩ := hv
    have heq : φ u = (φ.comp e.toCopy) (e.symm u) := by simp
    rw [heq, invDegree_apply_ncard, comp_apply]
    change (F'.neighborSet (e.symm u)).ncard = φ.invDegree (φ (e (e.symm u)))
    rw [e.apply_symm_apply, invDegree_apply_ncard,
      ← Set.ncard_image_of_injective _ e.injective]
    congr 1; ext w; simp only [Set.mem_image, mem_neighborSet]
    exact ⟨fun ⟨w', hw', hww'⟩ ↦ hww' ▸ by simpa using (e.map_rel_iff).mpr hw',
      fun hw ↦ ⟨e.symm w, by simpa using (e.symm.map_rel_iff).mpr hw, e.apply_symm_apply w⟩⟩
  · have hv' : ¬∃ u' : W', (φ.comp e.toCopy) u' = v := fun ⟨u', hu'⟩ ↦ hv ⟨e u', hu'⟩
    simp only [invDegree_def, hv, hv', ↓reduceDIte]

/-- The integer **`D`-goodness margin** $f_{\varphi, D}(X)$ of a copy `φ : F.Copy G` at `X`. -/
noncomputable def goodnessMargin [Fintype W] [Fintype V] (φ : F.Copy G) (D : ℕ)
    (X : Finset V) : ℤ := by
  classical
  exact (#(G.inclusiveNeighbors X \ φ.imageFinset) : ℤ) -
    ∑ v ∈ X, ((D : ℤ) - (φ.invDegree v : ℤ)) - (#(φ.imageFinset ∩ X) : ℤ)

theorem goodnessMargin_def [Fintype W] [Fintype V] (φ : F.Copy G) (D : ℕ) (X : Finset V) :
    φ.goodnessMargin D X = by
      classical
      exact (#(G.inclusiveNeighbors X \ φ.imageFinset) : ℤ) -
        ∑ v ∈ X, ((D : ℤ) - (φ.invDegree v : ℤ)) - (#(φ.imageFinset ∩ X) : ℤ) := rfl
theorem goodnessMargin_eq [Fintype W] [Fintype V] [DecidableEq V] (φ : F.Copy G) (D : ℕ)
    (X : Finset V) :
    φ.goodnessMargin D X =
      (#(G.inclusiveNeighbors X \ φ.imageFinset) : ℤ) -
        ∑ v ∈ X, ((D : ℤ) - (φ.invDegree v : ℤ)) - (#(φ.imageFinset ∩ X) : ℤ) := by
  rw [goodnessMargin_def]; congr!
/-- The goodness margin of the empty vertex subset vanishes. -/
@[simp] theorem goodnessMargin_empty [Fintype W] [Fintype V] (φ : F.Copy G) (D : ℕ) :
    φ.goodnessMargin D ∅ = 0 := by classical simp [goodnessMargin_eq]

/-- **Submodularity of the goodness margin** across union and intersection for all `X, Y ⊆ V`. -/
theorem goodnessMargin_union_add_inter_le [Fintype W] [Fintype V] [DecidableEq V]
    (φ : F.Copy G) (D : ℕ) (X Y : Finset V) :
    φ.goodnessMargin D (X ∪ Y) + φ.goodnessMargin D (X ∩ Y) ≤
      φ.goodnessMargin D X + φ.goodnessMargin D Y := by
  let I := φ.imageFinset; let A := G.inclusiveNeighbors X \ I; let B := G.inclusiveNeighbors Y \ I
  have hunion : G.inclusiveNeighbors (X ∪ Y) \ I = A ∪ B := by
    rw [inclusiveNeighbors_union, Finset.union_sdiff_distrib]
  have hinter : G.inclusiveNeighbors (X ∩ Y) \ I ⊆ A ∩ B := fun v hv ↦ by
    obtain ⟨hvN, hvI⟩ := Finset.mem_sdiff.mp hv
    have hvXY := Finset.mem_inter.mp (G.inclusiveNeighbors_inter_subset X Y hvN)
    exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvXY.1, hvI⟩,
      Finset.mem_sdiff.mpr ⟨hvXY.2, hvI⟩⟩
  have hcard_nbr : (#(G.inclusiveNeighbors (X ∪ Y) \ I) : ℤ) +
      (#(G.inclusiveNeighbors (X ∩ Y) \ I) : ℤ) ≤ (#A : ℤ) + (#B : ℤ) := by
    have h1 := Finset.card_le_card hinter; have h2 := Finset.card_union_add_card_inter A B
    rw [hunion]; omega
  have hsum_mod : (∑ v ∈ X ∪ Y, ((D : ℤ) - (φ.invDegree v : ℤ))) +
      (∑ v ∈ X ∩ Y, ((D : ℤ) - (φ.invDegree v : ℤ))) =
      (∑ v ∈ X, ((D : ℤ) - (φ.invDegree v : ℤ))) +
      (∑ v ∈ Y, ((D : ℤ) - (φ.invDegree v : ℤ))) := Finset.sum_union_inter
  have hinter_mod : (#(I ∩ (X ∪ Y)) : ℤ) + (#(I ∩ (X ∩ Y)) : ℤ) =
      (#(I ∩ X) : ℤ) + (#(I ∩ Y) : ℤ) := by
    have hI1 : I ∩ (X ∪ Y) = (I ∩ X) ∪ (I ∩ Y) := Finset.inter_union_distrib_left I X Y
    have hI2 : I ∩ (X ∩ Y) = (I ∩ X) ∩ (I ∩ Y) := by ext; simp [and_left_comm]
    have h3 := Finset.card_union_add_card_inter (I ∩ X) (I ∩ Y); rw [hI1, hI2]; omega
  simp only [goodnessMargin_eq, I, A, B] at hcard_nbr hsum_mod hinter_mod ⊢; linarith

/-- A copy `φ : F.Copy G` is **`(s, D)`-good** in `G` if `F` has maximum degree at most `D` and
every `X : Finset V` with `#X ≤ s` has nonnegative goodness margin. -/
def IsGood [Fintype W] [Fintype V] (φ : F.Copy G) (s D : ℕ) : Prop := by
  classical
  exact (∀ u : W, F.degree u ≤ D) ∧
    ∀ X : Finset V, #X ≤ s →
      ∑ v ∈ X, (D - φ.invDegree v) + #(φ.imageFinset ∩ X) ≤
        #(G.inclusiveNeighbors X \ φ.imageFinset)

theorem isGood_def [Fintype W] [Fintype V] (φ : F.Copy G) (s D : ℕ) :
    φ.IsGood s D = by
      classical
      exact (∀ u : W, F.degree u ≤ D) ∧
        ∀ X : Finset V, #X ≤ s →
          ∑ v ∈ X, (D - φ.invDegree v) + #(φ.imageFinset ∩ X) ≤
            #(G.inclusiveNeighbors X \ φ.imageFinset) := rfl

/-- Characterization of `SimpleGraph.Copy.IsGood` under caller decidability instances. -/
@[grind =] theorem isGood_iff [Fintype W] [Fintype V] [DecidableRel F.Adj] [DecidableEq V]
    {φ : F.Copy G} {s D : ℕ} :
    φ.IsGood s D ↔
      (∀ u : W, F.degree u ≤ D) ∧
        ∀ X : Finset V, #X ≤ s →
          ∑ v ∈ X, (D - φ.invDegree v) + #(φ.imageFinset ∩ X) ≤
            #(G.inclusiveNeighbors X \ φ.imageFinset) := by rw [isGood_def]; congr!

theorem IsGood.invDegree_le [Fintype W] [Fintype V] {φ : F.Copy G} {s D : ℕ}
    (hφ : φ.IsGood s D) (v : V) : φ.invDegree v ≤ D := by
  classical
  rw [isGood_iff] at hφ
  by_cases hv : v ∈ φ.imageFinset
  · obtain ⟨u, rfl⟩ := mem_imageFinset.mp hv; simpa using hφ.1 u
  · simp [invDegree_of_notMem hv]
theorem IsGood.degree_le [Fintype W] [Fintype V] [DecidableRel F.Adj] {φ : F.Copy G} {s D : ℕ}
    (hφ : φ.IsGood s D) (u : W) : F.degree u ≤ D := by
  classical
  exact (isGood_iff.mp hφ).1 u
theorem IsGood.anti_size [Fintype W] [Fintype V] {φ : F.Copy G} {s₁ s₂ D : ℕ}
    (hφ : φ.IsGood s₂ D) (hs : s₁ ≤ s₂) : φ.IsGood s₁ D := by
  classical
  rw [isGood_iff] at hφ ⊢; exact ⟨hφ.1, fun X hX ↦ hφ.2 X (hX.trans hs)⟩

/-- Equivalence between `φ.IsGood s D` and nonnegativity of `φ.goodnessMargin D X` for `#X ≤ s`. -/
theorem isGood_iff_goodnessMargin_nonneg [Fintype W] [Fintype V] [DecidableRel F.Adj]
    {φ : F.Copy G} {s D : ℕ} :
    φ.IsGood s D ↔
      (∀ u : W, F.degree u ≤ D) ∧ ∀ X : Finset V, #X ≤ s → 0 ≤ φ.goodnessMargin D X := by
  classical
  rw [isGood_iff]
  refine and_congr_right fun hdeg ↦ forall₂_congr fun X _ ↦ ?_
  have hinv : ∀ v ∈ X, φ.invDegree v ≤ D := fun v _ ↦ by
    by_cases hv : v ∈ φ.imageFinset
    · obtain ⟨u, rfl⟩ := mem_imageFinset.mp hv; simpa using hdeg u
    · simp [invDegree_of_notMem hv]
  have hcast : ((∑ v ∈ X, (D - φ.invDegree v) : ℕ) : ℤ) =
      ∑ v ∈ X, ((D : ℤ) - (φ.invDegree v : ℤ)) := by
    push_cast; exact Finset.sum_congr rfl fun v hv ↦ Int.ofNat_sub (hinv v hv)
  rw [goodnessMargin_eq, ← hcast]; omega

theorem isGood_comp_iso_iff [Fintype W] [Fintype W'] [Fintype V] (φ : F.Copy G) (e : F' ≃g F)
    {s D : ℕ} : (φ.comp e.toCopy).IsGood s D ↔ φ.IsGood s D := by
  classical
  rw [isGood_iff, isGood_iff, imageFinset_comp_iso]
  refine and_congr ?_ (forall₂_congr fun X _ ↦ ?_)
  · refine ⟨fun h u ↦ ?_, fun h u' ↦ ?_⟩
    · have hu := h (e.symm u); rwa [← e.degree_eq (e.symm u), e.apply_symm_apply] at hu
    · rw [← e.degree_eq u']; exact h (e u')
  · have hsum : ∑ v ∈ X, (D - (φ.comp e.toCopy).invDegree v) = ∑ v ∈ X, (D - φ.invDegree v) :=
      Finset.sum_congr rfl fun v _ ↦ by rw [invDegree_comp_iso]
    rw [hsum]

theorem isGood_bot_iff [Fintype W] [Fintype V] [DecidableEq V] (f : W ↪ V) {s D : ℕ} :
    (Copy.bot f : (⊥ : SimpleGraph W).Copy G).IsGood s D ↔
      ∀ X : Finset V, #X ≤ s →
        D * #X + #(Finset.univ.map f ∩ X) ≤ #(G.inclusiveNeighbors X \ Finset.univ.map f) := by
  rw [isGood_iff]; simp [mul_comm]

end GoodCopy
end Copy

/-! ### 4. Successive Leaf Additions and Tree/Forest Peeling -/

section LeafExtensions
variable {W W' W'' : Type*}

/-- `CanGrowByLeaves F S T` holds when `T : Finset W` is obtained from `S : Finset W` by finitely
many steps adding a new vertex `w ∉ Tᵢ` with a unique neighbor `u ∈ Tᵢ` in `F`. -/
inductive CanGrowByLeaves (F : SimpleGraph W) : Finset W → Finset W → Prop
  | refl (S : Finset W) : CanGrowByLeaves F S S
  | consLeaf {S T : Finset W} {u w : W} (hgrow : CanGrowByLeaves F S T)
      (hu : u ∈ T) (hw : w ∉ T) (hadj : F.Adj u w) (huniq : ∀ x ∈ T, F.Adj x w → x = u) :
      CanGrowByLeaves F S (T.cons w hw)

/-- Leaf-addition constructor for `SimpleGraph.CanGrowByLeaves` phrased with `insert w T`. -/
theorem CanGrowByLeaves.addLeaf [DecidableEq W] {F : SimpleGraph W} {S T : Finset W} {u w : W}
    (hgrow : CanGrowByLeaves F S T) (hu : u ∈ T) (hw : w ∉ T) (hadj : F.Adj u w)
    (huniq : ∀ x ∈ T, F.Adj x w → x = u) : CanGrowByLeaves F S (insert w T) :=
  Finset.cons_eq_insert w T hw ▸ hgrow.consLeaf hu hw hadj huniq

theorem CanGrowByLeaves.subset {F : SimpleGraph W} {S T : Finset W}
    (h : CanGrowByLeaves F S T) : S ⊆ T := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | consLeaf _ _ hw _ _ ih => exact ih.trans (Finset.subset_cons hw)
theorem CanGrowByLeaves.card_le {F : SimpleGraph W} {S T : Finset W}
    (h : CanGrowByLeaves F S T) : #S ≤ #T := Finset.card_le_card h.subset
/-- Transitivity of successive leaf growth across finite vertex subsets. -/
theorem CanGrowByLeaves.trans {F : SimpleGraph W} {R S T : Finset W}
    (h₁ : CanGrowByLeaves F R S) (h₂ : CanGrowByLeaves F S T) : CanGrowByLeaves F R T := by
  induction h₂ with
  | refl => exact h₁
  | consLeaf _ hu hw hadj huniq ih => exact ih.consLeaf hu hw hadj huniq

/-- Induced graph embeddings map leaf-growth derivations forward. -/
theorem CanGrowByLeaves.map_embedding {F : SimpleGraph W} {F' : SimpleGraph W'} (ι : F ↪g F')
    {S T : Finset W} (h : CanGrowByLeaves F S T) :
    CanGrowByLeaves F' (S.map ι.toEmbedding) (T.map ι.toEmbedding) := by
  induction h with
  | refl => exact .refl _
  | @consLeaf T₀ u w _ hu hw hadj huniq ih =>
    have hw' : ι w ∉ T₀.map ι.toEmbedding := by
      rw [Finset.mem_map]; rintro ⟨x, hx, heq⟩; exact hw (ι.injective heq ▸ hx)
    have hcons : (T₀.cons w hw).map ι.toEmbedding = (T₀.map ι.toEmbedding).cons (ι w) hw' := by
      ext y; simp
    rw [hcons]
    refine ih.consLeaf (Finset.mem_map_of_mem ι.toEmbedding hu) hw' (ι.map_rel_iff.mpr hadj) ?_
    intro y hy hadj'; obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact congrArg ι (huniq x hx (ι.map_rel_iff.mp hadj'))

/-- An induced graph embedding `ι : F ↪g F'` between finite graphs is a **successive leaf
extension** if `Finset.univ` grows by leaves in `F'` from `Finset.univ.map ι.toEmbedding`. -/
def IsSuccessiveLeafExtension [Fintype W] [Fintype W'] {F : SimpleGraph W} {F' : SimpleGraph W'}
    (ι : F ↪g F') : Prop :=
  CanGrowByLeaves F' (Finset.univ.map ι.toEmbedding) Finset.univ

theorem isSuccessiveLeafExtension_def [Fintype W] [Fintype W'] {F : SimpleGraph W}
    {F' : SimpleGraph W'} (ι : F ↪g F') :
    IsSuccessiveLeafExtension ι =
      CanGrowByLeaves F' (Finset.univ.map ι.toEmbedding) Finset.univ := rfl
@[simp, grind =] theorem isSuccessiveLeafExtension_iff [Fintype W] [Fintype W']
    {F : SimpleGraph W} {F' : SimpleGraph W'} {ι : F ↪g F'} :
    IsSuccessiveLeafExtension ι ↔
      CanGrowByLeaves F' (Finset.univ.map ι.toEmbedding) Finset.univ := Iff.rfl
/-- The identity graph embedding is a successive leaf extension. -/
theorem IsSuccessiveLeafExtension.refl [Fintype W] (F : SimpleGraph W) :
    IsSuccessiveLeafExtension (Embedding.refl : F ↪g F) := by
  rw [isSuccessiveLeafExtension_iff]
  have huniv : Finset.univ.map (Embedding.refl : F ↪g F).toEmbedding = Finset.univ := by ext; simp
  rw [huniv]; exact .refl _
theorem IsSuccessiveLeafExtension.of_iso [Fintype W] [Fintype W'] {F : SimpleGraph W}
    {F' : SimpleGraph W'} (e : F ≃g F') : IsSuccessiveLeafExtension e.toEmbedding := by
  rw [isSuccessiveLeafExtension_iff]
  have huniv : Finset.univ.map e.toEmbedding.toEmbedding = Finset.univ := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact ⟨e.symm x, e.apply_symm_apply x⟩
  rw [huniv]; exact .refl _

/-- Successive leaf extensions are closed under composition. -/
theorem IsSuccessiveLeafExtension.comp [Fintype W] [Fintype W'] [Fintype W'']
    {F : SimpleGraph W} {F' : SimpleGraph W'} {F'' : SimpleGraph W''}
    {ι₁ : F ↪g F'} {ι₂ : F' ↪g F''}
    (h₁ : IsSuccessiveLeafExtension ι₁) (h₂ : IsSuccessiveLeafExtension ι₂) :
    IsSuccessiveLeafExtension (ι₂.comp ι₁) := by
  rw [isSuccessiveLeafExtension_iff] at h₁ h₂ ⊢
  have hmap : (Finset.univ.map ι₁.toEmbedding).map ι₂.toEmbedding =
      Finset.univ.map (ι₂.comp ι₁).toEmbedding := by ext; simp
  exact (hmap ▸ h₁.map_embedding ι₂).trans h₂

private lemma walk_exists_step_mem_notMem {F : SimpleGraph W} {S : Finset W} {a b : W}
    (p : F.Walk a b) (ha : a ∈ S) (hb : b ∉ S) : ∃ u ∈ S, ∃ w ∉ S, F.Adj u w := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons a c _ hadj _ ih => if hc : c ∈ S then exact ih hc hb else exact ⟨a, ha, c, hc, hadj⟩

/-- **Forest leaf-growth criterion**: if `F` is a finite acyclic graph and `S : Finset W` meets
every connected component of `F` and induces a connected subgraph on each component of `F`, then
`Finset.univ` grows from `S` by leaves in `F`. -/
theorem IsAcyclic.canGrowByLeaves_of_component_connected [Fintype W] {F : SimpleGraph W}
    (hF : F.IsAcyclic) {S : Finset W} (hreach : ∀ z : W, ∃ s ∈ S, F.Reachable s z)
    (hconn : ∀ u (hu : u ∈ S) x (hx : x ∈ S), F.Reachable u x →
      (F.induce (S : Set W)).Reachable ⟨u, hu⟩ ⟨x, hx⟩) :
    CanGrowByLeaves F S Finset.univ := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card W - #S = k := ⟨_, rfl⟩
  induction k generalizing S with
  | zero =>
    have hle := Finset.card_le_univ S
    exact Finset.eq_univ_of_card S (by omega) ▸ .refl S
  | succ k ih =>
    have huniv : #(Finset.univ : Finset W) = Fintype.card W := Finset.card_univ
    obtain ⟨z, -, hzS⟩ : ∃ z ∈ (Finset.univ : Finset W), z ∉ S :=
      Finset.exists_mem_notMem_of_card_lt_card (by omega)
    obtain ⟨s, hsS, ⟨p⟩⟩ := hreach z
    obtain ⟨u, huS, w, hwS, hadj⟩ := walk_exists_step_mem_notMem p hsS hzS
    let embS : F.induce (S : Set W) ↪g F := Embedding.induce (S : Set W)
    have huniq : ∀ x ∈ S, F.Adj x w → x = u := by
      intro x hxS hadj_xw
      obtain ⟨q₀⟩ := hconn u huS x hxS (hadj.reachable.trans hadj_xw.symm.reachable)
      let q₁ := q₀.toPath
      have hq : (q₁.val.map embS.toHom).IsPath := q₁.property.map embS.injective
      have hw_not_supp : w ∉ (q₁.val.map embS.toHom).support := fun hwq ↦ by
        rw [Walk.support_map, List.mem_map] at hwq
        obtain ⟨y₀, _, rfl⟩ := hwq; exact hwS y₀.property
      have hp' : (Walk.cons (h := hadj.symm) (q₁.val.map embS.toHom)).IsPath := hq.cons hw_not_supp
      exact (hF.eq_snd_of_adj_start hp' hadj_xw.symm (Walk.end_mem_support _)).trans
        (Walk.snd_cons _ _)
    let S' := S.cons w hwS
    have hstep : CanGrowByLeaves F S S' := (CanGrowByLeaves.refl S).consLeaf huS hwS hadj huniq
    have hreach' : ∀ z' : W, ∃ s' ∈ S', F.Reachable s' z' := fun z' ↦
      let ⟨s', hs', hr⟩ := hreach z'; ⟨s', Finset.mem_cons_of_mem hs', hr⟩
    let homSub : F.induce (S : Set W) →g F.induce (S' : Set W) :=
      ⟨fun v ↦ ⟨v.val, Finset.mem_cons_of_mem v.property⟩, fun h ↦ h⟩
    have liftS : ∀ {x y : W} (hx : x ∈ S) (hy : y ∈ S),
        (F.induce (S : Set W)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ →
        (F.induce (S' : Set W)).Reachable ⟨x, Finset.mem_cons_of_mem hx⟩
          ⟨y, Finset.mem_cons_of_mem hy⟩ := fun _ _ ⟨r⟩ ↦ ⟨r.map homSub⟩
    have hw_adj_u : (F.induce (S' : Set W)).Adj ⟨w, Finset.mem_cons_self w S⟩
        ⟨u, Finset.mem_cons_of_mem huS⟩ := hadj.symm
    have hcardS' : #S' = #S + 1 := Finset.card_cons hwS
    refine hstep.trans (ih hreach' (fun a ha b hb hab ↦ ?_) (by omega))
    rcases Finset.mem_cons.mp ha with rfl | haS <;> rcases Finset.mem_cons.mp hb with rfl | hbS
    · exact Reachable.rfl
    · exact hw_adj_u.reachable.trans (liftS huS hbS (hconn u huS b hbS (hadj.reachable.trans hab)))
    · exact (liftS haS huS (hconn a haS u huS (hab.trans hadj.symm.reachable))).trans
        hw_adj_u.symm.reachable
    · exact liftS haS hbS (hconn a haS b hbS hab)

/-- If `F` is a finite forest and `S` contains one root in each connected component of `F`, then
`Finset.univ` grows from `S` by leaves in `F`. -/
theorem IsAcyclic.canGrowByLeaves_of_pairwise_not_reachable [Fintype W] {F : SimpleGraph W}
    (hF : F.IsAcyclic) {S : Finset W} (hreach : ∀ z : W, ∃ s ∈ S, F.Reachable s z)
    (hdisj : ∀ u ∈ S, ∀ v ∈ S, F.Reachable u v → u = v) :
    CanGrowByLeaves F S Finset.univ :=
  hF.canGrowByLeaves_of_component_connected hreach fun u hu x hx hux ↦ by
    cases hdisj u hu x hx hux; exact Reachable.rfl

/-- If `T` is a finite tree and `S : Finset W` induces a connected subgraph of `T`, then
`Finset.univ` grows from `S` by leaves in `T`. -/
theorem IsTree.canGrowByLeaves_of_connected_induce [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) {S : Finset W} (hconn : (T.induce (S : Set W)).Connected) :
    CanGrowByLeaves T S Finset.univ := by
  obtain ⟨⟨r, hr⟩⟩ := hconn.nonempty
  exact hT.isAcyclic.canGrowByLeaves_of_component_connected
    (fun z ↦ ⟨r, hr, hT.connected r z⟩) fun u hu x hx _ ↦ hconn ⟨u, hu⟩ ⟨x, hx⟩

/-- **Finite-tree peeling / leaf growth**: for any finite tree `T` and any root `r : W`,
`Finset.univ` grows from `{r}` by leaves in `T`. -/
theorem IsTree.canGrowByLeaves_singleton [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    (r : W) : CanGrowByLeaves T {r} Finset.univ := by
  let S₀ : Finset W := {r}
  have : Subsingleton (S₀ : Set W) := ⟨fun a b ↦ Subtype.ext
    ((Finset.mem_singleton.mp a.property).trans (Finset.mem_singleton.mp b.property).symm)⟩
  have : Nonempty (S₀ : Set W) := ⟨⟨r, Finset.mem_singleton_self r⟩⟩
  exact hT.canGrowByLeaves_of_connected_induce .of_subsingleton

/-- Every induced graph embedding from a connected finite graph into a finite tree is a successive
leaf extension. -/
theorem IsTree.isSuccessiveLeafExtension_of_connected [Fintype W] [Fintype W']
    {T₀ : SimpleGraph W} {T : SimpleGraph W'} (hT : T.IsTree) (hT₀ : T₀.Connected)
    (ι : T₀ ↪g T) : IsSuccessiveLeafExtension ι := by
  rw [isSuccessiveLeafExtension_iff]
  let S := Finset.univ.map ι.toEmbedding
  let eIso : T₀ ≃g T.induce (S : Set W') :=
    { toFun := fun u ↦ ⟨ι u, Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩⟩
      invFun := fun v ↦ (Finset.mem_map.mp v.property).choose
      left_inv := fun u ↦ ι.injective (Finset.mem_map.mp
        (Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩)).choose_spec.2
      right_inv := fun v ↦ Subtype.ext (Finset.mem_map.mp v.property).choose_spec.2
      map_rel_iff' := ι.map_rel_iff }
  exact hT.canGrowByLeaves_of_connected_induce (eIso.connected_iff.mp hT₀)

end LeafExtensions

/-! ### 5. Leaf Attachment Bridges and the Rollback Lemma -/

section AttachLeafAndRollback
variable {W W' V : Type*}

/-- Canonical induced graph embedding `Option.some : F ↪g F.adjoinLeaf u₀`. -/
def attachLeafEmbedding (F : SimpleGraph W) (u₀ : W) : F ↪g F.adjoinLeaf u₀ where
  toFun := Option.some; inj' := Option.some_injective W; map_rel_iff' := Iff.rfl
@[simp] theorem attachLeafEmbedding_apply (F : SimpleGraph W) (u₀ u : W) :
    F.attachLeafEmbedding u₀ u = some u := rfl
theorem isSuccessiveLeafExtension_attachLeafEmbedding [Fintype W] (F : SimpleGraph W) (u₀ : W) :
    IsSuccessiveLeafExtension (F.attachLeafEmbedding u₀) := by
  rw [isSuccessiveLeafExtension_iff]
  let S : Finset (Option W) := Finset.univ.map (F.attachLeafEmbedding u₀).toEmbedding
  have hnone : (none : Option W) ∉ S := by simp [S, attachLeafEmbedding]
  have hsome : some u₀ ∈ S := Finset.mem_map.mpr ⟨u₀, Finset.mem_univ u₀, rfl⟩
  have huniv : S.cons none hnone = Finset.univ := by
    ext x; cases x <;> simp [S, attachLeafEmbedding]
  rw [← huniv]; refine (CanGrowByLeaves.refl S).consLeaf hsome hnone (by simp) ?_
  intro x hx hadj; obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hx
  exact congrArg Option.some ((F.attachLeaf_adj_some_none u₀ u).mp hadj)
theorem degree_attachLeaf_some [Fintype W] [DecidableEq W] (F : SimpleGraph W)
    [DecidableRel F.Adj] (u₀ u : W) :
    (F.adjoinLeaf u₀).degree (some u) = F.degree u + if u = u₀ then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  by_cases hu : u = u₀
  · subst hu
    have hset : (F.adjoinLeaf u).neighborFinset (some u) =
        insert none ((F.neighborFinset u).map ⟨Option.some, Option.some_injective W⟩) := by
      ext z; cases z <;> simp
    have hnot : (none : Option W) ∉
        (F.neighborFinset u).map ⟨Option.some, Option.some_injective W⟩ := by simp
    rw [hset, Finset.card_insert_of_notMem hnot, Finset.card_map]; simp
  · have hset : (F.adjoinLeaf u₀).neighborFinset (some u) =
        (F.neighborFinset u).map ⟨Option.some, Option.some_injective W⟩ := by
      ext z; cases z <;> simp [hu]
    rw [hset, Finset.card_map]; simp [hu]

/-- Inclusion copy between induced subgraphs on nested vertex finsets `S ⊆ T`. -/
def induceCopyOfSubset (F : SimpleGraph W) {S T : Finset W} (h : S ⊆ T) :
    (F.induce (S : Set W)).Copy (F.induce (T : Set W)) :=
  ⟨⟨fun x ↦ ⟨x.val, h x.property⟩, fun hadj ↦ hadj⟩, fun a b heq ↦ by
    change (⟨a.val, h a.property⟩ : (T : Set W)) = ⟨b.val, h b.property⟩ at heq
    exact Subtype.ext (Subtype.mk.inj heq)⟩
/-- Evaluation of `SimpleGraph.induceCopyOfSubset` on a subtype element `x`. -/
theorem induceCopyOfSubset_apply (F : SimpleGraph W) {S T : Finset W} (h : S ⊆ T)
    (x : S) : F.induceCopyOfSubset h x = ⟨x.val, h x.property⟩ := rfl

private noncomputable def induceConsLeafIso {F' : SimpleGraph W'} {T : Finset W'} {u w : W'}
    (hu : u ∈ T) (hw : w ∉ T) (hadj : F'.Adj u w) (huniq : ∀ x ∈ T, F'.Adj x w → x = u) :
    (F'.induce (T : Set W')).adjoinLeaf ⟨u, hu⟩ ≃g F'.induce (T.cons w hw : Set W') := by
  classical
  refine
    { toFun := fun | none => ⟨w, Finset.mem_cons_self w T⟩
                   | some x => ⟨x.val, Finset.mem_cons_of_mem x.property⟩
      invFun := fun y ↦ if hyw : y.val = w then none
                        else some ⟨y.val, (Finset.mem_cons.mp y.property).resolve_left hyw⟩
      left_inv := fun | none => by simp
                      | some x => by have hxw : x.val ≠ w := fun h ↦ hw (h ▸ x.property); simp [hxw]
      right_inv := fun y ↦ by by_cases hyw : y.val = w <;> (ext; simp [hyw])
      map_rel_iff' := fun {a b} ↦ ?_ }
  cases a with
  | none =>
    cases b with
    | none => simp
    | some y =>
      simp only [attachLeaf_adj_none_some, Subtype.ext_iff, induce_adj]
      exact ⟨fun h ↦ huniq y.val y.property h.symm, fun h ↦ h ▸ hadj.symm⟩
  | some x =>
    cases b with
    | none =>
      simp only [attachLeaf_adj_some_none, Subtype.ext_iff, induce_adj]
      exact ⟨fun h ↦ huniq x.val x.property h, fun h ↦ h ▸ hadj⟩
    | some _ => exact Iff.rfl

private def isoInduceFinsetUniv (F : SimpleGraph W) [Fintype W] :
    F ≃g F.induce ((Finset.univ : Finset W) : Set W) where
  toFun u := ⟨u, Finset.mem_univ u⟩
  invFun u := u.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private noncomputable def induceMapEmbeddingIso [Fintype W] {F : SimpleGraph W}
    {F' : SimpleGraph W'} (ι : F ↪g F') :
    F ≃g F'.induce (Finset.univ.map ι.toEmbedding : Set W') where
  toFun u := ⟨ι u, Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩⟩
  invFun v := (Finset.mem_map.mp v.property).choose
  left_inv u := ι.injective (Finset.mem_map.mp
    (Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩)).choose_spec.2
  right_inv v := Subtype.ext (Finset.mem_map.mp v.property).choose_spec.2
  map_rel_iff' := ι.map_rel_iff

namespace Copy

/-- Extend a copy `φ : F.Copy G` to `(F.adjoinLeaf u₀).Copy G` by mapping `none` to a fresh
neighbor `y ∉ φ.imageFinset` of `φ u₀`. -/
def extendAttachLeaf [Fintype W] {F : SimpleGraph W} {G : SimpleGraph V} (φ : F.Copy G)
    (u₀ : W) (y : V) (hy : y ∉ φ.imageFinset) (hadj : G.Adj (φ u₀) y) :
    (F.adjoinLeaf u₀).Copy G where
  toHom :=
    { toFun := fun | none => y | some u => φ u
      map_rel' := fun {a b} hab ↦ by
        cases a <;> cases b
        · exact (F.attachLeaf_adj_none_none u₀ hab).elim
        · rw [(F.attachLeaf_adj_none_some u₀ _).mp hab]; exact hadj.symm
        · rw [(F.attachLeaf_adj_some_none u₀ _).mp hab]; exact hadj
        · exact φ.toHom.map_adj hab }
  injective' := fun a b hab ↦ by
    cases a <;> cases b
    · rfl
    · exact (hy (mem_imageFinset.mpr ⟨_, hab.symm⟩)).elim
    · exact (hy (mem_imageFinset.mpr ⟨_, hab⟩)).elim
    · exact congrArg Option.some (φ.injective hab)

@[simp] theorem extendAttachLeaf_none [Fintype W] {F : SimpleGraph W} {G : SimpleGraph V}
    (φ : F.Copy G) (u₀ : W) (y : V) (hy : y ∉ φ.imageFinset) (hadj : G.Adj (φ u₀) y) :
    φ.extendAttachLeaf u₀ y hy hadj none = y := rfl
@[simp] theorem extendAttachLeaf_some [Fintype W] {F : SimpleGraph W} {G : SimpleGraph V}
    (φ : F.Copy G) (u₀ : W) (y : V) (hy : y ∉ φ.imageFinset) (hadj : G.Adj (φ u₀) y) (u : W) :
    φ.extendAttachLeaf u₀ y hy hadj (some u) = φ u := rfl
@[simp] theorem extendAttachLeaf_comp_attachLeafEmbedding [Fintype W] {F : SimpleGraph W}
    {G : SimpleGraph V} (φ : F.Copy G) (u₀ : W) (y : V) (hy : y ∉ φ.imageFinset)
    (hadj : G.Adj (φ u₀) y) :
    (φ.extendAttachLeaf u₀ y hy hadj).comp (F.attachLeafEmbedding u₀).toCopy = φ := by ext; rfl
@[simp] theorem imageFinset_extendAttachLeaf [Fintype W] [DecidableEq V] {F : SimpleGraph W}
    {G : SimpleGraph V} (φ : F.Copy G) (u₀ : W) (y : V) (hy : y ∉ φ.imageFinset)
    (hadj : G.Adj (φ u₀) y) :
    (φ.extendAttachLeaf u₀ y hy hadj).imageFinset = insert y φ.imageFinset := by
  ext v; simp only [mem_imageFinset, Finset.mem_insert, Option.exists, extendAttachLeaf_none,
    extendAttachLeaf_some, eq_comm (a := y)]

private lemma invDegree_extendAttachLeaf [Fintype W] [DecidableEq V] {F : SimpleGraph W}
    {G : SimpleGraph V} (φ : F.Copy G) (u₀ : W) (y : V) (hy : y ∉ φ.imageFinset)
    (hadj : G.Adj (φ u₀) y) (v : V) :
    (φ.extendAttachLeaf u₀ y hy hadj).invDegree v =
      if v = y then 1 else if v = φ u₀ then φ.invDegree v + 1 else φ.invDegree v := by
  classical
  rcases eq_or_ne v y with rfl | hvy
  · change (φ.extendAttachLeaf u₀ v hy hadj).invDegree
      (φ.extendAttachLeaf u₀ v hy hadj none) = _
    rw [invDegree_apply, degree_attachLeaf_none]; simp
  · by_cases hv : v ∈ φ.imageFinset
    · obtain ⟨u, rfl⟩ := mem_imageFinset.mp hv
      have heq : φ u = φ.extendAttachLeaf u₀ y hy hadj (some u) := rfl
      rw [heq, invDegree_apply, degree_attachLeaf_some, ← heq, invDegree_apply]
      by_cases hu : u = u₀
      · subst hu; simp [hvy]
      · have hne : φ u ≠ φ u₀ := φ.injective.ne hu; simp [hvy, hu, hne]
    · have hv' : v ∉ (φ.extendAttachLeaf u₀ y hy hadj).imageFinset := by
        rw [imageFinset_extendAttachLeaf]; simp [hvy, hv]
      have hvu₀ : v ≠ φ u₀ := fun h ↦ hv (h ▸ φ.apply_mem_imageFinset u₀)
      rw [invDegree_of_notMem hv', invDegree_of_notMem hv]; simp [hvy, hvu₀]

/-- Exact goodness-margin variation when attaching a leaf `y` to `u₀`. -/
private lemma goodnessMargin_extendAttachLeaf [Fintype W] [Fintype V] [DecidableEq V]
    {F : SimpleGraph W} {G : SimpleGraph V} (φ : F.Copy G) (u₀ : W) (y : V)
    (hy : y ∉ φ.imageFinset) (hadj : G.Adj (φ u₀) y) (D : ℕ) (X : Finset V) :
    (φ.extendAttachLeaf u₀ y hy hadj).goodnessMargin D X =
      if φ u₀ ∈ X then φ.goodnessMargin D X
      else φ.goodnessMargin D X - if y ∈ G.inclusiveNeighbors X then 1 else 0 := by
  have hv₀_I : φ u₀ ∈ φ.imageFinset := φ.apply_mem_imageFinset u₀
  have hterm : ∀ v : V,
      ((D : ℤ) - ((φ.extendAttachLeaf u₀ y hy hadj).invDegree v : ℤ)) +
        (if v ∈ (φ.extendAttachLeaf u₀ y hy hadj).imageFinset then 1 else 0) =
        ((D : ℤ) - (φ.invDegree v : ℤ)) + (if v ∈ φ.imageFinset then 1 else 0) -
          if v = φ u₀ then 1 else 0 := by
    intro v
    rw [invDegree_extendAttachLeaf, imageFinset_extendAttachLeaf]
    rcases eq_or_ne v y with rfl | hvy
    · have hyu₀ : v ≠ φ u₀ := fun h ↦ hy (h ▸ hv₀_I)
      simp [hy, hyu₀, invDegree_of_notMem hy]
    · rcases eq_or_ne v (φ u₀) with rfl | hvu₀
      · simp only [hvy, ↓reduceIte, Finset.mem_insert, hv₀_I, or_true, Nat.cast_add, Nat.cast_one]
        omega
      · simp [hvy, hvu₀]
  set φ' := φ.extendAttachLeaf u₀ y hy hadj
  have hweight :
      (∑ v ∈ X, ((D : ℤ) - (φ'.invDegree v : ℤ))) + (#(φ'.imageFinset ∩ X) : ℤ) =
        (∑ v ∈ X, ((D : ℤ) - (φ.invDegree v : ℤ))) + (#(φ.imageFinset ∩ X) : ℤ) -
          if φ u₀ ∈ X then 1 else 0 := by
    have hcard_eq : ∀ S₀ : Finset V,
        (#(S₀ ∩ X) : ℤ) = ∑ v ∈ X, if v ∈ S₀ then (1 : ℤ) else 0 := fun S₀ ↦ by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]; push_cast; rfl
    rw [hcard_eq φ'.imageFinset, hcard_eq φ.imageFinset, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    calc
      ∑ v ∈ X, (((D : ℤ) - (φ'.invDegree v : ℤ)) + if v ∈ φ'.imageFinset then 1 else 0) =
          ∑ v ∈ X, ((((D : ℤ) - (φ.invDegree v : ℤ)) + if v ∈ φ.imageFinset then 1 else 0) -
            if v = φ u₀ then 1 else 0) := Finset.sum_congr rfl fun v _ ↦ hterm v
      _ = _ := by rw [Finset.sum_sub_distrib]; simp
  have hsdiff_erase : y ∈ G.inclusiveNeighbors X →
      #(G.inclusiveNeighbors X \ φ'.imageFinset) + 1 =
        #(G.inclusiveNeighbors X \ φ.imageFinset) := fun hyN ↦ by
    have hy_mem : y ∈ G.inclusiveNeighbors X \ φ.imageFinset := Finset.mem_sdiff.mpr ⟨hyN, hy⟩
    have hs : G.inclusiveNeighbors X \ φ'.imageFinset =
        (G.inclusiveNeighbors X \ φ.imageFinset).erase y := by
      rw [imageFinset_extendAttachLeaf]; ext z; simp [and_left_comm]
    rw [hs, Finset.card_erase_add_one hy_mem]
  by_cases hv₀X : φ u₀ ∈ X
  · have hcard_rhs := hsdiff_erase (mem_inclusiveNeighbors.mpr ⟨φ u₀, hv₀X, hadj⟩)
    simp only [hv₀X, ↓reduceIte, goodnessMargin_eq] at hweight ⊢; omega
  · by_cases hyN : y ∈ G.inclusiveNeighbors X
    · have hcard_rhs := hsdiff_erase hyN
      simp only [hv₀X, hyN, ↓reduceIte, goodnessMargin_eq] at hweight ⊢; omega
    · have hsdiff : G.inclusiveNeighbors X \ φ'.imageFinset =
          G.inclusiveNeighbors X \ φ.imageFinset := by
        rw [imageFinset_extendAttachLeaf]; ext z
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
        exact ⟨fun ⟨hzN, _, hzI⟩ ↦ ⟨hzN, hzI⟩,
          fun ⟨hzN, hzI⟩ ↦ ⟨hzN, fun hzy ↦ hyN (hzy ▸ hzN), hzI⟩⟩
      simp only [hv₀X, hyN, ↓reduceIte, sub_zero, goodnessMargin_eq, hsdiff] at hweight ⊢; linarith

private lemma isGood_comp_attachLeafEmbedding [Fintype W] [Fintype V] {F : SimpleGraph W}
    {G : SimpleGraph V} {u₀ : W} {ψ : (F.adjoinLeaf u₀).Copy G} {s D : ℕ}
    (hψ : ψ.IsGood s D) : (ψ.comp (F.attachLeafEmbedding u₀).toCopy).IsGood s D := by
  classical
  set φ := ψ.comp (F.attachLeafEmbedding u₀).toCopy
  let y := ψ none
  have hy : y ∉ φ.imageFinset := by
    rw [mem_imageFinset]; rintro ⟨u, hu⟩
    exact Option.some_ne_none u (ψ.injective (hu : ψ (some u) = ψ none))
  have hadj : G.Adj (φ u₀) y := ψ.toHom.map_adj (by simp)
  have hψ_eq : ψ = φ.extendAttachLeaf u₀ y hy hadj := by ext z; cases z <;> rfl
  rw [hψ_eq] at hψ
  have hψ_m := isGood_iff_goodnessMargin_nonneg.mp hψ
  rw [isGood_iff_goodnessMargin_nonneg]
  refine ⟨fun u ↦ ?_, fun X hXs ↦ ?_⟩
  · have hdu := hψ_m.1 (some u); rw [degree_attachLeaf_some] at hdu; omega
  · have hX := hψ_m.2 X hXs; rw [goodnessMargin_extendAttachLeaf] at hX
    split_ifs at hX <;> linarith

/-- **Subset Rollback Lemma**: if `CanGrowByLeaves F S T` and `φ : (F.induce (T : Set W)).Copy G`
is `(s, D)`-good, then its restriction along `induceCopyOfSubset` to `S` is also `(s, D)`-good. -/
theorem IsGood.restrict_of_canGrowByLeaves [Fintype V] {F : SimpleGraph W}
    {G : SimpleGraph V} {S T : Finset W} {φ : (F.induce (T : Set W)).Copy G} {s D : ℕ}
    (hφ : φ.IsGood s D) (hgrow : CanGrowByLeaves F S T) :
    (φ.comp (F.induceCopyOfSubset hgrow.subset)).IsGood s D := by
  induction hgrow with
  | refl =>
    have hid : φ.comp (F.induceCopyOfSubset Finset.Subset.rfl) = φ := by ext; rfl
    rwa [hid]
  | @consLeaf T₀ u w hprev hu hw hadj huniq ih =>
    let e := induceConsLeafIso hu hw hadj huniq
    have hstep := isGood_comp_attachLeafEmbedding ((isGood_comp_iso_iff φ e).mpr hφ)
    have hcomp_eq : (φ.comp e.toCopy).comp
        ((F.induce (T₀ : Set W)).attachLeafEmbedding ⟨u, hu⟩).toCopy =
        φ.comp (F.induceCopyOfSubset (Finset.subset_cons hw)) := by ext; rfl
    rw [hcomp_eq] at hstep
    have hprev_good := ih hstep
    have hsub_eq : (φ.comp (F.induceCopyOfSubset (Finset.subset_cons hw))).comp
        (F.induceCopyOfSubset hprev.subset) =
        φ.comp (F.induceCopyOfSubset (hprev.subset.trans (Finset.subset_cons hw))) := by ext; rfl
    rwa [hsub_eq] at hprev_good

/-- **Rollback Lemma** (Draganić–Krivelevich–Nenadov 2022): if `ι : F' ↪g F` is a successive leaf
extension and `φ : F.Copy G` is `(s, D)`-good, then `(φ.comp ι.toCopy).IsGood s D`. -/
theorem IsGood.comp_of_isSuccessiveLeafExtension [Fintype W] [Fintype W'] [Fintype V]
    {F : SimpleGraph W} {F' : SimpleGraph W'} {G : SimpleGraph V} {φ : F.Copy G} {s D : ℕ}
    (hφ : φ.IsGood s D) {ι : F' ↪g F} (hι : IsSuccessiveLeafExtension ι) :
    (φ.comp ι.toCopy).IsGood s D := by
  rw [isSuccessiveLeafExtension_iff] at hι
  let eU := isoInduceFinsetUniv F
  have hres := ((isGood_comp_iso_iff φ eU.symm).mpr hφ).restrict_of_canGrowByLeaves hι
  let eM := induceMapEmbeddingIso ι
  have hfinal := (isGood_comp_iso_iff _ eM).mpr hres
  have heq : ((φ.comp eU.symm.toCopy).comp (F.induceCopyOfSubset hι.subset)).comp eM.toCopy =
      φ.comp ι.toCopy := by ext; rfl
  rwa [heq] at hfinal

end Copy
end AttachLeafAndRollback

/-! ### 6. Unified Submodular Extension Engine, Friedman–Pippenger, and BCPS -/

section ExtensionEngine
variable {W W' V : Type*}

namespace Copy

/-- **Unified submodular single-leaf extension lemma**: if `φ : F.Copy G` is `(tMax, D)`-good,
`u₀ : W` satisfies `F.degree u₀ + 1 ≤ D`, `1 ≤ m`, `2 * m ≤ tMax`, and every `Z : Finset V` with
`m < #Z ≤ tMax` has strictly positive `D`-goodness margin (`0 < φ.goodnessMargin D Z`), then there
exists `y ∉ φ.imageFinset` adjacent in `G` to `φ u₀` whose leaf-attachment extension
`φ.extendAttachLeaf u₀ y hy hadj` is `(tMax, D)`-good. -/
theorem IsGood.exists_extendAttachLeaf_isGood [Fintype W] [Fintype V] {F : SimpleGraph W}
    [DecidableRel F.Adj] {G : SimpleGraph V} {D m tMax : ℕ} {φ : F.Copy G}
    (hφ : φ.IsGood tMax D) {u₀ : W} (hdeg : F.degree u₀ + 1 ≤ D) (hm : 1 ≤ m)
    (ht : 2 * m ≤ tMax)
    (hstrict : ∀ Z : Finset V, m < #Z → #Z ≤ tMax → 0 < φ.goodnessMargin D Z) :
    ∃ (y : V) (hy : y ∉ φ.imageFinset) (hadj : G.Adj (φ u₀) y),
      (φ.extendAttachLeaf u₀ y hy hadj).IsGood tMax D := by
  classical
  have hφ_m := isGood_iff_goodnessMargin_nonneg.mp hφ
  set v₀ := φ u₀
  set I := φ.imageFinset
  let Y := G.inclusiveNeighbors {v₀} \ I
  let Crit : Finset (Finset V) :=
    Finset.univ.filter fun X : Finset V ↦ #X ≤ m ∧ v₀ ∉ X ∧ φ.goodnessMargin D X = 0
  obtain ⟨Xstar, hXstar_mem, hXstar_max⟩ :=
    Crit.exists_max_image Finset.card ⟨∅, by simp [Crit]⟩
  obtain ⟨hXstar_card, hv₀_not_Xstar, hXstar_zero⟩ := (Finset.mem_filter.mp hXstar_mem).2
  have hCrit_union : ∀ {X₁ X₂ : Finset V}, X₁ ∈ Crit → X₂ ∈ Crit → X₁ ∪ X₂ ∈ Crit := by
    intro X₁ X₂ h₁ h₂
    obtain ⟨hc₁, hv₁, hz₁⟩ := (Finset.mem_filter.mp h₁).2
    obtain ⟨hc₂, hv₂, hz₂⟩ := (Finset.mem_filter.mp h₂).2
    have hcard_u : #(X₁ ∪ X₂) ≤ tMax := (Finset.card_union_le X₁ X₂).trans (by omega)
    have hcard_i : #(X₁ ∩ X₂) ≤ tMax :=
      (Finset.card_le_card Finset.inter_subset_left).trans (hc₁.trans (by omega))
    have hnonneg_u := hφ_m.2 (X₁ ∪ X₂) hcard_u
    have hnonneg_i := hφ_m.2 (X₁ ∩ X₂) hcard_i
    have hsub := φ.goodnessMargin_union_add_inter_le D X₁ X₂
    have hzero_u : φ.goodnessMargin D (X₁ ∪ X₂) = 0 := by linarith
    have hle_m : #(X₁ ∪ X₂) ≤ m := by
      by_contra hgt; have hp := hstrict (X₁ ∪ X₂) (by omega) hcard_u; linarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_m,
      Finset.notMem_union.mpr ⟨hv₁, hv₂⟩, hzero_u⟩
  have hCrit_sub : ∀ X ∈ Crit, X ⊆ Xstar := fun X hX ↦
    Finset.eq_of_subset_of_card_le Finset.subset_union_left
      (hXstar_max (Xstar ∪ X) (hCrit_union hXstar_mem hX)) ▸ Finset.subset_union_right
  have hcard_ins : #(insert v₀ Xstar) ≤ tMax := by
    rw [Finset.card_insert_of_notMem hv₀_not_Xstar]; omega
  have hmargin_ins : 0 ≤ φ.goodnessMargin D (insert v₀ Xstar) :=
    hφ_m.2 (insert v₀ Xstar) hcard_ins
  have hn_ins : G.inclusiveNeighbors (insert v₀ Xstar) \ I =
      (G.inclusiveNeighbors Xstar \ I) ∪ Y := by
    have hins_eq : insert v₀ Xstar = {v₀} ∪ Xstar := by ext; simp
    rw [hins_eq, inclusiveNeighbors_union, Finset.union_sdiff_distrib, Finset.union_comm]
  have hcard_union_Y : #((G.inclusiveNeighbors Xstar \ I) ∪ Y) =
      #(G.inclusiveNeighbors Xstar \ I) + #(Y \ G.inclusiveNeighbors Xstar) := by
    have hsdiff_eq : Y \ (G.inclusiveNeighbors Xstar \ I) = Y \ G.inclusiveNeighbors Xstar := by
      ext z; simp only [Y, Finset.mem_sdiff]; tauto
    have h1 := Finset.card_union_add_card_inter (G.inclusiveNeighbors Xstar \ I) Y
    have h2 := Finset.card_sdiff_add_card_inter Y (G.inclusiveNeighbors Xstar \ I)
    rw [Finset.inter_comm, hsdiff_eq] at h2; omega
  have hv₀_I : v₀ ∈ I := φ.apply_mem_imageFinset u₀
  have hinter_ins : #(I ∩ insert v₀ Xstar) = #(I ∩ Xstar) + 1 := by
    have heq : I ∩ insert v₀ Xstar = insert v₀ (I ∩ Xstar) := by ext z; simp [hv₀_I, or_and_left]
    rw [heq, Finset.card_insert_of_notMem fun h ↦ hv₀_not_Xstar (Finset.mem_inter.mp h).2]
  have hsum_ins : ∑ v ∈ insert v₀ Xstar, ((D : ℤ) - (φ.invDegree v : ℤ)) =
      ((D : ℤ) - (F.degree u₀ : ℤ)) + ∑ v ∈ Xstar, ((D : ℤ) - (φ.invDegree v : ℤ)) := by
    rw [Finset.sum_insert hv₀_not_Xstar]; simp [v₀]
  have hY_diff_pos : 0 < #(Y \ G.inclusiveNeighbors Xstar) := by
    simp only [goodnessMargin_eq, show φ.imageFinset = I from rfl] at hXstar_zero hmargin_ins
    rw [hn_ins, hcard_union_Y, hsum_ins, hinter_ins] at hmargin_ins
    push_cast at hmargin_ins; omega
  obtain ⟨y, hy_diff⟩ := Finset.card_pos.mp hY_diff_pos
  obtain ⟨hyY, hy_not_Xstar⟩ := Finset.mem_sdiff.mp hy_diff
  obtain ⟨hy_v₀, hy_not_I⟩ := Finset.mem_sdiff.mp hyY
  have hadj : G.Adj (φ u₀) y := by simpa [v₀] using mem_inclusiveNeighbors.mp hy_v₀
  refine ⟨y, hy_not_I, hadj, isGood_iff_goodnessMargin_nonneg.mpr ⟨fun z ↦ ?_, fun X hXs ↦ ?_⟩⟩
  · cases z with
    | none => rw [degree_attachLeaf_none]; omega
    | some u =>
      rw [degree_attachLeaf_some]
      by_cases hu : u = u₀
      · subst hu; simpa using hdeg
      · simp [hu, hφ_m.1 u]
  · rw [goodnessMargin_extendAttachLeaf]
    have hmargin_X := hφ_m.2 X hXs
    split_ifs with hv₀X hyN
    · exact hmargin_X
    · rcases lt_or_eq_of_le hmargin_X with hpos | hzero
      · omega
      · have hle_m : #X ≤ m := by
          by_contra hgt; have hp := hstrict X (by omega) hXs; linarith
        have hX_crit : X ∈ Crit :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ X, hle_m, hv₀X, hzero.symm⟩
        exact (hy_not_Xstar (G.inclusiveNeighbors_mono (hCrit_sub X hX_crit) hyN)).elim
    · omega

end Copy

private lemma degree_induce_add_one_le_of_adj_notMem [Fintype W'] {F' : SimpleGraph W'}
    [DecidableRel F'.Adj] {T : Finset W'} {u w : W'} (hu : u ∈ T) (hw : w ∉ T)
    (hadj : F'.Adj u w) [DecidableRel (F'.induce (T : Set W')).Adj] :
    (F'.induce (T : Set W')).degree ⟨u, hu⟩ + 1 ≤ F'.degree u := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let emb : (T : Set W') ↪ W' := Function.Embedding.subtype _
  have hsub : insert w (((F'.induce (T : Set W')).neighborFinset ⟨u, hu⟩).map emb) ⊆
      F'.neighborFinset u := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact (mem_neighborFinset F' u z).mpr hadj
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz'
      exact (mem_neighborFinset F' u x.val).mpr
        ((mem_neighborFinset (F'.induce (T : Set W')) ⟨u, hu⟩ x).mp hx)
  have hnot : w ∉ ((F'.induce (T : Set W')).neighborFinset ⟨u, hu⟩).map emb := by
    rw [Finset.mem_map]; rintro ⟨x, -, rfl⟩; exact hw x.property
  calc
    #((F'.induce (T : Set W')).neighborFinset ⟨u, hu⟩) + 1 =
        #(insert w (((F'.induce (T : Set W')).neighborFinset ⟨u, hu⟩).map emb)) := by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
    _ ≤ #(F'.neighborFinset u) := Finset.card_le_card hsub

private lemma strict_goodnessMargin_of_externalNeighbors_bound [Fintype W] [Fintype V]
    {F : SimpleGraph W} {G : SimpleGraph V} (ψ : F.Copy G) {D : ℕ} {Z : Finset V}
    (hexp : D * #Z + #ψ.imageFinset < #(G.externalNeighbors Z)) :
    0 < ψ.goodnessMargin D Z := by
  classical
  rw [Copy.goodnessMargin_eq]
  set I := ψ.imageFinset
  have hsub : G.externalNeighbors Z \ (I \ Z) ⊆ G.inclusiveNeighbors Z \ I := fun v hv ↦ by
    obtain ⟨hvE, hvIZ⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_sdiff.mpr ⟨G.externalNeighbors_subset_inclusiveNeighbors Z hvE,
      fun hvI ↦ hvIZ (Finset.mem_sdiff.mpr ⟨hvI, (mem_externalNeighbors.mp hvE).1⟩)⟩
  have hcard_ext : #(G.externalNeighbors Z) ≤ #(G.inclusiveNeighbors Z \ I) + #(I \ Z) :=
    Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_right (Finset.card_le_card hsub) _)
  have hI_split : #(I ∩ Z) + #(I \ Z) = #I :=
    (Nat.add_comm _ _).trans (Finset.card_sdiff_add_card_inter I Z)
  have hsum_le : ∑ v ∈ Z, ((D : ℤ) - (ψ.invDegree v : ℤ)) ≤ ∑ _v ∈ Z, (D : ℤ) :=
    Finset.sum_le_sum fun _ _ ↦ (by omega : ((D : ℤ) - _) ≤ (D : ℤ))
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum_le
  linarith

/-- Unified multi-leaf extension along `CanGrowByLeaves F' S T` under a large-set external
neighborhood bound `D * #Z + M ≤ #(G.externalNeighbors Z)` for `m < #Z ≤ tMax`. -/
private theorem CanGrowByLeaves.exists_isGood_copy_of_externalNeighbors [Fintype W'] [Fintype V]
    {F' : SimpleGraph W'} [DecidableRel F'.Adj] {G : SimpleGraph V} {S T : Finset W'}
    (hgrow : CanGrowByLeaves F' S T) {D m M tMax : ℕ} (hm : 1 ≤ m) (ht : 2 * m ≤ tMax)
    (hTM : #T ≤ M) (hdeg : ∀ v : W', F'.degree v ≤ D)
    (hexp : ∀ Z : Finset V, m < #Z → #Z ≤ tMax → D * #Z + M ≤ #(G.externalNeighbors Z))
    {φ : (F'.induce (S : Set W')).Copy G} (hφ : φ.IsGood tMax D) :
    ∃ φ' : (F'.induce (T : Set W')).Copy G,
      φ'.IsGood tMax D ∧ φ'.comp (F'.induceCopyOfSubset hgrow.subset) = φ := by
  classical
  induction hgrow with
  | refl => exact ⟨φ, hφ, by ext; rfl⟩
  | @consLeaf T₀ u w hprev hu hw hadj huniq ih =>
    have hcard_cons := Finset.card_cons hw
    obtain ⟨ψ, hψ_good, hψ_ext⟩ := ih (by omega)
    have hdu : (F'.induce (T₀ : Set W')).degree ⟨u, hu⟩ + 1 ≤ D :=
      (degree_induce_add_one_le_of_adj_notMem hu hw hadj).trans (hdeg u)
    have hstrict : ∀ Z : Finset V, m < #Z → #Z ≤ tMax → 0 < ψ.goodnessMargin D Z := by
      intro Z hZ_gt hZ_le
      have hexpZ := hexp Z hZ_gt hZ_le
      have hcard_I : #ψ.imageFinset = #T₀ := by simp
      exact strict_goodnessMargin_of_externalNeighbors_bound ψ (by omega)
    obtain ⟨y, hy, hadj_y, hψ'_good⟩ :=
      hψ_good.exists_extendAttachLeaf_isGood hdu hm ht hstrict
    let e := induceConsLeafIso hu hw hadj huniq
    let φ' : (F'.induce (T₀.cons w hw : Set W')).Copy G :=
      (ψ.extendAttachLeaf ⟨u, hu⟩ y hy hadj_y).comp e.symm.toCopy
    refine ⟨φ', (Copy.isGood_comp_iso_iff _ e.symm).mpr hψ'_good, ?_⟩
    ext x
    have hx_ne : x.val ≠ w := fun h ↦ hw (h ▸ hprev.subset x.property)
    have hstep_x : φ' ⟨x.val, Finset.mem_cons_of_mem (hprev.subset x.property)⟩ =
        ψ ⟨x.val, hprev.subset x.property⟩ := by simp [φ', e, induceConsLeafIso, hx_ne]
    exact hstep_x.trans (DFunLike.congr_fun hψ_ext x)

private lemma CanGrowByLeaves.nonempty_left_of_ne {F' : SimpleGraph W'} {S T : Finset W'}
    (hgrow : CanGrowByLeaves F' S T) (hne : S ≠ T) : S.Nonempty := by
  induction hgrow with
  | refl => exact (hne rfl).elim
  | @consLeaf T₀ u _ _ hu _ _ _ ih =>
    by_cases hST₀ : S = T₀
    · subst hST₀; exact ⟨u, hu⟩
    · exact ih hST₀

/-- **Friedman–Pippenger Theorem (subset version)**: if `T` grows from `S` by leaves in `F'`,
`#T ≤ s`, `F'` has maximum degree at most `D`, `G` is `(2 * s - 2, D + 2)`-vertex-expanding, and
`φ : (F'.induce (S : Set W')).Copy G` is `(2 * s - 2, D)`-good, then `φ` extends to a
`(2 * s - 2, D)`-good copy of `F'.induce (T : Set W')`. -/
theorem CanGrowByLeaves.exists_isGood_copy [Fintype W'] [Fintype V] {F' : SimpleGraph W'}
    [DecidableRel F'.Adj] {G : SimpleGraph V} {S T : Finset W'} (hgrow : CanGrowByLeaves F' S T)
    {D s : ℕ} (hTs : #T ≤ s) (hdeg : ∀ v : W', F'.degree v ≤ D)
    (hexp : G.IsVertexExpanding (2 * s - 2) (D + 2))
    {φ : (F'.induce (S : Set W')).Copy G} (hφ : φ.IsGood (2 * s - 2) D) :
    ∃ φ' : (F'.induce (T : Set W')).Copy G,
      φ'.IsGood (2 * s - 2) D ∧ φ'.comp (F'.induceCopyOfSubset hgrow.subset) = φ := by
  by_cases hST : S = T
  · subst hST; exact ⟨φ, hφ, by ext; rfl⟩
  · have hlt : #S < #T := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hgrow.subset, hST⟩)
    have hSpos : 1 ≤ #S := Finset.card_pos.mpr (hgrow.nonempty_left_of_ne hST)
    have hs2 : 2 ≤ s := by omega
    refine hgrow.exists_isGood_copy_of_externalNeighbors (m := s - 1) (M := s)
      (by omega) (by omega) hTs hdeg (fun Z hZ_gt hZ_le ↦ ?_) hφ
    have hexpZ : (((D + 2 : ℕ) : ℝ)) * (#Z : ℝ) ≤ (#(G.externalNeighbors Z) : ℝ) := by
      simpa using hexp Z hZ_le
    have hexpZ_nat : (D + 2) * #Z ≤ #(G.externalNeighbors Z) := by exact_mod_cast hexpZ
    calc
      D * #Z + s ≤ D * #Z + 2 * #Z := by omega
      _ = (D + 2) * #Z := (Nat.add_mul D 2 #Z).symm
      _ ≤ #(G.externalNeighbors Z) := hexpZ_nat

/-- **Friedman–Pippenger Theorem** (Friedman–Pippenger 1987; Draganić–Krivelevich–Nenadov 2022):
if `ι : F ↪g F'` is a successive leaf extension into a finite graph `F'` with `|W'| ≤ s` and
maximum degree at most `D`, `G` is `(2 * s - 2, D + 2)`-vertex-expanding, and `φ : F.Copy G` is
`(2 * s - 2, D)`-good, then `φ` extends along `ι` to a `(2 * s - 2, D)`-good copy of `F'`. -/
theorem IsSuccessiveLeafExtension.exists_isGood_copy [Fintype W] [Fintype W'] [Fintype V]
    {F : SimpleGraph W} {F' : SimpleGraph W'} [DecidableRel F'.Adj] {G : SimpleGraph V}
    {ι : F ↪g F'} (hι : IsSuccessiveLeafExtension ι) {D s : ℕ}
    (hW' : Fintype.card W' ≤ s) (hdeg : ∀ v : W', F'.degree v ≤ D)
    (hexp : G.IsVertexExpanding (2 * s - 2) (D + 2))
    {φ : F.Copy G} (hφ : φ.IsGood (2 * s - 2) D) :
    ∃ φ' : F'.Copy G, φ'.IsGood (2 * s - 2) D ∧ φ'.comp ι.toCopy = φ := by
  rw [isSuccessiveLeafExtension_iff] at hι
  let eM := induceMapEmbeddingIso ι
  have hφM : (φ.comp eM.symm.toCopy).IsGood (2 * s - 2) D :=
    (Copy.isGood_comp_iso_iff φ eM.symm).mpr hφ
  obtain ⟨ψ', hψ'_good, hψ'_ext⟩ := hι.exists_isGood_copy (by simpa using hW') hdeg hexp hφM
  let eU := isoInduceFinsetUniv F'
  let φ' : F'.Copy G := ψ'.comp eU.toCopy
  refine ⟨φ', (Copy.isGood_comp_iso_iff ψ' eU).mpr hψ'_good, ?_⟩
  ext u
  have h1 : φ' (ι u) = ψ' ⟨ι u, Finset.mem_univ _⟩ := rfl
  have h2 := DFunLike.congr_fun hψ'_ext (eM u)
  have h3 : (φ.comp eM.symm.toCopy) (eM u) = φ u := by
    change φ (eM.symm (eM u)) = φ u; rw [eM.symm_apply_apply]
  exact h1.trans (h2.trans h3)

private def singletonInduceCopy (T : SimpleGraph W) (H : SimpleGraph V) (r : W) (v₀ : V) :
    (T.induce (({r} : Finset W) : Set W)).Copy H :=
  ⟨⟨fun _ ↦ v₀, fun {a b} hab ↦ by
      have hadj : T.Adj a.val b.val := hab
      rw [Finset.mem_singleton.mp a.property, Finset.mem_singleton.mp b.property] at hadj
      exact (T.loopless.irrefl r hadj).elim⟩,
    fun a b _ ↦ Subtype.ext
      ((Finset.mem_singleton.mp a.property).trans (Finset.mem_singleton.mp b.property).symm)⟩

private lemma isGood_singletonInduceCopy {T : SimpleGraph W} {H : SimpleGraph V}
    [Fintype V] (r : W) (v₀ : V) (tMax D : ℕ)
    (hexp : ∀ X : Finset V, 0 < #X → #X ≤ tMax → D * #X + 1 ≤ #(H.externalNeighbors X)) :
    (singletonInduceCopy T H r v₀).IsGood tMax D := by
  classical
  set ψ₀ := singletonInduceCopy T H r v₀
  have hI₀ : ψ₀.imageFinset = {v₀} := by
    ext v; simp only [Copy.mem_imageFinset, Finset.mem_singleton, Subtype.exists]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨r, Finset.mem_singleton_self r, h.symm⟩⟩
  have hdeg₀ : ∀ x : (({r} : Finset W) : Set W),
      (T.induce (({r} : Finset W) : Set W)).degree x = 0 := fun x ↦ by
    rw [degree_eq_zero]; intro y hy
    have hadj : T.Adj x.val y.val := hy
    rw [Finset.mem_singleton.mp x.property, Finset.mem_singleton.mp y.property] at hadj
    exact T.loopless.irrefl r hadj
  have hinv₀ : ∀ v : V, ψ₀.invDegree v = 0 := fun v ↦ by
    by_cases hv : v ∈ ψ₀.imageFinset
    · obtain ⟨x, rfl⟩ := Copy.mem_imageFinset.mp hv; rw [Copy.invDegree_apply, hdeg₀ x]
    · exact Copy.invDegree_of_notMem hv
  rw [Copy.isGood_iff]
  refine ⟨fun x ↦ by rw [hdeg₀ x]; exact Nat.zero_le D, fun X hXs ↦ ?_⟩
  rcases eq_or_ne X ∅ with rfl | hXne
  · simp
  · have hexpX := hexp X (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hXne)) hXs
    have hsum : ∑ v ∈ X, (D - ψ₀.invDegree v) = D * #X := by simp [hinv₀, mul_comm]
    rw [hsum, hI₀]
    by_cases hv₀X : v₀ ∈ X
    · have hinter : #({v₀} ∩ X) = 1 := by
        have : {v₀} ∩ X = {v₀} := by ext z; simp [hv₀X]
        simp [this]
      have hsub : H.externalNeighbors X ⊆ H.inclusiveNeighbors X \ {v₀} := fun z hz ↦ by
        refine Finset.mem_sdiff.mpr ⟨H.externalNeighbors_subset_inclusiveNeighbors X hz, ?_⟩
        rw [Finset.mem_singleton]; rintro rfl; exact (mem_externalNeighbors.mp hz).1 hv₀X
      have hle := Finset.card_le_card hsub; omega
    · have hinter : #({v₀} ∩ X) = 0 := by rw [Finset.card_eq_zero]; ext z; simp [hv₀X]
      have hsub : H.externalNeighbors X \ {v₀} ⊆ H.inclusiveNeighbors X \ {v₀} :=
        Finset.sdiff_subset_sdiff (H.externalNeighbors_subset_inclusiveNeighbors X)
          Finset.Subset.rfl
      have h1 : #(H.externalNeighbors X) ≤ #(H.externalNeighbors X \ {v₀}) + #{v₀} :=
        Finset.card_le_card_sdiff_add_card
      have h2 := Finset.card_le_card hsub; simp only [Finset.card_singleton] at h1; omega

/-- **Rooted Friedman–Pippenger Tree Embedding Theorem**: in any `(2 * s - 2, D + 2)`-vertex
expanding finite graph `G`, every finite tree `T` on at most `s` vertices with maximum degree at
most `D` admits a `(2 * s - 2, D)`-good copy in `G` sending `r` to `v₀`. -/
theorem IsTree.exists_isGood_copy_of_isVertexExpanding [Fintype W] [Fintype V]
    {T : SimpleGraph W} [DecidableRel T.Adj] {G : SimpleGraph V} (hT : T.IsTree)
    {D s : ℕ} (hcard : Fintype.card W ≤ s) (hdeg : ∀ u : W, T.degree u ≤ D)
    (hexp : G.IsVertexExpanding (2 * s - 2) (D + 2)) (r : W) (v₀ : V) :
    ∃ φ : T.Copy G, φ.IsGood (2 * s - 2) D ∧ φ r = v₀ := by
  have hexp₁ : ∀ X : Finset V, 0 < #X → #X ≤ 2 * s - 2 →
      D * #X + 1 ≤ #(G.externalNeighbors X) := fun X hXpos hXs ↦ by
    have hR : (((D + 2 : ℕ) : ℝ)) * (#X : ℝ) ≤ (#(G.externalNeighbors X) : ℝ) := by
      simpa using hexp X hXs
    have hN : (D + 2) * #X ≤ #(G.externalNeighbors X) := by exact_mod_cast hR
    nlinarith
  have hψ₀ := isGood_singletonInduceCopy (T := T) r v₀ (2 * s - 2) D hexp₁
  obtain ⟨ψ, hψ_good, hψ_ext⟩ :=
    (hT.canGrowByLeaves_singleton r).exists_isGood_copy (by simpa using hcard) hdeg hexp hψ₀
  let eU := isoInduceFinsetUniv T
  refine ⟨ψ.comp eU.toCopy, (Copy.isGood_comp_iso_iff ψ eU).mpr hψ_good, ?_⟩
  exact DFunLike.congr_fun hψ_ext ⟨r, Finset.mem_singleton_self r⟩

/-- **Rooted Balogh–Csaba–Pei–Samotij / Haxell Large Tree Embedding Theorem**: if `0 < m` and `H`
satisfies `#(H.externalNeighbors U) ≥ d * #U + 1` for `0 < #U ≤ m` and
`#(H.externalNeighbors U) ≥ d * #U + M` for `m < #U ≤ 2 * m`, then every finite tree `T` on at
most `M` vertices with maximum degree at most `d` admits a `(2 * m, d)`-good copy `φ : T.Copy H`
mapping `r` to `v₀`. -/
theorem exists_isGood_copy_of_isTree_of_bcps_expansion [Fintype W] [Fintype V]
    {T : SimpleGraph W} [DecidableRel T.Adj] {H : SimpleGraph V} {d m M : ℕ} (hm : 0 < m)
    (hexp₁ : ∀ U : Finset V, 0 < #U → #U ≤ m → d * #U + 1 ≤ #(H.externalNeighbors U))
    (hexp₂ : ∀ U : Finset V, m < #U → #U ≤ 2 * m → d * #U + M ≤ #(H.externalNeighbors U))
    (hT : T.IsTree) (hcard : Fintype.card W ≤ M) (hdeg : ∀ u : W, T.degree u ≤ d)
    (r : W) (v₀ : V) :
    ∃ φ : T.Copy H, φ.IsGood (2 * m) d ∧ φ r = v₀ := by
  have hM_pos : 1 ≤ M := by have : Nonempty W := ⟨r⟩; have := Fintype.card_pos (α := W); omega
  have hexp_all : ∀ X : Finset V, 0 < #X → #X ≤ 2 * m →
      d * #X + 1 ≤ #(H.externalNeighbors X) := fun X hXpos hX2m ↦ by
    by_cases hXm : #X ≤ m
    · exact hexp₁ X hXpos hXm
    · have := hexp₂ X (by omega) hX2m; omega
  have hψ₀ := isGood_singletonInduceCopy (T := T) r v₀ (2 * m) d hexp_all
  have hgrow := hT.canGrowByLeaves_singleton r
  obtain ⟨ψ, hψ_good, hψ_ext⟩ := hgrow.exists_isGood_copy_of_externalNeighbors
    hm le_rfl (by simpa using hcard) hdeg hexp₂ hψ₀
  let eU := isoInduceFinsetUniv T
  refine ⟨ψ.comp eU.toCopy, (Copy.isGood_comp_iso_iff ψ eU).mpr hψ_good, ?_⟩
  exact DFunLike.congr_fun hψ_ext ⟨r, Finset.mem_singleton_self r⟩

/-- **Balogh–Csaba–Pei–Samotij / Haxell Large Tree Embedding Theorem** (`Nonempty (T.Copy H)`
form): under the two-tier BCPS external neighborhood bounds on a nonempty finite graph `H`, every
finite tree `T` of order `M` and maximum degree at most `d` embeds as a copy in `H`. -/
theorem nonempty_copy_of_isTree_of_bcps_expansion [Fintype W] [Fintype V] [Nonempty V]
    {T : SimpleGraph W} [DecidableRel T.Adj] {H : SimpleGraph V} {d m M : ℕ} (hm : 0 < m)
    (hexp₁ : ∀ U : Finset V, 0 < #U → #U ≤ m → d * #U + 1 ≤ #(H.externalNeighbors U))
    (hexp₂ : ∀ U : Finset V, m < #U → #U ≤ 2 * m → d * #U + M ≤ #(H.externalNeighbors U))
    (hT : T.IsTree) (hcard : Fintype.card W = M) (hdeg : ∀ u : W, T.degree u ≤ d) :
    Nonempty (T.Copy H) := by
  obtain ⟨r⟩ := hT.connected.nonempty; obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨φ, -, -⟩ :=
    exists_isGood_copy_of_isTree_of_bcps_expansion hm hexp₁ hexp₂ hT hcard.le hdeg r v₀
  exact ⟨φ⟩

/-- **Balogh–Csaba–Pei–Samotij / Haxell Large Tree Embedding Theorem** (`T ⊑ H` containment form):
under the two-tier BCPS external neighborhood bounds on a nonempty finite graph `H`, every finite
tree `T` of order `M` and maximum degree at most `d` is contained in `H`. -/
theorem isContained_of_isTree_of_bcps_expansion [Fintype W] [Fintype V] [Nonempty V]
    {T : SimpleGraph W} [DecidableRel T.Adj] {H : SimpleGraph V} {d m M : ℕ} (hm : 0 < m)
    (hexp₁ : ∀ U : Finset V, 0 < #U → #U ≤ m → d * #U + 1 ≤ #(H.externalNeighbors U))
    (hexp₂ : ∀ U : Finset V, m < #U → #U ≤ 2 * m → d * #U + M ≤ #(H.externalNeighbors U))
    (hT : T.IsTree) (hcard : Fintype.card W = M) (hdeg : ∀ u : W, T.degree u ≤ d) :
    T ⊑ H :=
  nonempty_copy_of_isTree_of_bcps_expansion hm hexp₁ hexp₂ hT hcard hdeg

end ExtensionEngine

/-! ### 7. Concrete Positive and Sharpness Benchmarks -/

section Benchmarks

/-- The complete graph `⊤ : SimpleGraph V` is `(s, K)`-vertex-expanding whenever `0 ≤ K` and
`(K + 1) * s ≤ |V|`. -/
theorem isVertexExpanding_top_of_le {V : Type*} [Fintype V] {s : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hs : (K + 1) * (s : ℝ) ≤ (Fintype.card V : ℝ)) :
    (⊤ : SimpleGraph V).IsVertexExpanding s K := by
  classical
  intro X hXs
  rcases eq_or_ne X ∅ with rfl | hXne
  · simp
  · obtain ⟨x₀, hx₀⟩ := Finset.ne_empty_iff_nonempty.mp hXne
    have hext : (⊤ : SimpleGraph V).externalNeighbors X = Finset.univ \ X := by
      ext v; simp only [mem_externalNeighbors, top_adj, Finset.mem_sdiff, Finset.mem_univ,
        true_and, and_iff_left_iff_imp]
      exact fun hvX ↦ ⟨x₀, hx₀, fun h ↦ hvX (h ▸ hx₀)⟩
    have hcard_ext : #((⊤ : SimpleGraph V).externalNeighbors X) = Fintype.card V - #X := by
      rw [hext, Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ]
    rw [hcard_ext, Nat.cast_sub (Finset.card_le_univ X)]
    have hXs_R : (#X : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hXs; nlinarith

/-- Positive concrete witness: `K_8` is `(2, 3)`-vertex-expanding. -/
theorem isVertexExpanding_top_fin_eight : (⊤ : SimpleGraph (Fin 8)).IsVertexExpanding 2 3 :=
  isVertexExpanding_top_of_le (by norm_num) (by simp; norm_num)

/-- Positive concrete witness: on `cycleGraph 4`, `pathGraph 2` admits a `(1, 1)`-good copy. -/
theorem exists_isGood_copy_cycleGraph_four :
    ∃ φ : (pathGraph 2).Copy (cycleGraph 4), φ.IsGood 1 1 := by
  refine ⟨⟨⟨![0, 1], by decide⟩, by decide⟩, Copy.isGood_iff.mpr ?_⟩
  simp only [Copy.invDegree_eq_sum, inclusiveNeighbors_eq_filter, Copy.imageFinset_def]; decide
private def rollBackSharpnessGraph : SimpleGraph (Fin 7) where
  Adj x y := x ≠ y ∧ ¬((x = 1 ∧ 4 ≤ y.val) ∨ (y = 1 ∧ 4 ≤ x.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun h' ↦ h h'.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
private instance : DecidableRel rollBackSharpnessGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))
private def rollBackSharpnessCopy : (pathGraph 3).Copy rollBackSharpnessGraph :=
  ⟨⟨![0, 1, 2], by decide⟩, by decide⟩
private def rollBackSharpnessDeleteMid : (⊥ : SimpleGraph (Fin 2)) ↪g pathGraph 3 :=
  ⟨⟨![0, 2], by decide⟩, fun {i j} ↦ by fin_cases i <;> fin_cases j <;> decide⟩

/-- **Sharpness of degree-`1` leaf deletion in the Rollback Lemma**: deleting an internal vertex of
degree `2` from a `(1, 2)`-good copy of `pathGraph 3` need not preserve `(1, 2)`-goodness. -/
theorem not_isGood_comp_delete_degree_two :
    ∃ (G : SimpleGraph (Fin 7)) (φ : (pathGraph 3).Copy G)
      (ι : (⊥ : SimpleGraph (Fin 2)) ↪g pathGraph 3),
      φ.IsGood 1 2 ∧ ¬(φ.comp ι.toCopy).IsGood 1 2 := by
  refine ⟨rollBackSharpnessGraph, rollBackSharpnessCopy, rollBackSharpnessDeleteMid, ?_, ?_⟩
  · rw [Copy.isGood_iff]; refine ⟨by decide, fun X hX ↦ ?_⟩
    rcases Nat.eq_zero_or_pos #X with h0 | _
    · rw [Finset.card_eq_zero.mp h0]; simp
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by omega : #X = 1)
      simp only [Finset.sum_singleton, Copy.invDegree_eq_sum, inclusiveNeighbors_eq_filter,
        Copy.imageFinset_def]
      fin_cases v <;> decide
  · rw [Copy.isGood_iff]; rintro ⟨-, hbad⟩
    have hX1 := hbad {1} (by simp)
    simp only [Finset.sum_singleton, Copy.invDegree_eq_sum, inclusiveNeighbors_eq_filter,
      Copy.imageFinset_def] at hX1
    exact absurd hX1 (by decide)

/-- **Sharpness of the large-set tier in BCPS**: on `H = K_4 ⊕g K_4`, the small-set BCPS condition
`#(H.externalNeighbors U) ≥ 2 * #U + 1` holds for all `0 < #U ≤ 1`, yet `H` contains no copy of the
`5`-vertex path tree `pathGraph 5` (`M = 5`, maximum degree `2`). -/
theorem not_isContained_path_five_disjoint_cliques :
    let H := (⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))
    (∀ U : Finset (Fin 4 ⊕ Fin 4), 0 < #U → #U ≤ 1 → 2 * #U + 1 ≤ #(H.externalNeighbors U)) ∧
      ¬(pathGraph 5 ⊑ H) := by
  intro H
  let inlEmb : Fin 4 ↪ Fin 4 ⊕ Fin 4 := Function.Embedding.inl
  let inrEmb : Fin 4 ↪ Fin 4 ⊕ Fin 4 := Function.Embedding.inr
  refine ⟨fun U hpos hle ↦ ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by omega : #U = 1)
    cases v with
    | inl a =>
      have hsub : (Finset.univ.erase a).map inlEmb ⊆ H.externalNeighbors {.inl a} := fun z hz ↦ by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hz; have hba := (Finset.mem_erase.mp hb).1
        exact mem_externalNeighbors.mpr ⟨by simp [inlEmb, hba], .inl a, by simp,
          by simp [H, inlEmb, hba.symm]⟩
      have hc : #((Finset.univ.erase a).map inlEmb) = 3 := by simp
      have := Finset.card_le_card hsub; omega
    | inr a =>
      have hsub : (Finset.univ.erase a).map inrEmb ⊆ H.externalNeighbors {.inr a} := fun z hz ↦ by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hz; have hba := (Finset.mem_erase.mp hb).1
        exact mem_externalNeighbors.mpr ⟨by simp [inrEmb, hba], .inr a, by simp,
          by simp [H, inrEmb, hba.symm]⟩
      have hc : #((Finset.univ.erase a).map inrEmb) = 3 := by simp
      have := Finset.card_le_card hsub; omega
  · rintro ⟨φ⟩
    have hwalk_same : ∀ {x y : Fin 5}, (pathGraph 5).Reachable x y →
        Sum.isLeft (φ x) = Sum.isLeft (φ y) := by
      rintro x y ⟨p⟩; induction p with
      | nil => rfl
      | @cons a b _ hab _ ih =>
        have hadjH := φ.toHom.map_adj hab
        exact (by cases ha : φ a <;> cases hb : φ b <;> simp [ha, hb, H] at hadjH ⊢ :
          Sum.isLeft (φ a) = Sum.isLeft (φ b)).trans ih
    have hall : ∀ x : Fin 5, Sum.isLeft (φ x) = Sum.isLeft (φ 0) :=
      fun x ↦ hwalk_same ((connected_pathGraph_add_one 4) x 0)
    by_cases h0 : Sum.isLeft (φ 0) = true
    · have hsub : φ.imageFinset ⊆ Finset.univ.map inlEmb := fun z hz ↦ by
        obtain ⟨x, rfl⟩ := Copy.mem_imageFinset.mp hz; have hx := (hall x).trans h0
        cases hφx : φ x <;> simp [hφx, inlEmb] at hx ⊢
      have hle := Finset.card_le_card hsub; simp at hle
    · have hsub : φ.imageFinset ⊆ Finset.univ.map inrEmb := fun z hz ↦ by
        obtain ⟨x, rfl⟩ := Copy.mem_imageFinset.mp hz
        have hx := (hall x).trans (Bool.eq_false_iff.mpr h0)
        cases hφx : φ x <;> simp [hφx, inrEmb] at hx ⊢
      have hle := Finset.card_le_card hsub; simp at hle
end Benchmarks
end SimpleGraph
