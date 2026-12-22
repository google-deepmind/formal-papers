module

public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import Mathlib.Order.WellFounded

import Mathlib.Data.Finset.Sort

/-!
# Line Decompositions, Line-width, and Well-Ordered Line-width

This module develops the theory of line decompositions, line-width, and well-ordered
line-width on canonical `SimpleGraph` carriers across arbitrary and finite vertex types:

1. **Line decompositions, bounded width, and line-width**: vertex cover, edge cover, and linear
   bag interpolation (`r ≤ s → s ≤ t → W r ∩ W t ⊆ W s`) indexed by an arbitrary nonempty linear
   order `L`; order-isomorphism reindexing; spanning-subgraph antitonicity; universe compression
   via `Set.range W` to define `SimpleGraph.HasLinewidthLe` in the vertex universe; and
   `SimpleGraph.linewidth` on finite graphs.
2. **Equivalence with pathwidth on finite graphs and finite clique containment**: order-convex
   1D interval Helly property on linear orders implying every finite clique lies in a single bag
   (`cliqueNum ≤ linewidth + 1`), finite-range compression via `Fintype.orderIsoFinOfCardEq`, and
   unconditional equality `G.linewidth = G.pathwidth` on finite graphs.
3. **Well-ordered line decompositions and well-ordered line-width**: line decompositions indexed
   by well-ordered linear orders (`WellFoundedLT L`), universe compression preserving
   well-foundedness, `SimpleGraph.HasWoWidthLe`, `SimpleGraph.woWidth`, spanning-subgraph and
   isomorphism invariance, and comparison `G.linewidth ≤ G.woWidth ≤ G.pathwidth` on finite graphs.

## Main declarations

* `SimpleGraph.IsLineDecomposition`, `SimpleGraph.isLineDecomposition_def`,
  `SimpleGraph.isLineDecomposition_iff`, `SimpleGraph.IsLineDecomposition.iUnion_eq_univ`,
  `SimpleGraph.IsLineDecomposition.exists_mem_of_vertex`,
  `SimpleGraph.IsLineDecomposition.exists_bag_of_adj`,
  `SimpleGraph.IsLineDecomposition.inter_subset_of_le`, `SimpleGraph.IsLineDecomposition.anti`,
  `SimpleGraph.IsLineDecomposition.comap_orderIso`, `SimpleGraph.isLineDecomposition_trivial`,
  `SimpleGraph.IsPathDecomposition.isLineDecomposition`: line decompositions and basic structural
  properties.
* `SimpleGraph.IsLineDecompositionOfWidthLe`, `SimpleGraph.isLineDecompositionOfWidthLe_def`,
  `SimpleGraph.isLineDecompositionOfWidthLe_iff`,
  `SimpleGraph.IsLineDecompositionOfWidthLe.isLineDecomposition`,
  `SimpleGraph.IsLineDecompositionOfWidthLe.bag_finite`,
  `SimpleGraph.IsLineDecompositionOfWidthLe.bag_ncard_le`,
  `SimpleGraph.IsLineDecompositionOfWidthLe.mono`,
  `SimpleGraph.IsLineDecompositionOfWidthLe.anti`,
  `SimpleGraph.IsLineDecompositionOfWidthLe.comap_orderIso`,
  `SimpleGraph.IsPathDecompositionOfWidthLe.isLineDecompositionOfWidthLe`,
  `SimpleGraph.IsLineDecompositionOfWidthLe.exists_same_universe`,
  `SimpleGraph.HasLinewidthLe`, `SimpleGraph.hasLinewidthLe_def`,
  `SimpleGraph.hasLinewidthLe_iff`, `SimpleGraph.HasLinewidthLe.of_isLineDecompositionOfWidthLe`,
  `SimpleGraph.HasLinewidthLe.mono`, `SimpleGraph.HasLinewidthLe.anti`,
  `SimpleGraph.Iso.hasLinewidthLe_iff`, `SimpleGraph.hasLinewidthLe_natCard_sub_one`,
  `SimpleGraph.HasPathwidthLe.hasLinewidthLe`: bounded-width line decompositions and
  `HasLinewidthLe`.
* `SimpleGraph.linewidth`, `SimpleGraph.linewidth_def`, `SimpleGraph.hasLinewidthLe_linewidth`,
  `SimpleGraph.linewidth_le_iff`, `SimpleGraph.linewidth_le_natCard_sub_one`,
  `SimpleGraph.linewidth_mono`, `SimpleGraph.Iso.linewidth_eq`,
  `SimpleGraph.linewidth_le_pathwidth`, `SimpleGraph.HasLinewidthLe.hasPathwidthLe`,
  `SimpleGraph.linewidth_eq_pathwidth`: line-width on finite graphs and equivalence with
  pathwidth.
* `SimpleGraph.IsLineDecomposition.exists_subset_bag_of_isClique`,
  `SimpleGraph.HasLinewidthLe.card_le_of_isClique`, `SimpleGraph.cliqueNum_le_linewidth_add_one`,
  `SimpleGraph.cliqueNum_sub_one_le_linewidth`: finite clique containment via 1D interval Helly
  on linear orders.
* `SimpleGraph.IsWoDecomposition`, `SimpleGraph.isWoDecomposition_def`,
  `SimpleGraph.isWoDecomposition_iff`, `SimpleGraph.IsWoDecomposition.isLineDecomposition`,
  `SimpleGraph.IsWoDecomposition.wellFoundedLT`, `SimpleGraph.IsWoDecomposition.anti`,
  `SimpleGraph.IsWoDecomposition.comap_orderIso`, `SimpleGraph.isWoDecomposition_trivial`,
  `SimpleGraph.IsPathDecomposition.isWoDecomposition`,
  `SimpleGraph.IsWoDecompositionOfWidthLe`, `SimpleGraph.isWoDecompositionOfWidthLe_def`,
  `SimpleGraph.isWoDecompositionOfWidthLe_iff`,
  `SimpleGraph.IsWoDecompositionOfWidthLe.isLineDecompositionOfWidthLe`,
  `SimpleGraph.IsWoDecompositionOfWidthLe.isWoDecomposition`,
  `SimpleGraph.IsWoDecompositionOfWidthLe.wellFoundedLT`,
  `SimpleGraph.IsWoDecompositionOfWidthLe.mono`, `SimpleGraph.IsWoDecompositionOfWidthLe.anti`,
  `SimpleGraph.IsWoDecompositionOfWidthLe.comap_orderIso`,
  `SimpleGraph.IsPathDecompositionOfWidthLe.isWoDecompositionOfWidthLe`,
  `SimpleGraph.IsWoDecompositionOfWidthLe.exists_same_universe`,
  `SimpleGraph.HasWoWidthLe`, `SimpleGraph.hasWoWidthLe_def`, `SimpleGraph.hasWoWidthLe_iff`,
  `SimpleGraph.HasWoWidthLe.of_isWoDecompositionOfWidthLe`,
  `SimpleGraph.HasWoWidthLe.hasLinewidthLe`, `SimpleGraph.HasWoWidthLe.mono`,
  `SimpleGraph.HasWoWidthLe.anti`, `SimpleGraph.Iso.hasWoWidthLe_iff`,
  `SimpleGraph.hasWoWidthLe_natCard_sub_one`, `SimpleGraph.HasPathwidthLe.hasWoWidthLe`,
  `SimpleGraph.woWidth`, `SimpleGraph.woWidth_def`, `SimpleGraph.hasWoWidthLe_woWidth`,
  `SimpleGraph.woWidth_le_iff`, `SimpleGraph.woWidth_le_natCard_sub_one`,
  `SimpleGraph.woWidth_mono`, `SimpleGraph.linewidth_le_woWidth`,
  `SimpleGraph.woWidth_le_pathwidth`, `SimpleGraph.woWidth_eq_pathwidth`,
  `SimpleGraph.Iso.woWidth_eq`: well-ordered line decompositions and well-ordered line-width.

## References

* Tung Nguyen, Alex Scott, Paul Seymour, *Line-width and path-width*, arXiv:2509.16786 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section LineDecomposition

variable {V W : Type*}

/-- A family of bags `W : L → Set V` indexed by a nonempty linear order `L` is a
*line decomposition* of `G` if the bags cover `V` and every edge of `G`, and `W` satisfies linear
bag interpolation (`r ≤ s → s ≤ t → W r ∩ W t ⊆ W s`). -/
@[nolint unusedArguments]
def IsLineDecomposition (G : SimpleGraph V) (L : Type*) [LinearOrder L] [Nonempty L]
    (W : L → Set V) : Prop :=
  (⋃ t, W t) = Set.univ ∧ (∀ ⦃u v : V⦄, G.Adj u v → ∃ t : L, u ∈ W t ∧ v ∈ W t) ∧
    (∀ ⦃r s t : L⦄, r ≤ s → s ≤ t → W r ∩ W t ⊆ W s)

/-- Definitional unfolding of `SimpleGraph.IsLineDecomposition`. -/
lemma isLineDecomposition_def (G : SimpleGraph V) (L : Type*) [LinearOrder L] [Nonempty L]
    (W : L → Set V) :
    G.IsLineDecomposition L W = ((⋃ t, W t) = Set.univ ∧
      (∀ ⦃u v : V⦄, G.Adj u v → ∃ t : L, u ∈ W t ∧ v ∈ W t) ∧
      (∀ ⦃r s t : L⦄, r ≤ s → s ≤ t → W r ∩ W t ⊆ W s)) := rfl

/-- Equivalence unfolding `SimpleGraph.IsLineDecomposition` into its three axioms. -/
@[simp, grind =]
lemma isLineDecomposition_iff {G : SimpleGraph V} {L : Type*} [LinearOrder L] [Nonempty L]
    {W : L → Set V} :
    G.IsLineDecomposition L W ↔ (⋃ t, W t) = Set.univ ∧
      (∀ ⦃u v : V⦄, G.Adj u v → ∃ t : L, u ∈ W t ∧ v ∈ W t) ∧
      (∀ ⦃r s t : L⦄, r ≤ s → s ≤ t → W r ∩ W t ⊆ W s) := Iff.rfl

/-- The bags of a line decomposition cover the entire vertex set `V`. -/
theorem IsLineDecomposition.iUnion_eq_univ {G : SimpleGraph V} {L : Type*} [LinearOrder L]
    [Nonempty L] {W : L → Set V} (h : G.IsLineDecomposition L W) : (⋃ t, W t) = Set.univ := h.1

/-- Every vertex `v : V` belongs to at least one bag of a line decomposition. -/
theorem IsLineDecomposition.exists_mem_of_vertex {G : SimpleGraph V} {L : Type*} [LinearOrder L]
    [Nonempty L] {W : L → Set V} (h : G.IsLineDecomposition L W) (v : V) : ∃ t : L, v ∈ W t :=
  Set.mem_iUnion.mp (h.iUnion_eq_univ.symm ▸ Set.mem_univ v)

/-- Every edge of `G` has both endpoints contained in at least one common bag. -/
theorem IsLineDecomposition.exists_bag_of_adj {G : SimpleGraph V} {L : Type*} [LinearOrder L]
    [Nonempty L] {W : L → Set V} (h : G.IsLineDecomposition L W) {u v : V} (hadj : G.Adj u v) :
    ∃ t : L, u ∈ W t ∧ v ∈ W t := h.2.1 hadj

/-- Linear interpolation: for `r ≤ s ≤ t`, `W r ∩ W t ⊆ W s`. -/
theorem IsLineDecomposition.inter_subset_of_le {G : SimpleGraph V} {L : Type*} [LinearOrder L]
    [Nonempty L] {W : L → Set V} (h : G.IsLineDecomposition L W) {r s t : L}
    (hrs : r ≤ s) (hst : s ≤ t) : W r ∩ W t ⊆ W s := h.2.2 hrs hst

/-- If `G₁ ≤ G₂`, every line decomposition of `G₂` is also a line decomposition of `G₁`. -/
theorem IsLineDecomposition.anti {G₁ G₂ : SimpleGraph V} {L : Type*} [LinearOrder L]
    [Nonempty L] {W : L → Set V} (hle : G₁ ≤ G₂) (h : G₂.IsLineDecomposition L W) :
    G₁.IsLineDecomposition L W :=
  ⟨h.iUnion_eq_univ, fun _ _ hadj ↦ h.exists_bag_of_adj (hle hadj),
    fun _ _ _ hrs hst ↦ h.inter_subset_of_le hrs hst⟩

/-- Pullback of a line decomposition along an order isomorphism `e : L' ≃o L`. -/
theorem IsLineDecomposition.comap_orderIso {G : SimpleGraph V} {L L' : Type*} [LinearOrder L]
    [Nonempty L] [LinearOrder L'] [Nonempty L'] {W : L → Set V}
    (h : G.IsLineDecomposition L W) (e : L' ≃o L) :
    G.IsLineDecomposition L' (W ∘ e) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (e.surjective.iUnion_comp W).trans h.iUnion_eq_univ
  · intro u v hadj
    obtain ⟨t, hu, hv⟩ := h.exists_bag_of_adj hadj
    exact ⟨e.symm t, by simp [hu], by simp [hv]⟩
  · intro r s t hrs hst
    exact h.inter_subset_of_le (e.monotone hrs) (e.monotone hst)

/-- Every simple graph `G` admits the single-bag line decomposition `fun _ : Unit ↦ Set.univ`. -/
theorem isLineDecomposition_trivial (G : SimpleGraph V) :
    G.IsLineDecomposition Unit (fun _ : Unit ↦ Set.univ) :=
  ⟨Set.iUnion_const Set.univ, fun _ _ _ ↦ ⟨(), trivial, trivial⟩,
    fun _ _ _ _ _ _ _ ↦ trivial⟩

/-- Every path decomposition over `Fin m` is a line decomposition over `Fin m`. -/
theorem IsPathDecomposition.isLineDecomposition {G : SimpleGraph V} {m : ℕ} {X : Fin m → Set V}
    (h : G.IsPathDecomposition X) :
    let inst : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp h.one_le
    @IsLineDecomposition V G (Fin m) _ inst X := by
  let inst : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp h.one_le
  exact (@isLineDecomposition_iff V G (Fin m) _ inst X).mpr
    ⟨h.iUnion_eq_univ, fun _ _ hadj ↦ h.exists_bag_of_adj hadj,
      fun _ _ _ hij hjl ↦ h.inter_subset_of_le hij hjl⟩

/-- A line decomposition `W : L → Set V` *has width at most `k`* if every bag `W t` is finite with
`(W t).ncard ≤ k + 1`. -/
def IsLineDecompositionOfWidthLe (G : SimpleGraph V) (L : Type*) [LinearOrder L] [Nonempty L]
    (W : L → Set V) (k : ℕ) : Prop :=
  G.IsLineDecomposition L W ∧ ∀ t : L, (W t).Finite ∧ (W t).ncard ≤ k + 1

/-- Definitional unfolding of `SimpleGraph.IsLineDecompositionOfWidthLe`. -/
lemma isLineDecompositionOfWidthLe_def (G : SimpleGraph V) (L : Type*) [LinearOrder L] [Nonempty L]
    (W : L → Set V) (k : ℕ) :
    G.IsLineDecompositionOfWidthLe L W k =
      (G.IsLineDecomposition L W ∧ ∀ t : L, (W t).Finite ∧ (W t).ncard ≤ k + 1) := rfl

/-- Equivalence unfolding `SimpleGraph.IsLineDecompositionOfWidthLe`. -/
@[simp, grind =]
lemma isLineDecompositionOfWidthLe_iff {G : SimpleGraph V} {L : Type*} [LinearOrder L]
    [Nonempty L] {W : L → Set V} {k : ℕ} :
    G.IsLineDecompositionOfWidthLe L W k ↔
      G.IsLineDecomposition L W ∧ ∀ t : L, (W t).Finite ∧ (W t).ncard ≤ k + 1 := Iff.rfl

/-- Underlying line decomposition of a width-bounded line decomposition. -/
theorem IsLineDecompositionOfWidthLe.isLineDecomposition {G : SimpleGraph V} {L : Type*}
    [LinearOrder L] [Nonempty L] {W : L → Set V} {k : ℕ}
    (h : G.IsLineDecompositionOfWidthLe L W k) : G.IsLineDecomposition L W := h.1

/-- Every bag in a width-bounded line decomposition is finite. -/
theorem IsLineDecompositionOfWidthLe.bag_finite {G : SimpleGraph V} {L : Type*} [LinearOrder L]
    [Nonempty L] {W : L → Set V} {k : ℕ} (h : G.IsLineDecompositionOfWidthLe L W k) (t : L) :
    (W t).Finite := (h.2 t).1

/-- Every bag in a width-bounded line decomposition has cardinality at most `k + 1`. -/
theorem IsLineDecompositionOfWidthLe.bag_ncard_le {G : SimpleGraph V} {L : Type*} [LinearOrder L]
    [Nonempty L] {W : L → Set V} {k : ℕ} (h : G.IsLineDecompositionOfWidthLe L W k) (t : L) :
    (W t).ncard ≤ k + 1 := (h.2 t).2

/-- Width monotonicity of `SimpleGraph.IsLineDecompositionOfWidthLe`. -/
theorem IsLineDecompositionOfWidthLe.mono {G : SimpleGraph V} {L : Type*} [LinearOrder L]
    [Nonempty L] {W : L → Set V} {k l : ℕ} (h : G.IsLineDecompositionOfWidthLe L W k)
    (hkl : k ≤ l) : G.IsLineDecompositionOfWidthLe L W l :=
  ⟨h.isLineDecomposition, fun t ↦ ⟨h.bag_finite t, (h.bag_ncard_le t).trans (by omega)⟩⟩

/-- Spanning-subgraph antitonicity of `SimpleGraph.IsLineDecompositionOfWidthLe`. -/
theorem IsLineDecompositionOfWidthLe.anti {G₁ G₂ : SimpleGraph V} {L : Type*} [LinearOrder L]
    [Nonempty L] {W : L → Set V} {k : ℕ} (hle : G₁ ≤ G₂)
    (h : G₂.IsLineDecompositionOfWidthLe L W k) : G₁.IsLineDecompositionOfWidthLe L W k :=
  ⟨h.isLineDecomposition.anti hle, h.2⟩

/-- Pullback of a width-bounded line decomposition along an order isomorphism `e : L' ≃o L`. -/
theorem IsLineDecompositionOfWidthLe.comap_orderIso {G : SimpleGraph V} {L L' : Type*}
    [LinearOrder L] [Nonempty L] [LinearOrder L'] [Nonempty L'] {W : L → Set V} {k : ℕ}
    (h : G.IsLineDecompositionOfWidthLe L W k) (e : L' ≃o L) :
    G.IsLineDecompositionOfWidthLe L' (W ∘ e) k :=
  ⟨h.isLineDecomposition.comap_orderIso e, fun t ↦ h.2 (e t)⟩

/-- Every width-`≤ k` path decomposition over `Fin m` is a width-`≤ k` line decomposition. -/
theorem IsPathDecompositionOfWidthLe.isLineDecompositionOfWidthLe {G : SimpleGraph V} {m : ℕ}
    {X : Fin m → Set V} {k : ℕ} (h : G.IsPathDecompositionOfWidthLe X k) :
    let inst : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp h.1.one_le
    @IsLineDecompositionOfWidthLe V G (Fin m) _ inst X k := by
  let inst : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp h.1.one_le
  exact ⟨h.1.isLineDecomposition, h.2⟩

private noncomputable def bagRangeRep.{u, w} {V : Type u} {L : Type w} (W : L → Set V)
    (S : Set.range W) : L :=
  Classical.choose S.property

private lemma bagRangeRep_spec.{u, w} {V : Type u} {L : Type w} (W : L → Set V)
    (S : Set.range W) : W (bagRangeRep W S) = S.val :=
  Classical.choose_spec S.property

private lemma bagRangeRep_injective.{u, w} {V : Type u} {L : Type w} (W : L → Set V) :
    Function.Injective (bagRangeRep W) := by
  intro S₁ S₂ heq
  apply Subtype.ext
  rw [← bagRangeRep_spec W S₁, ← bagRangeRep_spec W S₂, heq]

private noncomputable abbrev bagRangeLinearOrder.{u, w} {V : Type u} {L : Type w} [LinearOrder L]
    (W : L → Set V) : LinearOrder (Set.range W) :=
  LinearOrder.lift' (bagRangeRep W) (bagRangeRep_injective W)

private lemma bagRange_isLineDecompositionOfWidthLe.{u, w} {V : Type u} {G : SimpleGraph V}
    {L : Type w} [LinearOrder L] [Nonempty L] {W : L → Set V} {k : ℕ}
    (h : G.IsLineDecompositionOfWidthLe L W k) :
    let instLO : LinearOrder (Set.range W) := bagRangeLinearOrder W
    let instNE : Nonempty (Set.range W) :=
      ⟨⟨W (Classical.arbitrary L), Classical.arbitrary L, rfl⟩⟩
    @IsLineDecompositionOfWidthLe V G (Set.range W) instLO instNE Subtype.val k := by
  let instLO : LinearOrder (Set.range W) := bagRangeLinearOrder W
  let instNE : Nonempty (Set.range W) :=
    ⟨⟨W (Classical.arbitrary L), Classical.arbitrary L, rfl⟩⟩
  refine (@isLineDecompositionOfWidthLe_iff V G (Set.range W) instLO instNE Subtype.val k).mpr
    ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨t, ht⟩ := h.isLineDecomposition.exists_mem_of_vertex v
    exact ⟨⟨W t, t, rfl⟩, ht⟩
  · intro u v hadj
    obtain ⟨t, hu, hv⟩ := h.isLineDecomposition.exists_bag_of_adj hadj
    exact ⟨⟨W t, t, rfl⟩, hu, hv⟩
  · intro r s t hrs hst
    have hrs' : bagRangeRep W r ≤ bagRangeRep W s := hrs
    have hst' : bagRangeRep W s ≤ bagRangeRep W t := hst
    simpa only [← bagRangeRep_spec W] using h.isLineDecomposition.inter_subset_of_le hrs' hst'
  · intro S
    simpa only [← bagRangeRep_spec W] using h.2 (bagRangeRep W S)

/-- Any width-`≤ k` line decomposition indexed by `L : Type w` can be compressed to the set of
distinct bags `Set.range W : Type u` in the same universe as `V : Type u`. -/
theorem IsLineDecompositionOfWidthLe.exists_same_universe.{u, w} {V : Type u} {G : SimpleGraph V}
    {L : Type w} [LinearOrder L] [Nonempty L] {W : L → Set V} {k : ℕ}
    (h : G.IsLineDecompositionOfWidthLe L W k) :
    ∃ (L' : Type u) (_ : LinearOrder L') (_ : Nonempty L') (W' : L' → Set V),
      G.IsLineDecompositionOfWidthLe L' W' k := by
  let instLO : LinearOrder (Set.range W) := bagRangeLinearOrder W
  let instNE : Nonempty (Set.range W) :=
    ⟨⟨W (Classical.arbitrary L), Classical.arbitrary L, rfl⟩⟩
  exact ⟨Set.range W, instLO, instNE, Subtype.val, bagRange_isLineDecompositionOfWidthLe h⟩

/-- `G` *has line-width at most `k`* if it admits a width-`≤ k` line decomposition indexed by a
nonempty linear order in the same universe as `V`. -/
def HasLinewidthLe.{u} {V : Type u} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (L : Type u) (_ : LinearOrder L) (_ : Nonempty L) (W : L → Set V),
    G.IsLineDecompositionOfWidthLe L W k

/-- Definitional unfolding of `SimpleGraph.HasLinewidthLe`. -/
lemma hasLinewidthLe_def.{u} {V : Type u} (G : SimpleGraph V) (k : ℕ) :
    G.HasLinewidthLe k =
      ∃ (L : Type u) (_ : LinearOrder L) (_ : Nonempty L) (W : L → Set V),
        G.IsLineDecompositionOfWidthLe L W k := rfl

/-- Equivalence unfolding `SimpleGraph.HasLinewidthLe`. -/
@[simp, grind =]
lemma hasLinewidthLe_iff.{u} {V : Type u} {G : SimpleGraph V} {k : ℕ} :
    G.HasLinewidthLe k ↔
      ∃ (L : Type u) (_ : LinearOrder L) (_ : Nonempty L) (W : L → Set V),
        G.IsLineDecompositionOfWidthLe L W k := Iff.rfl

/-- Any width-`≤ k` line decomposition over an index type `L : Type w` in any universe witnesses
`G.HasLinewidthLe k`. -/
theorem HasLinewidthLe.of_isLineDecompositionOfWidthLe.{u, w} {V : Type u} {G : SimpleGraph V}
    {L : Type w} [LinearOrder L] [Nonempty L] {W : L → Set V} {k : ℕ}
    (h : G.IsLineDecompositionOfWidthLe L W k) : G.HasLinewidthLe k :=
  h.exists_same_universe

/-- Width monotonicity of `SimpleGraph.HasLinewidthLe`. -/
theorem HasLinewidthLe.mono.{u} {V : Type u} {G : SimpleGraph V} {k l : ℕ}
    (h : G.HasLinewidthLe k) (hkl : k ≤ l) : G.HasLinewidthLe l :=
  let ⟨L, instLO, instNE, W, hLDW⟩ := h
  ⟨L, instLO, instNE, W, hLDW.mono hkl⟩

/-- Spanning-subgraph antitonicity of `SimpleGraph.HasLinewidthLe`. -/
theorem HasLinewidthLe.anti.{u} {V : Type u} {G₁ G₂ : SimpleGraph V} {k : ℕ} (hle : G₁ ≤ G₂)
    (h : G₂.HasLinewidthLe k) : G₁.HasLinewidthLe k :=
  let ⟨L, instLO, instNE, W, hLDW⟩ := h
  ⟨L, instLO, instNE, W, hLDW.anti hle⟩

private lemma Iso.hasLinewidthLe_imp.{u, v} {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} : G.HasLinewidthLe k → H.HasLinewidthLe k := by
  rintro ⟨L, instLO, instNE, X, hLD, hbags⟩
  refine HasLinewidthLe.of_isLineDecompositionOfWidthLe (L := L) (W := fun t ↦ e '' X t)
    ⟨⟨?_, ?_, ?_⟩, fun t ↦ ?_⟩
  · ext w
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨t, ht⟩ := hLD.exists_mem_of_vertex (e.symm w)
    exact ⟨t, e.symm w, ht, e.apply_symm_apply w⟩
  · intro u v hadj
    obtain ⟨t, hu, hv⟩ := hLD.exists_bag_of_adj (e.symm.map_adj_iff.mpr hadj)
    exact ⟨t, ⟨e.symm u, hu, e.apply_symm_apply u⟩, ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩
  · rintro r s t hrs hst _ ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, heq⟩⟩
    have hu_eq : u₁ = u₂ := e.injective heq.symm
    exact ⟨u₁, hLD.inter_subset_of_le hrs hst ⟨hu₁, hu_eq ▸ hu₂⟩, rfl⟩
  · exact ⟨(hbags t).1.image e, (Set.ncard_image_of_injective _ e.injective).symm ▸ (hbags t).2⟩

/-- Graph isomorphism invariance of `SimpleGraph.HasLinewidthLe` across arbitrary universes. -/
theorem Iso.hasLinewidthLe_iff.{u, v} {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} : G.HasLinewidthLe k ↔ H.HasLinewidthLe k :=
  ⟨e.hasLinewidthLe_imp, e.symm.hasLinewidthLe_imp⟩

/-- Every simple graph `G` on a finite vertex type `V` has line-width at most `Nat.card V - 1`. -/
theorem hasLinewidthLe_natCard_sub_one.{u} {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.HasLinewidthLe (Nat.card V - 1) :=
  HasLinewidthLe.of_isLineDecompositionOfWidthLe
    ⟨G.isLineDecomposition_trivial, fun _ ↦ ⟨Set.finite_univ, by rw [Set.ncard_univ]; omega⟩⟩

/-- Every graph of pathwidth at most `k` has line-width at most `k`. -/
theorem HasPathwidthLe.hasLinewidthLe.{u} {V : Type u} {G : SimpleGraph V} {k : ℕ}
    (h : G.HasPathwidthLe k) : G.HasLinewidthLe k := by
  rcases h with ⟨m, X, hPDW⟩
  let inst : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hPDW.1.one_le
  exact HasLinewidthLe.of_isLineDecompositionOfWidthLe
    (@IsPathDecompositionOfWidthLe.isLineDecompositionOfWidthLe V G m X k hPDW)

/-- The *line-width* `G.linewidth` of a finite graph `G` is `sInf {k : ℕ | G.HasLinewidthLe k}`. -/
@[nolint unusedArguments]
noncomputable def linewidth.{u} {V : Type u} [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.HasLinewidthLe k}

/-- Definitional unfolding of `SimpleGraph.linewidth`. -/
@[nolint unusedArguments]
lemma linewidth_def.{u} {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.linewidth = sInf {k : ℕ | G.HasLinewidthLe k} := rfl

/-- Every finite simple graph `G` achieves a line decomposition of width at most `G.linewidth`. -/
theorem hasLinewidthLe_linewidth.{u} {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.HasLinewidthLe G.linewidth :=
  Nat.sInf_mem (s := {k : ℕ | G.HasLinewidthLe k})
    ⟨Nat.card V - 1, G.hasLinewidthLe_natCard_sub_one⟩

/-- On a finite vertex type, `G.linewidth ≤ k` if and only if `G.HasLinewidthLe k`. -/
@[simp, grind =]
theorem linewidth_le_iff.{u} {V : Type u} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.linewidth ≤ k ↔ G.HasLinewidthLe k :=
  ⟨G.hasLinewidthLe_linewidth.mono, fun hk ↦ Nat.sInf_le hk⟩

/-- On a finite vertex type `V`, `G.linewidth ≤ Nat.card V - 1`. -/
theorem linewidth_le_natCard_sub_one.{u} {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.linewidth ≤ Nat.card V - 1 :=
  linewidth_le_iff.mpr G.hasLinewidthLe_natCard_sub_one

/-- Spanning-subgraph monotonicity: if `G₁ ≤ G₂`, then `G₁.linewidth ≤ G₂.linewidth`. -/
theorem linewidth_mono.{u} {V : Type u} [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    G₁.linewidth ≤ G₂.linewidth :=
  linewidth_le_iff.mpr (G₂.hasLinewidthLe_linewidth.anti hle)

/-- Graph isomorphism invariance of `SimpleGraph.linewidth`. -/
theorem Iso.linewidth_eq.{u, v} {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : G.linewidth = H.linewidth :=
  le_antisymm (linewidth_le_iff.mpr (e.hasLinewidthLe_iff.mpr H.hasLinewidthLe_linewidth))
    (linewidth_le_iff.mpr (e.hasLinewidthLe_iff.mp G.hasLinewidthLe_linewidth))

/-- On a finite vertex type `V`, `G.linewidth ≤ G.pathwidth`. -/
theorem linewidth_le_pathwidth.{u} {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.linewidth ≤ G.pathwidth :=
  linewidth_le_iff.mpr G.hasPathwidthLe_pathwidth.hasLinewidthLe

/-- On a finite vertex type `V`, any graph of line-width at most `k` has pathwidth at most `k`
(obtained by compressing the index order to the finite set of distinct bags `Set.range W`). -/
theorem HasLinewidthLe.hasPathwidthLe.{u} {V : Type u} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : G.HasLinewidthLe k) : G.HasPathwidthLe k := by
  classical
  rcases h with ⟨L, _, _, W, hLDW⟩
  let instLO : LinearOrder (Set.range W) := bagRangeLinearOrder W
  let instNE : Nonempty (Set.range W) :=
    ⟨⟨W (Classical.arbitrary L), Classical.arbitrary L, rfl⟩⟩
  let _ : Fintype (Set.range W) := Fintype.ofFinite (Set.range W)
  let m : ℕ := Fintype.card (Set.range W)
  have hm : 1 ≤ m := Fintype.card_pos_iff.mpr instNE
  let e : @OrderIso (Fin m) (Set.range W) _ instLO.toLE :=
    @Fintype.orderIsoFinOfCardEq (Set.range W) instLO _ m rfl
  let X : Fin m → Set V := Subtype.val ∘ e
  have hX : G.IsLineDecompositionOfWidthLe (Fin m) X k :=
    @IsLineDecompositionOfWidthLe.comap_orderIso V G (Set.range W) (Fin m) instLO instNE _ _
      Subtype.val k (bagRange_isLineDecompositionOfWidthLe hLDW) e
  exact ⟨m, X, ⟨⟨hm, hX.1.iUnion_eq_univ, fun _ _ hadj ↦ hX.1.exists_bag_of_adj hadj,
    fun _ _ _ hij hjl ↦ hX.1.inter_subset_of_le hij hjl⟩, hX.2⟩⟩

/-- On any finite vertex type `V`, line-width coincides with pathwidth:
`G.linewidth = G.pathwidth`. -/
theorem linewidth_eq_pathwidth.{u} {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.linewidth = G.pathwidth :=
  le_antisymm G.linewidth_le_pathwidth
    (pathwidth_le_iff.mpr G.hasLinewidthLe_linewidth.hasPathwidthLe)

end LineDecomposition

section CliqueContainment

variable {V : Type*}

/-- **1D interval Helly property for cliques**: every finite clique `C ⊆ V` of `G` is contained
in at least one bag `W t` of any line decomposition `W : L → Set V`. -/
theorem IsLineDecomposition.exists_subset_bag_of_isClique {G : SimpleGraph V} {L : Type*}
    [LinearOrder L] [Nonempty L] {W : L → Set V} (h : G.IsLineDecomposition L W)
    {C : Set V} (hfin : C.Finite) (hclique : G.IsClique C) :
    ∃ t : L, C ⊆ W t := by
  classical
  obtain ⟨s, rfl⟩ := hfin.exists_finset_coe
  clear hfin
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Classical.arbitrary L, by simp⟩
  | @insert v s hv ih =>
    have hcl_s : G.IsClique (s : Set V) := hclique.subset (by simp)
    obtain ⟨t₀, ht₀⟩ := ih hcl_s
    by_cases hs : s.Nonempty
    · have hex_adj : ∀ u ∈ s, ∃ t : L, u ∈ W t ∧ v ∈ W t := by
        intro u hu
        have huv : u ≠ v := ne_of_mem_of_not_mem hu hv
        exact h.exists_bag_of_adj
          (hclique (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hu))
            (Finset.mem_coe.mpr (Finset.mem_insert_self v s)) huv)
      let f : V → L := fun u ↦ if hu : u ∈ s then (hex_adj u hu).choose else t₀
      have hf_mem : ∀ u ∈ s, u ∈ W (f u) ∧ v ∈ W (f u) := by
        intro u hu
        simp only [f, hu, ↓reduceDIte]
        exact (hex_adj u hu).choose_spec
      let S : Finset L := s.image f
      have hS : S.Nonempty := hs.image f
      let tmin : L := S.min' hS
      let tmax : L := S.max' hS
      have hv_min : v ∈ W tmin := by
        obtain ⟨u₁, hu₁, hfu₁⟩ := Finset.mem_image.mp (S.min'_mem hS)
        have hfu₁' : f u₁ = tmin := hfu₁
        rw [← hfu₁']
        exact (hf_mem u₁ hu₁).2
      have hv_max : v ∈ W tmax := by
        obtain ⟨u₂, hu₂, hfu₂⟩ := Finset.mem_image.mp (S.max'_mem hS)
        have hfu₂' : f u₂ = tmax := hfu₂
        rw [← hfu₂']
        exact (hf_mem u₂ hu₂).2
      rcases lt_or_ge t₀ tmin with hlt_min | hge_min
      · refine ⟨tmin, ?_⟩
        intro x hx
        rw [Finset.coe_insert, Set.mem_insert_iff] at hx
        rcases hx with rfl | hx_s
        · exact hv_min
        · have hx_s' : x ∈ s := Finset.mem_coe.mp hx_s
          have hfx_le : tmin ≤ f x := S.min'_le (f x) (Finset.mem_image_of_mem f hx_s')
          exact h.inter_subset_of_le hlt_min.le hfx_le
            ⟨ht₀ hx_s, (hf_mem x hx_s').1⟩
      · rcases lt_or_ge tmax t₀ with hlt_max | hge_max
        · refine ⟨tmax, ?_⟩
          intro x hx
          rw [Finset.coe_insert, Set.mem_insert_iff] at hx
          rcases hx with rfl | hx_s
          · exact hv_max
          · have hx_s' : x ∈ s := Finset.mem_coe.mp hx_s
            have hle_fx : f x ≤ tmax := S.le_max' (f x) (Finset.mem_image_of_mem f hx_s')
            exact h.inter_subset_of_le hle_fx hlt_max.le
              ⟨(hf_mem x hx_s').1, ht₀ hx_s⟩
        · refine ⟨t₀, ?_⟩
          intro x hx
          rw [Finset.coe_insert, Set.mem_insert_iff] at hx
          rcases hx with rfl | hx_s
          · exact h.inter_subset_of_le hge_min hge_max ⟨hv_min, hv_max⟩
          · exact ht₀ hx_s
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      obtain ⟨tv, htv⟩ := h.exists_mem_of_vertex v
      exact ⟨tv, by simpa using htv⟩

/-- If `G.HasLinewidthLe k`, every finite clique `s : Finset V` of `G` has `s.card ≤ k + 1`. -/
theorem HasLinewidthLe.card_le_of_isClique.{u} {V : Type u} {G : SimpleGraph V} {k : ℕ}
    (hG : G.HasLinewidthLe k) {s : Finset V} (hcl : G.IsClique (s : Set V)) :
    s.card ≤ k + 1 := by
  rcases hG with ⟨_, _, _, W, hLD, hbags⟩
  obtain ⟨t, hsub⟩ := hLD.exists_subset_bag_of_isClique s.finite_toSet hcl
  have hle : ((s : Set V)).ncard ≤ (W t).ncard := Set.ncard_le_ncard hsub (hbags t).1
  rw [Set.ncard_coe_finset] at hle
  exact hle.trans (hbags t).2

/-- On a finite vertex type `V`, `G.cliqueNum ≤ G.linewidth + 1`. -/
theorem cliqueNum_le_linewidth_add_one.{u} {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.cliqueNum ≤ G.linewidth + 1 := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  exact hs.card_eq ▸ G.hasLinewidthLe_linewidth.card_le_of_isClique hs.isClique

/-- On a finite vertex type `V`, `G.cliqueNum - 1 ≤ G.linewidth`. -/
theorem cliqueNum_sub_one_le_linewidth.{u} {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.cliqueNum - 1 ≤ G.linewidth := by
  have := G.cliqueNum_le_linewidth_add_one
  omega

end CliqueContainment

section WellOrderedLineDecomposition

variable {V W : Type*}

/-- A line decomposition `W : L → Set V` is a *well-ordered line decomposition* of `G` if `L` is
well-ordered (`WellFoundedLT L`). -/
def IsWoDecomposition (G : SimpleGraph V) (L : Type*) [LinearOrder L] [Nonempty L]
    (W : L → Set V) : Prop :=
  G.IsLineDecomposition L W ∧ WellFoundedLT L

/-- Definitional unfolding of `SimpleGraph.IsWoDecomposition`. -/
lemma isWoDecomposition_def (G : SimpleGraph V) (L : Type*) [LinearOrder L] [Nonempty L]
    (W : L → Set V) :
    G.IsWoDecomposition L W = (G.IsLineDecomposition L W ∧ WellFoundedLT L) := rfl

/-- Equivalence unfolding `SimpleGraph.IsWoDecomposition`. -/
@[simp, grind =]
lemma isWoDecomposition_iff {G : SimpleGraph V} {L : Type*} [LinearOrder L] [Nonempty L]
    {W : L → Set V} :
    G.IsWoDecomposition L W ↔ G.IsLineDecomposition L W ∧ WellFoundedLT L := Iff.rfl

/-- Underlying line decomposition of a well-ordered line decomposition. -/
theorem IsWoDecomposition.isLineDecomposition {G : SimpleGraph V} {L : Type*} [LinearOrder L]
    [Nonempty L] {W : L → Set V} (h : G.IsWoDecomposition L W) : G.IsLineDecomposition L W := h.1

/-- The index order of a well-ordered line decomposition has `WellFoundedLT`. -/
theorem IsWoDecomposition.wellFoundedLT {G : SimpleGraph V} {L : Type*} [LinearOrder L]
    [Nonempty L] {W : L → Set V} (h : G.IsWoDecomposition L W) : WellFoundedLT L := h.2

/-- Spanning-subgraph antitonicity of `SimpleGraph.IsWoDecomposition`. -/
theorem IsWoDecomposition.anti {G₁ G₂ : SimpleGraph V} {L : Type*} [LinearOrder L] [Nonempty L]
    {W : L → Set V} (hle : G₁ ≤ G₂) (h : G₂.IsWoDecomposition L W) :
    G₁.IsWoDecomposition L W :=
  ⟨h.isLineDecomposition.anti hle, h.wellFoundedLT⟩

/-- Pullback of a well-ordered line decomposition along an order isomorphism `e : L' ≃o L`. -/
theorem IsWoDecomposition.comap_orderIso {G : SimpleGraph V} {L L' : Type*} [LinearOrder L]
    [Nonempty L] [LinearOrder L'] [Nonempty L'] {W : L → Set V}
    (h : G.IsWoDecomposition L W) (e : L' ≃o L) :
    G.IsWoDecomposition L' (W ∘ e) :=
  ⟨h.isLineDecomposition.comap_orderIso e,
    Subrelation.wf (fun hab ↦ e.lt_iff_lt.mpr hab) (InvImage.wf e h.wellFoundedLT)⟩

/-- Every simple graph `G` admits the single-bag well-ordered line decomposition over `Unit`. -/
theorem isWoDecomposition_trivial (G : SimpleGraph V) :
    G.IsWoDecomposition Unit (fun _ : Unit ↦ Set.univ) :=
  ⟨G.isLineDecomposition_trivial, inferInstance⟩

/-- Every path decomposition over `Fin m` is a well-ordered line decomposition over `Fin m`. -/
theorem IsPathDecomposition.isWoDecomposition {G : SimpleGraph V} {m : ℕ} {X : Fin m → Set V}
    (h : G.IsPathDecomposition X) :
    let inst : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp h.one_le
    @IsWoDecomposition V G (Fin m) _ inst X := by
  let inst : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp h.one_le
  exact ⟨h.isLineDecomposition, inferInstance⟩

/-- A well-ordered line decomposition `W : L → Set V` *has width at most `k`* if every bag `W t`
is finite with `(W t).ncard ≤ k + 1`. -/
def IsWoDecompositionOfWidthLe (G : SimpleGraph V) (L : Type*) [LinearOrder L] [Nonempty L]
    (W : L → Set V) (k : ℕ) : Prop :=
  G.IsLineDecompositionOfWidthLe L W k ∧ WellFoundedLT L

/-- Definitional unfolding of `SimpleGraph.IsWoDecompositionOfWidthLe`. -/
lemma isWoDecompositionOfWidthLe_def (G : SimpleGraph V) (L : Type*) [LinearOrder L] [Nonempty L]
    (W : L → Set V) (k : ℕ) :
    G.IsWoDecompositionOfWidthLe L W k =
      (G.IsLineDecompositionOfWidthLe L W k ∧ WellFoundedLT L) := rfl

/-- Equivalence unfolding `SimpleGraph.IsWoDecompositionOfWidthLe`. -/
@[simp, grind =]
lemma isWoDecompositionOfWidthLe_iff {G : SimpleGraph V} {L : Type*} [LinearOrder L]
    [Nonempty L] {W : L → Set V} {k : ℕ} :
    G.IsWoDecompositionOfWidthLe L W k ↔
      G.IsLineDecompositionOfWidthLe L W k ∧ WellFoundedLT L := Iff.rfl

/-- Underlying width-bounded line decomposition of `IsWoDecompositionOfWidthLe`. -/
theorem IsWoDecompositionOfWidthLe.isLineDecompositionOfWidthLe {G : SimpleGraph V} {L : Type*}
    [LinearOrder L] [Nonempty L] {W : L → Set V} {k : ℕ}
    (h : G.IsWoDecompositionOfWidthLe L W k) : G.IsLineDecompositionOfWidthLe L W k := h.1

/-- Underlying well-ordered line decomposition of `IsWoDecompositionOfWidthLe`. -/
theorem IsWoDecompositionOfWidthLe.isWoDecomposition {G : SimpleGraph V} {L : Type*}
    [LinearOrder L] [Nonempty L] {W : L → Set V} {k : ℕ}
    (h : G.IsWoDecompositionOfWidthLe L W k) : G.IsWoDecomposition L W :=
  ⟨h.1.isLineDecomposition, h.2⟩

/-- The index order of a width-bounded well-ordered line decomposition has `WellFoundedLT`. -/
theorem IsWoDecompositionOfWidthLe.wellFoundedLT {G : SimpleGraph V} {L : Type*} [LinearOrder L]
    [Nonempty L] {W : L → Set V} {k : ℕ} (h : G.IsWoDecompositionOfWidthLe L W k) :
    WellFoundedLT L := h.2

/-- Width monotonicity of `SimpleGraph.IsWoDecompositionOfWidthLe`. -/
theorem IsWoDecompositionOfWidthLe.mono {G : SimpleGraph V} {L : Type*} [LinearOrder L]
    [Nonempty L] {W : L → Set V} {k l : ℕ} (h : G.IsWoDecompositionOfWidthLe L W k)
    (hkl : k ≤ l) : G.IsWoDecompositionOfWidthLe L W l :=
  ⟨h.1.mono hkl, h.2⟩

/-- Spanning-subgraph antitonicity of `SimpleGraph.IsWoDecompositionOfWidthLe`. -/
theorem IsWoDecompositionOfWidthLe.anti {G₁ G₂ : SimpleGraph V} {L : Type*} [LinearOrder L]
    [Nonempty L] {W : L → Set V} {k : ℕ} (hle : G₁ ≤ G₂)
    (h : G₂.IsWoDecompositionOfWidthLe L W k) : G₁.IsWoDecompositionOfWidthLe L W k :=
  ⟨h.1.anti hle, h.2⟩

/-- Pullback of a width-bounded well-ordered line decomposition along `e : L' ≃o L`. -/
theorem IsWoDecompositionOfWidthLe.comap_orderIso {G : SimpleGraph V} {L L' : Type*}
    [LinearOrder L] [Nonempty L] [LinearOrder L'] [Nonempty L'] {W : L → Set V} {k : ℕ}
    (h : G.IsWoDecompositionOfWidthLe L W k) (e : L' ≃o L) :
    G.IsWoDecompositionOfWidthLe L' (W ∘ e) k :=
  ⟨h.1.comap_orderIso e,
    Subrelation.wf (fun hab ↦ e.lt_iff_lt.mpr hab) (InvImage.wf e h.wellFoundedLT)⟩

/-- Every width-`≤ k` path decomposition over `Fin m` is a width-`≤ k` well-ordered line
decomposition. -/
theorem IsPathDecompositionOfWidthLe.isWoDecompositionOfWidthLe {G : SimpleGraph V} {m : ℕ}
    {X : Fin m → Set V} {k : ℕ} (h : G.IsPathDecompositionOfWidthLe X k) :
    let inst : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp h.1.one_le
    @IsWoDecompositionOfWidthLe V G (Fin m) _ inst X k := by
  let inst : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp h.1.one_le
  exact ⟨h.isLineDecompositionOfWidthLe, inferInstance⟩

/-- Any width-`≤ k` well-ordered line decomposition indexed by `L : Type w` can be compressed to
`Set.range W : Type u` in the same universe as `V : Type u` while preserving well-foundedness. -/
theorem IsWoDecompositionOfWidthLe.exists_same_universe.{u, w} {V : Type u} {G : SimpleGraph V}
    {L : Type w} [LinearOrder L] [Nonempty L] {W : L → Set V} {k : ℕ}
    (h : G.IsWoDecompositionOfWidthLe L W k) :
    ∃ (L' : Type u) (_ : LinearOrder L') (_ : Nonempty L') (W' : L' → Set V),
      G.IsWoDecompositionOfWidthLe L' W' k := by
  let instLO : LinearOrder (Set.range W) := bagRangeLinearOrder W
  let instNE : Nonempty (Set.range W) :=
    ⟨⟨W (Classical.arbitrary L), Classical.arbitrary L, rfl⟩⟩
  have hwf' : @WellFoundedLT (Set.range W) instLO.toLT :=
    InvImage.wf (bagRangeRep W) h.wellFoundedLT
  exact ⟨Set.range W, instLO, instNE, Subtype.val, bagRange_isLineDecompositionOfWidthLe h.1, hwf'⟩

/-- `G` *has well-ordered line-width at most `k`* if it admits a width-`≤ k` well-ordered line
decomposition indexed by a nonempty well-ordered linear order in the same universe as `V`. -/
def HasWoWidthLe.{u} {V : Type u} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (L : Type u) (_ : LinearOrder L) (_ : Nonempty L) (W : L → Set V),
    G.IsWoDecompositionOfWidthLe L W k

/-- Definitional unfolding of `SimpleGraph.HasWoWidthLe`. -/
lemma hasWoWidthLe_def.{u} {V : Type u} (G : SimpleGraph V) (k : ℕ) :
    G.HasWoWidthLe k =
      ∃ (L : Type u) (_ : LinearOrder L) (_ : Nonempty L) (W : L → Set V),
        G.IsWoDecompositionOfWidthLe L W k := rfl

/-- Equivalence unfolding `SimpleGraph.HasWoWidthLe`. -/
@[simp, grind =]
lemma hasWoWidthLe_iff.{u} {V : Type u} {G : SimpleGraph V} {k : ℕ} :
    G.HasWoWidthLe k ↔
      ∃ (L : Type u) (_ : LinearOrder L) (_ : Nonempty L) (W : L → Set V),
        G.IsWoDecompositionOfWidthLe L W k := Iff.rfl

/-- Any width-`≤ k` well-ordered line decomposition over `L : Type w` in any universe witnesses
`G.HasWoWidthLe k`. -/
theorem HasWoWidthLe.of_isWoDecompositionOfWidthLe.{u, w} {V : Type u} {G : SimpleGraph V}
    {L : Type w} [LinearOrder L] [Nonempty L] {W : L → Set V} {k : ℕ}
    (h : G.IsWoDecompositionOfWidthLe L W k) : G.HasWoWidthLe k :=
  h.exists_same_universe

/-- Every graph of well-ordered line-width at most `k` has line-width at most `k`. -/
theorem HasWoWidthLe.hasLinewidthLe.{u} {V : Type u} {G : SimpleGraph V} {k : ℕ}
    (h : G.HasWoWidthLe k) : G.HasLinewidthLe k :=
  let ⟨L, instLO, instNE, W, hWoW⟩ := h
  ⟨L, instLO, instNE, W, hWoW.isLineDecompositionOfWidthLe⟩

/-- Width monotonicity of `SimpleGraph.HasWoWidthLe`. -/
theorem HasWoWidthLe.mono.{u} {V : Type u} {G : SimpleGraph V} {k l : ℕ}
    (h : G.HasWoWidthLe k) (hkl : k ≤ l) : G.HasWoWidthLe l :=
  let ⟨L, instLO, instNE, W, hWoW⟩ := h
  ⟨L, instLO, instNE, W, hWoW.mono hkl⟩

/-- Spanning-subgraph antitonicity of `SimpleGraph.HasWoWidthLe`. -/
theorem HasWoWidthLe.anti.{u} {V : Type u} {G₁ G₂ : SimpleGraph V} {k : ℕ} (hle : G₁ ≤ G₂)
    (h : G₂.HasWoWidthLe k) : G₁.HasWoWidthLe k :=
  let ⟨L, instLO, instNE, W, hWoW⟩ := h
  ⟨L, instLO, instNE, W, hWoW.anti hle⟩

private lemma Iso.hasWoWidthLe_imp.{u, v} {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} : G.HasWoWidthLe k → H.HasWoWidthLe k := by
  rintro ⟨L, instLO, instNE, X, hWoW⟩
  obtain ⟨⟨hLD, hbags⟩, hwf⟩ := hWoW
  refine HasWoWidthLe.of_isWoDecompositionOfWidthLe (L := L) (W := fun t ↦ e '' X t)
    ⟨⟨⟨?_, ?_, ?_⟩, fun t ↦ ?_⟩, hwf⟩
  · ext w
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨t, ht⟩ := hLD.exists_mem_of_vertex (e.symm w)
    exact ⟨t, e.symm w, ht, e.apply_symm_apply w⟩
  · intro u v hadj
    obtain ⟨t, hu, hv⟩ := hLD.exists_bag_of_adj (e.symm.map_adj_iff.mpr hadj)
    exact ⟨t, ⟨e.symm u, hu, e.apply_symm_apply u⟩, ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩
  · rintro r s t hrs hst _ ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, heq⟩⟩
    have hu_eq : u₁ = u₂ := e.injective heq.symm
    exact ⟨u₁, hLD.inter_subset_of_le hrs hst ⟨hu₁, hu_eq ▸ hu₂⟩, rfl⟩
  · exact ⟨(hbags t).1.image e, (Set.ncard_image_of_injective _ e.injective).symm ▸ (hbags t).2⟩

/-- Graph isomorphism invariance of `SimpleGraph.HasWoWidthLe` across arbitrary universes. -/
theorem Iso.hasWoWidthLe_iff.{u, v} {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} : G.HasWoWidthLe k ↔ H.HasWoWidthLe k :=
  ⟨e.hasWoWidthLe_imp, e.symm.hasWoWidthLe_imp⟩

/-- Every simple graph `G` on a finite vertex type `V` has well-ordered line-width at most
`Nat.card V - 1`. -/
theorem hasWoWidthLe_natCard_sub_one.{u} {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.HasWoWidthLe (Nat.card V - 1) :=
  HasWoWidthLe.of_isWoDecompositionOfWidthLe
    ⟨⟨G.isLineDecomposition_trivial, fun _ ↦ ⟨Set.finite_univ, by rw [Set.ncard_univ]; omega⟩⟩,
      inferInstance⟩

/-- Every graph of pathwidth at most `k` has well-ordered line-width at most `k`. -/
theorem HasPathwidthLe.hasWoWidthLe.{u} {V : Type u} {G : SimpleGraph V} {k : ℕ}
    (h : G.HasPathwidthLe k) : G.HasWoWidthLe k := by
  rcases h with ⟨m, X, hPDW⟩
  let inst : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hPDW.1.one_le
  exact HasWoWidthLe.of_isWoDecompositionOfWidthLe
    (@IsPathDecompositionOfWidthLe.isWoDecompositionOfWidthLe V G m X k hPDW)

/-- The *well-ordered line-width* `G.woWidth` of a finite graph `G` is
`sInf {k : ℕ | G.HasWoWidthLe k}`. -/
@[nolint unusedArguments]
noncomputable def woWidth.{u} {V : Type u} [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.HasWoWidthLe k}

/-- Definitional unfolding of `SimpleGraph.woWidth`. -/
@[nolint unusedArguments]
lemma woWidth_def.{u} {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.woWidth = sInf {k : ℕ | G.HasWoWidthLe k} := rfl

/-- Every finite simple graph `G` achieves a well-ordered line decomposition of width at most
`G.woWidth`. -/
theorem hasWoWidthLe_woWidth.{u} {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.HasWoWidthLe G.woWidth :=
  Nat.sInf_mem (s := {k : ℕ | G.HasWoWidthLe k})
    ⟨Nat.card V - 1, G.hasWoWidthLe_natCard_sub_one⟩

/-- On a finite vertex type, `G.woWidth ≤ k` if and only if `G.HasWoWidthLe k`. -/
@[simp, grind =]
theorem woWidth_le_iff.{u} {V : Type u} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.woWidth ≤ k ↔ G.HasWoWidthLe k :=
  ⟨G.hasWoWidthLe_woWidth.mono, fun hk ↦ Nat.sInf_le hk⟩

/-- On a finite vertex type `V`, `G.woWidth ≤ Nat.card V - 1`. -/
theorem woWidth_le_natCard_sub_one.{u} {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.woWidth ≤ Nat.card V - 1 :=
  woWidth_le_iff.mpr G.hasWoWidthLe_natCard_sub_one

/-- Spanning-subgraph monotonicity: if `G₁ ≤ G₂`, then `G₁.woWidth ≤ G₂.woWidth`. -/
theorem woWidth_mono.{u} {V : Type u} [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    G₁.woWidth ≤ G₂.woWidth :=
  woWidth_le_iff.mpr (G₂.hasWoWidthLe_woWidth.anti hle)

/-- On a finite vertex type `V`, `G.linewidth ≤ G.woWidth`. -/
theorem linewidth_le_woWidth.{u} {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.linewidth ≤ G.woWidth :=
  linewidth_le_iff.mpr G.hasWoWidthLe_woWidth.hasLinewidthLe

/-- On a finite vertex type `V`, `G.woWidth ≤ G.pathwidth`. -/
theorem woWidth_le_pathwidth.{u} {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.woWidth ≤ G.pathwidth :=
  woWidth_le_iff.mpr G.hasPathwidthLe_pathwidth.hasWoWidthLe

/-- On any finite vertex type `V`, well-ordered line-width coincides with pathwidth:
`G.woWidth = G.pathwidth`. -/
theorem woWidth_eq_pathwidth.{u} {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.woWidth = G.pathwidth :=
  le_antisymm G.woWidth_le_pathwidth (G.linewidth_eq_pathwidth ▸ G.linewidth_le_woWidth)

/-- Graph isomorphism invariance of `SimpleGraph.woWidth`. -/
theorem Iso.woWidth_eq.{u, v} {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : G.woWidth = H.woWidth :=
  le_antisymm (woWidth_le_iff.mpr (e.hasWoWidthLe_iff.mpr H.hasWoWidthLe_woWidth))
    (woWidth_le_iff.mpr (e.hasWoWidthLe_iff.mp G.hasWoWidthLe_woWidth))

end WellOrderedLineDecomposition

end SimpleGraph
