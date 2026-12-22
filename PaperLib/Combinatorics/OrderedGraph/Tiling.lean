module

public import PaperLib.Combinatorics.OrderedGraph.Basic
public import Mathlib.Basic.Real.Basic

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Data.Finset.Sort
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Graph Tilings, Ordered Tilings, Chains, and the Lo–Markström Absorbing Lemma

General theory of unordered and ordered `H`-tilings (`SpansCopy`, `SpansOrderedCopy`,
`IsGraphTiling`, `IsOrderedTiling`, `HasPerfectGraphTilingOn`, `HasPerfectGraphTiling`,
`HasPropGraphTiling`, `HasPerfectOrderedTilingOn`, `HasPerfectOrderedTiling`,
`HasPropOrderedTiling`, `HasOrderedCover`, `IsOrderedAbsorbingSet`), ordered absorbing chains
(`orderedChains`, `exists_orderedChains_concat`), the probabilistic Lo–Markström absorbing lemma
(`lo_markstrom_ordered_absorbing`), and concrete finite witnesses.

## Main declarations

- `SimpleGraph.SpansCopy`, `SimpleGraph.SpansOrderedCopy`, `SimpleGraph.IsGraphTiling`,
  `SimpleGraph.IsOrderedTiling`, `SimpleGraph.HasPerfectGraphTilingOn`,
  `SimpleGraph.HasPerfectGraphTiling`, `SimpleGraph.HasPropGraphTiling`,
  `SimpleGraph.HasPerfectOrderedTilingOn`, `SimpleGraph.HasPerfectOrderedTiling`,
  `SimpleGraph.HasPropOrderedTiling`, `SimpleGraph.HasOrderedCover`,
  `SimpleGraph.IsOrderedAbsorbingSet`
- `SimpleGraph.orderedChains`, `SimpleGraph.exists_orderedChains_concat`,
  `SimpleGraph.lo_markstrom_ordered_absorbing`
- `SimpleGraph.hasPerfectOrderedTiling_pathGraph_two_top_fin_four`,
  `SimpleGraph.isOrderedAbsorbingSet_top_fin_two_fin_four`

## References

* Andrea Freschi, Andrew Treglown, *Dirac-type results for tilings and coverings in ordered
  graphs*, arXiv:2112.02909 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Spanning copies, tilings, covers, and absorbing sets -/

section SpanningCopies
variable {W V V' : Type*} {H : SimpleGraph W} {G G₁ G₂ : SimpleGraph V}
/-- `H.SpansCopy G S` states that there is a copy of `H` in `G` whose vertex image is `S`. -/
def SpansCopy (H : SimpleGraph W) (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ f : H.Copy G, Set.range f = S
theorem spansCopy_def (H : SimpleGraph W) (G : SimpleGraph V) (S : Set V) :
    H.SpansCopy G S = ∃ f : H.Copy G, Set.range f = S := rfl
@[simp, grind =] theorem spansCopy_iff {S : Set V} :
    H.SpansCopy G S ↔ ∃ f : H.Copy G, Set.range f = S := Iff.rfl
/-- Passing to a supergraph preserves `SpansCopy`. -/
theorem SpansCopy.mono_graph {S : Set V} (h : H.SpansCopy G₁ S) (hle : G₁ ≤ G₂) :
    H.SpansCopy G₂ S := let ⟨f, hf⟩ := h; ⟨(Copy.ofLE G₁ G₂ hle).comp f, by ext v; simp [← hf]⟩
/-- A finite spanning copy of `H` has the same cardinality as `W`. -/
theorem SpansCopy.card_eq [Fintype W] {S : Finset V} (h : H.SpansCopy G (S : Set V)) :
    #S = Fintype.card W := by
  classical
  rcases h with ⟨f, hf⟩
  have himg : Finset.univ.image (f : W → V) = S :=
    Finset.coe_injective (by simpa [Set.image_univ] using hf)
  have hc : #(Finset.univ.image (f : W → V)) = #(Finset.univ : Finset W) :=
    Finset.card_image_of_injective _ f.injective
  rw [← himg, hc, Finset.card_univ]
/-- Pushing forward along a graph isomorphism preserves `SpansCopy`. -/
theorem SpansCopy.map_iso {G' : SimpleGraph V'} (e : G ≃g G') {S : Set V}
    (h : H.SpansCopy G S) : H.SpansCopy G' (e '' S) :=
  let ⟨f, hf⟩ := h; ⟨e.toCopy.comp f, by ext v; simp [← hf, Set.mem_image, Set.mem_range]⟩
/-- `SpansCopy` is invariant under graph isomorphism. -/
theorem spansCopy_iso_iff {G' : SimpleGraph V'} (e : G ≃g G') {S : Set V} :
    H.SpansCopy G' (e '' S) ↔ H.SpansCopy G S :=
  ⟨fun h ↦ by simpa [Set.image_image] using h.map_iso e.symm, fun h ↦ h.map_iso e⟩
end SpanningCopies

section SpanningOrderedCopies
variable {W V V' : Type*} [Preorder W] [Preorder V] [Preorder V']
  {H : SimpleGraph W} {G G₁ G₂ : SimpleGraph V}
/-- `H.SpansOrderedCopy G S` states that an ordered copy of `H` in `G` has vertex image `S`. -/
def SpansOrderedCopy (H : SimpleGraph W) (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ f : H.OrderedCopy G, Set.range f = S
theorem spansOrderedCopy_def (H : SimpleGraph W) (G : SimpleGraph V) (S : Set V) :
    H.SpansOrderedCopy G S = ∃ f : H.OrderedCopy G, Set.range f = S := rfl
@[simp, grind =] theorem spansOrderedCopy_iff {S : Set V} :
    H.SpansOrderedCopy G S ↔ ∃ f : H.OrderedCopy G, Set.range f = S := Iff.rfl
/-- Forgetting the order turns an ordered spanning copy into an unordered spanning copy. -/
theorem SpansOrderedCopy.spansCopy {S : Set V} (h : H.SpansOrderedCopy G S) : H.SpansCopy G S :=
  let ⟨f, hf⟩ := h; ⟨f.toCopy, hf⟩
/-- Passing to a supergraph preserves `SpansOrderedCopy`. -/
theorem SpansOrderedCopy.mono_graph {S : Set V} (h : H.SpansOrderedCopy G₁ S) (hle : G₁ ≤ G₂) :
    H.SpansOrderedCopy G₂ S :=
  let ⟨f, hf⟩ := h; ⟨(OrderedCopy.ofLE G₁ G₂ hle).comp f, by ext v; simp [← hf]⟩
/-- A finite ordered spanning copy of `H` has the same cardinality as `W`. -/
theorem SpansOrderedCopy.card_eq [Fintype W] {S : Finset V}
    (h : H.SpansOrderedCopy G (S : Set V)) : #S = Fintype.card W := h.spansCopy.card_eq
/-- Pushing forward along an order isomorphism preserves `SpansOrderedCopy`. -/
theorem SpansOrderedCopy.map_orderIso (e : V ≃o V') {S : Set V} (h : H.SpansOrderedCopy G S) :
    H.SpansOrderedCopy (G.map e.toEquiv) (e '' S) :=
  let ⟨f, hf⟩ := h
  ⟨(OrderedCopy.mapOrderIso G e).comp f, by ext v; simp [← hf, Set.mem_image, Set.mem_range]; rfl⟩
/-- `SpansOrderedCopy` is invariant under pushing the host graph forward along an order iso. -/
theorem spansOrderedCopy_map_orderIso_iff (e : V ≃o V') {S : Set V} :
    H.SpansOrderedCopy (G.map e.toEquiv) (e '' S) ↔ H.SpansOrderedCopy G S := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨(OrderedCopy.mapOrderIsoSymm G e).comp f, ?_⟩, fun h ↦ h.map_orderIso e⟩
  ext v; simp only [Set.mem_range, OrderedCopy.comp_apply, OrderedCopy.mapOrderIsoSymm_apply]
  exact ⟨fun ⟨w, hw⟩ ↦ let ⟨u, hu, heu⟩ := hf ▸ Set.mem_range_self w
      by simpa [← hw, ← heu] using hu,
    fun hv ↦ let ⟨w, hw⟩ := hf.symm ▸ Set.mem_image_of_mem e hv; ⟨w, by simp [hw]⟩⟩

end SpanningOrderedCopies
private lemma biUnion_image_map_equiv {V V' : Type*} [DecidableEq V] [DecidableEq V']
    (e : V ≃ V') (ℳ : Finset (Finset V)) :
    (ℳ.image (Finset.map e.toEmbedding)).biUnion id = (ℳ.biUnion id).map e.toEmbedding := by
  ext v; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_map,
    Equiv.coe_toEmbedding]
  exact ⟨fun ⟨_, ⟨S, hS, rfl⟩, hv⟩ ↦ let ⟨x, hx, hEq⟩ := Finset.mem_map.mp hv
      ⟨x, ⟨S, hS, hx⟩, hEq⟩,
    fun ⟨x, ⟨S, hS, hx⟩, hEq⟩ ↦ ⟨S.map e.toEmbedding, ⟨S, hS, rfl⟩,
      Finset.mem_map.mpr ⟨x, hx, hEq⟩⟩⟩
private lemma pairwiseDisjoint_image_map_equiv {V V' : Type*} [DecidableEq V']
    (e : V ≃ V') {ℳ : Finset (Finset V)} (h : (ℳ : Set (Finset V)).PairwiseDisjoint id) :
    ((ℳ.image (Finset.map e.toEmbedding) : Finset (Finset V')) :
      Set (Finset V')).PairwiseDisjoint id := fun A hA B hB hne ↦ by
  rcases Finset.mem_image.mp hA with ⟨S, hS, rfl⟩; rcases Finset.mem_image.mp hB with ⟨T, hT, rfl⟩
  refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
  rcases Finset.mem_map.mp hv₁ with ⟨x, hx, rfl⟩; rcases Finset.mem_map.mp hv₂ with ⟨y, hy, hyx⟩
  exact Finset.disjoint_left.mp (h hS hT fun hEq ↦ hne (by subst hEq; rfl)) hx
    (e.injective hyx ▸ hy)
private lemma map_equiv_univ {V V' : Type*} [Fintype V] [Fintype V'] (e : V ≃ V') :
    (Finset.univ : Finset V).map e.toEmbedding = Finset.univ := by
  ext v; simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true, Equiv.coe_toEmbedding]
  exact ⟨e.symm v, by simp⟩
section UnorderedTiling
variable {W V V' : Type*} {H : SimpleGraph W} {G G₁ G₂ : SimpleGraph V}
/-- `H.IsGraphTiling G ℳ`: `ℳ` is a pairwise disjoint collection of copies of `H` in `G`. -/
def IsGraphTiling (H : SimpleGraph W) (G : SimpleGraph V) (ℳ : Finset (Finset V)) : Prop :=
  (ℳ : Set (Finset V)).PairwiseDisjoint id ∧ ∀ S ∈ ℳ, H.SpansCopy G (S : Set V)
theorem isGraphTiling_def (H : SimpleGraph W) (G : SimpleGraph V) (ℳ : Finset (Finset V)) :
    H.IsGraphTiling G ℳ =
      ((ℳ : Set (Finset V)).PairwiseDisjoint id ∧ ∀ S ∈ ℳ, H.SpansCopy G (S : Set V)) := rfl
@[simp, grind =] theorem isGraphTiling_iff {ℳ : Finset (Finset V)} : H.IsGraphTiling G ℳ ↔
    (ℳ : Set (Finset V)).PairwiseDisjoint id ∧ ∀ S ∈ ℳ, H.SpansCopy G (S : Set V) := Iff.rfl
/-- The empty collection is an unordered `H`-tiling. -/
theorem isGraphTiling_empty (H : SimpleGraph W) (G : SimpleGraph V) : H.IsGraphTiling G ∅ := by
  simp [isGraphTiling_iff]
/-- Passing to a supergraph preserves unordered `H`-tilings. -/
theorem IsGraphTiling.mono_graph {ℳ : Finset (Finset V)} (h : H.IsGraphTiling G₁ ℳ)
    (hle : G₁ ≤ G₂) : H.IsGraphTiling G₂ ℳ := ⟨h.1, fun S hS ↦ (h.2 S hS).mono_graph hle⟩
/-- The number of vertices covered by an `H`-tiling `ℳ` is `#ℳ * Fintype.card W`. -/
theorem IsGraphTiling.card_biUnion [Fintype W] [DecidableEq V] {ℳ : Finset (Finset V)}
    (h : H.IsGraphTiling G ℳ) : #(ℳ.biUnion id) = #ℳ * Fintype.card W := by
  rw [Finset.card_biUnion h.1]
  have hc : ∀ S ∈ ℳ, #(id S) = Fintype.card W := fun S hS ↦ (h.2 S hS).card_eq
  rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
/-- `H.HasPerfectGraphTilingOn G U` means `U` can be partitioned into copies of `H` in `G`. -/
def HasPerfectGraphTilingOn [DecidableEq V] (H : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset V) : Prop := ∃ ℳ, H.IsGraphTiling G ℳ ∧ ℳ.biUnion id = U
theorem hasPerfectGraphTilingOn_def [DecidableEq V] (H : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset V) : H.HasPerfectGraphTilingOn G U =
      ∃ ℳ, H.IsGraphTiling G ℳ ∧ ℳ.biUnion id = U := rfl
@[simp, grind =] theorem hasPerfectGraphTilingOn_iff [DecidableEq V] {U : Finset V} :
    H.HasPerfectGraphTilingOn G U ↔ ∃ ℳ, H.IsGraphTiling G ℳ ∧ ℳ.biUnion id = U := Iff.rfl
/-- `H.HasPerfectGraphTiling G` means `G` has a perfect `H`-tiling covering all vertices. -/
def HasPerfectGraphTiling [Fintype V] [DecidableEq V] (H : SimpleGraph W) (G : SimpleGraph V) :
    Prop := H.HasPerfectGraphTilingOn G Finset.univ
theorem hasPerfectGraphTiling_def [Fintype V] [DecidableEq V] (H : SimpleGraph W)
    (G : SimpleGraph V) : H.HasPerfectGraphTiling G = H.HasPerfectGraphTilingOn G Finset.univ := rfl
@[simp, grind =] theorem hasPerfectGraphTiling_iff [Fintype V] [DecidableEq V] :
    H.HasPerfectGraphTiling G ↔ H.HasPerfectGraphTilingOn G Finset.univ := Iff.rfl
/-- `H.HasPropGraphTiling G x`: `G` has an `H`-tiling covering at least `x * |V|` vertices. -/
def HasPropGraphTiling [Fintype V] [DecidableEq V] (H : SimpleGraph W) (G : SimpleGraph V)
    (x : ℝ) : Prop := ∃ ℳ, H.IsGraphTiling G ℳ ∧ x * (Fintype.card V : ℝ) ≤ (#(ℳ.biUnion id) : ℝ)
theorem hasPropGraphTiling_def [Fintype V] [DecidableEq V] (H : SimpleGraph W) (G : SimpleGraph V)
    (x : ℝ) : H.HasPropGraphTiling G x =
      ∃ ℳ, H.IsGraphTiling G ℳ ∧ x * (Fintype.card V : ℝ) ≤ (#(ℳ.biUnion id) : ℝ) := rfl
@[simp, grind =] theorem hasPropGraphTiling_iff [Fintype V] [DecidableEq V] {x : ℝ} :
    H.HasPropGraphTiling G x ↔
      ∃ ℳ, H.IsGraphTiling G ℳ ∧ x * (Fintype.card V : ℝ) ≤ (#(ℳ.biUnion id) : ℝ) := Iff.rfl
/-- The empty vertex subset always has a perfect `H`-tiling. -/
theorem HasPerfectGraphTilingOn.empty [DecidableEq V] (H : SimpleGraph W) (G : SimpleGraph V) :
    H.HasPerfectGraphTilingOn G ∅ := ⟨∅, isGraphTiling_empty H G, by simp⟩
/-- Passing to a supergraph preserves `HasPerfectGraphTilingOn`. -/
theorem HasPerfectGraphTilingOn.mono_graph [DecidableEq V] {U : Finset V}
    (h : H.HasPerfectGraphTilingOn G₁ U) (hle : G₁ ≤ G₂) : H.HasPerfectGraphTilingOn G₂ U :=
  let ⟨ℳ, hℳ, hU⟩ := h; ⟨ℳ, hℳ.mono_graph hle, hU⟩
/-- If `U` has a perfect `H`-tiling, then `|W|` divides `|U|`. -/
theorem HasPerfectGraphTilingOn.dvd_card [Fintype W] [DecidableEq V] {U : Finset V}
    (h : H.HasPerfectGraphTilingOn G U) : Fintype.card W ∣ #U :=
  let ⟨ℳ, hℳ, hU⟩ := h; ⟨#ℳ, by rw [← hU, hℳ.card_biUnion, mul_comm]⟩
/-- Pushing an unordered tiling forward along a graph isomorphism. -/
theorem IsGraphTiling.map_iso [DecidableEq V'] {G' : SimpleGraph V'} (e : G ≃g G')
    {ℳ : Finset (Finset V)} (h : H.IsGraphTiling G ℳ) :
    H.IsGraphTiling G' (ℳ.image (Finset.map e.toEquiv.toEmbedding)) :=
  ⟨pairwiseDisjoint_image_map_equiv e.toEquiv h.1, fun A hA ↦
    let ⟨S, hS, hEq⟩ := Finset.mem_image.mp hA
    hEq ▸ by simpa [Finset.coe_map] using (h.2 S hS).map_iso e⟩
/-- Graph isomorphisms preserve `HasPerfectGraphTilingOn`. -/
theorem hasPerfectGraphTilingOn_iso_iff [DecidableEq V] [DecidableEq V'] {G' : SimpleGraph V'}
    (e : G ≃g G') {U : Finset V} :
    H.HasPerfectGraphTilingOn G' (U.map e.toEquiv.toEmbedding) ↔ H.HasPerfectGraphTilingOn G U :=
  ⟨fun ⟨ℳ, hℳ, hU⟩ ↦ ⟨ℳ.image (Finset.map e.symm.toEquiv.toEmbedding), hℳ.map_iso e.symm, by
      rw [biUnion_image_map_equiv, hU]; ext v; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, hEq⟩ ↦ by simpa [← hEq] using hu,
        fun hv ↦ ⟨e v, ⟨v, hv, rfl⟩, by simp⟩⟩⟩,
    fun ⟨ℳ, hℳ, hU⟩ ↦ ⟨ℳ.image (Finset.map e.toEquiv.toEmbedding), hℳ.map_iso e,
      by rw [biUnion_image_map_equiv, hU]⟩⟩
/-- Graph isomorphisms preserve `HasPerfectGraphTiling`. -/
theorem hasPerfectGraphTiling_iso_iff [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V']
    {G' : SimpleGraph V'} (e : G ≃g G') :
    H.HasPerfectGraphTiling G' ↔ H.HasPerfectGraphTiling G := by
  simpa [hasPerfectGraphTiling_iff, map_equiv_univ e.toEquiv] using
    hasPerfectGraphTilingOn_iso_iff (H := H) e (U := Finset.univ)
/-- Graph isomorphisms preserve `HasPropGraphTiling`. -/
theorem hasPropGraphTiling_iso_iff [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V']
    {G' : SimpleGraph V'} (e : G ≃g G') {x : ℝ} :
    H.HasPropGraphTiling G' x ↔ H.HasPropGraphTiling G x := by
  have hcard : Fintype.card V' = Fintype.card V := Fintype.card_congr e.symm.toEquiv
  exact ⟨fun ⟨ℳ, hℳ, hx⟩ ↦ ⟨ℳ.image (Finset.map e.symm.toEquiv.toEmbedding), hℳ.map_iso e.symm,
      by rwa [biUnion_image_map_equiv, Finset.card_map, ← hcard]⟩,
    fun ⟨ℳ, hℳ, hx⟩ ↦ ⟨ℳ.image (Finset.map e.toEquiv.toEmbedding), hℳ.map_iso e,
      by rwa [biUnion_image_map_equiv, Finset.card_map, hcard]⟩⟩
end UnorderedTiling
section OrderedTiling
variable {W V V' : Type*} [Preorder W] [Preorder V] [Preorder V']
  {H : SimpleGraph W} {G G₁ G₂ : SimpleGraph V}
/-- `H.IsOrderedTiling G ℳ`: `ℳ` is a pairwise disjoint collection of ordered copies of `H`. -/
def IsOrderedTiling (H : SimpleGraph W) (G : SimpleGraph V) (ℳ : Finset (Finset V)) : Prop :=
  (ℳ : Set (Finset V)).PairwiseDisjoint id ∧ ∀ S ∈ ℳ, H.SpansOrderedCopy G (S : Set V)
theorem isOrderedTiling_def (H : SimpleGraph W) (G : SimpleGraph V) (ℳ : Finset (Finset V)) :
    H.IsOrderedTiling G ℳ = ((ℳ : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ S ∈ ℳ, H.SpansOrderedCopy G (S : Set V)) := rfl
@[simp, grind =] theorem isOrderedTiling_iff {ℳ : Finset (Finset V)} : H.IsOrderedTiling G ℳ ↔
    (ℳ : Set (Finset V)).PairwiseDisjoint id ∧ ∀ S ∈ ℳ, H.SpansOrderedCopy G (S : Set V) := Iff.rfl
/-- An ordered `H`-tiling is in particular an unordered `H`-tiling. -/
theorem IsOrderedTiling.isGraphTiling {ℳ : Finset (Finset V)} (h : H.IsOrderedTiling G ℳ) :
    H.IsGraphTiling G ℳ := ⟨h.1, fun S hS ↦ (h.2 S hS).spansCopy⟩
/-- The empty collection is an ordered `H`-tiling. -/
theorem isOrderedTiling_empty (H : SimpleGraph W) (G : SimpleGraph V) : H.IsOrderedTiling G ∅ := by
  simp [isOrderedTiling_iff]
/-- Passing to a supergraph preserves ordered `H`-tilings. -/
theorem IsOrderedTiling.mono_graph {ℳ : Finset (Finset V)} (h : H.IsOrderedTiling G₁ ℳ)
    (hle : G₁ ≤ G₂) : H.IsOrderedTiling G₂ ℳ := ⟨h.1, fun S hS ↦ (h.2 S hS).mono_graph hle⟩
/-- The number of vertices covered by an ordered `H`-tiling `ℳ` is `#ℳ * Fintype.card W`. -/
theorem IsOrderedTiling.card_biUnion [Fintype W] [DecidableEq V] {ℳ : Finset (Finset V)}
    (h : H.IsOrderedTiling G ℳ) : #(ℳ.biUnion id) = #ℳ * Fintype.card W :=
  h.isGraphTiling.card_biUnion
/-- `H.HasPerfectOrderedTilingOn G U`: `U` partitions into ordered copies of `H` in `G`. -/
def HasPerfectOrderedTilingOn [DecidableEq V] (H : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset V) : Prop := ∃ ℳ, H.IsOrderedTiling G ℳ ∧ ℳ.biUnion id = U
theorem hasPerfectOrderedTilingOn_def [DecidableEq V] (H : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset V) : H.HasPerfectOrderedTilingOn G U =
      ∃ ℳ, H.IsOrderedTiling G ℳ ∧ ℳ.biUnion id = U := rfl
@[simp, grind =] theorem hasPerfectOrderedTilingOn_iff [DecidableEq V] {U : Finset V} :
    H.HasPerfectOrderedTilingOn G U ↔ ∃ ℳ, H.IsOrderedTiling G ℳ ∧ ℳ.biUnion id = U := Iff.rfl
/-- `H.HasPerfectOrderedTiling G`: `G` has a perfect ordered `H`-tiling covering all vertices. -/
def HasPerfectOrderedTiling [Fintype V] [DecidableEq V] (H : SimpleGraph W) (G : SimpleGraph V) :
    Prop := H.HasPerfectOrderedTilingOn G Finset.univ
theorem hasPerfectOrderedTiling_def [Fintype V] [DecidableEq V] (H : SimpleGraph W)
    (G : SimpleGraph V) : H.HasPerfectOrderedTiling G =
      H.HasPerfectOrderedTilingOn G Finset.univ := rfl
@[simp, grind =] theorem hasPerfectOrderedTiling_iff [Fintype V] [DecidableEq V] :
    H.HasPerfectOrderedTiling G ↔ H.HasPerfectOrderedTilingOn G Finset.univ := Iff.rfl
/-- `H.HasPropOrderedTiling G x`: `G` has an ordered `H`-tiling covering `≥ x * |V|` vertices. -/
def HasPropOrderedTiling [Fintype V] [DecidableEq V] (H : SimpleGraph W) (G : SimpleGraph V)
    (x : ℝ) : Prop := ∃ ℳ, H.IsOrderedTiling G ℳ ∧ x * (Fintype.card V : ℝ) ≤ (#(ℳ.biUnion id) : ℝ)
theorem hasPropOrderedTiling_def [Fintype V] [DecidableEq V] (H : SimpleGraph W) (G : SimpleGraph V)
    (x : ℝ) : H.HasPropOrderedTiling G x =
      ∃ ℳ, H.IsOrderedTiling G ℳ ∧ x * (Fintype.card V : ℝ) ≤ (#(ℳ.biUnion id) : ℝ) := rfl
@[simp, grind =] theorem hasPropOrderedTiling_iff [Fintype V] [DecidableEq V] {x : ℝ} :
    H.HasPropOrderedTiling G x ↔
      ∃ ℳ, H.IsOrderedTiling G ℳ ∧ x * (Fintype.card V : ℝ) ≤ (#(ℳ.biUnion id) : ℝ) := Iff.rfl
/-- `H.HasOrderedCover G`: every vertex of `G` belongs to an ordered copy of `H` in `G`. -/
def HasOrderedCover (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ f : H.OrderedCopy G, v ∈ Set.range f
theorem hasOrderedCover_def (H : SimpleGraph W) (G : SimpleGraph V) :
    H.HasOrderedCover G = ∀ v : V, ∃ f : H.OrderedCopy G, v ∈ Set.range f := rfl
@[simp, grind =] theorem hasOrderedCover_iff :
    H.HasOrderedCover G ↔ ∀ v : V, ∃ f : H.OrderedCopy G, v ∈ Set.range f := Iff.rfl
/-- `H.IsOrderedAbsorbingSet G S Wset`: both `S` and `Wset ∪ S` have perfect ordered tilings. -/
def IsOrderedAbsorbingSet [DecidableEq V] (H : SimpleGraph W) (G : SimpleGraph V)
    (S Wset : Finset V) : Prop :=
  H.HasPerfectOrderedTilingOn G S ∧ H.HasPerfectOrderedTilingOn G (Wset ∪ S)
theorem isOrderedAbsorbingSet_def [DecidableEq V] (H : SimpleGraph W) (G : SimpleGraph V)
    (S Wset : Finset V) : H.IsOrderedAbsorbingSet G S Wset =
      (H.HasPerfectOrderedTilingOn G S ∧ H.HasPerfectOrderedTilingOn G (Wset ∪ S)) := rfl
@[simp, grind =] theorem isOrderedAbsorbingSet_iff [DecidableEq V] {S Wset : Finset V} :
    H.IsOrderedAbsorbingSet G S Wset ↔
      H.HasPerfectOrderedTilingOn G S ∧ H.HasPerfectOrderedTilingOn G (Wset ∪ S) := Iff.rfl
/-- A perfect ordered tiling on `U` is in particular an unordered perfect tiling on `U`. -/
theorem HasPerfectOrderedTilingOn.hasPerfectGraphTilingOn [DecidableEq V] {U : Finset V}
    (h : H.HasPerfectOrderedTilingOn G U) : H.HasPerfectGraphTilingOn G U :=
  let ⟨ℳ, hℳ, hU⟩ := h; ⟨ℳ, hℳ.isGraphTiling, hU⟩
/-- A perfect ordered tiling on `U` forces `Fintype.card W ∣ #U`. -/
theorem HasPerfectOrderedTilingOn.dvd_card [Fintype W] [DecidableEq V] {U : Finset V}
    (h : H.HasPerfectOrderedTilingOn G U) : Fintype.card W ∣ #U :=
  h.hasPerfectGraphTilingOn.dvd_card
/-- The empty vertex set always admits a perfect ordered `H`-tiling. -/
theorem HasPerfectOrderedTilingOn.empty [DecidableEq V] (H : SimpleGraph W) (G : SimpleGraph V) :
    H.HasPerfectOrderedTilingOn G ∅ := ⟨∅, isOrderedTiling_empty H G, by simp⟩
/-- A single vertex set spanning an ordered copy of `H` admits a perfect ordered `H`-tiling. -/
theorem HasPerfectOrderedTilingOn.of_spansOrderedCopy [DecidableEq V] {S : Finset V}
    (h : H.SpansOrderedCopy G (S : Set V)) : H.HasPerfectOrderedTilingOn G S :=
  ⟨{S}, ⟨by simp, fun T hT ↦ by simpa [Finset.mem_singleton.mp hT] using h⟩, by simp⟩
/-- Passing to a supergraph preserves `HasPerfectOrderedTilingOn`. -/
theorem HasPerfectOrderedTilingOn.mono_graph [DecidableEq V] {U : Finset V}
    (h : H.HasPerfectOrderedTilingOn G₁ U) (hle : G₁ ≤ G₂) : H.HasPerfectOrderedTilingOn G₂ U :=
  let ⟨ℳ, hℳ, hU⟩ := h; ⟨ℳ, hℳ.mono_graph hle, hU⟩
/-- The disjoint union of two sets with perfect ordered `H`-tilings has one. -/
theorem HasPerfectOrderedTilingOn.union [DecidableEq V] {U₁ U₂ : Finset V}
    (h₁ : H.HasPerfectOrderedTilingOn G U₁) (h₂ : H.HasPerfectOrderedTilingOn G U₂)
    (hdisj : Disjoint U₁ U₂) : H.HasPerfectOrderedTilingOn G (U₁ ∪ U₂) := by
  rcases h₁ with ⟨ℳ₁, hℳ₁, rfl⟩; rcases h₂ with ⟨ℳ₂, hℳ₂, rfl⟩
  refine ⟨ℳ₁ ∪ ℳ₂, ⟨fun A hA B hB hne ↦ ?_, fun S hS ↦ ?_⟩, Finset.union_biUnion⟩
  · rcases Finset.mem_union.mp hA with hA₁ | hA₂ <;> rcases Finset.mem_union.mp hB with hB₁ | hB₂
    · exact hℳ₁.1 hA₁ hB₁ hne
    · exact Disjoint.mono (Finset.subset_biUnion_of_mem id hA₁)
        (Finset.subset_biUnion_of_mem id hB₂) hdisj
    · exact (Disjoint.mono (Finset.subset_biUnion_of_mem id hB₁)
        (Finset.subset_biUnion_of_mem id hA₂) hdisj).symm
    · exact hℳ₂.1 hA₂ hB₂ hne
  · exact (Finset.mem_union.mp hS).elim (hℳ₁.2 S) (hℳ₂.2 S)
/-- A pairwise disjoint finite union of sets with perfect ordered `H`-tilings has one. -/
theorem HasPerfectOrderedTilingOn.biUnion [DecidableEq V] {ι : Type*}
    {s : Finset ι} {f : ι → Finset V} (hdisj : (s : Set ι).PairwiseDisjoint f)
    (htil : ∀ i ∈ s, H.HasPerfectOrderedTilingOn G (f i)) :
    H.HasPerfectOrderedTilingOn G (s.biUnion f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasPerfectOrderedTilingOn.empty H G
  | @insert a t ha ih =>
    rw [Finset.biUnion_insert]
    have ha_disj : Disjoint (f a) (t.biUnion f) := Finset.disjoint_left.mpr fun v hva hvt ↦ by
      rcases Finset.mem_biUnion.mp hvt with ⟨b, hb, hvb⟩
      exact Finset.disjoint_left.mp (hdisj (Finset.mem_insert_self a t)
        (Finset.mem_insert_of_mem hb) (fun hEq ↦ ha (hEq ▸ hb))) hva hvb
    exact (htil a (Finset.mem_insert_self a t)).union
      (ih (hdisj.subset (by simp)) fun b hb ↦ htil b (Finset.mem_insert_of_mem hb)) ha_disj
/-- A perfect ordered `H`-tiling of `U` in `G` is equivalent to one of `G.induce U`. -/
theorem HasPerfectOrderedTilingOn.iff_induce [DecidableEq V] {U : Finset V} :
    H.HasPerfectOrderedTilingOn G U ↔ H.HasPerfectOrderedTiling (G.induce (U : Set V)) := by
  classical
  constructor
  · rintro ⟨ℳ, hℳ, hU⟩
    let liftS (S : Finset V) : Finset (U : Set V) := Finset.univ.filter fun u ↦ (u : V) ∈ S
    refine ⟨ℳ.image liftS, ⟨fun A hA B hB hne ↦ ?_, fun A hA ↦ ?_⟩, ?_⟩
    · rcases Finset.mem_image.mp hA with ⟨S, hS, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨T, hT, rfl⟩
      exact Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ Finset.disjoint_left.mp
        (hℳ.1 hS hT fun hEq ↦ hne (by subst hEq; rfl))
        (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2
    · rcases Finset.mem_image.mp hA with ⟨S, hS, rfl⟩; rcases hℳ.2 S hS with ⟨f, hf⟩
      refine ⟨OrderedCopy.mk' (fun w ↦ ⟨f w, Finset.mem_coe.mpr (hU ▸ Finset.mem_biUnion.mpr
          ⟨S, hS, Finset.mem_coe.mp (hf ▸ Set.mem_range_self w)⟩)⟩)
        (fun _ _ h ↦ f.strictMono h) (fun h ↦ f.map_adj h)
        (fun _ _ h ↦ f.injective (congrArg Subtype.val h)), ?_⟩
      ext u; simp only [Set.mem_range, Finset.mem_coe, liftS, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨fun ⟨w, hw⟩ ↦ by
          have hval : f w = u.val := congrArg Subtype.val hw
          exact hval ▸ Finset.mem_coe.mp (hf ▸ Set.mem_range_self w),
        fun hu ↦ let ⟨w, hw⟩ := hf.symm ▸ (Finset.mem_coe.mpr hu); ⟨w, Subtype.ext hw⟩⟩
    · ext u; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_univ, iff_true]
      rcases Finset.mem_biUnion.mp
          (by rw [hU]; exact Finset.mem_coe.mp u.property) with ⟨S, hS, huS⟩
      exact ⟨liftS S, ⟨S, hS, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩⟩
  · rintro ⟨ℳ, hℳ, hU⟩
    let dropS (S : Finset (U : Set V)) : Finset V := S.image Subtype.val
    refine ⟨ℳ.image dropS, ⟨fun A hA B hB hne ↦ ?_, fun A hA ↦ ?_⟩, ?_⟩
    · rcases Finset.mem_image.mp hA with ⟨S, hS, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨T, hT, rfl⟩
      refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
      rcases Finset.mem_image.mp hv₁ with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hv₂ with ⟨u₂, hu₂, hEq⟩
      exact Finset.disjoint_left.mp (hℳ.1 hS hT fun h ↦ hne (by subst h; rfl)) hu₁
        (Subtype.ext hEq ▸ hu₂)
    · rcases Finset.mem_image.mp hA with ⟨S, hS, rfl⟩; rcases hℳ.2 S hS with ⟨f, hf⟩
      refine ⟨(OrderedCopy.induce G (U : Set V)).comp f, ?_⟩
      ext v; simp only [Set.mem_range, OrderedCopy.comp_apply, OrderedCopy.induce_apply,
        Finset.mem_coe, dropS, Finset.mem_image]
      exact ⟨fun ⟨w, hw⟩ ↦ ⟨f w, Finset.mem_coe.mp (hf ▸ Set.mem_range_self w), hw⟩,
        fun ⟨u, hu, hvu⟩ ↦ let ⟨w, hw⟩ := hf.symm ▸ (Finset.mem_coe.mpr hu)
          ⟨w, (congrArg Subtype.val hw).trans hvu⟩⟩
    · ext v; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
      refine ⟨fun ⟨_, ⟨S, _, rfl⟩, hv⟩ ↦ ?_, fun hv ↦ ?_⟩
      · rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩
        exact u.property
      · let u : (U : Set V) := ⟨v, Finset.mem_coe.mpr hv⟩
        rcases Finset.mem_biUnion.mp (hU.symm ▸ Finset.mem_univ u) with ⟨S, hS, huS⟩
        exact ⟨dropS S, ⟨S, hS, rfl⟩, Finset.mem_image.mpr ⟨u, huS, rfl⟩⟩
/-- Every perfect ordered `H`-tiling induces an ordered `H`-cover. -/
theorem HasPerfectOrderedTiling.hasOrderedCover [Fintype V] [DecidableEq V]
    (h : H.HasPerfectOrderedTiling G) : H.HasOrderedCover G := fun v ↦
  let ⟨_, hℳ, huniv⟩ := h
  let ⟨S, hS, hvS⟩ := Finset.mem_biUnion.mp (huniv.symm ▸ Finset.mem_univ v)
  let ⟨f, hf⟩ := hℳ.2 S hS; ⟨f, hf.symm ▸ Finset.mem_coe.mpr hvS⟩
/-- Every perfect ordered `H`-tiling is a proportional ordered `H`-tiling of proportion `1`. -/
theorem HasPerfectOrderedTiling.hasPropOrderedTiling_one [Fintype V] [DecidableEq V]
    (h : H.HasPerfectOrderedTiling G) : H.HasPropOrderedTiling G 1 :=
  let ⟨ℳ, hℳ, huniv⟩ := h; ⟨ℳ, hℳ, by rw [huniv, Finset.card_univ, one_mul]⟩
/-- Proportional ordered `H`-tilings are antimonotone in the proportion `x`. -/
theorem HasPropOrderedTiling.mono_prop [Fintype V] [DecidableEq V] {x y : ℝ}
    (h : H.HasPropOrderedTiling G x) (hyx : y ≤ x) : H.HasPropOrderedTiling G y :=
  let ⟨ℳ, hℳ, hx⟩ := h; ⟨ℳ, hℳ, (mul_le_mul_of_nonneg_right hyx (Nat.cast_nonneg _)).trans hx⟩
/-- Passing to a supergraph preserves `HasPropOrderedTiling`. -/
theorem HasPropOrderedTiling.mono_graph [Fintype V] [DecidableEq V] {x : ℝ}
    (h : H.HasPropOrderedTiling G₁ x) (hle : G₁ ≤ G₂) : H.HasPropOrderedTiling G₂ x :=
  let ⟨ℳ, hℳ, hx⟩ := h; ⟨ℳ, hℳ.mono_graph hle, hx⟩
/-- Pushing an ordered tiling forward along an order isomorphism. -/
theorem IsOrderedTiling.mapOrderIso [DecidableEq V'] (e : V ≃o V') {ℳ : Finset (Finset V)}
    (h : H.IsOrderedTiling G ℳ) :
    H.IsOrderedTiling (G.map e.toEquiv) (ℳ.image (Finset.map e.toEquiv.toEmbedding)) :=
  ⟨pairwiseDisjoint_image_map_equiv e.toEquiv h.1, fun A hA ↦
    let ⟨S, hS, hEq⟩ := Finset.mem_image.mp hA
    hEq ▸ by simpa [Finset.coe_map] using (h.2 S hS).map_orderIso e⟩
/-- `HasPerfectOrderedTilingOn` is invariant under pushing forward along an order isomorphism. -/
theorem hasPerfectOrderedTilingOn_mapOrderIso_iff [DecidableEq V] [DecidableEq V']
    (e : V ≃o V') {U : Finset V} :
    H.HasPerfectOrderedTilingOn (G.map e.toEquiv) (U.map e.toEquiv.toEmbedding) ↔
      H.HasPerfectOrderedTilingOn G U := by
  refine ⟨fun ⟨ℳ, hℳ, hU⟩ ↦ ⟨ℳ.image (Finset.map e.symm.toEquiv.toEmbedding),
      ⟨pairwiseDisjoint_image_map_equiv e.symm.toEquiv hℳ.1, fun A hA ↦ ?_⟩,
      by rw [biUnion_image_map_equiv, hU]; ext v; simp⟩,
    fun ⟨ℳ, hℳ, hU⟩ ↦ ⟨ℳ.image (Finset.map e.toEquiv.toEmbedding), hℳ.mapOrderIso e,
      by rw [biUnion_image_map_equiv, hU]⟩⟩
  rcases Finset.mem_image.mp hA with ⟨S, hS, rfl⟩
  have hEq : (S : Set V') = e '' ((S.map e.symm.toEquiv.toEmbedding : Finset V) : Set V) := by
    ext v'; simp only [Finset.mem_coe, Set.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun hv' ↦ ⟨e.symm v', ⟨v', hv', rfl⟩, by simp⟩,
      fun ⟨_, ⟨u, hu, rfl⟩, hEq⟩ ↦ by simpa [← hEq] using hu⟩
  exact (spansOrderedCopy_map_orderIso_iff e).mp (hEq ▸ hℳ.2 S hS)
/-- `HasPerfectOrderedTiling` is invariant under pushing forward along an order isomorphism. -/
theorem hasPerfectOrderedTiling_mapOrderIso_iff [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V'] (e : V ≃o V') :
    H.HasPerfectOrderedTiling (G.map e.toEquiv) ↔ H.HasPerfectOrderedTiling G := by
  simpa [hasPerfectOrderedTiling_iff, map_equiv_univ e.toEquiv] using
    hasPerfectOrderedTilingOn_mapOrderIso_iff (H := H) (G := G) e (U := Finset.univ)
/-- Every subset of an ordered graph admits a perfect ordered `Fin 1`-tiling. -/
theorem hasPerfectOrderedTilingOn_fin_one [DecidableEq V] (H : SimpleGraph (Fin 1))
    (G : SimpleGraph V) (U : Finset V) : H.HasPerfectOrderedTilingOn G U := by
  refine ⟨U.image (fun v ↦ ({v} : Finset V)), ⟨fun A hA B hB hne ↦ ?_, fun A hA ↦ ?_⟩,
    by ext v; simp⟩
  · rcases Finset.mem_image.mp hA with ⟨u, _, rfl⟩; rcases Finset.mem_image.mp hB with ⟨v, _, rfl⟩
    exact Finset.disjoint_singleton.mpr fun huv ↦ hne (by subst huv; rfl)
  · rcases Finset.mem_image.mp hA with ⟨v, _, rfl⟩
    refine ⟨OrderedCopy.ofStrictMono (fun _ : Fin 1 ↦ v) (fun i j hij ↦ by omega)
      (fun {i j} hij ↦ (H.ne_of_adj hij (Subsingleton.elim i j)).elim), ?_⟩
    ext u; simp only [Set.mem_range, Finset.coe_singleton, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hu⟩ ↦ hu.symm, fun hu ↦ ⟨0, hu.symm⟩⟩

end OrderedTiling

/-! ### 2. Ordered absorbing chains and chain concatenation -/

section OrderedChains

/-- The finset of all `k`-element vertex subsets `X` of `Fin n` such that both `insert x X` and
`insert y X` admit perfect ordered `H`-tilings in `G`. -/
noncomputable def orderedChains {h n : ℕ} (H : SimpleGraph (Fin h)) (G : SimpleGraph (Fin n))
    (k : ℕ) (x y : Fin n) : Finset (Finset (Fin n)) :=
  @Finset.filter (Finset (Fin n)) (fun X ↦ H.HasPerfectOrderedTilingOn G (insert x X) ∧
    H.HasPerfectOrderedTilingOn G (insert y X)) (fun _ ↦ Classical.propDecidable _)
    ((Finset.univ : Finset (Fin n)).powersetCard k)
theorem orderedChains_def {h n : ℕ} (H : SimpleGraph (Fin h)) (G : SimpleGraph (Fin n)) (k : ℕ)
    (x y : Fin n) : H.orderedChains G k x y = @Finset.filter (Finset (Fin n))
      (fun X ↦ H.HasPerfectOrderedTilingOn G (insert x X) ∧
        H.HasPerfectOrderedTilingOn G (insert y X)) (fun _ ↦ Classical.propDecidable _)
      ((Finset.univ : Finset (Fin n)).powersetCard k) := rfl
@[simp, grind =] theorem mem_orderedChains {h n : ℕ} {H : SimpleGraph (Fin h)}
    {G : SimpleGraph (Fin n)} {k : ℕ} {x y : Fin n} {X : Finset (Fin n)} :
    X ∈ H.orderedChains G k x y ↔ #X = k ∧ H.HasPerfectOrderedTilingOn G (insert x X) ∧
      H.HasPerfectOrderedTilingOn G (insert y X) := by simp [orderedChains]

/-- `orderedChains` is symmetric in its two endpoint vertices `x` and `y`. -/
theorem orderedChains_comm {h n : ℕ} (H : SimpleGraph (Fin h)) (G : SimpleGraph (Fin n))
    (k : ℕ) (x y : Fin n) : H.orderedChains G k x y = H.orderedChains G k y x := by
  ext X; simp only [mem_orderedChains]; tauto

/-- When `h ≥ 2` and `X` is an `(s * h - 1)`-chain between `x` and `y`, neither `x` nor `y`
belongs to `X`. -/
theorem notMem_of_mem_orderedChains {h n s : ℕ} (hh : 2 ≤ h) (hs : 1 ≤ s)
    {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)} {x y : Fin n} {X : Finset (Fin n)}
    (hX : X ∈ H.orderedChains G (s * h - 1) x y) : x ∉ X ∧ y ∉ X := by
  rcases mem_orderedChains.mp hX with ⟨hcard, hx, hy⟩
  have hnot : ∀ u : Fin n, H.HasPerfectOrderedTilingOn G (insert u X) → u ∉ X := fun u hu huX ↦ by
    have hdvd : h ∣ #(insert u X) := by simpa using hu.dvd_card
    rw [Finset.insert_eq_of_mem huX, hcard] at hdvd
    have hmod : (s * h - 1) % h = h - 1 := by
      cases s with
      | zero => omega
      | succ m =>
        rw [show (m + 1) * h - 1 = m * h + (h - 1) by rw [Nat.add_mul, one_mul]; omega,
          Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have h0 := Nat.dvd_iff_mod_eq_zero.mp hdvd; omega
  exact ⟨hnot x hx, hnot y hy⟩

private lemma card_chains_disjoint_ge {h n m : ℕ} {β : ℝ} (hm : 1 ≤ m)
    {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)} {x y : Fin n} {F : Finset (Fin n)}
    (hchain : β * (n : ℝ) ^ m ≤ (#(H.orderedChains G m x y) : ℝ))
    (hF : (#F : ℝ) ≤ (β / 2) * (n : ℝ)) :
    (β / 2) * (n : ℝ) ^ m ≤ (#((H.orderedChains G m x y).filter fun X ↦ Disjoint X F) : ℝ) := by
  classical
  set S := H.orderedChains G m x y
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun X ↦ Disjoint X F)
  have hsub : S.filter (fun X ↦ ¬ Disjoint X F) ⊆ F.biUnion fun v ↦
      ((Finset.univ : Finset (Fin n)).powersetCard (m - 1)).image (insert v) := fun X hX ↦ by
    rcases Finset.mem_filter.mp hX with ⟨hXS, hnd⟩
    rcases Finset.not_disjoint_iff.mp hnd with ⟨v, hvX, hvF⟩
    exact Finset.mem_biUnion.mpr ⟨v, hvF, Finset.mem_image.mpr ⟨X.erase v,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_erase_of_mem hvX, (mem_orderedChains.mp hXS).1]⟩,
      Finset.insert_erase hvX⟩⟩
  have hbad : #(S.filter (fun X ↦ ¬ Disjoint X F)) ≤ #F * n ^ (m - 1) :=
    ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans <|
      (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le.trans
        (by simpa using Nat.choose_le_pow n (m - 1))).trans (by simp)
  have hreal : (#S : ℝ) ≤ (#(S.filter (fun X ↦ Disjoint X F)) : ℝ) +
      (#F : ℝ) * (n : ℝ) ^ (m - 1) := by exact_mod_cast (show #S ≤ _ + _ by omega)
  have hpow : (n : ℝ) ^ m = (n : ℝ) * (n : ℝ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
  have hterm : (#F : ℝ) * (n : ℝ) ^ (m - 1) ≤ (β / 2) * (n : ℝ) ^ m := by
    rw [hpow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hF (by positivity)
  linarith

private lemma nat_choose_ge_div_factorial {n m : ℕ} (hn : 2 * m ≤ n) :
    ((n : ℝ) / 2) ^ m / (m.factorial : ℝ) ≤ (n.choose m : ℝ) := by
  have hdesc : ∀ k ≤ m, ((n : ℝ) / 2) ^ k ≤ (n.descFactorial k : ℝ) := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ, mul_comm ((n - k : ℕ) : ℝ)]
      have hsub : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        linarith [show (2 * k : ℝ) ≤ (n : ℝ) by exact_mod_cast (show 2 * k ≤ n by omega)]
      exact mul_le_mul (ih (by omega)) hsub (by positivity) (by positivity)
  rw [div_le_iff₀ (by positivity), ← Nat.cast_mul, mul_comm,
    ← Nat.descFactorial_eq_factorial_mul_choose]
  exact hdesc m le_rfl

/-- **Chain concatenation lemma**: if `x` and `y` both admit at least `β * n ^ (s₁ * h - 1)` and
`β * n ^ (s₂ * h - 1)` ordered chains to every vertex `z` in a linear-size set `A` (excluding
`x` and `y`), then `x` and `y` are joined by `Ω(n ^ ((s₁ + s₂) * h - 1))` ordered
`(s₁ + s₂)`-chains. -/
theorem exists_orderedChains_concat {h s₁ s₂ : ℕ} {α β : ℝ}
    (hh : 1 ≤ h) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hα : 0 < α) (hβ : 0 < β) :
    ∃ (γ : ℝ) (n₀ : ℕ), 0 < γ ∧ ∀ (n : ℕ), n₀ ≤ n →
      ∀ (H : SimpleGraph (Fin h)) (G : SimpleGraph (Fin n)) (x y : Fin n) (A : Finset (Fin n)),
        x ∉ A → y ∉ A → α * (n : ℝ) ≤ (#A : ℝ) →
        (∀ z ∈ A, β * (n : ℝ) ^ (s₁ * h - 1) ≤ (#(H.orderedChains G (s₁ * h - 1) x z) : ℝ)) →
        (∀ z ∈ A, β * (n : ℝ) ^ (s₂ * h - 1) ≤ (#(H.orderedChains G (s₂ * h - 1) y z) : ℝ)) →
        γ * (n : ℝ) ^ ((s₁ + s₂) * h - 1) ≤
          (#(H.orderedChains G ((s₁ + s₂) * h - 1) x y) : ℝ) := by
  classical
  by_cases hh1 : h = 1
  · subst hh1; set m : ℕ := (s₁ + s₂) * 1 - 1
    refine ⟨(1 / 2 : ℝ) ^ m / (m.factorial : ℝ), 2 * m, by positivity, ?_⟩
    intro n hn H G x y _ _ _ _ _ _
    have hall : H.orderedChains G m x y = (Finset.univ : Finset (Fin n)).powersetCard m := by
      ext X; simp only [mem_orderedChains, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun hX ↦ hX.1, fun hX ↦ ⟨hX, hasPerfectOrderedTilingOn_fin_one H G _,
        hasPerfectOrderedTilingOn_fin_one H G _⟩⟩
    rw [hall, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    linarith [nat_choose_ge_div_factorial (n := n) (m := m) hn,
      show ((n : ℝ) / 2) ^ m / (m.factorial : ℝ) = (1 / 2 : ℝ) ^ m / (m.factorial : ℝ) * (n : ℝ) ^ m
        by rw [show (n : ℝ) / 2 = (1 / 2 : ℝ) * (n : ℝ) by ring, mul_pow]; ring]
  · have hh2 : 2 ≤ h := by omega
    set k₁ : ℕ := s₁ * h - 1; set k₂ : ℕ := s₂ * h - 1; set K : ℕ := (s₁ + s₂) * h - 1
    have hk₁_pos : 1 ≤ k₁ := by have := Nat.le_mul_of_pos_left h hs₁; omega
    have hk₂_pos : 1 ≤ k₂ := by have := Nat.le_mul_of_pos_left h hs₂; omega
    have hK_eq : k₁ + k₂ + 1 = K := by
      have := Nat.le_mul_of_pos_left h hs₁; have := Nat.le_mul_of_pos_left h hs₂
      dsimp only [k₁, k₂, K]; rw [Nat.add_mul]; omega
    set M : ℕ := K * K.choose k₁
    have hM_pos : 0 < M := Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
    set γ : ℝ := α * β ^ 2 / (4 * (M : ℝ))
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt (2 * ((k₁ + 2 : ℕ) : ℝ) / β)
    refine ⟨γ, max n₁ 1, by positivity, fun n hn H G x y A hxA hyA hA hC₁ hC₂ ↦ ?_⟩
    have hβ_sub : (k₁ : ℝ) + 2 ≤ β / 2 * (n : ℝ) := by
      have h1 : 2 * ((k₁ + 2 : ℕ) : ℝ) < (n : ℝ) * β :=
        (div_lt_iff₀ hβ).mp (hn₁.trans_le (by exact_mod_cast le_trans (le_max_left _ _) hn))
      have hcast : ((k₁ + 2 : ℕ) : ℝ) = (k₁ : ℝ) + 2 := by push_cast; ring
      linarith
    let validX₁ (z : Fin n) := (H.orderedChains G k₁ x z).filter fun X₁ ↦ Disjoint X₁ {y}
    let validX₂ (z : Fin n) (X₁ : Finset (Fin n)) :=
      (H.orderedChains G k₂ y z).filter fun X₂ ↦ Disjoint X₂ (insert x X₁)
    let T := A.sigma fun z ↦ (validX₁ z).sigma fun X₁ ↦ validX₂ z X₁
    have hT_card_lower : α * (β / 2) ^ 2 * (n : ℝ) ^ K ≤ (#T : ℝ) := by
      rw [show #T = ∑ z ∈ A, ∑ X₁ ∈ validX₁ z, #(validX₂ z X₁) by simp [T, Finset.card_sigma],
        Nat.cast_sum]
      have hstep : ∀ z ∈ A, (β / 2) ^ 2 * (n : ℝ) ^ (k₁ + k₂) ≤
          ∑ X₁ ∈ validX₁ z, (#(validX₂ z X₁) : ℝ) := fun z hz ↦ by
        calc (β / 2) ^ 2 * (n : ℝ) ^ (k₁ + k₂)
            = ((β / 2) * (n : ℝ) ^ k₁) * ((β / 2) * (n : ℝ) ^ k₂) := by rw [pow_add]; ring
          _ ≤ (#(validX₁ z) : ℝ) * ((β / 2) * (n : ℝ) ^ k₂) :=
                mul_le_mul_of_nonneg_right (card_chains_disjoint_ge hk₁_pos (hC₁ z hz)
                  (by simp; linarith [Nat.cast_nonneg (α := ℝ) k₁])) (by positivity)
          _ = ∑ _X₁ ∈ validX₁ z, (β / 2) * (n : ℝ) ^ k₂ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ X₁ ∈ validX₁ z, (#(validX₂ z X₁) : ℝ) := Finset.sum_le_sum fun X₁ hX₁ ↦
                card_chains_disjoint_ge hk₂_pos (hC₂ z hz) <| by
                  have h1 : (#(insert x X₁) : ℝ) ≤ (k₁ : ℝ) + 1 := by
                    exact_mod_cast ((mem_orderedChains.mp (Finset.mem_filter.mp hX₁).1).1 ▸
                      Finset.card_insert_le x X₁)
                  linarith
      calc α * (β / 2) ^ 2 * (n : ℝ) ^ K
          = (α * (n : ℝ)) * ((β / 2) ^ 2 * (n : ℝ) ^ (k₁ + k₂)) := by rw [← hK_eq, pow_succ]; ring
        _ ≤ (#A : ℝ) * ((β / 2) ^ 2 * (n : ℝ) ^ (k₁ + k₂)) :=
              mul_le_mul_of_nonneg_right hA (by positivity)
        _ = ∑ _z ∈ A, (β / 2) ^ 2 * (n : ℝ) ^ (k₁ + k₂) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ A, ((∑ X₁ ∈ validX₁ z, #(validX₂ z X₁) : ℕ) : ℝ) :=
              Finset.sum_le_sum fun z hz ↦ by simpa [Nat.cast_sum] using hstep z hz
    let φ (t : Σ _z : Fin n, Σ _X₁ : Finset (Fin n), Finset (Fin n)) := insert t.1 (t.2.1 ∪ t.2.2)
    have hφ_mem : ∀ t ∈ T, φ t ∈ H.orderedChains G K x y := fun ⟨z, X₁, X₂⟩ ht ↦ by
      simp only [T, Finset.mem_sigma] at ht; rcases ht with ⟨hzA, hX₁_f, hX₂_f⟩
      rcases Finset.mem_filter.mp hX₁_f with ⟨hX₁_c, hX₁_dy⟩
      rcases Finset.mem_filter.mp hX₂_f with ⟨hX₂_c, hX₂_dx⟩
      have ⟨_, hzX₁⟩ := notMem_of_mem_orderedChains hh2 hs₁ hX₁_c
      have ⟨_, hzX₂⟩ := notMem_of_mem_orderedChains hh2 hs₂ hX₂_c
      have hX₁X₂ := (Finset.disjoint_insert_right.mp hX₂_dx).2.symm
      have hxX₂ : x ∉ X₂ := (Finset.disjoint_insert_right.mp hX₂_dx).1
      have hyX₁ : y ∉ X₁ := by simpa using hX₁_dy
      rcases mem_orderedChains.mp hX₁_c with ⟨hcard₁, htil_xX₁, htil_zX₁⟩
      rcases mem_orderedChains.mp hX₂_c with ⟨hcard₂, htil_yX₂, htil_zX₂⟩
      refine mem_orderedChains.mpr ⟨by rw [Finset.card_insert_of_notMem (by simp [hzX₁, hzX₂]),
        Finset.card_union_of_disjoint hX₁X₂, hcard₁, hcard₂, ← hK_eq], ?_, ?_⟩
      · rw [show insert x (insert z (X₁ ∪ X₂)) = insert x X₁ ∪ insert z X₂ by
          ext u; simp only [Finset.mem_insert, Finset.mem_union]; tauto]
        refine htil_xX₁.union htil_zX₂ (Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_)
        rcases Finset.mem_insert.mp hu₁ with rfl | huX₁ <;>
          rcases Finset.mem_insert.mp hu₂ with hEq' | huX₂ <;>
          first | exact hxA (hEq' ▸ hzA) | exact hxX₂ huX₂ |
            exact hzX₁ (hEq' ▸ huX₁) | exact Finset.disjoint_left.mp hX₁X₂ huX₁ huX₂
      · rw [show insert y (insert z (X₁ ∪ X₂)) = insert z X₁ ∪ insert y X₂ by
          ext u; simp only [Finset.mem_insert, Finset.mem_union]; tauto]
        refine htil_zX₁.union htil_yX₂ (Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_)
        rcases Finset.mem_insert.mp hu₁ with rfl | huX₁ <;>
          rcases Finset.mem_insert.mp hu₂ with hEq' | huX₂ <;>
          first | exact hyA (hEq'.symm ▸ hzA) | exact hzX₂ huX₂ |
            exact hyX₁ (hEq' ▸ huX₁) | exact Finset.disjoint_left.mp hX₁X₂ huX₁ huX₂
    have hfiber : ∀ X ∈ H.orderedChains G K x y, #(T.filter fun t ↦ φ t = X) ≤ M := fun X hX ↦ by
      let ψ (t : Σ _z : Fin n, Σ _X₁ : Finset (Fin n), Finset (Fin n)) := (t.1, t.2.1)
      have hψ_mem : ∀ t ∈ T.filter (fun t ↦ φ t = X), ψ t ∈ X ×ˢ X.powersetCard k₁ := by
        rintro ⟨z, X₁, X₂⟩ ht; rcases Finset.mem_filter.mp ht with ⟨htT, hEq⟩
        simp only [T, Finset.mem_sigma] at htT
        exact Finset.mem_product.mpr ⟨hEq ▸ Finset.mem_insert_self z _, Finset.mem_powersetCard.mpr
          ⟨fun u hu ↦ hEq ▸ Finset.mem_insert_of_mem (Finset.mem_union_left X₂ hu),
            (mem_orderedChains.mp (Finset.mem_filter.mp htT.2.1).1).1⟩⟩
      have hψ_inj : Set.InjOn ψ (T.filter fun t ↦ φ t = X) :=
        fun ⟨z₁, X₁, X₂⟩ ht₁ ⟨z₂, Y₁, Y₂⟩ ht₂ hψEq ↦ by
        have hzEq : z₁ = z₂ := congrArg Prod.fst hψEq; subst hzEq
        have hX₁Eq : X₁ = Y₁ := congrArg Prod.snd hψEq; subst hX₁Eq
        rcases Finset.mem_filter.mp ht₁ with ⟨ht₁T, hEq₁⟩
        rcases Finset.mem_filter.mp ht₂ with ⟨ht₂T, hEq₂⟩
        simp only [T, Finset.mem_sigma] at ht₁T ht₂T
        have ⟨_, hzX₂⟩ := notMem_of_mem_orderedChains hh2 hs₂ (Finset.mem_filter.mp ht₁T.2.2).1
        have ⟨_, hzY₂⟩ := notMem_of_mem_orderedChains hh2 hs₂ (Finset.mem_filter.mp ht₂T.2.2).1
        have hX₁X₂ := (Finset.disjoint_insert_right.mp (Finset.mem_filter.mp ht₁T.2.2).2).2.symm
        have hX₁Y₂ := (Finset.disjoint_insert_right.mp (Finset.mem_filter.mp ht₂T.2.2).2).2.symm
        have hX₂Eq : X₂ = Y₂ := by
          ext u; have huEq : u ∈ insert z₁ (X₁ ∪ X₂) ↔ u ∈ insert z₁ (X₁ ∪ Y₂) := by
            rw [show insert z₁ (X₁ ∪ X₂) = X from hEq₁, show insert z₁ (X₁ ∪ Y₂) = X from hEq₂]
          simp only [Finset.mem_insert, Finset.mem_union] at huEq
          exact ⟨fun hu ↦ (huEq.mp (Or.inr (Or.inr hu))).elim (fun h ↦ (hzX₂ (h ▸ hu)).elim)
              fun h ↦ h.elim (fun h' ↦ (Finset.disjoint_right.mp hX₁X₂ hu h').elim) id,
            fun hu ↦ (huEq.mpr (Or.inr (Or.inr hu))).elim (fun h ↦ (hzY₂ (h ▸ hu)).elim)
              fun h ↦ h.elim (fun h' ↦ (Finset.disjoint_right.mp hX₁Y₂ hu h').elim) id⟩
        subst hX₂Eq; rfl
      exact (Finset.card_le_card_of_injOn ψ hψ_mem hψ_inj).trans_eq
        (by rw [Finset.card_product, Finset.card_powersetCard, (mem_orderedChains.mp hX).1])
    have hT_upper : (#T : ℝ) ≤ (#(H.orderedChains G K x y) : ℝ) * (M : ℝ) := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise hφ_mem ▸
        (Finset.sum_le_sum hfiber).trans (by simp : ∑ _ ∈ H.orderedChains G K x y, M ≤ _))
    linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))).mpr (hT_card_lower.trans hT_upper),
      show α * (β / 2) ^ 2 * (n : ℝ) ^ K / (M : ℝ) = γ * (n : ℝ) ^ K by dsimp [γ]; ring]

end OrderedChains

/-! ### 3. Lo–Markström absorbing lemma for ordered graphs -/

section LoMarkstromAbsorbing
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory unitInterval
private lemma exists_nat_exp_tail_small (h : ℕ) {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℝ) ^ h * Real.exp (-a * (n : ℝ)) < ε := by
  have htend' : Filter.Tendsto (fun x : ℝ ↦ x ^ h * Real.exp (-a * x)) Filter.atTop (nhds 0) := by
    have hdiv := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero h).comp
      (Filter.tendsto_id.const_mul_atTop ha)).div_const (a ^ h)
    rw [zero_div] at hdiv; refine hdiv.congr fun x ↦ ?_
    have ha0 : a ^ h ≠ 0 := (pow_pos ha h).ne'
    dsimp only [Function.comp_def, id_eq]; rw [mul_pow, show -(a * x) = -a * x by ring]
    field_simp [ha0]
  exact Filter.eventually_atTop.mp
    ((htend'.comp tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds hε))
private def tupleRange {k n : ℕ} (a : Fin k → Fin n) : Finset (Fin n) := Finset.univ.image a
private def isAbsorbingTuple {h n k : ℕ} (H : SimpleGraph (Fin h)) (G : SimpleGraph (Fin n))
    (T : Finset (Fin n)) (a : Fin k → Fin n) : Prop :=
  Function.Injective a ∧ Disjoint (tupleRange a) T ∧ H.IsOrderedAbsorbingSet G (tupleRange a) T
private noncomputable def absorbingTuples {h n k : ℕ} (H : SimpleGraph (Fin h))
    (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Finset (Fin k → Fin n) :=
  @Finset.filter (Fin k → Fin n) (isAbsorbingTuple H G T)
    (fun _ ↦ Classical.propDecidable _) Finset.univ
private lemma extract_first_tile_split {h s n : ℕ} (hh : 2 ≤ h) (hs : 1 ≤ s)
    {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)} {v₀ : Fin n} {X₀ : Finset (Fin n)}
    (hX₀ : X₀ ∈ H.orderedChains G (s * h - 1) v₀ v₀) :
    ∃ (R₀ : Finset (Fin n)) (u : Fin (h - 1) ↪ Fin n),
      H.HasPerfectOrderedTilingOn G R₀ ∧ Disjoint R₀ (Finset.univ.image u) ∧
      X₀ = R₀ ∪ Finset.univ.image u := by
  classical
  have hv₀X₀ : v₀ ∉ X₀ := (notMem_of_mem_orderedChains hh hs hX₀).1
  rcases (mem_orderedChains.mp hX₀).2.1 with ⟨ℳ₀, hℳ₀, hbiU⟩
  rcases Finset.mem_biUnion.mp (hbiU.symm ▸ Finset.mem_insert_self v₀ X₀) with ⟨U₀, hU₀ℳ, hv₀U₀⟩
  have hv₀U₀' : v₀ ∈ U₀ := hv₀U₀
  have hU₀c : #U₀ = h := by simpa using (hℳ₀.2 U₀ hU₀ℳ).card_eq
  have herase_card : #(U₀.erase v₀) = h - 1 := by rw [Finset.card_erase_of_mem hv₀U₀', hU₀c]
  let uEmb : Fin (h - 1) ↪ Fin n := ((U₀.erase v₀).orderEmbOfFin herase_card).toEmbedding
  refine ⟨(ℳ₀.erase U₀).biUnion id, uEmb,
    ⟨ℳ₀.erase U₀, ⟨hℳ₀.1.subset (Finset.erase_subset _ _),
      fun S hS ↦ hℳ₀.2 S (Finset.mem_of_mem_erase hS)⟩, rfl⟩,
    Finset.disjoint_left.mpr fun w hwR hwu ↦ ?_, ?_⟩
  · rcases Finset.mem_biUnion.mp hwR with ⟨S, hS, hwS⟩
    rcases Finset.mem_erase.mp hS with ⟨hSU, hSℳ⟩; rcases Finset.mem_image.mp hwu with ⟨j, _, rfl⟩
    exact Finset.disjoint_left.mp (hℳ₀.1 hSℳ hU₀ℳ hSU) hwS
      (Finset.mem_of_mem_erase (Finset.orderEmbOfFin_mem (U₀.erase v₀) herase_card j))
  · rw [show Finset.univ.image uEmb = U₀.erase v₀ from
      Finset.image_orderEmbOfFin_univ (U₀.erase v₀) herase_card]
    ext w; refine ⟨fun hwX₀ ↦ ?_, fun hw ↦ ?_⟩
    · have hne : w ≠ v₀ := fun hEq ↦ hv₀X₀ (hEq ▸ hwX₀)
      rcases Finset.mem_biUnion.mp (hbiU.symm ▸ Finset.mem_insert_of_mem hwX₀) with ⟨S, hS, hwS⟩
      by_cases hSU : S = U₀
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hSU ▸ hwS⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨S, Finset.mem_erase.mpr ⟨hSU, hS⟩, hwS⟩)
    · rcases Finset.mem_union.mp hw with hwR | hwU
      · rcases Finset.mem_biUnion.mp hwR with ⟨S, hS, hwS⟩
        rcases Finset.mem_erase.mp hS with ⟨hSU, hSℳ⟩
        have hne : w ≠ v₀ := fun hEq ↦
          Finset.disjoint_left.mp (hℳ₀.1 hSℳ hU₀ℳ hSU) (hEq ▸ hwS) hv₀U₀'
        exact (Finset.mem_insert.mp (hbiU ▸ Finset.mem_biUnion.mpr ⟨S, hSℳ, hwS⟩)).resolve_left hne
      · rcases Finset.mem_erase.mp hwU with ⟨hne, hwU₀⟩
        exact (Finset.mem_insert.mp (hbiU ▸ Finset.mem_biUnion.mpr ⟨U₀, hU₀ℳ, hwU₀⟩)).resolve_left
          hne

private lemma card_valid_chain_tails_ge {h n m : ℕ} {ξ : ℝ} (hm : 1 ≤ m) (hξ : 0 < ξ)
    {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)} {T X₀ : Finset (Fin n)}
    (hT : #T = h) (hX₀m : #X₀ = m) (hbd : ((h + h * m : ℕ) : ℝ) ≤ (ξ / 2) * (n : ℝ))
    (hchain : ∀ x y : Fin n, ξ * (n : ℝ) ^ m ≤ (#(H.orderedChains G m x y) : ℝ))
    (v : Fin h → Fin n) (u : Fin (h - 1) → Fin n) (r : ℕ) (hr : r ≤ h - 1) :
    ((ξ / 2) * (n : ℝ) ^ m) ^ r ≤
      (#(Finset.univ.filter fun f : Fin r → Finset (Fin n) ↦
        (∀ j : Fin r, f j ∈ H.orderedChains G m (v ⟨j.val + 1, by omega⟩) (u ⟨j.val, by omega⟩) ∧
          Disjoint (f j) T ∧ Disjoint (f j) X₀) ∧
        (∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (f j₁) (f j₂))) : ℝ) := by
  classical
  induction r with
  | zero =>
    set S := Finset.univ.filter fun f : Fin 0 → Finset (Fin n) ↦
      (∀ j : Fin 0, f j ∈ H.orderedChains G m (v ⟨j.val + 1, by omega⟩) (u ⟨j.val, by omega⟩) ∧
        Disjoint (f j) T ∧ Disjoint (f j) X₀) ∧
      (∀ j₁ j₂ : Fin 0, j₁ ≠ j₂ → Disjoint (f j₁) (f j₂))
    have h1 : 1 ≤ #S := Finset.Nonempty.card_pos
      ⟨Fin.elim0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ j.elim0, fun j ↦ j.elim0⟩⟩
    simpa using (by exact_mod_cast h1 : (1 : ℝ) ≤ (#S : ℝ))
  | succ r ih =>
    have hr' : r ≤ h - 1 := by omega
    set prev := Finset.univ.filter fun f : Fin r → Finset (Fin n) ↦
      (∀ j : Fin r, f j ∈ H.orderedChains G m (v ⟨j.val + 1, by omega⟩) (u ⟨j.val, by omega⟩) ∧
        Disjoint (f j) T ∧ Disjoint (f j) X₀) ∧
      (∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (f j₁) (f j₂))
    let extSet (f : Fin r → Finset (Fin n)) :=
      (H.orderedChains G m (v ⟨r + 1, by omega⟩) (u ⟨r, by omega⟩)).filter
        fun X ↦ Disjoint X (T ∪ X₀ ∪ Finset.univ.biUnion f)
    have hext : ∀ f ∈ prev, (ξ / 2) * (n : ℝ) ^ m ≤ (#(extSet f) : ℝ) := fun f hf ↦ by
      have hfm (j : Fin r) : #(f j) = m :=
        (mem_orderedChains.mp ((Finset.mem_filter.mp hf).2.1 j).1).1
      have hFcard : #(T ∪ X₀ ∪ Finset.univ.biUnion f) ≤ h + h * m :=
        ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _)
          Finset.card_biUnion_le)).trans <| by
            simp only [hT, hX₀m, hfm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
            calc h + m + r * m = h + (r + 1) * m := by ring
              _ ≤ h + h * m := Nat.add_le_add_left (Nat.mul_le_mul_right m (by omega)) h
      exact card_chains_disjoint_ge hm (hchain _ _)
        ((show (#(T ∪ X₀ ∪ Finset.univ.biUnion f) : ℝ) ≤ _ by exact_mod_cast hFcard).trans hbd)
    let snocFn (p : Σ _f : Fin r → Finset (Fin n), Finset (Fin n)) :
        Fin (r + 1) → Finset (Fin n) := Fin.snoc p.1 p.2
    have hmem : ∀ p ∈ prev.sigma extSet, snocFn p ∈ Finset.univ.filter fun f ↦
        (∀ j : Fin (r + 1),
          f j ∈ H.orderedChains G m (v ⟨j.val + 1, by omega⟩) (u ⟨j.val, by omega⟩) ∧
          Disjoint (f j) T ∧ Disjoint (f j) X₀) ∧
        (∀ j₁ j₂ : Fin (r + 1), j₁ ≠ j₂ → Disjoint (f j₁) (f j₂)) := by
      rintro ⟨f, X⟩ hp; rcases Finset.mem_sigma.mp hp with ⟨hf, hX⟩
      rcases Finset.mem_filter.mp hf with ⟨_, hf_props, hf_disj⟩
      rcases Finset.mem_filter.mp hX with ⟨hXc, hXdisj⟩
      have hXT := Disjoint.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)
        hXdisj
      have hXX₀ := Disjoint.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)
        hXdisj
      have hXf (j : Fin r) := Disjoint.mono_right ((Finset.subset_biUnion_of_mem f
        (Finset.mem_univ j)).trans Finset.subset_union_right) hXdisj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ Fin.lastCases
        (by simp only [snocFn, Fin.snoc_last]; exact ⟨hXc, hXT, hXX₀⟩)
        (fun i ↦ by simp only [snocFn, Fin.snoc_castSucc]; exact hf_props i) j, fun j₁ j₂ ↦ ?_⟩
      refine Fin.lastCases (fun hne ↦ Fin.lastCases (fun h ↦ (h rfl).elim)
        (fun i _ ↦ by simpa [snocFn] using hXf i) j₂ hne) (fun i₁ hne ↦ Fin.lastCases
        (fun _ ↦ by simpa [snocFn] using (hXf i₁).symm) (fun i₂ h ↦ by
          simpa [snocFn] using hf_disj i₁ i₂ fun hEq ↦ h (by subst hEq; rfl)) j₂ hne) j₁
    have hinj : Set.InjOn snocFn (prev.sigma extSet) := fun ⟨f₁, X₁⟩ _ ⟨f₂, X₂⟩ _ hEq ↦ by
      have hX : X₁ = X₂ := by simpa [snocFn] using congrFun hEq (Fin.last r)
      have hf : f₁ = f₂ := funext fun i ↦ by simpa [snocFn] using congrFun hEq i.castSucc
      subst hf; subst hX; rfl
    have hsum : ((ξ / 2) * (n : ℝ) ^ m) ^ (r + 1) ≤ (#(prev.sigma extSet) : ℝ) := by
      rw [Finset.card_sigma, Nat.cast_sum, pow_succ]
      calc ((ξ / 2) * (n : ℝ) ^ m) ^ r * ((ξ / 2) * (n : ℝ) ^ m)
          ≤ (#prev : ℝ) * ((ξ / 2) * (n : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_right (ih hr') (by positivity)
        _ = ∑ _f ∈ prev, (ξ / 2) * (n : ℝ) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ f ∈ prev, (#(extSet f) : ℝ) := Finset.sum_le_sum hext
    exact hsum.trans (by exact_mod_cast Finset.card_le_card_of_injOn snocFn hmem hinj)

private lemma card_absorbingTuples_ge {h s n : ℕ} {ξ : ℝ}
    (hh : 2 ≤ h) (hs : 1 ≤ s) (hξ : 0 < ξ)
    (hn : 2 * ((h + h * (s * h - 1) : ℕ) : ℝ) / ξ < (n : ℝ))
    {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)}
    (hchain : ∀ x y : Fin n,
      ξ * (n : ℝ) ^ (s * h - 1) ≤ (#(H.orderedChains G (s * h - 1) x y) : ℝ))
    {T : Finset (Fin n)} (hT : #T = h) :
    (ξ / 2) ^ h * (n : ℝ) ^ (h * (s * h - 1)) ≤
      (#(absorbingTuples (k := h * (s * h - 1)) H G T) : ℝ) := by
  classical
  set m : ℕ := s * h - 1; set k : ℕ := h * m
  have hm_pos : 1 ≤ m := by have := Nat.le_mul_of_pos_left h hs; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hn
  have hbd : ((h + h * m : ℕ) : ℝ) ≤ (ξ / 2) * (n : ℝ) := by
    have h1 : 2 * ((h + k : ℕ) : ℝ) < (n : ℝ) * ξ := (div_lt_iff₀ hξ).mp hn; linarith
  let vEmb := T.orderEmbOfFin hT; let v : Fin h → Fin n := fun i ↦ vEmb i
  have hv_mem (i : Fin h) : v i ∈ T := Finset.orderEmbOfFin_mem T hT i
  have hT_eq_image : Finset.univ.image v = T := Finset.image_orderEmbOfFin_univ T hT
  let v₀ : Fin n := v ⟨0, by omega⟩
  let S₀ := (H.orderedChains G m v₀ v₀).filter fun X₀ ↦ Disjoint X₀ T
  have hS₀_card : (ξ / 2) * (n : ℝ) ^ m ≤ (#S₀ : ℝ) := card_chains_disjoint_ge hm_pos
    (hchain v₀ v₀) ((show (#T : ℝ) ≤ ((h + h * m : ℕ) : ℝ) by exact_mod_cast
      (show #T ≤ h + h * m by omega)).trans hbd)
  let splitSpec (X₀ : Finset (Fin n)) (hX₀ : X₀ ∈ S₀) :=
    extract_first_tile_split hh hs (Finset.mem_filter.mp hX₀).1
  let chooseR (X₀ : Finset (Fin n)) (hX₀ : X₀ ∈ S₀) := (splitSpec X₀ hX₀).choose
  let chooseU (X₀ : Finset (Fin n)) (hX₀ : X₀ ∈ S₀) := (splitSpec X₀ hX₀).choose_spec.choose
  let tailSet (X₀ : Finset (Fin n)) (hX₀ : X₀ ∈ S₀) : Finset (Fin (h - 1) → Finset (Fin n)) :=
    Finset.univ.filter fun f ↦
      (∀ j : Fin (h - 1), f j ∈ H.orderedChains G m (v ⟨j.val + 1, by omega⟩) (chooseU X₀ hX₀ j) ∧
        Disjoint (f j) T ∧ Disjoint (f j) X₀) ∧
      (∀ j₁ j₂ : Fin (h - 1), j₁ ≠ j₂ → Disjoint (f j₁) (f j₂))
  let allSeqs : Finset (Σ _X₀ : Finset (Fin n), Fin (h - 1) → Finset (Fin n)) :=
    S₀.attach.biUnion fun p ↦ (tailSet p.val p.property).image fun f ↦ ⟨p.val, f⟩
  have hallSeqs_card : (ξ / 2) ^ h * (n : ℝ) ^ k ≤ (#allSeqs : ℝ) := by
    have hdisj_att : (S₀.attach : Set { X₀ // X₀ ∈ S₀ }).PairwiseDisjoint
        (fun p ↦ (tailSet p.val p.property).image fun f ↦ (⟨p.val, f⟩ : Σ _, _)) := by
      rintro ⟨X₁, _⟩ _ ⟨X₂, _⟩ _ hne; refine Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ ?_
      rcases Finset.mem_image.mp hq₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hq₂ with ⟨_, _, hEq⟩
      exact hne (Subtype.ext (congrArg Sigma.fst hEq).symm)
    have hcardEq : #allSeqs = ∑ p ∈ S₀.attach, #(tailSet p.val p.property) := by
      rw [Finset.card_biUnion hdisj_att]
      exact Finset.sum_congr rfl fun p _ ↦
        Finset.card_image_of_injective _ fun _ _ hEq ↦ eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
    rw [hcardEq, Nat.cast_sum]
    have h1 : (h - 1) + 1 = h := by omega
    have h2 : m * (h - 1) + m = k := by
      dsimp only [k]; calc m * (h - 1) + m = m * (h - 1 + 1) := by ring
        _ = h * m := by rw [h1, mul_comm]
    rw [show (ξ / 2) ^ h * (n : ℝ) ^ k = ((ξ / 2) * (n : ℝ) ^ m) *
        ((ξ / 2) * (n : ℝ) ^ m) ^ (h - 1) by
      rw [mul_pow, ← pow_mul, show ((ξ / 2) * (n : ℝ) ^ m) * ((ξ / 2) ^ (h - 1) *
        (n : ℝ) ^ (m * (h - 1))) = ((ξ / 2) ^ (h - 1) * (ξ / 2)) *
        ((n : ℝ) ^ (m * (h - 1)) * (n : ℝ) ^ m) by ring, ← pow_succ, ← pow_add, h1, h2]]
    calc ((ξ / 2) * (n : ℝ) ^ m) * ((ξ / 2) * (n : ℝ) ^ m) ^ (h - 1)
        ≤ (#S₀ : ℝ) * ((ξ / 2) * (n : ℝ) ^ m) ^ (h - 1) :=
            mul_le_mul_of_nonneg_right hS₀_card (by positivity)
      _ = ∑ _p ∈ S₀.attach, ((ξ / 2) * (n : ℝ) ^ m) ^ (h - 1) := by
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S₀.attach, (#(tailSet p.val p.property) : ℝ) := Finset.sum_le_sum fun p _ ↦
            card_valid_chain_tails_ge hm_pos hξ hT
              (mem_orderedChains.mp (Finset.mem_filter.mp p.property).1).1 hbd hchain v
              (fun j ↦ chooseU p.val p.property j) (h - 1) le_rfl
  let blockSet (p : Σ _X₀ : Finset (Fin n), Fin (h - 1) → Finset (Fin n)) (j : Fin h) :=
    if hj : j.val = 0 then p.1 else p.2 ⟨j.val - 1, by omega⟩
  have hmem_allSeqs : ∀ p ∈ allSeqs, ∃ hX₀ : p.1 ∈ S₀, p.2 ∈ tailSet p.1 hX₀ := by
    rintro ⟨X₀, f⟩ hp; rcases Finset.mem_biUnion.mp hp with ⟨⟨X₀', hX₀'⟩, _, hmem⟩
    rcases Finset.mem_image.mp hmem with ⟨f', hf', hEq⟩
    have hX₀Eq : X₀' = X₀ := congrArg Sigma.fst hEq; subst hX₀Eq
    have hfEq : f' = f := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2; subst hfEq; exact ⟨hX₀', hf'⟩
  have hblock_card (p : Σ _X₀ : Finset (Fin n), Fin (h - 1) → Finset (Fin n)) (hp : p ∈ allSeqs)
      (j : Fin h) : #(blockSet p j) = m := by
    rcases hmem_allSeqs p hp with ⟨hX₀, hf⟩; dsimp only [blockSet]; split_ifs with hj
    · exact (mem_orderedChains.mp (Finset.mem_filter.mp hX₀).1).1
    · exact (mem_orderedChains.mp ((Finset.mem_filter.mp hf).2.1 ⟨j.val - 1, by omega⟩).1).1
  let encode (p : Σ _X₀ : Finset (Fin n), Fin (h - 1) → Finset (Fin n)) (i : Fin k) : Fin n :=
    let jt := finProdFinEquiv.symm i; let bj := blockSet p jt.1
    if hc : #bj = m then bj.orderEmbOfFin hc jt.2 else ⟨0, by exact_mod_cast hn_pos⟩
  have henc_apply (p : Σ _X₀ : Finset (Fin n), Fin (h - 1) → Finset (Fin n)) (hp : p ∈ allSeqs)
      (j : Fin h) (t : Fin m) :
      encode p (finProdFinEquiv (j, t)) = (blockSet p j).orderEmbOfFin (hblock_card p hp j) t := by
    dsimp only [encode]; simp only [Equiv.symm_apply_apply]; rw [dite_eq_left (hblock_card p hp j)]
  have hencode_mem : ∀ p ∈ allSeqs, encode p ∈ absorbingTuples (k := k) H G T := by
    intro p hp; rcases hmem_allSeqs p hp with ⟨hX₀, hf⟩
    rcases Finset.mem_filter.mp hX₀ with ⟨hX₀c, hX₀T⟩
    rcases Finset.mem_filter.mp hf with ⟨_, hf_props, hf_disj⟩
    have hblock_disj : ∀ j₁ j₂ : Fin h, j₁ ≠ j₂ → Disjoint (blockSet p j₁) (blockSet p j₂) := by
      intro j₁ j₂ hne; dsimp only [blockSet]; split_ifs with h₁ h₂
      · exact (hne (Fin.ext (by omega))).elim
      · exact (hf_props ⟨j₂.val - 1, by omega⟩).2.2.symm
      · exact (hf_props ⟨j₁.val - 1, by omega⟩).2.2
      · exact hf_disj ⟨j₁.val - 1, by omega⟩ ⟨j₂.val - 1, by omega⟩
          (fun hEq' ↦ hne (Fin.ext (by have := congrArg Fin.val hEq'; dsimp at this; omega)))
    have hblock_T (j : Fin h) : Disjoint (blockSet p j) T := by
      dsimp only [blockSet]; split_ifs with hj
      · exact hX₀T
      · exact (hf_props ⟨j.val - 1, by omega⟩).2.1
    have hinj : Function.Injective (encode p) := fun i₁ i₂ hEq ↦ by
      rcases finProdFinEquiv.surjective i₁ with ⟨⟨j₁, t₁⟩, rfl⟩
      rcases finProdFinEquiv.surjective i₂ with ⟨⟨j₂, t₂⟩, rfl⟩
      rw [henc_apply p hp j₁ t₁, henc_apply p hp j₂ t₂] at hEq
      have hj : j₁ = j₂ := by
        by_contra hne; exact Finset.disjoint_left.mp (hblock_disj j₁ j₂ hne)
          (Finset.orderEmbOfFin_mem _ _ t₁) (hEq ▸ Finset.orderEmbOfFin_mem _ _ t₂)
      subst hj
      have ht := ((blockSet p j₁).orderEmbOfFin (hblock_card p hp j₁)).injective hEq; subst ht; rfl
    have hrange_eq : tupleRange (encode p) = Finset.univ.biUnion (blockSet p) := by
      ext w; simp only [tupleRange, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion]
      refine ⟨fun ⟨i, hi⟩ ↦ let ⟨⟨j, t⟩, hj⟩ := finProdFinEquiv.surjective i
          ⟨j, hi ▸ hj ▸ henc_apply p hp j t ▸ Finset.orderEmbOfFin_mem _ _ t⟩,
        fun ⟨j, hw⟩ ↦ ?_⟩
      have hmem : w ∈ Finset.univ.image ((blockSet p j).orderEmbOfFin (hblock_card p hp j)) := by
        rwa [Finset.image_orderEmbOfFin_univ]
      rcases Finset.mem_image.mp hmem with ⟨t, _, rfl⟩
      exact ⟨finProdFinEquiv (j, t), henc_apply p hp j t⟩
    have hR₀_spec := (splitSpec p.1 hX₀).choose_spec.choose_spec
    have huX₀ (r : Fin (h - 1)) : chooseU p.1 hX₀ r ∈ p.1 :=
      (Finset.ext_iff.mp hR₀_spec.2.2 (chooseU p.1 hX₀ r)).mpr
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
    have htil_range : H.HasPerfectOrderedTilingOn G (tupleRange (encode p)) := by
      have hdecomp : tupleRange (encode p) = chooseR p.1 hX₀ ∪
          Finset.univ.biUnion fun j : Fin (h - 1) ↦ insert (chooseU p.1 hX₀ j) (p.2 j) := by
        rw [hrange_eq]; ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_insert]
        refine ⟨fun ⟨j, hw⟩ ↦ ?_, fun h ↦ ?_⟩
        · dsimp only [blockSet] at hw; split_ifs at hw with hj
          · rcases Finset.mem_union.mp ((Finset.ext_iff.mp hR₀_spec.2.2 w).mp hw) with hwR | hwu
            · exact Or.inl hwR
            · rcases Finset.mem_image.mp hwu with ⟨r, _, rfl⟩; exact Or.inr ⟨r, Or.inl rfl⟩
          · exact Or.inr ⟨⟨j.val - 1, by omega⟩, Or.inr hw⟩
        · rcases h with hwR | ⟨r, rfl | hwf⟩
          · exact ⟨⟨0, by omega⟩, by
              dsimp only [blockSet]; simp only [↓reduceDIte]
              exact (Finset.ext_iff.mp hR₀_spec.2.2 w).mpr (Finset.mem_union_left _ hwR)⟩
          · exact ⟨⟨0, by omega⟩, by
              dsimp only [blockSet]; simp only [↓reduceDIte]; exact huX₀ r⟩
          · exact ⟨⟨r.val + 1, by omega⟩, by
              dsimp only [blockSet]; have hne0 : ¬ (r.val + 1 = 0) := by omega
              simp only [hne0, ↓reduceDIte]; simpa using hwf⟩
      have hsub_disj : ((Finset.univ : Finset (Fin (h - 1))) : Set (Fin (h - 1))).PairwiseDisjoint
          (fun j : Fin (h - 1) ↦ insert (chooseU p.1 hX₀ j) (p.2 j)) := fun j₁ _ j₂ _ hne ↦
        Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
          rcases Finset.mem_insert.mp hw₁ with rfl | hwf₁ <;>
            rcases Finset.mem_insert.mp hw₂ with hEq' | hwf₂
          · exact hne ((chooseU p.1 hX₀).injective hEq')
          · exact Finset.disjoint_left.mp (hf_props j₂).2.2 hwf₂ (huX₀ j₁)
          · exact Finset.disjoint_left.mp (hf_props j₁).2.2 hwf₁ (hEq' ▸ huX₀ j₂)
          · exact Finset.disjoint_left.mp (hf_disj j₁ j₂ hne) hwf₁ hwf₂
      rw [hdecomp]
      refine hR₀_spec.1.union (HasPerfectOrderedTilingOn.biUnion hsub_disj fun j _ ↦
        (mem_orderedChains.mp (hf_props j).1).2.2) (Finset.disjoint_left.mpr fun w hwR hwU ↦ ?_)
      rcases Finset.mem_biUnion.mp hwU with ⟨j, _, hwj⟩
      rcases Finset.mem_insert.mp hwj with rfl | hwf
      · exact Finset.disjoint_left.mp hR₀_spec.2.1 hwR
          (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      · exact Finset.disjoint_left.mp (hf_props j).2.2 hwf
          ((Finset.ext_iff.mp hR₀_spec.2.2 w).mpr (Finset.mem_union_left _ hwR))
    have htil_union : H.HasPerfectOrderedTilingOn G (T ∪ tupleRange (encode p)) := by
      have hdecomp : T ∪ tupleRange (encode p) =
          Finset.univ.biUnion fun j : Fin h ↦ insert (v j) (blockSet p j) := by
        rw [hrange_eq, ← hT_eq_image]; ext w; simp only [Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_insert]
        exact ⟨fun h ↦ h.elim (fun ⟨j, hj⟩ ↦ ⟨j, Or.inl hj.symm⟩) (fun ⟨j, hj⟩ ↦ ⟨j, Or.inr hj⟩),
          fun ⟨j, hj⟩ ↦ hj.elim (fun hEq ↦ Or.inl ⟨j, hEq.symm⟩) (fun hw ↦ Or.inr ⟨j, hw⟩)⟩
      have hsub_disj : ((Finset.univ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint
          (fun j : Fin h ↦ insert (v j) (blockSet p j)) := fun j₁ _ j₂ _ hne ↦
        Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
          rcases Finset.mem_insert.mp hw₁ with rfl | hwb₁ <;>
            rcases Finset.mem_insert.mp hw₂ with hEq' | hwb₂
          · exact hne (vEmb.injective hEq')
          · exact Finset.disjoint_left.mp (hblock_T j₂) hwb₂ (hv_mem j₁)
          · exact Finset.disjoint_left.mp (hblock_T j₁) hwb₁ (hEq' ▸ hv_mem j₂)
          · exact Finset.disjoint_left.mp (hblock_disj j₁ j₂ hne) hwb₁ hwb₂
      rw [hdecomp]; refine HasPerfectOrderedTilingOn.biUnion hsub_disj fun j _ ↦ ?_
      dsimp only [blockSet]; split_ifs with hj
      · rw [show v j = v₀ from congrArg v (Fin.ext hj)]; exact (mem_orderedChains.mp hX₀c).2.1
      · rw [show j = ⟨(j.val - 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
        exact (mem_orderedChains.mp (hf_props ⟨j.val - 1, by omega⟩).1).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj,
      hrange_eq ▸ Finset.disjoint_left.mpr fun w hw hwT ↦ by
        rcases Finset.mem_biUnion.mp hw with ⟨j, _, hwj⟩
        exact Finset.disjoint_left.mp (hblock_T j) hwj hwT, htil_range, htil_union⟩
  have hencode_inj : Set.InjOn encode allSeqs := fun ⟨X₁, f₁⟩ hp₁ ⟨X₂, f₂⟩ hp₂ hEq ↦ by
    have hblocks (j : Fin h) : blockSet ⟨X₁, f₁⟩ j = blockSet ⟨X₂, f₂⟩ j := by
      have hrec (p : Σ _X₀ : Finset (Fin n), Fin (h - 1) → Finset (Fin n)) (hp : p ∈ allSeqs) :
          blockSet p j = Finset.univ.image (fun t : Fin m ↦ encode p (finProdFinEquiv (j, t))) := by
        rw [show (fun t : Fin m ↦ encode p (finProdFinEquiv (j, t))) =
          (blockSet p j).orderEmbOfFin (hblock_card p hp j) from funext (henc_apply p hp j),
          Finset.image_orderEmbOfFin_univ]
      rw [hrec _ hp₁, hrec _ hp₂, hEq]
    have hXEq : X₁ = X₂ := by simpa [blockSet] using hblocks ⟨0, by omega⟩
    subst hXEq; have hfEq : f₁ = f₂ := funext fun r ↦ by
      have hne0 : ¬ (r.val + 1 = 0) := by omega
      simpa [blockSet, hne0] using hblocks ⟨r.val + 1, by omega⟩
    subst hfEq; rfl
  exact hallSeqs_card.trans
    (by exact_mod_cast Finset.card_le_card_of_injOn encode hencode_mem hencode_inj)

private lemma card_overlappingPairs_le (k n : ℕ) (hk : 1 ≤ k) :
    #(((Finset.univ : Finset (Fin k → Fin n)) ×ˢ Finset.univ).filter fun ab ↦
        ab.1 ≠ ab.2 ∧ ¬ Disjoint (tupleRange ab.1) (tupleRange ab.2)) ≤
      k ^ 2 * n ^ (2 * k - 1) := by
  classical
  set ι := Fin k → Fin n
  set P := ((Finset.univ : Finset ι) ×ˢ Finset.univ).filter fun ab ↦
    ab.1 ≠ ab.2 ∧ ¬ Disjoint (tupleRange ab.1) (tupleRange ab.2)
  let slice (ij : Fin k × Fin k) : Finset (ι × ι) :=
    ((Finset.univ : Finset ι) ×ˢ Finset.univ).filter fun ab ↦ ab.1 ij.1 = ab.2 ij.2
  have hsub : P ⊆ Finset.univ.biUnion slice := fun ⟨a, b⟩ hab ↦ by
    rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hab).2.2 with ⟨v, hva, hvb⟩
    rcases Finset.mem_image.mp hva with ⟨i, _, hi⟩; rcases Finset.mem_image.mp hvb with ⟨j, _, hj⟩
    exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hi.trans hj.symm⟩⟩
  have hslice_card : ∀ ij : Fin k × Fin k, #(slice ij) ≤ n ^ (2 * k - 1) := fun ⟨i, j⟩ ↦ by
    let J := { r : Fin k // r ≠ j }
    let ψ : ι × ι → ι × (J → Fin n) := fun ab ↦ (ab.1, fun r ↦ ab.2 r.val)
    have hψ_inj : Set.InjOn ψ (slice (i, j)) := fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hEq ↦ by
      have ha : a₁ = a₂ := congrArg Prod.fst hEq; subst ha
      have hb_j := (Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2
      have hb : b₁ = b₂ := funext fun r ↦ if hr : r = j then hr ▸ hb_j
        else congrFun (congrArg Prod.snd hEq) ⟨r, hr⟩
      subst hb; rfl
    have hJ : Fintype.card J = k - 1 := by
      have : Fintype.card { r : Fin k // r = j } = 1 := Fintype.card_unique
      rw [Fintype.card_subtype_compl, Fintype.card_fin, this]
    exact (Finset.card_le_card_of_injOn ψ (fun _ _ ↦ Finset.mem_univ _) hψ_inj).trans_eq <| by
      simp [ι, hJ, ← pow_add, show k + (k - 1) = 2 * k - 1 by omega]
  exact ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans <|
    (Finset.sum_le_sum fun ij _ ↦ hslice_card ij).trans (by simp [pow_two])

private lemma exists_partition_of_dvd {α : Type*} [DecidableEq α] {h : ℕ}
    (W : Finset α) (hdvd : h ∣ #W) :
    ∃ part : Finset (Finset α), (part : Set (Finset α)).PairwiseDisjoint id ∧
      (∀ T ∈ part, #T = h) ∧ part.biUnion id = W := by
  rcases hdvd with ⟨r, hr⟩; induction r generalizing W with
  | zero => exact ⟨∅, by simp, by simp, by simp [Finset.card_eq_zero.mp (by simpa using hr)]⟩
  | succ r ih =>
    rcases Finset.exists_subset_card_eq (show h ≤ #W by rw [hr, Nat.mul_succ]; omega) with
      ⟨T, hTW, hTcard⟩
    rcases ih (W \ T) (by rw [Finset.card_sdiff_of_subset hTW, hr, hTcard, Nat.mul_succ]; omega)
      with ⟨part, hdisj, hcards, hbiU⟩
    have hT_disj : ∀ S ∈ part, Disjoint T S := fun S hS ↦ Finset.disjoint_left.mpr fun x hxT hxS ↦
      (Finset.mem_sdiff.mp (hbiU ▸ Finset.mem_biUnion.mpr ⟨S, hS, hxS⟩)).2 hxT
    refine ⟨insert T part, fun A hA B hB hne ↦ ?_,
      fun S hS ↦ (Finset.mem_insert.mp hS).elim (fun h ↦ h ▸ hTcard) (hcards S),
      by rw [Finset.biUnion_insert, id_eq, hbiU, Finset.union_sdiff_of_subset hTW]⟩
    rcases Finset.mem_insert.mp hA with rfl | hAp <;>
      rcases Finset.mem_insert.mp hB with rfl | hBp <;>
      first | exact (hne rfl).elim | exact hT_disj B hBp | exact (hT_disj A hAp).symm |
        exact hdisj hAp hBp hne

private lemma exists_inj_absorber_choice {α β : Type*} (s : Finset α) (cand : α → Finset β)
    (hcard : ∀ t ∈ s, #s ≤ #(cand t)) :
    ∃ f : { t // t ∈ s } → β, (∀ t, f t ∈ cand t.val) ∧ Function.Injective f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun t ↦ (Finset.notMem_empty t.val t.property).elim,
      fun t ↦ (Finset.notMem_empty t.val t.property).elim, fun t ↦
          (Finset.notMem_empty t.val t.property).elim⟩
  | @insert a t ha ih =>
    rcases ih (fun x hx ↦ by
        have h1 := hcard x (Finset.mem_insert_of_mem hx)
        rw [Finset.card_insert_of_notMem ha] at h1; omega) with ⟨f, hf_mem, hf_inj⟩
    let used : Finset β := Finset.univ.image f
    have hused_card : #used ≤ #t := Finset.card_image_le.trans (by simp)
    have ha_ge : #t + 1 ≤ #(cand a) := by
      have := hcard a (Finset.mem_insert_self a t); rwa [Finset.card_insert_of_notMem ha] at this
    rcases Finset.card_pos.mp (show 0 < #(cand a \ used) by
      have := Finset.le_card_sdiff used (cand a); omega) with ⟨b₀, hb₀⟩
    rcases Finset.mem_sdiff.mp hb₀ with ⟨hb₀_cand, hb₀_unused⟩
    let g (x : { x // x ∈ insert a t }) : β :=
      if hx : x.val = a then b₀ else f ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left hx⟩
    refine ⟨g, fun x ↦ ?_, fun x₁ x₂ hEq ↦ ?_⟩
    · dsimp only [g]; split_ifs with hx
      · rw [hx]; exact hb₀_cand
      · exact hf_mem _
    · dsimp only [g] at hEq; split_ifs at hEq with hx₁ hx₂
      · exact Subtype.ext (hx₁.trans hx₂.symm)
      · exact (hb₀_unused (hEq ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)).elim
      · exact (hb₀_unused (hEq.symm ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)).elim
      · exact Subtype.ext (congrArg (Subtype.val : { x // x ∈ t } → α) (hf_inj hEq))

private lemma exists_good_tuple_family {h k n : ℕ} {c : ℝ}
    (hk : 1 ≤ k) (hn_pos : 1 ≤ n) (hc_pos : 0 < c)
    {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)}
    (hp_lt : c / (8 * (k : ℝ) ^ 2 * (n : ℝ) ^ (k - 1)) < 1)
    (habs : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard h,
      c * (n : ℝ) ^ k ≤ (#(absorbingTuples (k := k) H G T) : ℝ))
    (hexp1 : Real.exp (-(c * (n : ℝ) / (8 * (k : ℝ) ^ 2)) / 12) < 1 / 4)
    (hexp2 : (n : ℝ) ^ h * Real.exp (-(c ^ 2 * (n : ℝ) / (256 * (k : ℝ) ^ 2))) < 1 / 4) :
    ∃ ℱ : Finset (Fin k → Fin n),
      (#ℱ : ℝ) < (3 / 2 : ℝ) * (c * (n : ℝ) / (8 * (k : ℝ) ^ 2)) ∧
      (∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard h,
        (3 / 4 : ℝ) * (c ^ 2 * (n : ℝ) / (8 * (k : ℝ) ^ 2)) <
          (#(ℱ ∩ absorbingTuples (k := k) H G T) : ℝ)) ∧
      (#((ℱ ×ˢ ℱ).filter fun ab ↦
          ab.1 ≠ ab.2 ∧ ¬ Disjoint (tupleRange ab.1) (tupleRange ab.2)) : ℝ) <
        3 * (c ^ 2 * (n : ℝ) / (64 * (k : ℝ) ^ 2)) := by
  classical
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set p_real : ℝ := c / (8 * (k : ℝ) ^ 2 * (n : ℝ) ^ (k - 1))
  have hp_nonneg : 0 ≤ p_real := by positivity
  let p : unitInterval := ⟨p_real, ⟨hp_nonneg, hp_lt.le⟩⟩; set ι := Fin k → Fin n
  let μ : Measure (ι → ℕ) := Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)
  have hmean₁ : (p : ℝ) * (Fintype.card ι : ℝ) = c * (n : ℝ) / (8 * (k : ℝ) ^ 2) := by
    rw [show Fintype.card ι = n ^ k by simp [ι], Nat.cast_pow,
      show (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]]
    change p_real * _ = _; dsimp only [p_real]; field_simp
  have hindep_r : iIndepFun (fun (a : ι) (ω : ι → ℕ) ↦ (ω a : ℝ)) μ := by
    simpa [Function.comp_def] using (iIndepFun_eval_pi_bernoulliMeasure ι p).comp
      (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hlaw_r (a : ι) : HasLaw (fun ω : ι → ℕ ↦ (ω a : ℝ)) Ber((1 : ℝ), 0, p) μ :=
    TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : ι ↦ p) a
  have hae01 (a : ι) : ∀ᵐ ω ∂μ, (ω a : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    have hm : Measurable (fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1) :=
      measurableSet_setOfPred.mp isClosed_Icc.measurableSet
    rw [(hlaw_r a).ae_iff hm, ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem p isClosed_Icc.measurableSet.compl
      (by simp) (by simp)
  have hint_eq (a : ι) : ∫ ω, (ω a : ℝ) ∂μ = (p : ℝ) :=
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hlaw_r a)
  let E0 : Set (ι → ℕ) := { ω | ∃ a : ι, ω a ≠ 0 ∧ ω a ≠ 1 }
  have hE0_zero : μ.real E0 = 0 := by
    have hzero : ∀ a ∈ (Finset.univ : Finset ι), μ.real { ω : ι → ℕ | ω a ≠ 0 ∧ ω a ≠ 1 } = 0 :=
      fun a _ ↦ by
        have hm : MeasurableSet { x : ℕ | x ≠ 0 ∧ x ≠ 1 } := MeasurableSet.of_discrete
        rw [(hasLaw_eval_pi_bernoulliMeasure p a).measureReal_eq hm, measureReal_def,
          bernoulliMeasure_apply_of_notMem_of_notMem p hm (by simp) (by simp), ENNReal.toReal_zero]
    rw [show E0 = ⋃ a ∈ (Finset.univ : Finset ι), { ω : ι → ℕ | ω a ≠ 0 ∧ ω a ≠ 1 } by
      ext ω; simp [E0]] at *
    exact le_antisymm ((measureReal_biUnion_finset_le _ _).trans (by simp [hzero]))
      measureReal_nonneg
  let E1 : Set (ι → ℕ) :=
    { ω | (3 / 2 : ℝ) * (c * (n : ℝ) / (8 * (k : ℝ) ^ 2)) ≤ ((∑ a : ι, ω a : ℕ) : ℝ) }
  have hE1_lt : μ.real E1 < 1 / 4 := by
    have hch := measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial
      (hasLaw_sum_pi_bernoulliMeasure ι p) (δ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    rw [show (1 + (1 / 2 : ℝ)) = 3 / 2 by norm_num, hmean₁,
      show -(c * (n : ℝ) / (8 * (k : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ 2 / 3 =
        -(c * (n : ℝ) / (8 * (k : ℝ) ^ 2)) / 12 by ring] at hch
    exact hch.trans_lt hexp1
  let E2T (T : Finset (Fin n)) : Set (ι → ℕ) :=
    { ω | ((∑ a ∈ absorbingTuples (k := k) H G T, ω a : ℕ) : ℝ) ≤
        (3 / 4 : ℝ) * (c ^ 2 * (n : ℝ) / (8 * (k : ℝ) ^ 2)) }
  let E2 : Set (ι → ℕ) := ⋃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard h, E2T T
  have hE2_lt : μ.real E2 < 1 / 4 := by
    have hperT : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard h,
        μ.real (E2T T) ≤ Real.exp (-(c ^ 2 * (n : ℝ) / (256 * (k : ℝ) ^ 2))) := fun T hT ↦ by
      set A := absorbingTuples (k := k) H G T
      have hch := hindep_r.measureReal_sum_le_one_sub_mul_le_exp (s := A) (δ := (1 / 4 : ℝ))
        (fun a _ ↦ (hlaw_r a).aemeasurable) (fun a _ ↦ hae01 a) (by norm_num)
      have hsum_int : ∑ a ∈ A, ∫ ω, (ω a : ℝ) ∂μ = (p : ℝ) * (#A : ℝ) := by simp [hint_eq, mul_comm]
      have hmean_ge : c ^ 2 * (n : ℝ) / (8 * (k : ℝ) ^ 2) ≤ (p : ℝ) * (#A : ℝ) := by
        have hpow : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        exact (show c ^ 2 * (n : ℝ) / (8 * (k : ℝ) ^ 2) = p_real * (c * (n : ℝ) ^ k) by
          rw [hpow]; dsimp only [p_real]; field_simp).trans_le
            (mul_le_mul_of_nonneg_left (habs T hT) hp_nonneg)
      have hsub : E2T T ⊆ { ω | ∑ a ∈ A, (ω a : ℝ) ≤
          (1 - (1 / 4 : ℝ)) * (∑ a ∈ A, ∫ ω, (ω a : ℝ) ∂μ) } := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, hsum_int, ← Nat.cast_sum,
          show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num]
        exact le_trans hω (mul_le_mul_of_nonneg_left hmean_ge (by norm_num))
      refine (measureReal_mono hsub).trans (hch.trans ?_)
      rw [hsum_int]; refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right hmean_ge (by norm_num : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ 2 / 2)
      linarith [show c ^ 2 * (n : ℝ) / (256 * (k : ℝ) ^ 2) =
        (c ^ 2 * (n : ℝ) / (8 * (k : ℝ) ^ 2)) * (1 / 4 : ℝ) ^ 2 / 2 by ring]
    have hcard_choose : (#((Finset.univ : Finset (Fin n)).powersetCard h) : ℝ) ≤ (n : ℝ) ^ h := by
      simpa using (show (n.choose h : ℝ) ≤ (n : ℝ) ^ h by exact_mod_cast Nat.choose_le_pow n h)
    exact ((measureReal_biUnion_finset_le _ _).trans <|
      (Finset.sum_le_sum hperT).trans (by rw [Finset.sum_const, nsmul_eq_mul])).trans_lt <|
        (mul_le_mul_of_nonneg_right hcard_choose (Real.exp_pos _).le).trans_lt hexp2
  set P : Finset (ι × ι) := ((Finset.univ : Finset ι) ×ˢ Finset.univ).filter fun ab ↦
    ab.1 ≠ ab.2 ∧ ¬ Disjoint (tupleRange ab.1) (tupleRange ab.2)
  let Z (ω : ι → ℕ) : ℝ := ∑ ab ∈ P, (ω ab.1 : ℝ) * (ω ab.2 : ℝ)
  set m₃ : ℝ := c ^ 2 * (n : ℝ) / (64 * (k : ℝ) ^ 2); have hm₃_pos : 0 < m₃ := by positivity
  let E3 : Set (ι → ℕ) := { ω | 3 * m₃ ≤ Z ω }
  have hE3_le : μ.real E3 ≤ 1 / 3 := by
    have hpair_int : ∀ ab ∈ P, Integrable (fun ω : ι → ℕ ↦ (ω ab.1 : ℝ) * (ω ab.2 : ℝ)) μ ∧
        ∫ ω, (ω ab.1 : ℝ) * (ω ab.2 : ℝ) ∂μ = (p : ℝ) ^ 2 := fun ab hab ↦ by
      have h12 := hindep_r.indepFun (Finset.mem_filter.mp hab).2.1
      refine ⟨h12.integrable_mul
          (Integrable.of_mem_Icc 0 1 (hlaw_r ab.1).aemeasurable (hae01 ab.1))
          (Integrable.of_mem_Icc 0 1 (hlaw_r ab.2).aemeasurable (hae01 ab.2)), ?_⟩
      rw [h12.integral_fun_mul_eq_mul_integral (hlaw_r ab.1).aemeasurable.aestronglyMeasurable
        (hlaw_r ab.2).aemeasurable.aestronglyMeasurable, hint_eq ab.1, hint_eq ab.2, sq]
    have hZ_exp : ∫ ω, Z ω ∂μ ≤ m₃ := by
      rw [integral_finsetSum P fun ab hab ↦ (hpair_int ab hab).1,
        Finset.sum_congr rfl fun ab hab ↦ (hpair_int ab hab).2, Finset.sum_const, nsmul_eq_mul]
      have hP_le : (#P : ℝ) ≤ (k : ℝ) ^ 2 * (n : ℝ) ^ (2 * k - 1) := by
        exact_mod_cast card_overlappingPairs_le k n hk
      have hpow : (n : ℝ) ^ (2 * k - 1) = ((n : ℝ) ^ (k - 1)) ^ 2 * (n : ℝ) := by
        rw [← pow_mul, ← pow_succ]; congr 1; omega
      exact (mul_le_mul_of_nonneg_right hP_le (sq_nonneg _)).trans_eq
        (by rw [hpow]; change _ * p_real ^ 2 = _; dsimp only [p_real, m₃]; field_simp; ring)
    have h3 := (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun ω ↦
      Finset.sum_nonneg fun _ _ ↦ by positivity)
      (integrable_finsetSum P fun ab hab ↦ (hpair_int ab hab).1) (3 * m₃)).trans hZ_exp
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]; nlinarith
  have hunion_lt : μ.real (E0 ∪ E1 ∪ E2 ∪ E3) < 1 := by
    linarith [measureReal_union_le (μ := μ) (E0 ∪ E1 ∪ E2) E3,
      measureReal_union_le (μ := μ) (E0 ∪ E1) E2, measureReal_union_le (μ := μ) E0 E1]
  have hex : ∃ ω : ι → ℕ, ω ∉ E0 ∪ E1 ∪ E2 ∪ E3 := by
    by_contra hall; push Not at hall
    rw [Set.eq_univ_of_forall hall, probReal_univ] at hunion_lt; linarith
  rcases hex with ⟨ω, hω⟩
  have hbin (a : ι) : ω a = 0 ∨ ω a = 1 := by
    by_contra h; push Not at h; exact hω (Or.inl (Or.inl (Or.inl ⟨a, h⟩)))
  let ℱ : Finset ι := Finset.univ.filter fun a ↦ ω a = 1
  have hsum_eq_card (S : Finset ι) : ∑ a ∈ S, ω a = #(ℱ ∩ S) := by
    have h1 : ∀ a ∈ S, ω a = if a ∈ ℱ then 1 else 0 := fun a _ ↦ by
      rcases hbin a with h | h <;> simp [ℱ, h]
    rw [Finset.sum_congr rfl h1, Finset.sum_boole, Nat.cast_id]; congr 1; ext a; simp [and_comm]
  refine ⟨ℱ, ?_, ?_, ?_⟩
  · have hnot : ω ∉ E1 := fun h ↦ hω (Or.inl (Or.inl (Or.inr h)))
    simp only [E1, Set.mem_ofPred_eq, not_le] at hnot
    rwa [show ∑ a : ι, ω a = #ℱ by simpa using hsum_eq_card Finset.univ] at hnot
  · intro T hT; have hnot : ω ∉ E2T T := fun h ↦ hω (Or.inl (Or.inr (Set.mem_biUnion hT h)))
    simp only [E2T, Set.mem_ofPred_eq, not_le] at hnot
    rwa [hsum_eq_card (absorbingTuples (k := k) H G T)] at hnot
  · have hnot : ω ∉ E3 := fun h ↦ hω (Or.inr h)
    have hZ_eq : Z ω = (#((ℱ ×ˢ ℱ).filter fun ab ↦
        ab.1 ≠ ab.2 ∧ ¬ Disjoint (tupleRange ab.1) (tupleRange ab.2)) : ℝ) := by
      have hterm : ∀ ab ∈ P, (ω ab.1 : ℝ) * (ω ab.2 : ℝ) =
          if ab ∈ (ℱ ×ˢ ℱ) then 1 else 0 := fun ab _ ↦ by
        rcases hbin ab.1 with h1 | h1 <;> rcases hbin ab.2 with h2 | h2 <;> simp [ℱ, h1, h2]
      dsimp only [Z]; rw [Finset.sum_congr rfl hterm, Finset.sum_boole]; congr 2; ext ab
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]; tauto
    simp only [E3, Set.mem_ofPred_eq, not_le] at hnot; rwa [hZ_eq] at hnot

private lemma greedy_absorb_of_disjoint_family {h k n : ℕ} (hh : 1 ≤ h) {H : SimpleGraph (Fin h)}
    {G : SimpleGraph (Fin n)} {ℱ' : Finset (Fin k → Fin n)}
    (hℱ'_disj : (ℱ' : Set (Fin k → Fin n)).PairwiseDisjoint tupleRange)
    (hℱ'_til : ∀ a ∈ ℱ', H.HasPerfectOrderedTilingOn G (tupleRange a))
    {W : Finset (Fin n)} (hWdisj : Disjoint W (ℱ'.biUnion tupleRange)) (hWdvd : h ∣ #W)
    (habs : ∀ T : Finset (Fin n), #T = h → #W / h ≤ #(ℱ' ∩ absorbingTuples (k := k) H G T)) :
    H.IsOrderedAbsorbingSet G (ℱ'.biUnion tupleRange) W := by
  classical
  set M := ℱ'.biUnion tupleRange
  refine ⟨HasPerfectOrderedTilingOn.biUnion hℱ'_disj hℱ'_til, ?_⟩
  rcases exists_partition_of_dvd W hWdvd with ⟨part, hpart_disj, hpart_cards, hpart_union⟩
  have hpart_le : ∀ T ∈ part, #part ≤ #(ℱ' ∩ absorbingTuples (k := k) H G T) := fun T hTp ↦ by
    have hcard : #part * h = #W := by
      rw [← hpart_union, Finset.card_biUnion hpart_disj]
      have hc : ∀ S ∈ part, #(id S) = h := fun S hS ↦ hpart_cards S hS
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
    rw [show #part = #W / h by rw [← hcard, Nat.mul_div_cancel _ (by omega)]]
    exact habs T (hpart_cards T hTp)
  rcases exists_inj_absorber_choice part (fun T ↦ ℱ' ∩ absorbingTuples (k := k) H G T) hpart_le
    with ⟨f, hf_mem, hf_inj⟩
  let used := Finset.univ.image f
  let U₁ := Finset.univ.biUnion fun T : { T // T ∈ part } ↦ T.val ∪ tupleRange (f T)
  let U₂ := (ℱ' \ used).biUnion tupleRange
  have hU_eq : W ∪ M = U₁ ∪ U₂ := by
    ext v; simp only [Finset.mem_union, U₁, U₂, M, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_sdiff]
    constructor
    · rintro (hvW | ⟨a, haℱ', hva⟩)
      · rcases Finset.mem_biUnion.mp (hpart_union.symm ▸ hvW) with ⟨T, hTp, hvT⟩
        exact Or.inl ⟨⟨T, hTp⟩, Or.inl hvT⟩
      · by_cases hau : a ∈ used
        · rcases Finset.mem_image.mp hau with ⟨T, _, rfl⟩; exact Or.inl ⟨T, Or.inr hva⟩
        · exact Or.inr ⟨a, ⟨haℱ', hau⟩, hva⟩
    · rintro (⟨T, hvT | hvf⟩ | ⟨a, ⟨haℱ', _⟩, hva⟩)
      · exact Or.inl (hpart_union ▸ Finset.mem_biUnion.mpr ⟨T.val, T.property, hvT⟩)
      · exact Or.inr ⟨f T, (Finset.mem_inter.mp (hf_mem T)).1, hvf⟩
      · exact Or.inr ⟨a, haℱ', hva⟩
  have hU₁_disj : ((Finset.univ : Finset { T // T ∈ part }) :
      Set { T // T ∈ part }).PairwiseDisjoint
      (fun T : { T // T ∈ part } ↦ T.val ∪ tupleRange (f T)) := fun T₁ _ T₂ _ hne ↦ by
    have hTR (A B : { T // T ∈ part }) : Disjoint A.val (tupleRange (f B)) :=
      Disjoint.mono (hpart_union ▸ Finset.subset_biUnion_of_mem id A.property)
        (Finset.subset_biUnion_of_mem tupleRange (Finset.mem_inter.mp (hf_mem B)).1) hWdisj
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr
          ⟨hpart_disj T₁.property T₂.property (fun h ↦ hne (Subtype.ext h)), hTR T₁ T₂⟩,
        Finset.disjoint_union_right.mpr ⟨(hTR T₂ T₁).symm,
          hℱ'_disj (Finset.mem_inter.mp (hf_mem T₁)).1 (Finset.mem_inter.mp (hf_mem T₂)).1
            (fun h ↦ hne (hf_inj h))⟩⟩
  have hU₁₂_disj : Disjoint U₁ U₂ := Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
    rcases Finset.mem_biUnion.mp hv₁ with ⟨T, _, hvT⟩
    rcases Finset.mem_biUnion.mp hv₂ with ⟨a, ha, hva⟩
    rcases Finset.mem_sdiff.mp ha with ⟨haℱ', ha_nu⟩
    rcases Finset.mem_union.mp hvT with hvT' | hvf
    · exact Finset.disjoint_left.mp hWdisj
        (hpart_union ▸ Finset.mem_biUnion.mpr ⟨T.val, T.property, hvT'⟩)
        (Finset.mem_biUnion.mpr ⟨a, haℱ', hva⟩)
    · exact Finset.disjoint_left.mp (hℱ'_disj (Finset.mem_inter.mp (hf_mem T)).1 haℱ'
        (fun h ↦ ha_nu (h ▸ Finset.mem_image.mpr ⟨T, Finset.mem_univ _, rfl⟩))) hvf hva
  rw [hU_eq]; exact (HasPerfectOrderedTilingOn.biUnion hU₁_disj fun T _ ↦
    (Finset.mem_filter.mp (Finset.mem_inter.mp (hf_mem T)).2).2.2.2.2).union
    (HasPerfectOrderedTilingOn.biUnion (hℱ'_disj.subset Finset.sdiff_subset) fun a ha ↦
      hℱ'_til a (Finset.mem_sdiff.mp ha).1) hU₁₂_disj

/-- **Lo–Markström absorbing lemma for ordered graphs**: for `h ≥ 1`, `s ≥ 1`, `ξ > 0`, and any
ordered `h`-vertex graph `H`, every sufficiently large ordered graph `G` on `Fin n` in which every
pair of vertices is connected by at least `ξ * n ^ (s * h - 1)` ordered `s`-chains contains a
small absorbing set `M` of size at most `(ξ / 2) ^ h * n / 4` that absorbs every disjoint vertex
set `W` with `h ∣ #W` and `#W ≤ (ξ / 2) ^ (2 * h) * n / (32 * s ^ 2 * h ^ 3)`. -/
theorem lo_markstrom_ordered_absorbing {h s : ℕ} {ξ : ℝ} (hh : 1 ≤ h) (hs : 1 ≤ s) (hξ : 0 < ξ)
    (H : SimpleGraph (Fin h)) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)),
      (∀ x y : Fin n,
        ξ * (n : ℝ) ^ (s * h - 1) ≤ (#(H.orderedChains G (s * h - 1) x y) : ℝ)) →
      ∃ M : Finset (Fin n),
        (#M : ℝ) ≤ (ξ / 2) ^ h * (n : ℝ) / 4 ∧
        ∀ W : Finset (Fin n), Disjoint W M → h ∣ #W →
          (#W : ℝ) ≤ (ξ / 2) ^ (2 * h) * (n : ℝ) / (32 * (s : ℝ) ^ 2 * (h : ℝ) ^ 3) →
          H.IsOrderedAbsorbingSet G M W := by
  classical
  by_cases hh1 : h = 1
  · subst hh1
    refine ⟨0, fun n _ G _ ↦ ⟨∅, by simp only [Finset.card_empty, Nat.cast_zero]; positivity,
      fun W _ _ _ ↦ ⟨HasPerfectOrderedTilingOn.empty H G,
        by simpa using hasPerfectOrderedTilingOn_fin_one H G W⟩⟩⟩
  · have hh2 : 2 ≤ h := by omega
    set m : ℕ := s * h - 1; set k : ℕ := h * m; set c : ℝ := (ξ / 2) ^ h
    have hm_pos : 1 ≤ m := by have := Nat.le_mul_of_pos_left h hs; omega
    have hk_pos : 2 ≤ k := le_trans hh2 (Nat.le_mul_of_pos_right h hm_pos)
    have hk_le : (k : ℝ) ≤ (s : ℝ) * (h : ℝ) ^ 2 := by
      exact_mod_cast (show k ≤ s * h ^ 2 from
        (Nat.mul_le_mul_left h (Nat.sub_le (s * h) 1)).trans (by ring_nf; rfl))
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * ((h + k : ℕ) : ℝ) / ξ)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (c / (8 * (k : ℝ) ^ 2))
    obtain ⟨N₃, hN₃⟩ := exists_nat_exp_tail_small 0 (a := c / (96 * (k : ℝ) ^ 2))
      (by positivity) (by norm_num : (0 : ℝ) < 1 / 4)
    obtain ⟨N₄, hN₄⟩ := exists_nat_exp_tail_small h (a := c ^ 2 / (256 * (k : ℝ) ^ 2))
      (by positivity) (by norm_num : (0 : ℝ) < 1 / 4)
    refine ⟨max (max N₁ (max N₂ 1)) (max N₃ N₄), fun n hn G hchain ↦ ?_⟩
    have hn_N₁ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
    have hn_N₂ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) hn))
    have hn1 := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) hn))
    have habs : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard h,
        c * (n : ℝ) ^ k ≤ (#(absorbingTuples (k := k) H G T) : ℝ) := fun T hT ↦
      card_absorbingTuples_ge hh2 hs hξ (hN₁.trans_le (by exact_mod_cast hn_N₁)) hchain
        (Finset.mem_powersetCard.mp hT).2
    have hp_lt : c / (8 * (k : ℝ) ^ 2 * (n : ℝ) ^ (k - 1)) < 1 := by
      have hle_pow : (n : ℝ) ≤ (n : ℝ) ^ (k - 1) :=
        (pow_one _).symm.trans_le (pow_le_pow_right₀ (by exact_mod_cast hn1) (by omega))
      rw [div_lt_one (by positivity)]
      have h1 : c < (n : ℝ) * (8 * (k : ℝ) ^ 2) :=
        (div_lt_iff₀ (by positivity)).mp (hN₂.trans_le (by exact_mod_cast hn_N₂))
      exact (by linarith : c < 8 * (k : ℝ) ^ 2 * (n : ℝ)).trans_le
        (mul_le_mul_of_nonneg_left hle_pow (by positivity))
    have hexp1 : Real.exp (-(c * (n : ℝ) / (8 * (k : ℝ) ^ 2)) / 12) < 1 / 4 := by
      simpa [show -(c * (n : ℝ) / (8 * (k : ℝ) ^ 2)) / 12 = -(c / (96 * (k : ℝ) ^ 2)) * (n : ℝ)
        by ring] using hN₃ n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
    have hexp2 : (n : ℝ) ^ h * Real.exp (-(c ^ 2 * (n : ℝ) / (256 * (k : ℝ) ^ 2))) < 1 / 4 := by
      simpa [show -(c ^ 2 * (n : ℝ) / (256 * (k : ℝ) ^ 2)) =
        -(c ^ 2 / (256 * (k : ℝ) ^ 2)) * (n : ℝ) by ring] using
        hN₄ n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
    rcases exists_good_tuple_family (by omega) hn1 (by positivity) hp_lt habs hexp1 hexp2 with
      ⟨ℱ, hℱ_size, hℱ_abs, hℱ_ov⟩
    let ovPairs := (ℱ ×ˢ ℱ).filter fun ab ↦
      ab.1 ≠ ab.2 ∧ ¬ Disjoint (tupleRange ab.1) (tupleRange ab.2)
    let badFirst := ovPairs.image Prod.fst
    let ℱ' := (ℱ \ badFirst).filter fun a ↦ H.HasPerfectOrderedTilingOn G (tupleRange a)
    have hℱ'_disj : (ℱ' : Set (Fin k → Fin n)).PairwiseDisjoint tupleRange := fun a ha b hb hne ↦ by
      rcases Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1 with ⟨haℱ, ha_nb⟩
      rcases Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1 with ⟨hbℱ, _⟩
      by_contra hnd; exact ha_nb (Finset.mem_image.mpr ⟨(a, b),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haℱ, hbℱ⟩, hne, hnd⟩, rfl⟩)
    refine ⟨ℱ'.biUnion tupleRange, ?_, fun W hWdisj hWdvd hWcard ↦
      greedy_absorb_of_disjoint_family hh hℱ'_disj (fun _ ha ↦ (Finset.mem_filter.mp ha).2)
        hWdisj hWdvd fun T hT ↦ ?_⟩
    · have hM_card : #(ℱ'.biUnion tupleRange) ≤ #ℱ * k :=
        calc #(ℱ'.biUnion tupleRange) ≤ ∑ a ∈ ℱ', #(tupleRange a) := Finset.card_biUnion_le
          _ ≤ ∑ _a ∈ ℱ', k := Finset.sum_le_sum fun a _ ↦
                Finset.card_image_le.trans (by simp [k, m])
          _ = #ℱ' * k := by simp
          _ ≤ #ℱ * k := Nat.mul_le_mul_right k
                (Finset.card_le_card ((Finset.filter_subset _ _).trans Finset.sdiff_subset))
      have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      have hstep : (3 / 2 : ℝ) * (c * (n : ℝ) / (8 * (k : ℝ) ^ 2)) * (k : ℝ) ≤ c * (n : ℝ) / 4 := by
        rw [show (3 / 2 : ℝ) * (c * (n : ℝ) / (8 * (k : ℝ) ^ 2)) * (k : ℝ) =
            3 * c * (n : ℝ) / (16 * (k : ℝ)) by field_simp; ring,
          div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ c by positivity) (Nat.cast_nonneg (α := ℝ) n)]
      exact (by exact_mod_cast hM_card : (#(ℱ'.biUnion tupleRange) : ℝ) ≤ (#ℱ : ℝ) * (k : ℝ)).trans
        ((mul_le_mul_of_nonneg_right hℱ_size.le (by positivity)).trans hstep)
    · have hsub : (ℱ ∩ absorbingTuples (k := k) H G T) \ badFirst ⊆
          ℱ' ∩ absorbingTuples (k := k) H G T := fun a ha ↦ by
        rcases Finset.mem_sdiff.mp ha with ⟨haI, ha_nb⟩
        rcases Finset.mem_inter.mp haI with ⟨haℱ, haAbs⟩
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨haℱ, ha_nb⟩, (Finset.mem_filter.mp haAbs).2.2.2.1⟩, haAbs⟩
      have hdiff_le : (#(ℱ ∩ absorbingTuples (k := k) H G T) : ℝ) - (#badFirst : ℝ) ≤
          (#(ℱ' ∩ absorbingTuples (k := k) H G T) : ℝ) := by
        have h1 : #(ℱ ∩ absorbingTuples (k := k) H G T) - #badFirst ≤
            #(ℱ' ∩ absorbingTuples (k := k) H G T) :=
          (Finset.le_card_sdiff badFirst _).trans (Finset.card_le_card hsub)
        have h2 : #(ℱ ∩ absorbingTuples (k := k) H G T) ≤
            #(ℱ' ∩ absorbingTuples (k := k) H G T) + #badFirst := Nat.le_add_of_sub_le h1
        have h3 : (#(ℱ ∩ absorbingTuples (k := k) H G T) : ℝ) ≤
            (#(ℱ' ∩ absorbingTuples (k := k) H G T) : ℝ) + (#badFirst : ℝ) := by exact_mod_cast h2
        linarith
      have hbad_le : (#badFirst : ℝ) ≤ (#ovPairs : ℝ) := by exact_mod_cast Finset.card_image_le
      have hrem_gt : 3 * (c ^ 2 * (n : ℝ) / (64 * (k : ℝ) ^ 2)) <
          (#(ℱ' ∩ absorbingTuples (k := k) H G T) : ℝ) := by
        linarith [hℱ_abs T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩), hℱ_ov,
          show (3 / 4 : ℝ) * (c ^ 2 * (n : ℝ) / (8 * (k : ℝ) ^ 2)) =
            6 * (c ^ 2 * (n : ℝ) / (64 * (k : ℝ) ^ 2)) by ring]
      have hdiv_le : ((#W / h : ℕ) : ℝ) ≤ c ^ 2 * (n : ℝ) / (32 * (s : ℝ) ^ 2 * (h : ℝ) ^ 4) := by
        have hEq : ((#W / h : ℕ) : ℝ) * (h : ℝ) = (#W : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel hWdvd
        rw [show (ξ / 2) ^ (2 * h) = c ^ 2 by dsimp only [c]; rw [mul_comm, pow_mul]] at hWcard
        rw [le_div_iff₀ (by positivity)]
        have hmul := (le_div_iff₀
          (by positivity : (0 : ℝ) < 32 * (s : ℝ) ^ 2 * (h : ℝ) ^ 3)).mp hWcard
        linarith [show ((#W / h : ℕ) : ℝ) * (32 * (s : ℝ) ^ 2 * (h : ℝ) ^ 4) =
          (#W : ℝ) * (32 * (s : ℝ) ^ 2 * (h : ℝ) ^ 3) by rw [← hEq]; ring]
      have hcmp : c ^ 2 * (n : ℝ) / (32 * (s : ℝ) ^ 2 * (h : ℝ) ^ 4) ≤
          3 * (c ^ 2 * (n : ℝ) / (64 * (k : ℝ) ^ 2)) := by
        have hksq : (k : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 * (h : ℝ) ^ 4 :=
          (pow_le_pow_left₀ (by positivity) hk_le 2).trans_eq (by ring)
        rw [show 3 * (c ^ 2 * (n : ℝ) / (64 * (k : ℝ) ^ 2)) =
            (3 * c ^ 2 * (n : ℝ)) / (64 * (k : ℝ) ^ 2) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hcn : 0 ≤ c ^ 2 * (n : ℝ) := by positivity
        have hsh : 0 ≤ (s : ℝ) ^ 2 * (h : ℝ) ^ 4 := by positivity
        nlinarith
      exact_mod_cast (hdiv_le.trans (hcmp.trans hrem_gt.le))

end LoMarkstromAbsorbing

/-! ### 4. Nontrivial witnesses -/

section Witnesses

/-- Nontrivial witness: the complete ordered graph on `Fin 4` admits a perfect ordered tiling by
`pathGraph 2` (two disjoint ordered edges `{0, 1}` and `{2, 3}`). -/
theorem hasPerfectOrderedTiling_pathGraph_two_top_fin_four :
    (pathGraph 2).HasPerfectOrderedTiling (⊤ : SimpleGraph (Fin 4)) := by
  refine ⟨{{(0 : Fin 4), 1}, {2, 3}}, ⟨fun A hA B hB hne ↦ ?_, fun S hS ↦ ?_⟩, by decide⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> first | exact (hne rfl).elim | decide
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · exact ⟨OrderedCopy.ofStrictMono (fun i : Fin 2 ↦ if i = 0 then (0 : Fin 4) else 1)
        (by decide) (fun {u v} huv ↦ by revert u v huv; decide), by ext x; fin_cases x <;> simp⟩
    · exact ⟨OrderedCopy.ofStrictMono (fun i : Fin 2 ↦ if i = 0 then (2 : Fin 4) else 3)
        (by decide) (fun {u v} huv ↦ by revert u v huv; decide), by ext x; fin_cases x <;> simp⟩
/-- Nontrivial witness: in `⊤` on `Fin 4`, the pair `{1, 2}` is an ordered `K₂`-absorbing set for
`{0, 3}`. -/
theorem isOrderedAbsorbingSet_top_fin_two_fin_four :
    (⊤ : SimpleGraph (Fin 2)).IsOrderedAbsorbingSet (⊤ : SimpleGraph (Fin 4))
      ({(1 : Fin 4), 2}) ({(0 : Fin 4), 3}) := by
  refine ⟨HasPerfectOrderedTilingOn.of_spansOrderedCopy
    ⟨OrderedCopy.ofStrictMono (fun i : Fin 2 ↦ if i = 0 then (1 : Fin 4) else 2)
      (by decide) (fun {u v} huv ↦ by revert u v huv; decide), by ext x; fin_cases x <;> simp⟩, ?_⟩
  rw [show ({(0 : Fin 4), 3} : Finset (Fin 4)) ∪ {1, 2} = Finset.univ by decide,
    ← show pathGraph 2 = (⊤ : SimpleGraph (Fin 2)) by
      ext u v; fin_cases u <;> fin_cases v <;> decide]
  exact hasPerfectOrderedTiling_pathGraph_two_top_fin_four

end Witnesses

end SimpleGraph
