module

public import PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring
public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.Graph.Biadjacency
public import PaperLib.Combinatorics.SimpleGraph.StrongClique
public import TauCeti.Combinatorics.Graph.LineGraph

import PaperLib.Combinatorics.EdgeColoring.MultigraphEquitable
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Rich-Neighbor Edge Colorings of Multigraphs and Simple Graphs

Foundational theory of rich-neighbor edge colorings on multigraphs (`Graph α β`) and simple graphs
(`SimpleGraph V`), following Petruševski and Škrekovski (*Discrete Math.* **347** (2024), 113803).

- **Multigraphs (`Graph`)**: `IsRichEdge`, `IsRichNeighborEdgeColoring`,
  `richNeighborChromaticIndex`, `vertexPalette`, `isRichEdge_iff_ncard_palette_inter`,
  `richEdgeSubgraph`, and `RichNeighborTwoChromaticConjecture`.
- **Simple graphs (`SimpleGraph`)**: `IsRichEdge`, `isRichEdge_iff_incidentColorSet_inter`,
  `IsRichNeighborEdgeColoring`, `equivOfSimpleGraphEdgeColoring`, `richNeighborChromaticIndex`,
  $\chi'(G) \le \mathrm{rn}(G) \le \chi'_s(G)$, `richEdgeSubgraph`, `Graph.ofSimpleGraph` bridges,
  `RichNeighborTwoChromaticConjecture`, and witnesses ($K_2$, $P_3$, $K_3$, $C_4 \cong K_{2,2}$).

## References

* Jiangxu Kong, *Linear bounds for rich-neighbor edge-colorings*, arXiv:2610.21036 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Set

private lemma injOn_neighborSet_comp_iso {V₁ V₂ C : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (ψ : G₁ ≃g G₂) (c : V₂ → C) (x : V₁) :
    Set.InjOn (c ∘ ψ) (G₁.neighborSet x) ↔ Set.InjOn c (G₂.neighborSet (ψ x)) :=
  ⟨fun h _ hy₁ _ hy₂ hc ↦ ψ.symm.injective (h ((ψ.map_rel_iff).mp (by simpa using hy₁))
      ((ψ.map_rel_iff).mp (by simpa using hy₂)) (by simpa using hc)),
   fun h _ hx₁ _ hx₂ hc ↦ ψ.injective (h (ψ.map_rel_iff.mpr hx₁) (ψ.map_rel_iff.mpr hx₂) hc)⟩

private lemma exists_rich_neighbor_comp_iso {V₁ V₂ C : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (ψ : G₁ ≃g G₂) (c : V₂ → C) :
    (∀ x : V₁, (G₁.neighborSet x).Nonempty →
      ∃ y : V₁, G₁.Adj x y ∧ Set.InjOn (c ∘ ψ) (G₁.neighborSet y)) ↔
    (∀ u : V₂, (G₂.neighborSet u).Nonempty →
      ∃ v : V₂, G₂.Adj u v ∧ Set.InjOn c (G₂.neighborSet v)) := by
  refine ⟨fun h u ⟨w, hw⟩ ↦ ?_, fun h x ⟨y, hy⟩ ↦ ?_⟩
  · obtain ⟨y, hy, hr⟩ := h (ψ.symm u) ⟨ψ.symm w, ψ.symm.map_rel_iff.mpr hw⟩
    exact ⟨ψ y, by simpa using ψ.map_rel_iff.mpr hy, (injOn_neighborSet_comp_iso ψ c y).mp hr⟩
  · obtain ⟨v, hv, hr⟩ := h (ψ x) ⟨ψ y, ψ.map_rel_iff.mpr hy⟩
    exact ⟨ψ.symm v, by simpa using ψ.symm.map_rel_iff.mpr hv,
      (injOn_neighborSet_comp_iso ψ c (ψ.symm v)).mpr (by simpa using hr)⟩

namespace Graph

variable {α : Type*} {β : Type*} {C : Type*} {α' : Type*} {β' : Type*} {C' : Type*}

/-! ### 1. Rich Edges and Rich-Neighbor Edge Colorings on Multigraphs -/

/-- An edge `e : E(G)` is *rich* under `c` if its `G.lineGraph` neighbors have distinct colors. -/
def IsRichEdge (G : Graph α β) (c : G.EdgeColoring C) (e : E(G)) : Prop :=
  Set.InjOn c (G.lineGraph.neighborSet e)

/-- Definitional unfolding of `Graph.IsRichEdge`. -/
theorem isRichEdge_def (G : Graph α β) (c : G.EdgeColoring C) (e : E(G)) :
    G.IsRichEdge c e = Set.InjOn c (G.lineGraph.neighborSet e) := by rfl

/-- Characterization of `Graph.IsRichEdge`. -/
@[simp, grind =]
theorem isRichEdge_iff {G : Graph α β} {c : G.EdgeColoring C} {e : E(G)} :
    G.IsRichEdge c e ↔ Set.InjOn c (G.lineGraph.neighborSet e) := Iff.rfl

/-- A rich edge gives injectivity of `c` on its line-graph neighborhood. -/
theorem IsRichEdge.injOn {G : Graph α β} {c : G.EdgeColoring C} {e : E(G)}
    (h : G.IsRichEdge c e) : Set.InjOn c (G.lineGraph.neighborSet e) := h

/-- Post-composing a proper edge coloring with an injective color map preserves rich edges. -/
theorem IsRichEdge.comp_of_injective {G : Graph α β} {c : G.EdgeColoring C} {e : E(G)}
    (he : G.IsRichEdge c e) {f : C → C'} (hf : Function.Injective f) :
    G.IsRichEdge (G.lineGraph.recolorOfEmbedding ⟨f, hf⟩ c) e :=
  fun _ h₁ _ h₂ hfeq ↦ he h₁ h₂ (hf hfeq)

/-- Multigraph isomorphisms preserve rich edges. -/
theorem Iso.isRichEdge_iff {G : Graph α β} {G' : Graph α' β'} (φ : G.Iso G')
    (c' : G'.EdgeColoring C) (e : E(G)) :
    G.IsRichEdge (c'.comp φ.lineGraph.toHom) e ↔ G'.IsRichEdge c' (φ.edgeEquiv e) := by
  rw [Graph.isRichEdge_iff, Graph.isRichEdge_iff, ← φ.lineGraph_apply]
  exact injOn_neighborSet_comp_iso φ.lineGraph c' e

/-- `c` is *rich-neighbor* if every non-isolated edge in `G.lineGraph` hits a rich neighbor. -/
def IsRichNeighborEdgeColoring (G : Graph α β) (c : G.EdgeColoring C) : Prop :=
  ∀ e : E(G), (G.lineGraph.neighborSet e).Nonempty →
    ∃ f : E(G), G.lineGraph.Adj e f ∧ G.IsRichEdge c f

/-- Definitional unfolding of `Graph.IsRichNeighborEdgeColoring`. -/
theorem isRichNeighborEdgeColoring_def (G : Graph α β) (c : G.EdgeColoring C) :
    G.IsRichNeighborEdgeColoring c = (∀ e : E(G), (G.lineGraph.neighborSet e).Nonempty →
      ∃ f : E(G), G.lineGraph.Adj e f ∧ G.IsRichEdge c f) := by rfl

/-- Characterization of `Graph.IsRichNeighborEdgeColoring`. -/
@[simp, grind =]
theorem isRichNeighborEdgeColoring_iff {G : Graph α β} {c : G.EdgeColoring C} :
    G.IsRichNeighborEdgeColoring c ↔ ∀ e : E(G), (G.lineGraph.neighborSet e).Nonempty →
      ∃ f : E(G), G.lineGraph.Adj e f ∧ G.IsRichEdge c f := Iff.rfl

/-- Post-composing a rich-neighbor edge coloring with an injective map preserves the property. -/
theorem IsRichNeighborEdgeColoring.comp_of_injective {G : Graph α β} {c : G.EdgeColoring C}
    (hc : G.IsRichNeighborEdgeColoring c) {f : C → C'} (hf : Function.Injective f) :
    G.IsRichNeighborEdgeColoring (G.lineGraph.recolorOfEmbedding ⟨f, hf⟩ c) := fun e hne ↦
  let ⟨g, hadj, hr⟩ := hc e hne; ⟨g, hadj, hr.comp_of_injective hf⟩

/-- Multigraph isomorphisms preserve rich-neighbor edge colorings. -/
theorem Iso.isRichNeighborEdgeColoring_iff {G : Graph α β} {G' : Graph α' β'} (φ : G.Iso G')
    (c' : G'.EdgeColoring C) :
    G.IsRichNeighborEdgeColoring (c'.comp φ.lineGraph.toHom) ↔
      G'.IsRichNeighborEdgeColoring c' := by
  simp only [Graph.isRichNeighborEdgeColoring_iff, Graph.isRichEdge_iff]
  exact exists_rich_neighbor_comp_iso φ.lineGraph c'

/-- Every proper edge coloring of a multigraph with at most one edge is rich-neighbor. -/
theorem isRichNeighborEdgeColoring_of_subsingleton_edge (G : Graph α β) [Subsingleton E(G)]
    (c : G.EdgeColoring C) : G.IsRichNeighborEdgeColoring c := fun e ⟨f, hf⟩ ↦
  False.elim (hf.ne (Subsingleton.elim e f))

/-- Every edge coloring of `⊥` is vacuously a rich-neighbor edge coloring. -/
theorem isRichNeighborEdgeColoring_bot (c : (⊥ : Graph α β).EdgeColoring C) :
    (⊥ : Graph α β).IsRichNeighborEdgeColoring c := fun e _ ↦ by have := e.property; simp at this

private theorem isRichNeighborEdgeColoring_of_injective {G : Graph α β} {c : E(G) → C}
    (hc : Function.Injective c) : ∃ c' : G.EdgeColoring C, G.IsRichNeighborEdgeColoring c' :=
  ⟨EdgeColoring.mk c fun _ _ _ hef _ _ h ↦ hef (hc h),
    fun e ⟨f, hf⟩ ↦ ⟨f, hf, fun _ _ _ _ h ↦ hc (by simpa using h)⟩⟩

/-! ### 2. The Rich-Neighbor Chromatic Index of a Multigraph -/

/-- The *rich-neighbor chromatic index* `rn(G) : ℕ∞` of a multigraph `G`. -/
noncomputable def richNeighborChromaticIndex (G : Graph α β) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ c : G.EdgeColoring (Fin n), G.IsRichNeighborEdgeColoring c), (n : ℕ∞)

/-- Definitional unfolding of `Graph.richNeighborChromaticIndex`. -/
theorem richNeighborChromaticIndex_def (G : Graph α β) :
    G.richNeighborChromaticIndex = ⨅ (n : ℕ)
      (_ : ∃ c : G.EdgeColoring (Fin n), G.IsRichNeighborEdgeColoring c), (n : ℕ∞) := by rfl

/-- An existing rich-neighbor `n`-edge coloring witnesses `G.richNeighborChromaticIndex ≤ n`. -/
theorem richNeighborChromaticIndex_le_of_exists {G : Graph α β} {n : ℕ}
    (h : ∃ c : G.EdgeColoring (Fin n), G.IsRichNeighborEdgeColoring c) :
    G.richNeighborChromaticIndex ≤ n := iInf_le_of_le n (iInf_le _ h)

/-- Lower-bound characterization for `Graph.richNeighborChromaticIndex`. -/
theorem le_richNeighborChromaticIndex_iff {G : Graph α β} {a : ℕ∞} :
    a ≤ G.richNeighborChromaticIndex ↔ ∀ (n : ℕ) (c : G.EdgeColoring (Fin n)),
      G.IsRichNeighborEdgeColoring c → a ≤ n := by
  simp only [richNeighborChromaticIndex_def, le_iInf_iff, exists_imp]

/-- Every finite-edge multigraph has finite rich-neighbor chromatic index. -/
theorem richNeighborChromaticIndex_ne_top (G : Graph α β) [Finite E(G)] :
    G.richNeighborChromaticIndex ≠ ⊤ :=
  let ⟨c', hc'⟩ := isRichNeighborEdgeColoring_of_injective (Finite.equivFin E(G)).injective
  (lt_of_le_of_lt (richNeighborChromaticIndex_le_of_exists ⟨c', hc'⟩) (ENat.natCast_lt_top _)).ne

/-- Every finite-edge multigraph admits a rich-neighbor coloring in `rn(G).toNat` colors. -/
theorem exists_isRichNeighborEdgeColoring_card_eq (G : Graph α β) [Finite E(G)] :
    ∃ c : G.EdgeColoring (Fin G.richNeighborChromaticIndex.toNat),
      G.IsRichNeighborEdgeColoring c := by
  let S : Set ℕ := {n : ℕ | ∃ c : G.EdgeColoring (Fin n), G.IsRichNeighborEdgeColoring c}
  have hmem : (sInf S : ℕ) ∈ S := Nat.sInf_mem
    ⟨Nat.card E(G), isRichNeighborEdgeColoring_of_injective (Finite.equivFin E(G)).injective⟩
  have heq : G.richNeighborChromaticIndex = ((sInf S : ℕ) : ℕ∞) := le_antisymm
    (richNeighborChromaticIndex_le_of_exists hmem) (le_richNeighborChromaticIndex_iff.mpr
      fun n c hc ↦ Nat.cast_le.mpr (Nat.sInf_le ⟨c, hc⟩))
  rw [heq, ENat.toNat_natCast]; exact hmem

/-- $\chi'(G) \le \mathrm{rn}(G)$ for every multigraph `G`. -/
theorem chromaticNumber_lineGraph_le_richNeighborChromaticIndex (G : Graph α β) :
    G.lineGraph.chromaticNumber ≤ G.richNeighborChromaticIndex :=
  le_richNeighborChromaticIndex_iff.mpr fun _ c _ ↦ SimpleGraph.Colorable.chromaticNumber_le ⟨c⟩

/-- Isomorphic multigraphs have equal rich-neighbor chromatic indices. -/
theorem Iso.richNeighborChromaticIndex_eq {G : Graph α β} {G' : Graph α' β'} (φ : G.Iso G') :
    G.richNeighborChromaticIndex = G'.richNeighborChromaticIndex := le_antisymm
  (le_richNeighborChromaticIndex_iff.mpr fun _ c' hc' ↦ richNeighborChromaticIndex_le_of_exists
    ⟨c'.comp φ.lineGraph.toHom, (φ.isRichNeighborEdgeColoring_iff c').mpr hc'⟩)
  (le_richNeighborChromaticIndex_iff.mpr fun _ c hc ↦ richNeighborChromaticIndex_le_of_exists
    ⟨c.comp φ.symm.lineGraph.toHom, (φ.symm.isRichNeighborEdgeColoring_iff c).mpr hc⟩)

/-- The empty multigraph `⊥` has rich-neighbor chromatic index `0`. -/
@[simp]
theorem richNeighborChromaticIndex_bot : (⊥ : Graph α β).richNeighborChromaticIndex = 0 :=
  have : IsEmpty E((⊥ : Graph α β)) := ⟨fun ⟨_, he⟩ ↦ by simp at he⟩
  le_antisymm (richNeighborChromaticIndex_le_of_exists
    ⟨SimpleGraph.Coloring.ofIsEmpty, isRichNeighborEdgeColoring_bot _⟩) bot_le

/-! ### 3. Vertex Palettes and the Multigraph Palette-Intersection Characterization -/

/-- The *vertex palette* of colors on edges of `G` incident with `v` under `c`. -/
def vertexPalette (G : Graph α β) (c : G.EdgeColoring C) (v : α) : Set C :=
  c '' (Subtype.val ⁻¹' G.incidenceSet v)

/-- Definitional unfolding of `Graph.vertexPalette`. -/
theorem vertexPalette_def (G : Graph α β) (c : G.EdgeColoring C) (v : α) :
    G.vertexPalette c v = c '' (Subtype.val ⁻¹' G.incidenceSet v) := by rfl

/-- Membership characterization of `Graph.vertexPalette`. -/
@[simp, grind =]
theorem mem_vertexPalette_iff {G : Graph α β} {c : G.EdgeColoring C} {v : α} {k : C} :
    k ∈ G.vertexPalette c v ↔ ∃ e : E(G), G.Inc e.val v ∧ c e = k := Iff.rfl

/-- On a finite-edge multigraph, every vertex palette is finite. -/
theorem finite_vertexPalette (G : Graph α β) [Finite E(G)] (c : G.EdgeColoring C) (v : α) :
    (G.vertexPalette c v).Finite := (Set.toFinite _).image c

/-- Because `c` is proper, the vertex palette size at `v` equals `G.incidenceCount v`. -/
theorem ncard_vertexPalette_eq_incidenceCount (G : Graph α β) (c : G.EdgeColoring C)
    (v : α) : (G.vertexPalette c v).ncard = G.incidenceCount v := by
  rw [vertexPalette_def, (c.injOn_incidenceSet v).ncard_image, incidenceCount_def]
  exact Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
    (by simpa using G.incidenceSet_subset_edgeSet v)

private lemma eq_of_link_palette_inter {G : Graph α β} {c : G.EdgeColoring C} {u v : α}
    {f₁ f₂ : E(G)} (hf₁ : G.Inc f₁.val u) (hf₂ : G.Inc f₂.val v) (hcol : c f₁ = c f₂)
    (hmem : c f₁ ∈ c '' (Subtype.val ⁻¹' G.linkEdgeSet u v)) : f₁ = f₂ := by
  obtain ⟨f₀, hf₀, hf₀_eq⟩ := hmem
  have hfl₀ := (G.mem_linkEdgeSet_iff u v f₀.val).mp hf₀
  exact c.injOn_incidenceSet v
    ((c.injOn_incidenceSet u hfl₀.inc_left hf₁ hf₀_eq) ▸ hfl₀).inc_right hf₂ hcol

/-- Palette-intersection characterization in a loopless finite-edge multigraph: `e` linking `u, v`
is rich iff `(G.vertexPalette c u ∩ G.vertexPalette c v).ncard = G.edgeMultiplicity u v`. -/
theorem isRichEdge_iff_ncard_palette_inter {G : Graph α β} [G.Loopless] [Finite E(G)]
    {c : G.EdgeColoring C} {e : E(G)} {u v : α} (hlink : G.IsLink e.val u v) :
    G.IsRichEdge c e ↔
      (G.vertexPalette c u ∩ G.vertexPalette c v).ncard = G.edgeMultiplicity u v := by
  let S : Set C := c '' (Subtype.val ⁻¹' G.linkEdgeSet u v)
  have hS_sub : S ⊆ G.vertexPalette c u ∩ G.vertexPalette c v := fun k ⟨f, hf, hk⟩ ↦
    let hfl := (G.mem_linkEdgeSet_iff u v f.val).mp hf
    ⟨⟨f, hfl.inc_left, hk⟩, ⟨f, hfl.inc_right, hk⟩⟩
  have hS_card : S.ncard = G.edgeMultiplicity u v := by
    have hinj : Set.InjOn c (Subtype.val ⁻¹' G.linkEdgeSet u v) :=
      (c.injOn_incidenceSet u).mono fun _ hf ↦ G.linkEdgeSet_subset_incidenceSet_left u v hf
    rw [edgeMultiplicity_def, hinj.ncard_image]
    exact Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
      (by simpa using G.linkEdgeSet_subset_edgeSet u v)
  have heq_iff : G.IsRichEdge c e ↔ G.vertexPalette c u ∩ G.vertexPalette c v = S := by
    refine ⟨fun hr ↦ Set.Subset.antisymm ?_ hS_sub, fun heq f₁ hf₁ f₂ hf₂ hcol ↦ ?_⟩
    · rintro k ⟨⟨f₁, hf₁, rfl⟩, ⟨f₂, hf₂, hf₂_eq⟩⟩
      by_cases h12 : f₁ = f₂
      · subst h12; obtain ⟨w, hw⟩ := hf₁
        exact ⟨f₁, by simpa [hf₂.eq_of_isLink_of_ne_left hw hlink.ne.symm] using hw, rfl⟩
      · refine (h12 (hr
          (lineGraph_adj.mpr ⟨fun h : e = f₁ ↦ c.valid (lineGraph_adj.mpr
            ⟨h12, v, h ▸ hlink.inc_right, hf₂⟩) hf₂_eq.symm, u, hlink.inc_left, hf₁⟩)
          (lineGraph_adj.mpr ⟨fun h : e = f₂ ↦ c.valid (lineGraph_adj.mpr
            ⟨h12, u, hf₁, h ▸ hlink.inc_left⟩) hf₂_eq.symm, v, hlink.inc_right, hf₂⟩)
          hf₂_eq.symm)).elim
    · obtain ⟨_, x, hex, hfx₁⟩ := lineGraph_adj.mp hf₁
      obtain ⟨_, y, hey, hfx₂⟩ := lineGraph_adj.mp hf₂
      rcases hex.eq_or_eq_of_isLink hlink with hxu | hxv <;>
        rcases hey.eq_or_eq_of_isLink hlink with hyu | hyv
      · exact c.injOn_incidenceSet u (hxu ▸ hfx₁) (hyu ▸ hfx₂) hcol
      · exact eq_of_link_palette_inter (hxu ▸ hfx₁) (hyv ▸ hfx₂) hcol
          (show c f₁ ∈ S from heq ▸ ⟨⟨f₁, hxu ▸ hfx₁, rfl⟩, ⟨f₂, hyv ▸ hfx₂, hcol.symm⟩⟩)
      · exact (eq_of_link_palette_inter (hyu ▸ hfx₂) (hxv ▸ hfx₁) hcol.symm
          (show c f₂ ∈ S from heq ▸ ⟨⟨f₂, hyu ▸ hfx₂, rfl⟩, ⟨f₁, hxv ▸ hfx₁, hcol⟩⟩)).symm
      · exact c.injOn_incidenceSet v (hxv ▸ hfx₁) (hyv ▸ hfx₂) hcol
  exact heq_iff.trans ⟨fun h ↦ by rw [h, hS_card], fun h ↦ (Set.eq_of_subset_of_ncard_le hS_sub
    (by omega) ((G.finite_vertexPalette c u).inter_of_left _)).symm⟩

/-! ### 4. The Rich-Edge Spanning Subgraph -/

/-- The *rich-edge spanning subgraph* obtained by restricting `G` to `c`-rich edges. -/
def richEdgeSubgraph (G : Graph α β) (c : G.EdgeColoring C) : Graph α β :=
  G.restrict {e : β | ∃ he : e ∈ E(G), G.IsRichEdge c ⟨e, he⟩}

/-- Definitional unfolding of `Graph.richEdgeSubgraph`. -/
theorem richEdgeSubgraph_def (G : Graph α β) (c : G.EdgeColoring C) :
    G.richEdgeSubgraph c =
      G.restrict {e : β | ∃ he : e ∈ E(G), G.IsRichEdge c ⟨e, he⟩} := by rfl

/-- The rich-edge subgraph is a subgraph of `G`. -/
theorem richEdgeSubgraph_le (G : Graph α β) (c : G.EdgeColoring C) :
    G.richEdgeSubgraph c ≤ G := G.restrict_le

/-- The rich-edge subgraph is a spanning subgraph of `G`. -/
theorem richEdgeSubgraph_isSpanningSubgraph (G : Graph α β) (c : G.EdgeColoring C) :
    G.richEdgeSubgraph c ≤s G := ⟨G.restrict_le, rfl⟩

/-- The vertex set of `G.richEdgeSubgraph c` coincides with `V(G)`. -/
@[simp]
theorem vertexSet_richEdgeSubgraph (G : Graph α β) (c : G.EdgeColoring C) :
    V(G.richEdgeSubgraph c) = V(G) := by rfl

/-- Edge-set membership characterization for `Graph.richEdgeSubgraph`. -/
@[simp, grind =]
theorem mem_edgeSet_richEdgeSubgraph_iff {G : Graph α β} {c : G.EdgeColoring C} {e : β} :
    e ∈ E(G.richEdgeSubgraph c) ↔ ∃ he : e ∈ E(G), G.IsRichEdge c ⟨e, he⟩ := by
  rw [richEdgeSubgraph_def, edgeSet_restrict]; exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨he, hr⟩ ↦ ⟨he, he, hr⟩⟩

/-- Link characterization for `Graph.richEdgeSubgraph`. -/
@[simp, grind =]
theorem isLink_richEdgeSubgraph_iff {G : Graph α β} {c : G.EdgeColoring C} {e : β} {u v : α} :
    (G.richEdgeSubgraph c).IsLink e u v ↔
      ∃ h : G.IsLink e u v, G.IsRichEdge c ⟨e, h.edge_mem⟩ := by
  rw [richEdgeSubgraph_def, restrict_isLink]
  exact ⟨fun ⟨⟨_, hr⟩, hl⟩ ↦ ⟨hl, hr⟩, fun ⟨hl, hr⟩ ↦ ⟨⟨hl.edge_mem, hr⟩, hl⟩⟩

/-! ### 5. The Petruševski–Škrekovski `2χ'` Conjecture on Multigraphs -/

/-- **Petruševski–Škrekovski $2\chi'$ Conjecture** (2024) for finite loopless multigraphs. -/
def RichNeighborTwoChromaticConjecture : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)) [G.Loopless],
    G.richNeighborChromaticIndex ≤ 2 * G.lineGraph.chromaticNumber

/-- Definitional unfolding of `Graph.RichNeighborTwoChromaticConjecture`. -/
theorem richNeighborTwoChromaticConjecture_def :
    RichNeighborTwoChromaticConjecture = ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)) [G.Loopless],
      G.richNeighborChromaticIndex ≤ 2 * G.lineGraph.chromaticNumber := by rfl

/-- Equivalence characterization of `Graph.RichNeighborTwoChromaticConjecture`. -/
@[simp, grind =]
theorem richNeighborTwoChromaticConjecture_iff :
    RichNeighborTwoChromaticConjecture ↔ ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)) [G.Loopless],
      G.richNeighborChromaticIndex ≤ 2 * G.lineGraph.chromaticNumber := Iff.rfl

private lemma relabelGraph_le {α β α' β' : Type*} (G : Graph α β) [G.Loopless]
    (eV : V(G) ≃ α') (eE : E(G) ≃ β') (h : ∀ G' : Graph α' β', [G'.Loopless] →
      G'.richNeighborChromaticIndex ≤ 2 * G'.lineGraph.chromaticNumber) :
    G.richNeighborChromaticIndex ≤ 2 * G.lineGraph.chromaticNumber := by
  let G' : Graph α' β' := {
    vertexSet := Set.univ, edgeSet := Set.univ
    IsLink e' x' y' := G.IsLink (eE.symm e').val (eV.symm x').val (eV.symm y').val
    isLink_symm _ _ := ⟨fun _ _ hl ↦ hl.symm⟩
    eq_or_eq_of_isLink_of_isLink _ _ _ _ _ hl hl' := (hl.left_eq_or_eq hl').imp
      (fun heq ↦ eV.symm.injective (Subtype.ext heq))
      (fun heq ↦ eV.symm.injective (Subtype.ext heq))
    edge_mem_iff_exists_isLink e' := ⟨fun _ ↦
      let ⟨_, _, hl⟩ := G.exists_isLink_of_mem_edgeSet (eE.symm e').property
      ⟨eV ⟨_, hl.left_mem⟩, eV ⟨_, hl.right_mem⟩, by simpa using hl⟩, fun _ ↦ mem_univ _⟩
    left_mem_of_isLink _ _ _ _ := Set.mem_univ _ }
  let φ : G.Iso G' := {
    vertexEquiv := eV.trans ⟨fun x ↦ ⟨x, trivial⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    edgeEquiv := eE.trans ⟨fun e ↦ ⟨e, trivial⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    map_isLink_iff := fun e x y ↦ by
      change G.IsLink (eE.symm (eE e)).val (eV.symm (eV x)).val (eV.symm (eV y)).val ↔ _
      simp only [Equiv.symm_apply_apply] }
  have : G'.Loopless := ⟨fun _ _ hl ↦ G.not_isLoopAt _ _ hl⟩
  rw [φ.richNeighborChromaticIndex_eq, SimpleGraph.chromaticNumber_congr φ.lineGraph]; exact h G'

/-- Universe-polymorphic equivalence for `Graph.RichNeighborTwoChromaticConjecture`. -/
theorem richNeighborTwoChromaticConjecture_iff_forall.{u, v} :
    RichNeighborTwoChromaticConjecture ↔
      ∀ {α : Type u} {β : Type v} (G : Graph α β) [G.Loopless] [Finite V(G)] [Finite E(G)],
        G.richNeighborChromaticIndex ≤ 2 * G.lineGraph.chromaticNumber :=
  ⟨fun h _ _ G _ _ _ ↦ relabelGraph_le G (Finite.equivFin V(G)) (Finite.equivFin E(G))
      fun _ ↦ h _ _ _,
   fun h _ _ G _ ↦ relabelGraph_le G (Equiv.ulift.{u}.symm : V(G) ≃ _)
      (Equiv.ulift.{v}.symm : E(G) ≃ _) fun _ ↦ h _⟩

end Graph

namespace SimpleGraph

variable {V : Type*} {W : Type*} {C : Type*} {C' : Type*}

/-! ### 6. Rich Edges and Rich-Neighbor Edge Colorings on Simple Graphs -/

/-- An edge `e : G.edgeSet` is *rich* under `c` if its `G.lineGraph` neighbors have distinct
colors. -/
def IsRichEdge (G : SimpleGraph V) (c : G.EdgeLabeling C) (e : G.edgeSet) : Prop :=
  Set.InjOn c (G.lineGraph.neighborSet e)

/-- Definitional unfolding of `SimpleGraph.IsRichEdge`. -/
theorem isRichEdge_def (G : SimpleGraph V) (c : G.EdgeLabeling C) (e : G.edgeSet) :
    G.IsRichEdge c e = Set.InjOn c (G.lineGraph.neighborSet e) := by rfl

/-- Characterization of `SimpleGraph.IsRichEdge`. -/
@[simp, grind =]
theorem isRichEdge_iff {G : SimpleGraph V} {c : G.EdgeLabeling C} {e : G.edgeSet} :
    G.IsRichEdge c e ↔ Set.InjOn c (G.lineGraph.neighborSet e) := Iff.rfl

/-- A rich edge gives injectivity of `c` on its line-graph neighborhood. -/
theorem IsRichEdge.injOn {G : SimpleGraph V} {c : G.EdgeLabeling C} {e : G.edgeSet}
    (h : G.IsRichEdge c e) : Set.InjOn c (G.lineGraph.neighborSet e) := h

/-- Post-composing an edge labeling with an injective color map preserves rich edges. -/
theorem IsRichEdge.comp_of_injective {G : SimpleGraph V} {c : G.EdgeLabeling C} {e : G.edgeSet}
    (he : G.IsRichEdge c e) {f : C → C'} (hf : Function.Injective f) :
    G.IsRichEdge (c.compRight f) e := fun _ h₁ _ h₂ hfeq ↦ he h₁ h₂ (hf hfeq)

private lemma mapEdgeSet_eq_lineGraph {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') (e : G.edgeSet) : φ.toHom.mapEdgeSet e = φ.lineGraph e := by
  rcases e with ⟨s, hs⟩; induction s using Sym2.inductionOn with | mk u v => rfl

/-- Graph isomorphisms preserve rich edges. -/
theorem Iso.isRichEdge_iff {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    (c' : G'.EdgeLabeling C) (e : G.edgeSet) :
    G.IsRichEdge (c'.pullback φ.toHom) e ↔ G'.IsRichEdge c' (φ.lineGraph e) := by
  rw [SimpleGraph.isRichEdge_iff, SimpleGraph.isRichEdge_iff]
  have hfun : (fun x : G.edgeSet ↦ (c'.pullback φ.toHom) x) = c' ∘ φ.lineGraph :=
    funext fun x ↦ by simp [EdgeLabeling.pullback_apply, mapEdgeSet_eq_lineGraph]; rfl
  change Set.InjOn (fun x : G.edgeSet ↦ (c'.pullback φ.toHom) x) (G.lineGraph.neighborSet e) ↔ _
  rw [hfun]; exact injOn_neighborSet_comp_iso φ.lineGraph c' e

/-- Under a proper edge coloring `c`, `e = s(u, v)` is rich iff
`c.incidentColorSet u ∩ c.incidentColorSet v = {c e}`. -/
theorem isRichEdge_iff_incidentColorSet_inter {G : SimpleGraph V} {c : G.EdgeLabeling C}
    (hc : G.IsProperEdgeColoring c) {e : G.edgeSet} {u v : V} (he : (e : Sym2 V) = s(u, v)) :
    G.IsRichEdge c e ↔ c.incidentColorSet u ∩ c.incidentColorSet v = {c e} := by
  have huv : G.Adj u v := (G.mem_edgeSet).mp (he ▸ e.property)
  have he_eq : e = ⟨s(u, v), huv⟩ := Subtype.ext he
  have he_sw : (⟨s(v, u), huv.symm⟩ : G.edgeSet) = e := Subtype.ext (Sym2.eq_swap.trans he.symm)
  refine ⟨fun hrich ↦ ?_, fun hinter e₁ he₁ e₂ he₂ hcol ↦ ?_⟩
  · ext γ; simp only [Set.mem_inter_iff, EdgeLabeling.mem_incidentColorSet_iff, mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨⟨v, huv, by rw [EdgeLabeling.get_eq, ← he_eq]⟩,
      ⟨u, huv.symm, by rw [EdgeLabeling.get_eq, he_sw]⟩⟩⟩
    rintro ⟨⟨w₁, h₁, hw₁⟩, ⟨w₂, h₂, hw₂⟩⟩
    by_cases h1v : w₁ = v; · subst h1v; rw [← hw₁, EdgeLabeling.get_eq, ← he_eq]
    by_cases h2u : w₂ = u; · subst h2u; rw [← hw₂, EdgeLabeling.get_eq, he_sw]
    have hn₁ : (⟨s(u, w₁), h₁⟩ : G.edgeSet) ≠ e := fun h ↦ h1v <| by
      simpa [he, Sym2.eq_iff, huv.ne] using congrArg Subtype.val h
    have hn₂ : (⟨s(v, w₂), h₂⟩ : G.edgeSet) ≠ e := fun h ↦ h2u <| by
      simpa [he, Sym2.eq_iff, huv.ne.symm] using congrArg Subtype.val h
    have hs := Sym2.eq_iff.mp (congrArg Subtype.val <| hrich
      (lineGraph_adj_iff_exists.mpr ⟨hn₁.symm, u, by simp [he], Sym2.mem_mk_left u w₁⟩)
      (lineGraph_adj_iff_exists.mpr ⟨hn₂.symm, v, by simp [he], Sym2.mem_mk_left v w₂⟩)
      (by change c.get u w₁ h₁ = c.get v w₂ h₂; rw [hw₁, hw₂]))
    exact hs.elim (fun ⟨h', _⟩ ↦ (huv.ne h').elim) fun ⟨_, hwv⟩ ↦ (h1v hwv).elim
  · obtain ⟨_, x, hxe, hxe₁⟩ := lineGraph_adj_iff_exists.mp he₁
    obtain ⟨_, y, hye, hye₂⟩ := lineGraph_adj_iff_exists.mp he₂
    by_cases hxy : x = y
    · subst hxy; by_contra hne; exact hc (lineGraph_adj_iff_exists.mpr ⟨hne, x, hxe₁, hye₂⟩) hcol
    · have hin : ∀ (f : G.edgeSet) z, z ∈ (f : Sym2 V) → c f ∈ c.incidentColorSet z := by
        rintro ⟨_, hs⟩ _ hz; obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hz; exact ⟨w, hs, rfl⟩
      have hm : c e₁ ∈ c.incidentColorSet u ∩ c.incidentColorSet v := by
        rcases (by simpa [he] using hxe : x = u ∨ x = v) with hxu | hxv <;>
          rcases (by simpa [he] using hye : y = u ∨ y = v) with hyu | hyv
        exacts [(hxy (hxu.trans hyu.symm)).elim,
          ⟨hin _ _ (hxu ▸ hxe₁), hcol ▸ hin _ _ (hyv ▸ hye₂)⟩,
          ⟨hcol ▸ hin _ _ (hyu ▸ hye₂), hin _ _ (hxv ▸ hxe₁)⟩, (hxy (hxv.trans hyv.symm)).elim]
      rw [hinter, Set.mem_singleton_iff] at hm; exact (hc he₁ hm.symm).elim

/-- `c` is *rich-neighbor* if it is proper and every non-isolated edge hits a rich neighbor. -/
def IsRichNeighborEdgeColoring (G : SimpleGraph V) (c : G.EdgeLabeling C) : Prop :=
  G.IsProperEdgeColoring c ∧ ∀ e : G.edgeSet, (G.lineGraph.neighborSet e).Nonempty →
    ∃ f : G.edgeSet, G.lineGraph.Adj e f ∧ G.IsRichEdge c f

/-- Definitional unfolding of `SimpleGraph.IsRichNeighborEdgeColoring`. -/
theorem isRichNeighborEdgeColoring_def (G : SimpleGraph V) (c : G.EdgeLabeling C) :
    G.IsRichNeighborEdgeColoring c = (G.IsProperEdgeColoring c ∧
      ∀ e : G.edgeSet, (G.lineGraph.neighborSet e).Nonempty →
        ∃ f : G.edgeSet, G.lineGraph.Adj e f ∧ G.IsRichEdge c f) := by rfl

/-- Characterization of `SimpleGraph.IsRichNeighborEdgeColoring`. -/
@[simp, grind =]
theorem isRichNeighborEdgeColoring_iff {G : SimpleGraph V} {c : G.EdgeLabeling C} :
    G.IsRichNeighborEdgeColoring c ↔ G.IsProperEdgeColoring c ∧
      ∀ e : G.edgeSet, (G.lineGraph.neighborSet e).Nonempty →
        ∃ f : G.edgeSet, G.lineGraph.Adj e f ∧ G.IsRichEdge c f := Iff.rfl

/-- Every rich-neighbor edge coloring of a simple graph is proper. -/
theorem IsRichNeighborEdgeColoring.isProperEdgeColoring {G : SimpleGraph V}
    {c : G.EdgeLabeling C} (hc : G.IsRichNeighborEdgeColoring c) :
    G.IsProperEdgeColoring c := hc.1

/-- Post-composing a rich-neighbor edge coloring with an injective map preserves the property. -/
theorem IsRichNeighborEdgeColoring.comp_of_injective {G : SimpleGraph V} {c : G.EdgeLabeling C}
    (hc : G.IsRichNeighborEdgeColoring c) {f : C → C'} (hf : Function.Injective f) :
    G.IsRichNeighborEdgeColoring (c.compRight f) :=
  ⟨hc.1.compRight_of_injective hf, fun e hne ↦
    let ⟨g, hadj, hr⟩ := hc.2 e hne; ⟨g, hadj, hr.comp_of_injective hf⟩⟩

/-- Graph isomorphisms preserve rich-neighbor edge colorings. -/
theorem Iso.isRichNeighborEdgeColoring_iff {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    (c' : G'.EdgeLabeling C) :
    G.IsRichNeighborEdgeColoring (c'.pullback φ.toHom) ↔ G'.IsRichNeighborEdgeColoring c' := by
  have hfun : (fun x : G.edgeSet ↦ (c'.pullback φ.toHom) x) = c' ∘ φ.lineGraph :=
    funext fun x ↦ by simp [EdgeLabeling.pullback_apply, mapEdgeSet_eq_lineGraph]; rfl
  have hprop : G.IsProperEdgeColoring (c'.pullback φ.toHom) ↔ G'.IsProperEdgeColoring c' :=
    ⟨fun h e₁' e₂' hadj' ↦ by
      have hadj : G.lineGraph.Adj (φ.lineGraph.symm e₁') (φ.lineGraph.symm e₂') :=
        (φ.lineGraph.map_rel_iff).mp (by simpa using hadj')
      simpa [EdgeLabeling.pullback_apply, mapEdgeSet_eq_lineGraph] using h hadj,
     fun h ↦ h.pullback_of_injective φ.toHom φ.injective⟩
  rw [SimpleGraph.isRichNeighborEdgeColoring_iff, SimpleGraph.isRichNeighborEdgeColoring_iff]
  refine and_congr hprop ?_
  change (∀ x : G.edgeSet, (G.lineGraph.neighborSet x).Nonempty →
      ∃ y : G.edgeSet, G.lineGraph.Adj x y ∧
        Set.InjOn (fun z ↦ (c'.pullback φ.toHom) z) (G.lineGraph.neighborSet y)) ↔ _
  rw [hfun]; exact exists_rich_neighbor_comp_iso φ.lineGraph c'

/-- Every proper edge coloring of a simple graph with at most one edge is rich-neighbor. -/
theorem isRichNeighborEdgeColoring_of_subsingleton_edge (G : SimpleGraph V)
    [Subsingleton G.edgeSet] {c : G.EdgeLabeling C} (hc : G.IsProperEdgeColoring c) :
    G.IsRichNeighborEdgeColoring c :=
  ⟨hc, fun e ⟨f, hf⟩ ↦ False.elim (((mem_neighborSet _ _ _).mp hf).ne (Subsingleton.elim e f))⟩

/-- Every edge labeling of `⊥` is vacuously a rich-neighbor edge coloring. -/
theorem isRichNeighborEdgeColoring_bot (c : (⊥ : SimpleGraph V).EdgeLabeling C) :
    (⊥ : SimpleGraph V).IsRichNeighborEdgeColoring c :=
  ⟨isProperEdgeColoring_bot c, fun e _ ↦ False.elim (by have := e.property; simp at this)⟩

/-- Canonical equivalence between proper edge colorings of `G` and of `Graph.ofSimpleGraph G`. -/
def equivOfSimpleGraphEdgeColoring (G : SimpleGraph V) (C : Type*) :
    {c : G.EdgeLabeling C // G.IsProperEdgeColoring c} ≃
      (Graph.ofSimpleGraph G).EdgeColoring C where
  toFun c := (G.equivLineGraphColoring C c).comp (Graph.lineGraphOfSimpleGraphIso G).toHom
  invFun c' :=
    (G.equivLineGraphColoring C).symm (c'.comp (Graph.lineGraphOfSimpleGraphIso G).symm.toHom)
  left_inv _ := Subtype.ext (funext fun _ ↦ by simp)
  right_inv _ := by ext _; simp

/-- Evaluation of `SimpleGraph.equivOfSimpleGraphEdgeColoring` on a multigraph edge. -/
@[simp]
theorem equivOfSimpleGraphEdgeColoring_apply (G : SimpleGraph V) (C : Type*)
    (c : {c : G.EdgeLabeling C // G.IsProperEdgeColoring c})
    (e : (Graph.ofSimpleGraph G).edgeSet) :
    G.equivOfSimpleGraphEdgeColoring C c e = c.val (Graph.lineGraphOfSimpleGraphIso G e) := by rfl

/-- Evaluation of the inverse of `SimpleGraph.equivOfSimpleGraphEdgeColoring` on an edge. -/
@[simp]
theorem equivOfSimpleGraphEdgeColoring_symm_apply (G : SimpleGraph V) (C : Type*)
    (c' : (Graph.ofSimpleGraph G).EdgeColoring C) (e : G.edgeSet) :
    ((G.equivOfSimpleGraphEdgeColoring C).symm c').val e =
      c' ((Graph.lineGraphOfSimpleGraphIso G).symm e) := by rfl

/-- Rich edges in `Graph.ofSimpleGraph G` correspond to rich edges in `G`. -/
theorem isRichEdge_iff_ofSimpleGraph {G : SimpleGraph V} {c : G.EdgeLabeling C}
    (hc : G.IsProperEdgeColoring c) (e : (Graph.ofSimpleGraph G).edgeSet) :
    (Graph.ofSimpleGraph G).IsRichEdge (G.equivOfSimpleGraphEdgeColoring C ⟨c, hc⟩) e ↔
      G.IsRichEdge c (Graph.lineGraphOfSimpleGraphIso G e) := by
  rw [Graph.isRichEdge_iff, isRichEdge_iff]
  exact injOn_neighborSet_comp_iso (Graph.lineGraphOfSimpleGraphIso G) c e

/-- Bridge between `SimpleGraph.IsRichNeighborEdgeColoring` and `Graph.ofSimpleGraph G`. -/
theorem isRichNeighborEdgeColoring_iff_ofSimpleGraph {G : SimpleGraph V} {c : G.EdgeLabeling C}
    (hc : G.IsProperEdgeColoring c) :
    G.IsRichNeighborEdgeColoring c ↔ (Graph.ofSimpleGraph G).IsRichNeighborEdgeColoring
      (G.equivOfSimpleGraphEdgeColoring C ⟨c, hc⟩) := by
  simp only [isRichNeighborEdgeColoring_iff, Graph.isRichNeighborEdgeColoring_iff,
    isRichEdge_iff, Graph.isRichEdge_iff, hc, true_and]
  exact (exists_rich_neighbor_comp_iso (Graph.lineGraphOfSimpleGraphIso G) c).symm

/-- Converse bridge from `Graph.IsRichNeighborEdgeColoring` on `Graph.ofSimpleGraph G`. -/
theorem isRichNeighborEdgeColoring_ofSimpleGraph_iff {G : SimpleGraph V}
    (c' : (Graph.ofSimpleGraph G).EdgeColoring C) :
    (Graph.ofSimpleGraph G).IsRichNeighborEdgeColoring c' ↔
      G.IsRichNeighborEdgeColoring ((G.equivOfSimpleGraphEdgeColoring C).symm c').val := by
  conv_lhs => rw [← (G.equivOfSimpleGraphEdgeColoring C).apply_symm_apply c']
  exact (isRichNeighborEdgeColoring_iff_ofSimpleGraph _).symm

/-! ### 7. The Rich-Neighbor Chromatic Index of a Simple Graph and Comparison Bounds -/

/-- The *rich-neighbor chromatic index* `rn(G) : ℕ∞` of a simple graph `G`. -/
noncomputable def richNeighborChromaticIndex (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ c : G.EdgeLabeling (Fin n), G.IsRichNeighborEdgeColoring c), (n : ℕ∞)

/-- Definitional unfolding of `SimpleGraph.richNeighborChromaticIndex`. -/
theorem richNeighborChromaticIndex_def (G : SimpleGraph V) :
    G.richNeighborChromaticIndex = ⨅ (n : ℕ)
      (_ : ∃ c : G.EdgeLabeling (Fin n), G.IsRichNeighborEdgeColoring c), (n : ℕ∞) := by rfl

/-- An existing rich-neighbor `n`-edge coloring witnesses `G.richNeighborChromaticIndex ≤ n`. -/
theorem richNeighborChromaticIndex_le_of_exists {G : SimpleGraph V} {n : ℕ}
    (h : ∃ c : G.EdgeLabeling (Fin n), G.IsRichNeighborEdgeColoring c) :
    G.richNeighborChromaticIndex ≤ n := iInf_le_of_le n (iInf_le _ h)

/-- Lower-bound characterization for `SimpleGraph.richNeighborChromaticIndex`. -/
theorem le_richNeighborChromaticIndex_iff {G : SimpleGraph V} {a : ℕ∞} :
    a ≤ G.richNeighborChromaticIndex ↔
      ∀ (n : ℕ) (c : G.EdgeLabeling (Fin n)), G.IsRichNeighborEdgeColoring c → a ≤ n := by
  simp only [richNeighborChromaticIndex_def, le_iInf_iff, exists_imp]

/-- `Graph.ofSimpleGraph G` has the same rich-neighbor chromatic index as `G`. -/
@[simp]
theorem richNeighborChromaticIndex_ofSimpleGraph (G : SimpleGraph V) :
    (Graph.ofSimpleGraph G).richNeighborChromaticIndex = G.richNeighborChromaticIndex :=
  le_antisymm
    (le_richNeighborChromaticIndex_iff.mpr fun n c hc ↦
      Graph.richNeighborChromaticIndex_le_of_exists
        ⟨G.equivOfSimpleGraphEdgeColoring (Fin n) ⟨c, hc.isProperEdgeColoring⟩,
          (isRichNeighborEdgeColoring_iff_ofSimpleGraph hc.isProperEdgeColoring).mp hc⟩)
    (Graph.le_richNeighborChromaticIndex_iff.mpr fun n c' hc' ↦
      richNeighborChromaticIndex_le_of_exists
        ⟨((G.equivOfSimpleGraphEdgeColoring (Fin n)).symm c').val,
          (isRichNeighborEdgeColoring_ofSimpleGraph_iff c').mp hc'⟩)

/-- On a finite vertex type, `G.richNeighborChromaticIndex` is finite. -/
theorem richNeighborChromaticIndex_ne_top (G : SimpleGraph V) [Finite V] :
    G.richNeighborChromaticIndex ≠ ⊤ := by
  rw [← richNeighborChromaticIndex_ofSimpleGraph]
  exact (Graph.ofSimpleGraph G).richNeighborChromaticIndex_ne_top

/-- On a finite vertex type, `G` admits a rich-neighbor coloring in `rn(G).toNat` colors. -/
theorem exists_isRichNeighborEdgeColoring_card_eq (G : SimpleGraph V) [Finite V] :
    ∃ c : G.EdgeLabeling (Fin G.richNeighborChromaticIndex.toNat),
      G.IsRichNeighborEdgeColoring c := by
  rw [← richNeighborChromaticIndex_ofSimpleGraph]
  obtain ⟨c', hc'⟩ := (Graph.ofSimpleGraph G).exists_isRichNeighborEdgeColoring_card_eq
  exact ⟨((G.equivOfSimpleGraphEdgeColoring _).symm c').val,
    (isRichNeighborEdgeColoring_ofSimpleGraph_iff c').mp hc'⟩

/-- $\chi'(G) \le \mathrm{rn}(G)$ for every simple graph `G`. -/
theorem chromaticNumber_lineGraph_le_richNeighborChromaticIndex (G : SimpleGraph V) :
    G.lineGraph.chromaticNumber ≤ G.richNeighborChromaticIndex := by
  change G.chromaticIndex ≤ G.richNeighborChromaticIndex
  rw [← Graph.chromaticNumber_lineGraph_ofSimpleGraph G,
    ← richNeighborChromaticIndex_ofSimpleGraph]
  exact (Graph.ofSimpleGraph G).chromaticNumber_lineGraph_le_richNeighborChromaticIndex

/-- $\mathrm{rn}(G) \le \chi'_s(G)$ for every simple graph `G`. -/
theorem richNeighborChromaticIndex_le_strongChromaticIndex (G : SimpleGraph V) :
    G.richNeighborChromaticIndex ≤ G.strongChromaticIndex := by
  rw [strongChromaticIndex_def, chromaticNumber_eq_biInf]
  refine le_iInf fun n ↦ le_iInf fun ⟨C⟩ ↦ richNeighborChromaticIndex_le_of_exists ⟨fun e ↦ C e,
    fun _ _ hadj ↦ C.valid (graphPower_adj.mpr
      ⟨hadj.ne, by rw [edist_eq_one_iff_adj.mpr hadj]; exact one_le_two⟩),
    fun _ ⟨f, hf⟩ ↦ ⟨f, hf, fun f₁ hf₁ f₂ hf₂ hcol ↦ Classical.byContradiction fun hne ↦ ?_⟩⟩
  have hed : G.lineGraph.edist f₁ f₂ ≤ 2 := le_trans SimpleGraph.edist_triangle <| le_of_eq <| by
    rw [edist_eq_one_iff_adj.mpr hf₁.symm, edist_eq_one_iff_adj.mpr hf₂]; norm_num
  exact C.valid (graphPower_adj.mpr ⟨hne, hed⟩) hcol

/-- Isomorphic simple graphs have equal rich-neighbor chromatic indices. -/
theorem richNeighborChromaticIndex_congr {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') :
    G.richNeighborChromaticIndex = G'.richNeighborChromaticIndex := le_antisymm
  (le_richNeighborChromaticIndex_iff.mpr fun _ c' hc' ↦ richNeighborChromaticIndex_le_of_exists
    ⟨c'.pullback φ.toHom, (φ.isRichNeighborEdgeColoring_iff c').mpr hc'⟩)
  (le_richNeighborChromaticIndex_iff.mpr fun _ c hc ↦ richNeighborChromaticIndex_le_of_exists
    ⟨c.pullback φ.symm.toHom, (φ.symm.isRichNeighborEdgeColoring_iff c).mpr hc⟩)

/-- The edgeless simple graph `⊥` has rich-neighbor chromatic index `0`. -/
@[simp]
theorem richNeighborChromaticIndex_bot : (⊥ : SimpleGraph V).richNeighborChromaticIndex = 0 :=
  have : IsEmpty (⊥ : SimpleGraph V).edgeSet := ⟨fun ⟨_, he⟩ ↦ by simp at he⟩
  le_antisymm (richNeighborChromaticIndex_le_of_exists
    ⟨fun e ↦ isEmptyElim e, isRichNeighborEdgeColoring_bot _⟩) bot_le

/-! ### 8. The Rich-Edge Spanning Subgraph of a Simple Graph -/

/-- The *rich-edge spanning subgraph* of `G` whose edges are the `c`-rich edges of `G`. -/
def richEdgeSubgraph (G : SimpleGraph V) (c : G.EdgeLabeling C) : SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, G.IsRichEdge c ⟨s(u, v), h⟩
  symm := ⟨fun _ _ ⟨h, hr⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hr⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩

/-- Definitional unfolding of `SimpleGraph.richEdgeSubgraph`. -/
theorem richEdgeSubgraph_def (G : SimpleGraph V) (c : G.EdgeLabeling C) :
    G.richEdgeSubgraph c =
      { Adj := fun u v ↦ ∃ h : G.Adj u v, G.IsRichEdge c ⟨s(u, v), h⟩
        symm := ⟨fun _ _ ⟨h, hr⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hr⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩ } := by rfl

/-- The rich-edge subgraph is a subgraph of `G`. -/
theorem richEdgeSubgraph_le (G : SimpleGraph V) (c : G.EdgeLabeling C) :
    G.richEdgeSubgraph c ≤ G := fun _ _ ⟨h, _⟩ ↦ h

/-- Adjacency characterization for `SimpleGraph.richEdgeSubgraph`. -/
@[simp, grind =]
theorem richEdgeSubgraph_adj {G : SimpleGraph V} {c : G.EdgeLabeling C} {u v : V} :
    (G.richEdgeSubgraph c).Adj u v ↔ ∃ h : G.Adj u v, G.IsRichEdge c ⟨s(u, v), h⟩ := Iff.rfl

/-- Edge-set membership characterization for `SimpleGraph.richEdgeSubgraph`. -/
theorem mem_edgeSet_richEdgeSubgraph_iff {G : SimpleGraph V} {c : G.EdgeLabeling C}
    {e : Sym2 V} :
    e ∈ (G.richEdgeSubgraph c).edgeSet ↔ ∃ he : e ∈ G.edgeSet, G.IsRichEdge c ⟨e, he⟩ := by
  induction e using Sym2.inductionOn with | mk u v => rfl

/-- Bridge equating `Graph.ofSimpleGraph (G.richEdgeSubgraph c)` with `richEdgeSubgraph`. -/
theorem ofSimpleGraph_richEdgeSubgraph {G : SimpleGraph V} {c : G.EdgeLabeling C}
    (hc : G.IsProperEdgeColoring c) :
    Graph.ofSimpleGraph (G.richEdgeSubgraph c) =
      (Graph.ofSimpleGraph G).richEdgeSubgraph (G.equivOfSimpleGraphEdgeColoring C ⟨c, hc⟩) := by
  refine Graph.ext rfl fun e u v ↦ ?_
  simp only [Graph.isLink_richEdgeSubgraph_iff, Graph.ofSimpleGraph_isLink,
    mem_edgeSet_richEdgeSubgraph_iff]
  have hiso : ∀ he : s(u, v) ∈ G.edgeSet,
      Graph.lineGraphOfSimpleGraphIso G ⟨s(u, v), by simp [he]⟩ = ⟨s(u, v), he⟩ :=
    fun _ ↦ Subtype.ext (Graph.coe_lineGraphOfSimpleGraphIso_apply G _)
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl, he, hr⟩; refine ⟨⟨rfl, he⟩, ?_⟩
    rwa [isRichEdge_iff_ofSimpleGraph hc, hiso he]
  · rintro ⟨⟨rfl, he⟩, hr⟩; refine ⟨rfl, he, ?_⟩
    rwa [isRichEdge_iff_ofSimpleGraph hc, hiso he] at hr

/-- Converse bridge equating `(Graph.ofSimpleGraph G).richEdgeSubgraph c'` with
`ofSimpleGraph`. -/
theorem richEdgeSubgraph_ofSimpleGraph {G : SimpleGraph V}
    (c' : (Graph.ofSimpleGraph G).EdgeColoring C) :
    (Graph.ofSimpleGraph G).richEdgeSubgraph c' =
      Graph.ofSimpleGraph
        (G.richEdgeSubgraph ((G.equivOfSimpleGraphEdgeColoring C).symm c').val) := by
  conv_lhs => rw [← (G.equivOfSimpleGraphEdgeColoring C).apply_symm_apply c']
  exact (ofSimpleGraph_richEdgeSubgraph _).symm

/-! ### 9. The Petruševski–Škrekovski `2χ'` Conjecture on Simple Graphs -/

/-- **Petruševski–Škrekovski $2\chi'$ Conjecture** (2024) for finite simple graphs. -/
def RichNeighborTwoChromaticConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.richNeighborChromaticIndex ≤ 2 * G.lineGraph.chromaticNumber

/-- Definitional unfolding of `SimpleGraph.RichNeighborTwoChromaticConjecture`. -/
theorem richNeighborTwoChromaticConjecture_def :
    RichNeighborTwoChromaticConjecture = ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.richNeighborChromaticIndex ≤ 2 * G.lineGraph.chromaticNumber := by rfl

/-- Equivalence characterization of `SimpleGraph.RichNeighborTwoChromaticConjecture`. -/
@[simp, grind =]
theorem richNeighborTwoChromaticConjecture_iff :
    RichNeighborTwoChromaticConjecture ↔ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.richNeighborChromaticIndex ≤ 2 * G.lineGraph.chromaticNumber := Iff.rfl

/-- Universe-polymorphic equivalence for `SimpleGraph.RichNeighborTwoChromaticConjecture`. -/
theorem richNeighborTwoChromaticConjecture_iff_forall.{u} :
    RichNeighborTwoChromaticConjecture ↔
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
        G.richNeighborChromaticIndex ≤ 2 * G.lineGraph.chromaticNumber := by
  refine ⟨fun h V _ G ↦ ?_, fun h n G ↦ ?_⟩
  · let φ : G ≃g (G.comap (Finite.equivFin V).symm) := ⟨Finite.equivFin V, by simp⟩
    rw [richNeighborChromaticIndex_congr φ, chromaticNumber_congr φ.lineGraph]; exact h _ _
  · let φ : G ≃g ((G.comap Equiv.ulift) : SimpleGraph (ULift.{u} (Fin n))) :=
      ⟨Equiv.ulift.symm, by simp⟩
    rw [richNeighborChromaticIndex_congr φ, chromaticNumber_congr φ.lineGraph]; exact h _

end SimpleGraph

namespace Graph

/-- The multigraph $2\chi'$ conjecture implies the simple-graph $2\chi'$ conjecture. -/
theorem RichNeighborTwoChromaticConjecture.toSimpleGraph
    (h : Graph.RichNeighborTwoChromaticConjecture) :
    SimpleGraph.RichNeighborTwoChromaticConjecture := fun n G ↦ by
  simpa [Graph.chromaticNumber_lineGraph_ofSimpleGraph] using
    Graph.richNeighborTwoChromaticConjecture_iff_forall.{0, 0}.mp h (Graph.ofSimpleGraph G)

end Graph

namespace SimpleGraph

/-! ### 10. Concrete Non-Vacuity and Sharpness Witnesses (`K₂`, `P₃`, `K₃`, `C₄`) -/

private lemma isRichNeighbor_of_injective {V C : Type*} {G : SimpleGraph V} {c : G.EdgeLabeling C}
    (hc : Function.Injective c) : G.IsRichNeighborEdgeColoring c :=
  ⟨fun _ _ hadj hcol ↦ hadj.ne (hc hcol), fun _ ⟨f, hf⟩ ↦ ⟨f, hf, fun _ _ _ _ h ↦ hc h⟩⟩

private lemma two_le_chromaticNumber_lineGraph_of_adj {V : Type*} {G : SimpleGraph V}
    {e₀ e₁ : G.edgeSet} (hadj : G.lineGraph.Adj e₀ e₁) :
    (2 : ℕ∞) ≤ G.lineGraph.chromaticNumber := by
  refine le_chromaticNumber_of_pairwise_adj (by simp)
    (fun i : Fin 2 ↦ if i = 0 then e₀ else e₁) fun i j hij ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  exacts [(hij rfl).elim, hadj, hadj.symm, (hij rfl).elim]

/-- Exact rich-neighbor chromatic index of $K_2$: $\mathrm{rn}(K_2) = 1 = \chi'(K_2)$. -/
theorem richNeighborChromaticIndex_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).richNeighborChromaticIndex = 1 := by
  have : Subsingleton (⊤ : SimpleGraph (Fin 2)).edgeSet := ⟨fun ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ ↦ by
    induction s₁ using Sym2.inductionOn with | mk a b =>
    induction s₂ using Sym2.inductionOn with | mk c d =>
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp at h₁ h₂ ⊢⟩
  exact le_antisymm (richNeighborChromaticIndex_le_of_exists ⟨fun _ ↦ (0 : Fin 1),
    isRichNeighborEdgeColoring_of_subsingleton_edge _ fun _ _ h ↦
      (h.ne (Subsingleton.elim _ _)).elim⟩)
    (chromaticNumber_lineGraph_top_fin_two.symm.trans_le
      (chromaticNumber_lineGraph_le_richNeighborChromaticIndex _))

private def p3ColorTwo : (pathGraph 3).EdgeLabeling (Fin 2) :=
  fun e ↦ if (0 : Fin 3) ∈ e.val then 0 else 1

private lemma p3ColorTwo_injective : Function.Injective p3ColorTwo := by
  rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ hcol
  induction s₁ using Sym2.inductionOn with | mk a b =>
  induction s₂ using Sym2.inductionOn with | mk c d =>
  rw [mem_edgeSet, pathGraph_adj] at hs₁ hs₂
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [p3ColorTwo] at hs₁ hs₂ hcol ⊢

private lemma chromaticNumber_lineGraph_pathGraph_three :
    (pathGraph 3).lineGraph.chromaticNumber = 2 := le_antisymm
  ((colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr
    ⟨p3ColorTwo, fun _ _ hadj hcol ↦ hadj.ne (p3ColorTwo_injective hcol)⟩).chromaticNumber_le)
  (two_le_chromaticNumber_lineGraph_of_adj (e₀ := ⟨s(0, 1), by simp [pathGraph_adj]⟩)
    (e₁ := ⟨s(1, 2), by simp [pathGraph_adj]⟩)
    (lineGraph_adj_iff_exists.mpr ⟨by simp, 1, by simp, by simp⟩))

/-- Exact rich-neighbor chromatic index of $P_3$: $\mathrm{rn}(P_3) = 2$. -/
theorem richNeighborChromaticIndex_pathGraph_three :
    (pathGraph 3).richNeighborChromaticIndex = 2 := le_antisymm
  (richNeighborChromaticIndex_le_of_exists
    ⟨p3ColorTwo, isRichNeighbor_of_injective p3ColorTwo_injective⟩)
  (chromaticNumber_lineGraph_pathGraph_three.symm.trans_le
    (chromaticNumber_lineGraph_le_richNeighborChromaticIndex _))

/-- Exact rich-neighbor chromatic index of $K_3$: $\mathrm{rn}(K_3) = 3 = \chi'(K_3)$. -/
theorem richNeighborChromaticIndex_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).richNeighborChromaticIndex = 3 := by
  have hinj : Function.Injective topFinThreeEdgeColoring := by
    rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ hcol
    induction s₁ using Sym2.inductionOn with | mk a b =>
    induction s₂ using Sym2.inductionOn with | mk c d =>
    rw [mem_edgeSet] at hs₁ hs₂
    have hget : topFinThreeEdgeColoring.get a b hs₁ = topFinThreeEdgeColoring.get c d hs₂ := hcol
    rw [topFinThreeEdgeColoring_get, topFinThreeEdgeColoring_get] at hget
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp at hs₁ hs₂ hget ⊢
  exact le_antisymm (richNeighborChromaticIndex_le_of_exists
    ⟨topFinThreeEdgeColoring, isRichNeighbor_of_injective hinj⟩)
    (chromaticNumber_lineGraph_top_fin_three.symm.trans_le
      (chromaticNumber_lineGraph_le_richNeighborChromaticIndex _))

private def c4ColorTwo : (completeBipartiteGraph (Fin 2) (Fin 2)).EdgeLabeling (Fin 2) :=
  fun e ↦ Sym2.lift ⟨fun x y ↦ match x, y with
    | .inl i, .inr j | .inr j, .inl i => if i = j then 0 else 1
    | _, _ => 0, fun x y ↦ by cases x <;> cases y <;> rfl⟩ e.val

/-- Chromatic index of $C_4 \cong K_{2,2}$: $\chi'(C_4) = 2$. -/
theorem chromaticNumber_lineGraph_completeBipartiteGraph_fin_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).lineGraph.chromaticNumber = 2 := by
  have hprop : (completeBipartiteGraph (Fin 2) (Fin 2)).IsProperEdgeColoring c4ColorTwo := by
    rw [isProperEdgeColoring_iff_forall_adj]; intro v w₁ w₂ h₁ h₂ hcol
    rcases v with i | i <;> rcases w₁ with j₁ | j₁ <;> rcases w₂ with j₂ | j₂
    all_goals simp at h₁ h₂
    all_goals fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> simp [c4ColorTwo] at hcol ⊢
  exact le_antisymm
    (colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr
      ⟨c4ColorTwo, hprop⟩).chromaticNumber_le
    (two_le_chromaticNumber_lineGraph_of_adj (e₀ := ⟨s(Sum.inl 0, Sum.inr 0), by simp⟩)
      (e₁ := ⟨s(Sum.inl 0, Sum.inr 1), by simp⟩)
      (lineGraph_adj_iff_exists.mpr ⟨by simp, Sum.inl 0, by simp, by simp⟩))

private lemma c4_opp {a b : Fin 2} (f : (completeBipartiteGraph (Fin 2) (Fin 2)).edgeSet)
    (hf : (completeBipartiteGraph (Fin 2) (Fin 2)).lineGraph.Adj
      ⟨s(Sum.inl a, Sum.inr b), by simp⟩ f) :
    (completeBipartiteGraph (Fin 2) (Fin 2)).lineGraph.Adj f
      ⟨s(Sum.inl (1 - a), Sum.inr (1 - b)), by simp⟩ := by
  obtain ⟨a', b', rfl⟩ : ∃ a' b', f = ⟨s(Sum.inl a', Sum.inr b'), by simp⟩ := by
    rcases f with ⟨s, hs⟩; induction s using Sym2.inductionOn with | mk u v =>
    rcases u with x | y <;> rcases v with z | w
    exacts [(by simp at hs : False).elim, ⟨x, w, rfl⟩,
      ⟨z, y, Subtype.ext Sym2.eq_swap⟩, (by simp at hs : False).elim]
  rcases lineGraph_adj_iff_exists.mp hf with ⟨hne, w, hw₁, hw₂⟩
  rcases w with k | k <;> simp only [Sym2.mem_iff, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, or_false, false_or] at hw₁ hw₂
  · rw [hw₂.symm.trans hw₁] at hne ⊢
    refine lineGraph_adj_iff_exists.mpr ⟨?_, Sum.inr b', by simp, ?_⟩ <;>
      (fin_cases a <;> fin_cases b <;> fin_cases b' <;> first | exact (hne rfl).elim | simp)
  · rw [hw₂.symm.trans hw₁] at hne ⊢
    refine lineGraph_adj_iff_exists.mpr ⟨?_, Sum.inl a', by simp, ?_⟩ <;>
      (fin_cases a <;> fin_cases b <;> fin_cases a' <;> first | exact (hne rfl).elim | simp)

/-- Three colors cannot yield a rich-neighbor edge coloring of $C_4 \cong K_{2,2}$. -/
theorem not_exists_isRichNeighborEdgeColoring_completeBipartiteGraph_fin_two_three :
    ¬ ∃ c : (completeBipartiteGraph (Fin 2) (Fin 2)).EdgeLabeling (Fin 3),
      (completeBipartiteGraph (Fin 2) (Fin 2)).IsRichNeighborEdgeColoring c := by
  rintro ⟨c, hprop, hrich⟩
  let G := completeBipartiteGraph (Fin 2) (Fin 2)
  let e (a b : Fin 2) : G.edgeSet := ⟨s(Sum.inl a, Sum.inr b), by simp [G]⟩
  have hadjL : ∀ a, G.lineGraph.Adj (e a 0) (e a 1) := fun a ↦
    lineGraph_adj_iff_exists.mpr ⟨by simp [e], Sum.inl a, by simp [e], by simp [e]⟩
  have hadjR : ∀ b, G.lineGraph.Adj (e 0 b) (e 1 b) := fun b ↦
    lineGraph_adj_iff_exists.mpr ⟨by simp [e], Sum.inr b, by simp [e], by simp [e]⟩
  have hdiag : ∀ a b, c (e a b) ≠ c (e (1 - a) (1 - b)) := fun a b heq ↦ by
    obtain ⟨f, hf, hfr⟩ := hrich (e a b)
      (by fin_cases b; exacts [⟨e a 1, hadjL a⟩, ⟨e a 0, (hadjL a).symm⟩])
    have hs := congrArg Subtype.val (hfr hf.symm (c4_opp f hf) heq)
    fin_cases a <;> fin_cases b <;> simp [e] at hs
  have h1 := Fin.val_ne_of_ne (hprop (hadjL 0)); have h2 := Fin.val_ne_of_ne (hprop (hadjL 1))
  have h3 := Fin.val_ne_of_ne (hprop (hadjR 0)); have h4 := Fin.val_ne_of_ne (hprop (hadjR 1))
  have h5 : (c (e 0 0)).val ≠ (c (e 1 1)).val := Fin.val_ne_of_ne (hdiag 0 0)
  have h6 : (c (e 0 1)).val ≠ (c (e 1 0)).val := Fin.val_ne_of_ne (hdiag 0 1); omega

private def c4ColorFour : (completeBipartiteGraph (Fin 2) (Fin 2)).EdgeLabeling (Fin 4) :=
  fun e ↦ Sym2.lift ⟨fun x y ↦ match x, y with
    | .inl i, .inr j | .inr j, .inl i => ⟨2 * i.val + j.val, by omega⟩
    | _, _ => 0, fun x y ↦ by cases x <;> cases y <;> rfl⟩ e.val

/-- Rich-neighbor chromatic index of $C_4 \cong K_{2,2}$: $\mathrm{rn}(C_4) = 4 = 2\chi'(C_4)$. -/
theorem richNeighborChromaticIndex_completeBipartiteGraph_fin_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).richNeighborChromaticIndex = 4 := by
  have hinj : Function.Injective c4ColorFour := by
    rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ hcol
    induction s₁ using Sym2.inductionOn with | mk x₁ y₁ =>
    induction s₂ using Sym2.inductionOn with | mk x₂ y₂ =>
    rcases x₁ with i₁ | i₁ <;> rcases y₁ with j₁ | j₁ <;>
      rcases x₂ with i₂ | i₂ <;> rcases y₂ with j₂ | j₂
    all_goals simp at hs₁ hs₂
    all_goals fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp [c4ColorFour] at hcol ⊢
  refine le_antisymm (richNeighborChromaticIndex_le_of_exists
    ⟨c4ColorFour, isRichNeighbor_of_injective hinj⟩) (le_richNeighborChromaticIndex_iff.mpr
      fun n c hc ↦ Classical.byContradiction fun hlt ↦ ?_)
  rw [not_le, show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl, Nat.cast_lt] at hlt
  exact not_exists_isRichNeighborEdgeColoring_completeBipartiteGraph_fin_two_three
    ⟨c.compRight (Fin.castLE (by omega)), hc.comp_of_injective (Fin.castLE_injective (by omega))⟩

end SimpleGraph
