/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.TreePacking
public import PaperLib.Combinatorics.Matroid.BasisExchange

import PaperLib.Combinatorics.Matroid.Intersection

/-!
# Rainbow Spanning Trees, Rainbow Forests, and Suzuki's Criterion

This module develops the theory of rainbow (heterochromatic) subgraphs, rainbow forests, and
rainbow spanning trees on edge-colored multigraphs `(G, c)` (`G : Graph α β`, `c : β → ι`),
constructs the color partition matroid `Graph.colorMatroid G c`, proves the exact min--max
characterizations for rainbow forests of size `k` and rainbow spanning forests on arbitrary finite
multigraphs, and establishes **Suzuki's Rainbow Spanning Tree Theorem** via Edmonds' matroid
intersection theorem (`Matroid.exists_common_indep_ncard_eq_iff`).

## Main declarations

* `Graph.IsRainbow`, `Graph.IsRainbowSpanningForest`, `Graph.IsRainbowSpanningTree`: rainbow
  multigraphs, rainbow spanning forests, and rainbow spanning trees under `c : β → ι`.
* `Graph.exists_isRainbowSpanningTree_of_connected_of_isRainbow`,
  `Graph.exists_isRainbowSpanningTree_of_subsingleton`,
  `Graph.IsBridge.mem_edgeSet_of_isSpanningTree`,
  `Graph.not_exists_isRainbowSpanningTree_of_bridges`,
  `Graph.IsRainbowSpanningTree.encard_vertexSet_sub_one_le_encard_image`,
  `Graph.IsRainbowSpanningTree.ncard_vertexSet_sub_one_le_ncard_image`: connected and
  subsingleton rainbow existence, bridge obstruction, and color-count lower bounds.
* `Graph.Iso.isRainbow_restrict_iff`, `Graph.Iso.isRainbow_iff`,
  `Graph.Iso.isSpanningTree_restrict_iff`, `Graph.Iso.exists_isRainbowSpanningTree_iff`:
  multigraph isomorphism invariance of rainbow subgraphs and rainbow spanning trees.
* `Graph.colorMatroid`, `Graph.colorMatroid_eRk_eq`, `Graph.colorMatroid_rk_eq`,
  `Graph.colorMatroid_isBase_iff`, `Graph.colorMatroid_isCircuit_iff`: unit-capacity color
  partition matroid on `E(G)` and its unconditional rank, base, and circuit characterizations.
* `Graph.exists_rainbow_isForest_ncard_eq_iff_common_indep`,
  `Graph.exists_isRainbowSpanningForest_iff_common_indep`,
  `Graph.exists_isRainbowSpanningTree_iff_common_indep`: common-independence dictionary with
  `G.cycleMatroid` and `G.colorMatroid c`.
* `Graph.tfae_exists_rainbow_isForest_ncard_eq`,
  `Graph.exists_isGreatest_rainbow_isForest_isLeast_isVertexPartition`,
  `Graph.tfae_exists_isRainbowSpanningForest`: min--max characterization and attainment for
  maximum rainbow forests and rainbow spanning forests.
* `Graph.tfae_exists_isRainbowSpanningTree`,
  `Graph.exists_isRainbowSpanningTree_iff_isVertexPartition`,
  `Graph.exists_isRainbowSpanningTree_iff_isVertexPartition_fin`,
  `Graph.exists_isRainbowSpanningTree_iff_deleteEdges_color`,
  `Graph.exists_isRainbowSpanningTree_iff_deleteEdges_finset`,
  `Graph.exists_isRainbowSpanningTree_iff_restrict_color`,
  `Graph.Connected.exists_isRainbowSpanningTree_iff_deleteEdges_finset`,
  `Graph.exists_isRainbowSpanningTree_iff_deleteEdges_finset_card_add_two_le`,
  `Graph.exists_isRainbowSpanningTree_iff_restrict_finset`,
  `Graph.exists_isRainbowSpanningTree_iff_restrict_fintype`,
  `Graph.exists_isRainbowSpanningTree_and_image_subset_iff_restrict`,
  `Graph.exists_isRainbowSpanningTree_and_image_subset_iff_restrict_finset`: Suzuki's
  criterion in vertex-partition, indexed-partition, deleted-color, kept-color, edge-restriction,
  bounded-`Finset`, finite-palette, and restricted-palette forms.
* `Graph.componentCount_eq_of_reachable_iff`,
  `Graph.reachable_deleteEdges_iff_of_monochromatic_reachable`,
  `Graph.componentCount_deleteEdges_eq_of_monochromatic_reachable`,
  `Graph.exists_isRainbowSpanningTree_iff_of_monochromatic_reachable`: general
  monochromatic-component invariance across arbitrary edge types and color images.
* `Graph.exists_isRainbowSpanningTree_and_not_isRainbow`,
  `Graph.triangleGraph_non_rainbow_has_rainbowSpanningTree`,
  `Graph.kFour_singleColorDelete_connected_no_rainbowSpanningTree`,
  `Graph.pathThree_sameColorBridges_no_rainbowSpanningTree`,
  `Graph.not_exists_isRainbowSpanningTree_bot`: non-vacuity and hypothesis-sharpness witnesses.

## References

* Karolína Hylasová, Tomáš Kaiser, *Hypertree shrinking avoiding low degree vertices*,
  arXiv:2405.02049 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set Function Matroid
open scoped Graph Matroid

universe u v w

namespace Graph

/-! ### Rainbow Multigraphs, Spanning Trees, and Elementary Obstructions -/

section RainbowDefinitions

variable {α : Type u} {β : Type v} {ι : Type w} {ι' : Type*}
  {G H F T : Graph α β} {c : β → ι}

/-- A multigraph `G` is *rainbow* under an edge coloring `c : β → ι` if `c` is injective on `E(G)`,
so distinct edges of `G` receive distinct colors. -/
@[expose]
def IsRainbow (G : Graph α β) (c : β → ι) : Prop :=
  Set.InjOn c E(G)

/-- Unfolding characterization of `Graph.IsRainbow`. -/
theorem isRainbow_def (G : Graph α β) (c : β → ι) : G.IsRainbow c ↔ Set.InjOn c E(G) :=
  Iff.rfl

/-- Extract injectivity on `E(G)` from `G.IsRainbow c`. -/
theorem IsRainbow.injOn (h : G.IsRainbow c) : Set.InjOn c E(G) := h

/-- Two edges of a rainbow multigraph sharing the same color are equal. -/
theorem IsRainbow.eq_of_mem (h : G.IsRainbow c) {e₁ e₂ : β} (he₁ : e₁ ∈ E(G)) (he₂ : e₂ ∈ E(G))
    (hc : c e₁ = c e₂) : e₁ = e₂ :=
  h he₁ he₂ hc

/-- Being rainbow is anti-monotone under subgraph inclusion. -/
theorem IsRainbow.anti (hHG : H ≤ G) (hG : G.IsRainbow c) : H.IsRainbow c :=
  hG.mono hHG.edgeSet_mono

/-- The empty multigraph `⊥` is rainbow under every edge coloring. -/
theorem isRainbow_bot (c : β → ι) : (⊥ : Graph α β).IsRainbow c := by simp [isRainbow_def]

/-- Every edgeless multigraph `Graph.noEdge V β` is rainbow under every edge coloring. -/
theorem isRainbow_noEdge (V : Set α) (c : β → ι) : (Graph.noEdge V β).IsRainbow c := by
  simp [isRainbow_def]

/-- Restriction `G.restrict F` is rainbow under `c` if and only if `c` is injective on
`E(G) ∩ F`. -/
theorem isRainbow_restrict_iff (G : Graph α β) (c : β → ι) (F : Set β) :
    (G.restrict F).IsRainbow c ↔ Set.InjOn c (E(G) ∩ F) := by simp [isRainbow_def]

/-- For `F ⊆ E(G)`, `G.restrict F` is rainbow under `c` if and only if `c` is injective on `F`. -/
theorem isRainbow_restrict_of_subset {F : Set β} (hF : F ⊆ E(G)) :
    (G.restrict F).IsRainbow c ↔ Set.InjOn c F := by
  rw [isRainbow_restrict_iff, inter_eq_self_of_subset_right hF]

/-- Deleting edges preserves the rainbow property. -/
theorem isRainbow_deleteEdges_of_isRainbow (hG : G.IsRainbow c) (F : Set β) :
    (G.deleteEdges F).IsRainbow c := hG.anti deleteEdges_le

/-- Post-composing `c` with an injective color map preserves and reflects `IsRainbow`. -/
theorem isRainbow_comp_iff_of_injective {f : ι → ι'} (hf : Injective f) :
    G.IsRainbow (f ∘ c) ↔ G.IsRainbow c := by
  refine ⟨fun h e₁ he₁ e₂ he₂ hc ↦ h he₁ he₂ (congrArg f hc),
    fun h e₁ he₁ e₂ he₂ hc ↦ h he₁ he₂ (hf hc)⟩

/-- Post-composing `c` with an injective color map preserves `IsRainbow`. -/
theorem IsRainbow.comp_of_injective (hG : G.IsRainbow c) {f : ι → ι'} (hf : Injective f) :
    G.IsRainbow (f ∘ c) := (isRainbow_comp_iff_of_injective hf).mpr hG

/-- The color image `(c '' E(G)).ncard` of a rainbow multigraph equals `E(G).ncard`. -/
theorem IsRainbow.ncard_image_edgeSet (hG : G.IsRainbow c) :
    (c '' E(G)).ncard = E(G).ncard := hG.ncard_image

/-- A subgraph `F` is a *rainbow spanning forest* of `(G, c)` if `F` is a spanning forest of `G`
and `F` is rainbow under `c`. -/
@[expose]
def IsRainbowSpanningForest (F G : Graph α β) (c : β → ι) : Prop :=
  F.IsSpanningForest G ∧ F.IsRainbow c

/-- Unfolding characterization of `Graph.IsRainbowSpanningForest`. -/
theorem isRainbowSpanningForest_def (F G : Graph α β) (c : β → ι) :
    F.IsRainbowSpanningForest G c ↔ F.IsSpanningForest G ∧ F.IsRainbow c :=
  Iff.rfl

/-- A rainbow spanning forest is a spanning forest. -/
theorem IsRainbowSpanningForest.isSpanningForest (h : F.IsRainbowSpanningForest G c) :
    F.IsSpanningForest G := h.1

/-- A rainbow spanning forest is rainbow under `c`. -/
theorem IsRainbowSpanningForest.isRainbow (h : F.IsRainbowSpanningForest G c) : F.IsRainbow c := h.2

/-- A rainbow spanning forest is a subgraph of `G`. -/
theorem IsRainbowSpanningForest.le (h : F.IsRainbowSpanningForest G c) : F ≤ G := h.1.le

/-- A rainbow spanning forest is a spanning subgraph of `G`. -/
theorem IsRainbowSpanningForest.isSpanningSubgraph (h : F.IsRainbowSpanningForest G c) : F ≤s G :=
  h.1.isSpanningSubgraph

/-- A rainbow spanning forest is a forest. -/
theorem IsRainbowSpanningForest.isForest (h : F.IsRainbowSpanningForest G c) : F.IsForest :=
  h.1.isForest

/-- A rainbow spanning forest has the same vertex set as `G`. -/
theorem IsRainbowSpanningForest.vertexSet_eq (h : F.IsRainbowSpanningForest G c) : V(F) = V(G) :=
  h.1.vertexSet_eq

/-- A subgraph `T` is a *rainbow spanning tree* of `(G, c)` if `T` is a spanning tree of `G`
and `T` is rainbow under `c`. -/
@[expose]
def IsRainbowSpanningTree (T G : Graph α β) (c : β → ι) : Prop :=
  T.IsSpanningTree G ∧ T.IsRainbow c

/-- Unfolding characterization of `Graph.IsRainbowSpanningTree`. -/
theorem isRainbowSpanningTree_def (T G : Graph α β) (c : β → ι) :
    T.IsRainbowSpanningTree G c ↔ T.IsSpanningTree G ∧ T.IsRainbow c := Iff.rfl

/-- A rainbow spanning tree is a spanning tree. -/
theorem IsRainbowSpanningTree.isSpanningTree (h : T.IsRainbowSpanningTree G c) :
    T.IsSpanningTree G := h.1

/-- A rainbow spanning tree is rainbow under `c`. -/
theorem IsRainbowSpanningTree.isRainbow (h : T.IsRainbowSpanningTree G c) : T.IsRainbow c := h.2

/-- A rainbow spanning tree is a subgraph of `G`. -/
theorem IsRainbowSpanningTree.le (h : T.IsRainbowSpanningTree G c) : T ≤ G := h.1.le

/-- A rainbow spanning tree is a spanning subgraph of `G`. -/
theorem IsRainbowSpanningTree.isSpanningSubgraph (h : T.IsRainbowSpanningTree G c) : T ≤s G :=
  h.1.isSpanningSubgraph

/-- A rainbow spanning tree is a tree. -/
theorem IsRainbowSpanningTree.isTree (h : T.IsRainbowSpanningTree G c) : T.IsTree := h.1.isTree

/-- Any multigraph admitting a rainbow spanning tree is connected. -/
theorem IsRainbowSpanningTree.connected (h : T.IsRainbowSpanningTree G c) : G.Connected :=
  h.1.connected

/-- A rainbow spanning tree has the same vertex set as `G`. -/
theorem IsRainbowSpanningTree.vertexSet_eq (h : T.IsRainbowSpanningTree G c) : V(T) = V(G) :=
  h.1.vertexSet_eq

/-- Every rainbow spanning tree is a rainbow spanning forest. -/
theorem IsRainbowSpanningTree.isRainbowSpanningForest (h : T.IsRainbowSpanningTree G c) :
    T.IsRainbowSpanningForest G c := ⟨h.1.isSpanningForest, h.2⟩

/-- `T` is a rainbow spanning tree of `(G, c)` if and only if `T` is a rainbow spanning forest of
`(G, c)` and `G` is connected. -/
theorem isRainbowSpanningTree_iff_isRainbowSpanningForest_and_connected :
    T.IsRainbowSpanningTree G c ↔ T.IsRainbowSpanningForest G c ∧ G.Connected := by
  rw [isRainbowSpanningTree_def, isRainbowSpanningForest_def,
    isSpanningTree_iff_isSpanningForest_and_connected]
  tauto

/-- Every connected rainbow multigraph (without finiteness hypotheses) admits a rainbow spanning
tree. -/
theorem exists_isRainbowSpanningTree_of_connected_of_isRainbow (hG : G.Connected)
    (hR : G.IsRainbow c) : ∃ T : Graph α β, T.IsRainbowSpanningTree G c := by
  obtain ⟨T, hT⟩ := hG.exists_isSpanningTree
  exact ⟨T, hT, hR.anti hT.le⟩

/-- Every multigraph on a nonempty subsingleton vertex set admits a rainbow spanning tree. -/
theorem exists_isRainbowSpanningTree_of_subsingleton (hV : V(G).Nonempty)
    (hsub : V(G).Subsingleton) (c : β → ι) : ∃ T : Graph α β, T.IsRainbowSpanningTree G c := by
  obtain ⟨v, hv⟩ := hV
  have hVeq : V(G) = {v} := Set.eq_singleton_iff_unique_mem.mpr ⟨hv, fun w hw ↦ hsub hw hv⟩
  refine ⟨G.restrict ∅, (isSpanningTree_def _ _).mpr ⟨G.restrict_isSpanningSubgraph ∅, ?_⟩, ?_⟩
  · rw [show G.restrict (∅ : Set β) = Graph.noEdge {v} β from
      Graph.ext (by simp [hVeq]) fun _ _ _ ↦ by simp]
    exact isTree_noEdge_singleton v
  · rw [isRainbow_restrict_iff, inter_empty]; exact injOn_empty c

private theorem restrict_edgeSet_eq_self_of_isSpanningSubgraph {H G : Graph α β} (hHG : H ≤s G) :
    G.restrict E(H) = H :=
  (Compatible.of_le_le restrict_le hHG.le).ext hHG.vertexSet_eq.symm
    (by rw [edgeSet_restrict, inter_eq_right.mpr hHG.le.edgeSet_mono])

/-- Every bridge `e` of `G` belongs to the edge set of every spanning tree `T` of `G`
(without finiteness hypotheses). -/
theorem IsBridge.mem_edgeSet_of_isSpanningTree {e : β} (he : G.IsBridge e)
    (hT : T.IsSpanningTree G) : e ∈ E(T) := by
  have hcol : G.cycleMatroid.IsColoop e := G.cycleMatroid_isColoop_iff.mpr he
  have hbase : G.cycleMatroid.IsBase E(T) := by
    rw [hT.connected.cycleMatroid_isBase_iff,
      restrict_edgeSet_eq_self_of_isSpanningSubgraph hT.isSpanningSubgraph]
    exact ⟨hT.le.edgeSet_mono, hT⟩
  exact hcol.mem_of_isBase hbase

/-- **Bridge Obstruction**: if `G` possesses two distinct bridges `e₁ ≠ e₂` of the same color,
then `(G, c)` admits no rainbow spanning tree (without finiteness hypotheses). -/
theorem not_exists_isRainbowSpanningTree_of_bridges {e₁ e₂ : β} (hne : e₁ ≠ e₂)
    (hb₁ : G.IsBridge e₁) (hb₂ : G.IsBridge e₂) (hc : c e₁ = c e₂) :
    ¬ ∃ T : Graph α β, T.IsRainbowSpanningTree G c := by
  rintro ⟨T, hT, hR⟩
  exact hne (hR.eq_of_mem (hb₁.mem_edgeSet_of_isSpanningTree hT)
    (hb₂.mem_edgeSet_of_isSpanningTree hT) hc)

/-- Unconditional extended color-count lower bound: if `V(G)` is finite and `T` is a rainbow
spanning tree of `(G, c)`, then `V(G).ncard - 1 ≤ (c '' E(G)).encard`. -/
theorem IsRainbowSpanningTree.encard_vertexSet_sub_one_le_encard_image [Finite V(G)]
    (hT : T.IsRainbowSpanningTree G c) :
    ((V(G).ncard - 1 : ℕ) : ℕ∞) ≤ (c '' E(G)).encard := by
  have hV : Finite V(T) := by rw [hT.vertexSet_eq]; infer_instance
  have hE : Finite E(T) := hT.isTree.finite_edgeSet.to_subtype
  have hcard : V(G).ncard = E(T).ncard + 1 := by
    rw [← hT.vertexSet_eq]; exact hT.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
  have hET : ((V(G).ncard - 1 : ℕ) : ℕ∞) = E(T).encard := by
    rw [show V(G).ncard - 1 = E(T).ncard by omega, hT.isTree.finite_edgeSet.cast_ncard_eq]
  rw [hET, ← hT.isRainbow.injOn.encard_image]
  exact encard_le_encard (image_mono hT.le.edgeSet_mono)

/-- Natural-number color-count lower bound: if `V(G)` is finite, `(c '' E(G)).Finite` (in
particular whenever `E(G)` or `ι` is finite), and `T` is a rainbow spanning tree of `(G, c)`,
then `V(G).ncard - 1 ≤ (c '' E(G)).ncard`. -/
theorem IsRainbowSpanningTree.ncard_vertexSet_sub_one_le_ncard_image [Finite V(G)]
    (hfin : (c '' E(G)).Finite) (hT : T.IsRainbowSpanningTree G c) :
    V(G).ncard - 1 ≤ (c '' E(G)).ncard := by
  rw [← Nat.cast_le (α := ℕ∞), hfin.cast_ncard_eq]
  exact hT.encard_vertexSet_sub_one_le_encard_image

end RainbowDefinitions

/-! ### Multigraph Isomorphism Invariance -/

section RainbowIsomorphism

variable {α : Type u} {β : Type v} {ι : Type w}

private lemma iso_injOn_mapEdgeSet {α₁ β₁ α₂ β₂ : Type*} {G₁ : Graph α₁ β₁}
    {G₂ : Graph α₂ β₂} (g : Iso G₁ G₂) {c₁ : β₁ → ι} {c₂ : β₂ → ι}
    (hc : ∀ e : E(G₁), c₂ (g.edgeEquiv e).val = c₁ e.val) {S : Set β₁}
    (hinj : S.InjOn c₁) : (g.mapEdgeSet S).InjOn c₂ := by
  intro x₁ hx₁ x₂ hx₂ hceq
  have he₁ := g.mapEdgeSet_subset_edgeSet S hx₁
  have he₂ := g.mapEdgeSet_subset_edgeSet S hx₂
  have h₁ := (g.mem_mapEdgeSet_iff S ⟨x₁, he₁⟩).mp hx₁
  have h₂ := (g.mem_mapEdgeSet_iff S ⟨x₂, he₂⟩).mp hx₂
  have hc₁ := hc (g.edgeEquiv.symm ⟨x₁, he₁⟩)
  have hc₂ := hc (g.edgeEquiv.symm ⟨x₂, he₂⟩)
  simp only [Equiv.apply_symm_apply] at hc₁ hc₂
  exact congrArg Subtype.val (g.edgeEquiv.symm.injective
    (Subtype.ext (hinj h₁ h₂ (hc₁.symm.trans (hceq.trans hc₂)))))

/-- Multigraph isomorphisms preserve and reflect rainbow edge restrictions when edge colors match
across `f.edgeEquiv`. -/
theorem Iso.isRainbow_restrict_iff {α' : Type*} {β' : Type*} {G : Graph α β} {H : Graph α' β'}
    (f : Iso G H) {cG : β → ι} {cH : β' → ι}
    (hc : ∀ e : E(G), cH (f.edgeEquiv e).val = cG e.val) {S : Set β} (hSE : S ⊆ E(G)) :
    (G.restrict S).IsRainbow cG ↔ (H.restrict (f.mapEdgeSet S)).IsRainbow cH := by
  rw [isRainbow_restrict_of_subset hSE,
    isRainbow_restrict_of_subset (f.mapEdgeSet_subset_edgeSet S)]
  refine ⟨iso_injOn_mapEdgeSet f hc, fun hinj ↦ ?_⟩
  have hc' : ∀ e : E(H), cG (f.symm.edgeEquiv e).val = cH e.val := fun e ↦ by
    have h := hc (f.symm.edgeEquiv e)
    simp only [f.symm_edgeEquiv, Equiv.apply_symm_apply] at h ⊢
    exact h.symm
  simpa [f.symm_mapEdgeSet_mapEdgeSet hSE] using iso_injOn_mapEdgeSet f.symm hc' hinj

/-- Multigraph isomorphisms preserve and reflect `Graph.IsRainbow` when edge colors match across
`f.edgeEquiv`. -/
theorem Iso.isRainbow_iff {α' : Type*} {β' : Type*} {G : Graph α β} {H : Graph α' β'}
    (f : Iso G H) {cG : β → ι} {cH : β' → ι}
    (hc : ∀ e : E(G), cH (f.edgeEquiv e).val = cG e.val) : G.IsRainbow cG ↔ H.IsRainbow cH := by
  have hmap : f.mapEdgeSet E(G) = E(H) := subset_antisymm (f.mapEdgeSet_subset_edgeSet E(G))
    fun e he ↦ (f.mem_mapEdgeSet_iff E(G) ⟨e, he⟩).mpr (f.edgeEquiv.symm ⟨e, he⟩).property
  have hG : G.restrict E(G) = G := Graph.ext rfl fun _ _ _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h.edge_mem, h⟩⟩
  have hH : H.restrict E(H) = H := Graph.ext rfl fun _ _ _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h.edge_mem, h⟩⟩
  have hres := f.isRainbow_restrict_iff hc Subset.rfl
  rwa [hG, hmap, hH] at hres

/-- Multigraph isomorphisms transport spanning tree restrictions `G.restrict T` to
`H.restrict (f.mapEdgeSet T)`. -/
theorem Iso.isSpanningTree_restrict_iff {α' : Type*} {β' : Type*} {G : Graph α β}
    {H : Graph α' β'} (f : Iso G H) {T : Set β} (hTE : T ⊆ E(G)) :
    (G.restrict T).IsSpanningTree G ↔ (H.restrict (f.mapEdgeSet T)).IsSpanningTree H := by
  have hleG := G.restrict_isSpanningSubgraph T
  have hleH := H.restrict_isSpanningSubgraph (f.mapEdgeSet T)
  have hVG : V(G.restrict T) = V(G) := hleG.vertexSet_eq
  have hVH : V(H.restrict (f.mapEdgeSet T)) = V(H) := hleH.vertexSet_eq
  have hET : E(G.restrict T) = T := by rw [edgeSet_restrict, inter_eq_right.mpr hTE]
  have hEmap : E(H.restrict (f.mapEdgeSet T)) = f.mapEdgeSet T := by
    rw [edgeSet_restrict, inter_eq_right.mpr (f.mapEdgeSet_subset_edgeSet T)]
  let f_res : Iso (G.restrict T) (H.restrict (f.mapEdgeSet T)) :=
    { vertexEquiv :=
        { toFun := fun v ↦ ⟨(f.vertexEquiv ⟨v.val, by rw [← hVG]; exact v.property⟩).val,
            by rw [hVH]; exact (f.vertexEquiv _).property⟩
          invFun := fun v ↦ ⟨(f.vertexEquiv.symm ⟨v.val, by rw [← hVH]; exact v.property⟩).val,
            by rw [hVG]; exact (f.vertexEquiv.symm _).property⟩
          left_inv := fun _ ↦ Subtype.ext (by simp)
          right_inv := fun _ ↦ Subtype.ext (by simp) }
      edgeEquiv :=
        { toFun := fun e ↦
            have heT : e.val ∈ T := (Set.ext_iff.mp hET e.val).mp e.property
            ⟨(f.edgeEquiv ⟨e.val, hTE heT⟩).val, (Set.ext_iff.mp hEmap _).mpr
              ((f.mem_mapEdgeSet_iff T _).mpr (by simpa using heT))⟩
          invFun := fun e ↦
            have heMap : e.val ∈ f.mapEdgeSet T := (Set.ext_iff.mp hEmap e.val).mp e.property
            ⟨(f.edgeEquiv.symm ⟨e.val, f.mapEdgeSet_subset_edgeSet T heMap⟩).val,
              (Set.ext_iff.mp hET _).mpr ((f.mem_mapEdgeSet_iff T _).mp heMap)⟩
          left_inv := fun _ ↦ Subtype.ext (by simp)
          right_inv := fun _ ↦ Subtype.ext (by simp) }
      map_isLink_iff := fun e u v ↦ by
        have heT : e.val ∈ T := (Set.ext_iff.mp hET e.val).mp e.property
        have hm := f.map_isLink_iff ⟨e.val, hTE heT⟩
          ⟨u.val, by rw [← hVG]; exact u.property⟩ ⟨v.val, by rw [← hVG]; exact v.property⟩
        simp only [restrict_isLink]
        exact ⟨fun ⟨_, h⟩ ↦ ⟨heT, hm.mp h⟩,
          fun ⟨_, h⟩ ↦ ⟨(f.mem_mapEdgeSet_iff T _).mpr (by simpa using heT), hm.mpr h⟩⟩ }
  rw [isSpanningTree_def, isSpanningTree_def, and_iff_right hleG, and_iff_right hleH]
  exact f_res.isTree_iff

private lemma iso_exists_isRainbowSpanningTree_mp {α₁ β₁ α₂ β₂ ι' : Type*}
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (g : Iso G₁ G₂) {c₁ : β₁ → ι'} {c₂ : β₂ → ι'}
    (hc : ∀ e : E(G₁), c₂ (g.edgeEquiv e).val = c₁ e.val)
    (h : ∃ T : Graph α₁ β₁, T.IsRainbowSpanningTree G₁ c₁) :
    ∃ T' : Graph α₂ β₂, T'.IsRainbowSpanningTree G₂ c₂ := by
  obtain ⟨T, hST, hR⟩ := h
  have hres := restrict_edgeSet_eq_self_of_isSpanningSubgraph hST.isSpanningSubgraph
  exact ⟨_, (g.isSpanningTree_restrict_iff hST.le.edgeSet_mono).mp (by rwa [hres]),
    (g.isRainbow_restrict_iff hc hST.le.edgeSet_mono).mp (by rwa [hres])⟩

/-- Multigraph isomorphisms preserve and reflect rainbow spanning tree existence when edge colors
match across `f.edgeEquiv`. -/
theorem Iso.exists_isRainbowSpanningTree_iff {α' : Type*} {β' : Type*} {G : Graph α β}
    {H : Graph α' β'} (f : Iso G H) {cG : β → ι} {cH : β' → ι}
    (hc : ∀ e : E(G), cH (f.edgeEquiv e).val = cG e.val) :
    (∃ T : Graph α β, T.IsRainbowSpanningTree G cG) ↔
      (∃ T' : Graph α' β', T'.IsRainbowSpanningTree H cH) := by
  refine ⟨iso_exists_isRainbowSpanningTree_mp f hc,
    iso_exists_isRainbowSpanningTree_mp f.symm fun e ↦ ?_⟩
  have h := hc (f.symm.edgeEquiv e)
  simp only [f.symm_edgeEquiv, Equiv.apply_symm_apply] at h ⊢
  exact h.symm

end RainbowIsomorphism

/-! ### The Color Partition Matroid and Common-Independence Dictionary -/

section ColorMatroid

variable {α : Type u} {β : Type v} {ι : Type w} {G : Graph α β} {c : β → ι} {I B C X : Set β}

/-- The color fibers `c ⁻¹' {i}` of an edge coloring `c : β → ι` are pairwise disjoint. -/
theorem pairwise_disjoint_preimage_singleton (c : β → ι) :
    Pairwise (Disjoint on fun i : ι ↦ c ⁻¹' {i}) := fun _ _ hij ↦
  Set.disjoint_left.mpr fun _ hxi hxj ↦ hij ((mem_singleton_iff.mp hxi).symm.trans hxj)

/-- The **color partition matroid** `G.colorMatroid c` on ground set `E(G)` induced by an edge
coloring `c : β → ι`: the unit-capacity partition matroid along the pairwise disjoint color
fibers `c ⁻¹' {i}`. -/
@[expose]
def colorMatroid (G : Graph α β) (c : β → ι) : Matroid β :=
  Matroid.partitionMatroid E(G) (fun i ↦ c ⁻¹' {i}) (fun _ ↦ 1)
    (pairwise_disjoint_preimage_singleton c)

/-- Unfolding characterization of `Graph.colorMatroid`. -/
theorem colorMatroid_def (G : Graph α β) (c : β → ι) :
    G.colorMatroid c = Matroid.partitionMatroid E(G) (fun i ↦ c ⁻¹' {i}) (fun _ ↦ 1)
      (pairwise_disjoint_preimage_singleton c) := rfl

/-- The ground set of `G.colorMatroid c` is `E(G)`. -/
@[simp, grind =]
theorem colorMatroid_ground (G : Graph α β) (c : β → ι) : (G.colorMatroid c).E = E(G) := rfl

private lemma iUnion_preimage_singleton_eq_univ (c : β → ι) :
    (⋃ i : ι, c ⁻¹' {i}) = Set.univ := by
  ext e; simp

/-- A subset `I` is independent in `G.colorMatroid c` if and only if `I ⊆ E(G)` and `c` is
injective on `I`. -/
@[simp, grind =]
theorem colorMatroid_indep_iff :
    (G.colorMatroid c).Indep I ↔ I ⊆ E(G) ∧ Set.InjOn c I := by
  rw [colorMatroid, partitionMatroid_indep_iff_of_subset
    (by rw [iUnion_preimage_singleton_eq_univ]; exact subset_univ _)]
  refine and_congr_right fun _ ↦ ⟨fun h e₁ he₁ e₂ he₂ hc ↦ ?_, fun h i ↦ ?_⟩
  · have h1 : (I ∩ c ⁻¹' {c e₁}).encard ≤ 1 := by simpa using h (c e₁)
    exact encard_le_one_iff.mp h1 e₁ e₂ ⟨he₁, rfl⟩ ⟨he₂, hc.symm⟩
  · rw [Nat.cast_one, encard_le_one_iff]
    rintro e₁ e₂ ⟨he₁I, hc₁⟩ ⟨he₂I, hc₂⟩
    exact h he₁I he₂I ((mem_singleton_iff.mp hc₁).trans (mem_singleton_iff.mp hc₂).symm)

/-- Independence in `G.colorMatroid c` expressed via rainbow edge restrictions. -/
theorem colorMatroid_indep_iff_isRainbow :
    (G.colorMatroid c).Indep I ↔ I ⊆ E(G) ∧ (G.restrict I).IsRainbow c := by
  rw [colorMatroid_indep_iff]
  exact ⟨fun ⟨hIE, hinj⟩ ↦ ⟨hIE, (isRainbow_restrict_of_subset hIE).mpr hinj⟩,
    fun ⟨hIE, hR⟩ ↦ ⟨hIE, (isRainbow_restrict_of_subset hIE).mp hR⟩⟩

/-- For every multigraph `G` and coloring `c`, `G.colorMatroid c` is finitary. -/
instance instFinitaryColorMatroid (G : Graph α β) (c : β → ι) :
    (G.colorMatroid c).Finitary := by
  rw [colorMatroid]; infer_instance

/-- Whenever `E(G)` is finite, `G.colorMatroid c` is a finite matroid. -/
instance instFiniteColorMatroid (G : Graph α β) (c : β → ι) [Finite E(G)] :
    (G.colorMatroid c).Finite :=
  ⟨Set.toFinite E(G)⟩

/-- Unconditional extended subset-rank formula for `G.colorMatroid c`:
`(G.colorMatroid c).eRk X = (c '' (X ∩ E(G))).encard`. -/
@[simp]
theorem colorMatroid_eRk_eq (G : Graph α β) (c : β → ι) (X : Set β) :
    (G.colorMatroid c).eRk X = (c '' (X ∩ E(G))).encard := by
  let Y : Set β := X ∩ E(G)
  rw [← (G.colorMatroid c).eRk_inter_ground X, colorMatroid_ground]
  change (G.colorMatroid c).eRk Y = (c '' Y).encard
  obtain ⟨J, hJ⟩ := (G.colorMatroid c).exists_isBasis Y
  obtain ⟨hJE, hJinj⟩ := colorMatroid_indep_iff.mp hJ.indep
  have himg : c '' J = c '' Y := by
    refine subset_antisymm (image_mono hJ.subset) ?_
    rintro _ ⟨y, hyY, rfl⟩
    by_cases hyJ : y ∈ J
    · exact ⟨y, hyJ, rfl⟩
    · have hnot : ¬ (G.colorMatroid c).Indep (insert y J) := fun hind ↦
        hyJ (hJ.mem_of_insert_indep hyY hind)
      rw [colorMatroid_indep_iff, and_iff_right (insert_subset hyY.2 hJE)] at hnot
      by_contra hnot_img
      apply hnot
      rintro a ha b hb hab
      rcases mem_insert_iff.mp ha with rfl | haJ <;> rcases mem_insert_iff.mp hb with rfl | hbJ
      · rfl
      · exact (hnot_img ⟨b, hbJ, hab.symm⟩).elim
      · exact (hnot_img ⟨a, haJ, hab⟩).elim
      · exact hJinj haJ hbJ hab
  rw [← hJ.encard_eq_eRk, ← hJinj.encard_image, himg]

/-- Unconditional natural-number subset-rank formula for `G.colorMatroid c`:
`(G.colorMatroid c).rk X = (c '' (X ∩ E(G))).ncard`. -/
@[simp]
theorem colorMatroid_rk_eq (G : Graph α β) (c : β → ι) (X : Set β) :
    (G.colorMatroid c).rk X = (c '' (X ∩ E(G))).ncard := by
  rw [Matroid.rk_def, colorMatroid_eRk_eq, Set.ncard_def]

/-- Unconditional extended global rank of `G.colorMatroid c`. -/
theorem colorMatroid_eRank_eq (G : Graph α β) (c : β → ι) :
    (G.colorMatroid c).eRank = (c '' E(G)).encard := by
  rw [Matroid.eRank_def, colorMatroid_ground, colorMatroid_eRk_eq, inter_self]

/-- Unconditional natural-number global rank of `G.colorMatroid c`. -/
theorem colorMatroid_rank_eq (G : Graph α β) (c : β → ι) :
    (G.colorMatroid c).rank = (c '' E(G)).ncard := by
  rw [Matroid.rank_def, colorMatroid_eRank_eq, Set.ncard_def]

/-- Base characterization of `G.colorMatroid c`: `B` is a base if and only if `B ⊆ E(G)`,
`Set.InjOn c B`, and `c '' B = c '' E(G)`. -/
theorem colorMatroid_isBase_iff :
    (G.colorMatroid c).IsBase B ↔ B ⊆ E(G) ∧ Set.InjOn c B ∧ c '' B = c '' E(G) := by
  rw [isBase_iff_maximal_indep, maximal_iff]
  simp only [colorMatroid_indep_iff]
  refine ⟨fun ⟨⟨hBE, hBinj⟩, hmax⟩ ↦ ⟨hBE, hBinj, subset_antisymm (image_mono hBE) ?_⟩,
    fun ⟨hBE, hBinj, himg⟩ ↦ ⟨⟨hBE, hBinj⟩, fun I ⟨hIE, hIinj⟩ hBI ↦ ?_⟩⟩
  · rintro _ ⟨e, heE, rfl⟩
    by_cases heB : e ∈ B
    · exact ⟨e, heB, rfl⟩
    · by_contra hnot
      have hins : Set.InjOn c (insert e B) := by
        rintro a ha b hb hab
        rcases mem_insert_iff.mp ha with rfl | haB <;> rcases mem_insert_iff.mp hb with rfl | hbB
        · rfl
        · exact (hnot ⟨b, hbB, hab.symm⟩).elim
        · exact (hnot ⟨a, haB, hab⟩).elim
        · exact hBinj haB hbB hab
      have heq := hmax ⟨insert_subset heE hBE, hins⟩ (subset_insert e B)
      exact heB (heq ▸ mem_insert e B)
  · refine subset_antisymm hBI fun e heI ↦ ?_
    have hce : c e ∈ c '' B := himg.symm ▸ ⟨e, hIE heI, rfl⟩
    obtain ⟨b, hbB, hcb⟩ := hce
    exact (hIinj (hBI hbB) heI hcb) ▸ hbB

/-- Circuit characterization of `G.colorMatroid c`: circuits are precisely monochromatic pairs of
distinct edges `{e₁, e₂} ⊆ E(G)`. -/
theorem colorMatroid_isCircuit_iff :
    (G.colorMatroid c).IsCircuit C ↔
      ∃ e₁ ∈ E(G), ∃ e₂ ∈ E(G), e₁ ≠ e₂ ∧ c e₁ = c e₂ ∧ C = {e₁, e₂} := by
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, colorMatroid_ground]
  simp only [colorMatroid_indep_iff]
  refine ⟨fun ⟨⟨hnot, hCE⟩, hsdiff⟩ ↦ ?_, ?_⟩
  · have hnot_inj : ¬ Set.InjOn c C := fun hinj ↦ hnot ⟨hCE, hinj⟩
    simp only [Set.InjOn, not_forall] at hnot_inj
    obtain ⟨e₁, he₁C, e₂, he₂C, hc, hne⟩ := hnot_inj
    refine ⟨e₁, hCE he₁C, e₂, hCE he₂C, hne, hc, subset_antisymm (fun e heC ↦ ?_)
      (insert_subset he₁C (singleton_subset_iff.mpr he₂C))⟩
    by_contra hnot2
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot2
    have hsub : Set.InjOn c (C \ {e}) := (hsdiff e heC).2
    exact hne (hsub ⟨he₁C, fun he1 ↦ hnot2.1 he1.symm⟩ ⟨he₂C, fun he2 ↦ hnot2.2 he2.symm⟩ hc)
  · rintro ⟨e₁, he₁E, e₂, he₂E, hne, hc, rfl⟩
    have hCE : ({e₁, e₂} : Set β) ⊆ E(G) := insert_subset he₁E (singleton_subset_iff.mpr he₂E)
    refine ⟨⟨fun ⟨_, hinj⟩ ↦ hne (hinj (mem_insert e₁ {e₂}) (mem_insert_of_mem e₁ rfl) hc), hCE⟩,
      fun f hf ↦ ?_⟩
    refine ⟨sdiff_subset.trans hCE, ?_⟩
    rcases mem_insert_iff.mp hf with rfl | hf₂
    · rw [insert_sdiff_self_of_notMem (by simpa using hne)]
      exact injOn_singleton c e₂
    · rw [mem_singleton_iff.mp hf₂, show ({e₁, e₂} \ {e₂} : Set β) = {e₁} by
        ext x; simp [hne]]
      exact injOn_singleton c e₁

/-- **Common-independence dictionary for `k`-edge rainbow forests**: `G` has a rainbow forest
spanning subgraph of `k` edges if and only if `G.cycleMatroid` and `G.colorMatroid c` share an
independent set of size `k` (without finiteness hypotheses). -/
theorem exists_rainbow_isForest_ncard_eq_iff_common_indep (G : Graph α β) (c : β → ι) (k : ℕ) :
    (∃ F : Graph α β, F ≤s G ∧ F.IsForest ∧ F.IsRainbow c ∧ E(F).ncard = k) ↔
      ∃ I : Set β, G.cycleMatroid.Indep I ∧ (G.colorMatroid c).Indep I ∧ I.ncard = k := by
  constructor
  · rintro ⟨F, hFG, hFfor, hFR, hFcard⟩
    refine ⟨E(F), cycleMatroid_indep_iff.mpr ⟨hFG.le.edgeSet_mono, ?_⟩,
      colorMatroid_indep_iff.mpr ⟨hFG.le.edgeSet_mono, hFR.injOn⟩, hFcard⟩
    rwa [restrict_edgeSet_eq_self_of_isSpanningSubgraph hFG]
  · rintro ⟨I, hI₁, hI₂, hIcard⟩
    obtain ⟨hIE, hIfor⟩ := cycleMatroid_indep_iff.mp hI₁
    obtain ⟨_, hIinj⟩ := colorMatroid_indep_iff.mp hI₂
    have hEres : E(G.restrict I) = I := by rw [edgeSet_restrict, inter_eq_right.mpr hIE]
    refine ⟨G.restrict I, G.restrict_isSpanningSubgraph I, hIfor, ?_, by rwa [hEres]⟩
    exact (isRainbow_restrict_of_subset hIE).mpr hIinj

/-- **Common-independence dictionary for rainbow spanning forests**: when `V(G)` is finite,
`(G, c)` admits a rainbow spanning forest if and only if `G.cycleMatroid` and `G.colorMatroid c`
share an independent set of size `V(G).ncard - G.componentCount`. -/
theorem exists_isRainbowSpanningForest_iff_common_indep [Finite V(G)] (c : β → ι) :
    (∃ F : Graph α β, F.IsRainbowSpanningForest G c) ↔
      ∃ I : Set β, G.cycleMatroid.Indep I ∧ (G.colorMatroid c).Indep I ∧
        I.ncard = V(G).ncard - G.componentCount := by
  constructor
  · rintro ⟨F, hFSF, hFR⟩
    have hI₁ : G.cycleMatroid.IsBase E(F) := by
      rw [cycleMatroid_isBase_iff,
        restrict_edgeSet_eq_self_of_isSpanningSubgraph hFSF.isSpanningSubgraph]
      exact ⟨hFSF.le.edgeSet_mono, hFSF⟩
    refine ⟨E(F), hI₁.indep, colorMatroid_indep_iff.mpr ⟨hFSF.le.edgeSet_mono, hFR.injOn⟩, ?_⟩
    rw [hI₁.ncard_eq_rank, G.cycleMatroid_rank_eq]
  · rintro ⟨I, hI₁, hI₂, hIcard⟩
    obtain ⟨hIE, _⟩ := cycleMatroid_indep_iff.mp hI₁
    obtain ⟨_, hIinj⟩ := colorMatroid_indep_iff.mp hI₂
    obtain ⟨B, hB, hIB⟩ := hI₁.exists_isBase_superset
    have hIB_eq : I = B :=
      eq_of_subset_of_ncard_le hIB (by rw [hB.ncard_eq_rank, G.cycleMatroid_rank_eq, hIcard])
        hB.finite
    subst hIB_eq
    obtain ⟨_, hSF⟩ := cycleMatroid_isBase_iff.mp hB
    exact ⟨G.restrict I, hSF, (isRainbow_restrict_of_subset hIE).mpr hIinj⟩

/-- **Common-independence dictionary for rainbow spanning trees**: when `V(G)` is finite and
nonempty, `(G, c)` admits a rainbow spanning tree if and only if `G.cycleMatroid` and
`G.colorMatroid c` share an independent set of size `V(G).ncard - 1`. -/
theorem exists_isRainbowSpanningTree_iff_common_indep [Finite V(G)] (hV : V(G).Nonempty)
    (c : β → ι) :
    (∃ T : Graph α β, T.IsRainbowSpanningTree G c) ↔
      ∃ I : Set β, G.cycleMatroid.Indep I ∧ (G.colorMatroid c).Indep I ∧
        I.ncard = V(G).ncard - 1 := by
  constructor
  · rintro ⟨T, hTST, hTR⟩
    have hcomp : G.componentCount = 1 := componentCount_eq_one_iff.mpr hTST.connected
    have hI₁ : G.cycleMatroid.IsBase E(T) := by
      rw [hTST.connected.cycleMatroid_isBase_iff,
        restrict_edgeSet_eq_self_of_isSpanningSubgraph hTST.isSpanningSubgraph]
      exact ⟨hTST.le.edgeSet_mono, hTST⟩
    refine ⟨E(T), hI₁.indep, colorMatroid_indep_iff.mpr ⟨hTST.le.edgeSet_mono, hTR.injOn⟩, ?_⟩
    rw [hI₁.ncard_eq_rank, G.cycleMatroid_rank_eq, hcomp]
  · rintro ⟨I, hI₁, hI₂, hIcard⟩
    obtain ⟨hIE, hIfor⟩ := cycleMatroid_indep_iff.mp hI₁
    obtain ⟨_, hIinj⟩ := colorMatroid_indep_iff.mp hI₂
    let T : Graph α β := G.restrict I
    have hVT : Finite V(T) := by rw [vertexSet_restrict]; infer_instance
    have hET : E(T) = I := by rw [edgeSet_restrict, inter_eq_right.mpr hIE]
    have hsum := @IsForest.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount _ _ T hVT hIfor
    change V(T).ncard = E(T).ncard + T.componentCount at hsum
    rw [show V(T) = V(G) from vertexSet_restrict G I, hET, hIcard] at hsum
    have hVpos : 1 ≤ V(G).ncard := (Set.ncard_pos (Set.toFinite V(G))).mpr hV
    have hTconn : T.Connected := componentCount_eq_one_iff.mp (by omega)
    exact ⟨T, (isSpanningTree_def _ _).mpr
        ⟨G.restrict_isSpanningSubgraph I, (isTree_def _).mpr ⟨hTconn, hIfor⟩⟩,
      (isRainbow_restrict_of_subset hIE).mpr hIinj⟩

end ColorMatroid

/-! ### Maximum Rainbow Forests and Rainbow Spanning Forests (Min–Max Theory) -/

section RainbowForestMinMax

variable {α : Type u} {β : Type v} {ι : Type w} {G H₁ H₂ : Graph α β} {c : β → ι}

/-- Component count is anti-monotone under spanning subgraph inclusion `H₁ ≤s H₂` when `V(H₂)` is
finite. -/
theorem componentCount_anti_of_isSpanningSubgraph [Finite V(H₂)] (h : H₁ ≤s H₂) :
    H₂.componentCount ≤ H₁.componentCount := by
  have _ : Finite V(H₁) := by rw [h.vertexSet_eq]; infer_instance
  let φ : H₁.ConnectedComponent → H₂.ConnectedComponent := ConnectedComponent.mapOfLE h.le
  have hsurj : Surjective φ := fun D ↦ by
    obtain ⟨x, hxD⟩ := D.property.nonempty
    have hx₁ : x ∈ V(H₁) := h.vertexSet_eq ▸ D.property.le.vertexSet_mono hxD
    refine ⟨H₁.connectedComponentOf x hx₁, ?_⟩
    rw [show φ (H₁.connectedComponentOf x hx₁) = ConnectedComponent.mapOfLE h.le
      (H₁.connectedComponentOf x hx₁) from rfl,
      ConnectedComponent.mapOfLE_connectedComponentOf]
    exact (D.eq_connectedComponentOf hxD).symm
  rw [componentCount_def, componentCount_def]
  exact Nat.card_le_card_of_surjective φ hsurj

private lemma deleteEdges_preimage_eq_restrict (G : Graph α β) (c : β → ι) (K : Set ι) :
    G.deleteEdges (c ⁻¹' K) = G.restrict (E(G) \ c ⁻¹' K) :=
  (G.restrict_edgeSet_sdiff_eq_deleteEdges (c ⁻¹' K)).symm

private lemma deleteEdges_preimage_inter_image (G : Graph α β) (c : β → ι) (K : Set ι) :
    G.deleteEdges (c ⁻¹' K) = G.deleteEdges (c ⁻¹' (K ∩ c '' E(G))) := by
  refine (Compatible.of_le_le deleteEdges_le deleteEdges_le).ext rfl ?_
  ext e
  simp only [edgeSet_deleteEdges, mem_sdiff, mem_preimage, mem_inter_iff, mem_image]
  exact ⟨fun ⟨heE, heK⟩ ↦ ⟨heE, fun h ↦ heK h.1⟩,
    fun ⟨heE, hnot⟩ ↦ ⟨heE, fun heK ↦ hnot ⟨heK, e, heE, rfl⟩⟩⟩

private lemma restrict_preimage_eq_deleteEdges_sdiff (G : Graph α β) (c : β → ι) (S : Set ι) :
    G.restrict (c ⁻¹' S) = G.deleteEdges (c ⁻¹' ((c '' E(G)) \ S)) := by
  refine (Compatible.of_le_le restrict_le deleteEdges_le).ext rfl ?_
  ext e
  simp only [edgeSet_restrict, edgeSet_deleteEdges, mem_inter_iff, mem_sdiff, mem_preimage,
    mem_image, not_and]
  exact ⟨fun ⟨heE, heS⟩ ↦ ⟨heE, fun _ hcS ↦ hcS heS⟩,
    fun ⟨heE, h⟩ ↦ ⟨heE, by_contra fun heS ↦ h ⟨e, heE, rfl⟩ heS⟩⟩

/-- **Min–Max Characterization of `k`-Edge Rainbow Forests**: for any finite multigraph `G`
(`[Finite V(G)] [Finite E(G)]`), edge coloring `c : β → ι`, and `k : ℕ`, the following five
conditions are equivalent (`List.TFAE`). -/
theorem tfae_exists_rainbow_isForest_ncard_eq [Finite V(G)] [Finite E(G)] (c : β → ι) (k : ℕ) :
    List.TFAE
      [ (∃ F : Graph α β, F ≤s G ∧ F.IsForest ∧ F.IsRainbow c ∧ E(F).ncard = k),
        (∀ X ⊆ E(G), k ≤ (V(G).ncard - (G.restrict X).componentCount) +
          (c '' (E(G) \ X)).ncard),
        (∀ K ⊆ c '' E(G), k ≤ (V(G).ncard - (G.deleteEdges (c ⁻¹' K)).componentCount) + K.ncard),
        (∀ K : Finset ι,
          k ≤ (V(G).ncard - (G.deleteEdges (c ⁻¹' (K : Set ι))).componentCount) + K.card),
        (∀ P : Set (Set α), G.IsVertexPartition P →
          k ≤ (V(G).ncard - P.ncard) + (c '' G.crossPartitionEdgeSet P).ncard) ] := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  tfae_have 1 ↔ 2 := by
    rw [G.exists_rainbow_isForest_ncard_eq_iff_common_indep c k,
      Matroid.exists_common_indep_ncard_eq_iff G.cycleMatroid (G.colorMatroid c) k]
    refine forall_congr' fun X ↦ ?_
    rw [cycleMatroid_ground]
    refine imp_congr_right fun hXE ↦ ?_
    rw [G.cycleMatroid_rk_eq X, colorMatroid_rk_eq, inter_eq_self_of_subset_left sdiff_subset]
  tfae_have 2 → 3 := fun h X hXK ↦ by
    let Y : Set β := E(G) \ c ⁻¹' X
    have himg : c '' (E(G) \ Y) = X := by
      rw [show E(G) \ Y = E(G) ∩ c ⁻¹' X from by ext e; simp [Y]]
      exact subset_antisymm (fun _ ⟨_, ⟨_, hc⟩, heq⟩ ↦ heq ▸ hc)
        fun i hi ↦ let ⟨e, heE, hec⟩ := hXK hi; ⟨e, ⟨heE, by simpa [hec] using hi⟩, hec⟩
    have hY := h Y sdiff_subset
    rwa [← deleteEdges_preimage_eq_restrict, himg] at hY
  tfae_have 3 → 4 := fun h K ↦ by
    have hK'le : ((K : Set ι) ∩ c '' E(G)).ncard ≤ K.card := by
      rw [← Set.ncard_coe_finset K]; exact Set.ncard_le_ncard inter_subset_left K.finite_toSet
    have h3 := h ((K : Set ι) ∩ c '' E(G)) inter_subset_right
    rw [← deleteEdges_preimage_inter_image] at h3
    exact h3.trans (Nat.add_le_add_left hK'le _)
  tfae_have 4 → 5 := fun h P hP ↦ by
    let Kset : Set ι := c '' G.crossPartitionEdgeSet P
    have hKfin : Kset.Finite := (G.finite_crossPartitionEdgeSet P).image c
    let K : Finset ι := hKfin.toFinset
    have hKcoe : (K : Set ι) = Kset := hKfin.coe_toFinset
    have hle : G.deleteEdges (c ⁻¹' (K : Set ι)) ≤s
        G.restrict (E(G) \ G.crossPartitionEdgeSet P) := by
      refine ⟨⟨by simp, fun e x y he ↦ ?_⟩, by simp⟩
      rw [deleteEdges_isLink] at he
      exact ⟨⟨he.1.edge_mem, fun hcr ↦ he.2 (hKcoe ▸ ⟨e, hcr, rfl⟩)⟩, he.1⟩
    have _ : Finite V(G.restrict (E(G) \ G.crossPartitionEdgeSet P)) := by
      rw [vertexSet_restrict]; infer_instance
    have _ : Finite V(G.deleteEdges (c ⁻¹' Kset)) := by
      rw [vertexSet_deleteEdges]; infer_instance
    have hcomp_le := componentCount_anti_of_isSpanningSubgraph hle
    have hdel_le : (G.deleteEdges (c ⁻¹' Kset)).componentCount ≤ V(G).ncard := by
      simpa [vertexSet_deleteEdges] using
        (G.deleteEdges (c ⁻¹' Kset)).componentCount_le_ncard_vertexSet
    have hP_le := hP.ncard_le_componentCount_restrict_sdiff_crossPartitionEdgeSet
    have hP_leV : P.ncard ≤ V(G).ncard := hP.ncard_le_ncard_vertexSet
    have h4 := h K
    rw [← Set.ncard_coe_finset K, hKcoe] at h4; rw [hKcoe] at hcomp_le
    dsimp only [Kset] at h4 hcomp_le hdel_le; omega
  tfae_have 5 → 2 := fun h X hXE ↦ by
    have _ : Finite V(G.restrict X) := by rw [vertexSet_restrict]; infer_instance
    have h5 := h (G.restrict X).componentPartition
      ((G.restrict X).isVertexPartition_componentPartition.of_vertexSet_eq (vertexSet_restrict G X))
    rw [(G.restrict X).ncard_componentPartition] at h5
    have himg_le : (c '' G.crossPartitionEdgeSet (G.restrict X).componentPartition).ncard ≤
        (c '' (E(G) \ X)).ncard := Set.ncard_le_ncard
      (image_mono (G.crossPartitionEdgeSet_restrict_componentPartition_subset X))
      (hEfin.sdiff.image c)
    omega
  tfae_finish

/-- Vertex-partition characterization of `k`-edge rainbow forests in a finite multigraph. -/
theorem exists_rainbow_isForest_ncard_eq_iff_isVertexPartition [Finite V(G)] [Finite E(G)]
    (c : β → ι) (k : ℕ) :
    (∃ F : Graph α β, F ≤s G ∧ F.IsForest ∧ F.IsRainbow c ∧ E(F).ncard = k) ↔
      ∀ P : Set (Set α), G.IsVertexPartition P →
        k ≤ (V(G).ncard - P.ncard) + (c '' G.crossPartitionEdgeSet P).ncard :=
  (G.tfae_exists_rainbow_isForest_ncard_eq c k).out 1 5

/-- `Finset`-color-deletion characterization of `k`-edge rainbow forests in a finite multigraph. -/
theorem exists_rainbow_isForest_ncard_eq_iff_deleteEdges_finset [Finite V(G)] [Finite E(G)]
    (c : β → ι) (k : ℕ) :
    (∃ F : Graph α β, F ≤s G ∧ F.IsForest ∧ F.IsRainbow c ∧ E(F).ncard = k) ↔
      ∀ K : Finset ι,
        k ≤ (V(G).ncard - (G.deleteEdges (c ⁻¹' (K : Set ι))).componentCount) + K.card :=
  (G.tfae_exists_rainbow_isForest_ncard_eq c k).out 1 4

/-- **Min–Max Attainment Theorem for Maximum Rainbow Forests** (`IsGreatest` / `IsLeast` form):
for every finite multigraph `G` and coloring `c`, the maximum size of a rainbow forest equals the
minimum over all vertex partitions `P` of
`(V(G).ncard - P.ncard) + (c '' G.crossPartitionEdgeSet P).ncard`. -/
theorem exists_isGreatest_rainbow_isForest_isLeast_isVertexPartition
    [Finite V(G)] [Finite E(G)] (c : β → ι) :
    ∃ k : ℕ,
      IsGreatest (Set.ncard '' {I | I ⊆ E(G) ∧ (G.restrict I).IsForest ∧ Set.InjOn c I}) k ∧
      IsLeast ((fun P ↦ (V(G).ncard - P.ncard) + (c '' G.crossPartitionEdgeSet P).ncard) ''
        {P | G.IsVertexPartition P}) k := by
  obtain ⟨I, X, hI₁, hI₂, hXE, hEq⟩ :=
    Matroid.exists_common_indep_ncard_eq_rk_add_rk_compl G.cycleMatroid (G.colorMatroid c)
  rw [cycleMatroid_ground] at hXE hEq
  rw [G.cycleMatroid_rk_eq X, colorMatroid_rk_eq, inter_eq_self_of_subset_left sdiff_subset] at hEq
  have _ : Finite V(G.restrict X) := by rw [vertexSet_restrict]; infer_instance
  let P₀ : Set (Set α) := (G.restrict X).componentPartition
  have hP₀ : G.IsVertexPartition P₀ :=
    (G.restrict X).isVertexPartition_componentPartition.of_vertexSet_eq (vertexSet_restrict G X)
  have hP₀_card : P₀.ncard = (G.restrict X).componentCount :=
    (G.restrict X).ncard_componentPartition
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hcross_le : (c '' G.crossPartitionEdgeSet P₀).ncard ≤ (c '' (E(G) \ X)).ncard :=
    Set.ncard_le_ncard
      (image_mono (G.crossPartitionEdgeSet_restrict_componentPartition_subset X))
      (hEfin.sdiff.image c)
  have hI_mem : I ⊆ E(G) ∧ (G.restrict I).IsForest ∧ Set.InjOn c I :=
    ⟨(cycleMatroid_indep_iff.mp hI₁).1, (cycleMatroid_indep_iff.mp hI₁).2,
      (colorMatroid_indep_iff.mp hI₂).2⟩
  have hle_P₀ : I.ncard ≤ (V(G).ncard - P₀.ncard) + (c '' G.crossPartitionEdgeSet P₀).ncard :=
    (G.exists_rainbow_isForest_ncard_eq_iff_isVertexPartition c I.ncard).mp
      ((G.exists_rainbow_isForest_ncard_eq_iff_common_indep c I.ncard).mpr ⟨I, hI₁, hI₂, rfl⟩)
      P₀ hP₀
  have hP₀_eq : (V(G).ncard - P₀.ncard) + (c '' G.crossPartitionEdgeSet P₀).ncard = I.ncard := by
    rw [hP₀_card] at hle_P₀ ⊢; omega
  refine ⟨I.ncard, ⟨⟨I, hI_mem, rfl⟩, ?_⟩, ⟨⟨P₀, hP₀, hP₀_eq⟩, ?_⟩⟩
  · rintro _ ⟨J, ⟨hJE, hJf, hJi⟩, rfl⟩
    have hJ_le := (cycleMatroid_indep_iff.mpr ⟨hJE, hJf⟩).ncard_le_rk_add_rk_compl
      (colorMatroid_indep_iff.mpr ⟨hJE, hJi⟩) X
    rw [cycleMatroid_ground, G.cycleMatroid_rk_eq X, colorMatroid_rk_eq,
      inter_eq_self_of_subset_left sdiff_subset] at hJ_le; omega
  · rintro _ ⟨P, hP, rfl⟩
    exact ((G.exists_rainbow_isForest_ncard_eq_iff_isVertexPartition c I.ncard).mp
      ((G.exists_rainbow_isForest_ncard_eq_iff_common_indep c I.ncard).mpr
        ⟨I, hI₁, hI₂, rfl⟩)) P hP

/-- `sSup = sInf` min--max formula for the maximum edge count of a rainbow forest in a finite
multigraph. -/
theorem sSup_rainbow_isForest_ncard_eq_sInf_isVertexPartition [Finite V(G)] [Finite E(G)]
    (c : β → ι) :
    sSup (Set.ncard '' {I | I ⊆ E(G) ∧ (G.restrict I).IsForest ∧ Set.InjOn c I}) =
      sInf ((fun P ↦ (V(G).ncard - P.ncard) + (c '' G.crossPartitionEdgeSet P).ncard) ''
        {P | G.IsVertexPartition P}) := by
  obtain ⟨k, hmax, hmin⟩ := G.exists_isGreatest_rainbow_isForest_isLeast_isVertexPartition c
  rw [hmax.csSup_eq, hmin.csInf_eq]

/-- **Rainbow Spanning Forest Characterization**: for any finite multigraph `G` and coloring `c`,
the following five conditions for existence of a rainbow spanning forest are equivalent. -/
theorem tfae_exists_isRainbowSpanningForest [Finite V(G)] [Finite E(G)] (c : β → ι) :
    List.TFAE
      [ (∃ F : Graph α β, F.IsRainbowSpanningForest G c),
        (∀ P : Set (Set α), G.IsVertexPartition P →
          P.ncard - G.componentCount ≤ (c '' G.crossPartitionEdgeSet P).ncard),
        (∀ K ⊆ c '' E(G), (G.deleteEdges (c ⁻¹' K)).componentCount ≤ G.componentCount + K.ncard),
        (∀ K : Finset ι,
          (G.deleteEdges (c ⁻¹' (K : Set ι))).componentCount ≤ G.componentCount + K.card),
        (∀ X ⊆ E(G), (G.restrict X).componentCount ≤ G.componentCount +
          (c '' (E(G) \ X)).ncard) ] := by
  have hcompG_le : G.componentCount ≤ V(G).ncard := G.componentCount_le_ncard_vertexSet
  let k : ℕ := V(G).ncard - G.componentCount
  have ht := G.tfae_exists_rainbow_isForest_ncard_eq c k
  have h1 : (∃ F : Graph α β, F.IsRainbowSpanningForest G c) ↔
      (∃ F : Graph α β, F ≤s G ∧ F.IsForest ∧ F.IsRainbow c ∧ E(F).ncard = k) := by
    rw [G.exists_isRainbowSpanningForest_iff_common_indep c,
      G.exists_rainbow_isForest_ncard_eq_iff_common_indep c k]
  have h_arith : ∀ (H : Graph α β) (m : ℕ), V(H) = V(G) →
      (H.componentCount ≤ G.componentCount + m ↔ k ≤ (V(G).ncard - H.componentCount) + m) := by
    intro H m hVH
    have _ : Finite V(H) := by rw [hVH]; infer_instance
    have hle : H.componentCount ≤ V(G).ncard := by
      simpa [hVH] using H.componentCount_le_ncard_vertexSet
    omega
  tfae_have 1 ↔ 2 := h1.trans ((ht.out 1 5).trans (forall₂_congr fun P hP ↦ by
    have := hP.ncard_le_ncard_vertexSet; omega).symm)
  tfae_have 1 ↔ 3 := h1.trans ((ht.out 1 3).trans
    (forall₂_congr fun K _ ↦ h_arith _ K.ncard (vertexSet_deleteEdges G (c ⁻¹' K))).symm)
  tfae_have 1 ↔ 4 := h1.trans ((ht.out 1 4).trans (forall_congr' fun K : Finset ι ↦
    h_arith _ K.card (vertexSet_deleteEdges G (c ⁻¹' (K : Set ι)))).symm)
  tfae_have 1 ↔ 5 := h1.trans ((ht.out 1 2).trans
    (forall₂_congr fun X _ ↦ h_arith _ (c '' (E(G) \ X)).ncard (vertexSet_restrict G X)).symm)
  tfae_finish

/-- Vertex-partition characterization of rainbow spanning forests. -/
theorem exists_isRainbowSpanningForest_iff_isVertexPartition [Finite V(G)] [Finite E(G)]
    (c : β → ι) :
    (∃ F : Graph α β, F.IsRainbowSpanningForest G c) ↔
      ∀ P : Set (Set α), G.IsVertexPartition P →
        P.ncard - G.componentCount ≤ (c '' G.crossPartitionEdgeSet P).ncard :=
  (G.tfae_exists_isRainbowSpanningForest c).out 1 2

/-- `Finset`-color-deletion characterization of rainbow spanning forests. -/
theorem exists_isRainbowSpanningForest_iff_deleteEdges_finset [Finite V(G)] [Finite E(G)]
    (c : β → ι) :
    (∃ F : Graph α β, F.IsRainbowSpanningForest G c) ↔
      ∀ K : Finset ι,
        (G.deleteEdges (c ⁻¹' (K : Set ι))).componentCount ≤ G.componentCount + K.card :=
  (G.tfae_exists_isRainbowSpanningForest c).out 1 4

end RainbowForestMinMax

/-! ### Suzuki's Rainbow Spanning Tree Theorem -/

section SuzukiTheorem

variable {α : Type u} {β : Type v} {ι : Type w} {G : Graph α β} {c : β → ι}

/-- **Suzuki's Rainbow Spanning Tree Theorem**: for any finite nonempty multigraph `G`
(`[Finite V(G)] [Finite E(G)]`, `hV : V(G).Nonempty`) and edge coloring `c : β → ι`, the
following seven characterizations of admitting a rainbow spanning tree are equivalent:
1. `(G, c)` admits a rainbow spanning tree;
2. every vertex partition `P` of `G` has at least `P.ncard - 1` colors crossing `P`;
3. every `Fin r`-indexed vertex partition of `G` has at least `r - 1` cross-partition colors;
4. deleting any subset `K ⊆ c '' E(G)` of colors leaves at most `K.ncard + 1` components;
5. deleting any finite color subset `K : Finset ι` leaves at most `K.card + 1` components;
6. keeping any color subset `S : Set ι` leaves at most `(c '' E(G) \ S).ncard + 1` components;
7. restricting to any `X ⊆ E(G)` leaves at most `(c '' (E(G) \ X)).ncard + 1` components. -/
theorem tfae_exists_isRainbowSpanningTree [Finite V(G)] [Finite E(G)] (hV : V(G).Nonempty)
    (c : β → ι) :
    List.TFAE
      [ (∃ T : Graph α β, T.IsRainbowSpanningTree G c),
        (∀ P : Set (Set α), G.IsVertexPartition P →
          P.ncard - 1 ≤ (c '' G.crossPartitionEdgeSet P).ncard),
        (∀ (r : ℕ) (P : Fin r → Set α),
          Pairwise (Disjoint on P) → (∀ i, (P i).Nonempty) → (⋃ i, P i) = V(G) →
            r - 1 ≤ (c '' G.crossPartitionEdgeSet (range P)).ncard),
        (∀ K ⊆ c '' E(G), (G.deleteEdges (c ⁻¹' K)).componentCount ≤ K.ncard + 1),
        (∀ K : Finset ι, (G.deleteEdges (c ⁻¹' (K : Set ι))).componentCount ≤ K.card + 1),
        (∀ S : Set ι, (G.restrict (c ⁻¹' S)).componentCount ≤ ((c '' E(G)) \ S).ncard + 1),
        (∀ X ⊆ E(G), (G.restrict X).componentCount ≤ (c '' (E(G) \ X)).ncard + 1) ] := by
  have hVpos : 1 ≤ V(G).ncard := (Set.ncard_pos (Set.toFinite V(G))).mpr hV
  let k : ℕ := V(G).ncard - 1
  have ht := G.tfae_exists_rainbow_isForest_ncard_eq c k
  have h1 : (∃ T : Graph α β, T.IsRainbowSpanningTree G c) ↔
      (∃ F : Graph α β, F ≤s G ∧ F.IsForest ∧ F.IsRainbow c ∧ E(F).ncard = k) := by
    rw [G.exists_isRainbowSpanningTree_iff_common_indep hV c,
      G.exists_rainbow_isForest_ncard_eq_iff_common_indep c k]
  have h_arith : ∀ (H : Graph α β) (m : ℕ), V(H) = V(G) →
      (H.componentCount ≤ m + 1 ↔ k ≤ (V(G).ncard - H.componentCount) + m) := by
    intro H m hVH
    have _ : Finite V(H) := by rw [hVH]; infer_instance
    have hle : H.componentCount ≤ V(G).ncard := by
      simpa [hVH] using H.componentCount_le_ncard_vertexSet
    have hne0 : H.componentCount ≠ 0 :=
      componentCount_eq_zero_iff.not.mpr (by simpa [hVH] using hV.ne_empty)
    omega
  tfae_have 1 ↔ 2 := h1.trans ((ht.out 1 5).trans (forall₂_congr fun P hP ↦ by
    have := hP.ncard_pos hV; have := hP.ncard_le_ncard_vertexSet; omega).symm)
  tfae_have 1 ↔ 4 := h1.trans ((ht.out 1 3).trans
    (forall₂_congr fun K _ ↦ h_arith _ K.ncard (vertexSet_deleteEdges G (c ⁻¹' K))).symm)
  tfae_have 1 ↔ 5 := h1.trans ((ht.out 1 4).trans (forall_congr' fun K : Finset ι ↦
    h_arith _ K.card (vertexSet_deleteEdges G (c ⁻¹' (K : Set ι)))).symm)
  tfae_have 1 ↔ 7 := h1.trans ((ht.out 1 2).trans
    (forall₂_congr fun X _ ↦ h_arith _ (c '' (E(G) \ X)).ncard (vertexSet_restrict G X)).symm)
  tfae_have 2 ↔ 3 := by
    refine ⟨fun h r P hdisj hne hcov ↦ ?_, fun h P hP ↦ ?_⟩
    · obtain ⟨hPr, hcard⟩ := isVertexPartition_range_fin (G := G) hdisj hne hcov
      simpa [hcard] using h (range P) hPr
    · have _ : Finite P := hP.finite.to_subtype
      let e : Fin P.ncard ≃ P := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq P)).symm
      let Q : Fin P.ncard → Set α := fun i ↦ (e i).val
      have hQrange : range Q = P := by
        ext S; exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hS ↦ ⟨e.symm ⟨S, hS⟩, by simp [Q]⟩⟩
      simpa [hQrange] using h P.ncard Q (fun i j hij ↦
        hP.pairwiseDisjoint (e i).property (e j).property fun h' ↦ hij (e.injective
            (Subtype.ext h')))
        (fun i ↦ hP.nonempty_of_mem (e i).property) (by rw [← sUnion_range, hQrange, hP.sUnion_eq])
  tfae_have 4 ↔ 6 := by
    refine ⟨fun h S ↦ ?_, fun h K hK ↦ ?_⟩
    · rw [restrict_preimage_eq_deleteEdges_sdiff]; exact h ((c '' E(G)) \ S) sdiff_subset
    · have hsdiff : (c '' E(G)) \ Kᶜ = K := by
        ext i; simp only [mem_sdiff, mem_compl_iff, not_not, and_iff_right_iff_imp]; exact (hK ·)
      have h6 := h Kᶜ
      rwa [hsdiff, restrict_preimage_eq_deleteEdges_sdiff, hsdiff] at h6
  tfae_finish

/-- **Suzuki's Rainbow Spanning Tree Theorem (Vertex-Partition Form)**: a finite nonempty
multigraph `G` admits a rainbow spanning tree under `c` if and only if every vertex partition `P`
of `G` has at least `P.ncard - 1` distinct colors crossing `P`. -/
theorem exists_isRainbowSpanningTree_iff_isVertexPartition [Finite V(G)] [Finite E(G)]
    (hV : V(G).Nonempty) (c : β → ι) :
    (∃ T : Graph α β, T.IsRainbowSpanningTree G c) ↔
      ∀ P : Set (Set α), G.IsVertexPartition P →
        P.ncard - 1 ≤ (c '' G.crossPartitionEdgeSet P).ncard :=
  (G.tfae_exists_isRainbowSpanningTree hV c).out 1 2

/-- Indexed `Fin r`-partition form of Suzuki's Rainbow Spanning Tree Theorem. -/
theorem exists_isRainbowSpanningTree_iff_isVertexPartition_fin [Finite V(G)] [Finite E(G)]
    (hV : V(G).Nonempty) (c : β → ι) :
    (∃ T : Graph α β, T.IsRainbowSpanningTree G c) ↔
      ∀ (r : ℕ) (P : Fin r → Set α),
        Pairwise (Disjoint on P) → (∀ i, (P i).Nonempty) → (⋃ i, P i) = V(G) →
          r - 1 ≤ (c '' G.crossPartitionEdgeSet (range P)).ncard :=
  (G.tfae_exists_isRainbowSpanningTree hV c).out 1 3

/-- **Suzuki's Rainbow Spanning Tree Theorem (Color-Deletion Form)**: a finite nonempty multigraph
`G` admits a rainbow spanning tree under `c` if and only if for every subset `K ⊆ c '' E(G)` of
colors, deleting all edges of color in `K` leaves at most `K.ncard + 1` connected components. -/
theorem exists_isRainbowSpanningTree_iff_deleteEdges_color [Finite V(G)] [Finite E(G)]
    (hV : V(G).Nonempty) (c : β → ι) :
    (∃ T : Graph α β, T.IsRainbowSpanningTree G c) ↔
      ∀ K ⊆ c '' E(G), (G.deleteEdges (c ⁻¹' K)).componentCount ≤ K.ncard + 1 :=
  (G.tfae_exists_isRainbowSpanningTree hV c).out 1 4

/-- **`Finset` Color-Deletion Form of Suzuki's Theorem**: a finite nonempty multigraph `G` admits a
rainbow spanning tree under `c` if and only if deleting any finite color set `K : Finset ι` leaves
at most `K.card + 1` connected components. -/
theorem exists_isRainbowSpanningTree_iff_deleteEdges_finset [Finite V(G)] [Finite E(G)]
    (hV : V(G).Nonempty) (c : β → ι) :
    (∃ T : Graph α β, T.IsRainbowSpanningTree G c) ↔
      ∀ K : Finset ι, (G.deleteEdges (c ⁻¹' (K : Set ι))).componentCount ≤ K.card + 1 :=
  (G.tfae_exists_isRainbowSpanningTree hV c).out 1 5

/-- Kept-color restriction form of Suzuki's Rainbow Spanning Tree Theorem. -/
theorem exists_isRainbowSpanningTree_iff_restrict_color [Finite V(G)] [Finite E(G)]
    (hV : V(G).Nonempty) (c : β → ι) :
    (∃ T : Graph α β, T.IsRainbowSpanningTree G c) ↔
      ∀ S : Set ι, (G.restrict (c ⁻¹' S)).componentCount ≤ ((c '' E(G)) \ S).ncard + 1 :=
  (G.tfae_exists_isRainbowSpanningTree hV c).out 1 6

/-- Suzuki's Rainbow Spanning Tree Theorem specialized to a connected finite multigraph `G`. -/
theorem Connected.exists_isRainbowSpanningTree_iff_deleteEdges_finset [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) (c : β → ι) :
    (∃ T : Graph α β, T.IsRainbowSpanningTree G c) ↔
      ∀ K : Finset ι, (G.deleteEdges (c ⁻¹' (K : Set ι))).componentCount ≤ K.card + 1 :=
  G.exists_isRainbowSpanningTree_iff_deleteEdges_finset hG.nonempty c

/-- Bound-restricted `Finset` color-deletion form of Suzuki's theorem: it suffices to test
only finite color subsets `K : Finset ι` satisfying `K.card + 2 ≤ V(G).ncard`. -/
theorem exists_isRainbowSpanningTree_iff_deleteEdges_finset_card_add_two_le
    [Finite V(G)] [Finite E(G)] (hV : V(G).Nonempty) (c : β → ι) :
    (∃ T : Graph α β, T.IsRainbowSpanningTree G c) ↔
      ∀ K : Finset ι, K.card + 2 ≤ V(G).ncard →
        (G.deleteEdges (c ⁻¹' (K : Set ι))).componentCount ≤ K.card + 1 := by
  rw [G.exists_isRainbowSpanningTree_iff_deleteEdges_finset hV c]
  refine ⟨fun h K _ ↦ h K, fun h K ↦ ?_⟩
  by_cases hle : K.card + 2 ≤ V(G).ncard
  · exact h K hle
  · have _ : Finite V(G.deleteEdges (c ⁻¹' (K : Set ι))) := by
      rw [vertexSet_deleteEdges]; infer_instance
    have hcomp := (G.deleteEdges (c ⁻¹' (K : Set ι))).componentCount_le_ncard_vertexSet
    rw [vertexSet_deleteEdges] at hcomp
    omega

/-- **Finite-palette Suzuki Theorem**: for any finite nonempty multigraph `G` whose edges are
colored from a finite palette `Q : Finset ι`, `(G, c)` admits a rainbow spanning tree if and only
if `(G.restrict (c ⁻¹' (I : Set ι))).componentCount ≤ Q.card + 1 - I.card` for every `I ⊆ Q`. -/
theorem exists_isRainbowSpanningTree_iff_restrict_finset [Finite V(G)] [Finite E(G)]
    (hV : V(G).Nonempty) {Q : Finset ι} (hc : ∀ e ∈ E(G), c e ∈ Q) :
    (∃ T : Graph α β, T.IsRainbowSpanningTree G c) ↔
      ∀ I ⊆ Q, (G.restrict (c ⁻¹' (I : Set ι))).componentCount ≤ Q.card + 1 - I.card := by
  classical
  rw [G.exists_isRainbowSpanningTree_iff_restrict_color hV c]
  refine ⟨fun h I hIQ ↦ ?_, fun h S ↦ ?_⟩
  · have hS := h (I : Set ι)
    have himg : (c '' E(G)) \ (I : Set ι) ⊆ ((Q \ I : Finset ι) : Set ι) := by
      rintro _ ⟨⟨e, heE, rfl⟩, heI⟩; exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hc e heE, heI⟩)
    have hnc : ((c '' E(G)) \ (I : Set ι)).ncard ≤ Q.card - I.card := by
      rw [← Finset.card_sdiff_of_subset hIQ, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard himg (Q \ I).finite_toSet
    have hIle : I.card ≤ Q.card := Finset.card_le_card hIQ
    omega
  · let J : Finset ι := Q.filter fun k ↦ k ∈ (c '' E(G)) \ S
    let I : Finset ι := Q \ J
    have hJle : J.card ≤ Q.card := Finset.card_le_card (Finset.filter_subset _ Q)
    have hIcard : I.card = Q.card - J.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ Q)
    have hJeq : (J : Set ι) = (c '' E(G)) \ S := by
      ext k; simp only [J, Finset.mem_coe, Finset.mem_filter, mem_sdiff, mem_image,
        and_iff_right_iff_imp]; rintro ⟨⟨e, heE, rfl⟩, _⟩; exact hc e heE
    have hle : G.restrict (c ⁻¹' (I : Set ι)) ≤s G.restrict (c ⁻¹' S) := by
      refine ⟨⟨by simp, fun e x y he ↦ ?_⟩, by simp⟩
      rw [restrict_isLink] at he ⊢
      refine ⟨by_contra fun heS ↦ (Finset.mem_sdiff.mp (Finset.mem_coe.mp he.1)).2
        (Finset.mem_filter.mpr ⟨hc e he.2.edge_mem, ⟨e, he.2.edge_mem, rfl⟩, heS⟩), he.2⟩
    have _ : Finite V(G.restrict (c ⁻¹' S)) := by rw [vertexSet_restrict]; infer_instance
    have hcomp := componentCount_anti_of_isSpanningSubgraph hle
    have hI := h I Finset.sdiff_subset
    rw [← Set.ncard_coe_finset J, hJeq] at hIcard
    omega

/-- Specialization of `Graph.exists_isRainbowSpanningTree_iff_restrict_finset` when `ι` is a
`Fintype` and `Q = Finset.univ`. -/
theorem exists_isRainbowSpanningTree_iff_restrict_fintype [Fintype ι] [Finite V(G)]
    [Finite E(G)] (hV : V(G).Nonempty) (c : β → ι) :
    (∃ T : Graph α β, T.IsRainbowSpanningTree G c) ↔
      ∀ I : Finset ι,
        (G.restrict (c ⁻¹' (I : Set ι))).componentCount ≤ Fintype.card ι + 1 - I.card := by
  rw [exists_isRainbowSpanningTree_iff_restrict_finset hV (Q := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _]
  simp only [Finset.subset_univ, Finset.card_univ, forall_true_left]

/-- `(G, c)` admits a rainbow spanning tree using colors in `Q : Set ι` if and only if
`G.restrict (c ⁻¹' Q)` admits a rainbow spanning tree under `c`. -/
theorem exists_isRainbowSpanningTree_and_image_subset_iff_restrict (G : Graph α β)
    (c : β → ι) (Q : Set ι) :
    (∃ T : Graph α β, T.IsRainbowSpanningTree G c ∧ c '' E(T) ⊆ Q) ↔
      ∃ T : Graph α β, T.IsRainbowSpanningTree (G.restrict (c ⁻¹' Q)) c := by
  refine ⟨fun ⟨T, ⟨hST, hR⟩, himg⟩ ↦ ⟨T, ⟨(isSpanningTree_def _ _).mpr ⟨⟨⟨hST.le.vertexSet_mono,
    fun e x y he ↦ ⟨himg ⟨e, he.edge_mem, rfl⟩, he.mono hST.le⟩⟩, by simp [hST.vertexSet_eq]⟩,
    hST.isTree⟩, hR⟩⟩, fun ⟨T, hST, hR⟩ ↦ ⟨T, ⟨(isSpanningTree_def _ _).mpr
    ⟨⟨hST.le.trans restrict_le, by simp [hST.vertexSet_eq]⟩, hST.isTree⟩, hR⟩,
    fun _ ⟨e, heT, he⟩ ↦ he ▸ (edgeSet_restrict G (c ⁻¹' Q) ▸ hST.le.edgeSet_mono heT).2⟩⟩

/-- **Restricted-palette Suzuki Theorem**: for any finite nonempty multigraph `G`, coloring
`c : β → ι`, and finite color palette `Q : Finset ι`, `(G, c)` admits a rainbow spanning tree using
colors from `Q` if and only if `(G.restrict (c ⁻¹' (I : Set ι))).componentCount ≤ Q.card + 1 -
I.card` for every `I ⊆ Q`. -/
theorem exists_isRainbowSpanningTree_and_image_subset_iff_restrict_finset
    [Finite V(G)] [Finite E(G)] (hV : V(G).Nonempty) (Q : Finset ι) (c : β → ι) :
    (∃ T : Graph α β, T.IsRainbowSpanningTree G c ∧ c '' E(T) ⊆ (Q : Set ι)) ↔
      ∀ I ⊆ Q, (G.restrict (c ⁻¹' (I : Set ι))).componentCount ≤ Q.card + 1 - I.card := by
  let G_Q := G.restrict (c ⁻¹' (Q : Set ι))
  have _ : Finite V(G_Q) := by rw [vertexSet_restrict]; infer_instance
  have _ : Finite E(G_Q) :=
    Set.Finite.to_subtype ((Set.toFinite E(G)).subset restrict_le.edgeSet_mono)
  rw [exists_isRainbowSpanningTree_and_image_subset_iff_restrict,
    G_Q.exists_isRainbowSpanningTree_iff_restrict_finset (by simpa [G_Q] using hV)
      (fun e he ↦ Finset.mem_coe.mp (edgeSet_restrict G (c ⁻¹' (Q : Set ι)) ▸ he).2)]
  refine forall₂_congr fun I hIQ ↦ ?_
  rw [show G_Q.restrict (c ⁻¹' (I : Set ι)) = G.restrict (c ⁻¹' (I : Set ι)) from
    Graph.ext (by simp [G_Q]) fun e x y ↦ by
      simp only [G_Q, restrict_isLink, mem_preimage, Finset.mem_coe]
      exact ⟨fun ⟨heI, _, h⟩ ↦ ⟨heI, h⟩, fun ⟨heI, h⟩ ↦ ⟨heI, hIQ heI, h⟩⟩]

end SuzukiTheorem

/-! ### Monochromatic-Component Invariance -/

section MonochromaticInvariance

/-- Two multigraphs with the same vertex set and the same vertex reachability relation have the
same component count (without finiteness or edge-type hypotheses). -/
theorem componentCount_eq_of_reachable_iff {α : Type u} {β₁ : Type v} {β₂ : Type w}
    {H₁ : Graph α β₁} {H₂ : Graph α β₂}
    (hV : V(H₁) = V(H₂)) (hreach : ∀ x y : α, H₁.Reachable x y ↔ H₂.Reachable x y) :
    H₁.componentCount = H₂.componentCount := by
  classical
  let f : H₁.ConnectedComponent → H₂.ConnectedComponent := fun C ↦
    H₂.connectedComponentOf (Classical.choose C.property.nonempty)
      (hV ▸ C.property.le.vertexSet_mono (Classical.choose_spec C.property.nonempty))
  have hf : Bijective f := ⟨fun C₁ C₂ hC ↦ by
    have hx₁ := Classical.choose_spec C₁.property.nonempty
    have hmem : Classical.choose C₂.property.nonempty ∈ V((f C₁ : Graph α β₂)) := by
      rw [hC]
      exact mem_vertexSet_connectedComponentOf_self _
    have hr := (hreach _ _).mpr ((mem_vertexSet_connectedComponentOf_iff _).mp hmem)
    exact ConnectedComponent.eq_of_mem_of_mem (by
      rw [C₁.eq_connectedComponentOf hx₁, mem_vertexSet_connectedComponentOf_iff]; exact hr)
      (Classical.choose_spec C₂.property.nonempty), fun D ↦ by
    obtain ⟨y, hyD⟩ := D.property.nonempty
    let C := H₁.connectedComponentOf y (hV.symm ▸ D.property.le.vertexSet_mono hyD)
    have hr₂ := (hreach _ _).mp ((mem_vertexSet_connectedComponentOf_iff _).mp
      (Classical.choose_spec C.property.nonempty))
    exact ⟨C, (D.eq_connectedComponentOf (by
      rw [D.eq_connectedComponentOf hyD, mem_vertexSet_connectedComponentOf_iff]
      exact hr₂)).symm⟩⟩
  rw [componentCount_def, componentCount_def]
  exact Nat.card_congr (Equiv.ofBijective f hf)

private lemma reachable_deleteEdges_of_monochromatic_reachable {α : Type u} {β₁ : Type v}
    {β₂ : Type w} {ι : Type*} {G₁ : Graph α β₁} {G₂ : Graph α β₂} {c₁ : β₁ → ι} {c₂ : β₂ → ι}
    (hV : V(G₁) = V(G₂))
    (hreach : ∀ i : ι, ∀ x y : α,
      (G₁.restrict (c₁ ⁻¹' {i})).Reachable x y → (G₂.restrict (c₂ ⁻¹' {i})).Reachable x y)
    (K : Set ι) {x y : α}
    (hr : (G₁.deleteEdges (c₁ ⁻¹' K)).Reachable x y) :
    (G₂.deleteEdges (c₂ ⁻¹' K)).Reachable x y := by
  obtain ⟨hx, ⟨p⟩⟩ := reachable_def.mp hr
  clear hr
  revert hx
  induction p with
  | nil => intro hx; exact Reachable.refl (by simpa [hV] using hx)
  | @cons u v _ e he _ ih =>
    intro _
    have huv₁ : (G₁.restrict (c₁ ⁻¹' {c₁ e})).Reachable u v := IsLink.reachable ⟨rfl, he.1⟩
    have huv₂ : (G₂.restrict (c₂ ⁻¹' {c₁ e})).Reachable u v := hreach (c₁ e) u v huv₁
    have hle : G₂.restrict (c₂ ⁻¹' {c₁ e}) ≤ G₂.deleteEdges (c₂ ⁻¹' K) :=
      ⟨by simp, fun f a b hf ↦ ⟨hf.2, fun hfK ↦
        he.2 (show c₁ e ∈ K from (mem_singleton_iff.mp hf.1) ▸ hfK)⟩⟩
    exact (huv₂.mono hle).trans (ih he.right_mem)

/-- If two multigraphs on the same vertex set have identical reachability in every monochromatic
color class `c_m ⁻¹' {i}` (without requiring identical color images), then deleting any color set
`K` yields identical reachability. -/
theorem reachable_deleteEdges_iff_of_monochromatic_reachable {α : Type u} {β₁ : Type v}
    {β₂ : Type w} {ι : Type*} {G₁ : Graph α β₁} {G₂ : Graph α β₂} {c₁ : β₁ → ι} {c₂ : β₂ → ι}
    (hV : V(G₁) = V(G₂))
    (hreach : ∀ i : ι, ∀ x y : α,
      (G₁.restrict (c₁ ⁻¹' {i})).Reachable x y ↔ (G₂.restrict (c₂ ⁻¹' {i})).Reachable x y)
    (K : Set ι) (x y : α) :
    (G₁.deleteEdges (c₁ ⁻¹' K)).Reachable x y ↔ (G₂.deleteEdges (c₂ ⁻¹' K)).Reachable x y :=
  ⟨reachable_deleteEdges_of_monochromatic_reachable hV (fun i x y ↦ (hreach i x y).mp) K,
    reachable_deleteEdges_of_monochromatic_reachable hV.symm (fun i x y ↦ (hreach i x y).mpr) K⟩

/-- Monochromatic-component invariance of color-deletion component counts. -/
theorem componentCount_deleteEdges_eq_of_monochromatic_reachable {α : Type u} {β₁ : Type v}
    {β₂ : Type w} {ι : Type*} {G₁ : Graph α β₁} {G₂ : Graph α β₂} {c₁ : β₁ → ι} {c₂ : β₂ → ι}
    (hV : V(G₁) = V(G₂))
    (hreach : ∀ i : ι, ∀ x y : α,
      (G₁.restrict (c₁ ⁻¹' {i})).Reachable x y ↔ (G₂.restrict (c₂ ⁻¹' {i})).Reachable x y)
    (K : Set ι) :
    (G₁.deleteEdges (c₁ ⁻¹' K)).componentCount = (G₂.deleteEdges (c₂ ⁻¹' K)).componentCount :=
  componentCount_eq_of_reachable_iff (by simp [hV])
    (reachable_deleteEdges_iff_of_monochromatic_reachable hV hreach K)

/-- **Monochromatic-component invariance for rainbow spanning trees**: if `G₁` and `G₂` are
finite multigraphs on the same vertex set whose monochromatic subgraphs `c₁ ⁻¹' {i}` and
`c₂ ⁻¹' {i}` induce the same reachability relation for every color `i` (without assuming
`c₁ '' E(G₁) = c₂ '' E(G₂)`), then `(G₁, c₁)` admits a rainbow spanning tree if and only if
`(G₂, c₂)` admits one. -/
theorem exists_isRainbowSpanningTree_iff_of_monochromatic_reachable {α : Type u} {β₁ : Type v}
    {β₂ : Type w} {ι : Type*} {G₁ : Graph α β₁} {G₂ : Graph α β₂} {c₁ : β₁ → ι} {c₂ : β₂ → ι}
    [Finite V(G₁)] [Finite E(G₁)] [Finite E(G₂)] (hV : V(G₁) = V(G₂))
    (hreach : ∀ i : ι, ∀ x y : α,
      (G₁.restrict (c₁ ⁻¹' {i})).Reachable x y ↔ (G₂.restrict (c₂ ⁻¹' {i})).Reachable x y) :
    (∃ T₁ : Graph α β₁, T₁.IsRainbowSpanningTree G₁ c₁) ↔
      (∃ T₂ : Graph α β₂, T₂.IsRainbowSpanningTree G₂ c₂) := by
  have _ : Finite V(G₂) := hV ▸ ‹Finite V(G₁)›
  by_cases hVne : V(G₁).Nonempty
  · have hV₂ne : V(G₂).Nonempty := hV ▸ hVne
    rw [G₁.exists_isRainbowSpanningTree_iff_deleteEdges_finset hVne c₁,
      G₂.exists_isRainbowSpanningTree_iff_deleteEdges_finset hV₂ne c₂]
    refine forall_congr' fun K ↦ ?_
    rw [componentCount_deleteEdges_eq_of_monochromatic_reachable hV hreach (K : Set ι)]
  · constructor <;> rintro ⟨T, hT⟩
    · exact absurd (hT.vertexSet_eq ▸ hT.isTree.connected.nonempty) hVne
    · exact absurd (hT.vertexSet_eq ▸ hT.isTree.connected.nonempty) (hV ▸ hVne)

end MonochromaticInvariance

/-! ### Non-Vacuity, Multigraph, and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- **Generic non-vacuity witness**: on any nontrivial vertex type `α` and nontrivial edge type
`β`, the two-edge banana multigraph `Graph.banana u v {e₁, e₂}` (`u ≠ v`, `e₁ ≠ e₂`) with constant
coloring fails to be globally rainbow, yet admits a rainbow spanning tree. -/
theorem exists_isRainbowSpanningTree_and_not_isRainbow (α : Type u) (β : Type v) [Nontrivial α]
    [Nontrivial β] :
    ∃ (G : Graph α β) (c : β → Fin 1) (T : Graph α β),
      ¬ G.IsRainbow c ∧ T.IsRainbowSpanningTree G c := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne α
  obtain ⟨e₁, e₂, he₁₂⟩ := exists_pair_ne β
  let G : Graph α β := Graph.banana u v {e₁, e₂}
  have hsub : ({e₁} : Set β) ⊆ E(G) := by simp [G]
  have hres : G.restrict {e₁} = Graph.banana u v {e₁} := Graph.ext (by simp [G]) fun f x y ↦ by
    simp only [restrict_isLink, G, banana_isLink, mem_singleton_iff]
    exact ⟨fun ⟨hf, _, hxy⟩ ↦ ⟨hf, hxy⟩, fun ⟨hf, hxy⟩ ↦ ⟨hf, hsub (by simp [hf]), hxy⟩⟩
  refine ⟨G, fun _ ↦ 0, G.restrict {e₁}, fun hR ↦ he₁₂ (hR (by simp [G]) (by simp [G]) rfl),
    ⟨(isSpanningTree_def _ _).mpr ⟨G.restrict_isSpanningSubgraph {e₁},
      hres ▸ isTree_banana_singleton huv e₁⟩,
      (isRainbow_restrict_of_subset hsub).mpr (injOn_singleton _ e₁)⟩⟩

private lemma connected_of_reachable_zero {β : Type*} {n : ℕ} {H : Graph (Fin (n + 1)) β}
    (hV : V(H) = Set.univ) (h0 : ∀ x : Fin (n + 1), H.Reachable 0 x) : H.Connected :=
  connected_iff_forall_reachable.mpr ⟨⟨0, hV ▸ trivial⟩, fun x y _ _ ↦ (h0 x).symm.trans (h0 y)⟩

private lemma isTree_restrict_pair_fin3 {β : Type*} {G : Graph (Fin 3) β}
    (hV : V(G) = Set.univ) {e₁ e₂ : β} (hne : e₁ ≠ e₂) (he₁ : e₁ ∈ E(G)) (he₂ : e₂ ∈ E(G))
    (hconn : (G.restrict {e₁, e₂}).Connected) : (G.restrict {e₁, e₂}).IsTree := by
  have hsub : ({e₁, e₂} : Set β) ⊆ E(G) := insert_subset he₁ (singleton_subset_iff.mpr he₂)
  have hfinE : Finite E(G.restrict {e₁, e₂}) := Set.Finite.to_subtype (by
    rw [edgeSet_restrict, inter_eq_right.mpr hsub]; exact (Set.finite_singleton e₂).insert e₁)
  refine (@isTree_iff_connected_and_ncard_vertexSet_eq _ _ (G.restrict {e₁, e₂})
    inferInstance hfinE).mpr ⟨hconn, ?_⟩
  rw [vertexSet_restrict, edgeSet_restrict, inter_eq_right.mpr hsub, hV, ncard_pair hne]; simp

/-- **Triangle witness**: on `K₃ = Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))` colored by
assigning `1` to `s(1, 2)` and `0` to `s(0, 1)` and `s(0, 2)`, `K₃` is connected and not globally
rainbow, yet admits the rainbow spanning tree `K₃.restrict {s(0, 1), s(1, 2)}`, while
`K₃.restrict {s(0, 1), s(0, 2)}` is a non-rainbow spanning tree. -/
theorem triangleGraph_non_rainbow_has_rainbowSpanningTree :
    let G : Graph (Fin 3) (Sym2 (Fin 3)) := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
    let c : Sym2 (Fin 3) → Fin 2 := fun e ↦ if e = s(1, 2) then 1 else 0
    let E₁ : Set (Sym2 (Fin 3)) := {s(0, 1), s(1, 2)}
    let E₂ : Set (Sym2 (Fin 3)) := {s(0, 1), s(0, 2)}
    G.Connected ∧ ¬ G.IsRainbow c ∧ (G.restrict E₁).IsRainbowSpanningTree G c ∧
      (G.restrict E₂).IsSpanningTree G ∧ ¬ (G.restrict E₂).IsRainbow c := by
  classical
  extract_lets G c E₁ E₂
  have h01 : G.IsLink s(0, 1) 0 1 := by simp [G]
  have h12 : G.IsLink s(1, 2) 1 2 := by simp [G]
  have h02 : G.IsLink s(0, 2) 0 2 := by simp [G]
  let T₁ := G.restrict E₁
  let T₂ := G.restrict E₂
  have hT₁_tree : T₁.IsTree := isTree_restrict_pair_fin3 (by simp [G]) (by decide) h01.edge_mem
    h12.edge_mem (connected_of_reachable_zero (n := 2) (by simp [G]) fun x ↦ by
      fin_cases x <;> [exact Reachable.refl (by simp [G]);
        exact (show T₁.IsLink s(0, 1) 0 1 from ⟨by simp [E₁], h01⟩).reachable;
        exact (show T₁.IsLink s(0, 1) 0 1 from ⟨by simp [E₁], h01⟩).reachable.trans
          (show T₁.IsLink s(1, 2) 1 2 from ⟨by simp [E₁], h12⟩).reachable])
  have hT₂_tree : T₂.IsTree := isTree_restrict_pair_fin3 (by simp [G]) (by decide) h01.edge_mem
    h02.edge_mem (connected_of_reachable_zero (n := 2) (by simp [G]) fun x ↦ by
      fin_cases x <;> [exact Reachable.refl (by simp [G]);
        exact (show T₂.IsLink s(0, 1) 0 1 from ⟨by simp [E₂], h01⟩).reachable;
        exact (show T₂.IsLink s(0, 2) 0 2 from ⟨by simp [E₂], h02⟩).reachable])
  refine ⟨connected_of_reachable_zero (n := 2) (by simp [G]) fun x ↦ by
      fin_cases x <;>
        [exact Reachable.refl (by simp [G]); exact h01.reachable; exact h02.reachable],
    fun hR ↦ absurd (hR h01.edge_mem h02.edge_mem (by decide : c s(0, 1) = c s(0, 2))) (by decide),
    ⟨(isSpanningTree_def _ _).mpr ⟨G.restrict_isSpanningSubgraph _, hT₁_tree⟩, ?_⟩,
    (isSpanningTree_def _ _).mpr ⟨G.restrict_isSpanningSubgraph _, hT₂_tree⟩,
    fun hR ↦ absurd (hR ⟨h01.edge_mem, by simp [E₂]⟩ ⟨h02.edge_mem, by simp [E₂]⟩
      (by decide : c s(0, 1) = c s(0, 2))) (by decide)⟩
  rw [isRainbow_restrict_of_subset fun e he ↦ by
    rcases he with rfl | rfl <;> [exact h01.edge_mem; exact h12.edge_mem]]
  rintro a (rfl | rfl) b (rfl | rfl) hab <;> simp_all [c]

example :
    let G : Graph (Fin 3) (Fin 3) :=
      { vertexSet := Set.univ, edgeSet := Set.univ
        IsLink := fun e x y ↦ (e = 0 ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) ∨
          (e ≠ 0 ∧ ((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)))
        isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ by aesop⟩
        eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h₁ h₂ ↦ by aesop
        edge_mem_iff_exists_isLink := fun e ↦
          ⟨fun _ ↦ by fin_cases e <;> [exact ⟨0, 1, by simp⟩; exact ⟨1, 2, by simp⟩;
            exact ⟨1, 2, by simp⟩], fun _ ↦ trivial⟩
        left_mem_of_isLink := fun _ _ _ _ ↦ trivial }
    let c : Fin 3 → Fin 2 := fun e ↦ if e = 2 then 1 else 0
    (G.restrict ({0, 2} : Set (Fin 3))).IsRainbowSpanningTree G c ∧
      (G.restrict ({0, 1} : Set (Fin 3))).IsSpanningTree G ∧
      ¬ (G.restrict ({0, 1} : Set (Fin 3))).IsRainbow c := by
  extract_lets G c
  let T₁ := G.restrict ({0, 2} : Set (Fin 3))
  let T₂ := G.restrict ({0, 1} : Set (Fin 3))
  have hT₁_tree : T₁.IsTree := isTree_restrict_pair_fin3 rfl (by decide : (0 : Fin 3) ≠ 2)
    (by simp [G]) (by simp [G]) (connected_of_reachable_zero (n := 2) (by simp [G]) fun x ↦ by
      fin_cases x <;> [exact Reachable.refl (by simp [G]);
        exact (show T₁.IsLink 0 0 1 from ⟨by simp, by simp [G]⟩).reachable;
        exact (show T₁.IsLink 0 0 1 from ⟨by simp, by simp [G]⟩).reachable.trans
          (show T₁.IsLink 2 1 2 from ⟨by simp, by simp [G]⟩).reachable])
  have hT₂_tree : T₂.IsTree := isTree_restrict_pair_fin3 rfl (by decide : (0 : Fin 3) ≠ 1)
    (by simp [G]) (by simp [G]) (connected_of_reachable_zero (n := 2) (by simp [G]) fun x ↦ by
      fin_cases x <;> [exact Reachable.refl (by simp [G]);
        exact (show T₂.IsLink 0 0 1 from ⟨by simp, by simp [G]⟩).reachable;
        exact (show T₂.IsLink 0 0 1 from ⟨by simp, by simp [G]⟩).reachable.trans
          (show T₂.IsLink 1 1 2 from ⟨by simp, by simp [G]⟩).reachable])
  refine ⟨⟨(isSpanningTree_def _ _).mpr ⟨G.restrict_isSpanningSubgraph _, hT₁_tree⟩, ?_⟩,
    (isSpanningTree_def _ _).mpr ⟨G.restrict_isSpanningSubgraph _, hT₂_tree⟩,
    fun hR ↦ absurd (hR (by simp [G]) (by simp [G]) (by decide : c 0 = c 1)) (by decide)⟩
  rw [isRainbow_restrict_of_subset (by simp [G])]
  rintro a (rfl | rfl) b (rfl | rfl) hab <;> simp_all [c]

/-- **Single-color-deletion sharpness witness on `K₄`**: on
`Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))` partitioned into two monochromatic spanning
paths—color `0` on `0 - 1 - 2 - 3` and color `1` on `1 - 3 - 0 - 2`—the graph is connected and
remains connected after deleting any single color class, yet admits no rainbow spanning tree,
explicitly violating Suzuki's partition and two-color deletion bounds and having maximum rainbow
forest size `2`. -/
theorem kFour_singleColorDelete_connected_no_rainbowSpanningTree :
    let G : Graph (Fin 4) (Sym2 (Fin 4)) := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
    let c : Sym2 (Fin 4) → Fin 2 := fun e ↦
      if e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3) then 0 else 1
    G.Connected ∧
      (∀ i : Fin 2, (G.deleteEdges (c ⁻¹' {i})).Connected) ∧
      (¬ ∃ T : Graph (Fin 4) (Sym2 (Fin 4)), T.IsRainbowSpanningTree G c) ∧
      (∃ P : Set (Set (Fin 4)), G.IsVertexPartition P ∧
        (c '' G.crossPartitionEdgeSet P).ncard < P.ncard - 1) ∧
      (∃ K : Finset (Fin 2),
        K.card + 1 < (G.deleteEdges (c ⁻¹' (K : Set (Fin 2)))).componentCount) ∧
      sSup (Set.ncard '' {I | I ⊆ E(G) ∧ (G.restrict I).IsForest ∧ Set.InjOn c I}) = 2 := by
  classical
  extract_lets G c
  have h01 : G.IsLink s(0, 1) 0 1 := by simp [G]
  have h12 : G.IsLink s(1, 2) 1 2 := by simp [G]
  have h23 : G.IsLink s(2, 3) 2 3 := by simp [G]
  have h13 : G.IsLink s(1, 3) 1 3 := by simp [G]
  have h30 : G.IsLink s(3, 0) 3 0 := by simp [G]
  have h02 : G.IsLink s(0, 2) 0 2 := by simp [G]
  have hdel1_conn : (G.deleteEdges (c ⁻¹' {1})).Connected :=
    connected_of_reachable_zero (n := 3) (by simp [G]) fun x ↦ by
      have l01 : (G.deleteEdges (c ⁻¹' {1})).IsLink s(0, 1) 0 1 := ⟨h01, by simp [c]⟩
      have l12 : (G.deleteEdges (c ⁻¹' {1})).IsLink s(1, 2) 1 2 := ⟨h12, by simp [c]⟩
      have l23 : (G.deleteEdges (c ⁻¹' {1})).IsLink s(2, 3) 2 3 := ⟨h23, by simp [c]⟩
      fin_cases x <;> [exact Reachable.refl (by simp [G]); exact l01.reachable;
        exact l01.reachable.trans l12.reachable;
        exact (l01.reachable.trans l12.reachable).trans l23.reachable]
  have hdel0_conn : (G.deleteEdges (c ⁻¹' {0})).Connected :=
    connected_of_reachable_zero (n := 3) (by simp [G]) fun x ↦ by
      have l02 : (G.deleteEdges (c ⁻¹' {0})).IsLink s(0, 2) 0 2 := ⟨h02, by simp [c]⟩
      have l30 : (G.deleteEdges (c ⁻¹' {0})).IsLink s(3, 0) 3 0 := ⟨h30, by simp [c]⟩
      have l13 : (G.deleteEdges (c ⁻¹' {0})).IsLink s(1, 3) 1 3 := ⟨h13, by simp [c]⟩
      fin_cases x <;> [exact Reachable.refl (by simp [G]);
        exact l30.symm.reachable.trans l13.symm.reachable; exact l02.reachable;
        exact l30.symm.reachable]
  have hdel_all : ∀ i : Fin 2, (G.deleteEdges (c ⁻¹' {i})).Connected := fun i ↦ by
    fin_cases i <;> [exact hdel0_conn; exact hdel1_conn]
  have hGconn : G.Connected := connected_iff_forall_reachable.mpr
    ⟨⟨0, by simp [G]⟩, fun x y hx hy ↦ (hdel0_conn.reachable (by simpa using hx)
      (by simpa using hy)).mono deleteEdges_le⟩
  have hV4 : V(G).ncard = 4 := by simp [G]
  have himg_le2 : ∀ S : Set (Sym2 (Fin 4)), (c '' S).ncard ≤ 2 := fun S ↦
    (Set.ncard_le_ncard (subset_univ _) Set.finite_univ).trans (by simp)
  have hnoT : ¬ ∃ T : Graph (Fin 4) (Sym2 (Fin 4)), T.IsRainbowSpanningTree G c := by
    rintro ⟨T, hT⟩
    have hlb := hT.ncard_vertexSet_sub_one_le_ncard_image (Set.toFinite _)
    have := himg_le2 E(G); omega
  let P : Set (Set (Fin 4)) := singleton '' V(G)
  have hP : G.IsVertexPartition P := G.isVertexPartition_singletons
  have hPcard : P.ncard = 4 := by rw [ncard_image_of_injective _ singleton_injective, hV4]
  have hP_viol : (c '' G.crossPartitionEdgeSet P).ncard < P.ncard - 1 := by
    have := himg_le2 (G.crossPartitionEdgeSet P); omega
  let K : Finset (Fin 2) := Finset.univ
  have hK_viol : K.card + 1 < (G.deleteEdges (c ⁻¹' (K : Set (Fin 2)))).componentCount := by
    have hdel_eq : G.deleteEdges (c ⁻¹' (K : Set (Fin 2))) = Graph.noEdge V(G) (Sym2 (Fin 4)) :=
      Graph.ext (by simp [G]) fun _ _ _ ↦ by simp [K, G]
    have hsum := (isForest_noEdge V(G) : (Graph.noEdge V(G) (Sym2 (Fin 4))).IsForest
      ).ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
    rw [vertexSet_noEdge, edgeSet_noEdge, hV4, ncard_empty, zero_add] at hsum
    rw [hdel_eq, ← hsum]
    have : K.card = 2 := by simp [K]
    omega
  have hsSup : sSup (Set.ncard '' {I | I ⊆ E(G) ∧ (G.restrict I).IsForest ∧ Set.InjOn c I}) =
      2 := by
    rw [G.sSup_rainbow_isForest_ncard_eq_sInf_isVertexPartition c]
    refine le_antisymm ?_ ?_
    · refine csInf_le (OrderBot.bddBelow _) ⟨P, hP, ?_⟩
      have himg_eq : c '' G.crossPartitionEdgeSet P = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun i ↦ by
          fin_cases i
          · exact ⟨s(0, 1), (G.mem_crossPartitionEdgeSet_iff_of_isLink h01).mpr
              fun S ⟨v, _, hv⟩ ⟨h0, h1⟩ ↦ absurd (hv ▸ h0 |>.trans (hv ▸ h1).symm) (by decide),
              by simp [c]⟩
          · exact ⟨s(1, 3), (G.mem_crossPartitionEdgeSet_iff_of_isLink h13).mpr
              fun S ⟨v, _, hv⟩ ⟨h1, h3⟩ ↦ absurd (hv ▸ h1 |>.trans (hv ▸ h3).symm) (by decide),
              by simp [c]⟩
      dsimp only; rw [hPcard, hV4, himg_eq]; simp
    · rw [← G.sSup_rainbow_isForest_ncard_eq_sInf_isVertexPartition c]
      refine le_csSup
        ((Set.Finite.subset Set.finite_univ fun _ _ ↦ trivial).image Set.ncard).bddAbove ?_
      let I₂ : Set (Sym2 (Fin 4)) := {s(0, 1), s(0, 2)}
      refine ⟨I₂, ⟨fun e he ↦ by
          rcases he with rfl | rfl <;> [exact h01.edge_mem; exact h02.edge_mem],
        isForest_def.mpr fun u w hw ↦ ?_, fun a ha b hb hab ↦ ?_⟩,
        ncard_pair (by decide : s((0 : Fin 4), 1) ≠ s(0, 2))⟩
      · have hnd : w.edges.Nodup := (Walk.isTrail_def w).mp hw.isTrail
        rcases w with _ | ⟨_, he₁, _ | ⟨_, he₂, _ | ⟨_, he₃, _⟩⟩⟩
        · exact hw.ne_nil rfl
        · have h1 := he₁.2; rcases he₁.1 with rfl | rfl <;> simp [G] at h1
        · rcases he₁.1 with rfl | rfl <;> rcases he₂.1 with rfl | rfl <;>
            [simp at hnd; skip; skip; simp at hnd] <;> simp [G] at he₁ he₂ <;> omega
        · rcases he₁.1 with rfl | rfl <;> rcases he₂.1 with rfl | rfl <;>
            rcases he₃.1 with rfl | rfl <;> simp_all
      · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [c]
  exact ⟨hGconn, hdel_all, hnoT, ⟨P, hP, hP_viol⟩, ⟨K, hK_viol⟩, hsSup⟩

/-- **Bridge-collision witness**: on the `3`-vertex path `0 - 1 - 2` whose two bridges have the
same color `0`, there is no rainbow spanning tree. -/
theorem pathThree_sameColorBridges_no_rainbowSpanningTree :
    let G : Graph (Fin 3) (Fin 2) :=
      { vertexSet := Set.univ, edgeSet := Set.univ
        IsLink := fun e x y ↦ (e = 0 ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) ∨
          (e = 1 ∧ ((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)))
        isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ by aesop⟩
        eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h₁ h₂ ↦ by aesop
        edge_mem_iff_exists_isLink := fun e ↦
          ⟨fun _ ↦ by fin_cases e <;> [exact ⟨0, 1, by simp⟩; exact ⟨1, 2, by simp⟩],
            fun _ ↦ trivial⟩
        left_mem_of_isLink := fun _ _ _ _ ↦ trivial }
    let c : Fin 2 → Fin 1 := fun _ ↦ 0
    G.Connected ∧ G.IsBridge 0 ∧ G.IsBridge 1 ∧
      ¬ ∃ T : Graph (Fin 3) (Fin 2), T.IsRainbowSpanningTree G c := by
  extract_lets G c
  have hGconn : G.Connected := connected_of_reachable_zero (n := 2) (by simp [G]) fun x ↦ by
    fin_cases x <;> [exact Reachable.refl (by simp [G]);
      exact (by simp [G] : G.IsLink 0 0 1).reachable;
      exact (by simp [G] : G.IsLink 0 0 1).reachable.trans (by simp [G] : G.IsLink 1 1 2).reachable]
  have hT : G.IsTree := (@isTree_iff_connected_and_ncard_vertexSet_eq _ _ G
    inferInstance inferInstance).mpr ⟨hGconn, by simp [G]⟩
  exact ⟨hGconn, hT.isForest.isBridge (by simp [G]), hT.isForest.isBridge (by simp [G]),
    G.not_exists_isRainbowSpanningTree_of_bridges (by decide : (0 : Fin 2) ≠ 1)
      (hT.isForest.isBridge (by simp [G])) (hT.isForest.isBridge (by simp [G])) rfl⟩

/-- **Empty-graph sharpness witness**: on `(⊥ : Graph α β)` (where `V(⊥) = ∅`), both the
bound-restricted `Finset` color-deletion condition (`K.card + 2 ≤ V(⊥).ncard`) and the
unrestricted `Finset` condition (`componentCount ≤ K.card + 1`) hold for all `K : Finset ι`, yet
`(⊥ : Graph α β)` admits no rainbow spanning tree. -/
theorem not_exists_isRainbowSpanningTree_bot {α : Type u} {β : Type v} {ι : Type w} (c : β → ι) :
    (∀ K : Finset ι, K.card + 2 ≤ V((⊥ : Graph α β)).ncard →
      ((⊥ : Graph α β).deleteEdges (c ⁻¹' (K : Set ι))).componentCount ≤ K.card + 1) ∧
    (∀ K : Finset ι,
      ((⊥ : Graph α β).deleteEdges (c ⁻¹' (K : Set ι))).componentCount ≤ K.card + 1) ∧
    ¬ ∃ T : Graph α β, T.IsRainbowSpanningTree (⊥ : Graph α β) c := by
  refine ⟨fun K hK ↦ by simp at hK, fun K ↦ ?_, fun ⟨T, hT⟩ ↦ ?_⟩
  · have hbot : (⊥ : Graph α β).deleteEdges (c ⁻¹' (K : Set ι)) = ⊥ :=
      Graph.ext (by simp) fun _ _ _ ↦ by simp
    rw [hbot, componentCount_bot]; exact Nat.zero_le _
  · obtain ⟨x, hx⟩ := hT.isTree.connected.nonempty
    rw [hT.vertexSet_eq, vertexSet_bot] at hx; exact hx

end Witnesses

end Graph
