/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Fragment
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Structure Connectivity, Substructure Connectivity, and Extra Vertex Connectivity

Reusable graph-theoretic infrastructure for `H`-structure connectivity `κ(G; H)`,
`H`-substructure connectivity `κ^s(G; H)`, and `g`-extra vertex connectivity `κ_g(G)` on simple
graphs, built on `SimpleGraph.IsVertexCut`, `SimpleGraph.vertexConnectivity`, and
`SimpleGraph.IsContained`.

## Main declarations

* Subgraph families and cuts: `SimpleGraph.subgraphSetVerts`,
  `SimpleGraph.encard_subgraphSetVerts_le_mul`, `SimpleGraph.IsSubgraphCut`,
  `SimpleGraph.IsStructureCut`, `SimpleGraph.IsSubstructureCut`, and their `_def`/`_iff` API.
* Structure and substructure connectivity: `SimpleGraph.structureConnectivity`,
  `SimpleGraph.substructureConnectivity`,
  `SimpleGraph.substructureConnectivity_le_structureConnectivity`,
  `SimpleGraph.substructureConnectivity_anti_right`, `SimpleGraph.Iso.structureConnectivity_eq`,
  `SimpleGraph.Iso.substructureConnectivity_eq`,
  `SimpleGraph.le_substructureConnectivity_of_vertexConnectivity`,
  `SimpleGraph.natCast_ceil_div_le_of_mul_ge`,
  `SimpleGraph.natCast_ceil_div_le_substructureConnectivity`.
* Extra vertex connectivity: `SimpleGraph.IsExtraVertexCut`,
  `SimpleGraph.extraVertexConnectivity`, `SimpleGraph.extraVertexConnectivity_mono`,
  `SimpleGraph.vertexConnectivity_le_extraVertexConnectivity`,
  `SimpleGraph.extraVertexConnectivity_zero_eq_vertexConnectivity`,
  `SimpleGraph.Iso.extraVertexConnectivity_eq`,
  `SimpleGraph.exists_neighborSet_subset_of_isVertexCut_of_lt_extraVertexConnectivity`,
  `SimpleGraph.exists_neighborSet_subset_of_isSubgraphCut_of_lt_extraVertexConnectivity`.
* Canonical structure graph helpers and covering bounds:
  `SimpleGraph.pathGraph_isContained_cycleGraph`, `SimpleGraph.encard_verts_le_of_isContained`,
  `SimpleGraph.encard_verts_le_card_of_isContained`, `SimpleGraph.encard_verts_eq_of_iso`,
  `SimpleGraph.encard_verts_le_of_isContained_starGraph`,
  `SimpleGraph.encard_verts_le_of_isContained_starGraph_fin`,
  `SimpleGraph.encard_verts_le_of_isContained_pathGraph`,
  `SimpleGraph.encard_verts_le_of_isContained_cycleGraph`,
  `SimpleGraph.encard_verts_eq_of_iso_top`,
  `SimpleGraph.encard_le_mul_encard_of_subset_subgraphSetVerts`,
  `SimpleGraph.isIndepSet_neighborSet_of_cliqueFree_three`,
  `SimpleGraph.encard_inter_le_one_of_isIndepSet_of_connected_of_encard_le_two`,
  `SimpleGraph.encard_inter_le_one_of_isIndepSet_of_iso_top`.
* Concrete evaluations: `SimpleGraph.extraVertexConnectivity_cycleGraph_four_zero`,
  `SimpleGraph.extraVertexConnectivity_cycleGraph_four_one`,
  `SimpleGraph.structureConnectivity_cycleGraph_four_pathGraph_two`,
  `SimpleGraph.substructureConnectivity_cycleGraph_four_pathGraph_two`.

## References

* Lina Ba, Heping Zhang, *The structure connectivity of Data Center Networks*, arXiv:2212.13003
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

universe u v w

variable {V : Type u} {W : Type v} {U : Type w} {G : SimpleGraph V} {H : SimpleGraph W}

/-! ### 1. Subgraph Sets and Structure / Substructure Cuts -/

private theorem encard_biUnion_le_mul {α : Type*} {β : Type*} {F : Set α} {f : α → Set β}
    {m : ℕ∞} (h : ∀ a ∈ F, (f a).encard ≤ m) :
    (⋃ a ∈ F, f a).encard ≤ m * F.encard := by
  classical
  by_cases hfin : F.Finite
  · rcases hfin.exists_finset_coe with ⟨s, rfl⟩
    clear hfin
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hsub : (⋃ x ∈ (↑(insert a s) : Set α), f x) = f a ∪ ⋃ x ∈ (↑s : Set α), f x := by
        ext y; simp
      rw [hsub, Finset.coe_insert, Set.encard_insert_of_notMem (by simpa using ha)]
      have h1 : (f a ∪ ⋃ x ∈ (↑s : Set α), f x).encard ≤
          (f a).encard + (⋃ x ∈ (↑s : Set α), f x).encard := Set.encard_union_le _ _
      have h2 : (f a).encard ≤ m := h a (by simp)
      have h3 : (⋃ x ∈ (↑s : Set α), f x).encard ≤ m * (↑s : Set α).encard :=
        ih fun x hx ↦ h x (by simp [hx])
      calc
        (f a ∪ ⋃ x ∈ (↑s : Set α), f x).encard
            ≤ (f a).encard + (⋃ x ∈ (↑s : Set α), f x).encard := h1
        _ ≤ m + m * (↑s : Set α).encard := add_le_add h2 h3
        _ = m * ((↑s : Set α).encard + 1) := by rw [mul_add, mul_one, add_comm]
  · have hinf : F.encard = ⊤ := Set.Infinite.encard_eq hfin
    rw [hinf]
    by_cases hm : m = 0
    · subst hm
      have hemp : (⋃ a ∈ F, f a) = ∅ := by
        ext y
        simp only [Set.mem_iUnion, exists_prop, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and]
        intro a ha hy
        have h0 : (f a).encard = 0 := le_antisymm (h a ha) bot_le
        rw [Set.encard_eq_zero] at h0
        rw [h0] at hy
        exact hy
      simp [hemp]
    · rw [ENat.mul_top hm]
      exact le_top

/-- The union of vertex sets of all subgraphs in a family `F : Set G.Subgraph`. -/
def subgraphSetVerts (F : Set G.Subgraph) : Set V :=
  ⋃ T ∈ F, T.verts

theorem subgraphSetVerts_def (F : Set G.Subgraph) :
    subgraphSetVerts F = ⋃ T ∈ F, T.verts := by rfl

@[simp, grind =]
theorem mem_subgraphSetVerts {F : Set G.Subgraph} {v : V} :
    v ∈ subgraphSetVerts F ↔ ∃ T ∈ F, v ∈ T.verts := by
  simp [subgraphSetVerts_def]

@[simp]
theorem subgraphSetVerts_empty : subgraphSetVerts (∅ : Set G.Subgraph) = ∅ := by
  ext v; simp

@[simp]
theorem subgraphSetVerts_singleton (T : G.Subgraph) :
    subgraphSetVerts ({T} : Set G.Subgraph) = T.verts := by
  ext v; simp

theorem subgraphSetVerts_insert (T : G.Subgraph) (F : Set G.Subgraph) :
    subgraphSetVerts (insert T F) = T.verts ∪ subgraphSetVerts F := by
  ext v; simp

theorem subgraphSetVerts_mono {F₁ F₂ : Set G.Subgraph} (h : F₁ ⊆ F₂) :
    subgraphSetVerts F₁ ⊆ subgraphSetVerts F₂ := by
  intro v hv
  rcases mem_subgraphSetVerts.1 hv with ⟨T, hTF, hvT⟩
  exact mem_subgraphSetVerts.2 ⟨T, h hTF, hvT⟩

/-- If every subgraph in `F` has at most `m` vertices, then the union of their vertex sets has
cardinality at most `m * F.encard`. -/
theorem encard_subgraphSetVerts_le_mul {F : Set G.Subgraph} {m : ℕ∞}
    (h : ∀ T ∈ F, T.verts.encard ≤ m) :
    (subgraphSetVerts F).encard ≤ m * F.encard :=
  encard_biUnion_le_mul h

/-- A family `F` of subgraphs of `G` is a **subgraph cut** of `G` if deleting all vertices in `F`
leaves a nonempty remainder and forms a vertex cutset of `G`. -/
def IsSubgraphCut (G : SimpleGraph V) (F : Set G.Subgraph) : Prop :=
  (subgraphSetVerts F)ᶜ.Nonempty ∧ G.IsVertexCut (subgraphSetVerts F)

theorem isSubgraphCut_def (G : SimpleGraph V) (F : Set G.Subgraph) :
    G.IsSubgraphCut F ↔
      (subgraphSetVerts F)ᶜ.Nonempty ∧ G.IsVertexCut (subgraphSetVerts F) := Iff.rfl

theorem isSubgraphCut_iff (G : SimpleGraph V) (F : Set G.Subgraph) :
    G.IsSubgraphCut F ↔
      (subgraphSetVerts F)ᶜ.Nonempty ∧ G.IsVertexCut (subgraphSetVerts F) := Iff.rfl

theorem IsSubgraphCut.compl_nonempty {F : Set G.Subgraph} (h : G.IsSubgraphCut F) :
    (subgraphSetVerts F)ᶜ.Nonempty := h.1

theorem IsSubgraphCut.isVertexCut {F : Set G.Subgraph} (h : G.IsSubgraphCut F) :
    G.IsVertexCut (subgraphSetVerts F) := h.2

theorem IsSubgraphCut.not_preconnected_or_subsingleton {F : Set G.Subgraph}
    (h : G.IsSubgraphCut F) :
    ¬ (G.induce (subgraphSetVerts F)ᶜ).Preconnected ∨
      Subsingleton ↑((subgraphSetVerts F)ᶜ : Set V) :=
  (isVertexCut_iff_not_preconnected_or_subsingleton G _).1 h.2

/-- A family `F` of subgraphs of `G` is an **`H`-structure cut** of `G` if it is a subgraph cut
whose members are all isomorphic to `H`. -/
def IsStructureCut (G : SimpleGraph V) (H : SimpleGraph W) (F : Set G.Subgraph) : Prop :=
  G.IsSubgraphCut F ∧ ∀ T ∈ F, Nonempty (T.coe ≃g H)

theorem isStructureCut_def (G : SimpleGraph V) (H : SimpleGraph W) (F : Set G.Subgraph) :
    G.IsStructureCut H F ↔ G.IsSubgraphCut F ∧ ∀ T ∈ F, Nonempty (T.coe ≃g H) := Iff.rfl

theorem isStructureCut_iff (G : SimpleGraph V) (H : SimpleGraph W) (F : Set G.Subgraph) :
    G.IsStructureCut H F ↔ G.IsSubgraphCut F ∧ ∀ T ∈ F, Nonempty (T.coe ≃g H) := Iff.rfl

theorem IsStructureCut.isSubgraphCut {F : Set G.Subgraph} (h : G.IsStructureCut H F) :
    G.IsSubgraphCut F := h.1

/-- A family `F` of subgraphs of `G` is an **`H`-substructure cut** of `G` if it is a subgraph cut
whose members are all connected subgraphs contained in `H`. -/
def IsSubstructureCut (G : SimpleGraph V) (H : SimpleGraph W) (F : Set G.Subgraph) : Prop :=
  G.IsSubgraphCut F ∧ ∀ T ∈ F, T.Connected ∧ T.coe ⊑ H

theorem isSubstructureCut_def (G : SimpleGraph V) (H : SimpleGraph W) (F : Set G.Subgraph) :
    G.IsSubstructureCut H F ↔ G.IsSubgraphCut F ∧ ∀ T ∈ F, T.Connected ∧ T.coe ⊑ H := Iff.rfl

theorem isSubstructureCut_iff (G : SimpleGraph V) (H : SimpleGraph W) (F : Set G.Subgraph) :
    G.IsSubstructureCut H F ↔ G.IsSubgraphCut F ∧ ∀ T ∈ F, T.Connected ∧ T.coe ⊑ H := Iff.rfl

theorem IsSubstructureCut.isSubgraphCut {F : Set G.Subgraph} (h : G.IsSubstructureCut H F) :
    G.IsSubgraphCut F := h.1

/-- When `H` is connected, every `H`-structure cut is an `H`-substructure cut. -/
theorem IsStructureCut.isSubstructureCut {F : Set G.Subgraph}
    (h : G.IsStructureCut H F) (hH : H.Connected) :
    G.IsSubstructureCut H F := by
  refine ⟨h.1, fun T hTF ↦ ?_⟩
  obtain ⟨e⟩ := h.2 T hTF
  exact ⟨Subgraph.connected_iff'.2 (e.connected_iff.2 hH), e.isContained⟩

/-- Substructure cuts are monotone in the pattern graph under subgraph containment. -/
theorem IsSubstructureCut.mono_right {H' : SimpleGraph U} {F : Set G.Subgraph}
    (h : G.IsSubstructureCut H F) (hHH' : H ⊑ H') :
    G.IsSubstructureCut H' F :=
  ⟨h.1, fun T hTF ↦ ⟨(h.2 T hTF).1, (h.2 T hTF).2.trans hHH'⟩⟩

/-! ### 2. Structure and Substructure Connectivity -/

/-- The **`H`-structure connectivity** `κ(G; H)` of `G`, defined as the minimum cardinality
(in `ℕ∞`) of an `H`-structure cut of `G`. -/
noncomputable def structureConnectivity (G : SimpleGraph V) (H : SimpleGraph W) : ℕ∞ :=
  ⨅ (F : Set G.Subgraph) (_ : G.IsStructureCut H F), F.encard

theorem structureConnectivity_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.structureConnectivity H =
      ⨅ (F : Set G.Subgraph) (_ : G.IsStructureCut H F), F.encard := by rfl

/-- The **`H`-substructure connectivity** `κ^s(G; H)` of `G`, defined as the minimum cardinality
(in `ℕ∞`) of an `H`-substructure cut of `G`. -/
noncomputable def substructureConnectivity (G : SimpleGraph V) (H : SimpleGraph W) : ℕ∞ :=
  ⨅ (F : Set G.Subgraph) (_ : G.IsSubstructureCut H F), F.encard

theorem substructureConnectivity_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.substructureConnectivity H =
      ⨅ (F : Set G.Subgraph) (_ : G.IsSubstructureCut H F), F.encard := by rfl

theorem structureConnectivity_le_encard {F : Set G.Subgraph} (h : G.IsStructureCut H F) :
    G.structureConnectivity H ≤ F.encard := by rw [structureConnectivity_def]; exact iInf₂_le F h

theorem substructureConnectivity_le_encard {F : Set G.Subgraph} (h : G.IsSubstructureCut H F) :
    G.substructureConnectivity H ≤ F.encard := by
  rw [substructureConnectivity_def]; exact iInf₂_le F h

theorem le_structureConnectivity_iff {k : ℕ∞} :
    k ≤ G.structureConnectivity H ↔
      ∀ F : Set G.Subgraph, G.IsStructureCut H F → k ≤ F.encard := by
  rw [structureConnectivity_def, le_iInf₂_iff]

theorem le_substructureConnectivity_iff {k : ℕ∞} :
    k ≤ G.substructureConnectivity H ↔
      ∀ F : Set G.Subgraph, G.IsSubstructureCut H F → k ≤ F.encard := by
  rw [substructureConnectivity_def, le_iInf₂_iff]

/-- For connected `H`, substructure connectivity does not exceed structure connectivity. -/
theorem substructureConnectivity_le_structureConnectivity (hH : H.Connected) :
    G.substructureConnectivity H ≤ G.structureConnectivity H :=
  le_structureConnectivity_iff.2 fun _ hF ↦
    substructureConnectivity_le_encard (hF.isSubstructureCut hH)

/-- Substructure connectivity is antitone in the pattern graph under subgraph containment. -/
theorem substructureConnectivity_anti_right {H' : SimpleGraph U} (hHH' : H ⊑ H') :
    G.substructureConnectivity H' ≤ G.substructureConnectivity H :=
  le_substructureConnectivity_iff.2 fun _ hF ↦
    substructureConnectivity_le_encard (hF.mono_right hHH')

private def subgraphMapIso {G' : SimpleGraph U} (e : G ≃g G') (T : G.Subgraph) :
    T.coe ≃g (T.map e.toHom).coe where
  toFun x := ⟨e x.val, Set.mem_image_of_mem e x.property⟩
  invFun y := ⟨e.symm y.val, by
    rcases y.property with ⟨v, hv, hve⟩
    simpa [← hve] using hv⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := by
    intro a b
    constructor
    · rintro ⟨u, v, huv, hua, hvb⟩
      have ha : u = a.val := e.injective hua
      have hb : v = b.val := e.injective hvb
      simpa [ha, hb] using huv
    · intro hab
      exact ⟨a.val, b.val, hab, rfl, rfl⟩

private theorem subgraphMap_injective {G' : SimpleGraph U} (e : G ≃g G') :
    Function.Injective (Subgraph.map e.toHom : G.Subgraph → G'.Subgraph) := by
  intro T₁ T₂ h
  have h1 : (T₁.map e.toHom).map e.symm.toHom = (T₂.map e.toHom).map e.symm.toHom :=
    congrArg (Subgraph.map e.symm.toHom) h
  simpa [← Subgraph.map_comp] using h1

private theorem subgraphSetVerts_image_map {G' : SimpleGraph U} (e : G ≃g G')
    (F : Set G.Subgraph) :
    subgraphSetVerts (Subgraph.map e.toHom '' F) = e '' subgraphSetVerts F := by
  ext y
  simp only [mem_subgraphSetVerts, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨T, hTF, rfl⟩, ⟨x, hxT, rfl⟩⟩
    exact ⟨x, ⟨T, hTF, hxT⟩, rfl⟩
  · rintro ⟨x, ⟨T, hTF, hxT⟩, rfl⟩
    exact ⟨T.map e.toHom, ⟨T, hTF, rfl⟩, ⟨x, hxT, rfl⟩⟩

private theorem isSubgraphCut_image_map_iff {G' : SimpleGraph U} (e : G ≃g G')
    (F : Set G.Subgraph) :
    G'.IsSubgraphCut (Subgraph.map e.toHom '' F) ↔ G.IsSubgraphCut F := by
  rw [isSubgraphCut_def, isSubgraphCut_def, subgraphSetVerts_image_map, e.isVertexCut_iff]
  refine and_congr_left fun _ ↦ ?_
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨e.symm y, fun h ↦ hy ⟨e.symm y, h, e.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx⟩
    exact ⟨e x, fun ⟨u, hu, hux⟩ ↦ hx (e.injective hux ▸ hu)⟩

private theorem isStructureCut_image_map_iff {G' : SimpleGraph U} (e : G ≃g G')
    (H : SimpleGraph W) (F : Set G.Subgraph) :
    G'.IsStructureCut H (Subgraph.map e.toHom '' F) ↔ G.IsStructureCut H F := by
  rw [isStructureCut_def, isStructureCut_def, isSubgraphCut_image_map_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h T hTF
    obtain ⟨φ⟩ := h (T.map e.toHom) ⟨T, hTF, rfl⟩
    exact ⟨(subgraphMapIso e T).trans φ⟩
  · rintro h _ ⟨T, hTF, rfl⟩
    obtain ⟨φ⟩ := h T hTF
    exact ⟨(subgraphMapIso e T).symm.trans φ⟩

private theorem isSubstructureCut_image_map_iff {G' : SimpleGraph U} (e : G ≃g G')
    (H : SimpleGraph W) (F : Set G.Subgraph) :
    G'.IsSubstructureCut H (Subgraph.map e.toHom '' F) ↔ G.IsSubstructureCut H F := by
  rw [isSubstructureCut_def, isSubstructureCut_def, isSubgraphCut_image_map_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h T hTF
    obtain ⟨hc, hsub⟩ := h (T.map e.toHom) ⟨T, hTF, rfl⟩
    have φ := subgraphMapIso e T
    exact ⟨Subgraph.connected_iff'.2 (φ.connected_iff.2 (Subgraph.connected_iff'.1 hc)),
      φ.isContained.trans hsub⟩
  · rintro h _ ⟨T, hTF, rfl⟩
    obtain ⟨hc, hsub⟩ := h T hTF
    have φ := subgraphMapIso e T
    exact ⟨Subgraph.connected_iff'.2 (φ.connected_iff.1 (Subgraph.connected_iff'.1 hc)),
      φ.symm.isContained.trans hsub⟩

namespace Iso

/-- Isomorphic graphs have equal `H`-structure connectivity. -/
theorem structureConnectivity_eq {G' : SimpleGraph U} (e : G ≃g G') (H : SimpleGraph W) :
    G'.structureConnectivity H = G.structureConnectivity H := by
  apply le_antisymm
  · refine le_structureConnectivity_iff.2 fun F hF ↦ ?_
    have hF' : G'.IsStructureCut H (Subgraph.map e.toHom '' F) :=
      (isStructureCut_image_map_iff e H F).2 hF
    simpa [(subgraphMap_injective e).encard_image] using structureConnectivity_le_encard hF'
  · refine le_structureConnectivity_iff.2 fun F hF ↦ ?_
    have hF' : G.IsStructureCut H (Subgraph.map e.symm.toHom '' F) :=
      (isStructureCut_image_map_iff e.symm H F).2 hF
    simpa [(subgraphMap_injective e.symm).encard_image] using structureConnectivity_le_encard hF'

/-- Isomorphic graphs have equal `H`-substructure connectivity. -/
theorem substructureConnectivity_eq {G' : SimpleGraph U} (e : G ≃g G') (H : SimpleGraph W) :
    G'.substructureConnectivity H = G.substructureConnectivity H := by
  apply le_antisymm
  · refine le_substructureConnectivity_iff.2 fun F hF ↦ ?_
    have hF' : G'.IsSubstructureCut H (Subgraph.map e.toHom '' F) :=
      (isSubstructureCut_image_map_iff e H F).2 hF
    simpa [(subgraphMap_injective e).encard_image] using substructureConnectivity_le_encard hF'
  · refine le_substructureConnectivity_iff.2 fun F hF ↦ ?_
    have hF' : G.IsSubstructureCut H (Subgraph.map e.symm.toHom '' F) :=
      (isSubstructureCut_image_map_iff e.symm H F).2 hF
    simpa [(subgraphMap_injective e.symm).encard_image] using
      substructureConnectivity_le_encard hF'

end Iso

/-- If every connected subgraph contained in `H` has at most `m` vertices, then every
`H`-substructure cut `F` satisfies `G.vertexConnectivity ≤ m * F.encard`. -/
theorem vertexConnectivity_le_mul_encard_of_isSubstructureCut {F : Set G.Subgraph} {m : ℕ∞}
    (hF : G.IsSubstructureCut H F)
    (hm : ∀ T : G.Subgraph, T.Connected → T.coe ⊑ H → T.verts.encard ≤ m) :
    G.vertexConnectivity ≤ m * F.encard :=
  hF.isSubgraphCut.isVertexCut.vertexConnectivity_le.trans
    (encard_subgraphSetVerts_le_mul fun T hTF ↦ hm T (hF.2 T hTF).1 (hF.2 T hTF).2)

/-- General lower bound on `H`-substructure connectivity via `G.vertexConnectivity`. -/
theorem le_substructureConnectivity_of_vertexConnectivity {m r : ℕ∞}
    (hm : ∀ T : G.Subgraph, T.Connected → T.coe ⊑ H → T.verts.encard ≤ m)
    (hr : ∀ k : ℕ∞, k < r → m * k < G.vertexConnectivity) :
    r ≤ G.substructureConnectivity H := by
  rw [le_substructureConnectivity_iff]
  intro F hF
  by_contra! hlt
  exact (hr F.encard hlt).not_ge (vertexConnectivity_le_mul_encard_of_isSubstructureCut hF hm)

/-- Ceiling-division arithmetic helper in `ℕ∞`: for positive `m`, if `a ≤ m * k` then
`(a + m - 1) / m ≤ k`. -/
theorem natCast_ceil_div_le_of_mul_ge {a m : ℕ} {k : ℕ∞} (hm : 0 < m)
    (h : (a : ℕ∞) ≤ (m : ℕ∞) * k) : (((a + m - 1) / m : ℕ) : ℕ∞) ≤ k := by
  cases k with
  | top => exact le_top
  | coe c =>
    have hac : a ≤ m * c := by exact_mod_cast h
    have hdiv : (a + m - 1) / m ≤ c := by
      have hlt : a + m - 1 < m * (c + 1) := by
        have hmul : m * (c + 1) = m * c + m := Nat.mul_succ m c
        omega
      exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hm).2 (by simpa [Nat.mul_comm] using hlt))
    exact_mod_cast hdiv

/-- Finite ceiling-division lower bound: if `a ≤ G.vertexConnectivity` and every connected
subgraph contained in `H` has at most `m > 0` vertices, then `⌈a / m⌉ ≤ κ^s(G; H)`. -/
theorem natCast_ceil_div_le_substructureConnectivity {a m : ℕ} (hm : 0 < m)
    (hconn : (a : ℕ∞) ≤ G.vertexConnectivity)
    (hbound : ∀ T : G.Subgraph, T.Connected → T.coe ⊑ H → T.verts.encard ≤ m) :
    (((a + m - 1) / m : ℕ) : ℕ∞) ≤ G.substructureConnectivity H := by
  rw [le_substructureConnectivity_iff]
  intro F hF
  exact natCast_ceil_div_le_of_mul_ge hm
    (hconn.trans (vertexConnectivity_le_mul_encard_of_isSubstructureCut hF hbound))

/-! ### 3. `g`-Extra Vertex Connectivity -/

/-- A vertex set `S` is a **`g`-extra vertex cut** of `G` if `G - S` is not preconnected and every
connected component of `G - S` has at least `g + 1` vertices. -/
def IsExtraVertexCut (G : SimpleGraph V) (g : ℕ) (S : Set V) : Prop :=
  ¬ (G.induce Sᶜ).Preconnected ∧
    ∀ C : (G.induce Sᶜ).ConnectedComponent, (g + 1 : ℕ∞) ≤ C.supp.encard

theorem isExtraVertexCut_def (G : SimpleGraph V) (g : ℕ) (S : Set V) :
    G.IsExtraVertexCut g S ↔
      ¬ (G.induce Sᶜ).Preconnected ∧
        ∀ C : (G.induce Sᶜ).ConnectedComponent, (g + 1 : ℕ∞) ≤ C.supp.encard := Iff.rfl

theorem isExtraVertexCut_iff (G : SimpleGraph V) (g : ℕ) (S : Set V) :
    G.IsExtraVertexCut g S ↔
      ¬ (G.induce Sᶜ).Preconnected ∧
        ∀ C : (G.induce Sᶜ).ConnectedComponent, (g + 1 : ℕ∞) ≤ C.supp.encard := Iff.rfl

theorem IsExtraVertexCut.isVertexCut {g : ℕ} {S : Set V} (h : G.IsExtraVertexCut g S) :
    G.IsVertexCut S :=
  (isVertexCut_iff_not_preconnected_or_subsingleton G S).2 (Or.inl h.1)

theorem IsExtraVertexCut.compl_nonempty {g : ℕ} {S : Set V} (h : G.IsExtraVertexCut g S) :
    Sᶜ.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  apply h.1
  intro a
  exfalso
  have ha : a.val ∈ (∅ : Set V) := by simpa [hemp] using a.property
  exact ha

/-- The **`g`-extra vertex connectivity** `κ_g(G)` of `G`, defined as the minimum cardinality in
`ℕ∞` of a `g`-extra vertex cut of `G`. -/
noncomputable def extraVertexConnectivity (G : SimpleGraph V) (g : ℕ) : ℕ∞ :=
  ⨅ (S : Set V) (_ : G.IsExtraVertexCut g S), S.encard

theorem extraVertexConnectivity_def (G : SimpleGraph V) (g : ℕ) :
    G.extraVertexConnectivity g = ⨅ (S : Set V) (_ : G.IsExtraVertexCut g S), S.encard := by rfl

theorem extraVertexConnectivity_le_encard {g : ℕ} {S : Set V} (h : G.IsExtraVertexCut g S) :
    G.extraVertexConnectivity g ≤ S.encard := by
  rw [extraVertexConnectivity_def]
  exact iInf₂_le S h

theorem le_extraVertexConnectivity_iff {g : ℕ} {k : ℕ∞} :
    k ≤ G.extraVertexConnectivity g ↔ ∀ S : Set V, G.IsExtraVertexCut g S → k ≤ S.encard := by
  rw [extraVertexConnectivity_def, le_iInf₂_iff]

/-- Extra vertex connectivity is monotone in the parameter `g`. -/
theorem extraVertexConnectivity_mono {g₁ g₂ : ℕ} (h : g₁ ≤ g₂) :
    G.extraVertexConnectivity g₁ ≤ G.extraVertexConnectivity g₂ := by
  refine le_extraVertexConnectivity_iff.2 fun S hS ↦ extraVertexConnectivity_le_encard ?_
  refine ⟨hS.1, fun C ↦ le_trans ?_ (hS.2 C)⟩
  exact_mod_cast Nat.add_le_add_right h 1

/-- Ordinary vertex connectivity is at most `g`-extra vertex connectivity for every `g`. -/
theorem vertexConnectivity_le_extraVertexConnectivity (G : SimpleGraph V) (g : ℕ) :
    G.vertexConnectivity ≤ G.extraVertexConnectivity g :=
  le_extraVertexConnectivity_iff.2 fun _ hS ↦ hS.isVertexCut.vertexConnectivity_le

/-- On a finite non-complete graph, `0`-extra vertex connectivity equals vertex connectivity. -/
theorem extraVertexConnectivity_zero_eq_vertexConnectivity [Finite V] (hne : G ≠ ⊤) :
    G.extraVertexConnectivity 0 = G.vertexConnectivity := by
  apply le_antisymm
  · obtain ⟨S, hcard, hnp⟩ := exists_isVertexCut_encard_eq_vertexConnectivity hne
    have hcut : G.IsExtraVertexCut 0 S := by
      refine ⟨hnp, fun C ↦ ?_⟩
      simpa using Set.one_le_encard_iff_nonempty.2 C.nonempty_supp
    exact (extraVertexConnectivity_le_encard hcut).trans hcard.le
  · exact vertexConnectivity_le_extraVertexConnectivity G 0

private def isoInduceComplLocal {G' : SimpleGraph U} (e : G ≃g G') (S : Set V) :
    G.induce Sᶜ ≃g G'.induce (e '' S)ᶜ where
  toFun x := ⟨e x.val, fun ⟨_, hu, hux⟩ ↦ x.property (e.injective hux ▸ hu)⟩
  invFun y := ⟨e.symm y.val, fun h ↦ y.property ⟨e.symm y.val, h, e.apply_symm_apply y.val⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := e.map_adj_iff

private theorem supp_map_iso_eq {G₁ : SimpleGraph V} {G₂ : SimpleGraph U} (φ : G₁ ≃g G₂)
    (C : G₁.ConnectedComponent) :
    (C.map φ.toHom).supp = φ '' C.supp := by
  induction C using ConnectedComponent.ind with
  | h x =>
    ext y
    constructor
    · intro hy
      refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      have hy' : G₂.connectedComponentMk y = G₂.connectedComponentMk (φ x) := by
        simpa [ConnectedComponent.map_mk] using hy
      change G₁.connectedComponentMk (φ.symm y) = G₁.connectedComponentMk x
      rw [ConnectedComponent.eq] at hy' ⊢
      exact φ.reachable_iff.1 (by simpa using hy')
    · rintro ⟨z, hz, rfl⟩
      have hz' : G₁.connectedComponentMk z = G₁.connectedComponentMk x := hz
      change G₂.connectedComponentMk (φ z) =
        ConnectedComponent.map φ.toHom (G₁.connectedComponentMk x)
      rw [ConnectedComponent.map_mk, ConnectedComponent.eq]
      exact φ.reachable_iff.2 (ConnectedComponent.eq.1 hz')

private theorem isExtraVertexCut_image_iff {G' : SimpleGraph U} (e : G ≃g G') (g : ℕ)
    (S : Set V) :
    G'.IsExtraVertexCut g (e '' S) ↔ G.IsExtraVertexCut g S := by
  let φ := isoInduceComplLocal e S
  have hpre : (G'.induce (e '' S)ᶜ).Preconnected ↔ (G.induce Sᶜ).Preconnected := by
    constructor
    · intro h a b
      exact φ.reachable_iff.1 (h (φ a) (φ b))
    · intro h a b
      simpa using φ.reachable_iff.2 (h (φ.symm a) (φ.symm b))
  rw [isExtraVertexCut_def, isExtraVertexCut_def, hpre]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h C
    have hC := h (C.map φ.toHom)
    rwa [supp_map_iso_eq φ C, φ.injective.encard_image] at hC
  · intro h D
    have hD := h (D.map φ.symm.toHom)
    rwa [supp_map_iso_eq φ.symm D, φ.symm.injective.encard_image] at hD

namespace Iso

/-- Isomorphic graphs have equal `g`-extra vertex connectivity. -/
theorem extraVertexConnectivity_eq {G' : SimpleGraph U} (e : G ≃g G') (g : ℕ) :
    G'.extraVertexConnectivity g = G.extraVertexConnectivity g := by
  apply le_antisymm
  · refine le_extraVertexConnectivity_iff.2 fun S hS ↦ ?_
    have hS' : G'.IsExtraVertexCut g (e '' S) := (isExtraVertexCut_image_iff e g S).2 hS
    simpa [e.injective.encard_image] using extraVertexConnectivity_le_encard hS'
  · refine le_extraVertexConnectivity_iff.2 fun S hS ↦ ?_
    have hS' : G.IsExtraVertexCut g (e.symm '' S) := (isExtraVertexCut_image_iff e.symm g S).2 hS
    simpa [e.symm.injective.encard_image] using extraVertexConnectivity_le_encard hS'

end Iso

/-- If a vertex cutset `S` leaves a nonempty remainder and has cardinality strictly less than the
`1`-extra vertex connectivity `κ_1(G)`, then `G - S` contains an isolated vertex, i.e. some vertex
`u ∈ Sᶜ` satisfies `G.neighborSet u ⊆ S`. -/
theorem exists_neighborSet_subset_of_isVertexCut_of_lt_extraVertexConnectivity {S : Set V}
    (hS : G.IsVertexCut S) (hne : Sᶜ.Nonempty) (hlt : S.encard < G.extraVertexConnectivity 1) :
    ∃ u ∈ Sᶜ, G.neighborSet u ⊆ S := by
  rcases (isVertexCut_iff_not_preconnected_or_subsingleton G S).1 hS with hnp | hsub
  · have hnot : ¬ G.IsExtraVertexCut 1 S := fun hcut ↦
      hlt.not_ge (extraVertexConnectivity_le_encard hcut)
    rw [isExtraVertexCut_def] at hnot
    push Not at hnot
    obtain ⟨C, hClt⟩ := hnot hnp
    have hCle : C.supp.encard ≤ 1 := by
      have h2 : C.supp.encard < (2 : ℕ∞) := by simpa [one_add_one_eq_two] using hClt
      exact Order.le_of_lt_add_one (by simpa [one_add_one_eq_two] using h2)
    have hCsub : C.supp.Subsingleton := Set.encard_le_one_iff_subsingleton.1 hCle
    obtain ⟨x, hxC⟩ := C.nonempty_supp
    refine ⟨x.val, x.property, fun v hv ↦ ?_⟩
    by_contra hv'
    have hadj : (G.induce Sᶜ).Adj x ⟨v, hv'⟩ := hv
    have hreach : (G.induce Sᶜ).Reachable x ⟨v, hv'⟩ := hadj.reachable
    have hyC : (⟨v, hv'⟩ : ↑(Sᶜ : Set V)) ∈ C.supp := by
      change (G.induce Sᶜ).connectedComponentMk ⟨v, hv'⟩ = C
      rw [← hxC, ConnectedComponent.eq]
      exact hreach.symm
    have hxy : x = ⟨v, hv'⟩ := hCsub hxC hyC
    exact hv.ne (congrArg Subtype.val hxy)
  · obtain ⟨u, hu⟩ := hne
    refine ⟨u, hu, fun v hv ↦ ?_⟩
    by_contra hv'
    have heq : (⟨u, hu⟩ : ↑(Sᶜ : Set V)) = ⟨v, hv'⟩ := hsub.elim _ _
    exact hv.ne (congrArg Subtype.val heq)

/-- Subgraph-cut corollary: any subgraph cut `F` with `(subgraphSetVerts F).encard < κ_1(G)` traps
all neighbors of some vertex outside `subgraphSetVerts F`. -/
theorem exists_neighborSet_subset_of_isSubgraphCut_of_lt_extraVertexConnectivity
    {F : Set G.Subgraph} (hF : G.IsSubgraphCut F)
    (hlt : (subgraphSetVerts F).encard < G.extraVertexConnectivity 1) :
    ∃ u ∈ (subgraphSetVerts F)ᶜ, G.neighborSet u ⊆ subgraphSetVerts F :=
  exists_neighborSet_subset_of_isVertexCut_of_lt_extraVertexConnectivity
    hF.isVertexCut hF.compl_nonempty hlt

/-! ### 4. Canonical Structure Graph Helpers and Covering Bounds -/

/-- Every path graph `P_k` is contained in the cycle graph `C_k`. -/
theorem pathGraph_isContained_cycleGraph {k : ℕ} : pathGraph k ⊑ cycleGraph k :=
  IsContained.of_le pathGraph_le_cycleGraph

/-- If a subgraph `T` is contained in `H`, then `T.verts.encard ≤ ENat.card W`. -/
theorem encard_verts_le_of_isContained {T : G.Subgraph} (h : T.coe ⊑ H) :
    T.verts.encard ≤ ENat.card W := by
  obtain ⟨f⟩ := h
  rw [← ENat.card_coe_set_eq]
  exact ENat.card_le_card_of_injective f.injective

/-- If a subgraph `T` is contained in a finite graph `H`, then
`T.verts.encard ≤ Fintype.card W`. -/
theorem encard_verts_le_card_of_isContained [Fintype W] {T : G.Subgraph} (h : T.coe ⊑ H) :
    T.verts.encard ≤ Fintype.card W := by
  rw [← ENat.card_eq_coe_fintype_card]
  exact encard_verts_le_of_isContained h

/-- If a subgraph `T` is isomorphic to `H`, then `T.verts.encard = ENat.card W`. -/
theorem encard_verts_eq_of_iso {T : G.Subgraph} (e : T.coe ≃g H) :
    T.verts.encard = ENat.card W := by
  rw [← ENat.card_coe_set_eq]
  exact ENat.card_congr e.toEquiv

theorem encard_verts_le_of_isContained_starGraph {T : G.Subgraph} {r : W}
    (h : T.coe ⊑ starGraph r) : T.verts.encard ≤ ENat.card W :=
  encard_verts_le_of_isContained h

theorem encard_verts_le_of_isContained_starGraph_fin {T : G.Subgraph} {k : ℕ} {r : Fin k}
    (h : T.coe ⊑ starGraph r) : T.verts.encard ≤ k := by
  simpa using encard_verts_le_card_of_isContained h

theorem encard_verts_le_of_isContained_pathGraph {T : G.Subgraph} {k : ℕ}
    (h : T.coe ⊑ pathGraph k) : T.verts.encard ≤ k := by
  simpa using encard_verts_le_card_of_isContained h

theorem encard_verts_le_of_isContained_cycleGraph {T : G.Subgraph} {k : ℕ}
    (h : T.coe ⊑ cycleGraph k) : T.verts.encard ≤ k := by
  simpa using encard_verts_le_card_of_isContained h

theorem encard_verts_eq_of_iso_top {T : G.Subgraph} {k : ℕ}
    (e : T.coe ≃g (⊤ : SimpleGraph (Fin k))) : T.verts.encard = k := by
  simpa [ENat.card_eq_coe_fintype_card] using encard_verts_eq_of_iso e

/-- General covering bound: if a target vertex set `A` is covered by `subgraphSetVerts F` and each
member `T ∈ F` meets `A` in at most `c` vertices, then `A.encard ≤ c * F.encard`. -/
theorem encard_le_mul_encard_of_subset_subgraphSetVerts {F : Set G.Subgraph} {A : Set V}
    {c : ℕ∞} (hcov : A ⊆ subgraphSetVerts F)
    (hcap : ∀ T ∈ F, (T.verts ∩ A).encard ≤ c) :
    A.encard ≤ c * F.encard := by
  have hsub : A ⊆ ⋃ T ∈ F, T.verts ∩ A := by
    intro v hv
    rcases mem_subgraphSetVerts.1 (hcov hv) with ⟨T, hTF, hvT⟩
    exact Set.mem_biUnion hTF ⟨hvT, hv⟩
  exact (Set.encard_le_encard hsub).trans (encard_biUnion_le_mul hcap)

/-- In a triangle-free graph, the open neighborhood of every vertex is an independent set. -/
theorem isIndepSet_neighborSet_of_cliqueFree_three {u : V} (h : G.CliqueFree 3) :
    G.IsIndepSet (G.neighborSet u) := by
  classical
  intro v hv w hw hne hadj
  refine h ({u, v, w} : Finset V) ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first
      | exact (hxy rfl).elim | exact hv | exact hv.symm | exact hw | exact hw.symm
      | exact hadj | exact hadj.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hne
    · simp [hv.ne, hw.ne]

/-- A connected subgraph on at most two vertices intersects any independent set in at most one
vertex. -/
theorem encard_inter_le_one_of_isIndepSet_of_connected_of_encard_le_two {A : Set V}
    {T : G.Subgraph} (hA : G.IsIndepSet A) (hT : T.Connected) (hcard : T.verts.encard ≤ 2) :
    (T.verts ∩ A).encard ≤ 1 := by
  classical
  rw [Set.encard_le_one_iff_subsingleton]
  intro u ⟨huT, huA⟩ v ⟨hvT, hvA⟩
  by_contra huv
  have hfin : T.verts.Finite := Set.finite_of_encard_le_coe hcard
  have hsub : ({u, v} : Finset V) ⊆ hfin.toFinset := by
    intro x hx; rw [Set.Finite.mem_toFinset]
    rcases by simpa using hx with rfl | rfl <;> assumption
  have hcard_fin : hfin.toFinset.card ≤ ({u, v} : Finset V).card := by
    rw [Finset.card_pair huv]
    have h1 : (hfin.toFinset.card : ℕ∞) = T.verts.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    exact_mod_cast (h1.trans_le hcard)
  have heq : ({u, v} : Set V) = T.verts := by
    have hfeq := Finset.eq_of_subset_of_card_le hsub hcard_fin
    simpa [Set.Finite.coe_toFinset] using congrArg (fun s : Finset V ↦ (s : Set V)) hfeq
  obtain ⟨w⟩ := hT ⟨u, huT⟩ ⟨v, hvT⟩
  cases w with
  | nil => exact huv rfl
  | @cons _ x _ hux _ =>
    have hxmem : x.val ∈ ({u, v} : Set V) := heq.symm ▸ x.property
    rcases hxmem with hxu | hxv
    · exact hux.ne (Subtype.ext hxu.symm)
    · have hadj : G.Adj u v := hxv ▸ T.adj_sub hux
      exact hA huA hvA huv hadj

/-- A clique subgraph intersects any independent set in at most one vertex. -/
theorem encard_inter_le_one_of_isIndepSet_of_iso_top {A : Set V} {T : G.Subgraph}
    (hA : G.IsIndepSet A) (e : T.coe ≃g (⊤ : SimpleGraph W)) :
    (T.verts ∩ A).encard ≤ 1 := by
  rw [Set.encard_le_one_iff_subsingleton]
  intro u ⟨huT, huA⟩ v ⟨hvT, hvA⟩
  by_contra huv
  have hne : e ⟨u, huT⟩ ≠ e ⟨v, hvT⟩ := fun h ↦ huv (congrArg Subtype.val (e.injective h))
  have hadj : T.coe.Adj ⟨u, huT⟩ ⟨v, hvT⟩ := e.map_rel_iff.1 hne
  exact hA huA hvA huv (T.adj_sub hadj)

/-! ### 5. Concrete Evaluations on `C_4` -/

/-- The `0`-extra vertex connectivity of `C_4` is `2`. -/
theorem extraVertexConnectivity_cycleGraph_four_zero :
    (cycleGraph 4).extraVertexConnectivity 0 = 2 := by
  have hne : cycleGraph 4 ≠ ⊤ := by
    rw [ne_eq, cycleGraph_eq_top_iff]
    omega
  rw [extraVertexConnectivity_zero_eq_vertexConnectivity hne, isEnd_cycleGraph_four.1]

/-- The `1`-extra vertex connectivity of `C_4` is `⊤` (no vertex cut leaves every component of
order at least `2`). -/
theorem extraVertexConnectivity_cycleGraph_four_one :
    (cycleGraph 4).extraVertexConnectivity 1 = ⊤ := by
  rw [eq_top_iff, le_extraVertexConnectivity_iff]
  intro S hS
  exfalso
  have hnp : ¬ ((cycleGraph 4).induce Sᶜ).Preconnected := hS.1
  rw [Preconnected] at hnp
  push Not at hnp
  obtain ⟨a, b, hab⟩ := hnp
  let C₁ := ((cycleGraph 4).induce Sᶜ).connectedComponentMk a
  let C₂ := ((cycleGraph 4).induce Sᶜ).connectedComponentMk b
  have hCne : C₁ ≠ C₂ := fun heq ↦ hab (ConnectedComponent.eq.1 heq)
  have hdisj : Disjoint C₁.supp C₂.supp :=
    Set.disjoint_left.2 fun _ hx1 hx2 ↦ hCne (hx1.symm.trans hx2)
  have h1 : (2 : ℕ∞) ≤ C₁.supp.encard := by simpa [one_add_one_eq_two] using hS.2 C₁
  have h2 : (2 : ℕ∞) ≤ C₂.supp.encard := by simpa [one_add_one_eq_two] using hS.2 C₂
  have hunion : (4 : ℕ∞) ≤ (C₁.supp ∪ C₂.supp).encard := by
    rw [Set.encard_union_eq hdisj]
    have hsum : (2 : ℕ∞) + 2 ≤ C₁.supp.encard + C₂.supp.encard := add_le_add h1 h2
    have h4 : (4 : ℕ∞) = (2 : ℕ∞) + 2 := by norm_cast
    exact h4.le.trans hsum
  have hcompl : (4 : ℕ∞) ≤ (Sᶜ).encard := by
    have hle : (C₁.supp ∪ C₂.supp).encard ≤ (Set.univ : Set ↑(Sᶜ : Set (Fin 4))).encard :=
      Set.encard_le_encard (Set.subset_univ _)
    rw [Set.encard_univ, ENat.card_coe_set_eq] at hle
    exact hunion.trans hle
  have htot : S.encard + (Sᶜ).encard = 4 := by
    rw [Set.encard_add_encard_compl, ENat.card_eq_coe_fintype_card]; simp
  have hS0 : S.encard = 0 := by
    have hle : S.encard + 4 ≤ 0 + 4 := by
      calc S.encard + 4 ≤ S.encard + (Sᶜ).encard := add_le_add le_rfl hcompl
        _ = 0 + 4 := by rw [htot, zero_add]
    exact le_antisymm ((ENat.add_le_add_iff_right (by simp)).1 hle) bot_le
  have hSemp : S = ∅ := Set.encard_eq_zero.1 hS0
  apply hS.1
  intro x y
  obtain ⟨w⟩ := preconnected_cycleGraph (n := 4) x.val y.val
  exact ⟨w.induce Sᶜ fun z _ ↦ by simp [hSemp]⟩

private theorem not_isVertexCut_pair_of_adj_cycleGraph_four {u v : Fin 4}
    (hadj : (cycleGraph 4).Adj u v) : ¬ (cycleGraph 4).IsVertexCut ({u, v} : Set (Fin 4)) := by
  have hmem_u2 : u + 2 ∈ ({u, v} : Set (Fin 4))ᶜ := by
    revert hadj; fin_cases u <;> fin_cases v <;> decide
  have hmem_v2 : v + 2 ∈ ({u, v} : Set (Fin 4))ᶜ := by
    revert hadj; fin_cases u <;> fin_cases v <;> decide
  have hadj2 : (cycleGraph 4).Adj (u + 2) (v + 2) := by
    revert hadj; fin_cases u <;> fin_cases v <;> decide
  have hne2 : u + 2 ≠ v + 2 := hadj2.ne
  have hcases : ∀ x : Fin 4, x ∈ ({u, v} : Set (Fin 4))ᶜ → x = u + 2 ∨ x = v + 2 := by
    intro x; revert hadj
    fin_cases u <;> fin_cases v <;> fin_cases x <;> decide
  rw [isVertexCut_def, connected_iff]
  push Not
  refine ⟨⟨fun a b ↦ ?_, ⟨⟨u + 2, hmem_u2⟩⟩⟩,
    ⟨⟨u + 2, hmem_u2⟩, ⟨v + 2, hmem_v2⟩, fun h ↦ hne2 (congrArg Subtype.val h)⟩⟩
  rcases hcases a.val a.property with ha | ha <;> rcases hcases b.val b.property with hb | hb
  · exact Subtype.ext (ha.trans hb.symm) ▸ Reachable.refl a
  · exact Adj.reachable (show (cycleGraph 4).Adj a.val b.val by rw [ha, hb]; exact hadj2)
  · exact Adj.reachable (show (cycleGraph 4).Adj a.val b.val by rw [ha, hb]; exact hadj2.symm)
  · exact Subtype.ext (ha.trans hb.symm) ▸ Reachable.refl a

private theorem two_le_substructureConnectivity_cycleGraph_four_pathGraph_two :
    2 ≤ (cycleGraph 4).substructureConnectivity (pathGraph 2) := by
  rw [le_substructureConnectivity_iff]
  intro F hF
  by_contra! hlt
  have hFle : F.encard ≤ 1 :=
    Order.le_of_lt_add_one (by simpa [one_add_one_eq_two] using hlt)
  have hsub : F.Subsingleton := Set.encard_le_one_iff_subsingleton.1 hFle
  rcases F.eq_empty_or_nonempty with rfl | ⟨T, hTF⟩
  · have hvc : (cycleGraph 4).vertexConnectivity ≤ (∅ : Set (Fin 4)).encard := by
      simpa using hF.isSubgraphCut.isVertexCut.vertexConnectivity_le
    rw [isEnd_cycleGraph_four.1, Set.encard_empty] at hvc
    exact absurd hvc (by decide)
  · have hFeq : F = {T} := Set.Subset.antisymm (fun X hXF ↦ hsub hXF hTF)
      (Set.singleton_subset_iff.2 hTF)
    have hverts : subgraphSetVerts F = T.verts := by rw [hFeq, subgraphSetVerts_singleton]
    have hTcard : T.verts.encard ≤ 2 := encard_verts_le_of_isContained_pathGraph (hF.2 T hTF).2
    have hvc : (2 : ℕ∞) ≤ T.verts.encard := by
      have h1 := hF.isSubgraphCut.isVertexCut.vertexConnectivity_le
      rwa [hverts, isEnd_cycleGraph_four.1] at h1
    obtain ⟨u, v, huv, hTverts⟩ := Set.encard_eq_two.1 (le_antisymm hTcard hvc)
    have hadj : (cycleGraph 4).Adj u v := by
      have huT : u ∈ T.verts := by simp [hTverts]
      have hvT : v ∈ T.verts := by simp [hTverts]
      obtain ⟨w⟩ := (hF.2 T hTF).1 ⟨u, huT⟩ ⟨v, hvT⟩
      cases w with
      | nil => exact (huv rfl).elim
      | @cons _ x _ hux _ =>
        have hxmem : x.val ∈ ({u, v} : Set (Fin 4)) := hTverts ▸ x.property
        rcases hxmem with hxu | hxv
        · exact (hux.ne (Subtype.ext hxu.symm)).elim
        · exact hxv ▸ T.adj_sub hux
    have hcut : (cycleGraph 4).IsVertexCut ({u, v} : Set (Fin 4)) := by
      simpa [hverts, hTverts] using hF.isSubgraphCut.isVertexCut
    exact not_isVertexCut_pair_of_adj_cycleGraph_four hadj hcut

private def subgraphOfAdjIsoPathTwo [DecidableEq V] {u v : V} (hadj : G.Adj u v) :
    (G.subgraphOfAdj hadj).coe ≃g pathGraph 2 where
  toFun x := if x.val = u then 0 else 1
  invFun i := if i = 0 then ⟨u, by simp⟩ else ⟨v, by simp⟩
  left_inv x := by
    rcases (show x.val = u ∨ x.val = v by simpa using x.property) with hx | hx
    · ext; simp [hx]
    · ext; simp [hx, hadj.ne.symm]
  right_inv i := by
    fin_cases i
    · simp
    · simp [hadj.ne.symm]
  map_rel_iff' := by
    intro a b
    have hne : u ≠ v := hadj.ne
    rcases (show a.val = u ∨ a.val = v by simpa using a.property) with ha | ha <;>
      rcases (show b.val = u ∨ b.val = v by simpa using b.property) with hb | hb
    · simp [ha, hb, hne.symm]
    · simp [ha, hb, hne.symm, pathGraph_adj, subgraphOfAdj_adj]
    · simp [ha, hb, hne, hne.symm, pathGraph_adj, subgraphOfAdj_adj]
    · simp [ha, hb, hne, hne.symm]

/-- The `P_2`-structure connectivity of `C_4` is `2`. -/
theorem structureConnectivity_cycleGraph_four_pathGraph_two :
    (cycleGraph 4).structureConnectivity (pathGraph 2) = 2 := by
  apply le_antisymm
  · have h01 : (cycleGraph 4).Adj 0 1 := by decide
    have h12 : (cycleGraph 4).Adj 1 2 := by decide
    let T₁ := (cycleGraph 4).subgraphOfAdj h01
    let T₂ := (cycleGraph 4).subgraphOfAdj h12
    have hverts : subgraphSetVerts ({T₁, T₂} : Set (cycleGraph 4).Subgraph) = {0, 1, 2} := by
      ext x
      simp only [subgraphSetVerts_insert, subgraphSetVerts_singleton, Set.mem_union,
        subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff, T₁, T₂]
      tauto
    have hcut : (cycleGraph 4).IsStructureCut (pathGraph 2) {T₁, T₂} := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · refine ⟨3, ?_⟩; rw [hverts]; decide
      · rw [isVertexCut_iff_not_preconnected_or_subsingleton, hverts]
        have h3 : ∀ z : Fin 4, z ∈ ({0, 1, 2} : Set (Fin 4))ᶜ → z = 3 := by
          intro z; fin_cases z <;> decide
        exact Or.inr ⟨fun a b ↦ Subtype.ext ((h3 a.val a.property).trans
            (h3 b.val b.property).symm)⟩
      · rintro T (rfl | rfl)
        · exact ⟨subgraphOfAdjIsoPathTwo h01⟩
        · exact ⟨subgraphOfAdjIsoPathTwo h12⟩
    have hcard : ({T₁, T₂} : Set (cycleGraph 4).Subgraph).encard ≤ 2 := by
      calc
        ({T₁, T₂} : Set (cycleGraph 4).Subgraph).encard
            ≤ ({T₂} : Set (cycleGraph 4).Subgraph).encard + 1 := Set.encard_insert_le {T₂} T₁
        _ = 2 := by simp [one_add_one_eq_two]
    exact (structureConnectivity_le_encard hcut).trans hcard
  · exact two_le_substructureConnectivity_cycleGraph_four_pathGraph_two.trans
      (substructureConnectivity_le_structureConnectivity (connected_pathGraph_add_one 1))

/-- The `P_2`-substructure connectivity of `C_4` is `2`. -/
theorem substructureConnectivity_cycleGraph_four_pathGraph_two :
    (cycleGraph 4).substructureConnectivity (pathGraph 2) = 2 := by
  apply le_antisymm
  · have hle := substructureConnectivity_le_structureConnectivity (G := cycleGraph 4)
      (connected_pathGraph_add_one 1)
    exact hle.trans structureConnectivity_cycleGraph_four_pathGraph_two.le
  · exact two_le_substructureConnectivity_cycleGraph_four_pathGraph_two

end SimpleGraph
