/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S9
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S6
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S10Translation4
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S4b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.OArcCircuit
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.S81
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S7b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S8Core
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.CircleMove
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.EdgeLens

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Bridge

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S710


/-!
# Graph Minors XIV – Section 10: The Main Proof ((10.1), (4.1), and (1.1))

This file formalizes Section 10 ("The Main Proof", pages 49–50), Section 4 ((4.1), page 30), and
Section 1 ((1.1), pages 24–25) of N. Robertson and P. D. Seymour,
*Graph Minors. XIV. Extending an embedding*, J. Combin. Theory Ser. B **65** (1995) 23–50:

- `isHPathWithEnds_mono`, `spanEmbedding_mono`, `isDrawingEye_mono`: monotonicity of `H`-paths,
  span embeddings, and eyes under subgraph inclusion `G₀ ≤ G`.
- `bridge_step_10_1` and `theorem_10_1` ((10.1), pages 49–50): proved by induction on
  `|V(G)| + |E(G)|` using bridges of `H` in `G`, `(9.6)` (`theorem_9_6` with `π = 2`), `(8.1)`
  (`Theorem81Statement`), `(6.1)` (`theorem_6_1`), `(6.5)` (`theorem_6_5`), and `(7.3)`
  (`theorem_7_3`) to glue the modified arrangement `α*` inside `Δ` with `α` outside `Δ`.
- `theorem_4_1` ((4.1), page 30): the main theorem of Graph Minors XIV, proved by setting `β = 12`
  in `theorem_10_1`.
- `theorem_1_1` ((1.1), pages 24–25): the simplified special case for 4-connected graphs and
  subdivisions of simple 3-connected graphs in non-spherical surfaces without boundary of
  representativity `≥ 209`, deduced from `theorem_4_1`.
-/

@[expose] public section

namespace PaperLib.GraphMinor.GM14

open Set Topology Graph PaperLib.GraphMinor.Surface PaperLib.GraphMinor.GM06
    PaperLib.GraphMinor.GM09 PaperLib.GraphMinor.GM10
  PaperLib.GraphMinor.GM11 Hypergraph

universe u v w

variable {S : Type u} [TopologicalSpace S] [T2Space S]

/-! ## Monotonicity of `H`-Paths, Span Embeddings, and Eyes -/

omit [T2Space S] in
/-- Monotonicity of `IsHPathWithEnds` with respect to ambient graph inclusion `G₀ ≤ G`. -/
theorem isHPathWithEnds_mono {α : Type v} {β : Type w}
    {G₀ G H₀ P : Graph α β} {a b : α} (hG₀ : G₀ ≤ G)
    (hP : IsHPathWithEnds G₀ H₀ P a b) :
    IsHPathWithEnds G H₀ P a b :=
  ⟨hP.1.trans hG₀, ⟨hP.2.1.1.trans hG₀, hP.2.1.2⟩, hP.2.2⟩

/-- Extending a `SpanEmbedding H' G₀` along `G₀ ≤ G` to a `SpanEmbedding H' G`. -/
@[nolint defsWithUnderscore] def spanEmbedding_mono {α : Type v} {β : Type w} {H' : Drawing S}
    {G₀ G : Graph α β}
    (hG₀ : G₀ ≤ G) (η₀ : SpanEmbedding H' G₀) : SpanEmbedding H' G where
  imageGraph := η₀.imageGraph
  vMap := η₀.vMap
  eMap := η₀.eMap
  imageGraph_le := η₀.imageGraph_le.trans hG₀
  bijOn_v := η₀.bijOn_v
  bijOn_e := η₀.bijOn_e
  inc_iff := η₀.inc_iff

omit [T2Space S] in
/-- If `r` is an eye of `H'` in `G₀ ≤ G` with respect to `T'`, then `r` is also an eye of `H'` in
`G` with respect to `T'`. -/
theorem isDrawingEye_mono {α : Type v} {β : Type w}
    {G₀ G : Graph α β} (hG₀ : G₀ ≤ G) {H' : Drawing S} (η₀ : SpanEmbedding H' G₀)
    {θ' : ℕ} {T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))} {r : Set S}
    (heye : IsDrawingEye G₀ H' η₀ θ' T' r) :
    IsDrawingEye G H' (spanEmbedding_mono hG₀ η₀) θ' T' r := by
  obtain ⟨hr, C, a, b, c, d, P₁, P₂, hC, hCs, hCU, ha, hb, hc, hd, hnodup, hord, hfree,
    hdisj, hP₁, hP₂⟩ := heye
  exact ⟨hr, C, a, b, c, d, P₁, P₂, hC, hCs, hCU, ha, hb, hc, hd, hnodup, hord, hfree,
    hdisj, isHPathWithEnds_mono hG₀ hP₁, isHPathWithEnds_mono hG₀ hP₂⟩

/-! ## Bridge Decomposition Lemmas -/

/-- If `C` is a connected component of `deleteVertices G V(H_sub)` and `u', v' ∈ V(H_sub)` are
distinct vertices linked in `G` by edges `e₁, e₂` to vertices `x₁, x₂ ∈ V(C)`, then there is an
`H_sub`-path `P` in `G` with ends `u'` and `v'`. -/
theorem exists_isHPathWithEnds_of_component_attachments {α : Type v} {β : Type w}
    {G H_sub C : Graph α β}
    (hH : H_sub ≤ G) (hC : C ∈ graphComponents (deleteVertices G V(H_sub)))
    {u' v' x₁ x₂ : α} {e₁ e₂ : β}
    (hu' : u' ∈ V(H_sub)) (hv' : v' ∈ V(H_sub)) (huv' : u' ≠ v')
    (hx₁ : x₁ ∈ V(C)) (hx₂ : x₂ ∈ V(C))
    (he₁ : G.IsLink e₁ u' x₁) (he₂ : G.IsLink e₂ x₂ v') :
    ∃ P : Graph α β, IsHPathWithEnds G H_sub P u' v' := by
  have hC_del : C ≤ deleteVertices G V(H_sub) := hC.1
  have hdel_G : deleteVertices G V(H_sub) ≤ G := deleteVertices_le G V(H_sub)
  have hC_G : C ≤ G := hC_del.trans hdel_G
  have hVC_disj : ∀ w ∈ V(C), w ∉ V(H_sub) := fun w hw =>
    (hC_del.vertexSet_mono hw).2
  obtain ⟨W₀⟩ := hC.2.1.2 x₁ hx₁ x₂ hx₂
  obtain ⟨W, hW_sim, _, _⟩ := exists_isSimple_subwalk W₀
  obtain ⟨W_G, hWG_sup, hWG_ed⟩ := exists_walk_up_of_le hC_G W
  let W_full : GraphWalk G u' v' :=
    GraphWalk.cons he₁ (W_G.append (GraphWalk.cons he₂ (GraphWalk.nil he₂.right_mem)))
  have hWf_sup : W_full.support = u' :: (W.support ++ [v']) := by
    simp [W_full, GraphWalk.support_append, hWG_sup]
  have hWf_ed : W_full.edges = e₁ :: (W.edges ++ [e₂]) := by
    simp [W_full, GraphWalk.edges_append, hWG_ed]
  have hu'_not_W : u' ∉ W.support := fun h =>
    hVC_disj u' (W.mem_vertexSet_of_mem_support h) hu'
  have hv'_not_W : v' ∉ W.support := fun h =>
    hVC_disj v' (W.mem_vertexSet_of_mem_support h) hv'
  have hWf_sim : W_full.IsSimple := by
    unfold GraphWalk.IsSimple
    rw [hWf_sup, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨hu'_not_W, huv'⟩
    · rw [List.nodup_append]
      refine ⟨hW_sim, List.nodup_singleton v', fun z hz w hw hzw => ?_⟩
      simp only [List.mem_singleton] at hw
      subst hw hzw
      exact hv'_not_W hz
  let P := walkSubgraph W_full
  refine ⟨P, hH, isGraphPathWithEnds_walkSubgraph hWf_sim, huv', hu', hv', ?_, ?_⟩
  · rw [vertexSet_walkSubgraph]
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, hWf_sup, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | hzW | rfl, hzH⟩
      · exact Or.inl rfl
      · exact False.elim (hVC_disj z (W.mem_vertexSet_of_mem_support hzW) hzH)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hu'⟩
      · exact ⟨Or.inr (Or.inr rfl), hv'⟩
  · rw [edgeSet_walkSubgraph]
    refine Set.disjoint_left.mpr fun e heP heH => ?_
    simp only [mem_ofPred_eq, hWf_ed, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at heP
    rcases heP with rfl | heW | rfl
    · have hlinkH : H_sub.IsLink e u' x₁ := (hH.isLink_iff heH).mpr he₁
      exact hVC_disj x₁ hx₁ hlinkH.right_mem
    · have heC : e ∈ E(C) := walk_edges_subset_edgeSet W e heW
      have he_del : e ∈ E(deleteVertices G V(H_sub)) := hC_del.edgeSet_mono heC
      obtain ⟨w₁, w₂, hlink_del⟩ := exists_isLink_of_mem_edgeSet he_del
      have hlink_G : G.IsLink e w₁ w₂ := hlink_del.mono hdel_G
      have hlink_H : H_sub.IsLink e w₁ w₂ := (hH.isLink_iff heH).mpr hlink_G
      exact hlink_del.left_mem.2 hlink_H.left_mem
    · have hlinkH : H_sub.IsLink e x₂ v' := (hH.isLink_iff heH).mpr he₂
      exact hVC_disj x₂ hx₂ hlinkH.left_mem

/-- If `B` is a bridge of `H_sub` in `G` and `u', v' ∈ V(B) ∩ V(H_sub)` are distinct, then there is
an `H_sub`-path `P` in `G` with ends `u'` and `v'`. -/
theorem exists_isHPathWithEnds_of_isBridge {α : Type v} {β : Type w}
    {G H_sub B : Graph α β}
    (hB : IsBridge G H_sub B) {u' v' : α}
    (hu'B : u' ∈ V(B)) (hv'B : v' ∈ V(B))
    (hu'H : u' ∈ V(H_sub)) (hv'H : v' ∈ V(H_sub)) (huv' : u' ≠ v') :
    ∃ P : Graph α β, IsHPathWithEnds G H_sub P u' v' := by
  rcases hB.2.2 with ⟨e, he, w₁, _, w₂, _, hlink_w, hVB, _⟩ | ⟨C, hC, hVB, _⟩
  · rw [hVB] at hu'B hv'B
    have hlink : G.IsLink e u' v' := by
      rcases hu'B with rfl | rfl <;> rcases hv'B with rfl | rfl
      · exact False.elim (huv' rfl)
      · exact hlink_w
      · exact hlink_w.symm
      · exact False.elim (huv' rfl)
    let W : GraphWalk G u' v' := GraphWalk.cons hlink (GraphWalk.nil hlink.right_mem)
    have hW_sup : W.support = [u', v'] := rfl
    have hW_ed : W.edges = [e] := rfl
    have hW_sim : W.IsSimple := by
      unfold GraphWalk.IsSimple
      rw [hW_sup]
      simp [huv']
    refine ⟨walkSubgraph W, hB.1, isGraphPathWithEnds_walkSubgraph hW_sim, huv', hu'H, hv'H, ?_, ?_⟩
    · rw [vertexSet_walkSubgraph, hW_sup]
      ext z
      simp only [mem_inter_iff, mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
        mem_insert_iff, mem_singleton_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, h.elim (fun h₁ => h₁ ▸ hu'H) (fun h₂ => h₂ ▸ hv'H)⟩⟩
    · rw [edgeSet_walkSubgraph, hW_ed]
      refine Set.disjoint_left.mpr fun f hfP hfH => ?_
      simp only [mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hfP
      subst hfP
      exact he.2 hfH
  · rw [hVB] at hu'B hv'B
    have hVC_disj : ∀ w ∈ V(C), w ∉ V(H_sub) := fun w hw => (hC.1.vertexSet_mono hw).2
    have hu'E : ∃ e₁ ∈ E(G), ∃ x₁ ∈ V(C), G.IsLink e₁ x₁ u' := by
      rcases hu'B with hu'C | ⟨_, h⟩
      · exact False.elim (hVC_disj u' hu'C hu'H)
      · exact h
    have hv'E : ∃ e₂ ∈ E(G), ∃ x₂ ∈ V(C), G.IsLink e₂ x₂ v' := by
      rcases hv'B with hv'C | ⟨_, h⟩
      · exact False.elim (hVC_disj v' hv'C hv'H)
      · exact h
    obtain ⟨e₁, _, x₁, hx₁, hlink₁⟩ := hu'E
    obtain ⟨e₂, _, x₂, hx₂, hlink₂⟩ := hv'E
    exact exists_isHPathWithEnds_of_component_attachments hB.1 hC hu'H hv'H huv' hx₁ hx₂
      hlink₁.symm hlink₂

/-- For any component `C` of `deleteVertices G V(H_sub)`, the subgraph `B` formed by `C` and its
attachment edges to `V(H_sub)` is a bridge (`IsBridge G H_sub B`). -/
private theorem isBridge_of_component {α : Type v} {β : Type w}
    {G H_sub C : Graph α β} (hH : H_sub ≤ G)
    (hC : C ∈ graphComponents (deleteVertices G V(H_sub))) :
    let V_B := V(C) ∪ {v ∈ V(H_sub) | ∃ e ∈ E(G), ∃ u ∈ V(C), G.IsLink e u v}
    let E_B := E(C) ∪ {e ∈ E(G) | ∃ u ∈ V(C), ∃ v ∈ V(H_sub), G.IsLink e u v}
    let B := (G.induce V_B).restrict E_B
    IsBridge G H_sub B ∧ V(B) = V_B ∧ E(B) = E_B := by
  intro V_B E_B B
  have hC_del : C ≤ deleteVertices G V(H_sub) := hC.1
  have hdel_G : deleteVertices G V(H_sub) ≤ G := deleteVertices_le G V(H_sub)
  have hC_G : C ≤ G := hC_del.trans hdel_G
  have hVB_sub : V_B ⊆ V(G) := by
    rintro v (hvC | ⟨hvH, _⟩)
    · exact hC_G.vertexSet_mono hvC
    · exact hH.vertexSet_mono hvH
  have hB_le : B ≤ G := restrict_le.trans (G.induce_le hVB_sub)
  have hVB_eq : V(B) = V_B := by
    simp [B]
  have hEB_eq : E(B) = E_B := by
    ext e
    simp only [B, edgeSet_restrict, mem_inter_iff, edgeSet_induce]
    refine ⟨fun h => h.2, fun he => ⟨?_, he⟩⟩
    rcases he with heC | ⟨heG, u, huC, v, hvH, hlink⟩
    · obtain ⟨x, y, hxy⟩ := C.exists_isLink_of_mem_edgeSet heC
      exact ⟨x, y, hxy.mono hC_G, Or.inl hxy.left_mem, Or.inl hxy.right_mem⟩
    · exact ⟨u, v, hlink, Or.inl huC, Or.inr ⟨hvH, e, heG, u, huC, hlink⟩⟩
  refine ⟨⟨hH, hB_le, Or.inr ⟨C, hC, hVB_eq, hEB_eq⟩⟩, hVB_eq, hEB_eq⟩

/-- Every vertex of `G` outside `V(H_sub)` belongs to a bridge of `H_sub` in `G`. -/
private theorem exists_bridge_of_mem_vertexSet {α : Type v} {β : Type w}
    {G H_sub : Graph α β} (hH : H_sub ≤ G) {v : α} (hvG : v ∈ V(G)) (hvH : v ∉ V(H_sub)) :
    ∃ B : Graph α β, IsBridge G H_sub B ∧ v ∈ V(B) := by
  have hv_del : v ∈ V(deleteVertices G V(H_sub)) := ⟨hvG, hvH⟩
  obtain ⟨C, hC, hvC⟩ := exists_graphComponent_of_mem hv_del
  obtain ⟨hB, hVB, _⟩ := isBridge_of_component hH hC
  exact ⟨_, hB, hVB ▸ Or.inl hvC⟩

/-- Every edge of `G` outside `E(H_sub)` belongs to a bridge of `H_sub` in `G`. -/
private theorem exists_bridge_of_mem_edgeSet {α : Type v} {β : Type w}
    {G H_sub : Graph α β} (hH : H_sub ≤ G) {e : β} (heG : e ∈ E(G)) (heH : e ∉ E(H_sub)) :
    ∃ B : Graph α β, IsBridge G H_sub B ∧ e ∈ E(B) := by
  obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet heG
  by_cases huH : u ∈ V(H_sub)
  · by_cases hvH : v ∈ V(H_sub)
    · let B := (G.induce {u, v}).restrict {e}
      have hsub : ({u, v} : Set α) ⊆ V(G) := by
        rintro x (rfl | rfl)
        · exact hlink.left_mem
        · exact hlink.right_mem
      have hB_le : B ≤ G := restrict_le.trans (G.induce_le hsub)
      have hVB : V(B) = {u, v} := by simp [B]
      have hEB : E(B) = {e} := by
        ext e'
        simp only [B, edgeSet_restrict, mem_inter_iff, edgeSet_induce, mem_singleton_iff]
        refine ⟨fun h => h.2, ?_⟩
        rintro rfl
        exact ⟨⟨u, v, hlink, Or.inl rfl, Or.inr rfl⟩, rfl⟩
      exact ⟨B, ⟨hH, hB_le, Or.inl ⟨e, ⟨heG, heH⟩, u, huH, v, hvH, hlink, hVB, hEB⟩⟩,
        hEB ▸ mem_singleton e⟩
    · have hv_del : v ∈ V(deleteVertices G V(H_sub)) := ⟨hlink.right_mem, hvH⟩
      obtain ⟨C, hC, hvC⟩ := exists_graphComponent_of_mem hv_del
      obtain ⟨hB, _, hEB⟩ := isBridge_of_component hH hC
      refine ⟨_, hB, hEB.symm ▸ Or.inr ⟨heG, v, hvC, u, huH, hlink.symm⟩⟩
  · have hu_del : u ∈ V(deleteVertices G V(H_sub)) := ⟨hlink.left_mem, huH⟩
    obtain ⟨C, hC, huC⟩ := exists_graphComponent_of_mem hu_del
    obtain ⟨hB, _, hEB⟩ := isBridge_of_component hH hC
    by_cases hvH : v ∈ V(H_sub)
    · exact ⟨_, hB, hEB.symm ▸ Or.inr ⟨heG, u, huC, v, hvH, hlink⟩⟩
    · have hlink_del : (deleteVertices G V(H_sub)).IsLink e u v :=
        (deleteVertices_isLink G V(H_sub)).mpr ⟨hlink, huH, hvH⟩
      have hvC : v ∈ V(C) := (mem_graphComponent_iff_of_isLink hC hlink_del).mp huC
      have heC : e ∈ E(C) :=
        (isClosedSubgraph_of_isGraphComponent hC).closed ⟨v, hlink_del⟩ huC
      exact ⟨_, hB, hEB.symm ▸ Or.inl heC⟩

/-- Every bridge `B` of `H_sub` in `G` is edge-disjoint from `H_sub`. -/
private theorem isBridge_disjoint_edgeSet {α : Type v} {β : Type w}
    {G H_sub B : Graph α β} (hB : IsBridge G H_sub B) :
    Disjoint E(B) E(H_sub) := by
  refine Set.disjoint_left.mpr fun e heB heH => ?_
  obtain ⟨x, y, hxy_H⟩ := H_sub.exists_isLink_of_mem_edgeSet heH
  have hxy_G : G.IsLink e x y := hxy_H.mono hB.1
  rcases hB.2.2 with ⟨e₀, he₀, u, _, v, _, _, _, hEB⟩ | ⟨C, hC, _, hEB⟩
  · rw [hEB, mem_singleton_iff] at heB
    subst heB
    exact he₀.2 heH
  · have hC_del : C ≤ deleteVertices G V(H_sub) := hC.1
    rw [hEB] at heB
    rcases heB with heC | ⟨_, u, huC, v, _, huv⟩
    · obtain ⟨u, v, huv_C⟩ := C.exists_isLink_of_mem_edgeSet heC
      have huv_G : G.IsLink e u v := huv_C.mono (hC_del.trans (deleteVertices_le G V(H_sub)))
      have hu_not_H : u ∉ V(H_sub) := (hC_del.vertexSet_mono huv_C.left_mem).2
      rcases huv_G.eq_and_eq_or_eq_and_eq hxy_G with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hu_not_H hxy_H.left_mem
      · exact hu_not_H hxy_H.right_mem
    · have hu_not_H : u ∉ V(H_sub) := (hC_del.vertexSet_mono huC).2
      rcases huv.eq_and_eq_or_eq_and_eq hxy_G with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hu_not_H hxy_H.left_mem
      · exact hu_not_H hxy_H.right_mem

/-- Two bridges `B₁, B₂` of `H_sub` in `G` that share a vertex outside `V(H_sub)` or share an edge
are equal (`B₁ = B₂`). -/
private theorem isBridge_eq_of_inter {α : Type v} {β : Type w}
    {G H_sub B₁ B₂ : Graph α β} (hB₁ : IsBridge G H_sub B₁) (hB₂ : IsBridge G H_sub B₂) :
    (∀ v ∈ V(B₁) ∩ V(B₂), v ∉ V(H_sub) → B₁ = B₂) ∧
    (∀ e ∈ E(B₁) ∩ E(B₂), B₁ = B₂) := by
  have hcomp_of_vertex : ∀ {B : Graph α β} {v : α},
      IsBridge G H_sub B → v ∈ V(B) → v ∉ V(H_sub) →
      ∃ C ∈ graphComponents (deleteVertices G V(H_sub)),
        v ∈ V(C) ∧
        V(B) = V(C) ∪ {w ∈ V(H_sub) | ∃ e ∈ E(G), ∃ x ∈ V(C), G.IsLink e x w} ∧
        E(B) = E(C) ∪ {e ∈ E(G) | ∃ x ∈ V(C), ∃ w ∈ V(H_sub), G.IsLink e x w} := by
    intro B v hB hvB hv_not_H
    rcases hB.2.2 with ⟨e, _, w₁, hw₁, w₂, hw₂, _, hVB, _⟩ | ⟨C, hC, hVB, hEB⟩
    · rw [hVB] at hvB
      rcases hvB with rfl | rfl
      · exact (hv_not_H hw₁).elim
      · exact (hv_not_H hw₂).elim
    · rw [hVB] at hvB
      rcases hvB with hvC | ⟨hvH, _⟩
      · exact ⟨C, hC, hvC, hVB, hEB⟩
      · exact (hv_not_H hvH).elim
  have h_eq_of_vertex : ∀ v ∈ V(B₁) ∩ V(B₂), v ∉ V(H_sub) → B₁ = B₂ := by
    rintro v ⟨hv₁, hv₂⟩ hv_not_H
    obtain ⟨C₁, hC₁, hvC₁, hVB₁, hEB₁⟩ := hcomp_of_vertex hB₁ hv₁ hv_not_H
    obtain ⟨C₂, hC₂, hvC₂, hVB₂, hEB₂⟩ := hcomp_of_vertex hB₂ hv₂ hv_not_H
    have hC_eq : C₁ = C₂ := isGraphComponent_eq_of_mem_inter hC₁ hC₂ ⟨v, hvC₁, hvC₂⟩
    refine (Compatible.of_le_le hB₁.2.1 hB₂.2.1).ext ?_ ?_
    · rw [hVB₁, hVB₂, hC_eq]
    · rw [hEB₁, hEB₂, hC_eq]
  refine ⟨h_eq_of_vertex, ?_⟩
  rintro e ⟨he₁, he₂⟩
  obtain ⟨x, y, hxy₁⟩ := B₁.exists_isLink_of_mem_edgeSet he₁
  have hxy_G : G.IsLink e x y := hxy₁.mono hB₁.2.1
  have hxy₂ : B₂.IsLink e x y := (hB₂.2.1.isLink_iff he₂).mpr hxy_G
  by_cases hxH : x ∈ V(H_sub)
  · by_cases hyH : y ∈ V(H_sub)
    · have h_ends : ∀ {B : Graph α β}, IsBridge G H_sub B → e ∈ E(B) →
          V(B) = {x, y} ∧ E(B) = {e} := by
        intro B hB heB
        rcases hB.2.2 with ⟨e₀, _, u, _, v, _, huv, hVB, hEB⟩ | ⟨C, hC, _, hEB⟩
        · rw [hEB, mem_singleton_iff] at heB
          subst heB
          refine ⟨?_, hEB⟩
          rw [hVB]
          rcases huv.eq_and_eq_or_eq_and_eq hxy_G with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Set.pair_comm u v
        · have hC_del : C ≤ deleteVertices G V(H_sub) := hC.1
          rw [hEB] at heB
          rcases heB with heC | ⟨_, u, huC, v, _, huv⟩
          · obtain ⟨u, v, huv_C⟩ := C.exists_isLink_of_mem_edgeSet heC
            have huv_G : G.IsLink e u v := huv_C.mono (hC_del.trans (deleteVertices_le G V(H_sub)))
            have hu_not_H : u ∉ V(H_sub) := (hC_del.vertexSet_mono huv_C.left_mem).2
            rcases huv_G.eq_and_eq_or_eq_and_eq hxy_G with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hu_not_H hxH).elim
            · exact (hu_not_H hyH).elim
          · have hu_not_H : u ∉ V(H_sub) := (hC_del.vertexSet_mono huC).2
            rcases huv.eq_and_eq_or_eq_and_eq hxy_G with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hu_not_H hxH).elim
            · exact (hu_not_H hyH).elim
      obtain ⟨hVB₁, hEB₁⟩ := h_ends hB₁ he₁
      obtain ⟨hVB₂, hEB₂⟩ := h_ends hB₂ he₂
      exact (Compatible.of_le_le hB₁.2.1 hB₂.2.1).ext (hVB₁.trans hVB₂.symm) (hEB₁.trans hEB₂.symm)
    · exact h_eq_of_vertex y ⟨hxy₁.right_mem, hxy₂.right_mem⟩ hyH
  · exact h_eq_of_vertex x ⟨hxy₁.left_mem, hxy₂.left_mem⟩ hxH

omit [T2Space S] in
/-- If `G₀ ≠ η₀.imageGraph`, there is a bridge `J` of `η₀.imageGraph` in `G₀` and a remaining
union `G' = subgraphSUnion G₀ {η₀.imageGraph, subgraphSUnion G₀ B_rem}` with strictly smaller
`|V(G')| + |E(G')| < |V(G₀)| + |E(G₀)|`. -/
theorem exists_bridge_decomposition_of_ne {α : Type v} {β : Type w}
    {G₀ : Graph α β} {H : Drawing S} (η₀ : SpanEmbedding H G₀)
    (hV_fin : V(G₀).Finite) (hE_fin : E(G₀).Finite)
    (hne : G₀ ≠ η₀.imageGraph) :
    ∃ (J G' : Graph α β) (B_rem : Set (Graph α β)) (η' : SpanEmbedding H G'),
      IsBridge G₀ η₀.imageGraph J ∧
      (∀ B ∈ B_rem, IsBridge G₀ η₀.imageGraph B) ∧
      J ∉ B_rem ∧
      J = subgraphSUnion G₀ {J} ∧
      G' = subgraphSUnion G₀ {η₀.imageGraph, subgraphSUnion G₀ B_rem} ∧
      G' ≤ G₀ ∧
      G₀ = subgraphUnion G₀ G' J ∧
      Disjoint E(G') E(J) ∧
      V(G') ∩ V(J) ⊆ V(η₀.imageGraph) ∧
      η'.imageGraph = η₀.imageGraph ∧
      (∀ v ∈ H.V, η'.vMap v = η₀.vMap v) ∧
      (∀ e ∈ H.E, η'.eMap e = η₀.eMap e) ∧
      V(G').ncard + E(G').ncard < V(G₀).ncard + E(G₀).ncard := by
  have hex_J : ∃ J : Graph α β, IsBridge G₀ η₀.imageGraph J := by
    by_cases hV_eq : V(G₀) = V(η₀.imageGraph)
    · have hE_ne : E(G₀) ≠ E(η₀.imageGraph) := fun hE_eq =>
        hne ((Compatible.of_le_le le_rfl η₀.imageGraph_le).ext hV_eq hE_eq)
      have hE_notsub : ¬ E(G₀) ⊆ E(η₀.imageGraph) := fun hsub =>
        hE_ne (subset_antisymm hsub η₀.imageGraph_le.edgeSet_mono)
      obtain ⟨e, heG, heH⟩ := Set.not_subset.mp hE_notsub
      obtain ⟨J, hJ, _⟩ := exists_bridge_of_mem_edgeSet η₀.imageGraph_le heG heH
      exact ⟨J, hJ⟩
    · have hV_notsub : ¬ V(G₀) ⊆ V(η₀.imageGraph) := fun hsub =>
        hV_eq (subset_antisymm hsub η₀.imageGraph_le.vertexSet_mono)
      obtain ⟨v, hvG, hvH⟩ := Set.not_subset.mp hV_notsub
      obtain ⟨J, hJ, _⟩ := exists_bridge_of_mem_vertexSet η₀.imageGraph_le hvG hvH
      exact ⟨J, hJ⟩
  obtain ⟨J, hJ⟩ := hex_J
  let B_rem : Set (Graph α β) := {B : Graph α β | IsBridge G₀ η₀.imageGraph B ∧ B ≠ J}
  have hB_rem : ∀ B ∈ B_rem, IsBridge G₀ η₀.imageGraph B := fun _ hB => hB.1
  have hJ_not_rem : J ∉ B_rem := fun h => h.2 rfl
  let U_rem := subgraphSUnion G₀ B_rem
  have hU_rem_le : U_rem ≤ G₀ := subgraphSUnion_le fun _ hB => hB.1.2.1
  have hPair_le : ∀ Q ∈ ({η₀.imageGraph, U_rem} : Set (Graph α β)), Q ≤ G₀ := by
    rintro Q (rfl | rfl)
    · exact η₀.imageGraph_le
    · exact hU_rem_le
  let G' := subgraphSUnion G₀ {η₀.imageGraph, U_rem}
  have hG'_le : G' ≤ G₀ := subgraphSUnion_le hPair_le
  have hH_le_G' : η₀.imageGraph ≤ G' := le_subgraphSUnion hPair_le (Or.inl rfl)
  let η' : SpanEmbedding H G' := {
    imageGraph := η₀.imageGraph
    vMap := η₀.vMap
    eMap := η₀.eMap
    imageGraph_le := hH_le_G'
    bijOn_v := η₀.bijOn_v
    bijOn_e := η₀.bijOn_e
    inc_iff := η₀.inc_iff
  }
  have hJ_sUnion : J = subgraphSUnion G₀ {J} := by
    have h1 : ∀ Q ∈ ({J} : Set (Graph α β)), Q ≤ G₀ := by rintro Q rfl; exact hJ.2.1
    refine (Compatible.of_le_le hJ.2.1 (subgraphSUnion_le h1)).ext ?_ ?_
    · rw [vertexSet_subgraphSUnion]; simp
    · rw [edgeSet_subgraphSUnion h1]; simp
  have hVG' : V(G') = V(η₀.imageGraph) ∪ ⋃ B ∈ B_rem, V(B) := by
    change V(subgraphSUnion G₀ {η₀.imageGraph, U_rem}) = _
    rw [vertexSet_subgraphSUnion]
    ext v
    constructor
    · intro hv
      obtain ⟨Q, rfl | rfl, hvQ⟩ := mem_iUnion₂.mp hv
      · exact Or.inl hvQ
      · rw [vertexSet_subgraphSUnion] at hvQ
        exact Or.inr hvQ
    · rintro (hvH | hvU)
      · exact mem_iUnion₂.mpr ⟨η₀.imageGraph, Or.inl rfl, hvH⟩
      · refine mem_iUnion₂.mpr ⟨U_rem, Or.inr rfl, ?_⟩
        rw [vertexSet_subgraphSUnion]
        exact hvU
  have hEG' : E(G') = E(η₀.imageGraph) ∪ ⋃ B ∈ B_rem, E(B) := by
    change E(subgraphSUnion G₀ {η₀.imageGraph, U_rem}) = _
    rw [edgeSet_subgraphSUnion hPair_le]
    ext e
    constructor
    · intro he
      obtain ⟨Q, rfl | rfl, heQ⟩ := mem_iUnion₂.mp he
      · exact Or.inl heQ
      · rw [edgeSet_subgraphSUnion (fun _ (hB : _ ∈ B_rem) => hB.1.2.1)] at heQ
        exact Or.inr heQ
    · rintro (heH | heU)
      · exact mem_iUnion₂.mpr ⟨η₀.imageGraph, Or.inl rfl, heH⟩
      · refine mem_iUnion₂.mpr ⟨U_rem, Or.inr rfl, ?_⟩
        rw [edgeSet_subgraphSUnion (fun _ (hB : _ ∈ B_rem) => hB.1.2.1)]
        exact heU
  have hG₀_union : G₀ = subgraphUnion G₀ G' J := by
    refine (Compatible.of_le_le le_rfl (subgraphUnion_le hG'_le hJ.2.1)).ext ?_ ?_
    · ext v
      rw [vertexSet_subgraphUnion, hVG']
      refine ⟨fun hvG => ?_, fun h => ?_⟩
      · by_cases hvH : v ∈ V(η₀.imageGraph)
        · exact Or.inl (Or.inl hvH)
        · obtain ⟨B, hB, hvB⟩ := exists_bridge_of_mem_vertexSet η₀.imageGraph_le hvG hvH
          by_cases hBJ : B = J
          · exact Or.inr (hBJ ▸ hvB)
          · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨B, ⟨hB, hBJ⟩, hvB⟩))
      · rcases h with hG' | hJ_v
        · exact hG'_le.vertexSet_mono (hVG' ▸ hG')
        · exact hJ.2.1.vertexSet_mono hJ_v
    · ext e
      rw [edgeSet_subgraphUnion hG'_le hJ.2.1, hEG']
      refine ⟨fun heG => ?_, fun h => ?_⟩
      · by_cases heH : e ∈ E(η₀.imageGraph)
        · exact Or.inl (Or.inl heH)
        · obtain ⟨B, hB, heB⟩ := exists_bridge_of_mem_edgeSet η₀.imageGraph_le heG heH
          by_cases hBJ : B = J
          · exact Or.inr (hBJ ▸ heB)
          · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨B, ⟨hB, hBJ⟩, heB⟩))
      · rcases h with hG' | hJ_e
        · exact hG'_le.edgeSet_mono (hEG' ▸ hG')
        · exact hJ.2.1.edgeSet_mono hJ_e
  have hDisj_E : Disjoint E(G') E(J) := by
    rw [hEG']
    refine Set.disjoint_left.mpr fun e heG' heJ => ?_
    rcases heG' with heH | heRem
    · exact Set.disjoint_left.mp (isBridge_disjoint_edgeSet hJ) heJ heH
    · obtain ⟨B, hB, heB⟩ := mem_iUnion₂.mp heRem
      exact hB.2 ((isBridge_eq_of_inter hB.1 hJ).2 e ⟨heB, heJ⟩)
  have hInter_V : V(G') ∩ V(J) ⊆ V(η₀.imageGraph) := by
    rintro v ⟨hvG', hvJ⟩
    by_contra hv_not_H
    rw [hVG'] at hvG'
    rcases hvG' with hvH | hvRem
    · exact hv_not_H hvH
    · obtain ⟨B, hB, hvB⟩ := mem_iUnion₂.mp hvRem
      exact hB.2 ((isBridge_eq_of_inter hB.1 hJ).1 v ⟨hvB, hvJ⟩ hv_not_H)
  have hcard_lt : V(G').ncard + E(G').ncard < V(G₀).ncard + E(G₀).ncard := by
    have hV_le : V(G').ncard ≤ V(G₀).ncard := ncard_le_ncard hG'_le.vertexSet_mono hV_fin
    have hE_le : E(G').ncard ≤ E(G₀).ncard := ncard_le_ncard hG'_le.edgeSet_mono hE_fin
    rcases hJ.2.2 with ⟨e₀, he₀, _, _, _, _, _, _, hEJ⟩ | ⟨C, hC, hVJ, _⟩
    · have he₀_J : e₀ ∈ E(J) := hEJ ▸ mem_singleton e₀
      have he₀_not_G' : e₀ ∉ E(G') := Set.disjoint_right.mp hDisj_E he₀_J
      have hE_ssub : E(G') ⊂ E(G₀) := ⟨hG'_le.edgeSet_mono, fun hsub => he₀_not_G' (hsub he₀.1)⟩
      have hE_lt : E(G').ncard < E(G₀).ncard := ncard_lt_ncard hE_ssub hE_fin
      omega
    · obtain ⟨v₀, hv₀C⟩ := hC.2.1.1
      have hv₀J : v₀ ∈ V(J) := hVJ ▸ Or.inl hv₀C
      have hv₀_not_H : v₀ ∉ V(η₀.imageGraph) := (hC.1.vertexSet_mono hv₀C).2
      have hv₀_not_G' : v₀ ∉ V(G') := fun hv₀G' => hv₀_not_H (hInter_V ⟨hv₀G', hv₀J⟩)
      have hv₀G₀ : v₀ ∈ V(G₀) := hJ.2.1.vertexSet_mono hv₀J
      have hV_ssub : V(G') ⊂ V(G₀) := ⟨hG'_le.vertexSet_mono, fun hsub => hv₀_not_G' (hsub hv₀G₀)⟩
      have hV_lt : V(G').ncard < V(G₀).ncard := ncard_lt_ncard hV_ssub hV_fin
      omega
  exact ⟨J, G', B_rem, η', hJ, hB_rem, hJ_not_rem, hJ_sUnion, rfl, hG'_le, hG₀_union,
    hDisj_E, hInter_V, rfl, fun _ _ => rfl, fun _ _ => rfl, hcard_lt⟩

/-! ## Converting a Crooked Transaction in `soc_Λ` to an Eye and Rigidity in `Δ` -/

omit [T2Space S] in
/-- If `Ω` is a natural order from `C.U` via `ν : α → S` and `[v₁, v₂, v₃, v₄]` is `Ω`-clockwise,
then `ν v₁, ν v₂, ν v₃, ν v₄` occur in circuit order on `C`. -/
private theorem occurInCircuitOrder_of_isClockwiseSeq {α : Type v}
    {C : Drawing S} {ν : α → S} {Ω : CyclicPerm α} {F : Set S}
    {v₁ v₂ v₃ v₄ : α}
    (hCU : C.U = F)
    (hNat : IsNaturalOrderFrom ν Ω F)
    (hcw : Ω.IsClockwiseSeq [v₁, v₂, v₃, v₄]) :
    OccurInCircuitOrder C (ν v₁) (ν v₂) (ν v₃) (ν v₄) := by
  obtain ⟨_, φ, _, hAgree3⟩ := hNat
  have hpi : 0 < 2 * Real.pi := by positivity
  let pt : ℝ → S := fun t => (φ (Circle.exp t)).val
  have hpt_eq_iff : ∀ t₁ t₂ : ℝ, pt t₁ = pt t₂ ↔ ∃ m : ℤ, t₁ = t₂ + m * (2 * Real.pi) := by
    intro t₁ t₂
    constructor
    · intro h
      have h1 : φ (Circle.exp t₁) = φ (Circle.exp t₂) := Subtype.ext h
      exact Circle.exp_eq_exp.mp (φ.injective h1)
    · rintro ⟨m, rfl⟩
      have h2 : Circle.exp (t₂ + m * (2 * Real.pi)) = Circle.exp t₂ :=
        Circle.exp_eq_exp.mpr ⟨m, rfl⟩
      simp [pt, h2]
  have hpt_inj : ∀ t₀ : ℝ, InjOn pt (Ico t₀ (t₀ + 2 * Real.pi)) := by
    intro t₀ t₁ ht₁ t₂ ht₂ h
    obtain ⟨m, rfl⟩ := (hpt_eq_iff t₁ t₂).mp h
    have hm0 : m = 0 := by
      by_contra hm
      rcases lt_or_gt_of_ne hm with hlt | hgt
      · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        have : (m : ℝ) * (2 * Real.pi) ≤ -1 * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right hm_le hpi.le
        linarith [ht₁.1, ht₂.2]
      · have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hgt
        have : 1 * (2 * Real.pi) ≤ (m : ℝ) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right hm_ge hpi.le
        linarith [ht₁.2, ht₂.1]
    simp [hm0]
  have h123 : Ω.IsClockwise3 v₁ v₂ v₃ :=
    (Ω.mem_interval_of_lt hcw (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 4)).2
  have h134 : Ω.IsClockwise3 v₁ v₃ v₄ :=
    (Ω.mem_interval_of_lt hcw (by decide : 0 < 2) (by decide : 2 < 3) (by decide : 3 < 4)).2
  obtain ⟨t₀, t₁, t₂, ht01, ht12, ht20, hpt0, hpt1, hpt2⟩ := hAgree3 v₁ v₂ v₃ h123
  obtain ⟨s₀, s₂, s₃, hs02, hs23, hs30, hs₀, hs₂, hs₃⟩ := hAgree3 v₁ v₃ v₄ h134
  obtain ⟨m, hm⟩ := (hpt_eq_iff t₀ s₀).mp (hpt0.trans hs₀.symm)
  let u₂ := s₂ + m * (2 * Real.pi)
  let u₃ := s₃ + m * (2 * Real.pi)
  have hu₂_pt : pt u₂ = ν v₃ := ((hpt_eq_iff u₂ s₂).mpr ⟨m, rfl⟩).trans hs₂
  have hu₃_pt : pt u₃ = ν v₄ := ((hpt_eq_iff u₃ s₃).mpr ⟨m, rfl⟩).trans hs₃
  have ht2_eq_u2 : t₂ = u₂ :=
    hpt_inj t₀ ⟨le_of_lt (ht01.trans ht12), ht20⟩ ⟨by linarith, by linarith⟩
      (hpt2.trans hu₂_pt.symm)
  have ht2_lt_u3 : t₂ < u₃ := by linarith
  have hu3_lt : u₃ < t₀ + 2 * Real.pi := by linarith
  let φ_C : Circle ≃ₜ C.U :=
    (Homeomorph.mulLeft (Circle.exp t₀)).trans (φ.trans (Homeomorph.setCongr hCU.symm))
  refine ⟨φ_C, 0, t₁ - t₀, t₂ - t₀, u₃ - t₀, le_rfl, by linarith, by linarith, by linarith,
    by linarith, ?_, ?_, ?_, ?_⟩
  · change (φ (Circle.exp t₀ * Circle.exp 0)).val = ν v₁
    rw [← Circle.exp_add, add_zero]
    exact hpt0
  · change (φ (Circle.exp t₀ * Circle.exp (t₁ - t₀))).val = ν v₂
    rw [← Circle.exp_add, add_sub_cancel]
    exact hpt1
  · change (φ (Circle.exp t₀ * Circle.exp (t₂ - t₀))).val = ν v₃
    rw [← Circle.exp_add, add_sub_cancel]
    exact hpt2
  · change (φ (Circle.exp t₀ * Circle.exp (u₃ - t₀))).val = ν v₄
    rw [← Circle.exp_add, add_sub_cancel]
    exact hu₃_pt

/-- For a closed subset `K`, the vertex set of `H.interSet K` is `H.V ∩ K`. -/
private theorem interSet_V_of_isClosed (H : Drawing S) {K : Set S} (hK : IsClosed K) :
    (H.interSet K).V = H.V ∩ K := by
  rw [Drawing.interSet, Drawing.span_V, Drawing.spanV]
  refine Subset.antisymm (union_subset inter_subset_left ?_)
    (fun x hx => Or.inl ⟨hx, hx.1⟩)
  refine iUnion₂_subset fun e he x hx => ⟨hx.2, ?_⟩
  exact hK.closure_subset_iff.mpr he.1.2 hx.1

/-- The edge set of `H.interSet K` is `{e ∈ H.E | e ⊆ K}`. -/
theorem interSet_E (H : Drawing S) (K : Set S) :
    (H.interSet K).E = {e ∈ H.E | e ⊆ K} := by
  rw [Drawing.interSet, Drawing.span_E]
  ext e
  simp only [mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩

/-- Outcome `(iv)(a)` of `(9.6)` with `π = 2` produces an eye `IsDrawingEye` of `clearedSubdrawing H
Λ`
in `G₀` with respect to `T₁`. -/
theorem isDrawingEye_of_crookedTransaction [ConnectedSpace S] {α : Type v} {β : Type w}
    {G₀ : Graph α β} {H : Drawing S} {d : Set S → Set S → ℕ} {θ beta : ℕ}
    {T₁ : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {z Λ : Set S} {η_Λ : SpanEmbedding (clearedSubdrawing H Λ) G₀}
    {soc_Λ : Society α β} {P_set : Set (Graph α β)} {X : Set S}
    (hZone : IsLambdaZoneAround H d (3 * beta + 3) z Λ)
    (hNat : ∃ inv_v : α → S,
      (∀ x ∈ soc_Λ.Ω.bar,
        inv_v x ∈ (clearedSubdrawing H Λ).V ∩ subBd Λ ∧ η_Λ.vMap (inv_v x) = x) ∧
      IsNaturalOrderFrom inv_v soc_Λ.Ω (subBd Λ))
    (hCrooked : soc_Λ.IsCrookedTransaction P_set)
    (hCard : 2 ≤ P_set.ncard)
    (hPaths : ∀ P ∈ P_set, ∀ a b : α,
      soc_Λ.IsOmegaPathWithEnds P a b →
      IsHPathWithEnds G₀ η_Λ.imageGraph P a b)
    (hX_sub : X ⊆ (clearedSubdrawing H Λ).V ∩ subBd Λ)
    (hEnds : soc_Λ.transactionEnds P_set = η_Λ.vMap '' X)
    (hFreeX : IsFreeSet (clearedSubdrawing H Λ).toHypergraph T₁ (θ - 4 * (3 * beta + 3) - 2) X)
    (hT₁ : IsTangle (clearedSubdrawing H Λ).toHypergraph (θ - 4 * (3 * beta + 3) - 2) T₁) :
    IsDrawingEye G₀ (clearedSubdrawing H Λ) η_Λ (θ - 4 * (3 * beta + 3) - 2) T₁ Λ := by
  let H' := clearedSubdrawing H Λ
  obtain ⟨hΛR, _⟩ := clearedSubdrawing_mem_R_and_atom hZone
  obtain ⟨hV_H', hE_H'⟩ := clearedSubdrawing_V_and_E hZone
  have hbd_disj : subBd Λ ⊆ univ \ Λ := by
    intro x hx
    have hcl : IsClosed (univ \ Λ) := isClosed_univ.sdiff hZone.isOpenDisc.1
    exact hcl.closure_eq ▸ hx.2
  have hcl_bd : IsClosed (subBd Λ) := isClosed_closure.inter isClosed_closure
  have hInter_eq : H'.interSet (subBd Λ) = H.interSet (subBd Λ) := by
    refine Drawing.ext_VE ?_ ?_
    · rw [interSet_V_of_isClosed H' hcl_bd, interSet_V_of_isClosed H hcl_bd, hV_H']
      ext x
      simp only [mem_inter_iff, mem_sdiff]
      exact ⟨fun ⟨⟨hxV, _⟩, hxbd⟩ => ⟨hxV, hxbd⟩,
        fun ⟨hxV, hxbd⟩ => ⟨⟨hxV, (hbd_disj hxbd).2⟩, hxbd⟩⟩
    · rw [interSet_E, interSet_E, hE_H']
      ext e
      simp only [mem_ofPred_eq]
      exact ⟨fun ⟨⟨heE, _⟩, hebd⟩ => ⟨heE, hebd⟩,
        fun ⟨heE, hebd⟩ => ⟨⟨heE, hebd.trans hbd_disj⟩, hebd⟩⟩
  let C_bd := H'.interSet (subBd Λ)
  have hCirc_bd : C_bd.IsCircuit := by
    change (H'.interSet (subBd Λ)).IsCircuit
    rw [hInter_eq]
    obtain ⟨C₀, hC₀, hCH₀, hCU₀⟩ := exists_circuit_of_oArc hZone.isOArc_bd hZone.bd_subset_U
    have hEq_C : H.interSet (subBd Λ) = C₀ := by
      refine Drawing.ext_VE ?_ ?_
      · rw [interSet_V_of_isClosed H hcl_bd]
        ext x
        simp only [mem_inter_iff]
        refine ⟨fun ⟨hxV, hxbd⟩ => ?_, fun hxC => ⟨hCH₀.1 hxC, hCU₀ ▸ C₀.V_subset_U hxC⟩⟩
        by_contra hxnot
        obtain ⟨e, heC, hxe⟩ := C₀.exists_edge_of_mem (hCU₀.symm ▸ hxbd) hxnot
        exact ((hCH₀.2 heC).2.1 hxe).2 hxV
      · rw [interSet_E]
        ext e
        simp only [mem_ofPred_eq]
        refine ⟨fun ⟨heH, hebd⟩ => ?_,
          fun heC => ⟨hCH₀.2 heC, hCU₀ ▸ subset_closure.trans (C₀.closure_subset_U heC)⟩⟩
        obtain ⟨x, hxe⟩ := heH.1
        have hxnotV : x ∉ C₀.V := fun hxC => (heH.2.1 hxe).2 (hCH₀.1 hxC)
        obtain ⟨f, hfC, hxf⟩ := C₀.exists_edge_of_mem (hCU₀.symm ▸ hebd hxe) hxnotV
        have hef : e = f := arcComponent_eq heH (hCH₀.2 hfC) hxe hxf
        exact hef ▸ hfC
    exact hEq_C ▸ hC₀
  have hC_sub : C_bd.IsSubdrawing H' := H'.span_isSubdrawing _ _
  have hC_U : C_bd.U = subBd Λ := by
    have hsub : C_bd.U ⊆ subBd Λ := by
      change (H'.interSet (subBd Λ)).U ⊆ subBd Λ
      rw [(H'.interSet (subBd Λ)).U_eq, interSet_V_of_isClosed H' hcl_bd, interSet_E]
      refine union_subset inter_subset_right ?_
      exact iUnion₂_subset fun e he => hcl_bd.closure_subset_iff.mpr he.2
    exact eq_of_oArc_subset (IsCircuit.isOArc_U hCirc_bd) hZone.isOArc_bd hsub
  -- Extract a crossing pair `P₁, P₂ ∈ P_set` from `hCrooked` and `2 ≤ P_set.ncard`
  have hne_P : P_set.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨P₁, hP₁_in, P₂, hP₂_in, hP12, hCrooked12⟩ :=
     soc_Λ.exists_crooked_pair_of_nonempty hCrooked hne_P
  obtain ⟨A, B, hfence12⟩ := hCrooked12.1
  obtain ⟨a₁, ha₁A, c₁, hc₁B, hP₁_ends⟩ := hfence12.2.2 P₁ (Or.inl rfl)
  obtain ⟨b₁, hb₁A, d₁, hd₁B, hP₂_ends⟩ := hfence12.2.2 P₂ (Or.inr rfl)
  have hdisj_12 : Disjoint V(P₁) V(P₂) := hfence12.1.2 (Or.inl rfl) (Or.inr rfl) hP12
  -- Show `soc_Λ.Ω.Crosses a₁ c₁ b₁ d₁` since `P₁` is not peripheral in `{P₁, P₂}`
  have hcross : soc_Λ.Ω.Crosses a₁ c₁ b₁ d₁ := by
    by_contra hnot_cr
    have hper₁ : soc_Λ.IsPeripheralIn {P₁, P₂} P₁ := by
      by_contra hnot_per
      have hcross_path : soc_Λ.OmegaPathsCross P₁ P₂ := by
        have hEnds12_sub : soc_Λ.transactionEnds {P₁, P₂} ⊆ {a₁, c₁, b₁, d₁} := by
          rintro x ⟨Q, hQ, y, hQ_ends⟩
          rcases hQ with rfl | rfl
          · rcases hP₁_ends.ends_eq soc_Λ hQ_ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · rcases hP₂_ends.ends_eq soc_Λ hQ_ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
        have hnot_disj1 : ¬ Disjoint (soc_Λ.Ω.interval a₁ c₁) (soc_Λ.transactionEnds {P₁, P₂}) :=
          fun hd => hnot_per ⟨Or.inl rfl, a₁, c₁, hP₁_ends, Or.inl hd⟩
        have hnot_disj2 : ¬ Disjoint (soc_Λ.Ω.interval c₁ a₁) (soc_Λ.transactionEnds {P₁, P₂}) :=
          fun hd => hnot_per ⟨Or.inl rfl, a₁, c₁, hP₁_ends, Or.inr hd⟩
        obtain ⟨u, hu_int, hu_ends⟩ := Set.not_disjoint_iff.mp hnot_disj1
        obtain ⟨v, hv_int, hv_ends⟩ := Set.not_disjoint_iff.mp hnot_disj2
        have hu_bd : u = b₁ ∨ u = d₁ := by
          rcases hEnds12_sub hu_ends with rfl | rfl | rfl | rfl
          · exact (hu_int.1.2 (Or.inl rfl)).elim
          · exact (hu_int.1.2 (Or.inr rfl)).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hv_bd : v = b₁ ∨ v = d₁ := by
          rcases hEnds12_sub hv_ends with rfl | rfl | rfl | rfl
          · exact (hv_int.1.2 (Or.inr rfl)).elim
          · exact (hv_int.1.2 (Or.inl rfl)).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hdisj_int : Disjoint (soc_Λ.Ω.interval a₁ c₁) (soc_Λ.Ω.interval c₁ a₁) :=
          soc_Λ.Ω.disjoint_interval_swap a₁ c₁
        have huv_ne : u ≠ v := fun h => Set.disjoint_left.mp hdisj_int hu_int (h ▸ hv_int)
        have hcr' : soc_Λ.Ω.Crosses a₁ c₁ b₁ d₁ := by
          rw [soc_Λ.Ω.crosses_iff_interval]
          rcases hu_bd with rfl | rfl <;> rcases hv_bd with rfl | rfl
          · exact (huv_ne rfl).elim
          · exact Or.inl ⟨hu_int, hv_int⟩
          · exact Or.inr ⟨hu_int, hv_int⟩
          · exact (huv_ne rfl).elim
        exact ⟨hdisj_12, a₁, c₁, b₁, d₁, hP₁_ends, hP₂_ends, hcr'⟩
      rcases hcross_path with ⟨_, x₁, y₁, x₂, y₂, hx₁y₁, hx₂y₂, hcr_xy⟩
      rcases hP₁_ends.ends_eq soc_Λ hx₁y₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hP₂_ends.ends_eq soc_Λ hx₂y₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot_cr hcr_xy
      · exact hnot_cr hcr_xy.swap_right
      · exact hnot_cr hcr_xy.swap_left
      · exact hnot_cr hcr_xy.swap_left.swap_right
    exact hCrooked12.2 P₁ (Or.inl rfl) hper₁
  -- Map `a₁, b₁, c₁, d₁` via `inv_v`
  obtain ⟨inv_v, hinv_v, hNat_Ω⟩ := hNat
  have hinv_mem_X : ∀ x ∈ soc_Λ.transactionEnds P_set,
      inv_v x ∈ X ∧ η_Λ.vMap (inv_v x) = x ∧ inv_v x ∈ C_bd.V := by
    intro x hx
    have hx_img : x ∈ η_Λ.vMap '' X := hEnds ▸ hx
    obtain ⟨y, hyX, hyx⟩ := hx_img
    rcases hx with ⟨Q, hQ, z, hPath⟩
    obtain ⟨hinv_mem, hinv_eq⟩ := hinv_v x hPath.2.2.1
    have hy_eq : inv_v x = y :=
      η_Λ.bijOn_v.injOn hinv_mem.1 (hX_sub hyX).1 (hinv_eq.trans hyx.symm)
    have hCV : inv_v x ∈ C_bd.V := by
      change inv_v x ∈ (H'.interSet (subBd Λ)).V
      rw [interSet_V_of_isClosed H' hcl_bd]
      exact hinv_mem
    exact ⟨hy_eq ▸ hyX, hinv_eq, hCV⟩
  have ha₁_ends : a₁ ∈ soc_Λ.transactionEnds P_set :=
    hP₁_ends.mem_transactionEnds_left soc_Λ hP₁_in
  have hc₁_ends : c₁ ∈ soc_Λ.transactionEnds P_set :=
    hP₁_ends.mem_transactionEnds_right soc_Λ hP₁_in
  have hb₁_ends : b₁ ∈ soc_Λ.transactionEnds P_set :=
    hP₂_ends.mem_transactionEnds_left soc_Λ hP₂_in
  have hd₁_ends : d₁ ∈ soc_Λ.transactionEnds P_set :=
    hP₂_ends.mem_transactionEnds_right soc_Λ hP₂_in
  have hP₁_H : IsHPathWithEnds G₀ η_Λ.imageGraph P₁ a₁ c₁ := hPaths P₁ hP₁_in a₁ c₁ hP₁_ends
  have hP₂_H : IsHPathWithEnds G₀ η_Λ.imageGraph P₂ b₁ d₁ := hPaths P₂ hP₂_in b₁ d₁ hP₂_ends
  have hinv_inj : ∀ x ∈ soc_Λ.Ω.bar, ∀ y ∈ soc_Λ.Ω.bar, inv_v x = inv_v y → x = y := by
    intro x hx y hy hxy
    rw [← (hinv_v x hx).2, ← (hinv_v y hy).2, hxy]
  rcases hcross with hcw1 | hcw2
  · let a := inv_v a₁
    let b := inv_v b₁
    let c := inv_v c₁
    let d_v := inv_v d₁
    have hnodup : ([a, b, c, d_v]).Nodup := by
      change ([a₁, b₁, c₁, d₁].map inv_v).Nodup
      refine hcw1.1.map_on ?_
      intro x hx y hy hxy
      exact hinv_inj x (hcw1.2.1 x hx) y (hcw1.2.1 y hy) hxy
    have hord : OccurInCircuitOrder C_bd a b c d_v :=
      occurInCircuitOrder_of_isClockwiseSeq hC_U hNat_Ω hcw1
    have hfree : IsFreeSet H'.toHypergraph T₁ (θ - 4 * (3 * beta + 3) - 2) {a, b, c, d_v} := by
      refine freeSet_subset hT₁ hFreeX ?_
      rintro x (rfl | rfl | rfl | rfl)
      · exact (hinv_mem_X a₁ ha₁_ends).1
      · exact (hinv_mem_X b₁ hb₁_ends).1
      · exact (hinv_mem_X c₁ hc₁_ends).1
      · exact (hinv_mem_X d₁ hd₁_ends).1
    refine ⟨hΛR, C_bd, a, b, c, d_v, P₁, P₂, hCirc_bd, hC_sub, hC_U,
      (hinv_mem_X a₁ ha₁_ends).2.2, (hinv_mem_X b₁ hb₁_ends).2.2,
      (hinv_mem_X c₁ hc₁_ends).2.2, (hinv_mem_X d₁ hd₁_ends).2.2,
      hnodup, hord, hfree, hdisj_12, ?_, ?_⟩
    · rwa [(hinv_mem_X a₁ ha₁_ends).2.1, (hinv_mem_X c₁ hc₁_ends).2.1]
    · rwa [(hinv_mem_X b₁ hb₁_ends).2.1, (hinv_mem_X d₁ hd₁_ends).2.1]
  · let a := inv_v d₁
    let b := inv_v c₁
    let c := inv_v b₁
    let d_v := inv_v a₁
    have hnodup : ([a, b, c, d_v]).Nodup := by
      change ([d₁, c₁, b₁, a₁].map inv_v).Nodup
      refine hcw2.1.map_on ?_
      intro x hx y hy hxy
      exact hinv_inj x (hcw2.2.1 x hx) y (hcw2.2.1 y hy) hxy
    have hord : OccurInCircuitOrder C_bd a b c d_v :=
      occurInCircuitOrder_of_isClockwiseSeq hC_U hNat_Ω hcw2
    have hfree : IsFreeSet H'.toHypergraph T₁ (θ - 4 * (3 * beta + 3) - 2) {a, b, c, d_v} := by
      refine freeSet_subset hT₁ hFreeX ?_
      rintro x (rfl | rfl | rfl | rfl)
      · exact (hinv_mem_X d₁ hd₁_ends).1
      · exact (hinv_mem_X c₁ hc₁_ends).1
      · exact (hinv_mem_X b₁ hb₁_ends).1
      · exact (hinv_mem_X a₁ ha₁_ends).1
    have hP₂_symm : IsHPathWithEnds G₀ η_Λ.imageGraph P₂ d₁ b₁ :=
      ⟨hP₂_H.1, hP₂_H.2.1.symm, hP₂_H.2.2.1.symm, hP₂_H.2.2.2.2.1, hP₂_H.2.2.2.1,
        Set.pair_comm b₁ d₁ ▸ hP₂_H.2.2.2.2.2.1, hP₂_H.2.2.2.2.2.2⟩
    have hP₁_symm : IsHPathWithEnds G₀ η_Λ.imageGraph P₁ c₁ a₁ :=
      ⟨hP₁_H.1, hP₁_H.2.1.symm, hP₁_H.2.2.1.symm, hP₁_H.2.2.2.2.1, hP₁_H.2.2.2.1,
        Set.pair_comm a₁ c₁ ▸ hP₁_H.2.2.2.2.2.1, hP₁_H.2.2.2.2.2.2⟩
    refine ⟨hΛR, C_bd, a, b, c, d_v, P₂, P₁, hCirc_bd, hC_sub, hC_U,
      (hinv_mem_X d₁ hd₁_ends).2.2, (hinv_mem_X c₁ hc₁_ends).2.2,
      (hinv_mem_X b₁ hb₁_ends).2.2, (hinv_mem_X a₁ ha₁_ends).2.2,
      hnodup, hord, hfree, hdisj_12.symm, ?_, ?_⟩
    · rwa [(hinv_mem_X d₁ hd₁_ends).2.1, (hinv_mem_X b₁ hb₁_ends).2.1]
    · rwa [(hinv_mem_X c₁ hc₁_ends).2.1, (hinv_mem_X a₁ ha₁_ends).2.1]

/-- By `(6.1)` (`theorem_6_1_proof`), when `Δ` is an `α`-normal closed disc and `H ∩ closure (Σ \
Δ)`
contains a circuit `C_out`, `H ∩ Δ` is rigid in `Δ` (`IsRigidIn (H.interSet Δ) Δ`). -/
theorem isRigidIn_of_normal_closedDisc {α : Type v} {β : Type w}
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S)
    {G' : Graph α β} {H : Drawing S} {η' : SpanEmbedding H G'}
    {S_seg : Set (Society α β)} {α_disc : Society α β → Set S} {α_pt : α → S}
    {Δ : Set S}
    (hRig : IsRigid H)
    (hSeg : IsThreeSegregation G' S_seg)
    (hArr : IsSurfaceArrangement S_seg α_disc α_pt)
    (hComp : IsCompatibleWith G' H η' S_seg α_disc α_pt)
    (hΔ_disc : IsClosedDisc Δ)
    (hNorm : IsArrangementNormal S_seg α_disc α_pt (subBd Δ))
    (hCout : ∃ C_out : Drawing S,
      C_out.IsCircuit ∧ C_out.IsSubdrawing (H.interSet (closure (univ \ Δ)))) :
    IsRigidIn (H.interSet Δ) Δ := by
  have : ConnectedSpace S := hConn
  have hbd_HV : subBd Δ ∩ H.U ⊆ H.V := by
    rintro x ⟨hxbd, hxU⟩
    by_contra hxnotV
    obtain ⟨e, he, hxe⟩ := H.exists_edge_of_mem hxU hxnotV
    have he_G' : η'.eMap e ∈ E(G') := η'.imageGraph_le.edgeSet_mono (η'.bijOn_e.mapsTo he)
    have he_union : η'.eMap e ∈ E(subgraphSUnion G' ((fun S₁ : Society α β => S₁.G) '' S_seg)) :=
      hSeg.1.union_eq.symm ▸ he_G'
    simp only [subgraphSUnion, edgeSet_restrict, mem_inter_iff, mem_iUnion, mem_image,
      exists_prop] at he_union
    obtain ⟨_, ⟨S₀, hS₀, rfl⟩, he_S₀⟩ := he_union.2
    have he_disc : e ⊆ α_disc S₀ := (hComp.inter_E_iff S₀ hS₀ e he).mpr he_S₀
    have hx_bar : x ∈ α_pt '' S₀.Ω.bar := hNorm S₀ hS₀ ⟨hxbd, he_disc hxe⟩
    obtain ⟨y, hy_bar, rfl⟩ := hx_bar
    have hx_bd_S₀ : α_pt y ∈ H.U ∩ subBd (α_disc S₀) :=
      ⟨hxU, (hArr.isClosedDisc S₀ hS₀).2 y hy_bar⟩
    rw [hComp.bd_inter_eq S₀ hS₀] at hx_bd_S₀
    exact hxnotV hx_bd_S₀.1
  refine theorem_6_1_proof hRig hΔ_disc.isClosed hbd_HV
    (fun D hD hD_bd hD_not => subsurf_closedDisc hS hΔ_disc hD hD_bd hD_not) ?_
  intro Δ' hΔ' hΔ'_inter hΔ'_bd
  have hbd_eq : subBd Δ' = subBd Δ :=
    eq_of_oArc_subset (IsClosedDisc.subBd_eq_discBd hS hΔ' ▸ hΔ'.isOArc_discBd)
      (IsClosedDisc.subBd_eq_discBd hS hΔ_disc ▸ hΔ_disc.isOArc_discBd) hΔ'_bd
  have hdiscBd_eq : discBd Δ' = discBd Δ := by
    rw [← IsClosedDisc.subBd_eq_discBd hS hΔ', ← IsClosedDisc.subBd_eq_discBd hS hΔ_disc, hbd_eq]
  have hne_Δ' : Δ' ≠ Δ := by
    intro hEq
    subst hEq
    rw [Set.inter_self] at hΔ'_inter
    obtain ⟨hOD, _, _⟩ := IsClosedDisc.isOpenDisc_diff_subBd hS hΔ_disc
    obtain ⟨φ⟩ := hOD.2
    have h0 : (0 : EuclideanPlane) ∈ OpenUnitDisc := by simp [OpenUnitDisc]
    let p₀ : S := (φ ⟨0, h0⟩).val
    have hp_in : p₀ ∈ Δ' := (φ ⟨0, h0⟩).property.1
    have hp_not : p₀ ∉ subBd Δ' := (φ ⟨0, h0⟩).property.2
    rw [hΔ'_inter] at hp_in
    exact hp_not hp_in
  have hcov : Δ' ∪ Δ = univ := cover_of_discBd_eq hS hΔ' hΔ_disc hdiscBd_eq hne_Δ'
  have hcompl_sub : univ \ Δ ⊆ Δ' := fun x ⟨hxU, hxnot⟩ => (hcov.symm ▸ hxU).resolve_right hxnot
  have hcl_sub : closure (univ \ Δ) ⊆ Δ' := hΔ'.isClosed.closure_subset_iff.mpr hcompl_sub
  obtain ⟨C_out, hCout_cir, hCout_sub⟩ := hCout
  refine ⟨C_out, hCout_cir, hCout_sub.trans (H.span_isSubdrawing _ _), hCout_sub.U_subset.trans ?_⟩
  rw [(H.interSet (closure (univ \ Δ))).U_eq, interSet_V_of_isClosed H isClosed_closure, interSet_E]
  exact (union_subset inter_subset_right
    (iUnion₂_subset fun e he => isClosed_closure.closure_subset_iff.mpr he.2)).trans hcl_sub

/-! ## Base Case and Vertex-Disjoint Bridge Case for (10.1) (pages 49–50) -/

/-- Vertex-disjoint bridge case in the proof of (10.1) (page 49): when `J` is a bridge of `η₀(H)` in
`G₀` with `V(H ∩ J) = ∅`, replacing some `(A₀, Ω₀) ∈ S_seg` by `(A₀ ∪ J, Ω₀)` extends a `T`-local
3-segregation of `G'` and compatible arrangement to `G₀`. -/
theorem disjoint_bridge_step_10_1 {α : Type v} {β : Type w}
    {G₀ G' J : Graph α β} {H : Drawing S} {η₀ : SpanEmbedding H G₀} {η' : SpanEmbedding H G'}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} {θ : ℕ}
    {S_seg : Set (Society α β)} {α_disc : Society α β → Set S} {α_pt : α → S}
    (hV_fin : V(G₀).Finite) (hE_fin : E(G₀).Finite)
    (hMetric : HasTangleMetric H θ T d) (hθ : 17 ≤ θ)
    (hJ : IsBridge G₀ η₀.imageGraph J)
    (hG'_le : G' ≤ G₀)
    (hG₀_eq : G₀ = subgraphUnion G₀ G' J)
    (hDisj_E : Disjoint E(G') E(J))
    (hInter_V : V(G') ∩ V(J) ⊆ V(η₀.imageGraph))
    (hVJ_empty : ∀ v ∈ H.V, η₀.vMap v ∉ V(J))
    (hη'_v : ∀ v ∈ H.V, η'.vMap v = η₀.vMap v)
    (hη'_e : ∀ e ∈ H.E, η'.eMap e = η₀.eMap e)
    (hSeg : IsThreeSegregation G' S_seg)
    (hLoc : IsTangleLocal G' H η' T S_seg)
    (hArr : IsSurfaceArrangement S_seg α_disc α_pt)
    (hComp : IsCompatibleWith G' H η' S_seg α_disc α_pt) :
    ∃ (S_seg_G : Set (Society α β)) (α_disc_G : Society α β → Set S) (α_pt_G : α → S),
      IsThreeSegregation G₀ S_seg_G ∧ IsTangleLocal G₀ H η₀ T S_seg_G ∧
      IsSurfaceArrangement S_seg_G α_disc_G α_pt_G ∧
      IsCompatibleWith G₀ H η₀ S_seg_G α_disc_G α_pt_G := by
  classical
  have hDisj_V : Disjoint V(G') V(J) := by
    refine Set.disjoint_left.mpr fun x hxG' hxJ => ?_
    obtain ⟨v, hvH, rfl⟩ := η₀.bijOn_v.surjOn (hInter_V ⟨hxG', hxJ⟩)
    exact hVJ_empty v hvH hxJ
  have hVJ_ne : V(J).Nonempty := by
    rcases hJ.2.2 with ⟨e, _, u, huH, v, _, _, hVJ, _⟩ | ⟨C, hC_comp, hVJ, _⟩
    · obtain ⟨w, hwH, rfl⟩ := η₀.bijOn_v.surjOn huH
      exact (hVJ_empty w hwH (hVJ ▸ Or.inl rfl)).elim
    · obtain ⟨x, hxC⟩ := hC_comp.2.1.1
      exact ⟨x, hVJ ▸ Or.inl hxC⟩
  have hHE_ne : H.E.Nonempty := edgeSet_nonempty_of_isTangle hMetric.1.2.1 (by omega)
  obtain ⟨e₀, he₀H⟩ := hHE_ne
  have he₀_G' : η'.eMap e₀ ∈ E(G') := η'.imageGraph_le.edgeSet_mono (η'.bijOn_e.mapsTo he₀H)
  have he₀_union : η'.eMap e₀ ∈ E(subgraphSUnion G' ((fun S₀ : Society α β => S₀.G) '' S_seg)) :=
    hSeg.1.union_eq.symm ▸ he₀_G'
  simp only [subgraphSUnion, edgeSet_restrict, mem_inter_iff, mem_iUnion, mem_image,
    exists_prop] at he₀_union
  obtain ⟨_, ⟨A₀, hA₀_in, rfl⟩, _⟩ := he₀_union.2
  have hA₀_le_G₀ : A₀.G ≤ G₀ := (hSeg.1.le A₀ hA₀_in).trans hG'_le
  let G_A : Graph α β := subgraphUnion G₀ A₀.G J
  have hG_A_le : G_A ≤ G₀ := subgraphUnion_le hA₀_le_G₀ hJ.2.1
  have hV_GA : V(G_A) = V(A₀.G) ∪ V(J) := vertexSet_subgraphUnion G₀ A₀.G J
  have hE_GA : E(G_A) = E(A₀.G) ∪ E(J) := edgeSet_subgraphUnion hA₀_le_G₀ hJ.2.1
  have hbar_GA : A₀.Ω.bar ⊆ V(G_A) :=
    A₀.bar_subset.trans (hV_GA ▸ subset_union_left)
  let A₀' : Society α β :=
    ⟨G_A, A₀.Ω, hV_fin.subset hG_A_le.vertexSet_mono, hE_fin.subset hG_A_le.edgeSet_mono, hbar_GA⟩
  have hA₀'_not_in : A₀' ∉ S_seg := by
    intro h_in
    obtain ⟨x, hxJ⟩ := hVJ_ne
    have hxG' : x ∈ V(G') :=
      (hSeg.1.le A₀' h_in).vertexSet_mono (hV_GA ▸ Or.inr hxJ)
    exact Set.disjoint_left.mp hDisj_V hxG' hxJ
  let S_seg_G : Set (Society α β) := insert A₀' (S_seg \ {A₀})
  let f : Society α β → Society α β := fun S₀ => if S₀ = A₀' then A₀ else S₀
  let α_disc_G : Society α β → Set S := fun S₀ => α_disc (f S₀)
  have hf_mem : ∀ S₀ ∈ S_seg_G, f S₀ ∈ S_seg := by
    rintro S₀ (rfl | ⟨hS₀_in, _⟩)
    · simp [f, hA₀_in]
    · have hne : S₀ ≠ A₀' := fun h => hA₀'_not_in (h ▸ hS₀_in)
      simp [f, hne, hS₀_in]
  have hf_inj : InjOn f S_seg_G := by
    rintro S₁ (rfl | ⟨hS₁, hne₁⟩) S₂ (rfl | ⟨hS₂, hne₂⟩) hEq
    · rfl
    · have hne₂' : S₂ ≠ A₀' := fun h => hA₀'_not_in (h ▸ hS₂)
      simp only [f, ↓reduceIte, hne₂'] at hEq
      exact (hne₂ hEq.symm).elim
    · have hne₁' : S₁ ≠ A₀' := fun h => hA₀'_not_in (h ▸ hS₁)
      simp only [f, hne₁', ↓reduceIte] at hEq
      exact (hne₁ hEq).elim
    · have hne₁' : S₁ ≠ A₀' := fun h => hA₀'_not_in (h ▸ hS₁)
      have hne₂' : S₂ ≠ A₀' := fun h => hA₀'_not_in (h ▸ hS₂)
      simpa [f, hne₁', hne₂'] using hEq
  have hf_surj : SurjOn f S_seg_G S_seg := by
    intro S₀ hS₀
    by_cases h : S₀ = A₀
    · subst h
      exact ⟨A₀', Or.inl rfl, by simp [f]⟩
    · have hne : S₀ ≠ A₀' := fun h' => hA₀'_not_in (h' ▸ hS₀)
      exact ⟨S₀, Or.inr ⟨hS₀, h⟩, by simp [f, hne]⟩
  have hf_Ω : ∀ S₀ ∈ S_seg_G, (f S₀).Ω = S₀.Ω := by
    rintro S₀ (rfl | ⟨hS₀_in, _⟩)
    · simp [f, A₀']
    · have hne : S₀ ≠ A₀' := fun h => hA₀'_not_in (h ▸ hS₀_in)
      simp [f, hne]
  have hf_V : ∀ S₀ ∈ S_seg_G, V(S₀.G) ∩ V(G') = V((f S₀).G) := by
    rintro S₀ (rfl | ⟨hS₀_in, _⟩)
    · simp only [f, ↓reduceIte, A₀', hV_GA, union_inter_distrib_right,
        hDisj_V.symm.inter_eq, union_empty]
      exact inter_eq_left.mpr (hSeg.1.le A₀ hA₀_in).vertexSet_mono
    · have hne : S₀ ≠ A₀' := fun h => hA₀'_not_in (h ▸ hS₀_in)
      simp only [f, hne, ↓reduceIte]
      exact inter_eq_left.mpr (hSeg.1.le S₀ hS₀_in).vertexSet_mono
  have hf_E : ∀ S₀ ∈ S_seg_G, E(S₀.G) ∩ E(G') = E((f S₀).G) := by
    rintro S₀ (rfl | ⟨hS₀_in, _⟩)
    · simp only [f, ↓reduceIte, A₀', hE_GA, union_inter_distrib_right,
        hDisj_E.symm.inter_eq, union_empty]
      exact inter_eq_left.mpr (hSeg.1.le A₀ hA₀_in).edgeSet_mono
    · have hne : S₀ ≠ A₀' := fun h => hA₀'_not_in (h ▸ hS₀_in)
      simp only [f, hne, ↓reduceIte]
      exact inter_eq_left.mpr (hSeg.1.le S₀ hS₀_in).edgeSet_mono
  have hsegV_eq : segregationVertices S_seg_G = segregationVertices S_seg := by
    ext x
    simp only [segregationVertices, mem_iUnion, exists_prop]
    refine ⟨fun ⟨S₀, hS₀, hx⟩ => ⟨f S₀, hf_mem S₀ hS₀, (hf_Ω S₀ hS₀).symm ▸ hx⟩,
      fun ⟨S₀, hS₀, hx⟩ => ?_⟩
    obtain ⟨S₁, hS₁, rfl⟩ := hf_surj hS₀
    exact ⟨S₁, hS₁, (hf_Ω S₁ hS₁) ▸ hx⟩
  have hS_seg_G_le : ∀ S₀ ∈ S_seg_G, S₀.G ≤ G₀ := by
    rintro S₀ (rfl | ⟨hS₀_in, _⟩)
    · exact hG_A_le
    · exact (hSeg.1.le S₀ hS₀_in).trans hG'_le
  have hS_seg_G_le_img : ∀ Q ∈ (fun S₀ : Society α β => S₀.G) '' S_seg_G, Q ≤ G₀ := by
    rintro _ ⟨S₀, hS₀, rfl⟩
    exact hS_seg_G_le S₀ hS₀
  have hS_seg_le_img : ∀ Q ∈ (fun S₀ : Society α β => S₀.G) '' S_seg, Q ≤ G' := by
    rintro _ ⟨S₀, hS₀, rfl⟩
    exact hSeg.1.le S₀ hS₀
  have h3seg_G : IsThreeSegregation G₀ S_seg_G := by
    refine ⟨⟨(hSeg.1.finite.subset sdiff_subset).insert A₀', hS_seg_G_le, ?_, ?_, ?_⟩,
      fun S₀ hS₀ => hf_Ω S₀ hS₀ ▸ hSeg.2 (f S₀) (hf_mem S₀ hS₀)⟩
    · have hV_G₀ : V(G₀) = V(G') ∪ V(J) :=
        (congrArg Graph.vertexSet hG₀_eq).trans (vertexSet_subgraphUnion G₀ G' J)
      have hE_G₀ : E(G₀) = E(G') ∪ E(J) :=
        (congrArg Graph.edgeSet hG₀_eq).trans (edgeSet_subgraphUnion hG'_le hJ.2.1)
      refine (Compatible.of_le_le (subgraphSUnion_le hS_seg_G_le_img) le_rfl).ext ?_ ?_
      · rw [vertexSet_subgraphSUnion]
        ext x
        simp only [mem_iUnion, mem_image, exists_prop]
        refine ⟨fun ⟨_, ⟨S₀, hS₀, rfl⟩, hx⟩ => (hS_seg_G_le S₀ hS₀).vertexSet_mono hx,
          fun hxG₀ => ?_⟩
        rcases hV_G₀ ▸ hxG₀ with hxG' | hxJ
        · have hx_u : x ∈ V(subgraphSUnion G' ((fun S₀ : Society α β => S₀.G) '' S_seg)) :=
            hSeg.1.union_eq.symm ▸ hxG'
          rw [vertexSet_subgraphSUnion] at hx_u
          simp only [mem_iUnion, mem_image, exists_prop] at hx_u
          obtain ⟨_, ⟨S₀, hS₀, rfl⟩, hxS₀⟩ := hx_u
          obtain ⟨S₁, hS₁, hEq⟩ := hf_surj hS₀
          exact ⟨S₁.G, ⟨S₁, hS₁, rfl⟩, ((hf_V S₁ hS₁).symm ▸ hEq ▸ hxS₀).1⟩
        · exact ⟨A₀'.G, ⟨A₀', Or.inl rfl, rfl⟩, hV_GA ▸ Or.inr hxJ⟩
      · rw [edgeSet_subgraphSUnion hS_seg_G_le_img]
        ext e
        simp only [mem_iUnion, mem_image, exists_prop]
        refine ⟨fun ⟨_, ⟨S₀, hS₀, rfl⟩, he⟩ => (hS_seg_G_le S₀ hS₀).edgeSet_mono he,
          fun heG₀ => ?_⟩
        rcases hE_G₀ ▸ heG₀ with heG' | heJ
        · have he_u : e ∈ E(subgraphSUnion G' ((fun S₀ : Society α β => S₀.G) '' S_seg)) :=
            hSeg.1.union_eq.symm ▸ heG'
          rw [edgeSet_subgraphSUnion hS_seg_le_img] at he_u
          simp only [mem_iUnion, mem_image, exists_prop] at he_u
          obtain ⟨_, ⟨S₀, hS₀, rfl⟩, heS₀⟩ := he_u
          obtain ⟨S₁, hS₁, hEq⟩ := hf_surj hS₀
          exact ⟨S₁.G, ⟨S₁, hS₁, rfl⟩, ((hf_E S₁ hS₁).symm ▸ hEq ▸ heS₀).1⟩
        · exact ⟨A₀'.G, ⟨A₀', Or.inl rfl, rfl⟩, hE_GA ▸ Or.inr heJ⟩
    · intro S₁ hS₁ S₂ hS₂ hne
      have hf_ne : f S₁ ≠ f S₂ := fun h => hne (hf_inj hS₁ hS₂ h)
      have hsub : V(S₁.G) ∩ V(S₂.G) ⊆ V((f S₁).G) ∩ V((f S₂).G) := by
        rw [← hf_V S₁ hS₁, ← hf_V S₂ hS₂]
        rcases hS₁ with rfl | ⟨hS₁_in, _⟩ <;> rcases hS₂ with rfl | ⟨hS₂_in, _⟩
        · exact (hne rfl).elim
        · intro x ⟨hx₁, hx₂⟩
          have hxG' : x ∈ V(G') := (hSeg.1.le S₂ hS₂_in).vertexSet_mono hx₂
          exact ⟨⟨hx₁, hxG'⟩, ⟨hx₂, hxG'⟩⟩
        · intro x ⟨hx₁, hx₂⟩
          have hxG' : x ∈ V(G') := (hSeg.1.le S₁ hS₁_in).vertexSet_mono hx₁
          exact ⟨⟨hx₁, hxG'⟩, ⟨hx₂, hxG'⟩⟩
        · intro x ⟨hx₁, hx₂⟩
          exact ⟨⟨hx₁, (hSeg.1.le S₁ hS₁_in).vertexSet_mono hx₁⟩,
            ⟨hx₂, (hSeg.1.le S₂ hS₂_in).vertexSet_mono hx₂⟩⟩
      rw [← hf_Ω S₁ hS₁, ← hf_Ω S₂ hS₂]
      exact hsub.trans (hSeg.1.vertex_inter_subset (f S₁) (hf_mem S₁ hS₁) (f S₂)
          (hf_mem S₂ hS₂) hf_ne)
    · intro S₁ hS₁ S₂ hS₂ hne
      have hf_ne : f S₁ ≠ f S₂ := fun h => hne (hf_inj hS₁ hS₂ h)
      have hdisj := hSeg.1.edge_disjoint (f S₁) (hf_mem S₁ hS₁) (f S₂) (hf_mem S₂ hS₂) hf_ne
      rw [← hf_E S₁ hS₁, ← hf_E S₂ hS₂] at hdisj
      refine Set.disjoint_left.mpr fun e he₁ he₂ => ?_
      rcases hS₁ with rfl | ⟨hS₁_in, _⟩ <;> rcases hS₂ with rfl | ⟨hS₂_in, _⟩
      · exact hne rfl
      · have heG' : e ∈ E(G') := (hSeg.1.le S₂ hS₂_in).edgeSet_mono he₂
        exact Set.disjoint_left.mp hdisj ⟨he₁, heG'⟩ ⟨he₂, heG'⟩
      · have heG' : e ∈ E(G') := (hSeg.1.le S₁ hS₁_in).edgeSet_mono he₁
        exact Set.disjoint_left.mp hdisj ⟨he₁, heG'⟩ ⟨he₂, heG'⟩
      · exact Set.disjoint_left.mp hdisj
          ⟨he₁, (hSeg.1.le S₁ hS₁_in).edgeSet_mono he₁⟩
          ⟨he₂, (hSeg.1.le S₂ hS₂_in).edgeSet_mono he₂⟩
  have hArr_G : IsSurfaceArrangement S_seg_G α_disc_G α_pt := by
    refine ⟨fun S₀ hS₀ => hf_Ω S₀ hS₀ ▸ hArr.isClosedDisc (f S₀) (hf_mem S₀ hS₀),
      fun S₁ hS₁ S₂ hS₂ hne => ?_,
      fun S₀ hS₀ => hf_Ω S₀ hS₀ ▸ hArr.inter_bd (f S₀) (hf_mem S₀ hS₀),
      hsegV_eq ▸ hArr.injOn_pts,
      fun S₀ hS₀ => hf_Ω S₀ hS₀ ▸ hArr.natural_order (f S₀) (hf_mem S₀ hS₀)⟩
    rw [← hf_Ω S₁ hS₁, ← hf_Ω S₂ hS₂]
    exact hArr.inter_discs (f S₁) (hf_mem S₁ hS₁) (f S₂) (hf_mem S₂ hS₂)
      (fun h => hne (hf_inj hS₁ hS₂ h))
  have hComp_G : IsCompatibleWith G₀ H η₀ S_seg_G α_disc_G α_pt := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v hvH hv_seg
      rw [← hη'_v v hvH]
      exact hComp.pt_eq v hvH (hsegV_eq ▸ hη'_v v hvH ▸ hv_seg)
    · intro S₀ hS₀
      rw [show α_disc_G S₀ = α_disc (f S₀) from rfl, hComp.bd_inter_eq (f S₀) (hf_mem S₀ hS₀),
        hf_Ω S₀ hS₀]
      ext v
      simp only [mem_sep_iff]
      exact ⟨fun ⟨hv, h⟩ => ⟨hv, hη'_v v hv ▸ h⟩, fun ⟨hv, h⟩ => ⟨hv, (hη'_v v hv).symm ▸ h⟩⟩
    · intro S₀ hS₀ v hvH
      rw [show α_disc_G S₀ = α_disc (f S₀) from rfl, hComp.inter_V_iff (f S₀) (hf_mem S₀ hS₀) v hvH,
        hη'_v v hvH, ← hf_V S₀ hS₀, mem_inter_iff]
      have hvG' : η₀.vMap v ∈ V(G') :=
        hη'_v v hvH ▸ η'.imageGraph_le.vertexSet_mono (η'.bijOn_v.mapsTo hvH)
      exact ⟨fun h => h.1, fun h => ⟨h, hvG'⟩⟩
    · intro S₀ hS₀ e heH
      rw [show α_disc_G S₀ = α_disc (f S₀) from rfl, hComp.inter_E_iff (f S₀) (hf_mem S₀ hS₀) e heH,
        hη'_e e heH, ← hf_E S₀ hS₀, mem_inter_iff]
      have heG' : η₀.eMap e ∈ E(G') :=
        hη'_e e heH ▸ η'.imageGraph_le.edgeSet_mono (η'.bijOn_e.mapsTo heH)
      exact ⟨fun h => h.1, fun h => ⟨h, heG'⟩⟩
  have hLoc_G : IsTangleLocal G₀ H η₀ T S_seg_G := by
    intro S₀ hS₀ B hsepB hVB_eq
    let B' : Graph α β := (G'.induce (V(B) ∩ V(G'))).restrict E(B)
    have hV_B' : V(B') = V(B) ∩ V(G') := by simp [B']
    have hE_B' : E(B') = E(B) ∩ E(G') := by
      ext e
      simp only [B', edgeSet_restrict, edgeSet_induce, mem_inter_iff]
      refine ⟨fun ⟨⟨u_e, v_e, hlink, _, _⟩, heB⟩ => ⟨heB, hlink.edge_mem⟩, fun ⟨heB, heG'⟩ => ?_⟩
      obtain ⟨u_e, v_e, hlink⟩ := G'.exists_isLink_of_mem_edgeSet heG'
      have hlink_B : B.IsLink e u_e v_e :=
        (hsepB.2.1.isLink_iff heB).mpr (hlink.mono hG'_le)
      exact ⟨⟨u_e, v_e, hlink, ⟨hlink_B.left_mem, hlink.left_mem⟩,
        ⟨hlink_B.right_mem, hlink.right_mem⟩⟩, heB⟩
    have hB'_le : B' ≤ G' := restrict_le.trans (G'.induce_le inter_subset_right)
    have hfS₀_le : (f S₀).G ≤ G' := hSeg.1.le (f S₀) (hf_mem S₀ hS₀)
    have hsepB' : IsGraphSeparation G' (f S₀).G B' := by
      refine ⟨hfS₀_le, hB'_le, ?_, ?_, ?_⟩
      · rw [← hf_V S₀ hS₀, hV_B', ← union_inter_distrib_right, hsepB.2.2.1]
        exact inter_eq_right.mpr hG'_le.vertexSet_mono
      · rw [← hf_E S₀ hS₀, hE_B', ← union_inter_distrib_right, hsepB.2.2.2.1]
        exact inter_eq_right.mpr hG'_le.edgeSet_mono
      · rw [← hf_E S₀ hS₀, hE_B']
        exact hsepB.2.2.2.2.mono inter_subset_left inter_subset_left
    have hVB'_eq : V((f S₀).G) ∩ V(B') = (f S₀).Ω.bar := by
      rw [← hf_V S₀ hS₀, hV_B', hf_Ω S₀ hS₀]
      ext x
      simp only [mem_inter_iff]
      refine ⟨fun ⟨⟨hxS, _⟩, ⟨hxB, _⟩⟩ => hVB_eq ▸ ⟨hxS, hxB⟩, fun hxbar => ?_⟩
      have hxG' : x ∈ V(G') :=
        hfS₀_le.vertexSet_mono ((f S₀).bar_subset (hf_Ω S₀ hS₀ ▸ hxbar))
      have hx_inter : x ∈ V(S₀.G) ∩ V(B) := hVB_eq.symm ▸ hxbar
      exact ⟨⟨hx_inter.1, hxG'⟩, ⟨hx_inter.2, hxG'⟩⟩
    obtain ⟨A_H, B_H, hsep_H, hAH_V, hBH_V, hAH_E, hBH_E, hT_mem⟩ :=
      hLoc (f S₀) (hf_mem S₀ hS₀) B' hsepB' hVB'_eq
    refine ⟨A_H, B_H, hsep_H, ?_, ?_, ?_, ?_, hT_mem⟩
    · rw [hAH_V, ← hf_V S₀ hS₀]
      ext v
      simp only [mem_sep_iff, mem_inter_iff]
      exact ⟨fun ⟨hv, hvS, _⟩ => ⟨hv, hη'_v v hv ▸ hvS⟩,
        fun ⟨hv, hvS⟩ => ⟨hv, (hη'_v v hv).symm ▸ hvS,
          η'.imageGraph_le.vertexSet_mono (η'.bijOn_v.mapsTo hv)⟩⟩
    · rw [hBH_V, hV_B']
      ext v
      simp only [mem_sep_iff, mem_inter_iff]
      exact ⟨fun ⟨hv, hvB, _⟩ => ⟨hv, hη'_v v hv ▸ hvB⟩,
        fun ⟨hv, hvB⟩ => ⟨hv, (hη'_v v hv).symm ▸ hvB,
          η'.imageGraph_le.vertexSet_mono (η'.bijOn_v.mapsTo hv)⟩⟩
    · rw [hAH_E, ← hf_E S₀ hS₀]
      ext e
      simp only [mem_sep_iff, mem_inter_iff]
      exact ⟨fun ⟨he, heS, _⟩ => ⟨he, hη'_e e he ▸ heS⟩,
        fun ⟨he, heS⟩ => ⟨he, (hη'_e e he).symm ▸ heS,
          η'.imageGraph_le.edgeSet_mono (η'.bijOn_e.mapsTo he)⟩⟩
    · rw [hBH_E, hE_B']
      ext e
      simp only [mem_sep_iff, mem_inter_iff]
      exact ⟨fun ⟨he, heB, _⟩ => ⟨he, hη'_e e he ▸ heB⟩,
        fun ⟨he, heB⟩ => ⟨he, (hη'_e e he).symm ▸ heB,
          η'.imageGraph_le.edgeSet_mono (η'.bijOn_e.mapsTo he)⟩⟩
  exact ⟨S_seg_G, α_disc_G, α_pt, h3seg_G, hLoc_G, hArr_G, hComp_G⟩

omit [T2Space S] in
theorem ends_toHypergraph_eq {H : Drawing S} {e : Set S} (he : e ∈ H.E) :
    H.toHypergraph.ends e = closure e ∩ H.V := by
  ext v
  simp only [Hypergraph.ends, mem_ofPred_eq, mem_inter_iff]
  exact ⟨fun ⟨_, hv, hcl⟩ => ⟨hcl, hv⟩, fun ⟨hcl, hv⟩ => ⟨he, hv, hcl⟩⟩

omit [T2Space S] in
/-- Every closed surface `S : Type u` is homeomorphic to a topological space `T : Type 0`. -/
private theorem exists_homeomorph_type_zero (hS : IsClosedSurface S) :
    ∃ (T : Type) (_ : TopologicalSpace T), Nonempty (S ≃ₜ T) := by
  classical
  have : CompactSpace S := hS.1
  have hchart : ∀ x : S, IsInteriorPoint x := hS.2.2
  choose U hU_open hxU hφ using hchart
  obtain ⟨F, hF_cov⟩ :=
    isCompact_univ.elim_finite_subcover U hU_open (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
  let eF : F ≃ Fin F.card := F.equivFin
  have hex : ∀ s : S, ∃ x : F, s ∈ U x.val := by
    intro s
    obtain ⟨x, hx⟩ := mem_iUnion.mp (hF_cov (mem_univ s))
    obtain ⟨hxF, hsU⟩ := mem_iUnion.mp hx
    exact ⟨⟨x, hxF⟩, hsU⟩
  let φ : ∀ x : S, U x ≃ₜ OpenUnitDisc := fun x => Classical.choice (hφ x)
  let toZero : S → Fin F.card × OpenUnitDisc := fun s =>
    (eF (Classical.choose (hex s)),
      φ (Classical.choose (hex s)).val ⟨s, Classical.choose_spec (hex s)⟩)
  have haux : ∀ {s₁ s₂ : S} (x₁ x₂ : F) (hs₁ : s₁ ∈ U x₁.val) (hs₂ : s₂ ∈ U x₂.val),
      x₁ = x₂ →
      φ x₁.val ⟨s₁, hs₁⟩ = φ x₂.val ⟨s₂, hs₂⟩ →
      s₁ = s₂ := by
    rintro s₁ s₂ x₁ _ hs₁ hs₂ rfl hφ_eq
    exact congrArg Subtype.val ((φ x₁.val).injective hφ_eq)
  have htoZero_inj : Function.Injective toZero := by
    intro s₁ s₂ hEq
    exact haux (Classical.choose (hex s₁)) (Classical.choose (hex s₂))
      (Classical.choose_spec (hex s₁)) (Classical.choose_spec (hex s₂))
      (eF.injective (congrArg Prod.fst hEq)) (congrArg Prod.snd hEq)
  let T : Type := range toZero
  let e : S ≃ T := Equiv.ofInjective toZero htoZero_inj
  let topT : TopologicalSpace T := TopologicalSpace.induced e.symm inferInstance
  have hind : @Topology.IsInducing T S topT _ e.symm := ⟨rfl⟩
  exact ⟨T, topT, ⟨(@Equiv.toHomeomorphOfIsInducing T S topT _ e.symm hind).symm⟩⟩

omit [T2Space S] in
/-- Universe-polymorphic wrapper around `exists_edge_lens` for `S : Type u`. -/
theorem exists_edge_lens_univ (hS : IsClosedSurface S)
    {L : Set S} {u v : S} (hL : IsLineWithEnds L u v) (huv : u ≠ v)
    {Z : Set S} (hZ : IsClosed Z) (hLZ : L ∩ Z ⊆ {u, v}) :
    ∃ D : Set S,
      IsClosedDisc D ∧ L ⊆ D ∧ D ∩ Z ⊆ {u, v} ∧
      u ∈ discBd D ∧ v ∈ discBd D ∧ discBd D ∩ L ⊆ {u, v} := by
  obtain ⟨T, _, ⟨ψ⟩⟩ := exists_homeomorph_type_zero hS
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  have hT : IsClosedSurface T :=
    ⟨ψ.compactSpace, ψ.t2Space, fun y => by
      simpa using (isInteriorPoint_homeomorph_iff ψ (ψ.symm y)).mpr (hS.2.2 (ψ.symm y))⟩
  have hL' : IsLineWithEnds (ψ '' L) (ψ u) (ψ v) := by
    obtain ⟨f, hf0, hf1⟩ := hL
    exact ⟨f.trans (ψ.image L), congrArg ψ hf0, congrArg ψ hf1⟩
  have huv' : ψ u ≠ ψ v := fun h => huv (ψ.injective h)
  have hZ' : IsClosed (ψ '' Z) := ψ.isClosedMap Z hZ
  have hLZ' : (ψ '' L) ∩ (ψ '' Z) ⊆ {ψ u, ψ v} := by
    rintro _ ⟨⟨x, hxL, rfl⟩, ⟨y, hyZ, hxy⟩⟩
    have hxy' : y = x := ψ.injective hxy
    subst hxy'
    rcases hLZ ⟨hxL, hyZ⟩ with rfl | rfl <;> simp
  obtain ⟨D', _, _, hD'_disc, hL'_sub, hD'Z', hu'_bd, hv'_bd, hbd'_L', _⟩ :=
    exists_edge_lens hT hL' huv' hZ' hLZ'
  let D : Set S := ψ.symm '' D'
  have hD_disc : IsClosedDisc D := by
    obtain ⟨φ⟩ := hD'_disc
    exact ⟨φ.trans (ψ.symm.image D')⟩
  have hbd_eq : discBd D = ψ.symm '' discBd D' := by
    rw [← IsClosedDisc.subBd_eq_discBd hS hD_disc, ← IsClosedDisc.subBd_eq_discBd hT hD'_disc,
      ← subBd_eq_frontier' D, ← subBd_eq_frontier' D']
    exact (ψ.symm.image_frontier D').symm
  refine ⟨D, hD_disc, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hxL
    exact ⟨ψ x, hL'_sub ⟨x, hxL, rfl⟩, ψ.symm_apply_apply x⟩
  · rintro x ⟨⟨y, hyD', rfl⟩, hxZ⟩
    have hy_in : y ∈ D' ∩ ψ '' Z := ⟨hyD', ψ.symm y, hxZ, ψ.apply_symm_apply y⟩
    rcases hD'Z' hy_in with rfl | rfl <;> simp
  · rw [hbd_eq]
    exact ⟨ψ u, hu'_bd, ψ.symm_apply_apply u⟩
  · rw [hbd_eq]
    exact ⟨ψ v, hv'_bd, ψ.symm_apply_apply v⟩
  · rw [hbd_eq]
    rintro x ⟨⟨y, hybd', rfl⟩, hxL⟩
    have hy_in : y ∈ discBd D' ∩ ψ '' L := ⟨hybd', ψ.symm y, hxL, ψ.apply_symm_apply y⟩
    rcases hbd'_L' hy_in with rfl | rfl <;> simp

/-- Every edge of a rigid drawing `H` with a respectful tangle of order `θ ≥ 2` has two distinct
endpoints in `H.V` (`closure e` is a line with ends `u, v`). -/
theorem no_loop_of_rigid_tangle
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S)
    {H : Drawing S} {θ : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ}
    (hRig : IsRigid H) (hMetric : HasTangleMetric H θ T d) (hθ : 2 ≤ θ)
    {e : Set S} (he : e ∈ H.E) :
    ∃ u v : S, u ≠ v ∧ closure e ∩ H.V = {u, v} ∧ IsLineWithEnds (closure e) u v := by
  have : ConnectedSpace S := hConn
  rcases H.edge_cond e he with hline | ⟨u, hcap, _⟩
  · exact hline
  · exfalso
    have hu_in : u ∈ closure e ∩ H.V := hcap ▸ mem_singleton u
    have huV : u ∈ H.V := hu_in.2
    have he_hyp : e ∈ H.toHypergraph.edgeSet :=
      (PaintingOrDrawing.toHypergraph_edgeSet (Γ := PaintingOrDrawing.drawing H)).symm ▸ he
    let A : Hypergraph S (Set S) := GM10.edgeHypergraph H.toHypergraph e
    let B : Hypergraph S (Set S) := H.toHypergraph.deleteEdges {e}
    have hVA : A.vertexSet = {u} := by
      change H.toHypergraph.ends e = {u}
      rw [ends_toHypergraph_eq he, hcap]
    have hsep : H.toHypergraph.IsSeparation A B :=
      GM10.isSeparation_edgeHypergraph_deleteEdges he_hyp
    have hord : separationOrder A B < θ := by
      have hV_inter : (A ∩ B).vertexSet = {u} := by
        change A.vertexSet ∩ H.V = {u}
        rw [hVA]
        exact inter_eq_left.mpr (singleton_subset_iff.mpr huV)
      rw [separationOrder, hV_inter, ncard_singleton]
      omega
    have hAB : (A, B) ∈ T :=
      (hMetric.1.2.1.axiom1 hsep hord).resolve_right (fun hBA => hMetric.1.2.1.axiom3 hBA rfl)
    obtain ⟨K, ins, hK, hd, _⟩ := hMetric.2
    obtain ⟨D, hD, hDs, hDlen, hDV, heD⟩ :=
      theorem_7_2_proof hS hConn ⟨e, he⟩ hMetric.1 hK hd hAB (mem_singleton e)
    have hDV_sub : D.V ∩ H.V ⊆ {u} :=
      hDV.trans (hVA ▸ inter_subset_left)
    have hUU : H.U ∩ K.U = H.V := hK.2.1.1
    have hDU_HU : D.U ∩ H.U ⊆ H.V := by
      rintro x ⟨hxD, hxH⟩
      have : x ∈ H.U ∩ K.U := ⟨hxH, hDs.U_subset hxD⟩
      rwa [hUU] at this
    have hDU_HV : D.U ∩ H.V ⊆ {u} := by
      rintro x ⟨hxD, hxV⟩
      have hxDV : x ∈ D.V := by
        by_contra hxnot
        obtain ⟨g, hgD, hxg⟩ := D.exists_edge_of_mem hxD hxnot
        exact ((hDs.2 hgD).2.1 hxg).2 (hK.2.1.2.1 hxV)
      exact hDV_sub ⟨hxDV, hxV⟩
    have hcard_le1 : (D.U ∩ H.V).ncard ≤ 1 :=
      (ncard_le_ncard hDU_HV (finite_singleton u)).trans (by simp)
    obtain ⟨Δ, hΔ_disc, hΔ_bd, hΔ_cases⟩ :=
      hRig D.U (isOArc_of_isCircuit hD) hDU_HU (by omega)
    have hΔ_HU : Δ ∩ H.U ⊆ D.U := by
      rcases hΔ_cases with hsub | ⟨u₁, v₁, huv_ne, hpair, _⟩
      · exact hsub
      · exfalso
        have hu₁ : u₁ = u := hDU_HV (hpair ▸ Or.inl rfl)
        have hv₁ : v₁ = u := hDU_HV (hpair ▸ Or.inr rfl)
        exact huv_ne (hu₁.trans hv₁.symm)
    obtain ⟨hDdisc, hDbd, hDT⟩ := hd D hD hDs hDlen
    by_cases h_eq : ins D = Δ
    · obtain ⟨p, hp⟩ := he.1
      have hp_Δ : p ∈ Δ ∩ H.U := ⟨h_eq ▸ heD hp, (he.2.1 hp).1⟩
      exact (he.2.1 hp).2 (hDU_HU ⟨hΔ_HU hp_Δ, hp_Δ.2⟩)
    · have hdiscBd_eq : discBd (ins D) = discBd Δ := by
        rw [← IsClosedDisc.subBd_eq_discBd hS hDdisc, hDbd,
          ← IsClosedDisc.subBd_eq_discBd hS hΔ_disc, hΔ_bd]
      have hcov : ins D ∪ Δ = univ := cover_of_discBd_eq hS hDdisc hΔ_disc hdiscBd_eq h_eq
      have hDU_ins : D.U ⊆ ins D := by
        have hfr : frontier (ins D) = D.U := by rw [subBd_eq_frontier', hDbd]
        exact hfr ▸ hDdisc.isClosed.frontier_subset
      have hHV_ins : H.V ⊆ ins D := by
        intro v hvV
        have hvU : v ∈ H.U := H.V_subset_U hvV
        rcases (hcov.symm ▸ mem_univ v : v ∈ ins D ∪ Δ) with hvin | hvΔ
        · exact hvin
        · exact hDU_ins (hΔ_HU ⟨hvΔ, hvU⟩)
      have hV_eq : ((PaintingOrDrawing.drawing H).inter (ins D)).vertexSet =
          H.toHypergraph.vertexSet :=
        inter_eq_left.mpr hHV_ins
      exact hMetric.1.2.1.axiom3 hDT hV_eq

end PaperLib.GraphMinor.GM14
end
