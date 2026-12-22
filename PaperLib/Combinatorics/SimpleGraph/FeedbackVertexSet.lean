module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Feedback Vertex Sets, Component-Closed Sets, and Vertex-Cover Comparison

Reusable Layer-3 simple-graph infrastructure for component-closed vertex subsets, graphs without
isolated vertices, feedback vertex sets, the feedback vertex number `SimpleGraph.feedbackVertexNum`,
component decomposition identities, and sharp inequalities relating feedback vertex number, vertex
cover number, and vertex-disjoint triangles.

## Main declarations

- **Component-closed sets & isolated-vertex-free graphs**: `SimpleGraph.IsCompClosed`,
  `SimpleGraph.isCompClosed_def`, `SimpleGraph.isCompClosed_iff`,
  `SimpleGraph.IsCompClosed.compl`, `SimpleGraph.isCompClosed_empty`,
  `SimpleGraph.isCompClosed_univ`, `SimpleGraph.isCompClosed_support`,
  `SimpleGraph.isCompClosed_supp`, `SimpleGraph.IsCompClosed.induceConnectedComponentEquiv`,
  `SimpleGraph.IsCompClosed.supp_induceConnectedComponentEquiv`,
  `SimpleGraph.IsCompClosed.isAcyclic_iff`, `SimpleGraph.IsCompClosed.vertexCoverNum_eq_add`,
  `SimpleGraph.HasNoIsolatedVertices`, `SimpleGraph.hasNoIsolatedVertices_def`,
  `SimpleGraph.hasNoIsolatedVertices_iff`, `SimpleGraph.hasNoIsolatedVertices_induce_support`,
  `SimpleGraph.HasNoIsolatedVertices.induce_comp_ne_bot`,
  `SimpleGraph.HasNoIsolatedVertices.support_eq_univ`,
  `SimpleGraph.vertexCoverNum_induce_support`, `SimpleGraph.vertexCoverNum_induce_comp_le`.
- **Feedback vertex sets & feedback vertex number**: `SimpleGraph.IsFeedbackVertexSet`,
  `SimpleGraph.isFeedbackVertexSet_def`, `SimpleGraph.isFeedbackVertexSet_iff`,
  `SimpleGraph.isFeedbackVertexSet_empty`, `SimpleGraph.isFeedbackVertexSet_univ`,
  `SimpleGraph.isFeedbackVertexSet_bot`, `SimpleGraph.IsFeedbackVertexSet.subset`,
  `SimpleGraph.IsFeedbackVertexSet.mono`, `SimpleGraph.IsFeedbackVertexSet.preimage`,
  `SimpleGraph.isFeedbackVertexSet_preimage_iso`, `SimpleGraph.isFeedbackVertexSet_image_iso`,
  `SimpleGraph.IsFeedbackVertexSet.of_isVertexCover`, `SimpleGraph.feedbackVertexNum`,
  `SimpleGraph.feedbackVertexNum_def`, `SimpleGraph.feedbackVertexNum_le_iff`,
  `SimpleGraph.IsFeedbackVertexSet.feedbackVertexNum_le`, `SimpleGraph.feedbackVertexNum_exists`,
  `SimpleGraph.feedbackVertexNum_bot`, `SimpleGraph.feedbackVertexNum_of_subsingleton`,
  `SimpleGraph.feedbackVertexNum_eq_zero`, `SimpleGraph.feedbackVertexNum_ne_top_of_finite`,
  `SimpleGraph.IsContained.feedbackVertexNum_le`, `SimpleGraph.feedbackVertexNum_mono`,
  `SimpleGraph.feedbackVertexNum_congr`, `SimpleGraph.IsCompClosed.feedbackVertexNum_eq_add`,
  `SimpleGraph.feedbackVertexNum_induce_support`, `SimpleGraph.feedbackVertexNum_induce_comp_le`,
  `SimpleGraph.feedbackVertexNum_eq_sum_components`,
  `SimpleGraph.preconnected_of_feedbackVertexNum_eq_of_forall_comp_ge`.
- **Structural inequalities**: `SimpleGraph.IsVertexCover.isFeedbackVertexSet_sdiff_singleton`,
  `SimpleGraph.feedbackVertexNum_le_vertexCoverNum_sub_one`,
  `SimpleGraph.feedbackVertexNum_lt_vertexCoverNum`,
  `SimpleGraph.two_mul_le_vertexCoverNum_of_disjoint_triangles`.
- **Non-vacuity & sharpness witnesses**:
  `SimpleGraph.isFeedbackVertexSet_cycleGraph_four_singleton`,
  `SimpleGraph.not_isFeedbackVertexSet_cycleGraph_four_empty`,
  `SimpleGraph.feedbackVertexNum_pathGraph_four`, `SimpleGraph.feedbackVertexNum_cycleGraph_four`,
  `SimpleGraph.feedbackVertexNum_completeGraph_fin_four`,
  `SimpleGraph.isCompClosed_edge_fin_three`, `SimpleGraph.not_isCompClosed_edge_fin_three`,
  `SimpleGraph.hasNoIsolatedVertices_pathGraph_three`,
  `SimpleGraph.not_hasNoIsolatedVertices_edge_fin_three`.
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*} {G G' : SimpleGraph V} {H : SimpleGraph W}

/-! ### Private Helpers -/

private lemma encard_preimage_subtype (S T : Set V) :
    (Subtype.val ⁻¹' T : Set S).encard = (T ∩ S).encard := by
  rw [← Subtype.val_injective.encard_image, Set.image_preimage_eq_inter_range, Subtype.range_coe]

private lemma encard_eq_add_preimage_compl (S T : Set V) :
    T.encard =
      (Subtype.val ⁻¹' T : Set S).encard + (Subtype.val ⁻¹' T : Set (Sᶜ : Set V)).encard := by
  have hdisj : Disjoint (T ∩ S) (T ∩ Sᶜ) := Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 hx₁.2
  rw [encard_preimage_subtype, encard_preimage_subtype, ← Set.encard_union_eq hdisj,
    Set.inter_union_compl]

private lemma encard_union_image_subtype (S : Set V) (A : Set S) (B : Set (Sᶜ : Set V)) :
    (Subtype.val '' A ∪ Subtype.val '' B).encard = A.encard + B.encard := by
  have hdisj : Disjoint (Subtype.val '' A) (Subtype.val '' B) := Set.disjoint_left.mpr <| by
    rintro _ ⟨⟨x, hx⟩, _, rfl⟩ ⟨⟨y, hy⟩, _, hxy⟩
    dsimp at hxy
    exact hy (hxy ▸ hx)
  rw [Set.encard_union_eq hdisj, Subtype.val_injective.encard_image,
    Subtype.val_injective.encard_image]

private lemma preimage_union_image_left (S : Set V) (A : Set S) (B : Set (Sᶜ : Set V)) :
    (Subtype.val ⁻¹' (Subtype.val '' A ∪ Subtype.val '' B) : Set S) = A := by
  ext ⟨x, hx⟩
  refine ⟨?_, fun hxA ↦ Or.inl ⟨⟨x, hx⟩, hxA, rfl⟩⟩
  rintro (⟨⟨y, _⟩, hyA, hxy⟩ | ⟨⟨y, hy⟩, _, hxy⟩) <;> dsimp at hxy
  · subst hxy; exact hyA
  · exact absurd (hxy ▸ hx) hy

private lemma preimage_union_image_right (S : Set V) (A : Set S) (B : Set (Sᶜ : Set V)) :
    (Subtype.val ⁻¹' (Subtype.val '' A ∪ Subtype.val '' B) : Set (Sᶜ : Set V)) = B := by
  ext ⟨x, hx⟩
  refine ⟨?_, fun hxB ↦ Or.inr ⟨⟨x, hx⟩, hxB, rfl⟩⟩
  rintro (⟨⟨y, hy⟩, _, hxy⟩ | ⟨⟨y, _⟩, hyB, hxy⟩) <;> dsimp at hxy
  · exact absurd (hxy ▸ hy) hx
  · subst hxy; exact hyB

private lemma encard_min_eq_add {S : Set V} {P : Set V → Prop} {P₁ : Set S → Prop}
    {P₂ : Set (Sᶜ : Set V) → Prop} {m m₁ m₂ : ℕ∞}
    (hiff : ∀ T, P T ↔ P₁ (Subtype.val ⁻¹' T) ∧ P₂ (Subtype.val ⁻¹' T))
    (h0 : ∃ T, T.encard = m ∧ P T) (h1 : ∃ A, A.encard = m₁ ∧ P₁ A)
    (h2 : ∃ B, B.encard = m₂ ∧ P₂ B)
    (hm : ∀ T, P T → m ≤ T.encard) (hm₁ : ∀ A, P₁ A → m₁ ≤ A.encard)
    (hm₂ : ∀ B, P₂ B → m₂ ≤ B.encard) : m = m₁ + m₂ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA_card, hA⟩ := h1; obtain ⟨B, hB_card, hB⟩ := h2
    have hT : P (Subtype.val '' A ∪ Subtype.val '' B) := (hiff _).mpr
      ⟨by rwa [preimage_union_image_left], by rwa [preimage_union_image_right]⟩
    calc m ≤ (Subtype.val '' A ∪ Subtype.val '' B).encard := hm _ hT
      _ = A.encard + B.encard := encard_union_image_subtype S A B
      _ = m₁ + m₂ := by rw [hA_card, hB_card]
  · obtain ⟨T, hT_card, hT⟩ := h0; obtain ⟨hp1, hp2⟩ := (hiff T).mp hT
    calc m₁ + m₂
        ≤ (Subtype.val ⁻¹' T : Set S).encard + (Subtype.val ⁻¹' T : Set (Sᶜ : Set V)).encard :=
          add_le_add (hm₁ _ hp1) (hm₂ _ hp2)
      _ = T.encard := (encard_eq_add_preimage_compl S T).symm
      _ = m := hT_card

private lemma induce_support_compl_eq_bot (G : SimpleGraph V) : G.induce G.supportᶜ = ⊥ := by
  ext ⟨u, hu⟩ ⟨v, _⟩
  exact ⟨fun hadj ↦ hu ⟨v, hadj⟩, False.elim⟩

private def induceCongr (G : SimpleGraph V) {A B : Set V} (h : A = B) :
    G.induce A ≃g G.induce B :=
  ⟨⟨fun x ↦ ⟨x.val, h ▸ x.property⟩, fun x ↦ ⟨x.val, h.symm ▸ x.property⟩, fun _ ↦ rfl, fun _ ↦
    rfl⟩,
    Iff.rfl⟩

private def induceSubtypeIso (G : SimpleGraph V) {S T : Set V} (hST : S ⊆ T) :
    (G.induce T).induce (Subtype.val ⁻¹' S) ≃g G.induce S :=
  ⟨⟨fun x ↦ ⟨x.val.val, x.property⟩, fun x ↦ ⟨⟨x.val, hST x.property⟩, x.property⟩, fun _ ↦ rfl,
    fun _ ↦ rfl⟩, Iff.rfl⟩

private def induceCommIso (G : SimpleGraph V) (S T : Set V) :
    (G.induce S).induce (Subtype.val ⁻¹' T) ≃g (G.induce T).induce (Subtype.val ⁻¹' S) :=
  ⟨⟨fun x ↦ ⟨⟨x.val.val, x.property⟩, x.val.property⟩, fun x ↦ ⟨⟨x.val.val, x.property⟩,
    x.val.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Iff.rfl⟩

private lemma isCycle_induce_of_isCycle {S : Set V} {u : V} {w : G.Walk u u}
    (hw : w.IsCycle) (hmem : ∀ x ∈ w.support, x ∈ S) : (w.induce S hmem).IsCycle := by
  let f : G.induce S →g G := (Embedding.induce S).toHom
  have hmap : (w.induce S hmem).map f = w := w.map_induce hmem
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · have hedges : (w.induce S hmem).edges.map (Sym2.map f) = w.edges := by
      rw [← Walk.edges_map, hmap]; rfl
    exact List.Nodup.of_map _ (hedges ▸ hw.edges_nodup)
  · intro hnil
    have hwnil : w = .nil := by rw [← hmap, hnil]; rfl
    exact hw.ne_nil hwnil
  · have hsupp : (w.induce S hmem).support.tail.map f = w.support.tail := by
      rw [List.map_tail, ← Walk.support_map, hmap]; rfl
    exact List.Nodup.of_map _ (hsupp ▸ hw.support_nodup)

/-! ### 1. Component-Closed Sets and Isolated-Vertex-Free Graphs -/

section CompClosed

/-- A vertex subset `S` of `G` is **component-closed** if no edge of `G` leaves `S` (equivalently,
`S` is a union of connected components of `G`). -/
def IsCompClosed (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ S → G.Adj u v → v ∈ S

/-- Definitional expansion of `SimpleGraph.IsCompClosed`. -/
lemma isCompClosed_def (G : SimpleGraph V) (S : Set V) :
    G.IsCompClosed S = (∀ ⦃u v : V⦄, u ∈ S → G.Adj u v → v ∈ S) := rfl

/-- Logical characterization of `SimpleGraph.IsCompClosed`. -/
@[grind =]
theorem isCompClosed_iff {S : Set V} :
    G.IsCompClosed S ↔ ∀ ⦃u v : V⦄, u ∈ S → G.Adj u v → v ∈ S := Iff.rfl

/-- The complement of a component-closed set is component-closed. -/
theorem IsCompClosed.compl {S : Set V} (hS : G.IsCompClosed S) : G.IsCompClosed Sᶜ :=
  fun _ _ hu hadj hv ↦ hu (hS hv hadj.symm)

@[simp]
theorem isCompClosed_empty : G.IsCompClosed ∅ := fun _ _ hu _ ↦ False.elim hu

@[simp]
theorem isCompClosed_univ : G.IsCompClosed Set.univ := fun _ _ _ _ ↦ Set.mem_univ _

@[simp]
theorem isCompClosed_support : G.IsCompClosed G.support := fun _ _ _ hadj ↦ ⟨_, hadj.symm⟩

@[simp]
theorem isCompClosed_supp (c : G.ConnectedComponent) : G.IsCompClosed c.supp :=
  fun _ _ hu hadj ↦ c.mem_supp_of_adj_mem_supp hu hadj

/-- Reachability preserves membership in a component-closed set. -/
theorem IsCompClosed.reachable_mem {S : Set V} (hS : G.IsCompClosed S) {u v : V}
    (hu : u ∈ S) (huv : G.Reachable u v) : v ∈ S := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hS hu hadj)

/-- Every connected component intersecting a component-closed set `S` is contained in `S`. -/
theorem IsCompClosed.supp_subset {S : Set V} (hS : G.IsCompClosed S) {u : V} (hu : u ∈ S) :
    (G.connectedComponentMk u).supp ⊆ S :=
  fun _ hv ↦ hS.reachable_mem hu (ConnectedComponent.exact hv).symm

private lemma IsCompClosed.mem_support_of_mem {S : Set V} (hS : G.IsCompClosed S) {u v : V}
    (hu : u ∈ S) (p : G.Walk u v) : ∀ x ∈ p.support, x ∈ S := by
  induction p with
  | nil => intro x hx; exact (List.mem_singleton.mp hx) ▸ hu
  | cons hadj _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hu
    · exact ih (hS hu hadj) x hx'

private lemma IsCompClosed.reachable_induce_iff {S : Set V} (hS : G.IsCompClosed S) (u v : S) :
    (G.induce S).Reachable u v ↔ G.Reachable u.val v.val :=
  ⟨fun h ↦ h.map (Embedding.induce S).toHom,
    fun ⟨p⟩ ↦ ⟨p.induce S (hS.mem_support_of_mem u.property p)⟩⟩

/-- For a component-closed set `S`, the connected components of `G.induce S` correspond bijectively
to the connected components of `G` whose supports lie inside `S`. -/
def IsCompClosed.induceConnectedComponentEquiv {S : Set V} (hS : G.IsCompClosed S) :
    (G.induce S).ConnectedComponent ≃ {c : G.ConnectedComponent // c.supp ⊆ S} where
  toFun d := ⟨d.map (Embedding.induce S).toHom, d.ind fun u ↦ hS.supp_subset u.property⟩
  invFun c :=
    c.val.recOn (motive := fun c' ↦ c'.supp ⊆ S → (G.induce S).ConnectedComponent)
      (fun v hv ↦ (G.induce S).connectedComponentMk ⟨v, hv rfl⟩)
      (fun u v p _ ↦ by
        have hcast : ∀ {c₁ c₂ : G.ConnectedComponent} (h : c₁ = c₂)
            (g : c₁.supp ⊆ S → (G.induce S).ConnectedComponent) (hv : c₂.supp ⊆ S),
            (h ▸ g) hv = g (h ▸ hv) := by rintro _ _ rfl _ _; rfl
        funext hv
        rw [hcast]
        have hu : u ∈ S := hv (ConnectedComponent.sound p.reachable)
        exact ConnectedComponent.sound ((hS.reachable_induce_iff ⟨u, hu⟩ ⟨v, hv rfl⟩).mpr
          p.reachable))
      c.property
  left_inv d := d.ind fun _ ↦ rfl
  right_inv := fun ⟨c, hc⟩ ↦ c.ind (fun _ _ ↦ rfl) hc

@[simp]
theorem IsCompClosed.induceConnectedComponentEquiv_mk {S : Set V} (hS : G.IsCompClosed S)
    (u : S) :
    (hS.induceConnectedComponentEquiv ((G.induce S).connectedComponentMk u)).val =
      G.connectedComponentMk u.val := rfl

@[simp]
theorem IsCompClosed.induceConnectedComponentEquiv_symm_mk {S : Set V} (hS : G.IsCompClosed S)
    {v : V} (hv : (G.connectedComponentMk v).supp ⊆ S) :
    hS.induceConnectedComponentEquiv.symm ⟨G.connectedComponentMk v, hv⟩ =
      (G.induce S).connectedComponentMk ⟨v, hv rfl⟩ := rfl

/-- The support of a connected component of `G.induce S` maps onto the support of the corresponding
connected component of `G`. -/
theorem IsCompClosed.supp_induceConnectedComponentEquiv {S : Set V} (hS : G.IsCompClosed S)
    (d : (G.induce S).ConnectedComponent) :
    Subtype.val '' d.supp = (hS.induceConnectedComponentEquiv d).val.supp := by
  refine d.ind fun u ↦ ?_
  ext v
  simp only [Set.mem_image, ConnectedComponent.mem_supp_iff,
    induceConnectedComponentEquiv_mk, ConnectedComponent.eq]
  refine ⟨fun ⟨w, hwu, hwv⟩ ↦ hwv ▸ (hS.reachable_induce_iff w u).mp hwu, fun hvu ↦ ?_⟩
  have hv : v ∈ S := hS.reachable_mem u.property hvu.symm
  exact ⟨⟨v, hv⟩, (hS.reachable_induce_iff ⟨v, hv⟩ u).mpr hvu, rfl⟩

/-- A graph is acyclic if and only if its induced subgraphs on a component-closed set `S` and its
complement `Sᶜ` are both acyclic. -/
theorem IsCompClosed.isAcyclic_iff {S : Set V} (hS : G.IsCompClosed S) :
    G.IsAcyclic ↔ (G.induce S).IsAcyclic ∧ (G.induce Sᶜ).IsAcyclic := by
  refine ⟨fun hG ↦ ⟨hG.induce S, hG.induce Sᶜ⟩, fun ⟨h1, h2⟩ u w hw ↦ ?_⟩
  by_cases hu : u ∈ S
  · exact h1 _ (isCycle_induce_of_isCycle hw (hS.mem_support_of_mem hu w))
  · exact h2 _ (isCycle_induce_of_isCycle hw (hS.compl.mem_support_of_mem hu w))

private lemma IsCompClosed.isVertexCover_iff {S C : Set V} (hS : G.IsCompClosed S) :
    G.IsVertexCover C ↔
      (G.induce S).IsVertexCover (Subtype.val ⁻¹' C) ∧
        (G.induce Sᶜ).IsVertexCover (Subtype.val ⁻¹' C) := by
  refine ⟨fun hC ↦ ⟨hC.preimage (Embedding.induce S).toHom,
    hC.preimage (Embedding.induce Sᶜ).toHom⟩, fun ⟨h1, h2⟩ u v hadj ↦ ?_⟩
  by_cases hu : u ∈ S
  · exact h1 (v := ⟨u, hu⟩) (w := ⟨v, hS hu hadj⟩) hadj
  · exact h2 (v := ⟨u, hu⟩) (w := ⟨v, hS.compl hu hadj⟩) hadj

/-- The vertex cover number splits additively across any component-closed set and its complement. -/
theorem IsCompClosed.vertexCoverNum_eq_add {S : Set V} (hS : G.IsCompClosed S) :
    G.vertexCoverNum = (G.induce S).vertexCoverNum + (G.induce Sᶜ).vertexCoverNum :=
  encard_min_eq_add (fun _ ↦ hS.isVertexCover_iff) G.vertexCoverNum_exists
    (G.induce S).vertexCoverNum_exists (G.induce Sᶜ).vertexCoverNum_exists
    (fun _ h ↦ h.vertexCoverNum_le) (fun _ h ↦ h.vertexCoverNum_le) (fun _ h ↦ h.vertexCoverNum_le)

/-- A simple graph `G` has **no isolated vertices** if every vertex has at least one neighbor. -/
def HasNoIsolatedVertices (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ w : V, G.Adj v w

/-- Definitional expansion of `SimpleGraph.HasNoIsolatedVertices`. -/
lemma hasNoIsolatedVertices_def (G : SimpleGraph V) :
    G.HasNoIsolatedVertices = (∀ v : V, ∃ w : V, G.Adj v w) := rfl

/-- Logical characterization of `SimpleGraph.HasNoIsolatedVertices`. -/
@[grind =]
theorem hasNoIsolatedVertices_iff :
    G.HasNoIsolatedVertices ↔ ∀ v : V, ∃ w : V, G.Adj v w := Iff.rfl

@[simp]
theorem hasNoIsolatedVertices_induce_support : (G.induce G.support).HasNoIsolatedVertices :=
  fun ⟨v, w, hvw⟩ ↦ ⟨⟨w, v, hvw.symm⟩, hvw⟩

/-- In a graph with no isolated vertices, every connected component induces a nonempty-edge
subgraph. -/
theorem HasNoIsolatedVertices.induce_comp_ne_bot (hG : G.HasNoIsolatedVertices)
    (c : G.ConnectedComponent) : G.induce c.supp ≠ ⊥ := by
  obtain ⟨v, hv⟩ := c.nonempty_supp
  obtain ⟨w, hvw⟩ := hG v
  intro hbot
  have hadj : (G.induce c.supp).Adj ⟨v, hv⟩ ⟨w, c.mem_supp_of_adj_mem_supp hv hvw⟩ := hvw
  rw [hbot] at hadj
  exact hadj

/-- A graph with no isolated vertices has full support. -/
theorem HasNoIsolatedVertices.support_eq_univ (hG : G.HasNoIsolatedVertices) :
    G.support = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun v ↦ hG v

/-- Restricting a graph to its support preserves the vertex cover number. -/
@[simp, grind =]
theorem vertexCoverNum_induce_support : (G.induce G.support).vertexCoverNum = G.vertexCoverNum := by
  have h := isCompClosed_support (G := G) |>.vertexCoverNum_eq_add
  rw [induce_support_compl_eq_bot, vertexCoverNum_bot, add_zero] at h
  exact h.symm

/-- The vertex cover number of each connected component is at most that of the whole graph. -/
theorem vertexCoverNum_induce_comp_le (c : G.ConnectedComponent) :
    (G.induce c.supp).vertexCoverNum ≤ G.vertexCoverNum :=
  (isCompClosed_supp c).vertexCoverNum_eq_add ▸ le_self_add

end CompClosed

/-! ### 2. Feedback Vertex Sets and Feedback Vertex Number -/

section FeedbackVertexSet

/-- A vertex subset `S` of `G` is a **feedback vertex set** if deleting `S` leaves an acyclic
induced subgraph `G.induce Sᶜ`. -/
def IsFeedbackVertexSet (G : SimpleGraph V) (S : Set V) : Prop :=
  (G.induce Sᶜ).IsAcyclic

/-- Definitional expansion of `SimpleGraph.IsFeedbackVertexSet`. -/
lemma isFeedbackVertexSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsFeedbackVertexSet S = (G.induce Sᶜ).IsAcyclic := rfl

/-- Logical characterization of `SimpleGraph.IsFeedbackVertexSet`. -/
@[grind =]
theorem isFeedbackVertexSet_iff {S : Set V} :
    G.IsFeedbackVertexSet S ↔ (G.induce Sᶜ).IsAcyclic := Iff.rfl

@[simp]
theorem isFeedbackVertexSet_empty : G.IsFeedbackVertexSet ∅ ↔ G.IsAcyclic := by
  rw [isFeedbackVertexSet_iff, Set.compl_empty]
  exact (induceUnivIso G).isAcyclic_iff

@[simp]
theorem isFeedbackVertexSet_univ : G.IsFeedbackVertexSet Set.univ := by
  rw [isFeedbackVertexSet_iff, Set.compl_univ]
  exact IsAcyclic.of_subsingleton

@[simp]
theorem isFeedbackVertexSet_bot (S : Set V) : (⊥ : SimpleGraph V).IsFeedbackVertexSet S := by
  rw [isFeedbackVertexSet_iff, show (⊥ : SimpleGraph V).induce Sᶜ = ⊥ by ext; simp]
  exact isAcyclic_bot

/-- Any superset of a feedback vertex set is a feedback vertex set. -/
theorem IsFeedbackVertexSet.subset {S T : Set V} (hST : S ⊆ T) (hS : G.IsFeedbackVertexSet S) :
    G.IsFeedbackVertexSet T :=
  hS.embedding (G.induceHomOfLE (Set.compl_subset_compl.mpr hST))

/-- A feedback vertex set of a supergraph `G'` is also a feedback vertex set of `G ≤ G'`. -/
theorem IsFeedbackVertexSet.mono {S : Set V} (hG : G ≤ G') (hS : G'.IsFeedbackVertexSet S) :
    G.IsFeedbackVertexSet S :=
  hS.anti fun _ _ hadj ↦ hG hadj

/-- The preimage of a feedback vertex set along an injective graph homomorphism is a feedback
vertex set. -/
theorem IsFeedbackVertexSet.preimage {F : Type*} [FunLike F V W] [HomClass F G H]
    (f : F) (hf : Function.Injective f) {S : Set W} (hS : H.IsFeedbackVertexSet S) :
    G.IsFeedbackVertexSet (f ⁻¹' S) :=
  hS.comap ⟨fun u ↦ ⟨f u.val, u.property⟩, fun hadj ↦ map_rel f hadj⟩
    fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))

@[simp]
theorem isFeedbackVertexSet_preimage_iso (f : G ≃g H) {S : Set W} :
    G.IsFeedbackVertexSet (f ⁻¹' S) ↔ H.IsFeedbackVertexSet S where
  mp h := by
    simpa [← RelIso.image_eq_preimage_symm, Set.image_preimage_eq _ f.surjective]
      using h.preimage f.symm f.symm.injective
  mpr := .preimage f f.injective

@[simp]
theorem isFeedbackVertexSet_image_iso (f : G ≃g H) {S : Set V} :
    H.IsFeedbackVertexSet (f '' S) ↔ G.IsFeedbackVertexSet S := by
  simp [RelIso.image_eq_preimage_symm]

/-- Every vertex cover is a feedback vertex set. -/
theorem IsFeedbackVertexSet.of_isVertexCover {C : Set V} (hC : G.IsVertexCover C) :
    G.IsFeedbackVertexSet C := by
  have hbot : G.induce Cᶜ = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨fun hadj ↦ (hC hadj).elim hu hv, False.elim⟩
  rw [isFeedbackVertexSet_iff, hbot]
  exact isAcyclic_bot

/-- The **feedback vertex number** of `G` is the minimum cardinality in `ℕ∞` of a feedback vertex
set of `G`. -/
noncomputable def feedbackVertexNum (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (S : Set V) (_ : G.IsFeedbackVertexSet S), S.encard

/-- Definitional expansion of `SimpleGraph.feedbackVertexNum`. -/
lemma feedbackVertexNum_def (G : SimpleGraph V) :
    G.feedbackVertexNum = ⨅ (S : Set V) (_ : G.IsFeedbackVertexSet S), S.encard := rfl

/-- Characterization of upper bounds on `SimpleGraph.feedbackVertexNum`. -/
theorem feedbackVertexNum_le_iff {n : ℕ∞} :
    G.feedbackVertexNum ≤ n ↔
      ∀ (m : ℕ∞), (∀ S, G.IsFeedbackVertexSet S → m ≤ S.encard) → m ≤ n := by
  simp [feedbackVertexNum, iInf_le_iff]

/-- The feedback vertex number is at most the cardinality of any feedback vertex set. -/
theorem IsFeedbackVertexSet.feedbackVertexNum_le {S : Set V} (hS : G.IsFeedbackVertexSet S) :
    G.feedbackVertexNum ≤ S.encard :=
  feedbackVertexNum_le_iff.mpr fun _ hm ↦ hm S hS

/-- Every graph admits a feedback vertex set whose cardinality attains `G.feedbackVertexNum`. -/
theorem feedbackVertexNum_exists (G : SimpleGraph V) :
    ∃ S : Set V, S.encard = G.feedbackVertexNum ∧ G.IsFeedbackVertexSet S := by
  have : Nonempty {S : Set V // G.IsFeedbackVertexSet S} :=
    nonempty_subtype.mpr ⟨Set.univ, isFeedbackVertexSet_univ⟩
  obtain ⟨S, hS⟩ := @ENat.exists_eq_iInf _ this (·.val.encard)
  exact ⟨S.val, hS ▸ iInf_subtype, S.property⟩

@[simp]
theorem feedbackVertexNum_bot : (⊥ : SimpleGraph V).feedbackVertexNum = 0 :=
  nonpos_iff_eq_zero.mp <| Set.encard_empty ▸ (isFeedbackVertexSet_bot ∅).feedbackVertexNum_le

@[simp]
theorem feedbackVertexNum_of_subsingleton [Subsingleton V] : G.feedbackVertexNum = 0 := by
  simp [(SimpleGraph.subsingleton_iff.mpr inferInstance).allEq G ⊥]

@[simp]
theorem feedbackVertexNum_eq_zero : G.feedbackVertexNum = 0 ↔ G.IsAcyclic := by
  refine ⟨fun h ↦ ?_, fun h ↦ nonpos_iff_eq_zero.mp ?_⟩
  · obtain ⟨S, hS₁, hS₂⟩ := G.feedbackVertexNum_exists
    rw [h, Set.encard_eq_zero] at hS₁
    exact isFeedbackVertexSet_empty.mp (hS₁ ▸ hS₂)
  · simpa using (isFeedbackVertexSet_empty.mpr h).feedbackVertexNum_le

@[simp]
theorem feedbackVertexNum_ne_top_of_finite [Finite V] : G.feedbackVertexNum ≠ ⊤ :=
  ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr Set.finite_univ)
    isFeedbackVertexSet_univ.feedbackVertexNum_le

/-- If `G` is contained in `H`, then `G.feedbackVertexNum ≤ H.feedbackVertexNum`. -/
theorem IsContained.feedbackVertexNum_le (h : G ⊑ H) :
    G.feedbackVertexNum ≤ H.feedbackVertexNum := by
  obtain ⟨f, hf⟩ := h; obtain ⟨S, hS₁, hS₂⟩ := H.feedbackVertexNum_exists
  calc G.feedbackVertexNum ≤ (f ⁻¹' S).encard := (hS₂.preimage f hf).feedbackVertexNum_le
    _ ≤ S.encard :=
        Function.Embedding.encard_le <| (Function.Embedding.mk f hf).subtypeMap (by simp)
    _ = H.feedbackVertexNum := hS₁

/-- The feedback vertex number is monotone with respect to spanning subgraph inclusion. -/
@[gcongr]
theorem feedbackVertexNum_mono (h : G ≤ G') : G.feedbackVertexNum ≤ G'.feedbackVertexNum :=
  (IsContained.of_le h).feedbackVertexNum_le

/-- Isomorphic graphs have equal feedback vertex numbers. -/
theorem feedbackVertexNum_congr (f : G ≃g H) : G.feedbackVertexNum = H.feedbackVertexNum :=
  le_antisymm f.isContained.feedbackVertexNum_le f.symm.isContained.feedbackVertexNum_le

private lemma IsCompClosed.isFeedbackVertexSet_iff {S T : Set V} (hS : G.IsCompClosed S) :
    G.IsFeedbackVertexSet T ↔
      (G.induce S).IsFeedbackVertexSet (Subtype.val ⁻¹' T) ∧
        (G.induce Sᶜ).IsFeedbackVertexSet (Subtype.val ⁻¹' T) := by
  have hS' : (G.induce Tᶜ).IsCompClosed (Subtype.val ⁻¹' S) := fun _ _ hu hadj ↦ hS hu hadj
  rw [SimpleGraph.isFeedbackVertexSet_iff, hS'.isAcyclic_iff,
    SimpleGraph.isFeedbackVertexSet_iff, SimpleGraph.isFeedbackVertexSet_iff]
  have e1 : (G.induce Tᶜ).induce (Subtype.val ⁻¹' S) ≃g
      (G.induce S).induce (Subtype.val ⁻¹' T)ᶜ := induceCommIso G Tᶜ S
  have e2 : (G.induce Tᶜ).induce (Subtype.val ⁻¹' S)ᶜ ≃g
      (G.induce Sᶜ).induce (Subtype.val ⁻¹' T)ᶜ := induceCommIso G Tᶜ Sᶜ
  rw [e1.isAcyclic_iff, e2.isAcyclic_iff]

/-- The feedback vertex number splits additively across any component-closed set and its
complement. -/
theorem IsCompClosed.feedbackVertexNum_eq_add {S : Set V} (hS : G.IsCompClosed S) :
    G.feedbackVertexNum = (G.induce S).feedbackVertexNum + (G.induce Sᶜ).feedbackVertexNum :=
  encard_min_eq_add (fun _ ↦ hS.isFeedbackVertexSet_iff) G.feedbackVertexNum_exists
    (G.induce S).feedbackVertexNum_exists (G.induce Sᶜ).feedbackVertexNum_exists
    (fun _ h ↦ h.feedbackVertexNum_le) (fun _ h ↦ h.feedbackVertexNum_le)
    (fun _ h ↦ h.feedbackVertexNum_le)

/-- Restricting a graph to its support preserves the feedback vertex number. -/
@[simp, grind =]
theorem feedbackVertexNum_induce_support :
    (G.induce G.support).feedbackVertexNum = G.feedbackVertexNum := by
  have h := isCompClosed_support (G := G) |>.feedbackVertexNum_eq_add
  rw [induce_support_compl_eq_bot, feedbackVertexNum_bot, add_zero] at h
  exact h.symm

/-- The feedback vertex number of each connected component is at most that of the whole graph. -/
theorem feedbackVertexNum_induce_comp_le (c : G.ConnectedComponent) :
    (G.induce c.supp).feedbackVertexNum ≤ G.feedbackVertexNum :=
  (isCompClosed_supp c).feedbackVertexNum_eq_add ▸ le_self_add

/-- For a graph with finitely many connected components, the feedback vertex number equals the sum
of the feedback vertex numbers of its connected components. -/
theorem feedbackVertexNum_eq_sum_components [Fintype G.ConnectedComponent] :
    G.feedbackVertexNum = ∑ c : G.ConnectedComponent, (G.induce c.supp).feedbackVertexNum := by
  classical
  have hfin : ∀ s : Finset G.ConnectedComponent,
      (G.induce (⋃ c ∈ s, c.supp)).feedbackVertexNum =
        ∑ c ∈ s, (G.induce c.supp).feedbackVertexNum := by
    intro s
    induction s using Finset.induction with
    | empty =>
      rw [show (⋃ c ∈ (∅ : Finset G.ConnectedComponent), c.supp) = ∅ by simp, Finset.sum_empty]
      exact feedbackVertexNum_of_subsingleton
    | @insert c s hcs ih =>
      set U : Set V := ⋃ c' ∈ insert c s, c'.supp
      set U' : Set V := ⋃ c' ∈ s, c'.supp
      have hsub_c : c.supp ⊆ U := fun _ hv ↦ Set.mem_biUnion (Finset.mem_insert_self c s) hv
      have hsub_s : U' ⊆ U := fun _ hv ↦ by
        rcases Set.mem_iUnion₂.mp hv with ⟨c', hc', hvc'⟩
        exact Set.mem_biUnion (Finset.mem_insert_of_mem hc') hvc'
      have hA : (G.induce U).IsCompClosed (Subtype.val ⁻¹' c.supp) :=
        fun _ _ hu hadj ↦ c.mem_supp_of_adj_mem_supp hu hadj
      have hcompl : (Subtype.val ⁻¹' c.supp : Set U)ᶜ = Subtype.val ⁻¹' U' := by
        ext ⟨v, hv⟩
        simp only [Set.mem_compl_iff, Set.mem_preimage]
        refine ⟨fun hvc ↦ ?_, fun hvU' hvc ↦ ?_⟩
        · rcases Set.mem_iUnion₂.mp hv with ⟨c', hc', hvc'⟩
          rcases Finset.mem_insert.mp hc' with rfl | hc's
          · exact absurd hvc' hvc
          · exact Set.mem_biUnion hc's hvc'
        · rcases Set.mem_iUnion₂.mp hvU' with ⟨c', hc's, hvc'⟩
          have hne : c ≠ c' := fun h ↦ hcs (h ▸ hc's)
          exact Set.disjoint_left.mp (G.pairwise_disjoint_supp_connectedComponent hne) hvc hvc'
      have e1 := induceSubtypeIso G hsub_c
      have e2 := (induceCongr (G.induce U) hcompl).trans (induceSubtypeIso G hsub_s)
      rw [hA.feedbackVertexNum_eq_add, feedbackVertexNum_congr e1, feedbackVertexNum_congr e2,
        ih, Finset.sum_insert hcs]
  have huniv : (⋃ c ∈ (Finset.univ : Finset G.ConnectedComponent), c.supp) = Set.univ := by
    ext v
    simp only [Set.mem_iUnion, Finset.mem_univ, ConnectedComponent.mem_supp_iff,
      Set.mem_univ, iff_true]
    exact ⟨G.connectedComponentMk v, trivial, rfl⟩
  rw [← feedbackVertexNum_congr (induceUnivIso G), ← huniv, hfin]

/-- If a graph has positive finite feedback vertex number `k` and every connected component already
has feedback vertex number at least `k`, then the graph is preconnected. -/
theorem preconnected_of_feedbackVertexNum_eq_of_forall_comp_ge {k : ℕ∞}
    (hk0 : 0 < k) (hktop : k ≠ ⊤) (heq : G.feedbackVertexNum = k)
    (hcomp : ∀ c : G.ConnectedComponent, k ≤ (G.induce c.supp).feedbackVertexNum) :
    G.Preconnected := by
  intro u v
  by_contra huv
  set c₁ := G.connectedComponentMk u; set c₂ := G.connectedComponentMk v
  have hsub : c₂.supp ⊆ c₁.suppᶜ :=
    (G.pairwise_disjoint_supp_connectedComponent fun h ↦ huv (ConnectedComponent.exact h)).symm
      |>.subset_compl_right
  have hle₂ : (G.induce c₂.supp).feedbackVertexNum ≤ (G.induce c₁.suppᶜ).feedbackVertexNum :=
    (G.induceHomOfLE hsub).isContained.feedbackVertexNum_le
  have hadd : k + k ≤ k := by
    calc k + k
        ≤ (G.induce c₁.supp).feedbackVertexNum + (G.induce c₂.supp).feedbackVertexNum :=
          add_le_add (hcomp c₁) (hcomp c₂)
      _ ≤ (G.induce c₁.supp).feedbackVertexNum + (G.induce c₁.suppᶜ).feedbackVertexNum :=
          add_le_add le_rfl hle₂
      _ = G.feedbackVertexNum := (isCompClosed_supp c₁).feedbackVertexNum_eq_add.symm
      _ = k := heq
  lift k to ℕ using hktop
  norm_cast at hk0 hadd
  omega

end FeedbackVertexSet

/-! ### 3. Structural Inequalities -/

section Inequalities

/-- Removing any single vertex `x` from a vertex cover `C` still leaves a feedback vertex set,
because every edge of `G.induce (C \ {x})ᶜ` is incident to `x` and hence forms an acyclic star. -/
theorem IsVertexCover.isFeedbackVertexSet_sdiff_singleton {C : Set V}
    (hC : G.IsVertexCover C) (x : V) : G.IsFeedbackVertexSet (C \ {x}) := by
  classical
  rw [isFeedbackVertexSet_iff]
  refine isAcyclic_of_forall_adj_le_eq
    (f := fun v : ((C \ {x})ᶜ : Set V) ↦ if v.val = x then (0 : ℕ) else 1) ?_
  intro v u w hvu hvw hu hw
  have hinc : ∀ a b : ((C \ {x})ᶜ : Set V), G.Adj a.val b.val → a.val = x ∨ b.val = x := by
    intro a b hab
    rcases hC hab with ha | hb
    · left; by_contra hax; exact a.property ⟨ha, hax⟩
    · right; by_contra hbx; exact b.property ⟨hb, hbx⟩
  by_cases hv : v.val = x
  · have hux : u.val ≠ x := fun h ↦ hvu.ne (Subtype.ext (hv.trans h.symm))
    simp [hv, hux] at hu
  · exact Subtype.ext (((hinc v u hvu).resolve_left hv).trans
      ((hinc v w hvw).resolve_left hv).symm)

/-- For every simple graph `G`, its feedback vertex number is at most `G.vertexCoverNum - 1`
in `ℕ∞`. -/
theorem feedbackVertexNum_le_vertexCoverNum_sub_one :
    G.feedbackVertexNum ≤ G.vertexCoverNum - 1 := by
  obtain ⟨C, hC_card, hC⟩ := G.vertexCoverNum_exists
  rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp [isVertexCover_empty.mp hC]
  · calc G.feedbackVertexNum
        ≤ (C \ {x}).encard := (hC.isFeedbackVertexSet_sdiff_singleton x).feedbackVertexNum_le
      _ = C.encard - 1 := Set.encard_sdiff_singleton_of_mem hx
      _ = G.vertexCoverNum - 1 := by rw [hC_card]

/-- Every graph with at least one edge and finite vertex cover number has feedback vertex number
strictly smaller than its vertex cover number. -/
theorem feedbackVertexNum_lt_vertexCoverNum (hG : G ≠ ⊥) (hfin : G.vertexCoverNum ≠ ⊤) :
    G.feedbackVertexNum < G.vertexCoverNum := by
  have hne0 : G.vertexCoverNum ≠ 0 := mt vertexCoverNum_eq_zero.mp hG
  have hle := feedbackVertexNum_le_vertexCoverNum_sub_one (G := G)
  have hfv : G.feedbackVertexNum ≠ ⊤ := ne_top_of_le_ne_top (by simp [hfin]) hle
  lift G.vertexCoverNum to ℕ using hfin with n hn
  lift G.feedbackVertexNum to ℕ using hfv with m hm
  have hn0 : 0 < n := by by_contra h; exact hne0 (by simp [show n = 0 by omega])
  have hmn : m ≤ n - 1 := by
    rw [← Nat.cast_one, ← ENat.natCast_sub] at hle
    exact Nat.cast_le.mp hle
  exact Nat.cast_lt.mpr (by omega)

/-- If `G` contains `m` vertex-disjoint triangles, then `G.vertexCoverNum ≥ 2 * m`. -/
theorem two_mul_le_vertexCoverNum_of_disjoint_triangles {m : ℕ}
    (f : Fin m → Fin 3 → V) (hf : Function.Injective (Function.uncurry f))
    (htri : ∀ (i : Fin m) (a b : Fin 3), a ≠ b → G.Adj (f i a) (f i b)) :
    (2 * m : ℕ∞) ≤ G.vertexCoverNum := by
  classical
  obtain ⟨C, hC_card, hC⟩ := G.vertexCoverNum_exists
  let S : Finset (Fin m × Fin 3) := Finset.univ.filter fun p ↦ f p.1 p.2 ∈ C
  have hcard_le : (S.card : ℕ∞) ≤ C.encard := by
    calc (S.card : ℕ∞) = (S : Set (Fin m × Fin 3)).encard :=
          (Set.encard_coe_eq_coe_finsetCard S).symm
      _ = ((Function.uncurry f) '' (S : Set (Fin m × Fin 3))).encard := (hf.encard_image _).symm
      _ ≤ C.encard := Set.encard_le_encard fun _ ⟨_, hp, h⟩ ↦ h ▸ (Finset.mem_filter.mp hp).2
  have hrow : ∀ i : Fin m, 2 ≤ (Finset.univ.filter fun a : Fin 3 ↦ f i a ∈ C).card := by
    intro i
    let A : Finset (Fin 3) := Finset.univ.filter fun a : Fin 3 ↦ f i a ∈ C
    have hAc : Aᶜ.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      by_contra hab
      exact (hC (htri i a b hab)).elim (by simpa [A] using ha) (by simpa [A] using hb)
    have hsum : A.card + Aᶜ.card = 3 := by rw [Finset.card_add_card_compl]; simp
    change 2 ≤ A.card
    omega
  have hS_ge : 2 * m ≤ S.card := by
    rw [show S.card = ∑ i : Fin m, (Finset.univ.filter fun a : Fin 3 ↦ f i a ∈ C).card by
      simp only [S, Finset.card_filter, Fintype.sum_prod_type]]
    calc 2 * m = ∑ _i : Fin m, 2 := by simp [mul_comm]
      _ ≤ ∑ i : Fin m, (Finset.univ.filter fun a : Fin 3 ↦ f i a ∈ C).card :=
          Finset.sum_le_sum fun i _ ↦ hrow i
  calc (2 * m : ℕ∞) = ((2 * m : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ (S.card : ℕ∞) := Nat.cast_le.mpr hS_ge
    _ ≤ C.encard := hcard_le
    _ = G.vertexCoverNum := hC_card

end Inequalities

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- `{0}` is a feedback vertex set of `cycleGraph 4`. -/
theorem isFeedbackVertexSet_cycleGraph_four_singleton :
    (cycleGraph 4).IsFeedbackVertexSet {0} := by
  rw [isFeedbackVertexSet_iff]
  let g : (cycleGraph 4).induce ({0}ᶜ : Set (Fin 4)) →g pathGraph 4 :=
    { toFun := Subtype.val
      map_rel' := by
        rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
        change (cycleGraph 4).Adj u v at huv
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hu hv
        fin_cases u <;> fin_cases v <;> simp_all [cycleGraph_adj, pathGraph_adj] }
  exact (isAcyclic_pathGraph 4).comap g Subtype.val_injective

/-- The empty set is not a feedback vertex set of `cycleGraph 4`. -/
theorem not_isFeedbackVertexSet_cycleGraph_four_empty :
    ¬ (cycleGraph 4).IsFeedbackVertexSet ∅ := by
  rw [isFeedbackVertexSet_empty, isAcyclic_iff_free_cycleGraph]
  push Not
  exact ⟨4, by omega, IsContained.refl _⟩

/-- The path graph on four vertices has feedback vertex number `0`. -/
theorem feedbackVertexNum_pathGraph_four : (pathGraph 4).feedbackVertexNum = 0 :=
  feedbackVertexNum_eq_zero.mpr (isAcyclic_pathGraph 4)

/-- The 4-cycle has feedback vertex number `1`. -/
theorem feedbackVertexNum_cycleGraph_four : (cycleGraph 4).feedbackVertexNum = 1 := by
  refine le_antisymm
    (by simpa using isFeedbackVertexSet_cycleGraph_four_singleton.feedbackVertexNum_le) ?_
  have hne : (cycleGraph 4).feedbackVertexNum ≠ 0 := fun h0 ↦
    not_isFeedbackVertexSet_cycleGraph_four_empty
      (isFeedbackVertexSet_empty.mpr (feedbackVertexNum_eq_zero.mp h0))
  exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne)

/-- The complete graph `K₄` on `Fin 4` has feedback vertex number `2`. -/
theorem feedbackVertexNum_completeGraph_fin_four :
    (completeGraph (Fin 4)).feedbackVertexNum = 2 := by
  classical
  refine le_antisymm ?_ ?_
  · have hS : (completeGraph (Fin 4)).IsFeedbackVertexSet ({0, 1} : Set (Fin 4)) := by
      rw [isFeedbackVertexSet_iff]
      refine IsAcyclic.of_card_le_two ?_
      rw [ENat.card_coe_set_eq,
        show (({0, 1} : Set (Fin 4))ᶜ) = {2, 3} by ext x; fin_cases x <;> decide,
        Set.encard_pair (by decide : (2 : Fin 4) ≠ 3)]
    calc (completeGraph (Fin 4)).feedbackVertexNum
        ≤ ({0, 1} : Set (Fin 4)).encard := hS.feedbackVertexNum_le
      _ = 2 := Set.encard_pair (by decide : (0 : Fin 4) ≠ 1)
  · obtain ⟨S, hS_card, hS⟩ := (completeGraph (Fin 4)).feedbackVertexNum_exists
    rw [← hS_card]
    by_contra hlt; push Not at hlt
    have hS_fin : S.toFinset.card < 2 := Nat.cast_lt.mp <| by
      rwa [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
    have hcard_compl : 3 ≤ S.toFinsetᶜ.card := by
      have hsum : S.toFinset.card + S.toFinsetᶜ.card = 4 := by
        rw [Finset.card_add_card_compl]; simp
      omega
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcard_compl
    let emb : {x // x ∈ t} ↪ (Sᶜ : Set (Fin 4)) :=
      ⟨fun x ↦ ⟨x.val, by have hx := ht_sub x.property; simpa using hx⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (fun z : (Sᶜ : Set (Fin 4)) ↦ z.val) h)⟩
    let u : Finset (Sᶜ : Set (Fin 4)) := t.attach.map emb
    exact hS.cliqueFree_three u ⟨fun _ _ _ _ hab ↦ Subtype.coe_ne_coe.mpr hab, by simp [u, ht_card]⟩

/-- Non-vacuity positive witness: `{0, 1}` is component-closed in
`SimpleGraph.edge (0 : Fin 3) 1`. -/
theorem isCompClosed_edge_fin_three :
    (SimpleGraph.edge (0 : Fin 3) 1).IsCompClosed ({0, 1} : Set (Fin 3)) := by
  intro u v _ huv
  fin_cases u <;> fin_cases v <;> simp_all [SimpleGraph.edge]

/-- Non-vacuity negative witness: `{0}` is not component-closed in
`SimpleGraph.edge (0 : Fin 3) 1`. -/
theorem not_isCompClosed_edge_fin_three :
    ¬ (SimpleGraph.edge (0 : Fin 3) 1).IsCompClosed ({0} : Set (Fin 3)) := fun h ↦
  (by decide : (1 : Fin 3) ≠ 0) (h (u := 0) (v := 1) rfl (by simp [SimpleGraph.edge]))

/-- Non-vacuity positive witness: `pathGraph 3` has no isolated vertices. -/
theorem hasNoIsolatedVertices_pathGraph_three : (pathGraph 3).HasNoIsolatedVertices := by
  intro v
  fin_cases v
  · exact ⟨1, by simp [pathGraph_adj]⟩
  · exact ⟨0, by simp [pathGraph_adj]⟩
  · exact ⟨1, by simp [pathGraph_adj]⟩

/-- Non-vacuity negative witness: `SimpleGraph.edge (0 : Fin 3) 1` has isolated vertex `2`. -/
theorem not_hasNoIsolatedVertices_edge_fin_three :
    ¬ (SimpleGraph.edge (0 : Fin 3) 1).HasNoIsolatedVertices := by
  intro h; obtain ⟨w, hw⟩ := h 2
  fin_cases w <;> simp [SimpleGraph.edge] at hw

end Witnesses

end SimpleGraph
