module

public import PaperLib.Combinatorics.GraphMinor.PumpkinPacking
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Biconnected Graphs, Cut-Vertex Separations, and Block Confinement of Pumpkin Models

This module connects `SimpleGraph.IsBiconnected` to `TauCeti`'s `IsCutVertex` and
`IsVertexConnected 2` API and proves block confinement and exact additivity of edge-disjoint
$\theta_r$-packings and edge-hitting covers across $1$-vertex separations:

1. **Biconnectedness (`SimpleGraph.IsBiconnected`)**: `G.Connected ∧ ∀ v, ¬ G.IsCutVertex v`,
   bridged to `TauCeti`'s `G.IsVertexConnected 2` via `isVertexConnected_two_iff_isBiconnected`,
   isomorphism invariance, vertex-deletion connectedness
   (`IsBiconnected.connected_induce_compl_singleton_of_pos_degree`), and $1$-vertex separation
   existence when `¬ G.IsBiconnected`.
2. **Walk retraction and model confinement**: across any $1$-vertex separation `(U₁, U₂)` with
   `U₁ ∩ U₂ ⊆ {v}` and no edges between `U₁ \ U₂` and `U₂ \ U₁`, connected sets retract into
   `A ∩ U₁`, and every subgraph $\theta_r$-model (`1 ≤ r`) restricts to a $\theta_r$-model in
   `U₁` or in `U₂`.
3. **Exact block-separation additivity and biconnected reduction**:
   `pumpkinEdgePack_eq_add_of_inter_subset_singleton`,
   `pumpkinEdgeCover_eq_add_of_inter_subset_singleton`, and the strong-induction reduction
   `pumpkinEdgeCover_le_of_biconnected_bound` transferring superadditive cover bounds from
   biconnected graphs to all finite simple graphs.
4. **Nontrivial separation witnesses**: `completeGraph (Fin 3)` is biconnected while `pathGraph 3`
   has cut vertex `1` and is not biconnected.

## Main declarations

* `SimpleGraph.IsBiconnected`, `SimpleGraph.isBiconnected_def`, `SimpleGraph.isBiconnected_iff`,
  `SimpleGraph.isVertexConnected_two_iff_isBiconnected`,
  `SimpleGraph.IsVertexConnected.isBiconnected`, `SimpleGraph.Iso.isCutVertex_iff`,
  `SimpleGraph.Iso.isBiconnected_iff`,
  `SimpleGraph.Connected.isCutVertex_iff_not_preconnected`,
  `SimpleGraph.IsBiconnected.preconnected_induce_compl_singleton`,
  `SimpleGraph.IsBiconnected.connected_induce_compl_singleton_of_nontrivial`,
  `SimpleGraph.IsBiconnected.connected_induce_compl_singleton_of_pos_degree`.
* `SimpleGraph.exists_disjoint_separation_of_not_preconnected`,
  `SimpleGraph.exists_cutVertex_separation_of_isCutVertex`,
  `SimpleGraph.exists_separation_of_not_isBiconnected`.
* `SimpleGraph.Connected.induce_inter_of_nonempty_of_inter_subset_singleton`,
  `SimpleGraph.IsEdgePumpkinModel.induce_inter_left_or_right_of_inter_subset_singleton`,
  `SimpleGraph.Subgraph.disjoint_edgeSet_of_verts_subset_of_inter_subset_singleton`.
* `SimpleGraph.pumpkinEdgePack_induce_add_le_union_of_inter_subset_singleton`,
  `SimpleGraph.pumpkinEdgePack_induce_union_eq_add_of_inter_subset_singleton`,
  `SimpleGraph.pumpkinEdgePack_eq_add_of_inter_subset_singleton`,
  `SimpleGraph.pumpkinEdgeCover_le_add_of_inter_subset_singleton`,
  `SimpleGraph.pumpkinEdgeCover_eq_add_of_inter_subset_singleton`,
  `SimpleGraph.pumpkinEdgeCover_le_of_biconnected_bound`.
* `SimpleGraph.isBiconnected_completeGraph_fin3`,
  `SimpleGraph.not_isBiconnected_pathGraph_three`,
  `SimpleGraph.exists_nontrivial_isBiconnected_and_not`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### Biconnectedness and TauCeti connectivity bridge -/

section Biconnected

variable {V W : Type*}

/-- A simple graph `G` is *biconnected* (`SimpleGraph.IsBiconnected G`) if it is connected and has
no cut vertex (matching the block characterization in `TauCeti`). -/
def IsBiconnected (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ v : V, ¬ G.IsCutVertex v

/-- Definitional expansion of `SimpleGraph.IsBiconnected`. -/
lemma isBiconnected_def (G : SimpleGraph V) :
    G.IsBiconnected = (G.Connected ∧ ∀ v : V, ¬ G.IsCutVertex v) := rfl

@[simp, grind =]
lemma isBiconnected_iff {G : SimpleGraph V} :
    G.IsBiconnected ↔ G.Connected ∧ ∀ v : V, ¬ G.IsCutVertex v := Iff.rfl

theorem IsBiconnected.connected {G : SimpleGraph V} (h : G.IsBiconnected) : G.Connected := h.1

theorem IsBiconnected.not_isCutVertex {G : SimpleGraph V} (h : G.IsBiconnected) (v : V) :
    ¬ G.IsCutVertex v := h.2 v

/-- Bridge to `TauCeti`: a graph is `2`-vertex-connected iff it has at least `3` vertices and is
biconnected. -/
theorem isVertexConnected_two_iff_isBiconnected {G : SimpleGraph V} :
    G.IsVertexConnected 2 ↔ 3 ≤ ENat.card V ∧ G.IsBiconnected :=
  isVertexConnected_two_iff

/-- Every `2`-vertex-connected graph is biconnected. -/
theorem IsVertexConnected.isBiconnected {G : SimpleGraph V} (h : G.IsVertexConnected 2) :
    G.IsBiconnected := (isVertexConnected_two_iff_isBiconnected.mp h).2

private theorem isCutVertex_map_iso {U₁ U₂ : Type*} {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}
    (φ : G₁ ≃g G₂) (x : U₁) (hx : G₁.IsCutVertex x) : G₂.IsCutVertex (φ x) := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hx ⊢
  obtain ⟨u, w, hux, hwx, hreach, hall⟩ := hx
  refine ⟨φ u, φ w, φ.injective.ne hux, φ.injective.ne hwx, hreach.map φ.toHom, fun p ↦ ?_⟩
  have hmem := hall ((p.map φ.symm.toHom).copy (φ.symm_apply_apply u) (φ.symm_apply_apply w))
  rw [Walk.support_copy, Walk.support_map, List.mem_map] at hmem
  obtain ⟨y, hy, hyx⟩ := hmem
  exact (φ.symm_apply_eq.mp hyx) ▸ hy

private theorem isCutVertex_iso_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    H.IsCutVertex (e v) ↔ G.IsCutVertex v :=
  ⟨fun h ↦ by simpa using isCutVertex_map_iso e.symm (e v) h, isCutVertex_map_iso e v⟩

/-- Graph isomorphisms preserve and reflect biconnectedness. -/
theorem Iso.isBiconnected_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    H.IsBiconnected ↔ G.IsBiconnected := by
  refine ⟨fun ⟨hc, hcut⟩ ↦ ⟨e.connected_iff.mpr hc,
      fun v hv ↦ hcut (e v) ((isCutVertex_iso_iff e v).mpr hv)⟩,
    fun ⟨hc, hcut⟩ ↦ ⟨e.connected_iff.mp hc, fun w hw ↦ ?_⟩⟩
  have := (isCutVertex_iso_iff e (e.symm w)).mp (by simpa using hw)
  exact hcut (e.symm w) this

/-- In a connected simple graph, `v` is a cut vertex iff `G.induce {v}ᶜ` is not preconnected. -/
theorem Connected.isCutVertex_iff_not_preconnected {G : SimpleGraph V} (hG : G.Connected) {v : V} :
    G.IsCutVertex v ↔ ¬ (G.induce {v}ᶜ).Preconnected := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  constructor
  · rintro ⟨u, w, huv, hwv, -, hall⟩ hpre
    obtain ⟨p⟩ := hpre ⟨u, huv⟩ ⟨w, hwv⟩
    have hv : v ∈ (p.map (Embedding.induce ({v}ᶜ : Set V)).toHom).support :=
      hall (p.map (Embedding.induce ({v}ᶜ : Set V)).toHom)
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨y, _, hyv⟩ := hv
    exact y.property hyv
  · intro hnot
    have hex : ∃ u w : ({v}ᶜ : Set V), ¬ (G.induce {v}ᶜ).Reachable u w := by
      by_contra hall; push Not at hall; exact hnot hall
    obtain ⟨⟨u, hu⟩, ⟨w, hw⟩, hnr⟩ := hex
    refine ⟨u, w, hu, hw, hG.preconnected u w, fun p ↦ ?_⟩
    by_contra hvp
    exact hnr ⟨p.induce {v}ᶜ fun z hz hzv ↦ hvp (hzv ▸ hz)⟩

/-- Deleting any vertex from a biconnected graph leaves a preconnected induced subgraph. -/
theorem IsBiconnected.preconnected_induce_compl_singleton {G : SimpleGraph V}
    (hG : G.IsBiconnected) (v : V) : (G.induce {v}ᶜ).Preconnected := by
  by_contra hnot
  exact hG.not_isCutVertex v (hG.connected.isCutVertex_iff_not_preconnected.mpr hnot)

/-- Deleting any vertex from a biconnected graph on a nontrivial vertex type leaves a connected
induced subgraph. -/
theorem IsBiconnected.connected_induce_compl_singleton_of_nontrivial [Nontrivial V]
    {G : SimpleGraph V} (hG : G.IsBiconnected) (v : V) : (G.induce {v}ᶜ).Connected := by
  obtain ⟨w, hwv⟩ := exists_ne v
  exact (connected_iff _).mpr ⟨hG.preconnected_induce_compl_singleton v, ⟨⟨w, hwv⟩⟩⟩

/-- Deleting a vertex with positive degree from a biconnected graph leaves a connected induced
subgraph. -/
theorem IsBiconnected.connected_induce_compl_singleton_of_pos_degree {G : SimpleGraph V}
    (hG : G.IsBiconnected) {v : V} [Fintype (G.neighborSet v)] (hdeg : 0 < G.degree v) :
    (G.induce {v}ᶜ).Connected := by
  have : Nontrivial V := by
    have hne : (G.neighborFinset v).Nonempty := Finset.card_pos.mp hdeg
    obtain ⟨w, hw⟩ := hne
    exact ⟨w, v, ((G.mem_neighborFinset v w).mp hw).ne'⟩
  exact hG.connected_induce_compl_singleton_of_nontrivial v

/-- In a finite non-preconnected graph, `Set.univ` splits into two disjoint subsets with no edges
between them and strictly fewer vertices than `V`. -/
theorem exists_disjoint_separation_of_not_preconnected [Finite V] {G : SimpleGraph V}
    (hG : ¬ G.Preconnected) :
    ∃ U₁ U₂ : Set V, U₁ ∪ U₂ = Set.univ ∧ Disjoint U₁ U₂ ∧
      (∀ x ∈ U₁, ∀ y ∈ U₂, ¬ G.Adj x y) ∧
      Nat.card U₁ < Nat.card V ∧ Nat.card U₂ < Nat.card V := by
  have hex : ∃ x y : V, ¬ G.Reachable x y := by by_contra hall; push Not at hall; exact hG hall
  obtain ⟨x, y, hxy⟩ := hex
  let U₁ : Set V := {z : V | G.Reachable x z}
  let U₂ : Set V := U₁ᶜ
  refine ⟨U₁, U₂, Set.union_compl_self U₁, disjoint_compl_right,
    fun a ha b hb hadj ↦ hb (ha.trans hadj.reachable), ?_, ?_⟩
  · rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
    exact Set.ncard_lt_ncard ⟨Set.subset_univ U₁, fun h ↦ hxy (h (Set.mem_univ y))⟩ Set.finite_univ
  · rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
    exact Set.ncard_lt_ncard ⟨Set.subset_univ U₂, fun h ↦ h (Set.mem_univ x) .rfl⟩ Set.finite_univ

/-- In a finite connected graph with a cut vertex `v`, `Set.univ` splits into two subsets meeting
only inside `{v}` with strictly fewer vertices than `V` and no edges between `U₁ \ U₂` and
`U₂ \ U₁`. -/
theorem exists_cutVertex_separation_of_isCutVertex [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {v : V} (hv : G.IsCutVertex v) :
    ∃ U₁ U₂ : Set V, U₁ ∪ U₂ = Set.univ ∧ U₁ ∩ U₂ ⊆ {v} ∧
      (∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ G.Adj x y) ∧
      Nat.card U₁ < Nat.card V ∧ Nat.card U₂ < Nat.card V := by
  obtain ⟨W₁, W₂, hWcov, hWdisj, hWadj, hWcard₁, hWcard₂⟩ :=
    exists_disjoint_separation_of_not_preconnected (hG.isCutVertex_iff_not_preconnected.mp hv)
  let U₁ : Set V := insert v (Subtype.val '' W₁)
  let U₂ : Set V := insert v (Subtype.val '' W₂)
  refine ⟨U₁, U₂, ?_, ?_, ?_, ?_, ?_⟩
  · ext z
    simp only [U₁, U₂, Set.mem_union, Set.mem_insert_iff, Set.mem_image, Set.mem_univ, iff_true]
    by_cases hzv : z = v
    · exact Or.inl (Or.inl hzv)
    · rcases hWcov.symm ▸ Set.mem_univ (⟨z, hzv⟩ : ({v}ᶜ : Set V)) with hz₁ | hz₂
      · exact Or.inl (Or.inr ⟨⟨z, hzv⟩, hz₁, rfl⟩)
      · exact Or.inr (Or.inr ⟨⟨z, hzv⟩, hz₂, rfl⟩)
  · rintro z ⟨rfl | ⟨w₁, hw₁, rfl⟩, hz₂⟩
    · rfl
    · rcases hz₂ with hzv | ⟨w₂, hw₂, heq⟩
      · exact hzv
      · exact (Set.disjoint_left.mp hWdisj hw₁ ((Subtype.ext heq.symm : w₁ = w₂) ▸ hw₂)).elim
  · rintro x ⟨rfl | ⟨w₁, hw₁, rfl⟩, hx₂⟩ y ⟨rfl | ⟨w₂, hw₂, rfl⟩, hy₂⟩ hadj
    · exact hx₂ (Set.mem_insert _ _)
    · exact hx₂ (Set.mem_insert _ _)
    · exact hy₂ (Set.mem_insert _ _)
    · exact hWadj w₁ hw₁ w₂ hw₂ hadj
  · have hne₂ : W₂.Nonempty := by
      by_contra hmt
      rw [Set.not_nonempty_iff_eq_empty] at hmt
      rw [hmt, Set.union_empty] at hWcov
      rw [hWcov, Nat.card_coe_set_eq, Set.ncard_univ] at hWcard₁
      exact Nat.lt_irrefl _ hWcard₁
    obtain ⟨w₂, hw₂⟩ := hne₂
    rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
    refine Set.ncard_lt_ncard ⟨Set.subset_univ U₁, fun huniv ↦ ?_⟩ Set.finite_univ
    rcases huniv (Set.mem_univ w₂.val) with hzv | ⟨w₁, hw₁, heq⟩
    · exact w₂.property hzv
    · exact Set.disjoint_left.mp hWdisj hw₁ ((Subtype.ext heq : w₁ = w₂) ▸ hw₂)
  · have hne₁ : W₁.Nonempty := by
      by_contra hmt
      rw [Set.not_nonempty_iff_eq_empty] at hmt
      rw [hmt, Set.empty_union] at hWcov
      rw [hWcov, Nat.card_coe_set_eq, Set.ncard_univ] at hWcard₂
      exact Nat.lt_irrefl _ hWcard₂
    obtain ⟨w₁, hw₁⟩ := hne₁
    rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
    refine Set.ncard_lt_ncard ⟨Set.subset_univ U₂, fun huniv ↦ ?_⟩ Set.finite_univ
    rcases huniv (Set.mem_univ w₁.val) with hzv | ⟨w₂, hw₂, heq⟩
    · exact w₁.property hzv
    · exact Set.disjoint_left.mp hWdisj hw₁ ((Subtype.ext heq.symm : w₁ = w₂) ▸ hw₂)

/-- Every finite nonempty graph that is not biconnected admits a separation `(U₁, U₂)` meeting in
at most one vertex with strictly smaller vertex counts. -/
theorem exists_separation_of_not_isBiconnected [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : ¬ G.IsBiconnected) :
    ∃ (U₁ U₂ : Set V) (v : V), U₁ ∪ U₂ = Set.univ ∧ U₁ ∩ U₂ ⊆ {v} ∧
      (∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ G.Adj x y) ∧
      Nat.card U₁ < Nat.card V ∧ Nat.card U₂ < Nat.card V := by
  by_cases hpre : G.Preconnected
  · have hconn : G.Connected := ⟨hpre⟩
    have hcut : ∃ v : V, G.IsCutVertex v := by
      by_contra hno; push Not at hno; exact hG ⟨hconn, hno⟩
    obtain ⟨v, hv⟩ := hcut
    obtain ⟨U₁, U₂, hcov, hinter, hadj, hc₁, hc₂⟩ :=
      exists_cutVertex_separation_of_isCutVertex hconn hv
    exact ⟨U₁, U₂, v, hcov, hinter, hadj, hc₁, hc₂⟩
  · obtain ⟨U₁, U₂, hcov, hdisj, hadj, hc₁, hc₂⟩ :=
      exists_disjoint_separation_of_not_preconnected hpre
    exact ⟨U₁, U₂, Classical.arbitrary V, hcov, by rw [hdisj.inter_eq]; exact Set.empty_subset _,
      fun x hx y hy ↦ hadj x hx.1 y hy.1, hc₁, hc₂⟩

end Biconnected

/-! ### Walk retraction and block confinement across $1$-vertex separations -/

section BlockConfinement

open PaperLib.SimpleGraph

variable {V : Type*}

/-- Walk retraction across a $1$-vertex separation: if `U₁ ∩ U₂ ⊆ {v}` and no edge of `H` joins
`U₁ \ U₂` to `U₂ \ U₁`, then for any connected `H.induce A` with `A ⊆ U₁ ∪ U₂` and
`(A ∩ U₁).Nonempty`, `A ∩ U₁` induces a connected subgraph of `H`. -/
theorem Connected.induce_inter_of_nonempty_of_inter_subset_singleton {H : SimpleGraph V}
    {U₁ U₂ A : Set V} {v : V} (hinter : U₁ ∩ U₂ ⊆ {v})
    (hno : ∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ H.Adj x y)
    (hA : A ⊆ U₁ ∪ U₂) (hconn : (H.induce A).Connected) (hne : (A ∩ U₁).Nonempty) :
    (H.induce (A ∩ U₁)).Connected := by
  classical
  have : Nonempty ↑(A ∩ U₁) := hne.to_subtype
  by_cases hv : v ∈ A ∩ U₁
  · let r : A → ↑(A ∩ U₁) := fun x ↦ if hx : x.val ∈ U₁ then ⟨x.val, x.property, hx⟩ else ⟨v, hv⟩
    have hstep : ∀ {x y : A}, H.Adj x.val y.val → (H.induce (A ∩ U₁)).Reachable (r x) (r y) := by
      intro x y hadj
      by_cases hx : x.val ∈ U₁ <;> by_cases hy : y.val ∈ U₁
      · simp only [r, hx, hy, ↓reduceDIte]; exact Adj.reachable hadj
      · have hx₂ : x.val ∈ U₂ := by
          by_contra hx₂; exact hno x.val ⟨hx, hx₂⟩ y.val ⟨(hA y.property).resolve_left hy, hy⟩ hadj
        have hxv : x.val = v := hinter ⟨hx, hx₂⟩
        simp only [r, hx, hy, ↓reduceDIte]
        rw [show (⟨x.val, x.property, hx⟩ : ↑(A ∩ U₁)) = ⟨v, hv⟩ from Subtype.ext hxv]
      · have hy₂ : y.val ∈ U₂ := by
          by_contra hy₂; exact hno y.val ⟨hy, hy₂⟩ x.val ⟨(hA x.property).resolve_left hx, hx⟩
              hadj.symm
        have hyv : y.val = v := hinter ⟨hy, hy₂⟩
        simp only [r, hx, hy, ↓reduceDIte]
        rw [show (⟨y.val, y.property, hy⟩ : ↑(A ∩ U₁)) = ⟨v, hv⟩ from Subtype.ext hyv]
      · simp only [r, hx, hy, ↓reduceDIte, Reachable.rfl]
    have hwalk : ∀ {x y : A}, (H.induce A).Walk x y →
        (H.induce (A ∩ U₁)).Reachable (r x) (r y) := by
      intro x y p; induction p with
      | nil => exact .rfl
      | cons hadj _ ih => exact (hstep hadj).trans ih
    refine ⟨fun a b ↦ ?_⟩
    have ha : r ⟨a.val, a.property.1⟩ = a := by simp [r, a.property.2]
    have hb : r ⟨b.val, b.property.1⟩ = b := by simp [r, b.property.2]
    obtain ⟨p⟩ := hconn.preconnected ⟨a.val, a.property.1⟩ ⟨b.val, b.property.1⟩
    rw [← ha, ← hb]; exact hwalk p
  · have hno_cross : ∀ x ∈ A ∩ U₁, ∀ y ∈ A \ U₁, ¬ H.Adj x y := fun x hx y hy hadj ↦ by
      have hx₂ : x ∈ U₂ := by
        by_contra hx₂; exact hno x ⟨hx.2, hx₂⟩ y ⟨(hA hy.1).resolve_left hy.2, hy.2⟩ hadj
      exact hv (hinter ⟨hx.2, hx₂⟩ ▸ hx)
    have hsub : A ⊆ (A ∩ U₁) ∪ (A \ U₁) :=
      fun x hx ↦ if hx₁ : x ∈ U₁ then Or.inl ⟨hx, hx₁⟩ else Or.inr ⟨hx, hx₁⟩
    rcases hconn.subset_left_or_subset_right_of_no_edges hsub
        (Set.disjoint_sdiff_right.mono_left Set.inter_subset_right) hno_cross with h₁ | h₂
    · exact (Set.Subset.antisymm Set.inter_subset_left h₁).symm ▸ hconn
    · obtain ⟨x, hxA, hxU₁⟩ := hne; exact ((h₂ hxA).2 hxU₁).elim

private lemma IsEdgePumpkinModel.induce_inter_of_branch_subset_sdiff {G : SimpleGraph V} {r : ℕ}
    (hr : 1 ≤ r) {U₁ U₂ A B : Set V} {v : V} {M : G.Subgraph}
    (hinter : U₁ ∩ U₂ ⊆ {v}) (hno : ∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ G.Adj x y)
    (hMV : M.verts ⊆ U₁ ∪ U₂) (hverts : A ∪ B = M.verts) (hBne : B.Nonempty) (hdisj : Disjoint A B)
    (hcA : (M.induce A).Connected) (hcB : (M.induce B).Connected)
    (hcross : (r : ENat) ≤ (M.edgeSet ∩ G.crossEdges A B).encard) (hB : B ⊆ U₁ \ U₂) :
    G.IsEdgePumpkinModel r (M.induce (M.verts ∩ U₁)) := by
  let M₁ := M.induce (M.verts ∩ U₁)
  have hBU₁ : B ⊆ U₁ := fun x hx ↦ (hB hx).1
  have hAU : A ⊆ M.verts := hverts ▸ Set.subset_union_left
  have hBU : B ⊆ M.verts := hverts ▸ Set.subset_union_right
  have hM₁_verts : (A ∩ U₁) ∪ B = M₁.verts := by
    ext x
    simp only [M₁, Subgraph.induce_verts, ← hverts, Set.mem_inter_iff, Set.mem_union]
    exact ⟨fun hx ↦ hx.elim (fun ⟨hxA, hxU₁⟩ ↦ ⟨Or.inl hxA, hxU₁⟩)
      (fun hxB ↦ ⟨Or.inr hxB, hBU₁ hxB⟩),
      fun ⟨hxAB, hxU₁⟩ ↦ hxAB.imp (fun hxA ↦ ⟨hxA, hxU₁⟩) id⟩
  have hcross_sub : M.edgeSet ∩ G.crossEdges A B ⊆ M₁.edgeSet ∩ G.crossEdges (A ∩ U₁) B := by
    rintro _ ⟨heM, heE, a, ha, b, hb, rfl⟩
    have haU₁ : a ∈ U₁ := by
      by_contra haU₁
      exact hno b (hB hb) a ⟨(hMV (hAU ha)).resolve_left haU₁, haU₁⟩ (G.mem_edgeSet.mp heE).symm
    exact ⟨⟨⟨hAU ha, haU₁⟩, ⟨hBU hb, hBU₁ hb⟩, heM⟩, heE, a, ⟨ha, haU₁⟩, b, hb, rfl⟩
  have hne_cross : (M.edgeSet ∩ G.crossEdges A B).Nonempty := by
    rw [← Set.encard_pos]
    exact lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < r)) hcross
  obtain ⟨_, he₀⟩ := hne_cross
  obtain ⟨_, _, a₀, ha₀, _, _, _⟩ := hcross_sub he₀
  have hconnA_span : (M.spanningCoe.induce A).Connected :=
    (subgraph_induce_connected_iff_spanningCoe M A).mp hcA
  have hno_M : ∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ M.spanningCoe.Adj x y :=
    fun x hx y hy hadj ↦ hno x hx y hy (M.adj_sub hadj)
  have hconnA₁_span : (M.spanningCoe.induce (A ∩ U₁)).Connected :=
    hconnA_span.induce_inter_of_nonempty_of_inter_subset_singleton hinter hno_M
      (hAU.trans hMV) ⟨a₀, ha₀⟩
  have hisoA₁ : M.spanningCoe.induce (A ∩ U₁) ≃g M₁.spanningCoe.induce (A ∩ U₁) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := @fun x y ↦
        ⟨fun h ↦ h.2.2, fun h ↦ ⟨⟨hAU x.property.1, x.property.2⟩, ⟨hAU y.property.1,
            y.property.2⟩, h⟩⟩ }
  have hisoB₁ : M.spanningCoe.induce B ≃g M₁.spanningCoe.induce B :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := @fun x y ↦
        ⟨fun h ↦ h.2.2, fun h ↦ ⟨⟨hBU x.property, hBU₁ x.property⟩, ⟨hBU y.property, hBU₁
            y.property⟩, h⟩⟩ }
  refine ⟨A ∩ U₁, B, hM₁_verts, ⟨a₀, ha₀⟩, hBne, hdisj.mono_left Set.inter_subset_left,
    (subgraph_induce_connected_iff_spanningCoe M₁ (A ∩ U₁)).mpr
      ((Iso.connected_iff hisoA₁).mp hconnA₁_span),
    (subgraph_induce_connected_iff_spanningCoe M₁ B).mpr
      ((Iso.connected_iff hisoB₁).mp ((subgraph_induce_connected_iff_spanningCoe M B).mp hcB)),
    hcross.trans (Set.encard_le_encard hcross_sub)⟩

/-- Confinement of subgraph $\theta_r$-models across a $1$-vertex separation (`1 ≤ r`): if
`U₁ ∩ U₂ ⊆ {v}`, no edge joins `U₁ \ U₂` to `U₂ \ U₁`, and `M.verts ⊆ U₁ ∪ U₂`, then either
`M.induce (M.verts ∩ U₁)` or `M.induce (M.verts ∩ U₂)` is a subgraph $\theta_r$-model in `G`. -/
theorem IsEdgePumpkinModel.induce_inter_left_or_right_of_inter_subset_singleton
    {G : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r) {U₁ U₂ : Set V} {v : V} {M : G.Subgraph}
    (hinter : U₁ ∩ U₂ ⊆ {v}) (hno : ∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ G.Adj x y)
    (hMV : M.verts ⊆ U₁ ∪ U₂) (hM : G.IsEdgePumpkinModel r M) :
    G.IsEdgePumpkinModel r (M.induce (M.verts ∩ U₁)) ∨
      G.IsEdgePumpkinModel r (M.induce (M.verts ∩ U₂)) := by
  classical
  obtain ⟨A, B, hverts, hAne, hBne, hdisj, hcA, hcB, hcross⟩ := hM
  have hinter' : U₂ ∩ U₁ ⊆ {v} := Set.inter_comm U₂ U₁ ▸ hinter
  have hno' : ∀ x ∈ U₂ \ U₁, ∀ y ∈ U₁ \ U₂, ¬ G.Adj x y :=
    fun x hx y hy hadj ↦ hno y hy x hx hadj.symm
  have hMV' : M.verts ⊆ U₂ ∪ U₁ := Set.union_comm U₁ U₂ ▸ hMV
  have hdisj_sdiff : Disjoint (U₁ \ U₂) (U₂ \ U₁) :=
    Set.disjoint_sdiff_right.mono_left Set.sdiff_subset
  have splitSub : ∀ {C : Set V}, C ⊆ M.verts → v ∉ C → C ⊆ (U₁ \ U₂) ∪ (U₂ \ U₁) := by
    intro C hCM hvC x hxC
    rcases hMV (hCM hxC) with hx₁ | hx₂
    · by_cases hx₂' : x ∈ U₂
      · exact (hvC (hinter ⟨hx₁, hx₂'⟩ ▸ hxC)).elim
      · exact Or.inl ⟨hx₁, hx₂'⟩
    · by_cases hx₁' : x ∈ U₁
      · exact (hvC (hinter ⟨hx₁', hx₂⟩ ▸ hxC)).elim
      · exact Or.inr ⟨hx₂, hx₁'⟩
  by_cases hvB : v ∈ B
  · have hvA : v ∉ A := Set.disjoint_right.mp hdisj hvB
    have hGconnA := connected_induce_of_subgraph_induce_connected hcA
    have hverts' : B ∪ A = M.verts := Set.union_comm A B ▸ hverts
    have hcross' : (r : ENat) ≤ (M.edgeSet ∩ G.crossEdges B A).encard :=
      G.crossEdges_comm A B ▸ hcross
    rcases hGconnA.subset_left_or_subset_right_of_no_edges
        (splitSub (hverts ▸ Set.subset_union_left) hvA) hdisj_sdiff hno with hA₁ | hA₂
    · exact Or.inl (IsEdgePumpkinModel.induce_inter_of_branch_subset_sdiff hr hinter hno hMV
        hverts' hAne hdisj.symm hcB hcA hcross' hA₁)
    · exact Or.inr (IsEdgePumpkinModel.induce_inter_of_branch_subset_sdiff hr hinter' hno' hMV'
        hverts' hAne hdisj.symm hcB hcA hcross' hA₂)
  · have hGconnB := connected_induce_of_subgraph_induce_connected hcB
    rcases hGconnB.subset_left_or_subset_right_of_no_edges
        (splitSub (hverts ▸ Set.subset_union_right) hvB) hdisj_sdiff hno with hB₁ | hB₂
    · exact Or.inl (IsEdgePumpkinModel.induce_inter_of_branch_subset_sdiff hr hinter hno hMV
        hverts hBne hdisj hcA hcB hcross hB₁)
    · exact Or.inr (IsEdgePumpkinModel.induce_inter_of_branch_subset_sdiff hr hinter' hno' hMV'
        hverts hBne hdisj hcA hcB hcross hB₂)

/-- Two subgraphs whose vertex sets lie in `U₁` and `U₂` with `U₁ ∩ U₂ ⊆ {v}` are edge-disjoint. -/
theorem Subgraph.disjoint_edgeSet_of_verts_subset_of_inter_subset_singleton {G : SimpleGraph V}
    {U₁ U₂ : Set V} {v : V} (hinter : U₁ ∩ U₂ ⊆ {v}) {M₁ M₂ : G.Subgraph}
    (hM₁ : M₁.verts ⊆ U₁) (hM₂ : M₂.verts ⊆ U₂) : Disjoint M₁.edgeSet M₂.edgeSet := by
  rw [Set.disjoint_left]
  intro e he₁ he₂
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := G.ne_of_adj (M₁.adj_sub he₁)
    have hxv : x = v := hinter ⟨hM₁ (M₁.edge_vert he₁), hM₂ (M₂.edge_vert he₂)⟩
    have hyv : y = v := hinter ⟨hM₁ (M₁.edge_vert he₁.symm), hM₂ (M₂.edge_vert he₂.symm)⟩
    exact hxy (hxv.trans hyv.symm)

/-- Superadditivity of edge packing across subsets sharing at most one vertex (`1 ≤ r`). -/
theorem pumpkinEdgePack_induce_add_le_union_of_inter_subset_singleton [Finite V]
    (G : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r) {U₁ U₂ : Set V} {v : V}
    (hinter : U₁ ∩ U₂ ⊆ {v}) :
    pumpkinEdgePack (G.induce U₁) r + pumpkinEdgePack (G.induce U₂) r ≤
      pumpkinEdgePack (G.induce (U₁ ∪ U₂)) r := by
  rw [le_pumpkinEdgePack_iff hr]
  obtain ⟨M₁, hvalid₁, hsub₁, hdisj₁⟩ :=
    (isEdgePumpkinPacking_pumpkinEdgePack (G.induce U₁) hr).map_induce
  obtain ⟨M₂, hvalid₂, hsub₂, hdisj₂⟩ :=
    (isEdgePumpkinPacking_pumpkinEdgePack (G.induce U₂) hr).map_induce
  let k₁ := pumpkinEdgePack (G.induce U₁) r
  let k₂ := pumpkinEdgePack (G.induce U₂) r
  let M : Fin (k₁ + k₂) → G.Subgraph := Fin.append M₁ M₂
  have hvalid : ∀ i, G.IsEdgePumpkinModel r (M i) := fun i ↦
    Fin.addCases (fun i₁ ↦ by simpa [M, Fin.append_left] using hvalid₁ i₁)
      (fun i₂ ↦ by simpa [M, Fin.append_right] using hvalid₂ i₂) i
  have hsub : ∀ i, (M i).verts ⊆ U₁ ∪ U₂ := fun i ↦
    Fin.addCases
      (fun i₁ ↦ by simpa [M, Fin.append_left] using (hsub₁ i₁).trans Set.subset_union_left)
      (fun i₂ ↦ by simpa [M, Fin.append_right] using (hsub₂ i₂).trans Set.subset_union_right) i
  have hpair : Pairwise fun i j ↦ Disjoint (M i).edgeSet (M j).edgeSet := by
    intro i j
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
      refine Fin.addCases (fun j₁ hij ↦ ?_) (fun j₂ hij ↦ ?_) j
    · simpa [M, Fin.append_left] using hdisj₁ fun h ↦ hij (congrArg (Fin.castAdd k₂) h)
    · simpa [M, Fin.append_left, Fin.append_right] using
        Subgraph.disjoint_edgeSet_of_verts_subset_of_inter_subset_singleton hinter
          (hsub₁ i₁) (hsub₂ j₂)
    · simpa [M, Fin.append_left, Fin.append_right] using
        (Subgraph.disjoint_edgeSet_of_verts_subset_of_inter_subset_singleton hinter
          (hsub₁ j₁) (hsub₂ i₂)).symm
    · simpa [M, Fin.append_right] using hdisj₂ fun h ↦ hij (congrArg (Fin.natAdd k₁) h)
  let f : G.induce (U₁ ∪ U₂) →g G := (Embedding.induce (U₁ ∪ U₂)).toHom
  refine ⟨fun i ↦ (M i).comap f, fun i ↦ (hvalid i).comap_induce (hsub i), fun i j hij ↦ ?_⟩
  dsimp only
  rw [Set.disjoint_left]; intro e he₁ he₂
  induction e using Sym2.ind with
  | _ x y =>
    exact Set.disjoint_left.mp (hpair hij)
      (Subgraph.mem_edgeSet.mpr he₁.2) (Subgraph.mem_edgeSet.mpr he₂.2)

/-- Exact additivity of `pumpkinEdgePack` across a $1$-vertex separation (`1 ≤ r`). -/
theorem pumpkinEdgePack_induce_union_eq_add_of_inter_subset_singleton [Finite V]
    (G : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r) {U₁ U₂ : Set V} {v : V}
    (hinter : U₁ ∩ U₂ ⊆ {v}) (hno : ∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ G.Adj x y) :
    pumpkinEdgePack (G.induce (U₁ ∪ U₂)) r =
      pumpkinEdgePack (G.induce U₁) r + pumpkinEdgePack (G.induce U₂) r := by
  classical
  apply le_antisymm _ (G.pumpkinEdgePack_induce_add_le_union_of_inter_subset_singleton hr hinter)
  obtain ⟨M, hvalid, hsub, hdisjM⟩ :=
    (isEdgePumpkinPacking_pumpkinEdgePack (G.induce (U₁ ∪ U₂)) hr).map_induce
  let k := pumpkinEdgePack (G.induce (U₁ ∪ U₂)) r
  have hsplit : ∀ i : Fin k, G.IsEdgePumpkinModel r ((M i).induce ((M i).verts ∩ U₁)) ∨
      G.IsEdgePumpkinModel r ((M i).induce ((M i).verts ∩ U₂)) := fun i ↦
    (hvalid i).induce_inter_left_or_right_of_inter_subset_singleton hr hinter hno (hsub i)
  let S₁ : Finset (Fin k) :=
    Finset.univ.filter fun i ↦ G.IsEdgePumpkinModel r ((M i).induce ((M i).verts ∩ U₁))
  let S₂ : Finset (Fin k) :=
    Finset.univ.filter fun i ↦ ¬ G.IsEdgePumpkinModel r ((M i).induce ((M i).verts ∩ U₁))
  have hcard : k = S₁.card + S₂.card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (fun i ↦ G.IsEdgePumpkinModel r ((M i).induce ((M i).verts ∩ U₁)))
    simpa [S₁, S₂, k] using h.symm
  have mkPack : ∀ (U : Set V) (I : Finset (Fin k)),
      (∀ i ∈ I, G.IsEdgePumpkinModel r ((M i).induce ((M i).verts ∩ U))) →
      IsEdgePumpkinPacking (G.induce U) r I.card := by
    intro U I hI
    let e : Fin I.card ≃ I := (Finset.equivFin I).symm
    let f : G.induce U →g G := (Embedding.induce U).toHom
    refine ⟨fun j ↦ ((M (e j).val).induce ((M (e j).val).verts ∩ U)).comap f,
      fun j ↦ (hI _ (e j).property).comap_induce Set.inter_subset_right, fun j₁ j₂ hj ↦ ?_⟩
    have hne : (e j₁).val ≠ (e j₂).val := fun h ↦ hj (e.injective (Subtype.ext h))
    dsimp only
    rw [Set.disjoint_left]; intro eg he₁ he₂
    induction eg using Sym2.ind with
    | _ x y =>
      exact Set.disjoint_left.mp (hdisjM hne)
        (Subgraph.mem_edgeSet.mpr he₁.2.2.2) (Subgraph.mem_edgeSet.mpr he₂.2.2.2)
  rw [show pumpkinEdgePack (G.induce (U₁ ∪ U₂)) r = S₁.card + S₂.card from hcard]
  exact Nat.add_le_add
    ((le_pumpkinEdgePack_iff hr).mpr (mkPack U₁ S₁ fun _ hi ↦ (Finset.mem_filter.mp hi).2))
    ((le_pumpkinEdgePack_iff hr).mpr (mkPack U₂ S₂ fun i hi ↦
      (hsplit i).resolve_left (Finset.mem_filter.mp hi).2))

/-- Global $1$-vertex separation additivity of `pumpkinEdgePack` (`1 ≤ r`). -/
theorem pumpkinEdgePack_eq_add_of_inter_subset_singleton [Finite V] (G : SimpleGraph V) {r : ℕ}
    (hr : 1 ≤ r) {U₁ U₂ : Set V} {v : V} (hcov : U₁ ∪ U₂ = Set.univ) (hinter : U₁ ∩ U₂ ⊆ {v})
    (hno : ∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ G.Adj x y) :
    pumpkinEdgePack G r =
      pumpkinEdgePack (G.induce U₁) r + pumpkinEdgePack (G.induce U₂) r := by
  rw [← pumpkinEdgePack_induce_univ G r, ← hcov]
  exact G.pumpkinEdgePack_induce_union_eq_add_of_inter_subset_singleton hr hinter hno

/-- Subadditivity of `pumpkinEdgeCover` across a $1$-vertex separation (`1 ≤ r`). -/
theorem pumpkinEdgeCover_le_add_of_inter_subset_singleton [Finite V] (G : SimpleGraph V) {r : ℕ}
    (hr : 1 ≤ r) {U₁ U₂ : Set V} {v : V} (hcov : U₁ ∪ U₂ = Set.univ) (hinter : U₁ ∩ U₂ ⊆ {v})
    (hno : ∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ G.Adj x y) :
    pumpkinEdgeCover G r ≤
      pumpkinEdgeCover (G.induce U₁) r + pumpkinEdgeCover (G.induce U₂) r := by
  obtain ⟨F₁, hF₁, hcard₁⟩ := exists_isPumpkinEdgeHittingSet_ncard_eq (G.induce U₁) hr
  obtain ⟨F₂, hF₂, hcard₂⟩ := exists_isPumpkinEdgeHittingSet_ncard_eq (G.induce U₂) hr
  let g₁ : Sym2 U₁ → Sym2 V := Sym2.map Subtype.val
  let g₂ : Sym2 U₂ → Sym2 V := Sym2.map Subtype.val
  let F : Set (Sym2 V) := (g₁ '' F₁) ∪ (g₂ '' F₂)
  have hhit : IsPumpkinEdgeHittingSet G r F := by
    refine ⟨?_, fun M hM ↦ ?_⟩
    · rintro _ (⟨e₁, he₁, rfl⟩ | ⟨e₂, he₂, rfl⟩)
      · induction e₁ using Sym2.ind with | _ x y => exact hF₁.1 he₁
      · induction e₂ using Sym2.ind with | _ x y => exact hF₂.1 he₂
    · have hMV : M.verts ⊆ U₁ ∪ U₂ := hcov.symm ▸ Set.subset_univ M.verts
      rcases hM.induce_inter_left_or_right_of_inter_subset_singleton hr hinter hno hMV with
        hM₁ | hM₂
      · obtain ⟨e₁, he₁F, he₁M⟩ := hF₁.2 _ (hM₁.comap_induce Set.inter_subset_right)
        induction e₁ using Sym2.ind with
        | _ x y => exact ⟨s(x.val, y.val), Or.inl ⟨s(x, y), he₁F, rfl⟩,
            Subgraph.mem_edgeSet.mpr he₁M.2.2.2⟩
      · obtain ⟨e₂, he₂F, he₂M⟩ := hF₂.2 _ (hM₂.comap_induce Set.inter_subset_right)
        induction e₂ using Sym2.ind with
        | _ x y => exact ⟨s(x.val, y.val), Or.inr ⟨s(x, y), he₂F, rfl⟩,
            Subgraph.mem_edgeSet.mpr he₂M.2.2.2⟩
  calc pumpkinEdgeCover G r ≤ F.ncard := hhit.pumpkinEdgeCover_le
    _ ≤ (g₁ '' F₁).ncard + (g₂ '' F₂).ncard := Set.ncard_union_le _ _
    _ = pumpkinEdgeCover (G.induce U₁) r + pumpkinEdgeCover (G.induce U₂) r := by
      rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
        Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective), hcard₁, hcard₂]

/-- Exact additivity of `pumpkinEdgeCover` across a $1$-vertex separation (`1 ≤ r`). -/
theorem pumpkinEdgeCover_eq_add_of_inter_subset_singleton [Finite V] (G : SimpleGraph V) {r : ℕ}
    (hr : 1 ≤ r) {U₁ U₂ : Set V} {v : V} (hcov : U₁ ∪ U₂ = Set.univ) (hinter : U₁ ∩ U₂ ⊆ {v})
    (hno : ∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ G.Adj x y) :
    pumpkinEdgeCover G r =
      pumpkinEdgeCover (G.induce U₁) r + pumpkinEdgeCover (G.induce U₂) r := by
  apply le_antisymm (G.pumpkinEdgeCover_le_add_of_inter_subset_singleton hr hcov hinter hno)
  obtain ⟨F, hF, hcard⟩ := exists_isPumpkinEdgeHittingSet_ncard_eq G hr
  let g₁ : Sym2 U₁ → Sym2 V := Sym2.map Subtype.val
  let g₂ : Sym2 U₂ → Sym2 V := Sym2.map Subtype.val
  let F₁ : Set (Sym2 U₁) := g₁ ⁻¹' F ∩ (G.induce U₁).edgeSet
  let F₂ : Set (Sym2 U₂) := g₂ ⁻¹' F ∩ (G.induce U₂).edgeSet
  have mkHit : ∀ (U : Set V),
      IsPumpkinEdgeHittingSet (G.induce U) r
        (Sym2.map (Subtype.val : U → V) ⁻¹' F ∩ (G.induce U).edgeSet) := fun U ↦ by
    refine ⟨Set.inter_subset_right, fun M hM ↦ ?_⟩
    obtain ⟨_, heF, heM⟩ := hF.2 _ hM.map_induce
    rw [Subgraph.edgeSet_map] at heM
    obtain ⟨e', he'M, rfl⟩ := heM
    exact ⟨e', ⟨heF, M.edgeSet_subset he'M⟩, he'M⟩
  have hdisj_img : Disjoint (g₁ '' F₁) (g₂ '' F₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, heq⟩
    induction e₁ using Sym2.ind with | _ x₁ y₁ => induction e₂ using Sym2.ind with | _ x₂ y₂ =>
      have hxy : x₁.val ≠ y₁.val := G.ne_of_adj he₁.2
      rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact hxy ((hinter ⟨x₁.property, hx ▸ x₂.property⟩).trans
          (hinter ⟨y₁.property, hy ▸ y₂.property⟩).symm)
      · exact hxy ((hinter ⟨x₁.property, hy ▸ y₂.property⟩).trans
          (hinter ⟨y₁.property, hx ▸ x₂.property⟩).symm)
  have hsub_F : (g₁ '' F₁) ∪ (g₂ '' F₂) ⊆ F := by
    rintro _ (⟨_, he₁, rfl⟩ | ⟨_, he₂, rfl⟩) <;> [exact he₁.1; exact he₂.1]
  calc pumpkinEdgeCover (G.induce U₁) r + pumpkinEdgeCover (G.induce U₂) r
      ≤ F₁.ncard + F₂.ncard :=
        Nat.add_le_add (mkHit U₁).pumpkinEdgeCover_le (mkHit U₂).pumpkinEdgeCover_le
    _ = (g₁ '' F₁).ncard + (g₂ '' F₂).ncard := by
        rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
          Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    _ = ((g₁ '' F₁) ∪ (g₂ '' F₂)).ncard := (Set.ncard_union_eq hdisj_img).symm
    _ ≤ F.ncard := Set.ncard_le_ncard hsub_F (Set.toFinite F)
    _ = pumpkinEdgeCover G r := hcard

/-- **Biconnected reduction principle**: if `1 ≤ r`, `g : ℕ → ℕ` is superadditive
(`∀ a b, g a + g b ≤ g (a + b)`), and `pumpkinEdgeCover H r ≤ g (pumpkinEdgePack H r)` holds for
every finite biconnected graph `H` in universe `u`, then it holds for every finite graph `G`. -/
theorem pumpkinEdgeCover_le_of_biconnected_bound.{u} {V : Type u} [Finite V] (G : SimpleGraph V)
    {r : ℕ} (hr : 1 ≤ r) {g : ℕ → ℕ} (hadd : ∀ a b, g a + g b ≤ g (a + b))
    (hbiconn : ∀ {W : Type u} [Finite W] (H : SimpleGraph W),
      H.IsBiconnected → pumpkinEdgeCover H r ≤ g (pumpkinEdgePack H r)) :
    pumpkinEdgeCover G r ≤ g (pumpkinEdgePack G r) := by
  suffices h : ∀ (n : ℕ) {W : Type u} [Finite W] (H : SimpleGraph W),
      Nat.card W = n → pumpkinEdgeCover H r ≤ g (pumpkinEdgePack H r) from h (Nat.card V) G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H hcard
    by_cases hpack0 : pumpkinEdgePack H r = 0
    · rw [(pumpkinEdgeCover_eq_zero_iff_pumpkinEdgePack_eq_zero H hr).mpr hpack0]
      exact Nat.zero_le _
    · have hne : Nonempty W := by
        obtain ⟨M, hvalid, _⟩ := (le_pumpkinEdgePack_iff hr).mp (Nat.pos_of_ne_zero hpack0)
        obtain ⟨_, _, _, ⟨a, _⟩, _, _, _, _, _⟩ := hvalid 0
        exact ⟨a⟩
      by_cases hbi : H.IsBiconnected
      · exact hbiconn H hbi
      · obtain ⟨U₁, U₂, v, hcov, hinter, hadj, hc₁, hc₂⟩ :=
          exists_separation_of_not_isBiconnected hbi
        rw [hcard] at hc₁ hc₂
        rw [H.pumpkinEdgeCover_eq_add_of_inter_subset_singleton hr hcov hinter hadj,
          H.pumpkinEdgePack_eq_add_of_inter_subset_singleton hr hcov hinter hadj]
        exact le_trans (Nat.add_le_add (ih _ hc₁ (H.induce U₁) rfl) (ih _ hc₂ (H.induce U₂) rfl))
          (hadd _ _)

end BlockConfinement

/-! ### Nontrivial separation witnesses -/

section Witnesses

/-- `completeGraph (Fin 3)` is biconnected (via `TauCeti`'s `isVertexConnected_top_iff`). -/
theorem isBiconnected_completeGraph_fin3 : (completeGraph (Fin 3)).IsBiconnected := by
  have hv : (completeGraph (Fin 3)).IsVertexConnected 2 :=
    isVertexConnected_top_iff.mpr <| by
      simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat]; decide
  exact hv.isBiconnected

/-- `pathGraph 3` is not biconnected: vertex `1` is a cut vertex separating `0` and `2`. -/
theorem not_isBiconnected_pathGraph_three : ¬ (pathGraph 3).IsBiconnected := by
  intro hbi
  have hpre := hbi.preconnected_induce_compl_singleton (1 : Fin 3)
  have h0 : (0 : Fin 3) ∈ ({(1 : Fin 3)}ᶜ : Set (Fin 3)) := by decide
  have h2 : (2 : Fin 3) ∈ ({(1 : Fin 3)}ᶜ : Set (Fin 3)) := by decide
  obtain ⟨p⟩ := hpre ⟨0, h0⟩ ⟨2, h2⟩
  cases p with
  | @cons _ w _ hadj _ =>
    have h0w : (pathGraph 3).Adj 0 w.val := hadj
    rw [pathGraph_adj] at h0w
    have hw1 : w.val = 1 := by omega
    exact w.property hw1

/-- `[Nontrivial]` separation witness on `Fin 3` for `SimpleGraph.IsBiconnected`. -/
theorem exists_nontrivial_isBiconnected_and_not :
    (completeGraph (Fin 3)).IsBiconnected ∧ ¬ (pathGraph 3).IsBiconnected :=
  ⟨isBiconnected_completeGraph_fin3, not_isBiconnected_pathGraph_three⟩

end Witnesses

end SimpleGraph
