module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Pumpkin Minors, Subgraph Models, and Star-Subtree Models

This module develops edge-induced subgraphs, cross-edge sets, vertex and subgraph (edge) models
of the $r$-edge pumpkin multigraph $\theta_r$ (two vertices joined by $r$ parallel edges), support
equivalence between vertex and edge models, and star-subtree constructions on canonical
`SimpleGraph` and `SimpleGraph.Subgraph` carriers:

1. **Edge-induced subgraphs and cross-edges (`SimpleGraph.edgeInducedSubgraph`,
   `SimpleGraph.crossEdges`)**: canonical subgraphs induced by an edge set `F : Set (Sym2 V)` and
   sets of edges crossing between vertex subsets `A B : Set V`, with `_def`/`@[simp]` APIs.
2. **Vertex pumpkin models (`SimpleGraph.IsVertexPumpkinModel`, `SimpleGraph.HasPumpkinMinor`)**:
   direct `ENat`-guarded predicate requiring nonempty disjoint connected branch sets `A, B : Set V`
   with `(r : ENat) ≤ (G.crossEdges A B).encard`, `ncard` equivalences on finite graphs, symmetry,
   monotonicity, isomorphism invariance, induced-subgraph transfer, and `r = 0, 1`
   characterizations.
3. **Subgraph pumpkin models and star-subtree models (`SimpleGraph.IsEdgePumpkinModel`,
   `SimpleGraph.starSubtreeModel`)**: direct `G.Subgraph` predicate with support equivalence to
   `IsVertexPumpkinModel`, connectedness and incident-edge existence for `1 ≤ r`, induced-subgraph
   pushforward/pullback, and the star-subtree construction attaching `v` to a marked subtree `T`.
4. **Nontrivial separation witnesses**: positive and negative witnesses on `Fin 2` and `Fin 3`
   separating `IsVertexPumpkinModel`, `IsEdgePumpkinModel`, and `HasPumpkinMinor`.

## Main declarations

* `SimpleGraph.edgeInducedSubgraph`, `SimpleGraph.edgeInducedSubgraph_def`,
  `SimpleGraph.edgeInducedSubgraph_verts`, `SimpleGraph.edgeInducedSubgraph_adj`,
  `SimpleGraph.edgeInducedSubgraph_edgeSet`, `SimpleGraph.edgeInducedSubgraph_edgeSet_of_subset`,
  `SimpleGraph.edgeInducedSubgraph_mono`.
* `SimpleGraph.crossEdges`, `SimpleGraph.crossEdges_def`, `SimpleGraph.mem_crossEdges_iff`,
  `SimpleGraph.crossEdges_subset_edgeSet`, `SimpleGraph.crossEdges_comm`,
  `SimpleGraph.crossEdges_mono`, `SimpleGraph.mk_mem_crossEdges_iff_of_disjoint`.
* `SimpleGraph.IsVertexPumpkinModel`, `SimpleGraph.isVertexPumpkinModel_def`,
  `SimpleGraph.isVertexPumpkinModel_iff`, `SimpleGraph.isVertexPumpkinModel_iff_ncard`,
  `SimpleGraph.HasPumpkinMinor`, `SimpleGraph.hasPumpkinMinor_def`,
  `SimpleGraph.hasPumpkinMinor_iff`, `SimpleGraph.hasPumpkinMinor_one_iff_exists_adj`.
* `SimpleGraph.IsEdgePumpkinModel`, `SimpleGraph.isEdgePumpkinModel_def`,
  `SimpleGraph.isEdgePumpkinModel_iff`, `SimpleGraph.isEdgePumpkinModel_iff_ncard`,
  `SimpleGraph.IsVertexPumpkinModel.isEdgePumpkinModel_induce_union`,
  `SimpleGraph.IsEdgePumpkinModel.exists_isVertexPumpkinModel`,
  `SimpleGraph.hasPumpkinMinor_iff_exists_isEdgePumpkinModel`,
  `SimpleGraph.IsEdgePumpkinModel.exists_mem_edgeSet_incident`,
  `SimpleGraph.IsEdgePumpkinModel.map_induce`, `SimpleGraph.IsEdgePumpkinModel.comap_induce`.
* `SimpleGraph.starSubtreeModel`, `SimpleGraph.starSubtreeModel_def`,
  `SimpleGraph.starSubtreeModel_verts`, `SimpleGraph.starSubtreeModel_adj`,
  `SimpleGraph.isEdgePumpkinModel_starSubtreeModel`,
  `SimpleGraph.disjoint_edgeSet_starSubtreeModel`.
* `SimpleGraph.exists_nontrivial_isVertexPumpkinModel_and_not`,
  `SimpleGraph.exists_nontrivial_isEdgePumpkinModel_and_not`,
  `SimpleGraph.exists_nontrivial_hasPumpkinMinor_and_not`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### Edge-induced subgraphs and cross-edges -/

section EdgeInducedAndCrossEdges

variable {V W : Type*}

/-- The subgraph of `G` induced by an edge subset `F : Set (Sym2 V)`: its vertices are the
endpoints of pairs in `F`, and two vertices are adjacent iff `s(u, v) ∈ F ∧ G.Adj u v`. -/
def edgeInducedSubgraph (G : SimpleGraph V) (F : Set (Sym2 V)) : G.Subgraph where
  verts := {v | ∃ e ∈ F, v ∈ e}
  Adj u v := s(u, v) ∈ F ∧ G.Adj u v
  adj_sub h := h.2
  edge_vert h := ⟨s(_, _), h.1, Sym2.mem_mk_left _ _⟩
  symm := ⟨fun _ _ ⟨hF, hadj⟩ ↦ ⟨Sym2.eq_swap ▸ hF, hadj.symm⟩⟩

/-- Definitional expansion of `SimpleGraph.edgeInducedSubgraph`. -/
lemma edgeInducedSubgraph_def (G : SimpleGraph V) (F : Set (Sym2 V)) :
    (G.edgeInducedSubgraph F).verts = {v | ∃ e ∈ F, v ∈ e} ∧
      ∀ u v, (G.edgeInducedSubgraph F).Adj u v ↔ s(u, v) ∈ F ∧ G.Adj u v :=
  ⟨rfl, fun _ _ ↦ Iff.rfl⟩

@[simp, grind =]
lemma edgeInducedSubgraph_verts (G : SimpleGraph V) (F : Set (Sym2 V)) :
    (G.edgeInducedSubgraph F).verts = {v | ∃ e ∈ F, v ∈ e} := rfl

@[simp, grind =]
lemma edgeInducedSubgraph_adj (G : SimpleGraph V) (F : Set (Sym2 V)) (u v : V) :
    (G.edgeInducedSubgraph F).Adj u v ↔ s(u, v) ∈ F ∧ G.Adj u v := Iff.rfl

/-- The edge set of `G.edgeInducedSubgraph F` equals `F ∩ G.edgeSet`. -/
@[simp, grind =]
theorem edgeInducedSubgraph_edgeSet (G : SimpleGraph V) (F : Set (Sym2 V)) :
    (G.edgeInducedSubgraph F).edgeSet = F ∩ G.edgeSet := by
  ext e; induction e using Sym2.ind with | _ u v => rfl

/-- If `F ⊆ G.edgeSet`, then `(G.edgeInducedSubgraph F).edgeSet = F`. -/
theorem edgeInducedSubgraph_edgeSet_of_subset {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hF : F ⊆ G.edgeSet) : (G.edgeInducedSubgraph F).edgeSet = F := by
  rw [edgeInducedSubgraph_edgeSet, Set.inter_eq_left.mpr hF]

/-- Monotonicity of `SimpleGraph.edgeInducedSubgraph` in the edge set. -/
theorem edgeInducedSubgraph_mono {G : SimpleGraph V} {F₁ F₂ : Set (Sym2 V)} (h : F₁ ⊆ F₂) :
    G.edgeInducedSubgraph F₁ ≤ G.edgeInducedSubgraph F₂ :=
  ⟨fun _ ⟨e, he, hve⟩ ↦ ⟨e, h he, hve⟩, fun _ _ ⟨hF, hadj⟩ ↦ ⟨h hF, hadj⟩⟩

/-- The subgraph induced by the empty edge set is `⊥`. -/
@[simp]
theorem edgeInducedSubgraph_empty (G : SimpleGraph V) : G.edgeInducedSubgraph ∅ = ⊥ := by
  ext x y <;> simp

/-- The set of edges of `G` with one endpoint in `A` and the other in `B`. -/
def crossEdges (G : SimpleGraph V) (A B : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃ u ∈ A, ∃ v ∈ B, e = s(u, v)}

/-- Definitional expansion of `SimpleGraph.crossEdges`. -/
lemma crossEdges_def (G : SimpleGraph V) (A B : Set V) :
    G.crossEdges A B = {e ∈ G.edgeSet | ∃ u ∈ A, ∃ v ∈ B, e = s(u, v)} := rfl

@[simp, grind =]
lemma mem_crossEdges_iff {G : SimpleGraph V} {A B : Set V} {e : Sym2 V} :
    e ∈ G.crossEdges A B ↔ e ∈ G.edgeSet ∧ ∃ u ∈ A, ∃ v ∈ B, e = s(u, v) := Iff.rfl

/-- Every cross-edge belongs to `G.edgeSet`. -/
theorem crossEdges_subset_edgeSet (G : SimpleGraph V) (A B : Set V) :
    G.crossEdges A B ⊆ G.edgeSet := fun _ h ↦ h.1

/-- Symmetry of `SimpleGraph.crossEdges` in its two vertex sets. -/
theorem crossEdges_comm (G : SimpleGraph V) (A B : Set V) :
    G.crossEdges A B = G.crossEdges B A := by
  ext e
  simp only [mem_crossEdges_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩ <;>
    rintro ⟨u, hu, v, hv, rfl⟩ <;> exact ⟨v, hv, u, hu, Sym2.eq_swap⟩

/-- Monotonicity of `SimpleGraph.crossEdges` in both vertex subsets. -/
theorem crossEdges_mono {G : SimpleGraph V} {A₁ A₂ B₁ B₂ : Set V}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : G.crossEdges A₁ B₁ ⊆ G.crossEdges A₂ B₂ :=
  fun _ ⟨he, u, hu, v, hv, heq⟩ ↦ ⟨he, u, hA hu, v, hB hv, heq⟩

/-- Monotonicity of `SimpleGraph.crossEdges` in the graph. -/
theorem crossEdges_mono_graph {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (A B : Set V) :
    G₁.crossEdges A B ⊆ G₂.crossEdges A B :=
  fun _ ⟨he, h⟩ ↦ ⟨edgeSet_mono hle he, h⟩

@[simp]
theorem crossEdges_empty_left (G : SimpleGraph V) (B : Set V) : G.crossEdges ∅ B = ∅ := by
  ext e; simp

@[simp]
theorem crossEdges_empty_right (G : SimpleGraph V) (A : Set V) : G.crossEdges A ∅ = ∅ := by
  ext e; simp

/-- Pair membership characterization for `SimpleGraph.crossEdges`. -/
theorem mk_mem_crossEdges_iff {G : SimpleGraph V} {A B : Set V} {u v : V} :
    s(u, v) ∈ G.crossEdges A B ↔ G.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B)) := by
  simp only [mem_crossEdges_iff, mem_edgeSet, Sym2.eq_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨a, ha, b, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      [exact Or.inl ⟨ha, hb⟩; exact Or.inr ⟨ha, hb⟩]
  · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩) <;>
      [exact ⟨u, hu, v, hv, Or.inl ⟨rfl, rfl⟩⟩; exact ⟨v, hv, u, hu, Or.inr ⟨rfl, rfl⟩⟩]

/-- When `A` and `B` are disjoint and `u ∈ A`, `s(u, v) ∈ G.crossEdges A B ↔ G.Adj u v ∧ v ∈ B`. -/
theorem mk_mem_crossEdges_iff_of_disjoint {G : SimpleGraph V} {A B : Set V}
    (hdisj : Disjoint A B) {u v : V} (hu : u ∈ A) :
    s(u, v) ∈ G.crossEdges A B ↔ G.Adj u v ∧ v ∈ B := by
  rw [mk_mem_crossEdges_iff]
  refine and_congr_right fun _ ↦ ⟨?_, fun hv ↦ Or.inl ⟨hu, hv⟩⟩
  rintro (⟨_, hv⟩ | ⟨_, huB⟩)
  · exact hv
  · exact (Set.disjoint_left.mp hdisj hu huB).elim

/-- Graph isomorphism pushforward of `SimpleGraph.crossEdges`. -/
theorem Iso.image_crossEdges {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (A B : Set V) : Sym2.map e '' G.crossEdges A B = H.crossEdges (e '' A) (e '' B) := by
  ext f
  constructor
  · rintro ⟨g, ⟨hgE, u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨H.mem_edgeSet.mpr (e.map_rel_iff.mpr (G.mem_edgeSet.mp hgE)),
      e u, ⟨u, hu, rfl⟩, e v, ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨hfE, _, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨s(u, v), ⟨G.mem_edgeSet.mpr (e.map_rel_iff.mp (H.mem_edgeSet.mp hfE)),
      u, hu, v, hv, rfl⟩, rfl⟩

end EdgeInducedAndCrossEdges

/-! ### Vertex pumpkin models and `HasPumpkinMinor` -/

section VertexPumpkinModels

variable {V W : Type*}

/-- A pair `(A, B)` of vertex subsets of `G` is a *vertex $\theta_r$-model* (pumpkin minor model)
if `A` and `B` are nonempty, disjoint, each induces a connected subgraph of `G`, and at least `r`
edges of `G` cross between `A` and `B` (`ENat`-guarded via `Set.encard`). -/
def IsVertexPumpkinModel (G : SimpleGraph V) (r : ℕ) (A B : Set V) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ (G.induce A).Connected ∧ (G.induce B).Connected ∧
    Disjoint A B ∧ (r : ENat) ≤ (G.crossEdges A B).encard

/-- Definitional expansion of `SimpleGraph.IsVertexPumpkinModel`. -/
lemma isVertexPumpkinModel_def (G : SimpleGraph V) (r : ℕ) (A B : Set V) :
    G.IsVertexPumpkinModel r A B =
      (A.Nonempty ∧ B.Nonempty ∧ (G.induce A).Connected ∧ (G.induce B).Connected ∧
        Disjoint A B ∧ (r : ENat) ≤ (G.crossEdges A B).encard) := rfl

@[simp, grind =]
lemma isVertexPumpkinModel_iff {G : SimpleGraph V} {r : ℕ} {A B : Set V} :
    G.IsVertexPumpkinModel r A B ↔
      A.Nonempty ∧ B.Nonempty ∧ (G.induce A).Connected ∧ (G.induce B).Connected ∧
        Disjoint A B ∧ (r : ENat) ≤ (G.crossEdges A B).encard := Iff.rfl

theorem IsVertexPumpkinModel.nonempty_left {G : SimpleGraph V} {r : ℕ} {A B : Set V}
    (h : G.IsVertexPumpkinModel r A B) : A.Nonempty := h.1

theorem IsVertexPumpkinModel.nonempty_right {G : SimpleGraph V} {r : ℕ} {A B : Set V}
    (h : G.IsVertexPumpkinModel r A B) : B.Nonempty := h.2.1

theorem IsVertexPumpkinModel.connected_left {G : SimpleGraph V} {r : ℕ} {A B : Set V}
    (h : G.IsVertexPumpkinModel r A B) : (G.induce A).Connected := h.2.2.1

theorem IsVertexPumpkinModel.connected_right {G : SimpleGraph V} {r : ℕ} {A B : Set V}
    (h : G.IsVertexPumpkinModel r A B) : (G.induce B).Connected := h.2.2.2.1

theorem IsVertexPumpkinModel.disjoint {G : SimpleGraph V} {r : ℕ} {A B : Set V}
    (h : G.IsVertexPumpkinModel r A B) : Disjoint A B := h.2.2.2.2.1

theorem IsVertexPumpkinModel.le_encard_crossEdges {G : SimpleGraph V} {r : ℕ} {A B : Set V}
    (h : G.IsVertexPumpkinModel r A B) : (r : ENat) ≤ (G.crossEdges A B).encard := h.2.2.2.2.2

/-- When `G.crossEdges A B` is finite, `(r : ENat) ≤ encard` reduces to `r ≤ ncard`. -/
theorem isVertexPumpkinModel_iff_ncard_of_finite {G : SimpleGraph V} {r : ℕ} {A B : Set V}
    (hfin : (G.crossEdges A B).Finite) :
    G.IsVertexPumpkinModel r A B ↔
      A.Nonempty ∧ B.Nonempty ∧ (G.induce A).Connected ∧ (G.induce B).Connected ∧
        Disjoint A B ∧ r ≤ (G.crossEdges A B).ncard := by
  simp only [isVertexPumpkinModel_iff, ← hfin.cast_ncard_eq, Nat.cast_le]

/-- On a finite vertex type `V`, `IsVertexPumpkinModel` is equivalent to the `Set.ncard` form. -/
theorem isVertexPumpkinModel_iff_ncard [Finite V] {G : SimpleGraph V} {r : ℕ} {A B : Set V} :
    G.IsVertexPumpkinModel r A B ↔
      A.Nonempty ∧ B.Nonempty ∧ (G.induce A).Connected ∧ (G.induce B).Connected ∧
        Disjoint A B ∧ r ≤ (G.crossEdges A B).ncard :=
  isVertexPumpkinModel_iff_ncard_of_finite (Set.toFinite _)

theorem IsVertexPumpkinModel.le_ncard_crossEdges [Finite V] {G : SimpleGraph V} {r : ℕ}
    {A B : Set V} (h : G.IsVertexPumpkinModel r A B) : r ≤ (G.crossEdges A B).ncard :=
  (isVertexPumpkinModel_iff_ncard.mp h).2.2.2.2.2

/-- Symmetry of `SimpleGraph.IsVertexPumpkinModel` in `(A, B)`. -/
theorem IsVertexPumpkinModel.symm {G : SimpleGraph V} {r : ℕ} {A B : Set V}
    (h : G.IsVertexPumpkinModel r A B) : G.IsVertexPumpkinModel r B A :=
  ⟨h.nonempty_right, h.nonempty_left, h.connected_right, h.connected_left, h.disjoint.symm,
    (G.crossEdges_comm A B) ▸ h.le_encard_crossEdges⟩

/-- Antitonicity of `SimpleGraph.IsVertexPumpkinModel` in the multiplicity `r`. -/
theorem IsVertexPumpkinModel.of_le {G : SimpleGraph V} {r₁ r₂ : ℕ} {A B : Set V}
    (h : G.IsVertexPumpkinModel r₂ A B) (hr : r₁ ≤ r₂) : G.IsVertexPumpkinModel r₁ A B :=
  ⟨h.nonempty_left, h.nonempty_right, h.connected_left, h.connected_right, h.disjoint,
    (Nat.cast_le.mpr hr).trans h.le_encard_crossEdges⟩

/-- Spanning-subgraph monotonicity of `SimpleGraph.IsVertexPumpkinModel`. -/
theorem IsVertexPumpkinModel.mono_graph {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {r : ℕ}
    {A B : Set V} (h : G₁.IsVertexPumpkinModel r A B) : G₂.IsVertexPumpkinModel r A B := by
  have liftConn : ∀ {S : Set V}, (G₁.induce S).Connected → (G₂.induce S).Connected := fun {S} hc ↦
    let ι : G₁.induce S →g G₂.induce S := { toFun := id, map_rel' := fun hadj ↦ hle hadj }
    (connected_iff _).mpr ⟨fun a b ↦ (hc.preconnected a b).map ι, hc.nonempty⟩
  exact ⟨h.nonempty_left, h.nonempty_right, liftConn h.connected_left, liftConn h.connected_right,
    h.disjoint, h.le_encard_crossEdges.trans (Set.encard_le_encard (crossEdges_mono_graph hle A B))⟩

/-- Every vertex $\theta_r$-model with `1 ≤ r` has at least one crossing edge in `G`. -/
theorem IsVertexPumpkinModel.exists_adj_cross {G : SimpleGraph V} {r : ℕ} {A B : Set V}
    (h : G.IsVertexPumpkinModel r A B) (hr : 1 ≤ r) : ∃ u ∈ A, ∃ v ∈ B, G.Adj u v := by
  have hne : (G.crossEdges A B).Nonempty := by
    rw [← Set.encard_pos]
    exact lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < r)) h.le_encard_crossEdges
  obtain ⟨e, heE, u, hu, v, hv, rfl⟩ := hne
  exact ⟨u, hu, v, hv, G.mem_edgeSet.mp heE⟩

/-- For `1 ≤ r`, the union `A ∪ B` of a vertex $\theta_r$-model induces a connected subgraph. -/
theorem IsVertexPumpkinModel.connected_union {G : SimpleGraph V} {r : ℕ} {A B : Set V}
    (h : G.IsVertexPumpkinModel r A B) (hr : 1 ≤ r) : (G.induce (A ∪ B)).Connected := by
  obtain ⟨u₀, hu₀, v₀, hv₀, hadj⟩ := h.exists_adj_cross hr
  have hbr : (G.induce (A ∪ B)).Reachable ⟨u₀, Or.inl hu₀⟩ ⟨v₀, Or.inr hv₀⟩ := Adj.reachable hadj
  have to_u₀ : ∀ x : (A ∪ B : Set V), (G.induce (A ∪ B)).Reachable ⟨u₀, Or.inl hu₀⟩ x := fun x ↦
    x.property.elim
      (fun hxA ↦ (h.connected_left.preconnected ⟨u₀, hu₀⟩ ⟨x.val, hxA⟩).map
        (G.induceHomOfLE Set.subset_union_left).toHom)
      (fun hxB ↦ hbr.trans ((h.connected_right.preconnected ⟨v₀, hv₀⟩ ⟨x.val, hxB⟩).map
        (G.induceHomOfLE Set.subset_union_right).toHom))
  exact (connected_iff _).mpr ⟨fun a b ↦ (to_u₀ a).symm.trans (to_u₀ b), ⟨⟨u₀, Or.inl hu₀⟩⟩⟩

/-- Graph isomorphism invariance of `SimpleGraph.IsVertexPumpkinModel`. -/
theorem Iso.isVertexPumpkinModel_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {r : ℕ} {A B : Set V} :
    H.IsVertexPumpkinModel r (e '' A) (e '' B) ↔ G.IsVertexPumpkinModel r A B := by
  have hind : ∀ S : Set V, (H.induce (e '' S)).Connected ↔ (G.induce S).Connected := fun S ↦ by
    let φ : G.induce S ≃g H.induce (e '' S) :=
      { toEquiv := Equiv.Set.image e S e.injective, map_rel_iff' := e.map_rel_iff }
    exact (Iso.connected_iff φ).symm
  have henc : (H.crossEdges (e '' A) (e '' B)).encard = (G.crossEdges A B).encard := by
    rw [← e.image_crossEdges A B, (Sym2.map.injective e.injective).injOn.encard_image]
  rw [SimpleGraph.isVertexPumpkinModel_iff, SimpleGraph.isVertexPumpkinModel_iff,
    Set.image_nonempty, Set.image_nonempty, hind A, hind B,
    Set.disjoint_image_iff e.injective, henc]

/-- Pushing a vertex $\theta_r$-model from `G.induce S` to `G`. -/
theorem IsVertexPumpkinModel.map_induce {G : SimpleGraph V} {S : Set V} {r : ℕ} {A B : Set S}
    (h : (G.induce S).IsVertexPumpkinModel r A B) :
    G.IsVertexPumpkinModel r (Subtype.val '' A) (Subtype.val '' B) := by
  have liftC : ∀ C : Set S, ((G.induce S).induce C).Connected →
      (G.induce (Subtype.val '' C)).Connected := fun C hC ↦ by
    let φ : (G.induce S).induce C ≃g G.induce (Subtype.val '' C) :=
      { toEquiv := Equiv.Set.image Subtype.val C Subtype.val_injective, map_rel_iff' := Iff.rfl }
    exact (Iso.connected_iff φ).mp hC
  have heq : Sym2.map (Subtype.val : S → V) '' (G.induce S).crossEdges A B =
      G.crossEdges (Subtype.val '' A) (Subtype.val '' B) := by
    ext e; constructor
    · rintro ⟨_, ⟨heE, u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨heE, u.val, ⟨u, hu, rfl⟩, v.val, ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨heE, _, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨s(u, v), ⟨heE, u, hu, v, hv, rfl⟩, rfl⟩
  refine ⟨h.nonempty_left.image _, h.nonempty_right.image _,
    liftC A h.connected_left, liftC B h.connected_right,
    Set.disjoint_image_of_injective Subtype.val_injective h.disjoint, ?_⟩
  rw [← heq, (Sym2.map.injective Subtype.val_injective).injOn.encard_image]
  exact h.le_encard_crossEdges

/-- Pulling a vertex $\theta_r$-model with `A, B ⊆ S` back from `G` to `G.induce S`. -/
theorem IsVertexPumpkinModel.comap_induce {G : SimpleGraph V} {S : Set V} {r : ℕ} {A B : Set V}
    (hAS : A ⊆ S) (hBS : B ⊆ S) (h : G.IsVertexPumpkinModel r A B) :
    (G.induce S).IsVertexPumpkinModel r (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) := by
  have dropC : ∀ {C : Set V}, C ⊆ S → (G.induce C).Connected →
      ((G.induce S).induce (Subtype.val ⁻¹' C)).Connected := fun {C} hCS hC ↦ by
    let φ : (G.induce S).induce (Subtype.val ⁻¹' C) ≃g G.induce C :=
      { toFun := fun x ↦ ⟨x.val.val, x.property⟩
        invFun := fun y ↦ ⟨⟨y.val, hCS y.property⟩, y.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact (Iso.connected_iff φ).mpr hC
  refine ⟨let ⟨a, ha⟩ := h.nonempty_left; ⟨⟨a, hAS ha⟩, ha⟩,
    let ⟨b, hb⟩ := h.nonempty_right; ⟨⟨b, hBS hb⟩, hb⟩,
    dropC hAS h.connected_left, dropC hBS h.connected_right, h.disjoint.preimage _, ?_⟩
  have heq : Sym2.map (Subtype.val : S → V) ''
      (G.induce S).crossEdges (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) = G.crossEdges A B := by
    ext e; constructor
    · rintro ⟨_, ⟨heE, u, hu, v, hv, rfl⟩, rfl⟩; exact ⟨heE, u.val, hu, v.val, hv, rfl⟩
    · rintro ⟨heE, u, hu, v, hv, rfl⟩
      exact ⟨s(⟨u, hAS hu⟩, ⟨v, hBS hv⟩), ⟨heE, ⟨u, hAS hu⟩, hu, ⟨v, hBS hv⟩, hv, rfl⟩, rfl⟩
  rw [← (Sym2.map.injective Subtype.val_injective).injOn.encard_image, heq]
  exact h.le_encard_crossEdges

/-- `G` contains the $r$-edge pumpkin multigraph $\theta_r$ as a minor (`SimpleGraph.HasPumpkinMinor
G r`) if there exist vertex subsets `A, B : Set V` forming a vertex $\theta_r$-model. -/
def HasPumpkinMinor (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ A B : Set V, G.IsVertexPumpkinModel r A B

/-- Definitional expansion of `SimpleGraph.HasPumpkinMinor`. -/
lemma hasPumpkinMinor_def (G : SimpleGraph V) (r : ℕ) :
    G.HasPumpkinMinor r = ∃ A B : Set V, G.IsVertexPumpkinModel r A B := rfl

@[simp, grind =]
lemma hasPumpkinMinor_iff {G : SimpleGraph V} {r : ℕ} :
    G.HasPumpkinMinor r ↔ ∃ A B : Set V, G.IsVertexPumpkinModel r A B := Iff.rfl

theorem HasPumpkinMinor.of_le {G : SimpleGraph V} {r₁ r₂ : ℕ}
    (h : G.HasPumpkinMinor r₂) (hr : r₁ ≤ r₂) : G.HasPumpkinMinor r₁ :=
  let ⟨A, B, hAB⟩ := h; ⟨A, B, hAB.of_le hr⟩

theorem HasPumpkinMinor.mono_graph {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {r : ℕ}
    (h : G₁.HasPumpkinMinor r) : G₂.HasPumpkinMinor r :=
  let ⟨A, B, hAB⟩ := h; ⟨A, B, hAB.mono_graph hle⟩

theorem HasPumpkinMinor.of_induce {G : SimpleGraph V} {S : Set V} {r : ℕ}
    (h : (G.induce S).HasPumpkinMinor r) : G.HasPumpkinMinor r :=
  let ⟨A, B, hAB⟩ := h; ⟨Subtype.val '' A, Subtype.val '' B, hAB.map_induce⟩

theorem Iso.hasPumpkinMinor_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {r : ℕ} :
    H.HasPumpkinMinor r ↔ G.HasPumpkinMinor r :=
  ⟨fun ⟨A, B, hAB⟩ ↦ ⟨e.symm '' A, e.symm '' B, e.symm.isVertexPumpkinModel_iff.mpr hAB⟩,
   fun ⟨A, B, hAB⟩ ↦ ⟨e '' A, e '' B, e.isVertexPumpkinModel_iff.mpr hAB⟩⟩

/-- `G` has a $\theta_0$-minor if and only if its vertex type is nontrivial. -/
theorem hasPumpkinMinor_zero_iff_nontrivial {G : SimpleGraph V} :
    G.HasPumpkinMinor 0 ↔ Nontrivial V := by
  constructor
  · rintro ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, _, _, hdisj, _⟩
    exact ⟨a, b, fun hab ↦ Set.disjoint_left.mp hdisj ha (hab ▸ hb)⟩
  · rintro ⟨u, v, huv⟩
    exact ⟨{u}, {v}, Set.singleton_nonempty u, Set.singleton_nonempty v,
      (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨u, rfl⟩⟩⟩,
      (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨v, rfl⟩⟩⟩,
      Set.disjoint_singleton.mpr huv, by simp⟩

/-- `G` has a $\theta_1$-minor if and only if `G` has at least one edge. -/
theorem hasPumpkinMinor_one_iff_exists_adj {G : SimpleGraph V} :
    G.HasPumpkinMinor 1 ↔ ∃ u v : V, G.Adj u v := by
  constructor
  · rintro ⟨_, _, hAB⟩
    obtain ⟨u, _, v, _, hadj⟩ := hAB.exists_adj_cross le_rfl
    exact ⟨u, v, hadj⟩
  · rintro ⟨u, v, hadj⟩
    refine ⟨{u}, {v}, Set.singleton_nonempty u, Set.singleton_nonempty v,
      (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨u, rfl⟩⟩⟩,
      (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨v, rfl⟩⟩⟩,
      Set.disjoint_singleton.mpr hadj.ne, ?_⟩
    exact Set.one_le_encard_iff_nonempty.mpr
      ⟨s(u, v), G.mem_edgeSet.mpr hadj, u, rfl, v, rfl, rfl⟩

end VertexPumpkinModels

/-! ### Subgraph (edge) pumpkin models and star-subtree models -/

section EdgePumpkinModelsAndStarSubtree

variable {V : Type*}

/-- A subgraph `M : G.Subgraph` is an *edge (subgraph) $\theta_r$-model* if `M.verts` partitions
into nonempty disjoint vertex sets `A, B` such that `M.induce A` and `M.induce B` are connected
subgraphs and `M` contains at least `r` edges crossing between `A` and `B` (`ENat`-guarded). -/
def IsEdgePumpkinModel (G : SimpleGraph V) (r : ℕ) (M : G.Subgraph) : Prop :=
  ∃ A B : Set V, A ∪ B = M.verts ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
    (M.induce A).Connected ∧ (M.induce B).Connected ∧
    (r : ENat) ≤ (M.edgeSet ∩ G.crossEdges A B).encard

/-- Definitional expansion of `SimpleGraph.IsEdgePumpkinModel`. -/
lemma isEdgePumpkinModel_def (G : SimpleGraph V) (r : ℕ) (M : G.Subgraph) :
    G.IsEdgePumpkinModel r M =
      ∃ A B : Set V, A ∪ B = M.verts ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
        (M.induce A).Connected ∧ (M.induce B).Connected ∧
        (r : ENat) ≤ (M.edgeSet ∩ G.crossEdges A B).encard := rfl

@[simp, grind =]
lemma isEdgePumpkinModel_iff {G : SimpleGraph V} {r : ℕ} {M : G.Subgraph} :
    G.IsEdgePumpkinModel r M ↔
      ∃ A B : Set V, A ∪ B = M.verts ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
        (M.induce A).Connected ∧ (M.induce B).Connected ∧
        (r : ENat) ≤ (M.edgeSet ∩ G.crossEdges A B).encard := Iff.rfl

/-- Canonical equivalence `(M.induce S).coe ≃g M.spanningCoe.induce S`. -/
def subgraphInduceIsoSpanningCoe {G : SimpleGraph V} (M : G.Subgraph) (S : Set V) :
    (M.induce S).coe ≃g M.spanningCoe.induce S where
  toEquiv := Equiv.refl S
  map_rel_iff' := @fun x y ↦ ⟨fun h ↦ ⟨x.property, y.property, h⟩, fun h ↦ h.2.2⟩

/-- `(M.induce S).Connected` is equivalent to `(M.spanningCoe.induce S).Connected`. -/
theorem subgraph_induce_connected_iff_spanningCoe {G : SimpleGraph V} (M : G.Subgraph) (S : Set V) :
    (M.induce S).Connected ↔ (M.spanningCoe.induce S).Connected :=
  Subgraph.connected_iff'.trans (Iso.connected_iff (subgraphInduceIsoSpanningCoe M S))

/-- Connectedness of `M.induce S` implies connectedness of `G.induce S`. -/
theorem connected_induce_of_subgraph_induce_connected {G : SimpleGraph V} {M : G.Subgraph}
    {S : Set V} (h : (M.induce S).Connected) : (G.induce S).Connected := by
  let ι : (M.induce S).coe →g G.induce S :=
    { toFun := id, map_rel' := fun hadj ↦ M.adj_sub hadj.2.2 }
  exact (connected_iff _).mpr ⟨fun a b ↦ (h.coe.preconnected a b).map ι, h.coe.nonempty⟩

/-- On a finite vertex type `V`, `IsEdgePumpkinModel` is equivalent to the `Set.ncard` form. -/
theorem isEdgePumpkinModel_iff_ncard [Finite V] {G : SimpleGraph V} {r : ℕ} {M : G.Subgraph} :
    G.IsEdgePumpkinModel r M ↔
      ∃ A B : Set V, A ∪ B = M.verts ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
        (M.induce A).Connected ∧ (M.induce B).Connected ∧
        r ≤ (M.edgeSet ∩ G.crossEdges A B).ncard := by
  refine exists₂_congr fun _ _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  rw [← (Set.toFinite _).cast_ncard_eq, Nat.cast_le]

/-- Antitonicity of `SimpleGraph.IsEdgePumpkinModel` in the multiplicity `r`. -/
theorem IsEdgePumpkinModel.of_le {G : SimpleGraph V} {r₁ r₂ : ℕ} {M : G.Subgraph}
    (h : G.IsEdgePumpkinModel r₂ M) (hr : r₁ ≤ r₂) : G.IsEdgePumpkinModel r₁ M :=
  let ⟨A, B, hv, hA, hB, hdisj, hcA, hcB, hcross⟩ := h
  ⟨A, B, hv, hA, hB, hdisj, hcA, hcB, (Nat.cast_le.mpr hr).trans hcross⟩

/-- Support-equivalence (forward): every vertex $\theta_r$-model `(A, B)` induces an edge
$\theta_r$-model `(⊤ : G.Subgraph).induce (A ∪ B)` with vertex set `A ∪ B`. -/
theorem IsVertexPumpkinModel.isEdgePumpkinModel_induce_union {G : SimpleGraph V} {r : ℕ}
    {A B : Set V} (h : G.IsVertexPumpkinModel r A B) :
    G.IsEdgePumpkinModel r ((⊤ : G.Subgraph).induce (A ∪ B)) := by
  let M : G.Subgraph := (⊤ : G.Subgraph).induce (A ∪ B)
  have liftC : ∀ {C : Set V}, C ⊆ A ∪ B → (G.induce C).Connected → (M.induce C).Connected :=
    fun {C} hsub hC ↦
      let ι : G.induce C →g (M.induce C).coe :=
        { toFun := id, map_rel' :=
          @fun x y hadj ↦ ⟨x.property, y.property, hsub x.property, hsub y.property, hadj⟩ }
      Subgraph.connected_iff'.mpr <|
        (connected_iff _).mpr ⟨fun a b ↦ (hC.preconnected a b).map ι, hC.nonempty⟩
  refine ⟨A, B, rfl, h.nonempty_left, h.nonempty_right, h.disjoint,
    liftC Set.subset_union_left h.connected_left,
    liftC Set.subset_union_right h.connected_right, ?_⟩
  have hsub : G.crossEdges A B ⊆ M.edgeSet ∩ G.crossEdges A B := by
    rintro e ⟨heE, u, hu, v, hv, rfl⟩
    exact ⟨⟨Or.inl hu, Or.inr hv, G.mem_edgeSet.mp heE⟩, heE, u, hu, v, hv, rfl⟩
  exact h.le_encard_crossEdges.trans (Set.encard_le_encard hsub)

/-- Support-equivalence (backward): every edge $\theta_r$-model `M` yields a vertex
$\theta_r$-model `(A, B)` with `A ∪ B = M.verts`. -/
theorem IsEdgePumpkinModel.exists_isVertexPumpkinModel {G : SimpleGraph V} {r : ℕ}
    {M : G.Subgraph} (h : G.IsEdgePumpkinModel r M) :
    ∃ A B : Set V, A ∪ B = M.verts ∧ G.IsVertexPumpkinModel r A B := by
  obtain ⟨A, B, hv, hA, hB, hdisj, hcA, hcB, hcross⟩ := h
  exact ⟨A, B, hv, hA, hB,
    connected_induce_of_subgraph_induce_connected hcA,
    connected_induce_of_subgraph_induce_connected hcB,
    hdisj, hcross.trans (Set.encard_le_encard Set.inter_subset_right)⟩

/-- `G` has a $\theta_r$-minor iff it admits a subgraph $\theta_r$-model. -/
theorem hasPumpkinMinor_iff_exists_isEdgePumpkinModel {G : SimpleGraph V} {r : ℕ} :
    G.HasPumpkinMinor r ↔ ∃ M : G.Subgraph, G.IsEdgePumpkinModel r M :=
  ⟨fun ⟨_, _, hAB⟩ ↦ ⟨_, hAB.isEdgePumpkinModel_induce_union⟩,
   fun ⟨_, hM⟩ ↦ let ⟨A, B, _, hAB⟩ := hM.exists_isVertexPumpkinModel; ⟨A, B, hAB⟩⟩

/-- For `1 ≤ r`, every edge $\theta_r$-model `M` is connected as a subgraph of `G`. -/
theorem IsEdgePumpkinModel.connected {G : SimpleGraph V} {r : ℕ} {M : G.Subgraph}
    (h : G.IsEdgePumpkinModel r M) (hr : 1 ≤ r) : M.Connected := by
  obtain ⟨A, B, hv, _, _, _, hcA, hcB, hcross⟩ := h
  have hne : (M.edgeSet ∩ G.crossEdges A B).Nonempty := by
    rw [← Set.encard_pos]
    exact lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < r)) hcross
  obtain ⟨_, hMe, _, u, huA, v, hvB, rfl⟩ := hne
  have hsubA : A ⊆ M.verts := hv ▸ Set.subset_union_left
  have hsubB : B ⊆ M.verts := hv ▸ Set.subset_union_right
  let ιA : (M.induce A).coe →g M.coe :=
    { toFun := fun z ↦ ⟨z.val, hsubA z.property⟩, map_rel' := fun hadj ↦ hadj.2.2 }
  let ιB : (M.induce B).coe →g M.coe :=
    { toFun := fun z ↦ ⟨z.val, hsubB z.property⟩, map_rel' := fun hadj ↦ hadj.2.2 }
  have hbr : M.coe.Reachable ⟨u, hsubA huA⟩ ⟨v, hsubB hvB⟩ :=
    Adj.reachable (Subgraph.mem_edgeSet.mp hMe)
  have to_u : ∀ x : M.verts, M.coe.Reachable ⟨u, hsubA huA⟩ x := fun x ↦ by
    have hx : x.val ∈ A ∪ B := hv.symm ▸ x.property
    rcases hx with hxA | hxB
    · exact (hcA.coe.preconnected ⟨u, huA⟩ ⟨x.val, hxA⟩).map ιA
    · exact hbr.trans ((hcB.coe.preconnected ⟨v, hvB⟩ ⟨x.val, hxB⟩).map ιB)
  exact Subgraph.connected_iff'.mpr <|
    (connected_iff _).mpr ⟨fun a b ↦ (to_u a).symm.trans (to_u b), ⟨⟨u, hsubA huA⟩⟩⟩

/-- For `1 ≤ r`, every edge $\theta_r$-model `M` has an edge incident to every `v ∈ M.verts`. -/
theorem IsEdgePumpkinModel.exists_mem_edgeSet_incident {G : SimpleGraph V} {r : ℕ}
    {M : G.Subgraph} (h : G.IsEdgePumpkinModel r M) (hr : 1 ≤ r) {v : V} (hv : v ∈ M.verts) :
    ∃ e ∈ M.edgeSet, v ∈ e := by
  have hconn := h.connected hr
  obtain ⟨A, B, hverts, ⟨a, ha⟩, ⟨b, hb⟩, hdisj, _, _, _⟩ := h
  have hother : ∃ w ∈ M.verts, w ≠ v := by
    have hvm : v ∈ A ∪ B := hverts.symm ▸ hv
    rcases hvm with hvA | hvB
    · exact ⟨b, hverts ▸ Or.inr hb, fun hbv ↦ Set.disjoint_left.mp hdisj hvA (hbv ▸ hb)⟩
    · exact ⟨a, hverts ▸ Or.inl ha, fun hav ↦ Set.disjoint_right.mp hdisj hvB (hav ▸ ha)⟩
  obtain ⟨w, hw, hwv⟩ := hother
  obtain ⟨p⟩ := hconn.coe.preconnected ⟨v, hv⟩ ⟨w, hw⟩
  have hnil : ¬ p.Nil := Walk.not_nil_of_ne fun heq ↦ hwv (congrArg Subtype.val heq).symm
  exact ⟨s(v, p.snd.val), Subgraph.mem_edgeSet.mpr (p.adj_snd hnil), Sym2.mem_mk_left _ _⟩

/-- For `1 ≤ r`, every edge $\theta_r$-model has a nonempty edge set. -/
theorem IsEdgePumpkinModel.nonempty_edgeSet {G : SimpleGraph V} {r : ℕ} {M : G.Subgraph}
    (h : G.IsEdgePumpkinModel r M) (hr : 1 ≤ r) : M.edgeSet.Nonempty := by
  have hne : M.verts.Nonempty := by
    obtain ⟨_, _, hv, ⟨a, ha⟩, _, _, _, _, _⟩ := h
    exact ⟨a, hv ▸ Or.inl ha⟩
  obtain ⟨a, ha⟩ := hne
  obtain ⟨e, he, _⟩ := h.exists_mem_edgeSet_incident hr ha
  exact ⟨e, he⟩

/-- Pushing an edge $\theta_r$-model forward from `G.induce S` to `G`. -/
theorem IsEdgePumpkinModel.map_induce {G : SimpleGraph V} {S : Set V} {r : ℕ}
    {M : (G.induce S).Subgraph} (hM : (G.induce S).IsEdgePumpkinModel r M) :
    G.IsEdgePumpkinModel r (M.map (Embedding.induce S).toHom) := by
  obtain ⟨A, B, hverts, hA, hB, hdisj, hcA, hcB, hcross⟩ := hM
  let f : G.induce S →g G := (Embedding.induce S).toHom
  have liftC : ∀ C : Set S, (M.induce C).Connected →
      ((M.map f).induce (Subtype.val '' C)).Connected := fun C hC ↦ by
    let φ : (M.induce C).coe →g ((M.map f).induce (Subtype.val '' C)).coe :=
      { toFun := fun x ↦ ⟨x.val.val, x.val, x.property, rfl⟩
        map_rel' := @fun x y hadj ↦
          ⟨⟨x.val, x.property, rfl⟩, ⟨y.val, y.property, rfl⟩, x.val, y.val, hadj.2.2, rfl, rfl⟩ }
    have hsurj : Function.Surjective φ := fun ⟨_, u, huC, rfl⟩ ↦ ⟨⟨u, huC⟩, rfl⟩
    obtain ⟨x₀⟩ := hC.coe.nonempty
    exact Subgraph.connected_iff'.mpr <| (connected_iff _).mpr
      ⟨fun a b ↦ by obtain ⟨a', rfl⟩ := hsurj a; obtain ⟨b', rfl⟩ := hsurj b;
                    exact (hC.coe.preconnected a' b').map φ, ⟨φ x₀⟩⟩
  refine ⟨Subtype.val '' A, Subtype.val '' B,
    by rw [Subgraph.map_verts, ← hverts, Set.image_union]; rfl,
    hA.image _, hB.image _, Set.disjoint_image_of_injective Subtype.val_injective hdisj,
    liftC A hcA, liftC B hcB, ?_⟩
  have hinj : Function.Injective (Sym2.map (Subtype.val : S → V)) :=
    Sym2.map.injective Subtype.val_injective
  have heq : Sym2.map Subtype.val '' (M.edgeSet ∩ (G.induce S).crossEdges A B) =
      (M.map f).edgeSet ∩ G.crossEdges (Subtype.val '' A) (Subtype.val '' B) := by
    ext e; constructor
    · rintro ⟨_, ⟨heM, heE, a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨(Subgraph.edgeSet_map _ _).symm ▸ ⟨s(a, b), heM, rfl⟩, heE,
        a.val, ⟨a, ha, rfl⟩, b.val, ⟨b, hb, rfl⟩, rfl⟩
    · rintro ⟨heM, heE, _, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      rw [Subgraph.edgeSet_map] at heM
      obtain ⟨e', he'M, he'eq⟩ := heM
      have : e' = s(a, b) := hinj he'eq
      subst this
      exact ⟨s(a, b), ⟨he'M, heE, a, ha, b, hb, rfl⟩, rfl⟩
  rw [← heq, hinj.injOn.encard_image]
  exact hcross

/-- Pulling an edge $\theta_r$-model with `M.verts ⊆ S` back from `G` to `G.induce S`. -/
theorem IsEdgePumpkinModel.comap_induce {G : SimpleGraph V} {S : Set V} {r : ℕ}
    {M : G.Subgraph} (hMS : M.verts ⊆ S) (hM : G.IsEdgePumpkinModel r M) :
    (G.induce S).IsEdgePumpkinModel r (M.comap (Embedding.induce S).toHom) := by
  obtain ⟨A, B, hverts, hA, hB, hdisj, hcA, hcB, hcross⟩ := hM
  let f : G.induce S →g G := (Embedding.induce S).toHom
  have hAS : A ⊆ S := (hverts ▸ Set.subset_union_left).trans hMS
  have hBS : B ⊆ S := (hverts ▸ Set.subset_union_right).trans hMS
  have dropC : ∀ {C : Set V}, C ⊆ S → (M.induce C).Connected →
      ((M.comap f).induce (Subtype.val ⁻¹' C)).Connected := fun {C} hCS hC ↦ by
    let φ : (M.induce C).coe →g ((M.comap f).induce (Subtype.val ⁻¹' C)).coe :=
      { toFun := fun x ↦ ⟨⟨x.val, hCS x.property⟩, x.property⟩
        map_rel' := @fun x y hadj ↦ ⟨x.property, y.property, M.adj_sub hadj.2.2, hadj.2.2⟩ }
    have hsurj : Function.Surjective φ := fun ⟨⟨u, _⟩, huC⟩ ↦ ⟨⟨u, huC⟩, rfl⟩
    obtain ⟨x₀⟩ := hC.coe.nonempty
    exact Subgraph.connected_iff'.mpr <| (connected_iff _).mpr
      ⟨fun a b ↦ by obtain ⟨a', rfl⟩ := hsurj a; obtain ⟨b', rfl⟩ := hsurj b;
                    exact (hC.coe.preconnected a' b').map φ, ⟨φ x₀⟩⟩
  refine ⟨Subtype.val ⁻¹' A, Subtype.val ⁻¹' B, by ext x; simp [← hverts],
    let ⟨a, ha⟩ := hA; ⟨⟨a, hAS ha⟩, ha⟩, let ⟨b, hb⟩ := hB; ⟨⟨b, hBS hb⟩, hb⟩,
    hdisj.preimage _, dropC hAS hcA, dropC hBS hcB, ?_⟩
  have hinj : Function.Injective (Sym2.map (Subtype.val : S → V)) :=
    Sym2.map.injective Subtype.val_injective
  have heq : Sym2.map Subtype.val ''
      ((M.comap f).edgeSet ∩ (G.induce S).crossEdges (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B)) =
      M.edgeSet ∩ G.crossEdges A B := by
    ext e; constructor
    · rintro ⟨_, ⟨heM, heE, a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨Subgraph.mem_edgeSet.mpr (Subgraph.mem_edgeSet.mp heM).2, heE, a.val, ha, b.val, hb,
        rfl⟩
    · rintro ⟨heM, heE, a, ha, b, hb, rfl⟩
      exact ⟨s(⟨a, hAS ha⟩, ⟨b, hBS hb⟩),
        ⟨⟨G.mem_edgeSet.mp heE, Subgraph.mem_edgeSet.mp heM⟩, heE,
          ⟨a, hAS ha⟩, ha, ⟨b, hBS hb⟩, hb, rfl⟩, rfl⟩
  rw [← hinj.injOn.encard_image, heq]
  exact hcross

/-- The star-subtree subgraph obtained from a vertex `v : V`, a subgraph `T : G.Subgraph`, and a
marked vertex set `M : Set V`: its vertex set is `insert v T.verts`, and its edges are the edges of
`T` together with all edges `s(v, w)` of `G` with `w ∈ M ∩ T.verts`. -/
def starSubtreeModel (G : SimpleGraph V) (v : V) (T : G.Subgraph) (M : Set V) : G.Subgraph where
  verts := insert v T.verts
  Adj x y := T.Adj x y ∨
    (x = v ∧ y ∈ M ∧ y ∈ T.verts ∧ G.Adj v y) ∨
    (y = v ∧ x ∈ M ∧ x ∈ T.verts ∧ G.Adj v x)
  adj_sub := by rintro x y (h | ⟨rfl, _, _, h⟩ | ⟨rfl, _, _, h⟩); exacts [T.adj_sub h, h, h.symm]
  edge_vert := by
    rintro x y (h | ⟨rfl, _, _, _⟩ | ⟨rfl, _, hx, _⟩)
    exacts [Or.inr (T.edge_vert h), Or.inl rfl, Or.inr hx]
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨rfl, hyM, hyT, hadj⟩ | ⟨rfl, hxM, hxT, hadj⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨rfl, hyM, hyT, hadj⟩)
    · exact Or.inr (Or.inl ⟨rfl, hxM, hxT, hadj⟩)⟩

/-- Definitional expansion of `SimpleGraph.starSubtreeModel`. -/
lemma starSubtreeModel_def (G : SimpleGraph V) (v : V) (T : G.Subgraph) (M : Set V) :
    (G.starSubtreeModel v T M).verts = insert v T.verts ∧
      ∀ x y, (G.starSubtreeModel v T M).Adj x y ↔
        T.Adj x y ∨ (x = v ∧ y ∈ M ∧ y ∈ T.verts ∧ G.Adj v y) ∨
          (y = v ∧ x ∈ M ∧ x ∈ T.verts ∧ G.Adj v x) :=
  ⟨rfl, fun _ _ ↦ Iff.rfl⟩

@[simp, grind =]
lemma starSubtreeModel_verts (G : SimpleGraph V) (v : V) (T : G.Subgraph) (M : Set V) :
    (G.starSubtreeModel v T M).verts = insert v T.verts := rfl

@[simp, grind =]
lemma starSubtreeModel_adj (G : SimpleGraph V) (v : V) (T : G.Subgraph) (M : Set V) (x y : V) :
    (G.starSubtreeModel v T M).Adj x y ↔
      T.Adj x y ∨ (x = v ∧ y ∈ M ∧ y ∈ T.verts ∧ G.Adj v y) ∨
        (y = v ∧ x ∈ M ∧ x ∈ T.verts ∧ G.Adj v x) := Iff.rfl

/-- Edge-set characterization of `SimpleGraph.starSubtreeModel`. -/
theorem starSubtreeModel_edgeSet (G : SimpleGraph V) (v : V) (T : G.Subgraph) (M : Set V) :
    (G.starSubtreeModel v T M).edgeSet =
      T.edgeSet ∪ {e ∈ G.edgeSet | ∃ w ∈ M ∩ T.verts, e = s(v, w)} := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Subgraph.mem_edgeSet, starSubtreeModel_adj, Set.mem_union, Set.mem_ofPred_eq,
      SimpleGraph.mem_edgeSet, Set.mem_inter_iff, Sym2.eq_iff]
    constructor
    · rintro (h | ⟨rfl, hyM, hyT, hadj⟩ | ⟨rfl, hxM, hxT, hadj⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hadj, y, ⟨hyM, hyT⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨hadj.symm, x, ⟨hxM, hxT⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro (h | ⟨hadj, w, ⟨hwM, hwT⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨rfl, hwM, hwT, hadj⟩)
      · exact Or.inr (Or.inr ⟨rfl, hwM, hwT, hadj.symm⟩)

/-- If `T` is a connected subgraph of `G` avoiding `v`, and `M ⊆ T.verts` consists of at least `r`
neighbors of `v` in `G`, then `G.starSubtreeModel v T M` is an edge $\theta_r$-model in `G`. -/
theorem isEdgePumpkinModel_starSubtreeModel {G : SimpleGraph V} {v : V} {T : G.Subgraph}
    {M : Set V} {r : ℕ} (hv : v ∉ T.verts) (hT : T.Connected) (hMT : M ⊆ T.verts)
    (hadj : ∀ w ∈ M, G.Adj v w) (hcard : (r : ENat) ≤ M.encard) :
    G.IsEdgePumpkinModel r (G.starSubtreeModel v T M) := by
  let S := G.starSubtreeModel v T M
  let ι : T.coe →g (S.induce T.verts).coe :=
    { toFun := id, map_rel' := @fun x y h ↦ ⟨x.property, y.property, Or.inl h⟩ }
  have hTne : T.verts.Nonempty := let ⟨⟨x, hx⟩⟩ := hT.coe.nonempty; ⟨x, hx⟩
  have hconnB : (S.induce T.verts).Connected := Subgraph.connected_iff'.mpr <|
    (connected_iff _).mpr ⟨fun a b ↦ (hT.coe.preconnected a b).map ι, hT.coe.nonempty⟩
  have hconnA : (S.induce {v}).Connected := Subgraph.connected_iff'.mpr <|
    (connected_iff _).mpr ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
      cases Set.mem_singleton_iff.mp hx; cases Set.mem_singleton_iff.mp hy; exact .refl _,
      ⟨⟨v, rfl⟩⟩⟩
  refine ⟨{v}, T.verts, by simp, Set.singleton_nonempty v, hTne,
    Set.disjoint_singleton_left.mpr hv, hconnA, hconnB, ?_⟩
  let f : V → Sym2 V := fun w ↦ s(v, w)
  have hinj : Function.Injective f := fun w₁ w₂ heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h₁, h₂⟩
    · exact h
    · exact h₂.trans h₁
  have hsub : f '' M ⊆ S.edgeSet ∩ G.crossEdges {v} T.verts := by
    rintro _ ⟨w, hwM, rfl⟩
    exact ⟨Subgraph.mem_edgeSet.mpr (Or.inr (Or.inl ⟨rfl, hwM, hMT hwM, hadj w hwM⟩)),
      G.mem_edgeSet.mpr (hadj w hwM), v, rfl, w, hMT hwM, rfl⟩
  exact hcard.trans <| (hinj.injOn.encard_image).symm.trans_le (Set.encard_le_encard hsub)

/-- Two star-subtree models centered at the same vertex `v ∉ T₁.verts ∪ T₂.verts` are edge-disjoint
whenever `T₁, T₂` are edge-disjoint and `M₁, M₂` are disjoint. -/
theorem disjoint_edgeSet_starSubtreeModel {G : SimpleGraph V} {v : V} {T₁ T₂ : G.Subgraph}
    {M₁ M₂ : Set V} (hv₁ : v ∉ T₁.verts) (hv₂ : v ∉ T₂.verts)
    (hT : Disjoint T₁.edgeSet T₂.edgeSet) (hM : Disjoint M₁ M₂) :
    Disjoint (G.starSubtreeModel v T₁ M₁).edgeSet (G.starSubtreeModel v T₂ M₂).edgeSet := by
  rw [Set.disjoint_left]
  intro e he₁ he₂
  induction e using Sym2.ind with
  | _ x y =>
    rw [Subgraph.mem_edgeSet, starSubtreeModel_adj] at he₁ he₂
    rcases he₁ with h₁ | ⟨rfl, hyM₁, _, _⟩ | ⟨rfl, hxM₁, _, _⟩
    · rcases he₂ with h₂ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩
      · exact Set.disjoint_left.mp hT (Subgraph.mem_edgeSet.mpr h₁) (Subgraph.mem_edgeSet.mpr h₂)
      · exact hv₁ (T₁.edge_vert h₁)
      · exact hv₁ (T₁.edge_vert h₁.symm)
    · rcases he₂ with h₂ | ⟨_, hyM₂, _, _⟩ | ⟨rfl, _, _, hadj⟩
      · exact hv₂ (T₂.edge_vert h₂)
      · exact Set.disjoint_left.mp hM hyM₁ hyM₂
      · exact G.loopless.irrefl _ hadj
    · rcases he₂ with h₂ | ⟨rfl, _, _, hadj⟩ | ⟨_, hxM₂, _, _⟩
      · exact hv₂ (T₂.edge_vert h₂.symm)
      · exact G.loopless.irrefl _ hadj
      · exact Set.disjoint_left.mp hM hxM₁ hxM₂

end EdgePumpkinModelsAndStarSubtree

/-! ### Nontrivial separation witnesses -/

section Witnesses

/-- In `completeGraph (Fin 2)`, `({0}, {1})` is a vertex $\theta_1$-model. -/
theorem isVertexPumpkinModel_completeGraph_fin2 :
    (completeGraph (Fin 2)).IsVertexPumpkinModel 1 {(0 : Fin 2)} {1} := by
  refine ⟨Set.singleton_nonempty 0, Set.singleton_nonempty 1,
    (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨0, rfl⟩⟩⟩,
    (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨1, rfl⟩⟩⟩,
    Set.disjoint_singleton.mpr (by decide), ?_⟩
  exact Set.one_le_encard_iff_nonempty.mpr
    ⟨s((0 : Fin 2), 1), by simp, 0, rfl, 1, rfl, rfl⟩

/-- `completeGraph (Fin 2)` has no $\theta_2$-minor (it only has one edge). -/
theorem not_hasPumpkinMinor_completeGraph_fin2_two :
    ¬ (completeGraph (Fin 2)).HasPumpkinMinor 2 := by
  rintro ⟨A, B, hAB⟩
  have hle : ((completeGraph (Fin 2)).crossEdges A B).ncard ≤
      (completeGraph (Fin 2)).edgeSet.ncard :=
    Set.ncard_le_ncard (crossEdges_subset_edgeSet _ A B) (Set.toFinite _)
  have hedge : (completeGraph (Fin 2)).edgeSet = {s((0 : Fin 2), 1)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeSet, top_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      revert u v; decide
  have h2 := hAB.le_ncard_crossEdges
  rw [hedge, Set.ncard_singleton] at hle
  omega

/-- In `completeGraph (Fin 3)`, `({0}, {1, 2})` is a vertex $\theta_2$-model. -/
theorem isVertexPumpkinModel_completeGraph_fin3_two :
    (completeGraph (Fin 3)).IsVertexPumpkinModel 2 {(0 : Fin 3)} {1, 2} := by
  refine isVertexPumpkinModel_iff_ncard.mpr
    ⟨Set.singleton_nonempty 0, ⟨1, Set.mem_insert _ _⟩,
      (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨0, rfl⟩⟩⟩, ?_, ?_, ?_⟩
  · refine (connected_iff _).mpr ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨1, Set.mem_insert _ _⟩⟩⟩
    have h12 : ((completeGraph (Fin 3)).induce {(1 : Fin 3), 2}).Adj
        ⟨1, Set.mem_insert _ _⟩ ⟨2, Set.mem_insert_of_mem _ rfl⟩ := by decide
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [.refl _, h12.reachable, h12.symm.reachable, .refl _]
  · rw [Set.disjoint_singleton_left]; decide
  · have hsub : ({s((0 : Fin 3), 1), s(0, 2)} : Set (Sym2 (Fin 3))) ⊆
        (completeGraph (Fin 3)).crossEdges {0} {1, 2} := by
      rintro e (rfl | rfl)
      · exact ⟨by simp, 0, rfl, 1, Set.mem_insert _ _, rfl⟩
      · exact ⟨by simp, 0, rfl, 2, Set.mem_insert_of_mem _ rfl, rfl⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_pair (by decide)] at hle

/-- `[Nontrivial]` separation witness on `Fin 2` for `SimpleGraph.IsVertexPumpkinModel`. -/
theorem exists_nontrivial_isVertexPumpkinModel_and_not :
    (completeGraph (Fin 2)).IsVertexPumpkinModel 1 {(0 : Fin 2)} {1} ∧
      ¬ (⊥ : SimpleGraph (Fin 2)).IsVertexPumpkinModel 1 {(0 : Fin 2)} {1} := by
  refine ⟨isVertexPumpkinModel_completeGraph_fin2, fun h ↦ ?_⟩
  obtain ⟨_, _, _, _, hadj⟩ := h.exists_adj_cross le_rfl
  exact hadj

/-- `[Nontrivial]` separation witness on `Fin 2` for `SimpleGraph.IsEdgePumpkinModel`. -/
theorem exists_nontrivial_isEdgePumpkinModel_and_not :
    (completeGraph (Fin 2)).IsEdgePumpkinModel 1
      ((⊤ : (completeGraph (Fin 2)).Subgraph).induce ({(0 : Fin 2)} ∪ {1})) ∧
      ¬ (completeGraph (Fin 2)).IsEdgePumpkinModel 1 (⊥ : (completeGraph (Fin 2)).Subgraph) := by
  refine ⟨isVertexPumpkinModel_completeGraph_fin2.isEdgePumpkinModel_induce_union, fun h ↦ ?_⟩
  obtain ⟨e, he⟩ := h.nonempty_edgeSet le_rfl
  simp at he

/-- `[Nontrivial]` separation witness on `Fin 2` for `SimpleGraph.HasPumpkinMinor`. -/
theorem exists_nontrivial_hasPumpkinMinor_and_not :
    (completeGraph (Fin 2)).HasPumpkinMinor 1 ∧
      ¬ (completeGraph (Fin 2)).HasPumpkinMinor 2 :=
  ⟨⟨{0}, {1}, isVertexPumpkinModel_completeGraph_fin2⟩,
    not_hasPumpkinMinor_completeGraph_fin2_two⟩

end Witnesses

end SimpleGraph
