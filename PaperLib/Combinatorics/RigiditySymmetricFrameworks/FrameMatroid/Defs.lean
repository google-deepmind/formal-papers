module

public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.Balanced
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.Defs
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.DerivedCovering
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.SparsityMatroid
public import TauCeti.Combinatorics.Graph.Serre.Multigraph

import Mathlib.Tactic.Group

/-!
# Frame Independence and Balanced Connected Components on Gain Graphs

Let `Γ` be a graph with fixed-point-free dart reversal (`TauCeti.SerreGraph`) and let `G` be a
(not necessarily abelian) group. On the undirected geometric edge set `Γ.Edge = E₀ / ~_rev` with
underlying multigraph `Γ.toGraph : Graph Γ.V Γ.Edge`, each subset `F : Set Γ.Edge` lifts to a
reversal-closed preimage dart set `Γ.edgePreimageDarts F = {e ∈ Γ.E | Γ.edge e ∈ F}`.

This module develops the geometric-edge preimage, Zaslavsky `(1, 1)`-gain frame independence
(`IsFrameIndep`), balanced connected components (`IsBalancedComponent`), component potential
existence and uniqueness up to right multiplication by a single group constant, and universal
balance of forest geometric-edge subsets and tree components.

## Main declarations

* `TauCeti.SerreGraph.edgePreimageDarts`, `TauCeti.SerreGraph.restrictEdges`,
  `TauCeti.SerreGraph.toGraph_edgeVertexSpan_eq`, `TauCeti.SerreGraph.instFiniteEdge`.
* `TauCeti.SerreGraph.IsFrameIndep`, `TauCeti.SerreGraph.isFrameIndep_empty`,
  `TauCeti.SerreGraph.IsFrameIndep.subset`, `TauCeti.SerreGraph.isFrameIndep_switchGain_iff`,
  `TauCeti.SerreGraph.IsSwitchingEquiv.isFrameIndep_iff`,
  `TauCeti.SerreGraph.IsBalanced.isFrameIndep_iff_isKLSparseSet`.
* `TauCeti.SerreGraph.IsBalancedComponent`,
  `TauCeti.SerreGraph.isBalancedComponent_iff_exists_potential`,
  `TauCeti.SerreGraph.exists_eq_mul_const_of_component_potential`,
  `TauCeti.SerreGraph.isBalancedOn_edgePreimageDarts_of_isForest`,
  `TauCeti.SerreGraph.isBalancedComponent_of_isForest`.
-/

@[expose] public section

open Set
open scoped Graph

universe u v w

namespace TauCeti.SerreGraph

/-! ### Preimage dart sets, geometric-edge finiteness, and `(1, 1)`-gain frame independence -/

section PreimageAndFrameIndep

variable (Γ : SerreGraph.{u, v})

/-- Reversal-closed preimage dart set `F̃ = {e : Γ.E | Γ.edge e ∈ F}` of `F : Set Γ.Edge`. -/
def edgePreimageDarts (F : Set Γ.Edge) : Set Γ.E := Γ.edge ⁻¹' F

/-- Definitional unfolding of `TauCeti.SerreGraph.edgePreimageDarts`. -/
theorem edgePreimageDarts_def (F : Set Γ.Edge) : Γ.edgePreimageDarts F = Γ.edge ⁻¹' F := rfl

/-- Membership characterization for `TauCeti.SerreGraph.edgePreimageDarts`. -/
@[simp, grind =]
theorem mem_edgePreimageDarts_iff {F : Set Γ.Edge} {e : Γ.E} :
    e ∈ Γ.edgePreimageDarts F ↔ Γ.edge e ∈ F := Iff.rfl

/-- The preimage dart set of the empty edge set is empty. -/
@[simp, grind =] theorem edgePreimageDarts_empty : Γ.edgePreimageDarts ∅ = ∅ := rfl

/-- The preimage dart set of the universal edge set is the universal dart set. -/
@[simp, grind =] theorem edgePreimageDarts_univ : Γ.edgePreimageDarts Set.univ = Set.univ := rfl

/-- Preimage dart sets commute with binary union. -/
@[simp, grind =]
theorem edgePreimageDarts_union (F₁ F₂ : Set Γ.Edge) :
    Γ.edgePreimageDarts (F₁ ∪ F₂) = Γ.edgePreimageDarts F₁ ∪ Γ.edgePreimageDarts F₂ := rfl

/-- Preimage dart sets commute with binary intersection. -/
@[simp, grind =]
theorem edgePreimageDarts_inter (F₁ F₂ : Set Γ.Edge) :
    Γ.edgePreimageDarts (F₁ ∩ F₂) = Γ.edgePreimageDarts F₁ ∩ Γ.edgePreimageDarts F₂ := rfl

/-- The preimage dart set of `{Γ.edge e₀}` consists of `e₀` and its reverse `Γ.rev e₀`. -/
theorem edgePreimageDarts_singleton (e₀ : Γ.E) :
    Γ.edgePreimageDarts {Γ.edge e₀} = {e₀, Γ.rev e₀} := by
  ext e; simp [Γ.edge_eq_iff]

/-- Monotonicity of `TauCeti.SerreGraph.edgePreimageDarts` with respect to edge inclusion. -/
@[gcongr]
theorem edgePreimageDarts_mono {F₁ F₂ : Set Γ.Edge} (h : F₁ ⊆ F₂) :
    Γ.edgePreimageDarts F₁ ⊆ Γ.edgePreimageDarts F₂ := preimage_mono h

/-- `Γ.edgePreimageDarts F` is closed under dart reversal `Γ.rev`. -/
theorem rev_mem_edgePreimageDarts {F : Set Γ.Edge} {e : Γ.E}
    (he : e ∈ Γ.edgePreimageDarts F) : Γ.rev e ∈ Γ.edgePreimageDarts F := by
  rw [mem_edgePreimageDarts_iff] at he ⊢; rwa [Γ.edge_rev]

/-- A reversed dart lies in `Γ.edgePreimageDarts F` if and only if the original dart does. -/
@[grind =]
theorem rev_mem_edgePreimageDarts_iff {F : Set Γ.Edge} {e : Γ.E} :
    Γ.rev e ∈ Γ.edgePreimageDarts F ↔ e ∈ Γ.edgePreimageDarts F :=
  ⟨fun h ↦ Γ.rev_rev e ▸ Γ.rev_mem_edgePreimageDarts h, Γ.rev_mem_edgePreimageDarts⟩

/-- Spanning Serre subgraph `(V₀, F̃)` obtained by restricting `Γ` to `Γ.edgePreimageDarts F`. -/
abbrev restrictEdges (F : Set Γ.Edge) : SerreGraph.{u, v} :=
  Γ.restrict (Γ.edgePreimageDarts F) fun _ he ↦ Γ.rev_mem_edgePreimageDarts he

/-- A Serre graph with finitely many darts has finitely many geometric edges `Γ.Edge`. -/
instance instFiniteEdge [Finite Γ.E] : Finite Γ.Edge :=
  Finite.of_surjective Γ.edge Γ.edge_surjective

/-- When `Γ.E` is finite, the edge set `E(Γ.toGraph)` of the underlying multigraph is finite. -/
instance instFiniteEdgeSetToGraph [Finite Γ.E] : Finite E(Γ.toGraph) := by
  rw [edgeSet_toGraph]; infer_instance

/-- Every dart `e : Γ.E` links `Γ.src e` and `Γ.tgt e` along `Γ.edge e` in `Γ.toGraph`. -/
theorem toGraph_isLink_edge_src_tgt (e : Γ.E) :
    Γ.toGraph.IsLink (Γ.edge e) (Γ.src e) (Γ.tgt e) := by rw [toGraph_isLink, edgeEnds_edge]

/-- The incident vertex span `Γ.toGraph.edgeVertexSpan F` in the underlying multigraph coincides
with the set of sources and targets of darts in `Γ.edgePreimageDarts F`. -/
theorem toGraph_edgeVertexSpan_eq (F : Set Γ.Edge) :
    Γ.toGraph.edgeVertexSpan F =
      {v : Γ.V | ∃ e ∈ Γ.edgePreimageDarts F, Γ.src e = v ∨ Γ.tgt e = v} := by
  ext v; rw [Graph.mem_edgeVertexSpan_iff_exists_inc, mem_ofPred_eq]
  refine ⟨fun ⟨q, hqF, _, hlink⟩ ↦ ?_, fun ⟨e, heF, h⟩ ↦ h.elim
    (fun hs ↦ hs ▸ ⟨Γ.edge e, heF, (Γ.toGraph_isLink_edge_src_tgt e).inc_left⟩)
    (fun ht ↦ ht ▸ ⟨Γ.edge e, heF, (Γ.toGraph_isLink_edge_src_tgt e).inc_right⟩)⟩
  obtain ⟨e, rfl⟩ := Γ.edge_surjective q
  rw [toGraph_isLink, edgeEnds_edge, Sym2.eq_iff] at hlink
  exact hlink.elim (fun ⟨hs, _⟩ ↦ ⟨e, hqF, Or.inl hs⟩) (fun ⟨_, ht⟩ ↦ ⟨e, hqF, Or.inr ht⟩)

/-- Zaslavsky `(1, 1)`-gain frame independence (`(1, 1, 0)`-gain sparsity): a geometric-edge set
`F : Set Γ.Edge` is frame-independent under `ψ : Γ.E → G` if `F` is finite and every nonempty
subset `F' ⊆ F` satisfies `|F'| ≤ |V₀(F̃')|`, with strict inequality `|F'| + 1 ≤ |V₀(F̃')|` whenever
`Γ.edgePreimageDarts F'` is `ψ`-balanced. -/
def IsFrameIndep {G : Type w} [Group G] (ψ : Γ.E → G) (F : Set Γ.Edge) : Prop :=
  F.Finite ∧ ∀ F' ⊆ F, F'.Nonempty →
    F'.ncard ≤ (Γ.toGraph.edgeVertexSpan F').ncard ∧
    (Γ.IsBalancedOn ψ (Γ.edgePreimageDarts F') →
      F'.ncard + 1 ≤ (Γ.toGraph.edgeVertexSpan F').ncard)

/-- Definitional unfolding of `TauCeti.SerreGraph.IsFrameIndep`. -/
theorem isFrameIndep_def {G : Type w} [Group G] (ψ : Γ.E → G) (F : Set Γ.Edge) :
    Γ.IsFrameIndep ψ F = (F.Finite ∧ ∀ F' ⊆ F, F'.Nonempty →
      F'.ncard ≤ (Γ.toGraph.edgeVertexSpan F').ncard ∧
      (Γ.IsBalancedOn ψ (Γ.edgePreimageDarts F') →
        F'.ncard + 1 ≤ (Γ.toGraph.edgeVertexSpan F').ncard)) := rfl

/-- Logical characterization of `TauCeti.SerreGraph.IsFrameIndep`. -/
@[grind =]
theorem isFrameIndep_iff {G : Type w} [Group G] (ψ : Γ.E → G) (F : Set Γ.Edge) :
    Γ.IsFrameIndep ψ F ↔ F.Finite ∧ ∀ F' ⊆ F, F'.Nonempty →
      F'.ncard ≤ (Γ.toGraph.edgeVertexSpan F').ncard ∧
      (Γ.IsBalancedOn ψ (Γ.edgePreimageDarts F') →
        F'.ncard + 1 ≤ (Γ.toGraph.edgeVertexSpan F').ncard) := Iff.rfl

/-- The empty geometric-edge set is frame-independent for every dart labelling `ψ`. -/
@[simp]
theorem isFrameIndep_empty {G : Type w} [Group G] (ψ : Γ.E → G) : Γ.IsFrameIndep ψ ∅ :=
  ⟨finite_empty, fun _ hsub hne ↦ (not_nonempty_empty (eq_empty_of_subset hsub rfl ▸ hne)).elim⟩

variable {Γ} in
/-- Every frame-independent edge set is finite. -/
theorem IsFrameIndep.finite {G : Type w} [Group G] {ψ : Γ.E → G} {F : Set Γ.Edge}
    (hF : Γ.IsFrameIndep ψ F) : F.Finite := hF.1

variable {Γ} in
/-- Every nonempty subset `F' ⊆ F` of a frame-independent set satisfies `|F'| ≤ |V₀(F̃')|`. -/
theorem IsFrameIndep.ncard_le {G : Type w} [Group G] {ψ : Γ.E → G} {F F' : Set Γ.Edge}
    (hF : Γ.IsFrameIndep ψ F) (hsub : F' ⊆ F) (hne : F'.Nonempty) :
    F'.ncard ≤ (Γ.toGraph.edgeVertexSpan F').ncard := (hF.2 F' hsub hne).1

variable {Γ} in
/-- Every nonempty `ψ`-balanced subset `F' ⊆ F` of a frame-independent set satisfies
`|F'| + 1 ≤ |V₀(F̃')|`. -/
theorem IsFrameIndep.ncard_add_one_le_of_isBalancedOn {G : Type w} [Group G]
    {ψ : Γ.E → G} {F F' : Set Γ.Edge} (hF : Γ.IsFrameIndep ψ F) (hsub : F' ⊆ F)
    (hne : F'.Nonempty) (hbal : Γ.IsBalancedOn ψ (Γ.edgePreimageDarts F')) :
    F'.ncard + 1 ≤ (Γ.toGraph.edgeVertexSpan F').ncard := (hF.2 F' hsub hne).2 hbal

variable {Γ} in
/-- Frame independence is hereditary under subset inclusion `F₁ ⊆ F₂`. -/
theorem IsFrameIndep.subset {G : Type w} [Group G] {ψ : Γ.E → G} {F₁ F₂ : Set Γ.Edge}
    (hF₂ : Γ.IsFrameIndep ψ F₂) (hsub : F₁ ⊆ F₂) : Γ.IsFrameIndep ψ F₁ :=
  ⟨hF₂.1.subset hsub, fun F' hF' hne ↦ hF₂.2 F' (hF'.trans hsub) hne⟩

/-- Frame independence is invariant under vertex-potential switching. -/
@[simp, grind =]
theorem isFrameIndep_switchGain_iff {G : Type w} [Group G] (ψ : Γ.E → G) (η : Γ.V → G)
    (F : Set Γ.Edge) :
    Γ.IsFrameIndep (Γ.switchGain ψ η) F ↔ Γ.IsFrameIndep ψ F := by
  simp only [isFrameIndep_iff, Γ.isBalancedOn_switchGain_iff]

variable {Γ} in
/-- Switching-equivalent dart labellings have identical frame-independent edge sets. -/
theorem IsSwitchingEquiv.isFrameIndep_iff {G : Type w} [Group G] {ψ₁ ψ₂ : Γ.E → G}
    (h : Γ.IsSwitchingEquiv ψ₁ ψ₂) (F : Set Γ.Edge) :
    Γ.IsFrameIndep ψ₁ F ↔ Γ.IsFrameIndep ψ₂ F := by
  rcases h with ⟨η, rfl⟩; exact (Γ.isFrameIndep_switchGain_iff ψ₁ η F).symm

variable {Γ} in
/-- Transfer of frame independence across switching equivalence. -/
theorem IsFrameIndep.of_isSwitchingEquiv {G : Type w} [Group G] {ψ₁ ψ₂ : Γ.E → G}
    {F : Set Γ.Edge} (hF : Γ.IsFrameIndep ψ₁ F) (hsw : Γ.IsSwitchingEquiv ψ₁ ψ₂) :
    Γ.IsFrameIndep ψ₂ F := (hsw.isFrameIndep_iff F).mp hF

variable {Γ} in
/-- Under a globally balanced dart labelling `ψ`, frame independence coincides with `(1, 1)`-count
sparsity on the underlying multigraph `Γ.toGraph`. -/
theorem IsBalanced.isFrameIndep_iff_isKLSparseSet {G : Type w} [Group G] {ψ : Γ.E → G}
    (hbal : Γ.IsBalanced ψ) (F : Set Γ.Edge) :
    Γ.IsFrameIndep ψ F ↔ Γ.toGraph.IsKLSparseSet 1 1 F := by
  rw [isFrameIndep_iff, Graph.isKLSparseSet_iff]
  simp only [edgeSet_toGraph, subset_univ, true_and, one_mul]
  refine and_congr_right fun _ ↦ forall_congr' fun F' ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ?_
  have hF'bal := hbal.isBalancedOn (Γ.edgePreimageDarts F')
  exact ⟨fun h ↦ h.2 hF'bal, fun h ↦ ⟨by omega, fun _ ↦ h⟩⟩

end PreimageAndFrameIndep

/-! ### Connected components of `(V₀, F̃)` and component potentials -/

section ComponentPotentials

variable (Γ : SerreGraph.{u, v})

/-- Walk reachability in `Γ.toGraph.restrict F` coincides with directed Serre path reachability in
`Γ.restrictEdges F`. -/
theorem toGraph_restrict_reachable_iff (F : Set Γ.Edge) (u v : Γ.V) :
    (Γ.toGraph.restrict F).Reachable u v ↔ Nonempty ((Γ.restrictEdges F).Path u v) := by
  rw [Graph.reachable_def]
  simp only [Graph.vertexSet_restrict, vertexSet_toGraph, mem_univ, true_and]
  constructor
  · rintro ⟨w⟩; induction w with
    | nil => exact ⟨.nil⟩
    | @cons a b _ _ h _ ih =>
      obtain ⟨e, heq⟩ := Γ.exists_hom_of_toGraph_isLink h.2
      obtain ⟨p⟩ := ih
      have heF : e.val ∈ Γ.edgePreimageDarts F := by rw [mem_edgePreimageDarts_iff, heq]; exact h.1
      let e' : @Quiver.Hom (Γ.restrictEdges F).V (Γ.restrictEdges F).toQuiver a b :=
        ⟨⟨e.val, heF⟩, e.property⟩
      exact ⟨e'.toPath.comp p⟩
  · rintro ⟨p⟩; induction p with
    | nil => exact ⟨.nil⟩
    | @cons b c _ e ih =>
      obtain ⟨w⟩ := ih
      have hlink : (Γ.toGraph.restrict F).IsLink (Γ.edge e.val.val) b c :=
        ⟨e.val.property, Γ.toGraph_isLink_edge ⟨e.val.val, e.property⟩⟩
      exact ⟨w.append hlink.toWalk⟩

/-- Any dart in `Γ.edgePreimageDarts F` has its source in a connected component `C` of
`Γ.toGraph.restrict F` if and only if its target lies in `C`. -/
theorem src_mem_iff_tgt_mem_of_mem_edgePreimageDarts {F : Set Γ.Edge}
    (C : (Γ.toGraph.restrict F).ConnectedComponent) {e : Γ.E}
    (he : e ∈ Γ.edgePreimageDarts F) :
    Γ.src e ∈ V(C.val) ↔ Γ.tgt e ∈ V(C.val) := by
  have hlink : (Γ.toGraph.restrict F).IsLink (Γ.edge e) (Γ.src e) (Γ.tgt e) :=
    ⟨he, Γ.toGraph_isLink_edge_src_tgt e⟩
  exact ⟨fun hs ↦ C.property.isClosedSubgraph.mem_vertexSet_of_reachable hs hlink.reachable,
    fun ht ↦ C.property.isClosedSubgraph.mem_vertexSet_of_reachable ht hlink.reachable.symm⟩

/-- Subset balance on a reversal-closed dart set `S ⊆ Γ.E` is equivalent to global balance on the
restricted Serre graph `Γ.restrict S hS`. -/
theorem isBalancedOn_iff_isBalanced_restrict {G : Type w} [Monoid G] {ψ : Γ.E → G} {S : Set Γ.E}
    (hS : ∀ e ∈ S, Γ.rev e ∈ S) :
    Γ.IsBalancedOn ψ S ↔
      (Γ.restrict S hS).IsBalanced (ψ ∘ (Γ.restrictInclusion S hS).mapE) := by
  rw [Γ.isBalancedOn_iff, (Γ.restrict S hS).isBalanced_iff_forall_closed_path]
  refine ⟨fun h u q ↦ ?_, fun h u c hc ↦ ?_⟩
  · rw [← Hom.pathGain_mapPath (Γ.restrict S hS) (Γ.restrictInclusion S hS) ψ q]
    exact h u _ fun e he ↦ Γ.mem_of_mem_darts_mapPath S hS q he
  · obtain ⟨q, hq⟩ := Γ.exists_restrict_path S hS c hc
    have hmap := Hom.pathGain_mapPath (Γ.restrict S hS) (Γ.restrictInclusion S hS) ψ q
    rw [hq] at hmap; exact hmap.trans (h u q)

variable {Γ} in
/-- Subset balance on a reversal-closed dart set `S ⊆ Γ.E` is equivalent to the existence of a
vertex potential `η : Γ.V → G` factoring `ψ` on `S`. -/
theorem IsGainAssignment.isBalancedOn_iff_exists_potential {G : Type w} [Group G] {ψ : Γ.E → G}
    (hψ : Γ.IsGainAssignment ψ) {S : Set Γ.E} (hS : ∀ e ∈ S, Γ.rev e ∈ S) :
    Γ.IsBalancedOn ψ S ↔
      ∃ η : Γ.V → G, ∀ e ∈ S, ψ e = η (Γ.src e) * (η (Γ.tgt e))⁻¹ := by
  rw [Γ.isBalancedOn_iff_isBalanced_restrict hS,
    (hψ.comp_hom (Γ.restrictInclusion S hS)).isBalanced_iff_exists_potential]
  exact ⟨fun ⟨η, hη⟩ ↦ ⟨η, fun e heS ↦ hη ⟨e, heS⟩⟩, fun ⟨η, hη⟩ ↦ ⟨η, fun ⟨e, heS⟩ ↦ hη e heS⟩⟩

/-- A connected component `C` of `Γ.toGraph.restrict F` is `ψ`-balanced if its induced darts
`{e ∈ Γ.edgePreimageDarts F | Γ.src e ∈ V(C.1)}` form a `ψ`-balanced set. -/
def IsBalancedComponent {G : Type w} [Monoid G] (ψ : Γ.E → G) (F : Set Γ.Edge)
    (C : (Γ.toGraph.restrict F).ConnectedComponent) : Prop :=
  Γ.IsBalancedOn ψ {e ∈ Γ.edgePreimageDarts F | Γ.src e ∈ V(C.val)}

/-- Definitional unfolding of `TauCeti.SerreGraph.IsBalancedComponent`. -/
theorem isBalancedComponent_def {G : Type w} [Monoid G] (ψ : Γ.E → G) (F : Set Γ.Edge)
    (C : (Γ.toGraph.restrict F).ConnectedComponent) :
    Γ.IsBalancedComponent ψ F C =
      Γ.IsBalancedOn ψ {e ∈ Γ.edgePreimageDarts F | Γ.src e ∈ V(C.val)} := rfl

/-- Logical characterization of `TauCeti.SerreGraph.IsBalancedComponent`. -/
@[grind =]
theorem isBalancedComponent_iff {G : Type w} [Monoid G] (ψ : Γ.E → G) (F : Set Γ.Edge)
    (C : (Γ.toGraph.restrict F).ConnectedComponent) :
    Γ.IsBalancedComponent ψ F C ↔
      Γ.IsBalancedOn ψ {e ∈ Γ.edgePreimageDarts F | Γ.src e ∈ V(C.val)} := Iff.rfl

/-- Vertex-potential switching preserves whether a connected component is balanced. -/
@[simp, grind =]
theorem isBalancedComponent_switchGain_iff {G : Type w} [Group G] (ψ : Γ.E → G) (η : Γ.V → G)
    (F : Set Γ.Edge) (C : (Γ.toGraph.restrict F).ConnectedComponent) :
    Γ.IsBalancedComponent (Γ.switchGain ψ η) F C ↔ Γ.IsBalancedComponent ψ F C :=
  Γ.isBalancedOn_switchGain_iff ψ η _

/-- The preimage dart set `Γ.edgePreimageDarts E(C.1)` of the edge set of a connected component `C`
of `Γ.toGraph.restrict F` coincides with the induced darts `{e ∈ F̃ | Γ.src e ∈ V(C.1)}`. -/
theorem edgePreimageDarts_edgeSet_component {F : Set Γ.Edge}
    (C : (Γ.toGraph.restrict F).ConnectedComponent) :
    Γ.edgePreimageDarts E(C.val) = {e ∈ Γ.edgePreimageDarts F | Γ.src e ∈ V(C.val)} := by
  ext e; simp only [mem_edgePreimageDarts_iff, mem_ofPred_eq]
  refine ⟨fun heC ↦ ?_, fun ⟨heF, hsC⟩ ↦ ?_⟩
  · obtain ⟨x, y, hxy⟩ := C.val.exists_isLink_of_mem_edgeSet heC
    have hxyR := hxy.mono C.property.le
    exact ⟨hxyR.1, ((Γ.toGraph_isLink_edge_src_tgt e).inc_left.eq_or_eq_of_isLink hxyR.2).elim
      (· ▸ hxy.left_mem) (· ▸ hxy.right_mem)⟩
  · have hlinkR : (Γ.toGraph.restrict F).IsLink (Γ.edge e) (Γ.src e) (Γ.tgt e) :=
      ⟨heF, Γ.toGraph_isLink_edge_src_tgt e⟩
    exact (C.property.isInducedSubgraph.isLink_of_mem_mem hlinkR hsC
      (C.property.isClosedSubgraph.mem_vertexSet_of_reachable hsC hlinkR.reachable)).edge_mem

/-- For any connected component `C` of `Γ.toGraph.restrict F` with at least one edge, the incident
vertex span `Γ.toGraph.edgeVertexSpan E(C.1)` equals `V(C.1)`. -/
theorem edgeVertexSpan_edgeSet_component {F : Set Γ.Edge}
    (C : (Γ.toGraph.restrict F).ConnectedComponent) (hne : E(C.val).Nonempty) :
    Γ.toGraph.edgeVertexSpan E(C.val) = V(C.val) := by
  ext v; rw [Graph.mem_edgeVertexSpan_iff_exists_inc]
  refine ⟨fun ⟨q, hqC, hinc⟩ ↦ ?_, fun hvC ↦ ?_⟩
  · obtain ⟨x, y, hxy⟩ := C.val.exists_isLink_of_mem_edgeSet hqC
    exact (hinc.eq_or_eq_of_isLink (hxy.mono C.property.le).2).elim
      (· ▸ hxy.left_mem) (· ▸ hxy.right_mem)
  · obtain ⟨q₀, hq₀C⟩ := hne
    obtain ⟨u₀, _, hu₀w₀⟩ := C.val.exists_isLink_of_mem_edgeSet hq₀C
    by_cases hvu : v = u₀
    · exact hvu ▸ ⟨q₀, hq₀C, (hu₀w₀.mono C.property.le).2.inc_left⟩
    · obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (C.property.connected.reachable hvC hu₀w₀.left_mem)
      cases p with
      | nil => exact (hvu rfl).elim
      | @cons _ _ _ q hq _ => exact ⟨q, hq.edge_mem, (hq.mono C.property.le).2.inc_left⟩

variable {Γ} in
/-- **Component Potential Characterization**: for any gain assignment `ψ` on `Γ` and connected
component `C` of `Γ.toGraph.restrict F`, `C` is `ψ`-balanced if and only if there exists a vertex
potential `η : Γ.V → G` factoring `ψ e = η (Γ.src e) * (η (Γ.tgt e))⁻¹` on all darts `e ∈ F̃` with
`Γ.src e ∈ V(C.1)`. -/
theorem isBalancedComponent_iff_exists_potential {G : Type w} [Group G] {ψ : Γ.E → G}
    (hψ : Γ.IsGainAssignment ψ) {F : Set Γ.Edge}
    (C : (Γ.toGraph.restrict F).ConnectedComponent) :
    Γ.IsBalancedComponent ψ F C ↔
      ∃ η : Γ.V → G, ∀ e ∈ Γ.edgePreimageDarts F, Γ.src e ∈ V(C.val) →
        ψ e = η (Γ.src e) * (η (Γ.tgt e))⁻¹ := by
  have hSrev : ∀ e ∈ {e ∈ Γ.edgePreimageDarts F | Γ.src e ∈ V(C.val)},
      Γ.rev e ∈ {e ∈ Γ.edgePreimageDarts F | Γ.src e ∈ V(C.val)} := fun e ⟨heF, hs⟩ ↦
    ⟨Γ.rev_mem_edgePreimageDarts heF,
      Γ.src_rev e ▸ (Γ.src_mem_iff_tgt_mem_of_mem_edgePreimageDarts C heF).mp hs⟩
  rw [isBalancedComponent_iff, hψ.isBalancedOn_iff_exists_potential hSrev]
  exact ⟨fun ⟨η, hη⟩ ↦ ⟨η, fun e heF hs ↦ hη e ⟨heF, hs⟩⟩,
    fun ⟨η, hη⟩ ↦ ⟨η, fun e ⟨heF, hs⟩ ↦ hη e heF hs⟩⟩

/-- **Uniqueness of Component Potentials**: on any connected component `C` of
`Γ.toGraph.restrict F`, any two potentials `η₁, η₂ : Γ.V → G` factoring `ψ` on the induced darts of
`C` differ on `V(C.1)` by right multiplication by a single group element `g₀ : G`. -/
theorem exists_eq_mul_const_of_component_potential {G : Type w} [Group G] {ψ : Γ.E → G}
    {F : Set Γ.Edge} (C : (Γ.toGraph.restrict F).ConnectedComponent) {η₁ η₂ : Γ.V → G}
    (h₁ : ∀ e ∈ Γ.edgePreimageDarts F, Γ.src e ∈ V(C.val) →
      ψ e = η₁ (Γ.src e) * (η₁ (Γ.tgt e))⁻¹)
    (h₂ : ∀ e ∈ Γ.edgePreimageDarts F, Γ.src e ∈ V(C.val) →
      ψ e = η₂ (Γ.src e) * (η₂ (Γ.tgt e))⁻¹) :
    ∃ g₀ : G, ∀ v ∈ V(C.val), η₂ v = η₁ v * g₀ := by
  obtain ⟨u₀, hu₀⟩ := C.property.nonempty
  refine ⟨(η₁ u₀)⁻¹ * η₂ u₀, fun v hv ↦ ?_⟩
  obtain ⟨p⟩ := (Γ.toGraph_restrict_reachable_iff F u₀ v).mp
    ((C.property.connected.reachable hu₀ hv).mono C.property.le)
  have hstep : ∀ {a b : Γ.V} (q : (Γ.restrictEdges F).Path a b),
      a ∈ V(C.val) → (η₁ a)⁻¹ * η₂ a = (η₁ b)⁻¹ * η₂ b := by
    intro a b q; induction q with
    | nil => exact fun _ ↦ rfl
    | @cons b _ q' e ih =>
      intro ha
      have hb := C.property.isClosedSubgraph.mem_vertexSet_of_reachable ha
        ((Γ.toGraph_restrict_reachable_iff F a b).mpr ⟨q'⟩)
      rw [ih ha]; rcases e with ⟨⟨d, hdF⟩, rfl, rfl⟩
      have heq := (h₁ d hdF hb).symm.trans (h₂ d hdF hb)
      calc
        (η₁ (Γ.src d))⁻¹ * η₂ (Γ.src d)
          = (η₁ (Γ.src d))⁻¹ * (η₂ (Γ.src d) * (η₂ (Γ.tgt d))⁻¹) * η₂ (Γ.tgt d) := by group
        _ = (η₁ (Γ.src d))⁻¹ * (η₁ (Γ.src d) * (η₁ (Γ.tgt d))⁻¹) * η₂ (Γ.tgt d) := by rw [← heq]
        _ = (η₁ (Γ.tgt d))⁻¹ * η₂ (Γ.tgt d) := by group
  rw [show η₂ v = η₁ v * ((η₁ v)⁻¹ * η₂ v) by group, ← hstep p hu₀]

variable {Γ} in
/-- Every forest geometric-edge subset `F : Set Γ.Edge` on a finite-vertex Serre graph `Γ` has a
`ψ`-balanced preimage dart set `Γ.edgePreimageDarts F` under any gain assignment `ψ`. -/
theorem isBalancedOn_edgePreimageDarts_of_isForest [Finite Γ.V] {G : Type w} [Group G]
    {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ) {F : Set Γ.Edge}
    (hfor : (Γ.toGraph.restrict F).IsForest) :
    Γ.IsBalancedOn ψ (Γ.edgePreimageDarts F) := by
  classical
  have hFfin : F.Finite := by
    have : Finite V(Γ.toGraph.restrict F) := by
      rw [Graph.vertexSet_restrict, vertexSet_toGraph]; infer_instance
    simpa using hfor.finite_edgeSet
  have hmain : ∀ K : Set Γ.Edge, K.Finite → (Γ.toGraph.restrict K).IsForest →
      Γ.IsBalancedOn ψ (Γ.edgePreimageDarts K) := by
    intro K hKfin; induction K, hKfin using Set.Finite.induction_on with
    | empty => intro _; rw [edgePreimageDarts_empty]; exact Γ.isBalancedOn_empty ψ
    | @insert q s hqs _ ih =>
      intro hfor_ins
      obtain ⟨η, hη⟩ := (hψ.isBalancedOn_iff_exists_potential
        (fun _ he ↦ Γ.rev_mem_edgePreimageDarts he)).mp
        (ih (hfor_ins.anti (Γ.toGraph.restrict_mono_right (subset_insert q s))))
      obtain ⟨e₀, rfl⟩ := Γ.edge_surjective q
      have hnr := (hfor_ins.isBridge (e := Γ.edge e₀) (by simp)).not_reachable_deleteEdges
        ⟨mem_insert _ _, Γ.toGraph_isLink_edge_src_tgt e₀⟩
      have hdel : (Γ.toGraph.restrict (insert (Γ.edge e₀) s)).deleteEdges {Γ.edge e₀} =
          Γ.toGraph.restrict s := Graph.ext (by simp) fun e x y ↦
        ⟨fun ⟨⟨he, hxy⟩, hne⟩ ↦ ⟨(mem_insert_iff.mp he).resolve_left hne, hxy⟩,
          fun ⟨hes, hxy⟩ ↦ ⟨⟨Or.inr hes, hxy⟩, fun hEq ↦ hqs (mem_singleton_iff.mp hEq ▸ hes)⟩⟩
      rw [hdel] at hnr
      let Cs := (Γ.toGraph.restrict s).connectedComponentOf (Γ.src e₀) (by simp)
      let c₀ : G := (η (Γ.tgt e₀))⁻¹ * (ψ e₀)⁻¹ * η (Γ.src e₀)
      let η' : Γ.V → G := fun v ↦ if v ∈ V(Cs.val) then η v else η v * c₀
      have hsCs : Γ.src e₀ ∈ V(Cs.val) := Graph.mem_vertexSet_connectedComponentOf_self (by simp)
      have htCs : Γ.tgt e₀ ∉ V(Cs.val) := fun ht ↦
        hnr ((Graph.mem_vertexSet_connectedComponentOf_iff (by simp)).mp ht)
      have h0 : ψ e₀ = η' (Γ.src e₀) * (η' (Γ.tgt e₀))⁻¹ := by
        simp only [η', hsCs, htCs, ↓reduceIte, c₀]; group
      refine (hψ.isBalancedOn_iff_exists_potential
        (fun _ he ↦ Γ.rev_mem_edgePreimageDarts he)).mpr ⟨η', fun d hd ↦ ?_⟩
      rcases (show Γ.edge d = Γ.edge e₀ ∨ d ∈ Γ.edgePreimageDarts s from hd) with hd0 | hds
      · rcases (Γ.edge_eq_iff d e₀).mp hd0 with rfl | rfl
        · exact h0
        · rw [hψ e₀, Γ.src_rev, Γ.tgt_rev, h0]; group
      · by_cases hs : Γ.src d ∈ V(Cs.val)
        · have ht := (Γ.src_mem_iff_tgt_mem_of_mem_edgePreimageDarts Cs hds).mp hs
          simp only [η', hs, ht, ↓reduceIte]; exact hη d hds
        · have ht : Γ.tgt d ∉ V(Cs.val) := fun ht' ↦
            hs ((Γ.src_mem_iff_tgt_mem_of_mem_edgePreimageDarts Cs hds).mpr ht')
          simp only [η', hs, ht, ↓reduceIte, hη d hds]; group
  exact hmain F hFfin hfor

variable {Γ} in
/-- Every forest connected component `C` of `Γ.toGraph.restrict F` on a finite-vertex Serre graph
is `ψ`-balanced. -/
theorem isBalancedComponent_of_isForest [Finite Γ.V] {G : Type w} [Group G]
    {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ) {F : Set Γ.Edge}
    (C : (Γ.toGraph.restrict F).ConnectedComponent) (hfor : C.val.IsForest) :
    Γ.IsBalancedComponent ψ F C := by
  rw [isBalancedComponent_iff, ← Γ.edgePreimageDarts_edgeSet_component C]
  refine isBalancedOn_edgePreimageDarts_of_isForest hψ (Graph.isForest_def.mpr fun u p hp ↦ ?_)
  have hle : C.val ≤ Γ.toGraph.restrict E(C.val) :=
    ⟨by simp, fun _ _ _ hxy ↦ ⟨hxy.edge_mem, (hxy.mono C.property.le).2⟩⟩
  have hpE : ∀ q, q ∈ p.edges → q ∈ E(C.val) := fun q hq ↦ (p.edges_subset_edgeSet hq).2
  exact Graph.isForest_def.mp hfor (p.transfer hle hpE)
    ((Graph.Walk.isCycle_transfer hle p hpE).mpr hp)

end ComponentPotentials

end TauCeti.SerreGraph
