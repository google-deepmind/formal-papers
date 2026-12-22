/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.TightMultigraph
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.Multigraph

import Mathlib.Tactic.Group

/-!
# Labelled Multigraphs, Vertex-Deletion Edge-Addition, Split-Tightness, and Forcing Counts

This module develops oriented labelled multigraphs without gain-distinctness constraints
(`Graph.LabelledGraph`), single-vertex deletion with single-edge addition
(`Graph.deleteVertexAddEdge`, `Graph.Orientation.deleteVertexAddEdge`), outward-oriented
edge gains (`Graph.GainGraph.outwardGain`, `Graph.GainGraph.otherEnd`,
`Graph.GainGraph.reorientOutward`), split-tightness (`Graph.GainGraph.IsSplitTight`),
single-vertex bouquet classification, and reduction counting / split-tightness forcing lemmas.

## Main declarations

* `Graph.LabelledGraph`, `Graph.GainGraph.toLabelledGraph`,
  `Graph.LabelledGraph.restrictSubgraph`, `Graph.LabelledGraph.IsHomBalanced`,
  `Graph.LabelledGraph.IsBalanced`, `Graph.LabelledGraph.IsSplitTight`,
  `Graph.LabelledGraph.toGainGraph`, `Graph.LabelledGraph.toGainGraphOfIsSplitTight`:
  oriented labelled multigraphs and upgrade from `(2, 1)`- / balanced `(2, 3)`-sparsity to a
  validated `Graph.GainGraph`.
* `Graph.deleteVertexAddEdge`, `Graph.Orientation.deleteVertexAddEdge`: single-vertex deletion
  with a new candidate edge and its compatible orientation, with full subgraph dichotomy API.
* `Graph.GainGraph.outwardGain`, `Graph.GainGraph.otherEnd`, `Graph.GainGraph.reorient`,
  `Graph.GainGraph.reorientOutward`, `Graph.GainGraph.reorientOutwardIso`,
  `Graph.GainGraph.deleteVertex`, `Graph.GainGraph.deleteEdge`,
  `Graph.GainGraph.Iso.deleteVertexIso`, `Graph.GainGraph.Iso.deleteEdgeIso`,
  `Graph.GainGraph.Iso.otherEnd_eq`, `Graph.GainGraph.Iso.outwardGain_eq`: local vertex-star
  outward normalization and deletion primitives.
* `Graph.GainGraph.IsSplitTight`, `Graph.GainGraph.Iso.isSplitTight_iff`,
  `Graph.GainGraph.IsSplitTight.bouquet_iff`: `(2, 1)`-tight, `χ`-balanced `(2, 2)`-sparse,
  and balanced `(2, 3)`-sparse gain multigraphs and their `1`-vertex bouquet classification.
* `Graph.GainGraph.IsSplitTight.connected`, `Graph.GainGraph.IsSplitTight.two_le_degree`,
  `Graph.GainGraph.IsSplitTight.exists_degree_two_or_three`,
  `Graph.GainGraph.IsSplitTight.isSplitTight_deleteVertex_of_degree_two`,
  `Graph.GainGraph.IsSplitTight.isSplitTight_deleteVertex_of_degree_three_loop`,
  `Graph.GainGraph.IsSplitTight.ncard_edgeSet_deleteVertexAddEdge_add_eq_of_degree_three_loopless`:
  split-tightness forcing and reduction counting lemmas.
* `Graph.GainGraph.isSplitTight_orderTwoLoopExample`,
  `Graph.GainGraph.trivialChiLoopExample`,
  `Graph.GainGraph.not_isSplitTight_trivialChiLoopExample`: concrete positive and sharpness
  witnesses on `ℤˣ` and `ℤˣ × ℤˣ`.

## References

* Jack Esson, Eleftherios Kastis, Bernd Schulze, *Orientation-Reversing Crystallographic
  Rigidity*, arXiv:2502.14392 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped Graph

universe u v w u' v'

namespace Graph

/-! ### Oriented Labelled Multigraphs and Upgrade to `GainGraph` -/

/-- An oriented `Γ`-labelled multigraph consisting of a multigraph `graph : Graph α β`, an edge
orientation `orient : graph.Orientation`, and an edge label map `gain : E(graph) → Γ`, without
loop-gain or parallel-edge distinctness constraints. -/
structure LabelledGraph (α : Type u) (β : Type v) (Γ : Type w) where
  /-- The underlying multigraph. -/
  graph : Graph α β
  /-- The reference orientation of the underlying multigraph. -/
  orient : graph.Orientation
  /-- The label assigned to each oriented edge. -/
  gain : E(graph) → Γ

namespace LabelledGraph

section Core

variable {α : Type u} {β : Type v} {Γ : Type w}

/-- Extensionality for `Graph.LabelledGraph`. -/
@[ext] theorem ext {L₁ L₂ : LabelledGraph α β Γ}
    (hG : L₁.graph = L₂.graph) (hO : HEq L₁.orient L₂.orient) (hψ : HEq L₁.gain L₂.gain) :
    L₁ = L₂ := by cases L₁; cases L₂; cases hG; cases hO; cases hψ; rfl

/-- Extensionality for labelled multigraphs sharing the same underlying graph and orientation. -/
theorem ext_of_same_graph_orient {L₁ L₂ : LabelledGraph α β Γ}
    (hG : L₁.graph = L₂.graph) (hO : HEq L₁.orient L₂.orient)
    (hψ : ∀ (e : β) (h₁ : e ∈ E(L₁.graph)) (h₂ : e ∈ E(L₂.graph)),
      L₁.gain ⟨e, h₁⟩ = L₂.gain ⟨e, h₂⟩) : L₁ = L₂ := by
  cases L₁ with | mk G₁ o₁ g₁ => cases L₂ with | mk G₂ o₂ g₂ =>
    dsimp at hG hO hψ; subst hG; cases hO
    have hfun : g₁ = g₂ := funext fun ⟨e, he⟩ ↦ hψ e he he
    subst hfun; rfl

/-- Restrict a labelled multigraph `L` to a subgraph `H ≤ L.graph`. -/
def restrictSubgraph (L : LabelledGraph α β Γ) {H : Graph α β} (hHG : H ≤ L.graph) :
    LabelledGraph α β Γ where
  graph := H; orient := L.orient.restrict hHG; gain e := L.gain (Set.inclusion hHG.edgeSet_mono e)

/-- Definitional unfolding of `Graph.LabelledGraph.restrictSubgraph`. -/
theorem restrictSubgraph_def (L : LabelledGraph α β Γ) {H : Graph α β} (hHG : H ≤ L.graph) :
    L.restrictSubgraph hHG =
      ⟨H, L.orient.restrict hHG, fun e ↦ L.gain (Set.inclusion hHG.edgeSet_mono e)⟩ := rfl

@[simp, grind =] theorem restrictSubgraph_graph (L : LabelledGraph α β Γ) {H : Graph α β}
    (hHG : H ≤ L.graph) : (L.restrictSubgraph hHG).graph = H := rfl

@[simp, grind =] theorem restrictSubgraph_orient (L : LabelledGraph α β Γ) {H : Graph α β}
    (hHG : H ≤ L.graph) : (L.restrictSubgraph hHG).orient = L.orient.restrict hHG := rfl

@[simp, grind =] theorem restrictSubgraph_gain (L : LabelledGraph α β Γ) {H : Graph α β}
    (hHG : H ≤ L.graph) (e : E((L.restrictSubgraph hHG).graph)) :
    (L.restrictSubgraph hHG).gain e = L.gain ⟨e.val, hHG.edgeSet_mono e.property⟩ := rfl

theorem coe_restrictSubgraph_tail (L : LabelledGraph α β Γ) {H : Graph α β}
    (hHG : H ≤ L.graph) (e : E((L.restrictSubgraph hHG).graph)) :
    ((L.restrictSubgraph hHG).orient.tail e : α) =
      (L.orient.tail ⟨e.val, hHG.edgeSet_mono e.property⟩).val :=
  L.orient.coe_restrict_tail hHG e

theorem coe_restrictSubgraph_head (L : LabelledGraph α β Γ) {H : Graph α β}
    (hHG : H ≤ L.graph) (e : E((L.restrictSubgraph hHG).graph)) :
    ((L.restrictSubgraph hHG).orient.head e : α) =
      (L.orient.head ⟨e.val, hHG.edgeSet_mono e.property⟩).val :=
  L.orient.coe_restrict_head hHG e

@[simp, grind =] theorem restrictSubgraph_rfl (L : LabelledGraph α β Γ) :
    L.restrictSubgraph le_rfl = L :=
  ext_of_same_graph_orient rfl (heq_of_eq L.orient.restrict_rfl) fun _ _ _ ↦ rfl

@[simp, grind =] theorem restrictSubgraph_restrictSubgraph (L : LabelledGraph α β Γ)
    {H K : Graph α β} (hKG : K ≤ L.graph) (hHK : H ≤ K) :
    (L.restrictSubgraph hKG).restrictSubgraph hHK = L.restrictSubgraph (hHK.trans hKG) :=
  ext_of_same_graph_orient rfl (heq_of_eq (L.orient.restrict_restrict hKG hHK)) fun _ _ _ ↦ rfl

/-- The `TauCeti.SerreGraph` associated to a labelled multigraph `L`. -/
@[instance_reducible] def toSerreGraph (L : LabelledGraph α β Γ) : TauCeti.SerreGraph.{u, v} where
  V := V(L.graph); E := E(L.graph) × Bool
  src d := if d.2 then L.orient.tail d.1 else L.orient.head d.1
  rev d := (d.1, !d.2)
  rev_rev := by rintro ⟨_, b⟩; cases b <;> rfl
  rev_ne := by rintro ⟨_, b⟩; cases b <;> simp

@[simp, grind =] theorem toSerreGraph_rev (L : LabelledGraph α β Γ) (d : E(L.graph) × Bool) :
    L.toSerreGraph.rev d = (d.1, !d.2) := rfl

@[simp, grind =] theorem toSerreGraph_src_true (L : LabelledGraph α β Γ) (e : E(L.graph)) :
    L.toSerreGraph.src (e, true) = L.orient.tail e := rfl

@[simp, grind =] theorem toSerreGraph_src_false (L : LabelledGraph α β Γ) (e : E(L.graph)) :
    L.toSerreGraph.src (e, false) = L.orient.head e := rfl

@[simp, grind =] theorem toSerreGraph_tgt_true (L : LabelledGraph α β Γ) (e : E(L.graph)) :
    L.toSerreGraph.tgt (e, true) = L.orient.head e := rfl

@[simp, grind =] theorem toSerreGraph_tgt_false (L : LabelledGraph α β Γ) (e : E(L.graph)) :
    L.toSerreGraph.tgt (e, false) = L.orient.tail e := rfl

end Core

section GroupBalance

variable {α : Type u} {β : Type v} {Γ : Type w} [Group Γ]

/-- The dart-level gain assignment on `L.toSerreGraph`. -/
def dartGain (L : LabelledGraph α β Γ) : L.toSerreGraph.E → Γ :=
  fun d ↦ if d.2 then L.gain d.1 else (L.gain d.1)⁻¹

@[simp, grind =] theorem dartGain_true (L : LabelledGraph α β Γ) (e : E(L.graph)) :
    L.dartGain (e, true) = L.gain e := rfl

@[simp, grind =] theorem dartGain_false (L : LabelledGraph α β Γ) (e : E(L.graph)) :
    L.dartGain (e, false) = (L.gain e)⁻¹ := rfl

/-- The dart gain `L.dartGain` is a `TauCeti.SerreGraph.IsGainAssignment`. -/
theorem isGainAssignment_dartGain (L : LabelledGraph α β Γ) :
    L.toSerreGraph.IsGainAssignment L.dartGain := by intro ⟨e, b⟩; cases b <;> simp

/-- Multiplicative gain of a directed path `p` in `L.toSerreGraph`. -/
def walkGain (L : LabelledGraph α β Γ) {u v : V(L.graph)} (p : L.toSerreGraph.Path u v) : Γ :=
  L.toSerreGraph.pathGain L.dartGain p

/-- The gain space of `L` at `v : V(L.graph)`. -/
def gainSpace (L : LabelledGraph α β Γ) (v : V(L.graph)) : Subgroup Γ where
  carrier := {g : Γ | ∃ c : L.toSerreGraph.Path v v, L.walkGain c = g}
  one_mem' := ⟨Quiver.Path.nil, L.toSerreGraph.pathGain_nil L.dartGain v⟩
  mul_mem' := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁.comp c₂, L.toSerreGraph.pathGain_comp _ c₁ c₂⟩
  inv_mem' := by
    rintro _ ⟨c, rfl⟩; exact ⟨c.reverse, L.isGainAssignment_dartGain.pathGain_reverse c⟩

@[simp, grind =] theorem mem_gainSpace_iff (L : LabelledGraph α β Γ) (v : V(L.graph)) (g : Γ) :
    g ∈ L.gainSpace v ↔ ∃ c : L.toSerreGraph.Path v v, L.walkGain c = g := Iff.rfl

/-- A labelled multigraph `L` is `f`-balanced relative to `f : Γ →* Δ` if every gain space of
`L` lies in `f.ker`. -/
def IsHomBalanced (L : LabelledGraph α β Γ) {Δ : Type*} [Group Δ] (f : Γ →* Δ) : Prop :=
  ∀ v : V(L.graph), L.gainSpace v ≤ f.ker

/-- Definitional unfolding of `Graph.LabelledGraph.IsHomBalanced`. -/
theorem isHomBalanced_def (L : LabelledGraph α β Γ) {Δ : Type*} [Group Δ] (f : Γ →* Δ) :
    L.IsHomBalanced f = ∀ v : V(L.graph), L.gainSpace v ≤ f.ker := rfl

/-- Homomorphism-balance of `L` is equivalent to every closed path in `L.toSerreGraph` having
gain in `f.ker`. -/
theorem isHomBalanced_iff_forall_closed_path (L : LabelledGraph α β Γ)
    {Δ : Type*} [Group Δ] (f : Γ →* Δ) :
    L.IsHomBalanced f ↔
      ∀ (v : V(L.graph)) (c : L.toSerreGraph.Path v v), f (L.walkGain c) = 1 :=
  ⟨fun h v c ↦ MonoidHom.mem_ker.mp (h v ⟨c, rfl⟩),
    fun h v _ ⟨c, hc⟩ ↦ hc ▸ MonoidHom.mem_ker.mpr (h v c)⟩

/-- Homomorphism-balance of `L` is equivalent to the existence of a vertex potential factoring
`f ∘ L.gain`. -/
theorem isHomBalanced_iff_exists_potential (L : LabelledGraph α β Γ) {Δ : Type*} [Group Δ]
    (f : Γ →* Δ) :
    L.IsHomBalanced f ↔ ∃ η : V(L.graph) → Δ,
      ∀ e : E(L.graph), f (L.gain e) = η (L.orient.tail e) * (η (L.orient.head e))⁻¹ := by
  have hserre : L.IsHomBalanced f ↔ L.toSerreGraph.IsBalanced (f ∘ L.dartGain) := by
    rw [isHomBalanced_iff_forall_closed_path, TauCeti.SerreGraph.isBalanced_iff_forall_closed_path]
    constructor <;> intro h v c <;> simpa only [walkGain, L.toSerreGraph.map_pathGain f] using h v c
  rw [hserre, (L.isGainAssignment_dartGain.comp_monoidHom f).isBalanced_iff_exists_potential]
  refine ⟨fun ⟨η, hη⟩ ↦ ⟨η, fun e ↦ hη (e, true)⟩, fun ⟨η, hη⟩ ↦ ⟨η, fun ⟨e, b⟩ ↦ ?_⟩⟩
  cases b
  · simp only [Function.comp_apply, dartGain_false, map_inv, toSerreGraph_src_false,
      toSerreGraph_tgt_false, hη e]; group
  · exact hη e

/-- A labelled multigraph `L` is balanced if every gain space of `L` is trivial. -/
def IsBalanced (L : LabelledGraph α β Γ) : Prop := ∀ v : V(L.graph), L.gainSpace v = ⊥

/-- Definitional unfolding of `Graph.LabelledGraph.IsBalanced`. -/
theorem isBalanced_def (L : LabelledGraph α β Γ) :
    L.IsBalanced = ∀ v : V(L.graph), L.gainSpace v = ⊥ := rfl

/-- Balance of `L` is equivalent to `L.IsHomBalanced (MonoidHom.id Γ)`. -/
theorem isBalanced_iff_isHomBalanced_id (L : LabelledGraph α β Γ) :
    L.IsBalanced ↔ L.IsHomBalanced (MonoidHom.id Γ) :=
  ⟨fun h v ↦ (h v).symm ▸ bot_le, fun h v ↦ eq_bot_iff.mpr (by simpa [MonoidHom.ker_id] using h v)⟩

/-- Balance of `L` is equivalent to the existence of a vertex potential factoring `L.gain`. -/
theorem isBalanced_iff_exists_potential (L : LabelledGraph α β Γ) :
    L.IsBalanced ↔ ∃ η : V(L.graph) → Γ,
      ∀ e : E(L.graph), L.gain e = η (L.orient.tail e) * (η (L.orient.head e))⁻¹ := by
  simpa using L.isBalanced_iff_isHomBalanced_id.trans (L.isHomBalanced_iff_exists_potential (.id Γ))

/-- Split-tightness of a labelled multigraph `L` relative to `χ : Γ →* ℤˣ`: `L.graph` is
`(2, 1)`-tight, every `χ`-balanced subgraph is `(2, 2)`-sparse, and every balanced subgraph is
`(2, 3)`-sparse. -/
def IsSplitTight (χ : Γ →* ℤˣ) (L : LabelledGraph α β Γ) : Prop :=
  L.graph.IsKLTight 2 1 ∧
    (∀ ⦃H : Graph α β⦄ (hHL : H ≤ L.graph), (L.restrictSubgraph hHL).IsHomBalanced χ →
      H.IsKLSparse 2 2) ∧
    (∀ ⦃H : Graph α β⦄ (hHL : H ≤ L.graph), (L.restrictSubgraph hHL).IsBalanced →
      H.IsKLSparse 2 3)

/-- Definitional unfolding of `Graph.LabelledGraph.IsSplitTight`. -/
theorem isSplitTight_def (χ : Γ →* ℤˣ) (L : LabelledGraph α β Γ) :
    L.IsSplitTight χ = (L.graph.IsKLTight 2 1 ∧
      (∀ ⦃H : Graph α β⦄ (hHL : H ≤ L.graph), (L.restrictSubgraph hHL).IsHomBalanced χ →
        H.IsKLSparse 2 2) ∧
      (∀ ⦃H : Graph α β⦄ (hHL : H ≤ L.graph), (L.restrictSubgraph hHL).IsBalanced →
        H.IsKLSparse 2 3)) := rfl

/-- Equivalence characterization of `Graph.LabelledGraph.IsSplitTight`. -/
theorem isSplitTight_iff (χ : Γ →* ℤˣ) (L : LabelledGraph α β Γ) :
    L.IsSplitTight χ ↔ L.graph.IsKLTight 2 1 ∧
      (∀ ⦃H : Graph α β⦄ (hHL : H ≤ L.graph), (L.restrictSubgraph hHL).IsHomBalanced χ →
        H.IsKLSparse 2 2) ∧
      (∀ ⦃H : Graph α β⦄ (hHL : H ≤ L.graph), (L.restrictSubgraph hHL).IsBalanced →
        H.IsKLSparse 2 3) := Iff.rfl

omit [Group Γ] in
private lemma not_two_loops_of_isKLSparse_two_one {L : LabelledGraph α β Γ}
    (h21 : L.graph.IsKLSparse 2 1) {e₁ e₂ : E(L.graph)} (hne : e₁ ≠ e₂)
    (ht : L.orient.tail e₁ = L.orient.tail e₂) (hh : L.orient.head e₁ = L.orient.head e₂)
    (hl : L.orient.tail e₁ = L.orient.head e₁) : False := by
  let H : Graph α β := Graph.bouquet (L.orient.tail e₁).val {e₁.val, e₂.val}
  have hHL : H ≤ L.graph :=
    { vertexSet_mono := by
        rw [vertexSet_bouquet, singleton_subset_iff]; exact (L.orient.tail e₁).property
      isLink_mono := fun _ _ _ hf ↦ by
        rw [bouquet_isLink, mem_insert_iff, mem_singleton_iff] at hf
        rcases hf with ⟨rfl | rfl, rfl, rfl⟩
        · have hlink := L.orient.isLink e₁; rwa [← hl] at hlink
        · have hlink := L.orient.isLink e₂
          rw [congrArg Subtype.val ht.symm, (congrArg Subtype.val hh.symm).trans
            (congrArg Subtype.val hl.symm)] at hlink; exact hlink }
  have hle := (h21.mono_le hHL).ncard_edgeSet_add_le_of_nonempty ⟨e₁.val, by simp [H]⟩
  have hV : V(H).ncard = 1 := by simp [H]
  have hE : E(H).ncard = 2 := by
    change ({e₁.val, e₂.val} : Set β).ncard = 2; exact ncard_pair (Subtype.coe_ne_coe.mpr hne)
  omega

private lemma not_balanced_banana_two {L : LabelledGraph α β Γ}
    (hbal : ∀ ⦃H : Graph α β⦄ (hHL : H ≤ L.graph),
      (L.restrictSubgraph hHL).IsBalanced → H.IsKLSparse 2 3)
    {e₁ e₂ : E(L.graph)} (hne : e₁ ≠ e₂) (hnl : L.orient.tail e₁ ≠ L.orient.head e₁)
    (hlink₂ : L.graph.IsLink e₂.val (L.orient.tail e₁).val (L.orient.head e₁).val)
    (hcase : (L.orient.tail e₂ = L.orient.tail e₁ ∧ L.orient.head e₂ = L.orient.head e₁ ∧
        L.gain e₂ = L.gain e₁) ∨ (L.orient.tail e₂ = L.orient.head e₁ ∧
        L.orient.head e₂ = L.orient.tail e₁ ∧ L.gain e₂ = (L.gain e₁)⁻¹)) : False := by
  classical
  let x := (L.orient.tail e₁).val; let y := (L.orient.head e₁).val
  have hxy : x ≠ y := fun h ↦ hnl (Subtype.ext h)
  let H : Graph α β := Graph.banana x y {e₁.val, e₂.val}
  have hHL : H ≤ L.graph :=
    { vertexSet_mono := by
        rw [vertexSet_banana, pair_subset_iff]
        exact ⟨(L.orient.tail e₁).property, (L.orient.head e₁).property⟩
      isLink_mono := fun _ _ _ hf ↦ by
        rw [banana_isLink, mem_insert_iff, mem_singleton_iff] at hf
        rcases hf with ⟨rfl | rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        exacts [L.orient.isLink e₁, (L.orient.isLink e₁).symm, hlink₂, hlink₂.symm] }
  have hHbal : (L.restrictSubgraph hHL).IsBalanced := by
    rw [isBalanced_iff_exists_potential]
    refine ⟨fun v ↦ if v.val = x then L.gain e₁ else 1, fun f ↦ ?_⟩
    have hstep : ∀ (g : E(L.graph)) (_ : (⟨f.val, hHL.edgeSet_mono f.property⟩ : E(L.graph)) = g)
        (a b : V(L.graph)), L.orient.tail g = a → L.orient.head g = b →
        ((a = L.orient.tail e₁ ∧ b = L.orient.head e₁ ∧ L.gain g = L.gain e₁) ∨
         (a = L.orient.head e₁ ∧ b = L.orient.tail e₁ ∧ L.gain g = (L.gain e₁)⁻¹)) →
        (L.restrictSubgraph hHL).gain f =
          (if ((L.restrictSubgraph hHL).orient.tail f).val = x then L.gain e₁ else 1) *
            (if ((L.restrictSubgraph hHL).orient.head f).val = x then L.gain e₁ else 1)⁻¹ := by
      intro g hf a b htg hhg hopt
      rw [coe_restrictSubgraph_tail, coe_restrictSubgraph_head, restrictSubgraph_gain, hf, htg, hhg]
      rcases hopt with ⟨rfl, rfl, hg⟩ | ⟨rfl, rfl, hg⟩ <;> simp [hg, x, y, hxy.symm]
    rcases (by simpa [H] using f.property : f.val = e₁.val ∨ f.val = e₂.val) with hf1 | hf2
    · exact hstep e₁ (Subtype.ext hf1) _ _ rfl rfl (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact hstep e₂ (Subtype.ext hf2) _ _ rfl rfl hcase
  have hle := (hbal hHL hHbal).ncard_edgeSet_add_le_of_nonempty ⟨e₁.val, by simp [H]⟩
  have hV : V(H).ncard = 2 := by change ({x, y} : Set α).ncard = 2; exact ncard_pair hxy
  have hE : E(H).ncard = 2 := by
    change ({e₁.val, e₂.val} : Set β).ncard = 2; exact ncard_pair (Subtype.coe_ne_coe.mpr hne)
  omega

/-- An oriented labelled multigraph `L` that is `(2, 1)`-sparse and whose balanced subgraphs are
`(2, 3)`-sparse automatically satisfies all three axioms of `Graph.GainGraph`: every loop has
non-identity gain and no parallel edges carry matching or reversed-inverse gains. -/
def toGainGraph (L : LabelledGraph α β Γ) (h21 : L.graph.IsKLSparse 2 1)
    (hbal : ∀ ⦃H : Graph α β⦄ (hHL : H ≤ L.graph),
      (L.restrictSubgraph hHL).IsBalanced → H.IsKLSparse 2 3) : GainGraph α β Γ where
  graph := L.graph; orient := L.orient; gain := L.gain
  gain_ne_one_of_isLoop e hl h1 := by
    let x : α := (L.orient.tail e).val; let H : Graph α β := Graph.bouquet x {e.val}
    have hHL : H ≤ L.graph :=
      { vertexSet_mono := by
          rw [vertexSet_bouquet, singleton_subset_iff]; exact (L.orient.tail e).property
        isLink_mono := fun f a b hf ↦ by
          rw [bouquet_isLink, mem_singleton_iff] at hf; rcases hf with ⟨rfl, rfl, rfl⟩
          have hlink := L.orient.isLink e; rwa [← hl] at hlink }
    have hHbal : (L.restrictSubgraph hHL).IsBalanced := by
      rw [isBalanced_iff_exists_potential]
      refine ⟨fun _ ↦ 1, fun f ↦ ?_⟩
      have hfe : (⟨f.val, hHL.edgeSet_mono f.property⟩ : E(L.graph)) = e :=
        Subtype.ext (mem_singleton_iff.mp f.property)
      rw [restrictSubgraph_gain, hfe, h1]; simp
    have hle := (hbal hHL hHbal).ncard_edgeSet_add_le_of_nonempty ⟨e.val, by simp [H]⟩
    have hV : V(H).ncard = 1 := by simp [H]
    have hE : E(H).ncard = 1 := by simp [H]
    omega
  eq_of_same_orient_gain_eq e₁ e₂ ht hh hg := by
    by_contra hne
    by_cases hl : L.orient.tail e₁ = L.orient.head e₁
    · exact not_two_loops_of_isKLSparse_two_one h21 hne ht hh hl
    · have hlink₂ : L.graph.IsLink e₂.val (L.orient.tail e₁).val (L.orient.head e₁).val := by
        have h := L.orient.isLink e₂; rwa [← ht, ← hh] at h
      exact not_balanced_banana_two hbal hne hl hlink₂ (Or.inl ⟨ht.symm, hh.symm, hg.symm⟩)
  eq_of_rev_orient_gain_eq_inv e₁ e₂ ht hh hg := by
    by_contra hne
    by_cases hl : L.orient.tail e₁ = L.orient.head e₁
    · exact not_two_loops_of_isKLSparse_two_one h21 hne (hl.trans hh) (hl.symm.trans ht) hl
    · have hlink₂ : L.graph.IsLink e₂.val (L.orient.tail e₁).val (L.orient.head e₁).val := by
        have h := (L.orient.isLink e₂).symm; rwa [← hh, ← ht] at h
      exact not_balanced_banana_two hbal hne hl hlink₂
        (Or.inr ⟨hh.symm, ht.symm, by rw [hg, inv_inv]⟩)

@[simp, grind =] theorem toGainGraph_graph (L : LabelledGraph α β Γ) (h21 : L.graph.IsKLSparse 2 1)
    (hbal : ∀ ⦃H : Graph α β⦄ (hHL : H ≤ L.graph),
      (L.restrictSubgraph hHL).IsBalanced → H.IsKLSparse 2 3) :
    (L.toGainGraph h21 hbal).graph = L.graph := rfl

@[simp, grind =] theorem toGainGraph_orient (L : LabelledGraph α β Γ) (h21 : L.graph.IsKLSparse 2 1)
    (hbal : ∀ ⦃H : Graph α β⦄ (hHL : H ≤ L.graph),
      (L.restrictSubgraph hHL).IsBalanced → H.IsKLSparse 2 3) :
    (L.toGainGraph h21 hbal).orient = L.orient := rfl

@[simp, grind =] theorem toGainGraph_gain (L : LabelledGraph α β Γ) (h21 : L.graph.IsKLSparse 2 1)
    (hbal : ∀ ⦃H : Graph α β⦄ (hHL : H ≤ L.graph),
      (L.restrictSubgraph hHL).IsBalanced → H.IsKLSparse 2 3) (e : E(L.graph)) :
    (L.toGainGraph h21 hbal).gain e = L.gain e := rfl

/-- Upgrade a split-tight oriented labelled multigraph `L` to a validated `Graph.GainGraph`. -/
def toGainGraphOfIsSplitTight (L : LabelledGraph α β Γ) {χ : Γ →* ℤˣ}
    (hL : L.IsSplitTight χ) : GainGraph α β Γ := L.toGainGraph hL.1.isKLSparse hL.2.2

@[simp, grind =] theorem toGainGraphOfIsSplitTight_graph (L : LabelledGraph α β Γ)
    {χ : Γ →* ℤˣ} (hL : L.IsSplitTight χ) :
    (L.toGainGraphOfIsSplitTight hL).graph = L.graph := rfl

@[simp, grind =] theorem toGainGraphOfIsSplitTight_orient (L : LabelledGraph α β Γ)
    {χ : Γ →* ℤˣ} (hL : L.IsSplitTight χ) :
    (L.toGainGraphOfIsSplitTight hL).orient = L.orient := rfl

@[simp, grind =] theorem toGainGraphOfIsSplitTight_gain (L : LabelledGraph α β Γ)
    {χ : Γ →* ℤˣ} (hL : L.IsSplitTight χ) (e : E(L.graph)) :
    (L.toGainGraphOfIsSplitTight hL).gain e = L.gain e := rfl

end GroupBalance

end LabelledGraph

namespace GainGraph

variable {α : Type u} {β : Type v} {Γ : Type w} [Group Γ] (M : GainGraph α β Γ)

/-- Forget the loop-gain and parallel-edge constraints of a `GainGraph` to obtain a
`LabelledGraph`. -/
def toLabelledGraph : LabelledGraph α β Γ where
  graph := M.graph; orient := M.orient; gain := M.gain

/-- Definitional unfolding of `Graph.GainGraph.toLabelledGraph`. -/
theorem toLabelledGraph_def :
    M.toLabelledGraph = { graph := M.graph, orient := M.orient, gain := M.gain } := rfl

@[simp, grind =] theorem toLabelledGraph_graph : M.toLabelledGraph.graph = M.graph := rfl

@[simp, grind =] theorem toLabelledGraph_orient : M.toLabelledGraph.orient = M.orient := rfl

@[simp, grind =] theorem toLabelledGraph_gain (e : E(M.graph)) :
    M.toLabelledGraph.gain e = M.gain e := rfl

@[simp, grind =] theorem toLabelledGraph_restrictSubgraph {H : Graph α β} (hHG : H ≤ M.graph) :
    M.toLabelledGraph.restrictSubgraph hHG = (M.restrictSubgraph hHG).toLabelledGraph :=
  LabelledGraph.ext_of_same_graph_orient rfl HEq.rfl fun _ _ _ ↦ rfl

theorem isHomBalanced_toLabelledGraph_iff {Δ : Type*} [Group Δ] (f : Γ →* Δ) :
    M.toLabelledGraph.IsHomBalanced f ↔ M.IsHomBalanced f := by
  rw [LabelledGraph.isHomBalanced_iff_exists_potential, M.isHomBalanced_iff_exists_potential]; rfl

@[simp] theorem isBalanced_toLabelledGraph_iff : M.toLabelledGraph.IsBalanced ↔ M.IsBalanced := by
  rw [LabelledGraph.isBalanced_iff_exists_potential, M.isBalanced_iff_exists_potential]; rfl

end GainGraph

@[simp, grind =] theorem LabelledGraph.toGainGraph_toLabelledGraph
    {α : Type u} {β : Type v} {Γ : Type w} [Group Γ] (L : LabelledGraph α β Γ)
    (h21 : L.graph.IsKLSparse 2 1) (hbal : ∀ ⦃H : Graph α β⦄ (hHL : H ≤ L.graph),
      (L.restrictSubgraph hHL).IsBalanced → H.IsKLSparse 2 3) :
    (L.toGainGraph h21 hbal).toLabelledGraph = L := rfl

@[simp, grind =] theorem LabelledGraph.toGainGraphOfIsSplitTight_toLabelledGraph
    {α : Type u} {β : Type v} {Γ : Type w} [Group Γ] (L : LabelledGraph α β Γ)
    {χ : Γ →* ℤˣ} (hL : L.IsSplitTight χ) :
    (L.toGainGraphOfIsSplitTight hL).toLabelledGraph = L := rfl

/-! ### Single-Vertex Deletion with Single-Edge Addition -/

section DeleteVertexAddEdge

variable {α : Type u} {β : Type v} {G H : Graph α β} {v₀ : α} {eNew : β} {v₁ v₂ : α}

/-- Delete vertex `v₀` from `G` and add a new edge `eNew ∉ E(G.deleteVerts {v₀})` linking
existing vertices `v₁, v₂ ∈ V(G.deleteVerts {v₀})`. -/
def deleteVertexAddEdge (G : Graph α β) (v₀ : α) (eNew : β) (v₁ v₂ : α)
    (he : eNew ∉ E(G.deleteVerts {v₀})) (hv₁ : v₁ ∈ V(G.deleteVerts {v₀}))
    (hv₂ : v₂ ∈ V(G.deleteVerts {v₀})) : Graph α β :=
  let h : (G.deleteVerts {v₀}).Compatible (Graph.banana v₁ v₂ {eNew}) :=
    Compatible.of_disjoint_edgeSet (by rw [edgeSet_banana, disjoint_singleton_right]; exact he)
  h.union.copy (vertexSet := V(G.deleteVerts {v₀})) (edgeSet := insert eNew E(G.deleteVerts {v₀}))
    (IsLink := fun e x y ↦ (G.deleteVerts {v₀}).IsLink e x y ∨
      (e = eNew ∧ ((x = v₁ ∧ y = v₂) ∨ (x = v₂ ∧ y = v₁))))
    (by rw [h.vertexSet_union, vertexSet_banana]; ext x
        simp only [mem_union, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun hx ↦ hx.elim id fun hx' ↦ hx'.elim (· ▸ hv₁) (· ▸ hv₂), Or.inl⟩)
    (by rw [h.edgeSet_union, edgeSet_banana, union_singleton]) (fun _ _ _ ↦ by simp [banana_isLink])

/-- Definitional characterization of `Graph.deleteVertexAddEdge` as a compatible union. -/
theorem deleteVertexAddEdge_eq_union (he : eNew ∉ E(G.deleteVerts {v₀}))
    (hv₁ : v₁ ∈ V(G.deleteVerts {v₀})) (hv₂ : v₂ ∈ V(G.deleteVerts {v₀}))
    (h : (G.deleteVerts {v₀}).Compatible (Graph.banana v₁ v₂ {eNew})) :
    G.deleteVertexAddEdge v₀ eNew v₁ v₂ he hv₁ hv₂ = h.union := by
  refine Graph.ext ?_ fun e x y ↦ ?_
  · rw [h.vertexSet_union, vertexSet_banana]; ext x
    simp only [deleteVertexAddEdge, mem_union, mem_insert_iff, mem_singleton_iff]
    exact ⟨Or.inl, fun hx ↦ hx.elim id fun hx' ↦ hx'.elim (· ▸ hv₁) (· ▸ hv₂)⟩
  · simp [deleteVertexAddEdge, banana_isLink]

@[simp, grind =] theorem vertexSet_deleteVertexAddEdge (he : eNew ∉ E(G.deleteVerts {v₀}))
    (hv₁ : v₁ ∈ V(G.deleteVerts {v₀})) (hv₂ : v₂ ∈ V(G.deleteVerts {v₀})) :
    V(G.deleteVertexAddEdge v₀ eNew v₁ v₂ he hv₁ hv₂) = V(G.deleteVerts {v₀}) := rfl

@[simp, grind =] theorem edgeSet_deleteVertexAddEdge (he : eNew ∉ E(G.deleteVerts {v₀}))
    (hv₁ : v₁ ∈ V(G.deleteVerts {v₀})) (hv₂ : v₂ ∈ V(G.deleteVerts {v₀})) :
    E(G.deleteVertexAddEdge v₀ eNew v₁ v₂ he hv₁ hv₂) = insert eNew E(G.deleteVerts {v₀}) := rfl

@[simp, grind =] theorem deleteVertexAddEdge_isLink (he : eNew ∉ E(G.deleteVerts {v₀}))
    (hv₁ : v₁ ∈ V(G.deleteVerts {v₀})) (hv₂ : v₂ ∈ V(G.deleteVerts {v₀})) {e : β} {x y : α} :
    (G.deleteVertexAddEdge v₀ eNew v₁ v₂ he hv₁ hv₂).IsLink e x y ↔
      (G.deleteVerts {v₀}).IsLink e x y ∨
        (e = eNew ∧ ((x = v₁ ∧ y = v₂) ∨ (x = v₂ ∧ y = v₁))) := Iff.rfl

@[simp] theorem deleteVerts_le_deleteVertexAddEdge (he : eNew ∉ E(G.deleteVerts {v₀}))
    (hv₁ : v₁ ∈ V(G.deleteVerts {v₀})) (hv₂ : v₂ ∈ V(G.deleteVerts {v₀})) :
    G.deleteVerts {v₀} ≤ G.deleteVertexAddEdge v₀ eNew v₁ v₂ he hv₁ hv₂ :=
  { vertexSet_mono := Subset.rfl, isLink_mono := fun _ _ _ h ↦ Or.inl h }

/-- Vertex count of `G.deleteVertexAddEdge v₀ eNew v₁ v₂`. -/
theorem ncard_vertexSet_deleteVertexAddEdge (he : eNew ∉ E(G.deleteVerts {v₀}))
    (hv₁ : v₁ ∈ V(G.deleteVerts {v₀})) (hv₂ : v₂ ∈ V(G.deleteVerts {v₀})) :
    V(G.deleteVertexAddEdge v₀ eNew v₁ v₂ he hv₁ hv₂).ncard = V(G.deleteVerts {v₀}).ncard := rfl

/-- Edge count of `G.deleteVertexAddEdge v₀ eNew v₁ v₂` when `E(G.deleteVerts {v₀}).Finite`. -/
theorem ncard_edgeSet_deleteVertexAddEdge (he : eNew ∉ E(G.deleteVerts {v₀}))
    (hv₁ : v₁ ∈ V(G.deleteVerts {v₀})) (hv₂ : v₂ ∈ V(G.deleteVerts {v₀}))
    (hE : E(G.deleteVerts {v₀}).Finite) :
    E(G.deleteVertexAddEdge v₀ eNew v₁ v₂ he hv₁ hv₂).ncard = E(G.deleteVerts {v₀}).ncard + 1 := by
  rw [edgeSet_deleteVertexAddEdge, ncard_insert_of_notMem he hE]

/-- Deleting `eNew` from `G.deleteVertexAddEdge v₀ eNew v₁ v₂` recovers `G.deleteVerts {v₀}`. -/
@[simp] theorem deleteEdges_deleteVertexAddEdge (he : eNew ∉ E(G.deleteVerts {v₀}))
    (hv₁ : v₁ ∈ V(G.deleteVerts {v₀})) (hv₂ : v₂ ∈ V(G.deleteVerts {v₀})) :
    (G.deleteVertexAddEdge v₀ eNew v₁ v₂ he hv₁ hv₂).deleteEdges {eNew} = G.deleteVerts {v₀} := by
  refine Graph.ext rfl fun e x y ↦ ?_
  simp only [deleteEdges_isLink, deleteVertexAddEdge_isLink, mem_singleton_iff]
  exact ⟨fun ⟨h, hne⟩ ↦ h.elim id (fun h' ↦ (hne h'.1).elim),
    fun h ↦ ⟨Or.inl h, fun hEq ↦ he (hEq ▸ h.edge_mem)⟩⟩

/-- Subgraph dichotomy for `G.deleteVertexAddEdge v₀ eNew v₁ v₂`: any subgraph `H` either omits
`eNew` (and hence lies in `G.deleteVerts {v₀}`) or contains `eNew` as a link between `v₁` and
`v₂` with `H.deleteEdges {eNew} ≤ G.deleteVerts {v₀}`. -/
theorem deleteVertexAddEdge_subgraph_dichotomy (he : eNew ∉ E(G.deleteVerts {v₀}))
    (hv₁ : v₁ ∈ V(G.deleteVerts {v₀})) (hv₂ : v₂ ∈ V(G.deleteVerts {v₀}))
    (hH : H ≤ G.deleteVertexAddEdge v₀ eNew v₁ v₂ he hv₁ hv₂) :
    (eNew ∉ E(H) ∧ H ≤ G.deleteVerts {v₀}) ∨
      (eNew ∈ E(H) ∧ H.IsLink eNew v₁ v₂ ∧ H.deleteEdges {eNew} ≤ G.deleteVerts {v₀}) := by
  have hdel : H.deleteEdges {eNew} ≤ G.deleteVerts {v₀} :=
    (deleteEdges_mono_left hH {eNew}).trans_eq (deleteEdges_deleteVertexAddEdge he hv₁ hv₂)
  by_cases heH : eNew ∈ E(H)
  · exact Or.inr ⟨heH, (hH.isLink_iff heH).mpr (by simp), hdel⟩
  · have hEq : H.deleteEdges {eNew} = H := (deleteEdges_le).antisymm
      { vertexSet_mono := Subset.rfl
        isLink_mono := fun _ _ _ h ↦ (deleteEdges_isLink ..).mpr
          ⟨h, fun hEq ↦ heH ((mem_singleton_iff.mp hEq) ▸ h.edge_mem)⟩ }
    exact Or.inl ⟨heH, hEq ▸ hdel⟩

end DeleteVertexAddEdge

namespace Orientation

variable {α : Type u} {β : Type v} {G : Graph α β} {v₀ : α} {eNew : β} {v₁ v₂ : α}

/-- Orient `G.deleteVertexAddEdge v₀ eNew v₁ v₂` via `Orientation.union`, keeping `o` on
`G.deleteVerts {v₀}` and directing `eNew` from `v₁` to `v₂`. -/
noncomputable def deleteVertexAddEdge (o : (G.deleteVerts {v₀}).Orientation)
    (he : eNew ∉ E(G.deleteVerts {v₀})) (hv₁ : v₁ ∈ V(G.deleteVerts {v₀}))
    (hv₂ : v₂ ∈ V(G.deleteVerts {v₀})) :
    (G.deleteVertexAddEdge v₀ eNew v₁ v₂ he hv₁ hv₂).Orientation :=
  let hcompat : (G.deleteVerts {v₀}).Compatible (Graph.banana v₁ v₂ {eNew}) :=
    Compatible.of_disjoint_edgeSet (by rw [edgeSet_banana, disjoint_singleton_right]; exact he)
  let oNew : (Graph.banana v₁ v₂ {eNew}).Orientation :=
    { tail := fun _ ↦ ⟨v₁, by simp⟩, head := fun _ ↦ ⟨v₂, by simp⟩
      isLink := fun e ↦ by
        have heq : e.val = eNew := mem_singleton_iff.mp (by simpa using e.property); simp [heq] }
  let oU := o.union oNew hcompat
  let hEq := deleteVertexAddEdge_eq_union he hv₁ hv₂ hcompat
  let hVeq : V(G.deleteVertexAddEdge v₀ eNew v₁ v₂ he hv₁ hv₂) = V(hcompat.union) :=
    congrArg Graph.vertexSet hEq
  let hEeq : E(G.deleteVertexAddEdge v₀ eNew v₁ v₂ he hv₁ hv₂) = E(hcompat.union) :=
    congrArg Graph.edgeSet hEq
  let toU (e : E(G.deleteVertexAddEdge v₀ eNew v₁ v₂ he hv₁ hv₂)) : E(hcompat.union) :=
    ⟨e.val, Eq.mp (congrArg (fun S : Set β ↦ e.val ∈ S) hEeq) e.property⟩
  { tail := fun e ↦ ⟨(oU.tail (toU e)).val,
      Eq.mp (congrArg (fun S : Set α ↦ (oU.tail (toU e)).val ∈ S) hVeq.symm)
        (oU.tail (toU e)).property⟩
    head := fun e ↦ ⟨(oU.head (toU e)).val,
      Eq.mp (congrArg (fun S : Set α ↦ (oU.head (toU e)).val ∈ S) hVeq.symm)
        (oU.head (toU e)).property⟩
    isLink := fun e ↦ Eq.mp (congrArg (fun K : Graph α β ↦ K.IsLink e.val
      (oU.tail (toU e)).val (oU.head (toU e)).val) hEq.symm) (oU.isLink (toU e)) }

@[simp] theorem coe_deleteVertexAddEdge_tail_of_mem (o : (G.deleteVerts {v₀}).Orientation)
    (he : eNew ∉ E(G.deleteVerts {v₀})) (hv₁ : v₁ ∈ V(G.deleteVerts {v₀}))
    (hv₂ : v₂ ∈ V(G.deleteVerts {v₀}))
    {e : E(G.deleteVertexAddEdge v₀ eNew v₁ v₂ he hv₁ hv₂)} (he' : e.val ∈ E(G.deleteVerts {v₀})) :
    ((o.deleteVertexAddEdge he hv₁ hv₂).tail e : α) = o.tail ⟨e.val, he'⟩ := by
  dsimp only [deleteVertexAddEdge]; exact coe_union_tail_of_mem he'

@[simp] theorem coe_deleteVertexAddEdge_head_of_mem (o : (G.deleteVerts {v₀}).Orientation)
    (he : eNew ∉ E(G.deleteVerts {v₀})) (hv₁ : v₁ ∈ V(G.deleteVerts {v₀}))
    (hv₂ : v₂ ∈ V(G.deleteVerts {v₀}))
    {e : E(G.deleteVertexAddEdge v₀ eNew v₁ v₂ he hv₁ hv₂)} (he' : e.val ∈ E(G.deleteVerts {v₀})) :
    ((o.deleteVertexAddEdge he hv₁ hv₂).head e : α) = o.head ⟨e.val, he'⟩ := by
  dsimp only [deleteVertexAddEdge]; exact coe_union_head_of_mem he'

@[simp] theorem coe_deleteVertexAddEdge_tail_new (o : (G.deleteVerts {v₀}).Orientation)
    (he : eNew ∉ E(G.deleteVerts {v₀})) (hv₁ : v₁ ∈ V(G.deleteVerts {v₀}))
    (hv₂ : v₂ ∈ V(G.deleteVerts {v₀}))
    (hmem : eNew ∈ E(G.deleteVertexAddEdge v₀ eNew v₁ v₂ he hv₁ hv₂)) :
    ((o.deleteVertexAddEdge he hv₁ hv₂).tail ⟨eNew, hmem⟩ : α) = v₁ := by
  dsimp only [deleteVertexAddEdge]; exact coe_union_tail_of_notMem he (by simp)

@[simp] theorem coe_deleteVertexAddEdge_head_new (o : (G.deleteVerts {v₀}).Orientation)
    (he : eNew ∉ E(G.deleteVerts {v₀})) (hv₁ : v₁ ∈ V(G.deleteVerts {v₀}))
    (hv₂ : v₂ ∈ V(G.deleteVerts {v₀}))
    (hmem : eNew ∈ E(G.deleteVertexAddEdge v₀ eNew v₁ v₂ he hv₁ hv₂)) :
    ((o.deleteVertexAddEdge he hv₁ hv₂).head ⟨eNew, hmem⟩ : α) = v₂ := by
  dsimp only [deleteVertexAddEdge]; exact coe_union_head_of_notMem he (by simp)

@[simp] theorem restrict_deleteVertexAddEdge (o : (G.deleteVerts {v₀}).Orientation)
    (he : eNew ∉ E(G.deleteVerts {v₀})) (hv₁ : v₁ ∈ V(G.deleteVerts {v₀}))
    (hv₂ : v₂ ∈ V(G.deleteVerts {v₀})) :
    (o.deleteVertexAddEdge he hv₁ hv₂).restrict (deleteVerts_le_deleteVertexAddEdge he hv₁ hv₂) =
      o := by
  refine ext fun e ↦ Subtype.ext ?_; rw [coe_restrict_tail]
  exact coe_deleteVertexAddEdge_tail_of_mem o he hv₁ hv₂ e.property

end Orientation

/-! ### Outward Orientation, Local Vertex/Edge Deletion, and Split-Tightness -/

namespace GainGraph

section OutwardAndDeletion

variable {α : Type u} {β : Type v} {Γ : Type w} [Group Γ] (M : GainGraph α β Γ)

/-- The gain of an edge `e` oriented outward from `v₀`: `M.gain e` if `(M.orient.tail e).1 = v₀`,
and `(M.gain e)⁻¹` otherwise. -/
noncomputable def outwardGain (v₀ : α) (e : E(M.graph)) : Γ :=
  let _ := Classical.decEq α; if (M.orient.tail e).val = v₀ then M.gain e else (M.gain e)⁻¹

/-- The other endpoint of an edge `e` relative to `v₀`: `M.orient.head e` if
`(M.orient.tail e).1 = v₀`, and `M.orient.tail e` otherwise. -/
noncomputable def otherEnd (v₀ : α) (e : E(M.graph)) : V(M.graph) :=
  let _ := Classical.decEq α
  if (M.orient.tail e).val = v₀ then M.orient.head e else M.orient.tail e

/-- Definitional unfolding of `Graph.GainGraph.outwardGain`. -/
theorem outwardGain_def (v₀ : α) (e : E(M.graph)) : M.outwardGain v₀ e =
    let _ := Classical.decEq α; if (M.orient.tail e).val = v₀ then M.gain e else (M.gain e)⁻¹ := rfl

/-- Definitional unfolding of `Graph.GainGraph.otherEnd`. -/
theorem otherEnd_def (v₀ : α) (e : E(M.graph)) : M.otherEnd v₀ e =
    let _ := Classical.decEq α
    if (M.orient.tail e).val = v₀ then M.orient.head e else M.orient.tail e := rfl

@[simp, grind =] theorem outwardGain_of_tail_eq {v₀ : α} {e : E(M.graph)}
    (h : (M.orient.tail e).val = v₀) : M.outwardGain v₀ e = M.gain e := by
  have := Classical.decEq α; simp [outwardGain, h]

@[simp, grind =] theorem outwardGain_of_tail_ne {v₀ : α} {e : E(M.graph)}
    (h : (M.orient.tail e).val ≠ v₀) : M.outwardGain v₀ e = (M.gain e)⁻¹ := by
  have := Classical.decEq α; simp [outwardGain, h]

@[simp, grind =] theorem otherEnd_of_tail_eq {v₀ : α} {e : E(M.graph)}
    (h : (M.orient.tail e).val = v₀) : M.otherEnd v₀ e = M.orient.head e := by
  have := Classical.decEq α; simp [otherEnd, h]

@[simp, grind =] theorem otherEnd_of_tail_ne {v₀ : α} {e : E(M.graph)}
    (h : (M.orient.tail e).val ≠ v₀) : M.otherEnd v₀ e = M.orient.tail e := by
  have := Classical.decEq α; simp [otherEnd, h]

/-- If `e` is incident to `v₀`, then `e` links `v₀` and `M.otherEnd v₀ e`. -/
theorem isLink_otherEnd_of_inc {v₀ : α} {e : E(M.graph)} (hinc : M.graph.Inc e.val v₀) :
    M.graph.IsLink e.val v₀ (M.otherEnd v₀ e).val := by
  have hlink := M.orient.isLink e
  rcases hinc.eq_or_eq_of_isLink hlink with h | h
  · rw [M.otherEnd_of_tail_eq h.symm]; exact h ▸ hlink
  · by_cases ht : (M.orient.tail e).val = v₀
    · rw [M.otherEnd_of_tail_eq ht]; exact ht ▸ hlink
    · rw [M.otherEnd_of_tail_ne ht]; exact h ▸ hlink.symm

/-- If `e` is incident to `v₀` and not a loop at `v₀`, then `(M.otherEnd v₀ e).1 ≠ v₀`. -/
theorem otherEnd_ne_of_not_isLoopAt {v₀ : α} {e : E(M.graph)} (hinc : M.graph.Inc e.val v₀)
    (hnl : ¬ M.graph.IsLoopAt e.val v₀) : (M.otherEnd v₀ e).val ≠ v₀ := fun hEq ↦ by
  have hlink := M.isLink_otherEnd_of_inc hinc; rw [hEq] at hlink; exact hnl hlink

/-- Reorient selected edges of `M` specified by `flip : E(M.graph) → Bool`, inverting their
gains. -/
def reorient (flip : E(M.graph) → Bool) : GainGraph α β Γ where
  graph := M.graph
  orient :=
    { tail := fun e ↦ if flip e then M.orient.head e else M.orient.tail e
      head := fun e ↦ if flip e then M.orient.tail e else M.orient.head e
      isLink := fun e ↦ by cases h : flip e <;> simp [M.orient.isLink e, (M.orient.isLink e).symm] }
  gain e := if flip e then (M.gain e)⁻¹ else M.gain e
  gain_ne_one_of_isLoop e hl := by
    cases h : flip e <;> simp only [h, ↓reduceIte] at hl ⊢
    · exact M.gain_ne_one_of_isLoop e hl
    · exact inv_ne_one.mpr (M.gain_ne_one_of_isLoop e hl.symm)
  eq_of_same_orient_gain_eq e₁ e₂ ht hh hg := by
    cases h₁ : flip e₁ <;> cases h₂ : flip e₂ <;>
      simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte] at ht hh hg
    · exact M.eq_of_same_orient_gain_eq e₁ e₂ ht hh hg
    · exact M.eq_of_rev_orient_gain_eq_inv e₁ e₂ ht hh hg
    · exact (M.eq_of_rev_orient_gain_eq_inv e₂ e₁ ht.symm hh.symm hg.symm).symm
    · exact M.eq_of_same_orient_gain_eq e₁ e₂ hh ht (inv_injective hg)
  eq_of_rev_orient_gain_eq_inv e₁ e₂ ht hh hg := by
    cases h₁ : flip e₁ <;> cases h₂ : flip e₂ <;>
      simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte] at ht hh hg
    · exact M.eq_of_rev_orient_gain_eq_inv e₁ e₂ ht hh hg
    · exact M.eq_of_same_orient_gain_eq e₁ e₂ ht hh (by simpa using hg)
    · exact (M.eq_of_same_orient_gain_eq e₂ e₁ hh.symm ht.symm (inv_injective hg).symm).symm
    · exact M.eq_of_rev_orient_gain_eq_inv e₁ e₂ hh ht (inv_injective (by simpa using hg))

@[simp, grind =] theorem reorient_graph (flip : E(M.graph) → Bool) :
    (M.reorient flip).graph = M.graph := rfl

@[simp, grind =] theorem reorient_tail (flip : E(M.graph) → Bool) (e : E(M.graph)) :
    (M.reorient flip).orient.tail e = if flip e then M.orient.head e else M.orient.tail e := rfl

@[simp, grind =] theorem reorient_head (flip : E(M.graph) → Bool) (e : E(M.graph)) :
    (M.reorient flip).orient.head e = if flip e then M.orient.tail e else M.orient.head e := rfl

@[simp, grind =] theorem reorient_gain (flip : E(M.graph) → Bool) (e : E(M.graph)) :
    (M.reorient flip).gain e = if flip e then (M.gain e)⁻¹ else M.gain e := rfl

/-- The canonical isomorphism `M.Iso (M.reorient flip)`. -/
def reorientIso (flip : E(M.graph) → Bool) : M.Iso (M.reorient flip) where
  equivV := Equiv.refl V(M.graph); equivE := Equiv.refl E(M.graph); flip := flip
  map_tail e := by
    change (if flip e then (M.reorient flip).orient.head e else (M.reorient flip).orient.tail e) =
      M.orient.tail e
    cases h : flip e <;> simp [h]
  map_head e := by
    change (if flip e then (M.reorient flip).orient.tail e else (M.reorient flip).orient.head e) =
      M.orient.head e
    cases h : flip e <;> simp [h]
  map_gain e := by
    change (if flip e then ((M.reorient flip).gain e)⁻¹ else (M.reorient flip).gain e) = M.gain e
    cases h : flip e <;> simp [h]

/-- Reorient all edges of `M` incident to `v₀` so that their tail is `v₀`. -/
noncomputable def reorientOutward (v₀ : α) : GainGraph α β Γ :=
  let _ := Classical.decEq α
  M.reorient (fun e ↦ decide ((M.orient.tail e).val ≠ v₀ ∧ (M.orient.head e).val = v₀))

@[simp, grind =] theorem reorientOutward_graph (v₀ : α) :
    (M.reorientOutward v₀).graph = M.graph := rfl

/-- The canonical isomorphism `M.Iso (M.reorientOutward v₀)`. -/
noncomputable def reorientOutwardIso (v₀ : α) : M.Iso (M.reorientOutward v₀) :=
  let _ := Classical.decEq α
  M.reorientIso (fun e ↦ decide ((M.orient.tail e).val ≠ v₀ ∧ (M.orient.head e).val = v₀))

/-- Every edge incident to `v₀` has tail `v₀` in `M.reorientOutward v₀`. -/
@[simp] theorem reorientOutward_tail_of_inc {v₀ : α} {e : E(M.graph)}
    (hinc : M.graph.Inc e.val v₀) : ((M.reorientOutward v₀).orient.tail e).val = v₀ := by
  have := Classical.decEq α
  rcases hinc.eq_or_eq_of_isLink (M.orient.isLink e) with h | h
  · simp [reorientOutward, h.symm]
  · by_cases ht : (M.orient.tail e).val = v₀ <;> simp [reorientOutward, ht, h.symm]

/-- Every edge incident to `v₀` has head `M.otherEnd v₀ e` in `M.reorientOutward v₀`. -/
@[simp] theorem reorientOutward_head_of_inc {v₀ : α} {e : E(M.graph)}
    (hinc : M.graph.Inc e.val v₀) : (M.reorientOutward v₀).orient.head e = M.otherEnd v₀ e := by
  have := Classical.decEq α
  rcases hinc.eq_or_eq_of_isLink (M.orient.isLink e) with h | h
  · simp [reorientOutward, h.symm]
  · by_cases ht : (M.orient.tail e).val = v₀ <;> simp [reorientOutward, ht, h.symm]

/-- Every edge incident to `v₀` has gain `M.outwardGain v₀ e` in `M.reorientOutward v₀`. -/
@[simp] theorem reorientOutward_gain_of_inc {v₀ : α} {e : E(M.graph)}
    (hinc : M.graph.Inc e.val v₀) : (M.reorientOutward v₀).gain e = M.outwardGain v₀ e := by
  have := Classical.decEq α
  rcases hinc.eq_or_eq_of_isLink (M.orient.isLink e) with h | h
  · simp [reorientOutward, h.symm]
  · by_cases ht : (M.orient.tail e).val = v₀ <;> simp [reorientOutward, ht, h.symm]

/-- Delete a single vertex `v₀` from a gain multigraph `M`. -/
def deleteVertex (v₀ : α) : GainGraph α β Γ :=
  M.restrictSubgraph (Graph.deleteVerts_le : M.graph.deleteVerts {v₀} ≤ M.graph)

@[simp, grind =] theorem deleteVertex_graph (v₀ : α) :
    (M.deleteVertex v₀).graph = M.graph.deleteVerts {v₀} := rfl

/-- Delete a single edge `e` from a gain multigraph `M`. -/
def deleteEdge (e : β) : GainGraph α β Γ :=
  M.restrictSubgraph (Graph.deleteEdges_le : M.graph.deleteEdges {e} ≤ M.graph)

@[simp, grind =] theorem deleteEdge_graph (e : β) :
    (M.deleteEdge e).graph = M.graph.deleteEdges {e} := rfl

/-- View an actual vertex of `M.graph` as an actual vertex of `(M.deleteEdge e).graph`. -/
def deleteEdgeVertex (e : β) (v : V(M.graph)) : V((M.deleteEdge e).graph) :=
  ⟨v.val, by simp [v.property]⟩

@[simp, grind =] theorem coe_deleteEdgeVertex (e : β) (v : V(M.graph)) :
    ((M.deleteEdgeVertex e v) : α) = v.val := rfl

end OutwardAndDeletion

namespace Iso

variable {α₁ : Type u} {β₁ : Type v} {α₂ : Type u'} {β₂ : Type v'} {Γ : Type w} [Group Γ]
  {M₁ : GainGraph α₁ β₁ Γ} {M₂ : GainGraph α₂ β₂ Γ}

/-- Underlying `Graph.Iso` between the underlying multigraphs of isomorphic gain multigraphs. -/
def toGraphIso (φ : M₁.Iso M₂) : M₁.graph.Iso M₂.graph where
  vertexEquiv := φ.equivV; edgeEquiv := φ.equivE
  map_isLink_iff e x y := by
    have hm1 := (M₁.orient.isLink e).isLink_iff (x' := x.val) (y' := y.val)
    have hm2 := (M₂.orient.isLink (φ.equivE e)).isLink_iff
      (x' := (φ.equivV x).val) (y' := (φ.equivV y).val)
    have ht := φ.map_tail e; have hh := φ.map_head e
    cases hfl : φ.flip e <;> simp only [hfl, Bool.false_eq_true, ↓reduceIte] at ht hh
    · rw [hm2, hm1, ht, hh]; simp [Subtype.coe_inj, φ.equivV.injective.eq_iff]
    · rw [hm2, hm1, ht, hh]; simp only [Subtype.coe_inj, φ.equivV.injective.eq_iff]; tauto

@[simp, grind =] theorem toGraphIso_vertexEquiv (φ : M₁.Iso M₂) :
    φ.toGraphIso.vertexEquiv = φ.equivV := rfl

@[simp, grind =] theorem toGraphIso_edgeEquiv (φ : M₁.Iso M₂) :
    φ.toGraphIso.edgeEquiv = φ.equivE := rfl

/-- Construct a gain-multigraph isomorphism between restricted subgraphs from a multigraph
isomorphism compatible with `φ`. -/
def mkSubgraphIso (φ : M₁.Iso M₂) {H₁ : Graph α₁ β₁} {H₂ : Graph α₂ β₂}
    (hH₁ : H₁ ≤ M₁.graph) (hH₂ : H₂ ≤ M₂.graph) (Φ : H₁.Iso H₂)
    (hV : ∀ v : V(H₁),
      (Φ.vertexEquiv v).val = (φ.equivV ⟨v.val, hH₁.vertexSet_mono v.property⟩).val)
    (hE : ∀ e : E(H₁),
      (Φ.edgeEquiv e).val = (φ.equivE ⟨e.val, hH₁.edgeSet_mono e.property⟩).val) :
    (M₁.restrictSubgraph hH₁).Iso (M₂.restrictSubgraph hH₂) where
  equivV := Φ.vertexEquiv; equivE := Φ.edgeEquiv
  flip e := φ.flip ⟨e.val, hH₁.edgeSet_mono e.property⟩
  map_tail e := by
    let eH₁ : E(H₁) := e; let eH₂ : E(H₂) := Φ.edgeEquiv eH₁
    let v₁ : V(H₁) := (M₁.restrictSubgraph hH₁).orient.tail e
    have ht := φ.map_tail ⟨e.val, hH₁.edgeSet_mono e.property⟩
    have hh := φ.map_head ⟨e.val, hH₁.edgeSet_mono e.property⟩
    have hE' : Set.inclusion hH₂.edgeSet_mono eH₂ = φ.equivE ⟨e.val, hH₁.edgeSet_mono e.property⟩ :=
      Subtype.ext (hE eH₁)
    have hv₁' : (⟨v₁.val, hH₁.vertexSet_mono v₁.property⟩ : V(M₁.graph)) =
        M₁.orient.tail ⟨e.val, hH₁.edgeSet_mono e.property⟩ :=
      Subtype.ext (M₁.orient.coe_restrict_tail hH₁ eH₁)
    cases hfl : φ.flip ⟨e.val, hH₁.edgeSet_mono e.property⟩ <;>
      simp only [hfl, Bool.false_eq_true, ↓reduceIte] at ht hh ⊢
    · exact Subtype.ext <| (M₂.orient.coe_restrict_tail hH₂ eH₂).trans <| by
        rw [hE', ht, ← hv₁', ← hV v₁]; rfl
    · exact Subtype.ext <| (M₂.orient.coe_restrict_head hH₂ eH₂).trans <| by
        rw [hE', ht, ← hv₁', ← hV v₁]; rfl
  map_head e := by
    let eH₁ : E(H₁) := e; let eH₂ : E(H₂) := Φ.edgeEquiv eH₁
    let v₁ : V(H₁) := (M₁.restrictSubgraph hH₁).orient.head e
    have ht := φ.map_tail ⟨e.val, hH₁.edgeSet_mono e.property⟩
    have hh := φ.map_head ⟨e.val, hH₁.edgeSet_mono e.property⟩
    have hE' : Set.inclusion hH₂.edgeSet_mono eH₂ = φ.equivE ⟨e.val, hH₁.edgeSet_mono e.property⟩ :=
      Subtype.ext (hE eH₁)
    have hv₁' : (⟨v₁.val, hH₁.vertexSet_mono v₁.property⟩ : V(M₁.graph)) =
        M₁.orient.head ⟨e.val, hH₁.edgeSet_mono e.property⟩ :=
      Subtype.ext (M₁.orient.coe_restrict_head hH₁ eH₁)
    cases hfl : φ.flip ⟨e.val, hH₁.edgeSet_mono e.property⟩ <;>
      simp only [hfl, Bool.false_eq_true, ↓reduceIte] at ht hh ⊢
    · exact Subtype.ext <| (M₂.orient.coe_restrict_head hH₂ eH₂).trans <| by
        rw [hE', hh, ← hv₁', ← hV v₁]; rfl
    · exact Subtype.ext <| (M₂.orient.coe_restrict_tail hH₂ eH₂).trans <| by
        rw [hE', hh, ← hv₁', ← hV v₁]; rfl
  map_gain e := by
    let eH₁ : E(H₁) := e
    have hg := φ.map_gain ⟨e.val, hH₁.edgeSet_mono e.property⟩
    have hE' : Set.inclusion hH₂.edgeSet_mono (Φ.edgeEquiv eH₁) =
        φ.equivE ⟨e.val, hH₁.edgeSet_mono e.property⟩ := Subtype.ext (hE eH₁)
    change (if φ.flip ⟨e.val, hH₁.edgeSet_mono e.property⟩ = true
        then (M₂.gain (Set.inclusion hH₂.edgeSet_mono (Φ.edgeEquiv eH₁)))⁻¹
        else M₂.gain (Set.inclusion hH₂.edgeSet_mono (Φ.edgeEquiv eH₁))) =
      M₁.gain ⟨e.val, hH₁.edgeSet_mono e.property⟩
    rw [hE']; exact hg

private def restrictSubgraphIso (φ : M₁.Iso M₂) {H₁ : Graph α₁ β₁} (hH₁ : H₁ ≤ M₁.graph) :
    (M₁.restrictSubgraph hH₁).Iso (M₂.restrictSubgraph (φ.toGraphIso.mapSubgraph_le ⟨H₁, hH₁⟩)) :=
  φ.mkSubgraphIso hH₁ (φ.toGraphIso.mapSubgraph_le ⟨H₁, hH₁⟩) (φ.toGraphIso.subgraphIso ⟨H₁, hH₁⟩)
    (fun v ↦ φ.toGraphIso.coe_subgraphIso_vertexEquiv_apply ⟨H₁, hH₁⟩ v)
    (fun e ↦ φ.toGraphIso.coe_subgraphIso_edgeEquiv_apply ⟨H₁, hH₁⟩ e)

/-- Restrict `φ : M₁.Iso M₂` to `(M₁.deleteVertex v₀).Iso (M₂.deleteVertex ...)`. -/
def deleteVertexIso (φ : M₁.Iso M₂) {v₀ : α₁} (hv₀ : v₀ ∈ V(M₁.graph)) :
    (M₁.deleteVertex v₀).Iso (M₂.deleteVertex (φ.equivV ⟨v₀, hv₀⟩).val) :=
  φ.mkSubgraphIso Graph.deleteVerts_le Graph.deleteVerts_le
    { vertexEquiv :=
        { toFun := fun v ↦
            ⟨(φ.equivV ⟨v.val, Graph.deleteVerts_le.vertexSet_mono v.property⟩).val, by
            have hv : v.val ∈ V(M₁.graph) ∧ v.val ≠ v₀ := by
              simpa [vertexSet_deleteVerts] using v.property
            rw [vertexSet_deleteVerts M₂.graph, mem_sdiff, mem_singleton_iff]
            exact ⟨(φ.equivV ⟨v.val, hv.1⟩).property, fun hEq ↦ hv.2 (congrArg Subtype.val
              (φ.equivV.injective (Subtype.ext hEq)))⟩⟩
          invFun := fun w ↦
            ⟨(φ.equivV.symm ⟨w.val, Graph.deleteVerts_le.vertexSet_mono w.property⟩).val, by
            have hw : w.val ∈ V(M₂.graph) ∧ w.val ≠ (φ.equivV ⟨v₀, hv₀⟩).val := by
              simpa [vertexSet_deleteVerts] using w.property
            rw [vertexSet_deleteVerts M₁.graph, mem_sdiff, mem_singleton_iff]
            exact ⟨(φ.equivV.symm ⟨w.val, hw.1⟩).property, fun hEq ↦ hw.2 (congrArg Subtype.val
              (φ.equivV.symm_apply_eq.mp (Subtype.ext hEq :
                φ.equivV.symm ⟨w.val, hw.1⟩ = ⟨v₀, hv₀⟩)))⟩⟩
          left_inv := fun _ ↦ Subtype.ext (by simp)
          right_inv := fun _ ↦ Subtype.ext (by simp) }
      edgeEquiv :=
        { toFun := fun e ↦ ⟨(φ.equivE ⟨e.val, Graph.deleteVerts_le.edgeSet_mono e.property⟩).val, by
            have hlink := M₁.orient.isLink ⟨e.val, Graph.deleteVerts_le.edgeSet_mono e.property⟩
            have hdel := (Graph.deleteVerts_le.isLink_iff e.property).mpr hlink
            rw [deleteVerts_isLink, mem_singleton_iff] at hdel
            rw [edgeSet_deleteVerts, mem_ofPred_eq]
            refine ⟨_, _, φ.toGraphIso.map_isLink hlink,
              fun hEq ↦ hdel.2.1 (congrArg Subtype.val (φ.equivV.injective (Subtype.ext hEq))),
              fun hEq ↦ hdel.2.2 (congrArg Subtype.val (φ.equivV.injective (Subtype.ext hEq)))⟩⟩
          invFun := fun e' ↦
            ⟨(φ.equivE.symm ⟨e'.val, Graph.deleteVerts_le.edgeSet_mono e'.property⟩).val, by
            have hlink := M₂.orient.isLink ⟨e'.val, Graph.deleteVerts_le.edgeSet_mono e'.property⟩
            have hdel := (Graph.deleteVerts_le.isLink_iff e'.property).mpr hlink
            rw [deleteVerts_isLink, mem_singleton_iff] at hdel
            rw [edgeSet_deleteVerts, mem_ofPred_eq]
            refine ⟨_, _, φ.symm.toGraphIso.map_isLink hlink,
              fun hEq ↦ hdel.2.1 (congrArg Subtype.val
                ((Equiv.symm_apply_eq φ.equivV).mp (Subtype.ext hEq))),
              fun hEq ↦ hdel.2.2 (congrArg Subtype.val
                ((Equiv.symm_apply_eq φ.equivV).mp (Subtype.ext hEq)))⟩⟩
          left_inv := fun _ ↦ Subtype.ext (by simp)
          right_inv := fun _ ↦ Subtype.ext (by simp) }
      map_isLink_iff := fun e x y ↦ by
        have hx : x.val ∈ V(M₁.graph) ∧ x.val ≠ v₀ := by
          simpa [vertexSet_deleteVerts] using x.property
        have hy : y.val ∈ V(M₁.graph) ∧ y.val ≠ v₀ := by
          simpa [vertexSet_deleteVerts] using y.property
        change (M₂.graph.deleteVerts {↑(φ.equivV ⟨v₀, hv₀⟩)}).IsLink
            (φ.equivE ⟨e.val, Graph.deleteVerts_le.edgeSet_mono e.property⟩).val
            (φ.equivV ⟨x.val, Graph.deleteVerts_le.vertexSet_mono x.property⟩).val
            (φ.equivV ⟨y.val, Graph.deleteVerts_le.vertexSet_mono y.property⟩).val ↔
          (M₁.graph.deleteVerts {v₀}).IsLink e.val x.val y.val
        rw [deleteVerts_isLink, deleteVerts_isLink, mem_singleton_iff, mem_singleton_iff]
        have hl := φ.toGraphIso.map_isLink_iff ⟨e.val, Graph.deleteVerts_le.edgeSet_mono e.property⟩
          ⟨x.val, hx.1⟩ ⟨y.val, hy.1⟩
        simp only [toGraphIso_edgeEquiv, toGraphIso_vertexEquiv] at hl
        refine ⟨fun h ↦ ⟨hl.mp h.1, hx.2, hy.2⟩, fun h ↦ ⟨hl.mpr h.1, fun hEq ↦ hx.2 ?_,
          fun hEq ↦ hy.2 ?_⟩⟩ <;>
          exact congrArg Subtype.val (φ.equivV.injective (Subtype.ext hEq)) }
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Restrict `φ : M₁.Iso M₂` to `(M₁.deleteEdge e.1).Iso (M₂.deleteEdge (φ.equivE e).1)`. -/
def deleteEdgeIso (φ : M₁.Iso M₂) (e : E(M₁.graph)) :
    (M₁.deleteEdge e.val).Iso (M₂.deleteEdge (φ.equivE e).val) :=
  φ.mkSubgraphIso Graph.deleteEdges_le Graph.deleteEdges_le
    { vertexEquiv :=
        { toFun := fun v ↦ ⟨(φ.equivV ⟨v.val, Graph.deleteEdges_le.vertexSet_mono v.property⟩).val,
            (φ.equivV ⟨v.val, Graph.deleteEdges_le.vertexSet_mono v.property⟩).property⟩
          invFun := fun w ↦
            ⟨(φ.equivV.symm ⟨w.val, Graph.deleteEdges_le.vertexSet_mono w.property⟩).val,
            (φ.equivV.symm ⟨w.val, Graph.deleteEdges_le.vertexSet_mono w.property⟩).property⟩
          left_inv := fun _ ↦ Subtype.ext (by simp)
          right_inv := fun _ ↦ Subtype.ext (by simp) }
      edgeEquiv :=
        { toFun := fun f ↦ ⟨(φ.equivE ⟨f.val, Graph.deleteEdges_le.edgeSet_mono f.property⟩).val, by
            have hf : f.val ∈ E(M₁.graph) ∧ f.val ≠ e.val := by
              simpa [edgeSet_deleteEdges] using f.property
            rw [edgeSet_deleteEdges M₂.graph, mem_sdiff, mem_singleton_iff]
            exact ⟨(φ.equivE ⟨f.val, hf.1⟩).property, fun hEq ↦ hf.2 (congrArg Subtype.val
              (φ.equivE.injective (Subtype.ext hEq)))⟩⟩
          invFun := fun f' ↦
            ⟨(φ.equivE.symm ⟨f'.val, Graph.deleteEdges_le.edgeSet_mono f'.property⟩).val, by
            have hf' : f'.val ∈ E(M₂.graph) ∧ f'.val ≠ (φ.equivE e).val := by
              simpa [edgeSet_deleteEdges] using f'.property
            rw [edgeSet_deleteEdges M₁.graph, mem_sdiff, mem_singleton_iff]
            exact ⟨(φ.equivE.symm ⟨f'.val, hf'.1⟩).property, fun hEq ↦ hf'.2 (congrArg Subtype.val
              ((Equiv.symm_apply_eq φ.equivE).mp (Subtype.ext hEq)))⟩⟩
          left_inv := fun _ ↦ Subtype.ext (by simp)
          right_inv := fun _ ↦ Subtype.ext (by simp) }
      map_isLink_iff := fun f x y ↦ by
        have hf : f.val ∈ E(M₁.graph) ∧ f.val ≠ e.val := by
          simpa [edgeSet_deleteEdges] using f.property
        change (M₂.graph.deleteEdges {↑(φ.equivE e)}).IsLink
            (φ.equivE ⟨f.val, Graph.deleteEdges_le.edgeSet_mono f.property⟩).val
            (φ.equivV ⟨x.val, Graph.deleteEdges_le.vertexSet_mono x.property⟩).val
            (φ.equivV ⟨y.val, Graph.deleteEdges_le.vertexSet_mono y.property⟩).val ↔
          (M₁.graph.deleteEdges {e.val}).IsLink f.val x.val y.val
        rw [deleteEdges_isLink, deleteEdges_isLink, mem_singleton_iff, mem_singleton_iff]
        have hl := φ.toGraphIso.map_isLink_iff ⟨f.val, hf.1⟩
          ⟨x.val, Graph.deleteEdges_le.vertexSet_mono x.property⟩
          ⟨y.val, Graph.deleteEdges_le.vertexSet_mono y.property⟩
        simp only [toGraphIso_edgeEquiv, toGraphIso_vertexEquiv] at hl
        exact ⟨fun h ↦ ⟨hl.mp h.1, hf.2⟩, fun h ↦ ⟨hl.mpr h.1, fun hEq ↦ hf.2 (congrArg Subtype.val
          (φ.equivE.injective (Subtype.ext hEq)))⟩⟩ }
    (fun _ ↦ rfl) (fun _ ↦ rfl)

theorem deleteVertexIso_equivV_coe (φ : M₁.Iso M₂) {v₀ : α₁} (hv₀ : v₀ ∈ V(M₁.graph))
    (v : V((M₁.deleteVertex v₀).graph)) : ((φ.deleteVertexIso hv₀).equivV v : α₂) =
      (φ.equivV ⟨v.val, Graph.deleteVerts_le.vertexSet_mono v.property⟩).val := rfl

theorem deleteEdgeIso_equivV_coe (φ : M₁.Iso M₂) (e : E(M₁.graph))
    (v : V((M₁.deleteEdge e.val).graph)) : ((φ.deleteEdgeIso e).equivV v : α₂) =
      (φ.equivV ⟨v.val, Graph.deleteEdges_le.vertexSet_mono v.property⟩).val := rfl

private lemma iso_tail_eq_of_eq (φ : M₁.Iso M₂) {v₀ : α₁} (hv₀ : v₀ ∈ V(M₁.graph))
    {e : E(M₁.graph)} {v : V(M₁.graph)} (hv : v.val = v₀)
    (hmap : M₂.orient.tail (φ.equivE e) = φ.equivV v) :
    (M₂.orient.tail (φ.equivE e)).val = (φ.equivV ⟨v₀, hv₀⟩).val := by
  rw [hmap]; exact congrArg Subtype.val (congrArg φ.equivV (Subtype.ext hv))

private lemma iso_tail_ne_of_ne (φ : M₁.Iso M₂) {v₀ : α₁} (hv₀ : v₀ ∈ V(M₁.graph))
    {e : E(M₁.graph)} {v : V(M₁.graph)} (hv : v.val ≠ v₀)
    (hmap : M₂.orient.tail (φ.equivE e) = φ.equivV v) :
    (M₂.orient.tail (φ.equivE e)).val ≠ (φ.equivV ⟨v₀, hv₀⟩).val := fun hEq ↦ by
  rw [hmap] at hEq; exact hv (congrArg Subtype.val (φ.equivV.injective (Subtype.ext hEq)))

/-- Gain-multigraph isomorphisms commute with `otherEnd` for edges incident to `v₀`. -/
theorem otherEnd_eq (φ : M₁.Iso M₂) {v₀ : α₁} (hv₀ : v₀ ∈ V(M₁.graph)) {e : E(M₁.graph)}
    (hinc : M₁.graph.Inc e.val v₀) :
    M₂.otherEnd (φ.equivV ⟨v₀, hv₀⟩).val (φ.equivE e) = φ.equivV (M₁.otherEnd v₀ e) := by
  have ht := φ.map_tail e; have hh := φ.map_head e
  have hinc_ends : (M₁.orient.tail e).val = v₀ ∨ (M₁.orient.head e).val = v₀ :=
    (hinc.eq_or_eq_of_isLink (M₁.orient.isLink e)).imp Eq.symm Eq.symm
  cases hfl : φ.flip e <;> simp only [hfl, Bool.false_eq_true, ↓reduceIte] at ht hh
  · by_cases ht₁ : (M₁.orient.tail e).val = v₀
    · rw [M₂.otherEnd_of_tail_eq (φ.iso_tail_eq_of_eq hv₀ ht₁ ht), M₁.otherEnd_of_tail_eq ht₁, hh]
    · rw [M₂.otherEnd_of_tail_ne (φ.iso_tail_ne_of_ne hv₀ ht₁ ht), M₁.otherEnd_of_tail_ne ht₁, ht]
  · by_cases hloop : M₁.orient.tail e = M₁.orient.head e
    · have ht₁ : (M₁.orient.tail e).val = v₀ :=
        hinc_ends.elim id (fun h ↦ (congrArg Subtype.val hloop).trans h)
      have hh' := hh.trans (congrArg φ.equivV hloop.symm)
      rw [M₂.otherEnd_of_tail_eq (φ.iso_tail_eq_of_eq hv₀ ht₁ hh'),
        M₁.otherEnd_of_tail_eq ht₁, ht, hloop]
    · by_cases ht₁ : (M₁.orient.tail e).val = v₀
      · have hh₁ : (M₁.orient.head e).val ≠ v₀ := fun hEq ↦ hloop (Subtype.ext (ht₁.trans hEq.symm))
        rw [M₂.otherEnd_of_tail_ne (φ.iso_tail_ne_of_ne hv₀ hh₁ hh), M₁.otherEnd_of_tail_eq ht₁, hh]
      · have hh₁ : (M₁.orient.head e).val = v₀ := hinc_ends.resolve_left ht₁
        rw [M₂.otherEnd_of_tail_eq (φ.iso_tail_eq_of_eq hv₀ hh₁ hh), M₁.otherEnd_of_tail_ne ht₁, ht]

/-- Gain-multigraph isomorphisms preserve `outwardGain` for non-loop edges incident to `v₀`. -/
theorem outwardGain_eq (φ : M₁.Iso M₂) {v₀ : α₁} (hv₀ : v₀ ∈ V(M₁.graph)) {e : E(M₁.graph)}
    (hinc : M₁.graph.Inc e.val v₀) (hnl : ¬ M₁.graph.IsLoopAt e.val v₀) :
    M₂.outwardGain (φ.equivV ⟨v₀, hv₀⟩).val (φ.equivE e) = M₁.outwardGain v₀ e := by
  have ht := φ.map_tail e; have hh := φ.map_head e; have hg := φ.map_gain e
  have hloop : M₁.orient.tail e ≠ M₁.orient.head e := fun hEq ↦ by
    have hlink := M₁.orient.isLink e
    rcases hinc.eq_or_eq_of_isLink hlink with h | h
    · rw [← hEq, ← h] at hlink; exact hnl hlink
    · rw [hEq, ← h] at hlink; exact hnl hlink
  have hinc_ends : (M₁.orient.tail e).val = v₀ ∨ (M₁.orient.head e).val = v₀ :=
    (hinc.eq_or_eq_of_isLink (M₁.orient.isLink e)).imp Eq.symm Eq.symm
  cases hfl : φ.flip e <;> simp only [hfl, Bool.false_eq_true, ↓reduceIte] at ht hh hg
  · by_cases ht₁ : (M₁.orient.tail e).val = v₀
    · rw [M₂.outwardGain_of_tail_eq (φ.iso_tail_eq_of_eq hv₀ ht₁ ht),
        M₁.outwardGain_of_tail_eq ht₁, hg]
    · rw [M₂.outwardGain_of_tail_ne (φ.iso_tail_ne_of_ne hv₀ ht₁ ht),
        M₁.outwardGain_of_tail_ne ht₁, hg]
  · by_cases ht₁ : (M₁.orient.tail e).val = v₀
    · have hh₁ : (M₁.orient.head e).val ≠ v₀ := fun hEq ↦ hloop (Subtype.ext (ht₁.trans hEq.symm))
      rw [M₂.outwardGain_of_tail_ne (φ.iso_tail_ne_of_ne hv₀ hh₁ hh),
        M₁.outwardGain_of_tail_eq ht₁, ← hg]
    · have hh₁ : (M₁.orient.head e).val = v₀ := hinc_ends.resolve_left ht₁
      rw [M₂.outwardGain_of_tail_eq (φ.iso_tail_eq_of_eq hv₀ hh₁ hh),
        M₁.outwardGain_of_tail_ne ht₁, ← hg, inv_inv]

end Iso

section SplitTight

variable {α : Type u} {β : Type v} {Γ : Type w} [Group Γ]

/-- A gain multigraph `M` is `χ`-split-tight (for `χ : Γ →* ℤˣ`) if `M.graph` is `(2, 1)`-tight,
every `χ`-balanced subgraph is `(2, 2)`-sparse, and every balanced subgraph is `(2, 3)`-sparse. -/
def IsSplitTight (χ : Γ →* ℤˣ) (M : GainGraph α β Γ) : Prop :=
  M.graph.IsKLTight 2 1 ∧
    (∀ ⦃H : Graph α β⦄ (hHM : H ≤ M.graph), (M.restrictSubgraph hHM).IsHomBalanced χ →
      H.IsKLSparse 2 2) ∧
    (∀ ⦃H : Graph α β⦄ (hHM : H ≤ M.graph), (M.restrictSubgraph hHM).IsBalanced →
      H.IsKLSparse 2 3)

/-- Definitional unfolding of `Graph.GainGraph.IsSplitTight`. -/
theorem isSplitTight_def (χ : Γ →* ℤˣ) (M : GainGraph α β Γ) :
    M.IsSplitTight χ = (M.graph.IsKLTight 2 1 ∧
      (∀ ⦃H : Graph α β⦄ (hHM : H ≤ M.graph), (M.restrictSubgraph hHM).IsHomBalanced χ →
        H.IsKLSparse 2 2) ∧
      (∀ ⦃H : Graph α β⦄ (hHM : H ≤ M.graph), (M.restrictSubgraph hHM).IsBalanced →
        H.IsKLSparse 2 3)) := rfl

@[simp, grind =] theorem isSplitTight_iff (χ : Γ →* ℤˣ) (M : GainGraph α β Γ) :
    M.IsSplitTight χ ↔ M.graph.IsKLTight 2 1 ∧
      (∀ ⦃H : Graph α β⦄ (hHM : H ≤ M.graph), (M.restrictSubgraph hHM).IsHomBalanced χ →
        H.IsKLSparse 2 2) ∧
      (∀ ⦃H : Graph α β⦄ (hHM : H ≤ M.graph), (M.restrictSubgraph hHM).IsBalanced →
        H.IsKLSparse 2 3) := Iff.rfl

/-- Split-tightness of `M` agrees with split-tightness of `M.toLabelledGraph`. -/
theorem isSplitTight_iff_toLabelledGraph (χ : Γ →* ℤˣ) (M : GainGraph α β Γ) :
    M.IsSplitTight χ ↔ M.toLabelledGraph.IsSplitTight χ := by
  simp only [isSplitTight_iff, LabelledGraph.isSplitTight_iff, toLabelledGraph_graph,
    toLabelledGraph_restrictSubgraph, isHomBalanced_toLabelledGraph_iff,
    isBalanced_toLabelledGraph_iff]

private lemma isSplitTight_imp {α₁ β₁ α₂ β₂ : Type*} {M₁ : GainGraph α₁ β₁ Γ}
    {M₂ : GainGraph α₂ β₂ Γ} (χ : Γ →* ℤˣ) (ψ : M₁.Iso M₂) (h₁ : M₁.IsSplitTight χ) :
    M₂.IsSplitTight χ := by
  refine ⟨ψ.toGraphIso.isKLTight_iff.mp h₁.1, fun HB hHB hbal ↦ ?_, fun HB hHB hbal ↦ ?_⟩
  · have hHA := ψ.symm.toGraphIso.mapSubgraph_le ⟨HB, hHB⟩
    have hbalA := ((ψ.symm.restrictSubgraphIso hHB).isHomBalanced_iff χ).mp hbal
    exact (ψ.symm.toGraphIso.subgraphIso ⟨HB, hHB⟩).isKLSparse_iff.mpr (h₁.2.1 hHA hbalA)
  · have hHA := ψ.symm.toGraphIso.mapSubgraph_le ⟨HB, hHB⟩
    have hbalA := (ψ.symm.restrictSubgraphIso hHB).isBalanced_iff.mp hbal
    exact (ψ.symm.toGraphIso.subgraphIso ⟨HB, hHB⟩).isKLSparse_iff.mpr (h₁.2.2 hHA hbalA)

/-- Gain-multigraph isomorphisms preserve `IsSplitTight`. -/
theorem Iso.isSplitTight_iff {α₁ : Type u} {β₁ : Type v} {α₂ : Type u'} {β₂ : Type v'}
    {M₁ : GainGraph α₁ β₁ Γ} {M₂ : GainGraph α₂ β₂ Γ} (χ : Γ →* ℤˣ) (φ : M₁.Iso M₂) :
    M₁.IsSplitTight χ ↔ M₂.IsSplitTight χ := ⟨isSplitTight_imp χ φ, isSplitTight_imp χ φ.symm⟩

/-- Characterization of split-tightness on `1` vertex: `M` is `χ`-split-tight iff `M` is a
single-loop bouquet whose loop gain satisfies `χ (M.gain l) ≠ 1`. -/
theorem isSplitTight_iff_of_ncard_vertexSet_eq_one (χ : Γ →* ℤˣ) (M : GainGraph α β Γ)
    (hV : V(M.graph).ncard = 1) :
    M.IsSplitTight χ ↔
      ∃ (v : α) (l : E(M.graph)),
        V(M.graph) = {v} ∧ E(M.graph) = {l.val} ∧ M.graph.IsLoopAt l.val v ∧ χ (M.gain l) ≠ 1 := by
  constructor
  · intro hM
    obtain ⟨v, e, hv, he, hl⟩ := hM.1.bouquet_of_ncard_eq_one_of_two_one hV
    have heM : e ∈ E(M.graph) := he ▸ mem_singleton e
    let l : E(M.graph) := ⟨e, heM⟩
    refine ⟨v, l, hv, he, hl, fun h1 ↦ ?_⟩
    have hbal : (M.restrictSubgraph le_rfl).IsHomBalanced χ := by
      rw [restrictSubgraph_rfl, isHomBalanced_iff_exists_potential]
      exact ⟨fun _ ↦ 1, fun f ↦ by
        have hf : f = l := Subtype.ext (mem_singleton_iff.mp (by rw [← he]; exact f.property))
        rw [hf, h1]; simp⟩
    have hle := (hM.2.1 le_rfl hbal).ncard_edgeSet_add_le_of_nonempty ⟨e, heM⟩
    have hE : E(M.graph).ncard = 1 := by rw [he, ncard_singleton]
    omega
  · rintro ⟨v, l, hv, he, hl, hχ⟩
    have h21 : M.graph.IsKLTight 2 1 := by
      let Φ : M.graph.Iso (Graph.bouquet (0 : Fin 1) ({0} : Set (Fin 1))) :=
        { vertexEquiv :=
            { toFun := fun _ ↦ ⟨0, by simp⟩, invFun := fun _ ↦ ⟨v, hv ▸ mem_singleton v⟩
              left_inv := fun x ↦
                Subtype.ext (mem_singleton_iff.mp (by rw [← hv]; exact x.property)).symm
              right_inv := fun _ ↦ Subtype.ext (Subsingleton.elim _ _) }
          edgeEquiv :=
            { toFun := fun _ ↦ ⟨0, by simp⟩, invFun := fun _ ↦ l
              left_inv := fun f ↦
                Subtype.ext (mem_singleton_iff.mp (by rw [← he]; exact f.property)).symm
              right_inv := fun _ ↦ Subtype.ext (Subsingleton.elim _ _) }
          map_isLink_iff := fun f x y ↦ by
            have hf : f = l := Subtype.ext (mem_singleton_iff.mp (by rw [← he]; exact f.property))
            have hx : x.val = v := mem_singleton_iff.mp (by rw [← hv]; exact x.property)
            have hy : y.val = v := mem_singleton_iff.mp (by rw [← hv]; exact y.property)
            simp [hf, hx, hy, hl] }
      exact Φ.isKLTight_iff.mpr Graph.isKLTight_two_one_bouquet_singleton
    have hnot_l : ∀ ⦃H : Graph α β⦄ (hHM : H ≤ M.graph),
        (M.restrictSubgraph hHM).IsHomBalanced χ → l.val ∉ E(H) := by
      intro H hHM hbal hlH
      let u : V((M.restrictSubgraph hHM).graph) := ⟨v, ((hHM.isLink_iff hlH).mpr hl).left_mem⟩
      let lH : E((M.restrictSubgraph hHM).graph) := ⟨l.val, hlH⟩
      let ar : @Quiver.Hom (M.restrictSubgraph hHM).toSerreGraph.V
          (M.restrictSubgraph hHM).toSerreGraph.toQuiver u u :=
        ⟨(lH, true),
          Subtype.ext (by
            change ((M.restrictSubgraph hHM).orient.tail lH : α) = v
            rw [coe_restrictSubgraph_tail]
            exact mem_singleton_iff.mp (by rw [← hv]; exact (M.orient.tail _).property)),
          Subtype.ext (by
            change ((M.restrictSubgraph hHM).orient.head lH : α) = v
            rw [coe_restrictSubgraph_head]
            exact mem_singleton_iff.mp (by rw [← hv]; exact (M.orient.head _).property))⟩
      have hloop1 := ((M.restrictSubgraph hHM).isHomBalanced_iff_forall_closed_path χ).mp
        hbal u ar.toPath
      have hwalk : (M.restrictSubgraph hHM).walkGain ar.toPath = M.gain l := by
        rw [walkGain_def, (M.restrictSubgraph hHM).toSerreGraph.pathGain_toPath]
        exact congrArg M.gain (Subtype.ext rfl)
      exact hχ (hwalk ▸ hloop1)
    have hsp_empty : ∀ ⦃H : Graph α β⦄ (hHM : H ≤ M.graph) (k s : ℕ), l.val ∉ E(H) →
        H.IsKLSparse k s := by
      intro H hHM k s hlH
      have hE0 : E(H) = ∅ := eq_empty_of_forall_notMem fun f hf ↦
        hlH ((mem_singleton_iff.mp (he ▸ hHM.edgeSet_mono hf)) ▸ hf)
      rw [isKLSparse_iff, isKLSparseSet_iff]
      refine ⟨h21.isKLSparse.finite_vertexSet.subset hHM.vertexSet_mono, hE0 ▸ empty_subset _,
        hE0 ▸ finite_empty, fun F' hF' hne ↦ ?_⟩
      rw [hE0] at hF'; exact (not_nonempty_empty (eq_empty_of_subset hF' rfl ▸ hne)).elim
    refine ⟨h21, fun H hHM hbal ↦ hsp_empty hHM 2 2 (hnot_l hHM hbal),
      fun H hHM hbal ↦ hsp_empty hHM 2 3 (hnot_l hHM (hbal.isHomBalanced χ))⟩

/-- A `χ`-split-tight gain multigraph `M` has a single vertex if and only if it is a single-loop
bouquet with `χ (M.gain l) ≠ 1`. -/
theorem IsSplitTight.bouquet_iff {χ : Γ →* ℤˣ} {M : GainGraph α β Γ} (hM : M.IsSplitTight χ) :
    V(M.graph).ncard = 1 ↔
      ∃ (v : α) (l : E(M.graph)),
        V(M.graph) = {v} ∧ E(M.graph) = {l.val} ∧ M.graph.IsLoopAt l.val v ∧ χ (M.gain l) ≠ 1 :=
  ⟨fun hV ↦ (isSplitTight_iff_of_ncard_vertexSet_eq_one χ M hV).mp hM,
    fun ⟨_, _, hv, _⟩ ↦ by rw [hv, ncard_singleton]⟩

end SplitTight

end GainGraph

theorem LabelledGraph.isSplitTight_toGainGraphOfIsSplitTight
    {α : Type u} {β : Type v} {Γ : Type w} [Group Γ] (L : LabelledGraph α β Γ)
    {χ : Γ →* ℤˣ} (hL : L.IsSplitTight χ) :
    (L.toGainGraphOfIsSplitTight hL).IsSplitTight χ := by
  rwa [GainGraph.isSplitTight_iff_toLabelledGraph, toGainGraphOfIsSplitTight_toLabelledGraph]

namespace GainGraph

/-! ### Split-Tightness Forcing and Reduction Counting Lemmas -/

section SplitForcing

variable {α : Type u} {β : Type v} {Γ : Type w} [Group Γ]

/-- Every `χ`-split-tight gain multigraph has a connected underlying multigraph. -/
theorem IsSplitTight.connected {χ : Γ →* ℤˣ} {M : GainGraph α β Γ} (hM : M.IsSplitTight χ) :
    M.graph.Connected := hM.1.connected_two_one

/-- Every `χ`-split-tight gain multigraph has at least `1` vertex. -/
theorem IsSplitTight.one_le_ncard_vertexSet {χ : Γ →* ℤˣ} {M : GainGraph α β Γ}
    (hM : M.IsSplitTight χ) : 1 ≤ V(M.graph).ncard := hM.1.one_le_ncard_vertexSet_of_two_one

/-- On at least `2` vertices, every actual vertex of a `χ`-split-tight gain multigraph has degree
at least `2`. -/
theorem IsSplitTight.two_le_degree {χ : Γ →* ℤˣ} {M : GainGraph α β Γ} (hM : M.IsSplitTight χ)
    (hV : 2 ≤ V(M.graph).ncard) {v : α} (hv : v ∈ V(M.graph)) : 2 ≤ M.graph.degree v :=
  hM.1.two_le_degree_of_two_one hV hv

/-- Every `χ`-split-tight gain multigraph on at least `2` vertices has a vertex of degree `2` or
`3`. -/
theorem IsSplitTight.exists_degree_two_or_three {χ : Γ →* ℤˣ} {M : GainGraph α β Γ}
    (hM : M.IsSplitTight χ) (hV : 2 ≤ V(M.graph).ncard) :
    ∃ v ∈ V(M.graph), M.graph.degree v = 2 ∨ M.graph.degree v = 3 :=
  hM.1.exists_degree_two_or_three_of_two_one hV

/-- Split-tightness forcing (`χ`-balance obstruction): any subgraph `H ≤ M.graph` of a
`χ`-split-tight gain multigraph attaining `|E(H)| + 1 = 2 * |V(H)|` cannot be `χ`-balanced. -/
theorem IsSplitTight.not_isHomBalanced_of_ncard_eq {χ : Γ →* ℤˣ} {M : GainGraph α β Γ}
    (hM : M.IsSplitTight χ) {H : Graph α β} (hHM : H ≤ M.graph)
    (hcnt : E(H).ncard + 1 = 2 * V(H).ncard) : ¬ (M.restrictSubgraph hHM).IsHomBalanced χ := by
  intro hbal
  have hEne : E(H).Nonempty :=
    (ncard_pos (hM.1.isKLSparse.finite_edgeSet.subset hHM.edgeSet_mono)).mp (by omega)
  have hle := (hM.2.1 hHM hbal).ncard_edgeSet_add_le_of_nonempty hEne; omega

/-- Split-tightness forcing (balance obstruction): any subgraph `H ≤ M.graph` of a
`χ`-split-tight gain multigraph with `E(H).Nonempty` and `¬ (|E(H)| + 2 ≤ 2 * |V(H)|)` cannot
be balanced. -/
theorem IsSplitTight.not_isBalanced_of_ncard_eq {χ : Γ →* ℤˣ} {M : GainGraph α β Γ}
    (hM : M.IsSplitTight χ) {H : Graph α β} (hHM : H ≤ M.graph) (hEne : E(H).Nonempty)
    (hcnt : ¬ E(H).ncard + 2 ≤ 2 * V(H).ncard) : ¬ (M.restrictSubgraph hHM).IsBalanced :=
  fun hbal ↦ hcnt (by have hle := (hM.2.2 hHM hbal).ncard_edgeSet_add_le_of_nonempty hEne; omega)

/-- Any subgraph `H ≤ M.graph` of a `χ`-split-tight gain multigraph satisfying
`|E(H)| + 1 = 2 * |V(H)|` is itself `χ`-split-tight. -/
theorem IsSplitTight.isSplitTight_restrictSubgraph_of_ncard_eq {χ : Γ →* ℤˣ}
    {M : GainGraph α β Γ} (hM : M.IsSplitTight χ) {H : Graph α β} (hHM : H ≤ M.graph)
    (hcnt : E(H).ncard + 1 = 2 * V(H).ncard) : (M.restrictSubgraph hHM).IsSplitTight χ :=
  ⟨Graph.isKLTight_iff.mpr ⟨hM.1.isKLSparse.mono_le hHM, hcnt⟩,
    fun _ hKH hbal ↦ hM.2.1 (hKH.trans hHM) (by
      rwa [← GainGraph.restrictSubgraph_restrictSubgraph M hHM hKH]),
    fun _ hKH hbal ↦ hM.2.2 (hKH.trans hHM) (by
      rwa [← GainGraph.restrictSubgraph_restrictSubgraph M hHM hKH])⟩

/-- In a `χ`-split-tight gain multigraph on at least `2` vertices, any degree-`2` vertex `v₀`
has no incident loops, has `incidenceCount v₀ = 2`, and `M.deleteVertex v₀` remains
`χ`-split-tight with `|E(M - v₀)| + 1 = 2 * |V(M - v₀)|`. -/
theorem IsSplitTight.isSplitTight_deleteVertex_of_degree_two {χ : Γ →* ℤˣ}
    {M : GainGraph α β Γ} (hM : M.IsSplitTight χ) (hV : 2 ≤ V(M.graph).ncard)
    {v₀ : α} (hv₀ : v₀ ∈ V(M.graph)) (hd : M.graph.degree v₀ = 2) :
    M.graph.loopSet v₀ = ∅ ∧ M.graph.incidenceCount v₀ = 2 ∧
      E((M.deleteVertex v₀).graph).ncard + 1 = 2 * V((M.deleteVertex v₀).graph).ncard ∧
      (M.deleteVertex v₀).IsSplitTight χ := by
  have hVfin := hM.1.isKLSparse.finite_vertexSet; have hEfin := hM.1.isKLSparse.finite_edgeSet
  have hloop : M.graph.loopSet v₀ = ∅ := eq_empty_of_forall_notMem fun e he ↦
    hM.1.not_isLoopAt_of_degree_two_of_two_one hV hv₀ hd ((mem_loopSet v₀ e).mp he)
  have hdeg := M.graph.degree_eq_incidenceCount_add_ncard_loopSet
    (hEfin.subset (M.graph.incidenceSet_subset_edgeSet v₀))
  rw [hloop, ncard_empty, add_zero] at hdeg
  have := ncard_vertexSet_deleteVerts_singleton hv₀ hVfin
  have := M.graph.ncard_edgeSet_deleteVerts_singleton_add_incidenceCount v₀ hEfin
  have := hM.1.ncard_edgeSet_add_eq
  have hcnt : E((M.deleteVertex v₀).graph).ncard + 1 =
      2 * V((M.deleteVertex v₀).graph).ncard := by simp only [deleteVertex_graph]; omega
  exact ⟨hloop, hdeg ▸ hd, hcnt,
    hM.isSplitTight_restrictSubgraph_of_ncard_eq Graph.deleteVerts_le hcnt⟩

/-- In a `χ`-split-tight gain multigraph, any degree-`3` vertex `v₀` incident to a loop `l` has
`loopSet v₀ = {l.1}`, `incidenceCount v₀ = 2`, `χ (M.gain l) ≠ 1`, and `M.deleteVertex v₀`
remains `χ`-split-tight with `|E(M - v₀)| + 1 = 2 * |V(M - v₀)|`. -/
theorem IsSplitTight.isSplitTight_deleteVertex_of_degree_three_loop {χ : Γ →* ℤˣ}
    {M : GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ : α} (hv₀ : v₀ ∈ V(M.graph)) (hd : M.graph.degree v₀ = 3)
    {l : E(M.graph)} (hl : M.graph.IsLoopAt l.val v₀) :
    M.graph.loopSet v₀ = {l.val} ∧ M.graph.incidenceCount v₀ = 2 ∧ χ (M.gain l) ≠ 1 ∧
      E((M.deleteVertex v₀).graph).ncard + 1 = 2 * V((M.deleteVertex v₀).graph).ncard ∧
      (M.deleteVertex v₀).IsSplitTight χ := by
  have hVfin := hM.1.isKLSparse.finite_vertexSet; have hEfin := hM.1.isKLSparse.finite_edgeSet
  have hinc_fin := hEfin.subset (M.graph.incidenceSet_subset_edgeSet v₀)
  have hdeg_nonloop := M.graph.degree_eq_nonloopIncidenceCount_add_two_mul hinc_fin
  have hdeg_inc := M.graph.degree_eq_incidenceCount_add_ncard_loopSet hinc_fin
  have hloop_pos : 1 ≤ (M.graph.loopSet v₀).ncard :=
    (ncard_pos (hinc_fin.subset (M.graph.loopSet_subset_incidenceSet v₀))).mpr ⟨l.val, hl⟩
  obtain ⟨l₀, hl₀⟩ := ncard_eq_one.mp (by omega : (M.graph.loopSet v₀).ncard = 1)
  have hloop_set : M.graph.loopSet v₀ = {l.val} :=
    (mem_singleton_iff.mp (hl₀ ▸ (mem_loopSet v₀ l.val).mpr hl)) ▸ hl₀
  have hinc_cnt : M.graph.incidenceCount v₀ = 2 := by omega
  have := ncard_vertexSet_deleteVerts_singleton hv₀ hVfin
  have := M.graph.ncard_edgeSet_deleteVerts_singleton_add_incidenceCount v₀ hEfin
  have := hM.1.ncard_edgeSet_add_eq
  have hcnt : E((M.deleteVertex v₀).graph).ncard + 1 =
      2 * V((M.deleteVertex v₀).graph).ncard := by simp only [deleteVertex_graph]; omega
  have hχ : χ (M.gain l) ≠ 1 := by
    intro h1; let H : Graph α β := Graph.bouquet v₀ {l.val}
    have hHM : H ≤ M.graph :=
      { vertexSet_mono := by rw [vertexSet_bouquet, singleton_subset_iff]; exact hv₀
        isLink_mono := fun f a b hf ↦ by
          rw [bouquet_isLink, mem_singleton_iff] at hf; rcases hf with ⟨rfl, rfl, rfl⟩; exact hl }
    have hbal : (M.restrictSubgraph hHM).IsHomBalanced χ := by
      rw [isHomBalanced_iff_exists_potential]
      refine ⟨fun _ ↦ 1, fun f ↦ ?_⟩
      have hf : Set.inclusion hHM.edgeSet_mono f = l :=
        Subtype.ext (mem_singleton_iff.mp (by simpa [H] using f.property))
      change χ (M.gain (Set.inclusion hHM.edgeSet_mono f)) = _; rw [hf, h1]; simp
    have hle := (hM.2.1 hHM hbal).ncard_edgeSet_add_le_of_nonempty ⟨l.val, by simp [H]⟩
    have hVH : V(H).ncard = 1 := by simp [H]
    have hEH : E(H).ncard = 1 := by simp [H]
    omega
  exact ⟨hloop_set, hinc_cnt, hχ, hcnt,
    hM.isSplitTight_restrictSubgraph_of_ncard_eq Graph.deleteVerts_le hcnt⟩

/-- In a `χ`-split-tight gain multigraph, any loopless degree-`3` vertex `v₀` has
`incidenceCount v₀ = 3`, and deleting `v₀` while adding a fresh edge `eNew` between vertices
`v₁, v₂ ∈ V(M.graph.deleteVerts {v₀})` preserves the `(2, 1)`-edge count `|E| + 1 = 2 * |V|`. -/
theorem IsSplitTight.ncard_edgeSet_deleteVertexAddEdge_add_eq_of_degree_three_loopless
    {χ : Γ →* ℤˣ} {M : GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ : α} (hv₀ : v₀ ∈ V(M.graph)) (hd : M.graph.degree v₀ = 3)
    (hloop : M.graph.loopSet v₀ = ∅) {eNew : β} {v₁ v₂ : α}
    (he : eNew ∉ E(M.graph.deleteVerts {v₀})) (hv₁ : v₁ ∈ V(M.graph.deleteVerts {v₀}))
    (hv₂ : v₂ ∈ V(M.graph.deleteVerts {v₀})) :
    M.graph.incidenceCount v₀ = 3 ∧
      E(M.graph.deleteVertexAddEdge v₀ eNew v₁ v₂ he hv₁ hv₂).ncard + 1 =
        2 * V(M.graph.deleteVertexAddEdge v₀ eNew v₁ v₂ he hv₁ hv₂).ncard := by
  have hVfin := hM.1.isKLSparse.finite_vertexSet; have hEfin := hM.1.isKLSparse.finite_edgeSet
  have hdeg := M.graph.degree_eq_incidenceCount_add_ncard_loopSet
    (hEfin.subset (M.graph.incidenceSet_subset_edgeSet v₀))
  rw [hloop, ncard_empty, add_zero] at hdeg
  have := ncard_vertexSet_deleteVerts_singleton hv₀ hVfin
  have := M.graph.ncard_edgeSet_deleteVerts_singleton_add_incidenceCount v₀ hEfin
  have := M.graph.ncard_vertexSet_deleteVertexAddEdge he hv₁ hv₂
  have := M.graph.ncard_edgeSet_deleteVertexAddEdge he hv₁ hv₂
    (hEfin.subset Graph.deleteVerts_le.edgeSet_mono)
  have := hM.1.ncard_edgeSet_add_eq
  exact ⟨hdeg ▸ hd, by omega⟩

end SplitForcing

/-! ### Concrete Positive and Sharpness Witnesses on `ℤˣ` and `ℤˣ × ℤˣ` -/

section Witnesses

/-- Positive `1`-vertex witness: `orderTwoLoopExample` is `IsSplitTight (MonoidHom.id ℤˣ)`. -/
theorem isSplitTight_orderTwoLoopExample : orderTwoLoopExample.IsSplitTight (MonoidHom.id ℤˣ) := by
  have hG : orderTwoLoopExample.graph = Graph.bouquet () Set.univ := rfl
  have hV : V(orderTwoLoopExample.graph).ncard = 1 := by rw [hG]; simp
  rw [isSplitTight_iff_of_ncard_vertexSet_eq_one (MonoidHom.id ℤˣ) orderTwoLoopExample hV]
  let l : E(orderTwoLoopExample.graph) := ⟨(), by rw [hG]; simp⟩
  have hE : E(orderTwoLoopExample.graph) = {()} := by rw [hG]; ext x; simp
  have hl : orderTwoLoopExample.graph.IsLoopAt () () := by rw [hG]; simp
  refine ⟨(), l, by rw [hG]; simp, hE, hl, ?_⟩; change (-1 : ℤˣ) ≠ 1; decide

/-- Sharpness witness on `ℤˣ × ℤˣ` with `χ := MonoidHom.fst ℤˣ ℤˣ`: a valid `1`-vertex loop
gain multigraph whose loop has non-identity gain `(1, -1)` yet trivial `χ`-projection, so it is
`(2, 1)`-tight and all balanced subgraphs are `(2, 3)`-sparse, yet it fails `IsSplitTight χ`. -/
def trivialChiLoopExample : GainGraph Unit Unit (ℤˣ × ℤˣ) where
  graph := Graph.bouquet () Set.univ
  orient := { tail _ := ⟨(), by simp⟩, head _ := ⟨(), by simp⟩, isLink _ := by simp }
  gain _ := (1, -1)
  gain_ne_one_of_isLoop _ _ := by decide
  eq_of_same_orient_gain_eq _ _ _ _ _ := Subtype.ext (Subsingleton.elim _ _)
  eq_of_rev_orient_gain_eq_inv _ _ _ _ _ := Subtype.ext (Subsingleton.elim _ _)

/-- `trivialChiLoopExample` is not `(MonoidHom.fst ℤˣ ℤˣ)`-split-tight because its loop gain
`(1, -1)` lies in `ker χ`. -/
theorem not_isSplitTight_trivialChiLoopExample :
    ¬ trivialChiLoopExample.IsSplitTight (MonoidHom.fst ℤˣ ℤˣ) := by
  have hG : trivialChiLoopExample.graph = Graph.bouquet () Set.univ := rfl
  have hV : V(trivialChiLoopExample.graph).ncard = 1 := by rw [hG]; simp
  rw [isSplitTight_iff_of_ncard_vertexSet_eq_one (MonoidHom.fst ℤˣ ℤˣ) trivialChiLoopExample hV]
  rintro ⟨_, l, -, -, -, hχ⟩; exact hχ rfl

end Witnesses

end GainGraph

end Graph
