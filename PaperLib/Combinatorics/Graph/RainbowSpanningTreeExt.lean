/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.RainbowSpanningTree

import Mathlib.Tactic.FinCases

/-!
# Rainbow Edge Sets and Rainbow Spanning Trees on Multigraphs

This module provides edge-subset and palette wrappers (`Graph.IsRainbowEdgeSet`,
`Graph.colorEdges`, `Graph.HasRainbowSpanningTree`, `Graph.HasRainbowSpanningTreeIn`,
`Graph.colorPartitionMatroid`) factored onto the canonical carrier in
`PaperLib.Combinatorics.Graph.RainbowSpanningTree`, together with the Fenner–Frieze–McKay–Suzuki
characterization (`Graph.hasRainbowSpanningTree_iff`, `Graph.hasRainbowSpanningTree_iff_fintype`,
`Graph.hasRainbowSpanningTreeIn_iff`).

## Main declarations

- `Graph.IsRainbowEdgeSet`: edge subset `S ⊆ E(G)` on which `c` is injective.
- `Graph.colorEdges`: edges of `G` whose colour lies in `K : Set κ`.
- `Graph.HasRainbowSpanningTree`, `Graph.HasRainbowSpanningTreeIn`: existence of a rainbow
  spanning tree of `G` (respectively, using colours in `Q`).
- `Graph.colorPartitionMatroid`: unit-capacity partition matroid on `E(G)` over colour fibres
  (definitionally `G.colorMatroid c`).
- `Graph.hasRainbowSpanningTree_iff`, `Graph.hasRainbowSpanningTree_iff_fintype`,
  `Graph.hasRainbowSpanningTreeIn_iff`: the Fenner–Frieze–McKay–Suzuki necessary and sufficient
  condition for a rainbow spanning tree.
- `Graph.exists_hasRainbowSpanningTree_banana_two`,
  `Graph.not_hasRainbowSpanningTree_path_three`: nontrivial non-vacuity and sharpness
  witnesses.

## References

* Deepak Bal, Alan Frieze, Pawel Pralat, *Rainbow spanning trees in randomly coloured
  $G_{k-out}$*, arXiv:2210.01327 (2022) (source licensed under CC BY 4.0).
-/

public section

open Set Function Matroid
open scoped Graph Matroid

universe u v u' v' w

namespace Graph

/-! ### Rainbow Edge Sets, Colour Fibres, and Rainbow Spanning Trees -/

section Definitions

variable {α : Type u} {β : Type v} {κ : Type w} {G H : Graph α β} {c : β → κ}

/-- An edge subset `S : Set β` is *rainbow* in `G` under a colouring `c : β → κ` if `S ⊆ E(G)`
and distinct edges in `S` receive distinct colours. -/
@[expose]
def IsRainbowEdgeSet (G : Graph α β) (c : β → κ) (S : Set β) : Prop :=
  S ⊆ E(G) ∧ S.InjOn c

/-- Unfolding characterization of `Graph.IsRainbowEdgeSet`. -/
theorem isRainbowEdgeSet_def (G : Graph α β) (c : β → κ) (S : Set β) :
    G.IsRainbowEdgeSet c S ↔ S ⊆ E(G) ∧ S.InjOn c := Iff.rfl

/-- Membership characterization of `Graph.IsRainbowEdgeSet`. -/
@[grind =]
theorem isRainbowEdgeSet_iff {S : Set β} :
    G.IsRainbowEdgeSet c S ↔ S ⊆ E(G) ∧ S.InjOn c := Iff.rfl

/-- Every empty edge set is rainbow. -/
@[simp]
theorem isRainbowEdgeSet_empty (G : Graph α β) (c : β → κ) : G.IsRainbowEdgeSet c ∅ :=
  ⟨empty_subset _, injOn_empty c⟩

/-- Every singleton edge `{e}` with `e ∈ E(G)` is rainbow. -/
@[simp]
theorem isRainbowEdgeSet_singleton {e : β} :
    G.IsRainbowEdgeSet c {e} ↔ e ∈ E(G) := by
  simp [isRainbowEdgeSet_iff]

/-- Every subset of a rainbow edge set is rainbow. -/
theorem IsRainbowEdgeSet.mono {S₁ S₂ : Set β} (h : G.IsRainbowEdgeSet c S₂) (hsub : S₁ ⊆ S₂) :
    G.IsRainbowEdgeSet c S₁ :=
  ⟨hsub.trans h.1, h.2.mono hsub⟩

/-- A rainbow edge set under an injective colour map has the same form after post-composition. -/
@[simp]
theorem isRainbowEdgeSet_comp_iff {κ' : Type*} {f : κ → κ'} (hf : Injective f) {S : Set β} :
    G.IsRainbowEdgeSet (f ∘ c) S ↔ G.IsRainbowEdgeSet c S :=
  and_congr Iff.rfl ⟨fun h _ hx _ hy hxy ↦ h hx hy (congrArg f hxy),
    fun h _ hx _ hy hxy ↦ h hx hy (hf hxy)⟩

/-- Any rainbow subset of `E(G)` contained in `c ⁻¹' Q` has `ncard` bounded by `Q.ncard`. -/
theorem IsRainbowEdgeSet.ncard_le_ncard_of_image_subset {S : Set β} {Q : Set κ}
    (hS : G.IsRainbowEdgeSet c S) (hQfin : Q.Finite) (himg : c '' S ⊆ Q) :
    S.ncard ≤ Q.ncard := by
  rw [← hS.2.ncard_image]
  exact ncard_le_ncard himg hQfin

/-- The set of actual edges of `G` whose colour lies in `K : Set κ`. -/
@[expose]
def colorEdges (G : Graph α β) (c : β → κ) (K : Set κ) : Set β :=
  {e ∈ E(G) | c e ∈ K}

/-- Unfolding characterization of `Graph.colorEdges`. -/
theorem colorEdges_def (G : Graph α β) (c : β → κ) (K : Set κ) :
    G.colorEdges c K = {e ∈ E(G) | c e ∈ K} := rfl

/-- Membership characterization of `Graph.colorEdges`. -/
@[simp, grind =]
theorem mem_colorEdges_iff {K : Set κ} {e : β} :
    e ∈ G.colorEdges c K ↔ e ∈ E(G) ∧ c e ∈ K := Iff.rfl

/-- `G.colorEdges c K` is contained in `E(G)`. -/
theorem colorEdges_subset_edgeSet (G : Graph α β) (c : β → κ) (K : Set κ) :
    G.colorEdges c K ⊆ E(G) := fun _ he ↦ he.1

/-- Monotonicity of `Graph.colorEdges` in the colour set `K`. -/
theorem colorEdges_mono (G : Graph α β) (c : β → κ) {K₁ K₂ : Set κ} (hK : K₁ ⊆ K₂) :
    G.colorEdges c K₁ ⊆ G.colorEdges c K₂ :=
  fun _ ⟨heE, heK⟩ ↦ ⟨heE, hK heK⟩

/-- Empty colour set produces empty edge subset. -/
@[simp]
theorem colorEdges_empty (G : Graph α β) (c : β → κ) : G.colorEdges c ∅ = ∅ := by
  ext e; simp

/-- Complement of `G.colorEdges c K` inside `E(G)` equals `G.colorEdges c Kᶜ`. -/
theorem edgeSet_sdiff_colorEdges (G : Graph α β) (c : β → κ) (K : Set κ) :
    E(G) \ G.colorEdges c K = G.colorEdges c Kᶜ := by
  ext e; simp only [mem_sdiff, mem_colorEdges_iff, mem_compl_iff]; tauto

private lemma restrict_colorEdges_eq (G : Graph α β) (c : β → κ) (K : Set κ) :
    G.restrict (G.colorEdges c K) = G.restrict (c ⁻¹' K) :=
  Graph.ext rfl fun _ _ _ ↦ by
    simp only [restrict_isLink, mem_colorEdges_iff, mem_preimage]
    exact ⟨fun ⟨⟨_, hK⟩, h⟩ ↦ ⟨hK, h⟩, fun ⟨hK, h⟩ ↦ ⟨⟨h.edge_mem, hK⟩, h⟩⟩

/-- A multigraph `G` admits a *rainbow spanning tree* under edge colouring `c : β → κ` if there
exists a subset `T ⊆ E(G)` such that `G.restrict T` is a spanning tree of `G` and `c` is
injective on `T`. -/
@[expose]
def HasRainbowSpanningTree (G : Graph α β) (c : β → κ) : Prop :=
  ∃ T : Set β, G.IsRainbowEdgeSet c T ∧ (G.restrict T).IsSpanningTree G

/-- Unfolding characterization of `Graph.HasRainbowSpanningTree`. -/
theorem hasRainbowSpanningTree_def (G : Graph α β) (c : β → κ) :
    G.HasRainbowSpanningTree c ↔
      ∃ T : Set β, G.IsRainbowEdgeSet c T ∧ (G.restrict T).IsSpanningTree G := Iff.rfl

/-- A multigraph `G` admits a rainbow spanning tree using colours from `Q : Set κ` if there
exists `T ⊆ E(G)` with `c '' T ⊆ Q`, `T.InjOn c`, and `(G.restrict T).IsSpanningTree G`. -/
@[expose]
def HasRainbowSpanningTreeIn (G : Graph α β) (c : β → κ) (Q : Set κ) : Prop :=
  ∃ T : Set β, G.IsRainbowEdgeSet c T ∧ c '' T ⊆ Q ∧ (G.restrict T).IsSpanningTree G

/-- Unfolding characterization of `Graph.HasRainbowSpanningTreeIn`. -/
theorem hasRainbowSpanningTreeIn_def (G : Graph α β) (c : β → κ) (Q : Set κ) :
    G.HasRainbowSpanningTreeIn c Q ↔
      ∃ T : Set β, G.IsRainbowEdgeSet c T ∧ c '' T ⊆ Q ∧ (G.restrict T).IsSpanningTree G := Iff.rfl

private lemma hasRainbowSpanningTree_iff_exists_isRainbowSpanningTree (G : Graph α β) (c : β → κ) :
    G.HasRainbowSpanningTree c ↔ ∃ T : Graph α β, T.IsRainbowSpanningTree G c := by
  constructor
  · rintro ⟨T, hTrb, hST⟩
    exact ⟨G.restrict T, hST, (isRainbow_restrict_of_subset hTrb.1).mpr hTrb.2⟩
  · rintro ⟨T, hST, hR⟩
    have hres : G.restrict E(T) = T :=
      (Compatible.of_le_le restrict_le hST.le).ext hST.vertexSet_eq.symm
        (by rw [edgeSet_restrict, inter_eq_right.mpr hST.le.edgeSet_mono])
    exact ⟨E(T), ⟨hST.le.edgeSet_mono, hR.injOn⟩, by rwa [hres]⟩

private lemma hasRainbowSpanningTreeIn_iff_exists_isRainbowSpanningTree (G : Graph α β) (c : β → κ)
    (Q : Set κ) :
    G.HasRainbowSpanningTreeIn c Q ↔
      ∃ T : Graph α β, T.IsRainbowSpanningTree G c ∧ c '' E(T) ⊆ Q := by
  constructor
  · rintro ⟨T, hTrb, himg, hST⟩
    refine ⟨G.restrict T, ⟨hST, (isRainbow_restrict_of_subset hTrb.1).mpr hTrb.2⟩, ?_⟩
    rwa [edgeSet_restrict, inter_eq_right.mpr hTrb.1]
  · rintro ⟨T, ⟨hST, hR⟩, himg⟩
    have hres : G.restrict E(T) = T :=
      (Compatible.of_le_le restrict_le hST.le).ext hST.vertexSet_eq.symm
        (by rw [edgeSet_restrict, inter_eq_right.mpr hST.le.edgeSet_mono])
    exact ⟨E(T), ⟨hST.le.edgeSet_mono, hR.injOn⟩, himg, by rwa [hres]⟩

/-- `G.HasRainbowSpanningTreeIn c Q` holds if and only if there is a spanning tree `T ⊆
G.colorEdges c Q` on which `c` is injective. -/
theorem hasRainbowSpanningTreeIn_iff_restrict (G : Graph α β) (c : β → κ) (Q : Set κ) :
    G.HasRainbowSpanningTreeIn c Q ↔
      ∃ T : Set β, T ⊆ G.colorEdges c Q ∧ T.InjOn c ∧ (G.restrict T).IsSpanningTree G := by
  refine ⟨fun ⟨T, hTrb, himg, hST⟩ ↦ ⟨T, fun e he ↦ ⟨hTrb.1 he, himg ⟨e, he, rfl⟩⟩,
      hTrb.2, hST⟩,
    fun ⟨T, hTQ, hinj, hST⟩ ↦ ⟨T, ⟨hTQ.trans (G.colorEdges_subset_edgeSet c Q), hinj⟩, ?_, hST⟩⟩
  rintro _ ⟨e, heT, rfl⟩
  exact (hTQ heT).2

/-- On a multigraph whose edges all have colours in `Q`, `HasRainbowSpanningTreeIn` agrees
with `HasRainbowSpanningTree`. -/
theorem hasRainbowSpanningTreeIn_iff_of_subset (G : Graph α β) (c : β → κ) {Q : Set κ}
    (hc : ∀ e ∈ E(G), c e ∈ Q) :
    G.HasRainbowSpanningTreeIn c Q ↔ G.HasRainbowSpanningTree c := by
  refine ⟨fun ⟨T, hTrb, _, hST⟩ ↦ ⟨T, hTrb, hST⟩, fun ⟨T, hTrb, hST⟩ ↦ ⟨T, hTrb, ?_, hST⟩⟩
  rintro _ ⟨e, heT, rfl⟩
  exact hc e (hTrb.1 heT)

/-- Post-composing a colouring with an injective map preserves `HasRainbowSpanningTree`. -/
@[simp]
theorem hasRainbowSpanningTree_comp_iff {κ' : Type*} {f : κ → κ'} (hf : Injective f) :
    G.HasRainbowSpanningTree (f ∘ c) ↔ G.HasRainbowSpanningTree c := by
  simp only [hasRainbowSpanningTree_def, isRainbowEdgeSet_comp_iff hf]

/-- On a singleton-vertex multigraph, `T = ∅` is always a rainbow spanning tree. -/
theorem hasRainbowSpanningTree_of_subsingleton (hV : V(G).Nonempty) (hsub : V(G).Subsingleton)
    (c : β → κ) : G.HasRainbowSpanningTree c :=
  (hasRainbowSpanningTree_iff_exists_isRainbowSpanningTree G c).mpr
    (G.exists_isRainbowSpanningTree_of_subsingleton hV hsub c)

end Definitions

/-! ### Isomorphism Invariance -/

section Isomorphism

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'} {κ : Type w}
variable {G : Graph α β} {H : Graph α' β'}

/-- Multigraph isomorphisms preserve and reflect rainbow edge sets when edge colours match across
`f.edgeEquiv`. -/
theorem Iso.isRainbowEdgeSet_iff (f : Iso G H) {cG : β → κ} {cH : β' → κ}
    (hc : ∀ e : E(G), cH (f.edgeEquiv e).val = cG e.val) {S : Set β} (hSE : S ⊆ E(G)) :
    G.IsRainbowEdgeSet cG S ↔ H.IsRainbowEdgeSet cH (f.mapEdgeSet S) := by
  rw [Graph.isRainbowEdgeSet_def, Graph.isRainbowEdgeSet_def,
    and_iff_right hSE, and_iff_right (f.mapEdgeSet_subset_edgeSet S),
    ← isRainbow_restrict_of_subset hSE,
    ← isRainbow_restrict_of_subset (f.mapEdgeSet_subset_edgeSet S)]
  exact f.isRainbow_restrict_iff hc hSE

/-- Multigraph isomorphisms preserve and reflect rainbow spanning tree existence when edge colours
match across `f.edgeEquiv`. -/
theorem Iso.hasRainbowSpanningTree_iff (f : Iso G H) {cG : β → κ} {cH : β' → κ}
    (hc : ∀ e : E(G), cH (f.edgeEquiv e).val = cG e.val) :
    G.HasRainbowSpanningTree cG ↔ H.HasRainbowSpanningTree cH := by
  rw [hasRainbowSpanningTree_iff_exists_isRainbowSpanningTree,
    hasRainbowSpanningTree_iff_exists_isRainbowSpanningTree]
  exact f.exists_isRainbowSpanningTree_iff hc

end Isomorphism

/-! ### Colour Partition Matroid and Fenner–Frieze–McKay–Suzuki Criterion -/

section MatroidCriterion

variable {α : Type u} {β : Type v} {κ : Type w} {G : Graph α β}

/-- Pairwise disjointness of colour fibres `{e ∈ E(G) | c e = k}` indexed by `k : κ`. -/
theorem pairwise_disjoint_colorFibers (G : Graph α β) (c : β → κ) :
    Pairwise (Disjoint on fun k : κ ↦ {e ∈ E(G) | c e = k}) := fun _ _ hne ↦
  (pairwise_disjoint_preimage_singleton c hne).mono
    (fun _ he ↦ he.2) (fun _ he ↦ he.2)

/-- The unit-capacity colour partition matroid on `E(G)` associated to an edge colouring
`c : β → κ`, factored onto `G.colorMatroid c`. -/
@[expose]
noncomputable def colorPartitionMatroid (G : Graph α β) (c : β → κ) : Matroid β :=
  G.colorMatroid c

/-- Ground set of `G.colorPartitionMatroid c` is `E(G)`. -/
@[simp, grind =]
theorem colorPartitionMatroid_ground (G : Graph α β) (c : β → κ) :
    (G.colorPartitionMatroid c).E = E(G) := rfl

/-- Independence in `G.colorPartitionMatroid c` is equivalent to `G.IsRainbowEdgeSet c`. -/
@[simp, grind =]
theorem colorPartitionMatroid_indep_iff {c : β → κ} {S : Set β} :
    (G.colorPartitionMatroid c).Indep S ↔ G.IsRainbowEdgeSet c S :=
  G.colorMatroid_indep_iff

/-- **Fenner–Frieze–McKay–Suzuki Rainbow Spanning Tree Theorem**: for any finite nonempty
multigraph `G` whose edges are coloured from a finite palette `Q`, `G` admits a rainbow spanning
tree if and only if `(G.restrict (G.colorEdges c I)).componentCount ≤ Q.card + 1 - I.card` for
every `I ⊆ Q`. -/
theorem hasRainbowSpanningTree_iff [Finite V(G)] [Finite E(G)]
    (hV : V(G).Nonempty) {Q : Finset κ} {c : β → κ} (hc : ∀ e ∈ E(G), c e ∈ Q) :
    G.HasRainbowSpanningTree c ↔
      ∀ I ⊆ Q,
        (G.restrict (G.colorEdges c (I : Set κ))).componentCount ≤ Q.card + 1 - I.card := by
  rw [hasRainbowSpanningTree_iff_exists_isRainbowSpanningTree,
    G.exists_isRainbowSpanningTree_iff_restrict_finset hV hc]
  simp only [restrict_colorEdges_eq]

/-- Specialization of `Graph.hasRainbowSpanningTree_iff` when the colour type `κ` itself is finite
and `Q = Finset.univ`. -/
theorem hasRainbowSpanningTree_iff_fintype [Fintype κ] [Finite V(G)] [Finite E(G)]
    (hV : V(G).Nonempty) (c : β → κ) :
    G.HasRainbowSpanningTree c ↔
      ∀ I : Finset κ,
        (G.restrict (G.colorEdges c (I : Set κ))).componentCount ≤
          Fintype.card κ + 1 - I.card := by
  rw [hasRainbowSpanningTree_iff hV (Q := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  simp only [Finset.subset_univ, Finset.card_univ, forall_true_left]

/-- Restricted-palette version of the Fenner–Frieze–McKay–Suzuki theorem: for any finite nonempty
multigraph `G`, colouring `c : β → κ`, and finite colour palette `Q : Finset κ`, `G` has a rainbow
spanning tree using colours in `Q` if and only if every `I ⊆ Q` has
`(G.restrict (G.colorEdges c I)).componentCount ≤ Q.card + 1 - I.card`. -/
theorem hasRainbowSpanningTreeIn_iff [Finite V(G)] [Finite E(G)]
    (hV : V(G).Nonempty) (Q : Finset κ) (c : β → κ) :
    G.HasRainbowSpanningTreeIn c (Q : Set κ) ↔
      ∀ I ⊆ Q, (G.restrict (G.colorEdges c (I : Set κ))).componentCount ≤ Q.card + 1 - I.card := by
  rw [hasRainbowSpanningTreeIn_iff_exists_isRainbowSpanningTree,
    G.exists_isRainbowSpanningTree_and_image_subset_iff_restrict_finset hV Q c]
  simp only [restrict_colorEdges_eq]

end MatroidCriterion

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

variable {α : Type u} {β : Type v}

/-- Positive witness: on any nontrivial vertex type `α` and edge type `β` with at least two
distinct edges, a two-vertex banana multigraph admits a rainbow spanning tree under a two-colour
injection. -/
theorem exists_hasRainbowSpanningTree_banana_two [Nontrivial α] [Nontrivial β] :
    ∃ (G : Graph α β) (c : β → Bool), V(G).Nontrivial ∧ G.HasRainbowSpanningTree c := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne α
  obtain ⟨e₁, e₂, he₁₂⟩ := exists_pair_ne β
  classical
  let G : Graph α β := Graph.banana u v {e₁, e₂}
  let c : β → Bool := fun e ↦ if e = e₁ then true else false
  refine ⟨G, c, ⟨u, by simp [G], v, by simp [G], huv⟩, {e₁}, ?_,
    (isSpanningTree_def _ _).mpr ⟨G.restrict_isSpanningSubgraph {e₁}, ?_⟩⟩
  · simp [isRainbowEdgeSet_iff, G]
  · have hres : G.restrict ({e₁} : Set β) = Graph.banana u v {e₁} := by
      refine Graph.ext (by simp [G]) fun e x y ↦ ?_
      simp only [restrict_isLink, G, banana_isLink, mem_singleton_iff, mem_insert_iff]
      exact ⟨fun ⟨he, _, hxy⟩ ↦ ⟨he, hxy⟩, fun ⟨he, hxy⟩ ↦ ⟨he, Or.inl he, hxy⟩⟩
    rw [hres]
    exact isTree_banana_singleton huv e₁

/-- Negative witness: a connected three-vertex path on `Fin 3` whose two edges receive the same
colour admits no rainbow spanning tree, showing connectedness alone is insufficient. -/
theorem not_hasRainbowSpanningTree_path_three :
    ∃ (G : Graph (Fin 3) (Fin 2)) (c : Fin 2 → Bool),
      G.Connected ∧ ¬ G.HasRainbowSpanningTree c := by
  let G : Graph (Fin 3) (Fin 2) :=
    { vertexSet := Set.univ
      IsLink := fun e x y ↦
        (e = 0 ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) ∨
        (e = 1 ∧ ((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)))
      isLink_symm := fun _ _ ↦ ⟨fun x y hxy ↦ by
        rcases hxy with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ <;> tauto⟩
      eq_or_eq_of_isLink_of_isLink := by
        intro e x y x' y' h1 h2
        rcases h1 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
          rcases h2 with ⟨h', ⟨hxy1, hxy2⟩ | ⟨hxy1, hxy2⟩⟩ | ⟨h', ⟨hxy1, hxy2⟩ | ⟨hxy1, hxy2⟩⟩ <;>
          simp_all
      left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
  let c : Fin 2 → Bool := fun _ ↦ true
  have h01 : G.IsLink 0 0 1 := Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have h12 : G.IsLink 1 1 2 := Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have hconn : G.Connected := by
    rw [connected_iff_forall_reachable]
    refine ⟨⟨0, Set.mem_univ _⟩, fun x y _ _ ↦ ?_⟩
    have hx0 : G.Reachable 0 x := by
      fin_cases x <;> [exact Reachable.refl (Set.mem_univ _); exact h01.reachable;
        exact h01.reachable.trans h12.reachable]
    have hy0 : G.Reachable 0 y := by
      fin_cases y <;> [exact Reachable.refl (Set.mem_univ _); exact h01.reachable;
        exact h01.reachable.trans h12.reachable]
    exact hx0.symm.trans hy0
  refine ⟨G, c, hconn, ?_⟩
  rw [hasRainbowSpanningTree_iff_exists_isRainbowSpanningTree]
  have hE : E(G) = Set.univ := Set.eq_univ_iff_forall.mpr fun e ↦ by
    fin_cases e <;> [exact h01.edge_mem; exact h12.edge_mem]
  have hT : G.IsTree := (@isTree_iff_connected_and_ncard_vertexSet_eq _ _ G
    inferInstance inferInstance).mpr ⟨hconn, by rw [hE]; simp [G]⟩
  exact G.not_exists_isRainbowSpanningTree_of_bridges (by decide : (0 : Fin 2) ≠ 1)
    (hT.isForest.isBridge h01.edge_mem) (hT.isForest.isBridge h12.edge_mem) rfl

end Witnesses

end Graph
