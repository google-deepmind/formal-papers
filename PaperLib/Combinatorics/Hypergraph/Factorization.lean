module

public import PaperLib.Combinatorics.Hypergraph.BergePath
public import PaperLib.Combinatorics.Hypergraph.Degeneracy

import Mathlib.Tactic.Ring

/-!
# One-Factorizations and Hamilton–Berge Factorizations of Uniform Hypergraphs

This module develops Hamilton Berge cycles on general and uniform hypergraphs together with the
theory of `1`-factors and structured `1`-factorizations of `k`-uniform hypergraphs
(`TauCeti.UniformHypergraph k V`).

## Main declarations

- `Hypergraph.HasHamiltonBergeCycle`, `Hypergraph.HasHamiltonBergeCycle.isConnected`,
  `Hypergraph.Iso.hasHamiltonBergeCycle_iff`, `Hypergraph.HasHamiltonBergeCycle.of_spanning`.
- `TauCeti.UniformHypergraph.IsConnected`, `isConnected_complete`, `HasHamiltonBergeCycle`,
  `finsetUnion`, `IsOneFactor`, `isOneFactor_iff_degree`, `IsOneFactor.disjoint_of_ne`,
  `IsOneFactor.mul_card_edges`, `IsOneFactor.dvd_card_vert`.
- `TauCeti.UniformHypergraph.IsOneFactorization`, `IsOneFactorization.existsUnique_mem`,
  `IsOneFactorization.card_mul_card_vert`, `IsOneFactorization.card_eq_of_complete_three`,
  `IsOneFactorable`, `isOneFactorable_def`, `isOneFactorable_iff`,
  `isOneFactorable_of_edges_eq_empty`, `IsOneFactorable.dvd_card_vert_of_nonempty`,
  `isOneFactorable_mapEquiv_iff`.
- `IsConnectedOneFactorization`, `IsUniformOneFactorization`,
  `isUniformOneFactorization_iff_pairwise_isIso`, `IsUniformConnectedOneFactorization`,
  `isUniformConnectedOneFactorization_iff_of_isConnected`,
  `isUniformConnectedOneFactorization_iff_of_two_le_card`, `IsHamiltonBergeOneFactorization`,
  `IsHamiltonBergeOneFactorization.isConnected_finsetUnion`,
  `exists_factorization_witnesses_fin_three`, `exists_factorization_witnesses_fin_six`.

## References

* Barbara Maenhaut, Jeremy Mitchell, Anna Puskas, *An Infinite Family of Connected
  1-Factorisations of Complete 3-Uniform Hypergraphs*, arXiv:2307.13196 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Finset Function
open scoped Hypergraph

namespace Hypergraph

variable {U V : Type*}

/-- A hypergraph `H` admits a *Hamilton Berge cycle* if there exist `u` and a Berge cycle
`w : H.Walk u u` whose non-initial basic vertices `w.vertices.tail` cover `V(H)`. -/
def HasHamiltonBergeCycle (H : Hypergraph V) : Prop :=
  ∃ (u : V) (w : H.Walk u u), w.IsCycle ∧ ∀ v ∈ V(H), v ∈ w.vertices.tail

/-- Definitional unfolding of `Hypergraph.HasHamiltonBergeCycle`. -/
lemma hasHamiltonBergeCycle_def (H : Hypergraph V) : H.HasHamiltonBergeCycle =
    ∃ (u : V) (w : H.Walk u u), w.IsCycle ∧ ∀ v ∈ V(H), v ∈ w.vertices.tail := by rfl

/-- Logical characterization of `Hypergraph.HasHamiltonBergeCycle`. -/
@[simp, grind =] theorem hasHamiltonBergeCycle_iff {H : Hypergraph V} : H.HasHamiltonBergeCycle ↔
    ∃ (u : V) (w : H.Walk u u), w.IsCycle ∧ ∀ v ∈ V(H), v ∈ w.vertices.tail := by rfl

private lemma vertReachable_end_of_mem_vertices {H : Hypergraph V} {a b : V} (p : H.Walk a b) :
    ∀ x ∈ p.vertices, H.VertReachable x b := by
  induction p with
  | nil hb =>
    intro x hx; rw [Walk.vertices_nil, List.mem_singleton] at hx; subst hx
    exact VertReachable.refl hb
  | @cons _ d _ _ he hc hd _ q ih =>
    intro x hx; rw [Walk.vertices_cons, List.mem_cons] at hx
    exact hx.elim (fun h ↦ h ▸ (VertReachable.of_mem_edgeSet he hc hd).trans
      (ih d q.start_mem_vertices)) (ih x)

/-- Every hypergraph admitting a Hamilton Berge cycle is connected. -/
theorem HasHamiltonBergeCycle.isConnected {H : Hypergraph V} (h : H.HasHamiltonBergeCycle) :
    H.IsConnected := by
  rcases h with ⟨u, w, _, hspan⟩
  exact (isConnected_def H).mpr ⟨⟨u, w.start_mem⟩, fun x hx y hy ↦
    (vertReachable_end_of_mem_vertices w x (List.mem_of_mem_tail (hspan x hx))).trans
      (vertReachable_end_of_mem_vertices w y (List.mem_of_mem_tail (hspan y hy))).symm⟩

private lemma val_mem_vertices_walkMap_iff {H₁ : Hypergraph U} {H₂ : Hypergraph V}
    (e : H₁.Iso H₂) {a b : U} (p : H₁.Walk a b) (x : V(H₁)) :
    (e.toEquiv x).val ∈ (e.walkMap p).vertices ↔ x.val ∈ p.vertices := by
  have heq : ∀ y : V(H₁), (e.toEquiv x).val = (e.toEquiv y).val ↔ x.val = y.val := fun y ↦
    ⟨fun h ↦ congrArg Subtype.val (e.toEquiv.injective (Subtype.ext h)),
      fun h ↦ congrArg (fun z : V(H₁) ↦ (e.toEquiv z).val) (Subtype.ext h)⟩
  induction p with
  | nil ha => change (e.toEquiv x).val ∈ [(e.toEquiv ⟨_, ha⟩).val] ↔ _; simp [heq ⟨_, ha⟩]
  | cons f hf ha _ _ q ih =>
    change (e.toEquiv x).val ∈ (e.toEquiv ⟨_, H₁.mem_vertexSet_of_mem_edgeSet hf ha⟩).val ::
      (e.walkMap q).vertices ↔ _
    rw [Walk.vertices_cons, List.mem_cons, List.mem_cons]
    exact or_congr (heq ⟨_, H₁.mem_vertexSet_of_mem_edgeSet hf ha⟩) ih

private lemma mapSet_mem_edges_walkMap_iff {H₁ : Hypergraph U} {H₂ : Hypergraph V}
    (e : H₁.Iso H₂) {a b : U} (p : H₁.Walk a b) {f : Set U} (hf : f ⊆ V(H₁)) :
    mapSet e.toEquiv f ∈ (e.walkMap p).edges ↔ f ∈ p.edges := by
  induction p with
  | nil _ => change mapSet e.toEquiv f ∈ ([] : List (Set V)) ↔ _; simp
  | cons g hg _ _ _ q ih =>
    change mapSet e.toEquiv f ∈ mapSet e.toEquiv g :: (e.walkMap q).edges ↔ _
    rw [Walk.edges_cons, List.mem_cons, List.mem_cons]
    refine or_congr ⟨fun hEq ↦ ?_, fun hEq ↦ hEq ▸ rfl⟩ ih
    rw [← mapSet_symm_mapSet e.toEquiv hf,
      ← mapSet_symm_mapSet e.toEquiv (H₁.subset_vertexSet_of_mem_edgeSet hg), hEq]

private lemma hasHamiltonBergeCycle_of_iso {H₁ : Hypergraph U} {H₂ : Hypergraph V}
    (e : H₁.Iso H₂) (h : H₁.HasHamiltonBergeCycle) : H₂.HasHamiltonBergeCycle := by
  rcases h with ⟨u, w, hw, hspan⟩
  rcases Walk.isCycle_iff.mp hw with ⟨hlen, htail_nd, hedges_nd⟩
  cases w with
  | nil _ => simp at hlen
  | cons f hf hu hv hne p =>
    rw [Walk.vertices_cons, List.tail_cons] at htail_nd hspan
    rw [Walk.edges_cons, List.nodup_cons] at hedges_nd
    have hmp := Walk.isPath_iff.mp (e.isPath_walkMap (Walk.isPath_iff.mpr ⟨htail_nd, hedges_nd.2⟩))
    let w₀ : H₁.Walk u u := Walk.cons f hf hu hv hne p
    have hvt : (e.walkMap w₀).vertices.tail = (e.walkMap p).vertices := rfl
    have hed : (e.walkMap w₀).edges = mapSet e.toEquiv f :: (e.walkMap p).edges := rfl
    refine ⟨(e.toEquiv ⟨u, w₀.start_mem⟩).val, e.walkMap w₀, ?_, fun y hy ↦ ?_⟩
    · rw [Walk.isCycle_iff, e.length_walkMap, hvt, hed, List.nodup_cons,
        mapSet_mem_edges_walkMap_iff e p (H₁.subset_vertexSet_of_mem_edgeSet hf)]
      exact ⟨hlen, hmp.1, hedges_nd.1, hmp.2⟩
    · rw [hvt]; let x : V(H₁) := e.toEquiv.symm ⟨y, hy⟩
      have hyx : (e.toEquiv x).val = y := congrArg Subtype.val (e.toEquiv.apply_symm_apply ⟨y, hy⟩)
      exact hyx ▸ (val_mem_vertices_walkMap_iff e p x).mpr (hspan x.val x.property)

/-- Hypergraph isomorphisms preserve and reflect `HasHamiltonBergeCycle`. -/
theorem Iso.hasHamiltonBergeCycle_iff {H₁ : Hypergraph U} {H₂ : Hypergraph V} (e : H₁.Iso H₂) :
    H₁.HasHamiltonBergeCycle ↔ H₂.HasHamiltonBergeCycle :=
  ⟨hasHamiltonBergeCycle_of_iso e, hasHamiltonBergeCycle_of_iso e.symm⟩

/-- Monotonicity of `HasHamiltonBergeCycle` under spanning hyperedge inclusion. -/
theorem HasHamiltonBergeCycle.of_spanning {H₁ H₂ : Hypergraph V} (hV : V(H₁) = V(H₂))
    (hE : E(H₁) ⊆ E(H₂)) (h : H₁.HasHamiltonBergeCycle) : H₂.HasHamiltonBergeCycle := by
  rcases h with ⟨u, w, hw, hspan⟩
  have hsub : H₁.IsSubhypergraph H₂ := isSubhypergraph_iff.mpr ⟨hV.le, hE⟩
  refine ⟨u, w.ofSubhypergraph hsub, ?_, fun v hv ↦ ?_⟩
  · rw [Walk.isCycle_iff, Walk.length_ofSubhypergraph, Walk.vertices_ofSubhypergraph,
      Walk.edges_ofSubhypergraph]; exact Walk.isCycle_iff.mp hw
  · rw [Walk.vertices_ofSubhypergraph]; exact hspan v (hV.symm ▸ hv)

end Hypergraph

namespace TauCeti.UniformHypergraph

variable {k : ℕ} {U V W : Type*}

/-! ### Isomorphism bridge, connectedness, and Hamilton Berge cycles -/

/-- Decidable equality on `k`-uniform hypergraphs induced by decidable equality on `V`. -/
scoped instance instDecidableEq [DecidableEq V] : DecidableEq (UniformHypergraph k V) :=
  fun H₁ H₂ ↦ decidable_of_iff (H₁.edges = H₂.edges) ⟨UniformHypergraph.ext, congrArg edges⟩

private lemma mem_toHypergraph_vertexSet {H : UniformHypergraph k V} (x : V) :
    x ∈ V(H.toHypergraph) := by simp

/-- Canonical set-based `Hypergraph.Iso` induced by a `UniformHypergraph.Iso`. -/
@[expose]
def Iso.toHypergraphIso {F : UniformHypergraph k U} {H : UniformHypergraph k V}
    (φ : F.Iso H) : F.toHypergraph.Iso H.toHypergraph where
  toEquiv :=
    { toFun := fun x ↦ ⟨φ x.val, H.toHypergraph_vertexSet ▸ Set.mem_univ _⟩
      invFun := fun y ↦ ⟨φ.toEquiv.symm y.val, F.toHypergraph_vertexSet ▸ Set.mem_univ _⟩
      left_inv := fun x ↦ Subtype.ext (φ.toEquiv.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (φ.toEquiv.apply_symm_apply y.val) }
  map_edgeSet' := by
    have hmap : ∀ e : Finset U, Hypergraph.mapSet
        ⟨fun x ↦ ⟨φ x.val, H.toHypergraph_vertexSet ▸ Set.mem_univ _⟩,
          fun y ↦ ⟨φ.toEquiv.symm y.val, F.toHypergraph_vertexSet ▸ Set.mem_univ _⟩,
          fun x ↦ Subtype.ext (φ.toEquiv.symm_apply_apply x.val),
          fun y ↦ Subtype.ext (φ.toEquiv.apply_symm_apply y.val)⟩ (e : Set U) =
        ((e.map φ.toEquiv.toEmbedding) : Set V) := fun e ↦ by
      ext y; rw [Hypergraph.mem_mapSet_iff]
      simp only [Equiv.coe_fn_mk, mem_coe, mem_map, Equiv.coe_toEmbedding, Iso.coe_toEquiv]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x.val, hx, hxy⟩,
        fun ⟨u, hu, huy⟩ ↦ ⟨⟨u, mem_toHypergraph_vertexSet u⟩, hu, huy⟩⟩
    ext t; simp only [Set.mem_image, toHypergraph_edgeSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
      exact ⟨e.map φ.toEquiv.toEmbedding, φ.map_mem_edges_iff.mpr he, (hmap e).symm⟩
    · rintro ⟨f, hf, rfl⟩; let e : Finset U := f.map φ.symm.toEquiv.toEmbedding
      have heq : e.map φ.toEquiv.toEmbedding = f := by ext v; simp [e]
      exact ⟨(e : Set U), ⟨e, φ.symm.map_mem_edges_iff.mpr hf, rfl⟩,
        (hmap e).trans (congrArg (fun s : Finset V ↦ (s : Set V)) heq)⟩

/-- Pushing forward `k`-uniform hypergraphs along `σ : V ≃ W` is injective. -/
lemma mapEquiv_injective (σ : V ≃ W) :
    Function.Injective (mapEquiv σ : UniformHypergraph k V → UniformHypergraph k W) := by
  intro F₁ F₂ h; have h' := congrArg (mapEquiv σ.symm) h
  rwa [mapEquiv_trans, mapEquiv_trans, Equiv.self_trans_symm, mapEquiv_id, mapEquiv_id] at h'

private lemma image_mapEquiv_symm [DecidableEq V] [DecidableEq W] (σ : V ≃ W)
    (ℱ : Finset (UniformHypergraph k V)) :
    (ℱ.image (mapEquiv σ)).image (mapEquiv σ.symm) = ℱ := by
  ext F; simp only [mem_image]
  refine ⟨?_, fun hF ↦ ⟨F.mapEquiv σ, ⟨F, hF, rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨F₀, hF₀, rfl⟩, rfl⟩; rwa [mapEquiv_trans, Equiv.self_trans_symm, mapEquiv_id]
  · rw [mapEquiv_trans, Equiv.self_trans_symm, mapEquiv_id]

/-- Pushing forward commutes with binary hypergraph union. -/
lemma mapEquiv_union [DecidableEq V] [DecidableEq W] (σ : V ≃ W)
    (F₁ F₂ : UniformHypergraph k V) :
    (F₁.union F₂).mapEquiv σ = (F₁.mapEquiv σ).union (F₂.mapEquiv σ) := by ext e; simp

/-- A `k`-uniform hypergraph `H` on `V` is *connected* if `H.toHypergraph` is connected. -/
def IsConnected (H : UniformHypergraph k V) : Prop := H.toHypergraph.IsConnected

/-- Definitional unfolding of `TauCeti.UniformHypergraph.IsConnected`. -/
lemma isConnected_def (H : UniformHypergraph k V) :
    H.IsConnected = H.toHypergraph.IsConnected := by rfl

/-- Characterization of `TauCeti.UniformHypergraph.IsConnected` via `H.toHypergraph`. -/
@[simp, grind =] lemma isConnected_iff {H : UniformHypergraph k V} :
    H.IsConnected ↔ H.toHypergraph.IsConnected := by rfl

/-- Any connected `k`-uniform hypergraph on `V` has a nonempty vertex type `V`. -/
theorem IsConnected.nonempty {H : UniformHypergraph k V} (h : H.IsConnected) : Nonempty V := by
  rcases (Hypergraph.isConnected_def H.toHypergraph).mp (isConnected_iff.mp h) with ⟨⟨v, _⟩, _⟩
  exact ⟨v⟩

/-- Connectedness is monotone under hyperedge inclusion on `UniformHypergraph k V`. -/
theorem IsConnected.mono_edges {H₁ H₂ : UniformHypergraph k V} (h : H₁.IsConnected)
    (hsub : H₁.edges ⊆ H₂.edges) : H₂.IsConnected := by
  rw [isConnected_iff, Hypergraph.isConnected_def] at h ⊢
  have hV := H₁.toHypergraph_vertexSet.trans H₂.toHypergraph_vertexSet.symm
  refine ⟨hV ▸ h.1, fun u hu v hv ↦
    (h.2 (hV.symm ▸ hu) (hV.symm ▸ hv)).mono_edgeSet hV fun s hs ↦ ?_⟩
  rw [toHypergraph_edgeSet] at hs ⊢; rcases hs with ⟨e, he, rfl⟩; exact ⟨e, hsub he, rfl⟩

/-- `UniformHypergraph.Iso` preserves and reflects connectedness. -/
theorem Iso.isConnected_iff {F : UniformHypergraph k U} {H : UniformHypergraph k V}
    (φ : F.Iso H) : F.IsConnected ↔ H.IsConnected := by
  rw [UniformHypergraph.isConnected_iff, UniformHypergraph.isConnected_iff]
  exact φ.toHypergraphIso.isConnected_iff

/-- Pushing forward along `σ : V ≃ W` preserves and reflects connectedness. -/
theorem isConnected_mapEquiv_iff {σ : V ≃ W} {H : UniformHypergraph k V} :
    (H.mapEquiv σ).IsConnected ↔ H.IsConnected := (H.isoMapEquiv σ).isConnected_iff.symm

/-- On nonempty finite `V`, `complete k V` is connected whenever `|V| = 1` or `2 ≤ k ≤ |V|`. -/
theorem isConnected_complete [Fintype V] [Nonempty V]
    (hk : Fintype.card V = 1 ∨ (2 ≤ k ∧ k ≤ Fintype.card V)) : (complete k V).IsConnected := by
  classical
  let ⟨v₀⟩ := ‹Nonempty V›
  rw [isConnected_iff, Hypergraph.isConnected_def]
  refine ⟨⟨v₀, mem_toHypergraph_vertexSet v₀⟩, fun u hu v _ ↦ ?_⟩
  rcases hk with h1 | ⟨hk2, hkn⟩
  · exact (Fintype.card_le_one_iff_subsingleton.mp h1.le).elim u v ▸
      Hypergraph.VertReachable.refl hu
  · by_cases huv : u = v; · exact huv ▸ Hypergraph.VertReachable.refl hu
    have hne : ((univ \ ({u, v} : Finset V)).powersetCard (k - 2)).Nonempty := by
      rw [← card_pos, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ,
        card_pair huv]; exact Nat.choose_pos (Nat.sub_le_sub_right hkn 2)
    rcases hne with ⟨s, hs⟩; rcases mem_powersetCard.mp hs with ⟨hs_sub, hs_card⟩
    have he_mem : ((({u, v} : Finset V) ∪ s : Finset V) : Set V) ∈
        E((complete k V).toHypergraph) := by
      rw [coe_mem_toHypergraph_edgeSet, mem_edges_complete,
        card_union_of_disjoint (Disjoint.mono_right hs_sub disjoint_sdiff_self_right),
        card_pair huv, hs_card]; omega
    exact Hypergraph.VertReachable.of_mem_edgeSet he_mem
      (mem_coe.mpr (mem_union_left s (by simp))) (mem_coe.mpr (mem_union_left s (by simp)))

/-- A `k`-uniform hypergraph `H` admits a *Hamilton Berge cycle* if `H.toHypergraph` does. -/
def HasHamiltonBergeCycle (H : UniformHypergraph k V) : Prop := H.toHypergraph.HasHamiltonBergeCycle

/-- Definitional unfolding of `TauCeti.UniformHypergraph.HasHamiltonBergeCycle`. -/
lemma hasHamiltonBergeCycle_def (H : UniformHypergraph k V) :
    H.HasHamiltonBergeCycle = H.toHypergraph.HasHamiltonBergeCycle := by rfl

/-- Characterization of `TauCeti.UniformHypergraph.HasHamiltonBergeCycle` via `H.toHypergraph`. -/
@[simp, grind =] lemma hasHamiltonBergeCycle_iff {H : UniformHypergraph k V} :
    H.HasHamiltonBergeCycle ↔ H.toHypergraph.HasHamiltonBergeCycle := by rfl

/-- Every `k`-uniform hypergraph admitting a Hamilton Berge cycle is connected. -/
theorem HasHamiltonBergeCycle.isConnected {H : UniformHypergraph k V}
    (h : H.HasHamiltonBergeCycle) : H.IsConnected :=
  isConnected_iff.mpr
    (Hypergraph.HasHamiltonBergeCycle.isConnected (hasHamiltonBergeCycle_iff.mp h))

/-- Monotonicity of `HasHamiltonBergeCycle` under hyperedge inclusion on `UniformHypergraph k V`. -/
theorem HasHamiltonBergeCycle.mono_edges {H₁ H₂ : UniformHypergraph k V}
    (h : H₁.HasHamiltonBergeCycle) (hsub : H₁.edges ⊆ H₂.edges) : H₂.HasHamiltonBergeCycle := by
  rw [hasHamiltonBergeCycle_iff] at h ⊢
  refine Hypergraph.HasHamiltonBergeCycle.of_spanning
    (H₁.toHypergraph_vertexSet.trans H₂.toHypergraph_vertexSet.symm) (fun s hs ↦ ?_) h
  rw [toHypergraph_edgeSet] at hs ⊢; rcases hs with ⟨e, he, rfl⟩; exact ⟨e, hsub he, rfl⟩

/-- `UniformHypergraph.Iso` preserves and reflects `HasHamiltonBergeCycle`. -/
theorem Iso.hasHamiltonBergeCycle_iff {F : UniformHypergraph k U} {H : UniformHypergraph k V}
    (φ : F.Iso H) : F.HasHamiltonBergeCycle ↔ H.HasHamiltonBergeCycle := by
  rw [UniformHypergraph.hasHamiltonBergeCycle_iff, UniformHypergraph.hasHamiltonBergeCycle_iff]
  exact φ.toHypergraphIso.hasHamiltonBergeCycle_iff

/-- Pushing forward along `σ : V ≃ W` preserves and reflects `HasHamiltonBergeCycle`. -/
theorem hasHamiltonBergeCycle_mapEquiv_iff {σ : V ≃ W} {H : UniformHypergraph k V} :
    (H.mapEquiv σ).HasHamiltonBergeCycle ↔ H.HasHamiltonBergeCycle :=
  (H.isoMapEquiv σ).hasHamiltonBergeCycle_iff.symm

/-! ### Finite unions, `1`-factors, and `1`-factorizations -/

/-- The union `⋃_{F ∈ 𝒮} F` of a finite family `𝒮` of `k`-uniform hypergraphs on `V`. -/
def finsetUnion [DecidableEq V] (𝒮 : Finset (UniformHypergraph k V)) : UniformHypergraph k V where
  edges := 𝒮.biUnion UniformHypergraph.edges
  edge_card e he := by rcases mem_biUnion.mp he with ⟨F, _, heF⟩; exact F.edge_card e heF

/-- Definitional unfolding of `finsetUnion 𝒮`. -/
lemma finsetUnion_def [DecidableEq V] (𝒮 : Finset (UniformHypergraph k V)) :
    finsetUnion 𝒮 = ⟨𝒮.biUnion UniformHypergraph.edges, fun e he ↦ by
      rcases mem_biUnion.mp he with ⟨F, _, heF⟩; exact F.edge_card e heF⟩ := by rfl

/-- The hyperedge finset of `finsetUnion 𝒮` is `𝒮.biUnion UniformHypergraph.edges`. -/
@[simp, grind =] lemma edges_finsetUnion [DecidableEq V] (𝒮 : Finset (UniformHypergraph k V)) :
    (finsetUnion 𝒮).edges = 𝒮.biUnion UniformHypergraph.edges := by rfl

/-- Membership characterization for `(finsetUnion 𝒮).edges`. -/
@[grind =] lemma mem_edges_finsetUnion_iff [DecidableEq V] {𝒮 : Finset (UniformHypergraph k V)}
    {e : Finset V} : e ∈ (finsetUnion 𝒮).edges ↔ ∃ F ∈ 𝒮, e ∈ F.edges := by
  rw [edges_finsetUnion, mem_biUnion]

/-- The union of the empty family of `k`-uniform hypergraphs is `empty k V`. -/
@[simp, grind =] lemma finsetUnion_empty [DecidableEq V] :
    finsetUnion (∅ : Finset (UniformHypergraph k V)) = empty k V := by ext e; simp

/-- The union of a singleton family `{F}` equals `F`. -/
@[simp, grind =] lemma finsetUnion_singleton [DecidableEq V] (F : UniformHypergraph k V) :
    finsetUnion {F} = F := by ext e; simp

/-- The union of `{F₁, F₂}` agrees with the binary union `F₁.union F₂`. -/
lemma finsetUnion_pair [DecidableEq V] (F₁ F₂ : UniformHypergraph k V) :
    finsetUnion {F₁, F₂} = F₁.union F₂ := by ext e; simp

/-- Every member `F ∈ 𝒮` has its hyperedges contained in `(finsetUnion 𝒮).edges`. -/
lemma edges_subset_finsetUnion [DecidableEq V] {𝒮 : Finset (UniformHypergraph k V)}
    {F : UniformHypergraph k V} (hF : F ∈ 𝒮) : F.edges ⊆ (finsetUnion 𝒮).edges :=
  fun _ he ↦ mem_edges_finsetUnion_iff.mpr ⟨F, hF, he⟩

/-- Pushing forward a finite family `𝒮` along `σ : V ≃ W` commutes with `finsetUnion`. -/
lemma finsetUnion_image_mapEquiv [DecidableEq V] [DecidableEq W] (σ : V ≃ W)
    (𝒮 : Finset (UniformHypergraph k V)) :
    finsetUnion (𝒮.image (mapEquiv σ)) = (finsetUnion 𝒮).mapEquiv σ := by ext e; simp

/-- A `k`-uniform hypergraph `F` on `V` is a *`1`-factor* of `H` if `F.edges ⊆ H.edges` and every
vertex `v : V` belongs to a unique hyperedge `e ∈ F.edges`. -/
def IsOneFactor (H F : UniformHypergraph k V) : Prop :=
  F.edges ⊆ H.edges ∧ ∀ v : V, ∃! e, e ∈ F.edges ∧ v ∈ e

/-- Definitional unfolding of `H.IsOneFactor F`. -/
lemma isOneFactor_def (H F : UniformHypergraph k V) :
    H.IsOneFactor F = (F.edges ⊆ H.edges ∧ ∀ v : V, ∃! e, e ∈ F.edges ∧ v ∈ e) := by rfl

/-- Logical characterization of `H.IsOneFactor F`. -/
@[simp, grind =] lemma isOneFactor_iff {H F : UniformHypergraph k V} :
    H.IsOneFactor F ↔ F.edges ⊆ H.edges ∧ ∀ v : V, ∃! e, e ∈ F.edges ∧ v ∈ e := by rfl

/-- Degree characterization of `IsOneFactor`: `F.edges ⊆ H.edges` and `∀ v, F.degree v = 1`. -/
theorem isOneFactor_iff_degree [DecidableEq V] {H F : UniformHypergraph k V} :
    H.IsOneFactor F ↔ F.edges ⊆ H.edges ∧ ∀ v : V, F.degree v = 1 := by
  rw [isOneFactor_iff]; refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  rw [degree_def, card_eq_one]
  refine ⟨fun ⟨e, ⟨heF, hve⟩, huniq⟩ ↦ ⟨e, ?_⟩, fun ⟨e, heq⟩ ↦ ?_⟩
  · ext f; rw [mem_incEdges_iff, mem_singleton]
    exact ⟨fun hf ↦ huniq f hf, fun hfe ↦ hfe ▸ ⟨heF, hve⟩⟩
  · exact ⟨e, mem_incEdges_iff.mp (heq ▸ mem_singleton_self e),
      fun f hf ↦ mem_singleton.mp (heq ▸ mem_incEdges_iff.mpr hf)⟩

/-- Every `1`-factor `F` of `H` has `F.edges ⊆ H.edges`. -/
lemma IsOneFactor.edges_subset {H F : UniformHypergraph k V} (h : H.IsOneFactor F) :
    F.edges ⊆ H.edges := (isOneFactor_iff.mp h).1

/-- Distinct hyperedges in a `1`-factor are vertex-disjoint. -/
theorem IsOneFactor.disjoint_of_ne {H F : UniformHypergraph k V} (h : H.IsOneFactor F)
    {e₁ e₂ : Finset V} (he₁ : e₁ ∈ F.edges) (he₂ : e₂ ∈ F.edges) (hne : e₁ ≠ e₂) :
    Disjoint e₁ e₂ :=
  disjoint_left.mpr fun v hv₁ hv₂ ↦
    hne (((isOneFactor_iff.mp h).2 v).unique ⟨he₁, hv₁⟩ ⟨he₂, hv₂⟩)

/-- **Edge-count identity for `1`-factors**: `k * #F.edges = Fintype.card V`. -/
theorem IsOneFactor.mul_card_edges [Fintype V] {H F : UniformHypergraph k V}
    (h : H.IsOneFactor F) : k * #F.edges = Fintype.card V := by
  classical
  have hsum := F.sum_degree_eq_mul_card_edges
  simp only [(isOneFactor_iff_degree.mp h).2, sum_const, card_univ, smul_eq_mul, mul_one] at hsum
  exact hsum.symm

/-- Necessary divisibility condition for a `1`-factor on finite `V`: `k ∣ Fintype.card V`. -/
theorem IsOneFactor.dvd_card_vert [Fintype V] {H F : UniformHypergraph k V}
    (h : H.IsOneFactor F) : k ∣ Fintype.card V := ⟨#F.edges, h.mul_card_edges.symm⟩

private lemma isOneFactor_mapEquiv {σ : V ≃ W} {H F : UniformHypergraph k V}
    (h : H.IsOneFactor F) : (H.mapEquiv σ).IsOneFactor (F.mapEquiv σ) := by
  rw [isOneFactor_iff] at h ⊢
  refine ⟨fun e he ↦ mem_mapEquiv_edges_iff.mpr (h.1 (mem_mapEquiv_edges_iff.mp he)), fun w ↦ ?_⟩
  rcases h.2 (σ.symm w) with ⟨e₀, ⟨he₀, hw₀⟩, huniq⟩
  refine ⟨e₀.map σ.toEmbedding, ⟨map_mem_mapEquiv_edges_iff.mpr he₀,
      mem_map.mpr ⟨σ.symm w, hw₀, σ.apply_symm_apply w⟩⟩, fun e ⟨he, hwe⟩ ↦ ?_⟩
  have he_eq := huniq (e.map σ.symm.toEmbedding)
    ⟨mem_mapEquiv_edges_iff.mp he, mem_map.mpr ⟨w, hwe, rfl⟩⟩
  ext x; rw [← he_eq]; simp

/-- Pushing forward along `σ : V ≃ W` preserves and reflects `IsOneFactor`. -/
theorem isOneFactor_mapEquiv_iff {σ : V ≃ W} {H F : UniformHypergraph k V} :
    (H.mapEquiv σ).IsOneFactor (F.mapEquiv σ) ↔ H.IsOneFactor F := by
  refine ⟨fun h ↦ ?_, isOneFactor_mapEquiv⟩
  have h' := isOneFactor_mapEquiv (σ := σ.symm) h
  rwa [mapEquiv_trans, mapEquiv_trans, Equiv.self_trans_symm, mapEquiv_id, mapEquiv_id] at h'

/-- Transporting `IsOneFactor` along an isomorphism `φ : H₁.Iso H₂`. -/
theorem Iso.isOneFactor_iff {H₁ F : UniformHypergraph k U} {H₂ : UniformHypergraph k V}
    (φ : H₁.Iso H₂) : H₁.IsOneFactor F ↔ H₂.IsOneFactor (F.mapEquiv φ.toEquiv) := by
  rw [← isOneFactor_mapEquiv_iff (σ := φ.toEquiv) (H := H₁) (F := F), φ.mapEquiv_eq]

/-- A finite family `ℱ` of `k`-uniform hypergraphs on `V` is a *`1`-factorization* of `H` if every
`F ∈ ℱ` is a `1`-factor of `H`, distinct members of `ℱ` have disjoint hyperedge sets, and `ℱ`
covers `H.edges`. -/
def IsOneFactorization (H : UniformHypergraph k V) (ℱ : Finset (UniformHypergraph k V)) : Prop :=
  (∀ F ∈ ℱ, H.IsOneFactor F) ∧
    (ℱ : Set (UniformHypergraph k V)).Pairwise (Disjoint on UniformHypergraph.edges) ∧
    ∀ e, e ∈ H.edges ↔ ∃ F ∈ ℱ, e ∈ F.edges

/-- Definitional unfolding of `H.IsOneFactorization ℱ`. -/
lemma isOneFactorization_def (H : UniformHypergraph k V) (ℱ : Finset (UniformHypergraph k V)) :
    H.IsOneFactorization ℱ = ((∀ F ∈ ℱ, H.IsOneFactor F) ∧
      (ℱ : Set (UniformHypergraph k V)).Pairwise (Disjoint on UniformHypergraph.edges) ∧
      ∀ e, e ∈ H.edges ↔ ∃ F ∈ ℱ, e ∈ F.edges) := by rfl

/-- Logical characterization of `H.IsOneFactorization ℱ`. -/
@[simp, grind =] lemma isOneFactorization_iff {H : UniformHypergraph k V}
    {ℱ : Finset (UniformHypergraph k V)} :
    H.IsOneFactorization ℱ ↔ (∀ F ∈ ℱ, H.IsOneFactor F) ∧
      (ℱ : Set (UniformHypergraph k V)).Pairwise (Disjoint on UniformHypergraph.edges) ∧
      ∀ e, e ∈ H.edges ↔ ∃ F ∈ ℱ, e ∈ F.edges := by rfl

/-- The union of all factors in a `1`-factorization `ℱ` of `H` recovers `H`. -/
theorem IsOneFactorization.finsetUnion_eq [DecidableEq V] {H : UniformHypergraph k V}
    {ℱ : Finset (UniformHypergraph k V)} (h : H.IsOneFactorization ℱ) : finsetUnion ℱ = H := by
  ext e; rw [mem_edges_finsetUnion_iff, ← (isOneFactorization_iff.mp h).2.2 e]

/-- Distinct factors in a `1`-factorization have disjoint hyperedge finsets. -/
theorem IsOneFactorization.disjoint_edges {H : UniformHypergraph k V}
    {ℱ : Finset (UniformHypergraph k V)} (h : H.IsOneFactorization ℱ)
    {F₁ F₂ : UniformHypergraph k V} (h₁ : F₁ ∈ ℱ) (h₂ : F₂ ∈ ℱ) (hne : F₁ ≠ F₂) :
    Disjoint F₁.edges F₂.edges := (isOneFactorization_iff.mp h).2.1 h₁ h₂ hne

/-- Every hyperedge `e ∈ H.edges` belongs to a unique `1`-factor in `ℱ`. -/
theorem IsOneFactorization.existsUnique_mem {H : UniformHypergraph k V}
    {ℱ : Finset (UniformHypergraph k V)} (h : H.IsOneFactorization ℱ) :
    ∀ e ∈ H.edges, ∃! F, F ∈ ℱ ∧ e ∈ F.edges := by
  intro e he; rcases ((isOneFactorization_iff.mp h).2.2 e).mp he with ⟨F, hF, heF⟩
  exact ⟨F, ⟨hF, heF⟩, fun F' ⟨hF', heF'⟩ ↦
    by_contra fun hne ↦ disjoint_left.mp (h.disjoint_edges hF' hF hne) heF' heF⟩

/-- **Factor-count identity**: `#ℱ * Fintype.card V = k * #H.edges`. -/
theorem IsOneFactorization.card_mul_card_vert [Fintype V] {H : UniformHypergraph k V}
    {ℱ : Finset (UniformHypergraph k V)} (h : H.IsOneFactorization ℱ) :
    #ℱ * Fintype.card V = k * #H.edges := by
  classical
  have h' := isOneFactorization_iff.mp h
  have hbi : H.edges = ℱ.biUnion UniformHypergraph.edges := by
    rw [← edges_finsetUnion, h.finsetUnion_eq]
  rw [hbi, card_biUnion h'.2.1, mul_sum]
  calc #ℱ * Fintype.card V = ∑ _F ∈ ℱ, Fintype.card V := by rw [sum_const, smul_eq_mul]
    _ = ∑ F ∈ ℱ, k * #F.edges := sum_congr rfl fun F hF ↦ ((h'.1 F hF).mul_card_edges).symm

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rcases m with _ | d; · rfl
    rw [Nat.choose_succ_succ, Nat.mul_add, ih, Nat.choose_one_right]
    simp only [Nat.add_sub_cancel]; ring

private lemma six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rcases m with _ | _ | d; · rfl
    · rfl
    · have h2 : 2 * (d + 2).choose 2 = (d + 2) * (d + 1) := two_mul_choose_two (d + 2)
      have ih' : 6 * (d + 2).choose 3 = (d + 2) * (d + 1) * d := ih
      change 6 * (d + 3).choose 3 = (d + 3) * (d + 2) * (d + 1)
      rw [Nat.choose_succ_succ, Nat.mul_add, ih',
        show 6 * (d + 2).choose 2 = 3 * (2 * (d + 2).choose 2) by ring, h2]; ring

/-- Every `1`-factorization `ℱ` of `complete 3 V` on `n ≥ 3` vertices has cardinality
`(n - 1) * (n - 2) / 2`. -/
theorem IsOneFactorization.card_eq_of_complete_three [Fintype V]
    {ℱ : Finset (UniformHypergraph 3 V)} (hn : 3 ≤ Fintype.card V)
    (h : (complete 3 V).IsOneFactorization ℱ) :
    #ℱ = (Fintype.card V - 1) * (Fintype.card V - 2) / 2 := by
  set n := Fintype.card V
  have hmul : #ℱ * n = 3 * n.choose 3 := by
    simpa [card_edges_complete, n] using h.card_mul_card_vert
  have h6 : (2 * #ℱ) * n = ((n - 1) * (n - 2)) * n := by
    calc (2 * #ℱ) * n = 2 * (#ℱ * n) := by ring
      _ = 6 * n.choose 3 := by rw [hmul]; ring
      _ = n * (n - 1) * (n - 2) := six_mul_choose_three n
      _ = ((n - 1) * (n - 2)) * n := by ring
  rw [← Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) h6, Nat.mul_div_right _ (by omega : 0 < 2)]

private lemma disjoint_edges_mapEquiv_iff {σ : V ≃ W} {F₁ F₂ : UniformHypergraph k V} :
    Disjoint (F₁.mapEquiv σ).edges (F₂.mapEquiv σ).edges ↔ Disjoint F₁.edges F₂.edges := by
  simp only [disjoint_left]
  exact ⟨fun h e he₁ he₂ ↦ h (map_mem_mapEquiv_edges_iff.mpr he₁)
      (map_mem_mapEquiv_edges_iff.mpr he₂),
    fun h e he₁ he₂ ↦ h (mem_mapEquiv_edges_iff.mp he₁) (mem_mapEquiv_edges_iff.mp he₂)⟩

/-- Pushing forward along `σ : V ≃ W` preserves and reflects `IsOneFactorization`. -/
theorem isOneFactorization_mapEquiv_iff [DecidableEq W] {σ : V ≃ W}
    {H : UniformHypergraph k V} {ℱ : Finset (UniformHypergraph k V)} :
    (H.mapEquiv σ).IsOneFactorization (ℱ.image (mapEquiv σ)) ↔ H.IsOneFactorization ℱ := by
  rw [isOneFactorization_iff, isOneFactorization_iff]
  refine and_congr
      (by rw [forall_mem_image]; exact forall₂_congr fun _ _ ↦ isOneFactor_mapEquiv_iff)
    (and_congr ⟨fun hpair F₁ hF₁ F₂ hF₂ hne ↦ ?_, fun hpair G₁ hG₁ G₂ hG₂ hne ↦ ?_⟩
      ⟨fun hcov e₀ ↦ ?_, fun hcov e ↦ ?_⟩)
  · exact disjoint_edges_mapEquiv_iff.mp (hpair (mem_coe.mpr (mem_image_of_mem _ hF₁))
      (mem_coe.mpr (mem_image_of_mem _ hF₂)) fun h ↦ hne (mapEquiv_injective σ h))
  · rcases mem_image.mp (mem_coe.mp hG₁) with ⟨F₁, hF₁, rfl⟩
    rcases mem_image.mp (mem_coe.mp hG₂) with ⟨F₂, hF₂, rfl⟩
    exact disjoint_edges_mapEquiv_iff.mpr (hpair hF₁ hF₂ fun h ↦ hne (congrArg (mapEquiv σ) h))
  · have h := hcov (e₀.map σ.toEmbedding); rw [map_mem_mapEquiv_edges_iff] at h; rw [h]
    simp only [mem_image, exists_exists_and_eq_and, map_mem_mapEquiv_edges_iff]
  · rw [mem_mapEquiv_edges_iff, hcov]
    simp only [mem_image, exists_exists_and_eq_and, mem_mapEquiv_edges_iff]

/-- A `k`-uniform hypergraph `H` on `V` is *`1`-factorable* if it admits a finite `1`-factorization
`ℱ : Finset (UniformHypergraph k V)` satisfying `H.IsOneFactorization ℱ`. -/
@[expose]
def IsOneFactorable (H : UniformHypergraph k V) : Prop :=
  ∃ ℱ : Finset (UniformHypergraph k V), H.IsOneFactorization ℱ

/-- Definitional unfolding of `H.IsOneFactorable`. -/
lemma isOneFactorable_def (H : UniformHypergraph k V) :
    H.IsOneFactorable = ∃ ℱ : Finset (UniformHypergraph k V), H.IsOneFactorization ℱ := rfl

/-- Logical characterization of `H.IsOneFactorable`. -/
lemma isOneFactorable_iff {H : UniformHypergraph k V} :
    H.IsOneFactorable ↔ ∃ ℱ : Finset (UniformHypergraph k V), H.IsOneFactorization ℱ := Iff.rfl

/-- Any `k`-uniform hypergraph with empty hyperedge finset is `1`-factorable (via `ℱ = ∅`). -/
theorem isOneFactorable_of_edges_eq_empty {H : UniformHypergraph k V} (h : H.edges = ∅) :
    H.IsOneFactorable := by
  refine ⟨∅, ?_⟩
  rw [isOneFactorization_iff]
  refine ⟨fun _ hF ↦ (notMem_empty _ hF).elim, by simp, fun e ↦ ?_⟩
  simp [h]

/-- If `H` is `1`-factorable and has at least one hyperedge, then `k ∣ Fintype.card V`. -/
theorem IsOneFactorable.dvd_card_vert_of_nonempty [Fintype V] {H : UniformHypergraph k V}
    (h : H.IsOneFactorable) (hne : H.edges.Nonempty) : k ∣ Fintype.card V := by
  rcases h with ⟨ℱ, hℱ⟩
  rcases hne with ⟨e, he⟩
  rcases ((isOneFactorization_iff.mp hℱ).2.2 e).mp he with ⟨F, hF, _⟩
  exact ((isOneFactorization_iff.mp hℱ).1 F hF).dvd_card_vert

/-- Pushing forward along a bijection `σ : V ≃ W` preserves and reflects `IsOneFactorable`. -/
theorem isOneFactorable_mapEquiv_iff {σ : V ≃ W} {H : UniformHypergraph k V} :
    (H.mapEquiv σ).IsOneFactorable ↔ H.IsOneFactorable := by
  classical
  constructor
  · rintro ⟨ℱ, hℱ⟩
    refine ⟨ℱ.image (mapEquiv σ.symm), ?_⟩
    have h' := (isOneFactorization_mapEquiv_iff (σ := σ.symm)).mpr hℱ
    rwa [mapEquiv_trans, Equiv.self_trans_symm, mapEquiv_id] at h'
  · rintro ⟨ℱ, hℱ⟩
    exact ⟨ℱ.image (mapEquiv σ), (isOneFactorization_mapEquiv_iff (σ := σ)).mpr hℱ⟩

/-! ### Connected, uniform, uniform-connected, and Hamilton–Berge `1`-factorizations -/

private lemma iff_of_mapEquiv [DecidableEq V] [DecidableEq W] {σ : V ≃ W}
    {PV : UniformHypergraph k V → Finset (UniformHypergraph k V) → Prop}
    {PW : UniformHypergraph k W → Finset (UniformHypergraph k W) → Prop}
    (hfwd : ∀ {H : UniformHypergraph k V} {ℱ}, PV H ℱ → PW (H.mapEquiv σ) (ℱ.image (mapEquiv σ)))
    (hbwd : ∀ {H : UniformHypergraph k W} {ℱ},
      PW H ℱ → PV (H.mapEquiv σ.symm) (ℱ.image (mapEquiv σ.symm)))
    {H : UniformHypergraph k V} {ℱ : Finset (UniformHypergraph k V)} :
    PW (H.mapEquiv σ) (ℱ.image (mapEquiv σ)) ↔ PV H ℱ := by
  refine ⟨fun h ↦ ?_, hfwd⟩; have h' := hbwd h
  rwa [mapEquiv_trans, Equiv.self_trans_symm, mapEquiv_id, image_mapEquiv_symm] at h'

/-- A `1`-factorization `ℱ` of `H` is *connected* ($\mathrm{C1F}$) if `F₁.union F₂` is connected
for all distinct `F₁, F₂ ∈ ℱ`. -/
def IsConnectedOneFactorization [DecidableEq V] (H : UniformHypergraph k V)
    (ℱ : Finset (UniformHypergraph k V)) : Prop :=
  H.IsOneFactorization ℱ ∧ ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → (F₁.union F₂).IsConnected

/-- Definitional unfolding of `H.IsConnectedOneFactorization ℱ`. -/
lemma isConnectedOneFactorization_def [DecidableEq V] (H : UniformHypergraph k V)
    (ℱ : Finset (UniformHypergraph k V)) : H.IsConnectedOneFactorization ℱ =
      (H.IsOneFactorization ℱ ∧ ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → (F₁.union F₂).IsConnected) := by rfl

/-- Logical characterization of `H.IsConnectedOneFactorization ℱ`. -/
@[simp, grind =] lemma isConnectedOneFactorization_iff [DecidableEq V] {H : UniformHypergraph k V}
    {ℱ : Finset (UniformHypergraph k V)} : H.IsConnectedOneFactorization ℱ ↔
      H.IsOneFactorization ℱ ∧ ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → (F₁.union F₂).IsConnected := by rfl

/-- Every connected `1`-factorization is a `1`-factorization. -/
lemma IsConnectedOneFactorization.isOneFactorization [DecidableEq V] {H : UniformHypergraph k V}
    {ℱ : Finset (UniformHypergraph k V)} (h : H.IsConnectedOneFactorization ℱ) :
    H.IsOneFactorization ℱ := (isConnectedOneFactorization_iff.mp h).1

/-- Any `1`-factorization with at most one factor is vacuously a connected `1`-factorization. -/
theorem IsConnectedOneFactorization.of_card_le_one [DecidableEq V] {H : UniformHypergraph k V}
    {ℱ : Finset (UniformHypergraph k V)} (h : H.IsOneFactorization ℱ) (hcard : #ℱ ≤ 1) :
    H.IsConnectedOneFactorization ℱ := isConnectedOneFactorization_iff.mpr
  ⟨h, fun F₁ h₁ F₂ h₂ hne ↦ absurd (card_le_one.mp hcard F₁ h₁ F₂ h₂) hne⟩

private lemma isConnectedOneFactorization_mapEquiv [DecidableEq V] [DecidableEq W] {σ : V ≃ W}
    {H : UniformHypergraph k V} {ℱ : Finset (UniformHypergraph k V)}
    (h : H.IsConnectedOneFactorization ℱ) :
    (H.mapEquiv σ).IsConnectedOneFactorization (ℱ.image (mapEquiv σ)) := by
  rcases isConnectedOneFactorization_iff.mp h with ⟨h1, hconn⟩
  refine isConnectedOneFactorization_iff.mpr
    ⟨isOneFactorization_mapEquiv_iff.mpr h1, fun G₁ hG₁ G₂ hG₂ hne ↦ ?_⟩
  rcases mem_image.mp hG₁ with ⟨F₁, hF₁, rfl⟩; rcases mem_image.mp hG₂ with ⟨F₂, hF₂, rfl⟩
  rw [← mapEquiv_union, isConnected_mapEquiv_iff]
  exact hconn F₁ hF₁ F₂ hF₂ fun hEq ↦ hne (congrArg (mapEquiv σ) hEq)

/-- Pushing forward along `σ : V ≃ W` preserves and reflects `IsConnectedOneFactorization`. -/
theorem isConnectedOneFactorization_mapEquiv_iff [DecidableEq V] [DecidableEq W] {σ : V ≃ W}
    {H : UniformHypergraph k V} {ℱ : Finset (UniformHypergraph k V)} :
    (H.mapEquiv σ).IsConnectedOneFactorization (ℱ.image (mapEquiv σ)) ↔
      H.IsConnectedOneFactorization ℱ :=
  iff_of_mapEquiv isConnectedOneFactorization_mapEquiv isConnectedOneFactorization_mapEquiv

/-- A `1`-factorization `ℱ` of `H` is *uniform* ($\mathrm{U1F}$) if there exists a common
subhypergraph `G` of `H` (`G.edges ⊆ H.edges`) to which `F₁.union F₂` is isomorphic for all
distinct `F₁, F₂ ∈ ℱ`. -/
def IsUniformOneFactorization [DecidableEq V] (H : UniformHypergraph k V)
    (ℱ : Finset (UniformHypergraph k V)) : Prop :=
  H.IsOneFactorization ℱ ∧ ∃ G : UniformHypergraph k V, G.edges ⊆ H.edges ∧
    ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → (F₁.union F₂).IsIso G

/-- Definitional unfolding of `H.IsUniformOneFactorization ℱ`. -/
lemma isUniformOneFactorization_def [DecidableEq V] (H : UniformHypergraph k V)
    (ℱ : Finset (UniformHypergraph k V)) : H.IsUniformOneFactorization ℱ =
      (H.IsOneFactorization ℱ ∧ ∃ G : UniformHypergraph k V, G.edges ⊆ H.edges ∧
        ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → (F₁.union F₂).IsIso G) := by rfl

/-- Logical characterization of `H.IsUniformOneFactorization ℱ`. -/
@[simp, grind =] lemma isUniformOneFactorization_iff [DecidableEq V] {H : UniformHypergraph k V}
    {ℱ : Finset (UniformHypergraph k V)} : H.IsUniformOneFactorization ℱ ↔
      H.IsOneFactorization ℱ ∧ ∃ G : UniformHypergraph k V, G.edges ⊆ H.edges ∧
        ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → (F₁.union F₂).IsIso G := by rfl

/-- Every uniform `1`-factorization is a `1`-factorization. -/
lemma IsUniformOneFactorization.isOneFactorization [DecidableEq V] {H : UniformHypergraph k V}
    {ℱ : Finset (UniformHypergraph k V)} (h : H.IsUniformOneFactorization ℱ) :
    H.IsOneFactorization ℱ := (isUniformOneFactorization_iff.mp h).1

/-- Any `1`-factorization with at most one factor is vacuously a uniform `1`-factorization. -/
theorem IsUniformOneFactorization.of_card_le_one [DecidableEq V] {H : UniformHypergraph k V}
    {ℱ : Finset (UniformHypergraph k V)} (h : H.IsOneFactorization ℱ) (hcard : #ℱ ≤ 1) :
    H.IsUniformOneFactorization ℱ := isUniformOneFactorization_iff.mpr
  ⟨h, empty k V, by simp, fun F₁ h₁ F₂ h₂ hne ↦ absurd (card_le_one.mp hcard F₁ h₁ F₂ h₂) hne⟩

/-- Pairwise-isomorphism characterization of uniform `1`-factorizations. -/
theorem isUniformOneFactorization_iff_pairwise_isIso [DecidableEq V] {H : UniformHypergraph k V}
    {ℱ : Finset (UniformHypergraph k V)} : H.IsUniformOneFactorization ℱ ↔ H.IsOneFactorization ℱ ∧
      ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ →
        ∀ F₁' ∈ ℱ, ∀ F₂' ∈ ℱ, F₁' ≠ F₂' → (F₁.union F₂).IsIso (F₁'.union F₂') := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, hpair⟩ ↦ ?_⟩
  · rcases isUniformOneFactorization_iff.mp h with ⟨h1, G, _, hiso⟩
    exact ⟨h1, fun F₁ hF₁ F₂ hF₂ hne F₁' hF₁' F₂' hF₂' hne' ↦
      (hiso F₁ hF₁ F₂ hF₂ hne).trans (hiso F₁' hF₁' F₂' hF₂' hne').symm⟩
  · by_cases hle : #ℱ ≤ 1; · exact IsUniformOneFactorization.of_card_le_one h1 hle
    obtain ⟨F₁', hF₁', F₂', hF₂', hne'⟩ := one_lt_card.mp (not_le.mp hle)
    have h1' := isOneFactorization_iff.mp h1
    refine isUniformOneFactorization_iff.mpr ⟨h1, F₁'.union F₂', ?_,
      fun F₁ hF₁ F₂ hF₂ hne ↦ hpair F₁ hF₁ F₂ hF₂ hne F₁' hF₁' F₂' hF₂' hne'⟩
    rw [edges_union]
    exact union_subset (h1'.1 F₁' hF₁').edges_subset (h1'.1 F₂' hF₂').edges_subset

private lemma union_mem_image_isIso_mapEquiv [DecidableEq V] [DecidableEq W] {σ : V ≃ W}
    {ℱ : Finset (UniformHypergraph k V)} {G : UniformHypergraph k V}
    (hiso : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → (F₁.union F₂).IsIso G)
    {G₁ G₂ : UniformHypergraph k W} (hG₁ : G₁ ∈ ℱ.image (mapEquiv σ))
    (hG₂ : G₂ ∈ ℱ.image (mapEquiv σ)) (hne : G₁ ≠ G₂) :
    (G₁.union G₂).IsIso (G.mapEquiv σ) := by
  rcases mem_image.mp hG₁ with ⟨F₁, hF₁, rfl⟩; rcases mem_image.mp hG₂ with ⟨F₂, hF₂, rfl⟩
  rw [← mapEquiv_union]
  exact (isIso_iff.mpr ⟨((F₁.union F₂).isoMapEquiv σ).symm⟩).trans
    ((hiso F₁ hF₁ F₂ hF₂ fun hEq ↦ hne (congrArg (mapEquiv σ) hEq)).trans
      (isIso_iff.mpr ⟨G.isoMapEquiv σ⟩))

private lemma isUniformOneFactorization_mapEquiv [DecidableEq V] [DecidableEq W] {σ : V ≃ W}
    {H : UniformHypergraph k V} {ℱ : Finset (UniformHypergraph k V)}
    (h : H.IsUniformOneFactorization ℱ) :
    (H.mapEquiv σ).IsUniformOneFactorization (ℱ.image (mapEquiv σ)) := by
  rcases isUniformOneFactorization_iff.mp h with ⟨h1, G, hGsub, hiso⟩
  exact isUniformOneFactorization_iff.mpr ⟨isOneFactorization_mapEquiv_iff.mpr h1, G.mapEquiv σ,
    fun e he ↦ mem_mapEquiv_edges_iff.mpr (hGsub (mem_mapEquiv_edges_iff.mp he)),
    fun _ hG₁ _ hG₂ hne ↦ union_mem_image_isIso_mapEquiv hiso hG₁ hG₂ hne⟩

/-- Pushing forward along `σ : V ≃ W` preserves and reflects `IsUniformOneFactorization`. -/
theorem isUniformOneFactorization_mapEquiv_iff [DecidableEq V] [DecidableEq W] {σ : V ≃ W}
    {H : UniformHypergraph k V} {ℱ : Finset (UniformHypergraph k V)} :
    (H.mapEquiv σ).IsUniformOneFactorization (ℱ.image (mapEquiv σ)) ↔
      H.IsUniformOneFactorization ℱ :=
  iff_of_mapEquiv isUniformOneFactorization_mapEquiv isUniformOneFactorization_mapEquiv

/-- A `1`-factorization `ℱ` of `H` is *uniform-connected* ($\mathrm{UC1F}$) if there exists a
connected subhypergraph `G` of `H` (`G.edges ⊆ H.edges`) to which `F₁.union F₂` is isomorphic for
all distinct `F₁, F₂ ∈ ℱ`. -/
def IsUniformConnectedOneFactorization [DecidableEq V] (H : UniformHypergraph k V)
    (ℱ : Finset (UniformHypergraph k V)) : Prop :=
  H.IsOneFactorization ℱ ∧ ∃ G : UniformHypergraph k V, G.edges ⊆ H.edges ∧ G.IsConnected ∧
    ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → (F₁.union F₂).IsIso G

/-- Definitional unfolding of `H.IsUniformConnectedOneFactorization ℱ`. -/
lemma isUniformConnectedOneFactorization_def [DecidableEq V] (H : UniformHypergraph k V)
    (ℱ : Finset (UniformHypergraph k V)) : H.IsUniformConnectedOneFactorization ℱ =
      (H.IsOneFactorization ℱ ∧ ∃ G : UniformHypergraph k V, G.edges ⊆ H.edges ∧ G.IsConnected ∧
        ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → (F₁.union F₂).IsIso G) := by rfl

/-- Logical characterization of `H.IsUniformConnectedOneFactorization ℱ`. -/
@[simp, grind =] lemma isUniformConnectedOneFactorization_iff [DecidableEq V]
    {H : UniformHypergraph k V} {ℱ : Finset (UniformHypergraph k V)} :
    H.IsUniformConnectedOneFactorization ℱ ↔ H.IsOneFactorization ℱ ∧
      ∃ G : UniformHypergraph k V, G.edges ⊆ H.edges ∧ G.IsConnected ∧
        ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → (F₁.union F₂).IsIso G := by rfl

/-- Every uniform-connected `1`-factorization is a uniform `1`-factorization. -/
theorem IsUniformConnectedOneFactorization.isUniformOneFactorization [DecidableEq V]
    {H : UniformHypergraph k V} {ℱ : Finset (UniformHypergraph k V)}
    (h : H.IsUniformConnectedOneFactorization ℱ) : H.IsUniformOneFactorization ℱ := by
  rcases isUniformConnectedOneFactorization_iff.mp h with ⟨h1, G, hsub, _, hiso⟩
  exact isUniformOneFactorization_iff.mpr ⟨h1, G, hsub, hiso⟩

/-- Every uniform-connected `1`-factorization is a connected `1`-factorization. -/
theorem IsUniformConnectedOneFactorization.isConnectedOneFactorization [DecidableEq V]
    {H : UniformHypergraph k V} {ℱ : Finset (UniformHypergraph k V)}
    (h : H.IsUniformConnectedOneFactorization ℱ) : H.IsConnectedOneFactorization ℱ := by
  rcases isUniformConnectedOneFactorization_iff.mp h with ⟨h1, G, _, hGconn, hiso⟩
  refine isConnectedOneFactorization_iff.mpr ⟨h1, fun F₁ hF₁ F₂ hF₂ hne ↦ ?_⟩
  rcases isIso_iff.mp (hiso F₁ hF₁ F₂ hF₂ hne) with ⟨φ⟩; exact φ.isConnected_iff.mpr hGconn

/-- When `2 ≤ #ℱ`, `ℱ` is a $\mathrm{UC1F}$ of `H` iff `ℱ` is both a $\mathrm{U1F}$ and a
$\mathrm{C1F}$ of `H`. -/
theorem isUniformConnectedOneFactorization_iff_of_two_le_card [DecidableEq V]
    {H : UniformHypergraph k V} {ℱ : Finset (UniformHypergraph k V)} (h2 : 2 ≤ #ℱ) :
    H.IsUniformConnectedOneFactorization ℱ ↔
      H.IsUniformOneFactorization ℱ ∧ H.IsConnectedOneFactorization ℱ := by
  refine ⟨fun h ↦ ⟨h.isUniformOneFactorization, h.isConnectedOneFactorization⟩, fun ⟨hu, hc⟩ ↦ ?_⟩
  rcases isUniformOneFactorization_iff.mp hu with ⟨h1, G, hsub, hiso⟩
  rcases isConnectedOneFactorization_iff.mp hc with ⟨_, hconn⟩
  obtain ⟨F₁, hF₁, F₂, hF₂, hne⟩ := one_lt_card.mp h2
  rcases isIso_iff.mp (hiso F₁ hF₁ F₂ hF₂ hne) with ⟨φ⟩
  exact isUniformConnectedOneFactorization_iff.mpr
    ⟨h1, G, hsub, φ.isConnected_iff.mp (hconn F₁ hF₁ F₂ hF₂ hne), hiso⟩

/-- When `H` is connected, `ℱ` is a $\mathrm{UC1F}$ of `H` iff `ℱ` is both a $\mathrm{U1F}$ and a
$\mathrm{C1F}$ of `H`. -/
theorem isUniformConnectedOneFactorization_iff_of_isConnected [DecidableEq V]
    {H : UniformHypergraph k V} {ℱ : Finset (UniformHypergraph k V)} (hH : H.IsConnected) :
    H.IsUniformConnectedOneFactorization ℱ ↔
      H.IsUniformOneFactorization ℱ ∧ H.IsConnectedOneFactorization ℱ := by
  by_cases h2 : 2 ≤ #ℱ; · exact isUniformConnectedOneFactorization_iff_of_two_le_card h2
  refine ⟨fun h ↦ ⟨h.isUniformOneFactorization, h.isConnectedOneFactorization⟩, fun ⟨hu, _⟩ ↦ ?_⟩
  have hle : #ℱ ≤ 1 := by omega
  exact isUniformConnectedOneFactorization_iff.mpr ⟨hu.isOneFactorization, H, Subset.rfl, hH,
    fun F₁ hF₁ F₂ hF₂ hne ↦ absurd (card_le_one.mp hle F₁ hF₁ F₂ hF₂) hne⟩

private lemma isUniformConnectedOneFactorization_mapEquiv [DecidableEq V] [DecidableEq W]
    {σ : V ≃ W} {H : UniformHypergraph k V} {ℱ : Finset (UniformHypergraph k V)}
    (h : H.IsUniformConnectedOneFactorization ℱ) :
    (H.mapEquiv σ).IsUniformConnectedOneFactorization (ℱ.image (mapEquiv σ)) := by
  rcases isUniformConnectedOneFactorization_iff.mp h with ⟨h1, G, hGsub, hGconn, hiso⟩
  exact isUniformConnectedOneFactorization_iff.mpr ⟨isOneFactorization_mapEquiv_iff.mpr h1,
    G.mapEquiv σ, fun e he ↦ mem_mapEquiv_edges_iff.mpr (hGsub (mem_mapEquiv_edges_iff.mp he)),
    isConnected_mapEquiv_iff.mpr hGconn,
    fun _ hG₁ _ hG₂ hne ↦ union_mem_image_isIso_mapEquiv hiso hG₁ hG₂ hne⟩

/-- Pushing forward along `σ : V ≃ W` preserves and reflects
`IsUniformConnectedOneFactorization`. -/
theorem isUniformConnectedOneFactorization_mapEquiv_iff [DecidableEq V] [DecidableEq W]
    {σ : V ≃ W} {H : UniformHypergraph k V} {ℱ : Finset (UniformHypergraph k V)} :
    (H.mapEquiv σ).IsUniformConnectedOneFactorization (ℱ.image (mapEquiv σ)) ↔
      H.IsUniformConnectedOneFactorization ℱ :=
  iff_of_mapEquiv isUniformConnectedOneFactorization_mapEquiv
    isUniformConnectedOneFactorization_mapEquiv

/-- A `1`-factorization `ℱ` of a `k`-uniform hypergraph `H` is *Hamilton–Berge* ($\mathrm{HB1F}$)
if for every `𝒮 ⊆ ℱ` with `#𝒮 = k`, `finsetUnion 𝒮` admits a Hamilton Berge cycle. -/
def IsHamiltonBergeOneFactorization [DecidableEq V] (H : UniformHypergraph k V)
    (ℱ : Finset (UniformHypergraph k V)) : Prop :=
  H.IsOneFactorization ℱ ∧ ∀ 𝒮 ⊆ ℱ, #𝒮 = k → (finsetUnion 𝒮).HasHamiltonBergeCycle

/-- Definitional unfolding of `H.IsHamiltonBergeOneFactorization ℱ`. -/
lemma isHamiltonBergeOneFactorization_def [DecidableEq V] (H : UniformHypergraph k V)
    (ℱ : Finset (UniformHypergraph k V)) : H.IsHamiltonBergeOneFactorization ℱ =
      (H.IsOneFactorization ℱ ∧ ∀ 𝒮 ⊆ ℱ, #𝒮 = k → (finsetUnion 𝒮).HasHamiltonBergeCycle) := by rfl

/-- Logical characterization of `H.IsHamiltonBergeOneFactorization ℱ`. -/
@[simp, grind =] lemma isHamiltonBergeOneFactorization_iff [DecidableEq V]
    {H : UniformHypergraph k V} {ℱ : Finset (UniformHypergraph k V)} :
    H.IsHamiltonBergeOneFactorization ℱ ↔
      H.IsOneFactorization ℱ ∧ ∀ 𝒮 ⊆ ℱ, #𝒮 = k → (finsetUnion 𝒮).HasHamiltonBergeCycle := by rfl

/-- Every Hamilton–Berge `1`-factorization is a `1`-factorization. -/
lemma IsHamiltonBergeOneFactorization.isOneFactorization [DecidableEq V]
    {H : UniformHypergraph k V} {ℱ : Finset (UniformHypergraph k V)}
    (h : H.IsHamiltonBergeOneFactorization ℱ) : H.IsOneFactorization ℱ :=
  (isHamiltonBergeOneFactorization_iff.mp h).1

/-- In any Hamilton–Berge `1`-factorization `ℱ` of `H`, every `k`-subset `𝒮 ⊆ ℱ` has connected
union `finsetUnion 𝒮`. -/
theorem IsHamiltonBergeOneFactorization.isConnected_finsetUnion [DecidableEq V]
    {H : UniformHypergraph k V} {ℱ 𝒮 : Finset (UniformHypergraph k V)}
    (h : H.IsHamiltonBergeOneFactorization ℱ) (h𝒮 : 𝒮 ⊆ ℱ) (hcard : #𝒮 = k) :
    (finsetUnion 𝒮).IsConnected :=
  ((isHamiltonBergeOneFactorization_iff.mp h).2 𝒮 h𝒮 hcard).isConnected

/-- Any `1`-factorization `ℱ` with `#ℱ < k` is vacuously a Hamilton–Berge `1`-factorization. -/
theorem IsHamiltonBergeOneFactorization.of_card_lt [DecidableEq V]
    {H : UniformHypergraph k V} {ℱ : Finset (UniformHypergraph k V)}
    (h : H.IsOneFactorization ℱ) (hlt : #ℱ < k) : H.IsHamiltonBergeOneFactorization ℱ :=
  isHamiltonBergeOneFactorization_iff.mpr ⟨h, fun _ h𝒮 hcard ↦ by
    have hle := card_le_card h𝒮; omega⟩

private lemma isHamiltonBergeOneFactorization_mapEquiv [DecidableEq V] [DecidableEq W]
    {σ : V ≃ W} {H : UniformHypergraph k V} {ℱ : Finset (UniformHypergraph k V)}
    (h : H.IsHamiltonBergeOneFactorization ℱ) :
    (H.mapEquiv σ).IsHamiltonBergeOneFactorization (ℱ.image (mapEquiv σ)) := by
  rcases isHamiltonBergeOneFactorization_iff.mp h with ⟨h1, hhb⟩
  refine isHamiltonBergeOneFactorization_iff.mpr
    ⟨isOneFactorization_mapEquiv_iff.mpr h1, fun 𝒯 h𝒯 hcard ↦ ?_⟩
  let 𝒮 : Finset (UniformHypergraph k V) := 𝒯.image (mapEquiv σ.symm)
  have h𝒮_sub : 𝒮 ⊆ ℱ := by
    have himg := image_subset_image (f := mapEquiv σ.symm) h𝒯; rwa [image_mapEquiv_symm] at himg
  have h𝒮_card : #𝒮 = k := by rw [card_image_of_injective _ (mapEquiv_injective σ.symm), hcard]
  have h𝒯_eq : 𝒯 = 𝒮.image (mapEquiv σ) := by simpa [𝒮] using (image_mapEquiv_symm σ.symm 𝒯).symm
  rw [h𝒯_eq, finsetUnion_image_mapEquiv, hasHamiltonBergeCycle_mapEquiv_iff]
  exact hhb 𝒮 h𝒮_sub h𝒮_card

/-- Pushing forward along `σ : V ≃ W` preserves and reflects `IsHamiltonBergeOneFactorization`. -/
theorem isHamiltonBergeOneFactorization_mapEquiv_iff [DecidableEq V] [DecidableEq W]
    {σ : V ≃ W} {H : UniformHypergraph k V} {ℱ : Finset (UniformHypergraph k V)} :
    (H.mapEquiv σ).IsHamiltonBergeOneFactorization (ℱ.image (mapEquiv σ)) ↔
      H.IsHamiltonBergeOneFactorization ℱ :=
  iff_of_mapEquiv isHamiltonBergeOneFactorization_mapEquiv
    isHamiltonBergeOneFactorization_mapEquiv

/-! ### Non-vacuity and sharpness witnesses on `Fin 3` and `Fin 6` -/

private lemma not_isConnected_of_closed_finset {k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} (S : Finset V) (u v : V) (hu : u ∈ S) (hv : v ∉ S)
    (hcl : ∀ e ∈ H.edges, (e ∩ S).Nonempty → e ⊆ S) : ¬ H.IsConnected := by
  rw [isConnected_iff, Hypergraph.isConnected_def]; rintro ⟨_, hreach⟩
  rcases (Hypergraph.vertReachable_def _ _ _).mp
      (hreach (mem_toHypergraph_vertexSet u) (mem_toHypergraph_vertexSet v)) with ⟨_, _, hrel⟩
  have hmem : ∀ {x y : V}, Relation.ReflTransGen H.toHypergraph.Adj x y → x ∈ S → y ∈ S := by
    intro x y hr hx; induction hr with
    | refl => exact hx
    | tail _ hadj ih =>
      rcases hadj with ⟨_, _, he, hze, hye⟩; rw [toHypergraph_edgeSet] at he
      rcases he with ⟨f, hf, rfl⟩
      exact hcl f hf ⟨_, mem_inter.mpr ⟨mem_coe.mp hze, ih⟩⟩ (mem_coe.mp hye)
  exact hv (hmem hrel hu)

private lemma complete_three_fin3_isOneFactorization :
    (complete 3 (Fin 3)).IsOneFactorization {complete 3 (Fin 3)} := by
  refine isOneFactorization_iff.mpr ⟨fun F hF ↦ ?_, by simp, fun _ ↦ by simp⟩
  rw [mem_singleton.mp hF, isOneFactor_iff]
  exact ⟨Subset.rfl, fun v ↦ ⟨univ, ⟨mem_edges_complete.mpr (by simp), mem_univ v⟩,
    fun e ⟨he, _⟩ ↦ eq_univ_of_card e (mem_edges_complete.mp he)⟩⟩

private lemma empty_three_fin3_isOneFactorization : (empty 3 (Fin 3)).IsOneFactorization ∅ :=
  isOneFactorization_iff.mpr ⟨fun _ h ↦ absurd h (notMem_empty _), by simp, fun _ ↦ by simp⟩

/-- Concrete positive and negative witnesses on `Fin 3` (`complete 3 (Fin 3)` and
`empty 3 (Fin 3)`), including sharpness of `(hH : H.IsConnected)` and `(h2 : 2 ≤ #ℱ)`. -/
theorem exists_factorization_witnesses_fin_three :
    (complete 3 (Fin 3)).IsConnected ∧
      (complete 3 (Fin 3)).IsUniformConnectedOneFactorization {complete 3 (Fin 3)} ∧
      (complete 3 (Fin 3)).IsHamiltonBergeOneFactorization {complete 3 (Fin 3)} ∧
      ¬ (complete 3 (Fin 3)).HasHamiltonBergeCycle ∧
      (empty 3 (Fin 3)).IsUniformOneFactorization ∅ ∧
      (empty 3 (Fin 3)).IsConnectedOneFactorization ∅ ∧
      ¬ (empty 3 (Fin 3)).IsUniformConnectedOneFactorization ∅ := by
  have hconn : (complete 3 (Fin 3)).IsConnected :=
    isConnected_complete (Or.inr ⟨by decide, by decide⟩)
  have h1f := complete_three_fin3_isOneFactorization
  refine ⟨hconn,
    (isUniformConnectedOneFactorization_iff_of_isConnected hconn).mpr
      ⟨IsUniformOneFactorization.of_card_le_one h1f (by simp),
        IsConnectedOneFactorization.of_card_le_one h1f (by simp)⟩,
    IsHamiltonBergeOneFactorization.of_card_lt h1f (by simp), fun h ↦ ?_,
    IsUniformOneFactorization.of_card_le_one empty_three_fin3_isOneFactorization (by simp),
    IsConnectedOneFactorization.of_card_le_one empty_three_fin3_isOneFactorization (by simp),
    fun h ↦ ?_⟩
  · rcases Hypergraph.hasHamiltonBergeCycle_iff.mp (hasHamiltonBergeCycle_iff.mp h)
      with ⟨_, w, hw, _⟩
    rcases Hypergraph.Walk.isCycle_iff.mp hw with ⟨hlen, _, hedges_nd⟩
    have hsub : w.edges.toFinset ⊆ {(Set.univ : Set (Fin 3))} := fun s hs ↦ by
      have hsE := w.mem_edgeSet_of_mem_edges (List.mem_toFinset.mp hs)
      rw [toHypergraph_edgeSet] at hsE; rcases hsE with ⟨e, he, rfl⟩
      rw [eq_univ_of_card e (mem_edges_complete.mp he)]; simp
    have hle : w.length ≤ 1 := by
      rw [← w.length_edges, ← List.toFinset_card_of_nodup hedges_nd]
      exact (card_le_card hsub).trans (by simp)
    omega
  · rcases isUniformConnectedOneFactorization_iff.mp h with ⟨_, G, hGsub, hGconn, _⟩
    exact not_isConnected_of_closed_finset ({0} : Finset (Fin 3)) 0 1 (by decide) (by decide)
      (fun e he _ ↦ absurd (hGsub he) (by simp)) hGconn

private def factor6A : UniformHypergraph 3 (Fin 6) :=
  ⟨{{0, 1, 2}, {3, 4, 5}}, fun e he ↦ by revert e he; decide⟩

private def factor6B : UniformHypergraph 3 (Fin 6) :=
  ⟨{{0, 1, 3}, {2, 4, 5}}, fun e he ↦ by revert e he; decide⟩

private def factor6C : UniformHypergraph 3 (Fin 6) :=
  ⟨{{0, 2, 4}, {1, 3, 5}}, fun e he ↦ by revert e he; decide⟩

private def twoTrianglesFin6 : UniformHypergraph 2 (Fin 6) :=
  ⟨{{0, 1}, {1, 2}, {0, 2}, {3, 4}, {4, 5}, {3, 5}}, fun e he ↦ by revert e he; decide⟩

private def cyclicPermFin6 : Equiv.Perm (Fin 6) where
  toFun | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 5 | 4 => 2 | 5 => 4
  invFun | 0 => 2 | 1 => 0 | 2 => 4 | 3 => 1 | 4 => 5 | 5 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private lemma factor6A_not_isConnected : ¬ factor6A.IsConnected :=
  not_isConnected_of_closed_finset ({0, 1, 2} : Finset (Fin 6)) 0 3 (by decide) (by decide)
    fun e he hne ↦ by revert e he hne; decide

private lemma factor6AB_isConnected : (factor6A.union factor6B).IsConnected := by
  let U := factor6A.union factor6B
  have reach (a b : Fin 6) (e : Finset (Fin 6)) (h : e ∈ factor6A.edges ∨ e ∈ factor6B.edges)
      (hm : a ∈ e ∧ b ∈ e) : U.toHypergraph.VertReachable a b :=
    Hypergraph.VertReachable.of_mem_edgeSet
      (coe_mem_toHypergraph_edgeSet.mpr (mem_union_edges_iff.mpr h))
      (mem_coe.mpr hm.1) (mem_coe.mpr hm.2)
  have h03 := reach 0 3 {0, 1, 3} (Or.inr (by decide)) (by decide)
  have h0x : ∀ x : Fin 6, U.toHypergraph.VertReachable 0 x := fun x ↦ by
    fin_cases x
    exacts [Hypergraph.VertReachable.refl (mem_toHypergraph_vertexSet 0),
      reach 0 1 {0, 1, 2} (Or.inl (by decide)) (by decide),
      reach 0 2 {0, 1, 2} (Or.inl (by decide)) (by decide), h03,
      h03.trans (reach 3 4 {3, 4, 5} (Or.inl (by decide)) (by decide)),
      h03.trans (reach 3 5 {3, 4, 5} (Or.inl (by decide)) (by decide))]
  exact isConnected_iff.mpr ((Hypergraph.isConnected_def _).mpr
    ⟨⟨0, mem_toHypergraph_vertexSet 0⟩, fun u _ v _ ↦ (h0x u).symm.trans (h0x v)⟩)

private lemma sixEdgeFin6_hasHamiltonBergeCycle :
    (finsetUnion ({factor6A, factor6B, factor6C} : Finset _)).HasHamiltonBergeCycle := by
  set H₆ := finsetUnion ({factor6A, factor6B, factor6C} : Finset _)
  let step {z : Fin 6} (a : Fin 6) (e : Finset (Fin 6)) (F : UniformHypergraph 3 (Fin 6))
      (b : Fin 6) (hF : F ∈ ({factor6A, factor6B, factor6C} : Finset _))
      (h : e ∈ F.edges ∧ a ∈ e ∧ b ∈ e ∧ a ≠ b) (p : H₆.toHypergraph.Walk b z) :
      H₆.toHypergraph.Walk a z :=
    Hypergraph.Walk.cons (e : Set (Fin 6))
      (coe_mem_toHypergraph_edgeSet.mpr (mem_edges_finsetUnion_iff.mpr ⟨F, hF, h.1⟩))
      (mem_coe.mpr h.2.1) (mem_coe.mpr h.2.2.1) h.2.2.2 p
  let c : H₆.toHypergraph.Walk 0 0 :=
    step 0 {0, 1, 2} factor6A 1 (by simp) (by decide) <|
    step 1 {0, 1, 3} factor6B 3 (by simp) (by decide) <|
    step 3 {1, 3, 5} factor6C 5 (by simp) (by decide) <|
    step 5 {3, 4, 5} factor6A 4 (by simp) (by decide) <|
    step 4 {2, 4, 5} factor6B 2 (by simp) (by decide) <|
    step 2 {0, 2, 4} factor6C 0 (by simp) (by decide)
      (Hypergraph.Walk.nil (mem_toHypergraph_vertexSet 0))
  refine hasHamiltonBergeCycle_iff.mpr (Hypergraph.hasHamiltonBergeCycle_iff.mpr
    ⟨0, c, ?_, fun v _ ↦ by fin_cases v <;> simp [c, step]⟩)
  rw [Hypergraph.Walk.isCycle_iff]
  have hvt : c.vertices.tail = ([1, 3, 5, 4, 2, 0] : List (Fin 6)) := rfl
  have hmap : c.edges = ([({0, 1, 2} : Finset (Fin 6)), {0, 1, 3}, {1, 3, 5}, {3, 4, 5},
    {2, 4, 5}, {0, 2, 4}].map (fun s : Finset (Fin 6) ↦ (s : Set (Fin 6)))) := rfl
  rw [hvt, hmap, List.nodup_map_iff Finset.coe_injective]
  exact ⟨by simp [c, step], by decide, by decide⟩

/-- Concrete positive and negative witnesses on `Fin 6`: a non-vacuous `3`-factor $\mathrm{UC1F}$
and $\mathrm{HB1F}$, a disconnected `2`-edge single-factor sharpness witness, and a disconnected
`2`-regular `2`-uniform hypergraph ($K_3 \sqcup K_3$) admitting no `1`-factor. -/
theorem exists_factorization_witnesses_fin_six :
    (∃ (H : UniformHypergraph 3 (Fin 6)) (ℱ : Finset (UniformHypergraph 3 (Fin 6))),
      #ℱ = 3 ∧ H.HasHamiltonBergeCycle ∧ H.IsUniformConnectedOneFactorization ℱ ∧
        H.IsHamiltonBergeOneFactorization ℱ) ∧
    (∃ (H : UniformHypergraph 3 (Fin 6)) (ℱ : Finset (UniformHypergraph 3 (Fin 6))),
      #H.edges = 2 ∧ ¬ H.IsConnected ∧ ¬ H.HasHamiltonBergeCycle ∧
        H.IsUniformOneFactorization ℱ ∧ H.IsConnectedOneFactorization ℱ ∧
        ¬ H.IsUniformConnectedOneFactorization ℱ) ∧
    (∃ H : UniformHypergraph 2 (Fin 6),
      (∀ v : Fin 6, H.degree v = 2) ∧ ¬ H.IsConnected ∧ ¬ ∃ F, H.IsOneFactor F) := by
  refine ⟨?_, ?_, ?_⟩
  · let ℱ₆ : Finset (UniformHypergraph 3 (Fin 6)) := {factor6A, factor6B, factor6C}
    let H₆ := finsetUnion ℱ₆
    have ne6 {X Y : UniformHypergraph 3 (Fin 6)} (e : Finset (Fin 6))
        (h : e ∈ X.edges ∧ e ∉ Y.edges) : X ≠ Y := fun hEq ↦ h.2 (congrArg edges hEq ▸ h.1)
    have hcard : #ℱ₆ = 3 := by
      simp [ℱ₆, ne6 {0, 1, 2} (by decide : _ ∈ factor6A.edges ∧ _ ∉ factor6B.edges),
        ne6 {0, 1, 2} (by decide : _ ∈ factor6A.edges ∧ _ ∉ factor6C.edges),
        ne6 {0, 1, 3} (by decide : _ ∈ factor6B.edges ∧ _ ∉ factor6C.edges)]
    have h1f_mem : ∀ F ∈ ℱ₆, H₆.IsOneFactor F := fun F hF ↦ by
      refine isOneFactor_iff_degree.mpr ⟨edges_subset_finsetUnion hF, ?_⟩
      simp only [ℱ₆, mem_insert, mem_singleton] at hF
      rcases hF with rfl | rfl | rfl <;> (intro v; rw [degree_def, incEdges_def]; revert v; decide)
    have h1f : H₆.IsOneFactorization ℱ₆ := by
      refine isOneFactorization_iff.mpr ⟨h1f_mem, fun F₁ hF₁ F₂ hF₂ hne ↦ ?_,
        fun _ ↦ mem_edges_finsetUnion_iff⟩
      simp only [ℱ₆, mem_coe, mem_insert, mem_singleton] at hF₁ hF₂
      rcases hF₁ with rfl | rfl | rfl <;> rcases hF₂ with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | exact disjoint_left.mpr (by decide)
    have mapCyc {X Y : UniformHypergraph 3 (Fin 6)}
        (h : ∀ e : Finset (Fin 6), e.map cyclicPermFin6.symm.toEmbedding ∈ X.edges ↔
          e ∈ Y.edges) : X.mapEquiv cyclicPermFin6 = Y := by
      ext e; rw [mem_mapEquiv_edges_iff]; exact h e
    have hAB : factor6A.mapEquiv cyclicPermFin6 = factor6B := mapCyc (by decide)
    have hBC : factor6B.mapEquiv cyclicPermFin6 = factor6C := mapCyc (by decide)
    have hCA : factor6C.mapEquiv cyclicPermFin6 = factor6A := mapCyc (by decide)
    have hmapAB : (factor6A.union factor6B).mapEquiv cyclicPermFin6 = factor6B.union factor6C := by
      rw [mapEquiv_union, hAB, hBC]
    have hmapBC : (factor6B.union factor6C).mapEquiv cyclicPermFin6 = factor6C.union factor6A := by
      rw [mapEquiv_union, hBC, hCA]
    have hisoBC : (factor6B.union factor6C).IsIso (factor6A.union factor6B) :=
      isIso_iff.mpr ⟨(hmapAB ▸ (factor6A.union factor6B).isoMapEquiv cyclicPermFin6).symm⟩
    have hisoCA : (factor6C.union factor6A).IsIso (factor6A.union factor6B) :=
      (isIso_iff.mpr ⟨(hmapBC ▸ (factor6B.union factor6C).isoMapEquiv cyclicPermFin6).symm⟩ :
        (factor6C.union factor6A).IsIso (factor6B.union factor6C)).trans hisoBC
    have hsubAB : (factor6A.union factor6B).edges ⊆ H₆.edges := by
      rw [edges_union]; exact union_subset (h1f_mem factor6A (by simp [ℱ₆])).edges_subset
        (h1f_mem factor6B (by simp [ℱ₆])).edges_subset
    have huc1f : H₆.IsUniformConnectedOneFactorization ℱ₆ := by
      refine isUniformConnectedOneFactorization_iff.mpr
        ⟨h1f, factor6A.union factor6B, hsubAB, factor6AB_isConnected, fun F₁ hF₁ F₂ hF₂ hne ↦ ?_⟩
      simp only [ℱ₆, mem_insert, mem_singleton] at hF₁ hF₂
      rcases hF₁ with rfl | rfl | rfl <;> rcases hF₂ with rfl | rfl | rfl
      exacts [absurd rfl hne, isIso_refl _, union_comm factor6A factor6C ▸ hisoCA,
        union_comm factor6B factor6A ▸ isIso_refl _, absurd rfl hne, hisoBC,
        hisoCA, union_comm factor6C factor6B ▸ hisoBC, absurd rfl hne]
    refine ⟨H₆, ℱ₆, hcard, sixEdgeFin6_hasHamiltonBergeCycle, huc1f,
      isHamiltonBergeOneFactorization_iff.mpr ⟨h1f, fun 𝒮 h𝒮 hcard𝒮 ↦ ?_⟩⟩
    rw [eq_of_subset_of_card_le h𝒮 (by omega)]; exact sixEdgeFin6_hasHamiltonBergeCycle
  · have h1fA : factor6A.IsOneFactorization {factor6A} := by
      refine isOneFactorization_iff.mpr ⟨fun F hF ↦ ?_, by simp, fun _ ↦ by simp⟩
      rw [mem_singleton.mp hF]
      exact isOneFactor_iff_degree.mpr
        ⟨Subset.rfl, fun v ↦ by rw [degree_def, incEdges_def]; revert v; decide⟩
    refine ⟨factor6A, {factor6A}, by decide, factor6A_not_isConnected,
      fun h ↦ factor6A_not_isConnected h.isConnected,
      IsUniformOneFactorization.of_card_le_one h1fA (by simp),
      IsConnectedOneFactorization.of_card_le_one h1fA (by simp), fun h ↦ ?_⟩
    rcases isUniformConnectedOneFactorization_iff.mp h with ⟨_, _, hGsub, hGconn, _⟩
    exact factor6A_not_isConnected (hGconn.mono_edges hGsub)
  · have hcl : ∀ e ∈ twoTrianglesFin6.edges,
        (e ∩ ({0, 1, 2} : Finset (Fin 6))).Nonempty → e ⊆ ({0, 1, 2} : Finset (Fin 6)) := by decide
    refine ⟨twoTrianglesFin6, fun v ↦ by rw [degree_def, incEdges_def]; revert v; decide,
      not_isConnected_of_closed_finset ({0, 1, 2} : Finset (Fin 6)) 0 3 (by decide) (by decide)
        hcl, ?_⟩
    rintro ⟨F, hF⟩; rcases isOneFactor_iff.mp hF with ⟨hFsub, hFuniq⟩
    obtain ⟨e₀, ⟨he₀, h0⟩, _⟩ := hFuniq 0
    obtain ⟨e₁, ⟨he₁, h1⟩, _⟩ := hFuniq 1
    obtain ⟨e₂, ⟨he₂, h2⟩, _⟩ := hFuniq 2
    have hnot_disj : ∀ a ∈ F.edges, a ⊆ ({0, 1, 2} : Finset (Fin 6)) → a ≠ e₀ → False :=
      fun a ha hsa hne ↦ by
        have hcard := card_le_card
          (union_subset (hcl e₀ (hFsub he₀) ⟨0, mem_inter.mpr ⟨h0, by decide⟩⟩) hsa)
        rw [card_union_of_disjoint (hF.disjoint_of_ne he₀ ha hne.symm),
          F.edge_card e₀ he₀, F.edge_card a ha] at hcard
        exact absurd hcard (by decide)
    have he10 : e₁ = e₀ := by_contra
      (hnot_disj e₁ he₁ (hcl e₁ (hFsub he₁) ⟨1, mem_inter.mpr ⟨h1, by decide⟩⟩))
    have he20 : e₂ = e₀ := by_contra
      (hnot_disj e₂ he₂ (hcl e₂ (hFsub he₂) ⟨2, mem_inter.mpr ⟨h2, by decide⟩⟩))
    have h3le : ({0, 1, 2} : Finset (Fin 6)) ⊆ e₀ := fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx
      exact hx.elim (· ▸ h0) (·.elim (· ▸ he10 ▸ h1) (· ▸ he20 ▸ h2))
    exact absurd ((card_le_card h3le).trans_eq (F.edge_card e₀ he₀)) (by decide)

end TauCeti.UniformHypergraph
