/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SurfaceEmbedding.Basic

import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Cycle Families, $\mathbb{F}_2$ Face Sums, and Vertex-Link Arc Splitting

This module provides the foundational definitions and vertex-link splitting machinery for
$\mathbb{F}_2$ surface homology and combinatorial cutting along pairwise vertex-disjoint simple
cycles in a closed 2-cell surface embedding `Φ : G.SurfaceEmbedding`:

1. **Cycle families**: `SimpleGraph.cycleFamilyEdges`, `SimpleGraph.cycleFamilyVertices`, and
   `SimpleGraph.exists_unique_cycle_germs` (every vertex on a simple cycle `p` has two distinct
   incident cycle darts, one forward in `p.darts` and one whose reverse lies in `p.darts`).
2. **$\mathbb{F}_2$ face sums**: `SurfaceEmbedding.faceSumEdges`,
   `SurfaceEmbedding.natCard_corners_edge_eq_two`,
   `SurfaceEmbedding.mem_faceSumEdges_iff_exists_corners`, `SurfaceEmbedding.faceSumEdges_compl`,
   `SurfaceEmbedding.IsSurfaceSeparating`, and `SurfaceEmbedding.IsHomologicallyIndependent`.
3. **Vertex-link arc splitting**: `TauCeti.SurfaceModel.existsUnique_linkPartner` and
   `TauCeti.SurfaceModel.exists_link_arc_split` (two distinct germs at a vertex of a closed
   `SurfaceModel` split its circle link into two edge-disjoint corner arcs indexed by `Bool`).

## Main declarations

* `SimpleGraph.cycleFamilyEdges`, `SimpleGraph.cycleFamilyVertices`,
  `SimpleGraph.exists_unique_cycle_germs`.
* `SimpleGraph.SurfaceEmbedding.faceSumEdges`,
  `SimpleGraph.SurfaceEmbedding.natCard_corners_edge_eq_two`,
  `SimpleGraph.SurfaceEmbedding.mem_faceSumEdges_iff_exists_corners`,
  `SimpleGraph.SurfaceEmbedding.faceSumEdges_compl`.
* `SimpleGraph.SurfaceEmbedding.IsSurfaceSeparating`,
  `SimpleGraph.SurfaceEmbedding.IsHomologicallyIndependent`.
* `TauCeti.SurfaceModel.existsUnique_linkPartner`,
  `TauCeti.SurfaceModel.exists_link_arc_split`.
-/

public section

universe u w

namespace SimpleGraph

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

/-! ### Cycle Families -/

section CycleFamily

variable {V : Type u} {G : SimpleGraph V} {ι : Type*}

/-- The union of edge sets of the cycles indexed by `S : Set ι`. -/
def cycleFamilyEdges (base : ι → V) (cyc : ∀ i, G.Walk (base i) (base i)) (S : Set ι) :
    Set (Sym2 V) :=
  {e | ∃ i ∈ S, e ∈ (cyc i).edges}

theorem cycleFamilyEdges_def (base : ι → V) (cyc : ∀ i, G.Walk (base i) (base i)) (S : Set ι) :
    cycleFamilyEdges base cyc S = {e | ∃ i ∈ S, e ∈ (cyc i).edges} := (rfl)

@[simp, grind =]
theorem mem_cycleFamilyEdges_iff {base : ι → V} {cyc : ∀ i, G.Walk (base i) (base i)}
    {S : Set ι} {e : Sym2 V} :
    e ∈ cycleFamilyEdges base cyc S ↔ ∃ i ∈ S, e ∈ (cyc i).edges := Iff.rfl

@[simp, grind =]
theorem cycleFamilyEdges_empty (base : ι → V) (cyc : ∀ i, G.Walk (base i) (base i)) :
    cycleFamilyEdges base cyc ∅ = ∅ := by
  ext e; simp

theorem cycleFamilyEdges_mono {base : ι → V} {cyc : ∀ i, G.Walk (base i) (base i)}
    {S T : Set ι} (hST : S ⊆ T) :
    cycleFamilyEdges base cyc S ⊆ cycleFamilyEdges base cyc T :=
  fun _ ⟨i, hi, he⟩ ↦ ⟨i, hST hi, he⟩

/-- The union of vertex supports of the cycles indexed by `S : Set ι`. -/
def cycleFamilyVertices (base : ι → V) (cyc : ∀ i, G.Walk (base i) (base i)) (S : Set ι) :
    Set V :=
  {v | ∃ i ∈ S, v ∈ (cyc i).support}

theorem cycleFamilyVertices_def (base : ι → V) (cyc : ∀ i, G.Walk (base i) (base i)) (S : Set ι) :
    cycleFamilyVertices base cyc S = {v | ∃ i ∈ S, v ∈ (cyc i).support} := (rfl)

@[simp, grind =]
theorem mem_cycleFamilyVertices_iff {base : ι → V} {cyc : ∀ i, G.Walk (base i) (base i)}
    {S : Set ι} {v : V} :
    v ∈ cycleFamilyVertices base cyc S ↔ ∃ i ∈ S, v ∈ (cyc i).support := Iff.rfl

@[simp, grind =]
theorem cycleFamilyVertices_empty (base : ι → V) (cyc : ∀ i, G.Walk (base i) (base i)) :
    cycleFamilyVertices base cyc ∅ = ∅ := by
  ext v; simp

theorem cycleFamilyVertices_mono {base : ι → V} {cyc : ∀ i, G.Walk (base i) (base i)}
    {S T : Set ι} (hST : S ⊆ T) :
    cycleFamilyVertices base cyc S ⊆ cycleFamilyVertices base cyc T :=
  fun _ ⟨i, hi, hv⟩ ↦ ⟨i, hST hi, hv⟩

theorem cycleFamilyEdges_subset_edgeSet (base : ι → V) (cyc : ∀ i, G.Walk (base i) (base i))
    (S : Set ι) :
    cycleFamilyEdges base cyc S ⊆ G.edgeSet :=
  fun _ ⟨i, _, he⟩ ↦ Walk.edges_subset_edgeSet (cyc i) he

/-- On a simple cycle `p`, every vertex `v ∈ p.support` has exactly two distinct incident darts in
`p.edges` starting at `v`: the forward dart `d₁ ∈ p.darts` and the reversed incoming dart
`d₂` with `d₂.symm ∈ p.darts`. -/
theorem exists_unique_cycle_germs {u : V} {p : G.Walk u u} (hp : p.IsCycle)
    {v : V} (hv : v ∈ p.support) :
    ∃ d₁ d₂ : G.Dart, d₁ ≠ d₂ ∧ d₁.fst = v ∧ d₂.fst = v ∧
      d₁ ∈ p.darts ∧ d₂.symm ∈ p.darts ∧
      d₁.edge ∈ p.edges ∧ d₂.edge ∈ p.edges ∧
      ∀ d : G.Dart, d.fst = v → d.edge ∈ p.edges → d = d₁ ∨ d = d₂ := by
  classical
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  have hnodup_drop : p.support.dropLast.Nodup := hp.nodup_dropLast_support
  have hlen_darts : p.darts.length = p.length := Walk.length_darts p
  have hsupp_len : p.support.length = p.length + 1 := Walk.length_support p
  have hdrop_len : p.support.dropLast.length = p.length := by
    rw [List.length_dropLast, hsupp_len]; omega
  have hgetVert_eq : ∀ (j : ℕ) (hj : j < p.length),
      p.support[j]'(by omega) = p.getVert j := fun j hj ↦
    (Walk.getVert_eq_support_getElem p (by omega)).symm
  have hv_drop : v ∈ p.support.dropLast := by
    have hsupp : p.support = p.support.dropLast ++ [u] := by
      have hne_s : p.support ≠ [] := Walk.support_ne_nil p
      have hlast : p.support.getLast hne_s = u := Walk.getLast_support p
      conv_lhs => rw [← List.dropLast_append_getLast hne_s, hlast]
    rw [hsupp, List.mem_append, List.mem_singleton] at hv
    rcases hv with h | rfl
    · exact h
    · exact List.mem_iff_getElem.mpr ⟨0, by omega, by
        rw [List.getElem_dropLast, hgetVert_eq 0 (by omega), Walk.getVert_zero]⟩
  obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hv_drop
  have hk_p : k < p.length := by omega
  have hget_v : p.getVert k = v := by
    rw [List.getElem_dropLast, hgetVert_eq k hk_p] at hk_eq
    exact hk_eq
  have hfst : ∀ (j : ℕ) (hj : j < p.length),
      (p.darts[j]'(by omega)).fst = p.getVert j :=
    fun j hj ↦ congrArg (fun d : G.Dart ↦ d.fst) (Walk.darts_getElem_eq_getVert j (by omega))
  have hsnd : ∀ (j : ℕ) (hj : j < p.length),
      (p.darts[j]'(by omega)).snd = p.getVert (j + 1) :=
    fun j hj ↦ congrArg (fun d : G.Dart ↦ d.snd) (Walk.darts_getElem_eq_getVert j (by omega))
  have hgetVert_inj : ∀ {a b : ℕ} (ha : a < p.length) (hb : b < p.length),
      p.getVert a = p.getVert b → a = b := by
    intro a b ha hb heq
    have h1 : p.support.dropLast[a]'(by omega) = p.support.dropLast[b]'(by omega) := by
      rw [List.getElem_dropLast, List.getElem_dropLast, hgetVert_eq a ha, hgetVert_eq b hb]
      exact heq
    exact (List.Nodup.getElem_inj_iff hnodup_drop).mp h1
  let kprev : ℕ := if k = 0 then p.length - 1 else k - 1
  have hkprev_lt : kprev < p.length := by dsimp [kprev]; split_ifs <;> omega
  have hkprev_succ : p.getVert (kprev + 1) = v := by
    dsimp [kprev]
    split_ifs with h0
    · subst h0
      rw [show p.length - 1 + 1 = p.length by omega, Walk.getVert_length, ← Walk.getVert_zero p,
        hget_v]
    · rw [show k - 1 + 1 = k by omega, hget_v]
  let d₁ : G.Dart := p.darts[k]'(by omega)
  let d₂ : G.Dart := (p.darts[kprev]'(by omega)).symm
  have hd₁_fst : d₁.fst = v := (hfst k hk_p).trans hget_v
  have hd₂_fst : d₂.fst = v := (hsnd kprev hkprev_lt).trans hkprev_succ
  have hd₁_snd : d₁.snd = p.getVert ((k + 1) % p.length) := by
    rw [hsnd k hk_p]
    by_cases hlast : k + 1 = p.length
    · rw [hlast, Nat.mod_self, Walk.getVert_length, Walk.getVert_zero]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have hd₂_snd : d₂.snd = p.getVert kprev := hfst kprev hkprev_lt
  have hd_ne : d₁ ≠ d₂ := by
    intro heq
    have hsnd_eq : p.getVert ((k + 1) % p.length) = p.getVert kprev :=
      hd₁_snd.symm.trans ((congrArg (fun d : G.Dart ↦ d.snd) heq).trans hd₂_snd)
    have hmod_eq : (k + 1) % p.length = kprev :=
      hgetVert_inj (Nat.mod_lt _ (by omega)) hkprev_lt hsnd_eq
    dsimp [kprev] at hmod_eq
    by_cases h0 : k = 0
    · subst h0; simp only [zero_add, ↓reduceIte] at hmod_eq
      rw [Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
    · simp only [h0, ↓reduceIte] at hmod_eq
      by_cases hlast : k + 1 = p.length
      · rw [hlast, Nat.mod_self] at hmod_eq; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
  have hd₁_dart : d₁ ∈ p.darts := List.getElem_mem _
  have hd₂_dart : d₂.symm ∈ p.darts := by
    change (p.darts[kprev]'(by omega)).symm.symm ∈ p.darts
    rw [Dart.symm_symm]
    exact List.getElem_mem _
  have hd₁_mem : d₁.edge ∈ p.edges := by
    rw [Walk.edges, List.mem_map]
    exact ⟨d₁, hd₁_dart, rfl⟩
  have hd₂_mem : d₂.edge ∈ p.edges := by
    rw [Walk.edges, List.mem_map]
    exact ⟨d₂.symm, hd₂_dart, (Dart.edge_symm _).symm⟩
  refine ⟨d₁, d₂, hd_ne, hd₁_fst, hd₂_fst, hd₁_dart, hd₂_dart, hd₁_mem, hd₂_mem,
    fun d hdv hde ↦ ?_⟩
  rw [Walk.edges, List.mem_map] at hde
  obtain ⟨d', hd'_mem, hd'_edge⟩ := hde
  obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hd'_mem
  have hj_p : j < p.length := by omega
  rcases Sym2.eq_iff.mp hd'_edge with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hjk : j = k :=
      hgetVert_inj hj_p hk_p ((hfst j hj_p).symm.trans (h1.trans (hdv.trans hget_v.symm)))
    subst hjk
    exact .inl (Dart.ext _ _ (Prod.ext h1.symm h2.symm))
  · have hj_succ : p.getVert (j + 1) = v := (hsnd j hj_p).symm.trans (h2.trans hdv)
    have hj_eq : j = kprev := by
      dsimp [kprev]
      by_cases hlast : j + 1 = p.length
      · have hk0 : k = 0 := by
          have h0k : p.getVert 0 = p.getVert k :=
            (Walk.getVert_zero p).trans ((Walk.getVert_length p).symm.trans
              ((congrArg p.getVert hlast.symm).trans (hj_succ.trans hget_v.symm)))
          exact (hgetVert_inj (by omega) hk_p h0k).symm
        simp only [hk0, ↓reduceIte]; omega
      · have hjk1 : j + 1 = k := hgetVert_inj (by omega) hk_p (hj_succ.trans hget_v.symm)
        have hk0 : k ≠ 0 := by omega
        simp only [hk0, ↓reduceIte]; omega
    subst hj_eq
    exact .inr (Dart.ext _ _ (Prod.ext h2.symm h1.symm))

end CycleFamily

/-! ### $\mathbb{F}_2$ Face Sums and Homological Independence -/

namespace SurfaceEmbedding

variable {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})

/-- The $\mathbb{F}_2$ edge boundary of a set of faces `Ψ : Set Φ.Face`: the edges of `G` whose
two incident face sides lie on opposite sides of the partition `{Ψ, Ψᶜ}`. -/
def faceSumEdges (Ψ : Set Φ.Face) : Set (Sym2 V) :=
  {e ∈ G.edgeSet |
    Nat.card {c : Φ.toSurfaceModel.Corner // c.1 ∈ Ψ ∧ (Φ.toSurfaceModel.outgoing c).edge = e} = 1}

theorem faceSumEdges_def (Ψ : Set Φ.Face) :
    Φ.faceSumEdges Ψ =
      {e ∈ G.edgeSet |
        Nat.card {c : Φ.toSurfaceModel.Corner //
          c.1 ∈ Ψ ∧ (Φ.toSurfaceModel.outgoing c).edge = e} = 1} := (rfl)

@[simp, grind =]
theorem mem_faceSumEdges_iff {Ψ : Set Φ.Face} {e : Sym2 V} :
    e ∈ Φ.faceSumEdges Ψ ↔ e ∈ G.edgeSet ∧
      Nat.card {c : Φ.toSurfaceModel.Corner //
        c.1 ∈ Ψ ∧ (Φ.toSurfaceModel.outgoing c).edge = e} = 1 := Iff.rfl

/-- Every edge of `G` has exactly two incident corners in `Φ.toSurfaceModel`. -/
theorem natCard_corners_edge_eq_two {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Nat.card {c : Φ.toSurfaceModel.Corner // (Φ.toSurfaceModel.outgoing c).edge = e} = 2 := by
  classical
  have hout : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
  let d : G.Dart := ⟨Quot.out e, G.mem_edgeSet.mp (hout.symm ▸ he)⟩
  have hd_edge : d.edge = e := hout
  let d' : Φ.toSurfaceModel.graph.E := d
  have hclosed := isClosed_iff_forall_sideCount_eq_two.mp Φ.toSurfaceModel_isClosed d'
  rw [Φ.toSurfaceModel.sideCount_def (Φ.toSurfaceModel.graph.rev d'),
    Φ.toSurfaceModel.sideCount_def d'] at hclosed
  let eqv : {c : Φ.toSurfaceModel.Corner // (Φ.toSurfaceModel.outgoing c).edge = e} ≃
      {c : Φ.toSurfaceModel.Corner // Φ.toSurfaceModel.outgoing c = d.symm} ⊕
      {c : Φ.toSurfaceModel.Corner // Φ.toSurfaceModel.outgoing c = d} :=
    { toFun := fun ⟨c, hc⟩ ↦
        if h : Φ.toSurfaceModel.outgoing c = d then .inr ⟨c, h⟩
        else .inl ⟨c, by
          have hpair : s((Φ.toSurfaceModel.outgoing c).fst, (Φ.toSurfaceModel.outgoing c).snd) =
              s(d.fst, d.snd) := hc.trans hd_edge.symm
          rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (h (Dart.ext _ _ (Prod.ext h1 h2))).elim
          · exact Dart.ext _ _ (Prod.ext h1 h2)⟩
      invFun := fun s ↦ match s with
        | .inl ⟨c, hc⟩ => ⟨c, by rw [hc, Dart.edge_symm, hd_edge]⟩
        | .inr ⟨c, hc⟩ => ⟨c, by rw [hc, hd_edge]⟩
      left_inv := fun ⟨c, hc⟩ ↦ by
        dsimp only
        split_ifs with h <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨c, hc⟩ | ⟨c, hc⟩
        · have hne : Φ.toSurfaceModel.outgoing c ≠ d := hc.symm ▸ d.symm_ne
          dsimp only; rw [dite_eq_right hne]
        · dsimp only; rw [dite_eq_left hc] }
  rw [Nat.card_congr eqv, Nat.card_sum]
  exact hclosed

/-- Characterization of `faceSumEdges Ψ`: an edge `e ∈ G.edgeSet` lies in `Φ.faceSumEdges Ψ` if
and only if it has one incident corner in `Ψ` and one incident corner outside `Ψ`. -/
theorem mem_faceSumEdges_iff_exists_corners {Ψ : Set Φ.Face} {e : Sym2 V} :
    e ∈ Φ.faceSumEdges Ψ ↔ e ∈ G.edgeSet ∧
      ∃ c₁ c₂ : Φ.toSurfaceModel.Corner,
        (Φ.toSurfaceModel.outgoing c₁).edge = e ∧
        (Φ.toSurfaceModel.outgoing c₂).edge = e ∧
        c₁.1 ∈ Ψ ∧ c₂.1 ∉ Ψ := by
  classical
  rw [mem_faceSumEdges_iff]
  refine and_congr_right fun he ↦ ?_
  let P := {c : Φ.toSurfaceModel.Corner // (Φ.toSurfaceModel.outgoing c).edge = e}
  have _ : Finite Φ.toSurfaceModel.Corner := inferInstance
  have _ : Fintype P := Fintype.ofFinite P
  have hP2 : Fintype.card P = 2 :=
    (Nat.card_eq_fintype_card (α := P)).symm.trans (Φ.natCard_corners_edge_eq_two he)
  have hcard_eq :
      Nat.card {c : Φ.toSurfaceModel.Corner // c.1 ∈ Ψ ∧ (Φ.toSurfaceModel.outgoing c).edge = e} =
        (Finset.univ.filter fun c : P ↦ c.val.1 ∈ Ψ).card := by
    rw [← Fintype.card_subtype]
    let eqv : {c : Φ.toSurfaceModel.Corner // c.1 ∈ Ψ ∧ (Φ.toSurfaceModel.outgoing c).edge = e} ≃
        {c : P // c.val.1 ∈ Ψ} :=
      ⟨fun ⟨c, h1, h2⟩ ↦ ⟨⟨c, h2⟩, h1⟩, fun ⟨⟨c, h2⟩, h1⟩ ↦ ⟨c, h1, h2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset P))
    (fun c : P ↦ c.val.1 ∈ Ψ)
  rw [Finset.card_univ, hP2] at hsum
  rw [hcard_eq]
  constructor
  · intro h1
    obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp
      (by omega : 0 < (Finset.univ.filter fun c : P ↦ c.val.1 ∈ Ψ).card)
    obtain ⟨c₂, hc₂⟩ := Finset.card_pos.mp
      (by omega : 0 < (Finset.univ.filter fun c : P ↦ c.val.1 ∉ Ψ).card)
    exact ⟨c₁.val, c₂.val, c₁.property, c₂.property, (Finset.mem_filter.mp hc₁).2,
        (Finset.mem_filter.mp hc₂).2⟩
  · rintro ⟨c₁, c₂, h1, h2, hΨ1, hΨ2⟩
    have hpos1 : 0 < (Finset.univ.filter fun c : P ↦ c.val.1 ∈ Ψ).card :=
      Finset.card_pos.mpr ⟨⟨c₁, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΨ1⟩⟩
    have hpos2 : 0 < (Finset.univ.filter fun c : P ↦ c.val.1 ∉ Ψ).card :=
      Finset.card_pos.mpr ⟨⟨c₂, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΨ2⟩⟩
    omega

/-- Complementing the face set does not change its $\mathbb{F}_2$ edge boundary. -/
@[simp, grind =]
theorem faceSumEdges_compl (Ψ : Set Φ.Face) : Φ.faceSumEdges Ψᶜ = Φ.faceSumEdges Ψ := by
  ext e
  rw [mem_faceSumEdges_iff_exists_corners, mem_faceSumEdges_iff_exists_corners]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨c₁, c₂, h1, h2, hc₁, hc₂⟩
    exact ⟨c₂, c₁, h2, h1, Classical.not_not.mp hc₂, hc₁⟩
  · rintro ⟨c₁, c₂, h1, h2, hc₁, hc₂⟩
    exact ⟨c₂, c₁, h2, h1, hc₂, fun h ↦ h hc₁⟩

/-- The empty face set has empty $\mathbb{F}_2$ edge boundary. -/
@[simp, grind =]
theorem faceSumEdges_empty : Φ.faceSumEdges ∅ = ∅ := by
  ext e
  rw [mem_faceSumEdges_iff_exists_corners]
  simp only [Set.mem_empty_iff_false, iff_false, not_and, not_exists]
  intro _ _ _ _ _ h _
  exact h

/-- The full face set has empty $\mathbb{F}_2$ edge boundary. -/
@[simp, grind =]
theorem faceSumEdges_univ : Φ.faceSumEdges Set.univ = ∅ := by
  rw [← Set.compl_empty, faceSumEdges_compl, faceSumEdges_empty]

/-- A nonempty subfamily `S` of a cycle family is *surface-separating* in `Φ` if its union of
edges equals `Φ.faceSumEdges Ψ` for some subset of faces `Ψ`. -/
def IsSurfaceSeparating {ι : Type*} (base : ι → V) (cyc : ∀ i, G.Walk (base i) (base i))
    (S : Set ι) : Prop :=
  S.Nonempty ∧ ∃ Ψ : Set Φ.Face, Φ.faceSumEdges Ψ = cycleFamilyEdges base cyc S

theorem isSurfaceSeparating_def {ι : Type*} (base : ι → V) (cyc : ∀ i, G.Walk (base i) (base i))
    (S : Set ι) :
    Φ.IsSurfaceSeparating base cyc S =
      (S.Nonempty ∧ ∃ Ψ : Set Φ.Face, Φ.faceSumEdges Ψ = cycleFamilyEdges base cyc S) := (rfl)

@[simp, grind =]
theorem isSurfaceSeparating_iff {ι : Type*} (base : ι → V) (cyc : ∀ i, G.Walk (base i) (base i))
    (S : Set ι) :
    Φ.IsSurfaceSeparating base cyc S ↔
      S.Nonempty ∧ ∃ Ψ : Set Φ.Face, Φ.faceSumEdges Ψ = cycleFamilyEdges base cyc S := Iff.rfl

/-- A cycle family is *homologically independent* in `Φ` if no nonempty subfamily is
surface-separating. -/
def IsHomologicallyIndependent {ι : Type*} (base : ι → V) (cyc : ∀ i, G.Walk (base i) (base i)) :
    Prop :=
  ∀ S : Set ι, ¬ Φ.IsSurfaceSeparating base cyc S

theorem isHomologicallyIndependent_def {ι : Type*} (base : ι → V)
    (cyc : ∀ i, G.Walk (base i) (base i)) :
    Φ.IsHomologicallyIndependent base cyc =
      (∀ S : Set ι, ¬ Φ.IsSurfaceSeparating base cyc S) := (rfl)

@[simp, grind =]
theorem isHomologicallyIndependent_iff {ι : Type*} (base : ι → V)
    (cyc : ∀ i, G.Walk (base i) (base i)) :
    Φ.IsHomologicallyIndependent base cyc ↔
      ∀ S : Set ι, ¬ Φ.IsSurfaceSeparating base cyc S := Iff.rfl

end SurfaceEmbedding

end SimpleGraph

/-! ### Splitting a Closed Circle Link at Two Germs -/

namespace TauCeti.SurfaceModel

open TauCeti TauCeti.PolygonalComplex

/-- In a closed `SurfaceModel` `S`, every link dart `d` at `v` has a unique other link dart
`d' ≠ d` starting at the same vertex `(S.vertexLink v).src d`. -/
theorem existsUnique_linkPartner (S : SurfaceModel.{u, u, w}) (hS : S.IsClosed)
    (v : S.graph.V) (d : (S.vertexLink v).E) :
    ∃! d' : (S.vertexLink v).E, d' ≠ d ∧ (S.vertexLink v).src d' = (S.vertexLink v).src d := by
  classical
  let L := S.vertexLink v
  let x := L.src d
  let P := {e : L.E // L.src e = x}
  have _ : Fintype P := Fintype.ofFinite P
  have hP2 : Fintype.card P = 2 := by
    have hdeg := isClosed_iff_forall_linkDegree_eq_two.mp hS x.val
    rw [S.linkDegree_def] at hdeg
    have heq : P ≃ {e : (S.vertexLink (S.graph.src x.val)).E //
        ((S.vertexLink (S.graph.src x.val)).src e).val = x.val} := by
      rcases x with ⟨ex, hex⟩
      subst hex
      exact ⟨fun ⟨e, he⟩ ↦ ⟨e, congrArg Subtype.val he⟩,
        fun ⟨e, he⟩ ↦ ⟨e, Subtype.ext he⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Nat.card_eq_fintype_card, Nat.card_congr heq, hdeg]
  let d0 : P := ⟨d, rfl⟩
  have hfilt : (Finset.univ.filter (· ≠ d0)).card = 1 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset P)) (· = d0)
    have h2 : (Finset.univ.filter (· = d0)).card = 1 := by
      have : Finset.univ.filter (· = d0) = {d0} := by ext y; simp
      rw [this, Finset.card_singleton]
    have h3 : (Finset.univ.filter fun y : P ↦ ¬ y = d0) = Finset.univ.filter (· ≠ d0) := rfl
    rw [Finset.card_univ, hP2, h2, h3] at h1; omega
  obtain ⟨⟨d', hd'⟩, huniq⟩ := Finset.card_eq_one.mp hfilt
  have hd'mem : (⟨d', hd'⟩ : P) ∈ Finset.univ.filter (· ≠ d0) :=
    huniq ▸ Finset.mem_singleton_self _
  refine ⟨d', ⟨fun h ↦ (Finset.mem_filter.mp hd'mem).2 (Subtype.ext h), hd'⟩,
    fun e ⟨hne, he⟩ ↦ ?_⟩
  have hemem : (⟨e, he⟩ : P) ∈ Finset.univ.filter (· ≠ d0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hne (congrArg Subtype.val h)⟩
  rw [huniq, Finset.mem_singleton] at hemem
  exact congrArg Subtype.val hemem

private noncomputable def linkStep (S : SurfaceModel.{u, u, w}) (hS : S.IsClosed)
    (v : S.graph.V) : Equiv.Perm (S.vertexLink v).E :=
  let partner : (S.vertexLink v).E → (S.vertexLink v).E :=
    fun d ↦ (existsUnique_linkPartner S hS v d).choose
  have hpartner_ne : ∀ d, partner d ≠ d :=
    fun d ↦ (existsUnique_linkPartner S hS v d).choose_spec.1.1
  have hpartner_src : ∀ d, (S.vertexLink v).src (partner d) = (S.vertexLink v).src d :=
    fun d ↦ (existsUnique_linkPartner S hS v d).choose_spec.1.2
  have hpartner_inv : ∀ d, partner (partner d) = d := fun d ↦
    ((existsUnique_linkPartner S hS v (partner d)).choose_spec.2 d
      ⟨(hpartner_ne d).symm, (hpartner_src d).symm⟩).symm
  { toFun := fun d ↦ partner ((S.vertexLink v).rev d)
    invFun := fun d ↦ (S.vertexLink v).rev (partner d)
    left_inv := fun d ↦ by dsimp only; rw [hpartner_inv, SerreGraph.rev_rev]
    right_inv := fun d ↦ by dsimp only; rw [SerreGraph.rev_rev, hpartner_inv] }

private lemma linkStep_src (S : SurfaceModel.{u, u, w}) (hS : S.IsClosed) (v : S.graph.V)
    (d : (S.vertexLink v).E) :
    (S.vertexLink v).src (linkStep S hS v d) = (S.vertexLink v).tgt d :=
  (existsUnique_linkPartner S hS v ((S.vertexLink v).rev d)).choose_spec.1.2

private lemma linkStep_ne_rev (S : SurfaceModel.{u, u, w}) (hS : S.IsClosed) (v : S.graph.V)
    (d : (S.vertexLink v).E) :
    linkStep S hS v d ≠ (S.vertexLink v).rev d :=
  (existsUnique_linkPartner S hS v ((S.vertexLink v).rev d)).choose_spec.1.1

private lemma linkStep_symm_apply (S : SurfaceModel.{u, u, w}) (hS : S.IsClosed) (v : S.graph.V)
    (d : (S.vertexLink v).E) :
    (linkStep S hS v)⁻¹ ((S.vertexLink v).rev d) = (S.vertexLink v).rev (linkStep S hS v d) := by
  apply (linkStep S hS v).injective
  change ((linkStep S hS v) * (linkStep S hS v)⁻¹) ((S.vertexLink v).rev d) = _
  rw [mul_inv_cancel, Equiv.Perm.one_apply]
  change _ = (existsUnique_linkPartner S hS v _).choose
  rw [SerreGraph.rev_rev]
  exact (existsUnique_linkPartner S hS v (linkStep S hS v d)).choose_spec.2
    ((S.vertexLink v).rev d)
    ⟨(linkStep_ne_rev S hS v d).symm, (linkStep_src S hS v d).symm⟩

/-- For any two distinct germs `a ≠ b` at `v` in a closed surface model, `vertexLink v` splits into
two corner arcs between `a` and `b`, encoded by `side : {c // S.cornerVertex c = v} → Bool`. -/
theorem exists_link_arc_split (S : SurfaceModel.{u, u, w}) (hS : S.IsClosed)
    (v : S.graph.V) (a b : (S.vertexLink v).V) (hab : a ≠ b) :
    ∃ side : {c : S.Corner // S.cornerVertex c = v} → Bool,
      (∀ s : Bool, Nat.card {d : (S.vertexLink v).E //
          (S.vertexLink v).src d = a ∧ side d.1 = s} = 1) ∧
      (∀ s : Bool, Nat.card {d : (S.vertexLink v).E //
          (S.vertexLink v).src d = b ∧ side d.1 = s} = 1) ∧
      (∀ x : (S.vertexLink v).V, x ≠ a → x ≠ b →
        ∀ d₁ d₂ : (S.vertexLink v).E, (S.vertexLink v).src d₁ = x →
          (S.vertexLink v).src d₂ = x → side d₁.1 = side d₂.1) ∧
      (∀ (s : Bool) (c : {c : S.Corner // S.cornerVertex c = v}), side c = s →
        ∀ (ep : Bool),
          Nonempty (((S.vertexLink v).restrict {d : (S.vertexLink v).E | side d.1 = s}
            fun _ hd ↦ hd).Path a ((S.vertexLink v).src (c, ep)))) := by
  classical
  let L := S.vertexLink v
  let σ : Equiv.Perm L.E := linkStep S hS v
  have _ : Fintype L.E := Fintype.ofFinite L.E
  have hσ_inv : ∀ d : L.E, σ (σ⁻¹ d) = d := fun d ↦ by
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  have hdeg_a : S.linkDegree a.val = 2 := isClosed_iff_forall_linkDegree_eq_two.mp hS a.val
  have hex_a : ∃ d : L.E, L.src d = a := by
    have hpos : 0 < Nat.card {e : (S.vertexLink (S.graph.src a.val)).E //
        ((S.vertexLink (S.graph.src a.val)).src e).val = a.val} := by
      rw [← S.linkDegree_def, hdeg_a]; omega
    obtain ⟨⟨e, he⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    rcases a with ⟨ax, hax⟩
    subst hax
    exact ⟨e, Subtype.ext he⟩
  obtain ⟨d₀, hd₀⟩ := hex_a
  set n := Function.minimalPeriod σ d₀
  have hper_pt : d₀ ∈ Function.periodicPts σ := by
    refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
    change (σ^[orderOf σ]) d₀ = d₀
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
  have hn_pos : 0 < n := Function.minimalPeriod_pos_of_mem_periodicPts hper_pt
  have hpow_eq : ∀ m, (σ ^ m) d₀ = σ^[m] d₀ := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]
  have hstep_adj : ∀ (k : ℕ), L.src ((σ ^ (k + 1)) d₀) = L.tgt ((σ ^ k) d₀) := fun k ↦ by
    rw [pow_succ', Equiv.Perm.mul_apply]; exact linkStep_src S hS v _
  have htwo_darts : ∀ (d : L.E) (e : L.E), L.src e = L.src d →
      e = d ∨ e = L.rev (σ⁻¹ d) := by
    intro d e he
    have hprev_src : L.src (L.rev (σ⁻¹ d)) = L.src d := by
      have h1 : L.src (σ (σ⁻¹ d)) = L.tgt (σ⁻¹ d) := linkStep_src S hS v (σ⁻¹ d)
      rw [hσ_inv] at h1
      exact h1.symm
    have hprev_ne : L.rev (σ⁻¹ d) ≠ d := by
      intro heq
      have h2 := linkStep_ne_rev S hS v (σ⁻¹ d)
      change σ (σ⁻¹ d) ≠ L.rev (σ⁻¹ d) at h2
      rw [hσ_inv] at h2
      exact h2 heq.symm
    by_cases hed : e = d
    · exact .inl hed
    · right
      have hu1 := (existsUnique_linkPartner S hS v d).choose_spec.2 e ⟨hed, he⟩
      have hu2 := (existsUnique_linkPartner S hS v d).choose_spec.2 (L.rev (σ⁻¹ d))
        ⟨hprev_ne, hprev_src⟩
      exact hu1.trans hu2.symm
  have hrev_pow : ∀ (k : ℕ) (d : L.E), L.rev ((σ ^ k) d) = (σ⁻¹ ^ k) (L.rev d) := by
    intro k
    induction k with
    | zero => intro d; simp
    | succ k ih =>
      intro d
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
      exact (linkStep_symm_apply S hS v _).symm
  let O : Set L.E := {e | ∃ k : ℕ, (σ ^ k) d₀ = e}
  have hO_succ : ∀ {e}, e ∈ O → σ e ∈ O := fun ⟨k, hk⟩ ↦
    ⟨k + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hk]⟩
  have hO_pred : ∀ {e}, e ∈ O → σ⁻¹ e ∈ O := by
    rintro e ⟨k, rfl⟩
    refine ⟨(k + n - 1) % n, ?_⟩
    have hmod : (σ ^ ((k + n - 1) % n)) d₀ = (σ ^ (k + n - 1)) d₀ := by
      rw [hpow_eq, hpow_eq, Function.iterate_mod_minimalPeriod_eq]
    rw [hmod]
    apply σ.injective
    have hper : (σ ^ n) d₀ = d₀ := by rw [hpow_eq]; exact Function.iterate_minimalPeriod
    rw [hσ_inv, ← Equiv.Perm.mul_apply, ← pow_succ',
      show k + n - 1 + 1 = k + n by omega, pow_add, Equiv.Perm.mul_apply, hper]
  have hO_disj_rev : ∀ e ∈ O, L.rev e ∉ O := by
    intro e ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    have hsum : (σ ^ (k₁ + k₂)) d₀ = L.rev d₀ := by
      have h1 : L.rev ((σ ^ k₁) d₀) = (σ⁻¹ ^ k₁) (L.rev d₀) := hrev_pow k₁ d₀
      rw [hk₁, ← hk₂] at h1
      have h2 := congrArg (σ ^ k₁) h1
      rw [← Equiv.Perm.mul_apply, ← pow_add, ← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel,
        Equiv.Perm.one_apply] at h2
      exact h2
    set t := k₁ + k₂
    rcases Nat.even_or_odd t with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hfix : L.rev ((σ ^ m) d₀) = (σ ^ m) d₀ := by
        rw [hrev_pow m d₀, ← hsum, ← Equiv.Perm.mul_apply, inv_pow, ← zpow_natCast,
          ← zpow_natCast, ← zpow_neg, ← zpow_add, show -(m : ℤ) + (t : ℤ) = (m : ℤ) by omega,
          zpow_natCast]
      exact L.rev_ne _ hfix
    · have hstep_rev : σ ((σ ^ m) d₀) = L.rev ((σ ^ m) d₀) := by
        rw [hrev_pow m d₀, ← hsum, ← Equiv.Perm.mul_apply, inv_pow, ← Equiv.Perm.mul_apply,
          ← pow_succ', ← zpow_natCast (n := t), ← zpow_natCast (n := m), ← zpow_neg,
          ← zpow_add, show -(m : ℤ) + (t : ℤ) = ((m + 1 : ℕ) : ℤ) by omega, zpow_natCast]
      exact linkStep_ne_rev S hS v _ hstep_rev
  have hO_cover_vert : ∀ x : L.V, ∃ e ∈ O, L.src e = x := by
    obtain ⟨-, hconn, -⟩ := (S.hasSurfaceLink_iff v).mp (S.hasSurfaceLink v)
    obtain ⟨-, hpre⟩ := L.connected_iff.mp hconn
    intro x
    obtain ⟨p⟩ := L.preconnected_iff.mp hpre a x
    induction p with
    | nil => exact ⟨d₀, ⟨0, rfl⟩, hd₀⟩
    | @cons y z q edge ih =>
      obtain ⟨e, heO, he_src⟩ := ih
      rcases htwo_darts e edge.val (edge.property.1.trans he_src.symm) with h1 | h1
      · refine ⟨σ e, hO_succ heO, ?_⟩
        rw [linkStep_src, ← h1]; exact edge.property.2
      · refine ⟨σ⁻¹ e, hO_pred heO, ?_⟩
        have h2 : L.src (σ⁻¹ e) = L.tgt (L.rev (σ⁻¹ e)) := by simp
        rw [h2, ← h1]; exact edge.property.2
  have hO_cover_dart : ∀ e : L.E, e ∈ O ∨ L.rev e ∈ O := by
    intro e
    obtain ⟨d, hdO, hd_src⟩ := hO_cover_vert (L.src e)
    rcases htwo_darts d e hd_src.symm with rfl | rfl
    · exact .inl hdO
    · exact .inr (by rw [SerreGraph.rev_rev]; exact hO_pred hdO)
  have hmem_O_iff : ∀ e : L.E, e ∈ O ↔ ∃ k : Fin n, (σ ^ (k : ℕ)) d₀ = e := by
    intro e
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨⟨k % n, Nat.mod_lt k hn_pos⟩, ?_⟩
      rw [hpow_eq, hpow_eq, Function.iterate_mod_minimalPeriod_eq]
    · rintro ⟨k, rfl⟩; exact ⟨k.val, rfl⟩
  have hpow_inj : ∀ {k₁ k₂ : Fin n}, (σ ^ (k₁ : ℕ)) d₀ = (σ ^ (k₂ : ℕ)) d₀ → k₁ = k₂ := by
    intro k₁ k₂ h
    by_contra hne
    have hval_ne : (k₁ : ℕ) ≠ (k₂ : ℕ) := fun hv ↦ hne (Fin.ext hv)
    have hdiff_per : ∀ {i j : ℕ}, i < j → j < n → (σ ^ i) d₀ = (σ ^ j) d₀ → False := by
      intro i j hij hjn heq
      have hji : (σ ^ (j - i)) d₀ = d₀ := by
        apply (σ ^ i).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega]
        exact heq.symm
      have hper : Function.IsPeriodicPt σ (j - i) d₀ := by
        change (σ^[j - i]) d₀ = d₀; rwa [← hpow_eq]
      have hle : n ≤ j - i := Function.IsPeriodicPt.minimalPeriod_le (by omega) hper
      omega
    rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact hdiff_per hlt k₂.isLt h
    · exact hdiff_per hgt k₁.isLt h.symm
  obtain ⟨db, hdbO, hdb_src⟩ := hO_cover_vert b
  obtain ⟨kb, hkb⟩ := (hmem_O_iff db).mp hdbO
  have hkb_pos : 0 < (kb : ℕ) := by
    by_contra h0
    have hk0 : (kb : ℕ) = 0 := by omega
    rw [hk0, pow_zero, Equiv.Perm.one_apply] at hkb
    exact hab (hd₀.symm.trans (hkb.symm ▸ hdb_src))
  have hcorner_ex : ∀ c : {c : S.Corner // S.cornerVertex c = v},
      ∃! k : Fin n, ((σ ^ (k : ℕ)) d₀).1 = c := by
    intro c
    rcases hO_cover_dart (c, true) with hT | hF
    · obtain ⟨k, hk⟩ := (hmem_O_iff _).mp hT
      refine ⟨k, congrArg Prod.fst hk, fun k' hk' ↦ ?_⟩
      have hmem' : (σ ^ (k' : ℕ)) d₀ ∈ O := ⟨k'.val, rfl⟩
      rcases (show (σ ^ (k' : ℕ)) d₀ = (c, true) ∨ (σ ^ (k' : ℕ)) d₀ = (c, false) by
        cases hb : ((σ ^ (k' : ℕ)) d₀).2
        · exact .inr (Prod.ext hk' hb)
        · exact .inl (Prod.ext hk' hb)) with h1 | h1
      · exact hpow_inj (h1.trans hk.symm)
      · have hrev : L.rev (c, true) = (c, false) := rfl
        exact (hO_disj_rev (c, true) hT (hrev ▸ h1 ▸ hmem')).elim
    · obtain ⟨k, hk⟩ := (hmem_O_iff _).mp hF
      refine ⟨k, congrArg Prod.fst hk, fun k' hk' ↦ ?_⟩
      have hmem' : (σ ^ (k' : ℕ)) d₀ ∈ O := ⟨k'.val, rfl⟩
      rcases (show (σ ^ (k' : ℕ)) d₀ = (c, true) ∨ (σ ^ (k' : ℕ)) d₀ = (c, false) by
        cases hb : ((σ ^ (k' : ℕ)) d₀).2
        · exact .inr (Prod.ext hk' hb)
        · exact .inl (Prod.ext hk' hb)) with h1 | h1
      · have hrev : L.rev (c, false) = (c, true) := rfl
        exact (hO_disj_rev (c, false) hF (hrev ▸ h1 ▸ hmem')).elim
      · exact hpow_inj (h1.trans hk.symm)
  let idx : {c : S.Corner // S.cornerVertex c = v} → Fin n :=
    fun c ↦ (hcorner_ex c).choose
  have hidx_fst : ∀ c, ((σ ^ (idx c : ℕ)) d₀).1 = c :=
    fun c ↦ (hcorner_ex c).choose_spec.1
  have hidx_eq : ∀ {c} {k : Fin n}, ((σ ^ (k : ℕ)) d₀).1 = c → idx c = k :=
    fun h ↦ ((hcorner_ex _).choose_spec.2 _ h).symm
  let side : {c : S.Corner // S.cornerVertex c = v} → Bool :=
    fun c ↦ decide ((idx c : ℕ) < (kb : ℕ))
  have hside_pow : ∀ k : Fin n, side ((σ ^ (k : ℕ)) d₀).1 = decide ((k : ℕ) < (kb : ℕ)) := by
    intro k; simp only [side, hidx_eq (c := ((σ ^ (k : ℕ)) d₀).1) rfl]
  have hprev_k : ∀ k : Fin n,
      σ⁻¹ ((σ ^ (k : ℕ)) d₀) = (σ ^ (((k : ℕ) + n - 1) % n)) d₀ := by
    intro k
    have hmod : (σ ^ (((k : ℕ) + n - 1) % n)) d₀ = (σ ^ ((k : ℕ) + n - 1)) d₀ := by
      rw [hpow_eq, hpow_eq, Function.iterate_mod_minimalPeriod_eq]
    rw [hmod]
    apply σ.injective
    have hper : (σ ^ n) d₀ = d₀ := by rw [hpow_eq]; exact Function.iterate_minimalPeriod
    rw [hσ_inv, ← Equiv.Perm.mul_apply, ← pow_succ',
      show (k : ℕ) + n - 1 + 1 = (k : ℕ) + n by omega, pow_add, Equiv.Perm.mul_apply, hper]
  have hcard_one_at : ∀ (k : Fin n) (s : Bool),
      let e₁ := (σ ^ (k : ℕ)) d₀
      let k' : Fin n := ⟨((k : ℕ) + n - 1) % n, Nat.mod_lt _ hn_pos⟩
      let e₂ := L.rev ((σ ^ (k' : ℕ)) d₀)
      side e₁.1 ≠ side e₂.1 →
      Nat.card {d : L.E // L.src d = L.src e₁ ∧ side d.1 = s} = 1 := by
    intro k s e₁ k' e₂ hne_side
    have he₂_eq : e₂ = L.rev (σ⁻¹ e₁) := congrArg L.rev (hprev_k k).symm
    have he₂_src : L.src e₂ = L.src e₁ := by
      rw [he₂_eq]
      have h1 : L.src (σ (σ⁻¹ e₁)) = L.tgt (σ⁻¹ e₁) := linkStep_src S hS v (σ⁻¹ e₁)
      rw [hσ_inv] at h1
      exact h1.symm
    have hall : ∀ d : L.E, L.src d = L.src e₁ → d = e₁ ∨ d = e₂ := by
      intro d hd; rw [he₂_eq]; exact htwo_darts e₁ d hd
    have hcases : (side e₁.1 = s ∧ side e₂.1 ≠ s) ∨ (side e₂.1 = s ∧ side e₁.1 ≠ s) := by
      cases hs : s <;> cases h1 : side e₁.1 <;> cases h2 : side e₂.1
      · exact (hne_side (h1.trans h2.symm)).elim
      · exact .inl ⟨rfl, by decide⟩
      · exact .inr ⟨rfl, by decide⟩
      · exact (hne_side (h1.trans h2.symm)).elim
      · exact (hne_side (h1.trans h2.symm)).elim
      · exact .inr ⟨rfl, by decide⟩
      · exact .inl ⟨rfl, by decide⟩
      · exact (hne_side (h1.trans h2.symm)).elim
    rcases hcases with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · have _ : Unique {d : L.E // L.src d = L.src e₁ ∧ side d.1 = s} :=
        ⟨⟨⟨e₁, rfl, h1⟩⟩, fun ⟨d, hd, hds⟩ ↦ Subtype.ext <| by
          rcases hall d hd with rfl | rfl
          · rfl
          · exact (h2 hds).elim⟩
      exact Nat.card_unique
    · have _ : Unique {d : L.E // L.src d = L.src e₁ ∧ side d.1 = s} :=
        ⟨⟨⟨e₂, he₂_src, h2⟩⟩, fun ⟨d, hd, hds⟩ ↦ Subtype.ext <| by
          rcases hall d hd with rfl | rfl
          · exact (h1 hds).elim
          · rfl⟩
      exact Nat.card_unique
  refine ⟨side, ?_, ?_, ?_, ?_⟩
  · intro s
    have h0_src : L.src ((σ ^ (0 : ℕ)) d₀) = a := by simpa using hd₀
    rw [← h0_src]
    refine hcard_one_at ⟨0, hn_pos⟩ s ?_
    have hk' : (0 + n - 1) % n = n - 1 := by
      rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have h1 : side ((σ ^ (0 : ℕ)) d₀).1 = true := by
      rw [hside_pow ⟨0, hn_pos⟩]; exact decide_eq_true hkb_pos
    have h2 : side (L.rev ((σ ^ ((0 + n - 1) % n)) d₀)).1 = false := by
      change side ((σ ^ ((0 + n - 1) % n)) d₀).1 = false
      rw [hside_pow ⟨(0 + n - 1) % n, Nat.mod_lt _ hn_pos⟩]
      simp only [hk', decide_eq_false_iff_not, not_lt]
      omega
    rw [h1, h2]; decide
  · intro s
    have hkb_src : L.src ((σ ^ (kb : ℕ)) d₀) = b := hkb.symm ▸ hdb_src
    rw [← hkb_src]
    refine hcard_one_at kb s ?_
    have hk' : (((kb : ℕ) + n - 1) % n) = (kb : ℕ) - 1 := by
      rw [show (kb : ℕ) + n - 1 = (kb : ℕ) - 1 + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have h1 : side ((σ ^ (kb : ℕ)) d₀).1 = false := by
      rw [hside_pow kb]; simp
    have h2 : side (L.rev ((σ ^ (((kb : ℕ) + n - 1) % n)) d₀)).1 = true := by
      change side ((σ ^ (((kb : ℕ) + n - 1) % n)) d₀).1 = true
      rw [hside_pow ⟨((kb : ℕ) + n - 1) % n, Nat.mod_lt _ hn_pos⟩]
      simp only [hk', decide_eq_true_eq]
      omega
    rw [h1, h2]; decide
  · intro x hxa hxb d₁ d₂ hd₁ hd₂
    obtain ⟨dx, hdxO, hdx_src⟩ := hO_cover_vert x
    obtain ⟨k, hk⟩ := (hmem_O_iff dx).mp hdxO
    have hk0 : (k : ℕ) ≠ 0 := by
      intro h0
      rw [h0, pow_zero, Equiv.Perm.one_apply] at hk
      exact hxa (hdx_src.symm.trans (hk.symm ▸ hd₀))
    have hkkb : (k : ℕ) ≠ (kb : ℕ) := by
      intro hEq
      have hkf : k = kb := Fin.ext hEq
      subst hkf
      exact hxb (hdx_src.symm.trans (hk.symm.trans hkb ▸ hdb_src))
    have hprev_eq : (((k : ℕ) + n - 1) % n) = (k : ℕ) - 1 := by
      rw [show (k : ℕ) + n - 1 = (k : ℕ) - 1 + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hsame_side : ∀ d : L.E, L.src d = x → side d.1 = decide ((k : ℕ) < (kb : ℕ)) := by
      intro d hd
      rcases htwo_darts dx d (hd.trans hdx_src.symm) with rfl | rfl
      · rw [← hk]; exact hside_pow k
      · change side (σ⁻¹ dx).1 = _
        rw [← hk, hprev_k k]
        rw [hside_pow ⟨((k : ℕ) + n - 1) % n, Nat.mod_lt _ hn_pos⟩]
        simp only [hprev_eq]
        by_cases hlt : (k : ℕ) < (kb : ℕ)
        · have hlt' : (k : ℕ) - 1 < (kb : ℕ) := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ (k : ℕ) - 1 < (kb : ℕ) := by omega
          simp [hlt, hlt']
    exact (hsame_side d₁ hd₁).trans (hsame_side d₂ hd₂).symm
  · intro s c hcs ep
    let R := L.restrict {d : L.E | side d.1 = s} fun _ hd ↦ hd
    let _ : Quiver R.V := R.toQuiver
    have hstep_fwd : ∀ (j : ℕ) (hj : j ≤ (kb : ℕ)),
        s = true → Nonempty (R.Path a (L.src ((σ ^ j) d₀))) := by
      intro j hj hs
      induction j with
      | zero =>
        have h0 : L.src ((σ ^ (0 : ℕ)) d₀) = a := by simpa using hd₀
        rw [h0]; exact ⟨.nil⟩
      | succ j ih =>
        obtain ⟨p⟩ := ih (by omega)
        let d := (σ ^ j) d₀
        have hd_mem : side d.1 = s := by
          rw [hs]
          have hsp := hside_pow ⟨j, by omega⟩
          exact hsp.trans (decide_eq_true (show j < (kb : ℕ) by omega))
        let arr : Quiver.Hom (L.src d) (L.src ((σ ^ (j + 1)) d₀)) :=
          ⟨⟨d, hd_mem⟩, rfl, (hstep_adj j).symm⟩
        exact ⟨p.comp arr.toPath⟩
    have hstep_bwd : ∀ (m : ℕ) (hm : m ≤ n - (kb : ℕ)),
        s = false → Nonempty (R.Path a (L.src ((σ ^ (n - m)) d₀))) := by
      intro m hm hs
      induction m with
      | zero =>
        have hn0 : (σ ^ n) d₀ = d₀ := by rw [hpow_eq]; exact Function.iterate_minimalPeriod
        rw [Nat.sub_zero, hn0, hd₀]; exact ⟨.nil⟩
      | succ m ih =>
        obtain ⟨p⟩ := ih (by omega)
        let j := n - (m + 1)
        have hj_lt : j < n := by omega
        let d := L.rev ((σ ^ j) d₀)
        have hd_mem : side d.1 = s := by
          rw [hs]
          change side ((σ ^ j) d₀).1 = false
          have hsp := hside_pow ⟨j, hj_lt⟩
          exact hsp.trans (decide_eq_false (show ¬ j < (kb : ℕ) by omega))
        have hd_src : L.src d = L.src ((σ ^ (n - m)) d₀) := by
          have h1 : n - m = j + 1 := by omega
          rw [h1, hstep_adj j]; rfl
        have hd_tgt : L.tgt d = L.src ((σ ^ j) d₀) := by simp [d]
        let arr : Quiver.Hom (L.src ((σ ^ (n - m)) d₀)) (L.src ((σ ^ j) d₀)) :=
          ⟨⟨d, hd_mem⟩, hd_src, hd_tgt⟩
        exact ⟨p.comp arr.toPath⟩
    let k := idx c
    have hk_fst : ((σ ^ (k : ℕ)) d₀).1 = c := hidx_fst c
    have hreach_src : Nonempty (R.Path a (L.src ((σ ^ (k : ℕ)) d₀))) := by
      cases hs : s
      · have hge : (kb : ℕ) ≤ (k : ℕ) := by
          have : decide ((k : ℕ) < (kb : ℕ)) = false := hs ▸ hcs
          simp only [decide_eq_false_iff_not, not_lt] at this; exact this
        have h := hstep_bwd (n - (k : ℕ)) (by omega) hs
        rwa [show n - (n - (k : ℕ)) = (k : ℕ) by omega] at h
      · have hlt : (k : ℕ) < (kb : ℕ) := by
          have : decide ((k : ℕ) < (kb : ℕ)) = true := hs ▸ hcs
          exact of_decide_eq_true this
        exact hstep_fwd (k : ℕ) (by omega) hs
    rcases (show (c, ep) = (σ ^ (k : ℕ)) d₀ ∨ (c, ep) = L.rev ((σ ^ (k : ℕ)) d₀) by
      cases hb : ((σ ^ (k : ℕ)) d₀).2 <;> cases ep
      · exact .inl (Prod.ext hk_fst.symm hb.symm)
      · exact .inr (Prod.ext hk_fst.symm (by simp [L, hb]))
      · exact .inr (Prod.ext hk_fst.symm (by simp [L, hb]))
      · exact .inl (Prod.ext hk_fst.symm hb.symm)) with hEq | hEq
    · rw [hEq]; exact hreach_src
    · obtain ⟨p⟩ := hreach_src
      let d := (σ ^ (k : ℕ)) d₀
      have hd_mem : side d.1 = s := by rw [hk_fst]; exact hcs
      let arr : Quiver.Hom (L.src d) (L.src (c, ep)) :=
        ⟨⟨d, hd_mem⟩, rfl, by rw [hEq]; rfl⟩
      exact ⟨p.comp arr.toPath⟩

end TauCeti.SurfaceModel
