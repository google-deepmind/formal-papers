/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SurfaceEmbedding.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.SurfaceEmbedding.Examples
import PaperLib.Combinatorics.SurfaceEmbedding.SphereOrientability
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Tactic.Linarith

/-!
# Cycle Double Covers, Cubic Embedding Equivalence, and Open Conjectures

This module develops the theory of cycle double covers and orientable cycle double covers for
simple graphs, their exact relation to strong closed 2-cell surface embeddings, and the
canonical open conjectures in topological graph theory (formalized under standard Lean axioms as
`Prop`
predicates, never as axioms or megatheorems):

1. **Cycle double covers (`SimpleGraph.HasCycleDoubleCover`,
   `SimpleGraph.HasOrientableCycleDoubleCover`)**:
   - `HasOrientableCycleDoubleCover.hasCycleDoubleCover`: every orientable cycle double cover
     yields an unoriented cycle double cover.
   - `SurfaceEmbedding.IsStrong.hasCycleDoubleCover`: the facial cycles of any strong closed
     2-cell surface embedding form a cycle double cover.
   - `SurfaceEmbedding.IsStrong.hasOrientableCycleDoubleCover`: the consistently oriented facial
     cycles of any orientable strong closed 2-cell surface embedding form an orientable cycle
     double cover.
2. **Cubic equivalence**:
   - `hasStrongEmbedding_of_hasCycleDoubleCover_of_cubic`: every finite connected cubic graph
     admitting a cycle double cover admits a strong closed 2-cell surface embedding
     (`∃ g, G.HasStrongEmbedding g`, equivalently `G.strongGenus < ⊤`).
   - `hasOrientableStrongEmbedding_of_hasOrientableCycleDoubleCover_of_cubic`: the orientable
     analogue.
   - `hasStrongEmbedding_iff_hasCycleDoubleCover_of_cubic` and
     `hasOrientableStrongEmbedding_iff_hasOrientableCycleDoubleCover_of_cubic`.
3. **Canonical open conjectures ((under standard Lean axioms) `Prop`)**:
   - `CycleDoubleCoverConjecture` (Szekeres--Seymour): every finite bridgeless graph
     (`G.IsEdgeConnected 2`) has a cycle double cover.
   - `OrientableCycleDoubleCoverConjecture` (Jaeger): every finite bridgeless graph has an
     orientable cycle double cover.
   - `StrongEmbeddingConjecture` (Jaeger--Seymour): every finite 2-vertex-connected graph
     admits a strong closed 2-cell surface embedding (`G.strongGenus < ⊤`).
   - `OrientableStrongEmbeddingConjecture` (Mohar): every finite 2-vertex-connected graph admits
     an orientable strong closed 2-cell surface embedding (`G.orientableStrongGenus < ⊤`).
   - Under standard Lean axioms, conditional implications between the conjectures.
4. **Concrete positive and negative witnesses**:
   - $K_4$ admits an orientable cycle double cover (hence also a cycle double cover).
   - $K_2$ (a single bridge edge) admits no cycle double cover.

## Main declarations

* `SimpleGraph.HasCycleDoubleCover`, `SimpleGraph.HasOrientableCycleDoubleCover`.
* `SimpleGraph.HasOrientableCycleDoubleCover.hasCycleDoubleCover`.
* `SimpleGraph.SurfaceEmbedding.IsStrong.hasCycleDoubleCover`,
  `SimpleGraph.SurfaceEmbedding.IsStrong.hasOrientableCycleDoubleCover`.
* `SimpleGraph.hasStrongEmbedding_of_hasCycleDoubleCover_of_cubic`,
  `SimpleGraph.hasOrientableStrongEmbedding_of_hasOrientableCycleDoubleCover_of_cubic`,
  `SimpleGraph.hasStrongEmbedding_iff_hasCycleDoubleCover_of_cubic`,
  `SimpleGraph.hasOrientableStrongEmbedding_iff_hasOrientableCycleDoubleCover_of_cubic`.
* `SimpleGraph.CycleDoubleCoverConjecture`, `SimpleGraph.OrientableCycleDoubleCoverConjecture`,
  `SimpleGraph.StrongEmbeddingConjecture`, `SimpleGraph.OrientableStrongEmbeddingConjecture`.
* `SimpleGraph.hasOrientableCycleDoubleCover_completeGraph_fin4`,
  `SimpleGraph.not_hasCycleDoubleCover_completeGraph_fin2`.
* `SimpleGraph.HasOrientableMinCDCGirthReduction`,
  `SimpleGraph.HasNonorientableMinCDCGirthReduction`,
  `SimpleGraph.hasOrientableMinCDCGirthReduction_of_cdc`,
  `SimpleGraph.hasNonorientableMinCDCGirthReduction_of_cdc`,
  `SimpleGraph.hasNonorientableMinCDCGirthReduction_zero`,
  `SimpleGraph.HasOrientableMinCDCGirthReduction.mono_left`,
  `SimpleGraph.HasNonorientableMinCDCGirthReduction.mono_left`.

## References

* Shiva Kintali, *Three-Bit Flows and Cycle Covers. Part I*, arXiv:2607.14140 (2026) (source
  licensed under CC BY 4.0).
-/

public section

universe u w

namespace SimpleGraph

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

/-! ### Cycle Double Covers and Orientable Cycle Double Covers -/

section CycleDoubleCoverDefs

variable {V : Type u} (G : SimpleGraph V)

/-- A graph `G` has a *cycle double cover* (CDC) if there exists a finite family of cycles of `G`
such that every edge of `G` belongs to the edge list of exactly `2` cycles in the family. -/
def HasCycleDoubleCover : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (base : ι → V) (cyc : ∀ i, G.Walk (base i) (base i)),
    (∀ i, (cyc i).IsCycle) ∧
    ∀ e ∈ G.edgeSet, Nat.card {i : ι // e ∈ (cyc i).edges} = 2

theorem hasCycleDoubleCover_def :
    G.HasCycleDoubleCover =
      (∃ (ι : Type) (_ : Fintype ι) (base : ι → V) (cyc : ∀ i, G.Walk (base i) (base i)),
        (∀ i, (cyc i).IsCycle) ∧
        ∀ e ∈ G.edgeSet, Nat.card {i : ι // e ∈ (cyc i).edges} = 2) := (rfl)

@[simp, grind =]
theorem hasCycleDoubleCover_iff :
    G.HasCycleDoubleCover ↔
      ∃ (ι : Type) (_ : Fintype ι) (base : ι → V) (cyc : ∀ i, G.Walk (base i) (base i)),
        (∀ i, (cyc i).IsCycle) ∧
        ∀ e ∈ G.edgeSet, Nat.card {i : ι // e ∈ (cyc i).edges} = 2 := Iff.rfl

/-- Characterization of `HasCycleDoubleCover` using `(Finset.univ.filter ...).card` when
`[DecidableEq V]` is available. -/
theorem hasCycleDoubleCover_iff_card_filter [DecidableEq V] :
    G.HasCycleDoubleCover ↔
      ∃ (ι : Type) (_ : Fintype ι) (base : ι → V) (cyc : ∀ i, G.Walk (base i) (base i)),
        (∀ i, (cyc i).IsCycle) ∧
        ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i ↦ e ∈ (cyc i).edges).card = 2 := by
  simp only [hasCycleDoubleCover_iff]
  refine exists_congr fun ι ↦ exists_congr fun _ ↦ exists_congr fun base ↦
    exists_congr fun cyc ↦ and_congr_right fun _ ↦ forall₂_congr fun e _ ↦ ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- A graph `G` has an *orientable cycle double cover* (OCDC) if there exists a finite family of
oriented cycles of `G` such that every dart of `G` belongs to the dart list of exactly `1` cycle
in the family. -/
def HasOrientableCycleDoubleCover : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (base : ι → V) (cyc : ∀ i, G.Walk (base i) (base i)),
    (∀ i, (cyc i).IsCycle) ∧
    ∀ d : G.Dart, Nat.card {i : ι // d ∈ (cyc i).darts} = 1

theorem hasOrientableCycleDoubleCover_def :
    G.HasOrientableCycleDoubleCover =
      (∃ (ι : Type) (_ : Fintype ι) (base : ι → V) (cyc : ∀ i, G.Walk (base i) (base i)),
        (∀ i, (cyc i).IsCycle) ∧
        ∀ d : G.Dart, Nat.card {i : ι // d ∈ (cyc i).darts} = 1) := (rfl)

@[simp, grind =]
theorem hasOrientableCycleDoubleCover_iff :
    G.HasOrientableCycleDoubleCover ↔
      ∃ (ι : Type) (_ : Fintype ι) (base : ι → V) (cyc : ∀ i, G.Walk (base i) (base i)),
        (∀ i, (cyc i).IsCycle) ∧
        ∀ d : G.Dart, Nat.card {i : ι // d ∈ (cyc i).darts} = 1 := Iff.rfl

/-- Characterization of `HasOrientableCycleDoubleCover` using `(Finset.univ.filter ...).card` when
`[DecidableEq V]` is available. -/
theorem hasOrientableCycleDoubleCover_iff_card_filter [DecidableEq V] :
    G.HasOrientableCycleDoubleCover ↔
      ∃ (ι : Type) (_ : Fintype ι) (base : ι → V) (cyc : ∀ i, G.Walk (base i) (base i)),
        (∀ i, (cyc i).IsCycle) ∧
        ∀ d : G.Dart, (Finset.univ.filter fun i ↦ d ∈ (cyc i).darts).card = 1 := by
  simp only [hasOrientableCycleDoubleCover_iff]
  refine exists_congr fun ι ↦ exists_congr fun _ ↦ exists_congr fun base ↦
    exists_congr fun cyc ↦ and_congr_right fun _ ↦ forall_congr' fun d ↦ ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- A cycle in a simple graph cannot traverse both a dart `d` and its reversal `d.symm`. -/
theorem not_mem_darts_and_symm_of_isCycle {G : SimpleGraph V} {u : V} {p : G.Walk u u}
    (hp : p.IsCycle) {d : G.Dart} (hd : d ∈ p.darts) (hds : d.symm ∈ p.darts) : False := by
  have hnodup : p.edges.Nodup := hp.edges_nodup
  obtain ⟨k₁, hk₁, hget₁⟩ := List.getElem_of_mem hd
  obtain ⟨k₂, hk₂, hget₂⟩ := List.getElem_of_mem hds
  have hne : k₁ ≠ k₂ := by
    intro heq; subst heq
    have : d = d.symm := hget₁.symm.trans hget₂
    exact d.adj.ne (congrArg (fun x : G.Dart ↦ x.fst) this)
  have hlen : p.edges.length = p.darts.length := by rw [Walk.length_edges, Walk.length_darts]
  have he1 : p.edges[k₁]'(by omega) = d.edge := by
    rw [Walk.getElem_edges_eq_edge_getElem_darts, hget₁]
  have he2 : p.edges[k₂]'(by omega) = d.edge := by
    rw [Walk.getElem_edges_eq_edge_getElem_darts, hget₂]; exact d.edge_symm
  have hfin := (List.nodup_iff_injective_getElem.mp hnodup)
    (a₁ := ⟨k₁, by omega⟩) (a₂ := ⟨k₂, by omega⟩) (he1.trans he2.symm)
  exact hne (congrArg Fin.val hfin)

/-- Membership of `d.edge` in `p.edges` is equivalent to `d ∈ p.darts ∨ d.symm ∈ p.darts`. -/
theorem mem_edges_iff_mem_darts_or_symm {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (d : G.Dart) : d.edge ∈ p.edges ↔ d ∈ p.darts ∨ d.symm ∈ p.darts := by
  rw [Walk.edges_eq_map_darts, List.mem_map]
  constructor
  · rintro ⟨d', hd', heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; convert hd' using 1; exact Dart.ext _ _ (Prod.ext h1.symm h2.symm)
    · right; convert hd' using 1; exact Dart.ext _ _ (Prod.ext h1.symm h2.symm)
  · rintro (h | h)
    · exact ⟨d, h, rfl⟩
    · exact ⟨d.symm, h, d.edge_symm⟩

private lemma card_edge_eq_two_of_card_dart_eq_one {G : SimpleGraph V} {ι : Type} [Finite ι]
    {base : ι → V} {cyc : ∀ i, G.Walk (base i) (base i)}
    (hcyc : ∀ i, (cyc i).IsCycle)
    (hdart : ∀ d : G.Dart, Nat.card {i : ι // d ∈ (cyc i).darts} = 1)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Nat.card {i : ι // e ∈ (cyc i).edges} = 2 := by
  classical
  let d : G.Dart := ⟨Quot.out e, G.mem_edgeSet.mp (by
    have hq : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
    rwa [hq])⟩
  have hde : d.edge = e := Quot.out_eq e
  rw [← hde]
  have hbij : {i : ι // d.edge ∈ (cyc i).edges} ≃
      {i : ι // d ∈ (cyc i).darts} ⊕ {i : ι // d.symm ∈ (cyc i).darts} :=
    { toFun := fun ⟨i, hi⟩ ↦
        if h : d ∈ (cyc i).darts then .inl ⟨i, h⟩
        else .inr ⟨i, ((mem_edges_iff_mem_darts_or_symm d).mp hi).resolve_left h⟩
      invFun := Sum.elim
        (fun ⟨i, hi⟩ ↦ ⟨i, (mem_edges_iff_mem_darts_or_symm d).mpr (.inl hi)⟩)
        (fun ⟨i, hi⟩ ↦ ⟨i, (mem_edges_iff_mem_darts_or_symm d).mpr (.inr hi)⟩)
      left_inv := fun ⟨i, hi⟩ ↦ by
        by_cases h : d ∈ (cyc i).darts
        · simp [h]
        · simp [h]
      right_inv := fun s ↦ by
        rcases s with ⟨i, hi⟩ | ⟨i, hi⟩
        · simp [hi]
        · have hnd : d ∉ (cyc i).darts := fun hd ↦
            not_mem_darts_and_symm_of_isCycle (hcyc i) hd hi
          simp [hnd] }
  rw [Nat.card_congr hbij, Nat.card_sum, hdart d, hdart d.symm]

/-- Every orientable cycle double cover is in particular a cycle double cover. -/
theorem HasOrientableCycleDoubleCover.hasCycleDoubleCover {G : SimpleGraph V}
    (h : G.HasOrientableCycleDoubleCover) : G.HasCycleDoubleCover := by
  obtain ⟨ι, hfin, base, cyc, hcyc, hdart⟩ := h
  exact ⟨ι, hfin, base, cyc, hcyc, fun _ he ↦
    card_edge_eq_two_of_card_dart_eq_one hcyc hdart he⟩

end CycleDoubleCoverDefs

/-! ### Strong Surface Embeddings Yield Cycle Double Covers -/

section FromStrongEmbedding

variable {V : Type u} {G : SimpleGraph V}

/-- Every strong closed 2-cell surface embedding of `G` yields a cycle double cover of `G`
given by its facial cycles. -/
theorem SurfaceEmbedding.IsStrong.hasCycleDoubleCover {Φ : G.SurfaceEmbedding.{u, w}}
    (hs : Φ.IsStrong) : G.HasCycleDoubleCover := by
  classical
  let _ : Fintype Φ.Face := Fintype.ofFinite Φ.Face
  let eF : Fin (Fintype.card Φ.Face) ≃ Φ.Face := (Fintype.equivFin Φ.Face).symm
  let Ψ := Φ.reindexFace eF
  have hs' : Ψ.IsStrong := (Φ.reindexFace_isStrong_iff eF).mpr hs
  have hcyc : ∀ f : Fin (Fintype.card Φ.Face), (Ψ.faceWalk f).IsCycle :=
    Ψ.isStrong_iff_forall_isCycle.mp hs'
  refine ⟨Fin (Fintype.card Φ.Face), inferInstance,
    fun f ↦ Ψ.faceVertex f ⟨0, Ψ.sides_pos f⟩, fun f ↦ Ψ.faceWalk f, hcyc, fun e he ↦ ?_⟩
  let d : G.Dart := ⟨Quot.out e, G.mem_edgeSet.mp (by
    have hq : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
    rwa [hq])⟩
  have hde : d.edge = e := Quot.out_eq e
  -- For each face `f`, at most one side of `f` has edge `e` (since `(Ψ.faceWalk f).edges.Nodup`).
  have huniq_side : ∀ (f : Ψ.Face) (i j : Fin (Ψ.sides f)),
      (Ψ.side f i).edge = e → (Ψ.side f j).edge = e → i = j := by
    intro f i j hi hj
    have hnodup : (Ψ.faceWalk f).edges.Nodup := (hcyc f).edges_nodup
    rw [Ψ.edges_faceWalk f, List.nodup_ofFn] at hnodup
    exact hnodup (hi.trans hj.symm)
  -- Bijection between `{c : Corner // (outgoing c).edge = e}` and
  -- `{c // outgoing c = d.symm} ⊕ {c // outgoing c = d}`:
  let S := Ψ.toSurfaceModel
  let S_edge := {c : S.Corner // (S.outgoing c : G.Dart).edge = e}
  have hcard_S : Nat.card S_edge = 2 := by
    have hdisj : S_edge ≃
        {c : S.Corner // S.outgoing c = d.symm} ⊕ {c : S.Corner // S.outgoing c = d} :=
      { toFun := fun ⟨c, hc⟩ ↦
          if h : S.outgoing c = d.symm then .inl ⟨c, h⟩
          else .inr ⟨c, by
            have heq : (S.outgoing c : G.Dart).edge = d.edge := hc.trans hde.symm
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Dart.ext _ _ (Prod.ext h1 h2)
            · exact (h (Dart.ext _ _ (Prod.ext h1 h2))).elim⟩
        invFun := Sum.elim
          (fun ⟨c, hc⟩ ↦ ⟨c, (congrArg Dart.edge hc).trans (d.edge_symm.trans hde)⟩)
          (fun ⟨c, hc⟩ ↦ ⟨c, (congrArg Dart.edge hc).trans hde⟩)
        left_inv := fun ⟨c, hc⟩ ↦ by
          by_cases h : S.outgoing c = d.symm
          · simp only [dite_eq_left h, Sum.elim_inl]
          · simp only [dite_eq_right h, Sum.elim_inr]
        right_inv := fun s ↦ by
          rcases s with ⟨c, hc⟩ | ⟨c, hc⟩
          · simp only [Sum.elim_inl, dite_eq_left hc]
          · have hne : S.outgoing c ≠ d.symm := by
              rw [hc]; intro heq; exact d.adj.ne (congrArg (fun x : G.Dart ↦ x.fst) heq)
            simp only [Sum.elim_inr, dite_eq_right hne] }
    rw [Nat.card_congr hdisj, Nat.card_sum, ← S.sideCount_def d.symm, ← S.sideCount_def d]
    exact (isClosed_iff_forall_sideCount_eq_two.mp Ψ.toSurfaceModel_isClosed) d
  -- Bijection between `S_edge` and `{f : Fin (Fintype.card Φ.Face) // e ∈ (Ψ.faceWalk f).edges}`:
  have hbijT : S_edge ≃ {f : Fin (Fintype.card Φ.Face) // e ∈ (Ψ.faceWalk f).edges} :=
    { toFun := fun ⟨⟨(f : Fin (Fintype.card Φ.Face)), i⟩, hc⟩ ↦
        ⟨f, (Ψ.mem_edges_faceWalk_iff).mpr ((Ψ.mem_faceEdges_iff).mpr ⟨i, by
          rw [S.outgoing_def] at hc; exact hc⟩)⟩
      invFun := fun ⟨f, hf⟩ ↦ by
        have hmem : ∃ i : Fin (Ψ.sides f), (Ψ.side f i).edge = e :=
          (Ψ.mem_faceEdges_iff).mp ((Ψ.mem_edges_faceWalk_iff).mp hf)
        exact ⟨⟨f, Classical.choose hmem⟩, by
          rw [S.outgoing_def]; exact Classical.choose_spec hmem⟩
      left_inv := fun ⟨⟨(f : Fin (Fintype.card Φ.Face)), i⟩, hc⟩ ↦ by
        apply Subtype.ext
        have hi : (Ψ.side f i).edge = e := by rw [S.outgoing_def] at hc; exact hc
        have hmem : ∃ j : Fin (Ψ.sides f), (Ψ.side f j).edge = e := ⟨i, hi⟩
        have hij : Classical.choose hmem = i :=
          huniq_side f (Classical.choose hmem) i (Classical.choose_spec hmem) hi
        exact Sigma.ext rfl (heq_of_eq hij)
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Nat.card_congr hbijT, hcard_S]

/-- Every orientable strong closed 2-cell surface embedding of `G` yields an orientable cycle
double cover of `G`. -/
theorem SurfaceEmbedding.IsStrong.hasOrientableCycleDoubleCover {Φ : G.SurfaceEmbedding.{u, w}}
    (ho : Φ.IsOrientable) (hs : Φ.IsStrong) : G.HasOrientableCycleDoubleCover := by
  classical
  let _ : Fintype Φ.Face := Fintype.ofFinite Φ.Face
  let eF : Fin (Fintype.card Φ.Face) ≃ Φ.Face := (Fintype.equivFin Φ.Face).symm
  let Ψ := Φ.reindexFace eF
  let S := Ψ.toSurfaceModel
  have ho' : Ψ.IsOrientable := (Φ.reindexFace_isOrientable_iff eF).mpr ho
  have hs' : Ψ.IsStrong := (Φ.reindexFace_isStrong_iff eF).mpr hs
  have hcyc : ∀ f : Fin (Fintype.card Φ.Face), (Ψ.faceWalk f).IsCycle :=
    Ψ.isStrong_iff_forall_isCycle.mp hs'
  obtain ⟨σ, hσ⟩ := (PolygonalComplex.isOrientable_iff S.toPolygonalComplex).mp
    ((SurfaceEmbedding.isOrientable_iff Ψ).mp ho')
  let orientWalk (f : Fin (Fintype.card Φ.Face)) :
      G.Walk (Ψ.faceVertex f ⟨0, Ψ.sides_pos f⟩) (Ψ.faceVertex f ⟨0, Ψ.sides_pos f⟩) :=
    if σ f then Ψ.faceWalk f else (Ψ.faceWalk f).reverse
  have horient_cyc : ∀ f : Fin (Fintype.card Φ.Face), (orientWalk f).IsCycle := fun f ↦ by
    dsimp only [orientWalk]
    split_ifs
    · exact hcyc f
    · exact Walk.isCycle_reverse.mpr (hcyc f)
  have hmem_orient : ∀ (f : Fin (Fintype.card Φ.Face)) (d : G.Dart),
      d ∈ (orientWalk f).darts ↔ ∃ i : Fin (Ψ.sides f), S.orientedSide σ ⟨f, i⟩ = d := by
    intro f d
    dsimp only [orientWalk]
    have hfw : (Ψ.faceWalk f).darts = List.ofFn (Ψ.side f) := Ψ.darts_faceWalk f
    cases hf : σ f
    · simp only [Bool.false_eq_true, ↓reduceIte, Walk.mem_darts_reverse]
      rw [hfw, List.mem_ofFn]
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨i, ?_⟩
        rw [orientedSide_of_eq_false _ hf, S.outgoing_def]
        exact (congrArg Dart.symm hi).trans (Dart.symm_symm d)
      · rintro ⟨i, hi⟩
        refine ⟨i, ?_⟩
        rw [orientedSide_of_eq_false _ hf, S.outgoing_def] at hi
        exact (Dart.symm_symm _).symm.trans (congrArg Dart.symm hi)
    · simp only [↓reduceIte]
      rw [hfw, List.mem_ofFn]
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨i, ?_⟩
        rw [orientedSide_of_eq_true _ hf, S.outgoing_def]; exact hi
      · rintro ⟨i, hi⟩
        refine ⟨i, ?_⟩
        rw [orientedSide_of_eq_true _ hf, S.outgoing_def] at hi; exact hi
  refine ⟨Fin (Fintype.card Φ.Face), inferInstance,
    fun f ↦ Ψ.faceVertex f ⟨0, Ψ.sides_pos f⟩, orientWalk, horient_cyc, fun d ↦ ?_⟩
  let S_edge := {c : S.Corner // S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d}
  have hcard2 : Nat.card S_edge = 2 := by
    have hdisj : S_edge ≃
        {c : S.Corner // S.outgoing c = d.symm} ⊕ {c : S.Corner // S.outgoing c = d} :=
      { toFun := fun ⟨c, hc⟩ ↦
          if h : S.outgoing c = d.symm then .inl ⟨c, h⟩
          else .inr ⟨c, by
            rcases (S.graph.toGeomEdge_eq_toGeomEdge_iff).mp hc with h1 | h2
            · exact h1.symm
            · exact (h ((S.graph.rev_rev _).symm.trans (congrArg S.graph.rev h2.symm))).elim⟩
        invFun := Sum.elim
          (fun ⟨c, hc⟩ ↦ ⟨c, (S.graph.toGeomEdge_eq_toGeomEdge_iff).mpr
            (.inr (by rw [hc]; exact (Dart.symm_symm d).symm))⟩)
          (fun ⟨c, hc⟩ ↦ ⟨c, (S.graph.toGeomEdge_eq_toGeomEdge_iff).mpr (.inl hc.symm)⟩)
        left_inv := fun ⟨c, hc⟩ ↦ by
          by_cases h : S.outgoing c = d.symm
          · simp only [dite_eq_left h, Sum.elim_inl]
          · simp only [dite_eq_right h, Sum.elim_inr]
        right_inv := fun s ↦ by
          rcases s with ⟨c, hc⟩ | ⟨c, hc⟩
          · simp only [Sum.elim_inl, dite_eq_left hc]
          · have hne : S.outgoing c ≠ d.symm := by
              rw [hc]; intro heq; exact d.adj.ne (congrArg (fun x : G.Dart ↦ x.fst) heq)
            simp only [Sum.elim_inr, dite_eq_right hne] }
    rw [Nat.card_congr hdisj, Nat.card_sum, ← S.sideCount_def d.symm, ← S.sideCount_def d]
    exact (isClosed_iff_forall_sideCount_eq_two.mp Ψ.toSurfaceModel_isClosed) d
  have _ : Fintype S_edge := Fintype.ofFinite S_edge
  have hfin2 : Fintype.card S_edge = 2 := (Nat.card_eq_fintype_card (α := S_edge)).symm.trans hcard2
  have h1lt : 1 < Fintype.card S_edge := by omega
  obtain ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, hne12⟩ := Fintype.one_lt_card_iff.mp h1lt
  have hc12 : c₁ ≠ c₂ := fun h ↦ hne12 (Subtype.ext h)
  have hrev := hσ c₁ c₂ hc12 (hc₁.trans hc₂.symm)
  have hgeom_or : ∀ c : S.Corner, S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d →
      S.orientedSide σ c = d ∨ S.orientedSide σ c = d.symm := fun c hc ↦ by
    have h1 : S.graph.toGeomEdge (S.orientedSide σ c) = S.graph.toGeomEdge d := by
      cases hs_c : σ c.1
      · rw [orientedSide_of_eq_false _ hs_c]
        exact (S.graph.toGeomEdge_rev _).trans hc
      · rw [orientedSide_of_eq_true _ hs_c]; exact hc
    rcases (S.graph.toGeomEdge_eq_toGeomEdge_iff).mp h1 with heq | hrv
    · exact .inl heq.symm
    · exact .inr ((S.graph.rev_rev _).symm.trans (congrArg S.graph.rev hrv.symm))
  have hex : ∃ c : S.Corner, S.orientedSide σ c = d := by
    rcases hgeom_or c₁ hc₁ with h1 | h1
    · exact ⟨c₁, h1⟩
    · refine ⟨c₂, ?_⟩; rw [hrev, h1]; exact Dart.symm_symm d
  obtain ⟨⟨(f₀ : Fin (Fintype.card Φ.Face)), i₀⟩, hfi₀⟩ := hex
  have _ : Unique {f : Fin (Fintype.card Φ.Face) // d ∈ (orientWalk f).darts} :=
    ⟨⟨⟨f₀, (hmem_orient f₀ d).mpr ⟨i₀, hfi₀⟩⟩⟩, fun ⟨f, hf⟩ ↦ by
      apply Subtype.ext
      obtain ⟨i, hi⟩ := (hmem_orient f d).mp hf
      by_contra hne_f
      have hne_c : (⟨f, i⟩ : S.Corner) ≠ ⟨f₀, i₀⟩ := fun h ↦ hne_f (congrArg Sigma.fst h)
      have hg (c : S.Corner) :
          S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge (S.orientedSide σ c) := by
        cases hsc : σ c.1
        · rw [orientedSide_of_eq_false _ hsc, S.graph.toGeomEdge_rev]
        · rw [orientedSide_of_eq_true _ hsc]
      have hgeom_eq : S.graph.toGeomEdge (S.outgoing ⟨f, i⟩) =
          S.graph.toGeomEdge (S.outgoing ⟨f₀, i₀⟩) := by rw [hg, hg, hi, hfi₀]
      have hopp := hσ ⟨f, i⟩ ⟨f₀, i₀⟩ hne_c hgeom_eq
      rw [hi, hfi₀] at hopp
      exact d.adj.ne (congrArg (fun x : G.Dart ↦ x.fst) hopp)⟩
  exact Nat.card_unique

end FromStrongEmbedding

/-! ### Cubic Graph Converse: CDC ↔ Strong Embedding -/

section CubicConverse

variable {V : Type u} {G : SimpleGraph V}

/-- Auxiliary construction: build a strong closed 2-cell surface embedding of a finite connected
cubic graph from a cycle double cover. -/
private noncomputable def cubicEmbeddingOfCDC [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hcub : ∀ v : V, G.degree v = 3)
    {ι : Type} [Fintype ι] {base : ι → V} {cyc : ∀ i, G.Walk (base i) (base i)}
    (hcyc : ∀ i, (cyc i).IsCycle)
    (hcdc : ∀ e ∈ G.edgeSet, Nat.card {i : ι // e ∈ (cyc i).edges} = 2) :
    G.SurfaceEmbedding.{u, 0} := by
  classical
  have hsides_pos : ∀ i : ι, 0 < (cyc i).length := fun i ↦ by
    have := (hcyc i).three_le_length; omega
  let sideFn : (i : ι) → Fin (cyc i).length → G.Dart := fun i k ↦
    (cyc i).darts[k.val]'(by rw [Walk.length_darts]; exact k.isLt)
  have htgt : ∀ (i : ι) (k : Fin (cyc i).length),
      (sideFn i k).snd = (sideFn i (finRotate (cyc i).length k)).fst := fun i k ↦ by
    have hgt1 : 1 < (cyc i).length := by have := (hcyc i).three_le_length; omega
    have _ : NeZero (cyc i).length := ⟨(hsides_pos i).ne'⟩
    have hv1 : ((1 : Fin (cyc i).length) : ℕ) = 1 := Nat.mod_eq_of_lt hgt1
    have hfst : ∀ (m : ℕ) (hm : m < (cyc i).darts.length),
        ((cyc i).darts[m]).fst = (cyc i).getVert m :=
      fun m hm ↦ congrArg (fun d : G.Dart ↦ d.fst) (Walk.darts_getElem_eq_getVert m hm)
    have hsnd : ∀ (m : ℕ) (hm : m < (cyc i).darts.length),
        ((cyc i).darts[m]).snd = (cyc i).getVert (m + 1) :=
      fun m hm ↦ congrArg (fun d : G.Dart ↦ d.snd) (Walk.darts_getElem_eq_getVert m hm)
    change ((cyc i).darts[k.val]'_).snd = ((cyc i).darts[(finRotate (cyc i).length k).val]'_).fst
    rw [hsnd, hfst]
    by_cases hlast : k.val + 1 < (cyc i).length
    · have hrot : (finRotate (cyc i).length k).val = k.val + 1 := by
        rw [finRotate_apply, Fin.val_add, hv1, Nat.mod_eq_of_lt hlast]
      rw [hrot]
    · have heq : k.val + 1 = (cyc i).length := by omega
      have hrot : (finRotate (cyc i).length k).val = 0 := by
        rw [finRotate_apply, Fin.val_add, hv1, heq, Nat.mod_self]
      rw [hrot, heq, Walk.getVert_length, Walk.getVert_zero]
  let C : PolygonalComplex.{u, u, 0} :=
    { graph := G.toSerreGraph
      Face := ι
      sides := fun i ↦ (cyc i).length
      sides_pos := hsides_pos
      side := sideFn
      tgt_side := htgt }
  have _ : Finite C.Face := inferInstanceAs (Finite ι)
  have _ : Finite C.Corner := inferInstance
  have hlinkDeg : ∀ d : C.graph.E, C.linkDegree d = 2 := fun d ↦ by
    have hl : C.linkDegree d = C.sideCount (C.graph.rev d) + C.sideCount d :=
      C.linkDegree_eq_sideCount_rev_add_sideCount d
    rw [hl, C.sideCount_def, C.sideCount_def, ← Nat.card_sum]
    let dd : G.Dart := d
    let S_sum := {c : C.Corner // C.outgoing c = C.graph.rev d} ⊕ {c : C.Corner // C.outgoing c = d}
    have huniq : ∀ (i : ι) (k₁ k₂ : Fin (cyc i).length),
        (sideFn i k₁).edge = dd.edge → (sideFn i k₂).edge = dd.edge → k₁ = k₂ :=
      fun i k₁ k₂ h1 h2 ↦ by
        have hnodup : (cyc i).edges.Nodup := (hcyc i).edges_nodup
        have hlen : (cyc i).edges.length = (cyc i).length := Walk.length_edges (cyc i)
        have he (k : Fin (cyc i).length) : (cyc i).edges[k.val]'(by omega) = (sideFn i k).edge :=
          Walk.getElem_edges_eq_edge_getElem_darts (p := cyc i) (by omega)
        have hfin := (List.nodup_iff_injective_getElem.mp hnodup)
          (a₁ := ⟨k₁.val, by omega⟩) (a₂ := ⟨k₂.val, by omega⟩)
          ((he k₁).trans (h1.trans (h2.symm.trans (he k₂).symm)))
        exact Fin.ext (congrArg (fun x : Fin (cyc i).edges.length ↦ x.val) hfin)
    have hbij : S_sum ≃ {i : ι // dd.edge ∈ (cyc i).edges} :=
      { toFun := Sum.elim
          (fun ⟨⟨i, k⟩, hk⟩ ↦ ⟨i, (mem_edges_iff_mem_darts_or_symm dd).mpr (.inr (by
            rw [C.outgoing_def] at hk
            have hk' : sideFn i k = dd.symm := hk
            exact hk' ▸ List.getElem_mem _))⟩)
          (fun ⟨⟨i, k⟩, hk⟩ ↦ ⟨i, (mem_edges_iff_mem_darts_or_symm dd).mpr (.inl (by
            rw [C.outgoing_def] at hk
            have hk' : sideFn i k = dd := hk
            exact hk' ▸ List.getElem_mem _))⟩)
        invFun := fun ⟨i, hi⟩ ↦ by
          by_cases hrev : dd.symm ∈ (cyc i).darts
          · have hex := List.getElem_of_mem hrev
            have hlt_d : Classical.choose hex < (cyc i).darts.length :=
              (Classical.choose_spec hex).1
            have hlt : Classical.choose hex < (cyc i).length :=
              (Walk.length_darts (cyc i)) ▸ hlt_d
            exact .inl ⟨⟨i, ⟨Classical.choose hex, hlt⟩⟩, by
              rw [C.outgoing_def]; exact (Classical.choose_spec hex).2⟩
          · have hd_mem : dd ∈ (cyc i).darts :=
              ((mem_edges_iff_mem_darts_or_symm dd).mp hi).resolve_right hrev
            have hex := List.getElem_of_mem hd_mem
            have hlt_d : Classical.choose hex < (cyc i).darts.length :=
              (Classical.choose_spec hex).1
            have hlt : Classical.choose hex < (cyc i).length :=
              (Walk.length_darts (cyc i)) ▸ hlt_d
            exact .inr ⟨⟨i, ⟨Classical.choose hex, hlt⟩⟩, by
              rw [C.outgoing_def]; exact (Classical.choose_spec hex).2⟩
        left_inv := fun s ↦ by
          rcases s with ⟨⟨i, k⟩, hk⟩ | ⟨⟨i, k⟩, hk⟩
          · rw [C.outgoing_def] at hk
            have hk' : sideFn i k = dd.symm := hk
            have hrev : dd.symm ∈ (cyc i).darts := hk' ▸ List.getElem_mem _
            simp only [Sum.elim_inl, hrev, ↓reduceDIte]
            congr 1; apply Subtype.ext
            set m := Classical.choose (List.getElem_of_mem hrev)
            have hm_spec := Classical.choose_spec (List.getElem_of_mem hrev)
            have hm_lt : m < (cyc i).length := (Walk.length_darts (cyc i)) ▸ hm_spec.1
            have heq : (⟨m, hm_lt⟩ : Fin (cyc i).length) = k :=
              huniq i ⟨m, hm_lt⟩ k ((congrArg Dart.edge hm_spec.2).trans dd.edge_symm)
                ((congrArg Dart.edge hk').trans dd.edge_symm)
            exact Sigma.ext rfl (heq_of_eq heq)
          · rw [C.outgoing_def] at hk
            have hk' : sideFn i k = dd := hk
            have hd_mem : dd ∈ (cyc i).darts := hk' ▸ List.getElem_mem _
            have hnrev : dd.symm ∉ (cyc i).darts := fun hrev ↦
              not_mem_darts_and_symm_of_isCycle (hcyc i) hd_mem hrev
            simp only [Sum.elim_inr, hnrev, ↓reduceDIte]
            congr 1; apply Subtype.ext
            set m := Classical.choose (List.getElem_of_mem hd_mem)
            have hm_spec := Classical.choose_spec (List.getElem_of_mem hd_mem)
            have hm_lt : m < (cyc i).length := (Walk.length_darts (cyc i)) ▸ hm_spec.1
            have heq : (⟨m, hm_lt⟩ : Fin (cyc i).length) = k :=
              huniq i ⟨m, hm_lt⟩ k (congrArg Dart.edge hm_spec.2) (congrArg Dart.edge hk')
            exact Sigma.ext rfl (heq_of_eq heq)
        right_inv := fun ⟨i, hi⟩ ↦ by
          by_cases hrev : dd.symm ∈ (cyc i).darts
          · simp [hrev]
          · simp [hrev] }
    rw [Nat.card_congr hbij]
    exact hcdc dd.edge dd.edge_mem
  have hno_loop : ∀ c : C.Corner, C.outgoing c ≠ C.graph.rev (C.incoming c) := fun ⟨i, k⟩ heq ↦ by
    rw [C.outgoing_def, C.incoming_def] at heq
    have h1 : sideFn i k ∈ (cyc i).darts := List.getElem_mem _
    have h2 : (sideFn i k).symm ∈ (cyc i).darts := by
      have : sideFn i ((finRotate (cyc i).length).symm k) ∈ (cyc i).darts := List.getElem_mem _
      have heq' : (sideFn i k).symm = sideFn i ((finRotate (cyc i).length).symm k) :=
        (congrArg Dart.symm heq).trans (Dart.symm_symm _)
      exact heq' ▸ this
    exact not_mem_darts_and_symm_of_isCycle (hcyc i) h1 h2
  have hex_adj_aux : ∀ (v : C.graph.V) (e : C.graph.E) (he : C.graph.src e = v),
      ∃ d : (C.vertexLink v).E,
        (C.vertexLink v).src d = ⟨e, he⟩ ∧ (C.vertexLink v).tgt d ≠ ⟨e, he⟩ := by
    intro v e he
    subst he
    have hld : C.linkDegree e = 2 := hlinkDeg e
    rw [C.linkDegree_def] at hld
    have hpos : 0 < Nat.card {d : (C.vertexLink (C.graph.src e)).E //
        ((C.vertexLink (C.graph.src e)).src d).val = e} := by omega
    obtain ⟨⟨d, hd⟩⟩ := Nat.card_pos_iff.mp hpos
    refine ⟨d, Subtype.ext hd, fun htgt_eq ↦ ?_⟩
    rcases d with ⟨⟨c, hc⟩, b0⟩
    cases b0
    · have hs : ((C.vertexLink (C.graph.src e)).src (⟨c, hc⟩, false)).val =
          C.graph.rev (C.incoming c) := C.vertexLink_src_false ⟨c, hc⟩
      have ht : ((C.vertexLink (C.graph.src e)).tgt (⟨c, hc⟩, false)).val = C.outgoing c :=
        (congrArg Subtype.val ((C.vertexLink (C.graph.src e)).src_rev (⟨c, hc⟩, false))).symm.trans
          (C.vertexLink_src_true ⟨c, hc⟩)
      exact hno_loop c (ht.symm.trans ((congrArg Subtype.val htgt_eq).trans (hd.symm.trans hs)))
    · have hs : ((C.vertexLink (C.graph.src e)).src (⟨c, hc⟩, true)).val = C.outgoing c :=
        C.vertexLink_src_true ⟨c, hc⟩
      have ht : ((C.vertexLink (C.graph.src e)).tgt (⟨c, hc⟩, true)).val =
          C.graph.rev (C.incoming c) :=
        (congrArg Subtype.val ((C.vertexLink (C.graph.src e)).src_rev (⟨c, hc⟩, true))).symm.trans
          (C.vertexLink_src_false ⟨c, hc⟩)
      exact hno_loop c (hs.symm.trans (hd.trans ((congrArg Subtype.val htgt_eq).symm.trans ht)))
  have hlink : ∀ v : C.graph.V, C.HasSurfaceLink v := fun v ↦ by
    have _ : Finite (C.vertexLink v).E :=
      inferInstanceAs (Finite ({c : C.Corner // C.cornerVertex c = v} × Bool))
    rw [C.hasSurfaceLink_iff]
    refine ⟨inferInstance, ?_, .inl fun e _ ↦ hlinkDeg e⟩
    let v' : V := v
    let lv := (C.vertexLink v).V
    have hlvEquiv : lv ≃ G.neighborSet v' :=
      { toFun := fun ⟨d, hd⟩ ↦ ⟨(d : G.Dart).snd, by
          have hd' : (d : G.Dart).fst = v' := hd
          rw [← hd']; exact (d : G.Dart).adj⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨(⟨(v', w), hw⟩ : G.Dart), rfl⟩
        left_inv := fun ⟨d, hd⟩ ↦ by
          apply Subtype.ext
          exact Dart.ext _ _ (Prod.ext hd.symm rfl)
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have _ : Fintype lv := Fintype.ofEquiv (G.neighborSet v') hlvEquiv.symm
    have hlvCard : Fintype.card lv = 3 := by
      rw [Fintype.card_congr hlvEquiv, G.card_neighborSet_eq_degree v']; exact hcub v'
    obtain ⟨a₀⟩ : Nonempty lv := Fintype.card_pos_iff.mp (by omega)
    refine ((C.vertexLink v).connected_iff).mpr
      ⟨⟨a₀⟩, (C.vertexLink v).preconnected_of_forall_nonempty_path a₀ fun b ↦ ?_⟩
    by_contra hb
    have hex_adj : ∀ x : lv, ∃ d : (C.vertexLink v).E,
        (C.vertexLink v).src d = x ∧ (C.vertexLink v).tgt d ≠ x :=
      fun ⟨e, he⟩ ↦ hex_adj_aux v e he
    obtain ⟨d₀, hd₀_src, hd₀_ne⟩ := hex_adj a₀
    let a₁ : lv := (C.vertexLink v).tgt d₀
    have ha₁_ne : a₀ ≠ a₁ := hd₀_ne.symm
    have ha₁_reach : Nonempty ((C.vertexLink v).Path a₀ a₁) :=
      ⟨@Quiver.Hom.toPath _ (C.vertexLink v).toQuiver a₀ a₁ ⟨d₀, hd₀_src, rfl⟩⟩
    have ha₀_reach : Nonempty ((C.vertexLink v).Path a₀ a₀) :=
      ⟨@Quiver.Path.nil _ (C.vertexLink v).toQuiver a₀⟩
    have hba₀ : b ≠ a₀ := fun h ↦ hb (h ▸ ha₀_reach)
    have hba₁ : b ≠ a₁ := fun h ↦ hb (h ▸ ha₁_reach)
    have huniv : ({a₀, a₁, b} : Finset lv) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [ha₁_ne, hba₀.symm]),
        Finset.card_insert_of_notMem (by simp [hba₁.symm]), Finset.card_singleton, hlvCard]
    obtain ⟨db, hdb_src, hdb_ne⟩ := hex_adj b
    let y : lv := (C.vertexLink v).tgt db
    have hy_mem : y ∈ ({a₀, a₁, b} : Finset lv) := huniv ▸ Finset.mem_univ y
    have hy_reach : Nonempty ((C.vertexLink v).Path a₀ y) := by
      rcases Finset.mem_insert.mp hy_mem with hy0 | h1
      · exact hy0.symm ▸ ha₀_reach
      · rcases Finset.mem_insert.mp h1 with hy1 | h2
        · exact hy1.symm ▸ ha₁_reach
        · exact (hdb_ne (Finset.mem_singleton.mp h2)).elim
    have hstep_yb : Nonempty ((C.vertexLink v).Path y b) :=
      ⟨@Quiver.Hom.toPath _ (C.vertexLink v).toQuiver y b
        ⟨(C.vertexLink v).rev db, rfl, by rw [SerreGraph.tgt_rev]; exact hdb_src⟩⟩
    exact hb ⟨hy_reach.some.comp hstep_yb.some⟩
  exact
    { Face := ι
      sides := fun i ↦ (cyc i).length
      sides_pos := hsides_pos
      side := sideFn
      tgt_side := htgt
      connected := toSerreGraph_connected_of_connected hconn
      hasSurfaceLink := hlink
      isClosed := isClosed_iff_forall_linkDegree_eq_two.mpr fun d ↦ hlinkDeg d }

private lemma cubicEmbeddingOfCDC_isStrong [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hcub : ∀ v : V, G.degree v = 3)
    {ι : Type} [Fintype ι] {base : ι → V} {cyc : ∀ i, G.Walk (base i) (base i)}
    (hcyc : ∀ i, (cyc i).IsCycle)
    (hcdc : ∀ e ∈ G.edgeSet, Nat.card {i : ι // e ∈ (cyc i).edges} = 2) :
    (cubicEmbeddingOfCDC hconn hcub hcyc hcdc).IsStrong := by
  rw [SurfaceEmbedding.isStrong_iff]
  intro f
  change 3 ≤ (cyc f).length ∧ Function.Injective fun k : Fin (cyc f).length ↦
    ((cyc f).darts[k.val]'(by rw [Walk.length_darts]; exact k.isLt)).fst
  refine ⟨(hcyc f).three_le_length, fun i j hij ↦ ?_⟩
  have hpath : (cyc f).dropLast.IsPath :=
    (Walk.isCycle_iff_isPath_dropLast_and_le_length.mp (hcyc f)).1
  have hne : ¬ (cyc f).Nil := fun h ↦ by
    have h3 := (hcyc f).three_le_length
    have h0 := Walk.length_eq_zero_iff.mpr h
    omega
  have hnodup : (cyc f).support.dropLast.Nodup := by
    rw [← Walk.support_dropLast hne]; exact hpath.support_nodup
  rw [SurfaceEmbedding.support_dropLast_eq_map_fst, List.nodup_iff_injective_getElem] at hnodup
  have hlen : ((cyc f).darts.map fun d ↦ d.fst).length = (cyc f).length := by
    rw [List.length_map, Walk.length_darts]
  have hfin_eq := hnodup (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) (by
    simp only [List.getElem_map]; exact hij)
  exact Fin.ext (congrArg (fun x : Fin ((cyc f).darts.map fun d ↦ d.fst).length ↦ x.val) hfin_eq)

/-- Every finite connected cubic graph admitting a cycle double cover admits a strong closed
2-cell surface embedding. -/
theorem hasStrongEmbedding_of_hasCycleDoubleCover_of_cubic [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hcub : ∀ v : V, G.degree v = 3) (hcdc : G.HasCycleDoubleCover) :
    ∃ g : ℕ, G.HasStrongEmbedding g := by
  obtain ⟨ι, hfin, base, cyc, hcyc, hcov⟩ := hcdc
  let Φ := cubicEmbeddingOfCDC hconn hcub hcyc hcov
  exact ⟨Φ.genus, (G.hasStrongEmbedding_iff Φ.genus).mpr
    ⟨Φ, cubicEmbeddingOfCDC_isStrong hconn hcub hcyc hcov, le_rfl⟩⟩

/-- Every finite connected cubic graph admitting an orientable cycle double cover admits an
orientable strong closed 2-cell surface embedding. -/
theorem hasOrientableStrongEmbedding_of_hasOrientableCycleDoubleCover_of_cubic [Fintype V]
    [DecidableRel G.Adj] (hconn : G.Connected) (hcub : ∀ v : V, G.degree v = 3)
    (hocdc : G.HasOrientableCycleDoubleCover) :
    ∃ g : ℕ, G.HasOrientableStrongEmbedding g := by
  classical
  obtain ⟨ι, hfin, base, cyc, hcyc, hdart⟩ := hocdc
  have hcov : ∀ e ∈ G.edgeSet, Nat.card {i : ι // e ∈ (cyc i).edges} = 2 :=
    fun _ he ↦ card_edge_eq_two_of_card_dart_eq_one hcyc hdart he
  let Φ := cubicEmbeddingOfCDC hconn hcub hcyc hcov
  have hs : Φ.IsStrong := cubicEmbeddingOfCDC_isStrong hconn hcub hcyc hcov
  have ho : Φ.IsOrientable := by
    rw [SurfaceEmbedding.isOrientable_iff, PolygonalComplex.isOrientable_iff]
    refine ⟨fun _ ↦ true, fun ⟨(f₁ : ι), (k₁ : Fin (cyc f₁).length)⟩
        ⟨(f₂ : ι), (k₂ : Fin (cyc f₂).length)⟩ hne hgeom ↦ ?_⟩
    rw [orientedSide_of_eq_true _ rfl, orientedSide_of_eq_true _ rfl]
    rw [SerreGraph.toGeomEdge_eq_toGeomEdge_iff] at hgeom
    rcases hgeom with heq | hrev
    · exfalso
      let d : G.Dart := Φ.toSurfaceModel.outgoing ⟨f₁, k₁⟩
      have h1 : d ∈ (cyc f₁).darts := by
        change Φ.toSurfaceModel.outgoing ⟨f₁, k₁⟩ ∈ (cyc f₁).darts
        rw [Φ.toSurfaceModel.outgoing_def]; exact List.getElem_mem _
      have h2 : d ∈ (cyc f₂).darts := by
        have h2' : Φ.toSurfaceModel.outgoing ⟨f₂, k₂⟩ = d := heq
        rw [← h2', Φ.toSurfaceModel.outgoing_def]; exact List.getElem_mem _
      have _ : Subsingleton {i : ι // d ∈ (cyc i).darts} :=
        (Nat.card_eq_one_iff_unique.mp (hdart d)).1
      have hf : f₁ = f₂ := congrArg Subtype.val
        (Subsingleton.elim (⟨f₁, h1⟩ : {i : ι // d ∈ (cyc i).darts}) ⟨f₂, h2⟩)
      subst hf
      have hnodup : (cyc f₁).darts.Nodup := by
        have hed := (hcyc f₁).edges_nodup
        rw [Walk.edges_eq_map_darts] at hed
        exact List.Nodup.of_map _ hed
      rw [Φ.toSurfaceModel.outgoing_def, Φ.toSurfaceModel.outgoing_def] at heq
      have hfin_eq := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨k₂.val, by rw [Walk.length_darts]; exact k₂.isLt⟩)
        (a₂ := ⟨k₁.val, by rw [Walk.length_darts]; exact k₁.isLt⟩) heq
      have hk : k₁ = k₂ := Fin.ext (congrArg Fin.val hfin_eq).symm
      exact hne (Sigma.ext rfl (heq_of_eq hk))
    · exact hrev
  exact ⟨Φ.genus, (G.hasOrientableStrongEmbedding_iff Φ.genus).mpr ⟨Φ, ho, hs, le_rfl⟩⟩

/-- **Cubic strong-embedding equivalence**: a finite connected cubic graph admits a strong closed
2-cell surface embedding if and only if it admits a cycle double cover. -/
theorem hasStrongEmbedding_iff_hasCycleDoubleCover_of_cubic [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hcub : ∀ v : V, G.degree v = 3) :
    (∃ g : ℕ, G.HasStrongEmbedding g) ↔ G.HasCycleDoubleCover :=
  ⟨fun ⟨g, hg⟩ ↦ by
      obtain ⟨Φ, hs, _⟩ := (G.hasStrongEmbedding_iff g).mp hg
      exact hs.hasCycleDoubleCover,
    hasStrongEmbedding_of_hasCycleDoubleCover_of_cubic hconn hcub⟩

/-- **Cubic orientable strong-embedding equivalence**: a finite connected cubic graph admits an
orientable strong closed 2-cell surface embedding if and only if it admits an orientable cycle
double cover. -/
theorem hasOrientableStrongEmbedding_iff_hasOrientableCycleDoubleCover_of_cubic [Fintype V]
    [DecidableRel G.Adj] (hconn : G.Connected) (hcub : ∀ v : V, G.degree v = 3) :
    (∃ g : ℕ, G.HasOrientableStrongEmbedding g) ↔ G.HasOrientableCycleDoubleCover :=
  ⟨fun ⟨g, hg⟩ ↦ by
      obtain ⟨Φ, ho, hs, _⟩ := (G.hasOrientableStrongEmbedding_iff g).mp hg
      exact hs.hasOrientableCycleDoubleCover ho,
    hasOrientableStrongEmbedding_of_hasOrientableCycleDoubleCover_of_cubic hconn hcub⟩

end CubicConverse

/-! ### Canonical Open Conjectures (standard Lean axioms `Prop`) -/

section OpenConjectures

/-- **Cycle Double Cover Conjecture** (Szekeres 1973, Seymour 1979): every finite bridgeless
(`2`-edge-connected) simple graph admits a cycle double cover. -/
def CycleDoubleCoverConjecture : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V), G.IsEdgeConnected 2 → G.HasCycleDoubleCover

theorem cycleDoubleCoverConjecture_def :
    CycleDoubleCoverConjecture =
      (∀ {V : Type} [Finite V] (G : SimpleGraph V),
        G.IsEdgeConnected 2 → G.HasCycleDoubleCover) := (rfl)

/-- **Orientable Cycle Double Cover Conjecture** (Jaeger 1985): every finite bridgeless
(`2`-edge-connected) simple graph admits an orientable cycle double cover. -/
def OrientableCycleDoubleCoverConjecture : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V),
    G.IsEdgeConnected 2 → G.HasOrientableCycleDoubleCover

theorem orientableCycleDoubleCoverConjecture_def :
    OrientableCycleDoubleCoverConjecture =
      (∀ {V : Type} [Finite V] (G : SimpleGraph V),
        G.IsEdgeConnected 2 → G.HasOrientableCycleDoubleCover) := (rfl)

/-- **Strong Embedding Conjecture** (Jaeger 1985, Seymour 1979): every finite `2`-vertex-connected
simple graph admits a strong closed 2-cell surface embedding (`G.strongGenus < ⊤`). -/
def StrongEmbeddingConjecture : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V), G.IsVertexConnected 2 → G.strongGenus < ⊤

theorem strongEmbeddingConjecture_def :
    StrongEmbeddingConjecture =
      (∀ {V : Type} [Finite V] (G : SimpleGraph V),
        G.IsVertexConnected 2 → G.strongGenus < ⊤) := (rfl)

/-- **Orientable Strong Embedding Conjecture** (Jaeger, Mohar): every finite `2`-vertex-connected
simple graph admits an orientable strong closed 2-cell surface embedding
(`G.orientableStrongGenus < ⊤`). -/
def OrientableStrongEmbeddingConjecture : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V),
    G.IsVertexConnected 2 → G.orientableStrongGenus < ⊤

theorem orientableStrongEmbeddingConjecture_def :
    OrientableStrongEmbeddingConjecture =
      (∀ {V : Type} [Finite V] (G : SimpleGraph V),
        G.IsVertexConnected 2 → G.orientableStrongGenus < ⊤) := (rfl)

/-- The Orientable Cycle Double Cover Conjecture implies the Cycle Double Cover Conjecture. -/
theorem cycleDoubleCoverConjecture_of_orientable
    (h : OrientableCycleDoubleCoverConjecture) : CycleDoubleCoverConjecture :=
  fun G h2 ↦ (h G h2).hasCycleDoubleCover

/-- The Orientable Strong Embedding Conjecture implies the Strong Embedding Conjecture. -/
theorem strongEmbeddingConjecture_of_orientable
    (h : OrientableStrongEmbeddingConjecture) : StrongEmbeddingConjecture := fun G h2 ↦ by
  obtain ⟨g, hg⟩ := (G.orientableStrongGenus_lt_top_iff).mp (h G h2)
  obtain ⟨Φ, _, hs, hle⟩ := (G.hasOrientableStrongEmbedding_iff g).mp hg
  exact (G.strongGenus_lt_top_iff).mpr ⟨g, (G.hasStrongEmbedding_iff g).mpr ⟨Φ, hs, hle⟩⟩

/-- The Strong Embedding Conjecture implies that every finite `2`-vertex-connected graph has a
cycle double cover. -/
theorem hasCycleDoubleCover_of_strongEmbeddingConjecture (h : StrongEmbeddingConjecture)
    {V : Type} [Finite V] (G : SimpleGraph V) (h2 : G.IsVertexConnected 2) :
    G.HasCycleDoubleCover := by
  obtain ⟨g, hg⟩ := (G.strongGenus_lt_top_iff).mp (h G h2)
  obtain ⟨Φ, hs, _⟩ := (G.hasStrongEmbedding_iff g).mp hg
  exact hs.hasCycleDoubleCover

/-- The Orientable Strong Embedding Conjecture implies that every finite `2`-vertex-connected graph
has an orientable cycle double cover. -/
theorem hasOrientableCycleDoubleCover_of_orientableStrongEmbeddingConjecture
    (h : OrientableStrongEmbeddingConjecture)
    {V : Type} [Finite V] (G : SimpleGraph V) (h2 : G.IsVertexConnected 2) :
    G.HasOrientableCycleDoubleCover := by
  obtain ⟨g, hg⟩ := (G.orientableStrongGenus_lt_top_iff).mp (h G h2)
  obtain ⟨Φ, ho, hs, _⟩ := (G.hasOrientableStrongEmbedding_iff g).mp hg
  exact hs.hasOrientableCycleDoubleCover ho

end OpenConjectures

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: $K_4$ admits an orientable cycle double cover (from its tetrahedral
embedding). -/
theorem hasOrientableCycleDoubleCover_completeGraph_fin4 :
    (⊤ : SimpleGraph (Fin 4)).HasOrientableCycleDoubleCover :=
  isStrong_completeGraphFin4SurfaceEmbedding.hasOrientableCycleDoubleCover
    isOrientable_completeGraphFin4SurfaceEmbedding

/-- Positive witness: $K_4$ admits a cycle double cover. -/
theorem hasCycleDoubleCover_completeGraph_fin4 :
    (⊤ : SimpleGraph (Fin 4)).HasCycleDoubleCover :=
  hasOrientableCycleDoubleCover_completeGraph_fin4.hasCycleDoubleCover

/-- Negative witness: $K_2$ (a single bridge edge on `Fin 2`) admits no cycle double cover. -/
theorem not_hasCycleDoubleCover_completeGraph_fin2 :
    ¬ (⊤ : SimpleGraph (Fin 2)).HasCycleDoubleCover := by
  rintro ⟨ι, _, base, cyc, hcyc, hcov⟩
  have he : s((0 : Fin 2), (1 : Fin 2)) ∈ (⊤ : SimpleGraph (Fin 2)).edgeSet := by decide
  have hcard : Nat.card {i : ι // s((0 : Fin 2), (1 : Fin 2)) ∈ (cyc i).edges} = 2 :=
    hcov s((0 : Fin 2), (1 : Fin 2)) he
  have hpos : 0 < Nat.card {i : ι // s((0 : Fin 2), (1 : Fin 2)) ∈ (cyc i).edges} := by omega
  obtain ⟨⟨i, _⟩⟩ := Nat.card_pos_iff.mp hpos
  have h3 : 3 ≤ (cyc i).length := (hcyc i).three_le_length
  have hne : ¬ (cyc i).Nil := fun h ↦ by
    have h0 := Walk.length_eq_zero_iff.mpr h; omega
  have hpath : (cyc i).dropLast.IsPath :=
    (Walk.isCycle_iff_isPath_dropLast_and_le_length.mp (hcyc i)).1
  have hnodup : (cyc i).support.dropLast.Nodup := by
    rw [← Walk.support_dropLast hne]; exact hpath.support_nodup
  have hlen : (cyc i).support.dropLast.length = (cyc i).length := by
    rw [List.length_dropLast, Walk.length_support]; omega
  have hle2 : (cyc i).support.dropLast.length ≤ Fintype.card (Fin 2) :=
    hnodup.length_le_card
  simp only [Fintype.card_fin] at hle2
  omega

end Witnesses

/-! ### Genus-Preserving Minimum-Counterexample Girth Reductions -/

section MinCDCGirthReduction

/-- Genus-preserving orientable minimum-counterexample girth-`k` reduction property at genus `g`:
if there exists a finite `2`-edge-connected simple graph of orientable genus at most `g` without a
cycle double cover, then there exists a finite `3`-vertex-connected cubic simple graph of extended
girth at least `k` and orientable genus at most `g` without a cycle double cover. -/
def HasOrientableMinCDCGirthReduction (k g : ℕ) : Prop :=
  (∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.IsEdgeConnected 2 ∧ G.orientableGenus ≤ g ∧ ¬ G.HasCycleDoubleCover) →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsVertexConnected 3 ∧
      (∀ v, (G.neighborSet v).ncard = 3) ∧ (k : ℕ∞) ≤ G.egirth ∧ G.orientableGenus ≤ g ∧
      ¬ G.HasCycleDoubleCover

/-- Definitional unfolding of `SimpleGraph.HasOrientableMinCDCGirthReduction`. -/
theorem hasOrientableMinCDCGirthReduction_def (k g : ℕ) :
    HasOrientableMinCDCGirthReduction k g =
      ((∃ (n : ℕ) (G : SimpleGraph (Fin n)),
          G.IsEdgeConnected 2 ∧ G.orientableGenus ≤ g ∧ ¬ G.HasCycleDoubleCover) →
        ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsVertexConnected 3 ∧
          (∀ v, (G.neighborSet v).ncard = 3) ∧ (k : ℕ∞) ≤ G.egirth ∧ G.orientableGenus ≤ g ∧
          ¬ G.HasCycleDoubleCover) := (rfl)

/-- Equivalence characterization of `SimpleGraph.HasOrientableMinCDCGirthReduction`. -/
@[simp, grind =]
theorem hasOrientableMinCDCGirthReduction_iff (k g : ℕ) :
    HasOrientableMinCDCGirthReduction k g ↔
      ((∃ (n : ℕ) (G : SimpleGraph (Fin n)),
          G.IsEdgeConnected 2 ∧ G.orientableGenus ≤ g ∧ ¬ G.HasCycleDoubleCover) →
        ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsVertexConnected 3 ∧
          (∀ v, (G.neighborSet v).ncard = 3) ∧ (k : ℕ∞) ≤ G.egirth ∧ G.orientableGenus ≤ g ∧
          ¬ G.HasCycleDoubleCover) := Iff.rfl

/-- Genus-preserving nonorientable minimum-counterexample girth-`k` reduction property at genus `g`:
if there exists a finite `2`-edge-connected simple graph of nonorientable genus at most `g` without
a cycle double cover, then there exists a finite `3`-vertex-connected cubic simple graph of
extended girth at least `k` and nonorientable genus at most `g` without a cycle double cover. -/
def HasNonorientableMinCDCGirthReduction (k g : ℕ) : Prop :=
  (∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.IsEdgeConnected 2 ∧ G.nonorientableGenus ≤ g ∧ ¬ G.HasCycleDoubleCover) →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsVertexConnected 3 ∧
      (∀ v, (G.neighborSet v).ncard = 3) ∧ (k : ℕ∞) ≤ G.egirth ∧ G.nonorientableGenus ≤ g ∧
      ¬ G.HasCycleDoubleCover

/-- Definitional unfolding of `SimpleGraph.HasNonorientableMinCDCGirthReduction`. -/
theorem hasNonorientableMinCDCGirthReduction_def (k g : ℕ) :
    HasNonorientableMinCDCGirthReduction k g =
      ((∃ (n : ℕ) (G : SimpleGraph (Fin n)),
          G.IsEdgeConnected 2 ∧ G.nonorientableGenus ≤ g ∧ ¬ G.HasCycleDoubleCover) →
        ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsVertexConnected 3 ∧
          (∀ v, (G.neighborSet v).ncard = 3) ∧ (k : ℕ∞) ≤ G.egirth ∧ G.nonorientableGenus ≤ g ∧
          ¬ G.HasCycleDoubleCover) := (rfl)

/-- Equivalence characterization of `SimpleGraph.HasNonorientableMinCDCGirthReduction`. -/
@[simp, grind =]
theorem hasNonorientableMinCDCGirthReduction_iff (k g : ℕ) :
    HasNonorientableMinCDCGirthReduction k g ↔
      ((∃ (n : ℕ) (G : SimpleGraph (Fin n)),
          G.IsEdgeConnected 2 ∧ G.nonorientableGenus ≤ g ∧ ¬ G.HasCycleDoubleCover) →
        ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsVertexConnected 3 ∧
          (∀ v, (G.neighborSet v).ncard = 3) ∧ (k : ℕ∞) ≤ G.egirth ∧ G.nonorientableGenus ≤ g ∧
          ¬ G.HasCycleDoubleCover) := Iff.rfl

/-- `CycleDoubleCoverConjecture` implies `HasOrientableMinCDCGirthReduction k g` for all `k, g`. -/
theorem hasOrientableMinCDCGirthReduction_of_cdc (h : CycleDoubleCoverConjecture) (k g : ℕ) :
    HasOrientableMinCDCGirthReduction k g := by
  rintro ⟨n, G, h2e, _, hno⟩
  exact (hno (h G h2e)).elim

/-- `CycleDoubleCoverConjecture` implies `HasNonorientableMinCDCGirthReduction k g` for all
`k, g`. -/
theorem hasNonorientableMinCDCGirthReduction_of_cdc (h : CycleDoubleCoverConjecture) (k g : ℕ) :
    HasNonorientableMinCDCGirthReduction k g := by
  rintro ⟨n, G, h2e, _, hno⟩
  exact (hno (h G h2e)).elim

/-- Unconditional base case under standard Lean axioms: `HasNonorientableMinCDCGirthReduction k 0`
holds for every
`k : ℕ`, since every closed non-orientable surface embedding has genus at least `1`. -/
theorem hasNonorientableMinCDCGirthReduction_zero (k : ℕ) :
    HasNonorientableMinCDCGirthReduction k 0 := by
  rintro ⟨n, G, _, hgen, _⟩
  obtain ⟨Φ, hno, hle⟩ := (G.hasNonorientableEmbedding_iff 0).mp
    ((G.nonorientableGenus_le_iff 0).mp hgen)
  have h1 := TauCeti.SurfaceModel.one_le_genus_of_not_isOrientable Φ.toSurfaceModel_isClosed
    (by rwa [← Φ.isOrientable_iff])
  rw [← Φ.genus_def] at h1
  omega

/-- Monotonicity in the girth parameter `k`: `HasOrientableMinCDCGirthReduction k₂ g` implies
`HasOrientableMinCDCGirthReduction k₁ g` for `k₁ ≤ k₂`. -/
theorem HasOrientableMinCDCGirthReduction.mono_left {k₁ k₂ g : ℕ} (hk : k₁ ≤ k₂)
    (h : HasOrientableMinCDCGirthReduction k₂ g) : HasOrientableMinCDCGirthReduction k₁ g := by
  intro hex
  obtain ⟨n, G, h3, hdeg, hgirth, hgen, hno⟩ := h hex
  exact ⟨n, G, h3, hdeg, le_trans (Nat.cast_le.mpr hk) hgirth, hgen, hno⟩

/-- Monotonicity in the girth parameter `k`: `HasNonorientableMinCDCGirthReduction k₂ g` implies
`HasNonorientableMinCDCGirthReduction k₁ g` for `k₁ ≤ k₂`. -/
theorem HasNonorientableMinCDCGirthReduction.mono_left {k₁ k₂ g : ℕ} (hk : k₁ ≤ k₂)
    (h : HasNonorientableMinCDCGirthReduction k₂ g) :
    HasNonorientableMinCDCGirthReduction k₁ g := by
  intro hex
  obtain ⟨n, G, h3, hdeg, hgirth, hgen, hno⟩ := h hex
  exact ⟨n, G, h3, hdeg, le_trans (Nat.cast_le.mpr hk) hgirth, hgen, hno⟩

end MinCDCGirthReduction

end SimpleGraph
