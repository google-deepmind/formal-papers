/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Tactic.TypeStar

/-!
# Deleting a branch and restricting the appearance

Let `φ` be an isomorphism from the line graph of `H` to `G` restricted to `K`, where `H` is a
bipartite subdivision of a 3-connected graph `J`. Each edge of `H` is labelled by a vertex of `G`.
The rung of a track of `H` is the set of labels of its edges, and `N_v` is the clique of labels of
edges at `v`. Rung replacement removes a branch `q` of `H`, from `b₁` to `b₂`, and puts in its place
a new track whose edges are labelled by the vertices of a new path `R'`. This file does the first
half: it deletes the interior vertices and the edges of `q`. The graph `resGraph H q` keeps the
other vertices and edges. The isomorphism `φ` restricts to an isomorphism from the line graph of
`resGraph H q` to `G` restricted to `K` minus the rung of `q`, and every kept edge keeps its label.

## Main definitions

* `resVerts`: the vertices kept
* `resGraph`: the graph with the branch deleted
* `resEmb`: the map from all old vertices
* `rungSet`: the rung of a track

## Main results

* `exists_resIso`: the restricted isomorphism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V W : Type*}

/-- The vertices of `H` that survive the deletion of the branch `q`: everything except the
internal vertices of `q`. -/
@[expose, reducible] def resVerts (q : List W) : Type _ := {w : W // w ∉ interior q}

/-- `H` with the branch `q` removed: the internal vertices of `q` are gone, and so are the
edges of `q`. -/
@[expose] def resGraph (H : SimpleGraph W) (q : List W) : SimpleGraph (resVerts q) where
  Adj x y := H.Adj x.val y.val ∧ s(x.val, y.val) ∉ trackEdges q
  symm := by
    refine ⟨?_⟩
    rintro x y ⟨h1, h2⟩
    exact ⟨h1.symm, by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun x h => H.irrefl h.1⟩

/-- Two kept vertices are adjacent in `resGraph H q` exactly when they are adjacent in `H` and their
edge is not an edge of `q`. -/
@[simp] theorem resGraph_adj {H : SimpleGraph W} {q : List W} (x y : resVerts q) :
    (resGraph H q).Adj x y ↔ H.Adj x.val y.val ∧ s(x.val, y.val) ∉ trackEdges q := Iff.rfl

open Classical in
/-- A map from all vertices of `H` to the kept vertices. It is the identity off the interior of `q`
and sends the interior vertices of `q` to the fixed kept vertex `b`, so that it is a total function.
-/
noncomputable def resEmb (q : List W) (b : W) (hb : b ∉ interior q) (w : W) :
    resVerts q :=
  if h : w ∉ interior q then ⟨w, h⟩ else ⟨b, hb⟩

/-- On a vertex outside the interior of `q`, the map `resEmb` is the identity. -/
theorem resEmb_of_notMem (q : List W) (b : W) (hb : b ∉ interior q) {w : W}
    (hw : w ∉ interior q) : resEmb q b hb w = ⟨w, hw⟩ := by
  classical
  exact dite_eq_left hw

/-- The set of vertices of `G` that label the edges of the track `q` under `φ`. This is the rung of
`q`. -/
@[expose] def rungSet (G : SimpleGraph V) (H : SimpleGraph W) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (q : List W) : Set V :=
  {x : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges q ∧ x = (↑(φ ⟨e, he⟩) : V)}

/-! ### `Sym2` bookkeeping for the subtype `W₀` -/

private theorem sym2_val_injective (q : List W) :
    Function.Injective (Sym2.map (Subtype.val : resVerts q → W)) :=
  Sym2.map.injective Subtype.val_injective

/-- An edge of `H` all of whose ends survive the deletion comes from an edge of the residual
vertex type. -/
theorem exists_sym2_lift {q : List W} (e : Sym2 W)
    (h : ∀ w ∈ e, w ∉ interior q) :
    ∃ f : Sym2 (resVerts q), Sym2.map Subtype.val f = e := by
  induction e using Sym2.ind with
  | _ x y =>
    exact ⟨s(⟨x, h x (by simp)⟩, ⟨y, h y (by simp)⟩), rfl⟩

/-- An edge of the kept vertices lies in `resGraph H q` exactly when its image is an edge of `H`
that is not an edge of `q`. -/
theorem mem_resGraph_edgeSet {H : SimpleGraph W} {q : List W} (f : Sym2 (resVerts q)) :
    f ∈ (resGraph H q).edgeSet ↔
      Sym2.map Subtype.val f ∈ H.edgeSet ∧ Sym2.map Subtype.val f ∉ trackEdges q := by
  induction f using Sym2.ind with
  | _ x y => exact Iff.rfl

/-! ### The residual appearance -/

variable (G : SimpleGraph V) (H : SimpleGraph W) (K : Set V)
  (φ : H.lineGraph ≃g G.induce K) (q : List W)

/-- The vertex of `G` labelling a retained edge is the vertex it already had. -/
theorem resLabel_mem {f : Sym2 (resVerts q)} (hf : f ∈ (resGraph H q).edgeSet) :
    (↑(φ ⟨Sym2.map Subtype.val f, ((mem_resGraph_edgeSet f).mp hf).1⟩) : V)
      ∈ K \ rungSet G H K φ q := by
  refine ⟨(φ ⟨Sym2.map Subtype.val f, ((mem_resGraph_edgeSet f).mp hf).1⟩).property, ?_⟩
  rintro ⟨e, he, heq, hval⟩
  have : (⟨e, he⟩ : H.edgeSet) =
      ⟨Sym2.map Subtype.val f, ((mem_resGraph_edgeSet f).mp hf).1⟩ := by
    apply (EquivLike.injective φ)
    exact Subtype.ext hval.symm
  have h2 : e = Sym2.map Subtype.val f := congrArg Subtype.val this
  exact ((mem_resGraph_edgeSet f).mp hf).2 (h2 ▸ heq)

/-- **Deleting the branch keeps an appearance.**  The old isomorphism restricts to the
residual graph, and every retained edge keeps its label. -/
theorem exists_resIso
    (hclosed : ∀ e ∈ H.edgeSet, e ∉ trackEdges q → ∀ w ∈ e, w ∉ interior q) :
    ∃ φ₀ : (resGraph H q).lineGraph ≃g G.induce (K \ rungSet G H K φ q),
      ∀ (f : Sym2 (resVerts q)) (hf : f ∈ (resGraph H q).edgeSet),
        (↑(φ₀ ⟨f, hf⟩) : V)
          = (↑(φ ⟨Sym2.map Subtype.val f, ((mem_resGraph_edgeSet f).mp hf).1⟩) : V) := by
  classical
  set K₀ : Set V := K \ rungSet G H K φ q with hK₀
  -- the labelling map
  let F : (resGraph H q).edgeSet → ↥K₀ := fun f =>
    ⟨(↑(φ ⟨Sym2.map Subtype.val f.val, ((mem_resGraph_edgeSet f.val).mp f.property).1⟩) : V),
      resLabel_mem G H K φ q f.property⟩
  have hFinj : Function.Injective F := by
    intro a b hab
    have hab0 : ((F a : ↥K₀) : V) = ((F b : ↥K₀) : V) := congrArg Subtype.val hab
    have hab' : (↑(φ ⟨Sym2.map Subtype.val a.val, ((mem_resGraph_edgeSet a.val).mp
        a.property).1⟩) : V)
        = (↑(φ ⟨Sym2.map Subtype.val b.val, ((mem_resGraph_edgeSet b.val).mp b.property).1⟩) :
            V) := hab0
    have h1 : (⟨Sym2.map Subtype.val a.val, ((mem_resGraph_edgeSet a.val).mp a.property).1⟩ :
        H.edgeSet)
        = ⟨Sym2.map Subtype.val b.val, ((mem_resGraph_edgeSet b.val).mp b.property).1⟩ :=
      (EquivLike.injective φ) (Subtype.ext hab')
    exact Subtype.ext (sym2_val_injective q (Subtype.ext_iff.mp h1))
  have hFsurj : Function.Surjective F := by
    rintro ⟨x, hx⟩
    obtain ⟨hxK, hxr⟩ := hx
    set e : H.edgeSet := φ.symm ⟨x, hxK⟩ with he
    have hφe : (↑(φ e) : V) = x := by rw [he, RelIso.apply_symm_apply]
    have henot : (e : Sym2 W) ∉ trackEdges q := by
      intro hcon
      exact hxr ⟨(e : Sym2 W), e.property, hcon, hφe.symm⟩
    obtain ⟨f, hfval⟩ := exists_sym2_lift (q := q) (e : Sym2 W) (hclosed _ e.property henot)
    have hfe : f ∈ (resGraph H q).edgeSet := by
      rw [mem_resGraph_edgeSet, hfval]
      exact ⟨e.property, henot⟩
    refine ⟨⟨f, hfe⟩, ?_⟩
    apply Subtype.ext
    -- unfold the goal: the steps below need this form
    change (↑(φ ⟨Sym2.map Subtype.val f, _⟩) : V) = x
    rw [show (⟨Sym2.map Subtype.val f, ((mem_resGraph_edgeSet f).mp hfe).1⟩ : H.edgeSet)
      = e from Subtype.ext hfval]
    exact hφe
  let eqv : (resGraph H q).edgeSet ≃ ↥K₀ := Equiv.ofBijective F ⟨hFinj, hFsurj⟩
  refine ⟨⟨eqv, ?_⟩, fun f hf => rfl⟩
  intro a b
  -- unfold the goal: the steps below need this form
  change (G.induce K₀).Adj (F a) (F b) ↔ (resGraph H q).lineGraph.Adj a b
  have hstep : (G.induce K₀).Adj (F a) (F b) ↔
      H.lineGraph.Adj ⟨Sym2.map Subtype.val a.val, ((mem_resGraph_edgeSet a.val).mp a.property).1⟩
        ⟨Sym2.map Subtype.val b.val, ((mem_resGraph_edgeSet b.val).mp b.property).1⟩ := by
    rw [← φ.map_rel_iff]
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
    rfl
  rw [hstep, SimpleGraph.lineGraph_adj_iff_exists, SimpleGraph.lineGraph_adj_iff_exists]
  constructor
  · rintro ⟨hne, v, hv1, hv2⟩
    obtain ⟨v1, hv1', rfl⟩ := Sym2.mem_map.mp hv1
    obtain ⟨v2, hv2', hv2eq⟩ := Sym2.mem_map.mp hv2
    have hvv : v2 = v1 := Subtype.val_injective hv2eq
    rw [hvv] at hv2'
    exact ⟨fun h => hne (Subtype.ext (by rw [h])), v1, hv1', hv2'⟩
  · rintro ⟨hne, v, hv1, hv2⟩
    refine ⟨fun h => hne (Subtype.ext (sym2_val_injective q (congrArg Subtype.val h))), ?_⟩
    exact ⟨v.val, Sym2.mem_map.mpr ⟨v, hv1, rfl⟩, Sym2.mem_map.mpr ⟨v, hv2, rfl⟩⟩

end PaperLib.PerfectGraph
