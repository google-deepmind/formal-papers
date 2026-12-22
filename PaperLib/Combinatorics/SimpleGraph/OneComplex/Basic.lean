/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.UnitInterval

/-!
# Topological 1-Complex of a Simple Graph: Construction and Point-Set Structure

This module constructs the topological 1-complex `SimpleGraph.OneComplex G` of an arbitrary
simple graph `G : SimpleGraph V` without requiring any topology on the vertex type `V`.

By taking the quotient of `WithTopology V ⊥ ⊕ Σ _ : G.edgeSet, unitInterval` identifying the
endpoints `0` and `1` of each edge copy of `[0, 1]` with the source and target vertices assigned
by an edge orientation `orient : G.EdgeOrientation`, the quotient space inherits its weak
topology automatically from the discrete topology on `WithTopology V ⊥` and the disjoint-union
topology on `G.EdgeIntervals`.

## Main declarations

- `SimpleGraph.EdgeOrientation`, `SimpleGraph.defaultOrientation`, `SimpleGraph.orientAt`,
  `SimpleGraph.orientAt_src_of_mem`: edge orientations assigning source and target vertices to
  each undirected edge of `G`.
- `SimpleGraph.EdgeIntervals`, `SimpleGraph.OneComplexRel`, `SimpleGraph.oneComplexSetoid`,
  `SimpleGraph.OneComplexWith`, `SimpleGraph.OneComplex`, `SimpleGraph.EdgeIntervalsRel`,
  `SimpleGraph.edgeIntervalsSetoid`: disjoint union of edge intervals, endpoint identification
  relations, and the quotient 1-complex.
- `SimpleGraph.vertexMapWith`, `SimpleGraph.edgeMapWith`, `SimpleGraph.vertexMap`,
  `SimpleGraph.edgeMap`, `SimpleGraph.descendWith`, `SimpleGraph.descend`: canonical vertex and
  edge maps and universal descent out of the 1-complex.
- `SimpleGraph.oneComplexOrientHomeomorph`, `SimpleGraph.oneComplexWithQuotientHomeomorph`,
  `SimpleGraph.oneComplexQuotientHomeomorph`, `SimpleGraph.Connected.oneComplexQuotientHomeomorph`:
  orientation independence and the quotient representation from `G.EdgeIntervals` when `G` has
  no isolated vertices.
- `SimpleGraph.topologicalEdge`, `SimpleGraph.innerEdge`, `SimpleGraph.innerEdges`,
  `SimpleGraph.innerEdgeSet`, `SimpleGraph.oneComplexEquiv`,
  `SimpleGraph.disjoint_range_vertexMap_innerEdgeSet`,
  `SimpleGraph.range_vertexMap_union_innerEdgeSet`, `SimpleGraph.disjoint_innerEdge`,
  `SimpleGraph.injective_vertexMap`, `SimpleGraph.injective_edgeMap`: point-set decomposition
  $G = V \sqcup \mathring{E}$ into vertices and pairwise disjoint inner edges.
- `SimpleGraph.incidentEdges`, `SimpleGraph.incidentEdgesEquivNeighborSet`,
  `SimpleGraph.exists_free_ultrafilter_incidentEdges_mem`, `SimpleGraph.edgeMapFrom`,
  `SimpleGraph.vertexStar`, `SimpleGraph.halfOpenStar`, `SimpleGraph.subcomplex`,
  `SimpleGraph.walkSubcomplex`: incident edges, open and half-open vertex stars, induced
  subcomplexes, and walk subcomplexes.

## References

* Anqi Dong, Amirhossein Taghvaei, Tryphon T. Georgiou, *Lasso formulation of the shortest path
  problem*, arXiv:2005.09152 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

noncomputable section

universe u

section EdgeOrientation

variable {V : Type u}

/-- An orientation of the edges of a simple graph `G`, assigning to each edge `e ∈ G.edgeSet` a
source vertex `src e` and a target vertex `dst e` whose unordered pair is `e`. -/
@[ext]
structure EdgeOrientation (G : SimpleGraph V) where
  /-- The source endpoint of an edge (corresponding to `0 ∈ unitInterval`). -/
  src : G.edgeSet → V
  /-- The target endpoint of an edge (corresponding to `1 ∈ unitInterval`). -/
  dst : G.edgeSet → V
  /-- The unordered pair of `src e` and `dst e` recovers the underlying edge `e`. -/
  mk_eq : ∀ e : G.edgeSet, s(src e, dst e) = e.val

namespace EdgeOrientation

variable {G : SimpleGraph V} (orient : G.EdgeOrientation)

/-- The source and target of any edge are adjacent in `G`. -/
theorem adj_src_dst (e : G.edgeSet) : G.Adj (orient.src e) (orient.dst e) := by
  rw [← G.mem_edgeSet, orient.mk_eq]; exact e.property

/-- The source and target of any edge are distinct. -/
theorem src_ne_dst (e : G.edgeSet) : orient.src e ≠ orient.dst e := (orient.adj_src_dst e).ne

@[simp] theorem src_mem (e : G.edgeSet) : orient.src e ∈ e.val := by
  rw [← orient.mk_eq e]; exact Sym2.mem_mk_left _ _

@[simp] theorem dst_mem (e : G.edgeSet) : orient.dst e ∈ e.val := by
  rw [← orient.mk_eq e]; exact Sym2.mem_mk_right _ _

theorem mem_iff {e : G.edgeSet} {v : V} : v ∈ e.val ↔ v = orient.src e ∨ v = orient.dst e := by
  rw [← orient.mk_eq e, Sym2.mem_iff]

theorem dst_eq_of_src_eq {orient₁ orient₂ : G.EdgeOrientation} {e : G.edgeSet}
    (h : orient₁.src e = orient₂.src e) : orient₁.dst e = orient₂.dst e := by
  have hmk : s(orient₁.src e, orient₁.dst e) = s(orient₂.src e, orient₂.dst e) :=
    (orient₁.mk_eq e).trans (orient₂.mk_eq e).symm
  rw [h, Sym2.eq_iff] at hmk
  exact hmk.elim And.right fun ⟨h₁, _⟩ ↦ absurd h₁ (orient₂.src_ne_dst e)

theorem src_eq_dst_of_src_ne {orient₁ orient₂ : G.EdgeOrientation} {e : G.edgeSet}
    (h : orient₁.src e ≠ orient₂.src e) : orient₁.src e = orient₂.dst e :=
  (orient₂.mem_iff.mp (orient₁.src_mem e)).resolve_left h

theorem dst_eq_src_of_src_ne {orient₁ orient₂ : G.EdgeOrientation} {e : G.edgeSet}
    (h : orient₁.src e ≠ orient₂.src e) : orient₁.dst e = orient₂.src e :=
  (src_eq_dst_of_src_ne (Ne.symm h)).symm

/-- Reversing every edge of an orientation swaps its source and target maps. -/
def reverse : G.EdgeOrientation where
  src := orient.dst
  dst := orient.src
  mk_eq e := by rw [Sym2.eq_swap, orient.mk_eq]

@[simp] theorem reverse_src (e : G.edgeSet) : orient.reverse.src e = orient.dst e := rfl

@[simp] theorem reverse_dst (e : G.edgeSet) : orient.reverse.dst e = orient.src e := rfl

@[simp] theorem reverse_reverse : orient.reverse.reverse = orient := rfl

end EdgeOrientation

/-- A canonical orientation of `G` obtained from the quotient representatives of `Sym2 V`. -/
def defaultOrientation (G : SimpleGraph V) : G.EdgeOrientation where
  src e := e.val.out.1
  dst e := e.val.out.2
  mk_eq e := Sym2.mk_fst_out_snd_out e.val

/-- An orientation of `G` directing every edge incident with `v` away from `v` (`src e = v`
whenever `v ∈ e.1`), agreeing with `G.defaultOrientation` on all other edges. -/
def orientAt (G : SimpleGraph V) (v : V) : G.EdgeOrientation where
  src e := by classical exact if v ∈ e.val then v else G.defaultOrientation.src e
  dst e :=
    by classical exact if hv : v ∈ e.val then Sym2.Mem.other hv else G.defaultOrientation.dst e
  mk_eq e := by
    classical
    by_cases hv : v ∈ e.val
    · simp only [hv, ↓reduceDIte, ↓reduceIte, Sym2.other_spec]
    · simp only [hv, ↓reduceDIte, ↓reduceIte, G.defaultOrientation.mk_eq]

@[simp] theorem orientAt_src_of_mem {G : SimpleGraph V} {v : V} {e : G.edgeSet} (hv : v ∈ e.val) :
    (G.orientAt v).src e = v := by classical simp [orientAt, hv]

@[simp] theorem orientAt_src_eq_iff {G : SimpleGraph V} {v : V} {e : G.edgeSet} :
    (G.orientAt v).src e = v ↔ v ∈ e.val :=
  ⟨fun h ↦ h ▸ (G.orientAt v).src_mem e, orientAt_src_of_mem⟩

theorem orientAt_dst_of_mem {G : SimpleGraph V} {v : V} {e : G.edgeSet} (hv : v ∈ e.val) :
    (G.orientAt v).dst e = Sym2.Mem.other hv := by classical simp [orientAt, hv]

end EdgeOrientation

/-! ### 1. Disjoint Union of Edge Intervals and Quotient Construction -/

section QuotientConstruction

variable {V : Type u} (G : SimpleGraph V)

/-- The disjoint union `Σ _ : G.edgeSet, unitInterval` of unit intervals indexed by the edges of
`G`, automatically carrying Mathlib's disjoint-union topology `instTopologicalSpaceSigma`. -/
abbrev EdgeIntervals : Type u := Σ _ : G.edgeSet, unitInterval

/-- Predicate stating that `x` in `WithTopology V ⊥ ⊕ G.EdgeIntervals` represents vertex `v`
under orientation `orient`. -/
def IsVertexRep (orient : G.EdgeOrientation)
    (x : WithTopology V ⊥ ⊕ G.EdgeIntervals) (v : V) : Prop :=
  x = Sum.inl (WithTopology.toTopology ⊥ v) ∨
    ∃ e : G.edgeSet,
      (x = Sum.inr ⟨e, 0⟩ ∧ orient.src e = v) ∨ (x = Sum.inr ⟨e, 1⟩ ∧ orient.dst e = v)

theorem isVertexRep_def (orient : G.EdgeOrientation)
    (x : WithTopology V ⊥ ⊕ G.EdgeIntervals) (v : V) :
    G.IsVertexRep orient x v ↔
      x = Sum.inl (WithTopology.toTopology ⊥ v) ∨
        ∃ e : G.edgeSet,
          (x = Sum.inr ⟨e, 0⟩ ∧ orient.src e = v) ∨ (x = Sum.inr ⟨e, 1⟩ ∧ orient.dst e = v) :=
  Iff.rfl

@[simp] theorem isVertexRep_inl (orient : G.EdgeOrientation) (u v : V) :
    G.IsVertexRep orient (Sum.inl (WithTopology.toTopology ⊥ u)) v ↔ u = v := by
  simp [IsVertexRep]

@[simp] theorem isVertexRep_inr (orient : G.EdgeOrientation)
    (e : G.edgeSet) (t : unitInterval) (v : V) :
    G.IsVertexRep orient (Sum.inr ⟨e, t⟩) v ↔
      (t = 0 ∧ orient.src e = v) ∨ (t = 1 ∧ orient.dst e = v) := by
  simp only [IsVertexRep, reduceCtorEq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, false_or]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨⟨rfl, rfl⟩, rfl⟩ ↦ Or.inl ⟨rfl, rfl⟩)
    (fun ⟨⟨rfl, rfl⟩, rfl⟩ ↦ Or.inr ⟨rfl, rfl⟩),
    fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ ⟨e, Or.inl ⟨⟨rfl, rfl⟩, rfl⟩⟩)
      (fun ⟨rfl, rfl⟩ ↦ ⟨e, Or.inr ⟨⟨rfl, rfl⟩, rfl⟩⟩)⟩

theorem IsVertexRep.unique {orient : G.EdgeOrientation} {x : WithTopology V ⊥ ⊕ G.EdgeIntervals}
    {v₁ v₂ : V} (h₁ : G.IsVertexRep orient x v₁) (h₂ : G.IsVertexRep orient x v₂) : v₁ = v₂ := by
  rcases x with ⟨u⟩ | ⟨e, t⟩
  · rw [G.isVertexRep_inl] at h₁ h₂; exact h₁.symm.trans h₂
  · rw [G.isVertexRep_inr] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h0, rfl⟩ | ⟨h1, rfl⟩
    · rfl
    · exact absurd h1 zero_ne_one
    · exact absurd h0 one_ne_zero
    · rfl

/-- The equivalence relation on `WithTopology V ⊥ ⊕ G.EdgeIntervals` identifying each edge
endpoint `0` (resp. `1`) with `orient.src e` (resp. `orient.dst e`). -/
def OneComplexRel (orient : G.EdgeOrientation)
    (x y : WithTopology V ⊥ ⊕ G.EdgeIntervals) : Prop :=
  x = y ∨ ∃ v : V, G.IsVertexRep orient x v ∧ G.IsVertexRep orient y v

theorem oneComplexRel_def (orient : G.EdgeOrientation)
    (x y : WithTopology V ⊥ ⊕ G.EdgeIntervals) :
    G.OneComplexRel orient x y ↔
      x = y ∨ ∃ v : V, G.IsVertexRep orient x v ∧ G.IsVertexRep orient y v := Iff.rfl

theorem equivalence_oneComplexRel (orient : G.EdgeOrientation) :
    Equivalence (G.OneComplexRel orient) where
  refl _ := Or.inl rfl
  symm := fun {_ _} h ↦ h.elim (fun h ↦ Or.inl h.symm) fun ⟨v, hx, hy⟩ ↦ Or.inr ⟨v, hy, hx⟩
  trans := by
    rintro x y z (rfl | ⟨v₁, hx, hy₁⟩) (rfl | ⟨v₂, hy₂, hz⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨v₂, hy₂, hz⟩
    · exact Or.inr ⟨v₁, hx, hy₁⟩
    · exact Or.inr ⟨v₁, hx, hy₁.unique G hy₂ ▸ hz⟩

/-- The setoid defining the 1-complex of `G` with respect to orientation `orient`. -/
def oneComplexSetoid (orient : G.EdgeOrientation) :
    Setoid (WithTopology V ⊥ ⊕ G.EdgeIntervals) :=
  ⟨G.OneComplexRel orient, G.equivalence_oneComplexRel orient⟩

/-- The topological 1-complex of `G` constructed using edge orientation `orient`, carrying the
quotient topology induced from `WithTopology V ⊥ ⊕ G.EdgeIntervals`. -/
def OneComplexWith (orient : G.EdgeOrientation) : Type u :=
  Quotient (G.oneComplexSetoid orient)

/-- The quotient topology on `G.OneComplexWith orient`. -/
instance instTopologicalSpaceOneComplexWith (orient : G.EdgeOrientation) :
    TopologicalSpace (G.OneComplexWith orient) :=
  inferInstanceAs (TopologicalSpace (Quotient (G.oneComplexSetoid orient)))

/-- The canonical topological 1-complex of `G`, defined using `G.defaultOrientation`. -/
abbrev OneComplex : Type u := G.OneComplexWith G.defaultOrientation

/-- The endpoint-identification equivalence relation restricted to `G.EdgeIntervals`. -/
def EdgeIntervalsRel (orient : G.EdgeOrientation) (x y : G.EdgeIntervals) : Prop :=
  G.OneComplexRel orient (Sum.inr x) (Sum.inr y)

theorem edgeIntervalsRel_def (orient : G.EdgeOrientation) (x y : G.EdgeIntervals) :
    G.EdgeIntervalsRel orient x y ↔ G.OneComplexRel orient (Sum.inr x) (Sum.inr y) := Iff.rfl

/-- The setoid on `G.EdgeIntervals` identifying endpoints corresponding to the same vertex. -/
def edgeIntervalsSetoid (orient : G.EdgeOrientation) : Setoid G.EdgeIntervals :=
  Setoid.comap Sum.inr (G.oneComplexSetoid orient)

theorem edgeIntervalsSetoid_r_iff (orient : G.EdgeOrientation) (x y : G.EdgeIntervals) :
    (G.edgeIntervalsSetoid orient).r x y ↔ G.EdgeIntervalsRel orient x y := Iff.rfl

end QuotientConstruction

/-! ### 2. Canonical Maps and Universal Descent -/

section CanonicalMaps

variable {V : Type u} (G : SimpleGraph V)

/-- The canonical quotient projection onto `G.OneComplexWith orient`. -/
def mkWith (orient : G.EdgeOrientation) :
    WithTopology V ⊥ ⊕ G.EdgeIntervals → G.OneComplexWith orient :=
  Quotient.mk (G.oneComplexSetoid orient)

theorem isQuotientMap_mkWith (orient : G.EdgeOrientation) :
    Topology.IsQuotientMap (G.mkWith orient) := isQuotientMap_quotient_mk'

@[continuity, fun_prop]
theorem continuous_mkWith (orient : G.EdgeOrientation) : Continuous (G.mkWith orient) :=
  (G.isQuotientMap_mkWith orient).continuous

theorem surjective_mkWith (orient : G.EdgeOrientation) : Function.Surjective (G.mkWith orient) :=
  (G.isQuotientMap_mkWith orient).surjective

theorem mkWith_eq_iff (orient : G.EdgeOrientation)
    {x y : WithTopology V ⊥ ⊕ G.EdgeIntervals} :
    G.mkWith orient x = G.mkWith orient y ↔ G.OneComplexRel orient x y :=
  Quotient.eq (r := G.oneComplexSetoid orient)

/-- The canonical inclusion of vertices `V → G.OneComplexWith orient`. -/
def vertexMapWith (orient : G.EdgeOrientation) (v : V) : G.OneComplexWith orient :=
  G.mkWith orient (Sum.inl (WithTopology.toTopology ⊥ v))

/-- The canonical edge parametrization `unitInterval → G.OneComplexWith orient` for `e`. -/
def edgeMapWith (orient : G.EdgeOrientation) (e : G.edgeSet) (t : unitInterval) :
    G.OneComplexWith orient :=
  G.mkWith orient (Sum.inr ⟨e, t⟩)

theorem vertexMapWith_def (orient : G.EdgeOrientation) (v : V) :
    G.vertexMapWith orient v = G.mkWith orient (Sum.inl (WithTopology.toTopology ⊥ v)) := rfl

theorem edgeMapWith_def (orient : G.EdgeOrientation) (e : G.edgeSet) (t : unitInterval) :
    G.edgeMapWith orient e t = G.mkWith orient (Sum.inr ⟨e, t⟩) := rfl

@[simp] theorem edgeMapWith_zero (orient : G.EdgeOrientation) (e : G.edgeSet) :
    G.edgeMapWith orient e 0 = G.vertexMapWith orient (orient.src e) :=
  (G.mkWith_eq_iff orient).mpr <| Or.inr
    ⟨orient.src e, (G.isVertexRep_inr orient e 0 _).2 (Or.inl ⟨rfl, rfl⟩),
      (G.isVertexRep_inl orient _ _).2 rfl⟩

@[simp] theorem edgeMapWith_one (orient : G.EdgeOrientation) (e : G.edgeSet) :
    G.edgeMapWith orient e 1 = G.vertexMapWith orient (orient.dst e) :=
  (G.mkWith_eq_iff orient).mpr <| Or.inr
    ⟨orient.dst e, (G.isVertexRep_inr orient e 1 _).2 (Or.inr ⟨rfl, rfl⟩),
      (G.isVertexRep_inl orient _ _).2 rfl⟩

@[simp] theorem vertexMapWith_inj (orient : G.EdgeOrientation) {u v : V} :
    G.vertexMapWith orient u = G.vertexMapWith orient v ↔ u = v := by
  rw [vertexMapWith_def, vertexMapWith_def, mkWith_eq_iff, oneComplexRel_def]
  exact ⟨fun h ↦ h.elim (by simp) fun ⟨_, hu, hv⟩ ↦
    ((G.isVertexRep_inl orient u _).mp hu).trans ((G.isVertexRep_inl orient v _).mp hv).symm,
    fun h ↦ h ▸ Or.inl rfl⟩

theorem injective_vertexMapWith (orient : G.EdgeOrientation) :
    Function.Injective (G.vertexMapWith orient) := fun _ _ h ↦ (G.vertexMapWith_inj orient).mp h

@[simp] theorem edgeMapWith_eq_vertexMapWith_iff (orient : G.EdgeOrientation)
    {e : G.edgeSet} {t : unitInterval} {v : V} :
    G.edgeMapWith orient e t = G.vertexMapWith orient v ↔
      (t = 0 ∧ orient.src e = v) ∨ (t = 1 ∧ orient.dst e = v) := by
  rw [edgeMapWith_def, vertexMapWith_def, mkWith_eq_iff, oneComplexRel_def]
  constructor
  · rintro (h | ⟨_, he, hv⟩)
    · cases h
    · rw [G.isVertexRep_inl] at hv; rw [G.isVertexRep_inr] at he; simpa [hv] using he
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inr ⟨orient.src e, (G.isVertexRep_inr orient e 0 _).2 (Or.inl ⟨rfl, rfl⟩),
        (G.isVertexRep_inl orient _ _).2 rfl⟩
    · exact Or.inr ⟨orient.dst e, (G.isVertexRep_inr orient e 1 _).2 (Or.inr ⟨rfl, rfl⟩),
        (G.isVertexRep_inl orient _ _).2 rfl⟩

theorem edgeMapWith_eq_edgeMapWith_iff (orient : G.EdgeOrientation)
    {e₁ e₂ : G.edgeSet} {t₁ t₂ : unitInterval} :
    G.edgeMapWith orient e₁ t₁ = G.edgeMapWith orient e₂ t₂ ↔
      (e₁ = e₂ ∧ t₁ = t₂) ∨
        ∃ v : V,
          ((t₁ = 0 ∧ orient.src e₁ = v) ∨ (t₁ = 1 ∧ orient.dst e₁ = v)) ∧
          ((t₂ = 0 ∧ orient.src e₂ = v) ∨ (t₂ = 1 ∧ orient.dst e₂ = v)) := by
  rw [edgeMapWith_def, edgeMapWith_def, mkWith_eq_iff, oneComplexRel_def]
  simp [isVertexRep_inr]

theorem injective_edgeMapWith (orient : G.EdgeOrientation) (e : G.edgeSet) :
    Function.Injective (G.edgeMapWith orient e) := by
  intro t₁ t₂ h
  rcases (G.edgeMapWith_eq_edgeMapWith_iff orient).mp h with ⟨_, ht⟩ | ⟨_, h₁, h₂⟩
  · exact ht
  · rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
    · rfl
    · exact absurd h'.symm (orient.src_ne_dst e)
    · exact absurd h' (orient.src_ne_dst e)
    · rfl

@[continuity, fun_prop]
theorem continuous_edgeMapWith (orient : G.EdgeOrientation) (e : G.edgeSet) :
    Continuous (G.edgeMapWith orient e) :=
  (G.continuous_mkWith orient).comp (continuous_inr.comp continuous_sigmaMk)

/-- Every point of `G.OneComplexWith orient` is either a vertex or an interior edge point. -/
@[elab_as_elim]
theorem oneComplexWith_ind {orient : G.EdgeOrientation} {P : G.OneComplexWith orient → Prop}
    (hv : ∀ v : V, P (G.vertexMapWith orient v))
    (he : ∀ (e : G.edgeSet) (t : unitInterval), t ∈ Set.Ioo (0 : unitInterval) 1 →
      P (G.edgeMapWith orient e t)) (x : G.OneComplexWith orient) : P x := by
  rcases G.surjective_mkWith orient x with ⟨v | ⟨e, t⟩, rfl⟩
  · exact hv v.ofTopology
  · by_cases h0 : t = 0
    · subst h0; simpa only [← edgeMapWith_def, edgeMapWith_zero] using hv (orient.src e)
    · by_cases h1 : t = 1
      · subst h1; simpa only [← edgeMapWith_def, edgeMapWith_one] using hv (orient.dst e)
      · exact he e t ⟨unitInterval.pos_iff_ne_zero.mpr h0, unitInterval.lt_one_iff_ne_one.mpr h1⟩

/-- Universal descent out of `G.OneComplexWith orient`: a map on vertices and a compatible family
of maps on edge intervals descend uniquely to `G.OneComplexWith orient`. -/
def descendWith (orient : G.EdgeOrientation) {α : Type*}
    (fV : V → α) (fE : G.edgeSet → unitInterval → α)
    (h₀ : ∀ e : G.edgeSet, fE e 0 = fV (orient.src e))
    (h₁ : ∀ e : G.edgeSet, fE e 1 = fV (orient.dst e)) :
    G.OneComplexWith orient → α :=
  Quotient.lift
    (Sum.elim (fun v : WithTopology V ⊥ ↦ fV v.ofTopology) (fun p : G.EdgeIntervals ↦ fE p.1 p.2))
    (by
      have hrep : ∀ x v, G.IsVertexRep orient x v →
          Sum.elim (fun u : WithTopology V ⊥ ↦ fV u.ofTopology)
            (fun p : G.EdgeIntervals ↦ fE p.1 p.2) x = fV v := by
        rintro (⟨u⟩ | ⟨e, t⟩) v hx
        · rw [G.isVertexRep_inl] at hx; subst hx; rfl
        · rcases (G.isVertexRep_inr orient e t v).mp hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h₀ e
          · exact h₁ e
      rintro x y (rfl | ⟨v, hx, hy⟩)
      · rfl
      · exact (hrep x v hx).trans (hrep y v hy).symm)

@[simp] theorem descendWith_vertexMapWith (orient : G.EdgeOrientation) {α : Type*}
    (fV : V → α) (fE : G.edgeSet → unitInterval → α)
    (h₀ : ∀ e, fE e 0 = fV (orient.src e)) (h₁ : ∀ e, fE e 1 = fV (orient.dst e)) (v : V) :
    G.descendWith orient fV fE h₀ h₁ (G.vertexMapWith orient v) = fV v := rfl

@[simp] theorem descendWith_edgeMapWith (orient : G.EdgeOrientation) {α : Type*}
    (fV : V → α) (fE : G.edgeSet → unitInterval → α)
    (h₀ : ∀ e, fE e 0 = fV (orient.src e)) (h₁ : ∀ e, fE e 1 = fV (orient.dst e))
    (e : G.edgeSet) (t : unitInterval) :
    G.descendWith orient fV fE h₀ h₁ (G.edgeMapWith orient e t) = fE e t := rfl

theorem continuous_descendWith (orient : G.EdgeOrientation) {α : Type*} [TopologicalSpace α]
    (fV : V → α) (fE : G.edgeSet → unitInterval → α)
    (h₀ : ∀ e, fE e 0 = fV (orient.src e)) (h₁ : ∀ e, fE e 1 = fV (orient.dst e))
    (hfE : ∀ e : G.edgeSet, Continuous (fE e)) :
    Continuous (G.descendWith orient fV fE h₀ h₁) :=
  (G.isQuotientMap_mkWith orient).continuous_iff.mpr <|
    continuous_sum_dom.mpr ⟨continuous_of_discreteTopology, continuous_sigma hfE⟩

/-- The canonical inclusion of vertices `V → G.OneComplex`. -/
def vertexMap (v : V) : G.OneComplex := G.vertexMapWith G.defaultOrientation v

/-- The canonical edge parametrization `unitInterval → G.OneComplex` for an edge `e`. -/
def edgeMap (e : G.edgeSet) (t : unitInterval) : G.OneComplex :=
  G.edgeMapWith G.defaultOrientation e t

/-- Universal descent out of `G.OneComplex`. -/
def descend {α : Type*} (fV : V → α) (fE : G.edgeSet → unitInterval → α)
    (h₀ : ∀ e, fE e 0 = fV (G.defaultOrientation.src e))
    (h₁ : ∀ e, fE e 1 = fV (G.defaultOrientation.dst e)) : G.OneComplex → α :=
  G.descendWith G.defaultOrientation fV fE h₀ h₁

theorem vertexMap_def (v : V) : G.vertexMap v = G.vertexMapWith G.defaultOrientation v := rfl

theorem edgeMap_def (e : G.edgeSet) (t : unitInterval) :
    G.edgeMap e t = G.edgeMapWith G.defaultOrientation e t := rfl

@[simp] theorem edgeMap_zero (e : G.edgeSet) :
    G.edgeMap e 0 = G.vertexMap (G.defaultOrientation.src e) :=
  G.edgeMapWith_zero G.defaultOrientation e

@[simp] theorem edgeMap_one (e : G.edgeSet) :
    G.edgeMap e 1 = G.vertexMap (G.defaultOrientation.dst e) :=
  G.edgeMapWith_one G.defaultOrientation e

@[simp] theorem vertexMap_inj {u v : V} : G.vertexMap u = G.vertexMap v ↔ u = v :=
  G.vertexMapWith_inj G.defaultOrientation

/-- The vertex inclusion `G.vertexMap` is injective. -/
theorem injective_vertexMap : Function.Injective G.vertexMap :=
  G.injective_vertexMapWith G.defaultOrientation

/-- Each edge parametrization `G.edgeMap e` is injective. -/
theorem injective_edgeMap (e : G.edgeSet) : Function.Injective (G.edgeMap e) :=
  G.injective_edgeMapWith G.defaultOrientation e

@[continuity, fun_prop]
theorem continuous_edgeMap (e : G.edgeSet) : Continuous (G.edgeMap e) :=
  G.continuous_edgeMapWith G.defaultOrientation e

@[simp] theorem edgeMap_eq_vertexMap_iff {e : G.edgeSet} {t : unitInterval} {v : V} :
    G.edgeMap e t = G.vertexMap v ↔
      (t = 0 ∧ G.defaultOrientation.src e = v) ∨ (t = 1 ∧ G.defaultOrientation.dst e = v) :=
  G.edgeMapWith_eq_vertexMapWith_iff G.defaultOrientation

/-- An edge point `G.edgeMap e t` lies in `Set.range G.vertexMap` iff `t = 0` or `t = 1`. -/
theorem edgeMap_mem_iff {e : G.edgeSet} {t : unitInterval} :
    G.edgeMap e t ∈ Set.range G.vertexMap ↔ t = 0 ∨ t = 1 :=
  ⟨fun ⟨_, hv⟩ ↦ ((G.edgeMap_eq_vertexMap_iff).mp hv.symm).imp And.left And.left,
   fun h ↦ h.elim (fun h0 ↦ h0 ▸ ⟨_, (G.edgeMap_zero e).symm⟩)
     fun h1 ↦ h1 ▸ ⟨_, (G.edgeMap_one e).symm⟩⟩

@[simp] theorem descend_vertexMap {α : Type*} (fV : V → α) (fE : G.edgeSet → unitInterval → α)
    (h₀ : ∀ e, fE e 0 = fV (G.defaultOrientation.src e))
    (h₁ : ∀ e, fE e 1 = fV (G.defaultOrientation.dst e)) (v : V) :
    G.descend fV fE h₀ h₁ (G.vertexMap v) = fV v := rfl

@[simp] theorem descend_edgeMap {α : Type*} (fV : V → α) (fE : G.edgeSet → unitInterval → α)
    (h₀ : ∀ e, fE e 0 = fV (G.defaultOrientation.src e))
    (h₁ : ∀ e, fE e 1 = fV (G.defaultOrientation.dst e)) (e : G.edgeSet) (t : unitInterval) :
    G.descend fV fE h₀ h₁ (G.edgeMap e t) = fE e t := rfl

theorem continuous_descend {α : Type*} [TopologicalSpace α]
    (fV : V → α) (fE : G.edgeSet → unitInterval → α)
    (h₀ : ∀ e, fE e 0 = fV (G.defaultOrientation.src e))
    (h₁ : ∀ e, fE e 1 = fV (G.defaultOrientation.dst e))
    (hfE : ∀ e : G.edgeSet, Continuous (fE e)) :
    Continuous (G.descend fV fE h₀ h₁) :=
  G.continuous_descendWith G.defaultOrientation fV fE h₀ h₁ hfE

/-- Induction/case-split principle on `G.OneComplex` into vertices and interior edge points. -/
@[elab_as_elim]
theorem oneComplex_ind {P : G.OneComplex → Prop}
    (hv : ∀ v : V, P (G.vertexMap v))
    (he : ∀ (e : G.edgeSet) (t : unitInterval), t ∈ Set.Ioo (0 : unitInterval) 1 →
      P (G.edgeMap e t)) (x : G.OneComplex) : P x :=
  G.oneComplexWith_ind hv he x

end CanonicalMaps

/-! ### 3. Orientation Independence and Quotient Representation -/

section OrientationAndQuotient

variable {V : Type u} (G : SimpleGraph V)

/-- Edge reparametrization between two orientations: the identity on edges where `orient₁` and
`orient₂` agree, and `unitInterval.symm` (`t ↦ 1 - t`) on edges where they are reversed. -/
def orientParam (orient₁ orient₂ : G.EdgeOrientation)
    (e : G.edgeSet) (t : unitInterval) : unitInterval := by
  classical exact if orient₁.src e = orient₂.src e then t else unitInterval.symm t

@[simp] theorem orientParam_self (orient : G.EdgeOrientation) (e : G.edgeSet) (t : unitInterval) :
    G.orientParam orient orient e t = t := by classical simp [orientParam]

@[simp] theorem orientParam_orientParam (orient₁ orient₂ : G.EdgeOrientation)
    (e : G.edgeSet) (t : unitInterval) :
    G.orientParam orient₂ orient₁ e (G.orientParam orient₁ orient₂ e t) = t := by
  classical
  by_cases h : orient₁.src e = orient₂.src e
  · simp only [orientParam, h, ↓reduceIte]
  · simp only [orientParam, h, Ne.symm h, ↓reduceIte, unitInterval.symm_symm]

@[continuity, fun_prop]
theorem continuous_orientParam (orient₁ orient₂ : G.EdgeOrientation) (e : G.edgeSet) :
    Continuous (G.orientParam orient₁ orient₂ e) := by
  classical
  by_cases h : orient₁.src e = orient₂.src e
  · convert continuous_id using 1; ext t; simp [orientParam, h]
  · convert unitInterval.continuous_symm using 1; ext t; simp [orientParam, h]

theorem orientParam_mem_Ioo (orient₁ orient₂ : G.EdgeOrientation) (e : G.edgeSet)
    {t : unitInterval} (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    G.orientParam orient₁ orient₂ e t ∈ Set.Ioo (0 : unitInterval) 1 := by
  classical
  by_cases h : orient₁.src e = orient₂.src e
  · simpa [orientParam, h] using ht
  · simp only [orientParam, h, ↓reduceIte, Set.mem_Ioo]
    exact ⟨unitInterval.symm_one ▸ unitInterval.symm_lt_symm.mpr ht.2,
      unitInterval.symm_zero ▸ unitInterval.symm_lt_symm.mpr ht.1⟩

theorem edgeMapWith_orientParam_zero (orient₁ orient₂ : G.EdgeOrientation) (e : G.edgeSet) :
    G.edgeMapWith orient₂ e (G.orientParam orient₁ orient₂ e 0) =
      G.vertexMapWith orient₂ (orient₁.src e) := by
  classical
  by_cases h : orient₁.src e = orient₂.src e
  · simp only [orientParam, h, ↓reduceIte, edgeMapWith_zero]
  · have h0 : G.orientParam orient₁ orient₂ e 0 = 1 := by simp [orientParam, h]
    rw [h0, G.edgeMapWith_one, EdgeOrientation.src_eq_dst_of_src_ne h]

theorem edgeMapWith_orientParam_one (orient₁ orient₂ : G.EdgeOrientation) (e : G.edgeSet) :
    G.edgeMapWith orient₂ e (G.orientParam orient₁ orient₂ e 1) =
      G.vertexMapWith orient₂ (orient₁.dst e) := by
  classical
  by_cases h : orient₁.src e = orient₂.src e
  · simp only [orientParam, h, ↓reduceIte, edgeMapWith_one, EdgeOrientation.dst_eq_of_src_eq h]
  · have h1 : G.orientParam orient₁ orient₂ e 1 = 0 := by simp [orientParam, h]
    rw [h1, G.edgeMapWith_zero, EdgeOrientation.dst_eq_src_of_src_ne h]

/-- Canonical homeomorphism between the 1-complexes built from any two edge orientations of `G`,
fixing vertices and reversing `[0, 1]` on edges whose orientations disagree. -/
def oneComplexOrientHomeomorph (orient₁ orient₂ : G.EdgeOrientation) :
    G.OneComplexWith orient₁ ≃ₜ G.OneComplexWith orient₂ where
  toFun := G.descendWith orient₁ (G.vertexMapWith orient₂)
    (fun e t ↦ G.edgeMapWith orient₂ e (G.orientParam orient₁ orient₂ e t))
    (G.edgeMapWith_orientParam_zero orient₁ orient₂)
    (G.edgeMapWith_orientParam_one orient₁ orient₂)
  invFun := G.descendWith orient₂ (G.vertexMapWith orient₁)
    (fun e t ↦ G.edgeMapWith orient₁ e (G.orientParam orient₂ orient₁ e t))
    (G.edgeMapWith_orientParam_zero orient₂ orient₁)
    (G.edgeMapWith_orientParam_one orient₂ orient₁)
  left_inv x := by induction x using G.oneComplexWith_ind <;> simp
  right_inv x := by induction x using G.oneComplexWith_ind <;> simp
  continuous_toFun :=
    G.continuous_descendWith orient₁ _ _ _ _ fun e ↦
      (G.continuous_edgeMapWith orient₂ e).comp (G.continuous_orientParam orient₁ orient₂ e)
  continuous_invFun :=
    G.continuous_descendWith orient₂ _ _ _ _ fun e ↦
      (G.continuous_edgeMapWith orient₁ e).comp (G.continuous_orientParam orient₂ orient₁ e)

@[simp] theorem oneComplexOrientHomeomorph_apply_vertexMapWith (orient₁ orient₂ : G.EdgeOrientation)
    (v : V) :
    G.oneComplexOrientHomeomorph orient₁ orient₂ (G.vertexMapWith orient₁ v) =
      G.vertexMapWith orient₂ v := rfl

@[simp] theorem oneComplexOrientHomeomorph_apply_edgeMapWith (orient₁ orient₂ : G.EdgeOrientation)
    (e : G.edgeSet) (t : unitInterval) :
    G.oneComplexOrientHomeomorph orient₁ orient₂ (G.edgeMapWith orient₁ e t) =
      G.edgeMapWith orient₂ e (G.orientParam orient₁ orient₂ e t) := rfl

@[simp] theorem oneComplexOrientHomeomorph_symm_apply (orient₁ orient₂ : G.EdgeOrientation)
    (x : G.OneComplexWith orient₂) :
    (G.oneComplexOrientHomeomorph orient₁ orient₂).symm x =
      G.oneComplexOrientHomeomorph orient₂ orient₁ x := rfl

/-- If `G` has no isolated vertices, then `G.OneComplexWith orient` is canonically homeomorphic
to the quotient of `G.EdgeIntervals` by `G.edgeIntervalsSetoid orient`. -/
def oneComplexWithQuotientHomeomorph
    (h_no_iso : ∀ v : V, ∃ w : V, G.Adj v w) (orient : G.EdgeOrientation) :
    Quotient (G.edgeIntervalsSetoid orient) ≃ₜ G.OneComplexWith orient where
  toFun := Quotient.lift (fun p : G.EdgeIntervals ↦ G.edgeMapWith orient p.1 p.2)
    fun _ _ hpq ↦ (G.mkWith_eq_iff orient).mpr hpq
  invFun :=
    let pick (v : V) : G.EdgeIntervals := by
      classical
      let e : G.edgeSet := ⟨s(v, (h_no_iso v).choose), G.mem_edgeSet.mpr (h_no_iso v).choose_spec⟩
      exact if orient.src e = v then ⟨e, 0⟩ else ⟨e, 1⟩
    have hpick : ∀ v : V, G.mkWith orient (Sum.inr (pick v)) = G.vertexMapWith orient v := by
      intro v; classical
      change G.edgeMapWith orient (pick v).1 (pick v).2 = G.vertexMapWith orient v
      dsimp only [pick]
      set e : G.edgeSet := ⟨s(v, (h_no_iso v).choose), G.mem_edgeSet.mpr (h_no_iso v).choose_spec⟩
      split_ifs with hsrc
      · rw [G.edgeMapWith_zero, hsrc]
      · rw [G.edgeMapWith_one,
          (orient.mem_iff.mp (Sym2.mem_mk_left v _)).resolve_left (Ne.symm hsrc)]
    G.descendWith orient
      (fun v ↦ Quotient.mk (G.edgeIntervalsSetoid orient) (pick v))
      (fun e t ↦ Quotient.mk (G.edgeIntervalsSetoid orient) ⟨e, t⟩)
      (fun e ↦ Quotient.sound <| (G.mkWith_eq_iff orient).mp <|
        (G.edgeMapWith_zero orient e).trans (hpick (orient.src e)).symm)
      (fun e ↦ Quotient.sound <| (G.mkWith_eq_iff orient).mp <|
        (G.edgeMapWith_one orient e).trans (hpick (orient.dst e)).symm)
  left_inv x := Quotient.inductionOn x fun ⟨_, _⟩ ↦ rfl
  right_inv x := by
    induction x using G.oneComplexWith_ind with
    | hv v =>
      classical
      set e : G.edgeSet := ⟨s(v, (h_no_iso v).choose), G.mem_edgeSet.mpr (h_no_iso v).choose_spec⟩
      change G.edgeMapWith orient (if orient.src e = v then (⟨e, 0⟩ : G.EdgeIntervals)
        else ⟨e, 1⟩).1 (if orient.src e = v then (⟨e, 0⟩ : G.EdgeIntervals) else ⟨e, 1⟩).2 =
        G.vertexMapWith orient v
      split_ifs with hsrc
      · exact (G.edgeMapWith_zero orient e).trans (congrArg _ hsrc)
      · exact (G.edgeMapWith_one orient e).trans
          (congrArg _ ((orient.mem_iff.mp (Sym2.mem_mk_left v _)).resolve_left (Ne.symm hsrc)).symm)
    | he e t _ => rfl
  continuous_toFun :=
    continuous_quot_lift _ ((G.continuous_mkWith orient).comp continuous_inr)
  continuous_invFun :=
    G.continuous_descendWith orient _ _ _ _ fun _ ↦ continuous_quot_mk.comp continuous_sigmaMk

@[simp] theorem oneComplexWithQuotientHomeomorph_apply_mk
    (h_no_iso : ∀ v : V, ∃ w : V, G.Adj v w) (orient : G.EdgeOrientation) (p : G.EdgeIntervals) :
    G.oneComplexWithQuotientHomeomorph h_no_iso orient
        (Quotient.mk (G.edgeIntervalsSetoid orient) p) =
      G.edgeMapWith orient p.1 p.2 := rfl

@[simp] theorem oneComplexWithQuotientHomeomorph_symm_apply_edgeMapWith
    (h_no_iso : ∀ v : V, ∃ w : V, G.Adj v w) (orient : G.EdgeOrientation)
    (e : G.edgeSet) (t : unitInterval) :
    (G.oneComplexWithQuotientHomeomorph h_no_iso orient).symm (G.edgeMapWith orient e t) =
      Quotient.mk (G.edgeIntervalsSetoid orient) ⟨e, t⟩ := rfl

/-- If `G` has no isolated vertices, then `G.OneComplex` is canonically homeomorphic to the
quotient of `G.EdgeIntervals` by `G.edgeIntervalsSetoid orient` for any orientation `orient`. -/
def oneComplexQuotientHomeomorph
    (h_no_iso : ∀ v : V, ∃ w : V, G.Adj v w) (orient : G.EdgeOrientation) :
    Quotient (G.edgeIntervalsSetoid orient) ≃ₜ G.OneComplex :=
  (G.oneComplexWithQuotientHomeomorph h_no_iso orient).trans
    (G.oneComplexOrientHomeomorph orient G.defaultOrientation)

@[simp] theorem oneComplexQuotientHomeomorph_apply_mk
    (h_no_iso : ∀ v : V, ∃ w : V, G.Adj v w) (orient : G.EdgeOrientation) (p : G.EdgeIntervals) :
    G.oneComplexQuotientHomeomorph h_no_iso orient
        (Quotient.mk (G.edgeIntervalsSetoid orient) p) =
      G.edgeMap p.1 (G.orientParam orient G.defaultOrientation p.1 p.2) := rfl

@[simp] theorem oneComplexQuotientHomeomorph_symm_apply
    (h_no_iso : ∀ v : V, ∃ w : V, G.Adj v w) (orient : G.EdgeOrientation) (x : G.OneComplex) :
    (G.oneComplexQuotientHomeomorph h_no_iso orient).symm x =
      (G.oneComplexWithQuotientHomeomorph h_no_iso orient).symm
        (G.oneComplexOrientHomeomorph G.defaultOrientation orient x) := rfl

/-- Every connected graph on a nontrivial vertex type has no isolated vertices and hence admits
the canonical quotient representation `Quotient (G.edgeIntervalsSetoid orient) ≃ₜ G.OneComplex`. -/
def Connected.oneComplexQuotientHomeomorph {G : SimpleGraph V} [Nontrivial V]
    (hG : G.Connected) (orient : G.EdgeOrientation) :
    Quotient (G.edgeIntervalsSetoid orient) ≃ₜ G.OneComplex :=
  G.oneComplexQuotientHomeomorph
    (fun v ↦ by
      obtain ⟨w, hne⟩ := exists_ne v
      obtain ⟨p⟩ := hG v w
      cases p with
      | nil => exact absurd rfl hne
      | @cons _ u _ hadj _ => exact ⟨u, hadj⟩)
    orient

end OrientationAndQuotient

/-! ### 4. Point-Set Decomposition and Subsets -/

section PointSetStructure

variable {V : Type u} (G : SimpleGraph V)

/-- The closed topological edge `[x, y]` in `G.OneComplex` corresponding to `e : G.edgeSet`. -/
def topologicalEdge (e : G.edgeSet) : Set G.OneComplex := Set.range (G.edgeMap e)

/-- The open inner edge `e̊` in `G.OneComplex` consisting of points `G.edgeMap e t` with
`t ∈ (0, 1)`. -/
def innerEdge (e : G.edgeSet) : Set G.OneComplex := G.edgeMap e '' Set.Ioo 0 1

/-- The union `F̊ = ⋃ e ∈ F, e̊` of inner edges for an edge set `F ⊆ G.edgeSet`. -/
def innerEdges (F : Set G.edgeSet) : Set G.OneComplex := ⋃ e ∈ F, G.innerEdge e

/-- The set `E̊` of all inner edge points of `G.OneComplex`. -/
def innerEdgeSet : Set G.OneComplex := G.innerEdges Set.univ

theorem topologicalEdge_def (e : G.edgeSet) : G.topologicalEdge e = Set.range (G.edgeMap e) := rfl

theorem innerEdge_def (e : G.edgeSet) : G.innerEdge e = G.edgeMap e '' Set.Ioo 0 1 := rfl

theorem innerEdges_def (F : Set G.edgeSet) : G.innerEdges F = ⋃ e ∈ F, G.innerEdge e := rfl

theorem innerEdgeSet_def : G.innerEdgeSet = G.innerEdges Set.univ := rfl

@[simp] theorem edgeMap_mem_topologicalEdge (e : G.edgeSet) (t : unitInterval) :
    G.edgeMap e t ∈ G.topologicalEdge e := ⟨t, rfl⟩

theorem innerEdge_subset_topologicalEdge (e : G.edgeSet) : G.innerEdge e ⊆ G.topologicalEdge e :=
  Set.image_subset_range _ _

@[simp] theorem vertexMap_mem_topologicalEdge_iff {e : G.edgeSet} {v : V} :
    G.vertexMap v ∈ G.topologicalEdge e ↔ v ∈ e.val := by
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hv ↦ ?_⟩
  · rcases (G.edgeMap_eq_vertexMap_iff).mp ht with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact G.defaultOrientation.src_mem e
    · exact G.defaultOrientation.dst_mem e
  · exact (G.defaultOrientation.mem_iff.mp hv).elim
      (fun h ↦ h ▸ ⟨0, G.edgeMap_zero e⟩) fun h ↦ h ▸ ⟨1, G.edgeMap_one e⟩

@[simp] theorem vertexMap_notMem_innerEdge (e : G.edgeSet) (v : V) :
    G.vertexMap v ∉ G.innerEdge e := by
  rintro ⟨t, ⟨h0, h1⟩, ht⟩
  rcases (G.edgeMap_eq_vertexMap_iff).mp ht with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact lt_irrefl _ h0
  · exact lt_irrefl _ h1

@[simp] theorem edgeMap_mem_innerEdge_iff {e₁ e₂ : G.edgeSet} {t : unitInterval} :
    G.edgeMap e₁ t ∈ G.innerEdge e₂ ↔ e₁ = e₂ ∧ t ∈ Set.Ioo (0 : unitInterval) 1 := by
  refine ⟨fun ⟨s, ⟨h0, h1⟩, hs⟩ ↦ ?_, fun ⟨h, ht⟩ ↦ h ▸ ⟨t, ht, rfl⟩⟩
  rcases (G.edgeMapWith_eq_edgeMapWith_iff G.defaultOrientation).mp hs with ⟨rfl, rfl⟩ | ⟨_, h₂, _⟩
  · exact ⟨rfl, h0, h1⟩
  · exact h₂.elim (fun ⟨h, _⟩ ↦ absurd (h ▸ h0) (lt_irrefl _))
      fun ⟨h, _⟩ ↦ absurd (h ▸ h1) (lt_irrefl _)

@[simp] theorem vertexMap_notMem_innerEdges (F : Set G.edgeSet) (v : V) :
    G.vertexMap v ∉ G.innerEdges F := by simp [innerEdges]

@[simp] theorem vertexMap_notMem_innerEdgeSet (v : V) : G.vertexMap v ∉ G.innerEdgeSet :=
  G.vertexMap_notMem_innerEdges Set.univ v

@[simp] theorem edgeMap_mem_innerEdges_iff {F : Set G.edgeSet} {e : G.edgeSet} {t : unitInterval} :
    G.edgeMap e t ∈ G.innerEdges F ↔ e ∈ F ∧ t ∈ Set.Ioo (0 : unitInterval) 1 := by
  simp only [innerEdges, Set.mem_iUnion, edgeMap_mem_innerEdge_iff, exists_prop]
  exact ⟨fun ⟨_, he', h, ht⟩ ↦ ⟨h ▸ he', ht⟩, fun ⟨he, ht⟩ ↦ ⟨e, he, rfl, ht⟩⟩

@[simp] theorem edgeMap_mem_innerEdgeSet_iff {e : G.edgeSet} {t : unitInterval} :
    G.edgeMap e t ∈ G.innerEdgeSet ↔ t ∈ Set.Ioo (0 : unitInterval) 1 := by simp [innerEdgeSet]

/-- Distinct edges have disjoint inner edges. -/
theorem disjoint_innerEdge {e₁ e₂ : G.edgeSet} (h : e₁ ≠ e₂) :
    Disjoint (G.innerEdge e₁) (G.innerEdge e₂) :=
  Set.disjoint_left.mpr fun _ ⟨_, _, heq⟩ hx₂ ↦
    h (G.edgeMap_mem_innerEdge_iff.mp (heq ▸ hx₂)).1

/-- The vertex set and the set of all inner edge points are disjoint. -/
theorem disjoint_range_vertexMap_innerEdgeSet :
    Disjoint (Set.range G.vertexMap) G.innerEdgeSet :=
  Set.disjoint_left.mpr fun _ ⟨v, hv⟩ hx ↦ G.vertexMap_notMem_innerEdgeSet v (hv ▸ hx)

/-- The 1-complex is the union of its vertices and its inner edge points. -/
theorem range_vertexMap_union_innerEdgeSet :
    Set.range G.vertexMap ∪ G.innerEdgeSet = Set.univ := by
  ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]
  induction x using G.oneComplex_ind with
  | hv v => exact Or.inl ⟨v, rfl⟩
  | he e t ht => exact Or.inr (G.edgeMap_mem_innerEdgeSet_iff.mpr ht)

/-- Point-set bijection decomposing `G.OneComplex` as `V ⊕ (G.edgeSet × (0, 1))`. -/
def oneComplexEquiv :
    G.OneComplex ≃ V ⊕ (G.edgeSet × Set.Ioo (0 : unitInterval) 1) where
  toFun := G.descend Sum.inl
    (fun e t ↦ by
      classical
      exact if h0 : t = 0 then Sum.inl (G.defaultOrientation.src e)
        else if h1 : t = 1 then Sum.inl (G.defaultOrientation.dst e)
        else Sum.inr (e, ⟨t, unitInterval.pos_iff_ne_zero.mpr h0,
          unitInterval.lt_one_iff_ne_one.mpr h1⟩))
    (fun _ ↦ by simp) (fun _ ↦ by simp [one_ne_zero])
  invFun := Sum.elim G.vertexMap (fun p ↦ G.edgeMap p.1 p.2.val)
  left_inv x := by
    induction x using G.oneComplex_ind with
    | hv _ => rfl
    | he _ t ht =>
      simp [unitInterval.pos_iff_ne_zero.mp ht.1, unitInterval.lt_one_iff_ne_one.mp ht.2]
  right_inv := fun
    | Sum.inl _ => rfl
    | Sum.inr (_, ⟨_, ht⟩) => by
      simp [unitInterval.pos_iff_ne_zero.mp ht.1, unitInterval.lt_one_iff_ne_one.mp ht.2]

@[simp] theorem oneComplexEquiv_vertexMap (v : V) :
    G.oneComplexEquiv (G.vertexMap v) = Sum.inl v := rfl

@[simp] theorem oneComplexEquiv_edgeMap_of_mem_Ioo (e : G.edgeSet) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    G.oneComplexEquiv (G.edgeMap e t) = Sum.inr (e, ⟨t, ht⟩) := by
  simp [oneComplexEquiv, unitInterval.pos_iff_ne_zero.mp ht.1,
    unitInterval.lt_one_iff_ne_one.mp ht.2]

@[simp] theorem oneComplexEquiv_symm_inl (v : V) :
    G.oneComplexEquiv.symm (Sum.inl v) = G.vertexMap v := rfl

@[simp] theorem oneComplexEquiv_symm_inr (e : G.edgeSet) (t : Set.Ioo (0 : unitInterval) 1) :
    G.oneComplexEquiv.symm (Sum.inr (e, t)) = G.edgeMap e t.val := rfl

/-! ### 5. Incident Edges, Vertex Stars, Subcomplexes, and Walk Subcomplexes -/

/-- The set `E(v)` of edges of `G` incident with vertex `v`. -/
def incidentEdges (v : V) : Set G.edgeSet := {e | v ∈ e.val}

@[simp] theorem mem_incidentEdges_iff {v : V} {e : G.edgeSet} :
    e ∈ G.incidentEdges v ↔ v ∈ e.val := Iff.rfl

/-- Canonical bijection between the edges incident with `v` and the neighbors of `v`. -/
def incidentEdgesEquivNeighborSet (v : V) : G.incidentEdges v ≃ G.neighborSet v where
  toFun e := ⟨Sym2.Mem.other e.property, by
    rw [mem_neighborSet, ← G.mem_edgeSet, Sym2.other_spec e.property]; exact e.val.property⟩
  invFun w := ⟨⟨s(v, w.val), G.mem_edgeSet.mpr w.property⟩, Sym2.mem_mk_left v w.val⟩
  left_inv e := Subtype.ext (Subtype.ext (Sym2.other_spec e.property))
  right_inv w := by
    ext1
    have hspec := Sym2.other_spec (Sym2.mem_mk_left v w.val)
    rw [Sym2.eq_iff] at hspec
    exact hspec.elim And.right fun ⟨h, _⟩ ↦ absurd h w.property.ne

/-- If a vertex `v` has infinitely many neighbors, there exists a free ultrafilter on `G.edgeSet`
containing `G.incidentEdges v`. -/
theorem exists_free_ultrafilter_incidentEdges_mem {v : V} (hv : (G.neighborSet v).Infinite) :
    ∃ U : Ultrafilter G.edgeSet, (∀ e : G.edgeSet, U ≠ pure e) ∧ G.incidentEdges v ∈ U := by
  have hinf : (G.incidentEdges v).Infinite := by
    have : Infinite (G.neighborSet v) := hv.to_subtype
    exact Set.infinite_coe_iff.mp ((G.incidentEdgesEquivNeighborSet v).symm.infinite_iff.mp this)
  have : (Filter.cofinite ⊓ Filter.principal (G.incidentEdges v)).NeBot :=
    hinf.cofinite_inf_principal_neBot
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (Filter.cofinite ⊓ Filter.principal (G.incidentEdges v))
  refine ⟨U, fun e he ↦ ?_, hU (Filter.mem_inf_of_right (Filter.mem_principal_self _))⟩
  have hcof : ({e}ᶜ : Set G.edgeSet) ∈ U :=
    hU (Filter.mem_inf_of_left (Filter.mem_cofinite.mpr (by simp)))
  rw [he] at hcof; exact hcof rfl

/-- Parametrization of an edge `e` incident with `v` starting at `G.vertexMap v` (at `t = 0`) and
ending at the opposite endpoint (at `t = 1`). -/
def edgeMapFrom (v : V) (e : G.incidentEdges v) (t : unitInterval) : G.OneComplex :=
  G.edgeMap e.val (G.orientParam (G.orientAt v) G.defaultOrientation e.val t)

theorem edgeMapFrom_def (v : V) (e : G.incidentEdges v) (t : unitInterval) :
    G.edgeMapFrom v e t =
      G.edgeMap e.val (G.orientParam (G.orientAt v) G.defaultOrientation e.val t) :=
  rfl

@[simp] theorem edgeMapFrom_zero (v : V) (e : G.incidentEdges v) :
    G.edgeMapFrom v e 0 = G.vertexMap v := by
  rw [edgeMapFrom, edgeMap_def, G.edgeMapWith_orientParam_zero (G.orientAt v) G.defaultOrientation,
    orientAt_src_of_mem e.property, vertexMap_def]

@[simp] theorem edgeMapFrom_one (v : V) (e : G.incidentEdges v) :
    G.edgeMapFrom v e 1 = G.vertexMap (Sym2.Mem.other e.property) := by
  rw [edgeMapFrom, edgeMap_def, G.edgeMapWith_orientParam_one (G.orientAt v) G.defaultOrientation,
    orientAt_dst_of_mem e.property, vertexMap_def]

theorem injective_edgeMapFrom (v : V) (e : G.incidentEdges v) :
    Function.Injective (G.edgeMapFrom v e) := fun _ _ h ↦ by
  simpa using congrArg (G.orientParam G.defaultOrientation (G.orientAt v) e.val)
    (G.injective_edgeMap e.val h)

@[continuity, fun_prop]
theorem continuous_edgeMapFrom (v : V) (e : G.incidentEdges v) :
    Continuous (G.edgeMapFrom v e) :=
  (G.continuous_edgeMap e.val).comp (G.continuous_orientParam
    (G.orientAt v) G.defaultOrientation e.val)

/-- The open star `O(v) = {v} ∪ E̊(v)` around vertex `v` in `G.OneComplex`. -/
def vertexStar (v : V) : Set G.OneComplex := {G.vertexMap v} ∪ G.innerEdges (G.incidentEdges v)

theorem vertexStar_def (v : V) :
    G.vertexStar v = {G.vertexMap v} ∪ G.innerEdges (G.incidentEdges v) := rfl

@[simp] theorem vertexMap_mem_vertexStar_iff {u v : V} : G.vertexMap u ∈ G.vertexStar v ↔ u = v :=
  by simp [vertexStar]

@[simp] theorem edgeMap_mem_vertexStar_iff {v : V} {e : G.edgeSet} {t : unitInterval} :
    G.edgeMap e t ∈ G.vertexStar v ↔
      (t = 0 ∧ G.defaultOrientation.src e = v) ∨
      (t = 1 ∧ G.defaultOrientation.dst e = v) ∨
      (v ∈ e.val ∧ t ∈ Set.Ioo (0 : unitInterval) 1) := by simp [vertexStar, or_assoc]

/-- The half-open star neighborhood `⋃_{e ∈ E(v)} [v, r(e))` around vertex `v`, where each radius
`r e ∈ (0, 1)` specifies an inner point along the incident edge `e`. -/
def halfOpenStar (v : V) (r : G.incidentEdges v → Set.Ioo (0 : unitInterval) 1) :
    Set G.OneComplex :=
  {G.vertexMap v} ∪ ⋃ e : G.incidentEdges v, G.edgeMapFrom v e '' Set.Iio (r e).val

theorem halfOpenStar_def (v : V) (r : G.incidentEdges v → Set.Ioo (0 : unitInterval) 1) :
    G.halfOpenStar v r =
      {G.vertexMap v} ∪ ⋃ e : G.incidentEdges v, G.edgeMapFrom v e '' Set.Iio (r e).val := rfl

theorem halfOpenStar_subset_vertexStar (v : V)
    (r : G.incidentEdges v → Set.Ioo (0 : unitInterval) 1) :
    G.halfOpenStar v r ⊆ G.vertexStar v := by
  rintro x (rfl | hx)
  · exact Or.inl rfl
  · simp only [Set.mem_iUnion, Set.mem_image, Set.mem_Iio] at hx
    rcases hx with ⟨e, t, ht, rfl⟩
    by_cases h0 : t = 0
    · subst h0; rw [G.edgeMapFrom_zero]; exact Or.inl rfl
    · exact Or.inr <| G.edgeMap_mem_innerEdges_iff.mpr
        ⟨e.property, G.orientParam_mem_Ioo (G.orientAt v) G.defaultOrientation e.val
          ⟨unitInterval.pos_iff_ne_zero.mpr h0, lt_trans ht (r e).property.2⟩⟩

@[simp] theorem vertexMap_mem_halfOpenStar_iff {u v : V}
    {r : G.incidentEdges v → Set.Ioo (0 : unitInterval) 1} :
    G.vertexMap u ∈ G.halfOpenStar v r ↔ u = v :=
  ⟨fun h ↦ G.vertexMap_mem_vertexStar_iff.mp (G.halfOpenStar_subset_vertexStar v r h),
   fun h ↦ by subst h; exact Or.inl rfl⟩

@[simp] theorem edgeMapFrom_mem_halfOpenStar_iff {v : V}
    {r : G.incidentEdges v → Set.Ioo (0 : unitInterval) 1}
    (e : G.incidentEdges v) {t : unitInterval} :
    G.edgeMapFrom v e t ∈ G.halfOpenStar v r ↔ t < (r e).val := by
  refine ⟨?_, fun ht ↦ Or.inr (Set.mem_iUnion.mpr ⟨e, t, ht, rfl⟩)⟩
  rintro (hv | hx)
  · exact (G.injective_edgeMapFrom v e (hv.trans (G.edgeMapFrom_zero v e).symm)) ▸ (r e).property.1
  · simp only [Set.mem_iUnion, Set.mem_image, Set.mem_Iio] at hx
    rcases hx with ⟨e', s, hs, hseq⟩
    by_cases hs0 : s = 0
    · subst hs0; rw [G.edgeMapFrom_zero] at hseq
      exact (G.injective_edgeMapFrom v e (hseq.symm.trans (G.edgeMapFrom_zero v e).symm)) ▸
        (r e).property.1
    · have hsIoo' := G.orientParam_mem_Ioo (G.orientAt v) G.defaultOrientation e'.val
        ⟨unitInterval.pos_iff_ne_zero.mpr hs0, lt_trans hs (r e').property.2⟩
      have hmem : G.edgeMap e.val (G.orientParam (G.orientAt v) G.defaultOrientation e.val t) ∈
          G.innerEdge e'.val := ⟨_, hsIoo', hseq⟩
      have he' : e = e' := Subtype.ext (G.edgeMap_mem_innerEdge_iff.mp hmem).1
      subst he'; exact (G.injective_edgeMapFrom v e hseq) ▸ hs

/-- The induced subcomplex `G[W]` of `G.OneComplex` on a vertex subset `W : Set V`, consisting of
all vertices in `W` together with all topological edges whose endpoints both lie in `W`. -/
def subcomplex (W : Set V) : Set G.OneComplex :=
  G.vertexMap '' W ∪ ⋃ (e : G.edgeSet) (_ : ∀ v ∈ e.val, v ∈ W), G.topologicalEdge e

theorem subcomplex_def (W : Set V) :
    G.subcomplex W =
      G.vertexMap '' W ∪ ⋃ (e : G.edgeSet) (_ : ∀ v ∈ e.val, v ∈ W), G.topologicalEdge e := rfl

@[simp] theorem vertexMap_mem_subcomplex_iff {W : Set V} {v : V} :
    G.vertexMap v ∈ G.subcomplex W ↔ v ∈ W := by
  refine ⟨?_, fun hv ↦ Or.inl ⟨v, hv, rfl⟩⟩
  rintro (⟨u, hu, huv⟩ | hx)
  · exact G.injective_vertexMap huv ▸ hu
  · simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨e, he, hv⟩; exact he v (G.vertexMap_mem_topologicalEdge_iff.mp hv)

@[simp] theorem edgeMap_mem_subcomplex_of_mem_Ioo_iff {W : Set V} {e : G.edgeSet} {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    G.edgeMap e t ∈ G.subcomplex W ↔ ∀ v ∈ e.val, v ∈ W := by
  refine ⟨?_, fun he ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨e, he, ⟨t, rfl⟩⟩)⟩
  rintro (⟨u, _, hu⟩ | hx)
  · exact (G.edgeMap_mem_iff.mp ⟨u, hu⟩).elim
      (fun h ↦ absurd (h ▸ ht.1) (lt_irrefl _)) fun h ↦ absurd (h ▸ ht.2) (lt_irrefl _)
  · simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨e', he', ⟨s, hs⟩⟩
    exact (G.edgeMap_mem_innerEdge_iff.mp ⟨t, ht, hs.symm⟩).1 ▸ he'

theorem topologicalEdge_subset_subcomplex_iff {W : Set V} {e : G.edgeSet} :
    G.topologicalEdge e ⊆ G.subcomplex W ↔ ∀ v ∈ e.val, v ∈ W := by
  refine ⟨fun h ↦ ?_, fun he _ hx ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨e, he, hx⟩)⟩
  have hmid : (⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩ : unitInterval) ∈
      Set.Ioo (0 : unitInterval) 1 := by
    refine ⟨?_, ?_⟩ <;> rw [← Subtype.coe_lt_coe] <;> norm_num
  exact (G.edgeMap_mem_subcomplex_of_mem_Ioo_iff hmid).mp (h ⟨_, rfl⟩)

theorem subcomplex_mono {W₁ W₂ : Set V} (h : W₁ ⊆ W₂) : G.subcomplex W₁ ⊆ G.subcomplex W₂ := by
  rintro x (⟨v, hv, rfl⟩ | hx)
  · exact Or.inl ⟨v, h hv, rfl⟩
  · simp only [Set.mem_iUnion] at hx; rcases hx with ⟨e, he, hx⟩
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨e, fun v hv ↦ h (he v hv), hx⟩)

@[simp] theorem subcomplex_empty : G.subcomplex ∅ = ∅ := by
  ext x
  induction x using G.oneComplex_ind with
  | hv v => simp
  | he e t ht =>
    simp only [G.edgeMap_mem_subcomplex_of_mem_Ioo_iff ht, Set.mem_empty_iff_false, iff_false,
      not_forall]
    exact ⟨G.defaultOrientation.src e, G.defaultOrientation.src_mem e, id⟩

@[simp] theorem subcomplex_univ : G.subcomplex Set.univ = Set.univ := by
  ext x
  induction x using G.oneComplex_ind with
  | hv _ => simp
  | he _ _ ht => simp [G.edgeMap_mem_subcomplex_of_mem_Ioo_iff ht]

/-- The 1-complex subspace traced by a graph walk `p : G.Walk u v`, consisting of its support
vertices and the topological edges traversed by `p`. -/
def walkSubcomplex {u v : V} (p : G.Walk u v) : Set G.OneComplex :=
  G.vertexMap '' {w | w ∈ p.support} ∪ ⋃ (e : G.edgeSet) (_ : e.val ∈ p.edges), G.topologicalEdge e

theorem walkSubcomplex_def {u v : V} (p : G.Walk u v) :
    G.walkSubcomplex p =
      G.vertexMap '' {w | w ∈ p.support} ∪
        ⋃ (e : G.edgeSet) (_ : e.val ∈ p.edges), G.topologicalEdge e := rfl

@[simp] theorem walkSubcomplex_nil (v : V) :
    G.walkSubcomplex (Walk.nil : G.Walk v v) = {G.vertexMap v} := by ext x; simp [walkSubcomplex]

@[simp] theorem walkSubcomplex_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    G.walkSubcomplex (Walk.cons h p) =
      G.topologicalEdge ⟨s(u, v), G.mem_edgeSet.mpr h⟩ ∪ G.walkSubcomplex p := by
  ext x
  simp only [walkSubcomplex, Walk.support_cons, List.mem_cons, Walk.edges_cons, Set.mem_union,
    Set.mem_image, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · rintro (⟨y, rfl | hy, rfl⟩ | ⟨e, he | he, hx⟩)
    · exact Or.inl (G.vertexMap_mem_topologicalEdge_iff.mpr (Sym2.mem_mk_left _ _))
    · exact Or.inr (Or.inl ⟨y, hy, rfl⟩)
    · have he' : e = ⟨s(u, v), G.mem_edgeSet.mpr h⟩ := Subtype.ext he
      exact Or.inl (he' ▸ hx)
    · exact Or.inr (Or.inr ⟨e, he, hx⟩)
  · rintro (hx | ⟨y, hy, rfl⟩ | ⟨e, he, hx⟩)
    · exact Or.inr ⟨⟨s(u, v), G.mem_edgeSet.mpr h⟩, Or.inl rfl, hx⟩
    · exact Or.inl ⟨y, Or.inr hy, rfl⟩
    · exact Or.inr ⟨e, Or.inr he, hx⟩

@[simp] theorem vertexMap_mem_walkSubcomplex_iff {u v w : V} {p : G.Walk u v} :
    G.vertexMap w ∈ G.walkSubcomplex p ↔ w ∈ p.support := by
  refine ⟨?_, fun hw ↦ Or.inl ⟨w, hw, rfl⟩⟩
  rintro (⟨y, hy, hyw⟩ | hx)
  · exact G.injective_vertexMap hyw ▸ hy
  · simp only [Set.mem_iUnion] at hx; rcases hx with ⟨e, he, hw⟩
    exact Walk.mem_support_of_mem_edges he (G.vertexMap_mem_topologicalEdge_iff.mp hw)

@[simp] theorem edgeMap_mem_walkSubcomplex_of_mem_Ioo_iff {u v : V} {p : G.Walk u v}
    {e : G.edgeSet} {t : unitInterval} (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    G.edgeMap e t ∈ G.walkSubcomplex p ↔ e.val ∈ p.edges := by
  refine ⟨?_, fun he ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨e, he, ⟨t, rfl⟩⟩)⟩
  rintro (⟨y, _, hy⟩ | hx)
  · exact (G.edgeMap_mem_iff.mp ⟨y, hy⟩).elim
      (fun h ↦ absurd (h ▸ ht.1) (lt_irrefl _)) fun h ↦ absurd (h ▸ ht.2) (lt_irrefl _)
  · simp only [Set.mem_iUnion] at hx; rcases hx with ⟨e', he', ⟨s, hs⟩⟩
    exact (G.edgeMap_mem_innerEdge_iff.mp ⟨t, ht, hs.symm⟩).1 ▸ he'

theorem start_mem_walkSubcomplex {u v : V} (p : G.Walk u v) :
    G.vertexMap u ∈ G.walkSubcomplex p := G.vertexMap_mem_walkSubcomplex_iff.mpr p.start_mem_support

theorem end_mem_walkSubcomplex {u v : V} (p : G.Walk u v) :
    G.vertexMap v ∈ G.walkSubcomplex p := G.vertexMap_mem_walkSubcomplex_iff.mpr p.end_mem_support

end PointSetStructure

end

end SimpleGraph
