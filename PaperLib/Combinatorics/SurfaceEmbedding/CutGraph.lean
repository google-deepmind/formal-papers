/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SurfaceEmbedding.LinkSplitting
public import Mathlib.GroupTheory.Perm.Cycle.Basic

import Mathlib.Data.Finset.Card

/-!
# Combinatorial Cut Graph and Boundary Circles Along Disjoint Simple Cycles

This module constructs the cut one-skeleton `SerreGraph` and boundary-component decomposition for a
closed 2-cell surface embedding `Φ : G.SurfaceEmbedding` along a finite family of pairwise
vertex-disjoint simple cycles `cyc : ∀ i, G.Walk (base i) (base i)`.

Splitting every cycle vertex along the two corner arcs of its vertex link (via
`TauCeti.SurfaceModel.exists_link_arc_split`) and splitting every cycle edge into two boundary
edges (one per incident face side) produces `CycleCut.cutGraph`, together with the boundary step
permutation `CycleCut.bStep` and the finite quotient type `CycleCut.BComp` of boundary circles.

## Main declarations

* `SimpleGraph.SurfaceEmbedding.CycleCut`: combinatorial cut data of `Φ` along pairwise
  vertex-disjoint simple cycles `cyc`.
* `SimpleGraph.SurfaceEmbedding.CycleCut.build`: constructs a `CycleCut` from any finite family of
  pairwise vertex-disjoint simple cycles.
* `SimpleGraph.SurfaceEmbedding.CycleCut.cutGraph`, `SimpleGraph.SurfaceEmbedding.CycleCut.bStep`,
  `SimpleGraph.SurfaceEmbedding.CycleCut.BComp`,
  `SimpleGraph.SurfaceEmbedding.CycleCut.existsUnique_capSide`.
-/

public section

universe u w

namespace SimpleGraph.SurfaceEmbedding

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

/-- A combinatorial cut of a closed surface embedding `Φ` along a family of pairwise vertex-disjoint
simple cycles `cyc`: at each cycle vertex `v`, two distinct cycle germs `germA v ≠ germB v` split
`Φ.toSurfaceModel.vertexLink v` into two `Bool`-labeled corner arcs. -/
structure CycleCut {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    {ι : Type*} [Fintype ι] (base : ι → V) (cyc : ∀ i, G.Walk (base i) (base i)) where
  /-- Each walk in the family is a simple cycle. -/
  isCycle : ∀ i, (cyc i).IsCycle
  /-- Distinct cycles in the family are vertex-disjoint. -/
  pairwise_disjoint :
    Pairwise fun i j ↦ Disjoint {v | v ∈ (cyc i).support} {v | v ∈ (cyc j).support}
  /-- The first cycle germ at each cycle vertex. -/
  germA : (v : {v : V // v ∈ cycleFamilyVertices base cyc Set.univ}) →
    (Φ.toSurfaceModel.vertexLink v.val).V
  /-- The second cycle germ at each cycle vertex. -/
  germB : (v : {v : V // v ∈ cycleFamilyVertices base cyc Set.univ}) →
    (Φ.toSurfaceModel.vertexLink v.val).V
  /-- The arc side bit assigned to each corner at a cycle vertex. -/
  side : (v : {v : V // v ∈ cycleFamilyVertices base cyc Set.univ}) →
    {c : Φ.toSurfaceModel.Corner // Φ.toSurfaceModel.cornerVertex c = v.val} → Bool
  /-- The two cycle germs at each cycle vertex are distinct. -/
  germA_ne_germB : ∀ v, germA v ≠ germB v
  /-- `germA v` lies on a cycle edge. -/
  germA_mem : ∀ v, ((germA v).val : G.Dart).edge ∈ cycleFamilyEdges base cyc Set.univ
  /-- `germB v` lies on a cycle edge. -/
  germB_mem : ∀ v, ((germB v).val : G.Dart).edge ∈ cycleFamilyEdges base cyc Set.univ
  /-- Every cycle germ at `v` is either `germA v` or `germB v`. -/
  germ_eq_or : ∀ (v : {v : V // v ∈ cycleFamilyVertices base cyc Set.univ}) (d : G.Dart),
    d.fst = v.val → d.edge ∈ cycleFamilyEdges base cyc Set.univ →
      d = (germA v).val ∨ d = (germB v).val
  /-- Exactly one link dart at `germA v` lies on each side `s`. -/
  card_germA_side : ∀ v (s : Bool),
    Nat.card {d : (Φ.toSurfaceModel.vertexLink v.val).E //
      (Φ.toSurfaceModel.vertexLink v.val).src d = germA v ∧ side v d.1 = s} = 1
  /-- Exactly one link dart at `germB v` lies on each side `s`. -/
  card_germB_side : ∀ v (s : Bool),
    Nat.card {d : (Φ.toSurfaceModel.vertexLink v.val).E //
      (Φ.toSurfaceModel.vertexLink v.val).src d = germB v ∧ side v d.1 = s} = 1
  /-- All link darts at any non-cycle germ at `v` share the same side bit. -/
  side_eq_of_ne_germs : ∀ v (x : (Φ.toSurfaceModel.vertexLink v.val).V),
    x ≠ germA v → x ≠ germB v →
    ∀ d₁ d₂ : (Φ.toSurfaceModel.vertexLink v.val).E,
      (Φ.toSurfaceModel.vertexLink v.val).src d₁ = x →
      (Φ.toSurfaceModel.vertexLink v.val).src d₂ = x → side v d₁.1 = side v d₂.1
  /-- Every corner of side `s` at `v` is reachable from `germA v` along side-`s` corners. -/
  arc_connected : ∀ v (s : Bool)
    (c : {c : Φ.toSurfaceModel.Corner // Φ.toSurfaceModel.cornerVertex c = v.val}),
    side v c = s → ∀ ep : Bool,
      Nonempty (((Φ.toSurfaceModel.vertexLink v.val).restrict
        {d : (Φ.toSurfaceModel.vertexLink v.val).E | side v d.1 = s}
        fun _ hd ↦ hd).Path (germA v) ((Φ.toSurfaceModel.vertexLink v.val).src (c, ep)))

namespace CycleCut

variable {V : Type u} {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}}
variable {ι : Type*} [Fintype ι] {base : ι → V} {cyc : ∀ i, G.Walk (base i) (base i)}

/-- Construct a `CycleCut` from any finite family of pairwise vertex-disjoint simple cycles. -/
noncomputable def build (Φ : G.SurfaceEmbedding.{u, w})
    (hcyc : ∀ i, (cyc i).IsCycle)
    (hdisj : Pairwise fun i j ↦ Disjoint {v | v ∈ (cyc i).support} {v | v ∈ (cyc j).support}) :
    CycleCut Φ base cyc := by
  classical
  let S := Φ.toSurfaceModel
  let cv := cycleFamilyVertices base cyc Set.univ
  let ce := cycleFamilyEdges base cyc Set.univ
  have hcyc_uniq : ∀ v : cv, ∃! i : ι, v.val ∈ (cyc i).support := by
    rintro ⟨v, hv⟩
    obtain ⟨i, _, hvi⟩ := mem_cycleFamilyVertices_iff.mp hv
    exact ⟨i, hvi, fun j hvj ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) hvj hvi⟩
  have hsplit : ∀ v : cv,
      ∃ (a b : (S.vertexLink v.val).V) (side : {c : S.Corner // S.cornerVertex c = v.val} → Bool),
        a ≠ b ∧ (a.val : G.Dart).edge ∈ ce ∧ (b.val : G.Dart).edge ∈ ce ∧
        (∀ d : G.Dart, d.fst = v.val → d.edge ∈ ce → d = a.val ∨ d = b.val) ∧
        (∀ s : Bool, Nat.card {d : (S.vertexLink v.val).E //
            (S.vertexLink v.val).src d = a ∧ side d.1 = s} = 1) ∧
        (∀ s : Bool, Nat.card {d : (S.vertexLink v.val).E //
            (S.vertexLink v.val).src d = b ∧ side d.1 = s} = 1) ∧
        (∀ x : (S.vertexLink v.val).V, x ≠ a → x ≠ b →
          ∀ d₁ d₂ : (S.vertexLink v.val).E, (S.vertexLink v.val).src d₁ = x →
            (S.vertexLink v.val).src d₂ = x → side d₁.1 = side d₂.1) ∧
        (∀ (s : Bool) (c : {c : S.Corner // S.cornerVertex c = v.val}), side c = s →
          ∀ ep : Bool,
            Nonempty (((S.vertexLink v.val).restrict {d : (S.vertexLink v.val).E | side d.1 = s}
              fun _ hd ↦ hd).Path a ((S.vertexLink v.val).src (c, ep)))) := by
    intro v
    obtain ⟨i, hvi, hi_uniq⟩ := hcyc_uniq v
    obtain ⟨d₁, d₂, hne, hf₁, hf₂, _, _, he₁, he₂, hall⟩ := exists_unique_cycle_germs (hcyc i) hvi
    let a : (S.vertexLink v.val).V := ⟨d₁, hf₁⟩
    let b : (S.vertexLink v.val).V := ⟨d₂, hf₂⟩
    have hab : a ≠ b := fun h ↦ hne (congrArg Subtype.val h)
    obtain ⟨side, ha1, hb1, hint, hconn⟩ :=
      exists_link_arc_split S Φ.toSurfaceModel_isClosed v.val a b hab
    refine ⟨a, b, side, hab, mem_cycleFamilyEdges_iff.mpr ⟨i, trivial, he₁⟩,
      mem_cycleFamilyEdges_iff.mpr ⟨i, trivial, he₂⟩, ?_, ha1, hb1, hint, hconn⟩
    intro d hdf hde
    obtain ⟨j, _, hdj⟩ := mem_cycleFamilyEdges_iff.mp hde
    have hvj : v.val ∈ (cyc j).support := hdf ▸ Walk.fst_mem_support_of_mem_edges (cyc j) hdj
    have hji : j = i := hi_uniq j hvj
    subst hji
    exact hall d hdf hdj
  exact
    { isCycle := hcyc
      pairwise_disjoint := hdisj
      germA := fun v ↦ (hsplit v).choose
      germB := fun v ↦ (hsplit v).choose_spec.choose
      side := fun v ↦ (hsplit v).choose_spec.choose_spec.choose
      germA_ne_germB := fun v ↦ (hsplit v).choose_spec.choose_spec.choose_spec.1
      germA_mem := fun v ↦ (hsplit v).choose_spec.choose_spec.choose_spec.2.1
      germB_mem := fun v ↦ (hsplit v).choose_spec.choose_spec.choose_spec.2.2.1
      germ_eq_or := fun v ↦ (hsplit v).choose_spec.choose_spec.choose_spec.2.2.2.1
      card_germA_side := fun v ↦ (hsplit v).choose_spec.choose_spec.choose_spec.2.2.2.2.1
      card_germB_side := fun v ↦ (hsplit v).choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
      side_eq_of_ne_germs := fun v ↦ (hsplit v).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
      arc_connected := fun v ↦ (hsplit v).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2 }

section Operations

/-- The set of vertices lying on the cut cycle family. -/
@[expose, reducible] def cv (_ : CycleCut Φ base cyc) : Set V :=
  cycleFamilyVertices base cyc Set.univ

/-- The set of edges lying on the cut cycle family. -/
@[expose, reducible] def ce (_ : CycleCut Φ base cyc) : Set (Sym2 V) :=
  cycleFamilyEdges base cyc Set.univ

variable (K : CycleCut Φ base cyc)
include K

/-- Corners of `Φ` whose outgoing dart lies on a cycle edge. -/
abbrev CutCorner : Type w :=
  {c : Φ.toSurfaceModel.Corner // (Φ.toSurfaceModel.outgoing c).edge ∈ K.ce}

/-- Split vertices lying on the boundary of the cut surface: two copies per cycle vertex. -/
abbrev BVert : Type u := K.cv × Bool

/-- Boundary darts of the cut surface: two orientations per cut corner. -/
abbrev BDart : Type w := K.CutCorner × Bool

/-- Vertices of the cut graph: unsplit vertices plus two copies of each cycle vertex. -/
abbrev Vcut : Type u := {v : V // v ∉ K.cv} ⊕ K.BVert

/-- Darts of the cut graph: non-cycle darts plus boundary darts. -/
abbrev Ecut : Type (max u w) := {d : G.Dart // d.edge ∉ K.ce} ⊕ K.BDart

theorem side_cast {w₁ w₂ : K.cv} (hw : w₁ = w₂) (c₁ c₂ : Φ.toSurfaceModel.Corner) (hc : c₁ = c₂)
    (h₁ : Φ.toSurfaceModel.cornerVertex c₁ = w₁.val)
    (h₂ : Φ.toSurfaceModel.cornerVertex c₂ = w₂.val) :
    K.side w₁ ⟨c₁, h₁⟩ = K.side w₂ ⟨c₂, h₂⟩ := by
  subst hw; subst hc; rfl

theorem fst_mem_cv {d : G.Dart} (hd : d.edge ∈ K.ce) : d.fst ∈ K.cv := by
  obtain ⟨i, _, hi⟩ := mem_cycleFamilyEdges_iff.mp hd
  exact mem_cycleFamilyVertices_iff.mpr ⟨i, trivial, Walk.fst_mem_support_of_mem_edges (cyc i) hi⟩

theorem snd_mem_cv {d : G.Dart} (hd : d.edge ∈ K.ce) : d.snd ∈ K.cv := by
  obtain ⟨i, _, hi⟩ := mem_cycleFamilyEdges_iff.mp hd
  exact mem_cycleFamilyVertices_iff.mpr ⟨i, trivial, Walk.snd_mem_support_of_mem_edges (cyc i) hi⟩

theorem exists_noncycle_germ_side (v : K.cv) (d : G.Dart) (hd : d.fst = v.val)
    (hnot : d.edge ∉ K.ce) :
    ∃ s : Bool, ∀ e : (Φ.toSurfaceModel.vertexLink v.val).E,
      (Φ.toSurfaceModel.vertexLink v.val).src e = ⟨d, hd⟩ → K.side v e.1 = s := by
  have hna : (⟨d, hd⟩ : (Φ.toSurfaceModel.vertexLink v.val).V) ≠ K.germA v := fun h ↦
    hnot (congrArg (fun x : (Φ.toSurfaceModel.vertexLink v.val).V ↦ (x.val : G.Dart).edge) h ▸
      K.germA_mem v)
  have hnb : (⟨d, hd⟩ : (Φ.toSurfaceModel.vertexLink v.val).V) ≠ K.germB v := fun h ↦
    hnot (congrArg (fun x : (Φ.toSurfaceModel.vertexLink v.val).V ↦ (x.val : G.Dart).edge) h ▸
      K.germB_mem v)
  let d' : Φ.toSurfaceModel.graph.E := d
  have hdeg := isClosed_iff_forall_linkDegree_eq_two.mp Φ.toSurfaceModel_isClosed d'
  have hpos : 0 < Nat.card {e : (Φ.toSurfaceModel.vertexLink (Φ.toSurfaceModel.graph.src d')).E //
      ((Φ.toSurfaceModel.vertexLink (Φ.toSurfaceModel.graph.src d')).src e).val = d'} := by
    rw [← Φ.toSurfaceModel.linkDegree_def d', hdeg]; omega
  obtain ⟨⟨e₀, he₀⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  have hsrc_v : Φ.toSurfaceModel.graph.src d' = v.val := hd
  have hex_at_v : ∃ e : (Φ.toSurfaceModel.vertexLink v.val).E,
      ((Φ.toSurfaceModel.vertexLink v.val).src e).val = d' := by
    rcases v with ⟨v0, hv0⟩
    change Φ.toSurfaceModel.graph.src d' = v0 at hsrc_v
    subst hsrc_v
    exact ⟨e₀, he₀⟩
  obtain ⟨e₁, he₁⟩ := hex_at_v
  exact ⟨K.side v e₁.1, fun e he ↦
    K.side_eq_of_ne_germs v ⟨d, hd⟩ hna hnb e e₁ he (Subtype.ext he₁)⟩

/-- The unique side bit of a non-cycle germ `d` starting at `v : K.cv`. -/
noncomputable def noncycleGermSide (v : K.cv) (d : G.Dart) (hd : d.fst = v.val)
    (hnot : d.edge ∉ K.ce) : Bool :=
  (K.exists_noncycle_germ_side v d hd hnot).choose

theorem noncycleGermSide_spec (v : K.cv) (d : G.Dart) (hd : d.fst = v.val) (hnot : d.edge ∉ K.ce)
    (e : (Φ.toSurfaceModel.vertexLink v.val).E)
    (he : (Φ.toSurfaceModel.vertexLink v.val).src e = ⟨d, hd⟩) :
    K.side v e.1 = K.noncycleGermSide v d hd hnot :=
  (K.exists_noncycle_germ_side v d hd hnot).choose_spec e he

/-- The vertex of `Vcut` at which a corner `c` of `Φ` sits after cutting along `cyc`. -/
noncomputable def vOfCorner (c : Φ.toSurfaceModel.Corner) : K.Vcut := by
  classical
  exact if h : Φ.toSurfaceModel.cornerVertex c ∈ K.cv then
    .inr (⟨Φ.toSurfaceModel.cornerVertex c, h⟩,
      K.side ⟨Φ.toSurfaceModel.cornerVertex c, h⟩ ⟨c, rfl⟩)
  else
    .inl ⟨Φ.toSurfaceModel.cornerVertex c, h⟩

theorem vOfCorner_of_mem {c : Φ.toSurfaceModel.Corner} {v : K.cv}
    (hv : Φ.toSurfaceModel.cornerVertex c = v.val) :
    K.vOfCorner c = .inr (v, K.side v ⟨c, hv⟩) := by
  dsimp only [vOfCorner]
  have hmem : Φ.toSurfaceModel.cornerVertex c ∈ K.cv := hv.symm ▸ v.property
  rw [dite_eq_left hmem]
  have hv1 : (⟨Φ.toSurfaceModel.cornerVertex c, hmem⟩ : K.cv) = v := Subtype.ext hv
  exact congrArg Sum.inr (Prod.ext hv1 (K.side_cast hv1 c c rfl rfl hv))

theorem vOfCorner_of_notMem {c : Φ.toSurfaceModel.Corner}
    (h : Φ.toSurfaceModel.cornerVertex c ∉ K.cv) :
    K.vOfCorner c = .inl ⟨Φ.toSurfaceModel.cornerVertex c, h⟩ := by
  dsimp only [vOfCorner]
  exact dite_eq_right h

/-- The boundary vertex at which a boundary dart `d : K.BDart` begins. -/
def bSrc (d : K.BDart) : K.BVert :=
  match d.2 with
  | false =>
    let v : K.cv := ⟨Φ.toSurfaceModel.cornerVertex d.1.val,
      (Φ.toSurfaceModel.src_outgoing d.1.val) ▸ K.fst_mem_cv d.1.property⟩
    (v, K.side v ⟨d.1.val, rfl⟩)
  | true =>
    let v : K.cv := ⟨Φ.toSurfaceModel.cornerVertex (Φ.toSurfaceModel.nextCorner d.1.val),
      (Φ.toSurfaceModel.tgt_outgoing d.1.val) ▸ K.snd_mem_cv d.1.property⟩
    (v, K.side v ⟨Φ.toSurfaceModel.nextCorner d.1.val, rfl⟩)

/-- Reversing a boundary dart flips its `Bool` direction bit. -/
@[expose] def bRev (d : K.BDart) : K.BDart := (d.1, !d.2)

theorem bRev_def (d : K.BDart) : K.bRev d = (d.1, !d.2) := rfl

@[simp]
theorem bRev_bRev (d : K.BDart) : K.bRev (K.bRev d) = d := by
  rcases d with ⟨c, false | true⟩ <;> rfl

theorem bRev_ne (d : K.BDart) : K.bRev d ≠ d := by
  rcases d with ⟨c, false | true⟩ <;> intro h <;> exact Bool.noConfusion (congrArg Prod.snd h)

/-- The underlying `G.Dart` represented by a boundary dart `d : K.BDart`. -/
@[expose] def bDartVal (d : K.BDart) : G.Dart :=
  match d.2 with
  | false => Φ.toSurfaceModel.outgoing d.1.val
  | true => (Φ.toSurfaceModel.outgoing d.1.val).symm

@[simp]
theorem bDartVal_bRev (d : K.BDart) : K.bDartVal (K.bRev d) = (K.bDartVal d).symm := by
  rcases d with ⟨c, false | true⟩
  · rfl
  · exact (Dart.symm_symm (Φ.toSurfaceModel.outgoing c.val : G.Dart)).symm

theorem bDartVal_fst (d : K.BDart) : (K.bDartVal d).fst = (K.bSrc d).1.val := by
  rcases d with ⟨⟨c, hc⟩, false | true⟩
  · exact Φ.toSurfaceModel.src_outgoing c
  · exact Φ.toSurfaceModel.tgt_outgoing c

theorem bDartVal_edge_mem (d : K.BDart) : (K.bDartVal d).edge ∈ K.ce := by
  rcases d with ⟨⟨c, hc⟩, false | true⟩
  · exact hc
  · let dout : G.Dart := Φ.toSurfaceModel.outgoing c
    change dout.symm.edge ∈ K.ce
    rw [dout.edge_symm]; exact hc

/-- The cut one-skeleton `SerreGraph` obtained by splitting vertices in `cv` and edges in `ce`. -/
@[expose] noncomputable def cutGraph : SerreGraph.{u, max u w} where
  V := K.Vcut
  E := K.Ecut
  src := fun e ↦
    match e with
    | .inl ⟨d, hd⟩ => by
      classical
      exact if h : d.fst ∈ K.cv then .inr (⟨d.fst, h⟩, K.noncycleGermSide ⟨d.fst, h⟩ d rfl hd)
        else .inl ⟨d.fst, h⟩
    | .inr d => .inr (K.bSrc d)
  rev := fun e ↦
    match e with
    | .inl ⟨d, hd⟩ => .inl ⟨d.symm, by simpa using hd⟩
    | .inr d => .inr (K.bRev d)
  rev_rev := fun e ↦ by
    rcases e with ⟨d, hd⟩ | d
    · simp
    · exact congrArg Sum.inr (K.bRev_bRev d)
  rev_ne := fun e ↦ by
    rcases e with ⟨d, hd⟩ | d
    · intro h; exact d.symm_ne (congrArg Subtype.val (Sum.inl.inj h))
    · intro h; exact K.bRev_ne d (Sum.inr.inj h)

@[simp]
theorem cutGraph_src_inr (d : K.BDart) : K.cutGraph.src (.inr d) = .inr (K.bSrc d) := rfl

@[simp]
theorem cutGraph_rev_inr (d : K.BDart) : K.cutGraph.rev (.inr d) = .inr (K.bRev d) := rfl

/-- The lift of a corner's outgoing dart from `G.toSerreGraph` to `K.cutGraph`. -/
noncomputable def liftOut (c : Φ.toSurfaceModel.Corner) : K.cutGraph.E := by
  classical
  exact if h : (Φ.toSurfaceModel.outgoing c).edge ∈ K.ce then .inr (⟨c, h⟩, false)
  else .inl ⟨Φ.toSurfaceModel.outgoing c, h⟩

theorem liftOut_of_mem {c : Φ.toSurfaceModel.Corner}
    (h : (Φ.toSurfaceModel.outgoing c).edge ∈ K.ce) :
    K.liftOut c = .inr (⟨c, h⟩, false) := by
  dsimp only [liftOut]
  exact dite_eq_left h

theorem liftOut_of_notMem {c : Φ.toSurfaceModel.Corner}
    (h : (Φ.toSurfaceModel.outgoing c).edge ∉ K.ce) :
    K.liftOut c = .inl ⟨Φ.toSurfaceModel.outgoing c, h⟩ := by
  dsimp only [liftOut]
  exact dite_eq_right h

theorem cutGraph_src_inl_of_mem {d : G.Dart} (hd : d.edge ∉ K.ce) (hv : d.fst ∈ K.cv) :
    K.cutGraph.src (.inl ⟨d, hd⟩) = .inr (⟨d.fst, hv⟩, K.noncycleGermSide ⟨d.fst, hv⟩ d rfl hd) :=
  dite_eq_left hv

theorem cutGraph_src_inl_of_notMem {d : G.Dart} (hd : d.edge ∉ K.ce) (hv : d.fst ∉ K.cv) :
    K.cutGraph.src (.inl ⟨d, hd⟩) = .inl ⟨d.fst, hv⟩ :=
  dite_eq_right hv

theorem liftOut_src (c : Φ.toSurfaceModel.Corner) :
    K.cutGraph.src (K.liftOut c) = K.vOfCorner c := by
  classical
  let dout : G.Dart := Φ.toSurfaceModel.outgoing c
  by_cases h : dout.edge ∈ K.ce
  · rw [K.liftOut_of_mem h]
    exact (K.vOfCorner_of_mem (v := (K.bSrc (⟨c, h⟩, false)).1) rfl).symm
  · rw [K.liftOut_of_notMem h]
    have hfst : dout.fst = Φ.toSurfaceModel.cornerVertex c := Φ.toSurfaceModel.src_outgoing c
    by_cases hv : dout.fst ∈ K.cv
    · rw [K.cutGraph_src_inl_of_mem h hv]
      let v : K.cv := ⟨dout.fst, hv⟩
      rw [K.vOfCorner_of_mem (v := v) hfst.symm]
      refine congrArg Sum.inr (Prod.ext rfl ?_)
      have hspec := K.noncycleGermSide_spec v dout rfl h
        (⟨c, hfst.symm⟩, true) (Subtype.ext (Φ.toSurfaceModel.vertexLink_src_true _))
      exact hspec.symm
    · rw [K.cutGraph_src_inl_of_notMem h hv]
      have hnot : Φ.toSurfaceModel.cornerVertex c ∉ K.cv := hfst ▸ hv
      rw [K.vOfCorner_of_notMem hnot]
      exact congrArg Sum.inl (Subtype.ext hfst)

theorem liftOut_tgt (c : Φ.toSurfaceModel.Corner) :
    K.cutGraph.tgt (K.liftOut c) = K.vOfCorner (Φ.toSurfaceModel.nextCorner c) := by
  classical
  let dout : G.Dart := Φ.toSurfaceModel.outgoing c
  change K.cutGraph.src (K.cutGraph.rev (K.liftOut c)) = _
  by_cases h : dout.edge ∈ K.ce
  · rw [K.liftOut_of_mem h]
    exact (K.vOfCorner_of_mem (v := (K.bSrc (⟨c, h⟩, true)).1) rfl).symm
  · rw [K.liftOut_of_notMem h]
    have hsymm : dout.symm.edge ∉ K.ce := by rwa [dout.edge_symm]
    have hrev : K.cutGraph.rev (.inl ⟨dout, h⟩) = .inl ⟨dout.symm, hsymm⟩ := rfl
    rw [hrev]
    have hsnd : dout.symm.fst = Φ.toSurfaceModel.cornerVertex (Φ.toSurfaceModel.nextCorner c) :=
      Φ.toSurfaceModel.tgt_outgoing c
    by_cases hv : dout.symm.fst ∈ K.cv
    · rw [K.cutGraph_src_inl_of_mem hsymm hv]
      let v : K.cv := ⟨dout.symm.fst, hv⟩
      rw [K.vOfCorner_of_mem (v := v) hsnd.symm]
      refine congrArg Sum.inr (Prod.ext rfl ?_)
      have hsrc_f : (Φ.toSurfaceModel.vertexLink v.val).src
          (⟨Φ.toSurfaceModel.nextCorner c, hsnd.symm⟩, false) = ⟨dout.symm, rfl⟩ :=
        Subtype.ext ((Φ.toSurfaceModel.vertexLink_src_false _).trans
          (congrArg Dart.symm (Φ.toSurfaceModel.incoming_nextCorner c)))
      exact (K.noncycleGermSide_spec v dout.symm rfl hsymm _ hsrc_f).symm
    · rw [K.cutGraph_src_inl_of_notMem hsymm hv]
      have hnot : Φ.toSurfaceModel.cornerVertex (Φ.toSurfaceModel.nextCorner c) ∉ K.cv :=
        hsnd ▸ hv
      rw [K.vOfCorner_of_notMem hnot]
      exact congrArg Sum.inl (Subtype.ext hsnd)

/-! ### Link Dart Correspondence for Boundary Darts -/

/-- Map a boundary dart `d` starting at `(v, s)` to its corresponding link dart at `v.1` of side
`s`. -/
def bDartToLink {v : K.cv} {s : Bool} (d : K.BDart) (hd : K.bSrc d = (v, s)) :
    (Φ.toSurfaceModel.vertexLink v.val).E :=
  match d with
  | (⟨c, _⟩, false) => (⟨c, congrArg (fun p : K.BVert ↦ p.1.val) hd⟩, true)
  | (⟨c, _⟩, true) =>
    (⟨Φ.toSurfaceModel.nextCorner c, congrArg (fun p : K.BVert ↦ p.1.val) hd⟩, false)

theorem bDartToLink_snd {v : K.cv} {s : Bool} (d : K.BDart) (hd : K.bSrc d = (v, s)) :
    (K.bDartToLink d hd).2 = !(d.2) := by
  rcases d with ⟨⟨c, _⟩, false | true⟩ <;> rfl

theorem bDartToLink_corner_face {v : K.cv} {s : Bool} (d : K.BDart) (hd : K.bSrc d = (v, s)) :
    (K.bDartToLink d hd).1.val.1 = d.1.val.1 := by
  rcases d with ⟨⟨c, _⟩, false | true⟩
  · rfl
  · exact Φ.toSurfaceModel.nextCorner_fst c

theorem bDartToLink_src {v : K.cv} {s : Bool} (d : K.BDart) (hd : K.bSrc d = (v, s)) :
    ((Φ.toSurfaceModel.vertexLink v.val).src (K.bDartToLink d hd)).val = K.bDartVal d := by
  rcases d with ⟨⟨c, hc⟩, false | true⟩
  · exact Φ.toSurfaceModel.vertexLink_src_true _
  · exact (Φ.toSurfaceModel.vertexLink_src_false _).trans
      (congrArg Dart.symm (Φ.toSurfaceModel.incoming_nextCorner c))

theorem bDartToLink_side {v : K.cv} {s : Bool} (d : K.BDart) (hd : K.bSrc d = (v, s)) :
    K.side v (K.bDartToLink d hd).1 = s := by
  rcases d with ⟨⟨c, hc⟩, false | true⟩
  · have hv1 : (K.bSrc (⟨c, hc⟩, false)).1 = v := congrArg Prod.fst hd
    have hs1 : (K.bSrc (⟨c, hc⟩, false)).2 = s := congrArg Prod.snd hd
    exact (K.side_cast hv1.symm c c rfl _ rfl).trans hs1
  · have hv1 : (K.bSrc (⟨c, hc⟩, true)).1 = v := congrArg Prod.fst hd
    have hs1 : (K.bSrc (⟨c, hc⟩, true)).2 = s := congrArg Prod.snd hd
    exact (K.side_cast hv1.symm _ _ rfl _ rfl).trans hs1

theorem bDartToLink_injective {v : K.cv} {s : Bool} {x y : K.BDart}
    (hx : K.bSrc x = (v, s)) (hy : K.bSrc y = (v, s))
    (heq : K.bDartToLink x hx = K.bDartToLink y hy) : x = y := by
  rcases x with ⟨⟨cx, hcx⟩, false | true⟩ <;> rcases y with ⟨⟨cy, hcy⟩, false | true⟩
  · have hc : cx = cy := congrArg (fun e : (Φ.toSurfaceModel.vertexLink v.val).E ↦ e.1.val) heq
    subst hc; rfl
  · exact Bool.noConfusion (congrArg Prod.snd heq)
  · exact Bool.noConfusion (congrArg Prod.snd heq)
  · have hnc : Φ.toSurfaceModel.nextCorner cx = Φ.toSurfaceModel.nextCorner cy :=
      congrArg (fun e : (Φ.toSurfaceModel.vertexLink v.val).E ↦ e.1.val) heq
    have hc : cx = cy := by
      have h := congrArg Φ.toSurfaceModel.prevCorner hnc
      rwa [Φ.toSurfaceModel.prevCorner_nextCorner, Φ.toSurfaceModel.prevCorner_nextCorner] at h
    subst hc; rfl

/-- Two boundary darts starting at the same split vertex `(v, s)` with the same underlying `G.Dart`
must be equal. -/
theorem bDart_eq_of_bDartVal_eq {v : K.cv} {s : Bool} {x y : K.BDart}
    (hx : K.bSrc x = (v, s)) (hy : K.bSrc y = (v, s))
    (hval : K.bDartVal x = K.bDartVal y) : x = y := by
  let ex := K.bDartToLink x hx
  let ey := K.bDartToLink y hy
  have hsrc : (Φ.toSurfaceModel.vertexLink v.val).src ex =
      (Φ.toSurfaceModel.vertexLink v.val).src ey :=
    Subtype.ext ((K.bDartToLink_src x hx).trans (hval.trans (K.bDartToLink_src y hy).symm))
  have hCE : ((Φ.toSurfaceModel.vertexLink v.val).src ex).val.edge ∈ K.ce := by
    rw [K.bDartToLink_src x hx]; exact K.bDartVal_edge_mem x
  have heq : ex = ey := by
    rcases K.germ_eq_or v ((Φ.toSurfaceModel.vertexLink v.val).src ex).val
        ((Φ.toSurfaceModel.vertexLink v.val).src ex).property hCE with hA | hB
    · have hsub : Subsingleton {e : (Φ.toSurfaceModel.vertexLink v.val).E //
          (Φ.toSurfaceModel.vertexLink v.val).src e = K.germA v ∧ K.side v e.1 = s} :=
        (Nat.card_eq_one_iff_exists.mp (K.card_germA_side v s)).elim fun a ha ↦
          ⟨fun p q ↦ (ha p).trans (ha q).symm⟩
      exact congrArg Subtype.val (Subsingleton.elim
        (⟨ex, Subtype.ext hA, K.bDartToLink_side x hx⟩ :
          {e : (Φ.toSurfaceModel.vertexLink v.val).E //
            (Φ.toSurfaceModel.vertexLink v.val).src e = K.germA v ∧ K.side v e.1 = s})
        ⟨ey, hsrc.symm.trans (Subtype.ext hA), K.bDartToLink_side y hy⟩)
    · have hsub : Subsingleton {e : (Φ.toSurfaceModel.vertexLink v.val).E //
          (Φ.toSurfaceModel.vertexLink v.val).src e = K.germB v ∧ K.side v e.1 = s} :=
        (Nat.card_eq_one_iff_exists.mp (K.card_germB_side v s)).elim fun a ha ↦
          ⟨fun p q ↦ (ha p).trans (ha q).symm⟩
      exact congrArg Subtype.val (Subsingleton.elim
        (⟨ex, Subtype.ext hB, K.bDartToLink_side x hx⟩ :
          {e : (Φ.toSurfaceModel.vertexLink v.val).E //
            (Φ.toSurfaceModel.vertexLink v.val).src e = K.germB v ∧ K.side v e.1 = s})
        ⟨ey, hsrc.symm.trans (Subtype.ext hB), K.bDartToLink_side y hy⟩)
  exact K.bDartToLink_injective hx hy heq

/-- Every split vertex `(v, s)` has exactly two boundary darts starting at it (one on `germA v`,
one on `germB v`). -/
theorem exists_bDart_pair (u : K.BVert) :
    ∃ d₁ d₂ : K.BDart, d₁ ≠ d₂ ∧ K.bSrc d₁ = u ∧ K.bSrc d₂ = u ∧
      ∀ d : K.BDart, K.bSrc d = u → d = d₁ ∨ d = d₂ := by
  rcases u with ⟨v, s⟩
  have hlink_to_b : ∀ (g : (Φ.toSurfaceModel.vertexLink v.val).V),
      ((g.val : G.Dart).edge ∈ K.ce) →
      (Nat.card {e : (Φ.toSurfaceModel.vertexLink v.val).E //
          (Φ.toSurfaceModel.vertexLink v.val).src e = g ∧ K.side v e.1 = s} = 1) →
      ∃ d : K.BDart, K.bSrc d = (v, s) ∧ K.bDartVal d = g.val := by
    intro g hg hcard1
    obtain ⟨⟨⟨⟨c, hc⟩, false | true⟩, he_src, he_side⟩, _⟩ := Nat.card_eq_one_iff_exists.mp hcard1
    · have hinc : (Φ.toSurfaceModel.incoming c : G.Dart).symm = g.val :=
        (Φ.toSurfaceModel.vertexLink_src_false ⟨c, hc⟩).symm.trans (congrArg Subtype.val he_src)
      let dinc : G.Dart := Φ.toSurfaceModel.incoming c
      have hprev_out : (Φ.toSurfaceModel.outgoing (Φ.toSurfaceModel.prevCorner c) : G.Dart) =
          (g.val : G.Dart).symm := by
        have h1 : (Φ.toSurfaceModel.outgoing (Φ.toSurfaceModel.prevCorner c) : G.Dart) = dinc :=
          (Φ.toSurfaceModel.incoming_eq_outgoing_prevCorner c).symm
        exact h1.trans ((Dart.symm_symm dinc).symm.trans (congrArg Dart.symm hinc))
      have hprev_CE : (Φ.toSurfaceModel.outgoing (Φ.toSurfaceModel.prevCorner c)).edge ∈ K.ce := by
        let dg : G.Dart := g.val
        change (Φ.toSurfaceModel.outgoing (Φ.toSurfaceModel.prevCorner c) : G.Dart).edge ∈ K.ce
        rw [hprev_out]
        exact (dg.edge_symm).symm ▸ hg
      refine ⟨(⟨Φ.toSurfaceModel.prevCorner c, hprev_CE⟩, true), ?_, ?_⟩
      · have hnc : Φ.toSurfaceModel.nextCorner (Φ.toSurfaceModel.prevCorner c) = c :=
          Φ.toSurfaceModel.nextCorner_prevCorner c
        have hv1 : (K.bSrc (⟨Φ.toSurfaceModel.prevCorner c, hprev_CE⟩, true)).1 = v :=
          Subtype.ext (by change Φ.toSurfaceModel.cornerVertex _ = v.val; rw [hnc]; exact hc)
        exact Prod.ext hv1 ((K.side_cast hv1 _ _ hnc rfl hc).trans he_side)
      · change (Φ.toSurfaceModel.outgoing (Φ.toSurfaceModel.prevCorner c) : G.Dart).symm = g.val
        rw [hprev_out]
        exact Dart.symm_symm (g.val : G.Dart)
    · have hout : Φ.toSurfaceModel.outgoing c = g.val :=
        (Φ.toSurfaceModel.vertexLink_src_true ⟨c, hc⟩).symm.trans (congrArg Subtype.val he_src)
      have hc_CE : (Φ.toSurfaceModel.outgoing c).edge ∈ K.ce := hout.symm ▸ hg
      refine ⟨(⟨c, hc_CE⟩, false), ?_, hout⟩
      have hv1 : (K.bSrc (⟨c, hc_CE⟩, false)).1 = v := Subtype.ext hc
      exact Prod.ext hv1 ((K.side_cast hv1 c c rfl rfl hc).trans he_side)
  obtain ⟨d₁, hd₁_src, hd₁_g⟩ := hlink_to_b (K.germA v) (K.germA_mem v) (K.card_germA_side v s)
  obtain ⟨d₂, hd₂_src, hd₂_g⟩ := hlink_to_b (K.germB v) (K.germB_mem v) (K.card_germB_side v s)
  have hd_ne : d₁ ≠ d₂ := fun h ↦
    K.germA_ne_germB v (Subtype.ext (hd₁_g.symm.trans (h ▸ hd₂_g)))
  refine ⟨d₁, d₂, hd_ne, hd₁_src, hd₂_src, fun d hd ↦ ?_⟩
  rcases K.germ_eq_or v (K.bDartVal d)
      ((K.bDartVal_fst d).trans (congrArg (fun p : K.BVert ↦ p.1.val) hd))
      (K.bDartVal_edge_mem d) with hA | hB
  · exact .inl (K.bDart_eq_of_bDartVal_eq hd hd₁_src (hA.trans hd₁_g.symm))
  · exact .inr (K.bDart_eq_of_bDartVal_eq hd hd₂_src (hB.trans hd₂_g.symm))

/-! ### Boundary Partner Involution, Step Permutation, and Boundary Components -/

theorem existsUnique_bPartner (d : K.BDart) :
    ∃! d' : K.BDart, d' ≠ d ∧ K.bSrc d' = K.bSrc d := by
  obtain ⟨d₁, d₂, hne, h1, h2, hall⟩ := K.exists_bDart_pair (K.bSrc d)
  rcases hall d rfl with rfl | rfl
  · refine ⟨d₂, ⟨hne.symm, h2.trans h1.symm⟩, fun x ⟨hxne, hxs⟩ ↦ ?_⟩
    rcases hall x (hxs.trans h1) with rfl | rfl
    · exact (hxne rfl).elim
    · rfl
  · refine ⟨d₁, ⟨hne, h1.trans h2.symm⟩, fun x ⟨hxne, hxs⟩ ↦ ?_⟩
    rcases hall x (hxs.trans h2) with rfl | rfl
    · rfl
    · exact (hxne rfl).elim

/-- The unique other boundary dart starting at the same split vertex as `d`. -/
noncomputable def bPartner (d : K.BDart) : K.BDart :=
  (K.existsUnique_bPartner d).choose

theorem bPartner_ne (d : K.BDart) : K.bPartner d ≠ d :=
  (K.existsUnique_bPartner d).choose_spec.1.1

theorem bSrc_bPartner (d : K.BDart) : K.bSrc (K.bPartner d) = K.bSrc d :=
  (K.existsUnique_bPartner d).choose_spec.1.2

@[simp]
theorem bPartner_bPartner (d : K.BDart) : K.bPartner (K.bPartner d) = d :=
  ((K.existsUnique_bPartner (K.bPartner d)).choose_spec.2 d
    ⟨(K.bPartner_ne d).symm, (K.bSrc_bPartner d).symm⟩).symm

/-- Advancing one step along a boundary circle of the cut surface: `d ↦ bPartner (bRev d)`. -/
@[expose] noncomputable def bStep : Equiv.Perm K.BDart where
  toFun := fun d ↦ K.bPartner (K.bRev d)
  invFun := fun d ↦ K.bRev (K.bPartner d)
  left_inv := fun d ↦ by dsimp only; rw [K.bPartner_bPartner, K.bRev_bRev]
  right_inv := fun d ↦ by dsimp only; rw [K.bRev_bRev, K.bPartner_bPartner]

theorem bStep_apply (d : K.BDart) : K.bStep d = K.bPartner (K.bRev d) := rfl

theorem bStep_inv_bRev (d : K.BDart) : K.bStep⁻¹ (K.bRev d) = K.bRev (K.bStep d) := by
  apply K.bStep.injective
  have hinv : K.bStep (K.bStep⁻¹ (K.bRev d)) = K.bRev d := by
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  rw [hinv, bStep_apply, bStep_apply, K.bRev_bRev, K.bPartner_bPartner]

theorem bRev_bStep_zpow (k : ℤ) (d : K.BDart) :
    K.bRev ((K.bStep ^ k) d) = (K.bStep ^ (-k)) (K.bRev d) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [show (m : ℤ) + 1 = 1 + (m : ℤ) by omega, zpow_add, zpow_one, Equiv.Perm.mul_apply,
      ← K.bStep_inv_bRev, ih, show -(1 + (m : ℤ)) = (-1 : ℤ) + -(m : ℤ) by omega,
      zpow_add, Equiv.Perm.mul_apply, zpow_neg_one]
  | pred m ih =>
    rw [show -(m : ℤ) - 1 = (-1 : ℤ) + -(m : ℤ) by omega, zpow_add, zpow_neg_one,
      Equiv.Perm.mul_apply]
    have h1 : K.bRev (K.bStep⁻¹ ((K.bStep ^ (-(m : ℤ))) d)) =
        K.bStep (K.bRev ((K.bStep ^ (-(m : ℤ))) d)) := by
      apply K.bStep⁻¹.injective
      have hinv : K.bStep⁻¹ (K.bStep (K.bRev ((K.bStep ^ (-(m : ℤ))) d))) =
          K.bRev ((K.bStep ^ (-(m : ℤ))) d) := by
        rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
      rw [hinv, K.bStep_inv_bRev]
      have hinv2 : K.bStep (K.bStep⁻¹ ((K.bStep ^ (-(m : ℤ))) d)) = (K.bStep ^ (-(m : ℤ))) d := by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      rw [hinv2]
    rw [h1, ih, neg_neg, show -((-1 : ℤ) + -(m : ℤ)) = (1 : ℤ) + (m : ℤ) by omega, zpow_add,
      Equiv.Perm.mul_apply, zpow_one]

theorem not_bStep_sameCycle_bRev (d : K.BDart) :
    ¬ Equiv.Perm.SameCycle K.bStep d (K.bRev d) := by
  rintro ⟨k, hk⟩
  rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hfix : K.bRev ((K.bStep ^ m) d) = (K.bStep ^ m) d := by
      rw [K.bRev_bStep_zpow, ← hk, ← Equiv.Perm.mul_apply, ← zpow_add, show -m + k = m by omega]
    exact K.bRev_ne _ hfix
  · have hstep : K.bPartner (K.bRev ((K.bStep ^ m) d)) = K.bRev ((K.bStep ^ m) d) := by
      have h1 : K.bRev ((K.bStep ^ m) d) = K.bStep ((K.bStep ^ m) d) := by
        rw [K.bRev_bStep_zpow, ← hk, ← Equiv.Perm.mul_apply, ← zpow_add,
          show -m + k = 1 + m by omega, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact h1.symm
    exact K.bPartner_ne (K.bRev ((K.bStep ^ m) d)) hstep

/-- Equivalence relation identifying boundary darts on the same boundary circle (either
orientation). -/
@[expose] def bCompSetoid : Setoid K.BDart where
  r := fun d₁ d₂ ↦ Equiv.Perm.SameCycle K.bStep d₁ d₂ ∨ Equiv.Perm.SameCycle K.bStep (K.bRev d₁) d₂
  iseqv :=
    { refl := fun d ↦ .inl (Equiv.Perm.SameCycle.refl _ _)
      symm := by
        rintro x y (h | ⟨k, hk⟩)
        · exact .inl h.symm
        · right; refine ⟨k, ?_⟩
          have h1 := congrArg K.bRev hk
          rw [K.bRev_bStep_zpow, K.bRev_bRev] at h1
          have h2 := congrArg (K.bStep ^ k) h1
          rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
            Equiv.Perm.one_apply] at h2
          exact h2.symm
      trans := by
        rintro x y z (h1 | ⟨k1, hk1⟩) (h2 | ⟨k2, hk2⟩)
        · exact .inl (h1.trans h2)
        · obtain ⟨k1, rfl⟩ := h1
          right; refine ⟨k2 - k1, ?_⟩
          rw [← hk2, K.bRev_bStep_zpow, ← Equiv.Perm.mul_apply, ← zpow_add, sub_eq_add_neg]
        · obtain ⟨k2, rfl⟩ := h2
          right; exact ⟨k2 + k1, by rw [zpow_add, Equiv.Perm.mul_apply, hk1]⟩
        · left; refine ⟨k2 - k1, ?_⟩
          rw [← hk2, ← hk1, K.bRev_bStep_zpow, K.bRev_bRev, ← Equiv.Perm.mul_apply, ← zpow_add,
            sub_eq_add_neg] }

/-- The finite type of boundary components (circles) of the cut surface. -/
@[expose] def BComp : Type w := Quotient K.bCompSetoid

instance : Finite K.BDart := by
  have _ : Finite Φ.toSurfaceModel.Corner := inferInstance
  exact inferInstanceAs (Finite (K.CutCorner × Bool))

instance : Finite K.BComp := Quotient.finite _

/-- Chosen representative boundary dart on each boundary component `q : K.BComp`. -/
noncomputable def repB (q : K.BComp) : K.BDart := Quotient.out q

/-- Number of edges around boundary component `q : K.BComp`. -/
noncomputable def lenB (q : K.BComp) : ℕ := Function.minimalPeriod K.bStep (K.repB q)

theorem lenB_def (q : K.BComp) : K.lenB q = Function.minimalPeriod K.bStep (K.repB q) := (rfl)

theorem bStep_pow_eq_iterate (m : ℕ) (d : K.BDart) : (K.bStep ^ m) d = K.bStep^[m] d := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]

theorem lenB_pos (q : K.BComp) : 0 < K.lenB q := by
  classical
  have _ : Fintype K.BDart := Fintype.ofFinite K.BDart
  refine Function.minimalPeriod_pos_of_mem_periodicPts ⟨orderOf K.bStep, orderOf_pos K.bStep, ?_⟩
  change (K.bStep^[orderOf K.bStep]) (K.repB q) = K.repB q
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]

/-- Every boundary dart (up to reversal) appears on a unique side of a unique cap face. -/
theorem existsUnique_capSide (d : K.BDart) :
    ∃! p : Σ q : K.BComp, Fin (K.lenB q),
      (K.bStep ^ (p.2 : ℕ)) (K.repB p.1) = d ∨
      (K.bStep ^ (p.2 : ℕ)) (K.repB p.1) = K.bRev d := by
  classical
  have _ : Fintype K.BDart := Fintype.ofFinite K.BDart
  let q : K.BComp := Quotient.mk K.bCompSetoid d
  have hrel : K.bCompSetoid.r (K.repB q) d := Quotient.exact (Quotient.out_eq q)
  have hex_k : ∀ {x y : K.BDart}, Equiv.Perm.SameCycle K.bStep x y →
      ∃ k : Fin (Function.minimalPeriod K.bStep x), (K.bStep ^ (k : ℕ)) x = y := by
    intro x y ⟨z, hz⟩
    set n := Function.minimalPeriod K.bStep x
    have hn : 0 < n :=
      Function.minimalPeriod_pos_of_mem_periodicPts ⟨orderOf K.bStep, orderOf_pos K.bStep, by
        change (K.bStep^[orderOf K.bStep]) x = x
        rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]⟩
    have hper : (K.bStep ^ (n : ℤ)) x = x := by
      rw [zpow_natCast, K.bStep_pow_eq_iterate]; exact Function.iterate_minimalPeriod
    have hper_mul : ∀ m : ℤ, (K.bStep ^ (m * (n : ℤ))) x = x := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ a ih => rw [add_mul, one_mul, zpow_add, Equiv.Perm.mul_apply, hper, ih]
      | pred a ih =>
        rw [sub_mul, one_mul, zpow_sub, Equiv.Perm.mul_apply]
        have hinv : (K.bStep ^ (-(n : ℤ))) x = x := by
          apply (K.bStep ^ (n : ℤ)).injective
          rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
            Equiv.Perm.one_apply, hper]
        rw [show (K.bStep ^ (n : ℤ))⁻¹ x = (K.bStep ^ (-(n : ℤ))) x from by rw [zpow_neg],
          hinv, ih]
    let r : ℕ := (z % (n : ℤ)).toNat
    have hr_lt : r < n := by
      have h1 : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z (by omega)
      have h2 : z % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos z (by omega)
      omega
    refine ⟨⟨r, hr_lt⟩, ?_⟩
    have hdiv : z = (r : ℤ) + (z / (n : ℤ)) * (n : ℤ) := by
      have h1 : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z (by omega)
      have h2 := Int.emod_add_mul_ediv z (n : ℤ)
      rw [Int.toNat_of_nonneg h1, mul_comm]; exact h2.symm
    rw [← hz, hdiv, zpow_add, Equiv.Perm.mul_apply, hper_mul, zpow_natCast]
  have huniq_k : ∀ (q' : K.BComp) {k₁ k₂ : Fin (K.lenB q')},
      (K.bStep ^ (k₁ : ℕ)) (K.repB q') = (K.bStep ^ (k₂ : ℕ)) (K.repB q') → k₁ = k₂ := by
    intro q' k₁ k₂ h
    by_contra hne
    have hval_ne : (k₁ : ℕ) ≠ (k₂ : ℕ) := fun hv ↦ hne (Fin.ext hv)
    have hdiff : ∀ {i j : ℕ}, i < j → j < K.lenB q' →
        (K.bStep ^ i) (K.repB q') = (K.bStep ^ j) (K.repB q') → False := by
      intro i j hij hjn heq
      have hji : (K.bStep ^ (j - i)) (K.repB q') = K.repB q' := by
        apply (K.bStep ^ i).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega]
        exact heq.symm
      have hper : Function.IsPeriodicPt K.bStep (j - i) (K.repB q') := by
        change (K.bStep^[j - i]) (K.repB q') = K.repB q'; rwa [← K.bStep_pow_eq_iterate]
      have hle : K.lenB q' ≤ j - i := Function.IsPeriodicPt.minimalPeriod_le (by omega) hper
      omega
    rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact hdiff hlt k₂.isLt h
    · exact hdiff hgt k₁.isLt h.symm
  have hex : ∃ k : Fin (K.lenB q),
      (K.bStep ^ (k : ℕ)) (K.repB q) = d ∨ (K.bStep ^ (k : ℕ)) (K.repB q) = K.bRev d := by
    rcases hrel with hsame | ⟨z, hz⟩
    · obtain ⟨k, hk⟩ := hex_k hsame; exact ⟨k, .inl hk⟩
    · have hsame' : Equiv.Perm.SameCycle K.bStep (K.repB q) (K.bRev d) := by
        refine ⟨-z, ?_⟩
        have h1 := congrArg K.bRev hz
        rwa [K.bRev_bStep_zpow, K.bRev_bRev] at h1
      obtain ⟨k, hk⟩ := hex_k hsame'; exact ⟨k, .inr hk⟩
  obtain ⟨k, hk⟩ := hex
  refine ⟨⟨q, k⟩, hk, fun ⟨q', k'⟩ hk' ↦ ?_⟩
  have hq'_eq : q' = q := by
    rw [← Quotient.out_eq q']
    apply Quotient.sound
    rcases hk' with h1 | h1
    · exact .inl ⟨(k' : ℤ), by rw [zpow_natCast]; exact h1⟩
    · right; refine ⟨-(k' : ℤ), ?_⟩
      have h2 := congrArg K.bRev h1
      change K.bRev ((K.bStep ^ (k' : ℕ)) (K.repB q')) = K.bRev (K.bRev d) at h2
      rw [← zpow_natCast, K.bRev_bStep_zpow, K.bRev_bRev] at h2
      exact h2
  subst hq'_eq
  have hk_eq : k' = k := by
    rcases hk with h1 | h1 <;> rcases hk' with h2 | h2
    · exact huniq_k q (h2.trans h1.symm)
    · exfalso
      have hs1 : Equiv.Perm.SameCycle K.bStep (K.repB q) d :=
          ⟨k.val, by rw [zpow_natCast]; exact h1⟩
      have hs2 : Equiv.Perm.SameCycle K.bStep (K.repB q) (K.bRev d) :=
        ⟨k'.val, by rw [zpow_natCast]; exact h2⟩
      exact K.not_bStep_sameCycle_bRev d (hs1.symm.trans hs2)
    · exfalso
      have hs1 : Equiv.Perm.SameCycle K.bStep (K.repB q) d :=
          ⟨k'.val, by rw [zpow_natCast]; exact h2⟩
      have hs2 : Equiv.Perm.SameCycle K.bStep (K.repB q) (K.bRev d) :=
        ⟨k.val, by rw [zpow_natCast]; exact h1⟩
      exact K.not_bStep_sameCycle_bRev d (hs1.symm.trans hs2)
    · exact huniq_k q (h2.trans h1.symm)
  exact Sigma.ext rfl (heq_of_eq hk_eq)

end Operations

end CycleCut

end SimpleGraph.SurfaceEmbedding
