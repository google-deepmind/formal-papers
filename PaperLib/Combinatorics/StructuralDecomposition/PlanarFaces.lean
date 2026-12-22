module

public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import PaperLib.Topology.Path.Arc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.JordanCurve.Path

/-!
# Planar Faces and Edge-Insertion Topology for Planar Graph Drawings

This module develops the topological face theory of planar drawings `(ν, γ)` of finite simple
graphs in `ℂ`: the compact drawing trace `SimpleGraph.planarDrawingSet`, unoriented open edge
interiors `SimpleGraph.edgeInterior`, planar faces `SimpleGraph.faceSet`, and the exact behavior
of faces under deleting a single edge:

* Deleting a **bridge edge** leaves the set of complementary connected components in bijection
  (`SimpleGraph.IsPlanarDrawing.bridge_face_equiv`), proved via two applications of Janiszewski's
  separation theorem (`TauCeti.janiszewski`) together with emptiness of the interior of a simple
  arc in `ℂ`.
* Deleting a **cycle edge** (non-bridge) merges two distinct faces into one and leaves every other
  face unchanged, while simultaneously proving that the edge interior meets the frontier of
  precisely those two faces (`SimpleGraph.IsPlanarDrawing.cycle_edge_faces`), proved via the
  Schoenflies theorem (`TauCeti.IsJordanCurve.exists_homeomorph_image_sphere`) and local open
  polar boxes on the unit circle.

## Main declarations

* `SimpleGraph.planarDrawingSet`, `SimpleGraph.planarDrawingSet_def`,
  `SimpleGraph.mem_planarDrawingSet_iff`, `SimpleGraph.isCompact_planarDrawingSet`,
  `SimpleGraph.planarDrawingSet_mono`: the compact trace of a planar drawing in `ℂ`.
* `SimpleGraph.edgeInterior`, `SimpleGraph.edgeInterior_def`,
  `SimpleGraph.IsPlanarDrawing.edgeInterior_mk`: unoriented open edge interior in a planar drawing.
* `SimpleGraph.faceSet`, `SimpleGraph.faceSet_def`, `SimpleGraph.faceSet_mk`,
  `SimpleGraph.exists_faceSet_eq_connectedComponentIn`, `SimpleGraph.isOpen_faceSet`,
  `SimpleGraph.nonempty_faceSet`, `SimpleGraph.faceSet_subset_compl`,
  `SimpleGraph.frontier_faceSet_subset`, `SimpleGraph.faceSet_injective`: planar faces as open
  connected components of the complement of a closed set in `ℂ`.
* `SimpleGraph.IsPlanarDrawing.bridge_face_equiv`: deleting a bridge edge induces a bijection on
  complementary connected components.
* `SimpleGraph.IsPlanarDrawing.cycle_edge_faces`: deleting a non-bridge edge merges exactly two
  distinct faces and those two faces are precisely the faces whose frontier meets the edge
  interior.
-/

public section

namespace SimpleGraph

open Complex Function Metric Set Topology

/-! ### 1. Planar drawing traces, edge interiors, and faces -/

section DrawingTrace

variable {V : Type*}

/-- The trace in `ℂ` of a topological planar drawing `(ν, γ)` of `G`: the union of all placed
vertices `ν v` and all closed edge-arc traces `Set.range (γ h)`. -/
@[expose]
def planarDrawingSet (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Set ℂ :=
  range ν ∪ ⋃ (u : V) (v : V) (h : G.Adj u v), range (γ h)

/-- Explicit unfolding of `SimpleGraph.planarDrawingSet`. -/
theorem planarDrawingSet_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    planarDrawingSet G ν γ = range ν ∪ ⋃ (u : V) (v : V) (h : G.Adj u v), range (γ h) :=
  rfl

/-- Membership characterization for `SimpleGraph.planarDrawingSet`. -/
@[simp]
theorem mem_planarDrawingSet_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {z : ℂ} :
    z ∈ planarDrawingSet G ν γ ↔
      (∃ v : V, ν v = z) ∨ ∃ (u v : V) (h : G.Adj u v), z ∈ range (γ h) := by
  simp [planarDrawingSet_def]

/-- The trace of a planar drawing on a subset `S ⊆ V` of vertices and edges with both endpoints
in `S`. -/
private def drawingSetOn (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (S : Set V) : Set ℂ :=
  (ν '' S) ∪ ⋃ (u : V) (v : V) (_ : u ∈ S) (_ : v ∈ S) (h : G.Adj u v), range (γ h)

private lemma mem_drawingSetOn_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {S : Set V} {z : ℂ} :
    z ∈ drawingSetOn G ν γ S ↔
      (∃ v ∈ S, ν v = z) ∨
        ∃ (u v : V), u ∈ S ∧ v ∈ S ∧ ∃ h : G.Adj u v, z ∈ range (γ h) := by
  simp only [drawingSetOn, mem_union, mem_image, mem_iUnion, exists_prop]

private lemma isCompact_drawingSetOn [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (S : Set V) :
    IsCompact (drawingSetOn G ν γ S) := by
  refine ((Set.toFinite S).image ν).isCompact.union ?_
  refine isCompact_iUnion fun u ↦ isCompact_iUnion fun v ↦ ?_
  refine isCompact_iUnion fun _ ↦ isCompact_iUnion fun _ ↦ isCompact_iUnion fun h ↦ ?_
  exact isCompact_range (γ h).continuous

/-- The trace of a topological planar drawing of a finite simple graph in `ℂ` is compact. -/
theorem isCompact_planarDrawingSet [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    IsCompact (planarDrawingSet G ν γ) := by
  refine (Set.finite_range ν).isCompact.union ?_
  refine isCompact_iUnion fun u ↦ isCompact_iUnion fun v ↦ isCompact_iUnion fun h ↦ ?_
  exact isCompact_range (γ h).continuous

/-- Restricting a planar drawing to a spanning subgraph `H ≤ G` shrinks its drawing trace. -/
theorem planarDrawingSet_mono {H G : SimpleGraph V} (hle : H ≤ G) {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    planarDrawingSet H ν (fun _ _ h ↦ γ (hle h)) ⊆ planarDrawingSet G ν γ := by
  intro z hz
  rw [mem_planarDrawingSet_iff] at hz ⊢
  rcases hz with h | ⟨u, v, h, hz⟩
  · exact Or.inl h
  · exact Or.inr ⟨u, v, hle h, hz⟩

private lemma planarDrawingSet_eq_union_range_edge {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v : V} (h : G.Adj u v) :
    planarDrawingSet G ν γ =
      planarDrawingSet (G.deleteEdges {s(u, v)}) ν (fun _ _ h' ↦ γ (deleteEdges_le _ h')) ∪
        range (γ h) := by
  ext z
  simp only [mem_union, mem_planarDrawingSet_iff]
  constructor
  · rintro (hv | ⟨a, b, hab, hz⟩)
    · exact Or.inl (Or.inl hv)
    · by_cases heq : s(a, b) = s(u, v)
      · right
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hz
        · rwa [← hD.range_symm h]
      · left
        exact Or.inr ⟨a, b, deleteEdges_adj.mpr ⟨hab, heq⟩, hz⟩
  · rintro ((hv | ⟨a, b, hab, hz⟩) | hz)
    · exact Or.inl hv
    · exact Or.inr ⟨a, b, deleteEdges_le _ hab, hz⟩
    · exact Or.inr ⟨u, v, h, hz⟩

private lemma disjoint_planarDrawingSet_deleteEdges_image_Ioo {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v : V} (h : G.Adj u v) :
    Disjoint
      (planarDrawingSet (G.deleteEdges {s(u, v)}) ν (fun _ _ h' ↦ γ (deleteEdges_le _ h')))
      (γ h '' Ioo (0 : unitInterval) 1) := by
  refine Set.disjoint_left.mpr fun z hzH hzIoo ↦ ?_
  rw [mem_planarDrawingSet_iff] at hzH
  rcases hzH with ⟨w, rfl⟩ | ⟨a, b, hab, hz_ab⟩
  · exact hD.vertex_notMem_image_Ioo h w hzIoo
  · have hne : s(u, v) ≠ s(a, b) := Ne.symm (deleteEdges_adj.mp hab).2
    exact Set.disjoint_left.mp (hD.disjoint_image_Ioo_range_of_ne h (deleteEdges_le _ hab) hne)
      hzIoo hz_ab

private lemma planarDrawingSet_eq_union_image_Ioo {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v : V} (h : G.Adj u v) :
    planarDrawingSet G ν γ =
      planarDrawingSet (G.deleteEdges {s(u, v)}) ν (fun _ _ h' ↦ γ (deleteEdges_le _ h')) ∪
        (γ h '' Ioo (0 : unitInterval) 1) := by
  rw [planarDrawingSet_eq_union_range_edge hD h]
  refine Subset.antisymm (union_subset subset_union_left fun z hz ↦ ?_)
    (union_subset subset_union_left ((image_subset_range _ _).trans subset_union_right))
  by_cases hzu : z = ν u
  · exact Or.inl (mem_planarDrawingSet_iff.mpr (Or.inl ⟨u, hzu.symm⟩))
  · by_cases hzv : z = ν v
    · exact Or.inl (mem_planarDrawingSet_iff.mpr (Or.inl ⟨v, hzv.symm⟩))
    · right
      rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_arc h)]
      exact ⟨hz, fun hm ↦ hm.elim hzu hzv⟩

private lemma range_walkPath_subset_planarDrawingSet {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    ∀ {u v : V} (p : G.Walk u v), range (walkPath γ p) ⊆ planarDrawingSet G ν γ
  | u, _, .nil => by
    rw [walkPath_nil, _root_.Path.refl_range]
    rintro z rfl
    exact mem_planarDrawingSet_iff.mpr (Or.inl ⟨u, rfl⟩)
  | u, v, .cons h .nil => by
    rw [walkPath_cons_nil]
    intro z hz
    exact mem_planarDrawingSet_iff.mpr (Or.inr ⟨u, v, h, hz⟩)
  | u, _, .cons h (.cons h' q) => by
    rw [walkPath_cons_cons, _root_.Path.trans_range]
    refine union_subset (fun z hz ↦ mem_planarDrawingSet_iff.mpr (Or.inr ⟨u, _, h, hz⟩))
      (range_walkPath_subset_planarDrawingSet (.cons h' q))

private lemma planarDrawingSet_eq_drawingSetOn_union {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {S : Set V}
    (hS : ∀ ⦃a b : V⦄, G.Adj a b → (a ∈ S ↔ b ∈ S)) :
    planarDrawingSet G ν γ = drawingSetOn G ν γ S ∪ drawingSetOn G ν γ Sᶜ := by
  ext z
  simp only [mem_union, mem_planarDrawingSet_iff, mem_drawingSetOn_iff, mem_compl_iff]
  constructor
  · rintro (⟨v, rfl⟩ | ⟨a, b, hab, hz⟩)
    · by_cases hv : v ∈ S
      · exact Or.inl (Or.inl ⟨v, hv, rfl⟩)
      · exact Or.inr (Or.inl ⟨v, hv, rfl⟩)
    · by_cases ha : a ∈ S
      · exact Or.inl (Or.inr ⟨a, b, ha, (hS hab).mp ha, hab, hz⟩)
      · exact Or.inr (Or.inr ⟨a, b, ha, fun hb ↦ ha ((hS hab).mpr hb), hab, hz⟩)
  · rintro ((⟨v, _, rfl⟩ | ⟨a, b, _, _, hab, hz⟩) | (⟨v, _, rfl⟩ | ⟨a, b, _, _, hab, hz⟩))
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr ⟨a, b, hab, hz⟩
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr ⟨a, b, hab, hz⟩

private lemma disjoint_drawingSetOn_compl {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    (S : Set V) :
    Disjoint (drawingSetOn G ν γ S) (drawingSetOn G ν γ Sᶜ) := by
  refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
  rw [mem_drawingSetOn_iff] at hz1 hz2
  rcases hz1 with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, hab, hz1⟩
  · rcases hz2 with ⟨c, hc, heq⟩ | ⟨c, d, hc, hd, hcd, hz2⟩
    · exact hc (hD.injective_vertex heq ▸ ha)
    · by_cases hac : a = c
      · exact hc (hac ▸ ha)
      · by_cases had : a = d
        · exact hd (had ▸ ha)
        · exact hD.vertex_notMem_range hcd hac had hz2
  · rcases hz2 with ⟨c, hc, rfl⟩ | ⟨c, d, hc, hd, hcd, hz2⟩
    · by_cases hca : c = a
      · exact hc (hca ▸ ha)
      · by_cases hcb : c = b
        · exact hc (hcb ▸ hb)
        · exact hD.vertex_notMem_range hab hca hcb hz1
    · have hdisj : Disjoint ({a, b} : Set V) {c, d} := by
        refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
        rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
        · exact hc ha
        · exact hd ha
        · exact hc hb
        · exact hd hb
      exact Set.disjoint_left.mp (hD.disjoint_range_of_disjoint_pair hab hcd hdisj) hz1 hz2

/-- Open edge interior of an unoriented edge `e : Sym2 V` in a planar drawing. -/
@[expose]
def edgeInterior {G : SimpleGraph V} {ν : V → ℂ}
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (e : Sym2 V) : Set ℂ :=
  ⋃ (u : V) (v : V) (h : G.Adj u v) (_ : s(u, v) = e), γ h '' Ioo (0 : unitInterval) 1

/-- Explicit unfolding of `SimpleGraph.edgeInterior`. -/
theorem edgeInterior_def {G : SimpleGraph V} {ν : V → ℂ}
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (e : Sym2 V) :
    edgeInterior γ e =
      ⋃ (u : V) (v : V) (h : G.Adj u v) (_ : s(u, v) = e), γ h '' Ioo (0 : unitInterval) 1 :=
  rfl

/-- On an oriented adjacency `h : G.Adj u v`, `edgeInterior γ s(u, v)` coincides with the open
arc interior `γ h '' Set.Ioo 0 1`. -/
theorem IsPlanarDrawing.edgeInterior_mk {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v : V} (h : G.Adj u v) :
    edgeInterior γ s(u, v) = γ h '' Ioo (0 : unitInterval) 1 := by
  ext z
  simp only [edgeInterior, mem_iUnion]
  constructor
  · rintro ⟨a, b, hab, heq, hz⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hz
    · rwa [← hD.image_Ioo_symm h]
  · intro hz
    exact ⟨u, v, h, rfl, hz⟩

/-- The planar face (subset of `ℂ`) corresponding to a connected component `f` of `Dᶜ`. -/
@[expose]
noncomputable def faceSet (D : Set ℂ) (f : ConnectedComponents ↥Dᶜ) : Set ℂ :=
  Subtype.val '' (ConnectedComponents.mk ⁻¹' {f})

/-- Explicit unfolding of `SimpleGraph.faceSet`. -/
theorem faceSet_def (D : Set ℂ) (f : ConnectedComponents ↥Dᶜ) :
    faceSet D f = Subtype.val '' (ConnectedComponents.mk ⁻¹' {f}) :=
  rfl

/-- The face indexed by the component of `x ∈ Dᶜ` is `connectedComponentIn Dᶜ x`. -/
@[simp]
theorem faceSet_mk {D : Set ℂ} {x : ℂ} (hx : x ∈ Dᶜ) :
    faceSet D (ConnectedComponents.mk ⟨x, hx⟩) = connectedComponentIn Dᶜ x := by
  ext z
  simp only [faceSet, mem_image, mem_preimage, mem_singleton_iff, Subtype.exists]
  constructor
  · rintro ⟨y, hy, heq, rfl⟩
    have hcomp := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hy hx).mp heq
    rw [← hcomp]
    exact mem_connectedComponentIn hy
  · intro hz
    have hzD : z ∈ Dᶜ := connectedComponentIn_subset Dᶜ x hz
    refine ⟨z, hzD, ?_, rfl⟩
    exact (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hzD hx).mpr
      (connectedComponentIn_eq hz).symm

/-- Every planar face is the connected component in `Dᶜ` of some representative `x ∈ Dᶜ`. -/
theorem exists_faceSet_eq_connectedComponentIn {D : Set ℂ} (f : ConnectedComponents ↥Dᶜ) :
    ∃ (x : ℂ) (hx : x ∈ Dᶜ),
      f = ConnectedComponents.mk ⟨x, hx⟩ ∧ faceSet D f = connectedComponentIn Dᶜ x := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe f
  exact ⟨x, hx, rfl, faceSet_mk hx⟩

/-- Every planar face of a closed subset `D ⊆ ℂ` is open in `ℂ`. -/
theorem isOpen_faceSet {D : Set ℂ} (hD : IsClosed D) (f : ConnectedComponents ↥Dᶜ) :
    IsOpen (faceSet D f) := by
  obtain ⟨x, _, _, hEq⟩ := exists_faceSet_eq_connectedComponentIn f
  rw [hEq]
  exact hD.isOpen_compl.connectedComponentIn

/-- Every planar face is nonempty. -/
theorem nonempty_faceSet {D : Set ℂ} (f : ConnectedComponents ↥Dᶜ) :
    (faceSet D f).Nonempty := by
  obtain ⟨x, hx, _, hEq⟩ := exists_faceSet_eq_connectedComponentIn f
  exact ⟨x, hEq ▸ mem_connectedComponentIn hx⟩

/-- Every planar face lies in the complement `Dᶜ`. -/
theorem faceSet_subset_compl {D : Set ℂ} (f : ConnectedComponents ↥Dᶜ) :
    faceSet D f ⊆ Dᶜ := by
  obtain ⟨x, _, _, hEq⟩ := exists_faceSet_eq_connectedComponentIn f
  rw [hEq]
  exact connectedComponentIn_subset Dᶜ x

/-- The frontier of any planar face of a closed set `D ⊆ ℂ` lies inside `D`. -/
theorem frontier_faceSet_subset {D : Set ℂ} (hD : IsClosed D)
    (f : ConnectedComponents ↥Dᶜ) : frontier (faceSet D f) ⊆ D := by
  obtain ⟨x, _, _, hEq⟩ := exists_faceSet_eq_connectedComponentIn f
  rw [hEq]
  simpa using TauCeti.frontier_connectedComponentIn_subset_compl hD.isOpen_compl x

/-- Distinct face indices correspond to distinct face subsets of `ℂ`. -/
theorem faceSet_injective {D : Set ℂ} : Function.Injective (faceSet D) := by
  intro f₁ f₂ hEq
  obtain ⟨x₁, hx₁, rfl, h1⟩ := exists_faceSet_eq_connectedComponentIn f₁
  obtain ⟨x₂, hx₂, rfl, h2⟩ := exists_faceSet_eq_connectedComponentIn f₂
  rw [h1, h2] at hEq
  exact (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hx₁ hx₂).mpr hEq

/-- Equivalence of complementary connected components induced by a homeomorphism of `ℂ`. -/
private noncomputable def homeomorphComplComponents (Φ : ℂ ≃ₜ ℂ) (D : Set ℂ) :
    ConnectedComponents ↥Dᶜ ≃ ConnectedComponents ↥(Φ '' D)ᶜ := by
  let sub : ↥Dᶜ ≃ₜ ↥(Φ '' D)ᶜ :=
    { toFun := fun x ↦ ⟨Φ x.val, by
        rw [← Set.image_compl_eq Φ.bijective]
        exact mem_image_of_mem Φ x.property⟩
      invFun := fun y ↦ ⟨Φ.symm y.val, fun h ↦ y.property (by simpa using mem_image_of_mem Φ h)⟩
      left_inv := fun x ↦ Subtype.ext (Φ.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (Φ.apply_symm_apply y.val)
      continuous_toFun := (Φ.continuous.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (Φ.symm.continuous.comp continuous_subtypeVal).subtype_mk _ }
  exact
    { toFun := sub.continuous.connectedComponentsMap
      invFun := sub.symm.continuous.connectedComponentsMap
      left_inv := fun c ↦ by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
        change ConnectedComponents.mk (sub.symm (sub x)) = ConnectedComponents.mk x
        rw [sub.symm_apply_apply]
      right_inv := fun c ↦ by
        obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
        change ConnectedComponents.mk (sub (sub.symm y)) = ConnectedComponents.mk y
        rw [sub.apply_symm_apply] }

private lemma faceSet_homeomorphComplComponents (Φ : ℂ ≃ₜ ℂ) (D : Set ℂ)
    (f : ConnectedComponents ↥Dᶜ) :
    faceSet (Φ '' D) (homeomorphComplComponents Φ D f) = Φ '' faceSet D f := by
  obtain ⟨x, hx, rfl, hEq⟩ := exists_faceSet_eq_connectedComponentIn f
  have hΦx : Φ x ∈ (Φ '' D)ᶜ := by
    rw [← Set.image_compl_eq Φ.bijective]
    exact mem_image_of_mem Φ hx
  have hmap : homeomorphComplComponents Φ D (ConnectedComponents.mk ⟨x, hx⟩) =
      ConnectedComponents.mk ⟨Φ x, hΦx⟩ := rfl
  rw [hmap, faceSet_mk hΦx, hEq, ← Set.image_compl_eq Φ.bijective,
    Φ.image_connectedComponentIn hx]

private lemma faceSet_cast {D₁ D₂ : Set ℂ} (h : D₁ = D₂) (f : ConnectedComponents ↥D₁ᶜ) :
    faceSet D₂ (Equiv.cast (congrArg (fun S : Set ℂ ↦ ConnectedComponents ↥Sᶜ) h) f) =
      faceSet D₁ f := by
  subst h
  rfl

end DrawingTrace

/-! ### 2. Simple arcs in `ℂ` have empty interior -/

section ArcEmptyInterior

private lemma isPreconnected_ball_sdiff_singleton (z : ℂ) (r : ℝ) :
    IsPreconnected (Metric.ball z r \ {z}) := by
  let φ : ℝ × ℝ → ℂ := fun p ↦ z + (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)
  have hcont : Continuous φ := by fun_prop
  have hImg : φ '' (Ioo (0 : ℝ) r ×ˢ (univ : Set ℝ)) = Metric.ball z r \ {z} := by
    ext w
    simp only [mem_image, mem_prod, mem_Ioo, mem_univ, and_true, mem_sdiff, Metric.mem_ball,
      mem_singleton_iff, φ]
    constructor
    · rintro ⟨⟨ρ, θ⟩, ⟨hρ0, hρr⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hρ0, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hρr
      · intro hEq
        have hmul : (ρ : ℂ) * Complex.exp (θ * Complex.I) = 0 := by
          simpa using congrArg (fun u ↦ u - z) hEq
        rcases mul_eq_zero.mp hmul with h1 | h2
        · exact hρ0.ne' (Complex.ofReal_eq_zero.mp h1)
        · exact Complex.exp_ne_zero _ h2
    · rintro ⟨hw, hne⟩
      refine ⟨(‖w - z‖, Complex.arg (w - z)),
        ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hne), ?_⟩, ?_⟩
      · rwa [dist_eq_norm] at hw
      · rw [Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
  rw [← hImg]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image φ hcont.continuousOn

private lemma not_ball_subset_range_of_injective {p q : ℂ} (γ : _root_.Path p q)
    (hγ : Injective γ) {z : ℂ} {r : ℝ} (hr : 0 < r) : ¬ Metric.ball z r ⊆ range γ := by
  intro hsub
  have h3 : ∃ z' ∈ Metric.ball z r, z' ≠ p ∧ z' ≠ q := by
    let w1 : ℂ := z
    let w2 : ℂ := z + ((r / 4 : ℝ) : ℂ)
    let w3 : ℂ := z + ((r / 2 : ℝ) : ℂ)
    have hw1 : w1 ∈ Metric.ball z r := Metric.mem_ball_self hr
    have hw2 : w2 ∈ Metric.ball z r := by
      simp only [Metric.mem_ball, dist_eq_norm, w2, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r / 4)]
      linarith
    have hw3 : w3 ∈ Metric.ball z r := by
      simp only [Metric.mem_ball, dist_eq_norm, w3, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r / 2)]
      linarith
    have h12 : w1 ≠ w2 := by
      intro heq
      have h0 : (r / 4 : ℝ) = 0 := Complex.ofReal_eq_zero.mp (by linear_combination -heq)
      linarith
    have h13 : w1 ≠ w3 := by
      intro heq
      have h0 : (r / 2 : ℝ) = 0 := Complex.ofReal_eq_zero.mp (by linear_combination -heq)
      linarith
    have h23 : w2 ≠ w3 := by
      intro heq
      have h0 : ((r / 4 : ℝ) : ℂ) = ((r / 2 : ℝ) : ℂ) := by linear_combination heq
      have h0' := Complex.ofReal_injective h0
      linarith
    by_cases h1p : w1 = p
    · by_cases h2q : w2 = q
      · exact ⟨w3, hw3, fun h ↦ h13 (h1p.trans h.symm), fun h ↦ h23 (h2q.trans h.symm)⟩
      · exact ⟨w2, hw2, fun h ↦ h12 (h1p.trans h.symm), h2q⟩
    · by_cases h1q : w1 = q
      · by_cases h2p : w2 = p
        · exact ⟨w3, hw3, fun h ↦ h23 (h2p.trans h.symm), fun h ↦ h13 (h1q.trans h.symm)⟩
        · exact ⟨w2, hw2, h2p, fun h ↦ h12 (h1q.trans h.symm)⟩
      · exact ⟨w1, hw1, h1p, h1q⟩
  obtain ⟨z', hz', hzp, hzq⟩ := h3
  obtain ⟨r', hr', hball'⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z' hz'
  have hsub' : Metric.ball z' r' ⊆ range γ := hball'.trans hsub
  have hz'_ioo : z' ∈ γ '' Ioo (0 : unitInterval) 1 := by
    rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hγ]
    exact ⟨hsub hz', fun hm ↦ hm.elim hzp hzq⟩
  obtain ⟨t, ht, rfl⟩ := hz'_ioo
  let U₁ : Set ℂ := (γ '' Ici t)ᶜ
  let U₂ : Set ℂ := (γ '' Iic t)ᶜ
  have hU₁ : IsOpen U₁ := (isClosed_Ici.isCompact.image γ.continuous).isClosed.isOpen_compl
  have hU₂ : IsOpen U₂ := (isClosed_Iic.isCompact.image γ.continuous).isClosed.isOpen_compl
  have hcov : Metric.ball (γ t) r' \ {γ t} ⊆ U₁ ∪ U₂ := by
    rintro w ⟨hw, hne⟩
    obtain ⟨s, rfl⟩ := hsub' hw
    have hst : s ≠ t := fun h ↦ hne (congrArg γ h)
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · left
      rintro ⟨u, hu, heq⟩
      exact hlt.not_ge (hγ heq ▸ hu)
    · right
      rintro ⟨u, hu, heq⟩
      exact hgt.not_ge (hγ heq ▸ hu)
  have hdisj : (Metric.ball (γ t) r' \ {γ t} ∩ (U₁ ∩ U₂)).Nonempty → False := by
    rintro ⟨w, ⟨hw, _⟩, hw1, hw2⟩
    obtain ⟨s, rfl⟩ := hsub' hw
    rcases le_total s t with hle | hle
    · exact hw2 ⟨s, hle, rfl⟩
    · exact hw1 ⟨s, hle, rfl⟩
  have hnhds : γ ⁻¹' Metric.ball (γ t) r' ∈ 𝓝 t :=
    γ.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (γ t) hr')
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hnhds
  have ht0 : (0 : ℝ) < (t : ℝ) := Subtype.mk_lt_mk.mp ht.1
  have ht1 : (t : ℝ) < 1 := Subtype.mk_lt_mk.mp ht.2
  have hne1 : ((Metric.ball (γ t) r' \ {γ t}) ∩ U₁).Nonempty := by
    let ε := min ((t : ℝ) / 2) (δ / 2)
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    let s : unitInterval := ⟨(t : ℝ) - ε, by
      have hmin := min_le_left ((t : ℝ) / 2) (δ / 2); linarith,
      by linarith [t.property.2]⟩
    have hst : s < t := Subtype.mk_lt_mk.mpr (by simp; linarith)
    have hs_ball : s ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hmin : ε ≤ δ / 2 := min_le_right _ _
      simp only [s, sub_sub_cancel_left, abs_neg, abs_of_pos hε0]
      linarith
    refine ⟨γ s, ⟨hδsub hs_ball, fun h ↦ hst.ne (hγ h)⟩, ?_⟩
    rintro ⟨u, hu, heq⟩
    exact hst.not_ge (hγ heq ▸ hu)
  have hne2 : ((Metric.ball (γ t) r' \ {γ t}) ∩ U₂).Nonempty := by
    let ε := min ((1 - (t : ℝ)) / 2) (δ / 2)
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    let s : unitInterval := ⟨(t : ℝ) + ε, by linarith [t.property.1], by
      have hmin := min_le_left ((1 - (t : ℝ)) / 2) (δ / 2); linarith⟩
    have hts : t < s := Subtype.mk_lt_mk.mpr (by simp; linarith)
    have hs_ball : s ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hmin : ε ≤ δ / 2 := min_le_right _ _
      simp only [s, add_sub_cancel_left, abs_of_pos hε0]
      linarith
    refine ⟨γ s, ⟨hδsub hs_ball, fun h ↦ hts.ne' (hγ h)⟩, ?_⟩
    rintro ⟨u, hu, heq⟩
    exact hts.not_ge (hγ heq ▸ hu)
  exact hdisj ((isPreconnected_ball_sdiff_singleton (γ t) r') U₁ U₂ hU₁ hU₂ hcov hne1 hne2)

private lemma exists_mem_sdiff_range_of_isOpen_nonempty {p q : ℂ} (γ : _root_.Path p q)
    (hγ : Injective γ) {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, y ∉ range γ := by
  by_contra! hall
  obtain ⟨z, hz⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
  exact not_ball_subset_range_of_injective γ hγ hr (hball.trans hall)

end ArcEmptyInterior

/-! ### 3. Open polar boxes around points on the unit circle -/

section PolarBox

private lemma exists_polarBox_one {r : ℝ} (hr : 0 < r) :
    ∃ P : Set ℂ, IsOpen P ∧ (1 : ℂ) ∈ P ∧ P ⊆ Metric.ball (1 : ℂ) r ∧ IsPreconnected P ∧
      (P ∩ Metric.ball (0 : ℂ) 1).Nonempty ∧ IsPreconnected (P ∩ Metric.ball (0 : ℂ) 1) ∧
      (P ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ).Nonempty ∧
        IsPreconnected (P ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ) := by
  let φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_one : φ (1, 0) = 1 := by simp [φ]
  have hnhds : φ ⁻¹' Metric.ball (1 : ℂ) r ∈ 𝓝 ((1 : ℝ), (0 : ℝ)) :=
    hφ_cont.continuousAt.preimage_mem_nhds (by rw [hφ_one]; exact Metric.ball_mem_nhds 1 hr)
  obtain ⟨η₀, hη₀, hη₀_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let η : ℝ := min (η₀ / 2) (1 / 4)
  have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
  have hη_lt : η < η₀ := (min_le_left _ _).trans_lt (by linarith)
  have hη_le : η ≤ 1 / 4 := min_le_right _ _
  have hη_pi : η < Real.pi / 2 := by linarith [Real.pi_gt_three]
  let P : Set ℂ := {z : ℂ | 0 < z.re ∧ 1 - η < ‖z‖ ∧ ‖z‖ < 1 + η ∧ |Complex.arg z| < η}
  have hP_open : IsOpen P := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have h1 : {w : ℂ | 0 < w.re} ∈ 𝓝 z :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz.1
    have h2 : {w : ℂ | 1 - η < ‖w‖} ∈ 𝓝 z :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hz.2.1
    have h3 : {w : ℂ | ‖w‖ < 1 + η} ∈ 𝓝 z :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hz.2.2.1
    have h4 : {w : ℂ | |Complex.arg w| < η} ∈ 𝓝 z := by
      have harg : ContinuousAt (fun w : ℂ ↦ |Complex.arg w|) z :=
        continuous_abs.continuousAt.comp (Complex.continuousAt_arg (Or.inl hz.1))
      exact harg.preimage_mem_nhds (Iio_mem_nhds hz.2.2.2)
    filter_upwards [h1, h2, h3, h4] with w hw1 hw2 hw3 hw4
    exact ⟨hw1, hw2, hw3, hw4⟩
  have h1_mem : (1 : ℂ) ∈ P := by
    refine ⟨by simp, by simp [hη_pos], by simp [hη_pos], ?_⟩
    simp [Complex.arg_one, hη_pos]
  have hparam : ∀ I : Set ℝ, I ⊆ Ioo (1 - η) (1 + η) →
      {z ∈ P | ‖z‖ ∈ I} = φ '' (I ×ˢ Ioo (-η) η) := by
    intro I hI
    ext z
    simp only [mem_ofPred_eq, mem_image, mem_prod, mem_Ioo, φ]
    constructor
    · rintro ⟨hzP, hzI⟩
      refine ⟨(‖z‖, Complex.arg z), ⟨hzI, abs_lt.mp hzP.2.2.2⟩, ?_⟩
      exact Complex.norm_mul_exp_arg_mul_I z
    · rintro ⟨⟨ρ, θ⟩, ⟨hρI, hθ1, hθ2⟩, rfl⟩
      dsimp only at hρI hθ1 hθ2
      have hρ_mem : ρ ∈ Ioo (1 - η) (1 + η) := hI hρI
      have hρ_pos : 0 < ρ := by linarith [hρ_mem.1]
      have hnorm : ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ = ρ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hre : 0 < ((ρ : ℂ) * Complex.exp (θ * Complex.I)).re := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
        exact mul_pos hρ_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
      have harg : Complex.arg ((ρ : ℂ) * Complex.exp (θ * Complex.I)) = θ := by
        rw [Complex.arg_ofReal_mul hρ_pos, Complex.exp_mul_I]
        exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_gt_three],
          by linarith [Real.pi_gt_three]⟩
      refine ⟨⟨hre, ?_, ?_, ?_⟩, ?_⟩
      · rw [hnorm]; exact hρ_mem.1
      · rw [hnorm]; exact hρ_mem.2
      · rw [harg]; exact abs_lt.mpr ⟨hθ1, hθ2⟩
      · rwa [hnorm]
  have hP_eq : P = φ '' (Ioo (1 - η) (1 + η) ×ˢ Ioo (-η) η) := by
    rw [← hparam (Ioo (1 - η) (1 + η)) Subset.rfl]
    ext z
    simp only [mem_ofPred_eq, mem_Ioo, P]
    tauto
  have hP_sub : P ⊆ Metric.ball (1 : ℂ) r := by
    rw [hP_eq]
    rintro _ ⟨⟨ρ, θ⟩, ⟨⟨hρ1, hρ2⟩, ⟨hθ1, hθ2⟩⟩, rfl⟩
    apply hη₀_sub
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (by rw [abs_lt]; constructor <;> linarith)
      (by rw [abs_lt]; constructor <;> linarith)
  have hPin_eq : P ∩ Metric.ball (0 : ℂ) 1 = φ '' (Ioo (1 - η) 1 ×ˢ Ioo (-η) η) := by
    have h := hparam (Ioo (1 - η) 1) (fun x hx ↦ ⟨hx.1, hx.2.trans (by linarith)⟩)
    rw [← h]
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, Metric.mem_ball, dist_zero_right, mem_Ioo, P]
    tauto
  have hPout_eq : P ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ = φ '' (Ioo 1 (1 + η) ×ˢ Ioo (-η) η) := by
    have h := hparam (Ioo 1 (1 + η))
      (fun x hx ↦ ⟨(by linarith : 1 - η < 1).trans hx.1, hx.2⟩)
    rw [← h]
    ext z
    simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
      not_le, mem_Ioo, P]
    tauto
  refine ⟨P, hP_open, h1_mem, hP_sub, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP_eq]
    exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image φ hφ_cont.continuousOn
  · rw [hPin_eq]
    exact ⟨φ (1 - η / 2, 0), ⟨(1 - η / 2, 0), ⟨⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩, rfl⟩⟩
  · rw [hPin_eq]
    exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image φ hφ_cont.continuousOn
  · rw [hPout_eq]
    exact ⟨φ (1 + η / 2, 0), ⟨(1 + η / 2, 0), ⟨⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩, rfl⟩⟩
  · rw [hPout_eq]
    exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image φ hφ_cont.continuousOn

private lemma exists_polarBox_subset {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1)
    {r : ℝ} (hr : 0 < r) :
    ∃ P : Set ℂ, IsOpen P ∧ w ∈ P ∧ P ⊆ Metric.ball w r ∧ IsPreconnected P ∧
      (P ∩ Metric.ball (0 : ℂ) 1).Nonempty ∧ IsPreconnected (P ∩ Metric.ball (0 : ℂ) 1) ∧
      (P ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ).Nonempty ∧
        IsPreconnected (P ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ) := by
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hw_ne : w ≠ 0 := by intro h; rw [h, norm_zero] at hw_norm; norm_num at hw_norm
  obtain ⟨P₁, hopen, h1, hsub, hpre, hin_ne, hin_pre, hout_ne, hout_pre⟩ := exists_polarBox_one hr
  let e : ℂ ≃ₜ ℂ := Homeomorph.mulRight₀ w hw_ne
  have he_apply : ∀ z : ℂ, e z = z * w := fun _ ↦ rfl
  have he_norm : ∀ z : ℂ, ‖e z‖ = ‖z‖ := fun z ↦ by rw [he_apply, norm_mul, hw_norm, mul_one]
  have he_symm_norm : ∀ z : ℂ, ‖e.symm z‖ = ‖z‖ := fun z ↦ by
    have hEq := he_norm (e.symm z)
    rw [e.apply_symm_apply] at hEq
    exact hEq.symm
  have he_ball0 : e '' Metric.ball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    rw [e.image_eq_preimage_symm]
    ext z
    simp [Metric.mem_ball, dist_zero_right, he_symm_norm]
  have he_cball0 : e '' (Metric.closedBall (0 : ℂ) 1)ᶜ = (Metric.closedBall (0 : ℂ) 1)ᶜ := by
    rw [e.image_eq_preimage_symm]
    ext z
    simp [Metric.mem_closedBall, dist_zero_right, he_symm_norm]
  have he_inter_in : e '' P₁ ∩ Metric.ball (0 : ℂ) 1 = e '' (P₁ ∩ Metric.ball (0 : ℂ) 1) := by
    rw [Set.image_inter e.injective, he_ball0]
  have he_inter_out :
      e '' P₁ ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ = e '' (P₁ ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ) := by
    rw [Set.image_inter e.injective, he_cball0]
  refine ⟨e '' P₁, e.isOpen_image.mpr hopen, ⟨1, h1, by simp [he_apply]⟩, ?_,
    hpre.image e e.continuous.continuousOn, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hz' := hsub hz
    rw [Metric.mem_ball, dist_eq_norm] at hz' ⊢
    rw [he_apply, show z * w - w = (z - 1) * w by ring, norm_mul, hw_norm, mul_one]
    exact hz'
  · rw [he_inter_in]; exact hin_ne.image e
  · rw [he_inter_in]; exact hin_pre.image e e.continuous.continuousOn
  · rw [he_inter_out]; exact hout_ne.image e
  · rw [he_inter_out]; exact hout_pre.image e e.continuous.continuousOn

private lemma mem_closure_ball_of_mem_sphere {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    w ∈ closure (Metric.ball (0 : ℂ) 1) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  let δ := min (ε / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  refine ⟨((1 - δ : ℝ) : ℂ) * w, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith), hw_norm, mul_one]
    linarith
  · rw [dist_eq_norm, show w - ((1 - δ : ℝ) : ℂ) * w = (δ : ℂ) * w by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0, hw_norm, mul_one]
    linarith

private lemma mem_closure_compl_closedBall_of_mem_sphere {w : ℂ}
    (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    w ∈ closure (Metric.closedBall (0 : ℂ) 1)ᶜ := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hδ0 : 0 < ε / 2 := by linarith
  refine ⟨((1 + ε / 2 : ℝ) : ℂ) * w, ?_, ?_⟩
  · rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith), hw_norm, mul_one]
    linarith
  · rw [dist_eq_norm, show w - ((1 + ε / 2 : ℝ) : ℂ) * w = -(((ε / 2 : ℝ) : ℂ) * w) by
        push_cast; ring,
      norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0, hw_norm, mul_one]
    linarith

end PolarBox

/-! ### 4. Bridge edges preserve the planar faces -/

section BridgeEdge

variable {V : Type*}

/-- Deleting a bridge edge `s(u, v)` from a finite planar drawing induces a bijection between the
complementary connected components (faces) before and after deletion. -/
theorem IsPlanarDrawing.bridge_face_equiv [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v : V} (h : G.Adj u v) (hbr : G.IsBridge s(u, v)) :
    Nonempty (ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ ≃
      ConnectedComponents
        ↥(planarDrawingSet (G.deleteEdges {s(u, v)}) ν
          (fun _ _ h' ↦ γ (deleteEdges_le _ h')))ᶜ) := by
  let H := G.deleteEdges {s(u, v)}
  let γH : ∀ ⦃a b : V⦄, H.Adj a b → _root_.Path (ν a) (ν b) := fun _ _ h' ↦ γ (deleteEdges_le _ h')
  have hDH : H.IsPlanarDrawing ν γH := hD.mono (deleteEdges_le _)
  let D_G := planarDrawingSet G ν γ
  let D_H := planarDrawingSet H ν γH
  have hsub : D_Gᶜ ⊆ D_Hᶜ := compl_subset_compl.mpr (planarDrawingSet_mono (deleteEdges_le _))
  have hnot_reach : ¬ H.Reachable u v := (isBridge_iff (G := G)).mp hbr
  let S : Set V := {w : V | H.Reachable u w}
  have hS_closed : ∀ ⦃a b : V⦄, H.Adj a b → (a ∈ S ↔ b ∈ S) := fun a b hab ↦
    ⟨fun ha ↦ ha.trans hab.reachable, fun hb ↦ hb.trans hab.symm.reachable⟩
  let K₁ := drawingSetOn H ν γH S
  let K₂ := drawingSetOn H ν γH Sᶜ
  have hDH_eq : D_H = K₁ ∪ K₂ := planarDrawingSet_eq_drawingSetOn_union hS_closed
  have hK₁_cpt : IsCompact K₁ := isCompact_drawingSetOn S
  have hK₂_cpt : IsCompact K₂ := isCompact_drawingSetOn Sᶜ
  have hA_cpt : IsCompact (range (γ h)) := isCompact_range (γ h).continuous
  have hK₁K₂ : Disjoint K₁ K₂ := disjoint_drawingSetOn_compl hDH S
  have hAK₁ : K₁ ∩ range (γ h) = {ν u} := by
    refine Subset.antisymm (fun z ⟨hz1, hzA⟩ ↦ ?_) ?_
    · rw [mem_drawingSetOn_iff] at hz1
      rcases hz1 with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, hab, hz_ab⟩
      · by_cases hau : a = u
        · exact mem_singleton_iff.mpr (congrArg ν hau)
        · by_cases hav : a = v
          · exact (hnot_reach (hav ▸ ha)).elim
          · exact (hD.vertex_notMem_range h hau hav hzA).elim
      · have hne : s(u, v) ≠ s(a, b) := Ne.symm (deleteEdges_adj.mp hab).2
        obtain ⟨hzu | hzv, hza | hzb⟩ :=
          hD.endpoints_of_mem_inter_range h (deleteEdges_le _ hab) hne hzA hz_ab
        · exact mem_singleton_iff.mpr hzu
        · exact mem_singleton_iff.mpr hzu
        · exact (hnot_reach (hD.injective_vertex (hzv.symm.trans hza) ▸ ha)).elim
        · exact (hnot_reach (hD.injective_vertex (hzv.symm.trans hzb) ▸ hb)).elim
    · rintro _ rfl
      exact ⟨mem_drawingSetOn_iff.mpr (Or.inl ⟨u, SimpleGraph.Reachable.refl u, rfl⟩),
        (γ h).source_mem_range⟩
  have hAK₂ : (K₁ ∪ range (γ h)) ∩ K₂ = {ν v} := by
    rw [union_inter_distrib_right, hK₁K₂.inter_eq, empty_union]
    refine Subset.antisymm (fun z ⟨hzA, hz2⟩ ↦ ?_) ?_
    · rw [mem_drawingSetOn_iff] at hz2
      rcases hz2 with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, hab, hz_ab⟩
      · by_cases hav : a = v
        · exact mem_singleton_iff.mpr (congrArg ν hav)
        · by_cases hau : a = u
          · exact (ha (hau ▸ SimpleGraph.Reachable.refl u)).elim
          · exact (hD.vertex_notMem_range h hau hav hzA).elim
      · have hne : s(u, v) ≠ s(a, b) := Ne.symm (deleteEdges_adj.mp hab).2
        obtain ⟨hzu | hzv, hza | hzb⟩ :=
          hD.endpoints_of_mem_inter_range h (deleteEdges_le _ hab) hne hzA hz_ab
        · exact (ha (hD.injective_vertex (hzu.symm.trans hza) ▸ SimpleGraph.Reachable.refl u)).elim
        · exact (hb (hD.injective_vertex (hzu.symm.trans hzb) ▸ SimpleGraph.Reachable.refl u)).elim
        · exact mem_singleton_iff.mpr hzv
        · exact mem_singleton_iff.mpr hzv
    · rintro _ rfl
      exact ⟨(γ h).target_mem_range, mem_drawingSetOn_iff.mpr (Or.inl ⟨v, hnot_reach, rfl⟩)⟩
  have hDG_eq : D_G = (K₁ ∪ range (γ h)) ∪ K₂ := by
    change planarDrawingSet G ν γ = (K₁ ∪ range (γ h)) ∪ K₂
    rw [planarDrawingSet_eq_union_range_edge hD h]
    change D_H ∪ range (γ h) = (K₁ ∪ range (γ h)) ∪ K₂
    rw [hDH_eq, union_right_comm]
  have hsame : ∀ a ∈ D_Gᶜ, ∀ b ∈ D_Gᶜ,
      b ∈ connectedComponentIn D_Hᶜ a → b ∈ connectedComponentIn D_Gᶜ a := by
    intro a ha b hb hba
    have hK₁_sub : D_Hᶜ ⊆ K₁ᶜ := compl_subset_compl.mpr (hDH_eq ▸ subset_union_left)
    have hK₂_sub : D_Hᶜ ⊆ K₂ᶜ := compl_subset_compl.mpr (hDH_eq ▸ subset_union_right)
    have hA_sub : D_Gᶜ ⊆ (range (γ h))ᶜ :=
      compl_subset_compl.mpr (hDG_eq ▸ subset_union_right.trans subset_union_left)
    have hba_K₁ : b ∈ connectedComponentIn K₁ᶜ a := connectedComponentIn_mono a hK₁_sub hba
    have hba_K₂ : b ∈ connectedComponentIn K₂ᶜ a := connectedComponentIn_mono a hK₂_sub hba
    have hba_A : b ∈ connectedComponentIn (range (γ h))ᶜ a :=
      ((γ h).isConnected_compl_range_of_injective (hD.injective_arc h)).isPreconnected
        |>.subset_connectedComponentIn (hA_sub ha) Subset.rfl (hA_sub hb)
    have hba_K₁A : b ∈ connectedComponentIn (K₁ ∪ range (γ h))ᶜ a :=
      TauCeti.janiszewski hK₁_cpt.isClosed hA_cpt.isClosed hK₁_cpt.isBounded hA_cpt.isBounded
        (hAK₁ ▸ isPreconnected_singleton) hba_K₁ hba_A
    rw [hDG_eq]
    exact TauCeti.janiszewski (hK₁_cpt.union hA_cpt).isClosed hK₂_cpt.isClosed
      (hK₁_cpt.union hA_cpt).isBounded hK₂_cpt.isBounded
      (hAK₂ ▸ isPreconnected_singleton) hba_K₁A hba_K₂
  let incl : ↥D_Gᶜ → ↥D_Hᶜ := fun x ↦ ⟨x.val, hsub x.property⟩
  have hincl_cont : Continuous incl := continuous_subtypeVal.subtype_mk _
  let Φ : ConnectedComponents ↥D_Gᶜ → ConnectedComponents ↥D_Hᶜ :=
    hincl_cont.connectedComponentsMap
  have hΦ_inj : Function.Injective Φ := by
    intro f₁ f₂ hEq
    obtain ⟨⟨a, ha⟩, rfl⟩ := ConnectedComponents.surjective_coe f₁
    obtain ⟨⟨b, hb⟩, rfl⟩ := ConnectedComponents.surjective_coe f₂
    have hH : connectedComponentIn D_Hᶜ a = connectedComponentIn D_Hᶜ b :=
      (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (hsub ha) (hsub hb)).mp hEq
    have hba_H : b ∈ connectedComponentIn D_Hᶜ a := hH ▸ mem_connectedComponentIn (hsub hb)
    have hba_G : b ∈ connectedComponentIn D_Gᶜ a := hsame a ha b hb hba_H
    exact (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq ha hb).mpr
      (connectedComponentIn_eq hba_G)
  have hΦ_surj : Function.Surjective Φ := by
    intro c
    obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    have hDH_closed : IsClosed D_H := isCompact_planarDrawingSet.isClosed
    have hU_open : IsOpen (connectedComponentIn D_Hᶜ x) :=
      hDH_closed.isOpen_compl.connectedComponentIn
    obtain ⟨y, hyU, hyA⟩ := exists_mem_sdiff_range_of_isOpen_nonempty (γ h) (hD.injective_arc h)
      hU_open ⟨x, mem_connectedComponentIn hx⟩
    have hyDH : y ∈ D_Hᶜ := connectedComponentIn_subset D_Hᶜ x hyU
    have hyDG : y ∈ D_Gᶜ := by
      change y ∉ planarDrawingSet G ν γ
      rw [planarDrawingSet_eq_union_range_edge hD h]
      rintro (h1 | h2)
      · exact hyDH h1
      · exact hyA h2
    refine ⟨ConnectedComponents.mk ⟨y, hyDG⟩, ?_⟩
    exact (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (hsub hyDG) hx).mpr
      (connectedComponentIn_eq hyU).symm
  exact ⟨Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩⟩

end BridgeEdge

/-! ### 5. Cycle edges split one face into two and are incident to exactly those two faces -/

section CycleEdge

variable {V : Type*}

private lemma sphere_arc_split {D_H e : Set ℂ}
    (hDH : IsClosed D_H) (he_conn : IsConnected e)
    (hdisj : Disjoint D_H e) (he_sub : e ⊆ Metric.sphere (0 : ℂ) 1)
    (hsph_sub : Metric.sphere (0 : ℂ) 1 ⊆ D_H ∪ e) :
    ∃ f₁ f₂ : ConnectedComponents ↥(D_H ∪ e)ᶜ,
      f₁ ≠ f₂ ∧
      Nonempty ({f : ConnectedComponents ↥(D_H ∪ e)ᶜ // f ≠ f₂} ≃
        ConnectedComponents ↥D_Hᶜ) ∧
      ∀ f : ConnectedComponents ↥(D_H ∪ e)ᶜ,
        (e ∩ frontier (faceSet (D_H ∪ e) f)).Nonempty ↔ f = f₁ ∨ f = f₂ := by
  classical
  let D_G : Set ℂ := D_H ∪ e
  have hDG_sph : D_G = D_H ∪ Metric.sphere (0 : ℂ) 1 :=
    Subset.antisymm (union_subset subset_union_left (he_sub.trans subset_union_right))
      (union_subset subset_union_left hsph_sub)
  have hDG_closed : IsClosed D_G := hDG_sph ▸ hDH.union isClosed_sphere
  have hsph_inter : Metric.sphere (0 : ℂ) 1 ∩ D_Hᶜ = e := by
    refine Subset.antisymm (fun z ⟨hzs, hzH⟩ ↦ (hsph_sub hzs).resolve_left hzH) ?_
    intro z hz
    exact ⟨he_sub hz, Set.disjoint_right.mp hdisj hz⟩
  have he_sub_compl : e ⊆ D_Hᶜ := fun z hz ↦ Set.disjoint_right.mp hdisj hz
  have hsub_compl : D_Gᶜ ⊆ D_Hᶜ := compl_subset_compl.mpr subset_union_left
  have hbox : ∀ w ∈ e, ∃ P : Set ℂ, IsOpen P ∧ w ∈ P ∧ P ⊆ D_Hᶜ ∧ IsPreconnected P ∧
      (P ∩ Metric.ball (0 : ℂ) 1).Nonempty ∧ IsPreconnected (P ∩ Metric.ball (0 : ℂ) 1) ∧
      (P ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ).Nonempty ∧
        IsPreconnected (P ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ) := by
    intro w hw
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hDH.isOpen_compl w (he_sub_compl hw)
    obtain ⟨P, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_polarBox_subset (he_sub hw) hr
    exact ⟨P, h1, h2, h3.trans hball, h4, h5, h6, h7, h8⟩
  choose P hP_open hP_mem hP_sub hP_pre hPin_ne hPin_pre hPout_ne hPout_pre using hbox
  have hPin_sub : ∀ (w : ℂ) (hw : w ∈ e), P w hw ∩ Metric.ball (0 : ℂ) 1 ⊆ D_Gᶜ := by
    intro w hw z ⟨hzP, hzB⟩
    rw [mem_compl_iff, hDG_sph]
    rintro (hH | hS)
    · exact hP_sub w hw hzP hH
    · rw [Metric.mem_ball, dist_zero_right] at hzB
      rw [mem_sphere_zero_iff_norm] at hS
      linarith
  have hPout_sub : ∀ (w : ℂ) (hw : w ∈ e), P w hw ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ ⊆ D_Gᶜ := by
    intro w hw z ⟨hzP, hzB⟩
    rw [mem_compl_iff, hDG_sph]
    rintro (hH | hS)
    · exact hP_sub w hw hzP hH
    · exact hzB (Metric.sphere_subset_closedBall hS)
  have hP_decomp : ∀ (w : ℂ) (hw : w ∈ e),
      P w hw = (P w hw ∩ Metric.ball (0 : ℂ) 1) ∪ (P w hw ∩ e) ∪
        (P w hw ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ) := by
    intro w hw
    refine Subset.antisymm (fun z hz ↦ ?_)
      (union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left)
    rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨hz, by rwa [Metric.mem_ball, dist_zero_right]⟩)
    · refine Or.inl (Or.inr ⟨hz, ?_⟩)
      rw [← hsph_inter]
      exact ⟨mem_sphere_zero_iff_norm.mpr heq, hP_sub w hw hz⟩
    · exact Or.inr ⟨hz, by rwa [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]⟩
  choose zin hzin using hPin_ne
  choose zout hzout using hPout_ne
  let Cin : ∀ (w : ℂ), w ∈ e → Set ℂ := fun w hw ↦ connectedComponentIn D_Gᶜ (zin w hw)
  let Cout : ∀ (w : ℂ), w ∈ e → Set ℂ := fun w hw ↦ connectedComponentIn D_Gᶜ (zout w hw)
  have hPin_sub_Cin : ∀ (w : ℂ) (hw : w ∈ e), P w hw ∩ Metric.ball (0 : ℂ) 1 ⊆ Cin w hw :=
    fun w hw ↦ (hPin_pre w hw).subset_connectedComponentIn (hzin w hw) (hPin_sub w hw)
  have hPout_sub_Cout : ∀ (w : ℂ) (hw : w ∈ e),
      P w hw ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ ⊆ Cout w hw :=
    fun w hw ↦ (hPout_pre w hw).subset_connectedComponentIn (hzout w hw) (hPout_sub w hw)
  have hCin_eq_of_mem : ∀ (w₁ : ℂ) (hw₁ : w₁ ∈ e) (w₂ : ℂ) (hw₂ : w₂ ∈ e),
      w₂ ∈ P w₁ hw₁ → Cin w₁ hw₁ = Cin w₂ hw₂ := by
    intro w₁ hw₁ w₂ hw₂ hw₂_mem
    have hopen : IsOpen (P w₁ hw₁ ∩ P w₂ hw₂) := (hP_open w₁ hw₁).inter (hP_open w₂ hw₂)
    obtain ⟨y, hyP, hyB⟩ := _root_.mem_closure_iff.mp
      (mem_closure_ball_of_mem_sphere (he_sub hw₂)) _ hopen ⟨hw₂_mem, hP_mem w₂ hw₂⟩
    have hy1 : y ∈ Cin w₁ hw₁ := hPin_sub_Cin w₁ hw₁ ⟨hyP.1, hyB⟩
    have hy2 : y ∈ Cin w₂ hw₂ := hPin_sub_Cin w₂ hw₂ ⟨hyP.2, hyB⟩
    exact (connectedComponentIn_eq hy1).trans (connectedComponentIn_eq hy2).symm
  have hCout_eq_of_mem : ∀ (w₁ : ℂ) (hw₁ : w₁ ∈ e) (w₂ : ℂ) (hw₂ : w₂ ∈ e),
      w₂ ∈ P w₁ hw₁ → Cout w₁ hw₁ = Cout w₂ hw₂ := by
    intro w₁ hw₁ w₂ hw₂ hw₂_mem
    have hopen : IsOpen (P w₁ hw₁ ∩ P w₂ hw₂) := (hP_open w₁ hw₁).inter (hP_open w₂ hw₂)
    obtain ⟨y, hyP, hyB⟩ := _root_.mem_closure_iff.mp
      (mem_closure_compl_closedBall_of_mem_sphere (he_sub hw₂)) _ hopen ⟨hw₂_mem, hP_mem w₂ hw₂⟩
    have hy1 : y ∈ Cout w₁ hw₁ := hPout_sub_Cout w₁ hw₁ ⟨hyP.1, hyB⟩
    have hy2 : y ∈ Cout w₂ hw₂ := hPout_sub_Cout w₂ hw₂ ⟨hyP.2, hyB⟩
    exact (connectedComponentIn_eq hy1).trans (connectedComponentIn_eq hy2).symm
  obtain ⟨w₀, hw₀⟩ := he_conn.nonempty
  let Uin : Set ℂ := Cin w₀ hw₀
  let Uout : Set ℂ := Cout w₀ hw₀
  have hCin_const : ∀ (w : ℂ) (hw : w ∈ e), Cin w hw = Uin := by
    let A := ⋃ (w : ℂ) (hw : w ∈ e) (_ : Cin w hw = Uin), P w hw
    let B := ⋃ (w : ℂ) (hw : w ∈ e) (_ : Cin w hw ≠ Uin), P w hw
    have hA_open : IsOpen A := isOpen_iUnion fun w ↦ isOpen_iUnion fun hw ↦
      isOpen_iUnion fun _ ↦ hP_open w hw
    have hB_open : IsOpen B := isOpen_iUnion fun w ↦ isOpen_iUnion fun hw ↦
      isOpen_iUnion fun _ ↦ hP_open w hw
    have hcov : e ⊆ A ∪ B := by
      intro w hw
      by_cases hEq : Cin w hw = Uin
      · exact Or.inl (mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hw, mem_iUnion.mpr ⟨hEq, hP_mem w hw⟩⟩⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hw, mem_iUnion.mpr ⟨hEq, hP_mem w hw⟩⟩⟩)
    have hA_ne : (e ∩ A).Nonempty :=
      ⟨w₀, hw₀, mem_iUnion.mpr ⟨w₀, mem_iUnion.mpr ⟨hw₀, mem_iUnion.mpr ⟨rfl, hP_mem w₀ hw₀⟩⟩⟩⟩
    intro w hw
    by_contra hne
    have hB_ne : (e ∩ B).Nonempty :=
      ⟨w, hw, mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hw, mem_iUnion.mpr ⟨hne, hP_mem w hw⟩⟩⟩⟩
    obtain ⟨w', hw', hw'A, hw'B⟩ := he_conn.isPreconnected A B hA_open hB_open hcov hA_ne hB_ne
    simp only [A, mem_iUnion] at hw'A
    simp only [B, mem_iUnion] at hw'B
    obtain ⟨w₁, hw₁, h1eq, hw'1⟩ := hw'A
    obtain ⟨w₂, hw₂, h2ne, hw'2⟩ := hw'B
    have h1 := (hCin_eq_of_mem w₁ hw₁ w' hw' hw'1).symm.trans h1eq
    have h2 := (hCin_eq_of_mem w₂ hw₂ w' hw' hw'2).trans h1
    exact h2ne h2
  have hCout_const : ∀ (w : ℂ) (hw : w ∈ e), Cout w hw = Uout := by
    let A := ⋃ (w : ℂ) (hw : w ∈ e) (_ : Cout w hw = Uout), P w hw
    let B := ⋃ (w : ℂ) (hw : w ∈ e) (_ : Cout w hw ≠ Uout), P w hw
    have hA_open : IsOpen A := isOpen_iUnion fun w ↦ isOpen_iUnion fun hw ↦
      isOpen_iUnion fun _ ↦ hP_open w hw
    have hB_open : IsOpen B := isOpen_iUnion fun w ↦ isOpen_iUnion fun hw ↦
      isOpen_iUnion fun _ ↦ hP_open w hw
    have hcov : e ⊆ A ∪ B := by
      intro w hw
      by_cases hEq : Cout w hw = Uout
      · exact Or.inl (mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hw, mem_iUnion.mpr ⟨hEq, hP_mem w hw⟩⟩⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hw, mem_iUnion.mpr ⟨hEq, hP_mem w hw⟩⟩⟩)
    have hA_ne : (e ∩ A).Nonempty :=
      ⟨w₀, hw₀, mem_iUnion.mpr ⟨w₀, mem_iUnion.mpr ⟨hw₀, mem_iUnion.mpr ⟨rfl, hP_mem w₀ hw₀⟩⟩⟩⟩
    intro w hw
    by_contra hne
    have hB_ne : (e ∩ B).Nonempty :=
      ⟨w, hw, mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hw, mem_iUnion.mpr ⟨hne, hP_mem w hw⟩⟩⟩⟩
    obtain ⟨w', hw', hw'A, hw'B⟩ := he_conn.isPreconnected A B hA_open hB_open hcov hA_ne hB_ne
    simp only [A, mem_iUnion] at hw'A
    simp only [B, mem_iUnion] at hw'B
    obtain ⟨w₁, hw₁, h1eq, hw'1⟩ := hw'A
    obtain ⟨w₂, hw₂, h2ne, hw'2⟩ := hw'B
    have h1 := (hCout_eq_of_mem w₁ hw₁ w' hw' hw'1).symm.trans h1eq
    have h2 := (hCout_eq_of_mem w₂ hw₂ w' hw' hw'2).trans h1
    exact h2ne h2
  have hPin_sub_Uin : ∀ (w : ℂ) (hw : w ∈ e), P w hw ∩ Metric.ball (0 : ℂ) 1 ⊆ Uin := fun w hw ↦
    (hCin_const w hw) ▸ hPin_sub_Cin w hw
  have hPout_sub_Uout : ∀ (w : ℂ) (hw : w ∈ e), P w hw ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ ⊆ Uout :=
    fun w hw ↦ (hCout_const w hw) ▸ hPout_sub_Cout w hw
  have hUin_sub_ball : Uin ⊆ Metric.ball (0 : ℂ) 1 := by
    have hUin_sub_compl : Uin ⊆ (Metric.sphere (0 : ℂ) 1)ᶜ :=
      (connectedComponentIn_subset D_Gᶜ _).trans
        (compl_subset_compl.mpr (hDG_sph ▸ subset_union_right))
    have hcov : Uin ⊆ Metric.ball (0 : ℂ) 1 ∪ (Metric.closedBall (0 : ℂ) 1)ᶜ := by
      intro z hz
      have hzs : ‖z‖ ≠ 1 := by simpa [mem_sphere_zero_iff_norm] using hUin_sub_compl hz
      rcases lt_or_gt_of_ne hzs with hlt | hgt
      · exact Or.inl (by rwa [Metric.mem_ball, dist_zero_right])
      · exact Or.inr (by rwa [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le])
    intro z hz
    by_contra hzB
    have hzOut : z ∈ (Metric.closedBall (0 : ℂ) 1)ᶜ := (hcov hz).resolve_left hzB
    obtain ⟨y, -, hy1, hy2⟩ := isPreconnected_connectedComponentIn (Metric.ball (0 : ℂ) 1)
      (Metric.closedBall (0 : ℂ) 1)ᶜ Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl
      hcov ⟨zin w₀ hw₀, mem_connectedComponentIn (hPin_sub w₀ hw₀ (hzin w₀ hw₀)), (hzin w₀ hw₀).2⟩
      ⟨z, hz, hzOut⟩
    exact hy2 (Metric.ball_subset_closedBall hy1)
  have hUin_ne_Uout : Uin ≠ Uout := by
    intro hEq
    have hmem : zout w₀ hw₀ ∈ Uin :=
      hEq ▸ mem_connectedComponentIn (hPout_sub w₀ hw₀ (hzout w₀ hw₀))
    exact (hzout w₀ hw₀).2 (Metric.ball_subset_closedBall (hUin_sub_ball hmem))
  let f₁ : ConnectedComponents ↥D_Gᶜ :=
    ConnectedComponents.mk ⟨zin w₀ hw₀, hPin_sub w₀ hw₀ (hzin w₀ hw₀)⟩
  let f₂ : ConnectedComponents ↥D_Gᶜ :=
    ConnectedComponents.mk ⟨zout w₀ hw₀, hPout_sub w₀ hw₀ (hzout w₀ hw₀)⟩
  have hf₁_face : faceSet D_G f₁ = Uin := faceSet_mk (hPin_sub w₀ hw₀ (hzin w₀ hw₀))
  have hf₂_face : faceSet D_G f₂ = Uout := faceSet_mk (hPout_sub w₀ hw₀ (hzout w₀ hw₀))
  have hf₁_ne_f₂ : f₁ ≠ f₂ := fun hEq ↦
    hUin_ne_Uout (hf₁_face ▸ hf₂_face ▸ congrArg (faceSet D_G) hEq)
  let Umerge : Set ℂ := Uin ∪ e ∪ Uout
  have hP_sub_Umerge : ∀ (w : ℂ) (hw : w ∈ e), P w hw ⊆ Umerge := by
    intro w hw
    rw [hP_decomp w hw]
    exact union_subset
      (union_subset ((hPin_sub_Uin w hw).trans (subset_union_left.trans subset_union_left))
        (inter_subset_right.trans (subset_union_right.trans subset_union_left)))
      ((hPout_sub_Uout w hw).trans subset_union_right)
  have hUmerge_eq : Umerge = Uin ∪ (⋃ (w : ℂ) (hw : w ∈ e), P w hw) ∪ Uout := by
    refine Subset.antisymm ?_ ?_
    · refine union_subset (union_subset (subset_union_left.trans subset_union_left) ?_)
        subset_union_right
      intro w hw
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hw, hP_mem w hw⟩⟩))
    · refine union_subset (union_subset (subset_union_left.trans subset_union_left) ?_)
        subset_union_right
      exact iUnion_subset fun w ↦ iUnion_subset fun hw ↦ hP_sub_Umerge w hw
  have hUmerge_open : IsOpen Umerge := by
    rw [hUmerge_eq]
    exact ((hDG_closed.isOpen_compl.connectedComponentIn).union
      (isOpen_iUnion fun w ↦ isOpen_iUnion fun hw ↦ hP_open w hw)).union
      hDG_closed.isOpen_compl.connectedComponentIn
  have hUmerge_sub : Umerge ⊆ D_Hᶜ :=
    union_subset (union_subset ((connectedComponentIn_subset D_Gᶜ _).trans hsub_compl) he_sub_compl)
      ((connectedComponentIn_subset D_Gᶜ _).trans hsub_compl)
  have hUmerge_pre : IsPreconnected Umerge := by
    rw [hUmerge_eq]
    have h1 : IsPreconnected (Uin ∪ ⋃ (w : ℂ) (hw : w ∈ e), P w hw) := by
      let 𝒞 : Set (Set ℂ) := Set.range fun p : ↥e ↦ Uin ∪ P p.val p.property
      have hEq : Uin ∪ ⋃ (w : ℂ) (hw : w ∈ e), P w hw = ⋃₀ 𝒞 := by
        ext z
        simp only [𝒞, sUnion_range, mem_union, mem_iUnion, Subtype.exists]
        constructor
        · rintro (hz | ⟨w, hw, hz⟩)
          · exact ⟨w₀, hw₀, Or.inl hz⟩
          · exact ⟨w, hw, Or.inr hz⟩
        · rintro ⟨w, hw, hz | hz⟩
          · exact Or.inl hz
          · exact Or.inr ⟨w, hw, hz⟩
      rw [hEq]
      refine isPreconnected_sUnion (zin w₀ hw₀) 𝒞 ?_ ?_
      · rintro _ ⟨p, rfl⟩
        exact Or.inl (mem_connectedComponentIn (hPin_sub w₀ hw₀ (hzin w₀ hw₀)))
      · rintro _ ⟨p, rfl⟩
        exact isPreconnected_connectedComponentIn.union'
          ⟨zin p.val p.property, hPin_sub_Uin p.val p.property (hzin p.val p.property),
              (hzin p.val p.property).1⟩ (hP_pre p.val p.property)
    refine h1.union' ?_ isPreconnected_connectedComponentIn
    exact ⟨zout w₀ hw₀, Or.inr (mem_iUnion.mpr ⟨w₀, mem_iUnion.mpr ⟨hw₀, (hzout w₀ hw₀).1⟩⟩),
      mem_connectedComponentIn (hPout_sub w₀ hw₀ (hzout w₀ hw₀))⟩
  have hUmerge_comp : connectedComponentIn D_Hᶜ (zin w₀ hw₀) = Umerge := by
    refine Subset.antisymm ?_ (hUmerge_pre.subset_connectedComponentIn
      (Or.inl (Or.inl (mem_connectedComponentIn (hPin_sub w₀ hw₀ (hzin w₀ hw₀))))) hUmerge_sub)
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hUmerge_open
      ⟨zin w₀ hw₀, mem_connectedComponentIn (hsub_compl (hPin_sub w₀ hw₀ (hzin w₀ hw₀))),
        Or.inl (Or.inl (mem_connectedComponentIn (hPin_sub w₀ hw₀ (hzin w₀ hw₀))))⟩ ?_
    intro x ⟨hxcl, hxH⟩
    by_contra hxM
    have hxG : x ∈ D_Gᶜ := by
      intro hxD
      rcases hxD with hxDH | hxe
      · exact connectedComponentIn_subset D_Hᶜ _ hxH hxDH
      · exact hxM (Or.inl (Or.inr hxe))
    let W := connectedComponentIn D_Gᶜ x
    have hW_open : IsOpen W := hDG_closed.isOpen_compl.connectedComponentIn
    obtain ⟨y, hyW, hyM⟩ := _root_.mem_closure_iff.mp hxcl W hW_open (mem_connectedComponentIn hxG)
    rcases hyM with (hyIn | hye) | hyOut
    · have hEq : W = Uin := (connectedComponentIn_eq hyW).trans (connectedComponentIn_eq hyIn).symm
      exact hxM (Or.inl (Or.inl (hEq ▸ mem_connectedComponentIn hxG)))
    · exact connectedComponentIn_subset D_Gᶜ x hyW (Or.inr hye)
    · have hEq : W = Uout :=
        (connectedComponentIn_eq hyW).trans (connectedComponentIn_eq hyOut).symm
      exact hxM (Or.inr (hEq ▸ mem_connectedComponentIn hxG))
  have hother_comp : ∀ (x : ℂ) (hx : x ∈ D_Gᶜ),
      connectedComponentIn D_Gᶜ x ≠ Uin → connectedComponentIn D_Gᶜ x ≠ Uout →
      connectedComponentIn D_Hᶜ x = connectedComponentIn D_Gᶜ x ∧
        Disjoint e (closure (connectedComponentIn D_Gᶜ x)) := by
    intro x hx hneIn hneOut
    let W := connectedComponentIn D_Gᶜ x
    have hW_open : IsOpen W := hDG_closed.isOpen_compl.connectedComponentIn
    have hW_disj_Umerge : Disjoint W Umerge := by
      refine Set.disjoint_left.mpr fun y hyW hyM ↦ ?_
      rcases hyM with (hyIn | hye) | hyOut
      · exact hneIn ((connectedComponentIn_eq hyW).trans (connectedComponentIn_eq hyIn).symm)
      · exact connectedComponentIn_subset D_Gᶜ x hyW (Or.inr hye)
      · exact hneOut ((connectedComponentIn_eq hyW).trans (connectedComponentIn_eq hyOut).symm)
    have hdisj_cl : Disjoint e (closure W) := by
      refine Set.disjoint_left.mpr fun w hw hwcl ↦ ?_
      obtain ⟨y, hyP, hyW⟩ := _root_.mem_closure_iff.mp hwcl (P w hw) (hP_open w hw) (hP_mem w hw)
      exact Set.disjoint_left.mp hW_disj_Umerge hyW (hP_sub_Umerge w hw hyP)
    refine ⟨Subset.antisymm ?_ (connectedComponentIn_mono x hsub_compl), hdisj_cl⟩
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hW_open
      ⟨x, mem_connectedComponentIn (hsub_compl hx), mem_connectedComponentIn hx⟩ ?_
    intro y ⟨hycl, hyH⟩
    by_contra hyW
    have hye : y ∉ e := fun h ↦ Set.disjoint_left.mp hdisj_cl h hycl
    have hyG : y ∈ D_Gᶜ := fun h ↦ h.elim (connectedComponentIn_subset D_Hᶜ x hyH) hye
    let Wy := connectedComponentIn D_Gᶜ y
    obtain ⟨z, hzWy, hzW⟩ := _root_.mem_closure_iff.mp hycl Wy
      hDG_closed.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hyG)
    have hEq : Wy = W := (connectedComponentIn_eq hzWy).trans (connectedComponentIn_eq hzW).symm
    exact hyW (by change y ∈ W; rw [← hEq]; exact mem_connectedComponentIn hyG)
  let incl : ↥D_Gᶜ → ↥D_Hᶜ := fun x ↦ ⟨x.val, hsub_compl x.property⟩
  have hincl_cont : Continuous incl := continuous_subtypeVal.subtype_mk _
  let Ψ : {f : ConnectedComponents ↥D_Gᶜ // f ≠ f₂} → ConnectedComponents ↥D_Hᶜ :=
    fun f ↦ hincl_cont.connectedComponentsMap f.val
  have hΨ_inj : Function.Injective Ψ := by
    rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ hEq
    obtain ⟨x₁, hx₁, rfl, h1⟩ := exists_faceSet_eq_connectedComponentIn g₁
    obtain ⟨x₂, hx₂, rfl, h2⟩ := exists_faceSet_eq_connectedComponentIn g₂
    have hH : connectedComponentIn D_Hᶜ x₁ = connectedComponentIn D_Hᶜ x₂ :=
      (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
        (hsub_compl hx₁) (hsub_compl hx₂)).mp hEq
    have h1_ne_Uout : connectedComponentIn D_Gᶜ x₁ ≠ Uout := fun h ↦
      hg₁ (faceSet_injective (by rw [h1, hf₂_face, h]))
    have h2_ne_Uout : connectedComponentIn D_Gᶜ x₂ ≠ Uout := fun h ↦
      hg₂ (faceSet_injective (by rw [h2, hf₂_face, h]))
    apply Subtype.ext
    by_cases h1In : connectedComponentIn D_Gᶜ x₁ = Uin
    · have hx₁_Uin : x₁ ∈ Uin := h1In ▸ mem_connectedComponentIn hx₁
      have hH1 : connectedComponentIn D_Hᶜ x₁ = Umerge := by
        have hEq1 : connectedComponentIn D_Hᶜ x₁ = connectedComponentIn D_Hᶜ (zin w₀ hw₀) :=
          (connectedComponentIn_eq (hUmerge_comp ▸ Or.inl (Or.inl hx₁_Uin))).symm
        exact hEq1.trans hUmerge_comp
      have hx₂_M : x₂ ∈ Umerge := hH1 ▸ hH ▸ mem_connectedComponentIn (hsub_compl hx₂)
      rcases hx₂_M with (hx₂In | hx₂e) | hx₂Out
      · exact faceSet_injective (by
          rw [h1, h2, h1In, (connectedComponentIn_eq hx₂In).symm])
      · exact (hx₂ (Or.inr hx₂e)).elim
      · exact (h2_ne_Uout (connectedComponentIn_eq hx₂Out).symm).elim
    · have hH1 : connectedComponentIn D_Hᶜ x₁ = connectedComponentIn D_Gᶜ x₁ :=
        (hother_comp x₁ hx₁ h1In h1_ne_Uout).1
      have hx₂_G1 : x₂ ∈ connectedComponentIn D_Gᶜ x₁ :=
        hH1 ▸ hH ▸ mem_connectedComponentIn (hsub_compl hx₂)
      exact (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hx₁ hx₂).mpr
        (connectedComponentIn_eq hx₂_G1)
  have hΨ_surj : Function.Surjective Ψ := by
    intro c
    obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    by_cases hxe : x ∈ e
    · refine ⟨⟨f₁, hf₁_ne_f₂⟩, ?_⟩
      refine (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
        (hsub_compl (hPin_sub w₀ hw₀ (hzin w₀ hw₀))) hx).mpr ?_
      exact connectedComponentIn_eq (hUmerge_comp.symm ▸ Or.inl (Or.inr hxe))
    · have hxG : x ∈ D_Gᶜ := fun h ↦ h.elim hx hxe
      let g : ConnectedComponents ↥D_Gᶜ := ConnectedComponents.mk ⟨x, hxG⟩
      by_cases hg : g = f₂
      · refine ⟨⟨f₁, hf₁_ne_f₂⟩, ?_⟩
        have hxUout : x ∈ Uout := by
          have := congrArg (faceSet D_G) hg
          rw [faceSet_mk hxG, hf₂_face] at this
          exact this ▸ mem_connectedComponentIn hxG
        refine (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
          (hsub_compl (hPin_sub w₀ hw₀ (hzin w₀ hw₀))) hx).mpr ?_
        exact connectedComponentIn_eq (hUmerge_comp.symm ▸ Or.inr hxUout)
      · exact ⟨⟨g, hg⟩, rfl⟩
  refine ⟨f₁, f₂, hf₁_ne_f₂, ⟨Equiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩⟩, fun f ↦ ?_⟩
  constructor
  · rintro ⟨w, hwe, hwfr⟩
    obtain ⟨x, hx, rfl, hface⟩ := exists_faceSet_eq_connectedComponentIn f
    rw [hface] at hwfr
    by_contra hne
    push Not at hne
    have hneIn : connectedComponentIn D_Gᶜ x ≠ Uin := fun h ↦
      hne.1 (faceSet_injective (by rw [hface, hf₁_face, h]))
    have hneOut : connectedComponentIn D_Gᶜ x ≠ Uout := fun h ↦
      hne.2 (faceSet_injective (by rw [hface, hf₂_face, h]))
    exact Set.disjoint_left.mp (hother_comp x hx hneIn hneOut).2 hwe hwfr.1
  · rintro (rfl | rfl)
    · refine ⟨w₀, hw₀, ?_, ?_⟩
      · rw [hf₁_face, _root_.mem_closure_iff]
        intro U hU hw₀U
        obtain ⟨y, hyUP, hyB⟩ := _root_.mem_closure_iff.mp
          (mem_closure_ball_of_mem_sphere (he_sub hw₀)) _ (hU.inter (hP_open w₀ hw₀))
          ⟨hw₀U, hP_mem w₀ hw₀⟩
        exact ⟨y, hyUP.1, hPin_sub_Uin w₀ hw₀ ⟨hyUP.2, hyB⟩⟩
      · intro hw₀int
        exact faceSet_subset_compl f₁ (interior_subset hw₀int) (Or.inr hw₀)
    · refine ⟨w₀, hw₀, ?_, ?_⟩
      · rw [hf₂_face, _root_.mem_closure_iff]
        intro U hU hw₀U
        obtain ⟨y, hyUP, hyB⟩ := _root_.mem_closure_iff.mp
          (mem_closure_compl_closedBall_of_mem_sphere (he_sub hw₀)) _ (hU.inter (hP_open w₀ hw₀))
          ⟨hw₀U, hP_mem w₀ hw₀⟩
        exact ⟨y, hyUP.1, hPout_sub_Uout w₀ hw₀ ⟨hyUP.2, hyB⟩⟩
      · intro hw₀int
        exact faceSet_subset_compl f₂ (interior_subset hw₀int) (Or.inr hw₀)

/-- Deleting a non-bridge edge `s(u, v)` from a finite planar drawing merges two distinct faces
`f₁ ≠ f₂` into one (leaving all other faces in bijection), and `f₁, f₂` are precisely the faces
whose frontier meets `edgeInterior γ s(u, v)`. -/
theorem IsPlanarDrawing.cycle_edge_faces [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v : V} (h : G.Adj u v) (hcyc : ¬ G.IsBridge s(u, v)) :
    ∃ f₁ f₂ : ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ,
      f₁ ≠ f₂ ∧
      Nonempty ({f : ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ // f ≠ f₂} ≃
        ConnectedComponents
          ↥(planarDrawingSet (G.deleteEdges {s(u, v)}) ν
            (fun _ _ h' ↦ γ (deleteEdges_le _ h')))ᶜ) ∧
      ∀ f : ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ,
        (edgeInterior γ s(u, v) ∩ frontier (faceSet (planarDrawingSet G ν γ) f)).Nonempty ↔
          f = f₁ ∨ f = f₂ := by
  classical
  let H := G.deleteEdges {s(u, v)}
  let γH : ∀ ⦃a b : V⦄, H.Adj a b → _root_.Path (ν a) (ν b) := fun _ _ h' ↦ γ (deleteEdges_le _ h')
  have hDH : H.IsPlanarDrawing ν γH := hD.mono (deleteEdges_le _)
  have hreach : H.Reachable u v := not_not.mp ((isBridge_iff (G := G)).not.mp hcyc)
  obtain ⟨w⟩ := hreach
  let p : H.Walk u v := w.toPath.val
  have hp : p.IsPath := w.toPath.property
  let α : _root_.Path (ν u) (ν v) := walkPath γH p
  let β : _root_.Path (ν u) (ν v) := γ h
  have hα_inj : Injective α := hDH.injective_walkPath hp h.ne
  have hβ_inj : Injective β := hD.injective_arc h
  have hmeet : range α ∩ range β = {ν u, ν v} := by
    refine Subset.antisymm (fun z ⟨hzα, hzβ⟩ ↦ ?_) ?_
    · by_cases hzu : z = ν u
      · exact Or.inl hzu
      · by_cases hzv : z = ν v
        · exact Or.inr hzv
        · have hzα' : z ∈ α '' Ioo (0 : unitInterval) 1 := by
            rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hα_inj]
            exact ⟨hzα, fun hm ↦ hm.elim hzu hzv⟩
          have hzβ' : z ∈ β '' Ioo (0 : unitInterval) 1 := by
            rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hβ_inj]
            exact ⟨hzβ, fun hm ↦ hm.elim hzu hzv⟩
          rw [hDH.mem_walkPath_image_Ioo_iff hp h.ne] at hzα'
          rcases hzα' with ⟨x, _, _, _, rfl⟩ | ⟨a, b, hab, _, hzioo⟩
          · exact (hD.vertex_notMem_image_Ioo h x hzβ').elim
          · have hne : s(u, v) ≠ s(a, b) := Ne.symm (deleteEdges_adj.mp hab).2
            exact (Set.disjoint_left.mp
              (hD.disjoint_image_Ioo h (deleteEdges_le _ hab) hne) hzβ' hzioo).elim
    · rintro _ (rfl | rfl)
      · exact ⟨α.source_mem_range, β.source_mem_range⟩
      · exact ⟨α.target_mem_range, β.target_mem_range⟩
  have hC : TauCeti.IsJordanCurve (range α ∪ range β) :=
    TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair hα_inj hβ_inj hmeet
  obtain ⟨Φ, hΦsph, -, -⟩ := hC.exists_homeomorph_image_sphere
  let D_H := planarDrawingSet H ν γH
  let D_G := planarDrawingSet G ν γ
  let e_open := γ h '' Ioo (0 : unitInterval) 1
  have hDG_eq : D_G = D_H ∪ e_open := planarDrawingSet_eq_union_image_Ioo hD h
  have hdisj : Disjoint D_H e_open := disjoint_planarDrawingSet_deleteEdges_image_Ioo hD h
  let D_H' := Φ.symm '' D_H
  let e' := Φ.symm '' e_open
  have hDH'_closed : IsClosed D_H' :=
    (isCompact_planarDrawingSet.image Φ.symm.continuous).isClosed
  have he_conn : IsConnected e_open := by
    have hIoo_ne : (Ioo (0 : unitInterval) 1).Nonempty :=
      ⟨⟨1 / 2, by norm_num, by norm_num⟩,
        ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩⟩
    exact ⟨hIoo_ne.image (γ h), isPreconnected_Ioo.image (γ h) (γ h).continuous.continuousOn⟩
  have he'_conn : IsConnected e' := he_conn.image Φ.symm Φ.symm.continuous.continuousOn
  have hdisj' : Disjoint D_H' e' := Set.disjoint_image_of_injective Φ.symm.injective hdisj
  have hC_sub_DG : range α ∪ range β ⊆ D_G := by
    refine union_subset ((range_walkPath_subset_planarDrawingSet p).trans
      (planarDrawingSet_mono (deleteEdges_le _))) ?_
    intro z hz
    exact mem_planarDrawingSet_iff.mpr (Or.inr ⟨u, v, h, hz⟩)
  have he'_sub : e' ⊆ Metric.sphere (0 : ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    have hzC : z ∈ range α ∪ range β := Or.inr (image_subset_range _ _ hz)
    rw [← hΦsph] at hzC
    obtain ⟨w, hw, rfl⟩ := hzC
    rwa [Φ.symm_apply_apply]
  have hsph_sub : Metric.sphere (0 : ℂ) 1 ⊆ D_H' ∪ e' := by
    rw [← Set.image_union, ← hDG_eq]
    intro w hw
    have hΦw : Φ w ∈ D_G := hC_sub_DG (hΦsph ▸ mem_image_of_mem Φ hw)
    exact ⟨Φ w, hΦw, Φ.symm_apply_apply w⟩
  obtain ⟨f₁', f₂', hfne', ⟨eqv'⟩, hinc'⟩ :=
    sphere_arc_split hDH'_closed he'_conn hdisj' he'_sub hsph_sub
  have hΦ_DG : Φ '' (D_H' ∪ e') = D_G := by
    rw [← Set.image_union, ← hDG_eq, Set.image_image]
    simp
  have hΦ_DH : Φ '' D_H' = D_H := by
    rw [Set.image_image]
    simp
  let eG : ConnectedComponents ↥(D_H' ∪ e')ᶜ ≃ ConnectedComponents ↥D_Gᶜ :=
    (homeomorphComplComponents Φ (D_H' ∪ e')).trans
      (Equiv.cast (congrArg (fun S : Set ℂ ↦ ConnectedComponents ↥Sᶜ) hΦ_DG))
  let eH : ConnectedComponents ↥D_H'ᶜ ≃ ConnectedComponents ↥D_Hᶜ :=
    (homeomorphComplComponents Φ D_H').trans
      (Equiv.cast (congrArg (fun S : Set ℂ ↦ ConnectedComponents ↥Sᶜ) hΦ_DH))
  have heG_face : ∀ g : ConnectedComponents ↥(D_H' ∪ e')ᶜ,
      faceSet D_G (eG g) = Φ '' faceSet (D_H' ∪ e') g := fun g ↦
    (faceSet_cast hΦ_DG _).trans (faceSet_homeomorphComplComponents Φ (D_H' ∪ e') g)
  let f₁ := eG f₁'
  let f₂ := eG f₂'
  have hfne : f₁ ≠ f₂ := fun hEq ↦ hfne' (eG.injective hEq)
  let eqv_sub : {f : ConnectedComponents ↥D_Gᶜ // f ≠ f₂} ≃
      {f' : ConnectedComponents ↥(D_H' ∪ e')ᶜ // f' ≠ f₂'} :=
    { toFun := fun f ↦ ⟨eG.symm f.val, fun hEq ↦ f.property (eG.symm_apply_eq.mp hEq)⟩
      invFun := fun f' ↦ ⟨eG f'.val, fun hEq ↦ f'.property (eG.injective hEq)⟩
      left_inv := fun f ↦ Subtype.ext (eG.apply_symm_apply f.val)
      right_inv := fun f' ↦ Subtype.ext (eG.symm_apply_apply f'.val) }
  refine ⟨f₁, f₂, hfne, ⟨(eqv_sub.trans eqv').trans eH⟩, fun f ↦ ?_⟩
  rw [hD.edgeInterior_mk h]
  have hΦe' : Φ '' e' = e_open := by
    rw [Set.image_image]
    simp
  have hface_f : faceSet D_G f = Φ '' faceSet (D_H' ∪ e') (eG.symm f) := by
    simpa using heG_face (eG.symm f)
  have hfr_f : frontier (faceSet D_G f) = Φ '' frontier (faceSet (D_H' ∪ e') (eG.symm f)) := by
    rw [hface_f, ← Φ.image_frontier]
  have hinter : (e_open ∩ frontier (faceSet D_G f)).Nonempty ↔
      (e' ∩ frontier (faceSet (D_H' ∪ e') (eG.symm f))).Nonempty := by
    rw [← hΦe', hfr_f, ← Set.image_inter Φ.injective, Set.image_nonempty]
  rw [hinter, hinc' (eG.symm f)]
  constructor
  · rintro (hEq | hEq)
    · exact Or.inl (eG.symm_apply_eq.mp hEq)
    · exact Or.inr (eG.symm_apply_eq.mp hEq)
  · rintro (rfl | rfl)
    · exact Or.inl (eG.symm_apply_apply f₁')
    · exact Or.inr (eG.symm_apply_apply f₂')

end CycleEdge

end SimpleGraph
