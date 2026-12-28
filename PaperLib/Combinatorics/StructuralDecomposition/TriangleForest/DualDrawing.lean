/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.TriangleForest.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.TriangleForest.DualDefs
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarCircuit

import PaperLib.Combinatorics.StructuralDecomposition.TriangleForest.ConvexFaces
import PaperLib.Combinatorics.StructuralDecomposition.TriangleForest.Dual
import PaperLib.Topology.Path.Arc
import PaperLib.Topology.SurfaceMappingClass.PlanarPolygonal
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Preservation

/-!
# A Circuit-Graph Drawing of the Dual Minus One Face

For a triangulated convex drawing of a `3`-connected graph without separating triangles, and
any face `v`, the dual graph minus `v` is a circuit graph (in the sense of
`ChenYuPlanar.IsCircuitGraph`) whose outer cycle contains every neighbour of `v`. This is what
Thomassen's Tutte-path theorem needs in the dual argument of the planar triangle-forest theorem
(C. Thomassen, *Decomposing a planar graph into degenerate graphs*, J. Combin. Theory Ser. B 65
(1995), 305--314, Theorem 4.1). The dual is drawn inside the faces (a point in each face, edges bent
at the midpoint of the shared edge); when `v` is a bounded face the drawing is inverted about a
point of `v`, which makes the region of `v` the unbounded face.

## Construction

* Every bounded face `F` gets a point `facePt F` of its open polygon; a dual edge across the edge
  `uw` of `G` is drawn from the point of one face to the midpoint of `uw` and on to the point of the
  other face.
* For `v` the outer face, this drawing of the bounded faces is used as it is. The neighbours of the
  outer face escape through the midpoints of the outer edges to the outside of the outer polygon.
* For `v` a bounded face with point `p`, everything is mapped by `z ↦ (z - p)⁻¹`; the outer face
  goes to `0`, and its edges are the images of the rays from `p` through the midpoints of the outer
  edges, which become straight segments ending at `0`. The neighbours of `v` escape towards `p`,
  that is, to far away.
* The outer cycle comes from `ChenYuPlanar.exists_isOuterCycleDrawing`; a vertex with an escape
  path avoiding the drawing lies on it. The circuit-graph conditions follow from the
  `3`-connectivity of the dual graph.
-/

public section

namespace SimpleGraph

open PaperLib.PlanarTriangleForest

namespace ConvexDrawing

open Function Set

variable {V : Type*} {G : SimpleGraph V}

/-! ### Plane geometry of strictly convex polygons -/

section Geometry

/-- The midpoint of `a` and `b`, written with real scalars. -/
private noncomputable def emid (a b : ℂ) : ℂ := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b

private lemma emid_comm (a b : ℂ) : emid a b = emid b a := add_comm _ _

private lemma emid_mem_openSegment (a b : ℂ) : emid a b ∈ openSegment ℝ a b :=
  ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩

private lemma cross2D_emid (a b : ℂ) : cross2D (b - a) (emid a b - a) = 0 := by
  have h : emid a b - a = (1 / 2 : ℝ) • (b - a) := by
    simp only [emid, Complex.real_smul]; push_cast; ring
  rw [h, cross2D_smul_right, cross2D_self, mul_zero]

private lemma convex_comb_sub {a b : ℝ} (hab : a + b = 1) (c m x : ℂ) :
    a • c + b • m - x = a • (c - x) + b • (m - x) := by
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  simp only [Complex.real_smul]
  linear_combination x * hab'

variable {ν : V → ℂ} {L : List V}

private lemma cross_nonneg_of_hasDirEdge {u w : V} (h : hasDirEdge L u w) {z : ℂ}
    (hz : z ∈ polyClosed ν L) : 0 ≤ cross2D (ν w - ν u) (z - ν u) := by
  obtain ⟨i, hi, rfl, rfl⟩ := h
  exact mem_polyClosed_iff.mp hz ⟨i, hi⟩

private lemma cross_pos_of_hasDirEdge {u w : V} (h : hasDirEdge L u w) {z : ℂ}
    (hz : z ∈ polyOpen ν L) : 0 < cross2D (ν w - ν u) (z - ν u) := by
  obtain ⟨i, hi, rfl, rfl⟩ := h
  exact mem_polyOpen_iff.mp hz ⟨i, hi⟩

private lemma mem_left_of_hasDirEdge {u w : V} (h : hasDirEdge L u w) : u ∈ L := by
  obtain ⟨i, hi, rfl, -⟩ := h
  exact List.getElem_mem hi

private lemma mem_right_of_hasDirEdge {u w : V} (h : hasDirEdge L u w) : w ∈ L := by
  obtain ⟨i, hi, -, rfl⟩ := h
  exact List.getElem_mem _

private lemma emid_mem_polyClosed (hL : IsStrictConvexPoly ν L) {u w : V}
    (h : hasDirEdge L u w) : emid (ν u) (ν w) ∈ polyClosed ν L :=
  convex_polyClosed ν L (hL.mem_polyClosed_of_mem (mem_left_of_hasDirEdge h))
    (hL.mem_polyClosed_of_mem (mem_right_of_hasDirEdge h)) (by norm_num) (by norm_num)
    (by norm_num)

/-- A segment from a point of the open polygon to a point of the closed one lies in the open
polygon, except possibly for its far endpoint. -/
private lemma segment_subset_insert_polyOpen {c m : ℂ} (hc : c ∈ polyOpen ν L)
    (hm : m ∈ polyClosed ν L) : segment ℝ c m ⊆ insert m (polyOpen ν L) := by
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  rcases ha.eq_or_lt with rfl | ha'
  · left
    rw [zero_add] at hab
    rw [hab, zero_smul, one_smul, zero_add]
  · right
    rw [mem_polyOpen_iff]
    intro i
    rw [convex_comb_sub hab, cross2D_add_right, cross2D_smul_right, cross2D_smul_right]
    exact add_pos_of_pos_of_nonneg (mul_pos ha' (mem_polyOpen_iff.mp hc i))
      (mul_nonneg hb (mem_polyClosed_iff.mp hm i))

/-- Beyond a point `m` on the line of a side, the ray from a point strictly inside that side
leaves the closed polygon. -/
private lemma ray_notMem_polyClosed {u w : V} (h : hasDirEdge L u w) {c m : ℂ}
    (hc : 0 < cross2D (ν w - ν u) (c - ν u)) (hm : cross2D (ν w - ν u) (m - ν u) = 0)
    {lam : ℝ} (hlam : 1 < lam) : c + lam • (m - c) ∉ polyClosed ν L := by
  intro hz
  have h1 := cross_nonneg_of_hasDirEdge h hz
  have hsub : c + lam • (m - c) - ν u = (1 - lam) • (c - ν u) + lam • (m - ν u) := by
    simp only [Complex.real_smul]; push_cast; ring
  rw [hsub, cross2D_add_right, cross2D_smul_right, cross2D_smul_right, hm, mul_zero,
    add_zero] at h1
  nlinarith

/-- Two boundary points on the same ray from an inner point coincide. -/
private lemma eq_of_smul_sub_eq {u w u' w' : V} (h : hasDirEdge L u w)
    (h' : hasDirEdge L u' w') {c m m' : ℂ} (hc : 0 < cross2D (ν w - ν u) (c - ν u))
    (hc' : 0 < cross2D (ν w' - ν u') (c - ν u')) (hm0 : cross2D (ν w - ν u) (m - ν u) = 0)
    (hm0' : cross2D (ν w' - ν u') (m' - ν u') = 0) (hm : m ∈ polyClosed ν L)
    (hm' : m' ∈ polyClosed ν L) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (heq : a • (m - c) = b • (m' - c)) : m = m' := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · refine absurd ?_ (ray_notMem_polyClosed h' hc' hm0' ((one_lt_div ha).mpr hab))
    have hm_eq : m = c + (b / a) • (m' - c) := by
      rw [div_eq_inv_mul, mul_smul, ← heq, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
      abel
    rwa [← hm_eq]
  · exact sub_left_injective (smul_right_injective ℂ ha.ne' heq)
  · refine absurd ?_ (ray_notMem_polyClosed h hc hm0 ((one_lt_div hb).mpr hab))
    have hm_eq : m' = c + (a / b) • (m - c) := by
      rw [div_eq_inv_mul, mul_smul, heq, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
      abel
    rwa [← hm_eq]

/-- Two segments from an inner point to boundary points meet only at the inner point, unless the
boundary points coincide. -/
private lemma eq_of_mem_segment_inter {u w u' w' : V} (h : hasDirEdge L u w)
    (h' : hasDirEdge L u' w') {c m m' z : ℂ} (hc : 0 < cross2D (ν w - ν u) (c - ν u))
    (hc' : 0 < cross2D (ν w' - ν u') (c - ν u')) (hm0 : cross2D (ν w - ν u) (m - ν u) = 0)
    (hm0' : cross2D (ν w' - ν u') (m' - ν u') = 0) (hm : m ∈ polyClosed ν L)
    (hm' : m' ∈ polyClosed ν L) (hz : z ∈ segment ℝ c m) (hz' : z ∈ segment ℝ c m')
    (hzc : z ≠ c) : m = m' := by
  simp only [segment_eq_image', mem_image] at hz hz'
  obtain ⟨a, ⟨ha0, -⟩, rfl⟩ := hz
  obtain ⟨b, ⟨hb0, -⟩, hb⟩ := hz'
  have ha : a ≠ 0 := by
    rintro rfl
    apply hzc
    simp
  have hb' : b ≠ 0 := by
    rintro rfl
    apply hzc
    rw [← hb]
    simp
  exact eq_of_smul_sub_eq h h' hc hc' hm0 hm0' hm hm' (lt_of_le_of_ne ha0 (Ne.symm ha))
    (lt_of_le_of_ne hb0 (Ne.symm hb')) (add_left_cancel hb).symm

private lemma cross_pos_of_ball {e x z : ℂ} (he : e ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ z' ∈ Metric.ball z ε, 0 ≤ cross2D e (z' - x)) : 0 < cross2D e (z - x) := by
  by_contra hle
  push Not at hle
  have hn : 0 < ‖e‖ := norm_pos_iff.mpr he
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ‖e‖ < ε := by
    refine ⟨ε / (2 * ‖e‖), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hmem : z - δ • (Complex.I * e) ∈ Metric.ball z ε := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, norm_mul,
      Complex.norm_I, one_mul, Real.norm_eq_abs, abs_of_pos hδ]
    exact hδε
  have h1 := h _ hmem
  rw [show z - δ • (Complex.I * e) - x = (z - x) - δ • (Complex.I * e) by abel,
    cross2D_sub_right, cross2D_smul_right, cross2D_I_mul_right] at h1
  have hsq := Complex.normSq_pos.mpr he
  nlinarith

/-- An open set inside a closed strictly convex polygon lies in the open polygon. -/
private lemma mem_polyOpen_of_isOpen_subset (hL : IsStrictConvexPoly ν L) {O : Set ℂ}
    (hO : IsOpen O) (hOL : O ⊆ polyClosed ν L) {z : ℂ} (hz : z ∈ O) : z ∈ polyOpen ν L := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO z hz
  rw [mem_polyOpen_iff]
  intro i
  exact cross_pos_of_ball (hL.edge_ne_zero i) hε fun z' hz' ↦
    mem_polyClosed_iff.mp (hOL (hball hz')) i

end Geometry

/-! ### Faces of the convex drawing -/

section Faces

/-- A chosen point inside a bounded face. -/
private noncomputable def facePt (D : ConvexDrawing G) (F : {F : List V // F ∈ D.faces}) : ℂ :=
  (D.faces_convex F.val F.property).polyOpen_nonempty.some

private lemma facePt_mem (D : ConvexDrawing G) (F : {F : List V // F ∈ D.faces}) :
    D.facePt F ∈ polyOpen D.ν F.val :=
  (D.faces_convex F.val F.property).polyOpen_nonempty.some_mem

private lemma disjoint_polyOpen [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) {F F' : {F : List V // F ∈ D.faces}} (hne : F ≠ F') :
    Disjoint (polyOpen D.ν F.val) (polyOpen D.ν F'.val) :=
  (D.partition hdeg).2.1 F.val F.property F'.val F'.property fun h ↦ hne (Subtype.ext h)

private lemma facePt_injective [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) : Injective D.facePt := by
  intro F F' h
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_polyOpen hdeg hne) (D.facePt_mem F)
    (by rw [h]; exact D.facePt_mem F')

private lemma emid_notMem_polyOpen [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) {u w : V} (huw : G.Adj u w)
    (F : {F : List V // F ∈ D.faces}) : emid (D.ν u) (D.ν w) ∉ polyOpen D.ν F.val := fun hm ↦
  Set.disjoint_left.mp (D.edge_openSegment_disjoint_polyOpen hdeg F.property huw)
    (emid_mem_openSegment _ _) hm

private lemma emid_injective {D : ConvexDrawing G} {u w u' w' : V} (h : G.Adj u w)
    (h' : G.Adj u' w') (heq : emid (D.ν u) (D.ν w) = emid (D.ν u') (D.ν w')) :
    s(u, w) = s(u', w') := by
  by_contra hne
  have hdisj := D.planar.disjoint_image_Ioo h h' hne
  simp only [segment_image_Ioo_eq_openSegment] at hdisj
  exact Set.disjoint_left.mp hdisj (emid_mem_openSegment _ _)
    (by rw [heq]; exact emid_mem_openSegment _ _)

private lemma polyClosed_subset_outer [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) (F : {F : List V // F ∈ D.faces}) :
    polyClosed D.ν F.val ⊆ polyClosed D.ν D.outer :=
  (D.partition hdeg).1 F.val F.property

private lemma polyOpen_subset_outer [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) (F : {F : List V // F ∈ D.faces}) :
    polyOpen D.ν F.val ⊆ polyOpen D.ν D.outer := fun _ hz ↦
  mem_polyOpen_of_isOpen_subset D.outer_convex (isOpen_polyOpen _ _)
    ((polyOpen_subset_polyClosed _ _).trans (polyClosed_subset_outer hdeg F)) hz

private lemma facePt_mem_outer [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) (F : {F : List V // F ∈ D.faces}) :
    D.facePt F ∈ polyClosed D.ν D.outer :=
  polyClosed_subset_outer hdeg F (polyOpen_subset_polyClosed _ _ (D.facePt_mem F))

private lemma emid_mem_polyClosed_outer (D : ConvexDrawing G) (u w : V) :
    emid (D.ν u) (D.ν w) ∈ polyClosed D.ν D.outer :=
  convex_polyClosed _ _ (D.verts_in_outer u) (D.verts_in_outer w) (by norm_num) (by norm_num)
    (by norm_num)

end Faces

/-! ### Darts, midpoints and shared edges -/

section Darts

/-- `m` is the midpoint of a dart of the face `f`. -/
private def IsDartMid (D : ConvexDrawing G) (f : D.DualVert) (m : ℂ) : Prop :=
  ∃ u w, D.faceDart f u w ∧ m = emid (D.ν u) (D.ν w)

private lemma IsDartMid.notMem_polyOpen [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) {f : D.DualVert} {m : ℂ} (hm : D.IsDartMid f m)
    (F : {F : List V // F ∈ D.faces}) : m ∉ polyOpen D.ν F.val := by
  obtain ⟨u, w, h, rfl⟩ := hm
  exact emid_notMem_polyOpen hdeg (D.adj_of_faceDart h) F

private lemma IsDartMid.mem_polyClosed_outer {D : ConvexDrawing G} {f : D.DualVert} {m : ℂ}
    (hm : D.IsDartMid f m) : m ∈ polyClosed D.ν D.outer := by
  obtain ⟨u, w, -, rfl⟩ := hm
  exact D.emid_mem_polyClosed_outer u w

private lemma isDartMid_some {D : ConvexDrawing G} {F : {F : List V // F ∈ D.faces}} {m : ℂ}
    (hm : D.IsDartMid (some F) m) : ∃ u w, hasDirEdge F.val u w ∧ m = emid (D.ν u) (D.ν w) := by
  obtain ⟨u, w, h, rfl⟩ := hm
  exact ⟨u, w, (D.faceDart_some F u w).mp h, rfl⟩

private lemma isDartMid_none {D : ConvexDrawing G} {m : ℂ} (hm : D.IsDartMid none m) :
    ∃ u w, hasDirEdge D.outer u w ∧ m = emid (D.ν u) (D.ν w) := by
  obtain ⟨u, w, h, rfl⟩ := hm
  exact ⟨w, u, (D.faceDart_none u w).mp h, emid_comm _ _⟩

private lemma IsDartMid.mem_polyClosed_some {D : ConvexDrawing G}
    {F : {F : List V // F ∈ D.faces}} {m : ℂ} (hm : D.IsDartMid (some F) m) :
    m ∈ polyClosed D.ν F.val := by
  obtain ⟨u, w, huw, rfl⟩ := isDartMid_some hm
  exact emid_mem_polyClosed (D.faces_convex F.val F.property) huw

/-- The midpoint of a shared edge of two faces, chosen symmetrically. -/
private noncomputable def dualMid (D : ConvexDrawing G) (f g : D.DualVert) : ℂ :=
  Classical.epsilon fun m : ℂ ↦
    ∃ u w, D.faceDart f u w ∧ D.faceDart g w u ∧ m = emid (D.ν u) (D.ν w)

private lemma dualMid_comm (D : ConvexDrawing G) (f g : D.DualVert) :
    D.dualMid f g = D.dualMid g f := by
  unfold dualMid
  congr 1
  funext m
  apply propext
  constructor <;> rintro ⟨u, w, h1, h2, rfl⟩ <;> exact ⟨w, u, h2, h1, emid_comm _ _⟩

private lemma dualMid_spec {D : ConvexDrawing G} {f g : D.DualVert} (h : D.dualGraph.Adj f g) :
    ∃ u w, D.faceDart f u w ∧ D.faceDart g w u ∧ D.dualMid f g = emid (D.ν u) (D.ν w) := by
  obtain ⟨-, u, w, h1, h2⟩ := (D.dualGraph_adj f g).mp h
  exact Classical.epsilon_spec (p := fun m : ℂ ↦
    ∃ u w, D.faceDart f u w ∧ D.faceDart g w u ∧ m = emid (D.ν u) (D.ν w))
    ⟨_, u, w, h1, h2, rfl⟩

private lemma isDartMid_dualMid {D : ConvexDrawing G} {f g : D.DualVert}
    (h : D.dualGraph.Adj f g) : D.IsDartMid f (D.dualMid f g) ∧ D.IsDartMid g (D.dualMid f g) := by
  obtain ⟨u, w, h1, h2, hm⟩ := dualMid_spec h
  exact ⟨⟨u, w, h1, hm⟩, ⟨w, u, h2, hm.trans (emid_comm _ _)⟩⟩

/-- Dual edges with the same midpoint are equal. -/
private lemma sym2_eq_of_emid_eq {D : ConvexDrawing G} {f g f' g' : D.DualVert}
    {u w u' w' : V} (h1 : D.faceDart f u w) (h2 : D.faceDart g w u) (h1' : D.faceDart f' u' w')
    (h2' : D.faceDart g' w' u') (heq : emid (D.ν u) (D.ν w) = emid (D.ν u') (D.ν w')) :
    s(f, g) = s(f', g') := by
  have huw := D.adj_of_faceDart h1
  rcases Sym2.eq_iff.mp (emid_injective huw (D.adj_of_faceDart h1') heq) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [D.eq_of_faceDart h1 h1', D.eq_of_faceDart h2 h2']
  · rw [D.eq_of_faceDart h1 h2', D.eq_of_faceDart h2 h1', Sym2.eq_swap]

private lemma sym2_eq_of_dualMid_eq {D : ConvexDrawing G} {f g f' g' : D.DualVert}
    (h : D.dualGraph.Adj f g) (h' : D.dualGraph.Adj f' g')
    (heq : D.dualMid f g = D.dualMid f' g') : s(f, g) = s(f', g') := by
  obtain ⟨u, w, h1, h2, hm⟩ := dualMid_spec h
  obtain ⟨u', w', h1', h2', hm'⟩ := dualMid_spec h'
  exact sym2_eq_of_emid_eq h1 h2 h1' h2' (hm.symm.trans (heq.trans hm'))

end Darts

/-! ### Half-edges of the dual drawing -/

section Halves

/-- The chosen point of a bounded face (`0` for the outer face, where it is not used). -/
private noncomputable def refPt (D : ConvexDrawing G) : D.DualVert → ℂ
  | none => 0
  | some F => D.facePt F

/-- `z` lies on the half of a dual edge inside the face `f` (bend point `m`), other than the point
of `f`. For the outer face (only drawn when `v` is a bounded face) this half is the ray from the
point of `v` through `m`, beyond `m`. -/
private def InHalf (D : ConvexDrawing G) (v f : D.DualVert) (m z : ℂ) : Prop :=
  match f with
  | some F => z ∈ segment ℝ (D.facePt F) m ∧ z ≠ D.facePt F
  | none => ∃ lam : ℝ, 1 ≤ lam ∧ z = D.refPt v + lam • (m - D.refPt v)

private lemma InHalf.mem_or_eq {D : ConvexDrawing G} {v : D.DualVert}
    {F : {F : List V // F ∈ D.faces}} {m z : ℂ} (hm : D.IsDartMid (some F) m)
    (hz : D.InHalf v (some F) m z) : z ∈ polyOpen D.ν F.val ∨ z = m := by
  rcases segment_subset_insert_polyOpen (D.facePt_mem F) hm.mem_polyClosed_some hz.1 with h | h
  · exact Or.inr h
  · exact Or.inl h

private lemma InHalf.mem_outer_of_some [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) {v : D.DualVert} {F : {F : List V // F ∈ D.faces}}
    {m z : ℂ} (hm : D.IsDartMid (some F) m) (hz : D.InHalf v (some F) m z) :
    z ∈ polyClosed D.ν D.outer :=
  (convex_polyClosed _ _).segment_subset (facePt_mem_outer hdeg F) hm.mem_polyClosed_outer hz.1

private lemma InHalf.none_notMem_or_eq [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) {F₀ : {F : List V // F ∈ D.faces}} {m z : ℂ}
    (hm : D.IsDartMid none m) (hz : D.InHalf (some F₀) none m z) :
    z ∉ polyClosed D.ν D.outer ∨ z = m := by
  obtain ⟨lam, hlam, rfl⟩ := hz
  obtain ⟨u, w, huw, rfl⟩ := isDartMid_none hm
  rcases hlam.eq_or_lt with rfl | hlam'
  · right
    rw [one_smul]
    abel
  · left
    exact ray_notMem_polyClosed huw
      (cross_pos_of_hasDirEdge huw (polyOpen_subset_outer hdeg F₀ (D.facePt_mem F₀)))
      (cross2D_emid _ _) hlam'

private lemma not_inHalf_facePt [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) {v f : D.DualVert} (hfv : f ≠ v) {m : ℂ}
    (hm : D.IsDartMid f m) (F : {F : List V // F ∈ D.faces}) : ¬ D.InHalf v f m (D.facePt F) := by
  intro hz
  cases f with
  | some F' =>
    by_cases hFF : F' = F
    · subst hFF
      exact hz.2 rfl
    · rcases InHalf.mem_or_eq hm hz with h | h
      · exact Set.disjoint_left.mp (disjoint_polyOpen hdeg hFF) h (D.facePt_mem F)
      · exact IsDartMid.notMem_polyOpen hdeg hm F (by rw [← h]; exact D.facePt_mem F)
  | none =>
    cases v with
    | none => exact hfv rfl
    | some F₀ =>
      rcases InHalf.none_notMem_or_eq hdeg hm hz with h | h
      · exact h (facePt_mem_outer hdeg F)
      · exact IsDartMid.notMem_polyOpen hdeg hm F (by rw [← h]; exact D.facePt_mem F)

private lemma InHalf.notMem_polyOpen [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) {F₀ : {F : List V // F ∈ D.faces}} {f : D.DualVert}
    (hfv : f ≠ some F₀) {m z : ℂ} (hm : D.IsDartMid f m) (hz : D.InHalf (some F₀) f m z) :
    z ∉ polyOpen D.ν F₀.val := by
  intro hz0
  cases f with
  | some F =>
    have hFF : F ≠ F₀ := fun h ↦ hfv (congrArg some h)
    rcases InHalf.mem_or_eq hm hz with h | h
    · exact Set.disjoint_left.mp (disjoint_polyOpen hdeg hFF) h hz0
    · exact IsDartMid.notMem_polyOpen hdeg hm F₀ (h ▸ hz0)
  | none =>
    rcases InHalf.none_notMem_or_eq hdeg hm hz with h | h
    · exact h (polyClosed_subset_outer hdeg F₀ (polyOpen_subset_polyClosed _ _ hz0))
    · exact IsDartMid.notMem_polyOpen hdeg hm F₀ (h ▸ hz0)

private lemma InHalf.ne_facePt [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) {F₀ : {F : List V // F ∈ D.faces}} {f : D.DualVert}
    (hfv : f ≠ some F₀) {m z : ℂ} (hm : D.IsDartMid f m) (hz : D.InHalf (some F₀) f m z) :
    z ≠ D.facePt F₀ := fun h ↦
  InHalf.notMem_polyOpen hdeg hfv hm hz (by rw [h]; exact D.facePt_mem F₀)

private lemma inHalf_some_none [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) {F₀ F : {F : List V // F ∈ D.faces}} {m m' z : ℂ}
    (hm : D.IsDartMid (some F) m) (hm' : D.IsDartMid none m') (hne : m ≠ m')
    (hz : D.InHalf (some F₀) (some F) m z) (hz' : D.InHalf (some F₀) none m' z) : False := by
  rcases InHalf.none_notMem_or_eq hdeg hm' hz' with h | h
  · exact h (InHalf.mem_outer_of_some hdeg hm hz)
  · rcases InHalf.mem_or_eq hm hz with h' | h'
    · exact IsDartMid.notMem_polyOpen hdeg hm' F (h ▸ h')
    · exact hne (h'.symm.trans h)

/-- Halves of distinct dual edges (distinct bend points) are disjoint. -/
private lemma inHalf_disjoint [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) {v f f' : D.DualVert} (hfv : f ≠ v) (hf'v : f' ≠ v)
    {m m' z : ℂ} (hm : D.IsDartMid f m) (hm' : D.IsDartMid f' m') (hne : m ≠ m')
    (hz : D.InHalf v f m z) (hz' : D.InHalf v f' m' z) : False := by
  cases f with
  | some F =>
    cases f' with
    | some F' =>
      by_cases hFF : F = F'
      · subst hFF
        obtain ⟨u, w, huw, rfl⟩ := isDartMid_some hm
        obtain ⟨u', w', huw', rfl⟩ := isDartMid_some hm'
        have hF := D.faces_convex F.val F.property
        exact hne (eq_of_mem_segment_inter huw huw'
          (cross_pos_of_hasDirEdge huw (D.facePt_mem F))
          (cross_pos_of_hasDirEdge huw' (D.facePt_mem F)) (cross2D_emid _ _) (cross2D_emid _ _)
          (emid_mem_polyClosed hF huw) (emid_mem_polyClosed hF huw') hz.1 hz'.1 hz.2)
      · rcases InHalf.mem_or_eq hm hz with h | h <;>
          rcases InHalf.mem_or_eq hm' hz' with h' | h'
        · exact Set.disjoint_left.mp (disjoint_polyOpen hdeg hFF) h h'
        · exact IsDartMid.notMem_polyOpen hdeg hm' F (h' ▸ h)
        · exact IsDartMid.notMem_polyOpen hdeg hm F' (h ▸ h')
        · exact hne (h.symm.trans h')
    | none =>
      cases v with
      | none => exact hf'v rfl
      | some F₀ => exact inHalf_some_none hdeg hm hm' hne hz hz'
  | none =>
    cases v with
    | none => exact hfv rfl
    | some F₀ =>
      cases f' with
      | some F' => exact inHalf_some_none hdeg hm' hm (Ne.symm hne) hz' hz
      | none =>
        obtain ⟨lam, hlam, rfl⟩ := hz
        obtain ⟨lam', hlam', hz'⟩ := hz'
        obtain ⟨u, w, huw, rfl⟩ := isDartMid_none hm
        obtain ⟨u', w', huw', rfl⟩ := isDartMid_none hm'
        have hp := polyOpen_subset_outer hdeg F₀ (D.facePt_mem F₀)
        exact hne (eq_of_smul_sub_eq huw huw' (cross_pos_of_hasDirEdge huw hp)
          (cross_pos_of_hasDirEdge huw' hp) (cross2D_emid _ _) (cross2D_emid _ _)
          (emid_mem_polyClosed D.outer_convex huw) (emid_mem_polyClosed D.outer_convex huw')
          (by linarith) (by linarith) (add_left_cancel hz'))

end Halves

/-! ### The drawing: identity for the outer face, inversion for a bounded face -/

section Drawing

/-- Points where the map `invWarp v` is continuous: all points if `v` is the outer face, all but
the chosen point of `v` otherwise. -/
private def IsGood (D : ConvexDrawing G) (v : D.DualVert) (z : ℂ) : Prop :=
  v = none ∨ z ≠ D.refPt v

/-- The identity for the outer face; the inversion `z ↦ (z - p)⁻¹` about the chosen point `p` of a
bounded face. -/
private noncomputable def invWarp (D : ConvexDrawing G) : D.DualVert → ℂ → ℂ
  | none => id
  | some F₀ => fun z ↦ (z - D.facePt F₀)⁻¹

private lemma invWarp_injective (D : ConvexDrawing G) (v : D.DualVert) :
    Injective (D.invWarp v) := by
  cases v with
  | none => exact injective_id
  | some F₀ =>
    intro a b h
    simpa [invWarp] using h

private lemma continuousOn_invWarp (D : ConvexDrawing G) (v : D.DualVert) :
    ContinuousOn (D.invWarp v) {z | D.IsGood v z} := by
  cases v with
  | none => exact continuous_id.continuousOn
  | some F₀ =>
    change ContinuousOn (fun z ↦ (z - D.facePt F₀)⁻¹) _
    refine ContinuousOn.inv₀ (by fun_prop) fun z hz ↦ ?_
    rcases hz with h | h
    · exact absurd h (Option.some_ne_none F₀)
    · exact sub_ne_zero.mpr h

private lemma invWarp_ne_zero (D : ConvexDrawing G) {F₀ : {F : List V // F ∈ D.faces}} {z : ℂ}
    (hz : z ≠ D.facePt F₀) : D.invWarp (some F₀) z ≠ 0 :=
  inv_ne_zero (sub_ne_zero.mpr hz)

private lemma eq_of_invWarp_eq_zero (D : ConvexDrawing G) {F₀ : {F : List V // F ∈ D.faces}}
    {z : ℂ} (h : D.invWarp (some F₀) z = 0) : z = D.facePt F₀ := by
  by_contra hz
  exact D.invWarp_ne_zero hz h

private lemma smul_invWarp (D : ConvexDrawing G) (F₀ : {F : List V // F ∈ D.faces}) (m : ℂ)
    (s : ℝ) :
    s • D.invWarp (some F₀) m = D.invWarp (some F₀) (D.facePt F₀ + s⁻¹ • (m - D.facePt F₀)) := by
  change s • (m - D.facePt F₀)⁻¹ = (D.facePt F₀ + s⁻¹ • (m - D.facePt F₀) - D.facePt F₀)⁻¹
  rw [add_sub_cancel_left, Complex.real_smul, Complex.real_smul, mul_inv, Complex.ofReal_inv,
    inv_inv]

open Classical in
/-- The image of a segment under `invWarp v` (a junk segment where `invWarp v` is not
continuous). -/
private noncomputable def warpSeg (D : ConvexDrawing G) (v : D.DualVert) (a b : ℂ) :
    _root_.Path (D.invWarp v a) (D.invWarp v b) :=
  if h : ContinuousOn (D.invWarp v) (range (_root_.Path.segment a b)) then
    (_root_.Path.segment a b).map' h
  else _root_.Path.segment _ _

private lemma coe_warpSeg {D : ConvexDrawing G} {v : D.DualVert} {a b : ℂ}
    (hab : ∀ z ∈ segment ℝ a b, D.IsGood v z) :
    ⇑(D.warpSeg v a b) = D.invWarp v ∘ _root_.Path.segment a b := by
  have hc : ContinuousOn (D.invWarp v) (range (_root_.Path.segment a b)) := by
    rw [_root_.Path.range_segment]
    exact (D.continuousOn_invWarp v).mono hab
  unfold warpSeg
  rw [dite_eq_left hc]
  rfl

private lemma range_warpSeg {D : ConvexDrawing G} {v : D.DualVert} {a b : ℂ}
    (hab : ∀ z ∈ segment ℝ a b, D.IsGood v z) :
    range (D.warpSeg v a b) = D.invWarp v '' segment ℝ a b := by
  rw [coe_warpSeg hab, range_comp, _root_.Path.range_segment]

private lemma injective_warpSeg {D : ConvexDrawing G} {v : D.DualVert} {a b : ℂ}
    (hab : ∀ z ∈ segment ℝ a b, D.IsGood v z) (hne : a ≠ b) : Injective (D.warpSeg v a b) := by
  rw [coe_warpSeg hab]
  exact (D.invWarp_injective v).comp (_root_.Path.segment_injective_of_ne hne)

private lemma range_warpSeg_comm (D : ConvexDrawing G) (v : D.DualVert) (a b : ℂ) :
    range (D.warpSeg v a b) = range (D.warpSeg v b a) := by
  have hseg : range (_root_.Path.segment a b) = range (_root_.Path.segment b a) := by
    rw [_root_.Path.range_segment, _root_.Path.range_segment, segment_symm]
  unfold warpSeg
  by_cases h : ContinuousOn (D.invWarp v) (range (_root_.Path.segment a b))
  · have h' : ContinuousOn (D.invWarp v) (range (_root_.Path.segment b a)) := hseg ▸ h
    rw [dite_eq_left h, dite_eq_left h']
    change range (D.invWarp v ∘ _root_.Path.segment a b) =
      range (D.invWarp v ∘ _root_.Path.segment b a)
    rw [range_comp, range_comp, hseg]
  · have h' : ¬ ContinuousOn (D.invWarp v) (range (_root_.Path.segment b a)) := hseg ▸ h
    rw [dite_eq_right h, dite_eq_right h', _root_.Path.range_segment, _root_.Path.range_segment,
      segment_symm]

/-- Positions of the dual vertices. -/
private noncomputable def dualPos (D : ConvexDrawing G) (v : D.DualVert) : D.DualVert → ℂ
  | none => 0
  | some F => D.invWarp v (D.facePt F)

/-- The edge from a bounded face `F` to the outer face (used when `v` is a bounded face). -/
private noncomputable def outerPath (D : ConvexDrawing G) (v : D.DualVert)
    (F : {F : List V // F ∈ D.faces}) : _root_.Path (D.dualPos v (some F)) (D.dualPos v none) :=
  (D.warpSeg v (D.facePt F) (D.dualMid (some F) none)).trans
    (_root_.Path.segment (D.invWarp v (D.dualMid (some F) none)) (D.dualPos v none))

/-- The edges of the dual drawing. -/
private noncomputable def dualPath (D : ConvexDrawing G) (v : D.DualVert) :
    ∀ f g : D.DualVert, _root_.Path (D.dualPos v f) (D.dualPos v g)
  | some F, some F' => (D.warpSeg v (D.facePt F) (D.dualMid (some F) (some F'))).trans
      (D.warpSeg v (D.dualMid (some F) (some F')) (D.facePt F'))
  | some F, none => D.outerPath v F
  | none, some F => (D.outerPath v F).symm
  | none, none => _root_.Path.refl _

private lemma isGood_of_mem_segment [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) {v : D.DualVert} {F : {F : List V // F ∈ D.faces}}
    (hFv : some F ≠ v) {m : ℂ} (hm : D.IsDartMid (some F) m) {z : ℂ}
    (hz : z ∈ segment ℝ (D.facePt F) m) : D.IsGood v z := by
  cases v with
  | none => exact Or.inl rfl
  | some F₀ =>
    right
    by_cases hzF : z = D.facePt F
    · rw [hzF]
      exact fun h ↦ hFv (congrArg some (facePt_injective hdeg h))
    · exact InHalf.ne_facePt hdeg hFv hm (show D.InHalf (some F₀) (some F) m z from ⟨hz, hzF⟩)

private lemma mem_range_warpSeg [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) {v : D.DualVert} {F : {F : List V // F ∈ D.faces}}
    (hFv : some F ≠ v) {m : ℂ} (hm : D.IsDartMid (some F) m) {z : ℂ}
    (hz : z ∈ range (D.warpSeg v (D.facePt F) m)) :
    z = D.dualPos v (some F) ∨ ∃ w, D.InHalf v (some F) m w ∧ z = D.invWarp v w := by
  rw [range_warpSeg fun _ h ↦ isGood_of_mem_segment hdeg hFv hm h] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  by_cases hwF : w = D.facePt F
  · left
    rw [hwF]
    rfl
  · exact Or.inr ⟨w, ⟨hw, hwF⟩, rfl⟩

private lemma mem_range_warpSeg' [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) {v : D.DualVert} {F : {F : List V // F ∈ D.faces}}
    (hFv : some F ≠ v) {m : ℂ} (hm : D.IsDartMid (some F) m) {z : ℂ}
    (hz : z ∈ range (D.warpSeg v m (D.facePt F))) :
    z = D.dualPos v (some F) ∨ ∃ w, D.InHalf v (some F) m w ∧ z = D.invWarp v w :=
  mem_range_warpSeg hdeg hFv hm (by rwa [range_warpSeg_comm])

private lemma mem_segment_zero (D : ConvexDrawing G) {F₀ : {F : List V // F ∈ D.faces}}
    {m z : ℂ} (hz : z ∈ segment ℝ (D.invWarp (some F₀) m) 0) :
    z = 0 ∨ ∃ w, D.InHalf (some F₀) none m w ∧ z = D.invWarp (some F₀) w := by
  simp only [segment_eq_image, mem_image] at hz
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hz
  rcases h1.eq_or_lt with rfl | h1'
  · left
    simp
  · right
    have hs : 0 < 1 - θ := sub_pos.mpr h1'
    refine ⟨D.facePt F₀ + (1 - θ)⁻¹ • (m - D.facePt F₀),
      ⟨(1 - θ)⁻¹, (one_le_inv₀ hs).mpr (by linarith), rfl⟩, ?_⟩
    rw [smul_zero, add_zero, smul_invWarp]

private lemma mem_range_outerPath [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) {F₀ F : {F : List V // F ∈ D.faces}}
    (hF : some F ≠ some F₀) (hadj : D.dualGraph.Adj (some F) none) {z : ℂ}
    (hz : z ∈ range (D.outerPath (some F₀) F)) :
    z = D.dualPos (some F₀) (some F) ∨ z = 0 ∨
      ∃ w, (D.InHalf (some F₀) (some F) (D.dualMid (some F) none) w ∨
        D.InHalf (some F₀) none (D.dualMid (some F) none) w) ∧ z = D.invWarp (some F₀) w := by
  obtain ⟨hm, -⟩ := isDartMid_dualMid hadj
  change z ∈ range ((D.warpSeg (some F₀) (D.facePt F) (D.dualMid (some F) none)).trans
    (_root_.Path.segment (D.invWarp (some F₀) (D.dualMid (some F) none)) 0)) at hz
  rw [_root_.Path.trans_range, mem_union, _root_.Path.range_segment] at hz
  rcases hz with hz | hz
  · rcases mem_range_warpSeg hdeg hF hm hz with h | ⟨w, hw, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨w, Or.inl hw, rfl⟩)
  · rcases D.mem_segment_zero hz with h | ⟨w, hw, rfl⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨w, Or.inr hw, rfl⟩)

/-- Every point of a drawn dual edge is an end, or the image of a point of one of its halves. -/
private lemma mem_range_dualPath [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) {v f g : D.DualVert} (hfv : f ≠ v) (hgv : g ≠ v)
    (hfg : D.dualGraph.Adj f g) {z : ℂ} (hz : z ∈ range (D.dualPath v f g)) :
    z = D.dualPos v f ∨ z = D.dualPos v g ∨
      ∃ w, (D.InHalf v f (D.dualMid f g) w ∨ D.InHalf v g (D.dualMid f g) w) ∧
        z = D.invWarp v w := by
  obtain ⟨hm1, hm2⟩ := isDartMid_dualMid hfg
  cases f with
  | none =>
    cases g with
    | none => exact absurd rfl hfg.ne
    | some F =>
      cases v with
      | none => exact absurd rfl hfv
      | some F₀ =>
        change z ∈ range (D.outerPath (some F₀) F).symm at hz
        rw [_root_.Path.symm_range] at hz
        rw [dualMid_comm D none (some F)]
        rcases mem_range_outerPath hdeg hgv hfg.symm hz with h | h | ⟨w, hw, rfl⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨w, hw.symm, rfl⟩)
  | some F =>
    cases g with
    | none =>
      cases v with
      | none => exact absurd rfl hgv
      | some F₀ => exact mem_range_outerPath hdeg hfv hfg hz
    | some F' =>
      change z ∈ range ((D.warpSeg v (D.facePt F) (D.dualMid (some F) (some F'))).trans
        (D.warpSeg v (D.dualMid (some F) (some F')) (D.facePt F'))) at hz
      rw [_root_.Path.trans_range, mem_union] at hz
      rcases hz with hz | hz
      · rcases mem_range_warpSeg hdeg hfv hm1 hz with h | ⟨w, hw, rfl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨w, Or.inl hw, rfl⟩)
      · rcases mem_range_warpSeg' hdeg hgv hm2 hz with h | ⟨w, hw, rfl⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨w, Or.inr hw, rfl⟩)

private lemma injective_outerPath [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) {F₀ F : {F : List V // F ∈ D.faces}}
    (hF : some F ≠ some F₀) (hadj : D.dualGraph.Adj (some F) none) :
    Injective (D.outerPath (some F₀) F) := by
  obtain ⟨hm, hm'⟩ := isDartMid_dualMid hadj
  have hgood : ∀ z ∈ segment ℝ (D.facePt F) (D.dualMid (some F) none), D.IsGood (some F₀) z :=
    fun _ h ↦ isGood_of_mem_segment hdeg hF hm h
  have hmp : D.dualMid (some F) none ≠ D.facePt F₀ := fun h ↦
    IsDartMid.notMem_polyOpen hdeg hm F₀ (by rw [h]; exact D.facePt_mem F₀)
  have hFm : D.facePt F ≠ D.dualMid (some F) none := fun h ↦
    IsDartMid.notMem_polyOpen hdeg hm F (by rw [← h]; exact D.facePt_mem F)
  change Injective ((D.warpSeg (some F₀) (D.facePt F) (D.dualMid (some F) none)).trans
    (_root_.Path.segment (D.invWarp (some F₀) (D.dualMid (some F) none)) 0))
  refine TauCeti.injective_path_trans_of_inter_singleton (injective_warpSeg hgood hFm)
    (_root_.Path.segment_injective_of_ne (D.invWarp_ne_zero hmp)) ?_
  rw [range_warpSeg hgood, _root_.Path.range_segment]
  ext z
  simp only [mem_inter_iff, mem_image, mem_singleton_iff]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hz⟩
    have hwg : w ≠ D.facePt F₀ := (hgood w hw).resolve_left (Option.some_ne_none F₀)
    rcases D.mem_segment_zero hz with h | ⟨w', hw', heq⟩
    · exact absurd h (D.invWarp_ne_zero hwg)
    · have hww := D.invWarp_injective _ heq
      subst hww
      rcases InHalf.none_notMem_or_eq hdeg hm' hw' with h | h
      · exact absurd ((convex_polyClosed _ _).segment_subset (facePt_mem_outer hdeg F)
          hm.mem_polyClosed_outer hw) h
      · rw [h]
  · rintro rfl
    exact ⟨⟨_, right_mem_segment _ _ _, rfl⟩, left_mem_segment _ _ _⟩

private lemma injective_dualPath [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) {v f g : D.DualVert} (hfv : f ≠ v) (hgv : g ≠ v)
    (hfg : D.dualGraph.Adj f g) : Injective (D.dualPath v f g) := by
  obtain ⟨hm1, hm2⟩ := isDartMid_dualMid hfg
  cases f with
  | none =>
    cases g with
    | none => exact absurd rfl hfg.ne
    | some F =>
      cases v with
      | none => exact absurd rfl hfv
      | some F₀ =>
        change Injective (D.outerPath (some F₀) F).symm
        exact _root_.Path.injective_symm_iff.mpr (injective_outerPath hdeg hgv hfg.symm)
  | some F =>
    cases g with
    | none =>
      cases v with
      | none => exact absurd rfl hgv
      | some F₀ => exact injective_outerPath hdeg hfv hfg
    | some F' =>
      have hFF : F ≠ F' := fun h ↦ hfg.ne (congrArg some h)
      have hg1 : ∀ z ∈ segment ℝ (D.facePt F) (D.dualMid (some F) (some F')), D.IsGood v z :=
        fun _ h ↦ isGood_of_mem_segment hdeg hfv hm1 h
      have hg2 : ∀ z ∈ segment ℝ (D.dualMid (some F) (some F')) (D.facePt F'), D.IsGood v z :=
        fun _ h ↦ isGood_of_mem_segment hdeg hgv hm2 (by rwa [segment_symm])
      change Injective ((D.warpSeg v (D.facePt F) (D.dualMid (some F) (some F'))).trans
        (D.warpSeg v (D.dualMid (some F) (some F')) (D.facePt F')))
      refine TauCeti.injective_path_trans_of_inter_singleton (injective_warpSeg hg1 ?_)
        (injective_warpSeg hg2 ?_) ?_
      · exact fun h ↦ IsDartMid.notMem_polyOpen hdeg hm1 F (by rw [← h]; exact D.facePt_mem F)
      · exact fun h ↦ IsDartMid.notMem_polyOpen hdeg hm2 F' (by rw [h]; exact D.facePt_mem F')
      · rw [range_warpSeg hg1, range_warpSeg hg2]
        ext z
        simp only [mem_inter_iff, mem_image, mem_singleton_iff]
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, ⟨w', hw', heq⟩⟩
          have hww := D.invWarp_injective v heq
          subst hww
          rw [segment_symm] at hw'
          rcases segment_subset_insert_polyOpen (D.facePt_mem F) hm1.mem_polyClosed_some hw with
            h | h <;>
            rcases segment_subset_insert_polyOpen (D.facePt_mem F') hm2.mem_polyClosed_some hw'
              with h' | h'
          · rw [h]
          · rw [h]
          · rw [h']
          · exact absurd h' (Set.disjoint_left.mp (disjoint_polyOpen hdeg hFF) h)
        · rintro rfl
          exact ⟨⟨_, right_mem_segment _ _ _, rfl⟩, ⟨_, left_mem_segment _ _ _, rfl⟩⟩

private lemma range_dualPath_symm (D : ConvexDrawing G) (v f g : D.DualVert) :
    range (D.dualPath v g f) = range (D.dualPath v f g) := by
  cases f with
  | none =>
    cases g with
    | none => rfl
    | some F =>
      change range (D.outerPath v F) = range (D.outerPath v F).symm
      rw [_root_.Path.symm_range]
  | some F =>
    cases g with
    | none =>
      change range (D.outerPath v F).symm = range (D.outerPath v F)
      rw [_root_.Path.symm_range]
    | some F' =>
      change range ((D.warpSeg v (D.facePt F') (D.dualMid (some F') (some F))).trans
          (D.warpSeg v (D.dualMid (some F') (some F)) (D.facePt F))) =
        range ((D.warpSeg v (D.facePt F) (D.dualMid (some F) (some F'))).trans
          (D.warpSeg v (D.dualMid (some F) (some F')) (D.facePt F')))
      rw [_root_.Path.trans_range, _root_.Path.trans_range, D.dualMid_comm (some F') (some F),
        D.range_warpSeg_comm v (D.facePt F'), D.range_warpSeg_comm v _ (D.facePt F), union_comm]

private lemma dualPos_injective [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) {v f g : D.DualVert} (hfv : f ≠ v) (hgv : g ≠ v)
    (h : D.dualPos v f = D.dualPos v g) : f = g := by
  cases f with
  | none =>
    cases g with
    | none => rfl
    | some F =>
      cases v with
      | none => exact absurd rfl hfv
      | some F₀ =>
        exact absurd h.symm
          (D.invWarp_ne_zero fun h' ↦ hgv (congrArg some (facePt_injective hdeg h')))
  | some F =>
    cases g with
    | none =>
      cases v with
      | none => exact absurd rfl hgv
      | some F₀ =>
        exact absurd h
          (D.invWarp_ne_zero fun h' ↦ hfv (congrArg some (facePt_injective hdeg h')))
    | some F' => exact congrArg some (facePt_injective hdeg (D.invWarp_injective v h))

private lemma dualPos_ne_invWarp [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) {v w f : D.DualVert} (hwv : w ≠ v) (hfv : f ≠ v)
    {m z : ℂ} (hm : D.IsDartMid f m) (hz : D.InHalf v f m z) :
    D.dualPos v w ≠ D.invWarp v z := by
  intro h
  cases w with
  | none =>
    cases v with
    | none => exact hwv rfl
    | some F₀ => exact InHalf.ne_facePt hdeg hfv hm hz (D.eq_of_invWarp_eq_zero h.symm)
  | some F =>
    have hzF : D.facePt F = z := D.invWarp_injective v h
    exact not_inHalf_facePt hdeg hfv hm F (by rw [hzF]; exact hz)

/-- The dual drawing of the dual graph minus `v` is planar. -/
private lemma isPlanarDrawing_dual [Finite V] (D : ConvexDrawing G)
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) (v : D.DualVert) :
    (D.dualGraph.induce ({v}ᶜ : Set D.DualVert)).IsPlanarDrawing (fun a ↦ D.dualPos v a.val)
      (fun a b _ ↦ D.dualPath v a.val b.val) := by
  have hne : ∀ a : ({v}ᶜ : Set D.DualVert), a.val ≠ v := fun a ↦ a.property
  have hadj : ∀ {a b : ({v}ᶜ : Set D.DualVert)},
      (D.dualGraph.induce ({v}ᶜ : Set D.DualVert)).Adj a b → D.dualGraph.Adj a.val b.val :=
    fun h ↦ induce_adj.mp h
  refine isPlanarDrawing_iff.mpr
    ⟨fun a b h ↦ Subtype.ext (dualPos_injective hdeg (hne a) (hne b) h),
    fun a b h ↦ injective_dualPath hdeg (hne a) (hne b) (hadj h),
    fun a b _ ↦ D.range_dualPath_symm v a.val b.val, fun a b h w hw ↦ ?_,
    fun a b a' b' h h' hab ↦ ?_⟩
  · rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo
      (injective_dualPath hdeg (hne a) (hne b) (hadj h))] at hw
    obtain ⟨hw1, hw2⟩ := hw
    obtain ⟨hm1, hm2⟩ := isDartMid_dualMid (hadj h)
    rcases mem_range_dualPath hdeg (hne a) (hne b) (hadj h) hw1 with h1 | h1 | ⟨z, hz | hz, hzw⟩
    · exact hw2 (Or.inl h1)
    · exact hw2 (Or.inr h1)
    · exact dualPos_ne_invWarp hdeg (hne w) (hne a) hm1 hz hzw
    · exact dualPos_ne_invWarp hdeg (hne w) (hne b) hm2 hz hzw
  · rw [Set.disjoint_left]
    intro z hz hz'
    rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo
      (injective_dualPath hdeg (hne a) (hne b) (hadj h))] at hz
    rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo
      (injective_dualPath hdeg (hne a') (hne b') (hadj h'))] at hz'
    obtain ⟨hz1, hz2⟩ := hz
    obtain ⟨hz1', hz2'⟩ := hz'
    rcases mem_range_dualPath hdeg (hne a) (hne b) (hadj h) hz1 with h1 | h1 | ⟨w, hw, rfl⟩
    · exact hz2 (Or.inl h1)
    · exact hz2 (Or.inr h1)
    rcases mem_range_dualPath hdeg (hne a') (hne b') (hadj h') hz1' with h1 | h1 | ⟨w', hw', heq⟩
    · exact hz2' (Or.inl h1)
    · exact hz2' (Or.inr h1)
    have hww := D.invWarp_injective v heq
    subst hww
    have hmne : D.dualMid a.val b.val ≠ D.dualMid a'.val b'.val := fun heq' ↦ hab (by
      rcases Sym2.eq_iff.mp (sym2_eq_of_dualMid_eq (hadj h) (hadj h') heq') with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Subtype.ext h1, Subtype.ext h2]
      · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap])
    obtain ⟨hm1, hm2⟩ := isDartMid_dualMid (hadj h)
    obtain ⟨hm1', hm2'⟩ := isDartMid_dualMid (hadj h')
    rcases hw with hw | hw <;> rcases hw' with hw' | hw'
    · exact inHalf_disjoint hdeg (hne a) (hne a') hm1 hm1' hmne hw hw'
    · exact inHalf_disjoint hdeg (hne a) (hne b') hm1 hm2' hmne hw hw'
    · exact inHalf_disjoint hdeg (hne b) (hne a') hm2 hm1' hmne hw hw'
    · exact inHalf_disjoint hdeg (hne b) (hne b') hm2 hm2' hmne hw hw'

end Drawing

/-! ### Where the drawing lies, and escape paths -/

section Escape

/-- For `v` the outer face, the drawing lies in the closed outer polygon. -/
private lemma range_dualPath_subset_outer [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) {f g : D.DualVert} (hf : f ≠ none) (hg : g ≠ none)
    (hfg : D.dualGraph.Adj f g) : range (D.dualPath none f g) ⊆ polyClosed D.ν D.outer := by
  intro z hz
  obtain ⟨hm1, hm2⟩ := isDartMid_dualMid hfg
  have hpos : ∀ k : D.DualVert, k ≠ none → D.dualPos none k ∈ polyClosed D.ν D.outer := by
    rintro (_ | F) hk
    · exact absurd rfl hk
    · exact facePt_mem_outer hdeg F
  have hhalf : ∀ k : D.DualVert, k ≠ none → ∀ {m w : ℂ}, D.IsDartMid k m →
      D.InHalf none k m w → w ∈ polyClosed D.ν D.outer := by
    rintro (_ | F) hk m w hm hw
    · exact absurd rfl hk
    · exact InHalf.mem_outer_of_some hdeg hm hw
  rcases mem_range_dualPath hdeg hf hg hfg hz with rfl | rfl | ⟨w, hw | hw, rfl⟩
  · exact hpos f hf
  · exact hpos g hg
  · exact hhalf f hf hm1 hw
  · exact hhalf g hg hm2 hw

private lemma norm_invWarp_le {D : ConvexDrawing G} {F₀ : {F : List V // F ∈ D.faces}} {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball (D.facePt F₀) r ⊆ polyOpen D.ν F₀.val) {z : ℂ}
    (hz : z ∉ polyOpen D.ν F₀.val) : ‖D.invWarp (some F₀) z‖ ≤ r⁻¹ := by
  have hd : r ≤ ‖z - D.facePt F₀‖ := by
    by_contra h
    push Not at h
    exact hz (hball (by rwa [Metric.mem_ball, dist_eq_norm]))
  change ‖(z - D.facePt F₀)⁻¹‖ ≤ r⁻¹
  rw [norm_inv]
  exact inv_anti₀ hr hd

/-- For `v` a bounded face, the inverted drawing lies in a closed disc around `0`. -/
private lemma range_dualPath_subset_ball [Finite V] {D : ConvexDrawing G}
    (hdeg : ∀ x : V, ∃ y, G.Adj x y) {F₀ : {F : List V // F ∈ D.faces}} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (D.facePt F₀) r ⊆ polyOpen D.ν F₀.val) {f g : D.DualVert}
    (hf : f ≠ some F₀) (hg : g ≠ some F₀) (hfg : D.dualGraph.Adj f g) :
    range (D.dualPath (some F₀) f g) ⊆ Metric.closedBall 0 r⁻¹ := by
  intro z hz
  rw [mem_closedBall_zero_iff]
  obtain ⟨hm1, hm2⟩ := isDartMid_dualMid hfg
  have hpos : ∀ k : D.DualVert, k ≠ some F₀ → ‖D.dualPos (some F₀) k‖ ≤ r⁻¹ := by
    rintro (_ | F) hk
    · change ‖(0 : ℂ)‖ ≤ r⁻¹
      rw [norm_zero]
      positivity
    · refine norm_invWarp_le hr hball fun h ↦ ?_
      have hF : F ≠ F₀ := fun h' ↦ hk (congrArg some h')
      exact Set.disjoint_left.mp (disjoint_polyOpen hdeg hF) (D.facePt_mem F) h
  rcases mem_range_dualPath hdeg hf hg hfg hz with rfl | rfl | ⟨w, hw | hw, rfl⟩
  · exact hpos f hf
  · exact hpos g hg
  · exact norm_invWarp_le hr hball (InHalf.notMem_polyOpen hdeg hf hm1 hw)
  · exact norm_invWarp_le hr hball (InHalf.notMem_polyOpen hdeg hg hm2 hw)

/-- A point of a half of a dual edge at `v` (not drawn) is not on the drawing. -/
private lemma escape_core [Finite V] {D : ConvexDrawing G} (hdeg : ∀ x : V, ∃ y, G.Adj x y)
    {v k : D.DualVert} (hkv : k ≠ v) {u w : V} (h1 : D.faceDart k u w) (h2 : D.faceDart v w u)
    {z : ℂ} (hz : D.InHalf v k (emid (D.ν u) (D.ν w)) z) {f f' : D.DualVert} (hfv : f ≠ v)
    (hf'v : f' ≠ v) (hff' : D.dualGraph.Adj f f')
    (hmem : D.invWarp v z ∈ range (D.dualPath v f f')) : False := by
  have hkm : D.IsDartMid k (emid (D.ν u) (D.ν w)) := ⟨u, w, h1, rfl⟩
  obtain ⟨hm1, hm2⟩ := isDartMid_dualMid hff'
  have hmne : emid (D.ν u) (D.ν w) ≠ D.dualMid f f' := by
    intro heq
    obtain ⟨u', w', h1', h2', hm'⟩ := dualMid_spec hff'
    rcases Sym2.eq_iff.mp (sym2_eq_of_emid_eq h1' h2' h1 h2 (hm'.symm.trans heq.symm)) with
      ⟨-, h⟩ | ⟨h, -⟩
    · exact hf'v h
    · exact hfv h
  rcases mem_range_dualPath hdeg hfv hf'v hff' hmem with h | h | ⟨z', hz' | hz', heq⟩
  · exact dualPos_ne_invWarp hdeg hfv hkv hkm hz h.symm
  · exact dualPos_ne_invWarp hdeg hf'v hkv hkm hz h.symm
  · have hzz := D.invWarp_injective v heq
    subst hzz
    exact inHalf_disjoint hdeg hkv hfv hkm hm1 hmne hz hz'
  · have hzz := D.invWarp_injective v heq
    subst hzz
    exact inHalf_disjoint hdeg hkv hf'v hkm hm2 hmne hz hz'

/-- For `v` a bounded face, the points of its open polygon other than its chosen point are not on
the inverted drawing. -/
private lemma polyOpen_escape [Finite V] {D : ConvexDrawing G} (hdeg : ∀ x : V, ∃ y, G.Adj x y)
    {F₀ : {F : List V // F ∈ D.faces}} {z : ℂ} (hz : z ∈ polyOpen D.ν F₀.val)
    (hzp : z ≠ D.facePt F₀) {f f' : D.DualVert} (hfv : f ≠ some F₀) (hf'v : f' ≠ some F₀)
    (hff' : D.dualGraph.Adj f f')
    (hmem : D.invWarp (some F₀) z ∈ range (D.dualPath (some F₀) f f')) : False := by
  obtain ⟨hm1, hm2⟩ := isDartMid_dualMid hff'
  have hpos : ∀ k : D.DualVert, k ≠ some F₀ → D.invWarp (some F₀) z ≠ D.dualPos (some F₀) k := by
    rintro (_ | F) hk h
    · exact D.invWarp_ne_zero hzp h
    · have hF : F ≠ F₀ := fun h' ↦ hk (congrArg some h')
      have hzF : z = D.facePt F := D.invWarp_injective _ h
      rw [hzF] at hz
      exact Set.disjoint_left.mp (disjoint_polyOpen hdeg hF) (D.facePt_mem F) hz
  rcases mem_range_dualPath hdeg hfv hf'v hff' hmem with h | h | ⟨z', hz' | hz', heq⟩
  · exact hpos f hfv h
  · exact hpos f' hf'v h
  · exact InHalf.notMem_polyOpen hdeg hfv hm1 hz'
      (by rw [← D.invWarp_injective _ heq]; exact hz)
  · exact InHalf.notMem_polyOpen hdeg hf'v hm2 hz'
      (by rw [← D.invWarp_injective _ heq]; exact hz)

/-- Escape paths for `v` the outer face: from the point of a face next to the outer face, straight
through the midpoint of its outer edge, to outside the outer polygon. -/
private lemma escape_outer [Finite V] {D : ConvexDrawing G} (hdeg : ∀ x : V, ∃ y, G.Adj x y)
    (g : {F : List V // F ∈ D.faces}) (ha : D.dualGraph.Adj none (some g)) :
    ∃ w ∉ polyClosed D.ν D.outer, ∃ ρ : _root_.Path (D.dualPos none (some g)) w,
      ∀ z ∈ range ρ, ∀ f f' : D.DualVert, f ≠ none → f' ≠ none → D.dualGraph.Adj f f' →
        z ∈ range (D.dualPath none f f') → z = D.dualPos none (some g) := by
  obtain ⟨-, u, w, h1, h2⟩ := (D.dualGraph_adj none (some g)).mp ha
  have hout : hasDirEdge D.outer w u := (D.faceDart_none u w).mp h1
  have hg : hasDirEdge g.val w u := (D.faceDart_some g w u).mp h2
  have hc : 0 < cross2D (D.ν u - D.ν w) (D.facePt g - D.ν w) :=
    cross_pos_of_hasDirEdge hg (D.facePt_mem g)
  have hm0 : cross2D (D.ν u - D.ν w) (emid (D.ν w) (D.ν u) - D.ν w) = 0 := cross2D_emid _ _
  refine ⟨D.facePt g + (2 : ℝ) • (emid (D.ν w) (D.ν u) - D.facePt g),
    ray_notMem_polyClosed hout hc hm0 (by norm_num),
    (_root_.Path.segment (D.facePt g) _).cast rfl rfl, ?_⟩
  intro z hz f f' hf hf' hff' hmem
  change z ∈ range (_root_.Path.segment (D.facePt g)
    (D.facePt g + (2 : ℝ) • (emid (D.ν w) (D.ν u) - D.facePt g))) at hz
  obtain ⟨t, rfl⟩ := hz
  have ht : _root_.Path.segment (D.facePt g)
      (D.facePt g + (2 : ℝ) • (emid (D.ν w) (D.ν u) - D.facePt g)) t =
      D.facePt g + (2 * (t : ℝ)) • (emid (D.ν w) (D.ν u) - D.facePt g) := by
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [ht] at hmem ⊢
  by_cases h2t : 2 * (t : ℝ) ≤ 1
  · by_contra hne
    have hseg : D.facePt g + (2 * (t : ℝ)) • (emid (D.ν w) (D.ν u) - D.facePt g) ∈
        segment ℝ (D.facePt g) (emid (D.ν w) (D.ν u)) := by
      rw [segment_eq_image']
      exact ⟨2 * t, ⟨by linarith [t.property.1], h2t⟩, rfl⟩
    exact escape_core hdeg (Option.some_ne_none g) h2 h1 ⟨hseg, hne⟩ hf hf' hff' hmem
  · exact absurd (range_dualPath_subset_outer hdeg hf hf' hff' hmem)
      (ray_notMem_polyClosed hout hc hm0 (by linarith))

/-- Escape paths for `v` a bounded face (inverted picture): from a neighbour of `v`, through the
midpoint of the shared edge and on towards the point of `v`, that is, to far away. -/
private lemma escape_inner [Finite V] {D : ConvexDrawing G} (hdeg : ∀ x : V, ∃ y, G.Adj x y)
    {F₀ : {F : List V // F ∈ D.faces}} {r : ℝ} (hr : 0 < r) (a : D.DualVert)
    (ha : D.dualGraph.Adj (some F₀) a) :
    ∃ w ∉ Metric.closedBall (0 : ℂ) r⁻¹, ∃ ρ : _root_.Path (D.dualPos (some F₀) a) w,
      ∀ z ∈ range ρ, ∀ f f' : D.DualVert, f ≠ some F₀ → f' ≠ some F₀ →
        D.dualGraph.Adj f f' → z ∈ range (D.dualPath (some F₀) f f') →
          z = D.dualPos (some F₀) a := by
  obtain ⟨hav, u, w, h1, h2⟩ := (D.dualGraph_adj (some F₀) a).mp ha
  have hF₀ : hasDirEdge F₀.val u w := (D.faceDart_some F₀ u w).mp h1
  have hma : D.IsDartMid a (emid (D.ν w) (D.ν u)) := ⟨w, u, h2, rfl⟩
  have hmF₀ : emid (D.ν w) (D.ν u) ∈ polyClosed D.ν F₀.val := by
    rw [emid_comm]
    exact emid_mem_polyClosed (D.faces_convex F₀.val F₀.property) hF₀
  have hmp : emid (D.ν w) (D.ν u) ≠ D.facePt F₀ := fun h ↦
    IsDartMid.notMem_polyOpen hdeg hma F₀ (by rw [h]; exact D.facePt_mem F₀)
  -- the points strictly between the point of `F₀` and the midpoint
  have hseg : ∀ μ : ℝ, 0 < μ → μ < 1 →
      D.facePt F₀ + μ • (emid (D.ν w) (D.ν u) - D.facePt F₀) ∈ polyOpen D.ν F₀.val ∧
        D.facePt F₀ + μ • (emid (D.ν w) (D.ν u) - D.facePt F₀) ≠ D.facePt F₀ := by
    intro μ h0 h1
    have hne0 : μ • (emid (D.ν w) (D.ν u) - D.facePt F₀) ≠ 0 :=
      smul_ne_zero h0.ne' (sub_ne_zero.mpr hmp)
    refine ⟨?_, fun h ↦ hne0 (by simpa using h)⟩
    have hmem : D.facePt F₀ + μ • (emid (D.ν w) (D.ν u) - D.facePt F₀) ∈
        segment ℝ (D.facePt F₀) (emid (D.ν w) (D.ν u)) := by
      rw [segment_eq_image']
      exact ⟨μ, ⟨h0.le, h1.le⟩, rfl⟩
    rcases segment_subset_insert_polyOpen (D.facePt_mem F₀) hmF₀ hmem with h | h
    · exfalso
      have h' : μ • (emid (D.ν w) (D.ν u) - D.facePt F₀) =
          emid (D.ν w) (D.ν u) - D.facePt F₀ := by
        rw [eq_sub_iff_add_eq, add_comm]
        exact h
      have h'' : (1 - μ) • (emid (D.ν w) (D.ν u) - D.facePt F₀) = 0 := by
        rw [sub_smul, one_smul, h', sub_self]
      exact smul_ne_zero (sub_ne_zero.mpr h1.ne') (sub_ne_zero.mpr hmp) h''
    · exact h
  -- the far end
  have hnm : 0 < ‖emid (D.ν w) (D.ν u) - D.facePt F₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hmp)
  obtain ⟨c, hc1, hfar⟩ : ∃ c : ℝ, 1 ≤ c ∧
      c • D.invWarp (some F₀) (emid (D.ν w) (D.ν u)) ∉ Metric.closedBall (0 : ℂ) r⁻¹ := by
    have hpos : 0 ≤ r⁻¹ * ‖emid (D.ν w) (D.ν u) - D.facePt F₀‖ := by positivity
    refine ⟨r⁻¹ * ‖emid (D.ν w) (D.ν u) - D.facePt F₀‖ + 1, by linarith, ?_⟩
    rw [mem_closedBall_zero_iff, not_le, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    change r⁻¹ < (r⁻¹ * ‖emid (D.ν w) (D.ν u) - D.facePt F₀‖ + 1) *
      ‖(emid (D.ν w) (D.ν u) - D.facePt F₀)⁻¹‖
    rw [norm_inv, add_mul, mul_assoc, mul_inv_cancel₀ hnm.ne', mul_one, one_mul]
    linarith [inv_pos.mpr hnm]
  cases a with
  | none =>
    refine ⟨_, hfar,
      (_root_.Path.segment 0 (c • D.invWarp (some F₀) (emid (D.ν w) (D.ν u)))).cast rfl rfl, ?_⟩
    intro z hz f f' hf hf' hff' hmem
    change z ∈ range (_root_.Path.segment 0 (c • D.invWarp (some F₀) (emid (D.ν w) (D.ν u))))
      at hz
    simp only [_root_.Path.range_segment, segment_eq_image, mem_image] at hz
    obtain ⟨θ, ⟨hθ0, -⟩, rfl⟩ := hz
    rw [smul_zero, zero_add, smul_smul] at hmem ⊢
    rcases hθ0.eq_or_lt with rfl | hθ
    · rw [zero_mul, zero_smul]
      rfl
    · exfalso
      have hs : 0 < θ * c := mul_pos hθ (by linarith)
      rw [smul_invWarp] at hmem
      by_cases hl : 1 ≤ (θ * c)⁻¹
      · exact escape_core hdeg (Option.some_ne_none F₀).symm h2 h1 ⟨_, hl, rfl⟩ hf hf' hff' hmem
      · push Not at hl
        obtain ⟨hpo, hpp⟩ := hseg _ (inv_pos.mpr hs) hl
        exact polyOpen_escape hdeg hpo hpp hf hf' hff' hmem
  | some g =>
    have hgF : some g ≠ some F₀ := hav.symm
    refine ⟨_, hfar, ((D.warpSeg (some F₀) (D.facePt g) (emid (D.ν w) (D.ν u))).trans
      (_root_.Path.segment (D.invWarp (some F₀) (emid (D.ν w) (D.ν u)))
        (c • D.invWarp (some F₀) (emid (D.ν w) (D.ν u))))).cast rfl rfl, ?_⟩
    intro z hz f f' hf hf' hff' hmem
    change z ∈ range ((D.warpSeg (some F₀) (D.facePt g) (emid (D.ν w) (D.ν u))).trans
      (_root_.Path.segment (D.invWarp (some F₀) (emid (D.ν w) (D.ν u)))
        (c • D.invWarp (some F₀) (emid (D.ν w) (D.ν u))))) at hz
    have hcore : ∀ z₀ ∈ segment ℝ (D.facePt g) (emid (D.ν w) (D.ν u)), z₀ ≠ D.facePt g →
        D.invWarp (some F₀) z₀ ∈ range (D.dualPath (some F₀) f f') → False :=
      fun z₀ hz₀ hne hm ↦ escape_core hdeg hgF h2 h1 ⟨hz₀, hne⟩ hf hf' hff' hm
    rw [_root_.Path.trans_range, mem_union, _root_.Path.range_segment] at hz
    rcases hz with hz | hz
    · rcases mem_range_warpSeg hdeg hgF hma hz with h | ⟨z₀, hz₀, rfl⟩
      · exact h
      · exact (hcore z₀ hz₀.1 hz₀.2 hmem).elim
    · exfalso
      simp only [segment_eq_image, mem_image] at hz
      obtain ⟨θ, ⟨hθ0, -⟩, rfl⟩ := hz
      rw [smul_smul, ← add_smul, smul_invWarp] at hmem
      have hs1 : 1 ≤ 1 - θ + θ * c := by nlinarith
      rcases hs1.eq_or_lt with hs | hs
      · have hm1 : D.facePt F₀ + (1 - θ + θ * c)⁻¹ • (emid (D.ν w) (D.ν u) - D.facePt F₀) =
            emid (D.ν w) (D.ν u) := by
          rw [← hs, inv_one, one_smul]
          abel
        rw [hm1] at hmem
        exact hcore _ (right_mem_segment _ _ _) (fun h ↦ IsDartMid.notMem_polyOpen hdeg hma g
          (by rw [h]; exact D.facePt_mem g)) hmem
      · obtain ⟨hpo, hpp⟩ := hseg _ (inv_pos.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hs)
        exact polyOpen_escape hdeg hpo hpp hf hf' hff' hmem

end Escape

/-! ### Circuit graphs from escape paths -/

section Circuit

open ChenYuPlanar TauCeti

private lemma exists_adj_last {W : Type*} {H : SimpleGraph W} {z v : W} (p : H.Walk z v)
    (hz : z ≠ v) : ∃ w, H.Adj w v ∧ ∃ r : H.Walk z w,
      (∀ x ∈ r.support, x ∈ p.support) ∧ v ∉ r.support := by
  induction p with
  | nil => exact absurd rfl hz
  | @cons a b c h p' ih =>
    by_cases hb : b = c
    · subst hb
      exact ⟨a, h, .nil, by simp, by simpa using hz.symm⟩
    · obtain ⟨w, hw, r, hr, hrv⟩ := ih hb
      refine ⟨w, hw, .cons h r, fun x hx ↦ ?_, ?_⟩
      · rw [Walk.support_cons, List.mem_cons] at hx ⊢
        exact hx.imp_right (hr x)
      · rw [Walk.support_cons, List.mem_cons, not_or]
        exact ⟨fun h' ↦ hz h'.symm, hrv⟩

/-- A vertex joined to a point outside a closed convex set containing the drawing, by a path that
meets the drawing only at the vertex, lies on the outer cycle. -/
private lemma mem_cycle_of_escape {W : Type*} {H : SimpleGraph W} {ν : W → ℂ}
    {γ : ∀ ⦃x y : W⦄, H.Adj x y → _root_.Path (ν x) (ν y)} {C : List W}
    (hC : IsOuterCycleDrawing H ν γ C) {K : Set ℂ} (hKc : Convex ℝ K) (hKcl : IsClosed K)
    (hK : ∀ ⦃x y : W⦄ (h : H.Adj x y), range (γ h) ⊆ K) {a : W} {w : ℂ}
    (ρ : _root_.Path (ν a) w) (hw : w ∉ K)
    (hρ : ∀ z ∈ range ρ, ∀ ⦃x y : W⦄ (h : H.Adj x y), z ∈ range (γ h) → z = ν a) : a ∈ C := by
  by_contra haC
  have hin := hC.vertex_mem_jordanInside_of_notMem haC
  have hdisj : Disjoint (range ρ) (cycleCurve ν γ C) := by
    rw [Set.disjoint_left]
    intro z hz hzC
    obtain ⟨x, y, h, -, hzr⟩ := mem_cycleCurve_iff.mp hzC
    have hza := hρ z hz h hzr
    subst hza
    exact (mem_jordanInside_iff.mp hin).2 hzC
  have hsubK : cycleCurve ν γ C ⊆ K := fun z hz ↦ by
    obtain ⟨x, y, h, -, hzr⟩ := mem_cycleCurve_iff.mp hz
    exact hK h hzr
  have hne : (cycleCurve ν γ C).Nonempty :=
    ⟨_, hC.cycle.vertex_mem_cycleCurve (List.getElem_mem (show 0 < C.length by
      have := hC.cycle.2.1
      omega))⟩
  rcases hC.isJordanCurve.subset_jordanInside_or_jordanOutside
    (isPreconnected_range ρ.continuous) hdisj with hsub | hsub
  · exact hw (closedConvexHull_min hsubK hKc hKcl (filledHull_subset_closedConvexHull hne
      (jordanInside_subset_filledHull _ (hsub ⟨1, ρ.target⟩))))
  · exact Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside _) hin (hsub ⟨0, ρ.source⟩)

/-- If `H` is `3`-connected and `H - v` has a planar drawing inside a closed convex set `K` in which
every neighbour of `v` escapes from `K` avoiding the drawing, then this drawing is a circuit graph
whose outer cycle contains every neighbour of `v`. -/
private lemma exists_isCircuitGraph_of_escape {W : Type*} [Finite W] {H : SimpleGraph W}
    (h3 : H.IsVertexConnected 3) (v : W) {ν : ({v}ᶜ : Set W) → ℂ}
    {γ : ∀ ⦃a b : ({v}ᶜ : Set W)⦄, (H.induce ({v}ᶜ : Set W)).Adj a b → _root_.Path (ν a) (ν b)}
    (hD : (H.induce ({v}ᶜ : Set W)).IsPlanarDrawing ν γ) {K : Set ℂ} (hKc : Convex ℝ K)
    (hKcl : IsClosed K)
    (hK : ∀ ⦃a b : ({v}ᶜ : Set W)⦄ (h : (H.induce ({v}ᶜ : Set W)).Adj a b), range (γ h) ⊆ K)
    (hesc : ∀ a : ({v}ᶜ : Set W), H.Adj v a.val → ∃ w ∉ K, ∃ ρ : _root_.Path (ν a) w,
      ∀ z ∈ range ρ, ∀ ⦃x y : ({v}ᶜ : Set W)⦄ (h : (H.induce ({v}ᶜ : Set W)).Adj x y),
        z ∈ range (γ h) → z = ν a) :
    ∃ C : List ({v}ᶜ : Set W), IsCircuitGraph (H.induce ({v}ᶜ : Set W)) ν γ C ∧
      ∀ a : ({v}ᶜ : Set W), H.Adj v a.val → a ∈ C := by
  have h2 : (H.induce ({v}ᶜ : Set W)).IsVertexConnected 2 := by
    refine IsVertexConnected.induce_compl (Set.finite_singleton v) ?_
    rw [Set.encard_singleton, show (1 : ℕ∞) + 2 = 3 by norm_num]
    exact h3
  obtain ⟨C, hC⟩ := exists_isOuterCycleDrawing h2 hD
  have hN : ∀ a : ({v}ᶜ : Set W), H.Adj v a.val → a ∈ C := fun a ha ↦ by
    obtain ⟨w, hw, ρ, hρ⟩ := hesc a ha
    exact mem_cycle_of_escape hC hKc hKcl hK ρ hw hρ
  refine ⟨C, ⟨hC, h2, fun x y z hzx hzy ↦ ?_⟩, hN⟩
  have hpair : ({x.val, y.val} : Set W).encard < 3 := by
    have h := Set.encard_insert_le ({y.val} : Set W) x.val
    rw [Set.encard_singleton] at h
    exact lt_of_le_of_lt h (by norm_num)
  have hz' : z.val ∈ ({x.val, y.val} : Set W)ᶜ := by
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun h ↦ hzx (Subtype.ext h), fun h ↦ hzy (Subtype.ext h)⟩
  have hv' : v ∈ ({x.val, y.val} : Set W)ᶜ := by
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun h ↦ x.property h.symm, fun h ↦ y.property h.symm⟩
  obtain ⟨q⟩ := (isVertexConnected_iff.mp h3).2 hpair ⟨z.val, hz'⟩ ⟨v, hv'⟩
  have hq : ∀ u ∈ (q.map (Embedding.induce ({x.val, y.val}ᶜ : Set W)).toHom).support,
      u ≠ x.val ∧ u ≠ y.val := by
    intro u hu
    rw [Walk.support_map, List.mem_map] at hu
    obtain ⟨u', -, rfl⟩ := hu
    have hu' := u'.property
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hu'
    exact hu'
  obtain ⟨w, hwv, r, hr, hrv⟩ := exists_adj_last
    (q.map (Embedding.induce ({x.val, y.val}ᶜ : Set W)).toHom) (fun h ↦ z.property h)
  -- restate the walk with clean endpoint types
  have hwv' : H.Adj w v := hwv
  obtain ⟨r', hr'⟩ : ∃ r' : H.Walk z.val w, r'.support = r.support := ⟨r, rfl⟩
  have hrv' : v ∉ r'.support := by
    rw [hr']
    exact hrv
  have hr'' : ∀ u ∈ r'.support, u ≠ x.val ∧ u ≠ y.val := fun u hu ↦ hq u (hr u (hr' ▸ hu))
  have hwS : w ∈ ({v}ᶜ : Set W) := Set.mem_compl_singleton_iff.mpr hwv'.ne
  have hrs : ∀ u ∈ r'.support, u ∈ ({v}ᶜ : Set W) := fun u hu ↦
    Set.mem_compl_singleton_iff.mpr fun h ↦ hrv' (h ▸ hu)
  have hw := hr'' w r'.end_mem_support
  refine ⟨⟨w, hwS⟩, hN ⟨w, hwS⟩ hwv'.symm, fun h ↦ hw.1 (congrArg Subtype.val h),
    fun h ↦ hw.2 (congrArg Subtype.val h), r'.induce _ hrs, ?_, ?_⟩
  · rw [Walk.support_induce, List.mem_attachWith]
    exact fun h ↦ (hr'' _ h).1 rfl
  · rw [Walk.support_induce, List.mem_attachWith]
    exact fun h ↦ (hr'' _ h).2 rfl

end Circuit

/-- The dual graph minus a face `v` admits a circuit-graph drawing whose outer cycle contains every
neighbour of `v`. -/
theorem exists_isCircuitGraph_dualGraph_induce_compl [Finite V] (D : ConvexDrawing G)
    (hD : D.IsTriangulated) (h3 : G.IsVertexConnected 3)
    (hnosep : ∀ a b c : V, ¬ IsSeparatingTriangle G a b c) (v : D.DualVert) :
    ∃ (ν : ↥({v}ᶜ : Set D.DualVert) → ℂ)
      (γ : ∀ ⦃a b : ↥({v}ᶜ : Set D.DualVert)⦄,
        (D.dualGraph.induce ({v}ᶜ : Set D.DualVert)).Adj a b → _root_.Path (ν a) (ν b))
      (C : List ↥({v}ᶜ : Set D.DualVert)),
      ChenYuPlanar.IsCircuitGraph (D.dualGraph.induce ({v}ᶜ : Set D.DualVert)) ν γ C ∧
        ∀ a : ↥({v}ᶜ : Set D.DualVert), D.dualGraph.Adj v a.val → a ∈ C := by
  have hdeg : ∀ x : V, ∃ y, G.Adj x y := exists_adj_of_isVertexConnected_three h3
  have h3d := D.dualGraph_isVertexConnected_three hD h3 hnosep
  have hne : ∀ a : ({v}ᶜ : Set D.DualVert), a.val ≠ v := fun a ↦ a.property
  cases v with
  | none =>
    obtain ⟨C, hC, hN⟩ := exists_isCircuitGraph_of_escape h3d none
      (D.isPlanarDrawing_dual hdeg none) (convex_polyClosed D.ν D.outer)
      (isClosed_polyClosed D.ν D.outer)
      (fun a b h ↦ range_dualPath_subset_outer hdeg (hne a) (hne b) (induce_adj.mp h))
      (by
        rintro ⟨_ | g, hg⟩ ha
        · exact absurd rfl hg
        · obtain ⟨w, hw, ρ, hρ⟩ := escape_outer hdeg g ha
          exact ⟨w, hw, ρ, fun z hz x y h hz' ↦
            hρ z hz x.val y.val (hne x) (hne y) (induce_adj.mp h) hz'⟩)
    exact ⟨_, _, C, hC, hN⟩
  | some F₀ =>
    obtain ⟨r, hr, hball⟩ :=
      Metric.isOpen_iff.mp (isOpen_polyOpen D.ν F₀.val) _ (D.facePt_mem F₀)
    obtain ⟨C, hC, hN⟩ := exists_isCircuitGraph_of_escape h3d (some F₀)
      (D.isPlanarDrawing_dual hdeg (some F₀)) (convex_closedBall (0 : ℂ) r⁻¹)
      Metric.isClosed_closedBall
      (fun a b h ↦ range_dualPath_subset_ball hdeg hr hball (hne a) (hne b) (induce_adj.mp h))
      (by
        rintro ⟨a, _⟩ ha
        obtain ⟨w, hw, ρ, hρ⟩ := escape_inner hdeg hr a ha
        exact ⟨w, hw, ρ, fun z hz x y h hz' ↦
          hρ z hz x.val y.val (hne x) (hne y) (induce_adj.mp h) hz'⟩)
    exact ⟨_, _, C, hC, hN⟩

end ConvexDrawing

end SimpleGraph
