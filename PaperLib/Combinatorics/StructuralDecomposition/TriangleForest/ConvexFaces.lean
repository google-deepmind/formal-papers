/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.TriangleForest.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.TriangleForest.DualDefs

import PaperLib.Combinatorics.FrameworkGlobalRigidity.PlanarSparsity
import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking
import PaperLib.Combinatorics.StructuralDecomposition.ThomassenFaceLift
import PaperLib.Topology.SurfaceMappingClass.PlanarPolygonal

/-!
# Faces of a Convex Drawing of a Maximal Planar Graph

Face bookkeeping for `SimpleGraph.ConvexDrawing` used by the dual-graph argument in Thomassen's
planar triangle-forest theorem (C. Thomassen, *Decomposing a planar graph into degenerate graphs*,
J. Combin. Theory Ser. B 65 (1995), 305--314, Theorem 4.1): faces as dual vertices (bounded faces
and the outer face), darts with their face on the left (every dart lies in exactly one face, and
in a triangulated drawing every face is a directed triangle), and the facts that a convex drawing
of a 3-connected maximal planar graph is triangulated and, without separating triangles, has every
triangle as a face.

The triangulation statement adds an edge across a face with at least four corners (a straight
chord inside a bounded face, or a polygonal path around the outside of the outer polygon) and
contradicts the Euler bound `|E| + 6 ≤ 3 |V|` for planar graphs. The face statement shows that
no vertex lies strictly inside a non-separating triangle `xyz` that is not the outer one, and
then that the bounded face on the inner side of `x → y` is `xyz` itself.
-/

public section

namespace SimpleGraph

open PaperLib.PlanarTriangleForest

variable {V : Type*} {G : SimpleGraph V}

/-! ### Plane geometry -/

section Geometry

variable {ν : V → ℂ}

/-- The cross product with a fixed vector is affine along convex combinations. -/
private lemma cross2D_combo (m n x y : ℂ) {α β : ℝ} (h : α + β = 1) :
    cross2D m (α • x + β • y - n) = α * cross2D m (x - n) + β * cross2D m (y - n) := by
  simp only [cross2D_def, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  linear_combination (m.re * n.im - m.im * n.re) * h

/-- A point of the closed segment `[a, b]` lies on the line through `a` and `b`. -/
private lemma cross2D_eq_zero_of_mem_segment {a b p : ℂ} (hp : p ∈ segment ℝ a b) :
    cross2D (b - a) (p - a) = 0 := by
  obtain ⟨α, β, -, -, hαβ, rfl⟩ := hp
  rw [cross2D_combo _ _ _ _ hαβ, sub_self, cross2D_zero_right, cross2D_self]
  ring

/-- Barycentric weights of a triangle `X Y Z`: twice its signed area times an affine functional at
`p` is the weighted sum of the functional at the corners. -/
private lemma cross2D_bary (X Y Z p m n : ℂ) :
    cross2D (Y - X) (Z - X) * cross2D m (p - n) =
      cross2D (Z - Y) (p - Y) * cross2D m (X - n) +
        cross2D (X - Z) (p - Z) * cross2D m (Y - n) +
          cross2D (Y - X) (p - X) * cross2D m (Z - n) := by
  simp only [cross2D_def, Complex.sub_re, Complex.sub_im]
  ring

/-- The three edge functionals of a triangle sum to twice its signed area. -/
private lemma cross2D_bary_sum (X Y Z p : ℂ) :
    cross2D (Z - Y) (p - Y) + cross2D (X - Z) (p - Z) + cross2D (Y - X) (p - X) =
      cross2D (Y - X) (Z - X) := by
  simp only [cross2D_def, Complex.sub_re, Complex.sub_im]
  ring

/-- A point `a + s • (b - a)` with `0 ≤ s ≤ 1` lies on the segment `[a, b]`. -/
private lemma mem_segment_of_eq_add_smul {a b p : ℂ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h : p = a + s • (b - a)) : p ∈ segment ℝ a b :=
  ⟨1 - s, s, by linarith, hs0, by ring, by rw [h, smul_sub, sub_smul, one_smul]; abel⟩

/-- Every directed edge of `L` has the closed polygon on its left. -/
private lemma cross2D_nonneg_of_hasDirEdge {L : List V} {p : ℂ} (hp : p ∈ polyClosed ν L)
    {u v : V} (h : hasDirEdge L u v) : 0 ≤ cross2D (ν v - ν u) (p - ν u) := by
  obtain ⟨i, hi, rfl, rfl⟩ := h
  exact hp ⟨i, hi⟩

/-- In a strictly convex polygon every vertex off a directed edge is strictly on its left. -/
private lemma cross2D_pos_of_hasDirEdge {L : List V} (hL : IsStrictConvexPoly ν L) {u v w : V}
    (h : hasDirEdge L u v) (hw : w ∈ L) (hwu : w ≠ u) (hwv : w ≠ v) :
    0 < cross2D (ν v - ν u) (ν w - ν u) := by
  obtain ⟨i, hi, rfl, rfl⟩ := h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
  refine hL.2.2 ⟨i, hi⟩ ⟨j, hj⟩ (fun hji ↦ hwu ?_) (fun hjn ↦ hwv ?_)
  · cases hji
    rfl
  · simp only at hjn
    subst hjn
    rfl

/-- Consecutive entries of a list form a directed edge. -/
private lemma hasDirEdge_getElem_succ {L : List V} (i : ℕ) (hi : i + 1 < L.length) :
    hasDirEdge L (L[i]'(by omega)) (L[i + 1]'hi) :=
  ⟨i, by omega, rfl, by simp only [Nat.mod_eq_of_lt hi]⟩

/-- At a vertex `o` of a strictly convex polygon, with incoming edge `a → o` and outgoing edge
`o → b`, the sum of the two edge functionals is positive on the closed polygon minus `ν o`. -/
private lemma cross2D_add_pos_of_ne {L : List V} (hL : IsStrictConvexPoly ν L) {a o b : V}
    (hao : hasDirEdge L a o) (hob : hasDirEdge L o b) (hbL : b ∈ L) (hba : b ≠ a)
    (hbo : b ≠ o) {q : ℂ} (hq : q ∈ polyClosed ν L) (hqo : q ≠ ν o) :
    0 < cross2D (ν o - ν a) (q - ν a) + cross2D (ν b - ν o) (q - ν o) := by
  have h1 := cross2D_nonneg_of_hasDirEdge hq hao
  have h2 := cross2D_nonneg_of_hasDirEdge hq hob
  have hpos := cross2D_pos_of_hasDirEdge hL hao hbL hba hbo
  by_contra hle
  have h2' : cross2D (ν b - ν o) (q - ν o) = 0 := by linarith
  have h1' : cross2D (ν o - ν a) (q - ν a) = 0 := by linarith
  have hne : ν b - ν o ≠ 0 := by
    intro h0
    rw [show ν b = ν o from sub_eq_zero.mp h0, cross2D_self] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨t, ht⟩ := (cross2D_eq_zero_iff_exists_smul hne).mp h2'
  have hq' : q = ν o + t • (ν b - ν o) := by rw [← ht]; abel
  have hcalc : cross2D (ν o - ν a) (q - ν a) = t * cross2D (ν o - ν a) (ν b - ν a) := by
    rw [hq']
    simp only [cross2D_def, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [h1'] at hcalc
  have ht0 : t = 0 := by
    rcases mul_eq_zero.mp hcalc.symm with h | h
    · exact h
    · exact absurd h hpos.ne'
  exact hqo (by rw [hq', ht0, zero_smul, add_zero])

/-- Every vertex of a strictly convex polygon has a predecessor `a` and a successor `b ≠ a`. -/
private lemma exists_pred_succ {L : List V} (hL : IsStrictConvexPoly ν L) {o : V} (ho : o ∈ L) :
    ∃ a b : V, hasDirEdge L a o ∧ hasDirEdge L o b ∧ b ∈ L ∧ b ≠ a ∧ b ≠ o := by
  obtain ⟨k, w₁, mid, w₂, hrot⟩ := rotate_to_head_mem hL.1 ho
  have hnd : (o :: w₁ :: (mid ++ [w₂])).Nodup := by
    rw [← hrot]; exact List.nodup_rotate.mpr hL.2.1
  refine ⟨w₂, w₁, (hasDirEdge_rotate k w₂ o).mp ?_, (hasDirEdge_rotate k o w₁).mp ?_,
    (List.mem_rotate (n := k)).mp ?_, ?_, ?_⟩
  · rw [hrot]; exact hasDirEdge_last_head o w₁ w₂ mid
  · rw [hrot]; exact hasDirEdge_head_succ o w₁ w₂ mid
  · rw [hrot]; simp
  · rintro rfl
    simp at hnd
  · rintro rfl
    simp at hnd

/-- Membership in a closed triangle. -/
private lemma mem_polyClosed_triple {a b c : V} {p : ℂ} :
    p ∈ polyClosed ν [a, b, c] ↔ 0 ≤ cross2D (ν b - ν a) (p - ν a) ∧
      0 ≤ cross2D (ν c - ν b) (p - ν b) ∧ 0 ≤ cross2D (ν a - ν c) (p - ν c) := by
  simp [mem_polyClosed_iff, Fin.forall_fin_succ]

/-- Membership in an open triangle. -/
private lemma mem_polyOpen_triple {a b c : V} {p : ℂ} :
    p ∈ polyOpen ν [a, b, c] ↔ 0 < cross2D (ν b - ν a) (p - ν a) ∧
      0 < cross2D (ν c - ν b) (p - ν b) ∧ 0 < cross2D (ν a - ν c) (p - ν c) := by
  simp [mem_polyOpen_iff, Fin.forall_fin_succ]

/-- A vertex `o` of a strictly convex polygon `L` is not in a counterclockwise closed triangle
whose corners are points of `polyClosed ν L` other than `ν o`. -/
private lemma notMem_polyClosed_triple_of_mem {L : List V} (hL : IsStrictConvexPoly ν L)
    {o : V} (ho : o ∈ L) {x y z : V} (hccw : 0 < cross2D (ν y - ν x) (ν z - ν x))
    (hx : ν x ∈ polyClosed ν L) (hy : ν y ∈ polyClosed ν L) (hz : ν z ∈ polyClosed ν L)
    (hxo : ν x ≠ ν o) (hyo : ν y ≠ ν o) (hzo : ν z ≠ ν o) :
    ν o ∉ polyClosed ν [x, y, z] := by
  obtain ⟨a, b, hao, hob, hbL, hba, hbo⟩ := exists_pred_succ hL ho
  have kx := cross2D_add_pos_of_ne hL hao hob hbL hba hbo hx hxo
  have ky := cross2D_add_pos_of_ne hL hao hob hbL hba hbo hy hyo
  have kz := cross2D_add_pos_of_ne hL hao hob hbL hba hbo hz hzo
  intro hmem
  obtain ⟨hγ, hα, hβ⟩ := mem_polyClosed_triple.mp hmem
  have e1 := cross2D_bary (ν x) (ν y) (ν z) (ν o) (ν o - ν a) (ν a)
  have e2 := cross2D_bary (ν x) (ν y) (ν z) (ν o) (ν b - ν o) (ν o)
  have hsum := cross2D_bary_sum (ν x) (ν y) (ν z) (ν o)
  rw [cross2D_self, mul_zero] at e1
  rw [sub_self, cross2D_zero_right, mul_zero] at e2
  have hpos : 0 < cross2D (ν z - ν y) (ν o - ν y) ∨ 0 < cross2D (ν x - ν z) (ν o - ν z) ∨
      0 < cross2D (ν y - ν x) (ν o - ν x) := by
    by_contra h
    push Not at h
    linarith
  rcases hpos with h | h | h
  · nlinarith [mul_pos h kx, mul_nonneg hβ ky.le, mul_nonneg hγ kz.le]
  · nlinarith [mul_nonneg hα kx.le, mul_pos h ky, mul_nonneg hγ kz.le]
  · nlinarith [mul_nonneg hα kx.le, mul_nonneg hβ ky.le, mul_pos h kz]

/-- A segment from a point of `polyOpen ν L` to a point outside `polyClosed ν L` meets
`polyClosed ν L \ polyOpen ν L` at a point of its interior. -/
private lemma exists_mem_openSegment_boundary {L : List V} {a b : ℂ} (ha : a ∈ polyOpen ν L)
    (hb : b ∉ polyClosed ν L) :
    ∃ p ∈ openSegment ℝ a b, p ∈ polyClosed ν L ∧ p ∉ polyOpen ν L := by
  by_contra hcon
  push Not at hcon
  have hsub : segment ℝ a b ⊆ polyOpen ν L ∪ (polyClosed ν L)ᶜ := by
    intro p hp
    by_cases hpc : p ∈ polyClosed ν L
    · refine Or.inl ?_
      by_cases hpa : p = a
      · exact hpa ▸ ha
      · have hpb : p ≠ b := fun h ↦ hb (h ▸ hpc)
        exact hcon p (mem_openSegment_of_ne_left_right (Ne.symm hpa) (Ne.symm hpb) hp) hpc
    · exact Or.inr hpc
  rcases (convex_segment a b).isPreconnected.subset_or_subset (isOpen_polyOpen ν L)
      (isClosed_polyClosed ν L).isOpen_compl
      (Set.disjoint_left.mpr fun p hp hpc ↦ hpc (polyOpen_subset_polyClosed ν L hp)) hsub
    with h | h
  · exact hb (polyOpen_subset_polyClosed ν L (h (right_mem_segment ℝ a b)))
  · exact h (left_mem_segment ℝ a b) (polyOpen_subset_polyClosed ν L ha)

/-- A boundary point of a counterclockwise triangle lies on one of its sides. -/
private lemma mem_sides_of_boundary {a b c : V} (hT : IsStrictConvexPoly ν [a, b, c]) {p : ℂ}
    (hp : p ∈ polyClosed ν [a, b, c]) (hpo : p ∉ polyOpen ν [a, b, c]) :
    p ∈ segment ℝ (ν a) (ν b) ∨ p ∈ segment ℝ (ν b) (ν c) ∨ p ∈ segment ℝ (ν c) (ν a) := by
  obtain ⟨h1, h2, h3⟩ := mem_polyClosed_triple.mp hp
  by_cases hab : cross2D (ν b - ν a) (p - ν a) = 0
  · exact Or.inl (hT.mem_segment_of_cross2D_eq_zero hp ⟨0, by simp⟩ hab)
  by_cases hbc : cross2D (ν c - ν b) (p - ν b) = 0
  · exact Or.inr (Or.inl (hT.mem_segment_of_cross2D_eq_zero hp ⟨1, by simp⟩ hbc))
  by_cases hca : cross2D (ν a - ν c) (p - ν c) = 0
  · have h := hT.mem_segment_of_cross2D_eq_zero hp ⟨2, by simp⟩ (by simpa using hca)
    exact Or.inr (Or.inr (by simpa using h))
  exact absurd (mem_polyOpen_triple.mpr ⟨lt_of_le_of_ne h1 (Ne.symm hab),
    lt_of_le_of_ne h2 (Ne.symm hbc), lt_of_le_of_ne h3 (Ne.symm hca)⟩) hpo

end Geometry

/-! ### List helpers -/

/-- A vertex of a list has a cyclic successor exactly when it is in the list. -/
private lemma exists_hasDirEdge_succ_iff_mem {L : List V} {u : V} :
    (∃ w, hasDirEdge L u w) ↔ u ∈ L := by
  constructor
  · rintro ⟨w, i, hi, rfl, -⟩
    exact List.getElem_mem _
  · intro hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
    exact ⟨_, j, hj, rfl, rfl⟩

/-- A vertex of a list has a cyclic predecessor exactly when it is in the list. -/
private lemma exists_hasDirEdge_pred_iff_mem {L : List V} {u : V} :
    (∃ w, hasDirEdge L w u) ↔ u ∈ L := by
  constructor
  · rintro ⟨w, i, hi, -, rfl⟩
    exact List.getElem_mem _
  · intro hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · refine ⟨_, L.length - 1, by omega, rfl, ?_⟩
      simp only [Nat.sub_add_cancel (show 1 ≤ L.length by omega), Nat.mod_self]
    · refine ⟨_, j - 1, by omega, rfl, ?_⟩
      simp only [Nat.sub_add_cancel hj0, Nat.mod_eq_of_lt hj]

namespace ConvexDrawing

/-! ### Faces and darts -/

/-- Every dart of a face is an edge of `G`. -/
theorem adj_of_faceDart (D : ConvexDrawing G) {f : D.DualVert} {u v : V}
    (h : D.faceDart f u v) : G.Adj u v := by
  rcases f with _ | F
  · exact (D.outer_cycle.adj_of_hasDirEdge ((D.faceDart_none u v).mp h)).symm
  · exact (D.faces_cycle F.val F.property).adj_of_hasDirEdge ((D.faceDart_some F u v).mp h)

/-- Every dart of `G` has exactly one face on its left. -/
theorem existsUnique_faceDart (D : ConvexDrawing G) {u v : V} (huv : G.Adj u v) :
    ∃! f : D.DualVert, D.faceDart f u v := by
  by_cases hvu : hasDirEdge D.outer v u
  · refine ⟨none, (D.faceDart_none u v).mpr hvu, ?_⟩
    rintro (_ | ⟨F, hF⟩) hf
    · rfl
    · exact absurd ((D.faceDart_some _ u v).mp hf) ((D.inc_outer v u hvu).2 F hF)
  · have hex : ∃! F, F ∈ D.faces ∧ hasDirEdge F u v := by
      by_cases huv' : hasDirEdge D.outer u v
      · exact (D.inc_outer u v huv').1
      · exact (D.inc_inner u v huv huv' hvu).1
    obtain ⟨F, ⟨hF, hFuv⟩, huniq⟩ := hex
    refine ⟨some ⟨F, hF⟩, (D.faceDart_some _ u v).mpr hFuv, ?_⟩
    rintro (_ | ⟨F', hF'⟩) hf
    · exact absurd ((D.faceDart_none u v).mp hf) hvu
    · obtain rfl := huniq F' ⟨hF', (D.faceDart_some _ u v).mp hf⟩
      rfl

/-- A dart lies in only one face. -/
theorem eq_of_faceDart (D : ConvexDrawing G) {f g : D.DualVert} {u v : V}
    (hf : D.faceDart f u v) (hg : D.faceDart g u v) : f = g :=
  (D.existsUnique_faceDart (D.adj_of_faceDart hf)).unique hf hg

/-- The head of a dart of a face is a vertex of the face. -/
theorem mem_faceVerts_of_faceDart_right (D : ConvexDrawing G) {f : D.DualVert} {u v : V}
    (h : D.faceDart f u v) : v ∈ D.faceVerts f := by
  rw [mem_faceVerts]
  rcases f with _ | F
  · simp only [faceDart_none] at h ⊢
    exact exists_hasDirEdge_pred_iff_mem.mpr (exists_hasDirEdge_succ_iff_mem.mp ⟨u, h⟩)
  · simp only [faceDart_some] at h ⊢
    exact exists_hasDirEdge_succ_iff_mem.mpr (exists_hasDirEdge_pred_iff_mem.mp ⟨u, h⟩)

/-- Every face of a triangulated convex drawing is a directed triangle: its darts are exactly
`a → b`, `b → c` and `c → a` for three distinct vertices `a`, `b`, `c`. -/
theorem IsTriangulated.exists_faceDart_triangle {D : ConvexDrawing G} (hD : D.IsTriangulated)
    (f : D.DualVert) : ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      ∀ u v, D.faceDart f u v ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = a) := by
  have key : ∀ L : List V, L.length = 3 → L.Nodup → ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      ∀ u v, hasDirEdge L u v ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = a) := by
    intro L hL hnd
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hL
    refine ⟨a, b, c, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, hasDirEdge_triangle_iff a b c⟩ <;>
      simp [h] at hnd
  rcases f with _ | F
  · obtain ⟨a, b, c, hab, hbc, hac, h⟩ := key D.outer hD.outer_length D.outer_cycle.2.1
    refine ⟨a, c, b, hac, hbc.symm, hab, fun u v ↦ ?_⟩
    rw [faceDart_none, h]
    tauto
  · obtain ⟨a, b, c, hab, hbc, hac, h⟩ :=
      key F.val (hD.faces_length F.val F.property) (D.faces_cycle F.val F.property).2.1
    exact ⟨a, b, c, hab, hbc, hac, fun u v ↦ by rw [faceDart_some, h]⟩

/-- No face of a triangulated convex drawing holds both a dart and its reverse. -/
theorem IsTriangulated.faceDart_asymm {D : ConvexDrawing G} (hD : D.IsTriangulated)
    {f : D.DualVert} {u v : V} (h : D.faceDart f u v) : ¬ D.faceDart f v u := by
  intro h'
  obtain ⟨a, b, c, hab, hbc, hac, hf⟩ := hD.exists_faceDart_triangle f
  rw [hf] at h h'
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> subst_vars <;> contradiction

/-! ### Drawing helpers -/

/-- A vertex other than the ends of an edge is not on the edge's closed segment. -/
private lemma vertex_notMem_segment (D : ConvexDrawing G) {s t w : V} (hst : G.Adj s t)
    (hws : w ≠ s) (hwt : w ≠ t) : D.ν w ∉ segment ℝ (D.ν s) (D.ν t) := by
  rw [← insert_endpoints_openSegment, ← segment_image_Ioo_eq_openSegment]
  rintro (h | h | h)
  · exact hws (D.planar.injective_vertex h)
  · exact hwt (D.planar.injective_vertex h)
  · exact D.planar.vertex_notMem_image_Ioo hst w h

/-- An interior point of the segment of an edge `uw` is not on the closed segment of an edge `st`
with `u ∉ {s, t}`. -/
private lemma false_of_mem_openSegment_of_mem_segment (D : ConvexDrawing G) {u w s t : V}
    (huw : G.Adj u w) (hst : G.Adj s t) (hus : u ≠ s) (hut : u ≠ t) {p : ℂ}
    (hp : p ∈ openSegment ℝ (D.ν u) (D.ν w)) (hp' : p ∈ segment ℝ (D.ν s) (D.ν t)) : False := by
  rw [← segment_image_Ioo_eq_openSegment] at hp
  rw [← insert_endpoints_openSegment, ← segment_image_Ioo_eq_openSegment] at hp'
  rcases hp' with rfl | rfl | hp'
  · exact D.planar.vertex_notMem_image_Ioo huw s hp
  · exact D.planar.vertex_notMem_image_Ioo huw t hp
  · refine Set.disjoint_left.mp (D.planar.disjoint_image_Ioo huw hst ?_) hp hp'
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hus h1
    · exact hut h1

/-- The closed segment of an edge misses the interior of every bounded face. -/
private lemma segment_disjoint_polyOpen [Finite V] (D : ConvexDrawing G)
    (hdeg : ∀ v : V, ∃ w : V, G.Adj v w) {F : List V} (hF : F ∈ D.faces) {s t : V}
    (hst : G.Adj s t) {p : ℂ} (hp : p ∈ segment ℝ (D.ν s) (D.ν t)) : p ∉ polyOpen D.ν F := by
  rw [← insert_endpoints_openSegment] at hp
  rcases hp with rfl | rfl | hp
  · exact (D.partition hdeg).2.2.1 F hF s
  · exact (D.partition hdeg).2.2.1 F hF t
  · exact Set.disjoint_left.mp (D.edge_openSegment_disjoint_polyOpen hdeg hF hst) hp

/-- Three pairwise adjacent vertices are not collinear in a convex drawing. -/
private lemma cross2D_ne_zero_of_adj (D : ConvexDrawing G) {x y z : V} (hxy : G.Adj x y)
    (hyz : G.Adj y z) (hxz : G.Adj x z) : cross2D (D.ν y - D.ν x) (D.ν z - D.ν x) ≠ 0 := by
  intro h0
  have hne : D.ν y - D.ν x ≠ 0 := sub_ne_zero.mpr (D.planar.injective_vertex.ne hxy.ne.symm)
  obtain ⟨t, ht⟩ := (cross2D_eq_zero_iff_exists_smul hne).mp h0
  rcases le_or_gt t 0 with ht0 | ht0
  · -- `x` lies on the segment `[y, z]`
    have h1 : 1 - t ≠ 0 := by linarith
    refine vertex_notMem_segment D hyz hxy.ne hxz.ne
      (mem_segment_of_eq_add_smul (s := 1 / (1 - t)) (div_nonneg zero_le_one (by linarith))
        ((div_le_one (by linarith)).mpr (by linarith)) ?_)
    have hzy : D.ν z - D.ν y = (t - 1) • (D.ν y - D.ν x) := by
      rw [sub_smul, one_smul, ← ht]; abel
    rw [hzy, smul_smul, show 1 / (1 - t) * (t - 1) = -1 by field_simp; ring, neg_one_smul]
    abel
  · rcases le_or_gt t 1 with ht1 | ht1
    · -- `z` lies on the segment `[x, y]`
      exact vertex_notMem_segment D hxy hxz.ne.symm hyz.ne.symm
        (mem_segment_of_eq_add_smul ht0.le ht1 (by rw [← ht]; abel))
    · -- `y` lies on the segment `[x, z]`
      refine vertex_notMem_segment D hxz hxy.ne.symm hyz.ne
        (mem_segment_of_eq_add_smul (s := 1 / t) (div_nonneg zero_le_one (by linarith))
          ((div_le_one (by linarith)).mpr (by linarith)) ?_)
      rw [ht, smul_smul, one_div, inv_mul_cancel₀ (by linarith : t ≠ 0), one_smul]
      abel

/-! ### Triangulated drawings -/

/-- A maximal planar graph has no topologically planar proper supergraph `G ⊔ edge a b`. -/
private lemma false_of_isTopologicallyPlanar_sup_edge [Finite V] (hG : G.IsMaximalPlanarGraph)
    {a b : V} (hab : a ≠ b) (hnadj : ¬ G.Adj a b)
    (hpl : (G ⊔ edge a b).IsTopologicallyPlanar) : False := by
  have : Fintype V := Fintype.ofFinite V
  have h3 : 3 ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]; exact (isMaximalPlanarGraph_iff.mp hG).1
  have hbound := hpl.isWagnerPlanar.ncard_edgeSet_add_six_le h3
  rw [← Nat.card_eq_fintype_card] at hbound
  refine hG.not_lt_of_ncard_edgeSet_add_six_le hbound
    (lt_of_le_of_ne le_sup_left fun heq ↦ hnadj ?_)
  rw [heq]
  exact (sup_adj _ _ _ _).mpr (Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩))

/-- Adding one edge `ab` to `G`, drawn by `ρ` inside a region `U` that contains no vertex and meets
no edge of `D`, keeps the graph topologically planar. -/
private lemma isTopologicallyPlanar_sup_edge (D : ConvexDrawing G) {a b : V}
    (ρ : ∀ u v : V, _root_.Path (D.ν u) (D.ν v)) {U : Set ℂ}
    (hρ : ∀ u v : V, s(u, v) = s(a, b) →
      Function.Injective (ρ u v) ∧ ρ u v '' Set.Ioo 0 1 ⊆ U)
    (hUv : ∀ w : V, D.ν w ∉ U)
    (hUe : ∀ u v : V, G.Adj u v → Disjoint (openSegment ℝ (D.ν u) (D.ν v)) U) :
    (G ⊔ edge a b).IsTopologicallyPlanar := by
  classical
  have hnew : ∀ {u v : V}, (G ⊔ edge a b).Adj u v → ¬ G.Adj u v → s(u, v) = s(a, b) := by
    intro u v h hG
    rcases (sup_adj _ _ _ _).mp h with h' | h'
    · exact absurd h' hG
    · exact Sym2.eq_iff.mpr ((edge_adj _ _ _ _).mp h').1
  refine IsPlanarDrawing.of_unsymmetrized D.planar.injective_vertex
    (fun u v _ ↦ if G.Adj u v then _root_.Path.segment (D.ν u) (D.ν v) else ρ u v) ?_ ?_ ?_
  · intro u v h
    by_cases hG : G.Adj u v
    · simp only [hG, ↓reduceIte]
      exact D.planar.injective_arc hG
    · simp only [hG, ↓reduceIte]
      exact (hρ u v (hnew h hG)).1
  · intro u v h w
    by_cases hG : G.Adj u v
    · simp only [hG, ↓reduceIte]
      exact D.planar.vertex_notMem_image_Ioo hG w
    · simp only [hG, ↓reduceIte]
      exact fun hw ↦ hUv w ((hρ u v (hnew h hG)).2 hw)
  · intro u v u' v' h h' hne
    by_cases hG : G.Adj u v <;> by_cases hG' : G.Adj u' v' <;> simp only [hG, hG', ↓reduceIte]
    · exact D.planar.disjoint_image_Ioo hG hG' hne
    · rw [segment_image_Ioo_eq_openSegment]
      exact (hUe u v hG).mono_right (hρ u' v' (hnew h' hG')).2
    · rw [segment_image_Ioo_eq_openSegment]
      exact ((hUe u' v' hG').mono_right (hρ u v (hnew h hG)).2).symm
    · exact absurd ((hnew h hG).trans (hnew h' hG').symm) hne

/-- Every convex drawing of a `3`-connected maximal planar graph is triangulated. -/
theorem isTriangulated_of_isMaximalPlanarGraph [Finite V] (D : ConvexDrawing G)
    (hG : G.IsMaximalPlanarGraph) (h3 : G.IsVertexConnected 3) : D.IsTriangulated := by
  have hdeg := exists_adj_of_isVertexConnected_three h3
  refine ⟨?_, fun F hF ↦ ?_⟩
  · -- the outer cycle: join `outer[0]` and `outer[2]` around the outside
    by_contra hne
    have hconv := D.outer_convex
    have hlen : 4 ≤ D.outer.length := by have := hconv.1; omega
    obtain ⟨a, c, b, d, rest, hout⟩ : ∃ a c b d rest, D.outer = a :: c :: b :: d :: rest := by
      match hm : D.outer with
      | a :: c :: b :: d :: rest => exact ⟨a, c, b, d, rest, rfl⟩
      | [] => simp [hm] at hlen
      | [_] => simp [hm] at hlen
      | [_, _] => simp [hm] at hlen
      | [_, _, _] => simp [hm] at hlen
    have hnd : (a :: c :: b :: d :: rest).Nodup := hout ▸ hconv.2.1
    have hab : a ≠ b := by rintro rfl; simp at hnd
    have hca : c ≠ a := by rintro rfl; simp at hnd
    have hcb : c ≠ b := by rintro rfl; simp at hnd
    have hac' : hasDirEdge D.outer a c := by
      rw [hout]; exact hasDirEdge_getElem_succ (L := a :: c :: b :: d :: rest) 0 (by simp)
    have hcb' : hasDirEdge D.outer c b := by
      rw [hout]; exact hasDirEdge_getElem_succ (L := a :: c :: b :: d :: rest) 1 (by simp)
    have hbL : b ∈ D.outer := by rw [hout]; simp
    have hX : 0 < cross2D (D.ν c - D.ν a) (D.ν b - D.ν a) :=
      cross2D_pos_of_hasDirEdge hconv hac' hbL hab.symm hcb.symm
    have hnadj : ¬ G.Adj a b := by
      have hne' : b :: d :: rest ≠ [] := List.cons_ne_nil _ _
      have hrot : D.outer.rotate 0 =
          a :: c :: ((b :: d :: rest).dropLast ++ [(b :: d :: rest).getLast hne']) := by
        rw [List.rotate_zero, List.dropLast_append_getLast hne', hout]
      refine (outer_q_mid_disjoint_face h3 D hrot ?_).1
      simp [List.dropLast]
    -- the new edge runs `a → P → b` with `P` beyond the outer edges `a → c` and `c → b`
    obtain ⟨P, hP⟩ : ∃ P : ℂ, P = D.ν c + (D.ν c - D.ν a) + (D.ν c - D.ν b) := ⟨_, rfl⟩
    have hPa : cross2D (D.ν c - D.ν a) (P - D.ν a) =
        -cross2D (D.ν c - D.ν a) (D.ν b - D.ν a) := by
      rw [hP]
      simp only [cross2D_def, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
      ring
    have hPc : cross2D (D.ν b - D.ν c) (P - D.ν c) =
        -cross2D (D.ν c - D.ν a) (D.ν b - D.ν a) := by
      rw [hP]
      simp only [cross2D_def, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
      ring
    have hac : cross2D (D.ν b - D.ν c) (D.ν a - D.ν c) =
        cross2D (D.ν c - D.ν a) (D.ν b - D.ν a) := by
      simp only [cross2D_def, Complex.sub_re, Complex.sub_im]
      ring
    have hPa' : D.ν a ≠ P := by
      intro h
      rw [← h, sub_self, cross2D_zero_right] at hPa
      linarith
    have hPb' : D.ν b ≠ P := by
      intro h
      rw [← h, cross2D_self] at hPc
      linarith
    have hgood : ∀ w, w = a ∨ w = b → ∀ q ∈ segment ℝ (D.ν w) P, q ≠ D.ν w →
        q ∉ polyClosed D.ν D.outer := by
      rintro w (rfl | rfl) q ⟨α, β, hα, hβ, hαβ, rfl⟩ hq hmem
      · have h1 := cross2D_nonneg_of_hasDirEdge hmem hac'
        rw [cross2D_combo _ _ _ _ hαβ, sub_self, cross2D_zero_right, hPa] at h1
        have hβ0 : 0 < β := by
          refine lt_of_le_of_ne hβ fun h ↦ hq ?_
          rw [← h, show α = 1 by linarith, one_smul, zero_smul, add_zero]
        nlinarith
      · have h1 := cross2D_nonneg_of_hasDirEdge hmem hcb'
        rw [cross2D_combo _ _ _ _ hαβ, cross2D_self, hPc] at h1
        have hβ0 : 0 < β := by
          refine lt_of_le_of_ne hβ fun h ↦ hq ?_
          rw [← h, show α = 1 by linarith, one_smul, zero_smul, add_zero]
        nlinarith
    have hinter : segment ℝ (D.ν a) P ∩ segment ℝ P (D.ν b) = {P} := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro q ⟨⟨α, β, hα, hβ, hαβ, rfl⟩, ⟨α', β', hα', hβ', hαβ', h2⟩⟩
        have e1 := cross2D_combo (D.ν c - D.ν a) (D.ν a) (D.ν a) P hαβ
        have e2 := cross2D_combo (D.ν b - D.ν c) (D.ν c) (D.ν a) P hαβ
        have e3 := cross2D_combo (D.ν c - D.ν a) (D.ν a) P (D.ν b) hαβ'
        have e4 := cross2D_combo (D.ν b - D.ν c) (D.ν c) P (D.ν b) hαβ'
        rw [h2] at e3 e4
        rw [sub_self, cross2D_zero_right, hPa] at e1
        rw [hac, hPc] at e2
        rw [hPa] at e3
        rw [hPc, cross2D_self] at e4
        have hαX : α * cross2D (D.ν c - D.ν a) (D.ν b - D.ν a) = 0 := by
          nlinarith [mul_nonneg hα hX.le, mul_nonneg hβ' hX.le]
        have hα0 : α = 0 := (mul_eq_zero.mp hαX).resolve_right hX.ne'
        rw [Set.mem_singleton_iff, hα0, show β = 1 by linarith, zero_smul, one_smul, zero_add]
      · rintro _ rfl
        exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
    apply false_of_isTopologicallyPlanar_sup_edge hG hab hnadj
    refine isTopologicallyPlanar_sup_edge D
      (fun u v ↦ (_root_.Path.segment (D.ν u) P).trans (_root_.Path.segment P (D.ν v)))
      (U := (polyClosed D.ν D.outer)ᶜ) ?_ (fun w hw ↦ hw (D.verts_in_outer w)) ?_
    · intro u v huv
      have hu : u = a ∨ u = b := by
        rcases Sym2.eq_iff.mp huv with ⟨h, -⟩ | ⟨h, -⟩
        exacts [Or.inl h, Or.inr h]
      have hv : v = a ∨ v = b := by
        rcases Sym2.eq_iff.mp huv with ⟨-, h⟩ | ⟨-, h⟩
        exacts [Or.inr h, Or.inl h]
      have hPu : D.ν u ≠ P := by rcases hu with rfl | rfl; exacts [hPa', hPb']
      have hPv : P ≠ D.ν v := by rcases hv with rfl | rfl; exacts [hPa'.symm, hPb'.symm]
      have hmeet : Set.range (_root_.Path.segment (D.ν u) P) ∩
          Set.range (_root_.Path.segment P (D.ν v)) = {P} := by
        rw [Path.range_segment, Path.range_segment]
        rcases Sym2.eq_iff.mp huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
          exact hinter
        · rw [h1, h2, segment_symm ℝ (D.ν b) P, segment_symm ℝ P (D.ν a), Set.inter_comm]
          exact hinter
      have hinj := TauCeti.injective_path_trans_of_inter_singleton
        (Path.segment_injective_of_ne hPu) (Path.segment_injective_of_ne hPv) hmeet
      refine ⟨hinj, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have hmem : ((_root_.Path.segment (D.ν u) P).trans (_root_.Path.segment P (D.ν v))) t ∈
          segment ℝ (D.ν u) P ∪ segment ℝ P (D.ν v) := by
        rw [← Path.range_segment, ← Path.range_segment, ← Path.trans_range]
        exact Set.mem_range_self t
      have h0 : ((_root_.Path.segment (D.ν u) P).trans (_root_.Path.segment P (D.ν v))) t ≠
          D.ν u := fun h ↦ ht.1.ne' (hinj (h.trans (_root_.Path.source _).symm))
      have h1 : ((_root_.Path.segment (D.ν u) P).trans (_root_.Path.segment P (D.ν v))) t ≠
          D.ν v := fun h ↦ ht.2.ne (hinj (h.trans (_root_.Path.target _).symm))
      rcases hmem with hm | hm
      · exact hgood u hu _ hm h0
      · exact hgood v hv _ (by rwa [segment_symm]) h1
    · intro u v _
      exact Set.disjoint_left.mpr fun p hp hpc ↦ hpc ((convex_polyClosed _ _).segment_subset
        (D.verts_in_outer u) (D.verts_in_outer v) (openSegment_subset_segment ℝ _ _ hp))
  · -- a bounded face: join `F[0]` and `F[2]` by a chord inside `F`
    by_contra hne
    have hconv := D.faces_convex F hF
    have hlen : 4 ≤ F.length := by have := hconv.1; omega
    obtain ⟨a, ha⟩ : ∃ a, F[0]'(by omega) = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, F[2]'(by omega) = b := ⟨_, rfl⟩
    have hab : a ≠ b := by
      rw [← ha, ← hb]
      intro h
      have := (List.Nodup.getElem_inj_iff hconv.2.1).mp h
      omega
    have hsub : openSegment ℝ (D.ν a) (D.ν b) ⊆ polyOpen D.ν F := by
      intro p hp
      rw [← ha, ← hb] at hp
      exact hconv.mem_polyOpen_of_mem_openSegment_nonadj (a := ⟨0, by omega⟩)
        (b := ⟨2, by omega⟩) (by simp [Fin.ext_iff])
        (by simp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by simp only; rw [Nat.mod_eq_of_lt (by omega)]; omega) hp
    have hnadj : ¬ G.Adj a b := fun hadj ↦ by
      have hm : (1 / 2 : ℝ) • D.ν a + (1 / 2 : ℝ) • D.ν b ∈ openSegment ℝ (D.ν a) (D.ν b) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
      exact Set.disjoint_left.mp (D.edge_openSegment_disjoint_polyOpen hdeg hF hadj) hm (hsub hm)
    apply false_of_isTopologicallyPlanar_sup_edge hG hab hnadj
    refine isTopologicallyPlanar_sup_edge D (fun u v ↦ _root_.Path.segment (D.ν u) (D.ν v))
      (U := polyOpen D.ν F) ?_ (fun w ↦ (D.partition hdeg).2.2.1 F hF w)
      (fun u v huv ↦ D.edge_openSegment_disjoint_polyOpen hdeg hF huv)
    intro u v huv
    rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨Path.segment_injective_of_ne (D.planar.injective_vertex.ne hab), ?_⟩
      rw [segment_image_Ioo_eq_openSegment]
      exact hsub
    · refine ⟨Path.segment_injective_of_ne (D.planar.injective_vertex.ne hab.symm), ?_⟩
      rw [segment_image_Ioo_eq_openSegment, openSegment_symm]
      exact hsub

/-! ### Triangles are faces -/

/-- A vertex of `G` outside `{x, y, z}` in the closed triangle `xyz` lies in its interior. -/
private lemma mem_polyOpen_of_mem_polyClosed_triple (D : ConvexDrawing G) {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z)
    (hT : IsStrictConvexPoly D.ν [x, y, z]) {w : V} (hw : w ∉ ({x, y, z} : Set V))
    (hwc : D.ν w ∈ polyClosed D.ν [x, y, z]) : D.ν w ∈ polyOpen D.ν [x, y, z] := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
  obtain ⟨hwx, hwy, hwz⟩ := hw
  by_contra hwo
  rcases mem_sides_of_boundary hT hwc hwo with h | h | h
  · exact vertex_notMem_segment D hxy hwx hwy h
  · exact vertex_notMem_segment D hyz hwy hwz h
  · exact vertex_notMem_segment D hxz.symm hwz hwx h

/-- If `G - {x, y, z}` is connected and some vertex `o ∉ {x, y, z}` lies outside the closed
triangle `xyz`, then no vertex lies strictly inside it. -/
private lemma notMem_polyOpen_triple (D : ConvexDrawing G) {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) (hT : IsStrictConvexPoly D.ν [x, y, z])
    (hpre : (G.induce ({x, y, z} : Set V)ᶜ).Preconnected) {o : V}
    (hoT : o ∉ ({x, y, z} : Set V)) (hout : D.ν o ∉ polyClosed D.ν [x, y, z]) (v : V) :
    D.ν v ∉ polyOpen D.ν [x, y, z] := by
  intro hv
  have hvT : v ∉ ({x, y, z} : Set V) := fun h ↦ hT.vertex_notMem_polyOpen (by simpa using h) hv
  obtain ⟨W⟩ := hpre ⟨v, hvT⟩ ⟨o, hoT⟩
  obtain ⟨d, -, hd1, hd2⟩ := W.exists_boundary_dart
    {q | D.ν q.val ∈ polyOpen D.ν [x, y, z]} hv
    (fun h ↦ hout (polyOpen_subset_polyClosed _ _ h))
  have hd1' : D.ν d.fst.val ∈ polyOpen D.ν [x, y, z] := hd1
  have hd2' : D.ν d.snd.val ∉ polyOpen D.ν [x, y, z] := hd2
  have hadj : G.Adj d.fst.val d.snd.val := induce_adj.mp d.adj
  have hu : d.fst.val ∉ ({x, y, z} : Set V) := d.fst.property
  have hwc : D.ν d.snd.val ∉ polyClosed D.ν [x, y, z] := fun h ↦
    hd2' (mem_polyOpen_of_mem_polyClosed_triple D hxy hyz hxz hT d.snd.property h)
  obtain ⟨p, hp, hpc, hpo⟩ := exists_mem_openSegment_boundary hd1' hwc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
  obtain ⟨hux, huy, huz⟩ := hu
  rcases mem_sides_of_boundary hT hpc hpo with h | h | h
  · exact false_of_mem_openSegment_of_mem_segment D hadj hxy hux huy hp h
  · exact false_of_mem_openSegment_of_mem_segment D hadj hyz huy huz hp h
  · exact false_of_mem_openSegment_of_mem_segment D hadj hxz.symm huz hux hp h

/-- A counterclockwise triangle `xyz` of `G` with `G - {x, y, z}` connected and an outer vertex
outside `{x, y, z}` is, up to rotation, a bounded face. -/
private lemma exists_face_rotate_eq [Finite V] (D : ConvexDrawing G) (hD : D.IsTriangulated)
    (h3 : G.IsVertexConnected 3) {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z)
    (hxz : G.Adj x z) (hpre : (G.induce ({x, y, z} : Set V)ᶜ).Preconnected)
    (hccw : 0 < cross2D (D.ν y - D.ν x) (D.ν z - D.ν x)) {o : V} (ho : o ∈ D.outer)
    (hoT : o ∉ ({x, y, z} : Set V)) :
    ∃ F ∈ D.faces, ∃ k : ℕ, F.rotate k = [x, y, z] := by
  have hdeg := exists_adj_of_isVertexConnected_three h3
  have hT : IsStrictConvexPoly D.ν [x, y, z] :=
    isStrictConvexPoly_triangle hxy.ne hyz.ne hxz.ne hccw
  have hinj := D.planar.injective_vertex
  have hoT' := hoT
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hoT'
  obtain ⟨hox, hoy, hoz⟩ := hoT'
  have hout : D.ν o ∉ polyClosed D.ν [x, y, z] :=
    notMem_polyClosed_triple_of_mem D.outer_convex ho hccw (D.verts_in_outer x)
      (D.verts_in_outer y) (D.verts_in_outer z) (hinj.ne (Ne.symm hox)) (hinj.ne (Ne.symm hoy))
      (hinj.ne (Ne.symm hoz))
  have hempty := notMem_polyOpen_triple D hxy hyz hxz hT hpre hoT hout
  -- the bounded face on the left of `x → y`
  have hyx : ¬ hasDirEdge D.outer y x := fun h ↦ by
    have h1 := cross2D_nonneg_of_hasDirEdge (D.verts_in_outer z) h
    have h2 : cross2D (D.ν x - D.ν y) (D.ν z - D.ν y) =
        -cross2D (D.ν y - D.ν x) (D.ν z - D.ν x) := by
      simp only [cross2D_def, Complex.sub_re, Complex.sub_im]
      ring
    linarith
  obtain ⟨F, hF, hFxy⟩ : ∃ F ∈ D.faces, hasDirEdge F x y := by
    by_cases h : hasDirEdge D.outer x y
    · obtain ⟨F, ⟨hF, hFxy⟩, -⟩ := (D.inc_outer x y h).1
      exact ⟨F, hF, hFxy⟩
    · obtain ⟨F, ⟨hF, hFxy⟩, -⟩ := (D.inc_inner x y hxy h hyx).1
      exact ⟨F, hF, hFxy⟩
  have hF3 := hD.faces_length F hF
  obtain ⟨k, mid, w, hrot⟩ := rotate_to_head_dirEdge (by omega) hFxy
  have hmid : mid = [] := by
    have hl := congrArg List.length hrot
    rw [List.length_rotate, hF3] at hl
    simp only [List.length_cons, List.length_append] at hl
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hmid
  simp only [List.nil_append] at hrot
  refine ⟨F, hF, k, ?_⟩
  suffices hwz : w = z by rw [hrot, hwz]
  have hF' : IsStrictConvexPoly D.ν [x, y, w] := by
    rw [← hrot]; exact (isStrictConvexPoly_rotate_iff k).mpr (D.faces_convex F hF)
  have hFo : polyOpen D.ν [x, y, w] = polyOpen D.ν F := by rw [← hrot]; exact polyOpen_rotate k
  have hnd := hF'.2.1
  have hwx : w ≠ x := by rintro rfl; simp at hnd
  have hwy : w ≠ y := by rintro rfl; simp at hnd
  by_contra hwz
  have hwT : w ∉ ({x, y, z} : Set V) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hwx, hwy, hwz⟩
  have hwout : D.ν w ∉ polyClosed D.ν [x, y, z] := fun h ↦
    hempty w (mem_polyOpen_of_mem_polyClosed_triple D hxy hyz hxz hT hwT h)
  -- a point of both open triangles near the midpoint of `xy`
  have hc1 : 0 < cross2D (D.ν w - D.ν y) (D.ν x - D.ν y) :=
    cross2D_pos_of_hasDirEdge hF' (hasDirEdge_getElem_succ (L := [x, y, w]) 1 (by simp))
      (by simp) hxy.ne hwx.symm
  have hc2 : 0 < cross2D (D.ν x - D.ν w) (D.ν y - D.ν w) :=
    cross2D_pos_of_hasDirEdge hF' ⟨2, by simp, rfl, by simp⟩ (by simp) hwy.symm hxy.ne.symm
  obtain ⟨m, hm⟩ : ∃ m : ℂ, m = (1 / 2 : ℝ) • D.ν x + (1 / 2 : ℝ) • D.ν y := ⟨_, rfl⟩
  have hm1 : 0 < cross2D (D.ν w - D.ν y) (m - D.ν y) := by
    rw [hm, cross2D_combo _ _ _ _ (by norm_num), sub_self, cross2D_zero_right]
    linarith
  have hm2 : 0 < cross2D (D.ν x - D.ν w) (m - D.ν w) := by
    rw [hm, cross2D_combo _ _ _ _ (by norm_num), cross2D_self]
    linarith
  have hmT : m ∈ closure (polyOpen D.ν [x, y, z]) := by
    rw [hT.closure_polyOpen_eq_polyClosed, hm]
    exact (convex_polyClosed _ _).segment_subset (hT.mem_polyClosed_of_mem (by simp))
      (hT.mem_polyClosed_of_mem (by simp))
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hcont : ∀ a b : ℂ, Continuous fun p : ℂ ↦ cross2D a (p - b) := fun a b ↦
    continuous_cross2D.comp (continuous_const.prodMk (continuous_id.sub continuous_const))
  have hUo : IsOpen ({p : ℂ | 0 < cross2D (D.ν w - D.ν y) (p - D.ν y)} ∩
      {p : ℂ | 0 < cross2D (D.ν x - D.ν w) (p - D.ν w)}) :=
    (isOpen_lt continuous_const (hcont _ _)).inter (isOpen_lt continuous_const (hcont _ _))
  obtain ⟨q, ⟨hq1, hq2⟩, hqT⟩ := mem_closure_iff.mp hmT _ hUo ⟨hm1, hm2⟩
  have hqF : q ∈ polyOpen D.ν [x, y, w] :=
    mem_polyOpen_triple.mpr ⟨(mem_polyOpen_triple.mp hqT).1, hq1, hq2⟩
  have hseg : openSegment ℝ q (D.ν w) ⊆ polyOpen D.ν [x, y, w] := by
    have h := (convex_polyOpen D.ν [x, y, w]).openSegment_interior_closure_subset_interior
      (x := q) (y := D.ν w) (by rwa [(isOpen_polyOpen _ _).interior_eq])
      (by rw [hF'.closure_polyOpen_eq_polyClosed]; exact hF'.mem_polyClosed_of_mem (by simp))
    rwa [(isOpen_polyOpen _ _).interior_eq] at h
  obtain ⟨p, hp, hpc, hpo⟩ := exists_mem_openSegment_boundary hqT hwout
  have hpF := hseg hp
  rcases mem_sides_of_boundary hT hpc hpo with h | h | h
  · have h0 := cross2D_eq_zero_of_mem_segment h
    have h1 := (mem_polyOpen_triple.mp hpF).1
    linarith
  · exact segment_disjoint_polyOpen D hdeg hF hyz h (hFo ▸ hpF)
  · exact segment_disjoint_polyOpen D hdeg hF hxz.symm h (hFo ▸ hpF)

/-- In a triangulated convex drawing of a `3`-connected graph without separating triangles, every
triangle of `G` is the vertex set of a face. -/
theorem exists_faceVerts_eq_of_triangle [Finite V] (D : ConvexDrawing G) (hD : D.IsTriangulated)
    (h3 : G.IsVertexConnected 3) (hnosep : ∀ a b c : V, ¬ IsSeparatingTriangle G a b c)
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) :
    ∃ f : D.DualVert, D.faceVerts f = {x, y, z} := by
  classical
  have hpre : (G.induce ({x, y, z} : Set V)ᶜ).Preconnected := by
    by_contra h
    exact hnosep x y z (isSeparatingTriangle_iff.mpr ⟨hxy, hyz, hxz, h⟩)
  by_cases hall : ∀ o ∈ D.outer, o ∈ ({x, y, z} : Set V)
  · -- the outer cycle is `xyz`
    refine ⟨none, ?_⟩
    have hsub : D.outer.toFinset ⊆ {x, y, z} := by
      intro o ho
      simpa using hall o (List.mem_toFinset.mp ho)
    have hcard : ({x, y, z} : Finset V).card ≤ D.outer.toFinset.card := by
      rw [List.toFinset_card_of_nodup D.outer_convex.2.1]
      exact Finset.card_le_three.trans D.outer_convex.1
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    ext u
    rw [mem_faceVerts]
    simp only [faceDart_none]
    rw [exists_hasDirEdge_pred_iff_mem]
    refine ⟨hall u, fun hu ↦ ?_⟩
    have hu' : u ∈ ({x, y, z} : Finset V) := by simpa using hu
    rw [← heq] at hu'
    exact List.mem_toFinset.mp hu'
  · push Not at hall
    obtain ⟨o, ho, hoT⟩ := hall
    have key : ∀ {y z : V}, G.Adj x y → G.Adj y z → G.Adj x z →
        (G.induce ({x, y, z} : Set V)ᶜ).Preconnected → o ∉ ({x, y, z} : Set V) →
        0 < cross2D (D.ν y - D.ν x) (D.ν z - D.ν x) →
        ∃ f : D.DualVert, D.faceVerts f = {x, y, z} := by
      intro y z hxy hyz hxz hpre hoT hccw
      obtain ⟨F, hF, k, hrot⟩ := exists_face_rotate_eq D hD h3 hxy hyz hxz hpre hccw ho hoT
      refine ⟨some ⟨F, hF⟩, ?_⟩
      ext u
      rw [mem_faceVerts]
      simp only [faceDart_some]
      rw [exists_hasDirEdge_succ_iff_mem, ← List.mem_rotate (n := k), hrot]
      simp
    rcases lt_trichotomy (cross2D (D.ν y - D.ν x) (D.ν z - D.ν x)) 0 with hneg | h0 | hpos
    · have hset : ({x, z, y} : Set V) = {x, y, z} := by rw [Set.pair_comm]
      obtain ⟨f, hf⟩ := key hxz hyz.symm hxy (by rw [hset]; exact hpre) (by rw [hset]; exact hoT)
        (by rw [cross2D_skew]; linarith)
      exact ⟨f, hf.trans hset⟩
    · exact absurd h0 (cross2D_ne_zero_of_adj D hxy hyz hxz)
    · exact key hxy hyz hxz hpre hoT hpos

end ConvexDrawing

end SimpleGraph
