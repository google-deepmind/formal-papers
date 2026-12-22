module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Connected.PathConnected

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Simple Polygonal Arcs and Transversality in Open Connected Planar Domains

This module develops piecewise-linear polygonal paths in `ℂ` and proves that every open connected
subset of `ℂ` is simply polygonally connected, with general-position avoidance of arbitrary finite
point sets and transverse finite intersection with arbitrary finite families of line segments.

## Main declarations

- `TauCeti.complexSegmentPath`, `TauCeti.complexSegmentPath_apply`, `TauCeti.range_segmentPath`,
  `TauCeti.injective_segmentPath`: affine unit-interval parametrization of a complex line segment.
- `TauCeti.injective_path_trans_of_inter_singleton`: concatenation of two injective paths meeting
  only at their shared junction point is injective.
- `TauCeti.cross2`: real 2D determinant `(u, v) ↦ u.re * v.im - u.im * v.re` detecting collinearity
  and transverse segment intersections, with `TauCeti.exists_mem_ball_notMem_finset_lines`.
- `TauCeti.PolygonalPath`: a polygonal path given by a vertex list `pts : List ℂ` of length at
  least `2`, with `PolygonalPath.start`, `PolygonalPath.finish`, `PolygonalPath.numSegments`,
  `PolygonalPath.seg`, `PolygonalPath.trace`, `PolygonalPath.toPath`, `PolygonalPath.IsSimple`,
  `PolygonalPath.range_toPath`, and `PolygonalPath.IsSimple.injective_toPath`.
- `TauCeti.exists_simple_polygonalPath_in_open_connected`: every open connected `U ⊆ ℂ` joins any
  two distinct points `a, b ∈ U` by a simple polygonal arc in `U`.
- `TauCeti.exists_simple_polygonalPath_transverse`: general-position refinement avoiding any finite
  set of points and crossing any finite collection of line segments transversely in finitely many
  interior points.
-/

public section

open Function Metric Set Topology
open scoped unitInterval

namespace TauCeti

/-! ### 1. Segment Paths and Path Concatenation Injectivity -/

section SegmentAndConcat

/-- Affine path parametrizing `segment ℝ a b` over the unit interval `I`. -/
noncomputable def complexSegmentPath (a b : ℂ) : Path a b where
  toFun t := (1 - (t : ℝ)) • a + (t : ℝ) • b
  continuous_toFun :=
    ((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
      (continuous_subtypeVal.smul continuous_const)
  source' := by simp
  target' := by simp

/-- Evaluation formula for `TauCeti.complexSegmentPath`. -/
@[simp]
theorem complexSegmentPath_apply (a b : ℂ) (t : I) :
    complexSegmentPath a b t = (1 - (t : ℝ)) • a + (t : ℝ) • b := by rfl

/-- The range of `TauCeti.complexSegmentPath a b` is `segment ℝ a b`. -/
@[simp]
theorem range_segmentPath (a b : ℂ) : range (complexSegmentPath a b) = segment ℝ a b := by
  ext z
  simp only [mem_range, complexSegmentPath_apply, segment_eq_image]
  exact ⟨by rintro ⟨t, rfl⟩; exact ⟨t.val, t.property, rfl⟩, by rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩,
    rfl⟩⟩

private lemma isCompact_segment_complex (a b : ℂ) : IsCompact (segment ℝ a b) :=
  range_segmentPath a b ▸ isCompact_range (complexSegmentPath a b).continuous

/-- `TauCeti.complexSegmentPath a b` is injective whenever `a ≠ b`. -/
theorem injective_segmentPath {a b : ℂ} (hab : a ≠ b) : Injective (complexSegmentPath a b) := by
  intro s t hst
  have h1 : ((s : ℝ) - (t : ℝ)) • (b - a) = 0 := by
    calc ((s : ℝ) - (t : ℝ)) • (b - a)
        = ((1 - (s : ℝ)) • a + (s : ℝ) • b) - ((1 - (t : ℝ)) • a + (t : ℝ) • b) := by
          simp only [Complex.real_smul]; push_cast; ring
      _ = 0 := sub_eq_zero.mpr hst
  rcases smul_eq_zero.mp h1 with hst' | hba
  · exact Subtype.ext (sub_eq_zero.mp hst')
  · exact (hab (sub_eq_zero.mp hba).symm).elim

/-- The concatenation `α.trans β` of two injective paths whose ranges meet solely at their shared
junction point `b` is injective. -/
theorem injective_path_trans_of_inter_singleton {X : Type*} [TopologicalSpace X] {a b c : X}
    {α : Path a b} {β : Path b c} (hα : Injective α) (hβ : Injective β)
    (hmeet : range α ∩ range β = {b}) : Injective (α.trans β) := by
  intro s t hst
  rw [Path.trans_apply, Path.trans_apply] at hst
  split_ifs at hst with hs ht ht
  · exact Subtype.ext (by linarith [congrArg Subtype.val (hα hst)])
  · have hsI : 2 * (s : ℝ) ∈ I := ⟨by linarith [s.property.1], by linarith⟩
    have htI : 2 * (t : ℝ) - 1 ∈ I := ⟨by linarith, by linarith [t.property.2]⟩
    have hmem : α ⟨2 * s, hsI⟩ ∈ ({b} : Set X) := by
      rw [← hmeet]; exact ⟨mem_range_self _, hst ▸ mem_range_self (⟨2 * (t : ℝ) - 1, htI⟩ : I)⟩
    have h1 : (2 : ℝ) * s = 1 :=
      congrArg Subtype.val (hα ((mem_singleton_iff.mp hmem).trans α.target.symm))
    have h2 : 2 * (t : ℝ) - 1 = 0 :=
      congrArg Subtype.val (hβ ((hst.symm.trans (mem_singleton_iff.mp hmem)).trans β.source.symm))
    exact Subtype.ext (by linarith)
  · have htI : 2 * (t : ℝ) ∈ I := ⟨by linarith [t.property.1], by linarith⟩
    have hsI : 2 * (s : ℝ) - 1 ∈ I := ⟨by linarith, by linarith [s.property.2]⟩
    have hmem : α ⟨2 * t, htI⟩ ∈ ({b} : Set X) := by
      rw [← hmeet]; exact ⟨mem_range_self _, hst.symm ▸ mem_range_self (⟨2 * (s : ℝ) - 1, hsI⟩ : I)⟩
    have h1 : (2 : ℝ) * t = 1 :=
      congrArg Subtype.val (hα ((mem_singleton_iff.mp hmem).trans α.target.symm))
    have h2 : 2 * (s : ℝ) - 1 = 0 :=
      congrArg Subtype.val (hβ ((hst.trans (mem_singleton_iff.mp hmem)).trans β.source.symm))
    exact Subtype.ext (by linarith)
  · exact Subtype.ext (by linarith [congrArg Subtype.val (hβ hst)])

end SegmentAndConcat

/-! ### 2. 2D Cross Product, Transversality, and Finite Line Avoidance -/

section PlanarTransversality

/-- Two-dimensional real cross product (determinant) of complex numbers. -/
def cross2 (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- Unfolding lemma for `TauCeti.cross2`. -/
theorem cross2_def (u v : ℂ) : cross2 u v = u.re * v.im - u.im * v.re := by rfl

/-- Evaluation of `TauCeti.cross2`. -/
@[simp]
theorem cross2_apply (u v : ℂ) : cross2 u v = u.re * v.im - u.im * v.re := by rfl

/-- Antisymmetry of `TauCeti.cross2`. -/
theorem cross2_swap (u v : ℂ) : cross2 u v = -cross2 v u := by
  simp only [cross2_def]; ring

/-- Non-parallel line segments in `ℂ` intersect in at most one point. -/
theorem subsingleton_segment_inter_of_cross2_ne_zero {p q u v : ℂ}
    (h : cross2 (q - p) (v - u) ≠ 0) : (segment ℝ p q ∩ segment ℝ u v).Subsingleton := by
  rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩
  rw [segment_eq_image] at hx1 hx2 hy1 hy2
  rcases hx1 with ⟨sx, -, rfl⟩; rcases hx2 with ⟨tx, -, hxt⟩
  rcases hy1 with ⟨sy, -, rfl⟩; rcases hy2 with ⟨ty, -, hyt⟩
  dsimp only at hxt hyt
  have h1 : (sx - sy) • (q - p) = (tx - ty) • (v - u) := by
    calc (sx - sy) • (q - p)
        = ((1 - sx) • p + sx • q) - ((1 - sy) • p + sy • q) := by
          simp only [Complex.real_smul]; push_cast; ring
      _ = ((1 - tx) • u + tx • v) - ((1 - ty) • u + ty • v) := by rw [← hxt, ← hyt]
      _ = (tx - ty) • (v - u) := by simp only [Complex.real_smul]; push_cast; ring
  have hre := congrArg Complex.re h1; have him := congrArg Complex.im h1
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre him
  have hdet : (sx - sy) * cross2 (q - p) (v - u) = 0 := by
    calc (sx - sy) * cross2 (q - p) (v - u)
        = ((sx - sy) * (q - p).re) * (v - u).im - ((sx - sy) * (q - p).im) * (v - u).re := by
          rw [cross2_def]; ring
      _ = ((tx - ty) * (v - u).re) * (v - u).im - ((tx - ty) * (v - u).im) * (v - u).re := by
          rw [hre, him]
      _ = 0 := by ring
  rw [sub_eq_zero.mp ((mul_eq_zero.mp hdet).resolve_right h)]

/-- Two consecutive segments sharing an endpoint `b` with non-collinear directions meet only at
`{b}`. -/
theorem segment_inter_segment_eq_singleton_of_cross2_ne_zero {a b c : ℂ}
    (h : cross2 (b - a) (c - b) ≠ 0) : segment ℝ a b ∩ segment ℝ b c = {b} :=
  Subset.antisymm (fun _ hz ↦ subsingleton_segment_inter_of_cross2_ne_zero h hz
      ⟨right_mem_segment ℝ a b, left_mem_segment ℝ b c⟩)
    (by rintro z hz; rw [mem_singleton_iff.mp hz]
        exact ⟨right_mem_segment ℝ a b, left_mem_segment ℝ b c⟩)

/-- If `cross2 (q - p) (r - p) ≠ 0`, then `r ∉ segment ℝ p q`. -/
theorem notMem_segment_of_cross2_ne_zero {p q r : ℂ} (h : cross2 (q - p) (r - p) ≠ 0) :
    r ∉ segment ℝ p q := by
  intro hr; rw [segment_eq_image] at hr; rcases hr with ⟨t, -, hrt⟩
  have hrp : r - p = t • (q - p) := by rw [← hrt]; simp only [Complex.real_smul]; push_cast; ring
  apply h; rw [hrp, cross2_def]
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring

/-- Every nonempty open ball in `ℂ` contains a point avoiding any finite collection of affine
lines `{w | cross2 (w - c) d = 0}` with nonzero direction vectors `d ≠ 0`. -/
theorem exists_mem_ball_notMem_finset_lines (z : ℂ) {ε : ℝ} (hε : 0 < ε)
    (lines : Finset (ℂ × ℂ)) (hline : ∀ l ∈ lines, l.2 ≠ 0) :
    ∃ w ∈ ball z ε, ∀ l ∈ lines, cross2 (w - l.1) l.2 ≠ 0 := by
  classical
  let badX : Finset ℝ := (lines.filter fun l ↦ l.2.re = 0).image fun l ↦ l.1.re
  obtain ⟨x₀, hx₀Ioo, hx₀bad⟩ :=
    ((Ioo_infinite (show z.re - ε / 2 < z.re + ε / 2 by linarith)).sdiff
      (Finset.finite_toSet badX)).nonempty
  let yOf : ℂ × ℂ → ℝ := fun l ↦ l.1.im + (x₀ - l.1.re) * l.2.im / l.2.re
  let badY : Finset ℝ := (lines.filter fun l ↦ l.2.re ≠ 0).image yOf
  obtain ⟨y₀, hy₀Ioo, hy₀bad⟩ :=
    ((Ioo_infinite (show z.im - ε / 2 < z.im + ε / 2 by linarith)).sdiff
      (Finset.finite_toSet badY)).nonempty
  let w : ℂ := ⟨x₀, y₀⟩
  have hwball : w ∈ ball z ε := by
    rw [mem_ball, Complex.dist_eq]
    have hre : |(w - z).re| < ε / 2 := abs_lt.mpr ⟨by simp [w]; linarith [hx₀Ioo.1],
      by simp [w]; linarith [hx₀Ioo.2]⟩
    have him : |(w - z).im| < ε / 2 := abs_lt.mpr ⟨by simp [w]; linarith [hy₀Ioo.1],
      by simp [w]; linarith [hy₀Ioo.2]⟩
    linarith [Complex.norm_le_abs_re_add_abs_im (w - z)]
  refine ⟨w, hwball, fun l hl hzero ↦ ?_⟩
  rw [cross2_def] at hzero; simp only [Complex.sub_re, Complex.sub_im, w] at hzero
  by_cases hre : l.2.re = 0
  · have him : l.2.im ≠ 0 := fun him0 ↦ hline l hl (Complex.ext hre him0)
    rw [hre, mul_zero, sub_zero] at hzero
    have hx : x₀ = l.1.re := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right him)
    exact hx₀bad (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨l, Finset.mem_filter.mpr ⟨hl, hre⟩, hx.symm⟩))
  · have hy : y₀ = yOf l := by
      dsimp only [yOf]
      have h2 := eq_div_of_mul_eq hre
        (show (y₀ - l.1.im) * l.2.re = (x₀ - l.1.re) * l.2.im by linarith)
      linarith
    exact hy₀bad (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨l, Finset.mem_filter.mpr ⟨hl, hre⟩, hy.symm⟩))

end PlanarTransversality

/-! ### 3. Polygonal Paths, Simplification, and General-Position Realization -/

section PolygonalPaths

/-- A polygonal path in `ℂ`, represented by a list of at least two vertices. -/
structure PolygonalPath where
  /-- The ordered list of vertices of the polygonal path. -/
  pts : List ℂ
  /-- Every polygonal path has at least two vertices (at least one segment). -/
  two_le_length : 2 ≤ pts.length

namespace PolygonalPath

/-- The number of segments of a polygonal path. -/
abbrev numSegments (P : PolygonalPath) : ℕ := P.pts.length - 1

/-- Every polygonal path has at least one segment. -/
theorem numSegments_pos (P : PolygonalPath) : 0 < P.numSegments := by
  have := P.two_le_length; dsimp only [numSegments]; omega

/-- The starting vertex of a polygonal path. -/
abbrev start (P : PolygonalPath) : ℂ := P.pts[0]'(by have := P.two_le_length; omega)

/-- The ending vertex of a polygonal path. -/
abbrev finish (P : PolygonalPath) : ℂ :=
  P.pts[P.pts.length - 1]'(by have := P.two_le_length; omega)

/-- Every segment index `i : Fin P.numSegments` satisfies `i.1 + 1 < P.pts.length`. -/
theorem lt_pts_length_succ (P : PolygonalPath) (i : Fin P.numSegments) :
    i.val + 1 < P.pts.length := by
  have := i.isLt; dsimp only [numSegments] at this; omega

/-- The `i`-th closed segment of a polygonal path. -/
noncomputable def seg (P : PolygonalPath) (i : Fin P.numSegments) : Set ℂ :=
  segment ℝ (P.pts[i.val]'(Nat.lt_of_succ_lt (P.lt_pts_length_succ i)))
    (P.pts[i.val + 1]'(P.lt_pts_length_succ i))

/-- Unfolding lemma for `PolygonalPath.seg`. -/
theorem seg_def (P : PolygonalPath) (i : Fin P.numSegments) :
    P.seg i = segment ℝ (P.pts[i.val]'(Nat.lt_of_succ_lt (P.lt_pts_length_succ i)))
      (P.pts[i.val + 1]'(P.lt_pts_length_succ i)) := by rfl

/-- The geometric trace of a polygonal path: the union of its closed segments. -/
noncomputable def trace (P : PolygonalPath) : Set ℂ := ⋃ i : Fin P.numSegments, P.seg i

/-- Unfolding lemma for `PolygonalPath.trace`. -/
theorem trace_def (P : PolygonalPath) : P.trace = ⋃ i : Fin P.numSegments, P.seg i := by rfl

/-- The two-vertex polygonal path consisting of a single segment `[a, b]`. -/
abbrev ofPair (a b : ℂ) : PolygonalPath := ⟨[a, b], le_rfl⟩

@[simp] theorem start_ofPair (a b : ℂ) : (ofPair a b).start = a := rfl

@[simp] theorem finish_ofPair (a b : ℂ) : (ofPair a b).finish = b := rfl

@[simp] theorem trace_ofPair (a b : ℂ) : (ofPair a b).trace = segment ℝ a b := by
  ext z; simp only [trace_def, mem_iUnion, seg_def]
  exact ⟨by rintro ⟨⟨i, hi⟩, hz⟩; simp only [numSegments, List.length_cons, List.length_nil] at hi
            have hi0 : i = 0 := by omega
            subst hi0; exact hz,
    fun hz ↦ ⟨⟨0, by simp [numSegments]⟩, hz⟩⟩

/-- Prepending a vertex `a` to a polygonal path `P`. -/
abbrev cons (a : ℂ) (P : PolygonalPath) : PolygonalPath :=
  ⟨a :: P.pts, by have := P.two_le_length; simp; omega⟩

@[simp] theorem start_cons (a : ℂ) (P : PolygonalPath) : (P.cons a).start = a := rfl

@[simp] theorem finish_cons (a : ℂ) (P : PolygonalPath) : (P.cons a).finish = P.finish := by
  have hlen := P.two_le_length
  have hidx : P.pts.length + 1 - 1 = (P.pts.length - 1) + 1 := by omega
  simp [finish, hidx]

@[simp] theorem trace_cons (a : ℂ) (P : PolygonalPath) :
    (P.cons a).trace = segment ℝ a P.start ∪ P.trace := by
  ext z; simp only [trace_def, mem_union, mem_iUnion, seg_def]
  constructor
  · rintro ⟨⟨i, hi⟩, hz⟩
    cases i with
    | zero => exact Or.inl hz
    | succ k =>
      exact Or.inr ⟨⟨k, by simp only [numSegments, List.length_cons] at hi ⊢; omega⟩,
        by simpa using hz⟩
  · rintro (hz | ⟨⟨k, hk⟩, hz⟩)
    · exact ⟨⟨0, by simp only [numSegments, List.length_cons]; have := P.two_le_length; omega⟩, hz⟩
    · exact ⟨⟨k + 1, by simp only [numSegments, List.length_cons] at hk ⊢; omega⟩,
        by simpa using hz⟩

/-- A polygonal path is *simple* if consecutive vertices are distinct, adjacent segments meet only
at their shared vertex, and non-adjacent segments are disjoint. -/
def IsSimple (P : PolygonalPath) : Prop :=
  (∀ i : Fin P.numSegments,
    P.pts[i.val]'(Nat.lt_of_succ_lt (P.lt_pts_length_succ i)) ≠
    P.pts[i.val + 1]'(P.lt_pts_length_succ i)) ∧
  (∀ i j : Fin P.numSegments, i.val + 1 = j.val →
    P.seg i ∩ P.seg j = {P.pts[j.val]'(Nat.lt_of_succ_lt (P.lt_pts_length_succ j))}) ∧
  (∀ i j : Fin P.numSegments, i.val + 1 < j.val → Disjoint (P.seg i) (P.seg j))

/-- Unfolding lemma for `TauCeti.PolygonalPath.IsSimple`. -/
theorem isSimple_iff (P : PolygonalPath) :
    P.IsSimple ↔
      (∀ i : Fin P.numSegments,
        P.pts[i.val]'(Nat.lt_of_succ_lt (P.lt_pts_length_succ i)) ≠
        P.pts[i.val + 1]'(P.lt_pts_length_succ i)) ∧
      (∀ i j : Fin P.numSegments, i.val + 1 = j.val →
        P.seg i ∩ P.seg j = {P.pts[j.val]'(Nat.lt_of_succ_lt (P.lt_pts_length_succ j))}) ∧
      (∀ i j : Fin P.numSegments, i.val + 1 < j.val → Disjoint (P.seg i) (P.seg j)) := Iff.rfl

/-- A single nondegenerate segment is a simple polygonal path. -/
theorem isSimple_ofPair {a b : ℂ} (hab : a ≠ b) : (ofPair a b).IsSimple := by
  refine ⟨fun ⟨i, hi⟩ ↦ ?_,
    fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by dsimp only at hij; simp [numSegments] at hi hj; omega,
    fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by dsimp only at hij; simp [numSegments] at hi hj; omega⟩
  have : i = 0 := by simp [numSegments] at hi; omega
  subst this; exact hab

/-- Prepending `a` to a simple polygonal path `P` whose trace intersects `segment ℝ a P.start`
solely at `{P.start}` produces a simple polygonal path. -/
theorem IsSimple.cons {P : PolygonalPath} (hP : P.IsSimple) {a : ℂ} (ha : a ≠ P.start)
    (hmeet : segment ℝ a P.start ∩ P.trace = {P.start}) : (P.cons a).IsSimple := by
  rcases hP with ⟨hne, hadj, hdisj⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, hi⟩
    cases i with
    | zero => exact ha
    | succ k => exact hne ⟨k, by simp only [numSegments, List.length_cons] at hi ⊢; omega⟩
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    dsimp only at hij
    cases i with
    | zero =>
      have hj1 : j = 1 := by omega
      subst hj1
      refine Subset.antisymm ?_ (by
        rintro z hz; rw [mem_singleton_iff.mp hz]
        exact ⟨right_mem_segment ℝ a P.start, left_mem_segment ℝ _ _⟩)
      intro z ⟨hz0, hz1⟩
      exact hmeet ▸ ⟨hz0, by rw [trace_def]; exact mem_iUnion.mpr ⟨⟨0, P.numSegments_pos⟩, hz1⟩⟩
    | succ k =>
      cases j with
      | zero => omega
      | succ m =>
        exact hadj ⟨k, by simp only [numSegments, List.length_cons] at hi ⊢; omega⟩
          ⟨m, by simp only [numSegments, List.length_cons] at hj ⊢; omega⟩ (by dsimp only; omega)
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    dsimp only at hij
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ m =>
        have hmpos : 0 < m := by omega
        have hm : m < P.numSegments := by simp only [numSegments, List.length_cons] at hj ⊢; omega
        refine disjoint_left.mpr fun z hz0 hzm ↦ ?_
        have hzstart : z = P.start := mem_singleton_iff.mp (hmeet ▸ ⟨hz0, by
          rw [trace_def]; exact mem_iUnion.mpr ⟨⟨m, hm⟩, hzm⟩⟩)
        subst hzstart
        have hseg0 : P.start ∈ P.seg ⟨0, P.numSegments_pos⟩ := left_mem_segment ℝ _ _
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hmpos) with h1 | hlt
        · have hmem := hadj ⟨0, P.numSegments_pos⟩ ⟨m, hm⟩ h1
          have h1' : P.start = P.pts[m]'(Nat.lt_of_succ_lt (P.lt_pts_length_succ ⟨m, hm⟩)) :=
            mem_singleton_iff.mp (hmem ▸ ⟨hseg0, hzm⟩)
          have hm1 : m = 1 := h1.symm; subst hm1; exact hne ⟨0, P.numSegments_pos⟩ h1'
        · exact disjoint_left.mp (hdisj ⟨0, P.numSegments_pos⟩ ⟨m, hm⟩ hlt) hseg0 hzm
    | succ k =>
      cases j with
      | zero => omega
      | succ m =>
        exact hdisj ⟨k, by simp only [numSegments, List.length_cons] at hi ⊢; omega⟩
          ⟨m, by simp only [numSegments, List.length_cons] at hj ⊢; omega⟩ (by dsimp only; omega)

/-- The trace of any polygonal path is compact. -/
theorem isCompact_trace (P : PolygonalPath) : IsCompact P.trace := by
  rw [trace_def]; exact isCompact_iUnion fun i ↦ isCompact_segment_complex _ _

/-- The trace of a polygonal path contains its starting vertex. -/
theorem start_mem_trace (P : PolygonalPath) : P.start ∈ P.trace :=
  mem_iUnion.mpr ⟨⟨0, P.numSegments_pos⟩, left_mem_segment ℝ _ _⟩

/-- The trace of a polygonal path contains its finish vertex. -/
theorem finish_mem_trace (P : PolygonalPath) : P.finish ∈ P.trace := by
  rw [trace_def]
  refine mem_iUnion.mpr ⟨⟨P.numSegments - 1, Nat.sub_lt P.numSegments_pos zero_lt_one⟩, ?_⟩
  rw [seg_def]; have hlen := P.two_le_length
  have hidx : P.pts.length - 1 - 1 + 1 = P.pts.length - 1 := by omega
  simpa [hidx] using right_mem_segment ℝ
    (P.pts[P.pts.length - 1 - 1]'(by omega)) (P.pts[P.pts.length - 1 - 1 + 1]'(by omega))

private noncomputable def listToPath :
    (l : List ℂ) → (hl : 2 ≤ l.length) →
      Path (l[0]'(by omega)) (l[l.length - 1]'(by omega))
  | [a, b], _ => complexSegmentPath a b
  | a :: b :: c :: rest, _ =>
    ((complexSegmentPath a b).trans (listToPath (b :: c :: rest) (by simp))).cast rfl (by simp)

private theorem range_listToPath :
    ∀ (l : List ℂ) (hl : 2 ≤ l.length),
      range (listToPath l hl) = (PolygonalPath.mk l hl).trace
  | [a, b], _ => by
    change range (complexSegmentPath a b) = (ofPair a b).trace; rw [range_segmentPath, trace_ofPair]
  | a :: b :: c :: rest, hl => by
    have hcons : PolygonalPath.mk (a :: b :: c :: rest) hl =
        (PolygonalPath.mk (b :: c :: rest) (by simp)).cons a := rfl
    rw [hcons, trace_cons]
    change range ((complexSegmentPath a b).trans (listToPath (b :: c :: rest) (by simp))) = _
    rw [Path.trans_range, range_segmentPath, range_listToPath]; rfl

private theorem injective_listToPath :
    ∀ (l : List ℂ) (hl : 2 ≤ l.length),
      (PolygonalPath.mk l hl).IsSimple → Injective (listToPath l hl)
  | [a, b], _, hsimp => injective_segmentPath (hsimp.1 ⟨0, by simp [numSegments]⟩)
  | a :: b :: c :: rest, hl, hsimp => by
    let Ptail : PolygonalPath := ⟨b :: c :: rest, by simp⟩
    have htail_simp : Ptail.IsSimple :=
      ⟨fun ⟨i, hi⟩ ↦ hsimp.1 ⟨i + 1, by simp [Ptail, numSegments] at hi ⊢; omega⟩,
        fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by
          dsimp only at hij
          exact hsimp.2.1 ⟨i + 1, by simp [Ptail, numSegments] at hi ⊢; omega⟩
            ⟨j + 1, by simp [Ptail, numSegments] at hj ⊢; omega⟩ (by dsimp only; omega),
        fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by
          dsimp only at hij
          exact hsimp.2.2 ⟨i + 1, by simp [Ptail, numSegments] at hi ⊢; omega⟩
            ⟨j + 1, by simp [Ptail, numSegments] at hj ⊢; omega⟩ (by dsimp only; omega)⟩
    have hmeet : range (complexSegmentPath a b) ∩ range (listToPath (b :: c :: rest) (by simp)) =
      {b} := by
      rw [range_segmentPath, range_listToPath]
      refine Subset.antisymm ?_ (by
        rintro z hz; rw [mem_singleton_iff.mp hz]
        exact ⟨right_mem_segment ℝ a b, Ptail.start_mem_trace⟩)
      rintro z ⟨hz0, hzt⟩; rw [trace_def, mem_iUnion] at hzt; rcases hzt with ⟨⟨k, hk⟩, hzk⟩
      cases k with
      | zero =>
        exact hsimp.2.1 ⟨0, by simp [numSegments]⟩ ⟨1, by simp [numSegments]⟩ rfl ▸ ⟨hz0, hzk⟩
      | succ m =>
        exact (disjoint_left.mp
          (hsimp.2.2 ⟨0, by simp [numSegments]⟩
            ⟨m + 2, by simp [numSegments] at hk ⊢; omega⟩ (by dsimp only; omega))
          hz0 hzk).elim
    exact injective_path_trans_of_inter_singleton
      (injective_segmentPath (hsimp.1 ⟨0, by simp [numSegments]⟩))
      (injective_listToPath (b :: c :: rest) (by simp) htail_simp) hmeet

/-- The continuous path `Path P.start P.finish` associated to a polygonal path `P`. -/
noncomputable def toPath (P : PolygonalPath) : Path P.start P.finish :=
  listToPath P.pts P.two_le_length

/-- The range of `P.toPath` equals `P.trace`. -/
@[simp]
theorem range_toPath (P : PolygonalPath) : range P.toPath = P.trace :=
  range_listToPath P.pts P.two_le_length

/-- A simple polygonal path has an injective continuous parametrization `P.toPath`. -/
theorem IsSimple.injective_toPath {P : PolygonalPath} (hP : P.IsSimple) : Injective P.toPath :=
  injective_listToPath P.pts P.two_le_length hP

private def snoc (P : PolygonalPath) (c : ℂ) : PolygonalPath :=
  ⟨P.pts ++ [c], by have := P.two_le_length; simp; omega⟩

private theorem start_snoc (P : PolygonalPath) (c : ℂ) : (P.snoc c).start = P.start :=
  List.getElem_append_left (by have := P.two_le_length; omega)

private theorem finish_snoc (P : PolygonalPath) (c : ℂ) : (P.snoc c).finish = c := by
  simp [snoc, finish]

private theorem trace_snoc (P : PolygonalPath) (c : ℂ) :
    (P.snoc c).trace = P.trace ∪ segment ℝ P.finish c := by
  ext z; simp only [trace_def, mem_union, mem_iUnion, seg_def, snoc]; have hlen := P.two_le_length
  have h1 : (P.pts ++ [c])[P.pts.length - 1]'(by simp) =
      P.pts[P.pts.length - 1]'(by omega) := List.getElem_append_left (by omega)
  have h2 : (P.pts ++ [c])[P.pts.length - 1 + 1]'(by simp; omega) = c := by
    have : P.pts.length - 1 + 1 = P.pts.length := by omega
    simp [this]
  constructor
  · rintro ⟨⟨i, hi⟩, hz⟩
    simp only [numSegments, List.length_append, List.length_singleton] at hi
    by_cases hlt : i < P.pts.length - 1
    · refine Or.inl ⟨⟨i, hlt⟩, ?_⟩
      simpa [List.getElem_append_left (by omega : i < P.pts.length),
        List.getElem_append_left (by omega : i + 1 < P.pts.length)] using hz
    · have hi' : i = P.pts.length - 1 := by omega
      subst hi'; exact Or.inr (by simpa [finish, h1, h2] using hz)
  · rintro (⟨⟨i, hi⟩, hz⟩ | hz)
    · have hi' : i < P.pts.length - 1 := hi
      refine ⟨⟨i, by simp only [numSegments, List.length_append, List.length_singleton]; omega⟩, ?_⟩
      simpa [List.getElem_append_left (by omega : i < P.pts.length),
        List.getElem_append_left (by omega : i + 1 < P.pts.length)] using hz
    · refine ⟨⟨P.pts.length - 1, by simp [numSegments]; omega⟩, by simpa [finish, h1, h2] using hz⟩

private def dropFrom (P : PolygonalPath) (k : Fin P.numSegments) (p : ℂ) : PolygonalPath :=
  ⟨p :: P.pts.drop (k.val + 1), by have := P.lt_pts_length_succ k; simp; omega⟩

private theorem start_dropFrom (P : PolygonalPath) (k : Fin P.numSegments) (p : ℂ) :
    (P.dropFrom k p).start = p := rfl

private theorem finish_dropFrom (P : PolygonalPath) (k : Fin P.numSegments) (p : ℂ) :
    (P.dropFrom k p).finish = P.finish := by
  have hk := P.lt_pts_length_succ k
  simp only [finish, dropFrom, List.length_cons, List.length_drop]
  have h1 : P.pts.length - (k.val + 1) + 1 - 1 = (P.pts.length - (k.val + 1) - 1) + 1 := by omega
  simp only [h1, List.getElem_cons_succ, List.getElem_drop]
  congr 1; omega

/-- Every polygonal path between distinct points `a ≠ b` contains a simple polygonal subpath
joining `a` to `b` whose trace is contained in the original trace. -/
theorem exists_simple_subset (P : PolygonalPath) (hab : P.start ≠ P.finish) :
    ∃ Q : PolygonalPath, Q.IsSimple ∧ Q.start = P.start ∧ Q.finish = P.finish ∧
      Q.trace ⊆ P.trace := by
  classical
  suffices ∀ n : ℕ, ∀ (P : PolygonalPath), P.pts.length = n → P.start ≠ P.finish →
      ∃ Q : PolygonalPath, Q.IsSimple ∧ Q.start = P.start ∧ Q.finish = P.finish ∧
        Q.trace ⊆ P.trace from this P.pts.length P rfl hab
  intro n
  induction n with
  | zero => intro P hlen; have := P.two_le_length; omega
  | succ m ih =>
    intro P hlen hne
    rcases P with ⟨pts, hpts⟩
    match pts with
    | [] | [_] => simp at hpts
    | [a, b] => exact ⟨ofPair a b, isSimple_ofPair hne, rfl, rfl, Subset.rfl⟩
    | a :: v₁ :: c :: rest =>
      let Ptail : PolygonalPath := ⟨v₁ :: c :: rest, by simp⟩
      have hP_eq : PolygonalPath.mk (a :: v₁ :: c :: rest) hpts = Ptail.cons a := rfl
      have htail_len : Ptail.pts.length = m := by simp [Ptail] at hlen ⊢; omega
      have hPfinish : (Ptail.cons a).finish = Ptail.finish := finish_cons a Ptail
      have hne' : a ≠ Ptail.finish := by simpa [hP_eq, hPfinish] using hne
      by_cases hav₁ : a = v₁
      · subst hav₁
        obtain ⟨Q, hQs, hQ0, hQ1, hQtr⟩ := ih Ptail htail_len hne'
        refine ⟨Q, hQs, hQ0, hQ1.trans hPfinish.symm, ?_⟩
        rw [hP_eq, trace_cons]; exact hQtr.trans subset_union_right
      · by_cases hv₁b : v₁ = Ptail.finish
        · refine ⟨ofPair a Ptail.finish, isSimple_ofPair hne', rfl, hPfinish.symm, ?_⟩
          rw [hP_eq, trace_cons, trace_ofPair, ← hv₁b]; exact subset_union_left
        · obtain ⟨Q', hQ's, hQ'0, hQ'1, hQ'tr⟩ := ih Ptail htail_len hv₁b
          let S₀ : Set ℂ := segment ℝ a v₁
          by_cases hbS₀ : Ptail.finish ∈ S₀
          · refine ⟨ofPair a Ptail.finish, isSimple_ofPair hne', rfl, hPfinish.symm, ?_⟩
            rw [hP_eq, trace_cons, trace_ofPair]
            exact ((convex_segment a v₁).segment_subset (left_mem_segment ℝ a v₁) hbS₀).trans
              subset_union_left
          · let hit : Finset (Fin Q'.numSegments) :=
              Finset.univ.filter fun k ↦ (Q'.seg k ∩ S₀).Nonempty
            have hhit_ne : hit.Nonempty := by
              refine ⟨⟨0, Q'.numSegments_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              refine ⟨v₁, ?_, right_mem_segment ℝ a v₁⟩
              rw [seg_def, show Q'.pts[0]'(Nat.lt_of_succ_lt
                (Q'.lt_pts_length_succ ⟨0, Q'.numSegments_pos⟩)) = v₁ from hQ'0]
              exact left_mem_segment ℝ _ _
            let k : Fin Q'.numSegments := hit.max' hhit_ne
            have hk_mem : (Q'.seg k ∩ S₀).Nonempty :=
              (Finset.mem_filter.mp (Finset.max'_mem hit hhit_ne)).2
            have hk_max : ∀ j : Fin Q'.numSegments, k.val < j.val → Disjoint (Q'.seg j) S₀ := by
              intro j hkj; rw [Set.disjoint_iff_inter_eq_empty]; by_contra hne_inter
              have hj_hit : j ∈ hit :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_empty_iff_nonempty.mp hne_inter⟩
              exact absurd hkj (not_lt.mpr (Finset.le_max' hit j hj_hit))
            let w_k : ℂ := Q'.pts[k.val]'(Nat.lt_of_succ_lt (Q'.lt_pts_length_succ k))
            let w_k1 : ℂ := Q'.pts[k.val + 1]'(Q'.lt_pts_length_succ k)
            let Tk : Set I := {t : I | complexSegmentPath w_k w_k1 t ∈ S₀}
            have hTk_ne : Tk.Nonempty := by
              rcases hk_mem with ⟨z, hzseg, hzS₀⟩
              rw [seg_def, ← range_segmentPath] at hzseg
              rcases hzseg with ⟨t, rfl⟩; exact ⟨t, hzS₀⟩
            have hTk_cpt : IsCompact Tk :=
              ((isCompact_segment_complex a v₁).isClosed.preimage
                (complexSegmentPath w_k w_k1).continuous).isCompact
            obtain ⟨t_max, ht_max, hmax⟩ :=
              hTk_cpt.exists_isMaxOn hTk_ne continuous_subtypeVal.continuousOn
            let p : ℂ := complexSegmentPath w_k w_k1 t_max
            have hpS₀ : p ∈ S₀ := ht_max
            have ht_lt_one : (t_max : ℝ) < 1 := by
              refine lt_of_le_of_ne t_max.property.2 fun ht1 ↦ ?_
              have hp_eq : p = w_k1 := by have ht1' : t_max = 1 := Subtype.ext ht1; simp [p, ht1']
              by_cases hlast : k.val + 1 < Q'.numSegments
              · have hmem : w_k1 ∈ Q'.seg ⟨k.val + 1, hlast⟩ := left_mem_segment ℝ _ _
                exact disjoint_left.mp (hk_max ⟨k.val + 1, hlast⟩ (Nat.lt_succ_self k.val))
                  hmem (hp_eq ▸ hpS₀)
              · have hk_end : k.val + 1 = Q'.pts.length - 1 := by
                  have := k.isLt; dsimp only [numSegments] at this hlast; omega
                have hfin : w_k1 = Q'.finish := by simp [w_k1, finish, hk_end]
                exact hbS₀ (hQ'1 ▸ hfin ▸ hp_eq ▸ hpS₀)
            let Qtail : PolygonalPath := Q'.dropFrom k p
            have hQtail_num : Qtail.numSegments = Q'.pts.length - (k.val + 1) := by
              simp [Qtail, dropFrom, numSegments]
            have hQtail_seg0 : Qtail.seg ⟨0, Qtail.numSegments_pos⟩ = segment ℝ p w_k1 := by
              have := Q'.lt_pts_length_succ k; simp [seg_def, Qtail, dropFrom, w_k1]
            have hQtail_seg_succ (r : ℕ) (hr : r + 1 < Qtail.numSegments) :
                Qtail.seg ⟨r + 1, hr⟩ =
                  Q'.seg ⟨k.val + 1 + r, by
                    have := Q'.lt_pts_length_succ k
                    rw [hQtail_num] at hr; dsimp only [numSegments]; omega⟩ := by
              have := Q'.lt_pts_length_succ k; rw [hQtail_num] at hr
              simp only [seg_def, Qtail, dropFrom, List.getElem_cons_succ, List.getElem_drop]
              congr 2
            have hseg0_sub : segment ℝ p w_k1 ⊆ Q'.seg k :=
              (convex_segment w_k w_k1).segment_subset
                (range_segmentPath w_k w_k1 ▸ mem_range_self t_max) (right_mem_segment ℝ w_k w_k1)
            have hQtail_tr_sub : Qtail.trace ⊆ Q'.trace := by
              rintro z hz; rw [trace_def, mem_iUnion] at hz
              rcases hz with ⟨⟨i, hi⟩, hzi⟩; rw [trace_def, mem_iUnion]
              cases i with
              | zero => exact ⟨k, hseg0_sub (hQtail_seg0 ▸ hzi)⟩
              | succ r =>
                have hk2 := Q'.lt_pts_length_succ k
                refine ⟨⟨k.val + 1 + r, by
                  rw [hQtail_num] at hi; dsimp only [numSegments]; omega⟩, ?_⟩
                rwa [hQtail_seg_succ r hi] at hzi
            have hp_ne_wk1 : p ≠ w_k1 := fun heq ↦
              ht_lt_one.ne (congrArg Subtype.val
                (injective_segmentPath (hQ's.1 k)
                  (heq.trans (complexSegmentPath w_k w_k1).target.symm)))
            have hQtail_simp : Qtail.IsSimple := by
              have hk2 := Q'.lt_pts_length_succ k
              refine ⟨?_, ?_, ?_⟩
              · rintro ⟨i, hi⟩
                cases i with
                | zero => simpa [Qtail, dropFrom, w_k1] using hp_ne_wk1
                | succ r =>
                  rw [hQtail_num] at hi
                  simpa [Qtail, dropFrom, Nat.add_assoc] using
                    hQ's.1 ⟨k.val + 1 + r, by dsimp only [numSegments]; omega⟩
              · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
                dsimp only at hij
                cases i with
                | zero =>
                  have hj1 : j = 1 := by omega
                  subst hj1; rw [hQtail_seg0, hQtail_seg_succ 0 hj]; rw [hQtail_num] at hj
                  refine Subset.antisymm ?_ (by
                    rintro z hz; rw [mem_singleton_iff.mp hz]
                    refine ⟨?_, ?_⟩
                    · simp only [Qtail, dropFrom, List.getElem_cons_succ, List.getElem_drop]
                      exact right_mem_segment ℝ p w_k1
                    · rw [seg_def]
                      simp only [Qtail, dropFrom, List.getElem_cons_succ, List.getElem_drop]
                      exact left_mem_segment ℝ _ _)
                  intro z ⟨hz0, hz1⟩
                  have hmem := hQ's.2.1 k ⟨k.val + 1 + 0, by dsimp only [numSegments]; omega⟩ rfl
                  have hzk :
                      z ∈ Q'.seg k ∩ Q'.seg ⟨k.val + 1 + 0, by dsimp only [numSegments]; omega⟩ :=
                    ⟨hseg0_sub hz0, hz1⟩
                  rw [hmem] at hzk; simpa [Qtail, dropFrom] using hzk
                | succ r =>
                  cases j with
                  | zero => omega
                  | succ s =>
                    rw [hQtail_seg_succ r hi, hQtail_seg_succ s hj]; rw [hQtail_num] at hi hj
                    simpa [Qtail, dropFrom, Nat.add_assoc] using
                      hQ's.2.1 ⟨k.val + 1 + r, by dsimp only [numSegments]; omega⟩
                        ⟨k.val + 1 + s, by dsimp only [numSegments]; omega⟩ (by dsimp only; omega)
              · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
                dsimp only at hij
                cases i with
                | zero =>
                  cases j with
                  | zero => omega
                  | succ s =>
                    rw [hQtail_seg0, hQtail_seg_succ s hj]; rw [hQtail_num] at hj
                    exact (hQ's.2.2 k ⟨k.val + 1 + s, by dsimp only [numSegments]; omega⟩
                      (by dsimp only; omega)).mono_left hseg0_sub
                | succ r =>
                  cases j with
                  | zero => omega
                  | succ s =>
                    rw [hQtail_seg_succ r hi, hQtail_seg_succ s hj]; rw [hQtail_num] at hi hj
                    exact hQ's.2.2 ⟨k.val + 1 + r, by dsimp only [numSegments]; omega⟩
                      ⟨k.val + 1 + s, by dsimp only [numSegments]; omega⟩ (by dsimp only; omega)
            have hQtail_meet : S₀ ∩ Qtail.trace = {p} := by
              refine Subset.antisymm ?_ (by
                rintro z hz; rw [mem_singleton_iff.mp hz]; exact ⟨hpS₀, Qtail.start_mem_trace⟩)
              rintro z ⟨hzS₀, hzt⟩; rw [trace_def, mem_iUnion] at hzt
              rcases hzt with ⟨⟨i, hi⟩, hzi⟩
              cases i with
              | zero =>
                rw [hQtail_seg0, segment_eq_image] at hzi; rcases hzi with ⟨u, hu, rfl⟩
                let sVal : ℝ := (1 - u) * (t_max : ℝ) + u
                have hsI : sVal ∈ I :=
                  ⟨by nlinarith [hu.1, hu.2, t_max.property.1], by nlinarith [hu.1, hu.2,
                    t_max.property.2]⟩
                have hseg_eq : (1 - u) • p + u • w_k1 =
                  complexSegmentPath w_k w_k1 ⟨sVal, hsI⟩ := by
                  simp only [p, complexSegmentPath_apply, sVal, Complex.real_smul]; push_cast; ring
                have hs_le : sVal ≤ (t_max : ℝ) := hmax (by
                  change complexSegmentPath w_k w_k1 ⟨sVal, hsI⟩ ∈ S₀; rwa [← hseg_eq])
                have hu0 : u = 0 := by nlinarith [hu.1, ht_lt_one]
                simp [hu0]
              | succ r =>
                rw [hQtail_seg_succ r hi] at hzi
                have hk2 := Q'.lt_pts_length_succ k; rw [hQtail_num] at hi
                exact (disjoint_left.mp
                  (hk_max ⟨k.val + 1 +
                    r, by dsimp only [numSegments]; omega⟩ (by dsimp only; omega))
                  hzi hzS₀).elim
            by_cases hpa : p = a
            · refine ⟨Qtail, hQtail_simp, hpa,
                (finish_dropFrom Q' k p).trans (hQ'1.trans hPfinish.symm), ?_⟩
              rw [hP_eq, trace_cons]; exact (hQtail_tr_sub.trans hQ'tr).trans subset_union_right
            · have hap_sub : segment ℝ a p ⊆ S₀ :=
                (convex_segment a v₁).segment_subset (left_mem_segment ℝ a v₁) hpS₀
              have hmeet_ap : segment ℝ a Qtail.start ∩ Qtail.trace = {Qtail.start} := by
                rw [start_dropFrom]
                exact Subset.antisymm ((inter_subset_inter_left _ hap_sub).trans hQtail_meet.subset)
                  (by rintro z hz; rw [mem_singleton_iff.mp hz]
                      exact ⟨right_mem_segment ℝ a p, Qtail.start_mem_trace⟩)
              refine ⟨Qtail.cons a, hQtail_simp.cons (Ne.symm hpa) hmeet_ap, rfl,
                (finish_cons a Qtail).trans ((finish_dropFrom Q' k p).trans
                  (hQ'1.trans hPfinish.symm)), ?_⟩
              rw [hP_eq, trace_cons, trace_cons, start_dropFrom]
              exact union_subset_union hap_sub (hQtail_tr_sub.trans hQ'tr)

/-- Every open connected subset `U ⊆ ℂ` joins any two distinct points `a, b ∈ U` by a simple
polygonal path with trace contained in `U`. -/
theorem exists_simple_polygonalPath_in_open_connected {U : Set ℂ} (hU : IsOpen U)
    (hUconn : IsConnected U) {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) :
    ∃ P : PolygonalPath, P.IsSimple ∧ P.start = a ∧ P.finish = b ∧ P.trace ⊆ U := by
  let V : Set ℂ :=
    {z ∈ U | z = a ∨ ∃ P : PolygonalPath, P.start = a ∧ P.finish = z ∧ P.trace ⊆ U}
  have hV_open : IsOpen V := Metric.isOpen_iff.mpr fun z hz ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz.1
    refine ⟨r, hr, fun w hw ↦ ⟨hball hw, ?_⟩⟩
    have hseg : segment ℝ z w ⊆ U :=
      ((convex_ball z r).segment_subset (mem_ball_self hr) hw).trans hball
    rcases hz.2 with rfl | ⟨P, hP0, hP1, hPtr⟩
    · exact Or.inr ⟨ofPair z w, rfl, rfl, by rwa [trace_ofPair]⟩
    · exact Or.inr ⟨P.snoc w, P.start_snoc w ▸ hP0, P.finish_snoc w, by
        rw [P.trace_snoc, hP1]; exact union_subset hPtr hseg⟩
  have hVc_open : IsOpen (U \ V) := Metric.isOpen_iff.mpr fun z ⟨hzU, hzV⟩ ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hzU
    refine ⟨r, hr, fun w hw ↦ ⟨hball hw, fun hwV ↦ hzV ⟨hzU, ?_⟩⟩⟩
    have hseg : segment ℝ w z ⊆ U :=
      ((convex_ball z r).segment_subset hw (mem_ball_self hr)).trans hball
    rcases hwV.2 with rfl | ⟨P, hP0, hP1, hPtr⟩
    · exact Or.inr ⟨ofPair w z, rfl, rfl, by rwa [trace_ofPair]⟩
    · exact Or.inr ⟨P.snoc z, P.start_snoc z ▸ hP0, P.finish_snoc z, by
        rw [P.trace_snoc, hP1]; exact union_subset hPtr hseg⟩
  have hUsubV : U ⊆ V := by
    classical
    exact (hUconn.isPreconnected.subset_or_subset hV_open hVc_open disjoint_sdiff_self_right
      fun z hz ↦ if hzV : z ∈ V then Or.inl hzV else Or.inr ⟨hz, hzV⟩).resolve_right
      fun h2 ↦ (h2 ha).2 ⟨ha, Or.inl rfl⟩
  rcases (hUsubV hb).2 with hba | ⟨P₀, hP₀0, hP₀1, hP₀tr⟩
  · exact (hab hba.symm).elim
  · obtain ⟨Q, hQs, hQ0, hQ1, hQtr⟩ := P₀.exists_simple_subset (by rwa [hP₀0, hP₀1])
    exact ⟨Q, hQs, hQ0.trans hP₀0, hQ1.trans hP₀1, hQtr.trans hP₀tr⟩

private theorem exists_simple_three_le_length {P : PolygonalPath} (hP : P.IsSimple) :
    ∃ Q : PolygonalPath, Q.IsSimple ∧ 3 ≤ Q.pts.length ∧ Q.start = P.start ∧
      Q.finish = P.finish ∧ Q.trace = P.trace := by
  by_cases h3 : 3 ≤ P.pts.length
  · exact ⟨P, hP, h3, rfl, rfl, rfl⟩
  · rcases P with ⟨pts, hpts⟩
    match pts with
    | [] | [_] => simp at hpts
    | [a, b] =>
      have hab : a ≠ b := hP.1 ⟨0, by simp [numSegments]⟩
      let m : ℂ := (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • b
      have ham : a ≠ m := fun h ↦ hab <|
        (sub_eq_zero.mp ((smul_eq_zero.mp (show (2⁻¹ : ℝ) • (b - a) = 0 by
          calc (2⁻¹ : ℝ) • (b - a) = m - a := by simp only [m, Complex.real_smul]; push_cast; ring
            _ = 0 := sub_eq_zero.mpr h.symm)).resolve_left (by norm_num))).symm
      have hmb : m ≠ b := fun h ↦ hab <|
        (sub_eq_zero.mp ((smul_eq_zero.mp (show (2⁻¹ : ℝ) • (b - a) = 0 by
          calc (2⁻¹ : ℝ) • (b - a) = b - m := by simp only [m, Complex.real_smul]; push_cast; ring
            _ = 0 := sub_eq_zero.mpr h.symm)).resolve_left (by norm_num))).symm
      have hm_seg : m ∈ segment ℝ a b := ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
      have hmeet : segment ℝ a m ∩ segment ℝ m b = {m} := by
        refine Subset.antisymm ?_ (by rintro z hz; rw [mem_singleton_iff.mp hz]
                                      exact ⟨right_mem_segment ℝ a m, left_mem_segment ℝ m b⟩)
        rintro z ⟨hz1, hz2⟩; rw [segment_eq_image] at hz1 hz2
        rcases hz1 with ⟨s, hs, rfl⟩; rcases hz2 with ⟨t, ht, hst⟩
        have hdiff : ((1 - s + t) * (2⁻¹ : ℝ)) • (b - a) = 0 := by
          calc ((1 - s + t) * (2⁻¹ : ℝ)) • (b - a)
              = ((1 - t) • m + t • b) - ((1 - s) • a + s • m) := by
                simp only [m, Complex.real_smul]; push_cast; ring
            _ = 0 := sub_eq_zero.mpr hst
        have hst0 : 1 - s + t = 0 := by
          have := (smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hab.symm); linarith
        simp [show s = 1 by linarith [hs.2, ht.1]]
      let Q : PolygonalPath := (ofPair m b).cons a
      refine ⟨Q, (isSimple_ofPair hmb).cons ham (by simpa [trace_ofPair] using hmeet),
        by simp [Q], rfl, rfl, ?_⟩
      rw [trace_cons, trace_ofPair, start_ofPair, trace_ofPair]
      refine Subset.antisymm (union_subset
        ((convex_segment a b).segment_subset (left_mem_segment ℝ a b) hm_seg)
        ((convex_segment a b).segment_subset hm_seg (right_mem_segment ℝ a b))) ?_
      rintro z hz; rw [segment_eq_image] at hz; rcases hz with ⟨t, ht, rfl⟩
      by_cases ht2 : t ≤ 2⁻¹
      · refine Or.inl (segment_eq_image ℝ a m ▸ ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, ?_⟩)
        simp only [m, Complex.real_smul]; push_cast; ring
      · refine Or.inr (segment_eq_image ℝ m b ▸ ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩)
        simp only [m, Complex.real_smul]; push_cast; ring
    | _ :: _ :: _ :: _ => simp at h3

/-- **General-position transverse simple polygonal arcs in open connected planar domains.**
Given an open connected subset `U ⊆ ℂ`, distinct `a, b ∈ U`, a finite set of forbidden points `F`
not containing `a` or `b`, and a finite set of line segments `L` none of which contains `a` or `b`,
there exists a simple polygonal path `P` from `a` to `b` in `U` avoiding `F`, avoiding all
endpoints of `L`, whose segments are all non-parallel to every nondegenerate segment of `L`, and
whose trace meets every segment of `L` in a finite set of interior points. -/
theorem exists_simple_polygonalPath_transverse {U : Set ℂ} (hU : IsOpen U) (hUconn : IsConnected U)
    {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b)
    (F : Finset ℂ) (haF : a ∉ F) (hbF : b ∉ F)
    (L : Finset (ℂ × ℂ)) (haL : ∀ s ∈ L, a ∉ segment ℝ s.1 s.2)
    (hbL : ∀ s ∈ L, b ∉ segment ℝ s.1 s.2) :
    ∃ P : PolygonalPath,
      P.IsSimple ∧ P.start = a ∧ P.finish = b ∧ P.trace ⊆ U ∧
      (∀ p ∈ F, p ∉ P.trace) ∧
      (∀ s ∈ L, s.1 ∉ P.trace ∧ s.2 ∉ P.trace) ∧
      (∀ s ∈ L, s.1 ≠ s.2 → ∀ i : Fin P.numSegments,
        cross2
          (P.pts[i.val + 1]'(P.lt_pts_length_succ i) -
           P.pts[i.val]'(Nat.lt_of_succ_lt (P.lt_pts_length_succ i)))
          (s.2 - s.1) ≠ 0) ∧
      (∀ s ∈ L, (P.trace ∩ segment ℝ s.1 s.2).Finite) ∧
      (∀ s ∈ L, P.trace ∩ segment ℝ s.1 s.2 ⊆ openSegment ℝ s.1 s.2) := by
  classical
  obtain ⟨P₀, hP₀s, hP₀0, hP₀1, hP₀tr⟩ :=
    exists_simple_polygonalPath_in_open_connected hU hUconn ha hb hab
  obtain ⟨P, hPs, hP3, hP0, hP1, hPtr_eq⟩ := exists_simple_three_le_length hP₀s
  have hP0' : P.start = a := hP0.trans hP₀0
  have hP1' : P.finish = b := hP1.trans hP₀1
  have hPtr : P.trace ⊆ U := hPtr_eq ▸ hP₀tr
  obtain ⟨δU, hδU_pos, hδU_sub⟩ := P.isCompact_trace.exists_thickening_subset_open hU hPtr
  let nonAdjPairs : Finset (Fin P.numSegments × Fin P.numSegments) :=
    Finset.univ.filter fun ij ↦ ij.1.val + 1 < ij.2.val
  have hpair_gap : ∀ ij ∈ nonAdjPairs,
      ∃ r > (0 : ℝ), ∀ x ∈ P.seg ij.1, ∀ y ∈ P.seg ij.2, 2 * r ≤ dist x y := by
    intro ij hij
    have hdisj : Disjoint (P.seg ij.1) (P.seg ij.2) :=
      hPs.2.2 ij.1 ij.2 (Finset.mem_filter.mp hij).2
    have hne1 : (P.seg ij.1).Nonempty := ⟨_, by rw [seg_def]; exact left_mem_segment ℝ _ _⟩
    have hne2 : (P.seg ij.2).Nonempty := ⟨_, by rw [seg_def]; exact left_mem_segment ℝ _ _⟩
    obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ :=
      ((isCompact_segment_complex _ _ : IsCompact (P.seg ij.1)).prod
        (isCompact_segment_complex _ _ : IsCompact (P.seg ij.2))).exists_isMinOn
        (hne1.prod hne2) continuous_dist.continuousOn
    have hpos : 0 < dist x₀ y₀ :=
      dist_pos.mpr fun heq ↦ disjoint_left.mp hdisj hx₀ (heq ▸ hy₀)
    exact ⟨dist x₀ y₀ / 2, half_pos hpos, fun x hx y hy ↦ by
      have : dist x₀ y₀ ≤ dist x y :=
        hmin (show (x, y) ∈ _ from ⟨P.seg_def ij.1 ▸ hx, P.seg_def ij.2 ▸ hy⟩)
      linarith⟩
  choose gap hgap_pos hgap_le using hpair_gap
  let radii : Finset ℝ := insert δU (nonAdjPairs.attach.image fun p ↦ gap p.val p.property)
  have hradii_ne : radii.Nonempty := Finset.insert_nonempty _ _
  let ε : ℝ := radii.min' hradii_ne
  have hε_pos : 0 < ε := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hδU_pos
    · rcases Finset.mem_image.mp hr' with ⟨⟨ij, hij⟩, -, rfl⟩; exact hgap_pos ij hij
  have hε_le_U : ε ≤ δU := Finset.min'_le radii δU (Finset.mem_insert_self _ _)
  have hε_le_gap : ∀ ij (hij : ij ∈ nonAdjPairs), ε ≤ gap ij hij := fun ij hij ↦
    Finset.min'_le radii (gap ij hij) (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨⟨ij, hij⟩, Finset.mem_attach _ _, rfl⟩))
  let badPts : Finset ℂ := (F ∪ L.image Prod.fst) ∪ L.image Prod.snd
  let nonDegL : Finset (ℂ × ℂ) := L.filter fun s ↦ s.1 ≠ s.2
  have ha_bad : a ∉ badPts := by
    simp only [badPts, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨⟨haF, fun s hs h1 ↦ haL s hs (h1 ▸ left_mem_segment ℝ s.1 s.2)⟩,
      fun s hs h2 ↦ haL s hs (h2 ▸ right_mem_segment ℝ s.1 s.2)⟩
  have hb_bad : b ∉ badPts := by
    simp only [badPts, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨⟨hbF, fun s hs h1 ↦ hbL s hs (h1 ▸ left_mem_segment ℝ s.1 s.2)⟩,
      fun s hs h2 ↦ hbL s hs (h2 ▸ right_mem_segment ℝ s.1 s.2)⟩
  let baseLines (u : ℂ) : Finset (ℂ × ℂ) :=
    ((badPts.image fun p ↦ (p, (1 : ℂ))) ∪
      insert (b, (1 : ℂ)) (insert (u, (1 : ℂ))
        ((nonDegL.image fun s ↦ (s.1, s.2 - s.1)) ∪
          (nonDegL.image fun s ↦ (u, s.2 - s.1))))) ∪
    (badPts.image fun p ↦ (u, p - u))
  have hbaseLines_ne : ∀ u, u ∉ badPts → ∀ l ∈ baseLines u, l.2 ≠ 0 := by
    intro u hu l hl
    simp only [baseLines, Finset.mem_union, Finset.mem_insert, Finset.mem_image, nonDegL,
      Finset.mem_filter] at hl
    rcases hl with ((⟨p, -, rfl⟩ | rfl | rfl | ⟨s, ⟨-, hne⟩, rfl⟩ | ⟨s, ⟨-, hne⟩, rfl⟩) |
      ⟨p, hp, rfl⟩)
    · exact one_ne_zero
    · exact one_ne_zero
    · exact one_ne_zero
    · exact sub_ne_zero.mpr hne.symm
    · exact sub_ne_zero.mpr hne.symm
    · exact sub_ne_zero.mpr fun h ↦ hu (h ▸ hp)
  have hne_of_one {w c : ℂ} (h : cross2 (w - c) 1 ≠ 0) : w ≠ c :=
    fun hwc ↦ h (by rw [hwc, sub_self, cross2_def]; simp)
  let n : ℕ := P.numSegments
  have hn_eq : n = P.pts.length - 1 := rfl
  have hn2 : 2 ≤ n := by omega
  have hprefix : ∀ k : ℕ, ∀ hk : k ≤ n - 2,
      ∃ w : Fin (k + 1) → ℂ,
        w ⟨0, Nat.zero_lt_succ k⟩ = a ∧
        (∀ i : Fin (k + 1), w i ∈ ball (P.pts[i.val]'(by have := i.isLt; omega)) ε) ∧
        (∀ i : Fin (k + 1), w i ∉ badPts) ∧
        (∀ i : Fin (k + 1), w i ≠ b) ∧
        (∀ i : ℕ, ∀ hi : i + 1 ≤ k,
          w ⟨i, by omega⟩ ≠ w ⟨i + 1, by omega⟩ ∧
          (∀ p ∈ badPts,
            cross2 (w ⟨i + 1, by omega⟩ - w ⟨i, by omega⟩) (p - w ⟨i, by omega⟩) ≠ 0) ∧
          (∀ s ∈ nonDegL,
            cross2 (w ⟨i + 1, by omega⟩ - w ⟨i, by omega⟩) (s.2 - s.1) ≠ 0)) ∧
        (∀ i : ℕ, ∀ hi : i + 2 ≤ k,
          cross2 (w ⟨i + 1, by omega⟩ - w ⟨i, by omega⟩)
            (w ⟨i + 2, by omega⟩ - w ⟨i + 1, by omega⟩) ≠ 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ ↦ a, rfl, fun ⟨i, hi⟩ ↦ ?_, fun _ ↦ ha_bad, fun _ ↦ hab,
        fun _ hi ↦ by omega, fun _ hi ↦ by omega⟩
      have hi0 : i = 0 := by omega
      subst hi0; simpa [hP0'] using mem_ball_self (x := a) hε_pos
    | succ m ih =>
      intro hm
      obtain ⟨w, hw0, hwball, hwbad, hwb, hwedge, hwtrip⟩ := ih (by omega)
      let u : ℂ := w ⟨m, Nat.lt_succ_self m⟩
      let extraLines : Finset (ℂ × ℂ) :=
        if h0 : 0 < m then {(u, u - w ⟨m - 1, by omega⟩)} else ∅
      let lines : Finset (ℂ × ℂ) := baseLines u ∪ extraLines
      have hlines_ne : ∀ l ∈ lines, l.2 ≠ 0 := by
        intro l hl
        rcases Finset.mem_union.mp hl with h1 | h2
        · exact hbaseLines_ne u (hwbad _) l h1
        · dsimp only [extraLines] at h2
          split_ifs at h2 with h0
          · rw [Finset.mem_singleton] at h2; subst h2
            have hne := (hwedge (m - 1) (by omega)).1
            have hidx : m - 1 + 1 = m := by omega
            exact sub_ne_zero.mpr (by simpa [u, hidx] using hne.symm)
          · exact (Finset.notMem_empty _ h2).elim
      obtain ⟨z, hzball, hzavoid⟩ :=
        exists_mem_ball_notMem_finset_lines (P.pts[m + 1]'(by omega)) hε_pos lines hlines_ne
      let w' : Fin (m + 2) → ℂ := fun i ↦
        if hi : i.val ≤ m then w ⟨i.val, Nat.lt_succ_of_le hi⟩ else z
      have hw'_old (i : ℕ) (hi : i ≤ m) : w' ⟨i, by omega⟩ = w ⟨i, by omega⟩ := by simp [w', hi]
      have hw'_new : w' ⟨m + 1, by omega⟩ = z := by simp [w']
      have hw'_ind {Q : ∀ i : ℕ, i < m + 2 → ℂ → Prop}
          (hold : ∀ j : Fin (m + 1), Q j.val (Nat.lt_succ_of_lt j.isLt) (w j))
          (hnew : Q (m + 1) (Nat.lt_succ_self _) z) : ∀ i : Fin (m + 2), Q i.val i.isLt (w' i) := by
        rintro ⟨i, hi⟩
        by_cases him : i ≤ m
        · rw [hw'_old i him]; exact hold ⟨i, Nat.lt_succ_of_le him⟩
        · obtain rfl : i = m + 1 := by omega
          rw [hw'_new]; exact hnew
      have hz_base : ∀ l ∈ baseLines u, cross2 (z - l.1) l.2 ≠ 0 :=
        fun l hl ↦ hzavoid l (Finset.mem_union_left _ hl)
      have hz_bad : z ∉ badPts := fun hp ↦
        hne_of_one (hz_base (z, 1) (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨z, hp, rfl⟩)))) rfl
      have hz_b : z ≠ b :=
        hne_of_one (hz_base (b, 1) (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_insert_self _ _))))
      have hz_u : z ≠ u :=
        hne_of_one (hz_base (u, 1) (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
      refine ⟨w', by rw [hw'_old 0 (Nat.zero_le m), hw0],
        hw'_ind (Q := fun i hi c ↦ c ∈ ball (P.pts[i]'(by omega)) ε) hwball hzball,
        hw'_ind (Q := fun _ _ c ↦ c ∉ badPts) hwbad hz_bad,
        hw'_ind (Q := fun _ _ c ↦ c ≠ b) hwb hz_b,
        fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · by_cases him : i + 1 ≤ m
        · rw [hw'_old i (by omega), hw'_old (i + 1) him]; exact hwedge i him
        · have him' : i = m := by omega
          have h1 : w' ⟨i, by omega⟩ = u := by
            rw [hw'_old i (by omega)]; congr 1; exact Fin.ext him'
          have h2 : w' ⟨i + 1, by omega⟩ = z := by simpa [him'] using hw'_new
          rw [h1, h2]
          exact ⟨hz_u.symm,
            fun p hp ↦ hz_base (u, p - u)
              (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)),
            fun s hs ↦ hz_base (u, s.2 - s.1) (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩))))))⟩
      · by_cases him : i + 2 ≤ m
        · rw [hw'_old i (by omega), hw'_old (i + 1) (by omega), hw'_old (i + 2) him]
          exact hwtrip i him
        · have him' : i + 1 = m := by omega
          have hmpos : 0 < m := by omega
          have hi_eq : i = m - 1 := by omega
          have h2' : w' ⟨i + 2, by omega⟩ = z := by
            simp only [w', show ¬ i + 2 ≤ m by omega, ↓reduceDIte]
          rw [hw'_old i (by omega), hw'_old (i + 1) (by omega), h2']
          have hmem : (u, u - w ⟨m - 1, by omega⟩) ∈ lines :=
            Finset.mem_union_right _ (by simp [extraLines, hmpos])
          have h1 : w ⟨i + 1, by omega⟩ = u := by congr 1; exact Fin.ext him'
          have h2 : w ⟨i, by omega⟩ = w ⟨m - 1, by omega⟩ := by congr 1; exact Fin.ext hi_eq
          rw [h1, h2, cross2_swap]; exact neg_ne_zero.mpr (hzavoid _ hmem)
  obtain ⟨wPre, hw0, hwball, hwbad, hwb, hwedge, hwtrip⟩ := hprefix (n - 2) le_rfl
  let uLast : ℂ := wPre ⟨n - 2, Nat.lt_succ_self (n - 2)⟩
  let prevLine : Finset (ℂ × ℂ) :=
    if h0 : 0 < n - 2 then {(uLast, uLast - wPre ⟨n - 3, by omega⟩)} else ∅
  let lastLines : Finset (ℂ × ℂ) :=
    ((baseLines uLast ∪ prevLine) ∪
      insert (uLast, b - uLast)
        ((nonDegL.image fun s ↦ (b, s.2 - s.1)) ∪ (badPts.image fun p ↦ (b, p - b))))
  have hlastLines_ne : ∀ l ∈ lastLines, l.2 ≠ 0 := by
    intro l hl
    simp only [lastLines, Finset.mem_union, Finset.mem_insert, Finset.mem_image] at hl
    rcases hl with ((h1 | h2) | rfl | ⟨s, hs, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact hbaseLines_ne uLast (hwbad _) l h1
    · dsimp only [prevLine] at h2
      split_ifs at h2 with h0
      · rw [Finset.mem_singleton] at h2; subst h2
        have hne := (hwedge (n - 3) (by omega)).1
        have hidx : n - 3 + 1 = n - 2 := by omega
        exact sub_ne_zero.mpr (by simpa [uLast, hidx] using hne.symm)
      · exact (Finset.notMem_empty _ h2).elim
    · exact sub_ne_zero.mpr (hwb _).symm
    · exact sub_ne_zero.mpr (Finset.mem_filter.mp hs).2.symm
    · exact sub_ne_zero.mpr fun h ↦ hb_bad (h ▸ hp)
  obtain ⟨zLast, hzLast_ball, hzLast_avoid⟩ :=
    exists_mem_ball_notMem_finset_lines (P.pts[n - 1]'(by omega)) hε_pos lastLines hlastLines_ne
  let W : Fin (n + 1) → ℂ := fun i ↦
    if h1 : i.val ≤ n - 2 then wPre ⟨i.val, by omega⟩
    else if h2 : i.val = n - 1 then zLast
    else b
  let Q : PolygonalPath := ⟨List.ofFn W, by rw [List.length_ofFn]; omega⟩
  have hQ_len : Q.pts.length = n + 1 := by simp [Q]
  have hQ_num : Q.numSegments = n := by dsimp only [numSegments]; rw [hQ_len]; omega
  have hQ_numP : Q.numSegments = P.numSegments := hQ_num
  have hQ_get (i : ℕ) (hi : i < n + 1) :
      Q.pts[i]'(by rw [hQ_len]; exact hi) = W ⟨i, hi⟩ := by simp only [Q, List.getElem_ofFn]
  have hW_ball (i : Fin (n + 1)) : W i ∈ ball (P.pts[i.val]'(by have := i.isLt; omega)) ε := by
    dsimp only [W]
    split_ifs with h1 h2
    · exact hwball ⟨i.val, by omega⟩
    · have hPi : P.pts[i.val]'(by have := i.isLt; omega) = P.pts[n - 1]'(by omega) := by congr 1
      rw [hPi]; exact hzLast_ball
    · have hi_end : i.val = P.pts.length - 1 := by have := i.isLt; omega
      have hPb : P.pts[i.val]'(by have := i.isLt; omega) = b := by simpa [finish, hi_end] using hP1'
      rw [hPb]; exact mem_ball_self hε_pos
  have hzL_base : ∀ l ∈ baseLines uLast, cross2 (zLast - l.1) l.2 ≠ 0 :=
    fun l hl ↦ hzLast_avoid l (Finset.mem_union_left _ (Finset.mem_union_left _ hl))
  have hzL_u : zLast ≠ uLast :=
    hne_of_one (hzL_base (uLast, 1) (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
  have hzL_b : zLast ≠ b :=
    hne_of_one (hzL_base (b, 1) (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_insert_self _ _))))
  have hW_edge : ∀ i : ℕ, ∀ hi : i < n,
      W ⟨i, by omega⟩ ≠ W ⟨i + 1, by omega⟩ ∧
      (∀ p ∈ badPts, cross2 (W ⟨i + 1, by omega⟩ - W ⟨i, by omega⟩) (p - W ⟨i, by omega⟩) ≠ 0) ∧
      (∀ s ∈ nonDegL, cross2 (W ⟨i + 1, by omega⟩ - W ⟨i, by omega⟩) (s.2 - s.1) ≠ 0) := by
    intro i hi
    by_cases h1 : i + 1 ≤ n - 2
    · have hW1 : W ⟨i, by omega⟩ = wPre ⟨i, by omega⟩ := by
        simp only [W, show i ≤ n - 2 by omega, ↓reduceDIte]
      have hW2 : W ⟨i + 1, by omega⟩ = wPre ⟨i + 1, by omega⟩ := by simp only [W, h1, ↓reduceDIte]
      rw [hW1, hW2]; exact hwedge i h1
    · by_cases h2 : i = n - 2
      · have hW1 : W ⟨i, by omega⟩ = uLast := by
          simp only [W, uLast, show i ≤ n - 2 by omega, ↓reduceDIte]; congr 1; exact Fin.ext h2
        have hW2 : W ⟨i + 1, by omega⟩ = zLast := by
          dsimp only [W]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        rw [hW1, hW2]
        exact ⟨hzL_u.symm, fun p hp ↦ hzL_base (uLast, p - uLast)
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)),
          fun s hs ↦ hzL_base (uLast, s.2 - s.1) (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩))))))⟩
      · have hi' : i = n - 1 := by omega
        have hW1 : W ⟨i, by omega⟩ = zLast := by
          dsimp only [W]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        have hW2 : W ⟨i + 1, by omega⟩ = b := by
          dsimp only [W]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        rw [hW1, hW2]
        refine ⟨hzL_b, fun p hp ↦ ?_, fun s hs ↦ ?_⟩
        · rw [show cross2 (b - zLast) (p - zLast) = -cross2 (zLast - b) (p - b) by
            simp only [cross2_def, Complex.sub_re, Complex.sub_im]; ring]
          exact neg_ne_zero.mpr (hzLast_avoid (b, p - b) (Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨p, hp, rfl⟩)))))
        · rw [show cross2 (b - zLast) (s.2 - s.1) = -cross2 (zLast - b) (s.2 - s.1) by
            simp only [cross2_def, Complex.sub_re, Complex.sub_im]; ring]
          exact neg_ne_zero.mpr (hzLast_avoid (b, s.2 - s.1) (Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨s, hs, rfl⟩)))))
  have hW_trip : ∀ i : ℕ, ∀ hi : i + 1 < n,
      cross2 (W ⟨i + 1, by omega⟩ - W ⟨i, by omega⟩)
        (W ⟨i + 2, by omega⟩ - W ⟨i + 1, by omega⟩) ≠ 0 := by
    intro i hi
    by_cases h1 : i + 2 ≤ n - 2
    · have h0' : W ⟨i, by omega⟩ = wPre ⟨i, by omega⟩ := by
        simp only [W, show i ≤ n - 2 by omega, ↓reduceDIte]
      have h1' : W ⟨i + 1, by omega⟩ = wPre ⟨i + 1, by omega⟩ := by
        simp only [W, show i + 1 ≤ n - 2 by omega, ↓reduceDIte]
      have h2' : W ⟨i + 2, by omega⟩ = wPre ⟨i + 2, by omega⟩ := by simp only [W, h1, ↓reduceDIte]
      rw [h0', h1', h2']; exact hwtrip i h1
    · by_cases h2 : i + 2 = n - 1
      · have hpos : 0 < n - 2 := by omega
        have h0' : W ⟨i, by omega⟩ = wPre ⟨n - 3, by omega⟩ := by
          simp only [W, show i ≤ n - 2 by omega, ↓reduceDIte]; congr 1
          exact Fin.ext (by dsimp only; omega)
        have h1' : W ⟨i + 1, by omega⟩ = uLast := by
          simp only [W, uLast, show i + 1 ≤ n - 2 by omega, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp only; omega)
        have h2' : W ⟨i + 2, by omega⟩ = zLast := by
          dsimp only [W]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        rw [h0', h1', h2', cross2_swap]
        exact neg_ne_zero.mpr (hzLast_avoid (uLast, uLast - wPre ⟨n - 3, by omega⟩)
          (Finset.mem_union_left _ (Finset.mem_union_right _
            (by simp only [prevLine, hpos, ↓reduceDIte, Finset.mem_singleton]))))
      · have hi' : i = n - 2 := by omega
        have h0' : W ⟨i, by omega⟩ = uLast := by
          simp only [W, uLast, show i ≤ n - 2 by omega, ↓reduceDIte]; congr 1; exact Fin.ext hi'
        have h1' : W ⟨i + 1, by omega⟩ = zLast := by
          dsimp only [W]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        have h2' : W ⟨i + 2, by omega⟩ = b := by
          dsimp only [W]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        rw [h0', h1', h2',
          show cross2 (zLast - uLast) (b - zLast) = cross2 (zLast - uLast) (b - uLast) by
            simp only [cross2_def, Complex.sub_re, Complex.sub_im]; ring]
        exact hzLast_avoid (uLast, b - uLast)
          (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have hQ_close : ∀ (i : Fin Q.numSegments), ∀ y ∈ Q.seg i,
      ∃ x ∈ P.seg ⟨i.val, hQ_numP ▸ i.isLt⟩, dist y x < ε := by
    intro i y hy; have hi : i.val < n := hQ_num ▸ i.isLt
    rw [Q.seg_def, hQ_get i.val (by omega), hQ_get (i.val + 1) (by omega), segment_eq_image] at hy
    rcases hy with ⟨t, ht, rfl⟩
    let p₀ := P.pts[i.val]'(by omega); let p₁ := P.pts[i.val + 1]'(by omega)
    refine ⟨(1 - t) • p₀ + t • p₁,
      ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩, ?_⟩
    have hd0 : ‖W ⟨i.val, by omega⟩ - p₀‖ < ε := by
      simpa [mem_ball, Complex.dist_eq] using hW_ball ⟨i.val, by omega⟩
    have hd1 : ‖W ⟨i.val + 1, by omega⟩ - p₁‖ < ε := by
      simpa [mem_ball, Complex.dist_eq] using hW_ball ⟨i.val + 1, by omega⟩
    rw [Complex.dist_eq, show ((1 - t) • W ⟨i.val, by omega⟩ + t • W ⟨i.val + 1, by omega⟩) -
        ((1 - t) • p₀ + t • p₁) =
        (1 - t) • (W ⟨i.val, by omega⟩ - p₀) + t • (W ⟨i.val + 1, by omega⟩ - p₁) by
          simp only [Complex.real_smul]; push_cast; ring]
    have htri := norm_add_le ((1 - t) • (W ⟨i.val, by omega⟩ - p₀))
      (t • (W ⟨i.val + 1, by omega⟩ - p₁))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
      Real.norm_of_nonneg ht.1] at htri
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · linarith
    · linarith [add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hd0.le (sub_nonneg.mpr ht.2))
        (mul_lt_mul_of_pos_left hd1 htpos)]
  have hQ_simp : Q.IsSimple := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · have hi : i.val < n := hQ_num ▸ i.isLt
      rw [hQ_get i.val (by omega), hQ_get (i.val + 1) (by omega)]; exact (hW_edge i.val hi).1
    · have hj : j.val < n := hQ_num ▸ j.isLt; have hi : i.val + 1 < n := by omega
      have h1 : W ⟨j.val, by omega⟩ = W ⟨i.val + 1, by omega⟩ := by congr 1; exact Fin.ext hij.symm
      have h2 : W ⟨j.val + 1, by omega⟩ = W ⟨i.val + 2, by omega⟩ := by
        congr 1; exact Fin.ext (by dsimp only; omega)
      rw [Q.seg_def, Q.seg_def, hQ_get i.val (by omega), hQ_get (i.val + 1) (by omega),
        hQ_get j.val (by omega), hQ_get (j.val + 1) (by omega), h1, h2]
      exact segment_inter_segment_eq_singleton_of_cross2_ne_zero (hW_trip i.val hi)
    · refine disjoint_left.mpr fun y hyi hyj ↦ ?_
      obtain ⟨x₁, hx₁, hd₁⟩ := hQ_close i y hyi; obtain ⟨x₂, hx₂, hd₂⟩ := hQ_close j y hyj
      let pair : Fin P.numSegments × Fin P.numSegments :=
        (⟨i.val, hQ_numP ▸ i.isLt⟩, ⟨j.val, hQ_numP ▸ j.isLt⟩)
      have hpair : pair ∈ nonAdjPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      have := hgap_le pair hpair x₁ hx₁ x₂ hx₂; have := hε_le_gap pair hpair
      have htri := dist_triangle x₁ y x₂; rw [dist_comm x₁ y] at htri; linarith
  have hQ_start : Q.start = a := by
    dsimp only [start]; rw [hQ_get 0 (by omega)]; simp only [W, Nat.zero_le, ↓reduceDIte]; exact hw0
  have hQ_finish : Q.finish = b := by
    have hidx : Q.pts.length - 1 = n := by rw [hQ_len]; omega
    simp only [finish, hidx, hQ_get n (Nat.lt_succ_self n)]
    dsimp only [W]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  have hQ_U : Q.trace ⊆ U := fun y hy ↦ by
    rw [Q.trace_def, mem_iUnion] at hy; rcases hy with ⟨i, hyi⟩
    obtain ⟨x, hx, hdist⟩ := hQ_close i y hyi
    exact hδU_sub (mem_thickening_iff.mpr ⟨x, by
      rw [P.trace_def]; exact mem_iUnion.mpr ⟨⟨i.val, hQ_numP ▸ i.isLt⟩, hx⟩,
      lt_of_lt_of_le hdist hε_le_U⟩)
  have hQ_not_bad : ∀ p ∈ badPts, p ∉ Q.trace := fun p hp hptr ↦ by
    rw [Q.trace_def, mem_iUnion] at hptr; rcases hptr with ⟨i, hpi⟩
    have hi : i.val < n := hQ_num ▸ i.isLt
    rw [Q.seg_def, hQ_get i.val (by omega), hQ_get (i.val + 1) (by omega)] at hpi
    exact notMem_segment_of_cross2_ne_zero ((hW_edge i.val hi).2.1 p hp) hpi
  have hQ_cross : ∀ s ∈ L, s.1 ≠ s.2 → ∀ i : Fin Q.numSegments,
      cross2 (Q.pts[i.val + 1]'(Q.lt_pts_length_succ i) -
        Q.pts[i.val]'(Nat.lt_of_succ_lt (Q.lt_pts_length_succ i))) (s.2 - s.1) ≠ 0 := by
    intro s hs hne i; have hi : i.val < n := hQ_num ▸ i.isLt
    rw [hQ_get (i.val + 1) (by omega), hQ_get i.val (by omega)]
    exact (hW_edge i.val hi).2.2 s (Finset.mem_filter.mpr ⟨hs, hne⟩)
  refine ⟨Q, hQ_simp, hQ_start, hQ_finish, hQ_U,
    fun p hp ↦ hQ_not_bad p (Finset.mem_union_left _ (Finset.mem_union_left _ hp)),
    fun s hs ↦ ⟨hQ_not_bad s.1 (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨s, hs, rfl⟩))),
      hQ_not_bad s.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩))⟩,
    hQ_cross, fun s hs ↦ by
      rw [Q.trace_def, iUnion_inter]
      refine finite_iUnion fun i ↦ ?_
      by_cases hne : s.1 = s.2
      · exact (finite_singleton s.1).subset (by rw [hne, segment_same]; exact inter_subset_right)
      · exact (subsingleton_segment_inter_of_cross2_ne_zero (hQ_cross s hs hne i)).finite,
    fun s hs z ⟨hzQ, hzS⟩ ↦ by
      have hns1 : z ≠ s.1 := fun h ↦ hQ_not_bad s.1 (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩))) (h ▸ hzQ)
      have hns2 : z ≠ s.2 := fun h ↦ hQ_not_bad s.2
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)) (h ▸ hzQ)
      rw [segment_eq_image] at hzS; rcases hzS with ⟨t, ht, rfl⟩
      exact ⟨1 - t, t, sub_pos.mpr (lt_of_le_of_ne ht.2 fun h ↦ hns2 (by simp [h])),
        lt_of_le_of_ne ht.1 fun h ↦ hns1 (by simp [← h]), sub_add_cancel 1 t, rfl⟩⟩

end PolygonalPath

end PolygonalPaths

end TauCeti
