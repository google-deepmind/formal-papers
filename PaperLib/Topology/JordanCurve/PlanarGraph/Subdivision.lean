module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Segment
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import PaperLib.Topology.Path.Arc

/-!
# Straight-Line Coordinate Planarity and Elementary Edge Subdivision

This module defines straight-line planar drawings (`PaperLib.SimpleGraph.HasStraightLineDrawing`)
on simple graphs via affine straight-line topological planar drawings in `ℂ`, develops exact
determinant and inner-product coordinate criteria for straight-line planarity in `ℝ × ℝ` and
`ℚ × ℚ`, and proves permanence of straight-line and topological planarity under elementary edge
subdivision under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.HasStraightLineDrawing`: existence of a straight-line planar drawing in `ℂ`.
* `PaperLib.SimpleGraph.pointOnOpenSegR`, `PaperLib.SimpleGraph.openSegDisjointR`: exact real
  determinant and inner-product criteria for open-segment incidence and disjointness.
* `PaperLib.SimpleGraph.denProdQ`, `PaperLib.SimpleGraph.scalePtQ`,
  `PaperLib.SimpleGraph.pointOnOpenSegQ`, `PaperLib.SimpleGraph.openSegDisjointQ`,
  `PaperLib.SimpleGraph.isRationalStraightLinePlanar`: computable rational coordinate planarity
  certificates.
* `PaperLib.SimpleGraph.subdivideEdgeGraph`, `PaperLib.SimpleGraph.subdivideEdgeGraphIso`:
  elementary edge subdivision on `Option V` and isomorphism with `_root_.SimpleGraph.subdivideEdge`.

## Main results

* `PaperLib.SimpleGraph.HasStraightLineDrawing.isTopologicallyPlanar`,
  `PaperLib.SimpleGraph.HasStraightLineDrawing.mono`,
  `PaperLib.SimpleGraph.isStraightLinePlanar_iff_of_iso`: topological planarity, subgraph
  monotonicity, and graph-isomorphism invariance of straight-line drawings.
* `PaperLib.SimpleGraph.pointOnOpenSegR_iff_mem_openSegment`,
  `PaperLib.SimpleGraph.openSegDisjointR_iff_disjoint_openSegment`: equivalence with open segments
  in `ℂ`.
* `PaperLib.SimpleGraph.isStraightLinePlanar_of_realCoords`,
  `PaperLib.SimpleGraph.isTopologicallyPlanar_of_realCoords`,
  `PaperLib.SimpleGraph.isStraightLinePlanar_of_isRationalStraightLinePlanar`,
  `PaperLib.SimpleGraph.isTopologicallyPlanar_of_isRationalStraightLinePlanar`: straight-line and
  topological planarity from real and rational coordinates.
* `PaperLib.SimpleGraph.isStraightLinePlanar_subdivideEdge`,
  `PaperLib.SimpleGraph.isTopologicallyPlanar_subdivideEdge`,
  `PaperLib.SimpleGraph.isStraightLinePlanar_subdivideEdge_sumUnit`,
  `PaperLib.SimpleGraph.isTopologicallyPlanar_subdivideEdge_sumUnit`: planarity permanence under
  edge subdivision.

## References

* I. Fáry, *On straight line representation of planar graphs*, Acta Sci. Math. (Szeged) 11 (1948),
  229–233.
* R. Diestel, *Graph Theory*, 5th ed., Springer, 2017, Chapter 4.
* B. Mohar and C. Thomassen, *Graphs on Surfaces*, Johns Hopkins University Press, 2001.
* Tuomas Laakkonen, Konstantinos Meichanetzidis, John van de Wetering, *Picturing Counting
  Reductions with the ZH-Calculus*, arXiv:2304.02524 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace SimpleGraph

open _root_.SimpleGraph Complex Function Set Topology

/-! ### 1. Straight-Line Planar Drawings -/

section StraightLinePlanar

variable {V W : Type*}

/-- A simple graph `G` admits a *straight-line planar drawing* if there exists an injective vertex
placement `ν : V → ℂ` such that placing each edge along `_root_.Path.segment (ν u) (ν v)` yields a
topological planar drawing `G.IsPlanarDrawing`. -/
@[expose]
def HasStraightLineDrawing (G : _root_.SimpleGraph V) : Prop :=
  ∃ ν : V → ℂ, G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v))

/-- Every simple graph admitting a straight-line planar drawing is topologically planar. -/
theorem HasStraightLineDrawing.isTopologicallyPlanar {G : _root_.SimpleGraph V}
    (hG : HasStraightLineDrawing G) : G.IsTopologicallyPlanar :=
  let ⟨_, hD⟩ := hG; hD.isTopologicallyPlanar

/-- Spanning-subgraph monotonicity of straight-line planar drawings. -/
theorem HasStraightLineDrawing.mono {H G : _root_.SimpleGraph V} (hle : H ≤ G)
    (hG : HasStraightLineDrawing G) : HasStraightLineDrawing H :=
  let ⟨ν, hD⟩ := hG; ⟨ν, hD.mono hle⟩

/-- Graph isomorphisms preserve straight-line planar drawings. -/
theorem isStraightLinePlanar_iff_of_iso {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}
    (e : G ≃g H) : HasStraightLineDrawing G ↔ HasStraightLineDrawing H :=
  ⟨fun ⟨ν, hD⟩ ↦ ⟨ν ∘ e.symm, hD.comap_copy e.symm.toCopy⟩,
   fun ⟨ν, hD⟩ ↦ ⟨ν ∘ e, hD.comap_copy e.toCopy⟩⟩

end StraightLinePlanar

/-! ### 2. Exact Real and Rational Straight-Line Planarity Criteria -/

section RealAndRationalBridge

private lemma segment_range_eq_segment (a b : ℂ) :
    Set.range (_root_.Path.segment a b) = segment ℝ a b :=
  _root_.Path.range_segment a b

private lemma segment_image_Ioo_eq_openSegment (a b : ℂ) :
    _root_.Path.segment a b '' Set.Ioo (0 : unitInterval) 1 = openSegment ℝ a b := by
  ext z
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨1 - (t : ℝ), (t : ℝ), sub_pos.mpr ht1, ht0, sub_add_cancel _ _, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  · rintro ⟨r1, r2, hr1, hr2, hr12, rfl⟩
    have hr2_lt : r2 < 1 := by linarith
    refine ⟨⟨r2, hr2.le, hr2_lt.le⟩, ⟨hr2, hr2_lt⟩, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
    have hr1_eq : 1 - r2 = r1 := by linarith
    simp only [hr1_eq]

private lemma left_notMem_openSegment_of_ne {a b : ℂ} (hab : a ≠ b) :
    a ∉ openSegment ℝ a b := by
  rintro ⟨r1, r2, _, hr2, hr12, hcomb⟩
  have h1 : r2 • (b - a) = 0 := by
    have : r1 • a + r2 • b - a = r2 • (b - a) := by
      rw [show r1 = 1 - r2 by linarith, sub_smul, one_smul, smul_sub]; abel
    rw [← this, hcomb, sub_self]
  rcases smul_eq_zero.mp h1 with h2 | hba
  · linarith
  · exact hab (sub_eq_zero.mp hba).symm

private lemma right_notMem_openSegment_of_ne {a b : ℂ} (hab : a ≠ b) :
    b ∉ openSegment ℝ a b := by
  rw [openSegment_symm]
  exact left_notMem_openSegment_of_ne hab.symm

private lemma isStraightLinePlanar_of_openSegment {W : Type*} {G : _root_.SimpleGraph W}
    (ν : W → ℂ) (hinj : Injective ν)
    (havoid : ∀ ⦃a b : W⦄, G.Adj a b → ∀ w : W, w ≠ a → w ≠ b →
      ν w ∉ openSegment ℝ (ν a) (ν b))
    (hdisj : ∀ ⦃a b c d : W⦄, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
      Disjoint (openSegment ℝ (ν a) (ν b)) (openSegment ℝ (ν c) (ν d))) :
    HasStraightLineDrawing G := by
  refine ⟨ν, isPlanarDrawing_iff.mpr ⟨hinj,
    fun _ _ h ↦ _root_.Path.segment_injective_of_ne (hinj.ne h.ne), ?_, ?_, ?_⟩⟩
  · intro a b _; rw [segment_range_eq_segment, segment_range_eq_segment, segment_symm]
  · intro a b hab w; rw [segment_image_Ioo_eq_openSegment]
    by_cases hwa : w = a
    · rw [hwa]; exact left_notMem_openSegment_of_ne (hinj.ne hab.ne)
    · by_cases hwb : w = b
      · rw [hwb]; exact right_notMem_openSegment_of_ne (hinj.ne hab.ne)
      · exact havoid hab w hwa hwb
  · intro a b c d hab hcd hne
    rw [segment_image_Ioo_eq_openSegment, segment_image_Ioo_eq_openSegment]
    exact hdisj hab hcd hne

private def toComplexR (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

private lemma toComplexR_injective : Injective toComplexR := by
  intro a b h; have hre := congrArg Complex.re h; have him := congrArg Complex.im h
  simp only [toComplexR, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add] at hre him
  exact Prod.ext hre him

private lemma toComplexR_comb (s : ℝ) (a b : ℝ × ℝ) :
    (1 - s) • toComplexR a + s • toComplexR b =
      toComplexR ((1 - s) * a.1 + s * b.1, (1 - s) * a.2 + s * b.2) := by
  apply Complex.ext <;> simp [toComplexR]

private lemma sum_sq_pos_of_ne {a b : ℝ × ℝ} (hab : a ≠ b) :
    0 < (b.1 - a.1) * (b.1 - a.1) + (b.2 - a.2) * (b.2 - a.2) := by
  have hne : b.1 - a.1 ≠ 0 ∨ b.2 - a.2 ≠ 0 := by
    by_contra h; push Not at h
    exact hab (Prod.ext (sub_eq_zero.mp h.1).symm (sub_eq_zero.mp h.2).symm)
  rcases hne with h1 | h2
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h1) (mul_self_nonneg _)
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h2)

/-- Predicate asserting that `p : ℝ × ℝ` lies on the open line segment between `a` and `b`. -/
def pointOnOpenSegR (p a b : ℝ × ℝ) : Prop :=
  if a = b then p = a
  else
    let ux := b.1 - a.1; let uy := b.2 - a.2; let qx := p.1 - a.1; let qy := p.2 - a.2
    ux * qy - uy * qx = 0 ∧ 0 < ux * qx + uy * qy ∧ ux * qx + uy * qy < ux * ux + uy * uy

/-- Exact equivalence between `PaperLib.SimpleGraph.pointOnOpenSegR p a b` and membership in
`openSegment ℝ` in `ℂ`. -/
@[simp, grind =]
theorem pointOnOpenSegR_iff_mem_openSegment (p a b : ℝ × ℝ) :
    pointOnOpenSegR p a b ↔
      ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∈
        openSegment ℝ ((a.1 : ℂ) + (a.2 : ℂ) * Complex.I)
          ((b.1 : ℂ) + (b.2 : ℂ) * Complex.I) := by
  change pointOnOpenSegR p a b ↔ toComplexR p ∈ openSegment ℝ (toComplexR a) (toComplexR b)
  unfold pointOnOpenSegR
  by_cases hab : a = b
  · subst hab; simp [openSegment_same, toComplexR_injective.eq_iff]
  · rw [ite_eq_right hab]
    set ux := b.1 - a.1; set uy := b.2 - a.2; set qx := p.1 - a.1; set qy := p.2 - a.2
    have hL : 0 < ux * ux + uy * uy := sum_sq_pos_of_ne hab
    constructor
    · rintro ⟨hdet, hpos, hlt⟩
      let s : ℝ := (ux * qx + uy * qy) / (ux * ux + uy * uy)
      have hsL : s * (ux * ux + uy * uy) = ux * qx + uy * qy := by
        dsimp only [s]; exact div_mul_cancel₀ _ hL.ne'
      refine ⟨1 - s, s, sub_pos.mpr ((div_lt_one hL).mpr hlt), div_pos hpos hL,
        sub_add_cancel _ _, ?_⟩
      rw [toComplexR_comb]; congr 1; apply Prod.ext
      · have hsub : (1 - s) * a.1 + s * b.1 - p.1 = s * ux - qx := by dsimp only [ux, qx]; ring
        have hmul : (ux * ux + uy * uy) * (s * ux - qx) = 0 := by
          linear_combination ux * hsL + uy * hdet
        exact sub_eq_zero.mp (hsub ▸ (mul_eq_zero.mp hmul).resolve_left hL.ne')
      · have hsub : (1 - s) * a.2 + s * b.2 - p.2 = s * uy - qy := by dsimp only [uy, qy]; ring
        have hmul : (ux * ux + uy * uy) * (s * uy - qy) = 0 := by
          linear_combination uy * hsL - ux * hdet
        exact sub_eq_zero.mp (hsub ▸ (mul_eq_zero.mp hmul).resolve_left hL.ne')
    · rintro ⟨r₁, r₂, _, hr₂, hr12, hcomb⟩
      rw [show r₁ = 1 - r₂ by linarith, toComplexR_comb] at hcomb
      obtain ⟨hp1, hp2⟩ := Prod.ext_iff.mp (toComplexR_injective hcomb)
      have hqx : qx = r₂ * ux := by dsimp only [qx, ux]; linarith
      have hqy : qy = r₂ * uy := by dsimp only [qy, uy]; linarith
      have hdot : ux * qx + uy * qy = r₂ * (ux * ux + uy * uy) := by rw [hqx, hqy]; ring
      refine ⟨by rw [hqx, hqy]; ring, hdot ▸ mul_pos hr₂ hL,
        hdot ▸ (mul_lt_iff_lt_one_left hL).mpr (by linarith)⟩

/-- Exact 2D determinant and dot-product criterion for disjointness of two open line segments
`openSegment ℝ a b` and `openSegment ℝ c d` in `ℝ × ℝ`. -/
def openSegDisjointR (a b c d : ℝ × ℝ) : Prop :=
  if a = b then ¬ pointOnOpenSegR a c d
  else if c = d then ¬ pointOnOpenSegR c a b
  else
    let ux := b.1 - a.1; let uy := b.2 - a.2; let vx := d.1 - c.1; let vy := d.2 - c.2
    let wx := c.1 - a.1; let wy := c.2 - a.2; let denom := ux * vy - uy * vx
    if denom ≠ 0 then
      let sNum := wx * vy - wy * vx; let tNum := wx * uy - wy * ux
      ¬ (0 < denom * sNum ∧ denom * sNum < denom * denom ∧
         0 < denom * tNum ∧ denom * tNum < denom * denom)
    else
      let lenSq := ux * ux + uy * uy
      let α₁ := ux * wx + uy * wy; let α₂ := ux * (d.1 - a.1) + uy * (d.2 - a.2)
      ux * wy - uy * wx ≠ 0 ∨ max α₁ α₂ ≤ 0 ∨ lenSq ≤ min α₁ α₂

private lemma openSeg_inter_coords {a b c d : ℝ × ℝ} {r₁ r₂ t₁ t₂ : ℝ}
    (hr12 : r₁ + r₂ = 1) (ht12 : t₁ + t₂ = 1)
    (hcomb : r₁ • toComplexR a + r₂ • toComplexR b = t₁ • toComplexR c + t₂ • toComplexR d) :
    r₂ * (b.1 - a.1) = (c.1 - a.1) + t₂ * (d.1 - c.1) ∧
      r₂ * (b.2 - a.2) = (c.2 - a.2) + t₂ * (d.2 - c.2) := by
  rw [show r₁ = 1 - r₂ by linarith, show t₁ = 1 - t₂ by linarith,
    toComplexR_comb, toComplexR_comb] at hcomb
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (toComplexR_injective hcomb)
  exact ⟨by linarith, by linarith⟩

private lemma openSegDisjointR_parallel_witness {a b c d : ℝ × ℝ} (hab : a ≠ b) (hcd : c ≠ d)
    (hdenom0 : (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1) = 0)
    (hdet_uw : (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) = 0)
    (hmax_pos : 0 < max ((b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2))
      ((b.1 - a.1) * (d.1 - a.1) + (b.2 - a.2) * (d.2 - a.2)))
    (hmin_lt : min ((b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2))
      ((b.1 - a.1) * (d.1 - a.1) + (b.2 - a.2) * (d.2 - a.2)) <
      (b.1 - a.1) * (b.1 - a.1) + (b.2 - a.2) * (b.2 - a.2)) :
    ¬ Disjoint (openSegment ℝ (toComplexR a) (toComplexR b))
        (openSegment ℝ (toComplexR c) (toComplexR d)) := by
  set ux := b.1 - a.1; set uy := b.2 - a.2; set vx := d.1 - c.1; set vy := d.2 - c.2
  set wx := c.1 - a.1; set wy := c.2 - a.2; set lenSq := ux * ux + uy * uy
  set α₁ := ux * wx + uy * wy; set α₂ := ux * (d.1 - a.1) + uy * (d.2 - a.2)
  have hL : 0 < lenSq := sum_sq_pos_of_ne hab
  have hv_pos : 0 < vx * vx + vy * vy := sum_sq_pos_of_ne hcd
  have hdet_uda : ux * (d.2 - a.2) - uy * (d.1 - a.1) = 0 := by
    have hc : ux * (d.2 - a.2) - uy * (d.1 - a.1) =
        (ux * wy - uy * wx) + (ux * vy - uy * vx) := by dsimp only [vx, vy, wx, wy]; ring
    rw [hc, hdet_uw, hdenom0, add_zero]
  have hα_ne : α₁ ≠ α₂ := by
    intro hα
    have h1 : lenSq * vx = 0 := by
      have hc : lenSq * vx = ux * (α₂ - α₁) -
          uy * ((ux * (d.2 - a.2) - uy * (d.1 - a.1)) - (ux * wy - uy * wx)) := by
        dsimp only [lenSq, α₁, α₂, vx, vy, wx, wy]; ring
      rw [hc, hα, sub_self, mul_zero, hdet_uda, hdet_uw, sub_self, mul_zero, sub_zero]
    have h2 : lenSq * vy = 0 := by
      have hc : lenSq * vy = uy * (α₂ - α₁) +
          ux * ((ux * (d.2 - a.2) - uy * (d.1 - a.1)) - (ux * wy - uy * wx)) := by
        dsimp only [lenSq, α₁, α₂, vx, vy, wx, wy]; ring
      rw [hc, hα, sub_self, mul_zero, hdet_uda, hdet_uw, sub_self, mul_zero, add_zero]
    rw [(mul_eq_zero.mp h1).resolve_left hL.ne',
      (mul_eq_zero.mp h2).resolve_left hL.ne'] at hv_pos; linarith
  have hlohi : max 0 (min α₁ α₂) < min lenSq (max α₁ α₂) :=
    max_lt (lt_min hL hmax_pos) (lt_min hmin_lt (min_lt_max.mpr hα_ne))
  let β : ℝ := (max 0 (min α₁ α₂) + min lenSq (max α₁ α₂)) / 2
  have hβ0 : 0 < β := by have := le_max_left 0 (min α₁ α₂); dsimp only [β]; linarith
  have hβL : β < lenSq := by have := min_le_left lenSq (max α₁ α₂); dsimp only [β]; linarith
  have hβ_min : min α₁ α₂ < β := by have := le_max_right 0 (min α₁ α₂); dsimp only [β]; linarith
  have hβ_max : β < max α₁ α₂ := by have := min_le_right lenSq (max α₁ α₂); dsimp only [β]; linarith
  let s : ℝ := β / lenSq; let t : ℝ := (β - α₁) / (α₂ - α₁)
  have ht0 : 0 < t := by
    rcases lt_or_gt_of_ne hα_ne with h12 | h21
    · rw [min_eq_left h12.le] at hβ_min; exact div_pos (sub_pos.mpr hβ_min) (sub_pos.mpr h12)
    · rw [max_eq_left h21.le] at hβ_max
      exact div_pos_of_neg_of_neg (sub_neg.mpr hβ_max) (sub_neg.mpr h21)
  have ht1 : t < 1 := by
    rcases lt_or_gt_of_ne hα_ne with h12 | h21
    · rw [max_eq_right h12.le] at hβ_max; rw [div_lt_one (sub_pos.mpr h12)]; linarith
    · rw [min_eq_right h21.le] at hβ_min; rw [div_lt_one_of_neg (sub_neg.mpr h21)]; linarith
  rw [Set.disjoint_left]; push Not
  refine ⟨_, ⟨1 - s, s, sub_pos.mpr ((div_lt_one hL).mpr hβL), div_pos hβ0 hL,
    sub_add_cancel _ _, rfl⟩, ⟨1 - t, t, sub_pos.mpr ht1, ht0, sub_add_cancel _ _, ?_⟩⟩
  rw [toComplexR_comb, toComplexR_comb]
  have hsub_ne : α₂ - α₁ ≠ 0 := sub_ne_zero.mpr hα_ne.symm
  congr 1; apply Prod.ext
  · dsimp only [s, t]; field_simp [hL.ne', hsub_ne]
    have h1 : uy * (ux * wy - uy * wx) = 0 := by rw [hdet_uw, mul_zero]
    have h2 : uy * (ux * (d.2 - a.2) - uy * (d.1 - a.1)) = 0 := by rw [hdet_uda, mul_zero]
    dsimp only [lenSq, α₁, α₂, wx] at h1 h2 ⊢
    linear_combination (β - α₂) * h1 + (α₁ - β) * h2
  · dsimp only [s, t]; field_simp [hL.ne', hsub_ne]
    have h1 : ux * (ux * wy - uy * wx) = 0 := by rw [hdet_uw, mul_zero]
    have h2 : ux * (ux * (d.2 - a.2) - uy * (d.1 - a.1)) = 0 := by rw [hdet_uda, mul_zero]
    dsimp only [lenSq, α₁, α₂, wy] at h1 h2 ⊢
    linear_combination (α₂ - β) * h1 + (β - α₁) * h2

/-- Exact equivalence between `PaperLib.SimpleGraph.openSegDisjointR a b c d` and disjointness of
the corresponding open line segments in `ℂ`. -/
@[simp, grind =]
theorem openSegDisjointR_iff_disjoint_openSegment (a b c d : ℝ × ℝ) :
    openSegDisjointR a b c d ↔
      Disjoint
        (openSegment ℝ ((a.1 : ℂ) + (a.2 : ℂ) * Complex.I)
          ((b.1 : ℂ) + (b.2 : ℂ) * Complex.I))
        (openSegment ℝ ((c.1 : ℂ) + (c.2 : ℂ) * Complex.I)
          ((d.1 : ℂ) + (d.2 : ℂ) * Complex.I)) := by
  change openSegDisjointR a b c d ↔
    Disjoint (openSegment ℝ (toComplexR a) (toComplexR b))
      (openSegment ℝ (toComplexR c) (toComplexR d))
  unfold openSegDisjointR
  by_cases hab : a = b
  · subst hab; rw [ite_eq_left rfl, openSegment_same, Set.disjoint_singleton_left]
    exact not_congr (pointOnOpenSegR_iff_mem_openSegment a c d)
  · rw [ite_eq_right hab]
    by_cases hcd : c = d
    · subst hcd; rw [ite_eq_left rfl, openSegment_same, Set.disjoint_singleton_right]
      exact not_congr (pointOnOpenSegR_iff_mem_openSegment c a b)
    · rw [ite_eq_right hcd]
      set ux := b.1 - a.1; set uy := b.2 - a.2; set vx := d.1 - c.1; set vy := d.2 - c.2
      set wx := c.1 - a.1; set wy := c.2 - a.2; set denom := ux * vy - uy * vx
      have hL : 0 < ux * ux + uy * uy := sum_sq_pos_of_ne hab
      by_cases hdenom : denom ≠ 0
      · rw [ite_eq_left hdenom, Set.disjoint_left]
        set sNum := wx * vy - wy * vx; set tNum := wx * uy - wy * ux
        have hdd : 0 < denom * denom := mul_self_pos.mpr hdenom
        constructor
        · rintro hnot _ ⟨r₁, r₂, _, hr₂, hr12, rfl⟩ ⟨t₁, t₂, _, ht₂, ht12, hcomb⟩
          obtain ⟨hfx, hfy⟩ := openSeg_inter_coords hr12 ht12 hcomb.symm
          have hs_lin : denom * r₂ - sNum = 0 := by
            dsimp only [denom, sNum, ux, uy, vx, vy, wx, wy]
            linear_combination vy * hfx - vx * hfy
          have ht_lin : t₂ * denom - tNum = 0 := by
            dsimp only [denom, tNum, ux, uy, vx, vy, wx, wy]
            linear_combination uy * hfx - ux * hfy
          have hs_mul : denom * sNum = (denom * denom) * r₂ := by
            linear_combination -denom * hs_lin
          have ht_mul : denom * tNum = (denom * denom) * t₂ := by
            linear_combination -denom * ht_lin
          exact hnot ⟨hs_mul ▸ mul_pos hdd hr₂,
            hs_mul ▸ (mul_lt_iff_lt_one_right hdd).mpr (by linarith),
            ht_mul ▸ mul_pos hdd ht₂,
            ht_mul ▸ (mul_lt_iff_lt_one_right hdd).mpr (by linarith)⟩
        · intro hdisj; by_contra hnot
          rcases hnot with ⟨hs0, hs1, ht0, ht1⟩
          let s : ℝ := sNum / denom; let t : ℝ := tNum / denom
          have hs_eq : s = (denom * sNum) / (denom * denom) := by
            dsimp only [s]; rw [mul_div_mul_left _ _ hdenom]
          have ht_eq : t = (denom * tNum) / (denom * denom) := by
            dsimp only [t]; rw [mul_div_mul_left _ _ hdenom]
          refine hdisj
            ⟨1 - s, s, sub_pos.mpr (hs_eq ▸ (div_lt_one hdd).mpr hs1),
              hs_eq ▸ div_pos hs0 hdd, sub_add_cancel _ _, rfl⟩
            ⟨1 - t, t, sub_pos.mpr (ht_eq ▸ (div_lt_one hdd).mpr ht1),
              ht_eq ▸ div_pos ht0 hdd, sub_add_cancel _ _, ?_⟩
          rw [toComplexR_comb, toComplexR_comb]; congr 1; apply Prod.ext
          · dsimp only [s, t]; field_simp [hdenom]
            dsimp only [denom, sNum, tNum, ux, uy, vx, vy, wx, wy]; ring
          · dsimp only [s, t]; field_simp [hdenom]
            dsimp only [denom, sNum, tNum, ux, uy, vx, vy, wx, wy]; ring
      · rw [ite_eq_right hdenom]
        have hdenom0 : denom = 0 := not_not.mp hdenom
        set lenSq := ux * ux + uy * uy
        set α₁ := ux * wx + uy * wy; set α₂ := ux * (d.1 - a.1) + uy * (d.2 - a.2)
        constructor
        · rw [Set.disjoint_left]
          rintro hor _ ⟨r₁, r₂, _, hr₂, hr12, rfl⟩ ⟨t₁, t₂, _, ht₂, ht12, hcomb⟩
          obtain ⟨hfx, hfy⟩ := openSeg_inter_coords hr12 ht12 hcomb.symm
          have hdet_uw : ux * wy - uy * wx = 0 := by
            have hc : ux * wy - uy * wx = -t₂ * denom := by
              dsimp only [denom]; linear_combination uy * hfx - ux * hfy
            rw [hc, hdenom0, mul_zero]
          have hdot : r₂ * lenSq = (1 - t₂) * α₁ + t₂ * α₂ := by
            dsimp only [lenSq, α₁, α₂, vx, vy, wx, wy]
            linear_combination ux * hfx + uy * hfy
          have ht2_lt : t₂ < 1 := by linarith
          have h3 : 0 < r₂ * lenSq := mul_pos hr₂ hL
          have h4 : r₂ * lenSq < lenSq := (mul_lt_iff_lt_one_left hL).mpr (by linarith)
          rcases hor with hne | hle_max | hle_min
          · exact hne hdet_uw
          · nlinarith [le_max_left α₁ α₂, le_max_right α₁ α₂]
          · nlinarith [min_le_left α₁ α₂, min_le_right α₁ α₂]
        · intro hdisj; by_contra hor
          simp only [not_or, not_not, not_le] at hor
          exact openSegDisjointR_parallel_witness hab hcd hdenom0 hor.1 hor.2.1 hor.2.2 hdisj

/-- Straight-line planarity of `G` from a real planar coordinate embedding `pos : V → ℝ × ℝ`. -/
theorem isStraightLinePlanar_of_realCoords {V : Type*} {G : _root_.SimpleGraph V}
    (pos : V → ℝ × ℝ) (hinj : Injective pos)
    (havoid : ∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, w ≠ u → w ≠ v →
      ¬ pointOnOpenSegR (pos w) (pos u) (pos v))
    (hdisj : ∀ ⦃u v u' v' : V⦄, G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
      openSegDisjointR (pos u) (pos v) (pos u') (pos v')) :
    HasStraightLineDrawing G := by
  refine isStraightLinePlanar_of_openSegment (fun v ↦ (pos v).1 + (pos v).2 * Complex.I)
    (fun u v huv ↦ hinj (toComplexR_injective huv)) ?_ ?_
  · intro u v huv w hwu hwv hmem
    exact havoid huv w hwu hwv ((pointOnOpenSegR_iff_mem_openSegment _ _ _).mpr hmem)
  · intro u v u' v' huv huv' hne
    exact (openSegDisjointR_iff_disjoint_openSegment _ _ _ _).mp (hdisj huv huv' hne)

/-- Topological planarity of `G` from a real planar coordinate embedding `pos : V → ℝ × ℝ`. -/
theorem isTopologicallyPlanar_of_realCoords {V : Type*} {G : _root_.SimpleGraph V}
    (pos : V → ℝ × ℝ) (hinj : Injective pos)
    (havoid : ∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, w ≠ u → w ≠ v →
      ¬ pointOnOpenSegR (pos w) (pos u) (pos v))
    (hdisj : ∀ ⦃u v u' v' : V⦄, G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
      openSegDisjointR (pos u) (pos v) (pos u') (pos v')) :
    G.IsTopologicallyPlanar :=
  (isStraightLinePlanar_of_realCoords pos hinj havoid hdisj).isTopologicallyPlanar

/-- Product of denominators of a rational pair `p : ℚ × ℚ` as a positive integer. -/
@[expose]
def denProdQ (p : ℚ × ℚ) : ℤ := (p.1.den : ℤ) * p.2.den

/-- Integer-scaled coordinates of `p : ℚ × ℚ` by `denProdQ p * K`. -/
@[expose]
def scalePtQ (p : ℚ × ℚ) (K : ℤ) : ℤ × ℤ :=
  (p.1.num * p.2.den * K, p.2.num * p.1.den * K)

private lemma denProdQ_pos (p : ℚ × ℚ) : (0 : ℝ) < (denProdQ p : ℝ) := by
  have h1 : (0 : ℝ) < p.1.den := Nat.cast_pos.mpr p.1.pos
  have h2 : (0 : ℝ) < p.2.den := Nat.cast_pos.mpr p.2.pos
  dsimp only [denProdQ]; push_cast; positivity

private lemma scalePtQ_sub_cast (p q : ℚ × ℚ) (Kp Kq : ℤ) (D : ℝ)
    (hp : (denProdQ p : ℝ) * (Kp : ℝ) = D) (hq : (denProdQ q : ℝ) * (Kq : ℝ) = D) :
    ((scalePtQ p Kp).1 : ℝ) - ((scalePtQ q Kq).1 : ℝ) = D * ((p.1 : ℝ) - q.1) ∧
      ((scalePtQ p Kp).2 : ℝ) - ((scalePtQ q Kq).2 : ℝ) = D * ((p.2 : ℝ) - q.2) := by
  dsimp only [scalePtQ, denProdQ] at hp hq ⊢
  rw [Rat.cast_def p.1, Rat.cast_def p.2, Rat.cast_def q.1, Rat.cast_def q.2]
  have hp1 : ((p.1.den : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.1.den_nz
  have hp2 : ((p.2.den : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.den_nz
  have hq1 : ((q.1.den : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.1.den_nz
  have hq2 : ((q.2.den : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.2.den_nz
  push_cast at hp hq ⊢
  have h1 : ((p.1.num : ℝ) * (p.2.den : ℝ) * (Kp : ℝ)) =
      D * ((p.1.num : ℝ) / (p.1.den : ℝ)) := by rw [← hp]; field_simp [hp1]
  have h2 : ((q.1.num : ℝ) * (q.2.den : ℝ) * (Kq : ℝ)) =
      D * ((q.1.num : ℝ) / (q.1.den : ℝ)) := by rw [← hq]; field_simp [hq1]
  have h3 : ((p.2.num : ℝ) * (p.1.den : ℝ) * (Kp : ℝ)) =
      D * ((p.2.num : ℝ) / (p.2.den : ℝ)) := by rw [← hp]; field_simp [hp2]
  have h4 : ((q.2.num : ℝ) * (q.1.den : ℝ) * (Kq : ℝ)) =
      D * ((q.2.num : ℝ) / (q.2.den : ℝ)) := by rw [← hq]; field_simp [hq2]
  exact ⟨by rw [h1, h2, mul_sub], by rw [h3, h4, mul_sub]⟩

/-- Computable rational test for whether `p : ℚ × ℚ` lies on the open line segment `(a, b)`. -/
@[expose]
def pointOnOpenSegQ (p a b : ℚ × ℚ) : Bool :=
  if a == b then p == a
  else
    let a' := scalePtQ a (denProdQ b * denProdQ p)
    let b' := scalePtQ b (denProdQ a * denProdQ p)
    let p' := scalePtQ p (denProdQ a * denProdQ b)
    let ux := b'.1 - a'.1; let uy := b'.2 - a'.2; let qx := p'.1 - a'.1; let qy := p'.2 - a'.2
    decide (ux * qy - uy * qx = 0) && decide (0 < ux * qx + uy * qy) &&
      decide (ux * qx + uy * qy < ux * ux + uy * uy)

private lemma pointOnOpenSegQ_iff (p a b : ℚ × ℚ) :
    pointOnOpenSegQ p a b = true ↔
      pointOnOpenSegR ((p.1 : ℝ), (p.2 : ℝ)) ((a.1 : ℝ), (a.2 : ℝ)) ((b.1 : ℝ), (b.2 : ℝ)) := by
  unfold pointOnOpenSegQ pointOnOpenSegR
  by_cases hab : a = b
  · subst hab; simp [Prod.ext_iff]
  · have habR : ((a.1 : ℝ), (a.2 : ℝ)) ≠ ((b.1 : ℝ), (b.2 : ℝ)) := fun h ↦
      hab (Prod.ext (Rat.cast_inj.mp (congrArg Prod.fst h))
        (Rat.cast_inj.mp (congrArg Prod.snd h)))
    rw [ite_eq_right (by simpa using hab), ite_eq_right habR]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    let D : ℝ := (denProdQ a : ℝ) * (denProdQ b : ℝ) * (denProdQ p : ℝ)
    have hD : 0 < D := mul_pos (mul_pos (denProdQ_pos a) (denProdQ_pos b)) (denProdQ_pos p)
    have hD2 : 0 < D * D := mul_self_pos.mpr hD.ne'
    have hcast : ∀ x y : ℤ, (x = y ↔ (x : ℝ) = (y : ℝ)) ∧ (x < y ↔ (x : ℝ) < (y : ℝ)) :=
      fun x y ↦ ⟨Int.cast_inj.symm, Int.cast_lt.symm⟩
    rw [(hcast _ _).1, (hcast _ _).2, (hcast _ _).2]
    obtain ⟨hux, huy⟩ := scalePtQ_sub_cast b a (denProdQ a * denProdQ p)
      (denProdQ b * denProdQ p) D (by dsimp only [D]; push_cast; ring)
      (by dsimp only [D]; push_cast; ring)
    obtain ⟨hqx, hqy⟩ := scalePtQ_sub_cast p a (denProdQ a * denProdQ b)
      (denProdQ b * denProdQ p) D (by dsimp only [D]; push_cast; ring)
      (by dsimp only [D]; push_cast; ring)
    push_cast; rw [hux, huy, hqx, hqy]
    set ux : ℝ := (b.1 : ℝ) - a.1; set uy : ℝ := (b.2 : ℝ) - a.2
    set qx : ℝ := (p.1 : ℝ) - a.1; set qy : ℝ := (p.2 : ℝ) - a.2
    rw [show (D * ux) * (D * qy) - (D * uy) * (D * qx) = (D * D) * (ux * qy - uy * qx) by ring,
      show (D * ux) * (D * qx) + (D * uy) * (D * qy) = (D * D) * (ux * qx + uy * qy) by ring,
      show (D * ux) * (D * ux) + (D * uy) * (D * uy) = (D * D) * (ux * ux + uy * uy) by ring,
      mul_eq_zero, or_iff_right hD2.ne', mul_pos_iff_of_pos_left hD2, mul_lt_mul_iff_right₀ hD2]
    exact and_assoc

/-- Computable rational test for disjointness of two open line segments `(a, b)` and `(c, d)` in
`ℚ × ℚ`. -/
@[expose]
def openSegDisjointQ (a b c d : ℚ × ℚ) : Bool :=
  if a == b then !(pointOnOpenSegQ a c d)
  else if c == d then !(pointOnOpenSegQ c a b)
  else
    let a' := scalePtQ a (denProdQ b * denProdQ c * denProdQ d)
    let b' := scalePtQ b (denProdQ a * denProdQ c * denProdQ d)
    let c' := scalePtQ c (denProdQ a * denProdQ b * denProdQ d)
    let d' := scalePtQ d (denProdQ a * denProdQ b * denProdQ c)
    let ux := b'.1 - a'.1; let uy := b'.2 - a'.2; let vx := d'.1 - c'.1; let vy := d'.2 - c'.2
    let wx := c'.1 - a'.1; let wy := c'.2 - a'.2; let denom := ux * vy - uy * vx
    if denom != 0 then
      let sNum := wx * vy - wy * vx; let tNum := wx * uy - wy * ux
      !(decide (0 < denom * sNum) && decide (denom * sNum < denom * denom) &&
        decide (0 < denom * tNum) && decide (denom * tNum < denom * denom))
    else
      let lenSq := ux * ux + uy * uy
      let α₁ := ux * wx + uy * wy; let α₂ := ux * (d'.1 - a'.1) + uy * (d'.2 - a'.2)
      decide (ux * wy - uy * wx ≠ 0) || decide (max α₁ α₂ ≤ 0) || decide (lenSq ≤ min α₁ α₂)

private lemma openSegDisjointQ_iff (a b c d : ℚ × ℚ) :
    openSegDisjointQ a b c d = true ↔
      openSegDisjointR ((a.1 : ℝ), (a.2 : ℝ)) ((b.1 : ℝ), (b.2 : ℝ))
        ((c.1 : ℝ), (c.2 : ℝ)) ((d.1 : ℝ), (d.2 : ℝ)) := by
  unfold openSegDisjointQ openSegDisjointR
  by_cases hab : a = b
  · subst hab; rw [ite_eq_left (by simp), ite_eq_left rfl, Bool.not_eq_true']
    simpa using (pointOnOpenSegQ_iff a c d).not
  · have habR : ((a.1 : ℝ), (a.2 : ℝ)) ≠ ((b.1 : ℝ), (b.2 : ℝ)) := fun h ↦
      hab (Prod.ext (Rat.cast_inj.mp (congrArg Prod.fst h))
        (Rat.cast_inj.mp (congrArg Prod.snd h)))
    rw [ite_eq_right (by simpa using hab), ite_eq_right habR]
    by_cases hcd : c = d
    · subst hcd; rw [ite_eq_left (by simp), ite_eq_left rfl, Bool.not_eq_true']
      simpa using (pointOnOpenSegQ_iff c a b).not
    · have hcdR : ((c.1 : ℝ), (c.2 : ℝ)) ≠ ((d.1 : ℝ), (d.2 : ℝ)) := fun h ↦
        hcd (Prod.ext (Rat.cast_inj.mp (congrArg Prod.fst h))
          (Rat.cast_inj.mp (congrArg Prod.snd h)))
      rw [ite_eq_right (by simpa using hcd), ite_eq_right hcdR]
      let D : ℝ := (denProdQ a : ℝ) * (denProdQ b : ℝ) * (denProdQ c : ℝ) * (denProdQ d : ℝ)
      have hD : 0 < D := mul_pos (mul_pos (mul_pos (denProdQ_pos a) (denProdQ_pos b))
        (denProdQ_pos c)) (denProdQ_pos d)
      have hD2 : 0 < D * D := mul_self_pos.mpr hD.ne'
      have hD4 : 0 < (D * D) * (D * D) := mul_self_pos.mpr hD2.ne'
      let a' := scalePtQ a (denProdQ b * denProdQ c * denProdQ d)
      let b' := scalePtQ b (denProdQ a * denProdQ c * denProdQ d)
      let c' := scalePtQ c (denProdQ a * denProdQ b * denProdQ d)
      let d' := scalePtQ d (denProdQ a * denProdQ b * denProdQ c)
      obtain ⟨hux, huy⟩ := scalePtQ_sub_cast b a (denProdQ a * denProdQ c * denProdQ d)
        (denProdQ b * denProdQ c * denProdQ d) D (by dsimp only [D]; push_cast; ring)
        (by dsimp only [D]; push_cast; ring)
      obtain ⟨hvx, hvy⟩ := scalePtQ_sub_cast d c (denProdQ a * denProdQ b * denProdQ c)
        (denProdQ a * denProdQ b * denProdQ d) D (by dsimp only [D]; push_cast; ring)
        (by dsimp only [D]; push_cast; ring)
      obtain ⟨hwx, hwy⟩ := scalePtQ_sub_cast c a (denProdQ a * denProdQ b * denProdQ d)
        (denProdQ b * denProdQ c * denProdQ d) D (by dsimp only [D]; push_cast; ring)
        (by dsimp only [D]; push_cast; ring)
      obtain ⟨hdx, hdy⟩ := scalePtQ_sub_cast d a (denProdQ a * denProdQ b * denProdQ c)
        (denProdQ b * denProdQ c * denProdQ d) D (by dsimp only [D]; push_cast; ring)
        (by dsimp only [D]; push_cast; ring)
      set denomZ : ℤ := (b'.1 - a'.1) * (d'.2 - c'.2) - (b'.2 - a'.2) * (d'.1 - c'.1)
      set uxR : ℝ := (b.1 : ℝ) - a.1; set uyR : ℝ := (b.2 : ℝ) - a.2
      set vxR : ℝ := (d.1 : ℝ) - c.1; set vyR : ℝ := (d.2 : ℝ) - c.2
      set wxR : ℝ := (c.1 : ℝ) - a.1; set wyR : ℝ := (c.2 : ℝ) - a.2
      set denomR : ℝ := uxR * vyR - uyR * vxR
      have hdenom_cast : (denomZ : ℝ) = (D * D) * denomR := by
        dsimp only [denomZ, denomR, uxR, uyR, vxR, vyR]
        simp only [Int.cast_mul, Int.cast_sub]; rw [hux, huy, hvx, hvy]; ring
      by_cases hdenom : denomZ = 0
      · have hdenomR : denomR = 0 :=
          (mul_eq_zero.mp (hdenom_cast.symm.trans (by rw [hdenom, Int.cast_zero]))).resolve_left
            hD2.ne'
        rw [ite_eq_right (by simpa using hdenom), ite_eq_right (not_not.mpr hdenomR)]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        have hcast : ∀ x y : ℤ, (x ≠ y ↔ (x : ℝ) ≠ (y : ℝ)) ∧ (x ≤ y ↔ (x : ℝ) ≤ (y : ℝ)) :=
          fun x y ↦ ⟨Int.cast_inj.ne.symm, Int.cast_le.symm⟩
        rw [(hcast _ _).1, (hcast _ _).2, (hcast _ _).2]
        push_cast; rw [hux, huy, hwx, hwy, hdx, hdy]
        rw [show (D * uxR) * (D * wyR) - (D * uyR) * (D * wxR) =
              (D * D) * (uxR * wyR - uyR * wxR) by ring,
          show (D * uxR) * (D * wxR) + (D * uyR) * (D * wyR) =
              (D * D) * (uxR * wxR + uyR * wyR) by ring,
          show (D * uxR) * (D * ((d.1 : ℝ) - a.1)) + (D * uyR) * (D * ((d.2 : ℝ) - a.2)) =
              (D * D) * (uxR * (d.1 - a.1) + uyR * (d.2 - a.2)) by ring,
          show (D * uxR) * (D * uxR) + (D * uyR) * (D * uyR) =
              (D * D) * (uxR * uxR + uyR * uyR) by ring,
          ← mul_max_of_nonneg _ _ hD2.le, ← mul_min_of_nonneg _ _ hD2.le,
          mul_ne_zero_iff, and_iff_right hD2.ne', mul_nonpos_iff, mul_le_mul_iff_right₀ hD2]
        simp [not_le_of_gt hD2, hD2.le, or_assoc]
      · have hdenomR : denomR ≠ 0 := fun h ↦
          hdenom (Int.cast_inj.mp (hdenom_cast.trans (by rw [h, mul_zero, Int.cast_zero])))
        rw [ite_eq_left (by simpa using hdenom), ite_eq_left hdenomR]
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_and]
        have hlt : ∀ x y : ℤ, (x < y ↔ (x : ℝ) < (y : ℝ)) := fun x y ↦ Int.cast_lt.symm
        rw [hlt, hlt, hlt, hlt]; simp only [Int.cast_mul, Int.cast_sub, Int.cast_zero]
        rw [hux, huy, hvx, hvy, hwx, hwy]
        have hd_eq : (D * uxR) * (D * vyR) - (D * uyR) * (D * vxR) = D * D * denomR := by
          dsimp only [denomR]; ring
        rw [hd_eq,
          show (D * D * denomR) * ((D * wxR) * (D * vyR) - (D * wyR) * (D * vxR)) =
              ((D * D) * (D * D)) * (denomR * (wxR * vyR - wyR * vxR)) by ring,
          show (D * D * denomR) * ((D * wxR) * (D * uyR) - (D * wyR) * (D * uxR)) =
              ((D * D) * (D * D)) * (denomR * (wxR * uyR - wyR * uxR)) by ring,
          show (D * D * denomR) * (D * D * denomR) =
              ((D * D) * (D * D)) * (denomR * denomR) by ring,
          mul_pos_iff_of_pos_left hD4, mul_lt_mul_iff_right₀ hD4,
          mul_pos_iff_of_pos_left hD4, mul_lt_mul_iff_right₀ hD4]
        dsimp only [denomR]
        tauto

/-- Computable Boolean check verifying that `pos : Fin n → ℚ × ℚ` realizes a straight-line
planar drawing of the graph given by `adj : Fin n → Fin n → Bool`. -/
@[expose]
def isRationalStraightLinePlanar (n : ℕ) (adj : Fin n → Fin n → Bool)
    (pos : Fin n → ℚ × ℚ) : Bool :=
  let verts := List.finRange n
  let vertsInj := verts.all fun i ↦ verts.all fun j ↦ (i == j) || (pos i != pos j)
  let noVertexOnEdge := verts.all fun i ↦ verts.all fun j ↦
    !(adj i j) ||
      (verts.all fun k ↦ (k == i) || (k == j) || !(pointOnOpenSegQ (pos k) (pos i) (pos j)))
  let edgesDisjoint := verts.all fun i₁ ↦ verts.all fun j₁ ↦
    !(adj i₁ j₁) || (verts.all fun i₂ ↦ verts.all fun j₂ ↦
      !(adj i₂ j₂) || decide (s(i₁, j₁) = s(i₂, j₂)) ||
        openSegDisjointQ (pos i₁) (pos j₁) (pos i₂) (pos j₂))
  vertsInj && noVertexOnEdge && edgesDisjoint

/-- Any finite graph `G : SimpleGraph (Fin n)` passing
`PaperLib.SimpleGraph.isRationalStraightLinePlanar` is straight-line planar. -/
theorem isStraightLinePlanar_of_isRationalStraightLinePlanar {n : ℕ}
    (G : _root_.SimpleGraph (Fin n)) [DecidableRel G.Adj] (pos : Fin n → ℚ × ℚ)
    (h : isRationalStraightLinePlanar n (fun i j ↦ decide (G.Adj i j)) pos = true) :
    HasStraightLineDrawing G := by
  unfold isRationalStraightLinePlanar at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨hvinj, havoid⟩, hdisj⟩
  simp only [List.all_eq_true, List.mem_finRange, forall_true_left, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq, bne_iff_ne, decide_eq_true_eq, decide_eq_false_iff_not]
    at hvinj havoid hdisj
  refine isStraightLinePlanar_of_realCoords (fun i ↦ ((pos i).1, (pos i).2)) ?_ ?_ ?_
  · intro i j hij
    have hpos : pos i = pos j := Prod.ext (Rat.cast_inj.mp (congrArg Prod.fst hij))
      (Rat.cast_inj.mp (congrArg Prod.snd hij))
    exact (hvinj i j).resolve_right (not_not.mpr hpos)
  · intro u v huv w hwu hwv hmem
    rcases havoid u v with hnot | hk
    · exact hnot huv
    · rcases hk w with (rfl | rfl) | hfalse
      · exact (hwu rfl).elim
      · exact (hwv rfl).elim
      · exact absurd ((pointOnOpenSegQ_iff _ _ _).mpr hmem) (by simp [hfalse])
  · intro u v u' v' huv huv' hne
    rcases hdisj u v with hnot1 | h2
    · exact (hnot1 huv).elim
    · rcases h2 u' v' with hnot2 | h3
      · rcases hnot2 with hnot2 | heq
        · exact (hnot2 huv').elim
        · exact (hne heq).elim
      · exact (openSegDisjointQ_iff _ _ _ _).mp h3

/-- Any finite graph `G : SimpleGraph (Fin n)` passing
`PaperLib.SimpleGraph.isRationalStraightLinePlanar` is topologically planar. -/
theorem isTopologicallyPlanar_of_isRationalStraightLinePlanar {n : ℕ}
    (G : _root_.SimpleGraph (Fin n)) [DecidableRel G.Adj] (pos : Fin n → ℚ × ℚ)
    (h : isRationalStraightLinePlanar n (fun i j ↦ decide (G.Adj i j)) pos = true) :
    G.IsTopologicallyPlanar :=
  (isStraightLinePlanar_of_isRationalStraightLinePlanar G pos h).isTopologicallyPlanar

end RealAndRationalBridge

/-! ### 3. Edge Subdivision -/

section EdgeSubdivision

variable {V : Type*}

/-- Graph obtained from `G` by subdividing `{u, v}` with a new vertex `none : Option V`. -/
def subdivideEdgeGraph (G : _root_.SimpleGraph V) (u v : V) : _root_.SimpleGraph (Option V) where
  Adj
    | some x, some y => G.Adj x y ∧ s(x, y) ≠ s(u, v)
    | none, some y => y = u ∨ y = v
    | some x, none => x = u ∨ x = v
    | none, none => False
  symm := ⟨by
    rintro (_ | x) (_ | y) h
    · exact h
    · exact h
    · exact h
    · exact ⟨And.left h |>.symm, by rw [Sym2.eq_swap]; exact And.right h⟩⟩
  loopless := ⟨by
    rintro (_ | x) h
    · exact h
    · exact G.loopless.irrefl x (And.left h)⟩

/-- Adjacency between original vertices in `PaperLib.SimpleGraph.subdivideEdgeGraph`. -/
@[simp, grind =]
theorem subdivideEdgeGraph_adj_some_some (G : _root_.SimpleGraph V) (u v x y : V) :
    (subdivideEdgeGraph G u v).Adj (some x) (some y) ↔ G.Adj x y ∧ s(x, y) ≠ s(u, v) := Iff.rfl

/-- Adjacency from `none` to `some y` in `PaperLib.SimpleGraph.subdivideEdgeGraph`. -/
@[simp, grind =]
theorem subdivideEdgeGraph_adj_none_some (G : _root_.SimpleGraph V) (u v y : V) :
    (subdivideEdgeGraph G u v).Adj none (some y) ↔ y = u ∨ y = v := Iff.rfl

/-- Adjacency from `some x` to `none` in `PaperLib.SimpleGraph.subdivideEdgeGraph`. -/
@[simp, grind =]
theorem subdivideEdgeGraph_adj_some_none (G : _root_.SimpleGraph V) (u v x : V) :
    (subdivideEdgeGraph G u v).Adj (some x) none ↔ x = u ∨ x = v := Iff.rfl

/-- No loop at `none` in `PaperLib.SimpleGraph.subdivideEdgeGraph`. -/
@[grind =]
theorem subdivideEdgeGraph_adj_none_none (G : _root_.SimpleGraph V) (u v : V) :
    (subdivideEdgeGraph G u v).Adj none none ↔ False := Iff.rfl

instance instDecidableRelSubdivideEdgeGraphAdj (G : _root_.SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (u v : V) : DecidableRel (subdivideEdgeGraph G u v).Adj
  | some x, some y => inferInstanceAs (Decidable (G.Adj x y ∧ s(x, y) ≠ s(u, v)))
  | none, some y => inferInstanceAs (Decidable (y = u ∨ y = v))
  | some x, none => inferInstanceAs (Decidable (x = u ∨ x = v))
  | none, none => inferInstanceAs (Decidable False)

/-- Canonical graph isomorphism between `PaperLib.SimpleGraph.subdivideEdgeGraph G u v` on
`Option V` and `G.subdivideEdge s(u, v)` on `V ⊕ Unit`. -/
def subdivideEdgeGraphIso (G : _root_.SimpleGraph V) (u v : V) :
    subdivideEdgeGraph G u v ≃g G.subdivideEdge s(u, v) where
  toFun
    | some x => Sum.inl x
    | none => Sum.inr ()
  invFun
    | Sum.inl x => some x
    | Sum.inr () => none
  left_inv := by rintro (_ | x) <;> rfl
  right_inv := by rintro (x | _) <;> rfl
  map_rel_iff' := by rintro (_ | a) (_ | b) <;> simp [Sym2.mem_iff, eq_comm]

private lemma image_Ioo_symm_of_injective {x y : ℂ} {α : _root_.Path x y} (hα : Injective α) :
    α.symm '' Ioo 0 1 = α '' Ioo 0 1 := by
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (_root_.Path.injective_symm_iff.mpr hα),
    ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hα, _root_.Path.symm_range, pair_comm]

private lemma midpoint_mem_openSegment (a b : ℂ) : (a + b) / 2 ∈ openSegment ℝ a b := by
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [Complex.real_smul]; push_cast; ring

private lemma openSegment_midpoint_left_subset (a b : ℂ) :
    openSegment ℝ ((a + b) / 2) a ⊆ openSegment ℝ a b := by
  rintro z ⟨r₁, r₂, _, _, hr12, rfl⟩
  refine ⟨(1 + r₂) / 2, r₁ / 2, by positivity, by positivity, by linarith, ?_⟩
  rw [show r₁ = 1 - r₂ by linarith]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_ofNat]; ring

private lemma openSegment_midpoint_right_subset (a b : ℂ) :
    openSegment ℝ ((a + b) / 2) b ⊆ openSegment ℝ a b := by
  rw [add_comm a b, openSegment_symm ℝ a b]; exact openSegment_midpoint_left_subset b a

private lemma disjoint_openSegment_midpoint_halves {a b : ℂ} (hab : a ≠ b) :
    Disjoint (openSegment ℝ ((a + b) / 2) a) (openSegment ℝ ((a + b) / 2) b) := by
  rw [Set.disjoint_left]
  rintro _ ⟨r₁, r₂, _, _, hr12, rfl⟩ ⟨s₁, s₂, _, _, hs12, hcomb⟩
  have hdiff : ((r₂ + s₂) / 2 : ℝ) • (a - b) = 0 := by
    have h0 : r₁ • ((a + b) / 2) + r₂ • a - (s₁ • ((a + b) / 2) + s₂ • b) = 0 := by
      rw [hcomb, sub_self]
    have h1 : r₁ • ((a + b) / 2) + r₂ • a - (s₁ • ((a + b) / 2) + s₂ • b) =
        ((r₂ + s₂) / 2 : ℝ) • (a - b) := by
      rw [show r₁ = 1 - r₂ by linarith, show s₁ = 1 - s₂ by linarith]
      simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_ofNat]; ring
    exact h1 ▸ h0
  rcases smul_eq_zero.mp hdiff with hpos | hzero
  · linarith
  · exact hab (sub_eq_zero.mp hzero)

/-- Edge subdivision preserves straight-line planarity, placing the subdivision vertex `none` at
the Euclidean midpoint `(ν u + ν v) / 2`. -/
theorem isStraightLinePlanar_subdivideEdge {G : _root_.SimpleGraph V}
    (hG : HasStraightLineDrawing G) {u v : V} (huv : G.Adj u v) :
    HasStraightLineDrawing (subdivideEdgeGraph G u v) := by
  obtain ⟨ν, hD⟩ := hG
  let m : ℂ := (ν u + ν v) / 2; let ν' : Option V → ℂ := Option.elim' m ν
  have hm_ioo : m ∈ openSegment ℝ (ν u) (ν v) := midpoint_mem_openSegment (ν u) (ν v)
  have hm_ne : ∀ w : V, m ≠ ν w := fun w hmw ↦
    hD.vertex_notMem_image_Ioo huv w ((segment_image_Ioo_eq_openSegment (ν u) (ν v)).symm ▸
      hmw ▸ hm_ioo)
  have hsub_u : openSegment ℝ m (ν u) ⊆ openSegment ℝ (ν u) (ν v) :=
    openSegment_midpoint_left_subset (ν u) (ν v)
  have hsub_v : openSegment ℝ m (ν v) ⊆ openSegment ℝ (ν u) (ν v) :=
    openSegment_midpoint_right_subset (ν u) (ν v)
  have hdisj_halves : Disjoint (openSegment ℝ m (ν u)) (openSegment ℝ m (ν v)) :=
    disjoint_openSegment_midpoint_halves (hD.injective_vertex.ne huv.ne)
  have hedge_eq : ∀ {a b : Option V} (h : (subdivideEdgeGraph G u v).Adj a b),
      (∃ x : V, (x = u ∨ x = v) ∧ s(a, b) = s(none, some x) ∧
        openSegment ℝ (ν' a) (ν' b) = openSegment ℝ m (ν x)) ∨
      (∃ x y : V, G.Adj x y ∧ s(x, y) ≠ s(u, v) ∧ s(a, b) = s(some x, some y) ∧
        openSegment ℝ (ν' a) (ν' b) = openSegment ℝ (ν x) (ν y)) := by
    rintro (_ | a) (_ | b) h
    · exact absurd h id
    · exact Or.inl ⟨b, h, rfl, rfl⟩
    · exact Or.inl ⟨a, h, Sym2.eq_swap, openSegment_symm ℝ (ν a) m⟩
    · exact Or.inr ⟨a, b, h.1, h.2, rfl, rfl⟩
  refine isStraightLinePlanar_of_openSegment ν' ?_ ?_ ?_
  · rintro (_ | x) (_ | y) heq
    exacts [rfl, (hm_ne y heq).elim, (hm_ne x heq.symm).elim,
      congrArg some (hD.injective_vertex heq)]
  · intro a b hab w _ _ hmem
    rcases hedge_eq hab with ⟨x, hxu, _, hseg⟩ | ⟨x, y, hxy, hne, _, hseg⟩
    · rw [hseg] at hmem
      rcases w with _ | w
      · rcases hxu with rfl | rfl <;> exact left_notMem_openSegment_of_ne (hm_ne _) hmem
      · have hsub : openSegment ℝ m (ν x) ⊆ openSegment ℝ (ν u) (ν v) := by
          rcases hxu with rfl | rfl; exacts [hsub_u, hsub_v]
        exact hD.vertex_notMem_image_Ioo huv w
          ((segment_image_Ioo_eq_openSegment _ _).symm ▸ hsub hmem)
    · rw [hseg] at hmem
      rcases w with _ | w
      · exact Set.disjoint_left.mp (hD.disjoint_image_Ioo huv hxy hne.symm)
          ((segment_image_Ioo_eq_openSegment _ _).symm ▸ hm_ioo)
          ((segment_image_Ioo_eq_openSegment _ _).symm ▸ hmem)
      · exact hD.vertex_notMem_image_Ioo hxy w
          ((segment_image_Ioo_eq_openSegment _ _).symm ▸ hmem)
  · have hhalf_old : ∀ {x a b : V}, (x = u ∨ x = v) → G.Adj a b → s(a, b) ≠ s(u, v) →
        Disjoint (openSegment ℝ m (ν x)) (openSegment ℝ (ν a) (ν b)) := by
      intro x a b hx hab hne
      have hsub : openSegment ℝ m (ν x) ⊆ openSegment ℝ (ν u) (ν v) := by
        rcases hx with rfl | rfl; exacts [hsub_u, hsub_v]
      exact (hD.disjoint_image_Ioo huv hab hne.symm).mono
        (fun z hz ↦ (segment_image_Ioo_eq_openSegment _ _).symm ▸ hsub hz)
        (fun z hz ↦ (segment_image_Ioo_eq_openSegment _ _).symm ▸ hz)
    intro a b c d hab hcd hne
    rcases hedge_eq hab with ⟨x, hxu, hsab, hseg1⟩ | ⟨x, y, hxy, hne1, hsab, hseg1⟩ <;>
      rcases hedge_eq hcd with ⟨x', hx'u, hscd, hseg2⟩ | ⟨x', y', hxy', hne2, hscd, hseg2⟩
    · rw [hseg1, hseg2]
      rcases hxu with rfl | rfl <;> rcases hx'u with rfl | rfl
      · exact (hne (hsab.trans hscd.symm)).elim
      · exact hdisj_halves
      · exact hdisj_halves.symm
      · exact (hne (hsab.trans hscd.symm)).elim
    · rw [hseg1, hseg2]; exact hhalf_old hxu hxy' hne2
    · rw [hseg1, hseg2]; exact (hhalf_old hx'u hxy hne1).symm
    · rw [hseg1, hseg2]
      refine (hD.disjoint_image_Ioo hxy hxy' fun heq ↦ hne ?_).mono
        (fun z hz ↦ (segment_image_Ioo_eq_openSegment _ _).symm ▸ hz)
        (fun z hz ↦ (segment_image_Ioo_eq_openSegment _ _).symm ▸ hz)
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsab.trans hscd.symm
      · exact hsab.trans (Sym2.eq_swap.trans hscd.symm)

/-- Edge subdivision preserves topological planarity. -/
theorem isTopologicallyPlanar_subdivideEdge {G : _root_.SimpleGraph V}
    (hG : G.IsTopologicallyPlanar)
    {u v : V} (huv : G.Adj u v) : (subdivideEdgeGraph G u v).IsTopologicallyPlanar := by
  classical
  obtain ⟨ν, γ, hD⟩ := isTopologicallyPlanar_iff.mp hG
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let ν' : Option V → ℂ := Option.elim' (γ huv m) ν
  have hm_img : γ huv m ∈ γ huv '' Ioo (0 : unitInterval) 1 :=
    mem_image_of_mem _ ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩
  have hm_ne : ∀ w : V, γ huv m ≠ ν w := fun w hmw ↦
    hD.vertex_notMem_image_Ioo huv w (hmw ▸ hm_img)
  have hν'_inj : Injective ν' := by
    rintro (_ | x) (_ | y) heq
    exacts [rfl, (hm_ne y heq).elim, (hm_ne x heq.symm).elim,
      congrArg some (hD.injective_vertex heq)]
  have hm0_ne : m ≠ (0 : unitInterval) := fun h ↦ by
    have := congrArg Subtype.val h; norm_num [m] at this
  have hm1_ne : m ≠ (1 : unitInterval) := fun h ↦ by
    have := congrArg Subtype.val h; norm_num [m] at this
  let γu : _root_.Path (ν' none) (ν' (some u)) :=
    ((γ huv).subpath m 0).cast rfl (γ huv).source.symm
  let γv : _root_.Path (ν' none) (ν' (some v)) :=
    ((γ huv).subpath m 1).cast rfl (γ huv).target.symm
  have hγu_inj : Injective γu :=
    (_root_.Path.injective_subpath_iff (hD.injective_arc huv) m 0).mpr hm0_ne
  have hγv_inj : Injective γv :=
    (_root_.Path.injective_subpath_iff (hD.injective_arc huv) m 1).mpr hm1_ne
  have hm_notMem_u : ν' none ∉ γu '' Ioo (0 : unitInterval) 1 := fun ⟨t, ht, h⟩ ↦
    ht.1.ne' (Subtype.ext (congrArg Subtype.val (hγu_inj (h.trans γu.source.symm))))
  have hm_notMem_v : ν' none ∉ γv '' Ioo (0 : unitInterval) 1 := fun ⟨t, ht, h⟩ ↦
    ht.1.ne' (Subtype.ext (congrArg Subtype.val (hγv_inj (h.trans γv.source.symm))))
  have hγu_ioo : γu '' Ioo (0 : unitInterval) 1 ⊆ γ huv '' Ioo (0 : unitInterval) 1 := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨Icc.convexComb m 0 t, ⟨Subtype.mk_lt_mk.mpr ?_, Subtype.mk_lt_mk.mpr ?_⟩, rfl⟩
    · change (0 : ℝ) < (1 - (t : ℝ)) * (1 / 2 : ℝ) + (t : ℝ) * 0
      have ht1 : (t : ℝ) < 1 := ht.2; linarith
    · change (1 - (t : ℝ)) * (1 / 2 : ℝ) + (t : ℝ) * 0 < 1
      have ht0 : (0 : ℝ) < t := ht.1; linarith
  have hγv_ioo : γv '' Ioo (0 : unitInterval) 1 ⊆ γ huv '' Ioo (0 : unitInterval) 1 := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨Icc.convexComb m 1 t, ⟨Subtype.mk_lt_mk.mpr ?_, Subtype.mk_lt_mk.mpr ?_⟩, rfl⟩
    · change (0 : ℝ) < (1 - (t : ℝ)) * (1 / 2 : ℝ) + (t : ℝ) * 1
      have ht0 : (0 : ℝ) < t := ht.1; linarith
    · change (1 - (t : ℝ)) * (1 / 2 : ℝ) + (t : ℝ) * 1 < 1
      have ht1 : (t : ℝ) < 1 := ht.2; linarith
  have hγuv_disj : Disjoint (γu '' Ioo (0 : unitInterval) 1) (γv '' Ioo (0 : unitInterval) 1) := by
    rw [Set.disjoint_left]; rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    have heq := congrArg Subtype.val (hD.injective_arc huv hst)
    change (1 - (t : ℝ)) * (1 / 2 : ℝ) + (t : ℝ) * 1 =
      (1 - (s : ℝ)) * (1 / 2 : ℝ) + (s : ℝ) * 0 at heq
    have hs0 : (0 : ℝ) < s := hs.1; have ht0 : (0 : ℝ) < t := ht.1; linarith
  let γ' : ∀ ⦃a b : Option V⦄, (subdivideEdgeGraph G u v).Adj a b →
      _root_.Path (ν' a) (ν' b)
    | some x, some y, h =>
        (γ ((subdivideEdgeGraph_adj_some_some G u v x y).mp h).1).cast rfl rfl
    | none, some y, h =>
        if hyu : y = u then γu.cast rfl (by rw [hyu])
        else γv.cast rfl
          (by rw [((subdivideEdgeGraph_adj_none_some G u v y).mp h).resolve_left hyu])
    | some x, none, h =>
        if hxu : x = u then γu.symm.cast (by rw [hxu]) rfl
        else γv.symm.cast
          (by rw [((subdivideEdgeGraph_adj_some_none G u v x).mp h).resolve_left hxu]) rfl
    | none, none, h => False.elim h
  have hγ'_inj : ∀ ⦃a b : Option V⦄ (h : (subdivideEdgeGraph G u v).Adj a b), Injective (γ' h) := by
    rintro (_ | x) (_ | y) h
    · exact absurd h id
    · dsimp only [γ']; split_ifs <;> simp [hγu_inj, hγv_inj]
    · dsimp only [γ']; split_ifs <;> simp [hγu_inj, hγv_inj]
    · exact hD.injective_arc ((subdivideEdgeGraph_adj_some_some G u v x y).mp h).1
  have hγ'_ioo : ∀ {a b : Option V} (h : (subdivideEdgeGraph G u v).Adj a b),
      (∃ x : V, (x = u ∨ x = v) ∧ s(a, b) = s(none, some x) ∧
        (γ' h '' Ioo (0 : unitInterval) 1) = if x = u then
          γu '' Ioo (0 : unitInterval) 1 else γv '' Ioo (0 : unitInterval) 1) ∨
      (∃ (x y : V) (hxy : G.Adj x y), s(x, y) ≠ s(u, v) ∧ s(a, b) = s(some x, some y) ∧
        (γ' h '' Ioo (0 : unitInterval) 1) = γ hxy '' Ioo (0 : unitInterval) 1) := by
    rintro (_ | a) (_ | b) h
    · exact absurd h id
    · refine Or.inl ⟨b, h, rfl, ?_⟩; dsimp only [γ']; split_ifs <;> simp
    · refine Or.inl ⟨a, h, Sym2.eq_swap, ?_⟩
      dsimp only [γ']; split_ifs
      · exact image_Ioo_symm_of_injective hγu_inj
      · exact image_Ioo_symm_of_injective hγv_inj
    · obtain ⟨hxy, hne⟩ := (subdivideEdgeGraph_adj_some_some G u v a b).mp h
      refine Or.inr ⟨a, b, hxy, hne, rfl, ?_⟩
      change ((γ hxy).cast rfl rfl) '' Ioo (0 : unitInterval) 1 = _
      rw [_root_.Path.cast_coe]
  refine IsPlanarDrawing.of_unsymmetrized hν'_inj γ' hγ'_inj ?_ ?_
  · intro a b hab w hmem
    rcases hγ'_ioo hab with ⟨_, _, _, himg⟩ | ⟨x, y, hxy, hne, _, himg⟩
    · rw [himg] at hmem
      rcases w with _ | w
      · split_ifs at hmem; exacts [hm_notMem_u hmem, hm_notMem_v hmem]
      · refine hD.vertex_notMem_image_Ioo huv w ?_
        split_ifs at hmem; exacts [hγu_ioo hmem, hγv_ioo hmem]
    · rw [himg] at hmem
      rcases w with _ | w
      · exact Set.disjoint_left.mp (hD.disjoint_image_Ioo huv hxy hne.symm) hm_img hmem
      · exact hD.vertex_notMem_image_Ioo hxy w hmem
  · have hhalf_old : ∀ {x a' b' : V} (hxy : G.Adj a' b'), s(a', b') ≠ s(u, v) →
        Disjoint (if x = u then γu '' Ioo (0 : unitInterval) 1 else γv '' Ioo (0 : unitInterval) 1)
          (γ hxy '' Ioo (0 : unitInterval) 1) := by
      intro x a' b' hxy hne
      refine (hD.disjoint_image_Ioo huv hxy hne.symm).mono_left ?_
      split_ifs; exacts [hγu_ioo, hγv_ioo]
    intro a b c d hab hcd hne
    rcases hγ'_ioo hab with ⟨x, hxu, hs1, himg1⟩ | ⟨x, y, hxy, hne1, hs1, himg1⟩ <;>
      rcases hγ'_ioo hcd with ⟨x', hx'u, hs2, himg2⟩ | ⟨x', y', hxy', hne2, hs2, himg2⟩
    · rw [himg1, himg2]
      rcases hxu with rfl | rfl <;> rcases hx'u with rfl | rfl
      · exact (hne (hs1.trans hs2.symm)).elim
      · simpa [huv.ne.symm] using hγuv_disj
      · simpa [huv.ne.symm] using hγuv_disj.symm
      · exact (hne (hs1.trans hs2.symm)).elim
    · rw [himg1, himg2]; exact hhalf_old hxy' hne2
    · rw [himg1, himg2]; exact (hhalf_old hxy hne1).symm
    · rw [himg1, himg2]
      refine hD.disjoint_image_Ioo hxy hxy' fun heq ↦ hne ?_
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hs1.trans hs2.symm
      · exact hs1.trans (Sym2.eq_swap.trans hs2.symm)

/-- Subdivision of `{u, v}` on `V ⊕ Unit` preserves straight-line planarity. -/
theorem isStraightLinePlanar_subdivideEdge_sumUnit {G : _root_.SimpleGraph V}
    (hG : HasStraightLineDrawing G) {u v : V} (huv : G.Adj u v) :
    HasStraightLineDrawing (G.subdivideEdge s(u, v)) :=
  (isStraightLinePlanar_iff_of_iso (subdivideEdgeGraphIso G u v)).mp
    (isStraightLinePlanar_subdivideEdge hG huv)

/-- Subdivision of `{u, v}` on `V ⊕ Unit` preserves topological planarity. -/
theorem isTopologicallyPlanar_subdivideEdge_sumUnit {G : _root_.SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) {u v : V} (huv : G.Adj u v) :
    (G.subdivideEdge s(u, v)).IsTopologicallyPlanar :=
  (subdivideEdgeGraphIso G u v).isTopologicallyPlanar_iff.mp
    (isTopologicallyPlanar_subdivideEdge hG huv)

end EdgeSubdivision

/-! ### 4. Internal Non-Vacuity Witness -/

section Witnesses

private def k4RatPos : Fin 4 → ℚ × ℚ
  | 0 => (0, 0)
  | 1 => (3, 0)
  | 2 => (0, 3)
  | 3 => (1, 1)

private theorem isRationalStraightLinePlanar_k4RatPos :
    isRationalStraightLinePlanar 4
      (fun i j ↦ decide ((completeGraph (Fin 4)).Adj i j)) k4RatPos = true := by
  decide

example : HasStraightLineDrawing (subdivideEdgeGraph (completeGraph (Fin 4)) 0 1) := by
  have hk4 : HasStraightLineDrawing (completeGraph (Fin 4)) :=
    isStraightLinePlanar_of_isRationalStraightLinePlanar (completeGraph (Fin 4)) k4RatPos
      isRationalStraightLinePlanar_k4RatPos
  have hadj : (completeGraph (Fin 4)).Adj (0 : Fin 4) 1 := by decide
  exact isStraightLinePlanar_subdivideEdge hk4 hadj

end Witnesses

end SimpleGraph

end PaperLib

end
