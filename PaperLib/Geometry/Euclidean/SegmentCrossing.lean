/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Sym
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import PaperLib.Geometry.Euclidean.CrescentConfiguration
public import PaperLib.Geometry.Euclidean.PointVisibility.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Straight-Line Segment Crossings and Van Leeuwen Line Monotonicity

Under standard Lean axioms, this module develops foundational planar discrete-geometry API on
`EuclideanSpace ℝ (Fin 2)` for straight-line segment crossings, affine line-segment crossings,
and Van Leeuwen's line-crossing monotonicity and potential-drop formulas under uncrossing.

## Main definitions

* `PaperLib.EuclideanGeometry.pt2`: coordinate constructor `(x, y)` in
  `EuclideanSpace ℝ (Fin 2)`.
* `PaperLib.EuclideanGeometry.cross2D`: standard two-dimensional alternating bilinear determinant
  `u 0 * v 1 - u 1 * v 0`.
* `PaperLib.EuclideanGeometry.segClosed`, `PaperLib.EuclideanGeometry.segOpen`,
  `PaperLib.EuclideanGeometry.segLine`: closed segment, open segment, and spanned affine line of
  an unordered endpoint pair `Sym2 (EuclideanSpace ℝ (Fin 2))`.
* `PaperLib.EuclideanGeometry.SegmentsCross`: proper interior crossing of two unordered planar
  segments (unique intersection point distinct from all endpoints).
* `PaperLib.EuclideanGeometry.LineCrossesSegment`: proper interior crossing of an affine line and
  an unordered planar segment.

## Main results

* `PaperLib.EuclideanGeometry.inAffineGeneralPosition_fin_two_iff_cross2D_ne_zero`: planar general
  position (`EuclideanSpace.InAffineGeneralPosition`) is equivalent to nonvanishing of `cross2D`
  on all pairwise distinct triples.
* `PaperLib.EuclideanGeometry.segmentsCross_mk_iff_cross2D`,
  `PaperLib.EuclideanGeometry.lineCrossesSegment_line_iff_cross2D`: algebraic opposite-side
  determinant characterizations of proper segment-segment and line-segment crossings.
* `PaperLib.EuclideanGeometry.vanLeeuwen_line_drop_nonneg`,
  `PaperLib.EuclideanGeometry.vanLeeuwen_line_drop_eq_two_of_strictSep`,
  `PaperLib.EuclideanGeometry.vanLeeuwen_line_drop_eq_one_of_critical`,
  `PaperLib.EuclideanGeometry.vanLeeuwen_line_drop_diag_left`,
  `PaperLib.EuclideanGeometry.vanLeeuwen_line_drop_diag_right`: Van Leeuwen's line-crossing
  monotonicity and exact potential-drop formulas when uncrossing a pair of crossing segments.

## References

* M. de Berg, O. Cheong, M. van Kreveld, and M. Overmars, *Computational Geometry: Algorithms and
  Applications*, 3rd ed., Springer, 2008, ISBN 978-3-540-77973-5 (Chapters 1–2).
* J. van Leeuwen and A. A. Schoone, *Untangling a traveling salesman tour in the plane*, in
  *Proceedings of the 7th Conference on Graphtheoretic Concepts in Computer Science (WG '81)*,
  Carl Hanser Verlag, 1981, pp. 87–98.
* Guilherme D. da Fonseca, Yan Gerard, Bastien Rivier, *On the Longest Flip Sequence to Untangle
  Segments in the Plane*, arXiv:2210.12036 (2022) (source licensed under CC BY 4.0).

## Tags

computational geometry, segment crossing, general position, line potential
-/

public section

open scoped Affine RealInnerProductSpace Sym2

namespace PaperLib.EuclideanGeometry

/-! ### Planar coordinates and two-dimensional cross product -/

/-- Construct the point `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp]
theorem pt2_apply_zero (x y : ℝ) : pt2 x y 0 = x := by rfl

@[simp]
theorem pt2_apply_one (x y : ℝ) : pt2 x y 1 = y := by rfl

@[simp]
theorem pt2_eta (p : EuclideanSpace ℝ (Fin 2)) : pt2 (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem pt2_zero : pt2 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem add_pt2 (x₁ y₁ x₂ y₂ : ℝ) :
    pt2 x₁ y₁ + pt2 x₂ y₂ = pt2 (x₁ + x₂) (y₁ + y₂) := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem sub_pt2 (x₁ y₁ x₂ y₂ : ℝ) :
    pt2 x₁ y₁ - pt2 x₂ y₂ = pt2 (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem neg_pt2 (x y : ℝ) : -pt2 x y = pt2 (-x) (-y) := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem smul_pt2 (c x y : ℝ) : c • pt2 x y = pt2 (c * x) (c * y) := by
  ext i
  fin_cases i <;> rfl

/-- Standard basis expansion of a planar vector in terms of `pt2 1 0` and `pt2 0 1`. -/
theorem eq_coord_smul_pt2 (w : EuclideanSpace ℝ (Fin 2)) :
    w = w 0 • pt2 1 0 + w 1 • pt2 0 1 := by
  rw [smul_pt2, smul_pt2, add_pt2]
  simp

/-- Coordinate extensionality in `EuclideanSpace ℝ (Fin 2)`. -/
theorem ext_fin_two {p q : EuclideanSpace ℝ (Fin 2)} :
    p = q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  refine ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  ext i
  fin_cases i <;> assumption

/-- Squared Euclidean distance formula in `EuclideanSpace ℝ (Fin 2)`. -/
theorem dist_sq_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- Two-dimensional determinant (signed parallelogram area) `u 0 * v 1 - u 1 * v 0` on
`EuclideanSpace ℝ (Fin 2)`. -/
def cross2D (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

@[simp]
theorem cross2D_pt2 (x₁ y₁ x₂ y₂ : ℝ) :
    cross2D (pt2 x₁ y₁) (pt2 x₂ y₂) = x₁ * y₂ - y₁ * x₂ := by rfl

/-- Cyclic invariance of `cross2D` on difference vectors `(b - a)` and `(c - a)`. -/
theorem cross2D_sub_cycle (a b c : EuclideanSpace ℝ (Fin 2)) :
    cross2D (b - a) (c - a) = cross2D (c - b) (a - b) := by
  simp only [cross2D, PiLp.sub_apply]
  ring

/-- Polarized determinant identity relating `cross2D w₁ w₂` to projections against a reference
vector `n : EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_sq_mul_cross2D_eq (n w₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    (n 0 ^ 2 + n 1 ^ 2) * cross2D w₁ w₂ =
      (n 0 * w₁ 0 + n 1 * w₁ 1) * cross2D n w₂ -
        (n 0 * w₂ 0 + n 1 * w₂ 1) * cross2D n w₁ := by
  simp only [cross2D]
  ring

@[simp]
theorem cross2D_self (u : EuclideanSpace ℝ (Fin 2)) : cross2D u u = 0 := by
  simp only [cross2D]
  ring

/-- Anticommutativity of `cross2D`. -/
theorem cross2D_anticomm (u v : EuclideanSpace ℝ (Fin 2)) :
    cross2D u v = -cross2D v u := by
  simp only [cross2D]
  ring

@[simp]
theorem cross2D_zero_left (v : EuclideanSpace ℝ (Fin 2)) : cross2D 0 v = 0 := by
  simp [cross2D]

@[simp]
theorem cross2D_zero_right (u : EuclideanSpace ℝ (Fin 2)) : cross2D u 0 = 0 := by
  simp [cross2D]

/-- Additivity of `cross2D` in its first argument. -/
theorem cross2D_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    cross2D (u₁ + u₂) v = cross2D u₁ v + cross2D u₂ v := by
  simp only [cross2D, PiLp.add_apply]
  ring

/-- Additivity of `cross2D` in its second argument. -/
theorem cross2D_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    cross2D u (v₁ + v₂) = cross2D u v₁ + cross2D u v₂ := by
  simp only [cross2D, PiLp.add_apply]
  ring

/-- Subtraction linearity of `cross2D` in its first argument. -/
theorem cross2D_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    cross2D (u₁ - u₂) v = cross2D u₁ v - cross2D u₂ v := by
  simp only [cross2D, PiLp.sub_apply]
  ring

/-- Subtraction linearity of `cross2D` in its second argument. -/
theorem cross2D_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    cross2D u (v₁ - v₂) = cross2D u v₁ - cross2D u v₂ := by
  simp only [cross2D, PiLp.sub_apply]
  ring

/-- Scalar homogeneity of `cross2D` in its first argument. -/
theorem cross2D_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    cross2D (c • u) v = c * cross2D u v := by
  simp only [cross2D, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Scalar homogeneity of `cross2D` in its second argument. -/
theorem cross2D_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    cross2D u (c • v) = c * cross2D u v := by
  simp only [cross2D, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Two-dimensional Cramer identity expressing `cross2D u v • w` in terms of `u` and `v`. -/
theorem cross2D_cramer (u v w : EuclideanSpace ℝ (Fin 2)) :
    cross2D u v • w = cross2D w v • u + cross2D u w • v := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, cross2D, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul] <;> ring

/-- Continuity of `cross2D` on `(EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))`. -/
@[fun_prop]
theorem continuous_cross2D :
    Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      cross2D p.1 p.2 := by
  unfold cross2D
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  exact ((h0.comp continuous_fst).mul (h1.comp continuous_snd)).sub
    ((h1.comp continuous_fst).mul (h0.comp continuous_snd))

/-! ### Planar general position, affine lines, and convex-position point sets -/

/-- A subset `S ⊆ ℝ²` is in affine general position (`EuclideanSpace.InAffineGeneralPosition S`)
if and only if `cross2D (q - p) (r - p) ≠ 0` for every triple of pairwise distinct points in `S`. -/
theorem inAffineGeneralPosition_fin_two_iff_cross2D_ne_zero
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace.InAffineGeneralPosition S ↔
      ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → cross2D (q - p) (r - p) ≠ 0 := by
  classical
  rw [EuclideanSpace.inAffineGeneralPosition_iff_not_exists_hyperplane]
  constructor
  · intro hno p hp q hq r hr hpq hpr hqr hzero
    apply hno
    let v : EuclideanSpace ℝ (Fin 2) := pt2 (-(q 1 - p 1)) (q 0 - p 0)
    have hv : v ≠ 0 := by
      intro hv0
      apply hpq
      rw [ext_fin_two]
      have h0 : v 0 = 0 := by rw [hv0]; rfl
      have h1 : v 1 = 0 := by rw [hv0]; rfl
      simp only [v, pt2_apply_zero, pt2_apply_one] at h0 h1
      exact ⟨by linarith, by linarith⟩
    refine ⟨v, hv, inner ℝ v p, {p, q, r}, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]), Finset.card_pair hqr]
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      have hinner : ∀ y : EuclideanSpace ℝ (Fin 2),
          inner ℝ v y = -(q 1 - p 1) * y 0 + (q 0 - p 0) * y 1 := fun y ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
        simp only [v, pt2_apply_zero, pt2_apply_one]
        ring
      rcases hx with rfl | rfl | rfl
      · rfl
      · rw [hinner, hinner]; ring
      · rw [hinner, hinner]
        simp only [cross2D, PiLp.sub_apply] at hzero
        linarith
  · rintro hcross ⟨v, hv, c, T, hTS, hcard, hT⟩
    rw [Finset.card_eq_three] at hcard
    rcases hcard with ⟨p, q, r, hpq, hpr, hqr, rfl⟩
    have hpS : p ∈ S := hTS (by simp)
    have hqS : q ∈ S := hTS (by simp)
    have hrS : r ∈ S := hTS (by simp)
    have hinner : ∀ y : EuclideanSpace ℝ (Fin 2),
        inner ℝ v y = v 0 * y 0 + v 1 * y 1 := fun y ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
      ring
    have hp_eq := hT p (by simp)
    have hq_eq := hT q (by simp)
    have hr_eq := hT r (by simp)
    rw [hinner] at hp_eq hq_eq hr_eq
    have hqp : v 0 * (q 0 - p 0) + v 1 * (q 1 - p 1) = 0 := by linarith
    have hrp : v 0 * (r 0 - p 0) + v 1 * (r 1 - p 1) = 0 := by linarith
    have hcr : cross2D (q - p) (r - p) = 0 := by
      simp only [cross2D, PiLp.sub_apply]
      have hid0 : v 0 * ((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)) =
          (r 1 - p 1) * (v 0 * (q 0 - p 0) + v 1 * (q 1 - p 1)) -
            (q 1 - p 1) * (v 0 * (r 0 - p 0) + v 1 * (r 1 - p 1)) := by ring
      have hid1 : v 1 * ((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)) =
          (q 0 - p 0) * (v 0 * (r 0 - p 0) + v 1 * (r 1 - p 1)) -
            (r 0 - p 0) * (v 0 * (q 0 - p 0) + v 1 * (q 1 - p 1)) := by ring
      rw [hqp, hrp, mul_zero, mul_zero, sub_zero] at hid0 hid1
      by_cases hv0 : v 0 = 0
      · have hv1 : v 1 ≠ 0 := fun hv1 ↦ hv (ext_fin_two.mpr ⟨hv0, hv1⟩)
        exact (mul_eq_zero.mp hid1).resolve_left hv1
      · exact (mul_eq_zero.mp hid0).resolve_left hv0
    exact hcross p hpS q hqS r hrS hpq hpr hqr hcr

/-- For distinct planar points `u ≠ v`, a point `x` belongs to the affine line `line[ℝ, u, v]`
if and only if `cross2D (v - u) (x - u) = 0`. -/
theorem mem_line_iff_cross2D_eq_zero {u v x : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v) :
    x ∈ line[ℝ, u, v] ↔ cross2D (v - u) (x - u) = 0 := by
  conv_lhs => rw [← vsub_vadd x u, vadd_left_mem_affineSpan_pair]
  simp only [vsub_eq_sub]
  constructor
  · rintro ⟨r, hr⟩
    rw [← hr, cross2D_smul_right, cross2D_self, mul_zero]
  · intro hcr
    simp only [cross2D, PiLp.sub_apply] at hcr
    by_cases h0 : v 0 - u 0 ≠ 0
    · refine ⟨(x 0 - u 0) / (v 0 - u 0), ?_⟩
      rw [ext_fin_two]
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      refine ⟨by field_simp [h0], ?_⟩
      field_simp [h0]
      linarith
    · push Not at h0
      have h1 : v 1 - u 1 ≠ 0 := by
        intro h1
        apply huv
        rw [ext_fin_two]
        exact ⟨by linarith, by linarith⟩
      refine ⟨(x 1 - u 1) / (v 1 - u 1), ?_⟩
      rw [ext_fin_two]
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      refine ⟨?_, by field_simp [h1]⟩
      field_simp [h1]
      linarith

/-- On a planar point set `S` in affine general position, two pairs of distinct points span the
same affine line if and only if they have the same unordered pair of endpoints. -/
theorem line_eq_line_iff_pair_eq_of_inAffineGeneralPosition
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : EuclideanSpace.InAffineGeneralPosition S)
    {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : u₁ ∈ S) (hv₁ : v₁ ∈ S) (hu₂ : u₂ ∈ S) (hv₂ : v₂ ∈ S)
    (hne₁ : u₁ ≠ v₁) (hne₂ : u₂ ≠ v₂) :
    line[ℝ, u₁, v₁] = line[ℝ, u₂, v₂] ↔ s(u₁, v₁) = s(u₂, v₂) := by
  have hgp := (inAffineGeneralPosition_fin_two_iff_cross2D_ne_zero S).mp hS
  constructor
  · intro hline
    have hu₂_mem : u₂ ∈ line[ℝ, u₁, v₁] := by
      rw [hline]
      exact left_mem_affineSpan_pair ℝ u₂ v₂
    have hv₂_mem : v₂ ∈ line[ℝ, u₁, v₁] := by
      rw [hline]
      exact right_mem_affineSpan_pair ℝ u₂ v₂
    rw [mem_line_iff_cross2D_eq_zero hne₁] at hu₂_mem hv₂_mem
    have hu₂_eq : u₂ = u₁ ∨ u₂ = v₁ := by
      by_contra hnot
      push Not at hnot
      exact hgp u₁ hu₁ v₁ hv₁ u₂ hu₂ hne₁ hnot.1.symm hnot.2.symm hu₂_mem
    have hv₂_eq : v₂ = u₁ ∨ v₂ = v₁ := by
      by_contra hnot
      push Not at hnot
      exact hgp u₁ hu₁ v₁ hv₁ v₂ hv₂ hne₁ hnot.1.symm hnot.2.symm hv₂_mem
    rcases hu₂_eq with rfl | rfl <;> rcases hv₂_eq with rfl | rfl
    · exact absurd rfl hne₂
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hne₂
  · intro hsym
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact AffineSubspace.affineSpan_pair_comm

/-- For every cardinality `N : ℕ`, there exists a finite planar point set `P` of cardinality `N`
in convex position (`_root_.EuclideanGeometry.IsInConvexPosition P`) and simultaneously in affine
general position (`EuclideanSpace.InAffineGeneralPosition (P : Set _)`). -/
theorem exists_finset_card_isInConvexPosition (N : ℕ) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = N ∧ _root_.EuclideanGeometry.IsInConvexPosition P ∧
        EuclideanSpace.InAffineGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let f : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ pt2 (k : ℝ) ((k : ℝ) ^ 2)
  have hinj : Function.Injective f := by
    intro a b hab
    have h0 : (a : ℝ) = (b : ℝ) := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hab
    exact Nat.cast_injective h0
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := (Finset.range N).image f
  have hcard : P.card = N := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hconv : _root_.EuclideanGeometry.IsInConvexPosition P := by
    rw [_root_.EuclideanGeometry.isInConvexPosition_iff]
    rintro x hxP hxconv
    rcases Finset.mem_image.mp hxP with ⟨k, _, rfl⟩
    let H : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | (f k) 1 - 2 * (k : ℝ) * (f k) 0 < p 1 - 2 * (k : ℝ) * p 0}
    have hconvH : Convex ℝ H := by
      intro x hx y hy a b ha hb hab
      change (f k) 1 - 2 * (k : ℝ) * (f k) 0 < _ at hx hy ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hcomb : a * ((f k) 1 - 2 * (k : ℝ) * (f k) 0) +
          b * ((f k) 1 - 2 * (k : ℝ) * (f k) 0) =
          (f k) 1 - 2 * (k : ℝ) * (f k) 0 := by
        calc a * ((f k) 1 - 2 * (k : ℝ) * (f k) 0) +
              b * ((f k) 1 - 2 * (k : ℝ) * (f k) 0)
            = (a + b) * ((f k) 1 - 2 * (k : ℝ) * (f k) 0) := by ring
          _ = (f k) 1 - 2 * (k : ℝ) * (f k) 0 := by rw [hab, one_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        linarith
      · have hb_le : b * ((f k) 1 - 2 * (k : ℝ) * (f k) 0) ≤
            b * (y 1 - 2 * (k : ℝ) * y 0) := mul_le_mul_of_nonneg_left hy.le hb
        have ha_lt : a * ((f k) 1 - 2 * (k : ℝ) * (f k) 0) <
            a * (x 1 - 2 * (k : ℝ) * x 0) := mul_lt_mul_of_pos_left hx ha_pos
        linarith
    have hsub : (P : Set (EuclideanSpace ℝ (Fin 2))) \ {f k} ⊆ H := by
      rintro y ⟨hyP, hyne⟩
      rcases Finset.mem_image.mp hyP with ⟨m, _, rfl⟩
      have hmk : (m : ℝ) ≠ (k : ℝ) := fun heq ↦ hyne (congrArg f (Nat.cast_injective heq))
      have hsq : 0 < ((m : ℝ) - (k : ℝ)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hmk)
      change (f k) 1 - 2 * (k : ℝ) * (f k) 0 < (f m) 1 - 2 * (k : ℝ) * (f m) 0
      simp only [f, pt2_apply_zero, pt2_apply_one]
      nlinarith
    have hmemH : f k ∈ H := convexHull_min hsub hconvH hxconv
    exact lt_irrefl ((f k) 1 - 2 * (k : ℝ) * (f k) 0) hmemH
  have hgp : EuclideanSpace.InAffineGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [inAffineGeneralPosition_fin_two_iff_cross2D_ne_zero]
    intro p hp q hq r hr hpq hpr hqr hcr
    rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨b, _, rfl⟩
    rcases Finset.mem_image.mp hr with ⟨c, _, rfl⟩
    have hab : (a : ℝ) ≠ (b : ℝ) := fun h ↦ hpq (congrArg f (Nat.cast_injective h))
    have hac : (a : ℝ) ≠ (c : ℝ) := fun h ↦ hpr (congrArg f (Nat.cast_injective h))
    have hbc : (b : ℝ) ≠ (c : ℝ) := fun h ↦ hqr (congrArg f (Nat.cast_injective h))
    simp only [f, cross2D, PiLp.sub_apply, pt2_apply_zero, pt2_apply_one] at hcr
    have hvand : ((b : ℝ) - a) * ((c : ℝ) - a) * ((c : ℝ) - b) = 0 := by linarith
    rcases mul_eq_zero.mp hvand with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact hab (by linarith)
      · exact hac (by linarith)
    · exact hbc (by linarith)
  exact ⟨P, hcard, hconv, hgp⟩

/-! ### Unordered segments, proper segment crossings, and line-segment crossings -/

/-- Closed Euclidean segment spanned by an unordered endpoint pair
`s : Sym2 (EuclideanSpace ℝ (Fin 2))`. -/
def segClosed (s : Sym2 (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Sym2.lift ⟨fun a b ↦ segment ℝ a b, fun a b ↦ segment_symm ℝ a b⟩ s

/-- Open Euclidean segment spanned by an unordered endpoint pair
`s : Sym2 (EuclideanSpace ℝ (Fin 2))`. -/
def segOpen (s : Sym2 (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Sym2.lift ⟨fun a b ↦ openSegment ℝ a b, fun a b ↦ openSegment_symm ℝ a b⟩ s

/-- Affine line spanned by an unordered endpoint pair `s : Sym2 (EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def segLine (s : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Sym2.lift ⟨fun a b ↦ line[ℝ, a, b], fun _ _ ↦ AffineSubspace.affineSpan_pair_comm⟩ s

@[simp]
theorem segClosed_mk (a b : EuclideanSpace ℝ (Fin 2)) :
    segClosed s(a, b) = segment ℝ a b := by rfl

@[simp]
theorem segOpen_mk (a b : EuclideanSpace ℝ (Fin 2)) :
    segOpen s(a, b) = openSegment ℝ a b := by rfl

@[simp]
theorem segLine_mk (a b : EuclideanSpace ℝ (Fin 2)) :
    segLine s(a, b) = line[ℝ, a, b] := by rfl

/-- Two unordered planar segments `s₁` and `s₂` properly **cross** if both are nondegenerate
(`¬ IsDiag`) and their closed segments intersect in a single point `x` that is not an endpoint of
either `s₁` or `s₂`. -/
def SegmentsCross (s₁ s₂ : Sym2 (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ¬ s₁.IsDiag ∧ ¬ s₂.IsDiag ∧
    ∃ x : EuclideanSpace ℝ (Fin 2),
      segClosed s₁ ∩ segClosed s₂ = {x} ∧
        x ∉ (s₁ : Set (EuclideanSpace ℝ (Fin 2))) ∧
        x ∉ (s₂ : Set (EuclideanSpace ℝ (Fin 2)))

/-- First nondegeneracy projection of `SegmentsCross`. -/
theorem SegmentsCross.not_isDiag_left {s₁ s₂ : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (h : SegmentsCross s₁ s₂) : ¬ s₁.IsDiag := h.1

/-- Second nondegeneracy projection of `SegmentsCross`. -/
theorem SegmentsCross.not_isDiag_right {s₁ s₂ : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (h : SegmentsCross s₁ s₂) : ¬ s₂.IsDiag := h.2.1

/-- Symmetry of proper segment crossing. -/
theorem SegmentsCross.symm {s₁ s₂ : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (h : SegmentsCross s₁ s₂) : SegmentsCross s₂ s₁ := by
  rcases h with ⟨h1, h2, x, hinter, hx1, hx2⟩
  exact ⟨h2, h1, x, by rwa [Set.inter_comm], hx2, hx1⟩

/-- Commutativity equivalence for `SegmentsCross`. -/
theorem segmentsCross_comm {s₁ s₂ : Sym2 (EuclideanSpace ℝ (Fin 2))} :
    SegmentsCross s₁ s₂ ↔ SegmentsCross s₂ s₁ :=
  ⟨SegmentsCross.symm, SegmentsCross.symm⟩

/-- No planar segment crosses itself. -/
@[simp]
theorem not_segmentsCross_self (s : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    ¬ SegmentsCross s s := by
  induction s using Sym2.ind with
  | _ a b =>
    rintro ⟨_, _, x, hinter, hx, _⟩
    rw [segClosed_mk, Set.inter_self] at hinter
    have ha : a ∈ ({x} : Set (EuclideanSpace ℝ (Fin 2))) := hinter ▸ left_mem_segment ℝ a b
    rw [Set.mem_singleton_iff] at ha
    exact hx (by simp [ha.symm])

/-- Crossing segments are distinct. -/
theorem SegmentsCross.ne {s₁ s₂ : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (h : SegmentsCross s₁ s₂) : s₁ ≠ s₂ := by
  rintro rfl
  exact not_segmentsCross_self s₁ h

/-- Every pair of crossing segments intersects at a unique point belonging to both open segments. -/
theorem SegmentsCross.exists_inter_openSegment {s₁ s₂ : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (h : SegmentsCross s₁ s₂) :
    ∃ x : EuclideanSpace ℝ (Fin 2),
      x ∈ segOpen s₁ ∧ x ∈ segOpen s₂ ∧ segClosed s₁ ∩ segClosed s₂ = {x} := by
  induction s₁ using Sym2.ind with
  | _ a b =>
    induction s₂ using Sym2.ind with
    | _ c d =>
      rcases h with ⟨_, _, x, hinter, hxs1, hxs2⟩
      have hx_mem : x ∈ segment ℝ a b ∩ segment ℝ c d := by
        rw [← segClosed_mk, ← segClosed_mk, hinter]
        exact Set.mem_singleton x
      have hxa : a ≠ x := fun h ↦ hxs1 (by simp [h])
      have hxb : b ≠ x := fun h ↦ hxs1 (by simp [h])
      have hxc : c ≠ x := fun h ↦ hxs2 (by simp [h])
      have hxd : d ≠ x := fun h ↦ hxs2 (by simp [h])
      exact ⟨x, mem_openSegment_of_ne_left_right hxa hxb hx_mem.1,
        mem_openSegment_of_ne_left_right hxc hxd hx_mem.2, hinter⟩

/-- Exact two-dimensional determinant (`cross2D`) characterization of proper segment crossing:
`s(a, b)` and `s(c, d)` properly cross if and only if `c, d` lie strictly on opposite sides of the
line `ab` and `a, b` lie strictly on opposite sides of the line `cd`. -/
theorem segmentsCross_mk_iff_cross2D {a b c d : EuclideanSpace ℝ (Fin 2)} :
    SegmentsCross s(a, b) s(c, d) ↔
      cross2D (b - a) (c - a) * cross2D (b - a) (d - a) < 0 ∧
        cross2D (d - c) (a - c) * cross2D (d - c) (b - c) < 0 := by
  constructor
  · intro h
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using h.1
    have hcd : c ≠ d := by simpa [Sym2.mk_isDiag_iff] using h.2.1
    obtain ⟨x, hx1, hx2, hinter⟩ := h.exists_inter_openSegment
    rw [segOpen_mk, openSegment_eq_image] at hx1 hx2
    rcases hx1 with ⟨t, ⟨ht0, ht1⟩, htx⟩
    rcases hx2 with ⟨s, ⟨hs0, hs1⟩, hsx⟩
    dsimp only at htx hsx
    let uc := cross2D (b - a) (c - a)
    let ud := cross2D (b - a) (d - a)
    have hcomb1 : (1 - s) * uc + s * ud = 0 := by
      have hx_sub1 : x - a = t • (b - a) := by
        rw [← htx]
        ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hx_sub2 : x - a = (1 - s) • (c - a) + s • (d - a) := by
        rw [← hsx]
        ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have h0 : cross2D (b - a) (x - a) = 0 := by
        rw [hx_sub1, cross2D_smul_right, cross2D_self, mul_zero]
      rw [hx_sub2, cross2D_add_right, cross2D_smul_right, cross2D_smul_right] at h0
      exact h0
    have huc_ne : uc ≠ 0 := by
      intro huc0
      have hud0 : ud = 0 := by
        rw [huc0, mul_zero, zero_add] at hcomb1
        exact (mul_eq_zero.mp hcomb1).resolve_left hs0.ne'
      have hc_line : c ∈ line[ℝ, a, b] := (mem_line_iff_cross2D_eq_zero hab).mpr huc0
      have hd_line : d ∈ line[ℝ, a, b] := (mem_line_iff_cross2D_eq_zero hab).mpr hud0
      rw [← vsub_vadd c a, vadd_left_mem_affineSpan_pair] at hc_line
      rw [← vsub_vadd d a, vadd_left_mem_affineSpan_pair] at hd_line
      simp only [vsub_eq_sub] at hc_line hd_line
      rcases hc_line with ⟨α, hα⟩
      rcases hd_line with ⟨β, hβ⟩
      have hαβ : α ≠ β := by
        intro heq
        apply hcd
        calc c = (c - a) + a := (sub_add_cancel c a).symm
          _ = α • (b - a) + a := by rw [← hα]
          _ = β • (b - a) + a := by rw [heq]
          _ = (d - a) + a := by rw [hβ]
          _ = d := sub_add_cancel d a
      have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      have ht_eq : (1 - s) * α + s * β = t := by
        have hv : ((1 - s) * α + s * β) • (b - a) = t • (b - a) := by
          calc ((1 - s) * α + s * β) • (b - a)
              = (1 - s) • (α • (b - a)) + s • (β • (b - a)) := by
                  rw [add_smul, mul_smul, mul_smul]
            _ = (1 - s) • (c - a) + s • (d - a) := by rw [hα, hβ]
            _ = x - a := by
                  rw [← hsx]
                  ext i
                  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                  ring
            _ = t • (b - a) := by
                  rw [← htx]
                  ext i
                  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                  ring
        have hsub0 : ((1 - s) * α + s * β - t) • (b - a) = 0 := by
          rw [sub_smul, hv, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_right hba_ne)
      have hpos_abs : 0 < |β - α| := abs_pos.mpr (sub_ne_zero.mpr hαβ.symm)
      let δ : ℝ := min (min t (1 - t)) (min s (1 - s) * |β - α|) / 2
      have hδ_pos : 0 < δ := by
        have h1 : 0 < min t (1 - t) := lt_min ht0 (sub_pos.mpr ht1)
        have h2 : 0 < min s (1 - s) * |β - α| :=
          mul_pos (lt_min hs0 (sub_pos.mpr hs1)) hpos_abs
        exact half_pos (lt_min h1 h2)
      let t' : ℝ := t + δ
      let s' : ℝ := s + δ / (β - α)
      have ht'_mem : t' ∈ Set.Icc (0 : ℝ) 1 := by
        have hle : δ ≤ min t (1 - t) / 2 :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        have hlt1 : min t (1 - t) ≤ 1 - t := min_le_right _ _
        refine ⟨by linarith, by linarith⟩
      have hs'_mem : s' ∈ Set.Icc (0 : ℝ) 1 := by
        have hle : δ ≤ (min s (1 - s) * |β - α|) / 2 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        have habs : |δ / (β - α)| ≤ min s (1 - s) / 2 := by
          rw [abs_div, abs_of_pos hδ_pos, div_le_iff₀ hpos_abs]
          linarith
        have hlow := (abs_le.mp habs).1
        have hhigh := (abs_le.mp habs).2
        have hmins1 : min s (1 - s) ≤ s := min_le_left _ _
        have hmins2 : min s (1 - s) ≤ 1 - s := min_le_right _ _
        refine ⟨by dsimp [s']; linarith, by dsimp [s']; linarith⟩
      let y : EuclideanSpace ℝ (Fin 2) := (1 - t') • a + t' • b
      have hy1 : y ∈ segment ℝ a b := by
        rw [segment_eq_image]
        exact ⟨t', ht'_mem, rfl⟩
      have hy2 : y ∈ segment ℝ c d := by
        rw [segment_eq_image]
        refine ⟨s', hs'_mem, ?_⟩
        have hs'_comb : (1 - s') * α + s' * β = t' := by
          have hne : β - α ≠ 0 := sub_ne_zero.mpr hαβ.symm
          dsimp [s', t']
          calc (1 - (s + δ / (β - α))) * α + (s + δ / (β - α)) * β
              = ((1 - s) * α + s * β) + (δ / (β - α)) * (β - α) := by ring
            _ = t + δ := by rw [ht_eq, div_mul_cancel₀ _ hne]
        calc (1 - s') • c + s' • d
            = (1 - s') • ((c - a) + a) + s' • ((d - a) + a) := by
                rw [sub_add_cancel, sub_add_cancel]
          _ = (1 - s') • (α • (b - a) + a) + s' • (β • (b - a) + a) := by rw [← hα, ← hβ]
          _ = ((1 - s') * α + s' * β) • (b - a) + ((1 - s') + s') • a := by
                ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          _ = t' • (b - a) + a := by rw [hs'_comb, sub_add_cancel, one_smul]
          _ = (1 - t') • a + t' • b := by
                ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
                  smul_eq_mul]; ring
      have hy_eq_x : y = x := by
        have hmem : y ∈ ({x} : Set (EuclideanSpace ℝ (Fin 2))) := by
          rw [← hinter]
          exact ⟨hy1, hy2⟩
        exact Set.mem_singleton_iff.mp hmem
      have hδ_zero : δ • (b - a) = 0 := by
        calc δ • (b - a)
            = ((1 - t') • a + t' • b) - ((1 - t) • a + t • b) := by
                dsimp [t']
                ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
                  smul_eq_mul]; ring
          _ = y - x := by rw [htx]
          _ = 0 := by rw [hy_eq_x, sub_self]
      exact hδ_pos.ne' ((smul_eq_zero.mp hδ_zero).resolve_right hba_ne)
    have h1 : uc * ud < 0 := by
      have hud_eq : ud = -((1 - s) / s) * uc := by
        field_simp [hs0.ne']
        linarith
      rw [hud_eq]
      have hratio : 0 < (1 - s) / s := div_pos (sub_pos.mpr hs1) hs0
      have hsq : 0 < uc ^ 2 := sq_pos_of_ne_zero huc_ne
      nlinarith
    let va := cross2D (d - c) (a - c)
    let vb := cross2D (d - c) (b - c)
    have hcomb2 : (1 - t) * va + t * vb = 0 := by
      have hx_sub1 : x - c = s • (d - c) := by
        rw [← hsx]
        ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hx_sub2 : x - c = (1 - t) • (a - c) + t • (b - c) := by
        rw [← htx]
        ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have h0 : cross2D (d - c) (x - c) = 0 := by
        rw [hx_sub1, cross2D_smul_right, cross2D_self, mul_zero]
      rw [hx_sub2, cross2D_add_right, cross2D_smul_right, cross2D_smul_right] at h0
      exact h0
    have hva_ne : va ≠ 0 := by
      intro hva0
      have hvb0 : vb = 0 := by
        rw [hva0, mul_zero, zero_add] at hcomb2
        exact (mul_eq_zero.mp hcomb2).resolve_left ht0.ne'
      have hdiff : vb - va = uc - ud := by
        simp only [va, vb, uc, ud, cross2D, PiLp.sub_apply]
        ring
      rw [hva0, hvb0, sub_self] at hdiff
      have huc_eq_ud : uc = ud := by linarith
      rw [huc_eq_ud] at h1
      nlinarith [sq_nonneg ud]
    have h2 : va * vb < 0 := by
      have hvb_eq : vb = -((1 - t) / t) * va := by
        field_simp [ht0.ne']
        linarith
      rw [hvb_eq]
      have hratio : 0 < (1 - t) / t := div_pos (sub_pos.mpr ht1) ht0
      have hsq : 0 < va ^ 2 := sq_pos_of_ne_zero hva_ne
      nlinarith
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    let uc := cross2D (b - a) (c - a)
    let ud := cross2D (b - a) (d - a)
    let va := cross2D (d - c) (a - c)
    let vb := cross2D (d - c) (b - c)
    change uc * ud < 0 at h1
    change va * vb < 0 at h2
    have hab : a ≠ b := by rintro rfl; simp [uc] at h1
    have hcd : c ≠ d := by rintro rfl; simp [va] at h2
    have hdenom_eq : va - vb = ud - uc := by
      simp only [va, vb, uc, ud, cross2D, PiLp.sub_apply]
      ring
    have huc_ne_ud : uc - ud ≠ 0 := by
      intro heq
      have hEq : uc = ud := sub_eq_zero.mp heq
      rw [hEq] at h1
      nlinarith [sq_nonneg ud]
    have hva_ne_vb : va - vb ≠ 0 := fun heq ↦ huc_ne_ud (by linarith)
    let s : ℝ := uc / (uc - ud)
    let t : ℝ := va / (va - vb)
    have hs_mem : s ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp [s]
      rcases lt_or_gt_of_ne huc_ne_ud with hneg | hpos
      · have huc_neg : uc < 0 := by nlinarith
        exact ⟨div_pos_of_neg_of_neg huc_neg hneg,
          (div_lt_one_of_neg hneg).mpr (by nlinarith)⟩
      · have huc_pos : 0 < uc := by nlinarith
        exact ⟨div_pos huc_pos hpos, (div_lt_one hpos).mpr (by nlinarith)⟩
    have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp [t]
      rcases lt_or_gt_of_ne hva_ne_vb with hneg | hpos
      · have hva_neg : va < 0 := by nlinarith
        exact ⟨div_pos_of_neg_of_neg hva_neg hneg,
          (div_lt_one_of_neg hneg).mpr (by nlinarith)⟩
      · have hva_pos : 0 < va := by nlinarith
        exact ⟨div_pos hva_pos hpos, (div_lt_one hpos).mpr (by nlinarith)⟩
    let x : EuclideanSpace ℝ (Fin 2) := (1 - t) • a + t • b
    have hx_eq_cd : x = (1 - s) • c + s • d := by
      have ht_alt : t = -va / (uc - ud) := by
        dsimp [t]
        rw [show va - vb = -(uc - ud) by linarith, div_neg, neg_div]
      ext i
      fin_cases i <;>
        { simp only [Fin.zero_eta, Fin.mk_one, x, s, ht_alt,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [huc_ne_ud]
          simp only [uc, ud, va, cross2D, PiLp.sub_apply]
          ring }
    refine ⟨by simpa [Sym2.mk_isDiag_iff] using hab,
      by simpa [Sym2.mk_isDiag_iff] using hcd, x, ?_, ?_, ?_⟩
    · rw [segClosed_mk, segClosed_mk]
      apply Set.Subset.antisymm
      · rintro y ⟨hy1, hy2⟩
        rw [segment_eq_image] at hy1 hy2
        rcases hy1 with ⟨t', _, rfl⟩
        rcases hy2 with ⟨s', _, hs'⟩
        dsimp only at hs' ⊢
        have hcomb : (1 - s') * uc + s' * ud = 0 := by
          have hsub1 : (1 - t') • a + t' • b - a = t' • (b - a) := by
            ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have hsub2 : (1 - s') • c + s' • d - a = (1 - s') • (c - a) + s' • (d - a) := by
            ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have h0 : cross2D (b - a) ((1 - t') • a + t' • b - a) = 0 := by
            rw [hsub1, cross2D_smul_right, cross2D_self, mul_zero]
          rw [← hs', hsub2, cross2D_add_right, cross2D_smul_right, cross2D_smul_right] at h0
          exact h0
        have hs'_eq : s' = s := by
          dsimp [s]
          field_simp [huc_ne_ud]
          linarith
        rw [Set.mem_singleton_iff, ← hs', hs'_eq, ← hx_eq_cd]
      · intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        refine ⟨?_, ?_⟩
        · rw [segment_eq_image]
          exact ⟨t, ⟨ht_mem.1.le, ht_mem.2.le⟩, rfl⟩
        · rw [segment_eq_image]
          exact ⟨s, ⟨hs_mem.1.le, hs_mem.2.le⟩, hx_eq_cd.symm⟩
    · intro hx_ab
      rcases Sym2.mem_iff.mp hx_ab with hxa | hxb
      · have h0 : t • (b - a) = 0 := by
          calc t • (b - a) = x - a := by
                ext i
                simp only [x, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                ring
            _ = 0 := by rw [hxa, sub_self]
        exact ht_mem.1.ne' ((smul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hab.symm))
      · have h0 : (1 - t) • (a - b) = 0 := by
          calc (1 - t) • (a - b) = x - b := by
                ext i
                simp only [x, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                ring
            _ = 0 := by rw [hxb, sub_self]
        exact (sub_pos.mpr ht_mem.2).ne'
          ((smul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hab))
    · intro hx_cd
      rcases Sym2.mem_iff.mp hx_cd with hxc | hxd
      · have h0 : s • (d - c) = 0 := by
          calc s • (d - c) = x - c := by
                rw [hx_eq_cd]
                ext i
                simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                ring
            _ = 0 := by rw [hxc, sub_self]
        exact hs_mem.1.ne' ((smul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hcd.symm))
      · have h0 : (1 - s) • (c - d) = 0 := by
          calc (1 - s) • (c - d) = x - d := by
                rw [hx_eq_cd]
                ext i
                simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                ring
            _ = 0 := by rw [hxd, sub_self]
        exact (sub_pos.mpr hs_mem.2).ne'
          ((smul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hcd))

/-- If `s(a, b)` and `s(c, d)` properly cross, then all four endpoints `a, b, c, d` are pairwise
distinct. -/
theorem SegmentsCross.pairwise_ne {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsCross s(a, b) s(c, d)) :
    a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  have hcr := segmentsCross_mk_iff_cross2D.mp h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; simp at hcr
  · rintro rfl; simp at hcr
  · rintro rfl; simp at hcr
  · rintro rfl; simp at hcr
  · rintro rfl; simp [cross2D_self] at hcr
  · rintro rfl; simp [cross2D_self] at hcr

/-- Uncrossing a crossing pair `s(p₁, p₃)` and `s(p₂, p₄)` produces opposite sides `s(p₁, p₄)` and
`s(p₂, p₃)` that do not cross. -/
theorem not_segmentsCross_opposite_of_segmentsCross
    {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsCross s(p₁, p₃) s(p₂, p₄)) :
    ¬ SegmentsCross s(p₁, p₄) s(p₂, p₃) := by
  rw [segmentsCross_mk_iff_cross2D] at h ⊢
  rintro ⟨hopp1, _⟩
  obtain ⟨x, hx1, hx2, _⟩ := (segmentsCross_mk_iff_cross2D.mpr h).exists_inter_openSegment
  rw [segOpen_mk, openSegment_eq_image] at hx1 hx2
  rcases hx1 with ⟨α, ⟨hα0, _⟩, hαx⟩
  rcases hx2 with ⟨β, ⟨_, hβ1⟩, hβx⟩
  let u2 := cross2D (p₄ - p₁) (p₂ - p₁)
  let u3 := cross2D (p₄ - p₁) (p₃ - p₁)
  change u2 * u3 < 0 at hopp1
  have hrel : α * u3 = (1 - β) * u2 := by
    have hx_sub1 : x - p₁ = α • (p₃ - p₁) := by
      rw [← hαx]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hx_sub2 : x - p₁ = (1 - β) • (p₂ - p₁) + β • (p₄ - p₁) := by
      rw [← hβx]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have heq : cross2D (p₄ - p₁) (x - p₁) = cross2D (p₄ - p₁) (x - p₁) := rfl
    conv_lhs at heq => rw [hx_sub1, cross2D_smul_right]
    conv_rhs at heq =>
      rw [hx_sub2, cross2D_add_right, cross2D_smul_right, cross2D_smul_right, cross2D_self,
        mul_zero, add_zero]
    exact heq
  have hprod : (α * (1 - β)) * (u2 * u3) = (α * u3) ^ 2 := by
    calc (α * (1 - β)) * (u2 * u3) = (α * u3) * ((1 - β) * u2) := by ring
      _ = (α * u3) ^ 2 := by rw [← hrel]; ring
  have hneg : (α * (1 - β)) * (u2 * u3) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hα0 (sub_pos.mpr hβ1)) hopp1
  nlinarith [sq_nonneg (α * u3)]

/-- An affine line `ℓ` and an unordered planar segment `s` properly **cross** if `s` is
nondegenerate (`¬ s.IsDiag`) and `(ℓ : Set _) ∩ segClosed s` consists of a single point `x` that
is not an endpoint of `s`. -/
def LineCrossesSegment (ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (s : Sym2 (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ¬ s.IsDiag ∧ ∃ x : EuclideanSpace ℝ (Fin 2),
    (ℓ : Set (EuclideanSpace ℝ (Fin 2))) ∩ segClosed s = {x} ∧
      x ∉ (s : Set (EuclideanSpace ℝ (Fin 2)))

/-- If either endpoint of `s` lies on `ℓ`, then `ℓ` does not cross `s`. -/
theorem not_lineCrossesSegment_of_mem_endpoints
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {s : Sym2 (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 2)}
    (hp_seg : p ∈ s) (hp_line : p ∈ ℓ) :
    ¬ LineCrossesSegment ℓ s := by
  induction s using Sym2.ind with
  | _ a b =>
    rintro ⟨_, x, hinter, hxs⟩
    have hp_closed : p ∈ segClosed s(a, b) := by
      rcases Sym2.mem_iff.mp hp_seg with rfl | rfl
      · exact left_mem_segment ℝ p b
      · exact right_mem_segment ℝ a p
    have hpx : p ∈ ({x} : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [← hinter]
      exact ⟨hp_line, hp_closed⟩
    rw [Set.mem_singleton_iff] at hpx
    exact hxs (hpx ▸ hp_seg)

/-- Algebraic opposite-side characterization of line-segment crossing: for `u ≠ v`, the line
`line[ℝ, u, v]` crosses `s(a, b)` if and only if `a` and `b` lie strictly on opposite sides of
`line[ℝ, u, v]`. -/
theorem lineCrossesSegment_line_iff_cross2D {u v a b : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v) :
    LineCrossesSegment line[ℝ, u, v] s(a, b) ↔
      cross2D (v - u) (a - u) * cross2D (v - u) (b - u) < 0 := by
  let ha := cross2D (v - u) (a - u)
  let hb := cross2D (v - u) (b - u)
  constructor
  · rintro ⟨_, x, hinter, hxs⟩
    have hx_mem : x ∈ (line[ℝ, u, v] : Set _) ∩ segment ℝ a b := by
      rw [← segClosed_mk, hinter]
      exact Set.mem_singleton x
    have hxa : a ≠ x := fun h ↦ hxs (by simp [h])
    have hxb : b ≠ x := fun h ↦ hxs (by simp [h])
    have hx_open : x ∈ openSegment ℝ a b := mem_openSegment_of_ne_left_right hxa hxb hx_mem.2
    rw [openSegment_eq_image] at hx_open
    rcases hx_open with ⟨t, ⟨ht0, ht1⟩, htx⟩
    dsimp only at htx
    have hx_line : cross2D (v - u) (x - u) = 0 :=
      (mem_line_iff_cross2D_eq_zero huv).mp hx_mem.1
    have hcomb : (1 - t) * ha + t * hb = 0 := by
      have hsub : x - u = (1 - t) • (a - u) + t • (b - u) := by
        rw [← htx]
        ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hsub, cross2D_add_right, cross2D_smul_right, cross2D_smul_right] at hx_line
      exact hx_line
    have hha_ne : ha ≠ 0 := by
      intro hha0
      have ha_line : a ∈ line[ℝ, u, v] := (mem_line_iff_cross2D_eq_zero huv).mpr hha0
      have ha_inter : a ∈ ({x} : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [← hinter, segClosed_mk]
        exact ⟨ha_line, left_mem_segment ℝ a b⟩
      exact hxa (Set.mem_singleton_iff.mp ha_inter)
    have hhb_eq : hb = -((1 - t) / t) * ha := by
      field_simp [ht0.ne']
      linarith
    change ha * hb < 0
    rw [hhb_eq]
    have hratio : 0 < (1 - t) / t := div_pos (sub_pos.mpr ht1) ht0
    have hsq : 0 < ha ^ 2 := sq_pos_of_ne_zero hha_ne
    nlinarith
  · intro hprod
    change ha * hb < 0 at hprod
    have hab : a ≠ b := by
      rintro rfl
      nlinarith [sq_nonneg ha]
    have hdiff_ne : ha - hb ≠ 0 := by
      intro heq
      have hEq : ha = hb := sub_eq_zero.mp heq
      rw [hEq] at hprod
      nlinarith [sq_nonneg hb]
    let t : ℝ := ha / (ha - hb)
    have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp [t]
      rcases lt_or_gt_of_ne hdiff_ne with hneg | hpos
      · have hha_neg : ha < 0 := by nlinarith
        exact ⟨div_pos_of_neg_of_neg hha_neg hneg,
          (div_lt_one_of_neg hneg).mpr (by nlinarith)⟩
      · have hha_pos : 0 < ha := by nlinarith
        exact ⟨div_pos hha_pos hpos, (div_lt_one hpos).mpr (by nlinarith)⟩
    let x : EuclideanSpace ℝ (Fin 2) := (1 - t) • a + t • b
    refine ⟨by simpa [Sym2.mk_isDiag_iff] using hab, x, ?_, ?_⟩
    · rw [segClosed_mk]
      apply Set.Subset.antisymm
      · rintro y ⟨hy_line, hy_seg⟩
        rw [SetLike.mem_coe, mem_line_iff_cross2D_eq_zero huv] at hy_line
        rw [segment_eq_image] at hy_seg
        rcases hy_seg with ⟨t', _, rfl⟩
        dsimp only at hy_line ⊢
        have hcomb : (1 - t') * ha + t' * hb = 0 := by
          have hsub : (1 - t') • a + t' • b - u = (1 - t') • (a - u) + t' • (b - u) := by
            ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hsub, cross2D_add_right, cross2D_smul_right, cross2D_smul_right] at hy_line
          exact hy_line
        have ht'_eq : t' = t := by
          dsimp [t]
          field_simp [hdiff_ne]
          linarith
        rw [Set.mem_singleton_iff, ht'_eq]
      · intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        refine ⟨?_, ?_⟩
        · rw [SetLike.mem_coe, mem_line_iff_cross2D_eq_zero huv]
          have hsub : x - u = (1 - t) • (a - u) + t • (b - u) := by
            ext i
            simp only [x, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [hsub, cross2D_add_right, cross2D_smul_right, cross2D_smul_right]
          change (1 - t) * ha + t * hb = 0
          dsimp [t]
          field_simp [hdiff_ne]
          ring
        · rw [segment_eq_image]
          exact ⟨t, ⟨ht_mem.1.le, ht_mem.2.le⟩, rfl⟩
    · intro hx_ab
      rcases Sym2.mem_iff.mp hx_ab with hxa | hxb
      · have h0 : t • (b - a) = 0 := by
          calc t • (b - a) = x - a := by
                ext i
                simp only [x, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                ring
            _ = 0 := by rw [hxa, sub_self]
        exact ht_mem.1.ne' ((smul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hab.symm))
      · have h0 : (1 - t) • (a - b) = 0 := by
          calc (1 - t) • (a - b) = x - b := by
                ext i
                simp only [x, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                ring
            _ = 0 := by rw [hxb, sub_self]
        exact (sub_pos.mpr ht_mem.2).ne'
          ((smul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hab))

/-! ### Van Leeuwen line-crossing monotonicity and exact drop formulas -/

/-- **Van Leeuwen's Line-Crossing Monotonicity**: if `s(p₁, p₃)` and `s(p₂, p₄)` properly cross,
then for every planar line `line[ℝ, u, v]` (`u ≠ v`), replacing `{s(p₁, p₃), s(p₂, p₄)}` by
`{s(p₁, p₄), s(p₂, p₃)}` never increases the number of segments crossed by `line[ℝ, u, v]`. -/
theorem vanLeeuwen_line_drop_nonneg {u v p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (huv : u ≠ v) (hcross : SegmentsCross s(p₁, p₃) s(p₂, p₄))
    [DecidablePred (LineCrossesSegment line[ℝ, u, v])] :
    (if LineCrossesSegment line[ℝ, u, v] s(p₁, p₄) then 1 else 0) +
      (if LineCrossesSegment line[ℝ, u, v] s(p₂, p₃) then 1 else 0) ≤
    (if LineCrossesSegment line[ℝ, u, v] s(p₁, p₃) then 1 else 0) +
      (if LineCrossesSegment line[ℝ, u, v] s(p₂, p₄) then 1 else 0) := by
  obtain ⟨x, hx1, hx2, _⟩ := hcross.exists_inter_openSegment
  rw [segOpen_mk, openSegment_eq_image] at hx1 hx2
  rcases hx1 with ⟨α, ⟨hα0, hα1⟩, hαx⟩
  rcases hx2 with ⟨β, ⟨hβ0, hβ1⟩, hβx⟩
  let h1 := cross2D (v - u) (p₁ - u)
  let h2 := cross2D (v - u) (p₂ - u)
  let h3 := cross2D (v - u) (p₃ - u)
  let h4 := cross2D (v - u) (p₄ - u)
  have hbal : (1 - α) * h1 + α * h3 = (1 - β) * h2 + β * h4 := by
    have hx_sub1 : x - u = (1 - α) • (p₁ - u) + α • (p₃ - u) := by
      rw [← hαx]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hx_sub2 : x - u = (1 - β) • (p₂ - u) + β • (p₄ - u) := by
      rw [← hβx]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have heq : cross2D (v - u) (x - u) = cross2D (v - u) (x - u) := rfl
    conv_lhs at heq => rw [hx_sub1, cross2D_add_right, cross2D_smul_right, cross2D_smul_right]
    conv_rhs at heq => rw [hx_sub2, cross2D_add_right, cross2D_smul_right, cross2D_smul_right]
    exact heq
  have rw14 := lineCrossesSegment_line_iff_cross2D (a := p₁) (b := p₄) huv
  have rw23 := lineCrossesSegment_line_iff_cross2D (a := p₂) (b := p₃) huv
  have rw13 := lineCrossesSegment_line_iff_cross2D (a := p₁) (b := p₃) huv
  have rw24 := lineCrossesSegment_line_iff_cross2D (a := p₂) (b := p₄) huv
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  by_cases c14 : LineCrossesSegment line[ℝ, u, v] s(p₁, p₄) <;>
    by_cases c23 : LineCrossesSegment line[ℝ, u, v] s(p₂, p₃) <;>
    simp only [c14, c23, ↓reduceIte, Nat.zero_le, zero_add, add_zero]
  · have hp14 : h1 * h4 < 0 := rw14.mp c14
    have hp23 : h2 * h3 < 0 := rw23.mp c23
    have hh1_ne : h1 ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℝ) (by rw [h0, zero_mul] at hp14; exact hp14)
    have hc13 : LineCrossesSegment line[ℝ, u, v] s(p₁, p₃) := by
      rw [rw13]; change h1 * h3 < 0
      rcases lt_or_gt_of_ne hh1_ne with hh1 | hh1
      · have hh4 : 0 < h4 := by nlinarith
        by_contra hnot
        have hh3 : h3 ≤ 0 := by nlinarith
        have hh2 : 0 ≤ h2 := by nlinarith
        nlinarith
      · have hh4 : h4 < 0 := by nlinarith
        by_contra hnot
        have hh3 : 0 ≤ h3 := by nlinarith
        have hh2 : h2 ≤ 0 := by nlinarith
        nlinarith
    have hc24 : LineCrossesSegment line[ℝ, u, v] s(p₂, p₄) := by
      rw [rw24]; change h2 * h4 < 0
      have hh13 : h1 * h3 < 0 := rw13.mp hc13
      rcases lt_or_gt_of_ne hh1_ne with hh1 | hh1
      · have hh4 : 0 < h4 := by nlinarith
        have hh3 : 0 < h3 := by nlinarith
        have hh2 : h2 < 0 := by nlinarith
        nlinarith
      · have hh4 : h4 < 0 := by nlinarith
        have hh3 : h3 < 0 := by nlinarith
        have hh2 : 0 < h2 := by nlinarith
        nlinarith
    simp [hc13, hc24]
  · have hp14 : h1 * h4 < 0 := rw14.mp c14
    have hh1_ne : h1 ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℝ) (by rw [h0, zero_mul] at hp14; exact hp14)
    by_contra hlt
    have hnc13 : ¬ LineCrossesSegment line[ℝ, u, v] s(p₁, p₃) := fun hc ↦ hlt (by simp [hc])
    have hnc24 : ¬ LineCrossesSegment line[ℝ, u, v] s(p₂, p₄) := fun hc ↦ hlt (by simp [hc])
    have hp13 : 0 ≤ h1 * h3 := not_lt.mp (rw13.not.mp hnc13)
    have hp24 : 0 ≤ h2 * h4 := not_lt.mp (rw24.not.mp hnc24)
    rcases lt_or_gt_of_ne hh1_ne with hh1 | hh1
    · have hh4 : 0 < h4 := by nlinarith
      have hh3 : h3 ≤ 0 := by nlinarith
      have hh2 : 0 ≤ h2 := by nlinarith
      nlinarith
    · have hh4 : h4 < 0 := by nlinarith
      have hh3 : 0 ≤ h3 := by nlinarith
      have hh2 : h2 ≤ 0 := by nlinarith
      nlinarith
  · have hp23 : h2 * h3 < 0 := rw23.mp c23
    have hh2_ne : h2 ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℝ) (by rw [h0, zero_mul] at hp23; exact hp23)
    by_contra hlt
    have hnc13 : ¬ LineCrossesSegment line[ℝ, u, v] s(p₁, p₃) := fun hc ↦ hlt (by simp [hc])
    have hnc24 : ¬ LineCrossesSegment line[ℝ, u, v] s(p₂, p₄) := fun hc ↦ hlt (by simp [hc])
    have hp13 : 0 ≤ h1 * h3 := not_lt.mp (rw13.not.mp hnc13)
    have hp24 : 0 ≤ h2 * h4 := not_lt.mp (rw24.not.mp hnc24)
    rcases lt_or_gt_of_ne hh2_ne with hh2 | hh2
    · have hh3 : 0 < h3 := by nlinarith
      have hh1 : 0 ≤ h1 := by nlinarith
      have hh4 : h4 ≤ 0 := by nlinarith
      nlinarith
    · have hh3 : h3 < 0 := by nlinarith
      have hh1 : h1 ≤ 0 := by nlinarith
      have hh4 : 0 ≤ h4 := by nlinarith
      nlinarith

/-- If `line[ℝ, u, v]` strictly separates `{p₁, p₄}` from `{p₂, p₃}` (`f`-dropping line), then it
crosses both `s(p₁, p₃)` and `s(p₂, p₄)` and neither `s(p₁, p₄)` nor `s(p₂, p₃)`, decreasing the
crossing count by `2`. -/
theorem vanLeeuwen_line_drop_eq_two_of_strictSep
    {u v p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v)
    (hsep : (0 < cross2D (v - u) (p₁ - u) ∧ 0 < cross2D (v - u) (p₄ - u) ∧
              cross2D (v - u) (p₂ - u) < 0 ∧ cross2D (v - u) (p₃ - u) < 0) ∨
            (cross2D (v - u) (p₁ - u) < 0 ∧ cross2D (v - u) (p₄ - u) < 0 ∧
              0 < cross2D (v - u) (p₂ - u) ∧ 0 < cross2D (v - u) (p₃ - u)))
    [DecidablePred (LineCrossesSegment line[ℝ, u, v])] :
    (if LineCrossesSegment line[ℝ, u, v] s(p₁, p₃) then 1 else 0) +
      (if LineCrossesSegment line[ℝ, u, v] s(p₂, p₄) then 1 else 0) =
    (if LineCrossesSegment line[ℝ, u, v] s(p₁, p₄) then 1 else 0) +
      (if LineCrossesSegment line[ℝ, u, v] s(p₂, p₃) then 1 else 0) + 2 := by
  have rw14 := lineCrossesSegment_line_iff_cross2D (a := p₁) (b := p₄) huv
  have rw23 := lineCrossesSegment_line_iff_cross2D (a := p₂) (b := p₃) huv
  have rw13 := lineCrossesSegment_line_iff_cross2D (a := p₁) (b := p₃) huv
  have rw24 := lineCrossesSegment_line_iff_cross2D (a := p₂) (b := p₄) huv
  rcases hsep with ⟨h1, h4, h2, h3⟩ | ⟨h1, h4, h2, h3⟩
  · have c13 : LineCrossesSegment line[ℝ, u, v] s(p₁, p₃) := rw13.mpr (mul_neg_of_pos_of_neg h1 h3)
    have c24 : LineCrossesSegment line[ℝ, u, v] s(p₂, p₄) := rw24.mpr (mul_neg_of_neg_of_pos h2 h4)
    have nc14 : ¬ LineCrossesSegment line[ℝ, u, v] s(p₁, p₄) :=
      rw14.not.mpr (not_lt.mpr (mul_pos h1 h4).le)
    have nc23 : ¬ LineCrossesSegment line[ℝ, u, v] s(p₂, p₃) :=
      rw23.not.mpr (not_lt.mpr (mul_pos_of_neg_of_neg h2 h3).le)
    simp [c13, c24, nc14, nc23]
  · have c13 : LineCrossesSegment line[ℝ, u, v] s(p₁, p₃) := rw13.mpr (mul_neg_of_neg_of_pos h1 h3)
    have c24 : LineCrossesSegment line[ℝ, u, v] s(p₂, p₄) := rw24.mpr (mul_neg_of_pos_of_neg h2 h4)
    have nc14 : ¬ LineCrossesSegment line[ℝ, u, v] s(p₁, p₄) :=
      rw14.not.mpr (not_lt.mpr (mul_pos_of_neg_of_neg h1 h4).le)
    have nc23 : ¬ LineCrossesSegment line[ℝ, u, v] s(p₂, p₃) :=
      rw23.not.mpr (not_lt.mpr (mul_pos h2 h3).le)
    simp [c13, c24, nc14, nc23]

/-- If `line[ℝ, u, v]` weakly separates `{p₁, p₄}` from `{p₂, p₃}` and contains `p₁` or `p₄` while
strictly separating the remaining three points (`f`-critical line on the `{p₁, p₄}` side), then
uncrossing decreases the crossing count by `1`. -/
theorem vanLeeuwen_line_drop_eq_one_of_critical
    {u v p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v)
    (h1 : 0 ≤ cross2D (v - u) (p₁ - u)) (h4 : 0 ≤ cross2D (v - u) (p₄ - u))
    (h14_zero : cross2D (v - u) (p₁ - u) = 0 ∨ cross2D (v - u) (p₄ - u) = 0)
    (h14_pos : 0 < cross2D (v - u) (p₁ - u) + cross2D (v - u) (p₄ - u))
    (h2 : cross2D (v - u) (p₂ - u) < 0) (h3 : cross2D (v - u) (p₃ - u) < 0)
    [DecidablePred (LineCrossesSegment line[ℝ, u, v])] :
    (if LineCrossesSegment line[ℝ, u, v] s(p₁, p₃) then 1 else 0) +
      (if LineCrossesSegment line[ℝ, u, v] s(p₂, p₄) then 1 else 0) =
    (if LineCrossesSegment line[ℝ, u, v] s(p₁, p₄) then 1 else 0) +
      (if LineCrossesSegment line[ℝ, u, v] s(p₂, p₃) then 1 else 0) + 1 := by
  have rw14 := lineCrossesSegment_line_iff_cross2D (a := p₁) (b := p₄) huv
  have rw23 := lineCrossesSegment_line_iff_cross2D (a := p₂) (b := p₃) huv
  have rw13 := lineCrossesSegment_line_iff_cross2D (a := p₁) (b := p₃) huv
  have rw24 := lineCrossesSegment_line_iff_cross2D (a := p₂) (b := p₄) huv
  have nc14 : ¬ LineCrossesSegment line[ℝ, u, v] s(p₁, p₄) :=
    rw14.not.mpr (not_lt.mpr (mul_nonneg h1 h4))
  have nc23 : ¬ LineCrossesSegment line[ℝ, u, v] s(p₂, p₃) :=
    rw23.not.mpr (not_lt.mpr (mul_pos_of_neg_of_neg h2 h3).le)
  rcases h14_zero with hz1 | hz4
  · have h4_pos : 0 < cross2D (v - u) (p₄ - u) := by linarith
    have nc13 : ¬ LineCrossesSegment line[ℝ, u, v] s(p₁, p₃) := by
      rw [rw13, hz1, zero_mul]; exact lt_irrefl 0
    have c24 : LineCrossesSegment line[ℝ, u, v] s(p₂, p₄) :=
      rw24.mpr (mul_neg_of_neg_of_pos h2 h4_pos)
    simp [nc13, c24, nc14, nc23]
  · have h1_pos : 0 < cross2D (v - u) (p₁ - u) := by linarith
    have c13 : LineCrossesSegment line[ℝ, u, v] s(p₁, p₃) :=
      rw13.mpr (mul_neg_of_pos_of_neg h1_pos h3)
    have nc24 : ¬ LineCrossesSegment line[ℝ, u, v] s(p₂, p₄) := by
      rw [rw24, hz4, mul_zero]; exact lt_irrefl 0
    simp [c13, nc24, nc14, nc23]

/-- For crossing segments `s(p₁, p₃)` and `s(p₂, p₄)`, the diagonal line `line[ℝ, p₁, p₃]`
strictly decreases its crossing count by `1` upon uncrossing to `{s(p₁, p₄), s(p₂, p₃)}`. -/
theorem vanLeeuwen_line_drop_diag_left {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (hcross : SegmentsCross s(p₁, p₃) s(p₂, p₄))
    [DecidablePred (LineCrossesSegment line[ℝ, p₁, p₃])] :
    (if LineCrossesSegment line[ℝ, p₁, p₃] s(p₁, p₃) then 1 else 0) +
      (if LineCrossesSegment line[ℝ, p₁, p₃] s(p₂, p₄) then 1 else 0) =
    (if LineCrossesSegment line[ℝ, p₁, p₃] s(p₁, p₄) then 1 else 0) +
      (if LineCrossesSegment line[ℝ, p₁, p₃] s(p₂, p₃) then 1 else 0) + 1 := by
  have hp13 : p₁ ≠ p₃ := hcross.pairwise_ne.1
  have c24 : LineCrossesSegment line[ℝ, p₁, p₃] s(p₂, p₄) :=
    (lineCrossesSegment_line_iff_cross2D hp13).mpr (segmentsCross_mk_iff_cross2D.mp hcross).1
  have nc13 : ¬ LineCrossesSegment line[ℝ, p₁, p₃] s(p₁, p₃) :=
    not_lineCrossesSegment_of_mem_endpoints (by simp) (left_mem_affineSpan_pair ℝ p₁ p₃)
  have nc14 : ¬ LineCrossesSegment line[ℝ, p₁, p₃] s(p₁, p₄) :=
    not_lineCrossesSegment_of_mem_endpoints (by simp) (left_mem_affineSpan_pair ℝ p₁ p₃)
  have nc23 : ¬ LineCrossesSegment line[ℝ, p₁, p₃] s(p₂, p₃) :=
    not_lineCrossesSegment_of_mem_endpoints (by simp) (right_mem_affineSpan_pair ℝ p₁ p₃)
  simp [c24, nc13, nc14, nc23]

/-- For crossing segments `s(p₁, p₃)` and `s(p₂, p₄)`, the second diagonal line `line[ℝ, p₂, p₄]`
also strictly decreases its crossing count by `1` upon uncrossing to `{s(p₁, p₄), s(p₂, p₃)}`. -/
theorem vanLeeuwen_line_drop_diag_right {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (hcross : SegmentsCross s(p₁, p₃) s(p₂, p₄))
    [DecidablePred (LineCrossesSegment line[ℝ, p₂, p₄])] :
    (if LineCrossesSegment line[ℝ, p₂, p₄] s(p₁, p₃) then 1 else 0) +
      (if LineCrossesSegment line[ℝ, p₂, p₄] s(p₂, p₄) then 1 else 0) =
    (if LineCrossesSegment line[ℝ, p₂, p₄] s(p₁, p₄) then 1 else 0) +
      (if LineCrossesSegment line[ℝ, p₂, p₄] s(p₂, p₃) then 1 else 0) + 1 := by
  have hp24 : p₂ ≠ p₄ := hcross.pairwise_ne.2.1
  have c13 : LineCrossesSegment line[ℝ, p₂, p₄] s(p₁, p₃) :=
    (lineCrossesSegment_line_iff_cross2D hp24).mpr (segmentsCross_mk_iff_cross2D.mp hcross).2
  have nc24 : ¬ LineCrossesSegment line[ℝ, p₂, p₄] s(p₂, p₄) :=
    not_lineCrossesSegment_of_mem_endpoints (by simp) (left_mem_affineSpan_pair ℝ p₂ p₄)
  have nc14 : ¬ LineCrossesSegment line[ℝ, p₂, p₄] s(p₁, p₄) :=
    not_lineCrossesSegment_of_mem_endpoints (by simp) (right_mem_affineSpan_pair ℝ p₂ p₄)
  have nc23 : ¬ LineCrossesSegment line[ℝ, p₂, p₄] s(p₂, p₃) :=
    not_lineCrossesSegment_of_mem_endpoints (by simp) (left_mem_affineSpan_pair ℝ p₂ p₄)
  simp [c13, nc24, nc14, nc23]

/-! ### Non-vacuity and sharpness sanity checks (kept private per PaperLib API rules) -/

private example :
    SegmentsCross s(pt2 0 0, pt2 1 1) s(pt2 0 1, pt2 1 0) := by
  rw [segmentsCross_mk_iff_cross2D]
  simp only [sub_pt2, cross2D_pt2]
  norm_num

private example :
    ¬ SegmentsCross s(pt2 0 0, pt2 1 0) s(pt2 0 1, pt2 1 1) := by
  rw [segmentsCross_mk_iff_cross2D]
  simp only [sub_pt2, cross2D_pt2]
  norm_num

end PaperLib.EuclideanGeometry
