/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Convex
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Analysis.Complex.PlaneSeparation.Inside
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan.Basic
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan.Stability
public import TauCeti.Analysis.Contour.Winding.RealIntegral.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Contour.Winding.Separation
import TauCeti.Topology.JordanCurve.Separation

/-!
# Bounding-Box Enclosure, Real Winding Indicators, and Ray-Crossing Parity

This module provides reusable planar-curve topology and contour infrastructure for indicator
functions of Jordan domains `Ω = filledHull C \ C` in `ℂ`:

1. **Bounding-box enclosure**: if a nonempty set `C ⊆ ℂ` is contained in an axis-aligned rectangle
   `Icc x₀ x₁ ×ℂ Icc y₀ y₁`, then `filledHull C ⊆ Icc x₀ x₁ ×ℂ Icc y₀ y₁`, and any closed
   piecewise-`C¹` curve in `Icc x₀ x₁ ×ℂ Icc y₀ y₁` has winding number `0` outside the box.
2. **Real winding indicator**: `Geometry.realWindingNumber` packages the real integral
   `(1 / (2 * π)) * ∫ t in a..b, realWindingIntegrand (γ t - z) (deriv γ t)`, which agrees
   with `TauCeti.Contour.windingNumber γ a b z` on closed piecewise-`C¹` curves avoiding `z`;
   `Geometry.signedWindingIndicator` multiplies by `TauCeti.Contour.jordanSign γ a b`, giving the
   orientation-independent indicator `1` on `filledHull C \ C` and `0` outside `filledHull C`.
3. **Ray-crossing parity**: `Geometry.mem_filledHull_sdiff_xor_odd_of_segment` proves by induction
   on a finite set of transverse crossing parameters `S` that a straight segment entering from
   outside `filledHull C` and ending off `C` lands in the interior `filledHull C \ C` if and only
   if `Odd S.card`. Specializations to downward vertical and leftward horizontal rays, together with
   a one-sided derivative transversality bridge and circle witnesses, are included.

## Main declarations

* `Geometry.filledHull_subset_reProdIm`
* `Geometry.notMem_filledHull_of_notMem_reProdIm`
* `Geometry.windingNumber_eq_zero_of_notMem_reProdIm`
* `Geometry.realWindingNumber`, `Geometry.signedWindingIndicator`
* `Geometry.realWindingNumber_eq_windingNumber_re`
* `Geometry.realWindingNumber_eq_jordanSign_of_mem_filledHull_sdiff`
* `Geometry.realWindingNumber_eq_zero_of_notMem_filledHull`
* `Geometry.signedWindingIndicator_eq_one_iff_mem_filledHull_sdiff`
* `Geometry.mem_filledHull_sdiff_xor_odd_of_segment`
* `Geometry.mem_filledHull_sdiff_iff_odd_of_downwardSegment`
* `Geometry.mem_filledHull_sdiff_iff_odd_of_leftwardSegment`
* `Geometry.mem_closure_inter_lt_and_gt_of_hasDerivWithinAt`
* `Geometry.signedWindingIndicator_circleMap_center`
* `Geometry.exists_odd_nonTransverse_segment_notMem_filledHull`

## References

* Alvise Sommariva, Marco Vianello, *InRS: implementing the indicator function of NURBS-shaped
  planar domains*, arXiv:2201.02393 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Geometry

/-! ### Part 1: Axis-Aligned Bounding-Box Enclosure -/

section BoundingBox

/-- An axis-aligned closed rectangle `Icc x₀ x₁ ×ℂ Icc y₀ y₁` is convex over `ℝ`. -/
theorem convex_reProdIm_Icc (x₀ x₁ y₀ y₁ : ℝ) :
    Convex ℝ (Icc x₀ x₁ ×ℂ Icc y₀ y₁) := by
  have hre : Icc x₀ x₁ ×ℂ Icc y₀ y₁ =
      ({z : ℂ | x₀ ≤ z.re} ∩ {z : ℂ | z.re ≤ x₁}) ∩
        ({z : ℂ | y₀ ≤ z.im} ∩ {z : ℂ | z.im ≤ y₁}) := by
    ext z
    simp [Complex.mem_reProdIm, mem_Icc, and_assoc]
  rw [hre]
  exact ((convex_halfSpace_re_ge x₀).inter (convex_halfSpace_re_le x₁)).inter
    ((convex_halfSpace_im_ge y₀).inter (convex_halfSpace_im_le y₁))

/-- If a nonempty set `C ⊆ ℂ` lies inside `Icc x₀ x₁ ×ℂ Icc y₀ y₁`, then its filled hull
`TauCeti.filledHull C` also lies inside `Icc x₀ x₁ ×ℂ Icc y₀ y₁`. -/
theorem filledHull_subset_reProdIm {C : Set ℂ} (hC : C.Nonempty) {x₀ x₁ y₀ y₁ : ℝ}
    (hsub : C ⊆ Icc x₀ x₁ ×ℂ Icc y₀ y₁) :
    TauCeti.filledHull C ⊆ Icc x₀ x₁ ×ℂ Icc y₀ y₁ :=
  (TauCeti.filledHull_subset_closedConvexHull hC).trans <|
    closedConvexHull_min hsub (convex_reProdIm_Icc x₀ x₁ y₀ y₁)
      (isClosed_Icc.reProdIm isClosed_Icc)

/-- Any point outside an enclosing axis-aligned rectangle `Icc x₀ x₁ ×ℂ Icc y₀ y₁` lies outside
`TauCeti.filledHull C`. -/
theorem notMem_filledHull_of_notMem_reProdIm {C : Set ℂ} (hC : C.Nonempty) {x₀ x₁ y₀ y₁ : ℝ}
    (hsub : C ⊆ Icc x₀ x₁ ×ℂ Icc y₀ y₁) {z : ℂ} (hz : z ∉ Icc x₀ x₁ ×ℂ Icc y₀ y₁) :
    z ∉ TauCeti.filledHull C :=
  fun hzH => hz (filledHull_subset_reProdIm hC hsub hzH)

/-- A closed piecewise-`C¹` curve contained in `Icc x₀ x₁ ×ℂ Icc y₀ y₁` has winding number `0`
about every point outside `Icc x₀ x₁ ×ℂ Icc y₀ y₁`. -/
theorem windingNumber_eq_zero_of_notMem_reProdIm {γ : ℝ → ℂ} {a b x₀ x₁ y₀ y₁ : ℝ} {z : ℂ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hsub : γ '' uIcc a b ⊆ Icc x₀ x₁ ×ℂ Icc y₀ y₁) (hz : z ∉ Icc x₀ x₁ ×ℂ Icc y₀ y₁) :
    TauCeti.Contour.windingNumber γ a b z = 0 := by
  have hne : (γ '' uIcc a b).Nonempty := ⟨γ a, ⟨a, left_mem_uIcc, rfl⟩⟩
  exact hγ.absolutelyContinuousOnInterval.windingNumber_eq_zero_of_notMem_filledHull hclosed
    (notMem_filledHull_of_notMem_reProdIm hne hsub hz)

end BoundingBox

/-! ### Part 2: Real Winding Number and Signed Winding Indicator -/

section WindingIndicator

/-- The real winding integral `(1 / (2 * π)) * ∫ t in a..b, realWindingIntegrand (γ t - z) (γ' t)`.
On a closed piecewise-`C¹` curve avoiding `z`, this equals the real part (and in fact the value) of
`TauCeti.Contour.windingNumber γ a b z`. -/
def realWindingNumber (γ : ℝ → ℂ) (a b : ℝ) (z : ℂ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ t in a..b, TauCeti.Contour.realWindingIntegrand (γ t - z) (deriv γ t)

/-- Unfolding lemma for `Geometry.realWindingNumber`. -/
theorem realWindingNumber_def (γ : ℝ → ℂ) (a b : ℝ) (z : ℂ) :
    realWindingNumber γ a b z =
      (1 / (2 * Real.pi)) *
        ∫ t in a..b, TauCeti.Contour.realWindingIntegrand (γ t - z) (deriv γ t) :=
  rfl

/-- Orientation-independent winding indicator `(jordanSign γ a b : ℝ) * realWindingNumber γ a b z`.
For any simple closed piecewise-`C¹` curve, this equals `1` on the interior `filledHull C \ C` and
`0` outside `filledHull C`. -/
def signedWindingIndicator (γ : ℝ → ℂ) (a b : ℝ) (z : ℂ) : ℝ :=
  (TauCeti.Contour.jordanSign γ a b : ℝ) * realWindingNumber γ a b z

/-- Unfolding lemma for `Geometry.signedWindingIndicator`. -/
theorem signedWindingIndicator_def (γ : ℝ → ℂ) (a b : ℝ) (z : ℂ) :
    signedWindingIndicator γ a b z =
      (TauCeti.Contour.jordanSign γ a b : ℝ) * realWindingNumber γ a b z :=
  rfl

/-- On a closed piecewise-`C¹` curve avoiding `z`, `realWindingNumber γ a b z` casts to
`TauCeti.Contour.windingNumber γ a b z`. -/
theorem realWindingNumber_eq_windingNumber {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (havoid : ∀ t ∈ uIcc a b, γ t ≠ z) :
    (realWindingNumber γ a b z : ℂ) = TauCeti.Contour.windingNumber γ a b z := by
  have hw := hγ.absolutelyContinuousOnInterval.windingNumber_eq_real_integral
    (by rw [hclosed]) fun ⟨t, ht, htz⟩ ↦ havoid t ht htz
  rw [hw, realWindingNumber_def]

/-- On a closed piecewise-`C¹` curve avoiding `z`, `realWindingNumber γ a b z` equals the real part
of `TauCeti.Contour.windingNumber γ a b z`. -/
theorem realWindingNumber_eq_windingNumber_re {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (havoid : ∀ t ∈ uIcc a b, γ t ≠ z) :
    realWindingNumber γ a b z = (TauCeti.Contour.windingNumber γ a b z).re := by
  have h := realWindingNumber_eq_windingNumber hγ hclosed havoid
  exact congrArg Complex.re h

/-- On the bounded interior `filledHull C \ C` of a simple closed piecewise-`C¹` curve,
`realWindingNumber γ a b z` equals `TauCeti.Contour.jordanSign γ a b`. -/
theorem realWindingNumber_eq_jordanSign_of_mem_filledHull_sdiff {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hab : a < b) (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b))
    (hz : z ∈ TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) :
    realWindingNumber γ a b z = (TauCeti.Contour.jordanSign γ a b : ℝ) := by
  have havoid : ∀ t ∈ uIcc a b, γ t ≠ z := fun t ht h => hz.2 ⟨t, ht, h⟩
  have hre := realWindingNumber_eq_windingNumber_re hγ hclosed havoid
  have hw := hγ.absolutelyContinuousOnInterval.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff
    hab hclosed hinj hz
  rw [hre, hw]
  simp

/-- Outside `filledHull C` of a closed piecewise-`C¹` curve, `realWindingNumber γ a b z = 0`. -/
theorem realWindingNumber_eq_zero_of_notMem_filledHull {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hz : z ∉ TauCeti.filledHull (γ '' uIcc a b)) :
    realWindingNumber γ a b z = 0 := by
  have havoid : ∀ t ∈ uIcc a b, γ t ≠ z := fun t ht h => hz (TauCeti.subset_filledHull ⟨t, ht, h⟩)
  have hre := realWindingNumber_eq_windingNumber_re hγ hclosed havoid
  have hw := hγ.absolutelyContinuousOnInterval.windingNumber_eq_zero_of_notMem_filledHull
    hclosed hz
  rw [hre, hw, Complex.zero_re]

/-- Inside a simple closed piecewise-`C¹` curve, `signedWindingIndicator γ a b z = 1`. -/
@[simp]
theorem signedWindingIndicator_eq_one_of_mem_filledHull_sdiff {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hab : a < b) (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b))
    (hz : z ∈ TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) :
    signedWindingIndicator γ a b z = 1 := by
  rw [signedWindingIndicator_def,
    realWindingNumber_eq_jordanSign_of_mem_filledHull_sdiff hab hγ hclosed hinj hz]
  rcases hγ.absolutelyContinuousOnInterval.jordanSign_eq_one_or_neg_one hab hclosed hinj with
    h | h <;> simp [h]

/-- Outside `filledHull C` of a closed piecewise-`C¹` curve,
`signedWindingIndicator γ a b z = 0`. -/
@[simp]
theorem signedWindingIndicator_eq_zero_of_notMem_filledHull {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hz : z ∉ TauCeti.filledHull (γ '' uIcc a b)) :
    signedWindingIndicator γ a b z = 0 := by
  rw [signedWindingIndicator_def,
    realWindingNumber_eq_zero_of_notMem_filledHull hγ hclosed hz, mul_zero]

/-- Characterization of the interior of a simple closed piecewise-`C¹` curve via
`signedWindingIndicator`. -/
theorem signedWindingIndicator_eq_one_iff_mem_filledHull_sdiff {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hab : a < b) (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hz : z ∉ γ '' uIcc a b) :
    signedWindingIndicator γ a b z = 1 ↔
      z ∈ TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b) := by
  constructor
  · intro h1
    by_contra hnot
    have hzH : z ∉ TauCeti.filledHull (γ '' uIcc a b) := fun hmem => hnot ⟨hmem, hz⟩
    rw [signedWindingIndicator_eq_zero_of_notMem_filledHull hγ hclosed hzH] at h1
    norm_num at h1
  · exact signedWindingIndicator_eq_one_of_mem_filledHull_sdiff hab hγ hclosed hinj

/-- On a circle of positive radius, `realWindingNumber` equals `1` strictly inside. -/
@[simp]
theorem realWindingNumber_circleMap_eq_one_of_dist_lt {c z : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : dist z c < r) :
    realWindingNumber (circleMap c r) 0 (2 * Real.pi) z = 1 := by
  have hγ : TauCeti.IsPiecewiseC1On (circleMap c r) 0 (2 * Real.pi) :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_circleMap c r).contDiffOn
  have hclosed : circleMap c r 0 = circleMap c r (2 * Real.pi) := by simp [circleMap]
  have havoid : ∀ t ∈ uIcc 0 (2 * Real.pi), circleMap c r t ≠ z := by
    intro t _ ht
    have hdist : dist z c = r := by
      rw [← ht, dist_eq_norm, circleMap_sub_center, circleMap, zero_add, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.norm_exp_ofReal_mul_I, mul_one]
    linarith
  rw [realWindingNumber_eq_windingNumber_re hγ hclosed havoid,
    TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt hz]
  simp

/-- On a circle of positive radius, `realWindingNumber` equals `0` strictly outside. -/
@[simp]
theorem realWindingNumber_circleMap_eq_zero_of_lt_dist {c z : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : r < dist z c) :
    realWindingNumber (circleMap c r) 0 (2 * Real.pi) z = 0 := by
  have hγ : TauCeti.IsPiecewiseC1On (circleMap c r) 0 (2 * Real.pi) :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_circleMap c r).contDiffOn
  have hclosed : circleMap c r 0 = circleMap c r (2 * Real.pi) := by simp [circleMap]
  have havoid : ∀ t ∈ uIcc 0 (2 * Real.pi), circleMap c r t ≠ z := by
    intro t _ ht
    have hdist : dist z c = r := by
      rw [← ht, dist_eq_norm, circleMap_sub_center, circleMap, zero_add, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.norm_exp_ofReal_mul_I, mul_one]
    linarith
  rw [realWindingNumber_eq_windingNumber_re hγ hclosed havoid,
    TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist hr.le hz]
  simp

end WindingIndicator

/-! ### Part 3: Ray-Crossing Parity Theorem and Transversal Bridges -/

section RayCrossingParity

private lemma mem_filledHull_sdiff_iff_not_mem_of_notMem_connectedComponentIn
    {C : Set ℂ} (hC : TauCeti.IsJordanCurve C) {x y : ℂ}
    (hx : x ∉ C) (hy : y ∉ C) (hsep : y ∉ connectedComponentIn Cᶜ x) :
    y ∈ TauCeti.filledHull C \ C ↔ x ∉ TauCeti.filledHull C \ C := by
  rcases hC.connectedComponentIn_eq_filledHull_sdiff_or_compl hx with hx_in | hx_out <;>
    rcases hC.connectedComponentIn_eq_filledHull_sdiff_or_compl hy with hy_in | hy_out
  · exfalso
    have hyc : y ∈ connectedComponentIn Cᶜ x := by
      rw [hx_in]
      have hy_self : y ∈ connectedComponentIn Cᶜ y := mem_connectedComponentIn hy
      rwa [hy_in] at hy_self
    exact hsep hyc
  · have hxmem : x ∈ TauCeti.filledHull C \ C := by
      rw [← hx_in]
      exact mem_connectedComponentIn hx
    have hynot : y ∉ TauCeti.filledHull C \ C := by
      have hy_self : y ∈ connectedComponentIn Cᶜ y := mem_connectedComponentIn hy
      rw [hy_out] at hy_self
      exact fun h => hy_self h.1
    exact ⟨fun h => absurd h hynot, fun h => absurd hxmem h⟩
  · have hxnot : x ∉ TauCeti.filledHull C \ C := by
      have hx_self : x ∈ connectedComponentIn Cᶜ x := mem_connectedComponentIn hx
      rw [hx_out] at hx_self
      exact fun h => hx_self h.1
    have hymem : y ∈ TauCeti.filledHull C \ C := by
      rw [← hy_in]
      exact mem_connectedComponentIn hy
    exact ⟨fun _ => hxnot, fun _ => hymem⟩
  · exfalso
    have hyc : y ∈ connectedComponentIn Cᶜ x := by
      rw [hx_out]
      have hy_self : y ∈ connectedComponentIn Cᶜ y := mem_connectedComponentIn hy
      rwa [hy_out] at hy_self
    exact hsep hyc

private lemma mem_filledHull_sdiff_iff_xor_odd_of_segment_aux
    {C : Set ℂ} (hC : TauCeti.IsJordanCurve C) (v z₀ : ℂ) :
    ∀ n : ℕ, ∀ (a b : ℝ) (S : Finset ℝ),
      S.card = n →
      a ≤ b →
      v * a + z₀ ∉ C →
      v * b + z₀ ∉ C →
      (∀ s ∈ S, s ∈ Ioo a b) →
      (∀ t ∈ Icc a b, v * t + z₀ ∈ C → t ∈ S) →
      (∀ s ∈ S, v * s + z₀ ∈ closure (C ∩ {q | 0 < ((q - (v * s + z₀)) / v).im})) →
      (∀ s ∈ S, v * s + z₀ ∈ closure (C ∩ {q | ((q - (v * s + z₀)) / v).im < 0})) →
      (v * b + z₀ ∈ TauCeti.filledHull C \ C ↔
        Xor (v * a + z₀ ∈ TauCeti.filledHull C \ C) (Odd S.card)) := by
  intro n
  induction n with
  | zero =>
    intro a b S hcard hab ha_off hb_off _ hcross _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    have hseg_sub : (fun t : ℝ => v * t + z₀) '' Icc a b ⊆ Cᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hmem
      exact absurd (hcross t ht hmem) (by simp)
    have hpre : IsPreconnected ((fun t : ℝ => v * t + z₀) '' Icc a b) :=
      isPreconnected_Icc.image _ (Continuous.continuousOn (by fun_prop))
    have hsub_comp : (fun t : ℝ => v * t + z₀) '' Icc a b ⊆
        connectedComponentIn Cᶜ (v * a + z₀) :=
      hpre.subset_connectedComponentIn ⟨a, ⟨le_rfl, hab⟩, rfl⟩ hseg_sub
    have hbc : v * b + z₀ ∈ connectedComponentIn Cᶜ (v * a + z₀) :=
      hsub_comp ⟨b, ⟨hab, le_rfl⟩, rfl⟩
    have hiff : v * b + z₀ ∈ TauCeti.filledHull C \ C ↔
        v * a + z₀ ∈ TauCeti.filledHull C \ C := by
      rcases hC.connectedComponentIn_eq_filledHull_sdiff_or_compl ha_off with hin | hout
      · rw [hin] at hbc
        have ha_in : v * a + z₀ ∈ TauCeti.filledHull C \ C := by
          rw [← hin]
          exact mem_connectedComponentIn ha_off
        exact ⟨fun _ => ha_in, fun _ => hbc⟩
      · rw [hout] at hbc
        have ha_out : v * a + z₀ ∉ TauCeti.filledHull C \ C := by
          have ha_self : v * a + z₀ ∈ connectedComponentIn Cᶜ (v * a + z₀) :=
            mem_connectedComponentIn ha_off
          rw [hout] at ha_self
          exact fun h => ha_self h.1
        exact ⟨fun h => absurd h.1 hbc, fun h => absurd h ha_out⟩
    simp only [Finset.card_empty, Nat.not_odd_zero, Xor, false_and, not_false_eq_true, and_true,
      or_false]
    exact hiff
  | succ n ih =>
    intro a b S hcard hab ha_off hb_off hS_sub hcross hleft hright
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set s := S.min' hne
    have hs_mem : s ∈ S := Finset.min'_mem S hne
    have hs_Ioo : s ∈ Ioo a b := hS_sub s hs_mem
    set S' := S.erase s
    have hS'_card : S'.card = n := by
      have h := Finset.card_erase_add_one hs_mem
      change S'.card + 1 = S.card at h
      omega
    let u : ℝ := if h' : S'.Nonempty then S'.min' h' else b
    have hsu : s < u := by
      dsimp only [u]
      split_ifs with h'
      · have hu_mem : S'.min' h' ∈ S' := Finset.min'_mem S' h'
        have huS : S'.min' h' ∈ S := Finset.mem_of_mem_erase hu_mem
        have hne_s : S'.min' h' ≠ s := Finset.ne_of_mem_erase hu_mem
        exact lt_of_le_of_ne (Finset.min'_le S _ huS) hne_s.symm
      · exact hs_Ioo.2
    have hub : u ≤ b := by
      dsimp only [u]
      split_ifs with h'
      · have huS : S'.min' h' ∈ S := Finset.mem_of_mem_erase (Finset.min'_mem S' h')
        exact (hS_sub _ huS).2.le
      · exact le_rfl
    let m : ℝ := (s + u) / 2
    have hsm : s < m := by dsimp [m]; linarith
    have hmu : m < u := by dsimp [m]; linarith
    have ham : a ≤ m := (hs_Ioo.1.trans hsm).le
    have hmb : m ≤ b := (hmu.trans_le hub).le
    have hm_notS : m ∉ S := by
      intro hmS
      have hmS' : m ∈ S' := Finset.mem_erase.mpr ⟨hsm.ne', hmS⟩
      have h' : S'.Nonempty := ⟨m, hmS'⟩
      have hmin_le : u ≤ m := by
        dsimp only [u]
        split_ifs
        exact Finset.min'_le S' m hmS'
      linarith
    have hm_off : v * m + z₀ ∉ C := fun hmC =>
      hm_notS (hcross m ⟨ham, hmb⟩ hmC)
    have hseg_single : ∀ t ∈ Icc a m, v * t + z₀ ∈ C → t = s := by
      intro t ht htC
      have htS : t ∈ S := hcross t ⟨ht.1, ht.2.trans hmb⟩ htC
      by_contra hts
      have htS' : t ∈ S' := Finset.mem_erase.mpr ⟨hts, htS⟩
      have h' : S'.Nonempty := ⟨t, htS'⟩
      have hmin_le : u ≤ t := by
        dsimp only [u]
        split_ifs
        exact Finset.min'_le S' t htS'
      linarith [ht.2]
    have hsep_left : v * m + z₀ ∉ connectedComponentIn Cᶜ (v * a + z₀) :=
      TauCeti.Contour.notMem_connectedComponentIn_compl_of_isPreconnected_sdiff_singleton
        hC.isClosed ⟨hs_Ioo.1, hsm⟩ hseg_single
        (hC.isPathConnected_sdiff_singleton (v * s + z₀)).isConnected.isPreconnected
        (hleft s hs_mem) (hright s hs_mem)
    have hm_flip : v * m + z₀ ∈ TauCeti.filledHull C \ C ↔
        v * a + z₀ ∉ TauCeti.filledHull C \ C :=
      mem_filledHull_sdiff_iff_not_mem_of_notMem_connectedComponentIn
        hC ha_off hm_off hsep_left
    have hS'_sub : ∀ s' ∈ S', s' ∈ Ioo m b := by
      intro s' hs'
      have hs'S : s' ∈ S := Finset.mem_of_mem_erase hs'
      have h' : S'.Nonempty := ⟨s', hs'⟩
      have hu_le : u ≤ s' := by
        dsimp only [u]
        split_ifs
        exact Finset.min'_le S' s' hs'
      exact ⟨hmu.trans_le hu_le, (hS_sub s' hs'S).2⟩
    have hcross' : ∀ t ∈ Icc m b, v * t + z₀ ∈ C → t ∈ S' := by
      intro t ht htC
      have htS : t ∈ S := hcross t ⟨ham.trans ht.1, ht.2⟩ htC
      exact Finset.mem_erase.mpr ⟨(hsm.trans_le ht.1).ne', htS⟩
    have hleft' : ∀ s' ∈ S', v * s' + z₀ ∈
        closure (C ∩ {q | 0 < ((q - (v * s' + z₀)) / v).im}) :=
      fun s' hs' => hleft s' (Finset.mem_of_mem_erase hs')
    have hright' : ∀ s' ∈ S', v * s' + z₀ ∈
        closure (C ∩ {q | ((q - (v * s' + z₀)) / v).im < 0}) :=
      fun s' hs' => hright s' (Finset.mem_of_mem_erase hs')
    have ih_step := ih m b S' hS'_card hmb hm_off hb_off hS'_sub hcross' hleft' hright'
    have hodd : Odd S.card ↔ ¬ Odd S'.card := by
      rw [hcard, hS'_card, Nat.odd_add_one]
    rw [ih_step, hm_flip]
    by_cases ha : v * a + z₀ ∈ TauCeti.filledHull C \ C <;>
      by_cases hodd' : Odd S'.card <;>
      simp [Xor, ha, hodd', hodd]

/-- **Segment crossing parity theorem.** Let `C ⊆ ℂ` be a Jordan curve, and let `t ↦ v * t + z₀`
be a straight segment on `[a, b]` (`a ≤ b`) starting outside `TauCeti.filledHull C`, ending off
`C`, and intersecting `C` only at parameters inside a finite set `S ⊆ Ioo a b`, at each of which
`C` is adherent from both sides of the segment. Then the terminal point `v * b + z₀` lies in the
interior `TauCeti.filledHull C \ C` if and only if `S.card` is odd. -/
theorem mem_filledHull_sdiff_xor_odd_of_segment
    {C : Set ℂ} (hC : TauCeti.IsJordanCurve C) {v z₀ : ℂ} {a b : ℝ} (hab : a ≤ b)
    (ha_out : v * a + z₀ ∉ TauCeti.filledHull C) (hb_off : v * b + z₀ ∉ C)
    (S : Finset ℝ) (hS_sub : ∀ s ∈ S, s ∈ Ioo a b)
    (hcross : ∀ t ∈ Icc a b, v * t + z₀ ∈ C → t ∈ S)
    (hleft : ∀ s ∈ S, v * s + z₀ ∈ closure (C ∩ {q | 0 < ((q - (v * s + z₀)) / v).im}))
    (hright : ∀ s ∈ S, v * s + z₀ ∈ closure (C ∩ {q | ((q - (v * s + z₀)) / v).im < 0})) :
    v * b + z₀ ∈ TauCeti.filledHull C \ C ↔ Odd S.card := by
  have ha_off : v * a + z₀ ∉ C := fun h => ha_out (TauCeti.subset_filledHull h)
  have ha_not : v * a + z₀ ∉ TauCeti.filledHull C \ C := fun h => ha_out h.1
  have hmain := mem_filledHull_sdiff_iff_xor_odd_of_segment_aux
    hC v z₀ S.card a b S rfl hab ha_off hb_off hS_sub hcross hleft hright
  simpa [Xor, ha_not] using hmain

/-- **Downward vertical ray-crossing parity.** A point `z ∉ C` whose vertical line `re = z.re`
meets `C` below `z.im` only at a finite set `Y ⊆ Ioo y_bot z.im` of two-sided crossings (where
`z.re + y_bot * I ∉ filledHull C`) lies in `filledHull C \ C` if and only if `Odd Y.card`. -/
theorem mem_filledHull_sdiff_iff_odd_of_downwardSegment
    {C : Set ℂ} (hC : TauCeti.IsJordanCurve C) {z : ℂ} {y_bot : ℝ}
    (hbot_lt : y_bot < z.im) (hbot_out : (z.re : ℂ) + (y_bot : ℂ) * I ∉ TauCeti.filledHull C)
    (hz_off : z ∉ C) (Y : Finset ℝ) (hY_sub : ∀ y ∈ Y, y ∈ Ioo y_bot z.im)
    (hcross : ∀ y ∈ Icc y_bot z.im, (z.re : ℂ) + (y : ℂ) * I ∈ C → y ∈ Y)
    (hleft : ∀ y ∈ Y, (z.re : ℂ) + (y : ℂ) * I ∈ closure (C ∩ {q | q.re < z.re}))
    (hright : ∀ y ∈ Y, (z.re : ℂ) + (y : ℂ) * I ∈ closure (C ∩ {q | z.re < q.re})) :
    z ∈ TauCeti.filledHull C \ C ↔ Odd Y.card := by
  let S : Finset ℝ := Y.image (fun y => y - y_bot)
  have hS_card : S.card = Y.card := Finset.card_image_of_injective Y sub_left_injective
  have hseg := mem_filledHull_sdiff_xor_odd_of_segment hC (v := I)
    (z₀ := (z.re : ℂ) + (y_bot : ℂ) * I) (a := 0) (b := z.im - y_bot)
    (sub_nonneg.mpr hbot_lt.le) (by simpa using hbot_out)
    (by
      have hterm : I * ((z.im - y_bot : ℝ) : ℂ) + ((z.re : ℂ) + (y_bot : ℂ) * I) = z := by
        apply Complex.ext <;> simp
      rwa [hterm])
    S
    (by
      rintro s hs
      rcases Finset.mem_image.mp hs with ⟨y, hy, rfl⟩
      have hy_Ioo := hY_sub y hy
      exact ⟨sub_pos.mpr hy_Ioo.1, sub_lt_sub_right hy_Ioo.2 y_bot⟩)
    (by
      intro t ht htC
      refine Finset.mem_image.mpr ⟨y_bot + t, ?_, by ring⟩
      apply hcross (y_bot + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      convert htC using 1
      apply Complex.ext <;> simp; ring)
    (by
      rintro s hs
      rcases Finset.mem_image.mp hs with ⟨y, hy, rfl⟩
      have heq : I * ((y - y_bot : ℝ) : ℂ) + ((z.re : ℂ) + (y_bot : ℂ) * I) =
          (z.re : ℂ) + (y : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [heq]
      convert hleft y hy using 3
      ext q
      simp [Complex.div_I])
    (by
      rintro s hs
      rcases Finset.mem_image.mp hs with ⟨y, hy, rfl⟩
      have heq : I * ((y - y_bot : ℝ) : ℂ) + ((z.re : ℂ) + (y_bot : ℂ) * I) =
          (z.re : ℂ) + (y : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [heq]
      convert hright y hy using 3
      ext q
      simp [Complex.div_I])
  have hterm : I * ((z.im - y_bot : ℝ) : ℂ) + ((z.re : ℂ) + (y_bot : ℂ) * I) = z := by
    apply Complex.ext <;> simp
  rwa [hterm, hS_card] at hseg

/-- **Leftward horizontal ray-crossing parity.** A point `z ∉ C` whose horizontal line
`im = z.im` meets `C` to the left of `z.re` only at a finite set `X ⊆ Ioo x_left z.re` of
two-sided crossings (where `x_left + z.im * I ∉ filledHull C`) lies in `filledHull C \ C` if and
only if `Odd X.card`. -/
theorem mem_filledHull_sdiff_iff_odd_of_leftwardSegment
    {C : Set ℂ} (hC : TauCeti.IsJordanCurve C) {z : ℂ} {x_left : ℝ}
    (hleft_lt : x_left < z.re) (hleft_out : (x_left : ℂ) + (z.im : ℂ) * I ∉ TauCeti.filledHull C)
    (hz_off : z ∉ C) (X : Finset ℝ) (hX_sub : ∀ x ∈ X, x ∈ Ioo x_left z.re)
    (hcross : ∀ x ∈ Icc x_left z.re, (x : ℂ) + (z.im : ℂ) * I ∈ C → x ∈ X)
    (hbot : ∀ x ∈ X, (x : ℂ) + (z.im : ℂ) * I ∈ closure (C ∩ {q | q.im < z.im}))
    (htop : ∀ x ∈ X, (x : ℂ) + (z.im : ℂ) * I ∈ closure (C ∩ {q | z.im < q.im})) :
    z ∈ TauCeti.filledHull C \ C ↔ Odd X.card := by
  let S : Finset ℝ := X.image (fun x => x - x_left)
  have hS_card : S.card = X.card := Finset.card_image_of_injective X sub_left_injective
  have hseg := mem_filledHull_sdiff_xor_odd_of_segment hC (v := 1)
    (z₀ := (x_left : ℂ) + (z.im : ℂ) * I) (a := 0) (b := z.re - x_left)
    (sub_nonneg.mpr hleft_lt.le) (by simpa using hleft_out)
    (by
      have hterm : (1 : ℂ) * ((z.re - x_left : ℝ) : ℂ) + ((x_left : ℂ) + (z.im : ℂ) * I) = z := by
        apply Complex.ext <;> simp
      rwa [hterm])
    S
    (by
      rintro s hs
      rcases Finset.mem_image.mp hs with ⟨x, hx, rfl⟩
      have hx_Ioo := hX_sub x hx
      exact ⟨sub_pos.mpr hx_Ioo.1, sub_lt_sub_right hx_Ioo.2 x_left⟩)
    (by
      intro t ht htC
      refine Finset.mem_image.mpr ⟨x_left + t, ?_, by ring⟩
      apply hcross (x_left + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      convert htC using 1
      apply Complex.ext <;> simp; ring)
    (by
      rintro s hs
      rcases Finset.mem_image.mp hs with ⟨x, hx, rfl⟩
      have heq : (1 : ℂ) * ((x - x_left : ℝ) : ℂ) + ((x_left : ℂ) + (z.im : ℂ) * I) =
          (x : ℂ) + (z.im : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [heq]
      convert htop x hx using 3
      ext q
      simp [sub_pos])
    (by
      rintro s hs
      rcases Finset.mem_image.mp hs with ⟨x, hx, rfl⟩
      have heq : (1 : ℂ) * ((x - x_left : ℝ) : ℂ) + ((x_left : ℂ) + (z.im : ℂ) * I) =
          (x : ℂ) + (z.im : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [heq]
      convert hbot x hx using 3
      ext q
      simp)
  have hterm : (1 : ℂ) * ((z.re - x_left : ℝ) : ℂ) + ((x_left : ℂ) + (z.im : ℂ) * I) = z := by
    apply Complex.ext <;> simp
  rwa [hterm, hS_card] at hseg

/-- **One-sided derivative transversality bridge.** Suppose `γ : ℝ → ℂ` is continuous on `[a, b]`
and `φ : ℂ → ℝ` is any real-valued functional. If `t_l ∈ Ioc a b` and `t_r ∈ Ico a b` both evaluate
to `p` (`γ t_l = p`, `γ t_r = p`) and `φ ∘ γ` has nonzero left derivative `dl` at `t_l` and nonzero
right derivative `dr` at `t_r` of the same sign (`0 < dl * dr`), then `p` lies in the closure of
both `(γ '' Icc a b) ∩ {q | φ q < φ p}` and `(γ '' Icc a b) ∩ {q | φ p < φ q}`.
Setting `t_l = t_r = t₀` handles interior crossings; setting `t_l = b` and `t_r = a` handles
the periodic seam. -/
theorem mem_closure_inter_lt_and_gt_of_hasDerivWithinAt
    {γ : ℝ → ℂ} {φ : ℂ → ℝ} {a b t_l t_r dl dr : ℝ} {p : ℂ}
    (hγ : ContinuousOn γ (Icc a b))
    (htl : t_l ∈ Ioc a b) (htr : t_r ∈ Ico a b)
    (hpl : γ t_l = p) (hpr : γ t_r = p)
    (hdl : HasDerivWithinAt (φ ∘ γ) dl (Iio t_l) t_l)
    (hdr : HasDerivWithinAt (φ ∘ γ) dr (Ioi t_r) t_r)
    (hsame : 0 < dl * dr) :
    p ∈ closure ((γ '' Icc a b) ∩ {q | φ q < φ p}) ∧
      p ∈ closure ((γ '' Icc a b) ∩ {q | φ p < φ q}) := by
  have hIcc_l : ∀ᶠ t in 𝓝[<] t_l, t ∈ Icc a b :=
    mem_of_superset (Ioo_mem_nhdsLT htl.1) fun x hx => ⟨hx.1.le, hx.2.le.trans htl.2⟩
  have hIcc_r : ∀ᶠ t in 𝓝[>] t_r, t ∈ Icc a b :=
    mem_of_superset (Ioo_mem_nhdsGT htr.2) fun x hx => ⟨htr.1.trans hx.1.le, hx.2.le⟩
  have htend_l : Tendsto γ (𝓝[<] t_l) (𝓝 p) := by
    rw [← hpl]
    exact (hγ.continuousWithinAt ⟨htl.1.le, htl.2⟩).mono_left <|
      nhdsWithin_le_iff.mpr hIcc_l
  have htend_r : Tendsto γ (𝓝[>] t_r) (𝓝 p) := by
    rw [← hpr]
    exact (hγ.continuousWithinAt ⟨htr.1, htr.2.le⟩).mono_left <|
      nhdsWithin_le_iff.mpr hIcc_r
  have hmem_of_lt : (∀ᶠ t in 𝓝[<] t_l, t ∈ Icc a b ∧ φ (γ t) < φ p) →
      p ∈ closure ((γ '' Icc a b) ∩ {q | φ q < φ p}) := fun hev =>
    mem_closure_of_tendsto htend_l (hev.mono fun t ht => ⟨⟨t, ht.1, rfl⟩, ht.2⟩)
  have hmem_of_lt' : (∀ᶠ t in 𝓝[>] t_r, t ∈ Icc a b ∧ φ (γ t) < φ p) →
      p ∈ closure ((γ '' Icc a b) ∩ {q | φ q < φ p}) := fun hev =>
    mem_closure_of_tendsto htend_r (hev.mono fun t ht => ⟨⟨t, ht.1, rfl⟩, ht.2⟩)
  have hmem_of_gt : (∀ᶠ t in 𝓝[<] t_l, t ∈ Icc a b ∧ φ p < φ (γ t)) →
      p ∈ closure ((γ '' Icc a b) ∩ {q | φ p < φ q}) := fun hev =>
    mem_closure_of_tendsto htend_l (hev.mono fun t ht => ⟨⟨t, ht.1, rfl⟩, ht.2⟩)
  have hmem_of_gt' : (∀ᶠ t in 𝓝[>] t_r, t ∈ Icc a b ∧ φ p < φ (γ t)) →
      p ∈ closure ((γ '' Icc a b) ∩ {q | φ p < φ q}) := fun hev =>
    mem_closure_of_tendsto htend_r (hev.mono fun t ht => ⟨⟨t, ht.1, rfl⟩, ht.2⟩)
  rcases mul_pos_iff.mp hsame with ⟨hdl_pos, hdr_pos⟩ | ⟨hdl_neg, hdr_neg⟩
  · have hl := hdl.eventually_nhdsLT_lt_of_pos hdl_pos
    have hr := hdr.eventually_nhdsGT_lt_of_pos hdr_pos
    refine ⟨hmem_of_lt (hIcc_l.and ?_), hmem_of_gt' (hIcc_r.and ?_)⟩
    · filter_upwards [hl] with t ht; simpa [hpl] using ht
    · filter_upwards [hr] with t ht; simpa [hpr] using ht
  · have hl := (hdl.neg).eventually_nhdsLT_lt_of_pos (neg_pos.mpr hdl_neg)
    have hr := (hdr.neg).eventually_nhdsGT_lt_of_pos (neg_pos.mpr hdr_neg)
    refine ⟨hmem_of_lt' (hIcc_r.and ?_), hmem_of_gt (hIcc_l.and ?_)⟩
    · filter_upwards [hr] with t ht
      have ht' : -(φ (γ t_r)) < -(φ (γ t)) := ht
      linarith [show φ (γ t_r) = φ p by rw [hpr]]
    · filter_upwards [hl] with t ht
      have ht' : -(φ (γ t)) < -(φ (γ t_l)) := ht
      linarith [show φ (γ t_l) = φ p by rw [hpl]]

end RayCrossingParity

/-! ### Part 4: Positive and Negative Witnesses on the Unit Circle -/

section Witnesses

/-- Positive witness: `signedWindingIndicator` evaluates to `1` at the center of the unit circle,
and `0 ∈ filledHull (sphere 0 1) \ sphere 0 1` is witnessed directly by downward ray-crossing
parity with a single crossing at `-I`. -/
theorem signedWindingIndicator_circleMap_center :
    signedWindingIndicator (circleMap 0 1) 0 (2 * Real.pi) 0 = 1 ∧
      (0 : ℂ) ∈ TauCeti.filledHull (sphere (0 : ℂ) 1) \ sphere (0 : ℂ) 1 := by
  have hC : TauCeti.IsJordanCurve (sphere (0 : ℂ) 1) := TauCeti.isJordanCurve_sphere 0 one_pos
  have hind : signedWindingIndicator (circleMap 0 1) 0 (2 * Real.pi) 0 = 1 := by
    rw [signedWindingIndicator_def,
      realWindingNumber_circleMap_eq_one_of_dist_lt one_pos (by simp),
      TauCeti.Contour.jordanSign_circleMap 0 one_ne_zero]
    simp
  have hmem : (0 : ℂ) ∈ TauCeti.filledHull (sphere (0 : ℂ) 1) \ sphere (0 : ℂ) 1 := by
    refine (mem_filledHull_sdiff_iff_odd_of_downwardSegment hC (z := 0) (y_bot := -2)
      (by norm_num) ?_ (by simp) {-1} ?_ ?_ ?_ ?_).mpr (by simp)
    · rw [TauCeti.filledHull_sphere 0 zero_le_one]
      norm_num [Complex.norm_def, Complex.normSq]
    · intro y hy
      rw [Finset.mem_singleton] at hy
      subst hy
      norm_num
    · intro y hy hyC
      rw [mem_sphere_zero_iff_norm] at hyC
      have hsq : Complex.normSq (((0 : ℂ).re : ℂ) + (y : ℂ) * I) = 1 := by
        rw [Complex.normSq_eq_norm_sq, hyC, one_pow]
      have hy2 : y * y = 1 := by
        simpa [Complex.normSq_apply] using hsq
      rcases mul_self_eq_one_iff.mp hy2 with rfl | rfl
      · exfalso
        have h10 : (1 : ℝ) ≤ (0 : ℂ).im := hy.2
        simp only [Complex.zero_im] at h10
        norm_num at h10
      · simp
    · intro y hy
      rw [Finset.mem_singleton] at hy
      subst hy
      refine mem_closure_iff_nhds.mpr fun U hU => ?_
      obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hU
      let s : ℝ := min (δ / 2) (1 / 4)
      let t : ℝ := Real.pi * 3 / 2 - s
      have ht_small : 0 < s := lt_min (half_pos hδpos) (by norm_num)
      have ht_le : s ≤ δ / 2 := min_le_left _ _
      have ht_le2 : s ≤ 1 / 4 := min_le_right _ _
      let q : ℂ := circleMap 0 1 t
      have hq_sphere : q ∈ sphere (0 : ℂ) 1 := by simp [q]
      have hq_re : q.re < 0 := by
        have hsin : 0 < Real.sin s :=
          Real.sin_pos_of_pos_of_lt_pi ht_small (by linarith [Real.pi_gt_three])
        have hre : q.re = Real.cos t := by simp [q, circleMap]
        have hcos : Real.cos t = -Real.sin s := by
          dsimp [t]
          rw [Real.cos_sub, show Real.pi * 3 / 2 = Real.pi + Real.pi / 2 by ring,
            Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_pi, Real.cos_pi]
          ring
        linarith
      have hdist : dist q (((0 : ℂ).re : ℂ) + ((-1 : ℝ) : ℂ) * I) < δ := by
        have hbase : (((0 : ℂ).re : ℂ) + ((-1 : ℝ) : ℂ) * I) =
            circleMap 0 1 (Real.pi * 3 / 2) := by
          rw [circleMap_zero, show (Real.pi * 3 / 2 : ℝ) = Real.pi + Real.pi / 2 by ring,
            ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
            ofReal_div, ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
          simp
        rw [hbase]
        have hlip : dist (circleMap 0 1 t) (circleMap 0 1 (Real.pi * 3 / 2)) ≤
            1 * dist t (Real.pi * 3 / 2) := by
          have := Convex.lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℝ)
            (f := circleMap 0 1) (s := univ) (C := 1)
            (fun x _ => (hasDerivAt_circleMap 0 1 x).differentiableAt)
            (fun x _ => by
              rw [(hasDerivAt_circleMap 0 1 x).deriv]
              simp [circleMap]) convex_univ
          simpa using this.dist_le_mul t (mem_univ t) (Real.pi * 3 / 2)
            (mem_univ (Real.pi * 3 / 2))
        have hnorm : dist t (Real.pi * 3 / 2) = s := by
          dsimp [t]
          rw [Real.dist_eq, show Real.pi * 3 / 2 - s - Real.pi * 3 / 2 = -s by ring]
          simp [abs_of_pos ht_small]
        linarith
      exact ⟨q, hδ hdist, hq_sphere, hq_re⟩
    · intro y hy
      rw [Finset.mem_singleton] at hy
      subst hy
      refine mem_closure_iff_nhds.mpr fun U hU => ?_
      obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hU
      let s : ℝ := min (δ / 2) (1 / 4)
      let t : ℝ := Real.pi * 3 / 2 + s
      have ht_small : 0 < s := lt_min (half_pos hδpos) (by norm_num)
      have ht_le : s ≤ δ / 2 := min_le_left _ _
      have ht_le2 : s ≤ 1 / 4 := min_le_right _ _
      let q : ℂ := circleMap 0 1 t
      have hq_sphere : q ∈ sphere (0 : ℂ) 1 := by simp [q]
      have hq_re : 0 < q.re := by
        have hsin : 0 < Real.sin s :=
          Real.sin_pos_of_pos_of_lt_pi ht_small (by linarith [Real.pi_gt_three])
        have hre : q.re = Real.cos t := by simp [q, circleMap]
        have hcos : Real.cos t = Real.sin s := by
          dsimp [t]
          rw [Real.cos_add, show Real.pi * 3 / 2 = Real.pi + Real.pi / 2 by ring,
            Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_pi, Real.cos_pi]
          ring
        linarith
      have hdist : dist q (((0 : ℂ).re : ℂ) + ((-1 : ℝ) : ℂ) * I) < δ := by
        have hbase : (((0 : ℂ).re : ℂ) + ((-1 : ℝ) : ℂ) * I) =
            circleMap 0 1 (Real.pi * 3 / 2) := by
          rw [circleMap_zero, show (Real.pi * 3 / 2 : ℝ) = Real.pi + Real.pi / 2 by ring,
            ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
            ofReal_div, ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
          simp
        rw [hbase]
        have hlip : dist (circleMap 0 1 t) (circleMap 0 1 (Real.pi * 3 / 2)) ≤
            1 * dist t (Real.pi * 3 / 2) := by
          have := Convex.lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℝ)
            (f := circleMap 0 1) (s := univ) (C := 1)
            (fun x _ => (hasDerivAt_circleMap 0 1 x).differentiableAt)
            (fun x _ => by
              rw [(hasDerivAt_circleMap 0 1 x).deriv]
              simp [circleMap]) convex_univ
          simpa using this.dist_le_mul t (mem_univ t) (Real.pi * 3 / 2)
            (mem_univ (Real.pi * 3 / 2))
        have hnorm : dist t (Real.pi * 3 / 2) = s := by
          dsimp [t]
          rw [Real.dist_eq, show Real.pi * 3 / 2 + s - Real.pi * 3 / 2 = s by ring]
          simp [abs_of_pos ht_small]
        linarith
      exact ⟨q, hδ hdist, hq_sphere, hq_re⟩
  exact ⟨hind, hmem⟩

/-- Sharpness witness for the two-sided transversality hypothesis in
`Geometry.mem_filledHull_sdiff_iff_odd_of_downwardSegment`: on the unit circle `sphere (0 : ℂ) 1`,
the vertical segment from `1 - 2 * I` to `1 + 2 * I` starts outside `filledHull (sphere 0 1)`,
ends off `sphere (0 : ℂ) 1`, and meets `sphere (0 : ℂ) 1` at the single ordinate `Y = {0}` (so
`Odd Y.card`), yet `1 + 2 * I ∉ filledHull (sphere 0 1)`. -/
theorem exists_odd_nonTransverse_segment_notMem_filledHull :
    ∃ (C : Set ℂ) (z : ℂ) (Y : Finset ℝ),
      TauCeti.IsJordanCurve C ∧
      (-2 : ℝ) < z.im ∧
      (z.re : ℂ) + (-2 : ℂ) * I ∉ TauCeti.filledHull C ∧
      z ∉ C ∧
      (∀ y ∈ Y, y ∈ Ioo (-2 : ℝ) z.im ∧ (z.re : ℂ) + (y : ℂ) * I ∈ C) ∧
      (∀ y ∈ Icc (-2 : ℝ) z.im, (z.re : ℂ) + (y : ℂ) * I ∈ C → y ∈ Y) ∧
      Odd Y.card ∧
      z ∉ TauCeti.filledHull C := by
  refine ⟨sphere (0 : ℂ) 1, 1 + 2 * I, {0}, TauCeti.isJordanCurve_sphere 0 one_pos,
    by norm_num, ?_, ?_, ?_, ?_, by simp, ?_⟩
  · rw [TauCeti.filledHull_sphere 0 zero_le_one]
    norm_num [Complex.norm_def, Complex.normSq]
  · simp [Complex.norm_def, Complex.normSq]
  · intro y hy
    rw [Finset.mem_singleton] at hy
    subst hy
    refine ⟨by norm_num, ?_⟩
    simp
  · intro y _ hyC
    rw [mem_sphere_zero_iff_norm] at hyC
    have hsq : Complex.normSq (((1 + 2 * I).re : ℂ) + (y : ℂ) * I) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hyC, one_pow]
    have hy2 : 1 + y * y = 1 := by
      simpa [Complex.normSq_apply] using hsq
    have hy0 : y = 0 := mul_self_eq_zero.mp (by linarith)
    simp [hy0]
  · rw [TauCeti.filledHull_sphere 0 zero_le_one]
    norm_num [Complex.norm_def, Complex.normSq]

end Witnesses

end Geometry

end
