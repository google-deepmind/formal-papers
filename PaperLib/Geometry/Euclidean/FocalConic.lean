/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Planar Focal Conics and Trigonometric/Hyperbolic Parametrizations

Pins-and-string characterizations of standard focal ellipses and focal hyperbolas in
`EuclideanSpace ℝ (Fin 2)` with symmetric foci `(-c, 0)` and `(c, 0)`, together with triangle-
inequality emptiness criteria, reflection symmetry, trigonometric and hyperbolic parametrizations,
norm-to-parameter bounds via `Real.arcosh`, and concrete non-degenerate witnesses. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `EuclideanGeometry.focalPointLeft`, `EuclideanGeometry.focalPointRight`: symmetric focal points
  `(-c, 0)` and `(c, 0)` in `EuclideanSpace ℝ (Fin 2)`.
* `EuclideanGeometry.focalEllipse`, `EuclideanGeometry.focalHyperbolaPos`,
  `EuclideanGeometry.focalHyperbolaNeg`, `EuclideanGeometry.focalHyperbola`: pins-and-string
  focal ellipse and half-hyperbola / full-hyperbola loci.
* `EuclideanGeometry.focalEllipseParam`, `EuclideanGeometry.focalHyperbolaPosParam`,
  `EuclideanGeometry.focalHyperbolaNegParam`: trigonometric and hyperbolic coordinate maps.

## Main results

* `EuclideanGeometry.dist_focalPointLeft_focalPointRight`,
  `EuclideanGeometry.focalEllipse_eq_empty_of_lt`,
  `EuclideanGeometry.focalHyperbolaPos_eq_empty_of_lt`,
  `EuclideanGeometry.focalHyperbolaNeg_eq_empty_of_lt`,
  `EuclideanGeometry.focalHyperbola_eq_empty_of_lt`,
  `EuclideanGeometry.neg_mem_focalHyperbolaPos_iff`,
  `EuclideanGeometry.focalHyperbolaNeg_eq_neg_focalHyperbolaPos`: focal distance,
  triangle-inequality emptiness criteria, and origin-reflection symmetry.
* `EuclideanGeometry.focalEllipseParam_mem_focalEllipse`,
  `EuclideanGeometry.focalHyperbolaPosParam_mem`, `EuclideanGeometry.focalHyperbolaNegParam_mem`,
  `EuclideanGeometry.focalEllipse_eq_image_Icc`, `EuclideanGeometry.focalEllipse_eq_range`,
  `EuclideanGeometry.focalHyperbolaPos_eq_range`, `EuclideanGeometry.focalHyperbolaNeg_eq_range`:
  exact trigonometric and hyperbolic parametric characterizations.
* `EuclideanGeometry.norm_sq_focalHyperbolaPosParam`,
  `EuclideanGeometry.abs_le_arcosh_of_norm_focalHyperbolaPosParam_le`,
  `EuclideanGeometry.focalEllipse_subset_closedBall`: norm identities, hyperbolic parameter
  truncation bounds, and closed-ball containment.

## References

* M. Berger, *Geometry II*, Springer, 1987, `doi:10.1007/978-3-540-93816-3`.
* H. S. M. Coxeter and S. L. Greitzer, *Geometry Revisited*, Mathematical Association of America,
  1967, `doi:10.5948/upo9780883859346`.
* João Domingos, João Xavier, *Robust Target Localization in 2D: A Value-at-Risk Approach*,
  arXiv:2307.00548 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Real InnerProductSpace

namespace EuclideanGeometry

/-! ### Private Coordinate Helpers -/

private lemma fin2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma fin2_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin2_inner_eq]
  ring

private lemma fin2_dist_sq_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, fin2_norm_sq_eq]
  simp

private lemma fin2_dist_eq_sqrt (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y = Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, fin2_dist_sq_eq]

/-! ### Section 1: Symmetric Focal Points and Pins-and-String Conics -/

section Definitions

/-- Left symmetric focal point `(-c, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def focalPointLeft (c : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-c, 0]

/-- Definitional unfolding of `EuclideanGeometry.focalPointLeft`. -/
theorem focalPointLeft_def (c : ℝ) : focalPointLeft c = WithLp.toLp 2 ![-c, 0] := rfl

@[simp, grind =]
theorem focalPointLeft_zero (c : ℝ) : focalPointLeft c 0 = -c := rfl

@[simp, grind =]
theorem focalPointLeft_one (c : ℝ) : focalPointLeft c 1 = 0 := rfl

/-- Right symmetric focal point `(c, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def focalPointRight (c : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![c, 0]

/-- Definitional unfolding of `EuclideanGeometry.focalPointRight`. -/
theorem focalPointRight_def (c : ℝ) : focalPointRight c = WithLp.toLp 2 ![c, 0] := rfl

@[simp, grind =]
theorem focalPointRight_zero (c : ℝ) : focalPointRight c 0 = c := rfl

@[simp, grind =]
theorem focalPointRight_one (c : ℝ) : focalPointRight c 1 = 0 := rfl

@[simp]
theorem neg_focalPointLeft (c : ℝ) : -focalPointLeft c = focalPointRight c := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem neg_focalPointRight (c : ℝ) : -focalPointRight c = focalPointLeft c := by
  ext i
  fin_cases i <;> simp

private lemma dist_focalPointLeft_eq (x : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    dist x (focalPointLeft c) = Real.sqrt ((x 0 + c) ^ 2 + x 1 ^ 2) := by
  rw [fin2_dist_eq_sqrt]
  simp only [focalPointLeft_zero, focalPointLeft_one, sub_neg_eq_add, sub_zero]

private lemma dist_focalPointRight_eq (x : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    dist x (focalPointRight c) = Real.sqrt ((x 0 - c) ^ 2 + x 1 ^ 2) := by
  rw [fin2_dist_eq_sqrt]
  simp only [focalPointRight_zero, focalPointRight_one, sub_zero]

/-- Distance between the symmetric focal points `(-c, 0)` and `(c, 0)` for `0 ≤ c`. -/
theorem dist_focalPointLeft_focalPointRight {c : ℝ} (hc : 0 ≤ c) :
    dist (focalPointLeft c) (focalPointRight c) = 2 * c := by
  rw [dist_focalPointRight_eq, focalPointLeft_zero, focalPointLeft_one]
  rw [show (-c - c) ^ 2 + (0 : ℝ) ^ 2 = (2 * c) ^ 2 by ring, Real.sqrt_sq (by linarith)]

/-- Standard pins-and-string focal ellipse `{x | dist x (-c, 0) + dist x (c, 0) = k}`. -/
@[expose] def focalEllipse (c k : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | dist x (focalPointLeft c) + dist x (focalPointRight c) = k}

/-- Definitional unfolding of `EuclideanGeometry.focalEllipse`. -/
theorem focalEllipse_def (c k : ℝ) :
    focalEllipse c k = {x | dist x (focalPointLeft c) + dist x (focalPointRight c) = k} := rfl

@[simp, grind =]
theorem mem_focalEllipse_iff (c k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ focalEllipse c k ↔ dist x (focalPointLeft c) + dist x (focalPointRight c) = k :=
  Iff.rfl

/-- Positive branch of the standard pins-and-string focal hyperbola
`{x | dist x (-c, 0) - dist x (c, 0) = k}`. -/
@[expose] def focalHyperbolaPos (c k : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | dist x (focalPointLeft c) - dist x (focalPointRight c) = k}

/-- Definitional unfolding of `EuclideanGeometry.focalHyperbolaPos`. -/
theorem focalHyperbolaPos_def (c k : ℝ) :
    focalHyperbolaPos c k = {x | dist x (focalPointLeft c) - dist x (focalPointRight c) = k} :=
  rfl

@[simp, grind =]
theorem mem_focalHyperbolaPos_iff (c k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ focalHyperbolaPos c k ↔ dist x (focalPointLeft c) - dist x (focalPointRight c) = k :=
  Iff.rfl

/-- Negative branch of the standard pins-and-string focal hyperbola
`{x | dist x (-c, 0) - dist x (c, 0) = -k}`. -/
@[expose] def focalHyperbolaNeg (c k : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | dist x (focalPointLeft c) - dist x (focalPointRight c) = -k}

/-- Definitional unfolding of `EuclideanGeometry.focalHyperbolaNeg`. -/
theorem focalHyperbolaNeg_def (c k : ℝ) :
    focalHyperbolaNeg c k = {x | dist x (focalPointLeft c) - dist x (focalPointRight c) = -k} :=
  rfl

@[simp, grind =]
theorem mem_focalHyperbolaNeg_iff (c k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ focalHyperbolaNeg c k ↔ dist x (focalPointLeft c) - dist x (focalPointRight c) = -k :=
  Iff.rfl

/-- Full standard pins-and-string focal hyperbola `focalHyperbolaPos c k ∪ focalHyperbolaNeg c k`.
-/
@[expose] def focalHyperbola (c k : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  focalHyperbolaPos c k ∪ focalHyperbolaNeg c k

/-- Definitional unfolding of `EuclideanGeometry.focalHyperbola`. -/
theorem focalHyperbola_def (c k : ℝ) :
    focalHyperbola c k = focalHyperbolaPos c k ∪ focalHyperbolaNeg c k := rfl

@[simp, grind =]
theorem mem_focalHyperbola_iff (c k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ focalHyperbola c k ↔
      dist x (focalPointLeft c) - dist x (focalPointRight c) = k ∨
        dist x (focalPointLeft c) - dist x (focalPointRight c) = -k :=
  Iff.rfl

end Definitions

/-! ### Section 2: Emptiness Criteria and Reflection Symmetry -/

section EmptinessAndSymmetry

/-- When `0 ≤ c` and `k < 2 * c`, the focal ellipse `focalEllipse c k` is empty by the triangle
inequality. -/
theorem focalEllipse_eq_empty_of_lt {c k : ℝ} (hc : 0 ≤ c) (h : k < 2 * c) :
    focalEllipse c k = ∅ := by
  ext x
  simp only [mem_focalEllipse_iff, mem_empty_iff_false, iff_false]
  intro hx
  have htri : dist (focalPointLeft c) (focalPointRight c) ≤
      dist x (focalPointLeft c) + dist x (focalPointRight c) := by
    rw [dist_comm x (focalPointLeft c)]
    exact dist_triangle (focalPointLeft c) x (focalPointRight c)
  rw [dist_focalPointLeft_focalPointRight hc, hx] at htri
  linarith

/-- When `0 ≤ c` and `2 * c < k`, the positive half-hyperbola `focalHyperbolaPos c k` is empty
by the reverse triangle inequality. -/
theorem focalHyperbolaPos_eq_empty_of_lt {c k : ℝ} (hc : 0 ≤ c) (h : 2 * c < k) :
    focalHyperbolaPos c k = ∅ := by
  ext x
  simp only [mem_focalHyperbolaPos_iff, mem_empty_iff_false, iff_false]
  intro hx
  have htri : dist x (focalPointLeft c) ≤
      dist x (focalPointRight c) + dist (focalPointRight c) (focalPointLeft c) :=
    dist_triangle x (focalPointRight c) (focalPointLeft c)
  rw [dist_comm (focalPointRight c) (focalPointLeft c),
    dist_focalPointLeft_focalPointRight hc] at htri
  linarith

/-- When `0 ≤ c` and `2 * c < k`, the negative half-hyperbola `focalHyperbolaNeg c k` is empty
by the reverse triangle inequality. -/
theorem focalHyperbolaNeg_eq_empty_of_lt {c k : ℝ} (hc : 0 ≤ c) (h : 2 * c < k) :
    focalHyperbolaNeg c k = ∅ := by
  ext x
  simp only [mem_focalHyperbolaNeg_iff, mem_empty_iff_false, iff_false]
  intro hx
  have htri : dist x (focalPointRight c) ≤
      dist x (focalPointLeft c) + dist (focalPointLeft c) (focalPointRight c) :=
    dist_triangle x (focalPointLeft c) (focalPointRight c)
  rw [dist_focalPointLeft_focalPointRight hc] at htri
  linarith

/-- When `0 ≤ c` and `2 * c < k`, the full focal hyperbola `focalHyperbola c k` is empty. -/
theorem focalHyperbola_eq_empty_of_lt {c k : ℝ} (hc : 0 ≤ c) (h : 2 * c < k) :
    focalHyperbola c k = ∅ := by
  rw [focalHyperbola_def, focalHyperbolaPos_eq_empty_of_lt hc h,
    focalHyperbolaNeg_eq_empty_of_lt hc h, union_empty]

/-- Negation swaps membership between `focalHyperbolaPos c k` and `focalHyperbolaNeg c k`. -/
theorem neg_mem_focalHyperbolaPos_iff (c k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    -x ∈ focalHyperbolaPos c k ↔ x ∈ focalHyperbolaNeg c k := by
  simp only [mem_focalHyperbolaPos_iff, mem_focalHyperbolaNeg_iff]
  have h1 : dist (-x) (focalPointLeft c) = dist x (focalPointRight c) := by
    rw [← neg_focalPointRight c, dist_neg_neg]
  have h2 : dist (-x) (focalPointRight c) = dist x (focalPointLeft c) := by
    rw [← neg_focalPointLeft c, dist_neg_neg]
  rw [h1, h2]
  constructor <;> intro h <;> linarith

/-- The negative half-hyperbola `focalHyperbolaNeg c k` is the origin reflection of
`focalHyperbolaPos c k`. -/
theorem focalHyperbolaNeg_eq_neg_focalHyperbolaPos (c k : ℝ) :
    focalHyperbolaNeg c k = Neg.neg '' focalHyperbolaPos c k := by
  ext x
  rw [mem_image]
  constructor
  · intro hx
    exact ⟨-x, (neg_mem_focalHyperbolaPos_iff c k x).mpr hx, neg_neg x⟩
  · rintro ⟨y, hy, rfl⟩
    have hy' : -(-y) ∈ focalHyperbolaPos c k := by simpa using hy
    exact (neg_mem_focalHyperbolaPos_iff c k (-y)).mp hy'

end EmptinessAndSymmetry

/-! ### Section 3: Trigonometric and Hyperbolic Parametrizations -/

section Parametrizations

/-- Standard trigonometric parametrization of the focal ellipse:
`θ ↦ ((k / 2) * cos θ, √(k ^ 2 / 4 - c ^ 2) * sin θ)`. -/
@[expose] noncomputable def focalEllipseParam (c k θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(k / 2) * Real.cos θ, Real.sqrt (k ^ 2 / 4 - c ^ 2) * Real.sin θ]

/-- Definitional unfolding of `EuclideanGeometry.focalEllipseParam`. -/
theorem focalEllipseParam_def (c k θ : ℝ) :
    focalEllipseParam c k θ =
      WithLp.toLp 2 ![(k / 2) * Real.cos θ, Real.sqrt (k ^ 2 / 4 - c ^ 2) * Real.sin θ] := rfl

@[simp, grind =]
theorem focalEllipseParam_zero (c k θ : ℝ) :
    focalEllipseParam c k θ 0 = (k / 2) * Real.cos θ := rfl

@[simp, grind =]
theorem focalEllipseParam_one (c k θ : ℝ) :
    focalEllipseParam c k θ 1 = Real.sqrt (k ^ 2 / 4 - c ^ 2) * Real.sin θ := rfl

/-- Standard hyperbolic parametrization of the positive half-hyperbola:
`t ↦ ((k / 2) * cosh t, √(c ^ 2 - k ^ 2 / 4) * sinh t)`. -/
@[expose] noncomputable def focalHyperbolaPosParam (c k t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(k / 2) * Real.cosh t, Real.sqrt (c ^ 2 - k ^ 2 / 4) * Real.sinh t]

/-- Definitional unfolding of `EuclideanGeometry.focalHyperbolaPosParam`. -/
theorem focalHyperbolaPosParam_def (c k t : ℝ) :
    focalHyperbolaPosParam c k t =
      WithLp.toLp 2 ![(k / 2) * Real.cosh t, Real.sqrt (c ^ 2 - k ^ 2 / 4) * Real.sinh t] :=
  rfl

@[simp, grind =]
theorem focalHyperbolaPosParam_zero (c k t : ℝ) :
    focalHyperbolaPosParam c k t 0 = (k / 2) * Real.cosh t := rfl

@[simp, grind =]
theorem focalHyperbolaPosParam_one (c k t : ℝ) :
    focalHyperbolaPosParam c k t 1 = Real.sqrt (c ^ 2 - k ^ 2 / 4) * Real.sinh t := rfl

/-- Standard hyperbolic parametrization of the negative half-hyperbola:
`t ↦ (-(k / 2) * cosh t, √(c ^ 2 - k ^ 2 / 4) * sinh t)`. -/
@[expose] noncomputable def focalHyperbolaNegParam (c k t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(k / 2) * Real.cosh t, Real.sqrt (c ^ 2 - k ^ 2 / 4) * Real.sinh t]

/-- Definitional unfolding of `EuclideanGeometry.focalHyperbolaNegParam`. -/
theorem focalHyperbolaNegParam_def (c k t : ℝ) :
    focalHyperbolaNegParam c k t =
      WithLp.toLp 2 ![-(k / 2) * Real.cosh t, Real.sqrt (c ^ 2 - k ^ 2 / 4) * Real.sinh t] :=
  rfl

@[simp, grind =]
theorem focalHyperbolaNegParam_zero (c k t : ℝ) :
    focalHyperbolaNegParam c k t 0 = -(k / 2) * Real.cosh t := rfl

@[simp, grind =]
theorem focalHyperbolaNegParam_one (c k t : ℝ) :
    focalHyperbolaNegParam c k t 1 = Real.sqrt (c ^ 2 - k ^ 2 / 4) * Real.sinh t := rfl

private lemma neg_focalHyperbolaPosParam (c k t : ℝ) :
    -focalHyperbolaPosParam c k t = focalHyperbolaNegParam c k (-t) := by
  ext i
  fin_cases i <;> simp

private lemma neg_focalHyperbolaNegParam (c k t : ℝ) :
    -focalHyperbolaNegParam c k t = focalHyperbolaPosParam c k (-t) := by
  ext i
  fin_cases i <;> simp

/-- Every point `focalEllipseParam c k θ` lies on `focalEllipse c k` whenever `0 ≤ c` and
`2 * c ≤ k`. -/
theorem focalEllipseParam_mem_focalEllipse {c k : ℝ} (hc : 0 ≤ c) (hck : 2 * c ≤ k) (θ : ℝ) :
    focalEllipseParam c k θ ∈ focalEllipse c k := by
  rw [mem_focalEllipse_iff, dist_focalPointLeft_eq, dist_focalPointRight_eq]
  simp only [focalEllipseParam_zero, focalEllipseParam_one]
  have hb : 0 ≤ k ^ 2 / 4 - c ^ 2 := by nlinarith
  have h1 : ((k / 2) * Real.cos θ + c) ^ 2 +
      (Real.sqrt (k ^ 2 / 4 - c ^ 2) * Real.sin θ) ^ 2 = (k / 2 + c * Real.cos θ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hb, Real.sin_sq]
    ring
  have h2 : ((k / 2) * Real.cos θ - c) ^ 2 +
      (Real.sqrt (k ^ 2 / 4 - c ^ 2) * Real.sin θ) ^ 2 = (k / 2 - c * Real.cos θ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hb, Real.sin_sq]
    ring
  have hcos : -1 ≤ Real.cos θ ∧ Real.cos θ ≤ 1 := abs_le.mp (Real.abs_cos_le_one θ)
  have hpos1 : 0 ≤ k / 2 + c * Real.cos θ := by nlinarith
  have hpos2 : 0 ≤ k / 2 - c * Real.cos θ := by nlinarith
  rw [h1, h2, Real.sqrt_sq hpos1, Real.sqrt_sq hpos2]
  ring

/-- Every point `focalHyperbolaPosParam c k t` lies on `focalHyperbolaPos c k` whenever `0 ≤ k`
and `k ≤ 2 * c`. -/
theorem focalHyperbolaPosParam_mem {c k : ℝ} (hk0 : 0 ≤ k) (hkc : k ≤ 2 * c) (t : ℝ) :
    focalHyperbolaPosParam c k t ∈ focalHyperbolaPos c k := by
  rw [mem_focalHyperbolaPos_iff, dist_focalPointLeft_eq, dist_focalPointRight_eq]
  simp only [focalHyperbolaPosParam_zero, focalHyperbolaPosParam_one]
  have hb : 0 ≤ c ^ 2 - k ^ 2 / 4 := by nlinarith
  have h1 : ((k / 2) * Real.cosh t + c) ^ 2 +
      (Real.sqrt (c ^ 2 - k ^ 2 / 4) * Real.sinh t) ^ 2 = (c * Real.cosh t + k / 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hb, Real.sinh_sq]
    ring
  have h2 : ((k / 2) * Real.cosh t - c) ^ 2 +
      (Real.sqrt (c ^ 2 - k ^ 2 / 4) * Real.sinh t) ^ 2 = (c * Real.cosh t - k / 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hb, Real.sinh_sq]
    ring
  have hcosh : 1 ≤ Real.cosh t := Real.one_le_cosh t
  have hpos1 : 0 ≤ c * Real.cosh t + k / 2 := by nlinarith
  have hpos2 : 0 ≤ c * Real.cosh t - k / 2 := by nlinarith
  rw [h1, h2, Real.sqrt_sq hpos1, Real.sqrt_sq hpos2]
  ring

/-- Every point `focalHyperbolaNegParam c k t` lies on `focalHyperbolaNeg c k` whenever `0 ≤ k`
and `k ≤ 2 * c`. -/
theorem focalHyperbolaNegParam_mem {c k : ℝ} (hk0 : 0 ≤ k) (hkc : k ≤ 2 * c) (t : ℝ) :
    focalHyperbolaNegParam c k t ∈ focalHyperbolaNeg c k := by
  rw [← neg_mem_focalHyperbolaPos_iff, neg_focalHyperbolaNegParam]
  exact focalHyperbolaPosParam_mem hk0 hkc (-t)

/-- Trigonometric parametrization of `focalEllipse c k` over `[0, 2 * π]` whenever `0 ≤ c` and
`2 * c ≤ k`. -/
theorem focalEllipse_eq_image_Icc {c k : ℝ} (hc : 0 ≤ c) (hck : 2 * c ≤ k) :
    focalEllipse c k = focalEllipseParam c k '' Set.Icc 0 (2 * π) := by
  apply Subset.antisymm
  · intro p hp
    rw [mem_focalEllipse_iff, dist_focalPointLeft_eq, dist_focalPointRight_eq] at hp
    set r₁ := Real.sqrt ((p 0 + c) ^ 2 + p 1 ^ 2)
    set r₂ := Real.sqrt ((p 0 - c) ^ 2 + p 1 ^ 2)
    have hr₁_nonneg : 0 ≤ r₁ := Real.sqrt_nonneg _
    have hr₂_nonneg : 0 ≤ r₂ := Real.sqrt_nonneg _
    have hr₁_sq : r₁ ^ 2 = (p 0 + c) ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
    have hr₂_sq : r₂ ^ 2 = (p 0 - c) ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
    -- Step 1: Handle the degenerate case `k = 0` (`c = 0`, `p = 0`).
    rcases eq_or_lt_of_le (by linarith : 0 ≤ k) with rfl | hk_pos
    · have hc0 : c = 0 := by linarith
      subst hc0
      have hr₁0 : r₁ = 0 := by linarith
      rw [hr₁0] at hr₁_sq
      have hp0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      have hp1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      refine ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, ?_⟩
      ext i
      fin_cases i <;> simp [hp0, hp1]
    -- Step 2: Express `r₁`, `|2 * p 0 / k| ≤ 1`, and `p 1 ^ 2` algebraically.
    · have hdiff : (r₁ - r₂) * k = 4 * c * p 0 := by
        calc
          (r₁ - r₂) * k = (r₁ - r₂) * (r₁ + r₂) := by rw [hp]
          _ = r₁ ^ 2 - r₂ ^ 2 := by ring
          _ = ((p 0 + c) ^ 2 + p 1 ^ 2) - ((p 0 - c) ^ 2 + p 1 ^ 2) := by rw [hr₁_sq, hr₂_sq]
          _ = 4 * c * p 0 := by ring
      have hk0 : k ≠ 0 := hk_pos.ne'
      have hr₁_eq : r₁ = k / 2 + 2 * c * p 0 / k := by
        field_simp
        nlinarith [hdiff]
      have hx_le : |2 * p 0 / k| ≤ 1 := by
        have h1 : |p 0 + c| ≤ r₁ := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (p 1)])
        have h2 : |p 0 - c| ≤ r₂ := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (p 1)])
        have h3 : |2 * p 0| ≤ |p 0 + c| + |p 0 - c| := by
          simpa [show (2 * p 0 : ℝ) = (p 0 + c) + (p 0 - c) by ring] using
            abs_add_le (p 0 + c) (p 0 - c)
        rw [abs_div, abs_of_pos hk_pos, div_le_one hk_pos]
        linarith
      have hy_sq : p 1 ^ 2 = (k ^ 2 / 4 - c ^ 2) * (1 - (2 * p 0 / k) ^ 2) := by
        have hp1_eq : p 1 ^ 2 = r₁ ^ 2 - (p 0 + c) ^ 2 := by linarith
        rw [hp1_eq, hr₁_eq]
        field_simp
        ring
      -- Step 3: Invert via `arccos` on the upper or lower half-plane.
      have hb_nonneg : 0 ≤ k ^ 2 / 4 - c ^ 2 := by nlinarith
      set u := 2 * p 0 / k
      have hu_mem : u ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx_le
      have hsqrt_sin : Real.sqrt (k ^ 2 / 4 - c ^ 2) * Real.sqrt (1 - u ^ 2) = |p 1| := by
        rw [← Real.sqrt_mul hb_nonneg, ← hy_sq, Real.sqrt_sq_eq_abs]
      rcases le_total 0 (p 1) with hp1_nonneg | hp1_nonpos
      · refine ⟨Real.arccos u,
          ⟨Real.arccos_nonneg u, by linarith [Real.arccos_le_pi u, Real.pi_pos]⟩, ?_⟩
        ext i
        fin_cases i
        · change focalEllipseParam c k (Real.arccos u) 0 = p 0
          rw [focalEllipseParam_zero, Real.cos_arccos hu_mem.1 hu_mem.2]
          dsimp [u]
          field_simp
        · change focalEllipseParam c k (Real.arccos u) 1 = p 1
          rw [focalEllipseParam_one, Real.sin_arccos, hsqrt_sin, abs_of_nonneg hp1_nonneg]
      · refine ⟨2 * π - Real.arccos u,
          ⟨by linarith [Real.arccos_le_pi u, Real.pi_pos], by linarith [Real.arccos_nonneg u]⟩, ?_⟩
        ext i
        fin_cases i
        · change focalEllipseParam c k (2 * π - Real.arccos u) 0 = p 0
          rw [focalEllipseParam_zero, Real.cos_two_pi_sub, Real.cos_arccos hu_mem.1 hu_mem.2]
          dsimp [u]
          field_simp
        · change focalEllipseParam c k (2 * π - Real.arccos u) 1 = p 1
          rw [focalEllipseParam_one, Real.sin_two_pi_sub, Real.sin_arccos, mul_neg, hsqrt_sin,
            abs_of_nonpos hp1_nonpos, neg_neg]
  · rintro _ ⟨θ, _, rfl⟩
    exact focalEllipseParam_mem_focalEllipse hc hck θ

/-- Full-range trigonometric parametrization of `focalEllipse c k` whenever `0 ≤ c` and
`2 * c ≤ k`. -/
theorem focalEllipse_eq_range {c k : ℝ} (hc : 0 ≤ c) (hck : 2 * c ≤ k) :
    focalEllipse c k = Set.range (focalEllipseParam c k) := by
  apply Subset.antisymm
  · rw [focalEllipse_eq_image_Icc hc hck]
    exact image_subset_range _ _
  · rintro _ ⟨θ, rfl⟩
    exact focalEllipseParam_mem_focalEllipse hc hck θ

/-- Full-range hyperbolic parametrization of `focalHyperbolaPos c k` whenever `0 < c`, `0 ≤ k`,
and `k ≤ 2 * c`. -/
theorem focalHyperbolaPos_eq_range {c k : ℝ} (hc : 0 < c) (hk0 : 0 ≤ k) (hkc : k ≤ 2 * c) :
    focalHyperbolaPos c k = Set.range (focalHyperbolaPosParam c k) := by
  apply Subset.antisymm
  · intro p hp
    rw [mem_focalHyperbolaPos_iff, dist_focalPointLeft_eq, dist_focalPointRight_eq] at hp
    set r₁ := Real.sqrt ((p 0 + c) ^ 2 + p 1 ^ 2)
    set r₂ := Real.sqrt ((p 0 - c) ^ 2 + p 1 ^ 2)
    have hr₁_sq : r₁ ^ 2 = (p 0 + c) ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
    have hr₂_sq : r₂ ^ 2 = (p 0 - c) ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
    -- Step 1: Express `p 0` and `p 1 ^ 2` via the normalized parameter `u = (r₂ + k / 2) / c ≥ 1`.
    have hc0 : c ≠ 0 := hc.ne'
    have hr₁_eq : r₁ = r₂ + k := by linarith
    have hp0_eq : p 0 = (k / 2) * ((r₂ + k / 2) / c) := by
      have hdiff : 4 * c * p 0 = r₁ ^ 2 - r₂ ^ 2 := by
        rw [hr₁_sq, hr₂_sq]
        ring
      rw [hr₁_eq] at hdiff
      field_simp
      linarith
    set u := (r₂ + k / 2) / c
    have hu_ge : 1 ≤ u := by
      have htri : dist (focalPointLeft c) (focalPointRight c) ≤
          dist p (focalPointLeft c) + dist p (focalPointRight c) := by
        rw [dist_comm p (focalPointLeft c)]
        exact dist_triangle (focalPointLeft c) p (focalPointRight c)
      rw [dist_focalPointLeft_focalPointRight hc.le, dist_focalPointLeft_eq,
        dist_focalPointRight_eq] at htri
      rw [le_div_iff₀ hc]
      linarith
    have hy_sq : p 1 ^ 2 = (c ^ 2 - k ^ 2 / 4) * (u ^ 2 - 1) := by
      have hp1_eq : p 1 ^ 2 = r₂ ^ 2 - (p 0 - c) ^ 2 := by linarith
      rw [hp1_eq, hp0_eq]
      simp only [u]
      field_simp
      ring
    -- Step 2: Recover the hyperbolic parameter `t` in the degenerate (`k = 2c`) and regular cases.
    rcases eq_or_lt_of_le hkc with hkc_eq | hkc_lt
    · have hp1_zero : p 1 = 0 :=
        sq_eq_zero_iff.mp (by rw [hy_sq, hkc_eq]; ring)
      refine ⟨Real.arcosh u, ?_⟩
      ext i
      fin_cases i
      · change focalHyperbolaPosParam c k (Real.arcosh u) 0 = p 0
        rw [focalHyperbolaPosParam_zero, Real.cosh_arcosh hu_ge]
        exact hp0_eq.symm
      · change focalHyperbolaPosParam c k (Real.arcosh u) 1 = p 1
        rw [focalHyperbolaPosParam_one, hkc_eq, hp1_zero]
        rw [show (c ^ 2 - (2 * c) ^ 2 / 4 : ℝ) = 0 by ring, Real.sqrt_zero, zero_mul]
    · set b := Real.sqrt (c ^ 2 - k ^ 2 / 4)
      have hb_sq : b ^ 2 = c ^ 2 - k ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
      have hb0 : b ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
      refine ⟨Real.arsinh (p 1 / b), ?_⟩
      ext i
      fin_cases i
      · change focalHyperbolaPosParam c k (Real.arsinh (p 1 / b)) 0 = p 0
        rw [focalHyperbolaPosParam_zero, Real.cosh_arsinh]
        have h1 : 1 + (p 1 / b) ^ 2 = u ^ 2 := by
          calc
            1 + (p 1 / b) ^ 2 = (b ^ 2 + p 1 ^ 2) / b ^ 2 := by field_simp
            _ = (b ^ 2 + b ^ 2 * (u ^ 2 - 1)) / b ^ 2 := by rw [hy_sq, ← hb_sq]
            _ = u ^ 2 := by field_simp; ring
        rw [h1, Real.sqrt_sq (by linarith)]
        exact hp0_eq.symm
      · change focalHyperbolaPosParam c k (Real.arsinh (p 1 / b)) 1 = p 1
        rw [focalHyperbolaPosParam_one, Real.sinh_arsinh]
        exact mul_div_cancel₀ (p 1) hb0
  · rintro _ ⟨t, rfl⟩
    exact focalHyperbolaPosParam_mem hk0 hkc t

/-- Full-range hyperbolic parametrization of `focalHyperbolaNeg c k` whenever `0 < c`, `0 ≤ k`,
and `k ≤ 2 * c`. -/
theorem focalHyperbolaNeg_eq_range {c k : ℝ} (hc : 0 < c) (hk0 : 0 ≤ k) (hkc : k ≤ 2 * c) :
    focalHyperbolaNeg c k = Set.range (focalHyperbolaNegParam c k) := by
  rw [focalHyperbolaNeg_eq_neg_focalHyperbolaPos, focalHyperbolaPos_eq_range hc hk0 hkc,
    ← Set.range_comp]
  ext p
  simp only [mem_range, Function.comp_apply]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨-t, (neg_focalHyperbolaPosParam c k t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨-t, by rw [neg_focalHyperbolaPosParam, neg_neg]⟩

end Parametrizations

/-! ### Section 4: Norm Identities, Truncation Bounds, and Concrete Witnesses -/

section BoundsAndWitnesses

/-- Exact Euclidean norm squared of `focalHyperbolaPosParam c k t` when `0 ≤ k` and `k ≤ 2 * c`:
`‖focalHyperbolaPosParam c k t‖ ^ 2 = c ^ 2 * cosh t ^ 2 - (c ^ 2 - k ^ 2 / 4)`. -/
theorem norm_sq_focalHyperbolaPosParam {c k t : ℝ} (hk0 : 0 ≤ k) (hkc : k ≤ 2 * c) :
    ‖focalHyperbolaPosParam c k t‖ ^ 2 = c ^ 2 * Real.cosh t ^ 2 - (c ^ 2 - k ^ 2 / 4) := by
  rw [fin2_norm_sq_eq]
  simp only [focalHyperbolaPosParam_zero, focalHyperbolaPosParam_one]
  have hb : 0 ≤ c ^ 2 - k ^ 2 / 4 := by nlinarith
  rw [mul_pow, mul_pow, Real.sq_sqrt hb, Real.sinh_sq]
  ring

/-- Hyperbolic parameter bound from a Euclidean norm bound on `focalHyperbolaPosParam c k t`:
if `0 < c`, `0 ≤ k`, `k ≤ 2 * c`, and `‖focalHyperbolaPosParam c k t‖ ≤ R`, then
`|t| ≤ Real.arcosh (√(((R ^ 2) + (c ^ 2 - k ^ 2 / 4)) / c ^ 2))`. -/
theorem abs_le_arcosh_of_norm_focalHyperbolaPosParam_le {c k t R : ℝ}
    (hc : 0 < c) (hk0 : 0 ≤ k) (hkc : k ≤ 2 * c)
    (hnorm : ‖focalHyperbolaPosParam c k t‖ ≤ R) :
    |t| ≤ Real.arcosh (Real.sqrt (((R ^ 2) + (c ^ 2 - k ^ 2 / 4)) / c ^ 2)) := by
  set Uhat := Real.sqrt (((R ^ 2) + (c ^ 2 - k ^ 2 / 4)) / c ^ 2)
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hsq_le : ‖focalHyperbolaPosParam c k t‖ ^ 2 ≤ R ^ 2 := by
    nlinarith [norm_nonneg (focalHyperbolaPosParam c k t)]
  rw [norm_sq_focalHyperbolaPosParam hk0 hkc] at hsq_le
  have hcosh_sq : Real.cosh t ^ 2 ≤ ((R ^ 2) + (c ^ 2 - k ^ 2 / 4)) / c ^ 2 := by
    rw [le_div_iff₀ hc2]
    linarith
  have hcosh_le : Real.cosh t ≤ Uhat := by
    rw [← Real.sqrt_sq (Real.cosh_pos t).le]
    exact Real.sqrt_le_sqrt hcosh_sq
  rw [← Real.arcosh_cosh_eq_abs t]
  exact (Real.arcosh_le_arcosh_iff (Real.one_le_cosh t)
    ((Real.one_le_cosh t).trans hcosh_le)).mpr hcosh_le

/-- Every point on `focalEllipse c k` lies in the closed ball `Metric.closedBall 0 (k / 2)`. -/
theorem focalEllipse_subset_closedBall (c k : ℝ) :
    focalEllipse c k ⊆ Metric.closedBall 0 (k / 2) := by
  intro x hx
  rw [mem_focalEllipse_iff] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsum : (x - focalPointLeft c) + (x - focalPointRight c) = (2 : ℝ) • x := by
    ext i
    fin_cases i <;> simp <;> ring
  have hnorm2 : ‖(2 : ℝ) • x‖ ≤ ‖x - focalPointLeft c‖ + ‖x - focalPointRight c‖ := by
    rw [← hsum]
    exact norm_add_le _ _
  rw [norm_smul, Real.norm_ofNat, ← dist_eq_norm, ← dist_eq_norm, hx] at hnorm2
  linarith

/-- Non-degenerate focal ellipse witness: `(0, 4)` lies on `focalEllipse 3 10`. -/
theorem mem_focalEllipse_witness :
    WithLp.toLp 2 ![(0 : ℝ), 4] ∈ focalEllipse 3 10 := by
  have h : WithLp.toLp 2 ![(0 : ℝ), 4] = focalEllipseParam 3 10 (π / 2) := by
    ext i
    fin_cases i
    · change (0 : ℝ) = focalEllipseParam 3 10 (π / 2) 0
      rw [focalEllipseParam_zero, Real.cos_pi_div_two, mul_zero]
    · change (4 : ℝ) = focalEllipseParam 3 10 (π / 2) 1
      rw [focalEllipseParam_one, Real.sin_pi_div_two, mul_one,
        show (10 : ℝ) ^ 2 / 4 - 3 ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h]
  exact focalEllipseParam_mem_focalEllipse (by norm_num) (by norm_num) (π / 2)

/-- Negative focal ellipse witness: the origin `(0, 0)` does not lie on `focalEllipse 3 10`. -/
theorem not_mem_focalEllipse_witness :
    WithLp.toLp 2 ![(0 : ℝ), 0] ∉ focalEllipse 3 10 := by
  rw [mem_focalEllipse_iff, dist_focalPointLeft_eq, dist_focalPointRight_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (0 + 3 : ℝ) ^ 2 + 0 ^ 2 = 3 ^ 2 by norm_num,
    show (0 - 3 : ℝ) ^ 2 + 0 ^ 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Non-degenerate positive half-hyperbola witness: `(3, 0)` lies on `focalHyperbolaPos 5 6`. -/
theorem mem_focalHyperbolaPos_witness :
    WithLp.toLp 2 ![(3 : ℝ), 0] ∈ focalHyperbolaPos 5 6 := by
  have h : WithLp.toLp 2 ![(3 : ℝ), 0] = focalHyperbolaPosParam 5 6 0 := by
    ext i
    fin_cases i
    · change (3 : ℝ) = focalHyperbolaPosParam 5 6 0 0
      rw [focalHyperbolaPosParam_zero, Real.cosh_zero]
      norm_num
    · change (0 : ℝ) = focalHyperbolaPosParam 5 6 0 1
      rw [focalHyperbolaPosParam_one, Real.sinh_zero, mul_zero]
  rw [h]
  exact focalHyperbolaPosParam_mem (by norm_num) (by norm_num) 0

/-- Non-degenerate negative half-hyperbola witness: `(-3, 0)` lies on
`focalHyperbolaNeg 5 6`. -/
theorem mem_focalHyperbolaNeg_witness :
    WithLp.toLp 2 ![(-3 : ℝ), 0] ∈ focalHyperbolaNeg 5 6 := by
  have h : WithLp.toLp 2 ![(-3 : ℝ), 0] = focalHyperbolaNegParam 5 6 0 := by
    ext i
    fin_cases i
    · change (-3 : ℝ) = focalHyperbolaNegParam 5 6 0 0
      rw [focalHyperbolaNegParam_zero, Real.cosh_zero]
      norm_num
    · change (0 : ℝ) = focalHyperbolaNegParam 5 6 0 1
      rw [focalHyperbolaNegParam_one, Real.sinh_zero, mul_zero]
  rw [h]
  exact focalHyperbolaNegParam_mem (by norm_num) (by norm_num) 0

/-- Negative focal hyperbola witness: the origin `(0, 0)` does not lie on `focalHyperbola 5 6`. -/
theorem not_mem_focalHyperbola_witness :
    WithLp.toLp 2 ![(0 : ℝ), 0] ∉ focalHyperbola 5 6 := by
  rw [mem_focalHyperbola_iff, dist_focalPointLeft_eq, dist_focalPointRight_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (0 + 5 : ℝ) ^ 2 + 0 ^ 2 = 5 ^ 2 by norm_num,
    show (0 - 5 : ℝ) ^ 2 + 0 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end BoundsAndWitnesses

end EuclideanGeometry
