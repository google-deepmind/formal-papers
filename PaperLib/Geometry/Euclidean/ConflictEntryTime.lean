/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.VelocityObstacle

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinate Root Lines and Finite-Horizon Conflict Entry Time

This module develops coordinate-isolated linear root forms and finite-horizon separation criteria
on `EuclideanSpace ℝ (Fin 2)`, extending the velocity-obstacle framework of
`PaperLib.Geometry.Euclidean.VelocityObstacle`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `EuclideanGeometry.coordRootLineXPos`, `EuclideanGeometry.coordRootLineXNeg`:
  `v 0`-isolated linear root forms of the quadratic separation form `sepQuadForm`.
* `EuclideanGeometry.coordRootLineYPos`, `EuclideanGeometry.coordRootLineYNeg`:
  `v 1`-isolated linear root forms of `sepQuadForm`.
* `EuclideanGeometry.conflictEntryTime`: smaller real root of `sepExcessPoly`, representing the
  finite-horizon conflict entry time `τ(p₀, v, d)`.

## Main results

* `EuclideanGeometry.norm_sq_mul_coordRootLineXPos`,
  `EuclideanGeometry.norm_sq_mul_coordRootLineXNeg`,
  `EuclideanGeometry.norm_sq_mul_coordRootLineYPos`,
  `EuclideanGeometry.norm_sq_mul_coordRootLineYNeg`: exact proportionality between the four
  coordinate root lines and inner products with the canonical tangent normals `tangentNormalPos`
  and `tangentNormalNeg`.
* `EuclideanGeometry.coordRootLineXPos_mul_neg`, `EuclideanGeometry.coordRootLineYPos_mul_neg`,
  `EuclideanGeometry.sepQuadForm_eq_zero_iff_coordRootLineX`,
  `EuclideanGeometry.sepQuadForm_eq_zero_iff_coordRootLineY`: quadratic factorizations and zero
  locus of `sepQuadForm` along coordinate root lines.
* `EuclideanGeometry.conflictEntryTime_lt_tMin`,
  `EuclideanGeometry.sepExcessPoly_conflictEntryTime`,
  `EuclideanGeometry.conflictEntryTime_le_of_sepExcessPoly_eq_zero`,
  `EuclideanGeometry.conflictEntryTime_nonneg`,
  `EuclideanGeometry.conflictEntryTime_eq_zero_of_norm_eq`: algebraic and extremal properties of
  `conflictEntryTime`.
* `EuclideanGeometry.isSeparatedOn_Icc_iff_le_conflictEntryTime`,
  `EuclideanGeometry.isSeparatedOn_Icc_iff`: finite-horizon separation criteria on `[0, T]`.
* `EuclideanGeometry.witnessHeadOnConflict`: concrete head-on conflict and sharpness witness.

## References

* M. Berger, *Geometry I*, Universitext, Springer, 1987, `doi:10.1007/978-3-540-93815-6`,
  `ISBN 978-3-540-11658-5`.
* C. D. Tóth, J. O'Rourke, and J. E. Goodman (eds.), *Handbook of Discrete and Computational
  Geometry*, 2nd ed., Chapman & Hall/CRC, 2004, `doi:10.1201/9781420035315`.
* P. Fiorini and Z. Shiller, *Motion Planning in Dynamic Environments Using Velocity Obstacles*,
  Int. J. Robot. Res. **17** (1998), 760–772, `doi:10.1177/027836499801700706`.
* K. D. Bilimoria, *A Geometric Optimization Approach to Aircraft Conflict Resolution*,
  AIAA Guidance, Navigation, and Control Conf., 2000, `doi:10.2514/6.2000-4265`.
* Fernando H. C. Dias, David Rey, *Aircraft Conflict Resolution with Trajectory Recovery Using
  Mixed-Integer Programming*, arXiv:2203.11990 (2022) (source licensed under CC0 1.0).

## Tags

Euclidean geometry, velocity obstacle, conflict entry time, finite-horizon separation,
quadratic form
-/

public section

open scoped InnerProductSpace

namespace EuclideanGeometry

private lemma fin2_inner_cet (p v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ p v = p 0 * v 0 + p 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma fin2_norm_sq_cet (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin2_inner_cet]
  ring

private lemma sepHalfWidth_sq_coords {p₀ : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hd : 0 ≤ d) (hinit : d ≤ ‖p₀‖) :
    sepHalfWidth p₀ d ^ 2 = p₀ 0 ^ 2 + p₀ 1 ^ 2 - d ^ 2 := by
  rw [sepHalfWidth_sq hd hinit, fin2_norm_sq_cet]

private lemma eq_zero_iff_or_of_mul_eq {a b c g : ℝ} (hc : c ≠ 0) (hfac : a * b = c * g) :
    g = 0 ↔ a = 0 ∨ b = 0 := by
  rw [← mul_eq_zero]
  constructor
  · intro hg
    rw [hfac, hg, mul_zero]
  · intro hprod
    rw [hfac] at hprod
    exact (mul_eq_zero.mp hprod).resolve_left hc

/-! ### Coordinate-isolated root lines and quadratic factorizations -/

/-- First `v 0`-isolated coordinate root line
`(p_{0,y}² - d²) v_x - (p_{0,x} p_{0,y} + d h) v_y`. -/
@[expose] noncomputable def coordRootLineXPos (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p₀ 1 ^ 2 - d ^ 2) * v 0 - (p₀ 0 * p₀ 1 + d * sepHalfWidth p₀ d) * v 1

/-- Second `v 0`-isolated coordinate root line
`(p_{0,y}² - d²) v_x - (p_{0,x} p_{0,y} - d h) v_y`. -/
@[expose] noncomputable def coordRootLineXNeg (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p₀ 1 ^ 2 - d ^ 2) * v 0 - (p₀ 0 * p₀ 1 - d * sepHalfWidth p₀ d) * v 1

/-- First `v 1`-isolated coordinate root line
`(p_{0,x}² - d²) v_y - (p_{0,x} p_{0,y} + d h) v_x`. -/
@[expose] noncomputable def coordRootLineYPos (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p₀ 0 ^ 2 - d ^ 2) * v 1 - (p₀ 0 * p₀ 1 + d * sepHalfWidth p₀ d) * v 0

/-- Second `v 1`-isolated coordinate root line
`(p_{0,x}² - d²) v_y - (p_{0,x} p_{0,y} - d h) v_x`. -/
@[expose] noncomputable def coordRootLineYNeg (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p₀ 0 ^ 2 - d ^ 2) * v 1 - (p₀ 0 * p₀ 1 - d * sepHalfWidth p₀ d) * v 0

/-- Definitional unfolding of `EuclideanGeometry.coordRootLineXPos`. -/
theorem coordRootLineXPos_def (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    coordRootLineXPos p₀ d v =
      (p₀ 1 ^ 2 - d ^ 2) * v 0 - (p₀ 0 * p₀ 1 + d * sepHalfWidth p₀ d) * v 1 := rfl

/-- Definitional unfolding of `EuclideanGeometry.coordRootLineXNeg`. -/
theorem coordRootLineXNeg_def (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    coordRootLineXNeg p₀ d v =
      (p₀ 1 ^ 2 - d ^ 2) * v 0 - (p₀ 0 * p₀ 1 - d * sepHalfWidth p₀ d) * v 1 := rfl

/-- Definitional unfolding of `EuclideanGeometry.coordRootLineYPos`. -/
theorem coordRootLineYPos_def (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    coordRootLineYPos p₀ d v =
      (p₀ 0 ^ 2 - d ^ 2) * v 1 - (p₀ 0 * p₀ 1 + d * sepHalfWidth p₀ d) * v 0 := rfl

/-- Definitional unfolding of `EuclideanGeometry.coordRootLineYNeg`. -/
theorem coordRootLineYNeg_def (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    coordRootLineYNeg p₀ d v =
      (p₀ 0 ^ 2 - d ^ 2) * v 1 - (p₀ 0 * p₀ 1 - d * sepHalfWidth p₀ d) * v 0 := rfl

@[simp, grind =]
theorem coordRootLineXPos_zero (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    coordRootLineXPos p₀ d 0 = 0 := by
  simp [coordRootLineXPos_def]

@[simp, grind =]
theorem coordRootLineXNeg_zero (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    coordRootLineXNeg p₀ d 0 = 0 := by
  simp [coordRootLineXNeg_def]

@[simp, grind =]
theorem coordRootLineYPos_zero (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    coordRootLineYPos p₀ d 0 = 0 := by
  simp [coordRootLineYPos_def]

@[simp, grind =]
theorem coordRootLineYNeg_zero (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    coordRootLineYNeg p₀ d 0 = 0 := by
  simp [coordRootLineYNeg_def]

/-- Exact proportionality of `coordRootLineXPos` with `⟨n⁺(p₀, d), v⟩`. -/
theorem norm_sq_mul_coordRootLineXPos {p₀ : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hd : 0 ≤ d) (hinit : d ≤ ‖p₀‖) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖p₀‖ ^ 2 * coordRootLineXPos p₀ d v =
      (p₀ 1 * sepHalfWidth p₀ d + p₀ 0 * d) * inner ℝ (tangentNormalPos p₀ d) v := by
  have hh := sepHalfWidth_sq_coords hd hinit
  rw [coordRootLineXPos_def, inner_tangentNormalPos, fin2_inner_cet, planarCross_def,
    fin2_norm_sq_cet]
  linear_combination (p₀ 1 ^ 2 * v 0 - p₀ 0 * p₀ 1 * v 1) * (-hh)

/-- Exact proportionality of `coordRootLineXNeg` with `⟨n⁻(p₀, d), v⟩`. -/
theorem norm_sq_mul_coordRootLineXNeg {p₀ : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hd : 0 ≤ d) (hinit : d ≤ ‖p₀‖) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖p₀‖ ^ 2 * coordRootLineXNeg p₀ d v =
      -(p₀ 1 * sepHalfWidth p₀ d - p₀ 0 * d) * inner ℝ (tangentNormalNeg p₀ d) v := by
  have hh := sepHalfWidth_sq_coords hd hinit
  rw [coordRootLineXNeg_def, inner_tangentNormalNeg, fin2_inner_cet, planarCross_def,
    fin2_norm_sq_cet]
  linear_combination (p₀ 1 ^ 2 * v 0 - p₀ 0 * p₀ 1 * v 1) * (-hh)

/-- Exact proportionality of `coordRootLineYPos` with `⟨n⁻(p₀, d), v⟩`. -/
theorem norm_sq_mul_coordRootLineYPos {p₀ : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hd : 0 ≤ d) (hinit : d ≤ ‖p₀‖) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖p₀‖ ^ 2 * coordRootLineYPos p₀ d v =
      (p₀ 0 * sepHalfWidth p₀ d + p₀ 1 * d) * inner ℝ (tangentNormalNeg p₀ d) v := by
  have hh := sepHalfWidth_sq_coords hd hinit
  rw [coordRootLineYPos_def, inner_tangentNormalNeg, fin2_inner_cet, planarCross_def,
    fin2_norm_sq_cet]
  linear_combination (p₀ 0 ^ 2 * v 1 - p₀ 0 * p₀ 1 * v 0) * (-hh)

/-- Exact proportionality of `coordRootLineYNeg` with `⟨n⁺(p₀, d), v⟩`. -/
theorem norm_sq_mul_coordRootLineYNeg {p₀ : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hd : 0 ≤ d) (hinit : d ≤ ‖p₀‖) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖p₀‖ ^ 2 * coordRootLineYNeg p₀ d v =
      -(p₀ 0 * sepHalfWidth p₀ d - p₀ 1 * d) * inner ℝ (tangentNormalPos p₀ d) v := by
  have hh := sepHalfWidth_sq_coords hd hinit
  rw [coordRootLineYNeg_def, inner_tangentNormalPos, fin2_inner_cet, planarCross_def,
    fin2_norm_sq_cet]
  linear_combination (p₀ 0 ^ 2 * v 1 - p₀ 0 * p₀ 1 * v 0) * (-hh)

/-- Product factorization of `sepQuadForm` into the two `v 0`-isolated root lines. -/
theorem coordRootLineXPos_mul_neg {p₀ : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hd : 0 ≤ d) (hinit : d ≤ ‖p₀‖) (v : EuclideanSpace ℝ (Fin 2)) :
    coordRootLineXPos p₀ d v * coordRootLineXNeg p₀ d v =
      (p₀ 1 ^ 2 - d ^ 2) * sepQuadForm p₀ d v := by
  have hh := sepHalfWidth_sq_coords hd hinit
  rw [coordRootLineXPos_def, coordRootLineXNeg_def, sepQuadForm_eq_coords]
  linear_combination -(d ^ 2 * v 1 ^ 2) * hh

/-- Product factorization of `sepQuadForm` into the two `v 1`-isolated root lines. -/
theorem coordRootLineYPos_mul_neg {p₀ : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hd : 0 ≤ d) (hinit : d ≤ ‖p₀‖) (v : EuclideanSpace ℝ (Fin 2)) :
    coordRootLineYPos p₀ d v * coordRootLineYNeg p₀ d v =
      (p₀ 0 ^ 2 - d ^ 2) * sepQuadForm p₀ d v := by
  have hh := sepHalfWidth_sq_coords hd hinit
  rw [coordRootLineYPos_def, coordRootLineYNeg_def, sepQuadForm_eq_coords]
  linear_combination -(d ^ 2 * v 0 ^ 2) * hh

/-- When `p₀ 1 ^ 2 ≠ d ^ 2` and `0 ≤ d ≤ ‖p₀‖`, the zero locus of `sepQuadForm` is the union of
the two `v 0`-isolated root lines. -/
theorem sepQuadForm_eq_zero_iff_coordRootLineX {p₀ : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hd : 0 ≤ d) (hinit : d ≤ ‖p₀‖) (hne : p₀ 1 ^ 2 ≠ d ^ 2) (v : EuclideanSpace ℝ (Fin 2)) :
    sepQuadForm p₀ d v = 0 ↔ coordRootLineXPos p₀ d v = 0 ∨ coordRootLineXNeg p₀ d v = 0 :=
  eq_zero_iff_or_of_mul_eq (sub_ne_zero.mpr hne) (coordRootLineXPos_mul_neg hd hinit v)

/-- When `p₀ 0 ^ 2 ≠ d ^ 2` and `0 ≤ d ≤ ‖p₀‖`, the zero locus of `sepQuadForm` is the union of
the two `v 1`-isolated root lines. -/
theorem sepQuadForm_eq_zero_iff_coordRootLineY {p₀ : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hd : 0 ≤ d) (hinit : d ≤ ‖p₀‖) (hne : p₀ 0 ^ 2 ≠ d ^ 2) (v : EuclideanSpace ℝ (Fin 2)) :
    sepQuadForm p₀ d v = 0 ↔ coordRootLineYPos p₀ d v = 0 ∨ coordRootLineYNeg p₀ d v = 0 :=
  eq_zero_iff_or_of_mul_eq (sub_ne_zero.mpr hne) (coordRootLineYPos_mul_neg hd hinit v)

/-! ### Conflict entry time and finite-horizon separation -/

/-- Conflict entry time `τ(p₀, v, d) = tMin(p₀, v) - √(-g_{p₀, d}(v)) / ‖v‖²`, the smaller root
of `sepExcessPoly p₀ v d t = 0` when `sepQuadForm p₀ d v < 0`. -/
@[expose] noncomputable def conflictEntryTime (p₀ v : EuclideanSpace ℝ (Fin 2)) (d : ℝ) : ℝ :=
  tMin p₀ v - Real.sqrt (-sepQuadForm p₀ d v) / ‖v‖ ^ 2

/-- Definitional unfolding of `EuclideanGeometry.conflictEntryTime`. -/
theorem conflictEntryTime_def (p₀ v : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    conflictEntryTime p₀ v d = tMin p₀ v - Real.sqrt (-sepQuadForm p₀ d v) / ‖v‖ ^ 2 := rfl

@[simp, grind =]
theorem conflictEntryTime_zero_right (p₀ : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    conflictEntryTime p₀ 0 d = 0 := by
  simp [conflictEntryTime_def]

private lemma v_ne_zero_of_sepQuadForm_neg {p₀ v : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hg : sepQuadForm p₀ d v < 0) : v ≠ 0 := by
  intro hv
  subst hv
  simp at hg

/-- The conflict entry time is strictly less than `tMin` whenever `sepQuadForm p₀ d v < 0`. -/
theorem conflictEntryTime_lt_tMin {p₀ v : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hg : sepQuadForm p₀ d v < 0) :
    conflictEntryTime p₀ v d < tMin p₀ v := by
  have hv : v ≠ 0 := v_ne_zero_of_sepQuadForm_neg hg
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hr : 0 < Real.sqrt (-sepQuadForm p₀ d v) / ‖v‖ ^ 2 :=
    div_pos (Real.sqrt_pos.mpr (neg_pos.mpr hg)) hv2
  rw [conflictEntryTime_def]
  linarith

private lemma norm_sq_mul_sepExcessPoly_factor {p₀ v : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (t : ℝ)
    (hg : sepQuadForm p₀ d v < 0) :
    ‖v‖ ^ 2 * sepExcessPoly p₀ v d t =
      ‖v‖ ^ 4 * ((t - conflictEntryTime p₀ v d) *
        (t - (tMin p₀ v + Real.sqrt (-sepQuadForm p₀ d v) / ‖v‖ ^ 2))) := by
  have hv : v ≠ 0 := v_ne_zero_of_sepQuadForm_neg hg
  have hv2 : ‖v‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have hsq : Real.sqrt (-sepQuadForm p₀ d v) ^ 2 = -sepQuadForm p₀ d v :=
    Real.sq_sqrt (le_of_lt (neg_pos.mpr hg))
  rw [norm_sq_mul_sepExcessPoly_eq p₀ v d t hv, conflictEntryTime_def]
  field_simp [hv2]
  nlinarith [hsq]

/-- When `sepQuadForm p₀ d v < 0`, `conflictEntryTime p₀ v d` is an exact root of
`sepExcessPoly p₀ v d`. -/
theorem sepExcessPoly_conflictEntryTime {p₀ v : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hg : sepQuadForm p₀ d v < 0) :
    sepExcessPoly p₀ v d (conflictEntryTime p₀ v d) = 0 := by
  have hv : v ≠ 0 := v_ne_zero_of_sepQuadForm_neg hg
  have hv2 : ‖v‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have h := norm_sq_mul_sepExcessPoly_factor (conflictEntryTime p₀ v d) hg
  simp only [sub_self, zero_mul, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hv2

/-- When `sepQuadForm p₀ d v < 0`, `conflictEntryTime p₀ v d` is less than or equal to every real
root of `sepExcessPoly p₀ v d`. -/
theorem conflictEntryTime_le_of_sepExcessPoly_eq_zero {p₀ v : EuclideanSpace ℝ (Fin 2)} {d t : ℝ}
    (hg : sepQuadForm p₀ d v < 0) (ht : sepExcessPoly p₀ v d t = 0) :
    conflictEntryTime p₀ v d ≤ t := by
  have hv : v ≠ 0 := v_ne_zero_of_sepQuadForm_neg hg
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have h4 : ‖v‖ ^ 4 ≠ 0 := by positivity
  have hr : 0 < Real.sqrt (-sepQuadForm p₀ d v) / ‖v‖ ^ 2 :=
    div_pos (Real.sqrt_pos.mpr (neg_pos.mpr hg)) hv2
  have hfac := norm_sq_mul_sepExcessPoly_factor t hg
  rw [ht, mul_zero] at hfac
  have hprod : (t - conflictEntryTime p₀ v d) *
      (t - (tMin p₀ v + Real.sqrt (-sepQuadForm p₀ d v) / ‖v‖ ^ 2)) = 0 :=
    (mul_eq_zero.mp hfac.symm).resolve_left h4
  rcases mul_eq_zero.mp hprod with h1 | h2
  · linarith
  · rw [conflictEntryTime_def]
    linarith

/-- When `sepQuadForm p₀ d v < 0`, `0 < tMin p₀ v`, and `0 ≤ d ≤ ‖p₀‖`, the conflict entry time
is nonnegative. -/
theorem conflictEntryTime_nonneg {p₀ v : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hd : 0 ≤ d) (hinit : d ≤ ‖p₀‖) (hg : sepQuadForm p₀ d v < 0) (ht : 0 < tMin p₀ v) :
    0 ≤ conflictEntryTime p₀ v d := by
  have hv : v ≠ 0 := v_ne_zero_of_sepQuadForm_neg hg
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hf0 : 0 ≤ sepExcessPoly p₀ v d 0 := (sepExcessPoly_nonneg_iff hd).mpr (by simpa using hinit)
  have hfac := norm_sq_mul_sepExcessPoly_factor 0 hg
  have hprod : 0 ≤ (0 - conflictEntryTime p₀ v d) *
      (0 - (tMin p₀ v + Real.sqrt (-sepQuadForm p₀ d v) / ‖v‖ ^ 2)) := by
    have h4 : 0 < ‖v‖ ^ 4 := by positivity
    have hlhs : 0 ≤ ‖v‖ ^ 2 * sepExcessPoly p₀ v d 0 := mul_nonneg (le_of_lt hv2) hf0
    rw [hfac] at hlhs
    exact nonneg_of_mul_nonneg_right hlhs h4
  have hr : 0 < Real.sqrt (-sepQuadForm p₀ d v) / ‖v‖ ^ 2 :=
    div_pos (Real.sqrt_pos.mpr (neg_pos.mpr hg)) hv2
  nlinarith

/-- Boundary sharpness: when `‖p₀‖ = d` and `inner ℝ p₀ v ≤ 0`, the conflict entry time is `0`. -/
theorem conflictEntryTime_eq_zero_of_norm_eq {p₀ v : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hnorm : ‖p₀‖ = d) (hinner : inner ℝ p₀ v ≤ 0) :
    conflictEntryTime p₀ v d = 0 := by
  by_cases hv : v = 0
  · subst hv
    simp [conflictEntryTime_def]
  · have hlag := planarCross_sq_add_inner_sq p₀ v
    have hneg_quad : -sepQuadForm p₀ d v = (-inner ℝ p₀ v) ^ 2 := by
      rw [sepQuadForm_def, ← hnorm]
      linarith
    have hsqrt : Real.sqrt (-sepQuadForm p₀ d v) = -inner ℝ p₀ v := by
      rw [hneg_quad, Real.sqrt_sq (by linarith)]
    rw [conflictEntryTime_def, tMin_def, hsqrt, sub_self]

/-- Under `sepQuadForm p₀ d v < 0` and `0 < tMin p₀ v`, separation holds on `[0, T]` if and only
if `T ≤ conflictEntryTime p₀ v d`. -/
theorem isSeparatedOn_Icc_iff_le_conflictEntryTime {p₀ v : EuclideanSpace ℝ (Fin 2)} {d T : ℝ}
    (hd : 0 ≤ d) (hinit : d ≤ ‖p₀‖) (hg : sepQuadForm p₀ d v < 0) (ht : 0 < tMin p₀ v) :
    IsSeparatedOn p₀ v d (Set.Icc 0 T) ↔ T ≤ conflictEntryTime p₀ v d := by
  rw [isSeparatedOn_iff]
  have hv : v ≠ 0 := v_ne_zero_of_sepQuadForm_neg hg
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have h4 : 0 < ‖v‖ ^ 4 := by positivity
  have hτ_nonneg : 0 ≤ conflictEntryTime p₀ v d := conflictEntryTime_nonneg hd hinit hg ht
  have hr : 0 < Real.sqrt (-sepQuadForm p₀ d v) / ‖v‖ ^ 2 :=
    div_pos (Real.sqrt_pos.mpr (neg_pos.mpr hg)) hv2
  have hτ_lt : conflictEntryTime p₀ v d < tMin p₀ v := conflictEntryTime_lt_tMin hg
  constructor
  · -- Step 1: If `τ < T`, evaluate `sepExcessPoly` at `min T (tMin p₀ v) ∈ [0, T]` to refute.
    intro hsep
    by_contra hgt
    push Not at hgt
    let t₀ : ℝ := min T (tMin p₀ v)
    have ht₀_mem : t₀ ∈ Set.Icc 0 T :=
      ⟨le_min (by linarith) (le_of_lt ht), min_le_left _ _⟩
    have hf_nonneg : 0 ≤ sepExcessPoly p₀ v d t₀ :=
      (sepExcessPoly_nonneg_iff hd).mpr (hsep t₀ ht₀_mem)
    have hfac := norm_sq_mul_sepExcessPoly_factor t₀ hg
    have ht₀_gt : conflictEntryTime p₀ v d < t₀ := lt_min hgt hτ_lt
    have ht₀_lt : t₀ < tMin p₀ v + Real.sqrt (-sepQuadForm p₀ d v) / ‖v‖ ^ 2 :=
      lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hneg_prod :
        (t₀ - conflictEntryTime p₀ v d) *
          (t₀ - (tMin p₀ v + Real.sqrt (-sepQuadForm p₀ d v) / ‖v‖ ^ 2)) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have hlhs : 0 ≤ ‖v‖ ^ 2 * sepExcessPoly p₀ v d t₀ := mul_nonneg (le_of_lt hv2) hf_nonneg
    rw [hfac] at hlhs
    nlinarith
  · -- Step 2: When `T ≤ τ`, both roots lie at or above `t`, keeping `sepExcessPoly` nonnegative.
    intro hT t ⟨_, htT⟩
    rw [← sepExcessPoly_nonneg_iff hd]
    have hfac := norm_sq_mul_sepExcessPoly_factor t hg
    have h1 : t - conflictEntryTime p₀ v d ≤ 0 := by linarith
    have h2 : t - (tMin p₀ v + Real.sqrt (-sepQuadForm p₀ d v) / ‖v‖ ^ 2) ≤ 0 := by linarith
    have hprod : 0 ≤ (t - conflictEntryTime p₀ v d) *
        (t - (tMin p₀ v + Real.sqrt (-sepQuadForm p₀ d v) / ‖v‖ ^ 2)) :=
      mul_nonneg_of_nonpos_of_nonpos h1 h2
    have hmul : 0 ≤ ‖v‖ ^ 2 * sepExcessPoly p₀ v d t := by
      rw [hfac]
      exact mul_nonneg (le_of_lt h4) hprod
    exact nonneg_of_mul_nonneg_right hmul hv2

/-- General finite-horizon separation criterion on `[0, T]` for `0 ≤ d ≤ ‖p₀‖`. -/
theorem isSeparatedOn_Icc_iff {p₀ v : EuclideanSpace ℝ (Fin 2)} {d T : ℝ}
    (hd : 0 ≤ d) (hinit : d ≤ ‖p₀‖) :
    IsSeparatedOn p₀ v d (Set.Icc 0 T) ↔
      0 ≤ sepQuadForm p₀ d v ∨ tMin p₀ v ≤ 0 ∨ T ≤ conflictEntryTime p₀ v d := by
  by_cases hgt : 0 ≤ sepQuadForm p₀ d v ∨ tMin p₀ v ≤ 0
  · have hsep_all : IsUniformlySeparated p₀ v d :=
      (isUniformlySeparated_iff_sepQuadForm_or_tMin hd hinit).mpr hgt
    rw [isSeparatedOn_iff]
    constructor
    · intro _; exact hgt.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
    · intro _ t ht; exact (isUniformlySeparated_iff _ _ _).mp hsep_all t ht.1
  · push Not at hgt
    rcases hgt with ⟨hg_lt, ht_pos⟩
    rw [isSeparatedOn_Icc_iff_le_conflictEntryTime hd hinit hg_lt ht_pos]
    constructor
    · intro hT; exact Or.inr (Or.inr hT)
    · rintro (hg | ht | hT)
      · linarith
      · linarith
      · exact hT

/-! ### Non-vacuity and finite-horizon sharpness witness -/

/-- Head-on conflict witness: `p₀ = (10, 0)`, `v = (-2, 0)`, `d = 5` has conflict entry time
`5 / 2`, lies in `openConflictCone`, and separates on `[0, T]` iff `T ≤ 5 / 2`. -/
theorem witnessHeadOnConflict (T : ℝ) :
    let p₀ := mkVec2 10 0
    let v := mkVec2 (-2) 0
    conflictEntryTime p₀ v 5 = 5 / 2 ∧
      v ∈ openConflictCone p₀ 5 ∧
      (IsSeparatedOn p₀ v 5 (Set.Icc 0 T) ↔ T ≤ 5 / 2) := by
  intro p₀ v
  have hp0 : ‖p₀‖ ^ 2 = 100 := by
    rw [norm_sq_mkVec2]
    norm_num
  have hp0_norm : ‖p₀‖ = 10 := by
    nlinarith [norm_nonneg p₀]
  have hv2 : ‖v‖ ^ 2 = 4 := by
    rw [norm_sq_mkVec2]
    norm_num
  have hinner : inner ℝ p₀ v = -20 := by
    rw [inner_mkVec2]
    norm_num
  have hcross : planarCross p₀ v = 0 := by
    rw [planarCross_mkVec2]
    norm_num
  have htmin : tMin p₀ v = 5 := by
    rw [tMin_def, hinner, hv2]
    norm_num
  have hquad : sepQuadForm p₀ 5 v = -100 := by
    rw [sepQuadForm_def, hcross, hv2]
    norm_num
  have htau : conflictEntryTime p₀ v 5 = 5 / 2 := by
    rw [conflictEntryTime_def, htmin, hquad, hv2]
    have hsqrt : Real.sqrt (- -100 : ℝ) = 10 := by
      rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
    rw [hsqrt]
    norm_num
  refine ⟨htau, ?_, ?_⟩
  · rw [mem_openConflictCone_iff, inner_tangentNormalPos, inner_tangentNormalNeg, hinner, hcross]
    constructor <;> norm_num
  · rw [isSeparatedOn_Icc_iff_le_conflictEntryTime (by norm_num) (by linarith)
      (by linarith) (by linarith), htau]

end EuclideanGeometry
