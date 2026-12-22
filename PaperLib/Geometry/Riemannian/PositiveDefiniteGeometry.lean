/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.Geometry.Riemannian.PositiveDefiniteHadamardExt
public import PaperLib.Geometry.Riemannian.PositiveDefiniteMetric

/-!
# Exponential Metric Increasing Property and Hadamard Geometry of Positive Definite Matrices

This module provides compatibility aliases on `Matrix.PosDefMatrix n` for the canonical
$\mathrm{CAT}(0)$ / Hadamard metric geometry, exponential metric increasing (EMI) inequality,
symmetric exponential/logarithm bridges, and geodesic convexity theory consolidated in
`PaperLib.Geometry.Riemannian.PositiveDefiniteHadamardExt`, following R. Bhatia,
*Positive Definite Matrices* (Princeton University Press, 2007), Chapter 6.

## Main declarations
* `Matrix.PosDefMatrix.dist_geodesic_eq_abs_sub_mul`
* `Matrix.PosDefMatrix.geodesic_isGeodesicSegment`
* `Matrix.PosDefMatrix.dist_geodesic_half_sq_le`
* `Matrix.PosDefMatrix.log_det_geodesic_eq_affine`

## References

* Man-Chung Yue, Yves Rychener, Daniel Kuhn, Viet Anh Nguyen, *A Geometric Unification of
  Distributionally Robust Covariance Estimators: Shrinking the Spectrum by Inflating the
  Ambiguity Set*, arXiv:2405.20124 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Matrix

namespace Matrix

namespace PosDefMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exact affine arclength formula along `geodesic P Q` for all real parameters `s, t : ℝ`. -/
theorem dist_geodesic_eq_abs_sub_mul (P Q : PosDefMatrix n) (s t : ℝ) :
    dist (geodesic P Q s) (geodesic P Q t) = |t - s| * dist P Q := by
  rw [dist_geodesic, abs_sub_comm]

/-- For every `P, Q : PosDefMatrix n`, `geodesic P Q` is a constant-speed geodesic segment. -/
theorem geodesic_isGeodesicSegment (P Q : PosDefMatrix n) :
    TauCeti.IsGeodesicSegment (geodesic P Q) P Q :=
  isGeodesicSegment_geodesic P Q

/-- **Bruhat--Tits midpoint semiparallelogram inequality** (Bhatia 2007, Theorem 6.1.6). -/
theorem dist_geodesic_half_sq_le (P Q Z : PosDefMatrix n) :
    dist Z (geodesic P Q (1 / 2)) ^ 2 ≤
      (1 / 2 : ℝ) * dist Z P ^ 2 + (1 / 2 : ℝ) * dist Z Q ^ 2 - (1 / 4 : ℝ) * dist P Q ^ 2 := by
  rw [← geomMean_def, one_div_mul_eq_div, one_div_mul_eq_div, one_div_mul_eq_div]
  exact dist_geomMean_sq_le P Q Z

/-- Along every geodesic `geodesic P Q`, `t ↦ Real.log (geodesic P Q t).det` is affine. -/
theorem log_det_geodesic_eq_affine (P Q : PosDefMatrix n) (t : ℝ) :
    Real.log (geodesic P Q t : Matrix n n ℝ).det =
      (1 - t) * Real.log (P : Matrix n n ℝ).det + t * Real.log (Q : Matrix n n ℝ).det :=
  log_det_geodesic P Q t

end PosDefMatrix

end Matrix
