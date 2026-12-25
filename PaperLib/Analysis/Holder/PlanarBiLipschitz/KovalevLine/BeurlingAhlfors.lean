/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Quantitative Beurling–Ahlfors derivative bounds

Scalar inequalities for the determinant and forward and inverse norms, with constants
sufficient for Kovalev's Theorem 1.2.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

namespace PaperLib.EuclideanSpace.KovalevLine

private lemma ba_det_lower {a b g d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) * min g d ≤ a * d + b * g := by
  calc
    (a + b) * min g d = a * min g d + b * min g d := add_mul _ _ _
    _ ≤ a * d + b * g :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_right g d) ha)
        (mul_le_mul_of_nonneg_left (min_le_left g d) hb)

lemma ba_det_positive {a b g d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg : 0 < g) (hd : 0 < d) : 0 < a * d + b * g :=
  add_pos (mul_pos ha hd) (mul_pos hb hg)

private lemma sq_dot_le (a b x y : ℝ) :
    (a * x + b * y) ^ 2 ≤ (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by
  nlinarith only [sq_nonneg (a * y - b * x)]

private lemma ba_coeff_sq_bounds {a b g d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hd : 0 < d)
    (hga : g ≤ a) (hdb : d ≤ b) :
    (a - b) ^ 2 ≤ (a + b) ^ 2 ∧ (g - d) ^ 2 ≤ (a + b) ^ 2 ∧ (g + d) ^ 2 ≤ (a + b) ^ 2 := by
  have h1 : (a - b) ^ 2 ≤ (a + b) ^ 2 := by nlinarith only [mul_nonneg ha.le hb.le]
  have h2 : (g - d) ^ 2 ≤ (g + d) ^ 2 := by nlinarith only [mul_nonneg hg.le hd.le]
  have h3 : (g + d) ^ 2 ≤ (a + b) ^ 2 := by
    have hle := add_le_add hga hdb
    nlinarith only [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ (a + b) + (g + d) by positivity)]
  exact ⟨h1, h2.trans h3, h3⟩

/-- Squared forward norm for the BA map with imaginary scale 4. The estimate
is expressed directly in Euclidean coordinates, not an abstract matrix norm. -/
lemma ba_forward_sq_bound {a b g d y x t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hd : 0 < d)
    (hga : g ≤ a) (hdb : d ≤ b) (hy : 0 < y) :
    (((a + b) * x + (g - d) * t) / (2 * y)) ^ 2 +
        (4 * ((a - b) * x + (g + d) * t) / (2 * y)) ^ 2 ≤
      (4 * (a + b) / y) ^ 2 * (x ^ 2 + t ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := ba_coeff_sq_bounds ha hb hg hd hga hdb
  have hv : 0 ≤ x ^ 2 + t ^ 2 := by positivity
  have hu : ((a + b) * x + (g - d) * t) ^ 2 ≤ 2 * (a + b) ^ 2 * (x ^ 2 + t ^ 2) :=
    (sq_dot_le (a + b) (g - d) x t).trans
      (mul_le_mul_of_nonneg_right (by linarith only [h2]) hv)
  have hw : ((a - b) * x + (g + d) * t) ^ 2 ≤ 2 * (a + b) ^ 2 * (x ^ 2 + t ^ 2) :=
    (sq_dot_le (a - b) (g + d) x t).trans
      (mul_le_mul_of_nonneg_right (by linarith only [h1, h3]) hv)
  have hsum : ((a + b) * x + (g - d) * t) ^ 2 + 16 * ((a - b) * x + (g + d) * t) ^ 2 ≤
      64 * (a + b) ^ 2 * (x ^ 2 + t ^ 2) := by
    calc
      _ ≤ 2 * (a + b) ^ 2 * (x ^ 2 + t ^ 2) + 16 * (2 * (a + b) ^ 2 * (x ^ 2 + t ^ 2)) :=
        add_le_add hu (mul_le_mul_of_nonneg_left hw (by norm_num))
      _ ≤ 64 * (a + b) ^ 2 * (x ^ 2 + t ^ 2) := by
        nlinarith only [mul_nonneg (sq_nonneg (a + b)) hv]
  have hscale : 0 < 4 * y ^ 2 := by positivity
  apply (mul_le_mul_iff_of_pos_left hscale).mp
  have hL : 4 * y ^ 2 * ((((a + b) * x + (g - d) * t) / (2 * y)) ^ 2 +
      (4 * ((a - b) * x + (g + d) * t) / (2 * y)) ^ 2) =
      ((a + b) * x + (g - d) * t) ^ 2 + 16 * ((a - b) * x + (g + d) * t) ^ 2 := by
    field_simp [hy.ne']
    ring
  have hR : 4 * y ^ 2 * ((4 * (a + b) / y) ^ 2 * (x ^ 2 + t ^ 2)) =
      64 * (a + b) ^ 2 * (x ^ 2 + t ^ 2) := by
    field_simp [hy.ne']
    ring
  rw [hL, hR]
  exact hsum

/-- Bound the squared numerator of the scaled inverse independently of its determinant. -/
private lemma ba_inverse_numerator_sq_bound {a b g d p q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hd : 0 < d)
    (hga : g ≤ a) (hdb : d ≤ b) :
    ((g + d) * p - (g - d) * q / 4) ^ 2 +
      (-(a - b) * p + (a + b) * q / 4) ^ 2 ≤
        (9 / 4) * (a + b) ^ 2 * (p ^ 2 + q ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := ba_coeff_sq_bounds ha hb hg hd hga hdb
  have hv : 0 ≤ p ^ 2 + q ^ 2 := by positivity
  have hu : ((g + d) * p - (g - d) * q / 4) ^ 2 ≤
      (17 / 16) * (a + b) ^ 2 * (p ^ 2 + q ^ 2) := by
    have h := sq_dot_le (g + d) (-(g - d) / 4) p q
    have hc : (g + d) ^ 2 + (-(g - d) / 4) ^ 2 ≤ (17 / 16) * (a + b) ^ 2 := by
      nlinarith only [h2, h3]
    calc
      _ = ((g + d) * p + (-(g - d) / 4) * q) ^ 2 := by ring
      _ ≤ _ := h.trans (mul_le_mul_of_nonneg_right hc hv)
  have hw : (-(a - b) * p + (a + b) * q / 4) ^ 2 ≤
      (17 / 16) * (a + b) ^ 2 * (p ^ 2 + q ^ 2) := by
    have hc : (-(a - b)) ^ 2 + ((a + b) / 4) ^ 2 ≤ (17 / 16) * (a + b) ^ 2 := by
      nlinarith only [h1]
    calc
      _ = (-(a - b) * p + ((a + b) / 4) * q) ^ 2 := by ring
      _ ≤ _ := (sq_dot_le (-(a - b)) ((a + b) / 4) p q).trans
        (mul_le_mul_of_nonneg_right hc hv)
  have h := add_le_add hu hw
  nlinarith only [h, mul_nonneg (sq_nonneg (a + b)) hv]

/-- The actual scalar inverse of the scaled derivative, with a 3/2 bound
(the exact Frobenius factor sqrt(17/8) is smaller). -/
lemma ba_inverse_scaled_sq_bound {a b g d y p q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hd : 0 < d)
    (hga : g ≤ a) (hdb : d ≤ b) :
    (y * ((g + d) * p - (g - d) * q / 4) / (a * d + b * g)) ^ 2 +
      (y * (-(a - b) * p + (a + b) * q / 4) / (a * d + b * g)) ^ 2 ≤
        (3 * y / (2 * min g d)) ^ 2 * (p ^ 2 + q ^ 2) := by
  let D := a * d + b * g
  let m := min g d
  have hD : 0 < D := ba_det_positive ha hb hg hd
  have hm : 0 < m := lt_min hg hd
  have hden : (a + b) * m ≤ D := ba_det_lower ha.le hb.le
  have hv : 0 ≤ p ^ 2 + q ^ 2 := by positivity
  have hsum := ba_inverse_numerator_sq_bound (p := p) (q := q) ha hb hg hd hga hdb
  have hdenSq : ((a + b) * m) ^ 2 ≤ D ^ 2 := by
    have hp : 0 ≤ (a + b) * m := by positivity
    nlinarith only [mul_nonneg (sub_nonneg.mpr hden) (add_nonneg hD.le hp)]
  have hnum : (((g + d) * p - (g - d) * q / 4) ^ 2 +
      (-(a - b) * p + (a + b) * q / 4) ^ 2) * m ^ 2 ≤
        (9 / 4) * D ^ 2 * (p ^ 2 + q ^ 2) := by
    calc
      _ ≤ ((9 / 4) * (a + b) ^ 2 * (p ^ 2 + q ^ 2)) * m ^ 2 :=
        mul_le_mul_of_nonneg_right hsum (sq_nonneg m)
      _ = (9 / 4) * ((a + b) * m) ^ 2 * (p ^ 2 + q ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdenSq (by norm_num)) hv
  change (y * ((g + d) * p - (g - d) * q / 4) / D) ^ 2 +
      (y * (-(a - b) * p + (a + b) * q / 4) / D) ^ 2 ≤ (3 * y / (2 * m)) ^ 2 * (p ^ 2 + q ^ 2)
  have hden₂ : 0 < D ^ 2 * (2 * m) ^ 2 := by positivity
  apply (mul_le_mul_iff_of_pos_left hden₂).mp
  have hL : (D ^ 2 * (2 * m) ^ 2) *
      ((y * ((g + d) * p - (g - d) * q / 4) / D) ^ 2 +
        (y * (-(a - b) * p + (a + b) * q / 4) / D) ^ 2) =
      4 * y ^ 2 * (((g + d) * p - (g - d) * q / 4) ^ 2 +
        (-(a - b) * p + (a + b) * q / 4) ^ 2) * m ^ 2 := by
    field_simp [hD.ne']
    ring
  have hR : (D ^ 2 * (2 * m) ^ 2) * ((3 * y / (2 * m)) ^ 2 * (p ^ 2 + q ^ 2)) =
      9 * y ^ 2 * D ^ 2 * (p ^ 2 + q ^ 2) := by
    field_simp [hm.ne']
    ring
  rw [hL, hR]
  have h := mul_le_mul_of_nonneg_left hnum (show 0 ≤ 4 * y ^ 2 by positivity)
  nlinarith only [h]

/-- The exact bounds used in the final metric combining step. -/
lemma ba_optimized_constants {a b m y D L : ℝ}
    (hy : 0 < y) (hD : 0 < D) (hm : 0 < m) (hL : 1 ≤ L)
    (hlong : a + b ≤ 400 * L * y * D)
    (hshort : y * D * (17 / 100) ^ 2 / (32 * L) ≤ m) :
    4 * (a + b) / (y * D) ≤ 2000 * L ∧
      (3 * y * D) / (2 * m) ≤ 2000 * L := by
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  constructor
  · apply (div_le_iff₀ (mul_pos hy hD)).2
    have h := mul_le_mul_of_nonneg_left hlong (by norm_num : (0 : ℝ) ≤ 4)
    have hprod : 0 ≤ L * y * D := by positivity
    nlinarith only [h, hprod]
  · apply (div_le_iff₀ (show 0 < 2 * m by positivity)).2
    have hs := (div_le_iff₀ (show 0 < 32 * L by positivity)).mp hshort
    have hprod : 0 ≤ y * D := (mul_pos hy hD).le
    have hs' : 289 * (y * D) ≤ 320000 * (m * L) := by
      nlinarith only [hs]
    nlinarith only [hs', hprod]

end PaperLib.EuclideanSpace.KovalevLine
