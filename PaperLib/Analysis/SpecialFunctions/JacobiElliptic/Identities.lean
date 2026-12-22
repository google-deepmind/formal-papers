/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition.Basic

/-!
# Algebraic, Shift, and Inversion Identities for Real Jacobi Elliptic Functions

For a real elliptic modulus `k` satisfying `k ^ 2 < 1`, this module establishes the classical
quarter-period shift formulas, subtraction and symmetric sum/difference identities, bilinear
Hirota-type product identities, double-argument and half-argument formulas, zero loci, sign
intervals, unique inversion on `(0, K)`, period injectivity on the unit circle, and two-term
linear shift relations for `jacobiSn`, `jacobiCn`, and `jacobiDn`.

All results are proved under standard Lean axioms from `TauCeti.Analysis.SpecialFunctions`
and `Mathlib`.

## Main declarations

* **Quarter-period shifts** (DLMF §22.4.3):
  `JacobiElliptic.jacobiSn_add_quarterPeriod`, `JacobiElliptic.jacobiCn_add_quarterPeriod`,
  `JacobiElliptic.jacobiDn_add_quarterPeriod`, `JacobiElliptic.jacobiSn_sub_quarterPeriod`,
  `JacobiElliptic.jacobiCn_sub_quarterPeriod`, `JacobiElliptic.jacobiDn_sub_quarterPeriod`,
  `JacobiElliptic.jacobiSn_neg_legendreK_add`, `JacobiElliptic.jacobiCn_neg_legendreK_add`,
  `JacobiElliptic.jacobiDn_neg_legendreK_add`, `JacobiElliptic.jacobiSn_neg_legendreK_add_sq`.
* **Subtraction, symmetric sums/differences, and bilinear product identities** (DLMF §22.8):
  `JacobiElliptic.jacobiSn_sub`, `JacobiElliptic.jacobiCn_sub`, `JacobiElliptic.jacobiDn_sub`,
  `JacobiElliptic.jacobiSn_add_add_jacobiSn_sub`, `JacobiElliptic.jacobiCn_add_add_jacobiCn_sub`,
  `JacobiElliptic.jacobiDn_add_add_jacobiDn_sub`,
  `JacobiElliptic.jacobiSn_add_sub_jacobiSn_sub`, `JacobiElliptic.jacobiCn_add_sub_jacobiCn_sub`,
  `JacobiElliptic.jacobiDn_add_sub_jacobiDn_sub`,
  `JacobiElliptic.jacobiSn_add_mul_jacobiDn_sub_add`,
  `JacobiElliptic.jacobiCn_add_mul_jacobiDn_sub_add`,
  `JacobiElliptic.jacobiCn_add_mul_jacobiSn_sub_add`.
* **Double-argument and half-argument formulas** (DLMF §22.6(iii)):
  `JacobiElliptic.jacobiSn_two_mul`, `JacobiElliptic.jacobiCn_two_mul`,
  `JacobiElliptic.jacobiDn_two_mul`, `JacobiElliptic.jacobiSn_sq_div_two`,
  `JacobiElliptic.jacobiCn_sq_div_two`, `JacobiElliptic.jacobiDn_sq_div_two`,
  `JacobiElliptic.inv_jacobiSn_sq_div_two`.
* **Zeros, signs, unique inversion, and period injectivity**:
  `JacobiElliptic.jacobiAm_eq_mul_pi_div_two_iff`, `JacobiElliptic.jacobiSn_eq_zero_iff`,
  `JacobiElliptic.jacobiCn_eq_zero_iff`, `JacobiElliptic.jacobiSn_neg_of_mem_Ioo`,
  `JacobiElliptic.existsUnique_jacobiSn_eq_of_mem_Ioo`,
  `JacobiElliptic.jacobiSn_cn_eq_iff`, `JacobiElliptic.exists_mem_Ico_jacobiSn_cn_eq`.
* **Two-term shift-product and linear shift relations** (DLMF §22.8):
  `JacobiElliptic.jacobiCn_mul_jacobiCn_add_eq`, `JacobiElliptic.jacobiDn_mul_jacobiDn_add_eq`,
  `JacobiElliptic.jacobi_linear_shift_of_eq`, `JacobiElliptic.jacobi_linear_shift_iff_of_all`.

## References

* F. W. J. Olver et al., *NIST Digital Library of Mathematical Functions* (DLMF),
  §22.4 (Special Values and Shifts), §22.6 (Double and Half Arguments), §22.8 (Addition Theorems).
* D. F. Lawden, *Elliptic Functions and Applications*, Applied Mathematical Sciences 80,
  Springer-Verlag, 1989, Chapter 2.
* Nina Smeenk, *Geometry of the discrete time Euler top and related 3-dimensional birational
  maps*, arXiv:2206.12003 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace JacobiElliptic

open Real TauCeti.Real

/-! ### Quarter-period shifts (DLMF §22.4.3) -/

/-- Quarter-period shift for `sn`: `sn(u + K, k) = cn(u, k) / dn(u, k)`. -/
theorem jacobiSn_add_quarterPeriod {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiSn k (u + legendreK k) = jacobiCn k u / jacobiDn k u := by
  have hdn : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  rw [jacobiSn_add hk, jacobiSn_legendreK hk, jacobiCn_legendreK hk, jacobiDn_legendreK hk]
  have hden : 1 - k ^ 2 * jacobiSn k u ^ 2 * 1 ^ 2 = jacobiDn k u ^ 2 := by
    rw [jacobiDn_sq hk.le u]; ring
  rw [hden, div_eq_div_iff (pow_ne_zero 2 hdn) hdn]
  ring

/-- Quarter-period shift for `cn`: `cn(u + K, k) = -√(1 - k²) sn(u, k) / dn(u, k)`. -/
theorem jacobiCn_add_quarterPeriod {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiCn k (u + legendreK k) = -√(1 - k ^ 2) * jacobiSn k u / jacobiDn k u := by
  have hdn : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  rw [jacobiCn_add hk, jacobiSn_legendreK hk, jacobiCn_legendreK hk, jacobiDn_legendreK hk]
  have hden : 1 - k ^ 2 * jacobiSn k u ^ 2 * 1 ^ 2 = jacobiDn k u ^ 2 := by
    rw [jacobiDn_sq hk.le u]; ring
  rw [hden, div_eq_div_iff (pow_ne_zero 2 hdn) hdn]
  ring

/-- Quarter-period shift for `dn`: `dn(u + K, k) = √(1 - k²) / dn(u, k)`. -/
theorem jacobiDn_add_quarterPeriod {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiDn k (u + legendreK k) = √(1 - k ^ 2) / jacobiDn k u := by
  have hdn : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  rw [jacobiDn_add hk, jacobiSn_legendreK hk, jacobiCn_legendreK hk, jacobiDn_legendreK hk]
  have hden : 1 - k ^ 2 * jacobiSn k u ^ 2 * 1 ^ 2 = jacobiDn k u ^ 2 := by
    rw [jacobiDn_sq hk.le u]; ring
  rw [hden, div_eq_div_iff (pow_ne_zero 2 hdn) hdn]
  ring

/-- Negative quarter-period shift for `sn`: `sn(u - K, k) = -cn(u, k) / dn(u, k)`. -/
theorem jacobiSn_sub_quarterPeriod {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiSn k (u - legendreK k) = -jacobiCn k u / jacobiDn k u := by
  have h : u - legendreK k = -(-u + legendreK k) := by ring
  rw [h, jacobiSn_neg, jacobiSn_add_quarterPeriod hk, jacobiCn_neg, jacobiDn_neg, neg_div]

/-- Negative quarter-period shift for `cn`: `cn(u - K, k) = √(1 - k²) sn(u, k) / dn(u, k)`. -/
theorem jacobiCn_sub_quarterPeriod {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiCn k (u - legendreK k) = √(1 - k ^ 2) * jacobiSn k u / jacobiDn k u := by
  have h : u - legendreK k = -(-u + legendreK k) := by ring
  rw [h, jacobiCn_neg, jacobiCn_add_quarterPeriod hk, jacobiSn_neg, jacobiDn_neg]
  ring

/-- Negative quarter-period shift for `dn`: `dn(u - K, k) = √(1 - k²) / dn(u, k)`. -/
theorem jacobiDn_sub_quarterPeriod {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiDn k (u - legendreK k) = √(1 - k ^ 2) / jacobiDn k u := by
  have h : u - legendreK k = -(-u + legendreK k) := by ring
  rw [h, jacobiDn_neg, jacobiDn_add_quarterPeriod hk, jacobiDn_neg]

/-- Quarter-period shift for `sn` at `-K + u`: `sn(-K + u, k) = -cn(u, k) / dn(u, k)`. -/
theorem jacobiSn_neg_legendreK_add {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiSn k (-legendreK k + u) = -jacobiCn k u / jacobiDn k u := by
  rw [neg_add_eq_sub, jacobiSn_sub_quarterPeriod hk]

/-- Quarter-period shift for `cn` at `-K + u`: `cn(-K + u, k) = √(1 - k²) sn(u, k) / dn(u, k)`. -/
theorem jacobiCn_neg_legendreK_add {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiCn k (-legendreK k + u) = √(1 - k ^ 2) * jacobiSn k u / jacobiDn k u := by
  rw [neg_add_eq_sub, jacobiCn_sub_quarterPeriod hk]

/-- Quarter-period shift for `dn` at `-K + u`: `dn(-K + u, k) = √(1 - k²) / dn(u, k)`. -/
theorem jacobiDn_neg_legendreK_add {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiDn k (-legendreK k + u) = √(1 - k ^ 2) / jacobiDn k u := by
  rw [neg_add_eq_sub, jacobiDn_sub_quarterPeriod hk]

/-- Squared quarter-period shift for `sn`: `sn(-K + u, k)² = cn(u, k)² / dn(u, k)²`. -/
theorem jacobiSn_neg_legendreK_add_sq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiSn k (-legendreK k + u) ^ 2 = jacobiCn k u ^ 2 / jacobiDn k u ^ 2 := by
  rw [jacobiSn_neg_legendreK_add hk, div_pow, neg_sq]

/-! ### Subtraction, symmetric sum/difference, and bilinear product identities (DLMF §22.8) -/

/-- Subtraction formula for `sn`. -/
theorem jacobiSn_sub {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    jacobiSn k (u - v) =
      (jacobiSn k u * jacobiCn k v * jacobiDn k v -
        jacobiSn k v * jacobiCn k u * jacobiDn k u) /
        (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) := by
  rw [sub_eq_add_neg, jacobiSn_add hk, jacobiSn_neg, jacobiCn_neg, jacobiDn_neg]
  ring

/-- Subtraction formula for `cn`. -/
theorem jacobiCn_sub {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    jacobiCn k (u - v) =
      (jacobiCn k u * jacobiCn k v +
        jacobiSn k u * jacobiDn k u * jacobiSn k v * jacobiDn k v) /
        (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) := by
  rw [sub_eq_add_neg, jacobiCn_add hk, jacobiSn_neg, jacobiCn_neg, jacobiDn_neg]
  ring

/-- Subtraction formula for `dn`. -/
theorem jacobiDn_sub {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    jacobiDn k (u - v) =
      (jacobiDn k u * jacobiDn k v +
        k ^ 2 * jacobiSn k u * jacobiCn k u * jacobiSn k v * jacobiCn k v) /
        (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) := by
  rw [sub_eq_add_neg, jacobiDn_add hk, jacobiSn_neg, jacobiCn_neg, jacobiDn_neg]
  ring

/-- Symmetric sum identity for `sn`. -/
theorem jacobiSn_add_add_jacobiSn_sub {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    jacobiSn k (u + v) + jacobiSn k (u - v) =
      2 * jacobiSn k u * jacobiCn k v * jacobiDn k v /
        (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) := by
  rw [jacobiSn_add hk, jacobiSn_sub hk]
  ring

/-- Symmetric sum identity for `cn`. -/
theorem jacobiCn_add_add_jacobiCn_sub {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    jacobiCn k (u + v) + jacobiCn k (u - v) =
      2 * jacobiCn k u * jacobiCn k v /
        (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) := by
  rw [jacobiCn_add hk, jacobiCn_sub hk]
  ring

/-- Symmetric sum identity for `dn`. -/
theorem jacobiDn_add_add_jacobiDn_sub {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    jacobiDn k (u + v) + jacobiDn k (u - v) =
      2 * jacobiDn k u * jacobiDn k v /
        (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) := by
  rw [jacobiDn_add hk, jacobiDn_sub hk]
  ring

/-- Symmetric difference identity for `sn`. -/
theorem jacobiSn_add_sub_jacobiSn_sub {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    jacobiSn k (u + v) - jacobiSn k (u - v) =
      2 * jacobiSn k v * jacobiCn k u * jacobiDn k u /
        (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) := by
  rw [jacobiSn_add hk, jacobiSn_sub hk]
  ring

/-- Symmetric difference identity for `cn`. -/
theorem jacobiCn_add_sub_jacobiCn_sub {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    jacobiCn k (u + v) - jacobiCn k (u - v) =
      -2 * jacobiSn k u * jacobiDn k u * jacobiSn k v * jacobiDn k v /
        (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) := by
  rw [jacobiCn_add hk, jacobiCn_sub hk]
  ring

/-- Symmetric difference identity for `dn`. -/
theorem jacobiDn_add_sub_jacobiDn_sub {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    jacobiDn k (u + v) - jacobiDn k (u - v) =
      -2 * k ^ 2 * jacobiSn k u * jacobiCn k u * jacobiSn k v * jacobiCn k v /
        (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) := by
  rw [jacobiDn_add hk, jacobiDn_sub hk]
  ring

/-- Bilinear symmetric product identity pairing `sn` and `dn`. -/
theorem jacobiSn_add_mul_jacobiDn_sub_add {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    jacobiSn k (u + v) * jacobiDn k (u - v) + jacobiSn k (u - v) * jacobiDn k (u + v) =
      2 * jacobiSn k u * jacobiDn k u * jacobiCn k v /
        (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) := by
  have hden : 1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2 ≠ 0 :=
    (one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk u v).ne'
  rw [jacobiSn_add hk, jacobiSn_sub hk, jacobiDn_add hk, jacobiDn_sub hk,
    div_mul_div_comm, div_mul_div_comm, ← add_div, div_eq_div_iff (mul_ne_zero hden hden) hden]
  have hc1 := jacobiSn_sq_add_jacobiCn_sq k u
  have hd2 := jacobiDn_sq hk.le v
  linear_combination
    (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) *
      (2 * jacobiSn k u * jacobiDn k u * jacobiCn k v * (hd2 + k ^ 2 * jacobiSn k v ^ 2 * hc1))

/-- Bilinear symmetric product identity pairing `cn` and `dn`. -/
theorem jacobiCn_add_mul_jacobiDn_sub_add {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    jacobiCn k (u + v) * jacobiDn k (u - v) + jacobiCn k (u - v) * jacobiDn k (u + v) =
      2 * jacobiCn k u * jacobiDn k u * jacobiCn k v * jacobiDn k v /
        (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) := by
  have hden : 1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2 ≠ 0 :=
    (one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk u v).ne'
  rw [jacobiCn_add hk, jacobiCn_sub hk, jacobiDn_add hk, jacobiDn_sub hk,
    div_mul_div_comm, div_mul_div_comm, ← add_div, div_eq_div_iff (mul_ne_zero hden hden) hden]
  ring

/-- Bilinear symmetric product identity pairing `cn` and `sn`. -/
theorem jacobiCn_add_mul_jacobiSn_sub_add {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    jacobiCn k (u + v) * jacobiSn k (u - v) + jacobiCn k (u - v) * jacobiSn k (u + v) =
      2 * jacobiSn k u * jacobiCn k u * jacobiDn k v /
        (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) := by
  have hden : 1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2 ≠ 0 :=
    (one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk u v).ne'
  rw [jacobiCn_add hk, jacobiCn_sub hk, jacobiSn_add hk, jacobiSn_sub hk,
    div_mul_div_comm, div_mul_div_comm, ← add_div, div_eq_div_iff (mul_ne_zero hden hden) hden]
  have hc2 := jacobiSn_sq_add_jacobiCn_sq k v
  have hd1 := jacobiDn_sq hk.le u
  linear_combination
    (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) *
      (2 * jacobiSn k u * jacobiCn k u * jacobiDn k v * (hc2 + jacobiSn k v ^ 2 * hd1))

/-! ### Double-argument and half-argument identities (DLMF §22.6(iii)) -/

/-- Double-argument formula for `sn`. -/
theorem jacobiSn_two_mul {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiSn k (2 * u) =
      2 * jacobiSn k u * jacobiCn k u * jacobiDn k u / (1 - k ^ 2 * jacobiSn k u ^ 4) := by
  rw [two_mul, jacobiSn_add hk]
  ring

/-- Double-argument formula for `cn`. -/
theorem jacobiCn_two_mul {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiCn k (2 * u) =
      (1 - 2 * jacobiSn k u ^ 2 + k ^ 2 * jacobiSn k u ^ 4) /
        (1 - k ^ 2 * jacobiSn k u ^ 4) := by
  rw [two_mul, jacobiCn_add hk]
  have hc := jacobiSn_sq_add_jacobiCn_sq k u
  have hd := jacobiDn_sq hk.le u
  have hnum :
      jacobiCn k u * jacobiCn k u - jacobiSn k u * jacobiDn k u * jacobiSn k u * jacobiDn k u =
        1 - 2 * jacobiSn k u ^ 2 + k ^ 2 * jacobiSn k u ^ 4 := by
    linear_combination hc - jacobiSn k u ^ 2 * hd
  have hden : 1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k u ^ 2 = 1 - k ^ 2 * jacobiSn k u ^ 4 := by
    ring
  rw [hnum, hden]

/-- Double-argument formula for `dn`. -/
theorem jacobiDn_two_mul {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiDn k (2 * u) =
      (1 - 2 * k ^ 2 * jacobiSn k u ^ 2 + k ^ 2 * jacobiSn k u ^ 4) /
        (1 - k ^ 2 * jacobiSn k u ^ 4) := by
  rw [two_mul, jacobiDn_add hk]
  have hc := jacobiSn_sq_add_jacobiCn_sq k u
  have hd := jacobiDn_sq hk.le u
  have hnum :
      jacobiDn k u * jacobiDn k u -
        k ^ 2 * jacobiSn k u * jacobiCn k u * jacobiSn k u * jacobiCn k u =
        1 - 2 * k ^ 2 * jacobiSn k u ^ 2 + k ^ 2 * jacobiSn k u ^ 4 := by
    linear_combination hd - k ^ 2 * jacobiSn k u ^ 2 * hc
  have hden : 1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k u ^ 2 = 1 - k ^ 2 * jacobiSn k u ^ 4 := by
    ring
  rw [hnum, hden]

/-- Half-argument formula for `sn²`: `sn(u / 2, k)² = (1 - cn(u, k)) / (1 + dn(u, k))`. -/
theorem jacobiSn_sq_div_two {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiSn k (u / 2) ^ 2 = (1 - jacobiCn k u) / (1 + jacobiDn k u) := by
  have hu : u = 2 * (u / 2) := by ring
  have h1dn : 1 + jacobiDn k u ≠ 0 := by linarith [jacobiDn_pos hk u]
  have hden : 1 - k ^ 2 * jacobiSn k (u / 2) ^ 4 ≠ 0 := by
    have hpos := one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk (u / 2) (u / 2)
    have hpow :
        1 - k ^ 2 * jacobiSn k (u / 2) ^ 2 * jacobiSn k (u / 2) ^ 2 =
          1 - k ^ 2 * jacobiSn k (u / 2) ^ 4 := by ring
    linarith
  rw [eq_div_iff h1dn]
  have hcn : jacobiCn k u =
      (1 - 2 * jacobiSn k (u / 2) ^ 2 + k ^ 2 * jacobiSn k (u / 2) ^ 4) /
        (1 - k ^ 2 * jacobiSn k (u / 2) ^ 4) := by
    conv_lhs => rw [hu]
    exact jacobiCn_two_mul hk (u / 2)
  have hdn : jacobiDn k u =
      (1 - 2 * k ^ 2 * jacobiSn k (u / 2) ^ 2 + k ^ 2 * jacobiSn k (u / 2) ^ 4) /
        (1 - k ^ 2 * jacobiSn k (u / 2) ^ 4) := by
    conv_lhs => rw [hu]
    exact jacobiDn_two_mul hk (u / 2)
  rw [hcn, hdn]
  apply mul_right_cancel₀ hden
  rw [mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ hden, sub_mul, one_mul,
    div_mul_cancel₀ _ hden]
  ring

/-- Half-argument formula for `cn²`: `cn(u / 2, k)² = (cn(u, k) + dn(u, k)) / (1 + dn(u, k))`. -/
theorem jacobiCn_sq_div_two {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiCn k (u / 2) ^ 2 = (jacobiCn k u + jacobiDn k u) / (1 + jacobiDn k u) := by
  have h1dn : 1 + jacobiDn k u ≠ 0 := by linarith [jacobiDn_pos hk u]
  have hc : jacobiCn k (u / 2) ^ 2 = 1 - jacobiSn k (u / 2) ^ 2 := by
    linarith [jacobiSn_sq_add_jacobiCn_sq k (u / 2)]
  rw [hc, jacobiSn_sq_div_two hk u, eq_div_iff h1dn, sub_mul, one_mul, div_mul_cancel₀ _ h1dn]
  ring

/-- Half-argument formula for `dn²`:
`dn(u / 2, k)² = (1 - k² + dn(u, k) + k² cn(u, k)) / (1 + dn(u, k))`. -/
theorem jacobiDn_sq_div_two {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiDn k (u / 2) ^ 2 =
      (1 - k ^ 2 + jacobiDn k u + k ^ 2 * jacobiCn k u) / (1 + jacobiDn k u) := by
  have h1dn : 1 + jacobiDn k u ≠ 0 := by linarith [jacobiDn_pos hk u]
  rw [jacobiDn_sq hk.le (u / 2), jacobiSn_sq_div_two hk u, eq_div_iff h1dn, sub_mul, one_mul,
    mul_assoc, div_mul_cancel₀ _ h1dn]
  ring

/-- Reciprocal half-argument formula for `sn²`:
`(sn(u / 2, k)²)⁻¹ = (dn(u, k) + 1) / (1 - cn(u, k))` whenever `sn(u / 2, k) ≠ 0`. -/
theorem inv_jacobiSn_sq_div_two {k : ℝ} (hk : k ^ 2 < 1) {u : ℝ} (hsn : jacobiSn k (u / 2) ≠ 0) :
    (jacobiSn k (u / 2) ^ 2)⁻¹ = (jacobiDn k u + 1) / (1 - jacobiCn k u) := by
  have hsq : jacobiSn k (u / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hsn
  have h1dn : 1 + jacobiDn k u ≠ 0 := by linarith [jacobiDn_pos hk u]
  have hmul : jacobiSn k (u / 2) ^ 2 * (1 + jacobiDn k u) = 1 - jacobiCn k u := by
    rw [jacobiSn_sq_div_two hk u, div_mul_cancel₀ _ h1dn]
  have hnum : 1 - jacobiCn k u ≠ 0 := by
    rw [← hmul]
    exact mul_ne_zero hsq h1dn
  rw [eq_div_iff hnum, inv_mul_eq_iff_eq_mul₀ hsq]
  linarith

/-! ### Zeros, signs, unique inversion, and period injectivity -/

/-- Value of the incomplete elliptic integral `F(n π / 2, k) = n K(k)` for integer `n`. -/
private theorem legendreF_int_mul_pi_div_two {k : ℝ} (hk : k ^ 2 < 1) (n : ℤ) :
    legendreF (n * (π / 2)) k = n * legendreK k := by
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have harg : ((m + m : ℤ) : ℝ) * (π / 2) = (m : ℝ) * π := by push_cast; ring
    rw [harg, legendreF_int_mul_pi k m]
    push_cast
    ring
  · have harg : ((2 * m + 1 : ℤ) : ℝ) * (π / 2) = π / 2 + (m : ℝ) * π := by push_cast; ring
    rw [harg, legendreF_add_int_mul_pi hk (π / 2) m, ← legendreK_def]
    push_cast
    ring

/-- The amplitude `am(u, k)` equals `n π / 2` if and only if `u = n K(k)`. -/
theorem jacobiAm_eq_mul_pi_div_two_iff {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) (n : ℤ) :
    jacobiAm k u = n * (π / 2) ↔ u = n * legendreK k := by
  rw [jacobiAm_eq_iff hk, legendreF_int_mul_pi_div_two hk n, eq_comm]

/-- Zero set of `sn`: `sn(u, k) = 0` if and only if `u = 2 n K(k)` for some `n ∈ ℤ`. -/
theorem jacobiSn_eq_zero_iff {k : ℝ} (hk : k ^ 2 < 1) {u : ℝ} :
    jacobiSn k u = 0 ↔ ∃ n : ℤ, u = 2 * n * legendreK k := by
  rw [jacobiSn_def, Real.sin_eq_zero_iff]
  refine exists_congr fun n ↦ ?_
  rw [eq_comm, jacobiAm_eq_iff hk, legendreF_int_mul_pi k n, eq_comm]

/-- Zero set of `cn`: `cn(u, k) = 0` if and only if `u = (2 n + 1) K(k)` for some `n ∈ ℤ`. -/
theorem jacobiCn_eq_zero_iff {k : ℝ} (hk : k ^ 2 < 1) {u : ℝ} :
    jacobiCn k u = 0 ↔ ∃ n : ℤ, u = (2 * n + 1) * legendreK k := by
  rw [jacobiCn_def, Real.cos_eq_zero_iff]
  refine exists_congr fun n ↦ ?_
  have harg : (2 * (n : ℝ) + 1) * π / 2 = π / 2 + (n : ℝ) * π := by ring
  rw [jacobiAm_eq_iff hk, harg, legendreF_add_int_mul_pi hk (π / 2) n, ← legendreK_def]
  constructor <;> intro h <;> linarith

/-- Negativity of `sn` on the open half-period `(-2 K(k), 0)`. -/
theorem jacobiSn_neg_of_mem_Ioo {k : ℝ} (hk : k ^ 2 < 1) {u : ℝ}
    (h2K : -(2 * legendreK k) < u) (h0 : u < 0) : jacobiSn k u < 0 := by
  have hpos : 0 < jacobiSn k (-u) := jacobiSn_pos hk ⟨by linarith, by linarith⟩
  rw [jacobiSn_neg] at hpos
  linarith

/-- Unique inversion of `sn(·, k)` on `(0, K(k))` for values `y ∈ (0, 1)`. -/
theorem existsUnique_jacobiSn_eq_of_mem_Ioo {k : ℝ} (hk : k ^ 2 < 1) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) :
    ∃! u, u ∈ Set.Ioo 0 (legendreK k) ∧ jacobiSn k u = y := by
  refine ⟨legendreF (Real.arcsin y) k, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [← legendreF_zero k]
    exact strictMono_legendreF hk (Real.arcsin_pos.2 hy0)
  · rw [legendreK_def]
    exact strictMono_legendreF hk (Real.arcsin_lt_pi_div_two.2 hy1)
  · rw [jacobiSn_def, jacobiAm_legendreF hk, Real.sin_arcsin (by linarith) hy1.le]
  · intro u ⟨hu, hsu⟩
    have hK : 0 < legendreK k := legendreK_pos hk
    have hu_mem : u ∈ Set.Icc (-legendreK k) (legendreK k) := ⟨by linarith [hu.1], hu.2.le⟩
    have hF_pos : 0 < legendreF (Real.arcsin y) k := by
      rw [← legendreF_zero k]
      exact strictMono_legendreF hk (Real.arcsin_pos.2 hy0)
    have hF_lt : legendreF (Real.arcsin y) k < legendreK k := by
      rw [legendreK_def]
      exact strictMono_legendreF hk (Real.arcsin_lt_pi_div_two.2 hy1)
    have hF_mem : legendreF (Real.arcsin y) k ∈ Set.Icc (-legendreK k) (legendreK k) :=
      ⟨by linarith, hF_lt.le⟩
    have hF_eq : jacobiSn k (legendreF (Real.arcsin y) k) = y := by
      rw [jacobiSn_def, jacobiAm_legendreF hk, Real.sin_arcsin (by linarith) hy1.le]
    exact (strictMonoOn_jacobiSn hk).injOn hu_mem hF_mem (hsu.trans hF_eq.symm)

/-- Period injectivity of `(sn, cn)`: `sn(u) = sn(v)` and `cn(u) = cn(v)` if and only if
`u = v + 4 n K(k)` for some `n ∈ ℤ`. -/
theorem jacobiSn_cn_eq_iff {k : ℝ} (hk : k ^ 2 < 1) {u v : ℝ} :
    jacobiSn k u = jacobiSn k v ∧ jacobiCn k u = jacobiCn k v ↔
      ∃ n : ℤ, u = v + 4 * n * legendreK k := by
  constructor
  · rintro ⟨hs, hc⟩
    rw [jacobiSn_def, jacobiSn_def] at hs
    rw [jacobiCn_def, jacobiCn_def] at hc
    have hcos : Real.cos (jacobiAm k u - jacobiAm k v) = 1 := by
      rw [Real.cos_sub, hs, hc]
      have hpyth := Real.sin_sq_add_cos_sq (jacobiAm k v)
      linarith
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hcos
    refine ⟨n, ?_⟩
    have ham : jacobiAm k u = jacobiAm k v + ((2 * n : ℤ) : ℝ) * π := by
      push_cast
      linarith
    have hF := congrArg (fun φ ↦ legendreF φ k) ham
    rw [legendreF_jacobiAm hk u, legendreF_add_int_mul_pi hk (jacobiAm k v) (2 * n),
      legendreF_jacobiAm hk v] at hF
    push_cast at hF
    linarith
  · rintro ⟨n, rfl⟩
    have hsn : jacobiSn k (v + n * (4 * legendreK k)) = jacobiSn k v :=
      (jacobiSn_periodic hk).int_mul n v
    have hcn : jacobiCn k (v + n * (4 * legendreK k)) = jacobiCn k v :=
      (jacobiCn_periodic hk).int_mul n v
    have harg : v + 4 * (n : ℝ) * legendreK k = v + (n : ℝ) * (4 * legendreK k) := by ring
    rw [harg]
    exact ⟨hsn, hcn⟩

/-- Surjectivity of `(sn, cn)` onto the unit circle from the fundamental period `[0, 4 K(k))`. -/
theorem exists_mem_Ico_jacobiSn_cn_eq {k : ℝ} (hk : k ^ 2 < 1) {s c : ℝ} (h : s ^ 2 + c ^ 2 = 1) :
    ∃ u ∈ Set.Ico 0 (4 * legendreK k), jacobiSn k u = s ∧ jacobiCn k u = c := by
  have hc_lo : -1 ≤ c := by nlinarith
  have hc_hi : c ≤ 1 := by nlinarith
  have h1c : 1 - c ^ 2 = s ^ 2 := by linarith
  have hθ_lo : 0 ≤ Real.arccos c := Real.arccos_nonneg c
  have hθ_hi : Real.arccos c ≤ π := Real.arccos_le_pi c
  have hcos_θ : Real.cos (Real.arccos c) = c := Real.cos_arccos hc_lo hc_hi
  have hsin_θ : Real.sin (Real.arccos c) = |s| := by
    rw [Real.sin_arccos, h1c, Real.sqrt_sq_eq_abs]
  have h4K : legendreF (2 * π) k = 4 * legendreK k := by
    have h2 := legendreF_int_mul_pi k 2
    push_cast at h2
    linarith
  by_cases hs : 0 ≤ s
  · refine ⟨legendreF (Real.arccos c) k, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [← legendreF_zero k]
      exact (strictMono_legendreF hk).monotone hθ_lo
    · rw [← h4K]
      exact strictMono_legendreF hk (by linarith [Real.pi_pos])
    · rw [jacobiSn_def, jacobiAm_legendreF hk, hsin_θ, abs_of_nonneg hs]
    · rw [jacobiCn_def, jacobiAm_legendreF hk, hcos_θ]
  · push Not at hs
    have hsin_pos : 0 < Real.sin (Real.arccos c) := by
      rw [hsin_θ, abs_of_neg hs]
      linarith
    have hθ_pos : 0 < Real.arccos c := by
      refine lt_of_le_of_ne hθ_lo fun h0 ↦ ?_
      rw [← h0, Real.sin_zero] at hsin_pos
      exact lt_irrefl 0 hsin_pos
    have hθ_lt : Real.arccos c < π := by
      refine lt_of_le_of_ne hθ_hi fun hpi ↦ ?_
      rw [hpi, Real.sin_pi] at hsin_pos
      exact lt_irrefl 0 hsin_pos
    refine ⟨legendreF (2 * π - Real.arccos c) k, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [← legendreF_zero k]
      exact (strictMono_legendreF hk).monotone (by linarith)
    · rw [← h4K]
      exact strictMono_legendreF hk (by linarith)
    · rw [jacobiSn_def, jacobiAm_legendreF hk, Real.sin_two_pi_sub, hsin_θ, abs_of_neg hs]
      ring
    · rw [jacobiCn_def, jacobiAm_legendreF hk, Real.cos_two_pi_sub, hcos_θ]

/-! ### Two-term shift-product identities and linear shift relations (DLMF §22.8) -/

/-- Two-term shift-product identity for `cn`:
`cn(u) cn(u + v) + sn(u) sn(u + v) dn(v) = cn(v)`. -/
theorem jacobiCn_mul_jacobiCn_add_eq {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    jacobiCn k u * jacobiCn k (u + v) + jacobiSn k u * jacobiSn k (u + v) * jacobiDn k v =
      jacobiCn k v := by
  have hden : 1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2 ≠ 0 :=
    (one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk u v).ne'
  rw [jacobiCn_add hk, jacobiSn_add hk, mul_div_assoc', mul_div_assoc', div_mul_eq_mul_div,
    ← add_div, div_eq_iff hden]
  have hc := jacobiSn_sq_add_jacobiCn_sq k u
  have hd := jacobiDn_sq hk.le v
  linear_combination jacobiCn k v * (hc + jacobiSn k u ^ 2 * hd)

/-- Two-term shift-product identity for `dn`:
`dn(u) dn(u + v) + k² sn(u) sn(u + v) cn(v) = dn(v)`. -/
theorem jacobiDn_mul_jacobiDn_add_eq {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    jacobiDn k u * jacobiDn k (u + v) +
      k ^ 2 * jacobiSn k u * jacobiSn k (u + v) * jacobiCn k v = jacobiDn k v := by
  have hden : 1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2 ≠ 0 :=
    (one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk u v).ne'
  rw [jacobiDn_add hk, jacobiSn_add hk, mul_div_assoc', mul_div_assoc', div_mul_eq_mul_div,
    ← add_div, div_eq_iff hden]
  have hd := jacobiDn_sq hk.le u
  have hc := jacobiSn_sq_add_jacobiCn_sq k v
  linear_combination jacobiDn k v * (hd + k ^ 2 * jacobiSn k u ^ 2 * hc)

/-- Sufficient condition for a universal linear relation among shifted Jacobi products. -/
theorem jacobi_linear_shift_of_eq {k : ℝ} (hk : k ^ 2 < 1) {v c_c c_s c_d c_1 : ℝ}
    (h0 : c_c * jacobiCn k v + c_d * jacobiDn k v + c_1 = 0)
    (hs : c_s = c_c * jacobiDn k v + c_d * k ^ 2 * jacobiCn k v) (u : ℝ) :
    c_c * (jacobiCn k u * jacobiCn k (u + v)) +
      c_s * (jacobiSn k u * jacobiSn k (u + v)) +
      c_d * (jacobiDn k u * jacobiDn k (u + v)) + c_1 = 0 := by
  have hcn := jacobiCn_mul_jacobiCn_add_eq hk u v
  have hdn := jacobiDn_mul_jacobiDn_add_eq hk u v
  rw [hs]
  linear_combination c_c * hcn + c_d * hdn + h0

/-- For every shift `v`, there exists `u` with both `sn(u, k) ≠ 0` and `sn(u + v, k) ≠ 0`. -/
private theorem exists_jacobiSn_ne_zero_and_add {k : ℝ} (hk : k ^ 2 < 1) (v : ℝ) :
    ∃ u : ℝ, jacobiSn k u ≠ 0 ∧ jacobiSn k (u + v) ≠ 0 := by
  have hK : 0 < legendreK k := legendreK_pos hk
  by_cases h1 : jacobiSn k (legendreK k / 2 + v) ≠ 0
  · refine ⟨legendreK k / 2, ?_, h1⟩
    exact (jacobiSn_pos hk ⟨by linarith, by linarith⟩).ne'
  · push Not at h1
    refine ⟨legendreK k, by rw [jacobiSn_legendreK hk]; exact one_ne_zero, fun h2 ↦ ?_⟩
    obtain ⟨m, hm⟩ := (jacobiSn_eq_zero_iff hk).1 h1
    obtain ⟨n, hn⟩ := (jacobiSn_eq_zero_iff hk).1 h2
    have hdiff : legendreK k / 2 = 2 * ((n - m : ℤ) : ℝ) * legendreK k := by
      push_cast
      linarith
    have hK_ne : legendreK k ≠ 0 := hK.ne'
    have hrat : (4 * (n - m) : ℤ) = 1 := by
      have hreal : (4 * (n - m) : ℝ) = 1 := by
        apply mul_right_cancel₀ hK_ne
        linarith
      exact_mod_cast hreal
    omega

/-- Exact characterization of universal linear relations among the shifted products
`cn(u) cn(u + v)`, `sn(u) sn(u + v)`, `dn(u) dn(u + v)`, and `1`. -/
theorem jacobi_linear_shift_iff_of_all {k : ℝ} (hk : k ^ 2 < 1) (v c_c c_s c_d c_1 : ℝ) :
    (∀ u, c_c * (jacobiCn k u * jacobiCn k (u + v)) +
        c_s * (jacobiSn k u * jacobiSn k (u + v)) +
        c_d * (jacobiDn k u * jacobiDn k (u + v)) + c_1 = 0) ↔
      (c_c * jacobiCn k v + c_d * jacobiDn k v + c_1 = 0 ∧
        c_s = c_c * jacobiDn k v + c_d * k ^ 2 * jacobiCn k v) := by
  constructor
  · intro hall
    have h0 : c_c * jacobiCn k v + c_d * jacobiDn k v + c_1 = 0 := by
      have h := hall 0
      simpa [jacobiCn_zero, jacobiSn_zero, jacobiDn_zero] using h
    refine ⟨h0, ?_⟩
    obtain ⟨u, hu1, hu2⟩ := exists_jacobiSn_ne_zero_and_add hk v
    have hu := hall u
    have hcn := jacobiCn_mul_jacobiCn_add_eq hk u v
    have hdn := jacobiDn_mul_jacobiDn_add_eq hk u v
    have hprod :
        (c_s - (c_c * jacobiDn k v + c_d * k ^ 2 * jacobiCn k v)) *
          (jacobiSn k u * jacobiSn k (u + v)) = 0 := by
      linear_combination hu - c_c * hcn - c_d * hdn - h0
    rcases mul_eq_zero.1 hprod with hcoeff | hsn
    · linarith
    · exact absurd hsn (mul_ne_zero hu1 hu2)
  · rintro ⟨h0, hs⟩ u
    exact jacobi_linear_shift_of_eq hk h0 hs u

end JacobiElliptic
