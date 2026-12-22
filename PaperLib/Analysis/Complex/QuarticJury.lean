/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.UnitDiskStability

import PaperLib.Analysis.ODE.QuarticRouthHurwitz
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Basic

/-!
# Quartic Jury–Schur–Cohn Unit-Disk Stability Criteria and `4 × 4` Schur Matrices

Extends `PaperLib.Analysis.Complex.UnitDiskStability` to real monic quartic polynomials and
`4 × 4` real matrices under standard Lean axioms via the Cayley–Möbius transform
`z = (w + 1) / (w - 1)` and `PaperLib.Analysis.ODE.QuarticRouthHurwitz`:
1. **Cayley–Hurwitz and Jury–Schur–Cohn quartic criteria (`PaperLib.Polynomial`)**.
2. **Simple unit-root stability exchange (`PaperLib.Polynomial`)**.
3. **`4 × 4` matrix Schur stability criteria (`PaperLib.Matrix`)**.

## Main declarations

* `PaperLib.Polynomial.hasRootsInUnitDisk_quartic_iff_cayley`,
  `PaperLib.Polynomial.forall_norm_lt_one_of_quartic_iff_cayley`,
  `PaperLib.Polynomial.hasRootsInUnitDisk_quartic_iff_jury`,
  `PaperLib.Polynomial.forall_norm_lt_one_of_quartic_iff`,
  `PaperLib.Polynomial.hasRootsInUnitDisk_quartic_iff_schurCohn`,
  `PaperLib.Polynomial.hasRootsInUnitDisk_quartic_iff_jury_minimal`.
* `PaperLib.Polynomial.eventually_hasRootsInUnitDisk_quartic_iff_eval_one_pos`.
* `PaperLib.Matrix.isSchurStable_fin_four_iff_of_charpoly`,
  `PaperLib.Matrix.isSchurStable_fin_four_iff_cayley_of_charpoly`,
  `PaperLib.Matrix.isSchurStable_fin_four_iff_jury`,
  `PaperLib.Matrix.isSchurStable_fin_four_iff_cayley_minor`.

## References

* M. Marden, *Geometry of Polynomials*, Math. Surveys 3, AMS (1949), DOI `10.1090/surv/003`.
* O. Bottema, *The Routh-Hurwitz Condition for the Biquadratic Equation*, Indag. Math. 59 (1956),
  403–406, DOI `10.1016/s1385-7258(56)50054-6`.
* B. D. O. Anderson and E. I. Jury, *A simplified Schur-Cohn test*, IEEE Trans. Automat. Control
  18(2) (1973), 157–163, DOI `10.1109/tac.1973.1100253`.
* Y. Bistritz, *Reflections on Schur-Cohn matrices and Jury-Marden tables and classification of
  related unit circle zero location criteria*, Circuits Systems Signal Process. 15(1) (1996),
  111–136, DOI `10.1007/bf01187696`.
* Q. I. Rahman and G. Schmeisser, *Analytic Theory of Polynomials*, Oxford Univ. Press (2002),
  DOI `10.1093/oso/9780198534938.001.0001`.
* Yogesh Trivedi, Ram Singh, Anushaya Mohapatra, *The evolutionary stability of partial
  migration with Allee effects*, arXiv:2203.00321 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix Polynomial
open scoped Topology

/-! ### 1. Cayley–Hurwitz and Jury–Schur–Cohn Quartic Stability Criteria -/

namespace PaperLib.Polynomial

section QuarticJury

private lemma quartic_eval_one_pos_of_hasRootsInUnitDisk {a₃ a₂ a₁ a₀ : ℝ}
    (hp : (X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).HasRootsInUnitDisk) :
    0 < 1 + a₃ + a₂ + a₁ + a₀ := by
  obtain ⟨p₁, q₁, p₂, q₂, hfac⟩ := exists_quartic_eq_mul_monic_quadratics a₃ a₂ a₁ a₀
  rw [hfac, hasRootsInUnitDisk_mul_iff] at hp
  obtain ⟨h₁, _, _⟩ := (hasRootsInUnitDisk_quadratic_iff p₁ q₁).mp hp.1
  obtain ⟨h₂, _, _⟩ := (hasRootsInUnitDisk_quadratic_iff p₂ q₂).mp hp.2
  obtain ⟨ha₃, ha₂, ha₁, ha₀, _, _⟩ := routhHurwitz_quartic_factor_id hfac.symm
  have hid : 1 + a₃ + a₂ + a₁ + a₀ = (1 + p₁ + q₁) * (1 + p₂ + q₂) := by
    rw [ha₃, ha₂, ha₁, ha₀]; ring
  exact hid ▸ mul_pos h₁ h₂

private lemma cayley_quartic_transform_id (a₃ a₂ a₁ a₀ : ℝ) {w : ℂ} (hw : w ≠ 1) :
    (w - 1) ^ 4 * (((w + 1) / (w - 1)) ^ 4 + (a₃ : ℂ) * ((w + 1) / (w - 1)) ^ 3 +
      (a₂ : ℂ) * ((w + 1) / (w - 1)) ^ 2 + (a₁ : ℂ) * ((w + 1) / (w - 1)) + (a₀ : ℂ)) =
      ((1 + a₃ + a₂ + a₁ + a₀ : ℝ) : ℂ) * w ^ 4 +
        ((2 * (2 + a₃ - a₁ - 2 * a₀) : ℝ) : ℂ) * w ^ 3 +
        ((2 * (3 - a₂ + 3 * a₀) : ℝ) : ℂ) * w ^ 2 +
        ((2 * (2 - a₃ + a₁ - 2 * a₀) : ℝ) : ℂ) * w + ((1 - a₃ + a₂ - a₁ + a₀ : ℝ) : ℂ) := by
  have hsub : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  push_cast; field_simp [hsub]; ring

/-- **Quartic Cayley–Hurwitz unit-disk criterion**: a real monic quartic
`X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀` has all complex roots strictly inside the
open unit disk if and only if its Cayley–Möbius transform satisfies the minimal quartic
Routh–Hurwitz inequalities. -/
theorem hasRootsInUnitDisk_quartic_iff_cayley (a₃ a₂ a₁ a₀ : ℝ) :
    (X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).HasRootsInUnitDisk ↔
      0 < 1 + a₃ + a₂ + a₁ + a₀ ∧ 0 < 1 - a₃ + a₂ - a₁ + a₀ ∧
      0 < 2 + a₃ - a₁ - 2 * a₀ ∧ 0 < 2 - a₃ + a₁ - 2 * a₀ ∧
      (1 + a₃ + a₂ + a₁ + a₀) * (2 - a₃ + a₁ - 2 * a₀) ^ 2 +
        (2 + a₃ - a₁ - 2 * a₀) ^ 2 * (1 - a₃ + a₂ - a₁ + a₀) <
        (2 + a₃ - a₁ - 2 * a₀) * (3 - a₂ + 3 * a₀) * (2 - a₃ + a₁ - 2 * a₀) * 2 := by
  let p : ℝ[X] := X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀
  have haeval (z : ℂ) :
      aeval z p = z ^ 4 + (a₃ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) := by
    simp only [p, map_add, map_mul, map_pow, aeval_X, aeval_C]; rfl
  set c₄ : ℝ := 1 + a₃ + a₂ + a₁ + a₀; set c₀ : ℝ := 1 - a₃ + a₂ - a₁ + a₀
  set d₃ : ℝ := 2 + a₃ - a₁ - 2 * a₀; set d₂ : ℝ := 3 - a₂ + 3 * a₀
  set d₁ : ℝ := 2 - a₃ + a₁ - 2 * a₀
  have hcond_iff : (0 < c₄ ∧ 0 < (2 * d₃) / c₄ ∧ 0 < (2 * d₁) / c₄ ∧ 0 < c₀ / c₄ ∧
      ((2 * d₁) / c₄) ^ 2 + ((2 * d₃) / c₄) ^ 2 * (c₀ / c₄) <
        ((2 * d₃) / c₄) * ((2 * d₂) / c₄) * ((2 * d₁) / c₄)) ↔
      0 < c₄ ∧ 0 < c₀ ∧ 0 < d₃ ∧ 0 < d₁ ∧ c₄ * d₁ ^ 2 + d₃ ^ 2 * c₀ < d₃ * d₂ * d₁ * 2 := by
    constructor
    · rintro ⟨hc₄, hd₃_div, hd₁_div, hc₀_div, hH_div⟩
      have hmul := mul_lt_mul_of_pos_right hH_div (pow_pos hc₄ 3)
      have hlhs : (((2 * d₁) / c₄) ^ 2 + ((2 * d₃) / c₄) ^ 2 * (c₀ / c₄)) * c₄ ^ 3 =
          4 * (c₄ * d₁ ^ 2 + d₃ ^ 2 * c₀) := by field_simp [hc₄.ne']; ring
      have hrhs : ((2 * d₃) / c₄) * ((2 * d₂) / c₄) * ((2 * d₁) / c₄) * c₄ ^ 3 =
          4 * (d₃ * d₂ * d₁ * 2) := by field_simp [hc₄.ne']; ring
      exact ⟨hc₄, (div_pos_iff_of_pos_right hc₄).mp hc₀_div,
        by linarith [(div_pos_iff_of_pos_right hc₄).mp hd₃_div],
        by linarith [(div_pos_iff_of_pos_right hc₄).mp hd₁_div], by linarith⟩
    · rintro ⟨hc₄, hc₀, hd₃, hd₁, hH⟩
      refine ⟨hc₄, div_pos (by linarith) hc₄, div_pos (by linarith) hc₄, div_pos hc₀ hc₄, ?_⟩
      have hdiff : ((2 * d₃) / c₄) * ((2 * d₂) / c₄) * ((2 * d₁) / c₄) -
          (((2 * d₁) / c₄) ^ 2 + ((2 * d₃) / c₄) ^ 2 * (c₀ / c₄)) =
          4 * (d₃ * d₂ * d₁ * 2 - (c₄ * d₁ ^ 2 + d₃ ^ 2 * c₀)) / c₄ ^ 3 := by
        field_simp [hc₄.ne']; ring
      linarith [div_pos (by linarith : 0 < 4 * (d₃ * d₂ * d₁ * 2 - (c₄ * d₁ ^ 2 + d₃ ^ 2 * c₀)))
        (pow_pos hc₄ 3)]
  rw [← hcond_iff]
  constructor
  · intro hdisk
    have hc₄ : 0 < c₄ := quartic_eval_one_pos_of_hasRootsInUnitDisk hdisk
    refine ⟨hc₄, (forall_re_neg_of_quartic_iff_minimal
      ((2 * d₃) / c₄) ((2 * d₂) / c₄) ((2 * d₁) / c₄) (c₀ / c₄)).mp fun w hw ↦ ?_⟩
    have hc₄C : (c₄ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₄.ne'
    have hq0 : (c₄ : ℂ) * w ^ 4 + ((2 * d₃ : ℝ) : ℂ) * w ^ 3 + ((2 * d₂ : ℝ) : ℂ) * w ^ 2 +
        ((2 * d₁ : ℝ) : ℂ) * w + (c₀ : ℂ) = 0 := by
      have hmul := congrArg ((c₄ : ℂ) * ·) hw; simp only [mul_zero, Complex.ofReal_div] at hmul
      field_simp [hc₄C] at hmul; push_cast; push_cast at hmul; linear_combination hmul
    have hw_ne : w ≠ 1 := fun h1 ↦ by
      rw [h1] at hq0
      have hsum : (c₄ : ℂ) * 1 ^ 4 + ((2 * d₃ : ℝ) : ℂ) * 1 ^ 3 + ((2 * d₂ : ℝ) : ℂ) * 1 ^ 2 +
          ((2 * d₁ : ℝ) : ℂ) * 1 + (c₀ : ℂ) = 16 := by dsimp [c₄, c₀, d₃, d₂, d₁]; push_cast; ring
      rw [hsum] at hq0; exact (by norm_num : (16 : ℂ) ≠ 0) hq0
    have hz0 : aeval ((w + 1) / (w - 1)) p = 0 := by
      rw [haeval]
      have hmul := cayley_quartic_transform_id a₃ a₂ a₁ a₀ hw_ne
      change _ = (c₄ : ℂ) * w ^ 4 + ((2 * d₃ : ℝ) : ℂ) * w ^ 3 +
        ((2 * d₂ : ℝ) : ℂ) * w ^ 2 + ((2 * d₁ : ℝ) : ℂ) * w + (c₀ : ℂ) at hmul
      rw [hq0] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 (sub_ne_zero.mpr hw_ne))
    exact (norm_cayley_lt_one_iff hw_ne).mp (hdisk _ hz0)
  · rintro ⟨hc₄, hrh⟩ z hz
    rw [haeval] at hz
    have hz_ne : z ≠ 1 := fun h1 ↦ by
      rw [h1] at hz
      have hc₄_eq :
          (1 : ℂ) ^ 4 + (a₃ : ℂ) * 1 ^ 3 + (a₂ : ℂ) * 1 ^ 2 + (a₁ : ℂ) * 1 + (a₀ : ℂ) = c₄ := by
        dsimp [c₄]; push_cast; ring
      rw [hc₄_eq] at hz; exact (Complex.ofReal_ne_zero.mpr hc₄.ne') hz
    set w : ℂ := (z + 1) / (z - 1)
    have hpoly : (c₄ : ℂ) * w ^ 4 + ((2 * d₃ : ℝ) : ℂ) * w ^ 3 + ((2 * d₂ : ℝ) : ℂ) * w ^ 2 +
        ((2 * d₁ : ℝ) : ℂ) * w + (c₀ : ℂ) = 0 := by
      have htr := cayley_quartic_transform_id a₃ a₂ a₁ a₀ (cayley_ne_one hz_ne)
      rw [cayley_involutive hz_ne, hz, mul_zero] at htr; exact htr.symm
    have hmonic : w ^ 4 + (((2 * d₃) / c₄ : ℝ) : ℂ) * w ^ 3 + (((2 * d₂) / c₄ : ℝ) : ℂ) * w ^ 2 +
        (((2 * d₁) / c₄ : ℝ) : ℂ) * w + ((c₀ / c₄ : ℝ) : ℂ) = 0 := by
      have hc₄C : (c₄ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₄.ne'
      apply mul_left_cancel₀ hc₄C
      rw [mul_zero]; push_cast; field_simp [hc₄C]; push_cast at hpoly; linear_combination hpoly
    exact (re_cayley_neg_iff hz_ne).mp ((forall_re_neg_of_quartic_iff_minimal
      ((2 * d₃) / c₄) ((2 * d₂) / c₄) ((2 * d₁) / c₄) (c₀ / c₄)).mpr hrh w hmonic)

/-- **Quartic Cayley–Hurwitz unit-disk criterion (direct complex-root form)**. -/
theorem forall_norm_lt_one_of_quartic_iff_cayley (a₃ a₂ a₁ a₀ : ℝ) :
    (∀ z : ℂ, z ^ 4 + (a₃ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 →
        ‖z‖ < 1) ↔
      0 < 1 + a₃ + a₂ + a₁ + a₀ ∧ 0 < 1 - a₃ + a₂ - a₁ + a₀ ∧
      0 < 2 + a₃ - a₁ - 2 * a₀ ∧ 0 < 2 - a₃ + a₁ - 2 * a₀ ∧
      (1 + a₃ + a₂ + a₁ + a₀) * (2 - a₃ + a₁ - 2 * a₀) ^ 2 +
        (2 + a₃ - a₁ - 2 * a₀) ^ 2 * (1 - a₃ + a₂ - a₁ + a₀) <
        (2 + a₃ - a₁ - 2 * a₀) * (3 - a₂ + 3 * a₀) * (2 - a₃ + a₁ - 2 * a₀) * 2 := by
  have heq (z : ℂ) : aeval z (X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) =
      z ^ 4 + (a₃ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) := by
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]; rfl
  simpa only [hasRootsInUnitDisk_iff, heq] using hasRootsInUnitDisk_quartic_iff_cayley a₃ a₂ a₁ a₀

private lemma cayley_hurwitz_iff_jury_quartic (a₃ a₂ a₁ a₀ : ℝ) :
    (0 < 1 + a₃ + a₂ + a₁ + a₀ ∧ 0 < 1 - a₃ + a₂ - a₁ + a₀ ∧
      0 < 2 + a₃ - a₁ - 2 * a₀ ∧ 0 < 2 - a₃ + a₁ - 2 * a₀ ∧
      (1 + a₃ + a₂ + a₁ + a₀) * (2 - a₃ + a₁ - 2 * a₀) ^ 2 +
        (2 + a₃ - a₁ - 2 * a₀) ^ 2 * (1 - a₃ + a₂ - a₁ + a₀) <
        (2 + a₃ - a₁ - 2 * a₀) * (3 - a₂ + 3 * a₀) * (2 - a₃ + a₁ - 2 * a₀) * 2) ↔
    (0 < 1 + a₃ + a₂ + a₁ + a₀ ∧ 0 < 1 - a₃ + a₂ - a₁ + a₀ ∧ |a₀| < 1 ∧
      |a₁ - a₀ * a₃| < 1 - a₀ ^ 2 ∧
      (a₁ - a₀ * a₃) * (a₁ - a₃) < (1 - a₂ + a₀) * (1 - a₀) ^ 2) := by
  set c₄ : ℝ := 1 + a₃ + a₂ + a₁ + a₀; set c₀ : ℝ := 1 - a₃ + a₂ - a₁ + a₀
  set d₃ : ℝ := 2 + a₃ - a₁ - 2 * a₀; set d₂ : ℝ := 3 - a₂ + 3 * a₀
  set d₁ : ℝ := 2 - a₃ + a₁ - 2 * a₀
  set Δ : ℝ := (1 - a₂ + a₀) * (1 - a₀) ^ 2 - (a₁ - a₀ * a₃) * (a₁ - a₃)
  have hH_id : d₃ * d₂ * d₁ * 2 - (c₄ * d₁ ^ 2 + d₃ ^ 2 * c₀) = 16 * Δ := by
    dsimp [c₄, c₀, d₃, d₂, d₁, Δ]; ring
  have hidA : d₁ * (1 - a₀ ^ 2 - (a₁ - a₀ * a₃)) = Δ + c₀ * (1 - a₀) ^ 2 := by
    dsimp [c₀, d₁, Δ]; ring
  have hidB : d₃ * (1 - a₀ ^ 2 + (a₁ - a₀ * a₃)) = Δ + c₄ * (1 - a₀) ^ 2 := by
    dsimp [c₄, d₃, Δ]; ring
  constructor
  · rintro ⟨hc₄, hc₀, hd₃, hd₁, hH⟩
    have hΔ : 0 < Δ := by linarith [hH_id]
    have ha₀_lt : a₀ < 1 := by linarith [show d₃ + d₁ = 4 * (1 - a₀) by dsimp [d₃, d₁]; ring]
    have hd₂ : 0 < d₂ := by
      have hprod : 0 < d₃ * d₂ * d₁ * 2 := by nlinarith [sq_nonneg d₁, sq_nonneg d₃]
      nlinarith [mul_pos hd₃ hd₁]
    have ha₀_gt : -1 < a₀ := by
      linarith [show 2 * d₂ + c₄ + c₀ = 8 * (1 + a₀) by dsimp [c₄, c₀, d₂]; ring]
    exact ⟨hc₄, hc₀, abs_lt.mpr ⟨ha₀_gt, ha₀_lt⟩,
      abs_lt.mpr ⟨by nlinarith [hidB, sq_nonneg (1 - a₀)],
        by nlinarith [hidA, sq_nonneg (1 - a₀)]⟩, sub_pos.mp hΔ⟩
  · rintro ⟨hc₄, hc₀, _, hrefl_abs, hΔ_lt⟩
    obtain ⟨hlower, hupper⟩ := abs_lt.mp hrefl_abs
    have hΔ : 0 < Δ := sub_pos.mpr hΔ_lt
    exact ⟨hc₄, hc₀, by nlinarith [hidB, sq_nonneg (1 - a₀)],
      by nlinarith [hidA, sq_nonneg (1 - a₀)], by linarith [hH_id]⟩

/-- **Quartic Jury–Schur–Cohn criterion**: `X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀`
has all complex roots in the open unit disk iff the five Jury inequalities hold. -/
theorem hasRootsInUnitDisk_quartic_iff_jury (a₃ a₂ a₁ a₀ : ℝ) :
    (X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).HasRootsInUnitDisk ↔
      0 < 1 + a₃ + a₂ + a₁ + a₀ ∧ 0 < 1 - a₃ + a₂ - a₁ + a₀ ∧ |a₀| < 1 ∧
      |a₁ - a₀ * a₃| < 1 - a₀ ^ 2 ∧
      (a₁ - a₀ * a₃) * (a₁ - a₃) < (1 - a₂ + a₀) * (1 - a₀) ^ 2 :=
  (hasRootsInUnitDisk_quartic_iff_cayley a₃ a₂ a₁ a₀).trans
    (cayley_hurwitz_iff_jury_quartic a₃ a₂ a₁ a₀)

/-- **Quartic Jury–Schur–Cohn criterion (direct complex-root form)**. -/
theorem forall_norm_lt_one_of_quartic_iff (a₃ a₂ a₁ a₀ : ℝ) :
    (∀ z : ℂ, z ^ 4 + (a₃ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 →
        ‖z‖ < 1) ↔
      0 < 1 + a₃ + a₂ + a₁ + a₀ ∧ 0 < 1 - a₃ + a₂ - a₁ + a₀ ∧ |a₀| < 1 ∧
      |a₁ - a₀ * a₃| < 1 - a₀ ^ 2 ∧
      (a₁ - a₀ * a₃) * (a₁ - a₃) < (1 - a₂ + a₀) * (1 - a₀) ^ 2 :=
  (forall_norm_lt_one_of_quartic_iff_cayley a₃ a₂ a₁ a₀).trans
    (cayley_hurwitz_iff_jury_quartic a₃ a₂ a₁ a₀)

/-- **Quartic Schur–Cohn inner-determinant criterion**. -/
theorem hasRootsInUnitDisk_quartic_iff_schurCohn (a₃ a₂ a₁ a₀ : ℝ) :
    (X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).HasRootsInUnitDisk ↔
      0 < 1 + a₃ + a₂ + a₁ + a₀ ∧ 0 < 1 - a₃ + a₂ - a₁ + a₀ ∧ |a₀| < 1 ∧
      |a₁ - a₀ * a₃| < 1 - a₀ ^ 2 ∧
      |(1 - a₀ ^ 2) * (1 - a₀) * a₂ - (a₁ - a₀ * a₃) * (a₃ - a₀ * a₁)| <
        (1 - a₀ ^ 2) ^ 2 - (a₁ - a₀ * a₃) ^ 2 := by
  rw [hasRootsInUnitDisk_quartic_iff_jury]
  have hid_sub : (1 - a₀ ^ 2) ^ 2 - (a₁ - a₀ * a₃) ^ 2 -
      ((1 - a₀ ^ 2) * (1 - a₀) * a₂ - (a₁ - a₀ * a₃) * (a₃ - a₀ * a₁)) =
      (1 + a₀) * ((1 - a₂ + a₀) * (1 - a₀) ^ 2 - (a₁ - a₀ * a₃) * (a₁ - a₃)) := by ring
  have hid_add : (1 - a₀ ^ 2) ^ 2 - (a₁ - a₀ * a₃) ^ 2 +
      ((1 - a₀ ^ 2) * (1 - a₀) * a₂ - (a₁ - a₀ * a₃) * (a₃ - a₀ * a₁)) =
      (1 - a₀) * ((1 - a₀ ^ 2) * (1 + a₂ + a₀) - (a₁ - a₀ * a₃) * (a₃ + a₁)) := by ring
  constructor
  · rintro ⟨hc₄, hc₀, ha₀_abs, hrefl, hΔ⟩
    obtain ⟨ha₀_gt, ha₀_lt⟩ := abs_lt.mp ha₀_abs
    refine ⟨hc₄, hc₀, ha₀_abs, hrefl, abs_lt.mpr ⟨?_, ?_⟩⟩
    · have hS : |a₃ + a₁| < 1 + a₂ + a₀ := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hmul : |(a₁ - a₀ * a₃) * (a₃ + a₁)| < (1 - a₀ ^ 2) * (1 + a₂ + a₀) := by
        rw [abs_mul]; exact mul_lt_mul'' hrefl hS (abs_nonneg _) (abs_nonneg _)
      have hQ : 0 < (1 - a₀ ^ 2) * (1 + a₂ + a₀) - (a₁ - a₀ * a₃) * (a₃ + a₁) := by
        linarith [le_abs_self ((a₁ - a₀ * a₃) * (a₃ + a₁))]
      linarith [hid_add, mul_pos (sub_pos.mpr ha₀_lt) hQ]
    · linarith [hid_sub, mul_pos (by linarith : 0 < 1 + a₀) (sub_pos.mpr hΔ)]
  · rintro ⟨hc₄, hc₀, ha₀_abs, hrefl, hsc⟩
    obtain ⟨ha₀_gt, _⟩ := abs_lt.mp ha₀_abs
    have hpos : 0 < (1 + a₀) * ((1 - a₂ + a₀) * (1 - a₀) ^ 2 - (a₁ - a₀ * a₃) * (a₁ - a₃)) := by
      linarith [hid_sub, (abs_lt.mp hsc).2]
    have h1a₀ : 0 < 1 + a₀ := by linarith
    exact ⟨hc₄, hc₀, ha₀_abs, hrefl, sub_pos.mp (by nlinarith)⟩

/-- **Minimal four-inequality quartic Jury criterion**. -/
theorem hasRootsInUnitDisk_quartic_iff_jury_minimal (a₃ a₂ a₁ a₀ : ℝ) :
    (X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).HasRootsInUnitDisk ↔
      0 < 1 + a₃ + a₂ + a₁ + a₀ ∧ 0 < 1 - a₃ + a₂ - a₁ + a₀ ∧
      |a₁ - a₀ * a₃| < 1 - a₀ ^ 2 ∧
      (a₁ - a₀ * a₃) * (a₁ - a₃) < (1 - a₂ + a₀) * (1 - a₀) ^ 2 := by
  rw [hasRootsInUnitDisk_quartic_iff_jury]
  refine ⟨fun ⟨h₁, h₂, _, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₄, h₅⟩,
    fun ⟨h₁, h₂, h₄, h₅⟩ ↦ ⟨h₁, h₂, ?_, h₄, h₅⟩⟩
  have hsq : a₀ ^ 2 < 1 := by linarith [abs_nonneg (a₁ - a₀ * a₃)]
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

/-! ### 2. Simple Unit-Root Perturbation and Stability Exchange -/

private lemma coeff_quartic_apply (a₃ a₂ a₁ a₀ : ℝ) :
    let P : ℝ[X] := X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀
    P.coeff 3 = a₃ ∧ P.coeff 2 = a₂ ∧ P.coeff 1 = a₁ ∧ P.coeff 0 = a₀ := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> {
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, mul_ite, mul_one, mul_zero]
    norm_num }

/-- **Simple unit-root stability exchange for real quartic families**: near `s = 0` where `p_0` is
`(X - 1) * q` with `q.HasRootsInUnitDisk`, `p_s.HasRootsInUnitDisk ↔ 0 < p_s.eval 1`. -/
theorem eventually_hasRootsInUnitDisk_quartic_iff_eval_one_pos {b₂ b₁ b₀ : ℝ}
    (hq : (X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀).HasRootsInUnitDisk)
    {a₃ a₂ a₁ a₀ : ℝ → ℝ} (ha₃ : ContinuousAt a₃ 0) (ha₂ : ContinuousAt a₂ 0)
    (ha₁ : ContinuousAt a₁ 0) (ha₀ : ContinuousAt a₀ 0)
    (h0 : X ^ 4 + C (a₃ 0) * X ^ 3 + C (a₂ 0) * X ^ 2 + C (a₁ 0) * X + C (a₀ 0) =
      (X - 1) * (X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀)) :
    ∃ δ > 0, ∀ s : ℝ, |s| < δ →
      ((X ^ 4 + C (a₃ s) * X ^ 3 + C (a₂ s) * X ^ 2 + C (a₁ s) * X +
          C (a₀ s)).HasRootsInUnitDisk ↔ 0 < 1 + a₃ s + a₂ s + a₁ s + a₀ s) := by
  have hexp : (X - 1 : ℝ[X]) * (X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀) =
      X ^ 4 + C (b₂ - 1) * X ^ 3 + C (b₁ - b₂) * X ^ 2 + C (b₀ - b₁) * X + C (-b₀) := by
    simp only [C_sub, C_neg, C_1]; ring
  have hL := coeff_quartic_apply (a₃ 0) (a₂ 0) (a₁ 0) (a₀ 0)
  have hR := coeff_quartic_apply (b₂ - 1) (b₁ - b₂) (b₀ - b₁) (-b₀)
  dsimp only at hL hR; rw [h0.trans hexp] at hL
  have ha₃0 : a₃ 0 = b₂ - 1 := hL.1.symm.trans hR.1
  have ha₂0 : a₂ 0 = b₁ - b₂ := hL.2.1.symm.trans hR.2.1
  have ha₁0 : a₁ 0 = b₀ - b₁ := hL.2.2.1.symm.trans hR.2.2.1
  have ha₀0 : a₀ 0 = -b₀ := hL.2.2.2.symm.trans hR.2.2.2
  obtain ⟨hqp1, hqpm1, hb₀_abs, hb_det⟩ := (hasRootsInUnitDisk_cubic_iff b₂ b₁ b₀).mp hq
  obtain ⟨hb₀_gt, hb₀_lt⟩ := abs_lt.mp hb₀_abs
  obtain ⟨hdet_gt, _⟩ := abs_lt.mp hb_det
  let f₁ : ℝ → ℝ := fun s ↦ 1 - a₃ s + a₂ s - a₁ s + a₀ s
  let f₂ : ℝ → ℝ := fun s ↦ 2 + a₃ s - a₁ s - 2 * a₀ s
  let f₃ : ℝ → ℝ := fun s ↦ 2 - a₃ s + a₁ s - 2 * a₀ s
  let f₄ : ℝ → ℝ := fun s ↦ f₂ s * (3 - a₂ s + 3 * a₀ s) * f₃ s * 2 -
    ((1 + a₃ s + a₂ s + a₁ s + a₀ s) * f₃ s ^ 2 + f₂ s ^ 2 * f₁ s)
  have hf₁0 : 0 < f₁ 0 := by dsimp [f₁]; rw [ha₃0, ha₂0, ha₁0, ha₀0]; linarith
  have hf₂0 : 0 < f₂ 0 := by dsimp [f₂]; rw [ha₃0, ha₁0, ha₀0]; linarith
  have hrouth_cub : (3 - a₂ 0 + 3 * a₀ 0) * f₃ 0 - f₂ 0 * (1 - b₂ + b₁ - b₀) =
      8 * (1 - b₀ ^ 2 + (b₀ * b₂ - b₁)) := by dsimp [f₂, f₃]; rw [ha₃0, ha₂0, ha₁0, ha₀0]; ring
  have hprod_pos : 0 < (3 - a₂ 0 + 3 * a₀ 0) * f₃ 0 := by nlinarith
  have hlin_cub : (1 + b₀) * (3 - a₂ 0 + 3 * a₀ 0) + (1 - b₀) * f₃ 0 =
      4 * (1 - b₀ ^ 2) + 2 * (1 - b₀ ^ 2 + (b₀ * b₂ - b₁)) := by
    dsimp [f₃]; rw [ha₃0, ha₂0, ha₁0, ha₀0]; ring
  have hf₃0 : 0 < f₃ 0 := by
    by_contra hle; push Not at hle
    have hd₂_le : 3 - a₂ 0 + 3 * a₀ 0 ≤ 0 := by nlinarith
    nlinarith
  have hf₄0 : 0 < f₄ 0 := by
    have hid : f₄ 0 = 2 * f₂ 0 * ((3 - a₂ 0 + 3 * a₀ 0) * f₃ 0 - f₂ 0 * (1 - b₂ + b₁ - b₀)) := by
      dsimp [f₄, f₁, f₂, f₃]; rw [ha₃0, ha₂0, ha₁0, ha₀0]; ring
    rw [hid, hrouth_cub]; exact mul_pos (by linarith) (by linarith)
  have hc_f₁ : ContinuousAt f₁ 0 := (((continuousAt_const.sub ha₃).add ha₂).sub ha₁).add ha₀
  have hc_f₂ : ContinuousAt f₂ 0 :=
    ((continuousAt_const.add ha₃).sub ha₁).sub (continuousAt_const.mul ha₀)
  have hc_f₃ : ContinuousAt f₃ 0 :=
    ((continuousAt_const.sub ha₃).add ha₁).sub (continuousAt_const.mul ha₀)
  have hc_f₄ : ContinuousAt f₄ 0 :=
    (((hc_f₂.mul ((continuousAt_const.sub ha₂).add (continuousAt_const.mul ha₀))).mul hc_f₃).mul
      continuousAt_const).sub (((((continuousAt_const.add ha₃).add ha₂).add ha₁).add ha₀ |>.mul
        (hc_f₃.pow 2)).add ((hc_f₂.pow 2).mul hc_f₁))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp <|
    (hc_f₁.eventually (lt_mem_nhds hf₁0)).and ((hc_f₂.eventually (lt_mem_nhds hf₂0)).and
      ((hc_f₃.eventually (lt_mem_nhds hf₃0)).and (hc_f₄.eventually (lt_mem_nhds hf₄0))))
  refine ⟨δ, hδ_pos, fun s hs ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hδ (by simpa [Real.dist_eq] using hs)
  rw [hasRootsInUnitDisk_quartic_iff_cayley]
  exact ⟨fun ⟨hc₄, _⟩ ↦ hc₄, fun hc₄ ↦ ⟨hc₄, h₁, h₂, h₃, sub_pos.mp h₄⟩⟩

end QuarticJury
end PaperLib.Polynomial

/-! ### 3. `4 × 4` Matrix Schur-Stability Criteria (`PaperLib.Matrix`) -/

namespace PaperLib.Matrix
section FinFourSchur

private lemma charpoly_fin_four_add (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.charpoly = X ^ 4 + C (-M.trace) * X ^ 3 + C (M.principalMinorSum 2) * X ^ 2 +
      C (-M.principalMinorSum 3) * X + C M.det := by
  rw [charpoly_fin_four, map_neg, map_neg]; ring

/-- **`4 × 4` matrix Jury–Schur–Cohn criterion from an explicit characteristic polynomial**. -/
theorem isSchurStable_fin_four_iff_of_charpoly {M : Matrix (Fin 4) (Fin 4) ℝ} {a₃ a₂ a₁ a₀ : ℝ}
    (hchar : M.charpoly = X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) :
    M.IsSchurStable ↔ 0 < 1 + a₃ + a₂ + a₁ + a₀ ∧ 0 < 1 - a₃ + a₂ - a₁ + a₀ ∧ |a₀| < 1 ∧
      |a₁ - a₀ * a₃| < 1 - a₀ ^ 2 ∧
      (a₁ - a₀ * a₃) * (a₁ - a₃) < (1 - a₂ + a₀) * (1 - a₀) ^ 2 := by
  rw [isSchurStable_iff_charpoly_hasRootsInUnitDisk, hchar,
    PaperLib.Polynomial.hasRootsInUnitDisk_quartic_iff_jury]

/-- **`4 × 4` matrix Cayley–Hurwitz criterion from an explicit characteristic polynomial**. -/
theorem isSchurStable_fin_four_iff_cayley_of_charpoly {M : Matrix (Fin 4) (Fin 4) ℝ}
    {a₃ a₂ a₁ a₀ : ℝ}
    (hchar : M.charpoly = X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) :
    M.IsSchurStable ↔ 0 < 1 + a₃ + a₂ + a₁ + a₀ ∧ 0 < 1 - a₃ + a₂ - a₁ + a₀ ∧
      0 < 2 + a₃ - a₁ - 2 * a₀ ∧ 0 < 2 - a₃ + a₁ - 2 * a₀ ∧
      (1 + a₃ + a₂ + a₁ + a₀) * (2 - a₃ + a₁ - 2 * a₀) ^ 2 +
        (2 + a₃ - a₁ - 2 * a₀) ^ 2 * (1 - a₃ + a₂ - a₁ + a₀) <
        (2 + a₃ - a₁ - 2 * a₀) * (3 - a₂ + 3 * a₀) * (2 - a₃ + a₁ - 2 * a₀) * 2 := by
  rw [isSchurStable_iff_charpoly_hasRootsInUnitDisk, hchar,
    PaperLib.Polynomial.hasRootsInUnitDisk_quartic_iff_cayley]

/-- **`4 × 4` matrix Jury–Schur–Cohn criterion (invariant form)** in terms of `M.trace`,
`M.principalMinorSum 2`, `M.principalMinorSum 3`, and `M.det`. -/
theorem isSchurStable_fin_four_iff_jury (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.IsSchurStable ↔
      0 < 1 - M.trace + M.principalMinorSum 2 - M.principalMinorSum 3 + M.det ∧
      0 < 1 + M.trace + M.principalMinorSum 2 + M.principalMinorSum 3 + M.det ∧
      |M.det| < 1 ∧ |M.det * M.trace - M.principalMinorSum 3| < 1 - M.det ^ 2 ∧
      (M.det * M.trace - M.principalMinorSum 3) * (M.trace - M.principalMinorSum 3) <
        (1 - M.principalMinorSum 2 + M.det) * (1 - M.det) ^ 2 := by
  rw [isSchurStable_fin_four_iff_of_charpoly (charpoly_fin_four_add M)]
  set t := M.trace; set m₂ := M.principalMinorSum 2
  set m₃ := M.principalMinorSum 3; set d := M.det
  rw [show 1 + -t + m₂ + -m₃ + d = 1 - t + m₂ - m₃ + d by ring,
    show 1 - -t + m₂ - -m₃ + d = 1 + t + m₂ + m₃ + d by ring,
    show |-m₃ - d * -t| = |d * t - m₃| by congr 1; ring,
    show (-m₃ - d * -t) * (-m₃ - -t) = (d * t - m₃) * (t - m₃) by ring]

/-- **`4 × 4` matrix Cayley–Hurwitz Schur-stability criterion (invariant principal-minor form)** in
terms of `M.trace`, `M.principalMinorSum 2`, `M.principalMinorSum 3`, and `M.det`. -/
theorem isSchurStable_fin_four_iff_cayley_minor (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.IsSchurStable ↔
      0 < 1 - M.trace + M.principalMinorSum 2 - M.principalMinorSum 3 + M.det ∧
      0 < 1 + M.trace + M.principalMinorSum 2 + M.principalMinorSum 3 + M.det ∧
      0 < 2 - M.trace + M.principalMinorSum 3 - 2 * M.det ∧
      0 < 2 + M.trace - M.principalMinorSum 3 - 2 * M.det ∧
      (1 - M.trace + M.principalMinorSum 2 - M.principalMinorSum 3 + M.det) *
          (2 + M.trace - M.principalMinorSum 3 - 2 * M.det) ^ 2 +
        (2 - M.trace + M.principalMinorSum 3 - 2 * M.det) ^ 2 *
          (1 + M.trace + M.principalMinorSum 2 + M.principalMinorSum 3 + M.det) <
        (2 - M.trace + M.principalMinorSum 3 - 2 * M.det) *
          (3 - M.principalMinorSum 2 + 3 * M.det) *
          (2 + M.trace - M.principalMinorSum 3 - 2 * M.det) * 2 := by
  rw [isSchurStable_fin_four_iff_cayley_of_charpoly (charpoly_fin_four_add M)]
  set t := M.trace; set m₂ := M.principalMinorSum 2
  set m₃ := M.principalMinorSum 3; set d := M.det
  rw [show 1 + -t + m₂ + -m₃ + d = 1 - t + m₂ - m₃ + d by ring,
    show 1 - -t + m₂ - -m₃ + d = 1 + t + m₂ + m₃ + d by ring,
    show 2 + -t - -m₃ - 2 * d = 2 - t + m₃ - 2 * d by ring,
    show 2 - -t + -m₃ - 2 * d = 2 + t - m₃ - 2 * d by ring]

end FinFourSchur
end PaperLib.Matrix

end

/-! ### Private Non-Vacuity and Minimal-Inequality Sharpness Sanity Checks -/

section SanityChecks

open Matrix Polynomial

example :
    (X ^ 4 + C (-3 / 4 : ℝ) * X ^ 3 + C (3 / 8 : ℝ) * X ^ 2 +
      C (-3 / 16 : ℝ) * X + C (1 / 32 : ℝ)).HasRootsInUnitDisk := by
  rw [PaperLib.Polynomial.hasRootsInUnitDisk_quartic_iff_jury]; norm_num

example :
    ∃ M : Matrix (Fin 4) (Fin 4) ℝ,
      M 0 1 ≠ 0 ∧ M 1 2 ≠ 0 ∧ M 2 3 ≠ 0 ∧ M 3 0 ≠ 0 ∧
      M.IsSchurStable ∧ IsUnit (1 - M) ∧ (1 - M).det ≠ 0 := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / 4 | 0, 1 => 1 / 4 | 1, 1 => 1 / 4 | 1, 2 => 1 / 4
    | 2, 2 => 1 / 4 | 2, 3 => 1 / 4 | 3, 0 => -1 / 4 | 3, 3 => 1 / 4 | _, _ => 0
  have htr : M.trace = 1 := by rw [trace_fin_four]; norm_num [M]
  have hm2 : M.principalMinorSum 2 = 3 / 8 := by rw [principalMinorSum_two_fin_four]; norm_num [M]
  have hm3 : M.principalMinorSum 3 = 1 / 16 := by
    rw [principalMinorSum_three_fin_four]; norm_num [M]
  have hdet : M.det = 1 / 128 := by rw [det_fin_four_quartic_routh_hurwitz]; norm_num [M]
  have hstab : M.IsSchurStable := by
    rw [PaperLib.Matrix.isSchurStable_fin_four_iff_jury, htr, hm2, hm3, hdet]; norm_num
  exact ⟨M, by norm_num [M], by norm_num [M], by norm_num [M], by norm_num [M],
    hstab, hstab.isUnit_one_sub, hstab.det_one_sub_ne_zero⟩

end SanityChecks
