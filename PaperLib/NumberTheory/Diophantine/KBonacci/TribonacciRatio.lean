/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.LinearRecurrence.DominantRoot
public import PaperLib.Analysis.Real.CardanoCubic
public import PaperLib.Analysis.Real.GeomSumRoot
public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem

/-!
# The Tribonacci Constant, Cardano Formula, and Quantitative Binet Asymptotics

This module develops the algebraic, order, Galois-conjugate, reciprocal, and linear-recurrence
theory of the **Tribonacci constant** `PaperLib.Real.tribonacciConstant` ($\rho \approx 1.83929$),
the unique real root of `X ^ 3 - X ^ 2 - X - 1`. Defined via `Real.cardanoRoot` on
`y ^ 3 - (4 / 3) * y - 38 / 27 = 0`, `ρ` satisfies `9 / 5 < 11 / 6 < ρ < 2`,
`ρ⁻¹ ^ 3 + ρ⁻¹ ^ 2 + ρ⁻¹ = 1`, and `ρ = (Real.geomSumRoot 3)⁻¹`. We prove irreducibility of
`PaperLib.Polynomial.tribonacciPoly = X ^ 3 - X ^ 2 - X - 1` over `ℤ` and `ℚ`, deduce irrationality
and minimal polynomials, factor `tribonacciPoly` over `ℂ`, establish the unique simple dominant root
and Pisot properties, and derive quantitative Binet bounds, two-sided growth envelopes, and shifted
ratio limits `u (n - j) / u n → ρ⁻¹ ^ j` for real solutions of
`PaperLib.LinearRecurrence.tribonacciRec`.

## Main declarations

* `PaperLib.Real.tribonacciConstant`, `PaperLib.Real.tribonacciConstant_eq_radical`,
  `PaperLib.Real.pow_three_eq_sq_add_self_add_one_iff`, `PaperLib.Real.tribonacciConstant_cube`,
  `PaperLib.Real.lt_tribonacciConstant_iff`, `PaperLib.Real.tribonacciConstant_lt_iff`: Cardano
  formula, defining cubic identity, global real uniqueness, and order characterizations.
* `PaperLib.Real.nine_fifths_lt_tribonacciConstant`,
  `PaperLib.Real.eleven_sixths_lt_tribonacciConstant`, `PaperLib.Real.tribonacciConstant_lt_two`,
  `PaperLib.Real.inv_cube_add_inv_sq_add_inv_tribonacciConstant`,
  `PaperLib.Real.tribonacciConstant_pow_add_three`,
  `PaperLib.Real.tribonacciConstant_eq_inv_geomSumRoot_three`,
  `PaperLib.Real.inv_tribonacciConstant_eq_geomSumRoot_three`: bounds, recurrences, and
  `Real.geomSumRoot 3`.
* `PaperLib.Polynomial.tribonacciPoly`, `PaperLib.Polynomial.irreducible_tribonacciPoly_rat`,
  `PaperLib.Polynomial.irreducible_tribonacciPoly`, `PaperLib.Real.irrational_tribonacciConstant`,
  `PaperLib.Real.isIntegral_tribonacciConstant`, `PaperLib.Real.minpoly_int_tribonacciConstant`,
  `PaperLib.Real.minpoly_rat_tribonacciConstant`: irreducibility, irrationality, and minimal
  polynomials.
* `PaperLib.Complex.tribonacciConj`, `PaperLib.Complex.norm_tribonacciConj`,
  `PaperLib.Polynomial.tribonacciPoly_map_complex_eq_mul_linear`,
  `PaperLib.Polynomial.isUniqueSimpleDominantRoot_tribonacciPoly`,
  `PaperLib.Polynomial.subdominantNorm_tribonacciPoly`,
  `PaperLib.Real.isPisot_tribonacciConstant`, `PaperLib.Real.isPerron_tribonacciConstant`,
  `PaperLib.Real.not_isSalem_tribonacciConstant`: conjugates, factorization, dominant root, and
  Pisot/Perron/non-Salem properties.
* `PaperLib.LinearRecurrence.tribonacciRec`, `PaperLib.Real.tribonacciCoeff`,
  `PaperLib.Real.tribonacci_eigenmode_eq`,
  `PaperLib.Real.exists_abs_sub_tribonacciCoeff_mul_pow_le`,
  `PaperLib.Real.tendsto_div_tribonacciConstant_pow`,
  `PaperLib.Real.exists_pos_mul_pow_le_tribonacciRec_of_pos`,
  `PaperLib.Real.exists_pos_mul_pow_le_tribonacciRec`,
  `PaperLib.Real.tendsto_tribonacciRec_sub_div`: recurrence, Binet bounds, growth envelopes, and
  ratios.

## References

* W. R. Spickerman, *Binet's Formula for the Tribonacci Sequence*, The Fibonacci Quarterly **20**
  (1982), 118–120, `doi:10.1080/00150517.1982.12430006`.
* M. Feinberg, *Fibonacci-Tribonacci*, The Fibonacci Quarterly **1** (1963), 71–74,
  `doi:10.1080/00150517.1963.12431573`.
* G. P. B. Dresden and Z. Du, *A Simplified Binet Formula for $k$-Generalized Fibonacci Numbers*,
  arXiv:0905.0304 (2009), `doi:10.48550/arxiv.0905.0304`.
* T. Koshy, *Fibonacci and Lucas Numbers with Applications*, Wiley, 2001,
  `doi:10.1002/9781118033067`.
* G. Everest, A. van der Poorten, I. Shparlinski, and T. Ward, *Recurrence Sequences*,
  Mathematical Surveys and Monographs **104**, American Mathematical Society, 2003,
  `doi:10.1090/surv/104`.
* Taboka Prince Chalebgwa, Laszlo Szalay, *Representations with k-generalized Fibonacci
  numbers*, arXiv:2608.23193 (2026) (source licensed under CC0 1.0).
-/

public section

open Filter _root_.Polynomial Topology

/-! ### 1. Definition, uniqueness, bounds, and identities for
`PaperLib.Real.tribonacciConstant` -/

namespace PaperLib.Real

open _root_.Real

/-- The **Tribonacci constant**, the unique real root of `x ^ 3 - x ^ 2 - x - 1 = 0`, defined
via `Real.cardanoRoot` on `y ^ 3 - (4 / 3) * y - 38 / 27 = 0` under `x = y + 1 / 3`. -/
noncomputable def tribonacciConstant : ℝ := 1 / 3 + cardanoRoot (-4 / 3) (-38 / 27)

/-- Definitional expansion of `PaperLib.Real.tribonacciConstant` via `Real.cardanoRoot`. -/
theorem tribonacciConstant_def :
    tribonacciConstant = 1 / 3 + cardanoRoot (-4 / 3) (-38 / 27) := by rfl

private lemma depressedCubicDiscriminant_tribonacci :
    depressedCubicDiscriminant (-4 / 3) (-38 / 27) = -44 := by
  rw [depressedCubicDiscriminant_def]; norm_num

private lemma depressedCubicRadicand_tribonacci :
    depressedCubicRadicand (-4 / 3) (-38 / 27) = 33 / 81 := by
  rw [depressedCubicRadicand_def]; norm_num

/-- Explicit nested-radical Cardano formula for `PaperLib.Real.tribonacciConstant`. -/
theorem tribonacciConstant_eq_radical :
    tribonacciConstant =
      (1 + signedCbrt (19 + 3 * √33) + signedCbrt (19 - 3 * √33)) / 3 := by
  have hsqrt : √(depressedCubicRadicand (-4 / 3) (-38 / 27)) = √33 / 9 := by
    rw [depressedCubicRadicand_tribonacci, sqrt_div (by norm_num : (0 : ℝ) ≤ 33),
      show √(81 : ℝ) = 9 by rw [show (81 : ℝ) = 9 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
  have hcbrt27 : signedCbrt (27 : ℝ) = 3 := by
    rw [show (27 : ℝ) = 3 ^ 3 by norm_num, signedCbrt_cube]
  rw [tribonacciConstant_def, cardanoRoot_def, hsqrt,
    show -(-38 / 27 : ℝ) / 2 + √33 / 9 = (19 + 3 * √33) / 27 by ring,
    show -(-38 / 27 : ℝ) / 2 - √33 / 9 = (19 - 3 * √33) / 27 by ring,
    signedCbrt_div, signedCbrt_div, hcbrt27]
  ring

/-- Global uniqueness characterization: `x ^ 3 = x ^ 2 + x + 1 ↔ x = tribonacciConstant`. -/
theorem pow_three_eq_sq_add_self_add_one_iff {x : ℝ} :
    x ^ 3 = x ^ 2 + x + 1 ↔ x = tribonacciConstant := by
  have hΔ : depressedCubicDiscriminant (-4 / 3) (-38 / 27) < 0 := by
    rw [depressedCubicDiscriminant_tribonacci]; norm_num
  have hshift :
      x ^ 3 = x ^ 2 + x + 1 ↔ depressedCubic (-4 / 3) (-38 / 27) (x - 1 / 3) = 0 := by
    rw [depressedCubic_def]; constructor <;> intro h <;> linarith
  rw [hshift, depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg hΔ,
    tribonacciConstant_def]
  constructor <;> intro h <;> linarith

/-- Existence and uniqueness of a real solution to `x ^ 3 = x ^ 2 + x + 1`. -/
theorem existsUnique_pow_three_eq_sq_add_self_add_one : ∃! x : ℝ, x ^ 3 = x ^ 2 + x + 1 :=
  ⟨tribonacciConstant, pow_three_eq_sq_add_self_add_one_iff.mpr rfl,
    fun _ hx ↦ pow_three_eq_sq_add_self_add_one_iff.mp hx⟩

/-- Defining cubic identity `ρ ^ 3 = ρ ^ 2 + ρ + 1` for
`ρ = PaperLib.Real.tribonacciConstant`. -/
@[simp, grind =]
theorem tribonacciConstant_cube :
    tribonacciConstant ^ 3 = tribonacciConstant ^ 2 + tribonacciConstant + 1 :=
  pow_three_eq_sq_add_self_add_one_iff.mpr rfl

/-- Vanishing cubic form `ρ ^ 3 - ρ ^ 2 - ρ - 1 = 0` for
`ρ = PaperLib.Real.tribonacciConstant`. -/
theorem tribonacciConstant_pow_three_sub_sq_sub_self_sub_one :
    tribonacciConstant ^ 3 - tribonacciConstant ^ 2 - tribonacciConstant - 1 = 0 := by
  linarith [tribonacciConstant_cube]

/-- The Tribonacci constant strictly exceeds `1`. -/
theorem one_lt_tribonacciConstant : 1 < tribonacciConstant := by
  by_contra hle; push Not at hle
  have hcube := tribonacciConstant_cube
  rcases le_or_gt tribonacciConstant 0 with h0 | h0
  · nlinarith [sq_nonneg (tribonacciConstant + 1 / 2)]
  · nlinarith

/-- The Tribonacci constant is strictly positive. -/
theorem tribonacciConstant_pos : 0 < tribonacciConstant :=
  zero_lt_one.trans one_lt_tribonacciConstant

/-- The Tribonacci constant is nonzero. -/
theorem tribonacciConstant_ne_zero : tribonacciConstant ≠ 0 := tribonacciConstant_pos.ne'

private lemma tribonacciPoly_strictMonoOn_Ici_one :
    StrictMonoOn (fun x : ℝ ↦ x ^ 3 - x ^ 2 - x - 1) (Set.Ici 1) := by
  intro a ha b _ hab
  have ha1 : 1 ≤ a := ha
  have hb1 : 1 < b := ha1.trans_lt hab
  have h1 : 0 < b - a := sub_pos.mpr hab
  have h2 : 0 < b * (b - 1) := mul_pos (by linarith) (sub_pos.mpr hb1)
  have h3 : 0 < a * (b - 1) := mul_pos (by linarith) (sub_pos.mpr hb1)
  have hfac : (b ^ 3 - b ^ 2 - b - 1) - (a ^ 3 - a ^ 2 - a - 1) =
      (b - a) * (b * (b - 1) + a * (b - 1) + (a ^ 2 - 1)) := by ring
  have hpos : 0 < (b - a) * (b * (b - 1) + a * (b - 1) + (a ^ 2 - 1)) :=
    mul_pos h1 (by nlinarith)
  dsimp only
  linarith [hfac, h2, h3, hpos]

/-- Sharp rational lower bound `11 / 6 < PaperLib.Real.tribonacciConstant`. -/
theorem eleven_sixths_lt_tribonacciConstant : (11 : ℝ) / 6 < tribonacciConstant := by
  by_contra hle; push Not at hle
  rcases hle.eq_or_lt with heq | hlt
  · have hcube := tribonacciConstant_cube; rw [heq] at hcube; norm_num at hcube
  · have hmono := tribonacciPoly_strictMonoOn_Ici_one
      (Set.mem_Ici.mpr one_lt_tribonacciConstant.le)
      (Set.mem_Ici.mpr (by norm_num : (1 : ℝ) ≤ 11 / 6)) hlt
    dsimp only at hmono; rw [tribonacciConstant_pow_three_sub_sq_sub_self_sub_one] at hmono
    norm_num at hmono

/-- Rational lower bound `9 / 5 < PaperLib.Real.tribonacciConstant` (`1.8 < ρ`). -/
theorem nine_fifths_lt_tribonacciConstant : (9 : ℝ) / 5 < tribonacciConstant :=
  (by norm_num : (9 : ℝ) / 5 < 11 / 6).trans eleven_sixths_lt_tribonacciConstant

/-- Sharp rational upper bound `PaperLib.Real.tribonacciConstant < 2`. -/
theorem tribonacciConstant_lt_two : tribonacciConstant < 2 := by
  by_contra hle; push Not at hle
  rcases hle.eq_or_lt with heq | hlt
  · have hcube := tribonacciConstant_cube; rw [← heq] at hcube; norm_num at hcube
  · have hmono := tribonacciPoly_strictMonoOn_Ici_one
      (Set.mem_Ici.mpr (by norm_num : (1 : ℝ) ≤ 2))
      (Set.mem_Ici.mpr one_lt_tribonacciConstant.le) hlt
    dsimp only at hmono; rw [tribonacciConstant_pow_three_sub_sq_sub_self_sub_one] at hmono
    norm_num at hmono

/-- Reciprocal upper bound `PaperLib.Real.tribonacciConstant⁻¹ < 1`. -/
theorem inv_tribonacciConstant_lt_one : tribonacciConstant⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ one_lt_tribonacciConstant

private lemma tribonacci_quadratic_factor_pos (x : ℝ) :
    0 < x ^ 2 + (tribonacciConstant - 1) * x +
      (tribonacciConstant ^ 2 - tribonacciConstant - 1) := by
  have h11 := eleven_sixths_lt_tribonacciConstant
  rw [show x ^ 2 + (tribonacciConstant - 1) * x +
      (tribonacciConstant ^ 2 - tribonacciConstant - 1) = (x + (tribonacciConstant - 1) / 2) ^ 2 +
        (3 * tribonacciConstant - 5) * (tribonacciConstant + 1) / 4 by ring]
  nlinarith [sq_nonneg (x + (tribonacciConstant - 1) / 2)]

private lemma tribonacci_cubic_sub_factor (x : ℝ) :
    x ^ 3 - x ^ 2 - x - 1 = (x - tribonacciConstant) * (x ^ 2 + (tribonacciConstant - 1) * x +
      (tribonacciConstant ^ 2 - tribonacciConstant - 1)) := by
  linear_combination tribonacciConstant_pow_three_sub_sq_sub_self_sub_one

/-- Order characterization below `PaperLib.Real.tribonacciConstant`:
`x < tribonacciConstant ↔ x ^ 3 < x ^ 2 + x + 1`. -/
theorem lt_tribonacciConstant_iff {x : ℝ} : x < tribonacciConstant ↔ x ^ 3 < x ^ 2 + x + 1 := by
  have hpos := tribonacci_quadratic_factor_pos x; have hfac := tribonacci_cubic_sub_factor x
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · have hneg : x ^ 3 - x ^ 2 - x - 1 < 0 := hfac ▸ mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hpos
    linarith
  · have hneg : (x - tribonacciConstant) * _ < 0 :=
      hfac ▸ (by linarith : x ^ 3 - x ^ 2 - x - 1 < 0)
    by_contra hge; push Not at hge
    exact not_lt_of_ge (mul_nonneg (sub_nonneg.mpr hge) hpos.le) hneg

/-- Order characterization above `PaperLib.Real.tribonacciConstant`:
`tribonacciConstant < x ↔ x ^ 2 + x + 1 < x ^ 3`. -/
theorem tribonacciConstant_lt_iff {x : ℝ} : tribonacciConstant < x ↔ x ^ 2 + x + 1 < x ^ 3 := by
  have hpos := tribonacci_quadratic_factor_pos x; have hfac := tribonacci_cubic_sub_factor x
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · have hgt : 0 < x ^ 3 - x ^ 2 - x - 1 := hfac ▸ mul_pos (sub_pos.mpr hlt) hpos; linarith
  · have hgt : 0 < (x - tribonacciConstant) * _ :=
      hfac ▸ (by linarith : 0 < x ^ 3 - x ^ 2 - x - 1)
    linarith [pos_of_mul_pos_left hgt hpos.le]

/-- Reciprocal difference identity `ρ ^ 2 - ρ - 1 = ρ⁻¹` for
`ρ = PaperLib.Real.tribonacciConstant`. -/
theorem tribonacciConstant_sq_sub_self_sub_one :
    tribonacciConstant ^ 2 - tribonacciConstant - 1 = tribonacciConstant⁻¹ := by
  field_simp [tribonacciConstant_ne_zero]; linarith [tribonacciConstant_cube]

/-- Exact discriminant identity `4 * ρ⁻¹ - (ρ - 1) ^ 2 = (3 * ρ - 5) * (ρ + 1)`. -/
theorem four_mul_inv_tribonacciConstant_sub_sq :
    4 * tribonacciConstant⁻¹ - (tribonacciConstant - 1) ^ 2 =
      (3 * tribonacciConstant - 5) * (tribonacciConstant + 1) := by
  rw [← tribonacciConstant_sq_sub_self_sub_one]; ring

/-- Reciprocal identity `(ρ ^ 3)⁻¹ + (ρ ^ 2)⁻¹ + ρ⁻¹ = 1` for
`ρ = PaperLib.Real.tribonacciConstant`. -/
theorem inv_cube_add_inv_sq_add_inv_tribonacciConstant :
    (tribonacciConstant ^ 3)⁻¹ + (tribonacciConstant ^ 2)⁻¹ + tribonacciConstant⁻¹ = 1 := by
  field_simp [tribonacciConstant_ne_zero]; linarith [tribonacciConstant_cube]

/-- Reciprocal cubic identity `ρ⁻¹ ^ 3 + ρ⁻¹ ^ 2 + ρ⁻¹ = 1` for
`ρ = PaperLib.Real.tribonacciConstant`. -/
theorem inv_tribonacciConstant_pow_add :
    tribonacciConstant⁻¹ ^ 3 + tribonacciConstant⁻¹ ^ 2 + tribonacciConstant⁻¹ = 1 := by
  rw [inv_pow, inv_pow]; exact inv_cube_add_inv_sq_add_inv_tribonacciConstant

/-- Power recurrence `ρ ^ (n + 3) = ρ ^ (n + 2) + ρ ^ (n + 1) + ρ ^ n` for `tribonacciConstant`. -/
theorem tribonacciConstant_pow_add_three (n : ℕ) :
    tribonacciConstant ^ (n + 3) =
      tribonacciConstant ^ (n + 2) + tribonacciConstant ^ (n + 1) + tribonacciConstant ^ n := by
  rw [pow_add, pow_add, pow_add, tribonacciConstant_cube]; ring

/-- Identification of `PaperLib.Real.tribonacciConstant` with `(Real.geomSumRoot 3)⁻¹`. -/
theorem tribonacciConstant_eq_inv_geomSumRoot_three : tribonacciConstant = (geomSumRoot 3)⁻¹ := by
  refine (eq_inv_geomSumRoot_iff (by omega) tribonacciConstant_pos).mpr ?_
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    tribonacciConstant_cube]; ring

/-- Identification of `PaperLib.Real.tribonacciConstant⁻¹` with `Real.geomSumRoot 3`. -/
theorem inv_tribonacciConstant_eq_geomSumRoot_three : tribonacciConstant⁻¹ = geomSumRoot 3 := by
  rw [tribonacciConstant_eq_inv_geomSumRoot_three, inv_inv]

end PaperLib.Real

/-! ### 2. Characteristic cubic, irreducibility, minimal polynomial, conjugates, and Pisot
property -/

namespace PaperLib.Polynomial

/-- The characteristic cubic polynomial `X ^ 3 - X ^ 2 - X - 1` in `ℤ[X]` of the Tribonacci
constant and the homogeneous Tribonacci recurrence. -/
noncomputable def tribonacciPoly : ℤ[X] := X ^ 3 - X ^ 2 - X - 1

/-- Definitional expansion of `PaperLib.Polynomial.tribonacciPoly`. -/
theorem tribonacciPoly_def : tribonacciPoly = X ^ 3 - X ^ 2 - X - 1 := by rfl

/-- `PaperLib.Polynomial.tribonacciPoly` is monic. -/
theorem monic_tribonacciPoly : tribonacciPoly.Monic := by rw [tribonacciPoly_def]; monicity!

/-- `PaperLib.Polynomial.tribonacciPoly` has natural degree `3`. -/
@[simp, grind =]
theorem natDegree_tribonacciPoly : tribonacciPoly.natDegree = 3 := by
  rw [tribonacciPoly_def]; compute_degree!

/-- `PaperLib.Polynomial.tribonacciPoly` is nonzero. -/
theorem tribonacciPoly_ne_zero : tribonacciPoly ≠ 0 := monic_tribonacciPoly.ne_zero

/-- `PaperLib.Real.tribonacciConstant` is a root of `PaperLib.Polynomial.tribonacciPoly`. -/
theorem aeval_tribonacciConstant_tribonacciPoly :
    aeval Real.tribonacciConstant tribonacciPoly = 0 := by
  rw [tribonacciPoly_def]; simp only [map_sub, map_pow, aeval_X, map_one]
  exact Real.tribonacciConstant_pow_three_sub_sq_sub_self_sub_one

end PaperLib.Polynomial

namespace PaperLib.Real

/-- The Tribonacci constant is irrational. -/
theorem irrational_tribonacciConstant : Irrational tribonacciConstant := by
  intro ⟨q, hq⟩
  have hq_rat : q ^ 3 = q ^ 2 + q + 1 := by
    exact_mod_cast (hq ▸ tribonacciConstant_cube : (q : ℝ) ^ 3 = (q : ℝ) ^ 2 + (q : ℝ) + 1)
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hZ :
      q.num ^ 3 = q.num ^ 2 * (q.den : ℤ) + q.num * (q.den : ℤ) ^ 2 + (q.den : ℤ) ^ 3 := by
    exact_mod_cast (by
      have hdiv := Rat.num_div_den q
      rw [← hdiv] at hq_rat; field_simp [hden0] at hq_rat; linarith :
      (q.num : ℚ) ^ 3 =
        (q.num : ℚ) ^ 2 * (q.den : ℚ) + (q.num : ℚ) * (q.den : ℚ) ^ 2 + (q.den : ℚ) ^ 3)
  have hdvd_nat : q.den ∣ q.num.natAbs ^ 3 := by
    have hdvd_int : (q.den : ℤ) ∣ q.num ^ 3 :=
      ⟨q.num ^ 2 + q.num * (q.den : ℤ) + (q.den : ℤ) ^ 2, by linarith⟩
    simpa only [Int.natAbs_natCast, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvd_int
  have hden1 : q.den = 1 := Nat.eq_one_of_dvd_one ((q.reduced.symm.pow_right 3).dvd_of_dvd_mul_left
    (by simpa only [mul_one] using hdvd_nat))
  have hq_int : (q.num : ℝ) = tribonacciConstant := by
    have hdiv := Rat.num_div_den q
    rw [hden1, Nat.cast_one, div_one] at hdiv; rw [← hq]; exact_mod_cast hdiv
  have h1 : (1 : ℤ) < q.num := by exact_mod_cast (hq_int ▸ one_lt_tribonacciConstant)
  have h2 : q.num < (2 : ℤ) := by exact_mod_cast (hq_int ▸ tribonacciConstant_lt_two)
  omega

/-- The Tribonacci constant is an algebraic integer
(`IsIntegral ℤ PaperLib.Real.tribonacciConstant`). -/
theorem isIntegral_tribonacciConstant : IsIntegral ℤ tribonacciConstant :=
  ⟨Polynomial.tribonacciPoly, Polynomial.monic_tribonacciPoly,
    Polynomial.aeval_tribonacciConstant_tribonacciPoly⟩

end PaperLib.Real

namespace PaperLib.Polynomial

private lemma exists_rat_root_of_natDegree_eq_one {f : ℚ[X]} (hf : f.natDegree = 1) :
    ∃ q : ℚ, f.eval q = 0 := by
  have hne : f ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hf; omega
  have hle : f.degree ≤ 1 := by rw [degree_eq_natDegree hne, hf]; rfl
  have hc1 : f.coeff 1 ≠ 0 := hf ▸ leadingCoeff_ne_zero.mpr hne
  refine ⟨-f.coeff 0 / f.coeff 1, ?_⟩
  rw [congrArg (eval (-f.coeff 0 / f.coeff 1)) (eq_X_add_C_of_degree_le_one hle)]
  simp only [eval_add, eval_mul, eval_C, eval_X]; field_simp [hc1]; ring

private lemma isUnit_of_natDegree_eq_zero {f : ℚ[X]} (hf0 : f ≠ 0) (hf : f.natDegree = 0) :
    IsUnit f := by
  rw [eq_C_of_natDegree_eq_zero hf]
  exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (hf ▸ leadingCoeff_ne_zero.mpr hf0))

/-- The rational cubic `X ^ 3 - X ^ 2 - X - 1` is irreducible over `ℚ`. -/
theorem irreducible_tribonacciPoly_rat :
    Irreducible (tribonacciPoly.map (Int.castRingHom ℚ)) := by
  set P : ℚ[X] := tribonacciPoly.map (Int.castRingHom ℚ)
  have hP_monic : P.Monic := monic_tribonacciPoly.map (Int.castRingHom ℚ)
  have hP_deg : P.natDegree = 3 := by
    rw [monic_tribonacciPoly.natDegree_map (Int.castRingHom ℚ), natDegree_tribonacciPoly]
  have hno_root : ∀ q : ℚ, P.eval q ≠ 0 := fun q hq ↦ by
    have hq_eq : q ^ 3 - q ^ 2 - q - 1 = 0 := by
      have : (tribonacciPoly.map (Int.castRingHom ℚ)).eval q = 0 := hq
      rw [tribonacciPoly_def] at this
      simpa only [_root_.Polynomial.map_sub, _root_.Polynomial.map_pow, _root_.Polynomial.map_X,
        _root_.Polynomial.map_one, eval_sub, eval_pow, eval_X, eval_one] using this
    exact Real.irrational_tribonacciConstant ⟨q, Real.pow_three_eq_sq_add_self_add_one_iff.mp
      (by exact_mod_cast (by linarith : q ^ 3 = q ^ 2 + q + 1))⟩
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hP_monic.ne_zero)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hP_monic.ne_zero)
  have hsum : a.natDegree + b.natDegree = 3 := by rw [← natDegree_mul ha0 hb0, ← hab, hP_deg]
  by_cases ha : a.natDegree = 0
  · exact Or.inl (isUnit_of_natDegree_eq_zero ha0 ha)
  · by_cases hb : b.natDegree = 0
    · exact Or.inr (isUnit_of_natDegree_eq_zero hb0 hb)
    · rcases (by omega : a.natDegree = 1 ∨ b.natDegree = 1) with ha1 | hb1
      · obtain ⟨q, hq⟩ := exists_rat_root_of_natDegree_eq_one ha1
        exact (hno_root q (by rw [hab, eval_mul, hq, zero_mul])).elim
      · obtain ⟨q, hq⟩ := exists_rat_root_of_natDegree_eq_one hb1
        exact (hno_root q (by rw [hab, eval_mul, hq, mul_zero])).elim

/-- The integer cubic `X ^ 3 - X ^ 2 - X - 1` is irreducible over `ℤ`. -/
theorem irreducible_tribonacciPoly : Irreducible tribonacciPoly :=
  monic_tribonacciPoly.irreducible_iff_irreducible_map_fraction_map.mpr
    irreducible_tribonacciPoly_rat

end PaperLib.Polynomial

namespace PaperLib.Real

/-- The minimal polynomial of `PaperLib.Real.tribonacciConstant` over `ℤ` is
`PaperLib.Polynomial.tribonacciPoly`. -/
@[simp, grind =]
theorem minpoly_int_tribonacciConstant :
    minpoly ℤ tribonacciConstant = Polynomial.tribonacciPoly :=
  minpoly_int_eq_of_irreducible_rat Polynomial.monic_tribonacciPoly
    Polynomial.irreducible_tribonacciPoly_rat Polynomial.aeval_tribonacciConstant_tribonacciPoly

/-- The minimal polynomial of `PaperLib.Real.tribonacciConstant` over `ℚ` is
`PaperLib.Polynomial.tribonacciPoly.map (Int.castRingHom ℚ)`. -/
@[simp, grind =]
theorem minpoly_rat_tribonacciConstant :
    minpoly ℚ tribonacciConstant = Polynomial.tribonacciPoly.map (Int.castRingHom ℚ) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ isIntegral_tribonacciConstant,
    minpoly_int_tribonacciConstant]; rfl

end PaperLib.Real

namespace PaperLib.Complex

open _root_.Complex

/-- The upper-half-plane complex conjugate root of `X ^ 3 - X ^ 2 - X - 1`, equal to
`-(ρ - 1) / 2 + (√((3 * ρ - 5) * (ρ + 1)) / 2) * I` where
`ρ = PaperLib.Real.tribonacciConstant`. -/
noncomputable def tribonacciConj : ℂ :=
  ((-(Real.tribonacciConstant - 1) / 2 : ℝ) : ℂ) +
    ((√((3 * Real.tribonacciConstant - 5) * (Real.tribonacciConstant + 1)) / 2 : ℝ) : ℂ) * I

/-- Definitional expansion of `PaperLib.Complex.tribonacciConj`. -/
theorem tribonacciConj_def :
    tribonacciConj =
      ((-(Real.tribonacciConstant - 1) / 2 : ℝ) : ℂ) +
        ((√((3 * Real.tribonacciConstant - 5) * (Real.tribonacciConstant + 1)) / 2 : ℝ) : ℂ) *
          I := by rfl

/-- Real part of `PaperLib.Complex.tribonacciConj`. -/
@[simp, grind =]
theorem tribonacciConj_re : tribonacciConj.re = -(Real.tribonacciConstant - 1) / 2 := by
  simp [tribonacciConj_def]

/-- Imaginary part of `PaperLib.Complex.tribonacciConj`. -/
@[simp, grind =]
theorem tribonacciConj_im :
    tribonacciConj.im =
      √((3 * Real.tribonacciConstant - 5) * (Real.tribonacciConstant + 1)) / 2 := by
  simp [tribonacciConj_def]

/-- Reciprocal form of `tribonacciConj.im`, equal to `√(4 * ρ⁻¹ - (ρ - 1) ^ 2) / 2`. -/
theorem tribonacciConj_im_eq :
    tribonacciConj.im =
      √(4 * Real.tribonacciConstant⁻¹ - (Real.tribonacciConstant - 1) ^ 2) / 2 := by
  rw [tribonacciConj_im, Real.four_mul_inv_tribonacciConstant_sub_sq]

/-- The imaginary part of `PaperLib.Complex.tribonacciConj` is strictly positive. -/
theorem tribonacciConj_im_pos : 0 < tribonacciConj.im := by
  rw [tribonacciConj_im]; have h11 := Real.eleven_sixths_lt_tribonacciConstant
  exact div_pos (_root_.Real.sqrt_pos.mpr (by nlinarith)) two_pos

/-- `PaperLib.Complex.tribonacciConj` is not real. -/
theorem tribonacciConj_ne_ofReal (x : ℝ) : tribonacciConj ≠ (x : ℂ) := fun h ↦
  tribonacciConj_im_pos.ne' (by simpa using congrArg _root_.Complex.im h)

/-- `PaperLib.Complex.tribonacciConj` is distinct from its complex conjugate. -/
theorem tribonacciConj_ne_conj : tribonacciConj ≠ starRingEnd ℂ tribonacciConj := fun h ↦ by
  have him := congrArg _root_.Complex.im h; simp only [conj_im] at him
  linarith [tribonacciConj_im_pos]

/-- Conjugate sum `tribonacciConj + conj tribonacciConj = -(tribonacciConstant - 1)`. -/
theorem tribonacciConj_add_conj :
    tribonacciConj + starRingEnd ℂ tribonacciConj = -((Real.tribonacciConstant - 1 : ℝ) : ℂ) := by
  apply _root_.Complex.ext <;> simp [tribonacciConj_re, tribonacciConj_im]

/-- Squared modulus of `PaperLib.Complex.tribonacciConj` equals
`PaperLib.Real.tribonacciConstant⁻¹`. -/
theorem normSq_tribonacciConj :
    _root_.Complex.normSq tribonacciConj = Real.tribonacciConstant⁻¹ := by
  rw [_root_.Complex.normSq_apply, tribonacciConj_re, tribonacciConj_im]
  have h11 := Real.eleven_sixths_lt_tribonacciConstant
  have hsq : √((3 * Real.tribonacciConstant - 5) * (Real.tribonacciConstant + 1)) ^ 2 =
      (3 * Real.tribonacciConstant - 5) * (Real.tribonacciConstant + 1) :=
    _root_.Real.sq_sqrt (by nlinarith)
  rw [show -(Real.tribonacciConstant - 1) / 2 * (-(Real.tribonacciConstant - 1) / 2) +
      √((3 * Real.tribonacciConstant - 5) * (Real.tribonacciConstant + 1)) / 2 *
        (√((3 * Real.tribonacciConstant - 5) * (Real.tribonacciConstant + 1)) / 2) =
      ((Real.tribonacciConstant - 1) ^ 2 +
        √((3 * Real.tribonacciConstant - 5) * (Real.tribonacciConstant + 1)) ^ 2) / 4 by ring,
    hsq, ← Real.tribonacciConstant_sq_sub_self_sub_one]
  ring

/-- Conjugate product `tribonacciConj * conj tribonacciConj = tribonacciConstant⁻¹`. -/
theorem tribonacciConj_mul_conj :
    tribonacciConj * starRingEnd ℂ tribonacciConj = ((Real.tribonacciConstant⁻¹ : ℝ) : ℂ) := by
  rw [_root_.Complex.mul_conj, normSq_tribonacciConj]

/-- Modulus of `PaperLib.Complex.tribonacciConj`:
`‖tribonacciConj‖ = 1 / √PaperLib.Real.tribonacciConstant`. -/
@[simp, grind =]
theorem norm_tribonacciConj : ‖tribonacciConj‖ = 1 / √Real.tribonacciConstant := by
  have hpos : 0 < √Real.tribonacciConstant := _root_.Real.sqrt_pos.mpr Real.tribonacciConstant_pos
  have hsq : ‖tribonacciConj‖ ^ 2 = (1 / √Real.tribonacciConstant) ^ 2 := by
    rw [← _root_.Complex.normSq_eq_norm_sq, normSq_tribonacciConj, div_pow, one_pow,
      _root_.Real.sq_sqrt Real.tribonacciConstant_pos.le, one_div]
  nlinarith [norm_nonneg tribonacciConj, div_nonneg zero_le_one hpos.le]

/-- Both non-real conjugates of `PaperLib.Real.tribonacciConstant` lie strictly inside the open
unit disk. -/
theorem norm_tribonacciConj_lt_one : ‖tribonacciConj‖ < 1 := by
  rw [norm_tribonacciConj, div_lt_one (_root_.Real.sqrt_pos.mpr Real.tribonacciConstant_pos),
    ← _root_.Real.sqrt_one]
  exact _root_.Real.sqrt_lt_sqrt zero_le_one Real.one_lt_tribonacciConstant

/-- Quadratic relation `tribonacciConj ^ 2 + (ρ - 1) * tribonacciConj + ρ⁻¹ = 0`. -/
theorem tribonacciConj_sq_add :
    tribonacciConj ^ 2 + ((Real.tribonacciConstant - 1 : ℝ) : ℂ) * tribonacciConj +
      ((Real.tribonacciConstant⁻¹ : ℝ) : ℂ) = 0 := by
  linear_combination tribonacciConj * tribonacciConj_add_conj - tribonacciConj_mul_conj

end PaperLib.Complex

namespace PaperLib.Polynomial

/-- Factorization of `X ^ 3 - X ^ 2 - X - 1` over `ℂ` into `(X - ρ)` and
`X ^ 2 + (ρ - 1) * X + ρ⁻¹`. -/
theorem tribonacciPoly_map_complex_eq_mul_quadratic :
    tribonacciPoly.map (Int.castRingHom ℂ) =
      (X - C (Real.tribonacciConstant : ℂ)) *
        (X ^ 2 + C (Real.tribonacciConstant - 1 : ℂ) * X + C (Real.tribonacciConstant⁻¹ : ℂ)) := by
  rw [tribonacciPoly_def]
  simp only [_root_.Polynomial.map_sub, _root_.Polynomial.map_pow, _root_.Polynomial.map_X,
    _root_.Polynomial.map_one]
  have hC1 : C (Real.tribonacciConstant : ℂ) * C (Real.tribonacciConstant - 1 : ℂ) -
      C (Real.tribonacciConstant⁻¹ : ℂ) = 1 := by
    rw [← map_mul, ← map_sub, show (Real.tribonacciConstant : ℂ) *
        (Real.tribonacciConstant - 1 : ℂ) - (Real.tribonacciConstant⁻¹ : ℂ) = 1 from by
      exact_mod_cast (by linarith [Real.tribonacciConstant_sq_sub_self_sub_one] :
        Real.tribonacciConstant * (Real.tribonacciConstant - 1) - Real.tribonacciConstant⁻¹ = 1),
      map_one]
  have hC2 : C (Real.tribonacciConstant : ℂ) * C (Real.tribonacciConstant⁻¹ : ℂ) = 1 := by
    rw [← map_mul, show (Real.tribonacciConstant : ℂ) * (Real.tribonacciConstant⁻¹ : ℂ) = 1 from by
      exact_mod_cast mul_inv_cancel₀ Real.tribonacciConstant_ne_zero, map_one]
  have hC3 : C (Real.tribonacciConstant - 1 : ℂ) - C (Real.tribonacciConstant : ℂ) = -1 := by
    rw [← map_sub, show (Real.tribonacciConstant - 1 : ℂ) - (Real.tribonacciConstant : ℂ) = -1
      by ring, map_neg, map_one]
  linear_combination -(X ^ 2 * hC3) + X * hC1 + hC2

/-- Complete linear factorization of `X ^ 3 - X ^ 2 - X - 1` over `ℂ`. -/
theorem tribonacciPoly_map_complex_eq_mul_linear :
    tribonacciPoly.map (Int.castRingHom ℂ) =
      (X - C (Real.tribonacciConstant : ℂ)) * (X - C Complex.tribonacciConj) *
        (X - C (starRingEnd ℂ Complex.tribonacciConj)) := by
  rw [tribonacciPoly_map_complex_eq_mul_quadratic, mul_assoc]
  congr 1
  have hsum : C Complex.tribonacciConj + C (starRingEnd ℂ Complex.tribonacciConj) =
      -C (Real.tribonacciConstant - 1 : ℂ) := by
    rw [← map_add, Complex.tribonacciConj_add_conj, map_neg]; congr 2; push_cast; rfl
  have hprod : C Complex.tribonacciConj * C (starRingEnd ℂ Complex.tribonacciConj) =
      C (Real.tribonacciConstant⁻¹ : ℂ) := by
    rw [← map_mul, Complex.tribonacciConj_mul_conj, _root_.Complex.ofReal_inv]
  linear_combination X * hsum - hprod

/-- Exact complex root set of `PaperLib.Polynomial.tribonacciPoly.map (Int.castRingHom ℂ)`. -/
theorem rootSet_tribonacciPoly_complex :
    (tribonacciPoly.map (Int.castRingHom ℂ)).rootSet ℂ =
      {(Real.tribonacciConstant : ℂ), Complex.tribonacciConj,
        starRingEnd ℂ Complex.tribonacciConj} := by
  have hne : tribonacciPoly.map (Int.castRingHom ℂ) ≠ 0 :=
    (monic_tribonacciPoly.map (Int.castRingHom ℂ)).ne_zero
  ext w; rw [mem_rootSet_of_ne hne, aeval_def, eval₂_eq_eval_map]
  change ((tribonacciPoly.map (Int.castRingHom ℂ)).map (RingHom.id ℂ)).eval w = 0 ↔ _
  rw [_root_.Polynomial.map_id, tribonacciPoly_map_complex_eq_mul_linear]
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero, Set.mem_insert_iff,
    Set.mem_singleton_iff]; tauto

/-- `PaperLib.Real.tribonacciConstant` is the unique simple dominant complex root of
`tribonacciPoly`. -/
theorem isUniqueSimpleDominantRoot_tribonacciPoly :
    (tribonacciPoly.map (Int.castRingHom ℂ)).IsUniqueSimpleDominantRoot
      (Real.tribonacciConstant : ℂ) := by
  rw [tribonacciPoly_map_complex_eq_mul_linear, mul_assoc]
  have hQ : (X - C Complex.tribonacciConj) * (X - C (starRingEnd ℂ Complex.tribonacciConj)) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  refine isUniqueSimpleDominantRoot_X_sub_C_mul hQ fun w hw ↦ ?_
  have hw_eval : ((X - C Complex.tribonacciConj) *
      (X - C (starRingEnd ℂ Complex.tribonacciConj))).eval w = 0 := by
    have h := (mem_rootSet_of_ne hQ).mp hw
    rw [aeval_def, eval₂_eq_eval_map] at h
    change (((X - C Complex.tribonacciConj) *
      (X - C (starRingEnd ℂ Complex.tribonacciConj))).map (RingHom.id ℂ)).eval w = 0 at h
    simpa [_root_.Polynomial.map_id] using h
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hw_eval
  rw [show ‖(Real.tribonacciConstant : ℂ)‖ = Real.tribonacciConstant by
    rw [_root_.Complex.norm_real, _root_.Real.norm_eq_abs, abs_of_pos Real.tribonacciConstant_pos]]
  rcases hw_eval with rfl | rfl
  · exact Complex.norm_tribonacciConj_lt_one.trans Real.one_lt_tribonacciConstant
  · rw [_root_.Complex.norm_conj]
    exact Complex.norm_tribonacciConj_lt_one.trans Real.one_lt_tribonacciConstant

/-- `PaperLib.Real.tribonacciConstant` is the unique simple dominant real root of
`tribonacciPoly`. -/
theorem hasUniqueSimpleDominantRealRoot_tribonacciPoly :
    (tribonacciPoly.map (Int.castRingHom ℚ)).HasUniqueSimpleDominantRealRoot
      Real.tribonacciConstant := by
  rw [hasUniqueSimpleDominantRealRoot_iff, _root_.Polynomial.map_map,
    show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _]
  exact isUniqueSimpleDominantRoot_tribonacciPoly

/-- The subdominant root norm of `X ^ 3 - X ^ 2 - X - 1` at
`PaperLib.Real.tribonacciConstant` is `1 / √PaperLib.Real.tribonacciConstant`. -/
theorem subdominantNorm_tribonacciPoly :
    (tribonacciPoly.map (Int.castRingHom ℂ)).subdominantNorm (Real.tribonacciConstant : ℂ) =
      1 / √Real.tribonacciConstant := by
  apply le_antisymm
  · rw [subdominantNorm_le_iff (by positivity)]; intro w hw hne
    rw [rootSet_tribonacciPoly_complex, Set.mem_insert_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact Complex.norm_tribonacciConj.le
    · rw [_root_.Complex.norm_conj]; exact Complex.norm_tribonacciConj.le
  · rw [← Complex.norm_tribonacciConj]
    refine norm_le_subdominantNorm ?_ (Complex.tribonacciConj_ne_ofReal Real.tribonacciConstant)
    rw [rootSet_tribonacciPoly_complex]; simp

end PaperLib.Polynomial

namespace PaperLib.Real

/-- The Tribonacci constant is a cubic Pisot number
(`TauCeti.IsPisot PaperLib.Real.tribonacciConstant`). -/
theorem isPisot_tribonacciConstant : TauCeti.IsPisot tribonacciConstant := by
  rw [TauCeti.isPisot_iff_rootSet_minpoly_rat]
  refine ⟨one_lt_tribonacciConstant, isIntegral_tribonacciConstant, fun γ hγ hne ↦ ?_⟩
  have hmem : γ ∈ (Polynomial.tribonacciPoly.map (Int.castRingHom ℂ)).rootSet ℂ := by
    rw [minpoly_rat_tribonacciConstant,
      mem_rootSet_of_ne (Polynomial.monic_tribonacciPoly.map (Int.castRingHom ℚ)).ne_zero,
      aeval_def, eval₂_eq_eval_map, _root_.Polynomial.map_map,
      show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ
        from RingHom.ext_int _ _] at hγ
    rw [mem_rootSet_of_ne (Polynomial.monic_tribonacciPoly.map (Int.castRingHom ℂ)).ne_zero,
      aeval_def, eval₂_eq_eval_map]
    change ((Polynomial.tribonacciPoly.map (Int.castRingHom ℂ)).map (RingHom.id ℂ)).eval γ = 0
    rwa [_root_.Polynomial.map_id]
  rw [Polynomial.rootSet_tribonacciPoly_complex, Set.mem_insert_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact (hne rfl).elim
  · exact Complex.norm_tribonacciConj_lt_one
  · rw [_root_.Complex.norm_conj]; exact Complex.norm_tribonacciConj_lt_one

/-- The Tribonacci constant is a Perron number. -/
theorem isPerron_tribonacciConstant : tribonacciConstant.IsPerron :=
  isPisot_tribonacciConstant.isPerron

/-- The Tribonacci constant is not a Salem number. -/
theorem not_isSalem_tribonacciConstant : ¬ tribonacciConstant.IsSalem :=
  isPisot_tribonacciConstant.not_isSalem

end PaperLib.Real

/-! ### 3. The homogeneous Tribonacci linear recurrence and Binet asymptotics -/

namespace PaperLib.LinearRecurrence

open _root_.LinearRecurrence

/-- The order-`3` homogeneous **Tribonacci linear recurrence**
`u (n + 3) = u (n + 2) + u (n + 1) + u n` over a commutative semiring `α`. -/
@[expose] def tribonacciRec (α : Type*) [CommSemiring α] : _root_.LinearRecurrence α where
  order := 3
  coeffs := ![1, 1, 1]

/-- Definitional expansion of `PaperLib.LinearRecurrence.tribonacciRec`. -/
theorem tribonacciRec_def (α : Type*) [CommSemiring α] : tribonacciRec α = ⟨3, ![1, 1, 1]⟩ := rfl

/-- The order of `PaperLib.LinearRecurrence.tribonacciRec α` is `3`. -/
@[simp, grind =]
theorem tribonacciRec_order (α : Type*) [CommSemiring α] : (tribonacciRec α).order = 3 := rfl

/-- The coefficient vector of `PaperLib.LinearRecurrence.tribonacciRec α` is `![1, 1, 1]`. -/
@[simp, grind =]
theorem tribonacciRec_coeffs (α : Type*) [CommSemiring α] :
    (tribonacciRec α).coeffs = ![1, 1, 1] := rfl

/-- Characterization of `tribonacciRec α` solutions: `u (n + 3) = u (n + 2) + u (n + 1) + u n`. -/
theorem isSolution_tribonacciRec_iff {α : Type*} [CommSemiring α] (u : ℕ → α) :
    (tribonacciRec α).IsSolution u ↔ ∀ n : ℕ, u (n + 3) = u (n + 2) + u (n + 1) + u n := by
  refine forall_congr' fun n ↦ ?_
  change u (n + 3) = ∑ i : Fin 3, ![1, 1, 1] i * u (n + i) ↔ u (n + 3) = u (n + 2) + u (n + 1) + u n
  rw [Fin.sum_univ_three]; simp [add_assoc, add_comm]

/-- Characteristic polynomial of `tribonacciRec α`: `X ^ 3 - X ^ 2 - X - 1`. -/
theorem charPoly_tribonacciRec (α : Type*) [CommRing α] :
    (tribonacciRec α).charPoly = X ^ 3 - X ^ 2 - X - 1 := by
  rw [charPoly, tribonacciRec, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, ← C_mul_X_pow_eq_monomial, map_one, one_mul, pow_zero,
    pow_one]; ring

/-- Over `ℤ`, `(tribonacciRec ℤ).charPoly = PaperLib.Polynomial.tribonacciPoly`. -/
theorem charPoly_tribonacciRec_int : (tribonacciRec ℤ).charPoly = Polynomial.tribonacciPoly := by
  rw [charPoly_tribonacciRec, Polynomial.tribonacciPoly_def]

/-- Positive witness: `n ↦ PaperLib.Real.tribonacciConstant ^ n` solves `tribonacciRec ℝ`. -/
theorem geom_tribonacciConstant_isSol_tribonacciRec :
    (tribonacciRec ℝ).IsSolution (Real.tribonacciConstant ^ ·) :=
  (isSolution_tribonacciRec_iff _).mpr Real.tribonacciConstant_pow_add_three

/-- Negative witness: `n ↦ Real.goldenRatio ^ n` does not solve `tribonacciRec ℝ`. -/
theorem not_geom_goldenRatio_isSol_tribonacciRec :
    ¬ (tribonacciRec ℝ).IsSolution (_root_.Real.goldenRatio ^ ·) := by
  rw [isSolution_tribonacciRec_iff]; intro h
  have h0 := h 0; simp only [zero_add, pow_zero, pow_one] at h0
  nlinarith [_root_.Real.goldenRatio_sq, _root_.Real.one_lt_goldenRatio]

end PaperLib.LinearRecurrence

namespace PaperLib.Real

/-- Explicit Tribonacci leading coefficient `(u 2 + (ρ - 1) * u 1 + (ρ ^ 2 - ρ - 1) * u 0) /
(3 * ρ ^ 2 - 2 * ρ - 1)` for a real sequence `u : ℕ → ℝ`. -/
@[expose] noncomputable def tribonacciCoeff (u : ℕ → ℝ) : ℝ :=
  (u 2 + (tribonacciConstant - 1) * u 1 + (tribonacciConstant ^ 2 - tribonacciConstant - 1) * u 0) /
    (3 * tribonacciConstant ^ 2 - 2 * tribonacciConstant - 1)

/-- Definitional expansion of `PaperLib.Real.tribonacciCoeff`. -/
theorem tribonacciCoeff_def (u : ℕ → ℝ) :
    tribonacciCoeff u =
      (u 2 + (tribonacciConstant - 1) * u 1 +
        (tribonacciConstant ^ 2 - tribonacciConstant - 1) * u 0) /
          (3 * tribonacciConstant ^ 2 - 2 * tribonacciConstant - 1) := rfl

private lemma tribonacci_deriv_pos :
    0 < 3 * tribonacciConstant ^ 2 - 2 * tribonacciConstant - 1 := by
  rw [show 3 * tribonacciConstant ^ 2 - 2 * tribonacciConstant - 1 =
    (3 * tribonacciConstant + 1) * (tribonacciConstant - 1) by ring]
  nlinarith [one_lt_tribonacciConstant]

/-- For the geometric eigenmode `n ↦ tribonacciConstant ^ n`, `tribonacciCoeff` equals `1`. -/
@[simp, grind =]
theorem tribonacciCoeff_pow : tribonacciCoeff (tribonacciConstant ^ ·) = 1 := by
  rw [tribonacciCoeff_def, div_eq_one_iff_eq tribonacci_deriv_pos.ne']; ring

/-- Positivity of `PaperLib.Real.tribonacciCoeff u` under nonnegative initial values not all
zero. -/
theorem tribonacciCoeff_pos {u : ℕ → ℝ} (h0 : 0 ≤ u 0) (h1 : 0 ≤ u 1) (h2 : 0 ≤ u 2)
    (hsum : 0 < u 0 + u 1 + u 2) : 0 < tribonacciCoeff u := by
  rw [tribonacciCoeff_def]
  refine div_pos ?_ tribonacci_deriv_pos
  have hc1 : 0 < tribonacciConstant - 1 := sub_pos.mpr one_lt_tribonacciConstant
  have hc0 : 0 < tribonacciConstant ^ 2 - tribonacciConstant - 1 := by
    rw [tribonacciConstant_sq_sub_self_sub_one]; exact inv_pos.mpr tribonacciConstant_pos
  rcases h0.eq_or_lt with h0' | h0'
  · rcases h1.eq_or_lt with h1' | h1'
    · have h2' : 0 < u 2 := by linarith
      nlinarith [h2']
    · nlinarith
  · nlinarith

/-- Positivity of `PaperLib.Real.tribonacciCoeff u` when the first three terms are strictly
positive. -/
theorem tribonacciCoeff_pos_of_pos {u : ℕ → ℝ} (h0 : 0 < u 0) (h1 : 0 < u 1) (h2 : 0 < u 2) :
    0 < tribonacciCoeff u := tribonacciCoeff_pos h0.le h1.le h2.le (by linarith)

/-- Exact eigenmode scaling identity for `u (n + 3) = u (n + 2) + u (n + 1) + u n`. -/
theorem tribonacci_eigenmode_eq {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, u (n + 3) = u (n + 2) + u (n + 1) + u n) (n : ℕ) :
    u (n + 2) + (tribonacciConstant - 1) * u (n + 1) +
        (tribonacciConstant ^ 2 - tribonacciConstant - 1) * u n =
      tribonacciCoeff u * (3 * tribonacciConstant ^ 2 - 2 * tribonacciConstant - 1) *
        tribonacciConstant ^ n := by
  induction n with
  | zero => rw [tribonacciCoeff_def, pow_zero, mul_one, div_mul_cancel₀ _ tribonacci_deriv_pos.ne']
  | succ k ih =>
    have hstep : u (k + 3) = u (k + 2) + u (k + 1) + u k := hu k
    calc u (k + 1 + 2) + (tribonacciConstant - 1) * u (k + 1 + 1) +
          (tribonacciConstant ^ 2 - tribonacciConstant - 1) * u (k + 1)
        = (u (k + 2) + u (k + 1) + u k) + (tribonacciConstant - 1) * u (k + 2) +
            (tribonacciConstant ^ 2 - tribonacciConstant - 1) * u (k + 1) := by
          rw [show k + 1 + 2 = k + 3 from rfl, show k + 1 + 1 = k + 2 from rfl, hstep]
      _ = tribonacciConstant * (u (k + 2) + (tribonacciConstant - 1) * u (k + 1) +
            (tribonacciConstant ^ 2 - tribonacciConstant - 1) * u k) := by
          linear_combination -u k * tribonacciConstant_cube
      _ = tribonacciCoeff u * (3 * tribonacciConstant ^ 2 - 2 * tribonacciConstant - 1) *
            tribonacciConstant ^ (k + 1) := by rw [ih, pow_succ]; ring

private lemma tribonacci_remainder_order_two {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, u (n + 3) = u (n + 2) + u (n + 1) + u n) (n : ℕ) :
    (u (n + 2) - tribonacciCoeff u * tribonacciConstant ^ (n + 2)) +
        (tribonacciConstant - 1) * (u (n + 1) - tribonacciCoeff u * tribonacciConstant ^ (n + 1)) +
        tribonacciConstant⁻¹ * (u n - tribonacciCoeff u * tribonacciConstant ^ n) = 0 := by
  have heig := tribonacci_eigenmode_eq hu n
  rw [← tribonacciConstant_sq_sub_self_sub_one]; linear_combination heig

private lemma tribonacci_remainder_complex_binet {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, u (n + 3) = u (n + 2) + u (n + 1) + u n) :
    ∃ a b : ℂ, ∀ n : ℕ,
      ((u n - tribonacciCoeff u * tribonacciConstant ^ n : ℝ) : ℂ) =
        a * Complex.tribonacciConj ^ n + b * (starRingEnd ℂ Complex.tribonacciConj) ^ n := by
  set r : ℕ → ℝ := fun n ↦ u n - tribonacciCoeff u * tribonacciConstant ^ n
  set z₁ : ℂ := Complex.tribonacciConj; set z₂ : ℂ := starRingEnd ℂ Complex.tribonacciConj
  have hz_ne : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr Complex.tribonacciConj_ne_conj
  set a : ℂ := ((r 1 : ℂ) - z₂ * (r 0 : ℂ)) / (z₁ - z₂)
  set b : ℂ := (z₁ * (r 0 : ℂ) - (r 1 : ℂ)) / (z₁ - z₂)
  have hz₁_sq : z₁ ^ 2 + ((tribonacciConstant - 1 : ℝ) : ℂ) * z₁ +
      ((tribonacciConstant⁻¹ : ℝ) : ℂ) = 0 := Complex.tribonacciConj_sq_add
  have hz₂_sq : z₂ ^ 2 + ((tribonacciConstant - 1 : ℝ) : ℂ) * z₂ +
      ((tribonacciConstant⁻¹ : ℝ) : ℂ) = 0 := by
    simpa only [map_add, map_mul, map_pow, map_zero, _root_.Complex.conj_ofReal] using
      congrArg (starRingEnd ℂ) hz₁_sq
  have hbase0 : (r 0 : ℂ) = a * z₁ ^ 0 + b * z₂ ^ 0 := by
    simp only [a, b, pow_zero, mul_one]; field_simp [hz_ne]; ring
  have hbase1 : (r 1 : ℂ) = a * z₁ ^ 1 + b * z₂ ^ 1 := by
    simp only [a, b, pow_one]; field_simp [hz_ne]; ring
  have hpair : ∀ n : ℕ, (r n : ℂ) = a * z₁ ^ n + b * z₂ ^ n ∧
      (r (n + 1) : ℂ) = a * z₁ ^ (n + 1) + b * z₂ ^ (n + 1) := fun n ↦ by
    induction n with
    | zero => exact ⟨hbase0, hbase1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hrec : (r (k + 2) : ℂ) + ((tribonacciConstant - 1 : ℝ) : ℂ) * (r (k + 1) : ℂ) +
          ((tribonacciConstant⁻¹ : ℝ) : ℂ) * (r k : ℂ) = 0 := by
        exact_mod_cast tribonacci_remainder_order_two hu k
      rw [ih.1, ih.2] at hrec; linear_combination hrec - a * z₁ ^ k * hz₁_sq - b * z₂ ^ k * hz₂_sq
  exact ⟨a, b, fun n ↦ (hpair n).1⟩

/-- **Quantitative Binet remainder bound**: every real solution `u` of
`u (n + 3) = u (n + 2) + u (n + 1) + u n` obeys
`|u n - tribonacciCoeff u * ρ ^ n| ≤ C * (1 / √ρ) ^ n` for some `C ≥ 0`. -/
theorem exists_abs_sub_tribonacciCoeff_mul_pow_le {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, u (n + 3) = u (n + 2) + u (n + 1) + u n) :
    ∃ C ≥ 0, ∀ n : ℕ,
      |u n - tribonacciCoeff u * tribonacciConstant ^ n| ≤ C * (1 / √tribonacciConstant) ^ n := by
  obtain ⟨a, b, hbinet⟩ := tribonacci_remainder_complex_binet hu
  refine ⟨‖a‖ + ‖b‖, by positivity, fun n ↦ ?_⟩
  rw [show |u n - tribonacciCoeff u * tribonacciConstant ^ n| =
      ‖((u n - tribonacciCoeff u * tribonacciConstant ^ n : ℝ) : ℂ)‖ by
    rw [_root_.Complex.norm_real, _root_.Real.norm_eq_abs], hbinet n]
  calc ‖a * Complex.tribonacciConj ^ n + b * (starRingEnd ℂ Complex.tribonacciConj) ^ n‖
      ≤ ‖a * Complex.tribonacciConj ^ n‖ + ‖b * (starRingEnd ℂ Complex.tribonacciConj) ^ n‖ :=
        norm_add_le _ _
    _ = (‖a‖ + ‖b‖) * (1 / √tribonacciConstant) ^ n := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, _root_.Complex.norm_conj,
          Complex.norm_tribonacciConj]; ring

/-- Uniform boundedness `|u n - tribonacciCoeff u * ρ ^ n| ≤ C` for every real solution of
`u (n + 3) = u (n + 2) + u (n + 1) + u n`. -/
theorem exists_abs_sub_tribonacciCoeff_mul_pow_le_const {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, u (n + 3) = u (n + 2) + u (n + 1) + u n) :
    ∃ C ≥ 0, ∀ n : ℕ, |u n - tribonacciCoeff u * tribonacciConstant ^ n| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_sub_tribonacciCoeff_mul_pow_le hu
  have hr_le : 1 / √tribonacciConstant ≤ 1 :=
    Complex.norm_tribonacciConj ▸ Complex.norm_tribonacciConj_lt_one.le
  refine ⟨C, hC, fun n ↦ (hbound n).trans ?_⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hr_le) hC

/-- Asymptotic convergence `u n / ρ ^ n → tribonacciCoeff u` for every real solution of
`u (n + 3) = u (n + 2) + u (n + 1) + u n`. -/
theorem tendsto_div_tribonacciConstant_pow {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, u (n + 3) = u (n + 2) + u (n + 1) + u n) :
    Tendsto (fun n : ℕ ↦ u n / tribonacciConstant ^ n) atTop (nhds (tribonacciCoeff u)) := by
  obtain ⟨C, _, hbound⟩ := exists_abs_sub_tribonacciCoeff_mul_pow_le hu
  set q : ℝ := (1 / √tribonacciConstant) / tribonacciConstant
  have hq_nonneg : 0 ≤ q := div_nonneg (by positivity) tribonacciConstant_pos.le
  have hq_lt : q < 1 := by
    have h1 : 1 / √tribonacciConstant < 1 :=
      Complex.norm_tribonacciConj ▸ Complex.norm_tribonacciConj_lt_one
    rw [show q = (1 / √tribonacciConstant) / tribonacciConstant from rfl,
      div_lt_one tribonacciConstant_pos]
    exact h1.trans one_lt_tribonacciConstant
  have hzero : Tendsto (fun n : ℕ ↦ C * q ^ n) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt).const_mul C
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hzero
  have hρn_pos : 0 < tribonacciConstant ^ n := pow_pos tribonacciConstant_pos n
  rw [_root_.Real.norm_eq_abs, show u n / tribonacciConstant ^ n - tribonacciCoeff u =
      (u n - tribonacciCoeff u * tribonacciConstant ^ n) / tribonacciConstant ^ n by
    field_simp [hρn_pos.ne'], abs_div, abs_of_pos hρn_pos, div_le_iff₀ hρn_pos]
  exact (hbound n).trans_eq (by rw [mul_assoc, ← mul_pow, show q * tribonacciConstant =
    1 / √tribonacciConstant from div_mul_cancel₀ _ tribonacciConstant_ne_zero])

/-- Strict positivity for all `n ≥ 2` of any real Tribonacci recurrence solution with
`0 ≤ u 0`, `0 ≤ u 1`, and `0 < u 2`. -/
theorem tribonacciRec_pos_of_ge_two {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, u (n + 3) = u (n + 2) + u (n + 1) + u n)
    (h0 : 0 ≤ u 0) (h1 : 0 ≤ u 1) (h2 : 0 < u 2) : ∀ n ≥ 2, 0 < u n := by
  have hstep : ∀ m : ℕ, 0 ≤ u m ∧ 0 ≤ u (m + 1) ∧ 0 < u (m + 2) := fun m ↦ by
    induction m with
    | zero => exact ⟨h0, h1, h2⟩
    | succ k ih =>
      refine ⟨ih.2.1, ih.2.2.le, ?_⟩
      rw [show k + 1 + 2 = k + 3 from rfl, hu k]; linarith [ih.1, ih.2.1, ih.2.2]
  intro n hn; have hm := (hstep (n - 2)).2.2; rwa [show n - 2 + 2 = n by omega] at hm

/-- Two-sided exponential envelope `c * ρ ^ n ≤ u n ≤ C₁ * ρ ^ n` for all `n ≥ 2` for any real
Tribonacci recurrence solution with `0 < tribonacciCoeff u` and `0 < u n` for all `n ≥ 2`. -/
theorem exists_pos_mul_pow_le_tribonacciRec_of_pos {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, u (n + 3) = u (n + 2) + u (n + 1) + u n)
    (hc : 0 < tribonacciCoeff u) (hpos : ∀ n ≥ 2, 0 < u n) :
    ∃ c > 0, ∃ C₁ > 0, c ≤ C₁ ∧
      ∀ n ≥ 2, c * tribonacciConstant ^ n ≤ u n ∧ u n ≤ C₁ * tribonacciConstant ^ n := by
  have hball : ∀ᶠ n in atTop,
      |u n / tribonacciConstant ^ n - tribonacciCoeff u| ≤ tribonacciCoeff u / 2 := by
    filter_upwards [(tendsto_div_tribonacciConstant_pow hu).eventually
      (Metric.ball_mem_nhds (tribonacciCoeff u) (by linarith : 0 < tribonacciCoeff u / 2))]
      with n hn; rw [_root_.Real.dist_eq] at hn; exact hn.le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hball
  set N : ℕ := max N₀ 1
  have hN : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  set g : ℕ → ℝ := fun n ↦ if 2 ≤ n then u n / tribonacciConstant ^ n else tribonacciCoeff u
  have hg_pos : ∀ n : ℕ, 0 < g n := fun n ↦ by
    dsimp only [g]; split_ifs with hn
    · exact div_pos (hpos n hn) (pow_pos tribonacciConstant_pos n)
    · exact hc
  set c : ℝ := min (tribonacciCoeff u / 2) ((Finset.range N).inf' hN g)
  set C₁ : ℝ := max (3 * tribonacciCoeff u / 2) ((Finset.range N).sup' hN g)
  refine ⟨c, lt_min (by linarith) ((Finset.lt_inf'_iff hN).mpr fun k _ ↦ hg_pos k),
    C₁, lt_of_lt_of_le (by linarith) (le_max_left _ _),
    (min_le_left _ _).trans ((by linarith : tribonacciCoeff u / 2 ≤ 3 * tribonacciCoeff u / 2).trans
      (le_max_left _ _)), fun n hn ↦ ?_⟩
  have hρn_pos : 0 < tribonacciConstant ^ n := pow_pos tribonacciConstant_pos n
  have hratio : c ≤ u n / tribonacciConstant ^ n ∧ u n / tribonacciConstant ^ n ≤ C₁ := by
    rcases lt_or_ge n N with hnN | hnN
    · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hnN
      have hgn : g n = u n / tribonacciConstant ^ n := ite_eq_left hn
      exact ⟨(min_le_right _ _).trans ((Finset.inf'_le g hmem).trans_eq hgn),
        (hgn.symm.trans_le (Finset.le_sup' g hmem)).trans (le_max_right _ _)⟩
    · have hbd := abs_le.mp (hN₀ n ((le_max_left N₀ 1).trans hnN))
      exact ⟨(min_le_left _ _).trans (by linarith), (by linarith :
        u n / tribonacciConstant ^ n ≤ 3 * tribonacciCoeff u / 2).trans (le_max_left _ _)⟩
  exact ⟨(le_div_iff₀ hρn_pos).mp hratio.1, (div_le_iff₀ hρn_pos).mp hratio.2⟩

/-- Two-sided exponential envelope `c * ρ ^ n ≤ u n ≤ C₁ * ρ ^ n` for all `n ≥ 2` for any real
Tribonacci recurrence solution with `0 ≤ u 0`, `0 ≤ u 1`, and `0 < u 2`. -/
theorem exists_pos_mul_pow_le_tribonacciRec {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, u (n + 3) = u (n + 2) + u (n + 1) + u n)
    (h0 : 0 ≤ u 0) (h1 : 0 ≤ u 1) (h2 : 0 < u 2) :
    ∃ c > 0, ∃ C₁ > 0, c ≤ C₁ ∧
      ∀ n ≥ 2, c * tribonacciConstant ^ n ≤ u n ∧ u n ≤ C₁ * tribonacciConstant ^ n :=
  exists_pos_mul_pow_le_tribonacciRec_of_pos hu
    (tribonacciCoeff_pos h0 h1 h2.le (by linarith)) (tribonacciRec_pos_of_ge_two hu h0 h1 h2)

/-- Shifted ratio convergence `u (n - j) / u n → ρ⁻¹ ^ j` for any real Tribonacci recurrence
solution with `tribonacciCoeff u ≠ 0`. -/
theorem tendsto_tribonacciRec_sub_div {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, u (n + 3) = u (n + 2) + u (n + 1) + u n)
    (hc : tribonacciCoeff u ≠ 0) (j : ℕ) :
    Tendsto (fun n : ℕ ↦ u (n - j) / u n) atTop (nhds (tribonacciConstant⁻¹ ^ j)) := by
  have hlim := tendsto_div_tribonacciConstant_pow hu
  have hsub : Tendsto (fun n : ℕ ↦ n - j) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + j, fun n hn ↦ by omega⟩
  have hquot : Tendsto (fun n : ℕ ↦ (u (n - j) / tribonacciConstant ^ (n - j)) /
      (u n / tribonacciConstant ^ n) * tribonacciConstant⁻¹ ^ j)
      atTop (nhds (tribonacciConstant⁻¹ ^ j)) := by
    simpa [div_self hc] using (((hlim.comp hsub).div hlim hc).mul_const (tribonacciConstant⁻¹ ^ j))
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  by_cases hun : u n = 0
  · simp [hun]
  · have hρ_ne : tribonacciConstant ≠ 0 := tribonacciConstant_ne_zero
    rw [show tribonacciConstant ^ n = tribonacciConstant ^ (n - j) * tribonacciConstant ^ j by
      rw [← pow_add, Nat.sub_add_cancel hn]]
    field_simp [hun, pow_ne_zero (n - j) hρ_ne, pow_ne_zero j hρ_ne]
    rw [mul_assoc, ← mul_pow, mul_one_div_cancel hρ_ne, one_pow, mul_one]

/-- Shifted ratio convergence `u (n - j) / u n → ρ⁻¹ ^ j` for any real Tribonacci recurrence
solution with nonnegative initial values not all zero. -/
theorem tendsto_tribonacciRec_sub_div_of_init {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, u (n + 3) = u (n + 2) + u (n + 1) + u n)
    (h0 : 0 ≤ u 0) (h1 : 0 ≤ u 1) (h2 : 0 ≤ u 2) (hsum : 0 < u 0 + u 1 + u 2) (j : ℕ) :
    Tendsto (fun n : ℕ ↦ u (n - j) / u n) atTop (nhds (tribonacciConstant⁻¹ ^ j)) :=
  tendsto_tribonacciRec_sub_div hu (tribonacciCoeff_pos h0 h1 h2 hsum).ne' j

end PaperLib.Real
