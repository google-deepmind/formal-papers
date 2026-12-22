/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.LinearRecurrence.DominantRoot
public import PaperLib.Analysis.Real.CardanoCubic
public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem

/-!
# The Supergolden Ratio and the Narayana Linear Recurrence

This module develops the algebraic, order, Galois-conjugate, and linear-recurrence theory of the
**supergolden ratio** (Narayana's cows constant) `Real.supergoldenRatio` ($\psi \approx 1.46557$),
the unique real root of the cubic `X ^ 3 - X ^ 2 - 1`.

Defined explicitly via Cardano's formula (`PaperLib.Analysis.Real.CardanoCubic`), `ψ` is
characterized uniquely on `ℝ` by `x ^ 3 = x ^ 2 + 1`, satisfies sharp rational bounds
`7 / 5 < ψ < 3 / 2`, and obeys the reciprocal and shift identities `ψ⁻¹ ^ 3 + ψ⁻¹ = 1` and
`ψ ^ (n + 3) = ψ ^ (n + 2) + ψ ^ n`. We prove that `Polynomial.supergoldenPoly = X ^ 3 - X ^ 2 - 1`
is irreducible over `ℤ` and `ℚ`, deduce that `ψ` is an irrational algebraic integer with minimal
polynomial `X ^ 3 - X ^ 2 - 1`, factor `supergoldenPoly` over `ℂ` into `(X - ψ)` and two non-real
complex-conjugate roots of common modulus `1 / √ψ < 1`, and establish both the unique simple
dominant root property (`PaperLib.Algebra.LinearRecurrence.DominantRoot`) and the Pisot property
(`TauCeti.IsPisot`). Finally, we define the order-`3` Narayana linear recurrence
`LinearRecurrence.narayanaRec` (`u (n + 3) = u (n + 2) + u n`), prove the exact eigenmode identity
for its leading coefficient `Real.supergoldenCoeff u`, and establish quantitative Binet remainder
bounds `|u n - supergoldenCoeff u * ψ ^ n| ≤ C * (1 / √ψ) ^ n` for every real solution `u`.

## Main declarations

* `Real.supergoldenRatio`, `Real.supergoldenRatio_def`, `Real.supergoldenRatio_eq_radical`:
  Cardano definition and explicit nested-radical formula for the supergolden ratio `ψ`.
* `Real.supergoldenRatio_cube`, `Real.supergoldenRatio_pow_three_sub_sq_sub_one`,
  `Real.pow_three_eq_sq_add_one_iff`, `Real.existsUnique_pow_three_eq_sq_add_one`,
  `Real.lt_supergoldenRatio_iff`, `Real.supergoldenRatio_lt_iff`: defining cubic equation, global
  real uniqueness, and order characterizations.
* `Real.one_lt_supergoldenRatio`, `Real.supergoldenRatio_pos`, `Real.supergoldenRatio_ne_zero`,
  `Real.seven_fifths_lt_supergoldenRatio`, `Real.supergoldenRatio_lt_three_halves`,
  `Real.supergoldenRatio_lt_two`, `Real.inv_cube_add_inv_supergoldenRatio`,
  `Real.inv_supergoldenRatio_cube_add_inv`, `Real.supergoldenRatio_pow_four`,
  `Real.supergoldenRatio_sq_sub_self`, `Real.supergoldenRatio_pow_add_three`: sharp bounds,
  reciprocal identities, and power recurrence.
* `Polynomial.supergoldenPoly`, `Polynomial.supergoldenPoly_def`,
  `Polynomial.monic_supergoldenPoly`, `Polynomial.natDegree_supergoldenPoly`,
  `Polynomial.irreducible_supergoldenPoly_rat`, `Polynomial.irreducible_supergoldenPoly`,
  `Real.irrational_supergoldenRatio`, `Real.isIntegral_supergoldenRatio`,
  `Real.minpoly_int_supergoldenRatio`, `Real.minpoly_rat_supergoldenRatio`: characteristic cubic,
  irreducibility over `ℚ` and `ℤ`, irrationality, and minimal polynomials.
* `Complex.supergoldenConj`, `Complex.supergoldenConj_def`, `Complex.norm_supergoldenConj`,
  `Polynomial.supergoldenPoly_map_complex_eq_mul_quadratic`,
  `Polynomial.supergoldenPoly_map_complex_eq_mul_linear`,
  `Polynomial.rootSet_supergoldenPoly_complex`,
  `Polynomial.isUniqueSimpleDominantRoot_supergoldenPoly`,
  `Polynomial.hasUniqueSimpleDominantRealRoot_supergoldenPoly`,
  `Polynomial.subdominantNorm_supergoldenPoly`, `TauCeti.isPisot_supergoldenRatio`,
  `Real.isPerron_supergoldenRatio`, `Real.not_isSalem_supergoldenRatio`: complex conjugates,
  factorization, dominant-root classification, and Pisot/Perron/non-Salem properties.
* `LinearRecurrence.narayanaRec`, `LinearRecurrence.isSolution_narayanaRec_iff`,
  `LinearRecurrence.charPoly_narayanaRec`,
  `LinearRecurrence.geom_supergoldenRatio_isSol_narayanaRec`,
  `LinearRecurrence.not_geom_goldenRatio_isSol_narayanaRec`: the Narayana linear recurrence and
  geometric solution witnesses.
* `Real.supergoldenCoeff`, `Real.supergoldenCoeff_pos`, `Real.supergoldenCoeff_pos_of_pos`,
  `Real.narayana_eigenmode_eq`, `Real.exists_abs_sub_supergoldenCoeff_mul_pow_le`,
  `Real.exists_abs_sub_supergoldenCoeff_mul_pow_le_const`,
  `Real.tendsto_div_supergoldenRatio_pow`: leading coefficient, eigenmode identity, and
  quantitative Binet asymptotics for arbitrary real solutions of `u (n + 3) = u (n + 2) + u n`.

## References

* G. Abou-Elela, A. Elsonbaty, M. Anwar, *Two Problems on Narayana Numbers And Repeated Digit
  Numbers*, arXiv:2303.01718 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Polynomial Topology

/-! ### 1. Definition, uniqueness, bounds, and identities for `Real.supergoldenRatio` -/

namespace Real

/-- The **supergolden ratio** (Narayana's cows constant), the unique real root of
`x ^ 3 - x ^ 2 - 1 = 0`, defined explicitly via Cardano's formula on the depressed cubic
`y ^ 3 - (1 / 3) * y - 29 / 27 = 0` under the shift `x = y + 1 / 3`. -/
noncomputable def supergoldenRatio : ℝ :=
  1 / 3 + cardanoRoot (-1 / 3) (-29 / 27)

/-- Definitional expansion of `Real.supergoldenRatio` via `Real.cardanoRoot`. -/
theorem supergoldenRatio_def :
    supergoldenRatio = 1 / 3 + cardanoRoot (-1 / 3) (-29 / 27) := by
  rfl

private lemma depressedCubicDiscriminant_supergolden :
    depressedCubicDiscriminant (-1 / 3) (-29 / 27) = -31 := by
  rw [depressedCubicDiscriminant_def]
  norm_num

private lemma depressedCubicRadicand_supergolden :
    depressedCubicRadicand (-1 / 3) (-29 / 27) = 93 / 324 := by
  rw [depressedCubicRadicand_def]
  norm_num

/-- Explicit nested-radical Cardano formula for `Real.supergoldenRatio`:
`supergoldenRatio = (1 + signedCbrt ((29 + 3 * √93) / 2) + signedCbrt ((29 - 3 * √93) / 2)) / 3`. -/
theorem supergoldenRatio_eq_radical :
    supergoldenRatio =
      (1 + signedCbrt ((29 + 3 * √93) / 2) + signedCbrt ((29 - 3 * √93) / 2)) / 3 := by
  have hsqrt : √(depressedCubicRadicand (-1 / 3) (-29 / 27)) = √93 / 18 := by
    rw [depressedCubicRadicand_supergolden, sqrt_div (by norm_num : (0 : ℝ) ≤ 93)]
    have h324 : √(324 : ℝ) = 18 := by
      rw [show (324 : ℝ) = 18 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [h324]
  have hcbrt27 : signedCbrt (27 : ℝ) = 3 := by
    rw [show (27 : ℝ) = 3 ^ 3 by norm_num, signedCbrt_cube]
  have h1 : signedCbrt (-(-29 / 27 : ℝ) / 2 + √93 / 18) =
      signedCbrt ((29 + 3 * √93) / 2) / 3 := by
    rw [show -(-29 / 27 : ℝ) / 2 + √93 / 18 = ((29 + 3 * √93) / 2) / 27 by ring,
      signedCbrt_div, hcbrt27]
  have h2 : signedCbrt (-(-29 / 27 : ℝ) / 2 - √93 / 18) =
      signedCbrt ((29 - 3 * √93) / 2) / 3 := by
    rw [show -(-29 / 27 : ℝ) / 2 - √93 / 18 = ((29 - 3 * √93) / 2) / 27 by ring,
      signedCbrt_div, hcbrt27]
  rw [supergoldenRatio_def, cardanoRoot_def, hsqrt, h1, h2]
  ring

/-- Global uniqueness characterization of `Real.supergoldenRatio` on `ℝ`:
`x ^ 3 = x ^ 2 + 1 ↔ x = supergoldenRatio`. -/
theorem pow_three_eq_sq_add_one_iff {x : ℝ} :
    x ^ 3 = x ^ 2 + 1 ↔ x = supergoldenRatio := by
  have hΔ : depressedCubicDiscriminant (-1 / 3) (-29 / 27) < 0 := by
    rw [depressedCubicDiscriminant_supergolden]; norm_num
  have hpoly : (x - 1 / 3) ^ 3 + (-1 / 3) * (x - 1 / 3) + (-29 / 27) = x ^ 3 - x ^ 2 - 1 := by ring
  have hshift : x ^ 3 = x ^ 2 + 1 ↔ depressedCubic (-1 / 3) (-29 / 27) (x - 1 / 3) = 0 := by
    rw [depressedCubic_def]; constructor <;> intro h <;> linarith
  rw [hshift, depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg hΔ,
    supergoldenRatio_def]
  constructor <;> intro h <;> linarith

/-- Existence and uniqueness of a real solution to `x ^ 3 = x ^ 2 + 1`. -/
theorem existsUnique_pow_three_eq_sq_add_one : ∃! x : ℝ, x ^ 3 = x ^ 2 + 1 :=
  ⟨supergoldenRatio, pow_three_eq_sq_add_one_iff.mpr rfl,
    fun _ hx ↦ pow_three_eq_sq_add_one_iff.mp hx⟩

/-- Defining cubic identity for the supergolden ratio:
`supergoldenRatio ^ 3 = supergoldenRatio ^ 2 + 1`. -/
@[simp, grind =]
theorem supergoldenRatio_cube : supergoldenRatio ^ 3 = supergoldenRatio ^ 2 + 1 :=
  pow_three_eq_sq_add_one_iff.mpr rfl

/-- Polynomial vanishing form of the defining identity:
`supergoldenRatio ^ 3 - supergoldenRatio ^ 2 - 1 = 0`. -/
theorem supergoldenRatio_pow_three_sub_sq_sub_one :
    supergoldenRatio ^ 3 - supergoldenRatio ^ 2 - 1 = 0 := by
  linarith [supergoldenRatio_cube]

/-- The supergolden ratio strictly exceeds `1`. -/
theorem one_lt_supergoldenRatio : 1 < supergoldenRatio := by
  by_contra hle; push Not at hle
  have hcube := supergoldenRatio_cube
  rcases le_or_gt supergoldenRatio 0 with h0 | h0 <;> nlinarith [sq_nonneg supergoldenRatio]

/-- The supergolden ratio is strictly positive. -/
theorem supergoldenRatio_pos : 0 < supergoldenRatio := zero_lt_one.trans one_lt_supergoldenRatio

/-- The supergolden ratio is nonzero. -/
theorem supergoldenRatio_ne_zero : supergoldenRatio ≠ 0 := supergoldenRatio_pos.ne'

private lemma supergolden_quadratic_factor_pos (x : ℝ) :
    0 < x ^ 2 + (supergoldenRatio - 1) * x + (supergoldenRatio ^ 2 - supergoldenRatio) := by
  have h1 := one_lt_supergoldenRatio
  have hident :
      x ^ 2 + (supergoldenRatio - 1) * x + (supergoldenRatio ^ 2 - supergoldenRatio) =
        (x + (supergoldenRatio - 1) / 2) ^ 2 +
          (3 * supergoldenRatio + 1) * (supergoldenRatio - 1) / 4 := by ring
  rw [hident]
  nlinarith [sq_nonneg (x + (supergoldenRatio - 1) / 2)]

private lemma supergolden_cubic_sub_factor (x : ℝ) :
    x ^ 3 - x ^ 2 - 1 =
      (x - supergoldenRatio) *
        (x ^ 2 + (supergoldenRatio - 1) * x + (supergoldenRatio ^ 2 - supergoldenRatio)) := by
  linear_combination supergoldenRatio_pow_three_sub_sq_sub_one

/-- Order characterization below `Real.supergoldenRatio`:
`x < supergoldenRatio ↔ x ^ 3 < x ^ 2 + 1`. -/
theorem lt_supergoldenRatio_iff {x : ℝ} :
    x < supergoldenRatio ↔ x ^ 3 < x ^ 2 + 1 := by
  have hpos := supergolden_quadratic_factor_pos x
  have hfac := supergolden_cubic_sub_factor x
  constructor
  · intro hlt
    have hneg : x ^ 3 - x ^ 2 - 1 < 0 := by
      rw [hfac]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hpos
    linarith
  · intro hlt
    have hneg : (x - supergoldenRatio) *
        (x ^ 2 + (supergoldenRatio - 1) * x + (supergoldenRatio ^ 2 - supergoldenRatio)) < 0 := by
      rw [← hfac]; linarith
    have hsub : x - supergoldenRatio < 0 := by
      by_contra hge; push Not at hge; exact not_lt_of_ge (mul_nonneg hge hpos.le) hneg
    linarith

/-- Order characterization above `Real.supergoldenRatio`:
`supergoldenRatio < x ↔ x ^ 2 + 1 < x ^ 3`. -/
theorem supergoldenRatio_lt_iff {x : ℝ} :
    supergoldenRatio < x ↔ x ^ 2 + 1 < x ^ 3 := by
  have hpos := supergolden_quadratic_factor_pos x
  have hfac := supergolden_cubic_sub_factor x
  constructor
  · intro hlt
    have hgt : 0 < x ^ 3 - x ^ 2 - 1 := by rw [hfac]; exact mul_pos (sub_pos.mpr hlt) hpos
    linarith
  · intro hlt
    have hgt : 0 < (x - supergoldenRatio) *
        (x ^ 2 + (supergoldenRatio - 1) * x + (supergoldenRatio ^ 2 - supergoldenRatio)) := by
      rw [← hfac]; linarith
    have hsub : 0 < x - supergoldenRatio := pos_of_mul_pos_left hgt hpos.le
    linarith

/-- Sharp rational lower bound `7 / 5 < Real.supergoldenRatio` (`1.4 < ψ`). -/
theorem seven_fifths_lt_supergoldenRatio : (7 : ℝ) / 5 < supergoldenRatio :=
  lt_supergoldenRatio_iff.mpr (by norm_num)

/-- Sharp rational upper bound `Real.supergoldenRatio < 3 / 2` (`ψ < 1.5`). -/
theorem supergoldenRatio_lt_three_halves : supergoldenRatio < 3 / 2 :=
  supergoldenRatio_lt_iff.mpr (by norm_num)

/-- Upper bound `Real.supergoldenRatio < 2`. -/
theorem supergoldenRatio_lt_two : supergoldenRatio < 2 :=
  supergoldenRatio_lt_three_halves.trans (by norm_num)

/-- Reciprocal identity `(supergoldenRatio ^ 3)⁻¹ + supergoldenRatio⁻¹ = 1`. -/
theorem inv_cube_add_inv_supergoldenRatio :
    (supergoldenRatio ^ 3)⁻¹ + supergoldenRatio⁻¹ = 1 := by
  have hne : supergoldenRatio ≠ 0 := supergoldenRatio_ne_zero
  field_simp [hne]
  linarith [supergoldenRatio_cube]

/-- Reciprocal cubic identity `supergoldenRatio⁻¹ ^ 3 + supergoldenRatio⁻¹ = 1`. -/
theorem inv_supergoldenRatio_cube_add_inv :
    supergoldenRatio⁻¹ ^ 3 + supergoldenRatio⁻¹ = 1 := by
  rw [inv_pow]
  exact inv_cube_add_inv_supergoldenRatio

/-- Fourth-power identity `supergoldenRatio ^ 4 = supergoldenRatio ^ 3 + supergoldenRatio`. -/
theorem supergoldenRatio_pow_four :
    supergoldenRatio ^ 4 = supergoldenRatio ^ 3 + supergoldenRatio := by
  linear_combination supergoldenRatio * supergoldenRatio_cube

/-- Reciprocal difference identity
`supergoldenRatio ^ 2 - supergoldenRatio = supergoldenRatio⁻¹`. -/
theorem supergoldenRatio_sq_sub_self :
    supergoldenRatio ^ 2 - supergoldenRatio = supergoldenRatio⁻¹ := by
  have hne : supergoldenRatio ≠ 0 := supergoldenRatio_ne_zero
  field_simp [hne]
  linarith [supergoldenRatio_cube]

/-- Power recurrence for the supergolden ratio:
`supergoldenRatio ^ (n + 3) = supergoldenRatio ^ (n + 2) + supergoldenRatio ^ n`. -/
theorem supergoldenRatio_pow_add_three (n : ℕ) :
    supergoldenRatio ^ (n + 3) = supergoldenRatio ^ (n + 2) + supergoldenRatio ^ n := by
  rw [pow_add, pow_add, supergoldenRatio_cube]
  ring

end Real

/-! ### 2. Characteristic cubic, irreducibility, minimal polynomial, conjugates, and Pisot
property -/

namespace Polynomial

/-- The characteristic cubic polynomial `X ^ 3 - X ^ 2 - 1` in `ℤ[X]` of the supergolden ratio
and Narayana's recurrence. -/
noncomputable def supergoldenPoly : ℤ[X] :=
  X ^ 3 - X ^ 2 - 1

/-- Definitional expansion of `Polynomial.supergoldenPoly`. -/
theorem supergoldenPoly_def : supergoldenPoly = X ^ 3 - X ^ 2 - 1 := by
  rfl

/-- `Polynomial.supergoldenPoly` is monic. -/
theorem monic_supergoldenPoly : supergoldenPoly.Monic := by
  rw [supergoldenPoly_def]
  monicity!

/-- `Polynomial.supergoldenPoly` has natural degree `3`. -/
@[simp, grind =]
theorem natDegree_supergoldenPoly : supergoldenPoly.natDegree = 3 := by
  rw [supergoldenPoly_def]
  compute_degree!

/-- `Polynomial.supergoldenPoly` is nonzero. -/
theorem supergoldenPoly_ne_zero : supergoldenPoly ≠ 0 :=
  monic_supergoldenPoly.ne_zero

/-- `Real.supergoldenRatio` is a root of `Polynomial.supergoldenPoly`. -/
theorem aeval_supergoldenRatio_supergoldenPoly :
    aeval Real.supergoldenRatio supergoldenPoly = 0 := by
  rw [supergoldenPoly_def]
  simp only [map_sub, map_pow, aeval_X, map_one]
  exact Real.supergoldenRatio_pow_three_sub_sq_sub_one

end Polynomial

namespace Real

/-- The supergolden ratio is irrational. -/
theorem irrational_supergoldenRatio : Irrational supergoldenRatio := by
  intro ⟨q, hq⟩
  have hq_cube : (q : ℝ) ^ 3 = (q : ℝ) ^ 2 + 1 := by
    rw [hq]
    exact supergoldenRatio_cube
  have hq_rat : q ^ 3 = q ^ 2 + 1 := by
    exact_mod_cast hq_cube
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (q.num : ℚ) ^ 3 = (q.num : ℚ) ^ 2 * (q.den : ℚ) + (q.den : ℚ) ^ 3 := by
    have hdiv := Rat.num_div_den q
    rw [← hdiv] at hq_rat
    field_simp [hden0] at hq_rat
    linarith
  have hZ : q.num ^ 3 = q.num ^ 2 * (q.den : ℤ) + (q.den : ℤ) ^ 3 := by
    exact_mod_cast hmul
  have hdvd_int : (q.den : ℤ) ∣ q.num ^ 3 := by
    refine ⟨q.num ^ 2 + (q.den : ℤ) ^ 2, ?_⟩
    linarith
  have hdvd_nat : q.den ∣ q.num.natAbs ^ 3 := by
    have h := Int.natAbs_dvd_natAbs.mpr hdvd_int
    simpa only [Int.natAbs_natCast, Int.natAbs_pow] using h
  have hcop : Nat.Coprime q.den (q.num.natAbs ^ 3) := q.reduced.symm.pow_right 3
  have hden1 : q.den = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by
    simpa only [mul_one] using hdvd_nat))
  have hq_int : (q.num : ℝ) = supergoldenRatio := by
    have hdiv := Rat.num_div_den q
    rw [hden1, Nat.cast_one, div_one] at hdiv
    rw [← hq]
    exact_mod_cast hdiv
  have h1 : (1 : ℤ) < q.num := by
    have : (1 : ℝ) < (q.num : ℝ) := hq_int ▸ one_lt_supergoldenRatio
    exact_mod_cast this
  have h2 : q.num < (2 : ℤ) := by
    have : (q.num : ℝ) < (2 : ℝ) := hq_int ▸ supergoldenRatio_lt_two
    exact_mod_cast this
  omega

/-- The supergolden ratio is an algebraic integer (`IsIntegral ℤ Real.supergoldenRatio`). -/
theorem isIntegral_supergoldenRatio : IsIntegral ℤ supergoldenRatio :=
  ⟨Polynomial.supergoldenPoly, Polynomial.monic_supergoldenPoly,
    Polynomial.aeval_supergoldenRatio_supergoldenPoly⟩

end Real

namespace Polynomial

private lemma exists_rat_root_of_natDegree_eq_one {f : ℚ[X]} (hf : f.natDegree = 1) :
    ∃ q : ℚ, f.eval q = 0 := by
  have hne : f ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hf; omega
  have hle : f.degree ≤ 1 := by rw [degree_eq_natDegree hne, hf]; rfl
  have hc1 : f.coeff 1 ≠ 0 := hf ▸ leadingCoeff_ne_zero.mpr hne
  refine ⟨-f.coeff 0 / f.coeff 1, ?_⟩
  rw [congrArg (eval (-f.coeff 0 / f.coeff 1)) (eq_X_add_C_of_degree_le_one hle)]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  field_simp [hc1]
  ring

private lemma isUnit_of_natDegree_eq_zero {f : ℚ[X]} (hf0 : f ≠ 0) (hf : f.natDegree = 0) :
    IsUnit f := by
  rw [eq_C_of_natDegree_eq_zero hf]
  exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (hf ▸ leadingCoeff_ne_zero.mpr hf0))

/-- The rational cubic `X ^ 3 - X ^ 2 - 1` is irreducible over `ℚ`. -/
theorem irreducible_supergoldenPoly_rat :
    Irreducible (supergoldenPoly.map (Int.castRingHom ℚ)) := by
  set P : ℚ[X] := supergoldenPoly.map (Int.castRingHom ℚ)
  have hP_monic : P.Monic := monic_supergoldenPoly.map (Int.castRingHom ℚ)
  have hP_deg : P.natDegree = 3 := by
    rw [monic_supergoldenPoly.natDegree_map (Int.castRingHom ℚ), natDegree_supergoldenPoly]
  have hno_root : ∀ q : ℚ, P.eval q ≠ 0 := by
    intro q hq
    have hq_eq : q ^ 3 - q ^ 2 - 1 = 0 := by
      have : (supergoldenPoly.map (Int.castRingHom ℚ)).eval q = 0 := hq
      rw [supergoldenPoly_def] at this
      simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
        eval_sub, eval_pow, eval_X, eval_one] using this
    have hreal : (q : ℝ) ^ 3 = (q : ℝ) ^ 2 + 1 := by
      exact_mod_cast (by linarith : q ^ 3 = q ^ 2 + 1)
    exact Real.irrational_supergoldenRatio ⟨q, Real.pow_three_eq_sq_add_one_iff.mp hreal⟩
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

/-- The integer cubic `X ^ 3 - X ^ 2 - 1` is irreducible over `ℤ`. -/
theorem irreducible_supergoldenPoly : Irreducible supergoldenPoly :=
  monic_supergoldenPoly.irreducible_iff_irreducible_map_fraction_map.mpr
    irreducible_supergoldenPoly_rat

end Polynomial

namespace Real

/-- The minimal polynomial of `Real.supergoldenRatio` over `ℤ` is `Polynomial.supergoldenPoly`. -/
@[simp, grind =]
theorem minpoly_int_supergoldenRatio :
    minpoly ℤ supergoldenRatio = Polynomial.supergoldenPoly :=
  minpoly_int_eq_of_irreducible_rat Polynomial.monic_supergoldenPoly
    Polynomial.irreducible_supergoldenPoly_rat Polynomial.aeval_supergoldenRatio_supergoldenPoly

/-- The minimal polynomial of `Real.supergoldenRatio` over `ℚ` is
`Polynomial.supergoldenPoly.map (Int.castRingHom ℚ)`. -/
@[simp, grind =]
theorem minpoly_rat_supergoldenRatio :
    minpoly ℚ supergoldenRatio = Polynomial.supergoldenPoly.map (Int.castRingHom ℚ) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ isIntegral_supergoldenRatio,
    minpoly_int_supergoldenRatio]
  rfl

end Real

namespace Complex

/-- The upper-half-plane complex conjugate root of `X ^ 3 - X ^ 2 - 1`, equal to
`-(ψ - 1) / 2 + (√((3 * ψ + 1) * (ψ - 1)) / 2) * I` where `ψ = Real.supergoldenRatio`. -/
noncomputable def supergoldenConj : ℂ :=
  ((-(Real.supergoldenRatio - 1) / 2 : ℝ) : ℂ) +
    ((√((3 * Real.supergoldenRatio + 1) * (Real.supergoldenRatio - 1)) / 2 : ℝ) : ℂ) * I

/-- Definitional expansion of `Complex.supergoldenConj`. -/
theorem supergoldenConj_def :
    supergoldenConj =
      ((-(Real.supergoldenRatio - 1) / 2 : ℝ) : ℂ) +
        ((√((3 * Real.supergoldenRatio + 1) * (Real.supergoldenRatio - 1)) / 2 : ℝ) : ℂ) * I := by
  rfl

/-- Real part of `Complex.supergoldenConj`. -/
@[simp, grind =]
theorem supergoldenConj_re : supergoldenConj.re = -(Real.supergoldenRatio - 1) / 2 := by
  simp [supergoldenConj_def]

/-- Imaginary part of `Complex.supergoldenConj`. -/
@[simp, grind =]
theorem supergoldenConj_im :
    supergoldenConj.im =
      √((3 * Real.supergoldenRatio + 1) * (Real.supergoldenRatio - 1)) / 2 := by
  simp [supergoldenConj_def]

/-- The imaginary part of `Complex.supergoldenConj` is strictly positive. -/
theorem supergoldenConj_im_pos : 0 < supergoldenConj.im := by
  rw [supergoldenConj_im]
  have h1 := Real.one_lt_supergoldenRatio
  have hD : 0 < (3 * Real.supergoldenRatio + 1) * (Real.supergoldenRatio - 1) := by nlinarith
  exact div_pos (Real.sqrt_pos.mpr hD) two_pos

/-- `Complex.supergoldenConj` is not real. -/
theorem supergoldenConj_ne_ofReal (x : ℝ) : supergoldenConj ≠ (x : ℂ) := by
  intro h
  have him := congrArg Complex.im h
  rw [ofReal_im] at him
  exact supergoldenConj_im_pos.ne' him

/-- `Complex.supergoldenConj` is distinct from its complex conjugate. -/
theorem supergoldenConj_ne_conj : supergoldenConj ≠ starRingEnd ℂ supergoldenConj := by
  intro h
  have him := congrArg Complex.im h
  simp only [conj_im] at him
  linarith [supergoldenConj_im_pos]

/-- Sum of the two non-real roots of `X ^ 3 - X ^ 2 - 1`:
`supergoldenConj + conj supergoldenConj = -(supergoldenRatio - 1)`. -/
theorem supergoldenConj_add_conj :
    supergoldenConj + starRingEnd ℂ supergoldenConj = -((Real.supergoldenRatio - 1 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [supergoldenConj_re, supergoldenConj_im]

private lemma supergolden_disc_eq :
    ((Real.supergoldenRatio - 1) ^ 2 +
      (3 * Real.supergoldenRatio + 1) * (Real.supergoldenRatio - 1)) / 4 =
      Real.supergoldenRatio⁻¹ := by
  have hsub := Real.supergoldenRatio_sq_sub_self
  linarith [show ((Real.supergoldenRatio - 1) ^ 2 +
      (3 * Real.supergoldenRatio + 1) * (Real.supergoldenRatio - 1)) / 4 =
      Real.supergoldenRatio ^ 2 - Real.supergoldenRatio by ring]

/-- Squared modulus of `Complex.supergoldenConj` equals `Real.supergoldenRatio⁻¹`. -/
theorem normSq_supergoldenConj : Complex.normSq supergoldenConj = Real.supergoldenRatio⁻¹ := by
  rw [Complex.normSq_apply, supergoldenConj_re, supergoldenConj_im]
  have hD : 0 ≤ (3 * Real.supergoldenRatio + 1) * (Real.supergoldenRatio - 1) := by
    have h1 := Real.one_lt_supergoldenRatio
    nlinarith
  have hsq : √((3 * Real.supergoldenRatio + 1) * (Real.supergoldenRatio - 1)) ^ 2 =
      (3 * Real.supergoldenRatio + 1) * (Real.supergoldenRatio - 1) := Real.sq_sqrt hD
  calc
    -(Real.supergoldenRatio - 1) / 2 * (-(Real.supergoldenRatio - 1) / 2) +
        √((3 * Real.supergoldenRatio + 1) * (Real.supergoldenRatio - 1)) / 2 *
          (√((3 * Real.supergoldenRatio + 1) * (Real.supergoldenRatio - 1)) / 2)
        = ((Real.supergoldenRatio - 1) ^ 2 +
            √((3 * Real.supergoldenRatio + 1) * (Real.supergoldenRatio - 1)) ^ 2) / 4 := by ring
    _ = ((Real.supergoldenRatio - 1) ^ 2 +
          (3 * Real.supergoldenRatio + 1) * (Real.supergoldenRatio - 1)) / 4 := by rw [hsq]
    _ = Real.supergoldenRatio⁻¹ := supergolden_disc_eq

/-- Product of the two non-real roots of `X ^ 3 - X ^ 2 - 1`:
`supergoldenConj * conj supergoldenConj = supergoldenRatio⁻¹`. -/
theorem supergoldenConj_mul_conj :
    supergoldenConj * starRingEnd ℂ supergoldenConj = ((Real.supergoldenRatio⁻¹ : ℝ) : ℂ) := by
  rw [Complex.mul_conj, normSq_supergoldenConj]

/-- Modulus of `Complex.supergoldenConj`: `‖supergoldenConj‖ = 1 / √Real.supergoldenRatio`. -/
@[simp, grind =]
theorem norm_supergoldenConj : ‖supergoldenConj‖ = 1 / √Real.supergoldenRatio := by
  have hpos : 0 < √Real.supergoldenRatio := Real.sqrt_pos.mpr Real.supergoldenRatio_pos
  have hsq : ‖supergoldenConj‖ ^ 2 = (1 / √Real.supergoldenRatio) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_supergoldenConj, div_pow, one_pow,
      Real.sq_sqrt Real.supergoldenRatio_pos.le, one_div]
  nlinarith [norm_nonneg supergoldenConj, div_nonneg zero_le_one hpos.le]

/-- Both non-real conjugates of `Real.supergoldenRatio` lie strictly inside the open unit disk. -/
theorem norm_supergoldenConj_lt_one : ‖supergoldenConj‖ < 1 := by
  rw [norm_supergoldenConj, div_lt_one (Real.sqrt_pos.mpr Real.supergoldenRatio_pos)]
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one Real.one_lt_supergoldenRatio

/-- Quadratic relation satisfied by `Complex.supergoldenConj`:
`supergoldenConj ^ 2 + (ψ - 1) * supergoldenConj + ψ⁻¹ = 0`. -/
theorem supergoldenConj_sq_add :
    supergoldenConj ^ 2 + ((Real.supergoldenRatio - 1 : ℝ) : ℂ) * supergoldenConj +
      ((Real.supergoldenRatio⁻¹ : ℝ) : ℂ) = 0 := by
  have hsum := supergoldenConj_add_conj
  have hprod := supergoldenConj_mul_conj
  linear_combination supergoldenConj * hsum - hprod

end Complex

namespace Polynomial

/-- Factorization of `X ^ 3 - X ^ 2 - 1` over `ℂ` into a linear factor at `Real.supergoldenRatio`
and the real-coefficient quadratic factor `X ^ 2 + (ψ - 1) * X + ψ⁻¹`. -/
theorem supergoldenPoly_map_complex_eq_mul_quadratic :
    supergoldenPoly.map (Int.castRingHom ℂ) =
      (X - C (Real.supergoldenRatio : ℂ)) *
        (X ^ 2 + C (Real.supergoldenRatio - 1 : ℂ) * X + C (Real.supergoldenRatio⁻¹ : ℂ)) := by
  rw [supergoldenPoly_def]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  have h1 : (Real.supergoldenRatio : ℂ) * (Real.supergoldenRatio - 1 : ℂ) =
      (Real.supergoldenRatio⁻¹ : ℂ) := by
    have hr : Real.supergoldenRatio * (Real.supergoldenRatio - 1) = Real.supergoldenRatio⁻¹ := by
      linarith [Real.supergoldenRatio_sq_sub_self]
    exact_mod_cast hr
  have h2 : (Real.supergoldenRatio : ℂ) * (Real.supergoldenRatio⁻¹ : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ Real.supergoldenRatio_ne_zero
  have hC1 : C (Real.supergoldenRatio : ℂ) * C (Real.supergoldenRatio - 1 : ℂ) =
      C (Real.supergoldenRatio⁻¹ : ℂ) := by
    rw [← map_mul, h1]
  have hC2 : C (Real.supergoldenRatio : ℂ) * C (Real.supergoldenRatio⁻¹ : ℂ) = 1 := by
    rw [← map_mul, h2, map_one]
  have hC3 : C (Real.supergoldenRatio - 1 : ℂ) - C (Real.supergoldenRatio : ℂ) = -1 := by
    rw [← map_sub]
    have : (Real.supergoldenRatio - 1 : ℂ) - (Real.supergoldenRatio : ℂ) = -1 := by ring
    rw [this, map_neg, map_one]
  linear_combination -(X ^ 2 * hC3) + X * hC1 + hC2

/-- Complete linear factorization of `X ^ 3 - X ^ 2 - 1` over `ℂ`. -/
theorem supergoldenPoly_map_complex_eq_mul_linear :
    supergoldenPoly.map (Int.castRingHom ℂ) =
      (X - C (Real.supergoldenRatio : ℂ)) * (X - C Complex.supergoldenConj) *
        (X - C (starRingEnd ℂ Complex.supergoldenConj)) := by
  rw [supergoldenPoly_map_complex_eq_mul_quadratic, mul_assoc]
  congr 1
  have hsum : C Complex.supergoldenConj + C (starRingEnd ℂ Complex.supergoldenConj) =
      -C (Real.supergoldenRatio - 1 : ℂ) := by
    rw [← map_add, Complex.supergoldenConj_add_conj, map_neg]
    congr 2
    push_cast
    rfl
  have hprod : C Complex.supergoldenConj * C (starRingEnd ℂ Complex.supergoldenConj) =
      C (Real.supergoldenRatio⁻¹ : ℂ) := by
    rw [← map_mul, Complex.supergoldenConj_mul_conj, Complex.ofReal_inv]
  linear_combination X * hsum - hprod

/-- Exact complex root set of `Polynomial.supergoldenPoly.map (Int.castRingHom ℂ)`. -/
theorem rootSet_supergoldenPoly_complex :
    (supergoldenPoly.map (Int.castRingHom ℂ)).rootSet ℂ =
      {(Real.supergoldenRatio : ℂ), Complex.supergoldenConj,
        starRingEnd ℂ Complex.supergoldenConj} := by
  have hne : supergoldenPoly.map (Int.castRingHom ℂ) ≠ 0 :=
    (monic_supergoldenPoly.map (Int.castRingHom ℂ)).ne_zero
  ext w
  rw [mem_rootSet_of_ne hne, aeval_def, eval₂_eq_eval_map]
  change ((supergoldenPoly.map (Int.castRingHom ℂ)).map (RingHom.id ℂ)).eval w = 0 ↔ _
  rw [Polynomial.map_id, supergoldenPoly_map_complex_eq_mul_linear]
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- `Real.supergoldenRatio` is the unique simple dominant complex root of `X ^ 3 - X ^ 2 - 1`. -/
theorem isUniqueSimpleDominantRoot_supergoldenPoly :
    (supergoldenPoly.map (Int.castRingHom ℂ)).IsUniqueSimpleDominantRoot
      (Real.supergoldenRatio : ℂ) := by
  rw [supergoldenPoly_map_complex_eq_mul_linear, mul_assoc]
  have hQ : (X - C Complex.supergoldenConj) *
      (X - C (starRingEnd ℂ Complex.supergoldenConj)) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  refine isUniqueSimpleDominantRoot_X_sub_C_mul hQ fun w hw ↦ ?_
  have hw_eval : ((X - C Complex.supergoldenConj) *
      (X - C (starRingEnd ℂ Complex.supergoldenConj))).eval w = 0 := by
    have h := (mem_rootSet_of_ne hQ).mp hw
    rw [aeval_def, eval₂_eq_eval_map] at h
    change (((X - C Complex.supergoldenConj) *
      (X - C (starRingEnd ℂ Complex.supergoldenConj))).map (RingHom.id ℂ)).eval w = 0 at h
    simpa [Polynomial.map_id] using h
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hw_eval
  have hnorm_ψ : ‖(Real.supergoldenRatio : ℂ)‖ = Real.supergoldenRatio := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.supergoldenRatio_pos]
  rw [hnorm_ψ]
  rcases hw_eval with rfl | rfl
  · exact Complex.norm_supergoldenConj_lt_one.trans Real.one_lt_supergoldenRatio
  · rw [Complex.norm_conj]
    exact Complex.norm_supergoldenConj_lt_one.trans Real.one_lt_supergoldenRatio

/-- `Real.supergoldenRatio` is the unique simple dominant real root of the rational cubic
`X ^ 3 - X ^ 2 - 1`. -/
theorem hasUniqueSimpleDominantRealRoot_supergoldenPoly :
    (supergoldenPoly.map (Int.castRingHom ℚ)).HasUniqueSimpleDominantRealRoot
      Real.supergoldenRatio := by
  rw [hasUniqueSimpleDominantRealRoot_iff, Polynomial.map_map]
  have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  rw [hcomp]
  exact isUniqueSimpleDominantRoot_supergoldenPoly

/-- The subdominant root norm of `X ^ 3 - X ^ 2 - 1` at `Real.supergoldenRatio` is
`1 / √Real.supergoldenRatio`. -/
theorem subdominantNorm_supergoldenPoly :
    (supergoldenPoly.map (Int.castRingHom ℂ)).subdominantNorm (Real.supergoldenRatio : ℂ) =
      1 / √Real.supergoldenRatio := by
  apply le_antisymm
  · rw [subdominantNorm_le_iff (by positivity)]
    intro w hw hne
    rw [rootSet_supergoldenPoly_complex, Set.mem_insert_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact Complex.norm_supergoldenConj.le
    · rw [Complex.norm_conj]
      exact Complex.norm_supergoldenConj.le
  · rw [← Complex.norm_supergoldenConj]
    refine norm_le_subdominantNorm ?_ (Complex.supergoldenConj_ne_ofReal Real.supergoldenRatio)
    rw [rootSet_supergoldenPoly_complex]
    simp

end Polynomial

namespace TauCeti

/-- The supergolden ratio is a cubic Pisot number (`TauCeti.IsPisot Real.supergoldenRatio`). -/
theorem isPisot_supergoldenRatio : IsPisot Real.supergoldenRatio := by
  rw [isPisot_iff_rootSet_minpoly_rat]
  refine ⟨Real.one_lt_supergoldenRatio, Real.isIntegral_supergoldenRatio, fun γ hγ hne ↦ ?_⟩
  have hmem : γ ∈ (Polynomial.supergoldenPoly.map (Int.castRingHom ℂ)).rootSet ℂ := by
    rw [Real.minpoly_rat_supergoldenRatio,
      mem_rootSet_of_ne (Polynomial.monic_supergoldenPoly.map (Int.castRingHom ℚ)).ne_zero,
      aeval_def, eval₂_eq_eval_map, Polynomial.map_map] at hγ
    have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
      RingHom.ext_int _ _
    rw [hcomp] at hγ
    rw [mem_rootSet_of_ne (Polynomial.monic_supergoldenPoly.map (Int.castRingHom ℂ)).ne_zero,
      aeval_def, eval₂_eq_eval_map]
    change ((Polynomial.supergoldenPoly.map (Int.castRingHom ℂ)).map (RingHom.id ℂ)).eval γ = 0
    rwa [Polynomial.map_id]
  rw [Polynomial.rootSet_supergoldenPoly_complex, Set.mem_insert_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact (hne rfl).elim
  · exact Complex.norm_supergoldenConj_lt_one
  · rw [Complex.norm_conj]
    exact Complex.norm_supergoldenConj_lt_one

end TauCeti

namespace Real

/-- The supergolden ratio is a Perron number. -/
theorem isPerron_supergoldenRatio : supergoldenRatio.IsPerron :=
  TauCeti.isPisot_supergoldenRatio.isPerron

/-- The supergolden ratio is not a Salem number. -/
theorem not_isSalem_supergoldenRatio : ¬ supergoldenRatio.IsSalem :=
  TauCeti.isPisot_supergoldenRatio.not_isSalem

end Real

/-! ### 3. The homogeneous Narayana linear recurrence and Binet asymptotics -/

namespace LinearRecurrence

/-- The order-`3` homogeneous **Narayana linear recurrence** `u (n + 3) = u (n + 2) + u n` over a
commutative semiring `α`, with coefficient vector `![1, 0, 1]`. -/
@[expose] def narayanaRec (α : Type*) [CommSemiring α] : LinearRecurrence α where
  order := 3
  coeffs := ![1, 0, 1]

/-- Definitional expansion of `LinearRecurrence.narayanaRec`. -/
theorem narayanaRec_def (α : Type*) [CommSemiring α] : narayanaRec α = ⟨3, ![1, 0, 1]⟩ := rfl

/-- The order of `LinearRecurrence.narayanaRec α` is `3`. -/
@[simp, grind =]
theorem narayanaRec_order (α : Type*) [CommSemiring α] : (narayanaRec α).order = 3 := rfl

/-- The coefficient vector of `LinearRecurrence.narayanaRec α` is `![1, 0, 1]`. -/
@[simp, grind =]
theorem narayanaRec_coeffs (α : Type*) [CommSemiring α] :
    (narayanaRec α).coeffs = ![1, 0, 1] := rfl

/-- A sequence `u : ℕ → α` solves `narayanaRec α` if and only if
`u (n + 3) = u (n + 2) + u n` for every `n : ℕ`. -/
theorem isSolution_narayanaRec_iff {α : Type*} [CommSemiring α] (u : ℕ → α) :
    (narayanaRec α).IsSolution u ↔ ∀ n : ℕ, u (n + 3) = u (n + 2) + u n := by
  refine forall_congr' fun n ↦ ?_
  change u (n + 3) = ∑ i : Fin 3, ![1, 0, 1] i * u (n + i) ↔ u (n + 3) = u (n + 2) + u n
  rw [Fin.sum_univ_three]
  simp [add_comm]

/-- The characteristic polynomial of `LinearRecurrence.narayanaRec α` over a commutative ring `α`
is `X ^ 3 - X ^ 2 - 1`. -/
theorem charPoly_narayanaRec (α : Type*) [CommRing α] :
    (narayanaRec α).charPoly = X ^ 3 - X ^ 2 - 1 := by
  rw [charPoly, narayanaRec, Fin.sum_univ_three]
  simp [← C_mul_X_pow_eq_monomial]
  ring

/-- Over `ℤ`, the characteristic polynomial of `narayanaRec ℤ` equals
`Polynomial.supergoldenPoly`. -/
theorem charPoly_narayanaRec_int :
    (narayanaRec ℤ).charPoly = Polynomial.supergoldenPoly := by
  rw [charPoly_narayanaRec, Polynomial.supergoldenPoly_def]

/-- Positive geometric witness: the powers `n ↦ Real.supergoldenRatio ^ n` solve `narayanaRec ℝ`. -/
theorem geom_supergoldenRatio_isSol_narayanaRec :
    (narayanaRec ℝ).IsSolution (Real.supergoldenRatio ^ ·) :=
  (isSolution_narayanaRec_iff _).mpr Real.supergoldenRatio_pow_add_three

/-- Negative witness on `[Nontrivial]` carrier `ℝ`: the powers `n ↦ Real.goldenRatio ^ n` do not
solve `narayanaRec ℝ`. -/
theorem not_geom_goldenRatio_isSol_narayanaRec :
    ¬ (narayanaRec ℝ).IsSolution (Real.goldenRatio ^ ·) := by
  rw [isSolution_narayanaRec_iff]
  intro h
  have h0 := h 0
  simp only [zero_add, pow_zero] at h0
  nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]

end LinearRecurrence

namespace Real

/-- Explicit supergolden leading coefficient for a real sequence `u : ℕ → ℝ` solving the Narayana
recurrence `u (n + 3) = u (n + 2) + u n`:
`(u 2 + (ψ - 1) * u 1 + (ψ ^ 2 - ψ) * u 0) / (3 * ψ ^ 2 - 2 * ψ)`. -/
@[expose] noncomputable def supergoldenCoeff (u : ℕ → ℝ) : ℝ :=
  (u 2 + (supergoldenRatio - 1) * u 1 + (supergoldenRatio ^ 2 - supergoldenRatio) * u 0) /
    (3 * supergoldenRatio ^ 2 - 2 * supergoldenRatio)

/-- Definitional expansion of `Real.supergoldenCoeff`. -/
theorem supergoldenCoeff_def (u : ℕ → ℝ) :
    supergoldenCoeff u =
      (u 2 + (supergoldenRatio - 1) * u 1 + (supergoldenRatio ^ 2 - supergoldenRatio) * u 0) /
        (3 * supergoldenRatio ^ 2 - 2 * supergoldenRatio) := rfl

private lemma supergolden_deriv_pos : 0 < 3 * supergoldenRatio ^ 2 - 2 * supergoldenRatio := by
  nlinarith [one_lt_supergoldenRatio]

/-- For the geometric eigenmode `n ↦ supergoldenRatio ^ n`, `supergoldenCoeff` equals `1`. -/
@[simp, grind =]
theorem supergoldenCoeff_pow : supergoldenCoeff (supergoldenRatio ^ ·) = 1 := by
  rw [supergoldenCoeff_def, div_eq_one_iff_eq supergolden_deriv_pos.ne']
  ring

/-- Positivity of `Real.supergoldenCoeff u` under nonnegative initial values not all zero. -/
theorem supergoldenCoeff_pos {u : ℕ → ℝ} (h0 : 0 ≤ u 0) (h1 : 0 ≤ u 1) (h2 : 0 ≤ u 2)
    (hsum : 0 < u 0 + u 1 + u 2) :
    0 < supergoldenCoeff u := by
  rw [supergoldenCoeff_def]
  refine div_pos ?_ supergolden_deriv_pos
  have hc1 : 0 < supergoldenRatio - 1 := sub_pos.mpr one_lt_supergoldenRatio
  have hc0 : 0 < supergoldenRatio ^ 2 - supergoldenRatio := by
    rw [supergoldenRatio_sq_sub_self]; exact inv_pos.mpr supergoldenRatio_pos
  rcases h0.eq_or_lt with h0' | h0'
  · rcases h1.eq_or_lt with h1' | h1'
    · have h2' : 0 < u 2 := by linarith
      nlinarith
    · nlinarith
  · nlinarith

/-- Positivity of `Real.supergoldenCoeff u` when the first three terms are strictly positive. -/
theorem supergoldenCoeff_pos_of_pos {u : ℕ → ℝ} (h0 : 0 < u 0) (h1 : 0 < u 1) (h2 : 0 < u 2) :
    0 < supergoldenCoeff u :=
  supergoldenCoeff_pos h0.le h1.le h2.le (by linarith)

/-- Exact eigenmode identity for any real solution `u` of `u (n + 3) = u (n + 2) + u n`:
the linear functional `u (n + 2) + (ψ - 1) * u (n + 1) + (ψ ^ 2 - ψ) * u n` scales by `ψ` at each
step and equals `supergoldenCoeff u * (3 * ψ ^ 2 - 2 * ψ) * ψ ^ n`. -/
theorem narayana_eigenmode_eq {u : ℕ → ℝ} (hu : ∀ n : ℕ, u (n + 3) = u (n + 2) + u n) (n : ℕ) :
    u (n + 2) + (supergoldenRatio - 1) * u (n + 1) +
        (supergoldenRatio ^ 2 - supergoldenRatio) * u n =
      supergoldenCoeff u * (3 * supergoldenRatio ^ 2 - 2 * supergoldenRatio) *
        supergoldenRatio ^ n := by
  induction n with
  | zero =>
    rw [supergoldenCoeff_def, pow_zero, mul_one, div_mul_cancel₀ _ supergolden_deriv_pos.ne']
  | succ k ih =>
    have hstep : u (k + 3) = u (k + 2) + u k := hu k
    have hcube := supergoldenRatio_cube
    calc
      u (k + 1 + 2) + (supergoldenRatio - 1) * u (k + 1 + 1) +
          (supergoldenRatio ^ 2 - supergoldenRatio) * u (k + 1)
          = (u (k + 2) + u k) + (supergoldenRatio - 1) * u (k + 2) +
              (supergoldenRatio ^ 2 - supergoldenRatio) * u (k + 1) := by
              rw [show k + 1 + 2 = k + 3 from rfl, show k + 1 + 1 = k + 2 from rfl, hstep]
      _ = supergoldenRatio * (u (k + 2) + (supergoldenRatio - 1) * u (k + 1) +
            (supergoldenRatio ^ 2 - supergoldenRatio) * u k) := by
            linear_combination -u k * hcube
      _ = supergoldenRatio * (supergoldenCoeff u *
            (3 * supergoldenRatio ^ 2 - 2 * supergoldenRatio) * supergoldenRatio ^ k) := by rw [ih]
      _ = supergoldenCoeff u * (3 * supergoldenRatio ^ 2 - 2 * supergoldenRatio) *
            supergoldenRatio ^ (k + 1) := by rw [pow_succ]; ring

private lemma narayana_remainder_order_two {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, u (n + 3) = u (n + 2) + u n) (n : ℕ) :
    (u (n + 2) - supergoldenCoeff u * supergoldenRatio ^ (n + 2)) +
        (supergoldenRatio - 1) * (u (n + 1) - supergoldenCoeff u * supergoldenRatio ^ (n + 1)) +
        supergoldenRatio⁻¹ * (u n - supergoldenCoeff u * supergoldenRatio ^ n) = 0 := by
  have heig := narayana_eigenmode_eq hu n
  rw [← supergoldenRatio_sq_sub_self]
  linear_combination heig

private lemma narayana_remainder_complex_binet {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, u (n + 3) = u (n + 2) + u n) :
    ∃ a b : ℂ, ∀ n : ℕ,
      ((u n - supergoldenCoeff u * supergoldenRatio ^ n : ℝ) : ℂ) =
        a * Complex.supergoldenConj ^ n + b * (starRingEnd ℂ Complex.supergoldenConj) ^ n := by
  set r : ℕ → ℝ := fun n ↦ u n - supergoldenCoeff u * supergoldenRatio ^ n
  set z₁ : ℂ := Complex.supergoldenConj
  set z₂ : ℂ := starRingEnd ℂ Complex.supergoldenConj
  have hz_ne : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr Complex.supergoldenConj_ne_conj
  set a : ℂ := ((r 1 : ℂ) - z₂ * (r 0 : ℂ)) / (z₁ - z₂)
  set b : ℂ := (z₁ * (r 0 : ℂ) - (r 1 : ℂ)) / (z₁ - z₂)
  have hz₁_sq : z₁ ^ 2 + ((supergoldenRatio - 1 : ℝ) : ℂ) * z₁ +
      ((supergoldenRatio⁻¹ : ℝ) : ℂ) = 0 := Complex.supergoldenConj_sq_add
  have hz₂_sq : z₂ ^ 2 + ((supergoldenRatio - 1 : ℝ) : ℂ) * z₂ +
      ((supergoldenRatio⁻¹ : ℝ) : ℂ) = 0 := by
    simpa only [map_add, map_mul, map_pow, map_zero, Complex.conj_ofReal] using
      congrArg (starRingEnd ℂ) hz₁_sq
  have hbase0 : (r 0 : ℂ) = a * z₁ ^ 0 + b * z₂ ^ 0 := by
    simp only [a, b, pow_zero, mul_one]; field_simp [hz_ne]; ring
  have hbase1 : (r 1 : ℂ) = a * z₁ ^ 1 + b * z₂ ^ 1 := by
    simp only [a, b, pow_one]; field_simp [hz_ne]; ring
  have hpair : ∀ n : ℕ, (r n : ℂ) = a * z₁ ^ n + b * z₂ ^ n ∧
      (r (n + 1) : ℂ) = a * z₁ ^ (n + 1) + b * z₂ ^ (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨hbase0, hbase1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hrec : (r (k + 2) : ℂ) + ((supergoldenRatio - 1 : ℝ) : ℂ) * (r (k + 1) : ℂ) +
          ((supergoldenRatio⁻¹ : ℝ) : ℂ) * (r k : ℂ) = 0 := by
        exact_mod_cast narayana_remainder_order_two hu k
      rw [ih.1, ih.2] at hrec
      linear_combination hrec - a * z₁ ^ k * hz₁_sq - b * z₂ ^ k * hz₂_sq
  exact ⟨a, b, fun n ↦ (hpair n).1⟩

/-- **Quantitative Binet remainder bound** for arbitrary real solutions of the Narayana recurrence:
every sequence `u : ℕ → ℝ` with `u (n + 3) = u (n + 2) + u n` obeys
`|u n - supergoldenCoeff u * ψ ^ n| ≤ C * (1 / √ψ) ^ n` for some `C ≥ 0`. -/
theorem exists_abs_sub_supergoldenCoeff_mul_pow_le {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, u (n + 3) = u (n + 2) + u n) :
    ∃ C ≥ 0, ∀ n : ℕ,
      |u n - supergoldenCoeff u * supergoldenRatio ^ n| ≤ C * (1 / √supergoldenRatio) ^ n := by
  obtain ⟨a, b, hbinet⟩ := narayana_remainder_complex_binet hu
  refine ⟨‖a‖ + ‖b‖, by positivity, fun n ↦ ?_⟩
  rw [show |u n - supergoldenCoeff u * supergoldenRatio ^ n| =
      ‖((u n - supergoldenCoeff u * supergoldenRatio ^ n : ℝ) : ℂ)‖ by
    rw [Complex.norm_real, Real.norm_eq_abs], hbinet n]
  calc
    ‖a * Complex.supergoldenConj ^ n + b * (starRingEnd ℂ Complex.supergoldenConj) ^ n‖
        ≤ ‖a * Complex.supergoldenConj ^ n‖ +
            ‖b * (starRingEnd ℂ Complex.supergoldenConj) ^ n‖ := norm_add_le _ _
    _ = (‖a‖ + ‖b‖) * (1 / √supergoldenRatio) ^ n := by
          rw [norm_mul, norm_mul, norm_pow, norm_pow,
            Complex.norm_conj, Complex.norm_supergoldenConj]
          ring

/-- Uniform boundedness of the Binet error `|u n - supergoldenCoeff u * ψ ^ n| ≤ C` for every real
solution of `u (n + 3) = u (n + 2) + u n`. -/
theorem exists_abs_sub_supergoldenCoeff_mul_pow_le_const {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, u (n + 3) = u (n + 2) + u n) :
    ∃ C ≥ 0, ∀ n : ℕ, |u n - supergoldenCoeff u * supergoldenRatio ^ n| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_sub_supergoldenCoeff_mul_pow_le hu
  have hr_le : 1 / √supergoldenRatio ≤ 1 :=
    Complex.norm_supergoldenConj ▸ Complex.norm_supergoldenConj_lt_one.le
  refine ⟨C, hC, fun n ↦ (hbound n).trans ?_⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hr_le) hC

/-- Asymptotic convergence `u n / ψ ^ n → supergoldenCoeff u` for every real solution of the
Narayana recurrence `u (n + 3) = u (n + 2) + u n`. -/
theorem tendsto_div_supergoldenRatio_pow {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, u (n + 3) = u (n + 2) + u n) :
    Tendsto (fun n : ℕ ↦ u n / supergoldenRatio ^ n) atTop (nhds (supergoldenCoeff u)) := by
  obtain ⟨C, _, hbound⟩ := exists_abs_sub_supergoldenCoeff_mul_pow_le hu
  set ρ : ℝ := (1 / √supergoldenRatio) / supergoldenRatio
  have hρ_nonneg : 0 ≤ ρ := div_nonneg (by positivity) supergoldenRatio_pos.le
  have hρ_lt : ρ < 1 := by
    have h1 : 1 / √supergoldenRatio < 1 :=
      Complex.norm_supergoldenConj ▸ Complex.norm_supergoldenConj_lt_one
    rw [show ρ = (1 / √supergoldenRatio) / supergoldenRatio from rfl,
      div_lt_one supergoldenRatio_pos]
    exact h1.trans one_lt_supergoldenRatio
  have hzero : Tendsto (fun n : ℕ ↦ C * ρ ^ n) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt).const_mul C
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hzero
  have hψn_pos : 0 < supergoldenRatio ^ n := pow_pos supergoldenRatio_pos n
  rw [Real.norm_eq_abs, show u n / supergoldenRatio ^ n - supergoldenCoeff u =
      (u n - supergoldenCoeff u * supergoldenRatio ^ n) / supergoldenRatio ^ n by
    field_simp [hψn_pos.ne'], abs_div, abs_of_pos hψn_pos, div_le_iff₀ hψn_pos]
  have hρ_mul : ρ ^ n * supergoldenRatio ^ n = (1 / √supergoldenRatio) ^ n := by
    rw [← mul_pow, show ρ * supergoldenRatio = 1 / √supergoldenRatio from
      div_mul_cancel₀ _ supergoldenRatio_ne_zero]
  exact (hbound n).trans_eq (by rw [mul_assoc, hρ_mul])

end Real
