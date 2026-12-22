module

public import PaperLib.NumberTheory.LegendreSymbol.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

import PaperLib.NumberTheory.LegendreSymbol.KroneckerReciprocity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
import TauCeti.Algebra.QuadraticAlgebra.AlgEquiv
import TauCeti.Data.Rat.SquarefreePart
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Cotangent
import TauCeti.NumberTheory.DirichletCharacter.LValues
import TauCeti.NumberTheory.FundamentalDiscriminant
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Units

/-!
# Dirichlet's Finite Class Number Formula for Imaginary Quadratic Fields

This module proves Dirichlet's finite class number formula for imaginary quadratic fields, deduces
the logarithmic class number bound `h_K / w_K = O(√|D_K| log |D_K|)` (and `O(√d log d)` on
`ℚ(√-d)`) from `TauCeti.NumberField.classNumber_le_card_units_mul_sqrt_mul_one_add_log`,
specializes the finite formula to `QuadraticAlgebra ℚ (-(d : ℤ) : ℚ) 0` for `d ≡ 3 (mod 4)` and
prime `p ≡ 1, 3 (mod 4)`, establishes the Johnson–Mitchell quarter-interval Legendre symbol sum
formula for primes `p ≡ 3 (mod 4)`, and verifies concrete class number benchmarks at `d = 23` and
Johnson–Mitchell checks at `p = 11, 23`.

## Main declarations

* `DirichletCharacter.LFunction_fundamentalDiscriminantChar_one_of_neg`: exact finite-sum
  evaluation of `L(1, χ_D)` for any negative fundamental discriminant `D < 0`.
* `NumberField.two_mul_natAbs_discr_mul_classNumber_eq_neg_card_units_mul_sum`,
  `NumberField.classNumber_eq_neg_card_units_mul_sum_kroneckerSym`,
  `NumberField.classNumber_eq_neg_div_natAbs_discr_mul_sum_kroneckerSym`,
  `NumberField.two_mul_classNumber_div_card_units_eq_neg_sum`: Dirichlet's finite class number
  formula for arbitrary imaginary quadratic fields.
* `NumberField.classNumber_div_card_units_le_sqrt_discr_mul_log`,
  `QuadraticAlgebra.classNumber_div_card_units_neg_le`,
  `QuadraticAlgebra.classNumber_neg_le`: logarithmic class number bounds via
  `TauCeti.NumberField.classNumber_le_card_units_mul_sqrt_mul_one_add_log`.
* `Rat.not_isSquare_neg_natCast`,
  `QuadraticAlgebra.classNumber_neg_of_mod_four_eq_three`,
  `QuadraticAlgebra.classNumber_neg_prime_of_mod_four_eq_three`,
  `QuadraticAlgebra.two_mul_classNumber_div_card_units_neg_prime_three`,
  `QuadraticAlgebra.classNumber_neg_prime_of_mod_four_eq_one_eq_half_sum`,
  `QuadraticAlgebra.classNumber_neg_prime_of_mod_four_eq_one_eq_div_sum`: specializations to
  `QuadraticAlgebra ℚ (-(d : ℤ) : ℚ) 0`.
* `legendreSym.sum_Icc_eq_zero_of_mod_eight_eq_three`,
  `legendreSym.sum_Icc_eq_classNumber_of_mod_eight_eq_seven`: Johnson–Mitchell quarter-interval
  Legendre sum formulas.
* `QuadraticAlgebra.classNumber_neg_twenty_three`,
  `legendreSym.sum_Icc_eleven`, `legendreSym.sum_Icc_twenty_three`: concrete benchmark
  evaluations.

## References

* Marc Chamberland, Karl Dilcher, *Sums of the floor function related to class numbers of
  imaginary quadratic fields*, arXiv:2510.04387 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Real

/-! ### Exact evaluation of `L(1, χ_D)` for negative fundamental discriminants -/

namespace DirichletCharacter

open Complex TauCeti.Multiquadratic

private lemma cpow_half_of_neg_int {D : ℤ} (hneg : D < 0) :
    (D : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (D.natAbs : ℝ) : ℂ) * Complex.I := by
  have hm : 0 < D.natAbs := Int.natAbs_pos.mpr hneg.ne
  have hm_pos : (0 : ℝ) < D.natAbs := Nat.cast_pos.mpr hm
  have hD_eq : (D : ℂ) = (D.natAbs : ℂ) * (-1 : ℂ) := by
    have hZ : D = -(D.natAbs : ℤ) := by omega
    calc
      (D : ℂ) = ((-(D.natAbs : ℤ) : ℤ) : ℂ) := congrArg (Int.cast : ℤ → ℂ) hZ
      _ = (D.natAbs : ℂ) * (-1 : ℂ) := by rw [Int.cast_neg, Int.cast_natCast]; ring
  have hD_ne : (D : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hneg.ne
  have hlog : Complex.log (D : ℂ) = (Real.log (D.natAbs : ℝ) : ℂ) + Real.pi * I := by
    rw [hD_eq, ← Complex.ofReal_natCast, Complex.log_ofReal_mul hm_pos (by norm_num),
      Complex.log_neg_one]
  have hmul : ((Real.log (D.natAbs : ℝ) : ℂ) + Real.pi * I) * (1 / 2 : ℂ) =
      ((Real.log (D.natAbs : ℝ) * (1 / 2) : ℝ) : ℂ) + (Real.pi / 2 : ℝ) * I := by
    push_cast; ring
  rw [Complex.cpow_def_of_ne_zero hD_ne, hlog, hmul, Complex.exp_add, ← Complex.ofReal_exp,
    ← Real.rpow_def_of_pos hm_pos, ← Real.sqrt_eq_rpow]
  have hexp : Complex.exp ((Real.pi / 2 : ℝ) * I) = I := by
    simp [Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [hexp]

/-- **Dirichlet's finite-sum evaluation of `L(1, χ_D)` for a negative fundamental discriminant.**
For every negative fundamental discriminant `D < 0`,
`L(1, χ_D) = -π / (|D| * √|D|) * ∑_{j=1}^{|D|-1} j * (D / j)`. -/
theorem LFunction_fundamentalDiscriminantChar_one_of_neg
    {D : ℤ} (hD : D.IsFundamentalDiscr) (hneg : D < 0) :
    have : NeZero D.natAbs := hD.neZero_natAbs
    LFunction ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)) 1 =
      -(Real.pi : ℂ) / ((D.natAbs : ℂ) * (Real.sqrt (D.natAbs : ℝ) : ℂ)) *
        ∑ j ∈ Finset.Ico 1 D.natAbs, (j : ℂ) * (TauCeti.kroneckerSym D j : ℂ) := by
  have : NeZero D.natAbs := hD.neZero_natAbs
  let χ : DirichletCharacter ℂ D.natAbs :=
    (fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)
  have hχ_eq : χ = TauCeti.kroneckerChar ℂ D hD.modEq_four hD.ne_zero := by
    refine MulChar.ext' fun x ↦ ?_
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    rw [MulChar.ringHomComp_apply, Int.coe_castRingHom, fundamentalDiscriminantChar_intCast,
      TauCeti.kroneckerChar_intCast]
  have hodd : χ.Odd := by
    rw [Odd, MulChar.ringHomComp_apply, Int.coe_castRingHom,
      fundamentalDiscriminantChar_neg_one, Int.sign_eq_neg_one_of_neg hneg]
    norm_num
  have hχ1 : χ ≠ 1 := by
    intro h1
    rw [h1] at hodd
    exact Odd.not_even 1 hodd even_one
  have hprim : χ.IsPrimitive := by
    rw [hχ_eq]
    exact TauCeti.isPrimitive_kroneckerChar_of_isFundamentalDiscr hD
  have hquad : χ.IsQuadratic := by
    rw [hχ_eq]
    exact TauCeti.kroneckerChar_isQuadratic hD.modEq_four hD.ne_zero
  have hL := χ.two_mul_LFunction_one_eq_sum_mul_cot hodd
  have hcot := hprim.sum_inv_mul_pi_mul_cot (dvd_refl D.natAbs) hχ1
  simp only [ZMod.natCast_zmod_val, hquad.inv] at hcot
  have hL_eq : 2 * LFunction χ 1 =
      2 * (Real.pi : ℂ) * I / (D.natAbs : ℂ) *
        gaussSum χ ZMod.stdAddChar * χ.generalizedBernoulli 1 := by
    have hsum_div : (∑ a : ZMod D.natAbs, χ a / (D.natAbs : ℂ) *
          ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((a.val : ℂ) / (D.natAbs : ℂ))))) =
        (∑ a : ZMod D.natAbs, χ a *
          ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((a.val : ℂ) / (D.natAbs : ℂ))))) /
          (D.natAbs : ℂ) := by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    have hN0 : (D.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D.natAbs)
    rw [hL, hsum_div, hcot, mul_div_cancel_left₀ _ hN0]
  have hgauss : gaussSum χ ZMod.stdAddChar = (Real.sqrt (D.natAbs : ℝ) : ℂ) * I := by
    rw [hχ_eq, TauCeti.gaussSum_kroneckerChar_stdAddChar_of_isFundamentalDiscr hD,
      cpow_half_of_neg_int hneg]
  have hbern : (D.natAbs : ℂ) * χ.generalizedBernoulli 1 =
      ∑ j ∈ Finset.Ico 1 D.natAbs, (j : ℂ) * (TauCeti.kroneckerSym D j : ℂ) := by
    rw [natCast_mul_generalizedBernoulli_one_of_ne_one hχ1]
    have hrange : (∑ a : ZMod D.natAbs, χ a * (a.val : ℂ)) =
        ∑ j ∈ Finset.range D.natAbs, χ (j : ZMod D.natAbs) * (j : ℂ) := by
      have h1 := ZMod.sum_val_eq_sum_range (n := D.natAbs) (fun j ↦ χ (j : ZMod D.natAbs) * (j : ℂ))
      simpa [ZMod.natCast_zmod_val] using h1
    have hpos : 0 < D.natAbs := Int.natAbs_pos.mpr hneg.ne
    rw [hrange, ← Finset.sum_range_add_sum_Ico (fun j ↦ χ (j : ZMod D.natAbs) * (j : ℂ)) hpos,
      Finset.sum_range_one]
    simp only [Nat.cast_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MulChar.ringHomComp_apply, Int.coe_castRingHom,
      ← Int.cast_natCast (R := ZMod D.natAbs), fundamentalDiscriminantChar_intCast]
    ring
  have hN0 : (D.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D.natAbs)
  have hsq_pos : 0 < Real.sqrt (D.natAbs : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hneg.ne))
  have hsq_ne : (Real.sqrt (D.natAbs : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
  have hsq_sq : (Real.sqrt (D.natAbs : ℝ) : ℂ) ^ 2 = (D.natAbs : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hB : χ.generalizedBernoulli 1 =
      (∑ j ∈ Finset.Ico 1 D.natAbs, (j : ℂ) * (TauCeti.kroneckerSym D j : ℂ)) /
        (D.natAbs : ℂ) :=
    eq_div_of_mul_eq hN0 (by rw [mul_comm, hbern])
  rw [hgauss, hB] at hL_eq
  apply mul_left_cancel₀ (two_ne_zero' ℂ)
  change 2 * LFunction χ 1 = _
  rw [hL_eq]
  field_simp [hN0, hsq_ne]
  rw [I_sq, hsq_sq]
  ring

end DirichletCharacter

/-! ### General Dirichlet finite class number formula and logarithmic bound -/

namespace NumberField

open NumberField.InfinitePlace TauCeti.Multiquadratic

private lemma discr_lt_zero_of_isTotallyComplex {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) [IsTotallyComplex K] :
    discr K < 0 := by
  have hc : nrComplexPlaces K = 1 := by
    have := IsTotallyComplex.finrank (K := K)
    omega
  have hodd : ¬ Even (nrComplexPlaces K) := by
    rw [hc]
    decide
  rw [even_nrComplexPlaces_iff_zero_lt_discr] at hodd
  exact lt_of_le_of_ne (not_lt.mp hodd) (discr_ne_zero K)

private lemma abs_discr_eq_natAbs {K : Type*} [Field K] [NumberField K] :
    |(discr K : ℝ)| = ((discr K).natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  simp

/-- **Dirichlet's finite class number formula (cleared-denominator integer form).**
For every imaginary quadratic field `K`,
`2 * |D_K| * h_K = - w_K * ∑_{j=1}^{|D_K|-1} j * (D_K / j)`. -/
theorem two_mul_natAbs_discr_mul_classNumber_eq_neg_card_units_mul_sum
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) [IsTotallyComplex K] :
    2 * ((discr K).natAbs : ℤ) * (classNumber K : ℤ) =
      -(Nat.card (𝓞 K)ˣ : ℤ) *
        ∑ j ∈ Finset.Ico 1 (discr K).natAbs, (j : ℤ) * TauCeti.kroneckerSym (discr K) j := by
  have hDneg := discr_lt_zero_of_isTotallyComplex hK
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  have hL := DirichletCharacter.LFunction_fundamentalDiscriminantChar_one_of_neg
    (NumberField.QuadraticField.isFundamentalDiscr_discr K) hDneg
  have hcl := TauCeti.NumberField.classNumber_eq_card_units_mul_LFunction_one hK
  rw [hL, abs_discr_eq_natAbs] at hcl
  have hN0 : ((discr K).natAbs : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hDneg.ne)
  have hsq0 : (Real.sqrt ((discr K).natAbs : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hDneg.ne))).ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have habsC : ((|discr K| : ℤ) : ℂ) = ((discr K).natAbs : ℂ) := by
    have hZ : |discr K| = ((discr K).natAbs : ℤ) := Int.abs_eq_natAbs (discr K)
    exact (congrArg (Int.cast : ℤ → ℂ) hZ).trans (Int.cast_natCast _)
  have hC : ((2 * ((discr K).natAbs : ℤ) * (classNumber K : ℤ) : ℤ) : ℂ) =
      ((-(Nat.card (𝓞 K)ˣ : ℤ) *
        ∑ j ∈ Finset.Ico 1 (discr K).natAbs,
          (j : ℤ) * TauCeti.kroneckerSym (discr K) j : ℤ) : ℂ) := by
    push_cast
    rw [hcl]
    field_simp [hN0, hsq0, hpi0]
    rw [show ((|discr K| : ℤ) : ℂ) = ((discr K).natAbs : ℂ) from habsC]
    ring
  exact Int.cast_injective (α := ℂ) hC

/-- **Dirichlet's finite class number formula (rational form).**
For every imaginary quadratic field `K`,
`h_K = -(w_K / (2 * |D_K|)) * ∑_{j=1}^{|D_K|-1} j * (D_K / j)`. -/
theorem classNumber_eq_neg_card_units_mul_sum_kroneckerSym
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) [IsTotallyComplex K] :
    (classNumber K : ℚ) =
      -(Nat.card (𝓞 K)ˣ : ℚ) / (2 * ((discr K).natAbs : ℚ)) *
        ∑ j ∈ Finset.Ico 1 (discr K).natAbs,
          (j : ℚ) * (TauCeti.kroneckerSym (discr K) j : ℚ) := by
  have hZ : ((2 * ((discr K).natAbs : ℤ) * (classNumber K : ℤ) : ℤ) : ℚ) =
      ((-(Nat.card (𝓞 K)ˣ : ℤ) *
        ∑ j ∈ Finset.Ico 1 (discr K).natAbs,
          (j : ℤ) * TauCeti.kroneckerSym (discr K) j : ℤ) : ℚ) := by
    exact_mod_cast two_mul_natAbs_discr_mul_classNumber_eq_neg_card_units_mul_sum hK
  have hN0 : ((discr K).natAbs : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero K))
  have habsQ : (|discr K| : ℚ) = ((discr K).natAbs : ℚ) := by
    have hZ0 : |discr K| = ((discr K).natAbs : ℤ) := Int.abs_eq_natAbs (discr K)
    rw [show (|discr K| : ℚ) = ((|discr K| : ℤ) : ℚ) by simp [Int.cast_abs]]
    exact (congrArg (Int.cast : ℤ → ℚ) hZ0).trans (Int.cast_natCast _)
  push_cast at hZ
  rw [habsQ] at hZ
  field_simp [hN0]
  linear_combination hZ

/-- **Dirichlet's finite class number formula away from `D = -3, -4`.**
For every imaginary quadratic field `K` with `discr K ≠ -3` and `discr K ≠ -4`,
`h_K = -(1 / |D_K|) * ∑_{j=1}^{|D_K|-1} j * (D_K / j)`. -/
theorem classNumber_eq_neg_div_natAbs_discr_mul_sum_kroneckerSym
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) [IsTotallyComplex K]
    (h3 : discr K ≠ -3) (h4 : discr K ≠ -4) :
    (classNumber K : ℚ) =
      -(1 / ((discr K).natAbs : ℚ)) *
        ∑ j ∈ Finset.Ico 1 (discr K).natAbs,
          (j : ℚ) * (TauCeti.kroneckerSym (discr K) j : ℚ) := by
  rw [classNumber_eq_neg_card_units_mul_sum_kroneckerSym hK,
    TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr hK,
    ite_eq_right_iff.mpr (fun h ↦ absurd h h4), ite_eq_right_iff.mpr (fun h ↦ absurd h h3)]
  ring

/-- **Unit-weighted Dirichlet finite class number formula.** For every imaginary quadratic field `K`
(including `discr K = -3, -4`),
`2 * h_K / w_K = -(1 / |D_K|) * ∑_{j=1}^{|D_K|-1} j * (D_K / j)`. -/
theorem two_mul_classNumber_div_card_units_eq_neg_sum
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) [IsTotallyComplex K] :
    2 * (classNumber K : ℚ) / (Nat.card (𝓞 K)ˣ : ℚ) =
      -(1 / ((discr K).natAbs : ℚ)) *
        ∑ j ∈ Finset.Ico 1 (discr K).natAbs,
          (j : ℚ) * (TauCeti.kroneckerSym (discr K) j : ℚ) := by
  have hw_pos : (0 : ℚ) < Nat.card (𝓞 K)ˣ := by
    rw [TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr hK]
    split_ifs <;> norm_num
  rw [classNumber_eq_neg_card_units_mul_sum_kroneckerSym hK]
  field_simp [hw_pos.ne']

/-- **Unit-weighted logarithmic upper bound for the class number of an imaginary quadratic field.**
`h_K / w_K ≤ √|D_K| * (2 + log |D_K|) / (2π)`. -/
theorem classNumber_div_card_units_le_sqrt_discr_mul_log
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) [IsTotallyComplex K] :
    (classNumber K : ℝ) / (Nat.card (𝓞 K)ˣ : ℝ) ≤
      Real.sqrt ((discr K).natAbs : ℝ) *
        (2 + Real.log ((discr K).natAbs : ℝ)) / (2 * Real.pi) := by
  have hw_pos : (0 : ℝ) < Nat.card (𝓞 K)ˣ := by
    rw [TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr hK]
    split_ifs <;> norm_num
  have hbd := TauCeti.NumberField.classNumber_le_card_units_mul_sqrt_mul_one_add_log hK
  rw [abs_discr_eq_natAbs] at hbd
  rw [div_le_iff₀ hw_pos]
  calc
    (classNumber K : ℝ)
      ≤ (Nat.card (𝓞 K)ˣ : ℝ) * Real.sqrt ((discr K).natAbs : ℝ) *
          (1 + Real.log ((discr K).natAbs : ℝ)) / (2 * Real.pi) := hbd
    _ ≤ (Nat.card (𝓞 K)ˣ : ℝ) * Real.sqrt ((discr K).natAbs : ℝ) *
          (2 + Real.log ((discr K).natAbs : ℝ)) / (2 * Real.pi) := by gcongr; linarith
    _ = _ := by ring

end NumberField

/-! ### Specializations to `QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0` -/

namespace Rat

/-- For any positive natural number `d`, `-(d : ℚ)` is not a square. -/
theorem not_isSquare_neg_natCast {d : ℕ} (hd : 0 < d) : ¬ IsSquare (-(d : ℚ)) := by
  rintro ⟨r, hr⟩
  have hpos : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  nlinarith [sq_nonneg r]

end Rat

namespace QuadraticAlgebra

open NumberField

private lemma neg_natCast_lt_zero {d : ℕ} [NeZero d] : ((-(d : ℤ) : ℤ) : ℚ) < 0 := by
  have hd : 0 < d := NeZero.pos d
  have hZ : -(d : ℤ) < 0 := by omega
  exact_mod_cast hZ

private lemma discr_neg_natCast_of_mod_four_eq_three {d : ℕ} [NeZero d]
    (hsf : Squarefree d) (hd4 : d % 4 = 3) :
    NumberField.discr (QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0) = -(d : ℤ) := by
  have hsfZ : Squarefree (-(d : ℤ)) := by
    rw [← Int.squarefree_natAbs]
    simpa using hsf
  have hmod : (-(d : ℤ)) % 4 = 1 := by omega
  exact discr_eq_of_mod_four_eq_one hsfZ hmod

private lemma discr_neg_natCast_of_mod_four_ne_three {d : ℕ} [NeZero d]
    (hsf : Squarefree d) (hd4 : d % 4 ≠ 3) :
    NumberField.discr (QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0) = -4 * (d : ℤ) := by
  have hsfZ : Squarefree (-(d : ℤ)) := by
    rw [← Int.squarefree_natAbs]
    simpa using hsf
  have hmod : (-(d : ℤ)) % 4 ≠ 1 := by omega
  rw [discr_eq_four_mul_of_mod_four_ne_one hsfZ hmod]
  ring

/-- **Unit-weighted logarithmic class number bound for `ℚ(√(-d))`.**
For every positive natural number `d`,
`h(ℚ(√(-d))) / w(ℚ(√(-d))) ≤ √d * (2 + log (4d)) / π`. -/
theorem classNumber_div_card_units_neg_le {d : ℕ} [NeZero d] :
    (classNumber (QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0) : ℝ) /
        (Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0))ˣ : ℝ) ≤
      Real.sqrt (d : ℝ) * (2 + Real.log (4 * (d : ℝ))) / Real.pi := by
  let s : ℤ := ((d : ℤ) : ℚ).squarefreePart
  have hs : Squarefree s := Rat.squarefree_squarefreePart (by exact_mod_cast NeZero.ne d)
  obtain ⟨b, hb0, hds⟩ := Rat.exists_intCast_eq_squarefreePart_mul_sq (d : ℤ)
  have hs_pos : 0 < s := by
    have hd_pos : (0 : ℤ) < d := Int.natCast_pos.mpr (NeZero.pos d)
    have hb_sq : 0 < b ^ 2 := sq_pos_of_ne_zero hb0
    nlinarith
  let sN : ℕ := s.toNat
  have hsN_eq : (sN : ℤ) = s := Int.toNat_of_nonneg hs_pos.le
  have hsN_pos : 0 < sN := by omega
  have : NeZero sN := ⟨hsN_pos.ne'⟩
  have hsN_sf : Squarefree sN := by
    have hs_abs : s.natAbs = sN := by omega
    rw [← hs_abs]
    exact Int.squarefree_natAbs.mpr hs
  have hsN_le : sN ≤ d := by
    have hb1 : 1 ≤ b ^ 2 := by
      have habs : 1 ≤ |b| := Int.one_le_abs hb0
      nlinarith [sq_abs b]
    have h1 : (sN : ℤ) ≤ d := by nlinarith
    exact_mod_cast h1
  let e : QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0 ≃ₐ[ℚ]
      QuadraticAlgebra ℚ ((-(sN : ℤ) : ℤ) : ℚ) 0 :=
    smulOmegaEquiv (Units.mk0 (b : ℚ) (Int.cast_ne_zero.mpr hb0)) (by
      have hq : (d : ℚ) = (sN : ℚ) * (b : ℚ) ^ 2 := by
        have hZ : (d : ℤ) = (sN : ℤ) * b ^ 2 := by rw [hsN_eq, hds]
        exact_mod_cast hZ
      simp only [Units.val_mk0, Int.cast_neg, Int.cast_natCast]
      linear_combination -hq)
  have hcl_eq : classNumber (QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0) =
      classNumber (QuadraticAlgebra ℚ ((-(sN : ℤ) : ℤ) : ℚ) 0) :=
    RingEquiv.classNumber_eq e.toRingEquiv
  have hw_eq : Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0))ˣ =
      Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(sN : ℤ) : ℤ) : ℚ) 0))ˣ :=
    Nat.card_congr (Units.mapEquiv (RingOfIntegers.mapRingEquiv e.toRingEquiv).toMulEquiv)
  have hdisc_le :
      (NumberField.discr (QuadraticAlgebra ℚ ((-(sN : ℤ) : ℤ) : ℚ) 0)).natAbs ≤ 4 * d := by
    by_cases hmod : sN % 4 = 3
    · rw [discr_neg_natCast_of_mod_four_eq_three hsN_sf hmod, Int.natAbs_neg, Int.natAbs_natCast]
      omega
    · rw [discr_neg_natCast_of_mod_four_ne_three hsN_sf hmod,
        show (-4 * (sN : ℤ)).natAbs = 4 * sN by omega]
      omega
  have : IsTotallyComplex (QuadraticAlgebra ℚ ((-(sN : ℤ) : ℤ) : ℚ) 0) :=
    isTotallyComplex_iff.mpr neg_natCast_lt_zero
  have hK := finrank_eq_two ((-(sN : ℤ) : ℤ) : ℚ) 0
  have hbd := classNumber_div_card_units_le_sqrt_discr_mul_log hK
  have hd_pos_r : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hD_pos :
      (0 : ℝ) < (NumberField.discr (QuadraticAlgebra ℚ ((-(sN : ℤ) : ℤ) : ℚ) 0)).natAbs :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero _))
  have hD_le_r :
      ((NumberField.discr (QuadraticAlgebra ℚ ((-(sN : ℤ) : ℤ) : ℚ) 0)).natAbs : ℝ) ≤
        4 * (d : ℝ) := by
    exact_mod_cast hdisc_le
  have hsqrt_le :
      Real.sqrt ((NumberField.discr (QuadraticAlgebra ℚ ((-(sN : ℤ) : ℤ) : ℚ) 0)).natAbs : ℝ) ≤
        2 * Real.sqrt (d : ℝ) := by
    calc
      Real.sqrt ((NumberField.discr (QuadraticAlgebra ℚ ((-(sN : ℤ) : ℤ) : ℚ) 0)).natAbs : ℝ)
        ≤ Real.sqrt (4 * (d : ℝ)) := Real.sqrt_le_sqrt hD_le_r
      _ = 2 * Real.sqrt (d : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq zero_le_two]
  have hlog_le :
      2 + Real.log ((NumberField.discr (QuadraticAlgebra ℚ ((-(sN : ℤ) : ℤ) : ℚ) 0)).natAbs : ℝ) ≤
        2 + Real.log (4 * (d : ℝ)) :=
    add_le_add_right (Real.log_le_log hD_pos hD_le_r) 2
  have hlog_nn :
      0 ≤ 2 + Real.log
        ((NumberField.discr (QuadraticAlgebra ℚ ((-(sN : ℤ) : ℤ) : ℚ) 0)).natAbs : ℝ) := by
    have hD1 :
        (1 : ℝ) ≤ (NumberField.discr (QuadraticAlgebra ℚ ((-(sN : ℤ) : ℤ) : ℚ) 0)).natAbs := by
      exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero _)
    linarith [Real.log_nonneg hD1]
  rw [hcl_eq, hw_eq]
  calc
    (classNumber (QuadraticAlgebra ℚ ((-(sN : ℤ) : ℤ) : ℚ) 0) : ℝ) /
        (Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(sN : ℤ) : ℤ) : ℚ) 0))ˣ : ℝ)
      ≤ Real.sqrt ((NumberField.discr (QuadraticAlgebra ℚ ((-(sN : ℤ) : ℤ) : ℚ) 0)).natAbs : ℝ) *
          (2 + Real.log
            ((NumberField.discr (QuadraticAlgebra ℚ ((-(sN : ℤ) : ℤ) : ℚ) 0)).natAbs : ℝ)) /
          (2 * Real.pi) := hbd
    _ ≤ (2 * Real.sqrt (d : ℝ)) * (2 + Real.log (4 * (d : ℝ))) / (2 * Real.pi) := by gcongr
    _ = Real.sqrt (d : ℝ) * (2 + Real.log (4 * (d : ℝ))) / Real.pi := by ring

/-- **Logarithmic `O(√d log d)` class number bound for `ℚ(√(-d))`.**
For every positive natural number `d`,
`h(ℚ(√(-d))) ≤ 6 * √d * (2 + log (4d)) / π`. -/
theorem classNumber_neg_le {d : ℕ} [NeZero d] :
    (classNumber (QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0) : ℝ) ≤
      6 * Real.sqrt (d : ℝ) * (2 + Real.log (4 * (d : ℝ))) / Real.pi := by
  have : IsTotallyComplex (QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0) :=
    isTotallyComplex_iff.mpr neg_natCast_lt_zero
  have hK := finrank_eq_two ((-(d : ℤ) : ℤ) : ℚ) 0
  have hw_le : (Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0))ˣ : ℝ) ≤ 6 := by
    rw [TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr hK]
    split_ifs <;> norm_num
  have hw_pos : (0 : ℝ) < Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0))ˣ := by
    rw [TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr hK]
    split_ifs <;> norm_num
  have hbd := classNumber_div_card_units_neg_le (d := d)
  have hcl_le : (classNumber (QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0) : ℝ) ≤
      (Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0))ˣ : ℝ) *
        (Real.sqrt (d : ℝ) * (2 + Real.log (4 * (d : ℝ))) / Real.pi) := by
    rw [mul_comm]
    exact (div_le_iff₀ hw_pos).mp hbd
  have hd_pos_r : (1 : ℝ) ≤ 4 * (d : ℝ) := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
    linarith
  have hrhs_nn : 0 ≤ Real.sqrt (d : ℝ) * (2 + Real.log (4 * (d : ℝ))) / Real.pi := by
    have := Real.log_nonneg hd_pos_r
    positivity
  calc
    (classNumber (QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0) : ℝ)
      ≤ (Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0))ˣ : ℝ) *
          (Real.sqrt (d : ℝ) * (2 + Real.log (4 * (d : ℝ))) / Real.pi) := hcl_le
    _ ≤ 6 * (Real.sqrt (d : ℝ) * (2 + Real.log (4 * (d : ℝ))) / Real.pi) :=
        mul_le_mul_of_nonneg_right hw_le hrhs_nn
    _ = 6 * Real.sqrt (d : ℝ) * (2 + Real.log (4 * (d : ℝ))) / Real.pi := by ring

/-- **Dirichlet's finite class number formula for `d ≡ 3 (mod 4)`, `d > 3` squarefree.**
`h(ℚ(√(-d))) = -(1 / d) * ∑_{j=1}^{d-1} j * J(j | d)`. -/
theorem classNumber_neg_of_mod_four_eq_three {d : ℕ} [NeZero d]
    (hsf : Squarefree d) (hd4 : d % 4 = 3) (hd3 : 3 < d) :
    (classNumber (QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0) : ℚ) =
      -(1 / (d : ℚ)) * ∑ j ∈ Finset.Ico 1 d, (j : ℚ) * (jacobiSym (j : ℤ) d : ℚ) := by
  have : IsTotallyComplex (QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0) :=
    isTotallyComplex_iff.mpr neg_natCast_lt_zero
  have hK := finrank_eq_two ((-(d : ℤ) : ℤ) : ℚ) 0
  have hdisc := discr_neg_natCast_of_mod_four_eq_three hsf hd4
  have h3 : NumberField.discr (QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0) ≠ -3 := by omega
  have h4 : NumberField.discr (QuadraticAlgebra ℚ ((-(d : ℤ) : ℤ) : ℚ) 0) ≠ -4 := by omega
  have hform := classNumber_eq_neg_div_natAbs_discr_mul_sum_kroneckerSym hK h3 h4
  have hmod : (-(d : ℤ)) ≡ 1 [ZMOD 4] := by
    rw [Int.ModEq]; omega
  rw [hdisc, Int.natAbs_neg, Int.natAbs_natCast] at hform
  rw [hform]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.kroneckerSym_eq_jacobiSym_natAbs hmod (j : ℤ), Int.natAbs_neg, Int.natAbs_natCast]

/-- **Dirichlet's finite class number formula for primes `p ≡ 3 (mod 4)`, `p ≠ 3`.**
`h(ℚ(√(-p))) = -(1 / p) * ∑_{j=1}^{p-1} j * (j / p)`. -/
theorem classNumber_neg_prime_of_mod_four_eq_three {p : ℕ} [hp : Fact p.Prime] [NeZero p]
    (hp4 : p % 4 = 3) (hp3 : p ≠ 3) :
    (classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℚ) =
      -(1 / (p : ℚ)) * ∑ j ∈ Finset.Ico 1 p, (j : ℚ) * (legendreSym p j : ℚ) := by
  have hp_gt : 3 < p := by
    have := hp.out.two_le
    omega
  rw [classNumber_neg_of_mod_four_eq_three hp.out.squarefree hp4 hp_gt]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← jacobiSym.legendreSym.to_jacobiSym]

/-- **Unit-weighted Dirichlet finite class number formula for all primes `p ≡ 3 (mod 4)`
(including `p = 3`).**
`2 * h(ℚ(√(-p))) / w(ℚ(√(-p))) = -(1 / p) * ∑_{j=1}^{p-1} j * (j / p)`. -/
theorem two_mul_classNumber_div_card_units_neg_prime_three
    {p : ℕ} [hp : Fact p.Prime] [NeZero p] (hp4 : p % 4 = 3) :
    2 * (classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℚ) /
        (Nat.card (𝓞 (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0))ˣ : ℚ) =
      -(1 / (p : ℚ)) * ∑ j ∈ Finset.Ico 1 p, (j : ℚ) * (legendreSym p j : ℚ) := by
  have : IsTotallyComplex (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) :=
    isTotallyComplex_iff.mpr neg_natCast_lt_zero
  have hK := finrank_eq_two ((-(p : ℤ) : ℤ) : ℚ) 0
  have hdisc := discr_neg_natCast_of_mod_four_eq_three hp.out.squarefree hp4
  have hform := two_mul_classNumber_div_card_units_eq_neg_sum hK
  have hmod : (-(p : ℤ)) ≡ 1 [ZMOD 4] := by rw [Int.ModEq]; omega
  rw [hdisc, Int.natAbs_neg, Int.natAbs_natCast] at hform
  rw [hform]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.kroneckerSym_eq_jacobiSym_natAbs hmod (j : ℤ), Int.natAbs_neg, Int.natAbs_natCast,
    ← jacobiSym.legendreSym.to_jacobiSym]

private lemma kroneckerSym_neg_four_mul_prime_of_mod_four_eq_one {p : ℕ} [hp : Fact p.Prime]
    (hp4 : p % 4 = 1) (j : ℕ) :
    TauCeti.kroneckerSym (-4 * (p : ℤ)) (j : ℤ) =
      if Odd j then (-1 : ℤ) ^ ((j - 1) / 2) * legendreSym p (j : ℤ) else 0 := by
  by_cases hj : Odd j
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    have hp2 : p ≠ 2 := by omega
    have hj_Z : Odd (j : ℤ) := (Int.odd_natCast j).mpr hj
    have hcop2 : (2 : ℤ).gcd (j : ℤ) = 1 := by
      rw [Int.gcd_eq_natAbs_gcd_natAbs, show (2 : ℤ).natAbs = 2 from rfl, Int.natAbs_natCast,
        ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_two_left]
      exact hj
    have hsq : TauCeti.kroneckerSym (-4 * (p : ℤ)) (j : ℤ) =
        TauCeti.kroneckerSym (-(p : ℤ)) (j : ℤ) := by
      rw [show (-4 * (p : ℤ)) = -(p : ℤ) * 2 ^ 2 by ring,
        TauCeti.kroneckerSym_mul_sq two_ne_zero hcop2]
    have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.out.ne_zero
    have hneg1 : TauCeti.kroneckerSym (-1 : ℤ) (j : ℤ) = (-1 : ℤ) ^ ((j - 1) / 2) := by
      rw [TauCeti.kroneckerSym_neg_one_left_of_odd hj_Z]
      have hcast : ((j : ℤ) : ZMod 4) = ((j : ℕ) : ZMod 4) := Int.cast_natCast j
      rw [hcast, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hj)]
      obtain ⟨k, rfl⟩ := hj
      congr 1
      omega
    have hrec : TauCeti.kroneckerSym (p : ℤ) (j : ℤ) = legendreSym p (j : ℤ) := by
      rw [TauCeti.kroneckerSym_reciprocity_one_mod_four_left hp4 hj,
        TauCeti.kroneckerSym_eq_legendreSym (j : ℤ) p hp2]
    rw [hsq, show -(p : ℤ) = (-1) * (p : ℤ) by ring,
      TauCeti.kroneckerSym_mul_left (by norm_num) hp_ne, hneg1, hrec]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, TauCeti.kroneckerSym_eq_zero_iff]
    have hj2 : 2 ∣ j := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hj)
    intro h1
    have hdvd := Int.dvd_gcd (show (2 : ℤ) ∣ -4 * (p : ℤ) from ⟨-2 * p, by ring⟩)
      (Int.natCast_dvd_natCast.mpr hj2)
    rw [h1] at hdvd
    norm_num at hdvd

private lemma neg_one_pow_pred_div_two_four_mul_sub {p j : ℕ} (hp4 : p % 4 = 1) (hj : Odd j)
    (hjp : j < 4 * p) :
    (-1 : ℚ) ^ ((4 * p - j - 1) / 2) = -((-1 : ℚ) ^ ((j - 1) / 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = 4 * m + 1 := ⟨p / 4, by omega⟩
  obtain ⟨k, rfl⟩ := hj
  have h1 : (4 * (4 * m + 1) - (2 * k + 1) - 1) / 2 = 8 * m + 1 - k := by omega
  have h2 : (2 * k + 1 - 1) / 2 = k := by omega
  have hle : k ≤ 8 * m + 1 := by omega
  rw [h1, h2]
  have hadd : (8 * m + 1 - k) + k = 2 * (4 * m) + 1 := by omega
  have hprod : (-1 : ℚ) ^ (8 * m + 1 - k) * (-1 : ℚ) ^ k = -1 := by
    rw [← pow_add, hadd, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have hsq : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (-1 : ℚ) ^ (8 * m + 1 - k) = (-1 : ℚ) ^ (8 * m + 1 - k) * ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) := by
        rw [hsq, mul_one]
    _ = ((-1 : ℚ) ^ (8 * m + 1 - k) * (-1 : ℚ) ^ k) * (-1 : ℚ) ^ k := by ring
    _ = -((-1 : ℚ) ^ k) := by rw [hprod]; ring

private lemma neg_one_pow_pred_div_two_two_mul_sub {p j : ℕ} (hp4 : p % 4 = 1) (hj : Odd j)
    (hjp : j < 2 * p) :
    (-1 : ℚ) ^ ((2 * p - j - 1) / 2) = (-1 : ℚ) ^ ((j - 1) / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = 4 * m + 1 := ⟨p / 4, by omega⟩
  obtain ⟨k, rfl⟩ := hj
  have h1 : (2 * (4 * m + 1) - (2 * k + 1) - 1) / 2 = 4 * m - k := by omega
  have h2 : (2 * k + 1 - 1) / 2 = k := by omega
  have hle : k ≤ 4 * m := by omega
  rw [h1, h2]
  have hadd : (4 * m - k) + k = 2 * (2 * m) := by omega
  have hprod : (-1 : ℚ) ^ (4 * m - k) * (-1 : ℚ) ^ k = 1 := by
    rw [← pow_add, hadd, pow_mul, neg_one_sq, one_pow]
  have hsq : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination (-1 : ℚ) ^ k * hprod - (-1 : ℚ) ^ (4 * m - k) * hsq

private lemma legendreSym_sub_eq_of_mod_four_eq_one {p : ℕ} [hp : Fact p.Prime]
    (hp4 : p % 4 = 1) {c j : ℕ} (hc : p ∣ c) (hj : j ≤ c) :
    legendreSym p ((c - j : ℕ) : ℤ) = legendreSym p (j : ℤ) := by
  obtain ⟨k, rfl⟩ := hc
  have hmod : (((p * k - j : ℕ) : ℤ) : ZMod p) = ((-(j : ℤ) : ℤ) : ZMod p) := by
    rw [Nat.cast_sub hj, Nat.cast_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_sub, Int.cast_neg, Int.cast_natCast]
  have h1 : legendreSym p ((p * k - j : ℕ) : ℤ) = legendreSym p (-(j : ℤ)) := by
    simp only [legendreSym, hmod]
  rw [h1, neg_eq_neg_one_mul, legendreSym.mul, legendreSym.at_neg_one (by omega),
    ZMod.χ₄_nat_one_mod_four hp4, one_mul]

private lemma sum_filter_odd_Ico_two_mul_mul_eq {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    ∑ j ∈ (Finset.Ico 1 (2 * p)).filter Odd,
        (-1 : ℚ) ^ ((j - 1) / 2) * (j : ℚ) * (legendreSym p j : ℚ) =
      (p : ℚ) * ∑ j ∈ (Finset.Ico 1 (2 * p)).filter Odd,
        (-1 : ℚ) ^ ((j - 1) / 2) * (legendreSym p j : ℚ) := by
  set A := (Finset.Ico 1 (2 * p)).filter Odd
  have hsymm : ∑ j ∈ A, (-1 : ℚ) ^ ((j - 1) / 2) * (j : ℚ) * (legendreSym p j : ℚ) =
      ∑ j ∈ A, (-1 : ℚ) ^ ((j - 1) / 2) * ((2 * p - j : ℕ) : ℚ) * (legendreSym p j : ℚ) := by
    refine Finset.sum_bij (fun j _ ↦ 2 * p - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [A, Finset.mem_filter, Finset.mem_Ico] at hj ⊢
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · omega
      · obtain ⟨k, rfl⟩ := hj.2
        omega
      · obtain ⟨k, rfl⟩ := hj.2
        exact ⟨p - 1 - k, by omega⟩
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [A, Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂
      omega
    · intro j hj
      simp only [A, Finset.mem_filter, Finset.mem_Ico] at hj
      refine ⟨2 * p - j, ?_, by omega⟩
      simp only [A, Finset.mem_filter, Finset.mem_Ico]
      obtain ⟨k, rfl⟩ := hj.2
      exact ⟨⟨by omega, by omega⟩, ⟨p - 1 - k, by omega⟩⟩
    · intro j hj
      simp only [A, Finset.mem_filter, Finset.mem_Ico] at hj
      rw [neg_one_pow_pred_div_two_two_mul_sub hp4 hj.2 hj.1.2,
        legendreSym_sub_eq_of_mod_four_eq_one hp4 (dvd_mul_left p 2) hj.1.2.le]
      congr 2
      have hle : j ≤ 2 * p := hj.1.2.le
      exact_mod_cast (Nat.sub_sub_self hle).symm
  have h2 : 2 * ∑ j ∈ A, (-1 : ℚ) ^ ((j - 1) / 2) * (j : ℚ) * (legendreSym p j : ℚ) =
      2 * (p : ℚ) * ∑ j ∈ A, (-1 : ℚ) ^ ((j - 1) / 2) * (legendreSym p j : ℚ) := by
    calc
      2 * ∑ j ∈ A, (-1 : ℚ) ^ ((j - 1) / 2) * (j : ℚ) * (legendreSym p j : ℚ)
        = ∑ j ∈ A, (-1 : ℚ) ^ ((j - 1) / 2) * (j : ℚ) * (legendreSym p j : ℚ) +
          ∑ j ∈ A, (-1 : ℚ) ^ ((j - 1) / 2) * ((2 * p - j : ℕ) : ℚ) * (legendreSym p j : ℚ) := by
          conv_lhs => rw [two_mul]; arg 2; rw [hsymm]
      _ = ∑ j ∈ A, 2 * (p : ℚ) * ((-1 : ℚ) ^ ((j - 1) / 2) * (legendreSym p j : ℚ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [A, Finset.mem_filter, Finset.mem_Ico] at hj
          rw [Nat.cast_sub hj.1.2.le]
          push_cast
          ring
      _ = 2 * (p : ℚ) * ∑ j ∈ A, (-1 : ℚ) ^ ((j - 1) / 2) * (legendreSym p j : ℚ) := by
          rw [← Finset.mul_sum]
  linarith

/-- **Dirichlet's finite class number formula for primes `p ≡ 1 (mod 4)` (half-sum form).**
`h(ℚ(√(-p))) = (1 / 2) * ∑_{1 ≤ j < 2p, j odd} (-1)^((j - 1)/2) * (j / p)`. -/
theorem classNumber_neg_prime_of_mod_four_eq_one_eq_half_sum
    {p : ℕ} [hp : Fact p.Prime] [NeZero p] (hp4 : p % 4 = 1) :
    (classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℚ) =
      (1 / 2 : ℚ) * ∑ j ∈ (Finset.Ico 1 (2 * p)).filter Odd,
        (-1 : ℚ) ^ ((j - 1) / 2) * (legendreSym p j : ℚ) := by
  have : IsTotallyComplex (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) :=
    isTotallyComplex_iff.mpr neg_natCast_lt_zero
  have hK := finrank_eq_two ((-(p : ℤ) : ℤ) : ℚ) 0
  have hdisc := discr_neg_natCast_of_mod_four_ne_three hp.out.squarefree (by omega)
  have hp5 : 5 ≤ p := by
    have := hp.out.two_le
    omega
  have h3 : NumberField.discr (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) ≠ -3 := by omega
  have h4 : NumberField.discr (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) ≠ -4 := by omega
  have hform := classNumber_eq_neg_div_natAbs_discr_mul_sum_kroneckerSym hK h3 h4
  have hnat :
      (NumberField.discr (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0)).natAbs = 4 * p := by
    rw [hdisc]
    omega
  rw [hnat, hdisc] at hform
  have hsum_filter :
      ∑ j ∈ Finset.Ico 1 (4 * p), (j : ℚ) * (TauCeti.kroneckerSym (-4 * (p : ℤ)) j : ℚ) =
        ∑ j ∈ (Finset.Ico 1 (4 * p)).filter Odd,
          (j : ℚ) * ((-1 : ℚ) ^ ((j - 1) / 2) * (legendreSym p j : ℚ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [kroneckerSym_neg_four_mul_prime_of_mod_four_eq_one hp4 j]
    split_ifs <;> simp
  have hsplit : (Finset.Ico 1 (4 * p)).filter Odd =
      (Finset.Ico 1 (2 * p)).filter Odd ∪ (Finset.Ico (2 * p) (4 * p)).filter Odd := by
    rw [← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
  have hdisj : Disjoint ((Finset.Ico 1 (2 * p)).filter Odd)
      ((Finset.Ico (2 * p) (4 * p)).filter Odd) :=
    Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive 1 (2 * p) (4 * p))
  have hupper : ∑ j ∈ (Finset.Ico (2 * p) (4 * p)).filter Odd,
        (j : ℚ) * ((-1 : ℚ) ^ ((j - 1) / 2) * (legendreSym p j : ℚ)) =
      ∑ j ∈ (Finset.Ico 1 (2 * p)).filter Odd,
        -((4 * p - j : ℕ) : ℚ) * ((-1 : ℚ) ^ ((j - 1) / 2) * (legendreSym p j : ℚ)) := by
    refine (Finset.sum_bij (fun j _ ↦ 4 * p - j) ?_ ?_ ?_ ?_).symm
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
      obtain ⟨k, rfl⟩ := hj.2
      exact ⟨⟨by omega, by omega⟩, ⟨2 * p - 1 - k, by omega⟩⟩
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ico] at hj
      obtain ⟨k, rfl⟩ := hj.2
      refine ⟨4 * p - (2 * k + 1), ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, ⟨2 * p - 1 - k, by omega⟩⟩
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ico] at hj
      rw [neg_one_pow_pred_div_two_four_mul_sub hp4 hj.2 (by omega),
        legendreSym_sub_eq_of_mod_four_eq_one hp4 (dvd_mul_left p 4) (by omega)]
      ring
  rw [hform, hsum_filter, hsplit, Finset.sum_union hdisj, hupper, ← Finset.sum_add_distrib]
  have hcomb : ∑ j ∈ (Finset.Ico 1 (2 * p)).filter Odd,
        ((j : ℚ) * ((-1 : ℚ) ^ ((j - 1) / 2) * (legendreSym p j : ℚ)) +
          -((4 * p - j : ℕ) : ℚ) * ((-1 : ℚ) ^ ((j - 1) / 2) * (legendreSym p j : ℚ))) =
      2 * (∑ j ∈ (Finset.Ico 1 (2 * p)).filter Odd,
        (-1 : ℚ) ^ ((j - 1) / 2) * (j : ℚ) * (legendreSym p j : ℚ)) -
      4 * (p : ℚ) * (∑ j ∈ (Finset.Ico 1 (2 * p)).filter Odd,
        (-1 : ℚ) ^ ((j - 1) / 2) * (legendreSym p j : ℚ)) := by
    have heach : ∀ j ∈ (Finset.Ico 1 (2 * p)).filter Odd,
        (j : ℚ) * ((-1 : ℚ) ^ ((j - 1) / 2) * (legendreSym p j : ℚ)) +
          -((4 * p - j : ℕ) : ℚ) * ((-1 : ℚ) ^ ((j - 1) / 2) * (legendreSym p j : ℚ)) =
        2 * ((-1 : ℚ) ^ ((j - 1) / 2) * (j : ℚ) * (legendreSym p j : ℚ)) -
          4 * (p : ℚ) * ((-1 : ℚ) ^ ((j - 1) / 2) * (legendreSym p j : ℚ)) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ico] at hj
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [Finset.sum_congr rfl heach, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hcomb, sum_filter_odd_Ico_two_mul_mul_eq hp4]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  push_cast
  field_simp [hp0]
  ring

/-- **Dirichlet's finite class number formula for primes `p ≡ 1 (mod 4)` (weighted form).**
`h(ℚ(√(-p))) = (1 / (2p)) * ∑_{1 ≤ j < 2p, j odd} (-1)^((j - 1)/2) * j * (j / p)`. -/
theorem classNumber_neg_prime_of_mod_four_eq_one_eq_div_sum
    {p : ℕ} [hp : Fact p.Prime] [NeZero p] (hp4 : p % 4 = 1) :
    (classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℚ) =
      (1 / (2 * p : ℚ)) * ∑ j ∈ (Finset.Ico 1 (2 * p)).filter Odd,
        (-1 : ℚ) ^ ((j - 1) / 2) * (j : ℚ) * (legendreSym p j : ℚ) := by
  rw [classNumber_neg_prime_of_mod_four_eq_one_eq_half_sum hp4,
    sum_filter_odd_Ico_two_mul_mul_eq hp4]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  field_simp [hp0]

end QuadraticAlgebra

/-! ### Johnson–Mitchell quarter-interval Legendre sum -/

namespace legendreSym

open QuadraticAlgebra

private lemma two_mul_self_sq_eq_one {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p 2 * legendreSym p 2 = 1 := by
  rw [← sq]
  refine legendreSym.sq_one p ?_
  intro h
  have hdvd : p ∣ 2 := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.out.ne_one)

private lemma sum_Ico_half_eq {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 3) :
    (p : ℤ) * ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), legendreSym p j =
      -(2 - legendreSym p 2) * ∑ j ∈ Finset.Ico 1 p, (j : ℤ) * legendreSym p j := by
  have hp2 : p ≠ 2 := by omega
  let T : ℤ := ∑ j ∈ Finset.Ico 1 p, (j : ℤ) * legendreSym p j
  let U : ℤ := ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), legendreSym p j
  have hrefl : ∑ j ∈ Finset.Ico ((p + 1) / 2) p, legendreSym p j = -U := by
    rw [show -U = ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), -legendreSym p j by
      simp [U, Finset.sum_neg_distrib]]
    refine Finset.sum_bij (fun j _ ↦ p - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_Icc]
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_Ico] at hj₁ hj₂
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨p - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Ico] at hj
      have hmod : ((j : ℤ) : ZMod p) = -(((p - j : ℕ) : ℤ) : ZMod p) := by
        rw [Nat.cast_sub hj.2.le]
        push_cast
        simp
      have hmod' : legendreSym p (j : ℤ) = legendreSym p (-((p - j : ℕ) : ℤ)) := by
        simp only [legendreSym, hmod, Int.cast_neg, Int.cast_natCast]
      rw [hmod', neg_eq_neg_one_mul, legendreSym.mul, legendreSym.at_neg_one hp2,
        ZMod.χ₄_nat_three_mod_four hp4]
      ring
  have h2_unit : IsUnit (2 : ZMod p) := by
    rw [isUnit_iff_ne_zero]
    intro h
    have hdvd : p ∣ 2 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.out.ne_one)
  have hT_bij : T = ∑ j ∈ Finset.Ico 1 p, ((2 * j) % p : ℤ) * legendreSym p ((2 * j) % p : ℕ) := by
    refine (Finset.sum_bij (fun j _ ↦ (2 * j) % p) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro j hj
      rw [Finset.mem_Ico] at hj ⊢
      refine ⟨?_, Nat.mod_lt _ hp.out.pos⟩
      by_contra h0
      have hdvd : p ∣ 2 * j := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hp.out.dvd_mul.mp hdvd with h2 | hj_dvd
      · exact hp2 ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.out.ne_one)
      · exact absurd (Nat.le_of_dvd hj.1 hj_dvd) (by omega)
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_Ico] at hj₁ hj₂
      have hz : ((2 : ZMod p) * (j₁ : ZMod p)) = (2 : ZMod p) * (j₂ : ZMod p) := by
        have h' := congrArg (Nat.cast : ℕ → ZMod p) h
        simpa [ZMod.natCast_mod] using h'
      have hjz : (j₁ : ZMod p) = (j₂ : ZMod p) := h2_unit.mul_left_cancel hz
      have hval := congrArg ZMod.val hjz
      rwa [ZMod.val_natCast_of_lt hj₁.2, ZMod.val_natCast_of_lt hj₂.2] at hval
    · intro k hk
      rw [Finset.mem_Ico] at hk
      let j := ((h2_unit.unit⁻¹ : (ZMod p)ˣ).val * (k : ZMod p)).val
      have hj_lt : j < p := ZMod.val_lt _
      have hj_mod : (2 * j) % p = k := by
        have hmul_inv : (2 : ZMod p) * ((h2_unit.unit⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 :=
          h2_unit.mul_val_inv
        have hz : ((2 * j : ℕ) : ZMod p) = (k : ZMod p) := by
          simp only [Nat.cast_mul, Nat.cast_ofNat, j, ZMod.natCast_zmod_val, ← mul_assoc,
            hmul_inv, one_mul]
        have hval := congrArg ZMod.val hz
        rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hk.2] at hval
      have hj_pos : 1 ≤ j := by
        by_contra hj0
        have : j = 0 := by omega
        rw [this, mul_zero, Nat.zero_mod] at hj_mod
        omega
      exact ⟨j, Finset.mem_Ico.mpr ⟨hj_pos, hj_lt⟩, hj_mod⟩
  have hT_split : T = legendreSym p 2 * (2 * T + (p : ℤ) * U) := by
    calc
      T = ∑ j ∈ Finset.Ico 1 p,
            ((2 * j) % p : ℤ) * legendreSym p ((2 * j) % p : ℕ) := hT_bij
      _ = ∑ j ∈ Finset.Ico 1 p,
            (((2 * j : ℤ) - if j ≤ (p - 1) / 2 then 0 else (p : ℤ)) *
              (legendreSym p 2 * legendreSym p (j : ℤ))) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          have hmod_val : (((2 * j) % p : ℕ) : ℤ) =
              (2 * j : ℤ) - if j ≤ (p - 1) / 2 then 0 else (p : ℤ) := by
            split_ifs with hle
            · have hlt : 2 * j < p := by omega
              rw [Nat.mod_eq_of_lt hlt]
              push_cast; ring
            · have hle1 : p ≤ 2 * j := by omega
              have hlt2 : 2 * j - p < p := by omega
              rw [Nat.mod_eq_sub_mod hle1, Nat.mod_eq_of_lt hlt2, Nat.cast_sub hle1]
              push_cast; ring
          have hleg : legendreSym p ((2 * j) % p : ℕ) =
              legendreSym p 2 * legendreSym p (j : ℤ) := by
            rw [← legendreSym.mul]
            simp [legendreSym, ZMod.intCast_mod]
          rw [hleg]
          exact congrArg (· * (legendreSym p 2 * legendreSym p (j : ℤ))) hmod_val
      _ = legendreSym p 2 *
            (2 * T - (p : ℤ) * ∑ j ∈ Finset.Ico ((p + 1) / 2) p, legendreSym p j) := by
          have hsplit_sum :
              ∑ j ∈ Finset.Ico 1 p,
                (((2 * j : ℤ) - if j ≤ (p - 1) / 2 then 0 else (p : ℤ)) *
                  (legendreSym p 2 * legendreSym p (j : ℤ))) =
                legendreSym p 2 *
                  (2 * (∑ j ∈ Finset.Ico 1 p, (j : ℤ) * legendreSym p j) -
                    (p : ℤ) * ∑ j ∈ Finset.Ico 1 p,
                      if j ≤ (p - 1) / 2 then 0 else legendreSym p (j : ℤ)) := by
            have h1 : ∀ j ∈ Finset.Ico 1 p,
                ((2 * j : ℤ) - if j ≤ (p - 1) / 2 then 0 else (p : ℤ)) *
                  (legendreSym p 2 * legendreSym p (j : ℤ)) =
                legendreSym p 2 * (2 * ((j : ℤ) * legendreSym p j) -
                  (p : ℤ) * (if j ≤ (p - 1) / 2 then 0 else legendreSym p (j : ℤ))) := by
              intro j _
              split_ifs <;> ring
            rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_sub_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum]
          have hite_eq :
              ∑ j ∈ Finset.Ico 1 p, (if j ≤ (p - 1) / 2 then 0 else legendreSym p (j : ℤ)) =
                ∑ j ∈ Finset.Ico ((p + 1) / 2) p, legendreSym p (j : ℤ) := by
            rw [← Finset.sum_Ico_consecutive (fun j ↦
                if j ≤ (p - 1) / 2 then (0 : ℤ) else legendreSym p j)
              (by omega : 1 ≤ (p + 1) / 2) (by omega : (p + 1) / 2 ≤ p)]
            have hz : ∑ j ∈ Finset.Ico 1 ((p + 1) / 2),
                (if j ≤ (p - 1) / 2 then (0 : ℤ) else legendreSym p j) = 0 :=
              Finset.sum_eq_zero fun j hj ↦ by
                rw [Finset.mem_Ico] at hj
                rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : j ≤ (p - 1) / 2) h]
            rw [hz, zero_add]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_Ico] at hj
            rw [ite_eq_right_iff.mpr fun h ↦ by omega]
          rw [hsplit_sum, hite_eq]
      _ = legendreSym p 2 * (2 * T + (p : ℤ) * U) := by
          rw [hrefl]; ring
  have hmul2 := congrArg (legendreSym p 2 * ·) hT_split
  rw [← mul_assoc, two_mul_self_sq_eq_one hp2, one_mul] at hmul2
  dsimp only [T, U] at hmul2 ⊢
  calc
    (p : ℤ) * ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), legendreSym p j
      = legendreSym p 2 * ∑ j ∈ Finset.Ico 1 p, (j : ℤ) * legendreSym p j -
          2 * ∑ j ∈ Finset.Ico 1 p, (j : ℤ) * legendreSym p j := by
        linear_combination -hmul2
    _ = -(2 - legendreSym p 2) * ∑ j ∈ Finset.Ico 1 p, (j : ℤ) * legendreSym p j := by ring

private lemma two_mul_sum_Icc_quarter_eq {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 3) :
    2 * ∑ j ∈ Finset.Icc 1 ((p - 3) / 4), legendreSym p j =
      (1 + legendreSym p 2) * ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), legendreSym p j := by
  have hp2 : p ≠ 2 := by omega
  let q₁ := (p - 3) / 4
  let U := ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), legendreSym p j
  let U₁ := ∑ m ∈ Finset.Icc 1 q₁, legendreSym p m
  let U₂ := ∑ m ∈ Finset.Icc (q₁ + 1) ((p - 1) / 2), legendreSym p m
  have hU_add : U = U₁ + U₂ := by
    dsimp [U, U₁, U₂, q₁]
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
      ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_consecutive _ (by omega : 1 ≤ (p - 3) / 4 + 1) (by omega)]
  have hU_split : U = legendreSym p 2 * (U₁ - U₂) := by
    dsimp [U]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ((p - 1) / 2)) Even]
    have h_even : ∑ j ∈ (Finset.Icc 1 ((p - 1) / 2)).filter Even, legendreSym p j =
        legendreSym p 2 * U₁ := by
      rw [Finset.mul_sum]
      refine (Finset.sum_bij (fun m _ ↦ 2 * m) ?_ ?_ ?_ ?_).symm
      · intro m hm
        rw [Finset.mem_Icc] at hm
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, ⟨m, by omega⟩⟩
      · intro m₁ _ m₂ _ h; omega
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_Icc] at hj
        obtain ⟨m, rfl⟩ := hj.2
        exact ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m _
        push_cast
        rw [legendreSym.mul]
    have h_odd : ∑ j ∈ (Finset.Icc 1 ((p - 1) / 2)).filter (fun j ↦ ¬ Even j), legendreSym p j =
        -(legendreSym p 2 * U₂) := by
      rw [Finset.mul_sum, show -(∑ m ∈ Finset.Icc (q₁ + 1) ((p - 1) / 2),
          legendreSym p 2 * legendreSym p m) =
        ∑ m ∈ Finset.Icc (q₁ + 1) ((p - 1) / 2), -(legendreSym p 2 * legendreSym p m) from by
          rw [Finset.sum_neg_distrib]]
      refine (Finset.sum_bij (fun m _ ↦ p - 2 * m) ?_ ?_ ?_ ?_).symm
      · intro m hm
        rw [Finset.mem_Icc] at hm
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        intro ⟨k, hk⟩
        omega
      · intro m₁ hm₁ m₂ hm₂ h
        rw [Finset.mem_Icc] at hm₁ hm₂
        omega
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_Icc] at hj
        have hj_odd : Odd j := Nat.not_even_iff_odd.mp hj.2
        obtain ⟨k, rfl⟩ := hj_odd
        refine ⟨(p - (2 * k + 1)) / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        rw [Finset.mem_Icc] at hm
        have hmod : (((p - 2 * m : ℕ) : ℤ) : ZMod p) = -((2 * (m : ℤ) : ℤ) : ZMod p) := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          simp
        have hmod' : legendreSym p ((p - 2 * m : ℕ) : ℤ) = legendreSym p (-(2 * (m : ℤ))) := by
          simp only [legendreSym, hmod, Int.cast_neg, Int.cast_mul, Int.cast_ofNat,
            Int.cast_natCast]
        have hmul2m : legendreSym p (-(2 * (m : ℤ))) = legendreSym p (-1) *
            (legendreSym p 2 * legendreSym p (m : ℤ)) := by
          rw [neg_eq_neg_one_mul, legendreSym.mul, legendreSym.mul]
        rw [hmod', hmul2m, legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hp4]
        ring
    rw [h_even, h_odd]
    ring
  have hU_diff : legendreSym p 2 * U = U₁ - U₂ := by
    have := congrArg (legendreSym p 2 * ·) hU_split
    rw [← mul_assoc, two_mul_self_sq_eq_one hp2, one_mul] at this
    exact this
  linarith [hU_add, hU_diff]

/-- **Johnson–Mitchell quarter-interval Legendre sum (`p ≡ 3 (mod 8)`).**
For every prime `p ≡ 3 (mod 8)`,
`∑_{j=1}^{(p - 3) / 4} (j / p) = 0`. -/
theorem sum_Icc_eq_zero_of_mod_eight_eq_three {p : ℕ} [hp : Fact p.Prime]
    (hp8 : p % 8 = 3) :
    ∑ j ∈ Finset.Icc 1 ((p - 3) / 4), legendreSym p j = 0 := by
  have hp4 : p % 4 = 3 := by omega
  have hp2 : p ≠ 2 := by omega
  have h2 := two_mul_sum_Icc_quarter_eq hp4
  have hleg2 : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
    have hp_mod2 : p % 2 ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp_mod2]
    have hdisj : ¬ (p % 8 = 1 ∨ p % 8 = 7) := by omega
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hdisj
  rw [hleg2] at h2
  linarith

/-- **Johnson–Mitchell quarter-interval Legendre sum (`p ≡ 7 (mod 8)`).**
For every prime `p ≡ 7 (mod 8)`,
`∑_{j=1}^{(p - 3) / 4} (j / p) = h(ℚ(√(-p)))`. -/
theorem sum_Icc_eq_classNumber_of_mod_eight_eq_seven {p : ℕ} [hp : Fact p.Prime] [NeZero p]
    (hp8 : p % 8 = 7) :
    ∑ j ∈ Finset.Icc 1 ((p - 3) / 4), legendreSym p j =
      (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℤ) := by
  have hp4 : p % 4 = 3 := by omega
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hform : (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℚ) =
      -(1 / (p : ℚ)) * ∑ j ∈ Finset.Ico 1 p, (j : ℚ) * (legendreSym p j : ℚ) :=
    classNumber_neg_prime_of_mod_four_eq_three hp4 hp3
  have hp_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hT_q : ((∑ j ∈ Finset.Ico 1 p, (j : ℤ) * legendreSym p j : ℤ) : ℚ) =
      -((p : ℤ) : ℚ) *
        (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℚ) := by
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    rw [hform]
    field_simp [hp_q]
  have hT : ∑ j ∈ Finset.Ico 1 p, (j : ℤ) * legendreSym p j =
      -(p : ℤ) * (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℤ) := by
    exact_mod_cast hT_q
  have hU_eq := sum_Ico_half_eq hp4
  have hleg2 : legendreSym p 2 = 1 := by
    rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
    have hp_mod2 : p % 2 ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp_mod2,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hp8) h]
  rw [hleg2, hT] at hU_eq
  have hU : ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), legendreSym p j =
      (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℤ) := by
    have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.out.ne_zero
    apply mul_left_cancel₀ hpZ
    linarith
  have h2 := two_mul_sum_Icc_quarter_eq hp4
  rw [hleg2, hU] at h2
  linarith

end legendreSym

/-! ### Concrete benchmark evaluations -/

private lemma legendreSym_eq_one_of_sq {p : ℕ} [Fact p.Prime] {a : ℤ} (ha : (a : ZMod p) ≠ 0)
    (r : ZMod p) (hr : r * r = a) : legendreSym p a = 1 :=
  (legendreSym.eq_one_iff p ha).mpr ⟨r, hr.symm⟩

private lemma legendreSym_eq_neg_one_of_forall_sq_ne {p : ℕ} [Fact p.Prime] {a : ℤ}
    (h : ∀ r : ZMod p, r * r ≠ a) : legendreSym p a = -1 :=
  (legendreSym.eq_neg_one_iff p).mpr fun ⟨r, hr⟩ ↦ h r hr.symm

private lemma zmod_23_cast_three_ne : ((3 : ℤ) : ZMod 23) ≠ 0 := by decide

private lemma zmod_23_seven_sq : (7 : ZMod 23) * 7 = ((3 : ℤ) : ZMod 23) := by decide

private lemma zmod_23_cast_four_ne : ((4 : ℤ) : ZMod 23) ≠ 0 := by decide

private lemma zmod_23_two_sq : (2 : ZMod 23) * 2 = ((4 : ℤ) : ZMod 23) := by decide

private lemma zmod_23_sq_ne_five : ∀ r : ZMod 23, r * r ≠ (5 : ℤ) := by decide

namespace QuadraticAlgebra

open NumberField

/-- Benchmark at `d = 23`: `classNumber (ℚ(√(-23))) = 3`. -/
theorem classNumber_neg_twenty_three :
    classNumber (QuadraticAlgebra ℚ ((-((23 : ℕ) : ℤ) : ℤ) : ℚ) 0) = 3 := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hjm := legendreSym.sum_Icc_eq_classNumber_of_mod_eight_eq_seven (p := 23) rfl
  have h0 : Finset.Icc (1 : ℕ) ((23 - 3) / 4) = {1, 2, 3, 4, 5} := by decide
  have h1 : legendreSym 23 1 = 1 := legendreSym.at_one 23
  have h2 : legendreSym 23 2 = 1 := by
    rw [legendreSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]; norm_num
  have h3 : legendreSym 23 3 = 1 :=
    legendreSym_eq_one_of_sq (p := 23) zmod_23_cast_three_ne 7 zmod_23_seven_sq
  have h4 : legendreSym 23 4 = 1 :=
    legendreSym_eq_one_of_sq (p := 23) zmod_23_cast_four_ne 2 zmod_23_two_sq
  have h5 : legendreSym 23 5 = -1 :=
    legendreSym_eq_neg_one_of_forall_sq_ne (p := 23) zmod_23_sq_ne_five
  have hsum : ∑ j ∈ Finset.Icc (1 : ℕ) ((23 - 3) / 4), legendreSym 23 (j : ℤ) = 3 := by
    rw [h0]
    norm_num [Finset.sum_insert, h1, h2, h3, h4, h5]
  change ∑ j ∈ Finset.Icc (1 : ℕ) ((23 - 3) / 4), legendreSym 23 (j : ℤ) = _ at hjm
  rw [hsum] at hjm
  exact_mod_cast hjm.symm

end QuadraticAlgebra

namespace legendreSym

/-- Johnson–Mitchell spot check at `p = 11 ≡ 3 (mod 8)`:
`∑_{j=1}^2 (j / 11) = 0`. -/
theorem sum_Icc_eleven :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    ∑ j ∈ Finset.Icc (1 : ℕ) ((11 - 3) / 4), legendreSym 11 j = 0 := by
  intro _
  exact sum_Icc_eq_zero_of_mod_eight_eq_three (p := 11) (by decide)

/-- Johnson–Mitchell spot check at `p = 23 ≡ 7 (mod 8)`:
`∑_{j=1}^5 (j / 23) = 3`. -/
theorem sum_Icc_twenty_three :
    have : Fact (Nat.Prime 23) := ⟨by decide⟩
    ∑ j ∈ Finset.Icc (1 : ℕ) ((23 - 3) / 4), legendreSym 23 j = 3 := by
  intro _
  have hjm := sum_Icc_eq_classNumber_of_mod_eight_eq_seven (p := 23) (by decide)
  rw [QuadraticAlgebra.classNumber_neg_twenty_three] at hjm
  exact_mod_cast hjm

end legendreSym
