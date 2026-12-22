module

public import PaperLib.NumberTheory.QSeries.BorweinCubicThetaExt

import PaperLib.NumberTheory.QSeries.ThetaDissection
import PaperLib.NumberTheory.Zsqrtd.EisensteinPrimes
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Borwein Cubic Theta Identities

This module proves the characteristic-free cubic theta identities connecting Borwein's series
$a(q)$, $c_0(q)$, and Euler's pentagonal series $f_1(q)$ over every commutative ring $R$:

1. **Product identity for $c_0(q)$ (`PowerSeries.borweinCubicCZero_mul_pentagonalSeries`)**:
   $c_0(q) f_1(q) = 3 f_3(q)^3$.
2. **Cubic $3$-dissection of $f_1(q)^3$ (`PowerSeries.pentagonalSeries_cube_eq_borweinCubicA`)**:
   $f_1(q)^3 = a(q^3) f_3(q) - 3 q f_9(q)^3$, and $a(q) f_3(q) = f_1(q)^3 + 9 q f_9(q)^3$.
3. **Borwein's cubic identity (`PowerSeries.borweinCubicA_cube_mul`)**:
   $a(q)^3 f_1(q)^3 f_3(q)^3 = f_1(q)^{12} + 27 q f_3(q)^{12}$.

## Main declarations

* `PowerSeries.borweinCubicCZero_mul_pentagonalSeries`.
* `PowerSeries.dissect_three_zero_pentagonalSeries_cube`,
  `PowerSeries.dissect_three_one_pentagonalSeries_cube`,
  `PowerSeries.dissect_three_two_pentagonalSeries_cube`,
  `PowerSeries.pentagonalSeries_cube_eq_borweinCubicA`,
  `PowerSeries.borweinCubicA_mul_expand_three_pentagonalSeries`,
  `PowerSeries.borweinCubicA_cube_mul`.
-/

public section

namespace PowerSeries

open QAnalogue QuadraticAlgebra
open scoped PowerSeries.WithPiTopology

/-! ### Eisenstein Specialization and $c_0(q) f_1(q) = 3 f_3(q)^3$ -/

section EisensteinCZero

private lemma intCast_eisenstein_injective :
    Function.Injective (Int.cast : ℤ → EisensteinInt) :=
  fun _ _ h ↦ congrArg QuadraticAlgebra.re h

private lemma map_pentagonalSeries_cast {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext n; rw [coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn; simp [coeff_pentagonalSeries_pentagonal]
  · rw [coeff_pentagonalSeries_eq_zero R hn, coeff_pentagonalSeries_eq_zero S hn, map_zero]

private lemma omegaE_sq : (ω : EisensteinInt) ^ 2 = ω - 1 := EisensteinInt.omega_sq

private lemma omegaE_cube : (ω : EisensteinInt) ^ 3 = -1 := by
  ext <;> decide

private def unitOmegaE : EisensteinIntˣ where
  val := ω
  inv := -(ω ^ 2)
  val_inv := by ext <;> decide
  inv_val := by ext <;> decide

private lemma coe_unitOmegaE : (unitOmegaE : EisensteinInt) = ω := rfl

private lemma coe_inv_unitOmegaE :
    ((unitOmegaE⁻¹ : EisensteinIntˣ) : EisensteinInt) = -(ω ^ 2) := rfl

private def zetaE : EisensteinInt := -ω

private lemma zetaE_sq_add : zetaE ^ 2 + zetaE + 1 = 0 := by
  dsimp [zetaE]; ext <;> decide

private lemma zetaE_cube : zetaE ^ 3 = 1 := by
  dsimp [zetaE]; ext <;> decide

private lemma zetaE_pow_four : zetaE ^ 4 = zetaE := by
  rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, zetaE_cube, one_mul, pow_one]

private lemma zetaE_pow_three_mul (k : ℕ) : zetaE ^ (3 * k) = 1 := by
  rw [pow_mul, zetaE_cube, one_pow]

private lemma neg_one_zpow_eq_negOnePow {R : Type*} [Ring R] (k : ℤ) :
    ((((-1 : Rˣ) ^ k : Rˣ) : R)) = (k.negOnePow : R) := by
  rw [Int.negOnePow_def]
  cases k with
  | ofNat n => simp [zpow_natCast, Units.val_pow_eq_pow_val]
  | negSucc n => simp [zpow_negSucc, Units.val_pow_eq_pow_val]

private lemma unitOmegaE_zpow_three_mul (k : ℤ) :
    ((unitOmegaE ^ (3 * k) : EisensteinIntˣ) : EisensteinInt) = k.negOnePow := by
  rw [zpow_mul, show unitOmegaE ^ (3 : ℤ) = (-1 : EisensteinIntˣ) from
    Units.ext (by change (ω : EisensteinInt) ^ 3 = -1; exact omegaE_cube),
    neg_one_zpow_eq_negOnePow]

private lemma unitOmegaE_pow_three_mul_sub_two (m : ℤ) :
    ((unitOmegaE ^ (3 * m - 2) : EisensteinIntˣ) : EisensteinInt) =
      -(m.negOnePow : EisensteinInt) * ω := by
  rw [show 3 * m - 2 = 3 * m + (-2) by omega, zpow_add, Units.val_mul,
    unitOmegaE_zpow_three_mul, show unitOmegaE ^ (-2 : ℤ) = -unitOmegaE by
      rw [show (-2 : ℤ) = (-3 : ℤ) + 1 by omega, zpow_add, show unitOmegaE ^ (-3 : ℤ) = -1 by
        rw [zpow_neg, show unitOmegaE ^ (3 : ℤ) = (-1 : EisensteinIntˣ) from
          Units.ext (by change (ω : EisensteinInt) ^ 3 = -1; exact omegaE_cube), inv_neg, inv_one],
        zpow_one, neg_one_mul]]
  simp [coe_unitOmegaE]

private lemma unitOmegaE_pow_neg_three_mul_sub_one (m : ℤ) :
    ((unitOmegaE ^ (-3 * m - 1) : EisensteinIntˣ) : EisensteinInt) =
      -(m.negOnePow : EisensteinInt) * (ω ^ 2) := by
  rw [show -3 * m - 1 = 3 * (-m) + (-1) by omega, zpow_add, Units.val_mul,
    unitOmegaE_zpow_three_mul, Int.negOnePow_neg, zpow_neg_one, coe_inv_unitOmegaE]
  ring

private noncomputable def evalLaurentHom {R : Type*} [CommRing R] (u : Rˣ) :
    LaurentPolynomial R →+* R :=
  LaurentPolynomial.eval₂ (RingHom.id R) u

private lemma evalLaurentHom_C {R : Type*} [CommRing R] (u : Rˣ) (r : R) :
    evalLaurentHom u (LaurentPolynomial.C r) = r := by
  simp [evalLaurentHom]

private lemma evalLaurentHom_T {R : Type*} [CommRing R] (u : Rˣ) (k : ℤ) :
    evalLaurentHom u (LaurentPolynomial.T k) = ((u ^ k : Rˣ) : R) := by
  simp [evalLaurentHom]

private lemma two_dvd_int_mul_succ_i (r : ℤ) : 2 ∣ r * (r + 1) := by
  rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma two_dvd_s1_i (k : ℤ) : 2 ∣ (3 * k + 2) * (k + 1) := by
  rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨(3 * j + 1) * (2 * j + 1), by ring⟩
  · exact ⟨(6 * j + 5) * (j + 1), by ring⟩

private lemma two_dvd_s2_i (k : ℤ) : 2 ∣ (3 * k + 4) * (k + 1) := by
  rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨(3 * j + 2) * (2 * j + 1), by ring⟩
  · exact ⟨(6 * j + 7) * (j + 1), by ring⟩

private lemma mem_Icc_of_s1_le_i {k : ℤ} {n : ℕ} (h : (3 * k + 2) * (k + 1) / 2 ≤ (n : ℤ)) :
    k ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1) := by
  have h2 := Int.mul_ediv_cancel' (two_dvd_s1_i k)
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  rw [Finset.mem_Icc]
  constructor <;> by_contra hlt <;> nlinarith

private lemma mem_Icc_of_s2_le_i {k : ℤ} {n : ℕ} (h : (3 * k + 4) * (k + 1) / 2 ≤ (n : ℤ)) :
    k ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1) := by
  have h2 := Int.mul_ediv_cancel' (two_dvd_s2_i k)
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  rw [Finset.mem_Icc]
  constructor <;> by_contra hlt <;> nlinarith

private lemma s1_div_two_eq_iff (k : ℤ) (n : ℕ) :
    (3 * k + 2) * (k + 1) / 2 = (n : ℤ) ↔ pentagonal (k + 1) = n := by
  rw [← Int.ofNat_inj, natCast_pentagonal]
  have h2a := Int.mul_ediv_cancel' (two_dvd_s1_i k)
  have h2b := two_mul_natCast_pentagonal (k + 1)
  rw [natCast_pentagonal] at h2b
  have heq : (3 * k + 2) * (k + 1) = (k + 1) * (3 * (k + 1) - 1) := by ring
  constructor <;> intro h <;> linarith

private lemma s2_div_two_eq_iff (k : ℤ) (n : ℕ) :
    (3 * k + 4) * (k + 1) / 2 = (n : ℤ) ↔ pentagonal (-k - 1) = n := by
  rw [← Int.ofNat_inj, natCast_pentagonal]
  have h2a := Int.mul_ediv_cancel' (two_dvd_s2_i k)
  have h2b := two_mul_natCast_pentagonal (-k - 1)
  rw [natCast_pentagonal] at h2b
  have heq : (3 * k + 4) * (k + 1) = (-k - 1) * (3 * (-k - 1) - 1) := by ring
  constructor <;> intro h <;> linarith

private lemma eval_neg_one_thetaZ (R : Type*) [CommRing R] :
    map (evalLaurentHom (-1 : Rˣ)) (thetaZ R) = 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_map, map_zero]
  by_cases htri : ∃ k : ℕ, k * (k + 1) / 2 = n
  · obtain ⟨k, rfl⟩ := htri
    rw [coeff_thetaZ_eq_add_of_tri, map_add, evalLaurentHom_T, evalLaurentHom_T,
      neg_one_zpow_eq_negOnePow, neg_one_zpow_eq_negOnePow,
      show -((k : ℤ) + 1) = -((k : ℤ) + 1) by rfl, Int.negOnePow_neg, Int.negOnePow_add,
      Int.negOnePow_one, mul_neg_one, Units.val_neg, Int.cast_neg, add_neg_cancel]
  · push Not at htri
    rw [coeff_thetaZ_eq_zero_of_not_tri htri, map_zero]

private lemma eval_omega_borweinCubicS0 :
    map (evalLaurentHom unitOmegaE) (borweinCubicS0 EisensteinInt) = 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_map, borweinCubicS0_def, coeff_map, map_zero]
  by_cases hd : 3 ∣ n
  · obtain ⟨q, rfl⟩ := hd
    rw [coeff_expand_mul]
    have hhom : (evalLaurentHom unitOmegaE).comp (laurentMulPow EisensteinInt 3) =
        evalLaurentHom (-1 : EisensteinIntˣ) := by
      apply RingHom.ext; intro p
      induction p using LaurentPolynomial.induction_on' with
      | add a b ha hb => simp [map_add, ha, hb]
      | C_mul_T m r =>
        simp only [RingHom.comp_apply, map_mul, laurentMulPow_C, laurentMulPow_T,
          evalLaurentHom_C, evalLaurentHom_T]
        congr 1
        rw [mul_comm m 3, unitOmegaE_zpow_three_mul, neg_one_zpow_eq_negOnePow]
    have hcomp := congrArg (fun f : LaurentPolynomial EisensteinInt →+* EisensteinInt ↦
      f (coeff q (thetaZ EisensteinInt))) hhom
    change evalLaurentHom unitOmegaE
        (laurentMulPow EisensteinInt 3 (coeff q (thetaZ EisensteinInt))) =
      evalLaurentHom (-1 : EisensteinIntˣ) (coeff q (thetaZ EisensteinInt)) at hcomp
    rw [hcomp, ← coeff_map, eval_neg_one_thetaZ, map_zero]
  · rw [coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ hd, map_zero, map_zero]

private lemma eval_omega_borweinCubicS1_add_S2 :
    map (evalLaurentHom unitOmegaE)
        (borweinCubicS1 EisensteinInt + borweinCubicS2 EisensteinInt) =
      C (-(2 * ω - 1) : EisensteinInt) * pentagonalSeries EisensteinInt := by
  classical
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_add, map_add (coeff n), coeff_map, coeff_map, coeff_C_mul]
  have h1 : evalLaurentHom unitOmegaE (coeff n (borweinCubicS1 EisensteinInt)) =
      if h : ∃ m : ℤ, pentagonal m = n then -(h.choose.negOnePow : EisensteinInt) * ω else 0 := by
    rw [borweinCubicS1_def, coeff_mk, map_sum]
    by_cases hp : ∃ m : ℤ, pentagonal m = n
    · obtain ⟨m, hm⟩ := hp
      have hex : ∃ m : ℤ, pentagonal m = n := ⟨m, hm⟩
      rw [dite_eq_left hex]
      have hmc : hex.choose = m := pentagonal_injective (hex.choose_spec.trans hm.symm)
      rw [hmc, Finset.sum_eq_single (m - 1)]
      · have hs : (3 * (m - 1) + 2) * (m - 1 + 1) / 2 = (n : ℤ) :=
          (s1_div_two_eq_iff (m - 1) n).mpr (by simpa [sub_add_cancel] using hm)
        rw [ite_eq_left hs, evalLaurentHom_T,
          show 3 * (m - 1) + 1 = 3 * m - 2 by ring, unitOmegaE_pow_three_mul_sub_two]
      · intro k _ hkm
        by_cases hk : (3 * k + 2) * (k + 1) / 2 = (n : ℤ)
        · exfalso; apply hkm
          have hk' : pentagonal (k + 1) = pentagonal m :=
            ((s1_div_two_eq_iff k n).mp hk).trans hm.symm
          linarith [pentagonal_injective hk']
        · rw [ite_eq_right hk, map_zero]
      · intro hmem; exfalso; apply hmem
        apply mem_Icc_of_s1_le_i
        exact le_of_eq ((s1_div_two_eq_iff (m - 1) n).mpr (by simpa [sub_add_cancel] using hm))
    · rw [dite_eq_right hp]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : (3 * k + 2) * (k + 1) / 2 = (n : ℤ)
      · exact False.elim (hp ⟨k + 1, (s1_div_two_eq_iff k n).mp hk⟩)
      · rw [ite_eq_right hk, map_zero]
  have h2 : evalLaurentHom unitOmegaE (coeff n (borweinCubicS2 EisensteinInt)) =
      if h : ∃ m : ℤ, pentagonal m = n
      then -(h.choose.negOnePow : EisensteinInt) * ω ^ 2 else 0 := by
    rw [borweinCubicS2_def, coeff_mk, map_sum]
    by_cases hp : ∃ m : ℤ, pentagonal m = n
    · obtain ⟨m, hm⟩ := hp
      have hex : ∃ m : ℤ, pentagonal m = n := ⟨m, hm⟩
      rw [dite_eq_left hex]
      have hmc : hex.choose = m := pentagonal_injective (hex.choose_spec.trans hm.symm)
      rw [hmc, Finset.sum_eq_single (-m - 1)]
      · have hs : (3 * (-m - 1) + 4) * (-m - 1 + 1) / 2 = (n : ℤ) :=
          (s2_div_two_eq_iff (-m - 1) n).mpr (by simpa [show -(-m - 1) - 1 = m by ring] using hm)
        rw [ite_eq_left hs, evalLaurentHom_T,
          show 3 * (-m - 1) + 2 = -3 * m - 1 by ring, unitOmegaE_pow_neg_three_mul_sub_one]
      · intro k _ hkm
        by_cases hk : (3 * k + 4) * (k + 1) / 2 = (n : ℤ)
        · exfalso; apply hkm
          have hk' : pentagonal (-k - 1) = pentagonal m :=
            ((s2_div_two_eq_iff k n).mp hk).trans hm.symm
          linarith [pentagonal_injective hk']
        · rw [ite_eq_right hk, map_zero]
      · intro hmem; exfalso; apply hmem
        apply mem_Icc_of_s2_le_i
        exact le_of_eq ((s2_div_two_eq_iff (-m - 1) n).mpr
          (by simpa [show -(-m - 1) - 1 = m by ring] using hm))
    · rw [dite_eq_right hp]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : (3 * k + 4) * (k + 1) / 2 = (n : ℤ)
      · exact False.elim (hp ⟨-k - 1, (s2_div_two_eq_iff k n).mp hk⟩)
      · rw [ite_eq_right hk, map_zero]
  rw [h1, h2]
  by_cases hp : ∃ m : ℤ, pentagonal m = n
  · obtain ⟨m, hm⟩ := hp
    have hex : ∃ m : ℤ, pentagonal m = n := ⟨m, hm⟩
    rw [dite_eq_left hex, dite_eq_left hex]
    have hmc : hex.choose = m := pentagonal_injective (hex.choose_spec.trans hm.symm)
    rw [hmc, ← hm, coeff_pentagonalSeries_pentagonal]
    have hsum : (-(m.negOnePow : EisensteinInt) * ω) +
        (-(m.negOnePow : EisensteinInt) * ω ^ 2) =
        -(2 * ω - 1) * (m.negOnePow : EisensteinInt) := by
      rw [omegaE_sq]; ring
    exact hsum
  · rw [dite_eq_right hp, dite_eq_right hp, add_zero, coeff_pentagonalSeries_eq_zero _ hp, mul_zero]

private lemma eval_omega_thetaZ :
    map (evalLaurentHom unitOmegaE) (thetaZ EisensteinInt) =
      C (1 - ω ^ 2 : EisensteinInt) * expand 3 (NeZero.ne 3) (pentagonalSeries EisensteinInt) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_map, coeff_C_mul]
  set N : ℕ := 2 * n + 2
  set M : ℕ := 2 * n + 1
  have hN : N = M + 1 := rfl
  set E : EisensteinInt⟦X⟧ := ∏ i ∈ Finset.range M, (1 - (X : EisensteinInt⟦X⟧) ^ (i + 1))
  set P1 : EisensteinInt⟦X⟧ := ∏ i ∈ Finset.range M, (1 + C ω * (X : EisensteinInt⟦X⟧) ^ (i + 1))
  set P2 : EisensteinInt⟦X⟧ :=
    ∏ i ∈ Finset.range M, (1 + C (-((ω : EisensteinInt) ^ 2)) * (X : EisensteinInt⟦X⟧) ^ (i + 1))
  have hmE : map (evalLaurentHom unitOmegaE)
      (∏ i ∈ Finset.range N, (1 - (X : (LaurentPolynomial EisensteinInt)⟦X⟧) ^ (i + 1))) =
      E * (1 - X ^ (M + 1)) := by
    rw [hN, Finset.prod_range_succ, map_mul]
    simp only [map_prod, map_sub, map_one, map_pow, map_X, E]
  have hmP1 : map (evalLaurentHom unitOmegaE)
      (∏ i ∈ Finset.range N, (1 + C (LaurentPolynomial.T 1) *
        (X : (LaurentPolynomial EisensteinInt)⟦X⟧) ^ (i + 1))) =
      P1 * (1 + C ω * X ^ (M + 1)) := by
    rw [hN, Finset.prod_range_succ, map_mul, map_prod, map_add, map_one, map_mul,
      PowerSeries.map_C, map_pow, map_X, evalLaurentHom_T, zpow_one, coe_unitOmegaE]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_add, map_one, map_mul, PowerSeries.map_C, map_pow, map_X, evalLaurentHom_T,
      zpow_one, coe_unitOmegaE]
  have hmP2 : map (evalLaurentHom unitOmegaE)
      (∏ i ∈ Finset.range N, (1 + C (LaurentPolynomial.T (-1 : ℤ)) *
        (X : (LaurentPolynomial EisensteinInt)⟦X⟧) ^ i)) =
      (1 + C (-((ω : EisensteinInt) ^ 2))) * P2 := by
    rw [hN, Finset.prod_range_succ', pow_zero, mul_one, map_mul, mul_comm, map_add, map_one,
      PowerSeries.map_C, evalLaurentHom_T, zpow_neg_one, coe_inv_unitOmegaE]
    congr 1; rw [map_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_add, map_one, map_mul, PowerSeries.map_C, map_pow, map_X, evalLaurentHom_T,
      zpow_neg_one, coe_inv_unitOmegaE]
  have hprod_cube : E * P1 * P2 =
      ∏ i ∈ Finset.range M, (1 - (X : EisensteinInt⟦X⟧) ^ (3 * (i + 1))) := by
    dsimp [E, P1, P2]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hfac : ∀ t : EisensteinInt⟦X⟧,
        (1 - t) * (1 + C ω * t) * (1 + C (-((ω : EisensteinInt) ^ 2)) * t) = 1 - t ^ 3 :=
      fun t ↦ by
        have h1 : C (ω : EisensteinInt) + C (-((ω : EisensteinInt) ^ 2)) =
            (1 : EisensteinInt⟦X⟧) := by
          rw [← map_add, show (ω : EisensteinInt) + -((ω : EisensteinInt) ^ 2) = 1 by
            ext <;> decide, map_one]
        have h2 : C (ω : EisensteinInt) * C (-((ω : EisensteinInt) ^ 2)) =
            (1 : EisensteinInt⟦X⟧) := by
          rw [← map_mul, show (ω : EisensteinInt) * -((ω : EisensteinInt) ^ 2) = 1 by
            ext <;> decide, map_one]
        calc (1 - t) * (1 + C ω * t) * (1 + C (-((ω : EisensteinInt) ^ 2)) * t)
            = (1 - t) * (1 + (C ω + C (-((ω : EisensteinInt) ^ 2))) * t +
                (C ω * C (-((ω : EisensteinInt) ^ 2))) * t ^ 2) := by ring
          _ = (1 - t) * (1 + t + t ^ 2) := by rw [h1, h2]; ring
          _ = 1 - t ^ 3 := by ring
    rw [hfac, ← pow_mul, mul_comm (i + 1) 3]
  have hdiv1 : (X : EisensteinInt⟦X⟧) ^ (n + 1) ∣
      (E * (1 - X ^ (M + 1))) * (P1 * (1 + C ω * X ^ (M + 1))) *
        ((1 + C (-((ω : EisensteinInt) ^ 2))) * P2) -
        (1 + C (-((ω : EisensteinInt) ^ 2))) * (E * P1 * P2) := by
    rw [show (E * (1 - X ^ (M + 1))) * (P1 * (1 + C ω * X ^ (M + 1))) *
        ((1 + C (-((ω : EisensteinInt) ^ 2))) * P2) -
        (1 + C (-((ω : EisensteinInt) ^ 2))) * (E * P1 * P2) =
        (1 + C (-((ω : EisensteinInt) ^ 2))) * (E * P1 * P2) *
          (X ^ (M + 1) * (C ω - 1 - C ω * X ^ (M + 1))) by ring]
    exact dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (pow_dvd_pow (X : EisensteinInt⟦X⟧) (by omega)) _) _
  have hdiv2 : (X : EisensteinInt⟦X⟧) ^ (n + 1) ∣
      expand 3 (NeZero.ne 3) (pentagonalSeries EisensteinInt) -
        ∏ i ∈ Finset.range M, (1 - (X : EisensteinInt⟦X⟧) ^ (3 * (i + 1))) := by
    let : TopologicalSpace EisensteinInt := ⊥
    have : DiscreteTopology EisensteinInt := ⟨rfl⟩
    rw [expand_pentagonalSeries_eq_tprod]
    have hP := WithPiTopology.hasProd_of_X_pow_dvd_sub_one
      (g := fun i : ℕ ↦ 1 - (X : EisensteinInt⟦X⟧) ^ (3 * (i + 1)))
      (fun d ↦ Finset.range (d + 1)) fun d i hi ↦ by
        rw [sub_sub_cancel_left]
        refine dvd_neg.mpr (pow_dvd_pow (X : EisensteinInt⟦X⟧) ?_)
        have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega
    rw [X_pow_dvd_iff]; intro k hk
    rw [map_sub, hP.tprod_eq, coeff_mk, sub_eq_zero]
    refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (by omega : k + 1 ≤ M)) fun i hi ↦ ?_).symm
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
    rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (pow_dvd_pow (X : EisensteinInt⟦X⟧) (by omega))
  have hc1 := X_pow_dvd_iff.mp hdiv1 n (Nat.lt_succ_self n)
  have hc2 := X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hdiv2 (1 + C (-((ω : EisensteinInt) ^ 2))))
    n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at hc1
  rw [mul_sub, map_sub, sub_eq_zero] at hc2
  rw [thetaZ_eq_prod_trunc (R := EisensteinInt) (n := n) (N := N) le_rfl, ← coeff_map,
    map_mul (map (evalLaurentHom unitOmegaE)), map_mul (map (evalLaurentHom unitOmegaE)),
    hmE, hmP1, hmP2, hc1, hprod_cube, ← hc2]
  have hconst : (1 + C (-((ω : EisensteinInt) ^ 2)) : EisensteinInt⟦X⟧) =
      C (1 - (ω : EisensteinInt) ^ 2) := by
    rw [← map_one C, ← map_add, ← sub_eq_add_neg]
  rw [hconst, coeff_C_mul]

/-- **Product identity for $c_0(q)$**: over any commutative ring $R$,
$c_0(q) f_1(q) = 3 f_3(q)^3$. -/
theorem borweinCubicCZero_mul_pentagonalSeries (R : Type*) [CommRing R] :
    borweinCubicCZero R * pentagonalSeries R =
      3 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 := by
  have hint : borweinCubicCZero ℤ * pentagonalSeries ℤ =
      3 * expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 3 := by
    refine map_injective (Int.castRingHom EisensteinInt) intCast_eisenstein_injective ?_
    simp only [map_mul, map_pow, map_ofNat, map_borweinCubicCZero, map_expand,
      map_pentagonalSeries_cast]
    have hcube := congrArg (map (evalLaurentHom unitOmegaE)) (thetaZ_cube_eq EisensteinInt)
    rw [map_pow, map_add, map_mul, map_mul, eval_omega_thetaZ, eval_omega_borweinCubicS0,
      mul_zero, zero_add, eval_omega_borweinCubicS1_add_S2] at hcube
    have hmapA : map (evalLaurentHom unitOmegaE)
        (map LaurentPolynomial.C (borweinCubicCZero EisensteinInt)) =
        borweinCubicCZero EisensteinInt := by
      refine PowerSeries.ext fun n ↦ ?_
      rw [coeff_map, coeff_map, evalLaurentHom_C]
    have hpow3 : (1 - (ω : EisensteinInt) ^ 2) ^ 3 = -3 * (2 * ω - 1) := by ext <;> decide
    rw [hmapA, mul_pow, ← map_pow C, hpow3, map_mul, map_neg, map_ofNat,
      show (C (-(2 * ω - 1) : EisensteinInt) : EisensteinInt⟦X⟧) = -C (2 * ω - 1) by
        rw [map_neg]] at hcube
    have hdiff : C (2 * (ω : EisensteinInt) - 1) *
        (borweinCubicCZero EisensteinInt * pentagonalSeries EisensteinInt -
          3 * expand 3 (NeZero.ne 3) (pentagonalSeries EisensteinInt) ^ 3) = 0 := by
      linear_combination hcube
    have hnz : (C (2 * (ω : EisensteinInt) - 1) : EisensteinInt⟦X⟧) ≠ 0 := by
      intro h0
      have hc := congrArg (constantCoeff (R := EisensteinInt)) h0
      rw [constantCoeff_C, map_zero] at hc
      have him := congrArg QuadraticAlgebra.im hc
      simp at him
    let := EisensteinInt.isDomain
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hnz)
  have hmap := congrArg (map (Int.castRingHom R)) hint
  simpa only [map_mul, map_pow, map_ofNat, map_borweinCubicCZero, map_expand,
    map_pentagonalSeries_cast] using hmap

end EisensteinCZero

/-! ### Formal $z$-Derivative, Cubic $3$-Dissection of $f_1^3$, and Borwein's $a^3 = b^3 + c^3$ -/

section CubicIdentities

private lemma laurent_coeff_finset_sum_i {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → LaurentPolynomial R) (m : ℤ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      add_apply, ih]

private noncomputable def laurentDeriv {R : Type*} [CommRing R] (p : LaurentPolynomial R) :
    LaurentPolynomial R :=
  ∑ r ∈ p.coeff.support, LaurentPolynomial.C ((r : R) * p.coeff r) * LaurentPolynomial.T r

private lemma coeff_laurentDeriv {R : Type*} [CommRing R] (p : LaurentPolynomial R) (m : ℤ) :
    (laurentDeriv p).coeff m = (m : R) * p.coeff m := by
  rw [laurentDeriv, laurent_coeff_finset_sum_i]
  by_cases hm : m ∈ p.coeff.support
  · rw [Finset.sum_eq_single m]
    · rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply, ite_eq_left rfl, mul_one]
    · intro r _ hrm
      rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply, ite_eq_right hrm.symm, mul_zero]
    · intro h; exact False.elim (h hm)
  · have h0 : p.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
    rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hne : m ≠ r := fun heq ↦ hm (heq ▸ hr)
    rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply, ite_eq_right hne, mul_zero]

private lemma support_laurentDeriv_subset {R : Type*} [CommRing R] (p : LaurentPolynomial R) :
    (laurentDeriv p).coeff.support ⊆ p.coeff.support := by
  intro m hm
  rw [Finsupp.mem_support_iff, coeff_laurentDeriv] at hm
  rw [Finsupp.mem_support_iff]
  intro h0; apply hm; rw [h0, mul_zero]

private lemma laurentDeriv_zero {R : Type*} [CommRing R] :
    laurentDeriv (0 : LaurentPolynomial R) = 0 := by
  apply LaurentPolynomial.ext; intro m; simp [coeff_laurentDeriv]

private lemma laurentDeriv_add {R : Type*} [CommRing R] (p q : LaurentPolynomial R) :
    laurentDeriv (p + q) = laurentDeriv p + laurentDeriv q := by
  apply LaurentPolynomial.ext; intro m
  simp [coeff_laurentDeriv, AddMonoidAlgebra.coeff_add, mul_add]

private lemma laurentDeriv_finset_sum {ι R : Type*} [CommRing R] (s : Finset ι)
    (f : ι → LaurentPolynomial R) :
    laurentDeriv (∑ i ∈ s, f i) = ∑ i ∈ s, laurentDeriv (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laurentDeriv_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, laurentDeriv_add, ih]

private lemma laurentDeriv_C_mul {R : Type*} [CommRing R] (c : R) (p : LaurentPolynomial R) :
    laurentDeriv (LaurentPolynomial.C c * p) = LaurentPolynomial.C c * laurentDeriv p := by
  apply LaurentPolynomial.ext; intro m
  rw [coeff_laurentDeriv, LaurentPolynomial.coeff_C_mul, LaurentPolynomial.coeff_C_mul,
    coeff_laurentDeriv]
  ring

private lemma laurentDeriv_mul {R : Type*} [CommRing R] (p q : LaurentPolynomial R) :
    laurentDeriv (p * q) = laurentDeriv p * q + p * laurentDeriv q := by
  apply LaurentPolynomial.ext; intro m
  rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_laurentDeriv]
  simp_rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  have hL : (∑ a ∈ (laurentDeriv p).coeff.support, ∑ b ∈ q.coeff.support,
      if a + b = m then (laurentDeriv p).coeff a * q.coeff b else 0) =
      ∑ a ∈ p.coeff.support, ∑ b ∈ q.coeff.support,
        if a + b = m then (a : R) * p.coeff a * q.coeff b else 0 := by
    rw [Finset.sum_subset (support_laurentDeriv_subset p) fun a _ ha ↦
      Finset.sum_eq_zero fun b _ ↦ by
        split_ifs <;> [simp [Finsupp.notMem_support_iff.mp ha]; rfl]]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [coeff_laurentDeriv]
  have hR : (∑ a ∈ p.coeff.support, ∑ b ∈ (laurentDeriv q).coeff.support,
      if a + b = m then p.coeff a * (laurentDeriv q).coeff b else 0) =
      ∑ a ∈ p.coeff.support, ∑ b ∈ q.coeff.support,
        if a + b = m then p.coeff a * ((b : R) * q.coeff b) else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_subset (support_laurentDeriv_subset q) fun b _ hb ↦ by
      split_ifs <;> [simp [Finsupp.notMem_support_iff.mp hb]; rfl]]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [coeff_laurentDeriv]
  rw [hL, hR, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs with hab
  · subst hab; push_cast; ring
  · simp

private lemma laurentDeriv_T {R : Type*} [CommRing R] (k : ℤ) :
    laurentDeriv (LaurentPolynomial.T k : LaurentPolynomial R) =
      LaurentPolynomial.C (k : R) * LaurentPolynomial.T k := by
  apply LaurentPolynomial.ext; intro m
  rw [coeff_laurentDeriv, LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply]
  split_ifs with h
  · subst h; ring
  · simp

private noncomputable def derivZ {R : Type*} [CommRing R] (f : (LaurentPolynomial R)⟦X⟧) :
    (LaurentPolynomial R)⟦X⟧ :=
  mk fun n ↦ laurentDeriv (coeff n f)

private lemma coeff_derivZ {R : Type*} [CommRing R] (f : (LaurentPolynomial R)⟦X⟧) (n : ℕ) :
    coeff n (derivZ f) = laurentDeriv (coeff n f) := coeff_mk n _

private lemma derivZ_add {R : Type*} [CommRing R] (f g : (LaurentPolynomial R)⟦X⟧) :
    derivZ (f + g) = derivZ f + derivZ g := by
  refine PowerSeries.ext fun n ↦ ?_
  simp [coeff_derivZ, laurentDeriv_add]

private lemma derivZ_mul {R : Type*} [CommRing R] (f g : (LaurentPolynomial R)⟦X⟧) :
    derivZ (f * g) = derivZ f * g + f * derivZ g := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_add, coeff_derivZ, coeff_mul, coeff_mul, coeff_mul, ← Finset.sum_add_distrib,
    laurentDeriv_finset_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [laurentDeriv_mul, coeff_derivZ, coeff_derivZ]

private lemma derivZ_map_C_mul {R : Type*} [CommRing R] (c : R⟦X⟧)
    (f : (LaurentPolynomial R)⟦X⟧) :
    derivZ (map LaurentPolynomial.C c * f) = map LaurentPolynomial.C c * derivZ f := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_derivZ, coeff_mul, coeff_mul, laurentDeriv_finset_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coeff_map, laurentDeriv_C_mul, coeff_derivZ]

private lemma derivZ_pow_three {R : Type*} [CommRing R] (f : (LaurentPolynomial R)⟦X⟧) :
    derivZ (f ^ 3) = 3 * f ^ 2 * derivZ f := by
  rw [show f ^ 3 = f * (f * f) by ring, derivZ_mul, derivZ_mul]; ring

private lemma two_mul_nat_tri_i (j : ℕ) : 2 * (j * (j + 1) / 2) = j * (j + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self j))

private lemma nat_tri_inj_i {j₁ j₂ : ℕ} (h : j₁ * (j₁ + 1) / 2 = j₂ * (j₂ + 1) / 2) : j₁ = j₂ := by
  have h1 := two_mul_nat_tri_i j₁; have h2 := two_mul_nat_tri_i j₂; nlinarith

private lemma neg_one_pow_three_mul (k : ℕ) : (-1 : ℤ) ^ (3 * k) = (-1) ^ k := by
  rw [show 3 * k = 2 * k + k by omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma neg_one_pow_three_mul_add_two (k : ℕ) : (-1 : ℤ) ^ (3 * k + 2) = (-1) ^ k := by
  rw [show 3 * k + 2 = 2 * (k + 1) + k by omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma tri_mod_three_of_eq_three_mul_add_one {r n : ℕ}
    (hr : r * (r + 1) / 2 = 3 * n + 1) : r % 3 = 1 := by
  have h2 := two_mul_nat_tri_i r
  have hmul : r * (r + 1) = 6 * n + 2 := by omega
  have hmod : (r * (r + 1)) % 3 = 2 := by omega
  rw [Nat.mul_mod, Nat.add_mod] at hmod
  have hlt : r % 3 < 3 := Nat.mod_lt r (by decide)
  interval_cases h : r % 3 <;> simp_all

private lemma tri_ne_three_mul_add_two (r n : ℕ) : r * (r + 1) / 2 ≠ 3 * n + 2 := by
  intro hr
  have h2 := two_mul_nat_tri_i r
  have hmul : r * (r + 1) = 6 * n + 4 := by omega
  have hmod : (r * (r + 1)) % 3 = 1 := by omega
  rw [Nat.mul_mod, Nat.add_mod] at hmod
  have hlt : r % 3 < 3 := Nat.mod_lt r (by decide)
  interval_cases h : r % 3 <;> simp_all

private lemma eval_neg_one_derivZ_borweinCubicS0 :
    map (evalLaurentHom (-1 : ℤˣ)) (derivZ (borweinCubicS0 ℤ)) =
      3 * expand 3 (NeZero.ne 3) (pentagonalSeries ℤ ^ 3) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_map, coeff_derivZ, ← map_ofNat (C : ℤ →+* ℤ⟦X⟧) 3, coeff_C_mul]
  by_cases hd : 3 ∣ n
  · obtain ⟨q, rfl⟩ := hd
    rw [coeff_expand_mul]
    by_cases htri : ∃ k : ℕ, k * (k + 1) / 2 = q
    · obtain ⟨k, rfl⟩ := htri
      have hS0 : coeff (3 * (k * (k + 1) / 2)) (borweinCubicS0 ℤ) =
          LaurentPolynomial.T (3 * (k : ℤ)) + LaurentPolynomial.T (3 * (-((k : ℤ) + 1))) := by
        rw [borweinCubicS0_def, coeff_map, coeff_expand_mul, coeff_thetaZ_eq_add_of_tri,
          map_add, laurentMulPow_T, laurentMulPow_T, mul_comm (k : ℤ) 3,
          mul_comm (-((k : ℤ) + 1)) 3]
      rw [hS0, laurentDeriv_add, laurentDeriv_T, laurentDeriv_T, map_add, map_mul, map_mul,
        evalLaurentHom_C, evalLaurentHom_C, evalLaurentHom_T, evalLaurentHom_T,
        neg_one_zpow_eq_negOnePow, neg_one_zpow_eq_negOnePow,
        show (3 * (k : ℤ)).negOnePow = (k : ℤ).negOnePow by
          rw [show 3 * (k : ℤ) = 2 * k + k by ring, Int.negOnePow_add, Int.negOnePow_two_mul,
            one_mul],
        show (3 * (-((k : ℤ) + 1))).negOnePow = -(k : ℤ).negOnePow by
          rw [show 3 * (-((k : ℤ) + 1)) = -(3 * (k : ℤ) + 3) by ring, Int.negOnePow_neg,
            show 3 * (k : ℤ) + 3 = 2 * (k + 1) + (k + 1) by ring, Int.negOnePow_add,
            Int.negOnePow_two_mul, one_mul, Int.negOnePow_add, Int.negOnePow_one, mul_neg_one]]
      rw [pentagonalSeries_cube_eq_sum]
      have hkle : k ≤ k * (k + 1) / 2 := by
        have := two_mul_nat_tri_i k; rcases k with _ | _ <;> [simp; nlinarith]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ ite_eq_right (fun h ↦ hjk (nat_tri_inj_i h)))
          (fun h ↦ False.elim (h (Finset.mem_range.mpr (by omega)))),
        ite_eq_left rfl, Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val,
        Units.val_neg, Units.val_one, Units.val_neg]
      push_cast; ring
    · push Not at htri
      have hS0 : coeff (3 * q) (borweinCubicS0 ℤ) = 0 := by
        rw [borweinCubicS0_def, coeff_map, coeff_expand_mul, coeff_thetaZ_eq_zero_of_not_tri htri,
          map_zero]
      rw [hS0, laurentDeriv_zero, map_zero, pentagonalSeries_cube_eq_sum]
      have hzero : (∑ k ∈ Finset.range (q + 1),
          if k * (k + 1) / 2 = q then (-1 : ℤ) ^ k * ↑(2 * k + 1) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ ite_eq_right (fun h ↦ htri k h)
      rw [hzero, mul_zero]
  · rw [coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ hd, mul_zero]
    have hS0 : coeff n (borweinCubicS0 ℤ) = 0 := by
      rw [borweinCubicS0_def, coeff_map, coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ hd, map_zero]
    rw [hS0, laurentDeriv_zero, map_zero]

private lemma neg_one_pow_three_mul_sub_two (m : ℤ) :
    (3 * m - 2).negOnePow = m.negOnePow := by
  rw [show 3 * m - 2 = 2 * (m - 1) + m by ring, Int.negOnePow_add, Int.negOnePow_two_mul,
    one_mul]

private lemma neg_one_pow_neg_three_mul_sub_one (m : ℤ) :
    (-3 * m - 1).negOnePow = -m.negOnePow := by
  rw [show -3 * m - 1 = 2 * (-2 * m) + (m - 1) by ring, Int.negOnePow_add,
    Int.negOnePow_two_mul, one_mul, show m - 1 = m + (-1) by ring, Int.negOnePow_add,
    Int.negOnePow_neg, Int.negOnePow_one, mul_neg_one]

private lemma eval_neg_one_derivZ_borweinCubicS1_add_S2 :
    map (evalLaurentHom (-1 : ℤˣ)) (derivZ (borweinCubicS1 ℤ + borweinCubicS2 ℤ)) =
      -(dissect 3 0 (pentagonalSeries ℤ ^ 3)) := by
  classical
  refine PowerSeries.ext fun n ↦ ?_
  rw [derivZ_add, map_add, map_add (coeff n), coeff_map, coeff_map, coeff_derivZ, coeff_derivZ,
    map_neg, coeff_dissect, add_zero, pentagonalSeries_cube_eq_sum]
  have h1 : evalLaurentHom (-1 : ℤˣ) (laurentDeriv (coeff n (borweinCubicS1 ℤ))) =
      if h : ∃ m : ℤ, pentagonal m = n then (3 * h.choose - 2) * h.choose.negOnePow else 0 := by
    rw [borweinCubicS1_def, coeff_mk, laurentDeriv_finset_sum, map_sum]
    by_cases hp : ∃ m : ℤ, pentagonal m = n
    · obtain ⟨m, hm⟩ := hp
      have hex : ∃ m : ℤ, pentagonal m = n := ⟨m, hm⟩
      rw [dite_eq_left hex]
      have hmc : hex.choose = m := pentagonal_injective (hex.choose_spec.trans hm.symm)
      rw [hmc, Finset.sum_eq_single (m - 1)]
      · have hs : (3 * (m - 1) + 2) * (m - 1 + 1) / 2 = (n : ℤ) :=
          (s1_div_two_eq_iff (m - 1) n).mpr (by simpa [sub_add_cancel] using hm)
        rw [ite_eq_left hs, laurentDeriv_T, map_mul, evalLaurentHom_C,
          evalLaurentHom_T, neg_one_zpow_eq_negOnePow, show 3 * (m - 1) + 1 = 3 * m - 2 by ring,
          neg_one_pow_three_mul_sub_two]
        simp only [Int.cast_id]
      · intro k _ hkm
        split_ifs with hk
        · exfalso; apply hkm
          have hk' : pentagonal (k + 1) = pentagonal m :=
            ((s1_div_two_eq_iff k n).mp hk).trans hm.symm
          linarith [pentagonal_injective hk']
        · simp [laurentDeriv_zero]
      · intro hmem; exfalso; apply hmem
        apply mem_Icc_of_s1_le_i
        exact le_of_eq ((s1_div_two_eq_iff (m - 1) n).mpr (by simpa [sub_add_cancel] using hm))
    · rw [dite_eq_right hp]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hk
      · exact False.elim (hp ⟨k + 1, (s1_div_two_eq_iff k n).mp hk⟩)
      · simp [laurentDeriv_zero]
  have h2 : evalLaurentHom (-1 : ℤˣ) (laurentDeriv (coeff n (borweinCubicS2 ℤ))) =
      if h : ∃ m : ℤ, pentagonal m = n then (3 * h.choose + 1) * h.choose.negOnePow else 0 := by
    rw [borweinCubicS2_def, coeff_mk, laurentDeriv_finset_sum, map_sum]
    by_cases hp : ∃ m : ℤ, pentagonal m = n
    · obtain ⟨m, hm⟩ := hp
      have hex : ∃ m : ℤ, pentagonal m = n := ⟨m, hm⟩
      rw [dite_eq_left hex]
      have hmc : hex.choose = m := pentagonal_injective (hex.choose_spec.trans hm.symm)
      rw [hmc, Finset.sum_eq_single (-m - 1)]
      · have hs : (3 * (-m - 1) + 4) * (-m - 1 + 1) / 2 = (n : ℤ) :=
          (s2_div_two_eq_iff (-m - 1) n).mpr (by simpa [show -(-m - 1) - 1 = m by ring] using hm)
        rw [ite_eq_left hs, laurentDeriv_T, map_mul, evalLaurentHom_C,
          evalLaurentHom_T, neg_one_zpow_eq_negOnePow, show 3 * (-m - 1) + 2 = -3 * m - 1 by ring,
          neg_one_pow_neg_three_mul_sub_one]
        rw [Units.val_neg]; simp only [Int.cast_id]
        ring
      · intro k _ hkm
        split_ifs with hk
        · exfalso; apply hkm
          have hk' : pentagonal (-k - 1) = pentagonal m :=
            ((s2_div_two_eq_iff k n).mp hk).trans hm.symm
          linarith [pentagonal_injective hk']
        · simp [laurentDeriv_zero]
      · intro hmem; exfalso; apply hmem
        apply mem_Icc_of_s2_le_i
        exact le_of_eq ((s2_div_two_eq_iff (-m - 1) n).mpr
          (by simpa [show -(-m - 1) - 1 = m by ring] using hm))
    · rw [dite_eq_right hp]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hk
      · exact False.elim (hp ⟨-k - 1, (s2_div_two_eq_iff k n).mp hk⟩)
      · simp [laurentDeriv_zero]
  rw [h1, h2]
  by_cases hp : ∃ m : ℤ, pentagonal m = n
  · obtain ⟨m, hm⟩ := hp
    have hex : ∃ m : ℤ, pentagonal m = n := ⟨m, hm⟩
    rw [dite_eq_left hex, dite_eq_left hex]
    have hmc : hex.choose = m := pentagonal_injective (hex.choose_spec.trans hm.symm)
    rw [hmc]
    have hex_r : ∃ r : ℕ, r * (r + 1) / 2 = 3 * n ∧
        -(6 * m - 1) * m.negOnePow = (-1 : ℤ) ^ r * ↑(2 * r + 1) := by
      rcases le_or_gt m 0 with hm0 | hm0
      · set k : ℕ := (-m).toNat
        have hmk : m = -(k : ℤ) := by omega
        refine ⟨3 * k, ?_, ?_⟩
        · have h2p := two_mul_natCast_pentagonal_neg k
          have h2r := two_mul_nat_tri_i (3 * k)
          rw [← hmk, hm] at h2p
          have hmul : (3 * k) * (3 * k + 1) = 6 * n := by
            have h2p' : 3 * ((k : ℤ) * (3 * k + 1)) = 6 * n := by linarith
            have hmulz : (3 * (k : ℤ)) * (3 * k + 1) = 6 * n := by linarith
            exact_mod_cast hmulz
          omega
        · rw [hmk, Int.negOnePow_neg, Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val,
            Units.val_neg, Units.val_one, neg_one_pow_three_mul]
          push_cast; ring
      · set k : ℕ := (m - 1).toNat
        have hmk : m = (k : ℤ) + 1 := by omega
        refine ⟨3 * k + 2, ?_, ?_⟩
        · have h2p := two_mul_natCast_pentagonal ((k : ℤ) + 1)
          have h2r := two_mul_nat_tri_i (3 * k + 2)
          rw [← hmk, hm] at h2p
          have hmul : ((3 * k + 2) * (3 * k + 2 + 1) : ℤ) = 6 * n := by
            calc ((3 * k + 2) * (3 * k + 2 + 1) : ℤ)
                = 3 * (m * (3 * m - 1)) := by rw [hmk]; ring
              _ = 3 * (2 * n) := by rw [← h2p]
              _ = 6 * n := by ring
          have hmul' : (3 * k + 2) * (3 * k + 2 + 1) = 6 * n := by exact_mod_cast hmul
          omega
        · rw [hmk, Int.negOnePow_def, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega,
            zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
            neg_one_pow_three_mul_add_two, pow_succ']
          push_cast; ring
    obtain ⟨r, hr_tri, hr_val⟩ := hex_r
    have hr_le : r ≤ 3 * n := by
      have := two_mul_nat_tri_i r; rcases r with _ | _ <;> [simp; nlinarith]
    rw [Finset.sum_eq_single r
        (fun j _ hjr ↦ ite_eq_right (fun h ↦ hjr (nat_tri_inj_i (h.trans hr_tri.symm))))
        (fun h ↦ False.elim (h (Finset.mem_range.mpr (by omega)))),
      ite_eq_left hr_tri, ← hr_val]
    ring
  · rw [dite_eq_right hp, dite_eq_right hp, add_zero, eq_comm, neg_eq_zero]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    split_ifs with hr
    · exfalso; apply hp
      have hmod : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · obtain ⟨k, rfl⟩ : ∃ k, r = 3 * k := ⟨r / 3, by omega⟩
        refine ⟨-(k : ℤ), ?_⟩
        have h2p := two_mul_natCast_pentagonal_neg k
        have h2r := two_mul_nat_tri_i (3 * k)
        have hprod : 3 * (k * (3 * k + 1)) = 6 * n := by
          calc 3 * (k * (3 * k + 1)) = (3 * k) * (3 * k + 1) := by ring
            _ = 6 * n := by omega
        have h2eq : 2 * (pentagonal (-(k : ℤ)) : ℤ) = 2 * n := by
          rw [h2p]; exact_mod_cast (by omega : k * (3 * k + 1) = 2 * n)
        exact Int.ofNat_inj.mp (by omega)
      · obtain ⟨k, rfl⟩ : ∃ k, r = 3 * k + 1 := ⟨r / 3, by omega⟩
        have h2r := two_mul_nat_tri_i (3 * k + 1)
        have hmul : 3 * (3 * k ^ 2 + 3 * k) + 2 = 6 * n := by
          calc 3 * (3 * k ^ 2 + 3 * k) + 2 = (3 * k + 1) * (3 * k + 1 + 1) := by ring
            _ = 6 * n := by omega
        omega
      · obtain ⟨k, rfl⟩ : ∃ k, r = 3 * k + 2 := ⟨r / 3, by omega⟩
        refine ⟨(k : ℤ) + 1, ?_⟩
        have h2p := two_mul_natCast_pentagonal ((k : ℤ) + 1)
        have h2r := two_mul_nat_tri_i (3 * k + 2)
        have hprod : 3 * ((k + 1) * (3 * k + 2)) = 6 * n := by
          calc 3 * ((k + 1) * (3 * k + 2)) = (3 * k + 2) * (3 * k + 2 + 1) := by ring
            _ = 6 * n := by omega
        have h2eq : 2 * (pentagonal ((k : ℤ) + 1) : ℤ) = 2 * n := by
          rw [h2p]
          calc ((k : ℤ) + 1) * (3 * ((k : ℤ) + 1) - 1)
              = ((k + 1) * (3 * k + 2) : ℕ) := by push_cast; ring
            _ = 2 * n := by exact_mod_cast (by omega : (k + 1) * (3 * k + 2) = 2 * n)
        exact Int.ofNat_inj.mp (by omega)
    · rfl

/-- Residue-$0$ $3$-dissection component of $f_1(q)^3$:
$\mathrm{dissect}_{3, 0}(f_1^3) = a(q) f_1(q)$. -/
private theorem dissect_three_zero_pentagonalSeries_cube (R : Type*) [CommRing R] :
    dissect 3 0 (pentagonalSeries R ^ 3) = borweinCubicA R * pentagonalSeries R := by
  have hint : dissect 3 0 (pentagonalSeries ℤ ^ 3) = borweinCubicA ℤ * pentagonalSeries ℤ := by
    have hcube := congrArg (fun f ↦ map (evalLaurentHom (-1 : ℤˣ)) (derivZ f)) (thetaZ_cube_eq ℤ)
    rw [derivZ_pow_three, derivZ_add, derivZ_map_C_mul, derivZ_map_C_mul, map_mul, map_mul,
      map_ofNat, map_pow, eval_neg_one_thetaZ, zero_pow (by decide : 2 ≠ 0), mul_zero,
      zero_mul, map_add, map_mul, map_mul, eval_neg_one_derivZ_borweinCubicS0, map_pow,
      eval_neg_one_derivZ_borweinCubicS1_add_S2] at hcube
    have hmapA : map (evalLaurentHom (-1 : ℤˣ)) (map LaurentPolynomial.C (borweinCubicA ℤ)) =
        borweinCubicA ℤ := by
      refine PowerSeries.ext fun n ↦ ?_; rw [coeff_map, coeff_map, evalLaurentHom_C]
    have hmapC : map (evalLaurentHom (-1 : ℤˣ)) (map LaurentPolynomial.C (borweinCubicCZero ℤ)) =
        borweinCubicCZero ℤ := by
      refine PowerSeries.ext fun n ↦ ?_; rw [coeff_map, coeff_map, evalLaurentHom_C]
    rw [hmapA, hmapC] at hcube
    have hmul := congrArg (· * pentagonalSeries ℤ) hcube
    have hmul' :
        dissect 3 0 (pentagonalSeries ℤ ^ 3) * (borweinCubicCZero ℤ * pentagonalSeries ℤ) =
          borweinCubicA ℤ * (3 * expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 3) *
            pentagonalSeries ℤ := by
      linear_combination hmul
    rw [borweinCubicCZero_mul_pentagonalSeries] at hmul'
    have hdiff : (3 * expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 3) *
        (borweinCubicA ℤ * pentagonalSeries ℤ - dissect 3 0 (pentagonalSeries ℤ ^ 3)) = 0 := by
      linear_combination -hmul'
    have hnz : (3 * expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 3 : ℤ⟦X⟧) ≠ 0 := by
      intro h0
      have hc := congrArg constantCoeff h0
      rw [map_mul, map_ofNat, map_pow, constantCoeff_expand, constantCoeff_pentagonalSeries,
        one_pow, mul_one, map_zero] at hc
      omega
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hnz)).symm
  have hmap := congrArg (map (Int.castRingHom R)) hint
  simpa only [← dissect_map, map_pow, map_mul, map_borweinCubicA, map_pentagonalSeries_cast]
    using hmap

/-- Residue-$1$ $3$-dissection component of $f_1(q)^3$:
$\mathrm{dissect}_{3, 1}(f_1^3) = -3 f_3(q)^3$. -/
private theorem dissect_three_one_pentagonalSeries_cube (R : Type*) [CommRing R] :
    dissect 3 1 (pentagonalSeries R ^ 3) =
      -(3 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_dissect, map_neg, ← map_ofNat (C : R →+* R⟦X⟧) 3, coeff_C_mul, ← map_pow]
  by_cases hn : 3 ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [coeff_expand_mul, pentagonalSeries_cube_eq_sum, pentagonalSeries_cube_eq_sum]
    by_cases htri : ∃ k : ℕ, k * (k + 1) / 2 = m
    · obtain ⟨k, rfl⟩ := htri
      have hle1 : k ≤ k * (k + 1) / 2 := by
        have := two_mul_nat_tri_i k; rcases k with _ | _ <;> [simp; nlinarith]
      have h3k1 : (3 * k + 1) * (3 * k + 1 + 1) / 2 = 3 * (3 * (k * (k + 1) / 2)) + 1 := by
        have h1 := two_mul_nat_tri_i k
        have h2 := two_mul_nat_tri_i (3 * k + 1)
        have hid : (3 * k + 1) * (3 * k + 1 + 1) = 9 * (k * (k + 1)) + 2 := by ring
        omega
      have hle2 : 3 * k + 1 ≤ 3 * (3 * (k * (k + 1) / 2)) + 1 := by omega
      rw [Finset.sum_eq_single (3 * k + 1)
          (fun j _ hj ↦ ite_eq_right (fun h ↦ hj (nat_tri_inj_i (h.trans h3k1.symm))))
          (fun h ↦ False.elim (h (Finset.mem_range.mpr (by omega)))),
        ite_eq_left h3k1,
        Finset.sum_eq_single k (fun j _ hj ↦ ite_eq_right (fun h ↦ hj (nat_tri_inj_i h)))
          (fun h ↦ False.elim (h (Finset.mem_range.mpr (by omega)))),
        ite_eq_left rfl,
        show 3 * k + 1 = 2 * k + k + 1 by omega, pow_add, pow_add, pow_mul, neg_one_sq, one_pow,
        one_mul, pow_one]
      push_cast; ring
    · push Not at htri
      have hlhs : (∑ r ∈ Finset.range (3 * (3 * m) + 1 + 1),
          if r * (r + 1) / 2 = 3 * (3 * m) + 1 then (-1 : R) ^ r * ↑(2 * r + 1) else 0) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        split_ifs with hr
        · exfalso
          have hr1 := tri_mod_three_of_eq_three_mul_add_one hr
          obtain ⟨k, rfl⟩ : ∃ k, r = 3 * k + 1 := ⟨r / 3, by omega⟩
          have h1 := two_mul_nat_tri_i k
          have h2 := two_mul_nat_tri_i (3 * k + 1)
          have hid : (3 * k + 1) * (3 * k + 1 + 1) = 9 * (k * (k + 1)) + 2 := by ring
          exact htri k (by omega)
        · rfl
      have hrhs : (∑ k ∈ Finset.range (m + 1),
          if k * (k + 1) / 2 = m then (-1 : R) ^ k * ↑(2 * k + 1) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ ite_eq_right (fun h ↦ htri k h)
      rw [hlhs, hrhs, mul_zero, neg_zero]
  · rw [coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ hn, mul_zero, neg_zero,
      pentagonalSeries_cube_eq_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    split_ifs with hr
    · exfalso
      have hr1 := tri_mod_three_of_eq_three_mul_add_one hr
      obtain ⟨k, rfl⟩ : ∃ k, r = 3 * k + 1 := ⟨r / 3, by omega⟩
      have h1 := two_mul_nat_tri_i k
      have h2 := two_mul_nat_tri_i (3 * k + 1)
      have hid : (3 * k + 1) * (3 * k + 1 + 1) = 9 * (k * (k + 1)) + 2 := by ring
      exact hn ⟨3 * (k * (k + 1) / 2), by omega⟩
    · rfl

/-- Residue-$2$ $3$-dissection component of $f_1(q)^3$ vanishes identically. -/
@[local simp] private theorem dissect_three_two_pentagonalSeries_cube (R : Type*) [CommRing R] :
    dissect 3 2 (pentagonalSeries R ^ 3) = 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_dissect, map_zero, pentagonalSeries_cube_eq_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  split_ifs with hr
  · exact False.elim (tri_ne_three_mul_add_two r n hr)
  · rfl

/-- **Cubic $3$-dissection of $f_1(q)^3$**:
$f_1(q)^3 = a(q^3) f_3(q) - 3 q f_9(q)^3$. -/
theorem pentagonalSeries_cube_eq_borweinCubicA (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 3 =
      expand 3 (NeZero.ne 3) (borweinCubicA R) * expand 3 (NeZero.ne 3) (pentagonalSeries R) -
        3 * X * expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 := by
  have h := eq_sum_expand_dissect (NeZero.ne 3) (pentagonalSeries R ^ 3)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  rw [dissect_three_zero_pentagonalSeries_cube, dissect_three_one_pentagonalSeries_cube,
    dissect_three_two_pentagonalSeries_cube] at h
  simp only [pow_zero, one_mul, pow_one, map_mul, map_neg, map_ofNat, map_pow, map_zero,
    mul_zero, add_zero, ← expand_mul 3 (NeZero.ne 3) 3 (NeZero.ne 3)] at h
  linear_combination h

/-- **Cleared $3$-dissection of $a(q)$**: $a(q) f_3(q) = f_1(q)^3 + 9 q f_9(q)^3$. -/
theorem borweinCubicA_mul_expand_three_pentagonalSeries (R : Type*) [CommRing R] :
    borweinCubicA R * expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      pentagonalSeries R ^ 3 + 9 * X * expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 := by
  have h1 := congrArg (· * expand 3 (NeZero.ne 3) (pentagonalSeries R))
    (borweinCubicA_three_dissect R)
  have h3 : expand 3 (NeZero.ne 3) (borweinCubicCZero R) *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      3 * expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 := by
    have h := congrArg (expand 3 (NeZero.ne 3)) (borweinCubicCZero_mul_pentagonalSeries R)
    rwa [map_mul, map_mul, map_ofNat, map_pow,
      ← expand_mul 3 (NeZero.ne 3) 3 (NeZero.ne 3)] at h
  have h2 := pentagonalSeries_cube_eq_borweinCubicA R
  rw [add_mul, two_nsmul, add_mul, ← two_mul, mul_assoc X] at h1
  rw [h3] at h1
  linear_combination h1 - h2

private lemma eisenstein_zeta_cubic_sub (A B : EisensteinInt⟦X⟧) :
    (A - B) * (A - C zetaE * B) * (A - C (zetaE ^ 2) * B) = A ^ 3 - B ^ 3 := by
  have h1 : 1 + C zetaE + C (zetaE ^ 2) = (0 : EisensteinInt⟦X⟧) := by
    rw [← map_one C, ← map_add, ← map_add,
      show 1 + zetaE + zetaE ^ 2 = zetaE ^ 2 + zetaE + 1 by ring, zetaE_sq_add, map_zero]
  have h2 : C zetaE + C (zetaE ^ 2) + C zetaE * C (zetaE ^ 2) = (0 : EisensteinInt⟦X⟧) := by
    rw [← map_mul, ← pow_succ', zetaE_cube, ← map_add, ← map_add,
      show zetaE + zetaE ^ 2 + 1 = zetaE ^ 2 + zetaE + 1 by ring, zetaE_sq_add, map_zero]
  have h3 : C zetaE * C (zetaE ^ 2) = (1 : EisensteinInt⟦X⟧) := by
    rw [← map_mul, ← pow_succ', zetaE_cube, map_one]
  calc (A - B) * (A - C zetaE * B) * (A - C (zetaE ^ 2) * B)
      = A ^ 3 - (1 + C zetaE + C (zetaE ^ 2)) * A ^ 2 * B +
          (C zetaE + C (zetaE ^ 2) + C zetaE * C (zetaE ^ 2)) * A * B ^ 2 -
          (C zetaE * C (zetaE ^ 2)) * B ^ 3 := by ring
    _ = A ^ 3 - B ^ 3 := by rw [h1, h2, h3]; ring

private lemma dvd_sub_one_mul_i {R : Type*} [CommRing R] {u v : R⟦X⟧} {d : ℕ}
    (hu : X ^ (d + 1) ∣ u - 1) (hv : X ^ (d + 1) ∣ v - 1) :
    X ^ (d + 1) ∣ u * v - 1 := by
  rw [show u * v - 1 = (u - 1) * v + (v - 1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hu _) hv

private lemma dvd_one_sub_C_X_pow_exact_i (a : EisensteinInt) (d i : ℕ) (hi : d + 1 ≤ i) :
    (X : EisensteinInt⟦X⟧) ^ (d + 1) ∣ 1 - C (a ^ (i + 1)) * X ^ (i + 1) - 1 := by
  rw [sub_sub_cancel_left]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow (X : EisensteinInt⟦X⟧) (by omega)) _)

private lemma rescale_zeta_pentagonal_tprod (a : EisensteinInt) :
    let : TopologicalSpace EisensteinInt := ⊥
    have : DiscreteTopology EisensteinInt := ⟨rfl⟩
    rescale a (pentagonalSeries EisensteinInt) =
      ∏' n : ℕ, (1 - C (a ^ (n + 1)) * (X : EisensteinInt⟦X⟧) ^ (n + 1)) := by
  let : TopologicalSpace EisensteinInt := ⊥
  have : DiscreteTopology EisensteinInt := ⟨rfl⟩
  rw [← WithPiTopology.tprod_one_sub_X_pow EisensteinInt,
    rescale_tprod (WithPiTopology.hasProd_one_sub_X_pow EisensteinInt).multipliable]
  refine congrArg tprod (funext fun n ↦ ?_)
  rw [map_sub, map_one, map_pow, rescale_X, mul_pow, ← map_pow C]

private lemma eisenstein_zeta_pentagonal_norm_mul :
    pentagonalSeries EisensteinInt * rescale zetaE (pentagonalSeries EisensteinInt) *
        rescale (zetaE ^ 2) (pentagonalSeries EisensteinInt) *
        expand 9 (NeZero.ne 9) (pentagonalSeries EisensteinInt) =
      expand 3 (NeZero.ne 3) (pentagonalSeries EisensteinInt) ^ 4 := by
  let : TopologicalSpace EisensteinInt := ⊥
  have : DiscreteTopology EisensteinInt := ⟨rfl⟩
  let g1 : ℕ → EisensteinInt⟦X⟧ := fun n ↦ 1 - C ((1 : EisensteinInt) ^ (n + 1)) * X ^ (n + 1)
  let g2 : ℕ → EisensteinInt⟦X⟧ := fun n ↦ 1 - C (zetaE ^ (n + 1)) * X ^ (n + 1)
  let g3 : ℕ → EisensteinInt⟦X⟧ := fun n ↦ 1 - C ((zetaE ^ 2) ^ (n + 1)) * X ^ (n + 1)
  have h1 : ∀ d, ∃ B, ∀ i, B ≤ i → (X : EisensteinInt⟦X⟧) ^ (d + 1) ∣ g1 i - 1 :=
    fun d ↦ ⟨d + 1, dvd_one_sub_C_X_pow_exact_i 1 d⟩
  have h2 : ∀ d, ∃ B, ∀ i, B ≤ i → (X : EisensteinInt⟦X⟧) ^ (d + 1) ∣ g2 i - 1 :=
    fun d ↦ ⟨d + 1, dvd_one_sub_C_X_pow_exact_i zetaE d⟩
  have h3 : ∀ d, ∃ B, ∀ i, B ≤ i → (X : EisensteinInt⟦X⟧) ^ (d + 1) ∣ g3 i - 1 :=
    fun d ↦ ⟨d + 1, dvd_one_sub_C_X_pow_exact_i (zetaE ^ 2) d⟩
  have h12 : ∀ d, ∃ B, ∀ i, B ≤ i → (X : EisensteinInt⟦X⟧) ^ (d + 1) ∣ g1 i * g2 i - 1 :=
    fun d ↦ ⟨d + 1, fun i hi ↦
      dvd_sub_one_mul_i (dvd_one_sub_C_X_pow_exact_i 1 d i hi)
        (dvd_one_sub_C_X_pow_exact_i zetaE d i hi)⟩
  have h123 : ∀ d, ∃ B, ∀ i, B ≤ i →
      (X : EisensteinInt⟦X⟧) ^ (d + 1) ∣ g1 i * g2 i * g3 i - 1 :=
    fun d ↦ ⟨d + 1, fun i hi ↦
      dvd_sub_one_mul_i (dvd_sub_one_mul_i (dvd_one_sub_C_X_pow_exact_i 1 d i hi)
        (dvd_one_sub_C_X_pow_exact_i zetaE d i hi))
        (dvd_one_sub_C_X_pow_exact_i (zetaE ^ 2) d i hi)⟩
  have hp1 : pentagonalSeries EisensteinInt = ∏' n : ℕ, g1 n := by
    rw [← WithPiTopology.tprod_one_sub_X_pow EisensteinInt]
    exact congrArg tprod (funext fun n ↦ by simp [g1])
  have hprod : pentagonalSeries EisensteinInt * rescale zetaE (pentagonalSeries EisensteinInt) *
        rescale (zetaE ^ 2) (pentagonalSeries EisensteinInt) =
      ∏' n : ℕ, (g1 n * g2 n * g3 n) := by
    nth_rw 1 [hp1]
    rw [rescale_zeta_pentagonal_tprod zetaE, rescale_zeta_pentagonal_tprod (zetaE ^ 2),
      tprod_mul_tprod h1 h2, tprod_mul_tprod h12 h3]
  have hsplit := tprod_eq_prod_range_tprod_mul_add (NeZero.ne 3) h123
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hsplit
  have hf0 : ∀ k : ℕ, g1 (3 * k + 0) * g2 (3 * k + 0) * g3 (3 * k + 0) =
      1 - (X : EisensteinInt⟦X⟧) ^ (3 * (3 * k + 1)) := fun k ↦ by
    dsimp [g1, g2, g3]
    have ha : zetaE ^ (3 * k + 0 + 1) = zetaE := by
      rw [add_zero, pow_add, zetaE_pow_three_mul, one_mul, pow_one]
    have hb : (zetaE ^ 2) ^ (3 * k + 0 + 1) = zetaE ^ 2 := by
      rw [← pow_mul, mul_comm 2, pow_mul, ha]
    simp only [one_pow, map_one, one_mul, ha, hb]
    have hc := eisenstein_zeta_cubic_sub (1 : EisensteinInt⟦X⟧) (X ^ (3 * k + 1))
    simp only [one_pow, ← pow_mul] at hc
    rwa [mul_comm (3 * k + 1) 3] at hc
  have hf1 : ∀ k : ℕ, g1 (3 * k + 1) * g2 (3 * k + 1) * g3 (3 * k + 1) =
      1 - (X : EisensteinInt⟦X⟧) ^ (3 * (3 * k + 2)) := fun k ↦ by
    dsimp [g1, g2, g3]
    have ha : zetaE ^ (3 * k + 1 + 1) = zetaE ^ 2 := by
      rw [show 3 * k + 1 + 1 = 3 * k + 2 by omega, pow_add, zetaE_pow_three_mul, one_mul]
    have hb : (zetaE ^ 2) ^ (3 * k + 1 + 1) = zetaE := by
      rw [← pow_mul, mul_comm 2, pow_mul, ha, ← pow_mul, zetaE_pow_four]
    simp only [one_pow, map_one, one_mul, ha, hb]
    have hc := eisenstein_zeta_cubic_sub (1 : EisensteinInt⟦X⟧) (X ^ (3 * k + 2))
    simp only [one_pow, ← pow_mul] at hc
    rw [mul_comm (3 * k + 2) 3] at hc
    calc (1 - X ^ (3 * k + 2)) * (1 - C (zetaE ^ 2) * X ^ (3 * k + 2)) *
            (1 - C zetaE * X ^ (3 * k + 2))
        = (1 - X ^ (3 * k + 2)) * (1 - C zetaE * X ^ (3 * k + 2)) *
            (1 - C (zetaE ^ 2) * X ^ (3 * k + 2)) := by ring
      _ = 1 - X ^ (3 * (3 * k + 2)) := hc
  have hf2 : ∀ k : ℕ, g1 (3 * k + 2) * g2 (3 * k + 2) * g3 (3 * k + 2) =
      (1 - (X : EisensteinInt⟦X⟧) ^ (3 * (k + 1))) ^ 3 := fun k ↦ by
    dsimp [g1, g2, g3]
    have ha : zetaE ^ (3 * k + 2 + 1) = 1 := by
      rw [show 3 * k + 2 + 1 = 3 * (k + 1) by omega, zetaE_pow_three_mul]
    have hb : (zetaE ^ 2) ^ (3 * k + 2 + 1) = 1 := by
      rw [← pow_mul, mul_comm 2, pow_mul, ha, one_pow]
    have h1 : (1 : EisensteinInt) ^ (3 * k + 2 + 1) = 1 := one_pow _
    have hc1 : (C (1 : EisensteinInt) : EisensteinInt⟦X⟧) = 1 := map_one C
    rw [h1, ha, hb, hc1, one_mul, show 3 * k + 2 + 1 = 3 * (k + 1) by omega]
    ring
  rw [congrArg tprod (funext hf0), congrArg tprod (funext hf1), congrArg tprod (funext hf2)]
    at hsplit
  have h3pow : ∀ d, ∃ B, ∀ k, B ≤ k →
      (X : EisensteinInt⟦X⟧) ^ (d + 1) ∣ (1 - X ^ (3 * (k + 1))) - 1 := fun d ↦
    ⟨d + 1, fun k hk ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))⟩
  have h3sq : ∀ d, ∃ B, ∀ k, B ≤ k →
      (X : EisensteinInt⟦X⟧) ^ (d + 1) ∣ (1 - X ^ (3 * (k + 1))) ^ 2 - 1 := fun d ↦
    ⟨d + 1, fun k hk ↦ by
      have hdvd : (X : EisensteinInt⟦X⟧) ^ (d + 1) ∣ (1 - X ^ (3 * (k + 1))) - 1 := by
        rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))
      have hsq : (1 - (X : EisensteinInt⟦X⟧) ^ (3 * (k + 1))) ^ 2 - 1 =
          (1 - X ^ (3 * (k + 1))) * (1 - X ^ (3 * (k + 1))) - 1 := by ring
      rw [hsq]; exact dvd_sub_one_mul_i hdvd hdvd⟩
  have hcube : (∏' k : ℕ, (1 - (X : EisensteinInt⟦X⟧) ^ (3 * (k + 1))) ^ 3) =
      expand 3 (NeZero.ne 3) (pentagonalSeries EisensteinInt) ^ 3 := by
    have hpow3 : (fun k : ℕ ↦ (1 - (X : EisensteinInt⟦X⟧) ^ (3 * (k + 1))) ^ 3) =
        fun k : ℕ ↦ (1 - X ^ (3 * (k + 1))) ^ 2 * (1 - X ^ (3 * (k + 1))) :=
      funext fun k ↦ by ring
    have hpow2 : (fun k : ℕ ↦ (1 - (X : EisensteinInt⟦X⟧) ^ (3 * (k + 1))) ^ 2) =
        fun k : ℕ ↦ (1 - X ^ (3 * (k + 1))) * (1 - X ^ (3 * (k + 1))) :=
      funext fun k ↦ sq _
    rw [hpow3, ← tprod_mul_tprod h3sq h3pow, hpow2, ← tprod_mul_tprod h3pow h3pow,
      ← expand_pentagonalSeries_eq_tprod (R := EisensteinInt) (NeZero.ne 3)]
    ring
  have hm1 : Multipliable fun n : ℕ ↦ (1 - (X : EisensteinInt⟦X⟧) ^ (3 * n + 1)) :=
    (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
      rw [sub_sub_cancel_left]; refine dvd_neg.mpr (pow_dvd_pow (X : EisensteinInt⟦X⟧) ?_)
      have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega).multipliable
  have hm2 : Multipliable fun n : ℕ ↦ (1 - (X : EisensteinInt⟦X⟧) ^ (3 * n + 2)) :=
    (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
      rw [sub_sub_cancel_left]; refine dvd_neg.mpr (pow_dvd_pow (X : EisensteinInt⟦X⟧) ?_)
      have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega).multipliable
  have hexp3 := congrArg (expand 3 (NeZero.ne 3))
    (tprod_one_sub_mod_three_mul_expand_three (R := EisensteinInt))
  rw [map_mul, map_mul, ← expand_mul, expand_tprod hm1, expand_tprod hm2] at hexp3
  have ha : (∏' k : ℕ, expand 3 (NeZero.ne 3) (1 - (X : EisensteinInt⟦X⟧) ^ (3 * k + 1))) =
      ∏' k : ℕ, (1 - (X : EisensteinInt⟦X⟧) ^ (3 * (3 * k + 1))) :=
    congrArg tprod (funext fun k ↦ by rw [map_sub, map_one, map_pow, expand_X, ← pow_mul])
  have hb : (∏' k : ℕ, expand 3 (NeZero.ne 3) (1 - (X : EisensteinInt⟦X⟧) ^ (3 * k + 2))) =
      ∏' k : ℕ, (1 - (X : EisensteinInt⟦X⟧) ^ (3 * (3 * k + 2))) :=
    congrArg tprod (funext fun k ↦ by rw [map_sub, map_one, map_pow, expand_X, ← pow_mul])
  rw [ha, hb] at hexp3
  rw [hprod, hsplit, hcube]
  calc (∏' k : ℕ, (1 - (X : EisensteinInt⟦X⟧) ^ (3 * (3 * k + 1)))) *
          (∏' k : ℕ, (1 - X ^ (3 * (3 * k + 2)))) *
          expand 3 (NeZero.ne 3) (pentagonalSeries EisensteinInt) ^ 3 *
          expand 9 (NeZero.ne 9) (pentagonalSeries EisensteinInt)
      = ((∏' k : ℕ, (1 - X ^ (3 * (3 * k + 1)))) *
            (∏' k : ℕ, (1 - X ^ (3 * (3 * k + 2)))) *
            expand (3 * 3) (NeZero.ne 9) (pentagonalSeries EisensteinInt)) *
          expand 3 (NeZero.ne 3) (pentagonalSeries EisensteinInt) ^ 3 := by ring
    _ = expand 3 (NeZero.ne 3) (pentagonalSeries EisensteinInt) ^ 4 := by
        rw [hexp3]; ring

/-- **Borwein's cubic theta identity** ($a(q)^3 = b(q)^3 + c(q)^3$ cleared of denominators):
$a(q)^3 f_1(q)^3 f_3(q)^3 = f_1(q)^{12} + 27 q f_3(q)^{12}$. -/
theorem borweinCubicA_cube_mul (R : Type*) [CommRing R] :
    borweinCubicA R ^ 3 * pentagonalSeries R ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 =
      pentagonalSeries R ^ 12 +
        27 * X * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 12 := by
  have hint : borweinCubicA ℤ ^ 3 * pentagonalSeries ℤ ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 3 =
      pentagonalSeries ℤ ^ 12 +
        27 * X * expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 12 := by
    refine map_injective (Int.castRingHom EisensteinInt) intCast_eisenstein_injective
      (expand_injective 3 (NeZero.ne 3) ?_)
    have he33 : expand 3 (NeZero.ne 3) (expand 3 (NeZero.ne 3) (pentagonalSeries EisensteinInt)) =
        expand 9 (NeZero.ne 9) (pentagonalSeries EisensteinInt) :=
      (expand_mul 3 (NeZero.ne 3) 3 (NeZero.ne 3) _).symm
    simp only [map_add, map_mul, map_pow, map_ofNat, map_expand, map_X, expand_X,
      map_borweinCubicA, map_pentagonalSeries_cast, he33]
    set f₁ := pentagonalSeries EisensteinInt
    set f₃ := expand 3 (NeZero.ne 3) f₁
    set f₉ := expand 9 (NeZero.ne 9) f₁
    set a₃ := expand 3 (NeZero.ne 3) (borweinCubicA EisensteinInt)
    have h0 := pentagonalSeries_cube_eq_borweinCubicA EisensteinInt
    have hres : ∀ (k : ℕ) (hk : k ≠ 0) (g : EisensteinInt⟦X⟧) (a : EisensteinInt),
        a ^ k = 1 → rescale a (expand k hk g) = expand k hk g := by
      intro k hk g a ha
      rw [rescale_expand]
      exact (congrArg (fun t ↦ expand k hk (rescale t g)) ha).trans
        (by rw [rescale_one, RingHom.id_apply])
    have hz1 : rescale zetaE a₃ = a₃ := hres 3 (NeZero.ne 3) _ _ zetaE_cube
    have hz2 : rescale zetaE f₃ = f₃ := hres 3 (NeZero.ne 3) _ _ zetaE_cube
    have hz3 : rescale zetaE f₉ = f₉ :=
      hres 9 (NeZero.ne 9) _ _ (by rw [show (9 : ℕ) = 3 * 3 by decide, zetaE_pow_three_mul])
    have h1 := congrArg (rescale zetaE) h0
    change rescale zetaE (f₁ ^ 3) = rescale zetaE (a₃ * f₃ - 3 * X * f₉ ^ 3) at h1
    simp only [map_sub, map_mul, map_pow, map_ofNat, rescale_X, hz1, hz2, hz3] at h1
    have hzz1 : rescale (zetaE ^ 2) a₃ = a₃ :=
      hres 3 (NeZero.ne 3) _ _ (by rw [← pow_mul, mul_comm 2 3, zetaE_pow_three_mul])
    have hzz2 : rescale (zetaE ^ 2) f₃ = f₃ :=
      hres 3 (NeZero.ne 3) _ _ (by rw [← pow_mul, mul_comm 2 3, zetaE_pow_three_mul])
    have hzz3 : rescale (zetaE ^ 2) f₉ = f₉ :=
      hres 9 (NeZero.ne 9) _ _
        (by rw [show (zetaE ^ 2) ^ 9 = zetaE ^ (3 * 6) by ring, zetaE_pow_three_mul])
    have h2 := congrArg (rescale (zetaE ^ 2)) h0
    change rescale (zetaE ^ 2) (f₁ ^ 3) = rescale (zetaE ^ 2) (a₃ * f₃ - 3 * X * f₉ ^ 3) at h2
    simp only [map_sub, map_mul, map_pow, map_ofNat, rescale_X, hzz1, hzz2, hzz3] at h2
    have h0' : f₁ ^ 3 = a₃ * f₃ - 3 * X * f₉ ^ 3 := h0
    have h1' : rescale zetaE f₁ ^ 3 = a₃ * f₃ - C zetaE * (3 * X * f₉ ^ 3) := by
      rw [h1]; ring
    have h2' : rescale (zetaE ^ 2) f₁ ^ 3 = a₃ * f₃ - C (zetaE ^ 2) * (3 * X * f₉ ^ 3) := by
      rw [h2]; simp only [map_pow]; ring
    have hprod : (f₁ ^ 3 * rescale zetaE f₁ ^ 3 * rescale (zetaE ^ 2) f₁ ^ 3) * f₉ ^ 3 =
        ((a₃ * f₃) ^ 3 - (3 * X * f₉ ^ 3) ^ 3) * f₉ ^ 3 := by
      rw [h0', h1', h2', eisenstein_zeta_cubic_sub (a₃ * f₃) (3 * X * f₉ ^ 3)]
    have hnorm : f₁ ^ 3 * rescale zetaE f₁ ^ 3 * rescale (zetaE ^ 2) f₁ ^ 3 * f₉ ^ 3 = f₃ ^ 12 := by
      calc f₁ ^ 3 * rescale zetaE f₁ ^ 3 * rescale (zetaE ^ 2) f₁ ^ 3 * f₉ ^ 3
          = (f₁ * rescale zetaE f₁ * rescale (zetaE ^ 2) f₁ * f₉) ^ 3 := by ring
        _ = (f₃ ^ 4) ^ 3 := by rw [eisenstein_zeta_pentagonal_norm_mul]
        _ = f₃ ^ 12 := by ring
    rw [hnorm] at hprod
    linear_combination -hprod
  have hmap := congrArg (map (Int.castRingHom R)) hint
  simpa only [map_add, map_mul, map_pow, map_ofNat, map_expand, map_X, map_borweinCubicA,
    map_pentagonalSeries_cast] using hmap

end CubicIdentities

end PowerSeries
