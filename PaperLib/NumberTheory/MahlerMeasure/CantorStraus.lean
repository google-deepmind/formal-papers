/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.NumberTheory.Height.Absolute

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.LinearAlgebra.Matrix.ConfluentVandermonde
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# The Cantor–Straus Confluent Vandermonde Inequality for Mahler Measures

This module establishes the algebraic-analytic core of the Cantor–Straus confluent Vandermonde
method for effective lower bounds on the Mahler measure of algebraic numbers, together with the
Capelli prime-power degree-drop reduction and an explicit lower bound in degree two. All results
are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.log_mahlerMeasure_ge_log_three_halves_of_natDegree_eq_two`: every quadratic algebraic
  non-root-of-unity satisfies $\log(3/2) \le \log M(x)$.
* `PaperLib.NumberField.exists_lower_degree_of_pow_natDegree_lt` and
  `PaperLib.exists_lower_degree_mahlerMeasure_le_of_prime_pow_degree_lt`: Capelli's degree-drop
  reduction when $[\mathbb{Q}(x^p) : \mathbb{Q}] < [\mathbb{Q}(x) : \mathbb{Q}]$ for a prime $p$.
* `PaperLib.NumberField.cantorStraus_log_mahlerMeasure_ineq` and
  `PaperLib.cantorStraus_log_mahlerMeasure_ineq`: the Cantor–Straus confluent Vandermonde
  inequality relating $\log M(\alpha)$ to sums over a finite set of primes $\mathcal{P}$ and an
  auxiliary multiplicity parameter $m \ge 1$.
* `PaperLib.NumberField.cantorStraus_log_mahlerMeasure_exp_ineq`: asymptotic factorial-bound form
  of the Cantor–Straus inequality for arbitrary finite sets of degree-preserving primes.

## References

* D. G. Cantor and E. G. Straus, "On a conjecture of D. H. Lehmer", *Acta Arithmetica* **42**
  (1982), no. 1, 97–100, DOI: `10.4064/aa-42-1-97-100`; correction, *Acta Arithmetica* **42**
  (1983), no. 3, 327.
* P. M. Voutier, "An effective lower bound for the height of algebraic numbers", *Acta Arithmetica*
  **74** (1996), no. 1, 81–95, DOI: `10.4064/aa-74-1-81-95`.
* Wayne Aitken, Kimberly Ayers, Hanson Smith, *General Boyd-Lawton Theorems with Multivariable
  Limits*, arXiv:2508.05910 (2025) (source licensed under CC BY 4.0). -/

public section

open Finset Module NumberField Polynomial
open scoped Nat

namespace PaperLib

/-! ### Elementary divisibility and combinatorial helpers -/

private lemma int_dvd_of_cast_eq_mul_isIntegral {a : ℤ} {n : ℕ} (hn : 0 < n) {s : ℂ}
    (hs : IsIntegral ℤ s) (heq : (a : ℂ) = (n : ℂ) * s) : (n : ℤ) ∣ a := by
  let q : ℚ := (a : ℚ) / (n : ℚ)
  have hq_cast : (q : ℂ) = s := by
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    apply mul_left_cancel₀ hn0
    rw [← heq]
    simp only [q, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    field_simp [hn0]
  have hq_int : IsIntegral ℤ q := by
    have h1 : IsIntegral ℤ (algebraMap ℚ ℂ q) := by simpa [hq_cast] using hs
    exact isIntegral_algebraMap_iff.mp h1
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  refine ⟨b, ?_⟩
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmul : (a : ℚ) = (n : ℚ) * (b : ℚ) := by
    have hq_eq : (b : ℚ) = (a : ℚ) / (n : ℚ) := hb
    field_simp [hn0] at hq_eq
    linarith
  exact_mod_cast hmul

private lemma sum_range_choose_eq (N t : ℕ) :
    ∑ j ∈ range N, j.choose t = N.choose (t + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private lemma sum_range_choose_sq_le (N t : ℕ) :
    (∑ j ∈ range N, ((j.choose t : ℝ)) ^ 2) ≤
      ((N : ℝ) / ((t : ℝ) + 1)) * ((N : ℝ) ^ t / (t ! : ℝ)) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hchoose_le : ∀ j ∈ range N, (j.choose t : ℝ) ≤ ((N - 1).choose t : ℝ) := fun j hj => by
    exact_mod_cast Nat.choose_le_choose t (Nat.le_sub_one_of_lt (mem_range.mp hj))
  have h1 : (∑ j ∈ range N, ((j.choose t : ℝ)) ^ 2) ≤
      ((N - 1).choose t : ℝ) * ∑ j ∈ range N, (j.choose t : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hchoose_le j hj) (Nat.cast_nonneg _)
  have hsum : ∑ j ∈ range N, (j.choose t : ℝ) = (N.choose (t + 1) : ℝ) := by
    exact_mod_cast sum_range_choose_eq N t
  have hrec : (N.choose (t + 1) : ℝ) = ((N : ℝ) / ((t : ℝ) + 1)) * ((N - 1).choose t : ℝ) := by
    have hnat : N.choose (t + 1) * (t + 1) = N * (N - 1).choose t := by
      cases N with
      | zero => omega
      | succ k =>
        simpa [Nat.succ_eq_add_one, mul_comm] using (Nat.add_one_mul_choose_eq k t).symm
    have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    rw [div_mul_eq_mul_div, eq_div_iff ht1.ne']
    have hcast : (N.choose (t + 1) : ℝ) * ((t : ℝ) + 1) = (N : ℝ) * ((N - 1).choose t : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hch_bound : ((N - 1).choose t : ℝ) ≤ (N : ℝ) ^ t / (t ! : ℝ) := by
    have hfac : (0 : ℝ) < (t ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
    rw [le_div_iff₀ hfac]
    have hnat : (N - 1).choose t * t ! ≤ N ^ t := by
      calc (N - 1).choose t * t ! = (N - 1).descFactorial t := by
            rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
        _ ≤ (N - 1) ^ t := Nat.descFactorial_le_pow (N - 1) t
        _ ≤ N ^ t := Nat.pow_le_pow_left (Nat.sub_le N 1) t
    exact_mod_cast hnat
  calc (∑ j ∈ range N, ((j.choose t : ℝ)) ^ 2)
      ≤ ((N - 1).choose t : ℝ) * (N.choose (t + 1) : ℝ) := hsum ▸ h1
    _ = ((N : ℝ) / ((t : ℝ) + 1)) * ((N - 1).choose t : ℝ) ^ 2 := by rw [hrec]; ring
    _ ≤ ((N : ℝ) / ((t : ℝ) + 1)) * ((N : ℝ) ^ t / (t ! : ℝ)) ^ 2 := by
        gcongr

/-! ### Explicit quadratic lower bound -/

/-- **Explicit Mahler-measure lower bound in degree two.** Every algebraic number $x$ of degree
$2$ over $\mathbb{Q}$ in a characteristic-zero field that is not a root of unity satisfies
$\log(3/2) \le \log M(x)$. -/
theorem log_mahlerMeasure_ge_log_three_halves_of_natDegree_eq_two {F : Type*} [Field F]
    [CharZero F] {x : F} (hx : IsAlgebraic ℚ x) (hd : (minpoly ℚ x).natDegree = 2)
    (hnot : ∀ n : ℕ, 0 < n → x ^ n ≠ 1) :
    Real.log (3 / 2 : ℝ) ≤ Real.log (TauCeti.mahlerMeasure x) := by
  have h32 : (0 : ℝ) < 3 / 2 := by norm_num
  refine Real.log_le_log h32 ?_
  set P : ℤ[X] := TauCeti.primitiveMinpoly x
  have hlc_pos : 0 < P.leadingCoeff := TauCeti.leadingCoeff_primitiveMinpoly_pos x
  by_cases hlc2 : 2 ≤ P.leadingCoeff
  · have h2 : (2 : ℝ) ≤ (P.leadingCoeff : ℝ) := by exact_mod_cast hlc2
    exact (by norm_num : (3 / 2 : ℝ) ≤ 2).trans (h2.trans (TauCeti.leadingCoeff_le_mahlerMeasure x))
  have hlc1 : P.leadingCoeff = 1 := by omega
  have hmon : P.Monic := hlc1
  have hdegP : P.natDegree = 2 := by rw [TauCeti.natDegree_primitiveMinpoly, hd]
  set Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hPc_mon : Pc.Monic := hmon.map _
  have hPc_deg : Pc.natDegree = 2 := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hdegP]
  have hroots_card : Pc.roots.card = 2 := by
    rw [IsAlgClosed.splits Pc |>.natDegree_eq_card_roots |>.symm, hPc_deg]
  obtain ⟨z₁, z₂, hroots_eq⟩ := Multiset.card_eq_two.mp hroots_card
  have hPc_fac : Pc = (X - C z₁) * (X - C z₂) := by
    have hsp := (IsAlgClosed.splits Pc).eq_prod_roots_of_monic hPc_mon
    rw [hroots_eq] at hsp
    simpa [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_singleton] using hsp
  have hM_eq : TauCeti.mahlerMeasure x = max 1 ‖z₁‖ * max 1 ‖z₂‖ := by
    rw [TauCeti.mahlerMeasure_def, Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
    change ‖Pc.leadingCoeff‖ * (Pc.roots.map fun a => max 1 ‖a‖).prod = _
    rw [hPc_mon.leadingCoeff, norm_one, one_mul, hroots_eq]
    simp
  set b : ℤ := P.coeff 1
  set c : ℤ := P.coeff 0
  have hb_eq : z₁ + z₂ = -(b : ℂ) := by
    have hc1 : Pc.coeff 1 = (b : ℂ) := by simp [Pc, b]
    have hfac1 : ((X - C z₁) * (X - C z₂)).coeff 1 = -(z₁ + z₂) := by
      simp [sub_eq_add_neg, add_mul, mul_add, coeff_X, coeff_C]; ring
    rw [hPc_fac, hfac1] at hc1
    linear_combination -hc1
  have hc_eq : z₁ * z₂ = (c : ℂ) := by
    have hc0 : Pc.coeff 0 = (c : ℂ) := by simp [Pc, c]
    have hfac0 : ((X - C z₁) * (X - C z₂)).coeff 0 = z₁ * z₂ := by simp [coeff_mul]
    rw [hPc_fac, hfac0] at hc0
    exact hc0
  have hx0 : x ≠ 0 := by rintro rfl; rw [minpoly.zero, natDegree_X] at hd; omega
  have hM_gt_one : 1 < TauCeti.mahlerMeasure x := by
    refine lt_of_le_of_ne (TauCeti.one_le_mahlerMeasure x) (Ne.symm fun hm => ?_)
    rcases (TauCeti.mahlerMeasure_eq_one_iff hx).mp hm with rfl | ⟨n, hn, hxn⟩
    · exact hx0 rfl
    · exact hnot n hn hxn
  have hP_irr : Irreducible P := TauCeti.irreducible_primitiveMinpoly hx
  have hc_ne : c ≠ 0 := by
    intro hc0
    obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr hc0
    rcases hP_irr.isUnit_or_isUnit hQ with h | h
    · exact not_isUnit_X h
    · have hQ0 : Q ≠ 0 := by rintro rfl; simp only [mul_zero] at hQ; exact hmon.ne_zero hQ
      have hQdeg : Q.natDegree = 1 := by
        rw [hQ, natDegree_mul X_ne_zero hQ0, natDegree_X] at hdegP; omega
      have := Polynomial.natDegree_eq_zero_of_isUnit h; omega
  have hmax_le_M : max ‖z₁‖ ‖z₂‖ ≤ TauCeti.mahlerMeasure x := by
    rw [hM_eq]
    rcases le_total ‖z₁‖ ‖z₂‖ with h | h
    · rw [max_eq_right h]
      calc ‖z₂‖ = 1 * ‖z₂‖ := (one_mul _).symm
        _ ≤ max 1 ‖z₁‖ * max 1 ‖z₂‖ :=
            mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) (by positivity)
    · rw [max_eq_left h]
      calc ‖z₁‖ = ‖z₁‖ * 1 := (mul_one _).symm
        _ ≤ max 1 ‖z₁‖ * max 1 ‖z₂‖ :=
            mul_le_mul (le_max_right _ _) (le_max_left _ _) zero_le_one (by positivity)
  by_cases hc2 : 2 ≤ |c|
  · have hnorm_prod : (2 : ℝ) ≤ ‖z₁‖ * ‖z₂‖ := by
      rw [← norm_mul, hc_eq, Complex.norm_intCast]; exact_mod_cast hc2
    have hM_ge : ‖z₁‖ * ‖z₂‖ ≤ TauCeti.mahlerMeasure x := by
      rw [hM_eq]
      exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity)
    linarith
  have hc_cases : c = 1 ∨ c = -1 := by rcases abs_cases c with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hre_sum : z₁.re + z₂.re = -(b : ℝ) := by simpa using congrArg Complex.re hb_eq
  have him_sum : z₁.im + z₂.im = 0 := by simpa using congrArg Complex.im hb_eq
  have hre_mul : z₁.re * z₂.re - z₁.im * z₂.im = (c : ℝ) := by
    simpa using congrArg Complex.re hc_eq
  have him_mul : z₁.re * z₂.im + z₁.im * z₂.re = 0 := by
    simpa using congrArg Complex.im hc_eq
  rcases hc_cases with hc1 | hcm1
  · by_cases hb3 : 3 ≤ |b|
    · have htri : (3 : ℝ) ≤ ‖z₁‖ + ‖z₂‖ := by
        have h1 : (3 : ℝ) ≤ ‖-(b : ℂ)‖ := by
          rw [norm_neg, Complex.norm_intCast]; exact_mod_cast hb3
        exact (hb_eq ▸ h1).trans (norm_add_le z₁ z₂)
      have hmax : (3 / 2 : ℝ) ≤ max ‖z₁‖ ‖z₂‖ := by
        rcases le_total ‖z₁‖ ‖z₂‖ with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      exact hmax.trans hmax_le_M
    · exfalso
      have hb_le : (b : ℝ) ^ 2 ≤ 4 := by
        have hbi : b ^ 2 ≤ 4 := by nlinarith [abs_le.mp (show |b| ≤ 2 by omega)]
        exact_mod_cast hbi
      rw [hc1, Int.cast_one] at hre_mul
      have hnorm1 : ‖z₁‖ = 1 := by
        have hnsq : Complex.normSq z₁ = 1 := by
          rw [Complex.normSq_apply]
          by_cases him : z₁.im = 0
          · have him2 : z₂.im = 0 := by linarith
            rw [him, him2, mul_zero, sub_zero] at hre_mul
            have hdisc : (z₁.re - z₂.re) ^ 2 = (b : ℝ) ^ 2 - 4 := by
              linear_combination (z₁.re + z₂.re - (b : ℝ)) * hre_sum - 4 * hre_mul
            have hsq0 : (z₁.re - z₂.re) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
            have heq : z₁.re = z₂.re := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
            rw [← heq] at hre_mul; nlinarith
          · have heq_re : z₁.re = z₂.re := by
              have hfac : z₁.im * (z₂.re - z₁.re) = 0 := by
                linear_combination him_mul - z₁.re * him_sum
              rcases mul_eq_zero.mp hfac with h | h
              · exact absurd h him
              · linarith
            have hz2im : z₂.im = -z₁.im := by linarith
            rw [← heq_re, hz2im] at hre_mul; nlinarith
        rw [Complex.norm_def, hnsq, Real.sqrt_one]
      have hnorm2 : ‖z₂‖ = 1 := by
        have hmul : ‖z₁‖ * ‖z₂‖ = 1 := by rw [← norm_mul, hc_eq, hc1]; simp
        rwa [hnorm1, one_mul] at hmul
      rw [hM_eq, hnorm1, hnorm2] at hM_gt_one
      norm_num at hM_gt_one
  · rw [hcm1, Int.cast_neg, Int.cast_one] at hre_mul
    have hb_ne : b ≠ 0 := by
      intro hb0
      have hP_eq : P = X ^ 2 - 1 := by
        ext n
        rcases n with _ | _ | _ | n
        · simp [c, hcm1]
        · simp [b, hb0, coeff_one]
        · have h2 : P.coeff 2 = 1 := by rw [← hdegP]; exact hmon.leadingCoeff
          simp [h2, coeff_one]
        · have hgt : P.natDegree < n + 3 := by omega
          simp [coeff_eq_zero_of_natDegree_lt hgt, coeff_one]
      have hPx : aeval x P = 0 := TauCeti.aeval_primitiveMinpoly hx
      rw [hP_eq] at hPx
      exact hnot 2 (by decide) (sub_eq_zero.mp (by simpa using hPx))
    have hb1 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ b ^ 2 := by nlinarith [Int.one_le_abs hb_ne, sq_abs b]
      exact_mod_cast this
    have him1 : z₁.im = 0 := by
      by_contra him
      have heq_re : z₁.re = z₂.re := by
        have hfac : z₁.im * (z₂.re - z₁.re) = 0 := by
          linear_combination him_mul - z₁.re * him_sum
        rcases mul_eq_zero.mp hfac with h | h
        · exact absurd h him
        · linarith
      have hz2im : z₂.im = -z₁.im := by linarith
      rw [← heq_re, hz2im] at hre_mul
      nlinarith [sq_nonneg z₁.re, sq_nonneg z₁.im]
    have him2 : z₂.im = 0 := by linarith
    have hprod_re : z₁.re * z₂.re = -1 := by rw [him1, him2] at hre_mul; linarith
    have hnorm1 : ‖z₁‖ = |z₁.re| := by
      rw [Complex.norm_def, Complex.normSq_apply, him1]; simp [Real.sqrt_mul_self_eq_abs]
    have hnorm2 : ‖z₂‖ = |z₂.re| := by
      rw [Complex.norm_def, Complex.normSq_apply, him2]; simp [Real.sqrt_mul_self_eq_abs]
    set t : ℝ := max |z₁.re| |z₂.re|
    have hprod_abs : |z₁.re| * |z₂.re| = 1 := by rw [← abs_mul, hprod_re]; norm_num
    have ht_ge_one : 1 ≤ t := by
      by_contra hlt
      push Not at hlt
      have h1 : |z₁.re| < 1 := lt_of_le_of_lt (le_max_left _ _) hlt
      have h2 : |z₂.re| < 1 := lt_of_le_of_lt (le_max_right _ _) hlt
      nlinarith [abs_nonneg z₁.re, abs_nonneg z₂.re]
    have hdiff_sq : (t - t⁻¹) ^ 2 = (b : ℝ) ^ 2 := by
      have hpair : (t - t⁻¹) ^ 2 = (|z₁.re| - |z₂.re|) ^ 2 := by
        rcases le_total |z₁.re| |z₂.re| with hle | hle
        · have ht : t = |z₂.re| := max_eq_right hle
          have hinv : t⁻¹ = |z₁.re| := (eq_inv_of_mul_eq_one_left (ht ▸ hprod_abs)).symm
          rw [hinv, ht]; ring
        · have ht : t = |z₁.re| := max_eq_left hle
          have hinv : t⁻¹ = |z₂.re| := (eq_inv_of_mul_eq_one_right (ht ▸ hprod_abs)).symm
          rw [hinv, ht]
      rw [hpair, sub_sq, sq_abs, sq_abs, mul_assoc, hprod_abs]
      have hsq : (z₁.re + z₂.re) ^ 2 = (-(b : ℝ)) ^ 2 := congrArg (· ^ 2) hre_sum
      nlinarith [hsq, hprod_re]
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge_one
    have ht_inv_le : t⁻¹ ≤ t := (inv_le_one_of_one_le₀ ht_ge_one).trans ht_ge_one
    have ht_quad : 1 ≤ t - t⁻¹ := by nlinarith [hdiff_sq, hb1]
    have ht_sq : 0 ≤ t ^ 2 - t - 1 := by
      have hmul := mul_le_mul_of_nonneg_left ht_quad ht_pos.le
      rw [mul_sub, mul_inv_cancel₀ ht_pos.ne'] at hmul
      nlinarith
    have ht_ge : (3 / 2 : ℝ) ≤ max ‖z₁‖ ‖z₂‖ := by
      rw [hnorm1, hnorm2]
      change (3 / 2 : ℝ) ≤ t
      nlinarith
    exact ht_ge.trans hmax_le_M

/-! ### Capelli prime-power degree-drop reduction -/

namespace NumberField

/-- **Capelli prime-power degree-drop reduction.** For any algebraic element $\alpha$ in a
characteristic-zero field $F$ with $\alpha \ne 0$, $\alpha^n \ne 1$ for all $n \ge 1$, and
$[\mathbb{Q}(\alpha^p) : \mathbb{Q}] < [\mathbb{Q}(\alpha) : \mathbb{Q}]$ for a prime $p$,
there exists $\beta \in F$ with $\beta \ne 0$, $\beta^n \ne 1$ for all $n \ge 1$,
$1 \le [\mathbb{Q}(\beta) : \mathbb{Q}] < [\mathbb{Q}(\alpha) : \mathbb{Q}]$, either
$\beta = \alpha^p$ or $\beta^p = \alpha^p$ (so $\beta$ is integral over $\mathbb{Z}$ whenever
$\alpha$ is), and $\log M(\beta) \le \log M(\alpha)$. -/
theorem exists_lower_degree_of_pow_natDegree_lt {F : Type*} [Field F] [CharZero F]
    {α : F} (hα : IsAlgebraic ℚ α) (h0 : α ≠ 0) (hnot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1)
    {p : ℕ} (hp : p.Prime)
    (hlt : (minpoly ℚ (α ^ p)).natDegree < (minpoly ℚ α).natDegree) :
    ∃ β : F, IsAlgebraic ℚ β ∧ (IsIntegral ℤ α → IsIntegral ℤ β) ∧
      β ≠ 0 ∧ (∀ n : ℕ, 0 < n → β ^ n ≠ 1) ∧
      1 ≤ (minpoly ℚ β).natDegree ∧ (minpoly ℚ β).natDegree < (minpoly ℚ α).natDegree ∧
      (β = α ^ p ∨ β ^ p = α ^ p) ∧
      Real.log (TauCeti.mahlerMeasure β) ≤ Real.log (TauCeti.mahlerMeasure α) := by
  have hx_int : IsIntegral ℚ α := hα.isIntegral
  have hxp_int : IsIntegral ℚ (α ^ p) := hx_int.pow p
  have hxp0 : α ^ p ≠ 0 := pow_ne_zero p h0
  have hxp_not : ∀ n : ℕ, 0 < n → (α ^ p) ^ n ≠ 1 := fun n hn h => by
    rw [← pow_mul] at h
    exact hnot (p * n) (Nat.mul_pos hp.pos hn) h
  let K : IntermediateField ℚ F := IntermediateField.adjoin ℚ {α ^ p}
  let L : IntermediateField ℚ F := IntermediateField.adjoin ℚ {α}
  have hKL : K ≤ L := IntermediateField.adjoin_simple_le_iff.mpr
    (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ α) p)
  have hfinK : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hxp_int
  have hfinL : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hx_int
  have hdimK : finrank ℚ K = (minpoly ℚ (α ^ p)).natDegree :=
    IntermediateField.adjoin.finrank hxp_int
  have hdimL : finrank ℚ L = (minpoly ℚ α).natDegree := IntermediateField.adjoin.finrank hx_int
  have hdp_pos : 0 < (minpoly ℚ (α ^ p)).natDegree := minpoly.natDegree_pos hxp_int
  let : Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let xK : F := α
  have hxK_int : IsIntegral K xK := hx_int.tower_top
  set f : K[X] := minpoly K xK
  set r : ℕ := f.natDegree
  have hfinLK : finrank K L = r := by
    have hsub1 : (IntermediateField.adjoin K ({xK} : Set F)).restrictScalars ℚ ≤ L := by
      rw [IntermediateField.restrictScalars_adjoin_eq_sup]; exact sup_le hKL le_rfl
    have hsub2 : L ≤ (IntermediateField.adjoin K ({xK} : Set F)).restrictScalars ℚ :=
      IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_simple_self K xK)
    have heq : finrank K (IntermediateField.adjoin K ({xK} : Set F)) = finrank K L :=
      LinearEquiv.finrank_eq
        { toFun := fun z => ⟨z.val, hsub1 z.property⟩, invFun := fun z => ⟨z.val, hsub2 z.property⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    rw [← heq, IntermediateField.adjoin.finrank hxK_int]
  have htower : (minpoly ℚ (α ^ p)).natDegree * r = (minpoly ℚ α).natDegree := by
    rw [← hdimK, ← hfinLK, Module.finrank_mul_finrank ℚ K L, hdimL]
  have hr_ge_two : 2 ≤ r := by
    have hr_pos : 0 < r := minpoly.natDegree_pos hxK_int
    by_contra hr1; have hr_eq : r = 1 := by omega
    rw [hr_eq, mul_one] at htower; omega
  let xpK : K := ⟨α ^ p, IntermediateField.mem_adjoin_simple_self ℚ (α ^ p)⟩
  have hf_dvd : f ∣ X ^ p - C xpK := minpoly.dvd K xK (by simp [xpK, xK])
  have hf_mon : f.Monic := minpoly.monic hxK_int
  have hXpow_mon : (X ^ p - C xpK : K[X]).Monic := Polynomial.monic_X_pow_sub_C xpK hp.ne_zero
  have hr_le_p : r ≤ p := by
    simpa [natDegree_sub_C, natDegree_X_pow] using
      Polynomial.natDegree_le_of_dvd hf_dvd hXpow_mon.ne_zero
  rcases eq_or_lt_of_le hr_le_p with hrp | hr_lt_p
  · refine ⟨α ^ p, hxp_int.isAlgebraic, fun h => h.pow p, hxp0, hxp_not, hdp_pos, hlt,
      Or.inl rfl, ?_⟩
    rw [TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁,
      TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁, NumberField.absLogHeight₁_pow,
      ← htower, hrp]
    push_cast; ring_nf; rfl
  · let E := (X ^ p - C xpK : K[X]).SplittingField
    have hfE_dvd : f.map (algebraMap K E) ∣ (X ^ p - C xpK : K[X]).map (algebraMap K E) :=
      Polynomial.map_dvd (algebraMap K E) hf_dvd
    have hsplit : (f.map (algebraMap K E)).Splits :=
      (Polynomial.SplittingField.splits _).of_dvd
        (hXpow_mon.map (algebraMap K E)).ne_zero hfE_dvd
    have hfE_mon : (f.map (algebraMap K E)).Monic := hf_mon.map _
    have hfE_deg : (f.map (algebraMap K E)).natDegree = r := hf_mon.natDegree_map _
    have hcard : (f.map (algebraMap K E)).roots.card = r := by
      rw [← hfE_deg]; exact hsplit.natDegree_eq_card_roots.symm
    let c0K : K := (-1 : K) ^ r * f.coeff 0
    have hc0_img : algebraMap K E c0K = (f.map (algebraMap K E)).roots.prod := by
      have hcoeff0 := hsplit.coeff_zero_eq_prod_roots_of_monic hfE_mon
      rw [hfE_deg, Polynomial.coeff_map] at hcoeff0
      simp only [c0K, map_mul, map_pow, map_neg, map_one, hcoeff0]
      rw [← mul_assoc, ← mul_pow]; simp
    have hc0_pow : c0K ^ p = xpK ^ r := by
      have hroot_pow : ∀ z ∈ (f.map (algebraMap K E)).roots, z ^ p = algebraMap K E xpK := by
        intro z hz
        have hzero := (Polynomial.mem_roots hfE_mon.ne_zero).mp hz
        simpa [sub_eq_zero] using Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hfE_dvd hzero
      have hprod_pow : (f.map (algebraMap K E)).roots.prod ^ p = (algebraMap K E xpK) ^ r := by
        have h1 : (f.map (algebraMap K E)).roots.prod ^ p =
            ((f.map (algebraMap K E)).roots.map (· ^ p)).prod := by
          simpa using (Multiset.prod_map_pow (m := (f.map (algebraMap K E)).roots)
            (f := id) (n := p)).symm
        have hrep : (f.map (algebraMap K E)).roots.map (· ^ p) =
            Multiset.replicate r (algebraMap K E xpK) :=
          Multiset.eq_replicate.mpr ⟨by simp [hcard], fun w hw => by
            rcases Multiset.mem_map.mp hw with ⟨z, hz, rfl⟩
            exact hroot_pow z hz⟩
        rw [h1, hrep, Multiset.prod_replicate]
      apply (algebraMap K E).injective
      rw [map_pow, hc0_img, hprod_pow, map_pow]
    have hxpK_ne : xpK ≠ 0 := fun h => hxp0 (congrArg Subtype.val h)
    have hc0_ne : c0K ≠ 0 := fun h => by
      rw [h, zero_pow hp.ne_zero] at hc0_pow
      exact pow_ne_zero r hxpK_ne hc0_pow.symm
    have hcop : Nat.Coprime r p :=
      ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hr_lt_p)).symm
    let u : ℤ := Nat.gcdA r p
    let v : ℤ := Nat.gcdB r p
    have hbez : (r : ℤ) * u + (p : ℤ) * v = 1 := by
      have h := Nat.gcd_eq_gcd_ab r p
      rw [hcop.gcd_eq_one] at h
      exact_mod_cast h.symm
    let yK : K := c0K ^ u * xpK ^ v
    let β : F := yK
    have hyK_pow : yK ^ p = xpK := by
      have h1 : yK ^ (p : ℤ) = xpK := calc
        yK ^ (p : ℤ) = (c0K ^ u) ^ (p : ℤ) * (xpK ^ v) ^ (p : ℤ) := mul_zpow _ _ _
        _ = (c0K ^ (p : ℤ)) ^ u * xpK ^ (v * (p : ℤ)) := by
            rw [← zpow_mul c0K u (p : ℤ), mul_comm u (p : ℤ), zpow_mul c0K (p : ℤ) u,
              ← zpow_mul xpK v (p : ℤ)]
        _ = (xpK ^ (r : ℤ)) ^ u * xpK ^ ((p : ℤ) * v) := by
            rw [zpow_natCast, hc0_pow, ← zpow_natCast, mul_comm v (p : ℤ)]
        _ = xpK ^ ((r : ℤ) * u + (p : ℤ) * v) := by
            rw [← zpow_mul, ← zpow_add₀ hxpK_ne]
        _ = xpK := by rw [hbez, zpow_one]
      simpa [zpow_natCast] using h1
    have hyp : β ^ p = α ^ p := by simpa [β, xpK] using congrArg (Subtype.val : K → F) hyK_pow
    have hy0 : β ≠ 0 := fun h => hxp0 (by rw [← hyp, h, zero_pow hp.ne_zero])
    have hy_not : ∀ n : ℕ, 0 < n → β ^ n ≠ 1 := fun n hn h => by
      have h1 : (β ^ p) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, h, one_pow]
      rw [hyp] at h1; exact hxp_not n hn h1
    have hy_int : IsIntegral ℚ β := (Algebra.IsIntegral.isIntegral yK).map K.val
    have hy_zint : IsIntegral ℤ α → IsIntegral ℤ β := fun hα_int => by
      obtain ⟨q, hqm, hqe⟩ := hα_int.pow p
      refine ⟨q.comp (X ^ p), hqm.comp (monic_X_pow p) (by simp [hp.ne_zero]), ?_⟩
      change aeval β (q.comp (X ^ p)) = 0; rw [aeval_comp, map_pow, aeval_X, hyp]; exact hqe
    have hy_deg_pos : 1 ≤ (minpoly ℚ β).natDegree := minpoly.natDegree_pos hy_int
    have hy_deg_le : (minpoly ℚ β).natDegree ≤ (minpoly ℚ (α ^ p)).natDegree := by
      have hsub : IntermediateField.adjoin ℚ {β} ≤ K := by
        rw [IntermediateField.adjoin_le_iff]
        intro z hz; rcases Set.mem_singleton_iff.mp hz with rfl; exact yK.property
      have hle : finrank ℚ (IntermediateField.adjoin ℚ {β}) ≤ finrank ℚ K :=
        Submodule.finrank_mono (show (IntermediateField.adjoin ℚ {β}).toSubmodule ≤ K.toSubmodule
          from hsub)
      rwa [IntermediateField.adjoin.finrank hy_int, hdimK] at hle
    have hh_eq : absLogHeight₁ β = absLogHeight₁ α := by
      have h1 : (p : ℝ) * absLogHeight₁ β = (p : ℝ) * absLogHeight₁ α := by
        rw [← NumberField.absLogHeight₁_pow, ← NumberField.absLogHeight₁_pow, hyp]
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) h1
    have hh_nonneg : 0 ≤ absLogHeight₁ α := by
      have hlog : 0 ≤ Real.log (TauCeti.mahlerMeasure α) :=
        Real.log_nonneg (TauCeti.one_le_mahlerMeasure α)
      rw [TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁] at hlog
      have hdx : (0 : ℝ) < ((minpoly ℚ α).natDegree : ℝ) :=
        Nat.cast_pos.mpr (minpoly.natDegree_pos hx_int)
      exact nonneg_of_mul_nonneg_right hlog hdx
    refine ⟨β, hy_int.isAlgebraic, hy_zint, hy0, hy_not, hy_deg_pos, lt_of_le_of_lt hy_deg_le hlt,
      Or.inr hyp, ?_⟩
    rw [TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁,
      TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁, hh_eq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (le_of_lt (lt_of_le_of_lt hy_deg_le hlt)))
      hh_nonneg

end NumberField

/-- **Capelli prime-power degree-drop reduction.** If $x \in \mathbb{C}$ is algebraic over
$\mathbb{Q}$ of degree $d \ge 2$, is not a root of unity, and satisfies
$[\mathbb{Q}(x^p) : \mathbb{Q}] < d$ for a prime $p$, then there exists an algebraic element
$y \in \mathbb{C}$ with $y \ne 0$, $y^n \ne 1$ for all $n \ge 1$,
$1 \le [\mathbb{Q}(y) : \mathbb{Q}] < d$, and $\log M(y) \le \log M(x)$. -/
theorem exists_lower_degree_mahlerMeasure_le_of_prime_pow_degree_lt {x : ℂ}
    (hx : IsAlgebraic ℚ x) (hd : 2 ≤ (minpoly ℚ x).natDegree)
    (hnot : ∀ n : ℕ, 0 < n → x ^ n ≠ 1) {p : ℕ} (hp : p.Prime)
    (hlt : (minpoly ℚ (x ^ p)).natDegree < (minpoly ℚ x).natDegree) :
    ∃ y : ℂ, IsAlgebraic ℚ y ∧ y ≠ 0 ∧ (∀ n : ℕ, 0 < n → y ^ n ≠ 1) ∧
      1 ≤ (minpoly ℚ y).natDegree ∧ (minpoly ℚ y).natDegree < (minpoly ℚ x).natDegree ∧
      Real.log (TauCeti.mahlerMeasure y) ≤ Real.log (TauCeti.mahlerMeasure x) := by
  have hx0 : x ≠ 0 := by rintro rfl; rw [minpoly.zero, natDegree_X] at hd; omega
  obtain ⟨y, hy, _, hy0, hynot, hy1, hylt, _, hyle⟩ :=
    NumberField.exists_lower_degree_of_pow_natDegree_lt hx hx0 hnot hp hlt
  exact ⟨y, hy, hy0, hynot, hy1, hylt, hyle⟩

/-! ### Prime-power minimal polynomials and mod-$p$ congruence -/

private lemma minpoly_int_prime_pow_roots_and_cong {F : Type*} [Field F] [CharZero F]
    {α : F} (hα_int : IsIntegral ℤ α)
    {d : ℕ} (hd_eq : (minpoly ℚ α).natDegree = d)
    {αs : Fin d → ℂ} (hP_fac : (minpoly ℤ α).map (Int.castRingHom ℂ) = ∏ i, (X - C (αs i)))
    {p : ℕ} (hp : p.Prime) (hdeg_p : (minpoly ℚ (α ^ p)).natDegree = d) :
    Function.Injective (fun i : Fin d => αs i ^ p) ∧
      (minpoly ℤ (α ^ p)).map (Int.castRingHom ℂ) = ∏ i, (X - C (αs i ^ p)) ∧
      ∀ j : ℕ, (p : ℤ) ∣ (minpoly ℤ (α ^ p)).coeff j - (minpoly ℤ α).coeff j := by
  set P : ℤ[X] := minpoly ℤ α
  set Pp : ℤ[X] := minpoly ℤ (α ^ p)
  have hα_q : IsIntegral ℚ α := hα_int.tower_top
  have hαp_int : IsIntegral ℤ (α ^ p) := hα_int.pow p
  have hαp_q : IsIntegral ℚ (α ^ p) := hαp_int.tower_top
  have hP_mon : P.Monic := minpoly.monic hα_int
  have hPp_mon : Pp.Monic := minpoly.monic hαp_int
  have hP_mapQ : P.map (Int.castRingHom ℚ) = minpoly ℚ α := by
    simpa [P, algebraMap_int_eq] using
      (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα_int).symm
  have hPp_mapQ : Pp.map (Int.castRingHom ℚ) = minpoly ℚ (α ^ p) := by
    simpa [Pp, algebraMap_int_eq] using
      (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hαp_int).symm
  have hP_deg : P.natDegree = d := by
    rw [← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) P, hP_mapQ,
      hd_eq]
  have hPp_deg : Pp.natDegree = d := by
    rw [← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) Pp, hPp_mapQ,
      hdeg_p]
  -- Step 1: ℚ(α^p) = ℚ(α), so α = g(α^p) for some g ∈ ℚ[X], hence i ↦ αs i ^ p is injective.
  have hsub : IntermediateField.adjoin ℚ {α ^ p} ≤ IntermediateField.adjoin ℚ {α} :=
    IntermediateField.adjoin_simple_le_iff.mpr
      (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ α) p)
  have hfin_eq : finrank ℚ (IntermediateField.adjoin ℚ {α ^ p}) =
      finrank ℚ (IntermediateField.adjoin ℚ {α}) := by
    rw [IntermediateField.adjoin.finrank hαp_q, IntermediateField.adjoin.finrank hα_q, hdeg_p,
      hd_eq]
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {α}) :=
    IntermediateField.adjoin.finiteDimensional hα_q
  have htop : IntermediateField.adjoin ℚ {α ^ p} = IntermediateField.adjoin ℚ {α} := by
    have hmod : (IntermediateField.adjoin ℚ {α ^ p}).toSubmodule =
        (IntermediateField.adjoin ℚ {α}).toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq hsub hfin_eq
    ext z
    exact SetLike.ext_iff.mp hmod z
  have hα_mem : α ∈ IntermediateField.adjoin ℚ {α ^ p} := by
    rw [htop]
    exact IntermediateField.mem_adjoin_simple_self ℚ α
  have hmem_alg : α ∈ Algebra.adjoin ℚ ({α ^ p} : Set F) := by
    have heq := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hαp_q.isAlgebraic
    exact heq ▸ hα_mem
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem_alg
  obtain ⟨g, hg⟩ := hmem_alg
  have hg' : aeval (α ^ p) g = α := hg
  have hg_dvd : minpoly ℚ α ∣ g.comp (X ^ p) - X := by
    refine minpoly.dvd ℚ α ?_
    simp [aeval_comp, hg']
  have hαs_rootP : ∀ i : Fin d, aeval (αs i) (minpoly ℚ α) = 0 := fun i => by
    have h1 : (P.map (Int.castRingHom ℂ)).eval (αs i) = 0 := by
      rw [hP_fac, eval_prod]
      exact prod_eq_zero (mem_univ i) (by simp)
    have hcomp : Int.castRingHom ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) :=
      RingHom.ext_int _ _
    rw [hcomp, ← Polynomial.map_map, hP_mapQ] at h1
    simpa [aeval_def, eval_map] using h1
  have hg_inv : ∀ i : Fin d, aeval (αs i ^ p) g = αs i := fun i => by
    obtain ⟨q, hq⟩ := hg_dvd
    have h0 : aeval (αs i) (g.comp (X ^ p) - X) = 0 := by
      rw [hq, map_mul, hαs_rootP i, zero_mul]
    simpa [aeval_comp, sub_eq_zero] using h0
  have hαs_inj : Function.Injective αs := by
    have hsep : (P.map (Int.castRingHom ℂ)).Separable := by
      have hcomp : Int.castRingHom ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) :=
        RingHom.ext_int _ _
      rw [hcomp, ← Polynomial.map_map, hP_mapQ]
      exact (minpoly.irreducible hα_q).separable.map
    rw [hP_fac] at hsep
    intro i j hij
    by_contra hne
    have hdup : ¬ ((univ : Finset (Fin d)).val.map αs).Nodup := by
      rw [Multiset.nodup_map_iff_inj_on (Finset.nodup _)]
      push Not
      exact ⟨i, mem_univ i, j, mem_univ j, hij, hne⟩
    have hroots : (∏ k : Fin d, (X - C (αs k))).roots = (univ : Finset (Fin d)).val.map αs := by
      have h1 : (∏ k : Fin d, (X - C (αs k))) =
          (((univ : Finset (Fin d)).val.map αs).map fun a => X - C a).prod := by
        rw [Multiset.map_map, ← Finset.prod_eq_multiset_prod]; rfl
      rw [h1, Polynomial.roots_multiset_prod_X_sub_C]
    exact hdup (hroots ▸ Polynomial.nodup_roots hsep)
  have hpow_inj : Function.Injective (fun i : Fin d => αs i ^ p) := fun i j hij => by
    have hij' : αs i ^ p = αs j ^ p := hij
    exact hαs_inj (by rw [← hg_inv i, ← hg_inv j, hij'])
  -- Step 2: Every αs i ^ p is a root of Pp, so Pp.map ℂ = ∏ i, (X - C (αs i ^ p)).
  have hPp_dvd : P ∣ Pp.comp (X ^ p) := by
    refine minpoly.isIntegrallyClosed_dvd hα_int ?_
    simp [aeval_comp, Pp, minpoly.aeval]
  have hPp_root : ∀ i : Fin d, (Pp.map (Int.castRingHom ℂ)).eval (αs i ^ p) = 0 := fun i => by
    obtain ⟨q, hq⟩ := hPp_dvd
    have h1 : ((Pp.comp (X ^ p)).map (Int.castRingHom ℂ)).eval (αs i) = 0 := by
      rw [hq, Polynomial.map_mul, eval_mul, hP_fac, eval_prod,
        prod_eq_zero (mem_univ i) (by simp), zero_mul]
    simpa [Polynomial.map_comp, eval_comp] using h1
  have hPp_fac : Pp.map (Int.castRingHom ℂ) = ∏ i, (X - C (αs i ^ p)) := by
    set Q : ℂ[X] := ∏ i, (X - C (αs i ^ p))
    have hQ_mon : Q.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
    have hQ_deg : Q.natDegree = d := by
      rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
      simp only [natDegree_X_sub_C, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hQ_dvd : Q ∣ Pp.map (Int.castRingHom ℂ) := by
      refine Finset.prod_dvd_of_coprime ?_ fun i _ => Polynomial.dvd_iff_isRoot.mpr (hPp_root i)
      intro i _ j _ hij
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hpow_inj.ne hij)))
    obtain ⟨R, hR⟩ := hQ_dvd
    have hPpc_mon : (Pp.map (Int.castRingHom ℂ)).Monic := hPp_mon.map _
    have hPpc_deg : (Pp.map (Int.castRingHom ℂ)).natDegree = d := by
      rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hPp_deg]
    have hR0 : R ≠ 0 := by rintro rfl; rw [mul_zero] at hR; exact hPpc_mon.ne_zero hR
    have hR_deg : R.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hR
      rw [hPpc_deg, natDegree_mul hQ_mon.ne_zero hR0, hQ_deg] at this; omega
    have hR_lc : R.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff hR
      rw [hPpc_mon.leadingCoeff, leadingCoeff_mul, hQ_mon.leadingCoeff, one_mul] at this
      exact this.symm
    have hR1 : R = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg]
      have : R.coeff 0 = 1 := by rw [← hR_deg]; exact hR_lc
      simp [this]
    rw [hR, hR1, mul_one]
  refine ⟨hpow_inj, hPp_fac, fun j => ?_⟩
  -- Step 3: Reduce P and Pp modulo p in (integralClosure ℤ ℂ) / (p).
  let S := integralClosure ℤ ℂ
  have hαs_mem : ∀ i : Fin d, αs i ∈ S := fun i => by
    refine ⟨P, hP_mon, ?_⟩
    have h1 : (P.map (Int.castRingHom ℂ)).eval (αs i) = 0 := by
      rw [hP_fac, eval_prod]; exact prod_eq_zero (mem_univ i) (by simp)
    simpa [aeval_def, eval_map] using h1
  let β : Fin d → S := fun i => ⟨αs i, hαs_mem i⟩
  have hhom : (algebraMap S ℂ).comp (algebraMap ℤ S) = Int.castRingHom ℂ := RingHom.ext_int _ _
  have hPS_fac : P.map (algebraMap ℤ S) = ∏ i, (X - C (β i)) := by
    apply Polynomial.map_injective (algebraMap S ℂ) Subtype.val_injective
    rw [Polynomial.map_map, hhom, Polynomial.map_prod]
    simpa [β] using hP_fac
  have hPpS_fac : Pp.map (algebraMap ℤ S) = ∏ i, (X - C (β i ^ p)) := by
    apply Polynomial.map_injective (algebraMap S ℂ) Subtype.val_injective
    rw [Polynomial.map_map, hhom, Polynomial.map_prod]
    simpa [β] using hPp_fac
  let I : Ideal S := Ideal.span {(p : S)}
  let qS : S →+* S ⧸ I := Ideal.Quotient.mk I
  have : Fact p.Prime := ⟨hp⟩
  have hchar : CharP (S ⧸ I) p := by
    refine ⟨fun n => ?_⟩
    rw [show (n : S ⧸ I) = qS (n : S) by simp, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
    constructor
    · rintro ⟨s, hs⟩
      have hcast : ((n : ℤ) : ℂ) = (p : ℂ) * (s : ℂ) := by
        simpa using congrArg (algebraMap S ℂ) hs
      exact_mod_cast int_dvd_of_cast_eq_mul_isIntegral hp.pos s.property hcast
    · rintro ⟨k, rfl⟩
      exact ⟨(k : S), by push_cast; rfl⟩
  have hfro : (Pp.map (qS.comp (algebraMap ℤ S))).comp (X ^ p) =
      (P.map (qS.comp (algebraMap ℤ S))).comp (X ^ p) := by
    have hL : (Pp.map (qS.comp (algebraMap ℤ S))).comp (X ^ p) =
        ∏ i : Fin d, (X ^ p - C (qS (β i)) ^ p) := by
      rw [← Polynomial.map_map, hPpS_fac, Polynomial.map_prod, Polynomial.prod_comp]
      refine prod_congr rfl fun i _ => ?_
      simp [sub_comp, X_comp, C_comp, map_pow]
    have hR : (P.map (qS.comp (algebraMap ℤ S))) ^ p =
        ∏ i : Fin d, (X ^ p - C (qS (β i)) ^ p) := by
      rw [← Polynomial.map_map, hPS_fac, Polynomial.map_prod, ← Finset.prod_pow]
      refine prod_congr rfl fun i _ => ?_
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rw [sub_pow_char (R := (S ⧸ I)[X]) _ _]
    have hexp : (P.map (qS.comp (algebraMap ℤ S))) ^ p =
        (P.map (qS.comp (algebraMap ℤ S))).comp (X ^ p) := by
      have h1 := Polynomial.map_frobenius_expand (R := S ⧸ I) p (P.map (qS.comp (algebraMap ℤ S)))
      have hmap_fro : (P.map (qS.comp (algebraMap ℤ S))).map (frobenius (S ⧸ I) p) =
          P.map (qS.comp (algebraMap ℤ S)) := by
        ext k; simp only [coeff_map, RingHom.comp_apply]
        have heq_int : qS (algebraMap ℤ S (P.coeff k)) = ((P.coeff k : ℤ) : S ⧸ I) := by simp
        rw [heq_int, map_intCast]
      rw [← h1, Polynomial.map_expand, hmap_fro, Polynomial.expand_eq_comp_X_pow]
    rw [hL, ← hR, hexp]
  have hcoeff_eq := congrArg (fun f => f.coeff (j * p)) hfro
  have hcoeff_comp : ∀ (Q : (S ⧸ I)[X]), (Q.comp (X ^ p)).coeff (j * p) = Q.coeff j := fun Q => by
    rw [← Polynomial.expand_eq_comp_X_pow, Polynomial.coeff_expand_mul hp.pos]
  rw [hcoeff_comp, hcoeff_comp] at hcoeff_eq
  simp only [coeff_map, RingHom.comp_apply] at hcoeff_eq
  have hmemI : algebraMap ℤ S (Pp.coeff j - P.coeff j) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub]; exact sub_eq_zero.mpr hcoeff_eq
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hmemI
  have hcast : ((Pp.coeff j - P.coeff j : ℤ) : ℂ) = (p : ℂ) * (s : ℂ) := by
    simpa using congrArg (algebraMap S ℂ) hs
  exact int_dvd_of_cast_eq_mul_isIntegral hp.pos s.property hcast

/-! ### Resultant divisibility and norm lower bounds -/

private lemma resultant_prod_X_sub_C_left {R : Type*} [CommRing R] [Nontrivial R] {ι : Type*}
    (s : Finset ι) (r : ι → R) (g : R[X]) :
    (∏ i ∈ s, (X - C (r i))).resultant g s.card g.natDegree = ∏ i ∈ s, g.eval (r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
    have hdeg1 : (X - C (r a)).natDegree = 1 := natDegree_X_sub_C _
    have hdeg2 : (∏ i ∈ s, (X - C (r i))).natDegree = s.card := by
      rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
      simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
    rw [show s.card + 1 = 1 + s.card by omega]
    rw [Polynomial.resultant_mul_left_of_natDegree_le (le_of_eq hdeg1) (le_of_eq hdeg2) le_rfl]
    rw [Polynomial.resultant_X_sub_C_left _ _ _ le_rfl, ih]

private lemma norm_prod_sub_ge_one_of_monic_int_discr {P : ℤ[X]} (hP : P.Monic) {d : ℕ}
    {r : Fin d → ℂ} (hr_inj : Function.Injective r)
    (hfac : P.map (Int.castRingHom ℂ) = ∏ i, (X - C (r i))) :
    (1 : ℝ) ≤ ‖∏ i : Fin d, ∏ j ∈ Ioi i, (r j - r i)‖ := by
  have hdiscr : (P.discr : ℂ) = (∏ i : Fin d, ∏ j ∈ Ioi i, (r j - r i)) ^ 2 := by
    rw [show (P.discr : ℂ) = (P.map (Int.castRingHom ℂ)).discr by
        simpa using (hP.discr_map (Int.castRingHom ℂ)).symm,
      hfac, Polynomial.discr_prod_X_sub_C, ← Finset.prod_pow]
    refine prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_pow]; exact prod_congr rfl fun j _ => by ring
  have hne : (P.discr : ℂ) ≠ 0 := hdiscr ▸ pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (hr_inj.ne (Finset.mem_Ioi.mp hj).ne'))
  have hnorm_sq : (1 : ℝ) ≤ ‖∏ i : Fin d, ∏ j ∈ Ioi i, (r j - r i)‖ ^ 2 := by
    rw [← norm_pow, ← hdiscr, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (by exact_mod_cast hne)
  nlinarith [norm_nonneg (∏ i : Fin d, ∏ j ∈ Ioi i, (r j - r i))]

private lemma resultant_int_eq_prod_eval {P Q : ℤ[X]} {d : ℕ}
    (hdegP : P.natDegree = d) (hdegQ : Q.natDegree = d) {r : Fin d → ℂ}
    (hfacP : P.map (Int.castRingHom ℂ) = ∏ i, (X - C (r i))) :
    (P.resultant Q d d : ℂ) = ∏ i : Fin d, (Q.map (Int.castRingHom ℂ)).eval (r i) := by
  have hmap := Polynomial.resultant_map_of_natDegree_eq (Int.castRingHom ℂ)
    (natDegree_map_eq_of_injective (RingHom.injective_int _) P)
    (natDegree_map_eq_of_injective (RingHom.injective_int _) Q)
  rw [hdegP, hdegQ] at hmap
  change (Int.castRingHom ℂ) (P.resultant Q d d) = _
  rw [← hmap, hfacP]
  have hQdegc : (Q.map (Int.castRingHom ℂ)).natDegree = d := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hdegQ]
  simpa [hQdegc] using resultant_prod_X_sub_C_left (univ : Finset (Fin d)) r
    (Q.map (Int.castRingHom ℂ))

private lemma resultant_int_eq_sign_prod_sub {P Q : ℤ[X]} {d : ℕ}
    (hdegP : P.natDegree = d) (hdegQ : Q.natDegree = d) {r s : Fin d → ℂ}
    (hfacP : P.map (Int.castRingHom ℂ) = ∏ i, (X - C (r i)))
    (hfacQ : Q.map (Int.castRingHom ℂ) = ∏ j, (X - C (s j))) :
    (P.resultant Q d d : ℂ) = (-1 : ℂ) ^ (d * d) * ∏ i : Fin d, ∏ j : Fin d, (s j - r i) := by
  rw [resultant_int_eq_prod_eval hdegP hdegQ hfacP, hfacQ]
  simp only [eval_prod, eval_sub, eval_X, eval_C]
  calc ∏ i : Fin d, ∏ j : Fin d, (r i - s j)
      = ∏ i : Fin d, ∏ j : Fin d, ((-1 : ℂ) * (s j - r i)) :=
          prod_congr rfl fun i _ => prod_congr rfl fun j _ => by ring
    _ = ∏ i : Fin d, ((-1 : ℂ) ^ d * ∏ j : Fin d, (s j - r i)) :=
          prod_congr rfl fun i _ => by rw [Finset.prod_mul_distrib, prod_const]; simp
    _ = (-1 : ℂ) ^ (d * d) * ∏ i : Fin d, ∏ j : Fin d, (s j - r i) := by
          rw [Finset.prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul]

private lemma norm_prod_sub_ge_one_of_monic_int_resultant {P Q : ℤ[X]}
    {d : ℕ} (hdegP : P.natDegree = d) (hdegQ : Q.natDegree = d) {r s : Fin d → ℂ}
    (hdisj : ∀ i j, r i ≠ s j)
    (hfacP : P.map (Int.castRingHom ℂ) = ∏ i, (X - C (r i)))
    (hfacQ : Q.map (Int.castRingHom ℂ) = ∏ j, (X - C (s j))) :
    (1 : ℝ) ≤ ‖∏ i : Fin d, ∏ j : Fin d, (s j - r i)‖ := by
  have hres_eq := resultant_int_eq_sign_prod_sub hdegP hdegQ hfacP hfacQ
  have hres_ne : P.resultant Q d d ≠ 0 := fun h0 => by
    have h0c : (P.resultant Q d d : ℂ) = 0 := by simp [h0]
    rw [hres_eq] at h0c
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Finset.prod_ne_zero_iff.mpr fun i _ =>
        Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hdisj i j).symm)) h0c
  have hnorm : ‖(P.resultant Q d d : ℂ)‖ = ‖∏ i : Fin d, ∏ j : Fin d, (s j - r i)‖ := by
    rw [hres_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [← hnorm, Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hres_ne

private lemma norm_prod_sub_ge_prime_pow_of_cong {P Q : ℤ[X]} (hP : P.Monic)
    {d : ℕ} (hdegP : P.natDegree = d) (hdegQ : Q.natDegree = d) {r s : Fin d → ℂ}
    (hdisj : ∀ i j, r i ≠ s j)
    (hfacP : P.map (Int.castRingHom ℂ) = ∏ i, (X - C (r i)))
    (hfacQ : Q.map (Int.castRingHom ℂ) = ∏ j, (X - C (s j)))
    {p : ℕ} (hp : p.Prime) (hcong : ∀ j : ℕ, (p : ℤ) ∣ Q.coeff j - P.coeff j) :
    ((p : ℝ) ^ d) ≤ ‖∏ i : Fin d, ∏ j : Fin d, (s j - r i)‖ := by
  let H : ℤ[X] := ∑ k ∈ range (max P.natDegree Q.natDegree + 1),
    monomial k ((Q.coeff k - P.coeff k) / (p : ℤ))
  have hQP : Q - P = C (p : ℤ) * H := by
    ext k
    have hHcoeff : H.coeff k = ∑ b ∈ range (max P.natDegree Q.natDegree + 1),
        (monomial b ((Q.coeff b - P.coeff b) / (p : ℤ))).coeff k := by
      simp [H]
    rw [coeff_sub, coeff_C_mul, hHcoeff]
    by_cases hk : k < max P.natDegree Q.natDegree + 1
    · rw [Finset.sum_eq_single k (fun b _ hbk => by simp [coeff_monomial, hbk])
        (fun h => absurd (mem_range.mpr hk) h)]
      rw [coeff_monomial_same]
      exact (Int.mul_ediv_cancel' (hcong k)).symm
    · rw [Finset.sum_eq_zero fun b hb => by
        have hbk : b ≠ k := by rintro rfl; exact hk (mem_range.mp hb)
        simp [coeff_monomial, hbk]]
      rw [mul_zero, coeff_eq_zero_of_natDegree_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
  have hres_eq := resultant_int_eq_prod_eval hdegP hdegQ hfacP
  have heval_Q : ∀ i : Fin d, (Q.map (Int.castRingHom ℂ)).eval (r i) =
      (p : ℂ) * (H.map (Int.castRingHom ℂ)).eval (r i) := fun i => by
    have hPi : (P.map (Int.castRingHom ℂ)).eval (r i) = 0 := by
      rw [hfacP, eval_prod]; exact prod_eq_zero (mem_univ i) (by simp)
    have hsub := congrArg (fun f : ℤ[X] => (f.map (Int.castRingHom ℂ)).eval (r i)) hQP
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, eval_sub, eval_mul,
      eval_C, hPi, sub_zero] at hsub
    simpa using hsub
  have hr_int : ∀ i : Fin d, IsIntegral ℤ (r i) := fun i => by
    refine ⟨P, hP, ?_⟩
    have h1 : (P.map (Int.castRingHom ℂ)).eval (r i) = 0 := by
      rw [hfacP, eval_prod]; exact prod_eq_zero (mem_univ i) (by simp)
    simpa [aeval_def, eval_map] using h1
  have hH_prod_int : IsIntegral ℤ (∏ i : Fin d, (H.map (Int.castRingHom ℂ)).eval (r i)) := by
    refine IsIntegral.prod _ fun i _ => ?_
    let ri : integralClosure ℤ ℂ := ⟨r i, hr_int i⟩
    have h1 : (H.map (Int.castRingHom ℂ)).eval (r i) = (aeval ri H : ℂ) := by
      change (H.map (Int.castRingHom ℂ)).eval (r i) = (integralClosure ℤ ℂ).val (aeval ri H)
      rw [← Polynomial.aeval_algHom_apply (integralClosure ℤ ℂ).val ri H]
      simp [ri, aeval_def, eval_map]
    rw [h1]
    exact (aeval ri H).property
  have hcast_eq : ((P.resultant Q d d : ℤ) : ℂ) =
      ((p ^ d : ℕ) : ℂ) * ∏ i : Fin d, (H.map (Int.castRingHom ℂ)).eval (r i) := by
    rw [hres_eq]
    simp_rw [heval_Q]
    rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin]
    push_cast; rfl
  have hdvd : ((p ^ d : ℕ) : ℤ) ∣ P.resultant Q d d :=
    int_dvd_of_cast_eq_mul_isIntegral (pow_pos hp.pos d) hH_prod_int hcast_eq
  have hres_prod := resultant_int_eq_sign_prod_sub hdegP hdegQ hfacP hfacQ
  have hres_ne : P.resultant Q d d ≠ 0 := by
    intro h0
    have h0c : (P.resultant Q d d : ℂ) = 0 := by simp [h0]
    rw [hres_prod] at h0c
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Finset.prod_ne_zero_iff.mpr fun i _ =>
        Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hdisj i j).symm)) h0c
  have hdvd_abs : ((p ^ d : ℕ) : ℤ) ∣ |P.resultant Q d d| := by
    rcases abs_choice (P.resultant Q d d) with h | h <;> rw [h]
    · exact hdvd
    · exact dvd_neg.mpr hdvd
  have habs_ge : ((p ^ d : ℕ) : ℤ) ≤ |P.resultant Q d d| :=
    Int.le_of_dvd (abs_pos.mpr hres_ne) hdvd_abs
  have hnorm : ‖(P.resultant Q d d : ℂ)‖ = ‖∏ i : Fin d, ∏ j : Fin d, (s j - r i)‖ := by
    rw [hres_prod, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [← hnorm, Complex.norm_intCast]
  exact_mod_cast habs_ge

/-! ### Main Cantor–Straus confluent Vandermonde inequality -/

private lemma pow_root_ne_pow_root {F : Type*} [Field F] [CharZero F] {α : F}
    (hα_int : IsIntegral ℤ α) {d : ℕ} (αs : Fin d → ℂ) (hR : ∃ i₀ : Fin d, 1 < ‖αs i₀‖)
    {a b : ℕ} (hab : a < b)
    (ha_fac : (minpoly ℤ (α ^ a)).map (Int.castRingHom ℂ) = ∏ i, (X - C (αs i ^ a)))
    (hb_fac : (minpoly ℤ (α ^ b)).map (Int.castRingHom ℂ) = ∏ i, (X - C (αs i ^ b)))
    (i j : Fin d) : αs i ^ a ≠ αs j ^ b := by
  intro heq
  have hcomp : Int.castRingHom ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) := RingHom.ext_int _ _
  have hmapQ : ∀ n : ℕ,
      (minpoly ℤ (α ^ n)).map (Int.castRingHom ℚ) = minpoly ℚ (α ^ n) := fun n => by
    simpa [algebraMap_int_eq] using
      (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hα_int.pow n)).symm
  have hroot : ∀ {n : ℕ} {z : ℂ},
      (minpoly ℤ (α ^ n)).map (Int.castRingHom ℂ) = ∏ l, (X - C (αs l ^ n)) →
      ∀ l : Fin d, z = αs l ^ n → aeval z (minpoly ℚ (α ^ n)) = 0 := by
    intro n z hfac l rfl
    have h1 : ((minpoly ℤ (α ^ n)).map (Int.castRingHom ℂ)).eval (αs l ^ n) = 0 := by
      rw [hfac, eval_prod]; exact prod_eq_zero (mem_univ l) (by simp)
    rw [hcomp, ← Polynomial.map_map, hmapQ n] at h1
    simpa [aeval_def, eval_map] using h1
  have hpoly : minpoly ℚ (α ^ a) = minpoly ℚ (α ^ b) :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (hα_int.pow a).tower_top)
      (hroot ha_fac i rfl) (minpoly.monic (hα_int.pow a).tower_top)).trans
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (hα_int.pow b).tower_top)
        (hroot hb_fac j heq)
        (minpoly.monic (hα_int.pow b).tower_top)).symm
  have hC : (minpoly ℤ (α ^ a)).map (Int.castRingHom ℂ) =
      (minpoly ℤ (α ^ b)).map (Int.castRingHom ℂ) := by
    rw [hcomp, ← Polynomial.map_map, hmapQ a, hpoly, ← hmapQ b, Polynomial.map_map, ← hcomp]
  obtain ⟨i₀, hi₀⟩ := hR
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image univ (fun l : Fin d => ‖αs l‖) ⟨i₀, mem_univ _⟩
  have hR1 : 1 < ‖αs imax‖ := lt_of_lt_of_le hi₀ (himax i₀ (mem_univ _))
  have hroot_in : ((minpoly ℤ (α ^ b)).map (Int.castRingHom ℂ)).eval (αs imax ^ b) = 0 := by
    rw [hb_fac, eval_prod]; exact prod_eq_zero (mem_univ imax) (by simp)
  rw [← hC, ha_fac, eval_prod, Finset.prod_eq_zero_iff] at hroot_in
  obtain ⟨l, _, hl⟩ := hroot_in
  have heql : αs imax ^ b = αs l ^ a := sub_eq_zero.mp (by simpa using hl)
  have hle : ‖αs imax‖ ^ b ≤ ‖αs imax‖ ^ a := by
    rw [← norm_pow, heql, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (himax l (mem_univ _)) a
  exact (pow_lt_pow_right₀ hR1 hab).not_ge hle

namespace NumberField

/-- **Cantor–Straus confluent Vandermonde inequality.** Let $\alpha$ be an algebraic integer in a
characteristic-zero field $F$ of degree $d = [\mathbb{Q}(\alpha) : \mathbb{Q}] \ge 1$ that is
nonzero and not a root of unity. For any integer $m \ge 1$ and any nonempty finite set
$\mathcal{P}$ of primes such that $[\mathbb{Q}(\alpha^p) : \mathbb{Q}] = d$ for every
$p \in \mathcal{P}$, setting $k = |\mathcal{P}|$ and $N = d(m + k)$, we have
$$m \sum_{p \in \mathcal{P}} \log p
  \le \frac{m^2 + k}{2} \log N - \sum_{t=0}^{m-1} \log(t!) - \frac{1}{2} \log(m!)
      + (m + k)\left(m + \sum_{p \in \mathcal{P}} p\right) \log M(\alpha).$$ -/
theorem cantorStraus_log_mahlerMeasure_ineq {F : Type*} [Field F] [CharZero F]
    {α : F} (hα_int : IsIntegral ℤ α) (hα0 : α ≠ 0) (hnot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1)
    {m : ℕ} (hm : 1 ≤ m) {Pset : Finset ℕ} (hP_ne : Pset.Nonempty)
    (hP_prime : ∀ p ∈ Pset, p.Prime)
    (hdeg_eq : ∀ p ∈ Pset, (minpoly ℚ (α ^ p)).natDegree = (minpoly ℚ α).natDegree) :
    let d := (minpoly ℚ α).natDegree
    let k := Pset.card
    let N := d * (m + k)
    (m : ℝ) * (∑ p ∈ Pset, Real.log (p : ℝ)) ≤
      (((m : ℝ) ^ 2 + (k : ℝ)) / 2) * Real.log (N : ℝ) -
        (∑ t ∈ range m, Real.log ((t ! : ℕ) : ℝ)) -
        Real.log ((m ! : ℕ) : ℝ) / 2 +
        ((m : ℝ) + (k : ℝ)) * ((m : ℝ) + ∑ p ∈ Pset, (p : ℝ)) *
          Real.log (TauCeti.mahlerMeasure α) := by
  intro d k N
  have hα_q : IsIntegral ℚ α := hα_int.tower_top
  have hd_pos : 0 < d := minpoly.natDegree_pos hα_q
  have hk_pos : 0 < k := hP_ne.card_pos
  have hN_pos : 0 < N := Nat.mul_pos hd_pos (by omega)
  -- Enumerate the d distinct complex roots of P = minpoly ℤ α.
  set P : ℤ[X] := minpoly ℤ α
  have hP_mon : P.Monic := minpoly.monic hα_int
  have hP_mapQ : P.map (Int.castRingHom ℚ) = minpoly ℚ α := by
    simpa [P, algebraMap_int_eq] using
      (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα_int).symm
  have hP_deg : P.natDegree = d := by
    rw [← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) P, hP_mapQ]
  set Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hPc_mon : Pc.Monic := hP_mon.map _
  have hPc_deg : Pc.natDegree = d := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hP_deg]
  have hroots_card : Pc.roots.card = d := by
    rw [← (IsAlgClosed.splits Pc).natDegree_eq_card_roots, hPc_deg]
  let αs : Fin d → ℂ := fun i => Pc.roots.toList.get ⟨i.val, by simp [hroots_card]⟩
  have hms : Pc.roots = (univ : Finset (Fin d)).val.map αs := by
    have h2 : Pc.roots.toList = (List.finRange d).map αs :=
      List.ext_get (by simp [hroots_card]) fun i _ _ => by simp [αs]
    rw [← Multiset.coe_toList Pc.roots, h2, ← Multiset.map_coe]
    rfl
  have hPc_fac : Pc = ∏ i : Fin d, (X - C (αs i)) := by
    rw [(IsAlgClosed.splits Pc).eq_prod_roots_of_monic hPc_mon, hms, Multiset.map_map,
      ← Finset.prod_eq_multiset_prod]
    rfl
  have hαs_inj : Function.Injective αs := by
    have hsep : Pc.Separable := by
      have hcomp : Int.castRingHom ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) :=
        RingHom.ext_int _ _
      rw [show Pc = (minpoly ℚ α).map (algebraMap ℚ ℂ) by
        rw [← hP_mapQ, Polynomial.map_map, ← hcomp]]
      exact (minpoly.irreducible hα_q).separable.map
    have hndL : Pc.roots.toList.Nodup :=
      Multiset.coe_nodup.mp (by rw [Multiset.coe_toList]; exact Polynomial.nodup_roots hsep)
    intro i j hij
    exact Fin.ext (by simpa using congrArg Fin.val ((List.nodup_iff_injective_get.mp hndL) hij))
  -- Mahler measure equals ∏ i, max 1 ‖αs i‖.
  have hM_eq : TauCeti.mahlerMeasure α = ∏ i : Fin d, max 1 ‖αs i‖ := by
    have hprim : TauCeti.primitiveMinpoly α = P := TauCeti.primitiveMinpoly_eq_minpoly_int hα_int
    rw [TauCeti.mahlerMeasure_def, hprim, Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
    change ‖Pc.leadingCoeff‖ * (Pc.roots.map fun a => max 1 ‖a‖).prod = _
    rw [hPc_mon.leadingCoeff, norm_one, one_mul, hms, Multiset.map_map,
      ← Finset.prod_eq_multiset_prod]
    rfl
  have hlogM_eq : Real.log (TauCeti.mahlerMeasure α) = ∑ i : Fin d, Real.log (max 1 ‖αs i‖) := by
    rw [hM_eq, Real.log_prod fun i _ => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne']
  have hM_gt_one : 1 < TauCeti.mahlerMeasure α := by
    refine lt_of_le_of_ne (TauCeti.one_le_mahlerMeasure α) (Ne.symm fun hm1 => ?_)
    rcases (TauCeti.mahlerMeasure_eq_one_iff hα_q.isAlgebraic).mp hm1 with rfl | ⟨n, hn, hxn⟩
    · exact hα0 rfl
    · exact hnot n hn hxn
  have hR_gt_one : ∃ i₀ : Fin d, 1 < ‖αs i₀‖ := by
    by_contra hall; push Not at hall
    have hle1 : TauCeti.mahlerMeasure α ≤ 1 := by
      rw [hM_eq]
      exact Finset.prod_le_one₀ (fun i _ => (by positivity : (0 : ℝ) ≤ max 1 ‖αs i‖))
        fun i _ => max_le le_rfl (hall i)
    linarith
  -- Order the primes in Pset strictly: ps : Fin k → ℕ.
  let ps : Fin k → ℕ := fun u => Pset.orderEmbOfFin rfl u
  have hps_mem : ∀ u : Fin k, ps u ∈ Pset := fun u => Pset.orderEmbOfFin_mem rfl u
  have hps_prime : ∀ u : Fin k, (ps u).Prime := fun u => hP_prime _ (hps_mem u)
  have hps_strict : StrictMono ps := (Pset.orderEmbOfFin rfl).strictMono
  have hps_sum_log : ∑ u : Fin k, Real.log (ps u : ℝ) = ∑ p ∈ Pset, Real.log (p : ℝ) := by
    have h1 : ∑ u : Fin k, Real.log (ps u : ℝ) = ∑ p : Pset, Real.log (p.val : ℝ) :=
      Fintype.sum_equiv (Pset.orderIsoOfFin rfl) _ _ fun _ => rfl
    exact h1.trans (Finset.sum_coe_sort Pset (fun p => Real.log (p : ℝ)))
  have hps_sum_val : ∑ u : Fin k, (ps u : ℝ) = ∑ p ∈ Pset, (p : ℝ) := by
    have h1 : ∑ u : Fin k, (ps u : ℝ) = ∑ p : Pset, (p.val : ℝ) :=
      Fintype.sum_equiv (Pset.orderIsoOfFin rfl) _ _ fun _ => rfl
    exact h1.trans (Finset.sum_coe_sort Pset (fun p => (p : ℝ)))
  -- For each u : Fin k, get factorization and mod-(ps u) congruence of Pp u.
  let Pp : Fin k → ℤ[X] := fun u => minpoly ℤ (α ^ ps u)
  have hPp_mon : ∀ u : Fin k, (Pp u).Monic := fun u => minpoly.monic (hα_int.pow (ps u))
  have hPp_deg : ∀ u : Fin k, (Pp u).natDegree = d := fun u => by
    have hmapQ : (Pp u).map (Int.castRingHom ℚ) = minpoly ℚ (α ^ ps u) := by
      simpa [Pp, algebraMap_int_eq] using
        (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hα_int.pow (ps u))).symm
    rw [← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) (Pp u), hmapQ]
    exact hdeg_eq _ (hps_mem u)
  have hPp_info : ∀ u : Fin k,
      Function.Injective (fun i : Fin d => αs i ^ ps u) ∧
      (Pp u).map (Int.castRingHom ℂ) = ∏ i : Fin d, (X - C (αs i ^ ps u)) ∧
      ∀ j : ℕ, (ps u : ℤ) ∣ (Pp u).coeff j - P.coeff j := fun u =>
    minpoly_int_prime_pow_roots_and_cong hα_int rfl hPc_fac (hps_prime u) (hdeg_eq _ (hps_mem u))
  have hPp_inj : ∀ u : Fin k, Function.Injective (fun i : Fin d => αs i ^ ps u) :=
    fun u => (hPp_info u).1
  have hPp_fac : ∀ u : Fin k,
      (Pp u).map (Int.castRingHom ℂ) = ∏ i : Fin d, (X - C (αs i ^ ps u)) :=
    fun u => (hPp_info u).2.1
  have hPp_cong : ∀ u : Fin k, ∀ j : ℕ, (ps u : ℤ) ∣ (Pp u).coeff j - P.coeff j :=
    fun u => (hPp_info u).2.2
  have hP1_fac : (minpoly ℤ (α ^ 1)).map (Int.castRingHom ℂ) = ∏ i, (X - C (αs i ^ 1)) := by
    simpa [pow_one] using hPc_fac
  have hdisj_P_Pp : ∀ u : Fin k, ∀ i j : Fin d, αs i ≠ αs j ^ ps u := fun u i j => by
    simpa [pow_one] using pow_root_ne_pow_root hα_int αs hR_gt_one (hps_prime u).one_lt
      hP1_fac (hPp_fac u) i j
  have hdisj_Pp_Pp : ∀ u v : Fin k, u < v → ∀ i j : Fin d, αs i ^ ps u ≠ αs j ^ ps v :=
    fun u v huv i j => pow_root_ne_pow_root hα_int αs hR_gt_one (hps_strict huv)
      (hPp_fac u) (hPp_fac v) i j
  -- Construct the confluent Vandermonde matrix V of size N = d * (m + k).
  let rtot : ℕ := (k + 1) * d
  let nodeIdx : Fin (k + 1) × Fin d ≃ Fin rtot := finProdFinEquiv
  let a : Fin rtot → ℂ := fun idx =>
    let (b, i) := nodeIdx.symm idx
    if h : b.val = 0 then αs i else αs i ^ ps ⟨b.val - 1, by omega⟩
  let mult : Fin rtot → ℕ := fun idx =>
    let (b, _) := nodeIdx.symm idx
    if b.val = 0 then m else 1
  have hsum_mult : ∑ idx : Fin rtot, mult idx = N := by
    rw [← Equiv.sum_comp nodeIdx]
    simp only [mult, Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    have hsplit : ∑ b : Fin (k + 1), ∑ _ : Fin d, (if b.val = 0 then m else 1) =
        (∑ _ : Fin d, m) + ∑ u : Fin k, ∑ _ : Fin d, 1 := by
      rw [Fin.sum_univ_succ]
      simp
    rw [hsplit]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, N]
    ring
  set V := Matrix.confluentVandermonde a mult
  -- Step 4: Lower bound on ‖V.det‖ via det_confluentVandermonde and resultant/discriminant bounds.
  have hdet_lb : (∏ u : Fin k, ((ps u : ℝ) ^ d) ^ m) ≤ ‖V.det‖ := by
    rw [Matrix.det_confluentVandermonde a mult, norm_prod]
    simp_rw [norm_prod]
    have hord : ∀ x y : Fin (k + 1) × Fin d,
        nodeIdx x < nodeIdx y ↔ x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2) := fun ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ => by
      change i₁.val + d * b₁.val < i₂.val + d * b₂.val ↔
        b₁.val < b₂.val ∨ (b₁ = b₂ ∧ i₁.val < i₂.val)
      refine ⟨fun h => ?_, ?_⟩
      · by_cases h1 : b₁.val < b₂.val
        · exact Or.inl h1
        · by_cases h2 : b₁.val = b₂.val
          · exact Or.inr ⟨Fin.ext h2, by nlinarith⟩
          · have : b₂.val + 1 ≤ b₁.val := by omega
            exfalso; nlinarith [i₁.isLt, i₂.isLt]
      · rintro (h1 | ⟨h1, h2⟩)
        · have : b₁.val + 1 ≤ b₂.val := h1; nlinarith [i₁.isLt, i₂.isLt]
        · rw [h1]; nlinarith
    let blk (b₁ b₂ : Fin (k + 1)) : ℝ := ∏ i₁ : Fin d, ∏ i₂ : Fin d,
      ‖if nodeIdx (b₁, i₁) < nodeIdx (b₂, i₂) then
        (a (nodeIdx (b₂, i₂)) - a (nodeIdx (b₁, i₁))) ^
          (mult (nodeIdx (b₁, i₁)) * mult (nodeIdx (b₂, i₂))) else 1‖
    have hone_prod : ∀ {ι : Type} (s : Finset ι) (g : ι → ℝ),
        (∀ i ∈ s, 1 ≤ g i) → 1 ≤ ∏ i ∈ s, g i := fun s g hg => by
      simpa using Finset.prod_le_prod₀ (fun _ _ => zero_le_one) hg
    have hreidx : (∏ idx₁ : Fin rtot, ∏ idx₂ : Fin rtot,
        ‖if idx₁ < idx₂ then (a idx₂ - a idx₁) ^ (mult idx₁ * mult idx₂) else 1‖) =
        blk 0 0 * (∏ u : Fin k, blk 0 u.succ) *
          (∏ u : Fin k, ∏ b₂ : Fin (k + 1), blk u.succ b₂) := by
      rw [← Equiv.prod_comp nodeIdx]
      simp_rw [← Equiv.prod_comp nodeIdx, Fintype.prod_prod_type]
      rw [Fin.prod_univ_succ]
      have hs0 : (∏ i₁ : Fin d, ∏ b₂ : Fin (k + 1), ∏ i₂ : Fin d,
          ‖if nodeIdx (0, i₁) < nodeIdx (b₂, i₂) then
            (a (nodeIdx (b₂, i₂)) - a (nodeIdx (0, i₁))) ^
              (mult (nodeIdx (0, i₁)) * mult (nodeIdx (b₂, i₂))) else 1‖) =
          blk 0 0 * ∏ u : Fin k, blk 0 u.succ := by
        simp_rw [Fin.prod_univ_succ, Finset.prod_mul_distrib]
        exact congrArg (blk 0 0 * ·) Finset.prod_comm
      have hsu : ∀ u : Fin k, (∏ i₁ : Fin d, ∏ b₂ : Fin (k + 1), ∏ i₂ : Fin d,
          ‖if nodeIdx (u.succ, i₁) < nodeIdx (b₂, i₂) then
            (a (nodeIdx (b₂, i₂)) - a (nodeIdx (u.succ, i₁))) ^
              (mult (nodeIdx (u.succ, i₁)) * mult (nodeIdx (b₂, i₂))) else 1‖) =
          ∏ b₂ : Fin (k + 1), blk u.succ b₂ := fun _ => Finset.prod_comm
      simp_rw [hs0, hsu]
    have hD1 : 1 ≤ blk 0 0 := by
      have heq : blk 0 0 = ‖∏ i₁ : Fin d, ∏ i₂ ∈ Ioi i₁, (αs i₂ - αs i₁)‖ ^ (m * m) := by
        dsimp [blk]; rw [norm_prod, ← Finset.prod_pow]
        refine prod_congr rfl fun i₁ _ => ?_
        rw [norm_prod, ← Finset.prod_pow,
          show (Ioi i₁ : Finset (Fin d)) = univ.filter (i₁ < ·) by ext x; simp,
          Finset.prod_filter]
        refine prod_congr rfl fun i₂ _ => ?_
        by_cases hlt : i₁ < i₂
        · have ho : nodeIdx (0, i₁) < nodeIdx (0, i₂) := (hord _ _).mpr (Or.inr ⟨rfl, hlt⟩)
          simp [ho, hlt, a, mult, norm_pow]
        · have ho : ¬ nodeIdx (0, i₁) < nodeIdx (0, i₂) := fun h => by
            rcases (hord _ _).mp h with h1 | ⟨_, h2⟩ <;> [exact lt_irrefl _ h1; exact hlt h2]
          simp [ho, hlt]
      rw [heq]
      exact one_le_pow₀ (norm_prod_sub_ge_one_of_monic_int_discr hP_mon hαs_inj hPc_fac)
    have hD2 : (∏ u : Fin k, ((ps u : ℝ) ^ d) ^ m) ≤ ∏ u : Fin k, blk 0 u.succ := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun u _ => ?_
      have heq : blk 0 u.succ = ‖∏ i₁ : Fin d, ∏ i₂ : Fin d, (αs i₂ ^ ps u - αs i₁)‖ ^ m := by
        dsimp [blk]; rw [norm_prod, ← Finset.prod_pow]
        refine prod_congr rfl fun i₁ _ => ?_
        rw [norm_prod, ← Finset.prod_pow]
        refine prod_congr rfl fun i₂ _ => ?_
        have ho : nodeIdx (0, i₁) < nodeIdx (u.succ, i₂) :=
          (hord _ _).mpr (Or.inl (Fin.succ_pos u))
        simp [ho, a, mult, norm_pow]
      rw [heq]
      exact pow_le_pow_left₀ (by positivity)
        (norm_prod_sub_ge_prime_pow_of_cong hP_mon hP_deg (hPp_deg u)
          (hdisj_P_Pp u) hPc_fac (hPp_fac u) (hps_prime u) (hPp_cong u)) m
    have hD34 : 1 ≤ ∏ u : Fin k, ∏ b₂ : Fin (k + 1), blk u.succ b₂ := by
      refine hone_prod _ _ fun u _ => hone_prod _ _ fun b₂ _ => ?_
      refine Fin.cases ?_ (fun v => ?_) b₂
      · refine hone_prod _ _ fun i₁ _ => hone_prod _ _ fun i₂ _ => ?_
        have hno : ¬ nodeIdx (u.succ, i₁) < nodeIdx (0, i₂) := fun h => by
          rcases (hord _ _).mp h with h1 | ⟨h1, _⟩
          · exact Nat.not_lt_zero _ h1
          · exact Fin.succ_ne_zero u h1
        simp [hno]
      · rcases lt_trichotomy u v with huv | rfl | hvu
        · have heq : blk u.succ v.succ =
              ‖∏ i₁ : Fin d, ∏ i₂ : Fin d, (αs i₂ ^ ps v - αs i₁ ^ ps u)‖ := by
            dsimp [blk]; rw [norm_prod]
            refine prod_congr rfl fun i₁ _ => ?_
            rw [norm_prod]
            refine prod_congr rfl fun i₂ _ => ?_
            have ho : nodeIdx (u.succ, i₁) < nodeIdx (v.succ, i₂) :=
              (hord _ _).mpr (Or.inl (Fin.succ_lt_succ_iff.mpr huv))
            simp [ho, a, mult]
          rw [heq]
          exact norm_prod_sub_ge_one_of_monic_int_resultant
            (hPp_deg u) (hPp_deg v) (hdisj_Pp_Pp u v huv) (hPp_fac u) (hPp_fac v)
        · have heq : blk u.succ u.succ =
              ‖∏ i₁ : Fin d, ∏ i₂ ∈ Ioi i₁, (αs i₂ ^ ps u - αs i₁ ^ ps u)‖ := by
            dsimp [blk]; rw [norm_prod]
            refine prod_congr rfl fun i₁ _ => ?_
            rw [norm_prod,
              show (Ioi i₁ : Finset (Fin d)) = univ.filter (i₁ < ·) by ext x; simp,
              Finset.prod_filter]
            refine prod_congr rfl fun i₂ _ => ?_
            by_cases hlt : i₁ < i₂
            · have ho : nodeIdx (u.succ, i₁) < nodeIdx (u.succ, i₂) :=
                (hord _ _).mpr (Or.inr ⟨rfl, hlt⟩)
              simp [ho, hlt, a, mult]
            · have hno : ¬ nodeIdx (u.succ, i₁) < nodeIdx (u.succ, i₂) := fun h => by
                rcases (hord _ _).mp h with h1 | ⟨_, h2⟩ <;> [exact lt_irrefl _ h1; exact hlt h2]
              simp [hno, hlt]
          rw [heq]
          exact norm_prod_sub_ge_one_of_monic_int_discr
            (hPp_mon u) (hPp_inj u) (hPp_fac u)
        · refine hone_prod _ _ fun i₁ _ => hone_prod _ _ fun i₂ _ => ?_
          have hno : ¬ nodeIdx (u.succ, i₁) < nodeIdx (v.succ, i₂) := fun h => by
            rcases (hord _ _).mp h with h1 | ⟨h1, _⟩
            · exact lt_asymm (Fin.succ_lt_succ_iff.mpr hvu) h1
            · exact hvu.ne (Fin.succ_inj.mp h1).symm
          simp [hno]
    rw [hreidx]
    calc ∏ u : Fin k, ((ps u : ℝ) ^ d) ^ m
        = 1 * (∏ u : Fin k, ((ps u : ℝ) ^ d) ^ m) * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul hD1 hD2 (by positivity) (by positivity))
          hD34 zero_le_one (by positivity)
  -- Step 5: Upper bound on ‖V.det‖ via Hadamard's inequality.
  let rowB (idx : Fin rtot) (t : ℕ) : ℝ :=
    max 1 ‖a idx‖ ^ N * Real.sqrt ((N : ℝ) / ((t : ℝ) + 1)) * ((N : ℝ) ^ t / (t ! : ℝ))
  have hrow_le : ∀ (idx : Fin rtot) (t : Fin (mult idx)),
      ‖WithLp.toLp 2 (V (finSigmaFinEquiv ⟨idx, t⟩))‖ ≤ rowB idx t.val := fun idx t => by
    have hbound_sq : ‖WithLp.toLp 2 (V (finSigmaFinEquiv ⟨idx, t⟩))‖ ^ 2 ≤ rowB idx t.val ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      dsimp only [rowB]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hterm : ∀ j : Fin (∑ idx, mult idx), ‖V (finSigmaFinEquiv ⟨idx, t⟩) j‖ ^ 2 ≤
          (max 1 ‖a idx‖ ^ N) ^ 2 * ((j.val.choose t.val : ℝ)) ^ 2 := fun j => by
        change ‖Matrix.confluentVandermonde a mult (finSigmaFinEquiv ⟨idx, t⟩) j‖ ^ 2 ≤ _
        rw [Matrix.confluentVandermonde_finSigmaFinEquiv, norm_mul, norm_natCast, norm_pow,
          mul_pow, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← pow_mul, ← pow_mul]
        exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
          (pow_le_pow_right₀ (le_max_left _ _) (by omega : (j.val - t.val) * 2 ≤ N * 2))
      calc ∑ j : Fin (∑ idx, mult idx), ‖V (finSigmaFinEquiv ⟨idx, t⟩) j‖ ^ 2
          ≤ ∑ j : Fin (∑ idx, mult idx), (max 1 ‖a idx‖ ^ N) ^ 2 * ((j.val.choose t.val : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = (max 1 ‖a idx‖ ^ N) ^ 2 * ∑ j ∈ range N, ((j.choose t.val : ℝ)) ^ 2 := by
            rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => ((j.choose t.val : ℝ)) ^ 2),
              hsum_mult]
        _ ≤ (max 1 ‖a idx‖ ^ N) ^ 2 *
              (((N : ℝ) / ((t.val : ℝ) + 1)) * ((N : ℝ) ^ t.val / (t.val ! : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_range_choose_sq_le N t.val) (sq_nonneg _)
        _ = _ := by ring
    exact le_of_sq_le_sq hbound_sq (by positivity)
  have hprod_le : ‖V.det‖ ≤ ∏ idx : Fin rtot, ∏ t : Fin (mult idx), rowB idx t.val := by
    refine (Matrix.norm_det_le_prod_norm_toLp V).trans ?_
    rw [← Equiv.prod_comp finSigmaFinEquiv, Fintype.prod_sigma]
    exact Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
      fun idx _ => Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun t _ => hrow_le idx t
  -- Step 6: Take logarithms of both sides and simplify.
  have hlb_pos : 0 < ∏ u : Fin k, ((ps u : ℝ) ^ d) ^ m :=
    Finset.prod_pos fun u _ => pow_pos (pow_pos (Nat.cast_pos.mpr (hps_prime u).pos) d) m
  have hlog_ineq := Real.log_le_log hlb_pos (hdet_lb.trans hprod_le)
  have hlog_lhs : Real.log (∏ u : Fin k, ((ps u : ℝ) ^ d) ^ m) =
      (d : ℝ) * ((m : ℝ) * ∑ p ∈ Pset, Real.log (p : ℝ)) := by
    rw [Real.log_prod fun u _ => (pow_pos (pow_pos (Nat.cast_pos.mpr (hps_prime u).pos) d) m).ne']
    simp_rw [Real.log_pow]
    rw [← hps_sum_log, Finset.mul_sum, Finset.mul_sum]
    exact sum_congr rfl fun u _ => by ring
  have hterm_pos : ∀ (idx : Fin rtot) (t : ℕ), 0 < rowB idx t := fun idx t => by
    have h1 : (0 : ℝ) < max 1 ‖a idx‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h2 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have h3 : (0 : ℝ) < (t ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    dsimp [rowB]; positivity
  have hlog_rhs : Real.log (∏ idx : Fin rtot, ∏ t : Fin (mult idx), rowB idx t.val) =
      (d : ℝ) * ((((m : ℝ) ^ 2 + (k : ℝ)) / 2) * Real.log (N : ℝ) -
        (∑ t ∈ range m, Real.log ((t ! : ℕ) : ℝ)) -
        Real.log ((m ! : ℕ) : ℝ) / 2 +
        ((m : ℝ) + (k : ℝ)) * ((m : ℝ) + ∑ p ∈ Pset, (p : ℝ)) *
          Real.log (TauCeti.mahlerMeasure α)) := by
    rw [Real.log_prod fun idx _ => (Finset.prod_pos fun t _ => hterm_pos idx t.val).ne']
    have hinner_log : ∀ idx : Fin rtot, Real.log (∏ t : Fin (mult idx), rowB idx t.val) =
        ∑ t : Fin (mult idx), Real.log (rowB idx t.val) := fun idx =>
      Real.log_prod fun t _ => (hterm_pos idx t.val).ne'
    simp_rw [hinner_log]
    let logTerm (idx : Fin rtot) (t : ℕ) : ℝ :=
      (N : ℝ) * Real.log (max 1 ‖a idx‖) + ((1 / 2 : ℝ) + (t : ℝ)) * Real.log (N : ℝ) -
        Real.log ((t : ℝ) + 1) / 2 - Real.log ((t ! : ℕ) : ℝ)
    have hterm_log : ∀ (idx : Fin rtot) (t : ℕ), Real.log (rowB idx t) = logTerm idx t := by
      intro idx t
      have h1 : (0 : ℝ) < max 1 ‖a idx‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h2 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have h3 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have h4 : (0 : ℝ) < (t ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      dsimp only [rowB, logTerm]
      rw [Real.log_mul (mul_pos (pow_pos h1 N) (Real.sqrt_pos.mpr (div_pos h2 h3))).ne'
          (div_pos (pow_pos h2 t) h4).ne',
        Real.log_mul (pow_pos h1 N).ne' (Real.sqrt_pos.mpr (div_pos h2 h3)).ne',
        Real.log_pow, Real.log_sqrt (div_pos h2 h3).le, Real.log_div h2.ne' h3.ne',
        Real.log_div (pow_pos h2 t).ne' h4.ne', Real.log_pow]; ring
    simp_rw [hterm_log]
    rw [← Equiv.sum_comp nodeIdx, Fintype.sum_prod_type, Fin.sum_univ_succ]
    have hsum_t_cast : ∑ t ∈ range m, ((1 / 2 : ℝ) + (t : ℝ)) = (m : ℝ) ^ 2 / 2 := by
      have hnat : ((2 * ∑ t ∈ range m, t : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by simpa [mul_comm] using Finset.sum_range_id_mul_two m)
      push_cast [Nat.cast_sub hm] at hnat
      have h1 : ∑ t ∈ range m, (t : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by linarith
      rw [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul, h1]; ring
    have hsum_log_succ : ∑ t ∈ range m, Real.log ((t : ℝ) + 1) = Real.log ((m ! : ℕ) : ℝ) := by
      rw [← Real.log_prod (f := fun t : ℕ => (t : ℝ) + 1) fun t _ => by positivity]
      congr 1; exact_mod_cast Finset.prod_range_add_one_eq_factorial m
    have hfin_sum : ∀ {n₁ n₂ : ℕ} (_h : n₁ = n₂) (g : ℕ → ℝ),
        ∑ t : Fin n₁, g t.val = ∑ t ∈ range n₂, g t := by
      rintro _ _ rfl g; exact Fin.sum_univ_eq_sum_range g _
    have hblk0 : (∑ i : Fin d, ∑ t : Fin (mult (nodeIdx (0, i))), logTerm (nodeIdx (0, i)) t.val) =
        (m : ℝ) * (N : ℝ) * Real.log (TauCeti.mahlerMeasure α) +
          (d : ℝ) * (((m : ℝ) ^ 2 / 2) * Real.log (N : ℝ) -
            Real.log ((m ! : ℕ) : ℝ) / 2 - ∑ t ∈ range m, Real.log ((t ! : ℕ) : ℝ)) := by
      have hinner : ∀ i : Fin d,
          (∑ t : Fin (mult (nodeIdx (0, i))), logTerm (nodeIdx (0, i)) t.val) =
          (m : ℝ) * ((N : ℝ) * Real.log (max 1 ‖αs i‖)) +
            (((m : ℝ) ^ 2 / 2) * Real.log (N : ℝ) -
              Real.log ((m ! : ℕ) : ℝ) / 2 - ∑ t ∈ range m, Real.log ((t ! : ℕ) : ℝ)) := fun i => by
        dsimp only [logTerm, a]
        simp only [Equiv.symm_apply_apply, Fin.val_zero, ↓reduceDIte]
        rw [hfin_sum (by simp [mult] : mult (nodeIdx (0, i)) = m) (fun t =>
          (N : ℝ) * Real.log (max 1 ‖αs i‖) + ((1 / 2 : ℝ) + (t : ℝ)) * Real.log (N : ℝ) -
            Real.log ((t : ℝ) + 1) / 2 - Real.log ((t ! : ℕ) : ℝ))]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, card_range,
          nsmul_eq_mul, ← Finset.sum_mul, ← Finset.sum_div, hsum_t_cast, hsum_log_succ]; ring
      simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [show ∑ i : Fin d, (m : ℝ) * ((N : ℝ) * Real.log (max 1 ‖αs i‖)) =
          (m : ℝ) * (N : ℝ) * Real.log (TauCeti.mahlerMeasure α) by
        rw [hlogM_eq, Finset.mul_sum]; exact sum_congr rfl fun i _ => by ring]
    have hblk1 : (∑ u : Fin k, ∑ i : Fin d, ∑ t : Fin (mult (nodeIdx (u.succ, i))),
          logTerm (nodeIdx (u.succ, i)) t.val) =
        (N : ℝ) * (∑ p ∈ Pset, (p : ℝ)) * Real.log (TauCeti.mahlerMeasure α) +
          (d : ℝ) * (((k : ℝ) / 2) * Real.log (N : ℝ)) := by
      have hinner : ∀ (u : Fin k) (i : Fin d),
          (∑ t : Fin (mult (nodeIdx (u.succ, i))), logTerm (nodeIdx (u.succ, i)) t.val) =
          (N : ℝ) * (ps u : ℝ) * Real.log (max 1 ‖αs i‖) + (1 / 2 : ℝ) * Real.log (N : ℝ) := by
        intro u i; dsimp only [logTerm, a]
        simp only [Equiv.symm_apply_apply, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte,
          Nat.add_sub_cancel, Fin.eta]
        rw [hfin_sum (by simp [mult] : mult (nodeIdx (u.succ, i)) = 1) (fun t =>
          (N : ℝ) * Real.log (max 1 ‖αs i ^ ps u‖) + ((1 / 2 : ℝ) + (t : ℝ)) * Real.log (N : ℝ) -
            Real.log ((t : ℝ) + 1) / 2 - Real.log ((t ! : ℕ) : ℝ)), Finset.sum_range_one]
        simp only [Nat.cast_zero, add_zero, zero_add, Real.log_one, zero_div, sub_zero,
          Nat.factorial_zero, Nat.cast_one, norm_pow]
        have hmax_pow : max (1 : ℝ) (‖αs i‖ ^ ps u) = max (1 : ℝ) ‖αs i‖ ^ ps u := by
          rcases le_total (1 : ℝ) ‖αs i‖ with h | h
          · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
          · rw [max_eq_left h, one_pow, max_eq_left (pow_le_one₀ (norm_nonneg _) h)]
        rw [hmax_pow, Real.log_pow]; ring
      simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [show ∑ u : Fin k, ∑ i : Fin d, (N : ℝ) * (ps u : ℝ) * Real.log (max 1 ‖αs i‖) =
          (N : ℝ) * (∑ p ∈ Pset, (p : ℝ)) * Real.log (TauCeti.mahlerMeasure α) by
        rw [← hps_sum_val, Finset.mul_sum, Finset.sum_mul]
        exact sum_congr rfl fun u _ => by rw [hlogM_eq, Finset.mul_sum]]; ring
    rw [hblk0, hblk1, show (N : ℝ) = (d : ℝ) * ((m : ℝ) + (k : ℝ)) by simp [N]]; ring
  rw [hlog_lhs, hlog_rhs] at hlog_ineq
  exact le_of_mul_le_mul_left hlog_ineq (Nat.cast_pos.mpr hd_pos)

private lemma sum_log_pow_div_factorial_le {m N : ℕ} (hm : 2 ≤ m) (hN : m ≤ N) :
    ∑ k ∈ range m, Real.log ((N : ℝ) ^ k / (k ! : ℝ)) ≤
      ((m : ℝ) ^ 2 / 2) * Real.log (Real.exp 2 * (N : ℝ) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ k ∈ range m,
      Real.log ((N : ℝ) ^ k / (k ! : ℝ)) ≤
        (k : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) + (m : ℝ) / Real.exp 1 := by
    intro k _
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Real.log_one,
        CharP.cast_eq_zero, zero_mul, zero_add]
      positivity
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hfact_le : ((k : ℝ) ^ k) / (k ! : ℝ) ≤ Real.exp (k : ℝ) :=
        (single_le_sum (f := fun i => (k : ℝ) ^ i / (i ! : ℝ)) (fun _ _ => by positivity)
          (mem_range.mpr (Nat.lt_succ_self k))).trans
          (Real.sum_le_exp_of_nonneg (by positivity) (k + 1))
      have hpow_le : (N : ℝ) ^ k / (k ! : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
        rw [show (N : ℝ) ^ k / (k ! : ℝ) = ((N : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k ! : ℝ)) by
          rw [div_pow]; field_simp [hk_pos.ne'],
          mul_div_assoc, mul_pow, ← Real.exp_natCast_mul, mul_one, mul_comm (Real.exp (k : ℝ))]
        exact mul_le_mul_of_nonneg_left hfact_le (by positivity)
      have hlog1 : Real.log ((N : ℝ) ^ k / (k ! : ℝ)) ≤
          (k : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / (k : ℝ)) :=
        (Real.log_le_log (by positivity) hpow_le).trans_eq (Real.log_pow _ k)
      have hsplit : Real.log (Real.exp 1 * (N : ℝ) / (k : ℝ)) =
          Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) + Real.log ((m : ℝ) / (k : ℝ)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; field_simp [hm_pos.ne', hk_pos.ne']
      have hlog_mk : Real.log ((m : ℝ) / (k : ℝ)) ≤ (m : ℝ) / (Real.exp 1 * (k : ℝ)) := by
        have h2 := Real.log_le_sub_one_of_pos
          (show 0 < (m : ℝ) / (Real.exp 1 * (k : ℝ)) by positivity)
        rw [show (m : ℝ) / (Real.exp 1 * (k : ℝ)) = ((m : ℝ) / (k : ℝ)) / Real.exp 1 by ring,
          Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at h2
        rw [div_div, mul_comm (k : ℝ) (Real.exp 1)] at h2
        linarith
      calc Real.log ((N : ℝ) ^ k / (k ! : ℝ))
        _ ≤ (k : ℝ) * (Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) +
            (m : ℝ) / (Real.exp 1 * (k : ℝ))) :=
            hlog1.trans (hsplit ▸ mul_le_mul_of_nonneg_left (add_le_add_right hlog_mk _) hk_pos.le)
        _ = (k : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) + (m : ℝ) / Real.exp 1 := by
            field_simp [hk_pos.ne']
  have hsum_le : ∑ k ∈ range m, Real.log ((N : ℝ) ^ k / (k ! : ℝ)) ≤
      (∑ k ∈ range m, (k : ℝ)) * Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) +
      (m : ℝ) ^ 2 / Real.exp 1 := by
    refine (sum_le_sum hterm).trans_eq ?_
    rw [sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul]; ring
  have hsum_k : (∑ k ∈ range m, (k : ℝ)) ≤ (m : ℝ) ^ 2 / 2 := by
    have h1 : ((2 * ∑ k ∈ range m, k : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast (by rw [mul_comm, Finset.sum_range_id_mul_two])
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at h1; nlinarith
  have hlog_nonneg : 0 ≤ Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) := by
    apply Real.log_nonneg; rw [mul_div_assoc]
    exact one_le_mul_of_one_le_of_one_le (by linarith [Real.exp_one_gt_d9])
      ((one_le_div hm_pos).mpr (Nat.cast_le.mpr hN))
  have h2_div_e : (m : ℝ) ^ 2 / Real.exp 1 ≤ (m : ℝ) ^ 2 / 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [Real.exp_one_gt_d9])
  have hlog_exp2 : Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) + 1 =
      Real.log (Real.exp 2 * (N : ℝ) / (m : ℝ)) := by
    rw [show Real.exp 2 * (N : ℝ) / (m : ℝ) = Real.exp 1 * (Real.exp 1 * (N : ℝ) / (m : ℝ)) by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; ring,
      Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, add_comm]
  calc ∑ k ∈ range m, Real.log ((N : ℝ) ^ k / (k ! : ℝ))
    _ ≤ ((m : ℝ) ^ 2 / 2) * Real.log (Real.exp 1 * (N : ℝ) / (m : ℝ)) + (m : ℝ) ^ 2 / 2 :=
        hsum_le.trans (add_le_add (mul_le_mul_of_nonneg_right hsum_k hlog_nonneg) h2_div_e)
    _ = ((m : ℝ) ^ 2 / 2) * Real.log (Real.exp 2 * (N : ℝ) / (m : ℝ)) := by rw [← hlog_exp2]; ring

/-- **Cantor–Straus confluent Vandermonde inequality (asymptotic factorial-bound form)**:
for a nonzero non-cyclotomic algebraic integer `α` in a characteristic-zero field, multiplicity
`m ≥ 1`, and a finite set of primes `P` preserving the degree of `α ^ p`, bounds
`m * ∑_{p ∈ P} log p` without requiring `P.Nonempty`. -/
theorem cantorStraus_log_mahlerMeasure_exp_ineq {F : Type*} [Field F] [CharZero F]
    {α : F} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) (hnot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1)
    {m : ℕ} (hm : 1 ≤ m) {P : Finset ℕ} (hP_prime : ∀ p ∈ P, p.Prime)
    (hP_deg : ∀ p ∈ P, (minpoly ℚ (α ^ p)).natDegree = (minpoly ℚ α).natDegree) :
    (m : ℝ) * (∑ p ∈ P, Real.log (p : ℝ)) ≤
      (if m = 1 then 0 else ((m : ℝ) ^ 2 / 2) *
        Real.log (Real.exp 2 * ((m + P.card : ℕ) : ℝ) *
          ((minpoly ℚ α).natDegree : ℝ) / (m : ℝ))) +
      (((m + P.card : ℕ) : ℝ) / 2) *
        Real.log (((m + P.card : ℕ) : ℝ) * ((minpoly ℚ α).natDegree : ℝ)) +
      ((m + P.card : ℕ) : ℝ) * ((m : ℝ) + ∑ p ∈ P, (p : ℝ)) *
        Real.log (TauCeti.mahlerMeasure α) := by
  have hd_pos : 0 < (minpoly ℚ α).natDegree := minpoly.natDegree_pos hα.tower_top
  have hlogM_nn : 0 ≤ Real.log (TauCeti.mahlerMeasure α) :=
    Real.log_nonneg (TauCeti.one_le_mahlerMeasure α)
  by_cases hP_ne : P.Nonempty
  · have hcs := cantorStraus_log_mahlerMeasure_ineq hα h0 hnot hm hP_ne hP_prime hP_deg
    dsimp only at hcs; set d := (minpoly ℚ α).natDegree; set k := P.card; set N := d * (m + k)
    have hlogm_nn : 0 ≤ Real.log ((m ! : ℕ) : ℝ) / 2 :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.factorial_pos m)) (by norm_num)
    have hN_cast : (N : ℝ) = ((m + k : ℕ) : ℝ) * (d : ℝ) := by push_cast [N]; ring
    split_ifs with hm1
    · subst hm1; simp only [Nat.cast_one, one_pow, range_one, sum_singleton, Nat.factorial_zero,
        Real.log_one, sub_zero, Nat.factorial_one, zero_div, zero_add] at hcs ⊢
      rw [hN_cast] at hcs; push_cast at hcs ⊢; linarith
    · have hm2 : 2 ≤ m := by omega
      have hNm : m ≤ N := by
        simpa [N, mul_comm] using (Nat.le_add_right m k).trans (Nat.le_mul_of_pos_right _ hd_pos)
      have hsum_t_id : ∑ t ∈ range m, Real.log ((N : ℝ) ^ t / (t ! : ℝ)) =
          ((m : ℝ) * ((m : ℝ) - 1) / 2) * Real.log (N : ℝ) -
            ∑ t ∈ range m, Real.log ((t ! : ℕ) : ℝ) := by
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd_pos (by omega))
        have hterm : ∀ t ∈ range m, Real.log ((N : ℝ) ^ t / (t ! : ℝ)) =
            (t : ℝ) * Real.log (N : ℝ) - Real.log ((t ! : ℕ) : ℝ) := fun t _ => by
          rw [Real.log_div (pow_ne_zero _ hN_pos.ne')
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)), Real.log_pow]
        have h1 : ((2 * ∑ t ∈ range m, t : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by
          exact_mod_cast (by rw [mul_comm, Finset.sum_range_id_mul_two])
        push_cast [Nat.cast_sub hm] at h1
        have h2 : ∑ t ∈ range m, (t : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by linarith
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, h2]
      have hfact := hsum_t_id ▸ sum_log_pow_div_factorial_le hm2 hNm
      have hsplit : (((m : ℝ) ^ 2 + (k : ℝ)) / 2) * Real.log (N : ℝ) =
          ((m : ℝ) * ((m : ℝ) - 1) / 2) * Real.log (N : ℝ) +
            (((m + k : ℕ) : ℝ) / 2) * Real.log (N : ℝ) := by push_cast; ring
      rw [hsplit, hN_cast] at hcs; rw [hN_cast, ← mul_assoc (Real.exp 2)] at hfact
      push_cast at hcs hfact ⊢; linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP_ne]
    simp only [Finset.sum_empty, Finset.card_empty, add_zero, mul_zero]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hlog1 : 0 ≤ Real.log ((m : ℝ) * ((minpoly ℚ α).natDegree : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast Nat.mul_pos hm hd_pos)
    have hlog2 : 0 ≤ Real.log (Real.exp 2 * (m : ℝ) * ((minpoly ℚ α).natDegree : ℝ) / (m : ℝ)) := by
      rw [show Real.exp 2 * (m : ℝ) * ((minpoly ℚ α).natDegree : ℝ) / (m : ℝ) =
        Real.exp 2 * ((minpoly ℚ α).natDegree : ℝ) by field_simp [hm_pos.ne']]
      exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num))
        (by exact_mod_cast hd_pos))
    have h1 : 0 ≤ (if m = 1 then 0 else ((m : ℝ) ^ 2 / 2) * Real.log (Real.exp 2 * (m : ℝ) *
        ((minpoly ℚ α).natDegree : ℝ) / (m : ℝ))) := by split_ifs <;> positivity
    positivity

end NumberField

/-- **Cantor–Straus confluent Vandermonde inequality.** Let $\alpha \in \mathbb{C}$ be an
algebraic integer of degree $d = [\mathbb{Q}(\alpha) : \mathbb{Q}] \ge 1$ that is nonzero and not
a root of unity. For any integer $m \ge 1$ and any nonempty finite set $\mathcal{P}$ of primes
such that $[\mathbb{Q}(\alpha^p) : \mathbb{Q}] = d$ for every $p \in \mathcal{P}$, setting
$k = |\mathcal{P}|$ and $N = d(m + k)$, we have
$$m \sum_{p \in \mathcal{P}} \log p
  \le \frac{m^2 + k}{2} \log N - \sum_{t=0}^{m-1} \log(t!) - \frac{1}{2} \log(m!)
      + (m + k)\left(m + \sum_{p \in \mathcal{P}} p\right) \log M(\alpha).$$ -/
theorem cantorStraus_log_mahlerMeasure_ineq {α : ℂ} (hα_int : IsIntegral ℤ α)
    (hα0 : α ≠ 0) (hnot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1) {m : ℕ} (hm : 1 ≤ m)
    {Pset : Finset ℕ} (hP_ne : Pset.Nonempty) (hP_prime : ∀ p ∈ Pset, p.Prime)
    (hdeg_eq : ∀ p ∈ Pset, (minpoly ℚ (α ^ p)).natDegree = (minpoly ℚ α).natDegree) :
    let d := (minpoly ℚ α).natDegree
    let k := Pset.card
    let N := d * (m + k)
    (m : ℝ) * (∑ p ∈ Pset, Real.log (p : ℝ)) ≤
      (((m : ℝ) ^ 2 + (k : ℝ)) / 2) * Real.log (N : ℝ) -
        (∑ t ∈ range m, Real.log ((t ! : ℕ) : ℝ)) -
        Real.log ((m ! : ℕ) : ℝ) / 2 +
        ((m : ℝ) + (k : ℝ)) * ((m : ℝ) + ∑ p ∈ Pset, (p : ℝ)) *
          Real.log (TauCeti.mahlerMeasure α) :=
  NumberField.cantorStraus_log_mahlerMeasure_ineq hα_int hα0 hnot hm hP_ne hP_prime hdeg_eq

end PaperLib
