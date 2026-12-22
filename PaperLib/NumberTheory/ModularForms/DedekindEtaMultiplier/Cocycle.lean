module

public import PaperLib.NumberTheory.ModularForms.DedekindEtaMultiplier.Basic

import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol
import PaperLib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Knopp's Explicit Multiplier System: $S$-Cocycle Law

This module proves the left-multiplication cocycle law `ModularForm.etaMultiplier_S_mul` for
Knopp's explicit multiplier $\nu_\eta$ under $S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$.

## Main declarations

- `ModularForm.etaMultiplier_S_mul`: left-multiplication cocycle law for `etaMultiplier` under
  `ModularGroup.S`.

## References

- M. I. Knopp, *Modular Functions in Analytic Number Theory*, Markham, 1970, Chapter 3.
* Kazuhide Matsuda, *Analogue of the theta group $Γ_θ$*, arXiv:2602.22471 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open UpperHalfPlane hiding I
open Complex
open scoped MatrixGroups ModularForm Real

namespace ModularForm

private lemma SL_det_entries (M : SL(2, ℤ)) : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
  have h := M.det_coe
  rwa [Matrix.det_fin_two] at h

private lemma gcd_natAbs_eq_one_of_det {x y : ℤ} (h : IsCoprime x y) :
    x.gcd y.natAbs = 1 := by
  have h1 : Int.gcd x y = 1 := Int.isCoprime_iff_gcd_eq_one.mp h
  change x.natAbs.gcd (y.natAbs : ℤ).natAbs = 1
  rwa [Int.natAbs_natCast]

private lemma exp_pi_I_div_12_mul_int_eq {k l : ℤ} (hkl : (24 : ℤ) ∣ k - l) :
    Complex.exp (π * I / 12 * (k : ℂ)) = Complex.exp (π * I / 12 * (l : ℂ)) := by
  have hdiff : Complex.exp (π * I / 12 * ((k - l : ℤ) : ℂ)) = 1 := by
    obtain ⟨m, hm⟩ := hkl
    have harg : (π : ℂ) * I / 12 * ((k - l : ℤ) : ℂ) = (m : ℤ) * (2 * (π : ℂ) * I) := by
      rw [hm]
      push_cast
      ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hsum : (π : ℂ) * I / 12 * (k : ℂ) =
      π * I / 12 * ((k - l : ℤ) : ℂ) + π * I / 12 * (l : ℂ) := by
    push_cast
    ring
  rw [hsum, Complex.exp_add, hdiff, one_mul]

private lemma exp_pi_I_div_12_mul_int_eq_neg {k l : ℤ} (hkl : (k - l) % 24 = 12) :
    Complex.exp (π * I / 12 * (k : ℂ)) = -Complex.exp (π * I / 12 * (l : ℂ)) := by
  have hdvd : (24 : ℤ) ∣ k - (l + 12) := by omega
  have h1 := exp_pi_I_div_12_mul_int_eq hdvd
  have hadd : (π : ℂ) * I / 12 * ((l + 12 : ℤ) : ℂ) =
      π * I + π * I / 12 * (l : ℂ) := by
    push_cast
    ring
  rw [h1, hadd, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]

private lemma dvd_3_of_zmod3_eq_zero {n : ℤ} (hn : (n : ZMod 3) = 0) : (3 : ℤ) ∣ n := by
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mp hn

private lemma zmod3_delta_odd_odd :
    ∀ a b c d : ZMod 3, a * d - b * c = 1 →
      ((-c + b) * a - (-d) * b * (a ^ 2 - 1) - 3 * a) -
        (((a + d) * c - b * d * (c ^ 2 - 1) - 3 * c) - 3) = 0 := by
  decide

private lemma zmod3_delta_even_odd :
    ∀ a b c d : ZMod 3, a * d - b * c = 1 →
      ((-c + b) * a - (-d) * b * (a ^ 2 - 1) + 3 * b - 3 - 3 * a * b) -
        (((a + d) * c - b * d * (c ^ 2 - 1) - 3 * c) - 3) = 0 := by
  decide

private lemma S_mul_entries (M : SL(2, ℤ)) :
    (ModularGroup.S * M) 0 0 = -M 1 0 ∧ (ModularGroup.S * M) 0 1 = -M 1 1 ∧
      (ModularGroup.S * M) 1 0 = M 0 0 ∧ (ModularGroup.S * M) 1 1 = M 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]

private lemma etaMultiplier_S_mul_odd_zero (M : SL(2, ℤ)) (hc : Odd (M 1 0))
    (ha : M 0 0 = 0) :
    etaMultiplier (ModularGroup.S * M) =
      (if (M 1 0 = 0 ∧ M 1 1 = -1) ∨ (0 < M 1 0 ∧ M 0 0 < 0) then -1 else 1) *
        Complex.exp (-π * I / 4) * etaMultiplier M := by
  have hdet := SL_det_entries M
  have hbc : (M 0 1 = -1 ∧ M 1 0 = 1) ∨ (M 0 1 = 1 ∧ M 1 0 = -1) := by
    rw [ha, zero_mul, zero_sub] at hdet
    have hmul : (-M 0 1) * M 1 0 = 1 := by linarith
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by linarith, h2⟩
    · exact Or.inr ⟨by linarith, h2⟩
  obtain ⟨h00, h01, h10, h11⟩ := S_mul_entries M
  have hsgn : (if (M 1 0 = 0 ∧ M 1 1 = -1) ∨ (0 < M 1 0 ∧ M 0 0 < 0) then (-1 : ℂ) else 1) = 1 := by
    rw [ite_eq_right]
    rintro (⟨hc0, _⟩ | ⟨_, ha0⟩)
    · rw [hc0] at hc; exact (by decide : ¬Odd (0 : ℤ)) hc
    · omega
  set d : ℤ := M 1 1
  rw [hsgn, one_mul, etaMultiplier_def, etaMultiplier_def, h00, h01, h10, h11, ha]
  simp only [Int.not_odd_zero, ↓reduceIte, hc]
  rcases hbc with ⟨hb, hc1⟩ | ⟨hb, hc1⟩
  · rw [hb, hc1, jacobiSub_neg_one_right, ite_eq_right (by omega : ¬(0 : ℤ) < 0),
      jacobiStar_one_right]
    simp only [Int.cast_one, one_mul]
    rw [show M 1 1 = d from rfl]
    have hexp :
        Complex.exp (-π * I / 4) *
            Complex.exp (π * I / 12 * (((0 + d) * 1 - -1 * d * (1 ^ 2 - 1) - 3 * 1 : ℤ) : ℂ)) =
          Complex.exp (π * I / 12 *
            (((-1 + -1) * 0 - -d * -1 * (0 ^ 2 - 1) + 3 * -1 - 3 - 3 * 0 * -1 : ℤ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    exact hexp.symm
  · rw [hb, hc1, jacobiSub_one_right, jacobiStar_neg_one_right]
    simp only [Int.cast_one, one_mul]
    rw [show M 1 1 = d from rfl]
    have hexp :
        Complex.exp (-π * I / 4) *
            Complex.exp (π * I / 12 *
              (((0 + d) * -1 - d * ((-1) ^ 2 - 1) - 3 * -1 : ℤ) : ℂ)) =
          Complex.exp (π * I / 12 *
            (((- -1 + 1) * 0 - -d * 1 * (0 ^ 2 - 1) + 3 * 1 - 3 - 3 * 0 * 1 : ℤ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    exact hexp.symm

private lemma jacobiSym_eq_of_odd_odd_det {a b c d : ℤ} (hdet : a * d - b * c = 1)
    (ha : Odd a) (hc : Odd c) :
    jacobiSym b a.natAbs =
      (if 0 < c ∧ a < 0 then -1 else 1) *
        (if a % 4 = 3 ∧ c % 4 = 1 then -1 else 1) * jacobiSym d c.natAbs := by
  have hcop_ca : IsCoprime c a := ⟨-b, d, by linear_combination hdet⟩
  have ha_odd : Odd a.natAbs := Int.natAbs_odd.mpr ha
  have hc_odd : Odd c.natAbs := Int.natAbs_odd.mpr hc
  have ha_ne : a ≠ 0 := by intro h; rw [h] at ha; exact (by decide : ¬Odd (0 : ℤ)) ha
  have hc_ne : c ≠ 0 := by intro h; rw [h] at hc; exact (by decide : ¬Odd (0 : ℤ)) hc
  have hbc_mod : (b * c) % a.natAbs = (-1 : ℤ) % a.natAbs := by
    have hdvd : (a.natAbs : ℤ) ∣ b * c - (-1) := by
      have ha_dvd : (a.natAbs : ℤ) ∣ a := Int.natAbs_dvd.mpr dvd_rfl
      exact dvd_trans ha_dvd ⟨d, by linarith⟩
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
  have hjac_bc : jacobiSym b a.natAbs * jacobiSym c a.natAbs = ZMod.χ₄ a.natAbs := by
    rw [← jacobiSym.mul_left, jacobiSym.mod_left' hbc_mod, jacobiSym.at_neg_one ha_odd]
  have hc_sq : jacobiSym c a.natAbs ^ 2 = 1 :=
    jacobiSym.sq_one (gcd_natAbs_eq_one_of_det hcop_ca)
  have hb_eq : jacobiSym b a.natAbs = ZMod.χ₄ a.natAbs * jacobiSym c a.natAbs := by
    calc jacobiSym b a.natAbs
      _ = jacobiSym b a.natAbs * jacobiSym c a.natAbs ^ 2 := by rw [hc_sq, mul_one]
      _ = (jacobiSym b a.natAbs * jacobiSym c a.natAbs) * jacobiSym c a.natAbs := by ring
      _ = ZMod.χ₄ a.natAbs * jacobiSym c a.natAbs := by rw [hjac_bc]
  have had_mod : (a * d) % c.natAbs = (1 : ℤ) % c.natAbs := by
    have hdvd : (c.natAbs : ℤ) ∣ a * d - 1 := by
      have hc_dvd : (c.natAbs : ℤ) ∣ c := Int.natAbs_dvd.mpr dvd_rfl
      exact dvd_trans hc_dvd ⟨b, by linarith⟩
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
  have hd_eq : jacobiSym d c.natAbs = jacobiSym a c.natAbs := by
    have h1 : jacobiSym a c.natAbs * jacobiSym d c.natAbs = 1 := by
      rw [← jacobiSym.mul_left, jacobiSym.mod_left' had_mod, jacobiSym.one_left]
    have ha_sq : jacobiSym a c.natAbs ^ 2 = 1 :=
      jacobiSym.sq_one (gcd_natAbs_eq_one_of_det hcop_ca.symm)
    calc jacobiSym d c.natAbs
      _ = jacobiSym a c.natAbs ^ 2 * jacobiSym d c.natAbs := by rw [ha_sq, one_mul]
      _ = jacobiSym a c.natAbs * (jacobiSym a c.natAbs * jacobiSym d c.natAbs) := by ring
      _ = jacobiSym a c.natAbs := by rw [h1, mul_one]
  rw [hb_eq, hd_eq]
  have hqr : jacobiSym (c.natAbs : ℤ) a.natAbs =
      (-1 : ℤ) ^ (c.natAbs / 2 * (a.natAbs / 2)) * jacobiSym (a.natAbs : ℤ) c.natAbs :=
    jacobiSym.quadratic_reciprocity hc_odd ha_odd
  have hχa : (ZMod.χ₄ a.natAbs : ℤ) = (-1 : ℤ) ^ (a.natAbs / 2) :=
    ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp ha_odd)
  have hχc : (ZMod.χ₄ c.natAbs : ℤ) = (-1 : ℤ) ^ (c.natAbs / 2) :=
    ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hc_odd)
  have hca_nat : a.natAbs % 4 = 1 ∨ a.natAbs % 4 = 3 :=
    Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ha_odd)
  have hcc_nat : c.natAbs % 4 = 1 ∨ c.natAbs % 4 = 3 :=
    Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hc_odd)
  rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos <;>
    rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · have ha_sym : jacobiSym a c.natAbs = ZMod.χ₄ c.natAbs * jacobiSym (a.natAbs : ℤ) c.natAbs := by
      conv_lhs => rw [show a = -(a.natAbs : ℤ) from by omega]
      exact jacobiSym.neg (a.natAbs : ℤ) hc_odd
    have hc_sym : jacobiSym c a.natAbs = ZMod.χ₄ a.natAbs * jacobiSym (c.natAbs : ℤ) a.natAbs := by
      conv_lhs => rw [show c = -(c.natAbs : ℤ) from by omega]
      exact jacobiSym.neg (c.natAbs : ℤ) ha_odd
    rw [hc_sym, ha_sym, hqr, ← mul_assoc, ZMod.χ₄_natCast_mul_self ha_odd, one_mul]
    rw [ite_eq_right (by omega : ¬ (0 < c ∧ a < 0)), one_mul, hχc]
    rcases hca_nat with ha4 | ha4 <;> rcases hcc_nat with hc4 | hc4
    · have ha_m4 : a % 4 = 3 := by omega
      have hc_m4 : c % 4 = 3 := by omega
      have hev1 : Even (c.natAbs / 2 * (a.natAbs / 2)) := by
        rw [Nat.even_mul]; left; exact Nat.even_iff.mpr (by omega)
      have hev2 : Even (c.natAbs / 2) := Nat.even_iff.mpr (by omega)
      rw [ite_eq_right (by omega : ¬ (a % 4 = 3 ∧ c % 4 = 1)), one_mul, hev1.neg_one_pow,
        hev2.neg_one_pow, one_mul]
    · have ha_m4 : a % 4 = 3 := by omega
      have hc_m4 : c % 4 = 1 := by omega
      have hev1 : Even (c.natAbs / 2 * (a.natAbs / 2)) := by
        rw [Nat.even_mul]; right; exact Nat.even_iff.mpr (by omega)
      have hodd2 : Odd (c.natAbs / 2) := Nat.odd_iff.mpr (by omega)
      rw [ite_eq_left ⟨ha_m4, hc_m4⟩, hev1.neg_one_pow, hodd2.neg_one_pow]
      ring
    · have ha_m4 : a % 4 = 1 := by omega
      have hc_m4 : c % 4 = 3 := by omega
      have hev1 : Even (c.natAbs / 2 * (a.natAbs / 2)) := by
        rw [Nat.even_mul]; left; exact Nat.even_iff.mpr (by omega)
      have hev2 : Even (c.natAbs / 2) := Nat.even_iff.mpr (by omega)
      rw [ite_eq_right (by omega : ¬ (a % 4 = 3 ∧ c % 4 = 1)), one_mul, hev1.neg_one_pow,
        hev2.neg_one_pow, one_mul]
    · have ha_m4 : a % 4 = 1 := by omega
      have hc_m4 : c % 4 = 1 := by omega
      have hodd1 : Odd (c.natAbs / 2 * (a.natAbs / 2)) :=
        (Nat.odd_iff.mpr (by omega)).mul (Nat.odd_iff.mpr (by omega))
      have hodd2 : Odd (c.natAbs / 2) := Nat.odd_iff.mpr (by omega)
      rw [ite_eq_right (by omega : ¬ (a % 4 = 3 ∧ c % 4 = 1)), one_mul, hodd1.neg_one_pow,
        hodd2.neg_one_pow]
  · have ha_sym : jacobiSym a c.natAbs = ZMod.χ₄ c.natAbs * jacobiSym (a.natAbs : ℤ) c.natAbs := by
      conv_lhs => rw [show a = -(a.natAbs : ℤ) from by omega]
      exact jacobiSym.neg (a.natAbs : ℤ) hc_odd
    have hc_sym : jacobiSym c a.natAbs = jacobiSym (c.natAbs : ℤ) a.natAbs := by
      conv_lhs => rw [show c = (c.natAbs : ℤ) from by omega]
    rw [hc_sym, ha_sym, hqr, hχa, hχc, ite_eq_left (⟨hc_pos, ha_neg⟩ : 0 < c ∧ a < 0)]
    rcases hca_nat with ha4 | ha4 <;> rcases hcc_nat with hc4 | hc4
    · have ha_m4 : a % 4 = 3 := by omega
      have hc_m4 : c % 4 = 1 := by omega
      have hev1 : Even (c.natAbs / 2 * (a.natAbs / 2)) := by
        rw [Nat.even_mul]; left; exact Nat.even_iff.mpr (by omega)
      have hev_a : Even (a.natAbs / 2) := Nat.even_iff.mpr (by omega)
      have hev_c : Even (c.natAbs / 2) := Nat.even_iff.mpr (by omega)
      rw [ite_eq_left ⟨ha_m4, hc_m4⟩, hev1.neg_one_pow, hev_a.neg_one_pow, hev_c.neg_one_pow]
      ring
    · have ha_m4 : a % 4 = 3 := by omega
      have hc_m4 : c % 4 = 3 := by omega
      have hev1 : Even (c.natAbs / 2 * (a.natAbs / 2)) := by
        rw [Nat.even_mul]; right; exact Nat.even_iff.mpr (by omega)
      have hev_a : Even (a.natAbs / 2) := Nat.even_iff.mpr (by omega)
      have hodd_c : Odd (c.natAbs / 2) := Nat.odd_iff.mpr (by omega)
      rw [ite_eq_right (by omega : ¬ (a % 4 = 3 ∧ c % 4 = 1)), hev1.neg_one_pow, hev_a.neg_one_pow,
        hodd_c.neg_one_pow]
      ring
    · have ha_m4 : a % 4 = 1 := by omega
      have hc_m4 : c % 4 = 1 := by omega
      have hev1 : Even (c.natAbs / 2 * (a.natAbs / 2)) := by
        rw [Nat.even_mul]; left; exact Nat.even_iff.mpr (by omega)
      have hodd_a : Odd (a.natAbs / 2) := Nat.odd_iff.mpr (by omega)
      have hev_c : Even (c.natAbs / 2) := Nat.even_iff.mpr (by omega)
      rw [ite_eq_right (by omega : ¬ (a % 4 = 3 ∧ c % 4 = 1)), hev1.neg_one_pow, hodd_a.neg_one_pow,
        hev_c.neg_one_pow]
      ring
    · have ha_m4 : a % 4 = 1 := by omega
      have hc_m4 : c % 4 = 3 := by omega
      have hodd1 : Odd (c.natAbs / 2 * (a.natAbs / 2)) :=
        (Nat.odd_iff.mpr (by omega)).mul (Nat.odd_iff.mpr (by omega))
      have hodd_a : Odd (a.natAbs / 2) := Nat.odd_iff.mpr (by omega)
      have hodd_c : Odd (c.natAbs / 2) := Nat.odd_iff.mpr (by omega)
      rw [ite_eq_right (by omega : ¬ (a % 4 = 3 ∧ c % 4 = 1)), hodd1.neg_one_pow,
        hodd_a.neg_one_pow, hodd_c.neg_one_pow]
      ring
  · have ha_sym : jacobiSym a c.natAbs = jacobiSym (a.natAbs : ℤ) c.natAbs := by
      conv_lhs => rw [show a = (a.natAbs : ℤ) from by omega]
    have hc_sym : jacobiSym c a.natAbs = ZMod.χ₄ a.natAbs * jacobiSym (c.natAbs : ℤ) a.natAbs := by
      conv_lhs => rw [show c = -(c.natAbs : ℤ) from by omega]
      exact jacobiSym.neg (c.natAbs : ℤ) ha_odd
    rw [hc_sym, ha_sym, hqr, ← mul_assoc, ZMod.χ₄_natCast_mul_self ha_odd, one_mul]
    rw [ite_eq_right (by omega : ¬ (0 < c ∧ a < 0)), one_mul]
    rcases hca_nat with ha4 | ha4 <;> rcases hcc_nat with hc4 | hc4
    · have ha_m4 : a % 4 = 1 := by omega
      have hc_m4 : c % 4 = 3 := by omega
      have hev1 : Even (c.natAbs / 2 * (a.natAbs / 2)) := by
        rw [Nat.even_mul]; left; exact Nat.even_iff.mpr (by omega)
      rw [ite_eq_right (by omega : ¬ (a % 4 = 3 ∧ c % 4 = 1)), one_mul, hev1.neg_one_pow, one_mul]
    · have ha_m4 : a % 4 = 1 := by omega
      have hc_m4 : c % 4 = 1 := by omega
      have hev1 : Even (c.natAbs / 2 * (a.natAbs / 2)) := by
        rw [Nat.even_mul]; right; exact Nat.even_iff.mpr (by omega)
      rw [ite_eq_right (by omega : ¬ (a % 4 = 3 ∧ c % 4 = 1)), one_mul, hev1.neg_one_pow, one_mul]
    · have ha_m4 : a % 4 = 3 := by omega
      have hc_m4 : c % 4 = 3 := by omega
      have hev1 : Even (c.natAbs / 2 * (a.natAbs / 2)) := by
        rw [Nat.even_mul]; left; exact Nat.even_iff.mpr (by omega)
      rw [ite_eq_right (by omega : ¬ (a % 4 = 3 ∧ c % 4 = 1)), one_mul, hev1.neg_one_pow, one_mul]
    · have ha_m4 : a % 4 = 3 := by omega
      have hc_m4 : c % 4 = 1 := by omega
      have hodd1 : Odd (c.natAbs / 2 * (a.natAbs / 2)) :=
        (Nat.odd_iff.mpr (by omega)).mul (Nat.odd_iff.mpr (by omega))
      rw [ite_eq_left ⟨ha_m4, hc_m4⟩, hodd1.neg_one_pow]
  · have ha_sym : jacobiSym a c.natAbs = jacobiSym (a.natAbs : ℤ) c.natAbs := by
      conv_lhs => rw [show a = (a.natAbs : ℤ) from by omega]
    have hc_sym : jacobiSym c a.natAbs = jacobiSym (c.natAbs : ℤ) a.natAbs := by
      conv_lhs => rw [show c = (c.natAbs : ℤ) from by omega]
    rw [hc_sym, ha_sym, hqr, hχa, ite_eq_right (by omega : ¬ (0 < c ∧ a < 0)), one_mul]
    rcases hca_nat with ha4 | ha4 <;> rcases hcc_nat with hc4 | hc4
    · have ha_m4 : a % 4 = 1 := by omega
      have hc_m4 : c % 4 = 1 := by omega
      have hev1 : Even (c.natAbs / 2 * (a.natAbs / 2)) := by
        rw [Nat.even_mul]; left; exact Nat.even_iff.mpr (by omega)
      have hev_a : Even (a.natAbs / 2) := Nat.even_iff.mpr (by omega)
      rw [ite_eq_right (by omega : ¬ (a % 4 = 3 ∧ c % 4 = 1)), one_mul, hev1.neg_one_pow,
        hev_a.neg_one_pow, one_mul, one_mul]
    · have ha_m4 : a % 4 = 1 := by omega
      have hc_m4 : c % 4 = 3 := by omega
      have hev1 : Even (c.natAbs / 2 * (a.natAbs / 2)) := by
        rw [Nat.even_mul]; right; exact Nat.even_iff.mpr (by omega)
      have hev_a : Even (a.natAbs / 2) := Nat.even_iff.mpr (by omega)
      rw [ite_eq_right (by omega : ¬ (a % 4 = 3 ∧ c % 4 = 1)), one_mul, hev1.neg_one_pow,
        hev_a.neg_one_pow, one_mul, one_mul]
    · have ha_m4 : a % 4 = 3 := by omega
      have hc_m4 : c % 4 = 1 := by omega
      have hev1 : Even (c.natAbs / 2 * (a.natAbs / 2)) := by
        rw [Nat.even_mul]; left; exact Nat.even_iff.mpr (by omega)
      have hodd_a : Odd (a.natAbs / 2) := Nat.odd_iff.mpr (by omega)
      rw [ite_eq_left ⟨ha_m4, hc_m4⟩, hev1.neg_one_pow, hodd_a.neg_one_pow]
      ring
    · have ha_m4 : a % 4 = 3 := by omega
      have hc_m4 : c % 4 = 3 := by omega
      have hodd1 : Odd (c.natAbs / 2 * (a.natAbs / 2)) :=
        (Nat.odd_iff.mpr (by omega)).mul (Nat.odd_iff.mpr (by omega))
      have hodd_a : Odd (a.natAbs / 2) := Nat.odd_iff.mpr (by omega)
      rw [ite_eq_right (by omega : ¬ (a % 4 = 3 ∧ c % 4 = 1)), one_mul, hodd1.neg_one_pow,
        hodd_a.neg_one_pow]
      ring

private lemma etaMultiplier_S_mul_odd_odd (M : SL(2, ℤ)) (hc : Odd (M 1 0))
    (ha : Odd (M 0 0)) :
    etaMultiplier (ModularGroup.S * M) =
      (if (M 1 0 = 0 ∧ M 1 1 = -1) ∨ (0 < M 1 0 ∧ M 0 0 < 0) then -1 else 1) *
        Complex.exp (-π * I / 4) * etaMultiplier M := by
  have hdet := SL_det_entries M
  obtain ⟨h00, h01, h10, h11⟩ := S_mul_entries M
  have hc_ne : M 1 0 ≠ 0 := by intro h0; rw [h0] at hc; exact (by decide : ¬Odd (0 : ℤ)) hc
  have hsgn :
      (if (M 1 0 = 0 ∧ M 1 1 = -1) ∨ (0 < M 1 0 ∧ M 0 0 < 0) then (-1 : ℂ) else 1) =
        ((if 0 < M 1 0 ∧ M 0 0 < 0 then (-1 : ℤ) else 1 : ℤ) : ℂ) := by
    simp [hc_ne]
  rw [hsgn, etaMultiplier_def, etaMultiplier_def, h00, h01, h10, h11]
  simp only [ha, hc, ↓reduceIte]
  set a := M 0 0
  set b := M 0 1
  set c := M 1 0
  set d := M 1 1
  set E1 : ℤ := (-c + b) * a - (-d) * b * (a ^ 2 - 1) - 3 * a
  set E2 : ℤ := (a + d) * c - b * d * (c ^ 2 - 1) - 3 * c
  have hE3 : Complex.exp (-π * I / 4) * Complex.exp (π * I / 12 * (E2 : ℂ)) =
      Complex.exp (π * I / 12 * ((E2 - 3 : ℤ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [mul_assoc _ (Complex.exp (-π * I / 4)),
    mul_left_comm (Complex.exp (-π * I / 4)) (jacobiStar d c : ℂ), hE3]
  have hΔ3 : (3 : ℤ) ∣ E1 - (E2 - 3) := by
    refine dvd_3_of_zmod3_eq_zero ?_
    have hdet3 : (a : ZMod 3) * (d : ZMod 3) - (b : ZMod 3) * (c : ZMod 3) = 1 := by
      have h' : ((a * d - b * c : ℤ) : ZMod 3) = 1 := by rw [hdet]; simp
      push_cast at h'
      exact h'
    have hz := zmod3_delta_odd_odd a b c d hdet3
    simp only [E1, E2]
    push_cast
    exact hz
  have hΔ8 : (E1 - (E2 - 3)) % 8 = if a % 4 = 3 ∧ c % 4 = 1 then 4 else 0 := by
    have ha_sq : (8 : ℤ) ∣ a ^ 2 - 1 := by
      obtain ⟨k, hk⟩ := ha
      have : a ^ 2 - 1 = 4 * (k * (k + 1)) := by rw [hk]; ring
      rw [this]
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (2 * m + 1), by ring⟩
      · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
    have hc_sq : (8 : ℤ) ∣ c ^ 2 - 1 := by
      obtain ⟨k, hk⟩ := hc
      have : c ^ 2 - 1 = 4 * (k * (k + 1)) := by rw [hk]; ring
      rw [this]
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (2 * m + 1), by ring⟩
      · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
    have hbd8 : (8 : ℤ) ∣ b * d * (a ^ 2 + c ^ 2 - 2) := by
      have hsum : a ^ 2 + c ^ 2 - 2 = (a ^ 2 - 1) + (c ^ 2 - 1) := by ring
      rw [hsum]
      exact dvd_mul_of_dvd_right (dvd_add ha_sq hc_sq) _
    have hab_cd : (8 : ℤ) ∣ a * b - c * d + a * c := by
      have hac_odd : Odd (a * c) := ha.mul hc
      have hac_sq : (8 : ℤ) ∣ (a * c) ^ 2 - 1 := by
        obtain ⟨k, hk⟩ := hac_odd
        have : (a * c) ^ 2 - 1 = 4 * (k * (k + 1)) := by rw [hk]; ring
        rw [this]
        rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (2 * m + 1), by ring⟩
        · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
      have hmul : a * c * (a * b - c * d + a * c) =
          (a ^ 2 - 1) * (b * c) + (c ^ 2 - 1) * (-a * d) + ((a * c) ^ 2 - 1) +
            (1 - (a * d - b * c)) := by
        ring
      have h8mul : (8 : ℤ) ∣ a * c * (a * b - c * d + a * c) := by
        rw [hmul, hdet, sub_self, add_zero]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_left ha_sq _) (dvd_mul_of_dvd_left hc_sq _)) hac_sq
      obtain ⟨q, hq⟩ := h8mul
      obtain ⟨r, hr⟩ := hac_sq
      refine ⟨a * c * q - r * (a * b - c * d + a * c), ?_⟩
      linear_combination -(a * b - c * d + a * c) * hr + a * c * hq
    have hΔ_eq : E1 - (E2 - 3) =
        b * d * (a ^ 2 + c ^ 2 - 2) + (a * b - c * d + a * c) - 3 * (a - 1) * (c + 1) := by
      simp only [E1, E2]
      ring
    have hΔ_mod : (E1 - (E2 - 3)) % 8 = (-3 * (a - 1) * (c + 1)) % 8 := by
      obtain ⟨q1, hq1⟩ := hbd8
      obtain ⟨q2, hq2⟩ := hab_cd
      set X : ℤ := -3 * (a - 1) * (c + 1)
      have hsum : E1 - (E2 - 3) = 8 * (q1 + q2) + X := by
        rw [hΔ_eq, hq1, hq2]
        dsimp only [X]
        ring
      rw [hsum]
      omega
    have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by obtain ⟨k, hk⟩ := ha; omega
    have hc4 : c % 4 = 1 ∨ c % 4 = 3 := by obtain ⟨k, hk⟩ := hc; omega
    rw [hΔ_mod]
    rcases ha4 with ha1 | ha3 <;> rcases hc4 with hc1 | hc3
    · have hdvd8 : (8 : ℤ) ∣ -3 * (a - 1) * (c + 1) := by
        have ha' : (4 : ℤ) ∣ a - 1 := by omega
        have hc' : (2 : ℤ) ∣ c + 1 := by omega
        obtain ⟨qa, hqa⟩ := ha'
        obtain ⟨qc, hqc⟩ := hc'
        exact ⟨-3 * qa * qc, by
          rw [show a - 1 = 4 * qa from hqa, show c + 1 = 2 * qc from hqc]; ring⟩
      rw [ite_eq_right (by omega : ¬ (a % 4 = 3 ∧ c % 4 = 1))]
      omega
    · have hdvd8 : (8 : ℤ) ∣ -3 * (a - 1) * (c + 1) := by
        have ha' : (4 : ℤ) ∣ a - 1 := by omega
        have hc' : (4 : ℤ) ∣ c + 1 := by omega
        obtain ⟨qa, hqa⟩ := ha'
        obtain ⟨qc, hqc⟩ := hc'
        exact ⟨-6 * qa * qc, by
          rw [show a - 1 = 4 * qa from hqa, show c + 1 = 4 * qc from hqc]; ring⟩
      rw [ite_eq_right (by omega : ¬ (a % 4 = 3 ∧ c % 4 = 1))]
      omega
    · have h4a : a - 1 = 4 * (a / 4) + 2 := by omega
      have h4c : c + 1 = 4 * (c / 4) + 2 := by omega
      have hmod4 : (-3 * (a - 1) * (c + 1)) % 8 = 4 := by
        have heq : -3 * (a - 1) * (c + 1) =
            8 * (-6 * (a / 4) * (c / 4) - 3 * (a / 4) - 3 * (c / 4) - 2) + 4 := by
          rw [h4a, h4c]
          ring
        omega
      rw [ite_eq_left ⟨ha3, hc1⟩, hmod4]
    · have hdvd8 : (8 : ℤ) ∣ -3 * (a - 1) * (c + 1) := by
        have ha' : (2 : ℤ) ∣ a - 1 := by omega
        have hc' : (4 : ℤ) ∣ c + 1 := by omega
        obtain ⟨qa, hqa⟩ := ha'
        obtain ⟨qc, hqc⟩ := hc'
        exact ⟨-3 * qa * qc, by
          rw [show a - 1 = 2 * qa from hqa, show c + 1 = 4 * qc from hqc]; ring⟩
      rw [ite_eq_right (by omega : ¬ (a % 4 = 3 ∧ c % 4 = 1))]
      omega
  have hj := jacobiSym_eq_of_odd_odd_det hdet ha hc
  have hjac_star : jacobiStar b a =
      (if 0 < c ∧ a < 0 then -1 else 1) *
        (if a % 4 = 3 ∧ c % 4 = 1 then -1 else 1) * jacobiStar d c := by
    simpa [jacobiStar_def] using hj
  rw [hjac_star, Int.cast_mul, Int.cast_mul]
  by_cases hmod : a % 4 = 3 ∧ c % 4 = 1
  · have hΔ_mod24 : (E1 - (E2 - 3)) % 24 = 12 := by
      have h8' : (E1 - (E2 - 3)) % 8 = 4 := by rw [hΔ8, ite_eq_left hmod]
      obtain ⟨q, hq⟩ := hΔ3
      omega
    rw [ite_eq_left hmod, exp_pi_I_div_12_mul_int_eq_neg hΔ_mod24]
    push_cast
    ring
  · have hΔ_dvd24 : (24 : ℤ) ∣ E1 - (E2 - 3) := by
      have h8' : (E1 - (E2 - 3)) % 8 = 0 := by rw [hΔ8, ite_eq_right hmod]
      obtain ⟨q, hq⟩ := hΔ3
      omega
    rw [ite_eq_right hmod, exp_pi_I_div_12_mul_int_eq hΔ_dvd24]
    push_cast
    ring

private lemma χ₈_natAbs_eq (x : ℤ) : (ZMod.χ₈ x.natAbs : ℤ) = ZMod.χ₈ x := by
  rcases Int.natAbs_eq x with hx | hx
  · conv_rhs => rw [hx]
    simp
  · conv_rhs => rw [hx]
    rw [Int.cast_neg, ZMod.χ₈_neg, Int.cast_natCast]

private lemma neg_one_pow_reciprocity_prod (m : ℕ) {b c : ℤ} (hb : Odd b) (hc : Odd c) :
    (-1 : ℤ) ^ (m / 2 * (b.natAbs / 2) + m / 2 * (c.natAbs / 2)) *
      (if b < 0 ↔ c < 0 then (-1 : ℤ) ^ (m / 2) else 1) =
      if (b * c) % 4 = 1 then (-1 : ℤ) ^ (m / 2) else 1 := by
  have hb_ne : b ≠ 0 := by intro h; rw [h] at hb; exact (by decide : ¬Odd (0 : ℤ)) hb
  have hc_ne : c ≠ 0 := by intro h; rw [h] at hc; exact (by decide : ¬Odd (0 : ℤ)) hc
  have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by obtain ⟨t, ht⟩ := hb; omega
  have hc4 : c % 4 = 1 ∨ c % 4 = 3 := by obtain ⟨t, ht⟩ := hc; omega
  have hpow_add : (-1 : ℤ) ^ (m / 2 * (b.natAbs / 2) + m / 2 * (c.natAbs / 2)) =
      ((-1 : ℤ) ^ (b.natAbs / 2 + c.natAbs / 2)) ^ (m / 2) := by
    rw [← mul_add, mul_comm (m / 2), pow_mul]
  have hdiv_parity : ∀ x : ℤ, x ≠ 0 → x % 4 = 1 ∨ x % 4 = 3 →
      (x.natAbs / 2) % 2 =
        if x < 0 then (if x % 4 = 1 then 1 else 0) else (if x % 4 = 1 then 0 else 1) := by
    intro x hx hx4
    rcases lt_or_gt_of_ne hx with hxn | hxp
    · rcases hx4 with h1 | h3
      · rw [ite_eq_left hxn, ite_eq_left h1]
        omega
      · rw [ite_eq_left hxn, ite_eq_right (by omega : x % 4 ≠ 1)]
        omega
    · rcases hx4 with h1 | h3
      · rw [ite_eq_right (by omega : ¬x < 0), ite_eq_left h1]
        omega
      · rw [ite_eq_right (by omega : ¬x < 0), ite_eq_right (by omega : x % 4 ≠ 1)]
        omega
  have hbc_mod4 : (b * c) % 4 = ((b % 4) * (c % 4)) % 4 := by
    have hbc_eq : b * c = 4 * (4 * (b / 4) * (c / 4) + (b / 4) * (c % 4) +
        (b % 4) * (c / 4)) + (b % 4) * (c % 4) := by
      have hb_e : b = 4 * (b / 4) + b % 4 := by omega
      have hc_e : c = 4 * (c / 4) + c % 4 := by omega
      nth_rw 1 [hb_e, hc_e]
      ring
    rw [hbc_eq]
    omega
  have hparity : (b.natAbs / 2 + c.natAbs / 2) % 2 =
      if b < 0 ↔ c < 0 then (if (b * c) % 4 = 3 then 1 else 0)
      else (if (b * c) % 4 = 1 then 1 else 0) := by
    have hbd := hdiv_parity b hb_ne hb4
    have hcd := hdiv_parity c hc_ne hc4
    have hsum : (b.natAbs / 2 + c.natAbs / 2) % 2 =
        ((b.natAbs / 2) % 2 + (c.natAbs / 2) % 2) % 2 := by omega
    rw [hsum, hbd, hcd, hbc_mod4]
    by_cases hbn : b < 0 <;> by_cases hcn : c < 0 <;>
      simp only [hbn, hcn, ↓reduceIte, iff_true, iff_false] <;>
      rcases hb4 with h | h <;> rcases hc4 with h' | h' <;>
      simp [h, h']
  rw [hpow_add]
  by_cases hsame : b < 0 ↔ c < 0
  · rw [ite_eq_left hsame] at hparity ⊢
    by_cases hbc1 : (b * c) % 4 = 1
    · rw [ite_eq_right (by omega : (b * c) % 4 ≠ 3)] at hparity
      have hev : Even (b.natAbs / 2 + c.natAbs / 2) := Nat.even_iff.mpr (by omega)
      rw [ite_eq_left hbc1, hev.neg_one_pow, one_pow, one_mul]
    · have hbc3 : (b * c) % 4 = 3 := by
        rw [hbc_mod4] at hbc1 ⊢
        rcases hb4 with hb1 | hb3 <;> rcases hc4 with hc1 | hc3 <;> simp_all
      rw [ite_eq_left hbc3] at hparity
      have hodd : Odd (b.natAbs / 2 + c.natAbs / 2) := Nat.odd_iff.mpr (by omega)
      rw [ite_eq_right hbc1, hodd.neg_one_pow, ← pow_two, ← pow_mul, mul_comm (m / 2), pow_mul,
        neg_one_sq, one_pow]
  · rw [ite_eq_right hsame] at hparity ⊢
    by_cases hbc1 : (b * c) % 4 = 1
    · rw [ite_eq_left hbc1] at hparity
      have hodd : Odd (b.natAbs / 2 + c.natAbs / 2) := Nat.odd_iff.mpr (by omega)
      rw [ite_eq_left hbc1, hodd.neg_one_pow, mul_one]
    · rw [ite_eq_right hbc1] at hparity
      have hev : Even (b.natAbs / 2 + c.natAbs / 2) := Nat.even_iff.mpr (by omega)
      rw [ite_eq_right hbc1, hev.neg_one_pow, one_pow, mul_one]

private lemma sign_jacobi_mod4_helper {a b c : ℤ} {m : ℕ} (hb : Odd b) (hc : Odd c)
    (hm : Odd m) (m' : ℤ) (hm'_def : m' = if a < 0 then -(m : ℤ) else (m : ℤ)) :
    (if a < 0 ∧ b < 0 then (-1 : ℤ) else 1) *
      (if a < 0 then (ZMod.χ₄ b.natAbs : ℤ) * ZMod.χ₄ c.natAbs else 1) *
      (if (b * c) % 4 = 1 then (-1 : ℤ) ^ (m / 2) else 1) =
      (if 0 < c ∧ a < 0 then (-1 : ℤ) else 1) *
        (if (b * c) % 4 = 1 then (ZMod.χ₄ m' : ℤ) else 1) := by
  have hb_ne : b ≠ 0 := by intro h; rw [h] at hb; exact (by decide : ¬Odd (0 : ℤ)) hb
  have hc_ne : c ≠ 0 := by intro h; rw [h] at hc; exact (by decide : ¬Odd (0 : ℤ)) hc
  have hm4 : (ZMod.χ₄ m : ℤ) = (-1 : ℤ) ^ (m / 2) :=
    ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hm)
  have hm4' : (ZMod.χ₄ ((m : ℤ) : ZMod 4) : ℤ) = (-1 : ℤ) ^ (m / 2) := by
    simpa only [Int.cast_natCast] using hm4
  have hm'4 : (ZMod.χ₄ m' : ℤ) = if a < 0 then -(-1 : ℤ) ^ (m / 2) else (-1 : ℤ) ^ (m / 2) := by
    rw [hm'_def]
    by_cases ha_neg : a < 0
    · rw [ite_eq_left ha_neg, ite_eq_left ha_neg, Int.cast_neg, ZMod.χ₄_neg, hm4']
    · rw [ite_eq_right ha_neg, ite_eq_right ha_neg, hm4']
  rw [hm'4]
  by_cases ha_neg : a < 0
  · simp only [ha_neg, true_and, and_true, ↓reduceIte]
    have hχb : (ZMod.χ₄ b.natAbs : ℤ) = (if b < 0 then -1 else 1) * (ZMod.χ₄ b : ℤ) := by
      rcases lt_or_gt_of_ne hb_ne with hbn | hbp
      · rw [ite_eq_left hbn, neg_one_mul]
        have h2 : (b.natAbs : ℤ) = -b := by omega
        have h3 : (ZMod.χ₄ (b.natAbs : ZMod 4) : ℤ) = ZMod.χ₄ ((-b : ℤ) : ZMod 4) := by
          rw [← Int.cast_natCast (R := ZMod 4) b.natAbs, h2]
        rw [h3, Int.cast_neg, ZMod.χ₄_neg]
      · rw [ite_eq_right (by omega : ¬b < 0), one_mul]
        have h2 : (b.natAbs : ℤ) = b := by omega
        rw [← Int.cast_natCast (R := ZMod 4) b.natAbs, h2]
    have hχc : (ZMod.χ₄ c.natAbs : ℤ) = (if c < 0 then -1 else 1) * (ZMod.χ₄ c : ℤ) := by
      rcases lt_or_gt_of_ne hc_ne with hcn | hcp
      · rw [ite_eq_left hcn, neg_one_mul]
        have h2 : (c.natAbs : ℤ) = -c := by omega
        have h3 : (ZMod.χ₄ (c.natAbs : ZMod 4) : ℤ) = ZMod.χ₄ ((-c : ℤ) : ZMod 4) := by
          rw [← Int.cast_natCast (R := ZMod 4) c.natAbs, h2]
        rw [h3, Int.cast_neg, ZMod.χ₄_neg]
      · rw [ite_eq_right (by omega : ¬c < 0), one_mul]
        have h2 : (c.natAbs : ℤ) = c := by omega
        rw [← Int.cast_natCast (R := ZMod 4) c.natAbs, h2]
    have hχbc : (ZMod.χ₄ b : ℤ) * ZMod.χ₄ c = if (b * c) % 4 = 1 then 1 else -1 := by
      rw [← map_mul, ← Int.cast_mul, ZMod.χ₄_int_eq_if_mod_four]
      have hbc_odd : Odd (b * c) := hb.mul hc
      have h2 : (b * c) % 2 ≠ 0 := by obtain ⟨t, ht⟩ := hbc_odd; omega
      rw [ite_eq_right h2]
    have hbb : (if b < 0 then (-1 : ℤ) else 1) * (if b < 0 then -1 else 1) = 1 := by
      split_ifs <;> norm_num
    rw [hχb, hχc]
    calc (if b < 0 then (-1 : ℤ) else 1) *
          (((if b < 0 then -1 else 1) * (ZMod.χ₄ b : ℤ)) *
            ((if c < 0 then -1 else 1) * (ZMod.χ₄ c : ℤ))) *
          (if (b * c) % 4 = 1 then (-1 : ℤ) ^ (m / 2) else 1)
      _ = ((if b < 0 then -1 else 1) * (if b < 0 then -1 else 1)) *
            (if c < 0 then -1 else 1) * ((ZMod.χ₄ b : ℤ) * ZMod.χ₄ c) *
            (if (b * c) % 4 = 1 then (-1 : ℤ) ^ (m / 2) else 1) := by ring
      _ = (if c < 0 then -1 else 1) * (if (b * c) % 4 = 1 then (1 : ℤ) else -1) *
            (if (b * c) % 4 = 1 then (-1 : ℤ) ^ (m / 2) else 1) := by rw [hbb, one_mul, hχbc]
      _ = (if 0 < c then -1 else 1) *
            (if (b * c) % 4 = 1 then -(-1 : ℤ) ^ (m / 2) else 1) := by
          by_cases hcn : c < 0 <;> by_cases hbc1 : (b * c) % 4 = 1 <;>
            simp [hcn, hbc1, show 0 < c ↔ ¬c < 0 from by omega]
  · simp [ha_neg]

private lemma etaMultiplier_S_mul_odd_even (M : SL(2, ℤ)) (hc : Odd (M 1 0))
    (ha_even : Even (M 0 0)) (ha0 : M 0 0 ≠ 0) :
    etaMultiplier (ModularGroup.S * M) =
      (if (M 1 0 = 0 ∧ M 1 1 = -1) ∨ (0 < M 1 0 ∧ M 0 0 < 0) then -1 else 1) *
        Complex.exp (-π * I / 4) * etaMultiplier M := by
  have hdet := SL_det_entries M
  obtain ⟨h00, h01, h10, h11⟩ := S_mul_entries M
  have hc_ne : M 1 0 ≠ 0 := by intro h0; rw [h0] at hc; exact (by decide : ¬Odd (0 : ℤ)) hc
  have hnot_odd_a : ¬Odd (M 0 0) := Int.not_odd_iff_even.mpr ha_even
  have hsgn :
      (if (M 1 0 = 0 ∧ M 1 1 = -1) ∨ (0 < M 1 0 ∧ M 0 0 < 0) then (-1 : ℂ) else 1) =
        ((if 0 < M 1 0 ∧ M 0 0 < 0 then (-1 : ℤ) else 1 : ℤ) : ℂ) := by
    simp [hc_ne]
  rw [hsgn, etaMultiplier_def, etaMultiplier_def, h00, h01, h10, h11]
  simp only [hnot_odd_a, hc, ↓reduceIte]
  set a := M 0 0
  set b := M 0 1
  set c := M 1 0
  set d := M 1 1
  have hb_odd : Odd b := by
    obtain ⟨ka, hka⟩ := ha_even
    rcases Int.even_or_odd b with ⟨kb, hkb⟩ | hb
    · exfalso
      have h2 : (2 : ℤ) ∣ 1 := ⟨ka * d - kb * c, by
        linear_combination -hdet + d * hka - c * hkb⟩
      omega
    · exact hb
  have hb_ne : b ≠ 0 := by intro h0; rw [h0] at hb_odd; exact (by decide : ¬Odd (0 : ℤ)) hb_odd
  have hb_nat_odd : Odd b.natAbs := Int.natAbs_odd.mpr hb_odd
  have hc_nat_odd : Odd c.natAbs := Int.natAbs_odd.mpr hc
  obtain ⟨k, m, hm2, hnat⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr ha0) 2 (by decide)
  have hm_odd : Odd m := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hm2)
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, pow_zero, one_mul] at hnat
    have ha_nat_even : Even a.natAbs := Int.natAbs_even.mpr ha_even
    rw [hnat] at ha_nat_even
    exact (Nat.not_even_iff_odd.mpr hm_odd) ha_nat_even
  let m' : ℤ := if a < 0 then -(m : ℤ) else (m : ℤ)
  have hm'_odd : Odd m' := by
    obtain ⟨tm, htm⟩ := hm_odd
    dsimp only [m']
    split_ifs
    · exact ⟨-(tm : ℤ) - 1, by rw [htm]; push_cast; ring⟩
    · exact ⟨(tm : ℤ), by rw [htm]; push_cast; ring⟩
  have ha_eq : a = (2 : ℤ) ^ k * m' := by
    dsimp only [m']
    rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
    · have ha_abs : a = -(a.natAbs : ℤ) := by omega
      rw [ite_eq_left ha_neg, ha_abs, hnat]
      push_cast
      ring
    · have ha_abs : a = (a.natAbs : ℤ) := by omega
      rw [ite_eq_right (by omega : ¬a < 0), ha_abs, hnat]
      push_cast
      ring
  have had_mod : (a * d) % c.natAbs = (1 : ℤ) % c.natAbs := by
    have hdvd : (c.natAbs : ℤ) ∣ a * d - 1 :=
      dvd_trans (Int.natAbs_dvd.mpr dvd_rfl) ⟨b, by linarith⟩
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
  have hcop_ac : IsCoprime a c := ⟨d, -b, by linarith⟩
  have hd_eq_a : jacobiSym d c.natAbs = jacobiSym a c.natAbs := by
    have h1 : jacobiSym a c.natAbs * jacobiSym d c.natAbs = 1 := by
      rw [← jacobiSym.mul_left, jacobiSym.mod_left' had_mod, jacobiSym.one_left]
    have ha_sq : jacobiSym a c.natAbs ^ 2 = 1 :=
      jacobiSym.sq_one (gcd_natAbs_eq_one_of_det hcop_ac)
    calc jacobiSym d c.natAbs
      _ = jacobiSym a c.natAbs ^ 2 * jacobiSym d c.natAbs := by rw [ha_sq, one_mul]
      _ = jacobiSym a c.natAbs * (jacobiSym a c.natAbs * jacobiSym d c.natAbs) := by ring
      _ = jacobiSym a c.natAbs := by rw [h1, mul_one]
  have hjac_a_b : jacobiSym a b.natAbs = (ZMod.χ₈ b : ℤ) ^ k * jacobiSym m' b.natAbs := by
    rw [ha_eq, jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.at_two hb_nat_odd, χ₈_natAbs_eq]
  have hjac_a_c : jacobiSym a c.natAbs = (ZMod.χ₈ c : ℤ) ^ k * jacobiSym m' c.natAbs := by
    rw [ha_eq, jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.at_two hc_nat_odd, χ₈_natAbs_eq]
  have hbc_mod_m : (b * c) % m = (-1 : ℤ) % m := by
    have hm_dvd_a : (m : ℤ) ∣ a := by
      rw [ha_eq]
      exact ⟨(2 : ℤ) ^ k * (if a < 0 then -1 else 1), by
        dsimp only [m']; split_ifs <;> ring⟩
    have hdvd : (m : ℤ) ∣ b * c - (-1) := dvd_trans hm_dvd_a ⟨d, by linarith⟩
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
  have hjac_bc_m :
      jacobiSym (b.natAbs : ℤ) m * jacobiSym (c.natAbs : ℤ) m =
        if b < 0 ↔ c < 0 then (-1 : ℤ) ^ (m / 2) else 1 := by
    rw [← jacobiSym.mul_left]
    by_cases hsame : b < 0 ↔ c < 0
    · rw [ite_eq_left hsame]
      have hprod : (b.natAbs : ℤ) * (c.natAbs : ℤ) = b * c := by
        rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos <;>
          rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
        · have hb' : (b.natAbs : ℤ) = -b := by omega
          have hc' : (c.natAbs : ℤ) = -c := by omega
          rw [hb', hc']; ring
        · exfalso; exact absurd (hsame.mp hb_neg) (by omega)
        · exfalso; exact absurd (hsame.mpr hc_neg) (by omega)
        · have hb' : (b.natAbs : ℤ) = b := by omega
          have hc' : (c.natAbs : ℤ) = c := by omega
          rw [hb', hc']
      rw [hprod, jacobiSym.mod_left' hbc_mod_m, jacobiSym.at_neg_one hm_odd,
        ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hm_odd)]
    · rw [ite_eq_right hsame]
      have hprod : (b.natAbs : ℤ) * (c.natAbs : ℤ) = -(b * c) := by
        rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos <;>
          rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
        · exfalso; exact hsame ⟨fun _ ↦ hc_neg, fun _ ↦ hb_neg⟩
        · have hb' : (b.natAbs : ℤ) = -b := by omega
          have hc' : (c.natAbs : ℤ) = c := by omega
          rw [hb', hc']; ring
        · have hb' : (b.natAbs : ℤ) = b := by omega
          have hc' : (c.natAbs : ℤ) = -c := by omega
          rw [hb', hc']; ring
        · exfalso; exact hsame ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      have hmod1 : (-(b * c)) % m = (1 : ℤ) % m := by
        have hm_dvd_a : (m : ℤ) ∣ a := by
          rw [ha_eq]
          exact ⟨(2 : ℤ) ^ k * (if a < 0 then -1 else 1), by
            dsimp only [m']; split_ifs <;> ring⟩
        have hdvd : (m : ℤ) ∣ -(b * c) - 1 := dvd_trans hm_dvd_a ⟨-d, by linarith⟩
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
      rw [hprod, jacobiSym.mod_left' hmod1, jacobiSym.one_left]
  have hjac_m'_prod :
      jacobiSym m' b.natAbs * jacobiSym m' c.natAbs =
        (if a < 0 then (ZMod.χ₄ b.natAbs : ℤ) * ZMod.χ₄ c.natAbs else 1) *
          (-1 : ℤ) ^ (m / 2 * (b.natAbs / 2) + m / 2 * (c.natAbs / 2)) *
          (if b < 0 ↔ c < 0 then (-1 : ℤ) ^ (m / 2) else 1) := by
    have hqr_b := jacobiSym.quadratic_reciprocity hm_odd hb_nat_odd
    have hqr_c := jacobiSym.quadratic_reciprocity hm_odd hc_nat_odd
    by_cases ha_neg : a < 0
    · have hm'_eq : m' = -(m : ℤ) := by simp [m', ha_neg]
      rw [hm'_eq, jacobiSym.neg (m : ℤ) hb_nat_odd, jacobiSym.neg (m : ℤ) hc_nat_odd,
        hqr_b, hqr_c, ite_eq_left ha_neg, pow_add, ← hjac_bc_m]
      ring
    · have hm'_eq : m' = (m : ℤ) := by simp [m', ha_neg]
      rw [hm'_eq, hqr_b, hqr_c, ite_eq_right ha_neg, one_mul, pow_add, ← hjac_bc_m]
      ring
  have hχ₈_sq_c : (ZMod.χ₈ c : ℤ) ^ 2 = 1 := by
    rcases (by obtain ⟨t, ht⟩ := hc; omega : c % 8 = 1 ∨ c % 8 = 3 ∨ c % 8 = 5 ∨ c % 8 = 7) with
      h8 | h8 | h8 | h8 <;>
    rw [ZMod.χ₈_int_eq_if_mod_eight, ite_eq_right (by omega)] <;>
    [rw [ite_eq_left (Or.inl h8)]; rw [ite_eq_right (by omega)];
     rw [ite_eq_right (by omega)]; rw [ite_eq_left (Or.inr h8)]] <;> norm_num
  have hχ₈_pow2k : (ZMod.χ₈ c : ℤ) ^ (2 * k) = 1 := by
    rw [pow_mul, hχ₈_sq_c, one_pow]
  have hm'_cop_c : IsCoprime m' c := by
    obtain ⟨u, v, huv⟩ := hcop_ac
    refine ⟨u * ((2 : ℤ) ^ k), v, ?_⟩
    rw [ha_eq] at huv
    linarith
  have hm'_sq : jacobiSym m' c.natAbs ^ 2 = 1 :=
    jacobiSym.sq_one (gcd_natAbs_eq_one_of_det hm'_cop_c)
  have hbc4_k : (b * c) % 4 = if k = 1 ∧ d % 2 = 1 then 1 else 3 := by
    have hbc_eq : b * c = (2 : ℤ) ^ k * m' * d - 1 := by
      have : a * d = (2 : ℤ) ^ k * m' * d := by rw [ha_eq]
      linarith
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      by_cases hd_odd : d % 2 = 1
      · rw [ite_eq_left ⟨rfl, hd_odd⟩]
        rw [pow_one] at hbc_eq
        obtain ⟨tm, htm⟩ := hm'_odd
        obtain ⟨td, htd⟩ := Int.odd_iff.mpr hd_odd
        have hbc' : b * c = 4 * (2 * tm * td + tm + td) + 1 := by
          rw [hbc_eq, htm, htd]
          ring
        rw [hbc']
        omega
      · have hd_ev : d % 2 = 0 := by omega
        rw [ite_eq_right (by omega : ¬(1 = 1 ∧ d % 2 = 1))]
        rw [pow_one] at hbc_eq
        obtain ⟨td, htd⟩ := Int.even_iff.mpr hd_ev
        have hbc' : b * c = 4 * (m' * td) - 1 := by
          rw [hbc_eq, htd]
          ring
        rw [hbc']
        omega
    · have hk2 : 2 ≤ k := by omega
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hk2
      rw [ite_eq_right (by omega : ¬(k = 1 ∧ d % 2 = 1))]
      rw [hr, pow_add, show (2 : ℤ) ^ 2 = 4 by norm_num] at hbc_eq
      have hbc' : b * c = 4 * ((2 : ℤ) ^ r * m' * d) - 1 := by
        rw [hbc_eq]
        ring
      rw [hbc']
      omega
  have hjac_sub_eq :
      jacobiSub a b =
        (if 0 < c ∧ a < 0 then -1 else 1) *
          (ZMod.χ₈ (b * c) : ℤ) ^ k *
          (if k = 1 ∧ d % 2 = 1 then (ZMod.χ₄ m' : ℤ) else 1) *
          jacobiStar d c := by
    rw [jacobiSub_def, jacobiStar_def, hd_eq_a, hjac_a_b, hjac_a_c]
    have hpow_c_sq : ((ZMod.χ₈ c : ℤ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm k 2, hχ₈_pow2k]
    have hχ₈_mul : (ZMod.χ₈ b : ℤ) ^ k * (ZMod.χ₈ c : ℤ) ^ k = (ZMod.χ₈ (b * c) : ℤ) ^ k := by
      rw [← mul_pow, ← map_mul, ← Int.cast_mul]
    calc (ZMod.χ₈ b : ℤ) ^ k * jacobiSym m' b.natAbs * (if a < 0 ∧ b < 0 then (-1 : ℤ) else 1)
      _ = (ZMod.χ₈ b : ℤ) ^ k * jacobiSym m' b.natAbs * (if a < 0 ∧ b < 0 then (-1 : ℤ) else 1) *
            (((ZMod.χ₈ c : ℤ) ^ k) ^ 2 * jacobiSym m' c.natAbs ^ 2) := by
          rw [hpow_c_sq, hm'_sq, mul_one, mul_one]
      _ = ((ZMod.χ₈ b : ℤ) ^ k * (ZMod.χ₈ c : ℤ) ^ k) *
            ((if a < 0 ∧ b < 0 then (-1 : ℤ) else 1) *
              (jacobiSym m' b.natAbs * jacobiSym m' c.natAbs)) *
            ((ZMod.χ₈ c : ℤ) ^ k * jacobiSym m' c.natAbs) := by ring
      _ = (ZMod.χ₈ (b * c) : ℤ) ^ k *
            ((if a < 0 ∧ b < 0 then (-1 : ℤ) else 1) *
              ((if a < 0 then (ZMod.χ₄ b.natAbs : ℤ) * ZMod.χ₄ c.natAbs else 1) *
                ((-1 : ℤ) ^ (m / 2 * (b.natAbs / 2) + m / 2 * (c.natAbs / 2)) *
                  (if b < 0 ↔ c < 0 then (-1 : ℤ) ^ (m / 2) else 1)))) *
            ((ZMod.χ₈ c : ℤ) ^ k * jacobiSym m' c.natAbs) := by
          rw [hχ₈_mul, hjac_m'_prod]; ring
      _ = (ZMod.χ₈ (b * c) : ℤ) ^ k *
            ((if 0 < c ∧ a < 0 then (-1 : ℤ) else 1) *
              (if (b * c) % 4 = 1 then (ZMod.χ₄ m' : ℤ) else 1)) *
            ((ZMod.χ₈ c : ℤ) ^ k * jacobiSym m' c.natAbs) := by
          rw [neg_one_pow_reciprocity_prod m hb_odd hc,
            ← mul_assoc (if a < 0 ∧ b < 0 then (-1 : ℤ) else 1),
            sign_jacobi_mod4_helper hb_odd hc hm_odd m' rfl]
      _ = (if 0 < c ∧ a < 0 then (-1 : ℤ) else 1) *
            (ZMod.χ₈ (b * c) : ℤ) ^ k *
            (if k = 1 ∧ d % 2 = 1 then (ZMod.χ₄ m' : ℤ) else 1) *
            ((ZMod.χ₈ c : ℤ) ^ k * jacobiSym m' c.natAbs) := by
          rw [hbc4_k]
          by_cases hk1_eq : k = 1 <;> by_cases hd_odd : d % 2 = 1 <;>
            simp [hk1_eq, hd_odd]
  set E1 : ℤ := (-c + b) * a - (-d) * b * (a ^ 2 - 1) + 3 * b - 3 - 3 * a * b
  set E2 : ℤ := (a + d) * c - b * d * (c ^ 2 - 1) - 3 * c
  have hE3 : Complex.exp (-π * I / 4) * Complex.exp (π * I / 12 * (E2 : ℂ)) =
      Complex.exp (π * I / 12 * ((E2 - 3 : ℤ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [mul_assoc _ (Complex.exp (-π * I / 4)),
    mul_left_comm (Complex.exp (-π * I / 4)) (jacobiStar d c : ℂ), hE3]
  have hΔ3 : (3 : ℤ) ∣ E1 - (E2 - 3) := by
    refine dvd_3_of_zmod3_eq_zero ?_
    have hdet3 : (a : ZMod 3) * (d : ZMod 3) - (b : ZMod 3) * (c : ZMod 3) = 1 := by
      have h' : ((a * d - b * c : ℤ) : ZMod 3) = 1 := by rw [hdet]; simp
      push_cast at h'
      exact h'
    have hz := zmod3_delta_even_odd a b c d hdet3
    simp only [E1, E2]
    push_cast
    exact hz
  have hc_sq : (8 : ℤ) ∣ c ^ 2 - 1 := by
    obtain ⟨t, ht⟩ := hc
    have : c ^ 2 - 1 = 4 * (t * (t + 1)) := by rw [ht]; ring
    rw [this]
    rcases Int.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact ⟨s * (2 * s + 1), by ring⟩
    · exact ⟨(2 * s + 1) * (s + 1), by ring⟩
  have hE_diff :
      E1 - (E2 - 3) =
        b * d * (c ^ 2 - 1) + a ^ 2 * b * d - b * d - c * d - 2 * a * c - 2 * a * b +
          3 * b + 3 * c := by
    simp only [E1, E2]
    ring
  have hsq_mod8 : ∀ x : ℤ, Odd x → (x : ZMod 8) * (x : ZMod 8) = 1 := by
    intro x hx
    have hx8 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by
      obtain ⟨t, ht⟩ := hx; omega
    rcases hx8 with h | h | h | h <;>
      rw [← ZMod.intCast_mod x 8, show ((8 : ℕ) : ℤ) = 8 by rfl, h] <;> decide
  have hb8 : (b : ZMod 8) * (b : ZMod 8) = 1 := hsq_mod8 b hb_odd
  have hc8 : (c : ZMod 8) * (c : ZMod 8) = 1 := hsq_mod8 c hc
  have hm8 : (m' : ZMod 8) * (m' : ZMod 8) = 1 := hsq_mod8 m' hm'_odd
  have hχ₈_bc_val : (ZMod.χ₈ (b * c) : ℤ) = ZMod.χ₈ ((b : ZMod 8) * (c : ZMod 8)) := by
    simp
  have hχ₄_m'_val : (ZMod.χ₄ m' : ℤ) = ZMod.χ₄ (ZMod.cast (m' : ZMod 8)) := by
    rw [← @ZMod.cast_intCast 8 (ZMod 4) _ 4 _ (by norm_num) m']
  have hmod8_iff : ∀ n : ℤ, (n : ZMod 8) = 4 ↔ n % 8 = 4 := by
    intro n
    rw [← ZMod.intCast_mod n 8, show ((8 : ℕ) : ℤ) = 8 by rfl]
    have hn : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
        n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
    rcases hn with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  have hmod8_zero : ∀ n : ℤ, (n : ZMod 8) = 0 ↔ n % 8 = 0 := by
    intro n
    rw [← ZMod.intCast_mod n 8, show ((8 : ℕ) : ℤ) = 8 by rfl]
    have hn : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
        n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
    rcases hn with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  have hd_z8_odd : (d : ZMod 8).val % 2 = 1 ↔ d % 2 = 1 := by
    have hd8 : d % 8 = 0 ∨ d % 8 = 1 ∨ d % 8 = 2 ∨ d % 8 = 3 ∨
        d % 8 = 4 ∨ d % 8 = 5 ∨ d % 8 = 6 ∨ d % 8 = 7 := by omega
    rw [← ZMod.intCast_mod d 8, show ((8 : ℕ) : ℤ) = 8 by rfl]
    rcases hd8 with h | h | h | h | h | h | h | h <;> rw [h] <;>
      [exact iff_of_false (by decide) (by omega);
       exact iff_of_true (by decide) (by omega);
       exact iff_of_false (by decide) (by omega);
       exact iff_of_true (by decide) (by omega);
       exact iff_of_false (by decide) (by omega);
       exact iff_of_true (by decide) (by omega);
       exact iff_of_false (by decide) (by omega);
       exact iff_of_true (by decide) (by omega)]
  have hΔ8_eq :
      (ZMod.χ₈ (b * c) : ℤ) ^ k * (if k = 1 ∧ d % 2 = 1 then (ZMod.χ₄ m' : ℤ) else 1) =
        if (E1 - (E2 - 3)) % 8 = 4 then -1 else 1 := by
    have hzmod1 : ∀ b' c' d' m'' : ZMod 8,
        b' * b' = 1 → c' * c' = 1 → m'' * m'' = 1 →
        2 * m'' * d' - b' * c' = 1 →
        (3 * b' * d' - c' * d' - 4 * m'' * c' - 4 * m'' * b' + 3 * b' + 3 * c' = 4 ↔
          ZMod.χ₈ (b' * c') * (if d'.val % 2 = 1 then ZMod.χ₄ (ZMod.cast m'') else 1) = -1) := by
      decide
    have hzmod2 : ∀ b' c' d' m'' : ZMod 8,
        b' * b' = 1 → c' * c' = 1 → m'' * m'' = 1 →
        4 * m'' * d' - b' * c' = 1 →
        (-b' * d' - c' * d' + 3 * b' + 3 * c' = 0) := by
      decide
    have hzmod3 : ∀ b' c' d' : ZMod 8,
        b' * b' = 1 → c' * c' = 1 →
        b' * c' = 7 →
        (-b' * d' - c' * d' + 3 * b' + 3 * c' = 0) := by
      decide
    have hzmod1_even : ∀ b' c' d' m'' : ZMod 8,
        b' * b' = 1 → c' * c' = 1 → m'' * m'' = 1 →
        2 * m'' * d' - b' * c' = 1 →
        let x := 3 * b' * d' - c' * d' - 4 * m'' * c' - 4 * m'' * b' + 3 * b' + 3 * c'
        x = 0 ∨ x = 4 := by
      decide
    rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with hk1_eq | hk2_eq | hk3
    · subst hk1_eq
      have ha2 : a = 2 * m' := by simpa using ha_eq
      have hdet8 : 2 * (m' : ZMod 8) * (d : ZMod 8) - (b : ZMod 8) * (c : ZMod 8) = 1 := by
        have h' : ((2 * m' * d - b * c : ℤ) : ZMod 8) = 1 := by
          rw [show 2 * m' * d - b * c = 1 by rw [← ha2]; exact hdet]; simp
        push_cast at h'
        exact h'
      have hE_z8 : ((E1 - (E2 - 3) : ℤ) : ZMod 8) =
          3 * (b : ZMod 8) * (d : ZMod 8) - (c : ZMod 8) * (d : ZMod 8) -
            4 * (m' : ZMod 8) * (c : ZMod 8) - 4 * (m' : ZMod 8) * (b : ZMod 8) +
            3 * (b : ZMod 8) + 3 * (c : ZMod 8) := by
        have hcsq8 : ((c ^ 2 - 1 : ℤ) : ZMod 8) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (c ^ 2 - 1) 8).mpr (by simpa using hc_sq)
        have hmsq8 : ((4 * (m' ^ 2 - 1) : ℤ) : ZMod 8) = 0 := by
          have : (8 : ℤ) ∣ 4 * (m' ^ 2 - 1) := by
            obtain ⟨t, ht⟩ := hm'_odd
            exact ⟨2 * t * (t + 1), by rw [ht]; ring⟩
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr (by simpa using this)
        have hrel : E1 - (E2 - 3) =
            b * d * (c ^ 2 - 1) + 4 * (m' ^ 2 - 1) * b * d +
              (3 * b * d - c * d - 4 * m' * c - 4 * m' * b + 3 * b + 3 * c) := by
          rw [hE_diff, ha2]
          ring
        rw [hrel]
        push_cast
        push_cast at hcsq8 hmsq8
        rw [hcsq8, hmsq8]
        ring
      have hiff := hzmod1 (b : ZMod 8) (c : ZMod 8) (d : ZMod 8) (m' : ZMod 8)
        hb8 hc8 hm8 hdet8
      have hres := hzmod1_even (b : ZMod 8) (c : ZMod 8) (d : ZMod 8) (m' : ZMod 8)
        hb8 hc8 hm8 hdet8
      rw [← hE_z8] at hiff hres
      have hite_d : (if 1 = 1 ∧ d % 2 = 1 then (ZMod.χ₄ m' : ℤ) else 1) =
          if (d : ZMod 8).val % 2 = 1 then ZMod.χ₄ (ZMod.cast (m' : ZMod 8)) else 1 := by
        simp only [true_and, hd_z8_odd, hχ₄_m'_val]
      rw [pow_one, hite_d, hχ₈_bc_val]
      by_cases h4 : (E1 - (E2 - 3)) % 8 = 4
      · have hz4 : ((E1 - (E2 - 3) : ℤ) : ZMod 8) = 4 := (hmod8_iff _).mpr h4
        rw [ite_eq_left h4, hiff.mp hz4]
      · have _ : ((E1 - (E2 - 3) : ℤ) : ZMod 8) = 0 :=
          hres.resolve_right (mt (hmod8_iff _).mp h4)
        have hne : ZMod.χ₈ ((b : ZMod 8) * (c : ZMod 8)) *
            (if (d : ZMod 8).val % 2 = 1 then ZMod.χ₄ (ZMod.cast (m' : ZMod 8)) else 1) ≠ -1 := by
          intro hneg
          exact h4 ((hmod8_iff _).mp (hiff.mpr hneg))
        have hpm : (ZMod.χ₈ ((b : ZMod 8) * (c : ZMod 8)) *
            (if (d : ZMod 8).val % 2 = 1 then
              ZMod.χ₄ (ZMod.cast (m' : ZMod 8)) else 1)) ^ 2 = 1 := by
          have hsq1 : (ZMod.χ₈ ((b : ZMod 8) * (c : ZMod 8))) ^ 2 = 1 := by
            rw [← Int.cast_mul]
            rcases (by obtain ⟨t, ht⟩ := hb_odd.mul hc; omega :
                (b * c) % 8 = 1 ∨ (b * c) % 8 = 3 ∨ (b * c) % 8 = 5 ∨ (b * c) % 8 = 7) with
              h | h | h | h <;> rw [ZMod.χ₈_int_eq_if_mod_eight, ite_eq_right (by omega)] <;>
              [rw [ite_eq_left (Or.inl h)]; rw [ite_eq_right (by omega)];
               rw [ite_eq_right (by omega)]; rw [ite_eq_left (Or.inr h)]] <;> norm_num
          have hsq2 : (if (d : ZMod 8).val % 2 = 1 then
              ZMod.χ₄ (ZMod.cast (m' : ZMod 8)) else 1) ^ 2 = 1 := by
            split_ifs
            · rw [← hχ₄_m'_val]
              have h2' : m' % 2 ≠ 0 := by obtain ⟨t, ht⟩ := hm'_odd; omega
              rw [ZMod.χ₄_int_eq_if_mod_four, ite_eq_right h2']
              split_ifs <;> norm_num
            · norm_num
          rw [mul_pow, hsq1, hsq2, one_mul]
        rw [ite_eq_right h4, (sq_eq_one_iff.mp hpm).resolve_right hne]
    · subst hk2_eq
      have ha4 : a = 4 * m' := by
        rw [ha_eq]
        norm_num
      have hdet8 : 4 * (m' : ZMod 8) * (d : ZMod 8) - (b : ZMod 8) * (c : ZMod 8) = 1 := by
        have h' : ((4 * m' * d - b * c : ℤ) : ZMod 8) = 1 := by
          rw [show 4 * m' * d - b * c = 1 by rw [← ha4]; exact hdet]; simp
        push_cast at h'
        exact h'
      have hE_z8 : ((E1 - (E2 - 3) : ℤ) : ZMod 8) =
          -(b : ZMod 8) * (d : ZMod 8) - (c : ZMod 8) * (d : ZMod 8) +
            3 * (b : ZMod 8) + 3 * (c : ZMod 8) := by
        have hcsq8 : ((c ^ 2 - 1 : ℤ) : ZMod 8) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (c ^ 2 - 1) 8).mpr (by simpa using hc_sq)
        have hrel : E1 - (E2 - 3) =
            b * d * (c ^ 2 - 1) + 16 * m' ^ 2 * b * d - 8 * m' * c - 8 * m' * b +
              (-b * d - c * d + 3 * b + 3 * c) := by
          rw [hE_diff, ha4]
          ring
        rw [hrel]
        push_cast
        push_cast at hcsq8
        rw [hcsq8]
        have h16 : (16 : ZMod 8) = 0 := by decide
        have h8 : (8 : ZMod 8) = 0 := by decide
        rw [h16, h8]
        ring
      have hz0 : ((E1 - (E2 - 3) : ℤ) : ZMod 8) = 0 := by
        rw [hE_z8]
        exact hzmod2 (b : ZMod 8) (c : ZMod 8) (d : ZMod 8) (m' : ZMod 8) hb8 hc8 hm8 hdet8
      have hmod0 : (E1 - (E2 - 3)) % 8 = 0 := (hmod8_zero _).mp hz0
      have hne4 : (E1 - (E2 - 3)) % 8 ≠ 4 := by omega
      have hsq : ((ZMod.χ₈ (b * c) : ℤ) ^ 2) = 1 := by
        rw [← Int.cast_mul]
        rcases (by obtain ⟨t, ht⟩ := hb_odd.mul hc; omega :
            (b * c) % 8 = 1 ∨ (b * c) % 8 = 3 ∨ (b * c) % 8 = 5 ∨ (b * c) % 8 = 7) with
          h | h | h | h <;> rw [ZMod.χ₈_int_eq_if_mod_eight, ite_eq_right (by omega)] <;>
          [rw [ite_eq_left (Or.inl h)]; rw [ite_eq_right (by omega)];
           rw [ite_eq_right (by omega)]; rw [ite_eq_left (Or.inr h)]] <;> norm_num
      rw [ite_eq_right (by omega : ¬(2 = 1 ∧ d % 2 = 1)), mul_one, hsq, ite_eq_right hne4]
    · have hk_ne1 : ¬(k = 1 ∧ d % 2 = 1) := by omega
      have ha8 : (8 : ℤ) ∣ a := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hk3
        rw [ha_eq, hr, pow_add, show (2 : ℤ) ^ 3 = 8 by norm_num]
        exact ⟨2 ^ r * m', by ring⟩
      have ha_z8 : (a : ZMod 8) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd a 8).mpr (by simpa using ha8)
      have hbc_z8 : (b : ZMod 8) * (c : ZMod 8) = 7 := by
        have hbc1 : ((b * c : ℤ) : ZMod 8) = ((a * d - 1 : ℤ) : ZMod 8) := by
          congr 1; linarith
        push_cast at hbc1
        rw [ha_z8, zero_mul, zero_sub] at hbc1
        exact hbc1.trans (by decide)
      have hE_z8 : ((E1 - (E2 - 3) : ℤ) : ZMod 8) =
          -(b : ZMod 8) * (d : ZMod 8) - (c : ZMod 8) * (d : ZMod 8) +
            3 * (b : ZMod 8) + 3 * (c : ZMod 8) := by
        have hcsq8 : ((c ^ 2 - 1 : ℤ) : ZMod 8) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (c ^ 2 - 1) 8).mpr (by simpa using hc_sq)
        rw [hE_diff]
        push_cast
        push_cast at hcsq8
        rw [ha_z8, hcsq8]
        ring
      have hz0 : ((E1 - (E2 - 3) : ℤ) : ZMod 8) = 0 := by
        rw [hE_z8]
        exact hzmod3 (b : ZMod 8) (c : ZMod 8) (d : ZMod 8) hb8 hc8 hbc_z8
      have hmod0 : (E1 - (E2 - 3)) % 8 = 0 := (hmod8_zero _).mp hz0
      have hne4 : (E1 - (E2 - 3)) % 8 ≠ 4 := by omega
      have hχ₈_one : (ZMod.χ₈ (b * c) : ℤ) = 1 := by
        rw [hχ₈_bc_val, hbc_z8]
        decide
      rw [ite_eq_right hk_ne1, mul_one, hχ₈_one, one_pow, ite_eq_right hne4]
  have hΔ_mod8_cases : (E1 - (E2 - 3)) % 8 = 0 ∨ (E1 - (E2 - 3)) % 8 = 4 := by
    have hzmod_all : ∀ a' b' c' d' : ZMod 8,
        2 ∣ a'.val → b' * b' = 1 → c' * c' = 1 →
        a' * d' - b' * c' = 1 →
        let x := a' ^ 2 * b' * d' - b' * d' - c' * d' - 2 * a' * c' - 2 * a' * b' +
          3 * b' + 3 * c'
        x = 0 ∨ x = 4 := by
      decide
    have ha_val_even : 2 ∣ (a : ZMod 8).val := by
      rw [← ZMod.intCast_mod a 8, show ((8 : ℕ) : ℤ) = 8 by rfl]
      obtain ⟨ka, hka⟩ := ha_even
      have ha8 : a % 8 = 0 ∨ a % 8 = 2 ∨ a % 8 = 4 ∨ a % 8 = 6 := by omega
      rcases ha8 with h | h | h | h <;> rw [h] <;> decide
    have hdet8 : (a : ZMod 8) * (d : ZMod 8) - (b : ZMod 8) * (c : ZMod 8) = 1 := by
      have h' : ((a * d - b * c : ℤ) : ZMod 8) = 1 := by rw [hdet]; simp
      push_cast at h'
      exact h'
    have hz := hzmod_all (a : ZMod 8) (b : ZMod 8) (c : ZMod 8) (d : ZMod 8) ha_val_even
      hb8 hc8 hdet8
    have hcsq8 : ((c ^ 2 - 1 : ℤ) : ZMod 8) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (c ^ 2 - 1) 8).mpr (by simpa using hc_sq)
    have hEz : ((E1 - (E2 - 3) : ℤ) : ZMod 8) =
        (a : ZMod 8) ^ 2 * (b : ZMod 8) * (d : ZMod 8) - (b : ZMod 8) * (d : ZMod 8) -
          (c : ZMod 8) * (d : ZMod 8) - 2 * (a : ZMod 8) * (c : ZMod 8) -
          2 * (a : ZMod 8) * (b : ZMod 8) + 3 * (b : ZMod 8) + 3 * (c : ZMod 8) := by
      rw [hE_diff]
      push_cast
      push_cast at hcsq8
      rw [hcsq8, mul_zero, zero_add]
    rw [← hEz] at hz
    rcases hz with h0 | h4
    · exact Or.inl ((hmod8_zero _).mp h0)
    · exact Or.inr ((hmod8_iff _).mp h4)
  rw [hjac_sub_eq, Int.cast_mul, Int.cast_mul, Int.cast_mul]
  by_cases hmod4 : (E1 - (E2 - 3)) % 8 = 4
  · have hΔ_mod24 : (E1 - (E2 - 3)) % 24 = 12 := by
      obtain ⟨q, hq⟩ := hΔ3
      omega
    rw [mul_assoc ((if 0 < c ∧ a < 0 then (-1 : ℤ) else 1 : ℤ) : ℂ),
      ← Int.cast_mul ((ZMod.χ₈ (b * c) : ℤ) ^ k), hΔ8_eq, ite_eq_left hmod4,
      exp_pi_I_div_12_mul_int_eq_neg hΔ_mod24]
    push_cast
    ring
  · have h8_mod : (E1 - (E2 - 3)) % 8 = 0 := hΔ_mod8_cases.resolve_right hmod4
    have hΔ_dvd24 : (24 : ℤ) ∣ E1 - (E2 - 3) := by
      obtain ⟨q, hq⟩ := hΔ3
      omega
    rw [mul_assoc ((if 0 < c ∧ a < 0 then (-1 : ℤ) else 1 : ℤ) : ℂ),
      ← Int.cast_mul ((ZMod.χ₈ (b * c) : ℤ) ^ k), hΔ8_eq, ite_eq_right hmod4,
      exp_pi_I_div_12_mul_int_eq hΔ_dvd24]
    push_cast
    ring

/-- Left-multiplication cocycle law for `etaMultiplier` under `ModularGroup.S`. -/
theorem etaMultiplier_S_mul (M : SL(2, ℤ)) :
    etaMultiplier (ModularGroup.S * M) =
      (if (M 1 0 = 0 ∧ M 1 1 = -1) ∨ (0 < M 1 0 ∧ M 0 0 < 0) then -1 else 1) *
        Complex.exp (-π * I / 4) * etaMultiplier M := by
  by_cases hc : Odd (M 1 0)
  · by_cases ha0 : M 0 0 = 0
    · exact etaMultiplier_S_mul_odd_zero M hc ha0
    · rcases Int.even_or_odd (M 0 0) with ha_even | ha_odd
      · exact etaMultiplier_S_mul_odd_even M hc ha_even ha0
      · exact etaMultiplier_S_mul_odd_odd M hc ha_odd
  · have hc_even : Even (M 1 0) := Int.not_odd_iff_even.mp hc
    have hdet := SL_det_entries M
    have ha_odd : Odd (M 0 0) := by
      obtain ⟨kc, hkc⟩ := hc_even
      rcases Int.even_or_odd (M 0 0) with ⟨ka, hka⟩ | ha
      · exfalso
        have h2 : (2 : ℤ) ∣ 1 := ⟨ka * M 1 1 - M 0 1 * kc, by
          linear_combination -hdet + M 1 1 * hka - M 0 1 * hkc⟩
        omega
      · exact ha
    let N : SL(2, ℤ) := ModularGroup.S * M
    have hN_10 : Odd (N 1 0) := by
      have : N 1 0 = M 0 0 := by
        simp [N, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]
      rwa [this]
    have hSN : ModularGroup.S * N = -M := by
      have hSS : ModularGroup.S * ModularGroup.S = -1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> decide
      change ModularGroup.S * (ModularGroup.S * M) = -M
      rw [← mul_assoc, hSS, neg_one_mul]
    have hN_law : etaMultiplier (ModularGroup.S * N) =
        (if (N 1 0 = 0 ∧ N 1 1 = -1) ∨ (0 < N 1 0 ∧ N 0 0 < 0) then -1 else 1) *
          Complex.exp (-π * I / 4) * etaMultiplier N := by
      by_cases hN00 : N 0 0 = 0
      · exact etaMultiplier_S_mul_odd_zero N hN_10 hN00
      · rcases Int.even_or_odd (N 0 0) with hNe | hNo
        · exact etaMultiplier_S_mul_odd_even N hN_10 hNe hN00
        · exact etaMultiplier_S_mul_odd_odd N hN_10 hNo
    rw [hSN, etaMultiplier_neg M] at hN_law
    have hN00_eq : N 0 0 = -M 1 0 := by
      simp [N, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]
    have hN10_eq : N 1 0 = M 0 0 := by
      simp [N, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]
    have hN11_eq : N 1 1 = M 0 1 := by
      simp [N, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]
    have hN_cond : (N 1 0 = 0 ∧ N 1 1 = -1) ∨ (0 < N 1 0 ∧ N 0 0 < 0) ↔
        0 < M 0 0 ∧ 0 < M 1 0 := by
      rw [hN00_eq, hN10_eq, hN11_eq]
      have ha_ne : M 0 0 ≠ 0 := by
        intro h0; rw [h0] at ha_odd; exact (by decide : ¬Odd (0 : ℤ)) ha_odd
      omega
    have hexp_34 : Complex.exp (3 * π * I / 4) = -Complex.exp (-π * I / 4) := by
      rw [show (3 * π * I / 4 : ℂ) = -π * I / 4 + π * I by ring, Complex.exp_add_pi_mul_I]
    have hexp_neg_I : (if 0 < M 1 0 ∨ (M 1 0 = 0 ∧ M 1 1 < 0) then I else -I) *
        Complex.exp (π * I / 4) =
        (if 0 < M 1 0 ∨ (M 1 0 = 0 ∧ M 1 1 < 0) then 1 else -1) *
          Complex.exp (3 * π * I / 4) := by
      have hI_exp : I = Complex.exp (π * I / 2) := by
        rw [show π * I / 2 = π / 2 * I by ring, Complex.exp_pi_div_two_mul_I]
      have hnegI_exp : -I = Complex.exp (-π * I / 2) := by
        rw [show -π * I / 2 = -π / 2 * I by ring, Complex.exp_neg_pi_div_two_mul_I]
      split_ifs
      · nth_rw 1 [hI_exp]
        rw [← Complex.exp_add, one_mul]
        congr 1; ring
      · nth_rw 1 [hnegI_exp]
        rw [← Complex.exp_add, hexp_34]
        have harg : -π * I / 2 + π * I / 4 = -π * I / 4 := by ring
        rw [harg]
        ring
    set sgnN : ℂ := if (N 1 0 = 0 ∧ N 1 1 = -1) ∨ (0 < N 1 0 ∧ N 0 0 < 0) then -1 else 1
    have hmul_exp : etaMultiplier N =
        sgnN * Complex.exp (π * I / 4) *
          ((if 0 < M 1 0 ∨ (M 1 0 = 0 ∧ M 1 1 < 0) then I else -I) * etaMultiplier M) := by
      have h2 : sgnN ^ 2 = 1 := by dsimp only [sgnN]; split_ifs <;> norm_num
      have hexp0 : Complex.exp (π * I / 4) * Complex.exp (-π * I / 4) = 1 := by
        rw [← Complex.exp_add, show (π * I / 4 + -π * I / 4 : ℂ) = 0 by ring, Complex.exp_zero]
      calc etaMultiplier N
        _ = (sgnN * sgnN) * (Complex.exp (π * I / 4) * Complex.exp (-π * I / 4)) *
              etaMultiplier N := by
            rw [← sq, h2, hexp0, one_mul, one_mul]
        _ = sgnN * Complex.exp (π * I / 4) *
              (sgnN * Complex.exp (-π * I / 4) * etaMultiplier N) := by
            ring
        _ = _ := by rw [← hN_law]
    rw [hmul_exp]
    have hsign_match :
        sgnN * Complex.exp (π * I / 4) *
            (if 0 < M 1 0 ∨ (M 1 0 = 0 ∧ M 1 1 < 0) then I else -I) =
          (if (M 1 0 = 0 ∧ M 1 1 = -1) ∨ (0 < M 1 0 ∧ M 0 0 < 0) then -1 else 1) *
            Complex.exp (-π * I / 4) := by
      rw [mul_assoc, mul_comm (Complex.exp (π * I / 4)), ← mul_assoc, mul_assoc sgnN,
        hexp_neg_I, hexp_34]
      dsimp only [sgnN]
      simp only [hN_cond]
      by_cases hc0 : M 1 0 = 0
      · have hd_cases : M 1 1 = 1 ∨ M 1 1 = -1 := by
          rw [hc0, mul_zero, sub_zero] at hdet
          exact Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet |>.elim (fun h ↦ Or.inl h.2)
            (fun h ↦ Or.inr h.2)
        rcases hd_cases with hd1 | hd1 <;> simp [hc0, hd1]
      · have ha_ne : M 0 0 ≠ 0 := by
          intro h0; rw [h0] at ha_odd; exact (by decide : ¬Odd (0 : ℤ)) ha_odd
        by_cases hc_pos : 0 < M 1 0 <;> by_cases ha_pos : 0 < M 0 0 <;>
          simp [hc0, hc_pos, ha_pos, show M 0 0 < 0 ↔ ¬0 < M 0 0 from by omega]
    rw [← mul_assoc, hsign_match]

end ModularForm

end
