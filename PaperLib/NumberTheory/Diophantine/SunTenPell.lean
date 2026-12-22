module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.PellMatiyasevic
public import PaperLib.NumberTheory.Diophantine.KroneckerMasking
public import PaperLib.NumberTheory.Diophantine.SunGenFun
public import PaperLib.NumberTheory.Diophantine.SunTenKernel

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-!
# Pell Index Pinning and Congruence Bridges for Sun's 10-Unknown Theorem

This module provides the Pell-equation infrastructure, denominator-cleared 8-ratio inequality
combiner, and congruence bridges for `targetS` and `targetT` used in `SunTenUnknowns`.

## Main declarations

- `PaperLib.SunTenPell.pell_eqz_sq`: integer Pell equation for `(Pell.xn, Pell.yn)`.
- `PaperLib.SunTenPell.large_base_A_forward`, `PaperLib.SunTenPell.large_base_A_backward`:
  forcing `A ≥ 1024 * 4 ^ (N + 2)` from a single Pell square at base `B₀ = 2 * N + 8`.
- `PaperLib.SunTenPell.pell_index_pinning_forward`,
  `PaperLib.SunTenPell.pell_index_pinning_backward`: double-angle Pell index pinning modulo
  `u = 1 + 4 * D₁ * D₂ * u'`, avoiding any prime-modulus assumption.
- `PaperLib.SunTenPell.ineqComb`, `PaperLib.SunTenPell.ineqCombPoly`,
  `PaperLib.SunTenPell.ineqComb_nonneg_of_ratios`, `PaperLib.SunTenPell.ratios_of_ineqComb_nonneg`.
- `PaperLib.SunTenPell.exists_two_pow_of_dvd_targetT`,
  `PaperLib.SunTenPell.targetS_modEq_iff_bitWeight`, `PaperLib.SunTenPell.sparseSum_lt_pow`,
  `PaperLib.SunTenPell.eval_bind₁_eq`.

## References

- Z.-W. Sun (2021), *Further results on Hilbert's tenth problem*, Science China Mathematics **64**,
  no. 2, 281–306, DOI: `10.1007/s11425-020-1813-5`.
- Yu. V. Matiyasevich (1993), *Hilbert's Tenth Problem*, MIT Press.
* Yuchen Ding, Junfeng Li, *An AI Proof of 18-Variable Undecidability for Diophantine Equations
  over $\mathbb Z[i]$*, arXiv:2606.12776 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SunTenPell

open KroneckerMasking PaperLib.SunTenKernel PaperLib.SunGenFun

/-! ### 1. Pell Identities, Large-Base Construction, and Index Pinning -/

/-- Pell's equation in `ℤ` for `(Pell.xn hA k, Pell.yn hA k)`. -/
theorem pell_eqz_sq {A : ℕ} (hA : 1 < A) (k : ℕ) :
    (Pell.xn hA k : ℤ) ^ 2 - ((A : ℤ) ^ 2 - 1) * (Pell.yn hA k : ℤ) ^ 2 = 1 := by
  have hp := Pell.pell_eqz (a1 := hA) k
  have hdz : ((A * A - 1 : ℕ) : ℤ) = (A : ℤ) ^ 2 - 1 := by
    rw [Pell.dz_val hA]; change (A : ℤ) * (A : ℤ) - 1 = _; ring
  change Pell.xz hA k ^ 2 - ((A : ℤ) ^ 2 - 1) * Pell.yz hA k ^ 2 = 1
  rw [← hdz]
  nlinarith only [hp]

private lemma int_natAbs_sq (x : ℤ) : (x.natAbs : ℤ) ^ 2 = x ^ 2 := by
  rw [Int.natCast_natAbs, sq_abs]

private lemma sub_eq_of_add_one_eq {a b x y : ℤ} (h1 : a + 1 = x) (h2 : b + 1 = y) :
    x - y = a - b := by
  linarith only [h1, h2]

private lemma xn_two_mul_add_one {A : ℕ} (hA : 1 < A) (k : ℕ) :
    Pell.xn hA (2 * k) + 1 = 2 * Pell.xn hA k ^ 2 := by
  have hadd := Pell.xn_add (a1 := hA) k k
  have hpell := Pell.pell_eq (a1 := hA) k
  have hle : (A * A - 1) * Pell.yn hA k * Pell.yn hA k ≤ Pell.xn hA k * Pell.xn hA k := by
    have h1 := Pell.pell_eqz (a1 := hA) k
    have h2 : (((A * A - 1) * Pell.yn hA k * Pell.yn hA k : ℕ) : ℤ) + 1 =
        ((Pell.xn hA k * Pell.xn hA k : ℕ) : ℤ) := by
      simp only [Nat.cast_mul]
      change ((A * A - 1 : ℕ) : ℤ) * Pell.yz hA k * Pell.yz hA k + 1 =
        Pell.xz hA k * Pell.xz hA k
      linarith only [h1]
    exact_mod_cast (show (((A * A - 1) * Pell.yn hA k * Pell.yn hA k : ℕ) : ℤ) ≤
      ((Pell.xn hA k * Pell.xn hA k : ℕ) : ℤ) by linarith only [h2])
  rw [show 2 * k = k + k by ring, hadd, sq]
  omega

private lemma xn_two_mul_sub_one_int {A : ℕ} (hA : 1 < A) (k : ℕ) :
    (Pell.xn hA (2 * k) : ℤ) - 1 = 2 * ((A : ℤ) ^ 2 - 1) * (Pell.yn hA k : ℤ) ^ 2 := by
  have h2z : (Pell.xn hA (2 * k) : ℤ) + 1 = 2 * (Pell.xn hA k : ℤ) ^ 2 := by
    exact_mod_cast xn_two_mul_add_one hA k
  have hxz := pell_eqz_sq hA k
  linarith only [h2z, hxz]

private lemma dvd_xn_of_odd {A : ℕ} (hA : 1 < A) :
    ∀ {k : ℕ}, Odd k → A ∣ Pell.xn hA k := by
  intro k hk
  rcases hk with ⟨m, rfl⟩
  induction m with
  | zero => simp [Pell.xn_one]
  | succ m ih =>
    have hrec := Pell.xn_succ_succ (a1 := hA) (2 * m + 1)
    have heq : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by ring
    rw [heq]
    have hdvd_rhs : A ∣ 2 * A * Pell.xn hA (2 * m + 1 + 1) :=
      ⟨2 * Pell.xn hA (2 * m + 1 + 1), by ring⟩
    rw [← hrec] at hdvd_rhs
    exact (Nat.dvd_add_left ih).mp hdvd_rhs

private lemma even_xn_of_even_of_odd {A : ℕ} (hA : 1 < A) (hAe : Even A) {k : ℕ} (hk : Odd k) :
    Even (Pell.xn hA k) :=
  even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hAe) (dvd_xn_of_odd hA hk))

private lemma yn_ge_pow {A : ℕ} (hA : 1 < A) : ∀ k : ℕ, A ^ k ≤ Pell.yn hA (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Pell.yn_succ, pow_succ]
    nlinarith [Pell.x_pos (a1 := hA) (k + 1)]

private lemma two_mul_lt_yn {A : ℕ} (hA : 1 < A) (hA100 : 100 ≤ A) {i : ℕ} (hi : 2 ≤ i) :
    2 * i < Pell.yn hA i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  induction k with
  | zero =>
    have h2 : Pell.yn hA 2 = 2 * A := by
      rw [Pell.yn_succ, Pell.xn_one, Pell.yn_one]; ring
    change 2 * 2 < Pell.yn hA 2
    rw [h2]
    omega
  | succ k ih =>
    have hih := ih (by omega)
    have hx := Pell.x_pos (a1 := hA) (k + 2)
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, Pell.yn_succ]
    nlinarith only [hx, hih, hA100]

private lemma four_mul_two_mul_add_three_lt_yn {A : ℕ} (hA : 1 < A) (hA100 : 100 ≤ A)
    {N : ℕ} (hN : 4 ≤ N) : 4 * (2 * N + 3) < Pell.yn hA (N + 1) := by
  have hge : A * (N + 1) ≤ Pell.yn hA (N + 1) := by
    have h1 : A ^ N ≤ Pell.yn hA (N + 1) := yn_ge_pow hA N
    have h2 : ∀ n : ℕ, 2 ≤ n → A * (n + 1) ≤ A ^ n := by
      intro n hn
      obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
      induction r with
      | zero =>
        change A * 3 ≤ A ^ 2
        nlinarith only [hA100]
      | succ r ihr =>
        have hstep : A * (r + 2 + 1) ≤ A ^ (r + 2) := ihr (by omega)
        have hmul : A * (r + 2 + 1) * A ≤ A ^ (r + 2) * A := Nat.mul_le_mul_right A hstep
        have h3 : r + 2 + 1 + 1 ≤ (r + 2 + 1) * A := by nlinarith only [hA100]
        have h4 : A * (r + 2 + 1 + 1) ≤ A * ((r + 2 + 1) * A) := Nat.mul_le_mul_left A h3
        rw [← mul_assoc] at h4
        rw [show r + 1 + 2 = (r + 2) + 1 by ring, pow_succ]
        exact le_trans h4 hmul
    exact le_trans (h2 N (by omega)) h1
  nlinarith only [hge, hA100, hN]

private lemma pell_eq_of_isSquare_int {A : ℕ} (hA : 1 < A) {y : ℤ}
    (hsq : IsSquare (((A : ℤ) ^ 2 - 1) * y ^ 2 + 1)) :
    ∃ i : ℕ, y.natAbs = Pell.yn hA i ∧
      ((A : ℤ) ^ 2 - 1) * y ^ 2 + 1 = (Pell.xn hA i : ℤ) ^ 2 := by
  rcases hsq with ⟨r, hr⟩
  have hdz : ((A * A - 1 : ℕ) : ℤ) = (A : ℤ) ^ 2 - 1 := by
    rw [Pell.dz_val hA]; change (A : ℤ) * (A : ℤ) - 1 = _; ring
  have hnat_eq : r.natAbs * r.natAbs = (A * A - 1) * y.natAbs * y.natAbs + 1 := by
    have hz : ((r.natAbs * r.natAbs : ℕ) : ℤ) =
        (((A * A - 1) * y.natAbs * y.natAbs + 1 : ℕ) : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, hdz]
      rw [← sq (r.natAbs : ℤ), int_natAbs_sq, mul_assoc ((A : ℤ) ^ 2 - 1),
        ← sq (y.natAbs : ℤ), int_natAbs_sq]
      nlinarith only [hr]
    exact Int.ofNat.inj hz
  have hpell : r.natAbs * r.natAbs - (A * A - 1) * y.natAbs * y.natAbs = 1 := by omega
  obtain ⟨i, hxi, hyi⟩ := Pell.eq_pell hA hpell
  refine ⟨i, hyi, ?_⟩
  rw [← hxi, int_natAbs_sq]
  linarith only [hr]

private lemma pell_eq_of_isSquare_sub_one_int {A : ℕ} (hA : 1 < A) {u : ℤ}
    (hsq : IsSquare (((A : ℤ) ^ 2 - 1) * (u ^ 2 - 1)))
    (hdvd : ((A : ℤ) ^ 2 - 1) ∣ u ^ 2 - 1) :
    ∃ n : ℕ, u.natAbs = Pell.xn hA n ∧
      u ^ 2 - 1 = ((A : ℤ) ^ 2 - 1) * (Pell.yn hA n : ℤ) ^ 2 := by
  rcases hsq with ⟨r, hr⟩
  rcases hdvd with ⟨t, ht⟩
  have hD_pos : (0 : ℤ) < (A : ℤ) ^ 2 - 1 := by nlinarith
  have hD_ne : (A : ℤ) ^ 2 - 1 ≠ 0 := ne_of_gt hD_pos
  have hDr_dvd : ((A : ℤ) ^ 2 - 1) ^ 2 ∣ r ^ 2 := ⟨t, by nlinarith only [hr, ht]⟩
  have hDr : ((A : ℤ) ^ 2 - 1) ∣ r := by
    have hnat : ((A ^ 2 - 1 : ℕ) : ℤ) = (A : ℤ) ^ 2 - 1 := by
      rw [Nat.cast_sub (by nlinarith : 1 ≤ A ^ 2), Nat.cast_pow, Nat.cast_one]
    have hnat_sq : (A ^ 2 - 1) ^ 2 ∣ r.natAbs ^ 2 := by
      have : (((A ^ 2 - 1) ^ 2 : ℕ) : ℤ) ∣ ((r.natAbs ^ 2 : ℕ) : ℤ) := by
        push_cast; rw [hnat, sq_abs]; exact hDr_dvd
      exact Int.ofNat_dvd.mp this
    have hnat1 : (A ^ 2 - 1) ∣ r.natAbs := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hnat_sq
    rw [← hnat]
    exact Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hnat1)
  rcases hDr with ⟨v, rfl⟩
  have ht_eq : t = v ^ 2 := by
    have h1 : ((A : ℤ) ^ 2 - 1) ^ 2 * t = ((A : ℤ) ^ 2 - 1) ^ 2 * v ^ 2 := by
      nlinarith only [hr, ht]
    exact mul_left_cancel₀ (pow_ne_zero 2 hD_ne) h1
  have hu_eq : u ^ 2 - 1 = ((A : ℤ) ^ 2 - 1) * v ^ 2 := by rw [ht, ht_eq]
  have hdz : ((A * A - 1 : ℕ) : ℤ) = (A : ℤ) ^ 2 - 1 := by
    rw [Pell.dz_val hA]; change (A : ℤ) * (A : ℤ) - 1 = _; ring
  have hnat_eq : u.natAbs * u.natAbs = (A * A - 1) * v.natAbs * v.natAbs + 1 := by
    have hz : ((u.natAbs * u.natAbs : ℕ) : ℤ) =
        (((A * A - 1) * v.natAbs * v.natAbs + 1 : ℕ) : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, hdz]
      rw [← sq (u.natAbs : ℤ), int_natAbs_sq, mul_assoc ((A : ℤ) ^ 2 - 1),
        ← sq (v.natAbs : ℤ), int_natAbs_sq]
      nlinarith only [hu_eq]
    exact Int.ofNat.inj hz
  have hpell : u.natAbs * u.natAbs - (A * A - 1) * v.natAbs * v.natAbs = 1 := by omega
  obtain ⟨n, hxn, hyn⟩ := Pell.eq_pell hA hpell
  refine ⟨n, hxn, ?_⟩
  rw [hu_eq, ← hyn, int_natAbs_sq]

/-- Backward large-base Pell bound: `1024 * 4 ^ (N + 2) ≤ A` from `B 0` and
`D₁ ∣ (2 * w) ^ 2 - 1`. -/
theorem large_base_A_backward {N P_pow : ℕ} (hN : 4 ≤ N) (hP : 1 ≤ P_pow) {w : ℤ}
    (hsq : IsSquare (((2 * (N : ℤ) + 8) ^ 2 - 1) * ((2 * w) ^ 2 - 1)))
    (hdvd : ((2 * (N : ℤ) + 8) - 1) ^ 2 * ((2 * (N : ℤ) + 8) ^ 2 - 1) ∣ (2 * w) ^ 2 - 1) :
    let B₀ : ℤ := 2 * (N : ℤ) + 8
    let D₁ : ℤ := (B₀ - 1) ^ 2 * (B₀ ^ 2 - 1)
    let A_int : ℤ := 2 * (P_pow : ℤ) * D₁ * (2 * w) ^ 2
    w ≠ 0 ∧ 0 < A_int ∧ 1024 * 4 ^ (N + 2) ≤ A_int.toNat := by
  intro B₀ D₁ A_int
  set B₀_nat : ℕ := 2 * N + 8
  have hB₀_gt : 1 < B₀_nat := by omega
  have hB₀_cast : (B₀_nat : ℤ) = B₀ := by simp [B₀_nat, B₀]
  have hdvd_sq : ((B₀_nat : ℤ) ^ 2 - 1) ∣ (2 * w) ^ 2 - 1 :=
    dvd_trans (dvd_mul_left _ _) (by simpa [hB₀_cast] using hdvd)
  have hsq' : IsSquare (((B₀_nat : ℤ) ^ 2 - 1) * ((2 * w) ^ 2 - 1)) := by
    simpa [hB₀_cast] using hsq
  obtain ⟨k, hxk, hyk⟩ := pell_eq_of_isSquare_sub_one_int hB₀_gt hsq' hdvd_sq
  have hw_ne : w ≠ 0 := by
    intro hw0
    subst hw0
    simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_sub, mul_neg, mul_one] at hsq
    rcases hsq with ⟨r, hr⟩
    have hpos : (0 : ℤ) < (2 * (N : ℤ) + 8) ^ 2 - 1 := by nlinarith
    have hnn : 0 ≤ r * r := mul_self_nonneg r
    linarith only [hr, hpos, hnn]
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    rw [Pell.xn_zero, Int.natAbs_mul] at hxk
    change 2 * w.natAbs = 1 at hxk
    omega
  have hB0sub_dvd_yk : (B₀_nat - 1) ∣ Pell.yn hB₀_gt k := by
    have hdvd_y2 : ((B₀_nat - 1 : ℕ) : ℤ) ^ 2 ∣ (Pell.yn hB₀_gt k : ℤ) ^ 2 := by
      have hsub : ((B₀_nat - 1 : ℕ) : ℤ) = B₀ - 1 := by
        rw [Nat.cast_sub (by omega), hB₀_cast, Nat.cast_one]
      have hD_ne : (B₀_nat : ℤ) ^ 2 - 1 ≠ 0 := by nlinarith
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have h1 : ((B₀_nat : ℤ) ^ 2 - 1) * (Pell.yn hB₀_gt k : ℤ) ^ 2 =
          ((B₀_nat : ℤ) ^ 2 - 1) * (((B₀_nat - 1 : ℕ) : ℤ) ^ 2 * q) := by
        rw [← hyk, hq, hsub, hB₀_cast]; ring
      exact mul_left_cancel₀ hD_ne h1
    have hnat_sq : (B₀_nat - 1) ^ 2 ∣ Pell.yn hB₀_gt k ^ 2 :=
      Int.ofNat_dvd.mp (by exact_mod_cast hdvd_y2)
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hnat_sq
  have hk_ge : B₀_nat - 1 ≤ k := by
    have hmod := Pell.yn_modEq_a_sub_one (a1 := hB₀_gt) k
    have hdvd_k : (B₀_nat - 1) ∣ k := Nat.modEq_zero_iff_dvd.mp
      (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hB0sub_dvd_yk))
    exact Nat.le_of_dvd (by omega) hdvd_k
  have h2w_ge : B₀_nat ^ (2 * N + 7) ≤ (2 * w).natAbs := by
    rw [hxk]
    exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Pell.xn_ge_a_pow hB₀_gt k)
  have hB0_ge16 : 16 ≤ B₀_nat := by omega
  have hpow_ge : 1024 * 4 ^ (N + 2) ≤ (2 * w).natAbs := by
    have h1 : 16 ^ (2 * N + 7) ≤ B₀_nat ^ (2 * N + 7) := Nat.pow_le_pow_left hB0_ge16 _
    have h2 : 16 ^ (2 * N + 7) = 4 ^ (4 * N + 14) := by
      rw [show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
    have h3 : 1024 * 4 ^ (N + 2) ≤ 4 ^ (4 * N + 14) := by
      have h1024 : 1024 = 4 ^ 5 := by norm_num
      rw [h1024, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact le_trans h3 (le_trans (le_of_eq h2.symm) (le_trans h1 h2w_ge))
  have hD1_pos : (0 : ℤ) < D₁ := by
    have h1 : (1 : ℤ) < B₀ := by rw [← hB₀_cast]; exact_mod_cast hB₀_gt
    have h2 : (0 : ℤ) < (B₀ - 1) ^ 2 := by positivity
    have h3 : (0 : ℤ) < B₀ ^ 2 - 1 := by nlinarith
    exact mul_pos h2 h3
  have h2w_sq_pos : (0 : ℤ) < (2 * w) ^ 2 := sq_pos_of_ne_zero (by omega)
  have hA_pos : 0 < A_int := by
    have hP_pos : (0 : ℤ) < (P_pow : ℤ) := by exact_mod_cast hP
    have h1 : (0 : ℤ) < 2 * (P_pow : ℤ) * D₁ := by nlinarith only [hP_pos, hD1_pos]
    exact mul_pos h1 h2w_sq_pos
  refine ⟨hw_ne, hA_pos, ?_⟩
  have hA_ge_2w : ((2 * w).natAbs : ℤ) ≤ A_int := by
    have h1 : (1 : ℤ) ≤ 2 * (P_pow : ℤ) * D₁ := by
      have hP_z : (1 : ℤ) ≤ (P_pow : ℤ) := by exact_mod_cast hP
      nlinarith only [hP_z, hD1_pos]
    have h2 : ((2 * w).natAbs : ℤ) ≤ (2 * w) ^ 2 := by
      rw [← int_natAbs_sq (2 * w)]
      nlinarith
    nlinarith only [h1, h2, h2w_sq_pos]
  have hcast : ((1024 * 4 ^ (N + 2) : ℕ) : ℤ) ≤ (A_int.toNat : ℤ) := by
    rw [Int.toNat_of_nonneg (le_of_lt hA_pos)]
    exact le_trans (by exact_mod_cast hpow_ge) hA_ge_2w
  exact Int.ofNat_le.mp hcast

/-- Forward large-base Pell witness `w ≠ 0` at base `B₀ = 2 * N + 8`. -/
theorem large_base_A_forward {N : ℕ} (hN : 4 ≤ N) :
    let B₀ : ℤ := 2 * (N : ℤ) + 8
    let D₁ : ℤ := (B₀ - 1) ^ 2 * (B₀ ^ 2 - 1)
    ∃ w : ℤ, w ≠ 0 ∧
      IsSquare ((B₀ ^ 2 - 1) * ((2 * w) ^ 2 - 1)) ∧
      D₁ ∣ (2 * w) ^ 2 - 1 := by
  intro B₀ D₁
  set B₀_nat : ℕ := 2 * N + 8
  have hB₀_gt : 1 < B₀_nat := by omega
  have hB₀_cast : (B₀_nat : ℤ) = B₀ := by simp [B₀_nat, B₀]
  set k : ℕ := B₀_nat - 1
  have hk_odd : Odd k := ⟨N + 3, by omega⟩
  have hB₀_even : Even B₀_nat := ⟨N + 4, by omega⟩
  have hxn_even : Even (Pell.xn hB₀_gt k) := even_xn_of_even_of_odd hB₀_gt hB₀_even hk_odd
  rcases hxn_even with ⟨w_nat, hw_nat⟩
  have h2w : 2 * (w_nat : ℤ) = (Pell.xn hB₀_gt k : ℤ) := by omega
  have hdiff : (2 * (w_nat : ℤ)) ^ 2 - 1 = (B₀ ^ 2 - 1) * (Pell.yn hB₀_gt k : ℤ) ^ 2 := by
    have hp := pell_eqz_sq hB₀_gt k
    rw [hB₀_cast] at hp
    rw [h2w]
    linarith only [hp]
  refine ⟨(w_nat : ℤ), ?_, ?_, ?_⟩
  · have hpos := Pell.x_pos (a1 := hB₀_gt) k
    omega
  · refine ⟨(B₀ ^ 2 - 1) * (Pell.yn hB₀_gt k : ℤ), ?_⟩
    rw [hdiff]; ring
  · have hmod := Pell.yn_modEq_a_sub_one (a1 := hB₀_gt) k
    have hdvd_nat : (B₀_nat - 1) ∣ Pell.yn hB₀_gt k :=
      Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
    have hdvd_z : (B₀ - 1) ∣ (Pell.yn hB₀_gt k : ℤ) := by
      have hsub : ((B₀_nat - 1 : ℕ) : ℤ) = B₀ - 1 := by
        rw [Nat.cast_sub (by omega), hB₀_cast, Nat.cast_one]
      rw [← hsub]; exact Int.ofNat_dvd.mpr hdvd_nat
    rcases hdvd_z with ⟨c, hc⟩
    refine ⟨c ^ 2, ?_⟩
    rw [hdiff, hc]
    simp only [D₁]
    ring

private lemma four_mul_dvd_bp_sub_one (A y D₁ u' : ℤ) :
    let u := 1 + 4 * D₁ * (y ^ 4 * (A ^ 2 - 1)) * u'
    4 * y ∣ (A + u ^ 2 * (4 * A * y ^ 2 - A + 1)) - 1 := by
  intro u
  set k : ℤ := D₁ * y ^ 3 * (A ^ 2 - 1) * u'
  have hu : u = 1 + 4 * y * k := by dsimp only [u, k]; ring
  rw [hu]
  exact ⟨A * y + (2 * k + 4 * y * k ^ 2) * (4 * A * y ^ 2 - A + 1), by ring⟩

private lemma pell_index_pinning_step2 {A N i n : ℕ} (hA : 1 < A) {y u bp tp : ℤ}
    (hy_abs_gt : 2 * N + 3 < y.natAbs) (hi_ge2 : 2 ≤ i)
    (h2i_lt_y : 2 * i < y.natAbs) (h2i_le_n : 2 * i ≤ n)
    (hxi : ((A : ℤ) ^ 2 - 1) * y ^ 2 + 1 = (Pell.xn hA i : ℤ) ^ 2)
    (hun : u.natAbs = Pell.xn hA n) (hy_dvd_n : y.natAbs ∣ n)
    (hbp_gt : 1 < bp) (hB3 : IsSquare ((bp ^ 2 - 1) * tp ^ 2 + 1))
    (hdvd : u ∣ (bp ^ 2 - 1) * tp ^ 2 - ((A : ℤ) ^ 2 - 1) * y ^ 2)
    (hbp_sub_A : u ∣ bp - (A : ℤ))
    (h4y_dvd : 4 * y ∣ bp - 1)
    (h2y_dvd : 2 * y ∣ tp - ((N + 1 : ℕ) : ℤ)) : i = N + 1 := by
  set B_nat : ℕ := bp.toNat
  have hB_gt : 1 < B_nat := by omega
  have hB_cast : (B_nat : ℤ) = bp := Int.toNat_of_nonneg (by omega)
  have hB3' : IsSquare (((B_nat : ℤ) ^ 2 - 1) * tp ^ 2 + 1) := by
    rw [hB_cast]; exact hB3
  obtain ⟨j, htj, hsj⟩ := pell_eq_of_isSquare_int hB_gt hB3'
  have hB_mod_A : B_nat ≡ A [MOD u.natAbs] := by
    have hdvd_u : (u.natAbs : ℤ) ∣ (B_nat : ℤ) - (A : ℤ) := by
      rw [hB_cast]; exact Int.natAbs_dvd.mpr hbp_sub_A
    exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by
      rcases hdvd_u with ⟨c, hc⟩; exact ⟨-c, by linarith only [hc]⟩))
  have hxn_mod : Pell.xn hB_gt j ≡ Pell.xn hA j [MOD u.natAbs] :=
    (Pell.xy_modEq_of_modEq hB_gt hA hB_mod_A j).1
  have hsq_mod : Pell.xn hA j ^ 2 ≡ Pell.xn hA i ^ 2 [MOD u.natAbs] := by
    have hdvd_diff : u ∣ (Pell.xn hB_gt j : ℤ) ^ 2 - (Pell.xn hA i : ℤ) ^ 2 := by
      rw [hB_cast] at hsj
      rw [sub_eq_of_add_one_eq hsj hxi]
      exact hdvd
    have hB_sq_mod : Pell.xn hB_gt j ^ 2 ≡ Pell.xn hA i ^ 2 [MOD u.natAbs] := by
      have hdvd_u : (u.natAbs : ℤ) ∣ ((Pell.xn hB_gt j ^ 2 : ℕ) : ℤ) -
          ((Pell.xn hA i ^ 2 : ℕ) : ℤ) := by
        simp only [Nat.cast_pow]; exact Int.natAbs_dvd.mpr hdvd_diff
      exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by
        rcases hdvd_u with ⟨c, hc⟩; exact ⟨-c, by linarith only [hc]⟩))
    exact (hxn_mod.pow 2).symm.trans hB_sq_mod
  have h2j_mod : Pell.xn hA (2 * j) ≡ Pell.xn hA (2 * i) [MOD Pell.xn hA n] := by
    rw [← hun]
    have hmul2 : 2 * Pell.xn hA j ^ 2 ≡ 2 * Pell.xn hA i ^ 2 [MOD u.natAbs] := hsq_mod.mul_left 2
    rw [← xn_two_mul_add_one hA j, ← xn_two_mul_add_one hA i] at hmul2
    exact Nat.ModEq.add_right_cancel' 1 hmul2
  have h4n := Pell.modEq_of_xn_modEq hA (by omega : 0 < 2 * i) h2i_le_n h2j_mod
  have h2y_dvd_2n : 2 * y.natAbs ∣ 2 * n := mul_dvd_mul_left 2 hy_dvd_n
  have hj_mod_2y : j ≡ i [MOD 2 * y.natAbs] ∨ j + i ≡ 0 [MOD 2 * y.natAbs] := by
    have hdiv2 : ∀ a b : ℕ, 2 * a ≡ 2 * b [MOD 4 * n] → a ≡ b [MOD 2 * n] := by
      intro a b hab
      rw [Nat.ModEq] at hab ⊢
      have h1 : 2 * (a % (2 * n)) = (2 * a) % (4 * n) := by
        rw [show 4 * n = 2 * (2 * n) by ring, Nat.mul_mod_mul_left]
      have h2 : 2 * (b % (2 * n)) = (2 * b) % (4 * n) := by
        rw [show 4 * n = 2 * (2 * n) by ring, Nat.mul_mod_mul_left]
      omega
    rcases h4n with h1 | h2
    · left; exact (hdiv2 j i h1).of_dvd h2y_dvd_2n
    · right
      have h2' : 2 * (j + i) ≡ 2 * 0 [MOD 4 * n] := by simpa [mul_add] using h2
      exact (hdiv2 (j + i) 0 h2').of_dvd h2y_dvd_2n
  have h4y_dvd_Bsub : 4 * y.natAbs ∣ B_nat - 1 := by
    have hdvd_nat : ((4 * y.natAbs : ℕ) : ℤ) ∣ ((B_nat - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega), hB_cast, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      have : (4 : ℤ) * (y.natAbs : ℤ) = (4 * y).natAbs := by
        rw [Int.natAbs_mul]; norm_num
      rw [this]
      exact Int.natAbs_dvd.mpr h4y_dvd
    exact Int.ofNat_dvd.mp hdvd_nat
  have hj_mod_tp : j ≡ tp.natAbs [MOD 4 * y.natAbs] := by
    rw [htj]
    exact ((Pell.yn_modEq_a_sub_one hB_gt j).of_dvd h4y_dvd_Bsub).symm
  have htp_mod : tp.natAbs ≡ N + 1 [MOD 2 * y.natAbs] ∨
      tp.natAbs + (N + 1) ≡ 0 [MOD 2 * y.natAbs] := by
    have hdvd_2y : ((2 * y.natAbs : ℕ) : ℤ) ∣ tp - ((N + 1 : ℕ) : ℤ) := by
      have h2 : ((2 * y.natAbs : ℕ) : ℤ) = ((2 * y).natAbs : ℤ) := by
        rw [Int.natAbs_mul]; norm_num
      rw [h2]; exact Int.natAbs_dvd.mpr h2y_dvd
    rcases Int.natAbs_eq tp with hpos | hneg
    · left
      have hmod_z : ((tp.natAbs : ℕ) : ℤ) ≡ ((N + 1 : ℕ) : ℤ) [ZMOD ((2 * y.natAbs : ℕ) : ℤ)] :=
        Int.modEq_iff_dvd.mpr (by
          rcases hdvd_2y with ⟨c, hc⟩; refine ⟨-c, ?_⟩; linarith only [hpos, hc])
      exact Int.natCast_modEq_iff.mp hmod_z
    · right
      have hmod_z : (((tp.natAbs + (N + 1) : ℕ) : ℤ)) ≡ (0 : ℤ)
          [ZMOD ((2 * y.natAbs : ℕ) : ℤ)] :=
        Int.modEq_iff_dvd.mpr (by
          rcases hdvd_2y with ⟨c, hc⟩; rw [Nat.cast_add]; refine ⟨c, ?_⟩; linarith only [hneg, hc])
      exact Int.natCast_modEq_iff.mp hmod_z
  have hj_mod_2y_tp : j ≡ tp.natAbs [MOD 2 * y.natAbs] :=
    hj_mod_tp.of_dvd ⟨2, by ring⟩
  have hi_mod_N : i ≡ N + 1 [MOD 2 * y.natAbs] ∨ i + (N + 1) ≡ 0 [MOD 2 * y.natAbs] := by
    rcases hj_mod_2y with hji | hji0
    · rcases htp_mod with ht1 | ht2
      · left; exact hji.symm.trans (hj_mod_2y_tp.trans ht1)
      · right; exact ((hji.symm.trans hj_mod_2y_tp).add_right (N + 1)).trans ht2
    · rcases htp_mod with ht1 | ht2
      · right
        have h1 : j + i ≡ tp.natAbs + i [MOD 2 * y.natAbs] := hj_mod_2y_tp.add_right i
        have h2 : tp.natAbs + i ≡ (N + 1) + i [MOD 2 * y.natAbs] := ht1.add_right i
        simpa [add_comm] using h2.symm.trans (h1.symm.trans hji0)
      · left
        have h1 : j + (N + 1) ≡ 0 [MOD 2 * y.natAbs] :=
          (hj_mod_2y_tp.add_right (N + 1)).trans ht2
        have h2 : j + i ≡ j + (N + 1) [MOD 2 * y.natAbs] := hji0.trans h1.symm
        exact Nat.ModEq.add_left_cancel' j h2
  have hsum_lt : i + (N + 1) < 2 * y.natAbs := by omega
  have hi_lt : i < 2 * y.natAbs := by omega
  have hN_lt : N + 1 < 2 * y.natAbs := by omega
  rcases hi_mod_N with h1 | h2
  · rw [Nat.ModEq, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hN_lt] at h1
    exact h1
  · rw [Nat.ModEq, Nat.mod_eq_of_lt hsum_lt, Nat.zero_mod] at h2
    omega

/-- Backward double-angle Pell index pinning: pins `|y| = Pell.yn hA (N + 1)` and
`x_sq = (Pell.xn hA (N + 1)) ^ 2`. -/
theorem pell_index_pinning_backward {A N : ℕ} (hA : 1 < A) (hA100 : 100 ≤ A)
    (hN : 4 ≤ N) {D₁ y' u' q : ℤ} (hD₁_pos : 0 < D₁) (hu'_ne : u' ≠ 0)
    (hy_gt : (2 * (N : ℤ) + 3) ^ 2 < (2 * y' + 1) ^ 2)
    (hB1 : IsSquare (((A : ℤ) ^ 2 - 1) * (2 * y' + 1) ^ 2 + 1))
    (hB2 : IsSquare (((A : ℤ) ^ 2 - 1) *
      ((1 + 4 * D₁ * ((2 * y' + 1) ^ 4 * ((A : ℤ) ^ 2 - 1)) * u') ^ 2 - 1)))
    (hB3 : let y := 2 * y' + 1
      let u := 1 + 4 * D₁ * (y ^ 4 * ((A : ℤ) ^ 2 - 1)) * u'
      let bp := (A : ℤ) + u ^ 2 * (4 * (A : ℤ) * y ^ 2 - (A : ℤ) + 1)
      let tp := ((N + 1 : ℕ) : ℤ) + 4 * y * q
      IsSquare ((bp ^ 2 - 1) * tp ^ 2 + 1))
    (hdvd : let y := 2 * y' + 1
      let u := 1 + 4 * D₁ * (y ^ 4 * ((A : ℤ) ^ 2 - 1)) * u'
      let bp := (A : ℤ) + u ^ 2 * (4 * (A : ℤ) * y ^ 2 - (A : ℤ) + 1)
      let tp := ((N + 1 : ℕ) : ℤ) + 4 * y * q
      u ∣ (bp ^ 2 - 1) * tp ^ 2 - ((A : ℤ) ^ 2 - 1) * y ^ 2) :
    (2 * y' + 1).natAbs = Pell.yn hA (N + 1) ∧
      ((A : ℤ) ^ 2 - 1) * (2 * y' + 1) ^ 2 + 1 = (Pell.xn hA (N + 1) : ℤ) ^ 2 := by
  set y : ℤ := 2 * y' + 1
  set D₂ : ℤ := y ^ 4 * ((A : ℤ) ^ 2 - 1)
  set u : ℤ := 1 + 4 * D₁ * D₂ * u'
  set bp : ℤ := (A : ℤ) + u ^ 2 * (4 * (A : ℤ) * y ^ 2 - (A : ℤ) + 1)
  set tp : ℤ := ((N + 1 : ℕ) : ℤ) + 4 * y * q
  obtain ⟨i, hyi, hxi⟩ := pell_eq_of_isSquare_int hA hB1
  have hy_abs_gt : 2 * N + 3 < y.natAbs := by
    have h1 : ((2 * N + 3 : ℕ) : ℤ) ^ 2 < (y.natAbs : ℤ) ^ 2 := by
      push_cast; rw [sq_abs]; exact hy_gt
    have h2 : (2 * N + 3) ^ 2 < y.natAbs ^ 2 := by exact_mod_cast h1
    by_contra hle
    push Not at hle
    have hmul : y.natAbs * y.natAbs ≤ (2 * N + 3) * (2 * N + 3) := Nat.mul_le_mul hle hle
    rw [← sq, ← sq] at hmul
    omega
  have hi_ge2 : 2 ≤ i := by
    by_contra hlt
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · rw [Pell.yn_zero] at hyi; omega
    · rw [Pell.yn_one] at hyi; omega
  have h2i_lt_y : 2 * i < y.natAbs := by rw [hyi]; exact two_mul_lt_yn hA hA100 hi_ge2
  have hu_dvd_sub1 : ((A : ℤ) ^ 2 - 1) ∣ u ^ 2 - 1 := by
    refine ⟨4 * D₁ * y ^ 4 * u' * (u + 1), ?_⟩
    simp only [u, D₂]; ring
  obtain ⟨n, hun, hyn⟩ := pell_eq_of_isSquare_sub_one_int hA hB2 hu_dvd_sub1
  have hu_ne1 : u ≠ 1 ∧ u ≠ -1 := by
    have hD2_pos : 0 < D₂ := by
      have hy2 : 1 ≤ y ^ 2 := by
        have : y ≠ 0 := by omega
        nlinarith [sq_pos_of_ne_zero this]
      have hA2 : 0 < (A : ℤ) ^ 2 - 1 := by nlinarith
      have hy4 : 0 < y ^ 4 := by nlinarith only [hy2]
      exact mul_pos hy4 hA2
    have hprod_ne : 4 * D₁ * D₂ * u' ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (ne_of_gt hD₁_pos))
        (ne_of_gt hD2_pos)) hu'_ne
    constructor
    · intro h1; exact hprod_ne (by linarith only [h1])
    · intro hm1
      have hdiv : 1 + 4 * (D₁ * D₂ * u') = -1 := by
        simp only [u] at hm1; linarith only [hm1]
      omega
  have hn_pos : 1 ≤ n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    rw [Pell.xn_zero] at hun
    rcases Int.natAbs_eq u with h1 | h2
    · exact hu_ne1.1 (by omega)
    · exact hu_ne1.2 (by omega)
  have hy_dvd_n : y.natAbs ∣ n := by
    have hy4_dvd : y ^ 4 ∣ (Pell.yn hA n : ℤ) ^ 2 := by
      have hA2_ne : (A : ℤ) ^ 2 - 1 ≠ 0 := by nlinarith
      refine ⟨4 * D₁ * u' * (u + 1), ?_⟩
      have h1 : ((A : ℤ) ^ 2 - 1) * (Pell.yn hA n : ℤ) ^ 2 =
          ((A : ℤ) ^ 2 - 1) * (y ^ 4 * (4 * D₁ * u' * (u + 1))) := by
        rw [← hyn]; simp only [u, D₂]; ring
      exact mul_left_cancel₀ hA2_ne h1
    have hnat4 : (y.natAbs ^ 2) ^ 2 ∣ Pell.yn hA n ^ 2 := by
      have : (((y.natAbs ^ 2) ^ 2 : ℕ) : ℤ) ∣ ((Pell.yn hA n ^ 2 : ℕ) : ℤ) := by
        push_cast
        rw [sq_abs, show (y ^ 2) ^ 2 = y ^ 4 by ring]
        exact hy4_dvd
      exact Int.ofNat_dvd.mp this
    have hysq : y.natAbs * y.natAbs ∣ Pell.yn hA n := by
      rw [← sq]; exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hnat4
    rw [hyi] at hysq ⊢
    exact Pell.dvd_of_ysq_dvd hA hysq
  have h2i_le_n : 2 * i ≤ n :=
    le_of_lt (lt_of_lt_of_le h2i_lt_y (Nat.le_of_dvd (by omega) hy_dvd_n))
  have hbp_gt : (1 : ℤ) < bp := by
    have hu_ne0 : u ≠ 0 := by
      intro h0
      have hdiv : 1 + 4 * (D₁ * D₂ * u') = 0 := by
        simp only [u] at h0; linarith only [h0]
      omega
    have hu2 : 1 ≤ u ^ 2 := by nlinarith [sq_pos_of_ne_zero hu_ne0]
    have hy2 : 1 ≤ y ^ 2 := by
      have : y ≠ 0 := by omega
      nlinarith [sq_pos_of_ne_zero this]
    have hA_z : (100 : ℤ) ≤ (A : ℤ) := by exact_mod_cast hA100
    have hterm : 1 ≤ 4 * (A : ℤ) * y ^ 2 - (A : ℤ) + 1 := by nlinarith only [hA_z, hy2]
    dsimp only [bp]
    nlinarith only [hu2, hterm, hA_z]
  have hbp_sub_A : u ∣ bp - (A : ℤ) :=
    ⟨u * (4 * (A : ℤ) * y ^ 2 - (A : ℤ) + 1), by simp only [bp]; ring⟩
  have h4y_dvd : 4 * y ∣ bp - 1 := four_mul_dvd_bp_sub_one (A : ℤ) y D₁ u'
  have h2y_dvd : 2 * y ∣ tp - ((N + 1 : ℕ) : ℤ) := ⟨2 * q, by simp only [tp]; ring⟩
  have hi_eq : i = N + 1 := pell_index_pinning_step2 hA hy_abs_gt hi_ge2 h2i_lt_y h2i_le_n
    hxi hun hy_dvd_n hbp_gt hB3 hdvd hbp_sub_A h4y_dvd h2y_dvd
  subst hi_eq
  exact ⟨hyi, hxi⟩

/-- Forward Pell index-pinning witness `(y', u', q)` for `N + 1` with `Even N`. -/
theorem pell_index_pinning_forward {A N : ℕ} (hA : 1 < A) (hA100 : 100 ≤ A)
    (hN : 4 ≤ N) (hNeven : Even N) {D₁ : ℤ} (hD₁_ge : 4 ≤ D₁) (hD₁_dvd : D₁ ∣ (A : ℤ)) :
    ∃ y' u' q : ℤ,
      let y := 2 * y' + 1
      let D₂ := y ^ 4 * ((A : ℤ) ^ 2 - 1)
      let u := 1 + 4 * D₁ * D₂ * u'
      let bp := (A : ℤ) + u ^ 2 * (4 * (A : ℤ) * y ^ 2 - (A : ℤ) + 1)
      let tp := ((N + 1 : ℕ) : ℤ) + 4 * y * q
      y = (Pell.yn hA (N + 1) : ℤ) ∧
      u' ≠ 0 ∧
      16 * (2 * (N : ℤ) + 3) ^ 2 < y ^ 2 ∧
      16 * (1 : ℤ) ^ 2 < u' ^ 2 ∧
      IsSquare (((A : ℤ) ^ 2 - 1) * y ^ 2 + 1) ∧
      IsSquare (((A : ℤ) ^ 2 - 1) * (u ^ 2 - 1)) ∧
      IsSquare ((bp ^ 2 - 1) * tp ^ 2 + 1) ∧
      u ∣ (bp ^ 2 - 1) * tp ^ 2 - ((A : ℤ) ^ 2 - 1) * y ^ 2 := by
  set i : ℕ := N + 1
  have hi_odd : Odd i := by rcases hNeven with ⟨r, rfl⟩; exact ⟨r, by omega⟩
  set y_nat : ℕ := Pell.yn hA i
  have hy_odd : Odd y_nat := by
    have hmod := Pell.yn_modEq_two (a1 := hA) i
    rcases hi_odd with ⟨r, hr⟩
    have h1 : y_nat % 2 = 1 := by
      change Pell.yn hA i % 2 = 1
      rw [Nat.ModEq] at hmod
      omega
    exact Nat.odd_iff.mpr h1
  rcases hy_odd with ⟨y'_nat, hy'_nat⟩
  have hy_eq : 2 * (y'_nat : ℤ) + 1 = (y_nat : ℤ) := by exact_mod_cast hy'_nat.symm
  have hy_gt4 : 4 * (2 * N + 3) < y_nat := four_mul_two_mul_add_three_lt_yn hA hA100 hN
  have hy_pos : 1 ≤ y_nat := by omega
  -- Construct u = Pell.xn hA (4 * i * y_nat)
  set k : ℕ := i * y_nat
  have hk_odd : Odd k := hi_odd.mul (Nat.odd_iff.mpr (by omega))
  have hA_dvd_xk : A ∣ Pell.xn hA k := dvd_xn_of_odd hA hk_odd
  have hy2_dvd_yk : y_nat * y_nat ∣ Pell.yn hA k := Pell.ysq_dvd_yy hA i
  set m : ℕ := 2 * k
  have hym_eq : Pell.yn hA m = 2 * Pell.xn hA k * Pell.yn hA k := by
    rw [show m = k + k by ring, Pell.yn_add]; ring
  set D₁_nat : ℕ := D₁.toNat
  have hD₁_cast : (D₁_nat : ℤ) = D₁ := Int.toNat_of_nonneg (by omega)
  have hD₁_dvd_A : D₁_nat ∣ A := Int.ofNat_dvd.mp (by rwa [hD₁_cast])
  have hD₁_dvd_xk : D₁_nat ∣ Pell.xn hA k := dvd_trans hD₁_dvd_A hA_dvd_xk
  have hD₁_y2_dvd_ym : 2 * D₁_nat * y_nat ^ 2 ∣ Pell.yn hA m := by
    rw [hym_eq, sq]
    rcases hD₁_dvd_xk with ⟨c1, hc1⟩
    rcases hy2_dvd_yk with ⟨c2, hc2⟩
    refine ⟨c1 * c2, ?_⟩
    rw [hc1, hc2]; ring
  rcases hD₁_y2_dvd_ym with ⟨c_m, hc_m⟩
  have hcm_pos : 1 ≤ c_m := by
    by_contra hc0
    have h0 : c_m = 0 := by omega
    rw [h0, mul_zero] at hc_m
    have hgt : 0 < Pell.yn hA m := by
      have : 1 ≤ m := by
        dsimp only [m, k]
        have : 1 ≤ i := by omega
        nlinarith only [this, hy_pos]
      have := Pell.yn_ge_n (a1 := hA) m; omega
    omega
  set u_nat : ℕ := Pell.xn hA (2 * m)
  have hu_sub1 : (u_nat : ℤ) - 1 = 2 * ((A : ℤ) ^ 2 - 1) * (Pell.yn hA m : ℤ) ^ 2 :=
    xn_two_mul_sub_one_int hA m
  set u'_val : ℤ := 2 * D₁ * (c_m : ℤ) ^ 2
  have hu'_ge8 : 8 ≤ u'_val := by
    have hcm_z : (1 : ℤ) ≤ (c_m : ℤ) := by exact_mod_cast hcm_pos
    dsimp only [u'_val]
    nlinarith only [hD₁_ge, hcm_z]
  have hu_eq : 1 + 4 * D₁ * ((y_nat : ℤ) ^ 4 * ((A : ℤ) ^ 2 - 1)) * u'_val = (u_nat : ℤ) := by
    have hym_z : (Pell.yn hA m : ℤ) = 2 * D₁ * (y_nat : ℤ) ^ 2 * (c_m : ℤ) := by
      have : ((Pell.yn hA m : ℕ) : ℤ) = ((2 * D₁_nat * y_nat ^ 2 * c_m : ℕ) : ℤ) := by
        exact_mod_cast hc_m
      push_cast at this
      rw [hD₁_cast] at this
      exact this
    have h1 : 2 * ((A : ℤ) ^ 2 - 1) * (Pell.yn hA m : ℤ) ^ 2 =
        4 * D₁ * ((y_nat : ℤ) ^ 4 * ((A : ℤ) ^ 2 - 1)) * u'_val := by
      rw [hym_z]; simp only [u'_val]; ring
    linarith only [hu_sub1, h1]
  set bp : ℤ := (A : ℤ) + (u_nat : ℤ) ^ 2 * (4 * (A : ℤ) * (y_nat : ℤ) ^ 2 - (A : ℤ) + 1)
  have hbp_gt : (1 : ℤ) < bp := by
    have hu_pos : 1 ≤ u_nat := Pell.x_pos hA (2 * m)
    have hu_z : (1 : ℤ) ≤ (u_nat : ℤ) := by exact_mod_cast hu_pos
    have hy_z : (1 : ℤ) ≤ (y_nat : ℤ) := by exact_mod_cast hy_pos
    have hA_z : (100 : ℤ) ≤ (A : ℤ) := by exact_mod_cast hA100
    have hu2 : (1 : ℤ) ≤ (u_nat : ℤ) ^ 2 := by nlinarith only [hu_z]
    have hy2 : (1 : ℤ) ≤ (y_nat : ℤ) ^ 2 := by nlinarith only [hy_z]
    have hterm : (1 : ℤ) ≤ 4 * (A : ℤ) * (y_nat : ℤ) ^ 2 - (A : ℤ) + 1 := by
      nlinarith only [hA_z, hy2]
    dsimp only [bp]
    nlinarith only [hu2, hterm, hA_z]
  set B_nat : ℕ := bp.toNat
  have hB_gt : 1 < B_nat := by omega
  have hB_cast : (B_nat : ℤ) = bp := Int.toNat_of_nonneg (by omega)
  have h4y_dvd_Bsub : 4 * y_nat ∣ B_nat - 1 := by
    have hu_mod : 4 * (y_nat : ℤ) ∣ (u_nat : ℤ) - 1 := by
      refine ⟨D₁ * (y_nat : ℤ) ^ 3 * ((A : ℤ) ^ 2 - 1) * u'_val, ?_⟩
      linarith only [hu_eq]
    rcases hu_mod with ⟨r, hr⟩
    have hu_r : (u_nat : ℤ) = 1 + 4 * (y_nat : ℤ) * r := by linarith only [hr]
    have hdvd_z : 4 * (y_nat : ℤ) ∣ bp - 1 := by
      refine ⟨(A : ℤ) * (y_nat : ℤ) +
        (2 * r + 4 * (y_nat : ℤ) * r ^ 2) * (4 * (A : ℤ) * (y_nat : ℤ) ^ 2 - (A : ℤ) + 1), ?_⟩
      simp only [bp, hu_r]; ring
    have hdvd_nat : ((4 * y_nat : ℕ) : ℤ) ∣ ((B_nat - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega), hB_cast, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      exact hdvd_z
    exact Int.ofNat_dvd.mp hdvd_nat
  have htp_mod : Pell.yn hB_gt i ≡ i [MOD 4 * y_nat] :=
    (Pell.yn_modEq_a_sub_one hB_gt i).of_dvd h4y_dvd_Bsub
  have htp_dvd : 4 * (y_nat : ℤ) ∣ (Pell.yn hB_gt i : ℤ) - (i : ℤ) := by
    have hmod_z : ((Pell.yn hB_gt i : ℕ) : ℤ) ≡ (i : ℤ) [ZMOD ((4 * y_nat : ℕ) : ℤ)] :=
      Int.natCast_modEq_iff.mpr htp_mod
    have h := Int.modEq_iff_dvd.mp hmod_z
    push_cast at h
    rcases h with ⟨c, hc⟩
    exact ⟨-c, by linarith only [hc]⟩
  rcases htp_dvd with ⟨q_val, hq_val⟩
  have htp_eq : (i : ℤ) + 4 * (y_nat : ℤ) * q_val = (Pell.yn hB_gt i : ℤ) := by
    linarith only [hq_val]
  refine ⟨(y'_nat : ℤ), u'_val, q_val, ?_⟩
  dsimp only
  rw [hy_eq, hu_eq]
  change (y_nat : ℤ) = (y_nat : ℤ) ∧ u'_val ≠ 0 ∧
    16 * (2 * (N : ℤ) + 3) ^ 2 < (y_nat : ℤ) ^ 2 ∧
    16 * (1 : ℤ) ^ 2 < u'_val ^ 2 ∧
    IsSquare (((A : ℤ) ^ 2 - 1) * (y_nat : ℤ) ^ 2 + 1) ∧
    IsSquare (((A : ℤ) ^ 2 - 1) * ((u_nat : ℤ) ^ 2 - 1)) ∧
    IsSquare ((bp ^ 2 - 1) * ((i : ℤ) + 4 * (y_nat : ℤ) * q_val) ^ 2 + 1) ∧
    (u_nat : ℤ) ∣ (bp ^ 2 - 1) * ((i : ℤ) + 4 * (y_nat : ℤ) * q_val) ^ 2 -
      ((A : ℤ) ^ 2 - 1) * (y_nat : ℤ) ^ 2
  rw [htp_eq]
  have hp_i : ((A : ℤ) ^ 2 - 1) * (y_nat : ℤ) ^ 2 + 1 = (Pell.xn hA i : ℤ) ^ 2 := by
    linarith only [pell_eqz_sq hA i]
  have hp_u : (u_nat : ℤ) ^ 2 - 1 = ((A : ℤ) ^ 2 - 1) * (Pell.yn hA (2 * m) : ℤ) ^ 2 := by
    linarith only [pell_eqz_sq hA (2 * m)]
  have hp_B : (bp ^ 2 - 1) * (Pell.yn hB_gt i : ℤ) ^ 2 + 1 = (Pell.xn hB_gt i : ℤ) ^ 2 := by
    have hp := pell_eqz_sq hB_gt i
    rw [hB_cast] at hp
    linarith only [hp]
  refine ⟨rfl, by omega, ?_, by nlinarith only [hu'_ge8], ?_, ?_, ?_, ?_⟩
  · have h1 : (4 * (2 * (N : ℤ) + 3)) < (y_nat : ℤ) := by exact_mod_cast hy_gt4
    have h2 : (0 : ℤ) ≤ 2 * (N : ℤ) + 3 := by positivity
    nlinarith only [h1, h2]
  · exact ⟨(Pell.xn hA i : ℤ), by rw [hp_i, sq]⟩
  · exact ⟨((A : ℤ) ^ 2 - 1) * (Pell.yn hA (2 * m) : ℤ), by rw [hp_u]; ring⟩
  · exact ⟨(Pell.xn hB_gt i : ℤ), by rw [hp_B, sq]⟩
  · have hdiff : (bp ^ 2 - 1) * (Pell.yn hB_gt i : ℤ) ^ 2 - ((A : ℤ) ^ 2 - 1) * (y_nat : ℤ) ^ 2 =
        (Pell.xn hB_gt i : ℤ) ^ 2 - (Pell.xn hA i : ℤ) ^ 2 := by
      linarith only [hp_B, hp_i]
    rw [hdiff]
    have hB_mod_A : B_nat ≡ A [MOD u_nat] := by
      have hdvd_z : (u_nat : ℤ) ∣ (B_nat : ℤ) - (A : ℤ) := by
        rw [hB_cast]
        exact ⟨(u_nat : ℤ) * (4 * (A : ℤ) * (y_nat : ℤ) ^ 2 - (A : ℤ) + 1), by simp [bp]; ring⟩
      exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by
        rcases hdvd_z with ⟨c, hc⟩; exact ⟨-c, by linarith only [hc]⟩))
    have hxn_mod : Pell.xn hB_gt i ≡ Pell.xn hA i [MOD u_nat] :=
      (Pell.xy_modEq_of_modEq hB_gt hA hB_mod_A i).1
    have hmod_z : ((Pell.xn hB_gt i : ℤ) ^ 2) ≡ ((Pell.xn hA i : ℤ) ^ 2) [ZMOD (u_nat : ℤ)] :=
      (Int.natCast_modEq_iff.mpr hxn_mod).pow 2
    rcases Int.modEq_iff_dvd.mp hmod_z with ⟨c, hc⟩
    exact ⟨-c, by linarith only [hc]⟩

/-! ### 2. Denominator-Cleared Eight-Ratio Inequality Combiner -/

/-- Denominator-cleared combiner for 8 squared-ratio inequalities over `ℤ`. -/
def ineqComb (num den : Fin 8 → ℤ) : ℤ :=
  (∏ j : Fin 8, (den j) ^ 2) - 1 -
    ∑ j : Fin 8, (num j) ^ 2 * ∏ l ∈ Finset.univ.erase j, (den l) ^ 2

/-- Polynomial version of `ineqComb` for 8 numerator/denominator pairs. -/
noncomputable def ineqCombPoly {σ : Type*} (num den : Fin 8 → MvPolynomial σ ℤ) :
    MvPolynomial σ ℤ :=
  (∏ j : Fin 8, (den j) ^ 2) - 1 -
    ∑ j : Fin 8, (num j) ^ 2 * ∏ l ∈ Finset.univ.erase j, (den l) ^ 2

/-- Evaluation identity for `ineqCombPoly`. -/
theorem eval_ineqCombPoly {σ : Type*} (num den : Fin 8 → MvPolynomial σ ℤ) (v : σ → ℤ) :
    MvPolynomial.eval v (ineqCombPoly num den) =
      ineqComb (fun j ↦ MvPolynomial.eval v (num j)) (fun j ↦ MvPolynomial.eval v (den j)) := by
  simp [ineqCombPoly, ineqComb]

/-- Forward bound: if every `16 * num ^ 2 < den ^ 2` and `den ≠ 0`, then
`0 ≤ ineqComb num den`. -/
theorem ineqComb_nonneg_of_ratios {num den : Fin 8 → ℤ}
    (h : ∀ j : Fin 8, den j ≠ 0 ∧ 16 * (num j) ^ 2 < (den j) ^ 2) :
    0 ≤ ineqComb num den := by
  set P : ℤ := ∏ j : Fin 8, (den j) ^ 2
  have hterm : ∀ j : Fin 8,
      16 * ((num j) ^ 2 * ∏ l ∈ Finset.univ.erase j, (den l) ^ 2) ≤ P := by
    intro j
    have hP_split : P = (den j) ^ 2 * ∏ l ∈ Finset.univ.erase j, (den l) ^ 2 :=
      (Finset.mul_prod_erase Finset.univ (fun l ↦ (den l) ^ 2) (Finset.mem_univ j)).symm
    have hprod_nn : 0 ≤ ∏ l ∈ Finset.univ.erase j, (den l) ^ 2 :=
      Finset.prod_nonneg fun l _ ↦ sq_nonneg _
    have hlt := (h j).2
    rw [hP_split]
    nlinarith only [hlt, hprod_nn]
  have hsum_le : 16 * (∑ j : Fin 8, (num j) ^ 2 * ∏ l ∈ Finset.univ.erase j, (den l) ^ 2) ≤
      8 * P := by
    rw [Finset.mul_sum]
    have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hle
  have hP_pos : 1 ≤ P := Finset.prod_induction (fun l : Fin 8 ↦ (den l) ^ 2)
    (fun x : ℤ ↦ 1 ≤ x) (fun _ _ ha hb ↦ by nlinarith only [ha, hb]) le_rfl (fun j _ ↦ by
      have hne := (h j).1
      nlinarith [sq_pos_of_ne_zero hne])
  unfold ineqComb
  change 0 ≤ P - 1 - ∑ j : Fin 8, (num j) ^ 2 * ∏ l ∈ Finset.univ.erase j, (den l) ^ 2
  linarith only [hsum_le, hP_pos]

/-- Backward bound: `0 ≤ ineqComb num den` forces `den j ≠ 0` and
`(num j) ^ 2 < (den j) ^ 2`. -/
theorem ratios_of_ineqComb_nonneg {num den : Fin 8 → ℤ} (h : 0 ≤ ineqComb num den) :
    ∀ j : Fin 8, den j ≠ 0 ∧ (num j) ^ 2 < (den j) ^ 2 := by
  set P : ℤ := ∏ l : Fin 8, (den l) ^ 2
  have hsum_nn : 0 ≤ ∑ l : Fin 8, (num l) ^ 2 * ∏ k ∈ Finset.univ.erase l, (den k) ^ 2 :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (sq_nonneg _)
      (Finset.prod_nonneg fun k _ ↦ sq_nonneg _)
  have hP_pos : 0 < P := by
    unfold ineqComb at h
    change 0 ≤ P - 1 - ∑ l : Fin 8, (num l) ^ 2 * ∏ k ∈ Finset.univ.erase l, (den k) ^ 2 at h
    linarith only [h, hsum_nn]
  intro j
  have hP_split : P = (den j) ^ 2 * ∏ l ∈ Finset.univ.erase j, (den l) ^ 2 :=
    (Finset.mul_prod_erase Finset.univ (fun l ↦ (den l) ^ 2) (Finset.mem_univ j)).symm
  have hprod_pos : 0 < ∏ l ∈ Finset.univ.erase j, (den l) ^ 2 := by
    have hnn : 0 ≤ ∏ l ∈ Finset.univ.erase j, (den l) ^ 2 :=
      Finset.prod_nonneg fun l _ ↦ sq_nonneg _
    by_contra hle
    have h0 : ∏ l ∈ Finset.univ.erase j, (den l) ^ 2 = 0 := by omega
    rw [h0, mul_zero] at hP_split
    omega
  have hden_ne : den j ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0), zero_mul] at hP_split
    omega
  have hsingle : (num j) ^ 2 * ∏ l ∈ Finset.univ.erase j, (den l) ^ 2 ≤
      ∑ l : Fin 8, (num l) ^ 2 * ∏ k ∈ Finset.univ.erase l, (den k) ^ 2 :=
    Finset.single_le_sum (f := fun l ↦ (num l) ^ 2 * ∏ k ∈ Finset.univ.erase l, (den k) ^ 2)
      (fun l _ ↦ mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun k _ ↦ sq_nonneg _))
      (Finset.mem_univ j)
  have hlt_P : (num j) ^ 2 * ∏ l ∈ Finset.univ.erase j, (den l) ^ 2 <
      (den j) ^ 2 * ∏ l ∈ Finset.univ.erase j, (den l) ^ 2 := by
    rw [← hP_split]
    unfold ineqComb at h
    change 0 ≤ P - 1 - ∑ l : Fin 8, (num l) ^ 2 * ∏ k ∈ Finset.univ.erase l, (den k) ^ 2 at h
    linarith only [h, hsingle]
  exact ⟨hden_ne, lt_of_mul_lt_mul_right hlt_P (le_of_lt hprod_pos)⟩

/-! ### 3. Congruence Bridges for `targetS`, `targetT`, and Radix Masking -/

/-- Every odd power of `2` satisfies `2 ^ (2 * k + 1) ≡ 2 [MOD 6]`. -/
theorem exists_six_mul_add_two_eq_two_pow (k : ℕ) :
    ∃ U₀ : ℕ, 6 * U₀ + 2 = 2 ^ (2 * k + 1) := by
  induction k with
  | zero => exact ⟨0, by norm_num⟩
  | succ k ih =>
    rcases ih with ⟨U₀, hU₀⟩
    refine ⟨4 * U₀ + 1, ?_⟩
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add, ← hU₀]
    ring

/-- If `U ≥ 4` is coprime to `3`, divides `2 * A`, and divides `targetT hA N`, then
`U = 2 ^ s`. -/
theorem exists_two_pow_of_dvd_targetT {A N U_nat : ℕ} (hA : 1 < A) (hU4 : 4 ≤ U_nat)
    (hcop3 : U_nat.Coprime 3) (hU_dvd_2A : U_nat ∣ 2 * A) (hNeven : Even N)
    (hU_dvd_T : (U_nat : ℤ) ∣ (targetT hA N : ℤ)) :
    ∃ s : ℕ, 2 ≤ s ∧ U_nat = 2 ^ s := by
  rcases hNeven with ⟨m, rfl⟩
  have hN_eq : m + m = 2 * m := by ring
  rw [hN_eq] at hU_dvd_T
  have hmod := targetT_modEq hA m
  have hmod_U : (targetT hA (2 * m) : ℤ) ≡ (3 * 2 ^ (2 * m) : ℤ) [ZMOD (U_nat : ℤ)] :=
    hmod.of_dvd (by exact_mod_cast hU_dvd_2A)
  have hdvd_3pow : (U_nat : ℤ) ∣ (3 * 2 ^ (2 * m) : ℤ) := by
    have h0 : (targetT hA (2 * m) : ℤ) ≡ 0 [ZMOD (U_nat : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr hU_dvd_T
    exact Int.modEq_zero_iff_dvd.mp (hmod_U.symm.trans h0)
  have hdvd_nat : U_nat ∣ 3 * 2 ^ (2 * m) := Int.ofNat_dvd.mp (by exact_mod_cast hdvd_3pow)
  have hdvd_2pow : U_nat ∣ 2 ^ (2 * m) := hcop3.dvd_of_dvd_mul_left hdvd_nat
  obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_2pow
  have hs2 : 2 ≤ s := by
    by_contra hlt
    have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl <;> simp at hs <;> omega
  exact ⟨s, hs2, hs⟩

/-- Exact bridge between `targetS hA (4 * N₀) ≡ 2 ^ L [ZMOD 2 ^ (L + 1)]` and
`bitWeight N₀ = L`. -/
theorem targetS_modEq_iff_bitWeight {A N₀ L : ℕ} (hA : 1 < A)
    (hdvd_2A : 2 ^ (L + 1) ∣ 2 * A) :
    ((targetS hA (4 * N₀) : ℤ) ≡ (2 ^ L : ℤ) [ZMOD (2 ^ (L + 1) : ℤ)]) ↔
      bitWeight N₀ = L := by
  have hmod := targetS_modEq hA (2 * N₀)
  have h4 : 2 * (2 * N₀) = 4 * N₀ := by ring
  rw [h4] at hmod
  have hmod_L : (targetS hA (4 * N₀) : ℤ) ≡
      (Nat.centralBinom (4 * N₀ + 2) : ℤ) - (Nat.centralBinom (4 * N₀) : ℤ)
      [ZMOD (2 ^ (L + 1) : ℤ)] :=
    hmod.of_dvd (by exact_mod_cast hdvd_2A)
  have hbw4 : bitWeight (4 * N₀) = bitWeight N₀ := bitWeight_four_mul N₀
  have hbw42 : bitWeight (4 * N₀ + 2) = bitWeight N₀ + 1 := bitWeight_four_mul_add_two N₀
  constructor
  · intro hS_mod
    have hdiff : (Nat.centralBinom (4 * N₀ + 2) : ℤ) - (Nat.centralBinom (4 * N₀) : ℤ) ≡
        (2 ^ L : ℤ) [ZMOD (2 ^ (L + 1) : ℤ)] := hmod_L.symm.trans hS_mod
    by_cases hgt : L < bitWeight N₀
    · have h1 : 2 ^ (L + 1) ∣ Nat.centralBinom (4 * N₀) :=
        (two_pow_dvd_centralBinom_iff (L + 1) (4 * N₀)).mpr (by omega)
      have h2 : 2 ^ (L + 1) ∣ Nat.centralBinom (4 * N₀ + 2) :=
        (two_pow_dvd_centralBinom_iff (L + 1) (4 * N₀ + 2)).mpr (by omega)
      have h0 : (Nat.centralBinom (4 * N₀ + 2) : ℤ) - (Nat.centralBinom (4 * N₀) : ℤ) ≡
          0 [ZMOD (2 ^ (L + 1) : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr (dvd_sub (by exact_mod_cast h2) (by exact_mod_cast h1))
      have hcon := Int.modEq_zero_iff_dvd.mp (hdiff.symm.trans h0)
      have hnat : 2 ^ (L + 1) ∣ 2 ^ L := Int.ofNat_dvd.mp (by exact_mod_cast hcon)
      have hle := Nat.le_of_dvd (pow_pos (by decide) L) hnat
      have hlt : 2 ^ L < 2 ^ (L + 1) := by
        rw [pow_succ]; have := pow_pos (by decide : 0 < 2) L; omega
      omega
    · by_cases hlt : bitWeight N₀ < L
      · set k : ℕ := bitWeight N₀
        have hk_le : k + 1 ≤ L := by omega
        have hdvd_k1 : (2 ^ (k + 1) : ℤ) ∣ (2 ^ L : ℤ) :=
          by exact_mod_cast Nat.pow_dvd_pow 2 hk_le
        have hdvd_k1_L1 : (2 ^ (k + 1) : ℤ) ∣ (2 ^ (L + 1) : ℤ) :=
          by exact_mod_cast Nat.pow_dvd_pow 2 (by omega : k + 1 ≤ L + 1)
        have hdiff_k1 : (Nat.centralBinom (4 * N₀ + 2) : ℤ) - (Nat.centralBinom (4 * N₀) : ℤ) ≡
            0 [ZMOD (2 ^ (k + 1) : ℤ)] :=
          (hdiff.of_dvd hdvd_k1_L1).trans (Int.modEq_zero_iff_dvd.mpr hdvd_k1)
        have h2_dvd : 2 ^ (k + 1) ∣ Nat.centralBinom (4 * N₀ + 2) :=
          (two_pow_dvd_centralBinom_iff (k + 1) (4 * N₀ + 2)).mpr (by omega)
        have h1_dvd_z : (2 ^ (k + 1) : ℤ) ∣ (Nat.centralBinom (4 * N₀) : ℤ) := by
          have hd := Int.modEq_zero_iff_dvd.mp hdiff_k1
          have h2z : (2 ^ (k + 1) : ℤ) ∣ (Nat.centralBinom (4 * N₀ + 2) : ℤ) := by
            exact_mod_cast h2_dvd
          have := dvd_sub h2z hd
          simpa using this
        have h1_dvd : 2 ^ (k + 1) ∣ Nat.centralBinom (4 * N₀) :=
          Int.ofNat_dvd.mp (by exact_mod_cast h1_dvd_z)
        have hge := (two_pow_dvd_centralBinom_iff (k + 1) (4 * N₀)).mp h1_dvd
        omega
      · omega
  · intro hbw
    have h2_dvd : 2 ^ (L + 1) ∣ Nat.centralBinom (4 * N₀ + 2) :=
      (two_pow_dvd_centralBinom_iff (L + 1) (4 * N₀ + 2)).mpr (by omega)
    have h1_mod : Nat.centralBinom (4 * N₀) ≡ 2 ^ L [MOD 2 ^ (L + 1)] :=
      (centralBinom_modEq_two_pow_iff L (4 * N₀)).mpr (by omega)
    have h2_mod_z : (Nat.centralBinom (4 * N₀ + 2) : ℤ) ≡ 0 [ZMOD (2 ^ (L + 1) : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast h2_dvd)
    have h1_mod_z : (Nat.centralBinom (4 * N₀) : ℤ) ≡ (2 ^ L : ℤ) [ZMOD (2 ^ (L + 1) : ℤ)] := by
      exact_mod_cast Int.natCast_modEq_iff.mpr h1_mod
    have hneg : (0 : ℤ) - (2 ^ L : ℤ) ≡ (2 ^ L : ℤ) [ZMOD (2 ^ (L + 1) : ℤ)] := by
      refine Int.modEq_iff_dvd.mpr ⟨1, ?_⟩
      rw [pow_succ]; ring
    exact hmod_L.trans ((h2_mod_z.sub h1_mod_z).trans hneg)

/-- Upper bound for a strictly increasing sparse base-`B` digit sum. -/
theorem sparseSum_lt_pow {m B E : ℕ} (hB : 2 ≤ B) (e : Fin m → ℕ) (he : StrictMono e)
    (hE : ∀ i : Fin m, e i < E) {x : Fin m → ℕ} (hx : ∀ i : Fin m, x i < B) :
    ∑ i : Fin m, x i * B ^ e i < B ^ E := by
  induction m generalizing E with
  | zero => exact Nat.pow_pos (by omega)
  | succ k ih =>
    set last : Fin (k + 1) := Fin.last k
    rw [Fin.sum_univ_castSucc]
    have hpref : ∑ i : Fin k, x i.castSucc * B ^ e i.castSucc < B ^ e last :=
      ih (fun i ↦ e i.castSucc) (fun _ _ hab ↦ he (Fin.castSucc_lt_castSucc_iff.mpr hab))
        (fun i ↦ he (Fin.castSucc_lt_last i)) (fun i ↦ hx i.castSucc)
    have hlast_le : x last + 1 ≤ B := hx last
    have hstep : B ^ e last * B ≤ B ^ E := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) (hE last)
    have hmul : x last * B ^ e last + B ^ e last ≤ B ^ E := by
      calc x last * B ^ e last + B ^ e last = (x last + 1) * B ^ e last := by ring
        _ ≤ B * B ^ e last := Nat.mul_le_mul_right _ hlast_le
        _ = B ^ e last * B := mul_comm _ _
        _ ≤ B ^ E := hstep
    change ∑ i : Fin k, x i.castSucc * B ^ e i.castSucc + x last * B ^ e last < B ^ E
    omega

/-- Evaluation identity for `MvPolynomial.aeval` polynomial substitution. -/
theorem eval_bind₁_eq {σ τ : Type*} (f : σ → MvPolynomial τ ℤ)
    (p : MvPolynomial σ ℤ) (v : τ → ℤ) :
    MvPolynomial.eval v (MvPolynomial.aeval f p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval v (f i)) p := by
  change MvPolynomial.aeval v (MvPolynomial.aeval f p) = _
  rw [MvPolynomial.comp_aeval_apply]
  rfl

end PaperLib.SunTenPell
