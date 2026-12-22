module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSignHoriz
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeZetaEm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Verified Pure-`Nat` Order-4 Euler–Maclaurin Sign Checker

This module defines the pure-`Nat` boolean checker `checkEM4` for the order-4 Euler–Maclaurin
sign certification of `hardyZ (tNum / 1024)` on `t ∈ [13, 400]` and proves its (Lean with standard
axioms)
soundness theorem `checkEM4_sound` via `hardyZ_pos_of_em4` and `hardyZ_neg_of_em4`.
-/

@[expose] public section

open Complex Real

namespace ExplicitPrimeAbundancy

/-! ### 1. Pure-`Nat` Euler–Maclaurin sign checker -/

/-- Boundary-correction and margin check helper for `checkEM4`. -/
def checkEM4Body (tNum N : ℕ) (wantPos : Bool) (thL rp0 rn0 lkN iskN : ℕ) : Bool :=
  let angN := (tNum * lkN) / 1024
  let trigN := cosSinDiffNat thL angN
  let cs := trigN.1
  let ca := trigN.2.1
  let ss := trigN.2.2.1
  let sa := trigN.2.2.2
  let v1 := (iskN * ca) / 2
  let den2 := 262144 + tNum * tNum
  let v2c := (N * iskN * 524288 * ca) / den2
  let v2s := (N * iskN * 1024 * tNum * sa) / den2
  let v3c := (iskN * ca) / (24 * N)
  let v3s := (iskN * tNum * sa) / (12288 * N)
  let c4Num := 9 * tNum * tNum - 3932160
  let v4c := (iskN * c4Num * ca) / (720 * 2097152 * N * N * N)
  let s4Num := tNum * tNum * tNum - 6029312 * tNum
  let v4s := (iskN * s4Num * sa) / (720 * 1073741824 * N * N * N)
  let rp := rp0 + (if cs then v1 else 0) + (if cs then 0 else v2c) + (if ss then v2s else 0) +
    (if cs then v3c else 0) + (if ss then 0 else v3s) + (if cs then v4c else 0) +
    (if ss then 0 else v4s)
  let rn := rn0 + (if cs then 0 else v1) + (if cs then v2c else 0) + (if ss then 0 else v2s) +
    (if cs then 0 else v3c) + (if ss then v3s else 0) + (if cs then 0 else v4c) +
    (if ss then v4s else 0)
  let sqrtNLo := isqrtBits 12 (10000 * N)
  let numE := tNum * tNum + 5505024
  let errEm4S :=
    (signS * 100 * numE * numE) / (2520 * (1048576 ^ 2) * (N ^ 3) * sqrtNLo) + 1
  let roundS := 1000 * N + 20000 + errEm4S / 1000
  if wantPos then decide (rn < rp) && decide (errEm4S + roundS < (rp - rn) / signS)
  else decide (rp < rn) && decide (errEm4S + roundS < (rn - rp) / signS)

/-- Pure-`Nat` order-4 Euler–Maclaurin sign checker for `hardyZ (tNum / 1024)`. -/
def checkEM4 (tNum N : ℕ) (wantPos : Bool) : Bool :=
  if !(13 * 1024 ≤ tNum && tNum ≤ 400 * 1024 && 2 ≤ N && N ≤ 128) then false
  else
    let thL := thetaShiftNat tNum
    let r0 := treeFold2 (N - 1) (fun _ _ lk isk ↦
      let angK := (tNum * lk) / 1024
      let diff := if angK ≤ thL then thL - angK else angK - thL
      let (cs, ca) := cosOnlyNat diff
      let v := isk * ca
      if cs then (v, 0) else (0, v)) masterTree
    let lk := treeLookup N masterTree
    checkEM4Body tNum N wantPos thL r0.1 r0.2 lk.2.2.1 lk.2.2.2


/-! ### 2. Soundness of `checkEM4` -/

/-- Exact real-part expansion of `exp(I * thetaMain t) * em4MainSum (1/2 + t * I) N`. -/
theorem em4_re_eq (t : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
    let φ : ℝ := thetaMain t - t * Real.log (N : ℝ)
    let c : ℝ := Real.cos φ
    let sn : ℝ := Real.sin φ
    let nInv : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ))
    (Complex.exp (I * (thetaMain t : ℂ)) * em4MainSum s N).re =
      (∑ n ∈ Finset.range (N - 1),
        ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * Real.cos (thetaMain t - t * Real.log ((n : ℝ) + 1))) +
      (1 / 2) * nInv * c +
      ((N : ℝ) * nInv / (1 / 4 + t ^ 2)) * (-(1 / 2) * c + t * sn) +
      (nInv / (12 * (N : ℝ))) * ((1 / 2) * c - t * sn) +
      (nInv / (720 * (N : ℝ) ^ 3)) *
        (((9 / 2) * t ^ 2 - 15 / 8) * c - (t ^ 3 - (23 / 4) * t) * sn) := by
  intro s φ c sn nInv
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNc_ne : ((N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_pos.ne'
  rw [em4MainSum_eq]
  set E : ℂ := Complex.exp (I * (thetaMain t : ℂ))
  have hdist : E * ((∑ n ∈ Finset.range (N - 1), (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)) +
      ((1 / 2 : ℝ) : ℂ) * ((N : ℝ) : ℂ) ^ (-s) +
      ((N : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
      (s / 12) * ((N : ℝ) : ℂ) ^ (-s - 1) -
      (s * (s + 1) * (s + 2) / 720) * ((N : ℝ) : ℂ) ^ (-s - 3)) =
    (∑ n ∈ Finset.range (N - 1), E * (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)) +
      ((1 / 2 : ℝ) : ℂ) * (E * ((N : ℝ) : ℂ) ^ (-s)) +
      (((N : ℝ) : ℂ) / (s - 1)) * (E * ((N : ℝ) : ℂ) ^ (-s)) +
      (s / (12 * ((N : ℝ) : ℂ))) * (E * ((N : ℝ) : ℂ) ^ (-s)) -
      (s * (s + 1) * (s + 2) / (720 * ((N : ℝ) : ℂ) ^ 3)) * (E * ((N : ℝ) : ℂ) ^ (-s)) := by
    have h1s : ((N : ℝ) : ℂ) ^ (1 - s) = ((N : ℝ) : ℂ) * ((N : ℝ) : ℂ) ^ (-s) := by
      rw [show (1 : ℂ) - s = 1 + (-s) by ring, Complex.cpow_add _ _ hNc_ne, Complex.cpow_one]
    have hm1 : ((N : ℝ) : ℂ) ^ (-s - 1) = ((N : ℝ) : ℂ)⁻¹ * ((N : ℝ) : ℂ) ^ (-s) := by
      rw [show -s - 1 = (-1 : ℂ) + (-s) by ring, Complex.cpow_add _ _ hNc_ne,
        Complex.cpow_neg_one]
    have hm3 : ((N : ℝ) : ℂ) ^ (-s - 3) = (((N : ℝ) : ℂ) ^ 3)⁻¹ * ((N : ℝ) : ℂ) ^ (-s) := by
      rw [show -s - 3 = (-3 : ℂ) + (-s) by ring, Complex.cpow_add _ _ hNc_ne,
        Complex.cpow_neg, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    rw [h1s, hm1, hm3, mul_sub, mul_add, mul_add, mul_add, mul_add, Finset.mul_sum]
    field_simp [hNc_ne]
  rw [hdist]
  simp only [Complex.sub_re, Complex.add_re, Complex.re_sum]
  have hsum_re : ∑ n ∈ Finset.range (N - 1), (E * (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)).re =
      ∑ n ∈ Finset.range (N - 1),
        ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * Real.cos (thetaMain t - t * Real.log ((n : ℝ) + 1)) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have h := (exp_mul_cpow_re_im (thetaMain t) (1 / 2) t (by positivity : 0 < (n : ℝ) + 1)).1
    simpa [E, s] using h
  have hN_reim := exp_mul_cpow_re_im (thetaMain t) (1 / 2) t hN_pos
  have hN_re : (E * ((N : ℝ) : ℂ) ^ (-s)).re = nInv * c := by
    simpa [E, s, nInv, c, φ] using hN_reim.1
  have hN_im : (E * ((N : ℝ) : ℂ) ^ (-s)).im = nInv * sn := by
    simpa [E, s, nInv, sn, φ] using hN_reim.2
  have h1_re : (((1 / 2 : ℝ) : ℂ) * (E * ((N : ℝ) : ℂ) ^ (-s))).re = (1 / 2) * nInv * c := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hN_re]; ring
  have h2_re : ((((N : ℝ) : ℂ) / (s - 1)) * (E * ((N : ℝ) : ℂ) ^ (-s))).re =
      ((N : ℝ) * nInv / (1 / 4 + t ^ 2)) * (-(1 / 2) * c + t * sn) := by
    have hd_pos : (0 : ℝ) < 1 / 4 + t ^ 2 := by positivity
    have hinv : (s - 1)⁻¹ = (((-(1 / 2) / (1 / 4 + t ^ 2) : ℝ) : ℂ) +
        ((-(t / (1 / 4 + t ^ 2)) : ℝ) : ℂ) * I) := by
      apply inv_eq_of_mul_eq_one_right
      apply Complex.ext
      · simp only [s, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
          Complex.one_re, Complex.one_im]
        field_simp [hd_pos.ne']; ring
      · simp only [s, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
          Complex.one_re, Complex.one_im]
        field_simp [hd_pos.ne']; ring
    rw [div_eq_mul_inv, hinv, Complex.mul_re, Complex.mul_re, Complex.mul_im, hN_re, hN_im]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    field_simp [hd_pos.ne']; ring
  have h3_re : ((s / (12 * ((N : ℝ) : ℂ))) * (E * ((N : ℝ) : ℂ) ^ (-s))).re =
      (nInv / (12 * (N : ℝ))) * ((1 / 2) * c - t * sn) := by
    have hN12 : (12 : ℂ) * ((N : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hN_pos.ne')
    have hcoeff : s / (12 * ((N : ℝ) : ℂ)) =
        (((1 / (24 * (N : ℝ)) : ℝ) : ℂ) + ((t / (12 * (N : ℝ)) : ℝ) : ℂ) * I) := by
      rw [div_eq_iff hN12]
      apply Complex.ext
      · simp only [s, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.div_ofNat_re, Complex.one_re, Complex.re_ofNat, Complex.im_ofNat]
        field_simp [hN_pos.ne']; ring
      · simp only [s, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.div_ofNat_im, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
        field_simp [hN_pos.ne']; ring
    rw [hcoeff, Complex.mul_re, hN_re, hN_im]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    field_simp [hN_pos.ne']; ring
  have h4_re : -((s * (s + 1) * (s + 2) / (720 * ((N : ℝ) : ℂ) ^ 3)) *
      (E * ((N : ℝ) : ℂ) ^ (-s))).re =
      (nInv / (720 * (N : ℝ) ^ 3)) *
        (((9 / 2) * t ^ 2 - 15 / 8) * c - (t ^ 3 - (23 / 4) * t) * sn) := by
    have hN3 : (720 : ℝ) * (N : ℝ) ^ 3 ≠ 0 := by positivity
    have hN3c : (720 : ℂ) * ((N : ℝ) : ℂ) ^ 3 = (((720 * (N : ℝ) ^ 3 : ℝ) : ℂ)) := by
      push_cast; rfl
    have hcoeff : s * (s + 1) * (s + 2) / (720 * ((N : ℝ) : ℂ) ^ 3) =
        ((((15 / 8 - (9 / 2) * t ^ 2) / (720 * (N : ℝ) ^ 3) : ℝ) : ℂ) +
          ((((23 / 4) * t - t ^ 3) / (720 * (N : ℝ) ^ 3) : ℝ) : ℂ) * I) := by
      rw [hN3c, div_eq_iff (Complex.ofReal_ne_zero.mpr hN3)]
      apply Complex.ext
      · simp only [s, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
          Complex.re_ofNat, Complex.im_ofNat]
        field_simp [hN3]; ring
      · simp only [s, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
          Complex.re_ofNat, Complex.im_ofNat]
        field_simp [hN3]; ring
    rw [hcoeff, Complex.mul_re, hN_re, hN_im]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    field_simp [hN3]; ring
  rw [hsum_re, h1_re, h2_re, h3_re]
  linarith [h4_re]


/-- Signed scaled-division approximation helper: if `0 < den`,
`a / (den * S) ∈ [C - eC / S, C]`, and `|signedVal cs b / S - y| ≤ eTrig / S` with `|y| ≤ 1`,
then `signedVal cs ((a * b) / den) / S^2` approximates `C * y` within
`(C * eTrig + eC + 1) / S`. -/
private lemma em4_scaled_term_err {a b den : ℕ} {cs : Bool} {C y eC eTrig : ℝ}
    (hden : 0 < den) (hC0 : 0 ≤ C) (heC0 : 0 ≤ eC) (_heT0 : 0 ≤ eTrig)
    (ha_hi : (a : ℝ) / ((den : ℝ) * (signS : ℝ)) ≤ C)
    (ha_lo : C - eC / (signS : ℝ) ≤ (a : ℝ) / ((den : ℝ) * (signS : ℝ)))
    (hb_err : |signedVal cs b / (signS : ℝ) - y| ≤ eTrig / (signS : ℝ)) (hy1 : |y| ≤ 1) :
    |signedVal cs ((a * b) / den) / (signS : ℝ) ^ 2 - C * y| ≤
      (C * eTrig + eC + 1) / (signS : ℝ) := by
  have hS : (0 : ℝ) < (signS : ℝ) := by norm_num [signS_def]
  have hS2 : (0 : ℝ) < (signS : ℝ) ^ 2 := sq_pos_of_pos hS
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  set aHat : ℝ := (a : ℝ) / ((den : ℝ) * (signS : ℝ))
  have haHat_nn : 0 ≤ aHat := by positivity
  have hle := natDiv_real_le (a * b) den
  have hgt := natDiv_real_gt (a * b) hden
  have hdiv : |signedVal cs ((a * b) / den) / (signS : ℝ) ^ 2 -
      aHat * (signedVal cs b / (signS : ℝ))| ≤ 1 / (signS : ℝ) ^ 2 := by
    have hhi : (((a * b) / den : ℕ) : ℝ) / (signS : ℝ) ^ 2 ≤ aHat * ((b : ℝ) / (signS : ℝ)) := by
      have h1 := div_le_div_of_nonneg_right hle hS2.le
      have h2 : ((a * b : ℕ) : ℝ) / (den : ℝ) / (signS : ℝ) ^ 2 =
          aHat * ((b : ℝ) / (signS : ℝ)) := by simp only [aHat, Nat.cast_mul]; ring
      linarith
    have hlo : aHat * ((b : ℝ) / (signS : ℝ)) - 1 / (signS : ℝ) ^ 2 ≤
        (((a * b) / den : ℕ) : ℝ) / (signS : ℝ) ^ 2 := by
      have h1 := div_le_div_of_nonneg_right hgt.le hS2.le
      have h2 : (((a * b : ℕ) : ℝ) / (den : ℝ) - 1) / (signS : ℝ) ^ 2 =
          aHat * ((b : ℝ) / (signS : ℝ)) - 1 / (signS : ℝ) ^ 2 := by
        simp only [aHat, Nat.cast_mul]; ring
      linarith
    cases cs <;> simp only [signedVal_true, signedVal_false, neg_div, abs_le] <;>
      constructor <;> linarith
  have hprod : |aHat * (signedVal cs b / (signS : ℝ)) - C * y| ≤
      (C * eTrig + eC) / (signS : ℝ) := by
    have hsplit : aHat * (signedVal cs b / (signS : ℝ)) - C * y =
        aHat * (signedVal cs b / (signS : ℝ) - y) + (aHat - C) * y := by ring
    rw [hsplit]
    have htri := abs_add_le (aHat * (signedVal cs b / (signS : ℝ) - y)) ((aHat - C) * y)
    rw [abs_mul, abs_mul, abs_of_nonneg haHat_nn] at htri
    have h1 : aHat * |signedVal cs b / (signS : ℝ) - y| ≤ C * (eTrig / (signS : ℝ)) :=
      mul_le_mul ha_hi hb_err (abs_nonneg _) hC0
    have h2 : |aHat - C| * |y| ≤ eC / (signS : ℝ) := by
      have hae : |aHat - C| ≤ eC / (signS : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |aHat - C| * |y| ≤ (eC / (signS : ℝ)) * 1 :=
            mul_le_mul hae hy1 (abs_nonneg _) (by positivity)
        _ = eC / (signS : ℝ) := mul_one _
    have hsum : C * (eTrig / (signS : ℝ)) + eC / (signS : ℝ) = (C * eTrig + eC) / (signS : ℝ) := by
      ring
    linarith
  have hS2_le : (1 : ℝ) / (signS : ℝ) ^ 2 ≤ 1 / (signS : ℝ) := by norm_num [signS_def]
  have hsum : (C * eTrig + eC) / (signS : ℝ) + 1 / (signS : ℝ) =
      (C * eTrig + eC + 1) / (signS : ℝ) := by ring
  have hd := abs_le.mp hdiv; have hp := abs_le.mp hprod
  rw [abs_le]; constructor <;> linarith

private lemma em4_bdy_setup {tNum N iskN : ℕ} {t nInv : ℝ}
    (ht_eq : t = (tNum : ℝ) / 1024) (hn_eq : nInv = (N : ℝ) ^ (-(1 / 2 : ℝ)))
    (ht_loN : 13 * 1024 ≤ tNum) (ht_hiN : tNum ≤ 400 * 1024) (hN_lo : 2 ≤ N)
    (hiskN : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) - (iskN : ℝ) / (signS : ℝ) ∧
      (N : ℝ) ^ (-(1 / 2 : ℝ)) - (iskN : ℝ) / (signS : ℝ) ≤ 1 / (signS : ℝ)) :
    (0 : ℝ) < (signS : ℝ) ∧ (13 : ℝ) ≤ t ∧ t ≤ 400 ∧ (2 : ℝ) ≤ (N : ℝ) ∧
      (0 : ℝ) < (N : ℝ) ∧ 0 < nInv ∧ nInv ≤ 1 ∧
      (iskN : ℝ) / (signS : ℝ) ≤ nInv ∧
      nInv - 1 / (signS : ℝ) ≤ (iskN : ℝ) / (signS : ℝ) := by
  subst ht_eq hn_eq
  have hS : (0 : ℝ) < (signS : ℝ) := by norm_num [signS_def]
  have ht_lo : (13 : ℝ) ≤ (tNum : ℝ) / 1024 := by
    have : ((13 * 1024 : ℕ) : ℝ) ≤ (tNum : ℝ) := by exact_mod_cast ht_loN
    push_cast at this; linarith
  have ht_hi : (tNum : ℝ) / 1024 ≤ 400 := by
    have : (tNum : ℝ) ≤ ((400 * 1024 : ℕ) : ℝ) := by exact_mod_cast ht_hiN
    push_cast at this; linarith
  have hNR_lo : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_lo
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hnInv_pos : 0 < (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hN_pos _
  have hnInv_le1 : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hisk1 : (iskN : ℝ) / (signS : ℝ) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith [hiskN.1]
  have hisk2 : (N : ℝ) ^ (-(1 / 2 : ℝ)) - 1 / (signS : ℝ) ≤ (iskN : ℝ) / (signS : ℝ) := by
    linarith [hiskN.2]
  exact ⟨hS, ht_lo, ht_hi, hNR_lo, hN_pos, hnInv_pos, hnInv_le1, hisk1, hisk2⟩

private lemma em4_bdy12_err {tNum N iskN ca sa : ℕ} {cs ss : Bool} {φ : ℝ}
    (ht_loN : 13 * 1024 ≤ tNum) (ht_hiN : tNum ≤ 400 * 1024)
    (hN_lo : 2 ≤ N) (hN_hi : N ≤ 128)
    (hiskN : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) - (iskN : ℝ) / (signS : ℝ) ∧
      (N : ℝ) ^ (-(1 / 2 : ℝ)) - (iskN : ℝ) / (signS : ℝ) ≤ 1 / (signS : ℝ))
    (htrigN : |signedVal cs ca / (signS : ℝ) - Real.cos φ| ≤ 66 / (signS : ℝ) ∧
      |signedVal ss sa / (signS : ℝ) - Real.sin φ| ≤ 66 / (signS : ℝ)) :
    let t : ℝ := (tNum : ℝ) / 1024
    let nInv : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ))
    let den2 := 262144 + tNum * tNum
    |signedVal cs (iskN * ca / 2) / (signS : ℝ) ^ 2 - (1 / 2) * nInv * Real.cos φ| ≤
        68 / (signS : ℝ) ∧
    |signedVal cs (N * iskN * 524288 * ca / den2) / (signS : ℝ) ^ 2 -
        ((N : ℝ) * nInv / (1 / 4 + t ^ 2)) * (1 / 2) * Real.cos φ| ≤ 68 / (signS : ℝ) ∧
    |signedVal ss (N * iskN * 1024 * tNum * sa / den2) / (signS : ℝ) ^ 2 -
        ((N : ℝ) * nInv / (1 / 4 + t ^ 2)) * t * Real.sin φ| ≤ 77 / (signS : ℝ) := by
  intro t nInv den2
  obtain ⟨hS, ht_lo, ht_hi, hNR_lo, hN_pos, hnInv_pos, hnInv_le1, hisk1, hisk2⟩ :=
    em4_bdy_setup (t := t) (nInv := nInv) rfl rfl ht_loN ht_hiN hN_lo hiskN
  have hNR_hi : (N : ℝ) ≤ 128 := by exact_mod_cast hN_hi
  have hsqrtN_le : Real.sqrt (N : ℝ) ≤ 12 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hN_nInv : (N : ℝ) * nInv = Real.sqrt (N : ℝ) := by
    have h1 : nInv = (Real.sqrt (N : ℝ))⁻¹ := by
      rw [show nInv = (N : ℝ) ^ (-(1 / 2 : ℝ)) from rfl, Real.rpow_neg hN_pos.le,
        ← Real.sqrt_eq_rpow]
    rw [h1, ← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.mpr hN_pos).ne']
    exact (Real.mul_self_sqrt hN_pos.le).symm
  have hden2_eq : (den2 : ℝ) = 1048576 * (1 / 4 + t ^ 2) := by
    simp only [den2, t, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hden2_pos : 0 < den2 := by simp only [den2]; omega
  have h14_pos : (0 : ℝ) < 1 / 4 + t ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h := em4_scaled_term_err (a := iskN) (b := ca) (den := 2) (cs := cs)
      (C := (1 / 2) * nInv) (y := Real.cos φ) (eC := 1) (eTrig := 66) (by norm_num)
      (by positivity) (by norm_num) (by norm_num)
      (by rw [Nat.cast_ofNat, div_mul_eq_div_div, div_right_comm]; linarith)
      (by
        rw [Nat.cast_ofNat, div_mul_eq_div_div, div_right_comm]
        have : (0 : ℝ) < 1 / (signS : ℝ) := by positivity
        linarith)
      htrigN.1 (Real.abs_cos_le_one _)
    exact h.trans (div_le_div_of_nonneg_right (by nlinarith) hS.le)
  · have hC_le : (N : ℝ) * nInv / (1 / 4 + t ^ 2) * (1 / 2) ≤ 1 := by
      rw [hN_nInv, mul_comm, ← mul_div_assoc, div_le_one h14_pos]; nlinarith
    have hrat : ((N * iskN * 524288 : ℕ) : ℝ) / ((den2 : ℝ) * (signS : ℝ)) =
        ((N : ℝ) / (2 * (1 / 4 + t ^ 2))) * ((iskN : ℝ) / (signS : ℝ)) := by
      rw [hden2_eq]; push_cast; field_simp [h14_pos.ne', hS.ne']; ring
    have heC_le : (N : ℝ) / (2 * (1 / 4 + t ^ 2)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h3 : (N : ℝ) / (2 * (1 / 4 + t ^ 2)) * nInv =
        (N : ℝ) * nInv / (1 / 4 + t ^ 2) * (1 / 2) := by field_simp [h14_pos.ne']
    have h := em4_scaled_term_err (a := N * iskN * 524288) (b := ca) (den := den2) (cs := cs)
      (C := ((N : ℝ) * nInv / (1 / 4 + t ^ 2)) * (1 / 2)) (y := Real.cos φ) (eC := 1)
      (eTrig := 66) hden2_pos (by positivity) (by norm_num) (by norm_num)
      (by
        rw [hrat]
        have := mul_le_mul_of_nonneg_left hisk1
          (by positivity : 0 ≤ (N : ℝ) / (2 * (1 / 4 + t ^ 2)))
        linarith)
      (by
        rw [hrat]
        have h1 := mul_le_mul_of_nonneg_left hisk2
          (by positivity : 0 ≤ (N : ℝ) / (2 * (1 / 4 + t ^ 2)))
        have h2 : (N : ℝ) / (2 * (1 / 4 + t ^ 2)) * (1 / (signS : ℝ)) ≤ 1 / (signS : ℝ) :=
          by nlinarith [show (0 : ℝ) < 1 / (signS : ℝ) by positivity]
        linarith)
      htrigN.1 (Real.abs_cos_le_one _)
    exact h.trans (div_le_div_of_nonneg_right (by nlinarith) hS.le)
  · have hC_le : (N : ℝ) * nInv / (1 / 4 + t ^ 2) * t ≤ 1 := by
      rw [hN_nInv, div_mul_eq_mul_div, div_le_one h14_pos]; nlinarith
    have hrat : ((N * iskN * 1024 * tNum : ℕ) : ℝ) / ((den2 : ℝ) * (signS : ℝ)) =
        ((N : ℝ) * t / (1 / 4 + t ^ 2)) * ((iskN : ℝ) / (signS : ℝ)) := by
      rw [hden2_eq]; push_cast; simp only [t]
      field_simp [(by positivity : (0 : ℝ) < 1 / 4 + (tNum : ℝ) ^ 2 / 1048576).ne', hS.ne']; ring
    have heC_le : (N : ℝ) * t / (1 / 4 + t ^ 2) ≤ 10 := by
      rw [div_le_iff₀ h14_pos]; nlinarith
    have h3 : (N : ℝ) * t / (1 / 4 + t ^ 2) * nInv =
        (N : ℝ) * nInv / (1 / 4 + t ^ 2) * t := by ring
    have h := em4_scaled_term_err (a := N * iskN * 1024 * tNum) (b := sa) (den := den2) (cs := ss)
      (C := ((N : ℝ) * nInv / (1 / 4 + t ^ 2)) * t) (y := Real.sin φ) (eC := 10) (eTrig := 66)
      hden2_pos (by positivity) (by norm_num) (by norm_num)
      (by
        rw [hrat]
        have := mul_le_mul_of_nonneg_left hisk1 (by positivity : 0 ≤ (N : ℝ) * t / (1 / 4 + t ^ 2))
        linarith)
      (by
        rw [hrat]
        have h1 := mul_le_mul_of_nonneg_left hisk2
          (by positivity : 0 ≤ (N : ℝ) * t / (1 / 4 + t ^ 2))
        have h2 : (N : ℝ) * t / (1 / 4 + t ^ 2) * (1 / (signS : ℝ)) ≤ 10 / (signS : ℝ) := by
          have := mul_le_mul_of_nonneg_right heC_le (by positivity : (0 : ℝ) ≤ 1 / (signS : ℝ))
          linarith [show (10 : ℝ) * (1 / (signS : ℝ)) = 10 / (signS : ℝ) by ring]
        linarith)
      htrigN.2 (Real.abs_sin_le_one _)
    exact h.trans (div_le_div_of_nonneg_right (by nlinarith) hS.le)

private lemma em4_bdy3_err {tNum N iskN ca sa : ℕ} {cs ss : Bool} {φ : ℝ}
    (ht_loN : 13 * 1024 ≤ tNum) (ht_hiN : tNum ≤ 400 * 1024)
    (hN_lo : 2 ≤ N)
    (hiskN : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) - (iskN : ℝ) / (signS : ℝ) ∧
      (N : ℝ) ^ (-(1 / 2 : ℝ)) - (iskN : ℝ) / (signS : ℝ) ≤ 1 / (signS : ℝ))
    (htrigN : |signedVal cs ca / (signS : ℝ) - Real.cos φ| ≤ 66 / (signS : ℝ) ∧
      |signedVal ss sa / (signS : ℝ) - Real.sin φ| ≤ 66 / (signS : ℝ)) :
    let t : ℝ := (tNum : ℝ) / 1024
    let nInv : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ))
    |signedVal cs (iskN * ca / (24 * N)) / (signS : ℝ) ^ 2 -
        (nInv / (12 * (N : ℝ))) * (1 / 2) * Real.cos φ| ≤ 68 / (signS : ℝ) ∧
    |signedVal ss (iskN * tNum * sa / (12288 * N)) / (signS : ℝ) ^ 2 -
        (nInv / (12 * (N : ℝ))) * t * Real.sin φ| ≤ 1200 / (signS : ℝ) := by
  intro t nInv
  obtain ⟨hS, ht_lo, ht_hi, hNR_lo, hN_pos, hnInv_pos, hnInv_le1, hisk1, hisk2⟩ :=
    em4_bdy_setup (t := t) (nInv := nInv) rfl rfl ht_loN ht_hiN hN_lo hiskN
  constructor
  · have hC_le : nInv / (12 * (N : ℝ)) * (1 / 2) ≤ 1 := by
      rw [show nInv / (12 * (N : ℝ)) * (1 / 2) = nInv / (24 * (N : ℝ)) by ring,
        div_le_one (by positivity)]; linarith
    have hrat : (iskN : ℝ) / (((24 * N : ℕ) : ℝ) * (signS : ℝ)) =
        (1 / (24 * (N : ℝ))) * ((iskN : ℝ) / (signS : ℝ)) := by push_cast; ring
    have heC_le : (1 : ℝ) / (24 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h3 : (1 / (24 * (N : ℝ))) * nInv = nInv / (12 * (N : ℝ)) * (1 / 2) := by ring
    have h := em4_scaled_term_err (a := iskN) (b := ca) (den := 24 * N) (cs := cs)
      (C := (nInv / (12 * (N : ℝ))) * (1 / 2)) (y := Real.cos φ) (eC := 1) (eTrig := 66)
      (by omega) (by positivity) (by norm_num) (by norm_num)
      (by
        rw [hrat]
        have := mul_le_mul_of_nonneg_left hisk1 (by positivity : 0 ≤ 1 / (24 * (N : ℝ)))
        linarith)
      (by
        rw [hrat]
        have h1 := mul_le_mul_of_nonneg_left hisk2 (by positivity : 0 ≤ 1 / (24 * (N : ℝ)))
        have h2 : (1 / (24 * (N : ℝ))) * (1 / (signS : ℝ)) ≤ 1 / (signS : ℝ) := by
          nlinarith [show (0 : ℝ) < 1 / (signS : ℝ) by positivity]
        linarith)
      htrigN.1 (Real.abs_cos_le_one _)
    exact h.trans (div_le_div_of_nonneg_right (by nlinarith) hS.le)
  · have hC_le : nInv / (12 * (N : ℝ)) * t ≤ 17 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    have hrat : ((iskN * tNum : ℕ) : ℝ) / (((12288 * N : ℕ) : ℝ) * (signS : ℝ)) =
        (t / (12 * (N : ℝ))) * ((iskN : ℝ) / (signS : ℝ)) := by
      push_cast; simp only [t]; ring
    have heC_le : t / (12 * (N : ℝ)) ≤ 17 := by rw [div_le_iff₀ (by positivity)]; linarith
    have h3 : (t / (12 * (N : ℝ))) * nInv = nInv / (12 * (N : ℝ)) * t := by ring
    have h := em4_scaled_term_err (a := iskN * tNum) (b := sa) (den := 12288 * N) (cs := ss)
      (C := (nInv / (12 * (N : ℝ))) * t) (y := Real.sin φ) (eC := 17) (eTrig := 66)
      (by omega) (by positivity) (by norm_num) (by norm_num)
      (by
        rw [hrat]
        have := mul_le_mul_of_nonneg_left hisk1 (by positivity : 0 ≤ t / (12 * (N : ℝ)))
        linarith)
      (by
        rw [hrat]
        have h1 := mul_le_mul_of_nonneg_left hisk2 (by positivity : 0 ≤ t / (12 * (N : ℝ)))
        have h2 : (t / (12 * (N : ℝ))) * (1 / (signS : ℝ)) ≤ 17 / (signS : ℝ) := by
          have := mul_le_mul_of_nonneg_right heC_le (by positivity : (0 : ℝ) ≤ 1 / (signS : ℝ))
          linarith [show (17 : ℝ) * (1 / (signS : ℝ)) = 17 / (signS : ℝ) by ring]
        linarith)
      htrigN.2 (Real.abs_sin_le_one _)
    exact h.trans (div_le_div_of_nonneg_right (by nlinarith) hS.le)

private lemma em4_bdy4_err {tNum N iskN ca sa : ℕ} {cs ss : Bool} {φ : ℝ}
    (ht_loN : 13 * 1024 ≤ tNum) (ht_hiN : tNum ≤ 400 * 1024)
    (hN_lo : 2 ≤ N) (hN_hi : N ≤ 128)
    (hiskN : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) - (iskN : ℝ) / (signS : ℝ) ∧
      (N : ℝ) ^ (-(1 / 2 : ℝ)) - (iskN : ℝ) / (signS : ℝ) ≤ 1 / (signS : ℝ))
    (htrigN : |signedVal cs ca / (signS : ℝ) - Real.cos φ| ≤ 66 / (signS : ℝ) ∧
      |signedVal ss sa / (signS : ℝ) - Real.sin φ| ≤ 66 / (signS : ℝ)) :
    let t : ℝ := (tNum : ℝ) / 1024
    let nInv : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ))
    let sqrtNLo : ℕ := isqrtBits 12 (10000 * N)
    let numE : ℕ := tNum * tNum + 5505024
    let errEm4S : ℕ :=
      (signS * 100 * numE * numE) / (2520 * (1048576 ^ 2) * (N ^ 3) * sqrtNLo) + 1
    let c4Num : ℕ := 9 * tNum * tNum - 3932160
    let s4Num : ℕ := tNum * tNum * tNum - 6029312 * tNum
    (t ^ 2 + 21 / 4) ^ 2 / (2520 * (N : ℝ) ^ (7 / 2 : ℝ)) ≤ (errEm4S : ℝ) / (signS : ℝ) ∧
    |signedVal cs (iskN * c4Num * ca / (720 * 2097152 * N * N * N)) / (signS : ℝ) ^ 2 -
        (nInv / (720 * (N : ℝ) ^ 3)) * ((9 / 2) * t ^ 2 - 15 / 8) * Real.cos φ| +
    |signedVal ss (iskN * s4Num * sa / (720 * 1073741824 * N * N * N)) / (signS : ℝ) ^ 2 -
        (nInv / (720 * (N : ℝ) ^ 3)) * (t ^ 3 - (23 / 4) * t) * Real.sin φ| ≤
      (((errEm4S / 1000 : ℕ) : ℝ) + 3) / (signS : ℝ) := by
  intro t nInv sqrtNLo numE errEm4S c4Num s4Num
  obtain ⟨hS, ht_lo, ht_hi, hNR_lo, hN_pos, hnInv_pos, _, hisk1, hisk2⟩ :=
    em4_bdy_setup (t := t) (nInv := nInv) rfl rfl ht_loN ht_hiN hN_lo hiskN
  have hNR_hi : (N : ℝ) ≤ 128 := by exact_mod_cast hN_hi
  have hsqrtN_le : Real.sqrt (N : ℝ) ≤ 12 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  set errTrue : ℝ := (t ^ 2 + 21 / 4) ^ 2 / (2520 * (N : ℝ) ^ (7 / 2 : ℝ))
  have hN72 : (N : ℝ) ^ (7 / 2 : ℝ) = (N : ℝ) ^ 3 * Real.sqrt (N : ℝ) := by
    rw [show (7 / 2 : ℝ) = (3 : ℕ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add hN_pos,
      Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have hsqrtN_lo : (sqrtNLo : ℝ) / 100 ≤ Real.sqrt (N : ℝ) := by
    have h1 := isqrtBits_le_sqrt (d := 12) (n := 10000 * N) (by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num),
      show Real.sqrt 10000 = 100 by rw [show (10000 : ℝ) = 100 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]] at h1
    linarith
  have hsqrtNLo_pos : 0 < sqrtNLo := by
    have hspec := isqrtBits_spec 12 (10000 * N) (by omega)
    have : 1 ≤ sqrtNLo := by
      by_contra h0
      have hz : sqrtNLo = 0 := by omega
      have := hspec.2; simp only [sqrtNLo] at hz; rw [hz] at this; omega
    omega
  have herr_le : errTrue ≤ (errEm4S : ℝ) / (signS : ℝ) := by
    have hnumE_eq : (numE : ℝ) / 1048576 = t ^ 2 + 21 / 4 := by
      simp only [numE, t, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
    have hden_pos : 0 < 2520 * (1048576 ^ 2) * (N ^ 3) * sqrtNLo := by positivity
    have hgt := natDiv_real_gt (signS * 100 * numE * numE) hden_pos
    have hrat : ((signS * 100 * numE * numE : ℕ) : ℝ) /
        ((2520 * (1048576 ^ 2) * (N ^ 3) * sqrtNLo : ℕ) : ℝ) =
        (signS : ℝ) * ((t ^ 2 + 21 / 4) ^ 2 / (2520 * (N : ℝ) ^ 3 * ((sqrtNLo : ℝ) / 100))) := by
      push_cast
      have hsq : ((numE : ℝ) / 1048576) ^ 2 = (t ^ 2 + 21 / 4) ^ 2 := by rw [hnumE_eq]
      rw [← hsq]
      have hspos : (sqrtNLo : ℝ) ≠ 0 := (Nat.cast_pos.mpr hsqrtNLo_pos).ne'
      field_simp [hN_pos.ne', hspos]; ring
    have hmono : errTrue ≤ (t ^ 2 + 21 / 4) ^ 2 / (2520 * (N : ℝ) ^ 3 * ((sqrtNLo : ℝ) / 100)) := by
      simp only [errTrue, hN72]
      rw [show (2520 : ℝ) * ((N : ℝ) ^ 3 * Real.sqrt (N : ℝ)) =
        2520 * (N : ℝ) ^ 3 * Real.sqrt (N : ℝ) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hsqrtN_lo (by positivity))
    have h1 : (signS : ℝ) * errTrue < (errEm4S : ℝ) := by
      have hcast : (errEm4S : ℝ) = (((signS * 100 * numE * numE) /
          (2520 * (1048576 ^ 2) * (N ^ 3) * sqrtNLo) : ℕ) : ℝ) + 1 := by
        simp only [errEm4S, Nat.cast_add, Nat.cast_one]
      rw [hrat] at hgt
      have hm := mul_le_mul_of_nonneg_left hmono hS.le
      linarith
    exact (le_div_iff₀ hS).mpr (by linarith)
  refine ⟨herr_le, ?_⟩
  have hc4_nn : 0 ≤ (9 / 2) * t ^ 2 - 15 / 8 := by nlinarith
  have hs4_nn : 0 ≤ t ^ 3 - (23 / 4) * t := by nlinarith
  set C4c : ℝ := (nInv / (720 * (N : ℝ) ^ 3)) * ((9 / 2) * t ^ 2 - 15 / 8)
  set C4s : ℝ := (nInv / (720 * (N : ℝ) ^ 3)) * (t ^ 3 - (23 / 4) * t)
  have hC4c_rat : ((iskN * c4Num : ℕ) : ℝ) /
      (((720 * 2097152 * N * N * N : ℕ) : ℝ) * (signS : ℝ)) =
      (((9 / 2) * t ^ 2 - 15 / 8) / (720 * (N : ℝ) ^ 3)) * ((iskN : ℝ) / (signS : ℝ)) := by
    have hsub : 3932160 ≤ 9 * tNum * tNum := by nlinarith
    simp only [c4Num]; rw [Nat.cast_mul, Nat.cast_sub hsub]; push_cast; simp only [t]
    field_simp [hN_pos.ne', hS.ne']; ring
  have hC4s_rat : ((iskN * s4Num : ℕ) : ℝ) /
      (((720 * 1073741824 * N * N * N : ℕ) : ℝ) * (signS : ℝ)) =
      ((t ^ 3 - (23 / 4) * t) / (720 * (N : ℝ) ^ 3)) * ((iskN : ℝ) / (signS : ℝ)) := by
    have hsub : 6029312 * tNum ≤ tNum * tNum * tNum := by nlinarith
    simp only [s4Num]; rw [Nat.cast_mul, Nat.cast_sub hsub]; push_cast; simp only [t]
    field_simp [hN_pos.ne', hS.ne']; ring
  have he_v4c : |signedVal cs (iskN * c4Num * ca / (720 * 2097152 * N * N * N)) / (signS : ℝ) ^ 2 -
      C4c * Real.cos φ| ≤
      (66 * C4c + ((9 / 2) * t ^ 2 - 15 / 8) / (720 * (N : ℝ) ^ 3) + 1) / (signS : ℝ) := by
    have h := em4_scaled_term_err (a := iskN * c4Num) (b := ca) (den := 720 * 2097152 * N * N * N)
      (cs := cs) (C := C4c) (y := Real.cos φ)
      (eC := ((9 / 2) * t ^ 2 - 15 / 8) / (720 * (N : ℝ) ^ 3)) (eTrig := 66)
      (by positivity) (by positivity) (by positivity) (by norm_num)
      (by
        rw [hC4c_rat]
        have := mul_le_mul_of_nonneg_left hisk1
          (by positivity : 0 ≤ ((9 / 2) * t ^ 2 - 15 / 8) / (720 * (N : ℝ) ^ 3))
        linarith [show ((9 / 2) * t ^ 2 - 15 / 8) / (720 * (N : ℝ) ^ 3) * nInv = C4c by
          simp only [C4c]; ring])
      (by
        rw [hC4c_rat]
        have := mul_le_mul_of_nonneg_left hisk2
          (by positivity : 0 ≤ ((9 / 2) * t ^ 2 - 15 / 8) / (720 * (N : ℝ) ^ 3))
        have hrew : ((9 / 2) * t ^ 2 - 15 / 8) / (720 * (N : ℝ) ^ 3) * (nInv - 1 / (signS : ℝ)) =
            C4c - ((9 / 2) * t ^ 2 - 15 / 8) / (720 * (N : ℝ) ^ 3) / (signS : ℝ) := by
          simp only [C4c]; ring
        linarith)
      htrigN.1 (Real.abs_cos_le_one _)
    simpa [mul_comm C4c 66] using h
  have he_v4s : |signedVal ss (iskN * s4Num * sa / (720 * 1073741824 * N * N * N)) /
      (signS : ℝ) ^ 2 - C4s * Real.sin φ| ≤
      (66 * C4s + (t ^ 3 - (23 / 4) * t) / (720 * (N : ℝ) ^ 3) + 1) / (signS : ℝ) := by
    have h := em4_scaled_term_err (a := iskN * s4Num) (b := sa)
      (den := 720 * 1073741824 * N * N * N)
      (cs := ss) (C := C4s) (y := Real.sin φ)
      (eC := (t ^ 3 - (23 / 4) * t) / (720 * (N : ℝ) ^ 3)) (eTrig := 66)
      (by positivity) (by positivity) (by positivity) (by norm_num)
      (by
        rw [hC4s_rat]
        have := mul_le_mul_of_nonneg_left hisk1
          (by positivity : 0 ≤ (t ^ 3 - (23 / 4) * t) / (720 * (N : ℝ) ^ 3))
        linarith [show (t ^ 3 - (23 / 4) * t) / (720 * (N : ℝ) ^ 3) * nInv = C4s by
          simp only [C4s]; ring])
      (by
        rw [hC4s_rat]
        have := mul_le_mul_of_nonneg_left hisk2
          (by positivity : 0 ≤ (t ^ 3 - (23 / 4) * t) / (720 * (N : ℝ) ^ 3))
        have hrew : (t ^ 3 - (23 / 4) * t) / (720 * (N : ℝ) ^ 3) * (nInv - 1 / (signS : ℝ)) =
            C4s - (t ^ 3 - (23 / 4) * t) / (720 * (N : ℝ) ^ 3) / (signS : ℝ) := by
          simp only [C4s]; ring
        linarith)
      htrigN.2 (Real.abs_sin_le_one _)
    simpa [mul_comm C4s 66] using h
  have h4_budget : (66 * (C4c + C4s) +
      ((9 / 2) * t ^ 2 - 15 / 8 + (t ^ 3 - (23 / 4) * t)) / (720 * (N : ℝ) ^ 3)) / (signS : ℝ) ≤
      (((errEm4S / 1000 : ℕ) : ℝ) + 1) / (signS : ℝ) := by
    have hpoly : (9 / 2) * t ^ 2 - 15 / 8 + (t ^ 3 - (23 / 4) * t) ≤ (t ^ 2 + 21 / 4) ^ 2 := by
      nlinarith
    have hcoeff : 66 * (C4c + C4s) +
        ((9 / 2) * t ^ 2 - 15 / 8 + (t ^ 3 - (23 / 4) * t)) / (720 * (N : ℝ) ^ 3) ≤
        78 * ((t ^ 2 + 21 / 4) ^ 2 / (720 * (N : ℝ) ^ 3 * Real.sqrt (N : ℝ))) := by
      have hfactor : 66 * (C4c + C4s) +
          ((9 / 2) * t ^ 2 - 15 / 8 + (t ^ 3 - (23 / 4) * t)) / (720 * (N : ℝ) ^ 3) =
          (66 + Real.sqrt (N : ℝ)) *
            (((9 / 2) * t ^ 2 - 15 / 8 + (t ^ 3 - (23 / 4) * t)) /
              (720 * (N : ℝ) ^ 3 * Real.sqrt (N : ℝ))) := by
        have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
        have hn_eq : nInv = (Real.sqrt (N : ℝ))⁻¹ := by
          rw [show nInv = (N : ℝ) ^ (-(1 / 2 : ℝ)) from rfl, Real.rpow_neg hN_pos.le,
            ← Real.sqrt_eq_rpow]
        simp only [C4c, C4s, hn_eq]
        field_simp [hN_pos.ne', hsqrt_ne]
      rw [hfactor]
      have hfrac : ((9 / 2) * t ^ 2 - 15 / 8 + (t ^ 3 - (23 / 4) * t)) /
            (720 * (N : ℝ) ^ 3 * Real.sqrt (N : ℝ)) ≤
          (t ^ 2 + 21 / 4) ^ 2 / (720 * (N : ℝ) ^ 3 * Real.sqrt (N : ℝ)) :=
        div_le_div_of_nonneg_right hpoly (by positivity)
      exact mul_le_mul (by linarith) hfrac (by positivity) (by norm_num)
    have hstep2 : 78 * ((t ^ 2 + 21 / 4) ^ 2 / (720 * (N : ℝ) ^ 3 * Real.sqrt (N : ℝ))) ≤
        (signS : ℝ) * errTrue / 1000 := by
      have h1 : 78 * ((t ^ 2 + 21 / 4) ^ 2 / (720 * (N : ℝ) ^ 3 * Real.sqrt (N : ℝ))) =
          (78 * 2520 / 720) * errTrue := by
        simp only [errTrue, hN72]; field_simp [hN_pos.ne', (Real.sqrt_pos.mpr hN_pos).ne']
      rw [h1]
      have hnum : (78 * 2520 / 720 : ℝ) ≤ (signS : ℝ) / 1000 := by norm_num [signS_def]
      have herr_nn : 0 ≤ errTrue := by positivity
      have := mul_le_mul_of_nonneg_right hnum herr_nn
      linarith [show (signS : ℝ) / 1000 * errTrue = (signS : ℝ) * errTrue / 1000 by ring]
    have hstep3 : (signS : ℝ) * errTrue / 1000 ≤ ((errEm4S / 1000 : ℕ) : ℝ) + 1 := by
      have hgt := natDiv_real_gt errEm4S (b := 1000) (by norm_num)
      have h1 : (signS : ℝ) * errTrue ≤ (errEm4S : ℝ) := by
        have := (le_div_iff₀ hS).mp herr_le; linarith
      linarith
    exact div_le_div_of_nonneg_right (hcoeff.trans (hstep2.trans hstep3)) hS.le
  have h4_split : (66 * C4c + ((9 / 2) * t ^ 2 - 15 / 8) / (720 * (N : ℝ) ^ 3) + 1) /
        (signS : ℝ) +
      (66 * C4s + (t ^ 3 - (23 / 4) * t) / (720 * (N : ℝ) ^ 3) + 1) / (signS : ℝ) =
      (66 * (C4c + C4s) +
        ((9 / 2) * t ^ 2 - 15 / 8 + (t ^ 3 - (23 / 4) * t)) / (720 * (N : ℝ) ^ 3)) /
        (signS : ℝ) + 2 / (signS : ℝ) := by ring
  have hadd : (((errEm4S / 1000 : ℕ) : ℝ) + 1) / (signS : ℝ) + 2 / (signS : ℝ) =
      (((errEm4S / 1000 : ℕ) : ℝ) + 3) / (signS : ℝ) := by ring
  linarith

private lemma checkEM4Body_spec {tNum N : ℕ} {wantPos : Bool} {thL rp0 rn0 lkN iskN : ℕ}
    (h : checkEM4Body tNum N wantPos thL rp0 rn0 lkN iskN = true) :
    let angN := (tNum * lkN) / 1024
    let trigN := cosSinDiffNat thL angN
    let cs := trigN.1
    let ca := trigN.2.1
    let ss := trigN.2.2.1
    let sa := trigN.2.2.2
    let v1 := (iskN * ca) / 2
    let den2 := 262144 + tNum * tNum
    let v2c := (N * iskN * 524288 * ca) / den2
    let v2s := (N * iskN * 1024 * tNum * sa) / den2
    let v3c := (iskN * ca) / (24 * N)
    let v3s := (iskN * tNum * sa) / (12288 * N)
    let c4Num := 9 * tNum * tNum - 3932160
    let v4c := (iskN * c4Num * ca) / (720 * 2097152 * N * N * N)
    let s4Num := tNum * tNum * tNum - 6029312 * tNum
    let v4s := (iskN * s4Num * sa) / (720 * 1073741824 * N * N * N)
    let rp := rp0 + (if cs then v1 else 0) + (if cs then 0 else v2c) + (if ss then v2s else 0) +
      (if cs then v3c else 0) + (if ss then 0 else v3s) + (if cs then v4c else 0) +
      (if ss then 0 else v4s)
    let rn := rn0 + (if cs then 0 else v1) + (if cs then v2c else 0) + (if ss then 0 else v2s) +
      (if cs then 0 else v3c) + (if ss then v3s else 0) + (if cs then 0 else v4c) +
      (if ss then v4s else 0)
    let sqrtNLo := isqrtBits 12 (10000 * N)
    let numE := tNum * tNum + 5505024
    let errEm4S :=
      (signS * 100 * numE * numE) / (2520 * (1048576 ^ 2) * (N ^ 3) * sqrtNLo) + 1
    let roundS := 1000 * N + 20000 + errEm4S / 1000
    if wantPos then rn < rp ∧ errEm4S + roundS < (rp - rn) / signS
    else rp < rn ∧ errEm4S + roundS < (rn - rp) / signS := by
  dsimp only [checkEM4Body] at h
  cases wantPos <;>
    simpa only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma em4_hang_k {tNum k : ℕ} (ht_loN : 13 * 1024 ≤ tNum) (ht_hiN : tNum ≤ 400 * 1024)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 128) :
    let t : ℝ := (tNum : ℝ) / 1024
    let lk := logRatNat k 1
    let ang := (tNum * lk) / 1024
    ang ≤ 10 ^ 6 * signSL ∧
      |(ang : ℝ) / (signSL : ℝ) - t * Real.log (k : ℝ)| ≤ 2 / (signS : ℝ) := by
  intro t lk ang
  have hSL : (0 : ℝ) < (signSL : ℝ) := by norm_num [signSL_def]
  have ht_lo : (13 : ℝ) ≤ t := by
    have : (13 * 1024 : ℝ) ≤ (tNum : ℝ) := by exact_mod_cast ht_loN
    simp only [t]; linarith
  have ht_hi : t ≤ 400 := by
    have : (tNum : ℝ) ≤ 400 * 1024 := by exact_mod_cast ht_hiN
    simp only [t]; linarith
  have hlk := abs_logRatNat_sub_log (p := k) (q := 1) (by norm_num) (by omega) (by omega)
  simp only [Nat.cast_one, div_one] at hlk
  have hlog_hi : Real.log (k : ℝ) ≤ 5 := by
    have hk_e5 : (k : ℝ) ≤ Real.exp 5 := by
      have h27 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hk128 : (k : ℝ) ≤ 128 := by exact_mod_cast hk2
      calc (k : ℝ) ≤ (27 / 10 : ℝ) ^ 5 := by linarith [show (128 : ℝ) ≤ (27 / 10) ^ 5 by norm_num]
        _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h27 5
        _ = Real.exp 5 := by rw [← Real.exp_natCast_mul]; norm_num
    calc Real.log (k : ℝ) ≤ Real.log (Real.exp 5) :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) hk_e5
      _ = 5 := Real.log_exp 5
  have hlk_le : lk ≤ 6 * signSL := by
    have h1 := (abs_le.mp hlk).2
    have h400 : (400 : ℝ) / (signSL : ℝ) < 1 := by norm_num [signSL_def]
    have hle : (lk : ℝ) ≤ ((6 * signSL : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact (div_le_iff₀ hSL).mp (by linarith)
    exact_mod_cast hle
  have hang_le : ang ≤ 10 ^ 6 * signSL := by
    have h1 : tNum * lk ≤ (400 * 1024) * (6 * signSL) := Nat.mul_le_mul ht_hiN hlk_le
    have h2 : ang ≤ ((400 * 1024) * (6 * signSL)) / 1024 := Nat.div_le_div_right h1
    omega
  have hdiv_le := natDiv_real_le (tNum * lk) 1024
  have hdiv_gt := natDiv_real_gt (tNum * lk) (b := 1024) (by norm_num)
  have hhi : (ang : ℝ) / (signSL : ℝ) ≤ t * ((lk : ℝ) / (signSL : ℝ)) := by
    have h1 := div_le_div_of_nonneg_right hdiv_le hSL.le
    have h2 : ((tNum * lk : ℕ) : ℝ) / 1024 / (signSL : ℝ) =
        t * ((lk : ℝ) / (signSL : ℝ)) := by simp only [t, Nat.cast_mul]; ring
    linarith
  have hlo : t * ((lk : ℝ) / (signSL : ℝ)) - 1 / (signSL : ℝ) ≤ (ang : ℝ) / (signSL : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hdiv_gt.le hSL.le
    have h2 : (((tNum * lk : ℕ) : ℝ) / 1024 - 1) / (signSL : ℝ) =
        t * ((lk : ℝ) / (signSL : ℝ)) - 1 / (signSL : ℝ) := by simp only [t, Nat.cast_mul]; ring
    linarith
  have hm : |t * ((lk : ℝ) / (signSL : ℝ) - Real.log (k : ℝ))| ≤ 160000 / (signSL : ℝ) := by
    rw [abs_mul, abs_of_pos (by linarith)]
    calc t * |(lk : ℝ) / (signSL : ℝ) - Real.log (k : ℝ)|
        ≤ 400 * (400 / (signSL : ℝ)) := mul_le_mul ht_hi hlk (abs_nonneg _) (by norm_num)
      _ = 160000 / (signSL : ℝ) := by ring
  have hm' := abs_le.mp hm; rw [mul_sub] at hm'
  have h2S : (160000 : ℝ) / (signSL : ℝ) + 1 / (signSL : ℝ) ≤ 2 / (signS : ℝ) := by
    norm_num [signSL_def, signS_def]
  have h2S' : (160000 : ℝ) / (signSL : ℝ) ≤ 2 / (signS : ℝ) := by norm_num [signSL_def, signS_def]
  exact ⟨hang_le, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma em4_main_sum_err {tNum N thL : ℕ}
    (ht_loN : 13 * 1024 ≤ tNum) (ht_hiN : tNum ≤ 400 * 1024) (hN_lo : 2 ≤ N) (hN_hi : N ≤ 128)
    (hth_le : thL ≤ 10 ^ 6 * signSL)
    (hth_err : |(thL : ℝ) / (signSL : ℝ) - (thetaMain ((tNum : ℝ) / 1024) + 8 * π)| ≤
      22 / (signS : ℝ)) :
    let t : ℝ := (tNum : ℝ) / 1024
    let r0 := treeFold2 (N - 1) (fun _ _ lk isk ↦
      let angK := (tNum * lk) / 1024
      let diff := if angK ≤ thL then thL - angK else angK - thL
      let (cs, ca) := cosOnlyNat diff
      let v := isk * ca
      if cs then (v, 0) else (0, v)) masterTree
    |((r0.1 : ℝ) - (r0.2 : ℝ)) / (signS : ℝ) ^ 2 -
      ∑ n ∈ Finset.range (N - 1),
        ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * Real.cos (thetaMain t - t * Real.log ((n : ℝ) + 1))| ≤
      394 * (N : ℝ) / (signS : ℝ) := by
  intro t
  set sumFn : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ := fun _ _ lk isk ↦
    let angK := (tNum * lk) / 1024
    let diff := if angK ≤ thL then thL - angK else angK - thL
    let (cs, ca) := cosOnlyNat diff
    let v := isk * ca
    if cs then (v, 0) else (0, v)
  set g := fun k ↦ sumFn k (k * k) (logRatNat k 1) (isqrtBits 27 (signS * signS / k))
  have hfold := treeFold2_masterTree (N := N - 1) (by omega) sumFn
  have hrp0_eq : (((treeFold2 (N - 1) sumFn masterTree).1 : ℝ) -
      ((treeFold2 (N - 1) sumFn masterTree).2 : ℝ)) / (signS : ℝ) ^ 2 =
      ∑ n ∈ Finset.range (N - 1),
        (((g (n + 1)).1 : ℝ) - ((g (n + 1)).2 : ℝ)) / (signS : ℝ) ^ 2 := by
    simp only [hfold, Nat.cast_sum]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
  change |(((treeFold2 (N - 1) sumFn masterTree).1 : ℝ) -
    ((treeFold2 (N - 1) sumFn masterTree).2 : ℝ)) / (signS : ℝ) ^ 2 - _| ≤ _
  rw [hrp0_eq, ← Finset.sum_sub_distrib]
  have hper : ∀ n ∈ Finset.range (N - 1),
      |(((g (n + 1)).1 : ℝ) - ((g (n + 1)).2 : ℝ)) / (signS : ℝ) ^ 2 -
        ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * Real.cos (thetaMain t - t * Real.log ((n : ℝ) + 1))| ≤
      394 / (signS : ℝ) := by
    intro n hn
    have hn_lt : n < N - 1 := Finset.mem_range.mp hn
    set k := n + 1
    have hk1 : 1 ≤ k := by omega
    have hk128 : k ≤ 128 := by omega
    have hk_cast : (k : ℝ) = (n : ℝ) + 1 := by simp [k]
    have hang := em4_hang_k ht_loN ht_hiN hk1 hk128
    set diff := if (tNum * logRatNat k 1) / 1024 ≤ thL then
      thL - (tNum * logRatNat k 1) / 1024 else (tNum * logRatNat k 1) / 1024 - thL
    set csk := (cosOnlyNat diff).1
    set cak := (cosOnlyNat diff).2
    have hcos_k : |signedVal csk cak / (signS : ℝ) -
        Real.cos (thetaMain t - t * Real.log ((n : ℝ) + 1))| ≤ 393 / (signS : ℝ) := by
      have h1 := cosOnlyNat_diff_bounds hth_le hang.1 hth_err hang.2
      have hper8 : Real.cos (thetaMain t + 8 * π - t * Real.log (k : ℝ)) =
          Real.cos (thetaMain t - t * Real.log (k : ℝ)) := by
        rw [show thetaMain t + 8 * π - t * Real.log (k : ℝ) =
          (thetaMain t - t * Real.log (k : ℝ)) + ((4 : ℕ) : ℝ) * (2 * π) by push_cast; ring,
          Real.cos_add_nat_mul_two_pi]
      rw [hper8, hk_cast] at h1
      norm_num at h1; exact h1
    set iskk := isqrtBits 27 (signS * signS / k)
    have hisk := isqrt_inv_sqrt_bounds hk1
    rw [hk_cast] at hisk
    have hisk_le : (iskk : ℝ) / (signS : ℝ) ≤ 1 := by
      have h1 : ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos
          (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
      linarith [hisk.1]
    have hg_term : (((g (n + 1)).1 : ℝ) - ((g (n + 1)).2 : ℝ)) / (signS : ℝ) ^ 2 =
        ((iskk : ℝ) / (signS : ℝ)) * (signedVal csk cak / (signS : ℝ)) := by
      have hsub : ((g (n + 1)).1 : ℝ) - ((g (n + 1)).2 : ℝ) = signedVal csk (iskk * cak) := by
        change (((if csk then (iskk * cak, 0) else (0, iskk * cak)).1 : ℕ) : ℝ) -
          (((if csk then (iskk * cak, 0) else (0, iskk * cak)).2 : ℕ) : ℝ) =
          signedVal csk (iskk * cak)
        cases csk <;> simp
      rw [hsub]
      cases csk <;> simp [Nat.cast_mul] <;> ring
    rw [hg_term]
    have hsplit : ((iskk : ℝ) / (signS : ℝ)) * (signedVal csk cak / (signS : ℝ)) -
        ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * Real.cos (thetaMain t - t * Real.log ((n : ℝ) + 1)) =
        ((iskk : ℝ) / (signS : ℝ)) * (signedVal csk cak / (signS : ℝ) -
          Real.cos (thetaMain t - t * Real.log ((n : ℝ) + 1))) +
        ((iskk : ℝ) / (signS : ℝ) - ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) *
          Real.cos (thetaMain t - t * Real.log ((n : ℝ) + 1)) := by ring
    rw [hsplit]
    have htri := abs_add_le
      (((iskk : ℝ) / (signS : ℝ)) * (signedVal csk cak / (signS : ℝ) -
        Real.cos (thetaMain t - t * Real.log ((n : ℝ) + 1))))
      (((iskk : ℝ) / (signS : ℝ) - ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) *
        Real.cos (thetaMain t - t * Real.log ((n : ℝ) + 1)))
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (iskk : ℝ) / (signS : ℝ))] at htri
    have h1 : ((iskk : ℝ) / (signS : ℝ)) *
        |signedVal csk cak / (signS : ℝ) - Real.cos (thetaMain t - t * Real.log ((n : ℝ) + 1))| ≤
        393 / (signS : ℝ) := by
      calc _ ≤ 1 * (393 / (signS : ℝ)) := mul_le_mul hisk_le hcos_k (abs_nonneg _) zero_le_one
        _ = 393 / (signS : ℝ) := one_mul _
    have h2 : |(iskk : ℝ) / (signS : ℝ) - ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))| *
        |Real.cos (thetaMain t - t * Real.log ((n : ℝ) + 1))| ≤ 1 / (signS : ℝ) := by
      have ha : |(iskk : ℝ) / (signS : ℝ) - ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))| ≤ 1 / (signS : ℝ) :=
        abs_le.mpr ⟨by linarith [hisk.2], by linarith [hisk.1]⟩
      calc _ ≤ (1 / (signS : ℝ)) * 1 :=
            mul_le_mul ha (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = 1 / (signS : ℝ) := mul_one _
    have h394 : (393 : ℝ) / (signS : ℝ) + 1 / (signS : ℝ) = 394 / (signS : ℝ) := by ring
    linarith
  calc |∑ n ∈ Finset.range (N - 1), _|
      ≤ ∑ n ∈ Finset.range (N - 1), |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.range (N - 1), (394 / (signS : ℝ)) := Finset.sum_le_sum hper
    _ = ((N - 1 : ℕ) : ℝ) * (394 / (signS : ℝ)) := by simp
    _ ≤ (N : ℝ) * (394 / (signS : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) (by positivity)
    _ = 394 * (N : ℝ) / (signS : ℝ) := by ring

private lemma em4_finalize {t : ℝ} {N rp rn errEm4S roundS : ℕ} {wantPos : Bool}
    (ht : 10 ≤ t) (hN : 1 ≤ N)
    (hchk : if wantPos then rn < rp ∧ errEm4S + roundS < (rp - rn) / signS
      else rp < rn ∧ errEm4S + roundS < (rn - rp) / signS)
    (htot : |((rp : ℝ) - (rn : ℝ)) / (signS : ℝ) ^ 2 -
      (Complex.exp (I * (thetaMain t : ℂ)) * em4MainSum ((1 / 2 : ℂ) + (t : ℂ) * I) N).re| ≤
      ((roundS : ℝ) - 1) / (signS : ℝ))
    (herr : (t ^ 2 + 21 / 4) ^ 2 / (2520 * (N : ℝ) ^ (7 / 2 : ℝ)) ≤
      (errEm4S : ℝ) / (signS : ℝ)) :
    if wantPos then 0 < hardyZ t else hardyZ t < 0 := by
  have hS : (0 : ℝ) < (signS : ℝ) := by norm_num [signS_def]
  have h1S : (0 : ℝ) < 1 / (signS : ℝ) := by positivity
  have hte := abs_le.mp htot
  cases wantPos
  · simp only [Bool.false_eq_true, ↓reduceIte] at hchk ⊢
    obtain ⟨hlt, hmag⟩ := hchk
    have hdiv_le : (((rn - rp) / signS : ℕ) : ℝ) / (signS : ℝ) ≤
        ((rn : ℝ) - (rp : ℝ)) / (signS : ℝ) ^ 2 := by
      have h1 := natDiv_real_le (rn - rp) signS
      rw [Nat.cast_sub hlt.le] at h1
      have h2 := div_le_div_of_nonneg_right h1 hS.le
      rwa [div_div, ← sq] at h2
    have hmag_R : ((errEm4S : ℝ) + (roundS : ℝ)) / (signS : ℝ) <
        (((rn - rp) / signS : ℕ) : ℝ) / (signS : ℝ) := by
      have h1 : ((errEm4S + roundS : ℕ) : ℝ) < (((rn - rp) / signS : ℕ) : ℝ) := by
        exact_mod_cast hmag
      push_cast at h1; exact div_lt_div_of_pos_right h1 hS
    have hsum_eq : ((errEm4S : ℝ) + (roundS : ℝ)) / (signS : ℝ) =
        (errEm4S : ℝ) / (signS : ℝ) + ((roundS : ℝ) - 1) / (signS : ℝ) + 1 / (signS : ℝ) := by ring
    have hflip : ((rp : ℝ) - (rn : ℝ)) / (signS : ℝ) ^ 2 =
        -(((rn : ℝ) - (rp : ℝ)) / (signS : ℝ) ^ 2) := by ring
    have hneg : (Complex.exp (I * (thetaMain t : ℂ)) *
        em4MainSum ((1 / 2 : ℂ) + (t : ℂ) * I) N).re <
        -((t ^ 2 + 21 / 4) ^ 2 / (2520 * (N : ℝ) ^ (7 / 2 : ℝ))) := by
      linarith only [hte.1, herr, hdiv_le, hmag_R, hsum_eq, hflip, h1S]
    exact hardyZ_neg_of_em4 ht hN hneg
  · simp only [↓reduceIte] at hchk ⊢
    obtain ⟨hlt, hmag⟩ := hchk
    have hdiv_le : (((rp - rn) / signS : ℕ) : ℝ) / (signS : ℝ) ≤
        ((rp : ℝ) - (rn : ℝ)) / (signS : ℝ) ^ 2 := by
      have h1 := natDiv_real_le (rp - rn) signS
      rw [Nat.cast_sub hlt.le] at h1
      have h2 := div_le_div_of_nonneg_right h1 hS.le
      rwa [div_div, ← sq] at h2
    have hmag_R : ((errEm4S : ℝ) + (roundS : ℝ)) / (signS : ℝ) <
        (((rp - rn) / signS : ℕ) : ℝ) / (signS : ℝ) := by
      have h1 : ((errEm4S + roundS : ℕ) : ℝ) < (((rp - rn) / signS : ℕ) : ℝ) := by
        exact_mod_cast hmag
      push_cast at h1; exact div_lt_div_of_pos_right h1 hS
    have hsum_eq : ((errEm4S : ℝ) + (roundS : ℝ)) / (signS : ℝ) =
        (errEm4S : ℝ) / (signS : ℝ) + ((roundS : ℝ) - 1) / (signS : ℝ) + 1 / (signS : ℝ) := by ring
    have hpos : (t ^ 2 + 21 / 4) ^ 2 / (2520 * (N : ℝ) ^ (7 / 2 : ℝ)) <
        (Complex.exp (I * (thetaMain t : ℂ)) *
          em4MainSum ((1 / 2 : ℂ) + (t : ℂ) * I) N).re := by
      linarith only [hte.2, herr, hdiv_le, hmag_R, hsum_eq, h1S]
    exact hardyZ_pos_of_em4 ht hN hpos

private lemma em4_body_sound {tNum N thL rp0 rn0 lkN iskN : ℕ} {wantPos : Bool}
    (ht_loN : 13 * 1024 ≤ tNum) (ht_hiN : tNum ≤ 400 * 1024) (hN_lo : 2 ≤ N) (hN_hi : N ≤ 128)
    (hbody : checkEM4Body tNum N wantPos thL rp0 rn0 lkN iskN = true)
    (hth_le : thL ≤ 10 ^ 6 * signSL)
    (hth_err : |(thL : ℝ) / (signSL : ℝ) - (thetaMain ((tNum : ℝ) / 1024) + 8 * π)| ≤
      22 / (signS : ℝ))
    (hangN_le : (tNum * lkN) / 1024 ≤ 10 ^ 6 * signSL)
    (hangN_err : |(((tNum * lkN) / 1024 : ℕ) : ℝ) / (signSL : ℝ) -
      ((tNum : ℝ) / 1024) * Real.log (N : ℝ)| ≤ 2 / (signS : ℝ))
    (hiskN : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) - (iskN : ℝ) / (signS : ℝ) ∧
      (N : ℝ) ^ (-(1 / 2 : ℝ)) - (iskN : ℝ) / (signS : ℝ) ≤ 1 / (signS : ℝ))
    (hmain_err : |((rp0 : ℝ) - (rn0 : ℝ)) / (signS : ℝ) ^ 2 -
      ∑ n ∈ Finset.range (N - 1),
        ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
          Real.cos (thetaMain ((tNum : ℝ) / 1024) -
            ((tNum : ℝ) / 1024) * Real.log ((n : ℝ) + 1))| ≤
      394 * (N : ℝ) / (signS : ℝ)) :
    if wantPos then 0 < hardyZ ((tNum : ℝ) / 1024) else hardyZ ((tNum : ℝ) / 1024) < 0 := by
  have hS : (0 : ℝ) < (signS : ℝ) := by norm_num [signS_def]
  set t : ℝ := (tNum : ℝ) / 1024
  have ht_lo : (13 : ℝ) ≤ t := by
    have : (13 * 1024 : ℝ) ≤ (tNum : ℝ) := by exact_mod_cast ht_loN
    simp only [t]; linarith
  have hNR_lo : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_lo
  set angN := (tNum * lkN) / 1024
  set trigN := cosSinDiffNat thL angN
  set cs := trigN.1; set ca := trigN.2.1; set ss := trigN.2.2.1; set sa := trigN.2.2.2
  set v1 := (iskN * ca) / 2
  set den2 := 262144 + tNum * tNum
  set v2c := (N * iskN * 524288 * ca) / den2
  set v2s := (N * iskN * 1024 * tNum * sa) / den2
  set v3c := (iskN * ca) / (24 * N)
  set v3s := (iskN * tNum * sa) / (12288 * N)
  set c4Num := 9 * tNum * tNum - 3932160
  set v4c := (iskN * c4Num * ca) / (720 * 2097152 * N * N * N)
  set s4Num := tNum * tNum * tNum - 6029312 * tNum
  set v4s := (iskN * s4Num * sa) / (720 * 1073741824 * N * N * N)
  set rp := rp0 + (if cs then v1 else 0) + (if cs then 0 else v2c) + (if ss then v2s else 0) +
    (if cs then v3c else 0) + (if ss then 0 else v3s) + (if cs then v4c else 0) +
    (if ss then 0 else v4s)
  set rn := rn0 + (if cs then 0 else v1) + (if cs then v2c else 0) + (if ss then 0 else v2s) +
    (if cs then 0 else v3c) + (if ss then v3s else 0) + (if cs then 0 else v4c) +
    (if ss then v4s else 0)
  set sqrtNLo := isqrtBits 12 (10000 * N)
  set numE := tNum * tNum + 5505024
  set errEm4S := (signS * 100 * numE * numE) / (2520 * (1048576 ^ 2) * (N ^ 3) * sqrtNLo) + 1
  set roundS := 1000 * N + 20000 + errEm4S / 1000
  have hchk_core :
      (if wantPos then rn < rp ∧ errEm4S + roundS < (rp - rn) / signS
       else rp < rn ∧ errEm4S + roundS < (rn - rp) / signS) :=
    checkEM4Body_spec hbody
  have hrp_rn_eq : ((rp : ℝ) - (rn : ℝ)) / (signS : ℝ) ^ 2 =
      ((rp0 : ℝ) - (rn0 : ℝ)) / (signS : ℝ) ^ 2 +
      signedVal cs v1 / (signS : ℝ) ^ 2 - signedVal cs v2c / (signS : ℝ) ^ 2 +
      signedVal ss v2s / (signS : ℝ) ^ 2 + signedVal cs v3c / (signS : ℝ) ^ 2 -
      signedVal ss v3s / (signS : ℝ) ^ 2 + signedVal cs v4c / (signS : ℝ) ^ 2 -
      signedVal ss v4s / (signS : ℝ) ^ 2 := by
    have hpos_pair : ∀ (b : Bool) (v : ℕ),
        (((if b then v else 0 : ℕ) : ℝ) - ((if b then 0 else v : ℕ) : ℝ)) = signedVal b v :=
      fun b v ↦ by cases b <;> simp
    have hneg_pair : ∀ (b : Bool) (v : ℕ),
        (((if b then 0 else v : ℕ) : ℝ) - ((if b then v else 0 : ℕ) : ℝ)) = -signedVal b v :=
      fun b v ↦ by cases b <;> simp
    have htot : (rp : ℝ) - (rn : ℝ) = (rp0 : ℝ) - (rn0 : ℝ) + signedVal cs v1 -
        signedVal cs v2c + signedVal ss v2s + signedVal cs v3c - signedVal ss v3s +
        signedVal cs v4c - signedVal ss v4s := by
      simp only [rp, rn, Nat.cast_add]
      linarith [hpos_pair cs v1, hneg_pair cs v2c, hpos_pair ss v2s, hpos_pair cs v3c,
        hneg_pair ss v3s, hpos_pair cs v4c, hneg_pair ss v4s]
    rw [htot]; ring
  set φ : ℝ := thetaMain t - t * Real.log (N : ℝ)
  set c : ℝ := Real.cos φ
  set sn : ℝ := Real.sin φ
  set nInv : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ))
  have htrigN : |signedVal cs ca / (signS : ℝ) - c| ≤ 66 / (signS : ℝ) ∧
      |signedVal ss sa / (signS : ℝ) - sn| ≤ 66 / (signS : ℝ) := by
    have h1 := cosSinNat_diff_bounds hth_le hangN_le hth_err hangN_err
    have hpc : Real.cos (thetaMain t + 8 * π - t * Real.log (N : ℝ)) = c := by
      rw [show thetaMain t + 8 * π - t * Real.log (N : ℝ) =
        φ + ((4 : ℕ) : ℝ) * (2 * π) by simp only [φ]; push_cast; ring,
        Real.cos_add_nat_mul_two_pi]
    have hps : Real.sin (thetaMain t + 8 * π - t * Real.log (N : ℝ)) = sn := by
      rw [show thetaMain t + 8 * π - t * Real.log (N : ℝ) =
        φ + ((4 : ℕ) : ℝ) * (2 * π) by simp only [φ]; push_cast; ring,
        Real.sin_add_nat_mul_two_pi]
    rw [hpc, hps] at h1
    norm_num at h1; exact h1
  have hb12 := em4_bdy12_err ht_loN ht_hiN hN_lo hN_hi hiskN htrigN
  dsimp only at hb12
  obtain ⟨he_v1, he_v2c, he_v2s⟩ := hb12
  have hb3 := em4_bdy3_err ht_loN ht_hiN hN_lo hiskN htrigN
  dsimp only at hb3
  obtain ⟨he_v3c, he_v3s⟩ := hb3
  have hb4 := em4_bdy4_err ht_loN ht_hiN hN_lo hN_hi hiskN htrigN
  dsimp only at hb4
  change |signedVal cs v1 / (signS : ℝ) ^ 2 - (1 / 2) * nInv * c| ≤ 68 / (signS : ℝ) at he_v1
  change |signedVal cs v2c / (signS : ℝ) ^ 2 -
    ((N : ℝ) * nInv / (1 / 4 + t ^ 2)) * (1 / 2) * c| ≤ 68 / (signS : ℝ) at he_v2c
  change |signedVal ss v2s / (signS : ℝ) ^ 2 -
    ((N : ℝ) * nInv / (1 / 4 + t ^ 2)) * t * sn| ≤ 77 / (signS : ℝ) at he_v2s
  change |signedVal cs v3c / (signS : ℝ) ^ 2 -
    (nInv / (12 * (N : ℝ))) * (1 / 2) * c| ≤ 68 / (signS : ℝ) at he_v3c
  change |signedVal ss v3s / (signS : ℝ) ^ 2 -
    (nInv / (12 * (N : ℝ))) * t * sn| ≤ 1200 / (signS : ℝ) at he_v3s
  set C4c : ℝ := (nInv / (720 * (N : ℝ) ^ 3)) * ((9 / 2) * t ^ 2 - 15 / 8)
  set C4s : ℝ := (nInv / (720 * (N : ℝ) ^ 3)) * (t ^ 3 - (23 / 4) * t)
  have he_v4sum : |signedVal cs v4c / (signS : ℝ) ^ 2 - C4c * c| +
      |signedVal ss v4s / (signS : ℝ) ^ 2 - C4s * sn| ≤
      (((errEm4S / 1000 : ℕ) : ℝ) + 3) / (signS : ℝ) := hb4.2
  have htot_err : |((rp : ℝ) - (rn : ℝ)) / (signS : ℝ) ^ 2 -
      (Complex.exp (I * (thetaMain t : ℂ)) * em4MainSum ((1 / 2 : ℂ) + (t : ℂ) * I) N).re| ≤
      ((roundS : ℝ) - 1) / (signS : ℝ) := by
    have hem := em4_re_eq t (by omega : 1 ≤ N)
    dsimp only at hem
    have hm := abs_le.mp hmain_err
    have h1 := abs_le.mp he_v1
    have h2c := abs_le.mp he_v2c
    have h2s := abs_le.mp he_v2s
    have h3c := abs_le.mp he_v3c
    have h3s := abs_le.mp he_v3s
    have h4diff : |(signedVal cs v4c / (signS : ℝ) ^ 2 - C4c * c) -
        (signedVal ss v4s / (signS : ℝ) ^ 2 - C4s * sn)| ≤
        (((errEm4S / 1000 : ℕ) : ℝ) + 3) / (signS : ℝ) :=
      (abs_sub _ _).trans he_v4sum
    have h4 := abs_le.mp h4diff
    have hround_cast : ((roundS : ℝ) - 1) / (signS : ℝ) =
        1000 * (N : ℝ) / (signS : ℝ) + 19999 / (signS : ℝ) +
          ((errEm4S / 1000 : ℕ) : ℝ) / (signS : ℝ) := by
      simp only [roundS, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
    have h394_1000 : 394 * (N : ℝ) / (signS : ℝ) ≤ 1000 * (N : ℝ) / (signS : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hS.le
    have hfixed : (68 : ℝ) / (signS : ℝ) + 68 / (signS : ℝ) + 77 / (signS : ℝ) +
        68 / (signS : ℝ) + 1200 / (signS : ℝ) + 3 / (signS : ℝ) ≤ 19999 / (signS : ℝ) := by
      norm_num [signS_def]
    have h4_bd : (((errEm4S / 1000 : ℕ) : ℝ) + 3) / (signS : ℝ) =
        ((errEm4S / 1000 : ℕ) : ℝ) / (signS : ℝ) + 3 / (signS : ℝ) := by ring
    rw [hrp_rn_eq, hem, hround_cast, abs_le]
    have hre_rew : ((N : ℝ) * nInv / (1 / 4 + t ^ 2)) * (-(1 / 2) * c + t * sn) =
        -((N : ℝ) * nInv / (1 / 4 + t ^ 2) * (1 / 2) * c) +
          (N : ℝ) * nInv / (1 / 4 + t ^ 2) * t * sn := by ring
    have h3_rew : (nInv / (12 * (N : ℝ))) * ((1 / 2) * c - t * sn) =
        nInv / (12 * (N : ℝ)) * (1 / 2) * c - nInv / (12 * (N : ℝ)) * t * sn := by ring
    have h4_rew : (nInv / (720 * (N : ℝ) ^ 3)) *
        (((9 / 2) * t ^ 2 - 15 / 8) * c - (t ^ 3 - (23 / 4) * t) * sn) =
        C4c * c - C4s * sn := by simp only [C4c, C4s]; ring
    rw [hre_rew, h3_rew, h4_rew]
    constructor <;>
      linarith only [hm.1, hm.2, h1.1, h1.2, h2c.1, h2c.2, h2s.1, h2s.2,
        h3c.1, h3c.2, h3s.1, h3s.2, h4.1, h4.2, h394_1000, hfixed, h4_bd]
  exact em4_finalize (by linarith : (10 : ℝ) ≤ t) (by omega) hchk_core htot_err hb4.1

/-- Soundness of `checkEM4`: certifies the strict sign of `hardyZ (tNum / 1024)`. -/
theorem checkEM4_sound {tNum N : ℕ} {wantPos : Bool} (h : checkEM4 tNum N wantPos = true) :
    if wantPos then 0 < hardyZ ((tNum : ℝ) / 1024) else hardyZ ((tNum : ℝ) / 1024) < 0 := by
  have hcond : 13 * 1024 ≤ tNum ∧ tNum ≤ 400 * 1024 ∧ 2 ≤ N ∧ N ≤ 128 := by
    by_contra hc
    have hnot : (13 * 1024 ≤ tNum && tNum ≤ 400 * 1024 && 2 ≤ N && N ≤ 128) = false := by
      cases h1 : (13 * 1024 ≤ tNum && tNum ≤ 400 * 1024 && 2 ≤ N && N ≤ 128)
      · rfl
      · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; omega
    simp only [checkEM4, hnot, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at h
  obtain ⟨ht_loN, ht_hiN, hN_lo, hN_hi⟩ := hcond
  have hth_bd := abs_thetaShiftNat_sub_thetaMain ht_loN (by omega)
  have hth_le : thetaShiftNat tNum ≤ 10 ^ 6 * signSL := hth_bd.2.trans (by norm_num [signSL_def])
  have hlook := treeLookup_masterTree (k := N) (by omega) hN_hi
  have hcond_f : (!(13 * 1024 ≤ tNum && tNum ≤ 400 * 1024 && 2 ≤ N && N ≤ 128)) = false := by
    have hcond_t : (13 * 1024 ≤ tNum && tNum ≤ 400 * 1024 && 2 ≤ N && N ≤ 128) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨ht_loN, ht_hiN⟩, hN_lo⟩, hN_hi⟩
    rw [hcond_t]; rfl
  have hif_f : ∀ {α : Type} (x y : α), (if false = true then x else y) = y := fun _ _ ↦ rfl
  rw [checkEM4, hcond_f, hif_f, hlook] at h
  have hangN := em4_hang_k ht_loN ht_hiN (by omega : 1 ≤ N) hN_hi
  have hmain := em4_main_sum_err ht_loN ht_hiN hN_lo hN_hi hth_le hth_bd.1
  have hiskN := isqrt_inv_sqrt_bounds (k := N) (by omega)
  exact em4_body_sound ht_loN ht_hiN hN_lo hN_hi h hth_le hth_bd.1 hangN.1 hangN.2 hiskN hmain

end ExplicitPrimeAbundancy
