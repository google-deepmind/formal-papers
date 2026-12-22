module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaHorizKernel
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSignTrig
public import PaperLib.NumberTheory.RiemannZeta.HorizontalLine

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Verified Pure-`Nat` Horizontal-Line Checker and Shared Sign-Certification Helpers

This module defines the pure-`Nat` boolean checker `checkHoriz16` for the 16 horizontal
intervals on `[1/2, 2]` at `T = 9019`, proves its (under standard Lean axioms) soundness theorem
`checkHoriz16_sound` via `PaperLib.NumberTheory.RiemannZeta.re_riemannZeta_pos_of_horiz_grid`, and
provides shared Lipschitz and trigonometric approximation lemmas reused across the Euler–Maclaurin
and rational-kernel sign checkers.
-/

@[expose] public section

open Complex Real

namespace ExplicitPrimeAbundancy

/-! ### 1. Pure-`Nat` horizontal-line checker -/

/-- Pure-`Nat` checker verifying `27 / 20 < horizIntervalLB a_j b_j` on subinterval `j < 16`. -/
def checkHorizInterval (j : ℕ) : Bool :=
  let a32 := 16 + 3 * j
  let b32 := 19 + 3 * j
  let log9019L := logRatNat 9019 1
  let logXL := (log9019L - signLog2PiL) / 2
  let th2L := 9019 * (log9019L - signLog2PiL) - 9019 * signSL - 2 * signEigPiL
  let S4 := signS ^ 4
  let (pos, neg) := treeFold2 75 (fun _ k2 lk _ ↦
    let uS := (signTwoPiL * k2) / (9019 * signSPerL)
    let w0 := (signS * S4) / (S4 + uS ^ 4)
    let angK := 9019 * lk
    let (cs1, ca1) := cosOnlyNat angK
    let wcAbs := (w0 * ca1) / signS
    let exp1 := if cs1 then expNegNat ((b32 * lk) / 32) else expNegNat ((a32 * lk) / 32)
    let t1 := exp1 * wcAbs
    let diff2 := if angK ≤ th2L then th2L - angK else angK - th2L
    let (cs2, ca2) := cosOnlyNat diff2
    let wdAbs := (w0 * ca2) / signS
    let s32 := if cs2 then b32 else a32
    let pExp := (2 * s32 - 32) * logXL
    let y2L :=
      if s32 ≤ 32 then (pExp + (32 - s32) * lk) / 32
      else (pExp - (s32 - 32) * lk) / 32
    let exp2 := expNegNat y2L
    let t2 := exp2 * wdAbs
    let p := (if cs1 then t1 else 0) + (if cs2 then t2 else 0)
    let n := (if cs1 then 0 else t1) + (if cs2 then 0 else t2)
    (p, n)) masterTree
  decide (neg + 136000000 * signS < pos)

/-- Combined pure-`Nat` checker for all 16 horizontal intervals on `[1/2, 2]` at `T = 9019`. -/
def checkHoriz16 : Bool :=
  checkHorizInterval 0 && checkHorizInterval 1 && checkHorizInterval 2 && checkHorizInterval 3 &&
  checkHorizInterval 4 && checkHorizInterval 5 && checkHorizInterval 6 && checkHorizInterval 7 &&
  checkHorizInterval 8 && checkHorizInterval 9 && checkHorizInterval 10 && checkHorizInterval 11 &&
  checkHorizInterval 12 && checkHorizInterval 13 && checkHorizInterval 14 && checkHorizInterval 15


/-! ### 2. Shared Lipschitz and algebraic helpers -/

/-- Global Lipschitz bound `|1 / (1 + v1^m) - 1 / (1 + v2^m)| ≤ m * |v1 - v2|` for `v1, v2 ≥ 0`. -/
theorem abs_inv_one_add_pow_sub_le (m : ℕ) {v1 v2 : ℝ} (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) :
    |1 / (1 + v1 ^ m) - 1 / (1 + v2 ^ m)| ≤ (m : ℝ) * |v1 - v2| := by
  have hordered : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      1 / (1 + a ^ m) - 1 / (1 + b ^ m) ≤ (m : ℝ) * (b - a) := by
    intro a b ha hab
    have hb : 0 ≤ b := ha.trans hab
    have h1a : 0 < 1 + a ^ m := by positivity
    have h1b : 0 < 1 + b ^ m := by positivity
    have hdiff : 1 / (1 + a ^ m) - 1 / (1 + b ^ m) =
        (b ^ m - a ^ m) / ((1 + a ^ m) * (1 + b ^ m)) := by
      field_simp [h1a.ne', h1b.ne']; ring
    rw [hdiff]
    rcases m with _ | m
    · simp
    · have hpow_diff : ∀ j : ℕ,
          b ^ (j + 1) - a ^ (j + 1) ≤ ((j + 1 : ℕ) : ℝ) * (b - a) * b ^ j := by
        intro j
        induction j with
        | zero => simp
        | succ k ih =>
          have h1 : b ^ (k + 2) - a ^ (k + 2) =
              b * (b ^ (k + 1) - a ^ (k + 1)) + (b - a) * a ^ (k + 1) := by ring
          have h2 : b * (b ^ (k + 1) - a ^ (k + 1)) ≤
              b * (((k + 1 : ℕ) : ℝ) * (b - a) * b ^ k) :=
            mul_le_mul_of_nonneg_left ih hb
          have h3 : (b - a) * a ^ (k + 1) ≤ (b - a) * b ^ (k + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab (k + 1)) (by linarith)
          have h4 : b * (((k + 1 : ℕ) : ℝ) * (b - a) * b ^ k) + (b - a) * b ^ (k + 1) =
              ((k + 2 : ℕ) : ℝ) * (b - a) * b ^ (k + 1) := by push_cast; ring
          linarith
      have hbm : b ^ m ≤ (1 + a ^ (m + 1)) * (1 + b ^ (m + 1)) := by
        have h1 : b ^ m ≤ 1 + b ^ (m + 1) := by
          rcases le_total b 1 with hb1 | hb1
          · have : b ^ m ≤ 1 := pow_le_one₀ hb hb1
            linarith [pow_nonneg hb (m + 1)]
          · have : b ^ m ≤ b ^ (m + 1) := by
              rw [pow_succ]; nlinarith [pow_nonneg hb m]
            linarith
        have h2 : (1 : ℝ) ≤ 1 + a ^ (m + 1) := by linarith [pow_nonneg ha (m + 1)]
        nlinarith [pow_nonneg hb m]
      rw [div_le_iff₀ (by positivity)]
      have hstep : ((m + 1 : ℕ) : ℝ) * (b - a) * b ^ m ≤
          ((m + 1 : ℕ) : ℝ) * (b - a) * ((1 + a ^ (m + 1)) * (1 + b ^ (m + 1))) :=
        mul_le_mul_of_nonneg_left hbm (by positivity)
      linarith [hpow_diff m]
  rcases le_total v1 v2 with hle | hle
  · have hpos : 0 ≤ 1 / (1 + v1 ^ m) - 1 / (1 + v2 ^ m) := by
      have : v1 ^ m ≤ v2 ^ m := pow_le_pow_left₀ hv1 hle m
      have h1 : 1 / (1 + v2 ^ m) ≤ 1 / (1 + v1 ^ m) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    rw [abs_of_nonneg hpos, abs_of_nonpos (by linarith)]
    simpa [neg_sub] using hordered v1 v2 hv1 hle
  · have hneg : 1 / (1 + v1 ^ m) - 1 / (1 + v2 ^ m) ≤ 0 := by
      have : v2 ^ m ≤ v1 ^ m := pow_le_pow_left₀ hv2 hle m
      have h1 : 1 / (1 + v1 ^ m) ≤ 1 / (1 + v2 ^ m) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    rw [abs_of_nonpos hneg, abs_of_nonneg (by linarith)]
    simpa [neg_sub] using hordered v2 v1 hv2 hle

/-- Global 1-Lipschitz bound for sign-switched piecewise linear scaling with slopes in `[0, 1]`. -/
private lemma abs_piecewise_mul_sub_le {c1 c2 x y : ℝ}
    (hc10 : 0 ≤ c1) (hc11 : c1 ≤ 1) (hc20 : 0 ≤ c2) (hc21 : c2 ≤ 1) :
    |(if 0 ≤ x then c1 else c2) * x - (if 0 ≤ y then c1 else c2) * y| ≤ |x - y| := by
  split_ifs with hx hy hy
  · rw [← mul_sub, abs_mul, abs_of_nonneg hc10]
    nlinarith [abs_nonneg (x - y)]
  · push Not at hy
    rw [abs_of_nonneg (by nlinarith), abs_of_nonneg (by linarith)]
    nlinarith
  · push Not at hx
    rw [abs_of_nonpos (by nlinarith), abs_of_nonpos (by linarith)]
    nlinarith
  · push Not at hx hy
    rw [← mul_sub, abs_mul, abs_of_nonneg hc20]
    nlinarith [abs_nonneg (x - y)]

/-- Sign-switched scaling agrees for `(cs, mag)` even when `mag = 0`. -/
private lemma if_bool_mul_signedVal_eq (cs : Bool) (mag : ℕ) (c1 c2 d : ℝ) (hd : 0 < d) :
    (if cs then c1 else c2) * (signedVal cs mag / d) =
      (if 0 ≤ signedVal cs mag / d then c1 else c2) * (signedVal cs mag / d) := by
  cases cs
  · rcases Nat.eq_zero_or_pos mag with rfl | hm
    · simp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hge
      · exfalso
        simp only [signedVal_false, neg_div] at hge
        linarith [div_pos (Nat.cast_pos.mpr hm) hd]
      · rfl
  · simp only [↓reduceIte]
    split_ifs with hge
    · rfl
    · exfalso
      exact hge (by simp only [signedVal_true]; exact div_nonneg (Nat.cast_nonneg _) hd.le)

/-- Pure-`Nat` rational weight `w0 = (S * S^m) / (S^m + uS^m)` approximates
`1 / (1 + u^m)` whenever `|uS / S - u| ≤ eu / S`. -/
theorem w0_nat_err {m uS : ℕ} {u eu : ℝ} (hu : 0 ≤ u)
    (hu_err : |(uS : ℝ) / (signS : ℝ) - u| ≤ eu / (signS : ℝ)) :
    |(((signS * signS ^ m) / (signS ^ m + uS ^ m) : ℕ) : ℝ) / (signS : ℝ) -
      1 / (1 + u ^ m)| ≤ ((m : ℝ) * eu + 1) / (signS : ℝ) := by
  have hS : (0 : ℝ) < (signS : ℝ) := by norm_num [signS_def]
  have hden_pos : 0 < signS ^ m + uS ^ m := by
    have : 0 < signS ^ m := by positivity [show 0 < signS by norm_num [signS_def]]
    omega
  have hle := natDiv_real_le (signS * signS ^ m) (signS ^ m + uS ^ m)
  have hgt := natDiv_real_gt (signS * signS ^ m) hden_pos
  have hrat : ((signS * signS ^ m : ℕ) : ℝ) / ((signS ^ m + uS ^ m : ℕ) : ℝ) / (signS : ℝ) =
      1 / (1 + ((uS : ℝ) / (signS : ℝ)) ^ m) := by
    push_cast
    have hSm : (signS : ℝ) ^ m ≠ 0 := pow_ne_zero m hS.ne'
    have hd : (signS : ℝ) ^ m + (uS : ℝ) ^ m ≠ 0 := by positivity
    rw [div_pow]
    field_simp [hS.ne', hSm, hd]
  have hdiv_hi : (((signS * signS ^ m) / (signS ^ m + uS ^ m) : ℕ) : ℝ) / (signS : ℝ) ≤
      1 / (1 + ((uS : ℝ) / (signS : ℝ)) ^ m) := by
    rw [← hrat]; exact div_le_div_of_nonneg_right hle hS.le
  have hdiv_lo : 1 / (1 + ((uS : ℝ) / (signS : ℝ)) ^ m) - 1 / (signS : ℝ) ≤
      (((signS * signS ^ m) / (signS ^ m + uS ^ m) : ℕ) : ℝ) / (signS : ℝ) := by
    rw [← hrat, ← sub_div]; exact div_le_div_of_nonneg_right hgt.le hS.le
  have hlip := (abs_inv_one_add_pow_sub_le m (by positivity : 0 ≤ (uS : ℝ) / (signS : ℝ)) hu).trans
    (mul_le_mul_of_nonneg_left hu_err (Nat.cast_nonneg m))
  have hl := abs_le.mp hlip
  rw [abs_le]
  have hmul : (m : ℝ) * (eu / (signS : ℝ)) + 1 / (signS : ℝ) =
      ((m : ℝ) * eu + 1) / (signS : ℝ) := by ring
  constructor <;> linarith

/-- Explicit complex-to-real formula for `(exp (I * θ) * k ^ (-(α + t * I))).re` and `.im`. -/
theorem exp_mul_cpow_re_im (θ α t : ℝ) {k : ℝ} (hk : 0 < k) :
    (Complex.exp (I * (θ : ℂ)) * (k : ℂ) ^ (-((α : ℂ) + (t : ℂ) * I))).re =
        k ^ (-α) * Real.cos (θ - t * Real.log k) ∧
      (Complex.exp (I * (θ : ℂ)) * (k : ℂ) ^ (-((α : ℂ) + (t : ℂ) * I))).im =
        k ^ (-α) * Real.sin (θ - t * Real.log k) := by
  have hcpow : (k : ℂ) ^ (-((α : ℂ) + (t : ℂ) * I)) =
      ((k ^ (-α) : ℝ) : ℂ) * Complex.exp (((-t * Real.log k : ℝ) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne'),
      ← Complex.ofReal_log hk.le, Real.rpow_def_of_pos hk, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hprod : Complex.exp (I * (θ : ℂ)) * (k : ℂ) ^ (-((α : ℂ) + (t : ℂ) * I)) =
      ((k ^ (-α) : ℝ) : ℂ) * Complex.exp (((θ - t * Real.log k : ℝ) : ℂ) * I) := by
    rw [hcpow, show Complex.exp (I * (θ : ℂ)) * (((k ^ (-α) : ℝ) : ℂ) *
        Complex.exp (((-t * Real.log k : ℝ) : ℂ) * I)) =
        ((k ^ (-α) : ℝ) : ℂ) * (Complex.exp (I * (θ : ℂ)) *
          Complex.exp (((-t * Real.log k : ℝ) : ℂ) * I)) by ring, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hprod, Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  constructor <;> ring



/-- Converting a `(pos, neg)` conditional branch difference into `signedVal`. -/
theorem ite_bool_sub_eq_signedVal (cs : Bool) (v : ℕ) :
    ((if cs then v else 0 : ℕ) : ℝ) - ((if cs then 0 else v : ℕ) : ℝ) = signedVal cs v := by
  cases cs <;> simp

/-- Signed fixed-point multiplication error bound for `((a * b) / signS)` with sign `cs`. -/
theorem abs_signed_mul_div_sub_le {a b : ℕ} {cs : Bool} {x y ea eb : ℝ}
    (ha1 : a ≤ signS) (hax : |(a : ℝ) / (signS : ℝ) - x| ≤ ea / (signS : ℝ))
    (hby : |signedVal cs b / (signS : ℝ) - y| ≤ eb / (signS : ℝ)) (hy1 : |y| ≤ 1) :
    |signedVal cs ((a * b) / signS) / (signS : ℝ) - x * y| ≤ (ea + eb + 1) / (signS : ℝ) := by
  have hS : (0 : ℝ) < (signS : ℝ) := by norm_num [signS_def]
  have haR : (a : ℝ) / (signS : ℝ) ≤ 1 := (div_le_one hS).mpr (by exact_mod_cast ha1)
  have ha0 : (0 : ℝ) ≤ (a : ℝ) / (signS : ℝ) := by positivity
  have hle := natDiv_real_le (a * b) signS
  have hgt := natDiv_real_gt (a * b) (b := signS) (by norm_num [signS_def])
  have hdiv : |signedVal cs ((a * b) / signS) / (signS : ℝ) -
      ((a : ℝ) / (signS : ℝ)) * (signedVal cs b / (signS : ℝ))| ≤ 1 / (signS : ℝ) := by
    have hhi : (((a * b) / signS : ℕ) : ℝ) / (signS : ℝ) ≤
        ((a : ℝ) / (signS : ℝ)) * ((b : ℝ) / (signS : ℝ)) := by
      have h1 : (((a * b) / signS : ℕ) : ℝ) ≤ (a : ℝ) * (b : ℝ) / (signS : ℝ) := by
        simpa [Nat.cast_mul] using hle
      have h2 := div_le_div_of_nonneg_right h1 hS.le
      have h3 : (a : ℝ) * (b : ℝ) / (signS : ℝ) / (signS : ℝ) =
          ((a : ℝ) / (signS : ℝ)) * ((b : ℝ) / (signS : ℝ)) := by ring
      linarith
    have hlo : ((a : ℝ) / (signS : ℝ)) * ((b : ℝ) / (signS : ℝ)) - 1 / (signS : ℝ) ≤
        (((a * b) / signS : ℕ) : ℝ) / (signS : ℝ) := by
      have h1 : (a : ℝ) * (b : ℝ) / (signS : ℝ) - 1 < (((a * b) / signS : ℕ) : ℝ) := by
        simpa [Nat.cast_mul] using hgt
      have h2 := div_le_div_of_nonneg_right h1.le hS.le
      have h3 : ((a : ℝ) * (b : ℝ) / (signS : ℝ) - 1) / (signS : ℝ) =
          ((a : ℝ) / (signS : ℝ)) * ((b : ℝ) / (signS : ℝ)) - 1 / (signS : ℝ) := by ring
      linarith
    cases cs <;> simp only [signedVal_true, signedVal_false, neg_div, abs_le] <;>
      constructor <;> linarith
  have hprod : |((a : ℝ) / (signS : ℝ)) * (signedVal cs b / (signS : ℝ)) - x * y| ≤
      (ea + eb) / (signS : ℝ) := by
    have hsplit : ((a : ℝ) / (signS : ℝ)) * (signedVal cs b / (signS : ℝ)) - x * y =
        ((a : ℝ) / (signS : ℝ)) * (signedVal cs b / (signS : ℝ) - y) +
          ((a : ℝ) / (signS : ℝ) - x) * y := by ring
    rw [hsplit]
    have htri := abs_add_le (((a : ℝ) / (signS : ℝ)) * (signedVal cs b / (signS : ℝ) - y))
      (((a : ℝ) / (signS : ℝ) - x) * y)
    rw [abs_mul, abs_mul, abs_of_nonneg ha0] at htri
    have h1 : ((a : ℝ) / (signS : ℝ)) * |signedVal cs b / (signS : ℝ) - y| ≤
        eb / (signS : ℝ) := by
      calc ((a : ℝ) / (signS : ℝ)) * |signedVal cs b / (signS : ℝ) - y|
          ≤ 1 * (eb / (signS : ℝ)) := mul_le_mul haR hby (abs_nonneg _) zero_le_one
        _ = eb / (signS : ℝ) := one_mul _
    have h2 : |(a : ℝ) / (signS : ℝ) - x| * |y| ≤ ea / (signS : ℝ) := by
      have hea0 : 0 ≤ ea / (signS : ℝ) := (abs_nonneg _).trans hax
      calc |(a : ℝ) / (signS : ℝ) - x| * |y|
          ≤ (ea / (signS : ℝ)) * 1 := mul_le_mul hax hy1 (abs_nonneg _) hea0
        _ = ea / (signS : ℝ) := mul_one _
    have hsum : eb / (signS : ℝ) + ea / (signS : ℝ) = (ea + eb) / (signS : ℝ) := by ring
    linarith
  have hd := abs_le.mp hdiv
  have hp := abs_le.mp hprod
  have hsum : (ea + eb) / (signS : ℝ) + 1 / (signS : ℝ) = (ea + eb + 1) / (signS : ℝ) := by ring
  rw [abs_le]; constructor <;> linarith

/-- Cosine error bound for an unsigned absolute difference `|a - b|` approximating `x - y`. -/
theorem cosOnlyNat_diff_bounds {a b : ℕ} {x y ea eb : ℝ}
    (ha : a ≤ 10 ^ 6 * signSL) (hb : b ≤ 10 ^ 6 * signSL)
    (hax : |(a : ℝ) / (signSL : ℝ) - x| ≤ ea / (signS : ℝ))
    (hby : |(b : ℝ) / (signSL : ℝ) - y| ≤ eb / (signS : ℝ)) :
    let diff := if b ≤ a then a - b else b - a
    let p := cosOnlyNat diff
    |signedVal p.1 p.2 / (signS : ℝ) - Real.cos (x - y)| ≤ (369 + ea + eb) / (signS : ℝ) := by
  intro diff p
  have hdiff_le : diff ≤ 10 ^ 6 * signSL := by
    simp only [diff]; split_ifs <;> omega
  have hcos := cosOnlyNat_bounds hdiff_le
  have h1 := abs_le.mp hax
  have h2 := abs_le.mp hby
  have hlip : |Real.cos ((diff : ℝ) / (signSL : ℝ)) - Real.cos (x - y)| ≤
      (ea + eb) / (signS : ℝ) := by
    have hsum : ea / (signS : ℝ) + eb / (signS : ℝ) = (ea + eb) / (signS : ℝ) := by ring
    simp only [diff]
    split_ifs with hle
    · refine (abs_cos_sub_cos_le _ _).trans ?_
      rw [Nat.cast_sub hle, sub_div, abs_le]; constructor <;> linarith
    · rw [← Real.cos_neg (x - y), neg_sub]
      refine (abs_cos_sub_cos_le _ _).trans ?_
      rw [Nat.cast_sub (by omega : a ≤ b), sub_div, abs_le]; constructor <;> linarith
  have hc := abs_le.mp hcos
  have hl := abs_le.mp hlip
  have hsum : 369 / (signS : ℝ) + (ea + eb) / (signS : ℝ) =
      (369 + ea + eb) / (signS : ℝ) := by ring
  rw [abs_le]; constructor <;> linarith

/-- Signed `(cos, sin)` evaluation for a difference `a - b` in `signSL` fixed-point units. -/
def cosSinDiffNat (a b : ℕ) : Bool × ℕ × Bool × ℕ :=
  if b ≤ a then cosSinNat (a - b)
  else
    let p := cosSinNat (b - a)
    (p.1, p.2.1, !p.2.2.1, p.2.2.2)

/-- Evaluating `cosSinDiffNat` at equal arguments reduces to `cosSinNat 0`. -/
@[simp]
theorem cosSinDiffNat_self (a : ℕ) : cosSinDiffNat a a = cosSinNat 0 := by
  simp [cosSinDiffNat]

/-- Simultaneous cosine/sine error bounds for a signed difference `a - b` approximating `x - y`. -/
theorem cosSinNat_diff_bounds {a b : ℕ} {x y ea eb : ℝ}
    (ha : a ≤ 10 ^ 6 * signSL) (hb : b ≤ 10 ^ 6 * signSL)
    (hax : |(a : ℝ) / (signSL : ℝ) - x| ≤ ea / (signS : ℝ))
    (hby : |(b : ℝ) / (signSL : ℝ) - y| ≤ eb / (signS : ℝ)) :
    let q := cosSinDiffNat a b
    |signedVal q.1 q.2.1 / (signS : ℝ) - Real.cos (x - y)| ≤ (42 + ea + eb) / (signS : ℝ) ∧
      |signedVal q.2.2.1 q.2.2.2 / (signS : ℝ) - Real.sin (x - y)| ≤
        (42 + ea + eb) / (signS : ℝ) := by
  intro q
  have h1 := abs_le.mp hax
  have h2 := abs_le.mp hby
  have hsum : 42 / (signS : ℝ) + (ea + eb) / (signS : ℝ) = (42 + ea + eb) / (signS : ℝ) := by ring
  have hsum_ab : ea / (signS : ℝ) + eb / (signS : ℝ) = (ea + eb) / (signS : ℝ) := by ring
  simp only [q, cosSinDiffNat]
  split_ifs with hle
  · have hcs := cosSinNat_bounds (by omega : a - b ≤ 10 ^ 6 * signSL)
    have harg : |((a - b : ℕ) : ℝ) / (signSL : ℝ) - (x - y)| ≤ (ea + eb) / (signS : ℝ) := by
      rw [Nat.cast_sub hle, sub_div, abs_le]; constructor <;> linarith
    have hc_lip := (abs_cos_sub_cos_le _ _).trans harg
    have hs_lip := (abs_sin_sub_sin_le _ _).trans harg
    have h1c := abs_le.mp hcs.1; have h2c := abs_le.mp hc_lip
    have h1s := abs_le.mp hcs.2; have h2s := abs_le.mp hs_lip
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · have hcs := cosSinNat_bounds (by omega : b - a ≤ 10 ^ 6 * signSL)
    have harg : |((b - a : ℕ) : ℝ) / (signSL : ℝ) - (y - x)| ≤ (ea + eb) / (signS : ℝ) := by
      rw [Nat.cast_sub (by omega : a ≤ b), sub_div, abs_le]; constructor <;> linarith
    have hc_lip := (abs_cos_sub_cos_le _ _).trans harg
    have hs_lip := (abs_sin_sub_sin_le _ _).trans harg
    rw [← Real.cos_neg (y - x), neg_sub] at hc_lip
    have hsin_neg : Real.sin (x - y) = -Real.sin (y - x) := by
      rw [← Real.sin_neg (y - x), neg_sub]
    have h1c := abs_le.mp hcs.1; have h2c := abs_le.mp hc_lip
    have h1s := abs_le.mp hcs.2; have h2s := abs_le.mp hs_lip
    simp only [signedVal_not, neg_div, hsin_neg]
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-! ### 3. Soundness of `checkHorizInterval` and `checkHoriz16` -/

private lemma horiz_log9019_and_th2_bounds :
    let log9019L := logRatNat 9019 1
    let logXL := (log9019L - signLog2PiL) / 2
    let th2L := 9019 * (log9019L - signLog2PiL) - 9019 * signSL - 2 * signEigPiL
    signLog2PiL ≤ log9019L ∧
      |(logXL : ℝ) / (signSL : ℝ) - Real.log X9019| ≤ 234 / (signSL : ℝ) ∧
      7 * signSL ≤ 2 * logXL ∧
      |(th2L : ℝ) / (signSL : ℝ) - 2 * thetaMain 9019| ≤ 42 / (signS : ℝ) ∧
      th2L ≤ 10 ^ 6 * signSL := by
  intro log9019L logXL th2L
  have hSL : (0 : ℝ) < (signSL : ℝ) := by norm_num [signSL_def]
  have h9019 := abs_logRatNat_sub_log (p := 9019) (q := 1) (by norm_num) (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_one, div_one] at h9019
  have h2pi := abs_signLog2PiL_sub_log_two_pi
  have hX_log : Real.log X9019 = (Real.log 9019 - Real.log (2 * π)) / 2 := by
    rw [X9019_eq, Real.log_sqrt (by positivity), Real.log_div (by norm_num) (by positivity)]
  have hX_bd := X9019_bounds
  have hlogX_lo : (36 / 10 : ℝ) ≤ Real.log X9019 := by
    have he36 : Real.exp (36 / 10 : ℝ) ≤ 37 := by
      have h1 : Real.exp (36 / 10 : ℝ) ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
      have h36 : Real.exp (36 / 10 : ℝ) ≤ (272 / 100 : ℝ) ^ (36 / 10 : ℝ) := by
        have : Real.exp (36 / 10 : ℝ) = (Real.exp 1) ^ (36 / 10 : ℝ) := by
          rw [← Real.exp_mul, one_mul]
        rw [this]
        exact Real.rpow_le_rpow (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) (by norm_num)
      have hpow : ((272 / 100 : ℝ) ^ (36 / 10 : ℝ)) ^ (10 : ℕ) ≤ (37 : ℝ) ^ (10 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      have h10 : ((Real.exp (36 / 10 : ℝ)) ^ (10 : ℕ)) ≤ (37 : ℝ) ^ (10 : ℕ) :=
        (pow_le_pow_left₀ (Real.exp_pos _).le h36 10).trans hpow
      exact le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by norm_num) h10
    calc (36 / 10 : ℝ) = Real.log (Real.exp (36 / 10 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log X9019 := Real.log_le_log (Real.exp_pos _) (he36.trans hX_bd.1)
  have hlogX_hi : Real.log X9019 ≤ 4 := by
    have he4 : (38 : ℝ) ≤ Real.exp 4 := by
      have h27 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (38 : ℝ) ≤ (27 / 10 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h27 4
        _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
    calc Real.log X9019 ≤ Real.log (Real.exp 4) :=
          Real.log_le_log (by linarith [hX_bd.1]) (hX_bd.2.1.trans he4)
      _ = 4 := Real.log_exp 4
  have h9019' := abs_le.mp h9019
  have h2pi' := abs_le.mp h2pi
  have h465_eq : (400 : ℝ) / (signSL : ℝ) + 65 / (signSL : ℝ) = 465 / (signSL : ℝ) := by ring
  have h465_lt : (465 : ℝ) / (signSL : ℝ) < 1 / 100 := by norm_num [signSL_def]
  have hdiff_err : |((log9019L : ℝ) - (signLog2PiL : ℝ)) / (signSL : ℝ) -
      2 * Real.log X9019| ≤ 465 / (signSL : ℝ) := by
    rw [hX_log, sub_div, abs_le]; constructor <;> linarith
  have hge_2pi : signLog2PiL ≤ log9019L := by
    have h1 := (abs_le.mp hdiff_err).1
    have hpos : (0 : ℝ) ≤ ((log9019L : ℝ) - (signLog2PiL : ℝ)) / (signSL : ℝ) := by linarith
    have hR : (signLog2PiL : ℝ) ≤ (log9019L : ℝ) := by
      have := mul_nonneg hpos hSL.le
      rw [div_mul_cancel₀ _ hSL.ne'] at this; linarith
    exact_mod_cast hR
  have hlogXL_err : |(logXL : ℝ) / (signSL : ℝ) - Real.log X9019| ≤ 234 / (signSL : ℝ) := by
    have hle := natDiv_real_le (log9019L - signLog2PiL) 2
    have hgt := natDiv_real_gt (log9019L - signLog2PiL) (b := 2) (by norm_num)
    rw [Nat.cast_sub hge_2pi, Nat.cast_ofNat] at hle hgt
    have hhi : (logXL : ℝ) / (signSL : ℝ) ≤
        ((log9019L : ℝ) - (signLog2PiL : ℝ)) / (signSL : ℝ) / 2 := by
      rw [div_right_comm]; exact div_le_div_of_nonneg_right hle hSL.le
    have hlo : ((log9019L : ℝ) - (signLog2PiL : ℝ)) / (signSL : ℝ) / 2 - 1 / (signSL : ℝ) ≤
        (logXL : ℝ) / (signSL : ℝ) := by
      rw [div_right_comm, ← sub_div]; exact div_le_div_of_nonneg_right hgt.le hSL.le
    have hd := abs_le.mp hdiff_err
    have h234 : (465 : ℝ) / (signSL : ℝ) / 2 + 1 / (signSL : ℝ) ≤ 234 / (signSL : ℝ) := by
      norm_num [signSL_def]
    have h234' : (465 : ℝ) / (signSL : ℝ) / 2 ≤ 234 / (signSL : ℝ) := by norm_num [signSL_def]
    rw [abs_le]; constructor <;> linarith
  have h2logX_ge : 7 * signSL ≤ 2 * logXL := by
    have h1 := (abs_le.mp hlogXL_err).1
    have h234 : (234 : ℝ) / (signSL : ℝ) < 1 / 100 := by norm_num [signSL_def]
    have hR : (7 : ℝ) ≤ 2 * ((logXL : ℝ) / (signSL : ℝ)) := by linarith
    have hR' : (7 * signSL : ℕ) ≤ ((2 * logXL : ℕ) : ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_right hR hSL.le
      rw [mul_assoc, div_mul_cancel₀ _ hSL.ne'] at this; linarith
    exact_mod_cast hR'
  have hge_th : 9019 * signSL + 2 * signEigPiL ≤ 9019 * (log9019L - signLog2PiL) := by
    have heig := abs_le.mp abs_signEigPiL_sub_pi_div_eight
    have hd := (abs_le.mp hdiff_err).1
    have hpi := Real.pi_lt_d20
    have h1SL : (1 : ℝ) / (signSL : ℝ) < 1 := by norm_num [signSL_def]
    have hR : (9019 : ℝ) + 2 * ((signEigPiL : ℝ) / (signSL : ℝ)) ≤
        9019 * (((log9019L : ℝ) - (signLog2PiL : ℝ)) / (signSL : ℝ)) := by linarith
    have hR' : ((9019 * signSL + 2 * signEigPiL : ℕ) : ℝ) ≤
        ((9019 * (log9019L - signLog2PiL) : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hge_2pi]
      have := mul_le_mul_of_nonneg_right hR hSL.le
      have e1 : (9019 + 2 * ((signEigPiL : ℝ) / (signSL : ℝ))) * (signSL : ℝ) =
          9019 * (signSL : ℝ) + 2 * (signEigPiL : ℝ) := by field_simp [hSL.ne']
      have e2 : 9019 * (((log9019L : ℝ) - (signLog2PiL : ℝ)) / (signSL : ℝ)) * (signSL : ℝ) =
          9019 * ((log9019L : ℝ) - (signLog2PiL : ℝ)) := by field_simp [hSL.ne']
      push_cast; linarith
    exact_mod_cast hR'
  have hth2_err : |(th2L : ℝ) / (signSL : ℝ) - 2 * thetaMain 9019| ≤ 42 / (signS : ℝ) := by
    have hth_cast : (th2L : ℝ) / (signSL : ℝ) =
        9019 * (((log9019L : ℝ) - (signLog2PiL : ℝ)) / (signSL : ℝ)) - 9019 -
          2 * ((signEigPiL : ℝ) / (signSL : ℝ)) := by
      have hsub1 : 9019 * signSL ≤ 9019 * (log9019L - signLog2PiL) := by omega
      have hsub2 : 2 * signEigPiL ≤ 9019 * (log9019L - signLog2PiL) - 9019 * signSL := by omega
      simp only [th2L]
      rw [Nat.cast_sub hsub2, Nat.cast_sub hsub1, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub hge_2pi]
      push_cast; field_simp [hSL.ne']
    have hth_true : 2 * thetaMain 9019 = 9019 * (2 * Real.log X9019) - 9019 - 2 * (π / 8) := by
      rw [thetaMain_eq, hX_log, Real.log_div (by norm_num) (by positivity)]; ring
    have hd := abs_le.mp hdiff_err
    have heig := abs_le.mp abs_signEigPiL_sub_pi_div_eight
    have h42 : 9019 * (465 / (signSL : ℝ)) + 2 * (1 / (signSL : ℝ)) ≤ 42 / (signS : ℝ) := by
      norm_num [signSL_def, signS_def]
    rw [hth_cast, hth_true, abs_le]; constructor <;> linarith
  have hth2_le : th2L ≤ 10 ^ 6 * signSL := by
    have h1 := (abs_le.mp hth2_err).2
    have h42 : (42 : ℝ) / (signS : ℝ) < 1 := by norm_num [signS_def]
    have hpi := Real.pi_pos
    have hth_ub : 2 * thetaMain 9019 ≤ 90000 := by
      rw [thetaMain_eq, Real.log_div (by norm_num) (by positivity)]
      have : Real.log 9019 - Real.log (2 * π) = 2 * Real.log X9019 := by linarith
      linarith
    have hR : (th2L : ℝ) ≤ ((10 ^ 6 * signSL : ℕ) : ℝ) := by
      have hle : (th2L : ℝ) / (signSL : ℝ) ≤ ((10 ^ 6 : ℕ) : ℝ) := by push_cast; linarith
      rw [Nat.cast_mul]; exact (div_le_iff₀ hSL).mp hle
    exact_mod_cast hR
  exact ⟨hge_2pi, hlogXL_err, h2logX_ge, hth2_err, hth2_le⟩

private lemma exp_neg_lip {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  have hord : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Real.exp (-a) - Real.exp (-b) ≤ b - a := by
    intro a b ha hab
    have hfac : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    rw [hfac]
    have hle1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hone : 1 - Real.exp (-(b - a)) ≤ b - a := by linarith [Real.add_one_le_exp (-(b - a))]
    nlinarith [Real.exp_pos (-a)]
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonneg (by linarith [Real.exp_le_exp.mpr (neg_le_neg huv)]),
      abs_of_nonpos (by linarith), neg_sub]
    exact hord u v hu huv
  · rw [abs_of_nonpos (by linarith [Real.exp_le_exp.mpr (neg_le_neg hvu)]),
      abs_of_nonneg (by linarith), neg_sub]
    exact hord v u hv hvu

private lemma horiz_w0_ang_bounds {n lk : ℕ} (hn75 : n < 75)
    (hlk_err : |(lk : ℝ) / (signSL : ℝ) - Real.log ((n : ℝ) + 1)| ≤ 400 / (signSL : ℝ)) :
    let kn := n + 1
    let uS := (signTwoPiL * (kn * kn)) / (9019 * signSPerL)
    let w0 := (signS * signS ^ 4) / (signS ^ 4 + uS ^ 4)
    let angK := 9019 * lk
    let k : ℝ := (n : ℝ) + 1
    let w : ℝ := ratWeight0 8 (Real.log (X9019 / k))
    w0 ≤ signS ∧ |(w0 : ℝ) / (signS : ℝ) - w| ≤ 9 / (signS : ℝ) ∧ |w| ≤ 1 ∧
      lk ≤ 5 * signSL ∧ angK ≤ 10 ^ 6 * signSL ∧
      |(angK : ℝ) / (signSL : ℝ) - 9019 * Real.log k| ≤ 37 / (signS : ℝ) := by
  intro kn uS w0 angK k w
  have hS : (0 : ℝ) < (signS : ℝ) := by norm_num [signS_def]
  have hSL : (0 : ℝ) < (signSL : ℝ) := by norm_num [signSL_def]
  have hX_bd := X9019_bounds
  have hX_pos : 0 < X9019 := by linarith [hX_bd.1]
  have hX_sq : X9019 ^ 2 = (9019 : ℝ) / (2 * π) := by
    rw [X9019_eq, Real.sq_sqrt (by positivity)]
  have hk_cast : (kn : ℝ) = k := by simp [kn, k]
  have hk_pos : 0 < k := by positivity
  have hk_le75 : k ≤ 75 := by
    have : (n : ℝ) ≤ 74 := by exact_mod_cast (by omega : n ≤ 74)
    simp only [k]; linarith
  have hlogk_hi : Real.log k ≤ 45 / 10 := by
    have h75 : k ≤ Real.exp (45 / 10 : ℝ) := by
      have h27 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h1 : (75 : ℝ) ≤ (27 / 10 : ℝ) ^ 4 * (27 / 10 : ℝ) ^ (1 / 2 : ℝ) := by
        have hsq : (16 / 10 : ℝ) ≤ (27 / 10 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        calc (75 : ℝ) ≤ (27 / 10 : ℝ) ^ 4 * (16 / 10 : ℝ) := by norm_num
          _ ≤ (27 / 10 : ℝ) ^ 4 * (27 / 10 : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hsq (by norm_num)
      have h2 : (27 / 10 : ℝ) ^ 4 * (27 / 10 : ℝ) ^ (1 / 2 : ℝ) ≤ Real.exp (45 / 10 : ℝ) := by
        have ha : (27 / 10 : ℝ) ^ 4 ≤ Real.exp 4 := by
          calc (27 / 10 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h27 4
            _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
        have hb : (27 / 10 : ℝ) ^ (1 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
          rw [show Real.exp (1 / 2 : ℝ) = (Real.exp 1) ^ (1 / 2 : ℝ) by
            rw [← Real.exp_mul, one_mul]]
          exact Real.rpow_le_rpow (by norm_num) h27 (by norm_num)
        calc (27 / 10 : ℝ) ^ 4 * (27 / 10 : ℝ) ^ (1 / 2 : ℝ)
            ≤ Real.exp 4 * Real.exp (1 / 2 : ℝ) :=
              mul_le_mul ha hb (by positivity) (by positivity)
          _ = Real.exp (45 / 10 : ℝ) := by rw [← Real.exp_add]; norm_num
      linarith
    calc Real.log k ≤ Real.log (Real.exp (45 / 10 : ℝ)) := Real.log_le_log hk_pos h75
      _ = 45 / 10 := Real.log_exp _
  have hlk_le : lk ≤ 5 * signSL := by
    have h1 := (abs_le.mp hlk_err).2
    have h400 : (400 : ℝ) / (signSL : ℝ) < 1 / 2 := by norm_num [signSL_def]
    have hR : (lk : ℝ) ≤ ((5 * signSL : ℕ) : ℝ) := by
      push_cast; exact (div_le_iff₀ hSL).mp (by linarith)
    exact_mod_cast hR
  set u : ℝ := 2 * π * k ^ 2 / 9019
  have hu_nn : 0 ≤ u := by positivity
  have hw_eq : w = 1 / (1 + u ^ 4) := by
    simp only [w]; rw [ratWeight0_eq]
    congr 2
    have h1 : Real.exp (-8 * Real.log (X9019 / k)) = (X9019 / k) ^ (-8 : ℝ) := by
      rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring
    rw [h1, Real.rpow_neg (by positivity), show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, div_pow, inv_div]
    have h2 : k ^ 8 / X9019 ^ 8 = (k ^ 2 / X9019 ^ 2) ^ 4 := by ring
    rw [h2, hX_sq]; congr 1; simp only [u]; field_simp [Real.pi_pos.ne']
  have hw_le1 : |w| ≤ 1 := by
    rw [hw_eq, abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by linarith [pow_nonneg hu_nn 4]) (by positivity)
  have huS_err : |(uS : ℝ) / (signS : ℝ) - u| ≤ 2 / (signS : ℝ) := by
    have hle := natDiv_real_le (signTwoPiL * (kn * kn)) (9019 * signSPerL)
    have hgt := natDiv_real_gt (signTwoPiL * (kn * kn)) (b := 9019 * signSPerL)
      (by norm_num [signSPerL_def])
    have hSL_eq : (signSL : ℝ) = (signSPerL : ℝ) * (signS : ℝ) := by
      norm_num [signSL_def, signS_def, signSPerL_def]
    have hrat : ((signTwoPiL * (kn * kn) : ℕ) : ℝ) / ((9019 * signSPerL : ℕ) : ℝ) /
        (signS : ℝ) = ((signTwoPiL : ℝ) / (signSL : ℝ)) * k ^ 2 / 9019 := by
      rw [Nat.cast_mul, Nat.cast_mul, hk_cast, Nat.cast_mul, hSL_eq]; push_cast; ring
    have hhi : (uS : ℝ) / (signS : ℝ) ≤ ((signTwoPiL : ℝ) / (signSL : ℝ)) * k ^ 2 / 9019 := by
      rw [← hrat]; exact div_le_div_of_nonneg_right hle hS.le
    have hlo : ((signTwoPiL : ℝ) / (signSL : ℝ)) * k ^ 2 / 9019 - 1 / (signS : ℝ) ≤
        (uS : ℝ) / (signS : ℝ) := by
      rw [← hrat, ← sub_div]; exact div_le_div_of_nonneg_right hgt.le hS.le
    have hk2_le : k ^ 2 / 9019 ≤ 1 := by
      rw [div_le_one (by norm_num)]
      calc k ^ 2 ≤ (75 : ℝ) ^ 2 := pow_le_pow_left₀ hk_pos.le hk_le75 2
        _ ≤ 9019 := by norm_num
    have hk2_nn : 0 ≤ k ^ 2 / 9019 := by positivity
    have hprod_err : |((signTwoPiL : ℝ) / (signSL : ℝ) - 2 * π) * (k ^ 2 / 9019)| ≤
        1 / (signS : ℝ) := by
      rw [abs_mul, abs_of_nonneg hk2_nn]
      calc |(signTwoPiL : ℝ) / (signSL : ℝ) - 2 * π| * (k ^ 2 / 9019)
          ≤ (1 / (5 * (signSL : ℝ))) * 1 :=
            mul_le_mul abs_signTwoPiL_sub_two_pi hk2_le hk2_nn (by positivity)
        _ ≤ 1 / (signS : ℝ) := by norm_num [signSL_def, signS_def]
    have hp := abs_le.mp hprod_err
    have h2S : (1 : ℝ) / (signS : ℝ) + 1 / (signS : ℝ) = 2 / (signS : ℝ) := by ring
    have h1S : (1 : ℝ) / (signS : ℝ) ≤ 2 / (signS : ℝ) := by norm_num [signS_def]
    have hu_rew : ((signTwoPiL : ℝ) / (signSL : ℝ) - 2 * π) * (k ^ 2 / 9019) =
        ((signTwoPiL : ℝ) / (signSL : ℝ)) * k ^ 2 / 9019 - u := by simp only [u]; ring
    rw [hu_rew] at hp
    rw [abs_le]; constructor <;> linarith
  have hw0_le : w0 ≤ signS := by
    refine Nat.div_le_of_le_mul ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_right signS (Nat.le_add_right _ _)
  have hw0_err : |(w0 : ℝ) / (signS : ℝ) - w| ≤ 9 / (signS : ℝ) := by
    rw [hw_eq]
    have h1 := w0_nat_err (m := 4) hu_nn huS_err
    have h9 : (((4 : ℕ) : ℝ) * 2 + 1) / (signS : ℝ) = 9 / (signS : ℝ) := by push_cast; ring
    rwa [h9] at h1
  have hangK_le : angK ≤ 10 ^ 6 * signSL := by
    have : 9019 * lk ≤ 9019 * (5 * signSL) := Nat.mul_le_mul_left 9019 hlk_le
    omega
  have hangK_err : |(angK : ℝ) / (signSL : ℝ) - 9019 * Real.log k| ≤ 37 / (signS : ℝ) := by
    have h1 : (angK : ℝ) / (signSL : ℝ) - 9019 * Real.log k =
        9019 * ((lk : ℝ) / (signSL : ℝ) - Real.log k) := by
      simp only [angK, Nat.cast_mul, Nat.cast_ofNat]; ring
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9019)]
    calc 9019 * |(lk : ℝ) / (signSL : ℝ) - Real.log k|
        ≤ 9019 * (400 / (signSL : ℝ)) := by linarith [hlk_err]
      _ ≤ 37 / (signS : ℝ) := by norm_num [signSL_def, signS_def]
  exact ⟨hw0_le, hw0_err, hw_le1, hlk_le, hangK_le, hangK_err⟩

private lemma horiz_term1_err {a32 b32 n lk w0 angK : ℕ} {w : ℝ}
    (ha_lo : 16 ≤ a32) (ha_hi : a32 ≤ 64) (hb_lo : 16 ≤ b32) (hb_hi : b32 ≤ 64)
    (hlk_err : |(lk : ℝ) / (signSL : ℝ) - Real.log ((n : ℝ) + 1)| ≤ 400 / (signSL : ℝ))
    (hw0_le : w0 ≤ signS) (hw0_err : |(w0 : ℝ) / (signS : ℝ) - w| ≤ 9 / (signS : ℝ))
    (hw_le1 : |w| ≤ 1) (hangK_le : angK ≤ 10 ^ 6 * signSL)
    (hangK_err : |(angK : ℝ) / (signSL : ℝ) - 9019 * Real.log ((n : ℝ) + 1)| ≤ 37 / (signS : ℝ)) :
    let cs1 := (cosOnlyNat angK).1
    let ca1 := (cosOnlyNat angK).2
    let wcAbs := (w0 * ca1) / signS
    let exp1 := if cs1 then expNegNat ((b32 * lk) / 32) else expNegNat ((a32 * lk) / 32)
    let a : ℝ := (a32 : ℝ) / 32
    let b : ℝ := (b32 : ℝ) / 32
    let k : ℝ := (n : ℝ) + 1
    let wc : ℝ := w * Real.cos (9019 * Real.log k)
    |signedVal cs1 (exp1 * wcAbs) / (signS : ℝ) ^ 2 -
      (if 0 ≤ wc then k ^ (-b) else k ^ (-a)) * wc| ≤ 468 / (signS : ℝ) := by
  intro cs1 ca1 wcAbs exp1 a b k wc
  have hS : (0 : ℝ) < (signS : ℝ) := by norm_num [signS_def]
  have hSL : (0 : ℝ) < (signSL : ℝ) := by norm_num [signSL_def]
  have hk_pos : 0 < k := by positivity
  have hk_ge1 : 1 ≤ k := by simp [k]
  have hcos1_err : |signedVal cs1 ca1 / (signS : ℝ) - Real.cos (9019 * Real.log k)| ≤
      406 / (signS : ℝ) := by
    have h1 := cosOnlyNat_bounds hangK_le
    have h2 := (abs_cos_sub_cos_le _ _).trans hangK_err
    have h1' := abs_le.mp h1; have h2' := abs_le.mp h2
    have h406 : (369 : ℝ) / (signS : ℝ) + 37 / (signS : ℝ) = 406 / (signS : ℝ) := by ring
    rw [abs_le]; constructor <;> linarith
  have hwc_err : |signedVal cs1 wcAbs / (signS : ℝ) - wc| ≤ 416 / (signS : ℝ) := by
    have h1 := abs_signed_mul_div_sub_le hw0_le hw0_err hcos1_err (Real.abs_cos_le_one _)
    have h416 : ((9 : ℝ) + 406 + 1) / (signS : ℝ) = 416 / (signS : ℝ) := by ring
    rwa [h416] at h1
  have hwcAbs_le : |signedVal cs1 wcAbs / (signS : ℝ)| ≤ 2 := by
    have hwc_le1 : |wc| ≤ 1 := by
      simp only [wc, abs_mul]
      calc |w| * |Real.cos (9019 * Real.log k)|
          ≤ 1 * 1 := mul_le_mul hw_le1 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h416 : (416 : ℝ) / (signS : ℝ) ≤ 1 := by norm_num [signS_def]
    have h1 := abs_le.mp hwc_err; have h2 := abs_le.mp hwc_le1
    rw [abs_le]; constructor <;> linarith
  have hexp1_s : ∀ s32 : ℕ, 16 ≤ s32 → s32 ≤ 64 →
      |(expNegNat ((s32 * lk) / 32) : ℝ) / (signS : ℝ) - k ^ (-((s32 : ℝ) / 32))| ≤
        26 / (signS : ℝ) := by
    intro s32 hs1 hs2
    have h1 := abs_expNegNat_sub_exp ((s32 * lk) / 32)
    have hle := natDiv_real_le (s32 * lk) 32
    have hgt := natDiv_real_gt (s32 * lk) (b := 32) (by norm_num)
    have harg : |(((s32 * lk) / 32 : ℕ) : ℝ) / (signSL : ℝ) -
        ((s32 : ℝ) / 32) * Real.log k| ≤ 1 / (signS : ℝ) := by
      have hhi : (((s32 * lk) / 32 : ℕ) : ℝ) / (signSL : ℝ) ≤
          ((s32 : ℝ) / 32) * ((lk : ℝ) / (signSL : ℝ)) := by
        have h := div_le_div_of_nonneg_right hle hSL.le
        have hr : ((s32 * lk : ℕ) : ℝ) / 32 / (signSL : ℝ) =
            ((s32 : ℝ) / 32) * ((lk : ℝ) / (signSL : ℝ)) := by push_cast; ring
        linarith
      have hlo : ((s32 : ℝ) / 32) * ((lk : ℝ) / (signSL : ℝ)) - 1 / (signSL : ℝ) ≤
          (((s32 * lk) / 32 : ℕ) : ℝ) / (signSL : ℝ) := by
        have h := div_le_div_of_nonneg_right hgt.le hSL.le
        have hr : (((s32 * lk : ℕ) : ℝ) / 32 - 1) / (signSL : ℝ) =
            ((s32 : ℝ) / 32) * ((lk : ℝ) / (signSL : ℝ)) - 1 / (signSL : ℝ) := by push_cast; ring
        linarith
      have hsR : (s32 : ℝ) / 32 ≤ 2 := by
        have : (s32 : ℝ) ≤ 64 := by exact_mod_cast hs2
        linarith
      have hm : |((s32 : ℝ) / 32) * ((lk : ℝ) / (signSL : ℝ) - Real.log k)| ≤
          800 / (signSL : ℝ) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s32 : ℝ) / 32)]
        calc ((s32 : ℝ) / 32) * |(lk : ℝ) / (signSL : ℝ) - Real.log k|
            ≤ 2 * (400 / (signSL : ℝ)) :=
              mul_le_mul hsR hlk_err (abs_nonneg _) (by norm_num)
          _ = 800 / (signSL : ℝ) := by ring
      have hm' := abs_le.mp hm; rw [mul_sub] at hm'
      have h801 : (800 : ℝ) / (signSL : ℝ) + 1 / (signSL : ℝ) ≤ 1 / (signS : ℝ) := by
        norm_num [signSL_def, signS_def]
      have h800 : (800 : ℝ) / (signSL : ℝ) ≤ 1 / (signS : ℝ) := by norm_num [signSL_def, signS_def]
      rw [abs_le]; constructor <;> linarith
    have hrpow : k ^ (-((s32 : ℝ) / 32)) = Real.exp (-(((s32 : ℝ) / 32) * Real.log k)) := by
      rw [Real.rpow_def_of_pos hk_pos]; congr 1; ring
    have hpos_arg : 0 ≤ ((s32 : ℝ) / 32) * Real.log k :=
      mul_nonneg (by positivity) (Real.log_nonneg hk_ge1)
    have hlip := (exp_neg_lip (by positivity) hpos_arg).trans harg
    rw [neg_div] at h1
    rw [hrpow]
    have h1' := abs_le.mp h1; have h2' := abs_le.mp hlip
    have h26 : (25 : ℝ) / (signS : ℝ) + 1 / (signS : ℝ) = 26 / (signS : ℝ) := by ring
    rw [abs_le]; constructor <;> linarith
  have hexp1_err : |(exp1 : ℝ) / (signS : ℝ) - (if cs1 then k ^ (-b) else k ^ (-a))| ≤
      26 / (signS : ℝ) := by
    cases hcs1 : cs1 <;> simp only [exp1, hcs1, ↓reduceIte, Bool.false_eq_true]
    · exact hexp1_s a32 ha_lo ha_hi
    · exact hexp1_s b32 hb_lo hb_hi
  have hmul_eq : signedVal cs1 (exp1 * wcAbs) / (signS : ℝ) ^ 2 =
      ((exp1 : ℝ) / (signS : ℝ)) * (signedVal cs1 wcAbs / (signS : ℝ)) := by
    cases cs1 <;> simp [Nat.cast_mul] <;> ring
  rw [hmul_eq]
  have hsw := if_bool_mul_signedVal_eq cs1 wcAbs (k ^ (-b)) (k ^ (-a)) (signS : ℝ) hS
  have hkb_le : k ^ (-b) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hk_ge1 (neg_nonpos.mpr (by positivity))
  have hka_le : k ^ (-a) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hk_ge1 (neg_nonpos.mpr (by positivity))
  have hpw := (abs_piecewise_mul_sub_le (Real.rpow_nonneg hk_pos.le _) hkb_le
    (Real.rpow_nonneg hk_pos.le _) hka_le (x := signedVal cs1 wcAbs / (signS : ℝ))
    (y := wc)).trans hwc_err
  have hdiff1 : |((exp1 : ℝ) / (signS : ℝ)) * (signedVal cs1 wcAbs / (signS : ℝ)) -
      (if cs1 then k ^ (-b) else k ^ (-a)) * (signedVal cs1 wcAbs / (signS : ℝ))| ≤
      52 / (signS : ℝ) := by
    rw [← sub_mul, abs_mul]
    calc |(exp1 : ℝ) / (signS : ℝ) - (if cs1 then k ^ (-b) else k ^ (-a))| *
          |signedVal cs1 wcAbs / (signS : ℝ)|
        ≤ (26 / (signS : ℝ)) * 2 :=
          mul_le_mul hexp1_err hwcAbs_le (abs_nonneg _) (by positivity)
      _ = 52 / (signS : ℝ) := by ring
  rw [hsw] at hdiff1
  have h1 := abs_le.mp hdiff1; have h2 := abs_le.mp hpw
  have h468 : (52 : ℝ) / (signS : ℝ) + 416 / (signS : ℝ) = 468 / (signS : ℝ) := by ring
  rw [abs_le]; constructor <;> linarith

private lemma horiz_term2_err {a32 b32 logXL th2L n lk w0 angK : ℕ} {w : ℝ}
    (ha_lo : 16 ≤ a32) (ha_hi : a32 ≤ 64) (hb_lo : 16 ≤ b32) (hb_hi : b32 ≤ 64)
    (hn75 : n < 75)
    (hlogXL_err : |(logXL : ℝ) / (signSL : ℝ) - Real.log X9019| ≤ 234 / (signSL : ℝ))
    (h2logX_ge : 7 * signSL ≤ 2 * logXL)
    (hth2_err : |(th2L : ℝ) / (signSL : ℝ) - 2 * thetaMain 9019| ≤ 42 / (signS : ℝ))
    (hth2_le : th2L ≤ 10 ^ 6 * signSL)
    (hlk_err : |(lk : ℝ) / (signSL : ℝ) - Real.log ((n : ℝ) + 1)| ≤ 400 / (signSL : ℝ))
    (hlk_le : lk ≤ 5 * signSL)
    (hw0_le : w0 ≤ signS) (hw0_err : |(w0 : ℝ) / (signS : ℝ) - w| ≤ 9 / (signS : ℝ))
    (hw_le1 : |w| ≤ 1) (hangK_le : angK ≤ 10 ^ 6 * signSL)
    (hangK_err : |(angK : ℝ) / (signSL : ℝ) - 9019 * Real.log ((n : ℝ) + 1)| ≤ 37 / (signS : ℝ)) :
    let diff2 := if angK ≤ th2L then th2L - angK else angK - th2L
    let cs2 := (cosOnlyNat diff2).1
    let ca2 := (cosOnlyNat diff2).2
    let wdAbs := (w0 * ca2) / signS
    let s32 := if cs2 then b32 else a32
    let pExp := (2 * s32 - 32) * logXL
    let y2L :=
      if s32 ≤ 32 then (pExp + (32 - s32) * lk) / 32 else (pExp - (s32 - 32) * lk) / 32
    let exp2 := expNegNat y2L
    let a : ℝ := (a32 : ℝ) / 32
    let b : ℝ := (b32 : ℝ) / 32
    let k : ℝ := (n : ℝ) + 1
    let wd : ℝ := w * Real.cos (2 * thetaMain 9019 - 9019 * Real.log k)
    |signedVal cs2 (exp2 * wdAbs) / (signS : ℝ) ^ 2 -
      (if 0 ≤ wd then X9019 ^ (1 - 2 * b) * k ^ (b - 1)
       else X9019 ^ (1 - 2 * a) * k ^ (a - 1)) * wd| ≤ 510 / (signS : ℝ) := by
  intro diff2 cs2 ca2 wdAbs s32 pExp y2L exp2 a b k wd
  have hS : (0 : ℝ) < (signS : ℝ) := by norm_num [signS_def]
  have hSL : (0 : ℝ) < (signSL : ℝ) := by norm_num [signSL_def]
  have hX_bd := X9019_bounds
  have hX_pos : 0 < X9019 := by linarith [hX_bd.1]
  have hk_pos : 0 < k := by positivity
  have hk_ge1 : 1 ≤ k := by simp [k]
  have hk_le75 : k ≤ 75 := by
    have : (n : ℝ) ≤ 74 := by exact_mod_cast (by omega : n ≤ 74)
    simp only [k]; linarith
  have hcos2_err : |signedVal cs2 ca2 / (signS : ℝ) -
      Real.cos (2 * thetaMain 9019 - 9019 * Real.log k)| ≤ 448 / (signS : ℝ) := by
    have h1 := cosOnlyNat_diff_bounds hth2_le hangK_le hth2_err hangK_err
    have h448 : ((369 : ℝ) + 42 + 37) / (signS : ℝ) = 448 / (signS : ℝ) := by ring
    rwa [h448] at h1
  have hwd_err : |signedVal cs2 wdAbs / (signS : ℝ) - wd| ≤ 458 / (signS : ℝ) := by
    have h1 := abs_signed_mul_div_sub_le hw0_le hw0_err hcos2_err (Real.abs_cos_le_one _)
    have h458 : ((9 : ℝ) + 448 + 1) / (signS : ℝ) = 458 / (signS : ℝ) := by ring
    rwa [h458] at h1
  have hwdAbs_le : |signedVal cs2 wdAbs / (signS : ℝ)| ≤ 2 := by
    have hwd_le1 : |wd| ≤ 1 := by
      simp only [wd, abs_mul]
      calc |w| * |Real.cos (2 * thetaMain 9019 - 9019 * Real.log k)|
          ≤ 1 * 1 := mul_le_mul hw_le1 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h458 : (458 : ℝ) / (signS : ℝ) ≤ 1 := by norm_num [signS_def]
    have h1 := abs_le.mp hwd_err; have h2 := abs_le.mp hwd_le1
    rw [abs_le]; constructor <;> linarith
  have hexp2_s : ∀ s32' : ℕ, 16 ≤ s32' → s32' ≤ 64 →
      let s : ℝ := (s32' : ℝ) / 32
      let pExp' := (2 * s32' - 32) * logXL
      let y2L' := if s32' ≤ 32 then (pExp' + (32 - s32') * lk) / 32
        else (pExp' - (s32' - 32) * lk) / 32
      |(expNegNat y2L' : ℝ) / (signS : ℝ) - X9019 ^ (1 - 2 * s) * k ^ (s - 1)| ≤
        26 / (signS : ℝ) ∧ 0 ≤ X9019 ^ (1 - 2 * s) * k ^ (s - 1) ∧
        X9019 ^ (1 - 2 * s) * k ^ (s - 1) ≤ 1 := by
    intro s32' hs1 hs2 s pExp' y2L'
    set z : ℝ := (2 * s - 1) * Real.log X9019 + (1 - s) * Real.log k
    have hz_nn : 0 ≤ z := by
      have hlogX_ge : Real.log k ≤ 2 * Real.log X9019 := by
        rw [show (2 : ℝ) * Real.log X9019 = Real.log (X9019 ^ 2) by rw [Real.log_pow]; norm_num]
        exact Real.log_le_log hk_pos (by linarith [hX_bd.2.2])
      have hlogk_nn : 0 ≤ Real.log k := Real.log_nonneg hk_ge1
      have h2s_ge : 0 ≤ 2 * s - 1 := by
        have : (16 : ℝ) ≤ (s32' : ℝ) := by exact_mod_cast hs1
        simp only [s]; linarith
      by_cases hs32 : s32' ≤ 32
      · have h1ms : 0 ≤ 1 - s := by
          have : (s32' : ℝ) ≤ 32 := by exact_mod_cast hs32
          simp only [s]; linarith
        have hlogX_nn : 0 ≤ Real.log X9019 := by linarith
        simp only [z]; positivity
      · have hs_ge1 : 0 ≤ s - 1 := by
          have : (32 : ℝ) ≤ (s32' : ℝ) := by exact_mod_cast (by omega : 32 ≤ s32')
          simp only [s]; linarith
        have hsplit : z = (2 * Real.log X9019 - Real.log k) * (s - 1) + Real.log X9019 := by
          simp only [z]; ring
        have hlogX_nn : 0 ≤ Real.log X9019 := by linarith
        rw [hsplit]; exact add_nonneg (mul_nonneg (by linarith) hs_ge1) hlogX_nn
    have hpow_eq : X9019 ^ (1 - 2 * s) * k ^ (s - 1) = Real.exp (-z) := by
      rw [Real.rpow_def_of_pos hX_pos, Real.rpow_def_of_pos hk_pos, ← Real.exp_add]
      congr 1; simp only [z]; ring
    have hpow_le1 : X9019 ^ (1 - 2 * s) * k ^ (s - 1) ≤ 1 := by
      rw [hpow_eq]; exact Real.exp_le_one_iff.mpr (by linarith)
    have harg : |(y2L' : ℝ) / (signSL : ℝ) - z| ≤ 1 / (signS : ℝ) := by
      have hnum_err : ∀ (num : ℕ),
          (num : ℝ) / 32 / (signSL : ℝ) =
            (2 * s - 1) * ((logXL : ℝ) / (signSL : ℝ)) +
              (1 - s) * ((lk : ℝ) / (signSL : ℝ)) →
          |((num / 32 : ℕ) : ℝ) / (signSL : ℝ) - z| ≤ 1 / (signS : ℝ) := by
        intro num hnum_eq
        have hle := natDiv_real_le num 32
        have hgt := natDiv_real_gt num (b := 32) (by norm_num)
        have hhi : ((num / 32 : ℕ) : ℝ) / (signSL : ℝ) ≤
            (2 * s - 1) * ((logXL : ℝ) / (signSL : ℝ)) +
              (1 - s) * ((lk : ℝ) / (signSL : ℝ)) := by
          rw [← hnum_eq]; exact div_le_div_of_nonneg_right hle hSL.le
        have hlo : (2 * s - 1) * ((logXL : ℝ) / (signSL : ℝ)) +
              (1 - s) * ((lk : ℝ) / (signSL : ℝ)) - 1 / (signSL : ℝ) ≤
            ((num / 32 : ℕ) : ℝ) / (signSL : ℝ) := by
          rw [← hnum_eq, ← sub_div]; exact div_le_div_of_nonneg_right hgt.le hSL.le
        have hs_lo : (1 / 2 : ℝ) ≤ s := by
          have : (16 : ℝ) ≤ (s32' : ℝ) := by exact_mod_cast hs1
          simp only [s]; linarith
        have hs_hi : s ≤ 2 := by
          have : (s32' : ℝ) ≤ 64 := by exact_mod_cast hs2
          simp only [s]; linarith
        have he1 : |(2 * s - 1) * ((logXL : ℝ) / (signSL : ℝ) - Real.log X9019)| ≤
            702 / (signSL : ℝ) := by
          rw [abs_mul, abs_of_nonneg (by linarith)]
          calc (2 * s - 1) * |(logXL : ℝ) / (signSL : ℝ) - Real.log X9019|
              ≤ 3 * (234 / (signSL : ℝ)) :=
                mul_le_mul (by linarith) hlogXL_err (abs_nonneg _) (by norm_num)
            _ = 702 / (signSL : ℝ) := by ring
        have he2 : |(1 - s) * ((lk : ℝ) / (signSL : ℝ) - Real.log k)| ≤
            400 / (signSL : ℝ) := by
          rw [abs_mul]
          have h1ms : |1 - s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          calc |1 - s| * |(lk : ℝ) / (signSL : ℝ) - Real.log k|
              ≤ 1 * (400 / (signSL : ℝ)) :=
                mul_le_mul h1ms hlk_err (abs_nonneg _) zero_le_one
            _ = 400 / (signSL : ℝ) := one_mul _
        have he1' := abs_le.mp he1; rw [mul_sub] at he1'
        have he2' := abs_le.mp he2; rw [mul_sub] at he2'
        have h1103 : (702 : ℝ) / (signSL : ℝ) + 400 / (signSL : ℝ) + 1 / (signSL : ℝ) ≤
            1 / (signS : ℝ) := by norm_num [signSL_def, signS_def]
        have h1102 : (702 : ℝ) / (signSL : ℝ) + 400 / (signSL : ℝ) ≤ 1 / (signS : ℝ) := by
          norm_num [signSL_def, signS_def]
        rw [abs_le]; simp only [z]; constructor <;> linarith
      simp only [y2L']
      split_ifs with hs32
      · refine hnum_err (pExp' + (32 - s32') * lk) ?_
        simp only [pExp']
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hs32,
          Nat.cast_sub (by omega : 32 ≤ 2 * s32')]
        push_cast; simp only [s]; ring
      · have hno_uf : (s32' - 32) * lk ≤ pExp' := by
          have h1 : (s32' - 32) * lk ≤ (s32' - 32) * (5 * signSL) :=
            Nat.mul_le_mul_left _ hlk_le
          have h2 : (s32' - 32) * (5 * signSL) ≤ (s32' - 32) * (2 * logXL) :=
            Nat.mul_le_mul_left _ (by omega)
          have h3 : (s32' - 32) * (2 * logXL) = (2 * (s32' - 32)) * logXL := by ring
          have h4 : 2 * (s32' - 32) ≤ 2 * s32' - 32 := by omega
          exact h1.trans (h2.trans (by rw [h3]; exact Nat.mul_le_mul_right logXL h4))
        refine hnum_err (pExp' - (s32' - 32) * lk) ?_
        rw [Nat.cast_sub hno_uf]
        simp only [pExp']
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 32 ≤ s32'),
          Nat.cast_sub (by omega : 32 ≤ 2 * s32')]
        push_cast; simp only [s]; ring
    have h1 := abs_expNegNat_sub_exp y2L'
    have hlip := (exp_neg_lip (by positivity) hz_nn).trans harg
    rw [neg_div] at h1
    rw [hpow_eq]; refine ⟨?_, (Real.exp_pos _).le, by rwa [← hpow_eq]⟩
    have h1' := abs_le.mp h1; have h2' := abs_le.mp hlip
    have h26 : (25 : ℝ) / (signS : ℝ) + 1 / (signS : ℝ) = 26 / (signS : ℝ) := by ring
    rw [abs_le]; constructor <;> linarith
  have hexp2_a := hexp2_s a32 ha_lo ha_hi
  have hexp2_b := hexp2_s b32 hb_lo hb_hi
  have hexp2_err : |(exp2 : ℝ) / (signS : ℝ) -
      (if cs2 then X9019 ^ (1 - 2 * b) * k ^ (b - 1)
       else X9019 ^ (1 - 2 * a) * k ^ (a - 1))| ≤ 26 / (signS : ℝ) := by
    cases hcs2 : cs2 <;> simp only [exp2, y2L, pExp, s32, hcs2, ↓reduceIte, Bool.false_eq_true]
    · exact hexp2_a.1
    · exact hexp2_b.1
  have hmul_eq : signedVal cs2 (exp2 * wdAbs) / (signS : ℝ) ^ 2 =
      ((exp2 : ℝ) / (signS : ℝ)) * (signedVal cs2 wdAbs / (signS : ℝ)) := by
    cases cs2 <;> simp [Nat.cast_mul] <;> ring
  rw [hmul_eq]
  have hsw := if_bool_mul_signedVal_eq cs2 wdAbs
    (X9019 ^ (1 - 2 * b) * k ^ (b - 1)) (X9019 ^ (1 - 2 * a) * k ^ (a - 1)) (signS : ℝ) hS
  have hpw := (abs_piecewise_mul_sub_le hexp2_b.2.1 hexp2_b.2.2 hexp2_a.2.1 hexp2_a.2.2
    (x := signedVal cs2 wdAbs / (signS : ℝ)) (y := wd)).trans hwd_err
  have hdiff2 : |((exp2 : ℝ) / (signS : ℝ)) * (signedVal cs2 wdAbs / (signS : ℝ)) -
      (if cs2 then X9019 ^ (1 - 2 * b) * k ^ (b - 1)
       else X9019 ^ (1 - 2 * a) * k ^ (a - 1)) * (signedVal cs2 wdAbs / (signS : ℝ))| ≤
      52 / (signS : ℝ) := by
    rw [← sub_mul, abs_mul]
    calc |(exp2 : ℝ) / (signS : ℝ) -
          (if cs2 then X9019 ^ (1 - 2 * b) * k ^ (b - 1)
           else X9019 ^ (1 - 2 * a) * k ^ (a - 1))| *
          |signedVal cs2 wdAbs / (signS : ℝ)|
        ≤ (26 / (signS : ℝ)) * 2 :=
          mul_le_mul hexp2_err hwdAbs_le (abs_nonneg _) (by positivity)
      _ = 52 / (signS : ℝ) := by ring
  rw [hsw] at hdiff2
  have h1 := abs_le.mp hdiff2; have h2 := abs_le.mp hpw
  have h510 : (52 : ℝ) / (signS : ℝ) + 458 / (signS : ℝ) = 510 / (signS : ℝ) := by ring
  rw [abs_le]; constructor <;> linarith

private lemma horiz_term_err {a32 b32 logXL th2L n lk : ℕ}
    (ha_lo : 16 ≤ a32) (ha_hi : a32 ≤ 64) (hb_lo : 16 ≤ b32) (hb_hi : b32 ≤ 64)
    (hn75 : n < 75)
    (hlogXL_err : |(logXL : ℝ) / (signSL : ℝ) - Real.log X9019| ≤ 234 / (signSL : ℝ))
    (h2logX_ge : 7 * signSL ≤ 2 * logXL)
    (hth2_err : |(th2L : ℝ) / (signSL : ℝ) - 2 * thetaMain 9019| ≤ 42 / (signS : ℝ))
    (hth2_le : th2L ≤ 10 ^ 6 * signSL)
    (hlk_err : |(lk : ℝ) / (signSL : ℝ) - Real.log ((n : ℝ) + 1)| ≤ 400 / (signSL : ℝ)) :
    let kn := n + 1
    let uS := (signTwoPiL * (kn * kn)) / (9019 * signSPerL)
    let w0 := (signS * signS ^ 4) / (signS ^ 4 + uS ^ 4)
    let angK := 9019 * lk
    let (cs1, ca1) := cosOnlyNat angK
    let wcAbs := (w0 * ca1) / signS
    let exp1 := if cs1 then expNegNat ((b32 * lk) / 32) else expNegNat ((a32 * lk) / 32)
    let t1 := exp1 * wcAbs
    let diff2 := if angK ≤ th2L then th2L - angK else angK - th2L
    let (cs2, ca2) := cosOnlyNat diff2
    let wdAbs := (w0 * ca2) / signS
    let s32 := if cs2 then b32 else a32
    let pExp := (2 * s32 - 32) * logXL
    let y2L :=
      if s32 ≤ 32 then (pExp + (32 - s32) * lk) / 32
      else (pExp - (s32 - 32) * lk) / 32
    let exp2 := expNegNat y2L
    let t2 := exp2 * wdAbs
    let p := (if cs1 then t1 else 0) + (if cs2 then t2 else 0)
    let q := (if cs1 then 0 else t1) + (if cs2 then 0 else t2)
    let a : ℝ := (a32 : ℝ) / 32
    let b : ℝ := (b32 : ℝ) / 32
    let k : ℝ := (n : ℝ) + 1
    let w : ℝ := ratWeight0 8 (Real.log (X9019 / k))
    let wc : ℝ := w * Real.cos (9019 * Real.log k)
    let wd : ℝ := w * Real.cos (2 * thetaMain 9019 - 9019 * Real.log k)
    |((p : ℝ) - (q : ℝ)) / (signS : ℝ) ^ 2 -
      ((if 0 ≤ wc then k ^ (-b) else k ^ (-a)) * wc +
       (if 0 ≤ wd then X9019 ^ (1 - 2 * b) * k ^ (b - 1)
        else X9019 ^ (1 - 2 * a) * k ^ (a - 1)) * wd)| ≤ 978 / (signS : ℝ) := by
  intro kn uS w0 angK
  obtain ⟨hw0_le, hw0_err, hw_le1, hlk_le, hangK_le, hangK_err⟩ :=
    horiz_w0_ang_bounds hn75 hlk_err
  have ht1 := horiz_term1_err ha_lo ha_hi hb_lo hb_hi hlk_err hw0_le hw0_err hw_le1
    hangK_le hangK_err
  have ht2 := horiz_term2_err ha_lo ha_hi hb_lo hb_hi hn75 hlogXL_err h2logX_ge hth2_err hth2_le
    hlk_err hlk_le hw0_le hw0_err hw_le1 hangK_le hangK_err
  dsimp only at ht1 ht2 ⊢
  set cs1 := (cosOnlyNat angK).1
  set ca1 := (cosOnlyNat angK).2
  set t1 := (if cs1 then expNegNat ((b32 * lk) / 32) else expNegNat ((a32 * lk) / 32)) *
    ((w0 * ca1) / signS)
  set diff2 := if angK ≤ th2L then th2L - angK else angK - th2L
  set cs2 := (cosOnlyNat diff2).1
  set ca2 := (cosOnlyNat diff2).2
  set s32 := if cs2 then b32 else a32
  set t2 := expNegNat (if s32 ≤ 32 then ((2 * s32 - 32) * logXL + (32 - s32) * lk) / 32
    else ((2 * s32 - 32) * logXL - (s32 - 32) * lk) / 32) * ((w0 * ca2) / signS)
  have hpq_eq : ((((if cs1 then t1 else 0) + (if cs2 then t2 else 0) : ℕ) : ℝ) -
      (((if cs1 then 0 else t1) + (if cs2 then 0 else t2) : ℕ) : ℝ)) / (signS : ℝ) ^ 2 =
      signedVal cs1 t1 / (signS : ℝ) ^ 2 + signedVal cs2 t2 / (signS : ℝ) ^ 2 := by
    have e1 := ite_bool_sub_eq_signedVal cs1 t1
    have e2 := ite_bool_sub_eq_signedVal cs2 t2
    rw [Nat.cast_add, Nat.cast_add]
    have hnum : (((if cs1 then t1 else 0 : ℕ) : ℝ) + ((if cs2 then t2 else 0 : ℕ) : ℝ)) -
        (((if cs1 then 0 else t1 : ℕ) : ℝ) + ((if cs2 then 0 else t2 : ℕ) : ℝ)) =
        signedVal cs1 t1 + signedVal cs2 t2 := by linarith
    rw [hnum, add_div]
  rw [hpq_eq]
  have h1 := abs_le.mp ht1; have h2 := abs_le.mp ht2
  have h978 : (468 : ℝ) / (signS : ℝ) + 510 / (signS : ℝ) = 978 / (signS : ℝ) := by ring
  rw [abs_le]; constructor <;> linarith

/-- Soundness of a single horizontal interval check `checkHorizInterval j = true`. -/
theorem checkHorizInterval_sound {j : ℕ} (hj : j < 16) (h : checkHorizInterval j = true) :
    (27 / 20 : ℝ) < PaperLib.NumberTheory.RiemannZeta.horizIntervalLB 9019 8 75
      (1 / 2 + 3 * (j : ℝ) / 32) (1 / 2 + 3 * ((j : ℝ) + 1) / 32) := by
  have hS : (0 : ℝ) < (signS : ℝ) := by norm_num [signS_def]
  have hS2 : (0 : ℝ) < (signS : ℝ) ^ 2 := sq_pos_of_pos hS
  set a32 := 16 + 3 * j
  set b32 := 19 + 3 * j
  set a : ℝ := (a32 : ℝ) / 32
  set b : ℝ := (b32 : ℝ) / 32
  have ha_eq : 1 / 2 + 3 * (j : ℝ) / 32 = a := by simp only [a, a32]; push_cast; ring
  have hb_eq : 1 / 2 + 3 * ((j : ℝ) + 1) / 32 = b := by simp only [b, b32]; push_cast; ring
  rw [ha_eq, hb_eq, PaperLib.NumberTheory.RiemannZeta.horizIntervalLB_eq]
  dsimp only
  simp only [← X9019_eq]
  have hprep := horiz_log9019_and_th2_bounds
  set log9019L := logRatNat 9019 1
  set logXL := (log9019L - signLog2PiL) / 2
  set th2L := 9019 * (log9019L - signLog2PiL) - 9019 * signSL - 2 * signEigPiL
  have hlogXL_err := hprep.2.1
  have h2logX_ge := hprep.2.2.1
  have hth2_err := hprep.2.2.2.1
  have hth2_le := hprep.2.2.2.2
  -- Unpack checkHorizInterval using treeFold2_masterTree
  set stepFn : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ := fun _ k2 lk _ ↦
    let uS := (signTwoPiL * k2) / (9019 * signSPerL)
    let w0 := (signS * signS ^ 4) / (signS ^ 4 + uS ^ 4)
    let angK := 9019 * lk
    let (cs1, ca1) := cosOnlyNat angK
    let wcAbs := (w0 * ca1) / signS
    let exp1 := if cs1 then expNegNat ((b32 * lk) / 32) else expNegNat ((a32 * lk) / 32)
    let t1 := exp1 * wcAbs
    let diff2 := if angK ≤ th2L then th2L - angK else angK - th2L
    let (cs2, ca2) := cosOnlyNat diff2
    let wdAbs := (w0 * ca2) / signS
    let s32 := if cs2 then b32 else a32
    let pExp := (2 * s32 - 32) * logXL
    let y2L :=
      if s32 ≤ 32 then (pExp + (32 - s32) * lk) / 32
      else (pExp - (s32 - 32) * lk) / 32
    let exp2 := expNegNat y2L
    let t2 := exp2 * wdAbs
    let p := (if cs1 then t1 else 0) + (if cs2 then t2 else 0)
    let n := (if cs1 then 0 else t1) + (if cs2 then 0 else t2)
    (p, n)
  set g := fun k ↦ stepFn k (k * k) (logRatNat k 1) (isqrtBits 27 (signS * signS / k))
  have hfold := treeFold2_masterTree (N := 75) (by norm_num) stepFn
  have hchk : (∑ n ∈ Finset.range 75, (g (n + 1)).2) + 136000000 * signS <
      ∑ n ∈ Finset.range 75, (g (n + 1)).1 := by
    have h1 : decide ((treeFold2 75 stepFn masterTree).2 + 136000000 * signS <
        (treeFold2 75 stepFn masterTree).1) = true := by
      simpa only [checkHorizInterval] using h
    rw [hfold] at h1
    exact of_decide_eq_true h1
  have hsum_gt : (136 / 100 : ℝ) <
      ∑ n ∈ Finset.range 75, (((g (n + 1)).1 : ℝ) - ((g (n + 1)).2 : ℝ)) / (signS : ℝ) ^ 2 := by
    have hR : ((∑ n ∈ Finset.range 75, (g (n + 1)).2 : ℕ) : ℝ) +
        ((136000000 * signS : ℕ) : ℝ) <
        ((∑ n ∈ Finset.range 75, (g (n + 1)).1 : ℕ) : ℝ) := by exact_mod_cast hchk
    push_cast at hR
    rw [← Finset.sum_div, Finset.sum_sub_distrib, lt_div_iff₀ hS2]
    have h136 : (136 / 100 : ℝ) * (signS : ℝ) ^ 2 = 136000000 * (signS : ℝ) := by
      norm_num [signS_def]
    linarith
  have hterm_err : ∀ n ∈ Finset.range 75,
      |(((g (n + 1)).1 : ℝ) - ((g (n + 1)).2 : ℝ)) / (signS : ℝ) ^ 2 -
        (let k : ℝ := (n : ℝ) + 1
         let w : ℝ := ratWeight0 8 (Real.log (X9019 / k))
         let wc : ℝ := w * Real.cos (9019 * Real.log k)
         let wd : ℝ := w * Real.cos (2 * thetaMain 9019 - 9019 * Real.log k)
         (if 0 ≤ wc then k ^ (-b) else k ^ (-a)) * wc +
         (if 0 ≤ wd then X9019 ^ (1 - 2 * b) * k ^ (b - 1)
          else X9019 ^ (1 - 2 * a) * k ^ (a - 1)) * wd)| ≤ 978 / (signS : ℝ) := by
    intro n hn
    have hn75 : n < 75 := Finset.mem_range.mp hn
    have hlk_err : |(logRatNat (n + 1) 1 : ℝ) / (signSL : ℝ) - Real.log ((n : ℝ) + 1)| ≤
        400 / (signSL : ℝ) := by
      have h1 := abs_logRatNat_sub_log (p := n + 1) (q := 1) (by norm_num) (by omega) (by omega)
      simpa [Nat.cast_add, Nat.cast_one, div_one] using h1
    exact horiz_term_err (by omega) (by omega) (by omega) (by omega) hn75
      hlogXL_err h2logX_ge hth2_err hth2_le hlk_err
  have htot_err : |∑ n ∈ Finset.range 75,
      ((((g (n + 1)).1 : ℝ) - ((g (n + 1)).2 : ℝ)) / (signS : ℝ) ^ 2 -
        (let k : ℝ := (n : ℝ) + 1
         let w : ℝ := ratWeight0 8 (Real.log (X9019 / k))
         let wc : ℝ := w * Real.cos (9019 * Real.log k)
         let wd : ℝ := w * Real.cos (2 * thetaMain 9019 - 9019 * Real.log k)
         (if 0 ≤ wc then k ^ (-b) else k ^ (-a)) * wc +
         (if 0 ≤ wd then X9019 ^ (1 - 2 * b) * k ^ (b - 1)
          else X9019 ^ (1 - 2 * a) * k ^ (a - 1)) * wd))| ≤ 1 / 100 := by
    calc |∑ n ∈ Finset.range 75, _|
        ≤ ∑ n ∈ Finset.range 75, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.range 75, (978 / (signS : ℝ)) := Finset.sum_le_sum hterm_err
      _ = 75 * (978 / (signS : ℝ)) := by simp
      _ ≤ 1 / 100 := by norm_num [signS_def]
  rw [Finset.sum_sub_distrib] at htot_err
  linarith [(abs_le.mp htot_err).2]

private lemma horizErrorBound_9019_le :
    PaperLib.NumberTheory.RiemannZeta.horizErrorBound 9019 8 2 75 ≤ (27 / 20 : ℝ) := by
  have hpi_lo : (31415 / 10000 : ℝ) ≤ π := by linarith only [Real.pi_gt_d4]
  have hpi_hi : π ≤ (31416 / 10000 : ℝ) := by linarith only [Real.pi_lt_d4]
  have he_lo : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have he_hi : Real.exp 1 ≤ (2719 / 1000 : ℝ) := by linarith only [Real.exp_one_lt_d9]
  have h2e_lo : (2 : ℝ) ≤ Real.exp 1 := by linarith only [he_lo]
  have hexp_nat : ∀ k : ℕ, Real.exp (k : ℝ) = (Real.exp 1) ^ k := fun k ↦ by
    calc Real.exp (k : ℝ) = Real.exp ((k : ℝ) * 1) := by rw [mul_one]
      _ = (Real.exp 1) ^ k := Real.exp_natCast_mul k 1
  set X : ℝ := Real.sqrt (9019 / (2 * π))
  have hX_pos : 0 < X := Real.sqrt_pos.mpr (by positivity)
  have hX_hi : X ≤ (3789 / 100 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by positivity)]
    nlinarith only [hpi_lo]
  have hsqrtX_hi : Real.sqrt X ≤ (616 / 100 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith only [hX_hi]
  set R : ℝ := Real.sqrt 9019 / 3
  have hR_lo : (94 / 3 : ℝ) ≤ R := by
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hR_hi : R ≤ (95 / 3 : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  set c : ℝ := π / 8
  have hc_lo : (31415 / 80000 : ℝ) ≤ c := by dsimp [c]; linarith only [hpi_lo]
  have hc_pos : 0 < c := by linarith only [hc_lo]
  have hR_exp_neg : Real.exp (-(3 / 4 : ℝ) * c * R) ≤ (1000 / 2718 : ℝ) ^ 9 := by
    have harg : (9 : ℝ) ≤ (3 / 4 : ℝ) * c * R := by nlinarith only [hc_lo, hR_lo]
    calc Real.exp (-(3 / 4 : ℝ) * c * R)
        ≤ Real.exp (-((9 : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by linarith only [harg])
      _ = (Real.exp 1)⁻¹ ^ 9 := by rw [Real.exp_neg, hexp_nat 9, inv_pow]
      _ ≤ (1000 / 2718 : ℝ) ^ 9 := by
          gcongr; rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos 1)]; nlinarith only [he_lo]
  have ht2_exp_neg : Real.exp (-(3 / 4 : ℝ) * c * (9019 / 2)) ≤ (1 / 2 : ℝ) ^ 20 := by
    have harg : (20 : ℝ) ≤ (3 / 4 : ℝ) * c * (9019 / 2) := by nlinarith only [hc_lo]
    calc Real.exp (-(3 / 4 : ℝ) * c * (9019 / 2))
        ≤ Real.exp (-((20 : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by linarith only [harg])
      _ = (Real.exp 1)⁻¹ ^ 20 := by rw [Real.exp_neg, hexp_nat 20, inv_pow]
      _ ≤ (1 / 2 : ℝ) ^ 20 := by
          gcongr; rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos 1)]; linarith only [h2e_lo]
  have hpolar_exp_neg : Real.exp (-(π / 8) * 9019) ≤ (1 / 2 : ℝ) ^ 50 := by
    have harg : (50 : ℝ) ≤ (π / 8) * 9019 := by nlinarith only [hpi_lo]
    calc Real.exp (-(π / 8) * 9019)
        ≤ Real.exp (-((50 : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by linarith only [harg])
      _ = (Real.exp 1)⁻¹ ^ 50 := by rw [Real.exp_neg, hexp_nat 50, inv_pow]
      _ ≤ (1 / 2 : ℝ) ^ 50 := by
          gcongr; rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos 1)]; linarith only [h2e_lo]
  have hexp2_hi : Real.exp ((2 : ℝ) / 2 + 1) ≤ (2719 / 1000 : ℝ) ^ 2 := by
    rw [show (2 : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) by norm_num, hexp_nat 2]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le he_hi 2
  have hexp5_hi : Real.exp (2 * (2 : ℝ) + 1) ≤ (2719 / 1000 : ℝ) ^ 5 := by
    rw [show 2 * (2 : ℝ) + 1 = ((5 : ℕ) : ℝ) by norm_num, hexp_nat 5]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le he_hi 5
  have hexp6_hi : Real.exp ((2 : ℝ) / 2 + 5) ≤ (2719 / 1000 : ℝ) ^ 6 := by
    rw [show (2 : ℝ) / 2 + 5 = ((6 : ℕ) : ℝ) by norm_num, hexp_nat 6]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le he_hi 6
  have hmain_hi : ∀ a1 a0 : ℝ, 0 ≤ a1 → 0 ≤ a0 →
      (1 / 2 : ℝ) * (95 / 3) ^ 2 + a1 * (95 / 3) + a0 ≤ 9019 / 2 →
      PaperLib.NumberTheory.RiemannZeta.horizMainErrBound 9019 8 2 a1 a0 ≤
        (1 + (3 / 2 : ℝ) * (((1 / 2 : ℝ) * (95 / 3) ^ 2 + a1 * (95 / 3) + a0) / (9019 / 2))) /
            ((31415 / 10000 : ℝ) * (9019 / 2)) *
          ((12 / 5 : ℝ) * ((1 / 2 : ℝ) / (3 * (31415 / 80000 : ℝ) ^ 3) +
              a1 / (2 * (31415 / 80000 : ℝ) ^ 2) + a0 / (31415 / 80000 : ℝ)) +
            (111 / 100 : ℝ) * (5 * (1 / 2 : ℝ) / (31415 / 80000 : ℝ) ^ 2 +
              2 * a1 / (31415 / 80000 : ℝ) + a0)) +
        (4 / (31415 / 10000 : ℝ)) * ((2719 / 1000 : ℝ) ^ 2 + 1) * (1000 / 2718 : ℝ) ^ 9 +
        (4 / (31415 / 10000 : ℝ)) * ((2719 / 1000 : ℝ) ^ 6 + 1) * (1 / 2 : ℝ) ^ 20 := by
    intro a1 a0 ha1 ha0 _hq
    rw [PaperLib.NumberTheory.RiemannZeta.horizMainErrBound_eq]
    dsimp only
    have hqmax : ((1 / 2 : ℝ) * R ^ 2 + a1 * R + a0) / (9019 / 2) ≤
        ((1 / 2 : ℝ) * (95 / 3 : ℝ) ^ 2 + a1 * (95 / 3) + a0) / (9019 / 2) := by
      gcongr
    have hc3 : (31415 / 80000 : ℝ) ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by norm_num) hc_lo 3
    have hc2 : (31415 / 80000 : ℝ) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by norm_num) hc_lo 2
    gcongr
  set M1hi : ℝ :=
      (1 + (3 / 2 : ℝ) * (((1 / 2 : ℝ) * (95 / 3) ^ 2 + 3 * (95 / 3) + 12) / (9019 / 2))) /
          ((31415 / 10000 : ℝ) * (9019 / 2)) *
        ((12 / 5 : ℝ) * ((1 / 2 : ℝ) / (3 * (31415 / 80000 : ℝ) ^ 3) +
            3 / (2 * (31415 / 80000 : ℝ) ^ 2) + 12 / (31415 / 80000 : ℝ)) +
          (111 / 100 : ℝ) * (5 * (1 / 2 : ℝ) / (31415 / 80000 : ℝ) ^ 2 +
            2 * 3 / (31415 / 80000 : ℝ) + 12)) +
      (4 / (31415 / 10000 : ℝ)) * ((2719 / 1000 : ℝ) ^ 2 + 1) * (1000 / 2718 : ℝ) ^ 9 +
      (4 / (31415 / 10000 : ℝ)) * ((2719 / 1000 : ℝ) ^ 6 + 1) * (1 / 2 : ℝ) ^ 20
  set M2hi : ℝ :=
      (1 + (3 / 2 : ℝ) * (((1 / 2 : ℝ) * (95 / 3) ^ 2 +
          (5 / 4) * (95 / 3) + 23) / (9019 / 2))) /
          ((31415 / 10000 : ℝ) * (9019 / 2)) *
        ((12 / 5 : ℝ) * ((1 / 2 : ℝ) / (3 * (31415 / 80000 : ℝ) ^ 3) +
            (5 / 4) / (2 * (31415 / 80000 : ℝ) ^ 2) + 23 / (31415 / 80000 : ℝ)) +
          (111 / 100 : ℝ) * (5 * (1 / 2 : ℝ) / (31415 / 80000 : ℝ) ^ 2 +
            2 * (5 / 4) / (31415 / 80000 : ℝ) + 23)) +
      (4 / (31415 / 10000 : ℝ)) * ((2719 / 1000 : ℝ) ^ 2 + 1) * (1000 / 2718 : ℝ) ^ 9 +
      (4 / (31415 / 10000 : ℝ)) * ((2719 / 1000 : ℝ) ^ 6 + 1) * (1 / 2 : ℝ) ^ 20
  set Cthi : ℝ :=
      (12 / 5 : ℝ) * (8 / (31415 / 10000 : ℝ) ^ 2) * (40 / 39 : ℝ) +
      (4 / (31415 / 10000 : ℝ)) * (1 / 2 : ℝ) +
      (4 / (31415 / 10000 : ℝ)) * (2719 / 1000 : ℝ) ^ 2 * (1000 / 2718 : ℝ) ^ 9 +
      (4 / (31415 / 10000 : ℝ)) * (2719 / 1000 : ℝ) ^ 6 * (1 / 2 : ℝ) ^ 20
  set Tbasehi : ℝ := Cthi * (3789 / 100 : ℝ) ^ 7 * (1 / ((75 : ℝ) ^ 6 * (866 / 100 : ℝ)))
  set HNhi : ℝ := 1 + (25 / 4 : ℝ) * (69315 / 100000 : ℝ)
  have hM1_hi : PaperLib.NumberTheory.RiemannZeta.horizMainErrBound
      9019 8 2 (2 + 1) (2 ^ 2 + 2 + 6) ≤ M1hi := by
    rw [show (2 : ℝ) + 1 = 3 by norm_num, show (2 : ℝ) ^ 2 + 2 + 6 = 12 by norm_num]
    exact hmain_hi 3 12 (by norm_num) (by norm_num) (by norm_num)
  have hM2_hi : PaperLib.NumberTheory.RiemannZeta.horizMainErrBound 9019 8 2 (5 / 4 : ℝ)
        ((1 / 2 : ℝ) * 2 ^ 2 + (1 / 2 : ℝ) * 2 + 20) ≤ M2hi := by
    rw [show (1 / 2 : ℝ) * (2 : ℝ) ^ 2 + (1 / 2 : ℝ) * 2 + 20 = 23 by norm_num]
    exact hmain_hi (5 / 4) 23 (by norm_num) (by norm_num) (by norm_num)
  have hCtail_hi : PaperLib.NumberTheory.RiemannZeta.horizTailConst 9019 8 2 ≤ Cthi := by
    rw [PaperLib.NumberTheory.RiemannZeta.horizTailConst_eq]
    dsimp only
    set δ0 : ℝ := ((8 + 2 : ℝ) ^ 2 + 2 ^ 2 + 37) / 9019
    set δ1 : ℝ := ((8 / 3 : ℝ) ^ 2 + 2 * (8 + 2) * (8 / 3)) / 9019 + δ0
    have hδ1_le : δ1 ≤ 1 / 40 := by dsimp [δ1, δ0]; norm_num
    have hexp_δ1 : Real.exp δ1 ≤ (40 / 39 : ℝ) := by
      have hneg : (39 / 40 : ℝ) ≤ Real.exp (-δ1) :=
        le_trans (by linarith only [hδ1_le]) (Real.add_one_le_exp (-δ1))
      rw [← inv_inv (Real.exp δ1), ← Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith only [hneg, show ((40 / 39 : ℝ))⁻¹ = 39 / 40 by norm_num]
    have hδ0_le : δ0 - 3 / 4 ≤ -(7 / 10 : ℝ) := by dsimp [δ0]; norm_num
    have hexp_δ0 : Real.exp (δ0 - 3 / 4) ≤ (1 / 2 : ℝ) := by
      have h10 : (Real.exp (δ0 - 3 / 4)) ^ 10 ≤ (1 / 2 : ℝ) ^ 10 := by
        calc (Real.exp (δ0 - 3 / 4)) ^ 10
            ≤ (Real.exp (-(7 / 10 : ℝ))) ^ 10 :=
              pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hδ0_le) 10
          _ = Real.exp (-((7 : ℕ) : ℝ)) := by
              rw [← Real.exp_natCast_mul]; congr 1; norm_num
          _ = (Real.exp 1)⁻¹ ^ 7 := by rw [Real.exp_neg, hexp_nat 7, inv_pow]
          _ ≤ (1000 / 2718 : ℝ) ^ 7 := by
              gcongr; rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos 1)]; nlinarith only [he_lo]
          _ ≤ (1 / 2 : ℝ) ^ 10 := by norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by norm_num) h10
    have hpi2 : (31415 / 10000 : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) hpi_lo 2
    dsimp [Cthi]
    gcongr
  have hHN_hi : 1 + Real.log (75 : ℝ) ≤ HNhi := by
    have hpow : (75 : ℝ) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (25 : ℕ) := by norm_num
    have hlog75 : Real.log (75 : ℝ) ≤ (25 / 4 : ℝ) * Real.log 2 := by
      have h1 : (4 : ℝ) * Real.log (75 : ℝ) ≤ (25 : ℝ) * Real.log 2 := by
        simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by norm_num) hpow
      linarith only [h1]
    have hlog2 : Real.log 2 ≤ (69315 / 100000 : ℝ) := by linarith only [Real.log_two_lt_d9]
    dsimp [HNhi]; linarith only [hlog75, hlog2]
  have hsqrtN_hi : Real.sqrt (75 : ℝ) ≤ (867 / 100 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hN_pow : (75 : ℝ) ^ (-((8 : ℝ) - 3 / 2 : ℝ)) ≤
      1 / ((75 : ℝ) ^ 6 * (866 / 100 : ℝ)) := by
    rw [show -((8 : ℝ) - 3 / 2 : ℝ) = -(((6 : ℕ) : ℝ) + (1 / 2 : ℝ)) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num), Real.rpow_natCast,
      ← Real.sqrt_eq_rpow, one_div, inv_le_inv₀ (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)) (by norm_num)
  have hTbase_hi : PaperLib.NumberTheory.RiemannZeta.horizTailConst 9019 8 2 * X ^ ((8 : ℝ) - 1) *
        (75 : ℝ) ^ (-((8 : ℝ) - 3 / 2 : ℝ)) ≤ Tbasehi := by
    have hX7 : X ^ ((8 : ℝ) - 1) ≤ (3789 / 100 : ℝ) ^ 7 := by
      rw [show (8 : ℝ) - 1 = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ hX_pos.le hX_hi 7
    have hCtail_nn : 0 ≤ PaperLib.NumberTheory.RiemannZeta.horizTailConst 9019 8 2 := by
      rw [PaperLib.NumberTheory.RiemannZeta.horizTailConst_eq]; positivity
    dsimp [Tbasehi]
    exact mul_le_mul (mul_le_mul hCtail_hi hX7 (by positivity) (by dsimp [Cthi]; positivity))
      hN_pow (by positivity) (by dsimp [Cthi]; positivity)
  have hpolar_hi : (6 * π / 8 : ℝ) * π ^ ((2 : ℝ) / 2) * Real.exp (2 * 2 + 1) *
        (9019 : ℝ) ^ (((2 : ℝ) + 1) / 2) * Real.exp (-(π / 8) * 9019) ≤
      (6 * (31416 / 10000 : ℝ) / 8) * (31416 / 10000 : ℝ) * (2719 / 1000 : ℝ) ^ 5 *
        (9019 * 95) * (1 / 2 : ℝ) ^ 50 := by
    have hπ1 : π ^ ((2 : ℝ) / 2) ≤ (31416 / 10000 : ℝ) := by
      rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]; exact hpi_hi
    have ht32 : (9019 : ℝ) ^ (((2 : ℝ) + 1) / 2) ≤ 9019 * 95 := by
      rw [show ((2 : ℝ) + 1) / 2 = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num)) (by norm_num)
    gcongr
  rw [PaperLib.NumberTheory.RiemannZeta.horizErrorBound_eq]
  dsimp only
  simp only [Nat.cast_ofNat]
  change (PaperLib.NumberTheory.RiemannZeta.horizMainErrBound 9019 8 2 (2 + 1)
        (2 ^ 2 + 2 + 6) * Real.sqrt X * (1 + Real.log (75 : ℝ)) +
      (PaperLib.NumberTheory.RiemannZeta.horizTailConst 9019 8 2 * X ^ ((8 : ℝ) - 1) *
        (75 : ℝ) ^ (-((8 : ℝ) - 3 / 2 : ℝ))) / ((8 : ℝ) - 3 / 2)) +
      (1 + ((36 + (5 / 2 : ℝ) * 2 ^ 2 + (3 / 2 : ℝ) * 2) / 9019 +
        (3 / 2 : ℝ) * ((36 + (5 / 2 : ℝ) * 2 ^ 2 + (3 / 2 : ℝ) * 2) / 9019) ^ 2)) *
        (PaperLib.NumberTheory.RiemannZeta.horizMainErrBound 9019 8 2 (5 / 4 : ℝ)
          ((1 / 2 : ℝ) * 2 ^ 2 + (1 / 2 : ℝ) * 2 + 20) * Real.sqrt X *
          (1 + Real.log (75 : ℝ)) +
        (PaperLib.NumberTheory.RiemannZeta.horizTailConst 9019 8 2 * X ^ ((8 : ℝ) - 1) *
          (75 : ℝ) ^ (-((8 : ℝ) - 3 / 2 : ℝ))) / ((8 : ℝ) - 1 - 2)) +
      2 * ((36 + (5 / 2 : ℝ) * 2 ^ 2 + (3 / 2 : ℝ) * 2) / 9019 +
        (3 / 2 : ℝ) * ((36 + (5 / 2 : ℝ) * 2 ^ 2 + (3 / 2 : ℝ) * 2) / 9019) ^ 2) *
        Real.sqrt (75 : ℝ) +
      (6 * π / 8 : ℝ) * π ^ ((2 : ℝ) / 2) * Real.exp (2 * 2 + 1) *
        (9019 : ℝ) ^ (((2 : ℝ) + 1) / 2) * Real.exp (-(π / 8) * 9019) ≤ 27 / 20
  have hM1_nn : 0 ≤ PaperLib.NumberTheory.RiemannZeta.horizMainErrBound 9019 8 2 (2 + 1)
      (2 ^ 2 + 2 + 6) := by
    rw [PaperLib.NumberTheory.RiemannZeta.horizMainErrBound_eq]; positivity
  have hM2_nn : 0 ≤ PaperLib.NumberTheory.RiemannZeta.horizMainErrBound 9019 8 2 (5 / 4 : ℝ)
      ((1 / 2 : ℝ) * 2 ^ 2 + (1 / 2 : ℝ) * 2 + 20) := by
    rw [PaperLib.NumberTheory.RiemannZeta.horizMainErrBound_eq]; positivity
  have hHN_nn : 0 ≤ 1 + Real.log (75 : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (by norm_num))
  have hP1 : PaperLib.NumberTheory.RiemannZeta.horizMainErrBound 9019 8 2 (2 + 1)
        (2 ^ 2 + 2 + 6) * Real.sqrt X * (1 + Real.log (75 : ℝ)) +
      (PaperLib.NumberTheory.RiemannZeta.horizTailConst 9019 8 2 * X ^ ((8 : ℝ) - 1) *
        (75 : ℝ) ^ (-((8 : ℝ) - 3 / 2 : ℝ))) / ((8 : ℝ) - 3 / 2) ≤
      M1hi * (616 / 100 : ℝ) * HNhi + Tbasehi / ((8 : ℝ) - 3 / 2) := by
    gcongr
  have hP2 : PaperLib.NumberTheory.RiemannZeta.horizMainErrBound 9019 8 2 (5 / 4 : ℝ)
        ((1 / 2 : ℝ) * 2 ^ 2 + (1 / 2 : ℝ) * 2 + 20) * Real.sqrt X *
        (1 + Real.log (75 : ℝ)) +
      (PaperLib.NumberTheory.RiemannZeta.horizTailConst 9019 8 2 * X ^ ((8 : ℝ) - 1) *
        (75 : ℝ) ^ (-((8 : ℝ) - 3 / 2 : ℝ))) / ((8 : ℝ) - 1 - 2) ≤
      M2hi * (616 / 100 : ℝ) * HNhi + Tbasehi / ((8 : ℝ) - 1 - 2) := by
    gcongr
  set epsChi : ℝ := (36 + (5 / 2 : ℝ) * 2 ^ 2 + (3 / 2 : ℝ) * 2) / 9019 +
      (3 / 2 : ℝ) * ((36 + (5 / 2 : ℝ) * 2 ^ 2 + (3 / 2 : ℝ) * 2) / 9019) ^ 2
  have heps_nn : 0 ≤ epsChi := by simp only [epsChi]; positivity
  have h1eps_nn : 0 ≤ 1 + epsChi := add_nonneg zero_le_one heps_nn
  have hP2' : (1 + epsChi) *
        (PaperLib.NumberTheory.RiemannZeta.horizMainErrBound 9019 8 2 (5 / 4 : ℝ)
          ((1 / 2 : ℝ) * 2 ^ 2 + (1 / 2 : ℝ) * 2 + 20) * Real.sqrt X *
          (1 + Real.log (75 : ℝ)) +
        (PaperLib.NumberTheory.RiemannZeta.horizTailConst 9019 8 2 * X ^ ((8 : ℝ) - 1) *
          (75 : ℝ) ^ (-((8 : ℝ) - 3 / 2 : ℝ))) / ((8 : ℝ) - 1 - 2)) ≤
      (1 + epsChi) * (M2hi * (616 / 100 : ℝ) * HNhi + Tbasehi / ((8 : ℝ) - 1 - 2)) :=
    mul_le_mul_of_nonneg_left hP2 h1eps_nn
  have hS3 : 2 * epsChi * Real.sqrt (75 : ℝ) ≤ 2 * epsChi * (867 / 100 : ℝ) :=
    mul_le_mul_of_nonneg_left hsqrtN_hi (by linarith only [heps_nn])
  have hnum_le : (M1hi * (616 / 100 : ℝ) * HNhi + Tbasehi / ((8 : ℝ) - 3 / 2)) +
      (1 + epsChi) * (M2hi * (616 / 100 : ℝ) * HNhi + Tbasehi / ((8 : ℝ) - 1 - 2)) +
      2 * epsChi * (867 / 100 : ℝ) +
      (6 * (31416 / 10000 : ℝ) / 8) * (31416 / 10000 : ℝ) * (2719 / 1000 : ℝ) ^ 5 *
        (9019 * 95) * (1 / 2 : ℝ) ^ 50 ≤ 27 / 20 := by
    norm_num [M1hi, M2hi, Tbasehi, Cthi, HNhi, epsChi]
  exact (add_le_add (add_le_add (add_le_add hP1 hP2') hS3) hpolar_hi).trans hnum_le

/-- Soundness of `checkHoriz16 = true`: `0 < Re ζ(σ + 9019 * I)` on all of `[1/2, 2]`. -/
theorem checkHoriz16_sound (h : checkHoriz16 = true) :
    ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 → 0 < (riemannZeta ((σ : ℂ) + (9019 : ℂ) * I)).re := by
  simp only [checkHoriz16, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h
  refine PaperLib.NumberTheory.RiemannZeta.re_riemannZeta_pos_of_horiz_grid
    (t := 9019) (A := 8) (B := 2) (E := 27 / 20) (σ₁ := 1 / 2) (σ₂ := 2) (N := 75) (K := 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [le_div_iff₀ (by positivity)]; push_cast; nlinarith only [Real.pi_lt_d2])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) horizErrorBound_9019_le fun j ↦ ?_
  have hsub1 : (1 / 2 : ℝ) + (j : ℝ) / (16 : ℕ) * (2 - 1 / 2) =
      1 / 2 + 3 * (j : ℝ) / 32 := by push_cast; ring
  have hsub2 : (1 / 2 : ℝ) + ((j : ℝ) + 1) / (16 : ℕ) * (2 - 1 / 2) =
      1 / 2 + 3 * ((j : ℝ) + 1) / 32 := by push_cast; ring
  rw [hsub1, hsub2]
  fin_cases j
  · exact checkHorizInterval_sound (j := 0) (by norm_num) h0
  · exact checkHorizInterval_sound (j := 1) (by norm_num) h1
  · exact checkHorizInterval_sound (j := 2) (by norm_num) h2
  · exact checkHorizInterval_sound (j := 3) (by norm_num) h3
  · exact checkHorizInterval_sound (j := 4) (by norm_num) h4
  · exact checkHorizInterval_sound (j := 5) (by norm_num) h5
  · exact checkHorizInterval_sound (j := 6) (by norm_num) h6
  · exact checkHorizInterval_sound (j := 7) (by norm_num) h7
  · exact checkHorizInterval_sound (j := 8) (by norm_num) h8
  · exact checkHorizInterval_sound (j := 9) (by norm_num) h9
  · exact checkHorizInterval_sound (j := 10) (by norm_num) h10
  · exact checkHorizInterval_sound (j := 11) (by norm_num) h11
  · exact checkHorizInterval_sound (j := 12) (by norm_num) h12
  · exact checkHorizInterval_sound (j := 13) (by norm_num) h13
  · exact checkHorizInterval_sound (j := 14) (by norm_num) h14
  · exact checkHorizInterval_sound (j := 15) (by norm_num) h15

end ExplicitPrimeAbundancy
