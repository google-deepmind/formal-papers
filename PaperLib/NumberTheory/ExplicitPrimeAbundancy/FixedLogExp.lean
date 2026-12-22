module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.FixedPointTrig
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.StirlingRightHalf
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFixedPoint
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Pure-`Nat` Fixed-Point Logarithm, Exponential, and Riemann–Siegel Phase Evaluators

This module defines kernel-reducible pure-`Nat` fixed-point evaluators at scale $S = 10^9$ for
$\log$, $\exp(-x)$, and the Riemann–Siegel phase $\vartheta(t)$, together with sound real-analytic
error bounds.

## Main Definitions
- `Nat.ExplicitPrimeAbundancy.logFix`: fixed-point $\log$ evaluator for $x \ge 1$.
- `Nat.ExplicitPrimeAbundancy.expNegFix`: fixed-point $\exp(-x)$ evaluator for $x \ge 0$.
- `Nat.ExplicitPrimeAbundancy.thetaFix`: fixed-point $\vartheta(m / 1000)$ evaluator.
- `Nat.ExplicitPrimeAbundancy.riemannSiegelTheta`: the Riemann–Siegel phase function $\vartheta(t)$.
-/

open Real Complex

namespace Nat.ExplicitPrimeAbundancy

public section

/-! ### Pure-`Nat` `log`, `exp`, and `ϑ` Evaluators -/

/-- Dyadic range reduction helper for `logFix`: finds `(k, 2^k * S)` with `2p ≤ 3a ≤ 4p`. -/
@[expose] def logFixReduce : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, k, p, _ => (k, p)
  | fuel + 1, k, p, a =>
    match Nat.blt (4 * p) (3 * a) with
    | true => logFixReduce fuel (k + 1) (2 * p) a
    | false => (k, p)

/-- Zero fuel terminates `logFixReduce` immediately. -/
@[simp] theorem logFixReduce_zero (k p a : ℕ) : logFixReduce 0 k p a = (k, p) := rfl

/-- Fixed-point approximation to `2 * 10^12 * atanh(u / 10^12)` for `u ≤ 2 * 10^11`. -/
@[expose] def atanh2Ms (u : ℕ) : ℕ :=
  let S2 := 1000000000000
  let u2 := (u * u) / S2
  let p3 := (u * u2) / S2
  let p5 := (p3 * u2) / S2
  let p7 := (p5 * u2) / S2
  let p9 := (p7 * u2) / S2
  let p11 := (p9 * u2) / S2
  let p13 := (p11 * u2) / S2
  2 * (u + p3 / 3 + p5 / 5 + p7 / 7 + p9 / 9 + p11 / 11 + p13 / 13)

/-- `atanh2Ms` vanishes at `0`. -/
@[simp] theorem atanh2Ms_zero : atanh2Ms 0 = 0 := rfl

/-- Fixed-point approximation to `10^9 * log(a / 10^9)` for `a ≥ 10^9`. -/
@[expose] def logFix (a : ℕ) : ℕ :=
  let S := 1000000000
  let S2 := 1000000000000
  let kp := logFixReduce 20 0 S a
  let k := kp.1
  let p := kp.2
  let isGe := Nat.ble p a
  let d := cond isGe (a - p) (p - a)
  let u := (d * S2) / (a + p)
  let atanh2 := atanh2Ms u
  let base := k * 693147180560
  let resMs := cond isGe (base + atanh2) (base - atanh2)
  resMs / 1000

/-- Fixed-point approximation to `10^9 * exp(-(x / 10^9))` for `x ≥ 0`. -/
@[expose] def expNegFix (x : ℕ) : ℕ :=
  let S := 1000000000
  let k := x / 693147181
  let r := x % 693147181
  let e9 := S - r / 9
  let e8 := S - ((r * e9) / S) / 8
  let e7 := S - ((r * e8) / S) / 7
  let e6 := S - ((r * e7) / S) / 6
  let e5 := S - ((r * e6) / S) / 5
  let e4 := S - ((r * e5) / S) / 4
  let e3 := S - ((r * e4) / S) / 3
  let e2 := S - ((r * e3) / S) / 2
  let e1 := S - (r * e2) / S
  e1 / (2 ^ k)

/-- `expNegFix` evaluates to `10^9` at `0`. -/
@[simp] theorem expNegFix_zero : expNegFix 0 = 1000000000 := rfl

/-- Fixed-point approximation to the Riemann–Siegel phase `ϑ(m / 1000)` at scale `10^9`. -/
@[expose] def thetaFix (m : ℕ) : Bool × ℕ :=
  let S := 1000000000
  let lt := logFix (m * 1000000)
  let log2PiE := 2837877066
  let pi8 := 392699082
  let corr := (1000 * S) / (48 * m)
  let isGe := Nat.ble log2PiE lt
  let diff := cond isGe (lt - log2PiE) (log2PiE - lt)
  let main := (m * diff) / 2000
  let posPart := cond isGe (main + corr) corr
  let negPart := cond isGe pi8 (main + pi8)
  match Nat.ble negPart posPart with
  | true => (true, posPart - negPart)
  | false => (false, negPart - posPart)

private lemma ble_true_iff' {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := by
  rwa [Nat.ble_eq] at h

private lemma ble_false_iff' {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  have h1 : ¬ (Nat.ble a b = true) := by simp [h]
  rw [Nat.ble_eq] at h1
  omega

private lemma blt_true_iff' {a b : ℕ} (h : Nat.blt a b = true) : a < b := by
  rwa [Nat.blt_eq] at h

private lemma blt_false_iff' {a b : ℕ} (h : Nat.blt a b = false) : b ≤ a := by
  have h1 : ¬ (Nat.blt a b = true) := by simp [h]
  rw [Nat.blt_eq] at h1
  omega

private lemma abs_pi_div_eight_sub_fix_le :
    |Real.pi / 8 - (392699082 : ℝ) / 1000000000| ≤ 1 / 1000000000 := by
  rw [abs_le]; constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

private lemma abs_log_two_sub_ms_le :
    |Real.log 2 - (693147180560 : ℝ) / 1000000000000| ≤ 1 / 1000000000000 := by
  have h2 : (2 : ℝ) = ((1 + (1 / 7 : ℝ)) / (1 - (1 / 7 : ℝ))) *
      ((1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ))) := by norm_num
  have hlog2 : Real.log 2 = Real.log ((1 + (1 / 7 : ℝ)) / (1 - (1 / 7 : ℝ))) +
      Real.log ((1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ))) := by
    conv_lhs => rw [h2]
    exact Real.log_mul (by norm_num) (by norm_num)
  have h7 := PaperLib.NumberTheory.ExplicitPrimeAbundancy.abs_log_one_add_div_one_sub_sub_sum_le
    (u := (1 / 7 : ℝ)) (by norm_num) 9
  have h5 := PaperLib.NumberTheory.ExplicitPrimeAbundancy.abs_log_one_add_div_one_sub_sub_sum_le
    (u := (1 / 5 : ℝ)) (by norm_num) 9
  rw [hlog2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h7 h5
  rw [abs_le] at h7 h5 ⊢
  constructor <;> norm_num at h7 h5 ⊢ <;> linarith

/-! ### Soundness of `logFix` -/

private lemma logFixReduce_spec : ∀ (fuel k p a : ℕ),
    p = 2 ^ k * 1000000000 → 2 * p ≤ 3 * a → 3 * a ≤ 4 * (2 ^ fuel * p) →
    let res := logFixReduce fuel k p a
    res.2 = 2 ^ res.1 * 1000000000 ∧ res.1 ≤ k + fuel ∧
      2 * res.2 ≤ 3 * a ∧ 3 * a ≤ 4 * res.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro k p a hp hlo hhi
    simp only [logFixReduce, pow_zero, one_mul, add_zero] at hhi ⊢
    exact ⟨hp, le_refl _, hlo, hhi⟩
  | succ fuel ih =>
    intro k p a hp hlo hhi
    simp only [logFixReduce]
    rcases Bool.eq_false_or_eq_true (Nat.blt (4 * p) (3 * a)) with h | h
    · rw [h]; dsimp only
      have hlt : 4 * p < 3 * a := blt_true_iff' h
      have hp' : 2 * p = 2 ^ (k + 1) * 1000000000 := by rw [hp, pow_succ']; ring
      have hlo' : 2 * (2 * p) ≤ 3 * a := by omega
      have hhi' : 3 * a ≤ 4 * (2 ^ fuel * (2 * p)) := by
        have : 2 ^ (fuel + 1) * p = 2 ^ fuel * (2 * p) := by rw [pow_succ]; ring
        linarith
      have hrec := ih (k + 1) (2 * p) a hp' hlo' hhi'
      exact ⟨hrec.1, by have := hrec.2.1; omega, hrec.2.2.1, hrec.2.2.2⟩
    · rw [h]; dsimp only
      have hge : 3 * a ≤ 4 * p := blt_false_iff' h
      exact ⟨hp, by omega, hlo, hge⟩

private lemma ms_mul_step {w u2 : ℕ} {W U2 E F : ℝ}
    (hw : w ≤ 1000000000000) (hu2 : u2 ≤ 1000000000000)
    (hU2_0 : 0 ≤ U2) (hU2_1 : U2 ≤ 1)
    (heW : |(w : ℝ) / 1000000000000 - W| ≤ E)
    (heU2 : |(u2 : ℝ) / 1000000000000 - U2| ≤ F) :
    (w * u2) / 1000000000000 ≤ 1000000000000 ∧
    |(((w * u2) / 1000000000000 : ℕ) : ℝ) / 1000000000000 - W * U2| ≤
      E + F + 1 / 1000000000000 := by
  refine ⟨PaperLib.NumberTheory.ExplicitPrimeAbundancy.mulDivScaled_le hw hu2, ?_⟩
  have hbd := PaperLib.NumberTheory.ExplicitPrimeAbundancy.mulDivScaled_err
    (S := 1000000000000) (by norm_num) (a := u2) (b := w) (x := U2) (y := W)
    (ea := F * 1000000000000) (eb := E * 1000000000000)
    (by rwa [Nat.cast_ofNat, mul_div_cancel_right₀ _ (by norm_num : (1000000000000 : ℝ) ≠ 0)])
    (by rwa [Nat.cast_ofNat, mul_div_cancel_right₀ _ (by norm_num : (1000000000000 : ℝ) ≠ 0)])
    hU2_0 hU2_1 (by rw [Nat.cast_ofNat, div_le_one (by norm_num)]; exact_mod_cast hw)
  rw [Nat.mul_comm u2 w, mul_comm U2 W, Nat.cast_ofNat] at hbd
  exact hbd.trans_eq (by ring)

private lemma ms_div_odd {w d : ℕ} {W E : ℝ} (hd : 0 < d)
    (heW : |(w : ℝ) / 1000000000000 - W| ≤ E) :
    |((w / d : ℕ) : ℝ) / 1000000000000 - W / (d : ℝ)| ≤ E / (d : ℝ) + 1 / 1000000000000 := by
  have hbd := PaperLib.NumberTheory.ExplicitPrimeAbundancy.divConstScaled_err
    (S := 1000000000000) (by norm_num) (a := w) (v := W) (ev := E * 1000000000000) hd
    (by rwa [Nat.cast_ofNat, mul_div_cancel_right₀ _ (by norm_num : (1000000000000 : ℝ) ≠ 0)])
  rw [Nat.cast_ofNat] at hbd
  exact hbd.trans_eq (by field_simp)

private lemma atanh2Ms_sound {u : ℕ} {U : ℝ} (hu : u ≤ 1000000000000)
    (hU0 : 0 ≤ U) (hU_le : U ≤ 1 / 5) (heU : |(u : ℝ) / 1000000000000 - U| ≤ 1 / 1000000000000) :
    |((atanh2Ms u : ℕ) : ℝ) / 1000000000000 - Real.log ((1 + U) / (1 - U))| ≤
      140 / 1000000000000 := by
  have hU1 : U ≤ 1 := by linarith
  have hU2_0 : 0 ≤ U ^ 2 := sq_nonneg U
  have hU2_1 : U ^ 2 ≤ 1 := by nlinarith
  set u2 := (u * u) / 1000000000000
  have h2 := ms_mul_step hu hu hU0 hU1 heU heU
  have hu2_le : u2 ≤ 1000000000000 := h2.1
  have heU2 : |(u2 : ℝ) / 1000000000000 - U ^ 2| ≤ 3 / 1000000000000 := by
    rw [sq]; exact h2.2.trans (by norm_num)
  set p3 := (u * u2) / 1000000000000
  have h3 := ms_mul_step hu hu2_le hU2_0 hU2_1 heU heU2
  set p5 := (p3 * u2) / 1000000000000
  have h5 := ms_mul_step h3.1 hu2_le hU2_0 hU2_1 h3.2 heU2
  set p7 := (p5 * u2) / 1000000000000
  have h7 := ms_mul_step h5.1 hu2_le hU2_0 hU2_1 h5.2 heU2
  set p9 := (p7 * u2) / 1000000000000
  have h9 := ms_mul_step h7.1 hu2_le hU2_0 hU2_1 h7.2 heU2
  set p11 := (p9 * u2) / 1000000000000
  have h11 := ms_mul_step h9.1 hu2_le hU2_0 hU2_1 h9.2 heU2
  set p13 := (p11 * u2) / 1000000000000
  have h13 := ms_mul_step h11.1 hu2_le hU2_0 hU2_1 h11.2 heU2
  have hd3 := ms_div_odd (d := 3) (by omega) h3.2
  have hd5 := ms_div_odd (d := 5) (by omega) h5.2
  have hd7 := ms_div_odd (d := 7) (by omega) h7.2
  have hd9 := ms_div_odd (d := 9) (by omega) h9.2
  have hd11 := ms_div_odd (d := 11) (by omega) h11.2
  have hd13 := ms_div_odd (d := 13) (by omega) h13.2
  set poly7 : ℝ := 2 * ∑ j ∈ Finset.range 7, U ^ (2 * j + 1) / (2 * j + 1 : ℝ)
  have hpoly7 : poly7 = 2 * (U + U * U ^ 2 / 3 + U * U ^ 2 * U ^ 2 / 5 +
      U * U ^ 2 * U ^ 2 * U ^ 2 / 7 + U * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 / 9 +
      U * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 / 11 +
      U * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 / 13) := by
    dsimp [poly7]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num; ring
  have hpoly_err : |((atanh2Ms u : ℕ) : ℝ) / 1000000000000 - poly7| ≤ 40 / 1000000000000 := by
    have hat_eq : atanh2Ms u = 2 * (u + p3 / 3 + p5 / 5 + p7 / 7 + p9 / 9 + p11 / 11 + p13 / 13) :=
      rfl
    rw [hat_eq, hpoly7]
    push_cast
    have hsp : (2 * ((u : ℝ) + ((p3 / 3 : ℕ) : ℝ) + ((p5 / 5 : ℕ) : ℝ) + ((p7 / 7 : ℕ) : ℝ) +
          ((p9 / 9 : ℕ) : ℝ) + ((p11 / 11 : ℕ) : ℝ) + ((p13 / 13 : ℕ) : ℝ))) / 1000000000000 -
        2 * (U + U * U ^ 2 / 3 + U * U ^ 2 * U ^ 2 / 5 + U * U ^ 2 * U ^ 2 * U ^ 2 / 7 +
          U * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 / 9 + U * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 / 11 +
          U * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 / 13) =
      2 * (((u : ℝ) / 1000000000000 - U) +
        (((p3 / 3 : ℕ) : ℝ) / 1000000000000 - U * U ^ 2 / 3) +
        (((p5 / 5 : ℕ) : ℝ) / 1000000000000 - U * U ^ 2 * U ^ 2 / 5) +
        (((p7 / 7 : ℕ) : ℝ) / 1000000000000 - U * U ^ 2 * U ^ 2 * U ^ 2 / 7) +
        (((p9 / 9 : ℕ) : ℝ) / 1000000000000 - U * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 / 9) +
        (((p11 / 11 : ℕ) : ℝ) / 1000000000000 - U * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 / 11) +
        (((p13 / 13 : ℕ) : ℝ) / 1000000000000 -
          U * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 / 13)) := by ring
    rw [hsp, abs_mul, abs_two]
    have hsum7 : ∀ x1 x2 x3 x4 x5 x6 x7 : ℝ,
        |x1 + x2 + x3 + x4 + x5 + x6 + x7| ≤
          |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| := fun x1 x2 x3 x4 x5 x6 x7 ↦ by
      linarith [abs_add_le (x1 + x2 + x3 + x4 + x5 + x6) x7,
        abs_add_le (x1 + x2 + x3 + x4 + x5) x6, abs_add_le (x1 + x2 + x3 + x4) x5,
        abs_add_le (x1 + x2 + x3) x4, abs_add_le (x1 + x2) x3, abs_add_le x1 x2]
    refine (mul_le_mul_of_nonneg_left (hsum7 _ _ _ _ _ _ _) (by norm_num)).trans ?_
    norm_num at hd3 hd5 hd7 hd9 hd11 hd13
    linarith
  have htay := PaperLib.NumberTheory.ExplicitPrimeAbundancy.abs_log_one_add_div_one_sub_sub_sum_le
    (u := U) (by rw [abs_of_nonneg hU0]; linarith) 7
  have htay_num : 2 * |U| ^ (2 * 7 + 1) / (1 - |U|) ≤ 100 / 1000000000000 := by
    rw [abs_of_nonneg hU0]
    have hpow : U ^ 15 ≤ (1 / 5 : ℝ) ^ 15 := pow_le_pow_left₀ hU0 hU_le 15
    calc 2 * U ^ 15 / (1 - U) ≤ 2 * (1 / 5 : ℝ) ^ 15 / (4 / 5) :=
          div_le_div₀ (by positivity) (by linarith) (by norm_num) (by linarith)
      _ ≤ 100 / 1000000000000 := by norm_num
  have hsp : ((atanh2Ms u : ℕ) : ℝ) / 1000000000000 - Real.log ((1 + U) / (1 - U)) =
      (((atanh2Ms u : ℕ) : ℝ) / 1000000000000 - poly7) -
      (Real.log ((1 + U) / (1 - U)) - poly7) := by ring
  rw [hsp]; exact (abs_sub _ _).trans (by linarith)

/-- Soundness of `logFix` for `1 ≤ a / 10^9 ≤ 500000`. -/
theorem logFix_sound {a : ℕ} (ha_lo : 1000000000 ≤ a) (ha_hi : a ≤ 500000000000000) :
    |((logFix a : ℕ) : ℝ) / 1000000000 - Real.log ((a : ℝ) / 1000000000)| ≤
      2 / 1000000000 := by
  have hred := logFixReduce_spec 20 0 1000000000 a (by simp) (by omega) (by omega)
  set kp := logFixReduce 20 0 1000000000 a
  set k := kp.1
  set p := kp.2
  have hp_eq : p = 2 ^ k * 1000000000 := hred.1
  have hk_le : k ≤ 20 := by simpa using hred.2.1
  have hlo : 2 * p ≤ 3 * a := hred.2.2.1
  have hhi : 3 * a ≤ 4 * p := hred.2.2.2
  have hp_pos : 0 < p := by rw [hp_eq]; positivity
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  set isGe := Nat.ble p a
  set d := cond isGe (a - p) (p - a)
  set U : ℝ := |(a : ℝ) - (p : ℝ)| / ((a : ℝ) + (p : ℝ))
  have hd_real : (d : ℝ) = |(a : ℝ) - (p : ℝ)| := by
    rcases Bool.eq_false_or_eq_true isGe with h | h
    · have hle : p ≤ a := ble_true_iff' h
      dsimp [d]; rw [h, Bool.cond_true, Nat.cast_sub hle]
      rw [abs_of_nonneg (by linarith [show (p : ℝ) ≤ (a : ℝ) by exact_mod_cast hle])]
    · have hlt : a < p := ble_false_iff' h
      dsimp [d]; rw [h, Bool.cond_false, Nat.cast_sub hlt.le]
      rw [abs_of_neg (by linarith [show (a : ℝ) < (p : ℝ) by exact_mod_cast hlt])]; ring
  have hU0 : 0 ≤ U := by positivity
  have hU_le : U ≤ 1 / 5 := by
    dsimp [U]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (a : ℝ) + (p : ℝ)), abs_le]
    have hlo' : 2 * (p : ℝ) ≤ 3 * (a : ℝ) := by exact_mod_cast hlo
    have hhi' : 3 * (a : ℝ) ≤ 4 * (p : ℝ) := by exact_mod_cast hhi
    constructor <;> linarith
  set u := (d * 1000000000000) / (a + p)
  have hu_le : u ≤ 1000000000000 := by
    dsimp [u]
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have hd_le : d ≤ a + p := by
      rcases Bool.eq_false_or_eq_true isGe with h | h
      · dsimp [d]; rw [h, Bool.cond_true]; omega
      · dsimp [d]; rw [h, Bool.cond_false]; omega
    nlinarith
  have heU : |(u : ℝ) / 1000000000000 - U| ≤ 1 / 1000000000000 := by
    have h1 := abs_natDiv_scale_le (a := d * 1000000000000) (b := a + p) (by omega)
      (by norm_num : (0 : ℝ) < 1000000000000)
    have hrew : ((d * 1000000000000 : ℕ) : ℝ) / ((a + p : ℕ) : ℝ) / 1000000000000 = U := by
      dsimp [U]; rw [← hd_real, Nat.cast_mul, Nat.cast_add]; push_cast
      field_simp [show (a : ℝ) + (p : ℝ) ≠ 0 by linarith]
    rwa [hrew] at h1
  have hatanh_log := atanh2Ms_sound hu_le hU0 hU_le heU
  have hlog_split : Real.log ((a : ℝ) / 1000000000) =
      (k : ℝ) * Real.log 2 +
        (if isGe then Real.log ((1 + U) / (1 - U)) else -Real.log ((1 + U) / (1 - U))) := by
    have ha_p : (a : ℝ) / 1000000000 = (2 : ℝ) ^ k * ((a : ℝ) / (p : ℝ)) := by
      have hp_r : (p : ℝ) = (2 : ℝ) ^ k * 1000000000 := by exact_mod_cast hp_eq
      rw [hp_r]; field_simp
    rw [ha_p, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    congr 1
    rcases Bool.eq_false_or_eq_true isGe with h | h
    · have hle : p ≤ a := ble_true_iff' h
      have hratio : (1 + U) / (1 - U) = (a : ℝ) / (p : ℝ) := by
        dsimp [U]
        rw [abs_of_nonneg (by linarith [show (p : ℝ) ≤ (a : ℝ) by exact_mod_cast hle])]
        have hap : (a : ℝ) + (p : ℝ) ≠ 0 := by linarith
        have h1m : 1 - ((a : ℝ) - (p : ℝ)) / ((a : ℝ) + (p : ℝ)) =
            2 * (p : ℝ) / ((a : ℝ) + (p : ℝ)) := by field_simp [hap]; ring
        have h1p : 1 + ((a : ℝ) - (p : ℝ)) / ((a : ℝ) + (p : ℝ)) =
            2 * (a : ℝ) / ((a : ℝ) + (p : ℝ)) := by field_simp [hap]; ring
        rw [h1p, h1m]; field_simp [hap, hp_rpos.ne']
      rw [h]; simp only [↓reduceIte, hratio]
    · have hlt : a < p := ble_false_iff' h
      have hratio : (1 + U) / (1 - U) = (p : ℝ) / (a : ℝ) := by
        dsimp [U]
        rw [abs_of_neg (by linarith [show (a : ℝ) < (p : ℝ) by exact_mod_cast hlt])]
        have hap : (a : ℝ) + (p : ℝ) ≠ 0 := by linarith
        have h1m : 1 - -((a : ℝ) - (p : ℝ)) / ((a : ℝ) + (p : ℝ)) =
            2 * (a : ℝ) / ((a : ℝ) + (p : ℝ)) := by field_simp [hap]; ring
        have h1p : 1 + -((a : ℝ) - (p : ℝ)) / ((a : ℝ) + (p : ℝ)) =
            2 * (p : ℝ) / ((a : ℝ) + (p : ℝ)) := by field_simp [hap]; ring
        rw [h1p, h1m]; field_simp [hap, ha_pos.ne']
      rw [h]; simp only [Bool.false_eq_true, ↓reduceIte, hratio]
      rw [Real.log_div hp_rpos.ne' ha_pos.ne', Real.log_div ha_pos.ne' hp_rpos.ne']
      ring
  set atanh2 := atanh2Ms u
  set base := k * 693147180560
  set resMs := cond isGe (base + atanh2) (base - atanh2)
  have hresMs_real : (resMs : ℝ) / 1000000000000 =
      (k : ℝ) * (693147180560 / 1000000000000) +
        (if isGe then (atanh2 : ℝ) / 1000000000000 else -((atanh2 : ℝ) / 1000000000000)) := by
    rcases Bool.eq_false_or_eq_true isGe with h | h
    · dsimp [resMs]; rw [h, Bool.cond_true]
      simp only [↓reduceIte, Nat.cast_add, add_div, base, Nat.cast_mul, Nat.cast_ofNat]
      ring
    · have hlt : a < p := ble_false_iff' h
      have hk1 : 1 ≤ k := by
        by_contra h0; push Not at h0
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero, one_mul] at hp_eq
        omega
      have hat_le : (atanh2 : ℝ) / 1000000000000 ≤ (base : ℝ) / 1000000000000 := by
        have hlog_le : Real.log ((1 + U) / (1 - U)) ≤ 1 / 2 := by
          have hrat_pos : 0 < (1 + U) / (1 - U) := _root_.div_pos (by linarith) (by linarith)
          have hrat_le : (1 + U) / (1 - U) ≤ 3 / 2 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          calc Real.log ((1 + U) / (1 - U)) ≤ Real.log (3 / 2) :=
                Real.log_le_log hrat_pos hrat_le
            _ ≤ 3 / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
            _ = 1 / 2 := by norm_num
        have hat_bd : (atanh2 : ℝ) / 1000000000000 ≤ 1 / 2 + 140 / 1000000000000 := by
          linarith [(abs_le.mp hatanh_log).2]
        have hbase_ge : 693147180560 / 1000000000000 ≤ (base : ℝ) / 1000000000000 := by
          dsimp [base]; rw [Nat.cast_mul]
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          nlinarith
        linarith
      have hat_nat : atanh2 ≤ base := by
        have := (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 1000000000000)).mp hat_le
        exact_mod_cast this
      dsimp [resMs]; rw [h, Bool.cond_false]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_sub hat_nat,
        sub_div, base, Nat.cast_mul, Nat.cast_ofNat]
      ring
  have hresMs_err : |(resMs : ℝ) / 1000000000000 - Real.log ((a : ℝ) / 1000000000)| ≤
      200 / 1000000000000 := by
    rw [hresMs_real, hlog_split]
    have hk_err : |(k : ℝ) * (693147180560 / 1000000000000) - (k : ℝ) * Real.log 2| ≤
        20 / 1000000000000 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_sub_comm]
      have hk_r : (k : ℝ) ≤ 20 := by exact_mod_cast hk_le
      calc (k : ℝ) * |Real.log 2 - 693147180560 / 1000000000000|
          ≤ 20 * (1 / 1000000000000) :=
            _root_.mul_le_mul hk_r abs_log_two_sub_ms_le (abs_nonneg _) (by norm_num)
        _ = 20 / 1000000000000 := by ring
    have hpm_err : |(if isGe then (atanh2 : ℝ) / 1000000000000
          else -((atanh2 : ℝ) / 1000000000000)) -
        (if isGe then Real.log ((1 + U) / (1 - U)) else -Real.log ((1 + U) / (1 - U)))| ≤
        140 / 1000000000000 := by
      rcases Bool.eq_false_or_eq_true isGe with h | h
      · rw [h]; simp only [↓reduceIte]; exact hatanh_log
      · rw [h]
        simp only [Bool.false_eq_true, ↓reduceIte,
          show -((atanh2 : ℝ) / 1000000000000) - -Real.log ((1 + U) / (1 - U)) =
            -((atanh2 : ℝ) / 1000000000000 - Real.log ((1 + U) / (1 - U))) by ring, abs_neg]
        exact hatanh_log
    have hsp : ((k : ℝ) * (693147180560 / 1000000000000) +
          (if isGe then (atanh2 : ℝ) / 1000000000000 else -((atanh2 : ℝ) / 1000000000000))) -
        ((k : ℝ) * Real.log 2 +
          (if isGe then Real.log ((1 + U) / (1 - U)) else -Real.log ((1 + U) / (1 - U)))) =
        ((k : ℝ) * (693147180560 / 1000000000000) - (k : ℝ) * Real.log 2) +
        ((if isGe then (atanh2 : ℝ) / 1000000000000 else -((atanh2 : ℝ) / 1000000000000)) -
          (if isGe then Real.log ((1 + U) / (1 - U)) else -Real.log ((1 + U) / (1 - U)))) := by
      ring
    rw [hsp]
    exact (abs_add_le _ _).trans (by linarith)
  have hlog_eq : logFix a = resMs / 1000 := rfl
  rw [hlog_eq]
  have hdiv1000 := abs_natDiv_scale_le (a := resMs) (b := 1000) (by omega)
    (by norm_num : (0 : ℝ) < 1000000000)
  have hdiv' : |((resMs / 1000 : ℕ) : ℝ) / 1000000000 - (resMs : ℝ) / 1000000000000| ≤
      1 / 1000000000 := by
    have : ((resMs : ℝ) / (1000 : ℕ)) / 1000000000 = (resMs : ℝ) / 1000000000000 := by
      push_cast; ring
    rwa [this] at hdiv1000
  have hsp : ((resMs / 1000 : ℕ) : ℝ) / 1000000000 - Real.log ((a : ℝ) / 1000000000) =
      (((resMs / 1000 : ℕ) : ℝ) / 1000000000 - (resMs : ℝ) / 1000000000000) +
      ((resMs : ℝ) / 1000000000000 - Real.log ((a : ℝ) / 1000000000)) := by ring
  rw [hsp]
  exact (abs_add_le _ _).trans (by linarith)

private lemma abs_log_two_pi_e_sub_fix_le :
    |Real.log (2 * Real.pi * Real.exp 1) - (2837877066 : ℝ) / 1000000000| ≤ 3 / 1000000000 := by
  have hlo := logFix_sound (a := 3141592653) (by omega) (by omega)
  have hhi := logFix_sound (a := 3141592654) (by omega) (by omega)
  have hv_lo : logFix 3141592653 = 1144729885 := rfl
  have hv_hi : logFix 3141592654 = 1144729885 := rfl
  rw [hv_lo] at hlo
  rw [hv_hi] at hhi
  have hpi_lo : (3141592653 : ℝ) / 1000000000 < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (3141592654 : ℝ) / 1000000000 := by linarith [Real.pi_lt_d20]
  have hlog_pi_lo : Real.log ((3141592653 : ℝ) / 1000000000) ≤ Real.log Real.pi :=
    Real.log_le_log (by norm_num) hpi_lo.le
  have hlog_pi_hi : Real.log Real.pi ≤ Real.log ((3141592654 : ℝ) / 1000000000) :=
    Real.log_le_log Real.pi_pos hpi_hi.le
  have hlog_pi : |Real.log Real.pi - (1144729885 : ℝ) / 1000000000| ≤ 2 / 1000000000 := by
    rw [abs_le] at hlo hhi ⊢
    constructor <;> norm_num at hlo hhi ⊢ <;> linarith
  have hlog2 : |Real.log 2 - (693147181 : ℝ) / 1000000000| ≤ 1 / 1000000000 := by
    rw [abs_le]
    have h2 := abs_le.mp abs_log_two_sub_ms_le
    constructor <;> linarith
  have hsplit : Real.log (2 * Real.pi * Real.exp 1) = Real.log 2 + Real.log Real.pi + 1 := by
    rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne',
      Real.log_mul two_ne_zero Real.pi_pos.ne', Real.log_exp]
  rw [hsplit]
  rw [abs_le] at hlog_pi hlog2 ⊢
  constructor <;> linarith

/-! ### Soundness of `expNegFix` -/

/-- Output of `expNegFix` is at most `10^9`. -/
theorem expNegFix_le_scale (x : ℕ) : expNegFix x ≤ 1000000000 := by
  dsimp [expNegFix]
  exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)

private lemma exp_neg_horner_step {r e d : ℕ} {E err : ℝ}
    (hd : 0 < d) (hr : r ≤ 693147181) (he : e ≤ 1000000000)
    (herr : |(e : ℝ) / 1000000000 - E| ≤ err) :
    1000000000 - ((r * e) / 1000000000) / d ≤ 1000000000 ∧
    |((1000000000 - ((r * e) / 1000000000) / d : ℕ) : ℝ) / 1000000000 -
        (1 - ((r : ℝ) / 1000000000) * E / (d : ℝ))| ≤
      (err + 1 / 1000000000) / (d : ℝ) + 1 / 1000000000 := by
  have hrS : r ≤ 1000000000 := hr.trans (by norm_num)
  have heY : |(r : ℝ) / (1000000000 : ℕ) - (r : ℝ) / 1000000000| ≤
      (0 : ℝ) / (1000000000 : ℕ) := by simp
  have h := PaperLib.NumberTheory.ExplicitPrimeAbundancy.hornerNegStep_err
    (S := 1000000000) (by norm_num) hd hrS he (by positivity)
    ((div_le_one (by norm_num)).mpr (by exact_mod_cast hrS)) heY herr
  simpa only [Nat.cast_ofNat, zero_add] using h

/-- Soundness of `expNegFix` for `0 ≤ x / 10^9 ≤ 20`. -/
theorem expNegFix_sound {x : ℕ} (hx : x ≤ 20000000000) :
    |((expNegFix x : ℕ) : ℝ) / 1000000000 - Real.exp (-((x : ℝ) / 1000000000))| ≤
      50 / 1000000000 := by
  set k : ℕ := x / 693147181
  set r : ℕ := x % 693147181
  have hk_le : k ≤ 29 := by dsimp [k]; rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
  have hr_lt : r < 693147181 := Nat.mod_lt x (by omega)
  have hx_eq : x = k * 693147181 + r := (Nat.div_add_mod' x 693147181).symm
  set R : ℝ := (r : ℝ) / 1000000000
  have hR0 : 0 ≤ R := by positivity
  have hR_le : R ≤ 7 / 10 := by
    dsimp [R]; rw [div_le_iff₀ (by norm_num)]
    have : (r : ℝ) ≤ 693147181 := by exact_mod_cast hr_lt.le
    linarith
  set e9 := 1000000000 - r / 9
  set E9 : ℝ := 1 - R / 9
  have he9_le : e9 ≤ 1000000000 := Nat.sub_le _ _
  have he9_err : |(e9 : ℝ) / 1000000000 - E9| ≤ 1 / 1000000000 := by
    have hdiv_le : r / 9 ≤ 1000000000 := by omega
    have heq : (e9 : ℝ) / 1000000000 = 1 - ((r / 9 : ℕ) : ℝ) / 1000000000 := by
      dsimp [e9]; rw [Nat.cast_sub hdiv_le, sub_div]; norm_num
    rw [heq, show (1 - ((r / 9 : ℕ) : ℝ) / 1000000000) - E9 =
        -(((r / 9 : ℕ) : ℝ) / 1000000000 - R / 9) by dsimp [E9]; ring, abs_neg]
    have := abs_natDiv_scale_le (a := r) (b := 9) (by omega) (by norm_num : (0 : ℝ) < 1000000000)
    have hrew : ((r : ℝ) / (9 : ℕ)) / 1000000000 = R / 9 := by dsimp [R]; ring
    rwa [hrew] at this
  set e8 := 1000000000 - ((r * e9) / 1000000000) / 8
  set E8 : ℝ := 1 - R * E9 / 8
  have h8 := exp_neg_horner_step (d := 8) (by omega) hr_lt.le he9_le he9_err
  have he8_err : |(e8 : ℝ) / 1000000000 - E8| ≤ 2 / 1000000000 :=
    le_trans (by simpa [e8, E8, R] using h8.2) (by norm_num)
  set e7 := 1000000000 - ((r * e8) / 1000000000) / 7
  set E7 : ℝ := 1 - R * E8 / 7
  have h7 := exp_neg_horner_step (d := 7) (by omega) hr_lt.le h8.1 he8_err
  have he7_err : |(e7 : ℝ) / 1000000000 - E7| ≤ 2 / 1000000000 :=
    le_trans (by simpa [e7, E7, R] using h7.2) (by norm_num)
  set e6 := 1000000000 - ((r * e7) / 1000000000) / 6
  set E6 : ℝ := 1 - R * E7 / 6
  have h6 := exp_neg_horner_step (d := 6) (by omega) hr_lt.le h7.1 he7_err
  have he6_err : |(e6 : ℝ) / 1000000000 - E6| ≤ 2 / 1000000000 :=
    le_trans (by simpa [e6, E6, R] using h6.2) (by norm_num)
  set e5 := 1000000000 - ((r * e6) / 1000000000) / 5
  set E5 : ℝ := 1 - R * E6 / 5
  have h5 := exp_neg_horner_step (d := 5) (by omega) hr_lt.le h6.1 he6_err
  have he5_err : |(e5 : ℝ) / 1000000000 - E5| ≤ 2 / 1000000000 :=
    le_trans (by simpa [e5, E5, R] using h5.2) (by norm_num)
  set e4 := 1000000000 - ((r * e5) / 1000000000) / 4
  set E4 : ℝ := 1 - R * E5 / 4
  have h4 := exp_neg_horner_step (d := 4) (by omega) hr_lt.le h5.1 he5_err
  have he4_err : |(e4 : ℝ) / 1000000000 - E4| ≤ 2 / 1000000000 :=
    le_trans (by simpa [e4, E4, R] using h4.2) (by norm_num)
  set e3 := 1000000000 - ((r * e4) / 1000000000) / 3
  set E3 : ℝ := 1 - R * E4 / 3
  have h3 := exp_neg_horner_step (d := 3) (by omega) hr_lt.le h4.1 he4_err
  have he3_err : |(e3 : ℝ) / 1000000000 - E3| ≤ 2 / 1000000000 :=
    le_trans (by simpa [e3, E3, R] using h3.2) (by norm_num)
  set e2 := 1000000000 - ((r * e3) / 1000000000) / 2
  set E2 : ℝ := 1 - R * E3 / 2
  have h2 := exp_neg_horner_step (d := 2) (by omega) hr_lt.le h3.1 he3_err
  have he2_err : |(e2 : ℝ) / 1000000000 - E2| ≤ 3 / 1000000000 :=
    le_trans (by simpa [e2, E2, R] using h2.2) (by norm_num)
  set e1 := 1000000000 - (r * e2) / 1000000000
  set E1 : ℝ := 1 - R * E2
  have h1 := exp_neg_horner_step (d := 1) (by omega) hr_lt.le h2.1 he2_err
  have he1_err : |(e1 : ℝ) / 1000000000 - E1| ≤ 5 / 1000000000 := by
    have hb := h1.2
    rw [Nat.div_one, Nat.cast_one, div_one, div_one] at hb
    exact le_trans (by simpa [e1, E1, R] using hb) (by norm_num)
  have hsum10 : ∑ j ∈ Finset.range 10, (-R) ^ j / (Nat.factorial j : ℝ) = E1 := by
    dsimp [E1, E2, E3, E4, E5, E6, E7, E8, E9]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num; ring
  have he1_poly :
      |(e1 : ℝ) / 1000000000 - ∑ j ∈ Finset.range 10, (-R) ^ j / (Nat.factorial j : ℝ)| ≤
      5 / 1000000000 := by rwa [hsum10]
  have htay := Real.exp_bound (x := -R) (by rw [abs_neg, abs_of_nonneg hR0]; linarith) (n := 10)
    (by omega)
  have htay_num : |-R| ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) ≤
      9 / 1000000000 := by
    rw [abs_neg, abs_of_nonneg hR0]
    have hpow : R ^ 10 ≤ (7 / 10 : ℝ) ^ 10 := pow_le_pow_left₀ hR0 hR_le 10
    calc R ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10))
        ≤ (7 / 10 : ℝ) ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ 9 / 1000000000 := by norm_num [Nat.factorial]
  have he1_exp : |(e1 : ℝ) / 1000000000 - Real.exp (-R)| ≤ 14 / 1000000000 := by
    have hsp : (e1 : ℝ) / 1000000000 - Real.exp (-R) =
        ((e1 : ℝ) / 1000000000 - ∑ j ∈ Finset.range 10, (-R) ^ j / (Nat.factorial j : ℝ)) -
        (Real.exp (-R) - ∑ j ∈ Finset.range 10, (-R) ^ j / (Nat.factorial j : ℝ)) := by ring
    rw [hsp]; exact (abs_sub _ _).trans (by linarith)
  have hexp_eq : expNegFix x = e1 / (2 ^ k) := rfl
  rw [hexp_eq]
  have h2k_pos : 0 < 2 ^ k := by positivity
  have hdiv2k := abs_natDiv_scale_le (a := e1) h2k_pos (by norm_num : (0 : ℝ) < 1000000000)
  have hdiv2k' : |((e1 / (2 ^ k) : ℕ) : ℝ) / 1000000000 -
      ((e1 : ℝ) / 1000000000) / (2 : ℝ) ^ k| ≤ 1 / 1000000000 := by
    have : ((e1 : ℝ) / ((2 ^ k : ℕ) : ℝ)) / 1000000000 =
        ((e1 : ℝ) / 1000000000) / (2 : ℝ) ^ k := by
      rw [Nat.cast_pow, Nat.cast_ofNat]; ring
    rwa [this] at hdiv2k
  have hdiv_exp : |((e1 : ℝ) / 1000000000) / (2 : ℝ) ^ k - Real.exp (-R) / (2 : ℝ) ^ k| ≤
      14 / 1000000000 := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
    have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    calc |(e1 : ℝ) / 1000000000 - Real.exp (-R)| / (2 : ℝ) ^ k
        ≤ |(e1 : ℝ) / 1000000000 - Real.exp (-R)| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) h2k_ge
      _ ≤ 14 / 1000000000 := by rw [div_one]; exact he1_exp
  have hpow_exp : Real.exp (-R) / (2 : ℝ) ^ k = Real.exp (-((k : ℝ) * Real.log 2 + R)) := by
    have hk2 : Real.exp (-((k : ℝ) * Real.log 2)) = ((2 : ℝ) ^ k)⁻¹ := by
      rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
    rw [neg_add, Real.exp_add, hk2, div_eq_mul_inv, mul_comm]
  have hshift : |Real.exp (-((k : ℝ) * Real.log 2 + R)) - Real.exp (-((x : ℝ) / 1000000000))| ≤
      30 / 1000000000 := by
    refine (PaperLib.NumberTheory.ExplicitPrimeAbundancy.abs_exp_neg_sub_exp_neg_le
      (by positivity) (by positivity)).trans ?_
    have hx_r : (x : ℝ) / 1000000000 = (k : ℝ) * (693147181 / 1000000000) + R := by
      have hxr : (x : ℝ) = (k : ℝ) * 693147181 + (r : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) hx_eq
        simpa using this
      dsimp [R]; rw [hxr, add_div, mul_div_assoc]
    rw [hx_r, show (k : ℝ) * Real.log 2 + R - ((k : ℝ) * (693147181 / 1000000000) + R) =
        (k : ℝ) * (Real.log 2 - 693147181 / 1000000000) by ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    have hlog2 : |Real.log 2 - 693147181 / 1000000000| ≤ 1 / 1000000000 := by
      have h2 := abs_le.mp abs_log_two_sub_ms_le
      rw [abs_le]; constructor <;> linarith
    have hk_r : (k : ℝ) ≤ 29 := by exact_mod_cast hk_le
    calc (k : ℝ) * |Real.log 2 - 693147181 / 1000000000|
        ≤ 29 * (1 / 1000000000) := _root_.mul_le_mul hk_r hlog2 (abs_nonneg _) (by norm_num)
      _ ≤ 30 / 1000000000 := by norm_num
  have hsp : ((e1 / (2 ^ k) : ℕ) : ℝ) / 1000000000 - Real.exp (-((x : ℝ) / 1000000000)) =
      (((e1 / (2 ^ k) : ℕ) : ℝ) / 1000000000 - ((e1 : ℝ) / 1000000000) / (2 : ℝ) ^ k) +
      (((e1 : ℝ) / 1000000000) / (2 : ℝ) ^ k - Real.exp (-R) / (2 : ℝ) ^ k) +
      (Real.exp (-((k : ℝ) * Real.log 2 + R)) - Real.exp (-((x : ℝ) / 1000000000))) := by
    rw [hpow_exp]; ring
  rw [hsp]
  have htri3 : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c ↦ by
    linarith [abs_add_le (a + b) c, abs_add_le a b]
  exact (htri3 _ _ _).trans (by linarith)

/-! ### Riemann–Siegel Phase and Soundness of `thetaFix` -/

/-- The Riemann–Siegel phase function
`ϑ(t) = Im(logGamma (1/4 + i t / 2)) - (t / 2) * log π`. -/
@[expose] noncomputable def riemannSiegelTheta (t : ℝ) : ℝ :=
  (TauCeti.logGamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).im - (t / 2) * Real.log Real.pi

/-- Phase identity relating `riemannSiegelTheta` and `Complex.Gammaℝ` on the critical line. -/
theorem exp_riemannSiegelTheta_mul_I (t : ℝ) :
    Complex.exp ((riemannSiegelTheta t : ℂ) * I) =
      Complex.Gammaℝ (1 / 2 + (t : ℂ) * I) / (‖Complex.Gammaℝ (1 / 2 + (t : ℂ) * I)‖ : ℂ) := by
  set s : ℂ := 1 / 2 + (t : ℂ) * I
  set z : ℂ := (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I
  have hs2 : s / 2 = z := by
    dsimp [s, z]
    push_cast
    ring
  have hz_slit : z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [z]))
  have hGamma : Complex.Gamma (s / 2) = Complex.exp (TauCeti.logGamma z) := by
    rw [hs2, TauCeti.exp_logGamma hz_slit]
  have hpi : (Real.pi : ℂ) ^ (-s / 2) = Complex.exp ((Real.log Real.pi : ℂ) * (-s / 2)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'),
      ← Complex.ofReal_log Real.pi_pos.le]
  set w : ℂ := (Real.log Real.pi : ℂ) * (-s / 2) + TauCeti.logGamma z
  have hGR : Complex.Gammaℝ s = Complex.exp w := by
    rw [Complex.Gammaℝ_def, hpi, hGamma, ← Complex.exp_add]
  have hw_im : w.im = riemannSiegelTheta t := by
    dsimp [w, riemannSiegelTheta, s, z]
    simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, neg_div, neg_im,
      div_ofNat_im, one_div, inv_im, im_ofNat, neg_zero, zero_div, zero_add, I_im]
    ring
  rw [hGR, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub]
  congr 1
  apply Complex.ext <;> simp [hw_im]

private lemma sub_cube_div_three_le_arctan {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 3 / 3 ≤ Real.arctan u := by
  let f : ℝ → ℝ := fun x ↦ Real.arctan x - (x - x ^ 3 / 3)
  have hderiv : ∀ x : ℝ, HasDerivAt f (x ^ 4 / (1 + x ^ 2)) x := fun x ↦ by
    have h1 := Real.hasDerivAt_arctan x
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (x ^ 2) x :=
      ((hasDerivAt_pow 3 x).div_const (3 : ℝ)).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun y : ℝ ↦ y - y ^ 3 / 3) (1 - x ^ 2) x :=
      (hasDerivAt_id x).sub hp
    refine (h1.sub h2).congr_deriv ?_
    have hpos : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
    field_simp [hpos]
    ring
  have hmono : Monotone f :=
    monotone_of_deriv_nonneg (fun x ↦ (hderiv x).differentiableAt) fun x ↦ by
      rw [(hderiv x).deriv]
      positivity
  have h0 : f 0 ≤ f u := hmono hu
  simp only [f, Real.arctan_zero] at h0
  linarith

/-- Explicit asymptotic bound for `riemannSiegelTheta t` when `t ≥ 10`. -/
theorem abs_riemannSiegelTheta_sub_asymp_le {t : ℝ} (ht : 10 ≤ t) :
    |riemannSiegelTheta t -
      ((t / 2) * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 8 + 1 / (48 * t))| ≤
      1 / (5 * t ^ 2) := by
  have ht_pos : 0 < t := by linarith
  set z : ℂ := (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I
  have hz_re : z.re = 1 / 4 := by simp [z]
  have hz_im : z.im = t / 2 := by simp [z]
  have hz_re_pos : 0 < z.re := by linarith
  have hz_norm_sq : ‖z‖ ^ 2 = (1 / 16 : ℝ) + t ^ 2 / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im]
    ring
  have hz_norm_pos : 0 < ‖z‖ := by
    have hsq : 0 < ‖z‖ ^ 2 := by linarith [sq_pos_of_pos ht_pos]
    exact lt_of_le_of_ne (norm_nonneg z) (fun h ↦ by rw [← h] at hsq; norm_num at hsq)
  have hst := (Complex.abs_im_le_norm _).trans (norm_logGamma_sub_asymp_le_of_re_pos hz_re_pos)
  have hst_bd : 1 / (25 * ‖z‖ ^ 2) ≤ 4 / (25 * t ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hz_norm_sq]
  have hasymp_im :
      ((z - 1 / 2) * Complex.log z - z + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) +
        (12 * z)⁻¹).im =
      (t / 2) * Real.log ‖z‖ - Complex.arg z / 4 - t / 2 - 2 * t / (3 * (4 * t ^ 2 + 1)) := by
    have hinv_im : ((12 * z)⁻¹).im = -(2 * t) / (3 * (4 * t ^ 2 + 1)) := by
      rw [Complex.inv_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, map_mul,
        Complex.normSq_ofNat, ← Complex.sq_norm, hz_norm_sq, hz_im]
      have hne : (4 : ℝ) * t ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hne]
      ring
    simp only [add_im, sub_im, mul_im, ofReal_im, add_zero, Complex.log_re, Complex.log_im,
      one_div, inv_im, im_ofNat, neg_zero, zero_div, sub_zero, hz_im, hinv_im]
    norm_num
    rw [hz_re]
    ring
  have hst_im :
      |(TauCeti.logGamma z).im -
        ((t / 2) * Real.log ‖z‖ - Complex.arg z / 4 - t / 2 - 2 * t / (3 * (4 * t ^ 2 + 1)))| ≤
      4 / (25 * t ^ 2) := by
    rw [sub_im, hasymp_im] at hst
    exact hst.trans hst_bd
  have hlog_main :
      Real.log (t / (2 * Real.pi * Real.exp 1)) = Real.log (t / 2) - Real.log Real.pi - 1 := by
    have hrew : t / (2 * Real.pi * Real.exp 1) = (t / 2) / (Real.pi * Real.exp 1) := by ring
    rw [hrew, Real.log_div (by positivity) (by positivity),
      Real.log_mul Real.pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  have hlog_piece :
      |(t / 2) * (Real.log ‖z‖ - Real.log (t / 2)) - 1 / (16 * t)| ≤ 1 / (64 * t ^ 3) := by
    set x : ℝ := 1 / (4 * t ^ 2)
    have hx_pos : 0 < x := by positivity
    have hsq_eq : ‖z‖ ^ 2 = (t / 2) ^ 2 * (1 + x) := by
      rw [hz_norm_sq]
      dsimp [x]
      field_simp [ht_pos.ne']
      ring
    have hlog_diff : Real.log ‖z‖ - Real.log (t / 2) = Real.log (1 + x) / 2 := by
      have h1 : Real.log (‖z‖ ^ 2) = 2 * Real.log ‖z‖ := by
        rw [Real.log_pow]; norm_num
      have h2 : Real.log ((t / 2) ^ 2 * (1 + x)) = 2 * Real.log (t / 2) + Real.log (1 + x) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
      rw [hsq_eq, h2] at h1
      linarith only [h1]
    have hlog_hi : Real.log (1 + x) ≤ x := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x)
      linarith only [h1]
    have hlog_lo : x - x ^ 2 ≤ Real.log (1 + x) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + x)
      have h2 : x - x ^ 2 ≤ 1 - (1 + x)⁻¹ := by
        rw [sub_le_iff_le_add, show (1 - (1 + x)⁻¹ : ℝ) + x ^ 2 = 1 + x ^ 2 - (1 + x)⁻¹ by ring]
        have hpos : 0 < 1 + x := by positivity
        rw [le_sub_iff_add_le]
        have h3 : (x + (1 + x)⁻¹) * (1 + x) ≤ (1 + x ^ 2) * (1 + x) := by
          rw [add_mul, inv_mul_cancel₀ hpos.ne']
          have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx_pos.le 3
          linarith only [hx3, show x * (1 + x) + 1 = 1 + x + x ^ 2 by ring,
            show (1 + x ^ 2) * (1 + x) = 1 + x + x ^ 2 + x ^ 3 by ring]
        exact le_of_mul_le_mul_right h3 hpos
      linarith only [h1, h2]
    rw [hlog_diff, show (t / 2) * (Real.log (1 + x) / 2) - 1 / (16 * t) =
        (t / 4) * (Real.log (1 + x) - x) by dsimp [x]; field_simp [ht_pos.ne']; ring,
      abs_mul, abs_of_pos (by positivity : 0 < t / 4)]
    have habs : |Real.log (1 + x) - x| ≤ x ^ 2 := by
      rw [abs_le]; constructor <;> linarith only [hlog_hi, hlog_lo]
    calc (t / 4) * |Real.log (1 + x) - x|
        ≤ (t / 4) * x ^ 2 := mul_le_mul_of_nonneg_left habs (by positivity)
      _ = 1 / (64 * t ^ 3) := by dsimp [x]; field_simp [ht_pos.ne']; ring
  have harg_piece : |Real.pi / 8 - Complex.arg z / 4 - 1 / (8 * t)| ≤ 1 / (32 * t ^ 3) := by
    have habs_arg : |Complex.arg z| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_re_pos)
    have harg_eq : Complex.arg z = Real.arctan (2 * t) := by
      have htan := Complex.tan_arg z
      rw [hz_im, hz_re] at htan
      have hdiv : (t / 2) / (1 / 4 : ℝ) = 2 * t := by ring
      rw [hdiv] at htan
      rw [← htan, Real.arctan_tan (abs_lt.mp habs_arg).1 (abs_lt.mp habs_arg).2]
    have hsub_arg : Real.pi / 2 - Complex.arg z = Real.arctan (1 / (2 * t)) := by
      rw [harg_eq, one_div, Real.arctan_inv_of_pos (by positivity : 0 < 2 * t)]
    set u : ℝ := 1 / (2 * t)
    have hu_pos : 0 < u := by positivity
    have hat_hi : Real.arctan u ≤ u := Real.arctan_le_self hu_pos.le
    have hat_lo : u - u ^ 3 / 3 ≤ Real.arctan u := sub_cube_div_three_le_arctan hu_pos.le
    have hrew : Real.pi / 8 - Complex.arg z / 4 - 1 / (8 * t) =
        (1 / 4 : ℝ) * (Real.arctan u - u) := by
      have h1 : Real.pi / 8 - Complex.arg z / 4 = (1 / 4 : ℝ) * (Real.pi / 2 - Complex.arg z) := by
        ring
      rw [h1, hsub_arg]
      dsimp [u]
      ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have habs : |Real.arctan u - u| ≤ u ^ 3 := by
      rw [abs_le]
      have hu3 : 0 < u ^ 3 := pow_pos hu_pos 3
      constructor <;> linarith only [hat_hi, hat_lo, hu3]
    calc (1 / 4 : ℝ) * |Real.arctan u - u|
        ≤ (1 / 4 : ℝ) * u ^ 3 := mul_le_mul_of_nonneg_left habs (by norm_num)
      _ = 1 / (32 * t ^ 3) := by dsimp [u]; field_simp [ht_pos.ne']; ring
  have hinv_piece : |1 / (6 * t) - 2 * t / (3 * (4 * t ^ 2 + 1))| ≤ 1 / (24 * t ^ 3) := by
    have hne : (4 : ℝ) * t ^ 2 + 1 ≠ 0 := by positivity
    have heq : 1 / (6 * t) - 2 * t / (3 * (4 * t ^ 2 + 1)) = 1 / (6 * t * (4 * t ^ 2 + 1)) := by
      field_simp [ht_pos.ne', hne]
      ring
    rw [heq, abs_of_pos (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [ht_pos, show 1 * (6 * t * (4 * t ^ 2 + 1)) = 24 * t ^ 3 + 6 * t by ring]
  have hsp : riemannSiegelTheta t -
      ((t / 2) * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 8 + 1 / (48 * t)) =
      ((TauCeti.logGamma z).im -
        ((t / 2) * Real.log ‖z‖ - Complex.arg z / 4 - t / 2 - 2 * t / (3 * (4 * t ^ 2 + 1)))) +
      ((t / 2) * (Real.log ‖z‖ - Real.log (t / 2)) - 1 / (16 * t)) +
      (Real.pi / 8 - Complex.arg z / 4 - 1 / (8 * t)) +
      (1 / (6 * t) - 2 * t / (3 * (4 * t ^ 2 + 1))) := by
    dsimp [riemannSiegelTheta, z]
    rw [hlog_main]
    ring
  rw [hsp]
  have htri4 : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
    linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
  have hsum_bd : 4 / (25 * t ^ 2) + 1 / (64 * t ^ 3) + 1 / (32 * t ^ 3) + 1 / (24 * t ^ 3) ≤
      1 / (5 * t ^ 2) := by
    have ht3 : 1 / (64 * t ^ 3) + 1 / (32 * t ^ 3) + 1 / (24 * t ^ 3) = 17 / (192 * t ^ 3) := by
      field_simp [ht_pos.ne']; ring
    rw [add_assoc, add_assoc, ← add_assoc (1 / (64 * t ^ 3)), ht3]
    have hcmp : 17 / (192 * t ^ 3) ≤ 1 / (25 * t ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [ht, sq_pos_of_pos ht_pos]
    have h4 : 4 / (25 * t ^ 2) + 1 / (25 * t ^ 2) = 1 / (5 * t ^ 2) := by
      field_simp [ht_pos.ne']; ring
    linarith only [hcmp, h4]
  exact (htri4 _ _ _ _).trans
    (by linarith only [hst_im, hlog_piece, harg_piece, hinv_piece, hsum_bd])

/-- Soundness of `thetaFix m` as an approximation to `riemannSiegelTheta (m / 1000)`. -/
theorem thetaFix_sound {m : ℕ} (hm_lo : 13500 ≤ m) (hm_hi : m ≤ 2003000) :
    |fxVal (thetaFix m) - riemannSiegelTheta ((m : ℝ) / 1000)| ≤
      (((200000 * 1000000000) / (m * m) + (3 * m) / 1000 + 10 : ℕ) : ℝ) / 1000000000 := by
  set t : ℝ := (m : ℝ) / 1000
  have ht_ge : 10 ≤ t := by
    dsimp [t]; rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 10000 ≤ m)
  have ht_pos : 0 < t := by linarith
  have hasymp := abs_riemannSiegelTheta_sub_asymp_le ht_ge
  set lt := logFix (m * 1000000)
  have hlt := logFix_sound (a := m * 1000000) (by omega) (by omega)
  have hlt_eq : ((m * 1000000 : ℕ) : ℝ) / 1000000000 = t := by
    dsimp [t]; push_cast; ring
  rw [hlt_eq] at hlt
  set log2PiE : ℕ := 2837877066
  set pi8 : ℕ := 392699082
  set corr := (1000 * 1000000000) / (48 * m)
  have hcorr : |((corr : ℕ) : ℝ) / 1000000000 - 1 / (48 * t)| ≤ 1 / 1000000000 := by
    have h1 := abs_natDiv_scale_le (a := 1000 * 1000000000) (b := 48 * m) (by omega)
      (by norm_num : (0 : ℝ) < 1000000000)
    have hrew : ((1000 * 1000000000 : ℕ) : ℝ) / ((48 * m : ℕ) : ℝ) / 1000000000 =
        1 / (48 * t) := by
      dsimp [t]; push_cast; field_simp [show (m : ℝ) ≠ 0 by positivity]; ring
    rwa [hrew] at h1
  set isGe := Nat.ble log2PiE lt
  set diff := cond isGe (lt - log2PiE) (log2PiE - lt)
  set main := (m * diff) / 2000
  have hfx_eq : fxVal (thetaFix m) =
      (if isGe then (main : ℝ) / 1000000000 else -((main : ℝ) / 1000000000)) +
        (corr : ℝ) / 1000000000 - (pi8 : ℝ) / 1000000000 := by
    set P := cond isGe (main + corr) corr
    set Q := cond isGe pi8 (main + pi8)
    have hth : thetaFix m = match Nat.ble Q P with
        | true => (true, P - Q)
        | false => (false, Q - P) := rfl
    have hPQ : fxVal (match Nat.ble Q P with
        | true => (true, P - Q)
        | false => (false, Q - P)) = ((P : ℝ) - (Q : ℝ)) / 1000000000 := by
      rcases Bool.eq_false_or_eq_true (Nat.ble Q P) with h | h
      · rw [h]
        have hle' : Q ≤ P := ble_true_iff' h
        simp only [fxVal_true, Nat.cast_sub hle']
      · rw [h]
        have hlt' : P < Q := ble_false_iff' h
        simp only [fxVal_false, Nat.cast_sub hlt'.le]; ring
    rw [hth, hPQ]
    rcases Bool.eq_false_or_eq_true isGe with h | h
    · dsimp [P, Q]; rw [h]
      simp only [Bool.cond_true, ↓reduceIte, Nat.cast_add]; ring
    · dsimp [P, Q]; rw [h]
      simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte, Nat.cast_add]; ring
  have hmain_err : |(if isGe then (main : ℝ) / 1000000000 else -((main : ℝ) / 1000000000)) -
      (t / 2) * (((lt : ℝ) - (log2PiE : ℝ)) / 1000000000)| ≤ 1 / 1000000000 := by
    have hdiv := abs_natDiv_scale_le (a := m * diff) (b := 2000) (by omega)
      (by norm_num : (0 : ℝ) < 1000000000)
    have hdiv' : |(main : ℝ) / 1000000000 - (t / 2) * ((diff : ℝ) / 1000000000)| ≤
        1 / 1000000000 := by
      have : ((m * diff : ℕ) : ℝ) / (2000 : ℕ) / 1000000000 =
          (t / 2) * ((diff : ℝ) / 1000000000) := by dsimp [t]; push_cast; ring
      rwa [this] at hdiv
    rcases Bool.eq_false_or_eq_true isGe with h | h
    · have hle' : log2PiE ≤ lt := ble_true_iff' h
      have hdiff_r : (diff : ℝ) = (lt : ℝ) - (log2PiE : ℝ) := by
        dsimp [diff]; rw [h, Bool.cond_true, Nat.cast_sub hle']
      rw [h]; simp only [↓reduceIte]
      rwa [hdiff_r] at hdiv'
    · have hlt' : lt < log2PiE := ble_false_iff' h
      have hdiff_r : (diff : ℝ) = (log2PiE : ℝ) - (lt : ℝ) := by
        dsimp [diff]; rw [h, Bool.cond_false, Nat.cast_sub hlt'.le]
      rw [h]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show -((main : ℝ) / 1000000000) - (t / 2) * (((lt : ℝ) - (log2PiE : ℝ)) / 1000000000) =
          -((main : ℝ) / 1000000000 - (t / 2) * ((diff : ℝ) / 1000000000)) by rw [hdiff_r]; ring,
        abs_neg]
      exact hdiv'
  have hlog_rat : Real.log (t / (2 * Real.pi * Real.exp 1)) =
      Real.log t - Real.log (2 * Real.pi * Real.exp 1) :=
    Real.log_div ht_pos.ne' (by positivity)
  have hlog_diff : |((lt : ℝ) - (log2PiE : ℝ)) / 1000000000 -
      Real.log (t / (2 * Real.pi * Real.exp 1))| ≤ 5 / 1000000000 := by
    rw [hlog_rat, show ((lt : ℝ) - (log2PiE : ℝ)) / 1000000000 -
        (Real.log t - Real.log (2 * Real.pi * Real.exp 1)) =
        ((lt : ℝ) / 1000000000 - Real.log t) +
        (Real.log (2 * Real.pi * Real.exp 1) - (log2PiE : ℝ) / 1000000000) by ring]
    exact (abs_add_le _ _).trans (by
      have := abs_log_two_pi_e_sub_fix_le
      dsimp [log2PiE] at hlt this ⊢; linarith)
  have ht_mul_log : |(t / 2) * (((lt : ℝ) - (log2PiE : ℝ)) / 1000000000) -
      (t / 2) * Real.log (t / (2 * Real.pi * Real.exp 1))| ≤
      (((3 * m) / 1000 + 1 : ℕ) : ℝ) / 1000000000 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    calc (t / 2) * |((lt : ℝ) - (log2PiE : ℝ)) / 1000000000 -
            Real.log (t / (2 * Real.pi * Real.exp 1))|
        ≤ (t / 2) * (5 / 1000000000) := mul_le_mul_of_nonneg_left hlog_diff (by positivity)
      _ ≤ (((3 * m) / 1000 + 1 : ℕ) : ℝ) / 1000000000 := by
          have h1 := real_div_sub_natDiv_lt_one (3 * m) 1000 (by omega)
          push_cast at h1
          have h2 : (t / 2) * 5 ≤ (((3 * m) / 1000 : ℕ) : ℝ) + 1 := by dsimp [t]; linarith
          rw [show (t / 2) * (5 / (1000000000 : ℝ)) = (t / 2 * 5) / 1000000000 by ring]
          exact div_le_div_of_nonneg_right (by push_cast; linarith) (by norm_num)
  have hinv_t2 : 1 / (5 * t ^ 2) ≤
      (((200000 * 1000000000) / (m * m) + 1 : ℕ) : ℝ) / 1000000000 := by
    have h1 := real_div_sub_natDiv_lt_one (200000 * 1000000000) (m * m) (by positivity)
    have hrew : 1 / (5 * t ^ 2) =
        (((200000 * 1000000000 : ℕ) : ℝ) / ((m * m : ℕ) : ℝ)) / 1000000000 := by
      dsimp [t]; push_cast; field_simp [show (m : ℝ) ≠ 0 by positivity]; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by push_cast at h1 ⊢; linarith) (by norm_num)
  have hpi8 : |(pi8 : ℝ) / 1000000000 - Real.pi / 8| ≤ 1 / 1000000000 := by
    rw [abs_sub_comm]; exact abs_pi_div_eight_sub_fix_le
  have hsp : fxVal (thetaFix m) - riemannSiegelTheta t =
      ((if isGe then (main : ℝ) / 1000000000 else -((main : ℝ) / 1000000000)) -
        (t / 2) * (((lt : ℝ) - (log2PiE : ℝ)) / 1000000000)) +
      ((t / 2) * (((lt : ℝ) - (log2PiE : ℝ)) / 1000000000) -
        (t / 2) * Real.log (t / (2 * Real.pi * Real.exp 1))) +
      ((corr : ℝ) / 1000000000 - 1 / (48 * t)) -
      ((pi8 : ℝ) / 1000000000 - Real.pi / 8) -
      (riemannSiegelTheta t -
        ((t / 2) * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 8 + 1 / (48 * t))) := by
    rw [hfx_eq]; ring
  rw [hsp]
  have htri5 : ∀ a b c d e : ℝ, |a + b + c - d - e| ≤ |a| + |b| + |c| + |d| + |e| := by
    intro a b c d e
    linarith [abs_sub (a + b + c - d) e, abs_sub (a + b + c) d,
      abs_add_le (a + b) c, abs_add_le a b]
  refine (htri5 _ _ _ _ _).trans ?_
  have hrhs : (((200000 * 1000000000) / (m * m) + (3 * m) / 1000 + 10 : ℕ) : ℝ) / 1000000000 =
      (((200000 * 1000000000) / (m * m) + 1 : ℕ) : ℝ) / 1000000000 +
      (((3 * m) / 1000 + 1 : ℕ) : ℝ) / 1000000000 + 8 / 1000000000 := by
    push_cast; ring
  rw [hrhs]
  linarith [hmain_err, ht_mul_log, hcorr, hpi8, hasymp, hinv_t2]

/-- Coarse upper bound on `(thetaFix m).2` for `13.5 ≤ m / 1000 ≤ 2003`. -/
theorem thetaFix_mag_le {m : ℕ} (hm_lo : 13500 ≤ m) (hm_hi : m ≤ 2003000) :
    (thetaFix m).2 ≤ 6000000000000 := by
  have hsd := thetaFix_sound hm_lo hm_hi
  set t : ℝ := (m : ℝ) / 1000
  have ht_ge : 10 ≤ t := by
    dsimp [t]; rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 10000 ≤ m)
  have ht_le : t ≤ 2003 := by
    dsimp [t]; rw [div_le_iff₀ (by norm_num)]; exact_mod_cast hm_hi
  have hasymp := abs_riemannSiegelTheta_sub_asymp_le ht_ge
  have hlog_ub : |Real.log (t / (2 * Real.pi * Real.exp 1))| ≤ 5 := by
    have h2pe_lo : (16 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by
      have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by
        have := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 5
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial] at this
        norm_num at this; linarith
      nlinarith [Real.pi_gt_d4]
    have h2pe_hi : 2 * Real.pi * Real.exp 1 ≤ 19 := by
      have he : Real.exp 1 ≤ 3 := by
        have := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 5) (by omega)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial] at this
        rw [abs_le] at this; norm_num at this; linarith
      nlinarith [Real.pi_lt_d4, Real.pi_pos, Real.exp_pos 1]
    have hexp5_ge : (128 : ℝ) ≤ Real.exp 5 := by
      have := Real.sum_le_exp_of_nonneg (x := (5 : ℝ)) (by norm_num) 8
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.factorial] at this
      norm_num at this; linarith
    rw [abs_le]; constructor
    · have h1 : Real.exp (-5) ≤ t / (2 * Real.pi * Real.exp 1) := by
        have he5 : (1 / 100 : ℝ) ≤ t / (2 * Real.pi * Real.exp 1) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
        have hexp5 : Real.exp (-5) ≤ 1 / 100 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 5) (by norm_num)]
          linarith
        linarith
      rw [← Real.log_exp (-5)]
      exact Real.log_le_log (Real.exp_pos _) h1
    · have h2 : t / (2 * Real.pi * Real.exp 1) ≤ Real.exp 5 := by
        have h1 : t / (2 * Real.pi * Real.exp 1) ≤ 128 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        linarith
      rw [← Real.log_exp 5]
      exact Real.log_le_log (by positivity) h2
  have htheta_ub : |riemannSiegelTheta t| ≤ 5100 := by
    have hmain : |(t / 2) * Real.log (t / (2 * Real.pi * Real.exp 1))| ≤ 5010 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      nlinarith
    have hpi8 : |Real.pi / 8| ≤ 1 := by
      rw [abs_of_pos (by positivity)]; linarith [Real.pi_lt_d4]
    have h48 : |1 / (48 * t)| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one (by positivity)]; linarith
    have ht2 : 1 / (5 * t ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have hsp : riemannSiegelTheta t =
        (riemannSiegelTheta t -
          ((t / 2) * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 8 + 1 / (48 * t))) +
        (t / 2) * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 8 + 1 / (48 * t) := by ring
    rw [hsp]
    have htri4 : ∀ a b c d : ℝ, |a + b - c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
      linarith [abs_add_le (a + b - c) d, abs_sub (a + b) c, abs_add_le a b]
    exact (htri4 _ _ _ _).trans (by linarith)
  have herr_ub : (((200000 * 1000000000) / (m * m) + (3 * m) / 1000 + 10 : ℕ) : ℝ) /
      1000000000 ≤ 1 := by
    have h1 : (200000 * 1000000000) / (m * m) ≤ 2000000 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
      have hm2 : 13500 * 13500 ≤ m * m := by nlinarith
      nlinarith
    have h2 : (3 * m) / 1000 ≤ 10000 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
    rw [div_le_one (by norm_num)]
    exact_mod_cast (by omega :
      (200000 * 1000000000) / (m * m) + (3 * m) / 1000 + 10 ≤ 1000000000)
  have hfx_abs : |fxVal (thetaFix m)| ≤ 6000 := by
    have hsp : fxVal (thetaFix m) =
        (fxVal (thetaFix m) - riemannSiegelTheta t) + riemannSiegelTheta t := by ring
    rw [hsp]; exact (abs_add_le _ _).trans (by linarith)
  have hmag_eq : |fxVal (thetaFix m)| = ((thetaFix m).2 : ℝ) / 1000000000 := by
    rcases thetaFix m with ⟨b, n⟩
    cases b <;> simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / 1000000000)]
  rw [hmag_eq, div_le_iff₀ (by norm_num)] at hfx_abs
  exact_mod_cast (by linarith : ((thetaFix m).2 : ℝ) ≤ 6000000000000)

end

end Nat.ExplicitPrimeAbundancy
