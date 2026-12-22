module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.StirlingRightHalf
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFixedPoint

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Pure-`Nat` Fixed-Point Trigonometric Evaluator

This module defines kernel-reducible pure-`Nat` fixed-point evaluators at scale $S = 10^9$ for
signed fixed-point values and $(\cos, \sin)$, delegating core Horner evaluators and analytic
rounding bounds to `ZetaFixedPoint`.

## Main Definitions
- `Nat.ExplicitPrimeAbundancy.fxVal`: signed real value of a `(Bool × ℕ)` pair at scale $10^9$.
- `Nat.ExplicitPrimeAbundancy.fxSignedSub`: subtract a non-negative magnitude from a signed pair.
- `Nat.ExplicitPrimeAbundancy.cosSinSigned`: fixed-point $(\cos, \sin)$ evaluator.
-/

open Real Complex

namespace Nat.ExplicitPrimeAbundancy

public section

/-! ### Signed Fixed-Point Representation at Scale `10^9` -/

/-- Real value of a signed fixed-point pair `(isPos, mag)` at scale `10^9`. -/
@[expose] noncomputable def fxVal (p : Bool × ℕ) : ℝ :=
  PaperLib.NumberTheory.ExplicitPrimeAbundancy.signedVal p.1 p.2 / 1000000000

/-- Evaluation of `fxVal` on a non-negative pair. -/
@[simp] theorem fxVal_true (n : ℕ) : fxVal (true, n) = (n : ℝ) / 1000000000 := rfl

/-- Evaluation of `fxVal` on a non-positive pair. -/
@[simp] theorem fxVal_false (n : ℕ) : fxVal (false, n) = -((n : ℝ) / 1000000000) := by
  simp [fxVal, neg_div]

/-- Subtract a non-negative fixed-point magnitude `b` from a signed fixed-point value `a`. -/
@[expose] def fxSignedSub (a : Bool × ℕ) (b : ℕ) : Bool × ℕ :=
  match a.1 with
  | true =>
    match Nat.ble b a.2 with
    | true => (true, a.2 - b)
    | false => (false, b - a.2)
  | false => (false, a.2 + b)

/-- Subtracting zero from a signed fixed-point pair is the identity. -/
@[simp] theorem fxSignedSub_zero (a : Bool × ℕ) : fxSignedSub a 0 = a := by
  rcases a with ⟨b, n⟩
  cases b <;> rfl

private lemma ble_true_iff {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := by
  rwa [Nat.ble_eq] at h

private lemma ble_false_iff {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  have h1 : ¬ (Nat.ble a b = true) := by simp [h]
  rw [Nat.ble_eq] at h1
  omega

/-- Exact real semantics of `fxSignedSub`. -/
theorem fxVal_fxSignedSub (a : Bool × ℕ) (b : ℕ) :
    fxVal (fxSignedSub a b) = fxVal a - (b : ℝ) / 1000000000 := by
  rcases a with ⟨s, n⟩
  cases s
  · simp only [fxSignedSub, fxVal_false, Nat.cast_add]; ring
  · simp only [fxSignedSub]
    rcases Bool.eq_false_or_eq_true (Nat.ble b n) with h | h
    · have hle : b ≤ n := ble_true_iff h
      rw [h]
      simp only [fxVal_true, Nat.cast_sub hle]; ring
    · have hlt : n < b := ble_false_iff h
      rw [h]
      simp only [fxVal_false, fxVal_true, Nat.cast_sub hlt.le]; ring

/-! ### Pure-`Nat` Trigonometric Evaluators -/

/-- Horner polynomial approximation to `10^9 * cos(x / 10^9)` on `[0, π/4]`. -/
@[expose] def cosSmall (x : ℕ) : ℕ :=
  PaperLib.NumberTheory.ExplicitPrimeAbundancy.cosHornerNat 1000000000 x

/-- Horner polynomial approximation to `10^9 * sin(x / 10^9)` on `[0, π/4]`. -/
@[expose] def sinSmall (x : ℕ) : ℕ :=
  PaperLib.NumberTheory.ExplicitPrimeAbundancy.sinHornerNat 1000000000 x

/-- Fixed-point `(cos, sin)` pair for a non-negative angle `a / 10^9`. -/
@[expose] def cosSinNonneg (a : ℕ) : (Bool × ℕ) × (Bool × ℕ) :=
  let r := ((a * 1000) % 6283185307180) / 1000
  let piFix := 3141592654
  let piHalf := 1570796327
  let piQuarter := 785398163
  let cpos1 := Nat.ble r piFix
  let spos1 := cpos1
  let r1 := cond cpos1 r (r - piFix)
  let inFirst := Nat.ble r1 piHalf
  let cpos2 := cond inFirst cpos1 (Bool.not cpos1)
  let r2 := cond inFirst r1 (piFix - r1)
  match Nat.ble r2 piQuarter with
  | true => ((cpos2, cosSmall r2), (spos1, sinSmall r2))
  | false =>
    let r3 := piHalf - r2
    ((cpos2, sinSmall r3), (spos1, cosSmall r3))

/-- Fixed-point `(cos, sin)` pair for a signed angle `ang`. -/
@[expose] def cosSinSigned (ang : Bool × ℕ) : (Bool × ℕ) × (Bool × ℕ) :=
  let cs := cosSinNonneg ang.2
  match ang.1 with
  | true => cs
  | false => (cs.1, (Bool.not cs.2.1, cs.2.2))

/-! ### Elementary `Nat` Division and Constant Enclosures -/

/-- Natural division is at most real division. -/
theorem natDiv_le_real_div (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
  PaperLib.NumberTheory.ExplicitPrimeAbundancy.natDiv_le_real_div a b hb

/-- Truncation error of natural division is strictly less than `1`. -/
theorem real_div_sub_natDiv_lt_one (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) - ((a / b : ℕ) : ℝ) < 1 :=
  PaperLib.NumberTheory.ExplicitPrimeAbundancy.real_div_sub_natDiv_lt_one a b hb

/-- Absolute truncation error of natural division is at most `1`. -/
theorem abs_natDiv_sub_real_div_le_one (a b : ℕ) (hb : 0 < b) :
    |((a / b : ℕ) : ℝ) - (a : ℝ) / (b : ℝ)| ≤ 1 :=
  PaperLib.NumberTheory.ExplicitPrimeAbundancy.abs_natDiv_sub_real_div_le_one a b hb

/-- Scaled truncation error of natural division is at most `1 / S`. -/
theorem abs_natDiv_scale_le {a b : ℕ} (hb : 0 < b) {S : ℝ} (hS : 0 < S) :
    |((a / b : ℕ) : ℝ) / S - ((a : ℝ) / (b : ℝ)) / S| ≤ 1 / S :=
  PaperLib.NumberTheory.ExplicitPrimeAbundancy.abs_natDiv_scale_le hb hS

private lemma abs_two_pi_sub_ms_le :
    |2 * Real.pi - (6283185307180 : ℝ) / 1000000000000| ≤ 1 / 1000000000000 := by
  rw [abs_le]; constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

private lemma abs_pi_sub_fix_le :
    |Real.pi - (3141592654 : ℝ) / 1000000000| ≤ 1 / 1000000000 := by
  have h := Complex.pi_fp_bounds.1
  rw [abs_sub_comm]
  simpa [Complex.fpVal_def, Complex.fpPi, Complex.fpS] using h

private lemma abs_pi_div_two_sub_fix_le :
    |Real.pi / 2 - (1570796327 : ℝ) / 1000000000| ≤ 1 / 1000000000 := by
  have h := Complex.pi_fp_bounds.2.2.1
  rw [abs_sub_comm]
  simpa [Complex.fpVal_def, Complex.fpHalfPi, Complex.fpS] using h

/-! ### Soundness of `cosSmall`, `sinSmall`, and `cosSinSigned` -/

/-- Magnitude of both outputs of `cosSinSigned` is bounded by `10^9`. -/
theorem cosSinSigned_mag_le (ang : Bool × ℕ) :
    (cosSinSigned ang).1.2 ≤ 1000000000 ∧ (cosSinSigned ang).2.2 ≤ 1000000000 := by
  have hnn : ∀ a : ℕ,
      (cosSinNonneg a).1.2 ≤ 1000000000 ∧ (cosSinNonneg a).2.2 ≤ 1000000000 := by
    intro a
    dsimp only [cosSinNonneg]
    set r := ((a * 1000) % 6283185307180) / 1000
    set cpos1 := Nat.ble r 3141592654
    set r1 := cond cpos1 r (r - 3141592654)
    set inFirst := Nat.ble r1 1570796327
    set r2 := cond inFirst r1 (3141592654 - r1)
    have hr2_le : r2 ≤ 1570796327 := by
      rcases Bool.eq_false_or_eq_true inFirst with h1 | h1
      · dsimp [r2]; rw [h1, Bool.cond_true]; exact ble_true_iff h1
      · dsimp [r2]; rw [h1, Bool.cond_false]
        have hgt : 1570796327 < r1 := ble_false_iff h1
        omega
    rcases Bool.eq_false_or_eq_true (Nat.ble r2 785398163) with hq | hq
    · rw [hq]
      have hle : r2 ≤ 785398163 := ble_true_iff hq
      exact ⟨PaperLib.NumberTheory.ExplicitPrimeAbundancy.cosHornerNat_le _ _,
        PaperLib.NumberTheory.ExplicitPrimeAbundancy.sinHornerNat_le (by omega)⟩
    · rw [hq]
      have hgt : 785398163 < r2 := ble_false_iff hq
      have hr3_le : 1570796327 - r2 ≤ 1000000000 := by omega
      exact ⟨PaperLib.NumberTheory.ExplicitPrimeAbundancy.sinHornerNat_le hr3_le,
        PaperLib.NumberTheory.ExplicitPrimeAbundancy.cosHornerNat_le _ _⟩
  rcases ang with ⟨b, a⟩
  cases b <;> simpa [cosSinSigned] using hnn a

private lemma cosSinNonneg_sound {a : ℕ} (ha : a ≤ 20000000000000) :
    |fxVal (cosSinNonneg a).1 - Real.cos ((a : ℝ) / 1000000000)| ≤ 45 / 1000000000 ∧
    |fxVal (cosSinNonneg a).2 - Real.sin ((a : ℝ) / 1000000000)| ≤ 45 / 1000000000 := by
  set S : ℝ := 1000000000
  have hSpos : (0 : ℝ) < S := by dsimp [S]; norm_num
  set k : ℕ := (a * 1000) / 6283185307180
  set rem : ℕ := (a * 1000) % 6283185307180
  set r : ℕ := rem / 1000
  have hk_le : k ≤ 3200 := by
    dsimp [k]; rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
  have hrem_lt : rem < 6283185307180 := Nat.mod_lt _ (by omega)
  have hr_lt : r < 6283185308 := by
    dsimp [r]; rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  have hdiv_mod : a * 1000 = k * 6283185307180 + rem := by
    dsimp [k, rem]; exact (Nat.div_add_mod' (a * 1000) 6283185307180).symm
  have hshift_err : |((a : ℝ) / S - (k : ℝ) * (2 * Real.pi)) - (r : ℝ) / S| ≤ 5 / S := by
    have hrem_r : |(rem : ℝ) / 1000000000000 - (r : ℝ) / S| ≤ 1 / S := by
      have h1 := abs_natDiv_sub_real_div_le_one rem 1000 (by omega)
      have heq : (rem : ℝ) / 1000000000000 - (r : ℝ) / S =
          -((r : ℝ) - (rem : ℝ) / 1000) / S := by dsimp [S]; ring
      rw [heq, abs_div, abs_neg, abs_of_pos hSpos]
      exact div_le_div_of_nonneg_right h1 hSpos.le
    have hdm_real : (a : ℝ) / S = (k : ℝ) * ((6283185307180 : ℝ) / 1000000000000) +
        (rem : ℝ) / 1000000000000 := by
      have hdm : ((a * 1000 : ℕ) : ℝ) = ((k * 6283185307180 + rem : ℕ) : ℝ) := by
        exact_mod_cast hdiv_mod
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hdm
      dsimp [S]; linarith
    have hsp : ((a : ℝ) / S - (k : ℝ) * (2 * Real.pi)) - (r : ℝ) / S =
        (k : ℝ) * ((6283185307180 : ℝ) / 1000000000000 - 2 * Real.pi) +
        ((rem : ℝ) / 1000000000000 - (r : ℝ) / S) := by linarith [hdm_real]
    rw [hsp]
    have hk_term : |(k : ℝ) * ((6283185307180 : ℝ) / 1000000000000 - 2 * Real.pi)| ≤ 4 / S := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_sub_comm]
      have hk_r : (k : ℝ) ≤ 3200 := by exact_mod_cast hk_le
      calc (k : ℝ) * |2 * Real.pi - 6283185307180 / 1000000000000|
          ≤ 3200 * (1 / 1000000000000) :=
            _root_.mul_le_mul hk_r abs_two_pi_sub_ms_le (abs_nonneg _) (by norm_num)
        _ ≤ 4 / S := by dsimp [S]; norm_num
    have h5s : (4 : ℝ) / S + 1 / S = 5 / S := by ring
    exact (abs_add_le _ _).trans (by linarith)
  have hcos_shift : |Real.cos ((r : ℝ) / S) - Real.cos ((a : ℝ) / S)| ≤ 5 / S := by
    have hper : Real.cos ((a : ℝ) / S - (k : ℝ) * (2 * Real.pi)) = Real.cos ((a : ℝ) / S) := by
      rw [sub_eq_add_neg,
        show -((k : ℝ) * (2 * Real.pi)) = ((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring]
      exact Real.cos_add_int_mul_two_pi _ _
    rw [← hper, abs_sub_comm]
    exact (PaperLib.NumberTheory.ExplicitPrimeAbundancy.abs_cos_sub_cos_le _ _).trans hshift_err
  have hsin_shift : |Real.sin ((r : ℝ) / S) - Real.sin ((a : ℝ) / S)| ≤ 5 / S := by
    have hper : Real.sin ((a : ℝ) / S - (k : ℝ) * (2 * Real.pi)) = Real.sin ((a : ℝ) / S) := by
      rw [sub_eq_add_neg,
        show -((k : ℝ) * (2 * Real.pi)) = ((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring]
      exact Real.sin_add_int_mul_two_pi _ _
    rw [← hper, abs_sub_comm]
    exact (PaperLib.NumberTheory.ExplicitPrimeAbundancy.abs_sin_sub_sin_le _ _).trans hshift_err
  set cpos1 := Nat.ble r 3141592654
  set r1 := cond cpos1 r (r - 3141592654)
  have hr1_le : r1 ≤ 3141592654 := by
    rcases Bool.eq_false_or_eq_true cpos1 with h | h
    · dsimp [r1]; rw [h, Bool.cond_true]; exact ble_true_iff h
    · dsimp [r1]; rw [h, Bool.cond_false]; omega
  have hstep1 :
      |((if cpos1 then (1 : ℝ) else -1) * Real.cos ((r1 : ℝ) / S)) - Real.cos ((r : ℝ) / S)| ≤
        1 / S ∧
      |((if cpos1 then (1 : ℝ) else -1) * Real.sin ((r1 : ℝ) / S)) - Real.sin ((r : ℝ) / S)| ≤
        1 / S := by
    rcases Bool.eq_false_or_eq_true cpos1 with h | h
    · have hr1_eq : r1 = r := by dsimp [r1]; rw [h, Bool.cond_true]
      rw [h, hr1_eq]
      simp only [↓reduceIte, one_mul, sub_self, abs_zero]
      exact ⟨by positivity, by positivity⟩
    · have hgt : 3141592654 < r := ble_false_iff h
      have hr1_eq : (r1 : ℝ) / S = (r : ℝ) / S - (3141592654 : ℝ) / S := by
        dsimp [r1]; rw [h, Bool.cond_false, Nat.cast_sub hgt.le, sub_div]; push_cast; rfl
      rw [h, hr1_eq]
      simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
      have hc : Real.cos ((r : ℝ) / S) = -Real.cos ((r : ℝ) / S - Real.pi) := by
        rw [Real.cos_sub_pi, neg_neg]
      have hs : Real.sin ((r : ℝ) / S) = -Real.sin ((r : ℝ) / S - Real.pi) := by
        rw [Real.sin_sub_pi, neg_neg]
      rw [hc, hs, show -Real.cos ((r : ℝ) / S - 3141592654 / S) -
            -Real.cos ((r : ℝ) / S - Real.pi) =
          -(Real.cos ((r : ℝ) / S - 3141592654 / S) - Real.cos ((r : ℝ) / S - Real.pi)) by ring,
        show -Real.sin ((r : ℝ) / S - 3141592654 / S) -
            -Real.sin ((r : ℝ) / S - Real.pi) =
          -(Real.sin ((r : ℝ) / S - 3141592654 / S) - Real.sin ((r : ℝ) / S - Real.pi)) by ring,
        abs_neg, abs_neg]
      have harg : |((r : ℝ) / S - 3141592654 / S) - ((r : ℝ) / S - Real.pi)| ≤ 1 / S := by
        have : ((r : ℝ) / S - 3141592654 / S) - ((r : ℝ) / S - Real.pi) =
            Real.pi - 3141592654 / S := by ring
        rw [this]; exact abs_pi_sub_fix_le
      exact ⟨(PaperLib.NumberTheory.ExplicitPrimeAbundancy.abs_cos_sub_cos_le _ _).trans harg,
        (PaperLib.NumberTheory.ExplicitPrimeAbundancy.abs_sin_sub_sin_le _ _).trans harg⟩
  set inFirst := Nat.ble r1 1570796327
  set cpos2 := cond inFirst cpos1 (Bool.not cpos1)
  set r2 := cond inFirst r1 (3141592654 - r1)
  have hr2_le : r2 ≤ 1570796327 := by
    rcases Bool.eq_false_or_eq_true inFirst with h | h
    · dsimp [r2]; rw [h, Bool.cond_true]; exact ble_true_iff h
    · dsimp [r2]; rw [h, Bool.cond_false]
      have hgt : 1570796327 < r1 := ble_false_iff h
      omega
  have hstep2 :
      |((if cpos2 then (1 : ℝ) else -1) * Real.cos ((r2 : ℝ) / S)) -
        ((if cpos1 then (1 : ℝ) else -1) * Real.cos ((r1 : ℝ) / S))| ≤ 1 / S ∧
      |((if cpos1 then (1 : ℝ) else -1) * Real.sin ((r2 : ℝ) / S)) -
        ((if cpos1 then (1 : ℝ) else -1) * Real.sin ((r1 : ℝ) / S))| ≤ 1 / S := by
    rcases Bool.eq_false_or_eq_true inFirst with h | h
    · have hr2_eq : r2 = r1 := by dsimp [r2]; rw [h, Bool.cond_true]
      have hc2 : cpos2 = cpos1 := by dsimp [cpos2]; rw [h, Bool.cond_true]
      rw [hr2_eq, hc2, sub_self, sub_self, abs_zero]
      exact ⟨by positivity, by positivity⟩
    · have hr2_eq : (r2 : ℝ) / S = (3141592654 : ℝ) / S - (r1 : ℝ) / S := by
        dsimp [r2]; rw [h, Bool.cond_false, Nat.cast_sub hr1_le, sub_div]; push_cast; rfl
      have hc2_bool : cpos2 = !cpos1 := by dsimp [cpos2]; rw [h, Bool.cond_false]
      have hc2 : (if cpos2 then (1 : ℝ) else -1) = -(if cpos1 then (1 : ℝ) else -1) := by
        rw [hc2_bool]; cases cpos1 <;> simp
      rw [hc2, hr2_eq]
      have harg : |(3141592654 / S - (r1 : ℝ) / S) - (Real.pi - (r1 : ℝ) / S)| ≤ 1 / S := by
        have : (3141592654 / S - (r1 : ℝ) / S) - (Real.pi - (r1 : ℝ) / S) =
            -(Real.pi - 3141592654 / S) := by ring
        rw [this, abs_neg]; exact abs_pi_sub_fix_le
      constructor
      · rw [show -(if cpos1 then (1 : ℝ) else -1) * Real.cos (3141592654 / S - (r1 : ℝ) / S) -
              (if cpos1 then (1 : ℝ) else -1) * Real.cos ((r1 : ℝ) / S) =
            -(if cpos1 then (1 : ℝ) else -1) *
              (Real.cos (3141592654 / S - (r1 : ℝ) / S) - Real.cos (Real.pi - (r1 : ℝ) / S)) by
            rw [Real.cos_pi_sub]; ring]
        rw [abs_mul, abs_neg, show |(if cpos1 then (1 : ℝ) else -1)| = 1 by cases cpos1 <;> simp,
          one_mul]
        exact (PaperLib.NumberTheory.ExplicitPrimeAbundancy.abs_cos_sub_cos_le _ _).trans harg
      · rw [← mul_sub, abs_mul,
          show |(if cpos1 then (1 : ℝ) else -1)| = 1 by cases cpos1 <;> simp,
          one_mul, ← Real.sin_pi_sub ((r1 : ℝ) / S)]
        exact (PaperLib.NumberTheory.ExplicitPrimeAbundancy.abs_sin_sub_sin_le _ _).trans harg
  have hcs_eq : cosSinNonneg a =
      match Nat.ble r2 785398163 with
      | true => ((cpos2, cosSmall r2), (cpos1, sinSmall r2))
      | false => ((cpos2, sinSmall (1570796327 - r2)),
                  (cpos1, cosSmall (1570796327 - r2))) := rfl
  have hstep3 :
      |fxVal (cosSinNonneg a).1 -
        ((if cpos2 then (1 : ℝ) else -1) * Real.cos ((r2 : ℝ) / S))| ≤ 36 / S ∧
      |fxVal (cosSinNonneg a).2 -
        ((if cpos1 then (1 : ℝ) else -1) * Real.sin ((r2 : ℝ) / S))| ≤ 36 / S := by
    rw [hcs_eq]
    have hfx : ∀ (b : Bool) (n : ℕ), fxVal (b, n) = (if b then (1 : ℝ) else -1) * ((n : ℝ) / S) :=
      fun b n ↦ by cases b <;> simp [S]
    rcases Bool.eq_false_or_eq_true (Nat.ble r2 785398163) with hq | hq
    · rw [hq]
      have hle : r2 ≤ 785398164 := by have := ble_true_iff hq; omega
      have hc2 := PaperLib.NumberTheory.ExplicitPrimeAbundancy.cosHornerNat_sound hle
      have hs2 := PaperLib.NumberTheory.ExplicitPrimeAbundancy.sinHornerNat_sound hle
      simp only [hfx, cosSmall, sinSmall]
      constructor
      · rw [← mul_sub, abs_mul,
          show |(if cpos2 then (1 : ℝ) else -1)| = 1 by cases cpos2 <;> simp, one_mul]
        dsimp [S] at hc2 ⊢; linarith
      · rw [← mul_sub, abs_mul,
          show |(if cpos1 then (1 : ℝ) else -1)| = 1 by cases cpos1 <;> simp, one_mul]
        dsimp [S] at hs2 ⊢; linarith
    · rw [hq]
      have hgt : 785398163 < r2 := ble_false_iff hq
      set r3 := 1570796327 - r2
      have hr3_le : r3 ≤ 785398164 := by omega
      have hr3_eq : (r3 : ℝ) / S = (1570796327 : ℝ) / S - (r2 : ℝ) / S := by
        dsimp [r3]; rw [Nat.cast_sub hr2_le, sub_div]; push_cast; rfl
      have harg : |(r3 : ℝ) / S - (Real.pi / 2 - (r2 : ℝ) / S)| ≤ 1 / S := by
        rw [hr3_eq, show (1570796327 / S - (r2 : ℝ) / S) - (Real.pi / 2 - (r2 : ℝ) / S) =
            -(Real.pi / 2 - 1570796327 / S) by ring, abs_neg]
        exact abs_pi_div_two_sub_fix_le
      have hs3 := PaperLib.NumberTheory.ExplicitPrimeAbundancy.sinHornerNat_sound hr3_le
      have hc3 := PaperLib.NumberTheory.ExplicitPrimeAbundancy.cosHornerNat_sound hr3_le
      simp only [hfx, cosSmall, sinSmall]
      constructor
      · rw [← mul_sub, abs_mul,
          show |(if cpos2 then (1 : ℝ) else -1)| = 1 by cases cpos2 <;> simp,
          one_mul, ← Real.sin_pi_div_two_sub ((r2 : ℝ) / S)]
        have hsp : (PaperLib.NumberTheory.ExplicitPrimeAbundancy.sinHornerNat 1000000000 r3 :
              ℝ) / S - Real.sin (Real.pi / 2 - (r2 : ℝ) / S) =
            ((PaperLib.NumberTheory.ExplicitPrimeAbundancy.sinHornerNat 1000000000 r3 :
              ℝ) / S - Real.sin ((r3 : ℝ) / S)) +
            (Real.sin ((r3 : ℝ) / S) - Real.sin (Real.pi / 2 - (r2 : ℝ) / S)) := by ring
        rw [hsp]
        exact (abs_add_le _ _).trans (by
          have := (PaperLib.NumberTheory.ExplicitPrimeAbundancy.abs_sin_sub_sin_le _ _).trans harg
          dsimp [S] at hs3 this ⊢; linarith)
      · rw [← mul_sub, abs_mul,
          show |(if cpos1 then (1 : ℝ) else -1)| = 1 by cases cpos1 <;> simp,
          one_mul, ← Real.cos_pi_div_two_sub ((r2 : ℝ) / S)]
        have hsp : (PaperLib.NumberTheory.ExplicitPrimeAbundancy.cosHornerNat 1000000000 r3 :
              ℝ) / S - Real.cos (Real.pi / 2 - (r2 : ℝ) / S) =
            ((PaperLib.NumberTheory.ExplicitPrimeAbundancy.cosHornerNat 1000000000 r3 :
              ℝ) / S - Real.cos ((r3 : ℝ) / S)) +
            (Real.cos ((r3 : ℝ) / S) - Real.cos (Real.pi / 2 - (r2 : ℝ) / S)) := by ring
        rw [hsp]
        exact (abs_add_le _ _).trans (by
          have := (PaperLib.NumberTheory.ExplicitPrimeAbundancy.abs_cos_sub_cos_le _ _).trans harg
          dsimp [S] at hc3 this ⊢; linarith)
  have htri4 : ∀ x1 x2 x3 x4 x5 : ℝ,
      |x1 - x5| ≤ |x1 - x2| + |x2 - x3| + |x3 - x4| + |x4 - x5| := by
    intro x1 x2 x3 x4 x5
    have h1 := abs_add_le (x1 - x2) (x2 - x5)
    have h2 := abs_add_le (x2 - x3) (x3 - x5)
    have h3 := abs_add_le (x3 - x4) (x4 - x5)
    have e1 : x1 - x2 + (x2 - x5) = x1 - x5 := by ring
    have e2 : x2 - x3 + (x3 - x5) = x2 - x5 := by ring
    have e3 : x3 - x4 + (x4 - x5) = x3 - x5 := by ring
    rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
    linarith
  have h45 : (36 : ℝ) / S + 1 / S + 1 / S + 5 / S ≤ 45 / S := by dsimp [S]; norm_num
  constructor
  · exact (htri4 _ ((if cpos2 then (1 : ℝ) else -1) * Real.cos ((r2 : ℝ) / S))
      ((if cpos1 then (1 : ℝ) else -1) * Real.cos ((r1 : ℝ) / S))
      (Real.cos ((r : ℝ) / S)) _).trans
      (by linarith [hstep3.1, hstep2.1, hstep1.1, hcos_shift, h45])
  · exact (htri4 _ ((if cpos1 then (1 : ℝ) else -1) * Real.sin ((r2 : ℝ) / S))
      ((if cpos1 then (1 : ℝ) else -1) * Real.sin ((r1 : ℝ) / S))
      (Real.sin ((r : ℝ) / S)) _).trans
      (by linarith [hstep3.2, hstep2.2, hstep1.2, hsin_shift, h45])

/-- Soundness of `cosSinSigned` for all angles with magnitude `≤ 20000`. -/
theorem cosSinSigned_sound {ang : Bool × ℕ} (ha : ang.2 ≤ 20000000000000) :
    |fxVal (cosSinSigned ang).1 - Real.cos (fxVal ang)| ≤ 45 / 1000000000 ∧
    |fxVal (cosSinSigned ang).2 - Real.sin (fxVal ang)| ≤ 45 / 1000000000 := by
  rcases ang with ⟨b, a⟩
  have hnn := cosSinNonneg_sound ha
  cases b
  · simp only [cosSinSigned, fxVal_false, Real.cos_neg, Real.sin_neg]
    refine ⟨hnn.1, ?_⟩
    have hflip :
        fxVal (!(cosSinNonneg a).2.1, (cosSinNonneg a).2.2) = -fxVal (cosSinNonneg a).2 := by
      rcases (cosSinNonneg a).2 with ⟨sb, sm⟩
      cases sb <;> simp
    rw [hflip, show -fxVal (cosSinNonneg a).2 - -Real.sin ((a : ℝ) / 1000000000) =
        -(fxVal (cosSinNonneg a).2 - Real.sin ((a : ℝ) / 1000000000)) by ring, abs_neg]
    exact hnn.2
  · simpa [cosSinSigned] using hnn

end

end Nat.ExplicitPrimeAbundancy
