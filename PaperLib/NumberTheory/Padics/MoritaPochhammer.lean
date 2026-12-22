/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.Padics.MoritaGamma
public import Mathlib.RingTheory.Polynomial.Pochhammer

import TauCeti.NumberTheory.Padics.PadicInt.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Rational Lifts, `p`-adic Gamma Congruences, and Rising Pochhammer Ratios

Standard $p$-adic Gamma congruence, reflection-sign, rational-lift, and rising Pochhammer ratio
identities building on `PaperLib.NumberTheory.Padics.MoritaGamma` and
`TauCeti.NumberTheory.Padics.PadicIntegers` (Cohen Vol. II §11.6, Long--Ramakrishna Lemma 17(4)).

## Main declarations

* `PadicInt.liftRat`: canonical lift of a $p$-integral rational number $q \in \mathbb{Q}$
  ($p \nmid q.\mathrm{den}$) to $\mathbb{Z}_p$, together with ring-operation compatibility,
  unithood (`PadicInt.isUnit_liftRat_iff`), prime-power divisibility
  (`PadicInt.pow_p_dvd_liftRat_iff`, `PadicInt.pow_p_dvd_liftRat_iff_norm_le`), and rising
  Pochhammer evaluation (`PadicInt.ascPochhammer_eval_liftRat`).
* `PadicInt.moritaGamma_ne_zero`, `PadicInt.coe_moritaGamma_ne_zero`,
  `PadicInt.moritaGamma_pow_p_dvd_sub`, `PadicInt.dvd_moritaGamma_sub`,
  `PadicInt.moritaGamma_add_one_div_of_isUnit`, `PadicInt.moritaGamma_add_one_div_of_dvd`,
  `PadicInt.moritaReflectionRep_eq_of_dvd_sub`, `PadicInt.moritaGamma_mul_one_sub_of_dvd_sub`:
  nonvanishing, modulo-$p^k$ congruences, functional-equation ratios in $\mathbb{Q}_p$, and
  residue-determined Euler--Morita reflection signs.
* `PadicInt.ascPochhammer_eval_mul_moritaGamma`,
  `PadicInt.ascPochhammer_eval_eq_neg_one_pow_mul_moritaGamma_div`,
  `PadicInt.ascPochhammer_eval_eq_neg_one_pow_mul_moritaGamma_mul_inv`,
  `PadicInt.ascPochhammer_eval_isUnit_of_not_dvd`: rising Pochhammer identities in $\mathbb{Z}_p$
  and $\mathbb{Q}_p$ via Morita's $p$-adic Gamma function when no factor is divisible by $p$.
* `PadicInt.ascPochhammer_eval_mul_moritaGamma_witness_five`,
  `PadicInt.ascPochhammer_eval_mul_moritaGamma_counterexample_five`: concrete $5$-adic non-vacuity
  and hypothesis-sharpness witnesses.

## References

* Victor J. W. Guo, Ji-Cai Liu, Michael J. Schlosser, *An extension of a supercongruence of Long
  and Ramakrishna*, arXiv:2012.13672 (2020) (source licensed under CC0 1.0).
-/

public section

namespace PadicInt

variable {p : ℕ} [hp : Fact p.Prime]

section LiftRat

/-! ### Lifting `p`-integral rational numbers to `ℤ_[p]` -/

/-- Lift of a `p`-integral rational number `q : ℚ` (satisfying `¬ p ∣ q.den`) to `ℤ_[p]`. -/
noncomputable def liftRat (q : ℚ) (hq : ¬ p ∣ q.den) : ℤ_[p] :=
  ⟨(q : ℚ_[p]), Padic.norm_rat_le_one hq⟩

/-- Definitional unfolding of `PadicInt.liftRat`. -/
theorem liftRat_def (q : ℚ) (hq : ¬ p ∣ q.den) :
    liftRat (p := p) q hq = ⟨(q : ℚ_[p]), Padic.norm_rat_le_one hq⟩ := by
  rfl

/-- Coercing `liftRat q hq` to `ℚ_[p]` recovers `(q : ℚ_[p])`. -/
@[simp, grind =]
theorem coe_liftRat (q : ℚ) (hq : ¬ p ∣ q.den) :
    ((liftRat (p := p) q hq : ℤ_[p]) : ℚ_[p]) = (q : ℚ_[p]) := by
  rfl

/-- Proof-irrelevance and equality congruence for `liftRat`. -/
theorem liftRat_eq_of_eq {q₁ q₂ : ℚ} {hq₁ : ¬ p ∣ q₁.den} {hq₂ : ¬ p ∣ q₂.den} (h : q₁ = q₂) :
    liftRat (p := p) q₁ hq₁ = liftRat (p := p) q₂ hq₂ := by
  apply ext
  simp [h]

/-- `liftRat` is injective on rational numbers. -/
theorem liftRat_eq_liftRat_iff {q₁ q₂ : ℚ} {hq₁ : ¬ p ∣ q₁.den} {hq₂ : ¬ p ∣ q₂.den} :
    liftRat (p := p) q₁ hq₁ = liftRat (p := p) q₂ hq₂ ↔ q₁ = q₂ := by
  rw [← coe_inj, coe_liftRat, coe_liftRat, Rat.cast_inj]

/-- `liftRat` on a natural number equals its cast into `ℤ_[p]`. -/
@[simp, grind =]
theorem liftRat_natCast (n : ℕ) (hn : ¬ p ∣ (n : ℚ).den) :
    liftRat (p := p) (n : ℚ) hn = (n : ℤ_[p]) := by
  apply ext
  simp

/-- `liftRat` on an integer equals its cast into `ℤ_[p]`. -/
@[simp, grind =]
theorem liftRat_intCast (n : ℤ) (hn : ¬ p ∣ (n : ℚ).den) :
    liftRat (p := p) (n : ℚ) hn = (n : ℤ_[p]) := by
  apply ext
  simp

/-- `liftRat` on `0` is `0`. -/
@[simp, grind =]
theorem liftRat_zero (h0 : ¬ p ∣ (0 : ℚ).den) :
    liftRat (p := p) 0 h0 = 0 := by
  apply ext
  simp

/-- `liftRat` on `1` is `1`. -/
@[simp, grind =]
theorem liftRat_one (h1 : ¬ p ∣ (1 : ℚ).den) :
    liftRat (p := p) 1 h1 = 1 := by
  apply ext
  simp

/-- `liftRat` preserves addition. -/
theorem liftRat_add {q₁ q₂ : ℚ} (hq₁ : ¬ p ∣ q₁.den) (hq₂ : ¬ p ∣ q₂.den)
    (h12 : ¬ p ∣ (q₁ + q₂).den) :
    liftRat (p := p) (q₁ + q₂) h12 = liftRat (p := p) q₁ hq₁ + liftRat (p := p) q₂ hq₂ := by
  apply ext
  simp

/-- `liftRat` preserves subtraction. -/
theorem liftRat_sub {q₁ q₂ : ℚ} (hq₁ : ¬ p ∣ q₁.den) (hq₂ : ¬ p ∣ q₂.den)
    (h12 : ¬ p ∣ (q₁ - q₂).den) :
    liftRat (p := p) (q₁ - q₂) h12 = liftRat (p := p) q₁ hq₁ - liftRat (p := p) q₂ hq₂ := by
  apply ext
  simp

/-- `liftRat` preserves negation. -/
theorem liftRat_neg {q : ℚ} (hq : ¬ p ∣ q.den) (hneg : ¬ p ∣ (-q).den) :
    liftRat (p := p) (-q) hneg = -liftRat (p := p) q hq := by
  apply ext
  simp

/-- `liftRat` preserves multiplication. -/
theorem liftRat_mul {q₁ q₂ : ℚ} (hq₁ : ¬ p ∣ q₁.den) (hq₂ : ¬ p ∣ q₂.den)
    (h12 : ¬ p ∣ (q₁ * q₂).den) :
    liftRat (p := p) (q₁ * q₂) h12 = liftRat (p := p) q₁ hq₁ * liftRat (p := p) q₂ hq₂ := by
  apply ext
  simp

/-- `liftRat` preserves natural-number powers. -/
theorem liftRat_pow {q : ℚ} (hq : ¬ p ∣ q.den) (n : ℕ) (hn : ¬ p ∣ (q ^ n).den) :
    liftRat (p := p) (q ^ n) hn = liftRat (p := p) q hq ^ n := by
  apply ext
  simp

/-- The `p`-adic norm of `liftRat q hq` equals `‖(q : ℚ_[p])‖`. -/
@[simp, grind =]
theorem norm_liftRat (q : ℚ) (hq : ¬ p ∣ q.den) :
    ‖liftRat (p := p) q hq‖ = ‖(q : ℚ_[p])‖ := by
  rw [norm_def, coe_liftRat]

/-- Multiplying `liftRat q hq` by its denominator `q.den` recovers its numerator `q.num` in
`ℤ_[p]`. -/
theorem liftRat_mul_den (q : ℚ) (hq : ¬ p ∣ q.den) :
    liftRat (p := p) q hq * (q.den : ℤ_[p]) = (q.num : ℤ_[p]) := by
  apply ext
  push_cast
  rw [coe_liftRat]
  exact_mod_cast Rat.mul_den_eq_num q

/-- If `¬ p ∣ q.den`, then `liftRat q hq` is a unit in `ℤ_[p]` iff `¬ p ∣ q.num.natAbs`. -/
theorem isUnit_liftRat_iff {q : ℚ} (hq : ¬ p ∣ q.den) :
    IsUnit (liftRat (p := p) q hq) ↔ ¬ p ∣ q.num.natAbs := by
  have hden : IsUnit (q.den : ℤ_[p]) := isUnit_natCast_iff.mpr hq
  have hmul :
      IsUnit (liftRat (p := p) q hq * (q.den : ℤ_[p])) ↔ IsUnit (liftRat (p := p) q hq) := by
    rw [IsUnit.mul_iff, and_iff_left hden]
  rw [← hmul, liftRat_mul_den, isUnit_intCast_iff, Int.natCast_dvd]

/-- If `¬ p ∣ q.den` and `¬ p ∣ q.num.natAbs`, then `liftRat q hq` has inverse `liftRat q⁻¹ _`. -/
theorem liftRat_mul_liftRat_inv {q : ℚ} (hq : ¬ p ∣ q.den) (hnum : ¬ p ∣ q.num.natAbs)
    (hinv : ¬ p ∣ q⁻¹.den) :
    liftRat (p := p) q hq * liftRat (p := p) q⁻¹ hinv = 1 := by
  have hq0 : q ≠ 0 := by
    intro h0
    apply hnum
    simp [h0]
  have hq0' : (q : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr hq0
  apply ext
  simp [mul_inv_cancel₀ hq0']

/-- Division of `p`-integral rationals: when `¬ p ∣ q₂.num.natAbs`, `liftRat (q₁ / q₂)` equals
`liftRat q₁ * ((isUnit_liftRat_iff hq₂).mpr hnum).unit⁻¹`. -/
theorem liftRat_div {q₁ q₂ : ℚ} (hq₁ : ¬ p ∣ q₁.den) (hq₂ : ¬ p ∣ q₂.den)
    (hnum : ¬ p ∣ q₂.num.natAbs) (hdiv : ¬ p ∣ (q₁ / q₂).den) :
    liftRat (p := p) (q₁ / q₂) hdiv =
      liftRat (p := p) q₁ hq₁ *
        (((isUnit_liftRat_iff (p := p) hq₂).mpr hnum).unit⁻¹ : ℤ_[p]ˣ) := by
  have hq20 : q₂ ≠ 0 := by
    intro h0
    apply hnum
    simp [h0]
  have hq20' : (q₂ : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr hq20
  have hmul :
      liftRat (p := p) (q₁ / q₂) hdiv * liftRat (p := p) q₂ hq₂ = liftRat (p := p) q₁ hq₁ := by
    apply ext
    simp [div_mul_cancel₀ _ hq20']
  calc
    liftRat (p := p) (q₁ / q₂) hdiv
      = liftRat (p := p) (q₁ / q₂) hdiv *
          (liftRat (p := p) q₂ hq₂ *
            (((isUnit_liftRat_iff (p := p) hq₂).mpr hnum).unit⁻¹ : ℤ_[p]ˣ)) := by
          rw [IsUnit.mul_val_inv, mul_one]
    _ = liftRat (p := p) q₁ hq₁ *
          (((isUnit_liftRat_iff (p := p) hq₂).mpr hnum).unit⁻¹ : ℤ_[p]ˣ) := by
          rw [← mul_assoc, hmul]

/-- Integer quotient lift: if `¬ (p : ℤ) ∣ b`, then `liftRat ((a : ℚ) / b)` multiplied by `b`
equals `a` in `ℤ_[p]`. -/
theorem liftRat_intCast_div_mul {a b : ℤ} (hb : ¬ (p : ℤ) ∣ b)
    (hdiv : ¬ p ∣ ((a : ℚ) / (b : ℚ)).den) :
    liftRat (p := p) ((a : ℚ) / (b : ℚ)) hdiv * (b : ℤ_[p]) = (a : ℤ_[p]) := by
  have hb0 : b ≠ 0 := by
    intro h0
    exact hb (h0 ▸ dvd_zero _)
  have hb0' : (b : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hb0
  apply ext
  simp [div_mul_cancel₀ _ hb0']

/-- Divisibility of `liftRat q hq` by `p ^ m` in `ℤ_[p]` is equivalent to divisibility of `q.num`
by `p ^ m` in `ℤ`. -/
theorem pow_p_dvd_liftRat_iff {q : ℚ} (hq : ¬ p ∣ q.den) (m : ℕ) :
    (p : ℤ_[p]) ^ m ∣ liftRat (p := p) q hq ↔ ((p ^ m : ℕ) : ℤ) ∣ q.num := by
  have hden : IsUnit (q.den : ℤ_[p]) := isUnit_natCast_iff.mpr hq
  rw [← hden.dvd_mul_right, liftRat_mul_den, pow_p_dvd_int_iff, Nat.cast_pow]

/-- Divisibility of `liftRat q hq` by `p ^ m` in `ℤ_[p]` is equivalent to the `p`-adic norm bound
`‖(q : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(m : ℤ))`. -/
theorem pow_p_dvd_liftRat_iff_norm_le {q : ℚ} (hq : ¬ p ∣ q.den) (m : ℕ) :
    (p : ℤ_[p]) ^ m ∣ liftRat (p := p) q hq ↔ ‖(q : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
  rw [← Ideal.mem_span_singleton, ← norm_le_pow_iff_mem_span_pow, norm_liftRat]

private lemma coe_ascPochhammer_eval_liftRat {q : ℚ} (hq : ¬ p ∣ q.den) (n : ℕ) :
    (((ascPochhammer ℤ_[p] n).eval (liftRat (p := p) q hq) : ℤ_[p]) : ℚ_[p]) =
      (((ascPochhammer ℚ n).eval q : ℚ) : ℚ_[p]) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    push_cast
    rw [ih, coe_liftRat]

/-- If `¬ p ∣ q.den`, then `((ascPochhammer ℚ n).eval q)` has denominator coprime to `p`. -/
theorem not_dvd_den_ascPochhammer_eval {q : ℚ} (hq : ¬ p ∣ q.den) (n : ℕ) :
    ¬ p ∣ ((ascPochhammer ℚ n).eval q).den := by
  have hle : ‖(((ascPochhammer ℚ n).eval q : ℚ) : ℚ_[p])‖ ≤ 1 := by
    rw [← coe_ascPochhammer_eval_liftRat hq n, norm_coe]
    exact norm_le_one _
  exact isUnit_natCast_iff.mp (isUnit_den _ hle)

/-- Evaluating `ascPochhammer ℤ_[p] n` at `liftRat q hq` agrees with lifting
`(ascPochhammer ℚ n).eval q` via `liftRat`. -/
@[simp, grind =]
theorem ascPochhammer_eval_liftRat {q : ℚ} (hq : ¬ p ∣ q.den) (n : ℕ) :
    (ascPochhammer ℤ_[p] n).eval (liftRat (p := p) q hq) =
      liftRat (p := p) ((ascPochhammer ℚ n).eval q) (not_dvd_den_ascPochhammer_eval hq n) := by
  apply ext
  rw [coe_liftRat]
  exact coe_ascPochhammer_eval_liftRat hq n

end LiftRat

section MoritaGammaCongruence

/-! ### Nonvanishing, congruences, ratios, and reflection signs for `moritaGamma` -/

/-- Morita's `p`-adic Gamma function never vanishes in `ℤ_[p]`. -/
theorem moritaGamma_ne_zero (x : ℤ_[p]) : moritaGamma (p := p) x ≠ 0 :=
  (isUnit_moritaGamma x).ne_zero

/-- Coercing `moritaGamma x` to `ℚ_[p]` is always nonzero. -/
theorem coe_moritaGamma_ne_zero (x : ℤ_[p]) : (moritaGamma (p := p) x : ℚ_[p]) ≠ 0 :=
  coe_ne_zero.mpr (moritaGamma_ne_zero x)

/-- Modulo-`p ^ k` congruence for `moritaGamma` at any odd prime `p ≠ 2`. -/
theorem moritaGamma_pow_p_dvd_sub (hp2 : p ≠ 2) (k : ℕ) {x y : ℤ_[p]}
    (h : (p : ℤ_[p]) ^ k ∣ x - y) :
    (p : ℤ_[p]) ^ k ∣ moritaGamma (p := p) x - moritaGamma (p := p) y := by
  rw [← Ideal.mem_span_singleton, ← norm_le_pow_iff_mem_span_pow] at h ⊢
  exact (norm_moritaGamma_sub_le hp2 x y).trans h

/-- Modulo-`p` congruence for `moritaGamma` at any odd prime `p ≠ 2`. -/
theorem dvd_moritaGamma_sub (hp2 : p ≠ 2) {x y : ℤ_[p]} (h : (p : ℤ_[p]) ∣ x - y) :
    (p : ℤ_[p]) ∣ moritaGamma (p := p) x - moritaGamma (p := p) y := by
  simpa only [pow_one] using moritaGamma_pow_p_dvd_sub hp2 1 (by simpa only [pow_one] using h)

/-- Functional-equation ratio in `ℚ_[p]` at a unit `x : ℤ_[p]`:
`Γ_p(x + 1) / Γ_p(x) = -x`. -/
theorem moritaGamma_add_one_div_of_isUnit {x : ℤ_[p]} (hx : IsUnit x) :
    (moritaGamma (p := p) (x + 1) : ℚ_[p]) / (moritaGamma (p := p) x : ℚ_[p]) = -(x : ℚ_[p]) := by
  rw [moritaGamma_add_one_of_isUnit hx, coe_mul, coe_neg,
    mul_div_cancel_right₀ _ (coe_moritaGamma_ne_zero x)]

/-- Functional-equation ratio in `ℚ_[p]` when `p ∣ x`:
`Γ_p(x + 1) / Γ_p(x) = -1`. -/
theorem moritaGamma_add_one_div_of_dvd {x : ℤ_[p]} (hx : (p : ℤ_[p]) ∣ x) :
    (moritaGamma (p := p) (x + 1) : ℚ_[p]) / (moritaGamma (p := p) x : ℚ_[p]) = -1 := by
  rw [moritaGamma_add_one_of_dvd hx, coe_neg, neg_div,
    div_self (coe_moritaGamma_ne_zero x)]

/-- If `1 ≤ a ≤ p` and `p ∣ x - a` in `ℤ_[p]`, then `moritaReflectionRep x = a`. -/
theorem moritaReflectionRep_eq_of_dvd_sub {x : ℤ_[p]} {a : ℕ} (ha1 : 1 ≤ a) (hap : a ≤ p)
    (h : (p : ℤ_[p]) ∣ x - (a : ℤ_[p])) :
    moritaReflectionRep (p := p) x = a := by
  have h1 : (p : ℤ_[p]) ∣ x - (moritaReflectionRep (p := p) x : ℤ_[p]) :=
    dvd_sub_moritaReflectionRep x
  have hdiff : (p : ℤ_[p]) ∣ ((moritaReflectionRep (p := p) x : ℤ_[p]) - (a : ℤ_[p])) := by
    have heq : (moritaReflectionRep (p := p) x : ℤ_[p]) - (a : ℤ_[p]) =
        (x - (a : ℤ_[p])) - (x - (moritaReflectionRep (p := p) x : ℤ_[p])) := by ring
    rw [heq]
    exact dvd_sub h h1
  have hint : (p : ℤ) ∣ ((moritaReflectionRep (p := p) x : ℤ) - (a : ℤ)) := by
    have := (pow_p_dvd_int_iff (p := p) 1 ((moritaReflectionRep (p := p) x : ℤ) - (a : ℤ))).mp
      (by simpa [pow_one] using hdiff)
    simpa [pow_one] using this
  have hr1 : 1 ≤ moritaReflectionRep (p := p) x := one_le_moritaReflectionRep x
  have hrp : moritaReflectionRep (p := p) x ≤ p := moritaReflectionRep_le x
  obtain ⟨k, hk⟩ := hint
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  omega

/-- Euler--Morita reflection formula for an odd prime `p ≠ 2` when `x ≡ a (mod p)` with
`1 ≤ a ≤ p`: `Γ_p(x) * Γ_p(1 - x) = (-1) ^ a`. -/
theorem moritaGamma_mul_one_sub_of_dvd_sub (hp2 : p ≠ 2) {x : ℤ_[p]} {a : ℕ}
    (ha1 : 1 ≤ a) (hap : a ≤ p) (h : (p : ℤ_[p]) ∣ x - (a : ℤ_[p])) :
    moritaGamma (p := p) x * moritaGamma (p := p) (1 - x) = (-1 : ℤ_[p]) ^ a := by
  rw [moritaGamma_mul_one_sub hp2 x, moritaReflectionRep_eq_of_dvd_sub ha1 hap h]

end MoritaGammaCongruence

section RisingPochhammer

/-! ### Rising Pochhammer identities via Morita's `p`-adic Gamma function -/

/-- **Rising Pochhammer formula in `ℤ_[p]`**: if none of `a, a + 1, …, a + (n - 1)` is divisible
by `p` in `ℤ_[p]`, then `(a)_n * Γ_p(a) = (-1) ^ n * Γ_p(a + n)`. -/
theorem ascPochhammer_eval_mul_moritaGamma {a : ℤ_[p]} {n : ℕ}
    (ha : ∀ k < n, ¬ (p : ℤ_[p]) ∣ a + (k : ℤ_[p])) :
    (ascPochhammer ℤ_[p] n).eval a * moritaGamma (p := p) a =
      (-1 : ℤ_[p]) ^ n * moritaGamma (p := p) (a + (n : ℤ_[p])) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have ha_prev : ∀ k < n, ¬ (p : ℤ_[p]) ∣ a + (k : ℤ_[p]) :=
      fun k hk ↦ ha k (Nat.lt_succ_of_lt hk)
    have hunit : IsUnit (a + (n : ℤ_[p])) := by
      rw [← not_not (a := IsUnit _), not_isUnit_iff_dvd]
      exact ha n (Nat.lt_succ_self n)
    have hstep : moritaGamma (p := p) (a + ((n + 1 : ℕ) : ℤ_[p])) =
        -(a + (n : ℤ_[p])) * moritaGamma (p := p) (a + (n : ℤ_[p])) := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, moritaGamma_add_one_of_isUnit hunit]
    rw [ascPochhammer_succ_eval, hstep, mul_right_comm, ih ha_prev, pow_succ]
    ring

/-- **Rising Pochhammer ratio formula in `ℚ_[p]`**: if none of `a, a + 1, …, a + (n - 1)` is
divisible by `p` in `ℤ_[p]`, then `((a)_n : ℚ_[p]) = (-1) ^ n * Γ_p(a + n) / Γ_p(a)`. -/
theorem ascPochhammer_eval_eq_neg_one_pow_mul_moritaGamma_div {a : ℤ_[p]} {n : ℕ}
    (ha : ∀ k < n, ¬ (p : ℤ_[p]) ∣ a + (k : ℤ_[p])) :
    (((ascPochhammer ℤ_[p] n).eval a : ℤ_[p]) : ℚ_[p]) =
      (-1 : ℚ_[p]) ^ n * (moritaGamma (p := p) (a + (n : ℤ_[p])) : ℚ_[p]) /
        (moritaGamma (p := p) a : ℚ_[p]) := by
  have hmul := congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) (ascPochhammer_eval_mul_moritaGamma ha)
  push_cast at hmul
  rw [eq_div_iff (coe_moritaGamma_ne_zero a)]
  exact hmul

/-- **Rising Pochhammer unit-inverse formula in `ℤ_[p]`**: if none of `a, a + 1, …, a + (n - 1)` is
divisible by `p` in `ℤ_[p]`, then
`(a)_n = (-1) ^ n * Γ_p(a + n) * ((moritaGammaUnits a)⁻¹ : ℤ_[p]ˣ)`. -/
theorem ascPochhammer_eval_eq_neg_one_pow_mul_moritaGamma_mul_inv {a : ℤ_[p]} {n : ℕ}
    (ha : ∀ k < n, ¬ (p : ℤ_[p]) ∣ a + (k : ℤ_[p])) :
    (ascPochhammer ℤ_[p] n).eval a =
      (-1 : ℤ_[p]) ^ n * moritaGamma (p := p) (a + (n : ℤ_[p])) *
        (((moritaGammaUnits (p := p) a)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
  calc
    (ascPochhammer ℤ_[p] n).eval a
      = (ascPochhammer ℤ_[p] n).eval a *
          (moritaGamma (p := p) a * (((moritaGammaUnits (p := p) a)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) := by
          rw [← val_moritaGammaUnits a, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    _ = ((ascPochhammer ℤ_[p] n).eval a * moritaGamma (p := p) a) *
          (((moritaGammaUnits (p := p) a)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
          rw [mul_assoc]
    _ = (-1 : ℤ_[p]) ^ n * moritaGamma (p := p) (a + (n : ℤ_[p])) *
          (((moritaGammaUnits (p := p) a)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
          rw [ascPochhammer_eval_mul_moritaGamma ha]

/-- If none of `a, a + 1, …, a + (n - 1)` is divisible by `p` in `ℤ_[p]`, then
`(ascPochhammer ℤ_[p] n).eval a` is a unit in `ℤ_[p]`. -/
theorem ascPochhammer_eval_isUnit_of_not_dvd {a : ℤ_[p]} {n : ℕ}
    (ha : ∀ k < n, ¬ (p : ℤ_[p]) ∣ a + (k : ℤ_[p])) :
    IsUnit ((ascPochhammer ℤ_[p] n).eval a) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    refine IsUnit.mul (ih fun k hk ↦ ha k (Nat.lt_succ_of_lt hk)) ?_
    rw [← not_not (a := IsUnit _), not_isUnit_iff_dvd]
    exact ha n (Nat.lt_succ_self n)

end RisingPochhammer

section Witnesses

/-! ### Concrete `5`-adic non-vacuity and hypothesis-sharpness witnesses -/

/-- Local primality witness `Fact (Nat.Prime 5)` for concrete `5`-adic witnesses. -/
local instance instFactPrimeFiveMoritaPochhammer : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Non-vacuity witness at `p = 5`, `a = 1`, `n = 3`:
`(1)_3 * Γ_5(1) = (-1) ^ 3 * Γ_5(4)`. -/
theorem ascPochhammer_eval_mul_moritaGamma_witness_five :
    (ascPochhammer ℤ_[5] 3).eval 1 * moritaGamma (p := 5) 1 =
      (-1 : ℤ_[5]) ^ 3 * moritaGamma (p := 5) 4 := by
  have ha : ∀ k : ℕ, k < 3 → ¬ (5 : ℤ_[5]) ∣ (1 : ℤ_[5]) + (k : ℤ_[5]) := by
    intro k hk hdvd
    have hcast : (1 : ℤ_[5]) + (k : ℤ_[5]) = ((1 + k : ℕ) : ℤ_[5]) := by push_cast; rfl
    rw [hcast] at hdvd
    have hnat : 5 ∣ 1 + k := by
      simpa [pow_one] using (pow_p_dvd_natCast_iff (p := 5) 1 (1 + k)).mp (by simpa using hdvd)
    omega
  have h := ascPochhammer_eval_mul_moritaGamma (p := 5) (a := (1 : ℤ_[5])) (n := 3) ha
  rwa [show (1 : ℤ_[5]) + ((3 : ℕ) : ℤ_[5]) = 4 by norm_num] at h

/-- Hypothesis-sharpness counterexample at `p = 5`, `a = 4`, `n = 2`: when `5 ∣ a + 1`, the rising
Pochhammer identity `(4)_2 * Γ_5(4) = (-1) ^ 2 * Γ_5(6)` fails because the left-hand side is
divisible by `5` whereas the right-hand side is a unit in `ℤ_[5]`. -/
theorem ascPochhammer_eval_mul_moritaGamma_counterexample_five :
    (ascPochhammer ℤ_[5] 2).eval 4 * moritaGamma (p := 5) 4 ≠
      (-1 : ℤ_[5]) ^ 2 * moritaGamma (p := 5) 6 := by
  intro heq
  have hpoch : (ascPochhammer ℤ_[5] 2).eval 4 = (20 : ℤ_[5]) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one]
    norm_num
  have hdvd : (5 : ℤ_[5]) ∣ (ascPochhammer ℤ_[5] 2).eval 4 * moritaGamma (p := 5) 4 := by
    rw [hpoch]
    exact dvd_mul_of_dvd_left ⟨4, by norm_num⟩ _
  rw [heq] at hdvd
  have hunit : IsUnit ((-1 : ℤ_[5]) ^ 2 * moritaGamma (p := 5) 6) := by
    simpa using isUnit_moritaGamma (p := 5) 6
  exact not_isUnit_iff_dvd.mpr hdvd hunit

end Witnesses

end PadicInt

end
