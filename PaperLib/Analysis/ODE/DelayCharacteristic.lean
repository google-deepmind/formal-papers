/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Biquadratic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Delay Characteristic Quasipolynomials, Biquadratic Roots, and Beretta–Kuang Crossing Theory

This module develops reusable ODE theory for characteristic equations of delay differential
equations with delay-dependent coefficients of the form
$$W(\tau, z) = P(\tau, z) + Q(\tau, z) e^{-z \tau},$$
combining positive biquadratic root classification (`ODE.biquadraticRealPoly` and
`ODE.biquadraticDisc` from `PaperLib.Analysis.ODE.Biquadratic`), canonical `[0, 2π)` unit-circle
angles and local smooth phase lifts, exact purely imaginary root criteria, the Beretta–Kuang
implicit transversality and crossing-sign theorem, and uniform half-plane stability under Hurwitz
quadratic dominance:

1. **Positive biquadratic frequencies (`ODE.biquadHasOnePos`, `ODE.biquadHasTwoPos`,
   `ODE.biquadFreqPos`, `ODE.biquadFreqNeg`)**: exact root count classification of
   `ω ↦ ω ^ 4 + a * ω ^ 2 + b` on `(0, ∞)`, Vieta identities, derivative formulas
   `d/dω (ω ^ 2 * (ω ^ 4 + a * ω ^ 2 + b)) = 2 * ω * (ω ^ 4 + a * ω ^ 2 + b) +`
   `2 * ω ^ 3 * (2 * ω ^ 2 + a)` (reducing to `2 * ω ^ 3 * (2 * ω ^ 2 + a)` at roots) with strict
   signs at `ω⁺` and `ω⁻`, and chain-rule `HasDerivAt` formulas for delay-dependent root branches.
2. **Unit-circle phase angle and local smooth lifts (`ODE.unitPhaseAngle`,
   `ODE.localPhaseLift`)**: bijection onto `[0, 2π)`, recovery of `cos`, `sin`, and `exp(i θ)`,
   integer shift classification `ω * τ = θ + 2π n`, slit-plane identification
   `unitPhaseAngle z = Complex.arg (-z) + π`, smooth derivative `(z' / z).im` away from `1`, and
   unconditional local smooth lifts valid even across `z = 1`.
3. **Characteristic quasipolynomials and Beretta–Kuang transversality (`ODE.delayCharQuasiPoly`,
   `ODE.delaySwitchRatio`, `ODE.delaySwitchTheta`, `ODE.delayTargetTime`, `ODE.delaySwitchFun`)**:
   conjugate symmetry, exact `W(τ, iω) = 0` equivalence, switch monotonicity in `n` and `ω`,
   `HasStrictFDerivAt.implicitFunctionOfProdDomain` root continuation, the exact Beretta–Kuang
   crossing identity `(normSq W_z) * (-W_τ / W_z).re = (ω* / 2) * F_ω * S_n'`, and large-delay
   uniform half-plane stability dominance.
4. **Positive and sharpness witnesses**: concrete second-order delay quasipolynomials exhibiting
   two distinct positive frequencies (`ω⁴ - 5ω² + 4 = 0`), root-free stability, and
   asymptotic half-plane dominance.

## Main declarations

* `ODE.biquadHasOnePos`, `ODE.biquadHasTwoPos`, `ODE.biquadFreqPos`, `ODE.biquadFreqNeg`,
  `ODE.biquadraticRealPoly_eq_zero_iff_pos_of_one`,
  `ODE.biquadraticRealPoly_eq_zero_iff_pos_of_two`,
  `ODE.biquadraticRealPoly_ne_zero_of_pos`, `ODE.hasDerivAt_sq_mul_biquadraticRealPoly`,
  `ODE.hasDerivAt_sq_mul_biquadraticRealPoly_of_eq_zero`,
  `ODE.hasDerivAt_biquadFreqPos`, `ODE.hasDerivAt_biquadFreqNeg`.
* `ODE.unitPhaseAngle`, `ODE.localPhaseLift`, `ODE.unitPhaseAngle_mem_Ico`,
  `ODE.exp_unitPhaseAngle_mul_I`, `ODE.unitPhaseAngle_eq_of_mem_Ico`,
  `ODE.exists_nat_eq_of_exp_mul_I_eq`, `ODE.unitPhaseAngle_eq_arg_neg_add_pi`,
  `ODE.hasDerivAt_unitPhaseAngle`, `ODE.hasDerivAt_localPhaseLift`.
* `ODE.delayCharQuasiPoly`, `ODE.delaySwitchRatio`, `ODE.delaySwitchTheta`,
  `ODE.delayTargetTime`, `ODE.delaySwitchFun`,
  `ODE.delayCharQuasiPoly_ofReal_mul_I_eq_zero_iff_exists_delaySwitchFun`,
  `ODE.delaySwitchFun_strictAnti_nat`, `ODE.delaySwitchFun_lt_of_omega_lt`,
  `ODE.exists_hasDerivAt_delayCharQuasiPoly_root`,
  `ODE.normSq_mul_re_neg_div_eq_berettaKuang`,
  `ODE.exists_root_branch_crossing_of_berettaKuang`,
  `ODE.exists_c_mul_sq_add_one_le_norm_quadratic`,
  `ODE.forall_re_nonneg_ne_zero_of_quadratic_dom`,
  `ODE.eventually_forall_re_nonneg_ne_zero_of_quadratic_tendsto`.
* `ODE.exists_delayCharQuasiPoly_twoPos_witness`, `ODE.exists_delayCharQuasiPoly_noPos_witness`,
  `ODE.exists_delay_asymptotic_halfPlane_witness`.

## References

* Francesca Scarabel, Mónika Polner, Daniel Wylde, Maria Vittoria Barbarossa, Gergely Röst,
  *Bistability and complex bifurcation diagrams generated by waning and boosting of immunity*,
  arXiv:2504.06715 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter Real Set
open scoped Topology

namespace ODE

/-! ### 1. Positive Roots of Real Biquadratic Polynomials -/

section BiquadraticRoots

/-- Predicate asserting that `ω ↦ ω ^ 4 + a * ω ^ 2 + b` admits exactly one positive real root,
occurring when `b < 0` or (`b = 0` and `a < 0`). -/
def biquadHasOnePos (a b : ℝ) : Prop :=
  b < 0 ∨ (b = 0 ∧ a < 0)

/-- Explicit defining formula for `ODE.biquadHasOnePos`. -/
theorem biquadHasOnePos_def (a b : ℝ) :
    biquadHasOnePos a b = (b < 0 ∨ (b = 0 ∧ a < 0)) := rfl

/-- Equational characterization of `ODE.biquadHasOnePos`. -/
@[simp, grind =]
theorem biquadHasOnePos_iff {a b : ℝ} :
    biquadHasOnePos a b ↔ b < 0 ∨ (b = 0 ∧ a < 0) := Iff.rfl

/-- Predicate asserting that `ω ↦ ω ^ 4 + a * ω ^ 2 + b` admits two distinct positive simple
roots, occurring when `0 < b`, `a < 0`, and `0 < a ^ 2 - 4 * b`. -/
def biquadHasTwoPos (a b : ℝ) : Prop :=
  0 < b ∧ a < 0 ∧ 0 < biquadraticDisc a b

/-- Explicit defining formula for `ODE.biquadHasTwoPos`. -/
theorem biquadHasTwoPos_def (a b : ℝ) :
    biquadHasTwoPos a b = (0 < b ∧ a < 0 ∧ 0 < biquadraticDisc a b) := rfl

/-- Equational characterization of `ODE.biquadHasTwoPos`. -/
@[simp, grind =]
theorem biquadHasTwoPos_iff {a b : ℝ} :
    biquadHasTwoPos a b ↔ 0 < b ∧ a < 0 ∧ 0 < biquadraticDisc a b := Iff.rfl

/-- The upper positive root `ω⁺ = √((-a + √(a ^ 2 - 4 * b)) / 2)` of the biquadratic equation
`ω ^ 4 + a * ω ^ 2 + b = 0`. -/
noncomputable def biquadFreqPos (a b : ℝ) : ℝ :=
  Real.sqrt ((-a + Real.sqrt (biquadraticDisc a b)) / 2)

/-- Explicit defining formula for `ODE.biquadFreqPos`. -/
theorem biquadFreqPos_def (a b : ℝ) :
    biquadFreqPos a b = Real.sqrt ((-a + Real.sqrt (biquadraticDisc a b)) / 2) := rfl

/-- Evaluation formula for `ODE.biquadFreqPos`. -/
@[simp, grind =]
theorem biquadFreqPos_apply (a b : ℝ) :
    biquadFreqPos a b = Real.sqrt ((-a + Real.sqrt (a ^ 2 - 4 * b)) / 2) := by
  rw [biquadFreqPos_def, biquadraticDisc_apply]

/-- Identification of `ODE.biquadFreqPos` with `ODE.biquadraticHyperbolicRate`. -/
theorem biquadFreqPos_eq_biquadraticHyperbolicRate (a b : ℝ) :
    biquadFreqPos a b = biquadraticHyperbolicRate a b := by
  rw [biquadFreqPos_def, biquadraticHyperbolicRate_def, biquadraticDisc_apply]

/-- The lower positive root `ω⁻ = √((-a - √(a ^ 2 - 4 * b)) / 2)` of the biquadratic equation
`ω ^ 4 + a * ω ^ 2 + b = 0`. -/
noncomputable def biquadFreqNeg (a b : ℝ) : ℝ :=
  Real.sqrt ((-a - Real.sqrt (biquadraticDisc a b)) / 2)

/-- Explicit defining formula for `ODE.biquadFreqNeg`. -/
theorem biquadFreqNeg_def (a b : ℝ) :
    biquadFreqNeg a b = Real.sqrt ((-a - Real.sqrt (biquadraticDisc a b)) / 2) := rfl

/-- Evaluation formula for `ODE.biquadFreqNeg`. -/
@[simp, grind =]
theorem biquadFreqNeg_apply (a b : ℝ) :
    biquadFreqNeg a b = Real.sqrt ((-a - Real.sqrt (a ^ 2 - 4 * b)) / 2) := by
  rw [biquadFreqNeg_def, biquadraticDisc_apply]

private lemma biquad_inner_pos {a b : ℝ} (h : biquadHasOnePos a b ∨ biquadHasTwoPos a b) :
    0 < biquadraticDisc a b ∧ 0 < (-a + Real.sqrt (biquadraticDisc a b)) / 2 := by
  rcases h with h1 | h2
  · rcases h1 with hb | ⟨rfl, ha⟩
    · have hd : 0 < biquadraticDisc a b := by rw [biquadraticDisc_apply]; nlinarith [sq_nonneg a]
      have habs : |a| < Real.sqrt (biquadraticDisc a b) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg a) (by rw [biquadraticDisc_apply]; linarith)
      exact ⟨hd, by linarith [le_abs_self a]⟩
    · have hd : 0 < biquadraticDisc a 0 := by rw [biquadraticDisc_apply]; nlinarith
      have hsq : Real.sqrt (biquadraticDisc a 0) = -a := by
        rw [biquadraticDisc_apply, mul_zero, sub_zero, Real.sqrt_sq_eq_abs, abs_of_neg ha]
      exact ⟨hd, by linarith⟩
  · rcases h2 with ⟨_, ha, hd⟩
    have hsqpos : 0 < Real.sqrt (biquadraticDisc a b) := Real.sqrt_pos.mpr hd
    exact ⟨hd, by linarith⟩

/-- Strict positivity of `ODE.biquadFreqPos` whenever `ODE.biquadHasOnePos` or
`ODE.biquadHasTwoPos` holds. -/
theorem biquadFreqPos_pos {a b : ℝ} (h : biquadHasOnePos a b ∨ biquadHasTwoPos a b) :
    0 < biquadFreqPos a b := by
  rw [biquadFreqPos_def]
  exact Real.sqrt_pos.mpr (biquad_inner_pos h).2

/-- Closed formula for `ODE.biquadFreqPos a b ^ 2`. -/
theorem biquadFreqPos_sq {a b : ℝ} (h : biquadHasOnePos a b ∨ biquadHasTwoPos a b) :
    biquadFreqPos a b ^ 2 = (-a + Real.sqrt (biquadraticDisc a b)) / 2 := by
  rw [biquadFreqPos_def, Real.sq_sqrt (biquad_inner_pos h).2.le]

/-- Strict positivity of `ODE.biquadFreqNeg` under `ODE.biquadHasTwoPos`. -/
theorem biquadFreqNeg_pos {a b : ℝ} (h : biquadHasTwoPos a b) :
    0 < biquadFreqNeg a b := by
  rcases h with ⟨hb, ha, hd⟩
  have hdisc : 0 < a ^ 2 - 4 * b := by rwa [biquadraticDisc_apply] at hd
  have hsq_lt : Real.sqrt (biquadraticDisc a b) < -a := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ -a)]
    exact Real.sqrt_lt_sqrt hd.le (by rw [biquadraticDisc_apply]; nlinarith)
  rw [biquadFreqNeg_def]
  exact Real.sqrt_pos.mpr (by linarith)

/-- Closed formula for `ODE.biquadFreqNeg a b ^ 2`. -/
theorem biquadFreqNeg_sq {a b : ℝ} (h : biquadHasTwoPos a b) :
    biquadFreqNeg a b ^ 2 = (-a - Real.sqrt (biquadraticDisc a b)) / 2 := by
  have hpos := biquadFreqNeg_pos h
  rw [biquadFreqNeg_def] at hpos ⊢
  exact Real.sq_sqrt (Real.sqrt_pos.mp hpos).le

/-- Strict separation `ODE.biquadFreqNeg a b < ODE.biquadFreqPos a b` under
`ODE.biquadHasTwoPos`. -/
theorem biquadFreqNeg_lt_biquadFreqPos {a b : ℝ} (h : biquadHasTwoPos a b) :
    biquadFreqNeg a b < biquadFreqPos a b := by
  have hsq : biquadFreqNeg a b ^ 2 < biquadFreqPos a b ^ 2 := by
    rw [biquadFreqNeg_sq h, biquadFreqPos_sq (Or.inr h)]
    linarith [Real.sqrt_pos.mpr h.2.2]
  exact (sq_lt_sq₀ (biquadFreqNeg_pos h).le (biquadFreqPos_pos (Or.inr h)).le).mp hsq

/-- Vieta sum of squares `ω⁺² + ω⁻² = -a` under `ODE.biquadHasTwoPos`. -/
theorem biquadFreqPos_sq_add_biquadFreqNeg_sq {a b : ℝ} (h : biquadHasTwoPos a b) :
    biquadFreqPos a b ^ 2 + biquadFreqNeg a b ^ 2 = -a := by
  rw [biquadFreqPos_sq (Or.inr h), biquadFreqNeg_sq h]
  ring

/-- Vieta product of squares `ω⁺² * ω⁻² = b` under `ODE.biquadHasTwoPos`. -/
theorem biquadFreqPos_sq_mul_biquadFreqNeg_sq {a b : ℝ} (h : biquadHasTwoPos a b) :
    biquadFreqPos a b ^ 2 * biquadFreqNeg a b ^ 2 = b := by
  rw [biquadFreqPos_sq (Or.inr h), biquadFreqNeg_sq h]
  have hd : Real.sqrt (biquadraticDisc a b) ^ 2 = a ^ 2 - 4 * b := by
    rw [Real.sq_sqrt h.2.2.le, biquadraticDisc_apply]
  nlinarith

/-- `ODE.biquadFreqPos` solves `ODE.biquadraticRealPoly a b` whenever `ODE.biquadHasOnePos` or
`ODE.biquadHasTwoPos` holds. -/
theorem biquadraticRealPoly_biquadFreqPos {a b : ℝ}
    (h : biquadHasOnePos a b ∨ biquadHasTwoPos a b) :
    biquadraticRealPoly a b (biquadFreqPos a b) = 0 := by
  have hd := (biquad_inner_pos h).1
  have hsq := biquadFreqPos_sq h
  have hdisc : Real.sqrt (biquadraticDisc a b) ^ 2 = a ^ 2 - 4 * b := by
    rw [Real.sq_sqrt hd.le, biquadraticDisc_apply]
  rw [biquadraticRealPoly_apply]
  have hlin : (2 * biquadFreqPos a b ^ 2 + a) ^ 2 = a ^ 2 - 4 * b := by
    rw [show 2 * biquadFreqPos a b ^ 2 + a = Real.sqrt (biquadraticDisc a b) by linarith]
    exact hdisc
  linarith

/-- `ODE.biquadFreqNeg` solves `ODE.biquadraticRealPoly a b` under `ODE.biquadHasTwoPos`. -/
theorem biquadraticRealPoly_biquadFreqNeg {a b : ℝ} (h : biquadHasTwoPos a b) :
    biquadraticRealPoly a b (biquadFreqNeg a b) = 0 := by
  have h2 := biquadFreqPos_sq_add_biquadFreqNeg_sq h
  have h3 := biquadFreqPos_sq_mul_biquadFreqNeg_sq h
  rw [biquadraticRealPoly_apply]
  linear_combination biquadFreqNeg a b ^ 2 * h2 - h3

/-- Complete classification of positive roots when `ODE.biquadHasOnePos a b`. -/
theorem biquadraticRealPoly_eq_zero_iff_pos_of_one {a b ω : ℝ}
    (h : biquadHasOnePos a b) (hω : 0 < ω) :
    biquadraticRealPoly a b ω = 0 ↔ ω = biquadFreqPos a b := by
  constructor
  · intro hr
    have hroot : biquadraticRealPoly a b (biquadFreqPos a b) = 0 :=
      biquadraticRealPoly_biquadFreqPos (Or.inl h)
    rw [biquadraticRealPoly_apply] at hr hroot
    set u := ω ^ 2
    set up := biquadFreqPos a b ^ 2
    have hfact : (u - up) * (u + up + a) = 0 := by linear_combination hr - hroot
    rcases mul_eq_zero.mp hfact with hdiff | hsum
    · have hsq : ω ^ 2 = biquadFreqPos a b ^ 2 := sub_eq_zero.mp hdiff
      exact (sq_eq_sq₀ hω.le (biquadFreqPos_pos (Or.inl h)).le).mp hsq
    · have hadd : u + up = -a := by linarith
      have hu_pos : 0 < u := pow_pos hω 2
      have hup_pos : 0 < up := pow_pos (biquadFreqPos_pos (Or.inl h)) 2
      have hmul : u * up = b := by linear_combination -hr + u * hadd
      rcases h with hb | ⟨rfl, ha⟩
      · nlinarith [mul_pos hu_pos hup_pos]
      · exact False.elim ((mul_pos hu_pos hup_pos).ne' hmul)
  · rintro rfl
    exact biquadraticRealPoly_biquadFreqPos (Or.inl h)

/-- Complete classification of positive roots when `ODE.biquadHasTwoPos a b`. -/
theorem biquadraticRealPoly_eq_zero_iff_pos_of_two {a b ω : ℝ}
    (h : biquadHasTwoPos a b) (hω : 0 < ω) :
    biquadraticRealPoly a b ω = 0 ↔ ω = biquadFreqPos a b ∨ ω = biquadFreqNeg a b := by
  constructor
  · intro hr
    have hsum := biquadFreqPos_sq_add_biquadFreqNeg_sq h
    have hmul := biquadFreqPos_sq_mul_biquadFreqNeg_sq h
    rw [biquadraticRealPoly_apply] at hr
    have hfact : (ω ^ 2 - biquadFreqPos a b ^ 2) * (ω ^ 2 - biquadFreqNeg a b ^ 2) = 0 := by
      linear_combination hr - ω ^ 2 * hsum + hmul
    rcases mul_eq_zero.mp hfact with hp | hm
    · exact Or.inl ((sq_eq_sq₀ hω.le (biquadFreqPos_pos (Or.inr h)).le).mp (sub_eq_zero.mp hp))
    · exact Or.inr ((sq_eq_sq₀ hω.le (biquadFreqNeg_pos h).le).mp (sub_eq_zero.mp hm))
  · rintro (rfl | rfl)
    · exact biquadraticRealPoly_biquadFreqPos (Or.inr h)
    · exact biquadraticRealPoly_biquadFreqNeg h

/-- No positive roots of `ODE.biquadraticRealPoly a b` exist when `0 ≤ b` and either `0 ≤ a`
(with `0 < b` or `0 ≤ a`) or `biquadraticDisc a b < 0`. -/
theorem biquadraticRealPoly_ne_zero_of_pos {a b ω : ℝ} (hb : 0 ≤ b)
    (hcond : 0 ≤ a ∨ biquadraticDisc a b < 0) (hω : 0 < ω) :
    biquadraticRealPoly a b ω ≠ 0 := by
  rw [biquadraticRealPoly_apply]
  rcases hcond with ha | hd
  · have hpos : 0 < ω ^ 4 := pow_pos hω 4
    nlinarith [sq_nonneg ω]
  · rw [biquadraticDisc_apply] at hd
    have hid : 4 * (ω ^ 4 + a * ω ^ 2 + b) = (2 * ω ^ 2 + a) ^ 2 + (4 * b - a ^ 2) := by ring
    nlinarith [sq_nonneg (2 * ω ^ 2 + a)]

/-- Exact derivative of `ω ↦ ω ^ 2 * (ω ^ 4 + a * ω ^ 2 + b)`:
`F'(ω) = 2 * ω * (ω ^ 4 + a * ω ^ 2 + b) + 2 * ω ^ 3 * (2 * ω ^ 2 + a)`. -/
theorem hasDerivAt_sq_mul_biquadraticRealPoly (a b ω : ℝ) :
    HasDerivAt (fun w : ℝ ↦ w ^ 2 * biquadraticRealPoly a b w)
      (2 * ω * biquadraticRealPoly a b ω + 2 * ω ^ 3 * (2 * ω ^ 2 + a)) ω := by
  have hrew : (fun w : ℝ ↦ w ^ 2 * biquadraticRealPoly a b w) =
      fun w : ℝ ↦ w ^ 6 + a * w ^ 4 + b * w ^ 2 := by
    funext w; rw [biquadraticRealPoly_apply]; ring
  rw [hrew, biquadraticRealPoly_apply]
  have hd6 : HasDerivAt (fun x : ℝ ↦ x ^ 6) (6 * ω ^ 5) ω := by
    simpa using hasDerivAt_pow 6 ω
  have hd4 : HasDerivAt (fun x : ℝ ↦ a * x ^ 4) (a * (4 * ω ^ 3)) ω := by
    simpa using (hasDerivAt_pow 4 ω).const_mul a
  have hd2 : HasDerivAt (fun x : ℝ ↦ b * x ^ 2) (b * (2 * ω)) ω := by
    simpa using (hasDerivAt_pow 2 ω).const_mul b
  exact ((hd6.add hd4).add hd2).congr_deriv (by ring)

/-- Derivative `F'(ω) = 2 * ω ^ 3 * (2 * ω ^ 2 + a)` at any root `ω` of
`ODE.biquadraticRealPoly a b ω = 0`. -/
theorem hasDerivAt_sq_mul_biquadraticRealPoly_of_eq_zero {a b ω : ℝ}
    (hω : biquadraticRealPoly a b ω = 0) :
    HasDerivAt (fun w : ℝ ↦ w ^ 2 * biquadraticRealPoly a b w)
      (2 * ω ^ 3 * (2 * ω ^ 2 + a)) ω := by
  have hd := hasDerivAt_sq_mul_biquadraticRealPoly a b ω
  rwa [hω, mul_zero, zero_add] at hd

/-- Strictly positive slope sign `0 < 2 * (ω⁺) ^ 2 + a` at `ODE.biquadFreqPos`. -/
theorem two_mul_biquadFreqPos_sq_add_pos {a b : ℝ}
    (h : biquadHasOnePos a b ∨ biquadHasTwoPos a b) :
    0 < 2 * biquadFreqPos a b ^ 2 + a := by
  rw [biquadFreqPos_sq h]
  have hd := (biquad_inner_pos h).1
  linarith [Real.sqrt_pos.mpr hd]

/-- Strictly negative slope sign `2 * (ω⁻) ^ 2 + a < 0` at `ODE.biquadFreqNeg`. -/
theorem two_mul_biquadFreqNeg_sq_add_neg {a b : ℝ} (h : biquadHasTwoPos a b) :
    2 * biquadFreqNeg a b ^ 2 + a < 0 := by
  rw [biquadFreqNeg_sq h]
  linarith [Real.sqrt_pos.mpr h.2.2]

/-- Strictly positive derivative `0 < 2 * (ω⁺) ^ 3 * (2 * (ω⁺) ^ 2 + a)` at `ODE.biquadFreqPos`. -/
theorem sq_mul_biquadraticRealPoly_deriv_biquadFreqPos_pos {a b : ℝ}
    (h : biquadHasOnePos a b ∨ biquadHasTwoPos a b) :
    0 < 2 * biquadFreqPos a b ^ 3 * (2 * biquadFreqPos a b ^ 2 + a) :=
  mul_pos (mul_pos zero_lt_two (pow_pos (biquadFreqPos_pos h) 3))
    (two_mul_biquadFreqPos_sq_add_pos h)

/-- Strictly negative derivative `2 * (ω⁻) ^ 3 * (2 * (ω⁻) ^ 2 + a) < 0` at
`ODE.biquadFreqNeg`. -/
theorem sq_mul_biquadraticRealPoly_deriv_biquadFreqNeg_neg {a b : ℝ} (h : biquadHasTwoPos a b) :
    2 * biquadFreqNeg a b ^ 3 * (2 * biquadFreqNeg a b ^ 2 + a) < 0 :=
  mul_neg_of_pos_of_neg (mul_pos zero_lt_two (pow_pos (biquadFreqNeg_pos h) 3))
    (two_mul_biquadFreqNeg_sq_add_neg h)

private lemma hasDerivAt_biquadraticDisc {a₁ a₀ : ℝ → ℝ} {a₁' a₀' τ : ℝ}
    (h₁ : HasDerivAt a₁ a₁' τ) (h₀ : HasDerivAt a₀ a₀' τ) :
    HasDerivAt (fun t ↦ biquadraticDisc (a₁ t) (a₀ t)) (2 * a₁ τ * a₁' - 4 * a₀') τ := by
  simp_rw [biquadraticDisc_apply]
  have hp : HasDerivAt (fun t ↦ a₁ t ^ 2) (2 * a₁ τ * a₁') τ :=
    ((hasDerivAt_pow 2 (a₁ τ)).comp τ h₁).congr_deriv (by norm_num)
  exact hp.sub (h₀.const_mul 4)

/-- Chain-rule derivative of the upper positive root branch `t ↦ ODE.biquadFreqPos (a₁ t) (a₀ t)`:
`ω'(τ) = -(a₁'(τ) * ω(τ) ^ 2 + a₀'(τ)) / (2 * ω(τ) * (2 * ω(τ) ^ 2 + a₁(τ)))`. -/
theorem hasDerivAt_biquadFreqPos {a₁ a₀ : ℝ → ℝ} {a₁' a₀' τ : ℝ}
    (h : biquadHasOnePos (a₁ τ) (a₀ τ) ∨ biquadHasTwoPos (a₁ τ) (a₀ τ))
    (h₁ : HasDerivAt a₁ a₁' τ) (h₀ : HasDerivAt a₀ a₀' τ) :
    HasDerivAt (fun t ↦ biquadFreqPos (a₁ t) (a₀ t))
      (-(a₁' * biquadFreqPos (a₁ τ) (a₀ τ) ^ 2 + a₀') /
        (2 * biquadFreqPos (a₁ τ) (a₀ τ) * (2 * biquadFreqPos (a₁ τ) (a₀ τ) ^ 2 + a₁ τ))) τ := by
  set ω := biquadFreqPos (a₁ τ) (a₀ τ)
  have hω : 0 < ω := biquadFreqPos_pos h
  have hd_pos : 0 < biquadraticDisc (a₁ τ) (a₀ τ) := (biquad_inner_pos h).1
  have hin_pos : 0 < (-a₁ τ + Real.sqrt (biquadraticDisc (a₁ τ) (a₀ τ))) / 2 :=
    (biquad_inner_pos h).2
  have hdisc0 : HasDerivAt (fun t ↦ biquadraticDisc (a₁ t) (a₀ t))
      (2 * a₁ τ * a₁' - 4 * a₀') τ := hasDerivAt_biquadraticDisc h₁ h₀
  have hdisc := hdisc0.sqrt hd_pos.ne'
  have hin_arg : HasDerivAt (fun t ↦ (-a₁ t + Real.sqrt (biquadraticDisc (a₁ t) (a₀ t))) / 2)
      ((-a₁' + (2 * a₁ τ * a₁' - 4 * a₀') / (2 * Real.sqrt (biquadraticDisc (a₁ τ) (a₀ τ)))) / 2)
      τ :=
    ((h₁.neg.add hdisc).div_const 2).congr_deriv (by ring)
  have hin := hin_arg.sqrt hin_pos.ne'
  have hsq : Real.sqrt (biquadraticDisc (a₁ τ) (a₀ τ)) = 2 * ω ^ 2 + a₁ τ := by
    have := biquadFreqPos_sq h
    linarith
  have hslope : 0 < 2 * ω ^ 2 + a₁ τ := two_mul_biquadFreqPos_sq_add_pos h
  have hlin_s : Real.sqrt ((-a₁ τ + Real.sqrt (biquadraticDisc (a₁ τ) (a₀ τ))) / 2) = ω := rfl
  refine hin.congr_deriv ?_
  rw [hlin_s, hsq]
  field_simp [hω.ne', hslope.ne']
  ring

/-- Chain-rule derivative of the lower positive root branch `t ↦ ODE.biquadFreqNeg (a₁ t) (a₀ t)`:
`ω'(τ) = -(a₁'(τ) * ω(τ) ^ 2 + a₀'(τ)) / (2 * ω(τ) * (2 * ω(τ) ^ 2 + a₁(τ)))`. -/
theorem hasDerivAt_biquadFreqNeg {a₁ a₀ : ℝ → ℝ} {a₁' a₀' τ : ℝ}
    (h : biquadHasTwoPos (a₁ τ) (a₀ τ))
    (h₁ : HasDerivAt a₁ a₁' τ) (h₀ : HasDerivAt a₀ a₀' τ) :
    HasDerivAt (fun t ↦ biquadFreqNeg (a₁ t) (a₀ t))
      (-(a₁' * biquadFreqNeg (a₁ τ) (a₀ τ) ^ 2 + a₀') /
        (2 * biquadFreqNeg (a₁ τ) (a₀ τ) * (2 * biquadFreqNeg (a₁ τ) (a₀ τ) ^ 2 + a₁ τ))) τ := by
  set ω := biquadFreqNeg (a₁ τ) (a₀ τ)
  have hω : 0 < ω := biquadFreqNeg_pos h
  have hd_pos : 0 < biquadraticDisc (a₁ τ) (a₀ τ) := h.2.2
  have hsq_neg : (-a₁ τ - Real.sqrt (biquadraticDisc (a₁ τ) (a₀ τ))) / 2 = ω ^ 2 :=
    (biquadFreqNeg_sq h).symm
  have hin_pos : 0 < (-a₁ τ - Real.sqrt (biquadraticDisc (a₁ τ) (a₀ τ))) / 2 := by
    rw [hsq_neg]; positivity
  have hdisc0 : HasDerivAt (fun t ↦ biquadraticDisc (a₁ t) (a₀ t))
      (2 * a₁ τ * a₁' - 4 * a₀') τ := hasDerivAt_biquadraticDisc h₁ h₀
  have hdisc := hdisc0.sqrt hd_pos.ne'
  have hin_arg : HasDerivAt (fun t ↦ (-a₁ t - Real.sqrt (biquadraticDisc (a₁ t) (a₀ t))) / 2)
      ((-a₁' - (2 * a₁ τ * a₁' - 4 * a₀') / (2 * Real.sqrt (biquadraticDisc (a₁ τ) (a₀ τ)))) / 2)
      τ :=
    ((h₁.neg.sub hdisc).div_const 2).congr_deriv (by ring)
  have hin := hin_arg.sqrt hin_pos.ne'
  have hsq : Real.sqrt (biquadraticDisc (a₁ τ) (a₀ τ)) = -(2 * ω ^ 2 + a₁ τ) := by
    linarith [biquadFreqNeg_sq h]
  have hslope : 2 * ω ^ 2 + a₁ τ < 0 := two_mul_biquadFreqNeg_sq_add_neg h
  have hlin_s : Real.sqrt ((-a₁ τ - Real.sqrt (biquadraticDisc (a₁ τ) (a₀ τ))) / 2) = ω := rfl
  refine hin.congr_deriv ?_
  rw [hlin_s, hsq]
  field_simp [hω.ne', hslope.ne]
  ring

end BiquadraticRoots

/-! ### 2. Unit-Circle Phase Angles and Smooth Local Lifts -/

section UnitPhaseAngle

/-- Canonical angle `θ ∈ [0, 2π)` of a complex number `z : ℂ`:
`Complex.arg z` when `0 ≤ z.im`, and `Complex.arg z + 2 * Real.pi` when `z.im < 0`. -/
noncomputable def unitPhaseAngle (z : ℂ) : ℝ :=
  if 0 ≤ z.im then Complex.arg z else Complex.arg z + 2 * Real.pi

/-- Explicit defining formula for `ODE.unitPhaseAngle`. -/
theorem unitPhaseAngle_def (z : ℂ) :
    unitPhaseAngle z = if 0 ≤ z.im then Complex.arg z else Complex.arg z + 2 * Real.pi := rfl

/-- `ODE.unitPhaseAngle z` always lies in `[0, 2π)`. -/
theorem unitPhaseAngle_mem_Ico (z : ℂ) : unitPhaseAngle z ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [unitPhaseAngle_def]
  split_ifs with him
  · exact ⟨Complex.arg_nonneg_iff.mpr him,
      (Complex.arg_le_pi z).trans_lt (by linarith [Real.pi_pos])⟩
  · have hneg : z.im < 0 := lt_of_not_ge him
    exact ⟨by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos],
      by linarith [Complex.arg_neg_iff.mpr hneg]⟩

/-- Nonnegativity of `ODE.unitPhaseAngle`. -/
theorem unitPhaseAngle_nonneg (z : ℂ) : 0 ≤ unitPhaseAngle z :=
  (unitPhaseAngle_mem_Ico z).1

/-- Strict upper bound `ODE.unitPhaseAngle z < 2 * Real.pi`. -/
theorem unitPhaseAngle_lt_two_pi (z : ℂ) : unitPhaseAngle z < 2 * Real.pi :=
  (unitPhaseAngle_mem_Ico z).2

/-- On the unit circle (`‖z‖ = 1`), `Complex.exp (↑(unitPhaseAngle z) * I) = z`. -/
theorem exp_unitPhaseAngle_mul_I {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp ((unitPhaseAngle z : ℂ) * Complex.I) = z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [unitPhaseAngle_def]
  split_ifs
  · simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  · push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z

/-- Real cosine of `ODE.unitPhaseAngle z` on the unit circle (`‖z‖ = 1`). -/
theorem cos_unitPhaseAngle {z : ℂ} (hz : ‖z‖ = 1) :
    Real.cos (unitPhaseAngle z) = z.re := by
  have h := congrArg Complex.re (exp_unitPhaseAngle_mul_I hz)
  simpa only [Complex.exp_ofReal_mul_I_re] using h

/-- Real sine of `ODE.unitPhaseAngle z` on the unit circle (`‖z‖ = 1`). -/
theorem sin_unitPhaseAngle {z : ℂ} (hz : ‖z‖ = 1) :
    Real.sin (unitPhaseAngle z) = z.im := by
  have h := congrArg Complex.im (exp_unitPhaseAngle_mul_I hz)
  simpa only [Complex.exp_ofReal_mul_I_im] using h

/-- For `‖z‖ = 1`, `ODE.unitPhaseAngle z = 0` if and only if `z = 1`. -/
theorem unitPhaseAngle_eq_zero_iff {z : ℂ} (hz : ‖z‖ = 1) :
    unitPhaseAngle z = 0 ↔ z = 1 := by
  constructor
  · intro h
    have hexp := exp_unitPhaseAngle_mul_I hz
    rw [h] at hexp
    simpa using hexp.symm
  · rintro rfl
    simp [unitPhaseAngle_def]

/-- For `‖z‖ = 1`, `0 < ODE.unitPhaseAngle z` if and only if `z ≠ 1`. -/
theorem unitPhaseAngle_pos_iff {z : ℂ} (hz : ‖z‖ = 1) :
    0 < unitPhaseAngle z ↔ z ≠ 1 := by
  rw [lt_iff_le_and_ne, ne_comm]
  simp [unitPhaseAngle_nonneg z, unitPhaseAngle_eq_zero_iff hz]

/-- Uniqueness of the canonical angle on `[0, 2π)` realizing `exp (↑θ * I) = z`. -/
theorem unitPhaseAngle_eq_of_mem_Ico {θ : ℝ} {z : ℂ}
    (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) (hexp : Complex.exp ((θ : ℂ) * Complex.I) = z) :
    unitPhaseAngle z = θ := by
  have hz : ‖z‖ = 1 := by rw [← hexp, Complex.norm_exp_ofReal_mul_I]
  have hdiff : Complex.exp (((unitPhaseAngle z - θ : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast
    rw [sub_mul, Complex.exp_sub, exp_unitPhaseAngle_mul_I hz, hexp, div_self]
    exact fun h ↦ by simp [h] at hz
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hdiff
  have hk_real : unitPhaseAngle z - θ = (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simpa [mul_assoc] using him
  have hmem := unitPhaseAngle_mem_Ico z
  have hk0 : k = 0 := by
    by_contra hkne
    rcases Int.lt_trichotomy k 0 with hklt | hkeq | hkgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hklt
      nlinarith [Real.pi_pos, hmem.1, hθ.2]
    · exact hkne hkeq
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hkgt
      nlinarith [Real.pi_pos, hmem.2, hθ.1]
  rw [hk0, Int.cast_zero, zero_mul] at hk_real
  linarith

/-- Integer period classification on `[0, ∞)`: if `ω > 0`, `τ ≥ 0`, `‖z‖ = 1`, and
`exp (↑(ω * τ) * I) = z`, then `ω * τ = unitPhaseAngle z + 2 * π * n` for a natural `n : ℕ`. -/
theorem exists_nat_eq_of_exp_mul_I_eq {ω τ : ℝ} {z : ℂ} (hω : 0 < ω) (hτ : 0 ≤ τ)
    (hz : ‖z‖ = 1) (hexp : Complex.exp (((ω * τ : ℝ) : ℂ) * Complex.I) = z) :
    ∃ n : ℕ, τ = (unitPhaseAngle z + 2 * Real.pi * n) / ω := by
  have hsub_cast : (((ω * τ - unitPhaseAngle z : ℝ) : ℂ) * Complex.I) =
      ((ω * τ : ℝ) : ℂ) * Complex.I - (unitPhaseAngle z : ℂ) * Complex.I := by
    push_cast; ring
  have hdiff : Complex.exp (((ω * τ - unitPhaseAngle z : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [hsub_cast, Complex.exp_sub, hexp, exp_unitPhaseAngle_mul_I hz, div_self]
    exact fun h ↦ by simp [h] at hz
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hdiff
  have hk_real : ω * τ - unitPhaseAngle z = (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simpa [mul_assoc] using him
  have hk_nonneg : 0 ≤ k := by
    by_contra hlt
    have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hlt)
    have hprod : 0 ≤ ω * τ := mul_nonneg hω.le hτ
    nlinarith [Real.pi_pos, unitPhaseAngle_lt_two_pi z]
  lift k to ℕ using hk_nonneg
  simp only [Int.cast_natCast] at hk_real
  refine ⟨k, ?_⟩
  exact (eq_div_iff hω.ne').mpr (by linarith)

/-- Away from `[0, ∞)` (i.e., when `-z ∈ Complex.slitPlane`), `unitPhaseAngle z` coincides with
the smooth function `Complex.arg (-z) + Real.pi`. -/
theorem unitPhaseAngle_eq_arg_neg_add_pi {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    unitPhaseAngle z = Complex.arg (-z) + Real.pi := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hz1 : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz0)]
  have hexp : Complex.exp (((Complex.arg (-z) + Real.pi : ℝ) : ℂ) * Complex.I) =
      z / (‖z‖ : ℂ) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_arg_mul_I (neg_ne_zero.mpr hz0),
      norm_neg]
    ring
  have hmem : Complex.arg (-z) + Real.pi ∈ Set.Ico 0 (2 * Real.pi) := by
    have hneg_le : -Real.pi < Complex.arg (-z) := Complex.neg_pi_lt_arg (-z)
    have hlt_pi : Complex.arg (-z) < Real.pi :=
      Complex.arg_lt_pi_iff.mpr (Or.imp le_of_lt id (Complex.mem_slitPlane_iff.mp hz))
    exact ⟨by linarith, by linarith⟩
  have hsame : unitPhaseAngle (z / (‖z‖ : ℂ)) = unitPhaseAngle z := by
    rw [unitPhaseAngle_def, unitPhaseAngle_def]
    have him_eq : (z / (‖z‖ : ℂ)).im = z.im / ‖z‖ := Complex.div_ofReal_im z ‖z‖
    have him_iff : 0 ≤ (z / (‖z‖ : ℂ)).im ↔ 0 ≤ z.im := by
      rw [him_eq]
      exact div_nonneg_iff.trans (by
        constructor
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact h1
          · exact absurd h2 (not_le_of_gt (norm_pos_iff.mpr hz0))
        · intro h1
          exact Or.inl ⟨h1, norm_nonneg z⟩)
    have harg : Complex.arg (z / (‖z‖ : ℂ)) = Complex.arg z := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv]
      exact Complex.arg_mul_ofReal z (inv_pos.mpr (norm_pos_iff.mpr hz0))
    have hif : (if 0 ≤ (z / (‖z‖ : ℂ)).im then Complex.arg z else Complex.arg z + 2 * Real.pi) =
        if 0 ≤ z.im then Complex.arg z else Complex.arg z + 2 * Real.pi := by
      simp only [him_iff]
    rw [harg, hif]
  rw [← hsame]
  exact unitPhaseAngle_eq_of_mem_Ico hmem hexp

/-- On the unit circle (`‖z‖ = 1`), `z ≠ 1` guarantees `-z ∈ Complex.slitPlane`. -/
theorem neg_mem_slitPlane_of_norm_eq_one_ne_one {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    -z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  have him0 : z.im = 0 := by
    have h2 := hnot.2
    simp only [Complex.neg_im, neg_eq_zero] at h2
    exact h2
  have hre : z.re ^ 2 = 1 := by
    have hn : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
    rw [Complex.normSq_apply, him0, mul_zero, add_zero, ← sq] at hn
    exact hn
  rcases sq_eq_one_iff.mp hre with h1 | hm1
  · exact hz1 (Complex.ext h1 him0)
  · have hnegre : 0 < (-z).re := by simp [hm1]
    linarith [hnot.1, hnegre]

/-- Derivative of `t ↦ ODE.unitPhaseAngle (z t)` whenever `-z t₀ ∈ Complex.slitPlane`. -/
theorem hasDerivAt_unitPhaseAngle {z : ℝ → ℂ} {z' : ℂ} {t₀ : ℝ}
    (hz : HasDerivAt z z' t₀) (hns : -z t₀ ∈ Complex.slitPlane) :
    HasDerivAt (fun t ↦ unitPhaseAngle (z t)) ((z' / z t₀).im) t₀ := by
  have hopen : IsOpen {w : ℂ | -w ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage continuous_neg
  have hev : ∀ᶠ t in 𝓝 t₀, unitPhaseAngle (z t) = Complex.arg (-z t) + Real.pi := by
    filter_upwards [hz.continuousAt.preimage_mem_nhds (hopen.mem_nhds hns)] with t ht
    exact unitPhaseAngle_eq_arg_neg_add_pi ht
  have hzneg : HasDerivAt (fun t : ℝ ↦ -z t) (-z') t₀ := hz.neg
  have hf_ℂ : HasDerivAt (fun w : ℂ ↦ -w) (-1 : ℂ) (z t₀) := (hasDerivAt_id (z t₀)).neg
  have hfd_arg : HasFDerivAt (fun w : ℂ ↦ Complex.arg (-w))
      (Complex.imCLM ∘L ((ContinuousLinearMap.toSpanSingleton ℂ ((-1 : ℂ) / -z t₀)).restrictScalars
        ℝ)) (z t₀) := hf_ℂ.hasFDerivAt_arg hns
  have hd_arg : HasDerivAt (fun t ↦ Complex.arg (-z t) + Real.pi)
      ((Complex.imCLM ∘L
        ((ContinuousLinearMap.toSpanSingleton ℂ ((-1 : ℂ) / -z t₀)).restrictScalars ℝ)) z')
      t₀ := by
    simpa only [Function.comp_def] using (hfd_arg.comp_hasDerivAt t₀ hz).add_const Real.pi
  refine hd_arg.congr_of_eventuallyEq hev |>.congr_deriv ?_
  simp [mul_comm, div_eq_mul_inv]

/-- Smooth local phase lift of a curve `z : ℝ → ℂ` around `t₀`, defined by
`Complex.arg (z t / z t₀) + unitPhaseAngle (z t₀)`. -/
noncomputable def localPhaseLift (z : ℝ → ℂ) (t₀ t : ℝ) : ℝ :=
  Complex.arg (z t / z t₀) + unitPhaseAngle (z t₀)

/-- Explicit defining formula for `ODE.localPhaseLift`. -/
theorem localPhaseLift_def (z : ℝ → ℂ) (t₀ t : ℝ) :
    localPhaseLift z t₀ t = Complex.arg (z t / z t₀) + unitPhaseAngle (z t₀) := rfl

/-- At the base point `t = t₀` (when `z t₀ ≠ 0`), `ODE.localPhaseLift` equals
`ODE.unitPhaseAngle (z t₀)`. -/
@[simp, grind =]
theorem localPhaseLift_self {z : ℝ → ℂ} {t₀ : ℝ} (hz : z t₀ ≠ 0) :
    localPhaseLift z t₀ t₀ = unitPhaseAngle (z t₀) := by
  rw [localPhaseLift_def, div_self hz, Complex.arg_one, zero_add]

/-- On the unit circle, `exp (↑(ODE.localPhaseLift z t₀ t) * I) = z t` whenever `z t ≠ 0` and
`‖z t₀‖ = 1` and `‖z t‖ = 1`. -/
theorem exp_localPhaseLift_mul_I {z : ℝ → ℂ} {t₀ t : ℝ} (ht₀ : ‖z t₀‖ = 1) (ht : ‖z t‖ = 1) :
    Complex.exp ((localPhaseLift z t₀ t : ℂ) * Complex.I) = z t := by
  have hz0 : z t / z t₀ ≠ 0 := div_ne_zero (fun h ↦ by simp [h] at ht)
    (fun h ↦ by simp [h] at ht₀)
  have hnorm : ‖z t / z t₀‖ = 1 := by rw [norm_div, ht, ht₀, div_one]
  rw [localPhaseLift_def]
  push_cast
  rw [add_mul, Complex.exp_add, exp_unitPhaseAngle_mul_I ht₀]
  have h1 : Complex.exp ((Complex.arg (z t / z t₀) : ℂ) * Complex.I) = z t / z t₀ := by
    have hprod := Complex.norm_mul_exp_arg_mul_I (z t / z t₀)
    rwa [hnorm, Complex.ofReal_one, one_mul] at hprod
  rw [h1, div_mul_cancel₀ _ (fun h ↦ by simp [h] at ht₀)]

/-- Unconditional smooth derivative `(z' / z t₀).im` of `ODE.localPhaseLift z t₀` at `t₀`
whenever `HasDerivAt z z' t₀` and `z t₀ ≠ 0`. -/
theorem hasDerivAt_localPhaseLift {z : ℝ → ℂ} {z' : ℂ} {t₀ : ℝ}
    (hz : HasDerivAt z z' t₀) (hz0 : z t₀ ≠ 0) :
    HasDerivAt (localPhaseLift z t₀) ((z' / z t₀).im) t₀ := by
  have hdiv : HasDerivAt (fun t ↦ z t / z t₀) (z' / z t₀) t₀ := hz.div_const (z t₀)
  have h1 : (1 : ℂ) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
  have hfd_w : HasFDerivAt (fun w : ℂ ↦ Complex.arg (w / z t₀))
      (Complex.imCLM ∘L ((ContinuousLinearMap.toSpanSingleton ℂ ((1 : ℂ) / z t₀ /
        (z t₀ / z t₀))).restrictScalars ℝ)) (z t₀) := by
    have hq : HasDerivAt (fun w : ℂ ↦ w / z t₀) ((1 : ℂ) / z t₀) (z t₀) :=
      (hasDerivAt_id (z t₀)).div_const (z t₀)
    exact hq.hasFDerivAt_arg (by rwa [div_self hz0])
  have hcomp := (hfd_w.comp_hasDerivAt t₀ hz).add_const (unitPhaseAngle (z t₀))
  refine hcomp.congr_deriv ?_
  simp [div_self hz0, mul_comm, div_eq_mul_inv]

end UnitPhaseAngle

/-! ### 3. Delay Characteristic Quasipolynomials and Beretta–Kuang Crossing Theory -/

section BerettaKuang

/-- The **delay characteristic quasipolynomial**
`W(τ, z) = P(τ, z) + Q(τ, z) * exp (-z * τ)`. -/
noncomputable def delayCharQuasiPoly (P Q : ℝ → ℂ → ℂ) (τ : ℝ) (z : ℂ) : ℂ :=
  P τ z + Q τ z * Complex.exp (-z * (τ : ℂ))

/-- Explicit defining formula for `ODE.delayCharQuasiPoly`. -/
theorem delayCharQuasiPoly_def (P Q : ℝ → ℂ → ℂ) (τ : ℝ) (z : ℂ) :
    delayCharQuasiPoly P Q τ z = P τ z + Q τ z * Complex.exp (-z * (τ : ℂ)) := rfl

/-- Evaluation formula for `ODE.delayCharQuasiPoly`. -/
@[simp, grind =]
theorem delayCharQuasiPoly_apply (P Q : ℝ → ℂ → ℂ) (τ : ℝ) (z : ℂ) :
    delayCharQuasiPoly P Q τ z = P τ z + Q τ z * Complex.exp (-z * (τ : ℂ)) := rfl

/-- Conjugate symmetry of `ODE.delayCharQuasiPoly` when `P` and `Q` commute with conjugation. -/
theorem delayCharQuasiPoly_conj {P Q : ℝ → ℂ → ℂ}
    (hP : ∀ τ z, P τ (star z) = star (P τ z)) (hQ : ∀ τ z, Q τ (star z) = star (Q τ z))
    (τ : ℝ) (z : ℂ) :
    delayCharQuasiPoly P Q τ (star z) = star (delayCharQuasiPoly P Q τ z) := by
  have hexp : Complex.exp (-star z * (τ : ℂ)) = star (Complex.exp (-z * (τ : ℂ))) := by
    have harg : -star z * (τ : ℂ) = starRingEnd ℂ (-z * (τ : ℂ)) := by
      rw [map_mul, map_neg, Complex.conj_ofReal, starRingEnd_apply]
    rw [harg, Complex.exp_conj, starRingEnd_apply]
  rw [delayCharQuasiPoly_apply, delayCharQuasiPoly_apply, hP, hQ, hexp, star_add, star_mul,
    mul_comm (star (Complex.exp (-z * (τ : ℂ))))]

/-- The **delay switch ratio** `-(star (P(τ, iω) / Q(τ, iω)))`, whose value equals
`exp (i * ω * τ)` along purely imaginary roots `W(τ, iω) = 0`. -/
noncomputable def delaySwitchRatio (P Q : ℝ → ℂ → ℂ) (τ ω : ℝ) : ℂ :=
  -(star (P τ ((ω : ℂ) * Complex.I) / Q τ ((ω : ℂ) * Complex.I)))

/-- Explicit defining formula for `ODE.delaySwitchRatio`. -/
theorem delaySwitchRatio_def (P Q : ℝ → ℂ → ℂ) (τ ω : ℝ) :
    delaySwitchRatio P Q τ ω =
      -(star (P τ ((ω : ℂ) * Complex.I) / Q τ ((ω : ℂ) * Complex.I))) := rfl

/-- Real part `-Re(P(τ, iω) / Q(τ, iω))` of `ODE.delaySwitchRatio`. -/
theorem delaySwitchRatio_re (P Q : ℝ → ℂ → ℂ) (τ ω : ℝ) :
    (delaySwitchRatio P Q τ ω).re =
      -(P τ ((ω : ℂ) * Complex.I) / Q τ ((ω : ℂ) * Complex.I)).re := by
  rw [delaySwitchRatio_def, Complex.neg_re, ← starRingEnd_apply, Complex.conj_re]

/-- Imaginary part `Im(P(τ, iω) / Q(τ, iω))` of `ODE.delaySwitchRatio`. -/
theorem delaySwitchRatio_im (P Q : ℝ → ℂ → ℂ) (τ ω : ℝ) :
    (delaySwitchRatio P Q τ ω).im =
      (P τ ((ω : ℂ) * Complex.I) / Q τ ((ω : ℂ) * Complex.I)).im := by
  rw [delaySwitchRatio_def, Complex.neg_im, ← starRingEnd_apply, Complex.conj_im, neg_neg]

/-- Unit-modulus equivalence for `ODE.delaySwitchRatio` when `Q(τ, iω) ≠ 0`:
`‖delaySwitchRatio P Q τ ω‖ = 1` iff `‖P(τ, iω)‖ = ‖Q(τ, iω)‖`. -/
theorem norm_delaySwitchRatio_eq_one_iff {P Q : ℝ → ℂ → ℂ} {τ ω : ℝ}
    (hQ : Q τ ((ω : ℂ) * Complex.I) ≠ 0) :
    ‖delaySwitchRatio P Q τ ω‖ = 1 ↔
      ‖P τ ((ω : ℂ) * Complex.I)‖ = ‖Q τ ((ω : ℂ) * Complex.I)‖ := by
  rw [delaySwitchRatio_def, norm_neg, ← starRingEnd_apply, Complex.norm_conj, norm_div,
    div_eq_one_iff_eq (norm_ne_zero_iff.mpr hQ)]

/-- Purely imaginary root equivalence for `ODE.delayCharQuasiPoly`: when `Q(τ, iω) ≠ 0`,
`W(τ, iω) = 0 ↔ exp (i * ω * τ) = delaySwitchRatio P Q τ ω`. -/
theorem delayCharQuasiPoly_ofReal_mul_I_eq_zero_iff {P Q : ℝ → ℂ → ℂ} {τ ω : ℝ}
    (hQ : Q τ ((ω : ℂ) * Complex.I) ≠ 0) :
    delayCharQuasiPoly P Q τ ((ω : ℂ) * Complex.I) = 0 ↔
      Complex.exp (((ω * τ : ℝ) : ℂ) * Complex.I) = delaySwitchRatio P Q τ ω := by
  rw [delayCharQuasiPoly_apply, delaySwitchRatio_def]
  have heq : -((ω : ℂ) * Complex.I) * (τ : ℂ) = -(((ω * τ : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [heq, Complex.exp_neg]
  have h1 : Complex.exp (((ω * τ : ℝ) : ℂ) * Complex.I) *
      star (Complex.exp (((ω * τ : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [← starRingEnd_apply, Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hinv : (Complex.exp (((ω * τ : ℝ) : ℂ) * Complex.I))⁻¹ =
      star (Complex.exp (((ω * τ : ℝ) : ℂ) * Complex.I)) :=
    inv_eq_of_mul_eq_one_right h1
  constructor
  · intro h
    have hmul : (Complex.exp (((ω * τ : ℝ) : ℂ) * Complex.I))⁻¹ * Q τ ((ω : ℂ) * Complex.I) =
        -P τ ((ω : ℂ) * Complex.I) := by
      linear_combination h
    have hdiv : (Complex.exp (((ω * τ : ℝ) : ℂ) * Complex.I))⁻¹ =
        -(P τ ((ω : ℂ) * Complex.I) / Q τ ((ω : ℂ) * Complex.I)) := by
      rw [← neg_div]
      exact eq_div_of_mul_eq hQ hmul
    have hstar := congrArg star hdiv
    rw [hinv, star_involutive, star_neg] at hstar
    exact hstar
  · intro h
    have hstar := congrArg star h
    rw [star_neg, star_involutive, ← hinv] at hstar
    have hm := congrArg (fun w ↦ Q τ ((ω : ℂ) * Complex.I) * w) hstar
    rw [mul_neg, mul_div_cancel₀ _ hQ] at hm
    rw [hm, add_neg_cancel]

/-- Equivalent cosine/sine form of `ODE.delayCharQuasiPoly_ofReal_mul_I_eq_zero_iff`. -/
theorem delayCharQuasiPoly_ofReal_mul_I_eq_zero_iff_cos_sin {P Q : ℝ → ℂ → ℂ} {τ ω : ℝ}
    (hQ : Q τ ((ω : ℂ) * Complex.I) ≠ 0) :
    delayCharQuasiPoly P Q τ ((ω : ℂ) * Complex.I) = 0 ↔
      Real.cos (ω * τ) = (delaySwitchRatio P Q τ ω).re ∧
      Real.sin (ω * τ) = (delaySwitchRatio P Q τ ω).im := by
  rw [delayCharQuasiPoly_ofReal_mul_I_eq_zero_iff hQ, Complex.ext_iff,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The **Beretta–Kuang switch angle** `θ(τ, ω) = unitPhaseAngle (delaySwitchRatio P Q τ ω)`. -/
noncomputable def delaySwitchTheta (P Q : ℝ → ℂ → ℂ) (τ ω : ℝ) : ℝ :=
  unitPhaseAngle (delaySwitchRatio P Q τ ω)

/-- Explicit defining formula for `ODE.delaySwitchTheta`. -/
theorem delaySwitchTheta_def (P Q : ℝ → ℂ → ℂ) (τ ω : ℝ) :
    delaySwitchTheta P Q τ ω = unitPhaseAngle (delaySwitchRatio P Q τ ω) := rfl

/-- The **Beretta–Kuang target delay** `τ_n(τ, ω) = (θ(τ, ω) + 2π n) / ω`. -/
noncomputable def delayTargetTime (P Q : ℝ → ℂ → ℂ) (τ ω : ℝ) (n : ℕ) : ℝ :=
  (delaySwitchTheta P Q τ ω + 2 * Real.pi * n) / ω

/-- Explicit defining formula for `ODE.delayTargetTime`. -/
theorem delayTargetTime_def (P Q : ℝ → ℂ → ℂ) (τ ω : ℝ) (n : ℕ) :
    delayTargetTime P Q τ ω n = (delaySwitchTheta P Q τ ω + 2 * Real.pi * n) / ω := rfl

/-- The **Beretta–Kuang switch function** `S_n(τ, ω) = τ - τ_n(τ, ω)`. -/
noncomputable def delaySwitchFun (P Q : ℝ → ℂ → ℂ) (τ ω : ℝ) (n : ℕ) : ℝ :=
  τ - delayTargetTime P Q τ ω n

/-- Explicit defining formula for `ODE.delaySwitchFun`. -/
theorem delaySwitchFun_def (P Q : ℝ → ℂ → ℂ) (τ ω : ℝ) (n : ℕ) :
    delaySwitchFun P Q τ ω n = τ - delayTargetTime P Q τ ω n := rfl

/-- Strict monotonicity `S_m < S_n` for `n < m` when `ω > 0`. -/
theorem delaySwitchFun_strictAnti_nat {P Q : ℝ → ℂ → ℂ} {τ ω : ℝ} (hω : 0 < ω) :
    StrictAnti (delaySwitchFun P Q τ ω) := by
  intro n m hnm
  simp only [delaySwitchFun_def, delayTargetTime_def]
  have hn : (n : ℝ) < m := Nat.cast_lt.mpr hnm
  have hlt : (delaySwitchTheta P Q τ ω + 2 * Real.pi * n) / ω <
      (delaySwitchTheta P Q τ ω + 2 * Real.pi * m) / ω :=
    div_lt_div_of_pos_right (by nlinarith [Real.pi_pos, hn]) hω
  linarith

/-- Comparison `S_n(τ, ω₁) < S_n(τ, ω₂)` whenever `0 < ω₁ < ω₂`, `θ₂ ≤ θ₁`, and either
`0 < θ₂` or `0 < n`. -/
theorem delaySwitchFun_lt_of_omega_lt {P₁ Q₁ P₂ Q₂ : ℝ → ℂ → ℂ} {τ ω₁ ω₂ : ℝ} {n : ℕ}
    (hω₁ : 0 < ω₁) (hω : ω₁ < ω₂)
    (hθ : delaySwitchTheta P₂ Q₂ τ ω₂ ≤ delaySwitchTheta P₁ Q₁ τ ω₁)
    (hpos : 0 < delaySwitchTheta P₂ Q₂ τ ω₂ ∨ 0 < n) :
    delaySwitchFun P₁ Q₁ τ ω₁ n < delaySwitchFun P₂ Q₂ τ ω₂ n := by
  simp only [delaySwitchFun_def, delayTargetTime_def]
  set θ₁ := delaySwitchTheta P₁ Q₁ τ ω₁
  set θ₂ := delaySwitchTheta P₂ Q₂ τ ω₂
  have hnum_pos : 0 < θ₂ + 2 * Real.pi * n := by
    rcases hpos with h2 | hn
    · exact add_pos_of_pos_of_nonneg h2 (by positivity)
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      exact add_pos_of_nonneg_of_pos (unitPhaseAngle_nonneg _) (by positivity)
  have hnum1_pos : 0 < θ₁ + 2 * Real.pi * n := hnum_pos.trans_le (by linarith)
  have h1 : (θ₂ + 2 * Real.pi * n) / ω₂ ≤ (θ₁ + 2 * Real.pi * n) / ω₂ :=
    div_le_div_of_nonneg_right (by linarith) (hω₁.trans hω).le
  have h2 : (θ₁ + 2 * Real.pi * n) / ω₂ < (θ₁ + 2 * Real.pi * n) / ω₁ :=
    div_lt_div_of_pos_left hnum1_pos hω₁ hω
  linarith

/-- Purely imaginary root iff via Beretta–Kuang switch zeros when `τ ≥ 0`, `ω > 0`, `Q₀ ≠ 0`, and
`‖P(τ, iω)‖ = ‖Q(τ, iω)‖`. -/
theorem delayCharQuasiPoly_ofReal_mul_I_eq_zero_iff_exists_delaySwitchFun
    {P Q : ℝ → ℂ → ℂ} {τ ω : ℝ} (hτ : 0 ≤ τ) (hω : 0 < ω)
    (hQ : Q τ ((ω : ℂ) * Complex.I) ≠ 0)
    (hmod : ‖P τ ((ω : ℂ) * Complex.I)‖ = ‖Q τ ((ω : ℂ) * Complex.I)‖) :
    delayCharQuasiPoly P Q τ ((ω : ℂ) * Complex.I) = 0 ↔
      ∃ n : ℕ, delaySwitchFun P Q τ ω n = 0 := by
  have hrat : ‖delaySwitchRatio P Q τ ω‖ = 1 :=
    (norm_delaySwitchRatio_eq_one_iff hQ).mpr hmod
  rw [delayCharQuasiPoly_ofReal_mul_I_eq_zero_iff hQ]
  constructor
  · intro hexp
    obtain ⟨n, hn⟩ := exists_nat_eq_of_exp_mul_I_eq hω hτ hrat hexp
    refine ⟨n, ?_⟩
    simp only [delaySwitchFun_def, delayTargetTime_def, delaySwitchTheta_def]
    exact sub_eq_zero.mpr hn
  · rintro ⟨n, hn⟩
    simp only [delaySwitchFun_def, delayTargetTime_def, delaySwitchTheta_def, sub_eq_zero] at hn
    have hmul : ((ω * τ : ℝ) : ℂ) * Complex.I =
        ((unitPhaseAngle (delaySwitchRatio P Q τ ω) : ℂ) +
          2 * (Real.pi : ℂ) * (n : ℂ)) * Complex.I := by
      have hreal : ω * τ = unitPhaseAngle (delaySwitchRatio P Q τ ω) + 2 * Real.pi * n := by
        calc ω * τ = ω * ((unitPhaseAngle (delaySwitchRatio P Q τ ω) + 2 * Real.pi * n) / ω) :=
              congrArg (ω * ·) hn
          _ = unitPhaseAngle (delaySwitchRatio P Q τ ω) + 2 * Real.pi * n := by
              field_simp [hω.ne']
      have hc := congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) hreal
      simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_ofNat] using hc
    have hper : (2 * (Real.pi : ℂ) * (n : ℂ)) * Complex.I =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [hmul, add_mul, Complex.exp_add, hper, Complex.exp_nat_mul_two_pi_mul_I, mul_one,
      exp_unitPhaseAngle_mul_I hrat]

private lemma isInvertible_toSpanSingleton_restrictScalars {c : ℂ} (hc : c ≠ 0) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).IsInvertible := by
  let e : ℂ ≃L[ℝ] ℂ :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc) : ℂ ≃L[ℂ] ℂ).restrictScalars ℝ
  have hto : (e : ℂ →L[ℝ] ℂ) =
      (ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ := by
    ext z
    simp [e, Units.smul_def, smul_eq_mul, mul_comm]
  rw [← hto]
  exact ContinuousLinearMap.isInvertible_equiv

private lemma hasStrictFDerivAt_delayCharQuasiPoly
    {P Q : ℝ → ℂ → ℂ} {τ₀ : ℝ} {z₀ P_τ P_z Q_τ Q_z : ℂ}
    (hP : HasStrictFDerivAt (fun p : ℝ × ℂ ↦ P p.1 p.2)
      (P_τ • (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (1 : ℂ) +
        ((ContinuousLinearMap.toSpanSingleton ℂ P_z).restrictScalars ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ ℂ)) (τ₀, z₀))
    (hQ : HasStrictFDerivAt (fun p : ℝ × ℂ ↦ Q p.1 p.2)
      (Q_τ • (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (1 : ℂ) +
        ((ContinuousLinearMap.toSpanSingleton ℂ Q_z).restrictScalars ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ ℂ)) (τ₀, z₀)) :
    HasStrictFDerivAt (fun p : ℝ × ℂ ↦ delayCharQuasiPoly P Q p.1 p.2)
      ((P_τ + (Q_τ - z₀ * Q τ₀ z₀) * Complex.exp (-z₀ * (τ₀ : ℂ))) •
          (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (1 : ℂ) +
        ((ContinuousLinearMap.toSpanSingleton ℂ (P_z + (Q_z - (τ₀ : ℂ) * Q τ₀ z₀) *
          Complex.exp (-z₀ * (τ₀ : ℂ)))).restrictScalars ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ ℂ)) (τ₀, z₀) := by
  have hofReal : HasStrictFDerivAt (fun p : ℝ × ℂ ↦ (p.1 : ℂ))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (1 : ℂ)) (τ₀, z₀) :=
    (Complex.ofRealCLM.hasStrictFDerivAt.comp (τ₀, z₀)
      (ContinuousLinearMap.fst ℝ ℝ ℂ).hasStrictFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨t, w⟩ ↦ by simp [Complex.ofRealCLM_apply])
  have hsnd : HasStrictFDerivAt (fun p : ℝ × ℂ ↦ p.2)
      (ContinuousLinearMap.snd ℝ ℝ ℂ) (τ₀, z₀) :=
    (ContinuousLinearMap.snd ℝ ℝ ℂ).hasStrictFDerivAt
  have harg : HasStrictFDerivAt (fun p : ℝ × ℂ ↦ -p.2 * (p.1 : ℂ))
      ((-z₀) • ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (1 : ℂ)) +
        ((ContinuousLinearMap.toSpanSingleton ℂ (-(τ₀ : ℂ))).restrictScalars ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ ℂ)) (τ₀, z₀) := by
    refine (hsnd.neg.mul hofReal).congr_fderiv (ContinuousLinearMap.ext fun ⟨t, w⟩ ↦ ?_)
    simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Pi.neg_apply, Complex.real_smul,
      smul_eq_mul]
    ring
  have hexp : HasStrictFDerivAt (fun p : ℝ × ℂ ↦ Complex.exp (-p.2 * (p.1 : ℂ)))
      (((ContinuousLinearMap.toSpanSingleton ℂ
          (Complex.exp (-z₀ * (τ₀ : ℂ)))).restrictScalars ℝ).comp
        ((-z₀) • ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (1 : ℂ)) +
          ((ContinuousLinearMap.toSpanSingleton ℂ (-(τ₀ : ℂ))).restrictScalars ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ ℂ))) (τ₀, z₀) :=
    ((Complex.hasStrictDerivAt_exp (-z₀ * (τ₀ : ℂ))).hasStrictFDerivAt.restrictScalars ℝ).comp
      (τ₀, z₀) harg
  have hprod : HasStrictFDerivAt (fun p : ℝ × ℂ ↦ Q p.1 p.2 * Complex.exp (-p.2 * (p.1 : ℂ)))
      (((Q_τ - z₀ * Q τ₀ z₀) * Complex.exp (-z₀ * (τ₀ : ℂ))) •
          (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (1 : ℂ) +
        ((ContinuousLinearMap.toSpanSingleton ℂ ((Q_z - (τ₀ : ℂ) * Q τ₀ z₀) *
          Complex.exp (-z₀ * (τ₀ : ℂ)))).restrictScalars ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ ℂ)) (τ₀, z₀) := by
    refine (hQ.mul hexp).congr_fderiv (ContinuousLinearMap.ext fun ⟨t, w⟩ ↦ ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul, smul_eq_mul, neg_mul]
    ring
  refine (hP.add hprod).congr_fderiv (ContinuousLinearMap.ext fun ⟨t, w⟩ ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply,
    Complex.real_smul, smul_eq_mul]
  ring

/-- Implicit Function Theorem root continuation for `ODE.delayCharQuasiPoly`: if `W(τ₀, z₀) = 0`,
`P` and `Q` are strictly `ℝ`-differentiable on `ℝ × ℂ` with complex-linear second partial
derivatives `(P_τ, P_z)` and `(Q_τ, Q_z)`, and `W_z ≠ 0`, then there exists a local root branch
`lamFun : ℝ → ℂ` with `lamFun τ₀ = z₀`, `W(τ, lamFun τ) = 0` near `τ₀`, and
`HasDerivAt lamFun (-W_τ / W_z) τ₀`. -/
theorem exists_hasDerivAt_delayCharQuasiPoly_root
    {P Q : ℝ → ℂ → ℂ} {τ₀ : ℝ} {z₀ P_τ P_z Q_τ Q_z : ℂ}
    (hroot : delayCharQuasiPoly P Q τ₀ z₀ = 0)
    (hP : HasStrictFDerivAt (fun p : ℝ × ℂ ↦ P p.1 p.2)
      (P_τ • (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (1 : ℂ) +
        ((ContinuousLinearMap.toSpanSingleton ℂ P_z).restrictScalars ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ ℂ)) (τ₀, z₀))
    (hQ : HasStrictFDerivAt (fun p : ℝ × ℂ ↦ Q p.1 p.2)
      (Q_τ • (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (1 : ℂ) +
        ((ContinuousLinearMap.toSpanSingleton ℂ Q_z).restrictScalars ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ ℂ)) (τ₀, z₀))
    (hWz : P_z + (Q_z - (τ₀ : ℂ) * Q τ₀ z₀) * Complex.exp (-z₀ * (τ₀ : ℂ)) ≠ 0) :
    ∃ lamFun : ℝ → ℂ, lamFun τ₀ = z₀ ∧
      (∀ᶠ τ in 𝓝 τ₀, delayCharQuasiPoly P Q τ (lamFun τ) = 0) ∧
      HasDerivAt lamFun
        (-(P_τ + (Q_τ - z₀ * Q τ₀ z₀) * Complex.exp (-z₀ * (τ₀ : ℂ))) /
          (P_z + (Q_z - (τ₀ : ℂ) * Q τ₀ z₀) * Complex.exp (-z₀ * (τ₀ : ℂ)))) τ₀ := by
  set W_τ := P_τ + (Q_τ - z₀ * Q τ₀ z₀) * Complex.exp (-z₀ * (τ₀ : ℂ))
  set W_z := P_z + (Q_z - (τ₀ : ℂ) * Q τ₀ z₀) * Complex.exp (-z₀ * (τ₀ : ℂ))
  have hW := hasStrictFDerivAt_delayCharQuasiPoly hP hQ
  set L := W_τ • (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (1 : ℂ) +
    ((ContinuousLinearMap.toSpanSingleton ℂ W_z).restrictScalars ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hLinr : L ∘L ContinuousLinearMap.inr ℝ ℝ ℂ =
      (ContinuousLinearMap.toSpanSingleton ℂ W_z).restrictScalars ℝ := by ext w; simp [L]
  have hinv : (L ∘L ContinuousLinearMap.inr ℝ ℝ ℂ).IsInvertible := by
    rw [hLinr]; exact isInvertible_toSpanSingleton_restrictScalars hWz
  refine ⟨hW.implicitFunctionOfProdDomain hinv, ?_, ?_, ?_⟩
  · have hself := (hW.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds
    exact hself.mp rfl
  · filter_upwards [hW.eventually_apply_implicitFunctionOfProdDomain hinv] with τ hτ
    have hroot' : P τ₀ z₀ + Q τ₀ z₀ * Complex.exp (-z₀ * (τ₀ : ℂ)) = 0 := hroot
    simpa only [delayCharQuasiPoly_apply, hroot'] using hτ
  · refine (hW.hasStrictFDerivAt_implicitFunctionOfProdDomain
        hinv).hasFDerivAt.hasDerivAt.congr_deriv ?_
    have hmul_inv : W_z * (L ∘L ContinuousLinearMap.inr ℝ ℝ ℂ).inverse W_τ = W_τ := by
      have h0 := hinv.self_apply_inverse W_τ
      nth_rw 1 [hLinr] at h0
      rwa [ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] at h0
    have hinv_eq : (L ∘L ContinuousLinearMap.inr ℝ ℝ ℂ).inverse W_τ = W_τ / W_z :=
      eq_div_of_mul_eq hWz (by linear_combination hmul_inv)
    have hinl : (L ∘L ContinuousLinearMap.inl ℝ ℝ ℂ) (1 : ℝ) = W_τ := by simp [L]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, hinl, hinv_eq, neg_div]

/-- Exact **Beretta–Kuang crossing identity**: at a purely imaginary root `z₀ = i * ω₀` (`Q₀ ≠ 0`)
with `W_τ, W_z` evaluated via `e^{-i ω₀ τ₀} = -P₀ / Q₀`, differentiating `R = P / Q = -e^{-i θ}`
and `ω (τ - S_n) = θ + 2π n` yields
`-(W_τ * star W_z).re = (ω₀ / 2) * F_ω * S'` (where `F_ω = -2 |P₀|² Im(P_z / P₀ - Q_z / Q₀)`),
which equals `Complex.normSq W_z * (-W_τ / W_z).re` whenever `W_z ≠ 0`. -/
theorem normSq_mul_re_neg_div_eq_berettaKuang
    {P₀ Q₀ P_τ P_z Q_τ Q_z : ℂ} {τ₀ ω₀ ω' θ' S' F_ω : ℝ} (hQ₀ : Q₀ ≠ 0)
    (hexp : Complex.exp (-((ω₀ : ℂ) * Complex.I) * (τ₀ : ℂ)) = -(P₀ / Q₀))
    (hR : (P_τ + ((ω' : ℂ) * Complex.I) * P_z) / P₀ -
        (Q_τ + ((ω' : ℂ) * Complex.I) * Q_z) / Q₀ = -((θ' : ℂ) * Complex.I))
    (hS : ω' * τ₀ + ω₀ * (1 - S') = θ')
    (hF : F_ω = -2 * Complex.normSq P₀ * (P_z / P₀ - Q_z / Q₀).im) :
    -((P_τ + (Q_τ - ((ω₀ : ℂ) * Complex.I) * Q₀) * Complex.exp (-((ω₀ : ℂ) * Complex.I) *
          (τ₀ : ℂ))) *
        star (P_z + (Q_z - (τ₀ : ℂ) * Q₀) * Complex.exp (-((ω₀ : ℂ) * Complex.I) *
          (τ₀ : ℂ)))).re = (ω₀ / 2) * F_ω * S' := by
  have hP₀ : P₀ ≠ 0 := by
    intro h0; rw [h0, zero_div, neg_zero] at hexp; exact Complex.exp_ne_zero _ hexp
  set W_τ := P_τ + (Q_τ - ((ω₀ : ℂ) * Complex.I) * Q₀) *
    Complex.exp (-((ω₀ : ℂ) * Complex.I) * (τ₀ : ℂ))
  set W_z := P_z + (Q_z - (τ₀ : ℂ) * Q₀) *
    Complex.exp (-((ω₀ : ℂ) * Complex.I) * (τ₀ : ℂ))
  have hWτ_div : W_τ / P₀ = P_τ / P₀ - Q_τ / Q₀ + (ω₀ : ℂ) * Complex.I := by
    dsimp [W_τ]; rw [hexp]; field_simp [hP₀, hQ₀]; ring
  have hWz_div : W_z / P₀ = (P_z / P₀ - Q_z / Q₀) + (τ₀ : ℂ) := by
    dsimp [W_z]; rw [hexp]; field_simp [hP₀, hQ₀]; ring
  set Z := P_z / P₀ - Q_z / Q₀
  have hPQ_τ : P_τ / P₀ - Q_τ / Q₀ = -((θ' : ℂ) * Complex.I) - ((ω' : ℂ) * Complex.I) * Z := by
    linear_combination hR
  have hWτ_Z : W_τ / P₀ = ((ω₀ : ℂ) - (θ' : ℂ)) * Complex.I - ((ω' : ℂ) * Complex.I) * Z := by
    rw [hWτ_div, hPQ_τ]; ring
  have hprod : W_τ * star W_z = (Complex.normSq P₀ : ℂ) * ((W_τ / P₀) * star (W_z / P₀)) := by
    have hnormSq : (Complex.normSq P₀ : ℂ) = P₀ * star P₀ := by
      rw [Complex.normSq_eq_norm_sq, Complex.ofReal_pow, ← Complex.mul_conj' P₀, starRingEnd_apply]
    rw [hnormSq, star_div₀]
    field_simp [hP₀, star_ne_zero.mpr hP₀]
  have hre : (W_τ * star W_z).re = Complex.normSq P₀ * ((W_τ / P₀) * star (W_z / P₀)).re := by
    rw [hprod, Complex.re_ofReal_mul]
  have hre_sub : ((W_τ / P₀) * star (W_z / P₀)).re = ω₀ * Z.im * S' := by
    rw [hWτ_Z, hWz_div]
    have hstar : star (Z + (τ₀ : ℂ)) = ⟨Z.re + τ₀, -Z.im⟩ := Complex.ext (by simp) (by simp)
    have hleft : ((ω₀ : ℂ) - (θ' : ℂ)) * Complex.I - ((ω' : ℂ) * Complex.I) * Z =
        ⟨ω' * Z.im, ω₀ - θ' - ω' * Z.re⟩ := Complex.ext (by simp) (by simp)
    rw [hleft, hstar, Complex.mul_re]
    dsimp only; linear_combination Z.im * hS
  rw [hre, hre_sub, hF]; ring

/-- **Beretta–Kuang Crossing-Sign Theorem**: under the smoothness and branch assumptions of
`ODE.exists_hasDerivAt_delayCharQuasiPoly_root` and `ODE.normSq_mul_re_neg_div_eq_berettaKuang`,
if `ω₀ > 0`, `F_ω ≠ 0`, and `S' ≠ 0`, then:
1. the imaginary eigenvalue `i ω₀` is simple (`W_z ≠ 0`),
2. there is a unique smooth root branch `lamFun : ℝ → ℂ` near `τ₀` with `lamFun τ₀ = i ω₀`,
3. `(lamFun' τ₀).re` has the exact sign of `F_ω * S'` (crossing strictly left-to-right if
   `0 < F_ω * S'` and strictly right-to-left if `F_ω * S' < 0`). -/
theorem exists_root_branch_crossing_of_berettaKuang
    {P Q : ℝ → ℂ → ℂ} {τ₀ ω₀ ω' θ' S' F_ω : ℝ} {P_τ P_z Q_τ Q_z : ℂ}
    (hω₀ : 0 < ω₀) (hQ₀ : Q τ₀ ((ω₀ : ℂ) * Complex.I) ≠ 0)
    (hroot : delayCharQuasiPoly P Q τ₀ ((ω₀ : ℂ) * Complex.I) = 0)
    (hP : HasStrictFDerivAt (fun p : ℝ × ℂ ↦ P p.1 p.2)
      (P_τ • (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (1 : ℂ) +
        ((ContinuousLinearMap.toSpanSingleton ℂ P_z).restrictScalars ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ ℂ)) (τ₀, (ω₀ : ℂ) * Complex.I))
    (hQ : HasStrictFDerivAt (fun p : ℝ × ℂ ↦ Q p.1 p.2)
      (Q_τ • (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (1 : ℂ) +
        ((ContinuousLinearMap.toSpanSingleton ℂ Q_z).restrictScalars ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ ℂ)) (τ₀, (ω₀ : ℂ) * Complex.I))
    (hR : (P_τ + ((ω' : ℂ) * Complex.I) * P_z) / P τ₀ ((ω₀ : ℂ) * Complex.I) -
        (Q_τ + ((ω' : ℂ) * Complex.I) * Q_z) / Q τ₀ ((ω₀ : ℂ) * Complex.I) =
      -((θ' : ℂ) * Complex.I))
    (hS : ω' * τ₀ + ω₀ * (1 - S') = θ')
    (hF : F_ω = -2 * Complex.normSq (P τ₀ ((ω₀ : ℂ) * Complex.I)) *
      (P_z / P τ₀ ((ω₀ : ℂ) * Complex.I) - Q_z / Q τ₀ ((ω₀ : ℂ) * Complex.I)).im)
    (hF0 : F_ω ≠ 0) (hS0 : S' ≠ 0) :
    ∃ lamFun : ℝ → ℂ, ∃ lam' : ℂ, lamFun τ₀ = (ω₀ : ℂ) * Complex.I ∧
      (∀ᶠ τ in 𝓝 τ₀, delayCharQuasiPoly P Q τ (lamFun τ) = 0) ∧ HasDerivAt lamFun lam' τ₀ ∧
      (0 < F_ω * S' → 0 < lam'.re) ∧ (F_ω * S' < 0 → lam'.re < 0) := by
  set P₀ := P τ₀ ((ω₀ : ℂ) * Complex.I)
  set Q₀ := Q τ₀ ((ω₀ : ℂ) * Complex.I)
  set exp₀ := Complex.exp (-((ω₀ : ℂ) * Complex.I) * (τ₀ : ℂ))
  have hexp : exp₀ = -(P₀ / Q₀) := by
    have h0 := hroot; rw [delayCharQuasiPoly_apply] at h0; rw [← neg_div]
    exact (eq_div_iff hQ₀).mpr (by linear_combination h0)
  have hbk := normSq_mul_re_neg_div_eq_berettaKuang hQ₀ hexp hR hS hF
  set W_τ := P_τ + (Q_τ - ((ω₀ : ℂ) * Complex.I) * Q₀) * exp₀
  set W_z := P_z + (Q_z - (τ₀ : ℂ) * Q₀) * exp₀
  have hWz : W_z ≠ 0 := fun hw0 ↦
    mul_ne_zero (mul_ne_zero (by positivity) hF0) hS0 (by
      simpa [hw0] using hbk.symm)
  obtain ⟨lamFun, hval, hev, hderiv⟩ := exists_hasDerivAt_delayCharQuasiPoly_root hroot hP hQ hWz
  have hnW : 0 < Complex.normSq W_z := Complex.normSq_pos.mpr hWz
  have hrel : Complex.normSq W_z * (-W_τ / W_z).re = -(W_τ * star W_z).re := by
    have hmc : W_z * star W_z = (Complex.normSq W_z : ℂ) := by
      rw [← starRingEnd_apply, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
    have hdiv : -W_τ / W_z = -(W_τ * star W_z) / (Complex.normSq W_z : ℂ) := by
      calc -W_τ / W_z = (-W_τ * star W_z) / (W_z * star W_z) :=
            (mul_div_mul_right (-W_τ) W_z (star_ne_zero.mpr hWz)).symm
        _ = -(W_τ * star W_z) / (Complex.normSq W_z : ℂ) := by rw [neg_mul, hmc]
    rw [hdiv, Complex.div_ofReal_re, Complex.neg_re, mul_div_cancel₀ _ hnW.ne']
  refine ⟨lamFun, -W_τ / W_z, hval, hev, hderiv, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · have hrhs : 0 < Complex.normSq W_z * (-W_τ / W_z).re := by
      linarith [hrel, hbk, mul_pos (half_pos hω₀) hpos]
    by_contra h; push Not at h
    linarith [mul_nonpos_of_nonneg_of_nonpos hnW.le h]
  · have hrhs : Complex.normSq W_z * (-W_τ / W_z).re < 0 := by
      linarith [hrel, hbk, mul_neg_of_pos_of_neg (half_pos hω₀) hneg]
    by_contra h; push Not at h
    linarith [mul_nonneg hnW.le h]

/-- **Hurwitz quadratic right-half-plane coercivity**: for `0 < p` and `0 < q`, there exists a
strictly positive constant `c > 0` such that `c * (‖z‖ ^ 2 + 1) ≤ ‖z ^ 2 + (p : ℂ) * z + (q : ℂ)‖`
for every `z : ℂ` with `0 ≤ z.re`. -/
theorem exists_c_mul_sq_add_one_le_norm_quadratic {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∃ c > 0, ∀ z : ℂ, 0 ≤ z.re →
      c * (‖z‖ ^ 2 + 1) ≤ ‖z ^ 2 + (p : ℂ) * z + (q : ℂ)‖ := by
  let S : ℝ := p + 2 * q + 3
  let c2 : ℝ :=
    min (1 / (18 * S ^ 2)) (min (min 1 q ^ 2 / (4 * S ^ 2)) (p ^ 2 * q / (4 * S ^ 2)))
  have hS_ge3 : 3 ≤ S := by dsimp [S]; linarith
  have hS : 0 < S := by linarith
  have hc2_pos : 0 < c2 := by
    dsimp [c2]
    refine lt_min (by positivity) (lt_min ?_ (by positivity))
    have hm : 0 < min 1 q := lt_min one_pos hq
    exact div_pos (sq_pos_of_pos hm) (by positivity)
  refine ⟨Real.sqrt c2, Real.sqrt_pos.mpr hc2_pos, fun z hz ↦ ?_⟩
  set x := z.re
  set y := z.im
  set P := z ^ 2 + (p : ℂ) * z + (q : ℂ)
  have hPre : P.re = x ^ 2 - y ^ 2 + p * x + q := by
    simp [P, x, y, sq, Complex.add_re, Complex.mul_re]
  have hPim : P.im = y * (2 * x + p) := by simp [P, x, y, sq, Complex.add_im, Complex.mul_im]; ring
  have hnorm_sq : ‖z‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
  have hPnorm_sq : ‖P‖ ^ 2 = P.re ^ 2 + P.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
  suffices hsq : c2 * (x ^ 2 + y ^ 2 + 1) ^ 2 ≤ P.re ^ 2 + P.im ^ 2 by
    have hr : (Real.sqrt c2 * (‖z‖ ^ 2 + 1)) ^ 2 ≤ ‖P‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc2_pos.le, hnorm_sq, hPnorm_sq]; exact hsq
    exact (sq_le_sq₀ (by positivity) (norm_nonneg P)).mp hr
  set R := x ^ 2 + p * x + q
  have hpx : 0 ≤ p * x := mul_nonneg hp.le hz
  have hS_sq : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ (by linarith)
  have hS_bound : 3 * x ^ 2 + 2 * p * x + 2 * q + 1 ≤ S * (x ^ 2 + 1) := by
    have hnn : 0 ≤ p * (x - 1) ^ 2 + 2 * q * x ^ 2 + 2 := by positivity
    have hdiff : S * (x ^ 2 + 1) - (3 * x ^ 2 + 2 * p * x + 2 * q + 1) =
        p * (x - 1) ^ 2 + 2 * q * x ^ 2 + 2 := by dsimp [S]; ring
    linarith
  rcases le_or_gt (y ^ 2) (R / 2) with h1 | h1
  · have hsum_le : x ^ 2 + y ^ 2 + 1 ≤ S * (x ^ 2 + 1) := by
      have hy_bd : x ^ 2 + y ^ 2 + 1 ≤ 3 * x ^ 2 + 2 * p * x + 2 * q + 1 := by
        dsimp [R] at h1; linarith [sq_nonneg x]
      exact hy_bd.trans hS_bound
    have hmq_le : (x ^ 2 + 1) * min 1 q ≤ R := by
      have hm1 : x ^ 2 * min 1 q ≤ x ^ 2 := mul_le_of_le_one_right (sq_nonneg x) (min_le_left _ _)
      have hm2 : min 1 q ≤ q := min_le_right _ _
      dsimp [R]; linarith
    have hre_lin : (1 / 2 : ℝ) * min 1 q * (x ^ 2 + 1) ≤ P.re := by dsimp [R] at h1; linarith [hPre]
    have hre_sq : (1 / 4 : ℝ) * min 1 q ^ 2 * (x ^ 2 + 1) ^ 2 ≤ P.re ^ 2 := by
      calc (1 / 4 : ℝ) * min 1 q ^ 2 * (x ^ 2 + 1) ^ 2
          = ((1 / 2 : ℝ) * min 1 q * (x ^ 2 + 1)) ^ 2 := by ring
        _ ≤ P.re ^ 2 := pow_le_pow_left₀ (by positivity) hre_lin 2
    have hc_le : c2 * S ^ 2 ≤ (1 / 4 : ℝ) * min 1 q ^ 2 := by
      have h2' : c2 * (4 * S ^ 2) ≤ min 1 q ^ 2 :=
        (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have hsq_sum : (x ^ 2 + y ^ 2 + 1) ^ 2 ≤ S ^ 2 * (x ^ 2 + 1) ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hsum_le 2
    calc c2 * (x ^ 2 + y ^ 2 + 1) ^ 2
        ≤ (c2 * S ^ 2) * (x ^ 2 + 1) ^ 2 := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq_sum hc2_pos.le
      _ ≤ ((1 / 4 : ℝ) * min 1 q ^ 2) * (x ^ 2 + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)
      _ ≤ P.re ^ 2 + P.im ^ 2 := by linarith [sq_nonneg P.im]
  · rcases le_or_gt (2 * R) (y ^ 2) with h2 | h2
    · have hx2 : x ^ 2 ≤ y ^ 2 / 2 := by dsimp [R] at h2; linarith [hq.le]
      have hq2 : 2 * q ≤ y ^ 2 := by dsimp [R] at h2; linarith [sq_nonneg x]
      have hsq_bd : (x ^ 2 + y ^ 2 + 1) ^ 2 ≤ (9 / 2 : ℝ) * y ^ 4 + 2 := by
        have h1sq := pow_le_pow_left₀ (by positivity)
          (by linarith : x ^ 2 + y ^ 2 + 1 ≤ (3 / 2 : ℝ) * y ^ 2 + 1) 2
        linarith [sq_nonneg ((3 / 2 : ℝ) * y ^ 2 - 1)]
      have hPre_sq : (1 / 4 : ℝ) * y ^ 4 ≤ P.re ^ 2 := by
        have hneg : y ^ 2 / 2 ≤ -P.re := by dsimp [R] at h2; linarith [hPre]
        calc (1 / 4 : ℝ) * y ^ 4 = (y ^ 2 / 2) ^ 2 := by ring
          _ ≤ (-P.re) ^ 2 := pow_le_pow_left₀ (by positivity) hneg 2
          _ = P.re ^ 2 := neg_sq P.re
      have hPim_sq : 2 * p ^ 2 * q ≤ P.im ^ 2 := by
        have hp2 : p ^ 2 ≤ (2 * x + p) ^ 2 := pow_le_pow_left₀ hp.le (by linarith) 2
        rw [hPim, mul_pow]
        calc 2 * p ^ 2 * q = (2 * q) * p ^ 2 := by ring
          _ ≤ y ^ 2 * (2 * x + p) ^ 2 := mul_le_mul hq2 hp2 (by positivity) (sq_nonneg y)
      have hc_18 : c2 ≤ 1 / 18 :=
        (min_le_left _ _).trans
          (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
      have hc_pq : c2 ≤ p ^ 2 * q :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans
          (div_le_self (by positivity) (by linarith))
      calc c2 * (x ^ 2 + y ^ 2 + 1) ^ 2
          ≤ (c2 * (9 / 2 : ℝ)) * y ^ 4 + 2 * c2 := by
            linarith [mul_le_mul_of_nonneg_left hsq_bd hc2_pos.le]
        _ ≤ ((1 / 18 : ℝ) * (9 / 2 : ℝ)) * y ^ 4 + 2 * (p ^ 2 * q) :=
          add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_18 (by norm_num))
            (by positivity)) (mul_le_mul_of_nonneg_left hc_pq zero_le_two)
        _ ≤ P.re ^ 2 + P.im ^ 2 := by linarith
    · have hsum_le : x ^ 2 + y ^ 2 + 1 ≤ S * (x ^ 2 + 1) := by
        have hy_bd : x ^ 2 + y ^ 2 + 1 ≤ 3 * x ^ 2 + 2 * p * x + 2 * q + 1 := by
          dsimp [R] at h2; linarith
        exact hy_bd.trans hS_bound
      have hsq_sum : (x ^ 2 + y ^ 2 + 1) ^ 2 ≤ S ^ 2 * (2 * x ^ 4 + 2) := by
        have h1sq := pow_le_pow_left₀ (by positivity) hsum_le 2
        have hx4 : (x ^ 2 + 1) ^ 2 ≤ 2 * x ^ 4 + 2 := by linarith [sq_nonneg (x ^ 2 - 1)]
        have hS2 := mul_le_mul_of_nonneg_left hx4 (sq_nonneg S)
        rw [mul_pow] at h1sq; exact h1sq.trans hS2
      have hPim_sq : 2 * x ^ 4 + p ^ 2 * q / 2 ≤ P.im ^ 2 := by
        rw [hPim, mul_pow]
        have h1' : (R / 2) * (4 * x ^ 2 + p ^ 2) ≤ y ^ 2 * (2 * x + p) ^ 2 :=
          mul_le_mul h1.le (by linarith) (by positivity) (sq_nonneg y)
        have h2' : 2 * x ^ 4 + p ^ 2 * q / 2 ≤ (R / 2) * (4 * x ^ 2 + p ^ 2) := by
          have hnn : 0 ≤ p * x * (4 * x ^ 2 + p ^ 2) / 2 + p ^ 2 * x ^ 2 / 2 + 2 * q * x ^ 2 := by
            positivity
          have hid : (R / 2) * (4 * x ^ 2 + p ^ 2) - (2 * x ^ 4 + p ^ 2 * q / 2) =
              p * x * (4 * x ^ 2 + p ^ 2) / 2 + p ^ 2 * x ^ 2 / 2 + 2 * q * x ^ 2 := by
            dsimp [R]; ring
          linarith
        exact h2'.trans h1'
      have hc_1 : c2 * S ^ 2 ≤ 1 := by
        have h2' : c2 * (18 * S ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
        have : 0 ≤ c2 := hc2_pos.le; linarith
      have hc_2 : c2 * S ^ 2 ≤ p ^ 2 * q / 4 := by
        have h2' : c2 * (4 * S ^ 2) ≤ p ^ 2 * q :=
          (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
        linarith
      calc c2 * (x ^ 2 + y ^ 2 + 1) ^ 2
          ≤ (c2 * S ^ 2) * (2 * x ^ 4) + 2 * (c2 * S ^ 2) := by
            linarith [mul_le_mul_of_nonneg_left hsq_sum hc2_pos.le]
        _ ≤ 1 * (2 * x ^ 4) + 2 * (p ^ 2 * q / 4) :=
          add_le_add (mul_le_mul_of_nonneg_right hc_1 (by positivity))
            (mul_le_mul_of_nonneg_left hc_2 zero_le_two)
        _ ≤ P.re ^ 2 + P.im ^ 2 := by linarith [sq_nonneg P.re]

/-- **Right-half-plane root-freeness under Hurwitz quadratic dominance**: for `0 < p` and
`0 < q`, there exists `δ > 0` such that any function `G : ℂ → ℂ` within `δ * (‖z‖ ^ 2 + 1)`
of `z ^ 2 + (p : ℂ) * z + (q : ℂ)` on `{z | 0 ≤ z.re}` has no zeros in `{z | 0 ≤ z.re}`. -/
theorem forall_re_nonneg_ne_zero_of_quadratic_dom {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∃ δ > 0, ∀ G : ℂ → ℂ,
      (∀ z : ℂ, 0 ≤ z.re → ‖G z - (z ^ 2 + (p : ℂ) * z + (q : ℂ))‖ ≤ δ * (‖z‖ ^ 2 + 1)) →
      ∀ z : ℂ, 0 ≤ z.re → G z ≠ 0 := by
  obtain ⟨c, hc, hcoerc⟩ := exists_c_mul_sq_add_one_le_norm_quadratic hp hq
  refine ⟨c / 2, half_pos hc, fun G hG z hz hGz0 ↦ ?_⟩
  have h1 := hcoerc z hz
  have h2 := hG z hz
  rw [hGz0, zero_sub, norm_neg] at h2
  have hpos : 0 < c * (‖z‖ ^ 2 + 1) := by positivity
  linarith

/-- **Asymptotic right-half-plane root-freeness**: if a delay-dependent family `G : ℝ → ℂ → ℂ`
converges uniformly to `z ^ 2 + (p : ℂ) * z + (q : ℂ)` (`p > 0`, `q > 0`) relative to
`‖z‖ ^ 2 + 1` on `{z | 0 ≤ z.re}` as `τ → ∞`, then for all sufficiently large `τ`, `G τ` has
no zeros in the closed right half-plane `{z | 0 ≤ z.re}`. -/
theorem eventually_forall_re_nonneg_ne_zero_of_quadratic_tendsto {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {G : ℝ → ℂ → ℂ} {E : ℝ → ℝ} (hE : Tendsto E atTop (𝓝 0))
    (hdom : ∀ᶠ τ in atTop, ∀ z : ℂ, 0 ≤ z.re →
      ‖G τ z - (z ^ 2 + (p : ℂ) * z + (q : ℂ))‖ ≤ E τ * (‖z‖ ^ 2 + 1)) :
    ∀ᶠ τ in atTop, ∀ z : ℂ, 0 ≤ z.re → G τ z ≠ 0 := by
  obtain ⟨δ, hδ, hzero⟩ := forall_re_nonneg_ne_zero_of_quadratic_dom hp hq
  filter_upwards [hdom, hE.eventually (Iio_mem_nhds hδ)] with τ hτ hEτ
  exact hzero (G τ) fun z hz ↦ (hτ z hz).trans (mul_le_mul_of_nonneg_right hEτ.le (by positivity))

end BerettaKuang

/-! ### 4. Positive, Negative, and Half-Plane Dominance Witnesses -/

section Witnesses

/-- Concrete delay characteristic quasipolynomial `P(τ, z) = z ^ 2 + 2`, `Q(τ, z) = z` admitting
two distinct positive simple frequencies `ω⁻ = 1 < ω⁺ = 2` (`F(ω) = ω² (ω⁴ - 5 ω² + 4)`), explicit
switch points `τ = π / 4` (with `W(π/4, 2i) = 0`) and `τ = 3π / 2` (with `W(3π/2, i) = 0`), and a
right-to-left Beretta–Kuang crossing branch at `(τ₀, ω₀) = (3π / 2, 1)`. -/
theorem exists_delayCharQuasiPoly_twoPos_witness :
    ∃ P Q : ℝ → ℂ → ℂ,
      biquadHasTwoPos (-5) 4 ∧ biquadFreqNeg (-5) 4 = 1 ∧ biquadFreqPos (-5) 4 = 2 ∧
      delayCharQuasiPoly P Q (Real.pi / 4) ((2 : ℂ) * Complex.I) = 0 ∧
      delayCharQuasiPoly P Q (3 * Real.pi / 2) Complex.I = 0 ∧
      ∃ lamFun : ℝ → ℂ, ∃ lam' : ℂ,
        lamFun (3 * Real.pi / 2) = Complex.I ∧
        (∀ᶠ τ in 𝓝 (3 * Real.pi / 2), delayCharQuasiPoly P Q τ (lamFun τ) = 0) ∧
        HasDerivAt lamFun lam' (3 * Real.pi / 2) ∧ lam'.re < 0 := by
  let P : ℝ → ℂ → ℂ := fun _ z ↦ z ^ 2 + 2
  let Q : ℝ → ℂ → ℂ := fun _ z ↦ z
  refine ⟨P, Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [biquadHasTwoPos_iff, biquadraticDisc_apply]; norm_num
  · rw [biquadFreqNeg_apply, show (-(-5 : ℝ) - Real.sqrt ((-5 : ℝ) ^ 2 - 4 * 4)) / 2 = 1 ^ 2 by
      rw [show (-5 : ℝ) ^ 2 - 4 * 4 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num,
      Real.sqrt_sq zero_le_one]
  · rw [biquadFreqPos_apply, show (-(-5 : ℝ) + Real.sqrt ((-5 : ℝ) ^ 2 - 4 * 4)) / 2 = 2 ^ 2 by
      rw [show (-5 : ℝ) ^ 2 - 4 * 4 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num,
      Real.sqrt_sq zero_le_two]
  · simp only [delayCharQuasiPoly_apply, P, Q]
    have hexp : Complex.exp (-((2 : ℂ) * Complex.I) * ((Real.pi / 4 : ℝ) : ℂ)) = -Complex.I := by
      rw [show -((2 : ℂ) * Complex.I) * ((Real.pi / 4 : ℝ) : ℂ) = -((Real.pi / 2 : ℂ) * Complex.I)
        by push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    rw [hexp]; linear_combination 2 * Complex.I_sq
  · simp only [delayCharQuasiPoly_apply, P, Q]
    have hexp : Complex.exp (-Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [show -Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ) =
        ((Real.pi / 2 : ℂ) * Complex.I) - (2 * Real.pi : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, Complex.exp_pi_div_two_mul_I]
    rw [hexp, Complex.I_sq]; norm_num
  · set τ₀ : ℝ := 3 * Real.pi / 2
    have hP_fderiv : HasStrictFDerivAt (fun p : ℝ × ℂ ↦ P p.1 p.2)
        ((0 : ℂ) • (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (1 : ℂ) +
          ((ContinuousLinearMap.toSpanSingleton ℂ (2 * Complex.I)).restrictScalars ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ ℂ)) (τ₀, ((1 : ℝ) : ℂ) * Complex.I) := by
      have hz2 := ((hasStrictDerivAt_pow 2 (((1 : ℝ) : ℂ) * Complex.I)).add_const (2 : ℂ))
      refine ((hz2.hasStrictFDerivAt.restrictScalars ℝ).comp (τ₀, ((1 : ℝ) : ℂ) * Complex.I)
        (ContinuousLinearMap.snd ℝ ℝ ℂ).hasStrictFDerivAt).congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨t, w⟩
      simp [smul_eq_mul]
    have hQ_fderiv : HasStrictFDerivAt (fun p : ℝ × ℂ ↦ Q p.1 p.2)
        ((0 : ℂ) • (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (1 : ℂ) +
          ((ContinuousLinearMap.toSpanSingleton ℂ (1 : ℂ)).restrictScalars ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ ℂ)) (τ₀, ((1 : ℝ) : ℂ) * Complex.I) := by
      refine (ContinuousLinearMap.snd ℝ ℝ ℂ).hasStrictFDerivAt.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨t, w⟩
      simp
    have hroot0 : delayCharQuasiPoly P Q τ₀ (((1 : ℝ) : ℂ) * Complex.I) = 0 := by
      simp only [delayCharQuasiPoly_apply, P, Q, Complex.ofReal_one, one_mul]
      have hexp : Complex.exp (-Complex.I * (τ₀ : ℂ)) = Complex.I := by
        rw [show -Complex.I * (τ₀ : ℂ) = ((Real.pi / 2 : ℂ) * Complex.I) -
          (2 * Real.pi : ℂ) * Complex.I by dsimp [τ₀]; push_cast; ring,
          Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, Complex.exp_pi_div_two_mul_I]
      rw [hexp, Complex.I_sq]; norm_num
    have hR : ((0 : ℂ) + ((0 : ℝ) * Complex.I) * (2 * Complex.I)) /
          P τ₀ (((1 : ℝ) : ℂ) * Complex.I) -
        ((0 : ℂ) + ((0 : ℝ) * Complex.I) * (1 : ℂ)) /
          Q τ₀ (((1 : ℝ) : ℂ) * Complex.I) = -((0 : ℝ) * Complex.I) := by simp
    obtain ⟨lamFun, lam', hval, hev, hderiv, _, hneg⟩ :=
      exists_root_branch_crossing_of_berettaKuang (P := P) (Q := Q) (τ₀ := τ₀) (ω₀ := 1)
        (ω' := 0) (θ' := 0) (S' := 1) (F_ω := -6) zero_lt_one (by simp [Q]) hroot0 hP_fderiv
        hQ_fderiv hR (by ring) (by simp [P, Q, Complex.normSq_apply]; norm_num)
        (by norm_num) (by norm_num)
    exact ⟨lamFun, lam', by simpa using hval, hev, hderiv, hneg (by norm_num)⟩

/-- Negative witness: `P(τ, z) = z ^ 2 + 2 z + 2`, `Q(τ, z) = 1` admits no positive purely
imaginary roots for any delay `τ : ℝ` (`|P(iω)|^2 - |Q(iω)|^2 = ω⁴ + 3 > 0`). -/
theorem exists_delayCharQuasiPoly_noPos_witness :
    ∃ P Q : ℝ → ℂ → ℂ, ∀ τ ω : ℝ, 0 < ω →
      delayCharQuasiPoly P Q τ ((ω : ℂ) * Complex.I) ≠ 0 := by
  let P : ℝ → ℂ → ℂ := fun _ z ↦ z ^ 2 + 2 * z + 2
  let Q : ℝ → ℂ → ℂ := fun _ _ ↦ 1
  refine ⟨P, Q, fun τ ω hω hzero ↦ ?_⟩
  rw [delayCharQuasiPoly_apply] at hzero
  have hnorm : ‖P τ ((ω : ℂ) * Complex.I)‖ =
      ‖-(Q τ ((ω : ℂ) * Complex.I) * Complex.exp (-((ω : ℂ) * Complex.I) * (τ : ℂ)))‖ := by
    rw [eq_neg_of_add_eq_zero_left hzero]
  have hQ1 : ‖-(Q τ ((ω : ℂ) * Complex.I) *
      Complex.exp (-((ω : ℂ) * Complex.I) * (τ : ℂ)))‖ = 1 := by
    have hce : -((ω : ℂ) * Complex.I) * (τ : ℂ) = (((-(ω * τ) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [norm_neg, norm_mul, show Q τ ((ω : ℂ) * Complex.I) = 1 from rfl, norm_one, one_mul, hce,
      Complex.norm_exp_ofReal_mul_I]
  have hnsq : Complex.normSq (P τ ((ω : ℂ) * Complex.I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hnorm, hQ1, one_pow]
  have hcalc : Complex.normSq (P τ ((ω : ℂ) * Complex.I)) = ω ^ 4 + 4 := by
    dsimp [P]
    have hre : (((ω : ℂ) * Complex.I) ^ 2 + 2 * ((ω : ℂ) * Complex.I) + 2).re = 2 - ω ^ 2 := by
      simp [sq, Complex.add_re, Complex.mul_re]; ring
    have him : (((ω : ℂ) * Complex.I) ^ 2 + 2 * ((ω : ℂ) * Complex.I) + 2).im = 2 * ω := by
      simp [sq, Complex.add_im, Complex.mul_im]
    rw [Complex.normSq_apply, hre, him]; ring
  linarith [pow_pos hω 4]

/-- Asymptotic half-plane dominance witness: the exponentially damped perturbation
`G(τ, z) = z ^ 2 + 2 * z + 2 + exp (-τ) * (z + 1) * exp (-z * τ)` has no zeros in
`{z | 0 ≤ z.re}` for all sufficiently large `τ`. -/
theorem exists_delay_asymptotic_halfPlane_witness :
    ∃ G : ℝ → ℂ → ℂ, ∀ᶠ τ in atTop, ∀ z : ℂ, 0 ≤ z.re → G τ z ≠ 0 := by
  let G : ℝ → ℂ → ℂ := fun τ z ↦
    z ^ 2 + 2 * z + 2 + (Real.exp (-τ) : ℂ) * (z + 1) * Complex.exp (-z * (τ : ℂ))
  refine ⟨G, eventually_forall_re_nonneg_ne_zero_of_quadratic_tendsto (p := 2) (q := 2)
    zero_lt_two zero_lt_two (E := fun τ ↦ 2 * Real.exp (-τ)) ?_ ?_⟩
  · simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ z hz
    have hsub : G τ z - (z ^ 2 + ((2 : ℝ) : ℂ) * z + ((2 : ℝ) : ℂ)) =
        (Real.exp (-τ) : ℂ) * (z + 1) * Complex.exp (-z * (τ : ℂ)) := by
      dsimp [G]; push_cast; ring
    rw [hsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp_le : ‖Complex.exp (-z * (τ : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, show (-z * (τ : ℂ)).re = -z.re * τ by simp [Complex.mul_re]]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hτ)
    have hz1 : ‖z + 1‖ ≤ 2 * (‖z‖ ^ 2 + 1) := by
      have htri : ‖z + 1‖ ≤ ‖z‖ + 1 := by simpa using norm_add_le z 1
      nlinarith [sq_nonneg (‖z‖ - 1 / 2)]
    calc Real.exp (-τ) * ‖z + 1‖ * ‖Complex.exp (-z * (τ : ℂ))‖
        ≤ Real.exp (-τ) * (2 * (‖z‖ ^ 2 + 1)) * 1 := by gcongr
      _ = 2 * Real.exp (-τ) * (‖z‖ ^ 2 + 1) := by ring

end Witnesses

end ODE
