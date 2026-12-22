/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.PhaseReduction.DelayedCharacteristic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Spectral Stability Trichotomy and Zero-Root Multiplicity for Delayed Pairs

This module establishes the exclusion of nonzero purely imaginary roots, the exact zero-root
multiplicity classification, the complete spectral stability dichotomy and positive-root trichotomy,
and concrete non-vacuity and delay-induced destabilization witnesses for the delayed coupled-pair
characteristic quasipolynomial `Dynamics.delayedPairCharQuasipoly`.

## Main declarations

- `Dynamics.eq_zero_of_re_eq_zero`, `Dynamics.ne_zero_of_purelyImag`: unconditional exclusion of
  nonzero purely imaginary roots for all real parameters $a, b, \eta$.
- `Dynamics.deriv_delayedPairCharQuasipoly_zero`,
  `Dynamics.iteratedDeriv_two_delayedPairCharQuasipoly_zero`, `Dynamics.critDelayRatio`,
  `Dynamics.critDelayRatio_pos_iff`,
  `Dynamics.deriv_delayedPairCharQuasipoly_zero_eq_zero_iff_of_mul_ne_zero`,
  `Dynamics.iteratedDeriv_two_delayedPairCharQuasipoly_zero_ne_zero_of_eq`,
  `Dynamics.deriv_delayedPairCharQuasipoly_zero_eq_zero_iff`,
  `Dynamics.iteratedDeriv_two_delayedPairCharQuasipoly_zero_ne_zero_of_deriv_eq_zero`: zero-root
  multiplicity classification (simple vs. double root).
- `Dynamics.IsSpectrallyStableDelayedPair`, `Dynamics.isSpectrallyStableDelayedPair_def`,
  `Dynamics.isSpectrallyStableDelayedPair_iff`, `Dynamics.isSpectrallyStableDelayedPair_comm`,
  `Dynamics.isSpectrallyStableDelayedPair_of_pos_pos`,
  `Dynamics.isSpectrallyStableDelayedPair_of_mul_neg`,
  `Dynamics.isSpectrallyStableDelayedPair_iff_of_pos`, `Dynamics.exists_pos_real_root_iff`,
  `Dynamics.spectral_stability_trichotomy_of_pos`: spectral stability characterization and
  trichotomy.
- `Dynamics.exists_isSpectrallyStableDelayedPair_witness`,
  `Dynamics.exists_unstable_delayedPair_witness`,
  `Dynamics.exists_delay_destabilization_witness`: non-vacuity and destabilization witnesses.

## References

* Isam Al-Darabsah, Sue Ann Campbell, *A Phase Model with Large Time Delayed Coupling*,
  arXiv:1910.03435 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Dynamics

/-! ### Unconditional exclusion of nonzero purely imaginary roots -/

/-- For all real parameters `a, b, η`, any root `z` on the imaginary axis (`z.re = 0`) must be
`z = 0`. -/
theorem eq_zero_of_re_eq_zero {a b η : ℝ} {z : ℂ}
    (hz : delayedPairCharQuasipoly a b η z = 0) (hre : z.re = 0) : z = 0 := by
  have hsub : (z + (η : ℂ) * (a : ℂ)) * (z + (η : ℂ) * (b : ℂ)) =
      ((η ^ 2 * a * b : ℝ) : ℂ) * Complex.exp (-2 * z) := by
    rw [delayedPairCharQuasipoly_eq_sub] at hz
    have h0 := sub_eq_zero.mp hz
    push_cast
    simpa [mul_assoc] using h0
  have hnormSq := congrArg Complex.normSq hsub
  simp only [map_mul, Complex.normSq_ofReal] at hnormSq
  have hnsA : Complex.normSq (z + (η : ℂ) * (a : ℂ)) = η ^ 2 * a ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, hre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add, Complex.add_im, Complex.mul_im, ← sq]
    ring
  have hnsB : Complex.normSq (z + (η : ℂ) * (b : ℂ)) = η ^ 2 * b ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, hre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add, Complex.add_im, Complex.mul_im, ← sq]
    ring
  have hexp_ns : Complex.normSq (Complex.exp (-2 * z)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
    have hre_exp : (-2 * z).re = 0 := by simp [hre]
    rw [hre_exp, Real.exp_zero, one_pow]
  rw [hnsA, hnsB, hexp_ns, mul_one] at hnormSq
  have him4 : z.im ^ 4 + η ^ 2 * (a ^ 2 + b ^ 2) * z.im ^ 2 = 0 := by
    linear_combination hnormSq
  have hnonneg : 0 ≤ η ^ 2 * (a ^ 2 + b ^ 2) * z.im ^ 2 := by positivity
  have him_eq : z.im = 0 := by
    have him2 : z.im ^ 2 = 0 := by nlinarith [sq_nonneg z.im, sq_nonneg (z.im ^ 2)]
    exact sq_eq_zero_iff.mp him2
  exact Complex.ext hre him_eq

/-- Nonzero purely imaginary numbers `(y : ℂ) * Complex.I` (`y ≠ 0`) are never roots of
`delayedPairCharQuasipoly a b η`. -/
theorem ne_zero_of_purelyImag (a b η : ℝ) {y : ℝ} (hy : y ≠ 0) :
    delayedPairCharQuasipoly a b η ((y : ℂ) * Complex.I) ≠ 0 := by
  intro hz
  have hz0 : (y : ℂ) * Complex.I = 0 := eq_zero_of_re_eq_zero hz (by simp)
  have hy0 : y = 0 := by simpa using congrArg Complex.im hz0
  exact hy hy0

/-! ### Zero-root multiplicity classification -/

/-- First derivative at `z = 0`:
$\Delta_{a,b}'(0; \eta) = \eta(a + b + 2\eta a b)$. -/
theorem deriv_delayedPairCharQuasipoly_zero (a b η : ℝ) :
    deriv (delayedPairCharQuasipoly a b η) 0 =
      ((η * (a + b + 2 * η * a * b) : ℝ) : ℂ) := by
  rw [deriv_delayedPairCharQuasipoly]
  simp only [mul_zero, zero_add, Complex.exp_zero, mul_one]
  push_cast
  ring

/-- Second derivative at `z = 0`:
$\Delta_{a,b}''(0; \eta) = 2(1 - 2\eta^2 a b)$. -/
theorem iteratedDeriv_two_delayedPairCharQuasipoly_zero (a b η : ℝ) :
    iteratedDeriv 2 (delayedPairCharQuasipoly a b η) 0 =
      ((2 * (1 - 2 * η ^ 2 * a * b) : ℝ) : ℂ) := by
  rw [iteratedDeriv_two_delayedPairCharQuasipoly]
  simp only [mul_zero, Complex.exp_zero, mul_one]
  push_cast
  ring

/-- Critical delay ratio $\eta_{\mathrm{crit}}(a, b) = -\frac{a + b}{2 a b}$ at which a
nondegenerate coupled pair (`a * b ≠ 0`) acquires a double zero root. -/
noncomputable def critDelayRatio (a b : ℝ) : ℝ :=
  -(a + b) / (2 * a * b)

theorem critDelayRatio_def (a b : ℝ) :
    critDelayRatio a b = -(a + b) / (2 * a * b) :=
  rfl

@[simp, grind =]
theorem critDelayRatio_apply (a b : ℝ) :
    critDelayRatio a b = -(a + b) / (2 * a * b) :=
  rfl

/-- For `η ≠ 0` and `a * b ≠ 0`, `z = 0` fails to be a simple root if and only if
`η = critDelayRatio a b`. -/
theorem deriv_delayedPairCharQuasipoly_zero_eq_zero_iff_of_mul_ne_zero {a b η : ℝ}
    (hη : η ≠ 0) (hab : a * b ≠ 0) :
    deriv (delayedPairCharQuasipoly a b η) 0 = 0 ↔ η = critDelayRatio a b := by
  rw [deriv_delayedPairCharQuasipoly_zero, Complex.ofReal_eq_zero, mul_eq_zero,
    or_iff_right hη, critDelayRatio_apply]
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  constructor
  · intro h
    field_simp
    linarith
  · rintro rfl
    field_simp
    ring

/-- When `a * b ≠ 0` and `η = critDelayRatio a b`, the second derivative at `0` is nonzero,
so `z = 0` is a double root. -/
theorem iteratedDeriv_two_delayedPairCharQuasipoly_zero_ne_zero_of_eq {a b η : ℝ}
    (hab : a * b ≠ 0) (hη : η = critDelayRatio a b) :
    iteratedDeriv 2 (delayedPairCharQuasipoly a b η) 0 ≠ 0 := by
  rw [iteratedDeriv_two_delayedPairCharQuasipoly_zero, Complex.ofReal_ne_zero, hη,
    critDelayRatio_apply]
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  have hsq : a ^ 2 + b ^ 2 ≠ 0 := by
    intro h
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact ha ha0
  have hid : 2 * (1 - 2 * (-(a + b) / (2 * a * b)) ^ 2 * a * b) =
      -(a ^ 2 + b ^ 2) / (a * b) := by
    field_simp
    ring
  rw [hid]
  exact div_ne_zero (neg_ne_zero.mpr hsq) hab

/-- For `a * b ≠ 0`, the critical delay ratio `critDelayRatio a b` is strictly positive if and
only if either `(a * b < 0 ∧ 0 < a + b)` or `(0 < a * b ∧ a + b < 0)`. -/
theorem critDelayRatio_pos_iff {a b : ℝ} (hab : a * b ≠ 0) :
    0 < critDelayRatio a b ↔ (a * b < 0 ∧ 0 < a + b) ∨ (0 < a * b ∧ a + b < 0) := by
  rw [critDelayRatio_apply]
  rcases lt_or_gt_of_ne hab with hneg | hpos
  · rw [div_pos_iff]
    exact ⟨fun h ↦ by rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; · linarith
                      · exact Or.inl ⟨hneg, by linarith⟩,
           fun h ↦ by rcases h with ⟨_, hadd⟩ | ⟨hp, _⟩; · exact Or.inr ⟨by linarith, by linarith⟩
                      · linarith⟩
  · rw [div_pos_iff]
    exact ⟨fun h ↦ by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; · exact Or.inr ⟨hpos, by linarith⟩
                      · linarith,
           fun h ↦ by rcases h with ⟨hn, _⟩ | ⟨_, hadd⟩; · linarith
                      · exact Or.inl ⟨by linarith, by linarith⟩⟩

/-- Complete classification of when `z = 0` has multiplicity at least two: either `η = 0`,
`a = b = 0`, or `a * b ≠ 0` and `η = critDelayRatio a b`. -/
theorem deriv_delayedPairCharQuasipoly_zero_eq_zero_iff (a b η : ℝ) :
    deriv (delayedPairCharQuasipoly a b η) 0 = 0 ↔
      η = 0 ∨ (a = 0 ∧ b = 0) ∨ (a * b ≠ 0 ∧ η = critDelayRatio a b) := by
  by_cases hη : η = 0
  · subst hη
    simp [deriv_delayedPairCharQuasipoly_zero]
  · by_cases hab : a * b = 0
    · rw [deriv_delayedPairCharQuasipoly_zero, Complex.ofReal_eq_zero, mul_eq_zero,
        or_iff_right hη]
      have hlin : a + b + 2 * η * a * b = a + b := by
        calc
          a + b + 2 * η * a * b = a + b + 2 * η * (a * b) := by ring
          _ = a + b := by rw [hab, mul_zero, add_zero]
      rw [hlin]
      simp only [hη, hab, ne_eq, not_true_eq_false, false_and, or_false, false_or]
      constructor
      · intro hadd
        rcases mul_eq_zero.mp hab with rfl | rfl
        · exact ⟨rfl, by linarith⟩
        · exact ⟨by linarith, rfl⟩
      · rintro ⟨rfl, rfl⟩
        ring
    · rw [deriv_delayedPairCharQuasipoly_zero_eq_zero_iff_of_mul_ne_zero hη hab]
      have hnot0 : ¬ (a = 0 ∧ b = 0) := fun ⟨ha, _⟩ ↦ hab (by simp [ha])
      simp [hη, hnot0, hab]

/-- Whenever `z = 0` is not a simple root, the second derivative at `0` is nonzero; hence `z = 0`
never has multiplicity greater than two. -/
theorem iteratedDeriv_two_delayedPairCharQuasipoly_zero_ne_zero_of_deriv_eq_zero
    {a b η : ℝ} (h : deriv (delayedPairCharQuasipoly a b η) 0 = 0) :
    iteratedDeriv 2 (delayedPairCharQuasipoly a b η) 0 ≠ 0 := by
  rcases (deriv_delayedPairCharQuasipoly_zero_eq_zero_iff a b η).mp h with
    rfl | ⟨rfl, rfl⟩ | ⟨hab, hη⟩
  · simp [iteratedDeriv_two_delayedPairCharQuasipoly_zero]
  · simp [iteratedDeriv_two_delayedPairCharQuasipoly_zero]
  · exact iteratedDeriv_two_delayedPairCharQuasipoly_zero_ne_zero_of_eq hab hη

/-! ### Spectral stability, positive-root trichotomy, and witnesses -/

/-- A coupled-pair parameter triple `(a, b, η)` is spectrally stable (modulo uniform phase-shift
invariance) if every nonzero root of `delayedPairCharQuasipoly a b η` lies strictly in the open
left half-plane (`z.re < 0`) and `z = 0` is a simple root. -/
def IsSpectrallyStableDelayedPair (a b η : ℝ) : Prop :=
  (∀ z : ℂ, delayedPairCharQuasipoly a b η z = 0 → z ≠ 0 → z.re < 0) ∧
    deriv (delayedPairCharQuasipoly a b η) 0 ≠ 0

theorem isSpectrallyStableDelayedPair_def (a b η : ℝ) :
    IsSpectrallyStableDelayedPair a b η =
      ((∀ z : ℂ, delayedPairCharQuasipoly a b η z = 0 → z ≠ 0 → z.re < 0) ∧
        deriv (delayedPairCharQuasipoly a b η) 0 ≠ 0) :=
  rfl

@[simp, grind =]
theorem isSpectrallyStableDelayedPair_iff (a b η : ℝ) :
    IsSpectrallyStableDelayedPair a b η ↔
      (∀ z : ℂ, delayedPairCharQuasipoly a b η z = 0 → z ≠ 0 → z.re < 0) ∧
        deriv (delayedPairCharQuasipoly a b η) 0 ≠ 0 :=
  Iff.rfl

/-- Symmetry of spectral stability under exchanging `a` and `b`. -/
theorem isSpectrallyStableDelayedPair_comm (a b η : ℝ) :
    IsSpectrallyStableDelayedPair a b η ↔ IsSpectrallyStableDelayedPair b a η := by
  have hfun : delayedPairCharQuasipoly a b η = delayedPairCharQuasipoly b a η :=
    funext (delayedPairCharQuasipoly_comm a b η)
  rw [isSpectrallyStableDelayedPair_def, isSpectrallyStableDelayedPair_def, hfun]

private theorem lt_zero_of_re_le_zero (a b η : ℝ)
    (hle : ∀ z : ℂ, delayedPairCharQuasipoly a b η z = 0 → z.re ≤ 0)
    (z : ℂ) (hz : delayedPairCharQuasipoly a b η z = 0) (hz0 : z ≠ 0) :
    z.re < 0 := by
  rcases eq_or_lt_of_le (hle z hz) with hre | hlt
  · exact absurd (eq_zero_of_re_eq_zero hz hre) hz0
  · exact hlt

/-- Spectral stability when both effective coupling slopes `a, b` and delay parameter `η` are
strictly positive. -/
theorem isSpectrallyStableDelayedPair_of_pos_pos {a b η : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hη : 0 < η) :
    IsSpectrallyStableDelayedPair a b η := by
  refine ⟨fun z hz hz0 ↦ lt_zero_of_re_le_zero a b η (fun w hw ↦
    re_le_zero_of_mul_pos_add_pos hη.le (mul_pos ha hb) (add_pos ha hb) hw) z hz hz0, ?_⟩
  rw [deriv_delayedPairCharQuasipoly_zero, Complex.ofReal_ne_zero]
  exact mul_ne_zero hη.ne' (by nlinarith [mul_pos ha hb])

/-- Spectral stability in the opposite-sign regime `a * b < 0` below the critical
delay threshold (`0 < a + b + 2 * η * a * b`, `0 < η`). -/
theorem isSpectrallyStableDelayedPair_of_mul_neg {a b η : ℝ} (hη : 0 < η) (hab : a * b < 0)
    (hcrit : 0 < a + b + 2 * η * a * b) :
    IsSpectrallyStableDelayedPair a b η := by
  refine ⟨fun z hz hz0 ↦ lt_zero_of_re_le_zero a b η (fun w hw ↦
    re_le_zero_of_mul_neg_add_pos_crit_nonneg hη.le hab hcrit.le hw) z hz hz0, ?_⟩
  rw [deriv_delayedPairCharQuasipoly_zero, Complex.ofReal_ne_zero]
  exact mul_ne_zero hη.ne' hcrit.ne'

private theorem re_le_zero_of_nonneg_of_pos {a b η : ℝ} (hη : 0 < η)
    (hadd : 0 ≤ a + b) (hcrit : 0 ≤ a + b + 2 * η * a * b)
    {z : ℂ} (hz : delayedPairCharQuasipoly a b η z = 0) :
    z.re ≤ 0 := by
  rcases lt_trichotomy (a * b) 0 with hab_neg | hab_zero | hab_pos
  · exact re_le_zero_of_mul_neg_add_pos_crit_nonneg hη.le hab_neg hcrit hz
  · rcases (delayedPairCharQuasipoly_eq_zero_of_mul_eq_zero hab_zero z).mp hz with rfl | rfl
    · simp
    · simp only [Complex.neg_re, Complex.ofReal_re]
      nlinarith
  · have hadd_pos : 0 < a + b := by
      rcases eq_or_lt_of_le hadd with h0 | hlt
      · have hb : b = -a := by linarith
        have hab_le : a * b ≤ 0 := by rw [hb]; nlinarith [sq_nonneg a]
        linarith
      · exact hlt
    exact re_le_zero_of_mul_pos_add_pos hη.le hab_pos hadd_pos hz

/-- Algebraic characterization of spectral stability for `0 < η`:
`IsSpectrallyStableDelayedPair a b η ↔ 0 < a + b ∧ 0 < a + b + 2 * η * a * b`. -/
theorem isSpectrallyStableDelayedPair_iff_of_pos {a b η : ℝ} (hη : 0 < η) :
    IsSpectrallyStableDelayedPair a b η ↔ 0 < a + b ∧ 0 < a + b + 2 * η * a * b := by
  constructor
  · rintro ⟨hre, hderiv⟩
    rw [deriv_delayedPairCharQuasipoly_zero, Complex.ofReal_ne_zero, mul_ne_zero_iff] at hderiv
    have hcrit_ne : a + b + 2 * η * a * b ≠ 0 := hderiv.2
    have hno_pos : ¬ ∃ x : ℝ, 0 < x ∧ delayedPairCharQuasipoly a b η (x : ℂ) = 0 := by
      rintro ⟨x, hx_pos, hx_root⟩
      have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
      have hx_re : ((x : ℂ)).re < 0 := hre (x : ℂ) hx_root hx_ne
      simp only [Complex.ofReal_re] at hx_re
      linarith
    have hcrit_pos : 0 < a + b + 2 * η * a * b := by
      rcases lt_or_gt_of_ne hcrit_ne with hcrit_neg | hcrit_pos
      · exfalso
        apply hno_pos
        rcases lt_trichotomy (a * b) 0 with hab_neg | hab_zero | hab_pos
        · by_cases hadd_le : a + b ≤ 0
          · exact exists_pos_real_root_of_mul_neg_add_nonpos hη hab_neg hadd_le
          · exact exists_pos_real_root_of_mul_neg_add_pos_crit_neg hη hab_neg (not_le.mp hadd_le)
              hcrit_neg
        · have hadd_neg : a + b < 0 := by
            calc
              a + b = a + b + 2 * η * (a * b) := by rw [hab_zero, mul_zero, add_zero]
              _ = a + b + 2 * η * a * b := by ring
              _ < 0 := hcrit_neg
          exact delayedPairCharQuasipoly_mul_eq_zero_add_neg hab_zero hadd_neg hη
        · have h2 : 0 < 2 * η * a * b := by
            have : 2 * η * a * b = 2 * η * (a * b) := by ring
            rw [this]
            exact mul_pos (by linarith) hab_pos
          exact exists_pos_real_root_of_mul_pos_add_neg hη hab_pos (by linarith)
      · exact hcrit_pos
    have hadd_pos : 0 < a + b := by
      by_contra! hadd_le
      rcases lt_trichotomy (a * b) 0 with hab_neg | hab_zero | hab_pos
      · exact hno_pos (exists_pos_real_root_of_mul_neg_add_nonpos hη hab_neg hadd_le)
      · have hcrit_eq : a + b + 2 * η * a * b = a + b := by
          calc
            a + b + 2 * η * a * b = a + b + 2 * η * (a * b) := by ring
            _ = a + b := by rw [hab_zero, mul_zero, add_zero]
        linarith
      · exact hno_pos (exists_pos_real_root_of_mul_pos_add_neg hη hab_pos (by
          rcases eq_or_lt_of_le hadd_le with h0 | hlt
          · have hb : b = -a := by linarith
            have hab_le : a * b ≤ 0 := by rw [hb]; nlinarith [sq_nonneg a]
            linarith
          · exact hlt))
    exact ⟨hadd_pos, hcrit_pos⟩
  · rintro ⟨hadd, hcrit⟩
    refine ⟨fun z hz hz0 ↦ lt_zero_of_re_le_zero a b η
      (fun w hw ↦ re_le_zero_of_nonneg_of_pos hη hadd.le hcrit.le hw) z hz hz0, ?_⟩
    rw [deriv_delayedPairCharQuasipoly_zero, Complex.ofReal_ne_zero]
    exact mul_ne_zero hη.ne' hcrit.ne'

/-- Exact characterization of when a strictly positive real root exists for `0 < η`:
`(∃ x : ℝ, 0 < x ∧ delayedPairCharQuasipoly a b η (x : ℂ) = 0) ↔
a + b < 0 ∨ a + b + 2 * η * a * b < 0`. -/
theorem exists_pos_real_root_iff {a b η : ℝ} (hη : 0 < η) :
    (∃ x : ℝ, 0 < x ∧ delayedPairCharQuasipoly a b η (x : ℂ) = 0) ↔
      a + b < 0 ∨ a + b + 2 * η * a * b < 0 := by
  constructor
  · rintro ⟨x, hx_pos, hx_root⟩
    by_contra! hnonneg
    have hx_re := re_le_zero_of_nonneg_of_pos hη hnonneg.1 hnonneg.2 hx_root
    simp only [Complex.ofReal_re] at hx_re
    linarith
  · intro h
    rcases lt_trichotomy (a * b) 0 with hab_neg | hab_zero | hab_pos
    · by_cases hadd_le : a + b ≤ 0
      · exact exists_pos_real_root_of_mul_neg_add_nonpos hη hab_neg hadd_le
      · have hadd_pos : 0 < a + b := not_le.mp hadd_le
        have hcrit_neg : a + b + 2 * η * a * b < 0 := by
          rcases h with hadd_neg | hcrit_neg
          · linarith
          · exact hcrit_neg
        exact exists_pos_real_root_of_mul_neg_add_pos_crit_neg hη hab_neg hadd_pos hcrit_neg
    · have hadd_neg : a + b < 0 := by
        have hcrit_eq : a + b + 2 * η * a * b = a + b := by
          calc
            a + b + 2 * η * a * b = a + b + 2 * η * (a * b) := by ring
            _ = a + b := by rw [hab_zero, mul_zero, add_zero]
        rcases h with hadd_neg | hcrit_neg
        · exact hadd_neg
        · linarith
      exact delayedPairCharQuasipoly_mul_eq_zero_add_neg hab_zero hadd_neg hη
    · have hadd_neg : a + b < 0 := by
        have h2 : 0 < 2 * η * a * b := by
          have : 2 * η * a * b = 2 * η * (a * b) := by ring
          rw [this]
          exact mul_pos (by linarith) hab_pos
        rcases h with hadd_neg | hcrit_neg
        · exact hadd_neg
        · linarith
      exact exists_pos_real_root_of_mul_pos_add_neg hη hab_pos hadd_neg

/-- Complete spectral stability and positive-root trichotomy for `0 < η`: every pair
`(a, b) : ℝ × ℝ` falls into exactly one of:
1. spectrally stable (`0 < a + b ∧ 0 < a + b + 2 * η * a * b`),
2. critical double-zero boundary (`0 ≤ a + b ∧ a + b + 2 * η * a * b = 0`), where all nonzero
   roots have `z.re < 0` and `z = 0` is a double root, or
3. spectrally unstable (`a + b < 0 ∨ a + b + 2 * η * a * b < 0`), where a positive real root
   exists. -/
theorem spectral_stability_trichotomy_of_pos {a b η : ℝ} (hη : 0 < η) :
    (IsSpectrallyStableDelayedPair a b η ∧
      ¬ (0 ≤ a + b ∧ a + b + 2 * η * a * b = 0) ∧
      ¬ ∃ x : ℝ, 0 < x ∧ delayedPairCharQuasipoly a b η (x : ℂ) = 0) ∨
    (¬ IsSpectrallyStableDelayedPair a b η ∧
      (0 ≤ a + b ∧ a + b + 2 * η * a * b = 0) ∧
      (∀ z : ℂ, delayedPairCharQuasipoly a b η z = 0 → z ≠ 0 → z.re < 0) ∧
      deriv (delayedPairCharQuasipoly a b η) 0 = 0 ∧
      iteratedDeriv 2 (delayedPairCharQuasipoly a b η) 0 ≠ 0 ∧
      ¬ ∃ x : ℝ, 0 < x ∧ delayedPairCharQuasipoly a b η (x : ℂ) = 0) ∨
    (¬ IsSpectrallyStableDelayedPair a b η ∧
      ¬ (0 ≤ a + b ∧ a + b + 2 * η * a * b = 0) ∧
      (∃ x : ℝ, 0 < x ∧ delayedPairCharQuasipoly a b η (x : ℂ) = 0)) := by
  by_cases hstab : IsSpectrallyStableDelayedPair a b η
  · obtain ⟨hadd, hcrit⟩ := (isSpectrallyStableDelayedPair_iff_of_pos hη).mp hstab
    have hno_crit : ¬ (0 ≤ a + b ∧ a + b + 2 * η * a * b = 0) := fun ⟨_, hc⟩ ↦ hcrit.ne' hc
    have hno_pos : ¬ ∃ x : ℝ, 0 < x ∧ delayedPairCharQuasipoly a b η (x : ℂ) = 0 := by
      rw [exists_pos_real_root_iff hη]
      push Not
      exact ⟨hadd.le, hcrit.le⟩
    exact Or.inl ⟨hstab, hno_crit, hno_pos⟩
  · by_cases hpos_root : ∃ x : ℝ, 0 < x ∧ delayedPairCharQuasipoly a b η (x : ℂ) = 0
    · have hlt := (exists_pos_real_root_iff hη).mp hpos_root
      have hno_crit : ¬ (0 ≤ a + b ∧ a + b + 2 * η * a * b = 0) := by
        rintro ⟨hadd, hcrit⟩
        rcases hlt with h1 | h2 <;> linarith
      exact Or.inr (Or.inr ⟨hstab, hno_crit, hpos_root⟩)
    · have hnonneg : 0 ≤ a + b ∧ 0 ≤ a + b + 2 * η * a * b := by
        have := hpos_root
        rw [exists_pos_real_root_iff hη] at this
        push Not at this
        exact this
      have hcrit_zero : a + b + 2 * η * a * b = 0 := by
        by_contra hne
        have hcrit_pos : 0 < a + b + 2 * η * a * b := lt_of_le_of_ne hnonneg.2 (Ne.symm hne)
        have hadd_pos : 0 < a + b := by
          rcases eq_or_lt_of_le hnonneg.1 with h0 | hlt
          · have hb : b = -a := by linarith
            have hab_le : 2 * η * a * b ≤ 0 := by
              rw [hb]
              have : 2 * η * a * (-a) = -(2 * η * a ^ 2) := by ring
              rw [this]
              nlinarith [sq_nonneg a]
            linarith
          · exact hlt
        exact hstab ((isSpectrallyStableDelayedPair_iff_of_pos hη).mpr ⟨hadd_pos, hcrit_pos⟩)
      have hderiv0 : deriv (delayedPairCharQuasipoly a b η) 0 = 0 := by
        rw [deriv_delayedPairCharQuasipoly_zero, hcrit_zero, mul_zero, Complex.ofReal_zero]
      have hderiv2 :=
        iteratedDeriv_two_delayedPairCharQuasipoly_zero_ne_zero_of_deriv_eq_zero hderiv0
      have hlt_zero : ∀ z : ℂ, delayedPairCharQuasipoly a b η z = 0 → z ≠ 0 → z.re < 0 :=
        fun z hz hz0 ↦ lt_zero_of_re_le_zero a b η
          (fun w hw ↦ re_le_zero_of_nonneg_of_pos hη hnonneg.1 hnonneg.2 hw) z hz hz0
      exact Or.inr (Or.inl ⟨hstab, ⟨hnonneg.1, hcrit_zero⟩, hlt_zero, hderiv0, hderiv2, hpos_root⟩)

/-- Concrete non-vacuity witness for spectral stability: `(a, b, η) = (1, 1, 1)`. -/
theorem exists_isSpectrallyStableDelayedPair_witness :
    ∃ a b η : ℝ, 0 < η ∧ IsSpectrallyStableDelayedPair a b η :=
  ⟨1, 1, 1, zero_lt_one,
    isSpectrallyStableDelayedPair_of_pos_pos zero_lt_one zero_lt_one zero_lt_one⟩

/-- Concrete non-vacuity witness for instability with a positive real root:
`(a, b, η) = (-1, -1, 1)`. -/
theorem exists_unstable_delayedPair_witness :
    ∃ a b η : ℝ, 0 < η ∧ ∃ x : ℝ, 0 < x ∧ delayedPairCharQuasipoly a b η (x : ℂ) = 0 :=
  ⟨-1, -1, 1, zero_lt_one,
    exists_pos_real_root_of_mul_pos_add_neg zero_lt_one (by norm_num) (by norm_num)⟩

/-- Concrete delay-induced destabilization witness: for `(a, b) = (2, -1)`, the system is
spectrally stable at small delay `η₁ = 1 / 8`, passes through a double zero root at
`ηc = 1 / 4` (with all nonzero roots strictly in the left half-plane), and develops a positive
real root at `η₂ = 1`. -/
theorem exists_delay_destabilization_witness :
    ∃ a b η₁ ηc η₂ : ℝ,
      0 < η₁ ∧ η₁ < ηc ∧ ηc < η₂ ∧
      IsSpectrallyStableDelayedPair a b η₁ ∧
      deriv (delayedPairCharQuasipoly a b ηc) 0 = 0 ∧
      iteratedDeriv 2 (delayedPairCharQuasipoly a b ηc) 0 ≠ 0 ∧
      (∀ z : ℂ, delayedPairCharQuasipoly a b ηc z = 0 → z ≠ 0 → z.re < 0) ∧
      (∃ x : ℝ, 0 < x ∧ delayedPairCharQuasipoly a b η₂ (x : ℂ) = 0) := by
  refine ⟨2, -1, 1 / 8, 1 / 4, 1, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · exact isSpectrallyStableDelayedPair_of_mul_neg (by norm_num) (by norm_num) (by norm_num)
  · rw [deriv_delayedPairCharQuasipoly_zero]
    norm_num
  · rw [iteratedDeriv_two_delayedPairCharQuasipoly_zero]
    norm_num
  · exact fun z hz hz0 ↦ lt_zero_of_re_le_zero 2 (-1) (1 / 4) (fun w hw ↦
      re_le_zero_of_mul_neg_add_pos_crit_nonneg (a := 2) (b := -1) (η := 1 / 4)
        (by norm_num) (by norm_num) (by norm_num) hw) z hz hz0
  · exact exists_pos_real_root_of_mul_neg_add_pos_crit_neg (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

end Dynamics
