/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Equidistribution.Basic
public import PaperLib.Probability.Renewal.DirectlyRiemannIntegrable

import PaperLib.NumberTheory.Equidistribution.Discrepancy
import PaperLib.NumberTheory.Equidistribution.Polynomial

/-!
# Riemann-Integrable Cesàro Convergence Modulo One

This module extends equidistribution modulo one from continuous and $1$-periodic observables to
general real and complex Riemann-integrable observables on $[0, 1]$, proved unconditionally under
standard Lean axioms:

1. **Algebraic, point-spike, and complex Riemann integrability (`MeasureTheory`)**: product closure
   `MeasureTheory.IsRiemannIntegrableOn.mul` via Lipschitz clamped squaring, point-spike
   Riemann integrability (`MeasureTheory.isRiemannIntegrableOn_single`) with vanishing interval
   integral (`MeasureTheory.intervalIntegral_single_eq_zero`), and complex Riemann integrability
   `MeasureTheory.IsRiemannIntegrableOnComplex` with algebraic, continuous, and Lebesgue-integral
   compatibility.
2. **Darboux box-step sandwich and Riemann-integrable Cesàro convergence (`Real`)**: half-open
   $(a, b]$ equidistribution (`Real.IsEquidistributedModOne.tendsto_card_fract_Ioc`), explicit
   Darboux partition step-function bracketing on `TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one`,
   Cesàro convergence for real and complex Riemann-integrable observables along equidistributed
   sequences (and $1$-periodic variants), irrational rotation specializations $n\alpha$, and
   if-and-only-if characterizations of equidistribution modulo one.
3. **Positive witness and sharpness counterexample**: explicit Cesàro limit $1/2$ for
   `Set.indicator (Set.Ico 0 (1 / 2)) 1` along $n\sqrt{2}$, and a bounded, Lebesgue-integrable
   almost-everywhere-zero counterexample (`Real.sqrtTwoFractOrbitIndicator`) whose Cesàro means
   along $n\sqrt{2}$ equal $1 \neq 0$, establishing non-Riemann-integrability and sharpness.

## Main definitions

* `MeasureTheory.IsRiemannIntegrableOnComplex`: complex Riemann integrability on `[a, b]` via real
  and imaginary parts.
* `Real.sqrtTwoFractOrbit`, `Real.sqrtTwoFractOrbitIndicator`: fractional-part orbit of
  $n\sqrt{2}$ ($n \ge 1$) and its indicator function.

## Main results

* `MeasureTheory.IsRiemannIntegrableOn.mul`, `MeasureTheory.IsRiemannIntegrableOn.pow`: product
  and power closure of one-dimensional Riemann integrability on finite intervals.
* `MeasureTheory.isRiemannIntegrableOn_single`, `MeasureTheory.intervalIntegral_single_eq_zero`:
  Riemann integrability and vanishing integral of single-point spikes.
* `MeasureTheory.IsRiemannIntegrableOnComplex.add`,
  `MeasureTheory.IsRiemannIntegrableOnComplex.sub`,
  `MeasureTheory.IsRiemannIntegrableOnComplex.smul`,
  `MeasureTheory.IsRiemannIntegrableOnComplex.mul`,
  `MeasureTheory.isRiemannIntegrableOnComplex_ofReal`,
  `MeasureTheory.isRiemannIntegrableOnComplex_of_continuousOn`,
  `MeasureTheory.IsRiemannIntegrableOnComplex.intervalIntegrable`,
  `MeasureTheory.IsRiemannIntegrableOnComplex.integral_re`,
  `MeasureTheory.IsRiemannIntegrableOnComplex.integral_im`: complex Riemann integrability API.
* `Real.IsEquidistributedModOne.tendsto_card_fract_Ioc`: equidistribution frequency on $(a, b]$.
* `Real.tendsto_cesaro_of_isEquidistributedModOne_of_isRiemannIntegrableOn`,
  `Real.tendsto_cesaro_of_isEquidistributedModOne_of_isRiemannIntegrableOn_of_periodic`,
  `Real.tendsto_cesaro_of_isEquidistributedModOne_of_isRiemannIntegrableOn_complex`,
  `Real.tendsto_cesaro_of_isEquidistributedModOne_of_isRiemannIntegrableOn_complex_of_periodic`:
  Cesàro convergence for real and complex Riemann-integrable observables.
* `Real.tendsto_cesaro_irrational_mul_of_isRiemannIntegrableOn`,
  `Real.tendsto_cesaro_irrational_mul_of_isRiemannIntegrableOn_of_periodic`,
  `Real.tendsto_cesaro_irrational_mul_of_isRiemannIntegrableOn_complex`,
  `Real.tendsto_cesaro_irrational_mul_of_isRiemannIntegrableOn_complex_of_periodic`: irrational
  rotation specializations.
* `Real.isEquidistributedModOne_iff_forall_isRiemannIntegrableOn`,
  `Real.isEquidistributedModOne_iff_forall_isRiemannIntegrableOnComplex`: Riemann-integrable
  characterizations of equidistribution modulo one.
* `Real.tendsto_cesaro_sqrt_two_indicator_Ico_half`,
  `Real.not_tendsto_cesaro_sqrtTwoFractOrbitIndicator_integral`,
  `Real.not_isRiemannIntegrableOn_sqrtTwoFractOrbitIndicator`,
  `Real.exists_bounded_intervalIntegrable_not_tendsto_cesaro_and_not_isRiemannIntegrableOn`:
  positive step-function witness and sharpness separation from bounded Lebesgue integrability.

## References

* L. Kuipers and H. Niederreiter, *Uniform Distribution of Sequences* (1974), Pure and Applied
  Mathematics, John Wiley & Sons, New York, Ch. 1, Theorem 1.1, OpenAlex:W1607458528.
* H. Weyl, *Über die Gleichverteilung von Zahlen mod. Eins*, Math. Ann. **77** (1916), 313–352.
* Joel L. Schiff, *The Arithmetic Fourier Transform*, arXiv:2012.06963 (2020) (source licensed
  under CC BY 4.0).
-/

public section

namespace MeasureTheory

/-! ### Product, point-spike, and complex Riemann integrability -/

private lemma abs_min_sub_min_le (a x y : ℝ) : |min a x - min a y| ≤ |x - y| := by
  rcases le_total a x with hx | hx <;> rcases le_total a y with hy | hy
  · simp [min_eq_left hx, min_eq_left hy]
  · rw [min_eq_left hx, min_eq_right hy, abs_le]
    exact ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
  · rw [min_eq_right hx, min_eq_left hy, abs_le]
    exact ⟨by linarith [neg_abs_le (x - y)], by linarith [abs_nonneg (x - y)]⟩
  · simp [min_eq_right hx, min_eq_right hy]

private lemma abs_max_sub_max_le (a x y : ℝ) : |max a x - max a y| ≤ |x - y| := by
  rcases le_total a x with hx | hx <;> rcases le_total a y with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, abs_le]
    exact ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
  · rw [max_eq_left hx, max_eq_right hy, abs_le]
    exact ⟨by linarith [neg_abs_le (x - y)], by linarith [abs_nonneg (x - y)]⟩
  · simp [max_eq_left hx, max_eq_left hy]

/-- Pointwise multiplication preserves one-dimensional Riemann integrability on `[a, b]`. -/
theorem IsRiemannIntegrableOn.mul {f g : ℝ → ℝ} {a b : ℝ} (hf : IsRiemannIntegrableOn f a b)
    (hg : IsRiemannIntegrableOn g a b) : IsRiemannIntegrableOn (fun x ↦ f x * g x) a b := by
  by_cases hab : a < b
  · obtain ⟨C₁, hC₁, hfB⟩ := hf.exists_bound_Icc hab
    obtain ⟨C₂, hC₂, hgB⟩ := hg.exists_bound_Icc hab
    set B : ℝ := C₁ + C₂
    have hB : 0 ≤ B := add_nonneg hC₁ hC₂
    let clamp : ℝ → ℝ := fun u ↦ max (-B) (min B u)
    let Φ : ℝ → ℝ := fun u ↦ (clamp u) ^ 2
    have hclamp_bd (u : ℝ) : |clamp u| ≤ B :=
      abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hclamp_eq {u : ℝ} (hu : |u| ≤ B) : clamp u = u := by
      rcases abs_le.mp hu with ⟨hlo, hhi⟩
      dsimp only [clamp]
      rw [min_eq_right hhi, max_eq_right hlo]
    have hΦ_lip : LipschitzWith (Real.toNNReal (2 * B)) Φ := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro u v
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal (2 * B) (mul_nonneg zero_le_two hB)]
      have hsq : |clamp u ^ 2 - clamp v ^ 2| = |clamp u + clamp v| * |clamp u - clamp v| := by
        rw [show clamp u ^ 2 - clamp v ^ 2 = (clamp u + clamp v) * (clamp u - clamp v) by ring,
          abs_mul]
      have hsum_le : |clamp u + clamp v| ≤ 2 * B :=
        (abs_add_le _ _).trans (by linarith [hclamp_bd u, hclamp_bd v])
      have hdiff_le : |clamp u - clamp v| ≤ |u - v| :=
        (abs_max_sub_max_le (-B) (min B u) (min B v)).trans (abs_min_sub_min_le B u v)
      calc
        |Φ u - Φ v| = |clamp u + clamp v| * |clamp u - clamp v| := hsq
        _ ≤ (2 * B) * |u - v| :=
          mul_le_mul hsum_le hdiff_le (abs_nonneg _) (mul_nonneg zero_le_two hB)
    have h_add_sq : IsRiemannIntegrableOn (fun x ↦ (f x + g x) ^ 2) a b := by
      refine (hΦ_lip.isRiemannIntegrableOn_comp (hf.add hg)).congr fun x hx ↦ ?_
      have hbd : |f x + g x| ≤ B := (abs_add_le _ _).trans (add_le_add (hfB x hx) (hgB x hx))
      dsimp only [Φ]
      rw [hclamp_eq hbd]
    have h_sub_sq : IsRiemannIntegrableOn (fun x ↦ (f x - g x) ^ 2) a b := by
      refine (hΦ_lip.isRiemannIntegrableOn_comp (hf.sub hg)).congr fun x hx ↦ ?_
      have hbd : |f x - g x| ≤ B := (abs_sub _ _).trans (add_le_add (hfB x hx) (hgB x hx))
      dsimp only [Φ]
      rw [hclamp_eq hbd]
    refine ((h_add_sq.sub h_sub_sq).smul (1 / 4 : ℝ)).congr fun x _ ↦ ?_
    ring
  · exact isRiemannIntegrableOn_of_le _ (not_lt.mp hab)

/-- Natural-number powers preserve one-dimensional Riemann integrability on `[a, b]`. -/
theorem IsRiemannIntegrableOn.pow {f : ℝ → ℝ} {a b : ℝ} (hf : IsRiemannIntegrableOn f a b)
    (n : ℕ) : IsRiemannIntegrableOn (fun x ↦ f x ^ n) a b := by
  induction n with
  | zero => simpa only [pow_zero] using isRiemannIntegrableOn_const 1 a b
  | succ n ih =>
    simpa only [pow_succ'] using hf.mul ih

/-- A single-point spike `x ↦ if x = x₀ then c else 0` is Riemann integrable on every finite
interval `[a, b]`. -/
theorem isRiemannIntegrableOn_single (c x₀ a b : ℝ) :
    IsRiemannIntegrableOn (fun x ↦ if x = x₀ then c else 0) a b := by
  refine isRiemannIntegrableOn_of_bdd_countable_not_continuousAt
    ⟨|c|, fun x _ ↦ by split_ifs <;> simp⟩
    ((Set.countable_singleton x₀).mono fun x hx ↦ ?_)
  by_contra hne
  apply hx
  have hev : (fun y : ℝ ↦ if y = x₀ then c else 0) =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (Set.mem_compl_singleton_iff.mpr hne)]
      with y hy
    split_ifs with h
    · exact absurd h (Set.mem_compl_singleton_iff.mp hy)
    · rfl
  exact continuousAt_const.congr hev.symm

/-- The interval integral of a single-point spike `x ↦ if x = x₀ then c else 0` vanishes. -/
theorem intervalIntegral_single_eq_zero (c x₀ a b : ℝ) :
    ∫ x in a..b, (if x = x₀ then c else 0) = 0 := by
  have hae : (fun x : ℝ ↦ if x = x₀ then c else 0) =ᵐ[volume] (0 : ℝ → ℝ) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton x₀)
    rw [Set.mem_ofPred_eq] at hx
    by_contra hne
    apply hx
    split_ifs with h
    · exact absurd h hne
    · rfl
  exact (intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ))
    (hae.mono fun _ hx _ ↦ hx)).trans intervalIntegral.integral_zero

/-- A complex-valued function `f : ℝ → ℂ` is Riemann integrable on `[a, b]` if both its real and
imaginary parts are Riemann integrable on `[a, b]`. -/
@[expose] def IsRiemannIntegrableOnComplex (f : ℝ → ℂ) (a b : ℝ) : Prop :=
  IsRiemannIntegrableOn (fun x ↦ (f x).re) a b ∧
    IsRiemannIntegrableOn (fun x ↦ (f x).im) a b

/-- Definitional equality for `MeasureTheory.IsRiemannIntegrableOnComplex`. -/
theorem isRiemannIntegrableOnComplex_def (f : ℝ → ℂ) (a b : ℝ) :
    IsRiemannIntegrableOnComplex f a b =
      (IsRiemannIntegrableOn (fun x ↦ (f x).re) a b ∧
        IsRiemannIntegrableOn (fun x ↦ (f x).im) a b) :=
  rfl

@[simp, grind =]
theorem isRiemannIntegrableOnComplex_iff {f : ℝ → ℂ} {a b : ℝ} :
    IsRiemannIntegrableOnComplex f a b ↔
      IsRiemannIntegrableOn (fun x ↦ (f x).re) a b ∧
        IsRiemannIntegrableOn (fun x ↦ (f x).im) a b :=
  Iff.rfl

/-- Extract Riemann integrability of the real part from `IsRiemannIntegrableOnComplex`. -/
theorem IsRiemannIntegrableOnComplex.re {f : ℝ → ℂ} {a b : ℝ}
    (hf : IsRiemannIntegrableOnComplex f a b) :
    IsRiemannIntegrableOn (fun x ↦ (f x).re) a b :=
  hf.1

/-- Extract Riemann integrability of the imaginary part from `IsRiemannIntegrableOnComplex`. -/
theorem IsRiemannIntegrableOnComplex.im {f : ℝ → ℂ} {a b : ℝ}
    (hf : IsRiemannIntegrableOnComplex f a b) :
    IsRiemannIntegrableOn (fun x ↦ (f x).im) a b :=
  hf.2

/-- Every complex-valued function is vacuously Riemann integrable on `[a, b]` when `b ≤ a`. -/
theorem isRiemannIntegrableOnComplex_of_le (f : ℝ → ℂ) {a b : ℝ} (hba : b ≤ a) :
    IsRiemannIntegrableOnComplex f a b :=
  ⟨isRiemannIntegrableOn_of_le _ hba, isRiemannIntegrableOn_of_le _ hba⟩

/-- Complex Riemann integrability on `[a, b]` is preserved under pointwise agreement on
`Set.Icc a b`. -/
theorem IsRiemannIntegrableOnComplex.congr {f g : ℝ → ℂ} {a b : ℝ}
    (hf : IsRiemannIntegrableOnComplex f a b) (hfg : ∀ x ∈ Set.Icc a b, f x = g x) :
    IsRiemannIntegrableOnComplex g a b :=
  ⟨hf.re.congr fun x hx ↦ congrArg Complex.re (hfg x hx),
    hf.im.congr fun x hx ↦ congrArg Complex.im (hfg x hx)⟩

/-- Complex Riemann integrability restricts to any subinterval `[c, d] ⊆ [a, b]`. -/
theorem IsRiemannIntegrableOnComplex.mono {f : ℝ → ℂ} {a b c d : ℝ}
    (hf : IsRiemannIntegrableOnComplex f a b) (hac : a ≤ c) (hdb : d ≤ b) :
    IsRiemannIntegrableOnComplex f c d :=
  ⟨hf.re.mono hac hdb, hf.im.mono hac hdb⟩

/-- Constant complex functions are Riemann integrable on every finite interval `[a, b]`. -/
theorem isRiemannIntegrableOnComplex_const (c : ℂ) (a b : ℝ) :
    IsRiemannIntegrableOnComplex (fun _ ↦ c) a b :=
  ⟨isRiemannIntegrableOn_const c.re a b, isRiemannIntegrableOn_const c.im a b⟩

/-- The complex zero function is Riemann integrable on every finite interval `[a, b]`. -/
theorem isRiemannIntegrableOnComplex_zero (a b : ℝ) :
    IsRiemannIntegrableOnComplex (0 : ℝ → ℂ) a b :=
  isRiemannIntegrableOnComplex_const 0 a b

/-- Negation preserves complex Riemann integrability on `[a, b]`. -/
theorem IsRiemannIntegrableOnComplex.neg {f : ℝ → ℂ} {a b : ℝ}
    (hf : IsRiemannIntegrableOnComplex f a b) :
    IsRiemannIntegrableOnComplex (fun x ↦ -f x) a b :=
  ⟨by simpa only [Complex.neg_re] using hf.re.neg,
    by simpa only [Complex.neg_im] using hf.im.neg⟩

/-- Pointwise addition preserves complex Riemann integrability on `[a, b]`. -/
theorem IsRiemannIntegrableOnComplex.add {f g : ℝ → ℂ} {a b : ℝ}
    (hf : IsRiemannIntegrableOnComplex f a b) (hg : IsRiemannIntegrableOnComplex g a b) :
    IsRiemannIntegrableOnComplex (fun x ↦ f x + g x) a b :=
  ⟨by simpa only [Complex.add_re] using hf.re.add hg.re,
    by simpa only [Complex.add_im] using hf.im.add hg.im⟩

/-- Pointwise subtraction preserves complex Riemann integrability on `[a, b]`. -/
theorem IsRiemannIntegrableOnComplex.sub {f g : ℝ → ℂ} {a b : ℝ}
    (hf : IsRiemannIntegrableOnComplex f a b) (hg : IsRiemannIntegrableOnComplex g a b) :
    IsRiemannIntegrableOnComplex (fun x ↦ f x - g x) a b :=
  ⟨by simpa only [Complex.sub_re] using hf.re.sub hg.re,
    by simpa only [Complex.sub_im] using hf.im.sub hg.im⟩

/-- Complex scalar multiplication preserves complex Riemann integrability on `[a, b]`. -/
theorem IsRiemannIntegrableOnComplex.smul (c : ℂ) {f : ℝ → ℂ} {a b : ℝ}
    (hf : IsRiemannIntegrableOnComplex f a b) :
    IsRiemannIntegrableOnComplex (fun x ↦ c * f x) a b :=
  ⟨by simpa only [Complex.mul_re] using (hf.re.smul c.re).sub (hf.im.smul c.im),
    by simpa only [Complex.mul_im] using (hf.im.smul c.re).add (hf.re.smul c.im)⟩

/-- Pointwise multiplication preserves complex Riemann integrability on `[a, b]`. -/
theorem IsRiemannIntegrableOnComplex.mul {f g : ℝ → ℂ} {a b : ℝ}
    (hf : IsRiemannIntegrableOnComplex f a b) (hg : IsRiemannIntegrableOnComplex g a b) :
    IsRiemannIntegrableOnComplex (fun x ↦ f x * g x) a b :=
  ⟨by simpa only [Complex.mul_re] using (hf.re.mul hg.re).sub (hf.im.mul hg.im),
    by simpa only [Complex.mul_im] using (hf.re.mul hg.im).add (hf.im.mul hg.re)⟩

/-- Embedding a real function into `ℂ` preserves Riemann integrability on `[a, b]`. -/
theorem isRiemannIntegrableOnComplex_ofReal_iff {f : ℝ → ℝ} {a b : ℝ} :
    IsRiemannIntegrableOnComplex (fun x ↦ (f x : ℂ)) a b ↔ IsRiemannIntegrableOn f a b := by
  simp only [isRiemannIntegrableOnComplex_iff, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, isRiemannIntegrableOn_zero a b⟩⟩

/-- Every real Riemann-integrable function on `[a, b]` is complex Riemann integrable via
`(↑) : ℝ → ℂ`. -/
theorem isRiemannIntegrableOnComplex_ofReal {f : ℝ → ℝ} {a b : ℝ}
    (hf : IsRiemannIntegrableOn f a b) :
    IsRiemannIntegrableOnComplex (fun x ↦ (f x : ℂ)) a b :=
  isRiemannIntegrableOnComplex_ofReal_iff.mpr hf

/-- Dot-notation wrapper converting `IsRiemannIntegrableOn` to `IsRiemannIntegrableOnComplex`. -/
theorem IsRiemannIntegrableOn.ofReal {f : ℝ → ℝ} {a b : ℝ}
    (hf : IsRiemannIntegrableOn f a b) :
    IsRiemannIntegrableOnComplex (fun x ↦ (f x : ℂ)) a b :=
  isRiemannIntegrableOnComplex_ofReal hf

/-- Every complex function continuous on `Set.Icc a b` is Riemann integrable on `[a, b]`. -/
theorem isRiemannIntegrableOnComplex_of_continuousOn {f : ℝ → ℂ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) : IsRiemannIntegrableOnComplex f a b :=
  ⟨isRiemannIntegrableOn_of_continuousOn (Complex.continuous_re.comp_continuousOn hf),
    isRiemannIntegrableOn_of_continuousOn (Complex.continuous_im.comp_continuousOn hf)⟩

/-- Every complex Riemann-integrable function on `[a, b]` with `a ≤ b` is Lebesgue interval
integrable on `a..b`. -/
theorem IsRiemannIntegrableOnComplex.intervalIntegrable {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : IsRiemannIntegrableOnComplex f a b) : IntervalIntegrable f volume a b := by
  have hre : IntervalIntegrable (fun x ↦ (f x).re • (1 : ℂ)) volume a b :=
    (hf.re.intervalIntegrable hab).smul_continuousOn continuousOn_const
  have him : IntervalIntegrable (fun x ↦ (f x).im • Complex.I) volume a b :=
    (hf.im.intervalIntegrable hab).smul_continuousOn continuousOn_const
  have hsum : (fun x ↦ (f x).re • (1 : ℂ) + (f x).im • Complex.I) = f := by
    ext x; simp
  rw [← hsum]
  exact hre.add him

/-- Compatibility of complex Riemann integrability with real-part interval integration. -/
theorem IsRiemannIntegrableOnComplex.integral_re {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : IsRiemannIntegrableOnComplex f a b) :
    (∫ x in a..b, f x).re = ∫ x in a..b, (f x).re := by
  simpa only [RCLike.re_eq_complex_re] using
    (intervalIntegral.intervalIntegral_re (hf.intervalIntegrable hab)).symm

/-- Compatibility of complex Riemann integrability with imaginary-part interval integration. -/
theorem IsRiemannIntegrableOnComplex.integral_im {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : IsRiemannIntegrableOnComplex f a b) :
    (∫ x in a..b, f x).im = ∫ x in a..b, (f x).im := by
  simpa only [RCLike.im_eq_complex_im] using
    (intervalIntegral.intervalIntegral_im (hf.intervalIntegrable hab)).symm

end MeasureTheory

namespace Real

/-! ### Half-open `(a, b]` equidistribution and explicit Darboux box step sandwich -/

/-- If $s : \mathbb{N} \to \mathbb{R}$ is equidistributed modulo $1$, then for all
$0 \le a < b \le 1$ the proportion of indices $n \in \{1, \dots, N\}$ with
$\{s_n\} \in (a, b]$ tends to $b - a$. -/
theorem IsEquidistributedModOne.tendsto_card_fract_Ioc {s : ℕ → ℝ}
    (hs : IsEquidistributedModOne s) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun n ↦
          a < Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (b - a)) := by
  have hEq (N : ℕ) :
      (((Finset.Icc 1 N).filter fun n ↦
          a < Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) / (N : ℝ) =
        (((Finset.Icc 1 N).filter fun n ↦
            a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) / (N : ℝ) -
          (((Finset.Icc 1 N).filter fun n ↦ Int.fract (s n) = a).card : ℝ) / (N : ℝ) := by
    rw [← sub_div]
    congr 1
    rw [eq_sub_iff_add_eq, ← Nat.cast_add]
    congr 1
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.1.ne' h2)]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun h ↦ h.elim (fun ⟨hn, hlt, hhi⟩ ↦ ⟨hn, hlt.le, hhi⟩)
        fun ⟨hn, heq⟩ ↦ ⟨hn, heq.symm.le, heq ▸ hab.le⟩,
      fun ⟨hn, hlo, hhi⟩ ↦ (lt_or_eq_of_le hlo).imp (⟨hn, ·, hhi⟩) (⟨hn, ·.symm⟩)⟩
  simp_rw [hEq]
  simpa only [sub_zero] using
    ((isEquidistributedModOne_iff s).mp hs a b ha hab hb).sub
      (hs.tendsto_card_fract_eq_zero a)

private noncomputable def retagUnitPartition {I : BoxIntegral.Box (Fin 1)}
    (π₀ : BoxIntegral.TaggedPrepartition I) (u : BoxIntegral.Box (Fin 1) → (Fin 1 → ℝ))
    (hu : ∀ J ∈ π₀, u J ∈ BoxIntegral.Box.Icc J) : BoxIntegral.TaggedPrepartition I := by
  classical
  exact ⟨π₀.toPrepartition, fun J ↦ if J ∈ π₀ then u J else I.upper, fun J ↦ by
    split_ifs with hJ
    · exact BoxIntegral.Box.le_iff_Icc.mp (π₀.le_of_mem' J hJ) (hu J hJ)
    · exact I.upper_mem_Icc⟩

private lemma retagUnitPartition_memBaseSet {I : BoxIntegral.Box (Fin 1)} {δ : ℝ} (hδ : 0 < δ)
    {r₀ : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ)} (hr₀ : ∀ x, (r₀ x : ℝ) = δ)
    {π₀ : BoxIntegral.TaggedPrepartition I}
    (hπ₀ : π₀.IsSubordinate (fun _ ↦ ⟨δ / 2, half_pos hδ⟩))
    {u : BoxIntegral.Box (Fin 1) → (Fin 1 → ℝ)} (hu : ∀ J ∈ π₀, u J ∈ BoxIntegral.Box.Icc J) :
    BoxIntegral.IntegrationParams.Riemann.MemBaseSet I 0 r₀ (retagUnitPartition π₀ u hu) := by
  classical
  refine ⟨fun J hJ z hz ↦ ?_, fun _ J hJ ↦ ?_, fun h ↦ Bool.noConfusion h,
    fun h ↦ Bool.noConfusion h⟩
  · have hmem : J ∈ π₀ := hJ
    simp only [retagUnitPartition, ite_eq_left hmem, Metric.mem_closedBall, hr₀]
    have hz0 : dist z (π₀.tag J) ≤ δ / 2 := Metric.mem_closedBall.mp (hπ₀ J hJ hz)
    have ht0 : dist (u J) (π₀.tag J) ≤ δ / 2 := Metric.mem_closedBall.mp (hπ₀ J hJ (hu J hJ))
    linarith [dist_triangle_right z (u J) (π₀.tag J)]
  · have hmem : J ∈ π₀ := hJ
    simp only [retagUnitPartition, ite_eq_left hmem]
    exact hu J hJ

/-- Explicit Darboux box-partition step sandwich on `TauCeti.BoxIntegral.intervalBox 0 1` exposing
the partition boxes `π₀.boxes` and endpoint bounds `m J`, `M J`. -/
private lemma exists_darboux_box_step_sandwich {f : ℝ → ℝ}
    (hf : MeasureTheory.IsRiemannIntegrableOn f 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (π₀ : BoxIntegral.TaggedPrepartition (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one))
      (m M : BoxIntegral.Box (Fin 1) → ℝ),
      π₀.IsPartition ∧
      (∀ x ∈ Set.Ioc (0 : ℝ) 1,
        (∑ J ∈ π₀.boxes, Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ m J) x) ≤
            f x ∧
          f x ≤ ∑ J ∈ π₀.boxes,
            Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ M J) x) ∧
      (∫ x in (0 : ℝ)..1,
        ((∑ J ∈ π₀.boxes, Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ M J) x) -
          (∑ J ∈ π₀.boxes,
            Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ m J) x))) ≤ ε ∧
      (∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * m J ≤ ∫ x in (0 : ℝ)..1, f x ∧
        ∫ x in (0 : ℝ)..1, f x ≤ ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * M J) ∧
      ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (M J - m J) ≤ ε := by
  classical
  -- Step 1: Extract a Riemann-subordinate box partition of [0, 1] at tolerance ε / 4.
  let I := TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one
  obtain ⟨C, _, hC⟩ := hf.exists_bound_Icc zero_lt_one
  obtain ⟨Y, hY⟩ := hf zero_lt_one
  obtain ⟨r, hr_cond, hr⟩ := BoxIntegral.hasIntegral_iff.mp hY (ε / 4) (by linarith)
  set δ : ℝ := (r 0 0 : ℝ)
  have hδ : 0 < δ := (r 0 0).property
  have hr₀_eq (x : Fin 1 → ℝ) : (r 0 x : ℝ) = δ := congr_arg Subtype.val (hr_cond 0 rfl x)
  obtain ⟨π₀, hπ₀_base, hπ₀p⟩ :=
    BoxIntegral.IntegrationParams.Riemann.exists_memBaseSet_isPartition I (le_refl I.distortion)
      (fun _ ↦ ⟨δ / 2, half_pos hδ⟩)
  -- Step 2: Retag boxes at near-supremum and near-infimum sample points to bound Darboux
  -- oscillation.
  set η : ℝ := ε / 4
  have hη : 0 < η := by positivity
  let m (J : BoxIntegral.Box (Fin 1)) : ℝ := sInf (f '' Set.Icc (J.lower 0) (J.upper 0))
  let M (J : BoxIntegral.Box (Fin 1)) : ℝ := sSup (f '' Set.Icc (J.lower 0) (J.upper 0))
  have hJ_ne (J : BoxIntegral.Box (Fin 1)) : (f '' Set.Icc (J.lower 0) (J.upper 0)).Nonempty :=
    ⟨f (J.upper 0), J.upper 0, ⟨(J.lower_lt_upper 0).le, le_rfl⟩, rfl⟩
  have h_pick_hi (J : BoxIntegral.Box (Fin 1)) :
      ∃ u ∈ BoxIntegral.Box.Icc J, J ∈ π₀ → M J - η < f (u 0) := by
    by_cases hJ : J ∈ π₀
    · obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hJ_ne J) (sub_lt_self (M J) hη)
      exact ⟨fun _ ↦ x, ⟨fun i ↦ Fin.eq_zero i ▸ hx.1, fun i ↦ Fin.eq_zero i ▸ hx.2⟩,
        fun _ ↦ hlt⟩
    · exact ⟨J.upper, J.upper_mem_Icc, fun h ↦ absurd h hJ⟩
  have h_pick_lo (J : BoxIntegral.Box (Fin 1)) :
      ∃ v ∈ BoxIntegral.Box.Icc J, J ∈ π₀ → f (v 0) < m J + η := by
    by_cases hJ : J ∈ π₀
    · obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ :=
        exists_lt_of_csInf_lt (hJ_ne J) (lt_add_of_pos_right (m J) hη)
      exact ⟨fun _ ↦ x, ⟨fun i ↦ Fin.eq_zero i ▸ hx.1, fun i ↦ Fin.eq_zero i ▸ hx.2⟩,
        fun _ ↦ hlt⟩
    · exact ⟨J.upper, J.upper_mem_Icc, fun h ↦ absurd h hJ⟩
  choose u hu_Icc hu_lt using h_pick_hi
  choose v hv_Icc hv_lt using h_pick_lo
  let πHi := retagUnitPartition π₀ u fun J _ ↦ hu_Icc J
  let πLo := retagUnitPartition π₀ v fun J _ ↦ hv_Icc J
  have hVolJ (J : BoxIntegral.Box (Fin 1)) :
      (MeasureTheory.volume : MeasureTheory.Measure (Fin 1 → ℝ)).real (J : Set (Fin 1 → ℝ)) =
        J.upper 0 - J.lower 0 := by
    rw [MeasureTheory.measureReal_def, J.volume_apply', Fin.prod_univ_one]
  have hSumVol : ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) = 1 := by
    calc
      ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0)
        = ∑ J ∈ π₀.boxes, (MeasureTheory.volume : MeasureTheory.Measure (Fin 1 → ℝ)).real
            (J : Set (Fin 1 → ℝ)) := Finset.sum_congr rfl fun J _ ↦ (hVolJ J).symm
      _ = (MeasureTheory.volume : MeasureTheory.Measure (Fin 1 → ℝ)).real
            (I : Set (Fin 1 → ℝ)) := by
          rw [← π₀.toPrepartition.measure_iUnion_toReal MeasureTheory.volume, hπ₀p.iUnion_eq]
      _ = 1 := by rw [hVolJ I]; simp [I]
  have hDist :
      BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume πHi -
        BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume πLo ≤
        ε / 2 := by
    have h1 := hr 0 πHi
      (retagUnitPartition_memBaseSet hδ hr₀_eq hπ₀_base.isSubordinate _) hπ₀p
    have h2 := hr 0 πLo
      (retagUnitPartition_memBaseSet hδ hr₀_eq hπ₀_base.isSubordinate _) hπ₀p
    have htri := dist_triangle_right
      (BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume πHi)
      (BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume πLo) Y
    rw [Real.dist_eq] at htri
    linarith [le_abs_self
      (BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume πHi -
        BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume πLo),
      show 2 * η = ε / 2 by dsimp only [η]; ring]
  have hDiffEq : ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (f (u J 0) - f (v J 0)) =
      BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume πHi -
        BoxIntegral.integralSum (fun x ↦ f (x 0)) BoxIntegral.BoxAdditiveMap.volume πLo := by
    simp only [BoxIntegral.integralSum, πHi, πLo, retagUnitPartition,
      BoxIntegral.BoxAdditiveMap.volume, BoxIntegral.BoxAdditiveMap.toSMul_apply,
      MeasureTheory.Measure.toBoxAdditive_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
      ← mul_sub]
    exact Finset.sum_congr rfl fun J hJ ↦ by
      have hmem : J ∈ π₀ := hJ
      simp only [hVolJ J, ite_eq_left hmem]
  have hSumOsc : ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (M J - m J) ≤ ε := by
    calc
      ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (M J - m J)
        ≤ ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (f (u J 0) - f (v J 0) + 2 * η) :=
          Finset.sum_le_sum fun J hJ ↦ mul_le_mul_of_nonneg_left
            (by linarith [hu_lt J hJ, hv_lt J hJ]) (sub_nonneg.mpr (J.lower_lt_upper 0).le)
      _ = ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (f (u J 0) - f (v J 0)) +
            (∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0)) * (2 * η) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ ε / 2 + 1 * (2 * η) := by rw [hDiffEq, hSumVol]; linarith
      _ = ε := by dsimp only [η]; ring
  -- Step 3: Build Darboux step functions on half-open boxes (J.lower 0, J.upper 0].
  have hJ_memIcc (J : BoxIntegral.Box (Fin 1)) (hJ : J ∈ π₀) {x : ℝ}
      (hx : x ∈ Set.Icc (J.lower 0) (J.upper 0)) : x ∈ Set.Icc (0 : ℝ) 1 :=
    TauCeti.BoxIntegral.mem_Icc_intervalBox.mp
      (BoxIntegral.Box.le_iff_Icc.mp (π₀.le_of_mem' J hJ)
        ⟨fun i ↦ Fin.eq_zero i ▸ hx.1, fun i ↦ Fin.eq_zero i ▸ hx.2⟩)
  have hJ_bddAbove (J : BoxIntegral.Box (Fin 1)) (hJ : J ∈ π₀) :
      BddAbove (f '' Set.Icc (J.lower 0) (J.upper 0)) :=
    ⟨C, by rintro _ ⟨x, hx, rfl⟩; exact (le_abs_self _).trans (hC x (hJ_memIcc J hJ hx))⟩
  have hJ_bddBelow (J : BoxIntegral.Box (Fin 1)) (hJ : J ∈ π₀) :
      BddBelow (f '' Set.Icc (J.lower 0) (J.upper 0)) :=
    ⟨-C, by rintro _ ⟨x, hx, rfl⟩; linarith [neg_abs_le (f x), hC x (hJ_memIcc J hJ hx)]⟩
  let sLo : ℝ → ℝ :=
    fun x ↦ ∑ J ∈ π₀.boxes, Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ m J) x
  let sHi : ℝ → ℝ :=
    fun x ↦ ∑ J ∈ π₀.boxes, Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ M J) x
  have hDisjVal {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
      ∃ J₀ ∈ π₀.boxes, x ∈ Set.Ioc (J₀.lower 0) (J₀.upper 0) ∧ sLo x = m J₀ ∧ sHi x = M J₀ := by
    have hxI : (fun _ : Fin 1 ↦ x) ∈ (I : Set (Fin 1 → ℝ)) :=
      TauCeti.BoxIntegral.mem_intervalBox.mpr hx
    rw [← hπ₀p.iUnion_eq, BoxIntegral.Prepartition.mem_iUnion] at hxI
    obtain ⟨J₀, hJ₀, hxJ₀⟩ := hxI
    have hdisj (J : BoxIntegral.Box (Fin 1)) (hJ : J ∈ π₀.boxes) (hne : J ≠ J₀) :
        x ∉ Set.Ioc (J.lower 0) (J.upper 0) := fun hxJ ↦
      Set.disjoint_left.mp (π₀.pairwiseDisjoint hJ hJ₀ hne)
        (fun i ↦ Fin.eq_zero i ▸ hxJ) hxJ₀
    have hstep (c : BoxIntegral.Box (Fin 1) → ℝ) :
        (∑ J ∈ π₀.boxes, Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ c J) x) =
          c J₀ := by
      rw [Finset.sum_eq_single J₀
        (fun J hJ hne ↦ Set.indicator_of_notMem (hdisj J hJ hne) _) (fun h ↦ absurd hJ₀ h)]
      exact Set.indicator_of_mem (hxJ₀ 0) _
    exact ⟨J₀, hJ₀, hxJ₀ 0, hstep m, hstep M⟩
  have hBracket : ∀ x ∈ Set.Ioc (0 : ℝ) 1, sLo x ≤ f x ∧ f x ≤ sHi x := fun x hx ↦ by
    obtain ⟨J₀, hJ₀, hxJ₀, hLo, hHi⟩ := hDisjVal hx
    rw [hLo, hHi]
    exact ⟨csInf_le (hJ_bddBelow J₀ hJ₀) ⟨x, Set.Ioc_subset_Icc_self hxJ₀, rfl⟩,
      le_csSup (hJ_bddAbove J₀ hJ₀) ⟨x, Set.Ioc_subset_Icc_self hxJ₀, rfl⟩⟩
  -- Step 4: Verify Lebesgue interval integrability and upper/lower integral bounds.
  have hIntIndGlob (J : BoxIntegral.Box (Fin 1)) (c : ℝ) :
      MeasureTheory.Integrable
        (Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ c))
        MeasureTheory.volume := by
    have hfin : MeasureTheory.volume (Set.Ioc (J.lower 0) (J.upper 0)) < ⊤ := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    exact (MeasureTheory.integrableOn_const (C := c) (hs := hfin.ne)).integrable_indicator
      measurableSet_Ioc
  have hIntLo : IntervalIntegrable sLo MeasureTheory.volume 0 1 :=
    (MeasureTheory.integrable_finsetSum π₀.boxes fun J _ ↦ hIntIndGlob J (m J)).intervalIntegrable
  have hIntHi : IntervalIntegrable sHi MeasureTheory.volume 0 1 :=
    (MeasureTheory.integrable_finsetSum π₀.boxes fun J _ ↦ hIntIndGlob J (M J)).intervalIntegrable
  have hIntIndVal (c : BoxIntegral.Box (Fin 1) → ℝ) :
      ∫ x in (0 : ℝ)..1,
          (∑ J ∈ π₀.boxes, Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ c J) x) =
        ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * c J := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_finsetSum π₀.boxes fun J _ ↦ (hIntIndGlob J (c J)).integrableOn]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    have hsub : Set.Ioc (J.lower 0) (J.upper 0) ⊆ Set.Ioc (0 : ℝ) 1 := fun x hx ↦
      TauCeti.BoxIntegral.mem_intervalBox.mp (π₀.le_of_mem' J hJ (fun i ↦ Fin.eq_zero i ▸ hx))
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right hsub, MeasureTheory.setIntegral_const, smul_eq_mul,
      MeasureTheory.measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (J.lower_lt_upper 0).le)]
  have hIntDiff : ∫ x in (0 : ℝ)..1, (sHi x - sLo x) ≤ ε := by
    rw [intervalIntegral.integral_sub hIntHi hIntLo, hIntIndVal M, hIntIndVal m,
      ← Finset.sum_sub_distrib]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun J _ ↦ by ring)) hSumOsc
  have hLo_le : ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * m J ≤ ∫ x in (0 : ℝ)..1, f x := by
    rw [← hIntIndVal m, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.setIntegral_mono_on hIntLo.1 (hf.intervalIntegrable zero_le_one).1
      measurableSet_Ioc fun x hx ↦ (hBracket x hx).1
  have hHi_ge : ∫ x in (0 : ℝ)..1, f x ≤ ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * M J := by
    rw [← hIntIndVal M, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.setIntegral_mono_on (hf.intervalIntegrable zero_le_one).1 hIntHi.1
      measurableSet_Ioc fun x hx ↦ (hBracket x hx).2
  exact ⟨π₀, m, M, hπ₀p, hBracket, hIntDiff, ⟨hLo_le, hHi_ge⟩, hSumOsc⟩

/-! ### Cesàro convergence for Riemann-integrable observables -/

/-- General Cesàro convergence modulo one for Riemann-integrable observables on $[0, 1]$: if
$s : \mathbb{N} \to \mathbb{R}$ is equidistributed modulo $1$ and $f : \mathbb{R} \to \mathbb{R}$
is Riemann integrable on $[0, 1]$, then
$M^{-1} \sum_{n=1}^M f(\{s_n\}) \to \int_0^1 f(u)\,du$ as $M \to \infty$. -/
theorem tendsto_cesaro_of_isEquidistributedModOne_of_isRiemannIntegrableOn {s : ℕ → ℝ}
    (hs : IsEquidistributedModOne s) {f : ℝ → ℝ}
    (hf : MeasureTheory.IsRiemannIntegrableOn f 0 1) :
    Filter.Tendsto
      (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, f (Int.fract (s n)))
      Filter.atTop (nhds (∫ u in (0 : ℝ)..1, f u)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Bracket f on (0, 1] by Darboux box step functions at oscillation tolerance ε / 2.
  obtain ⟨π₀, m, Mbox, _, hBracket, _, ⟨hLo_le, hHi_ge⟩, hSumOsc⟩ :=
    exists_darboux_box_step_sandwich hf (ε := ε / 2) (half_pos hε)
  let sLo : ℝ → ℝ := fun x ↦
    ∑ J ∈ π₀.boxes, Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ m J) x
  let sHi : ℝ → ℝ := fun x ↦
    ∑ J ∈ π₀.boxes, Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ Mbox J) x
  let SLo : ℝ := ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * m J
  let SHi : ℝ := ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * Mbox J
  let avgF : ℕ → ℝ := fun N ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (Int.fract (s n))
  let avgLo : ℕ → ℝ := fun N ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, sLo (Int.fract (s n))
  let avgHi : ℕ → ℝ := fun N ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, sHi (Int.fract (s n))
  let err0 : ℕ → ℝ := fun N ↦
    |f 0| * ((((Finset.Icc 1 N).filter fun n ↦ Int.fract (s n) = 0).card : ℝ) / (N : ℝ))
  -- Step 2: Compute Cesàro limits of step functions and the vanishing boundary term at 0.
  have hStepAvg (c : BoxIntegral.Box (Fin 1) → ℝ) (N : ℕ) :
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          (∑ J ∈ π₀.boxes, Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ c J)
            (Int.fract (s n))) =
        ∑ J ∈ π₀.boxes, c J *
          ((((Finset.Icc 1 N).filter fun n ↦
            J.lower 0 < Int.fract (s n) ∧ Int.fract (s n) ≤ J.upper 0).card : ℝ) / (N : ℝ)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hsum : (∑ n ∈ Finset.Icc 1 N,
        Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ c J) (Int.fract (s n))) =
        c J * (((Finset.Icc 1 N).filter fun n ↦
          J.lower 0 < Int.fract (s n) ∧ Int.fract (s n) ≤ J.upper 0).card : ℝ) := by
      simp_rw [Set.indicator_apply, Set.mem_Ioc]
      rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero,
        mul_comm]
    rw [hsum]
    ring
  have hLimStep (c : BoxIntegral.Box (Fin 1) → ℝ) :
      Filter.Tendsto
        (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          (∑ J ∈ π₀.boxes, Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ c J)
            (Int.fract (s n))))
        Filter.atTop (nhds (∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * c J)) := by
    simp_rw [hStepAvg c, mul_comm (_ - _) (c _)]
    refine tendsto_finsetSum π₀.boxes fun J hJ ↦ ?_
    have hleI := BoxIntegral.Box.le_iff_bounds.mp (π₀.le_of_mem' J hJ)
    have h0a : (0 : ℝ) ≤ J.lower 0 := by
      simpa only [TauCeti.BoxIntegral.intervalBox_lower] using hleI.1 0
    have hab : J.lower 0 < J.upper 0 := J.lower_lt_upper 0
    have hb1 : J.upper 0 ≤ 1 := by
      simpa only [TauCeti.BoxIntegral.intervalBox_upper] using hleI.2 0
    exact (hs.tendsto_card_fract_Ioc h0a hab hb1).const_mul (c J)
  have h0_lim : Filter.Tendsto err0 Filter.atTop (nhds 0) := by
    simpa only [err0, mul_zero] using (hs.tendsto_card_fract_eq_zero 0).const_mul |f 0|
  have hLimLo : Filter.Tendsto (fun N : ℕ ↦ avgLo N - err0 N) Filter.atTop (nhds SLo) := by
    dsimp only [avgLo, sLo, err0, SLo]
    have hsub := (hLimStep m).sub h0_lim
    rw [sub_zero] at hsub
    exact hsub
  have hLimHi : Filter.Tendsto (fun N : ℕ ↦ avgHi N + err0 N) Filter.atTop (nhds SHi) := by
    dsimp only [avgHi, sHi, err0, SHi]
    have hadd := (hLimStep Mbox).add h0_lim
    rw [add_zero] at hadd
    exact hadd
  -- Step 3: Sandwich avgF between the corrected lower and upper step-function averages.
  have hSandwich (N : ℕ) : avgLo N - err0 N ≤ avgF N ∧ avgF N ≤ avgHi N + err0 N := by
    have hstep0 (c : BoxIntegral.Box (Fin 1) → ℝ) :
        (∑ J ∈ π₀.boxes, Set.indicator (Set.Ioc (J.lower 0) (J.upper 0)) (fun _ ↦ c J) 0) =
          0 :=
      Finset.sum_eq_zero fun J hJ ↦ Set.indicator_of_notMem (fun hx ↦ by
        have h0a : (0 : ℝ) ≤ J.lower 0 := by
          simpa only [TauCeti.BoxIntegral.intervalBox_lower] using
            (BoxIntegral.Box.le_iff_bounds.mp (π₀.le_of_mem' J hJ)).1 0
        linarith [hx.1]) _
    have hsLo0 : sLo 0 = 0 := hstep0 m
    have hsHi0 : sHi 0 = 0 := hstep0 Mbox
    have herrEq : err0 N =
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (if Int.fract (s n) = 0 then |f 0| else 0) := by
      dsimp only [err0]
      rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
      ring
    have hptLo (n : ℕ) :
        sLo (Int.fract (s n)) - (if Int.fract (s n) = 0 then |f 0| else 0) ≤
          f (Int.fract (s n)) := by
      by_cases h0 : Int.fract (s n) = 0
      · simp only [h0, ↓reduceIte, hsLo0, zero_sub]
        exact neg_abs_le (f 0)
      · have hpos : 0 < Int.fract (s n) := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h0)
        have hmem : Int.fract (s n) ∈ Set.Ioc (0 : ℝ) 1 := ⟨hpos, (Int.fract_lt_one _).le⟩
        simp only [h0, ↓reduceIte, sub_zero]
        exact (hBracket (Int.fract (s n)) hmem).1
    have hptHi (n : ℕ) :
        f (Int.fract (s n)) ≤
          sHi (Int.fract (s n)) + (if Int.fract (s n) = 0 then |f 0| else 0) := by
      by_cases h0 : Int.fract (s n) = 0
      · simp only [h0, ↓reduceIte, hsHi0, zero_add]
        exact le_abs_self (f 0)
      · have hpos : 0 < Int.fract (s n) := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h0)
        have hmem : Int.fract (s n) ∈ Set.Ioc (0 : ℝ) 1 := ⟨hpos, (Int.fract_lt_one _).le⟩
        simp only [h0, ↓reduceIte, add_zero]
        exact (hBracket (Int.fract (s n)) hmem).2
    have hNnn : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
    refine ⟨?_, ?_⟩
    · dsimp only [avgLo, avgF]
      rw [herrEq, ← mul_sub, ← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hptLo n) hNnn
    · dsimp only [avgHi, avgF]
      rw [herrEq, ← mul_add, ← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hptHi n) hNnn
  -- Step 4: Combine eventual ε / 2 convergence of outer averages with SHi - SLo ≤ ε / 2.
  have hevLo : ∀ᶠ N : ℕ in Filter.atTop, |(avgLo N - err0 N) - SLo| < ε / 2 := by
    filter_upwards [Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp hLimLo (ε / 2) (half_pos hε))] with N hN
    simpa only [Real.dist_eq] using hN
  have hevHi : ∀ᶠ N : ℕ in Filter.atTop, |(avgHi N + err0 N) - SHi| < ε / 2 := by
    filter_upwards [Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp hLimHi (ε / 2) (half_pos hε))] with N hN
    simpa only [Real.dist_eq] using hN
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hevLo.and hevHi)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rcases hN₀ N hN with ⟨hNLo, hNHi⟩
  have hDiffOsc : SHi - SLo ≤ ε / 2 := by
    dsimp only [SLo, SHi]
    rw [← Finset.sum_sub_distrib]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun J _ ↦ by ring)) hSumOsc
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(abs_lt.mp hNLo).1, (hSandwich N).1, hHi_ge, hDiffOsc],
    by linarith [(abs_lt.mp hNHi).2, (hSandwich N).2, hLo_le, hDiffOsc]⟩

/-- Cesàro convergence for $1$-periodic real Riemann-integrable observables along an
equidistributed sequence modulo $1$. -/
theorem tendsto_cesaro_of_isEquidistributedModOne_of_isRiemannIntegrableOn_of_periodic
    {s : ℕ → ℝ} (hs : IsEquidistributedModOne s) {f : ℝ → ℝ}
    (hf : MeasureTheory.IsRiemannIntegrableOn f 0 1) (hper : Function.Periodic f 1) :
    Filter.Tendsto
      (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, f (s n))
      Filter.atTop (nhds (∫ u in (0 : ℝ)..1, f u)) := by
  have hEq (n : ℕ) : f (s n) = f (Int.fract (s n)) := by
    conv_lhs => rw [← Int.fract_add_floor (s n)]
    simpa only [zsmul_eq_mul, mul_one] using hper.zsmul ⌊s n⌋ (Int.fract (s n))
  simp_rw [hEq]
  exact tendsto_cesaro_of_isEquidistributedModOne_of_isRiemannIntegrableOn hs hf

/-- General Cesàro convergence modulo one for complex Riemann-integrable observables on
$[0, 1]$. -/
theorem tendsto_cesaro_of_isEquidistributedModOne_of_isRiemannIntegrableOn_complex
    {s : ℕ → ℝ} (hs : IsEquidistributedModOne s) {f : ℝ → ℂ}
    (hf : MeasureTheory.IsRiemannIntegrableOnComplex f 0 1) :
    Filter.Tendsto
      (fun M : ℕ ↦ (M : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, f (Int.fract (s n)))
      Filter.atTop (nhds (∫ u in (0 : ℝ)..1, f u)) := by
  have hre : Filter.Tendsto
      (fun M : ℕ ↦ ((M : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, f (Int.fract (s n))).re)
      Filter.atTop (nhds (∫ u in (0 : ℝ)..1, f u).re) := by
    rw [hf.integral_re zero_le_one]
    have hEq (M : ℕ) :
        ((M : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, f (Int.fract (s n))).re =
          (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, (f (Int.fract (s n))).re := by
      simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    simp_rw [hEq]
    exact tendsto_cesaro_of_isEquidistributedModOne_of_isRiemannIntegrableOn hs hf.re
  have him : Filter.Tendsto
      (fun M : ℕ ↦ ((M : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, f (Int.fract (s n))).im)
      Filter.atTop (nhds (∫ u in (0 : ℝ)..1, f u).im) := by
    rw [hf.integral_im zero_le_one]
    have hEq (M : ℕ) :
        ((M : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, f (Int.fract (s n))).im =
          (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, (f (Int.fract (s n))).im := by
      simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]
    simp_rw [hEq]
    exact tendsto_cesaro_of_isEquidistributedModOne_of_isRiemannIntegrableOn hs hf.im
  have hsum : Filter.Tendsto
      (fun M : ℕ ↦
        (((M : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, f (Int.fract (s n))).re : ℂ) +
          (((M : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, f (Int.fract (s n))).im : ℂ) * Complex.I)
      Filter.atTop
      (nhds (((∫ u in (0 : ℝ)..1, f u).re : ℂ) +
        ((∫ u in (0 : ℝ)..1, f u).im : ℂ) * Complex.I)) :=
    hre.ofReal.add (him.ofReal.mul_const Complex.I)
  simpa only [Complex.re_add_im] using hsum

/-- Cesàro convergence for $1$-periodic complex Riemann-integrable observables along an
equidistributed sequence modulo $1$. -/
theorem tendsto_cesaro_of_isEquidistributedModOne_of_isRiemannIntegrableOn_complex_of_periodic
    {s : ℕ → ℝ} (hs : IsEquidistributedModOne s) {f : ℝ → ℂ}
    (hf : MeasureTheory.IsRiemannIntegrableOnComplex f 0 1) (hper : Function.Periodic f 1) :
    Filter.Tendsto
      (fun M : ℕ ↦ (M : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, f (s n))
      Filter.atTop (nhds (∫ u in (0 : ℝ)..1, f u)) := by
  have hEq (n : ℕ) : f (s n) = f (Int.fract (s n)) := by
    conv_lhs => rw [← Int.fract_add_floor (s n)]
    simpa only [zsmul_eq_mul, mul_one] using hper.zsmul ⌊s n⌋ (Int.fract (s n))
  simp_rw [hEq]
  exact tendsto_cesaro_of_isEquidistributedModOne_of_isRiemannIntegrableOn_complex hs hf

/-- Cesàro convergence along irrational rotations $n\alpha$ for real Riemann-integrable
observables on $[0, 1]$. -/
theorem tendsto_cesaro_irrational_mul_of_isRiemannIntegrableOn {α : ℝ} (hα : Irrational α)
    {f : ℝ → ℝ} (hf : MeasureTheory.IsRiemannIntegrableOn f 0 1) :
    Filter.Tendsto
      (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, f (Int.fract ((n : ℝ) * α)))
      Filter.atTop (nhds (∫ u in (0 : ℝ)..1, f u)) :=
  tendsto_cesaro_of_isEquidistributedModOne_of_isRiemannIntegrableOn
    ((isEquidistributedModOne_nat_mul_iff α).mpr hα) hf

/-- Cesàro convergence along irrational rotations $n\alpha$ for $1$-periodic real
Riemann-integrable observables. -/
theorem tendsto_cesaro_irrational_mul_of_isRiemannIntegrableOn_of_periodic {α : ℝ}
    (hα : Irrational α) {f : ℝ → ℝ} (hf : MeasureTheory.IsRiemannIntegrableOn f 0 1)
    (hper : Function.Periodic f 1) :
    Filter.Tendsto
      (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, f ((n : ℝ) * α))
      Filter.atTop (nhds (∫ u in (0 : ℝ)..1, f u)) :=
  tendsto_cesaro_of_isEquidistributedModOne_of_isRiemannIntegrableOn_of_periodic
    ((isEquidistributedModOne_nat_mul_iff α).mpr hα) hf hper

/-- Cesàro convergence along irrational rotations $n\alpha$ for complex Riemann-integrable
observables on $[0, 1]$. -/
theorem tendsto_cesaro_irrational_mul_of_isRiemannIntegrableOn_complex {α : ℝ}
    (hα : Irrational α) {f : ℝ → ℂ} (hf : MeasureTheory.IsRiemannIntegrableOnComplex f 0 1) :
    Filter.Tendsto
      (fun M : ℕ ↦ (M : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, f (Int.fract ((n : ℝ) * α)))
      Filter.atTop (nhds (∫ u in (0 : ℝ)..1, f u)) :=
  tendsto_cesaro_of_isEquidistributedModOne_of_isRiemannIntegrableOn_complex
    ((isEquidistributedModOne_nat_mul_iff α).mpr hα) hf

/-- Cesàro convergence along irrational rotations $n\alpha$ for $1$-periodic complex
Riemann-integrable observables. -/
theorem tendsto_cesaro_irrational_mul_of_isRiemannIntegrableOn_complex_of_periodic {α : ℝ}
    (hα : Irrational α) {f : ℝ → ℂ} (hf : MeasureTheory.IsRiemannIntegrableOnComplex f 0 1)
    (hper : Function.Periodic f 1) :
    Filter.Tendsto
      (fun M : ℕ ↦ (M : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, f ((n : ℝ) * α))
      Filter.atTop (nhds (∫ u in (0 : ℝ)..1, f u)) :=
  tendsto_cesaro_of_isEquidistributedModOne_of_isRiemannIntegrableOn_complex_of_periodic
    ((isEquidistributedModOne_nat_mul_iff α).mpr hα) hf hper

/-- The interval integral of `Set.indicator (Set.Ico a b) 1` on `[0, 1]` equals `b - a` whenever
`0 ≤ a ≤ b ≤ 1`. -/
theorem integral_indicator_Ico_zero_one {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ u in (0 : ℝ)..1, Set.indicator (Set.Ico a b) (fun _ ↦ (1 : ℝ)) u = b - a := by
  have hint_eq :
      ∫ u in (0 : ℝ)..1, Set.indicator (Set.Ico a b) (fun _ ↦ (1 : ℝ)) u =
        ∫ u in (0 : ℝ)..1, Set.indicator (Set.Ioc a b) (fun _ ↦ (1 : ℝ)) u := by
    refine intervalIntegral.integral_congr_ae ?_
    have hnull : MeasureTheory.volume ({a, b} : Set ℝ) = 0 :=
      (Set.toFinite ({a, b} : Set ℝ)).countable.measure_zero MeasureTheory.volume
    have hae : ∀ᵐ x ∂MeasureTheory.volume, x ≠ a ∧ x ≠ b := by
      rw [MeasureTheory.ae_iff]
      refine MeasureTheory.measure_mono_null (fun x hx ↦ ?_) hnull
      rw [Set.mem_ofPred_eq, not_and_or, not_ne_iff, not_ne_iff] at hx
      rcases hx with rfl | rfl <;> simp
    refine hae.mono fun x ⟨hxa, hxb⟩ _ ↦ ?_
    by_cases h1 : a < x <;> by_cases h2 : x < b
    · simp [Set.indicator_of_mem, h1.le, h2, h1, h2.le]
    · have hxge : b < x := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hxb)
      simp [Set.indicator_of_notMem, not_lt.mpr hxge.le, not_le.mpr hxge]
    · have hxlt : x < a := lt_of_le_of_ne (not_lt.mp h1) hxa
      simp [Set.indicator_of_notMem, not_le.mpr hxlt, not_lt.mpr hxlt.le]
    · have hxlt : x < a := lt_of_le_of_ne (not_lt.mp h1) hxa
      simp [Set.indicator_of_notMem, not_le.mpr hxlt, not_lt.mpr hxlt.le]
  have hsub : Set.Ioc a b ⊆ Set.Ioc (0 : ℝ) 1 := fun x hx ↦ ⟨lt_of_le_of_lt ha hx.1, hx.2.trans hb⟩
  rw [hint_eq, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_self_of_subset_right hsub, MeasureTheory.setIntegral_const, smul_eq_mul,
    MeasureTheory.measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    mul_one]

/-- Characterization of equidistribution modulo $1$ by Cesàro convergence of all real
Riemann-integrable observables on $[0, 1]$. -/
theorem isEquidistributedModOne_iff_forall_isRiemannIntegrableOn (s : ℕ → ℝ) :
    IsEquidistributedModOne s ↔
      ∀ f : ℝ → ℝ, MeasureTheory.IsRiemannIntegrableOn f 0 1 →
        Filter.Tendsto
          (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, f (Int.fract (s n)))
          Filter.atTop (nhds (∫ u in (0 : ℝ)..1, f u)) := by
  refine ⟨fun hs f hf ↦ tendsto_cesaro_of_isEquidistributedModOne_of_isRiemannIntegrableOn hs hf,
    fun hall ↦ (isEquidistributedModOne_iff_Ico s).mpr fun a b ha hab hb ↦ ?_⟩
  let χ : ℝ → ℝ := Set.indicator (Set.Ico a b) (fun _ ↦ (1 : ℝ))
  have hlim := hall χ (MeasureTheory.isRiemannIntegrableOn_indicator_Ico a b 0 1)
  rw [integral_indicator_Ico_zero_one ha hab.le hb] at hlim
  have hEq (M : ℕ) :
      (((Finset.Icc 1 M).filter fun n ↦
          a ≤ Int.fract (s n) ∧ Int.fract (s n) < b).card : ℝ) / (M : ℝ) =
        (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, χ (Int.fract (s n)) := by
    have hsum : ∑ n ∈ Finset.Icc 1 M, χ (Int.fract (s n)) =
        (((Finset.Icc 1 M).filter fun n ↦
          a ≤ Int.fract (s n) ∧ Int.fract (s n) < b).card : ℝ) := by
      simp_rw [χ, Set.indicator_apply, Set.mem_Ico]
      rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero, mul_one]
    rw [hsum, div_eq_inv_mul]
  simpa only [hEq] using hlim

/-- Characterization of equidistribution modulo $1$ by Cesàro convergence of all complex
Riemann-integrable observables on $[0, 1]$. -/
theorem isEquidistributedModOne_iff_forall_isRiemannIntegrableOnComplex (s : ℕ → ℝ) :
    IsEquidistributedModOne s ↔
      ∀ f : ℝ → ℂ, MeasureTheory.IsRiemannIntegrableOnComplex f 0 1 →
        Filter.Tendsto
          (fun M : ℕ ↦ (M : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, f (Int.fract (s n)))
          Filter.atTop (nhds (∫ u in (0 : ℝ)..1, f u)) := by
  refine ⟨fun hs f hf ↦
      tendsto_cesaro_of_isEquidistributedModOne_of_isRiemannIntegrableOn_complex hs hf,
    fun hall ↦ (isEquidistributedModOne_iff_forall_isRiemannIntegrableOn s).mpr fun f hf ↦ ?_⟩
  have hC := hall (fun x ↦ (f x : ℂ)) hf.ofReal
  have hre : Filter.Tendsto
      (fun M : ℕ ↦ ((M : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, ((f (Int.fract (s n)) : ℝ) : ℂ)).re)
      Filter.atTop (nhds (∫ u in (0 : ℝ)..1, (f u : ℂ)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hC
  rw [hf.ofReal.integral_re zero_le_one] at hre
  have hEq (M : ℕ) :
      ((M : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, ((f (Int.fract (s n)) : ℝ) : ℂ)).re =
        (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, f (Int.fract (s n)) := by
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  simpa only [hEq, Complex.ofReal_re] using hre

/-! ### Positive step-function witness and sharpness counterexample -/

/-- Positive step-function witness: the Cesàro averages of `Set.indicator (Set.Ico 0 (1 / 2)) 1`
along `n * √2` converge to `1 / 2`. -/
theorem tendsto_cesaro_sqrt_two_indicator_Ico_half :
    Filter.Tendsto
      (fun M : ℕ ↦
        (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M,
          Set.indicator (Set.Ico (0 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ))
            (Int.fract ((n : ℝ) * √2)))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have h := tendsto_cesaro_irrational_mul_of_isRiemannIntegrableOn irrational_sqrt_two
    (MeasureTheory.isRiemannIntegrableOn_indicator_Ico 0 (1 / 2) 0 1)
  rwa [integral_indicator_Ico_zero_one le_rfl (by norm_num) (by norm_num), sub_zero] at h

/-- The fractional-part orbit `{Int.fract (n * √2) : n ≥ 1} ⊆ [0, 1)`. -/
@[expose] def sqrtTwoFractOrbit : Set ℝ :=
  {y : ℝ | ∃ n : ℕ, 1 ≤ n ∧ Int.fract ((n : ℝ) * √2) = y}

/-- Definitional equality for `Real.sqrtTwoFractOrbit`. -/
theorem sqrtTwoFractOrbit_def :
    sqrtTwoFractOrbit = {y : ℝ | ∃ n : ℕ, 1 ≤ n ∧ Int.fract ((n : ℝ) * √2) = y} :=
  rfl

/-- Indicator function of `Real.sqrtTwoFractOrbit`, equal to `1` on `{Int.fract (n * √2) : n ≥ 1}`
and `0` elsewhere. -/
@[expose] noncomputable def sqrtTwoFractOrbitIndicator : ℝ → ℝ :=
  Set.indicator sqrtTwoFractOrbit (fun _ ↦ (1 : ℝ))

/-- Definitional equality for `Real.sqrtTwoFractOrbitIndicator`. -/
theorem sqrtTwoFractOrbitIndicator_def :
    sqrtTwoFractOrbitIndicator = Set.indicator sqrtTwoFractOrbit (fun _ ↦ (1 : ℝ)) :=
  rfl

/-- `Real.sqrtTwoFractOrbitIndicator` is everywhere nonnegative. -/
theorem sqrtTwoFractOrbitIndicator_nonneg (x : ℝ) : 0 ≤ sqrtTwoFractOrbitIndicator x := by
  classical
  rw [sqrtTwoFractOrbitIndicator_def, Set.indicator_apply]
  split_ifs <;> norm_num

/-- `Real.sqrtTwoFractOrbitIndicator` is everywhere bounded above by `1`. -/
theorem sqrtTwoFractOrbitIndicator_le_one (x : ℝ) : sqrtTwoFractOrbitIndicator x ≤ 1 := by
  classical
  rw [sqrtTwoFractOrbitIndicator_def, Set.indicator_apply]
  split_ifs <;> norm_num

/-- `Real.sqrtTwoFractOrbitIndicator` vanishes Lebesgue almost everywhere on `ℝ`. -/
theorem sqrtTwoFractOrbitIndicator_ae_eq_zero :
    sqrtTwoFractOrbitIndicator =ᵐ[MeasureTheory.volume] (0 : ℝ → ℝ) := by
  have hsub : sqrtTwoFractOrbit ⊆ Set.range (fun n : ℕ ↦ Int.fract ((n : ℝ) * √2)) := by
    rintro y ⟨n, _, rfl⟩
    exact ⟨n, rfl⟩
  have hnull : MeasureTheory.volume sqrtTwoFractOrbit = 0 :=
    ((Set.countable_range _).mono hsub).measure_zero MeasureTheory.volume
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
  refine MeasureTheory.measure_mono_null (fun x hx ↦ ?_) hnull
  rw [Set.mem_ofPred_eq, sqrtTwoFractOrbitIndicator_def] at hx
  exact (Set.indicator_apply_ne_zero.mp hx).1

/-- `Real.sqrtTwoFractOrbitIndicator` is Lebesgue integrable on `ℝ`. -/
theorem integrable_sqrtTwoFractOrbitIndicator :
    MeasureTheory.Integrable sqrtTwoFractOrbitIndicator MeasureTheory.volume :=
  (MeasureTheory.integrable_zero ℝ ℝ MeasureTheory.volume).congr
    sqrtTwoFractOrbitIndicator_ae_eq_zero.symm

/-- `Real.sqrtTwoFractOrbitIndicator` is Lebesgue interval integrable on `[0, 1]`. -/
theorem intervalIntegrable_sqrtTwoFractOrbitIndicator :
    IntervalIntegrable sqrtTwoFractOrbitIndicator MeasureTheory.volume 0 1 :=
  integrable_sqrtTwoFractOrbitIndicator.intervalIntegrable

/-- The Lebesgue interval integral of `Real.sqrtTwoFractOrbitIndicator` on `[0, 1]` is `0`. -/
theorem intervalIntegral_sqrtTwoFractOrbitIndicator :
    ∫ u in (0 : ℝ)..1, sqrtTwoFractOrbitIndicator u = 0 := by
  exact (intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ))
    (sqrtTwoFractOrbitIndicator_ae_eq_zero.mono fun _ hx _ ↦ hx)).trans
    intervalIntegral.integral_zero

/-- Every positive Cesàro mean of `Real.sqrtTwoFractOrbitIndicator` along `n * √2` equals `1`. -/
theorem cesaro_avg_sqrtTwoFractOrbitIndicator_eq_one {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, sqrtTwoFractOrbitIndicator (Int.fract ((n : ℝ) * √2)) =
      1 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 M) :
      sqrtTwoFractOrbitIndicator (Int.fract ((n : ℝ) * √2)) = 1 := by
    rw [sqrtTwoFractOrbitIndicator_def]
    exact Set.indicator_of_mem (Set.mem_ofPred_eq.mpr ⟨n, (Finset.mem_Icc.mp hn).1, rfl⟩) _
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
    show M + 1 - 1 = M by omega, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hM0]

/-- The Cesàro means of `Real.sqrtTwoFractOrbitIndicator` along `n * √2` converge to `1`. -/
theorem tendsto_cesaro_sqrtTwoFractOrbitIndicator :
    Filter.Tendsto
      (fun M : ℕ ↦
        (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M,
          sqrtTwoFractOrbitIndicator (Int.fract ((n : ℝ) * √2)))
      Filter.atTop (nhds (1 : ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  exact (cesaro_avg_sqrtTwoFractOrbitIndicator_eq_one hM).symm

/-- Sharpness counterexample: the Cesàro means of the bounded, almost-everywhere-zero function
`Real.sqrtTwoFractOrbitIndicator` along `n * √2` fail to converge to its Lebesgue integral `0`. -/
theorem not_tendsto_cesaro_sqrtTwoFractOrbitIndicator_integral :
    ¬ Filter.Tendsto
      (fun M : ℕ ↦
        (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M,
          sqrtTwoFractOrbitIndicator (Int.fract ((n : ℝ) * √2)))
      Filter.atTop (nhds (∫ u in (0 : ℝ)..1, sqrtTwoFractOrbitIndicator u)) := by
  rw [intervalIntegral_sqrtTwoFractOrbitIndicator]
  intro h0
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_cesaro_sqrtTwoFractOrbitIndicator h0
  norm_num at h10

/-- Sharpness obstruction: `Real.sqrtTwoFractOrbitIndicator` is not Riemann integrable on
`[0, 1]`, even though it is bounded in `[0, 1]` and Lebesgue integrable with zero integral. -/
theorem not_isRiemannIntegrableOn_sqrtTwoFractOrbitIndicator :
    ¬ MeasureTheory.IsRiemannIntegrableOn sqrtTwoFractOrbitIndicator 0 1 := by
  intro hR
  exact not_tendsto_cesaro_sqrtTwoFractOrbitIndicator_integral
    (tendsto_cesaro_irrational_mul_of_isRiemannIntegrableOn irrational_sqrt_two hR)

/-- Existential sharpness package separating Riemann integrability on `[0, 1]` from bounded
Lebesgue integrability in Cesàro convergence along equidistributed sequences. -/
theorem exists_bounded_intervalIntegrable_not_tendsto_cesaro_and_not_isRiemannIntegrableOn :
    ∃ f : ℝ → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ IntervalIntegrable f MeasureTheory.volume 0 1 ∧
      (∫ u in (0 : ℝ)..1, f u = 0) ∧
      ¬ Filter.Tendsto
        (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, f (Int.fract ((n : ℝ) * √2)))
        Filter.atTop (nhds (∫ u in (0 : ℝ)..1, f u)) ∧
      ¬ MeasureTheory.IsRiemannIntegrableOn f 0 1 :=
  ⟨sqrtTwoFractOrbitIndicator,
    fun x ↦ ⟨sqrtTwoFractOrbitIndicator_nonneg x, sqrtTwoFractOrbitIndicator_le_one x⟩,
    intervalIntegrable_sqrtTwoFractOrbitIndicator,
    intervalIntegral_sqrtTwoFractOrbitIndicator,
    not_tendsto_cesaro_sqrtTwoFractOrbitIndicator_integral,
    not_isRiemannIntegrableOn_sqrtTwoFractOrbitIndicator⟩

end Real
