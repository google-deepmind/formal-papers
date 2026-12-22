module

public import PaperLib.Analysis.Holder.MonofractalRegularity
public import PaperLib.Analysis.Holder.WeierstrassSeries
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Strong Uniform Oscillation and Nowhere Differentiability of Weierstrass Series

This module establishes twice-integrated oscillatory cosine decay via the smooth quartic
probability kernel `quarticKernel`, extracts resonant lacunary cosine modes to prove quantitative
two-sided subinterval oscillation bounds and unconditional strong uniform oscillation of the
inhomogeneous Weierstrass cosine series `weierstrassFunction a b φ` for arbitrary real parameters
`0 < 1 / b < a < 1` and arbitrary phase sequences `φ : ℕ → ℝ`, and deduces global
`weierstrassExponent a b`-Hölder regularity on compact intervals together with global nowhere
differentiability on `ℝ`.

## Main declarations

* `Monofractal.abs_integral_mul_cos_le_of_endpoint_zero`, `Monofractal.quarticKernel`,
  `Monofractal.quarticKernel_zero`, `Monofractal.quarticKernel_one`,
  `Monofractal.quarticKernel_nonneg`, `Monofractal.continuous_quarticKernel`,
  `Monofractal.integral_quarticKernel`, `Monofractal.abs_integral_quarticKernel_mul_cos_le`:
  twice-integrated oscillatory cosine decay on `[0, 1]` and the quartic probability kernel
  `χ(s) = 30 * s ^ 2 * (1 - s) ^ 2`.
* `Monofractal.weierstrassLowerConst`, `Monofractal.weierstrassLowerConst_pos`,
  `Monofractal.oscOn_weierstrassFunction_Icc_bounds`,
  `Monofractal.oscOn_weierstrassFunction_bounds`,
  `Monofractal.isStronglyUniformlyOscillatingOn_weierstrassFunction`: explicit lower oscillation
  constant `c(a, b) > 0`, uniform two-sided oscillation bounds, and strong uniform oscillation of
  `weierstrassFunction a b φ`.
* `Monofractal.exists_holderOnWith_weierstrassFunction`,
  `Monofractal.not_differentiableAt_weierstrassFunction`: global Hölder continuity on compact
  intervals with nonempty interior and global nowhere differentiability on `ℝ`.

## References

* Faustin Adiceam, Volodymyr Pavlenkov, Evgeniy Zorin, *Rational Points near Monofractal Curves
  and the Strong Oscillation Principle*, arXiv:2609.16377 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped ENNReal NNReal Topology

namespace Monofractal

/-! ### 1. Twice-integrated cosine decay and the quartic polynomial kernel -/

private lemma one_lt_of_inv_lt_of_lt_one {a b : ℝ} (hb_inv : 0 < 1 / b) (hab : 1 / b < a)
    (ha1 : a < 1) : 1 < b := by
  have hb_pos : 0 < b := one_div_pos.mp hb_inv
  exact (div_lt_one hb_pos).mp (hab.trans ha1)

private lemma one_lt_mul_of_inv_lt {a b : ℝ} (hb_inv : 0 < 1 / b) (hab : 1 / b < a) :
    1 < a * b :=
  (div_lt_iff₀ (one_div_pos.mp hb_inv)).mp hab

private lemma periodic_cos_two_pi :
    Function.Periodic (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) 1 := by
  intro t
  dsimp only
  have h : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
  rw [h, Real.cos_add_two_pi]

private lemma continuous_cos_two_pi : Continuous (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) := by
  fun_prop

private lemma hasDerivAt_sin_div_freq {ω : ℝ} (hω : ω ≠ 0) (θ s : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (2 * Real.pi * ω * t + θ) / (2 * Real.pi * ω))
      (Real.cos (2 * Real.pi * ω * s + θ)) s := by
  have hne : 2 * Real.pi * ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hω
  have hlin : HasDerivAt (fun t ↦ 2 * Real.pi * ω * t + θ) (2 * Real.pi * ω) s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (2 * Real.pi * ω)).add_const θ
  convert (hlin.sin).div_const (2 * Real.pi * ω) using 1
  field_simp [hne]

private lemma hasDerivAt_neg_cos_div_freq {ω : ℝ} (hω : ω ≠ 0) (θ s : ℝ) :
    HasDerivAt (fun t ↦ -Real.cos (2 * Real.pi * ω * t + θ) / (2 * Real.pi * ω))
      (Real.sin (2 * Real.pi * ω * s + θ)) s := by
  have hne : 2 * Real.pi * ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hω
  have hlin : HasDerivAt (fun t ↦ 2 * Real.pi * ω * t + θ) (2 * Real.pi * ω) s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (2 * Real.pi * ω)).add_const θ
  convert ((hlin.cos).neg).div_const (2 * Real.pi * ω) using 1
  field_simp [hne]

/-- Twice-integrated oscillatory cosine decay on `[0, 1]`: if `g` has first and second derivatives
`g'` and `g''` on `[0, 1]` with continuous `g''`, vanishes to first order at `{0, 1}`
(`g 0 = 0`, `g 1 = 0`, `g' 0 = 0`, `g' 1 = 0`), and satisfies `|g'' s| ≤ M` on `[0, 1]`, then for
every nonzero frequency `ω ≠ 0` and phase `θ : ℝ`,
`|∫ s in (0 : ℝ)..1, g s * Real.cos (2 * Real.pi * ω * s + θ)| ≤ M / (2 * Real.pi * ω) ^ 2`. -/
theorem abs_integral_mul_cos_le_of_endpoint_zero {g g' g'' : ℝ → ℝ} {M ω : ℝ}
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' s) s)
    (hg''_cont : ContinuousOn g'' (Set.Icc 0 1))
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) (hg'0 : g' 0 = 0) (hg'1 : g' 1 = 0)
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, |g'' s| ≤ M) (hω : ω ≠ 0) (θ : ℝ) :
    |∫ s in (0 : ℝ)..1, g s * Real.cos (2 * Real.pi * ω * s + θ)| ≤
      M / (2 * Real.pi * ω) ^ 2 := by
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hg'_cont : ContinuousOn g' (Set.Icc 0 1) :=
    fun s hs ↦ (hg' s hs).continuousAt.continuousWithinAt
  have hg'_int : IntervalIntegrable g' MeasureTheory.volume 0 1 :=
    (huIcc ▸ hg'_cont).intervalIntegrable
  have hg''_int : IntervalIntegrable g'' MeasureTheory.volume 0 1 :=
    (huIcc ▸ hg''_cont).intervalIntegrable
  have hcos_int : IntervalIntegrable (fun s ↦ Real.cos (2 * Real.pi * ω * s + θ))
      MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun s ↦ Real.cos (2 * Real.pi * ω * s + θ))).intervalIntegrable 0 1
  have hsin_int : IntervalIntegrable (fun s ↦ Real.sin (2 * Real.pi * ω * s + θ))
      MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun s ↦ Real.sin (2 * Real.pi * ω * s + θ))).intervalIntegrable 0 1
  let v₁ : ℝ → ℝ := fun s ↦ Real.sin (2 * Real.pi * ω * s + θ) / (2 * Real.pi * ω)
  have hibp₁ :
      ∫ s in (0 : ℝ)..1, g s * Real.cos (2 * Real.pi * ω * s + θ) =
        -(1 / (2 * Real.pi * ω)) *
          ∫ s in (0 : ℝ)..1, g' s * Real.sin (2 * Real.pi * ω * s + θ) := by
    have hstep := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := 0) (b := 1) (u := g) (u' := g') (v := v₁)
      (v' := fun s ↦ Real.cos (2 * Real.pi * ω * s + θ))
      (fun s hs ↦ hg s (huIcc ▸ hs))
      (fun s _ ↦ hasDerivAt_sin_div_freq hω θ s)
      hg'_int hcos_int
    rw [hstep, hg1, hg0, zero_mul, zero_mul, sub_zero, zero_sub]
    have hpull :
        (∫ s in (0 : ℝ)..1, g' s * v₁ s) =
          (1 / (2 * Real.pi * ω)) *
            ∫ s in (0 : ℝ)..1, g' s * Real.sin (2 * Real.pi * ω * s + θ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp [v₁]
      ring
    rw [hpull, neg_mul]
  let w₂ : ℝ → ℝ := fun s ↦ -Real.cos (2 * Real.pi * ω * s + θ) / (2 * Real.pi * ω)
  have hibp₂ :
      ∫ s in (0 : ℝ)..1, g' s * Real.sin (2 * Real.pi * ω * s + θ) =
        (1 / (2 * Real.pi * ω)) *
          ∫ s in (0 : ℝ)..1, g'' s * Real.cos (2 * Real.pi * ω * s + θ) := by
    have hstep := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := 0) (b := 1) (u := g') (u' := g'') (v := w₂)
      (v' := fun s ↦ Real.sin (2 * Real.pi * ω * s + θ))
      (fun s hs ↦ hg' s (huIcc ▸ hs))
      (fun s _ ↦ hasDerivAt_neg_cos_div_freq hω θ s)
      hg''_int hsin_int
    rw [hstep, hg'1, hg'0, zero_mul, zero_mul, sub_zero, zero_sub]
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp [w₂]
    ring
  have hid :
      ∫ s in (0 : ℝ)..1, g s * Real.cos (2 * Real.pi * ω * s + θ) =
        -(1 / (2 * Real.pi * ω) ^ 2) *
          ∫ s in (0 : ℝ)..1, g'' s * Real.cos (2 * Real.pi * ω * s + θ) := by
    rw [hibp₁, hibp₂]
    ring
  have hM0 : 0 ≤ M := (abs_nonneg (g'' 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hint_le :
      |∫ s in (0 : ℝ)..1, g'' s * Real.cos (2 * Real.pi * ω * s + θ)| ≤ M := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := M)
      (f := fun s ↦ g'' s * Real.cos (2 * Real.pi * ω * s + θ)) fun s hs ↦ by
        have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := by
          rw [Set.uIoc_of_le zero_le_one] at hs
          exact ⟨hs.1.le, hs.2⟩
        rw [Real.norm_eq_abs, abs_mul]
        calc
          |g'' s| * |Real.cos (2 * Real.pi * ω * s + θ)|
            ≤ M * 1 := mul_le_mul (hM s hs_Icc) (Real.abs_cos_le_one _) (abs_nonneg _) hM0
          _ = M := mul_one M
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hnorm
  have hsq_pos : 0 < (2 * Real.pi * ω) ^ 2 := sq_pos_of_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hω)
  rw [hid, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hsq_pos)]
  calc
    1 / (2 * Real.pi * ω) ^ 2 *
        |∫ s in (0 : ℝ)..1, g'' s * Real.cos (2 * Real.pi * ω * s + θ)|
      ≤ 1 / (2 * Real.pi * ω) ^ 2 * M :=
      mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = M / (2 * Real.pi * ω) ^ 2 := by ring

/-- Smooth nonnegative quartic polynomial probability kernel `χ(s) = 30 * s ^ 2 * (1 - s) ^ 2`
vanishing to first order at `0` and `1`. -/
def quarticKernel (s : ℝ) : ℝ :=
  30 * s ^ 2 * (1 - s) ^ 2

/-- Unfolding lemma for `quarticKernel`. -/
theorem quarticKernel_def (s : ℝ) :
    quarticKernel s = 30 * s ^ 2 * (1 - s) ^ 2 :=
  rfl

/-- `quarticKernel` vanishes at `0`. -/
@[simp]
theorem quarticKernel_zero : quarticKernel 0 = 0 := by
  simp [quarticKernel_def]

/-- `quarticKernel` vanishes at `1`. -/
@[simp]
theorem quarticKernel_one : quarticKernel 1 = 0 := by
  simp [quarticKernel_def]

/-- `quarticKernel s` is nonnegative for every `s : ℝ`. -/
theorem quarticKernel_nonneg (s : ℝ) : 0 ≤ quarticKernel s := by
  rw [quarticKernel_def]
  positivity

/-- `quarticKernel` is continuous on `ℝ`. -/
theorem continuous_quarticKernel : Continuous quarticKernel := by
  rw [funext quarticKernel_def]
  fun_prop

/-- `quarticKernel` has unit integral over `[0, 1]`. -/
theorem integral_quarticKernel : ∫ s in (0 : ℝ)..1, quarticKernel s = 1 := by
  have hexpand : ∀ s : ℝ, quarticKernel s = 30 * s ^ 2 - 60 * s ^ 3 + 30 * s ^ 4 := by
    intro s
    rw [quarticKernel_def]
    ring
  have hf1 : IntervalIntegrable (fun s : ℝ ↦ 30 * s ^ 2 - 60 * s ^ 3) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun s : ℝ ↦ 30 * s ^ 2 - 60 * s ^ 3)).intervalIntegrable 0 1
  have hf2 : IntervalIntegrable (fun s : ℝ ↦ 30 * s ^ 4) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun s : ℝ ↦ 30 * s ^ 4)).intervalIntegrable 0 1
  have hf1a : IntervalIntegrable (fun s : ℝ ↦ 30 * s ^ 2) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun s : ℝ ↦ 30 * s ^ 2)).intervalIntegrable 0 1
  have hf1b : IntervalIntegrable (fun s : ℝ ↦ 60 * s ^ 3) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun s : ℝ ↦ 60 * s ^ 3)).intervalIntegrable 0 1
  simp_rw [hexpand]
  rw [intervalIntegral.integral_add hf1 hf2, intervalIntegral.integral_sub hf1a hf1b,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  norm_num

private lemma hasDerivAt_quarticKernel (s : ℝ) :
    HasDerivAt quarticKernel (60 * s - 180 * s ^ 2 + 120 * s ^ 3) s := by
  have heq : quarticKernel = fun t : ℝ ↦ 30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4 := by
    ext t
    rw [quarticKernel_def]
    ring
  rw [heq]
  have hd2 : HasDerivAt (fun t : ℝ ↦ 30 * t ^ 2) (30 * (2 * s ^ 1)) s :=
    (hasDerivAt_pow 2 s).const_mul 30
  have hd3 : HasDerivAt (fun t : ℝ ↦ 60 * t ^ 3) (60 * (3 * s ^ 2)) s :=
    (hasDerivAt_pow 3 s).const_mul 60
  have hd4 : HasDerivAt (fun t : ℝ ↦ 30 * t ^ 4) (30 * (4 * s ^ 3)) s :=
    (hasDerivAt_pow 4 s).const_mul 30
  convert (hd2.sub hd3).add hd4 using 1
  ring

private lemma hasDerivAt_quarticKernel_deriv (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 60 * t - 180 * t ^ 2 + 120 * t ^ 3)
      (60 - 360 * s + 360 * s ^ 2) s := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ 60 * t) (60 * 1) s := (hasDerivAt_id s).const_mul 60
  have hd2 : HasDerivAt (fun t : ℝ ↦ 180 * t ^ 2) (180 * (2 * s ^ 1)) s :=
    (hasDerivAt_pow 2 s).const_mul 180
  have hd3 : HasDerivAt (fun t : ℝ ↦ 120 * t ^ 3) (120 * (3 * s ^ 2)) s :=
    (hasDerivAt_pow 3 s).const_mul 120
  convert (hd1.sub hd2).add hd3 using 1
  ring

private lemma abs_quarticKernel_secondDeriv_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |60 - 360 * s + 360 * s ^ 2| ≤ 60 := by
  have hprod : s * (1 - s) ≥ 0 := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  have hsq_nonneg : 0 ≤ (s - 1 / 2) ^ 2 := sq_nonneg _
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Oscillatory cosine decay against `quarticKernel`: for every nonzero frequency `ω ≠ 0` and
phase `θ : ℝ`, the integral of `quarticKernel s * Real.cos (2 * Real.pi * ω * s + θ)` over `[0, 1]`
has absolute value at most `15 / (Real.pi ^ 2 * ω ^ 2)`. -/
theorem abs_integral_quarticKernel_mul_cos_le {ω : ℝ} (hω : ω ≠ 0) (θ : ℝ) :
    |∫ s in (0 : ℝ)..1, quarticKernel s * Real.cos (2 * Real.pi * ω * s + θ)| ≤
      15 / (Real.pi ^ 2 * ω ^ 2) := by
  have h := abs_integral_mul_cos_le_of_endpoint_zero
    (g := quarticKernel)
    (g' := fun s ↦ 60 * s - 180 * s ^ 2 + 120 * s ^ 3)
    (g'' := fun s ↦ 60 - 360 * s + 360 * s ^ 2)
    (M := 60)
    (fun s _ ↦ hasDerivAt_quarticKernel s)
    (fun s _ ↦ hasDerivAt_quarticKernel_deriv s)
    (by fun_prop)
    quarticKernel_zero quarticKernel_one (by norm_num) (by norm_num)
    (fun _ hs ↦ abs_quarticKernel_secondDeriv_le hs)
    hω θ
  have h60 : (60 : ℝ) / (2 * Real.pi * ω) ^ 2 = 15 / (Real.pi ^ 2 * ω ^ 2) := by ring
  exact h.trans_eq h60

/-! ### 2. Strong uniform oscillation of the inhomogeneous Weierstrass cosine series -/

private lemma cos_sub_cos_mul_cos_eq (A B V : ℝ) :
    (Real.cos A - Real.cos (A + B)) * Real.cos V =
      Real.sin (B / 2) *
        (Real.cos (A + B / 2 + V - Real.pi / 2) +
          Real.cos (A + B / 2 - V - Real.pi / 2)) := by
  have hdiff : Real.cos A - Real.cos (A + B) = 2 * Real.sin (A + B / 2) * Real.sin (B / 2) := by
    have hA : A = (A + B / 2) - B / 2 := by ring
    have hAB : A + B = (A + B / 2) + B / 2 := by ring
    calc
      Real.cos A - Real.cos (A + B)
        = Real.cos ((A + B / 2) - B / 2) - Real.cos ((A + B / 2) + B / 2) := by rw [← hA, ← hAB]
      _ = 2 * Real.sin (A + B / 2) * Real.sin (B / 2) := by
            rw [Real.cos_sub (A + B / 2) (B / 2), Real.cos_add (A + B / 2) (B / 2)]
            ring
  have hsum :
      Real.cos (A + B / 2 + V - Real.pi / 2) + Real.cos (A + B / 2 - V - Real.pi / 2) =
        2 * Real.sin (A + B / 2) * Real.cos V := by
    rw [Real.cos_sub_pi_div_two, Real.cos_sub_pi_div_two, Real.sin_add, Real.sin_sub]
    ring
  rw [hdiff, hsum]
  ring

private lemma intervalIntegral_tsum_of_norm_bounded {F : ℕ → ℝ → ℝ} {u : ℕ → ℝ}
    (hcont : ∀ m, Continuous (F m)) (hu : Summable u)
    (hbound : ∀ m, ∀ s ∈ Set.Icc (0 : ℝ) 1, |F m s| ≤ u m) :
    (∫ s in (0 : ℝ)..1, ∑' m : ℕ, F m s) = ∑' m : ℕ, ∫ s in (0 : ℝ)..1, F m s := by
  let μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hvol : μ Set.univ = 1 := by
    simp [μ, Real.volume_Ioc]
  have hvol_real : μ.real Set.univ = 1 := by
    rw [MeasureTheory.measureReal_def, hvol, ENNReal.toReal_one]
  have hF_int : ∀ m, MeasureTheory.Integrable (F m) μ :=
    fun m ↦ (hcont m).integrableOn_Ioc
  have hF_norm_le : ∀ m, ∫ s, ‖F m s‖ ∂μ ≤ u m := by
    intro m
    have hum_nonneg : 0 ≤ u m := (abs_nonneg (F m 0)).trans (hbound m 0 ⟨le_rfl, zero_le_one⟩)
    have hae : ∀ᵐ s ∂μ, ‖F m s‖ ≤ u m := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact hbound m s ⟨hs.1.le, hs.2⟩
    have hconst_int : MeasureTheory.Integrable (fun _ : ℝ ↦ u m) μ :=
      MeasureTheory.integrableOn_const (hs := by simp [Real.volume_Ioc])
    calc
      ∫ s, ‖F m s‖ ∂μ ≤ ∫ _, u m ∂μ :=
        MeasureTheory.integral_mono_ae (hF_int m).norm hconst_int hae
      _ = u m := by rw [MeasureTheory.integral_const, smul_eq_mul, hvol_real, one_mul]
  have hsum_int : Summable (fun m ↦ ∫ s, ‖F m s‖ ∂μ) :=
    hu.of_nonneg_of_le (fun m ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _) hF_norm_le
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_int).symm

/-- Mode-wise oscillatory integral `I_m` appearing in the resonant-mode extraction for
`weierstrassFunction a b φ`. -/
private noncomputable def weierstrassModeIntegral (b : ℝ) (φ : ℕ → ℝ) (x₀ R : ℝ) (N m : ℕ) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    (Real.cos (2 * Real.pi * (b ^ m * (x₀ + R * (b ^ N)⁻¹ * s) + φ m)) -
      Real.cos (2 * Real.pi * (b ^ m * (x₀ + R * (b ^ N)⁻¹ * s + 1 / 2 * (b ^ N)⁻¹) + φ m))) *
      quarticKernel s *
      Real.cos (2 * Real.pi * (b ^ N * (x₀ + R * (b ^ N)⁻¹ * s) + φ N))

private lemma weierstrassModeIntegral_eq (b : ℝ) (hb : 0 < b) (φ : ℕ → ℝ) (x₀ R : ℝ) (N m : ℕ) :
    let r : ℝ := b ^ m * (b ^ N)⁻¹
    let ψ_m : ℝ := 2 * Real.pi * (b ^ m * x₀ + φ m)
    let ψ_N : ℝ := 2 * Real.pi * (b ^ N * x₀ + φ N)
    let θ_m : ℝ := ψ_m + Real.pi / 2 * r
    weierstrassModeIntegral b φ x₀ R N m =
      Real.sin (Real.pi / 2 * r) *
        ((∫ s in (0 : ℝ)..1,
            quarticKernel s *
              Real.cos (2 * Real.pi * (R * (r + 1)) * s + (θ_m + ψ_N - Real.pi / 2))) +
          ∫ s in (0 : ℝ)..1,
            quarticKernel s *
              Real.cos (2 * Real.pi * (R * (r - 1)) * s + (θ_m - ψ_N - Real.pi / 2))) := by
  have hbN_ne : b ^ N ≠ 0 := (pow_pos hb N).ne'
  intro r ψ_m ψ_N θ_m
  dsimp [weierstrassModeIntegral]
  have hint1 : IntervalIntegrable
      (fun s ↦ quarticKernel s *
        Real.cos (2 * Real.pi * (R * (r + 1)) * s + (θ_m + ψ_N - Real.pi / 2)))
      MeasureTheory.volume 0 1 :=
    (continuous_quarticKernel.mul (by fun_prop)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun s ↦ quarticKernel s *
        Real.cos (2 * Real.pi * (R * (r - 1)) * s + (θ_m - ψ_N - Real.pi / 2)))
      MeasureTheory.volume 0 1 :=
    (continuous_quarticKernel.mul (by fun_prop)).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_add hint1 hint2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hA : 2 * Real.pi * (b ^ m * (x₀ + R * (b ^ N)⁻¹ * s) + φ m) =
      2 * Real.pi * R * r * s + ψ_m := by
    dsimp [r, ψ_m]
    ring
  have hAB : 2 * Real.pi * (b ^ m * (x₀ + R * (b ^ N)⁻¹ * s + 1 / 2 * (b ^ N)⁻¹) + φ m) =
      (2 * Real.pi * R * r * s + ψ_m) + Real.pi * r := by
    dsimp [r, ψ_m]
    ring
  have hV : 2 * Real.pi * (b ^ N * (x₀ + R * (b ^ N)⁻¹ * s) + φ N) =
      2 * Real.pi * R * s + ψ_N := by
    dsimp [ψ_N]
    have hmul : b ^ N * (R * (b ^ N)⁻¹ * s) = R * s := by
      field_simp [hbN_ne]
    calc
      2 * Real.pi * (b ^ N * (x₀ + R * (b ^ N)⁻¹ * s) + φ N)
        = 2 * Real.pi * (b ^ N * x₀ + b ^ N * (R * (b ^ N)⁻¹ * s) + φ N) := by ring
      _ = 2 * Real.pi * (b ^ N * x₀ + R * s + φ N) := by rw [hmul]
      _ = 2 * Real.pi * R * s + 2 * Real.pi * (b ^ N * x₀ + φ N) := by ring
  rw [hA, hAB, hV]
  have hprod := cos_sub_cos_mul_cos_eq (2 * Real.pi * R * r * s + ψ_m) (Real.pi * r)
    (2 * Real.pi * R * s + ψ_N)
  have hhalf : Real.pi * r / 2 = Real.pi / 2 * r := by ring
  have harg1 : 2 * Real.pi * R * r * s + ψ_m + Real.pi * r / 2 + (2 * Real.pi * R * s + ψ_N) -
      Real.pi / 2 = 2 * Real.pi * (R * (r + 1)) * s + (θ_m + ψ_N - Real.pi / 2) := by
    dsimp [θ_m]
    ring
  have harg2 : 2 * Real.pi * R * r * s + ψ_m + Real.pi * r / 2 - (2 * Real.pi * R * s + ψ_N) -
      Real.pi / 2 = 2 * Real.pi * (R * (r - 1)) * s + (θ_m - ψ_N - Real.pi / 2) := by
    dsimp [θ_m]
    ring
  calc
    (Real.cos (2 * Real.pi * R * r * s + ψ_m) -
        Real.cos (2 * Real.pi * R * r * s + ψ_m + Real.pi * r)) *
        quarticKernel s * Real.cos (2 * Real.pi * R * s + ψ_N)
      = quarticKernel s * ((Real.cos (2 * Real.pi * R * r * s + ψ_m) -
          Real.cos (2 * Real.pi * R * r * s + ψ_m + Real.pi * r)) *
          Real.cos (2 * Real.pi * R * s + ψ_N)) := by ring
    _ = quarticKernel s * (Real.sin (Real.pi * r / 2) *
          (Real.cos (2 * Real.pi * R * r * s + ψ_m + Real.pi * r / 2 +
              (2 * Real.pi * R * s + ψ_N) - Real.pi / 2) +
            Real.cos (2 * Real.pi * R * r * s + ψ_m + Real.pi * r / 2 -
              (2 * Real.pi * R * s + ψ_N) - Real.pi / 2))) := by rw [hprod]
    _ = Real.sin (Real.pi / 2 * r) *
          (quarticKernel s *
              Real.cos (2 * Real.pi * (R * (r + 1)) * s + (θ_m + ψ_N - Real.pi / 2)) +
            quarticKernel s *
              Real.cos (2 * Real.pi * (R * (r - 1)) * s + (θ_m - ψ_N - Real.pi / 2))) := by
        rw [harg1, harg2, hhalf]
        ring

private lemma weierstrassModeIntegral_resonant {b : ℝ} (hb : 0 < b) (φ : ℕ → ℝ) (x₀ : ℝ)
    {R : ℝ} (hR : 1 ≤ R) (N : ℕ) :
    1 - 15 / (4 * Real.pi ^ 2 * R ^ 2) ≤ weierstrassModeIntegral b φ x₀ R N N := by
  have hbN_ne : b ^ N ≠ 0 := (pow_pos hb N).ne'
  have hmode := weierstrassModeIntegral_eq b hb φ x₀ R N N
  dsimp only at hmode
  have hr : b ^ N * (b ^ N)⁻¹ = 1 := mul_inv_cancel₀ hbN_ne
  rw [hr] at hmode
  have hsin : Real.sin (Real.pi / 2 * 1) = 1 := by rw [mul_one, Real.sin_pi_div_two]
  have hzero_arg :
      ∀ s : ℝ,
        2 * Real.pi * (R * (1 - 1)) * s +
          (2 * Real.pi * (b ^ N * x₀ + φ N) + Real.pi / 2 * 1 -
            2 * Real.pi * (b ^ N * x₀ + φ N) - Real.pi / 2) = 0 := by
    intro s
    ring
  have hint_zero :
      (∫ s in (0 : ℝ)..1,
        quarticKernel s *
          Real.cos (2 * Real.pi * (R * (1 - 1)) * s +
            (2 * Real.pi * (b ^ N * x₀ + φ N) + Real.pi / 2 * 1 -
              2 * Real.pi * (b ^ N * x₀ + φ N) - Real.pi / 2))) = 1 := by
    simp_rw [hzero_arg, Real.cos_zero, mul_one]
    exact integral_quarticKernel
  rw [hmode, hsin, one_mul, hint_zero]
  have hω_ne : R * (1 + 1) ≠ 0 := by linarith
  have hdecay := abs_integral_quarticKernel_mul_cos_le hω_ne
    (2 * Real.pi * (b ^ N * x₀ + φ N) + Real.pi / 2 * 1 +
      2 * Real.pi * (b ^ N * x₀ + φ N) - Real.pi / 2)
  have hden : Real.pi ^ 2 * (R * (1 + 1)) ^ 2 = 4 * Real.pi ^ 2 * R ^ 2 := by ring
  rw [hden] at hdecay
  have hlo := (abs_le.mp hdecay).1
  linarith

private lemma abs_weierstrassModeIntegral_high {b : ℝ} (hb1 : 1 < b) (φ : ℕ → ℝ) (x₀ : ℝ)
    {R : ℝ} (hR : 1 ≤ R) (N k : ℕ) :
    |weierstrassModeIntegral b φ x₀ R N (N + (k + 1))| ≤
      30 / (Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * R ^ 2) * (b ^ 2)⁻¹ ^ (k + 1) := by
  have hb_pos : 0 < b := zero_lt_one.trans hb1
  have hbN_ne : b ^ N ≠ 0 := (pow_pos hb_pos N).ne'
  have hmode := weierstrassModeIntegral_eq b hb_pos φ x₀ R N (N + (k + 1))
  dsimp only at hmode
  have hr : b ^ (N + (k + 1)) * (b ^ N)⁻¹ = b ^ (k + 1) := by
    rw [pow_add, mul_comm (b ^ N), mul_assoc, mul_inv_cancel₀ hbN_ne, mul_one]
  rw [hr] at hmode
  have hbk_ge_b : b ≤ b ^ (k + 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hb1.le (Nat.succ_pos k)
  have hbk_gt1 : 1 < b ^ (k + 1) := hb1.trans_le hbk_ge_b
  have h1_sub_inv_pos : 0 < 1 - b⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb1)
  have hfreq_lo : R * (1 - b⁻¹) * b ^ (k + 1) ≤ R * (b ^ (k + 1) - 1) := by
    have hmul : (1 - b⁻¹) * b ^ (k + 1) ≤ b ^ (k + 1) - 1 := by
      have hbinv_mul : b⁻¹ * b ^ (k + 1) = b ^ k := by
        rw [pow_succ', inv_mul_cancel_left₀ hb_pos.ne']
      have hbk_ge1 : 1 ≤ b ^ k := one_le_pow₀ hb1.le
      calc
        (1 - b⁻¹) * b ^ (k + 1) = b ^ (k + 1) - b⁻¹ * b ^ (k + 1) := by ring
        _ = b ^ (k + 1) - b ^ k := by rw [hbinv_mul]
        _ ≤ b ^ (k + 1) - 1 := by linarith
    calc
      R * (1 - b⁻¹) * b ^ (k + 1) = R * ((1 - b⁻¹) * b ^ (k + 1)) := by ring
      _ ≤ R * (b ^ (k + 1) - 1) := mul_le_mul_of_nonneg_left hmul (zero_le_one.trans hR)
  have hω_minus_pos : 0 < R * (b ^ (k + 1) - 1) :=
    (by positivity : 0 < R * (1 - b⁻¹) * b ^ (k + 1)).trans_le hfreq_lo
  have hω_plus_ge : R * (b ^ (k + 1) - 1) ≤ R * (b ^ (k + 1) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hR)
  have hω_plus_pos : 0 < R * (b ^ (k + 1) + 1) := hω_minus_pos.trans_le hω_plus_ge
  let θ₁ : ℝ :=
    2 * Real.pi * (b ^ (N + (k + 1)) * x₀ + φ (N + (k + 1))) + Real.pi / 2 * b ^ (k + 1) +
      2 * Real.pi * (b ^ N * x₀ + φ N) - Real.pi / 2
  let θ₂ : ℝ :=
    2 * Real.pi * (b ^ (N + (k + 1)) * x₀ + φ (N + (k + 1))) + Real.pi / 2 * b ^ (k + 1) -
      2 * Real.pi * (b ^ N * x₀ + φ N) - Real.pi / 2
  have hd1 := abs_integral_quarticKernel_mul_cos_le hω_plus_pos.ne' θ₁
  have hd2 := abs_integral_quarticKernel_mul_cos_le hω_minus_pos.ne' θ₂
  have hsq_lo :
      Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * R ^ 2 * (b ^ 2) ^ (k + 1) ≤
        Real.pi ^ 2 * (R * (b ^ (k + 1) - 1)) ^ 2 := by
    have hpow_eq : (R * (1 - b⁻¹) * b ^ (k + 1)) ^ 2 =
        (1 - b⁻¹) ^ 2 * R ^ 2 * (b ^ 2) ^ (k + 1) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (k + 1)]
      ring
    have hsq : (R * (1 - b⁻¹) * b ^ (k + 1)) ^ 2 ≤ (R * (b ^ (k + 1) - 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hfreq_lo 2
    rw [hpow_eq] at hsq
    calc
      Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * R ^ 2 * (b ^ 2) ^ (k + 1)
        = Real.pi ^ 2 * ((1 - b⁻¹) ^ 2 * R ^ 2 * (b ^ 2) ^ (k + 1)) := by ring
      _ ≤ Real.pi ^ 2 * (R * (b ^ (k + 1) - 1)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg Real.pi)
  have hsq_plus :
      Real.pi ^ 2 * (R * (b ^ (k + 1) - 1)) ^ 2 ≤
        Real.pi ^ 2 * (R * (b ^ (k + 1) + 1)) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hω_minus_pos.le hω_plus_ge 2) (sq_nonneg Real.pi)
  have hbase_pos : 0 < Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * R ^ 2 * (b ^ 2) ^ (k + 1) := by positivity
  have hdiv2 :
      15 / (Real.pi ^ 2 * (R * (b ^ (k + 1) - 1)) ^ 2) ≤
        15 / (Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * R ^ 2) * (b ^ 2)⁻¹ ^ (k + 1) := by
    have h15 :
        15 / (Real.pi ^ 2 * (R * (b ^ (k + 1) - 1)) ^ 2) ≤
          15 / (Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * R ^ 2 * (b ^ 2) ^ (k + 1)) :=
      div_le_div_of_nonneg_left (by norm_num) hbase_pos hsq_lo
    refine h15.trans_eq ?_
    rw [div_mul_eq_div_mul_one_div, one_div, inv_pow]
  have hdiv1 :
      15 / (Real.pi ^ 2 * (R * (b ^ (k + 1) + 1)) ^ 2) ≤
        15 / (Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * R ^ 2) * (b ^ 2)⁻¹ ^ (k + 1) := by
    have h15 :
        15 / (Real.pi ^ 2 * (R * (b ^ (k + 1) + 1)) ^ 2) ≤
          15 / (Real.pi ^ 2 * (R * (b ^ (k + 1) - 1)) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (hbase_pos.trans_le hsq_lo) hsq_plus
    exact h15.trans hdiv2
  rw [hmode, abs_mul]
  calc
    |Real.sin (Real.pi / 2 * b ^ (k + 1))| *
        |(∫ s in (0 : ℝ)..1, quarticKernel s *
            Real.cos (2 * Real.pi * (R * (b ^ (k + 1) + 1)) * s + θ₁)) +
          ∫ s in (0 : ℝ)..1, quarticKernel s *
            Real.cos (2 * Real.pi * (R * (b ^ (k + 1) - 1)) * s + θ₂)|
      ≤ 1 * (|∫ s in (0 : ℝ)..1, quarticKernel s *
            Real.cos (2 * Real.pi * (R * (b ^ (k + 1) + 1)) * s + θ₁)| +
          |∫ s in (0 : ℝ)..1, quarticKernel s *
            Real.cos (2 * Real.pi * (R * (b ^ (k + 1) - 1)) * s + θ₂)|) :=
      mul_le_mul (Real.abs_sin_le_one _) (abs_add_le _ _) (abs_nonneg _) zero_le_one
    _ ≤ 1 * (15 / (Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * R ^ 2) * (b ^ 2)⁻¹ ^ (k + 1) +
          15 / (Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * R ^ 2) * (b ^ 2)⁻¹ ^ (k + 1)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hd1.trans hdiv1) (hd2.trans hdiv2)) zero_le_one
    _ = 30 / (Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * R ^ 2) * (b ^ 2)⁻¹ ^ (k + 1) := by ring

private lemma abs_weierstrassModeIntegral_low {b : ℝ} (hb1 : 1 < b) (φ : ℕ → ℝ) (x₀ : ℝ)
    {R : ℝ} (hR : 1 ≤ R) {N m : ℕ} (hm : m < N) :
    |weierstrassModeIntegral b φ x₀ R N m| ≤
      15 / (Real.pi * (1 - b⁻¹) ^ 2 * R ^ 2) * (b ^ m * (b ^ N)⁻¹) := by
  have hb_pos : 0 < b := zero_lt_one.trans hb1
  have hmode := weierstrassModeIntegral_eq b hb_pos φ x₀ R N m
  dsimp only at hmode
  let r : ℝ := b ^ m * (b ^ N)⁻¹
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_le_inv : r ≤ b⁻¹ := by
    have hm1 : m + 1 ≤ N := hm
    have hpow_le : b ^ (m + 1) ≤ b ^ N := pow_le_pow_right₀ hb1.le hm1
    have hmul : b * (b ^ m * (b ^ N)⁻¹) ≤ 1 := by
      calc
        b * (b ^ m * (b ^ N)⁻¹) = b ^ (m + 1) * (b ^ N)⁻¹ := by rw [pow_succ']; ring
        _ ≤ b ^ N * (b ^ N)⁻¹ := mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ = 1 := mul_inv_cancel₀ (pow_pos hb_pos N).ne'
    calc
      r = b⁻¹ * (b * r) := by rw [inv_mul_cancel_left₀ hb_pos.ne']
      _ ≤ b⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = b⁻¹ := mul_one _
  have h1_sub_inv_pos : 0 < 1 - b⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb1)
  have h1_sub_r_ge : 1 - b⁻¹ ≤ 1 - r := by linarith
  have h1_sub_r_pos : 0 < 1 - r := h1_sub_inv_pos.trans_le h1_sub_r_ge
  have hsin_le : |Real.sin (Real.pi / 2 * r)| ≤ Real.pi / 2 * r := by
    calc
      |Real.sin (Real.pi / 2 * r)| ≤ |Real.pi / 2 * r| := Real.abs_sin_le_abs
      _ = Real.pi / 2 * r := abs_of_pos (by positivity)
  have hω1_pos : 0 < R * (r + 1) := by positivity
  have hω2_neg : R * (r - 1) < 0 := mul_neg_of_pos_of_neg (zero_lt_one.trans_le hR) (by linarith)
  let θ₁ : ℝ :=
    2 * Real.pi * (b ^ m * x₀ + φ m) + Real.pi / 2 * r +
      2 * Real.pi * (b ^ N * x₀ + φ N) - Real.pi / 2
  let θ₂ : ℝ :=
    2 * Real.pi * (b ^ m * x₀ + φ m) + Real.pi / 2 * r -
      2 * Real.pi * (b ^ N * x₀ + φ N) - Real.pi / 2
  have hd1 := abs_integral_quarticKernel_mul_cos_le hω1_pos.ne' θ₁
  have hd2 := abs_integral_quarticKernel_mul_cos_le hω2_neg.ne θ₂
  have hsq_lo2 :
      Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * R ^ 2 ≤ Real.pi ^ 2 * (R * (r - 1)) ^ 2 := by
    have h1 : (R * (1 - b⁻¹)) ^ 2 ≤ (R * (1 - r)) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left h1_sub_r_ge (zero_le_one.trans hR)) 2
    have h2 : (R * (1 - r)) ^ 2 = (R * (r - 1)) ^ 2 := by ring
    calc
      Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * R ^ 2 = Real.pi ^ 2 * (R * (1 - b⁻¹)) ^ 2 := by ring
      _ ≤ Real.pi ^ 2 * (R * (1 - r)) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg Real.pi)
      _ = Real.pi ^ 2 * (R * (r - 1)) ^ 2 := by rw [h2]
  have hsq_lo1 :
      Real.pi ^ 2 * (R * (r - 1)) ^ 2 ≤ Real.pi ^ 2 * (R * (r + 1)) ^ 2 := by
    have hle : R * (1 - r) ≤ R * (r + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hR)
    have hsq : (R * (1 - r)) ^ 2 ≤ (R * (r + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    have heq : (R * (1 - r)) ^ 2 = (R * (r - 1)) ^ 2 := by ring
    rw [heq] at hsq
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg Real.pi)
  have hbase_pos : 0 < Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * R ^ 2 := by positivity
  have hdiv2 :
      15 / (Real.pi ^ 2 * (R * (r - 1)) ^ 2) ≤ 15 / (Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * R ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) hbase_pos hsq_lo2
  have hdiv1 :
      15 / (Real.pi ^ 2 * (R * (r + 1)) ^ 2) ≤ 15 / (Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * R ^ 2) :=
    (div_le_div_of_nonneg_left (by norm_num) (hbase_pos.trans_le hsq_lo2) hsq_lo1).trans hdiv2
  rw [hmode, abs_mul]
  change |Real.sin (Real.pi / 2 * r)| *
      |(∫ s in (0 : ℝ)..1, quarticKernel s * Real.cos (2 * Real.pi * (R * (r + 1)) * s + θ₁)) +
        ∫ s in (0 : ℝ)..1, quarticKernel s * Real.cos (2 * Real.pi * (R * (r - 1)) * s + θ₂)| ≤
    15 / (Real.pi * (1 - b⁻¹) ^ 2 * R ^ 2) * r
  calc
    |Real.sin (Real.pi / 2 * r)| *
        |(∫ s in (0 : ℝ)..1, quarticKernel s * Real.cos (2 * Real.pi * (R * (r + 1)) * s + θ₁)) +
          ∫ s in (0 : ℝ)..1, quarticKernel s * Real.cos (2 * Real.pi * (R * (r - 1)) * s + θ₂)|
      ≤ (Real.pi / 2 * r) *
          (15 / (Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * R ^ 2) +
            15 / (Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * R ^ 2)) :=
      mul_le_mul hsin_le
        (le_trans (abs_add_le _ _) (add_le_add (hd1.trans hdiv1) (hd2.trans hdiv2)))
        (abs_nonneg _) (by positivity)
    _ = 15 / (Real.pi * (1 - b⁻¹) ^ 2 * R ^ 2) * r := by
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi_ne]
      ring

/-- Error-aggregation constant `Λ(a, b)` governing the non-resonant low/high/double-frequency modes
in the Weierstrass lower oscillation proof. -/
private noncomputable def weierstrassErrorConst (a b : ℝ) : ℝ :=
  15 / (4 * Real.pi ^ 2) +
    15 / (Real.pi * (1 - b⁻¹) ^ 2 * (a * b - 1)) +
    30 * a * (b ^ 2)⁻¹ / (Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * (1 - a * (b ^ 2)⁻¹))

private lemma weierstrassErrorConst_pos {a b : ℝ} (hb_inv : 0 < 1 / b) (hab : 1 / b < a)
    (ha1 : a < 1) : 0 < weierstrassErrorConst a b := by
  have ha_pos : 0 < a := hb_inv.trans hab
  have hb1 : 1 < b := one_lt_of_inv_lt_of_lt_one hb_inv hab ha1
  have hab1 : 1 < a * b := one_lt_mul_of_inv_lt hb_inv hab
  have h1_sub_inv : 0 < 1 - b⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb1)
  have hab_sub : 0 < a * b - 1 := sub_pos.mpr hab1
  have hab2_lt1 : a * (b ^ 2)⁻¹ < 1 := by
    have hb2_gt1 : 1 < b ^ 2 := one_lt_pow₀ hb1 two_ne_zero
    have hinv_lt1 : (b ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb2_gt1
    calc
      a * (b ^ 2)⁻¹ < 1 * 1 := mul_lt_mul ha1 hinv_lt1.le (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hab2_sub : 0 < 1 - a * (b ^ 2)⁻¹ := sub_pos.mpr hab2_lt1
  dsimp [weierstrassErrorConst]
  positivity

/-- Scale factor `R(a, b) = max 1 √(2 * Λ(a, b))` at which the resonant mode dominates all
non-resonant modes by at least `a ^ N / 2`. -/
private noncomputable def weierstrassScaleFactor (a b : ℝ) : ℝ :=
  max 1 (Real.sqrt (2 * weierstrassErrorConst a b))

/-- Explicit uniform lower oscillation constant
`c(a, b) = 1 / 2 * (b * (R(a, b) + 1 / 2)) ^ (-weierstrassExponent a b)` for
`weierstrassFunction a b φ`. -/
noncomputable def weierstrassLowerConst (a b : ℝ) : ℝ :=
  1 / 2 * (b * (max 1 (Real.sqrt (2 * (15 / (4 * Real.pi ^ 2) +
    15 / (Real.pi * (1 - b⁻¹) ^ 2 * (a * b - 1)) +
    30 * a * (b ^ 2)⁻¹ / (Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * (1 - a * (b ^ 2)⁻¹))))) + 1 / 2)) ^
    (-weierstrassExponent a b)

/-- Unfolding lemma for `weierstrassLowerConst`. -/
theorem weierstrassLowerConst_def (a b : ℝ) :
    weierstrassLowerConst a b =
      1 / 2 * (b * (max 1 (Real.sqrt (2 * (15 / (4 * Real.pi ^ 2) +
        15 / (Real.pi * (1 - b⁻¹) ^ 2 * (a * b - 1)) +
        30 * a * (b ^ 2)⁻¹ / (Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * (1 - a * (b ^ 2)⁻¹))))) + 1 / 2)) ^
        (-weierstrassExponent a b) :=
  rfl

private lemma weierstrassLowerConst_eq_scaleFactor (a b : ℝ) :
    weierstrassLowerConst a b =
      1 / 2 * (b * (weierstrassScaleFactor a b + 1 / 2)) ^ (-weierstrassExponent a b) :=
  rfl

/-- Whenever `0 < b`, `weierstrassLowerConst a b` is strictly positive. -/
theorem weierstrassLowerConst_pos {a b : ℝ} (hb : 0 < b) : 0 < weierstrassLowerConst a b := by
  have hR_ge1 : 1 ≤ weierstrassScaleFactor a b := le_max_left _ _
  have hbase_pos : 0 < b * (weierstrassScaleFactor a b + 1 / 2) :=
    mul_pos hb (by linarith)
  rw [weierstrassLowerConst_eq_scaleFactor]
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hbase_pos _)

private lemma half_pow_le_oscOn_weierstrassFunction_scale {a b : ℝ} (hb_inv : 0 < 1 / b)
    (hab : 1 / b < a) (ha1 : a < 1) (φ : ℕ → ℝ) (x₀ : ℝ) (N : ℕ) :
    1 / 2 * a ^ N ≤
      oscOn (weierstrassFunction a b φ)
        (Set.Icc x₀ (x₀ + (weierstrassScaleFactor a b + 1 / 2) * (b ^ N)⁻¹)) := by
  have ha_pos : 0 < a := hb_inv.trans hab
  have hb_pos : 0 < b := one_div_pos.mp hb_inv
  have hb1 : 1 < b := one_lt_of_inv_lt_of_lt_one hb_inv hab ha1
  have hab1 : 1 < a * b := one_lt_mul_of_inv_lt hb_inv hab
  have ha_abs : |a| < 1 := by rw [abs_of_pos ha_pos]; exact ha1
  let R : ℝ := weierstrassScaleFactor a b
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  let J : Set ℝ := Set.Icc x₀ (x₀ + (R + 1 / 2) * (b ^ N)⁻¹)
  let W : ℝ → ℝ := weierstrassFunction a b φ
  have hW_bdd : Bornology.IsBounded (W '' J) :=
    (isBounded_range_weierstrassFunction ha_abs b φ).subset (Set.image_subset_range _ _)
  let xs : ℝ → ℝ := fun s ↦ x₀ + R * (b ^ N)⁻¹ * s
  let ys : ℝ → ℝ := fun s ↦ xs s + 1 / 2 * (b ^ N)⁻¹
  let w : ℝ → ℝ := fun s ↦ quarticKernel s * Real.cos (2 * Real.pi * (b ^ N * xs s + φ N))
  let IN : ℝ := ∫ s in (0 : ℝ)..1, (W (xs s) - W (ys s)) * w s
  have hxs_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, xs s ∈ J ∧ ys s ∈ J := by
    intro s hs
    have hbN_inv_nonneg : 0 ≤ (b ^ N)⁻¹ := by positivity
    have hmul_nonneg : 0 ≤ R * (b ^ N)⁻¹ * s := mul_nonneg (by positivity) hs.1
    have hmul_le : R * (b ^ N)⁻¹ * s ≤ R * (b ^ N)⁻¹ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hs.2 (by positivity)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · dsimp [xs]; linarith
    · dsimp [xs]; linarith
    · dsimp [ys, xs]; linarith
    · dsimp [ys, xs]; linarith
  have hIN_le_osc : |IN| ≤ oscOn W J := by
    have hW_cont : Continuous W := continuous_weierstrassFunction ha_abs b φ
    have hxs_cont : Continuous xs := by dsimp [xs]; fun_prop
    have hys_cont : Continuous ys := by dsimp [ys, xs]; fun_prop
    have hw_cont : Continuous w :=
      continuous_quarticKernel.mul (by dsimp [xs]; fun_prop)
    have hint_diff : IntervalIntegrable (fun s ↦ (W (xs s) - W (ys s)) * w s)
        MeasureTheory.volume 0 1 :=
      (((hW_cont.comp hxs_cont).sub (hW_cont.comp hys_cont)).mul hw_cont).intervalIntegrable 0 1
    have hint_abs : IntervalIntegrable (fun s ↦ |(W (xs s) - W (ys s)) * w s|)
        MeasureTheory.volume 0 1 := hint_diff.abs
    have hint_ker : IntervalIntegrable (fun s ↦ oscOn W J * quarticKernel s)
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul continuous_quarticKernel).intervalIntegrable 0 1
    calc
      |IN| ≤ ∫ s in (0 : ℝ)..1, |(W (xs s) - W (ys s)) * w s| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ s in (0 : ℝ)..1, oscOn W J * quarticKernel s := by
        refine intervalIntegral.integral_mono_on zero_le_one hint_abs hint_ker fun s hs ↦ ?_
        obtain ⟨hxsJ, hysJ⟩ := hxs_mem s hs
        rw [abs_mul, abs_mul, abs_of_nonneg (quarticKernel_nonneg s)]
        calc
          |W (xs s) - W (ys s)| * (quarticKernel s * |Real.cos _|)
            ≤ oscOn W J * (quarticKernel s * 1) :=
            mul_le_mul (abs_sub_le_oscOn hW_bdd hxsJ hysJ)
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (quarticKernel_nonneg s))
              (mul_nonneg (quarticKernel_nonneg s) (abs_nonneg _)) (oscOn_nonneg W J)
          _ = oscOn W J * quarticKernel s := by ring
      _ = oscOn W J * ∫ s in (0 : ℝ)..1, quarticKernel s := intervalIntegral.integral_const_mul _ _
      _ = oscOn W J := by rw [integral_quarticKernel, mul_one]
  let F : ℕ → ℝ → ℝ := fun m s ↦
    a ^ m * ((Real.cos (2 * Real.pi * (b ^ m * xs s + φ m)) -
      Real.cos (2 * Real.pi * (b ^ m * ys s + φ m))) *
      quarticKernel s * Real.cos (2 * Real.pi * (b ^ N * xs s + φ N)))
  have hker_max : ∀ s ∈ Set.Icc (0 : ℝ) 1, quarticKernel s ≤ 30 := by
    intro s hs
    rw [quarticKernel_def]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have h1s2 : (1 - s) ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    nlinarith [sq_nonneg s, sq_nonneg (1 - s)]
  have hIN_eq_tsum : IN = ∑' m : ℕ, a ^ m * weierstrassModeIntegral b φ x₀ R N m := by
    have hpointwise : ∀ s : ℝ, (W (xs s) - W (ys s)) * w s = ∑' m : ℕ, F m s := by
      intro s
      have hsum_xs := summable_genWeierstrassTerm periodic_cos_two_pi
        continuous_cos_two_pi ha_abs b φ (xs s)
      have hsum_ys := summable_genWeierstrassTerm periodic_cos_two_pi
        continuous_cos_two_pi ha_abs b φ (ys s)
      dsimp [W, w]
      rw [weierstrassFunction_eq_tsum, weierstrassFunction_eq_tsum,
        ← hsum_xs.tsum_sub hsum_ys, ← tsum_mul_right]
      congr 1
      ext m
      dsimp [F]
      ring
    have hcontF : ∀ m, Continuous (F m) := fun m ↦ by
      dsimp [F, xs, ys]
      exact continuous_const.mul (((by fun_prop : Continuous _).mul continuous_quarticKernel).mul
        (by fun_prop))
    have hsum_u : Summable (fun m : ℕ ↦ 60 * a ^ m) :=
      (summable_geometric_of_lt_one ha_pos.le ha1).mul_left 60
    have hboundF : ∀ m, ∀ s ∈ Set.Icc (0 : ℝ) 1, |F m s| ≤ 60 * a ^ m := by
      intro m s hs
      dsimp [F]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos ha_pos m),
        abs_of_nonneg (quarticKernel_nonneg s)]
      have hc1 := Real.abs_cos_le_one (2 * Real.pi * (b ^ m * xs s + φ m))
      have hc2 := Real.abs_cos_le_one (2 * Real.pi * (b ^ m * ys s + φ m))
      have hcos_diff : |Real.cos (2 * Real.pi * (b ^ m * xs s + φ m)) -
          Real.cos (2 * Real.pi * (b ^ m * ys s + φ m))| ≤ 2 :=
        (abs_sub _ _).trans (by linarith)
      have hprod_le : |Real.cos (2 * Real.pi * (b ^ m * xs s + φ m)) -
          Real.cos (2 * Real.pi * (b ^ m * ys s + φ m))| * quarticKernel s *
          |Real.cos (2 * Real.pi * (b ^ N * xs s + φ N))| ≤ 60 := by
        calc
          _ ≤ 2 * 30 * 1 :=
            mul_le_mul (mul_le_mul hcos_diff (hker_max s hs) (quarticKernel_nonneg s) zero_le_two)
              (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
          _ = 60 := by norm_num
      calc
        a ^ m * (|Real.cos (2 * Real.pi * (b ^ m * xs s + φ m)) -
            Real.cos (2 * Real.pi * (b ^ m * ys s + φ m))| * quarticKernel s *
            |Real.cos (2 * Real.pi * (b ^ N * xs s + φ N))|)
          ≤ a ^ m * 60 := mul_le_mul_of_nonneg_left hprod_le (pow_nonneg ha_pos.le m)
        _ = 60 * a ^ m := by ring
    dsimp [IN]
    simp_rw [hpointwise]
    rw [intervalIntegral_tsum_of_norm_bounded hcontF hsum_u hboundF]
    congr 1
    ext m
    dsimp [F, weierstrassModeIntegral, xs, ys]
    exact intervalIntegral.integral_const_mul _ _
  have hsum_modes : Summable (fun m : ℕ ↦ a ^ m * weierstrassModeIntegral b φ x₀ R N m) := by
    have hsum_u : Summable (fun m : ℕ ↦ 60 * a ^ m) :=
      (summable_geometric_of_lt_one ha_pos.le ha1).mul_left 60
    refine hsum_u.of_norm_bounded fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos ha_pos m)]
    have hle60 : |weierstrassModeIntegral b φ x₀ R N m| ≤ 60 := by
      dsimp [weierstrassModeIntegral]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 60)
        (f := fun s ↦
          (Real.cos (2 * Real.pi * (b ^ m * (x₀ + R * (b ^ N)⁻¹ * s) + φ m)) -
            Real.cos (2 * Real.pi * (b ^ m * (x₀ + R * (b ^ N)⁻¹ * s + 1 / 2 * (b ^ N)⁻¹) + φ m))) *
            quarticKernel s * Real.cos (2 * Real.pi * (b ^ N * (x₀ + R * (b ^ N)⁻¹ * s) + φ N)))
        fun s hs ↦ by
          rw [Set.uIoc_of_le zero_le_one] at hs
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (quarticKernel_nonneg s)]
          have hc1 := Real.abs_cos_le_one (2 * Real.pi * (b ^ m * (x₀ + R * (b ^ N)⁻¹ * s) + φ m))
          have hc2 := Real.abs_cos_le_one
            (2 * Real.pi * (b ^ m * (x₀ + R * (b ^ N)⁻¹ * s + 1 / 2 * (b ^ N)⁻¹) + φ m))
          have hc3 := Real.abs_cos_le_one (2 * Real.pi * (b ^ N * (x₀ + R * (b ^ N)⁻¹ * s) + φ N))
          have hcd :
              |Real.cos (2 * Real.pi * (b ^ m * (x₀ + R * (b ^ N)⁻¹ * s) + φ m)) -
                Real.cos
                  (2 * Real.pi * (b ^ m * (x₀ + R * (b ^ N)⁻¹ * s + 1 / 2 * (b ^ N)⁻¹) + φ m))| ≤
                2 :=
            (abs_sub _ _).trans (by linarith)
          calc
            |Real.cos (2 * Real.pi * (b ^ m * (x₀ + R * (b ^ N)⁻¹ * s) + φ m)) -
                Real.cos
                  (2 * Real.pi * (b ^ m * (x₀ + R * (b ^ N)⁻¹ * s + 1 / 2 * (b ^ N)⁻¹) + φ m))| *
                quarticKernel s *
                |Real.cos (2 * Real.pi * (b ^ N * (x₀ + R * (b ^ N)⁻¹ * s) + φ N))|
              ≤ 2 * 30 * 1 :=
              mul_le_mul (mul_le_mul hcd (hker_max s ⟨hs.1.le, hs.2⟩) (quarticKernel_nonneg s)
                zero_le_two) hc3 (abs_nonneg _) (by norm_num)
            _ = 60 := by norm_num
      simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hnorm
    calc
      a ^ m * |weierstrassModeIntegral b φ x₀ R N m| ≤ a ^ m * 60 :=
        mul_le_mul_of_nonneg_left hle60 (pow_nonneg ha_pos.le m)
      _ = 60 * a ^ m := by ring
  have hsplit : IN =
      (∑ m ∈ Finset.range N, a ^ m * weierstrassModeIntegral b φ x₀ R N m) +
        a ^ N * weierstrassModeIntegral b φ x₀ R N N +
        ∑' k : ℕ, a ^ (N + (k + 1)) * weierstrassModeIntegral b φ x₀ R N (N + (k + 1)) := by
    rw [hIN_eq_tsum, ← hsum_modes.sum_add_tsum_nat_add (N + 1), Finset.sum_range_succ]
    congr 1
    refine tsum_congr fun k ↦ ?_
    have hidx : k + (N + 1) = N + (k + 1) := by omega
    rw [hidx]
  have hlow_sum :
      |∑ m ∈ Finset.range N, a ^ m * weierstrassModeIntegral b φ x₀ R N m| ≤
        a ^ N * (15 / (Real.pi * (1 - b⁻¹) ^ 2 * (a * b - 1) * R ^ 2)) := by
    have hab_sub_pos : 0 < a * b - 1 := sub_pos.mpr hab1
    have h1_sub_inv_pos : 0 < 1 - b⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb1)
    have hgeom := geom_sum_eq (x := a * b) hab1.ne' N
    have hgeom_le : ∑ m ∈ Finset.range N, (a * b) ^ m ≤ (a * b) ^ N / (a * b - 1) := by
      rw [hgeom, div_le_div_iff_of_pos_right hab_sub_pos]
      linarith
    calc
      |∑ m ∈ Finset.range N, a ^ m * weierstrassModeIntegral b φ x₀ R N m|
        ≤ ∑ m ∈ Finset.range N, |a ^ m * weierstrassModeIntegral b φ x₀ R N m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range N,
            15 / (Real.pi * (1 - b⁻¹) ^ 2 * R ^ 2) * (b ^ N)⁻¹ * (a * b) ^ m := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [abs_mul, abs_of_pos (pow_pos ha_pos m)]
          have hlow := abs_weierstrassModeIntegral_low hb1 φ x₀ hR_ge1 (Finset.mem_range.mp hm)
          calc
            a ^ m * |weierstrassModeIntegral b φ x₀ R N m|
              ≤ a ^ m * (15 / (Real.pi * (1 - b⁻¹) ^ 2 * R ^ 2) * (b ^ m * (b ^ N)⁻¹)) :=
              mul_le_mul_of_nonneg_left hlow (pow_nonneg ha_pos.le m)
            _ = 15 / (Real.pi * (1 - b⁻¹) ^ 2 * R ^ 2) * (b ^ N)⁻¹ * (a * b) ^ m := by
              rw [mul_pow]
              ring
      _ = 15 / (Real.pi * (1 - b⁻¹) ^ 2 * R ^ 2) * (b ^ N)⁻¹ *
            ∑ m ∈ Finset.range N, (a * b) ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ 15 / (Real.pi * (1 - b⁻¹) ^ 2 * R ^ 2) * (b ^ N)⁻¹ * ((a * b) ^ N / (a * b - 1)) :=
          mul_le_mul_of_nonneg_left hgeom_le (by positivity)
      _ = a ^ N * (15 / (Real.pi * (1 - b⁻¹) ^ 2 * (a * b - 1) * R ^ 2)) := by
          have hbN_ne : b ^ N ≠ 0 := (pow_pos hb_pos N).ne'
          rw [mul_pow]
          field_simp [hbN_ne, Real.pi_ne_zero, h1_sub_inv_pos.ne', hab_sub_pos.ne', hR_pos.ne']
  have hhigh_sum :
      |∑' k : ℕ, a ^ (N + (k + 1)) * weierstrassModeIntegral b φ x₀ R N (N + (k + 1))| ≤
        a ^ N *
          (30 * a * (b ^ 2)⁻¹ / (Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * (1 - a * (b ^ 2)⁻¹) * R ^ 2)) := by
    let q : ℝ := a * (b ^ 2)⁻¹
    have hq_pos : 0 < q := by dsimp [q]; positivity
    have hq_lt1 : q < 1 := by
      have hb2_gt1 : 1 < b ^ 2 := one_lt_pow₀ hb1 two_ne_zero
      calc
        q = a * (b ^ 2)⁻¹ := rfl
        _ < 1 * 1 := mul_lt_mul ha1 (inv_lt_one_of_one_lt₀ hb2_gt1).le (by positivity) zero_le_one
        _ = 1 := one_mul 1
    have h1_sub_q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
    have h1_sub_inv_pos : 0 < 1 - b⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb1)
    let C_hi : ℝ := a ^ N * (30 / (Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * R ^ 2)) * q
    have hsum_tail :
        Summable (fun k : ℕ ↦
          a ^ (N + (k + 1)) * weierstrassModeIntegral b φ x₀ R N (N + (k + 1))) := by
      have hs := (summable_nat_add_iff (N + 1)).mpr hsum_modes
      refine hs.congr fun k ↦ ?_
      have hidx : k + (N + 1) = N + (k + 1) := by omega
      rw [hidx]
    have hsum_major : Summable (fun k : ℕ ↦ C_hi * q ^ k) :=
      (summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left C_hi
    rw [← Real.norm_eq_abs]
    calc
      ‖∑' k : ℕ, a ^ (N + (k + 1)) * weierstrassModeIntegral b φ x₀ R N (N + (k + 1))‖
        ≤ ∑' k : ℕ, ‖a ^ (N + (k + 1)) * weierstrassModeIntegral b φ x₀ R N (N + (k + 1))‖ :=
          norm_tsum_le_tsum_norm hsum_tail.norm
      _ ≤ ∑' k : ℕ, C_hi * q ^ k := by
          refine hsum_tail.norm.tsum_le_tsum (fun k ↦ ?_) hsum_major
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos ha_pos _)]
          have hhi := abs_weierstrassModeIntegral_high hb1 φ x₀ hR_ge1 N k
          calc
            a ^ (N + (k + 1)) * |weierstrassModeIntegral b φ x₀ R N (N + (k + 1))|
              ≤ a ^ (N + (k + 1)) *
                  (30 / (Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * R ^ 2) * (b ^ 2)⁻¹ ^ (k + 1)) :=
              mul_le_mul_of_nonneg_left hhi (pow_nonneg ha_pos.le _)
            _ = C_hi * q ^ k := by
              dsimp [C_hi, q]
              rw [pow_add, pow_succ, mul_pow]
              ring
      _ = C_hi * ∑' k : ℕ, q ^ k := tsum_mul_left
      _ = C_hi * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq_pos.le hq_lt1]
      _ = a ^ N *
            (30 * a * (b ^ 2)⁻¹ / (Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * (1 - q) * R ^ 2)) := by
          dsimp [C_hi, q]
          field_simp [Real.pi_ne_zero, h1_sub_inv_pos.ne', h1_sub_q_pos.ne', hR_pos.ne']
  have hres := weierstrassModeIntegral_resonant hb_pos φ x₀ hR_ge1 N
  have hres_mul :
      a ^ N * (1 - 15 / (4 * Real.pi ^ 2 * R ^ 2)) ≤
        a ^ N * weierstrassModeIntegral b φ x₀ R N N :=
    mul_le_mul_of_nonneg_left hres (pow_nonneg ha_pos.le N)
  have hΛ_pos : 0 < weierstrassErrorConst a b := weierstrassErrorConst_pos hb_inv hab ha1
  have hΛ_div_R2 : weierstrassErrorConst a b / R ^ 2 ≤ 1 / 2 := by
    have hsqrt_le : Real.sqrt (2 * weierstrassErrorConst a b) ≤ R := le_max_right _ _
    have h2Λ_le_R2 : 2 * weierstrassErrorConst a b ≤ R ^ 2 := by
      calc
        2 * weierstrassErrorConst a b = (Real.sqrt (2 * weierstrassErrorConst a b)) ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [div_le_iff₀ (sq_pos_of_pos hR_pos)]
    linarith
  have hIN_lower : 1 / 2 * a ^ N ≤ IN := by
    have hlow_neg := (abs_le.mp hlow_sum).1
    have hhigh_neg := (abs_le.mp hhigh_sum).1
    have hsum_err :
        15 / (4 * Real.pi ^ 2 * R ^ 2) +
          15 / (Real.pi * (1 - b⁻¹) ^ 2 * (a * b - 1) * R ^ 2) +
          30 * a * (b ^ 2)⁻¹ / (Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * (1 - a * (b ^ 2)⁻¹) * R ^ 2) =
          weierstrassErrorConst a b / R ^ 2 := by
      dsimp [weierstrassErrorConst]
      rw [add_div, add_div, div_div, div_div, div_div]
    calc
      1 / 2 * a ^ N ≤ a ^ N * (1 - weierstrassErrorConst a b / R ^ 2) := by
        have h12 : 1 / 2 ≤ 1 - weierstrassErrorConst a b / R ^ 2 := by linarith
        calc
          1 / 2 * a ^ N = a ^ N * (1 / 2) := by ring
          _ ≤ a ^ N * (1 - weierstrassErrorConst a b / R ^ 2) :=
            mul_le_mul_of_nonneg_left h12 (pow_nonneg ha_pos.le N)
      _ = a ^ N * (1 - 15 / (4 * Real.pi ^ 2 * R ^ 2)) -
            a ^ N * (15 / (Real.pi * (1 - b⁻¹) ^ 2 * (a * b - 1) * R ^ 2)) -
            a ^ N * (30 * a * (b ^ 2)⁻¹ /
              (Real.pi ^ 2 * (1 - b⁻¹) ^ 2 * (1 - a * (b ^ 2)⁻¹) * R ^ 2)) := by
          rw [← hsum_err]
          ring
      _ ≤ IN := by
        rw [hsplit]
        linarith
  exact hIN_lower.trans ((le_abs_self IN).trans hIN_le_osc)

/-- Quantitative uniform two-sided closed-subinterval oscillation bounds for
`weierstrassFunction a b φ` across all phase sequences `φ` and all closed intervals `[u, v]` with
`0 < v - u ≤ 1`, with constants depending only on `(a, b)`. -/
theorem oscOn_weierstrassFunction_Icc_bounds {a b : ℝ} (hb_inv : 0 < 1 / b) (hab : 1 / b < a)
    (ha1 : a < 1) (φ : ℕ → ℝ) {u v : ℝ} (huv : u < v) (hvu : v - u ≤ 1) :
    weierstrassLowerConst a b * (v - u) ^ weierstrassExponent a b ≤
        oscOn (weierstrassFunction a b φ) (Set.Icc u v) ∧
      oscOn (weierstrassFunction a b φ) (Set.Icc u v) ≤
        genWeierstrassHolderConst (2 * Real.pi) a b * (v - u) ^ weierstrassExponent a b := by
  have ha_pos : 0 < a := hb_inv.trans hab
  have hb_pos : 0 < b := one_div_pos.mp hb_inv
  have hb1 : 1 < b := one_lt_of_inv_lt_of_lt_one hb_inv hab ha1
  have ha_abs : |a| < 1 := by rw [abs_of_pos ha_pos]; exact ha1
  have hγ : weierstrassExponent a b ∈ Set.Ioo 0 1 := weierstrassExponent_mem_Ioo hb_inv hab ha1
  let γ : ℝ := weierstrassExponent a b
  refine ⟨?_, ?_⟩
  · let R : ℝ := weierstrassScaleFactor a b
    have hR_ge1 : 1 ≤ R := le_max_left _ _
    let M : ℝ := R + 1 / 2
    have hM_gt1 : 1 < M := by dsimp [M]; linarith
    have hM_pos : 0 < M := zero_lt_one.trans hM_gt1
    let L : ℝ := v - u
    have hL_pos : 0 < L := sub_pos.mpr huv
    have hLM_pos : 0 < L / M := div_pos hL_pos hM_pos
    have hLM_lt1 : L / M < 1 := (div_lt_one hM_pos).mpr (hvu.trans_lt hM_gt1)
    have hlogb_pos : 0 < Real.log b := Real.log_pos hb1
    have hlogLM_neg : Real.log (L / M) < 0 := Real.log_neg hLM_pos hLM_lt1
    let t : ℝ := -Real.log (L / M) / Real.log b
    have ht_pos : 0 < t := div_pos (neg_pos.mpr hlogLM_neg) hlogb_pos
    let N : ℕ := ⌈t⌉₊
    have ht_le_N : t ≤ (N : ℝ) := Nat.le_ceil t
    have hN_lt_t1 : (N : ℝ) < t + 1 := Nat.ceil_lt_add_one ht_pos.le
    have hM_scale_le_L : M * (b ^ N)⁻¹ ≤ L := by
      have hlog_le : -Real.log (L / M) ≤ (N : ℝ) * Real.log b :=
        (div_le_iff₀ hlogb_pos).mp ht_le_N
      have hlog_inv : Real.log ((b ^ N)⁻¹) ≤ Real.log (L / M) := by
        rw [Real.log_inv, Real.log_pow]
        linarith
      have hinv_le : (b ^ N)⁻¹ ≤ L / M :=
        (Real.log_le_log_iff (by positivity) hLM_pos).mp hlog_inv
      calc
        M * (b ^ N)⁻¹ ≤ M * (L / M) := mul_le_mul_of_nonneg_left hinv_le hM_pos.le
        _ = L := mul_div_cancel₀ L hM_pos.ne'
    have hL_lt_bM_scale : L ≤ b * M * (b ^ N)⁻¹ := by
      have hlog_lt : ((N : ℝ) - 1) * Real.log b < -Real.log (L / M) := by
        have h1 : (N : ℝ) - 1 < t := by linarith
        exact (lt_div_iff₀ hlogb_pos).mp h1
      have hlog_LM_lt : Real.log (L / M) < Real.log (b * (b ^ N)⁻¹) := by
        rw [Real.log_mul hb_pos.ne' (by positivity), Real.log_inv, Real.log_pow]
        linarith
      have hLM_lt : L / M < b * (b ^ N)⁻¹ :=
        (Real.log_lt_log_iff hLM_pos (by positivity)).mp hlog_LM_lt
      have hmul := mul_le_mul_of_nonneg_left hLM_lt.le hM_pos.le
      rw [mul_div_cancel₀ L hM_pos.ne'] at hmul
      calc
        L ≤ M * (b * (b ^ N)⁻¹) := hmul
        _ = b * M * (b ^ N)⁻¹ := by ring
    have hsub_Icc : Set.Icc u (u + M * (b ^ N)⁻¹) ⊆ Set.Icc u v :=
      Set.Icc_subset_Icc le_rfl (by dsimp [L] at hM_scale_le_L; linarith)
    have hbdd_uv : Bornology.IsBounded (weierstrassFunction a b φ '' Set.Icc u v) :=
      (isBounded_range_weierstrassFunction ha_abs b φ).subset (Set.image_subset_range _ _)
    have hosc_scale := half_pow_le_oscOn_weierstrassFunction_scale hb_inv hab ha1 φ u N
    have hosc_mono : oscOn (weierstrassFunction a b φ) (Set.Icc u (u + M * (b ^ N)⁻¹)) ≤
        oscOn (weierstrassFunction a b φ) (Set.Icc u v) :=
      oscOn_mono hsub_Icc hbdd_uv
    have haN_ge : (b * M) ^ (-γ) * L ^ γ ≤ a ^ N := by
      have ha_eq : a = b ^ (-γ) :=
        (b_rpow_neg_weierstrassExponent ha_pos hb_pos hb1.ne').symm
      have hrpow_L : L ^ γ ≤ (b * M * (b ^ N)⁻¹) ^ γ :=
        Real.rpow_le_rpow hL_pos.le hL_lt_bM_scale hγ.1.le
      have hrpow_prod : (b * M * (b ^ N)⁻¹) ^ γ = (b * M) ^ γ * ((b ^ N)⁻¹) ^ γ :=
        Real.mul_rpow (by positivity) (by positivity)
      have haN_eq : ((b ^ N)⁻¹) ^ γ = a ^ N := by
        calc
          ((b ^ N)⁻¹) ^ γ = ((b ^ (N : ℝ))⁻¹) ^ γ := by rw [Real.rpow_natCast]
          _ = (b ^ (-(N : ℝ))) ^ γ := by rw [Real.rpow_neg hb_pos.le]
          _ = b ^ (-(N : ℝ) * γ) := (Real.rpow_mul hb_pos.le _ _).symm
          _ = b ^ (-γ * (N : ℝ)) := by ring_nf
          _ = (b ^ (-γ)) ^ (N : ℝ) := Real.rpow_mul hb_pos.le _ _
          _ = (b ^ (-γ)) ^ N := Real.rpow_natCast _ N
          _ = a ^ N := by rw [← ha_eq]
      calc
        (b * M) ^ (-γ) * L ^ γ
          ≤ (b * M) ^ (-γ) * ((b * M) ^ γ * a ^ N) := by
            rw [← haN_eq, ← hrpow_prod]
            exact mul_le_mul_of_nonneg_left hrpow_L (Real.rpow_nonneg (by positivity) _)
        _ = ((b * M) ^ (-γ) * (b * M) ^ γ) * a ^ N := (mul_assoc _ _ _).symm
        _ = (b * M) ^ (-γ + γ) * a ^ N := by rw [← Real.rpow_add (by positivity)]
        _ = a ^ N := by rw [neg_add_cancel, Real.rpow_zero, one_mul]
    calc
      weierstrassLowerConst a b * L ^ γ
        = 1 / 2 * ((b * M) ^ (-γ) * L ^ γ) := by
          rw [weierstrassLowerConst_eq_scaleFactor]
          dsimp [M, R, γ]
          ring
      _ ≤ 1 / 2 * a ^ N := mul_le_mul_of_nonneg_left haN_ge (by norm_num)
      _ ≤ oscOn (weierstrassFunction a b φ) (Set.Icc u (u + M * (b ^ N)⁻¹)) := hosc_scale
      _ ≤ oscOn (weierstrassFunction a b φ) (Set.Icc u v) := hosc_mono
  · have hvol : MeasureTheory.volume.real (Set.Icc u v) = v - u := Real.volume_real_Icc_of_le huv.le
    have h := oscOn_weierstrassFunction_le hb_inv hab ha1 φ isCompact_Icc.isBounded
      Set.ordConnected_Icc (hvol.symm ▸ sub_pos.mpr huv) (hvol.symm ▸ hvu)
    rwa [hvol] at h

/-- Quantitative uniform two-sided oscillation bounds for `weierstrassFunction a b φ` on every
bounded order-connected subset `J ⊆ ℝ` with `0 < |J| ≤ 1`, with constants depending only on
`(a, b)`. -/
theorem oscOn_weierstrassFunction_bounds {a b : ℝ} (hb_inv : 0 < 1 / b) (hab : 1 / b < a)
    (ha1 : a < 1) (φ : ℕ → ℝ) {J : Set ℝ} (hJ_bdd : Bornology.IsBounded J) (hJO : J.OrdConnected)
    (hJ_pos : 0 < MeasureTheory.volume.real J) (hJ_le : MeasureTheory.volume.real J ≤ 1) :
    weierstrassLowerConst a b * MeasureTheory.volume.real J ^ weierstrassExponent a b ≤
        oscOn (weierstrassFunction a b φ) J ∧
      oscOn (weierstrassFunction a b φ) J ≤
        genWeierstrassHolderConst (2 * Real.pi) a b *
          MeasureTheory.volume.real J ^ weierstrassExponent a b := by
  have ha_pos : 0 < a := hb_inv.trans hab
  have ha_abs : |a| < 1 := by rw [abs_of_pos ha_pos]; exact ha1
  have hne : J.Nonempty := by
    rcases J.eq_empty_or_nonempty with rfl | hne
    · rw [MeasureTheory.measureReal_def, MeasureTheory.measure_empty, ENNReal.toReal_zero] at hJ_pos
      exact (lt_irrefl 0 hJ_pos).elim
    · exact hne
  have hvol : MeasureTheory.volume.real J = sSup J - sInf J :=
    volume_real_ordConnected_eq hJ_bdd hJO hne
  have huv : sInf J < sSup J := sub_pos.mp (hvol ▸ hJ_pos)
  have hvu_le : sSup J - sInf J ≤ 1 := hvol ▸ hJ_le
  have hW_cont : Continuous (weierstrassFunction a b φ) :=
    continuous_weierstrassFunction ha_abs b φ
  have hJ_sub : J ⊆ Set.Icc (sInf J) (sSup J) :=
    subset_Icc_csInf_csSup hJ_bdd.bddBelow hJ_bdd.bddAbove
  have hosc_eq : oscOn (weierstrassFunction a b φ) J =
      oscOn (weierstrassFunction a b φ) (Set.Icc (sInf J) (sSup J)) :=
    oscOn_ordConnected_eq_Icc isCompact_Icc hW_cont.continuousOn hJ_sub hJO hne
  obtain ⟨hlo, hhi⟩ := oscOn_weierstrassFunction_Icc_bounds hb_inv hab ha1 φ huv hvu_le
  exact ⟨by rwa [hvol, hosc_eq], by rwa [hvol, hosc_eq]⟩

/-- For all real parameters `a, b` with `0 < 1 / b < a < 1`, every phase sequence `φ : ℕ → ℝ`, and
every compact order-connected interval `I ⊆ ℝ` with nonempty interior, the inhomogeneous Weierstrass
function `weierstrassFunction a b φ` is strongly uniformly oscillating on `I` with critical Hölder
exponent `weierstrassExponent a b`. -/
theorem isStronglyUniformlyOscillatingOn_weierstrassFunction {a b : ℝ} (hb_inv : 0 < 1 / b)
    (hab : 1 / b < a) (ha1 : a < 1) (φ : ℕ → ℝ) {I : Set ℝ} (hK : IsCompact I)
    (hO : I.OrdConnected) (hI : (interior I).Nonempty) :
    IsStronglyUniformlyOscillatingOn (weierstrassFunction a b φ) I (weierstrassExponent a b) := by
  rw [isStronglyUniformlyOscillatingOn_iff_Icc hK hO hI]
  have ha_pos : 0 < a := hb_inv.trans hab
  have ha_abs : |a| < 1 := by rw [abs_of_pos ha_pos]; exact ha1
  have hbdd_range : Bornology.IsBounded (Set.range (weierstrassFunction a b φ)) :=
    isBounded_range_weierstrassFunction ha_abs b φ
  refine ⟨weierstrassExponent_mem_Ioo hb_inv hab ha1,
    weierstrassLowerConst a b, genWeierstrassHolderConst (2 * Real.pi) a b, 1,
    weierstrassLowerConst_pos (one_div_pos.mp hb_inv),
    genWeierstrassHolderConst_pos (by positivity) hb_inv hab ha1,
    zero_lt_one, fun u v huv _ hvu ↦ ?_⟩
  exact ⟨hbdd_range.subset (Set.image_subset_range _ _),
    oscOn_weierstrassFunction_Icc_bounds hb_inv hab ha1 φ huv hvu⟩

/-! ### 3. Global Hölder regularity and nowhere differentiability -/

/-- Global `weierstrassExponent a b`-Hölder continuity of `weierstrassFunction a b φ` on every
compact order-connected interval `I ⊆ ℝ` with nonempty interior when `0 < 1 / b < a < 1`. -/
theorem exists_holderOnWith_weierstrassFunction {a b : ℝ} (hb_inv : 0 < 1 / b) (hab : 1 / b < a)
    (ha1 : a < 1) (φ : ℕ → ℝ) {I : Set ℝ} (hK : IsCompact I) (hO : I.OrdConnected)
    (hI : (interior I).Nonempty) :
    ∃ C : NNReal,
      HolderOnWith C ⟨weierstrassExponent a b, (weierstrassExponent_mem_Ioo hb_inv hab ha1).1.le⟩
        (weierstrassFunction a b φ) I :=
  (isStronglyUniformlyOscillatingOn_weierstrassFunction hb_inv hab ha1 φ hK hO
    hI).exists_holderOnWith hK hO hI

/-- Global nowhere differentiability of `weierstrassFunction a b φ` on `ℝ` in the supercritical
lacunary regime `0 < 1 / b < a < 1`, uniformly for every phase sequence `φ : ℕ → ℝ`. -/
theorem not_differentiableAt_weierstrassFunction {a b : ℝ} (hb_inv : 0 < 1 / b) (hab : 1 / b < a)
    (ha1 : a < 1) (φ : ℕ → ℝ) (x : ℝ) :
    ¬ DifferentiableAt ℝ (weierstrassFunction a b φ) x := by
  let I : Set ℝ := Set.Icc (x - 1) (x + 1)
  have hx_int : x ∈ interior I := by
    rw [interior_Icc, Set.mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  have hsuo := isStronglyUniformlyOscillatingOn_weierstrassFunction hb_inv hab ha1 φ
    isCompact_Icc Set.ordConnected_Icc ⟨x, hx_int⟩
  exact hsuo.not_differentiableAt isCompact_Icc Set.ordConnected_Icc ⟨x, hx_int⟩ hx_int

end Monofractal
