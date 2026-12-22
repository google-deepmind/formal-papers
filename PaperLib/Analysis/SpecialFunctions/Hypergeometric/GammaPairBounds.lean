module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexGammaPair
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Vertical

/-!
# Stirling Bounds and Analyticity for Complex Gamma Pairs

This module establishes paper-independent analytic and asymptotic properties for the complex
gamma pair `Complex.complexPairGamma` and its `|n|`-normalized holomorphic variant
`Complex.complexPairGammaPos`, under standard Lean axioms.

## Main Results

* `Complex.complexPairGammaPos`: the `|n|`-normalized complex gamma pair, which agrees with
  `Complex.complexPairGamma` off the discrete reflection exceptional locus, satisfies the
  unconditional symmetry `Complex.complexPairGammaPos_neg_right` and the shift identities
  `Complex.complexPairGammaPos_sub_I_add_one_of_re_ne_zero` and
  `Complex.complexPairGammaPos_sub_I_add_one_of_im_mem`, and is holomorphic and nonvanishing on
  the horizontal strip `-2 < x.im < 0`.
* `Complex.exists_norm_Gamma_div_Gamma_rightHalfPlane_le`: uniform right-half-plane Stirling
  ratio bound for `Gamma (s + c₁) / Gamma (s + c₂)`.
* `Complex.exists_norm_complexPairGammaPos_2d_le` and
  `Complex.exists_norm_complexPairGamma_2d_tail_le`: uniform two-dimensional polynomial bounds
  in `(n, z) ∈ ℤ × ℝ`.
* `Complex.exists_norm_complexPairGamma_pair_lowerHalfPlane_le` and
  `Complex.exists_norm_complexPairGamma_pair_vertical_le`: lower-half-plane and vertical-side
  contour closure bounds for
  `complexPairGamma (a + z) (u + y) * complexPairGamma (a - z) (u - y)`.

## References

* Erdal Catak, Mustafa Mullahasanoglu, *More solutions to the decoration transformation*,
  arXiv:2509.11842 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open Filter Topology Set
open scoped Real

/-! ### Section 1: Holomorphic `|n|`-Normalized Complex Gamma Pair -/

/-- The `|n|`-normalized complex gamma pair, obtained by reflecting negative integer indices
via `(-1)^n` so that both gamma arguments use `|n| ≥ 0`. This removes all removable
singularities while agreeing with `complexPairGamma` away from the reflection locus. -/
noncomputable def complexPairGammaPos (x : ℂ) (n : ℤ) : ℂ :=
  (if n < 0 then (-1 : ℂ) ^ n else 1) * complexPairGamma x (|n| : ℤ)

/-- Unapplied definitional equation for `complexPairGammaPos`. -/
theorem complexPairGammaPos_def :
    complexPairGammaPos = fun (x : ℂ) (n : ℤ) ↦
      (if n < 0 then (-1 : ℂ) ^ n else 1) * complexPairGamma x (|n| : ℤ) := by
  rfl

/-- Pointwise definitional equation for `complexPairGammaPos`. -/
@[simp, grind =]
theorem complexPairGammaPos_apply (x : ℂ) (n : ℤ) :
    complexPairGammaPos x n =
      (if n < 0 then (-1 : ℂ) ^ n else 1) * complexPairGamma x (|n| : ℤ) := by
  rfl

/-- For nonnegative `n`, `complexPairGammaPos x n` equals `complexPairGamma x n` unconditionally. -/
theorem complexPairGammaPos_eq_of_nonneg (x : ℂ) {n : ℤ} (hn : 0 ≤ n) :
    complexPairGammaPos x n = complexPairGamma x n := by
  rw [complexPairGammaPos_apply, ite_eq_right_iff.mpr (fun h ↦ absurd hn (not_le.mpr h)),
    one_mul, abs_of_nonneg hn]

/-- `complexPairGammaPos x n` equals `complexPairGamma x n` whenever `(n + I * x) / 2 ∉ ℤ`. -/
theorem complexPairGammaPos_eq_complexPairGamma {x : ℂ} {n : ℤ}
    (hx : ∀ k : ℤ, ((n : ℂ) + I * x) / 2 ≠ (k : ℂ)) :
    complexPairGammaPos x n = complexPairGamma x n := by
  by_cases hn : 0 ≤ n
  · exact complexPairGammaPos_eq_of_nonneg x hn
  · push Not at hn
    rw [complexPairGammaPos_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hn h),
      abs_of_neg hn, complexPairGamma_neg_right hx, ← mul_assoc, ← mul_zpow]
    norm_num

/-- For `x.im < 0`, `complexPairGammaPos x n` agrees with `complexPairGamma x n` whenever the
denominator gamma factor of `complexPairGamma x n` is nonzero. -/
theorem complexPairGammaPos_eq_complexPairGamma_of_im_neg {x : ℂ} {n : ℤ}
    (hx : x.im < 0) (hden : Gamma (1 + ((n : ℂ) - I * x) / 2) ≠ 0) :
    complexPairGammaPos x n = complexPairGamma x n := by
  by_cases hn : 0 ≤ n
  · exact complexPairGammaPos_eq_of_nonneg x hn
  · push Not at hn
    apply complexPairGammaPos_eq_complexPairGamma
    intro k hk
    have hre : ((n : ℝ) - x.im) / 2 = (k : ℝ) := by
      have h := congrArg Complex.re hk
      simp only [add_re, intCast_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub,
        div_ofNat_re] at h
      linarith
    have hlt : n < 2 * k := by exact_mod_cast (show (n : ℝ) < 2 * (k : ℝ) by linarith)
    have hden_eq : 1 + ((n : ℂ) - I * x) / 2 = -((Int.toNat (-(1 + n - k)) : ℕ) : ℂ) := by
      rw [show ((n : ℂ) - I * x) / 2 = (n : ℂ) - ((n : ℂ) + I * x) / 2 by ring, hk]
      have hcast : ((Int.toNat (-(1 + n - k)) : ℕ) : ℂ) = -((1 + n - k : ℤ) : ℂ) := by
        exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -(1 + n - k) by omega)
      rw [hcast]; push_cast; ring
    rw [hden_eq, Gamma_neg_nat_eq_zero] at hden
    exact hden rfl

/-- `complexPairGammaPos x n` equals `complexPairGamma x n` whenever `x.im` is not an integer. -/
theorem complexPairGammaPos_eq_complexPairGamma_of_im_not_int {x : ℂ} {n : ℤ}
    (hx : ∀ k : ℤ, x.im ≠ (k : ℝ)) :
    complexPairGammaPos x n = complexPairGamma x n := by
  apply complexPairGammaPos_eq_complexPairGamma
  intro k hk
  have hre : ((n : ℝ) - x.im) / 2 = (k : ℝ) := by
    have h := congrArg Complex.re hk
    simp only [add_re, intCast_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub,
      div_ofNat_re] at h
    linarith
  exact hx (n - 2 * k) (by push_cast; linarith)

/-- `complexPairGammaPos x n` equals `complexPairGamma x n` whenever `x.re ≠ 0`. -/
theorem complexPairGammaPos_eq_complexPairGamma_of_re_ne_zero {x : ℂ} {n : ℤ} (hx : x.re ≠ 0) :
    complexPairGammaPos x n = complexPairGamma x n := by
  apply complexPairGammaPos_eq_complexPairGamma
  intro k hk
  have him : x.re / 2 = 0 := by
    have h := congrArg Complex.im hk
    simpa [add_im, mul_im, I_re, I_im, div_ofNat_im] using h
  exact hx (by linarith)

/-- Unconditional norm domination `‖complexPairGamma x n‖ ≤ ‖complexPairGammaPos x n‖`.
Whenever `n < 0` and `(n + I * x) / 2 ∈ ℤ`, at least one gamma factor of `complexPairGamma x n`
vanishes in Lean's totalized `Gamma`, making the left-hand side `0`. -/
theorem norm_complexPairGamma_le_norm_complexPairGammaPos (x : ℂ) (n : ℤ) :
    ‖complexPairGamma x n‖ ≤ ‖complexPairGammaPos x n‖ := by
  by_cases hn : 0 ≤ n
  · rw [complexPairGammaPos_eq_of_nonneg x hn]
  · push Not at hn
    by_cases hx : ∀ k : ℤ, ((n : ℂ) + I * x) / 2 ≠ (k : ℂ)
    · rw [complexPairGammaPos_eq_complexPairGamma hx]
    · push Not at hx
      obtain ⟨k, hk⟩ := hx
      have hzero : complexPairGamma x n = 0 := by
        rw [complexPairGamma_apply]
        by_cases hk0 : k ≤ 0
        · have hcast : (k : ℂ) = -((Int.toNat (-k) : ℕ) : ℂ) := by
            have h : ((Int.toNat (-k) : ℕ) : ℂ) = -(k : ℂ) := by
              exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -k by omega)
            rw [h, neg_neg]
          rw [hk, hcast, Gamma_neg_nat_eq_zero, zero_div]
        · have hden_eq :
              1 + ((n : ℂ) - I * x) / 2 = -((Int.toNat (-(1 + n - k)) : ℕ) : ℂ) := by
            rw [show ((n : ℂ) - I * x) / 2 = (n : ℂ) - ((n : ℂ) + I * x) / 2 by ring, hk]
            have hcast : ((Int.toNat (-(1 + n - k)) : ℕ) : ℂ) = -((1 + n - k : ℤ) : ℂ) := by
              exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -(1 + n - k) by omega)
            rw [hcast]; push_cast; ring
          rw [hden_eq, Gamma_neg_nat_eq_zero, div_zero]
      rw [hzero, norm_zero]
      exact norm_nonneg _

/-- On the strip `-2 < x.im < 0`, `complexPairGammaPos x n` is nonvanishing for every `n : ℤ`. -/
theorem complexPairGammaPos_ne_zero {x : ℂ} {n : ℤ} (hlo : -2 < x.im) (hhi : x.im < 0) :
    complexPairGammaPos x n ≠ 0 := by
  rw [complexPairGammaPos_apply]
  have hpre : (if n < 0 then (-1 : ℂ) ^ n else 1) ≠ 0 := by
    split_ifs
    · exact zpow_ne_zero _ (by norm_num)
    · exact one_ne_zero
  refine mul_ne_zero hpre (complexPairGamma_ne_zero ?_ ?_)
  · apply Gamma_ne_zero_of_re_pos
    have hre : (((|n| : ℤ) : ℂ) + I * x).re / 2 = ((|n| : ℝ) - x.im) / 2 := by
      simp only [add_re, intCast_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub]
      push_cast; ring
    rw [div_ofNat_re, hre]; linarith [abs_nonneg (n : ℝ)]
  · apply Gamma_ne_zero_of_re_pos
    have hre : (1 + (((|n| : ℤ) : ℂ) - I * x) / 2).re = 1 + ((|n| : ℝ) + x.im) / 2 := by
      simp only [add_re, one_re, div_ofNat_re, sub_re, intCast_re, mul_re, I_re, zero_mul, I_im,
        one_mul, zero_sub]
      push_cast; ring
    rw [hre]; linarith [abs_nonneg (n : ℝ)]

/-- On the open strip `-2 < x.im < 0`, `x ↦ complexPairGammaPos x n` is holomorphic. -/
theorem analyticOnNhd_complexPairGammaPos (n : ℤ) :
    AnalyticOnNhd ℂ (fun x : ℂ ↦ complexPairGammaPos x n) {x : ℂ | -2 < x.im ∧ x.im < 0} := by
  intro x hx
  have hfn : (fun w : ℂ ↦ complexPairGammaPos w n) =
      fun w ↦ (if n < 0 then (-1 : ℂ) ^ n else 1) *
        (Gamma ((((|n| : ℤ) : ℂ) + I * w) / 2) *
          (Gamma (1 + ((((|n| : ℤ) : ℂ) - I * w) / 2)))⁻¹) := by
    ext w; rw [complexPairGammaPos_apply, complexPairGamma_apply, div_eq_mul_inv]
  rw [hfn]
  let g₁ : ℂ → ℂ := fun w ↦ ((((|n| : ℤ) : ℂ) + I * w) / 2)
  let g₂ : ℂ → ℂ := fun w ↦ 1 + ((((|n| : ℤ) : ℂ) - I * w) / 2)
  have hf1 : AnalyticAt ℂ g₁ x :=
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).div analyticAt_const (by norm_num)
  have hf2 : AnalyticAt ℂ g₂ x :=
    analyticAt_const.add
      ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).div analyticAt_const
        (by norm_num))
  have hnum : AnalyticAt ℂ (fun w : ℂ ↦ Gamma (g₁ w)) x := by
    have hpos : 0 < (g₁ x).re := by
      have hre : (g₁ x).re = ((|n| : ℝ) - x.im) / 2 := by
        simp only [g₁, div_ofNat_re, add_re, intCast_re, mul_re, I_re, zero_mul, I_im, one_mul,
          zero_sub]
        push_cast; ring
      rw [hre]; linarith [abs_nonneg (n : ℝ), hx.2]
    have hne : ∀ k : ℕ, g₁ x ≠ -(k : ℂ) := by
      intro k hk
      have h := congrArg Complex.re hk
      simp only [neg_re, natCast_re] at h
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (analyticAt_Gamma hne).comp hf1
  have hden : AnalyticAt ℂ (fun w : ℂ ↦ (Gamma (g₂ w))⁻¹) x :=
    (differentiable_one_div_Gamma.analyticAt (g₂ x)).comp hf2
  exact analyticAt_const.mul (hnum.mul hden)

/-- Unconditional index-negation symmetry for `complexPairGammaPos`. -/
theorem complexPairGammaPos_neg_right (x : ℂ) (n : ℤ) :
    complexPairGammaPos x (-n) = (-1 : ℂ) ^ n * complexPairGammaPos x n := by
  simp only [complexPairGammaPos_apply, abs_neg]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ absurd hn h),
      one_mul, ← mul_assoc, ← mul_zpow]
    norm_num
  · simp
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (neg_lt_zero.mpr hn) h),
      ite_eq_right_iff.mpr (fun h ↦ by omega), one_mul, zpow_neg]
    have hinv : ((-1 : ℂ) ^ n)⁻¹ = (-1 : ℂ) ^ n := by
      apply inv_eq_of_mul_eq_one_right
      rw [← mul_zpow]; norm_num
    rw [hinv]

/-- Shift identity in `(x, n) ↦ (x - I, n + 1)` off the imaginary axis `x.re = 0`. -/
theorem complexPairGammaPos_sub_I_add_one_of_re_ne_zero {x : ℂ} (hx : x.re ≠ 0) (n : ℤ) :
    complexPairGammaPos (x - I) (n + 1) = (((n : ℂ) + I * x) / 2) * complexPairGammaPos x n := by
  have hx' : (x - I).re ≠ 0 := by simpa using hx
  rw [complexPairGammaPos_eq_complexPairGamma_of_re_ne_zero hx',
    complexPairGammaPos_eq_complexPairGamma_of_re_ne_zero hx,
    complexPairGamma_apply, complexPairGamma_apply]
  have hnum : ((((n + 1 : ℤ) : ℂ) + I * (x - I)) / 2) = (((n : ℂ) + I * x) / 2) + 1 := by
    push_cast; linear_combination -(1 / 2 : ℂ) * I_sq
  have hden : 1 + ((((n + 1 : ℤ) : ℂ) - I * (x - I)) / 2) = 1 + ((n : ℂ) - I * x) / 2 := by
    push_cast; linear_combination (1 / 2 : ℂ) * I_sq
  have hne : ((n : ℂ) + I * x) / 2 ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [div_ofNat_im, add_im, intCast_im, mul_im, I_re, zero_mul, I_im, one_mul, zero_add,
      zero_im] at him
    exact hx (by linarith)
  rw [hnum, hden, Gamma_add_one _ hne, mul_div_assoc]

/-- Shift identity in `(x, n) ↦ (x - I, n + 1)` on the horizontal strip `-1 < x.im < 0`,
obtained by analytic continuation from `x.re ≠ 0`. -/
theorem complexPairGammaPos_sub_I_add_one_of_im_mem {x : ℂ} (hlo : -1 < x.im) (hhi : x.im < 0)
    (n : ℤ) :
    complexPairGammaPos (x - I) (n + 1) = (((n : ℂ) + I * x) / 2) * complexPairGammaPos x n := by
  by_cases hx : x.re ≠ 0
  · exact complexPairGammaPos_sub_I_add_one_of_re_ne_zero hx n
  · push Not at hx
    let shift : ℂ → ℂ := fun w ↦ w - I
    let f₁ : ℂ → ℂ := fun w ↦ complexPairGammaPos (shift w) (n + 1)
    let f₂ : ℂ → ℂ := fun w ↦ (((n : ℂ) + I * w) / 2) * complexPairGammaPos w n
    have hcont₁ : ContinuousAt f₁ x := by
      have ha : AnalyticAt ℂ (fun w ↦ complexPairGammaPos w (n + 1)) (shift x) :=
        analyticOnNhd_complexPairGammaPos (n + 1) (shift x)
          ⟨by simp [shift]; linarith, by simp [shift]; linarith⟩
      have hsh : ContinuousAt shift x := by fun_prop
      exact ha.continuousAt.comp hsh
    have hcont₂ : ContinuousAt f₂ x := by
      have ha : AnalyticAt ℂ (fun w ↦ complexPairGammaPos w n) x :=
        analyticOnNhd_complexPairGammaPos n x ⟨by linarith, hhi⟩
      exact (by fun_prop : ContinuousAt (fun w : ℂ ↦ (((n : ℂ) + I * w) / 2)) x).mul ha.continuousAt
    let u : ℕ → ℂ := fun k ↦ x + (((1 : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ)
    have hu : Tendsto u atTop (𝓝 x) := by
      have h0C : Tendsto (fun k : ℕ ↦ (((1 : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) :=
        (continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [u] using tendsto_const_nhds.add h0C
    have hlim₁ : Tendsto (f₁ ∘ u) atTop (𝓝 (f₁ x)) := hcont₁.tendsto.comp hu
    have hlim₂ : Tendsto (f₂ ∘ u) atTop (𝓝 (f₂ x)) := hcont₂.tendsto.comp hu
    have heq : f₁ ∘ u = f₂ ∘ u := by
      ext k
      have huk : (u k).re ≠ 0 := by simp only [u, add_re, hx, ofReal_re, zero_add]; positivity
      exact complexPairGammaPos_sub_I_add_one_of_re_ne_zero huk n
    rw [heq] at hlim₁
    exact tendsto_nhds_unique hlim₁ hlim₂

/-! ### Section 2: Right-Half-Plane Sectorial Stirling Ratio Bounds -/

private lemma norm_Gamma_sub_mul_I (a b : ℝ) :
    ‖Gamma ((a : ℂ) - (b : ℂ) * I)‖ = ‖Gamma ((a : ℂ) + (b : ℂ) * I)‖ := by
  have hconj : starRingEnd ℂ ((a : ℂ) + (b : ℂ) * I) = (a : ℂ) - (b : ℂ) * I := by
    simp [sub_eq_add_neg]
  rw [← hconj, Gamma_conj, RCLike.norm_conj]

private lemma arg_mem_Ioo_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    w.arg ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))

private lemma abs_log_norm_Gamma_sub_stirling_le_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    |Real.log ‖Gamma z‖ - ((z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re +
      Real.log (2 * Real.pi) / 2)| ≤ 2 / ‖z‖ := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rw [← TauCeti.stirlingRemainder_re (Or.inl hz)]
  calc |(TauCeti.stirlingRemainder z).re|
      ≤ ‖TauCeti.stirlingRemainder z‖ := abs_re_le_norm _
    _ ≤ 1 / (6 * ‖z‖) := (TauCeti.norm_stirlingRemainder_lt_of_re_nonneg hz.le hz0).le
    _ ≤ 2 / ‖z‖ := by rw [div_le_div_iff₀ (by positivity) hnorm]; linarith

private lemma abs_log_norm_add_sub_log_norm_le {s c : ℂ} (hs : 0 < ‖s‖)
    (hcs : ‖c‖ ≤ ‖s‖ / 2) :
    |Real.log ‖s + c‖ - Real.log ‖s‖| ≤ 2 * ‖c‖ / ‖s‖ := by
  have h1 : ‖s‖ - ‖c‖ ≤ ‖s + c‖ := by
    simpa [sub_neg_eq_add, norm_neg] using norm_sub_norm_le s (-c)
  have hsc_pos : 0 < ‖s + c‖ := by linarith
  have hr_nonneg : 0 ≤ ‖c‖ / ‖s‖ := div_nonneg (norm_nonneg _) hs.le
  have hr_le : ‖c‖ / ‖s‖ ≤ 1 / 2 := (div_le_iff₀ hs).mpr (by linarith)
  rw [← Real.log_div hsc_pos.ne' hs.ne', abs_le]
  constructor
  · have hlow : 1 - ‖c‖ / ‖s‖ ≤ ‖s + c‖ / ‖s‖ := by
      have hdiv := div_le_div_of_nonneg_right h1 hs.le
      rwa [sub_div, div_self hs.ne'] at hdiv
    have h1r_pos : 0 < 1 - ‖c‖ / ‖s‖ := by linarith
    have hlog1 : Real.log (1 - ‖c‖ / ‖s‖) ≤ Real.log (‖s + c‖ / ‖s‖) :=
      Real.log_le_log h1r_pos hlow
    have hinv_le : (1 - ‖c‖ / ‖s‖)⁻¹ ≤ 1 + 2 * (‖c‖ / ‖s‖) := by
      rw [inv_le_iff_one_le_mul₀ h1r_pos]; nlinarith
    have hlog2 : Real.log ((1 - ‖c‖ / ‖s‖)⁻¹) ≤ 2 * (‖c‖ / ‖s‖) :=
      calc Real.log ((1 - ‖c‖ / ‖s‖)⁻¹)
          ≤ Real.log (1 + 2 * (‖c‖ / ‖s‖)) := Real.log_le_log (inv_pos.mpr h1r_pos) hinv_le
        _ ≤ (1 + 2 * (‖c‖ / ‖s‖)) - 1 := Real.log_le_sub_one_of_pos (by linarith)
        _ = 2 * (‖c‖ / ‖s‖) := by ring
    rw [Real.log_inv] at hlog2
    linarith [show 2 * ‖c‖ / ‖s‖ = 2 * (‖c‖ / ‖s‖) by ring]
  · have hup : ‖s + c‖ / ‖s‖ ≤ 1 + ‖c‖ / ‖s‖ := by
      have hdiv := div_le_div_of_nonneg_right (norm_add_le s c) hs.le
      rwa [add_div, div_self hs.ne'] at hdiv
    calc Real.log (‖s + c‖ / ‖s‖)
        ≤ Real.log (1 + ‖c‖ / ‖s‖) := Real.log_le_log (div_pos hsc_pos hs) hup
      _ ≤ (1 + ‖c‖ / ‖s‖) - 1 := Real.log_le_sub_one_of_pos (by linarith)
      _ = ‖c‖ / ‖s‖ := by ring
      _ ≤ 2 * ‖c‖ / ‖s‖ := by
        linarith [div_nonneg (norm_nonneg c) hs.le,
          show 2 * ‖c‖ / ‖s‖ = 2 * (‖c‖ / ‖s‖) by ring]

private lemma abs_arg_add_sub_arg_le {s c : ℂ} (hs_re : 0 < s.re) (hcs : ‖c‖ ≤ ‖s‖ / 2) :
    |(s + c).arg - s.arg| ≤ 2 * ‖c‖ / ‖s‖ := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_re
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  set w : ℂ := 1 + c / s
  have hw_re : 1 / 2 ≤ w.re := by
    have hnorm : ‖c / s‖ ≤ 1 / 2 := by rw [norm_div]; exact (div_le_iff₀ hs_pos).mpr (by linarith)
    have : w.re = 1 + (c / s).re := by simp [w]
    linarith [neg_abs_le (c / s).re, abs_re_le_norm (c / s)]
  have hw_pos : 0 < w.re := by linarith
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_pos
  have hprod : s * w = s + c := by simp only [w, mul_add, mul_one, mul_div_cancel₀ _ hs0]
  have harg_s := arg_mem_Ioo_of_re_pos hs_re
  have harg_w := arg_mem_Ioo_of_re_pos hw_pos
  have hsum_mem : s.arg + w.arg ∈ Ioc (-Real.pi) Real.pi := by
    constructor <;> linarith [harg_s.1, harg_s.2, harg_w.1, harg_w.2]
  have harg_mul : (s + c).arg = s.arg + w.arg := by
    rw [← hprod, (arg_mul_eq_add_arg_iff hs0 hw0).mpr hsum_mem]
  have hw_atan : w.arg = Real.arctan (w.im / w.re) := by
    rw [← Real.arctan_tan harg_w.1 harg_w.2, tan_arg]
  rw [harg_mul, add_sub_cancel_left, hw_atan]
  calc |Real.arctan (w.im / w.re)|
      ≤ |w.im / w.re| := Real.abs_arctan_le_abs
    _ = |(c / s).im| / w.re := by rw [abs_div, abs_of_pos hw_pos]; simp [w]
    _ ≤ ‖c / s‖ / (1 / 2) := by gcongr; exact abs_im_le_norm (c / s)
    _ = 2 * ‖c‖ / ‖s‖ := by rw [norm_div]; ring

private lemma abs_log_norm_Gamma_shift_le {R : ℝ} (hR : 0 ≤ R) {c s : ℂ}
    (hc : ‖c‖ ≤ R) (hs : 2 * R + 2 ≤ s.re) :
    |Real.log ‖Gamma (s + c)‖ -
      (((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re + Real.log (2 * Real.pi) / 2) +
        c.re * Real.log ‖s‖)| ≤ 2 + (7 + Real.pi) * R := by
  have hs_re : 0 < s.re := by linarith
  have hs_norm : 2 * R + 2 ≤ ‖s‖ := le_trans hs (re_le_norm s)
  have hs_pos : 0 < ‖s‖ := by linarith
  have hcs : ‖c‖ ≤ ‖s‖ / 2 := by linarith
  have hsc_pos_re : 0 < (s + c).re := by
    have : -‖c‖ ≤ c.re := neg_le_of_abs_le (abs_re_le_norm c)
    simp only [add_re]; linarith
  have hsc_norm : 1 ≤ ‖s + c‖ := by
    have : -‖c‖ ≤ c.re := neg_le_of_abs_le (abs_re_le_norm c)
    have := re_le_norm (s + c)
    simp only [add_re] at this; linarith
  set S₁ : ℝ := ((s + c).re - 1 / 2) * Real.log ‖s + c‖ - (s + c).im * (s + c).arg - (s + c).re +
    Real.log (2 * Real.pi) / 2
  set S₀ : ℝ := ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re +
    Real.log (2 * Real.pi) / 2) + c.re * Real.log ‖s‖
  have hstir2 : |Real.log ‖Gamma (s + c)‖ - S₁| ≤ 2 :=
    calc |Real.log ‖Gamma (s + c)‖ - S₁| ≤ 2 / ‖s + c‖ :=
          abs_log_norm_Gamma_sub_stirling_le_of_re_pos hsc_pos_re
      _ ≤ 2 / 1 := by gcongr
      _ = 2 := by norm_num
  have hdiff_id : S₁ - S₀ = (s.re + c.re - 1 / 2) * (Real.log ‖s + c‖ - Real.log ‖s‖) -
      s.im * ((s + c).arg - s.arg) - c.im * (s + c).arg - c.re := by
    simp only [S₁, S₀, add_re, add_im]; ring
  have ht1 : |(s.re + c.re - 1 / 2) * (Real.log ‖s + c‖ - Real.log ‖s‖)| ≤ 4 * R := by
    rw [abs_mul]
    have hcoeff : |s.re + c.re - 1 / 2| ≤ 2 * ‖s‖ := by
      have h1 := abs_le.mp (abs_re_le_norm s)
      have h2 := abs_le.mp (abs_re_le_norm c)
      rw [abs_le]; constructor <;> linarith
    calc |s.re + c.re - 1 / 2| * |Real.log ‖s + c‖ - Real.log ‖s‖|
        ≤ (2 * ‖s‖) * (2 * ‖c‖ / ‖s‖) := by
          gcongr; exact abs_log_norm_add_sub_log_norm_le hs_pos hcs
      _ = 4 * ‖c‖ := by field_simp; ring
      _ ≤ 4 * R := by linarith
  have ht2 : |s.im * ((s + c).arg - s.arg)| ≤ 2 * R := by
    rw [abs_mul]
    calc |s.im| * |(s + c).arg - s.arg|
        ≤ ‖s‖ * (2 * ‖c‖ / ‖s‖) := by
          gcongr
          · exact abs_im_le_norm s
          · exact abs_arg_add_sub_arg_le hs_re hcs
      _ = 2 * ‖c‖ := by field_simp
      _ ≤ 2 * R := by linarith
  have ht3 : |c.im * (s + c).arg| ≤ Real.pi * R := by
    rw [abs_mul]
    calc |c.im| * |(s + c).arg| ≤ R * Real.pi := by
          gcongr
          · exact le_trans (abs_im_le_norm c) hc
          · exact abs_arg_le_pi _
      _ = Real.pi * R := mul_comm _ _
  have ht4 : |c.re| ≤ R := le_trans (abs_re_le_norm c) hc
  have hmain : |S₁ - S₀| ≤ (7 + Real.pi) * R := by
    rw [hdiff_id]
    have htri := abs_sub ((s.re + c.re - 1 / 2) * (Real.log ‖s + c‖ - Real.log ‖s‖) -
      s.im * ((s + c).arg - s.arg) - c.im * (s + c).arg) c.re
    have htri2 := abs_sub ((s.re + c.re - 1 / 2) * (Real.log ‖s + c‖ - Real.log ‖s‖) -
      s.im * ((s + c).arg - s.arg)) (c.im * (s + c).arg)
    have htri3 := abs_sub ((s.re + c.re - 1 / 2) * (Real.log ‖s + c‖ - Real.log ‖s‖))
      (s.im * ((s + c).arg - s.arg))
    linarith
  have hsplit := abs_add_le (Real.log ‖Gamma (s + c)‖ - S₁) (S₁ - S₀)
  rw [show Real.log ‖Gamma (s + c)‖ - S₀ = (Real.log ‖Gamma (s + c)‖ - S₁) + (S₁ - S₀) by ring]
  linarith

/-- Uniform right-half-plane Stirling ratio bound: for bounded shifts `‖c₁‖, ‖c₂‖ ≤ R` and
`s.re ≥ 2 * R + 2`, the ratio `‖Gamma (s + c₁) / Gamma (s + c₂)‖` is bounded uniformly by
`C * ‖s‖ ^ (c₁.re - c₂.re)`. -/
theorem exists_norm_Gamma_div_Gamma_rightHalfPlane_le (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ c₁ c₂ : ℂ, ‖c₁‖ ≤ R → ‖c₂‖ ≤ R → ∀ s : ℂ, 2 * R + 2 ≤ s.re →
      ‖Gamma (s + c₁) / Gamma (s + c₂)‖ ≤ C * ‖s‖ ^ (c₁.re - c₂.re) := by
  refine ⟨Real.exp (2 * (2 + (7 + Real.pi) * R)), Real.exp_pos _, ?_⟩
  intro c₁ c₂ hc₁ hc₂ s hs
  have hs_pos : 0 < ‖s‖ := lt_of_lt_of_le (by linarith) (re_le_norm s)
  have hg1_pos : 0 < ‖Gamma (s + c₁)‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by
    have : -‖c₁‖ ≤ c₁.re := neg_le_of_abs_le (abs_re_le_norm c₁)
    simp only [add_re]; linarith))
  have hg2_pos : 0 < ‖Gamma (s + c₂)‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by
    have : -‖c₂‖ ≤ c₂.re := neg_le_of_abs_le (abs_re_le_norm c₂)
    simp only [add_re]; linarith))
  have h1 := abs_le.mp (abs_log_norm_Gamma_shift_le hR hc₁ hs)
  have h2 := abs_le.mp (abs_log_norm_Gamma_shift_le hR hc₂ hs)
  have hdiff : Real.log ‖Gamma (s + c₁)‖ - Real.log ‖Gamma (s + c₂)‖ ≤
      2 * (2 + (7 + Real.pi) * R) + (c₁.re - c₂.re) * Real.log ‖s‖ := by linarith
  rw [norm_div, ← Real.exp_log (div_pos hg1_pos hg2_pos), Real.log_div hg1_pos.ne' hg2_pos.ne']
  calc Real.exp (Real.log ‖Gamma (s + c₁)‖ - Real.log ‖Gamma (s + c₂)‖)
      ≤ Real.exp (2 * (2 + (7 + Real.pi) * R) + (c₁.re - c₂.re) * Real.log ‖s‖) :=
        Real.exp_le_exp.mpr hdiff
    _ = Real.exp (2 * (2 + (7 + Real.pi) * R)) * Real.exp ((c₁.re - c₂.re) * Real.log ‖s‖) :=
        Real.exp_add _ _
    _ = Real.exp (2 * (2 + (7 + Real.pi) * R)) * ‖s‖ ^ (c₁.re - c₂.re) := by
        rw [Real.rpow_def_of_pos hs_pos, mul_comm (Real.log ‖s‖)]

/-! ### Section 3: Uniform 2D `(n, z) ∈ ℤ × ℝ` Bounds -/

private lemma exists_vertical_strip_Gamma_bounds_aux (a₀ a₁ : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ a ∈ Icc a₀ a₁, ∀ b : ℝ, 1 ≤ |b| →
        c₁ * |b| ^ (a - 1 / 2) * Real.exp (-Real.pi * |b| / 2) ≤
          ‖Gamma ((a : ℂ) + (b : ℂ) * I)‖ ∧
        ‖Gamma ((a : ℂ) + (b : ℂ) * I)‖ ≤
          c₂ * |b| ^ (a - 1 / 2) * Real.exp (-Real.pi * |b| / 2) := by
  by_cases ha : a₁ < a₀
  · exact ⟨1, 1, one_pos, one_pos, fun _ hm ↦ by linarith [hm.1, hm.2]⟩
  · push Not at ha
    obtain ⟨C, T, hT⟩ := TauCeti.exists_abs_log_norm_Gamma_vertical_sub_le a₀ a₁
    set T₁ : ℝ := max T 1
    set C₁ : ℝ := max |C| 0
    have hT₁ : 1 ≤ T₁ := le_max_right _ _
    have hC₁ : 0 ≤ C₁ := le_max_right _ _
    have hC_le : C ≤ C₁ := le_trans (le_abs_self C) (le_max_left _ _)
    set c₁_tail : ℝ := Real.exp (Real.log (2 * Real.pi) / 2 - C₁)
    set c₂_tail : ℝ := Real.exp (Real.log (2 * Real.pi) / 2 + C₁)
    have hne_of_im : ∀ (a b : ℝ), b ≠ 0 → ∀ k : ℕ, (a : ℂ) + (b : ℂ) * I ≠ -(k : ℂ) := by
      intro a b hb k hk
      exact hb (by simpa using congrArg Complex.im hk)
    set K : Set (ℝ × ℝ) := Icc a₀ a₁ ×ˢ (Icc (-T₁) (-1) ∪ Icc 1 T₁)
    have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc)
    have hK_nonempty : K.Nonempty := ⟨(a₀, 1), ⟨left_mem_Icc.mpr ha, Or.inr ⟨le_rfl, hT₁⟩⟩⟩
    let g : ℝ × ℝ → ℝ := fun p ↦
      ‖Gamma ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ /
        (|p.2| ^ (p.1 - 1 / 2) * Real.exp (-Real.pi * |p.2| / 2))
    have hK_abs : ∀ p ∈ K, 1 ≤ |p.2| := by
      intro p hp
      rcases hp.2 with h | h
      · rw [abs_of_neg (by linarith [h.2])]; linarith [h.2]
      · rw [abs_of_pos (by linarith [h.1])]; exact h.1
    have hg_pos : ∀ p ∈ K, 0 < g p := fun p hp ↦
      div_pos (norm_pos_iff.mpr (Gamma_ne_zero (hne_of_im p.1 p.2
        (abs_pos.mp (by linarith [hK_abs p hp])))))
        (mul_pos (Real.rpow_pos_of_pos (by linarith [hK_abs p hp]) _) (Real.exp_pos _))
    have hg_cont : ContinuousOn g K := by
      refine ContinuousOn.div (ContinuousOn.norm fun p hp ↦ ?_)
        ((ContinuousOn.rpow (by fun_prop) (by fun_prop) fun p hp ↦
          Or.inl (lt_of_lt_of_le one_pos (hK_abs p hp)).ne').mul (by fun_prop))
        (fun p hp ↦ (mul_pos (Real.rpow_pos_of_pos (by linarith [hK_abs p hp]) _)
          (Real.exp_pos _)).ne')
      let emb : ℝ × ℝ → ℂ := fun q ↦ (q.1 : ℂ) + (q.2 : ℂ) * I
      have hG : ContinuousAt Gamma (emb p) :=
        (differentiableAt_Gamma _ (hne_of_im p.1 p.2
          (abs_pos.mp (by linarith [hK_abs p hp])))).continuousAt
      have harg : ContinuousAt emb p := by fun_prop
      exact (hG.comp harg).continuousWithinAt
    obtain ⟨p_min, hp_min_mem, hp_min⟩ := hK_comp.exists_isMinOn hK_nonempty hg_cont
    obtain ⟨p_max, _, hp_max⟩ := hK_comp.exists_isMaxOn hK_nonempty hg_cont
    refine ⟨min c₁_tail (g p_min), max c₂_tail (g p_max),
      lt_min (Real.exp_pos _) (hg_pos p_min hp_min_mem),
      lt_max_of_lt_left (Real.exp_pos _), ?_⟩
    intro a hmem b hb
    have hb_pos : 0 < |b| := by linarith
    by_cases hbig : T₁ ≤ |b|
    · set s : ℂ := (a : ℂ) + (b : ℂ) * I
      have hG_pos : 0 < ‖Gamma s‖ :=
        norm_pos_iff.mpr (Gamma_ne_zero (hne_of_im a b (abs_pos.mp hb_pos)))
      have hbd := abs_le.mp (hT s (by simpa [s] using hmem)
        (by simpa [s] using le_trans (le_max_left _ _) hbig))
      simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add] at hbd
      have hC_div : C / |b| ≤ C₁ :=
        calc C / |b| ≤ C₁ / |b| := div_le_div_of_nonneg_right hC_le hb_pos.le
          _ ≤ C₁ / 1 := div_le_div_of_nonneg_left hC₁ one_pos hb
          _ = C₁ := div_one _
      have hexp_eq : ∀ d : ℝ,
          Real.exp ((a - 1 / 2) * Real.log |b| - Real.pi * |b| / 2 + d) =
          Real.exp d * |b| ^ (a - 1 / 2) * Real.exp (-Real.pi * |b| / 2) := by
        intro d; rw [Real.rpow_def_of_pos hb_pos, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      constructor
      · calc min c₁_tail (g p_min) * |b| ^ (a - 1 / 2) * Real.exp (-Real.pi * |b| / 2)
            ≤ c₁_tail * |b| ^ (a - 1 / 2) * Real.exp (-Real.pi * |b| / 2) := by
              gcongr; exact min_le_left _ _
          _ = Real.exp ((a - 1 / 2) * Real.log |b| - Real.pi * |b| / 2 +
                (Real.log (2 * Real.pi) / 2 - C₁)) := (hexp_eq _).symm
          _ ≤ Real.exp (Real.log ‖Gamma s‖) := Real.exp_le_exp.mpr (by linarith)
          _ = ‖Gamma s‖ := Real.exp_log hG_pos
      · calc ‖Gamma s‖ = Real.exp (Real.log ‖Gamma s‖) := (Real.exp_log hG_pos).symm
          _ ≤ Real.exp ((a - 1 / 2) * Real.log |b| - Real.pi * |b| / 2 +
                (Real.log (2 * Real.pi) / 2 + C₁)) := Real.exp_le_exp.mpr (by linarith)
          _ = c₂_tail * |b| ^ (a - 1 / 2) * Real.exp (-Real.pi * |b| / 2) := hexp_eq _
          _ ≤ max c₂_tail (g p_max) * |b| ^ (a - 1 / 2) * Real.exp (-Real.pi * |b| / 2) := by
              gcongr; exact le_max_left _ _
    · push Not at hbig
      have hK_mem : (a, b) ∈ K := ⟨hmem, by
        rcases le_or_gt 0 b with hb0 | hb0
        · right; rw [abs_of_nonneg hb0] at hb hbig; exact ⟨hb, hbig.le⟩
        · left; rw [abs_of_neg hb0] at hb hbig; exact ⟨by linarith, by linarith⟩⟩
      have hden_pos : 0 < |b| ^ (a - 1 / 2) * Real.exp (-Real.pi * |b| / 2) :=
        mul_pos (Real.rpow_pos_of_pos hb_pos _) (Real.exp_pos _)
      have hlo' : g p_min * |b| ^ (a - 1 / 2) * Real.exp (-Real.pi * |b| / 2) ≤
          ‖Gamma ((a : ℂ) + (b : ℂ) * I)‖ := by
        rw [mul_assoc]; exact (le_div_iff₀ hden_pos).mp (hp_min hK_mem)
      have hhi' : ‖Gamma ((a : ℂ) + (b : ℂ) * I)‖ ≤
          g p_max * |b| ^ (a - 1 / 2) * Real.exp (-Real.pi * |b| / 2) := by
        rw [mul_assoc]; exact (div_le_iff₀ hden_pos).mp (hp_max hK_mem)
      exact ⟨le_trans (by gcongr; exact min_le_right _ _) hlo',
        le_trans hhi' (by gcongr; exact le_max_right _ _)⟩

private lemma rpow_le_const_mul_rpow {x y α α₀ α₁ κ₁ κ₂ : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hlo : κ₁ * y ≤ x) (hhi : x ≤ κ₂ * y) (hα₀ : α₀ ≤ α) (hα₁ : α ≤ α₁) :
    x ^ α ≤ max (max (κ₁ ^ α₀) (κ₁ ^ α₁)) (max (κ₂ ^ α₀) (κ₂ ^ α₁)) * y ^ α := by
  have hpow : ∀ κ : ℝ, 0 < κ → κ ^ α ≤ max (κ ^ α₀) (κ ^ α₁) := fun κ hκ ↦ by
    by_cases h1 : 1 ≤ κ
    · exact le_trans (Real.rpow_le_rpow_of_exponent_le h1 hα₁) (le_max_right _ _)
    · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hκ (le_of_not_ge h1) hα₀) (le_max_left _ _)
  have hy_nn : 0 ≤ y ^ α := Real.rpow_nonneg hy.le α
  by_cases hα : 0 ≤ α
  · have h1 : x ^ α ≤ κ₂ ^ α * y ^ α := by
      simpa [Real.mul_rpow hκ₂.le hy.le] using Real.rpow_le_rpow hx.le hhi hα
    exact le_trans h1 (mul_le_mul_of_nonneg_right
      (le_trans (hpow κ₂ hκ₂) (le_max_right _ _)) hy_nn)
  · push Not at hα
    have h1 : x ^ α ≤ κ₁ ^ α * y ^ α := by
      simpa [Real.mul_rpow hκ₁.le hy.le] using
        Real.rpow_le_rpow_of_nonpos (mul_pos hκ₁ hy) hlo hα.le
    exact le_trans h1 (mul_le_mul_of_nonneg_right
      (le_trans (hpow κ₁ hκ₁) (le_max_left _ _)) hy_nn)

private lemma norm_complexPairGammaPos_eq_ratio (a : ℂ) (n : ℤ) (z : ℝ) :
    ‖complexPairGammaPos (a + (z : ℂ)) n‖ =
      ‖Gamma ((((|n| : ℝ) - a.im) / 2 : ℝ) + (((a.re + z) / 2 : ℝ) : ℂ) * I) /
        Gamma ((1 + ((|n| : ℝ) + a.im) / 2 : ℝ) + (((a.re + z) / 2 : ℝ) : ℂ) * I)‖ := by
  rw [complexPairGammaPos_apply, norm_mul]
  have hpre : ‖(if n < 0 then (-1 : ℂ) ^ n else 1)‖ = 1 := by split_ifs <;> simp
  rw [hpre, one_mul, complexPairGamma_apply, norm_div, norm_div]
  have hnum : ((((|n| : ℤ) : ℂ) + I * (a + (z : ℂ))) / 2) =
      (((|n| : ℝ) - a.im) / 2 : ℝ) + (((a.re + z) / 2 : ℝ) : ℂ) * I := by
    apply Complex.ext
    · simp [div_ofNat_re]; ring
    · simp [div_ofNat_im]
  have hden : 1 + ((((|n| : ℤ) : ℂ) - I * (a + (z : ℂ))) / 2) =
      ((1 + ((|n| : ℝ) + a.im) / 2 : ℝ) : ℂ) - (((a.re + z) / 2 : ℝ) : ℂ) * I := by
    apply Complex.ext
    · simp [div_ofNat_re]
    · simp [div_ofNat_im]; ring
  rw [hnum, hden, norm_Gamma_sub_mul_I]

private lemma exists_norm_complexPairGammaPos_large_n (R : ℝ) (hR : 0 ≤ R) (lo hi : ℝ) :
    ∃ C > 0, ∀ a : ℂ, |a.re| ≤ R → lo ≤ a.im → a.im ≤ hi →
      ∀ (n : ℤ) (z : ℝ), (4 * (|lo| + |hi| + 2) + 4 : ℝ) ≤ |(n : ℝ)| →
        ‖complexPairGammaPos (a + (z : ℂ)) n‖ ≤ C * (1 + |(n : ℝ)| + |z|) ^ (-1 - a.im) := by
  set M : ℝ := |lo| + |hi| + 2
  have hM_def : M = |lo| + |hi| + 2 := rfl
  have hM : 0 ≤ M := by positivity
  obtain ⟨C₀, hC₀, hst⟩ := exists_norm_Gamma_div_Gamma_rightHalfPlane_le M hM
  set κ₁ : ℝ := 1 / (8 * (2 * R + 3))
  set κ₂ : ℝ := 1 + R / 2
  have hκ₁ : 0 < κ₁ := by positivity
  have hκ₂ : 0 < κ₂ := by positivity
  set K : ℝ := max (max (κ₁ ^ (-1 - hi)) (κ₁ ^ (-1 - lo)))
    (max (κ₂ ^ (-1 - hi)) (κ₂ ^ (-1 - lo)))
  have hK : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hκ₁ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C₀ * K, mul_pos hC₀ hK, ?_⟩
  intro a hare hlo hhi n z hn
  rw [norm_complexPairGammaPos_eq_ratio]
  set s : ℂ := ((|(n : ℝ)| / 2 : ℝ) : ℂ) + (((a.re + z) / 2 : ℝ) : ℂ) * I
  set c₁ : ℂ := ((-a.im / 2 : ℝ) : ℂ)
  set c₂ : ℂ := ((1 + a.im / 2 : ℝ) : ℂ)
  have harg1 : ((((|n| : ℝ) - a.im) / 2 : ℝ) : ℂ) + (((a.re + z) / 2 : ℝ) : ℂ) * I = s + c₁ := by
    apply Complex.ext
    · simp [s, c₁]; ring
    · simp [s, c₁]
  have harg2 : ((1 + ((|n| : ℝ) + a.im) / 2 : ℝ) : ℂ) + (((a.re + z) / 2 : ℝ) : ℂ) * I =
      s + c₂ := by
    apply Complex.ext
    · simp [s, c₂]; ring
    · simp [s, c₂]
  rw [harg1, harg2]
  have habs_aim : |a.im| ≤ |lo| + |hi| :=
    abs_le.mpr ⟨by linarith [neg_abs_le lo, abs_nonneg hi],
      by linarith [le_abs_self hi, abs_nonneg lo]⟩
  have hc₁ : ‖c₁‖ ≤ M := by
    simp only [c₁, norm_real, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hc₂ : ‖c₂‖ ≤ M := by
    simp only [c₂, norm_real, Real.norm_eq_abs]
    have htri := abs_add_le (1 : ℝ) (a.im / 2)
    rw [abs_of_pos one_pos, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    linarith
  have hs_re : 2 * M + 2 ≤ s.re := by simp [s]; linarith
  have hratio := hst c₁ c₂ hc₁ hc₂ s hs_re
  rw [show c₁.re - c₂.re = -1 - a.im by simp [c₁, c₂]; ring] at hratio
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by linarith
  have hs_pos : 0 < ‖s‖ := lt_of_lt_of_le (by linarith) (re_le_norm s)
  have hy_pos : 0 < 1 + |(n : ℝ)| + |z| := by positivity
  have hs_hi : ‖s‖ ≤ κ₂ * (1 + |(n : ℝ)| + |z|) := by
    have h1 := norm_le_abs_re_add_abs_im s
    have hre : |s.re| = |(n : ℝ)| / 2 := by
      simp [s, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |(n : ℝ)| / 2)]
    have him : |s.im| ≤ (R + |z|) / 2 := by
      simp only [s, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_add_le a.re z]
    have : κ₂ * (1 + |(n : ℝ)| + |z|) = (1 + R / 2) * (1 + |(n : ℝ)| + |z|) := rfl
    nlinarith [abs_nonneg z]
  have hs_lo : κ₁ * (1 + |(n : ℝ)| + |z|) ≤ ‖s‖ := by
    have hre_le : |(n : ℝ)| / 2 ≤ ‖s‖ := by
      rw [← show s.re = |(n : ℝ)| / 2 by simp [s]]; exact re_le_norm s
    have him_le : |a.re + z| / 2 ≤ ‖s‖ := by
      rw [← show |s.im| = |a.re + z| / 2 by simp [s, abs_div]]; exact abs_im_le_norm s
    by_cases hz : |z| ≤ 2 * R + 2
    · have hsum : 1 + |(n : ℝ)| + |z| ≤ (2 * R + 4) * |(n : ℝ)| := by nlinarith
      have hcalc : κ₁ * (1 + |(n : ℝ)| + |z|) ≤ |(n : ℝ)| / 2 := by
        rw [show κ₁ = 1 / (8 * (2 * R + 3)) from rfl, one_div_mul_eq_div,
          div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    · push Not at hz
      have haz : |z| / 2 ≤ |a.re + z| := by
        have htri := abs_sub_abs_le_abs_sub z (-a.re)
        simp only [sub_neg_eq_add, abs_neg] at htri
        rw [add_comm] at htri; linarith
      have hκ_le : κ₁ ≤ 1 / 8 := by
        rw [show κ₁ = 1 / (8 * (2 * R + 3)) from rfl]; gcongr; nlinarith
      calc κ₁ * (1 + |(n : ℝ)| + |z|) ≤ (1 / 8) * (1 + |(n : ℝ)| + |z|) := by gcongr
        _ ≤ ‖s‖ := by linarith
  have hrpow := rpow_le_const_mul_rpow hs_pos hy_pos hκ₁ hκ₂ hs_lo hs_hi
    (by linarith : -1 - hi ≤ -1 - a.im) (by linarith : -1 - a.im ≤ -1 - lo)
  calc ‖Gamma (s + c₁) / Gamma (s + c₂)‖ ≤ C₀ * ‖s‖ ^ (-1 - a.im) := hratio
    _ ≤ C₀ * (K * (1 + |(n : ℝ)| + |z|) ^ (-1 - a.im)) := by gcongr
    _ = C₀ * K * (1 + |(n : ℝ)| + |z|) ^ (-1 - a.im) := by ring

private lemma exists_norm_complexPairGammaPos_large_z (R : ℝ) (hR : 0 ≤ R) (lo hi N : ℝ)
    (hN : 0 ≤ N) :
    ∃ C > 0, ∀ a : ℂ, |a.re| ≤ R → lo ≤ a.im → a.im ≤ hi →
      ∀ (n : ℤ) (z : ℝ), |(n : ℝ)| ≤ N → R + 2 ≤ |z| →
        ‖complexPairGammaPos (a + (z : ℂ)) n‖ ≤ C * (1 + |(n : ℝ)| + |z|) ^ (-1 - a.im) := by
  set a₀ : ℝ := min (-hi / 2) (1 + lo / 2)
  set a₁ : ℝ := max ((N - lo) / 2) (1 + (N + hi) / 2)
  obtain ⟨c₁, c₂, hc₁, hc₂, hstrip⟩ := exists_vertical_strip_Gamma_bounds_aux a₀ a₁
  set κ₁ : ℝ := 1 / (4 * (1 + N + R + 2))
  set κ₂ : ℝ := 1 + R / 2
  have hκ₁ : 0 < κ₁ := by positivity
  have hκ₂ : 0 < κ₂ := by positivity
  set K : ℝ := max (max (κ₁ ^ (-1 - hi)) (κ₁ ^ (-1 - lo)))
    (max (κ₂ ^ (-1 - hi)) (κ₂ ^ (-1 - lo)))
  have hK : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hκ₁ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨(c₂ / c₁) * K, mul_pos (div_pos hc₂ hc₁) hK, ?_⟩
  intro a hare hlo hhi n z hn hz
  rw [norm_complexPairGammaPos_eq_ratio, norm_div]
  set b : ℝ := (a.re + z) / 2
  have hb_eq : |b| = |a.re + z| / 2 := by simp [b, abs_div]
  have htri_sub : |z| - |a.re| ≤ |a.re + z| := by
    have h := abs_sub_abs_le_abs_sub z (-a.re)
    simp only [sub_neg_eq_add, abs_neg] at h; rwa [add_comm] at h
  have hb_ge : 1 ≤ |b| := by linarith
  have hb_pos : 0 < |b| := by linarith
  have hmem1 : ((|n| : ℝ) - a.im) / 2 ∈ Icc a₀ a₁ :=
    ⟨le_trans (min_le_left _ _) (by linarith [abs_nonneg (n : ℝ)]),
      le_trans (by linarith) (le_max_left _ _)⟩
  have hmem2 : 1 + ((|n| : ℝ) + a.im) / 2 ∈ Icc a₀ a₁ :=
    ⟨le_trans (min_le_right _ _) (by linarith [abs_nonneg (n : ℝ)]),
      le_trans (by linarith) (le_max_right _ _)⟩
  have hratio : ‖Gamma ((((|n| : ℝ) - a.im) / 2 : ℝ) + (b : ℂ) * I)‖ /
      ‖Gamma ((1 + ((|n| : ℝ) + a.im) / 2 : ℝ) + (b : ℂ) * I)‖ ≤
      (c₂ / c₁) * |b| ^ (-1 - a.im) := by
    calc _ ≤ (c₂ * |b| ^ ((((|n| : ℝ) - a.im) / 2) - 1 / 2) * Real.exp (-Real.pi * |b| / 2)) /
          (c₁ * |b| ^ ((1 + ((|n| : ℝ) + a.im) / 2) - 1 / 2) * Real.exp (-Real.pi * |b| / 2)) :=
            div_le_div₀ (by positivity) (hstrip _ hmem1 b hb_ge).2 (by positivity)
              (hstrip _ hmem2 b hb_ge).1
      _ = (c₂ / c₁) * (|b| ^ ((((|n| : ℝ) - a.im) / 2) - 1 / 2) /
          |b| ^ ((1 + ((|n| : ℝ) + a.im) / 2) - 1 / 2)) := by
            have hexp : Real.exp (-Real.pi * |b| / 2) ≠ 0 := (Real.exp_pos _).ne'
            field_simp [hc₁.ne', hexp]
      _ = (c₂ / c₁) * |b| ^ (-1 - a.im) := by rw [← Real.rpow_sub hb_pos]; congr 2; ring
  have hy_pos : 0 < 1 + |(n : ℝ)| + |z| := by positivity
  have hb_hi : |b| ≤ κ₂ * (1 + |(n : ℝ)| + |z|) := by
    have := abs_add_le a.re z
    have : κ₂ * (1 + |(n : ℝ)| + |z|) = (1 + R / 2) * (1 + |(n : ℝ)| + |z|) := rfl
    nlinarith [abs_nonneg (n : ℝ), abs_nonneg z]
  have hb_lo : κ₁ * (1 + |(n : ℝ)| + |z|) ≤ |b| := by
    by_cases hz2 : |z| ≤ 2 * R + 2
    · have hκ : κ₁ * (1 + N + (2 * R + 2)) ≤ 1 := by
        rw [show κ₁ = 1 / (4 * (1 + N + R + 2)) from rfl, one_div_mul_eq_div,
          div_le_one (by positivity)]; linarith
      nlinarith
    · push Not at hz2
      have hκ : κ₁ * (1 + N + 1) ≤ 1 / 4 := by
        rw [show κ₁ = 1 / (4 * (1 + N + R + 2)) from rfl, one_div_mul_eq_div,
          div_le_iff₀ (by positivity)]; linarith
      have hsum : 1 + |(n : ℝ)| + |z| ≤ (1 + N + 1) * |z| := by nlinarith
      calc κ₁ * (1 + |(n : ℝ)| + |z|) ≤ κ₁ * ((1 + N + 1) * |z|) := by gcongr
        _ = (κ₁ * (1 + N + 1)) * |z| := by ring
        _ ≤ (1 / 4) * |z| := by gcongr
        _ ≤ |b| := by linarith
  have hrpow := rpow_le_const_mul_rpow hb_pos hy_pos hκ₁ hκ₂ hb_lo hb_hi
    (by linarith : -1 - hi ≤ -1 - a.im) (by linarith : -1 - a.im ≤ -1 - lo)
  calc ‖Gamma ((((|n| : ℝ) - a.im) / 2 : ℝ) + (b : ℂ) * I)‖ /
        ‖Gamma ((1 + ((|n| : ℝ) + a.im) / 2 : ℝ) + (b : ℂ) * I)‖
      ≤ (c₂ / c₁) * |b| ^ (-1 - a.im) := hratio
    _ ≤ (c₂ / c₁) * (K * (1 + |(n : ℝ)| + |z|) ^ (-1 - a.im)) := by gcongr
    _ = (c₂ / c₁) * K * (1 + |(n : ℝ)| + |z|) ^ (-1 - a.im) := by ring

private lemma exists_norm_complexPairGammaPos_compact_single (R lo hi Z : ℝ) (n : ℤ)
    (hpos : ∀ y ∈ Icc lo hi, 0 < ((|n| : ℝ) - y) / 2) :
    ∃ C > 0, ∀ a : ℂ, |a.re| ≤ R → lo ≤ a.im → a.im ≤ hi → ∀ z : ℝ, |z| ≤ Z →
      ‖complexPairGammaPos (a + (z : ℂ)) n‖ ≤ C * (1 + |(n : ℝ)| + |z|) ^ (-1 - a.im) := by
  let S : Set (ℂ × ℝ) := (Icc (-R) R ×ℂ Icc lo hi) ×ˢ Icc (-Z) Z
  have hS_comp : IsCompact S := (isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_Icc
  have hcont : ContinuousOn
      (fun p : ℂ × ℝ ↦ ‖complexPairGammaPos (p.1 + (p.2 : ℂ)) n‖ /
        (1 + |(n : ℝ)| + |p.2|) ^ (-1 - p.1.im)) S := by
    refine ContinuousOn.div (ContinuousOn.norm ?_)
      (ContinuousOn.rpow (by fun_prop) (by fun_prop) fun _ _ ↦ Or.inl (by positivity))
      (fun _ _ ↦ (Real.rpow_pos_of_pos (by positivity) _).ne')
    have hfn : (fun p : ℂ × ℝ ↦ complexPairGammaPos (p.1 + (p.2 : ℂ)) n) =
        fun p ↦ (if n < 0 then (-1 : ℂ) ^ n else 1) *
          (Gamma ((((|n| : ℤ) : ℂ) + I * (p.1 + (p.2 : ℂ))) / 2) *
            (Gamma (1 + ((((|n| : ℤ) : ℂ) - I * (p.1 + (p.2 : ℂ))) / 2)))⁻¹) := by
      ext p; rw [complexPairGammaPos_apply, complexPairGamma_apply, div_eq_mul_inv]
    rw [hfn]
    refine continuousOn_const.mul (ContinuousOn.mul (fun p hp ↦ ?_) ?_)
    · have harg_pos : 0 < ((((|n| : ℤ) : ℂ) + I * (p.1 + (p.2 : ℂ))) / 2).re := by
        have : ((((|n| : ℤ) : ℂ) + I * (p.1 + (p.2 : ℂ))) / 2).re =
            ((|n| : ℝ) - p.1.im) / 2 := by
          simp only [div_ofNat_re, add_re, intCast_re, mul_re, I_re, zero_mul, I_im, one_mul,
            zero_sub, ofReal_re, ofReal_im, add_im, add_zero]
          push_cast; ring
        rw [this]; exact hpos p.1.im hp.1.2
      have hne : ∀ k : ℕ, ((((|n| : ℤ) : ℂ) + I * (p.1 + (p.2 : ℂ))) / 2) ≠ -(k : ℂ) := by
        intro k hk
        have h := congrArg Complex.re hk
        simp only [neg_re, natCast_re] at h
        linarith [Nat.cast_nonneg (α := ℝ) k]
      let arg : ℂ × ℝ → ℂ := fun q ↦ ((((|n| : ℤ) : ℂ) + I * (q.1 + (q.2 : ℂ))) / 2)
      have hg : ContinuousAt Gamma (arg p) := (differentiableAt_Gamma _ hne).continuousAt
      have harg : ContinuousAt arg p := by fun_prop
      exact (hg.comp harg).continuousWithinAt
    · exact (differentiable_one_div_Gamma.continuous.comp
        (by fun_prop : Continuous (fun q : ℂ × ℝ ↦
          1 + ((((|n| : ℤ) : ℂ) - I * (q.1 + (q.2 : ℂ))) / 2)))).continuousOn
  obtain ⟨M, hM⟩ := hS_comp.exists_bound_of_continuousOn hcont
  refine ⟨max M 1, by positivity, ?_⟩
  intro a hare hlo hhi z hz
  have hbd := hM (a, z) ⟨⟨abs_le.mp hare, ⟨hlo, hhi⟩⟩, abs_le.mp hz⟩
  have hpos_den : 0 < (1 + |(n : ℝ)| + |z|) ^ (-1 - a.im) :=
    Real.rpow_pos_of_pos (by positivity) _
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hpos_den.le)] at hbd
  exact le_trans ((div_le_iff₀ hpos_den).mp hbd) (by gcongr; exact le_max_left _ _)

/-- Uniform two-dimensional bound for `complexPairGammaPos (a + z) n` over compact strips
`-2 + ε ≤ a.im ≤ -ε`, `|a.re| ≤ R`, and all `(n, z) ∈ ℤ × ℝ`. -/
theorem exists_norm_complexPairGammaPos_2d_le (R : ℝ) (hR : 0 ≤ R) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ C > 0, ∀ a : ℂ, |a.re| ≤ R → -2 + ε ≤ a.im → a.im ≤ -ε →
      ∀ (n : ℤ) (z : ℝ),
        ‖complexPairGammaPos (a + (z : ℂ)) n‖ ≤ C * (1 + |(n : ℝ)| + |z|) ^ (-1 - a.im) := by
  set lo : ℝ := -2 + ε
  set hi : ℝ := -ε
  set N : ℝ := 4 * (|lo| + |hi| + 2) + 4
  obtain ⟨C₁, hC₁, hlarge_n⟩ := exists_norm_complexPairGammaPos_large_n R hR lo hi
  obtain ⟨C₂, hC₂, hlarge_z⟩ := exists_norm_complexPairGammaPos_large_z R hR lo hi N (by positivity)
  set B : ℕ := Nat.ceil N
  set F : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hfin : ∀ n ∈ F, ∃ C > 0, ∀ a : ℂ, |a.re| ≤ R → lo ≤ a.im → a.im ≤ hi →
      ∀ z : ℝ, |z| ≤ R + 2 →
        ‖complexPairGammaPos (a + (z : ℂ)) n‖ ≤ C * (1 + |(n : ℝ)| + |z|) ^ (-1 - a.im) :=
    fun n _ ↦ exists_norm_complexPairGammaPos_compact_single R lo hi (R + 2) n
      (fun _ hy ↦ by linarith [abs_nonneg (n : ℝ), hy.2])
  choose Cf hCf_pos hCf using hfin
  set S₃ : Finset ℝ := insert 1 (F.attach.image fun n ↦ Cf n.val n.property)
  set C₃ : ℝ := S₃.max' (Finset.insert_nonempty _ _)
  have hC₃ : 0 < C₃ := lt_of_lt_of_le one_pos (Finset.le_max' S₃ 1 (Finset.mem_insert_self _ _))
  refine ⟨max (max C₁ C₂) C₃, by positivity, ?_⟩
  intro a hare hlo hhi n z
  by_cases hn : N ≤ |(n : ℝ)|
  · exact le_trans (hlarge_n a hare hlo hhi n z hn)
      (by gcongr; exact le_trans (le_max_left _ _) (le_max_left _ _))
  · push Not at hn
    by_cases hz : R + 2 ≤ |z|
    · exact le_trans (hlarge_z a hare hlo hhi n z hn.le hz)
        (by gcongr; exact le_trans (le_max_right _ _) (le_max_left _ _))
    · push Not at hz
      have hnF : n ∈ F := Finset.mem_Icc.mpr (abs_le.mp
        (by exact_mod_cast le_trans hn.le (Nat.le_ceil N) : |n| ≤ (B : ℤ)))
      have hle : Cf n hnF ≤ C₃ := Finset.le_max' S₃ (Cf n hnF)
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨n, hnF⟩, Finset.mem_attach _ _, rfl⟩))
      exact le_trans (hCf n hnF a hare hlo hhi z hz.le)
        (by gcongr; exact le_trans hle (le_max_right _ _))

/-- General-strip two-dimensional tail bound for `complexPairGamma (a + z) n`: for arbitrary
`lo ≤ a.im ≤ hi`, the bound `C * (1 + |n| + |z|) ^ (-1 - a.im)` holds uniformly whenever either
`|z| ≥ Z₀` or `|n| ≥ 2 * (|lo| + |hi| + 2)`. -/
theorem exists_norm_complexPairGamma_2d_tail_le (R : ℝ) (hR : 0 ≤ R) (lo hi : ℝ) :
    ∃ C > 0, ∃ Z₀ ≥ 1, ∀ a : ℂ, |a.re| ≤ R → lo ≤ a.im → a.im ≤ hi →
      ∀ (n : ℤ) (z : ℝ), Z₀ ≤ |z| ∨ (2 * (|lo| + |hi| + 2) : ℝ) ≤ |(n : ℝ)| →
        ‖complexPairGamma (a + (z : ℂ)) n‖ ≤ C * (1 + |(n : ℝ)| + |z|) ^ (-1 - a.im) := by
  set M : ℝ := |lo| + |hi| + 2
  have hM_def : M = |lo| + |hi| + 2 := rfl
  set N : ℝ := 4 * M + 4
  obtain ⟨C₁, hC₁, hlarge_n⟩ := exists_norm_complexPairGammaPos_large_n R hR lo hi
  obtain ⟨C₂, hC₂, hlarge_z⟩ := exists_norm_complexPairGammaPos_large_z R hR lo hi N (by positivity)
  set B : ℕ := Nat.ceil N
  set F : Finset ℤ := (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter (fun n ↦ (2 * M : ℝ) ≤ |(n : ℝ)|)
  have hfin : ∀ n ∈ F, ∃ C > 0, ∀ a : ℂ, |a.re| ≤ R → lo ≤ a.im → a.im ≤ hi →
      ∀ z : ℝ, |z| ≤ R + 2 →
        ‖complexPairGammaPos (a + (z : ℂ)) n‖ ≤ C * (1 + |(n : ℝ)| + |z|) ^ (-1 - a.im) := by
    intro n hnF
    have hnM : 2 * M ≤ |(n : ℝ)| := (Finset.mem_filter.mp hnF).2
    exact exists_norm_complexPairGammaPos_compact_single R lo hi (R + 2) n
      (fun _ hy ↦ by
        linarith [le_trans hy.2 (le_abs_self hi), abs_nonneg lo, abs_nonneg hi])
  choose Cf hCf_pos hCf using hfin
  set S₃ : Finset ℝ := insert 1 (F.attach.image fun n ↦ Cf n.val n.property)
  set C₃ : ℝ := S₃.max' (Finset.insert_nonempty _ _)
  have hC₃ : 0 < C₃ := lt_of_lt_of_le one_pos (Finset.le_max' S₃ 1 (Finset.mem_insert_self _ _))
  refine ⟨max (max C₁ C₂) C₃, by positivity, R + 2, by linarith, ?_⟩
  intro a hare hlo_a hhi_a n z hcond
  refine le_trans (norm_complexPairGamma_le_norm_complexPairGammaPos _ _) ?_
  by_cases hn : N ≤ |(n : ℝ)|
  · exact le_trans (hlarge_n a hare hlo_a hhi_a n z hn)
      (by gcongr; exact le_trans (le_max_left _ _) (le_max_left _ _))
  · push Not at hn
    by_cases hz : R + 2 ≤ |z|
    · exact le_trans (hlarge_z a hare hlo_a hhi_a n z hn.le hz)
        (by gcongr; exact le_trans (le_max_right _ _) (le_max_left _ _))
    · push Not at hz
      have hnF : n ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast le_trans hn.le (Nat.le_ceil N) :
          |n| ≤ (B : ℤ))), hcond.resolve_left (not_le.mpr hz)⟩
      have hle : Cf n hnF ≤ C₃ := Finset.le_max' S₃ (Cf n hnF)
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨n, hnF⟩, Finset.mem_attach _ _, rfl⟩))
      exact le_trans (hCf n hnF a hare hlo_a hhi_a z hz.le)
        (by gcongr; exact le_trans hle (le_max_right _ _))

/-! ### Section 4: Lower-Half-Plane and Vertical Contour Closure Bounds -/

private lemma sq_norm_sin_add_mul_I (α β : ℝ) :
    ‖Complex.sin ((α : ℂ) + (β : ℂ) * I)‖ ^ 2 = Real.sin α ^ 2 + Real.sinh β ^ 2 := by
  rw [Complex.sin_add_mul_I, ← Complex.normSq_eq_norm_sq]
  have hre : (Complex.sin (α : ℂ) * Complex.cosh (β : ℂ) +
      Complex.cos (α : ℂ) * Complex.sinh (β : ℂ) * I).re = Real.sin α * Real.cosh β := by
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh]
  have him : (Complex.sin (α : ℂ) * Complex.cosh (β : ℂ) +
      Complex.cos (α : ℂ) * Complex.sinh (β : ℂ) * I).im = Real.cos α * Real.sinh β := by
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh]
  rw [Complex.normSq_apply, hre, him]
  nlinarith [Real.sin_sq_add_cos_sq α, Real.cosh_sq_sub_sinh_sq β]

private lemma norm_sin_le_exp_abs_im (z : ℂ) :
    ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have hsq : ‖Complex.sin z‖ ^ 2 ≤ Real.cosh z.im ^ 2 := by
    have h := sq_norm_sin_add_mul_I z.re z.im
    rw [Complex.re_add_im z] at h
    have hsin : Real.sin z.re ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq z.re, sq_nonneg (Real.cos z.re)]
    linarith [Real.cosh_sq_sub_sinh_sq z.im]
  have hch_le : Real.cosh z.im ≤ Real.exp |z.im| := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (le_abs_self z.im), Real.exp_le_exp.mpr (neg_le_abs z.im)]
  nlinarith [norm_nonneg (Complex.sin z), Real.cosh_pos z.im]

private lemma quarter_exp_le_norm_sin_of_one_le_abs_im {z : ℂ} (hz : 1 ≤ |z.im|) :
    (1 / 4 : ℝ) * Real.exp |z.im| ≤ ‖Complex.sin z‖ := by
  have hsinh_le : |Real.sinh z.im| ≤ ‖Complex.sin z‖ := by
    have hsq : Real.sinh z.im ^ 2 ≤ ‖Complex.sin z‖ ^ 2 := by
      have h := sq_norm_sin_add_mul_I z.re z.im
      rw [Complex.re_add_im z] at h; linarith [sq_nonneg (Real.sin z.re)]
    nlinarith [sq_abs (Real.sinh z.im), abs_nonneg (Real.sinh z.im), norm_nonneg (Complex.sin z)]
  have hsinh_nn : ∀ r : ℝ, 0 ≤ r → 0 ≤ Real.sinh r := fun r hr ↦ by
    rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show -r ≤ r by linarith)]
  have habs_sinh : |Real.sinh z.im| = Real.sinh |z.im| := by
    rcases le_or_gt 0 z.im with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (hsinh_nn _ h)]
    · rw [abs_of_neg h, show Real.sinh z.im = -Real.sinh (-z.im) by rw [Real.sinh_neg, neg_neg],
        abs_neg, abs_of_nonneg (hsinh_nn _ (by linarith))]
  rw [habs_sinh, Real.sinh_eq] at hsinh_le
  have hexp_inv : Real.exp (-|z.im|) ≤ (1 / 2 : ℝ) * Real.exp |z.im| := by
    have h2 : (2 : ℝ) ≤ Real.exp (2 * |z.im|) := by linarith [Real.add_one_le_exp (2 * |z.im|)]
    have hprod : Real.exp (-|z.im|) * Real.exp (2 * |z.im|) = Real.exp |z.im| := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [Real.exp_pos (-|z.im|)]
  linarith

private lemma abs_sin_pi_ge_of_dist_int {t δ : ℝ} (hδ : 0 < δ)
    (ht : ∀ k : ℤ, δ ≤ |t - (k : ℝ)|) :
    Real.sin (Real.pi * min δ (1 / 2)) ≤ |Real.sin (Real.pi * t)| := by
  set k : ℤ := round t
  have htk_le : |t - (k : ℝ)| ≤ 1 / 2 := abs_sub_round t
  have hmin_le : min δ (1 / 2) ≤ |t - (k : ℝ)| := le_trans (min_le_left _ _) (ht k)
  have hsin_eq : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t - (k : ℝ)|) := by
    rw [show Real.pi * t = Real.pi * (t - (k : ℝ)) + (k : ℤ) * Real.pi by ring,
      Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rcases le_or_gt 0 (t - (k : ℝ)) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos, abs_of_nonneg h])
    · rw [abs_of_neg h,
        show Real.sin (Real.pi * (t - (k : ℝ))) = -Real.sin (Real.pi * -(t - (k : ℝ))) by
          rw [mul_neg, Real.sin_neg, neg_neg], abs_neg, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos, abs_of_neg h])
  rw [hsin_eq]
  apply Real.sin_le_sin_of_le_of_le_pi_div_two
  · nlinarith [le_min hδ.le (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.pi_pos]
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

private lemma exists_norm_sin_pi_lower_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ c > 0, ∀ z : ℂ, (∀ k : ℤ, δ ≤ |z.re - (k : ℝ)|) →
      c * Real.exp (Real.pi * |z.im|) ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ := by
  set c : ℝ := min (1 / 4) (Real.sin (Real.pi * min δ (1 / 2)) / Real.exp 1)
  have hsin_pos : 0 < Real.sin (Real.pi * min δ (1 / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (lt_min hδ (by norm_num)))
      (by nlinarith [min_le_right δ (1 / 2), Real.pi_pos])
  refine ⟨c, lt_min (by norm_num) (div_pos hsin_pos (Real.exp_pos 1)), ?_⟩
  intro z hz
  have habs_im : |((Real.pi : ℂ) * z).im| = Real.pi * |z.im| := by
    rw [show ((Real.pi : ℂ) * z).im = Real.pi * z.im by simp, abs_mul, abs_of_pos Real.pi_pos]
  by_cases him : 1 ≤ Real.pi * |z.im|
  · have h1 := quarter_exp_le_norm_sin_of_one_le_abs_im (by rw [habs_im]; exact him)
    rw [habs_im] at h1
    exact le_trans (by gcongr; exact min_le_left _ _) h1
  · push Not at him
    have hsin_le : |Real.sin (Real.pi * z.re)| ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ := by
      have hz' : (Real.pi : ℂ) * z =
          ((Real.pi * z.re : ℝ) : ℂ) + ((Real.pi * z.im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      have hsq : Real.sin (Real.pi * z.re) ^ 2 ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2 := by
        rw [hz', sq_norm_sin_add_mul_I]; linarith [sq_nonneg (Real.sinh (Real.pi * z.im))]
      nlinarith [sq_abs (Real.sin (Real.pi * z.re)), abs_nonneg (Real.sin (Real.pi * z.re)),
        norm_nonneg (Complex.sin ((Real.pi : ℂ) * z))]
    calc c * Real.exp (Real.pi * |z.im|)
        ≤ (Real.sin (Real.pi * min δ (1 / 2)) / Real.exp 1) * Real.exp (Real.pi * |z.im|) := by
          gcongr; exact min_le_right _ _
      _ ≤ (Real.sin (Real.pi * min δ (1 / 2)) / Real.exp 1) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr him.le) (by positivity)
      _ = Real.sin (Real.pi * min δ (1 / 2)) := div_mul_cancel₀ _ (Real.exp_pos 1).ne'
      _ ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ := le_trans (abs_sin_pi_ge_of_dist_int hδ hz) hsin_le

private lemma pair_lowerHalfPlane_core (a : ℂ) (u y : ℤ) (c_sin : ℝ) (hc_sin : 0 < c_sin) :
    ∃ C > 0, ∃ H₀ ≥ 1, ∀ (x H : ℝ), H₀ ≤ H →
      c_sin * Real.exp (Real.pi * |(a.re - x) / 2|) ≤
        ‖Complex.sin ((Real.pi : ℂ) * (((u - y : ℂ) + I * (a - ((x : ℂ) - (H : ℂ) * I))) / 2))‖ →
      ‖complexPairGamma (a + ((x : ℂ) - (H : ℂ) * I)) (u + y) *
        complexPairGamma (a - ((x : ℂ) - (H : ℂ) * I)) (u - y)‖ ≤
        C * (1 + H ^ 2 + x ^ 2) ^ (-1 - a.im) := by
  set c₁ : ℂ := ((((u + y : ℤ) : ℝ) - a.im) / 2 : ℝ) + ((a.re / 2 : ℝ) : ℂ) * I
  set c₂ : ℂ := ((-((u + y : ℤ) : ℝ) - a.im) / 2 : ℝ) + ((a.re / 2 : ℝ) : ℂ) * I
  set d₁ : ℂ := ((2 - ((u - y : ℤ) : ℝ) + a.im) / 2 : ℝ) + ((-a.re / 2 : ℝ) : ℂ) * I
  set d₂ : ℂ := ((2 + ((u - y : ℤ) : ℝ) + a.im) / 2 : ℝ) + ((-a.re / 2 : ℝ) : ℂ) * I
  set R : ℝ := max (max ‖c₁‖ ‖c₂‖) (max ‖d₁‖ ‖d₂‖)
  have hR : 0 ≤ R := le_trans (norm_nonneg c₁) (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨C_st, hC_st, hst⟩ := exists_norm_Gamma_div_Gamma_rightHalfPlane_le R hR
  set H₀ : ℝ := 4 * R + 4
  set C_sin : ℝ := Real.exp (Real.pi * |a.re|) / c_sin
  set α : ℝ := -1 - a.im
  set K_pow : ℝ := (1 / 4 : ℝ) ^ α * max ((1 / 2 : ℝ) ^ α) 1
  have hC_sin : 0 < C_sin := div_pos (Real.exp_pos _) hc_sin
  have hK_pow : 0 < K_pow :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (lt_max_of_lt_right one_pos)
  refine ⟨C_sin * (C_st * C_st) * K_pow, by positivity, H₀, by linarith, ?_⟩
  intro x H hH hsin_v1
  set z : ℂ := (x : ℂ) - (H : ℂ) * I
  set w₁ : ℂ := ((((u + y : ℤ) : ℂ) + I * (a + z)) / 2)
  set w₂ : ℂ := 1 + ((((u + y : ℤ) : ℂ) - I * (a + z)) / 2)
  set v₁ : ℂ := ((((u - y : ℤ) : ℂ) + I * (a - z)) / 2)
  set v₂ : ℂ := 1 + ((((u - y : ℤ) : ℂ) - I * (a - z)) / 2)
  set s : ℂ := ((H / 2 : ℝ) : ℂ) + ((x / 2 : ℝ) : ℂ) * I
  have hw₁_eq : w₁ = s + c₁ := by
    apply Complex.ext <;> simp [w₁, z, s, c₁, div_ofNat_re, div_ofNat_im] <;> ring
  have h1w₂_eq : 1 - w₂ = s + c₂ := by
    apply Complex.ext <;> simp [w₂, z, s, c₂, div_ofNat_re, div_ofNat_im] <;> ring
  have h1v₁_eq : 1 - v₁ = s + d₁ := by
    apply Complex.ext <;> simp [v₁, z, s, d₁, div_ofNat_re, div_ofNat_im] <;> ring
  have hv₂_eq : v₂ = s + d₂ := by
    apply Complex.ext <;> simp [v₂, z, s, d₂, div_ofNat_re, div_ofNat_im] <;> ring
  have hs_re : 2 * R + 2 ≤ s.re := by simp [s]; linarith
  have h1v₁_ne : Gamma (1 - v₁) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    rw [h1v₁_eq, add_re]
    have : -‖d₁‖ ≤ d₁.re := neg_le_of_abs_le (abs_re_le_norm d₁)
    have : ‖d₁‖ ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith)
  rw [show (((u - y : ℂ) + I * (a - ((x : ℂ) - (H : ℂ) * I))) / 2) = v₁ by simp [v₁, z]] at hsin_v1
  have hv1_sin_ne : Complex.sin ((Real.pi : ℂ) * v₁) ≠ 0 := fun h0 ↦ by
    have : 0 < c_sin * Real.exp (Real.pi * |(a.re - x) / 2|) := by positivity
    rw [h0, norm_zero] at hsin_v1; linarith
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hw2_sin : Complex.sin ((Real.pi : ℂ) * w₂) = 0
  · have hgw2 : Gamma w₂ = 0 := by
      have hrefl := Gamma_mul_Gamma_one_sub w₂
      rw [hw2_sin, div_zero] at hrefl
      refine (mul_eq_zero.mp hrefl).resolve_right (Gamma_ne_zero_of_re_pos ?_)
      rw [h1w₂_eq, add_re]
      have : -‖c₂‖ ≤ c₂.re := neg_le_of_abs_le (abs_re_le_norm c₂)
      have : ‖c₂‖ ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
    have hzero : complexPairGamma (a + z) (u + y) = 0 := by
      rw [complexPairGamma_apply]; change Gamma w₁ / Gamma w₂ = 0; rw [hgw2, div_zero]
    rw [hzero, zero_mul, norm_zero]; positivity
  · have hgw2_inv :
        (Gamma w₂)⁻¹ = Gamma (1 - w₂) * Complex.sin ((Real.pi : ℂ) * w₂) / Real.pi := by
      apply inv_eq_of_mul_eq_one_right
      calc Gamma w₂ * (Gamma (1 - w₂) * Complex.sin ((Real.pi : ℂ) * w₂) / Real.pi)
          = (Gamma w₂ * Gamma (1 - w₂)) * (Complex.sin ((Real.pi : ℂ) * w₂) / Real.pi) := by ring
        _ = (Real.pi / Complex.sin ((Real.pi : ℂ) * w₂)) *
            (Complex.sin ((Real.pi : ℂ) * w₂) / Real.pi) := by rw [Gamma_mul_Gamma_one_sub w₂]
        _ = 1 := by field_simp [hpi_ne, hw2_sin]
    have hgv1 : Gamma v₁ = Real.pi / (Complex.sin ((Real.pi : ℂ) * v₁) * Gamma (1 - v₁)) := by
      have hrefl := Gamma_mul_Gamma_one_sub v₁
      field_simp [hv1_sin_ne, h1v₁_ne] at hrefl ⊢; linear_combination hrefl
    have hprod_eq : complexPairGamma (a + z) (u + y) * complexPairGamma (a - z) (u - y) =
        (Complex.sin ((Real.pi : ℂ) * w₂) / Complex.sin ((Real.pi : ℂ) * v₁)) *
          ((Gamma w₁ / Gamma (1 - v₁)) * (Gamma (1 - w₂) / Gamma v₂)) := by
      rw [complexPairGamma_apply, complexPairGamma_apply]
      change (Gamma w₁ / Gamma w₂) * (Gamma v₁ / Gamma v₂) = _
      rw [div_eq_mul_inv (Gamma w₁), hgw2_inv, hgv1]
      field_simp [hpi_ne, hv1_sin_ne, h1v₁_ne]
    rw [hprod_eq, norm_mul, norm_mul, norm_div]
    have hsin_ratio :
        ‖Complex.sin ((Real.pi : ℂ) * w₂)‖ / ‖Complex.sin ((Real.pi : ℂ) * v₁)‖ ≤ C_sin := by
      have hw2_im : |((Real.pi : ℂ) * w₂).im| = Real.pi * |(a.re + x) / 2| := by
        rw [show ((Real.pi : ℂ) * w₂).im = -(Real.pi * ((a.re + x) / 2)) by
          simp [w₂, z, div_ofNat_im]; ring, abs_neg, abs_mul, abs_of_pos Real.pi_pos]
      have hnum_sin : ‖Complex.sin ((Real.pi : ℂ) * w₂)‖ ≤
          Real.exp (Real.pi * |a.re|) * Real.exp (Real.pi * |(a.re - x) / 2|) := by
        calc ‖Complex.sin ((Real.pi : ℂ) * w₂)‖
            ≤ Real.exp |((Real.pi : ℂ) * w₂).im| := norm_sin_le_exp_abs_im _
          _ = Real.exp (Real.pi * |(a.re + x) / 2|) := by rw [hw2_im]
          _ ≤ Real.exp (Real.pi * (|a.re| + |(a.re - x) / 2|)) := Real.exp_le_exp.mpr (by
              have htri : |(a.re + x) / 2| ≤ |a.re| + |(a.re - x) / 2| := by
                rw [show (a.re + x) / 2 = a.re - (a.re - x) / 2 by ring]
                exact abs_sub a.re ((a.re - x) / 2)
              nlinarith [Real.pi_pos])
          _ = Real.exp (Real.pi * |a.re|) * Real.exp (Real.pi * |(a.re - x) / 2|) := by
              rw [mul_add, Real.exp_add]
      calc ‖Complex.sin ((Real.pi : ℂ) * w₂)‖ / ‖Complex.sin ((Real.pi : ℂ) * v₁)‖
          ≤ (Real.exp (Real.pi * |a.re|) * Real.exp (Real.pi * |(a.re - x) / 2|)) /
              (c_sin * Real.exp (Real.pi * |(a.re - x) / 2|)) :=
            div_le_div₀ (by positivity) hnum_sin (by positivity) hsin_v1
        _ = C_sin := by
            have hexp : Real.exp (Real.pi * |(a.re - x) / 2|) ≠ 0 := (Real.exp_pos _).ne'
            simp only [C_sin]; field_simp [hc_sin.ne', hexp]
    have hg1 : ‖Gamma w₁ / Gamma (1 - v₁)‖ ≤ C_st * ‖s‖ ^ (c₁.re - d₁.re) := by
      rw [hw₁_eq, h1v₁_eq]
      exact hst c₁ d₁ (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _)) s hs_re
    have hg2 : ‖Gamma (1 - w₂) / Gamma v₂‖ ≤ C_st * ‖s‖ ^ (c₂.re - d₂.re) := by
      rw [h1w₂_eq, hv₂_eq]
      exact hst c₂ d₂ (le_trans (le_max_right _ _) (le_max_left _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _)) s hs_re
    have hs_pos : 0 < ‖s‖ := lt_of_lt_of_le (by linarith) (re_le_norm s)
    have hnorm_sq : ‖s‖ ^ 2 = (H ^ 2 + x ^ 2) / 4 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add]
      ring
    have hpow_s : ‖s‖ ^ (c₁.re - d₁.re) * ‖s‖ ^ (c₂.re - d₂.re) =
        (1 / 4 : ℝ) ^ α * (H ^ 2 + x ^ 2) ^ α := by
      rw [← Real.rpow_add hs_pos,
        show (c₁.re - d₁.re) + (c₂.re - d₂.re) = 2 * α by simp [c₁, c₂, d₁, d₂, α]; ring,
        Real.rpow_mul hs_pos.le, Real.rpow_two, hnorm_sq,
        show (H ^ 2 + x ^ 2) / 4 = (1 / 4 : ℝ) * (H ^ 2 + x ^ 2) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]
    have hHx_pos : 0 < H ^ 2 + x ^ 2 := by nlinarith
    have hHx_rpow : (H ^ 2 + x ^ 2) ^ α ≤ max ((1 / 2 : ℝ) ^ α) 1 * (1 + H ^ 2 + x ^ 2) ^ α := by
      by_cases hα : 0 ≤ α
      · calc (H ^ 2 + x ^ 2) ^ α ≤ 1 * (1 + H ^ 2 + x ^ 2) ^ α := by
              rw [one_mul]; exact Real.rpow_le_rpow hHx_pos.le (by linarith) hα
          _ ≤ max ((1 / 2 : ℝ) ^ α) 1 * (1 + H ^ 2 + x ^ 2) ^ α := by gcongr; exact le_max_right _ _
      · push Not at hα
        calc (H ^ 2 + x ^ 2) ^ α ≤ ((1 / 2 : ℝ) * (1 + H ^ 2 + x ^ 2)) ^ α :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) hα.le
          _ = (1 / 2 : ℝ) ^ α * (1 + H ^ 2 + x ^ 2) ^ α :=
              Real.mul_rpow (by norm_num) (by linarith)
          _ ≤ max ((1 / 2 : ℝ) ^ α) 1 * (1 + H ^ 2 + x ^ 2) ^ α := by gcongr; exact le_max_left _ _
    calc (‖Complex.sin ((Real.pi : ℂ) * w₂)‖ / ‖Complex.sin ((Real.pi : ℂ) * v₁)‖) *
          (‖Gamma w₁ / Gamma (1 - v₁)‖ * ‖Gamma (1 - w₂) / Gamma v₂‖)
        ≤ C_sin * ((C_st * ‖s‖ ^ (c₁.re - d₁.re)) * (C_st * ‖s‖ ^ (c₂.re - d₂.re))) := by gcongr
      _ = C_sin * (C_st * C_st) * ((1 / 4 : ℝ) ^ α * (H ^ 2 + x ^ 2) ^ α) := by
          rw [← hpow_s]; ring
      _ ≤ C_sin * (C_st * C_st) *
            ((1 / 4 : ℝ) ^ α * (max ((1 / 2 : ℝ) ^ α) 1 * (1 + H ^ 2 + x ^ 2) ^ α)) := by gcongr
      _ = C_sin * (C_st * C_st) * K_pow * (1 + H ^ 2 + x ^ 2) ^ (-1 - a.im) := by
          simp only [K_pow, α]; ring

/-- Lower-half-plane horizontal contour closure bound for the product
`complexPairGamma (a + (x - H * I)) (u + y) * complexPairGamma (a - (x - H * I)) (u - y)`,
uniform in `x ∈ ℝ` and large `H ≥ H₀` avoiding the pole lattice by at least `δ`. -/
theorem exists_norm_complexPairGamma_pair_lowerHalfPlane_le (a : ℂ) (u y : ℤ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C > 0, ∃ H₀ ≥ 1, ∀ (x H : ℝ), H₀ ≤ H →
      (∀ k : ℤ, δ ≤ |((u - y : ℝ) - a.im - H) / 2 - (k : ℝ)|) →
      ‖complexPairGamma (a + ((x : ℂ) - (H : ℂ) * I)) (u + y) *
        complexPairGamma (a - ((x : ℂ) - (H : ℂ) * I)) (u - y)‖ ≤
        C * (1 + H ^ 2 + x ^ 2) ^ (-1 - a.im) := by
  obtain ⟨c_sin, hc_sin, hsin⟩ := exists_norm_sin_pi_lower_bound δ hδ
  obtain ⟨C, hC, H₀, hH₀, hcore⟩ := pair_lowerHalfPlane_core a u y c_sin hc_sin
  refine ⟨C, hC, H₀, hH₀, fun x H hH hdist ↦ hcore x H hH ?_⟩
  set v₁ : ℂ := (((u - y : ℂ) + I * (a - ((x : ℂ) - (H : ℂ) * I))) / 2)
  have hv1_re : v₁.re = ((u - y : ℝ) - a.im - H) / 2 := by simp [v₁, div_ofNat_re]; ring
  have hv1_im : v₁.im = (a.re - x) / 2 := by simp [v₁, div_ofNat_im]
  have h1 := hsin v₁ (by rw [hv1_re]; exact hdist)
  rwa [hv1_im] at h1

private lemma norm_complexPairGamma_vertical_strip_le {a₀ a₁ c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hstrip : ∀ a ∈ Icc a₀ a₁, ∀ b : ℝ, 1 ≤ |b| →
      c₁ * |b| ^ (a - 1 / 2) * Real.exp (-Real.pi * |b| / 2) ≤
        ‖Gamma ((a : ℂ) + (b : ℂ) * I)‖ ∧
      ‖Gamma ((a : ℂ) + (b : ℂ) * I)‖ ≤
        c₂ * |b| ^ (a - 1 / 2) * Real.exp (-Real.pi * |b| / 2))
    (w : ℂ) (m : ℤ) (hb : 1 ≤ |w.re / 2|)
    (hm1 : ((m : ℝ) - w.im) / 2 ∈ Icc a₀ a₁)
    (hm2 : 1 + ((m : ℝ) + w.im) / 2 ∈ Icc a₀ a₁) :
    ‖complexPairGamma w m‖ ≤ (c₂ / c₁) * |w.re / 2| ^ (-1 - w.im) := by
  set b : ℝ := w.re / 2
  have hb_pos : 0 < |b| := by linarith
  rw [complexPairGamma_apply, norm_div]
  have hnum_eq : (((m : ℂ) + I * w) / 2) = ((((m : ℝ) - w.im) / 2 : ℝ) : ℂ) + (b : ℂ) * I := by
    apply Complex.ext
    · simp [b, div_ofNat_re]; ring
    · simp [b, div_ofNat_im]
  have hden_eq : 1 + (((m : ℂ) - I * w) / 2) =
      ((1 + ((m : ℝ) + w.im) / 2 : ℝ) : ℂ) - (b : ℂ) * I := by
    apply Complex.ext
    · simp [b, div_ofNat_re]
    · simp [b, div_ofNat_im]; ring
  rw [hnum_eq, hden_eq, norm_Gamma_sub_mul_I]
  calc _ ≤ (c₂ * |b| ^ ((((m : ℝ) - w.im) / 2) - 1 / 2) * Real.exp (-Real.pi * |b| / 2)) /
        (c₁ * |b| ^ ((1 + ((m : ℝ) + w.im) / 2) - 1 / 2) * Real.exp (-Real.pi * |b| / 2)) :=
        div_le_div₀ (by positivity) (hstrip _ hm1 b hb).2 (by positivity) (hstrip _ hm2 b hb).1
    _ = (c₂ / c₁) * (|b| ^ ((((m : ℝ) - w.im) / 2) - 1 / 2) /
          |b| ^ ((1 + ((m : ℝ) + w.im) / 2) - 1 / 2)) := by
        have hexp : Real.exp (-Real.pi * |b| / 2) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hc₁.ne', hexp]
    _ = (c₂ / c₁) * |b| ^ (-1 - w.im) := by rw [← Real.rpow_sub hb_pos]; congr 2; ring

/-- Vertical-side contour closure bound for
`complexPairGamma (a + (x + t * I)) (u + y) * complexPairGamma (a - (x + t * I)) (u - y)`
for large `|x| ≥ R₀` and all `t ≤ 0`, requiring no distance-to-lattice guard on `t`. -/
theorem exists_norm_complexPairGamma_pair_vertical_le (a : ℂ) (u y : ℤ) :
    ∃ C > 0, ∃ R₀ ≥ 1, ∀ (x t : ℝ), R₀ ≤ |x| → t ≤ 0 →
      ‖complexPairGamma (a + ((x : ℂ) + (t : ℂ) * I)) (u + y) *
        complexPairGamma (a - ((x : ℂ) + (t : ℂ) * I)) (u - y)‖ ≤
        C * (1 + x ^ 2 + t ^ 2) ^ (-1 - a.im) := by
  obtain ⟨C₁, hC₁, H₀, hH₀, hcore⟩ := pair_lowerHalfPlane_core a u y (1 / 4) (by norm_num)
  set R₀ : ℝ := max (2 * |a.re| + 4) 1
  have hR₀ : 1 ≤ R₀ := le_max_right _ _
  set a₀ : ℝ := min
    (min ((((u + y : ℤ) : ℝ) - a.im) / 2) (1 + (((u + y : ℤ) : ℝ) + a.im - H₀) / 2))
    (min ((((u - y : ℤ) : ℝ) - a.im - H₀) / 2) (1 + (((u - y : ℤ) : ℝ) + a.im) / 2))
  set a₁ : ℝ := max
    (max ((((u + y : ℤ) : ℝ) - a.im + H₀) / 2) (1 + (((u + y : ℤ) : ℝ) + a.im) / 2))
    (max ((((u - y : ℤ) : ℝ) - a.im) / 2) (1 + (((u - y : ℤ) : ℝ) + a.im + H₀) / 2))
  obtain ⟨c₁, c₂, hc₁, hc₂, hstrip⟩ := exists_vertical_strip_Gamma_bounds_aux a₀ a₁
  set κ₁ : ℝ := 1 / 4
  set κ₂ : ℝ := 1
  set β₀ : ℝ := -1 - a.im - H₀
  set β₁ : ℝ := -1 - a.im + H₀
  set K_b : ℝ := max (max (κ₁ ^ β₀) (κ₁ ^ β₁)) (max (κ₂ ^ β₀) (κ₂ ^ β₁))
  have hK_b : 0 < K_b := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  set α : ℝ := -1 - a.im
  set K_x : ℝ := max ((1 / (2 + H₀ ^ 2)) ^ α) 1
  have hK_x : 0 < K_x := lt_max_of_lt_right one_pos
  set C₂ : ℝ := (c₂ / c₁) ^ 2 * K_b ^ 2 * K_x
  refine ⟨max C₁ C₂, by positivity, R₀, hR₀, ?_⟩
  intro x t hx ht
  by_cases hH : H₀ ≤ -t
  · rw [show (x : ℂ) + (t : ℂ) * I = (x : ℂ) - ((-t : ℝ) : ℂ) * I by push_cast; ring]
    have hsin : (1 / 4 : ℝ) * Real.exp (Real.pi * |(a.re - x) / 2|) ≤
        ‖Complex.sin ((Real.pi : ℂ) *
          (((u - y : ℂ) + I * (a - ((x : ℂ) - ((-t : ℝ) : ℂ) * I))) / 2))‖ := by
      have him : |((Real.pi : ℂ) *
          (((u - y : ℂ) + I * (a - ((x : ℂ) - ((-t : ℝ) : ℂ) * I))) / 2)).im| =
          Real.pi * |(a.re - x) / 2| := by
        rw [show ((Real.pi : ℂ) *
            (((u - y : ℂ) + I * (a - ((x : ℂ) - ((-t : ℝ) : ℂ) * I))) / 2)).im =
            Real.pi * ((a.re - x) / 2) by simp [div_ofNat_im], abs_mul, abs_of_pos Real.pi_pos]
      have hge1 : 1 ≤ |((Real.pi : ℂ) *
          (((u - y : ℂ) + I * (a - ((x : ℂ) - ((-t : ℝ) : ℂ) * I))) / 2)).im| := by
        rw [him, show |(a.re - x) / 2| = |x - a.re| / 2 by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]]
        have hpi2 : (2 : ℝ) ≤ Real.pi := by
          have := Real.sin_le (le_of_lt (half_pos Real.pi_pos))
          rw [Real.sin_pi_div_two] at this; linarith
        nlinarith [abs_sub_abs_le_abs_sub x a.re, le_trans (le_max_left _ _) hx]
      simpa [him] using quarter_exp_le_norm_sin_of_one_le_abs_im hge1
    have hbd := hcore x (-t) hH hsin
    rw [show 1 + (-t) ^ 2 + x ^ 2 = 1 + x ^ 2 + t ^ 2 by ring] at hbd
    exact le_trans hbd (by gcongr; exact le_max_left _ _)
  · push Not at hH
    have ht_lo : -H₀ ≤ t := by linarith
    have hx2 : 2 * |a.re| + 4 ≤ |x| := le_trans (le_max_left _ _) hx
    have hx_pos : 0 < |x| := by linarith [abs_nonneg a.re]
    set b₁ : ℝ := (a.re + x) / 2
    set b₂ : ℝ := (a.re - x) / 2
    have hb₁_eq : |b₁| = |a.re + x| / 2 := by simp [b₁, abs_div]
    have hb₂_eq : |b₂| = |a.re - x| / 2 := by simp [b₂, abs_div]
    have hb₁_lo : (1 / 4 : ℝ) * |x| ≤ |b₁| := by
      have htri := abs_sub_abs_le_abs_sub x (-a.re)
      simp only [sub_neg_eq_add, abs_neg] at htri; rw [add_comm] at htri; linarith
    have hb₁_hi : |b₁| ≤ 1 * |x| := by linarith [abs_add_le a.re x]
    have hb₂_lo : (1 / 4 : ℝ) * |x| ≤ |b₂| := by
      have htri := abs_sub_abs_le_abs_sub x a.re
      rw [abs_sub_comm] at hb₂_eq; linarith
    have hb₂_hi : |b₂| ≤ 1 * |x| := by linarith [abs_sub a.re x]
    have hb₁_ge1 : 1 ≤ |b₁| := by linarith [abs_nonneg a.re]
    have hb₂_ge1 : 1 ≤ |b₂| := by linarith [abs_nonneg a.re]
    have hfirst : ‖complexPairGamma (a + ((x : ℂ) + (t : ℂ) * I)) (u + y)‖ ≤
        (c₂ / c₁) * |b₁| ^ (-1 - a.im - t) := by
      have h := norm_complexPairGamma_vertical_strip_le hc₁ hc₂ hstrip
        (a + ((x : ℂ) + (t : ℂ) * I)) (u + y) (by simpa [b₁] using hb₁_ge1)
        ⟨le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by simp; linarith)),
          le_trans (by simp; linarith) (le_trans (le_max_left _ _) (le_max_left _ _))⟩
        ⟨le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by simp; linarith)),
          le_trans (by simp; linarith) (le_trans (le_max_right _ _) (le_max_left _ _))⟩
      rw [show -1 - (a + ((x : ℂ) + (t : ℂ) * I)).im = -1 - a.im - t by simp; ring] at h
      simpa [b₁] using h
    have hsecond : ‖complexPairGamma (a - ((x : ℂ) + (t : ℂ) * I)) (u - y)‖ ≤
        (c₂ / c₁) * |b₂| ^ (-1 - a.im + t) := by
      have h := norm_complexPairGamma_vertical_strip_le hc₁ hc₂ hstrip
        (a - ((x : ℂ) + (t : ℂ) * I)) (u - y) (by simpa [b₂] using hb₂_ge1)
        ⟨le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by simp; linarith)),
          le_trans (by simp; linarith) (le_trans (le_max_left _ _) (le_max_right _ _))⟩
        ⟨le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by simp; linarith)),
          le_trans (by simp; linarith) (le_trans (le_max_right _ _) (le_max_right _ _))⟩
      rw [show -1 - (a - ((x : ℂ) + (t : ℂ) * I)).im = -1 - a.im + t by simp; ring] at h
      simpa [b₂] using h
    have hr1 : |b₁| ^ (-1 - a.im - t) ≤ K_b * |x| ^ (-1 - a.im - t) :=
      rpow_le_const_mul_rpow (α := -1 - a.im - t) (α₀ := β₀) (α₁ := β₁)
        (by linarith) hx_pos (by norm_num) (by norm_num) hb₁_lo hb₁_hi (by linarith) (by linarith)
    have hr2 : |b₂| ^ (-1 - a.im + t) ≤ K_b * |x| ^ (-1 - a.im + t) :=
      rpow_le_const_mul_rpow (α := -1 - a.im + t) (α₀ := β₀) (α₁ := β₁)
        (by linarith) hx_pos (by norm_num) (by norm_num) hb₂_lo hb₂_hi (by linarith) (by linarith)
    have hx_sq : |x| ^ (-1 - a.im - t) * |x| ^ (-1 - a.im + t) = (x ^ 2) ^ α := by
      rw [← Real.rpow_add hx_pos,
        show (-1 - a.im - t) + (-1 - a.im + t) = 2 * α by simp [α]; ring,
        Real.rpow_mul hx_pos.le, Real.rpow_two, sq_abs]
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hx_pos)
    have hx_comp : (x ^ 2) ^ α ≤ K_x * (1 + x ^ 2 + t ^ 2) ^ α := by
      by_cases hα : 0 ≤ α
      · calc (x ^ 2) ^ α ≤ 1 * (1 + x ^ 2 + t ^ 2) ^ α := by
              rw [one_mul]; exact Real.rpow_le_rpow hx2_pos.le (by nlinarith) hα
          _ ≤ K_x * (1 + x ^ 2 + t ^ 2) ^ α := by gcongr; exact le_max_right _ _
      · push Not at hα
        have htsq : t ^ 2 ≤ H₀ ^ 2 := by nlinarith
        have hx1 : 1 ≤ x ^ 2 := by nlinarith [le_trans hR₀ hx, sq_abs x]
        have hlo : (1 / (2 + H₀ ^ 2)) * (1 + x ^ 2 + t ^ 2) ≤ x ^ 2 := by
          rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
          nlinarith
        calc (x ^ 2) ^ α ≤ ((1 / (2 + H₀ ^ 2)) * (1 + x ^ 2 + t ^ 2)) ^ α :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hlo hα.le
          _ = (1 / (2 + H₀ ^ 2)) ^ α * (1 + x ^ 2 + t ^ 2) ^ α :=
              Real.mul_rpow (by positivity) (by positivity)
          _ ≤ K_x * (1 + x ^ 2 + t ^ 2) ^ α := by gcongr; exact le_max_left _ _
    rw [norm_mul]
    calc ‖complexPairGamma (a + ((x : ℂ) + (t : ℂ) * I)) (u + y)‖ *
          ‖complexPairGamma (a - ((x : ℂ) + (t : ℂ) * I)) (u - y)‖
        ≤ ((c₂ / c₁) * |b₁| ^ (-1 - a.im - t)) * ((c₂ / c₁) * |b₂| ^ (-1 - a.im + t)) := by gcongr
      _ ≤ ((c₂ / c₁) * (K_b * |x| ^ (-1 - a.im - t))) *
            ((c₂ / c₁) * (K_b * |x| ^ (-1 - a.im + t))) := by gcongr
      _ = (c₂ / c₁) ^ 2 * K_b ^ 2 * (x ^ 2) ^ α := by rw [← hx_sq]; ring
      _ ≤ (c₂ / c₁) ^ 2 * K_b ^ 2 * (K_x * (1 + x ^ 2 + t ^ 2) ^ α) := by gcongr
      _ = C₂ * (1 + x ^ 2 + t ^ 2) ^ (-1 - a.im) := by simp only [C₂, α]; ring
      _ ≤ max C₁ C₂ * (1 + x ^ 2 + t ^ 2) ^ (-1 - a.im) := by gcongr; exact le_max_right _ _

end Complex

end
