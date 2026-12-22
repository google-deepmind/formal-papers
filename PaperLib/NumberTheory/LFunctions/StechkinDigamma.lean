module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.Real.GoldenRatio

import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Stechkin–McCurley Digamma and Kernel Inequalities

This module develops Stechkin's pairing parameter $\sigma_1$, the Stechkin zero-kernel
$F(s, z) = \mathrm{Re}((s - z)^{-1} + (s - 1 + \overline{z})^{-1})$, general and specialized
lower bounds on the closed critical strip $0 \le \mathrm{Re}(z) \le 1$, explicit
right-half-plane second-order digamma asymptotics, and the generalized Stechkin–McCurley
digamma difference inequalities (including the `M`/`C` decomposition and a sharpened
$O(\|z\|^{-2})$ variant).

## Main declarations

- `Real.stechkinSigma₁`, `Real.stechkinSigma₁_def`, `Real.goldenRatio_lt_stechkinSigma₁`,
  `Real.lt_stechkinSigma₁`, `Real.stechkinSigma₁_lt_of_lt_goldenRatio`:
  Stechkin's companion abscissa $\sigma_1 = \frac{1}{2} + \frac{1}{2}\sqrt{1 + 4\sigma^2}$.
- `Real.stechkinKappa`, `Real.stechkinKappa_def`, `Real.stechkinKappa_pos`,
  `Real.stechkinKappa_lt_one`: Stechkin's constant $\kappa = 1 - 1/\sqrt{5}$.
- `Complex.stechkinKernel`, `Complex.stechkinKernel_def`,
  `Complex.stechkinKernel_sub_nonneg`, `Complex.re_inv_add_conj_sub_nonneg`,
  `Complex.stechkinKernel_lt_sqrt_five`, `Complex.neg_one_lt_re_inv_add_conj_sub`,
  `Complex.re_inv_add_conj_sub_ge_neg_three_fifths`,
  `Complex.re_inv_add_conj_sub_ge_of_im_eq_three_mul`,
  `Complex.re_inv_add_conj_sub_ge_numeric_of_im_eq_three_mul`:
  Stechkin's kernel and differencing lower bounds.
- `Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_re_pos`,
  `Complex.norm_digamma_sub_log_add_inv_two_mul_le_inv_two_re`,
  `Complex.re_digamma_le_log_sub_inv_two_mul_ofReal`,
  `Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_pos`:
  explicit right-half-plane and positive-real digamma asymptotic bounds.
- `Complex.re_digamma_stechkin_diff_le`, `Real.stechkinGammaMain`,
  `Real.stechkinGammaConst`, `Complex.re_digamma_stechkin_diff_le_main_add_const`,
  `Complex.re_digamma_sub_inv_sqrt_five_le_of_re_le`,
  `Complex.re_digamma_stechkin_diff_le_sharp`,
  `Complex.re_digamma_stechkin_diff_le_sharp_uniform`:
  generalized Stechkin–McCurley digamma difference bounds and sharpened variants.

## References

* Steven Creech, Alia Hamieh, Simran Khunger, Kaneenika Sinha, Jakob Streipel, et al., *Explicit
  zero-free regions for automorphic $L$-functions*, arXiv:2509.20873 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Complex Real Filter Set Topology MeasureTheory intervalIntegral

namespace Real

/-! ### Stechkin parameters -/

/-- Stechkin's companion abscissa `σ₁ = 1 / 2 + 1 / 2 * √(1 + 4 * σ ^ 2)`. -/
noncomputable def stechkinSigma₁ (σ : ℝ) : ℝ :=
  1 / 2 + 1 / 2 * Real.sqrt (1 + 4 * σ ^ 2)

/-- Defining formula for `Real.stechkinSigma₁`. -/
lemma stechkinSigma₁_def (σ : ℝ) :
    stechkinSigma₁ σ = 1 / 2 + 1 / 2 * Real.sqrt (1 + 4 * σ ^ 2) := rfl

@[simp]
lemma stechkinSigma₁_one : stechkinSigma₁ 1 = goldenRatio := by
  rw [stechkinSigma₁_def, goldenRatio]
  norm_num
  ring

/-- For `1 < σ`, Stechkin's companion abscissa strictly exceeds the golden ratio. -/
theorem goldenRatio_lt_stechkinSigma₁ {σ : ℝ} (hσ : 1 < σ) :
    goldenRatio < stechkinSigma₁ σ := by
  rw [stechkinSigma₁_def, goldenRatio]
  have hsqrt : Real.sqrt 5 < Real.sqrt (1 + 4 * σ ^ 2) :=
    Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  linarith

/-- For `1 ≤ σ`, Stechkin's companion abscissa is at least the golden ratio. -/
theorem goldenRatio_le_stechkinSigma₁ {σ : ℝ} (hσ : 1 ≤ σ) :
    goldenRatio ≤ stechkinSigma₁ σ := by
  rcases eq_or_lt_of_le hσ with rfl | hgt
  · simp
  · exact (goldenRatio_lt_stechkinSigma₁ hgt).le

/-- Every real number `σ` lies strictly below `stechkinSigma₁ σ`. -/
theorem lt_stechkinSigma₁ (σ : ℝ) : σ < stechkinSigma₁ σ := by
  rw [stechkinSigma₁_def]
  have hpos : 0 < Real.sqrt (1 + 4 * σ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  by_cases h : σ ≤ 1 / 2
  · linarith
  · push Not at h
    have hsq : (σ - 1 / 2) ^ 2 < (1 / 2 * Real.sqrt (1 + 4 * σ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    have hsub := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    linarith

/-- For `0 ≤ σ < Real.goldenRatio`, Stechkin's companion abscissa satisfies
`stechkinSigma₁ σ < 2.2`. -/
theorem stechkinSigma₁_lt_of_lt_goldenRatio {σ : ℝ} (hσ₀ : 0 ≤ σ)
    (hσ : σ < goldenRatio) : stechkinSigma₁ σ < 2.2 := by
  rw [stechkinSigma₁_def]
  have hsq_sigma : σ ^ 2 < goldenRatio ^ 2 := by nlinarith [goldenRatio_pos]
  have hsqrt5 : Real.sqrt 5 < 2.28 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hgr : goldenRatio ^ 2 = (1 + Real.sqrt 5) / 2 + 1 := by
    rw [goldenRatio_sq, goldenRatio]
  have hrad : 1 + 4 * σ ^ 2 < 3.4 ^ 2 := by linarith
  have hrt : Real.sqrt (1 + 4 * σ ^ 2) < 3.4 := (Real.sqrt_lt' (by norm_num)).mpr hrad
  linarith

/-- Stechkin's difference coefficient `κ = 1 - 1 / √5`. -/
noncomputable def stechkinKappa : ℝ := 1 - 1 / Real.sqrt 5

/-- Defining formula for `Real.stechkinKappa`. -/
lemma stechkinKappa_def : stechkinKappa = 1 - 1 / Real.sqrt 5 := rfl

/-- Positivity of `Real.stechkinKappa`. -/
theorem stechkinKappa_pos : 0 < stechkinKappa := by
  rw [stechkinKappa_def]
  have h1 : (1 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith [(div_lt_one (by positivity)).mpr h1]

/-- Upper bound `Real.stechkinKappa < 1`. -/
theorem stechkinKappa_lt_one : stechkinKappa < 1 := by
  rw [stechkinKappa_def]
  have hpos : 0 < 1 / Real.sqrt 5 := by positivity
  linarith

end Real

namespace Complex

/-! ### Stechkin kernel and zero-isolating bounds -/

/-- The symmetrized Stechkin zero-kernel `((s - z)⁻¹ + (s - 1 + conj z)⁻¹).re`. -/
noncomputable def stechkinKernel (s z : ℂ) : ℝ :=
  ((s - z)⁻¹ + (s - 1 + starRingEnd ℂ z)⁻¹).re

/-- Defining formula for `Complex.stechkinKernel`. -/
lemma stechkinKernel_def (s z : ℂ) :
    stechkinKernel s z = ((s - z)⁻¹ + (s - 1 + starRingEnd ℂ z)⁻¹).re := rfl

@[simp]
lemma stechkinKernel_one_sub_conj (s z : ℂ) :
    stechkinKernel s (1 - starRingEnd ℂ z) = stechkinKernel s z := by
  simp only [stechkinKernel_def, map_sub, map_one, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  rw [show s - (1 - (starRingEnd ℂ) z) = s - 1 + (starRingEnd ℂ) z by ring,
    show s - 1 + (1 - z) = s - z by ring, add_comm]

private lemma re_inv_eq (w : ℂ) : (w⁻¹).re = w.re / (w.re ^ 2 + w.im ^ 2) := by
  rw [Complex.inv_re, Complex.normSq_apply]
  ring

private lemma stechkinKernel_eq_div {σ t : ℝ} (hσ : 1 < σ) {z : ℂ}
    (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) :
    let a := σ - 1 / 2
    let p := (z.re - 1 / 2) ^ 2
    let u := (t - z.im) ^ 2
    let x₀ := a ^ 2 - p
    stechkinKernel ((σ : ℂ) + (t : ℂ) * I) z =
      2 * a * (x₀ + u) / (x₀ ^ 2 + 2 * (x₀ + 2 * p) * u + u ^ 2) := by
  intro a p u x₀
  set d := z.re - 1 / 2
  have hd_lo : -(1 / 2 : ℝ) ≤ d := by dsimp [d]; linarith
  have hd_hi : d ≤ 1 / 2 := by dsimp [d]; linarith
  have had_sub : 0 < a - d := by dsimp [a]; linarith
  have had_add : 0 < a + d := by dsimp [a]; linarith
  have hden1 : 0 < (a - d) ^ 2 + u := by positivity
  have hden2 : 0 < (a + d) ^ 2 + u := by positivity
  have hw1 : (((σ : ℂ) + (t : ℂ) * I - z)⁻¹).re = (a - d) / ((a - d) ^ 2 + u) := by
    rw [re_inv_eq]
    have hre : ((σ : ℂ) + (t : ℂ) * I - z).re = a - d := by simp [a, d]
    have him : ((σ : ℂ) + (t : ℂ) * I - z).im = t - z.im := by simp
    rw [hre, him]
  have hw2 : (((σ : ℂ) + (t : ℂ) * I - 1 + starRingEnd ℂ z)⁻¹).re =
      (a + d) / ((a + d) ^ 2 + u) := by
    rw [re_inv_eq]
    have hre : ((σ : ℂ) + (t : ℂ) * I - 1 + starRingEnd ℂ z).re = a + d := by
      simp [a, d]; ring
    have him : ((σ : ℂ) + (t : ℂ) * I - 1 + starRingEnd ℂ z).im = t - z.im := by
      simp; ring
    rw [hre, him]
  rw [stechkinKernel_def, add_re, hw1, hw2, div_add_div _ _ hden1.ne' hden2.ne']
  have hden_prod : ((a - d) ^ 2 + u) * ((a + d) ^ 2 + u) =
      x₀ ^ 2 + 2 * (x₀ + 2 * p) * u + u ^ 2 := by
    dsimp [x₀, p, d]; ring
  rw [hden_prod]
  congr 1
  dsimp [x₀, p, d]; ring

/-- Stechkin's kernel difference inequality on the closed critical strip `0 ≤ z.re ≤ 1`:
for `1 < σ` and `t : ℝ`,
`0 ≤ stechkinKernel (σ + t * I) z - (1 / √5) * stechkinKernel (stechkinSigma₁ σ + t * I) z`. -/
theorem stechkinKernel_sub_nonneg {σ t : ℝ} (hσ : 1 < σ) {z : ℂ}
    (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) :
    0 ≤ stechkinKernel ((σ : ℂ) + (t : ℂ) * I) z -
      (1 / Real.sqrt 5) * stechkinKernel ((Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * I) z := by
  have hσ₁ : 1 < Real.stechkinSigma₁ σ :=
    Real.one_lt_goldenRatio.trans (Real.goldenRatio_lt_stechkinSigma₁ hσ)
  rw [stechkinKernel_eq_div hσ hz0 hz1, stechkinKernel_eq_div hσ₁ hz0 hz1]
  set a := σ - 1 / 2
  set b := Real.stechkinSigma₁ σ - 1 / 2
  set p := (z.re - 1 / 2) ^ 2
  set u := (t - z.im) ^ 2
  set x₀ := a ^ 2 - p
  set y₀ := b ^ 2 - p
  have ha : 1 / 2 < a := by dsimp [a]; linarith
  have hb_eq : b = 1 / 2 * Real.sqrt (1 + 4 * σ ^ 2) := by
    dsimp [b]; rw [Real.stechkinSigma₁_def]; ring
  have hb_pos : 0 < b := by rw [hb_eq]; positivity
  have hb_sq : b ^ 2 = a ^ 2 + a + 1 / 2 := by
    rw [hb_eq, mul_pow, Real.sq_sqrt (by positivity)]; dsimp [a]; ring
  have hp0 : 0 ≤ p := sq_nonneg _
  have hp1 : p ≤ 1 / 4 := by
    have hlo : -(1 / 2 : ℝ) ≤ z.re - 1 / 2 := by linarith
    have hhi : z.re - 1 / 2 ≤ 1 / 2 := by linarith
    dsimp [p]; nlinarith only [hlo, hhi]
  have hx₀ : 0 < x₀ := by dsimp [x₀]; nlinarith only [ha, hp1]
  have hy₀_sub_x₀ : y₀ - x₀ = a + 1 / 2 := by dsimp [y₀, x₀]; rw [hb_sq]; ring
  have hy₀ : 0 < y₀ := by linarith
  have hu : 0 ≤ u := sq_nonneg _
  have hs5 : 0 < Real.sqrt 5 := by positivity
  have hsqrt5_a_gt_b : b < Real.sqrt 5 * a := by
    have hsq : b ^ 2 < (Real.sqrt 5 * a) ^ 2 := by
      rw [hb_sq, mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith only [ha]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  set Da := x₀ ^ 2 + 2 * (x₀ + 2 * p) * u + u ^ 2
  set Db := y₀ ^ 2 + 2 * (y₀ + 2 * p) * u + u ^ 2
  have hDa : 0 < Da := by dsimp [Da]; positivity
  have hDb : 0 < Db := by dsimp [Db]; positivity
  have hid : Real.sqrt 5 * (2 * a * (x₀ + u)) * Db - 2 * b * (y₀ + u) * Da =
      2 * ((Real.sqrt 5 * a - b) * u ^ 3 +
        ((Real.sqrt 5 * a - b) * (y₀ + 2 * x₀ + 4 * p) + Real.sqrt 5 * a * (y₀ - x₀)) * u ^ 2 +
        ((Real.sqrt 5 * a - b) * (x₀ ^ 2 + 2 * x₀ * y₀ + 4 * p * y₀) +
          Real.sqrt 5 * a * (y₀ - x₀) * (y₀ + x₀ - 4 * p)) * u +
        x₀ * y₀ * (Real.sqrt 5 * a * y₀ - b * x₀)) := by
    dsimp [Da, Db]; ring
  have hsum_4p : 0 < y₀ + x₀ - 4 * p := by dsimp [y₀, x₀]; rw [hb_sq]; nlinarith only [ha, hp1]
  have hc3 : 0 < Real.sqrt 5 * a - b := sub_pos.mpr hsqrt5_a_gt_b
  have hc2 : 0 < (Real.sqrt 5 * a - b) * (y₀ + 2 * x₀ + 4 * p) +
      Real.sqrt 5 * a * (y₀ - x₀) := by
    have h1 : 0 < y₀ + 2 * x₀ + 4 * p := by linarith
    have h2 : 0 < y₀ - x₀ := by linarith
    positivity
  have hc1 : 0 < (Real.sqrt 5 * a - b) * (x₀ ^ 2 + 2 * x₀ * y₀ + 4 * p * y₀) +
      Real.sqrt 5 * a * (y₀ - x₀) * (y₀ + x₀ - 4 * p) := by
    have h1 : 0 < x₀ ^ 2 + 2 * x₀ * y₀ + 4 * p * y₀ := by positivity
    have h2 : 0 < y₀ - x₀ := by linarith
    positivity
  have hc0 : 0 < x₀ * y₀ * (Real.sqrt 5 * a * y₀ - b * x₀) := by
    have hdiff : Real.sqrt 5 * a * y₀ - b * x₀ =
        (Real.sqrt 5 * a - b) * x₀ + Real.sqrt 5 * a * (y₀ - x₀) := by ring
    have h2 : 0 < y₀ - x₀ := by linarith
    have h3 : 0 < Real.sqrt 5 * a * y₀ - b * x₀ := by rw [hdiff]; positivity
    positivity
  have hpoly : 0 ≤ Real.sqrt 5 * (2 * a * (x₀ + u)) * Db - 2 * b * (y₀ + u) * Da := by
    rw [hid]; positivity
  rw [sub_nonneg]
  calc (1 / Real.sqrt 5) * (2 * b * (y₀ + u) / Db) =
        2 * b * (y₀ + u) / (Real.sqrt 5 * Db) := by field_simp
    _ ≤ 2 * a * (x₀ + u) / Da := by
        rw [div_le_div_iff₀ (by positivity) hDa]
        linarith only [hpoly]

/-- Stechkin's isolated-zero inequality on `1 / 2 ≤ z.re ≤ 1`: when `z.im = t` and `1 < σ`,
`0 ≤ ((σ + t * I - 1 + conj z)⁻¹).re - (1 / √5) * stechkinKernel (stechkinSigma₁ σ + t * I) z`. -/
theorem re_inv_add_conj_sub_nonneg {σ t : ℝ} (hσ : 1 < σ) {z : ℂ}
    (hz0 : 1 / 2 ≤ z.re) (hz1 : z.re ≤ 1) (ht : z.im = t) :
    0 ≤ (((σ : ℂ) + (t : ℂ) * I - 1 + starRingEnd ℂ z)⁻¹).re -
      (1 / Real.sqrt 5) * stechkinKernel ((Real.stechkinSigma₁ σ : ℂ) + (t : ℂ) * I) z := by
  have hσ₁ : 1 < Real.stechkinSigma₁ σ :=
    Real.one_lt_goldenRatio.trans (Real.goldenRatio_lt_stechkinSigma₁ hσ)
  rw [stechkinKernel_eq_div hσ₁ (by linarith) hz1]
  set a := σ - 1 / 2
  set b := Real.stechkinSigma₁ σ - 1 / 2
  set d := z.re - 1 / 2
  have ha : 1 / 2 < a := by dsimp [a]; linarith
  have hd0 : 0 ≤ d := by dsimp [d]; linarith
  have hd1 : d ≤ 1 / 2 := by dsimp [d]; linarith
  have hb_eq : b = 1 / 2 * Real.sqrt (1 + 4 * σ ^ 2) := by
    dsimp [b]; rw [Real.stechkinSigma₁_def]; ring
  have hb_pos : 0 < b := by rw [hb_eq]; positivity
  have hb_sq : b ^ 2 = a ^ 2 + a + 1 / 2 := by
    rw [hb_eq, mul_pow, Real.sq_sqrt (by positivity)]; dsimp [a]; ring
  have had : 0 < a + d := by linarith
  have hw : (((σ : ℂ) + (t : ℂ) * I - 1 + starRingEnd ℂ z)⁻¹).re = (a + d)⁻¹ := by
    rw [re_inv_eq]
    have hre : ((σ : ℂ) + (t : ℂ) * I - 1 + starRingEnd ℂ z).re = a + d := by
      simp [a, d]; ring
    have him : ((σ : ℂ) + (t : ℂ) * I - 1 + starRingEnd ℂ z).im = 0 := by simp [ht]
    rw [hre, him]
    field_simp
    ring
  have hu : (t - z.im) ^ 2 = 0 := by rw [ht]; ring
  set y₀ := b ^ 2 - d ^ 2
  have hy₀ : 0 < y₀ := by dsimp [y₀]; rw [hb_sq]; nlinarith only [ha, hd0, hd1]
  have hsim : 2 * b * (y₀ + (t - z.im) ^ 2) /
      (y₀ ^ 2 + 2 * (y₀ + 2 * d ^ 2) * (t - z.im) ^ 2 + (t - z.im) ^ 4) = 2 * b / y₀ := by
    rw [show (t - z.im) ^ 4 = ((t - z.im) ^ 2) ^ 2 by ring, hu]
    have hy₀_ne : y₀ ≠ 0 := hy₀.ne'
    field_simp
    ring
  have hs5 : 0 < Real.sqrt 5 := by positivity
  have hg_half : 0 < Real.sqrt 5 * (b ^ 2 - 1 / 4) - 2 * b * (a + 1 / 2) := by
    have hb_quarter : b ^ 2 - 1 / 4 = (a + 1 / 2) ^ 2 := by rw [hb_sq]; ring
    rw [hb_quarter]
    have h5sq : (2 * b) ^ 2 < (Real.sqrt 5 * (a + 1 / 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hb_sq]
      nlinarith only [ha]
    have h2b : 2 * b < Real.sqrt 5 * (a + 1 / 2) :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) h5sq
    have h1 : 0 < Real.sqrt 5 * (a + 1 / 2) - 2 * b := sub_pos.mpr h2b
    have hpos_a : 0 < a + 1 / 2 := by linarith
    have hid1 : Real.sqrt 5 * (a + 1 / 2) ^ 2 - 2 * b * (a + 1 / 2) =
        (Real.sqrt 5 * (a + 1 / 2) - 2 * b) * (a + 1 / 2) := by ring
    rw [hid1]
    exact mul_pos h1 hpos_a
  have hid : Real.sqrt 5 * y₀ - 2 * b * (a + d) =
      (Real.sqrt 5 * (b ^ 2 - 1 / 4) - 2 * b * (a + 1 / 2)) +
        Real.sqrt 5 * (1 / 4 - d ^ 2) + 2 * b * (1 / 2 - d) := by
    dsimp [y₀]; ring
  have h14 : 0 ≤ 1 / 4 - d ^ 2 := by nlinarith only [hd0, hd1]
  have h12 : 0 ≤ 1 / 2 - d := by linarith
  have hres : 0 ≤ Real.sqrt 5 * y₀ - 2 * b * (a + d) := by
    rw [hid]
    exact add_nonneg (add_nonneg hg_half.le (mul_nonneg hs5.le h14))
      (mul_nonneg (by positivity) h12)
  rw [hw, show (z.re - 1 / 2) ^ 2 = d ^ 2 from rfl,
    show ((t - z.im) ^ 2) ^ 2 = (t - z.im) ^ 4 by ring, hsim, sub_nonneg]
  calc (1 / Real.sqrt 5) * (2 * b / y₀) = 2 * b / (Real.sqrt 5 * y₀) := by field_simp
    _ ≤ (a + d)⁻¹ := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) had]
        linarith only [hres]

private lemma re_inv_le_inv_re {w : ℂ} (hw : 0 < w.re) : (w⁻¹).re ≤ w.re⁻¹ := by
  rw [re_inv_eq, inv_eq_one_div]
  calc w.re / (w.re ^ 2 + w.im ^ 2) ≤ w.re / w.re ^ 2 :=
        div_le_div_of_nonneg_left hw.le (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
    _ = 1 / w.re := by rw [sq, div_mul_cancel_left₀ hw.ne', one_div]

private lemma stechkinKernel_ofReal_lt_sqrt_five {σ : ℝ} (hσ : 1 < σ) {z : ℂ}
    (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) :
    stechkinKernel (Real.stechkinSigma₁ σ : ℂ) z < Real.sqrt 5 := by
  set σ₁ := Real.stechkinSigma₁ σ
  have hφ_lt : Real.goldenRatio < σ₁ := Real.goldenRatio_lt_stechkinSigma₁ hσ
  have hx1 : 0 < σ₁ - z.re := by linarith [Real.one_lt_goldenRatio]
  have hx2 : 0 < σ₁ - 1 + z.re := by linarith [Real.one_lt_goldenRatio]
  have h1 : (((σ₁ : ℂ) - z)⁻¹).re ≤ (σ₁ - z.re)⁻¹ := by
    simpa using re_inv_le_inv_re (w := (σ₁ : ℂ) - z) (by simpa using hx1)
  have h2 : (((σ₁ : ℂ) - 1 + starRingEnd ℂ z)⁻¹).re ≤ (σ₁ - 1 + z.re)⁻¹ := by
    simpa using re_inv_le_inv_re (w := (σ₁ : ℂ) - 1 + starRingEnd ℂ z) (by simpa using hx2)
  have hsum_le : stechkinKernel (σ₁ : ℂ) z ≤ (σ₁ - z.re)⁻¹ + (σ₁ - 1 + z.re)⁻¹ := by
    rw [stechkinKernel_def, add_re]
    exact add_le_add h1 h2
  set b := σ₁ - 1 / 2
  set d := z.re - 1 / 2
  have hb_gt : Real.sqrt 5 / 2 < b := by dsimp [b]; rw [Real.goldenRatio] at hφ_lt; linarith
  have hb_pos : 0 < b := by linarith [Real.sqrt_nonneg 5]
  have hd_sq : d ^ 2 ≤ 1 / 4 := by
    have hlo : -(1 / 2 : ℝ) ≤ d := by dsimp [d]; linarith
    have hhi : d ≤ 1 / 2 := by dsimp [d]; linarith
    nlinarith only [hlo, hhi]
  have hbd : 0 < b ^ 2 - d ^ 2 := by
    have hsq : (Real.sqrt 5 / 2) ^ 2 < b ^ 2 := by
      nlinarith only [hb_gt, Real.sqrt_nonneg 5]
    rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
    linarith
  have hcomb : (σ₁ - z.re)⁻¹ + (σ₁ - 1 + z.re)⁻¹ = 2 * b / (b ^ 2 - d ^ 2) := by
    have he1 : σ₁ - z.re = b - d := by dsimp [b, d]; ring
    have he2 : σ₁ - 1 + z.re = b + d := by dsimp [b, d]; ring
    have hbd1 : b - d ≠ 0 := by linarith
    have hbd2 : b + d ≠ 0 := by linarith
    rw [he1, he2, inv_eq_one_div, inv_eq_one_div]
    field_simp
    ring
  have hlt : 2 * b / (b ^ 2 - d ^ 2) < Real.sqrt 5 := by
    rw [div_lt_iff₀ hbd]
    have hfact : (b - Real.sqrt 5 / 2) * (Real.sqrt 5 * b + 1 / 2) =
        Real.sqrt 5 * (b ^ 2 - 1 / 4) - 2 * b := by
      have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
      calc (b - Real.sqrt 5 / 2) * (Real.sqrt 5 * b + 1 / 2)
          = Real.sqrt 5 * b ^ 2 + b / 2 - (Real.sqrt 5 * Real.sqrt 5) / 2 * b -
              Real.sqrt 5 / 4 := by ring
        _ = Real.sqrt 5 * (b ^ 2 - 1 / 4) - 2 * b := by rw [h5]; ring
    have hpos1 : 0 < b - Real.sqrt 5 / 2 := sub_pos.mpr hb_gt
    have hpos2 : 0 < Real.sqrt 5 * b + 1 / 2 := by
      nlinarith only [hb_pos, Real.sqrt_nonneg 5]
    have hstrict : 0 < Real.sqrt 5 * (b ^ 2 - 1 / 4) - 2 * b := by
      rw [← hfact]; exact mul_pos hpos1 hpos2
    have hmono : Real.sqrt 5 * (b ^ 2 - 1 / 4) ≤ Real.sqrt 5 * (b ^ 2 - d ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg 5)
    linarith
  linarith [hsum_le, hcomb]

/-- McCurley's `t = 0` bound: for `1 < σ < Real.goldenRatio`, `1 / 2 ≤ z.re ≤ 1`, and
`|z.im| < 1`,
`-3 / 5 ≤ ((σ - 1 + conj z)⁻¹).re - (1 / √5) * stechkinKernel (stechkinSigma₁ σ) z`. -/
theorem re_inv_add_conj_sub_ge_neg_three_fifths {σ : ℝ} (hσ₁ : 1 < σ)
    (hσ₂ : σ < Real.goldenRatio) {z : ℂ} (hz0 : 1 / 2 ≤ z.re) (hz1 : z.re ≤ 1)
    (him : |z.im| < 1) :
    (-3 / 5 : ℝ) ≤ (((σ : ℂ) - 1 + starRingEnd ℂ z)⁻¹).re -
      (1 / Real.sqrt 5) * stechkinKernel (Real.stechkinSigma₁ σ : ℂ) z := by
  have hk_lt : (1 / Real.sqrt 5) * stechkinKernel (Real.stechkinSigma₁ σ : ℂ) z < 1 := by
    rw [one_div_mul_eq_div, div_lt_one (by positivity)]
    exact stechkinKernel_ofReal_lt_sqrt_five hσ₁ (by linarith) hz1
  set u := σ - 1 + z.re
  have hu_lo : 1 / 2 < u := by dsimp [u]; linarith
  have hu_hi : u < 2 := by dsimp [u]; linarith [Real.goldenRatio_lt_two]
  have hy_sq : z.im ^ 2 < 1 := by nlinarith [sq_abs z.im, abs_nonneg z.im]
  have hre_term : (2 / 5 : ℝ) ≤ (((σ : ℂ) - 1 + starRingEnd ℂ z)⁻¹).re := by
    rw [re_inv_eq]
    have hre : ((σ : ℂ) - 1 + starRingEnd ℂ z).re = u := by simp [u]
    have him' : ((σ : ℂ) - 1 + starRingEnd ℂ z).im = -z.im := by simp
    rw [hre, him', neg_sq]
    have h1 : u / (u ^ 2 + 1) ≤ u / (u ^ 2 + z.im ^ 2) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    have h2 : (2 / 5 : ℝ) ≤ u / (u ^ 2 + 1) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hu_lo, hu_hi]
    exact h2.trans h1
  linarith

/-- Stechkin's `3t` bound: for `1 < σ` and `1 / 2 ≤ z.re ≤ 1`, `-Real.goldenRatio / √5 - 2 / 5`
bounds `((σ + (3 * z.im : ℝ) * I - 1 + conj z)⁻¹).re - (1 / √5) *
stechkinKernel (stechkinSigma₁ σ + (3 * z.im : ℝ) * I) z` from below. -/
theorem re_inv_add_conj_sub_ge_of_im_eq_three_mul {σ : ℝ} (hσ : 1 < σ) {z : ℂ}
    (hz0 : 1 / 2 ≤ z.re) (hz1 : z.re ≤ 1) :
    -Real.goldenRatio / Real.sqrt 5 - 2 / 5 ≤
      (((σ : ℂ) + ((3 * z.im : ℝ) : ℂ) * I - 1 + starRingEnd ℂ z)⁻¹).re -
        (1 / Real.sqrt 5) *
          stechkinKernel ((Real.stechkinSigma₁ σ : ℂ) + ((3 * z.im : ℝ) : ℂ) * I) z := by
  set σ₁ := Real.stechkinSigma₁ σ
  have hφ_lt : Real.goldenRatio < σ₁ := Real.goldenRatio_lt_stechkinSigma₁ hσ
  have hpos_first : 0 < (((σ : ℂ) + ((3 * z.im : ℝ) : ℂ) * I - 1 + starRingEnd ℂ z)⁻¹).re := by
    rw [re_inv_eq]
    have hre : ((σ : ℂ) + ((3 * z.im : ℝ) : ℂ) * I - 1 + starRingEnd ℂ z).re =
        σ - 1 + z.re := by simp
    rw [hre]
    have hre_pos : 0 < σ - 1 + z.re := by linarith
    positivity
  have h1 : (((σ₁ : ℂ) + ((3 * z.im : ℝ) : ℂ) * I - z)⁻¹).re ≤ Real.goldenRatio := by
    have hx : 0 < σ₁ - z.re := by linarith [Real.one_lt_goldenRatio]
    have hle1 : (((σ₁ : ℂ) + ((3 * z.im : ℝ) : ℂ) * I - z)⁻¹).re ≤ (σ₁ - z.re)⁻¹ := by
      simpa using re_inv_le_inv_re (w := (σ₁ : ℂ) + ((3 * z.im : ℝ) : ℂ) * I - z)
        (by simpa using hx)
    have hle2 : (σ₁ - z.re)⁻¹ ≤ (Real.goldenRatio - 1)⁻¹ :=
      inv_anti₀ (by linarith [Real.one_lt_goldenRatio]) (by linarith)
    have hgr_inv : (Real.goldenRatio - 1)⁻¹ = Real.goldenRatio :=
      inv_eq_of_mul_eq_one_right (by linarith [Real.goldenRatio_sq])
    linarith
  have h2 : (((σ₁ : ℂ) + ((3 * z.im : ℝ) : ℂ) * I - 1 + starRingEnd ℂ z)⁻¹).re ≤
      2 / Real.sqrt 5 := by
    have hx : 0 < σ₁ - 1 + z.re := by linarith [Real.one_lt_goldenRatio]
    have hle1 : (((σ₁ : ℂ) + ((3 * z.im : ℝ) : ℂ) * I - 1 + starRingEnd ℂ z)⁻¹).re ≤
        (σ₁ - 1 + z.re)⁻¹ := by
      simpa using
        re_inv_le_inv_re (w := (σ₁ : ℂ) + ((3 * z.im : ℝ) : ℂ) * I - 1 + starRingEnd ℂ z)
          (by simpa using hx)
    have hpos_half : 0 < Real.goldenRatio - 1 / 2 := by
      linarith [Real.one_lt_goldenRatio]
    have hle2 : (σ₁ - 1 + z.re)⁻¹ ≤ (Real.goldenRatio - 1 / 2)⁻¹ :=
      inv_anti₀ hpos_half (by linarith)
    have hgr_half : (Real.goldenRatio - 1 / 2)⁻¹ = 2 / Real.sqrt 5 := by
      rw [Real.goldenRatio]; field_simp; ring
    linarith
  have hk_bound : (1 / Real.sqrt 5) * stechkinKernel ((σ₁ : ℂ) + ((3 * z.im : ℝ) : ℂ) * I) z ≤
      Real.goldenRatio / Real.sqrt 5 + 2 / 5 := by
    rw [stechkinKernel_def, add_re]
    have hsum := add_le_add h1 h2
    calc (1 / Real.sqrt 5) * _ ≤ (1 / Real.sqrt 5) * (Real.goldenRatio + 2 / Real.sqrt 5) := by
          gcongr
      _ = Real.goldenRatio / Real.sqrt 5 + 2 / 5 := by
          have hs5 : Real.sqrt 5 ≠ 0 := by positivity
          have h5sq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
          calc (1 / Real.sqrt 5) * (Real.goldenRatio + 2 / Real.sqrt 5)
              = Real.goldenRatio / Real.sqrt 5 + 2 / (Real.sqrt 5 * Real.sqrt 5) := by ring
            _ = Real.goldenRatio / Real.sqrt 5 + 2 / 5 := by rw [h5sq]
  rw [neg_div]
  linarith

/-- Numerical `3t` bound: for `1 < σ` and `1 / 2 ≤ z.re ≤ 1`, `-1.12361` bounds
`((σ + (3 * z.im : ℝ) * I - 1 + conj z)⁻¹).re - (1 / √5) *
stechkinKernel (stechkinSigma₁ σ + (3 * z.im : ℝ) * I) z` from below. -/
theorem re_inv_add_conj_sub_ge_numeric_of_im_eq_three_mul {σ : ℝ} (hσ : 1 < σ) {z : ℂ}
    (hz0 : 1 / 2 ≤ z.re) (hz1 : z.re ≤ 1) :
    (-1.12361 : ℝ) ≤
      (((σ : ℂ) + ((3 * z.im : ℝ) : ℂ) * I - 1 + starRingEnd ℂ z)⁻¹).re -
        (1 / Real.sqrt 5) *
          stechkinKernel ((Real.stechkinSigma₁ σ : ℂ) + ((3 * z.im : ℝ) : ℂ) * I) z := by
  have hsym := re_inv_add_conj_sub_ge_of_im_eq_three_mul hσ hz0 hz1
  have hsqrt5 : (2.23605 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hnum : (-1.12361 : ℝ) ≤ -Real.goldenRatio / Real.sqrt 5 - 2 / 5 := by
    rw [Real.goldenRatio]
    have hsplit : -((1 + Real.sqrt 5) / 2) / Real.sqrt 5 - 2 / 5 =
        -9 / 10 - (2 * Real.sqrt 5)⁻¹ := by
      have hs5 : Real.sqrt 5 ≠ 0 := by positivity
      field_simp; ring
    rw [hsplit]
    have hinv : (2 * Real.sqrt 5)⁻¹ ≤ (2 * 2.23605 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith)
    linarith
  exact hnum.trans hsym

/-! ### Right-half-plane digamma asymptotic bounds -/

private lemma add_ofReal_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) {t : ℝ} (ht : 0 ≤ t) :
    z + (t : ℂ) ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp only [add_re, ofReal_re, zero_re] at hr
  linarith

private lemma nonpole_of_re_pos {z : ℂ} (hz : 0 < z.re) : ∀ m : ℕ, z ≠ -(m : ℂ) := by
  intro m hm
  have hr := congrArg Complex.re hm
  simp only [neg_re, natCast_re] at hr
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma tendsto_log_add_sub_sum_inv_add_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N : ℕ ↦ Complex.log (s + N) - ∑ k ∈ Finset.Icc 0 N, (s + k)⁻¹)
      atTop (𝓝 (digamma s)) := by
  have hs0 : ∀ m : ℕ, s ≠ -(m : ℂ) := nonpole_of_re_pos hs
  have hgauss : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 0 N, (1 / ((n : ℂ) + 1) - 1 / (s + n)))
      atTop (𝓝 (digamma s + Real.eulerMascheroniConstant)) := by
    have hsum : ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (s + n)) =
        digamma s + Real.eulerMascheroniConstant := by
      linear_combination -(Complex.digamma_eq_gaussSeries hs0)
    have ht := (Complex.summable_gaussSeries s).hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)
    rw [hsum] at ht
    simpa only [Function.comp_def, Nat.range_succ_eq_Icc_zero] using ht
  have hlog_diff : Tendsto (fun N : ℕ ↦ Complex.log (s + N) - (Real.log ((N : ℝ) + 2) : ℂ))
      atTop (𝓝 0) := by
    have hiR : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    have hi : Tendsto (fun N : ℕ ↦ ((N : ℂ) + 2)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ofReal_inv, ofReal_add, ofReal_natCast, ofReal_ofNat,
        ofReal_zero] using continuous_ofReal.continuousAt.tendsto.comp hiR
    let w : ℕ → ℂ := fun N ↦ 1 + (s - 2) * ((N : ℂ) + 2)⁻¹
    have hw : Tendsto w atTop (𝓝 (1 : ℂ)) := by
      simpa only [w, mul_zero, add_zero] using (hi.const_mul (s - 2)).const_add 1
    have hl := (Complex.hasDerivAt_log
      (by simp [mem_slitPlane_iff] : (1 : ℂ) ∈ slitPlane)).continuousAt.tendsto.comp hw
    have heq (N : ℕ) : s + N = w N * (((N : ℝ) + 2 : ℝ) : ℂ) := by
      dsimp [w]; push_cast
      have hn : (N : ℂ) + 2 ≠ 0 := by
        intro hn; have hr := congrArg Complex.re hn; norm_num at hr
        linarith [Nat.cast_nonneg (α := ℝ) N]
      field_simp; ring
    have hnz (N : ℕ) : w N ≠ 0 := fun h ↦
      add_ofReal_ne_zero_of_re_pos hs (Nat.cast_nonneg N)
        (by simpa only [ofReal_natCast, h, zero_mul] using heq N)
    convert hl using 1
    · ext N
      rw [heq N, Complex.log_mul_ofReal ((N : ℝ) + 2) (by positivity) (w N) (hnz N)]
      dsimp only [Function.comp_apply]; ring
    · simp
  have hpsi_nat : Tendsto (fun N : ℕ ↦ digamma ((N : ℝ) + 2) - (Real.log ((N : ℝ) + 2) : ℂ))
      atTop (𝓝 0) := by
    have h := (isBigO_digamma_ofReal_sub_log.trans_tendsto tendsto_inv_atTop_zero).comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    convert h using 1
    ext N; dsimp only [Function.comp_apply]
    rw [← ofReal_log (by positivity : 0 ≤ (N : ℝ) + 2)]; push_cast; rfl
  have hsum_eq (N : ℕ) :
      ∑ n ∈ Finset.Icc 0 N, (1 / ((n : ℂ) + 1) - 1 / (s + n)) =
        digamma ((N : ℝ) + 2) + Real.eulerMascheroniConstant -
          ∑ k ∈ Finset.Icc 0 N, (s + k)⁻¹ := by
    have h := digamma_apply_add_nat (nonpole_of_re_pos (by norm_num : (0 : ℝ) < (1 : ℂ).re))
      (N + 1)
    simp only [digamma_one, Nat.cast_add, Nat.cast_one] at h
    rw [show (1 : ℂ) + (N + 1) = (N : ℂ) + 2 by ring] at h
    simp only [Finset.sum_sub_distrib, ← Nat.range_succ_eq_Icc_zero, one_div]
    push_cast; simp_rw [add_comm (1 : ℂ)] at h; linear_combination -h
  have hcomb := (((hgauss.add hlog_diff).sub hpsi_nat).sub_const
    (Real.eulerMascheroniConstant : ℂ))
  convert hcomb using 1
  · ext N; rw [hsum_eq N]; ring
  · simp

private lemma continuousOn_inv_add_ofReal_sq_of_re_pos {s : ℂ} (hs : 0 < s.re) (N : ℕ) :
    ContinuousOn (fun t : ℝ ↦ ((s + (t : ℂ)) ^ 2)⁻¹) (Icc 0 (N : ℝ)) :=
  ((continuousOn_const.add continuous_ofReal.continuousOn).pow 2).inv₀
    fun _ ht ↦ pow_ne_zero _ (add_ofReal_ne_zero_of_re_pos hs ht.1)

private lemma intervalIntegrable_fract_div_add_sq_of_re_pos {s : ℂ} (hs : 0 < s.re) (N : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ ((Int.fract t : ℝ) : ℂ) / (s + t) ^ 2) volume 0 N := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg N)]
  simp only [div_eq_mul_inv]
  apply (continuousOn_inv_add_ofReal_sq_of_re_pos hs N).integrableOn_Icc.bdd_mul
  · exact (continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable
  · exact Eventually.of_forall fun t ↦ by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)] using
        (Int.fract_lt_one t).le

private lemma integral_inv_add_sq_of_re_pos {s : ℂ} (hs : 0 < s.re) (N : ℕ) :
    ∫ t : ℝ in 0..(N : ℝ), ((s + (t : ℂ)) ^ 2)⁻¹ = s⁻¹ - (s + N)⁻¹ := by
  have hd (t : ℝ) (ht : t ∈ uIcc 0 (N : ℝ)) :
      HasDerivAt (fun u : ℝ ↦ -(s + (u : ℂ))⁻¹) (((s + (t : ℂ)) ^ 2)⁻¹) t := by
    rw [uIcc_of_le (Nat.cast_nonneg N)] at ht
    have hne := add_ofReal_ne_zero_of_re_pos hs ht.1
    have h := (((hasDerivAt_id (t : ℂ)).const_add s).inv hne).comp_ofReal.neg
    refine h.congr_deriv ?_
    simp only [id]; field_simp
  rw [integral_eq_sub_of_hasDerivAt hd
    ((continuousOn_inv_add_ofReal_sq_of_re_pos hs N).intervalIntegrable_of_Icc
      (Nat.cast_nonneg N))]
  simp only [ofReal_natCast, ofReal_zero, add_zero]; ring

private lemma log_add_sub_sum_add_inv_two_eq_sawtooth {s : ℂ} (hs : 0 < s.re) (N : ℕ) :
    Complex.log (s + N) - ∑ k ∈ Finset.Icc 0 N, (s + k)⁻¹ - Complex.log s + (2 * s)⁻¹ =
      -(2 * (s + N))⁻¹ +
        ∫ t : ℝ in 0..(N : ℝ), ((Int.fract t - 1 / 2 : ℝ) : ℂ) / (s + t) ^ 2 := by
  have hslit : s ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hs)
  have hsum := sum_inv_add_eq_log_sub_integral_fract hslit N
  have hN := Nat.cast_nonneg (α := ℝ) N
  have hsplit : ∫ t : ℝ in 0..(N : ℝ), ((Int.fract t : ℝ) : ℂ) / (s + t) ^ 2 =
      (∫ t : ℝ in 0..(N : ℝ), ((Int.fract t - 1 / 2 : ℝ) : ℂ) / (s + t) ^ 2) +
        (1 / 2 : ℂ) * ∫ t : ℝ in 0..(N : ℝ), ((s + (t : ℂ)) ^ 2)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · refine integral_congr fun t _ ↦ ?_; push_cast; ring
    · have h1 := intervalIntegrable_fract_div_add_sq_of_re_pos hs N
      have h2 := ((continuousOn_inv_add_ofReal_sq_of_re_pos hs N).intervalIntegrable_of_Icc
        (μ := volume) hN).const_mul (1 / 2 : ℂ)
      refine (h1.sub h2).congr fun t _ ↦ ?_; push_cast; ring
    · exact ((continuousOn_inv_add_ofReal_sq_of_re_pos hs N).intervalIntegrable_of_Icc
        (μ := volume) hN).const_mul _
  have hs0 : s ≠ 0 := slitPlane_ne_zero hslit
  have hsN0 : s + (N : ℝ) ≠ 0 := add_ofReal_ne_zero_of_re_pos hs hN
  have hrat : -s⁻¹ + (1 / 2 : ℂ) * (s⁻¹ - (s + (N : ℝ))⁻¹) + (2 * s)⁻¹ =
      -(2 * (s + (N : ℝ)))⁻¹ := by
    field_simp
    ring
  rw [hsum, hsplit, integral_inv_add_sq_of_re_pos hs N]
  linear_combination hrat

private lemma log_add_sub_sum_add_inv_two_eq_ibp {s : ℂ} (hs : 0 < s.re) (N : ℕ) :
    Complex.log (s + N) - ∑ k ∈ Finset.Icc 0 N, (s + k)⁻¹ - Complex.log s + (2 * s)⁻¹ =
      -(2 * (s + N))⁻¹ + 2 * ∫ t : ℝ in 0..(N : ℝ),
        (((Int.fract t ^ 2 - Int.fract t) / 2 : ℝ) : ℂ) / (s + t) ^ 3 := by
  rw [log_add_sub_sum_add_inv_two_eq_sawtooth hs N]
  congr 1
  let u : ℝ → ℂ := fun t ↦ (((Int.fract t ^ 2 - Int.fract t) / 2 : ℝ) : ℂ)
  let v : ℝ → ℂ := fun t ↦ ((s + (t : ℂ)) ^ 2)⁻¹
  have hN := Nat.cast_nonneg (α := ℝ) N
  have hvd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt v (-2 / (s + t) ^ 3) t := by
    have hne := add_ofReal_ne_zero_of_re_pos hs ht
    have h := (((hasDerivAt_id (t : ℂ)).const_add s).pow 2).inv (pow_ne_zero 2 hne)
    refine HasDerivAt.congr_deriv (f := v) h.comp_ofReal ?_
    simp only [id, Pi.pow_apply]; field_simp; ring
  have hcont3 : ContinuousOn (fun t : ℝ ↦ -2 / (s + (t : ℂ)) ^ 3) (Icc 0 (N : ℝ)) :=
    continuousOn_const.div ((continuousOn_const.add continuous_ofReal.continuousOn).pow 3)
      fun t ht ↦ pow_ne_zero _ (add_ofReal_ne_zero_of_re_pos hs ht.1)
  have hu'int : IntervalIntegrable (fun t : ℝ ↦ ((Int.fract t - 1 / 2 : ℝ) : ℂ)) volume 0 N := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hN).2 ?_
    refine Measure.integrableOn_of_bounded (μ := volume) (M := 1) measure_Icc_lt_top.ne
      ((continuous_ofReal.measurable.comp
        (measurable_fract.sub measurable_const)).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun t ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Int.fract_nonneg t, Int.fract_lt_one t]
  have hibp := integral_deriv_mul_eq_sub_of_hasDeriv_right (u := u) (v := v)
    (u' := fun t ↦ ((Int.fract t - 1 / 2 : ℝ) : ℂ)) (v' := fun t ↦ -2 / (s + t) ^ 3)
    (continuous_ofReal.comp (Int.continuous_fract_sq_sub_fract.div_const 2)).continuousOn
    (fun t ht ↦ by
      rw [uIcc_of_le hN] at ht; exact (hvd t ht.1).continuousAt.continuousWithinAt)
    (fun t _ ↦ ((Int.hasDerivWithinAt_fract_sq_sub_fract t).div_const 2).ofReal_comp.congr_deriv
      (by push_cast; ring))
    (fun t ht ↦ by
      rw [min_eq_left hN] at ht; exact (hvd t ht.1.le).hasDerivWithinAt)
    hu'int (hcont3.intervalIntegrable_of_Icc hN)
  have hu0 : u 0 = 0 := by simp [u]
  have huN : u N = 0 := by simp [u]
  rw [hu0, huN, zero_mul, zero_mul, sub_zero, intervalIntegral.integral_add] at hibp
  · have hrw : ∫ t : ℝ in 0..(N : ℝ), u t * (-2 / (s + t) ^ 3) =
        -2 * ∫ t : ℝ in 0..(N : ℝ), u t / (s + t) ^ 3 := by
      rw [← intervalIntegral.integral_const_mul]
      exact integral_congr fun t _ ↦ by ring
    have hl : ∫ t : ℝ in 0..(N : ℝ), ((Int.fract t - 1 / 2 : ℝ) : ℂ) / (s + t) ^ 2 =
        ∫ t : ℝ in 0..(N : ℝ), ((Int.fract t - 1 / 2 : ℝ) : ℂ) * v t :=
      integral_congr fun t _ ↦ by simp only [v, div_eq_mul_inv]
    rw [hrw] at hibp; rw [hl]; linear_combination hibp
  · exact hu'int.mul_continuousOn fun t ht ↦ by
      rw [uIcc_of_le hN] at ht; exact (hvd t ht.1).continuousAt.continuousWithinAt
  · exact (hcont3.intervalIntegrable_of_Icc hN).continuousOn_mul
      (continuous_ofReal.comp (Int.continuous_fract_sq_sub_fract.div_const 2)).continuousOn

private lemma norm_digamma_sub_log_add_inv_two_mul_le_of_mul_norm_add_le {s : ℂ}
    (hs : 0 < s.re) {c : ℝ} (hc : 0 < c)
    (hden : ∀ t : ℝ, 0 ≤ t → c * (‖s‖ + t) ≤ ‖s + t‖) :
    ‖digamma s - Complex.log s + (2 * s)⁻¹‖ ≤ 1 / (4 * c ^ 3 * ‖s‖ ^ 2) := by
  have hs0 : 0 < ‖s‖ := lt_of_lt_of_le hs (Complex.re_le_norm s)
  have hlim := (((tendsto_log_add_sub_sum_inv_add_of_re_pos hs).sub_const
    (Complex.log s)).add_const (2 * s)⁻¹).norm
  have hb : Tendsto (fun N : ℕ ↦ 1 / (4 * c ^ 3 * ‖s‖ ^ 2) + (2 * c * (‖s‖ + N))⁻¹) atTop
      (𝓝 (1 / (4 * c ^ 3 * ‖s‖ ^ 2) + 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (by positivity)
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)))
  rw [add_zero] at hb
  refine le_of_tendsto_of_tendsto' hlim hb fun N ↦ ?_
  rw [log_add_sub_sum_add_inv_two_eq_ibp hs N]
  have hN := Nat.cast_nonneg (α := ℝ) N
  have hg : ContinuousOn (fun t : ℝ ↦ (8 * c ^ 3 * ‖s‖)⁻¹ * (1 / (‖s‖ + t) ^ 2))
      (Icc 0 (N : ℝ)) :=
    continuousOn_const.mul (continuousOn_const.div
      ((continuousOn_const.add continuousOn_id).pow 2)
      fun t ht ↦ pow_ne_zero _ (by linarith [ht.1]))
  have hnorm (t : ℝ) (ht : 0 ≤ t) :
      ‖(((Int.fract t ^ 2 - Int.fract t) / 2 : ℝ) : ℂ) / (s + t) ^ 3‖ ≤
        (8 * c ^ 3 * ‖s‖)⁻¹ * (1 / (‖s‖ + t) ^ 2) := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hcube : c ^ 3 * (‖s‖ + t) ^ 3 ≤ ‖s + t‖ ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hden t ht) 3
    have hpos : 0 < c ^ 3 * (‖s‖ + t) ^ 3 := by positivity
    calc _ ≤ (1 / 8) / (c ^ 3 * (‖s‖ + t) ^ 3) :=
          div_le_div₀ (by norm_num)
            (by rw [abs_div, abs_two]; linarith [Int.abs_fract_sq_sub_fract_le t]) hpos hcube
      _ ≤ (8 * c ^ 3 * ‖s‖)⁻¹ * (1 / (‖s‖ + t) ^ 2) := by
          rw [div_div, show c ^ 3 * (‖s‖ + t) ^ 3 = c ^ 3 * (‖s‖ + t) * (‖s‖ + t) ^ 2 by ring]
          have h1 : c ^ 3 * ‖s‖ ≤ c ^ 3 * (‖s‖ + t) := by gcongr; linarith
          calc 1 / (8 * (c ^ 3 * (‖s‖ + t) * (‖s‖ + t) ^ 2))
              ≤ 1 / (8 * (c ^ 3 * ‖s‖ * (‖s‖ + t) ^ 2)) := by gcongr
            _ = (8 * c ^ 3 * ‖s‖)⁻¹ * (1 / (‖s‖ + t) ^ 2) := by field_simp
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hN
    (Eventually.of_forall fun t ht ↦ hnorm t ht.1.le) (hg.intervalIntegrable_of_Icc hN)
  have hint_bd : ‖∫ t : ℝ in 0..(N : ℝ),
      (((Int.fract t ^ 2 - Int.fract t) / 2 : ℝ) : ℂ) / (s + t) ^ 3‖ ≤
      1 / (8 * c ^ 3 * ‖s‖ ^ 2) := by
    refine hint.trans ?_
    rw [intervalIntegral.integral_const_mul,
      Real.integral_one_div_add_sq (Set.notMem_uIcc_of_lt hs0 (by positivity))]
    have hN' : 0 ≤ (‖s‖ + (N : ℝ))⁻¹ := by positivity
    calc (8 * c ^ 3 * ‖s‖)⁻¹ * (‖s‖⁻¹ - (‖s‖ + (N : ℝ))⁻¹)
        ≤ (8 * c ^ 3 * ‖s‖)⁻¹ * ‖s‖⁻¹ := by gcongr; exact sub_le_self _ hN'
      _ = 1 / (8 * c ^ 3 * ‖s‖ ^ 2) := by field_simp
  have hsN := hden N hN
  have hcN : 0 < c * (‖s‖ + N) := by positivity
  calc _ ≤ ‖(2 * (s + N))⁻¹‖ + 2 * (1 / (8 * c ^ 3 * ‖s‖ ^ 2)) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_mul, Complex.norm_two]; gcongr
    _ ≤ (2 * c * (‖s‖ + N))⁻¹ + 2 * (1 / (8 * c ^ 3 * ‖s‖ ^ 2)) := by
        gcongr; rw [norm_inv, norm_mul, Complex.norm_two, mul_assoc]; gcongr
        simpa only [ofReal_natCast] using hsN
    _ = _ := by ring

/-- Second-order digamma bound in the open right half-plane `0 < z.re`:
`‖digamma z - Complex.log z + (2 * z)⁻¹‖ ≤ 1 / (√2 * ‖z‖ ^ 2)`. -/
theorem norm_digamma_sub_log_add_inv_two_mul_le_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ‖digamma z - Complex.log z + (2 * z)⁻¹‖ ≤ 1 / (Real.sqrt 2 * ‖z‖ ^ 2) := by
  have hc : 0 < 1 / Real.sqrt 2 := by positivity
  have hden (t : ℝ) (ht : 0 ≤ t) : 1 / Real.sqrt 2 * (‖z‖ + t) ≤ ‖z + t‖ := by
    have hsq : (1 / Real.sqrt 2 * (‖z‖ + t)) ^ 2 ≤ ‖z + t‖ ^ 2 := by
      have hre : ‖z + t‖ ^ 2 = ‖z‖ ^ 2 + 2 * t * z.re + t ^ 2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, add_re, ofReal_re, add_im, ofReal_im,
          add_zero]; ring
      have hrhs : (1 / Real.sqrt 2 * (‖z‖ + t)) ^ 2 = 1 / 2 * (‖z‖ + t) ^ 2 := by
        rw [mul_pow, one_div_pow, Real.sq_sqrt (by norm_num)]
      rw [hre, hrhs]
      nlinarith [sq_nonneg (‖z‖ - t), mul_nonneg ht hz.le]
    nlinarith [norm_nonneg (z + t)]
  refine (norm_digamma_sub_log_add_inv_two_mul_le_of_mul_norm_add_le hz hc hden).trans_eq ?_
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  have h4 : 4 * (1 / Real.sqrt 2) ^ 3 = Real.sqrt 2 := by
    calc 4 * (1 / Real.sqrt 2) ^ 3 = 4 * Real.sqrt 2 / (Real.sqrt 2 ^ 2) ^ 2 := by field_simp
      _ = Real.sqrt 2 := by rw [hsq]; ring
  rw [h4]

/-- Right-half-plane digamma bound in terms of the real part:
for `0 < z.re`, `‖digamma z - Complex.log z + (2 * z)⁻¹‖ ≤ (2 * z.re)⁻¹`. -/
theorem norm_digamma_sub_log_add_inv_two_mul_le_inv_two_re {z : ℂ} (hz : 0 < z.re) :
    ‖digamma z - Complex.log z + (2 * z)⁻¹‖ ≤ (2 * z.re)⁻¹ := by
  have hlim := (((tendsto_log_add_sub_sum_inv_add_of_re_pos hz).sub_const
    (Complex.log z)).add_const (2 * z)⁻¹).norm
  have hb : Tendsto (fun N : ℕ ↦ (2 * z.re)⁻¹ + (2 * (z.re + N))⁻¹) atTop
      (𝓝 ((2 * z.re)⁻¹ + 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (by positivity)
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)))
  rw [add_zero] at hb
  refine le_of_tendsto_of_tendsto' hlim hb fun N ↦ ?_
  rw [log_add_sub_sum_add_inv_two_eq_sawtooth hz N]
  have hN := Nat.cast_nonneg (α := ℝ) N
  have hg : ContinuousOn (fun t : ℝ ↦ (1 / 2 : ℝ) * (1 / (z.re + t) ^ 2)) (Icc 0 (N : ℝ)) :=
    continuousOn_const.mul (continuousOn_const.div
      ((continuousOn_const.add continuousOn_id).pow 2)
      fun t ht ↦ pow_ne_zero _ (by linarith [ht.1]))
  have hnorm (t : ℝ) (ht : 0 ≤ t) :
      ‖((Int.fract t - 1 / 2 : ℝ) : ℂ) / (z + t) ^ 2‖ ≤ (1 / 2 : ℝ) * (1 / (z.re + t) ^ 2) := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hnum : |Int.fract t - 1 / 2| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith [Int.fract_nonneg t, Int.fract_lt_one t]
    have hre : z.re + t ≤ ‖z + t‖ := by
      simpa only [add_re, ofReal_re] using Complex.re_le_norm (z + (t : ℂ))
    have hsq : (z.re + t) ^ 2 ≤ ‖z + t‖ ^ 2 := by nlinarith [norm_nonneg (z + t)]
    calc _ ≤ (1 / 2) / ‖z + t‖ ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ ≤ (1 / 2) / (z.re + t) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
      _ = (1 / 2 : ℝ) * (1 / (z.re + t) ^ 2) := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hN
    (Eventually.of_forall fun t ht ↦ hnorm t ht.1.le) (hg.intervalIntegrable_of_Icc hN)
  have hint_bd : ‖∫ t : ℝ in 0..(N : ℝ), ((Int.fract t - 1 / 2 : ℝ) : ℂ) / (z + t) ^ 2‖ ≤
      (2 * z.re)⁻¹ := by
    refine hint.trans ?_
    rw [intervalIntegral.integral_const_mul,
      Real.integral_one_div_add_sq (Set.notMem_uIcc_of_lt hz (by positivity))]
    have hN' : 0 ≤ (z.re + (N : ℝ))⁻¹ := by positivity
    calc (1 / 2 : ℝ) * (z.re⁻¹ - (z.re + (N : ℝ))⁻¹)
        ≤ (1 / 2 : ℝ) * z.re⁻¹ := by gcongr; exact sub_le_self _ hN'
      _ = (2 * z.re)⁻¹ := by ring
  have hreN : z.re + (N : ℝ) ≤ ‖z + (N : ℂ)‖ := by
    simpa only [add_re, ofReal_re, natCast_re] using Complex.re_le_norm (z + (N : ℂ))
  calc _ ≤ ‖(2 * (z + N))⁻¹‖ + (2 * z.re)⁻¹ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_neg]; exact _root_.add_le_add_right hint_bd _
    _ ≤ (2 * (z.re + N))⁻¹ + (2 * z.re)⁻¹ := by
        gcongr; rw [norm_inv, norm_mul, Complex.norm_two]; gcongr
    _ = (2 * z.re)⁻¹ + (2 * (z.re + N))⁻¹ := add_comm _ _

/-- Positive real upper bound for digamma: for `0 < x`,
`(digamma (x : ℂ)).re ≤ Real.log x - (2 * x)⁻¹`. -/
theorem re_digamma_le_log_sub_inv_two_mul_ofReal {x : ℝ} (hx : 0 < x) :
    (digamma (x : ℂ)).re ≤ Real.log x - (2 * x)⁻¹ := by
  have hlim : Tendsto (fun N : ℕ ↦ (Complex.log ((x : ℂ) + N) -
      ∑ k ∈ Finset.Icc 0 N, ((x : ℂ) + k)⁻¹ - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹).re)
      atTop (𝓝 (digamma (x : ℂ) - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹).re) :=
    continuous_re.continuousAt.tendsto.comp
      (((tendsto_log_add_sub_sum_inv_add_of_re_pos (by simpa using hx)).sub_const
        (Complex.log (x : ℂ))).add_const (2 * (x : ℂ))⁻¹)
  have hle : (digamma (x : ℂ) - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹).re ≤ 0 := by
    refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
    rw [log_add_sub_sum_add_inv_two_eq_ibp (by simpa using hx) N, add_re]
    have h1 : (-(2 * ((x : ℂ) + N))⁻¹).re ≤ 0 := by
      have heq : (-(2 * ((x : ℂ) + N))⁻¹) = (((-(2 * (x + N))⁻¹ : ℝ) : ℂ)) := by
        push_cast; ring
      rw [heq, ofReal_re]
      have hden : 0 < x + N := by linarith [Nat.cast_nonneg (α := ℝ) N]
      linarith [inv_pos.mpr (by positivity : 0 < 2 * (x + N))]
    have h2 : (2 * ∫ t : ℝ in 0..(N : ℝ),
        (((Int.fract t ^ 2 - Int.fract t) / 2 : ℝ) : ℂ) / ((x : ℂ) + t) ^ 3).re ≤ 0 := by
      have hid : ∫ t : ℝ in 0..(N : ℝ),
          (((Int.fract t ^ 2 - Int.fract t) / 2 : ℝ) : ℂ) / ((x : ℂ) + t) ^ 3 =
          ((∫ t : ℝ in 0..(N : ℝ),
            ((Int.fract t ^ 2 - Int.fract t) / 2) / (x + t) ^ 3 : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal]
        exact intervalIntegral.integral_congr fun t _ ↦ by push_cast; rfl
      rw [hid, show (2 : ℂ) * _ = (((2 * ∫ t : ℝ in 0..(N : ℝ),
          ((Int.fract t ^ 2 - Int.fract t) / 2) / (x + t) ^ 3 : ℝ) : ℂ)) by push_cast; rfl,
        ofReal_re]
      have hint_neg : 0 ≤ ∫ t : ℝ in 0..(N : ℝ),
          -(((Int.fract t ^ 2 - Int.fract t) / 2) / (x + t) ^ 3) := by
        refine intervalIntegral.integral_nonneg (Nat.cast_nonneg N) fun t ht ↦ ?_
        have hnum : 0 ≤ -(Int.fract t ^ 2 - Int.fract t) := by
          nlinarith [Int.fract_nonneg t, Int.fract_lt_one t]
        have hden : 0 < (x + t) ^ 3 := pow_pos (by linarith [ht.1]) 3
        rw [← neg_div, ← neg_div]
        exact div_nonneg (by linarith) hden.le
      rw [intervalIntegral.integral_neg] at hint_neg
      linarith
    linarith
  have hlog : (Complex.log (x : ℂ)).re = Real.log x := by
    rw [← Complex.ofReal_log hx.le, ofReal_re]
  have hinv : ((2 * (x : ℂ))⁻¹).re = (2 * x)⁻¹ := by
    have heq : (2 * (x : ℂ))⁻¹ = (((2 * x)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [heq, ofReal_re]
  simp only [add_re, sub_re, hlog, hinv] at hle
  linarith

/-- Second-order digamma bound on the positive real axis: for `0 < x`,
`‖digamma (x : ℂ) - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹‖ ≤ 1 / (4 * x ^ 2)`. -/
theorem norm_digamma_sub_log_add_inv_two_mul_le_of_pos {x : ℝ} (hx : 0 < x) :
    ‖digamma (x : ℂ) - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹‖ ≤ 1 / (4 * x ^ 2) := by
  have hxre : 0 < (x : ℂ).re := by simpa using hx
  have hden (t : ℝ) (ht : 0 ≤ t) : 1 * (‖(x : ℂ)‖ + t) ≤ ‖(x : ℂ) + t‖ := by
    rw [one_mul, Complex.norm_real, Real.norm_of_nonneg hx.le, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h := norm_digamma_sub_log_add_inv_two_mul_le_of_mul_norm_add_le hxre one_pos hden
  simpa [Complex.norm_real, Real.norm_of_nonneg hx.le] using h

/-! ### Generalized Stechkin–McCurley digamma bounds and `M` / `C` decomposition -/

private noncomputable def digammaMainFn (y u : ℝ) : ℝ :=
  (1 / 2) * Real.log (u ^ 2 + y ^ 2) - u / (2 * (u ^ 2 + y ^ 2))

private lemma digammaMainFn_mono {y u₁ u₂ : ℝ} (hu₁ : 1 / 2 ≤ u₁) (h₁₂ : u₁ ≤ u₂) :
    digammaMainFn y u₁ ≤ digammaMainFn y u₂ := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici (1 / 2 : ℝ)) ?_ ?_ ?_ hu₁ (hu₁.trans h₁₂) h₁₂
  · refine ContinuousOn.sub (ContinuousOn.mul continuousOn_const
      (ContinuousOn.log (by fun_prop) fun x hx ↦ by
        have hx' : 1 / 2 ≤ x := hx; nlinarith [sq_nonneg y])) ?_
    exact ContinuousOn.div continuousOn_id (by fun_prop) fun x hx ↦ by
      have hx' : 1 / 2 ≤ x := hx; nlinarith [sq_nonneg y]
  · intro x hx
    rw [interior_Ici] at hx
    have hx_gt : 1 / 2 < x := hx
    have hden : 0 < x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
    have hrat := (hasDerivAt_id x).div (h1.const_mul 2) (by positivity)
    exact ((h1.log hden.ne').const_mul (1 / 2 : ℝ) |>.sub
      hrat).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx_gt : 1 / 2 < x := hx
    have hden : 0 < x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
    have hder := ((h1.log hden.ne').const_mul (1 / 2 : ℝ)).sub
      ((hasDerivAt_id x).div (h1.const_mul 2) (by positivity))
    have hfn : digammaMainFn y =
        (fun t : ℝ ↦ 1 / 2 * Real.log (t ^ 2 + y ^ 2)) - id / fun t : ℝ ↦ 2 * (t ^ 2 + y ^ 2) :=
      funext fun _ ↦ rfl
    rw [hfn, hder.deriv]
    have heq : (1 / 2 : ℝ) * (2 * x / (x ^ 2 + y ^ 2)) -
        (1 * (2 * (x ^ 2 + y ^ 2)) - id x * (2 * (2 * x))) / (2 * (x ^ 2 + y ^ 2)) ^ 2 =
        (2 * x ^ 3 + x ^ 2 + (2 * x - 1) * y ^ 2) / (2 * (x ^ 2 + y ^ 2) ^ 2) := by
      simp only [id]; field_simp; ring
    rw [heq]
    have h2x1 : 0 < 2 * x - 1 := by linarith
    positivity

private lemma digamma_sub_log_add_inv_re_eq {u y : ℝ} (hu : 0 < u) :
    let z : ℂ := (u : ℂ) + (y : ℂ) * I
    (digamma z - Complex.log z + (2 * z)⁻¹).re = (digamma z).re - digammaMainFn y u := by
  intro z
  have hzre : z.re = u := by simp [z]
  have hzim : z.im = y := by simp [z]
  have hlog : (Complex.log z).re = (1 / 2) * Real.log (u ^ 2 + y ^ 2) := by
    rw [Complex.log_re]
    have hnorm_z : ‖z‖ = Real.sqrt (u ^ 2 + y ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply, hzre, hzim]
      ring_nf
    rw [hnorm_z, Real.log_sqrt (by positivity)]; ring
  have hinv : ((2 * z)⁻¹).re = u / (2 * (u ^ 2 + y ^ 2)) := by
    rw [re_inv_eq]
    have hre2 : (2 * z).re = 2 * u := by simp [z]
    have him2 : (2 * z).im = 2 * y := by simp [z]
    rw [hre2, him2]; field_simp
  rw [add_re, sub_re, hlog, hinv]
  dsimp [digammaMainFn]
  ring

private lemma re_digamma_bounds_of_re_pos {u y : ℝ} (hu : 0 < u) :
    digammaMainFn y u - (2 * u)⁻¹ ≤ (digamma ((u : ℂ) + (y : ℂ) * I)).re ∧
      (digamma ((u : ℂ) + (y : ℂ) * I)).re ≤ digammaMainFn y u + (2 * u)⁻¹ := by
  set z : ℂ := (u : ℂ) + (y : ℂ) * I
  have hzre : z.re = u := by simp [z]
  have hnorm :=
    norm_digamma_sub_log_add_inv_two_mul_le_inv_two_re (z := z) (by simpa [hzre] using hu)
  have habs := abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)
  rw [hzre, digamma_sub_log_add_inv_re_eq hu] at habs
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

private lemma re_digamma_bounds_sharp_of_re_pos {u y : ℝ} (hu : 0 < u) :
    digammaMainFn y u - 1 / (Real.sqrt 2 * ‖(u : ℂ) + (y : ℂ) * I‖ ^ 2) ≤
      (digamma ((u : ℂ) + (y : ℂ) * I)).re ∧
      (digamma ((u : ℂ) + (y : ℂ) * I)).re ≤
        digammaMainFn y u + 1 / (Real.sqrt 2 * ‖(u : ℂ) + (y : ℂ) * I‖ ^ 2) := by
  set z : ℂ := (u : ℂ) + (y : ℂ) * I
  have hzre : z.re = u := by simp [z]
  have hnorm :=
    norm_digamma_sub_log_add_inv_two_mul_le_of_re_pos (z := z) (by simpa [hzre] using hu)
  have habs := abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)
  rw [digamma_sub_log_add_inv_re_eq hu] at habs
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-- Generalized Stechkin–McCurley digamma difference inequality for all `m : ℕ`, `t : ℝ`,
`0 ≤ a`, and `1 < σ < Real.goldenRatio`. -/
theorem re_digamma_stechkin_diff_le {σ a t : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < Real.goldenRatio)
    (ha : 0 ≤ a) (m : ℕ) :
    (digamma ((σ : ℂ) + (m : ℂ) * (t : ℂ) * I + (a : ℂ))).re -
      (1 / Real.sqrt 5) *
        (digamma ((Real.stechkinSigma₁ σ : ℂ) + (m : ℂ) * (t : ℂ) * I + (a : ℂ))).re ≤
      if m = 0 then
        Real.stechkinKappa * Real.log (Real.goldenRatio + a) +
          1 / (Real.sqrt 5 * (Real.goldenRatio + a))
      else if |t| < 1 then
        (Real.stechkinKappa / 2) * Real.log ((Real.goldenRatio + a) ^ 2 + (m : ℝ) ^ 2) -
          Real.stechkinKappa *
            ((2 * Real.goldenRatio + 2 * a) /
              ((2 * Real.goldenRatio + 2 * a) ^ 2 + 4 * (m : ℝ) ^ 2)) +
          1 / (2 * (1 + a)) + 1 / (2 * Real.sqrt 5 * (Real.goldenRatio + a))
      else
        Real.stechkinKappa * Real.log ((m : ℝ) * |t|) +
          (Real.stechkinKappa / 2) *
            Real.log (1 + ((Real.goldenRatio + a) / ((m : ℝ) * t)) ^ 2) +
          1 / (2 * (1 + a)) + 1 / (2 * Real.sqrt 5 * (Real.goldenRatio + a)) := by
  set σ₁ := Real.stechkinSigma₁ σ
  have hφ₁ : Real.goldenRatio < σ₁ := Real.goldenRatio_lt_stechkinSigma₁ hσ₁
  have h1_pos : 0 < σ + a := by linarith
  have h2_pos : 0 < σ₁ + a := by linarith [Real.goldenRatio_pos]
  have hs_rew : (σ : ℂ) + (m : ℂ) * (t : ℂ) * I + (a : ℂ) =
      ((σ + a : ℝ) : ℂ) + (((m : ℝ) * t : ℝ) : ℂ) * I := by push_cast; ring
  have hs1_rew : (σ₁ : ℂ) + (m : ℂ) * (t : ℂ) * I + (a : ℂ) =
      ((σ₁ + a : ℝ) : ℂ) + (((m : ℝ) * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [hs_rew, hs1_rew]
  have hup := (re_digamma_bounds_of_re_pos (u := σ + a) (y := (m : ℝ) * t) h1_pos).2
  have hlo := (re_digamma_bounds_of_re_pos (u := σ₁ + a) (y := (m : ℝ) * t) h2_pos).1
  have hm1 := digammaMainFn_mono (y := (m : ℝ) * t) (u₁ := σ + a) (u₂ := Real.goldenRatio + a)
    (by linarith) (by linarith)
  have hm2 := digammaMainFn_mono (y := (m : ℝ) * t) (u₁ := Real.goldenRatio + a) (u₂ := σ₁ + a)
    (by linarith) (by linarith)
  have hsqrt_pos : 0 ≤ 1 / Real.sqrt 5 := by positivity
  have hdiff_main : digammaMainFn ((m : ℝ) * t) (σ + a) -
      (1 / Real.sqrt 5) * digammaMainFn ((m : ℝ) * t) (σ₁ + a) ≤
      Real.stechkinKappa * digammaMainFn ((m : ℝ) * t) (Real.goldenRatio + a) := by
    rw [Real.stechkinKappa_def]; nlinarith
  have herr1 : (2 * (σ + a))⁻¹ ≤ 1 / (2 * (1 + a)) := by
    rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
  have herr2 : (1 / Real.sqrt 5) * (2 * (σ₁ + a))⁻¹ ≤
      1 / (2 * Real.sqrt 5 * (Real.goldenRatio + a)) := by
    rw [inv_eq_one_div, one_div_mul_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by nlinarith [Real.sqrt_nonneg 5, Real.goldenRatio_pos])
  have hcomb : (digamma (((σ + a : ℝ) : ℂ) + (((m : ℝ) * t : ℝ) : ℂ) * I)).re -
      (1 / Real.sqrt 5) *
        (digamma (((σ₁ + a : ℝ) : ℂ) + (((m : ℝ) * t : ℝ) : ℂ) * I)).re ≤
      Real.stechkinKappa * digammaMainFn ((m : ℝ) * t) (Real.goldenRatio + a) +
        (2 * (σ + a))⁻¹ + (1 / Real.sqrt 5) * (2 * (σ₁ + a))⁻¹ := by nlinarith
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Nat.cast_zero, zero_mul, ↓reduceIte] at hlo hcomb ⊢
    have h0_up : (digamma (((σ + a : ℝ) : ℂ) + (0 : ℂ) * I)).re ≤
        Real.log (Real.goldenRatio + a) := by
      have heq : (((σ + a : ℝ) : ℂ) + (0 : ℂ) * I) = ((σ + a : ℝ) : ℂ) := by simp
      rw [heq]
      have hre := re_digamma_le_log_sub_inv_two_mul_ofReal h1_pos
      have hinv_pos : 0 < (2 * (σ + a))⁻¹ := by positivity
      linarith [Real.log_le_log h1_pos (by linarith : σ + a ≤ Real.goldenRatio + a)]
    have h0_lo : Real.log (Real.goldenRatio + a) - 1 / (Real.goldenRatio + a) ≤
        (digamma (((σ₁ + a : ℝ) : ℂ) + (0 : ℂ) * I)).re := by
      have hmain_0 : digammaMainFn 0 (σ₁ + a) = Real.log (σ₁ + a) - (2 * (σ₁ + a))⁻¹ := by
        dsimp [digammaMainFn]; rw [zero_pow two_ne_zero, add_zero, Real.log_pow]
        have hpos : σ₁ + a ≠ 0 := h2_pos.ne'; field_simp; ring
      rw [hmain_0] at hlo
      have hlog_ge := Real.log_le_log (by linarith [Real.goldenRatio_pos])
        (by linarith : Real.goldenRatio + a ≤ σ₁ + a)
      have hinv_le := inv_anti₀ (by linarith [Real.goldenRatio_pos])
        (by linarith : Real.goldenRatio + a ≤ σ₁ + a)
      rw [inv_eq_one_div (Real.goldenRatio + a)] at hinv_le
      have hsub : (2 * (σ₁ + a))⁻¹ + (2 * (σ₁ + a))⁻¹ = (σ₁ + a)⁻¹ := by
        have hne : σ₁ + a ≠ 0 := h2_pos.ne'; field_simp; ring
      simp only [ofReal_zero] at hlo
      linarith
    rw [Real.stechkinKappa_def]
    calc (digamma (((σ + a : ℝ) : ℂ) + (0 : ℂ) * I)).re -
          (1 / Real.sqrt 5) * (digamma (((σ₁ + a : ℝ) : ℂ) + (0 : ℂ) * I)).re
        ≤ Real.log (Real.goldenRatio + a) -
            (1 / Real.sqrt 5) *
              (Real.log (Real.goldenRatio + a) - 1 / (Real.goldenRatio + a)) := by nlinarith
      _ = (1 - 1 / Real.sqrt 5) * Real.log (Real.goldenRatio + a) +
            1 / (Real.sqrt 5 * (Real.goldenRatio + a)) := by
          have hgr0 : Real.goldenRatio + a ≠ 0 := by linarith [Real.goldenRatio_pos]
          have hs5 : Real.sqrt 5 ≠ 0 := by positivity
          field_simp; ring
  · simp only [hm0, ↓reduceIte]
    have hcomb_bd : (digamma (((σ + a : ℝ) : ℂ) + (((m : ℝ) * t : ℝ) : ℂ) * I)).re -
        (1 / Real.sqrt 5) *
          (digamma (((σ₁ + a : ℝ) : ℂ) + (((m : ℝ) * t : ℝ) : ℂ) * I)).re ≤
        Real.stechkinKappa * digammaMainFn ((m : ℝ) * t) (Real.goldenRatio + a) +
          1 / (2 * (1 + a)) + 1 / (2 * Real.sqrt 5 * (Real.goldenRatio + a)) := by linarith
    set v := Real.goldenRatio + a
    have hv : 0 < v := by dsimp [v]; linarith [Real.goldenRatio_pos]
    have hk_pos : 0 ≤ Real.stechkinKappa := Real.stechkinKappa_pos.le
    by_cases ht : |t| < 1
    · simp only [ht, ↓reduceIte]
      have hmt_sq : ((m : ℝ) * t) ^ 2 ≤ (m : ℝ) ^ 2 := by
        have ht_sq : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
        rw [mul_pow]; nlinarith [sq_nonneg (m : ℝ)]
      have hlog_mono := Real.log_le_log (by positivity : 0 < v ^ 2 + ((m : ℝ) * t) ^ 2)
        (by linarith : v ^ 2 + ((m : ℝ) * t) ^ 2 ≤ v ^ 2 + (m : ℝ) ^ 2)
      have hrat_mono : -(v / (2 * (v ^ 2 + ((m : ℝ) * t) ^ 2))) ≤
          -(v / (2 * (v ^ 2 + (m : ℝ) ^ 2))) :=
        neg_le_neg (div_le_div_of_nonneg_left hv.le (by positivity) (by linarith))
      have hmain_mono : digammaMainFn ((m : ℝ) * t) v ≤ digammaMainFn (m : ℝ) v := by
        dsimp [digammaMainFn]; linarith
      have heq_rat : Real.stechkinKappa * digammaMainFn (m : ℝ) v =
          (Real.stechkinKappa / 2) * Real.log (v ^ 2 + (m : ℝ) ^ 2) -
            Real.stechkinKappa *
              ((2 * Real.goldenRatio + 2 * a) /
                ((2 * Real.goldenRatio + 2 * a) ^ 2 + 4 * (m : ℝ) ^ 2)) := by
        dsimp [digammaMainFn, v]
        have hne : (Real.goldenRatio + a) ^ 2 + (m : ℝ) ^ 2 ≠ 0 := by positivity
        field_simp; ring
      dsimp only [v] at heq_rat hmain_mono
      nlinarith only [hcomb_bd, hmain_mono, heq_rat, hk_pos]
    · simp only [ht, ↓reduceIte]
      have ht1 : 1 ≤ |t| := not_lt.mp ht
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hmt_pos : 0 < (m : ℝ) * |t| := by positivity
      have hdrop : digammaMainFn ((m : ℝ) * t) v ≤
          (1 / 2) * Real.log (v ^ 2 + ((m : ℝ) * t) ^ 2) := by
        dsimp [digammaMainFn]
        have hpos_rat : 0 ≤ v / (2 * (v ^ 2 + ((m : ℝ) * t) ^ 2)) := by positivity
        linarith
      have hlog_eq : (1 / 2 : ℝ) * Real.log (v ^ 2 + ((m : ℝ) * t) ^ 2) =
          Real.log ((m : ℝ) * |t|) + (1 / 2) * Real.log (1 + (v / ((m : ℝ) * t)) ^ 2) := by
        have ht_ne : t ≠ 0 := by
          intro ht0; rw [ht0, abs_zero] at ht1; linarith
        have harg : v ^ 2 + ((m : ℝ) * t) ^ 2 =
            ((m : ℝ) * |t|) ^ 2 * (1 + (v / ((m : ℝ) * t)) ^ 2) := by
          rw [mul_pow, mul_pow, sq_abs]; field_simp; ring
        rw [harg, Real.log_mul (pow_ne_zero 2 hmt_pos.ne') (by positivity), Real.log_pow]
        push_cast; ring
      nlinarith only [hcomb_bd, hdrop, hlog_eq, hk_pos]

end Complex

namespace Real

/-- Main logarithmic growth term `M(k, a, m, t)` in the generalized Stechkin–McCurley
digamma bound. -/
noncomputable def stechkinGammaMain (k a : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  if m = 0 then
    if a = 0 then 0 else stechkinKappa * Real.log k
  else if |t| < 1 then
    if a = 0 then 0 else stechkinKappa * Real.log k
  else
    if a = 0 then stechkinKappa * Real.log |t|
    else stechkinKappa * Real.log |t| + stechkinKappa * Real.log k

/-- Defining formula for `Real.stechkinGammaMain`. -/
lemma stechkinGammaMain_def (k a : ℝ) (m : ℕ) (t : ℝ) :
    stechkinGammaMain k a m t =
      if m = 0 then
        if a = 0 then 0 else stechkinKappa * Real.log k
      else if |t| < 1 then
        if a = 0 then 0 else stechkinKappa * Real.log k
      else
        if a = 0 then stechkinKappa * Real.log |t|
        else stechkinKappa * Real.log |t| + stechkinKappa * Real.log k := rfl

@[simp]
lemma stechkinGammaMain_zero_zero (k t : ℝ) : stechkinGammaMain k 0 0 t = 0 := by
  simp [stechkinGammaMain_def]

@[simp]
lemma stechkinGammaMain_zero_of_ne_zero {k a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    stechkinGammaMain k a 0 t = stechkinKappa * Real.log k := by
  simp [stechkinGammaMain_def, ha]

/-- Additive decomposition of `Real.stechkinGammaMain` into `|t|` and `k` parts. -/
lemma stechkinGammaMain_eq_add (k a : ℝ) (m : ℕ) (t : ℝ) :
    stechkinGammaMain k a m t =
      (if m ≠ 0 ∧ 1 ≤ |t| then stechkinKappa * Real.log |t| else 0) +
        (if a ≠ 0 then stechkinKappa * Real.log k else 0) := by
  rw [stechkinGammaMain_def]
  by_cases hm : m = 0 <;> by_cases ht : |t| < 1 <;> by_cases ha : a = 0 <;>
    simp [hm, ht, ha, not_lt.mp]

/-- Constant/error term `C(k, a, m, t)` in the generalized Stechkin–McCurley digamma bound. -/
noncomputable def stechkinGammaConst (k a : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  if m = 0 then
    if a = 0 then
      1 / (Real.sqrt 5 * goldenRatio) + stechkinKappa * Real.log goldenRatio
    else
      1 / (Real.sqrt 5 * (goldenRatio + a)) + stechkinKappa * Real.log ((goldenRatio + a) / k)
  else if |t| < 1 then
    if a = 0 then
      -stechkinKappa * (goldenRatio / (2 * goldenRatio ^ 2 + 2 * (m : ℝ) ^ 2)) +
        1 / 2 + 1 / (2 * Real.sqrt 5 * goldenRatio) +
        (stechkinKappa / 2) * Real.log (goldenRatio ^ 2 + (m : ℝ) ^ 2)
    else
      -stechkinKappa * ((2 * goldenRatio + 2 * a) /
          ((2 * goldenRatio + 2 * a) ^ 2 + 4 * (m : ℝ) ^ 2)) +
        1 / (2 * (1 + a)) + 1 / (2 * Real.sqrt 5 * (goldenRatio + a)) +
        (stechkinKappa / 2) * Real.log (((goldenRatio + a) ^ 2 + (m : ℝ) ^ 2) / k ^ 2)
  else
    if a = 0 then
      1 / 2 + 1 / (2 * Real.sqrt 5 * goldenRatio) + stechkinKappa * Real.log m +
        (stechkinKappa / 2) * Real.log (1 + (goldenRatio / ((m : ℝ) * t)) ^ 2)
    else
      1 / (2 * (1 + a)) + 1 / (2 * Real.sqrt 5 * (goldenRatio + a)) +
        stechkinKappa * Real.log m +
        (stechkinKappa / 2) * Real.log (1 / k ^ 2 + ((goldenRatio + a) / (k * (m : ℝ) * t)) ^ 2)

/-- Defining formula for `Real.stechkinGammaConst`. -/
lemma stechkinGammaConst_def (k a : ℝ) (m : ℕ) (t : ℝ) :
    stechkinGammaConst k a m t =
      if m = 0 then
        if a = 0 then
          1 / (Real.sqrt 5 * goldenRatio) + stechkinKappa * Real.log goldenRatio
        else
          1 / (Real.sqrt 5 * (goldenRatio + a)) + stechkinKappa * Real.log ((goldenRatio + a) / k)
      else if |t| < 1 then
        if a = 0 then
          -stechkinKappa * (goldenRatio / (2 * goldenRatio ^ 2 + 2 * (m : ℝ) ^ 2)) +
            1 / 2 + 1 / (2 * Real.sqrt 5 * goldenRatio) +
            (stechkinKappa / 2) * Real.log (goldenRatio ^ 2 + (m : ℝ) ^ 2)
        else
          -stechkinKappa * ((2 * goldenRatio + 2 * a) /
              ((2 * goldenRatio + 2 * a) ^ 2 + 4 * (m : ℝ) ^ 2)) +
            1 / (2 * (1 + a)) + 1 / (2 * Real.sqrt 5 * (goldenRatio + a)) +
            (stechkinKappa / 2) * Real.log (((goldenRatio + a) ^ 2 + (m : ℝ) ^ 2) / k ^ 2)
      else
        if a = 0 then
          1 / 2 + 1 / (2 * Real.sqrt 5 * goldenRatio) + stechkinKappa * Real.log m +
            (stechkinKappa / 2) * Real.log (1 + (goldenRatio / ((m : ℝ) * t)) ^ 2)
        else
          1 / (2 * (1 + a)) + 1 / (2 * Real.sqrt 5 * (goldenRatio + a)) +
            stechkinKappa * Real.log m +
            (stechkinKappa / 2) *
              Real.log (1 / k ^ 2 + ((goldenRatio + a) / (k * (m : ℝ) * t)) ^ 2) := rfl

@[simp]
lemma stechkinGammaConst_zero_zero (k t : ℝ) :
    stechkinGammaConst k 0 0 t =
      1 / (Real.sqrt 5 * goldenRatio) + stechkinKappa * Real.log goldenRatio := by
  simp [stechkinGammaConst_def]

end Real

namespace Complex

/-- Corollary splitting the generalized Stechkin–McCurley digamma bound into main term
`Real.stechkinGammaMain` and error term `Real.stechkinGammaConst`, valid for `0 < k`, `0 ≤ a`,
`1 < σ < Real.goldenRatio`, `m : ℕ`, and `t : ℝ`. -/
theorem re_digamma_stechkin_diff_le_main_add_const {σ k a t : ℝ} (hσ₁ : 1 < σ)
    (hσ₂ : σ < Real.goldenRatio) (hk : 0 < k) (ha : 0 ≤ a) (m : ℕ) :
    (digamma ((σ : ℂ) + (m : ℂ) * (t : ℂ) * I + (a : ℂ))).re -
      (1 / Real.sqrt 5) *
        (digamma ((Real.stechkinSigma₁ σ : ℂ) + (m : ℂ) * (t : ℂ) * I + (a : ℂ))).re ≤
      Real.stechkinGammaMain k a m t + Real.stechkinGammaConst k a m t := by
  have hbase := re_digamma_stechkin_diff_le hσ₁ hσ₂ ha m (t := t)
  refine hbase.trans_eq ?_
  rw [Real.stechkinGammaMain_def, Real.stechkinGammaConst_def]
  have hv : 0 < Real.goldenRatio + a := by linarith [Real.goldenRatio_pos]
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte]
    by_cases ha0 : a = 0
    · subst ha0; simp only [add_zero, ↓reduceIte]; ring
    · simp only [ha0, ↓reduceIte]
      have hlog : Real.log k + Real.log ((Real.goldenRatio + a) / k) =
          Real.log (Real.goldenRatio + a) := by
        rw [← Real.log_mul hk.ne' (div_pos hv hk).ne', mul_div_cancel₀ _ hk.ne']
      calc Real.stechkinKappa * Real.log (Real.goldenRatio + a) +
            1 / (Real.sqrt 5 * (Real.goldenRatio + a))
          = Real.stechkinKappa * (Real.log k + Real.log ((Real.goldenRatio + a) / k)) +
              1 / (Real.sqrt 5 * (Real.goldenRatio + a)) := by rw [hlog]
        _ = _ := by ring
  · simp only [hm, ↓reduceIte]
    by_cases ht : |t| < 1
    · simp only [ht, ↓reduceIte]
      by_cases ha0 : a = 0
      · subst ha0
        simp only [add_zero, mul_zero, ↓reduceIte]
        have hrat : (2 * Real.goldenRatio) / ((2 * Real.goldenRatio) ^ 2 + 4 * (m : ℝ) ^ 2) =
            Real.goldenRatio / (2 * Real.goldenRatio ^ 2 + 2 * (m : ℝ) ^ 2) := by
          have hden : 2 * Real.goldenRatio ^ 2 + 2 * (m : ℝ) ^ 2 ≠ 0 := by positivity
          field_simp; ring
        rw [hrat]; ring
      · simp only [ha0, ↓reduceIte]
        have hnum : 0 < (Real.goldenRatio + a) ^ 2 + (m : ℝ) ^ 2 := by positivity
        have hlog : Real.log (((Real.goldenRatio + a) ^ 2 + (m : ℝ) ^ 2) / k ^ 2) =
            Real.log ((Real.goldenRatio + a) ^ 2 + (m : ℝ) ^ 2) - 2 * Real.log k := by
          rw [Real.log_div hnum.ne' (pow_ne_zero 2 hk.ne'), Real.log_pow]
          push_cast; ring
        rw [hlog]; ring
    · simp only [ht, ↓reduceIte]
      have ht1 : 1 ≤ |t| := not_lt.mp ht
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have ht_pos : 0 < |t| := by linarith
      have hlog_mt : Real.log ((m : ℝ) * |t|) = Real.log m + Real.log |t| :=
        Real.log_mul hm_pos.ne' ht_pos.ne'
      by_cases ha0 : a = 0
      · subst ha0; simp only [add_zero, ↓reduceIte]; rw [hlog_mt]; ring
      · simp only [ha0, ↓reduceIte, hlog_mt]
        have hpos1 : 0 < 1 + ((Real.goldenRatio + a) / ((m : ℝ) * t)) ^ 2 := by positivity
        have harg : 1 / k ^ 2 + ((Real.goldenRatio + a) / (k * (m : ℝ) * t)) ^ 2 =
            (k ^ 2)⁻¹ * (1 + ((Real.goldenRatio + a) / ((m : ℝ) * t)) ^ 2) := by
          have hk0 : k ≠ 0 := hk.ne'
          field_simp
        have hlog_k : Real.log (1 / k ^ 2 + ((Real.goldenRatio + a) / (k * (m : ℝ) * t)) ^ 2) =
            -2 * Real.log k + Real.log (1 + ((Real.goldenRatio + a) / ((m : ℝ) * t)) ^ 2) := by
          rw [harg, Real.log_mul (inv_ne_zero (pow_ne_zero 2 hk.ne')) hpos1.ne', Real.log_inv,
            Real.log_pow]
          push_cast; ring
        rw [hlog_k]; ring

/-- General sharpened two-point Stechkin–McCurley digamma bound using the `1 / (√2 * ‖z‖ ^ 2)`
remainder estimate for arbitrary real parts `1 / 2 ≤ u₁ ≤ u ≤ u₂` and imaginary part `y`. -/
theorem re_digamma_sub_inv_sqrt_five_le_of_re_le {u₁ u u₂ y : ℝ}
    (hu₁ : 1 / 2 ≤ u₁) (h₁ : u₁ ≤ u) (h₂ : u ≤ u₂) :
    (digamma ((u₁ : ℂ) + (y : ℂ) * I)).re -
      (1 / Real.sqrt 5) * (digamma ((u₂ : ℂ) + (y : ℂ) * I)).re ≤
      Real.stechkinKappa *
        ((1 / 2) * Real.log (u ^ 2 + y ^ 2) - u / (2 * (u ^ 2 + y ^ 2))) +
        1 / (Real.sqrt 2 * ‖(u₁ : ℂ) + (y : ℂ) * I‖ ^ 2) +
        1 / (Real.sqrt 5 * Real.sqrt 2 * ‖(u₂ : ℂ) + (y : ℂ) * I‖ ^ 2) := by
  have hup := (re_digamma_bounds_sharp_of_re_pos (u := u₁) (y := y) (by linarith)).2
  have hlo := (re_digamma_bounds_sharp_of_re_pos (u := u₂) (y := y) (by linarith)).1
  have hm1 := digammaMainFn_mono (y := y) hu₁ h₁
  have hm2 := digammaMainFn_mono (y := y) (hu₁.trans h₁) h₂
  have hsqrt_pos : 0 ≤ 1 / Real.sqrt 5 := by positivity
  have hdiff_main : digammaMainFn y u₁ - (1 / Real.sqrt 5) * digammaMainFn y u₂ ≤
      Real.stechkinKappa * digammaMainFn y u := by
    rw [Real.stechkinKappa_def]; nlinarith
  have herr_eq : (1 / Real.sqrt 5) * (1 / (Real.sqrt 2 * ‖(u₂ : ℂ) + (y : ℂ) * I‖ ^ 2)) =
      1 / (Real.sqrt 5 * Real.sqrt 2 * ‖(u₂ : ℂ) + (y : ℂ) * I‖ ^ 2) := by ring
  have hres : (digamma ((u₁ : ℂ) + (y : ℂ) * I)).re -
      (1 / Real.sqrt 5) * (digamma ((u₂ : ℂ) + (y : ℂ) * I)).re ≤
      Real.stechkinKappa * digammaMainFn y u +
        1 / (Real.sqrt 2 * ‖(u₁ : ℂ) + (y : ℂ) * I‖ ^ 2) +
        1 / (Real.sqrt 5 * Real.sqrt 2 * ‖(u₂ : ℂ) + (y : ℂ) * I‖ ^ 2) := by
    nlinarith
  simpa only [digammaMainFn] using hres

/-- Sharpened Stechkin–McCurley digamma bound retaining the `1 / (√2 * ‖z‖ ^ 2)`
second-order remainder terms for `m : ℕ`, `t : ℝ`, `0 ≤ a`, `1 < σ < Real.goldenRatio`. -/
theorem re_digamma_stechkin_diff_le_sharp {σ a t : ℝ} (hσ₁ : 1 < σ)
    (hσ₂ : σ < Real.goldenRatio) (ha : 0 ≤ a) (m : ℕ) :
    (digamma ((σ : ℂ) + (m : ℂ) * (t : ℂ) * I + (a : ℂ))).re -
      (1 / Real.sqrt 5) *
        (digamma ((Real.stechkinSigma₁ σ : ℂ) + (m : ℂ) * (t : ℂ) * I + (a : ℂ))).re ≤
      Real.stechkinKappa *
        ((1 / 2) * Real.log ((Real.goldenRatio + a) ^ 2 + ((m : ℝ) * t) ^ 2) -
          (Real.goldenRatio + a) /
            (2 * ((Real.goldenRatio + a) ^ 2 + ((m : ℝ) * t) ^ 2))) +
        1 / (Real.sqrt 2 * ‖(σ : ℂ) + (m : ℂ) * (t : ℂ) * I + (a : ℂ)‖ ^ 2) +
        1 / (Real.sqrt 5 * Real.sqrt 2 *
          ‖(Real.stechkinSigma₁ σ : ℂ) + (m : ℂ) * (t : ℂ) * I + (a : ℂ)‖ ^ 2) := by
  have hs_rew : (σ : ℂ) + (m : ℂ) * (t : ℂ) * I + (a : ℂ) =
      ((σ + a : ℝ) : ℂ) + (((m : ℝ) * t : ℝ) : ℂ) * I := by push_cast; ring
  have hs1_rew : (Real.stechkinSigma₁ σ : ℂ) + (m : ℂ) * (t : ℂ) * I + (a : ℂ) =
      ((Real.stechkinSigma₁ σ + a : ℝ) : ℂ) + (((m : ℝ) * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [hs_rew, hs1_rew]
  exact re_digamma_sub_inv_sqrt_five_le_of_re_le (by linarith) (by linarith)
    (by linarith [Real.goldenRatio_lt_stechkinSigma₁ hσ₁])

/-- Uniform-in-`σ` sharpened Stechkin–McCurley digamma bound replacing `‖s + a‖ ^ 2` and
`‖s₁ + a‖ ^ 2` by `(1 + a) ^ 2 + (m * t) ^ 2` and `(Real.goldenRatio + a) ^ 2 + (m * t) ^ 2`. -/
theorem re_digamma_stechkin_diff_le_sharp_uniform {σ a t : ℝ} (hσ₁ : 1 < σ)
    (hσ₂ : σ < Real.goldenRatio) (ha : 0 ≤ a) (m : ℕ) :
    (digamma ((σ : ℂ) + (m : ℂ) * (t : ℂ) * I + (a : ℂ))).re -
      (1 / Real.sqrt 5) *
        (digamma ((Real.stechkinSigma₁ σ : ℂ) + (m : ℂ) * (t : ℂ) * I + (a : ℂ))).re ≤
      Real.stechkinKappa *
        ((1 / 2) * Real.log ((Real.goldenRatio + a) ^ 2 + ((m : ℝ) * t) ^ 2) -
          (Real.goldenRatio + a) /
            (2 * ((Real.goldenRatio + a) ^ 2 + ((m : ℝ) * t) ^ 2))) +
        1 / (Real.sqrt 2 * ((1 + a) ^ 2 + ((m : ℝ) * t) ^ 2)) +
        1 / (Real.sqrt 5 * Real.sqrt 2 *
          ((Real.goldenRatio + a) ^ 2 + ((m : ℝ) * t) ^ 2)) := by
  have hsharp := re_digamma_stechkin_diff_le_sharp hσ₁ hσ₂ ha m (t := t)
  have hnorm1 : (1 + a) ^ 2 + ((m : ℝ) * t) ^ 2 ≤
      ‖(σ : ℂ) + (m : ℂ) * (t : ℂ) * I + (a : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((σ : ℂ) + (m : ℂ) * (t : ℂ) * I + (a : ℂ)).re = σ + a := by simp
    have him : ((σ : ℂ) + (m : ℂ) * (t : ℂ) * I + (a : ℂ)).im = (m : ℝ) * t := by simp
    rw [hre, him]; nlinarith
  have hnorm2 : (Real.goldenRatio + a) ^ 2 + ((m : ℝ) * t) ^ 2 ≤
      ‖(Real.stechkinSigma₁ σ : ℂ) + (m : ℂ) * (t : ℂ) * I + (a : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((Real.stechkinSigma₁ σ : ℂ) + (m : ℂ) * (t : ℂ) * I + (a : ℂ)).re =
        Real.stechkinSigma₁ σ + a := by simp
    have him : ((Real.stechkinSigma₁ σ : ℂ) + (m : ℂ) * (t : ℂ) * I + (a : ℂ)).im =
        (m : ℝ) * t := by simp
    rw [hre, him]; nlinarith [Real.goldenRatio_lt_stechkinSigma₁ hσ₁, Real.goldenRatio_pos]
  have h1 : 1 / (Real.sqrt 2 * ‖(σ : ℂ) + (m : ℂ) * (t : ℂ) * I + (a : ℂ)‖ ^ 2) ≤
      1 / (Real.sqrt 2 * ((1 + a) ^ 2 + ((m : ℝ) * t) ^ 2)) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left hnorm1 (Real.sqrt_nonneg 2))
  have h2 : 1 / (Real.sqrt 5 * Real.sqrt 2 *
      ‖(Real.stechkinSigma₁ σ : ℂ) + (m : ℂ) * (t : ℂ) * I + (a : ℂ)‖ ^ 2) ≤
      1 / (Real.sqrt 5 * Real.sqrt 2 * ((Real.goldenRatio + a) ^ 2 + ((m : ℝ) * t) ^ 2)) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left hnorm2 (by positivity))
  linarith

end Complex
