module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.TrigTheta

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Algebra.Ring.Periodic

/-!
# Logarithmic-Derivative Identities for the Trigonometric Odd Jacobi Theta Function

This module develops the Fourier expansion of the shifted logarithmic derivative of
`jacobiTheta₁` on the open strip $|\mathrm{Im}\,z| < \pi\,\mathrm{Im}\,\tau / 2$ and the
Jacobi--Weierstrass $4$-term logarithmic-derivative addition formula.

## Main declarations

- `summable_norm_logDeriv_jacobiTheta₁_fourier`,
  `logDeriv_jacobiTheta₁_add_pi_mul_tau_div_two`: shifted logarithmic-derivative Fourier expansion
  on $|\mathrm{Im}\,z| < \pi\,\mathrm{Im}\,\tau / 2$.
- `logDeriv_jacobiTheta₁_four_term`: Jacobi--Weierstrass $4$-term logarithmic-derivative addition
  identity.

## References

* Shruthi C. Bhat, B. R. Srivatsa Kumar, *On Ramanujan's Continued Fractions of Orders Five,
  Ten, and Twenty and Associated Lambert Series Identities*, arXiv:2601.10752 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Topology
open scoped Real UpperHalfPlane

/-! ### Logarithmic Derivative Fourier Expansion -/

private lemma norm_exp_two_pi_I_mul_lt_one {τ : ℂ} (hτ : 0 < τ.im) :
    ‖cexp (2 * π * I * τ)‖ < 1 :=
  UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩

private lemma norm_exp_two_pi_I_mul_eq (τ : ℂ) :
    ‖cexp (2 * π * I * τ)‖ = Real.exp (-2 * π * τ.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [mul_assoc, Complex.I_im, Complex.I_re]

private lemma norm_sin_le_exp_abs_im (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  rw [Complex.sin]
  have hnorm : ‖(cexp (-w * I) - cexp (w * I)) * I / 2‖ =
      ‖cexp (-w * I) - cexp (w * I)‖ / 2 := by
    rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  rw [hnorm]
  have h1 : ‖cexp (-w * I)‖ = Real.exp w.im := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  have h2 : ‖cexp (w * I)‖ = Real.exp (-w.im) := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  have hle : ‖cexp (-w * I) - cexp (w * I)‖ ≤ Real.exp w.im + Real.exp (-w.im) := by
    calc ‖cexp (-w * I) - cexp (w * I)‖
        ≤ ‖cexp (-w * I)‖ + ‖cexp (w * I)‖ := norm_sub_le _ _
      _ = Real.exp w.im + Real.exp (-w.im) := by rw [h1, h2]
  have hboth : Real.exp w.im + Real.exp (-w.im) ≤ 2 * Real.exp |w.im| := by
    have h1' : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self w.im)
    have h2' : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs w.im)
    linarith
  linarith

/-- Absolute summability of the Fourier series for
$\frac{\theta_1'}{\theta_1}(z + \pi\tau / 2 \mid \tau)$
on $|\mathrm{Im}\,z| < \pi\,\mathrm{Im}\,\tau / 2$. -/
theorem summable_norm_logDeriv_jacobiTheta₁_fourier {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : |z.im| < π * τ.im / 2) :
    Summable fun n : ℕ ↦
      ‖cexp (π * I * τ) ^ (n + 1) / (1 - cexp (2 * π * I * τ) ^ (n + 1)) *
        Complex.sin (2 * (n + 1 : ℂ) * z)‖ := by
  set r : ℝ := Real.exp (-π * τ.im + 2 * |z.im|)
  have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt_one : r < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hq : ‖cexp (2 * π * I * τ)‖ < 1 := norm_exp_two_pi_I_mul_lt_one hτ
  have hq_norm : ‖cexp (2 * π * I * τ)‖ = Real.exp (-2 * π * τ.im) :=
    norm_exp_two_pi_I_mul_eq τ
  have h1q_pos : 0 < 1 - Real.exp (-2 * π * τ.im) := by
    rw [← hq_norm]
    exact sub_pos.mpr hq
  have hgeom : Summable fun n : ℕ ↦ (1 - Real.exp (-2 * π * τ.im))⁻¹ * r ^ (n + 1) :=
    ((summable_geometric_of_lt_one hr_nonneg hr_lt_one).comp_injective Nat.succ_injective).mul_left
      (1 - Real.exp (-2 * π * τ.im))⁻¹
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_div, norm_pow]
  have hnum : ‖cexp (π * I * τ)‖ = Real.exp (-π * τ.im) := by
    rw [Complex.norm_exp]
    congr 1
    simp [mul_assoc, Complex.I_im, Complex.I_re]
  have hden : 1 - Real.exp (-2 * π * τ.im) ≤ ‖1 - cexp (2 * π * I * τ) ^ (n + 1)‖ := by
    have hpow : ‖cexp (2 * π * I * τ) ^ (n + 1)‖ ≤ Real.exp (-2 * π * τ.im) := by
      rw [norm_pow, hq_norm]
      have h01 : Real.exp (-2 * π * τ.im) ≤ 1 := by
        rw [← hq_norm]
        exact hq.le
      calc Real.exp (-2 * π * τ.im) ^ (n + 1)
          = Real.exp (-2 * π * τ.im) ^ n * Real.exp (-2 * π * τ.im) := pow_succ _ n
        _ ≤ 1 * Real.exp (-2 * π * τ.im) :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (Real.exp_pos _).le h01) (Real.exp_pos _).le
        _ = Real.exp (-2 * π * τ.im) := one_mul _
    have hrev := norm_sub_norm_le (1 : ℂ) (cexp (2 * π * I * τ) ^ (n + 1))
    rw [norm_one] at hrev
    linarith
  have hsin : ‖Complex.sin (2 * (n + 1 : ℂ) * z)‖ ≤
      Real.exp (2 * ((n + 1 : ℕ) : ℝ) * |z.im|) := by
    refine (norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
    have him : (2 * ((n + 1 : ℕ) : ℂ) * z).im = 2 * ((n + 1 : ℕ) : ℝ) * z.im := by
      have hre : (2 * ((n + 1 : ℕ) : ℂ) : ℂ) = ((2 * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hre, Complex.im_ofReal_mul]
    have him' : ((2 * ((n : ℂ) + 1) * z).im) = 2 * ((n + 1 : ℕ) : ℝ) * z.im := by
      simpa only [Nat.cast_add, Nat.cast_one] using him
    rw [him', abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ))]
  have hpow_r : Real.exp (-π * τ.im) ^ (n + 1) * Real.exp (2 * ((n + 1 : ℕ) : ℝ) * |z.im|) =
      r ^ (n + 1) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [hnum]
  have hdiv_le : Real.exp (-π * τ.im) ^ (n + 1) / ‖1 - cexp (2 * π * I * τ) ^ (n + 1)‖ ≤
      Real.exp (-π * τ.im) ^ (n + 1) / (1 - Real.exp (-2 * π * τ.im)) :=
    div_le_div_of_nonneg_left (pow_nonneg (Real.exp_pos _).le _) h1q_pos hden
  calc Real.exp (-π * τ.im) ^ (n + 1) / ‖1 - cexp (2 * π * I * τ) ^ (n + 1)‖ *
        ‖Complex.sin (2 * (n + 1 : ℂ) * z)‖
      ≤ (Real.exp (-π * τ.im) ^ (n + 1) / (1 - Real.exp (-2 * π * τ.im))) *
          Real.exp (2 * ((n + 1 : ℕ) : ℝ) * |z.im|) :=
          mul_le_mul hdiv_le hsin (norm_nonneg _)
            (div_nonneg (pow_nonneg (Real.exp_pos _).le _) h1q_pos.le)
    _ = (1 - Real.exp (-2 * π * τ.im))⁻¹ *
          (Real.exp (-π * τ.im) ^ (n + 1) * Real.exp (2 * ((n + 1 : ℕ) : ℝ) * |z.im|)) := by ring
    _ = (1 - Real.exp (-2 * π * τ.im))⁻¹ * r ^ (n + 1) := by rw [hpow_r]

private lemma norm_exp_pi_I_mul_add_two_I_lt_one {τ w : ℂ} (hw : |w.im| < π * τ.im / 2) :
    ‖cexp (π * I * τ + 2 * I * w)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have hre : (π * I * τ + 2 * I * w).re = -π * τ.im - 2 * w.im := by
    simp [mul_assoc, Complex.I_re, Complex.I_im]
    ring
  rw [hre]
  have hw' := abs_lt.mp hw
  linarith

private lemma norm_exp_pi_I_mul_sub_two_I_lt_one {τ w : ℂ} (hw : |w.im| < π * τ.im / 2) :
    ‖cexp (π * I * τ - 2 * I * w)‖ < 1 := by
  have hneg : |(-w).im| < π * τ.im / 2 := by simpa using hw
  simpa [sub_eq_add_neg, mul_neg] using norm_exp_pi_I_mul_add_two_I_lt_one hneg

private lemma jacobiTheta₁_shift_half_tau_eq {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    jacobiTheta₁ (w + π * τ / 2) τ =
      I * cexp (2 * π * I * τ / 8 - π * I * τ / 2 - I * w) *
        TauCeti.qPochhammerInf (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ)) *
        (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ n * cexp (π * I * τ + 2 * I * w))) *
        (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ n * cexp (π * I * τ - 2 * I * w))) := by
  set q : ℂ := cexp (2 * π * I * τ)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_mul_lt_one hτ
  have h := jacobiTheta₁_eq_mul_qPochhammerInf_exp hτ (w + π * τ / 2)
  have ha : cexp (2 * I * (w + π * τ / 2)) = cexp (π * I * τ + 2 * I * w) := by
    congr 1; ring
  have hb : q * cexp (-2 * I * (w + π * τ / 2)) = cexp (π * I * τ - 2 * I * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hc : cexp (2 * π * I * τ / 8) * cexp (-I * (w + π * τ / 2)) =
      cexp (2 * π * I * τ / 8 - π * I * τ / 2 - I * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hp1 : (1 - cexp (π * I * τ + 2 * I * w)) *
        ∏' n : ℕ, (1 - q ^ (n + 1) * cexp (π * I * τ + 2 * I * w)) =
      ∏' n : ℕ, (1 - q ^ n * cexp (π * I * τ + 2 * I * w)) := by
    have hm : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) * cexp (π * I * τ + 2 * I * w) :=
      TauCeti.multipliable_one_sub_pow_mul hq _
    rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - q ^ n * cexp (π * I * τ + 2 * I * w))
      (by simpa [pow_succ'] using hm)]
    simp only [pow_zero, one_mul, pow_succ']
  have hp2 : (1 - cexp (π * I * τ - 2 * I * w)) *
        ∏' n : ℕ, (1 - q ^ (n + 1) * cexp (π * I * τ - 2 * I * w)) =
      ∏' n : ℕ, (1 - q ^ n * cexp (π * I * τ - 2 * I * w)) := by
    have hm : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) * cexp (π * I * τ - 2 * I * w) :=
      TauCeti.multipliable_one_sub_pow_mul hq _
    rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - q ^ n * cexp (π * I * τ - 2 * I * w))
      (by simpa [pow_succ'] using hm)]
    simp only [pow_zero, one_mul, pow_succ']
  rw [h, ha, hb, TauCeti.qPochhammerInf_def, TauCeti.qPochhammerInf_def]
  calc I * cexp (2 * π * I * τ / 8) * cexp (-I * (w + π * τ / 2)) * TauCeti.qPochhammerInf q q *
          ((1 - cexp (π * I * τ + 2 * I * w)) *
            ∏' n : ℕ, (1 - q ^ (n + 1) * cexp (π * I * τ + 2 * I * w))) *
          ((1 - cexp (π * I * τ - 2 * I * w)) *
            ∏' n : ℕ, (1 - q ^ (n + 1) * cexp (π * I * τ - 2 * I * w)))
      = I * (cexp (2 * π * I * τ / 8) * cexp (-I * (w + π * τ / 2))) *
          TauCeti.qPochhammerInf q q *
          ((1 - cexp (π * I * τ + 2 * I * w)) *
            ∏' n : ℕ, (1 - q ^ (n + 1) * cexp (π * I * τ + 2 * I * w))) *
          ((1 - cexp (π * I * τ - 2 * I * w)) *
            ∏' n : ℕ, (1 - q ^ (n + 1) * cexp (π * I * τ - 2 * I * w))) := by ring
    _ = I * cexp (2 * π * I * τ / 8 - π * I * τ / 2 - I * w) * TauCeti.qPochhammerInf q q *
          (∏' n : ℕ, (1 - q ^ n * cexp (π * I * τ + 2 * I * w))) *
          (∏' n : ℕ, (1 - q ^ n * cexp (π * I * τ - 2 * I * w))) := by rw [hc, hp1, hp2]

private lemma multipliableLocallyUniformlyOn_strip_plus {τ : ℂ} (hτ : 0 < τ.im) :
    MultipliableLocallyUniformlyOn
      (fun (n : ℕ) (w : ℂ) ↦ 1 - cexp (2 * π * I * τ) ^ n * cexp (π * I * τ + 2 * I * w))
      {w : ℂ | |w.im| < π * τ.im / 2} := by
  let S : Set ℂ := {w : ℂ | |w.im| < π * τ.im / 2}
  have hS : IsOpen S := (continuous_abs.comp continuous_im).isOpen_preimage _ isOpen_Iio
  have hw_cont : ContinuousOn (fun w : ℂ ↦ cexp (-π * I * τ + 2 * I * w)) S :=
    Continuous.continuousOn (by fun_prop)
  have h := TauCeti.hasProdLocallyUniformlyOn_one_sub_pow_mul hS
    (continuousOn_const (c := cexp (2 * π * I * τ)))
    (fun _ _ ↦ norm_exp_two_pi_I_mul_lt_one hτ) hw_cont
  refine MultipliableLocallyUniformlyOn_congr (fun n w _ ↦ ?_) ⟨_, h⟩
  rw [pow_succ]
  calc 1 - cexp (2 * π * I * τ) ^ n * cexp (2 * π * I * τ) * cexp (-π * I * τ + 2 * I * w)
      = 1 - cexp (2 * π * I * τ) ^ n *
          (cexp (2 * π * I * τ) * cexp (-π * I * τ + 2 * I * w)) := by ring
    _ = 1 - cexp (2 * π * I * τ) ^ n * cexp (π * I * τ + 2 * I * w) := by
        rw [← Complex.exp_add]; congr 3; ring

private lemma multipliableLocallyUniformlyOn_strip_minus {τ : ℂ} (hτ : 0 < τ.im) :
    MultipliableLocallyUniformlyOn
      (fun (n : ℕ) (w : ℂ) ↦ 1 - cexp (2 * π * I * τ) ^ n * cexp (π * I * τ - 2 * I * w))
      {w : ℂ | |w.im| < π * τ.im / 2} := by
  let S : Set ℂ := {w : ℂ | |w.im| < π * τ.im / 2}
  have hS : IsOpen S := (continuous_abs.comp continuous_im).isOpen_preimage _ isOpen_Iio
  have hw_cont : ContinuousOn (fun w : ℂ ↦ cexp (-π * I * τ - 2 * I * w)) S :=
    Continuous.continuousOn (by fun_prop)
  have h := TauCeti.hasProdLocallyUniformlyOn_one_sub_pow_mul hS
    (continuousOn_const (c := cexp (2 * π * I * τ)))
    (fun _ _ ↦ norm_exp_two_pi_I_mul_lt_one hτ) hw_cont
  refine MultipliableLocallyUniformlyOn_congr (fun n w _ ↦ ?_) ⟨_, h⟩
  rw [pow_succ]
  calc 1 - cexp (2 * π * I * τ) ^ n * cexp (2 * π * I * τ) * cexp (-π * I * τ - 2 * I * w)
      = 1 - cexp (2 * π * I * τ) ^ n *
          (cexp (2 * π * I * τ) * cexp (-π * I * τ - 2 * I * w)) := by ring
    _ = 1 - cexp (2 * π * I * τ) ^ n * cexp (π * I * τ - 2 * I * w) := by
        rw [← Complex.exp_add]; congr 3; ring

private lemma logDeriv_one_sub_exp_add (c a : ℂ) (z : ℂ) :
    logDeriv (fun w ↦ 1 - c * cexp (a * w)) z =
      -a * (c * cexp (a * z)) / (1 - c * cexp (a * z)) := by
  have hlin : HasDerivAt (fun w ↦ 1 - c * cexp (a * w)) (-c * (cexp (a * z) * a)) z := by
    have h1 := ((hasDerivAt_id z).const_mul a).cexp
    simpa [mul_assoc] using (h1.const_mul c).const_sub 1
  rw [logDeriv_apply, hlin.deriv]
  ring

private lemma logDeriv_strip_geom_sum {τ z : ℂ} (hτ : 0 < τ.im) (hz : |z.im| < π * τ.im / 2)
    (n : ℕ) :
    HasSum (fun m : ℕ ↦
        4 * cexp (2 * π * I * τ) ^ (n * (m + 1)) * cexp (π * I * τ) ^ (m + 1) *
          Complex.sin (2 * (m + 1 : ℂ) * z))
      (logDeriv (fun w ↦ 1 - cexp (2 * π * I * τ) ^ n * cexp (π * I * τ + 2 * I * w)) z +
        logDeriv (fun w ↦ 1 - cexp (2 * π * I * τ) ^ n * cexp (π * I * τ - 2 * I * w)) z) := by
  set q : ℂ := cexp (2 * π * I * τ)
  set a : ℂ := q ^ n * cexp (π * I * τ + 2 * I * z)
  set b : ℂ := q ^ n * cexp (π * I * τ - 2 * I * z)
  have hq : ‖q‖ ≤ 1 := (norm_exp_two_pi_I_mul_lt_one hτ).le
  have ha_lt : ‖a‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖q‖ ^ n * ‖cexp (π * I * τ + 2 * I * z)‖
        ≤ 1 * ‖cexp (π * I * τ + 2 * I * z)‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hq) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact norm_exp_pi_I_mul_add_two_I_lt_one hz
  have hb_lt : ‖b‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖q‖ ^ n * ‖cexp (π * I * τ - 2 * I * z)‖
        ≤ 1 * ‖cexp (π * I * τ - 2 * I * z)‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hq) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact norm_exp_pi_I_mul_sub_two_I_lt_one hz
  have hla : logDeriv (fun w ↦ 1 - q ^ n * cexp (π * I * τ + 2 * I * w)) z =
      -(2 * I) * a / (1 - a) := by
    have hfun : (fun w ↦ 1 - q ^ n * cexp (π * I * τ + 2 * I * w)) =
        fun w ↦ 1 - (q ^ n * cexp (π * I * τ)) * cexp (2 * I * w) := by
      ext w
      rw [Complex.exp_add]
      ring
    rw [hfun, logDeriv_one_sub_exp_add]
    have ha' : q ^ n * cexp (π * I * τ) * cexp (2 * I * z) = a := by
      dsimp [a]; rw [Complex.exp_add]; ring
    rw [ha']
  have hlb : logDeriv (fun w ↦ 1 - q ^ n * cexp (π * I * τ - 2 * I * w)) z =
      2 * I * b / (1 - b) := by
    have hfun : (fun w ↦ 1 - q ^ n * cexp (π * I * τ - 2 * I * w)) =
        fun w ↦ 1 - (q ^ n * cexp (π * I * τ)) * cexp (-2 * I * w) := by
      ext w
      have hexp : cexp (π * I * τ - 2 * I * w) = cexp (π * I * τ) * cexp (-2 * I * w) := by
        rw [show π * I * τ - 2 * I * w = π * I * τ + -2 * I * w by ring, Complex.exp_add]
      rw [hexp]
      ring
    rw [hfun, logDeriv_one_sub_exp_add]
    have hb' : q ^ n * cexp (π * I * τ) * cexp (-2 * I * z) = b := by
      dsimp [b]
      rw [show π * I * τ - 2 * I * z = π * I * τ + -2 * I * z by ring, Complex.exp_add]
      ring
    rw [hb']
    ring
  have hsa := (hasSum_geometric_of_norm_lt_one ha_lt).mul_left (-(2 * I) * a)
  have hsb := (hasSum_geometric_of_norm_lt_one hb_lt).mul_left (2 * I * b)
  rw [← div_eq_mul_inv, ← hla] at hsa
  rw [← div_eq_mul_inv, ← hlb] at hsb
  refine (hsa.add hsb).congr_fun fun m ↦ ?_
  have hapow : a ^ (m + 1) = q ^ (n * (m + 1)) * cexp (π * I * τ) ^ (m + 1) *
      cexp (2 * (m + 1 : ℂ) * z * I) := by
    dsimp [a, q]
    rw [← exp_natCast_mul, ← Complex.exp_add, ← exp_natCast_mul,
      ← exp_natCast_mul, ← exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hbpow : b ^ (m + 1) = q ^ (n * (m + 1)) * cexp (π * I * τ) ^ (m + 1) *
      cexp (-(2 * (m + 1 : ℂ) * z) * I) := by
    dsimp [b, q]
    rw [← exp_natCast_mul, ← Complex.exp_add, ← exp_natCast_mul,
      ← exp_natCast_mul, ← exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsin : Complex.sin (2 * (m + 1 : ℂ) * z) =
      (cexp (-(2 * (m + 1 : ℂ) * z) * I) - cexp (2 * (m + 1 : ℂ) * z * I)) * I / 2 :=
    rfl
  have hI : I * I = -1 := Complex.I_mul_I
  have halg : -(2 * I) * a * a ^ m + 2 * I * b * b ^ m =
      4 * q ^ (n * (m + 1)) * cexp (π * I * τ) ^ (m + 1) *
        Complex.sin (2 * (m + 1 : ℂ) * z) := by
    calc -(2 * I) * a * a ^ m + 2 * I * b * b ^ m
        = 2 * I * (b ^ (m + 1) - a ^ (m + 1)) := by rw [pow_succ', pow_succ']; ring
      _ = 2 * I * (q ^ (n * (m + 1)) * cexp (π * I * τ) ^ (m + 1) *
            (cexp (-(2 * (m + 1 : ℂ) * z) * I) - cexp (2 * (m + 1 : ℂ) * z * I))) := by
            rw [hapow, hbpow]; ring
      _ = 4 * q ^ (n * (m + 1)) * cexp (π * I * τ) ^ (m + 1) *
            ((cexp (-(2 * (m + 1 : ℂ) * z) * I) - cexp (2 * (m + 1 : ℂ) * z * I)) * I / 2) := by
            have hIi : -(I * I) = 1 := by rw [hI, neg_neg]
            calc 2 * I * (q ^ (n * (m + 1)) * cexp (π * I * τ) ^ (m + 1) *
                    (cexp (-(2 * (m + 1 : ℂ) * z) * I) - cexp (2 * (m + 1 : ℂ) * z * I)))
                = -(I * I) * (2 * I * (q ^ (n * (m + 1)) * cexp (π * I * τ) ^ (m + 1) *
                    (cexp (-(2 * (m + 1 : ℂ) * z) * I) -
                      cexp (2 * (m + 1 : ℂ) * z * I)))) := by rw [hIi, one_mul]
              _ = 4 * q ^ (n * (m + 1)) * cexp (π * I * τ) ^ (m + 1) *
                    ((cexp (-(2 * (m + 1 : ℂ) * z) * I) -
                      cexp (2 * (m + 1 : ℂ) * z * I)) * I / 2) := by
                    calc -(I * I) * (2 * I * (q ^ (n * (m + 1)) * cexp (π * I * τ) ^ (m + 1) *
                              (cexp (-(2 * (m + 1 : ℂ) * z) * I) -
                                cexp (2 * (m + 1 : ℂ) * z * I))))
                        = -2 * (I * I) * (I * (q ^ (n * (m + 1)) * cexp (π * I * τ) ^ (m + 1) *
                              (cexp (-(2 * (m + 1 : ℂ) * z) * I) -
                                cexp (2 * (m + 1 : ℂ) * z * I)))) := by ring
                      _ = -2 * (I * I) * (I * (q ^ (n * (m + 1)) * cexp (π * I * τ) ^ (m + 1) *
                              (cexp (-(2 * (m + 1 : ℂ) * z) * I) -
                                cexp (2 * (m + 1 : ℂ) * z * I)))) := rfl
                      _ = 4 * q ^ (n * (m + 1)) * cexp (π * I * τ) ^ (m + 1) *
                            ((cexp (-(2 * (m + 1 : ℂ) * z) * I) -
                              cexp (2 * (m + 1 : ℂ) * z * I)) * I / 2) := by
                            have h2I : -2 * (I * I) = 2 := by rw [hI]; norm_num
                            rw [h2I]; ring
      _ = 4 * q ^ (n * (m + 1)) * cexp (π * I * τ) ^ (m + 1) *
            Complex.sin (2 * (m + 1 : ℂ) * z) := by rw [hsin]
  exact halg.symm

/-- Fourier series expansion of the logarithmic derivative of $\theta_1(z \mid \tau)$ along the
shifted strip $|\mathrm{Im}\,z| < \pi\,\mathrm{Im}\,\tau / 2$:
$\frac{\theta_1'}{\theta_1}(z + \pi\tau / 2 \mid \tau) =
  -i + 4 \sum_{n = 0}^\infty \frac{e^{(n+1)\pi i \tau}}{1 - e^{2(n+1)\pi i \tau}} \sin(2(n+1)z)$. -/
theorem logDeriv_jacobiTheta₁_add_pi_mul_tau_div_two {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : |z.im| < π * τ.im / 2) :
    logDeriv (fun w ↦ jacobiTheta₁ w τ) (z + π * τ / 2) =
      -I + 4 * ∑' n : ℕ,
        cexp (π * I * τ) ^ (n + 1) / (1 - cexp (2 * π * I * τ) ^ (n + 1)) *
          Complex.sin (2 * (n + 1 : ℂ) * z) := by
  set q : ℂ := cexp (2 * π * I * τ)
  set S : Set ℂ := {w : ℂ | |w.im| < π * τ.im / 2}
  have hS : IsOpen S := (continuous_abs.comp continuous_im).isOpen_preimage _ isOpen_Iio
  have hzS : z ∈ S := hz
  let f₁ : ℕ → ℂ → ℂ := fun n w ↦ 1 - q ^ n * cexp (π * I * τ + 2 * I * w)
  let f₂ : ℕ → ℂ → ℂ := fun n w ↦ 1 - q ^ n * cexp (π * I * τ - 2 * I * w)
  have hf₁_ne : ∀ n : ℕ, f₁ n z ≠ 0 := fun n ↦ by
    apply sub_ne_zero.mpr
    intro h
    have hn : ‖q ^ n * cexp (π * I * τ + 2 * I * z)‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (norm_exp_two_pi_I_mul_lt_one hτ).le)).trans_lt
          (norm_exp_pi_I_mul_add_two_I_lt_one hz)
    rw [← h, norm_one] at hn
    exact lt_irrefl 1 hn
  have hf₂_ne : ∀ n : ℕ, f₂ n z ≠ 0 := fun n ↦ by
    apply sub_ne_zero.mpr
    intro h
    have hn : ‖q ^ n * cexp (π * I * τ - 2 * I * z)‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (norm_exp_two_pi_I_mul_lt_one hτ).le)).trans_lt
          (norm_exp_pi_I_mul_sub_two_I_lt_one hz)
    rw [← h, norm_one] at hn
    exact lt_irrefl 1 hn
  have hm₁ : MultipliableLocallyUniformlyOn f₁ S := multipliableLocallyUniformlyOn_strip_plus hτ
  have hm₂ : MultipliableLocallyUniformlyOn f₂ S := multipliableLocallyUniformlyOn_strip_minus hτ
  have hP₁_ne : ∏' n : ℕ, f₁ n z ≠ 0 := by
    have hq_lt := norm_exp_two_pi_I_mul_lt_one hτ
    have hshift : ∏' n : ℕ, f₁ n z =
        TauCeti.qPochhammerInf (cexp (π * I * τ + 2 * I * z)) q := by
      rw [TauCeti.qPochhammerInf_def,
        tprod_eq_zero_mul' (f := fun n ↦ f₁ n z) (by
          simpa [f₁, pow_succ'] using TauCeti.multipliable_one_sub_pow_mul hq_lt
            (cexp (π * I * τ + 2 * I * z)))]
      simp only [f₁, pow_zero, one_mul, pow_succ']
    rw [hshift]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_lt
      (norm_exp_pi_I_mul_add_two_I_lt_one hz)
  have hP₂_ne : ∏' n : ℕ, f₂ n z ≠ 0 := by
    have hq_lt := norm_exp_two_pi_I_mul_lt_one hτ
    have hshift : ∏' n : ℕ, f₂ n z =
        TauCeti.qPochhammerInf (cexp (π * I * τ - 2 * I * z)) q := by
      rw [TauCeti.qPochhammerInf_def,
        tprod_eq_zero_mul' (f := fun n ↦ f₂ n z) (by
          simpa [f₂, pow_succ'] using TauCeti.multipliable_one_sub_pow_mul hq_lt
            (cexp (π * I * τ - 2 * I * z)))]
      simp only [f₂, pow_zero, one_mul, pow_succ']
    rw [hshift]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_lt
      (norm_exp_pi_I_mul_sub_two_I_lt_one hz)
  have hlog_sum₁ : Summable fun n : ℕ ↦ logDeriv (f₁ n) z := by
    have h1 : ∀ n : ℕ, logDeriv (f₁ n) z =
        -(2 * I) * (q ^ n * cexp (π * I * τ + 2 * I * z)) /
          (1 - q ^ n * cexp (π * I * τ + 2 * I * z)) := fun n ↦ by
      have hfun : f₁ n = fun w ↦ 1 - (q ^ n * cexp (π * I * τ)) * cexp (2 * I * w) := by
        ext w; simp [f₁, Complex.exp_add]; ring
      rw [hfun, logDeriv_one_sub_exp_add]
      congr 2 <;> (rw [Complex.exp_add]; ring)
    simp_rw [h1]
    have hq_lt := norm_exp_two_pi_I_mul_lt_one hτ
    have hden_pos : 0 < 1 - ‖cexp (π * I * τ + 2 * I * z)‖ :=
      sub_pos.mpr (norm_exp_pi_I_mul_add_two_I_lt_one hz)
    refine ((summable_geometric_of_lt_one (norm_nonneg q) hq_lt).mul_left
      (2 * ‖cexp (π * I * τ + 2 * I * z)‖ /
        (1 - ‖cexp (π * I * τ + 2 * I * z)‖))).of_norm_bounded fun n ↦ ?_
    rw [norm_div, norm_mul, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      norm_mul, norm_pow]
    have hle : 1 - ‖cexp (π * I * τ + 2 * I * z)‖ ≤
        ‖1 - q ^ n * cexp (π * I * τ + 2 * I * z)‖ := by
      have hsub := norm_sub_norm_le (1 : ℂ) (q ^ n * cexp (π * I * τ + 2 * I * z))
      rw [norm_one, norm_mul, norm_pow] at hsub
      have hq1 : ‖q‖ ^ n * ‖cexp (π * I * τ + 2 * I * z)‖ ≤ ‖cexp (π * I * τ + 2 * I * z)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq_lt.le)
      linarith
    have hdiv := div_le_div_of_nonneg_left
      (mul_nonneg (zero_le_two)
        (mul_nonneg (pow_nonneg (norm_nonneg q) n) (norm_nonneg (cexp (π * I * τ + 2 * I * z)))))
      hden_pos hle
    refine hdiv.trans_eq ?_
    ring
  have hlog_sum₂ : Summable fun n : ℕ ↦ logDeriv (f₂ n) z := by
    have h2 : ∀ n : ℕ, logDeriv (f₂ n) z =
        2 * I * (q ^ n * cexp (π * I * τ - 2 * I * z)) /
          (1 - q ^ n * cexp (π * I * τ - 2 * I * z)) := fun n ↦ by
      have hfun : f₂ n = fun w ↦ 1 - (q ^ n * cexp (π * I * τ)) * cexp (-2 * I * w) := by
        ext w
        have hexp : cexp (π * I * τ - 2 * I * w) = cexp (π * I * τ) * cexp (-2 * I * w) := by
          rw [show π * I * τ - 2 * I * w = π * I * τ + -2 * I * w by ring, Complex.exp_add]
        simp only [f₂, hexp]
        ring
      rw [hfun, logDeriv_one_sub_exp_add]
      have hex : q ^ n * cexp (π * I * τ) * cexp (-2 * I * z) =
          q ^ n * cexp (π * I * τ - 2 * I * z) := by
        rw [show π * I * τ - 2 * I * z = π * I * τ + -2 * I * z by ring, Complex.exp_add]
        ring
      rw [hex]
      ring
    simp_rw [h2]
    have hq_lt := norm_exp_two_pi_I_mul_lt_one hτ
    have hden_pos : 0 < 1 - ‖cexp (π * I * τ - 2 * I * z)‖ :=
      sub_pos.mpr (norm_exp_pi_I_mul_sub_two_I_lt_one hz)
    refine ((summable_geometric_of_lt_one (norm_nonneg q) hq_lt).mul_left
      (2 * ‖cexp (π * I * τ - 2 * I * z)‖ /
        (1 - ‖cexp (π * I * τ - 2 * I * z)‖))).of_norm_bounded fun n ↦ ?_
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      norm_mul, norm_pow]
    have hle : 1 - ‖cexp (π * I * τ - 2 * I * z)‖ ≤
        ‖1 - q ^ n * cexp (π * I * τ - 2 * I * z)‖ := by
      have hsub := norm_sub_norm_le (1 : ℂ) (q ^ n * cexp (π * I * τ - 2 * I * z))
      rw [norm_one, norm_mul, norm_pow] at hsub
      have hq1 : ‖q‖ ^ n * ‖cexp (π * I * τ - 2 * I * z)‖ ≤ ‖cexp (π * I * τ - 2 * I * z)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq_lt.le)
      linarith
    have hdiv := div_le_div_of_nonneg_left
      (mul_nonneg (zero_le_two)
        (mul_nonneg (pow_nonneg (norm_nonneg q) n) (norm_nonneg (cexp (π * I * τ - 2 * I * z)))))
      hden_pos hle
    refine hdiv.trans_eq ?_
    ring
  have htprod₁ := logDeriv_tprod_eq_tsum hS hzS hf₁_ne (fun _ ↦ (by fun_prop)) hlog_sum₁ hm₁ hP₁_ne
  have htprod₂ := logDeriv_tprod_eq_tsum hS hzS hf₂_ne (fun _ ↦ (by fun_prop)) hlog_sum₂ hm₂ hP₂_ne
  let C : ℂ := I * TauCeti.qPochhammerInf q q
  have hC : C ≠ 0 := mul_ne_zero I_ne_zero
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_exp_two_pi_I_mul_lt_one hτ)
      (norm_exp_two_pi_I_mul_lt_one hτ))
  have hP₁_diff : DifferentiableAt ℂ (fun w ↦ ∏' n : ℕ, f₁ n w) z :=
    (hm₁.hasProdLocallyUniformlyOn.differentiableOn
      (.of_forall fun s ↦ by
        simpa [Finset.prod_fn] using DifferentiableOn.finsetProd fun _ _ ↦ by fun_prop)
      hS).differentiableAt (hS.mem_nhds hzS)
  have hP₂_diff : DifferentiableAt ℂ (fun w ↦ ∏' n : ℕ, f₂ n w) z :=
    (hm₂.hasProdLocallyUniformlyOn.differentiableOn
      (.of_forall fun s ↦ by
        simpa [Finset.prod_fn] using DifferentiableOn.finsetProd fun _ _ ↦ by fun_prop)
      hS).differentiableAt (hS.mem_nhds hzS)
  have hshift_eq : (fun w ↦ jacobiTheta₁ (w + π * τ / 2) τ) =
      fun w ↦ C * (cexp (2 * π * I * τ / 8 - π * I * τ / 2 - I * w) *
        ((∏' n : ℕ, f₁ n w) * (∏' n : ℕ, f₂ n w))) := by
    ext w
    rw [jacobiTheta₁_shift_half_tau_eq hτ w]
    dsimp [C, f₁, f₂]
    ring
  have hcomp : logDeriv (fun w ↦ jacobiTheta₁ w τ) (z + π * τ / 2) =
      logDeriv (fun w ↦ jacobiTheta₁ (w + π * τ / 2) τ) z := by
    have h1 := logDeriv_comp (f := fun w ↦ jacobiTheta₁ w τ) (g := fun w ↦ w + π * τ / 2)
      ((differentiable_jacobiTheta₁_fst hτ (z + π * τ / 2))) (by fun_prop)
    simpa [Function.comp_def, deriv_add_const, deriv_id''] using h1.symm
  have hexp_diff : DifferentiableAt ℂ
      (fun w ↦ cexp (2 * π * I * τ / 8 - π * I * τ / 2 - I * w)) z := by fun_prop
  have hlog_exp : logDeriv (fun w ↦ cexp (2 * π * I * τ / 8 - π * I * τ / 2 - I * w)) z = -I := by
    have hlin : HasDerivAt (fun w ↦ 2 * π * I * τ / 8 - π * I * τ / 2 - I * w) (-I) z := by
      simpa using ((hasDerivAt_id z).const_mul I).const_sub (2 * π * I * τ / 8 - π * I * τ / 2)
    rw [logDeriv_apply, hlin.cexp.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  have hprod_log := logDeriv_fun_mul (f := fun w ↦ cexp (2 * π * I * τ / 8 - π * I * τ / 2 - I * w))
    (g := fun w ↦ (∏' n : ℕ, f₁ n w) * ∏' n : ℕ, f₂ n w)
    z (Complex.exp_ne_zero _) (mul_ne_zero hP₁_ne hP₂_ne)
    hexp_diff (hP₁_diff.mul hP₂_diff)
  have hprod_log₂ := logDeriv_fun_mul (f := fun w ↦ ∏' n : ℕ, f₁ n w)
    (g := fun w ↦ ∏' n : ℕ, f₂ n w)
    z hP₁_ne hP₂_ne hP₁_diff hP₂_diff
  rw [hcomp, hshift_eq, logDeriv_const_mul z C hC]
  change logDeriv (fun w ↦ cexp (2 * π * I * τ / 8 - π * I * τ / 2 - I * w) *
      ((∏' n : ℕ, f₁ n w) * (∏' n : ℕ, f₂ n w))) z = _
  rw [hprod_log, hprod_log₂, hlog_exp, htprod₁, htprod₂, ← hlog_sum₁.tsum_add hlog_sum₂]
  let G : ℕ → ℕ → ℂ := fun n m ↦
    4 * q ^ (n * (m + 1)) * cexp (π * I * τ) ^ (m + 1) * Complex.sin (2 * (m + 1 : ℂ) * z)
  have hG_norm : ∀ n m : ℕ, ‖G n m‖ ≤
      4 * ‖q‖ ^ n * (Real.exp (-π * τ.im + 2 * |z.im|)) ^ (m + 1) := by
    intro n m
    dsimp [G]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_pow]
    have hq_pow : ‖q‖ ^ (n * (m + 1)) ≤ ‖q‖ ^ n := by
      rw [pow_mul]
      have hn : ‖q‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg q) (norm_exp_two_pi_I_mul_lt_one hτ).le
      exact pow_le_of_le_one (pow_nonneg (norm_nonneg q) n) hn (Nat.succ_ne_zero m)
    have hpi_norm : ‖cexp (π * I * τ)‖ = Real.exp (-π * τ.im) := by
      rw [Complex.norm_exp]
      congr 1
      simp [mul_assoc, Complex.I_im, Complex.I_re]
    have hsin : ‖Complex.sin (2 * (m + 1 : ℂ) * z)‖ ≤
        Real.exp (2 * ((m + 1 : ℕ) : ℝ) * |z.im|) := by
      refine (norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
      have him : (2 * ((m + 1 : ℕ) : ℂ) * z).im = 2 * ((m + 1 : ℕ) : ℝ) * z.im := by
        have hre : (2 * ((m + 1 : ℕ) : ℂ) : ℂ) = ((2 * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hre, Complex.im_ofReal_mul]
      have him' : ((2 * ((m : ℂ) + 1) * z).im) = 2 * ((m + 1 : ℕ) : ℝ) * z.im := by
        simpa only [Nat.cast_add, Nat.cast_one] using him
      rw [him', abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ))]
    have hprod_r : Real.exp (-π * τ.im) ^ (m + 1) * Real.exp (2 * ((m + 1 : ℕ) : ℝ) * |z.im|) =
        (Real.exp (-π * τ.im + 2 * |z.im|)) ^ (m + 1) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [hpi_norm]
    calc 4 * ‖q‖ ^ (n * (m + 1)) * Real.exp (-π * τ.im) ^ (m + 1) *
          ‖Complex.sin (2 * (m + 1 : ℂ) * z)‖
        ≤ 4 * ‖q‖ ^ n * (Real.exp (-π * τ.im) ^ (m + 1) *
            Real.exp (2 * ((m + 1 : ℕ) : ℝ) * |z.im|)) := by
          rw [mul_assoc (4 * ‖q‖ ^ (n * (m + 1)))]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hq_pow (by positivity))
            (mul_le_mul_of_nonneg_left hsin (pow_nonneg (Real.exp_pos _).le _))
            (by positivity) (by positivity)
      _ = 4 * ‖q‖ ^ n * (Real.exp (-π * τ.im + 2 * |z.im|)) ^ (m + 1) := by rw [hprod_r]
  have hG_summable : Summable (Function.uncurry G) := by
    set r : ℝ := Real.exp (-π * τ.im + 2 * |z.im|)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := by rw [Real.exp_lt_one_iff]; linarith
    have hs1 : Summable fun n : ℕ ↦ 4 * ‖q‖ ^ n :=
      (summable_geometric_of_lt_one (norm_nonneg q) (norm_exp_two_pi_I_mul_lt_one hτ)).mul_left 4
    have hs2 : Summable fun m : ℕ ↦ r ^ (m + 1) :=
      (summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective
    exact (hs1.mul_of_nonneg hs2 (fun _ ↦ by positivity) (fun _ ↦ pow_nonneg hr0 _)).of_norm_bounded
      fun p ↦ hG_norm p.1 p.2
  have hrow : ∀ n : ℕ, logDeriv (f₁ n) z + logDeriv (f₂ n) z = ∑' m : ℕ, G n m := fun n ↦
    (logDeriv_strip_geom_sum hτ hz n).tsum_eq.symm
  have hcol : ∀ m : ℕ, (∑' n : ℕ, G n m) =
      4 * (cexp (π * I * τ) ^ (m + 1) / (1 - q ^ (m + 1)) *
        Complex.sin (2 * (m + 1 : ℂ) * z)) := fun m ↦ by
    have hq_m : ‖q ^ (m + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) (norm_exp_two_pi_I_mul_lt_one hτ) (Nat.succ_ne_zero m)
    have hs := (hasSum_geometric_of_norm_lt_one hq_m).mul_left
      (4 * cexp (π * I * τ) ^ (m + 1) * Complex.sin (2 * (m + 1 : ℂ) * z))
    have hdiv_eq : 4 * cexp (π * I * τ) ^ (m + 1) * Complex.sin (2 * (m + 1 : ℂ) * z) *
          (1 - q ^ (m + 1))⁻¹ =
        4 * (cexp (π * I * τ) ^ (m + 1) / (1 - q ^ (m + 1)) *
          Complex.sin (2 * (m + 1 : ℂ) * z)) := by ring
    rw [hdiv_eq] at hs
    rw [← hs.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    dsimp [G]
    rw [← pow_mul, mul_comm (m + 1) n, pow_mul]
    ring
  have hcomm : ∑' n : ℕ, (logDeriv (f₁ n) z + logDeriv (f₂ n) z) =
      4 * ∑' m : ℕ, cexp (π * I * τ) ^ (m + 1) / (1 - q ^ (m + 1)) *
        Complex.sin (2 * (m + 1 : ℂ) * z) := by
    calc ∑' n : ℕ, (logDeriv (f₁ n) z + logDeriv (f₂ n) z)
        = ∑' n : ℕ, ∑' m : ℕ, G n m := tsum_congr hrow
      _ = ∑' m : ℕ, ∑' n : ℕ, G n m := (hG_summable.tsum_comm'
            (fun n ↦ hG_summable.prod_factor n)
            (fun m ↦ hG_summable.prod_symm.prod_factor m)).symm
      _ = ∑' m : ℕ, 4 * (cexp (π * I * τ) ^ (m + 1) / (1 - q ^ (m + 1)) *
            Complex.sin (2 * (m + 1 : ℂ) * z)) := tsum_congr hcol
      _ = 4 * ∑' m : ℕ, cexp (π * I * τ) ^ (m + 1) / (1 - q ^ (m + 1)) *
            Complex.sin (2 * (m + 1 : ℂ) * z) := by
          rw [← (summable_norm_logDeriv_jacobiTheta₁_fourier hτ hz).of_norm.tsum_mul_left]
  rw [hcomm]

/-! ### Jacobi--Weierstrass 4-Term Logarithmic-Derivative Addition Formula -/

private noncomputable def piScaleLattice {τ : ℂ} (hτ : 0 < τ.im) : PeriodPair :=
  Units.mk0 (π : ℂ) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) •
    UpperHalfPlane.periodPair ⟨τ, hτ⟩

private lemma pi_mem_piScaleLattice {τ : ℂ} (hτ : 0 < τ.im) :
    (π : ℂ) ∈ (piScaleLattice hτ).lattice := by
  have h := ((UpperHalfPlane.periodPair ⟨τ, hτ⟩).latticeSMulEquiv
    (Units.mk0 (π : ℂ) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    ⟨1, (⟨τ, hτ⟩ : ℍ).one_mem_lattice_periodPair⟩).property
  simpa [piScaleLattice] using h

private lemma pi_mul_tau_mem_piScaleLattice {τ : ℂ} (hτ : 0 < τ.im) :
    π * τ ∈ (piScaleLattice hτ).lattice := by
  have h := ((UpperHalfPlane.periodPair ⟨τ, hτ⟩).latticeSMulEquiv
    (Units.mk0 (π : ℂ) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    ⟨τ, (⟨τ, hτ⟩ : ℍ).coe_mem_lattice_periodPair⟩).property
  simpa [piScaleLattice] using h

private lemma jacobiTheta₁_eq_zero_iff_mem_piScaleLattice {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₁ z τ = 0 ↔ z ∈ (piScaleLattice hτ).lattice := by
  rw [jacobiTheta₁_eq_zero_iff hτ]
  have hmul : z = (Units.mk0 (π : ℂ) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) : ℂ) *
      (z / π) := by
    have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp [mul_div_cancel₀ _ hpi0]
  conv_rhs => rw [hmul]
  exact (PeriodPair.mul_mem_lattice_smul_iff _ _).symm

private lemma deriv_jacobiTheta₁_add_pi {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    deriv (fun w ↦ jacobiTheta₁ w τ) (z + π) = -deriv (fun w ↦ jacobiTheta₁ w τ) z := by
  have h1 : HasDerivAt (fun w ↦ jacobiTheta₁ (w + π) τ)
      (deriv (fun w ↦ jacobiTheta₁ w τ) (z + π)) z := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (differentiable_jacobiTheta₁_fst hτ (z + π)).hasDerivAt.comp z
        ((hasDerivAt_id z).add_const (π : ℂ))
  have h2 : HasDerivAt (fun w ↦ jacobiTheta₁ (w + π) τ)
      (-deriv (fun w ↦ jacobiTheta₁ w τ) z) z :=
    (differentiable_jacobiTheta₁_fst hτ z).hasDerivAt.neg.congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ jacobiTheta₁_add_pi hτ w)
  exact h1.unique h2

private lemma deriv_jacobiTheta₁_add_pi_mul_tau {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    deriv (fun w ↦ jacobiTheta₁ w τ) (z + π * τ) =
      -cexp (-π * I * τ - 2 * I * z) *
        (deriv (fun w ↦ jacobiTheta₁ w τ) z - 2 * I * jacobiTheta₁ z τ) := by
  set E : ℂ → ℂ := fun w ↦ cexp (-π * I * τ - 2 * I * w)
  have hE : HasDerivAt E (E z * (-2 * I)) z := by
    have hlin : HasDerivAt (fun w ↦ -π * I * τ - 2 * I * w) (-2 * I) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * I)).const_sub (-π * I * τ)
    exact hlin.cexp
  have hrhs : HasDerivAt (fun w ↦ -E w * jacobiTheta₁ w τ)
      (-E z * (deriv (fun w ↦ jacobiTheta₁ w τ) z - 2 * I * jacobiTheta₁ z τ)) z := by
    convert (hE.mul (differentiable_jacobiTheta₁_fst hτ z).hasDerivAt).neg using 1
    · ext w; simp [neg_mul]
    · ring
  have hlhs : HasDerivAt (fun w ↦ jacobiTheta₁ (w + π * τ) τ)
      (deriv (fun w ↦ jacobiTheta₁ w τ) (z + π * τ)) z := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (differentiable_jacobiTheta₁_fst hτ (z + π * τ)).hasDerivAt.comp z
        ((hasDerivAt_id z).add_const (π * τ))
  exact hlhs.unique
    (hrhs.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ jacobiTheta₁_add_pi_mul_tau hτ w))

private lemma logDeriv_jacobiTheta₁_add_pi {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    logDeriv (fun w ↦ jacobiTheta₁ w τ) (z + π) = logDeriv (fun w ↦ jacobiTheta₁ w τ) z := by
  rw [logDeriv_apply, logDeriv_apply, deriv_jacobiTheta₁_add_pi hτ, jacobiTheta₁_add_pi hτ,
    neg_div_neg_eq]

private lemma logDeriv_jacobiTheta₁_add_pi_mul_tau {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : jacobiTheta₁ z τ ≠ 0) :
    logDeriv (fun w ↦ jacobiTheta₁ w τ) (z + π * τ) =
      logDeriv (fun w ↦ jacobiTheta₁ w τ) z - 2 * I := by
  have hE : -cexp (-π * I * τ - 2 * I * z) ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
  rw [logDeriv_apply, logDeriv_apply, deriv_jacobiTheta₁_add_pi_mul_tau hτ,
    jacobiTheta₁_add_pi_mul_tau hτ, mul_div_mul_left _ _ hE, sub_div, mul_div_cancel_right₀ _ hz]

private lemma logDeriv_jacobiTheta₁_neg {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    logDeriv (fun w ↦ jacobiTheta₁ w τ) (-z) = -logDeriv (fun w ↦ jacobiTheta₁ w τ) z := by
  have hd1 : HasDerivAt (fun w ↦ jacobiTheta₁ (-w) τ)
      (-deriv (fun w ↦ jacobiTheta₁ w τ) (-z)) z := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (differentiable_jacobiTheta₁_fst hτ (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
  have hd2 : HasDerivAt (fun w ↦ jacobiTheta₁ (-w) τ)
      (-deriv (fun w ↦ jacobiTheta₁ w τ) z) z :=
    (differentiable_jacobiTheta₁_fst hτ z).hasDerivAt.neg.congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ jacobiTheta₁_neg w τ)
  have hderiv : deriv (fun w ↦ jacobiTheta₁ w τ) (-z) = deriv (fun w ↦ jacobiTheta₁ w τ) z := by
    have h := hd1.unique hd2
    linear_combination -h
  rw [logDeriv_apply, logDeriv_apply, hderiv, jacobiTheta₁_neg, div_neg]

private lemma jacobiTheta₁_lattice_shift {τ : ℂ} (hτ : 0 < τ.im) (m n : ℤ) (z : ℂ) :
    jacobiTheta₁ (z + m * (π * τ) + n * π) τ =
      (-1 : ℂ) ^ (m + n) * cexp (-π * I * (m : ℂ) ^ 2 * τ - 2 * I * (m : ℂ) * z) *
        jacobiTheta₁ z τ := by
  rw [jacobiTheta₁_eq_neg_jacobiOddTheta hτ, jacobiTheta₁_eq_neg_jacobiOddTheta hτ]
  have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdiv : (z + m * (π * τ) + n * π) / π = z / π + m * τ + n := by
    field_simp [hpi0]
  rw [hdiv, UpperHalfPlane.jacobiOddTheta_add_int_mul_tau_add_int ⟨τ, hτ⟩]
  have hexp : -π * I * (m : ℂ) ^ 2 * τ - 2 * π * I * (m : ℂ) * (z / π) =
      -π * I * (m : ℂ) ^ 2 * τ - 2 * I * (m : ℂ) * z := by
    field_simp [hpi0]
  simp only [hexp]
  ring

private lemma logDeriv_jacobiTheta₁_lattice_shift {τ : ℂ} (hτ : 0 < τ.im) (m n : ℤ) {z : ℂ}
    (hz : jacobiTheta₁ z τ ≠ 0) :
    logDeriv (fun w ↦ jacobiTheta₁ w τ) (z + m * (π * τ) + n * π) =
      logDeriv (fun w ↦ jacobiTheta₁ w τ) z - 2 * I * m := by
  let E : ℂ → ℂ := fun w ↦ (-1 : ℂ) ^ (m + n) *
    cexp (-π * I * (m : ℂ) ^ 2 * τ - 2 * I * (m : ℂ) * w)
  have hE_ne : E z ≠ 0 := mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)
  have hE_deriv : HasDerivAt E (E z * (-2 * I * m)) z := by
    have hlin : HasDerivAt (fun w : ℂ ↦ -π * I * (m : ℂ) ^ 2 * τ - 2 * I * (m : ℂ) * w)
        (-2 * I * m) z := by
      have h1 := ((hasDerivAt_id z).const_mul (2 * I * (m : ℂ))).const_sub
        (-π * I * (m : ℂ) ^ 2 * τ)
      have hfun : (fun x : ℂ ↦ -π * I * (m : ℂ) ^ 2 * τ - 2 * I * (m : ℂ) * id x) =
          fun w ↦ -π * I * (m : ℂ) ^ 2 * τ - 2 * I * (m : ℂ) * w := rfl
      rw [hfun] at h1
      convert h1 using 1
      ring
    have hc := hlin.cexp.const_mul ((-1 : ℂ) ^ (m + n))
    convert hc using 1
    dsimp [E]
    ring
  have hd_lhs : HasDerivAt (fun w : ℂ ↦ jacobiTheta₁ (w + m * (π * τ) + n * π) τ)
      (deriv (fun w ↦ jacobiTheta₁ w τ) (z + m * (π * τ) + n * π)) z := by
    have hlin : HasDerivAt (fun w : ℂ ↦ w + (m : ℂ) * (π * τ) + (n : ℂ) * π) 1 z := by
      have h1 : (fun w : ℂ ↦ w + (m : ℂ) * (π * τ) + (n : ℂ) * π) =
          fun w ↦ w + ((m : ℂ) * (π * τ) + (n : ℂ) * π) := by
        ext w; ring
      rw [h1]
      exact (hasDerivAt_id z).add_const _
    simpa only [Function.comp_def, mul_one] using
      (differentiable_jacobiTheta₁_fst hτ (z + m * (π * τ) + n * π)).hasDerivAt.comp z hlin
  have hd_rhs : HasDerivAt (fun w ↦ E w * jacobiTheta₁ w τ)
      (E z * (-2 * I * m) * jacobiTheta₁ z τ + E z * deriv (fun w ↦ jacobiTheta₁ w τ) z) z :=
    hE_deriv.mul (differentiable_jacobiTheta₁_fst hτ z).hasDerivAt
  have hderiv_eq := hd_lhs.unique (hd_rhs.congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ jacobiTheta₁_lattice_shift hτ m n w))
  rw [logDeriv_apply, hderiv_eq, jacobiTheta₁_lattice_shift hτ m n z]
  change (E z * (-2 * I * ↑m) * jacobiTheta₁ z τ +
      E z * deriv (fun w ↦ jacobiTheta₁ w τ) z) / (E z * jacobiTheta₁ z τ) = _
  rw [logDeriv_apply]
  field_simp [hE_ne, hz]
  ring

private lemma four_term_rhs_periodic_pi {τ : ℂ} (hτ : 0 < τ.im) (y₂ y₃ y₁ : ℂ) :
    (deriv (fun w ↦ jacobiTheta₁ w τ) 0 * jacobiTheta₁ (y₁ + π + y₂) τ *
        jacobiTheta₁ (y₂ + y₃) τ * jacobiTheta₁ (y₁ + π + y₃) τ) /
      (jacobiTheta₁ (y₁ + π) τ * jacobiTheta₁ y₂ τ * jacobiTheta₁ y₃ τ *
        jacobiTheta₁ (y₁ + π + y₂ + y₃) τ) =
    (deriv (fun w ↦ jacobiTheta₁ w τ) 0 * jacobiTheta₁ (y₁ + y₂) τ *
        jacobiTheta₁ (y₂ + y₃) τ * jacobiTheta₁ (y₁ + y₃) τ) /
      (jacobiTheta₁ y₁ τ * jacobiTheta₁ y₂ τ * jacobiTheta₁ y₃ τ *
        jacobiTheta₁ (y₁ + y₂ + y₃) τ) := by
  have h1 : y₁ + π + y₂ = y₁ + y₂ + π := by ring
  have h2 : y₁ + π + y₃ = y₁ + y₃ + π := by ring
  have h3 : y₁ + y₂ + π + y₃ = y₁ + y₂ + y₃ + π := by ring
  rw [h1, h2, h3]
  rw [jacobiTheta₁_add_pi hτ (y₁ + y₂), jacobiTheta₁_add_pi hτ (y₁ + y₃),
    jacobiTheta₁_add_pi hτ y₁, jacobiTheta₁_add_pi hτ (y₁ + y₂ + y₃)]
  ring

private lemma four_term_rhs_periodic_pi_mul_tau {τ : ℂ} (hτ : 0 < τ.im) (y₂ y₃ y₁ : ℂ) :
    (deriv (fun w ↦ jacobiTheta₁ w τ) 0 * jacobiTheta₁ (y₁ + π * τ + y₂) τ *
        jacobiTheta₁ (y₂ + y₃) τ * jacobiTheta₁ (y₁ + π * τ + y₃) τ) /
      (jacobiTheta₁ (y₁ + π * τ) τ * jacobiTheta₁ y₂ τ * jacobiTheta₁ y₃ τ *
        jacobiTheta₁ (y₁ + π * τ + y₂ + y₃) τ) =
    (deriv (fun w ↦ jacobiTheta₁ w τ) 0 * jacobiTheta₁ (y₁ + y₂) τ *
        jacobiTheta₁ (y₂ + y₃) τ * jacobiTheta₁ (y₁ + y₃) τ) /
      (jacobiTheta₁ y₁ τ * jacobiTheta₁ y₂ τ * jacobiTheta₁ y₃ τ *
        jacobiTheta₁ (y₁ + y₂ + y₃) τ) := by
  have h1 : y₁ + π * τ + y₂ = y₁ + y₂ + π * τ := by ring
  have h2 : y₁ + π * τ + y₃ = y₁ + y₃ + π * τ := by ring
  have h3 : y₁ + y₂ + π * τ + y₃ = y₁ + y₂ + y₃ + π * τ := by ring
  rw [h1, h2, h3]
  rw [jacobiTheta₁_add_pi_mul_tau hτ (y₁ + y₂), jacobiTheta₁_add_pi_mul_tau hτ (y₁ + y₃),
    jacobiTheta₁_add_pi_mul_tau hτ y₁, jacobiTheta₁_add_pi_mul_tau hτ (y₁ + y₂ + y₃)]
  set E1 := cexp (-π * I * τ - 2 * I * y₁)
  set E2 := cexp (-π * I * τ - 2 * I * (y₁ + y₂))
  set E3 := cexp (-π * I * τ - 2 * I * (y₁ + y₃))
  set E4 := cexp (-π * I * τ - 2 * I * (y₁ + y₂ + y₃))
  have hE1234 : E2 * E3 = E1 * E4 := by
    dsimp [E1, E2, E3, E4]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have hE1ne : E1 ≠ 0 := Complex.exp_ne_zero _
  have hE4ne : E4 ≠ 0 := Complex.exp_ne_zero _
  calc (deriv (fun w ↦ jacobiTheta₁ w τ) 0 * (-E2 * jacobiTheta₁ (y₁ + y₂) τ) *
          jacobiTheta₁ (y₂ + y₃) τ * (-E3 * jacobiTheta₁ (y₁ + y₃) τ)) /
        ((-E1 * jacobiTheta₁ y₁ τ) * jacobiTheta₁ y₂ τ * jacobiTheta₁ y₃ τ *
          (-E4 * jacobiTheta₁ (y₁ + y₂ + y₃) τ))
      = ((E2 * E3) * (deriv (fun w ↦ jacobiTheta₁ w τ) 0 * jacobiTheta₁ (y₁ + y₂) τ *
          jacobiTheta₁ (y₂ + y₃) τ * jacobiTheta₁ (y₁ + y₃) τ)) /
        ((E1 * E4) * (jacobiTheta₁ y₁ τ * jacobiTheta₁ y₂ τ * jacobiTheta₁ y₃ τ *
          jacobiTheta₁ (y₁ + y₂ + y₃) τ)) := by ring
    _ = (deriv (fun w ↦ jacobiTheta₁ w τ) 0 * jacobiTheta₁ (y₁ + y₂) τ *
          jacobiTheta₁ (y₂ + y₃) τ * jacobiTheta₁ (y₁ + y₃) τ) /
        (jacobiTheta₁ y₁ τ * jacobiTheta₁ y₂ τ * jacobiTheta₁ y₃ τ *
          jacobiTheta₁ (y₁ + y₂ + y₃) τ) := by
          rw [hE1234, mul_div_mul_left _ _ (mul_ne_zero hE1ne hE4ne)]

private lemma four_term_case_y23_zero {τ : ℂ} (hτ : 0 < τ.im) {y₁ y₂ y₃ : ℂ}
    (hy₁ : jacobiTheta₁ y₁ τ ≠ 0) (hy₂ : jacobiTheta₁ y₂ τ ≠ 0)
    (h23 : jacobiTheta₁ (y₂ + y₃) τ = 0) :
    logDeriv (fun w ↦ jacobiTheta₁ w τ) y₁ + logDeriv (fun w ↦ jacobiTheta₁ w τ) y₂ +
      logDeriv (fun w ↦ jacobiTheta₁ w τ) y₃ -
      logDeriv (fun w ↦ jacobiTheta₁ w τ) (y₁ + y₂ + y₃) =
      deriv (fun w ↦ jacobiTheta₁ w τ) 0 * jacobiTheta₁ (y₁ + y₂) τ *
        jacobiTheta₁ (y₂ + y₃) τ * jacobiTheta₁ (y₁ + y₃) τ /
      (jacobiTheta₁ y₁ τ * jacobiTheta₁ y₂ τ * jacobiTheta₁ y₃ τ *
        jacobiTheta₁ (y₁ + y₂ + y₃) τ) := by
  rw [h23, mul_zero, zero_mul, zero_div]
  have hmem : y₂ + y₃ ∈ (piScaleLattice hτ).lattice :=
    (jacobiTheta₁_eq_zero_iff_mem_piScaleLattice hτ (y₂ + y₃)).mp h23
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [piScaleLattice, PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, UpperHalfPlane.periodPair_ω₁,
    UpperHalfPlane.periodPair_ω₂, Units.val_mk0, mul_one] at hmn
  have hshift1 : y₁ + y₂ + y₃ = y₁ + m * (π * τ) + n * π := by
    linear_combination -hmn
  have hlog1 : logDeriv (fun w ↦ jacobiTheta₁ w τ) (y₁ + y₂ + y₃) =
      logDeriv (fun w ↦ jacobiTheta₁ w τ) y₁ - 2 * I * m := by
    rw [hshift1]
    exact logDeriv_jacobiTheta₁_lattice_shift hτ m n hy₁
  have hshift2 : y₃ = -y₂ + m * (π * τ) + n * π := by
    linear_combination -hmn
  have hne_neg : jacobiTheta₁ (-y₂) τ ≠ 0 := by
    rwa [jacobiTheta₁_neg, neg_ne_zero]
  have hlog3 : logDeriv (fun w ↦ jacobiTheta₁ w τ) y₃ =
      -logDeriv (fun w ↦ jacobiTheta₁ w τ) y₂ - 2 * I * m := by
    rw [hshift2, logDeriv_jacobiTheta₁_lattice_shift hτ m n hne_neg, logDeriv_jacobiTheta₁_neg hτ]
  rw [hlog1, hlog3]
  ring

/-- **Jacobi--Weierstrass 4-term logarithmic-derivative addition formula**:
for $\mathrm{Im}\,\tau > 0$ and $y_1, y_2, y_3 \in \mathbb{C}$ such that
$\theta_1(y_1 \mid \tau), \theta_1(y_2 \mid \tau), \theta_1(y_3 \mid \tau),
  \theta_1(y_1 + y_2 + y_3 \mid \tau) \neq 0$,
$\frac{\theta_1'}{\theta_1}(y_1) + \frac{\theta_1'}{\theta_1}(y_2) +
  \frac{\theta_1'}{\theta_1}(y_3) - \frac{\theta_1'}{\theta_1}(y_1 + y_2 + y_3) =
  \frac{\theta_1'(0)\,\theta_1(y_1 + y_2)\,\theta_1(y_2 + y_3)\,\theta_1(y_1 + y_3)}
    {\theta_1(y_1)\,\theta_1(y_2)\,\theta_1(y_3)\,\theta_1(y_1 + y_2 + y_3)}$. -/
theorem logDeriv_jacobiTheta₁_four_term {τ : ℂ} (hτ : 0 < τ.im) {y₁ y₂ y₃ : ℂ}
    (hy₁ : jacobiTheta₁ y₁ τ ≠ 0) (hy₂ : jacobiTheta₁ y₂ τ ≠ 0) (hy₃ : jacobiTheta₁ y₃ τ ≠ 0)
    (hy₁₂₃ : jacobiTheta₁ (y₁ + y₂ + y₃) τ ≠ 0) :
    logDeriv (fun w ↦ jacobiTheta₁ w τ) y₁ + logDeriv (fun w ↦ jacobiTheta₁ w τ) y₂ +
      logDeriv (fun w ↦ jacobiTheta₁ w τ) y₃ -
      logDeriv (fun w ↦ jacobiTheta₁ w τ) (y₁ + y₂ + y₃) =
      deriv (fun w ↦ jacobiTheta₁ w τ) 0 * jacobiTheta₁ (y₁ + y₂) τ *
        jacobiTheta₁ (y₂ + y₃) τ * jacobiTheta₁ (y₁ + y₃) τ /
      (jacobiTheta₁ y₁ τ * jacobiTheta₁ y₂ τ * jacobiTheta₁ y₃ τ *
        jacobiTheta₁ (y₁ + y₂ + y₃) τ) := by
  classical
  by_cases h23 : jacobiTheta₁ (y₂ + y₃) τ = 0
  · exact four_term_case_y23_zero hτ hy₁ hy₂ h23
  set L : PeriodPair := piScaleLattice hτ
  let θ : ℂ → ℂ := fun w ↦ jacobiTheta₁ w τ
  have hθ_diff : Differentiable ℂ θ := differentiable_jacobiTheta₁_fst hτ
  have hθ_an : ∀ w : ℂ, AnalyticAt ℂ θ w := fun w ↦ hθ_diff.analyticAt w
  have hθ'_zero : deriv θ 0 ≠ 0 := deriv_jacobiTheta₁_zero_ne_zero hτ
  have hθ_zero : θ 0 = 0 := jacobiTheta₁_zero τ
  have hL_iff : ∀ w : ℂ, θ w = 0 ↔ w ∈ L.lattice := jacobiTheta₁_eq_zero_iff_mem_piScaleLattice hτ
  have h23_notMem : -(y₂ + y₃) ∉ L.lattice := by
    intro hmem
    apply h23
    have h0 : θ (-(y₂ + y₃)) = 0 := (hL_iff _).mpr hmem
    rwa [show θ (-(y₂ + y₃)) = jacobiTheta₁ (-(y₂ + y₃)) τ from rfl,
      jacobiTheta₁_neg, neg_eq_zero] at h0
  let Cconst : ℂ := logDeriv θ y₂ + logDeriv θ y₃
  let Dconst : ℂ := deriv θ 0 * θ (y₂ + y₃) / (θ y₂ * θ y₃)
  let F : ℂ → ℂ := fun z ↦
    logDeriv θ z + Cconst - logDeriv θ (z + y₂ + y₃) -
      Dconst * θ (z + y₂) * θ (z + y₃) / (θ z * θ (z + y₂ + y₃))
  have hF_eq : ∀ z : ℂ, θ z ≠ 0 → θ (z + y₂ + y₃) ≠ 0 →
      F z = (logDeriv θ z + logDeriv θ y₂ + logDeriv θ y₃ - logDeriv θ (z + y₂ + y₃)) -
        deriv θ 0 * θ (z + y₂) * θ (y₂ + y₃) * θ (z + y₃) /
          (θ z * θ y₂ * θ y₃ * θ (z + y₂ + y₃)) := by
    intro z _ _
    dsimp [F, Cconst, Dconst]
    field_simp [hy₂, hy₃]
    ring
  have hF_diff_off : ∀ z : ℂ, z ∉ L.lattice → z + y₂ + y₃ ∉ L.lattice →
      DifferentiableAt ℂ F z := by
    intro z hz1 hz2
    have hθz : θ z ≠ 0 := mt (hL_iff z).mp hz1
    have hθz23 : θ (z + y₂ + y₃) ≠ 0 := mt (hL_iff (z + y₂ + y₃)).mp hz2
    have h1 : DifferentiableAt ℂ (logDeriv θ) z :=
      ((hθ_an z).deriv.differentiableAt).div (hθ_diff z) hθz
    have h2 : DifferentiableAt ℂ (fun w ↦ logDeriv θ (w + y₂ + y₃)) z := by
      have ha : AnalyticAt ℂ (fun w ↦ deriv θ w / θ w) (z + y₂ + y₃) :=
        ((hθ_an (z + y₂ + y₃)).deriv).div (hθ_an (z + y₂ + y₃)) hθz23
      exact ha.differentiableAt.comp z (by fun_prop)
    have hnum : DifferentiableAt ℂ (fun w ↦ Dconst * θ (w + y₂) * θ (w + y₃)) z :=
      ((differentiableAt_const _).mul ((hθ_diff _).comp z (by fun_prop))).mul
        ((hθ_diff _).comp z (by fun_prop))
    have hden : DifferentiableAt ℂ (fun w ↦ θ w * θ (w + y₂ + y₃)) z :=
      (hθ_diff z).mul ((hθ_diff _).comp z (by fun_prop))
    exact ((h1.add_const Cconst).sub h2).sub (hnum.div hden (mul_ne_zero hθz hθz23))
  have hF_rem0 : ∃ c₀ : ℂ, DifferentiableAt ℂ (fun w ↦ if w = 0 then c₀ else F w) 0 := by
    let g : ℂ → ℂ := dslope θ 0
    have hg_an : AnalyticAt ℂ g 0 := (hθ_an 0).dslope 0
    have hg0 : g 0 ≠ 0 := by simpa [g] using hθ'_zero
    have hfac : ∀ w : ℂ, θ w = w * g w := fun w ↦ by
      simpa [g, hθ_zero] using (sub_smul_dslope θ 0 w).symm
    have hderiv_fac : ∀ w : ℂ, deriv θ w = g w + w * deriv g w := fun w ↦ by
      have hg_diff : Differentiable ℂ g := fun u ↦ ((hθ_an u).dslope 0).differentiableAt
      have hd' : HasDerivAt (fun u ↦ u * g u) (1 * g w + w * deriv g w) w :=
        (hasDerivAt_id w).mul (hg_diff w).hasDerivAt
      rw [one_mul] at hd'
      exact (hθ_diff w).hasDerivAt.unique (hd'.congr_of_eventuallyEq (Eventually.of_forall hfac))
    let N : ℂ → ℂ := fun w ↦
      1 + w * (deriv g w / g w + Cconst - logDeriv θ (w + y₂ + y₃)) -
        Dconst * θ (w + y₂) * θ (w + y₃) / (g w * θ (w + y₂ + y₃))
    have hθ23_0 : θ (0 + y₂ + y₃) ≠ 0 := by simpa [zero_add] using h23
    have hN_an : AnalyticAt ℂ N 0 := by
      have hg_an_all : AnalyticAt ℂ g 0 := hg_an
      have h1 : AnalyticAt ℂ (fun w ↦ deriv g w / g w) 0 := hg_an_all.deriv.div hg_an_all hg0
      have h2 : AnalyticAt ℂ (fun w ↦ logDeriv θ (w + y₂ + y₃)) 0 := by
        have ha : AnalyticAt ℂ (fun u ↦ deriv θ u / θ u) (0 + y₂ + y₃) :=
          ((hθ_an (0 + y₂ + y₃)).deriv).div (hθ_an (0 + y₂ + y₃)) hθ23_0
        exact ha.comp_of_eq (analyticAt_id.add analyticAt_const |>.add analyticAt_const) rfl
      have hnum : AnalyticAt ℂ (fun w ↦ Dconst * θ (w + y₂) * θ (w + y₃)) 0 :=
        ((analyticAt_const.mul ((hθ_an _).comp_of_eq (analyticAt_id.add analyticAt_const) rfl)).mul
          ((hθ_an _).comp_of_eq (analyticAt_id.add analyticAt_const) rfl))
      have hden : AnalyticAt ℂ (fun w ↦ g w * θ (w + y₂ + y₃)) 0 :=
        hg_an_all.mul ((hθ_an _).comp_of_eq
          ((analyticAt_id.add analyticAt_const).add analyticAt_const) rfl)
      exact (analyticAt_const.add (analyticAt_id.mul ((h1.add analyticAt_const).sub h2))).sub
        (hnum.div hden (mul_ne_zero hg0 hθ23_0))
    have hN0 : N 0 = 0 := by
      simp only [N, zero_mul, add_zero, zero_add]
      have hg0' : g 0 = deriv θ 0 := dslope_same θ 0
      rw [hg0']
      dsimp [Dconst]
      have hne_23 : θ (y₂ + y₃) ≠ 0 := h23
      have hmul_num : deriv θ 0 * θ (y₂ + y₃) / (θ y₂ * θ y₃) * θ y₂ * θ y₃ =
          deriv θ 0 * θ (y₂ + y₃) := by
        rw [mul_assoc (deriv θ 0 * θ (y₂ + y₃) / (θ y₂ * θ y₃)),
          div_mul_cancel₀ _ (mul_ne_zero hy₂ hy₃)]
      rw [hmul_num, div_self (mul_ne_zero hθ'_zero hne_23), sub_self]
    let Q : ℂ → ℂ := dslope N 0
    have hQ_diff : DifferentiableAt ℂ Q 0 := (hN_an.dslope 0).differentiableAt
    refine ⟨Q 0, hQ_diff.congr_of_eventuallyEq ?_⟩
    filter_upwards [(hg_an.continuousAt.eventually_ne hg0),
      (((hθ_diff.continuous.comp (continuous_id.add continuous_const |>.add
        continuous_const)).continuousAt.eventually_ne hθ23_0))] with w hgw hθw23
    by_cases hw : w = 0
    · subst hw; simp
    · simp only [hw, ↓reduceIte]
      have hQeq : Q w = N w / w := by
        dsimp [Q]
        rw [dslope_of_ne _ hw, slope_def_field, hN0, sub_zero, sub_zero, div_eq_inv_mul]
      rw [hQeq]
      dsimp [F, N]
      rw [logDeriv_apply, hderiv_fac w, hfac w]
      have hdiv1 : (1 + w * (deriv g w / g w + Cconst - logDeriv θ (w + y₂ + y₃)) -
          Dconst * θ (w + y₂) * θ (w + y₃) / (g w * θ (w + y₂ + y₃))) / w =
          1 / w + (deriv g w / g w + Cconst - logDeriv θ (w + y₂ + y₃)) -
          Dconst * θ (w + y₂) * θ (w + y₃) / (w * g w * θ (w + y₂ + y₃)) := by
        field_simp [hw]
      have hdiv2 : (g w + w * deriv g w) / (w * g w) = 1 / w + deriv g w / g w := by
        field_simp [hw, hgw]
      rw [hdiv1, hdiv2]
      have hden_eq : w * g w * θ (w + y₂ + y₃) = θ w * θ (w + y₂ + y₃) := by
        rw [← hfac w]
      rw [hden_eq]
      ring
  set z₀ : ℂ := -(y₂ + y₃)
  have hθ_z0 : θ z₀ ≠ 0 := mt (hL_iff z₀).mp h23_notMem
  have hF_rem_z0 : ∃ c₁ : ℂ, DifferentiableAt ℂ (fun w ↦ if w = z₀ then c₁ else F w) z₀ := by
    let g : ℂ → ℂ := dslope θ 0
    have hg_diff : Differentiable ℂ g := fun u ↦ ((hθ_an u).dslope 0).differentiableAt
    have hg0 : g 0 ≠ 0 := by simpa [g] using hθ'_zero
    have hfac : ∀ u : ℂ, θ u = u * g u := fun u ↦ by
      simpa [g, hθ_zero] using (sub_smul_dslope θ 0 u).symm
    have hderiv_fac : ∀ u : ℂ, deriv θ u = g u + u * deriv g u := fun u ↦ by
      have hd : HasDerivAt (fun t ↦ t * g t) (1 * g u + u * deriv g u) u :=
        (hasDerivAt_id u).mul (hg_diff u).hasDerivAt
      rw [one_mul] at hd
      exact (hθ_diff u).hasDerivAt.unique (hd.congr_of_eventuallyEq (Eventually.of_forall hfac))
    let M : ℂ → ℂ := fun w ↦
      (w - z₀) * (logDeriv θ w + Cconst) - 1 - (w - z₀) * (deriv g (w - z₀) / g (w - z₀)) -
        Dconst * θ (w + y₂) * θ (w + y₃) / (θ w * g (w - z₀))
    have hM_an : AnalyticAt ℂ M z₀ := by
      have hg_an0 : AnalyticAt ℂ g 0 := (hθ_an 0).dslope 0
      have hg_comp : AnalyticAt ℂ (fun w ↦ g (w - z₀)) z₀ :=
        hg_an0.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self z₀)
      have hdg_comp : AnalyticAt ℂ (fun w ↦ deriv g (w - z₀)) z₀ :=
        hg_an0.deriv.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self z₀)
      have h1 : AnalyticAt ℂ (fun w ↦ logDeriv θ w) z₀ := (hθ_an z₀).deriv.div (hθ_an z₀) hθ_z0
      have h2 : AnalyticAt ℂ (fun w ↦ deriv g (w - z₀) / g (w - z₀)) z₀ :=
        hdg_comp.div hg_comp (by simpa [sub_self] using hg0)
      have hnum : AnalyticAt ℂ (fun w ↦ Dconst * θ (w + y₂) * θ (w + y₃)) z₀ :=
        ((analyticAt_const.mul ((hθ_an _).comp_of_eq (analyticAt_id.add analyticAt_const) rfl)).mul
          ((hθ_an _).comp_of_eq (analyticAt_id.add analyticAt_const) rfl))
      have hden : AnalyticAt ℂ (fun w ↦ θ w * g (w - z₀)) z₀ :=
        (hθ_an z₀).mul hg_comp
      have hden_ne : θ z₀ * g (z₀ - z₀) ≠ 0 := by simpa [sub_self] using mul_ne_zero hθ_z0 hg0
      exact ((((analyticAt_id.sub analyticAt_const).mul (h1.add analyticAt_const)).sub
        analyticAt_const).sub ((analyticAt_id.sub analyticAt_const).mul h2)).sub
        (hnum.div hden hden_ne)
    have hM_zero : M z₀ = 0 := by
      simp only [M, sub_self, zero_mul, zero_sub]
      have hg0' : g 0 = deriv θ 0 := dslope_same θ 0
      have hz0_y2 : z₀ + y₂ = -y₃ := by dsimp [z₀]; ring
      have hz0_y3 : z₀ + y₃ = -y₂ := by dsimp [z₀]; ring
      have hz0_23 : z₀ = -(y₂ + y₃) := rfl
      rw [hg0', hz0_y2, hz0_y3, hz0_23]
      have hθneg3 : θ (-y₃) = -θ y₃ := jacobiTheta₁_neg y₃ τ
      have hθneg2 : θ (-y₂) = -θ y₂ := jacobiTheta₁_neg y₂ τ
      have hθneg23 : θ (-(y₂ + y₃)) = -θ (y₂ + y₃) := jacobiTheta₁_neg (y₂ + y₃) τ
      rw [hθneg3, hθneg2, hθneg23]
      dsimp [Dconst]
      have hmul_num : deriv θ 0 * θ (y₂ + y₃) / (θ y₂ * θ y₃) * (-θ y₃) * (-θ y₂) =
          deriv θ 0 * θ (y₂ + y₃) := by
        have hswap : deriv θ 0 * θ (y₂ + y₃) / (θ y₂ * θ y₃) * (-θ y₃) * (-θ y₂) =
            deriv θ 0 * θ (y₂ + y₃) / (θ y₂ * θ y₃) * (θ y₂ * θ y₃) := by ring
        rw [hswap, div_mul_cancel₀ _ (mul_ne_zero hy₂ hy₃)]
      have hmul_den : -θ (y₂ + y₃) * deriv θ 0 = -(deriv θ 0 * θ (y₂ + y₃)) := by ring
      rw [hmul_num, hmul_den, div_neg, div_self (mul_ne_zero hθ'_zero h23)]
      ring
    let Q₁ : ℂ → ℂ := dslope M z₀
    have hQ₁_diff : DifferentiableAt ℂ Q₁ z₀ := (hM_an.dslope z₀).differentiableAt
    refine ⟨Q₁ z₀, hQ₁_diff.congr_of_eventuallyEq ?_⟩
    have hg_ev : ∀ᶠ w in 𝓝 z₀, g (w - z₀) ≠ 0 := by
      have hc : ContinuousAt (fun w : ℂ ↦ g (w - z₀)) z₀ :=
        (hg_diff.continuous.comp (continuous_id.sub continuous_const)).continuousAt
      exact hc.eventually_ne (by simpa [sub_self] using hg0)
    have hθ_ev : ∀ᶠ w in 𝓝 z₀, θ w ≠ 0 :=
      (hθ_diff.continuous.continuousAt.eventually_ne hθ_z0)
    filter_upwards [hg_ev, hθ_ev] with w hgw hθw
    by_cases hw : w = z₀
    · subst hw; simp
    · simp only [hw, ↓reduceIte]
      have hwz : w - z₀ ≠ 0 := sub_ne_zero.mpr hw
      have hw_add : w + y₂ + y₃ = w - z₀ := by dsimp [z₀]; ring
      have hQeq : Q₁ w = M w / (w - z₀) := by
        dsimp [Q₁]
        rw [dslope_of_ne _ hw, slope_def_field, hM_zero, sub_zero, div_eq_inv_mul]
      rw [hQeq]
      dsimp [F, M]
      rw [hw_add, logDeriv_apply (f := θ) (w - z₀), hderiv_fac (w - z₀), hfac (w - z₀)]
      have hdiv1 : ((w - z₀) * (logDeriv θ w + Cconst) - 1 -
            (w - z₀) * (deriv g (w - z₀) / g (w - z₀)) -
            Dconst * θ (w + y₂) * θ (w + y₃) / (θ w * g (w - z₀))) / (w - z₀) =
          (logDeriv θ w + Cconst) - 1 / (w - z₀) - (deriv g (w - z₀) / g (w - z₀)) -
            Dconst * θ (w + y₂) * θ (w + y₃) / (θ w * ((w - z₀) * g (w - z₀))) := by
        field_simp [hwz]
      have hdiv2 : (g (w - z₀) + (w - z₀) * deriv g (w - z₀)) / ((w - z₀) * g (w - z₀)) =
          1 / (w - z₀) + deriv g (w - z₀) / g (w - z₀) := by
        field_simp [hwz, hgw]
      rw [hdiv1, hdiv2]
      have hden_eq : θ w * ((w - z₀) * g (w - z₀)) = θ w * θ (w - z₀) := by
        rw [← hfac (w - z₀)]
      rw [hden_eq]
      ring
  obtain ⟨c₀, hc₀⟩ := hF_rem0
  obtain ⟨c₁, hc₁⟩ := hF_rem_z0
  let H : ℂ → ℂ := fun z ↦
    if z ∈ L.lattice then c₀
    else if z - z₀ ∈ L.lattice then c₁
    else F z
  have hF_per_pi : ∀ z : ℂ, z ∉ L.lattice → z - z₀ ∉ L.lattice → F (z + π) = F z := by
    intro z hz1 hz2
    have hθz : θ z ≠ 0 := mt (hL_iff z).mp hz1
    have hθz23 : θ (z + y₂ + y₃) ≠ 0 := by
      apply mt (hL_iff _).mp
      rwa [show z + y₂ + y₃ = z - z₀ by dsimp [z₀]; ring]
    have hθzp : θ (z + π) ≠ 0 := by
      rw [show θ (z + π) = jacobiTheta₁ (z + π) τ from rfl, jacobiTheta₁_add_pi hτ]
      exact neg_ne_zero.mpr hθz
    have hθzp23 : θ (z + π + y₂ + y₃) ≠ 0 := by
      rw [show z + π + y₂ + y₃ = (z + y₂ + y₃) + π by ring]
      change jacobiTheta₁ ((z + y₂ + y₃) + π) τ ≠ 0
      rw [jacobiTheta₁_add_pi hτ]
      exact neg_ne_zero.mpr hθz23
    rw [hF_eq (z + π) hθzp hθzp23, hF_eq z hθz hθz23,
      show z + π + y₂ + y₃ = (z + y₂ + y₃) + π by ring,
      logDeriv_jacobiTheta₁_add_pi hτ, logDeriv_jacobiTheta₁_add_pi hτ,
      show z + π + y₂ = z + y₂ + π by ring, show z + π + y₃ = z + y₃ + π by ring]
    have hper_rhs := four_term_rhs_periodic_pi hτ y₂ y₃ z
    dsimp [θ]
    rw [show z + y₂ + π = z + π + y₂ by ring, show z + y₃ + π = z + π + y₃ by ring,
      show z + y₂ + y₃ + π = z + π + y₂ + y₃ by ring, hper_rhs]
  have hF_per_pitau : ∀ z : ℂ, z ∉ L.lattice → z - z₀ ∉ L.lattice → F (z + π * τ) = F z := by
    intro z hz1 hz2
    have hθz : θ z ≠ 0 := mt (hL_iff z).mp hz1
    have hθz23 : θ (z + y₂ + y₃) ≠ 0 := by
      apply mt (hL_iff _).mp
      rwa [show z + y₂ + y₃ = z - z₀ by dsimp [z₀]; ring]
    have hθzt : θ (z + π * τ) ≠ 0 := by
      rw [show θ (z + π * τ) = jacobiTheta₁ (z + π * τ) τ from rfl,
        jacobiTheta₁_add_pi_mul_tau hτ]
      exact mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) hθz
    have hθzt23 : θ (z + π * τ + y₂ + y₃) ≠ 0 := by
      rw [show z + π * τ + y₂ + y₃ = (z + y₂ + y₃) + π * τ by ring]
      change jacobiTheta₁ ((z + y₂ + y₃) + π * τ) τ ≠ 0
      rw [jacobiTheta₁_add_pi_mul_tau hτ]
      exact mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) hθz23
    rw [hF_eq (z + π * τ) hθzt hθzt23, hF_eq z hθz hθz23,
      show z + π * τ + y₂ + y₃ = (z + y₂ + y₃) + π * τ by ring,
      logDeriv_jacobiTheta₁_add_pi_mul_tau hτ hθz,
      logDeriv_jacobiTheta₁_add_pi_mul_tau hτ hθz23]
    have hper_rhs := four_term_rhs_periodic_pi_mul_tau hτ y₂ y₃ z
    rw [show z + π * τ + y₂ + y₃ = (z + y₂ + y₃) + π * τ by ring] at hper_rhs
    have hlhs_sub :
        (logDeriv θ z - 2 * I + logDeriv θ y₂ + logDeriv θ y₃ -
          (logDeriv θ (z + y₂ + y₃) - 2 * I)) =
        (logDeriv θ z + logDeriv θ y₂ + logDeriv θ y₃ - logDeriv θ (z + y₂ + y₃)) := by ring
    dsimp [θ] at hper_rhs ⊢
    rw [hlhs_sub, hper_rhs]
  have hH_per_pi : Function.Periodic H π := fun z ↦ by
    have hmem : (π : ℂ) ∈ L.lattice := pi_mem_piScaleLattice hτ
    have hsub : z + π - z₀ = (z - z₀) + π := by ring
    by_cases hz1 : z ∈ L.lattice
    · simp [H, hz1, L.lattice.add_mem hz1 hmem]
    · have hz1p : z + π ∉ L.lattice := fun h ↦ hz1 ((L.lattice.add_mem_iff_left hmem).mp h)
      by_cases hz2 : z - z₀ ∈ L.lattice
      · have hz2p : z + π - z₀ ∈ L.lattice := by rw [hsub]; exact L.lattice.add_mem hz2 hmem
        simp [H, hz1, hz1p, hz2, hz2p]
      · have hz2p : z + π - z₀ ∉ L.lattice := fun h ↦ by
          rw [hsub] at h
          exact hz2 ((L.lattice.add_mem_iff_left hmem).mp h)
        simp [H, hz1, hz1p, hz2, hz2p, hF_per_pi z hz1 hz2]
  have hH_per_pitau : Function.Periodic H (π * τ) := fun z ↦ by
    have hmem : π * τ ∈ L.lattice := pi_mul_tau_mem_piScaleLattice hτ
    have hsub : z + π * τ - z₀ = (z - z₀) + π * τ := by ring
    by_cases hz1 : z ∈ L.lattice
    · simp [H, hz1, L.lattice.add_mem hz1 hmem]
    · have hz1t : z + π * τ ∉ L.lattice := fun h ↦ hz1 ((L.lattice.add_mem_iff_left hmem).mp h)
      by_cases hz2 : z - z₀ ∈ L.lattice
      · have hz2t : z + π * τ - z₀ ∈ L.lattice := by rw [hsub]; exact L.lattice.add_mem hz2 hmem
        simp [H, hz1, hz1t, hz2, hz2t]
      · have hz2t : z + π * τ - z₀ ∉ L.lattice := fun h ↦ by
          rw [hsub] at h
          exact hz2 ((L.lattice.add_mem_iff_left hmem).mp h)
        simp [H, hz1, hz1t, hz2, hz2t, hF_per_pitau z hz1 hz2]
  have hH_per : ∀ w ∈ L.lattice, Function.Periodic H w := by
    intro w hw
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    simp only [L, piScaleLattice, PeriodPair.smul_ω₁, PeriodPair.smul_ω₂,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, Units.val_mk0, mul_one]
    exact hH_per_pitau.int_mul_add_int_mul hH_per_pi m n
  have hH_diff0 : DifferentiableAt ℂ H 0 := by
    refine hc₀.congr_of_eventuallyEq ?_
    have hev1 := L.compl_lattice_sdiff_singleton_mem_nhds 0
    have hev3 : {w : ℂ | w - z₀ ∉ L.lattice} ∈ 𝓝 (0 : ℂ) := by
      have hcont : Continuous fun w : ℂ ↦ w - z₀ := continuous_id.sub continuous_const
      have hneg_notMem : (0 : ℂ) - z₀ ∉ L.lattice := by
        simpa [zero_sub, z₀] using L.lattice.neg_mem_iff.not.mpr h23_notMem
      exact hcont.continuousAt.preimage_mem_nhds
        (L.isClosed_lattice.isOpen_compl.mem_nhds hneg_notMem)
    filter_upwards [hev1, hev3] with w hw1 hw2
    by_cases hw0 : w = 0
    · subst hw0; simp [H, L.lattice.zero_mem]
    · have hwL : w ∉ L.lattice := fun h ↦ hw1 ⟨h, hw0⟩
      simp [H, hw0, hwL, show w - z₀ ∉ L.lattice from hw2]
  have hH_diff_off : ∀ x ∉ L.lattice, DifferentiableAt ℂ H x := by
    intro x hx
    by_cases hx2 : x - z₀ ∈ L.lattice
    · set l : ℂ := x - z₀
      have hl_mem : l ∈ L.lattice := hx2
      have hcomp : H = fun w ↦ H (w - l) := funext fun w ↦ by
        rw [← hH_per l hl_mem (w - l), sub_add_cancel]
      have hHz0 : DifferentiableAt ℂ H z₀ := by
        refine hc₁.congr_of_eventuallyEq ?_
        have hev1 : {w : ℂ | w ∉ L.lattice} ∈ 𝓝 z₀ :=
          L.isClosed_lattice.isOpen_compl.mem_nhds h23_notMem
        have hev2 : {w : ℂ | w - z₀ ∉ (L.lattice : Set ℂ) \ {0}} ∈ 𝓝 z₀ := by
          have hcont : Continuous fun w : ℂ ↦ w - z₀ := continuous_id.sub continuous_const
          have hnhds : ((L.lattice : Set ℂ) \ {0})ᶜ ∈ 𝓝 (z₀ - z₀) := by
            rw [sub_self]
            exact L.compl_lattice_sdiff_singleton_mem_nhds 0
          exact hcont.continuousAt.preimage_mem_nhds hnhds
        filter_upwards [hev1, hev2] with w hw1 hw2
        by_cases hwz : w = z₀
        · subst hwz; simp [H, show z₀ ∉ L.lattice from hw1, L.lattice.zero_mem]
        · have hwzL : w - z₀ ∉ L.lattice := fun h ↦ hw2 ⟨h, sub_ne_zero.mpr hwz⟩
          simp [H, hwz, show w ∉ L.lattice from hw1, hwzL]
      rw [hcomp]
      have hx_sub : x - l = z₀ := by dsimp [l]; ring
      exact differentiableAt_comp_sub_const.mpr (by rwa [hx_sub])
    · refine (hF_diff_off x hx
        (by rwa [show x + y₂ + y₃ = x - z₀ by dsimp [z₀]; ring])).congr_of_eventuallyEq ?_
      have hev1 := L.isClosed_lattice.isOpen_compl.mem_nhds hx
      have hev2 : {w : ℂ | w - z₀ ∉ L.lattice} ∈ 𝓝 x :=
        (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
          (L.isClosed_lattice.isOpen_compl.mem_nhds hx2)
      filter_upwards [hev1, hev2] with w hw1 hw2
      simp [H, show w ∉ L.lattice from hw1, show w - z₀ ∉ L.lattice from hw2]
  have hH_diff : Differentiable ℂ H := L.differentiable_of_periodic hH_per hH_diff0 hH_diff_off
  have hH_const : ∀ z : ℂ, H z = H (-y₂) := fun z ↦
    hH_diff.apply_eq_apply_of_bounded
      (IsZLattice.isCompact_range_of_periodic L.lattice H hH_diff.continuous
        fun y w hw ↦ hH_per w hw y).isBounded z (-y₂)
  have hneg2_notMem : -y₂ ∉ L.lattice := by
    intro hmem
    apply hy₂
    rw [← neg_neg y₂, jacobiTheta₁_neg, neg_eq_zero]
    exact (hL_iff (-y₂)).mpr hmem
  have hneg2_sub_notMem : -y₂ - z₀ ∉ L.lattice := by
    rw [show -y₂ - z₀ = y₃ by dsimp [z₀]; ring]
    exact mt (hL_iff y₃).mpr hy₃
  have hH_neg2 : H (-y₂) = 0 := by
    simp only [H, hneg2_notMem, ↓reduceIte, hneg2_sub_notMem]
    have hθ_neg2 : θ (-y₂) ≠ 0 := mt (hL_iff (-y₂)).mp hneg2_notMem
    have hθ_neg2_23 : θ (-y₂ + y₂ + y₃) ≠ 0 := by simpa [neg_add_cancel_comm] using hy₃
    rw [hF_eq (-y₂) hθ_neg2 hθ_neg2_23]
    have hlog_neg2 : logDeriv θ (-y₂) = -logDeriv θ y₂ := logDeriv_jacobiTheta₁_neg hτ y₂
    have hθ_0 : θ (-y₂ + y₂) = 0 := by simp [θ]
    rw [show -y₂ + y₂ + y₃ = y₃ by ring, hlog_neg2, hθ_0]
    ring
  have hy1_notMem : y₁ ∉ L.lattice := mt (hL_iff y₁).mpr hy₁
  have hy1_sub_notMem : y₁ - z₀ ∉ L.lattice := by
    rw [show y₁ - z₀ = y₁ + y₂ + y₃ by dsimp [z₀]; ring]
    exact mt (hL_iff _).mpr hy₁₂₃
  have hval := hH_const y₁
  rw [hH_neg2] at hval
  simp only [H, hy1_notMem, ↓reduceIte, hy1_sub_notMem] at hval
  rw [hF_eq y₁ hy₁ hy₁₂₃] at hval
  exact sub_eq_zero.mp hval

end
