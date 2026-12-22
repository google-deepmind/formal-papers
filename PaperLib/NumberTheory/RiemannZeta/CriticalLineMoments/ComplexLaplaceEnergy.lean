/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.CriticalLineMoments.Defs

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Complex Laplace Transform Energy Estimate for the Zeta Second-Moment Remainder

This module defines the complex Laplace transform `PaperLib.RiemannZeta.zetaRemainderLaplace` of
the critical-line second-moment remainder
$E(t) = \int_0^t \lvert \zeta(1/2 + iu) \rvert^2\,du - H(t)$,
proves an unconditional Gaussian-smoothed Plancherel energy inequality against
$\int_0^\infty E(t)^2 e^{-2\delta t}\,dt$, and establishes $o(\delta^{-3/2})$ energy bounds
as $\delta \to 0^+$ under the hypothesis $E(T) = o(T^{1/4})$, under standard Lean axioms.

## Main definitions

- `PaperLib.RiemannZeta.zetaRemainderLaplace`: the complex Laplace transform
  $\int_0^\infty E(t) e^{-(\delta + i\alpha) t}\,dt$.

## Main results

- `PaperLib.RiemannZeta.integrableOn_zetaMeanSq_mul_cexp`: integrability of
  $I_2(t) e^{-zt}$ on $(0, \infty)$ for $\mathrm{Re}(z) > 0$.
- `PaperLib.RiemannZeta.integrableOn_hardyLittlewoodMain_mul_cexp`: integrability of
  $H(t) e^{-zt}$ on $(0, \infty)$ for $\mathrm{Re}(z) > 0$.
- `PaperLib.RiemannZeta.zetaRemainderLaplace_eq_sub`: splitting of `zetaRemainderLaplace` into
  the Laplace transforms of `zetaMeanSq` and `hardyLittlewoodMain` for `δ > 0`.
- `PaperLib.RiemannZeta.continuous_zetaRemainderLaplace`: continuity of `zetaRemainderLaplace δ`
  for `δ > 0`.
- `PaperLib.RiemannZeta.integrableOn_zetaRemainder_sq_mul_exp`: unconditional integrability of
  $E(t)^2 e^{-2\delta t}$ on $(0, \infty)$ for `δ > 0`.
- `PaperLib.RiemannZeta.integral_zetaRemainder_sq_mul_exp_isLittleO`: the $o(\delta^{-3/2})$ bound
  for $\int_0^\infty E(t)^2 e^{-2\delta t}\,dt$ as $\delta \to 0^+$ under $E(T) = o(T^{1/4})$.
- `PaperLib.RiemannZeta.intervalIntegral_norm_zetaRemainderLaplace_sq_le`: unconditional
  Gaussian-smoothed Plancherel energy inequality for `PaperLib.RiemannZeta.zetaRemainderLaplace`.
- `PaperLib.RiemannZeta.intervalIntegral_norm_zetaRemainderLaplace_sq_isLittleO`: the
  $o(\delta^{-3/2})$ bound on
  $\int_{\sqrt{\delta}}^{(3/2)\sqrt{\delta}}
    \lvert \mathcal{L} E(\delta + i\alpha) \rvert^2\,d\alpha$
  as $\delta \to 0^+$ under $E(T) = o(T^{1/4})$.

## References

- A. Good (1977), *Ein $\Omega$-Resultat für das quadratische Mittel der Riemannschen Zetafunktion
  auf der kritischen Linie*, Invent. Math. 41 (3), 233–251.
- E. C. Titchmarsh (1986), *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University
  Press, Chapter VII.
* Jan Moser, *Jacob's ladders and wander from Hardy-Littlewood integral (1918) to the
  $ζ$-Platonic cube form of equivalent of the Fermat-Wiles theorem*, arXiv:2610.37723 (2026)
  (source licensed under CC BY 4.0).
-/

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open scoped Interval

open RiemannZeta

namespace PaperLib.RiemannZeta

public section

/-! ### 1. Definition and Basic API -/

/-- The complex Laplace transform of the critical-line second-moment remainder
$\int_0^\infty \bigl(\mathrm{zetaMeanSq}(t) - \mathrm{hardyLittlewoodMain}(t)\bigr)
e^{-(\delta + i\alpha) t}\,dt$. -/
@[expose] noncomputable def zetaRemainderLaplace (δ α : ℝ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ),
    ((zetaMeanSq t - hardyLittlewoodMain t : ℝ) : ℂ) *
      Complex.exp (-((δ : ℂ) + (α : ℂ) * Complex.I) * (t : ℂ))


/-! ### 2. Continuity, Unconditional Polynomial Growth, and Integrability -/

private lemma continuous_zetaRemainder :
    Continuous fun t : ℝ ↦ zetaMeanSq t - hardyLittlewoodMain t := by
  have hHL : Continuous hardyLittlewoodMain := by
    have heq : hardyLittlewoodMain = fun T : ℝ ↦
        T * Real.log T +
          (2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)) * T :=
      funext hardyLittlewoodMain_def
    rw [heq]
    exact Real.continuous_mul_log.add (continuous_const.mul continuous_id)
  exact continuous_zetaMeanSq.sub hHL

private lemma abs_mul_log_le_one_add_sq {t : ℝ} (ht : 0 ≤ t) :
    |t * Real.log t| ≤ 1 + t ^ 2 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · by_cases ht1 : t ≤ 1
    · have hlog_nonpos : Real.log t ≤ 0 := Real.log_nonpos ht_pos.le ht1
      have hprod_nonpos : t * Real.log t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hlog_nonpos
      rw [abs_of_nonpos hprod_nonpos]
      have hlog_inv : Real.log (1 / t) ≤ 1 / t - 1 :=
        Real.log_le_sub_one_of_pos (one_div_pos.mpr ht_pos)
      rw [one_div, Real.log_inv] at hlog_inv
      have hmul := mul_le_mul_of_nonneg_left hlog_inv ht_pos.le
      rw [mul_sub, mul_inv_cancel₀ ht_pos.ne', mul_one, mul_neg] at hmul
      linarith [sq_nonneg t]
    · have ht_gt : 1 < t := lt_of_not_ge ht1
      have hlog_nn : 0 ≤ Real.log t := (Real.log_pos ht_gt).le
      rw [abs_of_nonneg (mul_nonneg ht_pos.le hlog_nn)]
      have hlog_le : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht_pos).trans (by linarith)
      have hmul : t * Real.log t ≤ t * t := mul_le_mul_of_nonneg_left hlog_le ht_pos.le
      nlinarith

private lemma zetaMeanSq_le_poly {t : ℝ} (ht : 0 ≤ t) :
    zetaMeanSq t ≤ 144 * (1 + t ^ 3) := by
  rw [zetaMeanSq_def]
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) volume 0 t :=
    continuous_norm_riemannZeta_half_add_mul_I_sq.intervalIntegrable 0 t
  have hmono : ∫ u in (0 : ℝ)..t, ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      ∫ _ in (0 : ℝ)..t, (72 * (1 + t ^ 2) : ℝ) := by
    refine intervalIntegral.integral_mono_on ht hint intervalIntegrable_const fun u hu ↦ ?_
    have hbd : ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ≤ 6 * (1 + t) := by
      refine (norm_riemannZeta_half_add_mul_I_le u).trans ?_
      rw [abs_of_nonneg hu.1]
      linarith [hu.2]
    have hsq : ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤ (6 * (1 + t)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbd 2
    nlinarith [sq_nonneg (t - 1)]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  have hring : t * (72 * (1 + t ^ 2)) = 72 * t + 72 * t ^ 3 := by ring
  rw [hring] at hmono
  have ht_le : t ≤ 1 + t ^ 3 := by
    by_cases ht1 : t ≤ 1
    · linarith [pow_nonneg ht 3]
    · have : 1 ≤ t := le_of_not_ge ht1
      have hsq : t ≤ t ^ 2 := by nlinarith
      have hcube : t ^ 2 ≤ t ^ 3 := by nlinarith
      linarith
  linarith

private lemma exists_abs_zetaRemainder_le_poly :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      |zetaMeanSq t - hardyLittlewoodMain t| ≤ C * (1 + t ^ 3) := by
  let cHL : ℝ := 2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)
  refine ⟨146 + |cHL|, by positivity, fun t ht ↦ ?_⟩
  have hz_nn : 0 ≤ zetaMeanSq t := zetaMeanSq_nonneg ht
  have hz_le : zetaMeanSq t ≤ 144 * (1 + t ^ 3) := zetaMeanSq_le_poly ht
  have ht_le : t ≤ 1 + t ^ 3 := by
    by_cases ht1 : t ≤ 1
    · linarith [pow_nonneg ht 3]
    · have : 1 ≤ t := le_of_not_ge ht1
      have hsq : t ≤ t ^ 2 := by nlinarith
      have hcube : t ^ 2 ≤ t ^ 3 := by nlinarith
      linarith
  have hsq_le : t ^ 2 ≤ 1 + t ^ 3 := by
    by_cases ht1 : t ≤ 1
    · have : t ^ 2 ≤ 1 := by nlinarith
      linarith [pow_nonneg ht 3]
    · have : 1 ≤ t := le_of_not_ge ht1
      have hcube : t ^ 2 ≤ t ^ 3 := by nlinarith
      linarith
  have hHL_le : |hardyLittlewoodMain t| ≤ (2 + |cHL|) * (1 + t ^ 3) := by
    rw [hardyLittlewoodMain_def]
    have hmul_abs : |cHL * t| = |cHL| * t := by rw [abs_mul, abs_of_nonneg ht]
    have hlog_le : 1 + t ^ 2 ≤ 2 * (1 + t ^ 3) := by linarith [hsq_le, pow_nonneg ht 3]
    calc
      |t * Real.log t + cHL * t|
          ≤ |t * Real.log t| + |cHL * t| := abs_add_le _ _
      _ ≤ (1 + t ^ 2) + |cHL| * t := by
          rw [hmul_abs]
          exact add_le_add (abs_mul_log_le_one_add_sq ht) le_rfl
      _ ≤ 2 * (1 + t ^ 3) + |cHL| * (1 + t ^ 3) := by gcongr
      _ = (2 + |cHL|) * (1 + t ^ 3) := by ring
  calc
    |zetaMeanSq t - hardyLittlewoodMain t|
        ≤ |zetaMeanSq t| + |hardyLittlewoodMain t| := abs_sub _ _
    _ = zetaMeanSq t + |hardyLittlewoodMain t| := by rw [abs_of_nonneg hz_nn]
    _ ≤ 144 * (1 + t ^ 3) + (2 + |cHL|) * (1 + t ^ 3) := add_le_add hz_le hHL_le
    _ = (146 + |cHL|) * (1 + t ^ 3) := by ring

private lemma integrableOn_abs_zetaRemainder_mul_exp {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn
      (fun t : ℝ ↦ |zetaMeanSq t - hardyLittlewoodMain t| * Real.exp (-δ * t))
      (Set.Ioi (0 : ℝ)) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_zetaRemainder_le_poly
  have h0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-δ * t)) (Set.Ioi 0) := by
    simpa [neg_mul] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hδ
  have h3 : IntegrableOn (fun t : ℝ ↦ t ^ 3 * Real.exp (-δ * t)) (Set.Ioi 0) := by
    simpa [neg_mul] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 3 hδ
  have hdom : IntegrableOn (fun t : ℝ ↦ C * (Real.exp (-δ * t) + t ^ 3 * Real.exp (-δ * t)))
      (Set.Ioi 0) :=
    (h0.add h3).const_mul C
  refine hdom.mono' ?_ ?_
  · exact ((continuous_zetaRemainder.abs.mul (by fun_prop)).aestronglyMeasurable).restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
    calc
      |zetaMeanSq t - hardyLittlewoodMain t| * Real.exp (-δ * t)
          ≤ C * (1 + t ^ 3) * Real.exp (-δ * t) :=
          mul_le_mul_of_nonneg_right (hbd t ht.le) (Real.exp_pos _).le
      _ = C * (Real.exp (-δ * t) + t ^ 3 * Real.exp (-δ * t)) := by ring

/-- Unconditional integrability of
`t ↦ (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t)` on `(0, ∞)`
for every `δ > 0`. -/
theorem integrableOn_zetaRemainder_sq_mul_exp {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn
      (fun t : ℝ ↦ (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t))
      (Set.Ioi (0 : ℝ)) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_zetaRemainder_le_poly
  have h2δ : 0 < 2 * δ := mul_pos two_pos hδ
  have h0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * δ * t)) (Set.Ioi 0) := by
    simpa [neg_mul, mul_assoc] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 h2δ
  have h6 : IntegrableOn (fun t : ℝ ↦ t ^ 6 * Real.exp (-2 * δ * t)) (Set.Ioi 0) := by
    simpa [neg_mul, mul_assoc] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 6 h2δ
  have hdom : IntegrableOn
      (fun t : ℝ ↦ 2 * C ^ 2 * (Real.exp (-2 * δ * t) + t ^ 6 * Real.exp (-2 * δ * t)))
      (Set.Ioi 0) :=
    (h0.add h6).const_mul (2 * C ^ 2)
  refine hdom.mono' ?_ ?_
  · exact (((continuous_zetaRemainder.pow 2).mul (by fun_prop)).aestronglyMeasurable).restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    have h1 : (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 ≤ (C * (1 + t ^ 3)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbd t ht.le) 2
    have h2 : (C * (1 + t ^ 3)) ^ 2 ≤ 2 * C ^ 2 * (1 + t ^ 6) := by
      have hsq : (1 + t ^ 3) ^ 2 ≤ 2 * (1 + t ^ 6) := by nlinarith [sq_nonneg (1 - t ^ 3)]
      have hpow : (C * (1 + t ^ 3)) ^ 2 = C ^ 2 * (1 + t ^ 3) ^ 2 := by ring
      rw [hpow]
      nlinarith [sq_nonneg C]
    calc
      (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t)
          ≤ 2 * C ^ 2 * (1 + t ^ 6) * Real.exp (-2 * δ * t) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
      _ = 2 * C ^ 2 * (Real.exp (-2 * δ * t) + t ^ 6 * Real.exp (-2 * δ * t)) := by ring

private lemma norm_zetaRemainder_complex_integrand (δ α t : ℝ) :
    ‖((zetaMeanSq t - hardyLittlewoodMain t : ℝ) : ℂ) *
        Complex.exp (-((δ : ℂ) + (α : ℂ) * Complex.I) * (t : ℂ))‖ =
      |zetaMeanSq t - hardyLittlewoodMain t| * Real.exp (-δ * t) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  congr 2
  simp [Complex.mul_re]

private lemma integrableOn_zetaRemainder_complex_mul_exp {δ : ℝ} (hδ : 0 < δ) (α : ℝ) :
    IntegrableOn
      (fun t : ℝ ↦ ((zetaMeanSq t - hardyLittlewoodMain t : ℝ) : ℂ) *
        Complex.exp (-((δ : ℂ) + (α : ℂ) * Complex.I) * (t : ℂ)))
      (Set.Ioi (0 : ℝ)) := by
  refine (integrableOn_abs_zetaRemainder_mul_exp hδ).mono' ?_ ?_
  · have hcont : Continuous fun t : ℝ ↦ ((zetaMeanSq t - hardyLittlewoodMain t : ℝ) : ℂ) *
        Complex.exp (-((δ : ℂ) + (α : ℂ) * Complex.I) * (t : ℂ)) :=
      (Complex.continuous_ofReal.comp continuous_zetaRemainder).mul (by fun_prop)
    exact hcont.aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [norm_zetaRemainder_complex_integrand]

/-- Integrability of `(zetaMeanSq t : ℂ) * Complex.exp (-z * t)` on `(0, ∞)` for `0 < z.re`. -/
theorem integrableOn_zetaMeanSq_mul_cexp {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ (zetaMeanSq t : ℂ) * Complex.exp (-z * (t : ℂ)))
      (Set.Ioi (0 : ℝ)) := by
  have h0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-z.re * t)) (Set.Ioi 0) := by
    simpa [neg_mul] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hz
  have h3 : IntegrableOn (fun t : ℝ ↦ t ^ 3 * Real.exp (-z.re * t)) (Set.Ioi 0) := by
    simpa [neg_mul] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 3 hz
  have hre : ∀ t : ℝ, (-z * (t : ℂ)).re = -z.re * t := fun t ↦ by simp
  refine ((h0.add h3).const_mul 144).mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.comp continuous_zetaMeanSq).mul
      (by fun_prop)).aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zetaMeanSq_nonneg ht.le),
      Complex.norm_exp, hre t]
    calc zetaMeanSq t * Real.exp (-z.re * t)
        ≤ 144 * (1 + t ^ 3) * Real.exp (-z.re * t) :=
          mul_le_mul_of_nonneg_right (zetaMeanSq_le_poly ht.le) (Real.exp_pos _).le
      _ = 144 * (Real.exp (-z.re * t) + t ^ 3 * Real.exp (-z.re * t)) := by ring

/-- Integrability of `(hardyLittlewoodMain t : ℂ) * Complex.exp (-z * t)` on `(0, ∞)` for
`0 < z.re`. -/
theorem integrableOn_hardyLittlewoodMain_mul_cexp {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ (hardyLittlewoodMain t : ℂ) * Complex.exp (-z * (t : ℂ)))
      (Set.Ioi (0 : ℝ)) := by
  let cHL : ℝ := 2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)
  have h0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-z.re * t)) (Set.Ioi 0) := by
    simpa [neg_mul] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hz
  have h2 : IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-z.re * t)) (Set.Ioi 0) := by
    simpa [neg_mul] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 2 hz
  have h3 : IntegrableOn (fun t : ℝ ↦ t ^ 3 * Real.exp (-z.re * t)) (Set.Ioi 0) := by
    simpa [neg_mul] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 3 hz
  have hre : ∀ t : ℝ, (-z * (t : ℂ)).re = -z.re * t := fun t ↦ by simp
  have hhl_cont : Continuous hardyLittlewoodMain := by
    have heq : hardyLittlewoodMain = fun t : ℝ ↦ t * Real.log t + cHL * t :=
      funext hardyLittlewoodMain_def
    rw [heq]
    exact Real.continuous_mul_log.add (continuous_const.mul continuous_id)
  refine ((h0.add (h2.add h3)).const_mul (1 + |cHL|)).mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.comp hhl_cont).mul
      (by fun_prop)).aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre t]
    have hhl_bd : |hardyLittlewoodMain t| ≤ (1 + |cHL|) * (1 + t ^ 2 + t ^ 3) := by
      rw [hardyLittlewoodMain_def]
      have ht_le : t ≤ 1 + t ^ 3 := by
        by_cases ht1 : t ≤ 1
        · linarith [pow_nonneg ht.le 3]
        · have : 1 ≤ t := le_of_not_ge ht1
          have hsq : t ≤ t ^ 2 := by nlinarith
          have hcube : t ^ 2 ≤ t ^ 3 := by nlinarith
          linarith
      calc |t * Real.log t + cHL * t|
          ≤ |t * Real.log t| + |cHL * t| := abs_add_le _ _
        _ ≤ (1 + t ^ 2) + |cHL| * t := by
            rw [abs_mul cHL t, abs_of_pos ht]
            exact add_le_add (abs_mul_log_le_one_add_sq ht.le) le_rfl
        _ ≤ (1 + t ^ 2 + t ^ 3) + |cHL| * (1 + t ^ 2 + t ^ 3) :=
            add_le_add (le_add_of_nonneg_right (pow_nonneg ht.le 3))
              (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg t]) (abs_nonneg _))
        _ = (1 + |cHL|) * (1 + t ^ 2 + t ^ 3) := by ring
    calc |hardyLittlewoodMain t| * Real.exp (-z.re * t)
        ≤ (1 + |cHL|) * (1 + t ^ 2 + t ^ 3) * Real.exp (-z.re * t) :=
          mul_le_mul_of_nonneg_right hhl_bd (Real.exp_pos _).le
      _ = (1 + |cHL|) * (Real.exp (-z.re * t) +
            (t ^ 2 * Real.exp (-z.re * t) + t ^ 3 * Real.exp (-z.re * t))) := by ring

/-- Linearity splitting of `zetaRemainderLaplace δ α` into the complex Laplace transforms of
`zetaMeanSq` and `hardyLittlewoodMain` for `δ > 0`. -/
theorem zetaRemainderLaplace_eq_sub {δ α : ℝ} (hδ : 0 < δ) :
    zetaRemainderLaplace δ α =
      (∫ t in Set.Ioi (0 : ℝ),
        (zetaMeanSq t : ℂ) * Complex.exp (-((δ : ℂ) + (α : ℂ) * Complex.I) * (t : ℂ))) -
      (∫ t in Set.Ioi (0 : ℝ),
        (hardyLittlewoodMain t : ℂ) *
          Complex.exp (-((δ : ℂ) + (α : ℂ) * Complex.I) * (t : ℂ))) := by
  let z : ℂ := (δ : ℂ) + (α : ℂ) * Complex.I
  have hz_re : 0 < z.re := by simpa [z] using hδ
  have hint_zeta := integrableOn_zetaMeanSq_mul_cexp hz_re
  have hint_hl := integrableOn_hardyLittlewoodMain_mul_cexp hz_re
  dsimp only [zetaRemainderLaplace]
  have hcongr : (fun t : ℝ ↦
      ((zetaMeanSq t - hardyLittlewoodMain t : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ))) =
      fun t : ℝ ↦
        (zetaMeanSq t : ℂ) * Complex.exp (-z * (t : ℂ)) -
          (hardyLittlewoodMain t : ℂ) * Complex.exp (-z * (t : ℂ)) := by
    ext t; push_cast; ring
  change ∫ t in Set.Ioi (0 : ℝ),
      ((zetaMeanSq t - hardyLittlewoodMain t : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)) =
    (∫ t in Set.Ioi (0 : ℝ), (zetaMeanSq t : ℂ) * Complex.exp (-z * (t : ℂ))) -
      ∫ t in Set.Ioi (0 : ℝ), (hardyLittlewoodMain t : ℂ) * Complex.exp (-z * (t : ℂ))
  rw [hcongr]
  exact integral_sub hint_zeta hint_hl

/-- Continuity of `zetaRemainderLaplace δ` in the imaginary frequency `α` for `δ > 0`. -/
theorem continuous_zetaRemainderLaplace {δ : ℝ} (hδ : 0 < δ) :
    Continuous (zetaRemainderLaplace δ) := by
  change Continuous fun α : ℝ ↦
    ∫ t in Set.Ioi (0 : ℝ), ((zetaMeanSq t - hardyLittlewoodMain t : ℝ) : ℂ) *
      Complex.exp (-((δ : ℂ) + (α : ℂ) * Complex.I) * (t : ℂ))
  refine continuous_of_dominated
    (bound := fun t : ℝ ↦ |zetaMeanSq t - hardyLittlewoodMain t| * Real.exp (-δ * t)) ?_ ?_
    (integrableOn_abs_zetaRemainder_mul_exp hδ) ?_
  · intro α
    have hcont : Continuous fun t : ℝ ↦ ((zetaMeanSq t - hardyLittlewoodMain t : ℝ) : ℂ) *
        Complex.exp (-((δ : ℂ) + (α : ℂ) * Complex.I) * (t : ℂ)) :=
      (Complex.continuous_ofReal.comp continuous_zetaRemainder).mul (by fun_prop)
    exact hcont.aestronglyMeasurable.restrict
  · intro α
    refine Eventually.of_forall fun t ↦ ?_
    rw [norm_zetaRemainder_complex_integrand]
  · refine Eventually.of_forall fun t ↦ ?_
    exact continuous_const.mul (by fun_prop)

/-! ### 3. Energy Integrability and $o(\delta^{-3/2})$ Decay Under $E(T) = o(T^{1/4})$ -/

private lemma exists_sq_bound_of_isLittleO
    (hlo : (fun T : ℝ ↦ zetaMeanSq T - hardyLittlewoodMain T) =o[atTop]
      fun T : ℝ ↦ T ^ (1 / 4 : ℝ))
    {c : ℝ} (hc : 0 < c) :
    ∃ T₀ M : ℝ, 1 ≤ T₀ ∧ 0 ≤ M ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T₀, (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 ≤ M) ∧
      (∀ t : ℝ, T₀ ≤ t →
        (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 ≤ c ^ 2 * t ^ (1 / 2 : ℝ)) := by
  have hbound := Asymptotics.isLittleO_iff.mp hlo hc
  rw [eventually_atTop] at hbound
  obtain ⟨T₁, hT₁⟩ := hbound
  let T₀ : ℝ := max T₁ 1
  have hT₀_ge : 1 ≤ T₀ := le_max_right _ _
  have hcont_on : ContinuousOn (fun t : ℝ ↦ (zetaMeanSq t - hardyLittlewoodMain t) ^ 2)
      (Set.Icc 0 T₀) :=
    (continuous_zetaRemainder.pow 2).continuousOn
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_on
  refine ⟨T₀, max M₀ 0, hT₀_ge, le_max_right _ _, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hle := hM₀ t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)] at hle
    exact hle.trans (le_max_left _ _)
  · have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (hT₀_ge.trans ht)
    have h1 := hT₁ t ((le_max_left _ _).trans ht)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)] at h1
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at hsq
    have hrpow : (t ^ (1 / 4 : ℝ)) ^ 2 = t ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
      norm_num
    calc
      (zetaMeanSq t - hardyLittlewoodMain t) ^ 2
          ≤ (c * t ^ (1 / 4 : ℝ)) ^ 2 := hsq
      _ = c ^ 2 * (t ^ (1 / 4 : ℝ)) ^ 2 := by ring
      _ = c ^ 2 * t ^ (1 / 2 : ℝ) := by rw [hrpow]

private lemma integral_rpow_half_mul_exp_neg_two_mul {δ : ℝ} (hδ : 0 < δ) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (1 / 2 : ℝ) * Real.exp (-2 * δ * t) =
      2 ^ (-(3 / 2 : ℝ)) * (Real.sqrt Real.pi / 2) * δ ^ (-(3 / 2 : ℝ)) := by
  have h2δ : 0 < 2 * δ := mul_pos two_pos hδ
  have hgam := integral_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (q := (1 / 2 : ℝ)) (b := 2 * δ)
    zero_lt_one (by norm_num) h2δ
  have heq : (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * Real.exp (-2 * δ * t)) =
      fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * Real.exp (-(2 * δ) * t ^ (1 : ℝ)) := by
    ext t
    simp [mul_assoc]
  rw [heq, hgam]
  have hGamma : Real.Gamma ((1 / 2 + 1) / 1) = Real.sqrt Real.pi / 2 := by
    rw [div_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hexp : -(1 / 2 + 1) / (1 : ℝ) = -(3 / 2 : ℝ) := by norm_num
  rw [hGamma, hexp, div_one, mul_one, Real.mul_rpow two_pos.le hδ.le]
  ring

/-- Under `E(T) = o(T ^ (1/4))`, the Laplace energy integral
`∫ t in Ioi 0, E(t) ^ 2 * exp (-2 * δ * t)` is `o(δ ^ (-(3/2)))` as `δ → 0+`. -/
theorem integral_zetaRemainder_sq_mul_exp_isLittleO
    (hlo : (fun T : ℝ ↦ zetaMeanSq T - hardyLittlewoodMain T) =o[atTop]
      fun T : ℝ ↦ T ^ (1 / 4 : ℝ)) :
    (fun δ : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ),
        (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t))
      =o[𝓝[>] (0 : ℝ)] fun δ : ℝ ↦ δ ^ (-(3 / 2 : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let K : ℝ := 2 ^ (-(3 / 2 : ℝ)) * (Real.sqrt Real.pi / 2)
  have hK_pos : 0 < K := by positivity
  let c : ℝ := Real.sqrt (ε / (2 * K))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = ε / (2 * K) := Real.sq_sqrt (by positivity)
  obtain ⟨T₀, M, hT₀, hM, h_init, h_tail⟩ := exists_sq_bound_of_isLittleO hlo hc_pos
  have hT₀_nn : 0 ≤ T₀ := zero_le_one.trans hT₀
  have htend : Tendsto (fun δ : ℝ ↦ M * T₀ * δ ^ (3 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun δ : ℝ ↦ M * T₀ * δ ^ (3 / 2 : ℝ)) :=
      continuous_const.mul (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2))
    have ht0 : Tendsto (fun δ : ℝ ↦ M * T₀ * δ ^ (3 / 2 : ℝ)) (𝓝 (0 : ℝ))
        (𝓝 (M * T₀ * (0 : ℝ) ^ (3 / 2 : ℝ))) := hcont.continuousAt
    rw [Real.zero_rpow (by norm_num), mul_zero] at ht0
    exact ht0.mono_left nhdsWithin_le_nhds
  have hev_small : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), M * T₀ * δ ^ (3 / 2 : ℝ) ≤ ε / 2 :=
    htend.eventually (Iic_mem_nhds (half_pos hε))
  filter_upwards [self_mem_nhdsWithin, hev_small] with δ hδ_mem hδ_small
  have hδ : 0 < δ := hδ_mem
  have hint_full := integrableOn_zetaRemainder_sq_mul_exp hδ
  have hsplit : (∫ t in Set.Ioi (0 : ℝ),
        (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t)) =
      (∫ t in Set.Ioc 0 T₀,
        (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t)) +
      ∫ t in Set.Ioi T₀,
        (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hT₀_nn]
    exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_full.mono_set Set.Ioc_subset_Ioi_self)
      (hint_full.mono_set (Set.Ioi_subset_Ioi hT₀_nn))
  have h_part1 : ∫ t in Set.Ioc 0 T₀,
      (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t) ≤ M * T₀ := by
    have hmono : ∫ t in Set.Ioc 0 T₀,
        (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t) ≤
        ∫ _ in Set.Ioc 0 T₀, M := by
      refine setIntegral_mono_on (hint_full.mono_set Set.Ioc_subset_Ioi_self)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t ht ↦ ?_
      have hexp_le : Real.exp (-2 * δ * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [ht.1.le])
      calc
        (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t)
            ≤ M * Real.exp (-2 * δ * t) :=
            mul_le_mul_of_nonneg_right (h_init t ⟨ht.1.le, ht.2⟩) (Real.exp_pos _).le
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left hexp_le hM
        _ = M := mul_one M
    have hconst_int : ∫ _ in Set.Ioc 0 T₀, M = M * T₀ := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hT₀_nn, sub_zero, smul_eq_mul, mul_comm]
    linarith
  have h_part2 : ∫ t in Set.Ioi T₀,
      (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t) ≤
      (ε / 2) * δ ^ (-(3 / 2 : ℝ)) := by
    have hdom_half : IntegrableOn (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * Real.exp (-2 * δ * t))
        (Set.Ioi 0) := by
      have hraw := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1 / 2 : ℝ)) (p := (1 : ℝ))
        (b := 2 * δ) (by norm_num) zero_lt_one (mul_pos two_pos hδ)
      exact hraw.congr_fun (fun t _ ↦ by simp [mul_assoc]) measurableSet_Ioi
    have hmono1 : ∫ t in Set.Ioi T₀,
        (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t) ≤
        ∫ t in Set.Ioi T₀, c ^ 2 * (t ^ (1 / 2 : ℝ) * Real.exp (-2 * δ * t)) := by
      refine setIntegral_mono_on (hint_full.mono_set (Set.Ioi_subset_Ioi hT₀_nn))
        ((hdom_half.mono_set (Set.Ioi_subset_Ioi hT₀_nn)).const_mul (c ^ 2))
        measurableSet_Ioi fun t ht ↦ ?_
      calc
        (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t)
            ≤ (c ^ 2 * t ^ (1 / 2 : ℝ)) * Real.exp (-2 * δ * t) :=
            mul_le_mul_of_nonneg_right (h_tail t ht.le) (Real.exp_pos _).le
        _ = c ^ 2 * (t ^ (1 / 2 : ℝ) * Real.exp (-2 * δ * t)) := by ring
    rw [integral_const_mul] at hmono1
    have hmono2 : ∫ t in Set.Ioi T₀, c ^ 2 * (t ^ (1 / 2 : ℝ) * Real.exp (-2 * δ * t)) ≤
        ∫ t in Set.Ioi 0, c ^ 2 * (t ^ (1 / 2 : ℝ) * Real.exp (-2 * δ * t)) := by
      refine setIntegral_mono_set (hdom_half.const_mul (c ^ 2)) ?_ ?_
      · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          mul_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
      · exact MeasureTheory.ae_subset.mpr (by
          rw [Set.sdiff_eq_empty.mpr (Set.Ioi_subset_Ioi hT₀_nn), measure_empty])
    rw [integral_const_mul, integral_const_mul, integral_rpow_half_mul_exp_neg_two_mul hδ]
      at hmono2
    have hcalc : c ^ 2 * (2 ^ (-(3 / 2 : ℝ)) * (Real.sqrt Real.pi / 2) * δ ^ (-(3 / 2 : ℝ))) =
        (ε / 2) * δ ^ (-(3 / 2 : ℝ)) := by
      change c ^ 2 * (K * δ ^ (-(3 / 2 : ℝ))) = (ε / 2) * δ ^ (-(3 / 2 : ℝ))
      rw [hc_sq]
      field_simp [hK_pos.ne']
    linarith
  have hMT₀ : M * T₀ ≤ (ε / 2) * δ ^ (-(3 / 2 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hδ_small (Real.rpow_nonneg hδ.le (-(3 / 2 : ℝ)))
    have hpow_cancel : δ ^ (3 / 2 : ℝ) * δ ^ (-(3 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero]
    calc
      M * T₀ = M * T₀ * (δ ^ (3 / 2 : ℝ) * δ ^ (-(3 / 2 : ℝ))) := by rw [hpow_cancel, mul_one]
      _ = M * T₀ * δ ^ (3 / 2 : ℝ) * δ ^ (-(3 / 2 : ℝ)) := by ring
      _ ≤ (ε / 2) * δ ^ (-(3 / 2 : ℝ)) := hmul
  have hint_nn : 0 ≤ ∫ t in Set.Ioi (0 : ℝ),
      (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t) :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hint_nn, Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _)]
  linarith

/-! ### 4. Gaussian-Smoothed Plancherel Energy Inequality -/

private lemma fourier_gaussian_kernel_eval (t₁ t₂ : ℝ) :
    ∫ α : ℝ, Complex.exp (Complex.I * ((t₂ - t₁ : ℝ) : ℂ) * (α : ℂ)) *
        Complex.exp (-(1 : ℂ) * (α : ℂ) ^ 2) =
      ((Real.sqrt Real.pi * Real.exp (-(t₂ - t₁) ^ 2 / 4) : ℝ) : ℂ) := by
  have hb : (0 : ℝ) < (1 : ℂ).re := by simp
  have hf := fourierIntegral_gaussian hb ((t₂ - t₁ : ℝ) : ℂ)
  rw [hf]
  have h1 : ((Real.pi : ℂ) / (1 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [div_one, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow Real.pi_pos.le, Complex.ofReal_inj, Real.sqrt_eq_rpow]
  have h2 : Complex.exp (-((t₂ - t₁ : ℝ) : ℂ) ^ 2 / (4 * (1 : ℂ))) =
      ((Real.exp (-(t₂ - t₁) ^ 2 / 4) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [h1, h2, Complex.ofReal_mul]

private lemma integrable_gaussian_shift_prod {δ : ℝ} (hδ : 0 < δ) :
    let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
    let g : ℝ → ℝ := fun t ↦ (zetaMeanSq t - hardyLittlewoodMain t) * Real.exp (-δ * t)
    Integrable (fun p : ℝ × ℝ ↦ g p.1 ^ 2 * Real.exp (-(p.2 - p.1) ^ 2 / 4)) (μ.prod μ) := by
  intro μ g
  let F : ℝ × ℝ → ℝ := fun p ↦ g p.1 ^ 2 * Real.exp (-(p.2 - p.1) ^ 2 / 4)
  have hg_cont : Continuous g := continuous_zetaRemainder.mul (by fun_prop)
  have hF_cont : Continuous F :=
    (hg_cont.comp continuous_fst |>.pow 2).mul
      (Real.continuous_exp.comp (((continuous_snd.sub continuous_fst).pow 2).neg.div_const 4))
  have hg_sq_eq : (fun t : ℝ ↦ g t ^ 2) =
      fun t : ℝ ↦ (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t) := by
    ext t
    dsimp only [g]
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  have hg_sq_int : Integrable (fun t : ℝ ↦ g t ^ 2) μ := by
    rw [hg_sq_eq]
    exact integrableOn_zetaRemainder_sq_mul_exp hδ
  have h_gauss : ∀ t₁ : ℝ, Integrable (fun t₂ : ℝ ↦ Real.exp (-(t₂ - t₁) ^ 2 / 4)) volume := by
    intro t₁
    have h0 : Integrable (fun u : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * u ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by norm_num)
    have heq : (fun t₂ : ℝ ↦ Real.exp (-(t₂ - t₁) ^ 2 / 4)) =
        fun t₂ : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * (t₂ - t₁) ^ 2) := by
      ext t₂; congr 1; ring
    rw [heq]
    exact h0.comp_sub_right t₁
  have h_norm_int : ∀ t₁ : ℝ, ∫ t₂ : ℝ, Real.exp (-(t₂ - t₁) ^ 2 / 4) ≤ 2 * Real.sqrt Real.pi := by
    intro t₁
    have heq : (fun t₂ : ℝ ↦ Real.exp (-(t₂ - t₁) ^ 2 / 4)) =
        fun t₂ : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * (t₂ - t₁) ^ 2) := by
      ext t₂; congr 1; ring
    rw [heq, integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * u ^ 2)) t₁,
      integral_gaussian (1 / 4 : ℝ)]
    have hsqrt : Real.sqrt (Real.pi / (1 / 4 : ℝ)) = 2 * Real.sqrt Real.pi := by
      rw [div_div_eq_mul_div, div_one, show Real.pi * 4 = 2 ^ 2 * Real.pi by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    linarith
  rw [integrable_prod_iff hF_cont.stronglyMeasurable.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun t₁ ↦ ?_, ?_⟩
  · exact ((h_gauss t₁).restrict).const_mul (g t₁ ^ 2)
  · have hmeas : AEStronglyMeasurable (fun t₁ : ℝ ↦ ∫ t₂ : ℝ, ‖F (t₁, t₂)‖ ∂μ) μ :=
      hF_cont.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    refine (hg_sq_int.const_mul (2 * Real.sqrt Real.pi)).mono' hmeas ?_
    filter_upwards with t₁
    have hnn : 0 ≤ ∫ t₂ : ℝ, ‖F (t₁, t₂)‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    have hrew : (fun t₂ : ℝ ↦ ‖F (t₁, t₂)‖) =
        fun t₂ : ℝ ↦ g t₁ ^ 2 * Real.exp (-(t₂ - t₁) ^ 2 / 4) := by
      ext t₂
      dsimp only [F]
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    rw [hrew, integral_const_mul]
    have hset_le : ∫ t₂ : ℝ, Real.exp (-(t₂ - t₁) ^ 2 / 4) ∂μ ≤
        ∫ t₂ : ℝ, Real.exp (-(t₂ - t₁) ^ 2 / 4) :=
      setIntegral_le_integral (h_gauss t₁) (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    calc
      g t₁ ^ 2 * ∫ t₂ : ℝ, Real.exp (-(t₂ - t₁) ^ 2 / 4) ∂μ
          ≤ g t₁ ^ 2 * (2 * Real.sqrt Real.pi) :=
          mul_le_mul_of_nonneg_left (hset_le.trans (h_norm_int t₁)) (sq_nonneg _)
      _ = 2 * Real.sqrt Real.pi * g t₁ ^ 2 := by ring

private lemma integrable_norm_zetaRemainderLaplace_sq_mul_exp {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun α : ℝ ↦ ‖zetaRemainderLaplace δ α‖ ^ 2 * Real.exp (-α ^ 2)) volume := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let E : ℝ → ℝ := fun t ↦ zetaMeanSq t - hardyLittlewoodMain t
  let g : ℝ → ℝ := fun t ↦ E t * Real.exp (-δ * t)
  let Cδ : ℝ := ∫ t : ℝ, |g t| ∂μ
  have hgauss_int : Integrable (fun α : ℝ ↦ Real.exp (-α ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq one_pos
  have hnorm_le : ∀ α : ℝ, ‖zetaRemainderLaplace δ α‖ ≤ Cδ := by
    intro α
    dsimp only [zetaRemainderLaplace]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [norm_zetaRemainder_complex_integrand]
    dsimp only [g, E]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hcont_Φ : Continuous fun α : ℝ ↦ ‖zetaRemainderLaplace δ α‖ ^ 2 * Real.exp (-α ^ 2) :=
    ((continuous_zetaRemainderLaplace hδ).norm.pow 2).mul (by fun_prop)
  refine (hgauss_int.const_mul (Cδ ^ 2)).mono' hcont_Φ.aestronglyMeasurable ?_
  refine Eventually.of_forall fun α ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hnorm_le α) 2)
    (Real.exp_pos _).le

private lemma zetaRemainder_prod_kernel_eq (δ : ℝ) (p : ℝ × ℝ) (α : ℝ) :
    (((zetaMeanSq p.1 - hardyLittlewoodMain p.1 : ℝ) : ℂ) *
        Complex.exp (-((δ : ℂ) + (α : ℂ) * Complex.I) * (p.1 : ℂ))) *
      starRingEnd ℂ (((zetaMeanSq p.2 - hardyLittlewoodMain p.2 : ℝ) : ℂ) *
        Complex.exp (-((δ : ℂ) + (α : ℂ) * Complex.I) * (p.2 : ℂ))) *
      (Real.exp (-α ^ 2) : ℂ) =
    ((((zetaMeanSq p.1 - hardyLittlewoodMain p.1) * Real.exp (-δ * p.1)) *
        ((zetaMeanSq p.2 - hardyLittlewoodMain p.2) * Real.exp (-δ * p.2)) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((p.2 - p.1 : ℝ) : ℂ) * (α : ℂ)) *
        Complex.exp (-(1 : ℂ) * (α : ℂ) ^ 2)) := by
  rcases p with ⟨t₁, t₂⟩
  dsimp only
  let E : ℝ → ℝ := fun t ↦ zetaMeanSq t - hardyLittlewoodMain t
  change ((E t₁ : ℝ) : ℂ) * Complex.exp (-((δ : ℂ) + (α : ℂ) * Complex.I) * (t₁ : ℂ)) *
      starRingEnd ℂ (((E t₂ : ℝ) : ℂ) *
        Complex.exp (-((δ : ℂ) + (α : ℂ) * Complex.I) * (t₂ : ℂ))) *
      (Real.exp (-α ^ 2) : ℂ) =
    (((E t₁ * Real.exp (-δ * t₁)) * (E t₂ * Real.exp (-δ * t₂)) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((t₂ - t₁ : ℝ) : ℂ) * (α : ℂ)) *
        Complex.exp (-(1 : ℂ) * (α : ℂ) ^ 2))
  have hconj : starRingEnd ℂ (((E t₂ : ℝ) : ℂ) *
      Complex.exp (-((δ : ℂ) + (α : ℂ) * Complex.I) * (t₂ : ℂ))) =
      ((E t₂ : ℝ) : ℂ) * Complex.exp (-((δ : ℂ) - (α : ℂ) * Complex.I) * (t₂ : ℂ)) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp [Complex.conj_ofReal, sub_eq_add_neg]
  rw [hconj, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_exp]
  have hexp_lhs : Complex.exp (-((δ : ℂ) + (α : ℂ) * Complex.I) * (t₁ : ℂ)) *
      Complex.exp (-((δ : ℂ) - (α : ℂ) * Complex.I) * (t₂ : ℂ)) *
      Complex.exp ((-α ^ 2 : ℝ) : ℂ) =
      Complex.exp ((-(δ * t₁) : ℝ) : ℂ) * Complex.exp ((-(δ * t₂) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((t₂ - t₁ : ℝ) : ℂ) * (α : ℂ)) *
        Complex.exp (-(1 : ℂ) * (α : ℂ) ^ 2)) := by
    have hl : Complex.exp (-((δ : ℂ) + (α : ℂ) * Complex.I) * (t₁ : ℂ)) *
        Complex.exp (-((δ : ℂ) - (α : ℂ) * Complex.I) * (t₂ : ℂ)) *
        Complex.exp ((-α ^ 2 : ℝ) : ℂ) =
        Complex.exp (-((δ : ℂ) + (α : ℂ) * Complex.I) * (t₁ : ℂ) +
          -((δ : ℂ) - (α : ℂ) * Complex.I) * (t₂ : ℂ) + ((-α ^ 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
    have hr : Complex.exp ((-(δ * t₁) : ℝ) : ℂ) * Complex.exp ((-(δ * t₂) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((t₂ - t₁ : ℝ) : ℂ) * (α : ℂ)) *
          Complex.exp (-(1 : ℂ) * (α : ℂ) ^ 2)) =
        Complex.exp (((-(δ * t₁) : ℝ) : ℂ) + ((-(δ * t₂) : ℝ) : ℂ) +
          (Complex.I * ((t₂ - t₁ : ℝ) : ℂ) * (α : ℂ) + -(1 : ℂ) * (α : ℂ) ^ 2)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    rw [hl, hr]
    congr 1
    push_cast
    ring
  calc
    ((E t₁ : ℝ) : ℂ) * Complex.exp (-((δ : ℂ) + (α : ℂ) * Complex.I) * (t₁ : ℂ)) *
        (((E t₂ : ℝ) : ℂ) * Complex.exp (-((δ : ℂ) - (α : ℂ) * Complex.I) * (t₂ : ℂ))) *
        Complex.exp ((-α ^ 2 : ℝ) : ℂ)
        = ((E t₁ : ℝ) : ℂ) * ((E t₂ : ℝ) : ℂ) *
            (Complex.exp (-((δ : ℂ) + (α : ℂ) * Complex.I) * (t₁ : ℂ)) *
              Complex.exp (-((δ : ℂ) - (α : ℂ) * Complex.I) * (t₂ : ℂ)) *
              Complex.exp ((-α ^ 2 : ℝ) : ℂ)) := by ring
    _ = ((E t₁ : ℝ) : ℂ) * ((E t₂ : ℝ) : ℂ) *
          (Complex.exp ((-(δ * t₁) : ℝ) : ℂ) * Complex.exp ((-(δ * t₂) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((t₂ - t₁ : ℝ) : ℂ) * (α : ℂ)) *
              Complex.exp (-(1 : ℂ) * (α : ℂ) ^ 2))) := by rw [hexp_lhs]
    _ = ((E t₁ : ℝ) : ℂ) * Complex.exp ((-δ * t₁ : ℝ) : ℂ) *
          (((E t₂ : ℝ) : ℂ) * Complex.exp ((-δ * t₂ : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((t₂ - t₁ : ℝ) : ℂ) * (α : ℂ)) *
            Complex.exp (-(1 : ℂ) * (α : ℂ) ^ 2)) := by
        simp only [neg_mul]; ring

private lemma integrable_zetaRemainder_prod_kernel {δ : ℝ} (hδ : 0 < δ) :
    let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
    let E : ℝ → ℝ := fun t ↦ zetaMeanSq t - hardyLittlewoodMain t
    let f : ℝ → ℝ → ℂ := fun α t ↦
      ((E t : ℝ) : ℂ) * Complex.exp (-((δ : ℂ) + (α : ℂ) * Complex.I) * (t : ℂ))
    let H : ℝ × ℝ → ℝ → ℂ := fun p α ↦
      f α p.1 * starRingEnd ℂ (f α p.2) * (Real.exp (-α ^ 2) : ℂ)
    Integrable H.uncurry ((μ.prod μ).prod volume) := by
  intro μ E f H
  let g : ℝ → ℝ := fun t ↦ E t * Real.exp (-δ * t)
  have hE_cont : Continuous E := continuous_zetaRemainder
  have h_abs_int : Integrable (fun t : ℝ ↦ |g t|) μ := by
    have heq : (fun t : ℝ ↦ |g t|) =
        fun t : ℝ ↦ |zetaMeanSq t - hardyLittlewoodMain t| * Real.exp (-δ * t) := by
      ext t
      dsimp only [g, E]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [heq]
    exact integrableOn_abs_zetaRemainder_mul_exp hδ
  have hgauss_int : Integrable (fun α : ℝ ↦ Real.exp (-α ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq one_pos
  have hH_cont : Continuous H.uncurry := by
    have hf1 : Continuous fun z : (ℝ × ℝ) × ℝ ↦ f z.2 z.1.1 :=
      (Complex.continuous_ofReal.comp (hE_cont.comp (continuous_fst.comp continuous_fst))).mul
        (by fun_prop)
    have hf2 : Continuous fun z : (ℝ × ℝ) × ℝ ↦ starRingEnd ℂ (f z.2 z.1.2) :=
      Complex.continuous_conj.comp
        ((Complex.continuous_ofReal.comp (hE_cont.comp (continuous_snd.comp continuous_fst))).mul
          (by fun_prop))
    exact (hf1.mul hf2).mul (Complex.continuous_ofReal.comp (by fun_prop))
  have hH_dom : Integrable (fun z : (ℝ × ℝ) × ℝ ↦ (|g z.1.1| * |g z.1.2|) * Real.exp (-z.2 ^ 2))
      ((μ.prod μ).prod volume) :=
    (h_abs_int.mul_prod h_abs_int).mul_prod hgauss_int
  refine hH_dom.mono' hH_cont.stronglyMeasurable.aestronglyMeasurable ?_
  refine Eventually.of_forall fun ⟨⟨t₁, t₂⟩, α⟩ ↦ ?_
  dsimp only [Function.uncurry_apply_pair, H, f]
  rw [norm_mul, norm_mul, Complex.norm_conj, norm_zetaRemainder_complex_integrand,
    norm_zetaRemainder_complex_integrand, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  dsimp only [g, E]
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-δ * t₁)),
    abs_of_pos (Real.exp_pos (-δ * t₂))]

private lemma integral_norm_zetaRemainderLaplace_sq_mul_exp_eq {δ : ℝ} (hδ : 0 < δ) :
    let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
    let g : ℝ → ℝ := fun t ↦ (zetaMeanSq t - hardyLittlewoodMain t) * Real.exp (-δ * t)
    Integrable (fun p : ℝ × ℝ ↦
      g p.1 * g p.2 * (Real.sqrt Real.pi * Real.exp (-(p.2 - p.1) ^ 2 / 4))) (μ.prod μ) ∧
    (∫ α : ℝ, ‖zetaRemainderLaplace δ α‖ ^ 2 * Real.exp (-α ^ 2)) =
      ∫ p : ℝ × ℝ,
        g p.1 * g p.2 * (Real.sqrt Real.pi * Real.exp (-(p.2 - p.1) ^ 2 / 4)) ∂(μ.prod μ) := by
  intro μ g
  let E : ℝ → ℝ := fun t ↦ zetaMeanSq t - hardyLittlewoodMain t
  let f : ℝ → ℝ → ℂ := fun α t ↦
    ((E t : ℝ) : ℂ) * Complex.exp (-((δ : ℂ) + (α : ℂ) * Complex.I) * (t : ℂ))
  let H : ℝ × ℝ → ℝ → ℂ := fun p α ↦
    f α p.1 * starRingEnd ℂ (f α p.2) * (Real.exp (-α ^ 2) : ℂ)
  have hH_int : Integrable H.uncurry ((μ.prod μ).prod volume) :=
    integrable_zetaRemainder_prod_kernel hδ
  have h_inner_p : ∀ p : ℝ × ℝ,
      ∫ α : ℝ, H p α =
        ((g p.1 * g p.2 * (Real.sqrt Real.pi * Real.exp (-(p.2 - p.1) ^ 2 / 4)) : ℝ) : ℂ) := by
    intro p
    have heq : (fun α : ℝ ↦ H p α) = fun α : ℝ ↦
        ((g p.1 * g p.2 : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((p.2 - p.1 : ℝ) : ℂ) * (α : ℂ)) *
            Complex.exp (-(1 : ℂ) * (α : ℂ) ^ 2)) :=
      funext (zetaRemainder_prod_kernel_eq δ p)
    rw [heq, integral_const_mul, fourier_gaussian_kernel_eval p.1 p.2, ← Complex.ofReal_mul]
  have hint_prod_real : Integrable (fun p : ℝ × ℝ ↦
      g p.1 * g p.2 * (Real.sqrt Real.pi * Real.exp (-(p.2 - p.1) ^ 2 / 4))) (μ.prod μ) := by
    have h_inner_p_re : (fun p : ℝ × ℝ ↦
          g p.1 * g p.2 * (Real.sqrt Real.pi * Real.exp (-(p.2 - p.1) ^ 2 / 4))) =
        fun p : ℝ × ℝ ↦ (∫ α : ℝ, H p α).re := by
      ext p
      rw [h_inner_p p, Complex.ofReal_re]
    rw [h_inner_p_re]
    exact hH_int.integral_prod_left.re
  refine ⟨hint_prod_real, ?_⟩
  have h_alpha_eq : ∀ α : ℝ,
      ∫ p : ℝ × ℝ, H p α ∂(μ.prod μ) =
        ((‖zetaRemainderLaplace δ α‖ ^ 2 * Real.exp (-α ^ 2) : ℝ) : ℂ) := by
    intro α
    have hprod_mul : ∫ p : ℝ × ℝ, f α p.1 * starRingEnd ℂ (f α p.2) ∂(μ.prod μ) =
        (∫ t₁ : ℝ, f α t₁ ∂μ) * ∫ t₂ : ℝ, starRingEnd ℂ (f α t₂) ∂μ :=
      MeasureTheory.integral_prod_mul (μ := μ) (ν := μ) (f α) (fun t₂ ↦ starRingEnd ℂ (f α t₂))
    have hre_norm : (∫ t₁ : ℝ, f α t₁ ∂μ) * ∫ t₂ : ℝ, starRingEnd ℂ (f α t₂) ∂μ =
        ((‖zetaRemainderLaplace δ α‖ ^ 2 : ℝ) : ℂ) := by
      rw [integral_conj]
      change zetaRemainderLaplace δ α * starRingEnd ℂ (zetaRemainderLaplace δ α) =
        ((‖zetaRemainderLaplace δ α‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.mul_conj', Complex.ofReal_pow]
    calc
      ∫ p : ℝ × ℝ, H p α ∂(μ.prod μ)
          = (∫ p : ℝ × ℝ, f α p.1 * starRingEnd ℂ (f α p.2) ∂(μ.prod μ)) *
              (Real.exp (-α ^ 2) : ℂ) := by
            dsimp only [H]
            rw [integral_mul_const]
      _ = ((‖zetaRemainderLaplace δ α‖ ^ 2 : ℝ) : ℂ) * (Real.exp (-α ^ 2) : ℂ) := by
            rw [hprod_mul, hre_norm]
      _ = ((‖zetaRemainderLaplace δ α‖ ^ 2 * Real.exp (-α ^ 2) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul]
  have h_swap := MeasureTheory.integral_integral_swap hH_int
  have h_lhs_c : ((∫ α : ℝ, ‖zetaRemainderLaplace δ α‖ ^ 2 * Real.exp (-α ^ 2) : ℝ) : ℂ) =
      ∫ α : ℝ, ∫ p : ℝ × ℝ, H p α ∂(μ.prod μ) := by
    have hof : ((∫ α : ℝ, ‖zetaRemainderLaplace δ α‖ ^ 2 * Real.exp (-α ^ 2) : ℝ) : ℂ) =
        ∫ α : ℝ, ((‖zetaRemainderLaplace δ α‖ ^ 2 * Real.exp (-α ^ 2) : ℝ) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ) (μ := volume)
        (f := fun α : ℝ ↦ ‖zetaRemainderLaplace δ α‖ ^ 2 * Real.exp (-α ^ 2))).symm
    rw [hof]
    exact integral_congr_ae (Eventually.of_forall fun α ↦ (h_alpha_eq α).symm)
  have h_rhs_c : (∫ p : ℝ × ℝ, (∫ α : ℝ, H p α) ∂(μ.prod μ)) =
      ((∫ p : ℝ × ℝ,
          g p.1 * g p.2 * (Real.sqrt Real.pi * Real.exp (-(p.2 - p.1) ^ 2 / 4))
            ∂(μ.prod μ) : ℝ) : ℂ) := by
    have hof : (∫ p : ℝ × ℝ,
          ((g p.1 * g p.2 * (Real.sqrt Real.pi * Real.exp (-(p.2 - p.1) ^ 2 / 4)) : ℝ) : ℂ)
            ∂(μ.prod μ)) =
        ((∫ p : ℝ × ℝ,
            g p.1 * g p.2 * (Real.sqrt Real.pi * Real.exp (-(p.2 - p.1) ^ 2 / 4))
              ∂(μ.prod μ) : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ) (μ := μ.prod μ)
        (f := fun p : ℝ × ℝ ↦
          g p.1 * g p.2 * (Real.sqrt Real.pi * Real.exp (-(p.2 - p.1) ^ 2 / 4)))
    rw [← hof]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ h_inner_p p)
  exact Complex.ofReal_inj.mp (h_lhs_c.trans (h_swap.symm.trans h_rhs_c))

private lemma integral_gaussian_shift_prod_le {δ : ℝ} (hδ : 0 < δ) :
    let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
    let g : ℝ → ℝ := fun t ↦ (zetaMeanSq t - hardyLittlewoodMain t) * Real.exp (-δ * t)
    ∫ p : ℝ × ℝ, g p.1 ^ 2 * Real.exp (-(p.2 - p.1) ^ 2 / 4) ∂(μ.prod μ) ≤
      (2 * Real.sqrt Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ),
          (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t) := by
  intro μ g
  let F₁ : ℝ × ℝ → ℝ := fun p ↦ g p.1 ^ 2 * Real.exp (-(p.2 - p.1) ^ 2 / 4)
  have hint_sq1 : Integrable F₁ (μ.prod μ) := integrable_gaussian_shift_prod hδ
  rw [integral_prod F₁ hint_sq1]
  have h_inner_le : ∀ t₁ : ℝ,
      ∫ t₂ : ℝ, F₁ (t₁, t₂) ∂μ ≤ (2 * Real.sqrt Real.pi) * g t₁ ^ 2 := by
    intro t₁
    dsimp only [F₁]
    rw [integral_const_mul]
    have h_gauss : Integrable (fun t₂ : ℝ ↦ Real.exp (-(t₂ - t₁) ^ 2 / 4)) volume := by
      have h0 : Integrable (fun u : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * u ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by norm_num)
      have heq : (fun t₂ : ℝ ↦ Real.exp (-(t₂ - t₁) ^ 2 / 4)) =
          fun t₂ : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * (t₂ - t₁) ^ 2) := by
        ext t₂; congr 1; ring
      rw [heq]; exact h0.comp_sub_right t₁
    have hset_le : ∫ t₂ : ℝ, Real.exp (-(t₂ - t₁) ^ 2 / 4) ∂μ ≤
        ∫ t₂ : ℝ, Real.exp (-(t₂ - t₁) ^ 2 / 4) :=
      setIntegral_le_integral h_gauss (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    have heval : ∫ t₂ : ℝ, Real.exp (-(t₂ - t₁) ^ 2 / 4) = 2 * Real.sqrt Real.pi := by
      have heq : (fun t₂ : ℝ ↦ Real.exp (-(t₂ - t₁) ^ 2 / 4)) =
          fun t₂ : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * (t₂ - t₁) ^ 2) := by
        ext t₂; congr 1; ring
      rw [heq, integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * u ^ 2)) t₁,
        integral_gaussian (1 / 4 : ℝ), div_div_eq_mul_div, div_one,
        show Real.pi * 4 = 2 ^ 2 * Real.pi by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq zero_le_two]
    calc
      g t₁ ^ 2 * ∫ t₂ : ℝ, Real.exp (-(t₂ - t₁) ^ 2 / 4) ∂μ
          ≤ g t₁ ^ 2 * (2 * Real.sqrt Real.pi) :=
          mul_le_mul_of_nonneg_left (hset_le.trans_eq heval) (sq_nonneg _)
      _ = 2 * Real.sqrt Real.pi * g t₁ ^ 2 := by ring
  have hg_sq_eq : (fun t : ℝ ↦ g t ^ 2) =
      fun t : ℝ ↦ (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t) := by
    ext t
    dsimp only [g]
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  have hg_sq_int : Integrable (fun t : ℝ ↦ g t ^ 2) μ := by
    rw [hg_sq_eq]; exact integrableOn_zetaRemainder_sq_mul_exp hδ
  have h_outer := integral_mono hint_sq1.integral_prod_left (hg_sq_int.const_mul _) h_inner_le
  rw [integral_const_mul, hg_sq_eq] at h_outer
  exact h_outer

/-- Unconditional Gaussian-smoothed Plancherel energy inequality: for every `δ > 0` and `a ≤ b`,
`∫ α in a..b, ‖zetaRemainderLaplace δ α‖ ^ 2 * exp (-α ^ 2)
  ≤ 2 * π * ∫ t in Ioi 0, (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * exp (-2 * δ * t)`. -/
theorem intervalIntegral_norm_zetaRemainderLaplace_sq_le
    {δ a b : ℝ} (hδ : 0 < δ) (hab : a ≤ b) :
    ∫ α in a..b, ‖zetaRemainderLaplace δ α‖ ^ 2 * Real.exp (-α ^ 2) ≤
      2 * Real.pi *
        ∫ t in Set.Ioi (0 : ℝ),
          (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let g : ℝ → ℝ := fun t ↦ (zetaMeanSq t - hardyLittlewoodMain t) * Real.exp (-δ * t)
  let Kker : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt Real.pi * Real.exp (-(p.2 - p.1) ^ 2 / 4)
  let F₁ : ℝ × ℝ → ℝ := fun p ↦ g p.1 ^ 2 * Real.exp (-(p.2 - p.1) ^ 2 / 4)
  have h_dom_α := integrable_norm_zetaRemainderLaplace_sq_mul_exp hδ
  have h_interval_le : ∫ α in a..b, ‖zetaRemainderLaplace δ α‖ ^ 2 * Real.exp (-α ^ 2) ≤
      ∫ α : ℝ, ‖zetaRemainderLaplace δ α‖ ^ 2 * Real.exp (-α ^ 2) := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_le_integral h_dom_α
      (Eventually.of_forall fun α ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  obtain ⟨hint_prod_real, h_lhs_eq⟩ := integral_norm_zetaRemainderLaplace_sq_mul_exp_eq hδ
  have hint_sq1 : Integrable F₁ (μ.prod μ) := integrable_gaussian_shift_prod hδ
  have hint_sq2 : Integrable (fun p : ℝ × ℝ ↦ g p.2 ^ 2 * Real.exp (-(p.2 - p.1) ^ 2 / 4))
      (μ.prod μ) := by
    have hswap_eq : (fun p : ℝ × ℝ ↦ g p.2 ^ 2 * Real.exp (-(p.2 - p.1) ^ 2 / 4)) =
        F₁ ∘ Prod.swap := by
      ext ⟨t₁, t₂⟩
      dsimp only [F₁, Function.comp_apply, Prod.swap]
      have hsub : (t₁ - t₂) ^ 2 = (t₂ - t₁) ^ 2 := by ring
      rw [hsub]
    rw [hswap_eq]
    exact hint_sq1.swap
  have hint_upper : Integrable
      (fun p : ℝ × ℝ ↦ ((g p.1 ^ 2 + g p.2 ^ 2) / 2) * Kker p) (μ.prod μ) := by
    have heq : (fun p : ℝ × ℝ ↦ ((g p.1 ^ 2 + g p.2 ^ 2) / 2) * Kker p) =
        fun p : ℝ × ℝ ↦
          (Real.sqrt Real.pi / 2) * F₁ p +
          (Real.sqrt Real.pi / 2) * (g p.2 ^ 2 * Real.exp (-(p.2 - p.1) ^ 2 / 4)) := by
      ext p; dsimp only [Kker, F₁]; ring
    rw [heq]
    exact (hint_sq1.const_mul _).add (hint_sq2.const_mul _)
  have h_ptwise : ∀ p : ℝ × ℝ, g p.1 * g p.2 * Kker p ≤ ((g p.1 ^ 2 + g p.2 ^ 2) / 2) * Kker p := by
    intro p
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    nlinarith [sq_nonneg (g p.1 - g p.2)]
  have h_int_mono : ∫ p : ℝ × ℝ, g p.1 * g p.2 * Kker p ∂(μ.prod μ) ≤
      ∫ p : ℝ × ℝ, ((g p.1 ^ 2 + g p.2 ^ 2) / 2) * Kker p ∂(μ.prod μ) :=
    integral_mono hint_prod_real hint_upper h_ptwise
  have h_int_split :
      ∫ p : ℝ × ℝ, ((g p.1 ^ 2 + g p.2 ^ 2) / 2) * Kker p ∂(μ.prod μ) =
        Real.sqrt Real.pi * ∫ p : ℝ × ℝ, F₁ p ∂(μ.prod μ) := by
    have heq : (fun p : ℝ × ℝ ↦ ((g p.1 ^ 2 + g p.2 ^ 2) / 2) * Kker p) =
        fun p : ℝ × ℝ ↦
          (Real.sqrt Real.pi / 2) * F₁ p +
          (Real.sqrt Real.pi / 2) * (g p.2 ^ 2 * Real.exp (-(p.2 - p.1) ^ 2 / 4)) := by
      ext p; dsimp only [Kker, F₁]; ring
    rw [heq, integral_add (hint_sq1.const_mul _) (hint_sq2.const_mul _),
      integral_const_mul, integral_const_mul]
    have h_symm : ∫ p : ℝ × ℝ, g p.2 ^ 2 * Real.exp (-(p.2 - p.1) ^ 2 / 4) ∂(μ.prod μ) =
        ∫ p : ℝ × ℝ, F₁ p ∂(μ.prod μ) := by
      have hswap_eq : (fun p : ℝ × ℝ ↦ g p.2 ^ 2 * Real.exp (-(p.2 - p.1) ^ 2 / 4)) =
          fun p : ℝ × ℝ ↦ F₁ p.swap := by
        ext ⟨t₁, t₂⟩
        dsimp only [F₁, Prod.swap]
        have hsub : (t₁ - t₂) ^ 2 = (t₂ - t₁) ^ 2 := by ring
        rw [hsub]
      rw [hswap_eq, integral_prod_swap F₁]
    rw [h_symm]
    ring
  have h_eval_sq1 := integral_gaussian_shift_prod_le hδ
  have hsqrt_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hpi_factor : Real.sqrt Real.pi * (2 * Real.sqrt Real.pi) = 2 * Real.pi := by
    calc
      Real.sqrt Real.pi * (2 * Real.sqrt Real.pi)
          = 2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) := by ring
      _ = 2 * Real.pi := by rw [hsqrt_sq]
  calc
    ∫ α in a..b, ‖zetaRemainderLaplace δ α‖ ^ 2 * Real.exp (-α ^ 2)
        ≤ ∫ α : ℝ, ‖zetaRemainderLaplace δ α‖ ^ 2 * Real.exp (-α ^ 2) := h_interval_le
    _ = ∫ p : ℝ × ℝ, g p.1 * g p.2 * Kker p ∂(μ.prod μ) := h_lhs_eq
    _ ≤ ∫ p : ℝ × ℝ, ((g p.1 ^ 2 + g p.2 ^ 2) / 2) * Kker p ∂(μ.prod μ) := h_int_mono
    _ = Real.sqrt Real.pi * ∫ p : ℝ × ℝ, F₁ p ∂(μ.prod μ) := h_int_split
    _ ≤ Real.sqrt Real.pi * ((2 * Real.sqrt Real.pi) *
          ∫ t in Set.Ioi (0 : ℝ),
            (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t)) :=
        mul_le_mul_of_nonneg_left h_eval_sq1 (Real.sqrt_nonneg _)
    _ = 2 * Real.pi *
          ∫ t in Set.Ioi (0 : ℝ),
            (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t) := by
        rw [← mul_assoc, hpi_factor]

/-- Under `E(T) = o(T ^ (1/4))`, the smoothed-band integral
`∫ α in √δ..(3/2)√δ, ‖zetaRemainderLaplace δ α‖ ^ 2` is `o(δ ^ (-(3/2)))` as `δ → 0+`. -/
theorem intervalIntegral_norm_zetaRemainderLaplace_sq_isLittleO
    (hlo : (fun T : ℝ ↦ zetaMeanSq T - hardyLittlewoodMain T) =o[atTop]
      fun T : ℝ ↦ T ^ (1 / 4 : ℝ)) :
    (fun δ : ℝ ↦
        ∫ α in ((1 : ℝ) * √δ)..((3 / 2 : ℝ) * √δ), ‖zetaRemainderLaplace δ α‖ ^ 2)
      =o[𝓝[>] (0 : ℝ)] fun δ : ℝ ↦ δ ^ (-(3 / 2 : ℝ)) := by
  have hF_o := (integral_zetaRemainder_sq_mul_exp_isLittleO hlo).const_mul_left
    (2 * Real.pi * Real.exp 1)
  have hIoo_mem : Set.Ioo (0 : ℝ) (1 / 4) ∈ 𝓝[>] (0 : ℝ) := by
    rw [← Set.Ioi_inter_Iio]
    exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num)))
  have hBigO : (fun δ : ℝ ↦
        ∫ α in ((1 : ℝ) * √δ)..((3 / 2 : ℝ) * √δ), ‖zetaRemainderLaplace δ α‖ ^ 2)
      =O[𝓝[>] (0 : ℝ)] fun δ : ℝ ↦
        2 * Real.pi * Real.exp 1 *
          ∫ t in Set.Ioi (0 : ℝ),
            (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [hIoo_mem] with δ ⟨hδ_pos, hδ_lt⟩
    have hab : (1 : ℝ) * √δ ≤ (3 / 2 : ℝ) * √δ :=
      mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    have hcont : Continuous (zetaRemainderLaplace δ) := continuous_zetaRemainderLaplace hδ_pos
    have hint1 : IntervalIntegrable (fun α : ℝ ↦ ‖zetaRemainderLaplace δ α‖ ^ 2) volume
        ((1 : ℝ) * √δ) ((3 / 2 : ℝ) * √δ) :=
      (hcont.norm.pow 2).intervalIntegrable _ _
    have hint2 : IntervalIntegrable
        (fun α : ℝ ↦ ‖zetaRemainderLaplace δ α‖ ^ 2 * Real.exp (-α ^ 2)) volume
        ((1 : ℝ) * √δ) ((3 / 2 : ℝ) * √δ) :=
      ((hcont.norm.pow 2).mul (by fun_prop)).intervalIntegrable _ _
    have hmono : ∫ α in ((1 : ℝ) * √δ)..((3 / 2 : ℝ) * √δ),
          Real.exp (-1) * ‖zetaRemainderLaplace δ α‖ ^ 2 ≤
        ∫ α in ((1 : ℝ) * √δ)..((3 / 2 : ℝ) * √δ),
          ‖zetaRemainderLaplace δ α‖ ^ 2 * Real.exp (-α ^ 2) := by
      refine intervalIntegral.integral_mono_on hab (hint1.const_mul _) hint2 fun α hα ↦ ?_
      have hα_nn : 0 ≤ α := (mul_nonneg zero_le_one (Real.sqrt_nonneg _)).trans hα.1
      have hα_sq : α ^ 2 ≤ 1 := by
        have h1 : α ^ 2 ≤ ((3 / 2 : ℝ) * √δ) ^ 2 := pow_le_pow_left₀ hα_nn hα.2 2
        have h2 : ((3 / 2 : ℝ) * √δ) ^ 2 = (9 / 4 : ℝ) * δ := by
          rw [mul_pow, Real.sq_sqrt hδ_pos.le]; norm_num
        linarith
      have hexp : Real.exp (-1) ≤ Real.exp (-α ^ 2) := Real.exp_le_exp.mpr (by linarith)
      calc
        Real.exp (-1) * ‖zetaRemainderLaplace δ α‖ ^ 2
            = ‖zetaRemainderLaplace δ α‖ ^ 2 * Real.exp (-1) := mul_comm _ _
        _ ≤ ‖zetaRemainderLaplace δ α‖ ^ 2 * Real.exp (-α ^ 2) :=
            mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hle := hmono.trans (intervalIntegral_norm_zetaRemainderLaplace_sq_le hδ_pos hab)
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos 1).le
    have hexp_cancel : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [← mul_assoc, hexp_cancel, one_mul] at hmul
    have hlhs_nn : 0 ≤ ∫ α in ((1 : ℝ) * √δ)..((3 / 2 : ℝ) * √δ),
        ‖zetaRemainderLaplace δ α‖ ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hrhs_nn : 0 ≤ 2 * Real.pi * Real.exp 1 *
        ∫ t in Set.Ioi (0 : ℝ),
          (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t) := by
      refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ ?_)
      exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hlhs_nn, Real.norm_of_nonneg hrhs_nn]
    have hmul' : ∫ α in ((1 : ℝ) * √δ)..((3 / 2 : ℝ) * √δ), ‖zetaRemainderLaplace δ α‖ ^ 2 ≤
        1 * (2 * Real.pi * Real.exp 1 *
          ∫ t in Set.Ioi (0 : ℝ),
            (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t)) := by
      calc
        ∫ α in ((1 : ℝ) * √δ)..((3 / 2 : ℝ) * √δ), ‖zetaRemainderLaplace δ α‖ ^ 2
            ≤ Real.exp 1 * (2 * Real.pi *
                ∫ t in Set.Ioi (0 : ℝ),
                  (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t)) := hmul
        _ = 1 * (2 * Real.pi * Real.exp 1 *
              ∫ t in Set.Ioi (0 : ℝ),
                (zetaMeanSq t - hardyLittlewoodMain t) ^ 2 * Real.exp (-2 * δ * t)) := by ring
    exact hmul'
  exact hBigO.trans_isLittleO hF_o

end

end PaperLib.RiemannZeta
