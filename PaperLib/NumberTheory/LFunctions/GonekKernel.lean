module

public import PaperLib.NumberTheory.LFunctions.FunctionalFactor

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Gamma.Log
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Oscillatory Kernel and Away-from-Saddle Bounds for Gonek's Integral

This module defines Gonek's oscillatory vertical integral `RiemannZeta.gonekIntegral` for
`r ^ (-s) * functionalFactor (1 - s)` along `Re(s) = c` from `1` to `T`, together with its
Stirling amplitude/phase decomposition (`gonekAmp`, `gonekPhase`, `gonekErr`, `gonekIntegrand`),
the uniform `O(t⁻²)` remainder-derivative estimate via `TauCeti.logGamma` and sectorial digamma
bounds, compact-interval estimates, and away-from-saddle integration-by-parts bounds.

## Main declarations

* `RiemannZeta.gonekIntegral`, `RiemannZeta.gonekIntegral_def`, `RiemannZeta.gonekIntegral_one`:
  definition and endpoint normalization of Gonek's oscillatory functional-factor integral.
* `RiemannZeta.gonekAmp`, `RiemannZeta.gonekAmp_def`, `RiemannZeta.gonekAmp_nonneg`,
  `RiemannZeta.gonekAmp_le_rpow`, `RiemannZeta.hasDerivAt_gonekAmp`:
  Stirling amplitude function, nonnegativity, upper bound, and derivative.
* `RiemannZeta.gonekPhase`, `RiemannZeta.gonekPhase_def`, `RiemannZeta.hasDerivAt_gonekPhase`,
  `RiemannZeta.hasDerivAt_exp_I_gonekPhase`, `RiemannZeta.intervalIntegrable_exp_I_gonekPhase`:
  stationary-phase function `t * log (t / t₀) - t` and oscillatory exponential regularity.
* `RiemannZeta.gonekErr`, `RiemannZeta.functionalFactor_one_sub_eq_mul_one_add_gonekErr`,
  `RiemannZeta.gonekErr_eq_functionalFactor_div_sub_one`, `RiemannZeta.exists_norm_gonekErr_le`,
  `RiemannZeta.continuousOn_gonekErr`:
  explicit Stirling remainder `E(c, t)`, exact multiplicative and ratio characterizations, and
  uniform `O(t⁻¹)` bound on `c ∈ [1 / 100, 2]`, `t ≥ 1`.
* `RiemannZeta.gonekIntegrand`, `RiemannZeta.gonekIntegrand_def`,
  `RiemannZeta.intervalIntegrable_gonekIntegrand`, `RiemannZeta.norm_gonekIntegral_sub_eq`:
  factored integrand and exact norm identity extracting `r ^ (-c)`.
* `RiemannZeta.norm_integral_compact_le`, `RiemannZeta.norm_integral_mul_exp_phase_ibp`,
  `RiemannZeta.norm_integral_exp_phase_ibp_le`, `RiemannZeta.norm_integral_away_from_saddle_le`:
  compact-interval, phase integration-by-parts, and away-from-saddle estimates.

## References

* William Banks, *The Generalized Riemann Hypothesis from zeros of the zeta function*,
  arXiv:2303.09510 (2023) (source licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Set Topology MeasureTheory
open scoped Interval

namespace RiemannZeta

/-! ### 1. Definition and basic identities -/

/-- Gonek's oscillatory functional-factor integral
`((2 * π)⁻¹ : ℂ) * ∫ t in (1 : ℝ)..T, (r : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) *
functionalFactor (1 - ((c : ℂ) + (t : ℂ) * I))`. -/
@[expose]
noncomputable def gonekIntegral (r c T : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t in (1 : ℝ)..T,
      (r : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) * functionalFactor (1 - ((c : ℂ) + (t : ℂ) * I))

/-- Definitional expansion of `RiemannZeta.gonekIntegral`. -/
theorem gonekIntegral_def (r c T : ℝ) :
    gonekIntegral r c T =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (1 : ℝ)..T,
          (r : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) *
            functionalFactor (1 - ((c : ℂ) + (t : ℂ) * I)) :=
  rfl

/-- At `T = 1`, `RiemannZeta.gonekIntegral` vanishes identically. -/
@[simp, grind =]
theorem gonekIntegral_one (r c : ℝ) : gonekIntegral r c 1 = 0 := by
  simp [gonekIntegral_def]

/-! ### 2. Stirling expansion, remainder derivative, and algebraic factorization -/

/-- Stirling amplitude `(2 * π)⁻¹ * (t / (2 * π)) ^ (c - 1 / 2)`. -/
@[expose]
noncomputable def gonekAmp (c t : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * (t / (2 * Real.pi)) ^ (c - 1 / 2)

/-- Definitional expansion of `RiemannZeta.gonekAmp`. -/
theorem gonekAmp_def (c t : ℝ) :
    gonekAmp c t = (2 * Real.pi)⁻¹ * (t / (2 * Real.pi)) ^ (c - 1 / 2) :=
  rfl

/-- Stationary-phase function `t * log (t / t₀) - t` centered at `t₀ = 2 * π * r`. -/
@[expose]
noncomputable def gonekPhase (t₀ t : ℝ) : ℝ :=
  t * Real.log (t / t₀) - t

/-- Definitional expansion of `RiemannZeta.gonekPhase`. -/
theorem gonekPhase_def (t₀ t : ℝ) :
    gonekPhase t₀ t = t * Real.log (t / t₀) - t :=
  rfl

private noncomputable def gonekLead (c t : ℝ) : ℂ :=
  Complex.exp (-I * (Real.pi : ℂ) / 4) * (((t / (2 * Real.pi)) ^ (c - 1 / 2) : ℝ) : ℂ) *
    Complex.exp (I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ))

private noncomputable def gonekDeltaA (c t : ℝ) : ℂ :=
  TauCeti.logGamma ((c : ℂ) + (t : ℂ) * I) -
    ((c : ℂ) + (t : ℂ) * I) * (Real.log (2 * Real.pi) : ℂ) -
    I * (Real.pi : ℂ) * ((c : ℂ) + (t : ℂ) * I) / 2

private noncomputable def gonekDeltaM (c t : ℝ) : ℂ :=
  ((c - 1 / 2 : ℝ) : ℂ) * (Real.log (t / (2 * Real.pi)) : ℂ) +
    I * ((t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ) - (Real.pi : ℂ) / 4)

private noncomputable def gonekDelta (c t : ℝ) : ℂ :=
  gonekDeltaA c t - gonekDeltaM c t

/-- Explicit relative Stirling remainder `E(c, t)` satisfying, for `0 < t`,
`functionalFactor (1 - (c + t * I)) = exp (-I * π / 4) * (t / (2 * π)) ^ (c - 1 / 2) *
exp (I * t * log (t / (2 * π * exp 1))) * (1 + gonekErr c t)`. -/
noncomputable def gonekErr (c t : ℝ) : ℂ :=
  (Complex.exp (gonekDelta c t) - 1) +
    Complex.exp (gonekDelta c t) * Complex.exp (I * (Real.pi : ℂ) * ((c : ℂ) + (t : ℂ) * I))

private lemma gonekErr_def (c t : ℝ) :
    gonekErr c t =
      (Complex.exp (gonekDelta c t) - 1) +
        Complex.exp (gonekDelta c t) *
          Complex.exp (I * (Real.pi : ℂ) * ((c : ℂ) + (t : ℂ) * I)) :=
  rfl

/-- Factored oscillatory integrand `(gonekAmp c t : ℂ) * exp (I * gonekPhase t₀ t) *
(1 + gonekErr c t)`. -/
@[expose]
noncomputable def gonekIntegrand (c t₀ t : ℝ) : ℂ :=
  (gonekAmp c t : ℂ) * Complex.exp (I * (gonekPhase t₀ t : ℂ)) * (1 + gonekErr c t)

/-- Definitional expansion of `RiemannZeta.gonekIntegrand`. -/
theorem gonekIntegrand_def (c t₀ t : ℝ) :
    gonekIntegrand c t₀ t =
      (gonekAmp c t : ℂ) * Complex.exp (I * (gonekPhase t₀ t : ℂ)) * (1 + gonekErr c t) :=
  rfl

/-- Nonnegativity of `RiemannZeta.gonekAmp` for `0 ≤ t`. -/
theorem gonekAmp_nonneg {c t : ℝ} (ht : 0 ≤ t) : 0 ≤ gonekAmp c t := by
  rw [gonekAmp_def]
  positivity

/-- Upper bound `gonekAmp c t ≤ t ^ (c - 1 / 2)` for `1 / 100 ≤ c` and `0 < t`. -/
theorem gonekAmp_le_rpow {c t : ℝ} (hc : 1 / 100 ≤ c) (ht : 0 < t) :
    gonekAmp c t ≤ t ^ (c - 1 / 2) := by
  rw [gonekAmp_def]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hsplit : (t / (2 * Real.pi)) ^ (c - 1 / 2) =
      (2 * Real.pi) ^ (1 / 2 - c) * t ^ (c - 1 / 2) := by
    rw [Real.div_rpow ht.le h2pi_pos.le, div_eq_mul_inv, ← Real.rpow_neg h2pi_pos.le, mul_comm]
    congr 2; ring
  rw [hsplit, ← mul_assoc]
  have hcoeff : (2 * Real.pi)⁻¹ * (2 * Real.pi) ^ (1 / 2 - c) ≤ 1 := by
    rw [← Real.rpow_neg_one (2 * Real.pi), ← Real.rpow_add h2pi_pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos h2pi_ge1 (by linarith)
  exact mul_le_of_le_one_left (Real.rpow_nonneg ht.le _) hcoeff

private lemma rpow_sub_half_le_add_one {c t T : ℝ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    t ^ (c - 1 / 2) ≤ T ^ (c - 1 / 2) + 1 := by
  rcases le_or_gt (1 / 2) c with hc_ge | hc_lt
  · have h1 : t ^ (c - 1 / 2) ≤ T ^ (c - 1 / 2) :=
      Real.rpow_le_rpow (by linarith) htT (by linarith)
    linarith
  · have h1 : t ^ (c - 1 / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
    have h2 : 0 ≤ T ^ (c - 1 / 2) := Real.rpow_nonneg (by linarith) _
    linarith

private lemma gonekLead_eq_exp {c t : ℝ} (ht : 0 < t) :
    gonekLead c t = Complex.exp (gonekDeltaM c t) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpow : (((t / (2 * Real.pi)) ^ (c - 1 / 2) : ℝ) : ℂ) =
      Complex.exp (((c - 1 / 2 : ℝ) : ℂ) * (Real.log (t / (2 * Real.pi)) : ℂ)) := by
    rw [Real.rpow_def_of_pos (div_pos ht h2pi_pos), Complex.ofReal_exp, Complex.ofReal_mul]
    congr 1; ring
  dsimp [gonekLead, gonekDeltaM]
  rw [hpow, mul_comm (Complex.exp (-I * (Real.pi : ℂ) / 4)) _, mul_assoc,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1; ring

private lemma gonekLead_ne_zero {c t : ℝ} (ht : 0 < t) : gonekLead c t ≠ 0 := by
  rw [gonekLead_eq_exp ht]
  exact Complex.exp_ne_zero _

private lemma functionalFactor_one_sub_eq_exp_gonekDeltaA {c t : ℝ} (ht : 0 < t) :
    functionalFactor (1 - ((c : ℂ) + (t : ℂ) * I)) =
      Complex.exp (gonekDeltaA c t) *
        (1 + Complex.exp (I * (Real.pi : ℂ) * ((c : ℂ) + (t : ℂ) * I))) := by
  set s : ℂ := (c : ℂ) + (t : ℂ) * I
  have hs_ne : ∀ n : ℕ, s ≠ -(2 * (n : ℂ) + 1) := fun n h ↦ by
    have him := congrArg Complex.im h
    simp [s] at him
    linarith
  have hslit : s ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa [s] using ht.ne'))
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hcpow : (2 * (Real.pi : ℂ)) ^ (-s) =
      Complex.exp (-s * (Real.log (2 * Real.pi) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero h2pi_ne,
      show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log h2pi_pos.le, mul_comm]
  have hcos : (2 : ℂ) * Complex.cos ((Real.pi : ℂ) * s / 2) =
      Complex.exp (-I * (Real.pi : ℂ) * s / 2) * (1 + Complex.exp (I * (Real.pi : ℂ) * s)) := by
    rw [Complex.cos, mul_div_cancel₀ _ two_ne_zero]
    symm
    rw [mul_add, mul_one, ← Complex.exp_add, add_comm]
    congr 1 <;> congr 1 <;> ring
  rw [functionalFactor_one_sub_eq hs_ne, ← TauCeti.exp_logGamma hslit, hcpow]
  calc 2 * Complex.exp (-s * (Real.log (2 * Real.pi) : ℂ)) *
        Complex.exp (TauCeti.logGamma s) * Complex.cos ((Real.pi : ℂ) * s / 2)
      = Complex.exp (TauCeti.logGamma s) * Complex.exp (-s * (Real.log (2 * Real.pi) : ℂ)) *
          ((2 : ℂ) * Complex.cos ((Real.pi : ℂ) * s / 2)) := by ring
    _ = Complex.exp (gonekDeltaA c t) * (1 + Complex.exp (I * (Real.pi : ℂ) * s)) := by
          dsimp [gonekDeltaA]
          rw [hcos, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
          congr 2; ring

private lemma one_add_gonekErr_eq (c t : ℝ) :
    1 + gonekErr c t =
      Complex.exp (gonekDelta c t) *
        (1 + Complex.exp (I * (Real.pi : ℂ) * ((c : ℂ) + (t : ℂ) * I))) := by
  rw [gonekErr_def]
  ring

private lemma functionalFactor_one_sub_eq_gonekLead_mul {c t : ℝ} (ht : 0 < t) :
    functionalFactor (1 - ((c : ℂ) + (t : ℂ) * I)) = gonekLead c t * (1 + gonekErr c t) := by
  rw [functionalFactor_one_sub_eq_exp_gonekDeltaA ht, gonekLead_eq_exp ht, one_add_gonekErr_eq,
    ← mul_assoc, ← Complex.exp_add]
  congr 2
  dsimp [gonekDelta]
  ring

private lemma gonekErr_eq_div_sub_one {c t : ℝ} (ht : 0 < t) :
    gonekErr c t = functionalFactor (1 - ((c : ℂ) + (t : ℂ) * I)) / gonekLead c t - 1 := by
  rw [functionalFactor_one_sub_eq_gonekLead_mul ht, mul_div_cancel_left₀ _ (gonekLead_ne_zero ht),
    add_sub_cancel_left]

/-- Multiplicative Stirling factorization of `functionalFactor (1 - (c + t * I))` for `0 < t` into
its explicit leading oscillatory factor times `1 + gonekErr c t`. -/
theorem functionalFactor_one_sub_eq_mul_one_add_gonekErr {c t : ℝ} (ht : 0 < t) :
    functionalFactor (1 - ((c : ℂ) + (t : ℂ) * I)) =
      Complex.exp (-I * (Real.pi : ℂ) / 4) * (((t / (2 * Real.pi)) ^ (c - 1 / 2) : ℝ) : ℂ) *
        Complex.exp (I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ)) *
        (1 + gonekErr c t) :=
  functionalFactor_one_sub_eq_gonekLead_mul ht

/-- Ratio characterization of `RiemannZeta.gonekErr c t` for `0 < t` as the quotient of
`functionalFactor (1 - (c + t * I))` by its explicit Stirling leading factor minus `1`. -/
theorem gonekErr_eq_functionalFactor_div_sub_one {c t : ℝ} (ht : 0 < t) :
    gonekErr c t =
      functionalFactor (1 - ((c : ℂ) + (t : ℂ) * I)) /
        (Complex.exp (-I * (Real.pi : ℂ) / 4) * (((t / (2 * Real.pi)) ^ (c - 1 / 2) : ℝ) : ℂ) *
          Complex.exp (I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ))) - 1 :=
  gonekErr_eq_div_sub_one ht

/-- Uniform `O(t⁻¹)` norm bound on `RiemannZeta.gonekErr c t` for `c ∈ [1 / 100, 2]` and `1 ≤ t`.
-/
theorem exists_norm_gonekErr_le :
    ∃ C₀ > 0, ∀ c ∈ Set.Icc (1 / 100 : ℝ) 2, ∀ t : ℝ, 1 ≤ t → ‖gonekErr c t‖ ≤ C₀ / t := by
  obtain ⟨C₀, hC₀, h⟩ := exists_norm_functionalFactor_one_sub_div_sub_one_le (1 / 100) 2
  refine ⟨C₀, hC₀, fun c hc t ht ↦ ?_⟩
  rw [gonekErr_eq_div_sub_one (by linarith)]
  exact h c hc t ht

private lemma gonek_integrand_eq {r c t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ((r : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) *
          functionalFactor (1 - ((c : ℂ) + (t : ℂ) * I))) =
      ((r ^ (-c) : ℝ) : ℂ) * Complex.exp (-I * (Real.pi : ℂ) / 4) *
        gonekIntegrand c (2 * Real.pi * r) t := by
  have hrc : (r : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) =
      ((r ^ (-c) : ℝ) : ℂ) * Complex.exp (-I * (t : ℂ) * (Real.log r : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
      ← Complex.ofReal_log hr.le, Real.rpow_def_of_pos hr, Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  have hlog_eq : Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.log r =
      Real.log (t / (2 * Real.pi * r)) - 1 := by
    rw [Real.log_div ht.ne' (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp,
      Real.log_div ht.ne' (by positivity), Real.log_mul (by positivity) hr.ne']
    ring
  have hexp_eq : Complex.exp (-I * (t : ℂ) * (Real.log r : ℂ)) *
      Complex.exp (I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ)) =
      Complex.exp (I * (gonekPhase (2 * Real.pi * r) t : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    rw [gonekPhase_def]
    have hlogc : (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ) - (Real.log r : ℂ) =
        (Real.log (t / (2 * Real.pi * r)) : ℂ) - 1 := by
      exact_mod_cast hlog_eq
    push_cast
    linear_combination I * (t : ℂ) * hlogc
  rw [hrc, functionalFactor_one_sub_eq_gonekLead_mul ht, gonekIntegrand_def, gonekAmp_def]
  dsimp [gonekLead]
  calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ((((r ^ (-c) : ℝ) : ℂ) * Complex.exp (-I * (t : ℂ) * (Real.log r : ℂ))) *
          (Complex.exp (-I * (Real.pi : ℂ) / 4) *
            (((t / (2 * Real.pi)) ^ (c - 1 / 2) : ℝ) : ℂ) *
            Complex.exp (I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ)) *
            (1 + gonekErr c t)))
      = ((r ^ (-c) : ℝ) : ℂ) * Complex.exp (-I * (Real.pi : ℂ) / 4) *
          ((((2 * Real.pi : ℝ)⁻¹ * ((t / (2 * Real.pi)) ^ (c - 1 / 2) : ℝ) : ℝ) : ℂ) *
            (Complex.exp (-I * (t : ℂ) * (Real.log r : ℂ)) *
              Complex.exp (I * (t : ℂ) * (Real.log (t / (2 * Real.pi * Real.exp 1)) : ℂ))) *
            (1 + gonekErr c t)) := by push_cast; ring
    _ = _ := by rw [hexp_eq]

/-- Exact factored norm identity extracting `r ^ (-c)` from
`gonekIntegral r c T - (if r ≤ T / (2 * π) then exp (-2 * π * I * r) else 0)`. -/
theorem norm_gonekIntegral_sub_eq {r c T : ℝ} (hr : 0 < r) (hT : 1 ≤ T) :
    ‖gonekIntegral r c T -
        (if r ≤ T / (2 * Real.pi) then Complex.exp (-2 * Real.pi * I * (r : ℂ)) else 0)‖ =
      r ^ (-c) *
        ‖(∫ t in (1 : ℝ)..T, gonekIntegrand c (2 * Real.pi * r) t) -
          (if 2 * Real.pi * r ≤ T then
            Complex.exp (I * (Real.pi : ℂ) / 4) * ((r ^ c : ℝ) : ℂ) *
              Complex.exp (-I * ((2 * Real.pi * r : ℝ) : ℂ))
          else 0)‖ := by
  have hcongr : (∫ t in (1 : ℝ)..T,
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ((r : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) *
          functionalFactor (1 - ((c : ℂ) + (t : ℂ) * I)))) =
      ∫ t in (1 : ℝ)..T,
        ((r ^ (-c) : ℝ) : ℂ) * Complex.exp (-I * (Real.pi : ℂ) / 4) *
          gonekIntegrand c (2 * Real.pi * r) t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT] at ht
    exact gonek_integrand_eq hr (by linarith [ht.1])
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hiff : r ≤ T / (2 * Real.pi) ↔ 2 * Real.pi * r ≤ T := by
    rw [le_div_iff₀ h2pi_pos, mul_comm]
  have hfac_target :
      (if r ≤ T / (2 * Real.pi) then Complex.exp (-2 * Real.pi * I * (r : ℂ)) else 0) =
        ((r ^ (-c) : ℝ) : ℂ) * Complex.exp (-I * (Real.pi : ℂ) / 4) *
          (if 2 * Real.pi * r ≤ T then
            Complex.exp (I * (Real.pi : ℂ) / 4) * ((r ^ c : ℝ) : ℂ) *
              Complex.exp (-I * ((2 * Real.pi * r : ℝ) : ℂ))
          else 0) := by
    simp only [hiff]
    split_ifs
    · have hrc : ((r ^ (-c) : ℝ) : ℂ) * ((r ^ c : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero,
          Complex.ofReal_one]
      have hexp4 : Complex.exp (-I * (Real.pi : ℂ) / 4) * Complex.exp (I * (Real.pi : ℂ) / 4) =
          1 := by
        rw [← Complex.exp_add, show -I * (Real.pi : ℂ) / 4 + I * (Real.pi : ℂ) / 4 = 0 by ring,
          Complex.exp_zero]
      calc Complex.exp (-2 * Real.pi * I * (r : ℂ))
          = 1 * 1 * Complex.exp (-I * ((2 * Real.pi * r : ℝ) : ℂ)) := by
            rw [one_mul, one_mul]; congr 1; push_cast; ring
        _ = (((r ^ (-c) : ℝ) : ℂ) * ((r ^ c : ℝ) : ℂ)) *
              (Complex.exp (-I * (Real.pi : ℂ) / 4) * Complex.exp (I * (Real.pi : ℂ) / 4)) *
              Complex.exp (-I * ((2 * Real.pi * r : ℝ) : ℂ)) := by rw [hrc, hexp4]
        _ = _ := by ring
    · ring
  rw [gonekIntegral_def, ← intervalIntegral.integral_const_mul, hcongr,
    intervalIntegral.integral_const_mul, hfac_target, ← mul_sub, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _),
    show -I * (Real.pi : ℂ) / 4 = ((-Real.pi / 4 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma abs_arg_add_mul_I_le {c t : ℝ} (ht : 0 < t) (hc : |c| ≤ t) :
    |((c : ℂ) + (t : ℂ) * I).arg| ≤ Real.pi - Real.pi / 4 := by
  set s : ℂ := (c : ℂ) + (t : ℂ) * I
  have him : 0 < s.im := by simpa [s] using ht
  have harg_eq : s.arg = Real.arccos (s.re / ‖s‖) := Complex.arg_of_im_pos him
  have harg_nn : 0 ≤ s.arg := harg_eq ▸ Real.arccos_nonneg _
  have hcos : Real.cos (3 * Real.pi / 4) ≤ s.re / ‖s‖ := by
    have hre : s.re = c := by simp [s]
    have hnorm : ‖s‖ = Real.sqrt (c ^ 2 + t ^ 2) := by
      simpa [s] using Complex.norm_add_mul_I c t
    rw [hre, hnorm, show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
    have hsqrt_pos : 0 < Real.sqrt (c ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq : c ^ 2 ≤ ((Real.sqrt 2 / 2) * Real.sqrt (c ^ 2 + t ^ 2)) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
      have hst : c ^ 2 ≤ t ^ 2 := by nlinarith [sq_abs c, abs_le.mp hc]
      linarith
    have hneg := (abs_le_of_sq_le_sq' hsq (by positivity)).1
    rw [le_div_iff₀ hsqrt_pos]
    linarith
  have harg_le : s.arg ≤ 3 * Real.pi / 4 := by
    rw [harg_eq]
    exact (Real.arccos_le_arccos hcos).trans_eq
      (Real.arccos_cos (by positivity) (by linarith [Real.pi_pos]))
  rw [abs_of_nonneg harg_nn]
  linarith

private lemma complex_log_add_mul_I {c t : ℝ} (ht : 0 < t) :
    Complex.log ((c : ℂ) + (t : ℂ) * I) =
      (Real.log t : ℂ) + (Real.pi / 2 : ℂ) * I + Complex.log (1 - (c / t : ℂ) * I) := by
  set w : ℂ := 1 - (c / t : ℂ) * I
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hfac : (c : ℂ) + (t : ℂ) * I = ((t : ℂ) * I) * w := by
    have h1 : (t : ℂ) * I * ((c / t : ℂ) * I) = -(c : ℂ) := by
      calc (t : ℂ) * I * ((c / t : ℂ) * I)
          = ((t : ℂ) * ((c : ℂ) / (t : ℂ))) * (I * I) := by ring
        _ = -(c : ℂ) := by rw [Complex.I_mul_I, mul_div_cancel₀ _ ht0]; ring
    calc (c : ℂ) + (t : ℂ) * I = (t : ℂ) * I - (-(c : ℂ)) := by ring
      _ = (t : ℂ) * I - (t : ℂ) * I * ((c / t : ℂ) * I) := by rw [h1]
      _ = ((t : ℂ) * I) * w := by dsimp [w]; ring
  have hti0 : (t : ℂ) * I ≠ 0 := mul_ne_zero ht0 I_ne_zero
  have hw_re : 0 < w.re := by simp [w]
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  have hw_arg : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
  have hti_arg : ((t : ℂ) * I).arg = Real.pi / 2 := by
    rw [Complex.arg_of_im_pos (by simpa using ht)]; simp
  have hsum_arg : ((t : ℂ) * I).arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have h := abs_lt.mp hw_arg
    exact ⟨by linarith [Real.pi_pos], by linarith⟩
  have hlog_ti : Complex.log ((t : ℂ) * I) = (Real.log t : ℂ) + (Real.pi / 2 : ℂ) * I := by
    have hexp : Complex.exp ((Real.log t : ℂ) + (Real.pi / 2 : ℂ) * I) = (t : ℂ) * I := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log ht,
        show (Real.pi / 2 : ℂ) * I = ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; rfl,
        Complex.exp_ofReal_mul_I]
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [← hexp, Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])]
  rw [hfac, Complex.log_mul hti0 hw0 hsum_arg, hlog_ti]

private noncomputable def gonekDeltaDeriv (c t : ℝ) : ℂ :=
  let s : ℂ := (c : ℂ) + (t : ℂ) * I
  let u : ℂ := -(c / t : ℂ) * I
  I * (Complex.digamma s - Complex.log s + (2 * s)⁻¹) +
    I * (Complex.log (1 + u) - u) + (c : ℂ) / (2 * (t : ℂ) * s)

private noncomputable def gonekErrDeriv (c t : ℝ) : ℂ :=
  let s : ℂ := (c : ℂ) + (t : ℂ) * I
  Complex.exp (gonekDelta c t) * gonekDeltaDeriv c t *
      (1 + Complex.exp (I * (Real.pi : ℂ) * s)) -
    (Real.pi : ℂ) * Complex.exp (gonekDelta c t) * Complex.exp (I * (Real.pi : ℂ) * s)

private lemma hasDerivAt_gonekDelta {c t : ℝ} (ht : 0 < t) :
    HasDerivAt (gonekDelta c) (gonekDeltaDeriv c t) t := by
  set s : ℂ := (c : ℂ) + (t : ℂ) * I
  set u : ℂ := -(c / t : ℂ) * I
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hs_ne : s ≠ 0 := fun h ↦ ht.ne' (by simpa [s] using congrArg Complex.im h)
  have hslit : s ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa [s] using ht.ne'))
  have hlogG : HasDerivAt TauCeti.logGamma (Complex.digamma s) s := by
    rw [← TauCeti.deriv_logGamma hslit]
    exact (TauCeti.differentiableOn_logGamma.differentiableAt
      (Complex.isOpen_slitPlane.mem_nhds hslit)).hasDerivAt
  have hs_at : HasDerivAt (fun x : ℝ ↦ (c : ℂ) + (x : ℂ) * I) I t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (c : ℂ)
  have hA : HasDerivAt (gonekDeltaA c)
      (Complex.digamma s * I - I * (Real.log (2 * Real.pi) : ℂ) - I * (Real.pi : ℂ) * I / 2)
      t := by
    have h1 := hlogG.comp t hs_at
    have h2 := hs_at.mul_const (Real.log (2 * Real.pi) : ℂ)
    have h3 := (hs_at.const_mul (I * (Real.pi : ℂ))).div_const 2
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlog1 : HasDerivAt (fun x : ℝ ↦ Real.log (x / (2 * Real.pi))) t⁻¹ t := by
    refine (((hasDerivAt_id' t).div_const (2 * Real.pi)).log (div_pos ht h2pi_pos).ne').congr_deriv
      ?_
    field_simp [ht.ne', h2pi_pos.ne']
  have hlog2 : HasDerivAt (fun x : ℝ ↦ x * Real.log (x / (2 * Real.pi * Real.exp 1)))
      (Real.log (t / (2 * Real.pi))) t := by
    have h2pie_pos : (0 : ℝ) < 2 * Real.pi * Real.exp 1 := by positivity
    have hd := ((hasDerivAt_id' t).div_const (2 * Real.pi * Real.exp 1)).log
      (div_pos ht h2pie_pos).ne'
    refine ((hasDerivAt_id' t).mul hd).congr_deriv ?_
    have hmul : t * ((1 / (2 * Real.pi * Real.exp 1)) / (t / (2 * Real.pi * Real.exp 1))) = 1 := by
      field_simp [ht.ne', h2pie_pos.ne']
    rw [one_mul, hmul, Real.log_div ht.ne' h2pie_pos.ne',
      Real.log_mul h2pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp,
      Real.log_div ht.ne' h2pi_pos.ne']
    ring
  have hM : HasDerivAt (gonekDeltaM c)
      (((c - 1 / 2 : ℝ) : ℂ) * ((t⁻¹ : ℝ) : ℂ) +
        I * (Real.log (t / (2 * Real.pi)) : ℂ)) t := by
    have h1 := hlog1.ofReal_comp.const_mul ((c - 1 / 2 : ℝ) : ℂ)
    have h2 : HasDerivAt (fun x : ℝ ↦
        I * ((x : ℂ) * (Real.log (x / (2 * Real.pi * Real.exp 1)) : ℂ) - (Real.pi : ℂ) / 4))
        (I * (Real.log (t / (2 * Real.pi)) : ℂ)) t := by
      simpa only [Complex.ofReal_mul] using
        (hlog2.ofReal_comp.sub_const ((Real.pi : ℂ) / 4)).const_mul I
    exact h1.add h2
  refine (hA.sub hM).congr_deriv ?_
  have hlog_div : (Real.log (t / (2 * Real.pi)) : ℂ) =
      (Real.log t : ℂ) - (Real.log (2 * Real.pi) : ℂ) := by
    rw [Real.log_div ht.ne' h2pi_pos.ne', Complex.ofReal_sub]
  have hlog_s : Complex.log s =
      (Real.log t : ℂ) + (Real.pi / 2 : ℂ) * I + Complex.log (1 - (c / t : ℂ) * I) :=
    complex_log_add_mul_I (c := c) ht
  have h1u : (1 : ℂ) - (c / t : ℂ) * I = 1 + u := by dsimp [u]; ring
  dsimp only [gonekDeltaDeriv]
  rw [hlog_s, h1u, hlog_div]
  have htu : I * u = (c : ℂ) / (t : ℂ) := by
    dsimp [u]
    calc I * (-(c / t : ℂ) * I) = -((c : ℂ) / (t : ℂ)) * (I * I) := by ring
      _ = (c : ℂ) / (t : ℂ) := by rw [Complex.I_mul_I]; ring
  have hrem : (c : ℂ) / (t : ℂ) - (c : ℂ) / (2 * (t : ℂ) * s) - I * (2 * s)⁻¹ -
      ((c - 1 / 2 : ℝ) : ℂ) * ((t⁻¹ : ℝ) : ℂ) = 0 := by
    have hs_ne' : (c : ℂ) + (t : ℂ) * I ≠ 0 := hs_ne
    dsimp [s]
    push_cast
    field_simp [ht_ne, hs_ne']
    ring
  have hpi : -(I * (Real.pi : ℂ) * I / 2) = -I * ((Real.pi / 2 : ℂ) * I) := by
    calc -(I * (Real.pi : ℂ) * I / 2) = -(Real.pi : ℂ) / 2 * (I * I) := by ring
      _ = (Real.pi : ℂ) / 2 := by rw [Complex.I_mul_I]; ring
      _ = -(Real.pi : ℂ) / 2 * (I * I) := by rw [Complex.I_mul_I]; ring
      _ = -I * ((Real.pi / 2 : ℂ) * I) := by ring
  linear_combination htu + hrem + hpi

private lemma norm_gonekDeltaDeriv_le {c t : ℝ} (hc : c ∈ Set.Icc (1 / 100 : ℝ) 2) (ht : 4 ≤ t) :
    ‖gonekDeltaDeriv c t‖ ≤ (1 / (8 * Real.sin (Real.pi / 4 / 2) ^ 3) + 5) / t ^ 2 := by
  have ht_pos : 0 < t := by linarith
  have hc_abs : |c| ≤ 2 := abs_le.mpr ⟨by linarith [hc.1], hc.2⟩
  have hc_le_t : |c| ≤ t := by linarith
  set s : ℂ := (c : ℂ) + (t : ℂ) * I
  set u : ℂ := -(c / t : ℂ) * I
  have hs_norm : t ≤ ‖s‖ := by simpa [s, abs_of_pos ht_pos] using Complex.abs_im_le_norm s
  have harg : |s.arg| ≤ Real.pi - Real.pi / 4 := abs_arg_add_mul_I_le ht_pos hc_le_t
  have hsin_pos : 0 < Real.sin (Real.pi / 4 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hdig : ‖Complex.digamma s - Complex.log s + (2 * s)⁻¹‖ ≤
      1 / (8 * Real.sin (Real.pi / 4 / 2) ^ 3) / t ^ 2 := by
    have h1 := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le (by positivity) harg
    refine h1.trans ?_
    rw [div_div (1 : ℝ)]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le hs_norm 2) (by positivity))
  have hu_norm : ‖u‖ ≤ 2 / t := by
    rw [show u = ((-(c / t) : ℝ) : ℂ) * I by push_cast; simp [u],
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div,
      abs_of_pos ht_pos]
    exact div_le_div_of_nonneg_right hc_abs ht_pos.le
  have hu_half : ‖u‖ ≤ 1 / 2 := hu_norm.trans ((div_le_iff₀ ht_pos).mpr (by linarith))
  have hlog_u : ‖Complex.log (1 + u) - u‖ ≤ 4 / t ^ 2 := by
    have h1 := Complex.norm_log_one_add_sub_self_le (lt_of_le_of_lt hu_half (by norm_num))
    have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith) two_pos).mpr (by linarith)
    have hinv_nn : 0 ≤ (1 - ‖u‖)⁻¹ := inv_nonneg.mpr (by linarith)
    calc ‖Complex.log (1 + u) - u‖ ≤ ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 := h1
      _ ≤ (2 / t) ^ 2 * 2 / 2 := by gcongr
      _ = 4 / t ^ 2 := by ring
  have hc_term : ‖(c : ℂ) / (2 * (t : ℂ) * s)‖ ≤ 1 / t ^ 2 := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hden : 2 * t ^ 2 ≤ 2 * t * ‖s‖ := by nlinarith
    calc |c| / (2 * t * ‖s‖) ≤ 2 / (2 * t ^ 2) :=
          div_le_div₀ zero_le_two hc_abs (by positivity) hden
      _ = 1 / t ^ 2 := by ring
  dsimp [gonekDeltaDeriv]
  change ‖I * (Complex.digamma s - Complex.log s + (2 * s)⁻¹) +
      I * (Complex.log (1 + u) - u) + (c : ℂ) / (2 * (t : ℂ) * s)‖ ≤ _
  calc ‖I * (Complex.digamma s - Complex.log s + (2 * s)⁻¹) +
        I * (Complex.log (1 + u) - u) + (c : ℂ) / (2 * (t : ℂ) * s)‖
      ≤ ‖I * (Complex.digamma s - Complex.log s + (2 * s)⁻¹)‖ +
          ‖I * (Complex.log (1 + u) - u)‖ + ‖(c : ℂ) / (2 * (t : ℂ) * s)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = ‖Complex.digamma s - Complex.log s + (2 * s)⁻¹‖ +
          ‖Complex.log (1 + u) - u‖ + ‖(c : ℂ) / (2 * (t : ℂ) * s)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
    _ ≤ 1 / (8 * Real.sin (Real.pi / 4 / 2) ^ 3) / t ^ 2 + 4 / t ^ 2 + 1 / t ^ 2 := by gcongr
    _ = (1 / (8 * Real.sin (Real.pi / 4 / 2) ^ 3) + 5) / t ^ 2 := by ring

private lemma hasDerivAt_gonekErr {c t : ℝ} (ht : 0 < t) :
    HasDerivAt (gonekErr c) (gonekErrDeriv c t) t := by
  have heq : gonekErr c = fun x : ℝ ↦
      Complex.exp (gonekDelta c x) *
        (1 + Complex.exp (I * (Real.pi : ℂ) * ((c : ℂ) + (x : ℂ) * I))) - 1 := by
    funext x; rw [gonekErr_def]; ring
  rw [heq]
  have hs_at : HasDerivAt (fun x : ℝ ↦ I * (Real.pi : ℂ) * ((c : ℂ) + (x : ℂ) * I))
      (-(Real.pi : ℂ)) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (c : ℂ) + (x : ℂ) * I) I t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (c : ℂ)
    refine (h1.const_mul (I * (Real.pi : ℂ))).congr_deriv ?_
    calc I * (Real.pi : ℂ) * I = (Real.pi : ℂ) * (I * I) := by ring
      _ = -(Real.pi : ℂ) := by rw [Complex.I_mul_I]; ring
  have hexp1 := (hasDerivAt_gonekDelta (c := c) ht).cexp
  have hexp2 := hs_at.cexp.const_add 1
  refine ((hexp1.mul hexp2).sub_const 1).congr_deriv ?_
  dsimp [gonekErrDeriv]
  ring

/-- Continuity of `RiemannZeta.gonekErr c` on `(0, ∞)`. -/
theorem continuousOn_gonekErr (c : ℝ) : ContinuousOn (gonekErr c) (Set.Ioi 0) :=
  fun _ ht ↦ (hasDerivAt_gonekErr (c := c) ht).continuousAt.continuousWithinAt

private lemma continuousOn_gonekErrDeriv (c : ℝ) :
    ContinuousOn (gonekErrDeriv c) (Set.Ioi 0) := by
  intro t ht
  have ht_pos : 0 < t := ht
  set s : ℂ := (c : ℂ) + (t : ℂ) * I
  have hslit : s ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa [s] using ht_pos.ne'))
  have hs_cont_fn : Continuous (fun x : ℝ ↦ (c : ℂ) + (x : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hdig_cont : ContinuousAt (fun x : ℝ ↦ Complex.digamma ((c : ℂ) + (x : ℂ) * I)) t := by
    have hana : AnalyticAt ℂ (deriv TauCeti.logGamma) s :=
      TauCeti.analyticOnNhd_logGamma.deriv s hslit
    have hcomp : ContinuousAt (fun x : ℝ ↦ deriv TauCeti.logGamma ((c : ℂ) + (x : ℂ) * I)) t :=
      ContinuousAt.comp (g := deriv TauCeti.logGamma) (f := fun x : ℝ ↦ (c : ℂ) + (x : ℂ) * I)
        hana.continuousAt hs_cont_fn.continuousAt
    have hev : (fun x : ℝ ↦ Complex.digamma ((c : ℂ) + (x : ℂ) * I)) =ᶠ[𝓝 t]
        (fun x : ℝ ↦ deriv TauCeti.logGamma ((c : ℂ) + (x : ℂ) * I)) := by
      filter_upwards [hs_cont_fn.continuousAt.preimage_mem_nhds
        (Complex.isOpen_slitPlane.mem_nhds hslit)] with x hx
      exact (TauCeti.deriv_logGamma hx).symm
    exact hcomp.congr hev.symm
  have hlog_s : ContinuousAt (fun x : ℝ ↦ Complex.log ((c : ℂ) + (x : ℂ) * I)) t :=
    ContinuousAt.comp (g := Complex.log) (f := fun x : ℝ ↦ (c : ℂ) + (x : ℂ) * I)
      (Complex.hasDerivAt_log hslit).continuousAt hs_cont_fn.continuousAt
  have hu_slit : 1 - (c / t : ℂ) * I ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
  have hlog_u : ContinuousAt (fun x : ℝ ↦ Complex.log (1 - (c / (x : ℂ)) * I)) t := by
    have hw_cont : ContinuousAt (fun x : ℝ ↦ 1 - (c / (x : ℂ)) * I) t :=
      continuousAt_const.sub ((continuousAt_const.div
        Complex.continuous_ofReal.continuousAt (Complex.ofReal_ne_zero.mpr ht_pos.ne')).mul
        continuousAt_const)
    exact ContinuousAt.comp (g := Complex.log) (f := fun x : ℝ ↦ 1 - (c / (x : ℂ)) * I)
      (Complex.hasDerivAt_log hu_slit).continuousAt hw_cont
  have hs_ne : s ≠ 0 := fun h ↦ ht_pos.ne' (by simpa [s] using congrArg Complex.im h)
  have hdelta_cont : ContinuousAt (gonekDelta c) t :=
    (hasDerivAt_gonekDelta ht_pos).continuousAt
  have hdd_cont : ContinuousAt (gonekDeltaDeriv c) t := by
    have h1 : ContinuousAt (fun x : ℝ ↦ (2 * ((c : ℂ) + (x : ℂ) * I))⁻¹) t :=
      (ContinuousAt.mul continuousAt_const hs_cont_fn.continuousAt).inv₀
        (mul_ne_zero two_ne_zero hs_ne)
    have h2 : ContinuousAt (fun x : ℝ ↦ (c : ℂ) / (2 * (x : ℂ) * ((c : ℂ) + (x : ℂ) * I))) t :=
      continuousAt_const.div
        ((ContinuousAt.mul continuousAt_const Complex.continuous_ofReal.continuousAt).mul
          hs_cont_fn.continuousAt)
        (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne')) hs_ne)
    have h3 : ContinuousAt (fun x : ℝ ↦ -(c / (x : ℂ)) * I) t :=
      ((continuousAt_const.div Complex.continuous_ofReal.continuousAt
        (Complex.ofReal_ne_zero.mpr ht_pos.ne')).neg).mul continuousAt_const
    have hlog1u : ContinuousAt (fun x : ℝ ↦ Complex.log (1 + -(c / (x : ℂ)) * I)) t := by
      refine hlog_u.congr (Eventually.of_forall fun x ↦ ?_)
      ring_nf
    have hadd1 : ContinuousAt (fun x : ℝ ↦
        I * (Complex.digamma ((c : ℂ) + (x : ℂ) * I) - Complex.log ((c : ℂ) + (x : ℂ) * I) +
          (2 * ((c : ℂ) + (x : ℂ) * I))⁻¹)) t :=
      continuousAt_const.mul ((hdig_cont.sub hlog_s).add h1)
    have hadd2 : ContinuousAt (fun x : ℝ ↦
        I * (Complex.log (1 + -(c / (x : ℂ)) * I) - -(c / (x : ℂ)) * I)) t :=
      continuousAt_const.mul (hlog1u.sub h3)
    refine ((hadd1.add hadd2).add h2).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp [gonekDeltaDeriv]
  have htot : ContinuousAt (gonekErrDeriv c) t := by
    have hexp1 : ContinuousAt (fun x : ℝ ↦ Complex.exp (gonekDelta c x)) t :=
      Complex.continuous_exp.continuousAt.comp hdelta_cont
    have hexp2 : ContinuousAt (fun x : ℝ ↦
        Complex.exp (I * (Real.pi : ℂ) * ((c : ℂ) + (x : ℂ) * I))) t :=
      Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hs_cont_fn.continuousAt)
    exact ((hexp1.mul hdd_cont).mul (continuousAt_const.add hexp2)).sub
      ((continuousAt_const.mul hexp1).mul hexp2)
  exact htot.continuousWithinAt

private lemma exists_norm_gonekErrDeriv_le :
    ∃ C₁ > 0, ∀ c ∈ Set.Icc (1 / 100 : ℝ) 2, ∀ t : ℝ, 4 ≤ t →
      ‖gonekErrDeriv c t‖ ≤ C₁ / t ^ 2 := by
  obtain ⟨C₀, hC₀, hE₀⟩ := exists_norm_gonekErr_le
  set K₀ : ℝ := 1 / (8 * Real.sin (Real.pi / 4 / 2) ^ 3) + 5
  have hK₀_pos : 0 < K₀ := by
    have : 0 < Real.sin (Real.pi / 4 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    dsimp [K₀]; positivity
  set C₁ : ℝ := 2 * (1 + C₀) * ((3 / 2) * K₀ + Real.pi)
  refine ⟨C₁, by positivity, fun c hc t ht ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  set s : ℂ := (c : ℂ) + (t : ℂ) * I
  have hexp_s : ‖Complex.exp (I * (Real.pi : ℂ) * s)‖ = Real.exp (-Real.pi * t) := by
    rw [Complex.norm_exp]
    simp [s, Complex.mul_re]
  have hexp_half : ‖Complex.exp (I * (Real.pi : ℂ) * s)‖ ≤ 1 / 2 := by
    rw [hexp_s, show -Real.pi * t = -(Real.pi * t) by ring, Real.exp_neg, ← one_div]
    have hpi_t : (2 : ℝ) ≤ Real.exp (Real.pi * t) := by
      have h1 : Real.pi * t + 1 ≤ Real.exp (Real.pi * t) := by
        simpa [add_comm] using Real.add_one_le_exp (Real.pi * t)
      nlinarith [Real.two_le_pi]
    exact one_div_le_one_div_of_le (by norm_num) hpi_t
  have hexp_sq : ‖Complex.exp (I * (Real.pi : ℂ) * s)‖ ≤ 1 / t ^ 2 := by
    rw [hexp_s, show -Real.pi * t = -(Real.pi * t) by ring, Real.exp_neg, ← one_div]
    have ht_exp : t ≤ Real.exp (Real.pi * t / 2) := by
      have h1 : Real.pi * t / 2 + 1 ≤ Real.exp (Real.pi * t / 2) := by
        simpa [add_comm] using Real.add_one_le_exp (Real.pi * t / 2)
      nlinarith [Real.two_le_pi]
    have hsq : t ^ 2 ≤ Real.exp (Real.pi * t) := by
      calc t ^ 2 ≤ (Real.exp (Real.pi * t / 2)) ^ 2 :=
            pow_le_pow_left₀ ht_pos.le ht_exp 2
        _ = Real.exp (2 * (Real.pi * t / 2)) := by rw [← Real.exp_natCast_mul, Nat.cast_ofNat]
        _ = Real.exp (Real.pi * t) := by ring_nf
    exact one_div_le_one_div_of_le (by positivity) hsq
  have hexp_delta : ‖Complex.exp (gonekDelta c t)‖ ≤ 2 * (1 + C₀) := by
    have hid := one_add_gonekErr_eq c t
    have h1w : 1 / 2 ≤ ‖1 + Complex.exp (I * (Real.pi : ℂ) * s)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-Complex.exp (I * (Real.pi : ℂ) * s))
      rw [sub_neg_eq_add, norm_one, norm_neg] at htri
      linarith
    have hnum : ‖1 + gonekErr c t‖ ≤ 1 + C₀ := by
      have hC0t : C₀ / t ≤ C₀ := div_le_self hC₀.le ht1
      calc ‖1 + gonekErr c t‖ ≤ ‖(1 : ℂ)‖ + ‖gonekErr c t‖ := norm_add_le _ _
        _ ≤ 1 + C₀ / t := by rw [norm_one]; gcongr; exact hE₀ c hc t ht1
        _ ≤ 1 + C₀ := by gcongr
    have hmul : ‖Complex.exp (gonekDelta c t)‖ * (1 / 2) ≤ 1 + C₀ := by
      calc ‖Complex.exp (gonekDelta c t)‖ * (1 / 2)
          ≤ ‖Complex.exp (gonekDelta c t)‖ * ‖1 + Complex.exp (I * (Real.pi : ℂ) * s)‖ :=
            mul_le_mul_of_nonneg_left h1w (norm_nonneg _)
        _ = ‖1 + gonekErr c t‖ := by rw [← norm_mul, ← hid]
        _ ≤ 1 + C₀ := hnum
    linarith
  have hdd := norm_gonekDeltaDeriv_le hc ht
  have h1w_ub : ‖1 + Complex.exp (I * (Real.pi : ℂ) * s)‖ ≤ 3 / 2 := by
    calc ‖1 + Complex.exp (I * (Real.pi : ℂ) * s)‖ ≤
          ‖(1 : ℂ)‖ + ‖Complex.exp (I * (Real.pi : ℂ) * s)‖ := norm_add_le _ _
      _ ≤ 1 + 1 / 2 := by rw [norm_one]; gcongr
      _ = 3 / 2 := by norm_num
  dsimp [gonekErrDeriv]
  calc ‖Complex.exp (gonekDelta c t) * gonekDeltaDeriv c t *
          (1 + Complex.exp (I * (Real.pi : ℂ) * s)) -
        (Real.pi : ℂ) * Complex.exp (gonekDelta c t) * Complex.exp (I * (Real.pi : ℂ) * s)‖
      ≤ ‖Complex.exp (gonekDelta c t) * gonekDeltaDeriv c t *
          (1 + Complex.exp (I * (Real.pi : ℂ) * s))‖ +
        ‖(Real.pi : ℂ) * Complex.exp (gonekDelta c t) * Complex.exp (I * (Real.pi : ℂ) * s)‖ :=
        norm_sub_le _ _
    _ = ‖Complex.exp (gonekDelta c t)‖ * ‖gonekDeltaDeriv c t‖ *
          ‖1 + Complex.exp (I * (Real.pi : ℂ) * s)‖ +
        Real.pi * ‖Complex.exp (gonekDelta c t)‖ * ‖Complex.exp (I * (Real.pi : ℂ) * s)‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
    _ ≤ (2 * (1 + C₀)) * (K₀ / t ^ 2) * (3 / 2) + Real.pi * (2 * (1 + C₀)) * (1 / t ^ 2) := by
        gcongr
    _ = C₁ / t ^ 2 := by dsimp [C₁]; ring

/-! ### 3. Compact intervals and away-from-saddle integration by parts -/

/-- Derivative of `RiemannZeta.gonekAmp c` on `(0, ∞)`. -/
theorem hasDerivAt_gonekAmp {c t : ℝ} (ht : 0 < t) :
    HasDerivAt (gonekAmp c) ((c - 1 / 2) * gonekAmp c t / t) t := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / (2 * Real.pi)) (2 * Real.pi)⁻¹ t := by
    simpa using (hasDerivAt_id' t).div_const (2 * Real.pi)
  have h1 : HasDerivAt (fun x : ℝ ↦ (x / (2 * Real.pi)) ^ (c - 1 / 2))
      ((c - 1 / 2) * (t / (2 * Real.pi)) ^ (c - 1 / 2 - 1) * (2 * Real.pi)⁻¹) t :=
    (hdiv.rpow_const (p := c - 1 / 2) (Or.inl (div_pos ht h2pi).ne')).congr_deriv (by ring)
  refine (h1.const_mul (2 * Real.pi)⁻¹).congr_deriv ?_
  have hpow : (t / (2 * Real.pi)) ^ (c - 1 / 2 - 1) =
      (t / (2 * Real.pi)) ^ (c - 1 / 2) * (t / (2 * Real.pi))⁻¹ := by
    rw [Real.rpow_sub (div_pos ht h2pi), Real.rpow_one, div_eq_mul_inv]
  rw [gonekAmp_def, hpow]
  field_simp [ht.ne', h2pi.ne']

/-- Derivative of `RiemannZeta.gonekPhase t₀` on `(0, ∞)`. -/
theorem hasDerivAt_gonekPhase {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 < t) :
    HasDerivAt (gonekPhase t₀) (Real.log (t / t₀)) t := by
  have heq : gonekPhase t₀ = fun x : ℝ ↦ x * Real.log (x / t₀) - x :=
    funext (gonekPhase_def t₀)
  rw [heq]
  have hd := (((hasDerivAt_id' t).div_const t₀).log (div_pos ht ht₀).ne')
  refine (((hasDerivAt_id' t).mul hd).sub (hasDerivAt_id' t)).congr_deriv ?_
  field_simp [ht.ne', ht₀.ne']
  ring

/-- Derivative of `t ↦ Complex.exp (I * (gonekPhase t₀ t : ℂ))` on `(0, ∞)`. -/
theorem hasDerivAt_exp_I_gonekPhase {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (I * (gonekPhase t₀ x : ℂ)))
      (I * (Real.log (t / t₀) : ℂ) * Complex.exp (I * (gonekPhase t₀ t : ℂ))) t :=
  ((hasDerivAt_gonekPhase ht₀ ht).ofReal_comp.const_mul I).cexp.congr_deriv (by ring)

/-- Interval integrability of `t ↦ Complex.exp (I * (gonekPhase t₀ t : ℂ))` on `[a, b]`
for `0 < a ≤ b`. -/
theorem intervalIntegrable_exp_I_gonekPhase {t₀ a b : ℝ} (ht₀ : 0 < t₀)
    (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ Complex.exp (I * (gonekPhase t₀ t : ℂ))) volume a b := by
  have hcont : ContinuousOn (fun t : ℝ ↦ Complex.exp (I * (gonekPhase t₀ t : ℂ))) (Set.Icc a b) :=
    fun t ht ↦
      (hasDerivAt_exp_I_gonekPhase ht₀ (by linarith [ht.1])).continuousAt.continuousWithinAt
  exact hcont.intervalIntegrable_of_Icc hab

/-- Interval integrability of `RiemannZeta.gonekIntegrand c t₀` on `[a, b]` for `0 < a ≤ b`. -/
theorem intervalIntegrable_gonekIntegrand {c t₀ a b : ℝ} (ht₀ : 0 < t₀)
    (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (gonekIntegrand c t₀) volume a b := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (gonekAmp c x : ℂ) *
      Complex.exp (I * (gonekPhase t₀ x : ℂ)) * (1 + gonekErr c x)) (Set.Icc a b) :=
    fun t ht ↦ by
      have ht_pos : 0 < t := by linarith [ht.1]
      have h1 : ContinuousAt (fun x : ℝ ↦ (gonekAmp c x : ℂ)) t :=
        Complex.continuous_ofReal.continuousAt.comp (hasDerivAt_gonekAmp ht_pos).continuousAt
      have h2 : ContinuousAt (fun x : ℝ ↦ Complex.exp (I * (gonekPhase t₀ x : ℂ))) t :=
        (hasDerivAt_exp_I_gonekPhase ht₀ ht_pos).continuousAt
      have h3 : ContinuousAt (fun x : ℝ ↦ 1 + gonekErr c x) t :=
        continuousAt_const.add
          ((continuousOn_gonekErr c).continuousAt (isOpen_Ioi.mem_nhds ht_pos))
      exact ((h1.mul h2).mul h3).continuousWithinAt
  have heq : Set.EqOn (gonekIntegrand c t₀)
      (fun x : ℝ ↦ (gonekAmp c x : ℂ) * Complex.exp (I * (gonekPhase t₀ x : ℂ)) *
        (1 + gonekErr c x)) (Set.Icc a b) :=
    fun x _ ↦ gonekIntegrand_def c t₀ x
  exact (hcont.congr heq).intervalIntegrable_of_Icc hab

/-- Uniform compact-interval bound for `∫ t in a..b, gonekIntegrand c t₀ t` on `1 ≤ a ≤ b ≤ B`.
-/
theorem norm_integral_compact_le (B : ℝ) (hB : 1 ≤ B) :
    ∃ C > 0, ∀ c ∈ Set.Icc (1 / 100 : ℝ) 2, ∀ t₀ a b : ℝ, 0 < t₀ → 1 ≤ a → a ≤ b → b ≤ B →
      ‖∫ t in a..b, gonekIntegrand c t₀ t‖ ≤ C := by
  obtain ⟨C₀, hC₀, hE₀⟩ := exists_norm_gonekErr_le
  set C : ℝ := B ^ (3 / 2 : ℝ) * (1 + C₀) * B
  refine ⟨C, by positivity, fun c hc t₀ a b _ ha hab hb ↦ ?_⟩
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B ^ (3 / 2 : ℝ) * (1 + C₀))
    fun t ht ↦ ?_).trans ?_
  · rw [Set.uIoc_of_le hab] at ht
    have ht1 : 1 ≤ t := ha.trans ht.1.le
    have htb : t ≤ B := ht.2.trans hb
    have hamp : gonekAmp c t ≤ B ^ (3 / 2 : ℝ) :=
      (gonekAmp_le_rpow hc.1 (by linarith)).trans
        ((Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [hc.2])).trans
          (Real.rpow_le_rpow (by positivity) htb (by norm_num)))
    have h1e : ‖1 + gonekErr c t‖ ≤ 1 + C₀ := by
      have hC0t : C₀ / t ≤ C₀ := div_le_self hC₀.le ht1
      calc ‖1 + gonekErr c t‖ ≤ ‖(1 : ℂ)‖ + ‖gonekErr c t‖ := norm_add_le _ _
        _ ≤ 1 + C₀ / t := by rw [norm_one]; gcongr; exact hE₀ c hc t ht1
        _ ≤ 1 + C₀ := by gcongr
    rw [gonekIntegrand_def, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (gonekAmp_nonneg (by linarith)),
      show I * (gonekPhase t₀ t : ℂ) = ((gonekPhase t₀ t : ℝ) : ℂ) * I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_mul hamp h1e (norm_nonneg _) (by positivity)
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    have hlen : b - a ≤ B := by linarith
    exact mul_le_mul_of_nonneg_left hlen (by positivity)

/-- Integration-by-parts bound against `I * log (t / t₀) * exp (I * gonekPhase t₀ t)`. -/
theorem norm_integral_mul_exp_phase_ibp {t₀ α β : ℝ} {u u' : ℝ → ℂ}
    (ht₀ : 0 < t₀) (hα : 0 < α) (hαβ : α ≤ β)
    (hu : ∀ t ∈ Set.Icc α β, HasDerivAt u (u' t) t)
    (hu' : ContinuousOn u' (Set.Icc α β)) :
    ‖∫ t in α..β,
        u t * (I * (Real.log (t / t₀) : ℂ) * Complex.exp (I * (gonekPhase t₀ t : ℂ)))‖ ≤
      ‖u β‖ + ‖u α‖ + ∫ t in α..β, ‖u' t‖ := by
  set v : ℝ → ℂ := fun t ↦ Complex.exp (I * (gonekPhase t₀ t : ℂ))
  set v' : ℝ → ℂ := fun t ↦ I * (Real.log (t / t₀) : ℂ) * v t
  have hv : ∀ t ∈ [[α, β]], HasDerivAt v (v' t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hαβ] at ht
    exact hasDerivAt_exp_I_gonekPhase ht₀ (by linarith [ht.1])
  have hv'_cont : ContinuousOn v' (Set.Icc α β) := by
    refine ContinuousOn.mul (continuousOn_const.mul ?_)
      (fun t ht ↦
        (hasDerivAt_exp_I_gonekPhase ht₀ (by linarith [ht.1])).continuousAt.continuousWithinAt)
    exact Complex.continuous_ofReal.continuousOn.comp
      (ContinuousOn.log (continuousOn_id.div_const _) fun t ht ↦
        (div_pos (by linarith [ht.1]) ht₀).ne') (mapsTo_univ _ _)
  have hu_uIcc : ∀ t ∈ [[α, β]], HasDerivAt u (u' t) t := fun t ht ↦
    hu t (Set.uIcc_of_le hαβ ▸ ht)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_uIcc hv
    (hu'.intervalIntegrable_of_Icc hαβ) (hv'_cont.intervalIntegrable_of_Icc hαβ)
  have hnorm_v : ∀ t : ℝ, ‖v t‖ = 1 := fun t ↦ by
    dsimp [v]
    rw [show I * (gonekPhase t₀ t : ℂ) = ((gonekPhase t₀ t : ℝ) : ℂ) * I by ring,
      Complex.norm_exp_ofReal_mul_I]
  have hint_norm : ‖∫ t in α..β, u' t * v t‖ ≤ ∫ t in α..β, ‖u' t‖ := by
    calc ‖∫ t in α..β, u' t * v t‖
        ≤ ∫ t in α..β, ‖u' t * v t‖ := intervalIntegral.norm_integral_le_integral_norm hαβ
      _ = ∫ t in α..β, ‖u' t‖ := intervalIntegral.integral_congr fun t _ ↦ by
          rw [norm_mul, hnorm_v, mul_one]
  rw [hibp]
  calc ‖u β * v β - u α * v α - ∫ t in α..β, u' t * v t‖
      ≤ ‖u β * v β‖ + ‖u α * v α‖ + ‖∫ t in α..β, u' t * v t‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ = ‖u β‖ + ‖u α‖ + ‖∫ t in α..β, u' t * v t‖ := by
        rw [norm_mul, norm_mul, hnorm_v, hnorm_v, mul_one, mul_one]
    _ ≤ ‖u β‖ + ‖u α‖ + ∫ t in α..β, ‖u' t‖ := by gcongr

private lemma continuousOn_log_div_const {t₀ a b : ℝ} (ht₀ : 0 < t₀) (ha : 0 < a) :
    ContinuousOn (fun t : ℝ ↦ Real.log (t / t₀)) (Set.Icc a b) :=
  ContinuousOn.log ((continuousOn_id : ContinuousOn (fun t : ℝ ↦ t) _).div_const _) fun _ ht ↦
    (div_pos (lt_of_lt_of_le ha ht.1) ht₀).ne'

private lemma continuousOn_inv_mul_log_sq {t₀ a b : ℝ} (ht₀ : 0 < t₀) (ha : 0 < a)
    (hlog_ne : ∀ t ∈ Set.Icc a b, Real.log (t / t₀) ≠ 0) :
    ContinuousOn (fun t : ℝ ↦ (t * Real.log (t / t₀) ^ 2)⁻¹) (Set.Icc a b) :=
  ContinuousOn.inv₀
    ((continuousOn_id : ContinuousOn (fun t : ℝ ↦ t) _).mul
      ((continuousOn_log_div_const ht₀ ha).pow 2))
    fun t ht ↦ mul_ne_zero (lt_of_lt_of_le ha ht.1).ne' (pow_ne_zero 2 (hlog_ne t ht))

private lemma continuousOn_inv_sq {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.Icc a b) :=
  ContinuousOn.inv₀ ((continuousOn_id : ContinuousOn (fun t : ℝ ↦ t) _).pow 2)
    fun _ ht ↦ pow_ne_zero 2 (lt_of_lt_of_le ha ht.1).ne'

private lemma continuousOn_rpow_const_Icc {a b : ℝ} (ha : 0 < a) (p : ℝ) :
    ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Icc a b) :=
  (continuousOn_id : ContinuousOn (fun t : ℝ ↦ t) _).rpow continuousOn_const
    fun _ ht ↦ Or.inl (lt_of_lt_of_le ha ht.1).ne'

private lemma integral_inv_mul_log_div_sq {t₀ α β : ℝ} (ht₀ : 0 < t₀) (hα : 0 < α)
    (hαβ : α ≤ β) (hne : ∀ t ∈ Set.Icc α β, t ≠ t₀) :
    ∫ t in α..β, (t * Real.log (t / t₀) ^ 2)⁻¹ = (Real.log (α / t₀))⁻¹ - (Real.log (β / t₀))⁻¹ := by
  have hlog_ne : ∀ t ∈ Set.Icc α β, Real.log (t / t₀) ≠ 0 := fun t ht h0 ↦ by
    have hpos : 0 < t / t₀ := div_pos (by linarith [ht.1]) ht₀
    have heq1 : t / t₀ = 1 := (Real.log_eq_zero.mp h0).resolve_left hpos.ne' |>.resolve_right
      (by linarith [hpos])
    exact hne t ht ((div_eq_one_iff_eq ht₀.ne').mp heq1)
  have hd : ∀ t ∈ [[α, β]], HasDerivAt (fun x : ℝ ↦ -(Real.log (x / t₀))⁻¹)
      (t * Real.log (t / t₀) ^ 2)⁻¹ t := fun t ht ↦ by
    rw [Set.uIcc_of_le hαβ] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_t : HasDerivAt (fun x : ℝ ↦ Real.log (x / t₀)) t⁻¹ t := by
      refine (((hasDerivAt_id' t).div_const t₀).log (div_pos ht_pos ht₀).ne').congr_deriv ?_
      field_simp [ht_pos.ne', ht₀.ne']
    refine (hlog_t.fun_inv (hlog_ne t ht)).neg.congr_deriv ?_
    field_simp [ht_pos.ne', hlog_ne t ht]
  have hcont := continuousOn_inv_mul_log_sq ht₀ hα hlog_ne (b := β)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable_of_Icc hαβ)]
  ring

/-- Integration-by-parts bound `‖∫ t in a..b, exp (I * gonekPhase t₀ t)‖ ≤ 4 / δ` when
`δ ≤ |log (t / t₀)|` on `[a, b]`. -/
theorem norm_integral_exp_phase_ibp_le {t₀ a b δ : ℝ} (ht₀ : 0 < t₀) (ha : 0 < a)
    (hab : a ≤ b) (hδ : 0 < δ) (hne : ∀ t ∈ Set.Icc a b, t ≠ t₀)
    (hlog : ∀ t ∈ Set.Icc a b, δ ≤ |Real.log (t / t₀)|) :
    ‖∫ t in a..b, Complex.exp (I * (gonekPhase t₀ t : ℂ))‖ ≤ 4 / δ := by
  set u : ℝ → ℂ := fun t ↦ -I * ((Real.log (t / t₀) : ℝ) : ℂ)⁻¹
  set u' : ℝ → ℂ := fun t ↦ I * (((t * Real.log (t / t₀) ^ 2 : ℝ) : ℂ)⁻¹)
  have hlog_ne : ∀ t ∈ Set.Icc a b, Real.log (t / t₀) ≠ 0 := fun t ht h0 ↦ by
    have h := hlog t ht; rw [h0, abs_zero] at h; linarith
  have hu : ∀ t ∈ Set.Icc a b, HasDerivAt u (u' t) t := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_t : HasDerivAt (fun x : ℝ ↦ Real.log (x / t₀)) t⁻¹ t := by
      refine (((hasDerivAt_id' t).div_const t₀).log (div_pos ht_pos ht₀).ne').congr_deriv ?_
      field_simp [ht_pos.ne', ht₀.ne']
    have hinv : HasDerivAt (fun x : ℝ ↦ -I * ((Real.log (x / t₀) : ℝ) : ℂ)⁻¹)
        (-I * ((-t⁻¹ / Real.log (t / t₀) ^ 2 : ℝ) : ℂ)) t := by
      simpa only [Complex.ofReal_inv] using
        (hlog_t.fun_inv (hlog_ne t ht)).ofReal_comp.const_mul (-I)
    refine hinv.congr_deriv ?_
    dsimp [u']
    push_cast
    field_simp [ht_pos.ne', hlog_ne t ht]
  have hu' : ContinuousOn u' (Set.Icc a b) :=
    continuousOn_const.mul (ContinuousOn.inv₀ (Complex.continuous_ofReal.continuousOn.comp
      ((continuousOn_id : ContinuousOn (fun t : ℝ ↦ t) _).mul
        ((continuousOn_log_div_const ht₀ ha).pow 2))
      (mapsTo_univ _ _)) fun t ht ↦
        Complex.ofReal_ne_zero.mpr (mul_ne_zero (lt_of_lt_of_le ha ht.1).ne'
          (pow_ne_zero 2 (hlog_ne t ht))))
  have heq : ∫ t in a..b, Complex.exp (I * (gonekPhase t₀ t : ℂ)) =
      ∫ t in a..b, u t * (I * (Real.log (t / t₀) : ℂ) *
        Complex.exp (I * (gonekPhase t₀ t : ℂ))) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab] at ht
    have hl : (Real.log (t / t₀) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hlog_ne t ht)
    dsimp [u]
    calc Complex.exp (I * (gonekPhase t₀ t : ℂ))
        = (-I * I) * ((Real.log (t / t₀) : ℂ)⁻¹ * (Real.log (t / t₀) : ℂ)) *
            Complex.exp (I * (gonekPhase t₀ t : ℂ)) := by
          rw [inv_mul_cancel₀ hl, mul_one]
          calc Complex.exp (I * (gonekPhase t₀ t : ℂ))
              = 1 * Complex.exp (I * (gonekPhase t₀ t : ℂ)) := (one_mul _).symm
            _ = (-I * I) * Complex.exp (I * (gonekPhase t₀ t : ℂ)) := by
                rw [show -I * I = -(I * I) by ring, Complex.I_mul_I, neg_neg]
      _ = _ := by ring
  rw [heq]
  refine (norm_integral_mul_exp_phase_ibp ht₀ ha hab hu hu').trans ?_
  have hbu : ∀ t ∈ Set.Icc a b, ‖u t‖ ≤ 1 / δ := fun t ht ↦ by
    dsimp [u]
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, one_div]
    exact inv_anti₀ hδ (hlog t ht)
  have hnorm_u' : ∫ t in a..b, ‖u' t‖ =
      ∫ t in a..b, (t * Real.log (t / t₀) ^ 2)⁻¹ := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab] at ht
    dsimp [u']
    rw [norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by linarith [ht.1]) (sq_nonneg _))]
  rw [hnorm_u', integral_inv_mul_log_div_sq ht₀ ha hab hne]
  have ha_bd : |(Real.log (a / t₀))⁻¹| ≤ 1 / δ := by
    rw [abs_inv, one_div]; exact inv_anti₀ hδ (hlog a ⟨le_rfl, hab⟩)
  have hb_bd : |(Real.log (b / t₀))⁻¹| ≤ 1 / δ := by
    rw [abs_inv, one_div]; exact inv_anti₀ hδ (hlog b ⟨hab, le_rfl⟩)
  have hint_bd : (Real.log (a / t₀))⁻¹ - (Real.log (b / t₀))⁻¹ ≤ 2 / δ := by
    calc (Real.log (a / t₀))⁻¹ - (Real.log (b / t₀))⁻¹
        ≤ |(Real.log (a / t₀))⁻¹ - (Real.log (b / t₀))⁻¹| := le_abs_self _
      _ ≤ |(Real.log (a / t₀))⁻¹| + |(Real.log (b / t₀))⁻¹| := abs_sub _ _
      _ ≤ 1 / δ + 1 / δ := add_le_add ha_bd hb_bd
      _ = 2 / δ := by ring
  have hsum : 1 / δ + 1 / δ + 2 / δ = 4 / δ := by ring
  linarith [hbu a ⟨le_rfl, hab⟩, hbu b ⟨hab, le_rfl⟩]

private lemma integral_abs_sub_half_mul_rpow_le {c T α β : ℝ}
    (hα : 4 ≤ α) (hαβ : α ≤ β) (hβT : β ≤ T) :
    ∫ t in α..β, |c - 1 / 2| * t ^ (c - 3 / 2) ≤ 2 * (T ^ (c - 1 / 2) + 1) := by
  by_cases hc : c = 1 / 2
  · subst hc; simp only [sub_self, abs_zero, zero_mul, intervalIntegral.integral_zero]
    positivity
  · have hne : c - 1 / 2 ≠ 0 := sub_ne_zero.mpr hc
    have hd : ∀ t ∈ [[α, β]], HasDerivAt
        (fun x : ℝ ↦ (|c - 1 / 2| / (c - 1 / 2)) * x ^ (c - 1 / 2))
        (|c - 1 / 2| * t ^ (c - 3 / 2)) t := fun t ht ↦ by
      rw [Set.uIcc_of_le hαβ] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      refine ((Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).const_mul
        (|c - 1 / 2| / (c - 1 / 2))).congr_deriv ?_
      rw [show c - 1 / 2 - 1 = c - 3 / 2 by ring]
      calc |c - 1 / 2| / (c - 1 / 2) * ((c - 1 / 2) * t ^ (c - 3 / 2))
          = (|c - 1 / 2| / (c - 1 / 2) * (c - 1 / 2)) * t ^ (c - 3 / 2) := by ring
        _ = |c - 1 / 2| * t ^ (c - 3 / 2) := by rw [div_mul_cancel₀ _ hne]
    have hcont : ContinuousOn (fun t : ℝ ↦ |c - 1 / 2| * t ^ (c - 3 / 2)) (Set.Icc α β) :=
      continuousOn_const.mul (continuousOn_rpow_const_Icc (by linarith) (c - 3 / 2))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable_of_Icc hαβ)]
    have habs : |(|c - 1 / 2| / (c - 1 / 2))| = 1 := by
      rw [abs_div, abs_abs, div_self (abs_pos.mpr hne).ne']
    have h1 : (|c - 1 / 2| / (c - 1 / 2)) * β ^ (c - 1 / 2) -
          (|c - 1 / 2| / (c - 1 / 2)) * α ^ (c - 1 / 2) ≤
        |β ^ (c - 1 / 2) - α ^ (c - 1 / 2)| := by
      calc _ ≤ |(|c - 1 / 2| / (c - 1 / 2)) * (β ^ (c - 1 / 2) - α ^ (c - 1 / 2))| := by
            rw [← mul_sub]; exact le_abs_self _
        _ = |β ^ (c - 1 / 2) - α ^ (c - 1 / 2)| := by rw [abs_mul, habs, one_mul]
    have hα_bd : α ^ (c - 1 / 2) ≤ T ^ (c - 1 / 2) + 1 :=
      rpow_sub_half_le_add_one (by linarith) (hαβ.trans hβT)
    have hβ_bd : β ^ (c - 1 / 2) ≤ T ^ (c - 1 / 2) + 1 :=
      rpow_sub_half_le_add_one (by linarith) hβT
    have htri : |β ^ (c - 1 / 2) - α ^ (c - 1 / 2)| ≤ β ^ (c - 1 / 2) + α ^ (c - 1 / 2) := by
      calc |β ^ (c - 1 / 2) - α ^ (c - 1 / 2)| ≤ |β ^ (c - 1 / 2)| + |α ^ (c - 1 / 2)| :=
            abs_sub _ _
        _ = β ^ (c - 1 / 2) + α ^ (c - 1 / 2) := by
            rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
              abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    linarith

private noncomputable def awayAmpQuot (c t₀ t : ℝ) : ℝ :=
  gonekAmp c t / Real.log (t / t₀)

private noncomputable def awayAmpQuotDeriv (c t₀ t : ℝ) : ℝ :=
  ((c - 1 / 2) * gonekAmp c t / t) / Real.log (t / t₀) -
    gonekAmp c t / (t * Real.log (t / t₀) ^ 2)

private noncomputable def awayWeight (c t₀ t : ℝ) : ℂ :=
  -I * (awayAmpQuot c t₀ t : ℂ) * (1 + gonekErr c t)

private noncomputable def awayWeightDeriv (c t₀ t : ℝ) : ℂ :=
  -I * (awayAmpQuotDeriv c t₀ t : ℂ) * (1 + gonekErr c t) +
    (-I * (awayAmpQuot c t₀ t : ℂ)) * gonekErrDeriv c t

private noncomputable def awayMajorant (c t₀ T C₀ C₁ L t : ℝ) : ℝ :=
  ((1 + C₀) / L) * (|c - 1 / 2| * t ^ (c - 3 / 2)) +
    ((1 + C₀) * (T ^ (c - 1 / 2) + 1)) * (t * Real.log (t / t₀) ^ 2)⁻¹ +
    (C₁ / L * (T ^ (c - 1 / 2) + 1)) * (t ^ 2)⁻¹

private lemma norm_integral_gonekIntegrand_ibp_le {c t₀ α β : ℝ}
    (ht₀ : 0 < t₀) (hα : 0 < α) (hαβ : α ≤ β)
    (hlog_ne : ∀ t ∈ Set.Icc α β, Real.log (t / t₀) ≠ 0) :
    ContinuousOn (awayWeightDeriv c t₀) (Set.Icc α β) ∧
      ‖∫ t in α..β, gonekIntegrand c t₀ t‖ ≤
        ‖awayWeight c t₀ β‖ + ‖awayWeight c t₀ α‖ +
          ∫ t in α..β, ‖awayWeightDeriv c t₀ t‖ := by
  have hg : ∀ t ∈ Set.Icc α β, HasDerivAt (awayAmpQuot c t₀) (awayAmpQuotDeriv c t₀ t) t :=
    fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le hα ht.1
      have hlog_t : HasDerivAt (fun x : ℝ ↦ Real.log (x / t₀)) t⁻¹ t := by
        refine (((hasDerivAt_id' t).div_const t₀).log (div_pos ht_pos ht₀).ne').congr_deriv ?_
        field_simp [ht_pos.ne', ht₀.ne']
      refine ((hasDerivAt_gonekAmp ht_pos).div hlog_t (hlog_ne t ht)).congr_deriv ?_
      dsimp [awayAmpQuotDeriv]
      field_simp [ht_pos.ne', hlog_ne t ht]
  have hu : ∀ t ∈ Set.Icc α β, HasDerivAt (awayWeight c t₀) (awayWeightDeriv c t₀ t) t :=
    fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le hα ht.1
      have h1 := (hg t ht).ofReal_comp.const_mul (-I)
      have h2 := (hasDerivAt_gonekErr (c := c) ht_pos).const_add 1
      exact (h1.mul h2).congr_deriv (by dsimp [awayWeightDeriv])
  have hu' : ContinuousOn (awayWeightDeriv c t₀) (Set.Icc α β) := by
    have hamp_c : ContinuousOn (gonekAmp c) (Set.Icc α β) := fun t ht ↦
      (hasDerivAt_gonekAmp (lt_of_lt_of_le hα ht.1)).continuousAt.continuousWithinAt
    have hlog_c := continuousOn_log_div_const ht₀ hα (b := β)
    have hg_c : ContinuousOn (awayAmpQuot c t₀) (Set.Icc α β) := fun t ht ↦
      (hg t ht).continuousAt.continuousWithinAt
    have hg'_c : ContinuousOn (awayAmpQuotDeriv c t₀) (Set.Icc α β) := by
      refine ContinuousOn.sub ?_ ?_
      · exact ((continuousOn_const.mul hamp_c).div
          (continuousOn_id : ContinuousOn (fun t : ℝ ↦ t) _)
          (fun t ht ↦ by rw [id_eq]; linarith [ht.1])).div hlog_c (fun t ht ↦ hlog_ne t ht)
      · exact hamp_c.div ((continuousOn_id : ContinuousOn (fun t : ℝ ↦ t) _).mul (hlog_c.pow 2))
          (fun t ht ↦ mul_ne_zero (by linarith [ht.1]) (pow_ne_zero 2 (hlog_ne t ht)))
    have hE_c : ContinuousOn (gonekErr c) (Set.Icc α β) :=
      (continuousOn_gonekErr c).mono fun _ ht ↦ lt_of_lt_of_le hα ht.1
    have hEd_c : ContinuousOn (gonekErrDeriv c) (Set.Icc α β) :=
      (continuousOn_gonekErrDeriv c).mono fun _ ht ↦ lt_of_lt_of_le hα ht.1
    exact ((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp hg'_c
      (mapsTo_univ _ _))).mul (continuousOn_const.add hE_c)).add
      ((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp hg_c
        (mapsTo_univ _ _))).mul hEd_c)
  have heq : ∫ t in α..β, gonekIntegrand c t₀ t =
      ∫ t in α..β, awayWeight c t₀ t * (I * (Real.log (t / t₀) : ℂ) *
        Complex.exp (I * (gonekPhase t₀ t : ℂ))) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hαβ] at ht
    have hl : (Real.log (t / t₀) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hlog_ne t ht)
    rw [gonekIntegrand_def]
    dsimp [awayWeight, awayAmpQuot]
    push_cast
    field_simp [hl]
    ring_nf
    simp only [Complex.I_sq]
    ring
  exact ⟨hu',
    (norm_integral_mul_exp_phase_ibp ht₀ hα hαβ hu hu').trans_eq' (congrArg norm heq.symm)⟩

private lemma integral_awayMajorant_le {c t₀ T α β C₀ C₁ L : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hL : 0 < L) (ht₀ : 0 < t₀)
    (hα : 4 ≤ α) (hαβ : α ≤ β) (hβT : β ≤ T)
    (hlog_ge : ∀ t ∈ Set.Icc α β, L ≤ |Real.log (t / t₀)|) :
    IntervalIntegrable (awayMajorant c t₀ T C₀ C₁ L) volume α β ∧
      ∫ t in α..β, awayMajorant c t₀ T C₀ C₁ L t ≤
        (2 * (1 + C₀) / L + 2 * (1 + C₀) / L + C₁ / (4 * L)) * (T ^ (c - 1 / 2) + 1) := by
  have hα_pos : 0 < α := by linarith
  have hne : ∀ t ∈ Set.Icc α β, t ≠ t₀ := fun t ht h0 ↦ by
    have h := hlog_ge t ht
    rw [h0, div_self ht₀.ne', Real.log_one, abs_zero] at h
    linarith
  have hlog_ne : ∀ t ∈ Set.Icc α β, Real.log (t / t₀) ≠ 0 := fun t ht h0 ↦ by
    have h := hlog_ge t ht; rw [h0, abs_zero] at h; linarith
  have hc1 : ContinuousOn (fun t : ℝ ↦ ((1 + C₀) / L) * (|c - 1 / 2| * t ^ (c - 3 / 2)))
      (Set.Icc α β) :=
    continuousOn_const.mul (continuousOn_const.mul
      (continuousOn_rpow_const_Icc hα_pos (c - 3 / 2)))
  have hc2 : ContinuousOn (fun t : ℝ ↦
      ((1 + C₀) * (T ^ (c - 1 / 2) + 1)) * (t * Real.log (t / t₀) ^ 2)⁻¹) (Set.Icc α β) :=
    continuousOn_const.mul (continuousOn_inv_mul_log_sq ht₀ hα_pos hlog_ne)
  have hc3 : ContinuousOn (fun t : ℝ ↦ (C₁ / L * (T ^ (c - 1 / 2) + 1)) * (t ^ 2)⁻¹)
      (Set.Icc α β) :=
    continuousOn_const.mul (continuousOn_inv_sq hα_pos)
  have hM_int : IntervalIntegrable (awayMajorant c t₀ T C₀ C₁ L) volume α β :=
    ((hc1.add hc2).add hc3).intervalIntegrable_of_Icc hαβ
  have h_inv_sq : ∫ t in α..β, (t ^ 2)⁻¹ ≤ 1 / 4 := by
    have hd : ∀ t ∈ [[α, β]], HasDerivAt (fun x : ℝ ↦ -x⁻¹) (t ^ 2)⁻¹ t := fun t ht ↦ by
      rw [Set.uIcc_of_le hαβ] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      refine (hasDerivAt_inv ht_pos.ne').neg.congr_deriv ?_
      ring
    have hcont := continuousOn_inv_sq hα_pos (b := β)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable_of_Icc hαβ)]
    have hα_inv : α⁻¹ ≤ 1 / 4 := (inv_anti₀ (by norm_num) hα).trans_eq (by norm_num)
    have hβ_inv : 0 ≤ β⁻¹ := inv_nonneg.mpr (by linarith)
    linarith
  have h_log_sq : ∫ t in α..β, (t * Real.log (t / t₀) ^ 2)⁻¹ ≤ 2 / L := by
    rw [integral_inv_mul_log_div_sq ht₀ hα_pos hαβ hne]
    have ha_bd : |(Real.log (α / t₀))⁻¹| ≤ 1 / L := by
      rw [abs_inv, one_div]; exact inv_anti₀ hL (hlog_ge α ⟨le_rfl, hαβ⟩)
    have hb_bd : |(Real.log (β / t₀))⁻¹| ≤ 1 / L := by
      rw [abs_inv, one_div]; exact inv_anti₀ hL (hlog_ge β ⟨hαβ, le_rfl⟩)
    calc (Real.log (α / t₀))⁻¹ - (Real.log (β / t₀))⁻¹
        ≤ |(Real.log (α / t₀))⁻¹ - (Real.log (β / t₀))⁻¹| := le_abs_self _
      _ ≤ |(Real.log (α / t₀))⁻¹| + |(Real.log (β / t₀))⁻¹| := abs_sub _ _
      _ ≤ 1 / L + 1 / L := add_le_add ha_bd hb_bd
      _ = 2 / L := by ring
  have h_rpow_int := integral_abs_sub_half_mul_rpow_le (c := c) hα hαβ hβT
  have hi1 : IntervalIntegrable (fun t : ℝ ↦
      ((1 + C₀) / L) * (|c - 1 / 2| * t ^ (c - 3 / 2))) volume α β :=
    hc1.intervalIntegrable_of_Icc hαβ
  have hi2 : IntervalIntegrable (fun t : ℝ ↦
      ((1 + C₀) * (T ^ (c - 1 / 2) + 1)) * (t * Real.log (t / t₀) ^ 2)⁻¹) volume α β :=
    hc2.intervalIntegrable_of_Icc hαβ
  have hi3 : IntervalIntegrable (fun t : ℝ ↦
      (C₁ / L * (T ^ (c - 1 / 2) + 1)) * (t ^ 2)⁻¹) volume α β :=
    hc3.intervalIntegrable_of_Icc hαβ
  refine ⟨hM_int, ?_⟩
  have hM_eval : ∫ t in α..β, awayMajorant c t₀ T C₀ C₁ L t =
      ((1 + C₀) / L) * (∫ t in α..β, |c - 1 / 2| * t ^ (c - 3 / 2)) +
        ((1 + C₀) * (T ^ (c - 1 / 2) + 1)) * (∫ t in α..β, (t * Real.log (t / t₀) ^ 2)⁻¹) +
        (C₁ / L * (T ^ (c - 1 / 2) + 1)) * (∫ t in α..β, (t ^ 2)⁻¹) := by
    dsimp [awayMajorant]
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
    simp_rw [intervalIntegral.integral_const_mul]
  rw [hM_eval]
  have hT_nn : 0 ≤ T ^ (c - 1 / 2) + 1 :=
    add_nonneg (Real.rpow_nonneg (by linarith) _) zero_le_one
  calc ((1 + C₀) / L) * (∫ t in α..β, |c - 1 / 2| * t ^ (c - 3 / 2)) +
        ((1 + C₀) * (T ^ (c - 1 / 2) + 1)) * (∫ t in α..β, (t * Real.log (t / t₀) ^ 2)⁻¹) +
        (C₁ / L * (T ^ (c - 1 / 2) + 1)) * (∫ t in α..β, (t ^ 2)⁻¹)
      ≤ ((1 + C₀) / L) * (2 * (T ^ (c - 1 / 2) + 1)) +
          ((1 + C₀) * (T ^ (c - 1 / 2) + 1)) * (2 / L) +
          (C₁ / L * (T ^ (c - 1 / 2) + 1)) * (1 / 4) := by gcongr
    _ = _ := by ring

/-- Uniform away-from-saddle bound `O(T ^ (c - 1 / 2) + 1)` for `4 ≤ α ≤ β ≤ T` whenever
`β ≤ t₀ / 2` or `3 * t₀ / 2 ≤ α`. -/
theorem norm_integral_away_from_saddle_le :
    ∃ C > 0, ∀ c ∈ Set.Icc (1 / 100 : ℝ) 2, ∀ t₀ T α β : ℝ,
      0 < t₀ → 4 ≤ α → α ≤ β → β ≤ T → (β ≤ t₀ / 2 ∨ 3 * t₀ / 2 ≤ α) →
      ‖∫ t in α..β, gonekIntegrand c t₀ t‖ ≤ C * (T ^ (c - 1 / 2) + 1) := by
  obtain ⟨C₀, hC₀, hE₀⟩ := exists_norm_gonekErr_le
  obtain ⟨C₁, hC₁, hE₁⟩ := exists_norm_gonekErrDeriv_le
  set L : ℝ := Real.log (3 / 2)
  have hL_pos : 0 < L := Real.log_pos (by norm_num)
  set C : ℝ := 2 * (1 + C₀) / L + 2 * (1 + C₀) / L + 2 * (1 + C₀) / L + C₁ / (4 * L)
  refine ⟨C, by positivity, fun c hc t₀ T α β ht₀ hα hαβ hβT hsplit ↦ ?_⟩
  have hα_pos : 0 < α := by linarith
  have hT_nn : 0 ≤ T := by linarith
  have hlog_ge : ∀ t ∈ Set.Icc α β, L ≤ |Real.log (t / t₀)| := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    rcases hsplit with hleft | hright
    · have hrat : t / t₀ ≤ 2 / 3 := by
        calc t / t₀ ≤ β / t₀ := div_le_div_of_nonneg_right ht.2 ht₀.le
          _ ≤ (t₀ / 2) / t₀ := div_le_div_of_nonneg_right hleft ht₀.le
          _ = 1 / 2 := by field_simp [ht₀.ne']
          _ ≤ 2 / 3 := by norm_num
      have hlog_le : Real.log (t / t₀) ≤ -L := by
        calc Real.log (t / t₀) ≤ Real.log (2 / 3) := Real.log_le_log (div_pos ht_pos ht₀) hrat
          _ = Real.log ((3 / 2 : ℝ)⁻¹) := by norm_num
          _ = -L := Real.log_inv (3 / 2)
      rw [abs_of_neg (by linarith)]
      linarith
    · have hrat : 3 / 2 ≤ t / t₀ := by
        calc (3 / 2 : ℝ) = (3 * t₀ / 2) / t₀ := by field_simp [ht₀.ne']
          _ ≤ α / t₀ := div_le_div_of_nonneg_right hright ht₀.le
          _ ≤ t / t₀ := div_le_div_of_nonneg_right ht.1 ht₀.le
      have hlog_ge' : L ≤ Real.log (t / t₀) := Real.log_le_log (by norm_num) hrat
      rw [abs_of_nonneg (hL_pos.le.trans hlog_ge')]
      exact hlog_ge'
  have hlog_ne : ∀ t ∈ Set.Icc α β, Real.log (t / t₀) ≠ 0 := fun t ht h0 ↦ by
    have h := hlog_ge t ht; rw [h0, abs_zero] at h; linarith
  obtain ⟨hu'_cont, hibp⟩ := norm_integral_gonekIntegrand_ibp_le (c := c) ht₀ hα_pos hαβ hlog_ne
  obtain ⟨hM_int, hM_le⟩ :=
    integral_awayMajorant_le (c := c) (T := T) hC₀ hC₁ hL_pos ht₀ hα hαβ hβT hlog_ge
  have h1E : ∀ t ∈ Set.Icc α β, ‖1 + gonekErr c t‖ ≤ 1 + C₀ := fun t ht ↦ by
    have ht1 : 1 ≤ t := by linarith [ht.1]
    have hC0t : C₀ / t ≤ C₀ := div_le_self hC₀.le ht1
    calc ‖1 + gonekErr c t‖ ≤ ‖(1 : ℂ)‖ + ‖gonekErr c t‖ := norm_add_le _ _
      _ ≤ 1 + C₀ / t := by rw [norm_one]; gcongr; exact hE₀ c hc t ht1
      _ ≤ 1 + C₀ := by gcongr
  have hamp_bd : ∀ t ∈ Set.Icc α β, gonekAmp c t ≤ T ^ (c - 1 / 2) + 1 := fun t ht ↦
    (gonekAmp_le_rpow hc.1 (by linarith [ht.1])).trans
      (rpow_sub_half_le_add_one (by linarith [ht.1]) (ht.2.trans hβT))
  have hg_bd : ∀ t ∈ Set.Icc α β, |awayAmpQuot c t₀ t| ≤ (T ^ (c - 1 / 2) + 1) / L :=
    fun t ht ↦ by
      dsimp [awayAmpQuot]
      rw [abs_div, abs_of_nonneg (gonekAmp_nonneg (by linarith [ht.1]))]
      exact div_le_div₀ (by positivity) (hamp_bd t ht) hL_pos (hlog_ge t ht)
  have hu_bd : ∀ t ∈ Set.Icc α β,
      ‖awayWeight c t₀ t‖ ≤ (1 + C₀) / L * (T ^ (c - 1 / 2) + 1) := fun t ht ↦ by
    dsimp [awayWeight]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |awayAmpQuot c t₀ t| * ‖1 + gonekErr c t‖ ≤ ((T ^ (c - 1 / 2) + 1) / L) * (1 + C₀) :=
          mul_le_mul (hg_bd t ht) (h1E t ht) (norm_nonneg _) (by positivity)
      _ = (1 + C₀) / L * (T ^ (c - 1 / 2) + 1) := by ring
  have hu'_bd : ∀ t ∈ Set.Icc α β,
      ‖awayWeightDeriv c t₀ t‖ ≤ awayMajorant c t₀ T C₀ C₁ L t := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    have ht4 : 4 ≤ t := by linarith [ht.1]
    have hamp_div : gonekAmp c t / t ≤ t ^ (c - 3 / 2) := by
      have hrp := gonekAmp_le_rpow hc.1 ht_pos
      calc gonekAmp c t / t ≤ t ^ (c - 1 / 2) / t := div_le_div_of_nonneg_right hrp ht_pos.le
        _ = t ^ (c - 3 / 2) := by
          nth_rewrite 2 [← Real.rpow_one t]
          rw [← Real.rpow_sub ht_pos]
          congr 1; ring
    have hg'_bd : |awayAmpQuotDeriv c t₀ t| ≤ |c - 1 / 2| * t ^ (c - 3 / 2) / L +
        (T ^ (c - 1 / 2) + 1) * (t * Real.log (t / t₀) ^ 2)⁻¹ := by
      dsimp [awayAmpQuotDeriv]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_div, abs_mul, abs_of_nonneg (gonekAmp_nonneg ht_pos.le),
          abs_of_pos ht_pos]
        refine div_le_div₀ (by positivity) ?_ hL_pos (hlog_ge t ht)
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hamp_div (abs_nonneg _)
      · rw [abs_div, abs_of_nonneg (gonekAmp_nonneg ht_pos.le),
          abs_of_nonneg (mul_nonneg ht_pos.le (sq_nonneg _)), div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hamp_bd t ht) (by positivity)
    dsimp [awayWeightDeriv, awayMajorant]
    calc ‖-I * (awayAmpQuotDeriv c t₀ t : ℂ) * (1 + gonekErr c t) +
            (-I * (awayAmpQuot c t₀ t : ℂ)) * gonekErrDeriv c t‖
        ≤ ‖-I * (awayAmpQuotDeriv c t₀ t : ℂ) * (1 + gonekErr c t)‖ +
            ‖(-I * (awayAmpQuot c t₀ t : ℂ)) * gonekErrDeriv c t‖ :=
          norm_add_le _ _
      _ = |awayAmpQuotDeriv c t₀ t| * ‖1 + gonekErr c t‖ +
            |awayAmpQuot c t₀ t| * ‖gonekErrDeriv c t‖ := by
          rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
            norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (|c - 1 / 2| * t ^ (c - 3 / 2) / L +
            (T ^ (c - 1 / 2) + 1) * (t * Real.log (t / t₀) ^ 2)⁻¹) * (1 + C₀) +
            ((T ^ (c - 1 / 2) + 1) / L) * (C₁ / t ^ 2) :=
          add_le_add
            (mul_le_mul hg'_bd (h1E t ht) (norm_nonneg _) (by positivity))
            (mul_le_mul (hg_bd t ht) (hE₁ c hc t ht4) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hint_le_M : ∫ t in α..β, ‖awayWeightDeriv c t₀ t‖ ≤
      ∫ t in α..β, awayMajorant c t₀ T C₀ C₁ L t :=
    intervalIntegral.integral_mono_on hαβ (hu'_cont.norm.intervalIntegrable_of_Icc hαβ) hM_int
      hu'_bd
  calc ‖∫ t in α..β, gonekIntegrand c t₀ t‖
      ≤ ‖awayWeight c t₀ β‖ + ‖awayWeight c t₀ α‖ + ∫ t in α..β, ‖awayWeightDeriv c t₀ t‖ := hibp
    _ ≤ (1 + C₀) / L * (T ^ (c - 1 / 2) + 1) + (1 + C₀) / L * (T ^ (c - 1 / 2) + 1) +
          ∫ t in α..β, awayMajorant c t₀ T C₀ C₁ L t :=
        add_le_add (add_le_add (hu_bd β ⟨hαβ, le_rfl⟩) (hu_bd α ⟨le_rfl, hαβ⟩)) hint_le_M
    _ ≤ (1 + C₀) / L * (T ^ (c - 1 / 2) + 1) + (1 + C₀) / L * (T ^ (c - 1 / 2) + 1) +
          (2 * (1 + C₀) / L + 2 * (1 + C₀) / L + C₁ / (4 * L)) * (T ^ (c - 1 / 2) + 1) := by
        gcongr
    _ = C * (T ^ (c - 1 / 2) + 1) := by dsimp [C]; ring

end RiemannZeta
