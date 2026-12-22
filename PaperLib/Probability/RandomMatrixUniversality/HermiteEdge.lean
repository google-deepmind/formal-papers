module

public import PaperLib.Probability.RandomMatrixUniversality.HermiteContour

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp

/-!
# Soft-Edge Plancherel--Rotach Limits and Antiderivative (`hermiteEps`) Asymptotics

This module establishes:
1. Pointwise Plancherel--Rotach edge convergence of `TauCeti.hermiteFunction` and its derivative
   (both at `hermiteEdgePt (n + 1)` and at the shifted index `n`) to `Real.airyAi` and
   `deriv Real.airyAi`.
2. Exact total integrals of odd and even Hermite functions and their Stirling soft-edge limit.
3. The antisymmetric antiderivative operator `skewEps` and `hermiteEps`, its fundamental calculus,
   parity, action on `deriv (TauCeti.hermiteFunction n)`, and soft-edge convergence and uniform
   boundedness of `hermiteEps (2 * m)`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Polynomial Real Set Topology
open scoped FourierTransform

namespace ProbabilityTheory

/-! ### Pointwise Plancherel--Rotach edge convergence to `Real.airyAi` and `deriv Real.airyAi` -/

private lemma complex_log_one_add_taylor_three {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3)‖ ≤ 2 * ‖z‖ ^ 4 := by
  let f : ℝ → ℂ := fun t ↦
    Complex.log (1 + (t : ℂ) * z) -
      ((t : ℂ) * z - ((t : ℂ) * z) ^ 2 / 2 + ((t : ℂ) * z) ^ 3 / 3)
  let f' : ℝ → ℂ := fun t ↦ -((t : ℂ) ^ 3 * z ^ 4 / (1 + (t : ℂ) * z))
  have hre : ∀ t ∈ uIcc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ (1 + (t : ℂ) * z).re := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hnorm : ‖(t : ℂ) * z‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left hz ht.1).trans (by linarith [ht.2])
    have hle : |((t : ℂ) * z).re| ≤ 1 / 2 := (Complex.abs_re_le_norm _).trans hnorm
    rw [Complex.add_re, Complex.one_re]; linarith [neg_abs_le ((t : ℂ) * z).re]
  have hnorm_ge : ∀ t ∈ uIcc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ ‖1 + (t : ℂ) * z‖ := fun t ht ↦
    (hre t ht).trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt f (f' t) t := fun t ht ↦ by
    have hpos : 0 < (1 + (t : ℂ) * z).re := lt_of_lt_of_le (by norm_num) (hre t ht)
    have hne : 1 + (t : ℂ) * z ≠ 0 := fun h ↦ by
      rw [h, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
    have htz : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    have h1tz : HasDerivAt (fun s : ℝ ↦ 1 + (s : ℂ) * z) z t := htz.const_add 1
    have hlog : HasDerivAt (fun s : ℝ ↦ Complex.log (1 + (s : ℂ) * z))
        (z / (1 + (t : ℂ) * z)) t := by
      have hclog := (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hpos)))
        |>.hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt t h1tz
      exact hclog.congr_deriv (by simp [div_eq_mul_inv, mul_comm])
    have hp2 : HasDerivAt (fun s : ℝ ↦ ((s : ℂ) * z) ^ 2 / 2) ((t : ℂ) * z ^ 2) t :=
      ((htz.pow 2).div_const 2).congr_deriv (by ring)
    have hp3 : HasDerivAt (fun s : ℝ ↦ ((s : ℂ) * z) ^ 3 / 3) ((t : ℂ) ^ 2 * z ^ 3) t :=
      ((htz.pow 3).div_const 3).congr_deriv (by ring)
    refine (hlog.sub ((htz.sub hp2).add hp3)).congr_deriv ?_
    dsimp only [f']
    have hne' : 1 + z * (t : ℂ) ≠ 0 := by rw [mul_comm]; exact hne
    field_simp [hne, hne']; ring
  have hf'_cont : ContinuousOn f' (uIcc 0 1) := by
    refine ContinuousOn.neg (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht h0 ↦ ?_)
    have := hnorm_ge t ht; rw [h0, norm_zero] at this; linarith
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hf'_cont.intervalIntegrable
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = Complex.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3) := by simp [f]
  rw [hf1, hf0, sub_zero] at hint; rw [← hint]
  have hbd : ∀ t ∈ uIoc (0 : ℝ) 1, ‖f' t‖ ≤ 2 * ‖z‖ ^ 4 := fun t ht ↦ by
    have ht' : t ∈ uIcc (0 : ℝ) 1 := uIoc_subset_uIcc ht
    rw [uIcc_of_le zero_le_one] at ht'
    dsimp only [f']
    rw [norm_neg, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ht'.1]
    have ht3 : t ^ 3 ≤ 1 := (pow_le_pow_left₀ ht'.1 ht'.2 3).trans_eq (one_pow 3)
    have hden := hnorm_ge t (by rwa [uIcc_of_le zero_le_one])
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden)]
    calc t ^ 3 * ‖z‖ ^ 4 ≤ 1 * ‖z‖ ^ 4 := mul_le_mul_of_nonneg_right ht3 (by positivity)
      _ = 2 * ‖z‖ ^ 4 * (1 / 2) := by ring
      _ ≤ 2 * ‖z‖ ^ 4 * ‖1 + (t : ℂ) * z‖ := mul_le_mul_of_nonneg_left hden (by positivity)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

private def hermiteEdgeIntegrand (m : ℕ) (s ξ : ℝ) : ℂ :=
  let r : ℝ := (m : ℝ) ^ (-(1 / 3 : ℝ))
  let z : ℂ := ((1 : ℂ) - Complex.I * (ξ : ℂ)) * (r : ℂ)
  (1 + z) ^ m * Complex.exp (((s ^ 2 * r / 4 : ℝ) : ℂ) - (m : ℂ) * z +
    (m : ℂ) * z ^ 2 / 2 + Complex.I * (s : ℂ) * ((ξ : ℂ) + Complex.I))

private def hermiteEdgePrefactor (m : ℕ) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.sqrt (Real.sqrt Real.pi / Stirling.stirlingSeq m)

private lemma tendsto_hermiteEdgePrefactor :
    Tendsto (fun n : ℕ ↦ hermiteEdgePrefactor (n + 1)) atTop (𝓝 ((2 * Real.pi)⁻¹)) := by
  have hst : Tendsto (fun n : ℕ ↦ Stirling.stirlingSeq (n + 1)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)
  have hdiv : Tendsto (fun n : ℕ ↦ Real.sqrt Real.pi / Stirling.stirlingSeq (n + 1))
      atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := Real.sqrt Real.pi)).div hst
      (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [div_self (Real.sqrt_pos.mpr Real.pi_pos).ne'] at h
    exact h.congr (fun _ ↦ rfl)
  simpa [hermiteEdgePrefactor, Real.sqrt_one, mul_one] using (hdiv.sqrt).const_mul (2 * Real.pi)⁻¹

private lemma hermiteContour_eq_edgeIntegrand {m : ℕ} (hm : 1 ≤ m) (s ξ : ℝ) :
    let u := 2 * Real.sqrt (m : ℝ) + s * (m : ℝ) ^ (-(1 / 6 : ℝ))
    let σ := Real.sqrt (m : ℝ) + (m : ℝ) ^ ((1 : ℝ) / 6)
    let t := (m : ℝ) ^ ((1 : ℝ) / 6) * ξ
    ((Real.exp (u ^ 2 / 4) : ℝ) : ℂ) * hermiteContourIntegrand m σ u t =
      ((((m : ℝ) / Real.exp 1) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * hermiteEdgeIntegrand m s ξ := by
  intro u σ t
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set p6 : ℝ := (m : ℝ) ^ ((1 : ℝ) / 6)
  set pm6 : ℝ := (m : ℝ) ^ (-(1 / 6 : ℝ))
  set r : ℝ := (m : ℝ) ^ (-(1 / 3 : ℝ))
  set z : ℂ := ((1 : ℂ) - Complex.I * (ξ : ℂ)) * (r : ℂ)
  have hr_mul : Real.sqrt (m : ℝ) * r = p6 := by
    dsimp only [r, p6]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm0]; congr 1; norm_num
  have hp6_inv : pm6 * p6 = 1 := by dsimp only [pm6, p6]; rw [← Real.rpow_add hm0]; norm_num
  have hp6_sq : pm6 ^ 2 = r := by
    dsimp only [pm6, r]; rw [← Real.rpow_mul_natCast hm0.le]; congr 1; norm_num
  have hlin : (σ : ℂ) - Complex.I * (t : ℂ) = (Real.sqrt (m : ℝ) : ℂ) * (1 + z) := by
    dsimp only [σ, t, z]; rw [show (m : ℝ) ^ ((1 : ℝ) / 6) = p6 from rfl, ← hr_mul]; push_cast; ring
  have hsm_pow : (Real.sqrt (m : ℝ) : ℂ) ^ m = (((m : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hm0.le]; congr 2; ring
  have hbase : ((((m : ℝ) / Real.exp 1) ^ ((m : ℝ) / 2) : ℝ) : ℂ) =
      (((m : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-((m : ℂ) / 2)) := by
    rw [Real.div_rpow hm0.le (Real.exp_pos 1).le, div_eq_mul_inv, ← Real.exp_mul, one_mul,
      ← Real.exp_neg, Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2; push_cast; ring
  rw [hermiteContourIntegrand_def, hlin, mul_pow, hsm_pow, hbase]
  unfold hermiteEdgeIntegrand
  rw [Complex.ofReal_exp]
  have hexp_eq : ((u ^ 2 / 4 : ℝ) : ℂ) +
      (-(((t : ℂ) + (σ : ℂ) * Complex.I) ^ 2 / 2) +
        Complex.I * (u : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I)) =
      -((m : ℂ) / 2) + (((s ^ 2 * r / 4 : ℝ) : ℂ) - (m : ℂ) * z +
        (m : ℂ) * z ^ 2 / 2 + Complex.I * (s : ℂ) * ((ξ : ℂ) + Complex.I)) := by
    set w : ℂ := (p6 : ℂ) * ((ξ : ℂ) + Complex.I)
    have hts : (t : ℂ) + (σ : ℂ) * Complex.I = Complex.I * (Real.sqrt (m : ℝ) : ℂ) + w := by
      dsimp only [t, σ, w]; push_cast; ring
    have hw_eq : w = Complex.I * (Real.sqrt (m : ℝ) : ℂ) * z := by
      dsimp only [w, z]; rw [← hr_mul]; push_cast; ring_nf; simp [Complex.I_sq]
    have hm_sq : (Real.sqrt (m : ℝ) : ℂ) ^ 2 = (m : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hm0.le, Complex.ofReal_natCast]
    have hδw : ((s * pm6 : ℝ) : ℂ) * w = (s : ℂ) * ((ξ : ℂ) + Complex.I) := by
      dsimp only [w]
      calc ((s * pm6 : ℝ) : ℂ) * ((p6 : ℂ) * ((ξ : ℂ) + Complex.I))
          = (s : ℂ) * (((pm6 * p6 : ℝ) : ℂ)) * ((ξ : ℂ) + Complex.I) := by push_cast; ring
        _ = (s : ℂ) * ((ξ : ℂ) + Complex.I) := by rw [hp6_inv]; push_cast; ring
    have hδ2 : ((s * pm6) ^ 2 / 4 : ℝ) = s ^ 2 * r / 4 := by rw [mul_pow, hp6_sq]
    rw [hts]; dsimp only [u]
    have hu_exp : (((2 * Real.sqrt (m : ℝ) + s * pm6) ^ 2 / 4 : ℝ) : ℂ) =
        (m : ℂ) + (Real.sqrt (m : ℝ) : ℂ) * ((s * pm6 : ℝ) : ℂ) + ((s ^ 2 * r / 4 : ℝ) : ℂ) := by
      rw [← hδ2]; push_cast; linear_combination hm_sq
    rw [hu_exp]
    have hstep :
        (m : ℂ) + (Real.sqrt (m : ℝ) : ℂ) * ((s * pm6 : ℝ) : ℂ) + ((s ^ 2 * r / 4 : ℝ) : ℂ) +
          (-((Complex.I * (Real.sqrt (m : ℝ) : ℂ) + w) ^ 2 / 2) +
            Complex.I * (2 * (Real.sqrt (m : ℝ) : ℂ) + ((s * pm6 : ℝ) : ℂ)) *
              (Complex.I * (Real.sqrt (m : ℝ) : ℂ) + w)) =
        -((m : ℂ) / 2) + ((s ^ 2 * r / 4 : ℝ) : ℂ) + Complex.I * (Real.sqrt (m : ℝ) : ℂ) * w -
          w ^ 2 / 2 + Complex.I * (((s * pm6 : ℝ) : ℂ) * w) := by
      rw [← hm_sq]; ring_nf; simp [Complex.I_sq]; ring
    have h2 : Complex.I * (Real.sqrt (m : ℝ) : ℂ) * w - w ^ 2 / 2 =
        -(m : ℂ) * z + (m : ℂ) * z ^ 2 / 2 := by
      rw [hw_eq, ← hm_sq]; ring_nf; simp [Complex.I_sq]; ring
    have hcast_u : ((2 * Real.sqrt (m : ℝ) + s * pm6 : ℝ) : ℂ) =
        2 * (Real.sqrt (m : ℝ) : ℂ) + ((s * pm6 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast_u, hstep, hδw]
    linear_combination h2
  calc Complex.exp ((u ^ 2 / 4 : ℝ) : ℂ) *
        ((((m : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * (1 + z) ^ m *
          Complex.exp (-(((t : ℂ) + (σ : ℂ) * Complex.I) ^ 2 / 2) +
            Complex.I * (u : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I)))
      = (((m : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * (1 + z) ^ m *
          (Complex.exp ((u ^ 2 / 4 : ℝ) : ℂ) *
            Complex.exp (-(((t : ℂ) + (σ : ℂ) * Complex.I) ^ 2 / 2) +
              Complex.I * (u : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I))) := by ring
    _ = (((m : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * (1 + z) ^ m *
          (Complex.exp (-((m : ℂ) / 2)) *
            Complex.exp (((s ^ 2 * r / 4 : ℝ) : ℂ) - (m : ℂ) * z +
              (m : ℂ) * z ^ 2 / 2 + Complex.I * (s : ℂ) * ((ξ : ℂ) + Complex.I))) := by
        rw [← Complex.exp_add, hexp_eq, Complex.exp_add]
    _ = _ := by ring

private lemma prefactor_eq_ratio {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) ^ (-(1 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 12) *
      ((((m : ℝ) / Real.exp 1) ^ ((m : ℝ) / 2) * (m : ℝ) ^ ((1 : ℝ) / 6)) /
        (Real.sqrt (2 * Real.pi) * Real.sqrt ((m.factorial : ℝ) * Real.sqrt Real.pi))) =
      hermiteEdgePrefactor m := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hst_pos : 0 < Stirling.stirlingSeq m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact Stirling.stirlingSeq'_pos k
  have hfac : (m.factorial : ℝ) =
      Stirling.stirlingSeq m * (Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) := by
    rw [Stirling.stirlingSeq, div_mul_cancel₀ _ (by positivity)]
  have hden : Real.sqrt ((m.factorial : ℝ) * Real.sqrt Real.pi) =
      Real.sqrt (Stirling.stirlingSeq m) * (2 : ℝ) ^ ((1 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 4) *
        Real.pi ^ ((1 : ℝ) / 4) * ((m : ℝ) / Real.exp 1) ^ ((m : ℝ) / 2) := by
    have hpow_m : Real.sqrt (((m : ℝ) / Real.exp 1) ^ m) =
        ((m : ℝ) / Real.exp 1) ^ ((m : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [hfac, show Stirling.stirlingSeq m * (Real.sqrt (2 * (m : ℝ)) *
        ((m : ℝ) / Real.exp 1) ^ m) * Real.sqrt Real.pi =
      Stirling.stirlingSeq m * (Real.sqrt (2 * (m : ℝ)) * Real.sqrt Real.pi) *
        ((m : ℝ) / Real.exp 1) ^ m by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul hst_pos.le, Real.sqrt_mul (Real.sqrt_nonneg _),
      hpow_m, Real.sqrt_eq_rpow (2 * (m : ℝ)), Real.sqrt_eq_rpow ((2 * (m : ℝ)) ^ _),
      ← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) hm0.le,
      Real.sqrt_eq_rpow Real.pi, Real.sqrt_eq_rpow (Real.pi ^ _), ← Real.rpow_mul Real.pi_pos.le,
      show (1 : ℝ) / 2 * (1 / 2) = 1 / 4 by norm_num]
    ring
  rw [hden, hermiteEdgePrefactor, Real.sqrt_div (Real.sqrt_nonneg _)]
  have hpi : Real.sqrt (Real.sqrt Real.pi) = Real.pi ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le]; norm_num
  have hsqrt2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) _
  have hm14 : (m : ℝ) ^ ((1 : ℝ) / 12) * (m : ℝ) ^ ((1 : ℝ) / 6) = (m : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_add hm0]; congr 1; norm_num
  have hpi_sq : Real.sqrt Real.pi * Real.pi ^ ((1 : ℝ) / 4) * Real.pi ^ ((1 : ℝ) / 4) =
      Real.pi := by
    rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos]
    norm_num
  have h2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2b : (2 : ℝ) ^ (-(1 : ℝ) / 4) = ((2 : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
    rw [neg_div, Real.rpow_neg (by norm_num)]
  have h2c : (2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt 2 := by
    rw [← Real.rpow_add two_pos, Real.sqrt_eq_rpow]; congr 1; norm_num
  rw [hpi, hsqrt2pi, h2b]
  have hne1 : ((m : ℝ) / Real.exp 1) ^ ((m : ℝ) / 2) ≠ 0 := by positivity
  have hne2 : (m : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := by positivity
  have hne3 : Real.sqrt (Stirling.stirlingSeq m) ≠ 0 := (Real.sqrt_pos.mpr hst_pos).ne'
  have hne4 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := by positivity
  have hne5 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hne6 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hne7 : Real.pi ^ ((1 : ℝ) / 4) ≠ 0 := by positivity
  field_simp [hne1, hne2, hne3, hne4, hne5, hne6, hne7, Real.pi_ne_zero]
  calc (m : ℝ) ^ ((1 : ℝ) / 12) * 2 * (m : ℝ) ^ ((1 : ℝ) / 6) * Real.pi
      = ((m : ℝ) ^ ((1 : ℝ) / 12) * (m : ℝ) ^ ((1 : ℝ) / 6)) * (2 * Real.pi) := by ring
    _ = (m : ℝ) ^ ((1 : ℝ) / 4) * (Real.sqrt 2 * Real.sqrt 2) *
          (Real.sqrt Real.pi * Real.pi ^ ((1 : ℝ) / 4) * Real.pi ^ ((1 : ℝ) / 4)) := by
        rw [hm14, h2_sq, hpi_sq]; ring
    _ = (m : ℝ) ^ ((1 : ℝ) / 4) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 4) *
          Real.sqrt 2) *
          (Real.sqrt Real.pi * Real.pi ^ ((1 : ℝ) / 4) * Real.pi ^ ((1 : ℝ) / 4)) := by
        rw [h2c]
    _ = _ := by ring

private lemma hermiteFunction_edge_eq_prefactor_mul {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    (2 : ℝ) ^ (-(1 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 12) *
      TauCeti.hermiteFunction m (hermiteEdgePt m s) =
    hermiteEdgePrefactor m * (∫ ξ : ℝ, hermiteEdgeIntegrand m s ξ).re := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set p6 := (m : ℝ) ^ ((1 : ℝ) / 6)
  have hp6 : 0 < p6 := by positivity
  set u := 2 * Real.sqrt (m : ℝ) + s * (m : ℝ) ^ (-(1 / 6 : ℝ))
  set x := u / Real.sqrt 2
  set σ := Real.sqrt (m : ℝ) + p6
  have hux : x * Real.sqrt 2 = u := div_mul_cancel₀ u (Real.sqrt_pos.mpr two_pos).ne'
  have hx2 : x ^ 2 / 2 = u ^ 2 / 4 := by
    dsimp only [x]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [hermiteEdgePt_eq_div_sqrt_two hm s, hermiteFunction_eq_contourIntegral m σ x, hux, hx2]
  have hcov : ∫ t : ℝ, hermiteContourIntegrand m σ u t =
      (p6 : ℂ) * ∫ ξ : ℝ, hermiteContourIntegrand m σ u (p6 * ξ) := by
    have h := Measure.integral_comp_mul_left (g := hermiteContourIntegrand m σ u) p6
    rw [abs_of_pos (inv_pos.mpr hp6), Complex.real_smul, Complex.ofReal_inv] at h
    have h2 := congrArg ((p6 : ℂ) * ·) h
    rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hp6.ne')] at h2
    exact h2.symm
  have hint_eq : ((Real.exp (u ^ 2 / 4) : ℝ) : ℂ) *
        ∫ ξ : ℝ, hermiteContourIntegrand m σ u (p6 * ξ) =
      ((((m : ℝ) / Real.exp 1) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
        ∫ ξ : ℝ, hermiteEdgeIntegrand m s ξ := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ξ ↦ hermiteContour_eq_edgeIntegrand hm s ξ)
  have hre := congrArg Complex.re hint_eq
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hre
  rw [hcov, Complex.re_ofReal_mul]
  calc (2 : ℝ) ^ (-(1 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 12) *
        (Real.exp (u ^ 2 / 4) /
          (Real.sqrt (2 * Real.pi) * Real.sqrt ((m.factorial : ℝ) * Real.sqrt Real.pi)) *
          (p6 * (∫ ξ : ℝ, hermiteContourIntegrand m σ u (p6 * ξ)).re))
      = (2 : ℝ) ^ (-(1 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 12) *
          (p6 / (Real.sqrt (2 * Real.pi) * Real.sqrt ((m.factorial : ℝ) * Real.sqrt Real.pi))) *
          (Real.exp (u ^ 2 / 4) * (∫ ξ : ℝ, hermiteContourIntegrand m σ u (p6 * ξ)).re) := by ring
    _ = (2 : ℝ) ^ (-(1 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 12) *
          ((((m : ℝ) / Real.exp 1) ^ ((m : ℝ) / 2) * p6) /
            (Real.sqrt (2 * Real.pi) * Real.sqrt ((m.factorial : ℝ) * Real.sqrt Real.pi))) *
          (∫ ξ : ℝ, hermiteEdgeIntegrand m s ξ).re := by rw [hre]; ring
    _ = hermiteEdgePrefactor m * (∫ ξ : ℝ, hermiteEdgeIntegrand m s ξ).re := by
        rw [prefactor_eq_ratio hm]

private lemma deriv_hermiteFunction_edge_eq_prefactor_mul {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    (2 : ℝ) ^ (-(3 : ℝ) / 4) * (m : ℝ) ^ (-(1 : ℝ) / 12) *
      deriv (TauCeti.hermiteFunction m) (hermiteEdgePt m s) =
    hermiteEdgePrefactor m *
      (∫ ξ : ℝ, (Complex.I * ((ξ : ℂ) + Complex.I) +
        ((s * (m : ℝ) ^ (-(1 / 3 : ℝ)) / 2 : ℝ) : ℂ)) * hermiteEdgeIntegrand m s ξ).re := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set p6 := (m : ℝ) ^ ((1 : ℝ) / 6)
  have hp6 : 0 < p6 := by positivity
  set u := 2 * Real.sqrt (m : ℝ) + s * (m : ℝ) ^ (-(1 / 6 : ℝ))
  set x := u / Real.sqrt 2
  set σ := Real.sqrt (m : ℝ) + p6
  have hux : x * Real.sqrt 2 = u := div_mul_cancel₀ u (Real.sqrt_pos.mpr two_pos).ne'
  have hx2 : x ^ 2 / 2 = u ^ 2 / 4 := by
    dsimp only [x]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [hermiteEdgePt_eq_div_sqrt_two hm s, deriv_hermiteFunction_eq_contourIntegral m σ x, hux, hx2]
  let g : ℝ → ℂ := fun t ↦
    ((x : ℂ) + Complex.I * (Real.sqrt 2 : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I)) *
      hermiteContourIntegrand m σ u t
  have hcov : ∫ t : ℝ, g t = (p6 : ℂ) * ∫ ξ : ℝ, g (p6 * ξ) := by
    have h := Measure.integral_comp_mul_left (g := g) p6
    rw [abs_of_pos (inv_pos.mpr hp6), Complex.real_smul, Complex.ofReal_inv] at h
    have h2 := congrArg ((p6 : ℂ) * ·) h
    rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hp6.ne')] at h2
    exact h2.symm
  have hlin_pt : ∀ ξ : ℝ,
      (x : ℂ) + Complex.I * (Real.sqrt 2 : ℂ) * (((p6 * ξ : ℝ) : ℂ) + (σ : ℂ) * Complex.I) =
      ((Real.sqrt 2 * p6 : ℝ) : ℂ) *
        (Complex.I * ((ξ : ℂ) + Complex.I) + ((s * (m : ℝ) ^ (-(1 / 3 : ℝ)) / 2 : ℝ) : ℂ)) := by
    intro ξ
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have h1 : x - Real.sqrt 2 * σ =
        s * (m : ℝ) ^ (-(1 / 6 : ℝ)) / Real.sqrt 2 - Real.sqrt 2 * p6 := by
      dsimp only [x, u, σ]; field_simp [(Real.sqrt_pos.mpr two_pos).ne']; rw [hs2]; ring
    have h2 : s * (m : ℝ) ^ (-(1 / 6 : ℝ)) / Real.sqrt 2 =
        Real.sqrt 2 * p6 * (s * (m : ℝ) ^ (-(1 / 3 : ℝ)) / 2) := by
      dsimp only [p6]
      have hpow : (m : ℝ) ^ ((1 : ℝ) / 6) * (m : ℝ) ^ (-(1 / 3 : ℝ)) =
          (m : ℝ) ^ (-(1 / 6 : ℝ)) := by rw [← Real.rpow_add hm0]; congr 1; norm_num
      calc s * (m : ℝ) ^ (-(1 / 6 : ℝ)) / Real.sqrt 2
          = s * ((m : ℝ) ^ ((1 : ℝ) / 6) * (m : ℝ) ^ (-(1 / 3 : ℝ))) / Real.sqrt 2 := by rw [hpow]
        _ = Real.sqrt 2 * (m : ℝ) ^ ((1 : ℝ) / 6) * (s * (m : ℝ) ^ (-(1 / 3 : ℝ)) / 2) := by
            field_simp [(Real.sqrt_pos.mpr two_pos).ne']; rw [hs2]
    have hrew : (x : ℂ) + Complex.I * (Real.sqrt 2 : ℂ) *
          (((p6 * ξ : ℝ) : ℂ) + (σ : ℂ) * Complex.I) =
        ((x - Real.sqrt 2 * σ : ℝ) : ℂ) + Complex.I * (Real.sqrt 2 : ℂ) * ((p6 * ξ : ℝ) : ℂ) := by
      push_cast; ring_nf; simp [Complex.I_sq]; ring
    rw [hrew, h1, h2]; push_cast; ring_nf; simp [Complex.I_sq]; ring
  have hint_eq : ((Real.exp (u ^ 2 / 4) : ℝ) : ℂ) * ∫ ξ : ℝ, g (p6 * ξ) =
      ((((m : ℝ) / Real.exp 1) ^ ((m : ℝ) / 2) * (Real.sqrt 2 * p6) : ℝ) : ℂ) *
        ∫ ξ : ℝ, (Complex.I * ((ξ : ℂ) + Complex.I) +
          ((s * (m : ℝ) ^ (-(1 / 3 : ℝ)) / 2 : ℝ) : ℂ)) * hermiteEdgeIntegrand m s ξ := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [g]; rw [hlin_pt ξ]
    have hbase := hermiteContour_eq_edgeIntegrand hm s ξ
    calc ((Real.exp (u ^ 2 / 4) : ℝ) : ℂ) *
          (((Real.sqrt 2 * p6 : ℝ) : ℂ) *
            (Complex.I * ((ξ : ℂ) + Complex.I) + ((s * (m : ℝ) ^ (-(1 / 3 : ℝ)) / 2 : ℝ) : ℂ)) *
            hermiteContourIntegrand m σ u (p6 * ξ))
        = ((Real.sqrt 2 * p6 : ℝ) : ℂ) *
            (Complex.I * ((ξ : ℂ) + Complex.I) + ((s * (m : ℝ) ^ (-(1 / 3 : ℝ)) / 2 : ℝ) : ℂ)) *
            (((Real.exp (u ^ 2 / 4) : ℝ) : ℂ) * hermiteContourIntegrand m σ u (p6 * ξ)) := by ring
      _ = ((Real.sqrt 2 * p6 : ℝ) : ℂ) *
            (Complex.I * ((ξ : ℂ) + Complex.I) + ((s * (m : ℝ) ^ (-(1 / 3 : ℝ)) / 2 : ℝ) : ℂ)) *
            (((((m : ℝ) / Real.exp 1) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
              hermiteEdgeIntegrand m s ξ) := by rw [hbase]
      _ = _ := by push_cast; ring
  have hre := congrArg Complex.re hint_eq
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hre
  have hscale : (2 : ℝ) ^ (-(3 : ℝ) / 4) * (m : ℝ) ^ (-(1 : ℝ) / 12) * (Real.sqrt 2 * p6) =
      (2 : ℝ) ^ (-(1 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 12) := by
    dsimp only [p6]
    have h2 : (2 : ℝ) ^ (-(3 : ℝ) / 4) * Real.sqrt 2 = (2 : ℝ) ^ (-(1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add two_pos]; congr 1; norm_num
    have hm' : (m : ℝ) ^ (-(1 : ℝ) / 12) * (m : ℝ) ^ ((1 : ℝ) / 6) = (m : ℝ) ^ ((1 : ℝ) / 12) := by
      rw [← Real.rpow_add hm0]; congr 1; norm_num
    calc (2 : ℝ) ^ (-(3 : ℝ) / 4) * (m : ℝ) ^ (-(1 : ℝ) / 12) *
          (Real.sqrt 2 * (m : ℝ) ^ ((1 : ℝ) / 6))
        = ((2 : ℝ) ^ (-(3 : ℝ) / 4) * Real.sqrt 2) *
            ((m : ℝ) ^ (-(1 : ℝ) / 12) * (m : ℝ) ^ ((1 : ℝ) / 6)) := by ring
      _ = _ := by rw [h2, hm']
  change (2 : ℝ) ^ (-(3 : ℝ) / 4) * (m : ℝ) ^ (-(1 : ℝ) / 12) *
      (Real.exp (u ^ 2 / 4) /
        (Real.sqrt (2 * Real.pi) * Real.sqrt ((m.factorial : ℝ) * Real.sqrt Real.pi)) *
        (∫ t : ℝ, g t).re) = _
  rw [hcov, Complex.re_ofReal_mul]
  calc (2 : ℝ) ^ (-(3 : ℝ) / 4) * (m : ℝ) ^ (-(1 : ℝ) / 12) *
        (Real.exp (u ^ 2 / 4) /
          (Real.sqrt (2 * Real.pi) * Real.sqrt ((m.factorial : ℝ) * Real.sqrt Real.pi)) *
          (p6 * (∫ ξ : ℝ, g (p6 * ξ)).re))
      = (2 : ℝ) ^ (-(3 : ℝ) / 4) * (m : ℝ) ^ (-(1 : ℝ) / 12) *
          (p6 / (Real.sqrt (2 * Real.pi) * Real.sqrt ((m.factorial : ℝ) * Real.sqrt Real.pi))) *
          (Real.exp (u ^ 2 / 4) * (∫ ξ : ℝ, g (p6 * ξ)).re) := by ring
    _ = ((2 : ℝ) ^ (-(3 : ℝ) / 4) * (m : ℝ) ^ (-(1 : ℝ) / 12) * (Real.sqrt 2 * p6)) *
          ((((m : ℝ) / Real.exp 1) ^ ((m : ℝ) / 2) * p6) /
            (Real.sqrt (2 * Real.pi) * Real.sqrt ((m.factorial : ℝ) * Real.sqrt Real.pi))) *
          (∫ ξ : ℝ, (Complex.I * ((ξ : ℂ) + Complex.I) +
            ((s * (m : ℝ) ^ (-(1 / 3 : ℝ)) / 2 : ℝ) : ℂ)) * hermiteEdgeIntegrand m s ξ).re := by
        rw [hre]; ring
    _ = hermiteEdgePrefactor m *
          (∫ ξ : ℝ, (Complex.I * ((ξ : ℂ) + Complex.I) +
            ((s * (m : ℝ) ^ (-(1 / 3 : ℝ)) / 2 : ℝ) : ℂ)) * hermiteEdgeIntegrand m s ξ).re := by
        rw [hscale, prefactor_eq_ratio hm]

private lemma log_one_add_sub_add_sq_le_edge {r : ℝ} (hr : 0 ≤ r) :
    Real.log (1 + r) - r + r ^ 2 / 2 ≤ r ^ 3 / 3 := by
  let g : ℝ → ℝ := fun x ↦ x ^ 3 / 3 - x ^ 2 / 2 + x - Real.log (1 + x)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (x ^ 3 / (1 + x)) x := fun x hx ↦ by
    have hx1 : (1 : ℝ) + x ≠ 0 := by linarith [mem_Ici.mp hx]
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x :=
      ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x :=
      ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + x)⁻¹) x :=
      ((Real.hasDerivAt_log hx1).comp x ((hasDerivAt_id x).const_add 1)).congr_deriv (mul_one _)
    refine (((h1.sub h2).add (hasDerivAt_id x)).sub h3).congr_deriv ?_
    field_simp [hx1]; ring
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hderiv x (interior_subset hx)).deriv]
        have hx0 : 0 ≤ x := mem_Ici.mp (interior_subset hx); positivity)
  have hg0 : g 0 ≤ g r := hmono (mem_Ici.mpr le_rfl) hr hr
  simp only [g, zero_pow (by decide : 3 ≠ 0), zero_div, zero_pow (by decide : 2 ≠ 0), sub_zero,
    add_zero, Real.log_one] at hg0
  linarith

private lemma norm_hermiteEdgeIntegrand_le {m : ℕ} (hm : 1 ≤ m) {s S : ℝ} (hs : |s| ≤ S)
    (ξ : ℝ) :
    ‖hermiteEdgeIntegrand m s ξ‖ ≤
      Real.exp (1 / 3 + S + S ^ 2 / 4) * Real.exp (-(1 / 4) * ξ ^ 2) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  set p6 := (m : ℝ) ^ ((1 : ℝ) / 6)
  set δ := s * (m : ℝ) ^ (-(1 / 6 : ℝ))
  set u := 2 * Real.sqrt (m : ℝ) + δ
  set σ := Real.sqrt (m : ℝ) + p6
  set t := p6 * ξ
  have hσ_pos : 0 < σ := by positivity
  have heq := congrArg norm (hermiteContour_eq_edgeIntegrand hm s ξ)
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (by positivity : 0 ≤ ((m : ℝ) / Real.exp 1) ^ ((m : ℝ) / 2)),
    norm_hermiteContourIntegrand] at heq
  have hstep := norm_sub_I_mul_pow_mul_exp_le (n := m) hσ_pos t
  have hp6_cube : p6 ^ 3 = Real.sqrt (m : ℝ) := by
    dsimp only [p6]; rw [← Real.rpow_mul_natCast hm0.le, Real.sqrt_eq_rpow]; congr 1; norm_num
  have hgauss_exp : (1 / 4 : ℝ) * ξ ^ 2 ≤ (σ ^ 2 - (m : ℝ)) / (2 * σ ^ 2) * t ^ 2 := by
    have hdiff : σ ^ 2 - (m : ℝ) = 2 * Real.sqrt (m : ℝ) * p6 + p6 ^ 2 := by
      dsimp only [σ]; nlinarith [Real.sq_sqrt hm0.le]
    have hp6_le : p6 ≤ Real.sqrt (m : ℝ) := by
      dsimp only [p6]; rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
    have hσ_le : σ ^ 2 ≤ 4 * (m : ℝ) := by dsimp only [σ]; nlinarith [Real.sq_sqrt hm0.le, hp6_le]
    have hnum : (m : ℝ) ≤ (Real.sqrt (m : ℝ) * p6) * p6 ^ 2 := by
      have : Real.sqrt (m : ℝ) * p6 ^ 3 = (m : ℝ) := by rw [hp6_cube, Real.mul_self_sqrt hm0.le]
      linarith
    have hcoef : (1 / 4 : ℝ) ≤ (σ ^ 2 - (m : ℝ)) / (2 * σ ^ 2) * p6 ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), hdiff]
      nlinarith [hσ_le, hnum, sq_nonneg (p6 ^ 2)]
    calc (1 / 4 : ℝ) * ξ ^ 2 ≤ ((σ ^ 2 - (m : ℝ)) / (2 * σ ^ 2) * p6 ^ 2) * ξ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (sq_nonneg ξ)
      _ = (σ ^ 2 - (m : ℝ)) / (2 * σ ^ 2) * t ^ 2 := by dsimp only [t]; ring
  set r := p6 / Real.sqrt (m : ℝ)
  have hphase : Real.exp (u ^ 2 / 4 + σ ^ 2 / 2 - u * σ) * σ ^ m =
      ((m : ℝ) / Real.exp 1) ^ ((m : ℝ) / 2) *
        Real.exp ((m : ℝ) * (Real.log (1 + r) - r + r ^ 2 / 2) - δ * p6 + δ ^ 2 / 4) := by
    have hsm0 : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
    have hσ_eq : σ = Real.sqrt (m : ℝ) * (1 + r) := by dsimp only [σ, r]; field_simp [hsm0.ne']
    have hσn : σ ^ m = (m : ℝ) ^ ((m : ℝ) / 2) * Real.exp ((m : ℝ) * Real.log (1 + r)) := by
      rw [hσ_eq, mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hm0.le,
        show (1 : ℝ) / 2 * (m : ℝ) = (m : ℝ) / 2 by ring, Real.exp_natCast_mul,
        Real.exp_log (by positivity)]
    have hbase : ((m : ℝ) / Real.exp 1) ^ ((m : ℝ) / 2) =
        (m : ℝ) ^ ((m : ℝ) / 2) * Real.exp (-((m : ℝ) / 2)) := by
      rw [Real.div_rpow hm0.le (Real.exp_pos 1).le, div_eq_mul_inv, ← Real.exp_mul, one_mul,
        ← Real.exp_neg]
    rw [hσn, hbase, mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    have hp6_eq : p6 = Real.sqrt (m : ℝ) * r := by dsimp only [r]; field_simp [hsm0.ne']
    have hm2 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm0.le
    have halg : u ^ 2 / 4 + σ ^ 2 / 2 - u * σ =
        -(m : ℝ) / 2 + (m : ℝ) * (-r + r ^ 2 / 2) - δ * p6 + δ ^ 2 / 4 := by
      dsimp only [u, σ]; rw [hp6_eq]
      linear_combination (-(1 / 2) - r + r ^ 2 / 2) * hm2
    linarith
  have hE_le : (m : ℝ) * (Real.log (1 + r) - r + r ^ 2 / 2) - δ * p6 + δ ^ 2 / 4 ≤
      1 / 3 + S + S ^ 2 / 4 := by
    have hnr3 : (m : ℝ) * (r ^ 3 / 3) = 1 / 3 := by
      dsimp only [r]
      rw [div_pow, hp6_cube, show Real.sqrt (m : ℝ) ^ 3 = Real.sqrt (m : ℝ) ^ 2 * Real.sqrt (m : ℝ)
        by ring, Real.sq_sqrt hm0.le]
      field_simp [(Real.sqrt_pos.mpr hm0).ne', hm0.ne']
    have h1 : (m : ℝ) * (Real.log (1 + r) - r + r ^ 2 / 2) ≤ 1 / 3 :=
      (mul_le_mul_of_nonneg_left (log_one_add_sub_add_sq_le_edge (by positivity)) hm0.le).trans_eq
        hnr3
    have hδp6 : δ * p6 = s := by
      dsimp only [δ, p6]; rw [mul_assoc, ← Real.rpow_add hm0]; norm_num
    have hnm1 : (m : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hm0.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hm1 (by norm_num))
    have hδ2 : δ ^ 2 ≤ S ^ 2 := by
      dsimp only [δ]
      rw [mul_pow, ← Real.rpow_mul_natCast hm0.le,
        show -(1 / 6 : ℝ) * ((2 : ℕ) : ℝ) = -(1 / 3 : ℝ) by norm_num]
      have hs2 : s ^ 2 ≤ S ^ 2 := by rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg s) hs 2
      calc s ^ 2 * (m : ℝ) ^ (-(1 / 3 : ℝ)) ≤ s ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hnm1 (sq_nonneg s)
        _ ≤ S ^ 2 := by linarith
    have hns : -s ≤ S := (neg_le_abs s).trans hs
    rw [hδp6]; linarith
  have hbase_pos : 0 < ((m : ℝ) / Real.exp 1) ^ ((m : ℝ) / 2) := by positivity
  refine le_of_mul_le_mul_left ?_ hbase_pos
  rw [← heq]
  calc Real.exp (u ^ 2 / 4) *
        (‖(σ : ℂ) - Complex.I * (t : ℂ)‖ ^ m * Real.exp (-(t ^ 2 / 2) + σ ^ 2 / 2 - u * σ))
      = Real.exp (u ^ 2 / 4 + σ ^ 2 / 2 - u * σ) *
          (‖(σ : ℂ) - Complex.I * (t : ℂ)‖ ^ m * Real.exp (-(t ^ 2 / 2))) := by
        rw [show Real.exp (-(t ^ 2 / 2) + σ ^ 2 / 2 - u * σ) =
          Real.exp (σ ^ 2 / 2 - u * σ) * Real.exp (-(t ^ 2 / 2)) by
            rw [← Real.exp_add]; congr 1; ring,
          show Real.exp (u ^ 2 / 4 + σ ^ 2 / 2 - u * σ) =
          Real.exp (u ^ 2 / 4) * Real.exp (σ ^ 2 / 2 - u * σ) by
            rw [← Real.exp_add]; congr 1; ring]
        ring
    _ ≤ Real.exp (u ^ 2 / 4 + σ ^ 2 / 2 - u * σ) *
          (σ ^ m * Real.exp (-((σ ^ 2 - (m : ℝ)) / (2 * σ ^ 2)) * t ^ 2)) :=
        mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le
    _ = ((m : ℝ) / Real.exp 1) ^ ((m : ℝ) / 2) *
          Real.exp ((m : ℝ) * (Real.log (1 + r) - r + r ^ 2 / 2) - δ * p6 + δ ^ 2 / 4) *
          Real.exp (-((σ ^ 2 - (m : ℝ)) / (2 * σ ^ 2)) * t ^ 2) := by rw [← mul_assoc, hphase]
    _ ≤ ((m : ℝ) / Real.exp 1) ^ ((m : ℝ) / 2) *
          Real.exp (1 / 3 + S + S ^ 2 / 4) * Real.exp (-(1 / 4) * ξ ^ 2) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE_le) hbase_pos.le)
          (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
    _ = ((m : ℝ) / Real.exp 1) ^ ((m : ℝ) / 2) *
          (Real.exp (1 / 3 + S + S ^ 2 / 4) * Real.exp (-(1 / 4) * ξ ^ 2)) := by ring

private lemma tendsto_rpow_neg_one_third_nat :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num)).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

private lemma tendsto_hermiteEdgeIntegrand {s : ℕ → ℝ} {s₀ : ℝ}
    (hs : Tendsto s atTop (𝓝 s₀)) (ξ : ℝ) :
    Tendsto (fun n : ℕ ↦ hermiteEdgeIntegrand (n + 1) (s n) ξ) atTop
      (𝓝 (twAiContourInt₁ 1 s₀ ξ)) := by
  have hr0 := tendsto_rpow_neg_one_third_nat
  let z : ℕ → ℂ := fun n ↦
    ((1 : ℂ) - Complex.I * (ξ : ℂ)) * ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)
  have hz_norm : ∀ n : ℕ, ‖z n‖ = ‖(1 : ℂ) - Complex.I * (ξ : ℂ)‖ *
      ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) := fun n ↦ by
    dsimp only [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hz_tend : Tendsto (fun n : ℕ ↦ ‖z n‖) atTop (𝓝 0) := by
    simp_rw [hz_norm]; simpa using hr0.const_mul ‖(1 : ℂ) - Complex.I * (ξ : ℂ)‖
  have hcubic : Tendsto (fun n : ℕ ↦
      (((n + 1 : ℕ) : ℂ) * (Complex.log (1 + z n) - z n + z n ^ 2 / 2)))
      atTop (𝓝 (Complex.I * ((ξ : ℂ) + Complex.I) ^ 3 / 3)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have h4 : Tendsto (fun n : ℕ ↦ 2 * ‖(1 : ℂ) - Complex.I * (ξ : ℂ)‖ ^ 4 *
        ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa using hr0.const_mul (2 * ‖(1 : ℂ) - Complex.I * (ξ : ℂ)‖ ^ 4)
    filter_upwards [hz_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      h4.eventually (gt_mem_nhds hε)] with n hn_half hn_eps
    rw [dist_eq_norm]
    have htay := complex_log_one_add_taylor_three (z := z n) hn_half.le
    have hcube_eq : (((n + 1 : ℕ) : ℂ) * (z n ^ 3 / 3)) =
        Complex.I * ((ξ : ℂ) + Complex.I) ^ 3 / 3 := by
      dsimp only [z]
      have hm0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hr3 : (((n + 1 : ℕ) : ℝ) : ℂ) *
          ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) ^ 3 = 1 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.rpow_mul_natCast hm0.le,
          show -(1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one,
          mul_inv_cancel₀ hm0.ne', Complex.ofReal_one]
      have hI3 : ((1 : ℂ) - Complex.I * (ξ : ℂ)) ^ 3 = Complex.I * ((ξ : ℂ) + Complex.I) ^ 3 := by
        ring_nf; simp [Complex.I_sq]; ring
      calc (((n + 1 : ℕ) : ℂ) * ((((1 : ℂ) - Complex.I * (ξ : ℂ)) *
            ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)) ^ 3 / 3))
          = ((((n + 1 : ℕ) : ℝ) : ℂ) *
              ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) ^ 3) *
              (((1 : ℂ) - Complex.I * (ξ : ℂ)) ^ 3 / 3) := by push_cast; ring
        _ = ((1 : ℂ) - Complex.I * (ξ : ℂ)) ^ 3 / 3 := by rw [hr3, one_mul]
        _ = Complex.I * ((ξ : ℂ) + Complex.I) ^ 3 / 3 := by rw [hI3]
    have hdiff : ((n + 1 : ℕ) : ℂ) * (Complex.log (1 + z n) - z n + z n ^ 2 / 2) -
        Complex.I * ((ξ : ℂ) + Complex.I) ^ 3 / 3 =
        ((n + 1 : ℕ) : ℂ) * (Complex.log (1 + z n) - (z n - z n ^ 2 / 2 + z n ^ 3 / 3)) := by
      rw [← hcube_eq]; ring
    rw [hdiff, norm_mul, Complex.norm_natCast]
    have hr4 : ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) ^ 4 =
        ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) := by
      have hm0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      rw [← Real.rpow_mul_natCast hm0.le, ← Real.rpow_one_add' hm0.le (by norm_num)]
      congr 1; norm_num
    calc ((n + 1 : ℕ) : ℝ) * ‖Complex.log (1 + z n) - (z n - z n ^ 2 / 2 + z n ^ 3 / 3)‖
        ≤ ((n + 1 : ℕ) : ℝ) * (2 * ‖z n‖ ^ 4) :=
          mul_le_mul_of_nonneg_left htay (Nat.cast_nonneg _)
      _ = 2 * ‖(1 : ℂ) - Complex.I * (ξ : ℂ)‖ ^ 4 *
            (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) ^ 4) := by
          rw [hz_norm, mul_pow]; ring
      _ = 2 * ‖(1 : ℂ) - Complex.I * (ξ : ℂ)‖ ^ 4 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) := by
          rw [hr4]
      _ < ε := hn_eps
  have hsq : Tendsto (fun n : ℕ ↦ ((s n ^ 2 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) / 4 : ℝ) : ℂ))
      atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ ↦ s n ^ 2 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) / 4)
        atTop (𝓝 0) := by simpa using ((hs.pow 2).mul hr0).div_const 4
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp hr
  have hlin : Tendsto (fun n : ℕ ↦ Complex.I * (s n : ℂ) * ((ξ : ℂ) + Complex.I)) atTop
      (𝓝 (Complex.I * (s₀ : ℂ) * ((ξ : ℂ) + Complex.I))) :=
    (((Complex.continuous_ofReal.tendsto s₀).comp hs).const_mul Complex.I).mul_const _
  have hexp_tend : Tendsto (fun n : ℕ ↦
      Complex.exp (((n + 1 : ℕ) : ℂ) * (Complex.log (1 + z n) - z n + z n ^ 2 / 2) +
        ((s n ^ 2 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) / 4 : ℝ) : ℂ) +
        Complex.I * (s n : ℂ) * ((ξ : ℂ) + Complex.I))) atTop
      (𝓝 (twAiContourInt₁ 1 s₀ ξ)) := by
    have hsum := (hcubic.add hsq).add hlin
    rw [add_zero] at hsum
    have hcont := (Complex.continuous_exp.tendsto _).comp hsum
    have hlim : Complex.exp (Complex.I * ((ξ : ℂ) + Complex.I) ^ 3 / 3 +
        Complex.I * (s₀ : ℂ) * ((ξ : ℂ) + Complex.I)) = twAiContourInt₁ 1 s₀ ξ := by
      rw [tw_aiContourInt_def₁]; simp only [Complex.ofReal_one, one_mul]
    rw [hlim] at hcont; exact hcont
  refine hexp_tend.congr fun n ↦ ?_
  unfold hermiteEdgeIntegrand; dsimp only
  have hre_pos : 0 < (1 + z n).re := by
    dsimp only [z]
    have : (1 + ((1 : ℂ) - Complex.I * (ξ : ℂ)) *
        ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)).re =
        1 + ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) := by simp [Complex.mul_re]
    rw [this]; positivity
  have hne : 1 + z n ≠ 0 := fun h ↦ by
    rw [h, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
  have hpow : (1 + z n) ^ (n + 1) = Complex.exp (((n + 1 : ℕ) : ℂ) * Complex.log (1 + z n)) := by
    rw [Complex.exp_natCast_mul, Complex.exp_log hne]
  change Complex.exp (((n + 1 : ℕ) : ℂ) * (Complex.log (1 + z n) - z n + z n ^ 2 / 2) +
      ((s n ^ 2 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) / 4 : ℝ) : ℂ) +
      Complex.I * (s n : ℂ) * ((ξ : ℂ) + Complex.I)) =
    (1 + z n) ^ (n + 1) *
      Complex.exp (((s n ^ 2 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) / 4 : ℝ) : ℂ) -
        ((n + 1 : ℕ) : ℂ) * z n + ((n + 1 : ℕ) : ℂ) * z n ^ 2 / 2 +
        Complex.I * (s n : ℂ) * ((ξ : ℂ) + Complex.I))
  rw [hpow, ← Complex.exp_add]; congr 1; ring

private lemma exists_abs_le_of_tendsto {s : ℕ → ℝ} {s₀ : ℝ} (hs : Tendsto s atTop (𝓝 s₀)) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ n : ℕ, |s n| ≤ S := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs 1 zero_lt_one
  refine ⟨|s₀| + 1 + ∑ k ∈ Finset.range N, |s k|, by positivity, fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · have h1 := hN n hn; rw [Real.dist_eq] at h1
    have h2 : |s n| ≤ |s₀| + 1 := by
      calc |s n| = |(s n - s₀) + s₀| := by ring_nf
        _ ≤ |s n - s₀| + |s₀| := abs_add_le _ _
        _ ≤ |s₀| + 1 := by linarith
    linarith [Finset.sum_nonneg (s := Finset.range N) (f := fun k ↦ |s k|) fun _ _ ↦ abs_nonneg _]
  · push Not at hn
    have hle := Finset.single_le_sum (f := fun k ↦ |s k|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr hn)
    linarith [abs_nonneg s₀]

private lemma continuous_hermiteEdgeIntegrand (m : ℕ) (s : ℝ) :
    Continuous (hermiteEdgeIntegrand m s) := by
  unfold hermiteEdgeIntegrand; fun_prop

/-- **Unified Plancherel--Rotach edge convergence for `TauCeti.hermiteFunction`**:
for any sequence `s : ℕ → ℝ` converging to `s₀`,
`2^(-1/4) * (n + 1)^(1/12) * ψ_{n+1}(hermiteEdgePt (n + 1) (s n)) → Real.airyAi s₀`. -/
theorem tendsto_hermiteFunction_edge_seq {s : ℕ → ℝ} {s₀ : ℝ}
    (hs : Tendsto s atTop (𝓝 s₀)) :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(1 : ℝ) / 4) * ((n + 1 : ℝ) ^ ((1 : ℝ) / 12)) *
        TauCeti.hermiteFunction (n + 1) (hermiteEdgePt (n + 1) (s n)))
      atTop (𝓝 (Real.airyAi s₀)) := by
  obtain ⟨S, _, hS⟩ := exists_abs_le_of_tendsto hs
  have hint_tend : Tendsto (fun n : ℕ ↦ ∫ ξ : ℝ, hermiteEdgeIntegrand (n + 1) (s n) ξ) atTop
      (𝓝 (∫ ξ : ℝ, twAiContourInt₁ 1 s₀ ξ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ξ : ℝ ↦ Real.exp (1 / 3 + S + S ^ 2 / 4) * Real.exp (-(1 / 4) * ξ ^ 2))
      (fun n ↦ (continuous_hermiteEdgeIntegrand (n + 1) (s n)).aestronglyMeasurable)
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _)
      (fun n ↦ Eventually.of_forall fun ξ ↦
        norm_hermiteEdgeIntegrand_le (show 1 ≤ n + 1 by omega) (hS n) ξ)
      (Eventually.of_forall fun ξ ↦ tendsto_hermiteEdgeIntegrand hs ξ)
  have hprod := tendsto_hermiteEdgePrefactor.mul
    (Complex.continuous_re.continuousAt.tendsto.comp hint_tend)
  rw [← tw_ai_eq_contourInt₁ zero_lt_one s₀] at hprod
  refine hprod.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  have h := hermiteFunction_edge_eq_prefactor_mul (m := n + 1) (by omega) (s n)
  rw [Nat.cast_add, Nat.cast_one] at h; exact h.symm

/-- **Unified Plancherel--Rotach edge convergence for `deriv (TauCeti.hermiteFunction)`**:
for any sequence `s : ℕ → ℝ` converging to `s₀`,
`2^(-3/4) * (n + 1)^(-1/12) * ψ_{n+1}'(hermiteEdgePt (n + 1) (s n)) → deriv Real.airyAi s₀`. -/
theorem tendsto_deriv_hermiteFunction_edge_seq {s : ℕ → ℝ} {s₀ : ℝ}
    (hs : Tendsto s atTop (𝓝 s₀)) :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(3 : ℝ) / 4) * ((n + 1 : ℝ) ^ (-(1 : ℝ) / 12)) *
        deriv (TauCeti.hermiteFunction (n + 1)) (hermiteEdgePt (n + 1) (s n)))
      atTop (𝓝 (deriv Real.airyAi s₀)) := by
  obtain ⟨S, hS0, hS⟩ := exists_abs_le_of_tendsto hs
  let F : ℕ → ℝ → ℂ := fun n ξ ↦
    (Complex.I * ((ξ : ℂ) + Complex.I) +
      ((s n * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) / 2 : ℝ) : ℂ)) *
      hermiteEdgeIntegrand (n + 1) (s n) ξ
  let G : ℝ → ℂ := fun ξ ↦
    Complex.I * ((ξ : ℂ) + Complex.I) * twAiContourInt₁ 1 s₀ ξ
  have hdom_int : Integrable (fun ξ : ℝ ↦
      (|ξ| + (1 + S / 2)) * (Real.exp (1 / 3 + S + S ^ 2 / 4) * Real.exp (-(1 / 4) * ξ ^ 2))) := by
    have hq : (0 : ℝ) < 1 / 4 := by norm_num
    have h1 : Integrable (fun ξ : ℝ ↦ |ξ| * Real.exp (-(1 / 4) * ξ ^ 2)) :=
      ((integrable_rpow_mul_exp_neg_mul_sq hq (s := (1 : ℝ)) (by norm_num)).norm).congr
        (Eventually.of_forall fun ξ ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_mul, Real.rpow_one, abs_of_pos (Real.exp_pos _)])
    exact ((h1.add ((integrable_exp_neg_mul_sq hq).const_mul (1 + S / 2))).const_mul
      (Real.exp (1 / 3 + S + S ^ 2 / 4))).congr
        (Eventually.of_forall fun ξ ↦ by simp only [Pi.add_apply]; ring)
  have hint_tend : Tendsto (fun n : ℕ ↦ ∫ ξ : ℝ, F n ξ) atTop (𝓝 (∫ ξ : ℝ, G ξ)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n ↦ ((by fun_prop : Continuous fun ξ : ℝ ↦ Complex.I * ((ξ : ℂ) + Complex.I) +
        ((s n * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) / 2 : ℝ) : ℂ)).mul
        (continuous_hermiteEdgeIntegrand (n + 1) (s n))).aestronglyMeasurable)
      hdom_int
      (fun n ↦ Eventually.of_forall fun ξ ↦ ?_)
      (Eventually.of_forall fun ξ ↦ ?_)
    · dsimp only [F]; rw [norm_mul]
      have hfac1 : ‖Complex.I * ((ξ : ℂ) + Complex.I) +
          ((s n * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) / 2 : ℝ) : ℂ)‖ ≤ |ξ| + (1 + S / 2) := by
        have h1 : ‖Complex.I * ((ξ : ℂ) + Complex.I)‖ ≤ |ξ| + 1 := by
          rw [norm_mul, Complex.norm_I, one_mul]
          exact (norm_add_le (ξ : ℂ) Complex.I).trans_eq (by simp [Complex.norm_real])
        have hm1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos n)
        have hr1 : ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg (by positivity)]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow hm1 (by norm_num))
        have h2 : ‖((s n * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) / 2 : ℝ) : ℂ)‖ ≤ S / 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))),
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have : |s n| * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) ≤ S * 1 :=
            mul_le_mul (hS n) hr1 (by positivity) hS0
          linarith
        exact (norm_add_le _ _).trans (by linarith)
      exact mul_le_mul hfac1 (norm_hermiteEdgeIntegrand_le (show 1 ≤ n + 1 by omega) (hS n) ξ)
        (norm_nonneg _) (by positivity)
    · dsimp only [F, G]
      have hlin : Tendsto (fun n : ℕ ↦ Complex.I * ((ξ : ℂ) + Complex.I) +
          ((s n * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) / 2 : ℝ) : ℂ)) atTop
          (𝓝 (Complex.I * ((ξ : ℂ) + Complex.I))) := by
        have hz : Tendsto (fun n : ℕ ↦ ((s n * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) / 2 : ℝ) : ℂ))
            atTop (𝓝 0) := by
          have hr : Tendsto (fun n : ℕ ↦ s n * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) / 2)
              atTop (𝓝 0) := by simpa using (hs.mul tendsto_rpow_neg_one_third_nat).div_const 2
          simpa only [Function.comp_def, Complex.ofReal_zero] using
            (Complex.continuous_ofReal.tendsto 0).comp hr
        simpa using tendsto_const_nhds.add hz
      exact hlin.mul (tendsto_hermiteEdgeIntegrand hs ξ)
  have hprod := tendsto_hermiteEdgePrefactor.mul
    (Complex.continuous_re.continuousAt.tendsto.comp hint_tend)
  have hairy : (2 * Real.pi)⁻¹ * (∫ ξ : ℝ, G ξ).re = deriv Real.airyAi s₀ := by
    rw [tw_dai_eq_contourInt₁ zero_lt_one s₀]
    congr 2; exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by simp [G])
  rw [hairy] at hprod
  refine hprod.congr fun n ↦ ?_
  dsimp only [Function.comp_def, F]
  have h := deriv_hermiteFunction_edge_eq_prefactor_mul (m := n + 1) (by omega) (s n)
  simpa only [Nat.cast_add, Nat.cast_one] using h.symm

/-- **Plancherel--Rotach edge convergence for `TauCeti.hermiteFunction`**:
`2^(-1/4) * (n + 1)^(1/12) * ψ_{n+1}(hermiteEdgePt (n + 1) s) → Real.airyAi s`. -/
theorem tendsto_hermiteFunction_edge (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(1 : ℝ) / 4) * ((n + 1 : ℝ) ^ ((1 : ℝ) / 12)) *
        TauCeti.hermiteFunction (n + 1) (hermiteEdgePt (n + 1) s))
      atTop (𝓝 (Real.airyAi s)) :=
  tendsto_hermiteFunction_edge_seq tendsto_const_nhds

/-- **Plancherel--Rotach edge convergence for `deriv (TauCeti.hermiteFunction)`**:
`2^(-3/4) * (n + 1)^(-1/12) * ψ_{n+1}'(hermiteEdgePt (n + 1) s) → deriv Real.airyAi s`. -/
theorem tendsto_deriv_hermiteFunction_edge (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(3 : ℝ) / 4) * ((n + 1 : ℝ) ^ (-(1 : ℝ) / 12)) *
        deriv (TauCeti.hermiteFunction (n + 1)) (hermiteEdgePt (n + 1) s))
      atTop (𝓝 (deriv Real.airyAi s)) :=
  tendsto_deriv_hermiteFunction_edge_seq tendsto_const_nhds

private lemma tendsto_edge_pred_shift_seq (s : ℝ) :
    Tendsto (fun n : ℕ ↦
      Real.sqrt 2 * ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) *
          (Real.sqrt (2 * ((n + 2 : ℕ) : ℝ)) - Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))) +
        (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) ^ ((1 : ℝ) / 6) * s)
      atTop (𝓝 s) := by
  have h1 : Tendsto (fun n : ℕ ↦
      Real.sqrt 2 * ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) *
        (Real.sqrt (2 * ((n + 2 : ℕ) : ℝ)) - Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) tendsto_rpow_neg_one_third_nat
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.sqrt_le_sqrt (by push_cast; linarith)))
    · have hm0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hsq_diff : (Real.sqrt (2 * ((n + 2 : ℕ) : ℝ)) - Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))) *
          (Real.sqrt (2 * ((n + 2 : ℕ) : ℝ)) + Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))) = 2 := by
        have h1sq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * ((n + 2 : ℕ) : ℝ))
        have h2sq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ))
        push_cast at h1sq h2sq ⊢; nlinarith
      have hsum_ge : 2 * Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) ≤
          Real.sqrt (2 * ((n + 2 : ℕ) : ℝ)) + Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) := by
        linarith [Real.sqrt_le_sqrt (show 2 * ((n + 1 : ℕ) : ℝ) ≤ 2 * ((n + 2 : ℕ) : ℝ) by
          push_cast; linarith)]
      have hdiff_le : Real.sqrt (2 * ((n + 2 : ℕ) : ℝ)) - Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) ≤
          1 / Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        nlinarith [sub_nonneg.mpr (Real.sqrt_le_sqrt
          (show 2 * ((n + 1 : ℕ) : ℝ) ≤ 2 * ((n + 2 : ℕ) : ℝ) by push_cast; linarith))]
      calc Real.sqrt 2 * ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) *
            (Real.sqrt (2 * ((n + 2 : ℕ) : ℝ)) - Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)))
          ≤ Real.sqrt 2 * ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) *
              (1 / Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))) := by gcongr
        _ = ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) * (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ := by
            rw [Real.sqrt_mul (by norm_num)]
            field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr hm0).ne']
        _ = ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hm0.le]
        _ = ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) := by
            rw [← Real.rpow_add hm0]; congr 1; norm_num
  have hrat : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ))) atTop (𝓝 1) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
    rw [sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]; push_cast; ring
  have h2 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) ^ ((1 : ℝ) / 6) * s)
      atTop (𝓝 s) := by
    have hrp := (Real.continuousAt_rpow_const 1 ((1 : ℝ) / 6)
      (Or.inl one_ne_zero)).tendsto.comp hrat
    simpa only [Function.comp_def, Real.one_rpow, one_mul] using hrp.mul_const s
  simpa using h1.add h2

private lemma tendsto_succ_div_rpow (p : ℝ) :
    Tendsto (fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ p) atTop (𝓝 1) := by
  have hrat : Tendsto (fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
    have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    rw [add_zero] at hadd
    refine hadd.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]; push_cast; ring
  simpa only [Function.comp_def, Real.one_rpow] using
    (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp hrat

/-- **Plancherel--Rotach edge convergence for the shifted-index function `ψ_n`** at
`hermiteEdgePt (n + 1) s`:
`2^(-1/4) * (n + 1)^(1/12) * ψ_n(hermiteEdgePt (n + 1) s) → Real.airyAi s`. -/
theorem tendsto_hermiteFunction_pred_edge (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(1 : ℝ) / 4) * ((n + 1 : ℝ) ^ ((1 : ℝ) / 12)) *
        TauCeti.hermiteFunction n (hermiteEdgePt (n + 1) s))
      atTop (𝓝 (Real.airyAi s)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hmul := (tendsto_succ_div_rpow ((1 : ℝ) / 12)).mul
    (tendsto_hermiteFunction_edge_seq (tendsto_edge_pred_shift_seq s))
  rw [one_mul] at hmul
  refine hmul.congr fun n ↦ ?_
  have hsh := hermiteEdgePt_succ_eq (show 1 ≤ n + 1 by omega) s
  rw [show n + 1 + 1 = n + 2 from rfl] at hsh ⊢
  rw [hsh, Real.div_rpow (by positivity) (by positivity)]
  have hne : ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 12) ≠ 0 := by positivity
  push_cast at hne ⊢
  rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]; field_simp [hne]

/-- **Plancherel--Rotach edge convergence for the shifted-index derivative `ψ_n'`** at
`hermiteEdgePt (n + 1) s`:
`2^(-3/4) * (n + 1)^(-1/12) * ψ_n'(hermiteEdgePt (n + 1) s) → deriv Real.airyAi s`. -/
theorem tendsto_deriv_hermiteFunction_pred_edge (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(3 : ℝ) / 4) * ((n + 1 : ℝ) ^ (-(1 : ℝ) / 12)) *
        deriv (TauCeti.hermiteFunction n) (hermiteEdgePt (n + 1) s))
      atTop (𝓝 (deriv Real.airyAi s)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hmul := (tendsto_succ_div_rpow (-(1 : ℝ) / 12)).mul
    (tendsto_deriv_hermiteFunction_edge_seq (tendsto_edge_pred_shift_seq s))
  rw [one_mul] at hmul
  refine hmul.congr fun n ↦ ?_
  have hsh := hermiteEdgePt_succ_eq (show 1 ≤ n + 1 by omega) s
  rw [show n + 1 + 1 = n + 2 from rfl] at hsh ⊢
  rw [hsh, Real.div_rpow (by positivity) (by positivity)]
  have hne : ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 12) ≠ 0 := by positivity
  push_cast at hne ⊢
  rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]; field_simp [hne]

/-! ### Total integrals of Hermite functions -/

/-- Odd Hermite functions have total integral `0`. -/
theorem integral_hermiteFunction_odd (m : ℕ) :
    ∫ x : ℝ, TauCeti.hermiteFunction (2 * m + 1) x = 0 := by
  have hneg : ∫ x : ℝ, TauCeti.hermiteFunction (2 * m + 1) (-x) =
      ∫ x : ℝ, TauCeti.hermiteFunction (2 * m + 1) x := integral_neg_eq_self _ _
  have hodd : ∀ x : ℝ, TauCeti.hermiteFunction (2 * m + 1) (-x) =
      -TauCeti.hermiteFunction (2 * m + 1) x := fun x ↦ by
    rw [TauCeti.hermiteFunction_neg]; simp [pow_add]
  simp_rw [hodd, integral_neg] at hneg; linarith

private lemma aeval_zero_hermite_even (m : ℕ) :
    (aeval (0 : ℝ) (Polynomial.hermite (2 * m)) : ℝ) =
      (-1 : ℝ) ^ m * ((2 * m).factorial : ℝ) / ((2 : ℝ) ^ m * (m.factorial : ℝ)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hrec : (aeval (0 : ℝ) (Polynomial.hermite (2 * (k + 1))) : ℝ) =
        -(2 * (k : ℝ) + 1) * aeval (0 : ℝ) (Polynomial.hermite (2 * k)) := by
      have h1 := congrArg (aeval (0 : ℝ)) (Polynomial.hermite_succ (2 * k + 1))
      have h2 := congrArg (aeval (0 : ℝ)) (Polynomial.derivative_hermite (2 * k + 1))
      simp only [map_sub, map_mul, map_natCast, Polynomial.aeval_X, zero_mul, zero_sub,
        Nat.add_sub_cancel] at h1 h2
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, h1, h2]; push_cast; ring
    rw [hrec, ih]
    have hfac1 : ((2 * (k + 1)).factorial : ℝ) =
        (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac2 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac1, hfac2, pow_succ, pow_succ]
    have hne1 : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hne2 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hne3 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne1, hne2, hne3]

/-- **Exact total integral of an even Hermite function**:
`∫ ψ_{2m}(x) dx = √2 · π^(1/4) · √((2m)!) / (2^m · m!)`. -/
theorem integral_hermiteFunction_even (m : ℕ) :
    ∫ x : ℝ, TauCeti.hermiteFunction (2 * m) x =
      Real.sqrt 2 * Real.pi ^ ((1 : ℝ) / 4) * Real.sqrt ((2 * m).factorial : ℝ) /
        ((2 : ℝ) ^ m * (m.factorial : ℝ)) := by
  have hf := congrFun (TauCeti.fourier_twoPiHermiteFunction (2 * m)) 0
  rw [Real.fourier_eq'] at hf
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul] at hf
  have hlhs : ∫ v : ℝ, (TauCeti.twoPiHermiteFunction (2 * m) v : ℂ) =
      ((∫ v : ℝ, TauCeti.twoPiHermiteFunction (2 * m) v : ℝ) : ℂ) := integral_ofReal
  rw [hlhs] at hf
  have hre := congrArg Complex.re hf
  have hIpow : (-Complex.I) ^ (2 * m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
    rw [pow_mul, neg_sq, Complex.I_sq]; push_cast; rfl
  rw [Complex.ofReal_re, hIpow, Complex.re_ofReal_mul, Complex.ofReal_re] at hre
  have hcov : ∫ x : ℝ, TauCeti.twoPiHermiteFunction (2 * m) x =
      Real.sqrt (Real.sqrt (2 * Real.pi)) / Real.sqrt (2 * Real.pi) *
        ∫ y : ℝ, TauCeti.hermiteFunction (2 * m) y := by
    simp_rw [TauCeti.twoPiHermiteFunction_def]
    rw [integral_const_mul,
      Measure.integral_comp_mul_left (g := TauCeti.hermiteFunction (2 * m))
        (Real.sqrt (2 * Real.pi)),
      smul_eq_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))]
    ring
  rw [hcov, TauCeti.twoPiHermiteFunction_def, mul_zero] at hre
  have hss_ne : Real.sqrt (Real.sqrt (2 * Real.pi)) ≠ 0 :=
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
  have hs_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hint_eq : ∫ y : ℝ, TauCeti.hermiteFunction (2 * m) y =
      (-1 : ℝ) ^ m * Real.sqrt (2 * Real.pi) * TauCeti.hermiteFunction (2 * m) 0 := by
    have h1 : Real.sqrt (Real.sqrt (2 * Real.pi)) / Real.sqrt (2 * Real.pi) *
        ∫ y : ℝ, TauCeti.hermiteFunction (2 * m) y =
        Real.sqrt (Real.sqrt (2 * Real.pi)) *
          ((-1 : ℝ) ^ m * TauCeti.hermiteFunction (2 * m) 0) := by linarith
    have h2 := congrArg (Real.sqrt (2 * Real.pi) / Real.sqrt (Real.sqrt (2 * Real.pi)) * ·) h1
    field_simp [hss_ne, hs_ne] at h2; linarith
  rw [hint_eq, TauCeti.hermiteFunction_def, zero_mul, show -(0 ^ 2 / 2 : ℝ) = 0 by ring,
    Real.exp_zero, mul_one, aeval_zero_hermite_even m]
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
  have hpi : Real.sqrt (2 * Real.pi) / Real.sqrt (Real.sqrt Real.pi) =
      Real.sqrt 2 * Real.pi ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_mul (by norm_num), mul_div_assoc, Real.sqrt_eq_rpow Real.pi,
      Real.sqrt_eq_rpow (Real.pi ^ _), ← Real.rpow_mul Real.pi_pos.le,
      ← Real.rpow_sub Real.pi_pos]; norm_num
  have hfac_eq : ((2 * m).factorial : ℝ) / Real.sqrt ((2 * m).factorial : ℝ) =
      Real.sqrt ((2 * m).factorial : ℝ) := by
    rw [div_eq_iff (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne',
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  have hne1 : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hne2 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hne3 : Real.sqrt ((2 * m).factorial : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
  have hne4 : Real.sqrt (Real.sqrt Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne'
  calc (-1 : ℝ) ^ m * Real.sqrt (2 * Real.pi) *
        ((-1 : ℝ) ^ m * ((2 * m).factorial : ℝ) / ((2 : ℝ) ^ m * (m.factorial : ℝ)) /
          (Real.sqrt ((2 * m).factorial : ℝ) * Real.sqrt (Real.sqrt Real.pi)))
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (Real.sqrt (2 * Real.pi) / Real.sqrt (Real.sqrt Real.pi)) *
          (((2 * m).factorial : ℝ) / Real.sqrt ((2 * m).factorial : ℝ)) /
          ((2 : ℝ) ^ m * (m.factorial : ℝ)) := by field_simp [hne1, hne2, hne3, hne4]
    _ = Real.sqrt 2 * Real.pi ^ ((1 : ℝ) / 4) * Real.sqrt ((2 * m).factorial : ℝ) /
          ((2 : ℝ) ^ m * (m.factorial : ℝ)) := by rw [hsign, one_mul, hpi, hfac_eq]

private lemma half_integral_hermiteFunction_even_eq_stirling {m : ℕ} (hm : 1 ≤ m) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 4) * ((2 * (m : ℝ)) ^ ((1 : ℝ) / 4)) *
        ∫ x : ℝ, TauCeti.hermiteFunction (2 * m) x =
      Real.pi ^ ((1 : ℝ) / 4) * Real.sqrt (Stirling.stirlingSeq (2 * m)) /
        Stirling.stirlingSeq m := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hst_m : 0 < Stirling.stirlingSeq m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact Stirling.stirlingSeq'_pos k
  have hst_2m : 0 < Stirling.stirlingSeq (2 * m) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * m ≠ 0)
    rw [hk]; exact Stirling.stirlingSeq'_pos k
  have hfac_m : (m.factorial : ℝ) =
      Stirling.stirlingSeq m * (Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) := by
    rw [Stirling.stirlingSeq, div_mul_cancel₀ _ (by positivity)]
  have hfac_2m : ((2 * m).factorial : ℝ) =
      Stirling.stirlingSeq (2 * m) *
        (Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) * (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m)) := by
    rw [Stirling.stirlingSeq, div_mul_cancel₀ _ (by positivity)]
  have hsqrt_2m : Real.sqrt ((2 * m).factorial : ℝ) =
      Real.sqrt (Stirling.stirlingSeq (2 * m)) * Real.sqrt 2 * (m : ℝ) ^ ((1 : ℝ) / 4) *
        ((2 : ℝ) ^ m * ((m : ℝ) / Real.exp 1) ^ m) := by
    rw [hfac_2m, Real.sqrt_mul hst_2m.le, Real.sqrt_mul (Real.sqrt_nonneg _)]
    have h4 : Real.sqrt (Real.sqrt (2 * ((2 * m : ℕ) : ℝ))) =
        Real.sqrt 2 * (m : ℝ) ^ ((1 : ℝ) / 4) := by
      have hcast : 2 * ((2 * m : ℕ) : ℝ) = 4 * (m : ℝ) := by push_cast; ring
      rw [hcast, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (m : ℝ), Real.sqrt_eq_rpow ((m : ℝ) ^ _),
        ← Real.rpow_mul hm0.le]; norm_num
    have hp : Real.sqrt ((((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m)) =
        (2 : ℝ) ^ m * ((m : ℝ) / Real.exp 1) ^ m := by
      have hcast : ((2 * m : ℕ) : ℝ) / Real.exp 1 = 2 * ((m : ℝ) / Real.exp 1) := by
        push_cast; ring
      rw [hcast, mul_comm 2 m, pow_mul, Real.sqrt_sq (by positivity), mul_pow]
    rw [h4, hp]; ring
  rw [integral_hermiteFunction_even m, hsqrt_2m, hfac_m]
  have h2m14 : (2 * (m : ℝ)) ^ ((1 : ℝ) / 4) = (2 : ℝ) ^ ((1 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.mul_rpow (by norm_num) hm0.le
  have h2_prod : (2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt 2 := by
    rw [← Real.rpow_add two_pos, Real.sqrt_eq_rpow]; congr 1; norm_num
  have hm_prod : (m : ℝ) ^ ((1 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt (m : ℝ) := by
    rw [← Real.rpow_add hm0, Real.sqrt_eq_rpow]; congr 1; norm_num
  have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2m : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt (m : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  rw [h2m14, hs2m]
  have hne1 : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hne2 : ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
  have hne3 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hne4 : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm0).ne'
  field_simp [hst_m.ne', hne1, hne2, hne3, hne4]
  rw [sq, sq, h2_prod, hm_prod, mul_right_comm (Real.sqrt 2), h2sq]

/-- **Stirling asymptotic for the half-integral of even Hermite functions**:
`(1 / 2) * 2^(1/4) * (2m)^(1/4) * ∫ ψ_{2m}(x) dx → 1` as `m → ∞`. -/
theorem tendsto_half_integral_hermiteFunction_even :
    Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 4) * ((2 * (m : ℝ)) ^ ((1 : ℝ) / 4)) *
        ∫ x : ℝ, TauCeti.hermiteFunction (2 * m) x)
      atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 : Tendsto (fun m : ℕ ↦ Stirling.stirlingSeq (m + 1)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun m : ℕ ↦ Stirling.stirlingSeq (2 * (m + 1))) atTop
      (𝓝 (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have hnum : Tendsto (fun m : ℕ ↦
      Real.pi ^ ((1 : ℝ) / 4) * Real.sqrt (Stirling.stirlingSeq (2 * (m + 1))))
      atTop (𝓝 (Real.sqrt Real.pi)) := by
    have hlim : Real.pi ^ ((1 : ℝ) / 4) * Real.sqrt (Real.sqrt Real.pi) = Real.sqrt Real.pi := by
      rw [Real.sqrt_eq_rpow Real.pi, Real.sqrt_eq_rpow (Real.pi ^ _),
        ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_add Real.pi_pos]; norm_num
    simpa only [hlim] using (h2.sqrt).const_mul (Real.pi ^ ((1 : ℝ) / 4))
  have hq : Tendsto (fun m : ℕ ↦
      Real.pi ^ ((1 : ℝ) / 4) * Real.sqrt (Stirling.stirlingSeq (2 * (m + 1))) /
        Stirling.stirlingSeq (m + 1)) atTop (𝓝 1) := by
    have h := hnum.div h1 (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [div_self (Real.sqrt_pos.mpr Real.pi_pos).ne'] at h
    exact h.congr (fun _ ↦ rfl)
  refine hq.congr fun m ↦ ?_
  simpa only [Nat.cast_add, Nat.cast_one] using
    (half_integral_hermiteFunction_even_eq_stirling (m := m + 1) (by omega)).symm

/-! ### Antisymmetric antiderivative operator `skewEps` and `hermiteEps` -/

/-- Antisymmetric step-sign kernel `(1 / 2) * sgn(x)` (`1/2` for `x > 0`, `-1/2` for `x < 0`,
`0` at `0`). -/
def skewSign (x : ℝ) : ℝ :=
  if 0 < x then (1 / 2 : ℝ) else if x < 0 then -(1 / 2 : ℝ) else 0

/-- Definitional expansion of `ProbabilityTheory.skewSign`. -/
theorem skewSign_def (x : ℝ) :
    skewSign x = if 0 < x then (1 / 2 : ℝ) else if x < 0 then -(1 / 2 : ℝ) else 0 := (rfl)

@[simp]
theorem skewSign_zero : skewSign 0 = 0 := by
  simp [skewSign_def]

/-- Oddness of `skewSign`: `skewSign (-x) = -skewSign x`. -/
theorem skewSign_neg (x : ℝ) : skewSign (-x) = -skewSign x := by
  rw [skewSign_def, skewSign_def]
  split_ifs <;> linarith

/-- Antisymmetric antiderivative operator `(ε f)(x) = (1 / 2) * (∫_{-∞}^x f - ∫_x^∞ f)`. -/
def skewEps (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((∫ y in Iic x, f y) - ∫ y in Ioi x, f y)

/-- Definitional expansion of `ProbabilityTheory.skewEps`. -/
theorem skewEps_def (f : ℝ → ℝ) (x : ℝ) :
    skewEps f x = (1 / 2 : ℝ) * ((∫ y in Iic x, f y) - ∫ y in Ioi x, f y) := (rfl)

/-- Right-tail formula `(ε f)(x) = (1 / 2) ∫ f - ∫_x^∞ f` for integrable `f`. -/
theorem skewEps_eq_half_sub_Ioi {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    skewEps f x = (1 / 2 : ℝ) * (∫ y : ℝ, f y) - ∫ y in Ioi x, f y := by
  have hsplit : (∫ y in Iic x, f y) + ∫ y in Ioi x, f y = ∫ y : ℝ, f y := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn
      hf.integrableOn, Iic_union_Ioi, setIntegral_univ]
  rw [skewEps_def]; linarith

/-- Left-tail formula `(ε f)(x) = ∫_{-∞}^x f - (1 / 2) ∫ f` for integrable `f`. -/
theorem skewEps_eq_Iic_sub_half {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    skewEps f x = (∫ y in Iic x, f y) - (1 / 2 : ℝ) * (∫ y : ℝ, f y) := by
  have hsplit : (∫ y in Iic x, f y) + ∫ y in Ioi x, f y = ∫ y : ℝ, f y := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn
      hf.integrableOn, Iic_union_Ioi, setIntegral_univ]
  rw [skewEps_def]; linarith

/-- Kernel-integral representation `(ε f)(x) = ∫ skewSign (x - y) * f y dy`. -/
theorem skewEps_eq_integral_skewSign {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    skewEps f x = ∫ y : ℝ, skewSign (x - y) * f y := by
  have hbd : ∀ y : ℝ, |skewSign (x - y)| ≤ 1 / 2 := fun y ↦ by
    rw [skewSign_def]; split_ifs <;> norm_num
  have hmeas : Measurable (fun y : ℝ ↦ skewSign (x - y)) := by
    have hfun : (fun y : ℝ ↦ skewSign (x - y)) =
        (Iio x).indicator (fun _ ↦ (1 / 2 : ℝ)) + (Ioi x).indicator (fun _ ↦ -(1 / 2 : ℝ)) := by
      funext y
      simp only [Pi.add_apply, skewSign_def, indicator, mem_Iio, mem_Ioi]
      split_ifs <;> linarith
    rw [hfun]
    exact (measurable_const.indicator measurableSet_Iio).add
      (measurable_const.indicator measurableSet_Ioi)
  have hint : Integrable (fun y : ℝ ↦ skewSign (x - y) * f y) :=
    (hf.norm.const_mul (1 / 2)).mono' (hmeas.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hbd y) (abs_nonneg _))
  have hsplit : ∫ y : ℝ, skewSign (x - y) * f y =
      (∫ y in Iic x, skewSign (x - y) * f y) + ∫ y in Ioi x, skewSign (x - y) * f y := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn
      hint.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hL : ∫ y in Iic x, skewSign (x - y) * f y = (1 / 2 : ℝ) * ∫ y in Iic x, f y := by
    rw [← integral_const_mul, ← setIntegral_congr_set Iio_ae_eq_Iic,
      ← setIntegral_congr_set Iio_ae_eq_Iic]
    refine setIntegral_congr_fun measurableSet_Iio fun y hy ↦ ?_
    rw [skewSign_def]; split_ifs with h1 <;> [rfl; exfalso; exfalso] <;> linarith [mem_Iio.mp hy]
  have hR : ∫ y in Ioi x, skewSign (x - y) * f y = -(1 / 2 : ℝ) * ∫ y in Ioi x, f y := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [skewSign_def]; split_ifs with h1 h2 <;> [exfalso; rfl; exfalso] <;> linarith [mem_Ioi.mp hy]
  rw [skewEps_def, hsplit, hL, hR]; ring

/-- Fundamental theorem of calculus for `skewEps`: if `f` is continuous and integrable,
then `HasDerivAt (skewEps f) (f x) x`. -/
theorem hasDerivAt_skewEps {f : ℝ → ℝ} (hc : Continuous f) (hi : Integrable f) (x : ℝ) :
    HasDerivAt (skewEps f) (f x) x := by
  have hfun : skewEps f = fun t ↦
      ((∫ y in Iic (0 : ℝ), f y) - (1 / 2 : ℝ) * ∫ y : ℝ, f y) + ∫ y in (0 : ℝ)..t, f y := by
    funext t; rw [skewEps_eq_Iic_sub_half hi t]
    have hint_diff : (∫ y in Iic t, f y) - ∫ y in Iic (0 : ℝ), f y = ∫ y in (0 : ℝ)..t, f y := by
      rcases le_total 0 t with ht | ht
      · rw [intervalIntegral.integral_of_le ht]
        have hadd := setIntegral_union
          (Set.disjoint_left.mpr fun y hy1 hy2 ↦ not_lt.mpr hy1 hy2.1 : Disjoint (Iic 0) (Ioc 0 t))
          measurableSet_Ioc hi.integrableOn hi.integrableOn
        rw [Iic_union_Ioc_eq_Iic ht] at hadd; linarith
      · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]
        have hadd := setIntegral_union
          (Set.disjoint_left.mpr fun y hy1 hy2 ↦ not_lt.mpr hy1 hy2.1 : Disjoint (Iic t) (Ioc t 0))
          measurableSet_Ioc hi.integrableOn hi.integrableOn
        rw [Iic_union_Ioc_eq_Iic ht] at hadd; linarith
    linarith
  rw [hfun]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _

/-- Right-infinity limit of `skewEps f`: `(ε f)(x) → (1 / 2) ∫ f` as `x → +∞`. -/
theorem tendsto_skewEps_atTop {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (skewEps f) atTop (𝓝 ((1 / 2 : ℝ) * ∫ y : ℝ, f y)) := by
  have htail : Tendsto (fun x : ℝ ↦ ∫ y in Ioi x, f y) atTop (𝓝 0) := by
    have hfun : (fun x : ℝ ↦ ∫ y in Ioi x, f y) =
        fun x : ℝ ↦ ∫ y : ℝ, (Ioi x).indicator f y :=
      funext fun x ↦ (integral_indicator measurableSet_Ioi).symm
    rw [hfun, show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖)
      (Eventually.of_forall fun x ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioi)
      (Eventually.of_forall fun x ↦ Eventually.of_forall fun y ↦ by
        by_cases hy : y ∈ Ioi x <;> simp [hy])
      hf.norm
      (Eventually.of_forall fun y ↦
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop y] with x hx
          exact (indicator_of_notMem (show y ∉ Ioi x from not_lt.mpr hx) f).symm))
  have hsub := (tendsto_const_nhds (x := (1 / 2 : ℝ) * ∫ y : ℝ, f y)).sub htail
  rw [sub_zero] at hsub
  exact hsub.congr fun x ↦ (skewEps_eq_half_sub_Ioi hf x).symm

/-- Left-infinity limit of `skewEps f`: `(ε f)(x) → -(1 / 2) ∫ f` as `x → -∞`. -/
theorem tendsto_skewEps_atBot {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (skewEps f) atBot (𝓝 (-(1 / 2 : ℝ) * ∫ y : ℝ, f y)) := by
  have htail : Tendsto (fun x : ℝ ↦ ∫ y in Iic x, f y) atBot (𝓝 0) := by
    have hfun : (fun x : ℝ ↦ ∫ y in Iic x, f y) =
        fun x : ℝ ↦ ∫ y : ℝ, (Iic x).indicator f y :=
      funext fun x ↦ (integral_indicator measurableSet_Iic).symm
    rw [hfun, show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖)
      (Eventually.of_forall fun x ↦ hf.aestronglyMeasurable.indicator measurableSet_Iic)
      (Eventually.of_forall fun x ↦ Eventually.of_forall fun y ↦ by
        by_cases hy : y ∈ Iic x <;> simp [hy])
      hf.norm
      (Eventually.of_forall fun y ↦
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_lt_atBot y] with x hx
          exact (indicator_of_notMem (show y ∉ Iic x from not_le.mpr hx) f).symm))
  have hsub := htail.sub (tendsto_const_nhds (x := (1 / 2 : ℝ) * ∫ y : ℝ, f y))
  rw [zero_sub, show -((1 / 2 : ℝ) * ∫ y : ℝ, f y) = -(1 / 2 : ℝ) * ∫ y : ℝ, f y by ring] at hsub
  exact hsub.congr fun x ↦ (skewEps_eq_Iic_sub_half hf x).symm

/-- Antisymmetric antiderivative `(ε ψ_n)(x)` of the `n`-th Hermite function. -/
def hermiteEps (n : ℕ) (x : ℝ) : ℝ :=
  skewEps (TauCeti.hermiteFunction n) x

/-- Definitional expansion of `ProbabilityTheory.hermiteEps`. -/
theorem hermiteEps_def (n : ℕ) (x : ℝ) :
    hermiteEps n x = skewEps (TauCeti.hermiteFunction n) x := (rfl)

/-- `hermiteEps n` has derivative `TauCeti.hermiteFunction n`. -/
theorem hasDerivAt_hermiteEps (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteEps n) (TauCeti.hermiteFunction n x) x :=
  hasDerivAt_skewEps (TauCeti.continuous_hermiteFunction n) (TauCeti.integrable_hermiteFunction n) x

/-- Derivative of `hermiteEps n`. -/
@[simp]
theorem deriv_hermiteEps (n : ℕ) (x : ℝ) :
    deriv (hermiteEps n) x = TauCeti.hermiteFunction n x :=
  (hasDerivAt_hermiteEps n x).deriv

/-- Parity of `hermiteEps n`: `(ε ψ_n)(-x) = (-1)^(n+1) (ε ψ_n)(x)`. -/
theorem hermiteEps_neg (n : ℕ) (x : ℝ) :
    hermiteEps n (-x) = (-1 : ℝ) ^ (n + 1) * hermiteEps n x := by
  rw [hermiteEps_def, hermiteEps_def,
    skewEps_eq_integral_skewSign (TauCeti.integrable_hermiteFunction n) (-x),
    skewEps_eq_integral_skewSign (TauCeti.integrable_hermiteFunction n) x,
    ← integral_neg_eq_self (fun y : ℝ ↦ skewSign (-x - y) * TauCeti.hermiteFunction n y) volume,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [show -x - -y = -(x - y) by ring, skewSign_neg, TauCeti.hermiteFunction_neg, pow_succ]; ring

/-- Decay of `TauCeti.hermiteFunction n` at `+∞`. -/
theorem tendsto_hermiteFunction_atTop_edge (n : ℕ) :
    Tendsto (TauCeti.hermiteFunction n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ ↦ TauCeti.hermiteFunction n (hermiteEdgePt (n + 1) s))
      atTop (𝓝 0) := by
    obtain ⟨C, _, hbd⟩ := abs_hermiteFunction_pred_edge_le 0
    have hpow_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 12) := by positivity
    refine squeeze_zero_norm' (a := fun s : ℝ ↦
        C / ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 12) * Real.exp (-(1 / 2) * s)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      have h := hbd n s hs
      rw [abs_mul, abs_of_pos hpow_pos] at h
      rw [Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀' hpow_pos]; exact h
    · have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-(1 / 2) * s)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
      simpa using hexp.const_mul (C / ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 12))
  have hinv : Tendsto (fun x : ℝ ↦
      Real.sqrt 2 * ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) *
        (x - Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)))) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity)
  refine (h1.comp hinv).congr fun x ↦ ?_
  dsimp only [Function.comp_def]; congr 1; rw [hermiteEdgePt_def]
  have hne : Real.sqrt 2 * ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) ≠ 0 := by positivity
  field_simp [hne]; ring

/-- Decay of `TauCeti.hermiteFunction n` at `-∞`. -/
theorem tendsto_hermiteFunction_atBot_edge (n : ℕ) :
    Tendsto (TauCeti.hermiteFunction n) atBot (𝓝 0) := by
  have h := ((tendsto_hermiteFunction_atTop_edge n).comp tendsto_neg_atBot_atTop).const_mul
    ((-1 : ℝ) ^ n)
  rw [mul_zero] at h
  refine h.congr fun x ↦ ?_
  dsimp only [Function.comp_def]
  rw [TauCeti.hermiteFunction_neg, ← mul_assoc, ← mul_pow]; norm_num

/-- Integrability of `deriv (TauCeti.hermiteFunction n)`. -/
theorem integrable_deriv_hermiteFunction (n : ℕ) :
    Integrable (deriv (TauCeti.hermiteFunction n)) := by
  rcases n with _ | k
  · have hfun : deriv (TauCeti.hermiteFunction 0) =
        fun x : ℝ ↦ -Real.sqrt (1 / 2) * TauCeti.hermiteFunction 1 x := funext fun x ↦ by
      rw [TauCeti.deriv_hermiteFunction 0 x]; norm_num
    rw [hfun]; exact (TauCeti.integrable_hermiteFunction 1).const_mul _
  · have hfun : deriv (TauCeti.hermiteFunction (k + 1)) = fun x : ℝ ↦
        Real.sqrt (((k + 1 : ℕ) : ℝ) / 2) * TauCeti.hermiteFunction k x -
          Real.sqrt ((((k + 1 : ℕ) : ℝ) + 1) / 2) * TauCeti.hermiteFunction (k + 2) x :=
      funext fun x ↦ TauCeti.deriv_hermiteFunction (k + 1) x
    rw [hfun]
    exact ((TauCeti.integrable_hermiteFunction k).const_mul _).sub
      ((TauCeti.integrable_hermiteFunction (k + 2)).const_mul _)

/-- Action of `skewEps` on the derivative of a Hermite function: `ε (ψ_n') = ψ_n`. -/
theorem skewEps_deriv_hermiteFunction (n : ℕ) (x : ℝ) :
    skewEps (deriv (TauCeti.hermiteFunction n)) x = TauCeti.hermiteFunction n x := by
  have hderiv : ∀ y : ℝ, HasDerivAt (TauCeti.hermiteFunction n)
      (deriv (TauCeti.hermiteFunction n) y) y := fun y ↦
    (TauCeti.hasDerivAt_hermiteFunction n y).differentiableAt.hasDerivAt
  have hint := integrable_deriv_hermiteFunction n
  have hL : ∫ y in Iic x, deriv (TauCeti.hermiteFunction n) y =
      TauCeti.hermiteFunction n x - 0 :=
    integral_Iic_of_hasDerivAt_of_tendsto' (fun y _ ↦ hderiv y) hint.integrableOn
      (tendsto_hermiteFunction_atBot_edge n)
  have hR : ∫ y in Ioi x, deriv (TauCeti.hermiteFunction n) y =
      0 - TauCeti.hermiteFunction n x :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ ↦ hderiv y) hint.integrableOn
      (tendsto_hermiteFunction_atTop_edge n)
  rw [skewEps_def, hL, hR]; ring

private lemma hermiteEps_even_edge_eq_sub {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    (2 : ℝ) ^ ((1 : ℝ) / 4) * ((2 * (m : ℝ)) ^ ((1 : ℝ) / 4)) *
        hermiteEps (2 * m) (hermiteEdgePt (2 * m) s) =
      (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 4) * ((2 * (m : ℝ)) ^ ((1 : ℝ) / 4)) *
          (∫ y : ℝ, TauCeti.hermiteFunction (2 * m) y) -
        ∫ u in Ioi s, (2 : ℝ) ^ (-(1 : ℝ) / 4) * ((2 * (m : ℝ)) ^ ((1 : ℝ) / 12)) *
          TauCeti.hermiteFunction (2 * m) (hermiteEdgePt (2 * m) u) := by
  have hN : 1 ≤ 2 * m := by omega
  rw [hermiteEps_def, skewEps_eq_half_sub_Ioi (TauCeti.integrable_hermiteFunction (2 * m))]
  have hcov : ∫ y in Ioi (hermiteEdgePt (2 * m) s), TauCeti.hermiteFunction (2 * m) y =
      hermiteEdgeScale (2 * m) *
        ∫ u in Ioi s, TauCeti.hermiteFunction (2 * m) (hermiteEdgePt (2 * m) u) := by
    have hsc := hermiteEdgeScale_pos hN
    have h1 := integral_comp_mul_left_Ioi'
      (fun t : ℝ ↦ TauCeti.hermiteFunction (2 * m) (Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) + t)) s hsc
    have h2 : ∫ t in Ioi (hermiteEdgeScale (2 * m) * s),
        TauCeti.hermiteFunction (2 * m) (Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) + t) =
        ∫ y in Ioi (hermiteEdgePt (2 * m) s), TauCeti.hermiteFunction (2 * m) y := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_left_eq_self (f := (Ioi (hermiteEdgePt (2 * m) s)).indicator
          (TauCeti.hermiteFunction (2 * m))) (Real.sqrt (2 * ((2 * m : ℕ) : ℝ)))]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      simp only [indicator, mem_Ioi, hermiteEdgePt_def, hermiteEdgeScale_def, div_eq_inv_mul]
      split_ifs with h1 h2
      · rfl
      · exfalso; apply h2; linarith
      · exfalso; apply h1; linarith
      · rfl
    rw [h2, smul_eq_mul] at h1
    rw [← h1]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      congr 1; rw [hermiteEdgePt_def, hermiteEdgeScale_def]; ring
  rw [mul_sub, hcov]
  congr 1
  · ring
  · rw [← mul_assoc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [hermiteEdgeScale_def, show ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) by push_cast; ring, mul_inv]
    have h2 : (2 : ℝ) ^ ((1 : ℝ) / 4) * (Real.sqrt 2)⁻¹ = (2 : ℝ) ^ (-(1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num), ← Real.rpow_add two_pos]
      congr 1; norm_num
    have hnm : (2 * (m : ℝ)) ^ ((1 : ℝ) / 4) * ((2 * (m : ℝ)) ^ ((1 : ℝ) / 6))⁻¹ =
        (2 * (m : ℝ)) ^ ((1 : ℝ) / 12) := by
      rw [← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity)]; congr 1; norm_num
    calc (2 : ℝ) ^ ((1 : ℝ) / 4) * (2 * (m : ℝ)) ^ ((1 : ℝ) / 4) *
          ((Real.sqrt 2)⁻¹ * ((2 * (m : ℝ)) ^ ((1 : ℝ) / 6))⁻¹) *
          TauCeti.hermiteFunction (2 * m) (hermiteEdgePt (2 * m) u)
        = ((2 : ℝ) ^ ((1 : ℝ) / 4) * (Real.sqrt 2)⁻¹) *
            ((2 * (m : ℝ)) ^ ((1 : ℝ) / 4) * ((2 * (m : ℝ)) ^ ((1 : ℝ) / 6))⁻¹) *
            TauCeti.hermiteFunction (2 * m) (hermiteEdgePt (2 * m) u) := by ring
      _ = _ := by rw [h2, hnm]

/-- **Soft-edge Plancherel--Rotach limit of `hermiteEps (2 * m)`**:
`2^(1/4) * (2m)^(1/4) * (ε ψ_{2m})(hermiteEdgePt (2m) s) → 1 - ∫_s^∞ Ai(u) du`. -/
theorem tendsto_hermiteEps_even_edge (s : ℝ) :
    Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ ((1 : ℝ) / 4) * ((2 * (m : ℝ)) ^ ((1 : ℝ) / 4)) *
        hermiteEps (2 * m) (hermiteEdgePt (2 * m) s))
      atTop (𝓝 (1 - ∫ u in Ioi s, Real.airyAi u)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 := tendsto_half_integral_hermiteFunction_even.comp (tendsto_add_atTop_nat 1)
  obtain ⟨C, _, hbd⟩ := abs_hermiteFunction_edge_le s
  have htail : Tendsto (fun m : ℕ ↦
      ∫ u in Ioi s, (2 : ℝ) ^ (-(1 : ℝ) / 4) * ((2 * ((m + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 12)) *
        TauCeti.hermiteFunction (2 * (m + 1)) (hermiteEdgePt (2 * (m + 1)) u))
      atTop (𝓝 (∫ u in Ioi s, Real.airyAi u)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun u : ℝ ↦ (2 : ℝ) ^ (-(1 : ℝ) / 4) * C * Real.exp (-u))
      (fun m ↦ ((TauCeti.continuous_hermiteFunction (2 * (m + 1))).comp
        (by rw [funext (hermiteEdgePt_def (2 * (m + 1)))]; fun_prop)).const_mul _
          |>.aestronglyMeasurable)
      ((integrableOn_exp_neg_Ioi s).const_mul _)
      (fun m ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have h := hbd (2 * (m + 1)) (by omega) u (le_of_lt hu)
        rw [show ((2 * (m + 1) : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) by push_cast; ring] at h
        rw [Real.norm_eq_abs, mul_assoc, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(1 : ℝ) / 4))]
        calc (2 : ℝ) ^ (-(1 : ℝ) / 4) *
              |(2 * ((m + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 12) *
                TauCeti.hermiteFunction (2 * (m + 1)) (hermiteEdgePt (2 * (m + 1)) u)|
            ≤ (2 : ℝ) ^ (-(1 : ℝ) / 4) * (C * Real.exp (-u)) := by gcongr
          _ = (2 : ℝ) ^ (-(1 : ℝ) / 4) * C * Real.exp (-u) := by ring)
      (Eventually.of_forall fun u ↦ by
        have hsub := (tendsto_hermiteFunction_edge u).comp
          (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩ :
            Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop)
        refine hsub.congr fun k ↦ ?_
        dsimp only [Function.comp_def]
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]; push_cast; ring_nf)
  refine (h1.sub htail).congr fun m ↦ ?_
  dsimp only [Function.comp_def]
  simpa only [Nat.cast_add, Nat.cast_one] using
    (hermiteEps_even_edge_eq_sub (m := m + 1) (by omega) s).symm

/-- **Uniform soft-edge boundedness of `hermiteEps (2 * m)`** on `[s₀, ∞)`:
there exists `C > 0` such that for all `m ≥ 1` and all `s ≥ s₀`,
`|2^(1/4) * (2m)^(1/4) * (ε ψ_{2m})(hermiteEdgePt (2m) s)| ≤ C`. -/
theorem abs_hermiteEps_even_edge_le (s₀ : ℝ) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m → ∀ s : ℝ, s₀ ≤ s →
      |(2 : ℝ) ^ ((1 : ℝ) / 4) * ((2 * (m : ℝ)) ^ ((1 : ℝ) / 4)) *
          hermiteEps (2 * m) (hermiteEdgePt (2 * m) s)| ≤ C := by
  obtain ⟨B, hB0, hB⟩ := exists_abs_le_of_tendsto tendsto_half_integral_hermiteFunction_even
  obtain ⟨C₁, hC₁, hbd⟩ := abs_hermiteFunction_edge_le s₀
  refine ⟨B + (2 : ℝ) ^ (-(1 : ℝ) / 4) * C₁ * Real.exp (-s₀) + 1, by positivity, fun m hm s hs ↦ ?_⟩
  rw [hermiteEps_even_edge_eq_sub hm s]
  have hterm1 : |(1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 4) * ((2 * (m : ℝ)) ^ ((1 : ℝ) / 4)) *
      ∫ y : ℝ, TauCeti.hermiteFunction (2 * m) y| ≤ B := hB m
  have hexp_int : IntegrableOn
      (fun u : ℝ ↦ (2 : ℝ) ^ (-(1 : ℝ) / 4) * C₁ * Real.exp (-u)) (Ioi s) :=
    (integrableOn_exp_neg_Ioi s).const_mul _
  have hpt : ∀ u ∈ Ioi s,
      ‖(2 : ℝ) ^ (-(1 : ℝ) / 4) * ((2 * (m : ℝ)) ^ ((1 : ℝ) / 12)) *
        TauCeti.hermiteFunction (2 * m) (hermiteEdgePt (2 * m) u)‖ ≤
      (2 : ℝ) ^ (-(1 : ℝ) / 4) * C₁ * Real.exp (-u) := fun u hu ↦ by
    have h := hbd (2 * m) (by omega) u (hs.trans hu.le)
    rw [show ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) by push_cast; ring] at h
    rw [Real.norm_eq_abs, mul_assoc, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(1 : ℝ) / 4))]
    calc (2 : ℝ) ^ (-(1 : ℝ) / 4) *
          |(2 * (m : ℝ)) ^ ((1 : ℝ) / 12) *
            TauCeti.hermiteFunction (2 * m) (hermiteEdgePt (2 * m) u)|
        ≤ (2 : ℝ) ^ (-(1 : ℝ) / 4) * (C₁ * Real.exp (-u)) := by gcongr
      _ = (2 : ℝ) ^ (-(1 : ℝ) / 4) * C₁ * Real.exp (-u) := by ring
  have htail_int : IntegrableOn (fun u : ℝ ↦
      (2 : ℝ) ^ (-(1 : ℝ) / 4) * ((2 * (m : ℝ)) ^ ((1 : ℝ) / 12)) *
        TauCeti.hermiteFunction (2 * m) (hermiteEdgePt (2 * m) u)) (Ioi s) :=
    hexp_int.mono' (((TauCeti.continuous_hermiteFunction (2 * m)).comp
      (by rw [funext (hermiteEdgePt_def (2 * m))]; fun_prop)).const_mul _ |>.aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact hpt u hu)
  have hterm2 : |∫ u in Ioi s, (2 : ℝ) ^ (-(1 : ℝ) / 4) * ((2 * (m : ℝ)) ^ ((1 : ℝ) / 12)) *
      TauCeti.hermiteFunction (2 * m) (hermiteEdgePt (2 * m) u)| ≤
      (2 : ℝ) ^ (-(1 : ℝ) / 4) * C₁ * Real.exp (-s₀) := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ u in Ioi s, (2 : ℝ) ^ (-(1 : ℝ) / 4) * ((2 * (m : ℝ)) ^ ((1 : ℝ) / 12)) *
            TauCeti.hermiteFunction (2 * m) (hermiteEdgePt (2 * m) u)‖
        ≤ ∫ u in Ioi s, ‖(2 : ℝ) ^ (-(1 : ℝ) / 4) * ((2 * (m : ℝ)) ^ ((1 : ℝ) / 12)) *
            TauCeti.hermiteFunction (2 * m) (hermiteEdgePt (2 * m) u)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioi s, (2 : ℝ) ^ (-(1 : ℝ) / 4) * C₁ * Real.exp (-u) :=
          setIntegral_mono_on htail_int.norm hexp_int measurableSet_Ioi hpt
      _ = (2 : ℝ) ^ (-(1 : ℝ) / 4) * C₁ * Real.exp (-s) := by
          rw [integral_const_mul, integral_exp_neg_Ioi]
      _ ≤ (2 : ℝ) ^ (-(1 : ℝ) / 4) * C₁ * Real.exp (-s₀) := by gcongr
  exact (abs_sub _ _).trans (by linarith)

end ProbabilityTheory
