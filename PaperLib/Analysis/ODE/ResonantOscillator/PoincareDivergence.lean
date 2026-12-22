module

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Analysis.ODE.ResonantOscillator.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Resonant Liénard Oscillators: Trajectory Divergence and Poincaré Return Map

This module establishes the global trajectory divergence theorem and first-order Liénard Poincaré
return map for forced resonant Liénard oscillators `x'' + f(x) x' + g(x) + n^2 x = e(t)` with
`1 ≤ n` and continuous `2π`-periodic forcing `e`:

1. **Phase-aligned Fourier integral and strict Lyapunov increase**: for a phase `δ` aligned with
   the `n`-th Fourier mode of `e`, `∫_0^{2π} e(t) cos(n t - δ) dt = fourierAmp e n`, and whenever
   `F = lienardPrimitive f` and `g` stay in `[F_min, F_max]` and `[g_min, g_max]` (with at least
   one interval nondegenerate) and `2 n (F_max - F_min) + 2 (g_max - g_min) ≤ fourierAmp e n`,
   the resonant Lyapunov functional `PaperLib.ODE.resonantLyapunov` strictly increases over
   `[0, 2π]` along every classical solution (`PaperLib.ODE.resonantLyapunov_strict_inc_Icc`).
2. **Arzelà–Ascoli compactness of bounded solution sequences**: without any Lipschitz assumption on
   `f` or `g`, any sequence of classical solutions on `[0, 2π]` with uniformly bounded initial data
   has a subsequence converging uniformly in Liénard coordinates `(x, x' + F ∘ x)` to a classical
   solution on `[0, 2π]` (`PaperLib.ODE.exists_subseq_sol_Icc_of_bdd`).
3. **Global forward and backward trajectory divergence**: combining strict Lyapunov monotonicity on
   integer periods with compactness of shifted trajectories yields discrete divergence along
   `t = ±2π k` (`PaperLib.ODE.tendsto_sq_add_deriv_sq_nat_mul_two_pi_atTop`,
   `PaperLib.ODE.tendsto_sq_add_deriv_sq_neg_nat_mul_two_pi_atTop`,
   `PaperLib.ODE.tendsto_sq_add_deriv_sq_int_mul_two_pi`), and the two-sided Liénard energy bound
   upgrades this to continuous-time divergence as `t → +∞` and as `t → -∞`
   (`PaperLib.ODE.tendsto_sq_add_deriv_sq_atTop_of_resonant`,
   `PaperLib.ODE.tendsto_sq_add_deriv_sq_atBot_of_resonant`,
   `PaperLib.ODE.tendsto_sq_add_deriv_sq_atTop_and_atBot_of_resonant`,
   `PaperLib.ODE.tendsto_sq_add_deriv_sq_cocompact_of_resonant`), requiring only continuity of
   `f, g, e`.
4. **Globally Lipschitz Liénard well-posedness, Poincaré return map, and concrete witness**: when
   `F` and `g` are globally Lipschitz, the Liénard system `PaperLib.ODE.lienardField` generates
   unique global classical solutions
   (`PaperLib.ODE.exists_unique_isResonantOscillatorSol_of_lipschitz`) and a continuous period-`2π`
   Poincaré return map (`PaperLib.ODE.resonantPoincareMap`,
   `PaperLib.ODE.continuous_resonantPoincareMap`), illustrated by a concrete nonlinear damped
   resonant oscillator witness with `f(x) = (1 + x^2)⁻¹`, `g(x) = arctan x`, and `e(t) = 5 cos t`
   (`PaperLib.ODE.resonant_divergence_witness_arctan`).

## Main declarations

- `PaperLib.ODE.integral_mul_cos_sub_eq_fourierAmp`,
  `PaperLib.ODE.resonantLyapunov_strict_inc_Icc`: phase-aligned forcing integral and strict
  one-period Lyapunov increase.
- `PaperLib.ODE.exists_subseq_sol_Icc_of_bdd`: Arzelà–Ascoli compactness for bounded solution
  sequences on `[0, 2π]`.
- `PaperLib.ODE.tendsto_sq_add_deriv_sq_nat_mul_two_pi_atTop`,
  `PaperLib.ODE.tendsto_sq_add_deriv_sq_neg_nat_mul_two_pi_atTop`,
  `PaperLib.ODE.tendsto_sq_add_deriv_sq_int_mul_two_pi`: discrete-period divergence as `k → ±∞`.
- `PaperLib.ODE.tendsto_sq_add_deriv_sq_atTop_of_resonant`,
  `PaperLib.ODE.tendsto_sq_add_deriv_sq_atBot_of_resonant`,
  `PaperLib.ODE.tendsto_sq_add_deriv_sq_atTop_and_atBot_of_resonant`,
  `PaperLib.ODE.tendsto_sq_add_deriv_sq_cocompact_of_resonant`: continuous-time divergence as
  `t → ±∞`.
- `PaperLib.ODE.lienardField`, `PaperLib.ODE.lienardField_def`,
  `PaperLib.ODE.lienardField_apply`,
  `PaperLib.ODE.exists_unique_isResonantOscillatorSol_of_lipschitz`,
  `PaperLib.ODE.resonantPoincareMap`, `PaperLib.ODE.resonantPoincareMap_def`,
  `PaperLib.ODE.resonantPoincareMap_apply`, `PaperLib.ODE.continuous_resonantPoincareMap`,
  `PaperLib.ODE.resonantPoincareMap_spec`: Liénard vector field, global well-posedness, and
  continuous Poincaré return map.
- `PaperLib.ODE.resonant_divergence_witness_arctan`: concrete nonlinear damped witness satisfying
  all hypotheses and exhibiting genuine global divergence at both `+∞` and `-∞`.

## References

* Philip Korman, Yi Li, *Nonlinear oscillators at resonance with periodic forcing*,
  arXiv:2512.14940 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology ODE

namespace PaperLib.ODE

/-! ### 1. Phase-Aligned Forcing Integral and Strict Lyapunov Increase -/

/-- If `δ` is a phase realizing the phase-amplitude representation of the `n`-th Fourier
coefficients of a continuous function `e`, then
`∫_0^{2π} e(t) cos(n t - δ) dt = fourierAmp e n`. -/
theorem integral_mul_cos_sub_eq_fourierAmp {e : ℝ → ℝ} (he : Continuous e) {n : ℕ} {δ : ℝ}
    (hδ : ∀ θ : ℝ, fourierCosCoeff e n * Real.cos θ + fourierSinCoeff e n * Real.sin θ =
      fourierAmp e n * Real.cos (θ - δ)) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), e t * Real.cos ((n : ℝ) * t - δ) = fourierAmp e n := by
  have hcos_c : Continuous (fun t : ℝ ↦ Real.cos ((n : ℝ) * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsin_c : Continuous (fun t : ℝ ↦ Real.sin ((n : ℝ) * t)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hexpand : ∀ t : ℝ, e t * Real.cos ((n : ℝ) * t - δ) =
      Real.cos δ * (e t * Real.cos ((n : ℝ) * t)) +
        Real.sin δ * (e t * Real.sin ((n : ℝ) * t)) := fun t ↦ by
    rw [Real.cos_sub]; ring
  simp_rw [hexpand]
  have hint1 : IntervalIntegrable (fun t ↦ Real.cos δ * (e t * Real.cos ((n : ℝ) * t)))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (he.mul hcos_c)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t ↦ Real.sin δ * (e t * Real.sin ((n : ℝ) * t)))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (he.mul hsin_c)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← fourierCosCoeff_apply, ← fourierSinCoeff_apply]
  by_cases h0 : fourierAmp e n = 0
  · obtain ⟨ha, hb⟩ := (fourierAmp_eq_zero_iff e n).mp h0
    rw [ha, hb, h0]; ring
  · have hsq : fourierCosCoeff e n ^ 2 + fourierSinCoeff e n ^ 2 ≠ 0 := fun h ↦
      h0 (by rw [fourierAmp_apply, h, Real.sqrt_zero])
    have hδ' : ∀ θ : ℝ, fourierCosCoeff e n * Real.cos θ + fourierSinCoeff e n * Real.sin θ =
        Real.sqrt (fourierCosCoeff e n ^ 2 + fourierSinCoeff e n ^ 2) * Real.cos (θ - δ) :=
      fun θ ↦ by simpa [fourierAmp_apply] using hδ θ
    obtain ⟨hcosδ, hsinδ⟩ := cos_sin_eq_of_phase_cos_eq hsq hδ'
    rw [hcosδ, hsinδ, fourierAmp_apply]
    have hpos : 0 < Real.sqrt (fourierCosCoeff e n ^ 2 + fourierSinCoeff e n ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hsq))
    have hne : Real.sqrt (fourierCosCoeff e n ^ 2 + fourierSinCoeff e n ^ 2) ≠ 0 := ne_of_gt hpos
    have hsq_eq : Real.sqrt (fourierCosCoeff e n ^ 2 + fourierSinCoeff e n ^ 2) ^ 2 =
        fourierCosCoeff e n ^ 2 + fourierSinCoeff e n ^ 2 := Real.sq_sqrt (by positivity)
    field_simp [hne]
    nlinarith

/-- Strict one-period increase of `PaperLib.ODE.resonantLyapunov` along any classical solution on
`[0, 2π]` above the resonance threshold `2 n (F_max - F_min) + 2 (g_max - g_min) ≤ fourierAmp e n`.
-/
theorem resonantLyapunov_strict_inc_Icc {f g e x x' : ℝ → ℝ} {n : ℕ}
    {F_min F_max g_min g_max δ : ℝ} (hn : 1 ≤ n)
    (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (hF : ∀ z, F_min ≤ lienardPrimitive f z ∧ lienardPrimitive f z ≤ F_max)
    (hg_bnd : ∀ z, g_min ≤ g z ∧ g z ≤ g_max)
    (hstrict : F_min < F_max ∨ g_min < g_max)
    (hamp : 2 * (n : ℝ) * (F_max - F_min) + 2 * (g_max - g_min) ≤ fourierAmp e n)
    (hδ : ∀ θ : ℝ, fourierCosCoeff e n * Real.cos θ + fourierSinCoeff e n * Real.sin θ =
      fourierAmp e n * Real.cos (θ - δ))
    (hx : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), HasDerivWithinAt x (x' t) (Icc 0 (2 * Real.pi)) t)
    (hx' : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      HasDerivWithinAt x' (-f (x t) * x' t - g (x t) - (n : ℝ) ^ 2 * x t + e t)
        (Icc 0 (2 * Real.pi)) t) :
    resonantLyapunov f n δ (x 0, x' 0) <
      resonantLyapunov f n δ (x (2 * Real.pi), x' (2 * Real.pi)) := by
  have hibp := resonant_ibp_identity_Icc δ hf hg he hx hx'
  rw [integral_mul_cos_sub_eq_fourierAmp he hδ] at hibp
  have hnZ : (n : ℤ) ≠ 0 := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx_cont : ContinuousOn x (Icc (0 : ℝ) (2 * Real.pi)) :=
    fun t ht ↦ (hx t ht).continuousWithinAt
  have hFx_cont : ContinuousOn (fun t ↦ lienardPrimitive f (x t)) (Icc (0 : ℝ) (2 * Real.pi)) :=
    (continuous_lienardPrimitive hf).comp_continuousOn hx_cont
  have hgx_cont : ContinuousOn (fun t ↦ g (x t)) (Icc (0 : ℝ) (2 * Real.pi)) :=
    hg.comp_continuousOn hx_cont
  have hcast : ((n : ℤ) : ℝ) = (n : ℝ) := by norm_cast
  rcases hstrict with hFlt | hglt
  · have h1 := integral_mul_sin_lt_two_mul_sub_of_continuous_lt hnZ δ hFx_cont hFlt
      (fun t _ ↦ hF (x t))
    have h2 := integral_mul_cos_le_two_mul_sub hnZ δ hgx_cont (fun t _ ↦ hg_bnd (x t))
    rw [hcast] at h1 h2
    have h1' : (n : ℝ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
        lienardPrimitive f (x t) * Real.sin ((n : ℝ) * t - δ)) <
        (n : ℝ) * (2 * (F_max - F_min)) := mul_lt_mul_of_pos_left h1 hnR
    linarith
  · have h1 := integral_mul_sin_le_two_mul_sub hnZ δ hFx_cont (fun t _ ↦ hF (x t))
    have h2 := integral_mul_cos_lt_two_mul_sub_of_continuous_lt hnZ δ hgx_cont hglt
      (fun t _ ↦ hg_bnd (x t))
    rw [hcast] at h1 h2
    have h1' : (n : ℝ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
        lienardPrimitive f (x t) * Real.sin ((n : ℝ) * t - δ)) ≤
        (n : ℝ) * (2 * (F_max - F_min)) := mul_le_mul_of_nonneg_left h1 (le_of_lt hnR)
    linarith

/-! ### 2. Arzelà–Ascoli Compactness of Bounded Solution Sequences on `[0, 2π]` -/

/-- **Arzelà–Ascoli compactness for bounded sequences of resonant oscillator solutions on
`[0, 2π]`**: given continuous `f, g, e`, global bounds on `F = lienardPrimitive f` and `g`, and a
sequence of classical solutions `(x_j, x'_j)` on `[0, 2π]` with uniformly bounded initial data
`x_j(0)^2 + x'_j(0)^2 ≤ R`, there exist a strictly increasing subsequence `ψ` and a classical
solution `(x_*, x'_*)` on `[0, 2π]` to which `(x_{ψ j}, x'_{ψ j})` converges uniformly on
`[0, 2π]` (and in particular at the endpoints `0` and `2π`). No Lipschitz hypothesis is needed. -/
theorem exists_subseq_sol_Icc_of_bdd {f g e : ℝ → ℝ} {n : ℕ} {M_F M_g R : ℝ}
    (hn : 1 ≤ n) (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (hF : ∀ z, |lienardPrimitive f z| ≤ M_F) (hg_bnd : ∀ z, |g z| ≤ M_g)
    {x x' : ℕ → ℝ → ℝ}
    (hx : ∀ j, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      HasDerivWithinAt (x j) (x' j t) (Icc 0 (2 * Real.pi)) t)
    (hx' : ∀ j, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      HasDerivWithinAt (x' j) (-f (x j t) * x' j t - g (x j t) - (n : ℝ) ^ 2 * x j t + e t)
        (Icc 0 (2 * Real.pi)) t)
    (hinit : ∀ j, x j 0 ^ 2 + x' j 0 ^ 2 ≤ R) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ x_lim x'_lim : ℝ → ℝ,
      (∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
        HasDerivWithinAt x_lim (x'_lim t) (Icc 0 (2 * Real.pi)) t) ∧
      (∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
        HasDerivWithinAt x'_lim
          (-f (x_lim t) * x'_lim t - g (x_lim t) - (n : ℝ) ^ 2 * x_lim t + e t)
          (Icc 0 (2 * Real.pi)) t) ∧
      (∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
        Tendsto (fun j ↦ (x (ψ j) t, x' (ψ j) t)) atTop (𝓝 (x_lim t, x'_lim t))) := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt Real.two_pi_pos
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, h2pi⟩
  obtain ⟨M_e₀, hMe₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (he.continuousOn (s := Icc (0 : ℝ) (2 * Real.pi)))
  let M_e : ℝ := max M_e₀ 0
  have hMe : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), |e t| ≤ M_e := fun t ht ↦
    le_trans (by simpa using hMe₀ t ht) (le_max_left _ _)
  have hMF0 : 0 ≤ M_F := le_trans (abs_nonneg _) (hF 0)
  have hMg0 : 0 ≤ M_g := le_trans (abs_nonneg _) (hg_bnd 0)
  have hMe0 : 0 ≤ M_e := le_max_right _ _
  let R' : ℝ := max R 0
  have hR'0 : 0 ≤ R' := le_max_right _ _
  let C_sq : ℝ := 4 * (((n : ℝ) ^ 2 + 1) * R' + M_F ^ 2 +
    ((n : ℝ) ^ 2 * M_F ^ 2 + (M_g + M_e) ^ 2) / 2) * Real.exp (2 * Real.pi) + 2 * M_F ^ 2
  have hC_sq0 : 0 ≤ C_sq := by positivity
  let B : ℝ := Real.sqrt C_sq
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hB_sq : ∀ j, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), x j t ^ 2 + x' j t ^ 2 ≤ C_sq := by
    intro j t ht
    have hgron := lienardEnergy_bound_Icc hn hf h0_mem ht (hx j) (hx' j)
      (fun s _ ↦ hF (x j s)) (fun s _ ↦ hg_bnd (x j s)) hMe
    have hinit' : x j 0 ^ 2 + x' j 0 ^ 2 ≤ R' := le_trans (hinit j) (le_max_left _ _)
    have hexp : Real.exp |t - 0| ≤ Real.exp (2 * Real.pi) := by
      apply Real.exp_le_exp.mpr
      rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
    have hcoef_le : ((n : ℝ) ^ 2 + 1) * (x j 0 ^ 2 + x' j 0 ^ 2) + M_F ^ 2 +
        ((n : ℝ) ^ 2 * M_F ^ 2 + (M_g + M_e) ^ 2) / 2 ≤
        ((n : ℝ) ^ 2 + 1) * R' + M_F ^ 2 +
        ((n : ℝ) ^ 2 * M_F ^ 2 + (M_g + M_e) ^ 2) / 2 := by
      have hpos : (0 : ℝ) ≤ (n : ℝ) ^ 2 + 1 := by positivity
      nlinarith
    have hcoef0 : 0 ≤ ((n : ℝ) ^ 2 + 1) * R' + M_F ^ 2 +
        ((n : ℝ) ^ 2 * M_F ^ 2 + (M_g + M_e) ^ 2) / 2 := by positivity
    have hprod : 4 * (((n : ℝ) ^ 2 + 1) * (x j 0 ^ 2 + x' j 0 ^ 2) + M_F ^ 2 +
        ((n : ℝ) ^ 2 * M_F ^ 2 + (M_g + M_e) ^ 2) / 2) * Real.exp |t - 0| ≤
        4 * (((n : ℝ) ^ 2 + 1) * R' + M_F ^ 2 +
        ((n : ℝ) ^ 2 * M_F ^ 2 + (M_g + M_e) ^ 2) / 2) * Real.exp (2 * Real.pi) := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef_le
        (by norm_num : (0 : ℝ) ≤ 4)) (le_of_lt (Real.exp_pos |t - 0|))
      have h2 := mul_le_mul_of_nonneg_left hexp (by positivity :
        0 ≤ 4 * (((n : ℝ) ^ 2 + 1) * R' + M_F ^ 2 +
          ((n : ℝ) ^ 2 * M_F ^ 2 + (M_g + M_e) ^ 2) / 2))
      exact le_trans h1 h2
    dsimp only [C_sq]; linarith
  have hx_bdd : ∀ j, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), |x j t| ≤ B := fun j t ht ↦ by
    have h := hB_sq j t ht
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (x' j t)])
  have hx'_bdd : ∀ j, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), |x' j t| ≤ B := fun j t ht ↦ by
    have h := hB_sq j t ht
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (x j t)])
  -- Liénard coordinate `u j t = x' j t + F (x j t)`
  let u : ℕ → ℝ → ℝ := fun j t ↦ x' j t + lienardPrimitive f (x j t)
  have hu_bdd : ∀ j, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), |u j t| ≤ B + M_F := fun j t ht ↦
    le_trans (abs_add_le _ _) (add_le_add (hx'_bdd j t ht) (hF (x j t)))
  have hu_deriv : ∀ j, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      HasDerivWithinAt (u j) (e t - g (x j t) - (n : ℝ) ^ 2 * x j t) (Icc 0 (2 * Real.pi)) t := by
    intro j t ht
    have hFt : HasDerivWithinAt (fun s ↦ lienardPrimitive f (x j s))
        (f (x j t) * x' j t) (Icc 0 (2 * Real.pi)) t :=
      (hasDerivAt_lienardPrimitive hf (x j t)).comp_hasDerivWithinAt t (hx j t ht)
    convert (hx' j t ht).add hFt using 1; ring
  let L : ℝ := max B (M_e + M_g + (n : ℝ) ^ 2 * B)
  have hL0 : 0 ≤ L := le_trans hB0 (le_max_left _ _)
  let z : ℕ → ℝ → ℝ × ℝ := fun j t ↦ (x j t, u j t)
  have hz_deriv : ∀ j, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      HasDerivWithinAt (z j) (x' j t, e t - g (x j t) - (n : ℝ) ^ 2 * x j t)
        (Icc 0 (2 * Real.pi)) t :=
    fun j t ht ↦ (hx j t ht).prodMk (hu_deriv j t ht)
  have hz_deriv_norm : ∀ j, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      ‖(x' j t, e t - g (x j t) - (n : ℝ) ^ 2 * x j t)‖ ≤ L := by
    intro j t ht
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    apply max_le
    · exact le_trans (hx'_bdd j t ht) (le_max_left _ _)
    · have h1 : |e t - g (x j t) - (n : ℝ) ^ 2 * x j t| ≤
          |e t| + |g (x j t)| + (n : ℝ) ^ 2 * |x j t| := by
        have ha := abs_sub (e t - g (x j t)) ((n : ℝ) ^ 2 * x j t)
        have hb := abs_sub (e t) (g (x j t))
        have hc : |(n : ℝ) ^ 2 * x j t| = (n : ℝ) ^ 2 * |x j t| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
        linarith
      have h2 : (n : ℝ) ^ 2 * |x j t| ≤ (n : ℝ) ^ 2 * B :=
        mul_le_mul_of_nonneg_left (hx_bdd j t ht) (by positivity)
      exact le_trans h1 (le_trans (by linarith [hMe t ht, hg_bnd (x j t)]) (le_max_right _ _))
  have hz_lip : ∀ j, ∀ t₁ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ t₂ ∈ Icc (0 : ℝ) (2 * Real.pi),
      dist (z j t₁) (z j t₂) ≤ L * dist t₁ t₂ := by
    intro j t₁ ht₁ t₂ ht₂
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_Icc (0 : ℝ) (2 * Real.pi)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ hz_deriv j t ht) (fun t ht ↦ hz_deriv_norm j t ht) ht₂ ht₁
  -- Apply Arzelà–Ascoli on `C(Icc 0 (2π), ℝ × ℝ)`
  let G : ℕ → C(Icc (0 : ℝ) (2 * Real.pi), ℝ × ℝ) := fun j ↦
    ⟨fun t ↦ z j t, continuousOn_iff_continuous_domRestrict.mp
      (fun t ht ↦ (hz_deriv j t ht).continuousWithinAt)⟩
  have hG_equi : Equicontinuous fun j ↦ ⇑(G j) := by
    have hρ : Tendsto (fun r : ℝ ↦ L * r) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul L
    refine Metric.equicontinuous_of_continuity_modulus (fun r ↦ L * r) hρ _ fun t₁ t₂ j ↦ ?_
    exact hz_lip j t₁ t₁.property t₂ t₂.property
  have hG_cpt : IsCompact (closure (range G)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hG_equi fun t ↦ by
      refine ⟨Metric.closedBall (0 : ℝ × ℝ) (B + M_F), isCompact_closedBall _ _, fun j ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖(x j t, u j t)‖ ≤ B + M_F
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (le_trans (hx_bdd j t t.property) (by linarith)) (hu_bdd j t t.property)
  obtain ⟨g_lim, _, ψ, hψ_mono, hψ_lim⟩ :=
    hG_cpt.tendsto_subseq (fun j ↦ subset_closure (mem_range_self j))
  have hpt_lim : ∀ t : Icc (0 : ℝ) (2 * Real.pi),
      Tendsto (fun j ↦ z (ψ j) t) atTop (𝓝 (g_lim t)) := fun t ↦
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp hψ_lim).tendsto_at t
  -- Extend the limit to `ℝ` via `projIcc`
  let x_lim : ℝ → ℝ := fun t ↦ (g_lim (projIcc (0 : ℝ) (2 * Real.pi) h2pi t)).1
  let u_lim : ℝ → ℝ := fun t ↦ (g_lim (projIcc (0 : ℝ) (2 * Real.pi) h2pi t)).2
  let x'_lim : ℝ → ℝ := fun t ↦ u_lim t - lienardPrimitive f (x_lim t)
  have hx_lim_cont : Continuous x_lim :=
    continuous_fst.comp (g_lim.continuous.comp continuous_projIcc)
  have hu_lim_cont : Continuous u_lim :=
    continuous_snd.comp (g_lim.continuous.comp continuous_projIcc)
  have hlim_x : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      Tendsto (fun j ↦ x (ψ j) t) atTop (𝓝 (x_lim t)) := fun t ht ↦ by
    have h := (continuous_fst.tendsto (g_lim ⟨t, ht⟩)).comp (hpt_lim ⟨t, ht⟩)
    simpa [x_lim, z, Function.comp_def, projIcc_of_mem h2pi ht] using h
  have hlim_u : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      Tendsto (fun j ↦ u (ψ j) t) atTop (𝓝 (u_lim t)) := fun t ht ↦ by
    have h := (continuous_snd.tendsto (g_lim ⟨t, ht⟩)).comp (hpt_lim ⟨t, ht⟩)
    simpa [u_lim, z, Function.comp_def, projIcc_of_mem h2pi ht] using h
  -- Integral equations for `x_lim` and `u_lim` on `[0, 2π]` via dominated convergence
  have hx_int_eq : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      x_lim t = x_lim 0 + ∫ s in (0 : ℝ)..t, (u_lim s - lienardPrimitive f (x_lim s)) := by
    intro t ht
    have hsub : ∀ j, x (ψ j) t - x (ψ j) 0 =
        ∫ s in (0 : ℝ)..t, (u (ψ j) s - lienardPrimitive f (x (ψ j) s)) := by
      intro j
      have hint : IntervalIntegrable (fun s ↦ u (ψ j) s - lienardPrimitive f (x (ψ j) s))
          volume 0 t := by
        have hcont : ContinuousOn (fun s ↦ x' (ψ j) s) (Icc 0 t) :=
          fun s hs ↦ ((hx' (ψ j) s ⟨hs.1, le_trans hs.2 ht.2⟩).continuousWithinAt).mono
            (Icc_subset_Icc_right ht.2)
        have hcongr : EqOn (fun s ↦ u (ψ j) s - lienardPrimitive f (x (ψ j) s))
            (fun s ↦ x' (ψ j) s) (Icc 0 t) := fun s _ ↦ by dsimp only [u]; ring
        exact (hcont.congr hcongr).intervalIntegrable_of_Icc ht.1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (fun s hs ↦ ((hx (ψ j) s ⟨hs.1, le_trans hs.2 ht.2⟩).continuousWithinAt).mono
          (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ by
          have hd := (hx (ψ j) s ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) ht.2⟩).hasDerivAt
            (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2))
          convert hd using 1; dsimp only [u]; ring)
        hint
      exact hftc.symm
    have hlhs : Tendsto (fun j ↦ x (ψ j) t - x (ψ j) 0) atTop (𝓝 (x_lim t - x_lim 0)) :=
      (hlim_x t ht).sub (hlim_x 0 h0_mem)
    have hrhs : Tendsto (fun j ↦ ∫ s in (0 : ℝ)..t,
        (u (ψ j) s - lienardPrimitive f (x (ψ j) s))) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, (u_lim s - lienardPrimitive f (x_lim s)))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
        (Eventually.of_forall fun j ↦ ?_) (Eventually.of_forall fun j ↦ ?_)
        intervalIntegrable_const ?_
      · have hcont : ContinuousOn (fun s ↦ x' (ψ j) s) (Icc 0 t) :=
          fun s hs ↦ ((hx' (ψ j) s ⟨hs.1, le_trans hs.2 ht.2⟩).continuousWithinAt).mono
            (Icc_subset_Icc_right ht.2)
        have hcongr : EqOn (fun s ↦ u (ψ j) s - lienardPrimitive f (x (ψ j) s))
            (fun s ↦ x' (ψ j) s) (Icc 0 t) := fun s _ ↦ by dsimp only [u]; ring
        rw [uIoc_of_le ht.1]
        exact ((hcont.congr hcongr).aestronglyMeasurable measurableSet_Icc).mono_set
          Ioc_subset_Icc_self
      · refine ae_of_all _ fun s hs ↦ ?_
        rw [uIoc_of_le ht.1] at hs
        have hmem : s ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨le_of_lt hs.1, le_trans hs.2 ht.2⟩
        have heq : u (ψ j) s - lienardPrimitive f (x (ψ j) s) = x' (ψ j) s := by
          dsimp only [u]; ring
        rw [heq, Real.norm_eq_abs]; exact hx'_bdd (ψ j) s hmem
      · refine ae_of_all _ fun s hs ↦ ?_
        rw [uIoc_of_le ht.1] at hs
        have hmem : s ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨le_of_lt hs.1, le_trans hs.2 ht.2⟩
        exact (hlim_u s hmem).sub
          (((continuous_lienardPrimitive hf).tendsto (x_lim s)).comp (hlim_x s hmem))
    have heq := tendsto_nhds_unique hlhs (by simpa only [← hsub] using hrhs)
    linarith
  have hu_int_eq : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      u_lim t = u_lim 0 + ∫ s in (0 : ℝ)..t, (e s - g (x_lim s) - (n : ℝ) ^ 2 * x_lim s) := by
    intro t ht
    have hsub : ∀ j, u (ψ j) t - u (ψ j) 0 =
        ∫ s in (0 : ℝ)..t, (e s - g (x (ψ j) s) - (n : ℝ) ^ 2 * x (ψ j) s) := by
      intro j
      have hx_c : ContinuousOn (x (ψ j)) (Icc 0 t) :=
        fun s hs ↦ ((hx (ψ j) s ⟨hs.1, le_trans hs.2 ht.2⟩).continuousWithinAt).mono
          (Icc_subset_Icc_right ht.2)
      have hint : IntervalIntegrable (fun s ↦ e s - g (x (ψ j) s) - (n : ℝ) ^ 2 * x (ψ j) s)
          volume 0 t :=
        ((he.continuousOn.sub (hg.comp_continuousOn hx_c)).sub
          (continuousOn_const.mul hx_c)).intervalIntegrable_of_Icc ht.1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (fun s hs ↦ ((hu_deriv (ψ j) s ⟨hs.1, le_trans hs.2 ht.2⟩).continuousWithinAt).mono
          (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ (hu_deriv (ψ j) s ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) ht.2⟩).hasDerivAt
          (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2)))
        hint
      exact hftc.symm
    have hlhs : Tendsto (fun j ↦ u (ψ j) t - u (ψ j) 0) atTop (𝓝 (u_lim t - u_lim 0)) :=
      (hlim_u t ht).sub (hlim_u 0 h0_mem)
    have hrhs : Tendsto (fun j ↦ ∫ s in (0 : ℝ)..t,
        (e s - g (x (ψ j) s) - (n : ℝ) ^ 2 * x (ψ j) s)) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, (e s - g (x_lim s) - (n : ℝ) ^ 2 * x_lim s))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ L)
        (Eventually.of_forall fun j ↦ ?_) (Eventually.of_forall fun j ↦ ?_)
        intervalIntegrable_const ?_
      · have hx_c : ContinuousOn (x (ψ j)) (Icc 0 t) :=
          fun s hs ↦ ((hx (ψ j) s ⟨hs.1, le_trans hs.2 ht.2⟩).continuousWithinAt).mono
            (Icc_subset_Icc_right ht.2)
        rw [uIoc_of_le ht.1]
        exact (((he.continuousOn.sub (hg.comp_continuousOn hx_c)).sub
          (continuousOn_const.mul hx_c)).aestronglyMeasurable measurableSet_Icc).mono_set
            Ioc_subset_Icc_self
      · refine ae_of_all _ fun s hs ↦ ?_
        rw [uIoc_of_le ht.1] at hs
        have hmem : s ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨le_of_lt hs.1, le_trans hs.2 ht.2⟩
        have hnorm := hz_deriv_norm (ψ j) s hmem
        rw [Prod.norm_def] at hnorm
        exact le_trans (le_max_right _ _) hnorm
      · refine ae_of_all _ fun s hs ↦ ?_
        rw [uIoc_of_le ht.1] at hs
        have hmem : s ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨le_of_lt hs.1, le_trans hs.2 ht.2⟩
        exact (tendsto_const_nhds.sub
          ((hg.tendsto (x_lim s)).comp (hlim_x s hmem))).sub
          (tendsto_const_nhds.mul (hlim_x s hmem))
    have heq := tendsto_nhds_unique hlhs (by simpa only [← hsub] using hrhs)
    linarith
  -- Differentiate the integral equations on `[0, 2π]`
  have hx_lim_deriv : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      HasDerivWithinAt x_lim (x'_lim t) (Icc 0 (2 * Real.pi)) t := by
    intro t ht
    have hp_cont : Continuous (fun s ↦ u_lim s - lienardPrimitive f (x_lim s)) :=
      hu_lim_cont.sub ((continuous_lienardPrimitive hf).comp hx_lim_cont)
    have hftc : HasDerivAt (fun r ↦ x_lim 0 + ∫ s in (0 : ℝ)..r,
        (u_lim s - lienardPrimitive f (x_lim s))) (x'_lim t) t := by
      have hd := intervalIntegral.integral_hasDerivAt_right (hp_cont.intervalIntegrable 0 t)
        (hp_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hp_cont.continuousAt
      simpa using hd.const_add (x_lim 0)
    exact hftc.hasDerivWithinAt.congr (fun s hs ↦ hx_int_eq s hs) (hx_int_eq t ht)
  have hu_lim_deriv : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      HasDerivWithinAt u_lim (e t - g (x_lim t) - (n : ℝ) ^ 2 * x_lim t)
        (Icc 0 (2 * Real.pi)) t := by
    intro t ht
    have hq_cont : Continuous (fun s ↦ e s - g (x_lim s) - (n : ℝ) ^ 2 * x_lim s) :=
      (he.sub (hg.comp hx_lim_cont)).sub (continuous_const.mul hx_lim_cont)
    have hftc : HasDerivAt (fun r ↦ u_lim 0 + ∫ s in (0 : ℝ)..r,
        (e s - g (x_lim s) - (n : ℝ) ^ 2 * x_lim s))
        (e t - g (x_lim t) - (n : ℝ) ^ 2 * x_lim t) t := by
      have hd := intervalIntegral.integral_hasDerivAt_right (hq_cont.intervalIntegrable 0 t)
        (hq_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hq_cont.continuousAt
      simpa using hd.const_add (u_lim 0)
    exact hftc.hasDerivWithinAt.congr (fun s hs ↦ hu_int_eq s hs) (hu_int_eq t ht)
  have hx'_lim_deriv : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      HasDerivWithinAt x'_lim
        (-f (x_lim t) * x'_lim t - g (x_lim t) - (n : ℝ) ^ 2 * x_lim t + e t)
        (Icc 0 (2 * Real.pi)) t := by
    intro t ht
    have hF_deriv : HasDerivWithinAt (fun s ↦ lienardPrimitive f (x_lim s))
        (f (x_lim t) * x'_lim t) (Icc 0 (2 * Real.pi)) t :=
      (hasDerivAt_lienardPrimitive hf (x_lim t)).comp_hasDerivWithinAt t (hx_lim_deriv t ht)
    convert (hu_lim_deriv t ht).sub hF_deriv using 1; ring
  refine ⟨ψ, hψ_mono, x_lim, x'_lim, hx_lim_deriv, hx'_lim_deriv, fun t ht ↦ ?_⟩
  have hlim_x' : Tendsto (fun j ↦ x' (ψ j) t) atTop (𝓝 (x'_lim t)) := by
    have heq : (fun j ↦ x' (ψ j) t) =
        fun j ↦ u (ψ j) t - lienardPrimitive f (x (ψ j) t) :=
      funext fun j ↦ by dsimp only [u]; ring
    rw [heq]
    exact (hlim_u t ht).sub
      (((continuous_lienardPrimitive hf).tendsto (x_lim t)).comp (hlim_x t ht))
  exact (hlim_x t ht).prodMk_nhds hlim_x'

/-! ### 3. Discrete-Period and Continuous-Time Trajectory Divergence -/

private lemma resonantLyapunov_strictMono_int {f g e x : ℝ → ℝ} {n : ℕ}
    {F_min F_max g_min g_max δ : ℝ} (hn : 1 ≤ n)
    (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (he_per : Function.Periodic e (2 * Real.pi))
    (hx : IsResonantOscillatorSol f g n e x)
    (hF : ∀ z, F_min ≤ lienardPrimitive f z ∧ lienardPrimitive f z ≤ F_max)
    (hg_bnd : ∀ z, g_min ≤ g z ∧ g z ≤ g_max)
    (hstrict : F_min < F_max ∨ g_min < g_max)
    (hamp : 2 * (n : ℝ) * (F_max - F_min) + 2 * (g_max - g_min) ≤ fourierAmp e n)
    (hδ : ∀ θ : ℝ, fourierCosCoeff e n * Real.cos θ + fourierSinCoeff e n * Real.sin θ =
      fourierAmp e n * Real.cos (θ - δ)) :
    StrictMono (fun k : ℤ ↦
      resonantLyapunov f n δ (x (2 * Real.pi * (k : ℝ)), deriv x (2 * Real.pi * (k : ℝ)))) := by
  refine strictMono_int_of_lt_succ fun k ↦ ?_
  have hsh := hx.shift he_per k
  have hder : ∀ t, deriv (fun s ↦ x (s + 2 * Real.pi * (k : ℝ))) t =
      deriv x (t + 2 * Real.pi * (k : ℝ)) := fun t ↦ by
    have hd := (hx.1 (t + 2 * Real.pi * (k : ℝ))).comp t
      ((hasDerivAt_id t).add_const (2 * Real.pi * (k : ℝ)))
    rw [mul_one] at hd; exact hd.deriv
  have hinc := resonantLyapunov_strict_inc_Icc hn hf hg he hF hg_bnd hstrict hamp hδ
    (fun t _ ↦ (hsh.1 t).hasDerivWithinAt) (fun t _ ↦ (hsh.2 t).hasDerivWithinAt)
  simp only [hder, zero_add] at hinc
  have hrew : 2 * Real.pi + 2 * Real.pi * (k : ℝ) = 2 * Real.pi * ((k + 1 : ℤ) : ℝ) := by
    push_cast; ring
  rwa [hrew] at hinc

private lemma not_bdd_along_monotone_int {f g e x : ℝ → ℝ} {n : ℕ}
    {F_min F_max g_min g_max M : ℝ} (hn : 1 ≤ n)
    (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (he_per : Function.Periodic e (2 * Real.pi))
    (hx : IsResonantOscillatorSol f g n e x)
    (hF : ∀ z, F_min ≤ lienardPrimitive f z ∧ lienardPrimitive f z ≤ F_max)
    (hg_bnd : ∀ z, g_min ≤ g z ∧ g z ≤ g_max)
    (hstrict : F_min < F_max ∨ g_min < g_max)
    (hamp : 2 * (n : ℝ) * (F_max - F_min) + 2 * (g_max - g_min) ≤ fourierAmp e n)
    {seq : ℕ → ℤ} (hseq : StrictMono seq ∨ StrictAnti seq)
    (hbdd : ∀ j, x (2 * Real.pi * (seq j : ℝ)) ^ 2 +
      deriv x (2 * Real.pi * (seq j : ℝ)) ^ 2 ≤ M) : False := by
  obtain ⟨δ, -, hδ_raw⟩ := exists_phase_cos_eq (fourierCosCoeff e n) (fourierSinCoeff e n)
  have hδ : ∀ θ : ℝ, fourierCosCoeff e n * Real.cos θ + fourierSinCoeff e n * Real.sin θ =
      fourierAmp e n * Real.cos (θ - δ) := fun θ ↦ by simpa [fourierAmp_apply] using hδ_raw θ
  have hV_mono := resonantLyapunov_strictMono_int hn hf hg he he_per hx hF hg_bnd hstrict hamp hδ
  have hF_abs : ∀ z, |lienardPrimitive f z| ≤ max |F_min| |F_max| := fun z ↦
    abs_le.mpr ⟨by linarith [(hF z).1, neg_abs_le F_min, le_max_left |F_min| |F_max|],
      by linarith [(hF z).2, le_abs_self F_max, le_max_right |F_min| |F_max|]⟩
  have hg_abs : ∀ z, |g z| ≤ max |g_min| |g_max| := fun z ↦
    abs_le.mpr ⟨by linarith [(hg_bnd z).1, neg_abs_le g_min, le_max_left |g_min| |g_max|],
      by linarith [(hg_bnd z).2, le_abs_self g_max, le_max_right |g_min| |g_max|]⟩
  let y : ℕ → ℝ → ℝ := fun j t ↦ x (t + 2 * Real.pi * (seq j : ℝ))
  let y' : ℕ → ℝ → ℝ := fun j t ↦ deriv x (t + 2 * Real.pi * (seq j : ℝ))
  have hy_deriv : ∀ j, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      HasDerivWithinAt (y j) (y' j t) (Icc 0 (2 * Real.pi)) t := fun j t _ ↦ by
    have hd := (hx.1 (t + 2 * Real.pi * (seq j : ℝ))).comp t
      ((hasDerivAt_id t).add_const (2 * Real.pi * (seq j : ℝ)))
    rw [mul_one] at hd; exact hd.hasDerivWithinAt
  have hy'_deriv : ∀ j, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      HasDerivWithinAt (y' j) (-f (y j t) * y' j t - g (y j t) - (n : ℝ) ^ 2 * y j t + e t)
        (Icc 0 (2 * Real.pi)) t := fun j t _ ↦ by
    have hper : e (t + 2 * Real.pi * (seq j : ℝ)) = e t := by
      simpa [mul_comm] using he_per.int_mul (seq j) t
    have hd := (hx.2 (t + 2 * Real.pi * (seq j : ℝ))).comp t
      ((hasDerivAt_id t).add_const (2 * Real.pi * (seq j : ℝ)))
    rw [mul_one, hper] at hd; exact hd.hasDerivWithinAt
  have hinit : ∀ j, y j 0 ^ 2 + y' j 0 ^ 2 ≤ M := fun j ↦ by
    simpa [y, y', zero_add] using hbdd j
  obtain ⟨ψ, hψ_mono, x_lim, x'_lim, hx_lim, hx'_lim, hconv⟩ :=
    exists_subseq_sol_Icc_of_bdd hn hf hg he hF_abs hg_abs hy_deriv hy'_deriv hinit
  have hV_cont := continuous_resonantLyapunov hf n δ
  have hV0 : Tendsto (fun j ↦ resonantLyapunov f n δ (y (ψ j) 0, y' (ψ j) 0)) atTop
      (𝓝 (resonantLyapunov f n δ (x_lim 0, x'_lim 0))) :=
    (hV_cont.tendsto _).comp (hconv 0 ⟨le_rfl, le_of_lt Real.two_pi_pos⟩)
  have hV2pi : Tendsto (fun j ↦ resonantLyapunov f n δ
      (y (ψ j) (2 * Real.pi), y' (ψ j) (2 * Real.pi))) atTop
      (𝓝 (resonantLyapunov f n δ (x_lim (2 * Real.pi), x'_lim (2 * Real.pi)))) :=
    (hV_cont.tendsto _).comp (hconv (2 * Real.pi) ⟨le_of_lt Real.two_pi_pos, le_rfl⟩)
  have hle_lim : resonantLyapunov f n δ (x_lim (2 * Real.pi), x'_lim (2 * Real.pi)) ≤
      resonantLyapunov f n δ (x_lim 0, x'_lim 0) := by
    rcases hseq with hmono | hanti
    · have hle_seq : ∀ j, resonantLyapunov f n δ (y (ψ j) (2 * Real.pi), y' (ψ j) (2 * Real.pi)) ≤
          resonantLyapunov f n δ (y (ψ (j + 1)) 0, y' (ψ (j + 1)) 0) := fun j ↦ by
        have hk : seq (ψ j) + 1 ≤ seq (ψ (j + 1)) :=
          Int.add_one_le_iff.mpr (hmono (hψ_mono (Nat.lt_succ_self j)))
        have hstep := hV_mono.monotone hk
        have hrew : 2 * Real.pi + 2 * Real.pi * (seq (ψ j) : ℝ) =
            2 * Real.pi * ((seq (ψ j) + 1 : ℤ) : ℝ) := by push_cast; ring
        simpa [y, y', zero_add, hrew] using hstep
      exact le_of_tendsto_of_tendsto hV2pi (hV0.comp (tendsto_add_atTop_nat 1))
        (Eventually.of_forall hle_seq)
    · have hle_seq : ∀ j, resonantLyapunov f n δ
          (y (ψ (j + 1)) (2 * Real.pi), y' (ψ (j + 1)) (2 * Real.pi)) ≤
          resonantLyapunov f n δ (y (ψ j) 0, y' (ψ j) 0) := fun j ↦ by
        have hk : seq (ψ (j + 1)) + 1 ≤ seq (ψ j) :=
          Int.add_one_le_iff.mpr (hanti (hψ_mono (Nat.lt_succ_self j)))
        have hstep := hV_mono.monotone hk
        have hrew : 2 * Real.pi + 2 * Real.pi * (seq (ψ (j + 1)) : ℝ) =
            2 * Real.pi * ((seq (ψ (j + 1)) + 1 : ℤ) : ℝ) := by push_cast; ring
        simpa [y, y', zero_add, hrew] using hstep
      exact le_of_tendsto_of_tendsto (hV2pi.comp (tendsto_add_atTop_nat 1)) hV0
        (Eventually.of_forall hle_seq)
  have hlt := resonantLyapunov_strict_inc_Icc hn hf hg he hF hg_bnd hstrict hamp hδ hx_lim hx'_lim
  linarith

/-- Forward discrete-period divergence: under the resonant threshold inequality, every global
classical solution satisfies `x(2π k)^2 + x'(2π k)^2 → +∞` as `k → +∞`. -/
theorem tendsto_sq_add_deriv_sq_nat_mul_two_pi_atTop {f g e x : ℝ → ℝ} {n : ℕ}
    {F_min F_max g_min g_max : ℝ} (hn : 1 ≤ n)
    (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (he_per : Function.Periodic e (2 * Real.pi))
    (hx : IsResonantOscillatorSol f g n e x)
    (hF : ∀ z, F_min ≤ lienardPrimitive f z ∧ lienardPrimitive f z ≤ F_max)
    (hg_bnd : ∀ z, g_min ≤ g z ∧ g z ≤ g_max)
    (hstrict : F_min < F_max ∨ g_min < g_max)
    (hamp : 2 * (n : ℝ) * (F_max - F_min) + 2 * (g_max - g_min) ≤ fourierAmp e n) :
    Tendsto (fun k : ℕ ↦
      x (2 * Real.pi * (k : ℝ)) ^ 2 + deriv x (2 * Real.pi * (k : ℝ)) ^ 2) atTop atTop := by
  by_contra hnot
  rw [Filter.tendsto_atTop_atTop] at hnot
  push Not at hnot
  obtain ⟨M, hM⟩ := hnot
  have hfreq : ∃ᶠ k : ℕ in atTop,
      x (2 * Real.pi * (k : ℝ)) ^ 2 + deriv x (2 * Real.pi * (k : ℝ)) ^ 2 ≤ M := by
    rw [Filter.frequently_atTop]
    intro N; obtain ⟨k, hkN, hkM⟩ := hM N; exact ⟨k, hkN, le_of_lt hkM⟩
  obtain ⟨φ, hφ_mono, hφ_bdd⟩ := Filter.extraction_of_frequently_atTop hfreq
  exact not_bdd_along_monotone_int hn hf hg he he_per hx hF hg_bnd hstrict hamp
    (seq := fun j ↦ (φ j : ℤ))
    (Or.inl (fun i j hij ↦ by dsimp only; exact_mod_cast hφ_mono hij))
    (fun j ↦ by simpa using hφ_bdd j)

/-- Backward discrete-period divergence: under the resonant threshold inequality, every global
classical solution satisfies `x(-2π k)^2 + x'(-2π k)^2 → +∞` as `k → +∞`. -/
theorem tendsto_sq_add_deriv_sq_neg_nat_mul_two_pi_atTop {f g e x : ℝ → ℝ} {n : ℕ}
    {F_min F_max g_min g_max : ℝ} (hn : 1 ≤ n)
    (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (he_per : Function.Periodic e (2 * Real.pi))
    (hx : IsResonantOscillatorSol f g n e x)
    (hF : ∀ z, F_min ≤ lienardPrimitive f z ∧ lienardPrimitive f z ≤ F_max)
    (hg_bnd : ∀ z, g_min ≤ g z ∧ g z ≤ g_max)
    (hstrict : F_min < F_max ∨ g_min < g_max)
    (hamp : 2 * (n : ℝ) * (F_max - F_min) + 2 * (g_max - g_min) ≤ fourierAmp e n) :
    Tendsto (fun k : ℕ ↦
      x (-(2 * Real.pi * (k : ℝ))) ^ 2 + deriv x (-(2 * Real.pi * (k : ℝ))) ^ 2) atTop atTop := by
  by_contra hnot
  rw [Filter.tendsto_atTop_atTop] at hnot
  push Not at hnot
  obtain ⟨M, hM⟩ := hnot
  have hfreq : ∃ᶠ k : ℕ in atTop,
      x (-(2 * Real.pi * (k : ℝ))) ^ 2 + deriv x (-(2 * Real.pi * (k : ℝ))) ^ 2 ≤ M := by
    rw [Filter.frequently_atTop]
    intro N; obtain ⟨k, hkN, hkM⟩ := hM N; exact ⟨k, hkN, le_of_lt hkM⟩
  obtain ⟨φ, hφ_mono, hφ_bdd⟩ := Filter.extraction_of_frequently_atTop hfreq
  refine not_bdd_along_monotone_int (M := M) hn hf hg he he_per hx hF hg_bnd hstrict hamp
    (seq := fun j ↦ -(φ j : ℤ))
    (Or.inr (fun i j hij ↦ by
      dsimp only
      have : (φ i : ℤ) < (φ j : ℤ) := by exact_mod_cast hφ_mono hij
      omega))
    (fun j ↦ ?_)
  simpa [mul_neg] using hφ_bdd j

/-- Two-sided integer-period divergence: under the resonant threshold inequality, every global
classical solution satisfies `x(2π k)^2 + x'(2π k)^2 → +∞` as `k → +∞` and as `k → -∞`. -/
theorem tendsto_sq_add_deriv_sq_int_mul_two_pi {f g e x : ℝ → ℝ} {n : ℕ}
    {F_min F_max g_min g_max : ℝ} (hn : 1 ≤ n)
    (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (he_per : Function.Periodic e (2 * Real.pi))
    (hx : IsResonantOscillatorSol f g n e x)
    (hF : ∀ z, F_min ≤ lienardPrimitive f z ∧ lienardPrimitive f z ≤ F_max)
    (hg_bnd : ∀ z, g_min ≤ g z ∧ g z ≤ g_max)
    (hstrict : F_min < F_max ∨ g_min < g_max)
    (hamp : 2 * (n : ℝ) * (F_max - F_min) + 2 * (g_max - g_min) ≤ fourierAmp e n) :
    Tendsto (fun k : ℤ ↦
        x (2 * Real.pi * (k : ℝ)) ^ 2 + deriv x (2 * Real.pi * (k : ℝ)) ^ 2) atTop atTop ∧
      Tendsto (fun k : ℤ ↦
        x (2 * Real.pi * (k : ℝ)) ^ 2 + deriv x (2 * Real.pi * (k : ℝ)) ^ 2) atBot atTop := by
  have hpos := tendsto_sq_add_deriv_sq_nat_mul_two_pi_atTop hn hf hg he he_per hx hF hg_bnd
    hstrict hamp
  have hneg := tendsto_sq_add_deriv_sq_neg_nat_mul_two_pi_atTop hn hf hg he he_per hx hF hg_bnd
    hstrict hamp
  refine ⟨?_, ?_⟩
  · rw [Filter.tendsto_atTop_atTop] at hpos ⊢
    intro b; obtain ⟨N, hN⟩ := hpos b
    refine ⟨(N : ℤ), fun k hk ↦ ?_⟩
    have hk0 : 0 ≤ k := le_trans (Int.natCast_nonneg N) hk
    have hle : N ≤ k.toNat := by omega
    have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0
    simpa [hcast] using hN k.toNat hle
  · rw [Filter.tendsto_atTop_atTop] at hneg
    rw [Filter.tendsto_atBot_atTop]
    intro b; obtain ⟨N, hN⟩ := hneg b
    refine ⟨-(N : ℤ), fun k hk ↦ ?_⟩
    have hk0 : 0 ≤ -k := by omega
    have hle : N ≤ (-k).toNat := by omega
    have hcast : -(((-k).toNat : ℕ) : ℝ) = (k : ℝ) := by
      have h1 : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg hk0
      have h2 : (((-k).toNat : ℕ) : ℝ) = -(k : ℝ) := by exact_mod_cast h1
      linarith
    simpa [← mul_neg, hcast] using hN (-k).toNat hle

/-- Helper bounding `|e t|` globally on `ℝ` for a continuous `2π`-periodic function `e`. -/
private lemma exists_global_bound_of_periodic {e : ℝ → ℝ} (he : Continuous e)
    (he_per : Function.Periodic e (2 * Real.pi)) : ∃ M_e ≥ 0, ∀ t : ℝ, |e t| ≤ M_e := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (he.continuousOn (s := Icc (0 : ℝ) (2 * Real.pi)))
  refine ⟨max M₀ 0, le_max_right _ _, fun t ↦ ?_⟩
  let k : ℤ := ⌊t / (2 * Real.pi)⌋
  let s : ℝ := t - 2 * Real.pi * (k : ℝ)
  have hs_mem : s ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    have h1 := (mul_le_mul_iff_left₀ Real.two_pi_pos).mpr (Int.floor_le (t / (2 * Real.pi)))
    have h2 := (mul_lt_mul_iff_left₀ Real.two_pi_pos).mpr (Int.lt_floor_add_one (t / (2 * Real.pi)))
    rw [div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)] at h1 h2
    dsimp only [s, k]; exact ⟨by linarith, by linarith⟩
  have hper : e t = e s := by
    have hrew : t = s + (k : ℝ) * (2 * Real.pi) := by dsimp only [s]; ring
    rw [hrew]; exact he_per.int_mul k s
  rw [hper]
  exact le_trans (by simpa using hM₀ s hs_mem) (le_max_left _ _)

/-- Linear comparison between phase-space norm squared at `2π ⌊t / (2π)⌋` and at `t`. -/
private lemma floor_period_sq_le_linear {f g e x : ℝ → ℝ} {n : ℕ}
    {F_min F_max g_min g_max : ℝ} (hn : 1 ≤ n)
    (hf : Continuous f) (he : Continuous e) (he_per : Function.Periodic e (2 * Real.pi))
    (hx : IsResonantOscillatorSol f g n e x)
    (hF : ∀ z, F_min ≤ lienardPrimitive f z ∧ lienardPrimitive f z ≤ F_max)
    (hg_bnd : ∀ z, g_min ≤ g z ∧ g z ≤ g_max) :
    ∃ C₁ > 0, ∃ C₂ : ℝ, ∀ t : ℝ,
      let k : ℤ := ⌊t / (2 * Real.pi)⌋
      x (2 * Real.pi * (k : ℝ)) ^ 2 + deriv x (2 * Real.pi * (k : ℝ)) ^ 2 ≤
        C₁ * (x t ^ 2 + deriv x t ^ 2) + C₂ := by
  obtain ⟨M_e, hMe0, hMe⟩ := exists_global_bound_of_periodic he he_per
  let M_F : ℝ := max |F_min| |F_max|
  let M_g : ℝ := max |g_min| |g_max|
  have hF_abs : ∀ z, |lienardPrimitive f z| ≤ M_F := fun z ↦
    abs_le.mpr ⟨by linarith [(hF z).1, neg_abs_le F_min, le_max_left |F_min| |F_max|],
      by linarith [(hF z).2, le_abs_self F_max, le_max_right |F_min| |F_max|]⟩
  have hg_abs : ∀ z, |g z| ≤ M_g := fun z ↦
    abs_le.mpr ⟨by linarith [(hg_bnd z).1, neg_abs_le g_min, le_max_left |g_min| |g_max|],
      by linarith [(hg_bnd z).2, le_abs_self g_max, le_max_right |g_min| |g_max|]⟩
  let C₁ : ℝ := 4 * ((n : ℝ) ^ 2 + 1) * Real.exp (2 * Real.pi)
  let C₂ : ℝ := 4 * (M_F ^ 2 + ((n : ℝ) ^ 2 * M_F ^ 2 + (M_g + M_e) ^ 2) / 2) *
    Real.exp (2 * Real.pi) + 2 * M_F ^ 2
  refine ⟨C₁, by positivity, C₂, fun t ↦ ?_⟩
  let k : ℤ := ⌊t / (2 * Real.pi)⌋
  have h1 := (mul_le_mul_iff_left₀ Real.two_pi_pos).mpr (Int.floor_le (t / (2 * Real.pi)))
  have h2 := (mul_lt_mul_iff_left₀ Real.two_pi_pos).mpr (Int.lt_floor_add_one (t / (2 * Real.pi)))
  rw [div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)] at h1 h2
  let a : ℝ := 2 * Real.pi * (k : ℝ)
  let b : ℝ := 2 * Real.pi * ((k : ℝ) + 1)
  have ha_le : a ≤ t := by dsimp only [a, k]; linarith
  have ht_mem : t ∈ Icc a b := ⟨ha_le, le_of_lt (by dsimp only [b, k]; linarith)⟩
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, by dsimp only [a, b]; linarith [Real.two_pi_pos]⟩
  have hgron := lienardEnergy_bound_Icc hn hf ht_mem ha_mem
    (fun s _ ↦ (hx.1 s).hasDerivWithinAt) (fun s _ ↦ (hx.2 s).hasDerivWithinAt)
    (fun s _ ↦ hF_abs (x s)) (fun s _ ↦ hg_abs (x s)) (fun s _ ↦ hMe s)
  have habs_le : |a - t| ≤ 2 * Real.pi := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha_le)]
    dsimp only [a, k]; linarith
  have hexp_le : Real.exp |a - t| ≤ Real.exp (2 * Real.pi) := Real.exp_le_exp.mpr habs_le
  have hnonneg : 0 ≤ ((n : ℝ) ^ 2 + 1) * (x t ^ 2 + deriv x t ^ 2) + M_F ^ 2 +
      ((n : ℝ) ^ 2 * M_F ^ 2 + (M_g + M_e) ^ 2) / 2 := by positivity
  have hstep := mul_le_mul_of_nonneg_left hexp_le (by positivity :
    0 ≤ 4 * (((n : ℝ) ^ 2 + 1) * (x t ^ 2 + deriv x t ^ 2) + M_F ^ 2 +
      ((n : ℝ) ^ 2 * M_F ^ 2 + (M_g + M_e) ^ 2) / 2))
  dsimp only [k, a, C₁, C₂] at hgron hstep ⊢
  linarith

/-- **Forward continuous-time trajectory divergence**: for `1 ≤ n`, continuous `f, g, e` with `e`
`2π`-periodic, bounded `F = lienardPrimitive f` and `g` (at least one nondegenerate interval)
satisfying `2 n (F_max - F_min) + 2 (g_max - g_min) ≤ fourierAmp e n`, every global classical
solution satisfies `x(t)^2 + x'(t)^2 → +∞` as `t → +∞`. -/
theorem tendsto_sq_add_deriv_sq_atTop_of_resonant {f g e x : ℝ → ℝ} {n : ℕ}
    {F_min F_max g_min g_max : ℝ} (hn : 1 ≤ n)
    (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (he_per : Function.Periodic e (2 * Real.pi))
    (hx : IsResonantOscillatorSol f g n e x)
    (hF : ∀ z, F_min ≤ lienardPrimitive f z ∧ lienardPrimitive f z ≤ F_max)
    (hg_bnd : ∀ z, g_min ≤ g z ∧ g z ≤ g_max)
    (hstrict : F_min < F_max ∨ g_min < g_max)
    (hamp : 2 * (n : ℝ) * (F_max - F_min) + 2 * (g_max - g_min) ≤ fourierAmp e n) :
    Tendsto (fun t : ℝ ↦ x t ^ 2 + deriv x t ^ 2) atTop atTop := by
  have hdisc := (tendsto_sq_add_deriv_sq_int_mul_two_pi hn hf hg he he_per hx hF hg_bnd
    hstrict hamp).1
  obtain ⟨C₁, hC₁, C₂, hlin⟩ := floor_period_sq_le_linear hn hf he he_per hx hF hg_bnd
  rw [Filter.tendsto_atTop_atTop] at hdisc ⊢
  intro b
  obtain ⟨K, hK⟩ := hdisc (C₁ * b + C₂)
  refine ⟨2 * Real.pi * (K : ℝ), fun t ht ↦ ?_⟩
  have hk_ge : K ≤ ⌊t / (2 * Real.pi)⌋ := by
    rw [Int.le_floor]
    exact (le_div_iff₀ Real.two_pi_pos).mpr (by linarith)
  have hbound := hlin t
  have hlarge := hK ⌊t / (2 * Real.pi)⌋ hk_ge
  nlinarith

/-- **Backward continuous-time trajectory divergence**: under the same hypotheses as
`PaperLib.ODE.tendsto_sq_add_deriv_sq_atTop_of_resonant`, every global classical solution satisfies
`x(t)^2 + x'(t)^2 → +∞` as `t → -∞`. -/
theorem tendsto_sq_add_deriv_sq_atBot_of_resonant {f g e x : ℝ → ℝ} {n : ℕ}
    {F_min F_max g_min g_max : ℝ} (hn : 1 ≤ n)
    (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (he_per : Function.Periodic e (2 * Real.pi))
    (hx : IsResonantOscillatorSol f g n e x)
    (hF : ∀ z, F_min ≤ lienardPrimitive f z ∧ lienardPrimitive f z ≤ F_max)
    (hg_bnd : ∀ z, g_min ≤ g z ∧ g z ≤ g_max)
    (hstrict : F_min < F_max ∨ g_min < g_max)
    (hamp : 2 * (n : ℝ) * (F_max - F_min) + 2 * (g_max - g_min) ≤ fourierAmp e n) :
    Tendsto (fun t : ℝ ↦ x t ^ 2 + deriv x t ^ 2) atBot atTop := by
  have hdisc := (tendsto_sq_add_deriv_sq_int_mul_two_pi hn hf hg he he_per hx hF hg_bnd
    hstrict hamp).2
  obtain ⟨C₁, hC₁, C₂, hlin⟩ := floor_period_sq_le_linear hn hf he he_per hx hF hg_bnd
  rw [Filter.tendsto_atBot_atTop] at hdisc ⊢
  intro b
  obtain ⟨K, hK⟩ := hdisc (C₁ * b + C₂)
  refine ⟨2 * Real.pi * (K : ℝ), fun t ht ↦ ?_⟩
  have hk_le : ⌊t / (2 * Real.pi)⌋ ≤ K := by
    have hdiv : t / (2 * Real.pi) ≤ (K : ℝ) := (div_le_iff₀ Real.two_pi_pos).mpr (by linarith)
    exact Int.floor_le_iff.mpr (by linarith)
  have hbound := hlin t
  have hlarge := hK ⌊t / (2 * Real.pi)⌋ hk_le
  nlinarith

/-- **Two-sided continuous-time trajectory divergence**: under the resonant threshold inequality,
every global classical solution diverges in phase space both as `t → +∞` and as `t → -∞`. -/
theorem tendsto_sq_add_deriv_sq_atTop_and_atBot_of_resonant {f g e x : ℝ → ℝ} {n : ℕ}
    {F_min F_max g_min g_max : ℝ} (hn : 1 ≤ n)
    (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (he_per : Function.Periodic e (2 * Real.pi))
    (hx : IsResonantOscillatorSol f g n e x)
    (hF : ∀ z, F_min ≤ lienardPrimitive f z ∧ lienardPrimitive f z ≤ F_max)
    (hg_bnd : ∀ z, g_min ≤ g z ∧ g z ≤ g_max)
    (hstrict : F_min < F_max ∨ g_min < g_max)
    (hamp : 2 * (n : ℝ) * (F_max - F_min) + 2 * (g_max - g_min) ≤ fourierAmp e n) :
    Tendsto (fun t : ℝ ↦ x t ^ 2 + deriv x t ^ 2) atTop atTop ∧
      Tendsto (fun t : ℝ ↦ x t ^ 2 + deriv x t ^ 2) atBot atTop :=
  ⟨tendsto_sq_add_deriv_sq_atTop_of_resonant hn hf hg he he_per hx hF hg_bnd hstrict hamp,
   tendsto_sq_add_deriv_sq_atBot_of_resonant hn hf hg he he_per hx hF hg_bnd hstrict hamp⟩

/-- **Cocompact trajectory divergence**: `x(t)^2 + x'(t)^2 → +∞` along `cocompact ℝ`. -/
theorem tendsto_sq_add_deriv_sq_cocompact_of_resonant {f g e x : ℝ → ℝ} {n : ℕ}
    {F_min F_max g_min g_max : ℝ} (hn : 1 ≤ n)
    (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (he_per : Function.Periodic e (2 * Real.pi))
    (hx : IsResonantOscillatorSol f g n e x)
    (hF : ∀ z, F_min ≤ lienardPrimitive f z ∧ lienardPrimitive f z ≤ F_max)
    (hg_bnd : ∀ z, g_min ≤ g z ∧ g z ≤ g_max)
    (hstrict : F_min < F_max ∨ g_min < g_max)
    (hamp : 2 * (n : ℝ) * (F_max - F_min) + 2 * (g_max - g_min) ≤ fourierAmp e n) :
    Tendsto (fun t : ℝ ↦ x t ^ 2 + deriv x t ^ 2) (cocompact ℝ) atTop := by
  rw [cocompact_eq_atBot_atTop]
  exact Filter.Tendsto.sup
    (tendsto_sq_add_deriv_sq_atBot_of_resonant hn hf hg he he_per hx hF hg_bnd hstrict hamp)
    (tendsto_sq_add_deriv_sq_atTop_of_resonant hn hf hg he he_per hx hF hg_bnd hstrict hamp)

/-! ### 4. Globally Lipschitz Liénard Well-Posedness, Poincaré Map, and Witness -/

/-- First-order Liénard vector field on `ℝ × ℝ` in coordinates `(x, y)` where `y = x' + F(x)`:
`L(t, (x, y)) = (y - F(x), e(t) - g(x) - n^2 x)`. -/
@[expose]
noncomputable def lienardField (f g : ℝ → ℝ) (n : ℕ) (e : ℝ → ℝ) (t : ℝ) (ξ : ℝ × ℝ) : ℝ × ℝ :=
  (ξ.2 - lienardPrimitive f ξ.1, e t - g ξ.1 - (n : ℝ) ^ 2 * ξ.1)

/-- Explicit defining formula for `PaperLib.ODE.lienardField`. -/
theorem lienardField_def (f g : ℝ → ℝ) (n : ℕ) (e : ℝ → ℝ) :
    lienardField f g n e = fun t ξ ↦
      (ξ.2 - lienardPrimitive f ξ.1, e t - g ξ.1 - (n : ℝ) ^ 2 * ξ.1) := rfl

@[simp, grind =]
theorem lienardField_apply (f g : ℝ → ℝ) (n : ℕ) (e : ℝ → ℝ) (t : ℝ) (ξ : ℝ × ℝ) :
    lienardField f g n e t ξ =
      (ξ.2 - lienardPrimitive f ξ.1, e t - g ξ.1 - (n : ℝ) ^ 2 * ξ.1) := rfl

private lemma continuous_uncurry_lienardField {f g e : ℝ → ℝ} {n : ℕ}
    (hf : Continuous f) (hg : Continuous g) (he : Continuous e) :
    Continuous (Function.uncurry (lienardField f g n e)) := by
  have h1 : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ p.2.2 - lienardPrimitive f p.2.1) :=
    (continuous_snd.comp continuous_snd).sub
      ((continuous_lienardPrimitive hf).comp (continuous_fst.comp continuous_snd))
  have h2 : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ e p.1 - g p.2.1 - (n : ℝ) ^ 2 * p.2.1) :=
    ((he.comp continuous_fst).sub (hg.comp (continuous_fst.comp continuous_snd))).sub
      (continuous_const.mul (continuous_fst.comp continuous_snd))
  exact h1.prodMk h2

private lemma lienardField_lipschitz {f g e : ℝ → ℝ} {n : ℕ} {K_F K_g : ℝ}
    (hK_F : 0 ≤ K_F) (hK_g : 0 ≤ K_g)
    (hF_lip : ∀ x₁ x₂, |lienardPrimitive f x₁ - lienardPrimitive f x₂| ≤ K_F * |x₁ - x₂|)
    (hg_lip : ∀ x₁ x₂, |g x₁ - g x₂| ≤ K_g * |x₁ - x₂|) (t : ℝ) (ξ₁ ξ₂ : ℝ × ℝ) :
    ‖lienardField f g n e t ξ₁ - lienardField f g n e t ξ₂‖ ≤
      (1 + K_F + K_g + (n : ℝ) ^ 2) * ‖ξ₁ - ξ₂‖ := by
  have h1 : |ξ₁.1 - ξ₂.1| ≤ ‖ξ₁ - ξ₂‖ := by
    rw [Prod.norm_def]; exact le_max_left _ _
  have h2 : |ξ₁.2 - ξ₂.2| ≤ ‖ξ₁ - ξ₂‖ := by
    rw [Prod.norm_def]; exact le_max_right _ _
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, lienardField_apply, lienardField_apply,
    Real.norm_eq_abs, Real.norm_eq_abs]
  apply max_le
  · have ha : |(ξ₁.2 - lienardPrimitive f ξ₁.1) - (ξ₂.2 - lienardPrimitive f ξ₂.1)| ≤
        |ξ₁.2 - ξ₂.2| + |lienardPrimitive f ξ₁.1 - lienardPrimitive f ξ₂.1| := by
      have : (ξ₁.2 - lienardPrimitive f ξ₁.1) - (ξ₂.2 - lienardPrimitive f ξ₂.1) =
          (ξ₁.2 - ξ₂.2) - (lienardPrimitive f ξ₁.1 - lienardPrimitive f ξ₂.1) := by ring
      rw [this]; exact abs_sub _ _
    have hb := hF_lip ξ₁.1 ξ₂.1
    have hc : K_F * |ξ₁.1 - ξ₂.1| ≤ K_F * ‖ξ₁ - ξ₂‖ := mul_le_mul_of_nonneg_left h1 hK_F
    nlinarith [norm_nonneg (ξ₁ - ξ₂)]
  · have ha : |(e t - g ξ₁.1 - (n : ℝ) ^ 2 * ξ₁.1) - (e t - g ξ₂.1 - (n : ℝ) ^ 2 * ξ₂.1)| ≤
        |g ξ₁.1 - g ξ₂.1| + (n : ℝ) ^ 2 * |ξ₁.1 - ξ₂.1| := by
      have : (e t - g ξ₁.1 - (n : ℝ) ^ 2 * ξ₁.1) - (e t - g ξ₂.1 - (n : ℝ) ^ 2 * ξ₂.1) =
          -(g ξ₁.1 - g ξ₂.1) - (n : ℝ) ^ 2 * (ξ₁.1 - ξ₂.1) := by ring
      rw [this]
      calc |-(g ξ₁.1 - g ξ₂.1) - (n : ℝ) ^ 2 * (ξ₁.1 - ξ₂.1)|
          ≤ |-(g ξ₁.1 - g ξ₂.1)| + |(n : ℝ) ^ 2 * (ξ₁.1 - ξ₂.1)| := abs_sub _ _
        _ = |g ξ₁.1 - g ξ₂.1| + (n : ℝ) ^ 2 * |ξ₁.1 - ξ₂.1| := by
            rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg (n : ℝ))]
    have hb := hg_lip ξ₁.1 ξ₂.1
    have hc : K_g * |ξ₁.1 - ξ₂.1| ≤ K_g * ‖ξ₁ - ξ₂‖ := mul_le_mul_of_nonneg_left h1 hK_g
    have hd : (n : ℝ) ^ 2 * |ξ₁.1 - ξ₂.1| ≤ (n : ℝ) ^ 2 * ‖ξ₁ - ξ₂‖ :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith [norm_nonneg (ξ₁ - ξ₂)]

/-- **Global well-posedness for globally Lipschitz Liénard oscillators**: if `f, g, e` are
continuous and `F = lienardPrimitive f` and `g` are globally Lipschitz, then every initial state
`(x₀, v₀)` determines a unique global classical solution `x : ℝ → ℝ` with `x 0 = x₀` and
`deriv x 0 = v₀`. -/
theorem exists_unique_isResonantOscillatorSol_of_lipschitz {f g e : ℝ → ℝ} {n : ℕ}
    {K_F K_g : ℝ} (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (hK_F : 0 ≤ K_F) (hK_g : 0 ≤ K_g)
    (hF_lip : ∀ x₁ x₂, |lienardPrimitive f x₁ - lienardPrimitive f x₂| ≤ K_F * |x₁ - x₂|)
    (hg_lip : ∀ x₁ x₂, |g x₁ - g x₂| ≤ K_g * |x₁ - x₂|) (x₀ v₀ : ℝ) :
    ∃! x : ℝ → ℝ, IsResonantOscillatorSol f g n e x ∧ x 0 = x₀ ∧ deriv x 0 = v₀ := by
  have hcont := continuous_uncurry_lienardField (n := n) hf hg he
  have hlip := lienardField_lipschitz (e := e) (n := n) hK_F hK_g hF_lip hg_lip
  let γ : ℝ → ℝ × ℝ := nonautFlowGlobal (lienardField f g n e) 0 (x₀, v₀ + lienardPrimitive f x₀)
  let x : ℝ → ℝ := fun t ↦ (γ t).1
  let x' : ℝ → ℝ := fun t ↦ (γ t).2 - lienardPrimitive f (x t)
  have hγ_deriv : ∀ t, HasDerivAt γ (lienardField f g n e t (γ t)) t :=
    hasDerivAt_nonautFlowGlobal hcont hlip 0 (x₀, v₀ + lienardPrimitive f x₀)
  have hx_deriv : ∀ t, HasDerivAt x (x' t) t := fun t ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hx'_deriv : ∀ t, HasDerivAt x' (-f (x t) * x' t - g (x t) - (n : ℝ) ^ 2 * x t + e t) t := by
    intro t
    have hy : HasDerivAt (fun s ↦ (γ s).2) (e t - g (x t) - (n : ℝ) ^ 2 * x t) t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hF : HasDerivAt (fun s ↦ lienardPrimitive f (x s)) (f (x t) * x' t) t :=
      (hasDerivAt_lienardPrimitive hf (x t)).comp t (hx_deriv t)
    convert hy.sub hF using 1; ring
  have hsol : IsResonantOscillatorSol f g n e x :=
    (isResonantOscillatorSol_iff_exists f g n e x).mpr ⟨x', hx_deriv, hx'_deriv⟩
  have hx0 : x 0 = x₀ := by simp [x, γ]
  have hx'0 : deriv x 0 = v₀ := by
    rw [(hx_deriv 0).deriv]; simp [x', x, γ]
  refine ⟨x, ⟨hsol, hx0, hx'0⟩, ?_⟩
  rintro y ⟨hysol, hy0, hy'0⟩
  let η : ℝ → ℝ × ℝ := fun t ↦ (y t, deriv y t + lienardPrimitive f (y t))
  have hη0 : η 0 = (x₀, v₀ + lienardPrimitive f x₀) := by simp [η, hy0, hy'0]
  have hη_deriv : ∀ t, HasDerivAt η (lienardField f g n e t (η t)) t := fun t ↦ by
    have h1 : HasDerivAt y ((η t).2 - lienardPrimitive f (η t).1) t := by
      convert hysol.1 t using 1; simp [η]
    have h2 : HasDerivAt (fun s ↦ deriv y s + lienardPrimitive f (y s))
        (e t - g (η t).1 - (n : ℝ) ^ 2 * (η t).1) t := by
      convert (hysol.2 t).add (hysol.hasDerivAt_lienardPrimitive_comp hf t) using 1
      simp [η]; ring
    exact h1.prodMk h2
  ext t
  have heq := eq_nonautFlowGlobal_of_hasDerivAt hcont hlip hη0 hη_deriv t
  exact congrArg Prod.fst heq

/-- The period-`2π` Poincaré return map `(x(0), x'(0)) ↦ (x(2π), x'(2π))` for the resonant Liénard
oscillator, defined via `ODE.nonautFlowGlobal` in Liénard coordinates. -/
@[expose]
noncomputable def resonantPoincareMap (f g : ℝ → ℝ) (n : ℕ) (e : ℝ → ℝ) (ξ : ℝ × ℝ) : ℝ × ℝ :=
  let ζ := nonautFlowGlobal (lienardField f g n e) 0 (ξ.1, ξ.2 + lienardPrimitive f ξ.1)
    (2 * Real.pi)
  (ζ.1, ζ.2 - lienardPrimitive f ζ.1)

/-- Explicit defining formula for `PaperLib.ODE.resonantPoincareMap`. -/
theorem resonantPoincareMap_def (f g : ℝ → ℝ) (n : ℕ) (e : ℝ → ℝ) :
    resonantPoincareMap f g n e = fun ξ ↦
      let ζ := nonautFlowGlobal (lienardField f g n e) 0 (ξ.1, ξ.2 + lienardPrimitive f ξ.1)
        (2 * Real.pi)
      (ζ.1, ζ.2 - lienardPrimitive f ζ.1) := rfl

@[simp, grind =]
theorem resonantPoincareMap_apply (f g : ℝ → ℝ) (n : ℕ) (e : ℝ → ℝ) (ξ : ℝ × ℝ) :
    resonantPoincareMap f g n e ξ =
      let ζ := nonautFlowGlobal (lienardField f g n e) 0 (ξ.1, ξ.2 + lienardPrimitive f ξ.1)
        (2 * Real.pi)
      (ζ.1, ζ.2 - lienardPrimitive f ζ.1) := rfl

/-- Continuity of `PaperLib.ODE.resonantPoincareMap` under global Lipschitz bounds on `F` and
`g`. -/
theorem continuous_resonantPoincareMap {f g e : ℝ → ℝ} {n : ℕ} {K_F K_g : ℝ}
    (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (hK_F : 0 ≤ K_F) (hK_g : 0 ≤ K_g)
    (hF_lip : ∀ x₁ x₂, |lienardPrimitive f x₁ - lienardPrimitive f x₂| ≤ K_F * |x₁ - x₂|)
    (hg_lip : ∀ x₁ x₂, |g x₁ - g x₂| ≤ K_g * |x₁ - x₂|) :
    Continuous (resonantPoincareMap f g n e) := by
  have hcont := continuous_uncurry_lienardField (n := n) hf hg he
  have hlip := lienardField_lipschitz (e := e) (n := n) hK_F hK_g hF_lip hg_lip
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt Real.two_pi_pos
  have hflow_cont : Continuous (fun ζ₀ : ℝ × ℝ ↦
      nonautFlowGlobal (lienardField f g n e) 0 ζ₀ (2 * Real.pi)) := by
    let K : ℝ := 1 + K_F + K_g + (n : ℝ) ^ 2
    have hC0 : 0 ≤ Real.exp (K * |2 * Real.pi - 0|) := le_of_lt (Real.exp_pos _)
    refine (LipschitzWith.of_dist_le_mul (K := ⟨Real.exp (K * |2 * Real.pi - 0|), hC0⟩)
      fun ζ₁ ζ₂ ↦ ?_).continuous
    rw [nonautFlowGlobal_eq_nonautFlow ⟨le_rfl, h2pi⟩ ⟨h2pi, le_rfl⟩ hcont.continuousOn
        (fun τ _ ↦ hlip τ) ζ₁,
      nonautFlowGlobal_eq_nonautFlow ⟨le_rfl, h2pi⟩ ⟨h2pi, le_rfl⟩ hcont.continuousOn
        (fun τ _ ↦ hlip τ) ζ₂]
    have hdist := dist_nonautFlow_self_le ⟨le_rfl, h2pi⟩ ⟨h2pi, le_rfl⟩ hcont.continuousOn
      (fun τ _ ↦ hlip τ) ζ₁ ζ₂
    calc dist (nonautFlow (lienardField f g n e) 0 (2 * Real.pi) 0 ζ₁ (2 * Real.pi))
          (nonautFlow (lienardField f g n e) 0 (2 * Real.pi) 0 ζ₂ (2 * Real.pi))
      _ ≤ dist ζ₁ ζ₂ * Real.exp (K * |2 * Real.pi - 0|) := hdist
      _ = ↑(⟨Real.exp (K * |2 * Real.pi - 0|), hC0⟩ : NNReal) * dist ζ₁ ζ₂ := mul_comm _ _
  have hto : Continuous (fun ξ : ℝ × ℝ ↦ (ξ.1, ξ.2 + lienardPrimitive f ξ.1)) :=
    continuous_fst.prodMk
      (continuous_snd.add ((continuous_lienardPrimitive hf).comp continuous_fst))
  have hfrom : Continuous (fun ζ : ℝ × ℝ ↦ (ζ.1, ζ.2 - lienardPrimitive f ζ.1)) :=
    continuous_fst.prodMk
      (continuous_snd.sub ((continuous_lienardPrimitive hf).comp continuous_fst))
  exact hfrom.comp (hflow_cont.comp hto)

/-- Along any global classical solution `x` of a globally Lipschitz resonant Liénard oscillator,
`PaperLib.ODE.resonantPoincareMap` advances `(x 0, deriv x 0)` to `(x (2π), deriv x (2π))`. -/
theorem resonantPoincareMap_spec {f g e x : ℝ → ℝ} {n : ℕ} {K_F K_g : ℝ}
    (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (hK_F : 0 ≤ K_F) (hK_g : 0 ≤ K_g)
    (hF_lip : ∀ x₁ x₂, |lienardPrimitive f x₁ - lienardPrimitive f x₂| ≤ K_F * |x₁ - x₂|)
    (hg_lip : ∀ x₁ x₂, |g x₁ - g x₂| ≤ K_g * |x₁ - x₂|)
    (hx : IsResonantOscillatorSol f g n e x) :
    resonantPoincareMap f g n e (x 0, deriv x 0) = (x (2 * Real.pi), deriv x (2 * Real.pi)) := by
  have hcont := continuous_uncurry_lienardField (n := n) hf hg he
  have hlip := lienardField_lipschitz (e := e) (n := n) hK_F hK_g hF_lip hg_lip
  let η : ℝ → ℝ × ℝ := fun t ↦ (x t, deriv x t + lienardPrimitive f (x t))
  have hη_deriv : ∀ t, HasDerivAt η (lienardField f g n e t (η t)) t := fun t ↦ by
    have h1 : HasDerivAt x ((η t).2 - lienardPrimitive f (η t).1) t := by
      convert hx.1 t using 1; simp [η]
    have h2 : HasDerivAt (fun s ↦ deriv x s + lienardPrimitive f (x s))
        (e t - g (η t).1 - (n : ℝ) ^ 2 * (η t).1) t := by
      convert (hx.2 t).add (hx.hasDerivAt_lienardPrimitive_comp hf t) using 1
      simp [η]; ring
    exact h1.prodMk h2
  have heq := eq_nonautFlowGlobal_of_hasDerivAt hcont hlip (rfl : η 0 = η 0) hη_deriv (2 * Real.pi)
  rw [resonantPoincareMap_apply]
  change (let ζ := nonautFlowGlobal (lienardField f g n e) 0 (η 0) (2 * Real.pi);
    (ζ.1, ζ.2 - lienardPrimitive f ζ.1)) = (x (2 * Real.pi), deriv x (2 * Real.pi))
  rw [← heq]
  simp [η]

/-! ### 5. Concrete Non-Vacuity Witness -/

/-- **Non-vacuity witness**: the genuinely nonlinear damped resonant Liénard oscillator
`x'' + (1 + x^2)⁻¹ x' + arctan(x) + x = 5 cos t` admits a global classical solution `x : ℝ → ℝ`
satisfying `x(t)^2 + x'(t)^2 → +∞` both as `t → +∞` and as `t → -∞`. -/
theorem resonant_divergence_witness_arctan :
    ∃ x : ℝ → ℝ,
      IsResonantOscillatorSol (fun z ↦ (1 + z ^ 2)⁻¹) Real.arctan 1 (fun t ↦ 5 * Real.cos t) x ∧
      Tendsto (fun t : ℝ ↦ x t ^ 2 + deriv x t ^ 2) atTop atTop ∧
      Tendsto (fun t : ℝ ↦ x t ^ 2 + deriv x t ^ 2) atBot atTop := by
  let f : ℝ → ℝ := fun z ↦ (1 + z ^ 2)⁻¹
  let g : ℝ → ℝ := Real.arctan
  let e : ℝ → ℝ := fun t ↦ 5 * Real.cos t
  have hf : Continuous f := by
    refine Continuous.inv₀ (continuous_const.add (continuous_id.pow 2)) fun z ↦ by positivity
  have hg : Continuous g := Real.continuous_arctan
  have he : Continuous e := continuous_const.mul Real.continuous_cos
  have he_per : Function.Periodic e (2 * Real.pi) := fun t ↦ by
    simp [e, Real.cos_add_two_pi]
  have hF_eq : ∀ z : ℝ, lienardPrimitive f z = Real.arctan z := fun z ↦ by
    rw [lienardPrimitive_apply]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := Real.arctan) (f' := f) (fun s _ ↦ by simpa [f, one_div] using Real.hasDerivAt_arctan s)
      (hf.intervalIntegrable 0 z)
    simpa [Real.arctan_zero] using hftc
  have harctan_lip : ∀ x₁ x₂ : ℝ, |Real.arctan x₁ - Real.arctan x₂| ≤ 1 * |x₁ - x₂| := by
    intro x₁ x₂
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
      (f := Real.arctan) (f' := f) (C := 1)
      (fun z _ ↦ HasDerivAt.hasDerivWithinAt
        (by simpa [f, one_div] using Real.hasDerivAt_arctan z))
      (fun z _ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (1 + z ^ 2)⁻¹)]
        exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg z]))
      convex_univ (mem_univ x₂) (mem_univ x₁)
    simpa [Real.norm_eq_abs] using h
  have hF_lip : ∀ x₁ x₂, |lienardPrimitive f x₁ - lienardPrimitive f x₂| ≤ 1 * |x₁ - x₂| :=
    fun x₁ x₂ ↦ by simpa [hF_eq] using harctan_lip x₁ x₂
  obtain ⟨x, ⟨hx_sol, -, -⟩, -⟩ :=
    exists_unique_isResonantOscillatorSol_of_lipschitz (n := 1) hf hg he zero_le_one zero_le_one
      hF_lip harctan_lip 0 0
  have hF_bnd : ∀ z, -(Real.pi / 2) ≤ lienardPrimitive f z ∧ lienardPrimitive f z ≤ Real.pi / 2 :=
    fun z ↦ by
      rw [hF_eq]
      exact ⟨le_of_lt (Real.neg_pi_div_two_lt_arctan z), le_of_lt (Real.arctan_lt_pi_div_two z)⟩
  have hg_bnd : ∀ z, -(Real.pi / 2) ≤ g z ∧ g z ≤ Real.pi / 2 := fun z ↦
    ⟨le_of_lt (Real.neg_pi_div_two_lt_arctan z), le_of_lt (Real.arctan_lt_pi_div_two z)⟩
  have hcos_coeff : fourierCosCoeff e 1 = 5 * Real.pi := by
    rw [fourierCosCoeff_apply]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ 5 * (t / 2 + Real.sin (2 * t) / 4))
      (f' := fun t ↦ e t * Real.cos ((1 : ℕ) * t))
      (fun t _ ↦ by
        have h1 : HasDerivAt (fun s ↦ s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
        have h2 : HasDerivAt (fun s ↦ Real.sin (2 * s) / 4) (Real.cos (2 * t) * 2 / 4) t := by
          have hd : HasDerivAt (fun s ↦ 2 * s) 2 t := by
            simpa using (hasDerivAt_id t).const_mul 2
          exact hd.sin.div_const 4
        convert (h1.add h2).const_mul 5 using 1
        dsimp only [e]; push_cast; rw [one_mul, Real.cos_two_mul]; ring)
      ((he.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable
        0 (2 * Real.pi))
    rw [hftc]
    have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
      have : 2 * (2 * Real.pi) = (4 : ℤ) * Real.pi := by norm_num; ring
      rw [this, Real.sin_int_mul_pi]
    simp [hsin4]
  have hamp_ge : 2 * ((1 : ℕ) : ℝ) * (Real.pi / 2 - -(Real.pi / 2)) +
      2 * (Real.pi / 2 - -(Real.pi / 2)) ≤ fourierAmp e 1 := by
    have hle : fourierCosCoeff e 1 ≤ fourierAmp e 1 := by
      rw [fourierAmp_apply]
      have h1 : fourierCosCoeff e 1 ^ 2 ≤ fourierCosCoeff e 1 ^ 2 + fourierSinCoeff e 1 ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      calc fourierCosCoeff e 1 ≤ |fourierCosCoeff e 1| := le_abs_self _
        _ = Real.sqrt (fourierCosCoeff e 1 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (fourierCosCoeff e 1 ^ 2 + fourierSinCoeff e 1 ^ 2) := Real.sqrt_le_sqrt h1
    rw [hcos_coeff] at hle
    push_cast; linarith [Real.pi_pos]
  have hdiv := tendsto_sq_add_deriv_sq_atTop_and_atBot_of_resonant (le_refl 1) hf hg he he_per
    hx_sol hF_bnd hg_bnd (Or.inl (by linarith [Real.pi_pos])) hamp_ge
  exact ⟨x, hx_sol, hdiv.1, hdiv.2⟩

end PaperLib.ODE
