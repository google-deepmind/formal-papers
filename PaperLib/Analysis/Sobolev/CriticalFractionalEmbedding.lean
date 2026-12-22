/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GagliardoWsp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.FractionalSobolev.DiscreteHolder
import PaperLib.Analysis.Sobolev.FractionalEmbedding
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Critical Fractional Sobolev Embedding (`W^{s,p}(E) ↪ L^{p_s^*}(E)`)

This module proves the critical fractional Gagliardo–Sobolev embedding
`W^{s,p}(E) ↪ L^{p_s^*}(E)` on finite-dimensional real inner product spaces `E`
(`N = Module.finrank ℝ E ≥ 1`) for `1 ≤ p`, `0 < s`, and `s * p < N`, with critical exponent
`p_s^* = N * p / (N - s * p)` (`MeasureTheory.fracSobolevCritExp`), under standard Lean axioms,
following Di Nezza–Palatucci–Valdinoci, *Bull. Sci. Math.* **136** (2012), §6 (Theorem 6.5):

1. **Radial tail integral lower bound**: equalizing `volume (ball x R) = volume A` on measurable
   `A ⊆ E` with `0 < volume A < ⊤` yields
   `fracRadialKernelConst N p s * (volume A)^(-p s / N) ≤ ∫_{Aᶜ} ‖x - y‖^{-(N + p s)} dy`.
2. **Dyadic level-set embedding and monotone truncation**: decomposing bounded nonnegative
   truncations `w_k = min (k + 1) (max (|u| - (k + 1)⁻¹) 0)` along dyadic superlevel sets and
   combining the radial bound with `PaperLib.ENNReal.tsum_two_pow_mul_rpow_le_prev` and
   `PaperLib.ENNReal.tsum_rpow_le_rpow_tsum` gives `eLpNorm u (ENNReal.ofReal p_s^*) volume ≤
   ENNReal.ofReal (fracSobolevConst N p s) * ENNReal.ofReal (gagliardoSeminorm p s univ u)` and
   subcritical `L^q` interpolation for `q ∈ [p, p_s^*]`.
3. **Uniform constants and witnesses**: uniform upper bounds on `[1, p₀]` (`s * p₀ < N`), a
   non-vacuity witness on `ball 0 1`, and scaling sharpness for every `q ≠ p_s^*`.

## Main declarations

* `MeasureTheory.fracSobolevCritExp`, `MeasureTheory.fracRadialKernelConst`,
  `MeasureTheory.fracSobolevConst`: critical exponent, radial constant, and embedding constant.
* `MeasureTheory.fracRadialKernelConst_mul_rpow_le_setLIntegral_compl`: radial tail bound on `Aᶜ`.
* `MeasureTheory.eLpNorm_critExp_le_gagliardoSeminorm`, `MeasureTheory.memLp_critExp_of_memWsp`,
  `MeasureTheory.eLpNorm_critExp_toReal_le_gagliardoSeminorm`,
  `MeasureTheory.integral_abs_critExp_le_gagliardoSeminorm_rpow`,
  `MeasureTheory.memLp_critExp_of_memWspZero`,
  `MeasureTheory.eLpNorm_critExp_toReal_le_gagliardoSeminorm_of_memWspZero`,
  `MeasureTheory.integral_abs_critExp_le_gagliardoSeminorm_rpow_of_memWspZero`,
  `MeasureTheory.memLp_of_memWsp_of_mem_Icc`: critical and subcritical embeddings.
* `MeasureTheory.exists_fracSobolevConst_le_on_Icc`,
  `MeasureTheory.exists_integral_abs_critExp_le_on_Icc`: uniform bounds on `[1, p₀]`.
* `MeasureTheory.exists_pos_memLp_fracSobolevCritExp_ball_one`,
  `MeasureTheory.not_exists_sobolev_const_of_ne_critExp`: non-vacuity and scaling sharpness.

## References

* Dingding Li, Chao Zhang, *On the solutions of nonlocal 1-Laplacian equation with $L^1$-data*,
  arXiv:2311.00218 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TauCeti
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Critical Fractional Sobolev Exponent and Constants -/

section Constants

/-- Critical fractional Sobolev exponent `p_s^* = N * p / (N - s * p)` in dimension `N`,
order `s`, and integrability exponent `p`. -/
def fracSobolevCritExp (N : ℕ) (p s : ℝ) : ℝ :=
  PaperLib.Real.fractionalSobolevExp N s p

theorem fracSobolevCritExp_def :
    fracSobolevCritExp = fun (N : ℕ) (p s : ℝ) ↦ (N : ℝ) * p / ((N : ℝ) - s * p) := by
  funext N p s; exact PaperLib.Real.fractionalSobolevExp_def N s p

theorem fracSobolevCritExp_apply (N : ℕ) (p s : ℝ) :
    fracSobolevCritExp N p s = (N : ℝ) * p / ((N : ℝ) - s * p) :=
  PaperLib.Real.fractionalSobolevExp_def N s p

/-- Strict positivity of `MeasureTheory.fracSobolevCritExp` for `0 < p`, `0 < s`, `s * p < N`. -/
theorem fracSobolevCritExp_pos {N : ℕ} {p s : ℝ} (hp : 0 < p) (hs : 0 < s)
    (hsp : s * p < N) : 0 < fracSobolevCritExp N p s :=
  PaperLib.Real.fractionalSobolevExp_pos (Nat.cast_pos.mp ((mul_pos hs hp).trans hsp)) hp hsp

/-- Monotonicity `p ≤ fracSobolevCritExp N p s` when `0 ≤ p`, `0 ≤ s`, and `s * p < N`. -/
theorem le_fracSobolevCritExp {N : ℕ} {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hsp : s * p < N) : p ≤ fracSobolevCritExp N p s := by
  rw [fracSobolevCritExp_apply, le_div_iff₀ (sub_pos.mpr hsp)]
  nlinarith [mul_nonneg hs hp]

/-- Radial kernel constant `N * ω_N ^ (1 + p * s / N) / (p * s)` appearing in the exterior
radial lower bound, where `ω_N = √π ^ N / Γ(N / 2 + 1)` is the unit ball volume. -/
def fracRadialKernelConst (N : ℕ) (p s : ℝ) : ℝ :=
  (N : ℝ) * (Real.sqrt Real.pi ^ N / Real.Gamma ((N : ℝ) / 2 + 1)) ^
    (1 + p * s / (N : ℝ)) / (p * s)

theorem fracRadialKernelConst_def :
    fracRadialKernelConst = fun (N : ℕ) (p s : ℝ) ↦
      (N : ℝ) * (Real.sqrt Real.pi ^ N / Real.Gamma ((N : ℝ) / 2 + 1)) ^
        (1 + p * s / (N : ℝ)) / (p * s) := by
  funext N p s; rw [fracRadialKernelConst]

theorem fracRadialKernelConst_apply (N : ℕ) (p s : ℝ) :
    fracRadialKernelConst N p s =
      (N : ℝ) * (Real.sqrt Real.pi ^ N / Real.Gamma ((N : ℝ) / 2 + 1)) ^
        (1 + p * s / (N : ℝ)) / (p * s) := by
  rw [fracRadialKernelConst]

/-- Strict positivity of `MeasureTheory.fracRadialKernelConst` for `0 < N`, `0 < p`, `0 < s`. -/
theorem fracRadialKernelConst_pos {N : ℕ} {p s : ℝ} (hN : 0 < N) (hp : 0 < p) (hs : 0 < s) :
    0 < fracRadialKernelConst N p s := by
  rw [fracRadialKernelConst_apply]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hgam : 0 < Real.Gamma ((N : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hω : 0 < Real.sqrt Real.pi ^ N / Real.Gamma ((N : ℝ) / 2 + 1) := by positivity
  positivity

/-- Explicit critical fractional Sobolev embedding constant
`2 ^ (1 + (fracSobolevCritExp N p s + 1) / p) / fracRadialKernelConst N p s ^ (1 / p)`. -/
def fracSobolevConst (N : ℕ) (p s : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 + (fracSobolevCritExp N p s + 1) / p) /
    fracRadialKernelConst N p s ^ (1 / p)

theorem fracSobolevConst_def :
    fracSobolevConst = fun (N : ℕ) (p s : ℝ) ↦
      (2 : ℝ) ^ (1 + (fracSobolevCritExp N p s + 1) / p) /
        fracRadialKernelConst N p s ^ (1 / p) := by
  funext N p s; rw [fracSobolevConst]

theorem fracSobolevConst_apply (N : ℕ) (p s : ℝ) :
    fracSobolevConst N p s =
      (2 : ℝ) ^ (1 + (fracSobolevCritExp N p s + 1) / p) /
        fracRadialKernelConst N p s ^ (1 / p) := by
  rw [fracSobolevConst]

/-- Strict positivity of `MeasureTheory.fracSobolevConst` for `0 < N`, `0 < p`, `0 < s`. -/
theorem fracSobolevConst_pos {N : ℕ} {p s : ℝ} (hN : 0 < N) (hp : 0 < p) (hs : 0 < s) :
    0 < fracSobolevConst N p s := by
  rw [fracSobolevConst_apply]
  have hc : 0 < fracRadialKernelConst N p s := fracRadialKernelConst_pos hN hp hs
  positivity

end Constants

/-! ### 2. Radial Tail Integral Lower Bound -/

section RadialTail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

private lemma integral_compl_closedBall_norm_rpow {p s R : ℝ} (hp : 0 < p) (hs : 0 < s)
    (hR : 0 < R) :
    ∫ z : E in (closedBall (0 : E) R)ᶜ,
        ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) ∂volume =
      (Module.finrank ℝ E : ℝ) * (volume : Measure E).real (ball (0 : E) 1) *
        (R ^ (-(p * s)) / (p * s)) := by
  set N : ℕ := Module.finrank ℝ E
  have hN1 : 1 ≤ N := Module.finrank_pos (R := ℝ) (M := E)
  set f : ℝ → ℝ := (Ioi R).indicator fun r : ℝ ↦ r ^ (-((N : ℝ) + p * s))
  have hnorm : (fun z : E ↦ f ‖z‖) =
      (closedBall (0 : E) R)ᶜ.indicator (fun z : E ↦ ‖z‖ ^ (-((N : ℝ) + p * s))) := by
    funext z; simp [f, Set.indicator, not_le]
  have heq : EqOn (fun r : ℝ ↦ r ^ (N - 1) • f r)
      ((Ioi R).indicator fun r : ℝ ↦ r ^ (-1 - p * s)) (Ioi 0) := by
    intro r hr
    simp only [f, smul_eq_mul, indicator]
    split_ifs with h
    · rw [← Real.rpow_natCast r (N - 1), Nat.cast_sub hN1, Nat.cast_one, ← Real.rpow_add hr]
      congr 1; ring
    · simp
  have hpow : ∫ r : ℝ in Ioi R, r ^ (-1 - p * s) = R ^ (-(p * s)) / (p * s) := by
    rw [integral_Ioi_rpow_of_lt (by linarith [mul_pos hp hs]) hR,
      show (-1 - p * s : ℝ) + 1 = -(p * s) by ring]
    have hps : p * s ≠ 0 := (mul_pos hp hs).ne'
    field_simp [hps]
  rw [← integral_indicator isClosed_closedBall.measurableSet.compl, ← hnorm,
    integral_fun_norm_addHaar (volume : Measure E) f,
    setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi hR.le), hpow]
  simp only [nsmul_eq_mul, smul_eq_mul]; ring

/-- **Radial tail integral lower bound.**
For any measurable set `A ⊆ E` with `0 < volume A < ⊤`, any `x ∈ E`, `0 < p`, and `0 < s`,
`ENNReal.ofReal (fracRadialKernelConst N p s) * (volume A) ^ (-(p * s) / N) ≤
  ∫⁻ y in Aᶜ, ‖x - y‖ₑ ^ (-(N + p * s)) ∂volume`. -/
theorem fracRadialKernelConst_mul_rpow_le_setLIntegral_compl
    {p s : ℝ} (hp : 0 < p) (hs : 0 < s) {A : Set E} (hAm : MeasurableSet A)
    (hA0 : 0 < (volume : Measure E) A) (hAtop : (volume : Measure E) A < ⊤) (x : E) :
    ENNReal.ofReal (fracRadialKernelConst (Module.finrank ℝ E) p s) *
        (volume : Measure E) A ^ (-(p * s) / (Module.finrank ℝ E : ℝ)) ≤
      ∫⁻ y in Aᶜ, ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) ∂volume := by
  set N : ℕ := Module.finrank ℝ E
  have hN_pos : 0 < N := Module.finrank_pos (R := ℝ) (M := E)
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  set ω : ℝ := (volume : Measure E).real (ball (0 : E) 1)
  have hω_eq : ω = Real.sqrt Real.pi ^ N / Real.Gamma ((N : ℝ) / 2 + 1) := by
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hgam : 0 < Real.Gamma ((N : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    dsimp only [ω]
    rw [measureReal_def, InnerProductSpace.volume_ball (0 : E) 1, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]
  have hω_pos : 0 < ω := by
    rw [hω_eq]
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hgam : 0 < Real.Gamma ((N : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hA_real_pos : 0 < (volume : Measure E).real A := ENNReal.toReal_pos hA0.ne' hAtop.ne
  set R : ℝ := ((volume : Measure E).real A / ω) ^ (1 / (N : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hA_real_pos hω_pos) _
  have hRN : R ^ N = (volume : Measure E).real A / ω := by
    rw [← Real.rpow_natCast R N, ← Real.rpow_mul (div_pos hA_real_pos hω_pos).le,
      one_div_mul_cancel hN_real.ne', Real.rpow_one]
  have hball_vol : (volume : Measure E) (ball x R) = (volume : Measure E) A := by
    rw [InnerProductSpace.volume_ball x R, ← ENNReal.ofReal_pow hR_pos.le, hRN, ← hω_eq,
      ← ENNReal.ofReal_mul (div_pos hA_real_pos hω_pos).le, div_mul_cancel₀ _ hω_pos.ne',
      measureReal_def, ENNReal.ofReal_toReal hAtop.ne]
  have hdiff_vol : (volume : Measure E) (ball x R \ A) = (volume : Measure E) (A \ ball x R) := by
    have h1 := measure_inter_add_sdiff (ball x R) hAm (μ := (volume : Measure E))
    have h2 := measure_inter_add_sdiff A (measurableSet_ball (x := x) (ε := R))
      (μ := (volume : Measure E))
    rw [inter_comm A (ball x R)] at h2
    have hfin : (volume : Measure E) (ball x R ∩ A) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono inter_subset_right) hAtop).ne
    exact (ENNReal.add_right_inj hfin).mp (by rw [h1, h2, hball_vol])
  set γ : ℝ := -((N : ℝ) + p * s)
  have hγ_nonpos : γ ≤ 0 := by linarith [mul_pos hp hs]
  let g : E → ℝ≥0∞ := fun y ↦ ‖x - y‖ₑ ^ γ
  have h_compl_le : ∫⁻ y in (ball x R)ᶜ, g y ∂volume ≤ ∫⁻ y in Aᶜ, g y ∂volume := by
    have hA_split : Aᶜ = (Aᶜ ∩ (ball x R)ᶜ) ∪ (ball x R \ A) := by
      ext y; simp only [mem_union, mem_inter_iff, mem_compl_iff, Set.mem_sdiff]; tauto
    have hB_split : (ball x R)ᶜ = (Aᶜ ∩ (ball x R)ᶜ) ∪ (A \ ball x R) := by
      ext y; simp only [mem_union, mem_inter_iff, mem_compl_iff, Set.mem_sdiff]; tauto
    have hm_BA : MeasurableSet (ball x R \ A) := measurableSet_ball.diff hAm
    have hm_AB : MeasurableSet (A \ ball x R) := hAm.diff measurableSet_ball
    have hd_BA : Disjoint (Aᶜ ∩ (ball x R)ᶜ) (ball x R \ A) := by
      rw [disjoint_left]; intro y hy1 hy2; exact hy1.2 hy2.1
    have hd_AB : Disjoint (Aᶜ ∩ (ball x R)ᶜ) (A \ ball x R) := by
      rw [disjoint_left]; intro y hy1 hy2; exact hy1.1 hy2.1
    have h_low : (ENNReal.ofReal R) ^ γ * (volume : Measure E) (ball x R \ A) ≤
        ∫⁻ y in ball x R \ A, g y ∂volume := by
      rw [← setLIntegral_const (ball x R \ A) ((ENNReal.ofReal R) ^ γ)]
      refine setLIntegral_mono_ae' hm_BA (Filter.Eventually.of_forall fun y hy ↦ ?_)
      have hyB : ‖x - y‖ ≤ R := by
        rw [norm_sub_rev]; simpa [dist_eq_norm, mem_ball] using (mem_ball.mp hy.1).le
      dsimp only [g]
      rw [← ofReal_norm]
      exact ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal hyB) hγ_nonpos
    have h_up : ∫⁻ y in A \ ball x R, g y ∂volume ≤
        (ENNReal.ofReal R) ^ γ * (volume : Measure E) (A \ ball x R) := by
      rw [← setLIntegral_const (A \ ball x R) ((ENNReal.ofReal R) ^ γ)]
      refine setLIntegral_mono_ae' hm_AB (Filter.Eventually.of_forall fun y hy ↦ ?_)
      have hyB : R ≤ ‖x - y‖ := by
        rw [norm_sub_rev]; simpa [dist_eq_norm, mem_ball, not_lt] using hy.2
      dsimp only [g]
      rw [← ofReal_norm]
      exact ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal hyB) hγ_nonpos
    conv_rhs => rw [hA_split, lintegral_union hm_BA hd_BA]
    conv_lhs => rw [hB_split, lintegral_union hm_AB hd_AB]
    exact add_le_add le_rfl (h_up.trans ((le_of_eq (by rw [hdiff_vol])).trans h_low))
  have h_trans : ∫⁻ y in (ball x R)ᶜ, g y ∂volume =
      ∫⁻ z in (ball (0 : E) R)ᶜ, ‖z‖ₑ ^ γ ∂volume := by
    rw [← lintegral_indicator measurableSet_ball.compl,
      ← lintegral_indicator measurableSet_ball.compl,
      ← lintegral_add_left_eq_self (μ := (volume : Measure E)) ((ball x R)ᶜ.indicator g) x]
    exact lintegral_congr fun z ↦ by
      simp only [indicator, mem_compl_iff, mem_ball, dist_eq_norm, add_sub_cancel_left,
        sub_zero, g, sub_add_cancel_left, eNorm_neg]
  have h_int_eq : ∫⁻ z in (closedBall (0 : E) R)ᶜ, ‖z‖ₑ ^ γ ∂volume =
      ENNReal.ofReal ((N : ℝ) * ω * (R ^ (-(p * s)) / (p * s))) := by
    have hae : (fun z : E ↦ ‖z‖ₑ ^ γ) =ᵐ[volume.restrict (closedBall (0 : E) R)ᶜ]
        fun z : E ↦ ENNReal.ofReal (‖z‖ ^ γ) := by
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with z hz
      have hz0 : 0 < ‖z‖ := hR_pos.trans (by simpa [mem_closedBall_zero_iff] using hz)
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hz0]
    have hint : IntegrableOn (fun z : E ↦ ‖z‖ ^ γ)
        (closedBall (0 : E) R)ᶜ (volume : Measure E) :=
      (integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume) hR_pos).mpr
        (by dsimp only [γ]; linarith [mul_pos hp hs])
    rw [lintegral_congr_ae hae,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg z) γ),
      integral_compl_closedBall_norm_rpow hp hs hR_pos]
  have h_alg : (N : ℝ) * ω * (R ^ (-(p * s)) / (p * s)) =
      fracRadialKernelConst N p s * ((volume : Measure E).real A) ^ (-(p * s) / (N : ℝ)) := by
    have hR_pow : R ^ (-(p * s)) =
        ((volume : Measure E).real A) ^ (-(p * s) / (N : ℝ)) * ω ^ (p * s / (N : ℝ)) := by
      rw [show R = ((volume : Measure E).real A / ω) ^ (1 / (N : ℝ)) by rfl,
        ← Real.rpow_mul (div_pos hA_real_pos hω_pos).le,
        show (1 / (N : ℝ)) * -(p * s) = -(p * s) / (N : ℝ) by ring,
        Real.div_rpow hA_real_pos.le hω_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg hω_pos.le, show -(-(p * s) / (N : ℝ)) = p * s / (N : ℝ) by ring]
    have hω_pow : ω * ω ^ (p * s / (N : ℝ)) = ω ^ (1 + p * s / (N : ℝ)) := by
      rw [Real.rpow_add hω_pos, Real.rpow_one]
    rw [hR_pow, fracRadialKernelConst_apply, ← hω_eq]
    calc (N : ℝ) * ω *
          (((volume : Measure E).real A) ^ (-(p * s) / (N : ℝ)) *
            ω ^ (p * s / (N : ℝ)) / (p * s))
        = (N : ℝ) * (ω * ω ^ (p * s / (N : ℝ))) / (p * s) *
            ((volume : Measure E).real A) ^ (-(p * s) / (N : ℝ)) := by ring
      _ = (N : ℝ) * ω ^ (1 + p * s / (N : ℝ)) / (p * s) *
            ((volume : Measure E).real A) ^ (-(p * s) / (N : ℝ)) := by rw [hω_pow]
  have h_enn : ENNReal.ofReal (fracRadialKernelConst N p s) *
        (volume : Measure E) A ^ (-(p * s) / (N : ℝ)) =
      ENNReal.ofReal ((N : ℝ) * ω * (R ^ (-(p * s)) / (p * s))) := by
    rw [h_alg, ENNReal.ofReal_mul (fracRadialKernelConst_pos hN_pos hp hs).le,
      ← ENNReal.ofReal_rpow_of_pos hA_real_pos, measureReal_def, ENNReal.ofReal_toReal hAtop.ne]
  exact h_enn.trans_le (h_int_eq ▸ (lintegral_mono_set
    (Set.compl_subset_compl.mpr ball_subset_closedBall)).trans (h_trans ▸ h_compl_le))

end RadialTail

/-! ### 3. Dyadic Level-Set Estimate and Critical Fractional Sobolev Embedding -/

section DyadicEmbedding

private def dyadicSuperlevel {E : Type*} (w : E → ℝ) (i : ℤ) : Set E :=
  {x : E | (2 : ℝ) ^ (i : ℝ) < w x}

private def dyadicLayer {E : Type*} (w : E → ℝ) (i : ℤ) : Set E :=
  {x : E | (2 : ℝ) ^ (i : ℝ) < w x ∧ w x ≤ (2 : ℝ) ^ ((i + 1 : ℤ) : ℝ)}

private lemma measurableSet_dyadicLayer {E : Type*} [MeasurableSpace E] {w : E → ℝ}
    (hw : Measurable w) (i : ℤ) :
    MeasurableSet (dyadicLayer w i) :=
  (measurableSet_lt measurable_const hw).inter (measurableSet_le hw measurable_const)

private lemma exists_dyadic_between {t : ℝ} (ht : 0 < t) :
    ∃ i : ℤ, (2 : ℝ) ^ (i : ℝ) < t ∧ t ≤ (2 : ℝ) ^ ((i + 1 : ℤ) : ℝ) := by
  set m : ℤ := ⌈Real.logb 2 t⌉
  refine ⟨m - 1, ?_, ?_⟩
  · have hm : ((m - 1 : ℤ) : ℝ) < Real.logb 2 t := by
      push_cast; linarith [Int.ceil_lt_add_one (Real.logb 2 t)]
    exact (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hm).trans_eq
      (Real.rpow_logb two_pos one_lt_two.ne' ht)
  · rw [show (m - 1 : ℤ) + 1 = m by ring]
    exact (Real.rpow_logb two_pos one_lt_two.ne' ht).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le one_le_two (Int.le_ceil _))

private lemma pairwise_disjoint_dyadicLayer {E : Type*} (w : E → ℝ) :
    Pairwise fun i j ↦ Disjoint (dyadicLayer w i) (dyadicLayer w j) := by
  intro i j hij
  rw [disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hpow : (2 : ℝ) ^ ((i + 1 : ℤ) : ℝ) ≤ (2 : ℝ) ^ (j : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast Int.add_one_le_iff.mpr hlt)
    linarith [hxi.2, hxj.1]
  · have hpow : (2 : ℝ) ^ ((j + 1 : ℤ) : ℝ) ≤ (2 : ℝ) ^ (i : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast Int.add_one_le_iff.mpr hgt)
    linarith [hxj.2, hxi.1]

private lemma iUnion_dyadicLayer_eq_pos {E : Type*} (w : E → ℝ) :
    (⋃ i : ℤ, dyadicLayer w i) = {x : E | 0 < w x} := by
  ext x
  simp only [mem_iUnion, dyadicLayer, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hi, _⟩ ↦ (Real.rpow_pos_of_pos two_pos _).trans hi,
    fun hx ↦ exists_dyadic_between hx⟩

private lemma tsum_two_pow_le_two_mul {p : ℝ} (hp : 1 ≤ p) (k : ℤ) :
    ∑' i : ℤ, (if i ≤ k then ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) else 0) ≤
      2 * ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) := by
  have hbij :
      (∑' i : ℤ, if i ≤ k then ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) else 0) =
        ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) *
          ∑' m : ℕ, ((2 : ℝ≥0∞) ^ (-p)) ^ m := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_eq_tsum_of_ne_zero_bij (fun m ↦ k - (m.val : ℤ)) ?_ ?_ ?_
    · intro m₁ m₂ h; dsimp only at h; exact Subtype.ext (by omega)
    · intro i hi
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hi
      refine ⟨⟨(k - i).toNat, ?_⟩, ?_⟩
      · simp only [Function.mem_support, ne_eq]
        exact mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos two_pos _)).ne'
          (pow_ne_zero _ (ENNReal.rpow_pos (by positivity) ENNReal.ofNat_ne_top).ne')
      · dsimp only; omega
    · intro m
      have hm : k - (m.val : ℤ) ≤ k := by omega
      simp only [hm, ↓reduceIte, ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
      have hexp : p * ((k - (m.val : ℤ) : ℤ) : ℝ) = p * (k : ℝ) + (-p) * (m.val : ℝ) := by
        push_cast; ring
      rw [hexp, ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  rw [hbij, ENNReal.tsum_geometric, mul_comm]
  refine mul_le_mul_left ?_ _
  have hr : (2 : ℝ≥0∞) ^ (-p) ≤ (2⁻¹ : ℝ≥0∞) := by
    have hexp : (-p : ℝ) ≤ -1 := by linarith
    exact (ENNReal.rpow_le_rpow_of_exponent_le (x := (2 : ℝ≥0∞)) (by norm_num) hexp).trans_eq
      (ENNReal.rpow_neg_one 2)
  have h12 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
    ENNReal.sub_eq_of_eq_add (by norm_num) ENNReal.inv_two_add_inv_two.symm
  exact (ENNReal.inv_le_inv.mpr (h12.symm.trans_le (tsub_le_tsub_left hr 1))).trans_eq (by simp)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma measure_dyadicSuperlevel_eq_tsum_dyadicLayer {w : E → ℝ} (hw : Measurable w)
    (i : ℤ) :
    (volume : Measure E) (dyadicSuperlevel w i) =
      ∑' k : ℤ, if i ≤ k then (volume : Measure E) (dyadicLayer w k) else 0 := by
  have hset : dyadicSuperlevel w i = ⋃ k : Ici i, dyadicLayer w k.val := by
    ext x
    simp only [dyadicSuperlevel, dyadicLayer, mem_iUnion, Subtype.exists, Set.mem_ofPred_eq,
      mem_Ici]
    refine ⟨fun hx ↦ ?_, fun ⟨k, hik, hk1, _⟩ ↦
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast hik)).trans_lt hk1⟩
    obtain ⟨k, hk1, hk2⟩ := exists_dyadic_between ((Real.rpow_pos_of_pos two_pos _).trans hx)
    refine ⟨k, ?_, hk1, hk2⟩
    have hlt : (2 : ℝ) ^ (i : ℝ) < (2 : ℝ) ^ ((k + 1 : ℤ) : ℝ) := hx.trans_le hk2
    have hlt' : (i : ℝ) < ((k + 1 : ℤ) : ℝ) := by
      by_contra hle; push Not at hle
      exact hlt.not_ge (Real.rpow_le_rpow_of_exponent_le one_le_two hle)
    have : i < k + 1 := by exact_mod_cast hlt'
    omega
  rw [hset, measure_iUnion (fun ⟨k₁, _⟩ ⟨k₂, _⟩ h ↦ pairwise_disjoint_dyadicLayer w
      (fun h' ↦ h (Subtype.ext h'))) (fun ⟨k, _⟩ ↦ measurableSet_dyadicLayer hw k),
    tsum_subtype (Ici i) fun k : ℤ ↦ (volume : Measure E) (dyadicLayer w k)]
  exact tsum_congr fun k ↦ by simp [Set.indicator, mem_Ici]

private lemma dyadic_prev_tsum_le_gagliardoEnergy [Nontrivial E] {p s : ℝ} (hp : 1 ≤ p)
    (hs : 0 < s) {w : E → ℝ} (hw_m : Measurable w)
    (hw_fin : (volume : Measure E) {x : E | 0 < w x} < ⊤) :
    let N : ℕ := Module.finrank ℝ E
    let a : ℤ → ℝ≥0∞ := fun i ↦ (volume : Measure E) (dyadicSuperlevel w i)
    ∑' i : ℤ, (if a (i - 1) ≠ 0 then
        ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
          (a (i - 1)) ^ (-(s * p) / (N : ℝ)) * a i
      else 0) ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ p / fracRadialKernelConst N p s) *
        gagliardoEnergy p s Set.univ w := by
  intro N a
  let d : ℤ → ℝ≥0∞ := fun k ↦ (volume : Measure E) (dyadicLayer w k)
  have hN_pos : 0 < N := Module.finrank_pos (R := ℝ) (M := E)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have ha_lt_top : ∀ i : ℤ, a i < ⊤ := fun i ↦
    lt_of_le_of_lt (measure_mono fun _ hx ↦ (Real.rpow_pos_of_pos two_pos _).trans hx) hw_fin
  have ha_anti : Antitone a := fun _ _ hij ↦ measure_mono fun _ hx ↦
    lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast hij)) hx
  have hd_le_prev : ∀ k : ℤ, d k ≤ a (k - 1) := fun k ↦ measure_mono fun x hx ↦
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by push_cast; linarith)).trans hx.1
  have hsplit : ∀ i : ℤ,
      (if a (i - 1) ≠ 0 then
          ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (N : ℝ)) * a i
        else 0) =
      ∑' k : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
          ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (N : ℝ)) * d k
        else 0 := fun i ↦ by
    by_cases hai : a (i - 1) = 0
    · simp [hai]
    · simp only [hai, ne_eq, not_false_eq_true, ↓reduceIte, and_true]
      dsimp only [a, d]
      rw [measure_dyadicSuperlevel_eq_tsum_dyadicLayer hw_m i, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun k ↦ by by_cases hik : i ≤ k <;> simp [hik]
  have hstep1 :
      (∑' i : ℤ, if a (i - 1) ≠ 0 then
          ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (N : ℝ)) * a i
        else 0) =
      ∑' k : ℤ, (∑' i : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
          ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (N : ℝ))
        else 0) * d k := by
    simp_rw [hsplit]
    rw [tsum_comm]
    exact tsum_congr fun k ↦ by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_congr fun i ↦ by split_ifs <;> simp
  have hstep2 :
      (∑' k : ℤ, (∑' i : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
          ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (N : ℝ))
        else 0) * d k) ≤
      2 * ∑' k : ℤ, if a (k - 1) ≠ 0 then
          ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) * (a (k - 1)) ^ (-(s * p) / (N : ℝ)) * d k
        else 0 := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k ↦ ?_
    by_cases hak : a (k - 1) = 0
    · have hdk : d k = 0 := le_antisymm ((hd_le_prev k).trans_eq hak) bot_le
      simp [hak, hdk]
    · simp only [hak, ne_eq, not_false_eq_true, ↓reduceIte]
      have hterm : ∀ i : ℤ,
          (if i ≤ k ∧ a (i - 1) ≠ 0 then
              ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (N : ℝ))
            else 0) ≤
          (if i ≤ k then ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) else 0) *
            (a (k - 1)) ^ (-(s * p) / (N : ℝ)) := fun i ↦ by
        split_ifs with h1 h2
        · exact mul_le_mul_right (ENNReal.rpow_le_rpow_of_nonpos
            (ha_anti (by omega : i - 1 ≤ k - 1))
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_pos hs hp_pos).le)
              (Nat.cast_nonneg N))) _
        · exact absurd h1.1 h2
        · exact bot_le
        · exact bot_le
      have hsum_le :
          (∑' i : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
              ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (N : ℝ))
            else 0) ≤
          2 * ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) * (a (k - 1)) ^ (-(s * p) / (N : ℝ)) :=
        (tsum_le_tsum hterm).trans (ENNReal.tsum_mul_right.trans_le
          (mul_le_mul_left (tsum_two_pow_le_two_mul hp k) _))
      exact (mul_le_mul_left hsum_le (d k)).trans_eq (by ring)
  have hc_pos : 0 < fracRadialKernelConst N p s := fracRadialKernelConst_pos hN_pos hp_pos hs
  have hstep3 :
      ENNReal.ofReal (fracRadialKernelConst N p s / (2 : ℝ) ^ p) *
          (∑' k : ℤ, if a (k - 1) ≠ 0 then
              ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) * (a (k - 1)) ^ (-(s * p) / (N : ℝ)) * d k
            else 0) ≤
        gagliardoEnergy p s Set.univ w := by
    rw [← ENNReal.tsum_mul_left]
    have hterm_k : ∀ k : ℤ,
        ENNReal.ofReal (fracRadialKernelConst N p s / (2 : ℝ) ^ p) *
          (if a (k - 1) ≠ 0 then
              ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) * (a (k - 1)) ^ (-(s * p) / (N : ℝ)) * d k
            else 0) ≤
        ∫⁻ x in dyadicLayer w k, ∫⁻ y : E,
          ‖w x - w y‖ₑ ^ p / ‖x - y‖ₑ ^ ((N : ℝ) + p * s) ∂volume ∂volume := fun k ↦ by
      by_cases hak : a (k - 1) = 0
      · simp [hak]
      · simp only [hak, ne_eq, not_false_eq_true, ↓reduceIte]
        have hak_pos : 0 < a (k - 1) := pos_iff_ne_zero.mpr hak
        have hconst_eq :
            ENNReal.ofReal (fracRadialKernelConst N p s / (2 : ℝ) ^ p) *
                (ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) *
                  (a (k - 1)) ^ (-(s * p) / (N : ℝ)) * d k) =
              (ENNReal.ofReal ((2 : ℝ) ^ (p * ((k - 1 : ℤ) : ℝ))) *
                (ENNReal.ofReal (fracRadialKernelConst N p s) *
                  (a (k - 1)) ^ (-(p * s) / (N : ℝ)))) * d k := by
          have hexp :
              (2 : ℝ) ^ (p * ((k - 1 : ℤ) : ℝ)) = (2 : ℝ) ^ (p * (k : ℝ)) / (2 : ℝ) ^ p := by
            rw [show p * ((k - 1 : ℤ) : ℝ) = p * (k : ℝ) - p by push_cast; ring,
              Real.rpow_sub two_pos]
          rw [hexp, mul_comm s p, div_eq_mul_inv (fracRadialKernelConst N p s),
            div_eq_mul_inv ((2 : ℝ) ^ (p * (k : ℝ))), ENNReal.ofReal_mul hc_pos.le,
            ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le]
          ring
        rw [hconst_eq, ← setLIntegral_const (dyadicLayer w k)]
        refine setLIntegral_mono_ae' (measurableSet_dyadicLayer hw_m k)
          (Filter.Eventually.of_forall fun x hx ↦ ?_)
        have htail := fracRadialKernelConst_mul_rpow_le_setLIntegral_compl hp_pos hs
          (measurableSet_lt measurable_const hw_m) hak_pos (ha_lt_top (k - 1)) x
        refine (mul_le_mul_right htail _).trans ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (setLIntegral_mono_ae' (measurableSet_lt measurable_const hw_m).compl
          (Filter.Eventually.of_forall fun y hy ↦ ?_)).trans (setLIntegral_le_lintegral _ _)
        have hy_le : w y ≤ (2 : ℝ) ^ ((k - 1 : ℤ) : ℝ) := by
          simpa [dyadicSuperlevel, not_lt] using hy
        have hk_eq : (2 : ℝ) ^ (k : ℝ) - (2 : ℝ) ^ ((k - 1 : ℤ) : ℝ) =
            (2 : ℝ) ^ ((k - 1 : ℤ) : ℝ) := by
          rw [show (k : ℝ) = ((k - 1 : ℤ) : ℝ) + 1 by push_cast; ring,
            Real.rpow_add two_pos, Real.rpow_one]; ring
        have hdiff_ge : (2 : ℝ) ^ ((k - 1 : ℤ) : ℝ) ≤ |w x - w y| :=
          (by linarith [hx.1, hy_le] : (2 : ℝ) ^ ((k - 1 : ℤ) : ℝ) ≤ w x - w y).trans
            (le_abs_self _)
        have hpow_le : ENNReal.ofReal ((2 : ℝ) ^ (p * ((k - 1 : ℤ) : ℝ))) ≤ ‖w x - w y‖ₑ ^ p := by
          rw [show (2 : ℝ) ^ (p * ((k - 1 : ℤ) : ℝ)) = ((2 : ℝ) ^ ((k - 1 : ℤ) : ℝ)) ^ p by
              rw [← Real.rpow_mul two_pos.le, mul_comm p],
            ← ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
            Real.eNorm_eq_ofReal_abs]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hdiff_ge) hp_pos.le
        rw [show ‖w x - w y‖ₑ ^ p / ‖x - y‖ₑ ^ ((N : ℝ) + p * s) =
            ‖w x - w y‖ₑ ^ p * ‖x - y‖ₑ ^ (-((N : ℝ) + p * s)) by
          rw [ENNReal.rpow_neg, div_eq_mul_inv]]
        exact mul_le_mul_left hpow_le _
    refine (tsum_le_tsum hterm_k).trans ?_
    rw [← lintegral_iUnion (measurableSet_dyadicLayer hw_m) (pairwise_disjoint_dyadicLayer w),
      gagliardoEnergy_def, Measure.restrict_univ]
    exact setLIntegral_le_lintegral _ _
  have hmul := mul_le_mul_right hstep3
    (ENNReal.ofReal ((2 : ℝ) ^ p / fracRadialKernelConst N p s))
  have hcancel : ENNReal.ofReal ((2 : ℝ) ^ p / fracRadialKernelConst N p s) *
      ENNReal.ofReal (fracRadialKernelConst N p s / (2 : ℝ) ^ p) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity),
      show ((2 : ℝ) ^ p / fracRadialKernelConst N p s) *
        (fracRadialKernelConst N p s / (2 : ℝ) ^ p) = 1 by
        field_simp [hc_pos.ne', (Real.rpow_pos_of_pos two_pos p).ne'],
      ENNReal.ofReal_one]
  rw [← mul_assoc, hcancel, one_mul] at hmul
  have h2_eq : (2 : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ p / fracRadialKernelConst N p s) =
      ENNReal.ofReal (2 * (2 : ℝ) ^ p / fracRadialKernelConst N p s) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), mul_div_assoc]
  exact (hstep1.trans_le hstep2).trans
    ((mul_le_mul_right hmul 2).trans_eq (by rw [← mul_assoc, h2_eq]))

private lemma eLpNorm_critExp_le_of_bdd [Nontrivial E] {p s M : ℝ} (hp : 1 ≤ p) (hs : 0 < s)
    (hsp : s * p < (Module.finrank ℝ E : ℝ)) {w : E → ℝ} (hw_m : Measurable w)
    (hw_nn : ∀ x : E, 0 ≤ w x) (hw_bd : ∀ x : E, w x ≤ M)
    (hw_fin : (volume : Measure E) {x : E | 0 < w x} < ⊤) (hw_wsp : MemWsp p s Set.univ w) :
    eLpNorm w (ENNReal.ofReal (fracSobolevCritExp (Module.finrank ℝ E) p s)) volume ≤
      ENNReal.ofReal (fracSobolevConst (Module.finrank ℝ E) p s) *
        ENNReal.ofReal (gagliardoSeminorm p s Set.univ w) := by
  set N : ℕ := Module.finrank ℝ E
  have hN_pos : 0 < N := Module.finrank_pos (R := ℝ) (M := E)
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set pStar : ℝ := fracSobolevCritExp N p s
  have hpStar_pos : 0 < pStar := fracSobolevCritExp_pos hp_pos hs hsp
  have hpStar0 : ENNReal.ofReal pStar ≠ 0 := (ENNReal.ofReal_pos.mpr hpStar_pos).ne'
  set a : ℤ → ℝ≥0∞ := fun i ↦ (volume : Measure E) (dyadicSuperlevel w i)
  have ha_sub : ∀ i : ℤ, a i ≤ (volume : Measure E) {x : E | 0 < w x} := fun i ↦
    measure_mono fun _ hx ↦ (Real.rpow_pos_of_pos two_pos _).trans hx
  have ha_anti : Antitone a := fun _ _ hij ↦ measure_mono fun _ hx ↦
    lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast hij)) hx
  obtain ⟨K₀, hK₀⟩ := pow_unbounded_of_one_lt M one_lt_two
  have ha_zero : ∀ i ≥ (K₀ : ℤ), a i = 0 := fun i hi ↦ by
    have hM_le : M ≤ (2 : ℝ) ^ (i : ℝ) :=
      (by simpa [Real.rpow_natCast] using hK₀ : M < (2 : ℝ) ^ ((K₀ : ℤ) : ℝ)).le.trans
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast hi))
    have h_empty : dyadicSuperlevel w i = ∅ := by
      ext x
      simp only [dyadicSuperlevel, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (hw_bd x).trans hM_le
    simp [a, h_empty]
  have hlayer_bd :
      ∫⁻ x : E, ‖w x‖ₑ ^ pStar ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ pStar) *
          ∑' i : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (pStar * (i : ℝ))) * a i := by
    have hpos_eq :
        ∫⁻ x : E, ‖w x‖ₑ ^ pStar ∂volume = ∫⁻ x in {x : E | 0 < w x}, ‖w x‖ₑ ^ pStar ∂volume := by
      rw [← lintegral_indicator (measurableSet_lt measurable_const hw_m)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : 0 < w x
      · simp [hx]
      · simp [le_antisymm (not_lt.mp hx) (hw_nn x), ENNReal.zero_rpow_of_pos hpStar_pos]
    rw [hpos_eq, ← iUnion_dyadicLayer_eq_pos w,
      lintegral_iUnion (measurableSet_dyadicLayer hw_m) (pairwise_disjoint_dyadicLayer w),
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun i ↦ ?_
    have hpt : ∀ x ∈ dyadicLayer w i,
        ‖w x‖ₑ ^ pStar ≤
          ENNReal.ofReal ((2 : ℝ) ^ pStar) * ENNReal.ofReal ((2 : ℝ) ^ (pStar * (i : ℝ))) :=
      fun x hx ↦ by
        have hwx : |w x| ≤ (2 : ℝ) ^ ((i + 1 : ℤ) : ℝ) :=
          (abs_of_nonneg (hw_nn x)).symm ▸ hx.2
        rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le, ← Real.rpow_add two_pos,
          show pStar + pStar * (i : ℝ) = pStar * ((i + 1 : ℤ) : ℝ) by push_cast; ring,
          show (2 : ℝ) ^ (pStar * ((i + 1 : ℤ) : ℝ)) = ((2 : ℝ) ^ ((i + 1 : ℤ) : ℝ)) ^ pStar by
            rw [← Real.rpow_mul two_pos.le, mul_comm pStar],
          ← ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _), Real.eNorm_eq_ofReal_abs]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hwx) hpStar_pos.le
    calc ∫⁻ x in dyadicLayer w i, ‖w x‖ₑ ^ pStar ∂volume
        ≤ (ENNReal.ofReal ((2 : ℝ) ^ pStar) * ENNReal.ofReal ((2 : ℝ) ^ (pStar * (i : ℝ)))) *
            (volume : Measure E) (dyadicLayer w i) := by
          rw [← setLIntegral_const (dyadicLayer w i)]
          exact setLIntegral_mono_ae' (measurableSet_dyadicLayer hw_m i)
            (Filter.Eventually.of_forall hpt)
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ pStar) *
            (ENNReal.ofReal ((2 : ℝ) ^ (pStar * (i : ℝ))) * a i) := by
          rw [mul_assoc]
          have hsub : dyadicLayer w i ⊆ dyadicSuperlevel w i := fun _ hx ↦ by
            simp only [dyadicLayer, dyadicSuperlevel, Set.mem_ofPred_eq] at hx ⊢
            exact hx.1
          exact mul_le_mul_right (mul_le_mul_right (measure_mono hsub) _) _
  set t : ℝ := pStar / p
  have ht : 1 ≤ t := (one_le_div hp_pos).mpr (le_fracSobolevCritExp hp_pos.le hs.le hsp)
  have hsuper :
      (∑' i : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (pStar * (i : ℝ))) * a i) ≤
        (∑' i : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
          a i ^ (((N : ℝ) - s * p) / (N : ℝ))) ^ t := by
    have hterm_eq : ∀ i : ℤ,
        ENNReal.ofReal ((2 : ℝ) ^ (pStar * (i : ℝ))) * a i =
          (ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
            a i ^ (((N : ℝ) - s * p) / (N : ℝ))) ^ t := fun i ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans ht), ← ENNReal.rpow_mul,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
        ← Real.rpow_mul two_pos.le,
        show p * (i : ℝ) * t = pStar * (i : ℝ) by dsimp only [t]; field_simp [hp_pos.ne'],
        show (((N : ℝ) - s * p) / (N : ℝ)) * t = 1 by
          dsimp only [t, pStar]
          rw [fracSobolevCritExp_apply]
          have hsub : (N : ℝ) - s * p ≠ 0 := (sub_pos.mpr hsp).ne'
          field_simp [hN_real.ne', hp_pos.ne', hsub],
        ENNReal.rpow_one]
    simp_rw [hterm_eq]
    exact PaperLib.ENNReal.tsum_rpow_le_rpow_tsum _ ht
  have hchain :
      (∑' i : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
          a i ^ (((N : ℝ) - s * p) / (N : ℝ))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (pStar + 1) / fracRadialKernelConst N p s) *
          gagliardoEnergy p s Set.univ w := by
    refine (PaperLib.ENNReal.tsum_two_pow_mul_rpow_le_prev hs hp_pos hsp
      ⟨(volume : Measure E) {x : E | 0 < w x}, hw_fin, ha_sub⟩ ha_anti ha_zero).trans ?_
    have hdy := dyadic_prev_tsum_le_gagliardoEnergy hp hs hw_m hw_fin
    refine (mul_le_mul_right hdy _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le]
    congr 2
    rw [show PaperLib.Real.fractionalSobolevExp N s p - p = pStar - p by rfl,
      show (2 : ℝ) ^ (pStar - p) * (2 * (2 : ℝ) ^ p / fracRadialKernelConst N p s) =
        ((2 : ℝ) ^ (pStar - p) * ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ p)) /
          fracRadialKernelConst N p s by norm_num; ring,
      ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 2; ring
  have htot :
      ∫⁻ x : E, ‖w x‖ₑ ^ pStar ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ pStar) *
          (ENNReal.ofReal ((2 : ℝ) ^ (pStar + 1) / fracRadialKernelConst N p s) *
            gagliardoEnergy p s Set.univ w) ^ t :=
    hlayer_bd.trans (mul_le_mul_right (hsuper.trans
      (ENNReal.rpow_le_rpow hchain (zero_le_one.trans ht))) _)
  have hw_aem : AEStronglyMeasurable w volume := hw_m.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpStar0 ENNReal.ofReal_ne_top hw_aem,
    ENNReal.toReal_ofReal hpStar_pos.le]
  refine (ENNReal.rpow_le_rpow htot (one_div_pos.mpr hpStar_pos).le).trans_eq ?_
  have hcR_pos : 0 < fracRadialKernelConst N p s := fracRadialKernelConst_pos hN_pos hp_pos hs
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hpStar_pos).le,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _), ← Real.rpow_mul two_pos.le,
    mul_one_div_cancel hpStar_pos.ne', Real.rpow_one, ENNReal.ofReal_ofNat, ← ENNReal.rpow_mul,
    show t * (1 / pStar) = 1 / p by dsimp only [t]; field_simp [hp_pos.ne', hpStar_pos.ne'],
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp_pos).le,
    ENNReal.ofReal_rpow_of_pos (div_pos (Real.rpow_pos_of_pos two_pos _) hcR_pos),
    Real.div_rpow (Real.rpow_pos_of_pos two_pos _).le hcR_pos.le,
    ← Real.rpow_mul two_pos.le, mul_one_div,
    ← ENNReal.ofReal_toReal hw_wsp.gagliardoEnergy_ne_top,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_pos.mpr hp_pos).le,
    ← gagliardoSeminorm_def, ← mul_assoc, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num)]
  have h2c : (2 : ℝ) * ((2 : ℝ) ^ ((pStar + 1) / p) / fracRadialKernelConst N p s ^ (1 / p)) =
      fracSobolevConst N p s := by
    rw [fracSobolevConst_apply, ← mul_div_assoc,
      show (2 : ℝ) * (2 : ℝ) ^ ((pStar + 1) / p) =
        (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((pStar + 1) / p) by norm_num,
      ← Real.rpow_add two_pos]
  change ENNReal.ofReal ((2 : ℝ) * ((2 : ℝ) ^ ((pStar + 1) / p) /
      fracRadialKernelConst N p s ^ (1 / p))) * _ = _
  rw [h2c]

section CriticalEmbedding

private lemma lintegral_enorm_rpow_lt_top_of_memLp {u : E → ℝ} {q : ℝ} (hq : 0 < q)
    (hu : MemLp u (ENNReal.ofReal q) volume) :
    ∫⁻ x : E, ‖u x‖ₑ ^ q ∂volume < ⊤ := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have he := hu.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hu.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le] at he
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hq)] at he
  exact lt_irrefl ⊤ he

variable [Nontrivial E]

/-- **Critical fractional Sobolev embedding (`eLpNorm` form on `W^{s,p}(E)`).**
For `1 ≤ p`, `0 < s`, `s * p < Module.finrank ℝ E`, and `u ∈ W^{s,p}(E)`,
`eLpNorm u (ENNReal.ofReal (fracSobolevCritExp N p s)) volume ≤
  ENNReal.ofReal (fracSobolevConst N p s) * ENNReal.ofReal (gagliardoSeminorm p s Set.univ u)`. -/
theorem eLpNorm_critExp_le_gagliardoSeminorm {p s : ℝ} (hp : 1 ≤ p) (hs : 0 < s)
    (hsp : s * p < (Module.finrank ℝ E : ℝ)) {u : E → ℝ} (hu : MemWsp p s Set.univ u) :
    eLpNorm u (ENNReal.ofReal (fracSobolevCritExp (Module.finrank ℝ E) p s)) volume ≤
      ENNReal.ofReal (fracSobolevConst (Module.finrank ℝ E) p s) *
        ENNReal.ofReal (gagliardoSeminorm p s Set.univ u) := by
  set N : ℕ := Module.finrank ℝ E
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set pStar : ℝ := fracSobolevCritExp N p s
  have hpStar_pos : 0 < pStar := fracSobolevCritExp_pos hp_pos hs hsp
  have hpStar0 : ENNReal.ofReal pStar ≠ 0 := (ENNReal.ofReal_pos.mpr hpStar_pos).ne'
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hu_lp : MemLp u (ENNReal.ofReal p) volume := by simpa using hu.memLp
  have hu_ae : u =ᵐ[volume] hu_lp.aestronglyMeasurable.aemeasurable.mk u :=
    hu_lp.aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hu'_wsp : MemWsp p s Set.univ (hu_lp.aestronglyMeasurable.aemeasurable.mk u) :=
    hu.congr_ae (by simpa using hu_ae)
  rw [eLpNorm_congr_ae hu_ae, gagliardoSeminorm_congr_ae (by simpa using hu_ae)]
  generalize hu' : hu_lp.aestronglyMeasurable.aemeasurable.mk u = u' at hu'_wsp
  have hu'_m : Measurable u' :=
    hu' ▸ hu_lp.aestronglyMeasurable.aemeasurable.measurable_mk
  have hu'_lp : MemLp u' (ENNReal.ofReal p) volume := by simpa using hu'_wsp.memLp
  let w : ℕ → E → ℝ := fun k x ↦ min ((k : ℝ) + 1) (max (|u' x| - ((k : ℝ) + 1)⁻¹) 0)
  have hw_m : ∀ k : ℕ, Measurable (w k) := fun k ↦
    measurable_const.min (((continuous_abs.measurable.comp hu'_m).sub measurable_const).max
      measurable_const)
  have hw_nn : ∀ k : ℕ, ∀ x : E, 0 ≤ w k x := fun k x ↦ le_min (by positivity) (le_max_right _ _)
  have hw_le_abs : ∀ k : ℕ, ∀ x : E, w k x ≤ |u' x| := fun k x ↦
    (min_le_right _ _).trans (max_le (by linarith [(by positivity : 0 ≤ ((k : ℝ) + 1)⁻¹)])
      (abs_nonneg _))
  have hw_lip : ∀ k : ℕ, ∀ a b : ℝ,
      |min ((k : ℝ) + 1) (max (|a| - ((k : ℝ) + 1)⁻¹) 0) -
        min ((k : ℝ) + 1) (max (|b| - ((k : ℝ) + 1)⁻¹) 0)| ≤ 1 * |a - b| := fun k a b ↦ by
    rw [one_mul]
    have h1 :
        |min ((k : ℝ) + 1) (max (|a| - ((k : ℝ) + 1)⁻¹) 0) -
            min ((k : ℝ) + 1) (max (|b| - ((k : ℝ) + 1)⁻¹) 0)| ≤
          |max (|a| - ((k : ℝ) + 1)⁻¹) 0 - max (|b| - ((k : ℝ) + 1)⁻¹) 0| := by
      simpa using abs_min_sub_min_le_max ((k : ℝ) + 1) (max (|a| - ((k : ℝ) + 1)⁻¹) 0)
        ((k : ℝ) + 1) (max (|b| - ((k : ℝ) + 1)⁻¹) 0)
    have h2 :
        |max (|a| - ((k : ℝ) + 1)⁻¹) 0 - max (|b| - ((k : ℝ) + 1)⁻¹) 0| ≤
          |(|a| - ((k : ℝ) + 1)⁻¹) - (|b| - ((k : ℝ) + 1)⁻¹)| := by
      simpa using abs_max_sub_max_le_max (|a| - ((k : ℝ) + 1)⁻¹) 0 (|b| - ((k : ℝ) + 1)⁻¹) 0
    have h3 : |(|a| - ((k : ℝ) + 1)⁻¹) - (|b| - ((k : ℝ) + 1)⁻¹)| ≤ |a - b| := by
      rw [show (|a| - ((k : ℝ) + 1)⁻¹) - (|b| - ((k : ℝ) + 1)⁻¹) = |a| - |b| by ring]
      exact abs_abs_sub_abs_le a b
    exact h1.trans (h2.trans h3)
  have hw_wsp : ∀ k : ℕ, MemWsp p s Set.univ (w k) := fun k ↦ by
    rw [memWsp_iff, Measure.restrict_univ]
    refine ⟨?_, ?_⟩
    · refine hu'_lp.mono (hw_m k).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (hw_nn k x), Real.norm_eq_abs]; exact hw_le_abs k x
    · have hg := gagliardoEnergy_comp_le_of_lipschitz hp_pos.le s Set.univ zero_le_one
        (hw_lip k) u'
      simp only [ENNReal.ofReal_one, ENNReal.one_rpow, one_mul] at hg
      exact ne_top_of_le_ne_top hu'_wsp.gagliardoEnergy_ne_top hg
  have hw_sem_le :
      ∀ k : ℕ, gagliardoSeminorm p s Set.univ (w k) ≤ gagliardoSeminorm p s Set.univ u' :=
    fun k ↦ by
      have hg := gagliardoEnergy_comp_le_of_lipschitz hp_pos.le s Set.univ zero_le_one
        (hw_lip k) u'
      simp only [ENNReal.ofReal_one, ENNReal.one_rpow, one_mul] at hg
      rw [gagliardoSeminorm_def, gagliardoSeminorm_def]
      exact Real.rpow_le_rpow ENNReal.toReal_nonneg
        (ENNReal.toReal_mono hu'_wsp.gagliardoEnergy_ne_top hg) (one_div_pos.mpr hp_pos).le
  have hw_fin : ∀ k : ℕ, (volume : Measure E) {x : E | 0 < w k x} < ⊤ := fun k ↦ by
    set eps : ℝ≥0 := ⟨((k : ℝ) + 1)⁻¹, by positivity⟩
    have heps : eps ≠ 0 := fun h ↦ by
      have h1 : ((k : ℝ) + 1)⁻¹ = 0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      exact hpos.ne' h1
    have hsub : {x : E | 0 < w k x} ⊆ {x : E | eps ≤ ‖u' x‖₊} := fun x hx ↦ by
      have hpos : 0 < |u' x| - ((k : ℝ) + 1)⁻¹ :=
        (lt_max_iff.mp (lt_of_lt_of_le hx (min_le_right _ _))).resolve_right (lt_irrefl 0)
      change (eps : ℝ) ≤ ‖u' x‖
      rw [Real.norm_eq_abs]; exact (by linarith : ((k : ℝ) + 1)⁻¹ ≤ |u' x|)
    exact lt_of_le_of_lt (measure_mono hsub)
      (hu'_lp.meas_ge_lt_top hp0 ENNReal.ofReal_ne_top heps)
  have hw_mono : ∀ x : E, Monotone fun k : ℕ ↦ ‖w k x‖ₑ ^ pStar := fun x j k hjk ↦ by
    refine ENNReal.rpow_le_rpow ?_ hpStar_pos.le
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (hw_nn j x), abs_of_nonneg (hw_nn k x)]
    have hjk' : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      have : j + 1 ≤ k + 1 := Nat.add_le_add_right hjk 1
      exact_mod_cast this
    refine ENNReal.ofReal_le_ofReal (min_le_min hjk' (max_le_max ?_ le_rfl))
    linarith [inv_anti₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1) hjk']
  have hw_iSup : ∀ x : E, (⨆ k : ℕ, ‖w k x‖ₑ ^ pStar) = ‖u' x‖ₑ ^ pStar := fun x ↦ by
    refine le_antisymm (iSup_le fun k ↦ ENNReal.rpow_le_rpow ?_ hpStar_pos.le) ?_
    · rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hw_nn k x)]
      exact ENNReal.ofReal_le_ofReal (hw_le_abs k x)
    · obtain ⟨k₀, hk₀⟩ := exists_nat_ge |u' x|
      have hevent : ∀ᶠ k in atTop, w k x = max (|u' x| - ((k : ℝ) + 1)⁻¹) 0 := by
        rw [eventually_atTop]
        refine ⟨k₀, fun k hk ↦ min_eq_right (max_le ?_ (by positivity))⟩
        have hle : |u' x| ≤ (k : ℝ) + 1 := hk₀.trans (by exact_mod_cast hk.trans (Nat.le_succ k))
        linarith [(by positivity : 0 ≤ ((k : ℝ) + 1)⁻¹)]
      have htend_w : Tendsto (fun k : ℕ ↦ w k x) atTop (𝓝 |u' x|) := by
        have hlim : Tendsto (fun k : ℕ ↦ max (|u' x| - ((k : ℝ) + 1)⁻¹) 0)
            atTop (𝓝 (max (|u' x| - 0) 0)) :=
          (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).max tendsto_const_nhds
        rw [sub_zero, max_eq_left (abs_nonneg (u' x))] at hlim
        exact hlim.congr' (hevent.mono fun _ h ↦ h.symm)
      have htend_en : Tendsto (fun k : ℕ ↦ ‖w k x‖ₑ ^ pStar) atTop (𝓝 (‖u' x‖ₑ ^ pStar)) := by
        have h1 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (w k x) ^ pStar) atTop
            (𝓝 (ENNReal.ofReal |u' x| ^ pStar)) :=
          ((ENNReal.continuous_rpow_const (y := pStar)).tendsto (ENNReal.ofReal |u' x|)).comp
            ((ENNReal.continuous_ofReal.tendsto |u' x|).comp htend_w)
        simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hw_nn _ x)] using h1
      exact le_of_tendsto htend_en (Filter.Eventually.of_forall fun k ↦
        le_iSup (fun n : ℕ ↦ ‖w n x‖ₑ ^ pStar) k)
  have hint_sup : ∫⁻ x : E, ‖u' x‖ₑ ^ pStar ∂volume =
      ⨆ k : ℕ, ∫⁻ x : E, ‖w k x‖ₑ ^ pStar ∂volume := by
    rw [← lintegral_iSup (fun k ↦ ((hw_m k).eNorm).pow_const pStar) fun _ _ hjk x ↦ hw_mono x hjk]
    exact lintegral_congr fun x ↦ (hw_iSup x).symm
  have hbound_k : ∀ k : ℕ, ∫⁻ x : E, ‖w k x‖ₑ ^ pStar ∂volume ≤
      (ENNReal.ofReal (fracSobolevConst N p s) *
        ENNReal.ofReal (gagliardoSeminorm p s Set.univ u')) ^ pStar := fun k ↦ by
    have hle := (eLpNorm_critExp_le_of_bdd hp hs hsp (hw_m k) (hw_nn k) (fun x ↦ min_le_left _ _)
      (hw_fin k) (hw_wsp k)).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hw_sem_le k)) _)
    have hrpow := ENNReal.rpow_le_rpow hle hpStar_pos.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpStar0 ENNReal.ofReal_ne_top
      (hw_m k).aestronglyMeasurable, ENNReal.toReal_ofReal hpStar_pos.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hpStar_pos.ne', ENNReal.rpow_one] at hrpow
    exact hrpow
  have hu'_aem : AEStronglyMeasurable u' volume := hu'_m.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpStar0 ENNReal.ofReal_ne_top hu'_aem,
    ENNReal.toReal_ofReal hpStar_pos.le]
  refine (ENNReal.rpow_le_rpow (hint_sup ▸ iSup_le hbound_k)
    (one_div_pos.mpr hpStar_pos).le).trans_eq ?_
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hpStar_pos.ne', ENNReal.rpow_one]

/-- **Critical fractional Sobolev embedding (`MemLp` form on `W^{s,p}(E)`).** -/
theorem memLp_critExp_of_memWsp {p s : ℝ} (hp : 1 ≤ p) (hs : 0 < s)
    (hsp : s * p < (Module.finrank ℝ E : ℝ)) {u : E → ℝ} (hu : MemWsp p s Set.univ u) :
    MemLp u (ENNReal.ofReal (fracSobolevCritExp (Module.finrank ℝ E) p s)) volume :=
  (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr
    (fracSobolevCritExp_pos (zero_lt_one.trans_le hp) hs hsp))).mpr
    ((eLpNorm_critExp_le_gagliardoSeminorm hp hs hsp hu).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))

/-- **Critical fractional Sobolev embedding (`toReal` norm form on `W^{s,p}(E)`).** -/
theorem eLpNorm_critExp_toReal_le_gagliardoSeminorm {p s : ℝ} (hp : 1 ≤ p) (hs : 0 < s)
    (hsp : s * p < (Module.finrank ℝ E : ℝ)) {u : E → ℝ} (hu : MemWsp p s Set.univ u) :
    (eLpNorm u (ENNReal.ofReal (fracSobolevCritExp (Module.finrank ℝ E) p s)) volume).toReal ≤
      fracSobolevConst (Module.finrank ℝ E) p s * gagliardoSeminorm p s Set.univ u := by
  have hN : 0 < Module.finrank ℝ E := Module.finrank_pos (R := ℝ) (M := E)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hle := eLpNorm_critExp_le_gagliardoSeminorm hp hs hsp hu
  rw [← ENNReal.ofReal_mul (fracSobolevConst_pos hN hp_pos hs).le] at hle
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (mul_nonneg (fracSobolevConst_pos hN hp_pos hs).le
    (gagliardoSeminorm_nonneg p s Set.univ u))] at hreal

/-- **Critical fractional Sobolev embedding (integral power form on `W^{s,p}(E)`).** -/
theorem integral_abs_critExp_le_gagliardoSeminorm_rpow {p s : ℝ} (hp : 1 ≤ p) (hs : 0 < s)
    (hsp : s * p < (Module.finrank ℝ E : ℝ)) {u : E → ℝ} (hu : MemWsp p s Set.univ u) :
    ∫ x : E, |u x| ^ fracSobolevCritExp (Module.finrank ℝ E) p s ∂volume ≤
      fracSobolevConst (Module.finrank ℝ E) p s ^
          fracSobolevCritExp (Module.finrank ℝ E) p s *
        gagliardoSeminorm p s Set.univ u ^
          fracSobolevCritExp (Module.finrank ℝ E) p s := by
  have hN : 0 < Module.finrank ℝ E := Module.finrank_pos (R := ℝ) (M := E)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set pStar : ℝ := fracSobolevCritExp (Module.finrank ℝ E) p s
  have hpStar_pos : 0 < pStar := fracSobolevCritExp_pos hp_pos hs hsp
  have hpStar0 : ENNReal.ofReal pStar ≠ 0 := (ENNReal.ofReal_pos.mpr hpStar_pos).ne'
  have hu_lp := memLp_critExp_of_memWsp hp hs hsp hu
  have hint : Integrable (fun x : E ↦ |u x| ^ pStar) volume := by
    have h0 := hu_lp.integrable_norm_rpow hpStar0 ENNReal.ofReal_ne_top
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (fracSobolevCritExp_pos hp_pos hs hsp).le]
      using h0
  have heq : (∫⁻ x : E, ‖u x‖ₑ ^ pStar ∂volume) =
      ∫⁻ x : E, ENNReal.ofReal (|u x| ^ pStar) ∂volume :=
    lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpStar_pos.le]
  have hnorm_p : ∫ x : E, |u x| ^ pStar ∂volume =
      ((eLpNorm u (ENNReal.ofReal pStar) volume).toReal) ^ pStar := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpStar0 ENNReal.ofReal_ne_top
        hu_lp.aestronglyMeasurable, ENNReal.toReal_ofReal hpStar_pos.le, ← ENNReal.toReal_rpow,
      ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hpStar_pos.ne', Real.rpow_one,
      heq, ← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) pStar),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) pStar)]
  rw [hnorm_p]
  exact (Real.rpow_le_rpow ENNReal.toReal_nonneg
    (eLpNorm_critExp_toReal_le_gagliardoSeminorm hp hs hsp hu) hpStar_pos.le).trans_eq
    (Real.mul_rpow (fracSobolevConst_pos hN hp_pos hs).le
      (gagliardoSeminorm_nonneg p s Set.univ u))

/-- **Critical fractional Sobolev embedding (`MemLp` form on `W_0^{s,p}(Ω)`).** -/
theorem memLp_critExp_of_memWspZero {Ω : Set E} {p s : ℝ} (hp : 1 ≤ p) (hs : 0 < s)
    (hsp : s * p < (Module.finrank ℝ E : ℝ)) {u : E → ℝ} (hu : MemWspZero p s Ω u) :
    MemLp u (ENNReal.ofReal (fracSobolevCritExp (Module.finrank ℝ E) p s)) volume :=
  memLp_critExp_of_memWsp hp hs hsp hu.memWsp_univ

/-- **Critical fractional Sobolev embedding (`toReal` norm form on `W_0^{s,p}(Ω)`).** -/
theorem eLpNorm_critExp_toReal_le_gagliardoSeminorm_of_memWspZero {Ω : Set E} {p s : ℝ}
    (hp : 1 ≤ p) (hs : 0 < s) (hsp : s * p < (Module.finrank ℝ E : ℝ))
    {u : E → ℝ} (hu : MemWspZero p s Ω u) :
    (eLpNorm u (ENNReal.ofReal (fracSobolevCritExp (Module.finrank ℝ E) p s)) volume).toReal ≤
      fracSobolevConst (Module.finrank ℝ E) p s * gagliardoSeminorm p s Set.univ u :=
  eLpNorm_critExp_toReal_le_gagliardoSeminorm hp hs hsp hu.memWsp_univ

/-- **Critical fractional Sobolev embedding (integral power form on `W_0^{s,p}(Ω)`).** -/
theorem integral_abs_critExp_le_gagliardoSeminorm_rpow_of_memWspZero {Ω : Set E} {p s : ℝ}
    (hp : 1 ≤ p) (hs : 0 < s) (hsp : s * p < (Module.finrank ℝ E : ℝ))
    {u : E → ℝ} (hu : MemWspZero p s Ω u) :
    ∫ x in Ω, |u x| ^ fracSobolevCritExp (Module.finrank ℝ E) p s ∂volume ≤
      fracSobolevConst (Module.finrank ℝ E) p s ^
          fracSobolevCritExp (Module.finrank ℝ E) p s *
        gagliardoSeminorm p s Set.univ u ^
          fracSobolevCritExp (Module.finrank ℝ E) p s := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set pStar : ℝ := fracSobolevCritExp (Module.finrank ℝ E) p s
  have hpStar_pos : 0 < pStar := fracSobolevCritExp_pos hp_pos hs hsp
  have hpStar0 : ENNReal.ofReal pStar ≠ 0 := (ENNReal.ofReal_pos.mpr hpStar_pos).ne'
  have hint : Integrable (fun x : E ↦ |u x| ^ pStar) volume := by
    have h0 := (memLp_critExp_of_memWspZero hp hs hsp hu).integrable_norm_rpow
      hpStar0 ENNReal.ofReal_ne_top
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (fracSobolevCritExp_pos hp_pos hs hsp).le]
      using h0
  exact (setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦
    Real.rpow_nonneg (abs_nonneg _) pStar)).trans
    (integral_abs_critExp_le_gagliardoSeminorm_rpow hp hs hsp hu.memWsp_univ)

/-- **Subcritical `L^q(E)` interpolation for `W^{s,p}(E)`.** -/
theorem memLp_of_memWsp_of_mem_Icc {p s q : ℝ} (hp : 1 ≤ p) (hs : 0 < s)
    (hsp : s * p < (Module.finrank ℝ E : ℝ))
    (hq : q ∈ Set.Icc p (fracSobolevCritExp (Module.finrank ℝ E) p s))
    {u : E → ℝ} (hu : MemWsp p s Set.univ u) :
    MemLp u (ENNReal.ofReal q) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < q := hp_pos.trans_le hq.1
  set pStar : ℝ := fracSobolevCritExp (Module.finrank ℝ E) p s
  have hpStar_pos : 0 < pStar := fracSobolevCritExp_pos hp_pos hs hsp
  have hu_aem : AEStronglyMeasurable u volume := by simpa using hu.memLp.aestronglyMeasurable
  have h_p := lintegral_enorm_rpow_lt_top_of_memLp hp_pos (by simpa using hu.memLp)
  have h_pStar := lintegral_enorm_rpow_lt_top_of_memLp hpStar_pos
    (memLp_critExp_of_memWsp hp hs hsp hu)
  have hle_pt : ∀ x : E, ‖u x‖ₑ ^ q ≤ ‖u x‖ₑ ^ p + ‖u x‖ₑ ^ pStar := fun x ↦ by
    rcases le_total ‖u x‖ₑ 1 with hx1 | hx1
    · exact (ENNReal.rpow_le_rpow_of_exponent_ge hx1 hq.1).trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_le hx1 hq.2).trans le_add_self
  have h_q : ∫⁻ x : E, ‖u x‖ₑ ^ q ∂volume < ⊤ :=
    (lintegral_mono hle_pt).trans_lt
      ((lintegral_add_left' (hu_aem.aemeasurable.eNorm.pow_const p) _).symm ▸
        ENNReal.add_lt_top.mpr ⟨h_p, h_pStar⟩)
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hq_pos).ne'
    ENNReal.ofReal_ne_top hu_aem, ENNReal.toReal_ofReal hq_pos.le]
  exact h_q

end CriticalEmbedding

end DyadicEmbedding

/-! ### 4. Uniform Constant Bound on Compact Intervals `[1, p₀]` -/

section UniformConstant

/-- **Uniform critical fractional Sobolev constant on `[1, p₀]`.**
For `0 < s`, `1 ≤ p₀`, and `s * p₀ < N`, there exists `C > 0` bounding both
`fracSobolevConst N p s ≤ C` and `fracSobolevConst N p s ^ fracSobolevCritExp N p s ≤ C`
uniformly for all `p ∈ Set.Icc (1 : ℝ) p₀`. -/
theorem exists_fracSobolevConst_le_on_Icc (N : ℕ) {s p₀ : ℝ} (hs : 0 < s) (hp₀ : 1 ≤ p₀)
    (hsp₀ : s * p₀ < (N : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Set.Icc (1 : ℝ) p₀,
      fracSobolevConst N p s ≤ C ∧
      fracSobolevConst N p s ^ fracSobolevCritExp N p s ≤ C := by
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans_le hp₀
  have hN_pos : 0 < N := Nat.cast_pos.mp ((mul_pos hs hp₀_pos).trans hsp₀)
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  set ω : ℝ := Real.sqrt Real.pi ^ N / Real.Gamma ((N : ℝ) / 2 + 1)
  have hω_pos : 0 < ω := by
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hgam : 0 < Real.Gamma ((N : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  set ωMin : ℝ := min ω (ω ^ (2 : ℝ))
  have hωMin_pos : 0 < ωMin := lt_min hω_pos (Real.rpow_pos_of_pos hω_pos 2)
  set P₀ : ℝ := fracSobolevCritExp N p₀ s
  have hP₀_ge1 : 1 ≤ P₀ := hp₀.trans (le_fracSobolevCritExp hp₀_pos.le hs.le hsp₀)
  set K : ℝ := (p₀ * s) / ((N : ℝ) * ωMin)
  have hK_pos : 0 < K := by positivity
  set B : ℝ := (2 : ℝ) ^ (P₀ + 2) * (K + 1)
  have hB_ge1 : 1 ≤ B := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (P₀ + 2) := Real.one_le_rpow one_le_two (by linarith)
    nlinarith
  refine ⟨B ^ P₀, Real.rpow_pos_of_pos (by positivity) P₀, fun p ⟨hp1, hpp₀⟩ ↦ ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hsp : s * p < (N : ℝ) := (mul_le_mul_of_nonneg_left hpp₀ hs.le).trans_lt hsp₀
  have hP_le : fracSobolevCritExp N p s ≤ P₀ := by
    rw [fracSobolevCritExp_apply]; dsimp only [P₀]; rw [fracSobolevCritExp_apply]
    exact div_le_div₀ (by positivity) (by nlinarith) (sub_pos.mpr hsp₀) (by nlinarith)
  have h2_le : (2 : ℝ) ^ (1 + (fracSobolevCritExp N p s + 1) / p) ≤ (2 : ℝ) ^ (P₀ + 2) := by
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hdiv : (fracSobolevCritExp N p s + 1) / p ≤ P₀ + 1 :=
      (div_le_div_of_nonneg_right (by linarith) hp_pos.le).trans
        ((div_le_div_of_nonneg_left (by linarith) zero_lt_one hp1).trans_eq (div_one _))
    linarith
  have hω_pow_ge : ωMin ≤ ω ^ (1 + p * s / (N : ℝ)) := by
    rcases le_total 1 ω with hω1 | hω1
    · have hexp : (1 : ℝ) ≤ 1 + p * s / (N : ℝ) := by
        have : 0 ≤ p * s / (N : ℝ) := by positivity
        linarith
      exact (min_le_left _ _).trans
        ((Real.rpow_one ω).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hω1 hexp))
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_ge hω_pos hω1 (by
        have h1 : p * s / (N : ℝ) ≤ 1 := (div_le_one hN_real).mpr (by nlinarith)
        linarith))
  have hcR_pos : 0 < fracRadialKernelConst N p s := fracRadialKernelConst_pos hN_pos hp_pos hs
  have hcR_inv_le : (fracRadialKernelConst N p s)⁻¹ ≤ K := by
    rw [fracRadialKernelConst_apply, inv_div]
    exact div_le_div₀ (by positivity) (by nlinarith) (by positivity)
      (mul_le_mul_of_nonneg_left hω_pow_ge (by positivity))
  have hcR_rpow_inv : (fracRadialKernelConst N p s ^ (1 / p))⁻¹ ≤ K + 1 := by
    rw [← Real.inv_rpow hcR_pos.le]
    rcases le_total (fracRadialKernelConst N p s)⁻¹ 1 with hle1 | hge1
    · exact (Real.rpow_le_one (inv_nonneg.mpr hcR_pos.le) hle1 (by positivity)).trans
        (by linarith)
    · exact ((Real.rpow_le_rpow_of_exponent_le hge1 (div_le_self zero_le_one hp1)).trans_eq
        (Real.rpow_one _)).trans (hcR_inv_le.trans (by linarith))
  have hf_le_B : fracSobolevConst N p s ≤ B := by
    rw [fracSobolevConst_apply, div_eq_mul_inv]
    exact mul_le_mul h2_le hcR_rpow_inv (by positivity) (by positivity)
  have hf_pos : 0 < fracSobolevConst N p s := fracSobolevConst_pos hN_pos hp_pos hs
  exact ⟨hf_le_B.trans ((Real.rpow_one B).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le hB_ge1 hP₀_ge1)),
    (Real.rpow_le_rpow hf_pos.le hf_le_B
      (fracSobolevCritExp_pos hp_pos hs hsp).le).trans
      (Real.rpow_le_rpow_of_exponent_le hB_ge1 hP_le)⟩

/-- **Uniform critical fractional Sobolev integral bound on `[1, p₀]`.** -/
theorem exists_integral_abs_critExp_le_on_Icc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {s p₀ : ℝ} (hs : 0 < s) (hp₀ : 1 ≤ p₀)
    (hsp₀ : s * p₀ < (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Set.Icc (1 : ℝ) p₀, ∀ u : E → ℝ, MemWsp p s Set.univ u →
      ∫ x : E, |u x| ^ fracSobolevCritExp (Module.finrank ℝ E) p s ∂volume ≤
        C * gagliardoSeminorm p s Set.univ u ^ fracSobolevCritExp (Module.finrank ℝ E) p s := by
  obtain ⟨C, hC_pos, hC⟩ := exists_fracSobolevConst_le_on_Icc (Module.finrank ℝ E) hs hp₀ hsp₀
  refine ⟨C, hC_pos, fun p hp u hu ↦ ?_⟩
  have hsp : s * p < (Module.finrank ℝ E : ℝ) :=
    (mul_le_mul_of_nonneg_left hp.2 hs.le).trans_lt hsp₀
  exact (integral_abs_critExp_le_gagliardoSeminorm_rpow hp.1 hs hsp hu).trans
    (mul_le_mul_of_nonneg_right (hC p hp).2
      (Real.rpow_nonneg (gagliardoSeminorm_nonneg p s Set.univ u) _))

end UniformConstant

/-! ### 5. Non-Vacuity and Scaling Sharpness Witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma eLpNorm_comp_smul_eq {u₀ : E → ℝ} (hu₀ : AEStronglyMeasurable u₀ volume)
    {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    eLpNorm (fun x : E ↦ u₀ (r • x)) (ENNReal.ofReal α) volume =
      ENNReal.ofReal (r ^ (-(Module.finrank ℝ E : ℝ) / α)) *
        eLpNorm u₀ (ENNReal.ofReal α) volume := by
  set N : ℕ := Module.finrank ℝ E
  have hα0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
  have haes : AEStronglyMeasurable (fun x : E ↦ u₀ (r • x)) volume :=
    hu₀.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume hr.ne')
  have habs : |(r ^ N)⁻¹| = r ^ (-(N : ℝ)) := by
    rw [abs_of_pos (inv_pos.mpr (pow_pos hr N)), ← Real.rpow_natCast r N, ← Real.rpow_neg hr.le]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hα0 ENNReal.ofReal_ne_top haes,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hα0 ENNReal.ofReal_ne_top hu₀,
    ENNReal.toReal_ofReal hα.le,
    Measure.lintegral_comp_smul (μ := (volume : Measure E)) (fun x : E ↦ ‖u₀ x‖ₑ ^ α) hr.ne',
    habs, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hα).le,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _), ← Real.rpow_mul hr.le]
  congr 2; ring_nf

private lemma gagliardoEnergy_comp_smul_eq {p s r : ℝ} (hp : 0 < p) (hs : 0 < s) (hr : 0 < r)
    (u₀ : E → ℝ) :
    gagliardoEnergy p s Set.univ (fun x : E ↦ u₀ (r • x)) =
      ENNReal.ofReal (r ^ (p * s - (Module.finrank ℝ E : ℝ))) *
        gagliardoEnergy p s Set.univ u₀ := by
  set N : ℕ := Module.finrank ℝ E
  have habs : |(r ^ N)⁻¹| = r ^ (-(N : ℝ)) := by
    rw [abs_of_pos (inv_pos.mpr (pow_pos hr N)), ← Real.rpow_natCast r N, ← Real.rpow_neg hr.le]
  have hinner : ∀ x : E,
      (∫⁻ y : E, ‖u₀ (r • x) - u₀ (r • y)‖ₑ ^ p / ‖x - y‖ₑ ^ ((N : ℝ) + p * s) ∂volume) =
        ENNReal.ofReal (r ^ (p * s)) * ∫⁻ y' : E,
          ‖u₀ (r • x) - u₀ y'‖ₑ ^ p / ‖r • x - y'‖ₑ ^ ((N : ℝ) + p * s) ∂volume := fun x ↦ by
    have hker : ∀ y : E, ‖u₀ (r • x) - u₀ (r • y)‖ₑ ^ p / ‖x - y‖ₑ ^ ((N : ℝ) + p * s) =
        ENNReal.ofReal (r ^ ((N : ℝ) + p * s)) *
          (‖u₀ (r • x) - u₀ (r • y)‖ₑ ^ p / ‖r • x - r • y‖ₑ ^ ((N : ℝ) + p * s)) := fun y ↦ by
      have hnorm : ‖r • x - r • y‖ₑ = ENNReal.ofReal r * ‖x - y‖ₑ := by
        rw [← smul_sub, eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hr]
      have hrp_pos : 0 < r ^ ((N : ℝ) + p * s) := Real.rpow_pos_of_pos hr _
      rw [hnorm, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_rpow_of_pos hr,
        ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hrp_pos).ne')
          (Or.inl ENNReal.ofReal_ne_top)]
      have hcan : ENNReal.ofReal (r ^ ((N : ℝ) + p * s)) *
          (ENNReal.ofReal (r ^ ((N : ℝ) + p * s)))⁻¹ = 1 :=
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hrp_pos).ne' ENNReal.ofReal_ne_top
      calc (‖x - y‖ₑ ^ ((N : ℝ) + p * s))⁻¹ * ‖u₀ (r • x) - u₀ (r • y)‖ₑ ^ p
          = (ENNReal.ofReal (r ^ ((N : ℝ) + p * s)) *
              (ENNReal.ofReal (r ^ ((N : ℝ) + p * s)))⁻¹) *
              ((‖x - y‖ₑ ^ ((N : ℝ) + p * s))⁻¹ * ‖u₀ (r • x) - u₀ (r • y)‖ₑ ^ p) := by
            rw [hcan, one_mul]
        _ = ENNReal.ofReal (r ^ ((N : ℝ) + p * s)) *
              ((ENNReal.ofReal (r ^ ((N : ℝ) + p * s)))⁻¹ * (‖x - y‖ₑ ^ ((N : ℝ) + p * s))⁻¹ *
                ‖u₀ (r • x) - u₀ (r • y)‖ₑ ^ p) := by ring
    simp_rw [hker]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      Measure.lintegral_comp_smul (μ := (volume : Measure E))
        (fun y' : E ↦ ‖u₀ (r • x) - u₀ y'‖ₑ ^ p / ‖r • x - y'‖ₑ ^ ((N : ℝ) + p * s)) hr.ne',
      habs, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le, ← Real.rpow_add hr]
    congr 3; ring
  simp only [gagliardoEnergy_def, Measure.restrict_univ]
  dsimp only [N] at hinner
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Measure.lintegral_comp_smul (μ := (volume : Measure E))
      (fun x' : E ↦ ∫⁻ y' : E, ‖u₀ x' - u₀ y'‖ₑ ^ p / ‖x' - y'‖ₑ ^ ((N : ℝ) + p * s) ∂volume)
      hr.ne',
    habs, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le, ← Real.rpow_add hr]
  dsimp only [N]; rw [sub_eq_add_neg]

variable [Nontrivial E]

/-- **Non-vacuity witness:** for `1 ≤ p`, `0 < s < 1`, and `s * p < Module.finrank ℝ E`, the unit
ball `ball (0 : E) 1` admits a nontrivial nonnegative function `u ∈ W_0^{s,p}(ball 0 1)`
belonging to `L^{p_s^*}(E)` with strictly positive Gagliardo seminorm and `L^{p_s^*}` integral. -/
theorem exists_pos_memLp_fracSobolevCritExp_ball_one {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s)
    (hs1 : s < 1) (hsp : s * p < (Module.finrank ℝ E : ℝ)) :
    ∃ u : E → ℝ,
      (∀ x : E, 0 ≤ u x) ∧
      (∃ x ∈ ball (0 : E) 1, 0 < u x) ∧
      MemWspZero p s (ball (0 : E) 1) u ∧
      MemLp u (ENNReal.ofReal (fracSobolevCritExp (Module.finrank ℝ E) p s)) volume ∧
      0 < gagliardoSeminorm p s Set.univ u ∧
      0 < ∫ x : E, |u x| ^ fracSobolevCritExp (Module.finrank ℝ E) p s ∂volume := by
  obtain ⟨u, hu_nn, hu_pos, hu_wsp0, hu_sem⟩ :=
    exists_pos_memWspZero_ball_one (E := E) hp hs0 hs1
  have hu_lp := memLp_critExp_of_memWspZero hp hs0 hsp hu_wsp0
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set pStar : ℝ := fracSobolevCritExp (Module.finrank ℝ E) p s
  have hpStar_pos : 0 < pStar := fracSobolevCritExp_pos hp_pos hs0 hsp
  have hpStar0 : ENNReal.ofReal pStar ≠ 0 := (ENNReal.ofReal_pos.mpr hpStar_pos).ne'
  have hint_pos : 0 < ∫ x : E, |u x| ^ pStar ∂volume := by
    refine lt_of_le_of_ne
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) pStar) fun h0 ↦ ?_
    have hint : Integrable (fun x : E ↦ |u x| ^ pStar) volume := by
      have h0' := hu_lp.integrable_norm_rpow hpStar0 ENNReal.ofReal_ne_top
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hpStar_pos.le] using h0'
    have hae_u : u =ᵐ[volume] 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦
        Real.rpow_nonneg (abs_nonneg _) pStar) hint).mp h0.symm] with x hx
      have hpow : |u x| ^ pStar = 0 := hx
      rwa [Real.rpow_eq_zero (abs_nonneg _) hpStar_pos.ne', abs_eq_zero] at hpow
    have hsem0 : gagliardoSeminorm p s Set.univ u = 0 := by
      rw [gagliardoSeminorm_congr_ae (by simpa using hae_u), gagliardoSeminorm_zero hp_pos]
    linarith
  exact ⟨u, hu_nn, hu_pos, hu_wsp0, hu_lp, hu_sem, hint_pos⟩

/-- **Scaling sharpness:** for `1 ≤ p`, `0 < s < 1`, and `s * p < Module.finrank ℝ E`, no global
Sobolev constant exists for `W^{s,p}(E) ↪ L^q(E)` at any exponent `q > 0` with
`q ≠ fracSobolevCritExp (Module.finrank ℝ E) p s`. -/
theorem not_exists_sobolev_const_of_ne_critExp {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s)
    (hs1 : s < 1) (hsp : s * p < (Module.finrank ℝ E : ℝ)) {q : ℝ} (hq : 0 < q)
    (hq_ne : q ≠ fracSobolevCritExp (Module.finrank ℝ E) p s) :
    ¬ ∃ C : ℝ, ∀ u : E → ℝ, MemWsp p s Set.univ u →
      eLpNorm u (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal C * ENNReal.ofReal (gagliardoSeminorm p s Set.univ u) := by
  rintro ⟨C, hC⟩
  set N : ℕ := Module.finrank ℝ E
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨u₀, _, _, hu₀_wsp0, hu₀_sem⟩ :=
    exists_pos_memWspZero_ball_one (E := E) hp hs0 hs1
  have hu₀_wsp : MemWsp p s Set.univ u₀ := hu₀_wsp0.memWsp_univ
  have hu₀_aem : AEStronglyMeasurable u₀ volume := by
    simpa using hu₀_wsp.memLp.aestronglyMeasurable
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hu₀_eLp_pos : 0 < eLpNorm u₀ (ENNReal.ofReal q) volume := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    have hae0 : u₀ =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff hq0).mp h0
    have hsem0 : gagliardoSeminorm p s Set.univ u₀ = 0 := by
      rw [gagliardoSeminorm_congr_ae (by simpa using hae0), gagliardoSeminorm_zero hp_pos]
    linarith
  by_cases htop : eLpNorm u₀ (ENNReal.ofReal q) volume = ⊤
  · have hbad := hC u₀ hu₀_wsp
    rw [htop, top_le_iff] at hbad
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hbad
  set A : ℝ := (eLpNorm u₀ (ENNReal.ofReal q) volume).toReal
  have hA_pos : 0 < A := ENNReal.toReal_pos hu₀_eLp_pos.ne' htop
  set B : ℝ := gagliardoSeminorm p s Set.univ u₀
  have h_ineq : ∀ r : ℝ, 0 < r →
      r ^ ((N : ℝ) / p - s - (N : ℝ) / q) ≤ (max C 0 * B) / A := by
    intro r hr
    have hu_r_lp : MemLp (fun x : E ↦ u₀ (r • x)) (ENNReal.ofReal p) volume := by
      rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp_pos),
        eLpNorm_comp_smul_eq hu₀_aem hp_pos hr]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simpa using hu₀_wsp.memLp.eLpNorm_lt_top)
    have hu_r_wsp : MemWsp p s Set.univ (fun x : E ↦ u₀ (r • x)) := by
      rw [memWsp_iff, Measure.restrict_univ]
      refine ⟨hu_r_lp, ?_⟩
      rw [gagliardoEnergy_comp_smul_eq hp_pos hs0 hr u₀]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu₀_wsp.gagliardoEnergy_ne_top
    have hle := hC (fun x : E ↦ u₀ (r • x)) hu_r_wsp
    have heLp_r : eLpNorm (fun x : E ↦ u₀ (r • x)) (ENNReal.ofReal q) volume =
        ENNReal.ofReal (r ^ (-(N : ℝ) / q) * A) := by
      rw [eLpNorm_comp_smul_eq hu₀_aem hq hr, ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le,
        ENNReal.ofReal_toReal htop]
    have hsem_r : gagliardoSeminorm p s Set.univ (fun x : E ↦ u₀ (r • x)) =
        r ^ (s - (N : ℝ) / p) * B := by
      rw [gagliardoSeminorm_def, gagliardoEnergy_comp_smul_eq hp_pos hs0 hr u₀,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hr _).le,
        Real.mul_rpow (Real.rpow_pos_of_pos hr _).le ENNReal.toReal_nonneg,
        ← Real.rpow_mul hr.le]
      dsimp only [N, B]; rw [gagliardoSeminorm_def]
      congr 1; congr 1; field_simp [hp_pos.ne']
    have hrhs_eq : ENNReal.ofReal C * ENNReal.ofReal (r ^ (s - (N : ℝ) / p) * B) =
        ENNReal.ofReal (max C 0 * (r ^ (s - (N : ℝ) / p) * B)) := by
      rcases le_total C 0 with hC0 | hC0
      · simp [ENNReal.ofReal_of_nonpos hC0, max_eq_right hC0]
      · rw [max_eq_left hC0, ENNReal.ofReal_mul hC0]
    rw [heLp_r, hsem_r, hrhs_eq] at hle
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
    have hexp_split : r ^ ((N : ℝ) / p - s - (N : ℝ) / q) =
        r ^ (-(N : ℝ) / q) / r ^ (s - (N : ℝ) / p) := by
      rw [← Real.rpow_sub hr]; congr 1; ring
    rw [hexp_split, div_le_iff₀ (Real.rpow_pos_of_pos hr _)]
    calc r ^ (-(N : ℝ) / q)
        = (r ^ (-(N : ℝ) / q) * A) / A := by field_simp [hA_pos.ne']
      _ ≤ (max C 0 * (r ^ (s - (N : ℝ) / p) * B)) / A :=
          div_le_div_of_nonneg_right hreal hA_pos.le
      _ = ((max C 0 * B) / A) * r ^ (s - (N : ℝ) / p) := by ring
  set δ : ℝ := (N : ℝ) / p - s - (N : ℝ) / q
  have hδ : δ ≠ 0 := by
    intro h0
    apply hq_ne
    have h1 : (N : ℝ) / p - s = (N : ℝ) / q := by linarith
    have h2 : ((N : ℝ) / p - s) * (p * q) = (N : ℝ) / q * (p * q) := congrArg (· * (p * q)) h1
    field_simp [hp_pos.ne', hq.ne'] at h2
    rw [fracSobolevCritExp_apply]
    exact eq_div_of_mul_eq (sub_pos.mpr hsp).ne' (by linarith)
  set M₀ : ℝ := (max C 0 * B) / A + 1
  set r₀ : ℝ := (M₀ + 1) ^ (1 / δ)
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (by
    have : 0 ≤ (max C 0 * B) / A := by positivity
    linarith) _
  have hr₀_pow : r₀ ^ δ = M₀ + 1 := by
    dsimp only [r₀]
    rw [← Real.rpow_mul (by
      have : 0 ≤ (max C 0 * B) / A := by positivity
      linarith), one_div_mul_cancel hδ, Real.rpow_one]
  linarith [h_ineq r₀ hr₀_pos]

end Witnesses

end MeasureTheory

end
end
