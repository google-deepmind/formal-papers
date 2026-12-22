module

public import PaperLib.NumberTheory.SelbergDelange.HankelContour
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Contour.Primitive

/-!
# Keyhole-to-Hankel Contour Shift and Monotone Tauberian Differencing

This module proves two reusable analytic-number-theoretic transfer tools used in the
Selberg–Delange method:

1. **Keyhole-to-Hankel contour shift** (`Complex.keyhole_hankel_contour_shift`): for a function
   $H$ holomorphic on an open rectangle $(1 - 2\rho, 5/2) \times (-(T+1), T+1)$ and $\beta > 0$,
   the truncated vertical integral
   $(2\pi)^{-1} \int_{-T}^T H(c + it)(c - 1 + it)^{-\beta} x^{c - 1 + it}\,dt$ shifts onto the
   Hankel singularity integral `Complex.hankelSingularityIntegral ρ H β x` plus top, bottom, and
   left boundary segments.
2. **Monotone Tauberian differencing** (`Real.exists_asymp_of_monotone_integral_asymp` and
   `Real.exists_asymp_of_iterated_monotone_integral`): recovers logarithmic-power asymptotic
   expansions for a monotone function $g_0$ on $[0, \infty)$ from an asymptotic expansion for its
   primitive $g_1(x) = \int_0^x g_0(t)\,dt$ (and iterates $k$ times from $x^{k+1}$ down to $x$).

## Main declarations

* `Complex.keyhole_hankel_contour_shift`: Keyhole contour deformation equating a truncated vertical
  Perron integral to `Complex.hankelSingularityIntegral` plus boundary integrals.
* `Real.exists_asymp_of_monotone_integral_asymp`: One-step monotone differencing halving the
  logarithmic saving exponent $E \mapsto E/2$.
* `Real.exists_asymp_of_iterated_monotone_integral`: $k$-step monotone differencing from
  $x^{k+1}(\log x)^{\alpha - 2^k}$ to $x(\log x)^{\alpha - 1}$ with leading factor $(k+1)!$.
* `Complex.keyhole_hankel_contour_shift_zero`: Non-vacuity check for $H = 0$.
* `Real.monotone_integral_asymp_id`: Concrete check of monotone differencing on $g_0(x) = x$.

## References

* Greg Martin, Chau Nguyen, *The least primary factor of the multiplicative group*,
  arXiv:2403.02548 (2024) (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Set Topology
open scoped ComplexOrder Interval

public section

namespace Complex

private lemma norm_cpow_neg_ofReal {w : ℂ} (hw : w ≠ 0) (β : ℝ) :
    ‖w ^ (-(β : ℂ))‖ = ‖w‖ ^ (-β) := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp, Complex.mul_re, Complex.log_re,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, mul_zero,
    sub_zero, Real.rpow_def_of_pos (norm_pos_iff.mpr hw), mul_comm]

private lemma tendsto_cpow_slit_diff {u β : ℝ} (hu : 0 < u) :
    Tendsto (fun ε : ℝ ↦ (-(u : ℂ) - (ε : ℂ) * I) ^ (-(β : ℂ)) -
        (-(u : ℂ) + (ε : ℂ) * I) ^ (-(β : ℂ))) (𝓝[>] 0)
      (𝓝 (2 * I * sin (Real.pi * β) * (u : ℂ) ^ (-(β : ℂ)))) := by
  have hlim_aux : ∀ s : ℝ, s = 1 ∨ s = -1 →
      Tendsto (fun ε : ℝ ↦ (-(u : ℂ) + ((s * ε : ℝ) : ℂ) * I) ^ (-(β : ℂ))) (𝓝[>] 0)
        (𝓝 ((u : ℂ) ^ (-(β : ℂ)) * exp (-(s * I * Real.pi * β)))) := by
    intro s hs
    let z : ℝ → ℂ := fun ε ↦ -(u : ℂ) + ((s * ε : ℝ) : ℂ) * I
    have hz_lim : Tendsto z (𝓝[>] 0) (𝓝 (-(u : ℂ))) := by
      have h : Continuous z := by dsimp only [z]; fun_prop
      simpa [z] using (h.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hnorm_lim : Tendsto (fun ε ↦ ‖z ε‖) (𝓝[>] 0) (𝓝 u) := by
      simpa [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu] using hz_lim.norm
    have hlog_re : Tendsto (fun ε ↦ Real.log ‖z ε‖) (𝓝[>] 0) (𝓝 (Real.log u)) :=
      (Real.continuousAt_log hu.ne').tendsto.comp hnorm_lim
    have harg_lim : Tendsto (fun ε ↦ (z ε).arg) (𝓝[>] 0) (𝓝 (s * Real.pi)) := by
      have hnum : Tendsto (fun ε : ℝ ↦ (-s) * ε) (𝓝[>] 0) (𝓝 0) := by
        have h : Continuous (fun ε : ℝ ↦ (-s) * ε) := by fun_prop
        simpa using (h.continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have hratio : Tendsto (fun ε ↦ ((-s) * ε) / ‖z ε‖) (𝓝[>] 0) (𝓝 0) := by
        have h := Tendsto.div hnum hnorm_lim hu.ne'
        rwa [zero_div] at h
      have harcsin : Tendsto (fun ε ↦ Real.arcsin (((-s) * ε) / ‖z ε‖) + s * Real.pi)
          (𝓝[>] 0) (𝓝 (s * Real.pi)) := by
        simpa [Real.arcsin_zero, Function.comp_def] using
          (Real.continuous_arcsin.continuousAt.tendsto.comp hratio).add_const (s * Real.pi)
      refine harcsin.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hre : (z ε).re < 0 := by simp [z, hu]
      have him_eq : (-z ε).im = (-s) * ε := by simp [z]
      rcases hs with rfl | rfl
      · rw [Complex.arg_of_re_neg_of_im_nonneg hre (by simp [z]; linarith), him_eq]; ring
      · rw [Complex.arg_of_re_neg_of_im_neg hre (by simp [z]; linarith), him_eq]; ring
    have hlog_lim : Tendsto (fun ε ↦ log (z ε)) (𝓝[>] 0)
        (𝓝 ((Real.log u : ℂ) + ((s * Real.pi : ℝ) : ℂ) * I)) := by
      refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp hlog_re).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp harg_lim).mul_const
          I)).congr' (Eventually.of_forall fun ε ↦ ?_)
      apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
    have hexp_lim := Complex.continuous_exp.continuousAt.tendsto.comp
      (hlog_lim.mul_const (-(β : ℂ)))
    have heq_lim : exp (((Real.log u : ℂ) + ((s * Real.pi : ℝ) : ℂ) * I) * (-(β : ℂ))) =
        (u : ℂ) ^ (-(β : ℂ)) * exp (-(s * I * Real.pi * β)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
        ← Complex.ofReal_log hu.le, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [heq_lim] at hexp_lim
    refine hexp_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    have hne : z ε ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp [z] at this; linarith
    exact (Complex.cpow_def_of_ne_zero hne _).symm
  have hsub := (hlim_aux (-1) (Or.inr rfl)).sub (hlim_aux 1 (Or.inl rfl))
  have hfun_eq : (fun ε : ℝ ↦ (-(u : ℂ) + ((-1 * ε : ℝ) : ℂ) * I) ^ (-(β : ℂ)) -
        (-(u : ℂ) + ((1 * ε : ℝ) : ℂ) * I) ^ (-(β : ℂ))) =
      fun ε : ℝ ↦ (-(u : ℂ) - (ε : ℂ) * I) ^ (-(β : ℂ)) -
        (-(u : ℂ) + (ε : ℂ) * I) ^ (-(β : ℂ)) := by
    ext ε; push_cast; ring_nf
  have hval_eq : (u : ℂ) ^ (-(β : ℂ)) * exp (-((-1 : ℝ) * I * Real.pi * β)) -
        (u : ℂ) ^ (-(β : ℂ)) * exp (-((1 : ℝ) * I * Real.pi * β)) =
      2 * I * sin (Real.pi * β) * (u : ℂ) ^ (-(β : ℂ)) := by
    have hsin : exp (I * Real.pi * β) - exp (-(I * Real.pi * β)) =
        2 * I * sin ((Real.pi : ℂ) * β) := by
      rw [Complex.sin, show -((Real.pi : ℂ) * β) * I = -(I * Real.pi * β) by ring,
        show (Real.pi : ℂ) * β * I = I * Real.pi * β by ring]
      linear_combination -(exp (-(I * Real.pi * β)) - exp (I * Real.pi * β)) * Complex.I_mul_I
    have hexp1 : exp (-((-1 : ℝ) * I * (Real.pi : ℂ) * β)) = exp (I * Real.pi * β) := by
      congr 1; push_cast; ring
    have hexp2 : exp (-((1 : ℝ) * I * (Real.pi : ℂ) * β)) = exp (-(I * Real.pi * β)) := by
      congr 1; push_cast; ring
    rw [hexp1, hexp2]
    linear_combination (u : ℂ) ^ (-(β : ℂ)) * hsin
  rwa [hfun_eq, hval_eq] at hsub

private lemma cpow_circle_point {r θ : ℝ} (hr : 0 < r) (hθ₁ : -Real.pi < θ) (hθ₂ : θ < Real.pi)
    (β : ℝ) :
    ((r : ℂ) * exp (I * θ)) ^ (-(β : ℂ)) * (I * (r : ℂ) * exp (I * θ)) =
      I * (r : ℂ) ^ (1 - (β : ℂ)) * exp (I * (1 - (β : ℂ)) * θ) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hlog : log ((r : ℂ) * exp (I * θ)) = (Real.log r : ℂ) + I * θ := by
    rw [show (r : ℂ) * exp (I * θ) = exp ((Real.log r : ℂ) + I * θ) by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr],
      Complex.log_exp (by simpa using hθ₁) (by simpa using hθ₂.le)]
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr_ne (Complex.exp_ne_zero _)), hlog,
    Complex.cpow_def_of_ne_zero hr_ne, ← Complex.ofReal_log hr.le]
  calc exp (((Real.log r : ℂ) + I * θ) * -(β : ℂ)) * (I * (r : ℂ) * exp (I * θ))
    _ = I * (exp (((Real.log r : ℂ) + I * θ) * -(β : ℂ)) *
          exp (Real.log r) * exp (I * θ)) := by
        rw [← Complex.ofReal_exp, Real.exp_log hr]; ring
    _ = I * exp ((Real.log r : ℂ) * (1 - (β : ℂ)) + I * (1 - (β : ℂ)) * θ) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; ring
    _ = I * exp ((Real.log r : ℂ) * (1 - (β : ℂ))) * exp (I * (1 - (β : ℂ)) * θ) := by
        rw [Complex.exp_add]; ring

private lemma one_add_mul_exp_I_re_im (r θ : ℝ) :
    ((1 : ℂ) + (r : ℂ) * exp (I * θ)).re = 1 + r * Real.cos θ ∧
      ((1 : ℂ) + (r : ℂ) * exp (I * θ)).im = r * Real.sin θ := by
  rw [mul_comm I, Complex.exp_mul_I]
  exact ⟨by simp [← Complex.ofReal_cos, ← Complex.ofReal_sin],
    by simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]⟩

private lemma cos_arcsin_ge_half {ε r : ℝ} (hε : 0 < ε) (hεr : ε < r / 2) :
    1 / 2 ≤ Real.cos (Real.arcsin (ε / r)) := by
  have hr₀ : 0 < r := by linarith
  have h1 : ε / r < 1 / 2 := (div_lt_iff₀ hr₀).mpr (by linarith)
  have h2 : 0 < ε / r := div_pos hε hr₀
  rw [Real.cos_arcsin]
  calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ Real.sqrt (1 - (ε / r) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)

private lemma convex_openRect (a b c d : ℝ) : Convex ℝ (Set.Ioo a b ×ℂ Set.Ioo c d) := by
  intro z hz w hw t s ht hs hts
  have hre : (t • z + s • w).re = t * z.re + s * w.re := by simp
  have him : (t • z + s • w).im = t * z.im + s * w.im := by simp
  refine ⟨?_, ?_⟩
  · change (t • z + s • w).re ∈ Set.Ioo a b
    rw [hre]; exact convex_Ioo a b hz.1 hw.1 ht hs hts
  · change (t • z + s • w).im ∈ Set.Ioo c d
    rw [him]; exact convex_Ioo c d hz.2 hw.2 ht hs hts

private lemma horiz_ftc {U : Set ℂ} {F g : ℂ → ℂ} (hF : ∀ z ∈ U, HasDerivAt F (g z) z)
    (hg : ContinuousOn g U) {a b v : ℝ}
    (hsub : ∀ σ ∈ [[a, b]], (σ : ℂ) + (v : ℂ) * I ∈ U) :
    (∫ σ in a..b, g ((σ : ℂ) + (v : ℂ) * I)) =
      F ((b : ℂ) + (v : ℂ) * I) - F ((a : ℂ) + (v : ℂ) * I) := by
  have hcont : ContinuousOn (fun σ : ℝ ↦ g ((σ : ℂ) + (v : ℂ) * I)) [[a, b]] :=
    hg.comp (f := fun σ : ℝ ↦ (σ : ℂ) + (v : ℂ) * I) (by fun_prop) hsub
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun σ : ℝ ↦ F ((σ : ℂ) + (v : ℂ) * I)) (fun σ hσ ↦ ?_) hcont.intervalIntegrable
  have hγ : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (v : ℂ) * I) 1 σ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := σ)).add_const ((v : ℂ) * I)
  simpa [Function.comp_def] using (hF _ (hsub σ hσ)).comp σ hγ

private lemma vert_ftc {U : Set ℂ} {F g : ℂ → ℂ} (hF : ∀ z ∈ U, HasDerivAt F (g z) z)
    (hg : ContinuousOn g U) {u a b : ℝ}
    (hsub : ∀ t ∈ [[a, b]], (u : ℂ) + (t : ℂ) * I ∈ U) :
    I * (∫ t in a..b, g ((u : ℂ) + (t : ℂ) * I)) =
      F ((u : ℂ) + (b : ℂ) * I) - F ((u : ℂ) + (a : ℂ) * I) := by
  rw [← intervalIntegral.integral_const_mul]
  have hcont : ContinuousOn (fun t : ℝ ↦ I * g ((u : ℂ) + (t : ℂ) * I)) [[a, b]] :=
    continuousOn_const.mul (hg.comp (f := fun t : ℝ ↦ (u : ℂ) + (t : ℂ) * I)
      (by fun_prop) hsub)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ F ((u : ℂ) + (t : ℂ) * I)) (fun t ht ↦ ?_) hcont.intervalIntegrable
  have hγ : HasDerivAt (fun s : ℝ ↦ (u : ℂ) + (s : ℂ) * I) I t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (u : ℂ)
  simpa [Function.comp_def, mul_comm] using (hF _ (hsub t ht)).comp t hγ

private lemma slit_ftc {U : Set ℂ} {F g : ℂ → ℂ} (hF : ∀ z ∈ U, HasDerivAt F (g z) z)
    (hg : ContinuousOn g U) {a b v : ℝ}
    (hsub : ∀ u ∈ [[a, b]], (1 - (u : ℂ)) + (v : ℂ) * I ∈ U) :
    (∫ u in a..b, g ((1 - (u : ℂ)) + (v : ℂ) * I)) =
      F ((1 - (a : ℂ)) + (v : ℂ) * I) - F ((1 - (b : ℂ)) + (v : ℂ) * I) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ -g ((1 - (u : ℂ)) + (v : ℂ) * I)) [[a, b]] :=
    (hg.comp (f := fun u : ℝ ↦ (1 - (u : ℂ)) + (v : ℂ) * I) (by fun_prop) hsub).neg
  have hneg : (∫ u in a..b, -g ((1 - (u : ℂ)) + (v : ℂ) * I)) =
      F ((1 - (b : ℂ)) + (v : ℂ) * I) - F ((1 - (a : ℂ)) + (v : ℂ) * I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ F ((1 - (u : ℂ)) + (v : ℂ) * I)) (fun u hu ↦ ?_)
      hcont.intervalIntegrable
    have hγ : HasDerivAt (fun t : ℝ ↦ (1 - (t : ℂ)) + (v : ℂ) * I) (-1) u := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).const_sub 1).add_const ((v : ℂ) * I)
    simpa [Function.comp_def] using (hF _ (hsub u hu)).comp u hγ
  rw [intervalIntegral.integral_neg] at hneg
  linear_combination -hneg

private lemma arc_ftc {U : Set ℂ} {F g : ℂ → ℂ} (hF : ∀ z ∈ U, HasDerivAt F (g z) z)
    (hg : ContinuousOn g U) {r a b : ℝ}
    (hsub : ∀ θ ∈ [[a, b]], (1 : ℂ) + (r : ℂ) * exp (I * θ) ∈ U) :
    (∫ θ in a..b, g ((1 : ℂ) + (r : ℂ) * exp (I * θ)) * (I * (r : ℂ) * exp (I * θ))) =
      F ((1 : ℂ) + (r : ℂ) * exp (I * b)) - F ((1 : ℂ) + (r : ℂ) * exp (I * a)) := by
  have hcont : ContinuousOn (fun θ : ℝ ↦ g ((1 : ℂ) + (r : ℂ) * exp (I * θ)) *
      (I * (r : ℂ) * exp (I * θ))) [[a, b]] :=
    (hg.comp (f := fun θ : ℝ ↦ (1 : ℂ) + (r : ℂ) * exp (I * θ)) (by fun_prop) hsub).mul
      (by fun_prop)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun θ : ℝ ↦ F ((1 : ℂ) + (r : ℂ) * exp (I * θ))) (fun θ hθ ↦ ?_)
    hcont.intervalIntegrable
  have hγ : HasDerivAt (fun t : ℝ ↦ (1 : ℂ) + (r : ℂ) * exp (I * t))
      (I * (r : ℂ) * exp (I * θ)) θ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ I * (t : ℂ)) I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul I
    refine ((h1.cexp.const_mul (r : ℂ)).const_add 1).congr_deriv (by ring)
  exact (hF _ (hsub θ hθ)).comp θ hγ

private lemma tendsto_split_vertical_integral {h : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hh : IntervalIntegrable h volume (-T) T) :
    Tendsto (fun ε : ℝ ↦ (∫ t in (-T)..(-ε), h t) + ∫ t in ε..T, h t)
      (𝓝[>] 0) (𝓝 (∫ t in (-T)..T, h t)) := by
  have hle : -T ≤ T := by linarith
  have h1 : Tendsto (fun ε : ℝ ↦ ∫ t in (-T)..(-ε), h t)
      (𝓝[>] 0) (𝓝 (∫ t in (-T)..(0 : ℝ), h t)) := by
    have hc0 := (intervalIntegral.continuousOn_primitive_interval' hh
      (by rw [Set.uIcc_of_le hle]; exact ⟨le_rfl, hle⟩)).continuousAt
      (by rw [Set.uIcc_of_le hle]; exact Icc_mem_nhds (by linarith) hT)
    have hneg : Tendsto (fun ε : ℝ ↦ -ε) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
    exact (hc0.tendsto.comp hneg).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun ε : ℝ ↦ ∫ t in ε..T, h t)
      (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..T, h t)) := by
    have hc0 := (intervalIntegral.continuousOn_primitive_interval' hh.symm
      (by rw [Set.uIcc_comm, Set.uIcc_of_le hle]; exact ⟨hle, le_rfl⟩)).continuousAt
      (by rw [Set.uIcc_comm, Set.uIcc_of_le hle]; exact Icc_mem_nhds (by linarith) hT)
    have hneg := hc0.tendsto.neg.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have h2' : Tendsto (fun ε : ℝ ↦ ∫ t in ε..T, h t)
        (𝓝[>] 0) (𝓝 (-∫ t in T..(0 : ℝ), h t)) := by
      refine hneg.congr' (Eventually.of_forall fun ε ↦ ?_)
      dsimp only; rw [intervalIntegral.integral_symm T ε]
    rwa [← intervalIntegral.integral_symm T (0 : ℝ)] at h2'
  have hadd := h1.add h2
  have h0mem : (0 : ℝ) ∈ [[-T, T]] := by rw [Set.uIcc_of_le hle]; exact ⟨by linarith, hT.le⟩
  rwa [intervalIntegral.integral_add_adjacent_intervals
    (hh.mono_set (Set.uIcc_subset_uIcc_left h0mem))
    (hh.mono_set (Set.uIcc_subset_uIcc_right h0mem))] at hadd

private lemma tendsto_slit_rem_zero {H : ℂ → ℂ} {u β x : ℝ} (hβ₀ : 0 < β) (hu : 0 < u)
    (hx0 : 0 < x) (hH_cat : ContinuousAt H (1 - (u : ℂ))) (s : ℝ) :
    Tendsto (fun ε : ℝ ↦
        (H ((1 - (u : ℂ)) + ((s * ε : ℝ) : ℂ) * I) *
            (x : ℂ) ^ (-(u : ℂ) + ((s * ε : ℝ) : ℂ) * I) -
          H (1 - (u : ℂ)) * (x : ℂ) ^ (-(u : ℂ))) *
        (-(u : ℂ) + ((s * ε : ℝ) : ℂ) * I) ^ (-(β : ℂ))) (𝓝[>] 0) (𝓝 0) := by
  have hlin : Tendsto (fun ε : ℝ ↦ ((s * ε : ℝ) : ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ ((s * ε : ℝ) : ℂ) * I) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hH_lim : Tendsto (fun ε : ℝ ↦ H ((1 - (u : ℂ)) + ((s * ε : ℝ) : ℂ) * I))
      (𝓝[>] 0) (𝓝 (H (1 - (u : ℂ)))) := by
    have hadd := hlin.const_add (1 - (u : ℂ))
    rw [add_zero] at hadd
    exact hH_cat.tendsto.comp hadd
  have hx_lim : Tendsto (fun ε : ℝ ↦ (x : ℂ) ^ (-(u : ℂ) + ((s * ε : ℝ) : ℂ) * I))
      (𝓝[>] 0) (𝓝 ((x : ℂ) ^ (-(u : ℂ)))) := by
    have hc : Continuous (fun w : ℂ ↦ (x : ℂ) ^ w) :=
      Continuous.const_cpow continuous_id (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))
    have hadd := hlin.const_add (-(u : ℂ))
    rw [add_zero] at hadd
    exact (hc.continuousAt (x := -(u : ℂ))).tendsto.comp hadd
  have hprod : Tendsto (fun ε : ℝ ↦
      H ((1 - (u : ℂ)) + ((s * ε : ℝ) : ℂ) * I) *
        (x : ℂ) ^ (-(u : ℂ) + ((s * ε : ℝ) : ℂ) * I) -
      H (1 - (u : ℂ)) * (x : ℂ) ^ (-(u : ℂ))) (𝓝[>] 0) (𝓝 0) := by
    have h := (hH_lim.mul hx_lim).sub_const (H (1 - (u : ℂ)) * (x : ℂ) ^ (-(u : ℂ)))
    rwa [sub_self] at h
  refine squeeze_zero_norm' ?_ (by simpa using hprod.norm.mul_const (u ^ (-β)))
  filter_upwards [self_mem_nhdsWithin] with ε _
  rw [norm_mul]
  have hw_ne : -(u : ℂ) + ((s * ε : ℝ) : ℂ) * I ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this; linarith
  have hw_ge : u ≤ ‖-(u : ℂ) + ((s * ε : ℝ) : ℂ) * I‖ := by
    have hre : (-(u : ℂ) + ((s * ε : ℝ) : ℂ) * I).re = -u := by simp
    calc u = |(-(u : ℂ) + ((s * ε : ℝ) : ℂ) * I).re| := by rw [hre, abs_neg, abs_of_pos hu]
      _ ≤ ‖-(u : ℂ) + ((s * ε : ℝ) : ℂ) * I‖ := Complex.abs_re_le_norm _
  rw [norm_cpow_neg_ofReal hw_ne]
  have hβ_neg : -β ≤ 0 := by linarith
  have hpow : ‖-(u : ℂ) + ((s * ε : ℝ) : ℂ) * I‖ ^ (-β) ≤ u ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos hu hw_ge hβ_neg
  have hnn : 0 ≤ ‖H ((1 - (u : ℂ)) + ((s * ε : ℝ) : ℂ) * I) *
      (x : ℂ) ^ (-(u : ℂ) + ((s * ε : ℝ) : ℂ) * I) -
      H (1 - (u : ℂ)) * (x : ℂ) ^ (-(u : ℂ))‖ := norm_nonneg _
  simpa only [Complex.ofReal_mul] using mul_le_mul_of_nonneg_left hpow hnn

private lemma keyhole_eps_identity
    {H : ℂ → ℂ} {β ρ r c T x ε : ℝ}
    (hr₀ : 0 < r) (hrρ : 2 * r < ρ) (hc1 : 1 + r < c) (hc2 : c < 5 / 2)
    (hρ_half : 2 * ρ < 1) (hT : 1 < T) (hx : 1 < x) (hε : 0 < ε) (hεr : ε < r / 2)
    (hH_diff : DifferentiableOn ℂ H
      (Set.Ioo (1 - 2 * ρ) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1))) :
    let g : ℂ → ℂ := fun s ↦ H s * (s - 1) ^ (-(β : ℂ)) * (x : ℂ) ^ (s - 1)
    let hcirc : ℝ → ℂ := fun θ ↦ H (1 + (r : ℂ) * exp (I * θ)) *
      (x : ℂ) ^ ((r : ℂ) * exp (I * θ)) * exp (I * (1 - (β : ℂ)) * θ)
    let α : ℝ := Real.arcsin (ε / r)
    let xε : ℝ := r * Real.cos α
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ((∫ t in (-T)..(-ε), g ((c : ℂ) + t * I)) + ∫ t in ε..T, g ((c : ℂ) + t * I)) =
      (2 * (Real.pi : ℂ) * I)⁻¹ *
          (∫ u in xε..ρ, (g ((1 - (u : ℂ)) - (ε : ℂ) * I) -
            g ((1 - (u : ℂ)) + (ε : ℂ) * I))) +
        ((r : ℂ) ^ (1 - (β : ℂ)) / (2 * Real.pi)) *
          ((∫ θ in -(Real.pi - α)..(-α), hcirc θ) + ∫ θ in α..(Real.pi - α), hcirc θ) +
        (2 * (Real.pi : ℂ) * I)⁻¹ *
          (∫ σ in (1 + xε)..c, (g ((σ : ℂ) - (ε : ℂ) * I) -
            g ((σ : ℂ) + (ε : ℂ) * I))) +
        (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - ρ)..c, g ((σ : ℂ) + T * I)) -
        (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - ρ)..c, g ((σ : ℂ) - T * I)) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ((∫ t in (-T)..(-ε), g (((1 - ρ : ℝ) : ℂ) + t * I)) +
            ∫ t in ε..T, g (((1 - ρ : ℝ) : ℂ) + t * I)) := by
  intro g hcirc α xε
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let U : Set ℂ := Set.Ioo (1 - 2 * ρ) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1)
  let Upos : Set ℂ := Set.Ioo (1 - 2 * ρ) (5 / 2) ×ℂ Set.Ioo 0 (T + 1)
  let Uneg : Set ℂ := Set.Ioo (1 - 2 * ρ) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) 0
  have hg_diff_of : ∀ W : Set ℂ, W ⊆ U → (∀ s ∈ W, s - 1 ∈ Complex.slitPlane) →
      DifferentiableOn ℂ g W := fun W hWU hWslit ↦
    ((hH_diff.mono hWU).mul ((differentiableOn_id.sub_const 1).cpow_const hWslit)).mul
      ((differentiableOn_id.sub_const 1).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne')))
  have hgpos : DifferentiableOn ℂ g Upos :=
    hg_diff_of Upos (fun _ hz ↦ ⟨hz.1, ⟨by linarith [hz.2.1], hz.2.2⟩⟩)
      fun _ hs ↦ Or.inr (by simp [hs.2.1.ne'])
  have hgneg : DifferentiableOn ℂ g Uneg :=
    hg_diff_of Uneg (fun _ hz ↦ ⟨hz.1, ⟨hz.2.1, by linarith [hz.2.2]⟩⟩)
      fun _ hs ↦ Or.inr (by simp [hs.2.2.ne])
  obtain ⟨Fpos, -, hFpos⟩ := (TauCeti.Contour.isExactOn_of_starConvex
    (isOpen_Ioo.reProdIm isOpen_Ioo)
    ((convex_openRect _ _ _ _).starConvex (x := (1 : ℂ) + I)
      ⟨⟨by simp; linarith, by simp; norm_num⟩, ⟨by simp, by simp; linarith⟩⟩) hgpos).with_val_at 0 0
  obtain ⟨Fneg, -, hFneg⟩ := (TauCeti.Contour.isExactOn_of_starConvex
    (isOpen_Ioo.reProdIm isOpen_Ioo)
    ((convex_openRect _ _ _ _).starConvex (x := (1 : ℂ) - I)
      ⟨⟨by simp; linarith, by simp; norm_num⟩, ⟨by simp; linarith, by simp⟩⟩) hgneg).with_val_at 0 0
  have hε_div_lt : ε / r < 1 / 2 := (div_lt_iff₀ hr₀).mpr (by linarith)
  have hε_div_pos : 0 < ε / r := div_pos hε hr₀
  have hsinα : Real.sin α = ε / r := Real.sin_arcsin (by linarith) (by linarith)
  have hα_pos : 0 < α := Real.arcsin_pos.mpr hε_div_pos
  have hα_lt : α < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (by linarith)
  have hxε_pos : 0 < xε := mul_pos hr₀ (by linarith [cos_arcsin_ge_half hε hεr])
  have hxε_le : xε ≤ r := mul_le_of_le_one_right hr₀.le (Real.cos_le_one α)
  have hr_sin : r * Real.sin α = ε := by rw [hsinα]; field_simp [hr₀.ne']
  have hpt1 : (1 : ℂ) + (r : ℂ) * exp (I * α) = ((1 + xε : ℝ) : ℂ) + (ε : ℂ) * I := by
    rw [mul_comm I, Complex.exp_mul_I]
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, xε, hr_sin]
  have hpt2 : (1 : ℂ) + (r : ℂ) * exp (I * ((Real.pi - α : ℝ) : ℂ)) =
      (1 - (xε : ℂ)) + (ε : ℂ) * I := by
    rw [mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_sub, Real.sin_pi_sub]
    apply Complex.ext <;> simp [xε, ← hr_sin]; ring
  have hpt3 : (1 : ℂ) + (r : ℂ) * exp (I * ((-α : ℝ) : ℂ)) =
      ((1 + xε : ℝ) : ℂ) + ((-ε : ℝ) : ℂ) * I := by
    rw [mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    apply Complex.ext <;> simp [xε, ← hr_sin]
  have hpt4 : (1 : ℂ) + (r : ℂ) * exp (I * ((-(Real.pi - α) : ℝ) : ℂ)) =
      (1 - (xε : ℂ)) + ((-ε : ℝ) : ℂ) * I := by
    rw [mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_sub, Real.sin_pi_sub]
    apply Complex.ext <;> simp [xε, ← hr_sin]; ring
  have hUpos_box : ∀ u v : ℝ, 1 - ρ ≤ u → u ≤ c → ε ≤ v → v ≤ T →
      (u : ℂ) + (v : ℂ) * I ∈ Upos := fun _ _ _ _ _ _ ↦
    ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
  have hUneg_box : ∀ u v : ℝ, 1 - ρ ≤ u → u ≤ c → -T ≤ v → v ≤ -ε →
      (u : ℂ) + (v : ℂ) * I ∈ Uneg := fun _ _ _ _ _ _ ↦
    ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
  have hp1 := vert_ftc hFpos hgpos.continuousOn (u := c) (a := ε) (b := T) fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith)] at ht; exact hUpos_box c t (by linarith) le_rfl ht.1 ht.2
  have hp2 := horiz_ftc hFpos hgpos.continuousOn (a := 1 - ρ) (b := c) (v := T) fun σ hσ ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hσ; exact hUpos_box σ T hσ.1 hσ.2 (by linarith) le_rfl
  have hp3 := vert_ftc hFpos hgpos.continuousOn (u := 1 - ρ) (a := ε) (b := T) fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact hUpos_box (1 - ρ) t le_rfl (by linarith) ht.1 ht.2
  have hp4 := slit_ftc hFpos hgpos.continuousOn (a := xε) (b := ρ) (v := ε) fun u hu ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hu
    have h := hUpos_box (1 - u) ε (by linarith [hu.2]) (by linarith [hu.1]) le_rfl (by linarith)
    push_cast at h; exact h
  have hp5 := arc_ftc hFpos hgpos.continuousOn (r := r) (a := α) (b := Real.pi - α) fun θ hθ ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hθ
    obtain ⟨hre, him⟩ := one_add_mul_exp_I_re_im r θ
    have hcos := abs_le.mp (Real.abs_cos_le_one θ)
    exact ⟨⟨by rw [hre]; nlinarith, by rw [hre]; nlinarith⟩,
      ⟨by rw [him]; exact mul_pos hr₀ (Real.sin_pos_of_pos_of_lt_pi (hα_pos.trans_le hθ.1)
          (hθ.2.trans_lt (by linarith))), by rw [him]; nlinarith [Real.sin_le_one θ]⟩⟩
  have hp6 := horiz_ftc hFpos hgpos.continuousOn (a := 1 + xε) (b := c) (v := ε) fun σ hσ ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hσ
    exact hUpos_box σ ε (by linarith [hσ.1]) hσ.2 le_rfl (by linarith)
  have hq1 := vert_ftc hFneg hgneg.continuousOn (u := c) (a := -T) (b := -ε) fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith)] at ht; exact hUneg_box c t (by linarith) le_rfl ht.1 ht.2
  have hq2 := horiz_ftc hFneg hgneg.continuousOn (a := 1 + xε) (b := c) (v := -ε) fun σ hσ ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hσ
    exact hUneg_box σ (-ε) (by linarith [hσ.1]) hσ.2 (by linarith) le_rfl
  have hq3 := arc_ftc hFneg hgneg.continuousOn (r := r) (a := -(Real.pi - α)) (b := -α)
      fun θ hθ ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hθ
    obtain ⟨hre, him⟩ := one_add_mul_exp_I_re_im r θ
    have hcos := abs_le.mp (Real.abs_cos_le_one θ)
    have hsin_neg : Real.sin θ < 0 := by
      have hsp := Real.sin_pos_of_pos_of_lt_pi (x := -θ) (by linarith [hα_pos, hθ.2])
        (by linarith [hα_pos, hθ.1])
      rw [Real.sin_neg] at hsp; linarith
    exact ⟨⟨by rw [hre]; nlinarith, by rw [hre]; nlinarith⟩,
      ⟨by rw [him]; nlinarith [Real.neg_one_le_sin θ],
        by rw [him]; exact mul_neg_of_pos_of_neg hr₀ hsin_neg⟩⟩
  have hq4 := slit_ftc hFneg hgneg.continuousOn (a := xε) (b := ρ) (v := -ε) fun u hu ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hu
    have h := hUneg_box (1 - u) (-ε) (by linarith [hu.2]) (by linarith [hu.1]) (by linarith) le_rfl
    push_cast at h ⊢; exact h
  have hq5 := vert_ftc hFneg hgneg.continuousOn (u := 1 - ρ) (a := -T) (b := -ε) fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact hUneg_box (1 - ρ) t le_rfl (by linarith) ht.1 ht.2
  have hq6 := horiz_ftc hFneg hgneg.continuousOn (a := 1 - ρ) (b := c) (v := -T) fun σ hσ ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hσ; exact hUneg_box σ (-T) hσ.1 hσ.2 le_rfl (by linarith)
  rw [hpt1, hpt2] at hp5
  rw [hpt4, hpt3] at hq3
  have hsum_all :
      I * ((∫ t in (-T)..(-ε), g ((c : ℂ) + t * I)) + ∫ t in ε..T, g ((c : ℂ) + t * I)) =
        ((∫ u in xε..ρ, g ((1 - (u : ℂ)) + ((-ε : ℝ) : ℂ) * I)) -
          ∫ u in xε..ρ, g ((1 - (u : ℂ)) + (ε : ℂ) * I)) +
        ((∫ θ in -(Real.pi - α)..(-α), g (1 + (r : ℂ) * exp (I * θ)) *
            (I * (r : ℂ) * exp (I * θ))) +
          ∫ θ in α..(Real.pi - α), g (1 + (r : ℂ) * exp (I * θ)) *
            (I * (r : ℂ) * exp (I * θ))) +
        ((∫ σ in (1 + xε)..c, g ((σ : ℂ) + ((-ε : ℝ) : ℂ) * I)) -
          ∫ σ in (1 + xε)..c, g ((σ : ℂ) + (ε : ℂ) * I)) +
        (∫ σ in (1 - ρ)..c, g ((σ : ℂ) + (T : ℂ) * I)) -
        (∫ σ in (1 - ρ)..c, g ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) +
        I * ((∫ t in (-T)..(-ε), g (((1 - ρ : ℝ) : ℂ) + t * I)) +
          ∫ t in ε..T, g (((1 - ρ : ℝ) : ℂ) + t * I)) := by
    have h1ρ : (1 - (ρ : ℂ)) = ((1 - ρ : ℝ) : ℂ) := by push_cast; rfl
    rw [h1ρ] at hp4 hq4
    push_cast at hp1 hp2 hp3 hp4 hp5 hp6 hq1 hq2 hq3 hq4 hq5 hq6 ⊢
    linear_combination hp1 - hp2 - hp3 + hp4 - hp5 + hp6 + hq1 - hq2 - hq3 - hq4 - hq5 + hq6
  have harc_rw : ∀ a b : ℝ, -Real.pi < a → b < Real.pi → a ≤ b →
      (∫ θ in a..b, g (1 + (r : ℂ) * exp (I * θ)) * (I * (r : ℂ) * exp (I * θ))) =
        I * (r : ℂ) ^ (1 - (β : ℂ)) * ∫ θ in a..b, hcirc θ := fun a b ha hb hab ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le hab] at hθ; dsimp only [g, hcirc]; rw [add_sub_cancel_left]
    linear_combination H (1 + (r : ℂ) * exp (I * θ)) * (x : ℂ) ^ ((r : ℂ) * exp (I * θ)) *
      cpow_circle_point hr₀ (ha.trans_le hθ.1) (hθ.2.trans_lt hb) β
  rw [harc_rw (-(Real.pi - α)) (-α) (by linarith) (by linarith) (by linarith),
    harc_rw α (Real.pi - α) (by linarith) (by linarith) (by linarith)] at hsum_all
  have hslit_int : ∀ v : ℝ, v ≠ 0 → |v| ≤ r / 2 →
      IntervalIntegrable (fun u : ℝ ↦ g ((1 - (u : ℂ)) + (v : ℂ) * I)) volume xε ρ := by
    intro v hv hvle
    exact ((hg_diff_of (U ∩ {z | z.im ≠ 0}) Set.inter_subset_left
      (fun _ hs ↦ Or.inr (by simpa using hs.2))).continuousOn.comp
        (f := fun u : ℝ ↦ (1 - (u : ℂ)) + (v : ℂ) * I) (by fun_prop) fun u hu ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hu
      exact ⟨⟨⟨by simp; linarith [hu.2], by simp; linarith [hu.1]⟩,
        ⟨by simp; linarith [(abs_le.mp hvle).1], by simp; linarith [(abs_le.mp hvle).2]⟩⟩,
        by simpa using hv⟩).intervalIntegrable
  have hright_int : ∀ v : ℝ, v ≠ 0 → |v| ≤ r / 2 →
      IntervalIntegrable (fun σ : ℝ ↦ g ((σ : ℂ) + (v : ℂ) * I)) volume (1 + xε) c := by
    intro v hv hvle
    exact ((hg_diff_of (U ∩ {z | z.im ≠ 0}) Set.inter_subset_left
      (fun _ hs ↦ Or.inr (by simpa using hs.2))).continuousOn.comp
        (f := fun σ : ℝ ↦ (σ : ℂ) + (v : ℂ) * I) (by fun_prop) fun σ hσ ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hσ
      exact ⟨⟨⟨by simp; linarith [hσ.1], by simp; linarith [hσ.2]⟩,
        ⟨by simp; linarith [(abs_le.mp hvle).1], by simp; linarith [(abs_le.mp hvle).2]⟩⟩,
        by simpa using hv⟩).intervalIntegrable
  rw [← intervalIntegral.integral_sub
        (hslit_int (-ε) (by linarith) (by rw [abs_neg, abs_of_pos hε]; linarith))
        (hslit_int ε hε.ne' (by rw [abs_of_pos hε]; linarith)),
      ← intervalIntegral.integral_sub
        (hright_int (-ε) (by linarith) (by rw [abs_neg, abs_of_pos hε]; linarith))
        (hright_int ε hε.ne' (by rw [abs_of_pos hε]; linarith))] at hsum_all
  have hneg_simp : ∀ a b : ℂ, a + (-b) * I = a - b * I := fun _ _ ↦ by ring
  simp only [Complex.ofReal_neg, hneg_simp] at hsum_all
  have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hmul := congr_arg ((2 * (Real.pi : ℂ) * I)⁻¹ * ·) hsum_all
  have hsimp1 : (2 * (Real.pi : ℂ) * I)⁻¹ * (I * (
      (∫ t in (-T)..(-ε), g ((c : ℂ) + t * I)) + ∫ t in ε..T, g ((c : ℂ) + t * I))) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ((∫ t in (-T)..(-ε), g ((c : ℂ) + t * I)) + ∫ t in ε..T, g ((c : ℂ) + t * I)) := by
    push_cast; field_simp
  rw [hsimp1] at hmul; rw [hmul]; push_cast; field_simp

private lemma tendsto_arcsin_div_zero (r : ℝ) :
    Tendsto (fun ε : ℝ ↦ Real.arcsin (ε / r)) (𝓝[>] 0) (𝓝 0) := by
  have hdiv : Tendsto (fun ε : ℝ ↦ ε / r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_id.div_const r).continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa [Real.arcsin_zero, Function.comp_def] using
    Real.continuous_arcsin.continuousAt.tendsto.comp hdiv

private lemma keyhole_right_limit
    {H : ℂ → ℂ} {β ρ r c T x : ℝ}
    (hr₀ : 0 < r) (hrρ : 2 * r < ρ) (hc1 : 1 + r < c) (hc2 : c < 5 / 2)
    (hρ_half : 2 * ρ < 1) (hT : 1 < T) (hx : 1 < x)
    (hH_diff : DifferentiableOn ℂ H
      (Set.Ioo (1 - 2 * ρ) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1))) :
    let g : ℂ → ℂ := fun s ↦ H s * (s - 1) ^ (-(β : ℂ)) * (x : ℂ) ^ (s - 1)
    Tendsto (fun ε : ℝ ↦ (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∫ σ in (1 + r * Real.cos (Real.arcsin (ε / r)))..c,
          (g ((σ : ℂ) - (ε : ℂ) * I) - g ((σ : ℂ) + (ε : ℂ) * I)))
      (𝓝[>] 0) (𝓝 0) := by
  intro g
  have hx0 : 0 < x := zero_lt_one.trans hx
  let U : Set ℂ := Set.Ioo (1 - 2 * ρ) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1)
  have hg_pos : DifferentiableOn ℂ g (U ∩ {s | 0 < (s - 1).re}) :=
    ((hH_diff.mono Set.inter_subset_left).mul ((differentiableOn_id.sub_const 1).cpow_const
      fun _ hs ↦ Or.inl hs.2)).mul ((differentiableOn_id.sub_const 1).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne')))
  let K_r : Set ℂ := Set.Icc (1 + r / 2) c ×ℂ Set.Icc (-(r / 2)) (r / 2)
  have hg_Kr : ContinuousOn g K_r :=
    hg_pos.continuousOn.mono fun _ hs ↦
      ⟨⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
        ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩, by simp; linarith [hs.1.1]⟩
  obtain ⟨M_r, hMr⟩ := (isCompact_Icc.reProdIm isCompact_Icc).bddAbove_image hg_Kr.norm
  have hxε_lim : Tendsto (fun ε : ℝ ↦ r * Real.cos (Real.arcsin (ε / r))) (𝓝[>] 0) (𝓝 r) := by
    simpa [Function.comp_def] using
      (Real.continuous_cos.continuousAt.tendsto.comp (tendsto_arcsin_div_zero r)).const_mul r
  have hcont_r : ∀ ε : ℝ, 0 < ε → ε < r / 2 → ContinuousOn (fun σ : ℝ ↦
      g ((σ : ℂ) - (ε : ℂ) * I) - g ((σ : ℂ) + (ε : ℂ) * I))
      (Set.Icc (1 + r / 2) c) := fun ε hε1 hε2 ↦
    (hg_Kr.comp (f := fun σ : ℝ ↦ (σ : ℂ) - (ε : ℂ) * I) (by fun_prop) fun _ hσ ↦
      ⟨⟨by simp; linarith [hσ.1], by simp; linarith [hσ.2]⟩,
        ⟨by simp; linarith, by simp; linarith⟩⟩).sub
    (hg_Kr.comp (f := fun σ : ℝ ↦ (σ : ℂ) + (ε : ℂ) * I) (by fun_prop) fun _ hσ ↦
      ⟨⟨by simp; linarith [hσ.1], by simp; linarith [hσ.2]⟩,
        ⟨by simp; linarith, by simp; linarith⟩⟩)
  have hbd_r : ∀ ε : ℝ, 0 < ε → ε < r / 2 → ∀ σ ∈ Set.Icc (1 + r / 2) c,
      ‖g ((σ : ℂ) - (ε : ℂ) * I) - g ((σ : ℂ) + (ε : ℂ) * I)‖ ≤
        2 * max M_r 0 := fun ε hε1 hε2 σ hσ ↦ by
    have h1 : ‖g ((σ : ℂ) - (ε : ℂ) * I)‖ ≤ max M_r 0 :=
      (hMr ⟨_, ⟨⟨by simp; linarith [hσ.1], by simp; linarith [hσ.2]⟩,
        ⟨by simp; linarith, by simp; linarith⟩⟩, rfl⟩).trans (le_max_left _ _)
    have h2 : ‖g ((σ : ℂ) + (ε : ℂ) * I)‖ ≤ max M_r 0 :=
      (hMr ⟨_, ⟨⟨by simp; linarith [hσ.1], by simp; linarith [hσ.2]⟩,
        ⟨by simp; linarith, by simp; linarith⟩⟩, rfl⟩).trans (le_max_left _ _)
    exact (norm_sub_le _ _).trans (by linarith)
  have hfixed : Tendsto (fun ε : ℝ ↦ ∫ σ in (1 + r)..c,
        (g ((σ : ℂ) - (ε : ℂ) * I) - g ((σ : ℂ) + (ε : ℂ) * I)))
      (𝓝[>] 0) (𝓝 0) := by
    rw [show (0 : ℂ) = ∫ _σ in Set.Ioc (1 + r) c, (0 : ℂ) by simp]
    simp_rw [intervalIntegral.integral_of_le hc1.le]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ 2 * max M_r 0) ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hr₀)] with ε hε
      exact ((hcont_r ε hε.1 hε.2).mono (Set.Ioc_subset_Icc_self.trans
        (Set.Icc_subset_Icc_left (by linarith)))).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hr₀)] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
      exact hbd_r ε hε.1 hε.2 σ ⟨by linarith [hσ.1], hσ.2⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
      have hcat : ContinuousAt g (σ : ℂ) :=
        hg_pos.continuousOn.continuousAt (((isOpen_Ioo.reProdIm isOpen_Ioo).inter
          (isOpen_lt continuous_const (Complex.continuous_re.comp
            (continuous_id.sub continuous_const)))).mem_nhds
          ⟨⟨⟨by simp; linarith [hσ.1], by simp; linarith [hσ.2]⟩,
            ⟨by simp; linarith, by simp; linarith⟩⟩, by simp; linarith [hσ.1]⟩)
      have hc1' : Tendsto (fun ε : ℝ ↦ (σ : ℂ) - (ε : ℂ) * I) (𝓝[>] 0) (𝓝 (σ : ℂ)) := by
        have hc : Continuous (fun ε : ℝ ↦ (σ : ℂ) - (ε : ℂ) * I) := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have hc2' : Tendsto (fun ε : ℝ ↦ (σ : ℂ) + (ε : ℂ) * I) (𝓝[>] 0) (𝓝 (σ : ℂ)) := by
        have hc : Continuous (fun ε : ℝ ↦ (σ : ℂ) + (ε : ℂ) * I) := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [Function.comp_def] using (hcat.tendsto.comp hc1').sub (hcat.tendsto.comp hc2')
  have htail : Tendsto (fun ε : ℝ ↦ ∫ σ in (1 + r * Real.cos (Real.arcsin (ε / r)))..(1 + r),
        (g ((σ : ℂ) - (ε : ℂ) * I) - g ((σ : ℂ) + (ε : ℂ) * I)))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using (hxε_lim.const_sub r).const_mul (2 * max M_r 0))
    filter_upwards [Ioo_mem_nhdsGT (half_pos hr₀)] with ε hε
    have hcos_ge := cos_arcsin_ge_half hε.1 hε.2
    have hxε_le : r * Real.cos (Real.arcsin (ε / r)) ≤ r :=
      mul_le_of_le_one_right hr₀.le (Real.cos_le_one _)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * max M_r 0)
      fun σ hσ ↦ ?_).trans_eq ?_
    · rw [Set.uIoc_of_le (by linarith)] at hσ
      exact hbd_r ε hε.1 hε.2 σ ⟨by nlinarith [hσ.1], by linarith [hσ.2]⟩
    · rw [show (1 + r) - (1 + r * Real.cos (Real.arcsin (ε / r))) =
        r - r * Real.cos (Real.arcsin (ε / r)) by ring, abs_of_nonneg (by linarith)]
  have hcomb := (htail.add hfixed).const_mul ((2 * (Real.pi : ℂ) * I)⁻¹)
  simp only [add_zero, mul_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hr₀)] with ε hε
  have hcos_ge := cos_arcsin_ge_half hε.1 hε.2
  have hxε_le : r * Real.cos (Real.arcsin (ε / r)) ≤ r :=
    mul_le_of_le_one_right hr₀.le (Real.cos_le_one _)
  have hsub1 : [[1 + r * Real.cos (Real.arcsin (ε / r)), 1 + r]] ⊆ Set.Icc (1 + r / 2) c := by
    rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by nlinarith) hc1.le
  have hsub2 : [[1 + r, c]] ⊆ Set.Icc (1 + r / 2) c := by
    rw [Set.uIcc_of_le hc1.le]; exact Set.Icc_subset_Icc (by linarith) le_rfl
  congr 1
  exact intervalIntegral.integral_add_adjacent_intervals
    ((hcont_r ε hε.1 hε.2).mono hsub1).intervalIntegrable
    ((hcont_r ε hε.1 hε.2).mono hsub2).intervalIntegrable

private lemma keyhole_slit_limit
    {H : ℂ → ℂ} {β ρ r T x : ℝ}
    (hβ₀ : 0 < β) (hr₀ : 0 < r) (hrρ : 2 * r < ρ) (hρ_half : 2 * ρ < 1) (hT : 1 < T) (hx : 1 < x)
    (hH_diff : DifferentiableOn ℂ H
      (Set.Ioo (1 - 2 * ρ) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1))) :
    let g : ℂ → ℂ := fun s ↦ H s * (s - 1) ^ (-(β : ℂ)) * (x : ℂ) ^ (s - 1)
    Tendsto (fun ε : ℝ ↦ (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∫ u in (r * Real.cos (Real.arcsin (ε / r)))..ρ,
          (g ((1 - (u : ℂ)) - (ε : ℂ) * I) - g ((1 - (u : ℂ)) + (ε : ℂ) * I)))
      (𝓝[>] 0) (𝓝 (sin (Real.pi * (β : ℂ)) / Real.pi *
        ∫ u in r..ρ, H (1 - (u : ℂ)) * (u : ℂ) ^ (-(β : ℂ)) * (x : ℂ) ^ (-(u : ℂ)))) := by
  intro g
  have hx0 : 0 < x := zero_lt_one.trans hx
  let U : Set ℂ := Set.Ioo (1 - 2 * ρ) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1)
  have hg_im : DifferentiableOn ℂ g (U ∩ {s | s.im ≠ 0}) :=
    ((hH_diff.mono Set.inter_subset_left).mul ((differentiableOn_id.sub_const 1).cpow_const
      fun _ hs ↦ Or.inr (by simpa using hs.2))).mul ((differentiableOn_id.sub_const 1).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne')))
  have hH_sub : Set.Icc (1 - ρ) (1 - r / 2) ×ℂ Set.Icc (-(r / 2)) (r / 2) ⊆ U := fun _ hs ↦
    ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩, ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
  obtain ⟨M_H, hMH⟩ := (isCompact_Icc.reProdIm isCompact_Icc).bddAbove_image
    (hH_diff.continuousOn.mono hH_sub).norm
  let M_s : ℝ := max M_H 0 * (r / 2) ^ (-β)
  have hxε_lim : Tendsto (fun ε : ℝ ↦ r * Real.cos (Real.arcsin (ε / r))) (𝓝[>] 0) (𝓝 r) := by
    simpa [Function.comp_def] using
      (Real.continuous_cos.continuousAt.tendsto.comp (tendsto_arcsin_div_zero r)).const_mul r
  have hcont_s : ∀ ε : ℝ, 0 < ε → ε < r / 2 → ContinuousOn (fun u : ℝ ↦
      g ((1 - (u : ℂ)) - (ε : ℂ) * I) - g ((1 - (u : ℂ)) + (ε : ℂ) * I))
      (Set.Icc (r / 2) ρ) := fun ε hε1 hε2 ↦
    (hg_im.continuousOn.comp (f := fun u : ℝ ↦ (1 - (u : ℂ)) - (ε : ℂ) * I) (by fun_prop)
      fun _ hu ↦ ⟨⟨⟨by simp; linarith [hu.2], by simp; linarith [hu.1]⟩,
        ⟨by simp; linarith, by simp; linarith⟩⟩, by simp [hε1.ne']⟩).sub
    (hg_im.continuousOn.comp (f := fun u : ℝ ↦ (1 - (u : ℂ)) + (ε : ℂ) * I) (by fun_prop)
      fun _ hu ↦ ⟨⟨⟨by simp; linarith [hu.2], by simp; linarith [hu.1]⟩,
        ⟨by simp; linarith, by simp; linarith⟩⟩, by simp [hε1.ne']⟩)
  have hMs_bound : ∀ ε : ℝ, 0 < ε → ε < r / 2 → ∀ u : ℝ, r / 2 ≤ u → u ≤ ρ →
      ‖g ((1 - (u : ℂ)) - (ε : ℂ) * I) - g ((1 - (u : ℂ)) + (ε : ℂ) * I)‖ ≤
        2 * M_s := fun ε hε hεr u hu1 hu2 ↦ by
    have hsingle : ∀ s : ℝ, |s| = ε → ‖g ((1 - (u : ℂ)) + (s : ℂ) * I)‖ ≤ M_s := by
      intro s hs
      have hs_le : |s| ≤ r / 2 := hs ▸ hεr.le
      have hH_le : ‖H ((1 - (u : ℂ)) + (s : ℂ) * I)‖ ≤ max M_H 0 :=
        (hMH ⟨_, ⟨⟨by simp; linarith, by simp; linarith⟩,
          ⟨by simp; linarith [(abs_le.mp hs_le).1], by simp; linarith [(abs_le.mp hs_le).2]⟩⟩,
          rfl⟩).trans (le_max_left _ _)
      have hw_ne : (1 - (u : ℂ)) + (s : ℂ) * I - 1 ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp at this; linarith
      have hw_ge : r / 2 ≤ ‖(1 - (u : ℂ)) + (s : ℂ) * I - 1‖ := by
        have hre : ((1 - (u : ℂ)) + (s : ℂ) * I - 1).re = -u := by simp
        calc r / 2 ≤ u := hu1
          _ = |((1 - (u : ℂ)) + (s : ℂ) * I - 1).re| := by
              rw [hre, abs_neg, abs_of_pos (by linarith)]
          _ ≤ ‖(1 - (u : ℂ)) + (s : ℂ) * I - 1‖ := Complex.abs_re_le_norm _
      have hx_le : ‖(x : ℂ) ^ ((1 - (u : ℂ)) + (s : ℂ) * I - 1)‖ ≤ 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0,
          show ((1 - (u : ℂ)) + (s : ℂ) * I - 1).re = -u by simp]
        exact Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith)
      dsimp only [g, M_s]
      rw [norm_mul, norm_mul, norm_cpow_neg_ofReal hw_ne]
      calc ‖H ((1 - (u : ℂ)) + (s : ℂ) * I)‖ *
            ‖(1 - (u : ℂ)) + (s : ℂ) * I - 1‖ ^ (-β) *
            ‖(x : ℂ) ^ ((1 - (u : ℂ)) + (s : ℂ) * I - 1)‖
        _ ≤ max M_H 0 * (r / 2) ^ (-β) * 1 := mul_le_mul (mul_le_mul hH_le
            (Real.rpow_le_rpow_of_nonpos (half_pos hr₀) hw_ge (by linarith))
            (by positivity) (le_max_right _ _)) hx_le (norm_nonneg _) (by positivity)
        _ = max M_H 0 * (r / 2) ^ (-β) := mul_one _
    have h1 := hsingle (-ε) (by rw [abs_neg, abs_of_pos hε])
    have h2 := hsingle ε (abs_of_pos hε)
    simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h1
    exact (norm_sub_le _ _).trans (by linarith)
  have hfixed : Tendsto (fun ε : ℝ ↦ ∫ u in r..ρ,
        (g ((1 - (u : ℂ)) - (ε : ℂ) * I) - g ((1 - (u : ℂ)) + (ε : ℂ) * I)))
      (𝓝[>] 0) (𝓝 (∫ u in r..ρ, 2 * I * sin (Real.pi * (β : ℂ)) *
        (H (1 - (u : ℂ)) * (u : ℂ) ^ (-(β : ℂ)) * (x : ℂ) ^ (-(u : ℂ))))) := by
    simp_rw [intervalIntegral.integral_of_le (by linarith : r ≤ ρ)]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ 2 * M_s) ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hr₀)] with ε hε
      exact ((hcont_s ε hε.1 hε.2).mono (Set.Ioc_subset_Icc_self.trans
        (Set.Icc_subset_Icc_left (by linarith)))).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hr₀)] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact hMs_bound ε hε.1 hε.2 u (by linarith [hu.1]) hu.2
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu_pos : 0 < u := hr₀.trans hu.1
      have hH_cat : ContinuousAt H (1 - (u : ℂ)) :=
        hH_diff.continuousOn.continuousAt ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds
          ⟨⟨by simp; linarith [hu.2], by simp; linarith [hu.1]⟩,
            ⟨by simp; linarith, by simp; linarith⟩⟩)
      have hrem_neg := tendsto_slit_rem_zero hβ₀ hu_pos hx0 hH_cat (-1)
      have hrem_pos := tendsto_slit_rem_zero hβ₀ hu_pos hx0 hH_cat 1
      have hmain := (((tendsto_cpow_slit_diff (β := β) hu_pos).const_mul
        (H (1 - (u : ℂ)) * (x : ℂ) ^ (-(u : ℂ)))).add hrem_neg).sub hrem_pos
      simp only [add_zero, sub_zero] at hmain
      have hlim_eq : H (1 - (u : ℂ)) * (x : ℂ) ^ (-(u : ℂ)) *
          (2 * I * sin (Real.pi * (β : ℂ)) * (u : ℂ) ^ (-(β : ℂ))) =
          2 * I * sin (Real.pi * (β : ℂ)) *
            (H (1 - (u : ℂ)) * (u : ℂ) ^ (-(β : ℂ)) * (x : ℂ) ^ (-(u : ℂ))) := by ring
      rw [hlim_eq] at hmain
      refine hmain.congr' (Eventually.of_forall fun ε ↦ ?_)
      dsimp only [g]
      have h1 : (1 - (u : ℂ)) - (ε : ℂ) * I - 1 = -(u : ℂ) - (ε : ℂ) * I := by ring
      have h2 : (1 - (u : ℂ)) + (ε : ℂ) * I - 1 = -(u : ℂ) + (ε : ℂ) * I := by ring
      have h3 : (((-1 : ℝ) * ε : ℝ) : ℂ) * I = -((ε : ℂ) * I) := by push_cast; ring
      have h4 : (((1 : ℝ) * ε : ℝ) : ℂ) * I = (ε : ℂ) * I := by push_cast; ring
      rw [h1, h2, h3, h4]; ring
  have htail : Tendsto (fun ε : ℝ ↦ ∫ u in (r * Real.cos (Real.arcsin (ε / r)))..r,
        (g ((1 - (u : ℂ)) - (ε : ℂ) * I) - g ((1 - (u : ℂ)) + (ε : ℂ) * I)))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (hxε_lim.const_sub r).const_mul (2 * M_s))
    filter_upwards [Ioo_mem_nhdsGT (half_pos hr₀)] with ε hε
    have hcos_ge := cos_arcsin_ge_half hε.1 hε.2
    have hxε_le : r * Real.cos (Real.arcsin (ε / r)) ≤ r :=
      mul_le_of_le_one_right hr₀.le (Real.cos_le_one _)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * M_s)
      fun u hu ↦ ?_).trans_eq ?_
    · rw [Set.uIoc_of_le hxε_le] at hu
      exact hMs_bound ε hε.1 hε.2 u (by nlinarith [hu.1]) (by linarith [hu.2])
    · rw [abs_of_nonneg (by linarith)]
  have hcomb := (htail.add hfixed).const_mul ((2 * (Real.pi : ℂ) * I)⁻¹)
  rw [zero_add, intervalIntegral.integral_const_mul] at hcomb
  have hcoeff : (2 * (Real.pi : ℂ) * I)⁻¹ *
      (2 * I * sin (Real.pi * (β : ℂ)) *
        ∫ u in r..ρ, H (1 - (u : ℂ)) * (u : ℂ) ^ (-(β : ℂ)) * (x : ℂ) ^ (-(u : ℂ))) =
      sin (Real.pi * (β : ℂ)) / Real.pi *
        ∫ u in r..ρ, H (1 - (u : ℂ)) * (u : ℂ) ^ (-(β : ℂ)) * (x : ℂ) ^ (-(u : ℂ)) := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp
  rw [hcoeff] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hr₀)] with ε hε
  have hcos_ge := cos_arcsin_ge_half hε.1 hε.2
  have hxε_le : r * Real.cos (Real.arcsin (ε / r)) ≤ r :=
    mul_le_of_le_one_right hr₀.le (Real.cos_le_one _)
  have hsub1 : [[r * Real.cos (Real.arcsin (ε / r)), r]] ⊆ Set.Icc (r / 2) ρ := by
    rw [Set.uIcc_of_le hxε_le]; exact Set.Icc_subset_Icc (by nlinarith) (by linarith)
  have hsub2 : [[r, ρ]] ⊆ Set.Icc (r / 2) ρ := by
    rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) le_rfl
  congr 1
  exact intervalIntegral.integral_add_adjacent_intervals
    ((hcont_s ε hε.1 hε.2).mono hsub1).intervalIntegrable
    ((hcont_s ε hε.1 hε.2).mono hsub2).intervalIntegrable

/-- Keyhole-to-Hankel contour shift: if $H$ is holomorphic on the open rectangle
$(1 - 2\rho, 5/2) \times (-(T+1), T+1)$ and $r = (\log x)^{-1}$ satisfies
$0 < 2r < \rho < 1/2$, $1 + r < c < 5/2$, $1 < T$, $1 < x$, and $\beta > 0$, then the truncated
vertical integral of $g(s) = H(s) (s - 1)^{-\beta} x^{s - 1}$ along $\mathrm{Re}(s) = c$ equals
`Complex.hankelSingularityIntegral ρ H β x` plus the top, bottom, and left boundary integrals. -/
theorem keyhole_hankel_contour_shift
    {H : ℂ → ℂ} {β ρ r c T x : ℝ}
    (hβ₀ : 0 < β) (hr₀ : 0 < r) (hrρ : 2 * r < ρ) (hc1 : 1 + r < c) (hc2 : c < 5 / 2)
    (hρ_half : 2 * ρ < 1) (hT : 1 < T) (hx : 1 < x) (hr_eq : r = (Real.log x)⁻¹)
    (hH_diff : DifferentiableOn ℂ H
      (Set.Ioo (1 - 2 * ρ) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1))) :
    let g : ℂ → ℂ := fun s ↦ H s * (s - 1) ^ (-(β : ℂ)) * (x : ℂ) ^ (s - 1)
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -T..T, g ((c : ℂ) + t * I)) =
      hankelSingularityIntegral ρ H (β : ℂ) x +
        (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - ρ)..c, g ((σ : ℂ) + T * I)) -
        (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - ρ)..c, g ((σ : ℂ) - T * I)) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -T..T, g (((1 - ρ : ℝ) : ℂ) + t * I)) := by
  intro g
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hρ0 : 0 < ρ := by linarith
  let U : Set ℂ := Set.Ioo (1 - 2 * ρ) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1)
  have hg_diff_of : ∀ W : Set ℂ, W ⊆ U → (∀ s ∈ W, s - 1 ∈ Complex.slitPlane) →
      DifferentiableOn ℂ g W := fun W hWU hWslit ↦
    ((hH_diff.mono hWU).mul ((differentiableOn_id.sub_const 1).cpow_const hWslit)).mul
      ((differentiableOn_id.sub_const 1).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne')))
  have hgc_int : IntervalIntegrable (fun t : ℝ ↦ g ((c : ℂ) + t * I)) volume (-T) T :=
    ((hg_diff_of (U ∩ {s | 0 < (s - 1).re}) Set.inter_subset_left
      (fun _ hs ↦ Or.inl hs.2)).continuousOn.comp
        (f := fun t : ℝ ↦ (c : ℂ) + t * I) (by fun_prop) fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact ⟨⟨⟨by simp; linarith, by simp; linarith⟩,
        ⟨by simp; linarith [ht.1], by simp; linarith [ht.2]⟩⟩,
        by simp; linarith⟩).intervalIntegrable
  have hLHS_lim := (tendsto_split_vertical_integral (by linarith) hgc_int).const_mul
    (((2 * Real.pi : ℝ) : ℂ)⁻¹)
  have hg_left_int : IntervalIntegrable (fun t : ℝ ↦ g (((1 - ρ : ℝ) : ℂ) + t * I))
      volume (-T) T := by
    have hH_sub : Set.Icc (1 - ρ) (1 - ρ) ×ℂ Set.Icc (-T) T ⊆ U := fun _ hs ↦
      ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩, ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
    obtain ⟨M_H, hMH⟩ := (isCompact_Icc.reProdIm isCompact_Icc).bddAbove_image
      (hH_diff.continuousOn.mono hH_sub).norm
    have hpiece : ∀ a b : ℝ, -T ≤ a → b ≤ T → a < b → (0 : ℝ) ∉ Set.Ioo a b →
        IntervalIntegrable (fun t : ℝ ↦ g (((1 - ρ : ℝ) : ℂ) + t * I)) volume a b := by
      intro a b ha hb hab h0
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
      have hcont : ContinuousOn (fun t : ℝ ↦ g (((1 - ρ : ℝ) : ℂ) + t * I)) (Set.Ioo a b) :=
        (hg_diff_of (U ∩ {s | s.im ≠ 0}) Set.inter_subset_left
          (fun _ hs ↦ Or.inr (by simpa using hs.2))).continuousOn.comp
            (f := fun t : ℝ ↦ ((1 - ρ : ℝ) : ℂ) + t * I) (by fun_prop) fun t ht ↦
          ⟨⟨⟨by simp; linarith, by simp; linarith⟩,
            ⟨by simp; linarith [ha, ht.1], by simp; linarith [hb, ht.2]⟩⟩,
            by
              have him : (((1 - ρ : ℝ) : ℂ) + (t : ℂ) * I).im = t := by simp
              intro h; apply h0
              have h' : t = 0 := by simpa [him] using h
              rwa [← h']⟩
      refine (integrableOn_const (C := max M_H 0 * ρ ^ (-β) * x ^ (-ρ))
        (hs := measure_Ioo_lt_top.ne)).mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hH_le : ‖H (((1 - ρ : ℝ) : ℂ) + t * I)‖ ≤ max M_H 0 :=
        (hMH ⟨_, ⟨⟨by simp, by simp⟩,
          ⟨by simp; linarith [ha, ht.1], by simp; linarith [hb, ht.2]⟩⟩, rfl⟩).trans
          (le_max_left _ _)
      have hw_ne : ((1 - ρ : ℝ) : ℂ) + t * I - 1 ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp at this; linarith
      have hw_ge : ρ ≤ ‖((1 - ρ : ℝ) : ℂ) + t * I - 1‖ := by
        have hre : (((1 - ρ : ℝ) : ℂ) + t * I - 1).re = -ρ := by simp
        calc ρ = |(((1 - ρ : ℝ) : ℂ) + t * I - 1).re| := by rw [hre, abs_neg, abs_of_pos hρ0]
          _ ≤ ‖((1 - ρ : ℝ) : ℂ) + t * I - 1‖ := Complex.abs_re_le_norm _
      dsimp only [g]; rw [norm_mul, norm_mul, norm_cpow_neg_ofReal hw_ne,
        Complex.norm_cpow_eq_rpow_re_of_pos hx0,
        show (((1 - ρ : ℝ) : ℂ) + t * I - 1).re = -ρ by simp]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hH_le
        (Real.rpow_le_rpow_of_nonpos hρ0 hw_ge (by linarith)) (by positivity) (le_max_right _ _))
        (by positivity)
    exact (hpiece (-T) 0 le_rfl (by linarith) (by linarith) fun h ↦ lt_irrefl 0 h.2).trans
      (hpiece 0 T (by linarith) le_rfl (by linarith) fun h ↦ lt_irrefl 0 h.1)
  have hleft_lim := (tendsto_split_vertical_integral (by linarith) hg_left_int).const_mul
    (((2 * Real.pi : ℝ) : ℂ)⁻¹)
  let hcirc : ℝ → ℂ := fun θ ↦ H (1 + (r : ℂ) * exp (I * θ)) *
    (x : ℂ) ^ ((r : ℂ) * exp (I * θ)) * exp (I * (1 - (β : ℂ)) * θ)
  have hα_lim := tendsto_arcsin_div_zero r
  have hhcirc_cont : Continuous hcirc := by
    have hH_circ : Continuous (fun θ : ℝ ↦ H (1 + (r : ℂ) * exp (I * θ))) := by
      refine continuousOn_univ.mp (hH_diff.continuousOn.comp
        (f := fun θ : ℝ ↦ (1 : ℂ) + (r : ℂ) * exp (I * θ)) (by fun_prop) fun θ _ ↦ ?_)
      obtain ⟨hre, him⟩ := one_add_mul_exp_I_re_im r θ
      have hcos := abs_le.mp (Real.abs_cos_le_one θ)
      have hsin := abs_le.mp (Real.abs_sin_le_one θ)
      exact ⟨⟨by rw [hre]; nlinarith, by rw [hre]; nlinarith⟩,
        ⟨by rw [him]; nlinarith, by rw [him]; nlinarith⟩⟩
    exact (hH_circ.mul (Continuous.const_cpow (by fun_prop)
      (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne')))).mul (by fun_prop)
  have hcirc_lim : Tendsto (fun ε : ℝ ↦ ((r : ℂ) ^ (1 - (β : ℂ)) / (2 * Real.pi)) *
        ((∫ θ in -(Real.pi - Real.arcsin (ε / r))..(-Real.arcsin (ε / r)), hcirc θ) +
          ∫ θ in Real.arcsin (ε / r)..(Real.pi - Real.arcsin (ε / r)), hcirc θ)) (𝓝[>] 0)
      (𝓝 (((r : ℂ) ^ (1 - (β : ℂ)) / (2 * Real.pi)) * ∫ θ in -Real.pi..Real.pi, hcirc θ)) := by
    have hP : Continuous (fun b : ℝ ↦ ∫ θ in (-Real.pi)..b, hcirc θ) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hhcirc_cont.intervalIntegrable a b) _
    have h1 : Tendsto (fun ε : ℝ ↦ (∫ θ in (-Real.pi)..(-Real.arcsin (ε / r)), hcirc θ) -
        ∫ θ in (-Real.pi)..(-(Real.pi - Real.arcsin (ε / r))), hcirc θ) (𝓝[>] 0)
        (𝓝 (∫ θ in (-Real.pi)..(0 : ℝ), hcirc θ)) := by
      simpa [Function.comp_def] using (hP.continuousAt.tendsto.comp hα_lim.neg).sub
        (hP.continuousAt.tendsto.comp (hα_lim.const_sub Real.pi).neg)
    have h2 : Tendsto (fun ε : ℝ ↦ (∫ θ in (-Real.pi)..(Real.pi - Real.arcsin (ε / r)), hcirc θ) -
        ∫ θ in (-Real.pi)..(Real.arcsin (ε / r)), hcirc θ) (𝓝[>] 0)
        (𝓝 ((∫ θ in (-Real.pi)..Real.pi, hcirc θ) - ∫ θ in (-Real.pi)..(0 : ℝ), hcirc θ)) := by
      simpa [Function.comp_def] using (hP.continuousAt.tendsto.comp (hα_lim.const_sub Real.pi)).sub
        (hP.continuousAt.tendsto.comp hα_lim)
    have hsum := (h1.add h2).const_mul ((r : ℂ) ^ (1 - (β : ℂ)) / (2 * Real.pi))
    simp only [add_sub_cancel] at hsum
    refine hsum.congr' (Eventually.of_forall fun _ ↦ ?_)
    congr 1; congr 1 <;> exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
      (hhcirc_cont.intervalIntegrable _ _) (hhcirc_cont.intervalIntegrable _ _)).symm
  have hslit_lim := keyhole_slit_limit hβ₀ hr₀ hrρ hρ_half hT hx hH_diff
  have hright_lim := keyhole_right_limit (β := β) hr₀ hrρ hc1 hc2 hρ_half hT hx hH_diff
  have hRHS_lim := ((((hslit_lim.add hcirc_lim).add hright_lim).add
      (tendsto_const_nhds (x := (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∫ σ in (1 - ρ)..c, g ((σ : ℂ) + T * I)))).sub
      (tendsto_const_nhds (x := (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∫ σ in (1 - ρ)..c, g ((σ : ℂ) - T * I)))).add hleft_lim
  have hLHS_lim' : Tendsto (fun ε : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ((∫ t in (-T)..(-ε), g ((c : ℂ) + t * I)) + ∫ t in ε..T, g ((c : ℂ) + t * I)))
      (𝓝[>] 0)
      (𝓝 ((sin (Real.pi * (β : ℂ)) / Real.pi *
            (∫ u in r..ρ, H (1 - (u : ℂ)) * (u : ℂ) ^ (-(β : ℂ)) * (x : ℂ) ^ (-(u : ℂ))) +
          ((r : ℂ) ^ (1 - (β : ℂ)) / (2 * Real.pi)) * (∫ θ in -Real.pi..Real.pi, hcirc θ) + 0) +
        (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - ρ)..c, g ((σ : ℂ) + T * I)) -
        (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - ρ)..c, g ((σ : ℂ) - T * I)) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -T..T, g (((1 - ρ : ℝ) : ℂ) + t * I)))) := by
    refine hRHS_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hr₀)] with ε hε
    exact (keyhole_eps_identity hr₀ hrρ hc1 hc2 hρ_half hT hx hε.1 hε.2 hH_diff).symm
  have heq := tendsto_nhds_unique hLHS_lim hLHS_lim'
  rw [add_zero] at heq
  rw [heq, hankelSingularityIntegral_def, ← hr_eq]

/-- Non-vacuity check: for $H = 0$, the keyhole contour shift reduces to $0 = 0$. -/
theorem keyhole_hankel_contour_shift_zero {β ρ r c T x : ℝ}
    (hβ₀ : 0 < β) (hr₀ : 0 < r) (hrρ : 2 * r < ρ) (hc1 : 1 + r < c) (hc2 : c < 5 / 2)
    (hρ_half : 2 * ρ < 1) (hT : 1 < T) (hx : 1 < x) (hr_eq : r = (Real.log x)⁻¹) :
    hankelSingularityIntegral ρ (0 : ℂ → ℂ) (β : ℂ) x = 0 := by
  have h := keyhole_hankel_contour_shift (H := fun _ ↦ 0) hβ₀ hr₀ hrρ hc1 hc2 hρ_half hT hx hr_eq
    (differentiableOn_const 0)
  simp [hankelSingularityIntegral_zero]

end Complex

/-! ### Part 2: Monotone Tauberian Differencing -/

namespace Real

private lemma rpow_log_comp_le {x y γ : ℝ} (hx : 1 < x) (hy : 1 < y)
    (hlo : Real.log x / 2 ≤ Real.log y) (hhi : Real.log y ≤ 2 * Real.log x) :
    Real.log y ^ γ ≤ max ((1 / 2 : ℝ) ^ γ) ((2 : ℝ) ^ γ) * Real.log x ^ γ := by
  have hLx : 0 < Real.log x := Real.log_pos hx
  have hLy : 0 < Real.log y := Real.log_pos hy
  by_cases hγ : 0 ≤ γ
  · calc Real.log y ^ γ ≤ (2 * Real.log x) ^ γ := Real.rpow_le_rpow hLy.le hhi hγ
      _ = (2 : ℝ) ^ γ * Real.log x ^ γ := Real.mul_rpow (by norm_num) hLx.le
      _ ≤ max ((1 / 2 : ℝ) ^ γ) ((2 : ℝ) ^ γ) * Real.log x ^ γ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · push Not at hγ
    calc Real.log y ^ γ ≤ ((1 / 2 : ℝ) * Real.log x) ^ γ := by
          rw [show (1 / 2 : ℝ) * Real.log x = Real.log x / 2 by ring]
          exact Real.rpow_le_rpow_of_nonpos (half_pos hLx) hlo hγ.le
      _ = (1 / 2 : ℝ) ^ γ * Real.log x ^ γ := Real.mul_rpow (by norm_num) hLx.le
      _ ≤ max ((1 / 2 : ℝ) ^ γ) ((2 : ℝ) ^ γ) * Real.log x ^ γ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

private lemma hasDerivAt_pow_mul_log_rpow (n : ℕ) (γ : ℝ) {u : ℝ} (hu : 1 < u) :
    HasDerivAt (fun t : ℝ ↦ t ^ (n + 1) * Real.log t ^ γ)
      (((n + 1 : ℕ) : ℝ) * u ^ n * Real.log u ^ γ + γ * u ^ n * Real.log u ^ (γ - 1)) u := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hLu : 0 < Real.log u := Real.log_pos hu
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * u ^ n) u := by
    simpa using hasDerivAt_pow (n + 1) u
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.log t ^ γ) (γ * Real.log u ^ (γ - 1) * u⁻¹) u := by
    have hcomp := (Real.hasDerivAt_rpow_const (p := γ) (Or.inl hLu.ne')).comp u
      (Real.hasDerivAt_log hu0.ne')
    refine hcomp.congr_deriv (by ring)
  refine (h1.mul h2).congr_deriv ?_
  have hpow : u ^ (n + 1) * u⁻¹ = u ^ n := by rw [pow_succ, mul_inv_cancel_right₀ hu0.ne']
  linear_combination γ * Real.log u ^ (γ - 1) * hpow

private lemma abs_deriv_pow_mul_log_rpow_le (n : ℕ) (γ : ℝ) {u : ℝ} (hu : Real.exp 1 ≤ u) :
    ∃ D : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ n * Real.log t ^ γ) D u ∧
      |D| ≤ ((n : ℝ) + |γ|) * u ^ (n - 1) * Real.log u ^ γ := by
  have hu1 : 1 < u := lt_of_lt_of_le (by linarith [Real.add_one_lt_exp (one_ne_zero)]) hu
  have hu0 : 0 < u := zero_lt_one.trans hu1
  have hLu1 : 1 ≤ Real.log u := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log u := Real.log_le_log (Real.exp_pos 1) hu
  have hLu : 0 < Real.log u := zero_lt_one.trans_le hLu1
  have hLpow : Real.log u ^ (γ - 1) ≤ Real.log u ^ γ :=
    Real.rpow_le_rpow_of_exponent_le hLu1 (by linarith)
  rcases n with _ | m
  · refine ⟨γ * u⁻¹ * Real.log u ^ (γ - 1), ?_, ?_⟩
    · have h := (Real.hasDerivAt_rpow_const (p := γ) (Or.inl hLu.ne')).comp u
        (Real.hasDerivAt_log hu0.ne')
      simpa [Function.comp_def, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc] using h
    · rw [Nat.cast_zero, zero_add, Nat.zero_sub, pow_zero, mul_one, abs_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hu0), abs_of_pos (Real.rpow_pos_of_pos hLu _)]
      calc |γ| * u⁻¹ * Real.log u ^ (γ - 1)
        _ ≤ |γ| * 1 * Real.log u ^ γ := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hLpow
              (by positivity) (by positivity)
            exact (inv_le_one₀ hu0).mpr hu1.le
        _ = |γ| * Real.log u ^ γ := by ring
  · refine ⟨(((m + 1 : ℕ) : ℝ) * u ^ m * Real.log u ^ γ + γ * u ^ m * Real.log u ^ (γ - 1)),
      hasDerivAt_pow_mul_log_rpow m γ hu1, ?_⟩
    have htri := abs_add_le (((m + 1 : ℕ) : ℝ) * u ^ m * Real.log u ^ γ)
      (γ * u ^ m * Real.log u ^ (γ - 1))
    have hpos1 : 0 ≤ ((m + 1 : ℕ) : ℝ) * u ^ m * Real.log u ^ γ := by positivity
    rw [abs_of_nonneg hpos1, abs_mul, abs_mul, abs_of_pos (pow_pos hu0 m),
      abs_of_pos (Real.rpow_pos_of_pos hLu _)] at htri
    simp only [Nat.add_sub_cancel]
    calc |((m + 1 : ℕ) : ℝ) * u ^ m * Real.log u ^ γ + γ * u ^ m * Real.log u ^ (γ - 1)|
      _ ≤ ((m + 1 : ℕ) : ℝ) * u ^ m * Real.log u ^ γ + |γ| * u ^ m * Real.log u ^ (γ - 1) := htri
      _ ≤ ((m + 1 : ℕ) : ℝ) * u ^ m * Real.log u ^ γ + |γ| * u ^ m * Real.log u ^ γ := by
          gcongr
      _ = (((m + 1 : ℕ) : ℝ) + |γ|) * u ^ m * Real.log u ^ γ := by ring

private lemma abs_slope_pow_mul_log_rpow_sub_deriv_le (d : ℕ) (hd : 1 ≤ d) (γ : ℝ) :
    ∃ K > 0, ∀ x h : ℝ, Real.exp 2 ≤ x → 0 < h → h ≤ x / 2 →
      let φ : ℝ → ℝ := fun u ↦ u ^ (d + 1) * Real.log u ^ γ
      let φ' : ℝ → ℝ := fun u ↦ ((d + 1 : ℕ) : ℝ) * u ^ d * Real.log u ^ γ +
        γ * u ^ d * Real.log u ^ (γ - 1)
      |(φ (x + h) - φ x) / h - φ' x| ≤ K * x ^ (d - 1) * Real.log x ^ γ * h ∧
      |(φ x - φ (x - h)) / h - φ' x| ≤ K * x ^ (d - 1) * Real.log x ^ γ * h := by
  let L1 : ℝ := max ((1 / 2 : ℝ) ^ γ) ((2 : ℝ) ^ γ)
  let L2 : ℝ := max ((1 / 2 : ℝ) ^ (γ - 1)) ((2 : ℝ) ^ (γ - 1))
  let K : ℝ := (((d + 1 : ℕ) : ℝ) * ((d : ℝ) + |γ|) * L1 +
    |γ| * ((d : ℝ) + |γ - 1|) * L2) * (2 : ℝ) ^ (d - 1) + 1
  refine ⟨K, by positivity, fun x h hx hh hhx ↦ ?_⟩
  dsimp only
  let φ : ℝ → ℝ := fun u ↦ u ^ (d + 1) * Real.log u ^ γ
  let φ' : ℝ → ℝ := fun u ↦ ((d + 1 : ℕ) : ℝ) * u ^ d * Real.log u ^ γ +
    γ * u ^ d * Real.log u ^ (γ - 1)
  have he2_ge : (4 : ℝ) ≤ Real.exp 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hLx_ge : 2 ≤ Real.log x := by
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 2) hx
  have hφ'_lip : ∀ ξ : ℝ, x / 2 ≤ ξ → ξ ≤ 2 * x →
      |φ' ξ - φ' x| ≤ K * x ^ (d - 1) * Real.log x ^ γ * |ξ - x| := by
    intro ξ hξ1 hξ2
    rcases eq_or_ne ξ x with rfl | hne
    · simp
    have hderiv_φ' : ∀ u ∈ Set.Icc (min ξ x) (max ξ x),
        ∃ D : ℝ, HasDerivAt φ' D u ∧ |D| ≤ K * x ^ (d - 1) * Real.log x ^ γ := by
      intro u hu
      have hu_lo : x / 2 ≤ u := (le_min hξ1 (by linarith)).trans hu.1
      have hu_hi : u ≤ 2 * x := hu.2.trans (max_le hξ2 (by linarith))
      have hu_e : Real.exp 1 ≤ u := by
        have h1 : 2 * Real.exp 1 ≤ Real.exp 2 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
        linarith
      have hu1 : 1 < u := lt_of_lt_of_le (by linarith [Real.add_one_lt_exp (one_ne_zero)]) hu_e
      have hLu_lo : Real.log x / 2 ≤ Real.log u := by
        have hlog2 : Real.log 2 ≤ Real.log x / 2 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        calc Real.log x / 2 = Real.log x - Real.log x / 2 := by ring
          _ ≤ Real.log x - Real.log 2 := by linarith
          _ = Real.log (x / 2) := (Real.log_div hx0.ne' (by norm_num)).symm
          _ ≤ Real.log u := Real.log_le_log (half_pos hx0) hu_lo
      have hLu_hi : Real.log u ≤ 2 * Real.log x := by
        have hlog2 : Real.log 2 ≤ Real.log x := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        calc Real.log u ≤ Real.log (2 * x) := Real.log_le_log (zero_lt_one.trans hu1) hu_hi
          _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx0.ne'
          _ ≤ 2 * Real.log x := by linarith
      obtain ⟨D1, hD1, hD1_le⟩ := abs_deriv_pow_mul_log_rpow_le d γ hu_e
      obtain ⟨D2, hD2, hD2_le⟩ := abs_deriv_pow_mul_log_rpow_le d (γ - 1) hu_e
      refine ⟨((d + 1 : ℕ) : ℝ) * D1 + γ * D2, ?_, ?_⟩
      · have h := (hD1.const_mul ((d + 1 : ℕ) : ℝ)).add (hD2.const_mul γ)
        have hfun : (fun y : ℝ ↦ ((d + 1 : ℕ) : ℝ) * (y ^ d * Real.log y ^ γ)) +
            (fun y : ℝ ↦ γ * (y ^ d * Real.log y ^ (γ - 1))) = φ' := by
          ext y; dsimp only [φ']; simp [mul_assoc]
        rw [hfun] at h; exact h
      · have hupow : u ^ (d - 1) ≤ (2 : ℝ) ^ (d - 1) * x ^ (d - 1) := by
          calc u ^ (d - 1) ≤ (2 * x) ^ (d - 1) :=
                pow_le_pow_left₀ (zero_lt_one.trans hu1).le hu_hi _
            _ = (2 : ℝ) ^ (d - 1) * x ^ (d - 1) := mul_pow 2 x (d - 1)
        have hL1 := rpow_log_comp_le (γ := γ) hx1 hu1 hLu_lo hLu_hi
        have hLx_ge1 : (1 : ℝ) ≤ Real.log x := by linarith
        have hL2_exp : Real.log x ^ (γ - 1) ≤ Real.log x ^ γ :=
          Real.rpow_le_rpow_of_exponent_le hLx_ge1 (by linarith)
        have hL2 := (rpow_log_comp_le (γ := γ - 1) hx1 hu1 hLu_lo hLu_hi).trans
          (mul_le_mul_of_nonneg_left hL2_exp (by positivity))
        have h1 : |((d + 1 : ℕ) : ℝ) * D1| ≤
            ((d + 1 : ℕ) : ℝ) * ((d : ℝ) + |γ|) * L1 * (2 : ℝ) ^ (d - 1) *
              x ^ (d - 1) * Real.log x ^ γ := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          calc ((d + 1 : ℕ) : ℝ) * |D1|
            _ ≤ ((d + 1 : ℕ) : ℝ) * (((d : ℝ) + |γ|) * u ^ (d - 1) * Real.log u ^ γ) :=
                mul_le_mul_of_nonneg_left hD1_le (Nat.cast_nonneg _)
            _ ≤ ((d + 1 : ℕ) : ℝ) * (((d : ℝ) + |γ|) * ((2 : ℝ) ^ (d - 1) * x ^ (d - 1)) *
                  (L1 * Real.log x ^ γ)) := by
                have hlog_nn : 0 ≤ Real.log u ^ γ := Real.rpow_nonneg (Real.log_pos hu1).le _
                gcongr
            _ = ((d + 1 : ℕ) : ℝ) * ((d : ℝ) + |γ|) * L1 * (2 : ℝ) ^ (d - 1) *
                  x ^ (d - 1) * Real.log x ^ γ := by ring
        have h2 : |γ * D2| ≤
            |γ| * ((d : ℝ) + |γ - 1|) * L2 * (2 : ℝ) ^ (d - 1) *
              x ^ (d - 1) * Real.log x ^ γ := by
          rw [abs_mul]
          calc |γ| * |D2|
            _ ≤ |γ| * (((d : ℝ) + |γ - 1|) * u ^ (d - 1) * Real.log u ^ (γ - 1)) :=
                mul_le_mul_of_nonneg_left hD2_le (abs_nonneg _)
            _ ≤ |γ| * (((d : ℝ) + |γ - 1|) * ((2 : ℝ) ^ (d - 1) * x ^ (d - 1)) *
                  (L2 * Real.log x ^ γ)) := by
                have hlog_nn : 0 ≤ Real.log u ^ (γ - 1) := Real.rpow_nonneg (Real.log_pos hu1).le _
                gcongr
            _ = |γ| * ((d : ℝ) + |γ - 1|) * L2 * (2 : ℝ) ^ (d - 1) *
                  x ^ (d - 1) * Real.log x ^ γ := by ring
        have htri := (abs_add_le (((d + 1 : ℕ) : ℝ) * D1) (γ * D2)).trans (add_le_add h1 h2)
        have hpos : 0 ≤ x ^ (d - 1) * Real.log x ^ γ := by positivity
        dsimp only [K]
        nlinarith
    have hlt : min ξ x < max ξ x := min_lt_max.mpr hne
    have hcont_φ' : ContinuousOn φ' (Set.Icc (min ξ x) (max ξ x)) := fun u hu ↦
      let ⟨_, hD, _⟩ := hderiv_φ' u hu; hD.continuousAt.continuousWithinAt
    have hdiff_φ' : DifferentiableOn ℝ φ' (Set.Ioo (min ξ x) (max ξ x)) := fun u hu ↦
      let ⟨_, hD, _⟩ := hderiv_φ' u (Set.Ioo_subset_Icc_self hu)
      hD.differentiableAt.differentiableWithinAt
    obtain ⟨η, hη, hslope⟩ := exists_deriv_eq_slope φ' hlt hcont_φ' hdiff_φ'
    obtain ⟨D, hD, hD_le⟩ := hderiv_φ' η (Set.Ioo_subset_Icc_self hη)
    rw [hD.deriv] at hslope
    have hdiff_eq : |φ' ξ - φ' x| = |D| * |ξ - x| := by
      have hne_mm : max ξ x - min ξ x ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have h1 : φ' (max ξ x) - φ' (min ξ x) = D * (max ξ x - min ξ x) := by
        rw [hslope]; field_simp
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · rw [max_eq_right hlt'.le, min_eq_left hlt'.le] at h1
        have habs : |ξ - x| = x - ξ := by rw [abs_of_neg (sub_neg.mpr hlt'), neg_sub]
        rw [← abs_neg, neg_sub, h1, abs_mul, abs_of_pos (sub_pos.mpr hlt'), habs]
      · rw [max_eq_left hgt'.le, min_eq_right hgt'.le] at h1
        rw [h1, abs_mul, abs_of_pos (sub_pos.mpr hgt')]
    rw [hdiff_eq]
    exact mul_le_mul_of_nonneg_right hD_le (abs_nonneg _)
  have hstep : ∀ a b : ℝ, x / 2 ≤ a → a < b → b ≤ 2 * x → (a = x ∨ b = x) → b - a = h →
      |(φ b - φ a) / h - φ' x| ≤ K * x ^ (d - 1) * Real.log x ^ γ * h := by
    intro a b ha hab hb hxab hba
    have hcont : ContinuousOn φ (Set.Icc a b) := fun u hu ↦
      (hasDerivAt_pow_mul_log_rpow d γ (by linarith [hu.1])).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ φ (Set.Ioo a b) := fun u hu ↦
      (hasDerivAt_pow_mul_log_rpow d γ (by linarith [hu.1])).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope φ hab hcont hdiff
    have hξ1 : 1 < ξ := by linarith [hξ.1]
    rw [(hasDerivAt_pow_mul_log_rpow d γ hξ1).deriv, hba] at hslope
    rw [← hslope]
    have hξx : |ξ - x| ≤ h := by
      rcases hxab with rfl | rfl
      · rw [abs_of_pos (sub_pos.mpr hξ.1)]; linarith [hξ.2]
      · rw [abs_of_neg (sub_neg.mpr hξ.2)]; linarith [hξ.1]
    exact (hφ'_lip ξ (by linarith [hξ.1]) (by linarith [hξ.2])).trans
      (mul_le_mul_of_nonneg_left hξx (by positivity))
  exact ⟨hstep x (x + h) (by linarith) (by linarith) (by linarith) (Or.inl rfl) (by ring),
    hstep (x - h) x (by linarith) (by linarith) (by linarith) (Or.inr rfl) (by ring)⟩

/-- One-step monotone Tauberian differencing: if $g_0$ is monotone on $[0, \infty)$ with primitive
$g_1(x) = \int_0^x g_0(t)\,dt$ satisfying an asymptotic expansion of degree $d + 1$ in $x$ and
logarithmic saving $E > 0$, then $g_0$ satisfies an asymptotic expansion of degree $d$ in $x$
with leading coefficient $(d + 1)\, c(0)$ and halved logarithmic saving $E / 2$. -/
theorem exists_asymp_of_monotone_integral_asymp
    {g₀ g₁ : ℝ → ℝ} (hg₀ : MonotoneOn g₀ (Set.Ici 0))
    (hg₁ : ∀ x : ℝ, 0 ≤ x → g₁ x = ∫ t in (0 : ℝ)..x, g₀ t)
    {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {α E X C : ℝ} (hE : 0 < E) (hX : 2 ≤ X) (hC : 0 < C)
    {c : ℕ → ℝ}
    (h_asymp : ∀ x : ℝ, X ≤ x →
      |g₁ x - ∑ m ∈ Finset.range M, c m * x ^ (d + 1) * Real.log x ^ (α - (m : ℝ))| ≤
        C * x ^ (d + 1) * Real.log x ^ (α - E)) :
    ∃ c' : ℕ → ℝ, c' 0 = ((d + 1 : ℕ) : ℝ) * c 0 ∧
      ∃ X' ≥ (2 : ℝ), ∃ C' > 0, ∀ x : ℝ, X' ≤ x →
        |g₀ x - ∑ m ∈ Finset.range (M + 1), c' m * x ^ d * Real.log x ^ (α - (m : ℝ))| ≤
          C' * x ^ d * Real.log x ^ (α - E / 2) := by
  let c' : ℕ → ℝ := fun m ↦
    (if m < M then ((d + 1 : ℕ) : ℝ) * c m else 0) +
    (if 0 < m ∧ m ≤ M then (α - ((m - 1 : ℕ) : ℝ)) * c (m - 1) else 0)
  have hc'0 : c' 0 = ((d + 1 : ℕ) : ℝ) * c 0 := by
    have h0M : 0 < M := Nat.succ_le_iff.mp hM
    simp [c', h0M]
  let P : ℝ → ℝ := fun u ↦ ∑ m ∈ Finset.range M, c m * u ^ (d + 1) * Real.log u ^ (α - (m : ℝ))
  let Q : ℝ → ℝ := fun u ↦ ∑ m ∈ Finset.range (M + 1), c' m * u ^ d * Real.log u ^ (α - (m : ℝ))
  have hQ_eq : ∀ u : ℝ, Q u = ∑ m ∈ Finset.range M, c m *
      (((d + 1 : ℕ) : ℝ) * u ^ d * Real.log u ^ (α - (m : ℝ)) +
        (α - (m : ℝ)) * u ^ d * Real.log u ^ (α - (m : ℝ) - 1)) := by
    intro u
    dsimp only [Q, c']
    have hsplit : (∑ m ∈ Finset.range (M + 1),
        ((if m < M then ((d + 1 : ℕ) : ℝ) * c m else 0) +
          (if 0 < m ∧ m ≤ M then (α - ((m - 1 : ℕ) : ℝ)) * c (m - 1) else 0)) *
          u ^ d * Real.log u ^ (α - (m : ℝ))) =
        (∑ m ∈ Finset.range (M + 1),
          (if m < M then ((d + 1 : ℕ) : ℝ) * c m else 0) * u ^ d * Real.log u ^ (α - (m : ℝ))) +
        (∑ m ∈ Finset.range (M + 1),
          (if 0 < m ∧ m ≤ M then (α - ((m - 1 : ℕ) : ℝ)) * c (m - 1) else 0) *
            u ^ d * Real.log u ^ (α - (m : ℝ))) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [lt_irrefl, false_and, ↓reduceIte, zero_mul, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < M := Finset.mem_range.mp hm
    have hm1_le : m + 1 ≤ M := Nat.succ_le_of_lt hm_lt
    simp only [hm_lt, Nat.succ_pos, hm1_le, and_self, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one]
    rw [show α - ((m : ℝ) + 1) = α - (m : ℝ) - 1 by ring]
    ring
  have hK_all : ∃ K_m : ℕ → ℝ, (∀ m, 0 < K_m m) ∧ ∀ m ∈ Finset.range M,
      ∀ x h : ℝ, Real.exp 2 ≤ x → 0 < h → h ≤ x / 2 →
        let φ : ℝ → ℝ := fun u ↦ u ^ (d + 1) * Real.log u ^ (α - (m : ℝ))
        let φ' : ℝ → ℝ := fun u ↦ ((d + 1 : ℕ) : ℝ) * u ^ d * Real.log u ^ (α - (m : ℝ)) +
          (α - (m : ℝ)) * u ^ d * Real.log u ^ (α - (m : ℝ) - 1)
        |(φ (x + h) - φ x) / h - φ' x| ≤ K_m m * x ^ (d - 1) * Real.log x ^ (α - (m : ℝ)) * h ∧
        |(φ x - φ (x - h)) / h - φ' x| ≤ K_m m * x ^ (d - 1) * Real.log x ^ (α - (m : ℝ)) * h := by
    choose K_m hKpos hK using fun m : ℕ ↦ abs_slope_pow_mul_log_rpow_sub_deriv_le d hd (α - (m : ℝ))
    exact ⟨K_m, hKpos, fun m _ ↦ hK m⟩
  obtain ⟨K_m, hK_pos, hK⟩ := hK_all
  let L_err : ℝ := max ((1 / 2 : ℝ) ^ (α - E)) ((2 : ℝ) ^ (α - E))
  let C_mvt : ℝ := ∑ m ∈ Finset.range M, |c m| * K_m m
  let C' : ℝ := C_mvt + C * ((2 : ℝ) ^ (d + 1) * L_err + 1) + 1
  let X' : ℝ := max (2 * X) (max (Real.exp 2) (Real.exp ((2 : ℝ) ^ (2 / E))))
  have hC'_pos : 0 < C' := by
    have h1 : 0 ≤ C_mvt := Finset.sum_nonneg fun m _ ↦ mul_nonneg (abs_nonneg _) (hK_pos m).le
    have h2 : 0 ≤ L_err := le_trans (by positivity) (le_max_right _ _)
    dsimp only [C']; positivity
  refine ⟨c', hc'0, X', (by linarith : (2 : ℝ) ≤ 2 * X).trans (le_max_left _ _), C', hC'_pos,
    fun x hx ↦ ?_⟩
  have hx2X : 2 * X ≤ x := (le_max_left _ _).trans hx
  have hxe2 : Real.exp 2 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxeE : Real.exp ((2 : ℝ) ^ (2 / E)) ≤ x :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hLx_ge2 : 2 ≤ Real.log x := by
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 2) hxe2
  have hLx_pos : 0 < Real.log x := by linarith
  have hLx_geE : (2 : ℝ) ^ (2 / E) ≤ Real.log x := by
    calc (2 : ℝ) ^ (2 / E) = Real.log (Real.exp ((2 : ℝ) ^ (2 / E))) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hxeE
  let h : ℝ := x * Real.log x ^ (-E / 2)
  have hh_pos : 0 < h := by positivity
  have hh_le : h ≤ x / 2 := by
    have hpow_le : Real.log x ^ (-E / 2) ≤ 1 / 2 := by
      have h1 : (Real.log x) ^ (E / 2) ≥ 2 := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (2 / E)) ^ (E / 2) := by
              rw [← Real.rpow_mul (by norm_num),
                show 2 / E * (E / 2) = 1 by field_simp [hE.ne'], Real.rpow_one]
          _ ≤ Real.log x ^ (E / 2) := Real.rpow_le_rpow (by positivity) hLx_geE (by positivity)
      rw [show -E / 2 = -(E / 2) by ring, Real.rpow_neg hLx_pos.le, one_div]
      exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr h1
    dsimp only [h]; nlinarith
  have hdiff_le : (g₁ x - g₁ (x - h)) / h ≤ g₀ x := by
    have hxh_nn : 0 ≤ x - h := by linarith
    rw [hg₁ x hx0.le, hg₁ (x - h) hxh_nn]
    have hi1 : IntervalIntegrable g₀ volume 0 (x - h) :=
      (hg₀.mono (by rw [Set.uIcc_of_le hxh_nn]; exact fun _ ht ↦ ht.1)).intervalIntegrable
    have hi2 : IntervalIntegrable g₀ volume (x - h) x :=
      (hg₀.mono (by
        rw [Set.uIcc_of_le (by linarith)]
        exact fun _ ht ↦ hxh_nn.trans ht.1)).intervalIntegrable
    have hsub : (∫ t in (0 : ℝ)..x, g₀ t) - (∫ t in (0 : ℝ)..(x - h), g₀ t) =
        ∫ t in (x - h)..x, g₀ t :=
      sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    rw [hsub, div_le_iff₀ hh_pos]
    calc ∫ t in (x - h)..x, g₀ t
      _ ≤ ∫ _t in (x - h)..x, g₀ x := intervalIntegral.integral_mono_on (by linarith) hi2
          intervalIntegrable_const fun _ ht ↦ hg₀ (hxh_nn.trans ht.1) hx0.le ht.2
      _ = g₀ x * h := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hle_diff : g₀ x ≤ (g₁ (x + h) - g₁ x) / h := by
    rw [hg₁ (x + h) (by linarith), hg₁ x hx0.le]
    have hi1 : IntervalIntegrable g₀ volume 0 x :=
      (hg₀.mono (by rw [Set.uIcc_of_le hx0.le]; exact fun _ ht ↦ ht.1)).intervalIntegrable
    have hi2 : IntervalIntegrable g₀ volume x (x + h) :=
      (hg₀.mono (by
        rw [Set.uIcc_of_le (by linarith)]
        exact fun _ ht ↦ hx0.le.trans ht.1)).intervalIntegrable
    have hsub : (∫ t in (0 : ℝ)..(x + h), g₀ t) - (∫ t in (0 : ℝ)..x, g₀ t) =
        ∫ t in x..(x + h), g₀ t :=
      sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    rw [hsub, le_div_iff₀ hh_pos]
    calc g₀ x * h = ∫ _t in x..(x + h), g₀ x := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ t in x..(x + h), g₀ t := intervalIntegral.integral_mono_on (by linarith)
          intervalIntegrable_const hi2 fun _ ht ↦ hg₀ hx0.le (hx0.le.trans ht.1) ht.1
  have hP_slope : |(P (x + h) - P x) / h - Q x| ≤ C_mvt * x ^ d * Real.log x ^ (α - E / 2) ∧
      |(P x - P (x - h)) / h - Q x| ≤ C_mvt * x ^ d * Real.log x ^ (α - E / 2) := by
    have hcomb : ∀ a b : ℝ, (∀ m ∈ Finset.range M,
        let φ : ℝ → ℝ := fun u ↦ u ^ (d + 1) * Real.log u ^ (α - (m : ℝ))
        let φ' : ℝ → ℝ := fun u ↦ ((d + 1 : ℕ) : ℝ) * u ^ d * Real.log u ^ (α - (m : ℝ)) +
          (α - (m : ℝ)) * u ^ d * Real.log u ^ (α - (m : ℝ) - 1)
        |(φ b - φ a) / h - φ' x| ≤ K_m m * x ^ (d - 1) * Real.log x ^ (α - (m : ℝ)) * h) →
        |(P b - P a) / h - Q x| ≤ C_mvt * x ^ d * Real.log x ^ (α - E / 2) := by
      intro a b hbound
      have heq : (P b - P a) / h - Q x = ∑ m ∈ Finset.range M, c m *
          ((b ^ (d + 1) * Real.log b ^ (α - (m : ℝ)) -
              a ^ (d + 1) * Real.log a ^ (α - (m : ℝ))) / h -
            (((d + 1 : ℕ) : ℝ) * x ^ d * Real.log x ^ (α - (m : ℝ)) +
              (α - (m : ℝ)) * x ^ d * Real.log x ^ (α - (m : ℝ) - 1))) := by
        rw [hQ_eq x]; dsimp only [P]
        rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [heq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hxpow : x ^ (d - 1) * x = x ^ d := by
        cases d with | zero => omega | succ n => simp [pow_succ]
      calc ∑ m ∈ Finset.range M, |c m * _|
        _ ≤ ∑ m ∈ Finset.range M, |c m| * K_m m * x ^ d * Real.log x ^ (α - E / 2) :=
          Finset.sum_le_sum fun m hm ↦ by
            rw [abs_mul]
            have h1 := hbound m hm
            have hLle : Real.log x ^ (α - (m : ℝ)) ≤ Real.log x ^ α :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            have hLprod : Real.log x ^ α * Real.log x ^ (-E / 2) = Real.log x ^ (α - E / 2) := by
              rw [← Real.rpow_add hLx_pos]; ring_nf
            have hKm : 0 ≤ K_m m * x ^ (d - 1) := mul_nonneg (hK_pos m).le (by positivity)
            calc |c m| * |_ / h - _|
              _ ≤ |c m| * (K_m m * x ^ (d - 1) * Real.log x ^ (α - (m : ℝ)) * h) :=
                  mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
              _ ≤ |c m| * (K_m m * x ^ (d - 1) * Real.log x ^ α * h) := by
                  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hLle hKm) hh_pos.le) (abs_nonneg _)
              _ = |c m| * K_m m * (x ^ (d - 1) * x) * (Real.log x ^ α * Real.log x ^ (-E / 2)) := by
                  dsimp only [h]; ring
              _ = |c m| * K_m m * x ^ d * Real.log x ^ (α - E / 2) := by rw [hxpow, hLprod]
        _ = C_mvt * x ^ d * Real.log x ^ (α - E / 2) := by
            dsimp only [C_mvt]; rw [Finset.sum_mul, Finset.sum_mul]
    exact ⟨hcomb x (x + h) fun m hm ↦ (hK m hm x h hxe2 hh_pos hh_le).1,
      hcomb (x - h) x fun m hm ↦ (hK m hm x h hxe2 hh_pos hh_le).2⟩
  have herr_at : ∀ y : ℝ, x / 2 ≤ y → y ≤ 2 * x →
      |g₁ y - P y| / h ≤ C * (2 : ℝ) ^ (d + 1) * L_err * x ^ d * Real.log x ^ (α - E / 2) := by
    intro y hy1 hy2
    have hyX : X ≤ y := by linarith
    have hy1' : 1 < y := by linarith
    have hLy_lo : Real.log x / 2 ≤ Real.log y := by
      have hlog2 : Real.log 2 ≤ Real.log x / 2 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      calc Real.log x / 2 = Real.log x - Real.log x / 2 := by ring
        _ ≤ Real.log x - Real.log 2 := by linarith
        _ = Real.log (x / 2) := (Real.log_div hx0.ne' (by norm_num)).symm
        _ ≤ Real.log y := Real.log_le_log (half_pos hx0) hy1
    have hLy_hi : Real.log y ≤ 2 * Real.log x := by
      have hlog2 : Real.log 2 ≤ Real.log x := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      calc Real.log y ≤ Real.log (2 * x) := Real.log_le_log (zero_lt_one.trans hy1') hy2
        _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx0.ne'
        _ ≤ 2 * Real.log x := by linarith
    have h1 := h_asymp y hyX
    have hypow : y ^ (d + 1) ≤ (2 : ℝ) ^ (d + 1) * x ^ (d + 1) := by
      calc y ^ (d + 1) ≤ (2 * x) ^ (d + 1) := pow_le_pow_left₀ (by linarith) hy2 _
        _ = (2 : ℝ) ^ (d + 1) * x ^ (d + 1) := mul_pow 2 x (d + 1)
    have hL := rpow_log_comp_le (γ := α - E) hx1 hy1' hLy_lo hLy_hi
    have hdiv_eq : x ^ (d + 1) * Real.log x ^ (α - E) / h = x ^ d * Real.log x ^ (α - E / 2) := by
      dsimp only [h]
      rw [pow_succ, show Real.log x ^ (α - E) =
          Real.log x ^ (α - E / 2) * Real.log x ^ (-E / 2) by
        rw [← Real.rpow_add hLx_pos]; ring_nf]
      have hne1 : x ≠ 0 := hx0.ne'
      have hne2 : Real.log x ^ (-E / 2) ≠ 0 := (Real.rpow_pos_of_pos hLx_pos _).ne'
      field_simp
    calc |g₁ y - P y| / h
      _ ≤ (C * y ^ (d + 1) * Real.log y ^ (α - E)) / h :=
          div_le_div_of_nonneg_right h1 hh_pos.le
      _ ≤ (C * ((2 : ℝ) ^ (d + 1) * x ^ (d + 1)) * (L_err * Real.log x ^ (α - E))) / h := by
          gcongr
          exact Real.rpow_nonneg (Real.log_pos hy1').le _
      _ = C * (2 : ℝ) ^ (d + 1) * L_err * (x ^ (d + 1) * Real.log x ^ (α - E) / h) := by ring
      _ = C * (2 : ℝ) ^ (d + 1) * L_err * x ^ d * Real.log x ^ (α - E / 2) := by rw [hdiv_eq]; ring
  have herr_x : |g₁ x - P x| / h ≤ C * x ^ d * Real.log x ^ (α - E / 2) := by
    have h1 := h_asymp x (by linarith)
    have hdiv_eq : x ^ (d + 1) * Real.log x ^ (α - E) / h = x ^ d * Real.log x ^ (α - E / 2) := by
      dsimp only [h]
      rw [pow_succ, show Real.log x ^ (α - E) =
          Real.log x ^ (α - E / 2) * Real.log x ^ (-E / 2) by
        rw [← Real.rpow_add hLx_pos]; ring_nf]
      have hne1 : x ≠ 0 := hx0.ne'
      have hne2 : Real.log x ^ (-E / 2) ≠ 0 := (Real.rpow_pos_of_pos hLx_pos _).ne'
      field_simp
    calc |g₁ x - P x| / h
      _ ≤ (C * x ^ (d + 1) * Real.log x ^ (α - E)) / h := div_le_div_of_nonneg_right h1 hh_pos.le
      _ = C * (x ^ (d + 1) * Real.log x ^ (α - E) / h) := by ring
      _ = C * x ^ d * Real.log x ^ (α - E / 2) := by rw [hdiv_eq]; ring
  have hup_err : |(g₁ (x + h) - g₁ x) / h - Q x| ≤ C' * x ^ d * Real.log x ^ (α - E / 2) := by
    have h1 := herr_at (x + h) (by linarith) (by linarith)
    have hdecomp : (g₁ (x + h) - g₁ x) / h - Q x =
        ((P (x + h) - P x) / h - Q x) + (g₁ (x + h) - P (x + h)) / h - (g₁ x - P x) / h := by ring
    rw [hdecomp]
    have htri : |((P (x + h) - P x) / h - Q x) + (g₁ (x + h) - P (x + h)) / h -
        (g₁ x - P x) / h| ≤
        |(P (x + h) - P x) / h - Q x| + |(g₁ (x + h) - P (x + h)) / h| + |(g₁ x - P x) / h| :=
      (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    rw [abs_div, abs_div, abs_of_pos hh_pos] at htri
    have hpos : 0 ≤ x ^ d * Real.log x ^ (α - E / 2) := by positivity
    dsimp only [C']; nlinarith [hP_slope.1]
  have hlo_err : |(g₁ x - g₁ (x - h)) / h - Q x| ≤ C' * x ^ d * Real.log x ^ (α - E / 2) := by
    have h1 := herr_at (x - h) (by linarith) (by linarith)
    have hdecomp : (g₁ x - g₁ (x - h)) / h - Q x =
        ((P x - P (x - h)) / h - Q x) + (g₁ x - P x) / h - (g₁ (x - h) - P (x - h)) / h := by ring
    rw [hdecomp]
    have htri : |((P x - P (x - h)) / h - Q x) + (g₁ x - P x) / h -
        (g₁ (x - h) - P (x - h)) / h| ≤
        |(P x - P (x - h)) / h - Q x| + |(g₁ x - P x) / h| + |(g₁ (x - h) - P (x - h)) / h| :=
      (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    rw [abs_div, abs_div, abs_of_pos hh_pos] at htri
    have hpos : 0 ≤ x ^ d * Real.log x ^ (α - E / 2) := by positivity
    dsimp only [C']; nlinarith [hP_slope.2]
  rw [abs_le]
  exact ⟨by linarith [(abs_le.mp hlo_err).1], by linarith [(abs_le.mp hup_err).2]⟩

/-- $k$-step iterated monotone Tauberian differencing: transfers an asymptotic expansion of degree
$k + 1$ with logarithmic saving $2^k$ on an iterated monotone integral $G(k, x)$ down to an
asymptotic expansion of degree $1$ with logarithmic saving $1$ on $G(0, x)$, multiplying the
leading coefficient by $(k + 1)!$. -/
theorem exists_asymp_of_iterated_monotone_integral
    (k : ℕ) {G : ℕ → ℝ → ℝ}
    (hmono : ∀ j ≤ k, MonotoneOn (G j) (Set.Ici 0))
    (hint : ∀ j < k, ∀ x : ℝ, 0 ≤ x → G (j + 1) x = ∫ t in (0 : ℝ)..x, G j t)
    {M : ℕ} (hM : 1 ≤ M) {α X C : ℝ} (hX : 2 ≤ X) (hC : 0 < C) {c : ℕ → ℝ}
    (hGk : ∀ x : ℝ, X ≤ x →
      |G k x - ∑ m ∈ Finset.range M, c m * x ^ (k + 1) * Real.log x ^ (α - (m : ℝ))| ≤
        C * x ^ (k + 1) * Real.log x ^ (α - (2 ^ k : ℝ))) :
    ∃ c' : ℕ → ℝ, c' 0 = ((k + 1).factorial : ℝ) * c 0 ∧
      ∃ X' ≥ (2 : ℝ), ∃ C' > 0, ∀ x : ℝ, X' ≤ x →
        |G 0 x - ∑ m ∈ Finset.range (M + k), c' m * x * Real.log x ^ (α - (m : ℝ))| ≤
          C' * x * Real.log x ^ (α - 1) := by
  induction k generalizing M X C c with
  | zero =>
    refine ⟨c, by simp, X, hX, C, hC, fun x hx ↦ ?_⟩
    simpa using hGk x hx
  | succ k ih =>
    have hE_pos : (0 : ℝ) < (2 ^ (k + 1) : ℝ) := by positivity
    obtain ⟨c₁, hc₁0, X₁, hX₁, C₁, hC₁, hGk'⟩ := exists_asymp_of_monotone_integral_asymp
      (hmono k (Nat.le_succ k)) (hint k (Nat.lt_succ_self k))
      (Nat.succ_pos k) hM hE_pos hX hC hGk
    have hdiv : (2 ^ (k + 1) : ℝ) / 2 = (2 ^ k : ℝ) := by rw [pow_succ]; ring
    rw [hdiv] at hGk'
    obtain ⟨c', hc'0, X', hX', C', hC', hG0⟩ := ih
      (fun j hj ↦ hmono j (hj.trans (Nat.le_succ k)))
      (fun j hj ↦ hint j (hj.trans (Nat.lt_succ_self k)))
      (by omega) hX₁ hC₁ hGk'
    refine ⟨c', ?_, X', hX', C', hC', ?_⟩
    · rw [hc'0, hc₁0, Nat.succ_eq_add_one]
      have hfac : ((k + 1 + 1).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
        rw [show k + 1 + 1 = (k + 1).succ by rfl, Nat.factorial_succ]
        push_cast; ring
      rw [hfac]; ring
    · rw [show M + (k + 1) = (M + 1) + k by omega]; exact hG0

/-- Non-vacuity check: applying one-step monotone differencing to $g_0(x) = x$ and
$g_1(x) = x^2 / 2$ recovers leading coefficient $2 \cdot (1/2) = 1$. -/
theorem monotone_integral_asymp_id :
    ∃ c' : ℕ → ℝ, c' 0 = 1 ∧ ∃ X' ≥ (2 : ℝ), ∃ C' > 0, ∀ x : ℝ, X' ≤ x →
      |x - ∑ m ∈ Finset.range 2, c' m * x * Real.log x ^ (0 - (m : ℝ))| ≤
        C' * x * Real.log x ^ (0 - (1 : ℝ) / 2) := by
  have hmono : MonotoneOn (fun t : ℝ ↦ t) (Set.Ici 0) := fun _ _ _ _ h ↦ h
  have hint : ∀ x : ℝ, 0 ≤ x → x ^ 2 / 2 = ∫ t in (0 : ℝ)..x, t := fun x _ ↦ by
    rw [integral_id]; ring
  obtain ⟨c', hc'0, X', hX', C', hC', hbound⟩ := exists_asymp_of_monotone_integral_asymp
    (d := 1) (M := 1) (α := 0) (E := 1) (X := 2) (C := 1) (c := fun _ ↦ 1 / 2)
    hmono hint le_rfl le_rfl one_pos le_rfl one_pos fun x hx ↦ by
      have hLx : 0 < Real.log x := Real.log_pos (by linarith)
      simp only [Finset.sum_range_one, Nat.cast_zero, sub_zero, Real.rpow_zero, mul_one]
      rw [show x ^ 2 / 2 - (1 / 2) * x ^ (1 + 1) = 0 by ring, abs_zero]
      positivity
  refine ⟨c', by rw [hc'0]; norm_num, X', hX', C', hC', fun x hx ↦ ?_⟩
  simpa using hbound x hx

end Real
