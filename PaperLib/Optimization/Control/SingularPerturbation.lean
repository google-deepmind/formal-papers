/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete-Time Global Exponential Stability and Singular Perturbation Descent

Reusable stability and smoothness infrastructure for discrete-time feedback-interconnected and
two-timescale dynamical systems:

1. **Discrete-time global exponential stability (`Dynamics.IsDiscreteGloballyExpStableIn`)**:
   exponential decay `‖f^[n] x - xstar‖ ≤ C * ρ ^ n * ‖x - xstar‖` on `s : Set E` with
   `C > 0` and `0 ≤ ρ < 1`, together with subset monotonicity, `T1Space` fixed-point necessity,
   Lyapunov stability and `IsDiscreteGloballyAsymptoticallyStableIn` implications, continuous-rate
   `Real.exp (-c * n)` equivalence (`Dynamics.isDiscreteGloballyExpStableIn_iff_exp`), and a
   general quadratic Lyapunov certificate on forward-invariant domains
   (`Dynamics.isDiscreteGloballyExpStableIn_of_quadratic_lyapunov`).
2. **Smooth-gradient variation bounds (`Optimization`)**: vanishing of directional equilibrium
   gradients (`Optimization.inner_fderiv_sub_eq_zero_of_nonneg_of_le_norm_sq_on_convex`) and
   interior quadratic stationarity (`Optimization.grad_eq_zero_of_nonneg_of_le_norm_sq_eventually`),
   yielding the bilinear variation estimate
   `|f x - f y| ≤ (L / 2) * ‖x - y‖ * (‖x - xstar‖ + ‖y - xstar‖)` both on arbitrary convex sets
   (`Optimization.abs_sub_le_half_mul_norm_mul_add_on_convex`) and globally
   (`Optimization.abs_sub_le_half_mul_norm_mul_add_of_hasLipschitzGrad`).
3. **Two-timescale quadratic descent
   (`Dynamics.exists_delta_bar_two_timescale_quadratic_descent`)**:
   explicit tuning of a timescale threshold `δbar ∈ Set.Ioo 0 δmax` so coupled `O(δ)`-perturbed
   slow–fast quadratic Lyapunov differences decay uniformly across all `δ ∈ Set.Ioo 0 δbar`.
4. **Nontrivial `EuclideanSpace ℝ (Fin 2)` witnesses**: concrete contracting and non-contracting
   maps together with smoothness variation sharpness bounds on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Dynamics.IsDiscreteGloballyExpStableIn`, `Dynamics.isDiscreteGloballyExpStableIn_def`,
  `Dynamics.isDiscreteGloballyExpStableIn_iff`, `Dynamics.IsDiscreteGloballyExpStableIn.mono`,
  `Dynamics.IsDiscreteGloballyExpStableIn.isFixedPt`,
  `Dynamics.IsDiscreteGloballyExpStableIn.tendsto`,
  `Dynamics.IsDiscreteGloballyExpStableIn.isDiscreteLyapunovStableIn`,
  `Dynamics.IsDiscreteGloballyExpStableIn.isDiscreteGloballyAsymptoticallyStableIn`,
  `Dynamics.isDiscreteGloballyExpStableIn_iff_exp`,
  `Dynamics.isDiscreteGloballyExpStableIn_of_quadratic_lyapunov`.
- `Optimization.inner_fderiv_sub_eq_zero_of_nonneg_of_le_norm_sq_on_convex`,
  `Optimization.grad_eq_zero_of_nonneg_of_le_norm_sq_eventually`,
  `Optimization.abs_sub_le_half_mul_norm_mul_add_on_convex`,
  `Optimization.abs_sub_le_half_mul_norm_mul_add_of_hasLipschitzGrad`.
- `Dynamics.exists_delta_bar_two_timescale_quadratic_descent`.
- `Dynamics.isDiscreteGloballyExpStableIn_half_smul_finTwo`,
  `Dynamics.not_isDiscreteGloballyExpStableIn_id_finTwo`,
  `Optimization.half_norm_sq_abs_sub_le_closedBall_finTwo`,
  `Optimization.not_abs_sub_le_half_mul_norm_mul_add_of_lt_one_finTwo`.

## References

* Stefano Di Gregorio, Guido Carnevale, Giuseppe Notarstefano, *Nonlinear MPC for
  Feedback-Interconnected Systems: a Suboptimal and Reduced-Order Model Approach*,
  arXiv:2511.19336 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

/-! ### 1. Discrete-time global exponential stability and quadratic Lyapunov certificates -/

namespace Dynamics

section GlobalExpStable

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A point `xstar : E` is **discrete-time globally exponentially stable in `s : Set E`** under
`f : E → E` if there exist constants `C > 0` and `0 ≤ ρ < 1` such that every trajectory starting at
`x ∈ s` satisfies `‖f^[n] x - xstar‖ ≤ C * ρ ^ n * ‖x - xstar‖` for all `n : ℕ`. -/
def IsDiscreteGloballyExpStableIn (f : E → E) (s : Set E) (xstar : E) : Prop :=
  ∃ C > (0 : ℝ), ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ x ∈ s, ∀ n : ℕ, ‖f^[n] x - xstar‖ ≤ C * ρ ^ n * ‖x - xstar‖

/-- Definitional equality for `Dynamics.IsDiscreteGloballyExpStableIn`. -/
theorem isDiscreteGloballyExpStableIn_def (f : E → E) (s : Set E) (xstar : E) :
    IsDiscreteGloballyExpStableIn f s xstar =
      (∃ C > (0 : ℝ), ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ x ∈ s, ∀ n : ℕ, ‖f^[n] x - xstar‖ ≤ C * ρ ^ n * ‖x - xstar‖) := rfl

/-- Characterization of `Dynamics.IsDiscreteGloballyExpStableIn`. -/
@[simp, grind =]
theorem isDiscreteGloballyExpStableIn_iff {f : E → E} {s : Set E} {xstar : E} :
    IsDiscreteGloballyExpStableIn f s xstar ↔
      ∃ C > (0 : ℝ), ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ x ∈ s, ∀ n : ℕ, ‖f^[n] x - xstar‖ ≤ C * ρ ^ n * ‖x - xstar‖ := Iff.rfl

/-- Global exponential stability in `s` is downward-closed in the constraint set `s`. -/
theorem IsDiscreteGloballyExpStableIn.mono {f : E → E} {s₁ s₂ : Set E} {xstar : E}
    (h : IsDiscreteGloballyExpStableIn f s₂ xstar) (hsub : s₁ ⊆ s₂) :
    IsDiscreteGloballyExpStableIn f s₁ xstar := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, hbound⟩ := h
  exact ⟨C, hC, ρ, hρ0, hρ1, fun x hx n ↦ hbound x (hsub hx) n⟩

/-- Every trajectory starting in `s` converges to `xstar` under global exponential stability. -/
theorem IsDiscreteGloballyExpStableIn.tendsto {f : E → E} {s : Set E} {xstar x : E}
    (h : IsDiscreteGloballyExpStableIn f s xstar) (hx : x ∈ s) :
    Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝 xstar) := by
  obtain ⟨C, _, ρ, hρ0, hρ1, hbound⟩ := h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ ↦ C * ρ ^ n * ‖x - xstar‖) atTop (𝓝 0) := by
    simpa [zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C).mul_const ‖x - xstar‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hbound x hx n) hlim

/-- Global exponential stability implies relative Lyapunov stability. -/
theorem IsDiscreteGloballyExpStableIn.isDiscreteLyapunovStableIn {f : E → E} {s : Set E}
    {xstar : E} (h : IsDiscreteGloballyExpStableIn f s xstar) :
    IsDiscreteLyapunovStableIn f s xstar := by
  rw [isDiscreteLyapunovStableIn_iff_norm]
  obtain ⟨C, hC, ρ, hρ0, hρ1, hbound⟩ := h
  intro ε hε
  refine ⟨ε / C, div_pos hε hC, fun x hxs hxδ n ↦ ?_⟩
  have hpow : ρ ^ n ≤ 1 := pow_le_one₀ hρ0 hρ1.le
  calc
    ‖f^[n] x - xstar‖ ≤ C * ρ ^ n * ‖x - xstar‖ := hbound x hxs n
    _ ≤ C * 1 * ‖x - xstar‖ := by gcongr
    _ = C * ‖x - xstar‖ := by ring
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hxδ hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Global exponential stability in `s` implies global asymptotic stability in `s`. -/
theorem IsDiscreteGloballyExpStableIn.isDiscreteGloballyAsymptoticallyStableIn {f : E → E}
    {s : Set E} {xstar : E} (h : IsDiscreteGloballyExpStableIn f s xstar) :
    IsDiscreteGloballyAsymptoticallyStableIn f s xstar :=
  ⟨h.isDiscreteLyapunovStableIn, fun _ hx ↦ h.tendsto hx⟩

/-- In a `T1Space`, if `xstar ∈ s` and `xstar` is globally exponentially stable in `s`, then
`xstar` is a fixed point of `f`. -/
theorem IsDiscreteGloballyExpStableIn.isFixedPt [T1Space E] {f : E → E} {s : Set E}
    {xstar : E} (h : IsDiscreteGloballyExpStableIn f s xstar) (hx : xstar ∈ s) :
    Function.IsFixedPt f xstar :=
  h.isDiscreteLyapunovStableIn.isFixedPt hx

/-- Equivalence between geometric decay `C * ρ ^ n * ‖x - xstar‖` (`0 ≤ ρ < 1`) and continuous
exponential decay `C * Real.exp (-c * n) * ‖x - xstar‖` (`c > 0`). -/
theorem isDiscreteGloballyExpStableIn_iff_exp {f : E → E} {s : Set E} {xstar : E} :
    IsDiscreteGloballyExpStableIn f s xstar ↔
      ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
        ∀ x ∈ s, ∀ n : ℕ, ‖f^[n] x - xstar‖ ≤ C * Real.exp (-c * n) * ‖x - xstar‖ := by
  constructor
  · rintro ⟨C, hC, ρ, hρ0, hρ1, hbound⟩
    let ρ' : ℝ := max ρ (1 / 2)
    have hρ'_pos : 0 < ρ' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hρ'_lt : ρ' < 1 := max_lt hρ1 (by norm_num)
    refine ⟨C, hC, -Real.log ρ', neg_pos.mpr (Real.log_neg hρ'_pos hρ'_lt), fun x hx n ↦ ?_⟩
    have hρ_le : ρ ^ n ≤ ρ' ^ n := pow_le_pow_left₀ hρ0 (le_max_left _ _) n
    have hexp : Real.exp (-(-Real.log ρ') * (n : ℝ)) = ρ' ^ n := by
      rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log hρ'_pos]
    rw [hexp]
    exact (hbound x hx n).trans (by gcongr)
  · rintro ⟨C, hC, c, hc, hbound⟩
    have hlt1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
    refine ⟨C, hC, Real.exp (-c), (Real.exp_pos (-c)).le, hlt1, fun x hx n ↦ ?_⟩
    have hexp : Real.exp (-c) ^ n = Real.exp (-c * (n : ℝ)) := by
      rw [← Real.exp_natCast_mul, mul_comm]
    simpa [hexp] using hbound x hx n

/-- **Discrete Quadratic Lyapunov Theorem**: if `s : Set E` is forward-invariant under `f` and `V`
satisfies quadratic sandwich bounds `c₁ * ‖x - xstar‖ ^ 2 ≤ V x ≤ c₂ * ‖x - xstar‖ ^ 2` together
with one-step decrease `V (f x) - V x ≤ -c₃ * ‖x - xstar‖ ^ 2` on `s` (`c₁, c₂, c₃ > 0`), then
`xstar` is globally exponentially stable in `s` under `f`. -/
theorem isDiscreteGloballyExpStableIn_of_quadratic_lyapunov {f : E → E} {s : Set E} {xstar : E}
    {V : E → ℝ} {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hinv : ∀ x ∈ s, f x ∈ s)
    (hlow : ∀ x ∈ s, c₁ * ‖x - xstar‖ ^ 2 ≤ V x)
    (hupp : ∀ x ∈ s, V x ≤ c₂ * ‖x - xstar‖ ^ 2)
    (hdec : ∀ x ∈ s, V (f x) - V x ≤ -c₃ * ‖x - xstar‖ ^ 2) :
    IsDiscreteGloballyExpStableIn f s xstar := by
  let ρ : ℝ := max 0 (1 - c₃ / c₂)
  have hρ0 : 0 ≤ ρ := le_max_left _ _
  have hρ1 : ρ < 1 := max_lt zero_lt_one (sub_lt_self 1 (div_pos hc₃ hc₂))
  have hVstep : ∀ x ∈ s, V (f x) ≤ ρ * V x := by
    intro x hx
    have hVx0 : 0 ≤ V x := le_trans (mul_nonneg hc₁.le (sq_nonneg _)) (hlow x hx)
    have hdiv : V x / c₂ ≤ ‖x - xstar‖ ^ 2 := by
      have h := div_le_div_of_nonneg_right (hupp x hx) hc₂.le
      rwa [mul_div_cancel_left₀ _ hc₂.ne'] at h
    have hmul : c₃ * (V x / c₂) ≤ c₃ * ‖x - xstar‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv hc₃.le
    have hdec_step := hdec x hx
    have hdec' : V (f x) ≤ (1 - c₃ / c₂) * V x := by
      have hid : (1 - c₃ / c₂) * V x = V x - c₃ * (V x / c₂) := by ring
      linarith
    exact hdec'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hVx0)
  have hiter_mem : ∀ x ∈ s, ∀ n : ℕ, f^[n] x ∈ s := by
    intro x hx n
    induction n with
    | zero => simpa using hx
    | succ k ih => simpa [Function.iterate_succ_apply'] using hinv (f^[k] x) ih
  have hViter : ∀ x ∈ s, ∀ n : ℕ, V (f^[n] x) ≤ ρ ^ n * V x := by
    intro x hx n
    induction n with
    | zero => simp
    | succ k ih =>
        calc
          V (f^[k + 1] x) = V (f (f^[k] x)) := by rw [Function.iterate_succ_apply']
          _ ≤ ρ * V (f^[k] x) := hVstep (f^[k] x) (hiter_mem x hx k)
          _ ≤ ρ * (ρ ^ k * V x) := mul_le_mul_of_nonneg_left ih hρ0
          _ = ρ ^ (k + 1) * V x := by rw [pow_succ', mul_assoc]
  have hsqrt_lt : Real.sqrt ρ < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hρ0 hρ1
  have hsqrt_pow : ∀ n : ℕ, Real.sqrt (ρ ^ n) = Real.sqrt ρ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, Real.sqrt_mul (pow_nonneg hρ0 k), ih, pow_succ]
  refine ⟨Real.sqrt (c₂ / c₁), Real.sqrt_pos.mpr (div_pos hc₂ hc₁),
    Real.sqrt ρ, Real.sqrt_nonneg ρ, hsqrt_lt, fun x hx n ↦ ?_⟩
  have hsq : ‖f^[n] x - xstar‖ ^ 2 ≤ (c₂ / c₁) * ρ ^ n * ‖x - xstar‖ ^ 2 := by
    have h1 := (hlow (f^[n] x) (hiter_mem x hx n)).trans (hViter x hx n)
    have h2 : ρ ^ n * V x ≤ ρ ^ n * (c₂ * ‖x - xstar‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hupp x hx) (pow_nonneg hρ0 n)
    have h3 : c₁ * ‖f^[n] x - xstar‖ ^ 2 ≤ c₂ * ρ ^ n * ‖x - xstar‖ ^ 2 := by
      have hid : ρ ^ n * (c₂ * ‖x - xstar‖ ^ 2) = c₂ * ρ ^ n * ‖x - xstar‖ ^ 2 := by ring
      linarith [h1.trans h2]
    have h4 := div_le_div_of_nonneg_right h3 hc₁.le
    rw [mul_div_cancel_left₀ _ hc₁.ne'] at h4
    simpa [mul_div_right_comm, mul_assoc] using h4
  calc
    ‖f^[n] x - xstar‖ = Real.sqrt (‖f^[n] x - xstar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((c₂ / c₁) * ρ ^ n * ‖x - xstar‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (c₂ / c₁) * Real.sqrt (ρ ^ n) * ‖x - xstar‖ := by
        rw [Real.sqrt_mul (mul_nonneg (div_pos hc₂ hc₁).le (pow_nonneg hρ0 n)),
          Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (div_pos hc₂ hc₁).le]
    _ = Real.sqrt (c₂ / c₁) * Real.sqrt ρ ^ n * ‖x - xstar‖ := by rw [hsqrt_pow n]

end GlobalExpStable

end Dynamics

/-! ### 2. Smooth-gradient variation bounds on convex sets and inner product spaces -/

namespace Optimization

section SmoothVariation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `s : Set E` is convex, `xstar ∈ s`, `0 ≤ f x ≤ c₂ * ‖x - xstar‖ ^ 2` for all `x ∈ s`, and
`f` has Fréchet derivative `innerSL ℝ g₀` at `xstar`, then `⟪g₀, y - xstar⟫ = 0` for every
`y ∈ s`. No interiority assumption on `xstar` is needed. -/
theorem inner_fderiv_sub_eq_zero_of_nonneg_of_le_norm_sq_on_convex {f : E → ℝ} {s : Set E}
    {xstar g₀ : E} {c₂ : ℝ} (hs : Convex ℝ s) (hxstar : xstar ∈ s)
    (hf : HasFDerivAt f (innerSL ℝ g₀) xstar)
    (hnonneg : ∀ x ∈ s, 0 ≤ f x) (hupp : ∀ x ∈ s, f x ≤ c₂ * ‖x - xstar‖ ^ 2)
    {y : E} (hy : y ∈ s) : ⟪g₀, y - xstar⟫ = 0 := by
  let φ : ℝ → ℝ := fun t ↦ f (xstar + t • (y - xstar))
  have hpath : HasDerivAt (fun t : ℝ ↦ xstar + t • (y - xstar)) (y - xstar) 0 := by
    have hd := ((hasDerivAt_id (0 : ℝ)).smul_const (y - xstar)).const_add xstar
    simpa only [id_eq, one_smul] using hd
  have hderiv0 : HasDerivAt φ ⟪g₀, y - xstar⟫ 0 := by
    have hf0 : HasFDerivAt f (innerSL ℝ g₀) (xstar + (0 : ℝ) • (y - xstar)) := by
      simpa only [zero_smul, add_zero] using hf
    simpa [φ, Function.comp_def, innerSL_apply_apply] using hf0.comp_hasDerivAt (0 : ℝ) hpath
  have hfxstar : f xstar = 0 := by
    have h0 := hnonneg xstar hxstar
    have h1 := hupp xstar hxstar
    simp at h1
    linarith
  have hslope_lim : Tendsto (fun t : ℝ ↦ φ t / t) (𝓝[>] 0) (𝓝 ⟪g₀, y - xstar⟫) := by
    have hsub_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 :=
      nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht)
    have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv0).mono_left hsub_nhds
    refine hsl.congr' (Eventually.of_forall fun t ↦ ?_)
    simp [φ, hfxstar, smul_eq_mul, div_eq_inv_mul]
  have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, xstar + t • (y - xstar) ∈ s := by
    intro t ht
    have hconv := hs hxstar hy (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hid : (1 - t) • xstar + t • y = xstar + t • (y - xstar) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rwa [hid] at hconv
  have hge0 : 0 ≤ ⟪g₀, y - xstar⟫ := by
    refine ge_of_tendsto hslope_lim ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact div_nonneg (hnonneg _ (hmem t ht)) ht.1.le
  have hle0 : ⟪g₀, y - xstar⟫ ≤ 0 := by
    have hlin_lim : Tendsto (fun t : ℝ ↦ c₂ * ‖y - xstar‖ ^ 2 * t) (𝓝[>] 0) (𝓝 0) := by
      have hct : Continuous (fun t : ℝ ↦ c₂ * ‖y - xstar‖ ^ 2 * t) := by fun_prop
      have hcw : ContinuousWithinAt (fun t : ℝ ↦ c₂ * ‖y - xstar‖ ^ 2 * t) (Ioi 0) 0 :=
        hct.continuousWithinAt
      simpa using hcw.tendsto
    refine le_of_tendsto_of_tendsto hslope_lim hlin_lim ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hsub := hupp _ (hmem t ht)
    have hnorm : ‖xstar + t • (y - xstar) - xstar‖ ^ 2 = t ^ 2 * ‖y - xstar‖ ^ 2 := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le, mul_pow]
    rw [hnorm] at hsub
    have hdiv := div_le_div_of_nonneg_right hsub ht.1.le
    calc
      φ t / t ≤ c₂ * (t ^ 2 * ‖y - xstar‖ ^ 2) / t := hdiv
      _ = c₂ * ‖y - xstar‖ ^ 2 * t := by field_simp [ht.1.ne']
  exact le_antisymm hle0 hge0

/-- If `xstar` satisfies `0 ≤ f x ≤ c₂ * ‖x - xstar‖ ^ 2` on a neighborhood of `xstar` and `f`
has Fréchet derivative `innerSL ℝ g₀` at `xstar`, then `g₀ = 0`. -/
theorem grad_eq_zero_of_nonneg_of_le_norm_sq_eventually {f : E → ℝ} {xstar g₀ : E} {c₂ : ℝ}
    (hf : HasFDerivAt f (innerSL ℝ g₀) xstar)
    (hnonneg : ∀ᶠ x in 𝓝 xstar, 0 ≤ f x)
    (hupp : ∀ᶠ x in 𝓝 xstar, f x ≤ c₂ * ‖x - xstar‖ ^ 2) : g₀ = 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hnonneg.and hupp)
  have hmem0 : xstar ∈ Metric.ball xstar r := Metric.mem_ball_self hr
  have hm_pos : 0 < max ‖g₀‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hinner : ⟪g₀, (xstar + (r / 2 / max ‖g₀‖ 1) • g₀) - xstar⟫ = 0 := by
    refine inner_fderiv_sub_eq_zero_of_nonneg_of_le_norm_sq_on_convex
      (convex_ball xstar r) hmem0 hf (fun x hx ↦ (hball hx).1) (fun x hx ↦ (hball hx).2) ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have hm : ‖g₀‖ ≤ max ‖g₀‖ 1 := le_max_left _ _
    calc
      r / 2 / max ‖g₀‖ 1 * ‖g₀‖ ≤ r / 2 / max ‖g₀‖ 1 * max ‖g₀‖ 1 := by gcongr
      _ = r / 2 := div_mul_cancel₀ _ hm_pos.ne'
      _ < r := half_lt_self hr
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hinner
  have hpos : (0 : ℝ) < r / 2 / max ‖g₀‖ 1 := by positivity
  rcases mul_eq_zero.mp hinner with h0 | hsq
  · exact absurd h0 hpos.ne'
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma abs_sub_le_half_mul_norm_mul_add_of_inner_sub_zero {L : ℝ} {f : E → ℝ} {g : E → E}
    {s : Set E} {xstar x y : E} (hs : Convex ℝ s) (hxstar : xstar ∈ s) (hL : 0 ≤ L)
    (hf : ∀ z ∈ s, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hlip : ∀ u ∈ s, ∀ v ∈ s, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hx : x ∈ s) (hy : y ∈ s) (hperp : ⟪g xstar, x - y⟫ = 0) :
    |f x - f y| ≤ L / 2 * ‖x - y‖ * (‖x - xstar‖ + ‖y - xstar‖) := by
  let γ : ℝ → E := fun t ↦ y + t • (x - y)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s := by
    intro t ht
    have hconv := hs hy hx (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    have hid : (1 - t) • y + t • x = γ t := by
      dsimp [γ]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rwa [hid] at hconv
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (f ∘ γ) ⟪g (γ t), x - y⟫ t := by
    intro t ht
    have htIcc : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using ht
    have hγd : HasDerivAt γ (x - y) t := by
      have hd := ((hasDerivAt_id t).smul_const (x - y)).const_add y
      simpa only [γ, id_eq, one_smul] using hd
    simpa [Function.comp_def, innerSL_apply_apply] using
      (hf (γ t) (hγ_mem t htIcc)).comp_hasDerivAt t hγd
  have hcont_g : ContinuousOn (fun t : ℝ ↦ ⟪g (γ t), x - y⟫) (Icc 0 1) := by
    refine ContinuousOn.inner ?_ continuousOn_const
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    rcases (mul_nonneg hL (norm_nonneg (x - y))).eq_or_lt with h0 | hpos
    · refine ⟨1, zero_lt_one, fun t' ht' _ ↦ ?_⟩
      have hle := hlip (γ t') (hγ_mem t' ht') (γ t) (hγ_mem t ht)
      have hdiff : γ t' - γ t = (t' - t) • (x - y) := by
        dsimp [γ]; rw [sub_smul]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs] at hle
      have hzero : L * (|t' - t| * ‖x - y‖) = 0 := by
        calc
          L * (|t' - t| * ‖x - y‖) = L * ‖x - y‖ * |t' - t| := by ring
          _ = 0 := by rw [← h0, zero_mul]
      rw [hzero] at hle
      simpa [dist_eq_norm] using hle.trans_lt hε
    · refine ⟨ε / (L * ‖x - y‖), div_pos hε hpos, fun t' ht' hdist ↦ ?_⟩
      have hle := hlip (γ t') (hγ_mem t' ht') (γ t) (hγ_mem t ht)
      have hdiff : γ t' - γ t = (t' - t) • (x - y) := by
        dsimp [γ]; rw [sub_smul]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs] at hle
      rw [Real.dist_eq] at hdist
      calc
        dist (g (γ t')) (g (γ t)) = ‖g (γ t') - g (γ t)‖ := dist_eq_norm _ _
        _ ≤ L * (|t' - t| * ‖x - y‖) := hle
        _ = L * ‖x - y‖ * |t' - t| := by ring
        _ < L * ‖x - y‖ * (ε / (L * ‖x - y‖)) := by gcongr
        _ = ε := mul_div_cancel₀ _ hpos.ne'
  have hcont_u : ContinuousOn (fun t : ℝ ↦ ⟪g (γ t), x - y⟫) (uIcc 0 1) := by
    rwa [uIcc_of_le zero_le_one]
  have hint : IntervalIntegrable (fun t : ℝ ↦ ⟪g (γ t), x - y⟫) volume 0 1 :=
    hcont_u.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hγ0 : γ 0 = y := by simp [γ]
  have hγ1 : γ 1 = x := by simp [γ]
  simp only [Function.comp_def, hγ0, hγ1] at hftc
  have hbound_fn : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖⟪g (γ t), x - y⟫‖ ≤ L * ‖x - y‖ * ((1 - t) * ‖y - xstar‖ + t * ‖x - xstar‖) := by
    intro t ht
    rw [Real.norm_eq_abs, ← sub_zero ⟪g (γ t), x - y⟫, ← hperp, ← inner_sub_left]
    have hcs := abs_real_inner_le_norm (g (γ t) - g xstar) (x - y)
    have hlg := hlip (γ t) (hγ_mem t ht) xstar hxstar
    have hseg : ‖γ t - xstar‖ ≤ (1 - t) * ‖y - xstar‖ + t * ‖x - xstar‖ := by
      have hid : (1 - t) • (y - xstar) + t • (x - xstar) = γ t - xstar := by
        dsimp [γ]
        rw [sub_smul, one_smul, smul_sub, smul_sub, smul_sub]
        abel
      rw [← hid]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2), Real.norm_of_nonneg ht.1]
    calc
      |⟪g (γ t) - g xstar, x - y⟫| ≤ ‖g (γ t) - g xstar‖ * ‖x - y‖ := hcs
      _ ≤ (L * ‖γ t - xstar‖) * ‖x - y‖ := by gcongr
      _ ≤ (L * ((1 - t) * ‖y - xstar‖ + t * ‖x - xstar‖)) * ‖x - y‖ := by gcongr
      _ = L * ‖x - y‖ * ((1 - t) * ‖y - xstar‖ + t * ‖x - xstar‖) := by ring
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ L * ‖x - y‖ * ((1 - t) * ‖y - xstar‖ + t * ‖x - xstar‖)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun t ht ↦ hbound_fn t (Ioc_subset_Icc_self ht))
    hint_rhs
  rw [hftc, Real.norm_eq_abs] at hnorm_int
  have hrhs : ∫ t in (0 : ℝ)..1, L * ‖x - y‖ * ((1 - t) * ‖y - xstar‖ + t * ‖x - xstar‖) =
      L / 2 * ‖x - y‖ * (‖x - xstar‖ + ‖y - xstar‖) := by
    have hi : ∫ t in (0 : ℝ)..1, ((1 - t) * ‖y - xstar‖ + t * ‖x - xstar‖) =
        (‖x - xstar‖ + ‖y - xstar‖) / 2 := by
      let F : ℝ → ℝ := fun s ↦ s * ‖y - xstar‖ + s ^ 2 / 2 * (‖x - xstar‖ - ‖y - xstar‖)
      have hderiv_ant : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt F ((1 - t) * ‖y - xstar‖ + t * ‖x - xstar‖) t := by
        intro t _
        have d1 : HasDerivAt (fun s : ℝ ↦ s * ‖y - xstar‖) (1 * ‖y - xstar‖) t :=
          (hasDerivAt_id t).mul_const ‖y - xstar‖
        have d2 : HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t :=
          (hasDerivAt_id t).mul (hasDerivAt_id t)
        have d3 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 * (‖x - xstar‖ - ‖y - xstar‖))
            ((1 * t + t * 1) / 2 * (‖x - xstar‖ - ‖y - xstar‖)) t := by
          have dsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (1 * t + t * 1) t := by
            simpa only [pow_two] using d2
          exact (dsq.div_const 2).mul_const (‖x - xstar‖ - ‖y - xstar‖)
        exact (d1.add d3).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_ant
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
      dsimp [F]
      ring
    rw [intervalIntegral.integral_const_mul, hi]
    ring
  exact hnorm_int.trans_eq hrhs

/-- **Convex-Domain Smooth Variation Estimate**: if `s : Set E` is convex with `xstar ∈ s`, `f` has
gradient `g` on `s` that is `L`-Lipschitz on `s`, and `0 ≤ f x ≤ c₂ * ‖x - xstar‖ ^ 2` on `s`,
then for all `x, y ∈ s`, `|f x - f y| ≤ (L / 2) * ‖x - y‖ * (‖x - xstar‖ + ‖y - xstar‖)`. -/
theorem abs_sub_le_half_mul_norm_mul_add_on_convex {L : ℝ} {f : E → ℝ} {g : E → E} {s : Set E}
    {xstar : E} {c₂ : ℝ} (hs : Convex ℝ s) (hxstar : xstar ∈ s) (hL : 0 ≤ L)
    (hf : ∀ x ∈ s, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hlip : ∀ x ∈ s, ∀ y ∈ s, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hnonneg : ∀ x ∈ s, 0 ≤ f x) (hupp : ∀ x ∈ s, f x ≤ c₂ * ‖x - xstar‖ ^ 2)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    |f x - f y| ≤ L / 2 * ‖x - y‖ * (‖x - xstar‖ + ‖y - xstar‖) := by
  have hperp : ⟪g xstar, x - y⟫ = 0 := by
    have hx0 := inner_fderiv_sub_eq_zero_of_nonneg_of_le_norm_sq_on_convex
      hs hxstar (hf xstar hxstar) hnonneg hupp hx
    have hy0 := inner_fderiv_sub_eq_zero_of_nonneg_of_le_norm_sq_on_convex
      hs hxstar (hf xstar hxstar) hnonneg hupp hy
    have hsub : x - y = (x - xstar) - (y - xstar) := by abel
    rw [hsub, inner_sub_right, hx0, hy0, sub_zero]
  exact abs_sub_le_half_mul_norm_mul_add_of_inner_sub_zero hs hxstar hL hf hlip hx hy hperp

/-- Global gradient-Lipschitz variation estimate: if `TauCeti.HasLipschitzGrad L f g` and
`g xstar = 0`, then `|f x - f y| ≤ (L / 2) * ‖x - y‖ * (‖x - xstar‖ + ‖y - xstar‖)` for all
`x, y : E`. -/
theorem abs_sub_le_half_mul_norm_mul_add_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : TauCeti.HasLipschitzGrad L f g) {xstar : E} (hg : g xstar = 0) (x y : E) :
    |f x - f y| ≤ L / 2 * ‖x - y‖ * (‖x - xstar‖ + ‖y - xstar‖) :=
  abs_sub_le_half_mul_norm_mul_add_of_inner_sub_zero convex_univ (mem_univ xstar) h.nonneg
    (fun z _ ↦ h.hasFDerivAt z) (fun u _ v _ ↦ h.lipschitz u v) (mem_univ x) (mem_univ y)
    (by simp [hg])

end SmoothVariation

end Optimization

/-! ### 3. Two-timescale quadratic Lyapunov descent -/

namespace Dynamics

/-- **Two-timescale quadratic Lyapunov tuning**: given slow decay rate `c₃ > 0`, fast decay rate
`d₃ > 0`, upper timescale bound `δmax > 0`, cross-coupling coefficient `B : ℝ`, and nonnegative
perturbation coefficients `Ax, Ay, Cy ≥ 0`, there exists `δbar ∈ Set.Ioo 0 δmax` such that for
every `δ ∈ Set.Ioo 0 δbar` there exists `η > 0` yielding uniform negative-definite quadratic
decrease `(-δ * c₃ + δ ^ 2 * Ax) * r ^ 2 + δ * B * r * s + (-d₃ + δ * Ay + δ ^ 2 * Cy) * s ^ 2`
`≤ -η * (r ^ 2 + s ^ 2)` for all `r, s ≥ 0`. -/
theorem exists_delta_bar_two_timescale_quadratic_descent {δmax c₃ d₃ Ax B Ay Cy : ℝ}
    (hδmax : 0 < δmax) (hc₃ : 0 < c₃) (hd₃ : 0 < d₃)
    (hAx : 0 ≤ Ax) (hAy : 0 ≤ Ay) (hCy : 0 ≤ Cy) :
    ∃ δbar ∈ Set.Ioo (0 : ℝ) δmax, ∀ δ ∈ Set.Ioo (0 : ℝ) δbar, ∃ η > (0 : ℝ),
      ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
        (-δ * c₃ + δ ^ 2 * Ax) * r ^ 2 + δ * B * r * s +
            (-d₃ + δ * Ay + δ ^ 2 * Cy) * s ^ 2 ≤
          -η * (r ^ 2 + s ^ 2) := by
  let K : ℝ := Ay + δmax * Cy + B ^ 2 / (2 * c₃)
  have hK : 0 ≤ K := by positivity
  let δ₁ : ℝ := c₃ / (4 * (Ax + 1))
  let δ₂ : ℝ := d₃ / (2 * (K + 1))
  let δbar : ℝ := min (δmax / 2) (min δ₁ δ₂)
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₂ : 0 < δ₂ := by positivity
  have hδbar_pos : 0 < δbar := lt_min (half_pos hδmax) (lt_min hδ₁ hδ₂)
  have hδbar_lt : δbar < δmax := (min_le_left _ _).trans_lt (half_lt_self hδmax)
  refine ⟨δbar, ⟨hδbar_pos, hδbar_lt⟩, fun δ hδ ↦ ?_⟩
  have hδ_pos : 0 < δ := hδ.1
  have hδ_lt_max : δ < δmax := hδ.2.trans hδbar_lt
  have hδ_le_δ₁ : δ ≤ δ₁ := hδ.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_δ₂ : δ ≤ δ₂ := hδ.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδAx : δ * Ax ≤ c₃ / 4 := by
    calc
      δ * Ax ≤ δ₁ * (Ax + 1) :=
        mul_le_mul hδ_le_δ₁ (le_add_of_nonneg_right zero_le_one) hAx (by positivity)
      _ = c₃ / 4 := by dsimp [δ₁]; field_simp [show Ax + 1 ≠ 0 by positivity]
  have hδK : δ * K ≤ d₃ / 2 := by
    calc
      δ * K ≤ δ₂ * (K + 1) :=
        mul_le_mul hδ_le_δ₂ (le_add_of_nonneg_right zero_le_one) hK (by positivity)
      _ = d₃ / 2 := by dsimp [δ₂]; field_simp [show K + 1 ≠ 0 by positivity]
  have hslow : -δ * c₃ + δ ^ 2 * Ax + δ * (c₃ / 2) ≤ -(δ * c₃ / 4) := by
    have hmul : δ * (δ * Ax) ≤ δ * (c₃ / 4) := mul_le_mul_of_nonneg_left hδAx hδ_pos.le
    have hid1 : δ * (δ * Ax) = δ ^ 2 * Ax := by ring
    have hid2 : -δ * c₃ + δ * (c₃ / 4) + δ * (c₃ / 2) = -(δ * c₃ / 4) := by ring
    linarith
  have hfast : -d₃ + δ * Ay + δ ^ 2 * Cy + δ * (B ^ 2 / (2 * c₃)) ≤ -(d₃ / 2) := by
    have hδCy : δ ^ 2 * Cy ≤ δ * (δmax * Cy) := by
      have hc : δ * Cy ≤ δmax * Cy := mul_le_mul_of_nonneg_right hδ_lt_max.le hCy
      have hm := mul_le_mul_of_nonneg_left hc hδ_pos.le
      have hid : δ * (δ * Cy) = δ ^ 2 * Cy := by ring
      linarith
    have hidK : δ * K = δ * Ay + δ * (δmax * Cy) + δ * (B ^ 2 / (2 * c₃)) := by dsimp [K]; ring
    linarith
  let η : ℝ := min (δ * c₃ / 4) (d₃ / 2)
  have hη : 0 < η := lt_min (by positivity) (half_pos hd₃)
  refine ⟨η, hη, fun r s _ _ ↦ ?_⟩
  have hyoung : B * r * s ≤ c₃ / 2 * r ^ 2 + B ^ 2 / (2 * c₃) * s ^ 2 := by
    have hsq : 0 ≤ (c₃ * r - B * s) ^ 2 := sq_nonneg _
    have hdiv := div_le_div_of_nonneg_right hsq (show (0 : ℝ) ≤ 2 * c₃ by positivity)
    have hid : (c₃ * r - B * s) ^ 2 / (2 * c₃) =
        c₃ / 2 * r ^ 2 - B * r * s + B ^ 2 / (2 * c₃) * s ^ 2 := by
      field_simp [hc₃.ne']
      ring
    rw [zero_div, hid] at hdiv
    linarith
  have hδyoung : δ * B * r * s ≤ δ * (c₃ / 2) * r ^ 2 + δ * (B ^ 2 / (2 * c₃)) * s ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hyoung hδ_pos.le
    have hid : δ * (c₃ / 2 * r ^ 2 + B ^ 2 / (2 * c₃) * s ^ 2) =
        δ * (c₃ / 2) * r ^ 2 + δ * (B ^ 2 / (2 * c₃)) * s ^ 2 := by ring
    have hidL : δ * (B * r * s) = δ * B * r * s := by ring
    linarith
  have hxcoeff : -δ * c₃ + δ ^ 2 * Ax + δ * (c₃ / 2) ≤ -η := by
    have hmin : η ≤ δ * c₃ / 4 := min_le_left _ _
    linarith
  have hycoeff : -d₃ + δ * Ay + δ ^ 2 * Cy + δ * (B ^ 2 / (2 * c₃)) ≤ -η := by
    have hmin : η ≤ d₃ / 2 := min_le_right _ _
    linarith
  calc
    (-δ * c₃ + δ ^ 2 * Ax) * r ^ 2 + δ * B * r * s + (-d₃ + δ * Ay + δ ^ 2 * Cy) * s ^ 2
        ≤ (-δ * c₃ + δ ^ 2 * Ax + δ * (c₃ / 2)) * r ^ 2 +
            (-d₃ + δ * Ay + δ ^ 2 * Cy + δ * (B ^ 2 / (2 * c₃))) * s ^ 2 := by
          have hexp : (-δ * c₃ + δ ^ 2 * Ax + δ * (c₃ / 2)) * r ^ 2 +
              (-d₃ + δ * Ay + δ ^ 2 * Cy + δ * (B ^ 2 / (2 * c₃))) * s ^ 2 =
              (-δ * c₃ + δ ^ 2 * Ax) * r ^ 2 +
                (δ * (c₃ / 2) * r ^ 2 + δ * (B ^ 2 / (2 * c₃)) * s ^ 2) +
                (-d₃ + δ * Ay + δ ^ 2 * Cy) * s ^ 2 := by ring
          linarith
    _ ≤ (-η) * r ^ 2 + (-η) * s ^ 2 := by gcongr
    _ = -η * (r ^ 2 + s ^ 2) := by ring

end Dynamics

/-! ### 4. Nontrivial `EuclideanSpace ℝ (Fin 2)` positive and sharpness witnesses -/

section Witnesses

namespace Dynamics

/-- Contraction witness: `x ↦ (1 / 2) • x` on `EuclideanSpace ℝ (Fin 2)` is globally
exponentially stable at `0` via the quadratic Lyapunov certificate `V x = ‖x‖ ^ 2`. -/
theorem isDiscreteGloballyExpStableIn_half_smul_finTwo :
    IsDiscreteGloballyExpStableIn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • x)
      univ 0 := by
  refine isDiscreteGloballyExpStableIn_of_quadratic_lyapunov (V := fun x ↦ ‖x‖ ^ 2)
    (c₁ := 1) (c₂ := 1) (c₃ := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ ↦ mem_univ _) (fun x _ ↦ by simp) (fun x _ ↦ by simp) (fun x _ ↦ ?_)
  rw [sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
  nlinarith [sq_nonneg ‖x‖]

/-- Sharpness witness: without strict quadratic decrease (`c₃ > 0`), the identity map on
`EuclideanSpace ℝ (Fin 2)` satisfies `V (id x) - V x = 0` for `V x = ‖x‖ ^ 2` yet fails
`IsDiscreteGloballyExpStableIn`. -/
theorem not_isDiscreteGloballyExpStableIn_id_finTwo :
    ¬ IsDiscreteGloballyExpStableIn (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      univ 0 := by
  intro h
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.equiv (Fin 2) ℝ |>.symm ![1, 0]
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      simp [e₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg e₀]
  have hlim : Tendsto (fun _ : ℕ ↦ e₀) atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) := by
    have ht := h.tendsto (mem_univ e₀)
    simpa using ht
  have heq : e₀ = 0 :=
    tendsto_nhds_unique (f := fun _ : ℕ ↦ e₀) (l := atTop) tendsto_const_nhds hlim
  rw [heq, norm_zero] at he₀
  norm_num at he₀

end Dynamics

namespace Optimization

/-- Positive application witness of `abs_sub_le_half_mul_norm_mul_add_on_convex` to
`x ↦ ‖x‖ ^ 2 / 2` on the closed unit ball in `EuclideanSpace ℝ (Fin 2)`. -/
theorem half_norm_sq_abs_sub_le_closedBall_finTwo {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1) :
    |‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2| ≤ 1 / 2 * ‖x - y‖ * (‖x‖ + ‖y‖) := by
  have h := abs_sub_le_half_mul_norm_mul_add_on_convex
    (f := fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 / 2)
    (g := id) (s := closedBall 0 1) (xstar := 0) (c₂ := 1 / 2)
    (convex_closedBall 0 1) (mem_closedBall_self zero_le_one) zero_le_one
    (fun z _ ↦ TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt z)
    (fun u _ v _ ↦ TauCeti.hasLipschitzGrad_half_norm_sq.lipschitz u v)
    (fun z _ ↦ by positivity) (fun z _ ↦ by rw [sub_zero]; linarith) hx hy
  simpa using h

/-- Sharpness witness: on `EuclideanSpace ℝ (Fin 2)`, the constant `L = 1` in the variation bound
for `x ↦ ‖x‖ ^ 2 / 2` cannot be improved to any `L < 1`. -/
theorem not_abs_sub_le_half_mul_norm_mul_add_of_lt_one_finTwo {L : ℝ} (hL : L < 1) :
    ¬ (∀ x y : EuclideanSpace ℝ (Fin 2),
      |‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2| ≤ L / 2 * ‖x - y‖ * (‖x - 0‖ + ‖y - 0‖)) := by
  intro h
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.equiv (Fin 2) ℝ |>.symm ![1, 0]
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      simp [e₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg e₀]
  have h0 := h e₀ 0
  simp [he₀] at h0
  linarith

end Optimization

end Witnesses
