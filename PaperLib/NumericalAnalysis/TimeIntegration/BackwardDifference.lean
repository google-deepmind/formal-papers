module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Backward Finite-Difference Quotients, Grid L² Stability, and Taylor Remainders

This module introduces the backward finite-difference quotient operator `backwardDiffQuot` on
vector-valued curves $w : \mathbb{R} \to E$ and establishes single-interval and uniform time-grid
$L^2$ stability bounds for $C^1$ Banach-space curves together with the exact backward Taylor
integral remainder identity and sharp $\frac{1}{3} (\Delta t)^2$ backward-Euler truncation error
estimates for $C^2$ Banach-space and scalar curves.

## Main declarations

- `backwardDiffQuot`, `backwardDiffQuot_def`, `backwardDiffQuot_apply`, `backwardDiffQuot_add`,
  `backwardDiffQuot_neg`, `backwardDiffQuot_sub`, `backwardDiffQuot_smul`,
  `backwardDiffQuot_const`, `smul_backwardDiffQuot`, `backwardDiffQuot_real_eq_div`:
  backward finite-difference quotient and its $\mathbb{R}$-linear and scalar-division API.
- `norm_sub_sq_le_sub_mul_integral_norm_deriv_sq`,
  `sum_norm_sub_sq_le_mul_integral_norm_deriv_sq`,
  `mul_sum_norm_backwardDiffQuot_sq_le_integral_norm_deriv_sq_of_contDiffOn`,
  `mul_sum_norm_backwardDiffQuot_sq_le_integral_norm_deriv_sq`,
  `pow_three_mul_sum_norm_backwardDiffQuot_sq_le_of_contDiffOn`,
  `pow_three_mul_sum_norm_backwardDiffQuot_sq_le`,
  `mul_sum_norm_sub_sq_le_sq_mul_integral_norm_deriv_sq`:
  single-interval and uniform time-grid $L^2$ bounds for $C^1$ Banach-space curves.
- `sub_smul_derivWithin_sub_eq_integral`, `norm_backwardDiffQuot_sub_deriv_sq_le`,
  `mul_sum_norm_backwardDiffQuot_sub_deriv_sq_le_third_of_contDiffOn`,
  `mul_sum_norm_backwardDiffQuot_sub_deriv_sq_le_third`,
  `mul_sum_norm_backwardDiffQuot_sub_deriv_sq_le`:
  exact backward Taylor integral remainder and sharp $\frac{1}{3} (\Delta t)^2$ backward-Euler
  truncation remainder bounds on Banach spaces.
- `mul_sum_backwardDiffQuot_sq_le_integral_deriv_sq_of_contDiffOn`,
  `mul_sum_backwardDiffQuot_sq_le_integral_deriv_sq`,
  `pow_three_mul_sum_backwardDiffQuot_sq_le`,
  `mul_sum_backwardDiffQuot_sub_deriv_sq_le_third`,
  `mul_sum_backwardDiffQuot_sub_deriv_sq_le`:
  scalar $\mathbb{R}$-valued specializations of the time-grid $L^2$ and Taylor remainder bounds.

## References

* Kirill V. Golubnichiy, Tianyang Wang, Andrey V. Nikitin, *An Evaluation of novel method of
  Ill-Posed Problem for the Black-Scholes Equation solution*, arXiv:2011.09136 (2020) (source
  licensed under CC BY 4.0).
-/

public section

section BackwardDiffQuotAlgebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- For a step size $\Delta t \in \mathbb{R}$, a vector-valued function $w : \mathbb{R} \to E$, and
a point $t \in \mathbb{R}$, the backward finite-difference quotient is
$\partial_t^+ w(t) = (\Delta t)^{-1} \cdot (w(t) - w(t - \Delta t))$. -/
@[expose] noncomputable def backwardDiffQuot (Δt : ℝ) (w : ℝ → E) (t : ℝ) : E :=
  (Δt)⁻¹ • (w t - w (t - Δt))

/-- Function-level unfolding of `backwardDiffQuot`. -/
lemma backwardDiffQuot_def (Δt : ℝ) (w : ℝ → E) :
    backwardDiffQuot Δt w = fun t ↦ (Δt)⁻¹ • (w t - w (t - Δt)) := rfl

/-- Pointwise evaluation of `backwardDiffQuot`:
$\partial_t^+ w(t) = (\Delta t)^{-1} \cdot (w(t) - w(t - \Delta t))$. -/
@[simp, grind =]
lemma backwardDiffQuot_apply (Δt : ℝ) (w : ℝ → E) (t : ℝ) :
    backwardDiffQuot Δt w t = (Δt)⁻¹ • (w t - w (t - Δt)) := rfl

/-- Pointwise additivity of `backwardDiffQuot`:
$\partial_t^+ (w + v)(t) = \partial_t^+ w(t) + \partial_t^+ v(t)$. -/
lemma backwardDiffQuot_add (Δt : ℝ) (w v : ℝ → E) (t : ℝ) :
    backwardDiffQuot Δt (fun s ↦ w s + v s) t =
      backwardDiffQuot Δt w t + backwardDiffQuot Δt v t := by
  simp only [backwardDiffQuot_apply, add_sub_add_comm, smul_add]

/-- Pointwise negation compatibility of `backwardDiffQuot`:
$\partial_t^+ (-w)(t) = -\partial_t^+ w(t)$. -/
lemma backwardDiffQuot_neg (Δt : ℝ) (w : ℝ → E) (t : ℝ) :
    backwardDiffQuot Δt (fun s ↦ -w s) t = -backwardDiffQuot Δt w t := by
  simp only [backwardDiffQuot_apply, neg_sub_neg, ← smul_neg, neg_sub]

/-- Pointwise subtraction compatibility of `backwardDiffQuot`:
$\partial_t^+ (w - v)(t) = \partial_t^+ w(t) - \partial_t^+ v(t)$. -/
lemma backwardDiffQuot_sub (Δt : ℝ) (w v : ℝ → E) (t : ℝ) :
    backwardDiffQuot Δt (fun s ↦ w s - v s) t =
      backwardDiffQuot Δt w t - backwardDiffQuot Δt v t := by
  simp only [backwardDiffQuot_apply, sub_sub_sub_comm, smul_sub]

/-- Scalar multiplication compatibility of `backwardDiffQuot`:
$\partial_t^+ (c \cdot w)(t) = c \cdot \partial_t^+ w(t)$. -/
lemma backwardDiffQuot_smul (Δt c : ℝ) (w : ℝ → E) (t : ℝ) :
    backwardDiffQuot Δt (fun s ↦ c • w s) t = c • backwardDiffQuot Δt w t := by
  rw [backwardDiffQuot_apply, backwardDiffQuot_apply, ← smul_sub, smul_comm]

/-- On constant functions, `backwardDiffQuot` vanishes identically. -/
lemma backwardDiffQuot_const (Δt : ℝ) (c : E) (t : ℝ) :
    backwardDiffQuot Δt (fun _ ↦ c) t = 0 := by
  simp only [backwardDiffQuot_apply, sub_self, smul_zero]

/-- For $\Delta t \ne 0$, scaling `backwardDiffQuot` by $\Delta t$ recovers the backward increment
$w(t) - w(t - \Delta t)$. -/
lemma smul_backwardDiffQuot {Δt : ℝ} (hΔt : Δt ≠ 0) (w : ℝ → E) (t : ℝ) :
    Δt • backwardDiffQuot Δt w t = w t - w (t - Δt) := by
  rw [backwardDiffQuot_apply, smul_smul, mul_inv_cancel₀ hΔt, one_smul]

end BackwardDiffQuotAlgebra

end

section IntervalIntegralGridHelpers

private lemma sum_uniform_grid_le_integral {Δt C : ℝ} (hΔt : 0 < Δt) {N : ℕ}
    {F : ℕ → ℝ} {g : ℝ → ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume 0 (N * Δt))
    (hstep : ∀ k < N, Set.Icc ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt) ⊆ Set.Icc 0 (N * Δt) →
      F (k + 1) ≤ C * ∫ t in ((k : ℝ) * Δt)..(((k + 1 : ℕ) : ℝ) * Δt), g t) :
    ∑ n ∈ Finset.Icc 1 N, F n ≤ C * ∫ t in (0 : ℝ)..(N * Δt), g t := by
  have hN0 : (0 : ℝ) ≤ N * Δt := by positivity
  have hsub_k : ∀ k < N,
      Set.Icc ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt) ⊆ Set.Icc 0 (N * Δt) := by
    intro k hk t ht
    refine ⟨(by positivity : (0 : ℝ) ≤ (k : ℝ) * Δt).trans ht.1, ht.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hΔt.le
  have hint_step : ∀ k < N,
      IntervalIntegrable g MeasureTheory.volume ((k : ℝ) * Δt) (((k + 1 : ℕ) : ℝ) * Δt) := by
    intro k hk
    refine hg.mono_set ?_
    rw [Set.uIcc_of_le (by push_cast; nlinarith), Set.uIcc_of_le hN0]
    exact hsub_k k hk
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [add_comm 1]
  refine (Finset.sum_le_sum fun k hk ↦
    hstep k (Finset.mem_range.mp hk) (hsub_k k (Finset.mem_range.mp hk))).trans_eq ?_
  rw [← Finset.mul_sum]
  congr 1
  simpa only [Nat.cast_zero, zero_mul] using
    intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ) * Δt) hint_step

end IntervalIntegralGridHelpers

section NormedDerivIntegrability

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma intervalIntegrable_norm_deriv_sq_of_contDiffOn {a b : ℝ} (hab : a ≤ b) {w : ℝ → E}
    (hw : ContDiffOn ℝ 1 w (Set.Icc a b)) :
    IntervalIntegrable (fun t ↦ ‖deriv w t‖ ^ 2) MeasureTheory.volume a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  have hcont : ContinuousOn (derivWithin w (Set.Icc a b)) (Set.Icc a b) :=
    hw.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  have hae : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.uIoc a b),
      derivWithin w (Set.Icc a b) t = deriv w t := by
    rw [Set.uIoc_of_le hab, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioo] with t ht
    exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  exact ((hcont.norm.pow 2).intervalIntegrable_of_Icc hab).congr_ae
    (hae.mono fun _ h ↦ by dsimp only [Pi.pow_apply]; rw [h])

private lemma derivWithin_derivWithin_eq_deriv_two {a b t : ℝ} (ht : t ∈ Set.Ioo a b)
    (u : ℝ → E) :
    derivWithin (derivWithin u (Set.Icc a b)) (Set.Icc a b) t = deriv (deriv u) t := by
  have h1 : Filter.EventuallyEq (𝓝[Set.Icc a b] t) (derivWithin u (Set.Icc a b)) (deriv u) :=
    nhdsWithin_le_nhds (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2))
  rw [h1.derivWithin_eq (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)),
    derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

private lemma intervalIntegrable_norm_deriv_two_sq_of_contDiffOn {a b : ℝ} (hab : a ≤ b)
    {u : ℝ → E} (hu : ContDiffOn ℝ 2 u (Set.Icc a b)) :
    IntervalIntegrable (fun t ↦ ‖deriv (deriv u) t‖ ^ 2) MeasureTheory.volume a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  have huniq : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hlt
  have hcont2 : ContinuousOn (derivWithin (derivWithin u (Set.Icc a b)) (Set.Icc a b))
      (Set.Icc a b) := (hu.derivWithin huniq (by norm_num)).continuousOn_derivWithin huniq le_rfl
  have hae : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.uIoc a b),
      derivWithin (derivWithin u (Set.Icc a b)) (Set.Icc a b) t = deriv (deriv u) t := by
    rw [Set.uIoc_of_le hab, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioo] with t ht
    exact derivWithin_derivWithin_eq_deriv_two ht u
  exact ((hcont2.norm.pow 2).intervalIntegrable_of_Icc hab).congr_ae
    (hae.mono fun _ h ↦ by dsimp only [Pi.pow_apply]; rw [h])

end NormedDerivIntegrability

public section

section BanachBackwardDiffStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- On an interval $[a, b]$ with $a \le b$, any $C^1$ Banach-space curve $w : \mathbb{R} \to E$ on
$[a, b]$ satisfies $\|w(b) - w(a)\|^2 \le (b - a) \int_a^b \|w'(t)\|^2 \, dt$. -/
theorem norm_sub_sq_le_sub_mul_integral_norm_deriv_sq {a b : ℝ} (hab : a ≤ b) {w : ℝ → E}
    (hw : ContDiffOn ℝ 1 w (Set.Icc a b)) :
    ‖w b - w a‖ ^ 2 ≤ (b - a) * ∫ t in a..b, ‖deriv w t‖ ^ 2 := by
  have hint2 := intervalIntegrable_norm_deriv_sq_of_contDiffOn hab hw
  have hnorm : ‖w b - w a‖ ≤ ∫ t in a..b, ‖deriv w t‖ := by
    rw [← intervalIntegral.integral_deriv_of_contDiffOn_Icc hw hab]
    exact intervalIntegral.norm_integral_le_integral_norm hab
  have hcs := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hab hint2
  have hnonneg : 0 ≤ ∫ t in a..b, ‖deriv w t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  calc
    ‖w b - w a‖ ^ 2 ≤ (√(b - a) * √(∫ t in a..b, ‖deriv w t‖ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans hcs) 2
    _ = (b - a) * ∫ t in a..b, ‖deriv w t‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab), Real.sq_sqrt hnonneg]

/-- On a uniform time mesh $t_n = n \Delta t$ ($1 \le n \le N$, $\Delta t > 0$), if
$w : \mathbb{R} \to E$ is $C^1$ on $[0, N \Delta t]$, then
$\sum_{n=1}^N \|w(n \Delta t) - w((n - 1) \Delta t)\|^2 \le
\Delta t \int_0^{N \Delta t} \|w'(t)\|^2 \, dt$. -/
theorem sum_norm_sub_sq_le_mul_integral_norm_deriv_sq {Δt : ℝ} (hΔt : 0 < Δt) (N : ℕ)
    {w : ℝ → E} (hw : ContDiffOn ℝ 1 w (Set.Icc 0 (N * Δt))) :
    ∑ n ∈ Finset.Icc 1 N, ‖w (n * Δt) - w (((n - 1 : ℕ) : ℝ) * Δt)‖ ^ 2 ≤
      Δt * ∫ t in (0 : ℝ)..(N * Δt), ‖deriv w t‖ ^ 2 := by
  have hint2 := intervalIntegrable_norm_deriv_sq_of_contDiffOn (by positivity) hw
  refine sum_uniform_grid_le_integral hΔt hint2 fun k _ hsub ↦ ?_
  have hloc := norm_sub_sq_le_sub_mul_integral_norm_deriv_sq (by push_cast; nlinarith)
    (hw.mono hsub)
  have hdiff : ((k + 1 : ℕ) : ℝ) * Δt - (k : ℝ) * Δt = Δt := by
    push_cast
    ring
  have hksub : k + 1 - 1 = k := rfl
  rwa [hdiff, ← hksub] at hloc

/-- On a uniform time mesh $t_n = n \Delta t$ ($1 \le n \le N$, $\Delta t > 0$), if
$w : \mathbb{R} \to E$ is $C^1$ on $[0, N \Delta t]$, then
$\Delta t \sum_{n=1}^N \|\partial_t^+ w(n \Delta t)\|^2 \le
\int_0^{N \Delta t} \|w'(t)\|^2 \, dt$. -/
theorem mul_sum_norm_backwardDiffQuot_sq_le_integral_norm_deriv_sq_of_contDiffOn {Δt : ℝ}
    (hΔt : 0 < Δt) (N : ℕ) {w : ℝ → E} (hw : ContDiffOn ℝ 1 w (Set.Icc 0 (N * Δt))) :
    Δt * ∑ n ∈ Finset.Icc 1 N, ‖backwardDiffQuot Δt w (n * Δt)‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..(N * Δt), ‖deriv w t‖ ^ 2 := by
  have hsum := sum_norm_sub_sq_le_mul_integral_norm_deriv_sq hΔt N hw
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      Δt * ‖backwardDiffQuot Δt w (n * Δt)‖ ^ 2 =
        Δt⁻¹ * ‖w (n * Δt) - w (((n - 1 : ℕ) : ℝ) * Δt)‖ ^ 2 := by
    intro n hn
    have hshift : (n : ℝ) * Δt - Δt = ((n - 1 : ℕ) : ℝ) * Δt := by
      rw [Nat.cast_sub (Finset.mem_Icc.mp hn).1, Nat.cast_one]
      ring
    rw [backwardDiffQuot_apply, hshift, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hΔt,
      mul_pow, inv_pow]
    field_simp [hΔt.ne']
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hΔt.le)
  rwa [inv_mul_cancel_left₀ hΔt.ne'] at hmul

/-- For a globally $C^1$ Banach-space curve $w : \mathbb{R} \to E$ and $\Delta t > 0$,
$\Delta t \sum_{n=1}^N \|\partial_t^+ w(n \Delta t)\|^2 \le
\int_0^{N \Delta t} \|w'(t)\|^2 \, dt$. -/
theorem mul_sum_norm_backwardDiffQuot_sq_le_integral_norm_deriv_sq {Δt : ℝ} (hΔt : 0 < Δt)
    (N : ℕ) {w : ℝ → E} (hw : ContDiff ℝ 1 w) :
    Δt * ∑ n ∈ Finset.Icc 1 N, ‖backwardDiffQuot Δt w (n * Δt)‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..(N * Δt), ‖deriv w t‖ ^ 2 :=
  mul_sum_norm_backwardDiffQuot_sq_le_integral_norm_deriv_sq_of_contDiffOn hΔt N hw.contDiffOn

/-- Scaled $\Delta t^3$ backward-difference $L^2$ bound on $[0, N \Delta t]$: if
$w : \mathbb{R} \to E$ is $C^1$ on $[0, N \Delta t]$ and $\Delta t > 0$, then
$(\Delta t)^3 \sum_{n=1}^N \|\partial_t^+ w(n \Delta t)\|^2 \le
(\Delta t)^2 \int_0^{N \Delta t} \|w'(t)\|^2 \, dt$. -/
theorem pow_three_mul_sum_norm_backwardDiffQuot_sq_le_of_contDiffOn {Δt : ℝ} (hΔt : 0 < Δt)
    (N : ℕ) {w : ℝ → E} (hw : ContDiffOn ℝ 1 w (Set.Icc 0 (N * Δt))) :
    Δt ^ 3 * ∑ n ∈ Finset.Icc 1 N, ‖backwardDiffQuot Δt w (n * Δt)‖ ^ 2 ≤
      Δt ^ 2 * ∫ t in (0 : ℝ)..(N * Δt), ‖deriv w t‖ ^ 2 := by
  calc
    Δt ^ 3 * ∑ n ∈ Finset.Icc 1 N, ‖backwardDiffQuot Δt w (n * Δt)‖ ^ 2 =
        Δt ^ 2 * (Δt * ∑ n ∈ Finset.Icc 1 N, ‖backwardDiffQuot Δt w (n * Δt)‖ ^ 2) := by ring
    _ ≤ Δt ^ 2 * ∫ t in (0 : ℝ)..(N * Δt), ‖deriv w t‖ ^ 2 :=
      mul_le_mul_of_nonneg_left
        (mul_sum_norm_backwardDiffQuot_sq_le_integral_norm_deriv_sq_of_contDiffOn hΔt N hw)
        (sq_nonneg Δt)

/-- For a globally $C^1$ Banach-space curve $w : \mathbb{R} \to E$ and $\Delta t > 0$,
$(\Delta t)^3 \sum_{n=1}^N \|\partial_t^+ w(n \Delta t)\|^2 \le
(\Delta t)^2 \int_0^{N \Delta t} \|w'(t)\|^2 \, dt$. -/
theorem pow_three_mul_sum_norm_backwardDiffQuot_sq_le {Δt : ℝ} (hΔt : 0 < Δt) (N : ℕ)
    {w : ℝ → E} (hw : ContDiff ℝ 1 w) :
    Δt ^ 3 * ∑ n ∈ Finset.Icc 1 N, ‖backwardDiffQuot Δt w (n * Δt)‖ ^ 2 ≤
      Δt ^ 2 * ∫ t in (0 : ℝ)..(N * Δt), ‖deriv w t‖ ^ 2 :=
  pow_three_mul_sum_norm_backwardDiffQuot_sq_le_of_contDiffOn hΔt N hw.contDiffOn

/-- Scaled step-increment $L^2$ bound on $[0, N \Delta t]$: if $w : \mathbb{R} \to E$ is $C^1$ on
$[0, N \Delta t]$ and $\Delta t > 0$, then
$\Delta t \sum_{n=1}^N \|w(n \Delta t) - w((n - 1) \Delta t)\|^2 \le
(\Delta t)^2 \int_0^{N \Delta t} \|w'(t)\|^2 \, dt$. -/
theorem mul_sum_norm_sub_sq_le_sq_mul_integral_norm_deriv_sq {Δt : ℝ} (hΔt : 0 < Δt) (N : ℕ)
    {w : ℝ → E} (hw : ContDiffOn ℝ 1 w (Set.Icc 0 (N * Δt))) :
    Δt * ∑ n ∈ Finset.Icc 1 N, ‖w (n * Δt) - w (((n - 1 : ℕ) : ℝ) * Δt)‖ ^ 2 ≤
      Δt ^ 2 * ∫ t in (0 : ℝ)..(N * Δt), ‖deriv w t‖ ^ 2 := by
  calc
    Δt * ∑ n ∈ Finset.Icc 1 N, ‖w (n * Δt) - w (((n - 1 : ℕ) : ℝ) * Δt)‖ ^ 2 ≤
        Δt * (Δt * ∫ t in (0 : ℝ)..(N * Δt), ‖deriv w t‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (sum_norm_sub_sq_le_mul_integral_norm_deriv_sq hΔt N hw) hΔt.le
    _ = Δt ^ 2 * ∫ t in (0 : ℝ)..(N * Δt), ‖deriv w t‖ ^ 2 := by ring

end BanachBackwardDiffStability

section BanachBackwardDiffTaylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Exact backward Taylor integral remainder identity on $[a, b]$ ($a < b$): for $u$ of class $C^2$
on $[a, b]$,
$(b - a) \cdot D_{[a,b]} u(b) - (u(b) - u(a)) = \int_a^b (t - a) \cdot u''(t) \, dt$. -/
lemma sub_smul_derivWithin_sub_eq_integral {a b : ℝ} (hlt : a < b) {u : ℝ → E}
    (hu : ContDiffOn ℝ 2 u (Set.Icc a b)) :
    (b - a) • derivWithin u (Set.Icc a b) b - (u b - u a) =
      ∫ t in a..b, (t - a) • deriv (deriv u) t := by
  have huIcc : Set.uIcc b a = Set.Icc a b := Set.uIcc_of_ge hlt.le
  have htay := taylor_integral_remainder (f := u) (x := a) (x₀ := b) (n := 1)
    (by rw [huIcc]; exact hu)
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, zero_add, Nat.factorial_zero,
    Nat.cast_one, mul_one, pow_one, iteratedDerivWithin_one, huIcc, Nat.factorial_one,
    div_one] at htay
  norm_num at htay
  rw [intervalIntegral.integral_symm] at htay
  have hcongr : ∫ t in a..b, (a - t) • iteratedDerivWithin 2 u (Set.Icc a b) t =
      ∫ t in a..b, (a - t) • deriv (deriv u) t := by
    rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
      ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioo] with t ht
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_derivWithin_eq_deriv_two ht]
  rw [hcongr, ← intervalIntegral.integral_neg] at htay
  have hneg : (fun t ↦ -((a - t) • deriv (deriv u) t)) =
      fun t ↦ (t - a) • deriv (deriv u) t := by
    ext t
    rw [← neg_smul, neg_sub]
  rw [hneg] at htay
  rw [← htay, ← neg_sub b a, neg_smul]
  abel

/-- Single-step backward-Euler truncation remainder bound on $[t - \Delta t, t]$ ($\Delta t > 0$)
for $u : \mathbb{R} \to E$ differentiable at $t$ and $C^2$ on $[t - \Delta t, t]$:
$\|\partial_t^+ u(t) - u'(t)\|^2 \le
\frac{\Delta t}{3} \int_{t - \Delta t}^t \|u''(s)\|^2 \, ds$. -/
theorem norm_backwardDiffQuot_sub_deriv_sq_le {Δt t : ℝ} (hΔt : 0 < Δt) {u : ℝ → E}
    (hu : ContDiffOn ℝ 2 u (Set.Icc (t - Δt) t)) (hd : DifferentiableAt ℝ u t) :
    ‖backwardDiffQuot Δt u t - deriv u t‖ ^ 2 ≤
      (Δt / 3) * ∫ s in (t - Δt)..t, ‖deriv (deriv u) s‖ ^ 2 := by
  have hlt : t - Δt < t := by linarith
  have hab : t - Δt ≤ t := hlt.le
  have hdw_eq : derivWithin u (Set.Icc (t - Δt) t) t = deriv u t :=
    hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlt t ⟨hab, le_rfl⟩)
  have hrem := sub_smul_derivWithin_sub_eq_integral hlt hu
  have hlen : t - (t - Δt) = Δt := by ring
  rw [hlen, hdw_eq] at hrem
  have hint_g2 := intervalIntegrable_norm_deriv_two_sq_of_contDiffOn hab hu
  have hnorm_rem : ‖Δt • deriv u t - (u t - u (t - Δt))‖ ≤
      ∫ s in (t - Δt)..t, (s - (t - Δt)) * ‖deriv (deriv u) s‖ := by
    rw [hrem]
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq ?_
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioc] with s hs
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
  have hquot_eq : backwardDiffQuot Δt u t - deriv u t =
      -(Δt⁻¹ • (Δt • deriv u t - (u t - u (t - Δt)))) := by
    rw [backwardDiffQuot_apply, smul_sub (Δt⁻¹) (Δt • deriv u t), smul_smul,
      inv_mul_cancel₀ hΔt.ne', one_smul, neg_sub]
  have hnorm_quot : ‖backwardDiffQuot Δt u t - deriv u t‖ ≤
      Δt⁻¹ * ∫ s in (t - Δt)..t, (s - (t - Δt)) * ‖deriv (deriv u) s‖ := by
    rw [hquot_eq, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hΔt]
    exact mul_le_mul_of_nonneg_left hnorm_rem (inv_nonneg.mpr hΔt.le)
  have hmem_f : MeasureTheory.MemLp (fun s ↦ s - (t - Δt)) 2
      (MeasureTheory.volume.restrict (Set.Ioc (t - Δt) t)) :=
    (MeasureTheory.memLp_two_iff_integrable_sq
      (continuous_id.sub continuous_const).aestronglyMeasurable).mpr
      (((continuous_id.sub continuous_const).pow 2).intervalIntegrable (t - Δt) t).1
  have hgm : MeasureTheory.AEStronglyMeasurable (fun s ↦ ‖deriv (deriv u) s‖)
      (MeasureTheory.volume.restrict (Set.Ioc (t - Δt) t)) :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hint_g2.1.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_sq (norm_nonneg _))
  have hmem_g : MeasureTheory.MemLp (fun s ↦ ‖deriv (deriv u) s‖) 2
      (MeasureTheory.volume.restrict (Set.Ioc (t - Δt) t)) :=
    (MeasureTheory.memLp_two_iff_integrable_sq hgm).mpr hint_g2.1
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem_f hmem_g
  rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le hab] at hcs
  have hint_sq : ∫ s in (t - Δt)..t, (s - (t - Δt)) ^ 2 = Δt ^ 3 / 3 := by
    rw [intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ 2) (t - Δt), integral_pow]
    ring
  rw [hint_sq] at hcs
  calc
    ‖backwardDiffQuot Δt u t - deriv u t‖ ^ 2 ≤
        Δt⁻¹ ^ 2 * (∫ s in (t - Δt)..t, (s - (t - Δt)) * ‖deriv (deriv u) s‖) ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm_quot 2
    _ ≤ Δt⁻¹ ^ 2 * ((Δt ^ 3 / 3) * ∫ s in (t - Δt)..t, ‖deriv (deriv u) s‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (Δt / 3) * ∫ s in (t - Δt)..t, ‖deriv (deriv u) s‖ ^ 2 := by field_simp [hΔt.ne']

/-- **Time-grid backward-Euler truncation remainder bound** on $[0, N \Delta t]$ ($\Delta t > 0$):
if $u : \mathbb{R} \to E$ is $C^2$ on $[0, N \Delta t]$ and differentiable at $N \Delta t$ when
$N \ne 0$, then
$\Delta t \sum_{n=1}^N \|\partial_t^+ u(n \Delta t) - u'(n \Delta t)\|^2 \le
\frac{1}{3} (\Delta t)^2 \int_0^{N \Delta t} \|u''(t)\|^2 \, dt$. -/
theorem mul_sum_norm_backwardDiffQuot_sub_deriv_sq_le_third_of_contDiffOn {Δt : ℝ}
    (hΔt : 0 < Δt) (N : ℕ) {u : ℝ → E} (hu : ContDiffOn ℝ 2 u (Set.Icc 0 (N * Δt)))
    (hdN : N ≠ 0 → DifferentiableAt ℝ u (N * Δt)) :
    Δt * ∑ n ∈ Finset.Icc 1 N, ‖backwardDiffQuot Δt u (n * Δt) - deriv u (n * Δt)‖ ^ 2 ≤
      (1 / 3 : ℝ) * Δt ^ 2 * ∫ t in (0 : ℝ)..(N * Δt), ‖deriv (deriv u) t‖ ^ 2 := by
  have hint_g2 := intervalIntegrable_norm_deriv_two_sq_of_contDiffOn (by positivity) hu
  have hsum_le : ∑ n ∈ Finset.Icc 1 N,
        ‖backwardDiffQuot Δt u (n * Δt) - deriv u (n * Δt)‖ ^ 2 ≤
      (Δt / 3) * ∫ t in (0 : ℝ)..(N * Δt), ‖deriv (deriv u) t‖ ^ 2 := by
    refine sum_uniform_grid_le_integral hΔt hint_g2 fun k hk hsub ↦ ?_
    have hshift : ((k + 1 : ℕ) : ℝ) * Δt - Δt = (k : ℝ) * Δt := by
      push_cast
      ring
    have hk1 : k + 1 ≤ N := by omega
    have hdiff_k : DifferentiableAt ℝ u (((k + 1 : ℕ) : ℝ) * Δt) := by
      rcases hk1.eq_or_lt with hkeq | hklt
      · rw [hkeq]
        exact hdN (by omega)
      · have hpos_k1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * Δt := by positivity
        have hlt_N : ((k + 1 : ℕ) : ℝ) * Δt < N * Δt :=
          mul_lt_mul_of_pos_right (by exact_mod_cast hklt) hΔt
        exact ((hu (((k + 1 : ℕ) : ℝ) * Δt) ⟨hpos_k1.le, hlt_N.le⟩).differentiableWithinAt
          (by norm_num)).differentiableAt (Icc_mem_nhds hpos_k1 hlt_N)
    have hcd_k : ContDiffOn ℝ 2 u
        (Set.Icc (((k + 1 : ℕ) : ℝ) * Δt - Δt) (((k + 1 : ℕ) : ℝ) * Δt)) := by
      rw [hshift]
      exact hu.mono hsub
    have hloc := norm_backwardDiffQuot_sub_deriv_sq_le hΔt hcd_k hdiff_k
    rwa [hshift] at hloc
  exact (mul_le_mul_of_nonneg_left hsum_le hΔt.le).trans_eq (by ring)

/-- For a globally $C^2$ Banach-space curve $u : \mathbb{R} \to E$ and $\Delta t > 0$,
$\Delta t \sum_{n=1}^N \|\partial_t^+ u(n \Delta t) - u'(n \Delta t)\|^2 \le
\frac{1}{3} (\Delta t)^2 \int_0^{N \Delta t} \|u''(t)\|^2 \, dt$. -/
theorem mul_sum_norm_backwardDiffQuot_sub_deriv_sq_le_third {Δt : ℝ} (hΔt : 0 < Δt) (N : ℕ)
    {u : ℝ → E} (hu : ContDiff ℝ 2 u) :
    Δt * ∑ n ∈ Finset.Icc 1 N, ‖backwardDiffQuot Δt u (n * Δt) - deriv u (n * Δt)‖ ^ 2 ≤
      (1 / 3 : ℝ) * Δt ^ 2 * ∫ t in (0 : ℝ)..(N * Δt), ‖deriv (deriv u) t‖ ^ 2 :=
  mul_sum_norm_backwardDiffQuot_sub_deriv_sq_le_third_of_contDiffOn hΔt N hu.contDiffOn
    fun _ ↦ (hu.differentiable (by norm_num)).differentiableAt

/-- For a globally $C^2$ Banach-space curve $u : \mathbb{R} \to E$ and $\Delta t > 0$,
$\Delta t \sum_{n=1}^N \|\partial_t^+ u(n \Delta t) - u'(n \Delta t)\|^2 \le
(\Delta t)^2 \int_0^{N \Delta t} \|u''(t)\|^2 \, dt$. -/
theorem mul_sum_norm_backwardDiffQuot_sub_deriv_sq_le {Δt : ℝ} (hΔt : 0 < Δt) (N : ℕ)
    {u : ℝ → E} (hu : ContDiff ℝ 2 u) :
    Δt * ∑ n ∈ Finset.Icc 1 N, ‖backwardDiffQuot Δt u (n * Δt) - deriv u (n * Δt)‖ ^ 2 ≤
      Δt ^ 2 * ∫ t in (0 : ℝ)..(N * Δt), ‖deriv (deriv u) t‖ ^ 2 := by
  have h3 := mul_sum_norm_backwardDiffQuot_sub_deriv_sq_le_third hΔt N hu
  have hint0 : 0 ≤ ∫ t in (0 : ℝ)..(N * Δt), ‖deriv (deriv u) t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ sq_nonneg _
  nlinarith [sq_nonneg Δt]

end BanachBackwardDiffTaylor

section ScalarBackwardDiffBounds

/-- Scalar $\mathbb{R}$ specialization of `backwardDiffQuot`: for $w : \mathbb{R} \to \mathbb{R}$,
$\partial_t^+ w(t) = (w(t) - w(t - \Delta t)) / \Delta t$. -/
lemma backwardDiffQuot_real_eq_div (Δt : ℝ) (w : ℝ → ℝ) (t : ℝ) :
    backwardDiffQuot Δt w t = (w t - w (t - Δt)) / Δt := by
  rw [backwardDiffQuot_apply, smul_eq_mul, inv_mul_eq_div]

/-- Scalar $\mathbb{R}$ time-grid backward-difference $L^2$ bound under `ContDiffOn`: if
$w : \mathbb{R} \to \mathbb{R}$ is $C^1$ on $[0, N \Delta t]$ and $\Delta t > 0$, then
$\Delta t \sum_{n=1}^N (\partial_t^+ w(n \Delta t))^2 \le
\int_0^{N \Delta t} (w'(t))^2 \, dt$. -/
theorem mul_sum_backwardDiffQuot_sq_le_integral_deriv_sq_of_contDiffOn {Δt : ℝ} (hΔt : 0 < Δt)
    (N : ℕ) {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Set.Icc 0 (N * Δt))) :
    Δt * ∑ n ∈ Finset.Icc 1 N, backwardDiffQuot Δt w (n * Δt) ^ 2 ≤
      ∫ t in (0 : ℝ)..(N * Δt), deriv w t ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    mul_sum_norm_backwardDiffQuot_sq_le_integral_norm_deriv_sq_of_contDiffOn hΔt N hw

/-- Scalar $\mathbb{R}$ time-grid backward-difference $L^2$ bound for `ContDiff` $w$ of order $1$
and $\Delta t > 0$:
$\Delta t \sum_{n=1}^N (\partial_t^+ w(n \Delta t))^2 \le
\int_0^{N \Delta t} (w'(t))^2 \, dt$. -/
theorem mul_sum_backwardDiffQuot_sq_le_integral_deriv_sq {Δt : ℝ} (hΔt : 0 < Δt) (N : ℕ)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) :
    Δt * ∑ n ∈ Finset.Icc 1 N, backwardDiffQuot Δt w (n * Δt) ^ 2 ≤
      ∫ t in (0 : ℝ)..(N * Δt), deriv w t ^ 2 :=
  mul_sum_backwardDiffQuot_sq_le_integral_deriv_sq_of_contDiffOn hΔt N hw.contDiffOn

/-- Scalar $\mathbb{R}$ scaled $(\Delta t)^3$ backward-difference $L^2$ bound for `ContDiff` $w$ of
order $1$ and $\Delta t > 0$:
$(\Delta t)^3 \sum_{n=1}^N (\partial_t^+ w(n \Delta t))^2 \le
(\Delta t)^2 \int_0^{N \Delta t} (w'(t))^2 \, dt$. -/
theorem pow_three_mul_sum_backwardDiffQuot_sq_le {Δt : ℝ} (hΔt : 0 < Δt) (N : ℕ)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) :
    Δt ^ 3 * ∑ n ∈ Finset.Icc 1 N, backwardDiffQuot Δt w (n * Δt) ^ 2 ≤
      Δt ^ 2 * ∫ t in (0 : ℝ)..(N * Δt), deriv w t ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    pow_three_mul_sum_norm_backwardDiffQuot_sq_le hΔt N hw

/-- Scalar $\mathbb{R}$ time-grid backward-Euler truncation remainder bound (with sharp constant
$\frac{1}{3}$) for `ContDiff` $u$ of order $2$ and $\Delta t > 0$:
$\Delta t \sum_{n=1}^N (\partial_t^+ u(n \Delta t) - u'(n \Delta t))^2 \le
\frac{1}{3} (\Delta t)^2 \int_0^{N \Delta t} (u''(t))^2 \, dt$. -/
theorem mul_sum_backwardDiffQuot_sub_deriv_sq_le_third {Δt : ℝ} (hΔt : 0 < Δt) (N : ℕ)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    Δt * ∑ n ∈ Finset.Icc 1 N, (backwardDiffQuot Δt u (n * Δt) - deriv u (n * Δt)) ^ 2 ≤
      (1 / 3 : ℝ) * Δt ^ 2 * ∫ t in (0 : ℝ)..(N * Δt), deriv (deriv u) t ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    mul_sum_norm_backwardDiffQuot_sub_deriv_sq_le_third hΔt N hu

/-- Scalar $\mathbb{R}$ unweighted $(\Delta t)^2$ backward-Euler truncation remainder bound for
`ContDiff` $u$ of order $2$ and $\Delta t > 0$:
$\Delta t \sum_{n=1}^N (\partial_t^+ u(n \Delta t) - u'(n \Delta t))^2 \le
(\Delta t)^2 \int_0^{N \Delta t} (u''(t))^2 \, dt$. -/
theorem mul_sum_backwardDiffQuot_sub_deriv_sq_le {Δt : ℝ} (hΔt : 0 < Δt) (N : ℕ)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    Δt * ∑ n ∈ Finset.Icc 1 N, (backwardDiffQuot Δt u (n * Δt) - deriv u (n * Δt)) ^ 2 ≤
      Δt ^ 2 * ∫ t in (0 : ℝ)..(N * Δt), deriv (deriv u) t ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    mul_sum_norm_backwardDiffQuot_sub_deriv_sq_le hΔt N hu

end ScalarBackwardDiffBounds

end
