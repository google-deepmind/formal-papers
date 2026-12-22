module

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.NumberTheory.SmoothNumbers.Dickman
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Buchstab Function, De Bruijn Convolution Identity, and Limit Theorem

This module develops the real analytic theory of the integrated Buchstab function
$\sigma : \mathbb{R} \to \mathbb{R}$, the Buchstab function $\omega : \mathbb{R} \to \mathbb{R}$,
the de Bruijn convolution identity linking $\rho$ and $\sigma$, the Laplace transform and total
integral of the Dickman--de Bruijn function $\rho$, Buchstab's limit theorem
$\lim_{u \to \infty} \omega(u) = e^{-\gamma}$, and convergence of the Mertens discrepancy
$(u + 1) e^{-\gamma} - \sigma(u) \to 0$, following:
* recursive stage functions $\sigma_k : \mathbb{R} \to \mathbb{R}$ (`buchstabSigmaStage`) and the
  integrated Buchstab function $\sigma : \mathbb{R} \to \mathbb{R}$ (`buchstabSigma`), equal to
  $1$ on $(-\infty, 1]$ and satisfying $\sigma(u) = 1 + \int_1^u \frac{\sigma(t - 1)}{t}\,dt$ on
  $[1, \infty)$, $u \sigma'(u) = \sigma(u - 1)$ for $u > 1$, $1 \le \sigma(u) \le \max(1, u)$, and
  strict monotonicity on $[1, \infty)$;
* the Buchstab function $\omega(u) = \sigma(u - 1) / u$ (`buchstabOmega`), equal to $1 / u$ on
  $[1, 2]$, continuous on $(0, \infty)$, satisfying $u \omega'(u) = \omega(u - 1) - \omega(u)$ for
  $u > 2$, $u \omega(u) = 1 + \int_1^{u - 1} \omega(t)\,dt$ for $u \ge 2$, and $0 < \omega(u) \le 1$
  for $u \ge 1$;
* de Bruijn's convolution identity $\int_0^u \rho(t) \sigma(u - t)\,dt = u$ for all $u \ge 0$;
* Lebesgue integrability of $\rho$ on $(0, \infty)$, the Laplace transform
  $\int_0^\infty \rho(u) e^{-s u}\,du = e^{-E_1(s)} / s$ for all $s > 0$, and the total integral
  $\int_0^\infty \rho(u)\,du = e^\gamma$;
* oscillation contraction of $\omega$ on unit intervals $[n, n + 1]$, exponential convergence
  $|\omega(u) - e^{-\gamma}| \le C (2 / 3)^{\lfloor u \rfloor_+}$, Buchstab's limit theorem
  $\lim_{u \to \infty} \omega(u) = e^{-\gamma}$, and convergence of the Mertens discrepancy
  $(u + 1) e^{-\gamma} - \sigma(u) \to 0$.

## Main declarations

- `SmoothNumbers.buchstabSigmaStage`, `SmoothNumbers.buchstabSigma`: recursive stage functions and
  the integrated Buchstab function $\sigma : \mathbb{R} \to \mathbb{R}$
- `SmoothNumbers.continuous_buchstabSigma`, `SmoothNumbers.buchstabSigma_eq_one_add_integral`,
  `SmoothNumbers.buchstabSigma_eq_one_add_log`, `SmoothNumbers.hasDerivAt_buchstabSigma`,
  `SmoothNumbers.mul_deriv_buchstabSigma`, `SmoothNumbers.one_le_buchstabSigma`,
  `SmoothNumbers.buchstabSigma_le_max_one`, `SmoothNumbers.strictMonoOn_buchstabSigma`:
  regularity, delay differential equation, bounds, and monotonicity of $\sigma$
- `SmoothNumbers.buchstabOmega`, `SmoothNumbers.buchstabOmega_of_mem_Icc`,
  `SmoothNumbers.continuousOn_buchstabOmega`, `SmoothNumbers.hasDerivAt_buchstabOmega`,
  `SmoothNumbers.mul_deriv_buchstabOmega`, `SmoothNumbers.mul_buchstabOmega_eq_one_add_integral`,
  `SmoothNumbers.buchstabOmega_pos`, `SmoothNumbers.buchstabOmega_le_one`:
  the Buchstab function $\omega$ and its differential-integral properties
- `SmoothNumbers.integral_dickmanRho_mul_buchstabSigma`: de Bruijn's convolution identity
  $\int_0^u \rho(t) \sigma(u - t)\,dt = u$
- `SmoothNumbers.integrableOn_dickmanRho_Ioi`, `SmoothNumbers.integral_dickmanRho_mul_exp_neg`,
  `SmoothNumbers.integral_dickmanRho_Ioi`: integrability, Laplace transform, and total integral
  $e^\gamma$ of the Dickman--de Bruijn function $\rho$
- `SmoothNumbers.exists_buchstabOmega_sub_exp_neg_eulerMascheroni_le`,
  `SmoothNumbers.tendsto_buchstabOmega`, `SmoothNumbers.tendsto_mertensDiscrepancy`:
  exponential convergence rate, Buchstab's limit theorem, and Mertens discrepancy convergence

## References

* David Broadhurst, Stephan Ohlmeyer, *Dickman multiple polylogarithms and the Lindemann-Furry
  letters*, arXiv:2305.00563 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SmoothNumbers

/-! ### Integrated Buchstab Function `buchstabSigma` -/

section BuchstabSigma

open MeasureTheory Set intervalIntegral
open scoped Topology

/-- Recursive stage functions $\sigma_k : \mathbb{R} \to \mathbb{R}$ ($k \in \mathbb{N}$) used to
construct the integrated Buchstab function on $(-\infty, k + 1]$. -/
noncomputable def buchstabSigmaStage : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, u =>
      if u ≤ (k + 1 : ℝ) then buchstabSigmaStage k u
      else buchstabSigmaStage k (k + 1) +
        ∫ t in (k + 1 : ℝ)..u, buchstabSigmaStage k (t - 1) / t

/-- Unfolding characterization of `buchstabSigmaStage` by cases on $k \in \mathbb{N}$. -/
theorem buchstabSigmaStage_def (k : ℕ) (u : ℝ) :
    buchstabSigmaStage k u =
      match k with
      | 0 => 1
      | k + 1 =>
          if u ≤ (k + 1 : ℝ) then buchstabSigmaStage k u
          else buchstabSigmaStage k (k + 1) +
            ∫ t in (k + 1 : ℝ)..u, buchstabSigmaStage k (t - 1) / t := by
  cases k <;> rfl

/-- Zero-stage evaluation $\sigma_0(u) = 1$ for every $u \in \mathbb{R}$. -/
@[simp, grind =]
theorem buchstabSigmaStage_zero (u : ℝ) : buchstabSigmaStage 0 u = 1 := rfl

/-- Successor-stage recurrence of `buchstabSigmaStage`. -/
theorem buchstabSigmaStage_succ (k : ℕ) (u : ℝ) :
    buchstabSigmaStage (k + 1) u =
      if u ≤ (k + 1 : ℝ) then buchstabSigmaStage k u
      else buchstabSigmaStage k (k + 1) +
        ∫ t in (k + 1 : ℝ)..u, buchstabSigmaStage k (t - 1) / t := rfl

private lemma buchstabSigmaStage_succ_of_le (k : ℕ) {u : ℝ} (hu : u ≤ (k + 1 : ℝ)) :
    buchstabSigmaStage (k + 1) u = buchstabSigmaStage k u := by
  simp [buchstabSigmaStage_succ, hu]

/-- Stage stabilization: for $k \le m$ and $u \le k + 1$, $\sigma_m(u) = \sigma_k(u)$. -/
theorem buchstabSigmaStage_of_le {k m : ℕ} (hkm : k ≤ m) {u : ℝ} (hu : u ≤ (k + 1 : ℝ)) :
    buchstabSigmaStage m u = buchstabSigmaStage k u := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    have hu' : u ≤ (m + 1 : ℝ) := hu.trans (by exact_mod_cast Nat.add_le_add_right hkm 1)
    rw [buchstabSigmaStage_succ_of_le m hu', ih]

/-- The integrated Buchstab function $\sigma : \mathbb{R} \to \mathbb{R}$, equal to $1$ on
$(-\infty, 1]$ and satisfying $u \sigma'(u) = \sigma(u - 1)$ for $u > 1$. -/
noncomputable def buchstabSigma (u : ℝ) : ℝ :=
  if u ≤ 1 then 1 else buchstabSigmaStage ⌊u⌋₊ u

/-- Unfolding definition of `buchstabSigma`. -/
theorem buchstabSigma_def (u : ℝ) :
    buchstabSigma u = if u ≤ 1 then 1 else buchstabSigmaStage ⌊u⌋₊ u := rfl

/-- Initial condition: for every $u \le 1$, $\sigma(u) = 1$. -/
theorem buchstabSigma_of_le_one {u : ℝ} (hu : u ≤ 1) : buchstabSigma u = 1 := by
  simp [buchstabSigma_def, hu]

/-- At $u = 1$, $\sigma(1) = 1$. -/
@[simp, grind =]
theorem buchstabSigma_one : buchstabSigma 1 = 1 := buchstabSigma_of_le_one le_rfl

/-- At $u = 0$, $\sigma(0) = 1$. -/
@[simp]
theorem buchstabSigma_zero : buchstabSigma 0 = 1 := buchstabSigma_of_le_one zero_le_one

/-- For every $k \in \mathbb{N}$ and $u \le k + 1$, $\sigma(u) = \sigma_k(u)$. -/
theorem buchstabSigma_eq_buchstabSigmaStage (k : ℕ) {u : ℝ} (hu : u ≤ (k + 1 : ℝ)) :
    buchstabSigma u = buchstabSigmaStage k u := by
  by_cases hu1 : u ≤ 1
  · rw [buchstabSigma_of_le_one hu1,
      buchstabSigmaStage_of_le (Nat.zero_le k) (by simpa using hu1), buchstabSigmaStage_zero]
  · simp only [buchstabSigma_def, hu1, ↓reduceIte]
    rcases le_total ⌊u⌋₊ k with hle | hge
    · exact (buchstabSigmaStage_of_le hle (Nat.lt_floor_add_one u).le).symm
    · exact buchstabSigmaStage_of_le hge hu

private lemma hasDerivAt_primitive_of_continuousOn_Ioi {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (fun x ↦ ∫ t in a..x, f t) (f u) u := by
  have hsub : uIcc a u ⊆ Ioi 0 := fun _ ht ↦ lt_of_lt_of_le (lt_min ha hu) ht.1
  exact integral_hasDerivAt_right (hf.mono hsub).intervalIntegrable
    (hf.stronglyMeasurableAtFilter isOpen_Ioi u hu) (hf.continuousAt (Ioi_mem_nhds hu))

/-- Every stage function $\sigma_k$ is continuous on $\mathbb{R}$. -/
theorem continuous_buchstabSigmaStage (k : ℕ) : Continuous (buchstabSigmaStage k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    have hf_cont : ContinuousOn (fun t : ℝ ↦ buchstabSigmaStage k (t - 1) / t) (Ioi 0) :=
      (ih.comp (continuous_id.sub continuous_const)).continuousOn.div continuousOn_id
        fun _ ht ↦ ne_of_gt ht
    have hk_pos : 0 < (k + 1 : ℝ) := by positivity
    let g : ℝ → ℝ := fun u ↦
      buchstabSigmaStage k (k + 1) +
        ∫ t in (k + 1 : ℝ)..max u (k + 1 : ℝ), buchstabSigmaStage k (t - 1) / t
    have h_prim : ContinuousOn
        (fun x : ℝ ↦ ∫ t in (k + 1 : ℝ)..x, buchstabSigmaStage k (t - 1) / t) (Ioi 0) :=
      fun _ hx ↦ (hasDerivAt_primitive_of_continuousOn_Ioi hf_cont hk_pos hx).continuousAt
        |>.continuousWithinAt
    have hg_cont : Continuous g :=
      continuous_const.add (h_prim.comp_continuous (continuous_id.max continuous_const)
        fun u ↦ lt_of_lt_of_le hk_pos (le_max_right u (k + 1 : ℝ)))
    have h_eq : buchstabSigmaStage (k + 1) = fun u ↦
        if u ≤ (k + 1 : ℝ) then buchstabSigmaStage k u else g u := by
      ext u; rw [buchstabSigmaStage_succ]
      split_ifs with h
      · rfl
      · simp [g, max_eq_left (le_of_not_ge h)]
    rw [h_eq]
    exact Continuous.if_le ih hg_cont continuous_id continuous_const fun u hu ↦ by simp [g, hu]

/-- The integrated Buchstab function $\sigma$ is continuous on $\mathbb{R}$. -/
theorem continuous_buchstabSigma : Continuous buchstabSigma := by
  rw [continuous_iff_continuousAt]
  intro x
  let k : ℕ := ⌊|x|⌋₊ + 1
  have hx_lt : x < (k + 1 : ℝ) := by
    dsimp [k]; push_cast; linarith [le_abs_self x, Nat.lt_floor_add_one |x|]
  have h_eq : buchstabSigma =ᶠ[𝓝 x] buchstabSigmaStage k := by
    filter_upwards [Iio_mem_nhds hx_lt] with u hu
    exact buchstabSigma_eq_buchstabSigmaStage k (le_of_lt hu)
  exact (continuous_buchstabSigmaStage k).continuousAt.congr h_eq.symm

/-- The shifted integrand $t \mapsto \sigma(t - 1) / t$ is continuous on $(0, \infty)$. -/
theorem continuousOn_buchstabSigma_sub_one_div :
    ContinuousOn (fun t : ℝ ↦ buchstabSigma (t - 1) / t) (Ioi 0) :=
  (continuous_buchstabSigma.comp (continuous_id.sub continuous_const)).continuousOn.div
    continuousOn_id fun _ ht ↦ ne_of_gt ht

/-- For any $a, b > 0$, $t \mapsto \sigma(t - 1) / t$ is interval-integrable between $a$ and $b$. -/
theorem intervalIntegrable_buchstabSigma_sub_one_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t : ℝ ↦ buchstabSigma (t - 1) / t) volume a b := by
  have hsub : uIcc a b ⊆ Ioi 0 := fun _ ht ↦ lt_of_lt_of_le (lt_min ha hb) ht.1
  exact (continuousOn_buchstabSigma_sub_one_div.mono hsub).intervalIntegrable

/-- Stage integral representation: for $1 \le u \le k + 1$,
$\sigma_k(u) = 1 + \int_1^u \frac{\sigma(t - 1)}{t}\,dt$. -/
theorem buchstabSigmaStage_eq_one_add_integral (k : ℕ) {u : ℝ} (hu1 : 1 ≤ u)
    (hu2 : u ≤ (k + 1 : ℝ)) :
    buchstabSigmaStage k u = 1 + ∫ t in (1 : ℝ)..u, buchstabSigma (t - 1) / t := by
  induction k generalizing u with
  | zero =>
    have hu_eq : u = 1 := le_antisymm (by simpa using hu2) hu1
    simp [hu_eq]
  | succ k ih =>
    by_cases hle : u ≤ (k + 1 : ℝ)
    · rw [buchstabSigmaStage_succ_of_le k hle, ih hu1 hle]
    · have hge : (k + 1 : ℝ) ≤ u := le_of_not_ge hle
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
      simp only [buchstabSigmaStage_succ, hle, ↓reduceIte, ih hk1 le_rfl]
      have h_congr : (∫ t in (k + 1 : ℝ)..u, buchstabSigmaStage k (t - 1) / t) =
          ∫ t in (k + 1 : ℝ)..u, buchstabSigma (t - 1) / t := by
        refine integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hge] at ht
        rw [buchstabSigma_eq_buchstabSigmaStage k (by push_cast at hu2; linarith [ht.2])]
      rw [h_congr, add_assoc, integral_add_adjacent_intervals
        (intervalIntegrable_buchstabSigma_sub_one_div zero_lt_one (zero_lt_one.trans_le hk1))
        (intervalIntegrable_buchstabSigma_sub_one_div (zero_lt_one.trans_le hk1)
          (zero_lt_one.trans_le hu1))]

/-- Global integral representation on $[1, \infty)$: for all $u \ge 1$,
$\sigma(u) = 1 + \int_1^u \frac{\sigma(t - 1)}{t}\,dt$. -/
theorem buchstabSigma_eq_one_add_integral {u : ℝ} (hu : 1 ≤ u) :
    buchstabSigma u = 1 + ∫ t in (1 : ℝ)..u, buchstabSigma (t - 1) / t := by
  have hu_le : u ≤ (⌊u⌋₊ + 1 : ℝ) := (Nat.lt_floor_add_one u).le
  rw [buchstabSigma_eq_buchstabSigmaStage ⌊u⌋₊ hu_le,
    buchstabSigmaStage_eq_one_add_integral ⌊u⌋₊ hu hu_le]

/-- Closed form of the integrated Buchstab function on $[1, 2]$: for $1 \le u \le 2$,
$\sigma(u) = 1 + \log u$. -/
theorem buchstabSigma_eq_one_add_log {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    buchstabSigma u = 1 + Real.log u := by
  rw [buchstabSigma_eq_one_add_integral hu1]
  have h_congr : (∫ t in (1 : ℝ)..u, buchstabSigma (t - 1) / t) = ∫ t in (1 : ℝ)..u, t⁻¹ := by
    refine integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hu1] at ht
    rw [buchstabSigma_of_le_one (by linarith [ht.2]), one_div]
  have h0 : (0 : ℝ) ∉ uIcc 1 u := by rw [uIcc_of_le hu1]; intro h; linarith [h.1]
  rw [h_congr, integral_inv h0, div_one]

/-- At $u = 2$, $\sigma(2) = 1 + \log 2$. -/
@[simp]
theorem buchstabSigma_two : buchstabSigma 2 = 1 + Real.log 2 :=
  buchstabSigma_eq_one_add_log (by norm_num) le_rfl

private lemma hasDerivAt_one_add_integral_buchstabSigma {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x ↦ 1 + ∫ t in (1 : ℝ)..x, buchstabSigma (t - 1) / t)
      (buchstabSigma (u - 1) / u) u :=
  (hasDerivAt_primitive_of_continuousOn_Ioi continuousOn_buchstabSigma_sub_one_div
    zero_lt_one hu).const_add 1

/-- Delay differential equation for the integrated Buchstab function: for every $u > 1$, $\sigma$
has derivative $\sigma(u - 1) / u$ at $u$. -/
theorem hasDerivAt_buchstabSigma {u : ℝ} (hu : 1 < u) :
    HasDerivAt buchstabSigma (buchstabSigma (u - 1) / u) u := by
  have h_eq : buchstabSigma =ᶠ[𝓝 u]
      fun x ↦ 1 + ∫ t in (1 : ℝ)..x, buchstabSigma (t - 1) / t := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    exact buchstabSigma_eq_one_add_integral (le_of_lt hx)
  exact (hasDerivAt_one_add_integral_buchstabSigma (zero_lt_one.trans hu)).congr_of_eventuallyEq
    h_eq

/-- For every $u > 1$, $\sigma'(u) = \sigma(u - 1) / u$. -/
theorem deriv_buchstabSigma {u : ℝ} (hu : 1 < u) :
    deriv buchstabSigma u = buchstabSigma (u - 1) / u :=
  (hasDerivAt_buchstabSigma hu).deriv

/-- For every $u > 1$, the integrated Buchstab function $\sigma$ is differentiable at $u$. -/
theorem differentiableAt_buchstabSigma {u : ℝ} (hu : 1 < u) :
    DifferentiableAt ℝ buchstabSigma u :=
  (hasDerivAt_buchstabSigma hu).differentiableAt

/-- Delay differential equation in multiplicative form: for all $u > 1$,
$u \sigma'(u) = \sigma(u - 1)$. -/
theorem mul_deriv_buchstabSigma {u : ℝ} (hu : 1 < u) :
    u * deriv buchstabSigma u = buchstabSigma (u - 1) := by
  rw [deriv_buchstabSigma hu, mul_div_cancel₀ _ (zero_lt_one.trans hu).ne']

/-- Integral recurrence for the integrated Buchstab function: for all $u \ge 1$,
$u \sigma(u) = \int_0^u \sigma(t)\,dt + \int_0^{u - 1} \sigma(t)\,dt$. -/
theorem mul_buchstabSigma_eq_integral {u : ℝ} (hu : 1 ≤ u) :
    u * buchstabSigma u =
      (∫ t in (0 : ℝ)..u, buchstabSigma t) + ∫ t in (0 : ℝ)..(u - 1), buchstabSigma t := by
  have h_ftc : (∫ t in (1 : ℝ)..u, (buchstabSigma t + buchstabSigma (t - 1))) =
      u * (1 + ∫ t in (1 : ℝ)..u, buchstabSigma (t - 1) / t) -
        1 * (1 + ∫ t in (1 : ℝ)..(1 : ℝ), buchstabSigma (t - 1) / t) := by
    refine integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ x * (1 + ∫ t in (1 : ℝ)..x, buchstabSigma (t - 1) / t))
      (f' := fun t ↦ buchstabSigma t + buchstabSigma (t - 1)) (fun x hx ↦ ?_) ?_
    · rw [uIcc_of_le hu] at hx
      have hx0 : 0 < x := zero_lt_one.trans_le hx.1
      have h1 := (hasDerivAt_id' x).mul (hasDerivAt_one_add_integral_buchstabSigma hx0)
      convert h1 using 1
      rw [buchstabSigma_eq_one_add_integral hx.1]
      field_simp [hx0.ne']
    · exact (continuous_buchstabSigma.add
        (continuous_buchstabSigma.comp (continuous_id.sub continuous_const))).intervalIntegrable
        1 u
  rw [← buchstabSigma_eq_one_add_integral hu, integral_same, add_zero, mul_one] at h_ftc
  have hint_sig : ∀ a b : ℝ, IntervalIntegrable buchstabSigma volume a b :=
    fun a b ↦ continuous_buchstabSigma.intervalIntegrable a b
  have hint_shift : IntervalIntegrable (fun t ↦ buchstabSigma (t - 1)) volume 1 u :=
    (continuous_buchstabSigma.comp (continuous_id.sub continuous_const)).intervalIntegrable 1 u
  rw [intervalIntegral.integral_add (hint_sig 1 u) hint_shift,
    integral_comp_sub_right buchstabSigma 1, sub_self] at h_ftc
  have h_01 : ∫ t in (0 : ℝ)..1, buchstabSigma t = 1 := by
    have h_c : (∫ t in (0 : ℝ)..1, buchstabSigma t) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      refine integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      exact buchstabSigma_of_le_one ht.2
    simp [h_c]
  have h_adj := integral_add_adjacent_intervals (hint_sig 0 1) (hint_sig 1 u)
  linarith

private lemma one_le_buchstabSigmaStage (k : ℕ) (u : ℝ) : 1 ≤ buchstabSigmaStage k u := by
  induction k generalizing u with
  | zero => exact le_rfl
  | succ k ih =>
    rw [buchstabSigmaStage_succ]
    split_ifs with hle
    · exact ih u
    · have hge : (k + 1 : ℝ) ≤ u := le_of_not_ge hle
      have hk_pos : 0 < (k + 1 : ℝ) := by positivity
      have h_nonneg : 0 ≤ ∫ t in (k + 1 : ℝ)..u, buchstabSigmaStage k (t - 1) / t :=
        integral_nonneg hge fun t ht ↦
          div_nonneg (zero_le_one.trans (ih (t - 1))) (hk_pos.trans_le ht.1).le
      linarith [ih (k + 1)]

/-- Lower bound on the integrated Buchstab function: $\sigma(u) \ge 1$ for all $u \in \mathbb{R}$.
-/
theorem one_le_buchstabSigma (u : ℝ) : 1 ≤ buchstabSigma u := by
  have hu_le : u ≤ (⌊|u|⌋₊ + 1 : ℝ) := by linarith [le_abs_self u, Nat.lt_floor_add_one |u|]
  rw [buchstabSigma_eq_buchstabSigmaStage ⌊|u|⌋₊ hu_le]
  exact one_le_buchstabSigmaStage ⌊|u|⌋₊ u

/-- Strict positivity of the integrated Buchstab function: $\sigma(u) > 0$ on $\mathbb{R}$. -/
theorem buchstabSigma_pos (u : ℝ) : 0 < buchstabSigma u :=
  zero_lt_one.trans_le (one_le_buchstabSigma u)

private lemma buchstabSigmaStage_le_max_one (k : ℕ) (u : ℝ) :
    buchstabSigmaStage k u ≤ max 1 u := by
  induction k generalizing u with
  | zero => exact le_max_left 1 u
  | succ k ih =>
    rw [buchstabSigmaStage_succ]
    split_ifs with hle
    · exact ih u
    · have hge : (k + 1 : ℝ) ≤ u := le_of_not_ge hle
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hk_pos : 0 < (k + 1 : ℝ) := zero_lt_one.trans_le hk1
      have hcont : ContinuousOn (fun t : ℝ ↦ buchstabSigmaStage k (t - 1) / t)
          (uIcc (k + 1 : ℝ) u) := by
        rw [uIcc_of_le hge]
        exact ((continuous_buchstabSigmaStage k).comp
          (continuous_id.sub continuous_const)).continuousOn.div continuousOn_id
          fun _ ht ↦ (hk_pos.trans_le ht.1).ne'
      have hint_le : (∫ t in (k + 1 : ℝ)..u, buchstabSigmaStage k (t - 1) / t) ≤
          ∫ _t in (k + 1 : ℝ)..u, (1 : ℝ) := by
        refine integral_mono_on hge hcont.intervalIntegrable intervalIntegrable_const fun t ht ↦ ?_
        rw [div_le_one (hk_pos.trans_le ht.1)]
        exact (ih (t - 1)).trans (max_le (hk1.trans ht.1) (by linarith))
      have hbase : buchstabSigmaStage k (k + 1) ≤ (k + 1 : ℝ) := by
        simpa [max_eq_right hk1] using ih (k + 1)
      have hconst : (∫ _t in (k + 1 : ℝ)..u, (1 : ℝ)) = u - (k + 1 : ℝ) := by simp
      exact (by linarith : buchstabSigmaStage k (k + 1) +
        ∫ t in (k + 1 : ℝ)..u, buchstabSigmaStage k (t - 1) / t ≤ u).trans (le_max_right 1 u)

/-- Global linear upper bound on the integrated Buchstab function: $\sigma(u) \le \max(1, u)$ for
every $u \in \mathbb{R}$. -/
theorem buchstabSigma_le_max_one (u : ℝ) : buchstabSigma u ≤ max 1 u := by
  have hu_le : u ≤ (⌊|u|⌋₊ + 1 : ℝ) := by linarith [le_abs_self u, Nat.lt_floor_add_one |u|]
  rw [buchstabSigma_eq_buchstabSigmaStage ⌊|u|⌋₊ hu_le]
  exact buchstabSigmaStage_le_max_one ⌊|u|⌋₊ u

/-- The integrated Buchstab function $\sigma$ is strictly increasing on $[1, \infty)$. -/
theorem strictMonoOn_buchstabSigma : StrictMonoOn buchstabSigma (Ici 1) := by
  intro a ha b hb hab
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  rw [buchstabSigma_eq_one_add_integral ha, buchstabSigma_eq_one_add_integral hb]
  have hadj := integral_add_adjacent_intervals
    (intervalIntegrable_buchstabSigma_sub_one_div zero_lt_one ha0)
    (intervalIntegrable_buchstabSigma_sub_one_div ha0 hb0)
  have hcont : ContinuousOn (fun t : ℝ ↦ buchstabSigma (t - 1) / t) (Icc a b) :=
    continuousOn_buchstabSigma_sub_one_div.mono fun _ ht ↦ lt_of_lt_of_le ha0 ht.1
  have hpos : 0 < ∫ t in a..b, buchstabSigma (t - 1) / t :=
    intervalIntegral.integral_pos hab hcont
      (fun _ ht ↦ div_nonneg (buchstabSigma_pos _).le (ha0.trans ht.1).le)
      ⟨a, ⟨le_rfl, hab.le⟩, div_pos (buchstabSigma_pos (a - 1)) ha0⟩
  linarith

/-- The integrated Buchstab function $\sigma$ is monotone (nondecreasing) on $\mathbb{R}$. -/
theorem monotone_buchstabSigma : Monotone buchstabSigma := by
  intro a b hab
  by_cases ha1 : a ≤ 1
  · rw [buchstabSigma_of_le_one ha1]; exact one_le_buchstabSigma b
  · push Not at ha1
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (strictMonoOn_buchstabSigma ha1.le (ha1.trans hlt).le hlt).le

end BuchstabSigma

/-! ### The Buchstab Function `buchstabOmega` -/

section BuchstabOmega

open MeasureTheory Set intervalIntegral

/-- The Buchstab function $\omega : \mathbb{R} \to \mathbb{R}$, defined by
$\omega(u) = \sigma(u - 1) / u$. -/
noncomputable def buchstabOmega (u : ℝ) : ℝ :=
  buchstabSigma (u - 1) / u

/-- Unfolding definition of `buchstabOmega`. -/
theorem buchstabOmega_def (u : ℝ) : buchstabOmega u = buchstabSigma (u - 1) / u := rfl

/-- For every $u \ne 0$, $u \omega(u) = \sigma(u - 1)$. -/
theorem mul_buchstabOmega_eq_buchstabSigma_sub_one {u : ℝ} (hu : u ≠ 0) :
    u * buchstabOmega u = buchstabSigma (u - 1) := by
  rw [buchstabOmega_def, mul_div_cancel₀ _ hu]

/-- For every $u \ne -1$, $\sigma(u) = (u + 1) \omega(u + 1)$. -/
theorem buchstabSigma_eq_add_one_mul_buchstabOmega {u : ℝ} (hu : u ≠ -1) :
    buchstabSigma u = (u + 1) * buchstabOmega (u + 1) := by
  have hu1 : u + 1 ≠ 0 := by intro h; apply hu; linarith
  rw [mul_buchstabOmega_eq_buchstabSigma_sub_one hu1, add_sub_cancel_right]

/-- For every $u \in [1, 2]$, $u \omega(u) = 1$. -/
theorem mul_buchstabOmega_of_mem_Icc {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    u * buchstabOmega u = 1 := by
  rw [mul_buchstabOmega_eq_buchstabSigma_sub_one (zero_lt_one.trans_le hu1).ne',
    buchstabSigma_of_le_one (by linarith)]

/-- Closed form of the Buchstab function on $[1, 2]$: for $1 \le u \le 2$, $\omega(u) = 1 / u$. -/
theorem buchstabOmega_of_mem_Icc {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    buchstabOmega u = 1 / u :=
  eq_div_of_mul_eq (zero_lt_one.trans_le hu1).ne'
    (by rw [mul_comm]; exact mul_buchstabOmega_of_mem_Icc hu1 hu2)

/-- For every $u > 1$, $\omega(u) = \sigma'(u)$. -/
theorem buchstabOmega_eq_deriv_buchstabSigma {u : ℝ} (hu : 1 < u) :
    buchstabOmega u = deriv buchstabSigma u := by
  rw [deriv_buchstabSigma hu, buchstabOmega_def]

/-- The Buchstab function $\omega$ is continuous on $(0, \infty)$. -/
theorem continuousOn_buchstabOmega : ContinuousOn buchstabOmega (Ioi 0) :=
  continuousOn_buchstabSigma_sub_one_div

/-- Delay differential equation for the Buchstab function: for every $u > 2$, $\omega$ has
derivative $(\omega(u - 1) - \omega(u)) / u$ at $u$. -/
theorem hasDerivAt_buchstabOmega {u : ℝ} (hu : 2 < u) :
    HasDerivAt buchstabOmega ((buchstabOmega (u - 1) - buchstabOmega u) / u) u := by
  have hu0 : u ≠ 0 := by linarith
  have hu1 : 1 < u - 1 := by linarith
  have hsig : HasDerivAt (fun x ↦ buchstabSigma (x - 1)) (buchstabOmega (u - 1)) u := by
    have h := (hasDerivAt_buchstabSigma hu1).comp u ((hasDerivAt_id' u).sub_const 1)
    exact h.congr_deriv (by rw [buchstabOmega_def, mul_one])
  refine (hsig.div (hasDerivAt_id' u) hu0).congr_deriv ?_
  simp only [buchstabOmega_def]
  field_simp [hu0]

/-- For every $u > 2$, $\omega'(u) = (\omega(u - 1) - \omega(u)) / u$. -/
theorem deriv_buchstabOmega {u : ℝ} (hu : 2 < u) :
    deriv buchstabOmega u = (buchstabOmega (u - 1) - buchstabOmega u) / u :=
  (hasDerivAt_buchstabOmega hu).deriv

/-- Delay differential equation in multiplicative form: for every $u > 2$,
$u \omega'(u) = \omega(u - 1) - \omega(u)$. -/
theorem mul_deriv_buchstabOmega {u : ℝ} (hu : 2 < u) :
    u * deriv buchstabOmega u = buchstabOmega (u - 1) - buchstabOmega u := by
  rw [deriv_buchstabOmega hu, mul_div_cancel₀ _ (by linarith : u ≠ 0)]

/-- Integral representation of the Buchstab function: for every $u \ge 2$,
$u \omega(u) = 1 + \int_1^{u - 1} \omega(t)\,dt$. -/
theorem mul_buchstabOmega_eq_one_add_integral {u : ℝ} (hu : 2 ≤ u) :
    u * buchstabOmega u = 1 + ∫ t in (1 : ℝ)..(u - 1), buchstabOmega t := by
  rw [mul_buchstabOmega_eq_buchstabSigma_sub_one (by linarith : u ≠ 0),
    buchstabSigma_eq_one_add_integral (by linarith)]
  rfl

/-- Strict positivity of the Buchstab function on $(0, \infty)$. -/
theorem buchstabOmega_pos {u : ℝ} (hu : 0 < u) : 0 < buchstabOmega u :=
  div_pos (buchstabSigma_pos _) hu

/-- Upper bound $\omega(u) \le 1$ for every $u \ge 1$. -/
theorem buchstabOmega_le_one {u : ℝ} (hu : 1 ≤ u) : buchstabOmega u ≤ 1 := by
  rw [buchstabOmega_def, div_le_one (zero_lt_one.trans_le hu)]
  exact (buchstabSigma_le_max_one (u - 1)).trans (max_le hu (by linarith))

end BuchstabOmega

/-! ### De Bruijn Convolution Identity -/

section DeBruijnConvolution

open MeasureTheory Set intervalIntegral
open scoped Topology

private lemma integral_triangle_swap {F : ℝ → ℝ → ℝ} (hF : Continuous F.uncurry)
    {u : ℝ} (hu : 0 ≤ u) :
    (∫ t in (0 : ℝ)..u, ∫ r in (0 : ℝ)..t, F t r) =
      ∫ r in (0 : ℝ)..u, ∫ t in r..u, F t r := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 u)
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hT_meas : MeasurableSet T := (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hF_int : Integrable F.uncurry (μ.prod μ) := by
    have hcomp : IsCompact (Icc (0 : ℝ) u ×ˢ Icc (0 : ℝ) u) := isCompact_Icc.prod isCompact_Icc
    rw [Integrable, Measure.prod_restrict]
    exact (hF.continuousOn.integrableOn_compact hcomp).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun t r ↦ T.indicator F.uncurry (t, r)) (hF_int.indicator hT_meas)
  have hL : (∫ t in (0 : ℝ)..u, ∫ r in (0 : ℝ)..t, F t r) =
      ∫ t, (∫ r, T.indicator F.uncurry (t, r) ∂μ) ∂μ := by
    rw [intervalIntegral.integral_of_le hu]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [intervalIntegral.integral_of_le ht.1.le]
    have hind : (fun r ↦ T.indicator F.uncurry (t, r)) = (Iio t).indicator (F t) := by
      ext r; by_cases hrt : r < t <;> simp [T, hrt]
    have hset : Iio t ∩ Ioc 0 u = Ioo 0 t := by
      ext r; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans ht.2⟩⟩
    rw [hind, MeasureTheory.integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, hset, setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hR : (∫ r in (0 : ℝ)..u, ∫ t in r..u, F t r) =
      ∫ r, (∫ t, T.indicator F.uncurry (t, r) ∂μ) ∂μ := by
    rw [intervalIntegral.integral_of_le hu]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [intervalIntegral.integral_of_le hr.2]
    have hind : (fun t ↦ T.indicator F.uncurry (t, r)) = (Ioi r).indicator (fun t ↦ F t r) := by
      ext t; by_cases hrt : r < t <;> simp [T, hrt]
    have hset : Ioi r ∩ Ioc 0 u = Ioc r u := by
      ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hr.1.trans h1, h2⟩⟩
    rw [hind, MeasureTheory.integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, hset]
  rw [hL, hswap, ← hR]

private lemma integral_primitive_mul_right {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {u : ℝ} (hu : 0 ≤ u) :
    (∫ t in (0 : ℝ)..u, (∫ r in (0 : ℝ)..t, f r) * g (u - t)) =
      ∫ v in (0 : ℝ)..u, ∫ r in (0 : ℝ)..v, f r * g (v - r) := by
  have h1 : (∫ t in (0 : ℝ)..u, (∫ r in (0 : ℝ)..t, f r) * g (u - t)) =
      ∫ t in (0 : ℝ)..u, ∫ r in (0 : ℝ)..t, f r * g (u - t) :=
    integral_congr fun _ _ ↦ (intervalIntegral.integral_mul_const _ _).symm
  have hcont1 : Continuous (fun p : ℝ × ℝ ↦ f p.2 * g (u - p.1)) :=
    (hf.comp continuous_snd).mul (hg.comp (continuous_const.sub continuous_fst))
  have hcont2 : Continuous (fun p : ℝ × ℝ ↦ f p.2 * g (p.1 - p.2)) :=
    (hf.comp continuous_snd).mul (hg.comp (continuous_fst.sub continuous_snd))
  rw [h1, integral_triangle_swap (F := fun t r ↦ f r * g (u - t)) hcont1 hu]
  have h2 : (∫ r in (0 : ℝ)..u, ∫ t in r..u, f r * g (u - t)) =
      ∫ r in (0 : ℝ)..u, ∫ v in r..u, f r * g (v - r) := by
    refine integral_congr fun r _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_comp_sub_left g u, intervalIntegral.integral_comp_sub_right g r,
      sub_self, sub_self]
  rw [h2, ← integral_triangle_swap (F := fun v r ↦ f r * g (v - r)) hcont2 hu]

private lemma integral_mul_conv_split {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (c : ℝ) (hf_le1 : ∀ t ≤ 1, f t = 1)
    (hf_rec : ∀ t, 1 ≤ t → t * f t = (∫ r in (0 : ℝ)..t, f r) + c * ∫ r in (0 : ℝ)..(t - 1), f r)
    {x : ℝ} (hx : 1 < x) :
    (∫ t in (0 : ℝ)..x, (t * f t) * g (x - t)) =
      (∫ v in (0 : ℝ)..x, ∫ r in (0 : ℝ)..v, f r * g (v - r)) +
        c * ∫ v in (0 : ℝ)..(x - 1), ∫ r in (0 : ℝ)..v, f r * g (v - r) := by
  have hprim : Continuous (fun t : ℝ ↦ ∫ r in (0 : ℝ)..t, f r) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable a b) 0
  have hgx : Continuous (fun t : ℝ ↦ g (x - t)) := hg.comp (continuous_const.sub continuous_id)
  have hsplit : (∫ t in (0 : ℝ)..x, (t * f t) * g (x - t)) =
      (∫ t in (0 : ℝ)..1, (t * f t) * g (x - t)) + ∫ t in (1 : ℝ)..x, (t * f t) * g (x - t) :=
    (integral_add_adjacent_intervals
      (((continuous_id.mul hf).mul hgx).intervalIntegrable 0 1)
      (((continuous_id.mul hf).mul hgx).intervalIntegrable 1 x)).symm
  have h01 : (∫ t in (0 : ℝ)..1, (t * f t) * g (x - t)) =
      ∫ t in (0 : ℝ)..1, (∫ r in (0 : ℝ)..t, f r) * g (x - t) := by
    refine integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have h0t : ∫ r in (0 : ℝ)..t, f r = t := by
      have hc : (∫ r in (0 : ℝ)..t, f r) = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
        refine integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le ht.1] at hr
        exact hf_le1 r (hr.2.trans ht.2)
      simp [hc]
    rw [hf_le1 t ht.2, mul_one, h0t]
  have h1x : (∫ t in (1 : ℝ)..x, (t * f t) * g (x - t)) =
      (∫ t in (1 : ℝ)..x, (∫ r in (0 : ℝ)..t, f r) * g (x - t)) +
        c * ∫ t in (1 : ℝ)..x, (∫ r in (0 : ℝ)..(t - 1), f r) * g (x - t) := by
    have hc : (∫ t in (1 : ℝ)..x, (t * f t) * g (x - t)) =
        ∫ t in (1 : ℝ)..x,
          ((∫ r in (0 : ℝ)..t, f r) * g (x - t) +
            c * ((∫ r in (0 : ℝ)..(t - 1), f r) * g (x - t))) := by
      refine integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hx.le] at ht
      rw [hf_rec t ht.1]
      ring
    rw [hc, intervalIntegral.integral_add, intervalIntegral.integral_const_mul]
    · exact (hprim.mul hgx).intervalIntegrable 1 x
    · exact (continuous_const.mul
        ((hprim.comp (continuous_id.sub continuous_const)).mul hgx)).intervalIntegrable 1 x
  have hcomb : (∫ t in (0 : ℝ)..1, (∫ r in (0 : ℝ)..t, f r) * g (x - t)) +
      (∫ t in (1 : ℝ)..x, (∫ r in (0 : ℝ)..t, f r) * g (x - t)) =
      ∫ t in (0 : ℝ)..x, (∫ r in (0 : ℝ)..t, f r) * g (x - t) :=
    integral_add_adjacent_intervals ((hprim.mul hgx).intervalIntegrable 0 1)
      ((hprim.mul hgx).intervalIntegrable 1 x)
  have hshift : (∫ t in (1 : ℝ)..x, (∫ r in (0 : ℝ)..(t - 1), f r) * g (x - t)) =
      ∫ t in (0 : ℝ)..(x - 1), (∫ r in (0 : ℝ)..t, f r) * g ((x - 1) - t) := by
    have h := intervalIntegral.integral_comp_sub_right
      (fun t ↦ (∫ r in (0 : ℝ)..t, f r) * g ((x - 1) - t)) 1 (a := 1) (b := x)
    rw [sub_self] at h
    rw [← h]
    exact integral_congr fun t _ ↦ by congr 2; ring
  rw [hsplit, h01, h1x, ← add_assoc, hcomb, hshift,
    integral_primitive_mul_right hf hg (zero_le_one.trans hx.le),
    integral_primitive_mul_right hf hg (by linarith)]

/-- **De Bruijn convolution identity**: for every $u \ge 0$,
$\int_0^u \rho(t) \sigma(u - t)\,dt = u$. -/
theorem integral_dickmanRho_mul_buchstabSigma {u : ℝ} (hu : 0 ≤ u) :
    ∫ t in (0 : ℝ)..u, dickmanRho t * buchstabSigma (u - t) = u := by
  let H : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, dickmanRho t * buchstabSigma (x - t)
  have hH_le_one : ∀ x, 0 ≤ x → x ≤ 1 → H x = x := by
    intro x hx0 hx1
    have hc : H x = ∫ _ in (0 : ℝ)..x, (1 : ℝ) := by
      refine integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hx0] at ht
      rw [dickmanRho_of_le_one (ht.2.trans hx1), buchstabSigma_of_le_one (by linarith [ht.1]),
        mul_one]
    simp [hc]
  have hH_symm : ∀ x, ∫ t in (0 : ℝ)..x, buchstabSigma t * dickmanRho (x - t) = H x := by
    intro x
    have h := intervalIntegral.integral_comp_sub_left
      (fun t ↦ dickmanRho t * buchstabSigma (x - t)) x (a := 0) (b := x)
    simp only [sub_self, sub_zero, sub_sub_cancel] at h
    dsimp [H]
    rw [← h]
    exact integral_congr fun _ _ ↦ mul_comm _ _
  have hH_cont : Continuous H :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      ((continuous_dickmanRho.comp continuous_snd).mul
        (continuous_buchstabSigma.comp (continuous_fst.sub continuous_snd)))
      continuous_id
  have hH_rec : ∀ x, 0 ≤ x → x * H x = 2 * ∫ v in (0 : ℝ)..x, H v := by
    intro x hx0
    by_cases hx1 : x ≤ 1
    · have hc : (∫ v in (0 : ℝ)..x, H v) = ∫ v in (0 : ℝ)..x, v := by
        refine integral_congr fun v hv ↦ ?_
        rw [uIcc_of_le hx0] at hv
        exact hH_le_one v hv.1 (hv.2.trans hx1)
      rw [hH_le_one x hx0 hx1, hc, integral_id]
      ring
    · push Not at hx1
      have hrho_rec : ∀ t, 1 ≤ t → t * dickmanRho t =
          (∫ r in (0 : ℝ)..t, dickmanRho r) + (-1) * ∫ r in (0 : ℝ)..(t - 1), dickmanRho r := by
        intro t ht
        have hadj := integral_add_adjacent_intervals
          (continuous_dickmanRho.intervalIntegrable (μ := volume) 0 (t - 1))
          (continuous_dickmanRho.intervalIntegrable (μ := volume) (t - 1) t)
        linarith [mul_dickmanRho_eq_integral ht]
      have hsig_rec : ∀ t, 1 ≤ t → t * buchstabSigma t =
          (∫ r in (0 : ℝ)..t, buchstabSigma r) + 1 * ∫ r in (0 : ℝ)..(t - 1), buchstabSigma r := by
        intro t ht; linarith [mul_buchstabSigma_eq_integral ht]
      have hpart1 := integral_mul_conv_split continuous_dickmanRho continuous_buchstabSigma (-1)
        (fun _ ht ↦ dickmanRho_of_le_one ht) hrho_rec hx1
      have hpart2_raw := integral_mul_conv_split continuous_buchstabSigma continuous_dickmanRho 1
        (fun _ ht ↦ buchstabSigma_of_le_one ht) hsig_rec hx1
      simp_rw [hH_symm] at hpart2_raw
      have hrefl : (∫ t in (0 : ℝ)..x, dickmanRho t * ((x - t) * buchstabSigma (x - t))) =
          ∫ s in (0 : ℝ)..x, (s * buchstabSigma s) * dickmanRho (x - s) := by
        have h := intervalIntegral.integral_comp_sub_left
          (fun s ↦ (s * buchstabSigma s) * dickmanRho (x - s)) x (a := 0) (b := x)
        simp only [sub_self, sub_zero, sub_sub_cancel] at h
        rw [← h]
        exact integral_congr fun _ _ ↦ by ring
      have hsum : x * H x =
          (∫ t in (0 : ℝ)..x, (t * dickmanRho t) * buchstabSigma (x - t)) +
            ∫ t in (0 : ℝ)..x, dickmanRho t * ((x - t) * buchstabSigma (x - t)) := by
        rw [← intervalIntegral.integral_add]
        · rw [← intervalIntegral.integral_const_mul]
          exact integral_congr fun _ _ ↦ by ring
        · exact ((continuous_id.mul continuous_dickmanRho).mul
            (continuous_buchstabSigma.comp (continuous_const.sub continuous_id))
            ).intervalIntegrable 0 x
        · exact (continuous_dickmanRho.mul ((continuous_const.sub continuous_id).mul
            (continuous_buchstabSigma.comp (continuous_const.sub continuous_id)))
            ).intervalIntegrable 0 x
      dsimp [H] at hpart1 hpart2_raw hsum ⊢
      linarith
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · exact hH_le_one 0 le_rfl zero_le_one
  · let G : ℝ → ℝ := fun x ↦ ∫ v in (0 : ℝ)..x, H v
    have hG_deriv : ∀ x : ℝ, HasDerivAt G (H x) x := fun x ↦
      integral_hasDerivAt_right (hH_cont.intervalIntegrable 0 x)
        (hH_cont.stronglyMeasurable.stronglyMeasurableAtFilter) hH_cont.continuousAt
    have hQ_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t ↦ G t / t ^ 2) 0 x := by
      intro x (hx : 0 < x)
      refine ((hG_deriv x).div ((hasDerivAt_id' x).pow 2) (pow_ne_zero 2 hx.ne')).congr_deriv ?_
      have hrec := hH_rec x hx.le
      dsimp [G] at hrec ⊢
      field_simp [hx.ne']
      linarith
    have hQ_const : G u / u ^ 2 = G 1 / 1 ^ 2 :=
      isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
        (fun x hx ↦ (hQ_deriv x hx).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ (hQ_deriv x hx).deriv) hu_pos zero_lt_one
    have hG1 : G 1 = 1 / 2 := by
      have hc : G 1 = ∫ v in (0 : ℝ)..1, v := by
        refine integral_congr fun v hv ↦ ?_
        rw [uIcc_of_le zero_le_one] at hv
        exact hH_le_one v hv.1 hv.2
      rw [hc, integral_id]; norm_num
    have hGu : G u = u ^ 2 / 2 := by
      rw [hG1, one_pow, div_one, div_eq_iff (pow_ne_zero 2 hu_pos.ne')] at hQ_const
      linarith
    have hrec_u := hH_rec u hu_pos.le
    dsimp [G] at hGu
    exact mul_left_cancel₀ hu_pos.ne' (by linarith : u * H u = u * u)

end DeBruijnConvolution

/-! ### Laplace Transform and Total Integral of `dickmanRho` -/

section DickmanLaplace

open Filter MeasureTheory Set
open scoped Topology

/-- The Dickman--de Bruijn function $\rho$ is Lebesgue integrable on $(0, \infty)$. -/
theorem integrableOn_dickmanRho_Ioi : IntegrableOn dickmanRho (Ioi (0 : ℝ)) := by
  have he3_pos : (0 : ℝ) < Real.exp 3 := Real.exp_pos 3
  have h2 : IntegrableOn dickmanRho (Ioi (Real.exp 3)) := by
    have hexp : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi (Real.exp 3)) := by
      simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) (Real.exp 3)
    refine hexp.mono' continuous_dickmanRho.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : Real.exp 3 < u)
    have h1u : 1 ≤ u := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 3)]
    have hlog : 3 ≤ Real.log u := by rw [← Real.log_exp 3]; exact Real.log_le_log he3_pos hu.le
    rw [Real.norm_of_nonneg (dickmanRho_nonneg u)]
    exact (dickmanRho_le_exp_neg_mul_log_add_two_mul h1u).trans (Real.exp_le_exp.mpr (by nlinarith))
  rw [← Ioc_union_Ioi_eq_Ioi he3_pos.le]
  exact continuous_dickmanRho.integrableOn_Ioc.union h2

private lemma mul_dickmanRho_le_exp_neg {u : ℝ} (hu : Real.exp 4 < u) :
    u * dickmanRho u ≤ Real.exp (-u) := by
  have h1u : 1 ≤ u := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4)]
  have hlog : 4 ≤ Real.log u := by
    rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hu.le
  calc
    u * dickmanRho u ≤ Real.exp u * Real.exp (-u * Real.log u + 2 * u) :=
      mul_le_mul (by linarith [Real.add_one_le_exp u])
        (dickmanRho_le_exp_neg_mul_log_add_two_mul h1u) (dickmanRho_nonneg u) (Real.exp_pos u).le
    _ = Real.exp (u + (-u * Real.log u + 2 * u)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by nlinarith)

private lemma integrableOn_mul_dickmanRho_Ioi :
    IntegrableOn (fun u : ℝ ↦ u * dickmanRho u) (Ioi (0 : ℝ)) := by
  have he4_pos : (0 : ℝ) < Real.exp 4 := Real.exp_pos 4
  have h2 : IntegrableOn (fun u : ℝ ↦ u * dickmanRho u) (Ioi (Real.exp 4)) := by
    have hexp : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi (Real.exp 4)) := by
      simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) (Real.exp 4)
    refine hexp.mono' (continuous_id.mul continuous_dickmanRho).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : Real.exp 4 < u)
    rw [Real.norm_of_nonneg (mul_nonneg (he4_pos.trans hu).le (dickmanRho_nonneg u))]
    exact mul_dickmanRho_le_exp_neg hu
  rw [← Ioc_union_Ioi_eq_Ioi he4_pos.le]
  exact (continuous_id.mul continuous_dickmanRho).integrableOn_Ioc.union h2

private lemma integrableOn_dickmanRho_mul_exp_neg {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦ dickmanRho u * Real.exp (-s * u)) (Ioi (0 : ℝ)) := by
  refine integrableOn_dickmanRho_Ioi.mono'
    ((continuous_dickmanRho.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [Real.norm_of_nonneg (mul_nonneg (dickmanRho_nonneg u) (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right (dickmanRho_nonneg u) (Real.exp_le_one_iff.mpr (by nlinarith))

private lemma integrableOn_mul_dickmanRho_mul_exp_neg {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦ u * dickmanRho u * Real.exp (-s * u)) (Ioi (0 : ℝ)) := by
  refine integrableOn_mul_dickmanRho_Ioi.mono'
    (((continuous_id.mul continuous_dickmanRho).mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hu.le (dickmanRho_nonneg u)) (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right (mul_nonneg hu.le (dickmanRho_nonneg u))
    (Real.exp_le_one_iff.mpr (by nlinarith))

private lemma integral_Ioi_one_dickmanRho_sub_one_mul_exp_neg {s : ℝ} :
    ∫ u in Ioi (1 : ℝ), dickmanRho (u - 1) * Real.exp (-s * u) =
      Real.exp (-s) * ∫ v in Ioi (0 : ℝ), dickmanRho v * Real.exp (-s * v) := by
  have hme : MeasurableEmbedding (fun v : ℝ ↦ v + 1) := measurableEmbedding_addRight 1
  have hmap := hme.setIntegral_map (μ := (volume : Measure ℝ))
    (fun u ↦ dickmanRho (u - 1) * Real.exp (-s * u)) (Ioi (1 : ℝ))
  have hpre : ((fun v : ℝ ↦ v + 1) ⁻¹' Ioi (1 : ℝ)) = Ioi (0 : ℝ) := by ext v; simp
  rw [map_add_right_eq_self, hpre] at hmap
  rw [hmap, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  rw [add_sub_cancel_right]
  have hexp : Real.exp (-s * (v + 1)) = Real.exp (-s) * Real.exp (-s * v) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

private lemma integrableOn_Ioi_one_dickmanRho_sub_one_mul_exp_neg {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦ dickmanRho (u - 1) * Real.exp (-s * u)) (Ioi (1 : ℝ)) := by
  have hme : MeasurableEmbedding (fun v : ℝ ↦ v + 1) := measurableEmbedding_addRight 1
  have h_iff := hme.integrableOn_map_iff (μ := (volume : Measure ℝ))
    (f := fun u ↦ dickmanRho (u - 1) * Real.exp (-s * u)) (s := Ioi (1 : ℝ))
  have hpre : ((fun v : ℝ ↦ v + 1) ⁻¹' Ioi (1 : ℝ)) = Ioi (0 : ℝ) := by ext v; simp
  rw [map_add_right_eq_self, hpre] at h_iff
  rw [h_iff]
  have heq : ((fun u ↦ dickmanRho (u - 1) * Real.exp (-s * u)) ∘ fun v ↦ v + 1) =
      fun v ↦ Real.exp (-s) * (dickmanRho v * Real.exp (-s * v)) := by
    ext v; simp only [Function.comp_apply, add_sub_cancel_right]
    have hexp : Real.exp (-s * (v + 1)) = Real.exp (-s) * Real.exp (-s * v) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [heq]
  exact (integrableOn_dickmanRho_mul_exp_neg hs).const_mul (Real.exp (-s))

private lemma hasDerivAt_dickmanLaplace {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y ↦ ∫ u in Ioi (0 : ℝ), dickmanRho u * Real.exp (-y * u))
      (-∫ u in Ioi (0 : ℝ), u * dickmanRho u * Real.exp (-x * u)) x := by
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Ioi (0 : ℝ))
    (F := fun y u ↦ dickmanRho u * Real.exp (-y * u))
    (F' := fun y u ↦ -(u * dickmanRho u * Real.exp (-y * u)))
    (bound := fun u ↦ u * dickmanRho u) (isOpen_Ioi.mem_nhds hx)
    (Eventually.of_forall fun y ↦
      (continuous_dickmanRho.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (integrableOn_dickmanRho_mul_exp_neg hx)
    (((continuous_id.mul continuous_dickmanRho).mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).neg.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) y (hy : 0 < y)
      rw [norm_neg, Real.norm_of_nonneg
        (mul_nonneg (mul_nonneg hu.le (dickmanRho_nonneg u)) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (mul_nonneg hu.le (dickmanRho_nonneg u))
        (Real.exp_le_one_iff.mpr (by nlinarith)))
    integrableOn_mul_dickmanRho_Ioi
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ y _
      have h1 : HasDerivAt (fun z ↦ -z * u) (-u) y := by
        simpa using (hasDerivAt_neg y).mul_const u
      exact (h1.exp.const_mul (dickmanRho u)).congr_deriv (by ring))
  simpa [integral_neg] using hdom.2

private lemma dickmanLaplace_ode {x : ℝ} (hx : 0 < x) :
    (∫ u in Ioi (0 : ℝ), dickmanRho u * Real.exp (-x * u)) -
        x * (∫ u in Ioi (0 : ℝ), u * dickmanRho u * Real.exp (-x * u)) =
      Real.exp (-x) * ∫ u in Ioi (0 : ℝ), dickmanRho u * Real.exp (-x * u) := by
  let g : ℝ → ℝ := fun u ↦ u * dickmanRho u * Real.exp (-x * u)
  let hfun : ℝ → ℝ :=
    fun u ↦ dickmanRho u * Real.exp (-x * u) - x * (u * dickmanRho u * Real.exp (-x * u))
  let g' : ℝ → ℝ := fun u ↦ hfun u - dickmanRho (u - 1) * Real.exp (-x * u)
  have hg_cont : ContinuousWithinAt g (Ici (1 : ℝ)) 1 :=
    ((continuous_id.mul continuous_dickmanRho).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousWithinAt
  have hg_deriv : ∀ u ∈ Ioi (1 : ℝ), HasDerivAt g (g' u) u := by
    intro u (hu : 1 < u)
    have hu0 : u ≠ 0 := (zero_lt_one.trans hu).ne'
    have h1 : HasDerivAt (fun t ↦ t * dickmanRho t) (dickmanRho u - dickmanRho (u - 1)) u := by
      refine ((hasDerivAt_id' u).mul (hasDerivAt_dickmanRho hu)).congr_deriv ?_
      field_simp [hu0]; ring
    have h2 : HasDerivAt (fun t ↦ Real.exp (-x * t)) (-x * Real.exp (-x * u)) u :=
      (((hasDerivAt_id' u).const_mul (-x)).exp).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by dsimp [g', hfun]; ring)
  have hfull_int : IntegrableOn hfun (Ioi (0 : ℝ)) :=
    (integrableOn_dickmanRho_mul_exp_neg hx).sub
      ((integrableOn_mul_dickmanRho_mul_exp_neg hx).const_mul x)
  have hg'_int : IntegrableOn g' (Ioi (1 : ℝ)) :=
    (hfull_int.mono_set (Ioi_subset_Ioi zero_le_one)).sub
      (integrableOn_Ioi_one_dickmanRho_sub_one_mul_exp_neg hx)
  have hg_tendsto : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ Real.tendsto_exp_neg_atTop_nhds_zero
    filter_upwards [eventually_gt_atTop (Real.exp 4)] with u (hu : Real.exp 4 < u)
    have hu_pos : 0 < u := (Real.exp_pos 4).trans hu
    rw [Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg hu_pos.le (dickmanRho_nonneg u)) (Real.exp_pos _).le)]
    exact (mul_le_of_le_one_right (mul_nonneg hu_pos.le (dickmanRho_nonneg u))
      (Real.exp_le_one_iff.mpr (by nlinarith))).trans (mul_dickmanRho_le_exp_neg hu)
  have hftc_Ioi : ∫ u in Ioi (1 : ℝ), g' u = -Real.exp (-x) := by
    simpa [g, dickmanRho_one] using
      integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_deriv hg'_int hg_tendsto
  have hIoi_split : ∫ u in Ioi (1 : ℝ), g' u =
      (∫ u in Ioi (1 : ℝ), hfun u) -
        Real.exp (-x) * ∫ u in Ioi (0 : ℝ), dickmanRho u * Real.exp (-x * u) := by
    dsimp only [g']
    rw [integral_sub (hfull_int.mono_set (Ioi_subset_Ioi zero_le_one))
        (integrableOn_Ioi_one_dickmanRho_sub_one_mul_exp_neg hx),
      integral_Ioi_one_dickmanRho_sub_one_mul_exp_neg]
  have hIoc : ∫ u in Ioc (0 : ℝ) 1, hfun u = Real.exp (-x) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hcongr : (∫ u in (0 : ℝ)..1, hfun u) =
        ∫ u in (0 : ℝ)..1, (1 - x * u) * Real.exp (-x * u) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le zero_le_one] at hu
      dsimp [hfun]; rw [dickmanRho_of_le_one hu.2]; ring
    rw [hcongr]
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ u * Real.exp (-x * u)) (f' := fun u ↦ (1 - x * u) * Real.exp (-x * u))
      (fun u _ ↦ ((hasDerivAt_id' u).mul (((hasDerivAt_id' u).const_mul (-x)).exp)).congr_deriv
        (by ring))
      (((continuous_const.sub (continuous_const.mul continuous_id)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1)
  have hunion : ∫ u in Ioi (0 : ℝ), hfun u =
      (∫ u in Ioc (0 : ℝ) 1, hfun u) + ∫ u in Ioi (1 : ℝ), hfun u := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hfull_int.mono_set Ioc_subset_Ioi_self) (hfull_int.mono_set (Ioi_subset_Ioi zero_le_one))]
  have hsplit_hfun : ∫ u in Ioi (0 : ℝ), hfun u =
      (∫ u in Ioi (0 : ℝ), dickmanRho u * Real.exp (-x * u)) -
        x * ∫ u in Ioi (0 : ℝ), u * dickmanRho u * Real.exp (-x * u) := by
    dsimp only [hfun]
    rw [integral_sub (integrableOn_dickmanRho_mul_exp_neg hx)
      ((integrableOn_mul_dickmanRho_mul_exp_neg hx).const_mul x), integral_const_mul]
  linarith

private lemma tendsto_mul_dickmanLaplace_atTop :
    Tendsto (fun t : ℝ ↦ t * ∫ u in Ioi (0 : ℝ), dickmanRho u * Real.exp (-t * u))
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun t : ℝ ↦ 1 - Real.exp (-t)) (h := fun _ : ℝ ↦ (1 : ℝ))
    (by simpa using tendsto_const_nhds.sub Real.tendsto_exp_neg_atTop_nhds_zero)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
    have hsplit : (∫ u in Ioi (0 : ℝ), dickmanRho u * Real.exp (-t * u)) =
        (∫ u in Ioc (0 : ℝ) 1, dickmanRho u * Real.exp (-t * u)) +
          ∫ u in Ioi (1 : ℝ), dickmanRho u * Real.exp (-t * u) := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          ((integrableOn_dickmanRho_mul_exp_neg ht).mono_set Ioc_subset_Ioi_self)
          ((integrableOn_dickmanRho_mul_exp_neg ht).mono_set (Ioi_subset_Ioi zero_le_one))]
    have hIoc : ∫ u in Ioc (0 : ℝ) 1, dickmanRho u * Real.exp (-t * u) =
        (1 - Real.exp (-t)) / t := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      have hc : (∫ u in (0 : ℝ)..1, dickmanRho u * Real.exp (-t * u)) =
          ∫ u in (0 : ℝ)..1, Real.exp (-t * u) := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le zero_le_one] at hu
        rw [dickmanRho_of_le_one hu.2, one_mul]
      rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u ↦ -Real.exp (-t * u) / t) (f' := fun u ↦ Real.exp (-t * u))
        (fun u _ ↦ ((((hasDerivAt_id' u).const_mul (-t)).exp.neg).div_const t).congr_deriv
          (by field_simp [ht.ne']))
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
      simp only [mul_one, mul_zero, Real.exp_zero]; ring
    have hIoi_nonneg : 0 ≤ ∫ u in Ioi (1 : ℝ), dickmanRho u * Real.exp (-t * u) :=
      setIntegral_nonneg measurableSet_Ioi fun u _ ↦
        mul_nonneg (dickmanRho_nonneg u) (Real.exp_pos _).le
    have hmul : t * ((1 - Real.exp (-t)) / t) = 1 - Real.exp (-t) := mul_div_cancel₀ _ ht.ne'
    nlinarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
    have hle : (∫ u in Ioi (0 : ℝ), dickmanRho u * Real.exp (-t * u)) ≤
        ∫ u in Ioi (0 : ℝ), Real.exp (-t * u) :=
      setIntegral_mono_on (integrableOn_dickmanRho_mul_exp_neg ht)
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0) measurableSet_Ioi fun u _ ↦
        mul_le_of_le_one_left (Real.exp_pos _).le (dickmanRho_le_one u)
    have hexp : ∫ u in Ioi (0 : ℝ), Real.exp (-t * u) = 1 / t := by
      rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ht) 0]; simp [div_eq_mul_inv]
    rw [hexp] at hle
    have := mul_le_mul_of_nonneg_left hle ht.le
    rwa [mul_one_div_cancel ht.ne'] at this

/-- **Laplace transform of the Dickman--de Bruijn function**: for every $s > 0$,
$\int_0^\infty \rho(u) e^{-s u}\,du = e^{-E_1(s)} / s$. -/
theorem integral_dickmanRho_mul_exp_neg {s : ℝ} (hs : 0 < s) :
    ∫ u in Ioi (0 : ℝ), dickmanRho u * Real.exp (-s * u) =
      Real.exp (-Real.expIntegralE1 s) / s := by
  let L : ℝ → ℝ := fun x ↦ ∫ u in Ioi (0 : ℝ), dickmanRho u * Real.exp (-x * u)
  let Φ : ℝ → ℝ := fun x ↦ x * L x * Real.exp (Real.expIntegralE1 x)
  have hΦ_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt Φ 0 x := by
    intro x (hx : 0 < x)
    have hxL : HasDerivAt (fun y ↦ y * L y) (Real.exp (-x) * L x) x :=
      ((hasDerivAt_id' x).mul (hasDerivAt_dickmanLaplace hx)).congr_deriv
        (by linarith [dickmanLaplace_ode hx])
    have hE : HasDerivAt (fun y ↦ Real.exp (Real.expIntegralE1 y))
        ((-Real.exp (-x) / x) * Real.exp (Real.expIntegralE1 x)) x := by
      simpa [mul_comm] using (Real.hasDerivAt_expIntegralE1 hx).exp
    refine (hxL.mul hE).congr_deriv ?_
    field_simp [hx.ne']; ring
  have hΦ_const : ∀ t : ℝ, 0 < t → Φ t = Φ s := fun t ht ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun x hx ↦ (hΦ_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hΦ_deriv x hx).deriv) ht hs
  have hE1_tendsto : Tendsto Real.expIntegralE1 atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ Real.tendsto_exp_neg_atTop_nhds_zero
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (Real.expIntegralE1_pos ht).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact (Real.expIntegralE1_le_exp_neg_div (zero_lt_one.trans_le ht)).trans
        (div_le_self (Real.exp_pos _).le ht)
  have hE1_exp : Tendsto (fun t : ℝ ↦ Real.exp (Real.expIntegralE1 t)) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp hE1_tendsto
    rw [Real.exp_zero] at h
    exact h
  have hΦ_tendsto : Tendsto Φ atTop (𝓝 1) := by
    have h := tendsto_mul_dickmanLaplace_atTop.mul hE1_exp
    rw [mul_one] at h
    exact h
  have hΦ_const_t : Tendsto Φ atTop (𝓝 (Φ s)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (hΦ_const t ht).symm)
  have hΦs_eq : s * L s * Real.exp (Real.expIntegralE1 s) = 1 :=
    tendsto_nhds_unique hΦ_const_t hΦ_tendsto
  change L s = Real.exp (-Real.expIntegralE1 s) / s
  rw [Real.exp_neg, eq_div_iff hs.ne', mul_comm]
  exact eq_inv_of_mul_eq_one_left hΦs_eq

/-- **Total integral of the Dickman--de Bruijn function**:
$\int_0^\infty \rho(u)\,du = e^\gamma$. -/
theorem integral_dickmanRho_Ioi :
    ∫ u in Ioi (0 : ℝ), dickmanRho u = Real.exp Real.eulerMascheroniConstant := by
  have hlim_lhs : Tendsto (fun s : ℝ ↦ ∫ u in Ioi (0 : ℝ), dickmanRho u * Real.exp (-s * u))
      (𝓝[>] 0) (𝓝 (∫ u in Ioi (0 : ℝ), dickmanRho u)) := by
    refine tendsto_integral_filter_of_dominated_convergence dickmanRho
      (Eventually.of_forall fun s ↦
        (continuous_dickmanRho.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).aestronglyMeasurable)
      ?_ integrableOn_dickmanRho_Ioi ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      rw [Real.norm_of_nonneg (mul_nonneg (dickmanRho_nonneg u) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (dickmanRho_nonneg u)
        (Real.exp_le_one_iff.mpr (by nlinarith))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have h : Continuous (fun s : ℝ ↦ dickmanRho u * Real.exp (-s * u)) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_neg.mul continuous_const))
      simpa using (h.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto (fun s : ℝ ↦ Real.exp (-Real.expIntegralE1 s) / s)
      (𝓝[>] 0) (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
    have hS : Tendsto (fun s : ℝ ↦ Real.expIntegralSeries (-s)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ Real.expIntegralSeries (-s)) :=
        Real.differentiable_expIntegralSeries.continuous.comp continuous_neg
      simpa [Real.expIntegralSeries_zero] using
        (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hexp : Tendsto
        (fun s : ℝ ↦ Real.exp (Real.eulerMascheroniConstant + Real.expIntegralSeries (-s)))
        (𝓝[>] 0) (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
      have hadd : Tendsto
          (fun s : ℝ ↦ Real.eulerMascheroniConstant + Real.expIntegralSeries (-s))
          (𝓝[>] 0) (𝓝 Real.eulerMascheroniConstant) := by
        simpa using tendsto_const_nhds.add hS
      exact (Real.continuous_exp.tendsto _).comp hadd
    refine hexp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    calc
      Real.exp (Real.eulerMascheroniConstant + Real.expIntegralSeries (-s))
        = Real.exp (-Real.expIntegralE1 s - Real.log s) := by
          congr 1; linarith [Real.expIntegralE1_eq_series hs]
      _ = Real.exp (-Real.expIntegralE1 s) / Real.exp (Real.log s) := Real.exp_sub _ _
      _ = Real.exp (-Real.expIntegralE1 s) / s := by rw [Real.exp_log hs]
  have hlim_lhs' : Tendsto (fun s : ℝ ↦ Real.exp (-Real.expIntegralE1 s) / s)
      (𝓝[>] 0) (𝓝 (∫ u in Ioi (0 : ℝ), dickmanRho u)) :=
    hlim_lhs.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact integral_dickmanRho_mul_exp_neg hs)
  exact tendsto_nhds_unique hlim_lhs' hlim_rhs

end DickmanLaplace

/-! ### Buchstab's Limit Theorem and Mertens Discrepancy Convergence -/

section BuchstabLimit

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

private noncomputable def omegaSup (n : ℕ) : ℝ :=
  sSup (buchstabOmega '' Icc (n : ℝ) ((n : ℝ) + 1))

private noncomputable def omegaInf (n : ℕ) : ℝ :=
  sInf (buchstabOmega '' Icc (n : ℝ) ((n : ℝ) + 1))

private lemma omegaSup_spec {n : ℕ} (hn : 1 ≤ n) :
    (∀ u ∈ Icc (n : ℝ) ((n : ℝ) + 1), buchstabOmega u ≤ omegaSup n) ∧
      ∃ u ∈ Icc (n : ℝ) ((n : ℝ) + 1), buchstabOmega u = omegaSup n := by
  have hne : (Icc (n : ℝ) ((n : ℝ) + 1)).Nonempty := ⟨n, le_rfl, by linarith⟩
  have hcont : ContinuousOn buchstabOmega (Icc (n : ℝ) ((n : ℝ) + 1)) :=
    continuousOn_buchstabOmega.mono fun _ hu ↦ lt_of_lt_of_le (Nat.cast_pos.mpr hn) hu.1
  rcases isCompact_Icc.exists_isMaxOn hne hcont with ⟨u₀, hu₀, hmax⟩
  have hEq : omegaSup n = buchstabOmega u₀ := le_antisymm
    (csSup_le (hne.image buchstabOmega) (by rintro _ ⟨u, hu, rfl⟩; exact hmax hu))
    (le_csSup ⟨buchstabOmega u₀, by rintro _ ⟨u, hu, rfl⟩; exact hmax hu⟩ ⟨u₀, hu₀, rfl⟩)
  exact ⟨fun u hu ↦ hEq ▸ hmax hu, u₀, hu₀, hEq.symm⟩

private lemma omegaInf_spec {n : ℕ} (hn : 1 ≤ n) :
    (∀ u ∈ Icc (n : ℝ) ((n : ℝ) + 1), omegaInf n ≤ buchstabOmega u) ∧
      ∃ u ∈ Icc (n : ℝ) ((n : ℝ) + 1), buchstabOmega u = omegaInf n := by
  have hne : (Icc (n : ℝ) ((n : ℝ) + 1)).Nonempty := ⟨n, le_rfl, by linarith⟩
  have hcont : ContinuousOn buchstabOmega (Icc (n : ℝ) ((n : ℝ) + 1)) :=
    continuousOn_buchstabOmega.mono fun _ hu ↦ lt_of_lt_of_le (Nat.cast_pos.mpr hn) hu.1
  rcases isCompact_Icc.exists_isMinOn hne hcont with ⟨u₀, hu₀, hmin⟩
  have hEq : omegaInf n = buchstabOmega u₀ := le_antisymm
    (csInf_le ⟨buchstabOmega u₀, by rintro _ ⟨u, hu, rfl⟩; exact hmin hu⟩ ⟨u₀, hu₀, rfl⟩)
    (le_csInf (hne.image buchstabOmega) (by rintro _ ⟨u, hu, rfl⟩; exact hmin hu))
  exact ⟨fun u hu ↦ hEq ▸ hmin hu, u₀, hu₀, hEq.symm⟩

private lemma omega_oscillation_step {n : ℕ} (hn : 1 ≤ n) :
    omegaInf n ≤ omegaInf (n + 1) ∧
    omegaInf (n + 1) ≤ omegaSup (n + 1) ∧
    omegaSup (n + 1) ≤ omegaSup n ∧
    omegaSup (n + 1) - omegaInf (n + 1) ≤ (2 / 3 : ℝ) * (omegaSup n - omegaInf n) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hsup := omegaSup_spec hn
  have hinf := omegaInf_spec hn
  have hsup' := omegaSup_spec (Nat.le_succ_of_le hn)
  have hinf' := omegaInf_spec (Nat.le_succ_of_le hn)
  set a : ℝ := buchstabOmega ((n : ℝ) + 1)
  have ha_le : a ≤ omegaSup n := hsup.1 _ ⟨by linarith, le_rfl⟩
  have hinf_le_a : omegaInf n ≤ a := hinf.1 _ ⟨by linarith, le_rfl⟩
  have hint_om : ∀ {a b : ℝ}, 0 < a → 0 < b → IntervalIntegrable buchstabOmega volume a b :=
    fun ha hb ↦ intervalIntegrable_buchstabSigma_sub_one_div ha hb
  have hrec : ∀ u ∈ Icc ((n : ℝ) + 1) ((n : ℝ) + 2),
      u * buchstabOmega u = ((n : ℝ) + 1) * a + ∫ t in (n : ℝ)..(u - 1), buchstabOmega t := by
    intro u hu
    have h1 := mul_buchstabOmega_eq_one_add_integral (by linarith [hu.1] : 2 ≤ u)
    have h2 := mul_buchstabOmega_eq_one_add_integral (by linarith : 2 ≤ (n : ℝ) + 1)
    rw [add_sub_cancel_right] at h2
    have hadj := integral_add_adjacent_intervals
      (hint_om (a := 1) (b := (n : ℝ)) zero_lt_one (zero_lt_one.trans_le hn1))
      (hint_om (a := (n : ℝ)) (b := u - 1) (zero_lt_one.trans_le hn1) (by linarith [hu.1]))
    dsimp [a]
    linarith
  have h_upper : ∀ u ∈ Icc ((n : ℝ) + 1) ((n : ℝ) + 2),
      buchstabOmega u ≤ omegaSup n - ((n : ℝ) + 1) / ((n : ℝ) + 2) * (omegaSup n - a) := by
    intro u hu
    have hu_pos : 0 < u := by linarith [hu.1]
    have hint_le : (∫ t in (n : ℝ)..(u - 1), buchstabOmega t) ≤
        (u - 1 - (n : ℝ)) * omegaSup n := by
      have h := integral_mono_on (by linarith [hu.1])
        (hint_om (a := (n : ℝ)) (b := u - 1) (zero_lt_one.trans_le hn1) (by linarith [hu.1]))
        intervalIntegrable_const fun t ht ↦ hsup.1 t ⟨ht.1, by linarith [ht.2, hu.2]⟩
      simpa using h
    have hmul : buchstabOmega u * u ≤ u * omegaSup n - ((n : ℝ) + 1) * (omegaSup n - a) := by
      linarith [hrec u hu]
    have hdiv : buchstabOmega u ≤ omegaSup n - ((n : ℝ) + 1) / u * (omegaSup n - a) :=
      ((le_div_iff₀ hu_pos).mpr hmul).trans_eq (by field_simp [hu_pos.ne'])
    have hfrac : ((n : ℝ) + 1) / ((n : ℝ) + 2) * (omegaSup n - a) ≤
        ((n : ℝ) + 1) / u * (omegaSup n - a) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by linarith) hu_pos hu.2) (by linarith)
    linarith
  have h_lower : ∀ u ∈ Icc ((n : ℝ) + 1) ((n : ℝ) + 2),
      omegaInf n + ((n : ℝ) + 1) / ((n : ℝ) + 2) * (a - omegaInf n) ≤ buchstabOmega u := by
    intro u hu
    have hu_pos : 0 < u := by linarith [hu.1]
    have hint_ge : (u - 1 - (n : ℝ)) * omegaInf n ≤
        ∫ t in (n : ℝ)..(u - 1), buchstabOmega t := by
      have h := integral_mono_on (by linarith [hu.1]) intervalIntegrable_const
        (hint_om (a := (n : ℝ)) (b := u - 1) (zero_lt_one.trans_le hn1) (by linarith [hu.1]))
        fun t ht ↦ hinf.1 t ⟨ht.1, by linarith [ht.2, hu.2]⟩
      simpa using h
    have hmul : u * omegaInf n + ((n : ℝ) + 1) * (a - omegaInf n) ≤ buchstabOmega u * u := by
      linarith [hrec u hu]
    have hdiv : omegaInf n + ((n : ℝ) + 1) / u * (a - omegaInf n) ≤ buchstabOmega u :=
      (by field_simp [hu_pos.ne'] : omegaInf n + ((n : ℝ) + 1) / u * (a - omegaInf n) =
        (u * omegaInf n + ((n : ℝ) + 1) * (a - omegaInf n)) / u).le.trans
        ((div_le_iff₀ hu_pos).mpr hmul)
    have hfrac : ((n : ℝ) + 1) / ((n : ℝ) + 2) * (a - omegaInf n) ≤
        ((n : ℝ) + 1) / u * (a - omegaInf n) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by linarith) hu_pos hu.2) (by linarith)
    linarith
  rcases hsup'.2 with ⟨u₁, hu₁, hu₁_eq⟩
  rcases hinf'.2 with ⟨u₂, hu₂, hu₂_eq⟩
  have hcast : Icc ((n + 1 : ℕ) : ℝ) (((n + 1 : ℕ) : ℝ) + 1) =
      Icc ((n : ℝ) + 1) ((n : ℝ) + 2) := by push_cast; ring_nf
  rw [hcast] at hu₁ hu₂
  have hU := hu₁_eq ▸ h_upper u₁ hu₁
  have hL := hu₂_eq ▸ h_lower u₂ hu₂
  have hfrac_nonneg : 0 ≤ ((n : ℝ) + 1) / ((n : ℝ) + 2) := by positivity
  have h1 : omegaInf n ≤ omegaInf (n + 1) := by nlinarith
  have h2 : omegaInf (n + 1) ≤ omegaSup (n + 1) := hu₂_eq ▸ hsup'.1 u₂ (hcast ▸ hu₂)
  have h3 : omegaSup (n + 1) ≤ omegaSup n := by nlinarith
  have hfactor : 1 - ((n : ℝ) + 1) / ((n : ℝ) + 2) = 1 / ((n : ℝ) + 2) := by
    field_simp [(by linarith : (n : ℝ) + 2 ≠ 0)]; ring
  have hinv_le : (1 : ℝ) / ((n : ℝ) + 2) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h4 : omegaSup (n + 1) - omegaInf (n + 1) ≤ (2 / 3 : ℝ) * (omegaSup n - omegaInf n) :=
    (by nlinarith : omegaSup (n + 1) - omegaInf (n + 1) ≤
      (1 / ((n : ℝ) + 2)) * (omegaSup n - omegaInf n)).trans
      (mul_le_mul_of_nonneg_right hinv_le (by linarith))
  exact ⟨h1, h2, h3, h4⟩

private lemma exists_limit_buchstabOmega_geometric :
    ∃ L : ℝ, ∃ C > 0, ∀ u : ℝ, 1 ≤ u → |buchstabOmega u - L| ≤ C * (2 / 3 : ℝ) ^ ⌊u⌋₊ := by
  have hmono_inf : Monotone (fun k : ℕ ↦ omegaInf (k + 1)) :=
    monotone_nat_of_le_succ fun k ↦ (omega_oscillation_step (Nat.succ_pos k)).1
  have hanti_sup : Antitone (fun k : ℕ ↦ omegaSup (k + 1)) :=
    antitone_nat_of_succ_le fun k ↦ (omega_oscillation_step (Nat.succ_pos k)).2.2.1
  have hinf_le_sup : ∀ k : ℕ, omegaInf (k + 1) ≤ omegaSup (k + 1) := fun k ↦ by
    rcases (omegaInf_spec (Nat.succ_pos k)).2 with ⟨u, hu, hu_eq⟩
    exact hu_eq ▸ (omegaSup_spec (Nat.succ_pos k)).1 u hu
  have hbdd : BddAbove (range fun k : ℕ ↦ omegaInf (k + 1)) :=
    ⟨omegaSup 1, by rintro _ ⟨k, rfl⟩; exact (hinf_le_sup k).trans (hanti_sup (Nat.zero_le k))⟩
  let L : ℝ := ⨆ k : ℕ, omegaInf (k + 1)
  have hinf_le_L : ∀ k : ℕ, omegaInf (k + 1) ≤ L := fun k ↦ le_ciSup hbdd k
  have hL_le_sup : ∀ k : ℕ, L ≤ omegaSup (k + 1) := fun k ↦ ciSup_le fun j ↦ by
    rcases le_total j k with hjk | hkj
    · exact (hmono_inf hjk).trans (hinf_le_sup k)
    · exact (hinf_le_sup j).trans (hanti_sup hkj)
  have hosc : ∀ k : ℕ,
      omegaSup (k + 1) - omegaInf (k + 1) ≤ (2 / 3 : ℝ) ^ k * (omegaSup 1 - omegaInf 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        omegaSup (k + 2) - omegaInf (k + 2)
          ≤ (2 / 3 : ℝ) * (omegaSup (k + 1) - omegaInf (k + 1)) :=
            (omega_oscillation_step (Nat.succ_pos k)).2.2.2
        _ ≤ (2 / 3 : ℝ) * ((2 / 3 : ℝ) ^ k * (omegaSup 1 - omegaInf 1)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (2 / 3 : ℝ) ^ (k + 1) * (omegaSup 1 - omegaInf 1) := by rw [pow_succ']; ring
  have hosc1 : omegaSup 1 - omegaInf 1 ≤ 1 := by
    have hsup1 : omegaSup 1 ≤ 1 := by
      rcases (omegaSup_spec le_rfl).2 with ⟨u, hu, hu_eq⟩
      exact hu_eq ▸ buchstabOmega_le_one (by simpa using hu.1)
    have hinf1 : 0 ≤ omegaInf 1 := by
      rcases (omegaInf_spec le_rfl).2 with ⟨u, hu, hu_eq⟩
      push_cast at hu
      exact hu_eq ▸ (buchstabOmega_pos (by linarith [hu.1])).le
    linarith
  refine ⟨L, 3 / 2, by norm_num, fun u hu ↦ ?_⟩
  have hn1 : 1 ≤ ⌊u⌋₊ := (Nat.one_le_floor_iff u).mpr hu
  set k : ℕ := ⌊u⌋₊ - 1
  have hk_eq : k + 1 = ⌊u⌋₊ := Nat.sub_add_cancel hn1
  have hu_mem : u ∈ Icc ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) + 1) := by
    rw [hk_eq]; exact ⟨Nat.floor_le (zero_le_one.trans hu), (Nat.lt_floor_add_one u).le⟩
  have hle_sup := (omegaSup_spec (Nat.succ_pos k)).1 u hu_mem
  have hinf_le := (omegaInf_spec (Nat.succ_pos k)).1 u hu_mem
  have habs : |buchstabOmega u - L| ≤ omegaSup (k + 1) - omegaInf (k + 1) :=
    abs_le.mpr ⟨by linarith [hinf_le_L k, hL_le_sup k], by linarith [hinf_le_L k, hL_le_sup k]⟩
  calc
    |buchstabOmega u - L| ≤ omegaSup (k + 1) - omegaInf (k + 1) := habs
    _ ≤ (2 / 3 : ℝ) ^ k * (omegaSup 1 - omegaInf 1) := hosc k
    _ ≤ (2 / 3 : ℝ) ^ k * 1 := mul_le_mul_of_nonneg_left hosc1 (by positivity)
    _ = (3 / 2 : ℝ) * (2 / 3 : ℝ) ^ ⌊u⌋₊ := by rw [← hk_eq, pow_succ']; ring

/-- **Exponential convergence of the Buchstab function to $e^{-\gamma}$**: there exists a constant
$C > 0$ such that $|\omega(u) - e^{-\gamma}| \le C (2 / 3)^{\lfloor u \rfloor_+}$ for every
$u \ge 1$. -/
theorem exists_buchstabOmega_sub_exp_neg_eulerMascheroni_le :
    ∃ C > 0, ∀ u : ℝ, 1 ≤ u →
      |buchstabOmega u - Real.exp (-Real.eulerMascheroniConstant)| ≤ C * (2 / 3 : ℝ) ^ ⌊u⌋₊ := by
  rcases exists_limit_buchstabOmega_geometric with ⟨L, C, hC, hbound⟩
  have hL_tendsto : Tendsto buchstabOmega atTop (𝓝 L) := by
    have hpow : Tendsto (fun u : ℝ ↦ C * (2 / 3 : ℝ) ^ ⌊u⌋₊) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (tendsto_const_nhds (x := C)).mul (h1.comp tendsto_nat_floor_atTop)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    simpa [Real.norm_eq_abs] using hbound u hu
  let F : ℝ → ℝ → ℝ :=
    fun u t ↦ (Ioc 0 u).indicator (fun t ↦ dickmanRho t * (buchstabSigma (u - t) / u)) t
  have hdom : Tendsto (fun u : ℝ ↦ ∫ t in Ioi (0 : ℝ), F u t)
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), dickmanRho t * L)) := by
    refine tendsto_integral_filter_of_dominated_convergence dickmanRho
      (Eventually.of_forall fun u ↦
        ((continuous_dickmanRho.mul ((continuous_buchstabSigma.comp
          (continuous_const.sub continuous_id)).div_const u)).aestronglyMeasurable).indicator
          measurableSet_Ioc)
      ?_ integrableOn_dickmanRho_Ioi ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u (hu : 1 ≤ u)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      by_cases ht : t ∈ Ioc (0 : ℝ) u
      · dsimp only [F]; rw [indicator_of_mem ht]
        have hu_pos : 0 < u := zero_lt_one.trans_le hu
        have hsig_le : buchstabSigma (u - t) / u ≤ 1 := by
          rw [div_le_one hu_pos]
          exact (buchstabSigma_le_max_one (u - t)).trans (max_le hu (by linarith [ht.1]))
        rw [Real.norm_of_nonneg
          (mul_nonneg (dickmanRho_nonneg t) (div_nonneg (buchstabSigma_pos _).le hu_pos.le))]
        exact mul_le_of_le_one_right (dickmanRho_nonneg t) hsig_le
      · dsimp only [F]; rw [indicator_of_notMem ht, norm_zero]; exact dickmanRho_nonneg t
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hshift : Tendsto (fun u : ℝ ↦ u - t + 1) atTop atTop :=
        (tendsto_id.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
      have hratio : Tendsto (fun u : ℝ ↦ (u - t + 1) / u) atTop (𝓝 1) := by
        have h : Tendsto (fun u : ℝ ↦ 1 + (1 - t) / u) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
        rw [add_zero] at h
        refine h.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u (hu : 0 < u)
        field_simp [hu.ne']; ring
      have hprod : Tendsto
          (fun u : ℝ ↦ dickmanRho t * ((u - t + 1) / u * buchstabOmega (u - t + 1)))
          atTop (𝓝 (dickmanRho t * L)) := by
        simpa using tendsto_const_nhds.mul (hratio.mul (hL_tendsto.comp hshift))
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (t + 1)] with u (hu : t + 1 < u)
      dsimp [F]
      rw [indicator_of_mem (⟨ht, by linarith⟩ : t ∈ Ioc (0 : ℝ) u),
        buchstabSigma_eq_add_one_mul_buchstabOmega (by linarith : u - t ≠ -1)]
      ring
  have hconst_one : Tendsto (fun u : ℝ ↦ ∫ t in Ioi (0 : ℝ), F u t) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u (hu : 0 < u)
    dsimp [F]
    rw [MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le hu.le]
    have hmul : (∫ t in (0 : ℝ)..u, dickmanRho t * (buchstabSigma (u - t) / u)) =
        (∫ t in (0 : ℝ)..u, dickmanRho t * buchstabSigma (u - t)) / u := by
      rw [← intervalIntegral.integral_div]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hmul, integral_dickmanRho_mul_buchstabSigma hu.le, div_self hu.ne']
  have hLeq : (∫ t in Ioi (0 : ℝ), dickmanRho t * L) = 1 := tendsto_nhds_unique hdom hconst_one
  rw [MeasureTheory.integral_mul_const, integral_dickmanRho_Ioi] at hLeq
  have hL_val : L = Real.exp (-Real.eulerMascheroniConstant) := by
    rw [Real.exp_neg]; exact eq_inv_of_mul_eq_one_right hLeq
  exact ⟨C, hC, hL_val ▸ hbound⟩

/-- **Buchstab's limit theorem**: $\lim_{u \to \infty} \omega(u) = e^{-\gamma}$. -/
theorem tendsto_buchstabOmega :
    Tendsto buchstabOmega atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  rcases exists_buchstabOmega_sub_exp_neg_eulerMascheroni_le with ⟨C, _, hbound⟩
  have hpow : Tendsto (fun u : ℝ ↦ C * (2 / 3 : ℝ) ^ ⌊u⌋₊) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (tendsto_const_nhds (x := C)).mul (h1.comp tendsto_nat_floor_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hpow
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  simpa [Real.norm_eq_abs] using hbound u hu

/-- **Convergence of the Mertens discrepancy**:
$\lim_{u \to \infty} \bigl((u + 1) e^{-\gamma} - \sigma(u)\bigr) = 0$. -/
theorem tendsto_mertensDiscrepancy :
    Tendsto (fun u : ℝ ↦ (u + 1) * Real.exp (-Real.eulerMascheroniConstant) - buchstabSigma u)
      atTop (𝓝 0) := by
  rcases exists_buchstabOmega_sub_exp_neg_eulerMascheroni_le with ⟨C, hC, hbound⟩
  have hseq : Tendsto (fun n : ℕ ↦ C * (((n : ℝ) + 1) * (2 / 3 : ℝ) ^ n)) atTop (𝓝 0) := by
    have hpow1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 / 3 : ℝ) ^ n) atTop (𝓝 0) := by
      refine (tendsto_pow_const_div_const_pow_of_one_lt 1 (r := (3 / 2 : ℝ)) (by norm_num)).congr
        fun n ↦ ?_
      rw [pow_one, div_eq_mul_inv, ← inv_pow]; norm_num
    have hpow0 : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [add_mul] using (tendsto_const_nhds (x := C)).mul (hpow1.add hpow0)
  have hcomp : Tendsto
      (fun u : ℝ ↦ C * (((⌊u + 1⌋₊ : ℝ) + 1) * (2 / 3 : ℝ) ^ ⌊u + 1⌋₊)) atTop (𝓝 0) :=
    hseq.comp (tendsto_nat_floor_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds))
  refine squeeze_zero_norm' ?_ hcomp
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u (hu : 0 ≤ u)
  rw [buchstabSigma_eq_add_one_mul_buchstabOmega (by linarith : u ≠ -1), ← mul_sub,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith), abs_sub_comm]
  calc
    (u + 1) * |buchstabOmega (u + 1) - Real.exp (-Real.eulerMascheroniConstant)|
      ≤ (u + 1) * (C * (2 / 3 : ℝ) ^ ⌊u + 1⌋₊) :=
        mul_le_mul_of_nonneg_left (hbound (u + 1) (by linarith)) (by linarith)
    _ ≤ ((⌊u + 1⌋₊ : ℝ) + 1) * (C * (2 / 3 : ℝ) ^ ⌊u + 1⌋₊) :=
        mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (u + 1)).le (by positivity)
    _ = C * (((⌊u + 1⌋₊ : ℝ) + 1) * (2 / 3 : ℝ) ^ ⌊u + 1⌋₊) := by ring

end BuchstabLimit

end SmoothNumbers
