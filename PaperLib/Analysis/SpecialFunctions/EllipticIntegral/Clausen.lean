/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity

/-!
# Regular-Singular Euler Differential Equations and Clausen's Square Formula

This module develops uniqueness principles for homogeneous second- and third-order regular-singular
Euler differential equations at the origin and across connected open intervals containing `0`, and
applies them to establish Clausen's square identity for the central-binomial-cube power series
$$
  H(z) := \sum_{n=0}^\infty \binom{2n}{n}^3 \left(\frac{z}{64}\right)^n
$$
and its evaluations in terms of Legendre's complete elliptic integrals $K(k)$ and $E(k)$.

## Main declarations

* `PaperLib.EllipticIntegral.eulerDeriv`, `PaperLib.EllipticIntegral.eulerDeriv_apply`: the Euler
  homogeneous differential operator $\theta f(x) = x f'(x)$.
* `PaperLib.EllipticIntegral.eventuallyEq_zero_of_euler_ode_two`,
  `PaperLib.EllipticIntegral.eqOn_of_euler_ode_two`,
  `PaperLib.EllipticIntegral.eventuallyEq_zero_of_euler_ode_three`,
  `PaperLib.EllipticIntegral.eqOn_of_euler_ode_three`: local vanishing at `0` and global
  uniqueness on open intervals $(L, R) \ni 0$ for real-analytic solutions of second- and
  third-order regular-singular Euler differential equations.
* `PaperLib.EllipticIntegral.centralBinomCubeSeries`,
  `PaperLib.EllipticIntegral.centralBinomCubeSeries_def`,
  `PaperLib.EllipticIntegral.centralBinomCubeSeries_zero`,
  `PaperLib.EllipticIntegral.summable_centralBinomCubeTerm`,
  `PaperLib.EllipticIntegral.summable_mul_centralBinomCubeTerm`,
  `PaperLib.EllipticIntegral.analyticOnNhd_centralBinomCubeSeries`,
  `PaperLib.EllipticIntegral.eulerDeriv_centralBinomCubeSeries`,
  `PaperLib.EllipticIntegral.centralBinomCubeSeries_euler_ode_three`: convergence, real
  analyticity, termwise Euler derivative, and third-order Euler differential equation of $H(z)$
  on $(-1, 1)$.
* `PaperLib.EllipticIntegral.centralBinomCubeSeries_four_mul_one_sub`: Clausen's hypergeometric
  square formula $H(4x(1 - x)) = {}_2F_1(\frac{1}{2}, \frac{1}{2}; 1; x)^2$ on
  $(\frac{1 - \sqrt{2}}{2}, \frac{1}{2})$.
* `PaperLib.EllipticIntegral.centralBinomCubeSeries_four_sq_one_sub_sq_eq_legendreK`,
  `PaperLib.EllipticIntegral.eulerDeriv_centralBinomCubeSeries_four_sq_one_sub_sq_eq_legendre`:
  complete elliptic integral evaluations of $H(4k^2(1 - k^2))$ and $(\theta H)(4k^2(1 - k^2))$
  for $k^2 < \frac{1}{2}$.
* `PaperLib.EllipticIntegral.centralBinomCubeSeries_four_sq_one_sub_sq_lt_legendreK` and
  `centralBinomCubeSeries_four_sq_one_sub_sq_ne_legendreK_sqrt_three_div_two` (in
  `PaperLib.EllipticIntegral`): sharpness of the threshold $k^2 < \frac{1}{2}$.

## References

* Wadim Zudilin, *A supercongruence fantasy on Fibonacci and Lucas (after Guillera)*,
  arXiv:2602.06679 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Set Real
open scoped Topology

namespace PaperLib.EllipticIntegral

/-! ### 1. The Euler differential operator and regular-singular ODE uniqueness -/

/-- The Euler homogeneous differential operator $\theta f(x) = x f'(x)$. -/
noncomputable def eulerDeriv (f : ℝ → ℝ) (x : ℝ) : ℝ := x * deriv f x

/-- Unfolding identity for `PaperLib.EllipticIntegral.eulerDeriv`. -/
theorem eulerDeriv_apply (f : ℝ → ℝ) (x : ℝ) : eulerDeriv f x = x * deriv f x := by rw [eulerDeriv]

private lemma analyticAt_eulerDeriv {f : ℝ → ℝ} {x₀ : ℝ} (hf : AnalyticAt ℝ f x₀) :
    AnalyticAt ℝ (eulerDeriv f) x₀ :=
  analyticAt_id.mul hf.deriv

private lemma eulerDeriv_sub_eventuallyEq {f g : ℝ → ℝ} {x₀ : ℝ}
    (hf : AnalyticAt ℝ f x₀) (hg : AnalyticAt ℝ g x₀) :
    eulerDeriv (fun x ↦ f x - g x) =ᶠ[𝓝 x₀] fun x ↦ eulerDeriv f x - eulerDeriv g x := by
  filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with x hfx hgx
  have hd : HasDerivAt (fun y ↦ f y - g y) (deriv f x - deriv g x) x :=
    hfx.differentiableAt.hasDerivAt.sub hgx.differentiableAt.hasDerivAt
  simp only [eulerDeriv_apply, hd.deriv]; ring

private lemma eulerDeriv_eventuallyEq_of_pow_mul {n : ℕ} (hn : 0 < n) {F h : ℝ → ℝ}
    (hF : F =ᶠ[𝓝 (0 : ℝ)] fun x ↦ x ^ n * h x) (hh : AnalyticAt ℝ h 0) :
    eulerDeriv F =ᶠ[𝓝 (0 : ℝ)] fun x ↦ x ^ n * ((n : ℝ) * h x + x * deriv h x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  filter_upwards [hF.eventually_nhds, hh.eventually_analyticAt] with x hFx hhx
  have hFx' : F =ᶠ[𝓝 x] fun w ↦ w ^ (m + 1) * h w := hFx
  have hd : HasDerivAt (fun w : ℝ ↦ w ^ (m + 1) * h w)
      (((m + 1 : ℕ) : ℝ) * x ^ m * h x + x ^ (m + 1) * deriv h x) x :=
    ((hasDerivAt_pow (m + 1) x).mul hhx.differentiableAt.hasDerivAt).congr_deriv
      (by rw [Nat.add_sub_cancel])
  rw [eulerDeriv_apply, hFx'.deriv_eq, hd.deriv, pow_succ]; push_cast; ring

private lemma eq_zero_of_pow_mul_eventuallyEq_mul_id {n : ℕ} {p R : ℝ → ℝ}
    (hp : ContinuousAt p 0) (hR : ContinuousAt R 0)
    (hev : ∀ᶠ x in 𝓝 (0 : ℝ), x ^ n * p x = x ^ n * (x * R x)) : p 0 = 0 := by
  have hlead : ∀ᶠ x in 𝓝[≠] (0 : ℝ), p x = x * R x := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with x hx0 hxeq
    exact mul_left_cancel₀ (pow_ne_zero n (Set.mem_compl_singleton_iff.mp hx0)) hxeq
  simpa only [Pi.mul_apply, id_eq, zero_mul] using tendsto_nhds_unique_of_eventuallyEq
    (hp.tendsto.mono_left nhdsWithin_le_nhds)
    ((continuousAt_id.mul hR).tendsto.mono_left nhdsWithin_le_nhds) hlead

private lemma eulerDeriv_sub_eventuallyEq_of_eventuallyEq {u f g : ℝ → ℝ} {x₀ : ℝ}
    (hu : u =ᶠ[𝓝 x₀] fun x ↦ f x - g x) (hf : AnalyticAt ℝ f x₀) (hg : AnalyticAt ℝ g x₀) :
    eulerDeriv u =ᶠ[𝓝 x₀] fun x ↦ eulerDeriv f x - eulerDeriv g x := by
  have h1 : eulerDeriv u =ᶠ[𝓝 x₀] eulerDeriv (fun x ↦ f x - g x) := by
    filter_upwards [hu.eventually_nhds] with x hx
    have hx' : u =ᶠ[𝓝 x] fun y ↦ f y - g y := hx
    simp only [eulerDeriv_apply, hx'.deriv_eq]
  exact h1.trans (eulerDeriv_sub_eventuallyEq hf hg)

private lemma exists_pow_mul_eulerDeriv_two {W : ℝ → ℝ} (hW : AnalyticAt ℝ W 0)
    (hW0 : W 0 = 0) (hne : ¬(W =ᶠ[𝓝 (0 : ℝ)] 0)) :
    ∃ (n : ℕ) (g₀ g₁ g₂ : ℝ → ℝ), 0 < n ∧ g₀ 0 ≠ 0 ∧
      AnalyticAt ℝ g₀ 0 ∧ AnalyticAt ℝ g₁ 0 ∧ AnalyticAt ℝ g₂ 0 ∧
      g₂ 0 = (n : ℝ) ^ 2 * g₀ 0 ∧
      (W =ᶠ[𝓝 (0 : ℝ)] fun x ↦ x ^ n * g₀ x) ∧
      (eulerDeriv W =ᶠ[𝓝 (0 : ℝ)] fun x ↦ x ^ n * g₁ x) ∧
      (eulerDeriv (eulerDeriv W) =ᶠ[𝓝 (0 : ℝ)] fun x ↦ x ^ n * g₂ x) := by
  obtain ⟨g₀, hg₀_an, hg₀0, hWg₀⟩ :=
    hW.analyticOrderAt_ne_top.mp (by rwa [ne_eq, analyticOrderAt_eq_top])
  set n : ℕ := analyticOrderNatAt W 0
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    have h0 := hWg₀.self_of_nhds
    simp [hn_eq, hW0] at h0
    exact hg₀0 h0.symm
  have hW_ev : W =ᶠ[𝓝 (0 : ℝ)] fun x ↦ x ^ n * g₀ x :=
    hWg₀.mono fun _ hx ↦ by simpa [sub_zero, smul_eq_mul] using hx
  let g₁ : ℝ → ℝ := fun x ↦ (n : ℝ) * g₀ x + x * deriv g₀ x
  have hg₁_an : AnalyticAt ℝ g₁ 0 :=
    (analyticAt_const.mul hg₀_an).add (analyticAt_id.mul hg₀_an.deriv)
  let g₂ : ℝ → ℝ := fun x ↦ (n : ℝ) * g₁ x + x * deriv g₁ x
  have hg₂_an : AnalyticAt ℝ g₂ 0 :=
    (analyticAt_const.mul hg₁_an).add (analyticAt_id.mul hg₁_an.deriv)
  have hθW_ev := eulerDeriv_eventuallyEq_of_pow_mul hn_pos hW_ev hg₀_an
  refine ⟨n, g₀, g₁, g₂, hn_pos, hg₀0, hg₀_an, hg₁_an, hg₂_an, ?_, hW_ev, hθW_ev,
    eulerDeriv_eventuallyEq_of_pow_mul hn_pos hθW_ev hg₁_an⟩
  simp only [g₂, g₁, zero_mul, add_zero]; ring

/-- Local uniqueness at `0` for homogeneous second-order regular-singular Euler differential
equations: if $W, a_1, a_0$ are real-analytic at `0`, $W(0) = 0$, and
$\theta^2 W(x) = x(a_1(x)\,\theta W(x) + a_0(x)\,W(x))$ near `0`, then $W$ vanishes on a
neighborhood of `0`. -/
theorem eventuallyEq_zero_of_euler_ode_two {W a₁ a₀ : ℝ → ℝ}
    (hW : AnalyticAt ℝ W 0) (ha₁ : AnalyticAt ℝ a₁ 0) (ha₀ : AnalyticAt ℝ a₀ 0)
    (hW0 : W 0 = 0)
    (hode : ∀ᶠ x in 𝓝 (0 : ℝ),
      eulerDeriv (eulerDeriv W) x = x * (a₁ x * eulerDeriv W x + a₀ x * W x)) :
    W =ᶠ[𝓝 (0 : ℝ)] 0 := by
  by_contra hne
  obtain ⟨n, g₀, g₁, g₂, hn_pos, hg₀0, hg₀_an, hg₁_an, hg₂_an, hg₂0_eval,
    hW_ev, hθW_ev, hθ2W_ev⟩ := exists_pow_mul_eulerDeriv_two hW hW0 hne
  have hR_cont : ContinuousAt (fun x ↦ a₁ x * g₁ x + a₀ x * g₀ x) 0 :=
    (ha₁.continuousAt.mul hg₁_an.continuousAt).add (ha₀.continuousAt.mul hg₀_an.continuousAt)
  have heq_pow : ∀ᶠ x in 𝓝 (0 : ℝ),
      x ^ n * g₂ x = x ^ n * (x * (a₁ x * g₁ x + a₀ x * g₀ x)) := by
    filter_upwards [hode, hW_ev, hθW_ev, hθ2W_ev] with x hode_x hWx hθWx hθ2Wx
    rw [hθ2Wx, hθWx, hWx] at hode_x; linear_combination hode_x
  have hg₂0 : g₂ 0 = 0 :=
    eq_zero_of_pow_mul_eventuallyEq_mul_id hg₂_an.continuousAt hR_cont heq_pow
  rw [hg₂0_eval] at hg₂0
  exact hg₀0 ((mul_eq_zero.mp hg₂0).resolve_left (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn_pos.ne')))

/-- Global uniqueness on a connected open interval $(L, R)$ containing `0` for real-analytic
solutions of a second-order regular-singular Euler differential equation sharing the same value
at `0`. -/
theorem eqOn_of_euler_ode_two {f g a₁ a₀ : ℝ → ℝ} {L R : ℝ} (hL : L < 0) (hR : 0 < R)
    (hf : AnalyticOnNhd ℝ f (Set.Ioo L R)) (hg : AnalyticOnNhd ℝ g (Set.Ioo L R))
    (ha₁ : AnalyticAt ℝ a₁ 0) (ha₀ : AnalyticAt ℝ a₀ 0) (h0 : f 0 = g 0)
    (hf_ode : ∀ᶠ x in 𝓝 (0 : ℝ),
      eulerDeriv (eulerDeriv f) x = x * (a₁ x * eulerDeriv f x + a₀ x * f x))
    (hg_ode : ∀ᶠ x in 𝓝 (0 : ℝ),
      eulerDeriv (eulerDeriv g) x = x * (a₁ x * eulerDeriv g x + a₀ x * g x)) :
    Set.EqOn f g (Set.Ioo L R) := by
  have h0_mem : (0 : ℝ) ∈ Set.Ioo L R := ⟨hL, hR⟩
  have hf0 := hf 0 h0_mem; have hg0 := hg 0 h0_mem
  let W : ℝ → ℝ := fun x ↦ f x - g x
  have hθW := eulerDeriv_sub_eventuallyEq hf0 hg0
  have hθ2W := eulerDeriv_sub_eventuallyEq_of_eventuallyEq hθW
    (analyticAt_eulerDeriv hf0) (analyticAt_eulerDeriv hg0)
  have hW_ode : ∀ᶠ x in 𝓝 (0 : ℝ),
      eulerDeriv (eulerDeriv W) x = x * (a₁ x * eulerDeriv W x + a₀ x * W x) := by
    filter_upwards [hf_ode, hg_ode, hθW, hθ2W] with x hfx hgx h1x h2x
    rw [h2x, h1x, hfx, hgx]; dsimp only [W]; ring
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_Ioo L R).isPreconnected h0_mem
    ((eventuallyEq_zero_of_euler_ode_two (hf0.sub hg0) ha₁ ha₀
      (sub_eq_zero.mpr h0) hW_ode).mono fun _ hx ↦ sub_eq_zero.mp hx)

/-- Local uniqueness at `0` for homogeneous third-order regular-singular Euler differential
equations: if $W, a_2, a_1, a_0$ are real-analytic at `0`, $W(0) = 0$, and
$\theta^3 W(x) = x(a_2(x)\,\theta^2 W(x) + a_1(x)\,\theta W(x) + a_0(x)\,W(x))$ near `0`, then $W$
vanishes on a neighborhood of `0`. -/
theorem eventuallyEq_zero_of_euler_ode_three {W a₂ a₁ a₀ : ℝ → ℝ}
    (hW : AnalyticAt ℝ W 0) (ha₂ : AnalyticAt ℝ a₂ 0) (ha₁ : AnalyticAt ℝ a₁ 0)
    (ha₀ : AnalyticAt ℝ a₀ 0) (hW0 : W 0 = 0)
    (hode : ∀ᶠ x in 𝓝 (0 : ℝ),
      eulerDeriv (eulerDeriv (eulerDeriv W)) x =
        x * (a₂ x * eulerDeriv (eulerDeriv W) x + a₁ x * eulerDeriv W x + a₀ x * W x)) :
    W =ᶠ[𝓝 (0 : ℝ)] 0 := by
  by_contra hne
  obtain ⟨n, g₀, g₁, g₂, hn_pos, hg₀0, hg₀_an, hg₁_an, hg₂_an, hg₂0_eval,
    hW_ev, hθW_ev, hθ2W_ev⟩ := exists_pow_mul_eulerDeriv_two hW hW0 hne
  let g₃ : ℝ → ℝ := fun x ↦ (n : ℝ) * g₂ x + x * deriv g₂ x
  have hg₃_an : AnalyticAt ℝ g₃ 0 :=
    (analyticAt_const.mul hg₂_an).add (analyticAt_id.mul hg₂_an.deriv)
  have hθ3W_ev := eulerDeriv_eventuallyEq_of_pow_mul hn_pos hθ2W_ev hg₂_an
  have hR_cont : ContinuousAt (fun x ↦ a₂ x * g₂ x + a₁ x * g₁ x + a₀ x * g₀ x) 0 :=
    ((ha₂.continuousAt.mul hg₂_an.continuousAt).add
      (ha₁.continuousAt.mul hg₁_an.continuousAt)).add (ha₀.continuousAt.mul hg₀_an.continuousAt)
  have heq_pow : ∀ᶠ x in 𝓝 (0 : ℝ),
      x ^ n * g₃ x = x ^ n * (x * (a₂ x * g₂ x + a₁ x * g₁ x + a₀ x * g₀ x)) := by
    filter_upwards [hode, hW_ev, hθW_ev, hθ2W_ev, hθ3W_ev] with x hode_x hWx hθWx hθ2Wx hθ3Wx
    rw [hθ3Wx, hθ2Wx, hθWx, hWx] at hode_x; linear_combination hode_x
  have hg₃0 : g₃ 0 = 0 :=
    eq_zero_of_pow_mul_eventuallyEq_mul_id hg₃_an.continuousAt hR_cont heq_pow
  rw [show g₃ 0 = (n : ℝ) ^ 3 * g₀ 0 by simp only [g₃, zero_mul, add_zero, hg₂0_eval]; ring]
    at hg₃0
  exact hg₀0 ((mul_eq_zero.mp hg₃0).resolve_left (pow_ne_zero 3 (Nat.cast_ne_zero.mpr hn_pos.ne')))

/-- Global uniqueness on a connected open interval $(L, R)$ containing `0` for real-analytic
solutions of a third-order regular-singular Euler differential equation sharing the same value
at `0`. -/
theorem eqOn_of_euler_ode_three {f g a₂ a₁ a₀ : ℝ → ℝ} {L R : ℝ} (hL : L < 0) (hR : 0 < R)
    (hf : AnalyticOnNhd ℝ f (Set.Ioo L R)) (hg : AnalyticOnNhd ℝ g (Set.Ioo L R))
    (ha₂ : AnalyticAt ℝ a₂ 0) (ha₁ : AnalyticAt ℝ a₁ 0) (ha₀ : AnalyticAt ℝ a₀ 0)
    (h0 : f 0 = g 0)
    (hf_ode : ∀ᶠ x in 𝓝 (0 : ℝ),
      eulerDeriv (eulerDeriv (eulerDeriv f)) x =
        x * (a₂ x * eulerDeriv (eulerDeriv f) x + a₁ x * eulerDeriv f x + a₀ x * f x))
    (hg_ode : ∀ᶠ x in 𝓝 (0 : ℝ),
      eulerDeriv (eulerDeriv (eulerDeriv g)) x =
        x * (a₂ x * eulerDeriv (eulerDeriv g) x + a₁ x * eulerDeriv g x + a₀ x * g x)) :
    Set.EqOn f g (Set.Ioo L R) := by
  have h0_mem : (0 : ℝ) ∈ Set.Ioo L R := ⟨hL, hR⟩
  have hf0 := hf 0 h0_mem; have hg0 := hg 0 h0_mem
  let W : ℝ → ℝ := fun x ↦ f x - g x
  have hθW := eulerDeriv_sub_eventuallyEq hf0 hg0
  have hθ2W := eulerDeriv_sub_eventuallyEq_of_eventuallyEq hθW
    (analyticAt_eulerDeriv hf0) (analyticAt_eulerDeriv hg0)
  have hθ3W := eulerDeriv_sub_eventuallyEq_of_eventuallyEq hθ2W
    (analyticAt_eulerDeriv (analyticAt_eulerDeriv hf0))
    (analyticAt_eulerDeriv (analyticAt_eulerDeriv hg0))
  have hW_ode : ∀ᶠ x in 𝓝 (0 : ℝ),
      eulerDeriv (eulerDeriv (eulerDeriv W)) x =
        x * (a₂ x * eulerDeriv (eulerDeriv W) x + a₁ x * eulerDeriv W x + a₀ x * W x) := by
    filter_upwards [hf_ode, hg_ode, hθW, hθ2W, hθ3W] with x hfx hgx h1x h2x h3x
    rw [h3x, h2x, h1x, hfx, hgx]; dsimp only [W]; ring
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_Ioo L R).isPreconnected h0_mem
    ((eventuallyEq_zero_of_euler_ode_three (hf0.sub hg0) ha₂ ha₁ ha₀
      (sub_eq_zero.mpr h0) hW_ode).mono fun _ hx ↦ sub_eq_zero.mp hx)

/-! ### 2. The central-binomial-cube power series and its third-order Euler ODE -/

/-- The central-binomial-cube power series
$H(z) = \sum_{n=0}^\infty \binom{2n}{n}^3 (z / 64)^n$. -/
noncomputable def centralBinomCubeSeries (z : ℝ) : ℝ :=
  ∑' n : ℕ, ((2 * n).choose n : ℝ) ^ 3 * (z / 64) ^ n

/-- Unfolding identity for `PaperLib.EllipticIntegral.centralBinomCubeSeries`. -/
theorem centralBinomCubeSeries_def (z : ℝ) :
    centralBinomCubeSeries z = ∑' n : ℕ, ((2 * n).choose n : ℝ) ^ 3 * (z / 64) ^ n := by
  rw [centralBinomCubeSeries]

@[simp]
theorem centralBinomCubeSeries_zero : centralBinomCubeSeries 0 = 1 := by
  rw [centralBinomCubeSeries_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

private noncomputable def centralBinomCubeCoeff (n : ℕ) : ℝ :=
  ((2 * n).choose n : ℝ) ^ 3 / 64 ^ n

private lemma centralBinomCubeCoeff_mul_pow (n : ℕ) (z : ℝ) :
    centralBinomCubeCoeff n * z ^ n = ((2 * n).choose n : ℝ) ^ 3 * (z / 64) ^ n := by
  rw [centralBinomCubeCoeff, div_pow, mul_div_assoc', mul_div_right_comm]

private lemma choose_two_mul_le_four_pow (n : ℕ) : (2 * n).choose n ≤ 4 ^ n :=
  calc (2 * n).choose n ≤ ∑ k ∈ range (2 * n + 1), (2 * n).choose k :=
        single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (by omega))
    _ = 2 ^ (2 * n) := Nat.sum_range_choose (2 * n)
    _ = 4 ^ n := by rw [pow_mul]; norm_num

private lemma centralBinomCubeCoeff_nonneg (n : ℕ) : 0 ≤ centralBinomCubeCoeff n := by
  rw [centralBinomCubeCoeff]; positivity

private lemma centralBinomCubeCoeff_le_one (n : ℕ) : centralBinomCubeCoeff n ≤ 1 := by
  rw [centralBinomCubeCoeff, div_le_one (by positivity)]
  have hle : ((2 * n).choose n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast choose_two_mul_le_four_pow n
  calc ((2 * n).choose n : ℝ) ^ 3 ≤ ((4 : ℝ) ^ n) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hle 3
    _ = 64 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

private lemma one_le_radius_centralBinomCubeSeries :
    1 ≤ (FormalMultilinearSeries.ofScalars ℝ centralBinomCubeCoeff).radius :=
  (FormalMultilinearSeries.ofScalars ℝ centralBinomCubeCoeff).le_radius_of_bound 1 fun n ↦ by
    simp [Real.norm_of_nonneg (centralBinomCubeCoeff_nonneg n), centralBinomCubeCoeff_le_one n]

private noncomputable def centralBinomCubeAux (m : ℕ) (z : ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) ^ m * (((2 * n).choose n : ℝ) ^ 3 * (z / 64) ^ n)

private lemma summable_norm_pow_mul_centralBinomCubeTerm (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖(n : ℝ) ^ m * (centralBinomCubeCoeff n * r ^ n)‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_pow_mul_geometric_of_norm_lt_one m (by rwa [Real.norm_of_nonneg hr0]))
  have hn_nonneg : 0 ≤ (n : ℝ) ^ m * (centralBinomCubeCoeff n * r ^ n) :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg n) m)
      (mul_nonneg (centralBinomCubeCoeff_nonneg n) (pow_nonneg hr0 n))
  rw [Real.norm_of_nonneg hn_nonneg]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (pow_nonneg hr0 n) (centralBinomCubeCoeff_le_one n))
    (pow_nonneg (Nat.cast_nonneg n) m)

/-- On `|z| < 1`, the central-binomial-cube series converges. -/
theorem summable_centralBinomCubeTerm {z : ℝ} (hz : |z| < 1) :
    Summable (fun n : ℕ ↦ ((2 * n).choose n : ℝ) ^ 3 * (z / 64) ^ n) := by
  refine Summable.of_norm ?_
  refine (summable_norm_pow_mul_centralBinomCubeTerm 0 (abs_nonneg z) hz).congr fun n ↦ ?_
  rw [pow_zero, one_mul, centralBinomCubeCoeff_mul_pow]
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_div, abs_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * n).choose n : ℝ) ^ 3),
    abs_of_pos (by norm_num : (0 : ℝ) < 64)]

/-- On `|z| < 1`, the termwise-weighted series $\sum_{n=0}^\infty n \binom{2n}{n}^3 (z / 64)^n$
converges. -/
theorem summable_mul_centralBinomCubeTerm {z : ℝ} (hz : |z| < 1) :
    Summable (fun n : ℕ ↦ (n : ℝ) * (((2 * n).choose n : ℝ) ^ 3 * (z / 64) ^ n)) := by
  refine Summable.of_norm ?_
  refine (summable_norm_pow_mul_centralBinomCubeTerm 1 (abs_nonneg z) hz).congr fun n ↦ ?_
  rw [pow_one, centralBinomCubeCoeff_mul_pow]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_div, abs_abs, abs_of_nonneg hn0,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * n).choose n : ℝ) ^ 3),
    abs_of_pos (by norm_num : (0 : ℝ) < 64)]

/-- The central-binomial-cube series $H(z)$ is real-analytic on $(-1, 1)$. -/
theorem analyticOnNhd_centralBinomCubeSeries :
    AnalyticOnNhd ℝ centralBinomCubeSeries (Set.Ioo (-1) 1) := by
  have hp_ball := (FormalMultilinearSeries.ofScalars ℝ centralBinomCubeCoeff).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le one_le_radius_centralBinomCubeSeries)
  intro z hz
  have hmem : ∀ w ∈ Set.Ioo (-1 : ℝ) 1,
      w ∈ Metric.eball (0 : ℝ)
        (FormalMultilinearSeries.ofScalars ℝ centralBinomCubeCoeff).radius := fun w hw ↦
    Metric.eball_subset_eball one_le_radius_centralBinomCubeSeries (by
      rw [Metric.mem_eball, edist_dist, Real.dist_0_eq_abs]
      exact ENNReal.ofReal_lt_one.mpr (abs_lt.mpr hw))
  refine (hp_ball.analyticAt_of_mem (hmem z hz)).congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds hz] with w _
  change FormalMultilinearSeries.ofScalarsSum centralBinomCubeCoeff w = centralBinomCubeSeries w
  rw [FormalMultilinearSeries.ofScalars_sum_eq, centralBinomCubeSeries_def]
  exact tsum_congr fun n ↦ by rw [smul_eq_mul, centralBinomCubeCoeff_mul_pow]

private lemma summable_succ_pow_mul_geometric (p : ℕ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ p * R ^ k) := by
  have hdom : Summable (fun k : ℕ ↦ (2 : ℝ) ^ p * ((k : ℝ) ^ p * R ^ k + R ^ k)) :=
    ((summable_pow_mul_geometric_of_norm_lt_one p (by rwa [Real.norm_of_nonneg hR0])).add
      (summable_geometric_of_lt_one hR0 hR1)).mul_left ((2 : ℝ) ^ p)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hdom
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [zero_add, Nat.cast_one, one_pow, pow_zero, mul_one, Nat.cast_zero]
    nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := p),
      show (0 : ℝ) ≤ (0 : ℝ) ^ p by positivity]
  · have hle : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]
    calc ((k + 1 : ℕ) : ℝ) ^ p * R ^ k ≤ (2 * (k : ℝ)) ^ p * R ^ k := by gcongr
      _ = (2 : ℝ) ^ p * ((k : ℝ) ^ p * R ^ k) := by rw [mul_pow, mul_assoc]
      _ ≤ (2 : ℝ) ^ p * ((k : ℝ) ^ p * R ^ k + R ^ k) := by gcongr; linarith [pow_nonneg hR0 k]

private lemma eulerDeriv_centralBinomCubeAux (m : ℕ) {z : ℝ} (hz : |z| < 1) :
    eulerDeriv (centralBinomCubeAux m) z = centralBinomCubeAux (m + 1) z := by
  set R : ℝ := (|z| + 1) / 2 with hR_def
  have hR0 : 0 < R := by rw [hR_def]; positivity
  have hR1 : R < 1 := by rw [hR_def]; linarith
  have hzR : z ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, hR_def]; linarith
  let g : ℕ → ℝ → ℝ := fun n w ↦ ((n : ℝ) ^ m * centralBinomCubeCoeff n) * w ^ n
  let g' : ℕ → ℝ → ℝ := fun n w ↦ ((n : ℝ) ^ (m + 1) * centralBinomCubeCoeff n) * w ^ (n - 1)
  let u : ℕ → ℝ := fun n ↦ match n with
    | 0 => 0
    | k + 1 => ((k + 1 : ℕ) : ℝ) ^ (m + 1) * R ^ k
  have hu : Summable u :=
    (summable_nat_add_iff 1).mp (summable_succ_pow_mul_geometric (m + 1) hR0.le hR1)
  have hg_deriv : ∀ n w, w ∈ Metric.ball (0 : ℝ) R → HasDerivAt (g n) (g' n w) w := fun n w _ ↦
    ((hasDerivAt_pow n w).const_mul ((n : ℝ) ^ m * centralBinomCubeCoeff n)).congr_deriv
      (by dsimp only [g']; rw [pow_succ]; ring)
  have hg_bound : ∀ n w, w ∈ Metric.ball (0 : ℝ) R → ‖g' n w‖ ≤ u n := by
    intro n w hw
    rw [Metric.mem_ball, Real.dist_0_eq_abs] at hw
    cases n with
    | zero => simp [g', u]
    | succ k =>
      dsimp only [g', u]
      have hc0 : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ (m + 1) * centralBinomCubeCoeff (k + 1) :=
        mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (centralBinomCubeCoeff_nonneg _)
      rw [Nat.add_sub_cancel, norm_mul, norm_pow, Real.norm_eq_abs w, Real.norm_of_nonneg hc0]
      calc ((k + 1 : ℕ) : ℝ) ^ (m + 1) * centralBinomCubeCoeff (k + 1) * |w| ^ k
          ≤ ((k + 1 : ℕ) : ℝ) ^ (m + 1) * 1 * R ^ k := by
            gcongr; exact centralBinomCubeCoeff_le_one (k + 1)
        _ = ((k + 1 : ℕ) : ℝ) ^ (m + 1) * R ^ k := by ring
  have hg0 : Summable (fun n ↦ g n 0) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [g, zero_pow (Finset.notMem_singleton.mp hn)]
  have hd := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℝ) R) (y₀ := 0) hu
    Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected hg_deriv hg_bound
    (Metric.mem_ball_self hR0) hg0 hzR
  have hfun : centralBinomCubeAux m = fun w : ℝ ↦ ∑' n, g n w := by
    ext w; simp only [centralBinomCubeAux, g, mul_assoc, centralBinomCubeCoeff_mul_pow]
  rw [eulerDeriv_apply, hfun, hd.deriv, ← tsum_mul_left, centralBinomCubeAux]
  refine tsum_congr fun n ↦ ?_
  cases n with
  | zero => simp [g']
  | succ k =>
    dsimp only [g']; rw [Nat.add_sub_cancel, ← centralBinomCubeCoeff_mul_pow]
    have hpow : z * z ^ k = z ^ (k + 1) := by rw [pow_succ, mul_comm]
    linear_combination ((k + 1 : ℕ) : ℝ) ^ (m + 1) * centralBinomCubeCoeff (k + 1) * hpow

/-- Termwise Euler derivative of $H(z)$ on `|z| < 1`. -/
theorem eulerDeriv_centralBinomCubeSeries {z : ℝ} (hz : |z| < 1) :
    eulerDeriv centralBinomCubeSeries z =
      ∑' n : ℕ, (n : ℝ) * (((2 * n).choose n : ℝ) ^ 3 * (z / 64) ^ n) := by
  have h0 : centralBinomCubeSeries = centralBinomCubeAux 0 := by
    ext w; simp [centralBinomCubeSeries_def, centralBinomCubeAux]
  simpa only [← h0, centralBinomCubeAux, zero_add, pow_one] using
    eulerDeriv_centralBinomCubeAux 0 hz

private lemma centralBinomCubeCoeff_recurrence (n : ℕ) :
    ((n : ℝ) + 1) ^ 3 * centralBinomCubeCoeff (n + 1) =
      ((n : ℝ) ^ 3 + 3 / 2 * (n : ℝ) ^ 2 + 3 / 4 * (n : ℝ) + 1 / 8) *
        centralBinomCubeCoeff n := by
  have hbinom_nat :
      (n + 1) * (2 * (n + 1)).choose (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n := by
    have hf1 := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 2 * (n + 1) by omega)
    have hf2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * (n + 1) - (n + 1) = n + 1 by omega, Nat.factorial_succ] at hf1
    rw [show 2 * n - n = n by omega] at hf2
    have hfac2 : (2 * (n + 1)).factorial = (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ, mul_assoc]
    have heq_full : ((n + 1) * (2 * (n + 1)).choose (n + 1)) *
        (n.factorial * n.factorial * (n + 1)) =
        (2 * (2 * n + 1) * (2 * n).choose n) * (n.factorial * n.factorial * (n + 1)) := by
      calc
        ((n + 1) * (2 * (n + 1)).choose (n + 1)) * (n.factorial * n.factorial * (n + 1))
          = (2 * (n + 1)).choose (n + 1) * ((n + 1) * n.factorial) *
              ((n + 1) * n.factorial) := by ring
        _ = (2 * (n + 1)).factorial := hf1
        _ = (2 * n + 2) * (2 * n + 1) * ((2 * n).choose n * n.factorial * n.factorial) := by
              rw [hfac2, ← hf2]
        _ = (2 * (2 * n + 1) * (2 * n).choose n) * (n.factorial * n.factorial * (n + 1)) := by
              ring
    exact Nat.eq_of_mul_eq_mul_right (by positivity) heq_full
  have hbinom : ((n : ℝ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℝ) =
      2 * (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) := by exact_mod_cast hbinom_nat
  have hcube : ((n : ℝ) + 1) ^ 3 * ((2 * (n + 1)).choose (n + 1) : ℝ) ^ 3 =
      8 * (2 * (n : ℝ) + 1) ^ 3 * ((2 * n).choose n : ℝ) ^ 3 := by
    calc
      ((n : ℝ) + 1) ^ 3 * ((2 * (n + 1)).choose (n + 1) : ℝ) ^ 3
        = (((n : ℝ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℝ)) ^ 3 := by ring
      _ = (2 * (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) ^ 3 := by rw [hbinom]
      _ = 8 * (2 * (n : ℝ) + 1) ^ 3 * ((2 * n).choose n : ℝ) ^ 3 := by ring
  rw [centralBinomCubeCoeff, centralBinomCubeCoeff, pow_succ, mul_div_assoc', mul_div_assoc',
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (64 : ℝ) ^ n * hcube

private lemma hasSum_centralBinomCubeAux (m : ℕ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ m * (centralBinomCubeCoeff n * z ^ n))
      (centralBinomCubeAux m z) := by
  have hsum : Summable (fun n : ℕ ↦ (n : ℝ) ^ m * (centralBinomCubeCoeff n * z ^ n)) := by
    refine Summable.of_norm ?_
    refine (summable_norm_pow_mul_centralBinomCubeTerm m (abs_nonneg z) hz).congr fun n ↦ ?_
    simp [Real.norm_eq_abs, abs_of_nonneg (centralBinomCubeCoeff_nonneg n)]
  simpa only [centralBinomCubeAux, centralBinomCubeCoeff_mul_pow] using hsum.hasSum

/-- **Third-order Euler differential equation for $H(z)$**: on `|z| < 1`,
$(1 - z)\,\theta^3 H(z) = z\bigl(\frac{3}{2}\,\theta^2 H(z) + \frac{3}{4}\,\theta H(z) +
\frac{1}{8}\,H(z)\bigr)$. -/
theorem centralBinomCubeSeries_euler_ode_three {z : ℝ} (hz : |z| < 1) :
    (1 - z) * eulerDeriv (eulerDeriv (eulerDeriv centralBinomCubeSeries)) z =
      z * ((3 / 2 : ℝ) * eulerDeriv (eulerDeriv centralBinomCubeSeries) z +
        (3 / 4 : ℝ) * eulerDeriv centralBinomCubeSeries z +
        (1 / 8 : ℝ) * centralBinomCubeSeries z) := by
  have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 z :=
    Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, Real.dist_0_eq_abs] using hz)
  have hH0_eq : centralBinomCubeSeries = centralBinomCubeAux 0 := by
    ext w; simp [centralBinomCubeSeries_def, centralBinomCubeAux]
  have hθ1_ev : eulerDeriv centralBinomCubeSeries =ᶠ[𝓝 z] centralBinomCubeAux 1 := by
    filter_upwards [hball] with w hw
    rw [Metric.mem_ball, Real.dist_0_eq_abs] at hw
    rw [hH0_eq, eulerDeriv_centralBinomCubeAux 0 hw]
  have hθ2_ev : eulerDeriv (eulerDeriv centralBinomCubeSeries) =ᶠ[𝓝 z]
      centralBinomCubeAux 2 := by
    filter_upwards [hθ1_ev.eventually_nhds, hball] with w hw hwb
    rw [Metric.mem_ball, Real.dist_0_eq_abs] at hwb
    have hw' : eulerDeriv centralBinomCubeSeries =ᶠ[𝓝 w] centralBinomCubeAux 1 := hw
    rw [eulerDeriv_apply, hw'.deriv_eq, ← eulerDeriv_apply, eulerDeriv_centralBinomCubeAux 1 hwb]
  have hθ3_eq : eulerDeriv (eulerDeriv (eulerDeriv centralBinomCubeSeries)) z =
      centralBinomCubeAux 3 z := by
    rw [eulerDeriv_apply, hθ2_ev.deriv_eq, ← eulerDeriv_apply,
      eulerDeriv_centralBinomCubeAux 2 hz]
  rw [hθ3_eq, hθ2_ev.self_of_nhds, hθ1_ev.self_of_nhds, hH0_eq]
  have h0 := hasSum_centralBinomCubeAux 0 hz
  have h1 := hasSum_centralBinomCubeAux 1 hz
  have h2 := hasSum_centralBinomCubeAux 2 hz
  have h3 := hasSum_centralBinomCubeAux 3 hz
  have h3_shift : HasSum
      (fun n : ℕ ↦ z * (((n : ℝ) + 1) ^ 3 * centralBinomCubeCoeff (n + 1) * z ^ n))
      (centralBinomCubeAux 3 z) := by
    rw [← hasSum_nat_add_iff' 1] at h3
    have hr0 : ∑ i ∈ range 1, (i : ℝ) ^ 3 * (centralBinomCubeCoeff i * z ^ i) = 0 := by simp
    rw [hr0, sub_zero] at h3
    refine h3.congr_fun fun n ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  have hRHS : HasSum
      (fun n : ℕ ↦ z * (((n : ℝ) ^ 3 + 3 / 2 * (n : ℝ) ^ 2 + 3 / 4 * (n : ℝ) + 1 / 8) *
        centralBinomCubeCoeff n * z ^ n))
      (z * (centralBinomCubeAux 3 z + (3 / 2 : ℝ) * centralBinomCubeAux 2 z +
        (3 / 4 : ℝ) * centralBinomCubeAux 1 z + (1 / 8 : ℝ) * centralBinomCubeAux 0 z)) := by
    refine ((((h3.add (h2.mul_left (3 / 2))).add (h1.mul_left (3 / 4))).add
      (h0.mul_left (1 / 8))).mul_left z).congr_fun fun n ↦ ?_
    ring
  have heq : centralBinomCubeAux 3 z =
      z * (centralBinomCubeAux 3 z + (3 / 2 : ℝ) * centralBinomCubeAux 2 z +
        (3 / 4 : ℝ) * centralBinomCubeAux 1 z + (1 / 8 : ℝ) * centralBinomCubeAux 0 z) := by
    refine h3_shift.unique (hRHS.congr_fun fun n ↦ ?_)
    rw [centralBinomCubeCoeff_recurrence n]
  linear_combination heq

/-! ### 3. Clausen's hypergeometric square formula and complete elliptic integral evaluations -/

private lemma abs_four_mul_one_sub_lt_one {x : ℝ} (hx_lo : (1 - √2) / 2 < x)
    (hx_hi : x < 1 / 2) : |4 * x * (1 - x)| < 1 := by
  rw [abs_lt]; constructor
  · have hsq : (2 * x - 1) ^ 2 < 2 := by
      have h1 : (2 * x - 1) ^ 2 < (-√2) ^ 2 := by nlinarith
      simpa [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using h1
    nlinarith
  · nlinarith [sq_pos_of_pos (show 0 < 1 - 2 * x by linarith)]

private lemma abs_lt_one_of_mem_clausen_interval {x : ℝ} (hx_lo : (1 - √2) / 2 < x)
    (hx_hi : x < 1 / 2) : |x| < 1 := by
  have hs2 : √2 < 3 := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma eulerDeriv_comp_four_mul_one_sub {U : ℝ → ℝ}
    (hU : AnalyticOnNhd ℝ U (Set.Ioo (-1) 1)) {x : ℝ}
    (hx : |4 * x * (1 - x)| < 1) (hx1 : 1 - x ≠ 0) :
    eulerDeriv (fun w ↦ U (4 * w * (1 - w))) x =
      (1 - 2 * x) / (1 - x) * eulerDeriv U (4 * x * (1 - x)) := by
  have hUx : DifferentiableAt ℝ U (4 * x * (1 - x)) := (hU _ (abs_lt.mp hx)).differentiableAt
  have hquad : HasDerivAt (fun w : ℝ ↦ 4 * w * (1 - w)) (4 * (1 - 2 * x)) x :=
    (((hasDerivAt_id x).const_mul (4 : ℝ)).mul ((hasDerivAt_id x).const_sub (1 : ℝ))).congr_deriv
      (by simp only [id_eq]; ring)
  have hcomp : HasDerivAt (fun w ↦ U (4 * w * (1 - w)))
      (deriv U (4 * x * (1 - x)) * (4 * (1 - 2 * x))) x := hUx.hasDerivAt.comp x hquad
  rw [eulerDeriv_apply, hcomp.deriv, eulerDeriv_apply]; field_simp [hx1]

private lemma eulerDeriv_add {f g : ℝ → ℝ} {w : ℝ}
    (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) :
    eulerDeriv (fun u ↦ f u + g u) w = eulerDeriv f w + eulerDeriv g w := by
  have hd : HasDerivAt (fun u ↦ f u + g u) (deriv f w + deriv g w) w :=
    hf.hasDerivAt.add hg.hasDerivAt
  rw [eulerDeriv_apply, hd.deriv, eulerDeriv_apply, eulerDeriv_apply]; ring

private lemma eulerDeriv_mul {f g : ℝ → ℝ} {w : ℝ}
    (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) :
    eulerDeriv (fun u ↦ f u * g u) w = eulerDeriv f w * g w + f w * eulerDeriv g w := by
  have hd : HasDerivAt (fun u ↦ f u * g u) (deriv f w * g w + f w * deriv g w) w :=
    hf.hasDerivAt.mul hg.hasDerivAt
  rw [eulerDeriv_apply, hd.deriv, eulerDeriv_apply, eulerDeriv_apply]; ring

private lemma eulerDeriv_sq {f : ℝ → ℝ} {w : ℝ} (hf : DifferentiableAt ℝ f w) :
    eulerDeriv (fun u ↦ f u ^ 2) w = 2 * f w * eulerDeriv f w := by
  have hd : HasDerivAt (fun u ↦ f u ^ 2) (2 * f w * deriv f w) w :=
    (hf.hasDerivAt.pow 2).congr_deriv (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
  rw [eulerDeriv_apply, hd.deriv, eulerDeriv_apply]; ring

private lemma eulerDeriv_const_mul (c : ℝ) {f : ℝ → ℝ} {w : ℝ}
    (hf : DifferentiableAt ℝ f w) :
    eulerDeriv (fun u ↦ c * f u) w = c * eulerDeriv f w := by
  have hd : HasDerivAt (fun u ↦ c * f u) (c * deriv f w) w := hf.hasDerivAt.const_mul c
  rw [eulerDeriv_apply, hd.deriv, eulerDeriv_apply]; ring

private lemma clausen_lhs_euler_ode_three :
    ∀ᶠ x in 𝓝 (0 : ℝ),
      eulerDeriv (eulerDeriv (eulerDeriv
        (fun w ↦ centralBinomCubeSeries (4 * w * (1 - w))))) x =
      x * ((3 / (1 - x)) * eulerDeriv (eulerDeriv
            (fun w ↦ centralBinomCubeSeries (4 * w * (1 - w)))) x +
        ((2 - 3 * x) / (1 - x) ^ 2) * eulerDeriv
            (fun w ↦ centralBinomCubeSeries (4 * w * (1 - w))) x +
        ((1 / 2 - x) / (1 - x) ^ 2) * centralBinomCubeSeries (4 * x * (1 - x))) := by
  let q : ℝ → ℝ := fun w ↦ 4 * w * (1 - w)
  let H₀ := centralBinomCubeSeries; let H₁ := eulerDeriv H₀
  let H₂ := eulerDeriv H₁; let H₃ := eulerDeriv H₂
  have hH₀_an : AnalyticOnNhd ℝ H₀ (Set.Ioo (-1) 1) := analyticOnNhd_centralBinomCubeSeries
  have hH₁_an : AnalyticOnNhd ℝ H₁ (Set.Ioo (-1) 1) := fun z hz ↦
    analyticAt_eulerDeriv (hH₀_an z hz)
  have hH₂_an : AnalyticOnNhd ℝ H₂ (Set.Ioo (-1) 1) := fun z hz ↦
    analyticAt_eulerDeriv (hH₁_an z hz)
  let U : Set ℝ := Set.Ioo (-1 / 5 : ℝ) (1 / 5)
  have hU_nhds : U ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hU_bounds : ∀ w ∈ U, |q w| < 1 ∧ 1 - w ≠ 0 ∧ 1 - 2 * w ≠ 0 := fun w ⟨_, _⟩ ↦
    ⟨abs_lt.mpr ⟨by dsimp only [q]; nlinarith, by dsimp only [q]; nlinarith⟩,
      by linarith, by linarith⟩
  have h1_ev : eulerDeriv (fun w ↦ H₀ (q w)) =ᶠ[𝓝 (0 : ℝ)]
      fun w ↦ (1 - 2 * w) / (1 - w) * H₁ (q w) := by
    filter_upwards [hU_nhds] with w hw
    exact eulerDeriv_comp_four_mul_one_sub hH₀_an (hU_bounds w hw).1 (hU_bounds w hw).2.1
  have h2_ev : eulerDeriv (eulerDeriv (fun w ↦ H₀ (q w))) =ᶠ[𝓝 (0 : ℝ)]
      fun w ↦ -w / (1 - w) ^ 2 * H₁ (q w) + (1 - 2 * w) ^ 2 / (1 - w) ^ 2 * H₂ (q w) := by
    filter_upwards [h1_ev.eventually_nhds, hU_nhds] with w hw_eq hwU
    obtain ⟨hqw, hw1, _⟩ := hU_bounds w hwU
    have hw_eq' : eulerDeriv (fun u ↦ H₀ (q u)) =ᶠ[𝓝 w]
        fun u ↦ (1 - 2 * u) / (1 - u) * H₁ (q u) := hw_eq
    have hd_mu : HasDerivAt (fun u : ℝ ↦ (1 - 2 * u) / (1 - u)) (-1 / (1 - w) ^ 2) w :=
      ((((hasDerivAt_id w).const_mul 2).const_sub 1).div
        ((hasDerivAt_id w).const_sub 1) hw1).congr_deriv (by simp only [id_eq]; ring)
    have hd_H1 : DifferentiableAt ℝ (fun u ↦ H₁ (q u)) w :=
      (hH₁_an _ (abs_lt.mp hqw)).differentiableAt.comp w (by dsimp only [q]; fun_prop)
    have hθ_H1 : eulerDeriv (fun u ↦ H₁ (q u)) w = (1 - 2 * w) / (1 - w) * H₂ (q w) :=
      eulerDeriv_comp_four_mul_one_sub hH₁_an hqw hw1
    rw [eulerDeriv_apply, hw_eq'.deriv_eq, ← eulerDeriv_apply,
      eulerDeriv_mul hd_mu.differentiableAt hd_H1, eulerDeriv_apply, hd_mu.deriv, hθ_H1]
    field_simp [hw1]
  have h3_ev : eulerDeriv (eulerDeriv (eulerDeriv (fun w ↦ H₀ (q w)))) =ᶠ[𝓝 (0 : ℝ)]
      fun w ↦ -w * (1 + w) / (1 - w) ^ 3 * H₁ (q w) -
        3 * w * (1 - 2 * w) / (1 - w) ^ 3 * H₂ (q w) +
        (1 - 2 * w) ^ 3 / (1 - w) ^ 3 * H₃ (q w) := by
    filter_upwards [h2_ev.eventually_nhds, hU_nhds] with w hw_eq hwU
    obtain ⟨hqw, hw1, _⟩ := hU_bounds w hwU
    have hw_eq' : eulerDeriv (eulerDeriv (fun u ↦ H₀ (q u))) =ᶠ[𝓝 w]
        fun u ↦ (-u / (1 - u) ^ 2) * H₁ (q u) + ((1 - 2 * u) ^ 2 / (1 - u) ^ 2) * H₂ (q u) := hw_eq
    have hd_c1 : HasDerivAt (fun u : ℝ ↦ -u / (1 - u) ^ 2) (-(1 + w) / (1 - w) ^ 3) w :=
      ((hasDerivAt_id w).neg.div (((hasDerivAt_id w).const_sub 1).pow 2)
        (pow_ne_zero 2 hw1)).congr_deriv
        (by simp only [id_eq, Pi.neg_apply, Pi.pow_apply]; field_simp [hw1]; ring)
    have hd_c2 : HasDerivAt (fun u : ℝ ↦ (1 - 2 * u) ^ 2 / (1 - u) ^ 2)
        (-2 * (1 - 2 * w) / (1 - w) ^ 3) w :=
      (((((hasDerivAt_id w).const_mul 2).const_sub 1).pow 2).div
        (((hasDerivAt_id w).const_sub 1).pow 2) (pow_ne_zero 2 hw1)).congr_deriv
        (by simp only [id_eq, Pi.pow_apply]; field_simp [hw1]; ring)
    have hd_H1 : DifferentiableAt ℝ (fun u ↦ H₁ (q u)) w :=
      (hH₁_an _ (abs_lt.mp hqw)).differentiableAt.comp w (by dsimp only [q]; fun_prop)
    have hd_H2 : DifferentiableAt ℝ (fun u ↦ H₂ (q u)) w :=
      (hH₂_an _ (abs_lt.mp hqw)).differentiableAt.comp w (by dsimp only [q]; fun_prop)
    have hd_t1 : DifferentiableAt ℝ (fun u ↦ (-u / (1 - u) ^ 2) * H₁ (q u)) w :=
      hd_c1.differentiableAt.mul hd_H1
    have hd_t2 : DifferentiableAt ℝ (fun u ↦ ((1 - 2 * u) ^ 2 / (1 - u) ^ 2) * H₂ (q u)) w :=
      hd_c2.differentiableAt.mul hd_H2
    have hθ_H1 : eulerDeriv (fun u ↦ H₁ (q u)) w = (1 - 2 * w) / (1 - w) * H₂ (q w) :=
      eulerDeriv_comp_four_mul_one_sub hH₁_an hqw hw1
    have hθ_H2 : eulerDeriv (fun u ↦ H₂ (q u)) w = (1 - 2 * w) / (1 - w) * H₃ (q w) :=
      eulerDeriv_comp_four_mul_one_sub hH₂_an hqw hw1
    rw [eulerDeriv_apply, hw_eq'.deriv_eq, ← eulerDeriv_apply, eulerDeriv_add hd_t1 hd_t2,
      eulerDeriv_mul hd_c1.differentiableAt hd_H1, eulerDeriv_mul hd_c2.differentiableAt hd_H2,
      hθ_H1, hθ_H2, eulerDeriv_apply, hd_c1.deriv, eulerDeriv_apply, hd_c2.deriv]
    field_simp [hw1]; ring
  filter_upwards [h1_ev, h2_ev, h3_ev, hU_nhds] with x h1x h2x h3x hxU
  obtain ⟨hqx, hx1, _⟩ := hU_bounds x hxU
  have hode_z := centralBinomCubeSeries_euler_ode_three hqx
  rw [show 1 - q x = (1 - 2 * x) ^ 2 by dsimp only [q]; ring] at hode_z
  have hH3 : (1 - 2 * x) ^ 3 / (1 - x) ^ 3 * H₃ (q x) =
      (1 - 2 * x) * q x * ((3 / 2 : ℝ) * H₂ (q x) + (3 / 4 : ℝ) * H₁ (q x) +
        (1 / 8 : ℝ) * H₀ (q x)) / (1 - x) ^ 3 := by
    rw [div_mul_eq_mul_div]
    exact congrArg (· / (1 - x) ^ 3) (by linear_combination (1 - 2 * x) * hode_z)
  rw [h3x, h2x, h1x, hH3]; dsimp only [q]; field_simp [hx1]; ring

private lemma hypergeometric_half_euler_ode_two {x : ℝ} (hx : |x| < 1) :
    eulerDeriv (eulerDeriv (ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1)) x =
      x / (1 - x) * (eulerDeriv (ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1) x +
        (1 / 4 : ℝ) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x) := by
  let y : ℝ → ℝ := ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1
  have hy_an := TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (1 / 2 : ℝ) (1 / 2) 1
  have hx_ball : x ∈ Metric.ball (0 : ℝ) 1 := by
    simpa [Metric.mem_ball, Real.dist_0_eq_abs] using hx
  have hθ2 : eulerDeriv (eulerDeriv y) x = x * deriv y x + x ^ 2 * deriv (deriv y) x := by
    have hd : HasDerivAt (fun w : ℝ ↦ w * deriv y w) (1 * deriv y x + x * deriv (deriv y) x) x :=
      (hasDerivAt_id x).mul (hy_an x hx_ball).deriv.differentiableAt.hasDerivAt
    rw [eulerDeriv_apply, funext (eulerDeriv_apply y), hd.deriv]; ring
  have hc : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hgauss := ordinaryHypergeometric_ode (1 / 2 : ℝ) (1 / 2) hc
    (z := x) (by simpa [Real.norm_eq_abs] using hx)
  have hx1 : 1 - x ≠ 0 := by linarith [(abs_lt.mp hx).2]
  dsimp only [y] at hθ2 ⊢
  rw [hθ2, eulerDeriv_apply, div_mul_eq_mul_div, eq_div_iff hx1]
  linear_combination x * hgauss

private lemma clausen_rhs_euler_ode_three :
    ∀ᶠ x in 𝓝 (0 : ℝ),
      eulerDeriv (eulerDeriv (eulerDeriv
        (fun w ↦ ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 w ^ 2))) x =
      x * ((3 / (1 - x)) * eulerDeriv (eulerDeriv
            (fun w ↦ ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 w ^ 2)) x +
        ((2 - 3 * x) / (1 - x) ^ 2) * eulerDeriv
            (fun w ↦ ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 w ^ 2) x +
        ((1 / 2 - x) / (1 - x) ^ 2) *
          (ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x ^ 2)) := by
  let y : ℝ → ℝ := ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1
  let v : ℝ → ℝ := eulerDeriv y
  have hy_an := TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (1 / 2 : ℝ) (1 / 2) 1
  have hv_an : AnalyticOnNhd ℝ v (Metric.ball 0 1) := fun w hw ↦ analyticAt_eulerDeriv (hy_an w hw)
  have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
  have h1_ev : eulerDeriv (fun w ↦ y w ^ 2) =ᶠ[𝓝 (0 : ℝ)] fun w ↦ 2 * y w * v w := by
    filter_upwards [hball] with w hw; exact eulerDeriv_sq (hy_an w hw).differentiableAt
  have h2_ev : eulerDeriv (eulerDeriv (fun w ↦ y w ^ 2)) =ᶠ[𝓝 (0 : ℝ)]
      fun w ↦ 2 * v w ^ 2 + 2 * w / (1 - w) * (y w * v w) + w / (2 * (1 - w)) * y w ^ 2 := by
    filter_upwards [h1_ev.eventually_nhds, hball] with w hw_eq hw
    have hw_abs : |w| < 1 := by simpa [Metric.mem_ball, Real.dist_0_eq_abs] using hw
    have hw1 : 1 - w ≠ 0 := by linarith [(abs_lt.mp hw_abs).2]
    have hw_eq' : eulerDeriv (fun u ↦ y u ^ 2) =ᶠ[𝓝 w] fun u ↦ (2 * y u) * v u := hw_eq
    have hyw := (hy_an w hw).differentiableAt; have hvw := (hv_an w hw).differentiableAt
    have hd_2y : DifferentiableAt ℝ (fun u ↦ 2 * y u) w := hyw.const_mul 2
    have hv_ode : eulerDeriv v w = w / (1 - w) * (v w + (1 / 4 : ℝ) * y w) :=
      hypergeometric_half_euler_ode_two hw_abs
    have hy_def : eulerDeriv y w = v w := rfl
    rw [eulerDeriv_apply, hw_eq'.deriv_eq, ← eulerDeriv_apply,
      eulerDeriv_mul hd_2y hvw, eulerDeriv_const_mul 2 hyw, hy_def, hv_ode]
    field_simp [hw1]; ring
  have h3_ev : eulerDeriv (eulerDeriv (eulerDeriv (fun w ↦ y w ^ 2))) =ᶠ[𝓝 (0 : ℝ)]
      fun w ↦ 6 * w / (1 - w) * v w ^ 2 + 4 * w / (1 - w) ^ 2 * (y w * v w) +
        w * (1 + w) / (2 * (1 - w) ^ 2) * y w ^ 2 := by
    filter_upwards [h2_ev.eventually_nhds, hball] with w hw_eq hw
    have hw_abs : |w| < 1 := by simpa [Metric.mem_ball, Real.dist_0_eq_abs] using hw
    have hw1 : 1 - w ≠ 0 := by linarith [(abs_lt.mp hw_abs).2]
    have hw_eq' : eulerDeriv (eulerDeriv (fun u ↦ y u ^ 2)) =ᶠ[𝓝 w]
        fun u ↦ (2 * v u ^ 2 + (2 * u / (1 - u)) * (y u * v u)) +
          (u / (2 * (1 - u))) * y u ^ 2 := hw_eq
    have hyw := (hy_an w hw).differentiableAt; have hvw := (hv_an w hw).differentiableAt
    have hd_r1 : HasDerivAt (fun u : ℝ ↦ 2 * u / (1 - u)) (2 / (1 - w) ^ 2) w :=
      (((hasDerivAt_id w).const_mul 2).div ((hasDerivAt_id w).const_sub 1) hw1).congr_deriv
        (by simp only [id_eq]; ring)
    have hd_r2 : HasDerivAt (fun u : ℝ ↦ u / (2 * (1 - u))) (1 / (2 * (1 - w) ^ 2)) w :=
      ((hasDerivAt_id w).div (((hasDerivAt_id w).const_sub 1).const_mul 2)
        (mul_ne_zero two_ne_zero hw1)).congr_deriv
        (by simp only [id_eq]; field_simp [hw1]; ring)
    have hd_v2 : DifferentiableAt ℝ (fun u ↦ v u ^ 2) w := hvw.pow 2
    have hd_2v2 : DifferentiableAt ℝ (fun u ↦ 2 * v u ^ 2) w := hd_v2.const_mul 2
    have hd_yv : DifferentiableAt ℝ (fun u ↦ y u * v u) w := hyw.mul hvw
    have hd_t2 : DifferentiableAt ℝ (fun u ↦ (2 * u / (1 - u)) * (y u * v u)) w :=
      hd_r1.differentiableAt.mul hd_yv
    have hd_t12 : DifferentiableAt ℝ (fun u ↦ 2 * v u ^ 2 + (2 * u / (1 - u)) * (y u * v u)) w :=
      hd_2v2.add hd_t2
    have hd_y2 : DifferentiableAt ℝ (fun u ↦ y u ^ 2) w := hyw.pow 2
    have hd_t3 : DifferentiableAt ℝ (fun u ↦ (u / (2 * (1 - u))) * y u ^ 2) w :=
      hd_r2.differentiableAt.mul hd_y2
    have hy_def : eulerDeriv y w = v w := rfl
    have hv_ode : eulerDeriv v w = w / (1 - w) * (v w + (1 / 4 : ℝ) * y w) :=
      hypergeometric_half_euler_ode_two hw_abs
    rw [eulerDeriv_apply, hw_eq'.deriv_eq, ← eulerDeriv_apply,
      eulerDeriv_add hd_t12 hd_t3, eulerDeriv_add hd_2v2 hd_t2,
      eulerDeriv_const_mul 2 hd_v2, eulerDeriv_sq hvw,
      eulerDeriv_mul hd_r1.differentiableAt hd_yv, eulerDeriv_mul hyw hvw,
      eulerDeriv_mul hd_r2.differentiableAt hd_y2, eulerDeriv_sq hyw,
      hy_def, hv_ode, eulerDeriv_apply, hd_r1.deriv, eulerDeriv_apply, hd_r2.deriv]
    field_simp [hw1]; ring
  filter_upwards [h1_ev, h2_ev, h3_ev, hball] with x h1x h2x h3x hx
  have hx_abs : |x| < 1 := by simpa [Metric.mem_ball, Real.dist_0_eq_abs] using hx
  have hx1 : 1 - x ≠ 0 := by linarith [(abs_lt.mp hx_abs).2]
  rw [h3x, h2x, h1x]; field_simp [hx1]; ring

/-- **Clausen's hypergeometric square formula**: for every
$x \in (\frac{1 - \sqrt{2}}{2}, \frac{1}{2})$,
$H(4x(1 - x)) = {}_2F_1(\frac{1}{2}, \frac{1}{2}; 1; x)^2$. -/
theorem centralBinomCubeSeries_four_mul_one_sub {x : ℝ} (hx_lo : (1 - √2) / 2 < x)
    (hx_hi : x < 1 / 2) :
    centralBinomCubeSeries (4 * x * (1 - x)) =
      ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x ^ 2 := by
  have hL : (1 - √2) / 2 < 0 := by linarith [one_lt_sqrt_two]
  have hR : (0 : ℝ) < 1 / 2 := by norm_num
  have hf_an : AnalyticOnNhd ℝ (fun w ↦ centralBinomCubeSeries (4 * w * (1 - w)))
      (Set.Ioo ((1 - √2) / 2) (1 / 2)) := fun w ⟨hw_lo, hw_hi⟩ ↦
    (analyticOnNhd_centralBinomCubeSeries _
      (abs_lt.mp (abs_four_mul_one_sub_lt_one hw_lo hw_hi))).comp
      (f := fun u : ℝ ↦ 4 * u * (1 - u)) (by fun_prop)
  have hg_an : AnalyticOnNhd ℝ (fun w ↦ ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 w ^ 2)
      (Set.Ioo ((1 - √2) / 2) (1 / 2)) := fun w ⟨hw_lo, hw_hi⟩ ↦
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (1 / 2 : ℝ) (1 / 2) 1 w
      (by simpa [Metric.mem_ball, Real.dist_0_eq_abs] using
        abs_lt_one_of_mem_clausen_interval hw_lo hw_hi)).pow 2
  have ha₂ : AnalyticAt ℝ (fun w : ℝ ↦ 3 / (1 - w)) 0 :=
    analyticAt_const.div (analyticAt_const.sub analyticAt_id) (by norm_num)
  have ha₁ : AnalyticAt ℝ (fun w : ℝ ↦ (2 - 3 * w) / (1 - w) ^ 2) 0 :=
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).div
      ((analyticAt_const.sub analyticAt_id).pow 2) (by norm_num)
  have ha₀ : AnalyticAt ℝ (fun w : ℝ ↦ (1 / 2 - w) / (1 - w) ^ 2) 0 :=
    (analyticAt_const.sub analyticAt_id).div
      ((analyticAt_const.sub analyticAt_id).pow 2) (by norm_num)
  exact eqOn_of_euler_ode_three hL hR hf_an hg_an ha₂ ha₁ ha₀ (by simp)
    clausen_lhs_euler_ode_three clausen_rhs_euler_ode_three ⟨hx_lo, hx_hi⟩

/-- **Complete elliptic integral evaluation of $H(4k^2(1 - k^2))$**: for $0 \le k$ with
$k^2 < \frac{1}{2}$, $H(4k^2(1 - k^2)) = (\frac{2}{\pi} K(k))^2$. -/
theorem centralBinomCubeSeries_four_sq_one_sub_sq_eq_legendreK {k : ℝ} (hk0 : 0 ≤ k)
    (hk : k ^ 2 < 1 / 2) :
    centralBinomCubeSeries (4 * k ^ 2 * (1 - k ^ 2)) =
      (2 / Real.pi * TauCeti.Real.legendreK k) ^ 2 := by
  have hk2_lo : (1 - √2) / 2 < k ^ 2 :=
    lt_of_lt_of_le (by linarith [one_lt_sqrt_two]) (pow_nonneg hk0 2)
  rw [centralBinomCubeSeries_four_mul_one_sub hk2_lo hk,
    TauCeti.Real.legendreK_eq_ordinaryHypergeometric (by linarith : k ^ 2 < 1)]
  field_simp [Real.pi_ne_zero]

/-- **Complete elliptic integral evaluation of $(\theta H)(4k^2(1 - k^2))$**: for $0 < k$ with
$k^2 < \frac{1}{2}$,
$(\theta H)(4k^2(1 - k^2)) = \frac{4}{\pi^2(1 - 2k^2)}(K(k)E(k) - (1 - k^2)K(k)^2)$. -/
theorem eulerDeriv_centralBinomCubeSeries_four_sq_one_sub_sq_eq_legendre {k : ℝ}
    (hk0 : 0 < k) (hk : k ^ 2 < 1 / 2) :
    eulerDeriv centralBinomCubeSeries (4 * k ^ 2 * (1 - k ^ 2)) =
      4 / (Real.pi ^ 2 * (1 - 2 * k ^ 2)) *
        (TauCeti.Real.legendreK k * TauCeti.Real.legendreEc k -
          (1 - k ^ 2) * TauCeti.Real.legendreK k ^ 2) := by
  have hk1 : k ^ 2 < 1 := by linarith
  have hqk : |4 * k ^ 2 * (1 - k ^ 2)| < 1 :=
    abs_four_mul_one_sub_lt_one (by linarith [one_lt_sqrt_two, sq_nonneg k]) hk
  have hH_diff : DifferentiableAt ℝ centralBinomCubeSeries (4 * k ^ 2 * (1 - k ^ 2)) :=
    (analyticOnNhd_centralBinomCubeSeries _ (abs_lt.mp hqk)).differentiableAt
  have hψ : HasDerivAt (fun u : ℝ ↦ 4 * u ^ 2 * (1 - u ^ 2)) (8 * k * (1 - 2 * k ^ 2)) k :=
    (((hasDerivAt_pow 2 k).const_mul 4).mul ((hasDerivAt_pow 2 k).const_sub 1)).congr_deriv
      (by ring)
  have hleft : HasDerivAt (centralBinomCubeSeries ∘ fun u : ℝ ↦ 4 * u ^ 2 * (1 - u ^ 2))
      (deriv centralBinomCubeSeries (4 * k ^ 2 * (1 - k ^ 2)) * (8 * k * (1 - 2 * k ^ 2))) k :=
    hH_diff.hasDerivAt.comp k hψ
  have hright : HasDerivAt (fun u : ℝ ↦ (2 / Real.pi * TauCeti.Real.legendreK u) ^ 2)
      (2 * (2 / Real.pi * TauCeti.Real.legendreK k) *
        (2 / Real.pi * ((TauCeti.Real.legendreEc k - (1 - k ^ 2) * TauCeti.Real.legendreK k) /
          (k * (1 - k ^ 2))))) k :=
    (((TauCeti.Real.hasDerivAt_legendreK hk1).const_mul (2 / Real.pi)).pow 2).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
  have hev : (centralBinomCubeSeries ∘ fun u : ℝ ↦ 4 * u ^ 2 * (1 - u ^ 2)) =ᶠ[𝓝 k]
      fun u : ℝ ↦ (2 / Real.pi * TauCeti.Real.legendreK u) ^ 2 := by
    have hopen : IsOpen {u : ℝ | 0 < u ∧ u ^ 2 < 1 / 2} :=
      (isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt (continuous_pow 2) continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hk0, hk⟩] with u hu
    exact centralBinomCubeSeries_four_sq_one_sub_sq_eq_legendreK hu.1.le hu.2
  have hderiv_eq := hleft.unique (hright.congr_of_eventuallyEq hev)
  have hk_ne : k ≠ 0 := hk0.ne'; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1k2_ne : 1 - k ^ 2 ≠ 0 := by linarith
  have h12k2_ne : 1 - 2 * k ^ 2 ≠ 0 := by linarith
  have hclear : deriv centralBinomCubeSeries (4 * k ^ 2 * (1 - k ^ 2)) *
      (8 * k ^ 2 * (1 - k ^ 2) * (1 - 2 * k ^ 2) * Real.pi ^ 2) =
      8 * TauCeti.Real.legendreK k *
        (TauCeti.Real.legendreEc k - (1 - k ^ 2) * TauCeti.Real.legendreK k) := by
    have hmul := congrArg (fun t ↦ t * (k * (1 - k ^ 2) * Real.pi ^ 2)) hderiv_eq
    field_simp [hk_ne, h1k2_ne, hpi] at hmul; linear_combination hmul
  rw [eulerDeriv_apply, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (pow_ne_zero 2 hpi) h12k2_ne)]
  linear_combination hclear / 2

/-- **Sharpness of the threshold $k^2 < \frac{1}{2}$**: for every modulus $k$ with
$\frac{1}{2} < k^2 < 1$, $H(4k^2(1 - k^2))$ equals $(\frac{2}{\pi} K(\sqrt{1 - k^2}))^2$ and is
strictly smaller than $(\frac{2}{\pi} K(k))^2$. -/
theorem centralBinomCubeSeries_four_sq_one_sub_sq_lt_legendreK {k : ℝ}
    (hk_lo : 1 / 2 < k ^ 2) (hk_hi : k ^ 2 < 1) :
    centralBinomCubeSeries (4 * k ^ 2 * (1 - k ^ 2)) <
      (2 / Real.pi * TauCeti.Real.legendreK k) ^ 2 := by
  set k' : ℝ := √(1 - k ^ 2)
  have hk'_sq : k' ^ 2 = 1 - k ^ 2 := sq_sqrt (by linarith)
  rw [show 4 * k ^ 2 * (1 - k ^ 2) = 4 * k' ^ 2 * (1 - k' ^ 2) by rw [hk'_sq]; ring,
    centralBinomCubeSeries_four_sq_one_sub_sq_eq_legendreK (sqrt_nonneg _) (by linarith)]
  have hK_lt := TauCeti.Real.legendreK_lt_of_sq_lt (k := k') (l := k) (by linarith) hk_hi
  have hK'_pos : 0 < TauCeti.Real.legendreK k' :=
    lt_of_lt_of_le (half_pos Real.pi_pos)
      (TauCeti.Real.pi_div_two_le_legendreK (by linarith : k' ^ 2 < 1))
  have h2pi_pos : 0 < 2 / Real.pi := div_pos zero_lt_two Real.pi_pos
  exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hK_lt h2pi_pos)
    (mul_pos h2pi_pos hK'_pos).le two_ne_zero

/-- Concrete sharpness counterexample at $k = \frac{\sqrt{3}}{2}$ (where $k^2 = \frac{3}{4} >
\frac{1}{2}$ and $4k^2(1 - k^2) = \frac{3}{4}$):
$H(4k^2(1 - k^2)) \neq (\frac{2}{\pi} K(k))^2$. -/
theorem centralBinomCubeSeries_four_sq_one_sub_sq_ne_legendreK_sqrt_three_div_two :
    centralBinomCubeSeries (4 * (√3 / 2) ^ 2 * (1 - (√3 / 2) ^ 2)) ≠
      (2 / Real.pi * TauCeti.Real.legendreK (√3 / 2)) ^ 2 := by
  have hsq : (√3 / 2 : ℝ) ^ 2 = 3 / 4 := by
    rw [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  exact (centralBinomCubeSeries_four_sq_one_sub_sq_lt_legendreK
    (by rw [hsq]; norm_num) (by rw [hsq]; norm_num)).ne

end PaperLib.EllipticIntegral
