/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.InverseHill
public import Mathlib.Analysis.Calculus.Taylor

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Removable-Singularity Regularity for Inverse Hill Potentials

This module proves removable-singularity regularity across simple zeros for the regularized inverse
Hill potential `ODE.regularizedInverseHillPotential θ`: when `θ` is `C³` at `τ₀` and every zero of
`θ` at `τ₀` has slope `deriv θ τ₀ = ±2`, `ODE.regularizedInverseHillPotential θ` is continuous at
`τ₀`, and when `θ` is `C⁴` at `τ₀` with `θ τ₀ = 0` and `deriv θ τ₀ = ±2`, it is differentiable at
`τ₀` with derivative `(-(θ'(τ₀) θ^(4)(τ₀)) + θ''(τ₀) θ'''(τ₀)) / 24`.

## Main declarations

* `ODE.tendsto_inverseHillPotential_of_eq_zero`: `C³` removable-singularity limit across a simple
  zero `θ τ₀ = 0` with `deriv θ τ₀ = ±2`.
* `ODE.continuousAt_regularizedInverseHillPotential`: `C³` continuity of
  `ODE.regularizedInverseHillPotential θ` at `τ₀`.
* `ODE.hasDerivAt_regularizedInverseHillPotential_of_eq_zero`: exact derivative of
  `ODE.regularizedInverseHillPotential θ` at a simple zero for `C⁴` trajectories.
* `ODE.differentiableAt_regularizedInverseHillPotential`: `C⁴` differentiability of
  `ODE.regularizedInverseHillPotential θ` at `τ₀`.

## References

* Bogdan Mielnik, Jesús Fuentes, *Conceptual Problems in Quantum Squeezing*, arXiv:2406.06529
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Set Filter
open scoped Topology ContDiff

namespace ODE

private theorem contDiffAt_deriv_of_succ {m : ℕ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ (m + 1) f x₀) : ContDiffAt ℝ m (deriv f) x₀ := by
  rw [show deriv f = fun x ↦ fderiv ℝ f x 1 from by ext x; simp]
  exact (hf.fderiv_right (le_refl _)).clm_apply contDiffAt_const

private theorem contDiffAt_iteratedDeriv (n : ℕ) {k m : ℕ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ n f x₀) (hkm : k + m ≤ n) :
    ContDiffAt ℝ m (iteratedDeriv k f) x₀ := by
  induction k generalizing m with
  | zero =>
    rw [iteratedDeriv_zero]
    exact hf.of_le (by exact_mod_cast Nat.le_trans (Nat.le_add_left m 0) hkm)
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact contDiffAt_deriv_of_succ (ih (m := m + 1) (by omega))

private theorem continuousAt_iteratedDeriv_of_le (n : ℕ) {k : ℕ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ n f x₀) (hkn : k ≤ n) : ContinuousAt (iteratedDeriv k f) x₀ :=
  (contDiffAt_iteratedDeriv n hf (m := 0) (by omega)).continuousAt

private theorem inverseHillPotential_eq_quot_of_ne {θ : ℝ → ℝ} {t : ℝ} (ht : θ t ≠ 0) :
    inverseHillPotential θ t =
      (-2 * θ t * iteratedDeriv 2 θ t + deriv θ t ^ 2 - 4) / (4 * θ t ^ 2) := by
  rw [inverseHillPotential_def]; field_simp; ring

private theorem isLittleO_taylor_of_contDiffAt {k : ℕ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ k f x₀) :
    (fun x ↦ f x - ∑ j ∈ Finset.range (k + 1),
      ((Nat.factorial j : ℝ)⁻¹ * (x - x₀) ^ j) * iteratedDeriv j f x₀) =o[𝓝 x₀]
      fun x ↦ (x - x₀) ^ k := by
  obtain ⟨u, hu_cd, hu_open, hx₀u⟩ := eventually_nhds_iff.1 (hf.eventually (by simp))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hu_open x₀ hx₀u
  have htay := taylor_isLittleO (convex_ball x₀ r) (Metric.mem_ball_self hr)
    ((hu_open.contDiffOn_iff.2 hu_cd).mono hball)
  rw [nhdsWithin_eq_nhds.2 (Metric.ball_mem_nhds x₀ hr)] at htay
  refine htay.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [taylor_within_apply]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv (Metric.isOpen_ball).uniqueDiffOn
    (hf.of_le (by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
    (Metric.mem_ball_self hr)]

private theorem isLittleO_taylor_one {f : ℝ → ℝ} {x₀ : ℝ} (hf : ContDiffAt ℝ 1 f x₀) :
    (fun x ↦ f x - (f x₀ + deriv f x₀ * (x - x₀))) =o[𝓝 x₀] fun x ↦ (x - x₀) ^ 1 :=
  (isLittleO_taylor_of_contDiffAt hf).congr'
    (Eventually.of_forall fun x ↦ by simp [Finset.sum_range_succ]; ring) EventuallyEq.rfl

private theorem isLittleO_taylor_two {f : ℝ → ℝ} {x₀ : ℝ} (hf : ContDiffAt ℝ 2 f x₀) :
    (fun x ↦ f x - (f x₀ + deriv f x₀ * (x - x₀) +
      iteratedDeriv 2 f x₀ / 2 * (x - x₀) ^ 2)) =o[𝓝 x₀] fun x ↦ (x - x₀) ^ 2 :=
  (isLittleO_taylor_of_contDiffAt hf).congr'
    (Eventually.of_forall fun x ↦ by simp [Finset.sum_range_succ, Nat.factorial]; ring)
    EventuallyEq.rfl

private theorem isLittleO_taylor_three {f : ℝ → ℝ} {x₀ : ℝ} (hf : ContDiffAt ℝ 3 f x₀) :
    (fun x ↦ f x - (f x₀ + deriv f x₀ * (x - x₀) +
      iteratedDeriv 2 f x₀ / 2 * (x - x₀) ^ 2 +
      iteratedDeriv 3 f x₀ / 6 * (x - x₀) ^ 3)) =o[𝓝 x₀] fun x ↦ (x - x₀) ^ 3 :=
  (isLittleO_taylor_of_contDiffAt hf).congr'
    (Eventually.of_forall fun x ↦ by simp [Finset.sum_range_succ, Nat.factorial]; ring)
    EventuallyEq.rfl

private theorem isBigO_sub_pow_of_le (x₀ : ℝ) {m k : ℕ} (hkm : k ≤ m) :
    (fun x : ℝ ↦ (x - x₀) ^ m) =O[𝓝 x₀] fun x ↦ (x - x₀) ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  have h1 : (fun x : ℝ ↦ (x - x₀) ^ d) =O[𝓝 x₀] (1 : ℝ → ℝ) :=
    ((continuous_id.sub continuous_const).pow d).continuousAt.isBigO_one ℝ
  simpa [pow_add, mul_comm] using
    (Asymptotics.isBigO_refl (fun x : ℝ ↦ (x - x₀) ^ k) (𝓝 x₀)).mul h1

private theorem isLittleO_mul_pow_add {f : ℝ → ℝ} {x₀ : ℝ} {k m n : ℕ}
    (hf : f =o[𝓝 x₀] fun x ↦ (x - x₀) ^ k) (hn : n ≤ m + k) :
    (fun x ↦ (x - x₀) ^ m * f x) =o[𝓝 x₀] fun x ↦ (x - x₀) ^ n := by
  have h1 : (fun x ↦ (x - x₀) ^ m * f x) =o[𝓝 x₀] fun x ↦ (x - x₀) ^ (m + k) := by
    simpa [pow_add] using
      (Asymptotics.isBigO_refl (fun x : ℝ ↦ (x - x₀) ^ m) (𝓝 x₀)).mul_isLittleO hf
  exact h1.trans_isBigO (isBigO_sub_pow_of_le x₀ hn)

private theorem isLittleO_mul_isLittleO_le {f g : ℝ → ℝ} {x₀ : ℝ} {k m n : ℕ}
    (hf : f =o[𝓝 x₀] fun x ↦ (x - x₀) ^ k) (hg : g =o[𝓝 x₀] fun x ↦ (x - x₀) ^ m)
    (hn : n ≤ k + m) :
    (fun x ↦ f x * g x) =o[𝓝 x₀] fun x ↦ (x - x₀) ^ n := by
  have h1 : (fun x ↦ f x * g x) =o[𝓝 x₀] fun x ↦ (x - x₀) ^ (k + m) := by
    simpa [pow_add] using hf.mul hg
  exact h1.trans_isBigO (isBigO_sub_pow_of_le x₀ hn)

private theorem tendsto_div_sub_of_hasDerivAt {θ : ℝ → ℝ} {τ₀ : ℝ}
    (hθ : DifferentiableAt ℝ θ τ₀) :
    Tendsto (fun t ↦ (θ t - θ τ₀) / (t - τ₀)) (𝓝[≠] τ₀) (𝓝 (deriv θ τ₀)) :=
  (hasDerivAt_iff_tendsto_slope.1 hθ.hasDerivAt).congr fun _ ↦ by rw [slope_def_field]

private theorem eventually_ne_zero_nhdsWithin_of_eq_zero {θ : ℝ → ℝ} {τ₀ : ℝ}
    (hθ : DifferentiableAt ℝ θ τ₀) (h0 : θ τ₀ = 0) (hd : deriv θ τ₀ ≠ 0) :
    ∀ᶠ t in 𝓝[≠] τ₀, θ t ≠ 0 := by
  have htend := tendsto_div_sub_of_hasDerivAt hθ
  simp only [h0, sub_zero] at htend
  filter_upwards [htend.eventually_ne hd, self_mem_nhdsWithin] with t hdiv _ hθt
  rw [hθt, zero_div] at hdiv; exact hdiv rfl

private theorem tendsto_div_pow_of_isLittleO {f : ℝ → ℝ} {τ₀ L : ℝ} {n : ℕ}
    (hf : (fun t ↦ f t - L * (t - τ₀) ^ n) =o[𝓝 τ₀] fun t ↦ (t - τ₀) ^ n) :
    Tendsto (fun t ↦ f t / (t - τ₀) ^ n) (𝓝[≠] τ₀) (𝓝 L) := by
  have h0 : Tendsto (fun t ↦ (f t - L * (t - τ₀) ^ n) / (t - τ₀) ^ n) (𝓝[≠] τ₀) (𝓝 0) :=
    (hf.mono nhdsWithin_le_nhds).tendsto_div_nhds_zero.congr'
      (Eventually.of_forall fun _ ↦ by simp)
  have h1 :
      Tendsto (fun t ↦ (f t - L * (t - τ₀) ^ n) / (t - τ₀) ^ n + L) (𝓝[≠] τ₀) (𝓝 L) := by
    simpa using h0.add tendsto_const_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hpow : (t - τ₀) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.2 ht)
  field_simp; ring

private theorem isLittleO_continuousAt_mul {f g φ : ℝ → ℝ} {τ₀ : ℝ}
    (hf : ContinuousAt f τ₀) (hg : g =o[𝓝 τ₀] φ) : (fun t ↦ f t * g t) =o[𝓝 τ₀] φ := by
  simpa only [one_mul] using (hf.isBigO_one ℝ).mul_isLittleO hg

private theorem isLittleO_pow_succ (τ₀ : ℝ) (n : ℕ) :
    (fun t : ℝ ↦ (t - τ₀) ^ (n + 1)) =o[𝓝 τ₀] fun t ↦ (t - τ₀) ^ n := by
  rw [Asymptotics.isLittleO_iff_tendsto' (Eventually.of_forall fun t ht ↦ by
    rw [pow_succ, ht, zero_mul])]
  have hlim : Tendsto (fun t : ℝ ↦ t - τ₀) (𝓝 τ₀) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 τ₀)).sub (tendsto_const_nhds (x := τ₀))
  refine hlim.congr' (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t - τ₀ = 0
  · simp [ht]
  · change t - τ₀ = (t - τ₀) ^ (n + 1) / (t - τ₀) ^ n
    rw [pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero n ht)]

private theorem tendsto_slope_sq_mul {θ : ℝ → ℝ} {τ₀ d₁ c : ℝ}
    (hθ : DifferentiableAt ℝ θ τ₀) (h0 : θ τ₀ = 0) (hd1 : deriv θ τ₀ = d₁) :
    Tendsto (fun t ↦ c * (θ t / (t - τ₀)) ^ 2) (𝓝[≠] τ₀) (𝓝 (c * d₁ ^ 2)) := by
  have hslope : Tendsto (fun t ↦ θ t / (t - τ₀)) (𝓝[≠] τ₀) (𝓝 d₁) := by
    simpa [h0, sub_zero, hd1] using tendsto_div_sub_of_hasDerivAt hθ
  exact tendsto_const_nhds.mul (hslope.pow 2)

/-- **Removable singularity limit across a simple zero (`C³`).** If `θ` is `C³` at `τ₀`,
`θ τ₀ = 0`, and `deriv θ τ₀ = 2 ∨ deriv θ τ₀ = -2`, then `inverseHillPotential θ t` converges to
`-(iteratedDeriv 3 θ τ₀) / (4 * deriv θ τ₀)` as `t → τ₀` (`t ≠ τ₀`). -/
theorem tendsto_inverseHillPotential_of_eq_zero {θ : ℝ → ℝ} {τ₀ : ℝ}
    (hθ : ContDiffAt ℝ 3 θ τ₀) (h0 : θ τ₀ = 0)
    (hslope : deriv θ τ₀ = 2 ∨ deriv θ τ₀ = -2) :
    Tendsto (inverseHillPotential θ) (𝓝[≠] τ₀)
      (𝓝 (-(iteratedDeriv 3 θ τ₀) / (4 * deriv θ τ₀))) := by
  set d₁ := deriv θ τ₀; set d₂ := iteratedDeriv 2 θ τ₀; set d₃ := iteratedDeriv 3 θ τ₀
  have hd1_sq : d₁ ^ 2 = 4 := by rcases hslope with h | h <;> rw [h] <;> norm_num
  have hd1_ne : d₁ ≠ 0 := by rcases hslope with h | h <;> rw [h] <;> norm_num
  have hcd1 : ContDiffAt ℝ (2 : ℕ) (deriv θ) τ₀ := by
    simpa only [iteratedDeriv_one] using contDiffAt_iteratedDeriv 3 hθ (k := 1) (m := 2) (by omega)
  have hcd2 := contDiffAt_iteratedDeriv 3 hθ (k := 2) (m := 1) (by omega)
  let p₀ : ℝ → ℝ := fun t ↦ d₁ * (t - τ₀) + d₂ / 2 * (t - τ₀) ^ 2
  let p₁ : ℝ → ℝ := fun t ↦ d₁ + d₂ * (t - τ₀) + d₃ / 2 * (t - τ₀) ^ 2
  let p₂ : ℝ → ℝ := fun t ↦ d₂ + d₃ * (t - τ₀)
  let r₀ : ℝ → ℝ := fun t ↦ θ t - p₀ t
  let r₁ : ℝ → ℝ := fun t ↦ deriv θ t - p₁ t
  let r₂ : ℝ → ℝ := fun t ↦ iteratedDeriv 2 θ t - p₂ t
  have h11 : deriv (deriv θ) τ₀ = d₂ := by simp [d₂, iteratedDeriv_succ]
  have h12 : iteratedDeriv 2 (deriv θ) τ₀ = d₃ := by
    simp [d₃, iteratedDeriv_succ]
  have hr₀ : r₀ =o[𝓝 τ₀] fun t ↦ (t - τ₀) ^ 2 := by
    simpa [r₀, p₀, h0, d₁, d₂] using isLittleO_taylor_two (hθ.of_le (by norm_num))
  have hr₁ : r₁ =o[𝓝 τ₀] fun t ↦ (t - τ₀) ^ 2 := by
    simpa [r₁, p₁, d₁, h11, h12] using isLittleO_taylor_two hcd1
  have hr₂ : r₂ =o[𝓝 τ₀] fun t ↦ (t - τ₀) ^ 1 := by
    simpa [r₂, p₂, d₂, d₃, ← iteratedDeriv_succ] using isLittleO_taylor_one hcd2
  have hp₁ : ContinuousAt p₁ τ₀ := by dsimp [p₁]; fun_prop
  have hp₂ : ContinuousAt p₂ τ₀ := by dsimp [p₂]; fun_prop
  have hr₁_cont : ContinuousAt r₁ τ₀ := hcd1.continuousAt.sub hp₁
  have hq₂ : ContinuousAt (fun t ↦ -2 * (d₁ + d₂ / 2 * (t - τ₀))) τ₀ := by fun_prop
  have hq₃ : ContinuousAt (fun t ↦ d₃ ^ 2 / 4 * (t - τ₀)) τ₀ := by fun_prop
  let N : ℝ → ℝ := fun t ↦ -2 * θ t * iteratedDeriv 2 θ t + deriv θ t ^ 2 - 4
  have hN_eq (t : ℝ) : N t - (-(d₁ * d₃)) * (t - τ₀) ^ 2 =
      (-2 * p₂ t) * r₀ t + (2 * p₁ t + r₁ t) * r₁ t +
      (-2 * (d₁ + d₂ / 2 * (t - τ₀))) * ((t - τ₀) ^ 1 * r₂ t) + (-2) * (r₀ t * r₂ t) +
      (d₃ ^ 2 / 4 * (t - τ₀)) * (t - τ₀) ^ 3 := by
    have hθ_eq : θ t = p₀ t + r₀ t := by dsimp [r₀]; ring
    have hθ'_eq : deriv θ t = p₁ t + r₁ t := by dsimp [r₁]; ring
    have hθ''_eq : iteratedDeriv 2 θ t = p₂ t + r₂ t := by dsimp [r₂]; ring
    dsimp [N]; rw [hθ_eq, hθ'_eq, hθ''_eq]; dsimp [p₀, p₁, p₂]
    rcases hslope with h | h <;> rw [h] <;> ring
  have hN_o : (fun t ↦ N t - (-(d₁ * d₃)) * (t - τ₀) ^ 2) =o[𝓝 τ₀] fun t ↦ (t - τ₀) ^ 2 := by
    simp_rw [hN_eq]
    exact ((((isLittleO_continuousAt_mul (continuousAt_const.mul hp₂) hr₀).add
      (isLittleO_continuousAt_mul ((continuousAt_const.mul hp₁).add hr₁_cont) hr₁)).add
      (isLittleO_continuousAt_mul hq₂ (isLittleO_mul_pow_add hr₂ (by omega)))).add
      ((isLittleO_mul_isLittleO_le hr₀ hr₂ (by omega)).const_mul_left (-2))).add
      (isLittleO_continuousAt_mul hq₃ (isLittleO_pow_succ τ₀ 2))
  have hquot := (tendsto_div_pow_of_isLittleO hN_o).div
    (tendsto_slope_sq_mul (hθ.differentiableAt (by simp)) h0 (c := 4) rfl)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd1_ne))
  rw [show -(d₁ * d₃) / (4 * d₁ ^ 2) = -d₃ / (4 * d₁) by field_simp] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ne_zero_nhdsWithin_of_eq_zero (hθ.differentiableAt (by simp))
    h0 hd1_ne, self_mem_nhdsWithin] with t hθt hne
  rw [inverseHillPotential_eq_quot_of_ne hθt]
  have hsub : t - τ₀ ≠ 0 := sub_ne_zero.2 hne
  dsimp [N]; field_simp

/-- **Continuity of the regularized inverse Hill potential (`C³`).** If `θ` is `C³` at `τ₀` and
every zero of `θ` at `τ₀` has slope `deriv θ τ₀ = 2 ∨ deriv θ τ₀ = -2`, then
`ODE.regularizedInverseHillPotential θ` is continuous at `τ₀`. -/
theorem continuousAt_regularizedInverseHillPotential {θ : ℝ → ℝ} {τ₀ : ℝ}
    (hθ : ContDiffAt ℝ 3 θ τ₀) (hslope : θ τ₀ = 0 → deriv θ τ₀ = 2 ∨ deriv θ τ₀ = -2) :
    ContinuousAt (regularizedInverseHillPotential θ) τ₀ := by
  by_cases h0 : θ τ₀ = 0
  · have hs := hslope h0
    have hd1_ne : deriv θ τ₀ ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
    have htend := tendsto_inverseHillPotential_of_eq_zero hθ h0 hs
    rw [← regularizedInverseHillPotential_of_eq_zero h0] at htend
    refine continuousWithinAt_compl_self.1 (htend.congr' ?_)
    filter_upwards [eventually_ne_zero_nhdsWithin_of_eq_zero (hθ.differentiableAt (by simp))
      h0 hd1_ne] with t hθt
    exact (regularizedInverseHillPotential_of_ne_zero hθt).symm
  · have hc0 := hθ.continuousAt
    have hc1 : ContinuousAt (deriv θ) τ₀ := by
      simpa using continuousAt_iteratedDeriv_of_le 3 hθ (k := 1) (by omega)
    have hc2 := continuousAt_iteratedDeriv_of_le 3 hθ (k := 2) (by omega)
    have hq_cont : ContinuousAt (inverseHillPotential θ) τ₀ := by
      rw [funext (inverseHillPotential_def θ)]
      exact (hc2.neg.div (continuousAt_const.mul hc0) (mul_ne_zero two_ne_zero h0)).add
        (((hc1.div_const 2).pow 2 |>.sub_const 1).div (hc0.pow 2) (pow_ne_zero 2 h0))
    exact hq_cont.congr
      ((hc0.eventually_ne h0).mono fun _ ht ↦ (regularizedInverseHillPotential_of_ne_zero ht).symm)

/-- **Exact derivative of the regularized inverse Hill potential at a simple zero (`C⁴`).** If
`θ` is `C⁴` at `τ₀`, `θ τ₀ = 0`, and `deriv θ τ₀ = 2 ∨ deriv θ τ₀ = -2`, then
`ODE.regularizedInverseHillPotential θ` has derivative
`(-(deriv θ τ₀ * iteratedDeriv 4 θ τ₀) + iteratedDeriv 2 θ τ₀ * iteratedDeriv 3 θ τ₀) / 24`
at `τ₀`. -/
theorem hasDerivAt_regularizedInverseHillPotential_of_eq_zero {θ : ℝ → ℝ} {τ₀ : ℝ}
    (hθ : ContDiffAt ℝ 4 θ τ₀) (h0 : θ τ₀ = 0)
    (hslope : deriv θ τ₀ = 2 ∨ deriv θ τ₀ = -2) :
    HasDerivAt (regularizedInverseHillPotential θ)
      ((-(deriv θ τ₀ * iteratedDeriv 4 θ τ₀) +
        iteratedDeriv 2 θ τ₀ * iteratedDeriv 3 θ τ₀) / 24) τ₀ := by
  set d₁ := deriv θ τ₀; set d₂ := iteratedDeriv 2 θ τ₀
  set d₃ := iteratedDeriv 3 θ τ₀; set d₄ := iteratedDeriv 4 θ τ₀
  have hd1_sq : d₁ ^ 2 = 4 := by rcases hslope with h | h <;> rw [h] <;> norm_num
  have hd1_ne : d₁ ≠ 0 := by rcases hslope with h | h <;> rw [h] <;> norm_num
  have hcd1 : ContDiffAt ℝ (3 : ℕ) (deriv θ) τ₀ := by
    simpa only [iteratedDeriv_one] using contDiffAt_iteratedDeriv 4 hθ (k := 1) (m := 3) (by omega)
  have hcd2 := contDiffAt_iteratedDeriv 4 hθ (k := 2) (m := 2) (by omega)
  let p₀ : ℝ → ℝ := fun t ↦ d₁ * (t - τ₀) + d₂ / 2 * (t - τ₀) ^ 2 + d₃ / 6 * (t - τ₀) ^ 3
  let p₁ : ℝ → ℝ := fun t ↦ d₁ + d₂ * (t - τ₀) + d₃ / 2 * (t - τ₀) ^ 2 + d₄ / 6 * (t - τ₀) ^ 3
  let p₂ : ℝ → ℝ := fun t ↦ d₂ + d₃ * (t - τ₀) + d₄ / 2 * (t - τ₀) ^ 2
  let r₀ : ℝ → ℝ := fun t ↦ θ t - p₀ t
  let r₁ : ℝ → ℝ := fun t ↦ deriv θ t - p₁ t
  let r₂ : ℝ → ℝ := fun t ↦ iteratedDeriv 2 θ t - p₂ t
  have h11 : deriv (deriv θ) τ₀ = d₂ := by simp [d₂, iteratedDeriv_succ]
  have h12 : iteratedDeriv 2 (deriv θ) τ₀ = d₃ := by
    simp [d₃, iteratedDeriv_succ]
  have h13 : iteratedDeriv 3 (deriv θ) τ₀ = d₄ := by
    simp [d₄, iteratedDeriv_succ]
  have h22 : iteratedDeriv 2 (iteratedDeriv 2 θ) τ₀ = d₄ := by
    simp [d₄, iteratedDeriv_succ]
  have hr₀ : r₀ =o[𝓝 τ₀] fun t ↦ (t - τ₀) ^ 3 := by
    simpa [r₀, p₀, h0, d₁, d₂, d₃] using isLittleO_taylor_three (hθ.of_le (by norm_num))
  have hr₁ : r₁ =o[𝓝 τ₀] fun t ↦ (t - τ₀) ^ 3 := by
    simpa [r₁, p₁, d₁, h11, h12, h13] using isLittleO_taylor_three hcd1
  have hr₂ : r₂ =o[𝓝 τ₀] fun t ↦ (t - τ₀) ^ 2 := by
    simpa [r₂, p₂, d₂, d₃, ← iteratedDeriv_succ, h22] using isLittleO_taylor_two hcd2
  have hp₀ : ContinuousAt p₀ τ₀ := by dsimp [p₀]; fun_prop
  have hp₁ : ContinuousAt p₁ τ₀ := by dsimp [p₁]; fun_prop
  have hp₂ : ContinuousAt p₂ τ₀ := by dsimp [p₂]; fun_prop
  have hr₀_cont : ContinuousAt r₀ τ₀ := hθ.continuousAt.sub hp₀
  have hr₁_cont : ContinuousAt r₁ τ₀ := hcd1.continuousAt.sub hp₁
  have hq₃ : ContinuousAt
      (fun t ↦ -2 * d₁ * (d₁ + d₂ / 2 * (t - τ₀) + d₃ / 6 * (t - τ₀) ^ 2)) τ₀ := by fun_prop
  have hq₄ : ContinuousAt (fun t ↦
      ((1 / 4 : ℝ) * d₁ * d₃ ^ 2 + (1 / 4 : ℝ) * d₂ ^ 2 * d₃ - (1 / 6 : ℝ) * d₁ * d₂ * d₄) +
      ((1 / 6 : ℝ) * d₂ * d₃ ^ 2) * (t - τ₀) +
      ((1 / 36 : ℝ) * d₃ ^ 3 + (1 / 36 : ℝ) * d₁ * d₄ ^ 2) * (t - τ₀) ^ 2) τ₀ := by fun_prop
  let M : ℝ → ℝ :=
    fun t ↦ d₁ * (-2 * θ t * iteratedDeriv 2 θ t + deriv θ t ^ 2 - 4) + d₃ * θ t ^ 2
  set Lnum := -(2 / 3 : ℝ) * d₁ ^ 2 * d₄ + (2 / 3 : ℝ) * d₁ * d₂ * d₃
  have hM_eq (t : ℝ) : M t - Lnum * (t - τ₀) ^ 3 =
      (-2 * d₁ * p₂ t + 2 * d₃ * p₀ t + d₃ * r₀ t) * r₀ t +
      (2 * d₁ * p₁ t + d₁ * r₁ t) * r₁ t +
      (-2 * d₁ * (d₁ + d₂ / 2 * (t - τ₀) + d₃ / 6 * (t - τ₀) ^ 2)) * ((t - τ₀) ^ 1 * r₂ t) +
      (-2 * d₁) * (r₀ t * r₂ t) +
      (((1 / 4 : ℝ) * d₁ * d₃ ^ 2 + (1 / 4 : ℝ) * d₂ ^ 2 * d₃ - (1 / 6 : ℝ) * d₁ * d₂ * d₄) +
        ((1 / 6 : ℝ) * d₂ * d₃ ^ 2) * (t - τ₀) +
        ((1 / 36 : ℝ) * d₃ ^ 3 + (1 / 36 : ℝ) * d₁ * d₄ ^ 2) * (t - τ₀) ^ 2) *
        (t - τ₀) ^ 4 := by
    have hθ_eq : θ t = p₀ t + r₀ t := by dsimp [r₀]; ring
    have hθ'_eq : deriv θ t = p₁ t + r₁ t := by dsimp [r₁]; ring
    have hθ''_eq : iteratedDeriv 2 θ t = p₂ t + r₂ t := by dsimp [r₂]; ring
    dsimp [M, Lnum]; rw [hθ_eq, hθ'_eq, hθ''_eq]; dsimp [p₀, p₁, p₂]
    rcases hslope with h | h <;> rw [h] <;> ring
  have hM_o : (fun t ↦ M t - Lnum * (t - τ₀) ^ 3) =o[𝓝 τ₀] fun t ↦ (t - τ₀) ^ 3 := by
    simp_rw [hM_eq]
    exact ((((isLittleO_continuousAt_mul
      (((continuousAt_const.mul hp₂).add (continuousAt_const.mul hp₀)).add
        (continuousAt_const.mul hr₀_cont)) hr₀).add
      (isLittleO_continuousAt_mul ((continuousAt_const.mul hp₁).add
        (continuousAt_const.mul hr₁_cont)) hr₁)).add
      (isLittleO_continuousAt_mul hq₃ (isLittleO_mul_pow_add hr₂ (by omega)))).add
      ((isLittleO_mul_isLittleO_le hr₀ hr₂ (by omega)).const_mul_left (-2 * d₁))).add
      (isLittleO_continuousAt_mul hq₄ (isLittleO_pow_succ τ₀ 3))
  have hden : Tendsto (fun t ↦ 4 * d₁ * (θ t / (t - τ₀)) ^ 2) (𝓝[≠] τ₀) (𝓝 (4 * d₁ ^ 3)) := by
    simpa [pow_succ, mul_assoc] using
      tendsto_slope_sq_mul (hθ.differentiableAt (by simp)) h0 (c := 4 * d₁)
        (rfl : deriv θ τ₀ = d₁)
  have hquot := (tendsto_div_pow_of_isLittleO hM_o).div hden
    (mul_ne_zero (by norm_num) (pow_ne_zero 3 hd1_ne))
  have hlim_eq : Lnum / (4 * d₁ ^ 3) = (-(d₁ * d₄) + d₂ * d₃) / 24 := by
    dsimp [Lnum]; have h4 : (24 : ℝ) = 6 * d₁ ^ 2 := by rw [hd1_sq]; norm_num
    rw [h4]; field_simp; ring
  rw [hlim_eq] at hquot; rw [hasDerivAt_iff_tendsto_slope]
  refine hquot.congr' ?_
  filter_upwards [eventually_ne_zero_nhdsWithin_of_eq_zero (hθ.differentiableAt (by simp))
    h0 hd1_ne, self_mem_nhdsWithin] with t hθt hne
  rw [slope_def_field, regularizedInverseHillPotential_of_ne_zero hθt,
    regularizedInverseHillPotential_of_eq_zero h0, inverseHillPotential_eq_quot_of_ne hθt]
  have hsub : t - τ₀ ≠ 0 := sub_ne_zero.2 hne; have hd_ne : deriv θ τ₀ ≠ 0 := hd1_ne
  dsimp [M, d₁, d₂, d₃]; field_simp; ring

/-- **Differentiability of the regularized inverse Hill potential (`C⁴`).** If `θ` is `C⁴` at
`τ₀` and every zero of `θ` at `τ₀` has slope `deriv θ τ₀ = 2 ∨ deriv θ τ₀ = -2`, then
`ODE.regularizedInverseHillPotential θ` is differentiable at `τ₀`. -/
theorem differentiableAt_regularizedInverseHillPotential {θ : ℝ → ℝ} {τ₀ : ℝ}
    (hθ : ContDiffAt ℝ 4 θ τ₀) (hslope : θ τ₀ = 0 → deriv θ τ₀ = 2 ∨ deriv θ τ₀ = -2) :
    DifferentiableAt ℝ (regularizedInverseHillPotential θ) τ₀ := by
  by_cases h0 : θ τ₀ = 0
  · exact (hasDerivAt_regularizedInverseHillPotential_of_eq_zero hθ h0 (hslope h0)).differentiableAt
  · have hd0 := hθ.differentiableAt (by simp)
    have hd1 : DifferentiableAt ℝ (deriv θ) τ₀ := by
      simpa using (contDiffAt_iteratedDeriv 4 hθ (k := 1) (m := 3)
        (by omega)).differentiableAt (by simp)
    have hd2 := (contDiffAt_iteratedDeriv 4 hθ (k := 2) (m := 2)
      (by omega)).differentiableAt (by simp)
    have hq_diff : DifferentiableAt ℝ (inverseHillPotential θ) τ₀ := by
      rw [funext (inverseHillPotential_def θ)]
      exact (hd2.neg.div (hd0.const_mul 2) (mul_ne_zero two_ne_zero h0)).add
        (((hd1.div_const 2).pow 2 |>.sub_const 1).div (hd0.pow 2) (pow_ne_zero 2 h0))
    exact hq_diff.congr_of_eventuallyEq
      ((hθ.continuousAt.eventually_ne h0).mono fun _ ht ↦
        regularizedInverseHillPotential_of_ne_zero ht)

end ODE

end
