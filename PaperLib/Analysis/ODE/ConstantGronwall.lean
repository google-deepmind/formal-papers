/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.ODE.Gronwall

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Constant-Rate Inner-Product Grönwall Inequalities and Exact Upper Envelopes

This module develops constant-rate differential Grönwall inequalities on real inner-product spaces
for arbitrary rate sign `α : ℝ` (dissipative `α < 0`, neutral `α = 0`, and expansive `α > 0`),
together with continuity, monotonicity, exponential upper envelopes, and negative-rate sharpness
witnesses for Mathlib's `gronwallBound`:

1. **Exact calculus, monotonicity, and exponential upper envelopes for `gronwallBound`**:
   `ODE.gronwallBound_eq_mul_exp_add`, `ODE.gronwallBound_zero_mul_ε`,
   `ODE.gronwallBound_continuous_δ`, `ODE.gronwallBound_continuous_δ_ε`,
   `ODE.gronwallBound_continuous_δ_ε_x`, `ODE.gronwallBound_mono_δ`,
   `ODE.gronwallBound_mono_ε`, `ODE.gronwallBound_nonneg`, `ODE.gronwallBound_mono_K`,
   `ODE.gronwallBound_le_exp_mul_add_of_nonneg`, `ODE.gronwallBound_le_exp_max_zero_mul_add`,
   `ODE.gronwallBound_le_exp_add_mul_of_nonpos`, `ODE.gronwallBound_le_add_mul_of_nonpos`.
2. **Constant-rate inner-product differential Grönwall bounds**:
   `ODE.norm_le_gronwallBound_of_inner_deriv_right_le` (proved without dividing by `‖u s‖` via
   `η`-regularization `W η s = √(‖u s‖ ^ 2 + η ^ 2)` and passing `η → 0⁺`), its `[0, T]` and
   `HasDerivAt` specializations (`ODE.norm_le_gronwallBound_of_inner_deriv_right_le_zero`,
   `ODE.norm_le_gronwallBound_of_inner_hasDerivAt_le`,
   `ODE.norm_le_gronwallBound_of_inner_hasDerivAt_Icc_le`,
   `ODE.norm_le_gronwallBound_of_inner_hasDerivAt_zero_le`), squared-norm differential bounds
   (`ODE.norm_sq_le_gronwallBound_of_inner_deriv_right_le`,
   `ODE.norm_sq_le_gronwallBound_of_inner_deriv_right_le_zero`,
   `ODE.norm_sq_le_gronwallBound_of_inner_hasDerivAt_le`), and combined exponential norm envelopes
   (`ODE.norm_le_exp_max_zero_mul_add_of_inner_deriv_right_le`,
   `ODE.norm_le_exp_mul_add_of_inner_deriv_right_le_of_nonneg`,
   `ODE.norm_le_exp_add_mul_of_inner_deriv_right_le_of_nonpos`,
   `ODE.norm_le_add_mul_of_inner_deriv_right_le_of_nonpos`).
3. **Exact saturation and negative-rate sharpness witnesses**:
   `ODE.exists_inner_deriv_gronwallBound_saturation`,
   `ODE.exp_mul_add_lt_gronwallBound_of_neg`,
   `ODE.exists_decaying_ode_violating_naive_exp_gronwall`,
   `ODE.exists_zero_trajectory_violating_inner_gronwall_of_neg_eps`.

## Main declarations

* `ODE.gronwallBound_continuous_δ`, `ODE.gronwallBound_continuous_δ_ε`: parameter continuity of
  `gronwallBound`.
* `ODE.gronwallBound_mono_δ`, `ODE.gronwallBound_mono_ε`, `ODE.gronwallBound_nonneg`,
  `ODE.gronwallBound_mono_K`: monotonicity and nonnegativity of `gronwallBound` across all rate
  signs.
* `ODE.gronwallBound_le_exp_mul_add_of_nonneg`, `ODE.gronwallBound_le_exp_max_zero_mul_add`,
  `ODE.gronwallBound_le_exp_add_mul_of_nonpos`, `ODE.gronwallBound_le_add_mul_of_nonpos`:
  exponential and affine upper envelopes for `gronwallBound`.
* `ODE.norm_le_gronwallBound_of_inner_deriv_right_le`,
  `ODE.norm_sq_le_gronwallBound_of_inner_deriv_right_le`: constant-rate inner-product differential
  Grönwall inequalities on arbitrary real inner-product spaces.
* `ODE.norm_le_exp_max_zero_mul_add_of_inner_deriv_right_le`,
  `ODE.norm_le_exp_mul_add_of_inner_deriv_right_le_of_nonneg`,
  `ODE.norm_le_exp_add_mul_of_inner_deriv_right_le_of_nonpos`: combined exponential upper-envelope
  norm estimates.
* `ODE.exists_inner_deriv_gronwallBound_saturation`,
  `ODE.exp_mul_add_lt_gronwallBound_of_neg`,
  `ODE.exists_decaying_ode_violating_naive_exp_gronwall`: nontrivial exact saturation and strict
  violation of the naive `exp (K * x) * (δ + ε * x)` bound for `K < 0`.

## References

* Nathan Gaby, Xiaojing Ye, Haomin Zhou, *Neural Control of Parametric Solutions for
  High-dimensional Evolution PDEs*, arXiv:2302.00045 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace ODE

/-! ### 1. Continuity, Monotonicity, and Exponential Envelopes for `gronwallBound` -/

section GronwallBoundCalculus

/-- Affine decomposition separating the homogeneous initial contribution from the zero-initial
forcing response in `gronwallBound`. -/
theorem gronwallBound_eq_mul_exp_add (δ K ε x : ℝ) :
    gronwallBound δ K ε x = δ * Real.exp (K * x) + gronwallBound 0 K ε x := by
  by_cases hK : K = 0
  · simp [hK, gronwallBound_K0]
  · simp [gronwallBound_of_K_ne_0 hK]

/-- Linear homogeneity of `gronwallBound 0 K ε x` in the forcing parameter `ε`. -/
theorem gronwallBound_zero_mul_ε (K ε x : ℝ) :
    gronwallBound 0 K ε x = ε * gronwallBound 0 K 1 x := by
  by_cases hK : K = 0
  · simp [hK, gronwallBound_K0]
  · simp only [gronwallBound_of_K_ne_0 hK, zero_mul, zero_add]
    ring

/-- Joint continuity of `(δ, ε, x) ↦ gronwallBound δ K ε x` for any fixed rate `K : ℝ`. -/
theorem gronwallBound_continuous_δ_ε_x (K : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ gronwallBound p.1 K p.2.1 p.2.2) := by
  by_cases hK : K = 0
  · simp only [hK, gronwallBound_K0]
    fun_prop
  · simp only [gronwallBound_of_K_ne_0 hK]
    fun_prop

/-- Joint continuity of `(δ, ε) ↦ gronwallBound δ K ε x` for fixed `K` and `x`. -/
theorem gronwallBound_continuous_δ_ε (K x : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ gronwallBound p.1 K p.2 x) :=
  (gronwallBound_continuous_δ_ε_x K).comp (continuous_fst.prodMk (continuous_snd.prodMk
    continuous_const))

/-- Continuity of `δ ↦ gronwallBound δ K ε x` for fixed `K`, `ε`, and `x`. -/
theorem gronwallBound_continuous_δ (K ε x : ℝ) :
    Continuous (fun δ ↦ gronwallBound δ K ε x) :=
  (gronwallBound_continuous_δ_ε K x).comp (continuous_id.prodMk continuous_const)

/-- Monotonicity of `gronwallBound` in the initial bound `δ`, valid for all `K, ε, x : ℝ`. -/
theorem gronwallBound_mono_δ {δ₁ δ₂ K ε x : ℝ} (hδ : δ₁ ≤ δ₂) :
    gronwallBound δ₁ K ε x ≤ gronwallBound δ₂ K ε x := by
  rw [gronwallBound_eq_mul_exp_add δ₁, gronwallBound_eq_mul_exp_add δ₂]
  gcongr

private lemma gronwallBound_zero_one_nonneg (K : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ gronwallBound 0 K 1 x := by
  by_cases hK : K = 0
  · simpa [hK, gronwallBound_K0] using hx
  · rw [gronwallBound_of_K_ne_0 hK]
    simp only [zero_mul, zero_add]
    rcases lt_or_gt_of_ne hK with hK_neg | hK_pos
    · have hexp_le : Real.exp (K * x) - 1 ≤ 0 :=
        sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hK_neg.le hx))
      have hdiv_neg : 1 / K ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hK_neg.le
      exact mul_nonneg_of_nonpos_of_nonpos hdiv_neg hexp_le
    · have hexp_ge : 0 ≤ Real.exp (K * x) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hK_pos.le hx))
      positivity

/-- Monotonicity of `gronwallBound` in the forcing bound `ε` whenever `0 ≤ x`, for arbitrary
`δ, K : ℝ`. -/
theorem gronwallBound_mono_ε {δ K ε₁ ε₂ x : ℝ} (hx : 0 ≤ x) (hε : ε₁ ≤ ε₂) :
    gronwallBound δ K ε₁ x ≤ gronwallBound δ K ε₂ x := by
  rw [gronwallBound_eq_mul_exp_add δ K ε₁ x, gronwallBound_eq_mul_exp_add δ K ε₂ x,
    gronwallBound_zero_mul_ε K ε₁ x, gronwallBound_zero_mul_ε K ε₂ x]
  have h01 := gronwallBound_zero_one_nonneg K hx
  gcongr

/-- Nonnegativity of `gronwallBound δ K ε x` for `0 ≤ δ`, `0 ≤ ε`, `0 ≤ x`, and arbitrary
`K : ℝ`. -/
theorem gronwallBound_nonneg {δ K ε x : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    0 ≤ gronwallBound δ K ε x := by
  calc (0 : ℝ) = gronwallBound 0 K 0 x := (gronwallBound_ε0_δ0 K x).symm
    _ ≤ gronwallBound δ K 0 x := gronwallBound_mono_δ hδ
    _ ≤ gronwallBound δ K ε x := gronwallBound_mono_ε hx hε

/-- Monotonicity of `gronwallBound` in the rate parameter `K : ℝ` across all signs whenever
`0 ≤ δ`, `0 ≤ ε`, and `0 ≤ x`. -/
theorem gronwallBound_mono_K {δ K₁ K₂ ε x : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hx : 0 ≤ x) (hK : K₁ ≤ K₂) :
    gronwallBound δ K₁ ε x ≤ gronwallBound δ K₂ ε x := by
  let f : ℝ → ℝ := gronwallBound δ K₁ ε
  have hf_deriv : ∀ t, HasDerivAt f (K₁ * f t + ε) t := hasDerivAt_gronwallBound δ K₁ ε
  have hf_cont : ContinuousOn f (Icc 0 x) :=
    fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt
  have hf_liminf : ∀ t ∈ Ico 0 x, ∀ r, K₁ * f t + ε < r →
      ∃ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (f z - f t) < r :=
    fun t _ _ hr ↦ (hf_deriv t).hasDerivWithinAt.liminf_right_slope_le hr
  have hf_init : f 0 ≤ δ := (gronwallBound_x0 δ K₁ ε).le
  have hf_bound : ∀ t ∈ Ico 0 x, K₁ * f t + ε ≤ K₂ * f t + ε := fun t ht ↦ by
    have hft_nn : 0 ≤ f t := gronwallBound_nonneg hδ hε ht.1
    gcongr
  simpa only [f, sub_zero] using
    le_gronwallBound_of_liminf_deriv_right_le hf_cont hf_liminf hf_init hf_bound x ⟨hx, le_rfl⟩

/-- For nonnegative rate `0 ≤ K` and nonnegative forcing `0 ≤ ε`, `gronwallBound δ K ε x` is
bounded above by `Real.exp (K * x) * (δ + ε * x)` for all `δ, x : ℝ`. -/
theorem gronwallBound_le_exp_mul_add_of_nonneg {δ K ε x : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound δ K ε x ≤ Real.exp (K * x) * (δ + ε * x) := by
  rcases hK.eq_or_lt with rfl | hK_pos
  · simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK_pos.ne']
    have h1 : (1 - K * x) * Real.exp (K * x) ≤ 1 := by
      calc (1 - K * x) * Real.exp (K * x)
          ≤ Real.exp (-(K * x)) * Real.exp (K * x) :=
            mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg (K * x)) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by linarith
    have h3 : ε / K * (Real.exp (K * x) - 1) ≤ ε * x * Real.exp (K * x) := by
      calc ε / K * (Real.exp (K * x) - 1)
          ≤ ε / K * (K * x * Real.exp (K * x)) :=
            mul_le_mul_of_nonneg_left h2 (div_nonneg hε hK_pos.le)
        _ = ε * x * Real.exp (K * x) := by field_simp [hK_pos.ne']
    linarith

/-- Sign-unrestricted exponential upper envelope: for every `K : ℝ` and `0 ≤ δ`, `0 ≤ ε`, `0 ≤ x`,
`gronwallBound δ K ε x ≤ Real.exp (max K 0 * x) * (δ + ε * x)`. -/
theorem gronwallBound_le_exp_max_zero_mul_add {δ K ε x : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    gronwallBound δ K ε x ≤ Real.exp (max K 0 * x) * (δ + ε * x) :=
  (gronwallBound_mono_K hδ hε hx (le_max_left K 0)).trans
    (gronwallBound_le_exp_mul_add_of_nonneg (le_max_right K 0) hε)

/-- For nonpositive rate `K ≤ 0` and nonnegative forcing `0 ≤ ε`, `gronwallBound δ K ε x` is
bounded above by `δ * Real.exp (K * x) + ε * x` for all `δ, x : ℝ`. -/
theorem gronwallBound_le_exp_add_mul_of_nonpos {δ K ε x : ℝ} (hK : K ≤ 0) (hε : 0 ≤ ε) :
    gronwallBound δ K ε x ≤ δ * Real.exp (K * x) + ε * x := by
  rcases hK.eq_or_lt with rfl | hK_neg
  · simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK_neg.ne]
    have h1 : K * x ≤ Real.exp (K * x) - 1 := by linarith [Real.add_one_le_exp (K * x)]
    have h2 : (Real.exp (K * x) - 1) / K ≤ x := (div_le_iff_of_neg hK_neg).mpr (by linarith)
    have h3 : ε / K * (Real.exp (K * x) - 1) ≤ ε * x := by
      calc ε / K * (Real.exp (K * x) - 1)
          = ε * ((Real.exp (K * x) - 1) / K) := by ring
        _ ≤ ε * x := mul_le_mul_of_nonneg_left h2 hε
    linarith

/-- For nonpositive rate `K ≤ 0` and `0 ≤ δ`, `0 ≤ ε`, `0 ≤ x`, `gronwallBound δ K ε x` is bounded
above by the affine envelope `δ + ε * x`. -/
theorem gronwallBound_le_add_mul_of_nonpos {δ K ε x : ℝ}
    (hK : K ≤ 0) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    gronwallBound δ K ε x ≤ δ + ε * x := by
  simpa only [gronwallBound_K0] using gronwallBound_mono_K hδ hε hx hK

end GronwallBoundCalculus

/-! ### 2. Constant-Rate Inner-Product Differential Grönwall Inequalities -/

section InnerProductGronwall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasDerivWithinAt_norm_sq_Ici {u : ℝ → E} {u' : E} {s : ℝ}
    (hu : HasDerivWithinAt u u' (Ici s) s) :
    HasDerivWithinAt (fun r ↦ ‖u r‖ ^ 2) (2 * ⟪u s, u'⟫_ℝ) (Ici s) s := by
  have hsq : HasDerivWithinAt (fun r ↦ ‖u r‖ ^ 2) (⟪u s, u'⟫_ℝ + ⟪u', u s⟫_ℝ) (Ici s) s := by
    simpa only [real_inner_self_eq_norm_sq] using HasDerivWithinAt.inner ℝ hu hu
  exact hsq.congr_deriv (by rw [real_inner_comm u' (u s), two_mul])

/-- **Constant-rate inner-product differential Grönwall inequality** on `[a, b]` for arbitrary
rate sign `α : ℝ` and nonnegative forcing `0 ≤ ε`: if `u` is continuous on `[a, b]`, has
right-hand derivative `u' s` on `[a, b)`, satisfies `‖u a‖ ≤ δ`, and obeys
`⟪u s, u' s⟫_ℝ ≤ α * ‖u s‖ ^ 2 + ε * ‖u s‖` on `[a, b)`, then
`‖u t‖ ≤ gronwallBound δ α ε (t - a)` for all `t ∈ [a, b]`. -/
theorem norm_le_gronwallBound_of_inner_deriv_right_le
    {u u' : ℝ → E} {δ α ε a b : ℝ}
    (hu : ContinuousOn u (Icc a b))
    (hu' : ∀ s ∈ Ico a b, HasDerivWithinAt u (u' s) (Ici s) s)
    (hδ : ‖u a‖ ≤ δ) (hε : 0 ≤ ε)
    (hle : ∀ s ∈ Ico a b, ⟪u s, u' s⟫_ℝ ≤ α * ‖u s‖ ^ 2 + ε * ‖u s‖) :
    ∀ t ∈ Icc a b, ‖u t‖ ≤ gronwallBound δ α ε (t - a) := by
  intro t ht
  have hδ_nn : 0 ≤ δ := (norm_nonneg (u a)).trans hδ
  have hη_bound : ∀ η > 0,
      ‖u t‖ ≤ gronwallBound (δ + η) α (ε + max (-α) 0 * η) (t - a) := fun η hη ↦ by
    let W : ℝ → ℝ := fun s ↦ Real.sqrt (‖u s‖ ^ 2 + η ^ 2)
    have hW_pos : ∀ s, 0 < W s := fun s ↦ Real.sqrt_pos.mpr (by positivity)
    have hnorm_le_W : ∀ s, ‖u s‖ ≤ W s := fun s ↦
      (Real.sqrt_sq (norm_nonneg (u s))).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg η)))
    have hη_le_W : ∀ s, η ≤ W s := fun s ↦
      (Real.sqrt_sq hη.le).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg ‖u s‖)))
    have hW_cont : ContinuousOn W (Icc a b) :=
      ((hu.norm.pow 2).add continuousOn_const).sqrt
    have hW_deriv : ∀ s ∈ Ico a b,
        HasDerivWithinAt W (⟪u s, u' s⟫_ℝ / W s) (Ici s) s := fun s hs ↦ by
      refine (((hasDerivWithinAt_norm_sq_Ici (hu' s hs)).add_const (η ^ 2)).sqrt
        (by positivity)).congr_deriv ?_
      have hWs : W s ≠ 0 := (hW_pos s).ne'
      dsimp only [W] at hWs ⊢
      field_simp [hWs]
    have hW_a : W a ≤ δ + η := by
      have hsq : ‖u a‖ ^ 2 + η ^ 2 ≤ (δ + η) ^ 2 := by nlinarith [norm_nonneg (u a)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hW_ineq : ∀ s ∈ Ico a b,
        ⟪u s, u' s⟫_ℝ / W s ≤ α * W s + (ε + max (-α) 0 * η) := fun s hs ↦ by
      rw [div_le_iff₀ (hW_pos s)]
      have hW_sq : (W s) ^ 2 = ‖u s‖ ^ 2 + η ^ 2 := Real.sq_sqrt (by positivity)
      have h1 : ε * ‖u s‖ ≤ ε * W s := mul_le_mul_of_nonneg_left (hnorm_le_W s) hε
      have h2 : 0 ≤ (α + max (-α) 0) * η ^ 2 :=
        mul_nonneg (by linarith [le_max_left (-α) 0]) (sq_nonneg η)
      have h3 : max (-α) 0 * η ^ 2 ≤ max (-α) 0 * η * W s := by
        have hmax : 0 ≤ max (-α) 0 * η := mul_nonneg (le_max_right (-α) 0) hη.le
        calc max (-α) 0 * η ^ 2 = (max (-α) 0 * η) * η := by ring
          _ ≤ (max (-α) 0 * η) * W s := mul_le_mul_of_nonneg_left (hη_le_W s) hmax
          _ = max (-α) 0 * η * W s := by ring
      calc ⟪u s, u' s⟫_ℝ ≤ α * ‖u s‖ ^ 2 + ε * ‖u s‖ := hle s hs
        _ ≤ α * (‖u s‖ ^ 2 + η ^ 2) + ε * W s + max (-α) 0 * η * W s := by nlinarith [h1, h2, h3]
        _ = (α * W s + (ε + max (-α) 0 * η)) * W s := by rw [← hW_sq]; ring
    have hgron := le_gronwallBound_of_liminf_deriv_right_le hW_cont
      (fun s hs _ hr ↦ (hW_deriv s hs).liminf_right_slope_le hr) hW_a hW_ineq t ht
    exact (hnorm_le_W t).trans hgron
  have hparam : Continuous (fun η : ℝ ↦ (δ + η, ε + max (-α) 0 * η)) := by fun_prop
  have htend_nhds : Tendsto (fun η : ℝ ↦ gronwallBound (δ + η) α (ε + max (-α) 0 * η) (t - a))
      (𝓝 0) (𝓝 (gronwallBound δ α ε (t - a))) := by
    have hcomp : Continuous (fun η : ℝ ↦
        gronwallBound (δ + η) α (ε + max (-α) 0 * η) (t - a)) :=
      (gronwallBound_continuous_δ_ε α (t - a)).comp hparam
    simpa using hcomp.tendsto 0
  exact ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) htend_nhds)
    (eventually_nhdsWithin_of_forall fun η hη ↦ hη_bound η hη)

/-- `[0, T]` specialization of `ODE.norm_le_gronwallBound_of_inner_deriv_right_le`. -/
theorem norm_le_gronwallBound_of_inner_deriv_right_le_zero
    {u u' : ℝ → E} {δ α ε T : ℝ}
    (hu : ContinuousOn u (Icc 0 T))
    (hu' : ∀ s ∈ Ico 0 T, HasDerivWithinAt u (u' s) (Ici s) s)
    (hδ : ‖u 0‖ ≤ δ) (hε : 0 ≤ ε)
    (hle : ∀ s ∈ Ico 0 T, ⟪u s, u' s⟫_ℝ ≤ α * ‖u s‖ ^ 2 + ε * ‖u s‖) :
    ∀ t ∈ Icc 0 T, ‖u t‖ ≤ gronwallBound δ α ε t := fun t ht ↦ by
  simpa only [sub_zero] using
    norm_le_gronwallBound_of_inner_deriv_right_le hu hu' hδ hε hle t ht

/-- Interior `HasDerivAt` version of `ODE.norm_le_gronwallBound_of_inner_deriv_right_le`:
continuity on `[a, b]` and differentiability on the open interval `(a, b)` suffice. -/
theorem norm_le_gronwallBound_of_inner_hasDerivAt_le
    {u u' : ℝ → E} {δ α ε a b : ℝ}
    (hu : ContinuousOn u (Icc a b))
    (hu' : ∀ s ∈ Ioo a b, HasDerivAt u (u' s) s)
    (hδ : ‖u a‖ ≤ δ) (hε : 0 ≤ ε)
    (hle : ∀ s ∈ Ioo a b, ⟪u s, u' s⟫_ℝ ≤ α * ‖u s‖ ^ 2 + ε * ‖u s‖) :
    ∀ t ∈ Icc a b, ‖u t‖ ≤ gronwallBound δ α ε (t - a) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hat
  · simpa only [sub_self, gronwallBound_x0] using hδ
  · have hr_bound : ∀ r ∈ Ioo a t, ‖u t‖ ≤ gronwallBound ‖u r‖ α ε (t - r) := fun r hr ↦ by
      have hsub_Icc : Icc r t ⊆ Icc a b := fun s hs ↦ ⟨hr.1.le.trans hs.1, hs.2.trans ht.2⟩
      have hsub_Ioo : Ico r t ⊆ Ioo a b := fun s hs ↦ ⟨hr.1.trans_le hs.1, hs.2.trans_le ht.2⟩
      exact norm_le_gronwallBound_of_inner_deriv_right_le (hu.mono hsub_Icc)
        (fun s hs ↦ (hu' s (hsub_Ioo hs)).hasDerivWithinAt) le_rfl hε
        (fun s hs ↦ hle s (hsub_Ioo hs)) t ⟨hr.2.le, le_rfl⟩
    have hne : (𝓝[Ioo a t] a).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT hat]
      infer_instance
    have hu_a : ContinuousWithinAt u (Ioo a t) a :=
      (hu a ⟨le_rfl, hat.le.trans ht.2⟩).mono fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have htend_arg : Tendsto (fun r : ℝ ↦ (‖u r‖, (ε, t - r))) (𝓝[Ioo a t] a)
        (𝓝 (‖u a‖, (ε, t - a))) :=
      hu_a.norm.tendsto.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
        (tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)))
    have htend : Tendsto (fun r : ℝ ↦ gronwallBound ‖u r‖ α ε (t - r)) (𝓝[Ioo a t] a)
        (𝓝 (gronwallBound ‖u a‖ α ε (t - a))) :=
      ((gronwallBound_continuous_δ_ε_x α).tendsto (‖u a‖, (ε, t - a))).comp htend_arg
    exact (ge_of_tendsto htend (eventually_nhdsWithin_of_forall hr_bound)).trans
      (gronwallBound_mono_δ hδ)

/-- Closed-interval `HasDerivAt` specialization of
`ODE.norm_le_gronwallBound_of_inner_deriv_right_le` without a separate `ContinuousOn` hypothesis. -/
theorem norm_le_gronwallBound_of_inner_hasDerivAt_Icc_le
    {u u' : ℝ → E} {δ α ε a b : ℝ}
    (hu' : ∀ s ∈ Icc a b, HasDerivAt u (u' s) s)
    (hδ : ‖u a‖ ≤ δ) (hε : 0 ≤ ε)
    (hle : ∀ s ∈ Ico a b, ⟪u s, u' s⟫_ℝ ≤ α * ‖u s‖ ^ 2 + ε * ‖u s‖) :
    ∀ t ∈ Icc a b, ‖u t‖ ≤ gronwallBound δ α ε (t - a) :=
  norm_le_gronwallBound_of_inner_deriv_right_le
    (fun s hs ↦ (hu' s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hu' s (Ico_subset_Icc_self hs)).hasDerivWithinAt) hδ hε hle

/-- `[0, T]` closed-interval `HasDerivAt` specialization of
`ODE.norm_le_gronwallBound_of_inner_deriv_right_le`. -/
theorem norm_le_gronwallBound_of_inner_hasDerivAt_zero_le
    {u u' : ℝ → E} {δ α ε T : ℝ}
    (hu' : ∀ s ∈ Icc 0 T, HasDerivAt u (u' s) s)
    (hδ : ‖u 0‖ ≤ δ) (hε : 0 ≤ ε)
    (hle : ∀ s ∈ Ico 0 T, ⟪u s, u' s⟫_ℝ ≤ α * ‖u s‖ ^ 2 + ε * ‖u s‖) :
    ∀ t ∈ Icc 0 T, ‖u t‖ ≤ gronwallBound δ α ε t := fun t ht ↦ by
  simpa only [sub_zero] using
    norm_le_gronwallBound_of_inner_hasDerivAt_Icc_le hu' hδ hε hle t ht

/-- **Squared-norm constant-rate inner-product differential Grönwall inequality** on `[a, b]`: if
`u` is continuous on `[a, b]`, has right-hand derivative `u' s` on `[a, b)`, satisfies
`‖u a‖ ^ 2 ≤ δ`, and obeys `⟪u s, u' s⟫_ℝ ≤ α * ‖u s‖ ^ 2 + ε` on `[a, b)` (with no sign
restriction on `δ`, `α`, or `ε`), then `‖u t‖ ^ 2 ≤ gronwallBound δ (2 * α) (2 * ε) (t - a)` for
all `t ∈ [a, b]`. -/
theorem norm_sq_le_gronwallBound_of_inner_deriv_right_le
    {u u' : ℝ → E} {δ α ε a b : ℝ}
    (hu : ContinuousOn u (Icc a b))
    (hu' : ∀ s ∈ Ico a b, HasDerivWithinAt u (u' s) (Ici s) s)
    (hδ : ‖u a‖ ^ 2 ≤ δ)
    (hle : ∀ s ∈ Ico a b, ⟪u s, u' s⟫_ℝ ≤ α * ‖u s‖ ^ 2 + ε) :
    ∀ t ∈ Icc a b, ‖u t‖ ^ 2 ≤ gronwallBound δ (2 * α) (2 * ε) (t - a) :=
  le_gronwallBound_of_liminf_deriv_right_le (f := fun s ↦ ‖u s‖ ^ 2)
    (f' := fun s ↦ 2 * ⟪u s, u' s⟫_ℝ) (hu.norm.pow 2)
    (fun s hs _ hr ↦ (hasDerivWithinAt_norm_sq_Ici (hu' s hs)).liminf_right_slope_le hr) hδ
    (fun s hs ↦ by linarith [hle s hs])

/-- `[0, T]` specialization of `ODE.norm_sq_le_gronwallBound_of_inner_deriv_right_le`. -/
theorem norm_sq_le_gronwallBound_of_inner_deriv_right_le_zero
    {u u' : ℝ → E} {δ α ε T : ℝ}
    (hu : ContinuousOn u (Icc 0 T))
    (hu' : ∀ s ∈ Ico 0 T, HasDerivWithinAt u (u' s) (Ici s) s)
    (hδ : ‖u 0‖ ^ 2 ≤ δ)
    (hle : ∀ s ∈ Ico 0 T, ⟪u s, u' s⟫_ℝ ≤ α * ‖u s‖ ^ 2 + ε) :
    ∀ t ∈ Icc 0 T, ‖u t‖ ^ 2 ≤ gronwallBound δ (2 * α) (2 * ε) t := fun t ht ↦ by
  simpa only [sub_zero] using
    norm_sq_le_gronwallBound_of_inner_deriv_right_le hu hu' hδ hle t ht

/-- Interior `HasDerivAt` version of `ODE.norm_sq_le_gronwallBound_of_inner_deriv_right_le`. -/
theorem norm_sq_le_gronwallBound_of_inner_hasDerivAt_le
    {u u' : ℝ → E} {δ α ε a b : ℝ}
    (hu : ContinuousOn u (Icc a b))
    (hu' : ∀ s ∈ Ioo a b, HasDerivAt u (u' s) s)
    (hδ : ‖u a‖ ^ 2 ≤ δ)
    (hle : ∀ s ∈ Ioo a b, ⟪u s, u' s⟫_ℝ ≤ α * ‖u s‖ ^ 2 + ε) :
    ∀ t ∈ Icc a b, ‖u t‖ ^ 2 ≤ gronwallBound δ (2 * α) (2 * ε) (t - a) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hat
  · simpa only [sub_self, gronwallBound_x0] using hδ
  · have hr_bound : ∀ r ∈ Ioo a t,
        ‖u t‖ ^ 2 ≤ gronwallBound (‖u r‖ ^ 2) (2 * α) (2 * ε) (t - r) := fun r hr ↦ by
      have hsub_Icc : Icc r t ⊆ Icc a b := fun s hs ↦ ⟨hr.1.le.trans hs.1, hs.2.trans ht.2⟩
      have hsub_Ioo : Ico r t ⊆ Ioo a b := fun s hs ↦ ⟨hr.1.trans_le hs.1, hs.2.trans_le ht.2⟩
      exact norm_sq_le_gronwallBound_of_inner_deriv_right_le (hu.mono hsub_Icc)
        (fun s hs ↦ (hu' s (hsub_Ioo hs)).hasDerivWithinAt) le_rfl
        (fun s hs ↦ hle s (hsub_Ioo hs)) t ⟨hr.2.le, le_rfl⟩
    have hne : (𝓝[Ioo a t] a).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT hat]
      infer_instance
    have hu_a : ContinuousWithinAt u (Ioo a t) a :=
      (hu a ⟨le_rfl, hat.le.trans ht.2⟩).mono fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have htend_arg : Tendsto (fun r : ℝ ↦ (‖u r‖ ^ 2, (2 * ε, t - r))) (𝓝[Ioo a t] a)
        (𝓝 (‖u a‖ ^ 2, (2 * ε, t - a))) :=
      (hu_a.norm.pow 2).tendsto.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
        (tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)))
    have htend : Tendsto (fun r : ℝ ↦ gronwallBound (‖u r‖ ^ 2) (2 * α) (2 * ε) (t - r))
        (𝓝[Ioo a t] a) (𝓝 (gronwallBound (‖u a‖ ^ 2) (2 * α) (2 * ε) (t - a))) :=
      ((gronwallBound_continuous_δ_ε_x (2 * α)).tendsto (‖u a‖ ^ 2, (2 * ε, t - a))).comp htend_arg
    exact (ge_of_tendsto htend (eventually_nhdsWithin_of_forall hr_bound)).trans
      (gronwallBound_mono_δ hδ)

/-- Sign-unrestricted exponential norm upper envelope under the inner-product differential
inequality `⟪u s, u' s⟫_ℝ ≤ α * ‖u s‖ ^ 2 + ε * ‖u s‖`: for every `α : ℝ` and `t ∈ [a, b]`,
`‖u t‖ ≤ Real.exp (max α 0 * (t - a)) * (δ + ε * (t - a))`. -/
theorem norm_le_exp_max_zero_mul_add_of_inner_deriv_right_le
    {u u' : ℝ → E} {δ α ε a b : ℝ}
    (hu : ContinuousOn u (Icc a b))
    (hu' : ∀ s ∈ Ico a b, HasDerivWithinAt u (u' s) (Ici s) s)
    (hδ : ‖u a‖ ≤ δ) (hε : 0 ≤ ε)
    (hle : ∀ s ∈ Ico a b, ⟪u s, u' s⟫_ℝ ≤ α * ‖u s‖ ^ 2 + ε * ‖u s‖) :
    ∀ t ∈ Icc a b, ‖u t‖ ≤ Real.exp (max α 0 * (t - a)) * (δ + ε * (t - a)) := fun t ht ↦
  (norm_le_gronwallBound_of_inner_deriv_right_le hu hu' hδ hε hle t ht).trans
    (gronwallBound_le_exp_max_zero_mul_add ((norm_nonneg (u a)).trans hδ) hε
      (sub_nonneg.mpr ht.1))

/-- Nonnegative-rate (`0 ≤ α`) exponential norm upper envelope under the inner-product differential
inequality `⟪u s, u' s⟫_ℝ ≤ α * ‖u s‖ ^ 2 + ε * ‖u s‖`. -/
theorem norm_le_exp_mul_add_of_inner_deriv_right_le_of_nonneg
    {u u' : ℝ → E} {δ α ε a b : ℝ}
    (hα : 0 ≤ α) (hu : ContinuousOn u (Icc a b))
    (hu' : ∀ s ∈ Ico a b, HasDerivWithinAt u (u' s) (Ici s) s)
    (hδ : ‖u a‖ ≤ δ) (hε : 0 ≤ ε)
    (hle : ∀ s ∈ Ico a b, ⟪u s, u' s⟫_ℝ ≤ α * ‖u s‖ ^ 2 + ε * ‖u s‖) :
    ∀ t ∈ Icc a b, ‖u t‖ ≤ Real.exp (α * (t - a)) * (δ + ε * (t - a)) := fun t ht ↦
  (norm_le_gronwallBound_of_inner_deriv_right_le hu hu' hδ hε hle t ht).trans
    (gronwallBound_le_exp_mul_add_of_nonneg hα hε)

/-- Nonpositive-rate (`α ≤ 0`) dissipative norm upper envelope
`‖u t‖ ≤ δ * Real.exp (α * (t - a)) + ε * (t - a)` under the inner-product differential inequality
`⟪u s, u' s⟫_ℝ ≤ α * ‖u s‖ ^ 2 + ε * ‖u s‖`. -/
theorem norm_le_exp_add_mul_of_inner_deriv_right_le_of_nonpos
    {u u' : ℝ → E} {δ α ε a b : ℝ}
    (hα : α ≤ 0) (hu : ContinuousOn u (Icc a b))
    (hu' : ∀ s ∈ Ico a b, HasDerivWithinAt u (u' s) (Ici s) s)
    (hδ : ‖u a‖ ≤ δ) (hε : 0 ≤ ε)
    (hle : ∀ s ∈ Ico a b, ⟪u s, u' s⟫_ℝ ≤ α * ‖u s‖ ^ 2 + ε * ‖u s‖) :
    ∀ t ∈ Icc a b, ‖u t‖ ≤ δ * Real.exp (α * (t - a)) + ε * (t - a) := fun t ht ↦
  (norm_le_gronwallBound_of_inner_deriv_right_le hu hu' hδ hε hle t ht).trans
    (gronwallBound_le_exp_add_mul_of_nonpos hα hε)

/-- Nonpositive-rate (`α ≤ 0`) affine norm upper envelope `‖u t‖ ≤ δ + ε * (t - a)` under the
inner-product differential inequality `⟪u s, u' s⟫_ℝ ≤ α * ‖u s‖ ^ 2 + ε * ‖u s‖`. -/
theorem norm_le_add_mul_of_inner_deriv_right_le_of_nonpos
    {u u' : ℝ → E} {δ α ε a b : ℝ}
    (hα : α ≤ 0) (hu : ContinuousOn u (Icc a b))
    (hu' : ∀ s ∈ Ico a b, HasDerivWithinAt u (u' s) (Ici s) s)
    (hδ : ‖u a‖ ≤ δ) (hε : 0 ≤ ε)
    (hle : ∀ s ∈ Ico a b, ⟪u s, u' s⟫_ℝ ≤ α * ‖u s‖ ^ 2 + ε * ‖u s‖) :
    ∀ t ∈ Icc a b, ‖u t‖ ≤ δ + ε * (t - a) := fun t ht ↦
  (norm_le_gronwallBound_of_inner_deriv_right_le hu hu' hδ hε hle t ht).trans
    (gronwallBound_le_add_mul_of_nonpos hα ((norm_nonneg (u a)).trans hδ) hε
      (sub_nonneg.mpr ht.1))

end InnerProductGronwall

/-! ### 3. Exact Saturation and Negative-Rate Sharpness Witnesses -/

section SharpnessWitnesses

/-- **Active exact-saturation witness on arbitrary nontrivial real inner-product spaces**: for every
`0 ≤ δ`, `α : ℝ`, `0 ≤ ε`, and `0 < T`, there exists a differentiable trajectory `u : ℝ → E` on
`[0, T]` satisfying the hypotheses of `ODE.norm_le_gronwallBound_of_inner_deriv_right_le` and
attaining exact equality `‖u t‖ = gronwallBound δ α ε t` at every `t ∈ [0, T]` (with `u T ≠ 0`
whenever `0 < δ + ε`). -/
theorem exists_inner_deriv_gronwallBound_saturation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {δ α ε T : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hT : 0 < T) :
    ∃ u u' : ℝ → E,
      ContinuousOn u (Icc 0 T) ∧
      (∀ s ∈ Ico 0 T, HasDerivWithinAt u (u' s) (Ici s) s) ∧
      ‖u 0‖ = δ ∧
      (∀ s ∈ Ico 0 T, ⟪u s, u' s⟫_ℝ ≤ α * ‖u s‖ ^ 2 + ε * ‖u s‖) ∧
      (∀ t ∈ Icc 0 T, ‖u t‖ = gronwallBound δ α ε t) ∧
      (0 < δ + ε → u T ≠ 0) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e : E := ‖v‖⁻¹ • v
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hv_pos.ne']
  have he_inner : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  let g : ℝ → ℝ := gronwallBound δ α ε
  let u : ℝ → E := fun t ↦ g t • e
  let u' : ℝ → E := fun t ↦ (α * g t + ε) • e
  have hu_deriv : ∀ s, HasDerivAt u (u' s) s :=
    fun s ↦ (hasDerivAt_gronwallBound δ α ε s).smul_const e
  have hu_norm : ∀ t ∈ Icc 0 T, ‖u t‖ = g t := fun t ht ↦ by
    have hg_nn : 0 ≤ g t := gronwallBound_nonneg hδ hε ht.1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hg_nn, he_norm, mul_one]
  refine ⟨u, u', fun s _ ↦ (hu_deriv s).continuousAt.continuousWithinAt,
    fun s _ ↦ (hu_deriv s).hasDerivWithinAt,
    (hu_norm 0 ⟨le_rfl, hT.le⟩).trans (gronwallBound_x0 δ α ε), ?_, hu_norm, ?_⟩
  · intro s hs
    have hns : ‖u s‖ = g s := hu_norm s (Ico_subset_Icc_self hs)
    rw [inner_smul_left, inner_smul_right, he_inner, RCLike.conj_to_real, hns]
    linarith
  · intro hpos
    have hgT_pos : 0 < g T := by
      dsimp only [g]
      rw [gronwallBound_eq_mul_exp_add, gronwallBound_zero_mul_ε]
      have hg01_pos : 0 < gronwallBound 0 α 1 T := by
        by_cases hα : α = 0
        · simpa [hα, gronwallBound_K0] using hT
        · rw [gronwallBound_of_K_ne_0 hα]
          simp only [zero_mul, zero_add, one_div]
          rcases lt_or_gt_of_ne hα with hα_neg | hα_pos
          · have hexp_lt : Real.exp (α * T) - 1 < 0 :=
              sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hα_neg hT))
            exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr hα_neg) hexp_lt
          · have hexp_gt : 0 < Real.exp (α * T) - 1 :=
              sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hα_pos hT))
            positivity
      rcases hδ.eq_or_lt with rfl | hδ_pos
      · simp only [zero_mul, zero_add] at hpos ⊢
        exact mul_pos hpos hg01_pos
      · exact add_pos_of_pos_of_nonneg (mul_pos hδ_pos (Real.exp_pos _))
          (mul_nonneg hε hg01_pos.le)
    have hnormT : ‖u T‖ = g T := hu_norm T ⟨hT.le, le_rfl⟩
    exact norm_pos_iff.mp (hnormT ▸ hgT_pos)

/-- **Strict failure of the naive exponential product envelope for negative rates**: whenever
`K < 0`, `0 < ε`, and `0 < x`, every `δ : ℝ` satisfies
`Real.exp (K * x) * (δ + ε * x) < gronwallBound δ K ε x`. -/
theorem exp_mul_add_lt_gronwallBound_of_neg {δ K ε x : ℝ}
    (hK : K < 0) (hε : 0 < ε) (hx : 0 < x) :
    Real.exp (K * x) * (δ + ε * x) < gronwallBound δ K ε x := by
  rw [gronwallBound_of_K_ne_0 hK.ne]
  have hu_ne : -(K * x) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hK.ne hx.ne')
  have hexp : 1 - K * x < Real.exp (-(K * x)) := by
    linarith [Real.add_one_lt_exp hu_ne]
  have hprod : (1 - K * x) * Real.exp (K * x) < 1 := by
    calc (1 - K * x) * Real.exp (K * x)
        < Real.exp (-(K * x)) * Real.exp (K * x) :=
          mul_lt_mul_of_pos_right hexp (Real.exp_pos (K * x))
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hsub : Real.exp (K * x) - 1 < K * x * Real.exp (K * x) := by linarith
  have hdiv : x * Real.exp (K * x) < (Real.exp (K * x) - 1) / K :=
    (lt_div_iff_of_neg hK).mpr (by linarith)
  have hmul : ε * x * Real.exp (K * x) < ε / K * (Real.exp (K * x) - 1) := by
    calc ε * x * Real.exp (K * x)
        = ε * (x * Real.exp (K * x)) := by ring
      _ < ε * ((Real.exp (K * x) - 1) / K) := mul_lt_mul_of_pos_left hdiv hε
      _ = ε / K * (Real.exp (K * x) - 1) := by ring
  linarith

/-- **Concrete decaying ODE violating the naive `exp (α * t) * (δ + ε * t)` Grönwall formula**:
`u t = 1 - Real.exp (-t)` on `ℝ` satisfies `u 0 = 0` and `u' t = -u t + 1` (hence
`⟪u t, u' t⟫_ℝ ≤ (-1) * ‖u t‖ ^ 2 + 1 * ‖u t‖` for all `t : ℝ`), yet
`Real.exp (-1 * t) * (0 + 1 * t) < ‖u t‖` for every `t > 0`. -/
theorem exists_decaying_ode_violating_naive_exp_gronwall :
    ∃ u u' : ℝ → ℝ,
      (∀ t : ℝ, u t = 1 - Real.exp (-t)) ∧
      u 0 = 0 ∧
      (∀ t : ℝ, u' t = -u t + 1) ∧
      (∀ t : ℝ, HasDerivAt u (u' t) t) ∧
      (∀ t : ℝ, ⟪u t, u' t⟫_ℝ ≤ (-1) * ‖u t‖ ^ 2 + 1 * ‖u t‖) ∧
      (∀ t > 0, Real.exp (-1 * t) * (0 + 1 * t) < ‖u t‖) := by
  let u : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t)
  let u' : ℝ → ℝ := fun t ↦ -u t + 1
  refine ⟨u, u', fun _ ↦ rfl, by simp [u], fun _ ↦ rfl, ?_, ?_, ?_⟩
  · intro t
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    exact (hexp.const_sub 1).congr_deriv (by dsimp [u', u]; ring)
  · intro t
    have hinner : ⟪u t, u' t⟫_ℝ = u t * u' t := by
      simp [RCLike.inner_apply, mul_comm]
    have hsq : ‖u t‖ ^ 2 = (u t) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    have hle_norm : u t ≤ ‖u t‖ := by rw [Real.norm_eq_abs]; exact le_abs_self (u t)
    rw [hinner, hsq]
    dsimp only [u']
    linarith
  · intro t ht
    have hu_nn : 0 ≤ u t :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))
    have hnorm : ‖u t‖ = gronwallBound 0 (-1) 1 t := by
      have hk : (-1 : ℝ) ≠ 0 := by norm_num
      rw [Real.norm_eq_abs, abs_of_nonneg hu_nn, gronwallBound_of_K_ne_0 hk]
      dsimp only [u]
      rw [neg_one_mul]
      ring
    rw [hnorm]
    exact exp_mul_add_lt_gronwallBound_of_neg (by norm_num) zero_lt_one ht

/-- **Sharpness of `0 ≤ ε` in `ODE.norm_le_gronwallBound_of_inner_deriv_right_le`**: on any real
inner-product space `E`, the zero trajectory `u ≡ 0` on `[0, 1]` satisfies every hypothesis of
`ODE.norm_le_gronwallBound_of_inner_deriv_right_le` for `δ = 0`, `α = 0`, and `ε = -1` except
`0 ≤ ε`, while violating `‖u 1‖ ≤ gronwallBound 0 0 (-1) (1 - 0)`. -/
theorem exists_zero_trajectory_violating_inner_gronwall_of_neg_eps
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∃ u u' : ℝ → E,
      ContinuousOn u (Icc 0 1) ∧
      (∀ s ∈ Ico 0 1, HasDerivWithinAt u (u' s) (Ici s) s) ∧
      ‖u 0‖ ≤ 0 ∧
      (∀ s ∈ Ico 0 1, ⟪u s, u' s⟫_ℝ ≤ 0 * ‖u s‖ ^ 2 + (-1) * ‖u s‖) ∧
      ¬ (‖u 1‖ ≤ gronwallBound 0 0 (-1) (1 - 0)) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, continuousOn_const, fun s _ ↦ hasDerivWithinAt_const s _ 0,
    by simp, fun _ _ ↦ by simp, ?_⟩
  simp [gronwallBound_K0]

end SharpnessWitnesses

end ODE
