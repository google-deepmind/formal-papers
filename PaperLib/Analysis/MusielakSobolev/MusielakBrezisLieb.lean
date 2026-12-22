/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MusielakSobolev.BanachSpace

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Pratt's Lemma, Convexity-Scaling Bounds, and Musielak Brézis--Lieb Convergence

Measure-theoretic and modular convergence tools for generalized $N$-functions `Φ: X → ℝ → ℝ` and
Musielak--Orlicz spaces `MusielakOrliczSpace E Φ μ`:

1. `pratt_tendsto_integral`: Pratt's generalized dominated convergence lemma with moving majorants.
2. `musielak_add_sub_le_eps`: convexity-scaling ε-growth inequality under uniform scaling `(ℓ, m)`.
3. `tendsto_integral_abs_musielak_sub`, `tendsto_integral_musielak_sub`, and
   `MusielakOrliczSpace.tendsto_of_ae_of_tendsto_musielakIntegral`: the Musielak--Orlicz
   Brézis--Lieb theorem upgrading a.e. convergence and modular convergence to norm/modular
   convergence of `u n - u₀`.
4. `tendsto_musielakIntegral_of_tendsto`: continuity of `musielakIntegral Φ · μ` on
   `MusielakOrliczSpace E Φ μ` under uniform scaling `(ℓ, m)`.

tex` and standard
Musielak--Orlicz analysis (Harjulehto--Hästö, Springer LNM 2236, 2019; Musielak, Springer LNM 1034,
1983):
* `pratt_tendsto_integral`, `musielak_add_sub_le_eps`.
* `tendsto_integral_abs_musielak_sub`,
  `tendsto_integral_musielak_sub`, `tendsto_musielakIntegral_of_tendsto`,
  `MusielakOrliczSpace.tendsto_of_ae_of_tendsto_musielakIntegral`.

## References

* Anouar Bahrouni, Hlel Missaoui, Hichem Ounaies, *On the fractional Musielak-Sobolev spaces in
  R d : Embedding results & applications*, arXiv:2302.09073 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section PrattAndBrezisLieb

private lemma real_le_liminf_of_ofReal_le_liminf {f : ℕ → ℝ} {a C : ℝ}
    (hf_nn : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ C)
    (h : ENNReal.ofReal a ≤ liminf (fun n ↦ ENNReal.ofReal (f n)) atTop) :
    a ≤ liminf f atTop := by
  set L := liminf f atTop
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hfreq : ∃ᶠ n in atTop, f n < L + ε :=
    frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_le atTop hf_le) (lt_add_of_pos_right L hε)
  have hlim : liminf (fun n ↦ ENNReal.ofReal (f n)) atTop ≤ ENNReal.ofReal (L + ε) :=
    liminf_le_of_frequently_le' (hfreq.mono fun _ hn ↦ ENNReal.ofReal_le_ofReal hn.le)
  have hL_nn : 0 ≤ L :=
    le_liminf_of_le (isCoboundedUnder_ge_of_le atTop hf_le) (Eventually.of_forall hf_nn)
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 (h.trans hlim)

private lemma integral_le_liminf_of_nonneg_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {h : ℕ → X → ℝ} {h₀ : X → ℝ}
    (hh_meas : ∀ n, AEStronglyMeasurable (h n) μ)
    (hh_nn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ h n x)
    (hh_int : ∀ n, Integrable (h n) μ)
    (hC : ∃ C : ℝ, ∀ n, ∫ x, h n x ∂μ ≤ C)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ h n x) atTop (𝓝 (h₀ x))) :
    Integrable h₀ μ ∧ ∫ x, h₀ x ∂μ ≤ liminf (fun n ↦ ∫ x, h n x ∂μ) atTop := by
  obtain ⟨C, hC_le⟩ := hC
  have hh_nn_all : ∀ᵐ x ∂μ, ∀ n, 0 ≤ h n x := ae_all_iff.2 hh_nn
  have h0_nn : ∀ᵐ x ∂μ, 0 ≤ h₀ x := by
    filter_upwards [hae, hh_nn_all] with x htx hxn
    exact ge_of_tendsto htx (Eventually.of_forall hxn)
  have h0_meas : AEStronglyMeasurable h₀ μ := aestronglyMeasurable_of_tendsto_ae atTop hh_meas hae
  have hlin_lim : ∀ᵐ x ∂μ, ENNReal.ofReal (h₀ x) =
      liminf (fun n ↦ ENNReal.ofReal (max 0 (h n x))) atTop := by
    filter_upwards [hae, hh_nn_all] with x htx hxn
    have ht : Tendsto (fun n ↦ ENNReal.ofReal (max 0 (h n x))) atTop
        (𝓝 (ENNReal.ofReal (h₀ x))) := by
      have hmax : Tendsto (fun n ↦ max 0 (h n x)) atTop (𝓝 (max 0 (h₀ x))) :=
        tendsto_const_nhds.max htx
      rw [max_eq_right (ge_of_tendsto htx (Eventually.of_forall hxn))] at hmax
      exact (ENNReal.continuous_ofReal.tendsto _).comp hmax
    exact ht.liminf_eq.symm
  have h_mod_eq : ∀ n, ∫⁻ x, ENNReal.ofReal (max 0 (h n x)) ∂μ =
      ENNReal.ofReal (∫ x, h n x ∂μ) := fun n ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal (hh_int n) (hh_nn n)]
    refine lintegral_congr_ae ((hh_nn n).mono fun x hx ↦ ?_)
    dsimp only; rw [max_eq_right hx]
  have hlsc : ∫⁻ x, ENNReal.ofReal (h₀ x) ∂μ ≤
      liminf (fun n ↦ ENNReal.ofReal (∫ x, h n x ∂μ)) atTop := by
    calc ∫⁻ x, ENNReal.ofReal (h₀ x) ∂μ
        = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (max 0 (h n x))) atTop ∂μ :=
          lintegral_congr_ae hlin_lim
      _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (max 0 (h n x)) ∂μ) atTop :=
          lintegral_liminf_le' fun n ↦ ENNReal.measurable_ofReal.comp_aemeasurable
            (aemeasurable_const.max (hh_meas n).aemeasurable)
      _ = liminf (fun n ↦ ENNReal.ofReal (∫ x, h n x ∂μ)) atTop := by
          simp_rw [h_mod_eq]
  have hlim_top : liminf (fun n ↦ ENNReal.ofReal (∫ x, h n x ∂μ)) atTop ≤ ENNReal.ofReal C :=
    liminf_le_of_frequently_le'
      (Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal (hC_le n)).frequently
  have h0_int : Integrable h₀ μ :=
    (lintegral_ofReal_ne_top_iff_integrable h0_meas h0_nn).1
      ((hlsc.trans hlim_top).trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨h0_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h0_int h0_nn] at hlsc
  exact real_le_liminf_of_ofReal_le_liminf
    (fun n ↦ integral_nonneg_of_ae (hh_nn n)) hC_le hlsc

/-- **Pratt's lemma (generalized dominated convergence)**: if `0 ≤ f_n ≤ g_n` a.e., `f_n → f₀`
a.e., `g_n → g₀` a.e., and `∫ g_n → ∫ g₀`, then `f₀` is integrable and `∫ f_n → ∫ f₀`. -/
theorem pratt_tendsto_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : ℕ → X → ℝ} {f₀ g₀ : X → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) μ)
    (hf_nn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (hfg : ∀ n, ∀ᵐ x ∂μ, f n x ≤ g n x)
    (hg_int : ∀ n, Integrable (g n) μ)
    (hg₀_int : Integrable g₀ μ)
    (hf_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (f₀ x)))
    (hg_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (g₀ x)))
    (hg_lim : Tendsto (fun n ↦ ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, g₀ x ∂μ))) :
    Integrable f₀ μ ∧ Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, f₀ x ∂μ)) := by
  have hf_int : ∀ n, Integrable (f n) μ := fun n ↦ by
    refine (hg_int n).mono' (hf_meas n) ?_
    filter_upwards [hf_nn n, hfg n] with x hnn hle
    rwa [Real.norm_of_nonneg hnn]
  have hf_le_g : ∀ᵐ x ∂μ, 0 ≤ f₀ x ∧ f₀ x ≤ g₀ x := by
    filter_upwards [hf_ae, hg_ae, ae_all_iff.2 hf_nn, ae_all_iff.2 hfg] with x htf htg hnn hle
    exact ⟨ge_of_tendsto htf (Eventually.of_forall hnn),
      le_of_tendsto_of_tendsto htf htg (Eventually.of_forall hle)⟩
  have hf₀_meas : AEStronglyMeasurable f₀ μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hf_meas hf_ae
  have hf₀_int : Integrable f₀ μ := hg₀_int.mono' hf₀_meas (hf_le_g.mono fun x hx ↦ by
    rw [Real.norm_of_nonneg hx.1]; exact hx.2)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hg_lim 1 zero_lt_one
  let C : ℝ := max (|∫ x, g₀ x ∂μ| + 1)
    ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
      fun k ↦ |∫ x, g k x ∂μ|)
  have hg_bdd : ∀ n, ∫ x, g n x ∂μ ≤ C := fun n ↦ by
    by_cases hn : N ≤ n
    · have := hN n hn
      rw [Real.dist_eq, abs_lt] at this
      have h1 := (le_abs_self (∫ x, g₀ x ∂μ)).trans (le_refl _)
      linarith [le_max_left (|∫ x, g₀ x ∂μ| + 1) ((Finset.range (N + 1)).sup'
        ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩ fun k ↦ |∫ x, g k x ∂μ|)]
    · push Not at hn
      refine (le_abs_self _).trans ((Finset.le_sup' (fun k ↦ |∫ x, g k x ∂μ|)
        (Finset.mem_range.2 (Nat.lt_succ_of_lt hn))).trans (le_max_right _ _))
  have hf_bdd : ∃ C', ∀ n, ∫ x, f n x ∂μ ≤ C' :=
    ⟨C, fun n ↦ (integral_mono_ae (hf_int n) (hg_int n) (hfg n)).trans (hg_bdd n)⟩
  have hdiff_bdd : ∃ C', ∀ n, ∫ x, g n x - f n x ∂μ ≤ C' :=
    ⟨C, fun n ↦ by
      rw [integral_sub (hg_int n) (hf_int n)]
      have hf_nn_int : 0 ≤ ∫ x, f n x ∂μ := integral_nonneg_of_ae (hf_nn n)
      linarith [hg_bdd n]⟩
  have h1 := (integral_le_liminf_of_nonneg_ae hf_meas hf_nn hf_int hf_bdd hf_ae).2
  have h2 := (integral_le_liminf_of_nonneg_ae
    (fun n ↦ (hg_int n).aestronglyMeasurable.sub (hf_meas n))
    (fun n ↦ (hfg n).mono fun _ h ↦ sub_nonneg.2 h)
    (fun n ↦ (hg_int n).sub (hf_int n))
    hdiff_bdd
    (by filter_upwards [hg_ae, hf_ae] with x htg htf; exact htg.sub htf)).2
  have h2' : ∫ x, g₀ x ∂μ - ∫ x, f₀ x ∂μ ≤
      liminf (fun n ↦ ∫ x, g n x ∂μ - ∫ x, f n x ∂μ) atTop := by
    rw [← integral_sub hg₀_int hf₀_int]
    refine h2.trans_eq (congrArg (liminf · atTop) (funext fun n ↦ ?_))
    exact integral_sub (hg_int n) (hf_int n)
  refine ⟨hf₀_int, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  have hev_lo : ∀ᶠ n in atTop, ∫ x, f₀ x ∂μ - ε < ∫ x, f n x ∂μ :=
    eventually_lt_of_lt_liminf (lt_of_lt_of_le (sub_lt_self _ hε) h1)
      (isBoundedUnder_of ⟨0, fun n ↦ integral_nonneg_of_ae (hf_nn n)⟩)
  have hev_hi_diff : ∀ᶠ n in atTop,
      (∫ x, g₀ x ∂μ - ∫ x, f₀ x ∂μ) - ε / 2 < (∫ x, g n x ∂μ) - (∫ x, f n x ∂μ) :=
    eventually_lt_of_lt_liminf (lt_of_lt_of_le (sub_lt_self _ (half_pos hε)) h2')
      (isBoundedUnder_of ⟨0, fun n ↦ by
        rw [← integral_sub (hg_int n) (hf_int n)]
        exact integral_nonneg_of_ae ((hfg n).mono fun _ h ↦ sub_nonneg.2 h)⟩)
  have hev_g : ∀ᶠ n in atTop, ∫ x, g n x ∂μ < ∫ x, g₀ x ∂μ + ε / 2 :=
    hg_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))
  filter_upwards [hev_lo, hev_hi_diff, hev_g] with n hlo hdiff hg
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Convexity-scaling epsilon growth bound**: under uniform scaling `(ℓ, m)` (`0 < ℓ ≤ m`),
for every `ε > 0`, there exists `C > 0` such that
`Φ x ‖a + b‖ - Φ x ‖a‖ ≤ ε * Φ x ‖a‖ + C * Φ x ‖b‖`. -/
theorem musielak_add_sub_le_eps {X E : Type*} [MeasurableSpace X] [SeminormedAddCommGroup E]
    {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ) {ℓ m : ℝ} (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hsc : HasUniformScalingBoundsOn Set.univ Φ ℓ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ x : X, ∀ a b : E, Φ x ‖a + b‖ - Φ x ‖a‖ ≤ ε * Φ x ‖a‖ + C * Φ x ‖b‖ := by
  have hm_pos : 0 < m := hℓ.trans_le hℓm
  have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 - m)) 1 :=
    Real.continuousAt_rpow_const 1 (1 - m) (Or.inl one_ne_zero)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.1 hcont ε hε
  let θ : ℝ := min (1 / 2) (δ / 2)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (half_pos hδ)
  have hθ_lt1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1θ_pos : 0 < 1 - θ := sub_pos.2 hθ_lt1
  have h1θ_le1 : 1 - θ ≤ 1 := sub_le_self 1 hθ_pos.le
  have hpow_1θ : (1 - θ) ^ (1 - m) ≤ 1 + ε := by
    have hdist : dist (1 - θ) 1 < δ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hθ_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hval := hδ_ball hdist
    rw [Real.dist_eq, Real.one_rpow, abs_lt] at hval
    linarith
  let C : ℝ := θ ^ (1 - m)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hθ_pos _
  refine ⟨C, hC_pos, fun x a b ↦ ?_⟩
  have hconv := (hΦ.isNFunction x).convexOn.2 (mem_univ (‖a‖ / (1 - θ))) (mem_univ (‖b‖ / θ))
    h1θ_pos.le hθ_pos.le (by ring)
  simp only [smul_eq_mul] at hconv
  have harg : (1 - θ) * (‖a‖ / (1 - θ)) + θ * (‖b‖ / θ) = ‖a‖ + ‖b‖ := by
    field_simp [h1θ_pos.ne', hθ_pos.ne']
  rw [harg] at hconv
  have hmono : Φ x ‖a + b‖ ≤ Φ x (‖a‖ + ‖b‖) :=
    (hΦ.isNFunction x).strictMonoOn_Ici.monotoneOn (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_add_le a b)
  have h1θ_ge1 : 1 ≤ (1 - θ)⁻¹ := (one_le_inv₀ h1θ_pos).2 h1θ_le1
  have hθ_inv_ge1 : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ_pos).2 hθ_lt1.le
  have hsc_a := (hasScalingBounds_iff.1 (hsc x (mem_univ x)) ‖a‖ (norm_nonneg a)
    (1 - θ)⁻¹ (inv_nonneg.2 h1θ_pos.le)).2
  rw [simonenkoUpper_of_one_le hℓm h1θ_ge1, mul_comm ‖a‖, ← div_eq_inv_mul] at hsc_a
  have hsc_b := (hasScalingBounds_iff.1 (hsc x (mem_univ x)) ‖b‖ (norm_nonneg b)
    θ⁻¹ (inv_nonneg.2 hθ_pos.le)).2
  rw [simonenkoUpper_of_one_le hℓm hθ_inv_ge1, mul_comm ‖b‖, ← div_eq_inv_mul] at hsc_b
  have heq1 : (1 - θ) * ((1 - θ)⁻¹ ^ m) = (1 - θ) ^ (1 - m) := by
    rw [Real.inv_rpow h1θ_pos.le, ← Real.rpow_neg h1θ_pos.le]
    conv_lhs => arg 1; rw [← Real.rpow_one (1 - θ)]
    rw [← Real.rpow_add h1θ_pos, show (1 : ℝ) + (-m) = 1 - m by ring]
  have heq2 : θ * (θ⁻¹ ^ m) = θ ^ (1 - m) := by
    rw [Real.inv_rpow hθ_pos.le, ← Real.rpow_neg hθ_pos.le]
    conv_lhs => arg 1; rw [← Real.rpow_one θ]
    rw [← Real.rpow_add hθ_pos, show (1 : ℝ) + (-m) = 1 - m by ring]
  have hΦa_nn : 0 ≤ Φ x ‖a‖ := (hΦ.isNFunction x).nonneg _
  calc Φ x ‖a + b‖ - Φ x ‖a‖
      ≤ Φ x (‖a‖ + ‖b‖) - Φ x ‖a‖ := sub_le_sub_right hmono _
    _ ≤ ((1 - θ) * Φ x (‖a‖ / (1 - θ)) + θ * Φ x (‖b‖ / θ)) - Φ x ‖a‖ :=
        sub_le_sub_right hconv _
    _ ≤ ((1 - θ) * ((1 - θ)⁻¹ ^ m * Φ x ‖a‖) + θ * (θ⁻¹ ^ m * Φ x ‖b‖)) - Φ x ‖a‖ := by
        gcongr
    _ = ((1 - θ) ^ (1 - m) - 1) * Φ x ‖a‖ + C * Φ x ‖b‖ := by
        rw [← mul_assoc, ← mul_assoc, heq1, heq2]; dsimp [C]; ring
    _ ≤ ε * Φ x ‖a‖ + C * Φ x ‖b‖ := by
        gcongr; linarith

private lemma musielak_sub_le_const_mul_add {X E : Type*} [MeasurableSpace X]
    [SeminormedAddCommGroup E] {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ)
    {ℓ m : ℝ} (hsc : HasUniformScalingBoundsOn Set.univ Φ ℓ m)
    (x : X) (a b : E) :
    Φ x ‖a - b‖ ≤ simonenkoUpper ℓ m 2 * (Φ x ‖a‖ + Φ x ‖b‖) := by
  have hK_nn : 0 ≤ simonenkoUpper ℓ m 2 := simonenkoUpper_nonneg _ _ zero_le_two
  have hconv := (hΦ.isNFunction x).convexOn.2
    (mem_univ (2 * ‖a‖)) (mem_univ (2 * ‖b‖))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hhalf : (1 / 2 : ℝ) * (2 * ‖a‖) + (1 / 2 : ℝ) * (2 * ‖b‖) = ‖a‖ + ‖b‖ := by ring
  rw [hhalf] at hconv
  have hmono := (hΦ.isNFunction x).strictMonoOn_Ici.monotoneOn (norm_nonneg _)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_sub_le a b)
  have h2a := (hasScalingBounds_iff.1 (hasUniformScalingBoundsOn_iff.1 hsc x (mem_univ x))
    ‖a‖ (norm_nonneg _) 2 zero_le_two).2
  have h2b := (hasScalingBounds_iff.1 (hasUniformScalingBoundsOn_iff.1 hsc x (mem_univ x))
    ‖b‖ (norm_nonneg _) 2 zero_le_two).2
  rw [mul_comm ‖a‖ 2] at h2a
  rw [mul_comm ‖b‖ 2] at h2b
  calc Φ x ‖a - b‖ ≤ Φ x (‖a‖ + ‖b‖) := hmono
    _ ≤ (1 / 2 : ℝ) * Φ x (2 * ‖a‖) + (1 / 2 : ℝ) * Φ x (2 * ‖b‖) := hconv
    _ ≤ (1 / 2 : ℝ) * (simonenkoUpper ℓ m 2 * Φ x ‖a‖) +
        (1 / 2 : ℝ) * (simonenkoUpper ℓ m 2 * Φ x ‖b‖) := by gcongr
    _ ≤ simonenkoUpper ℓ m 2 * (Φ x ‖a‖ + Φ x ‖b‖) := by
        have ha0 : 0 ≤ simonenkoUpper ℓ m 2 * Φ x ‖a‖ :=
          mul_nonneg hK_nn ((hΦ.isNFunction x).nonneg _)
        have hb0 : 0 ≤ simonenkoUpper ℓ m 2 * Φ x ‖b‖ :=
          mul_nonneg hK_nn ((hΦ.isNFunction x).nonneg _)
        linarith

private lemma integrable_musielak_sub {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ)
    {ℓ m : ℝ} (hsc : HasUniformScalingBoundsOn Set.univ Φ ℓ m)
    {f g : X → E} (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf_int : Integrable (fun x ↦ Φ x ‖f x‖) μ)
    (hg_int : Integrable (fun x ↦ Φ x ‖g x‖) μ) :
    Integrable (fun x ↦ Φ x ‖f x - g x‖) μ := by
  let K : ℝ := simonenkoUpper ℓ m 2
  have hK_nn : 0 ≤ K := simonenkoUpper_nonneg _ _ zero_le_two
  refine ((hf_int.add hg_int).const_mul K).mono'
    (hΦ.aestronglyMeasurable_comp (hf_meas.sub hg_meas).norm)
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg ((hΦ.isNFunction x).nonneg _)]
  exact musielak_sub_le_const_mul_add hΦ hsc x (f x) (g x)

/-- **Musielak Brézis--Lieb lemma**: under uniform scaling bounds `(ℓ, m)` (`0 < ℓ ≤ m`), if
`u_n → u₀` a.e. and `∫ Φ_x(‖u_n x‖) dμ` is uniformly bounded, then `x ↦ Φ_x(‖u₀ x‖)` is
integrable and `∫ |Φ_x(‖u_n x‖) - Φ_x(‖u_n x - u₀ x‖) - Φ_x(‖u₀ x‖)| dμ → 0`. -/
theorem tendsto_integral_abs_musielak_sub {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ)
    {ℓ m : ℝ} (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hsc : HasUniformScalingBoundsOn Set.univ Φ ℓ m)
    {u : ℕ → X → E} {u₀ : X → E}
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) μ)
    (hu_int : ∀ n, Integrable (fun x ↦ Φ x ‖u n x‖) μ)
    (hu_bdd : ∃ C : ℝ, ∀ n, ∫ x, Φ x ‖u n x‖ ∂μ ≤ C)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x))) :
    Integrable (fun x ↦ Φ x ‖u₀ x‖) μ ∧
      Tendsto (fun n ↦ ∫ x, |Φ x ‖u n x‖ - Φ x ‖u n x - u₀ x‖ - Φ x ‖u₀ x‖| ∂μ) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hu_bdd
  have hu0_meas : AEStronglyMeasurable u₀ μ := aestronglyMeasurable_of_tendsto_ae atTop hu_meas hae
  have hu0_int : Integrable (fun x ↦ Φ x ‖u₀ x‖) μ := by
    refine (integral_le_liminf_of_nonneg_ae
      (fun n ↦ hΦ.aestronglyMeasurable_comp (hu_meas n).norm)
      (fun _ ↦ Eventually.of_forall fun x ↦ (hΦ.isNFunction x).nonneg _)
      hu_int ⟨M, hM⟩ ?_).1
    filter_upwards [hae] with x hx
    exact ((hΦ.isNFunction x).continuous.tendsto ‖u₀ x‖).comp hx.norm
  have hsub_int : ∀ n, Integrable (fun x ↦ Φ x ‖u n x - u₀ x‖) μ := fun n ↦
    integrable_musielak_sub hΦ hsc (hu_meas n) hu0_meas (hu_int n) hu0_int
  have habs_int : ∀ n, Integrable (fun x ↦ |Φ x ‖u n x‖ - Φ x ‖u n x - u₀ x‖ - Φ x ‖u₀ x‖|) μ :=
    fun n ↦ (((hu_int n).sub (hsub_int n)).sub hu0_int).abs
  refine ⟨hu0_int, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  let M_pos : ℝ := max M 0 + 1
  have hM_pos : 0 < M_pos := by dsimp [M_pos]; positivity
  let η : ℝ := min (1 / 2) (ε / (4 * M_pos))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 2 := min_le_left _ _
  obtain ⟨Cη, hCη_pos, hη_bd⟩ := musielak_add_sub_le_eps (E := E) hΦ hℓ hℓm hsc hη_pos
  let C_rem : ℝ := 2 * Cη + 2
  have hC_rem_pos : 0 < C_rem := by dsimp [C_rem]; positivity
  have hpt : ∀ n x, |Φ x ‖u n x‖ - Φ x ‖u n x - u₀ x‖ - Φ x ‖u₀ x‖| ≤
      2 * η * Φ x ‖u n x‖ + C_rem * Φ x ‖u₀ x‖ := fun n x ↦ by
    have h1 := hη_bd x (u n x - u₀ x) (u₀ x)
    rw [sub_add_cancel] at h1
    have h2 := hη_bd x (u n x) (-u₀ x)
    rw [← sub_eq_add_neg, norm_neg] at h2
    have hΦn_nn : 0 ≤ Φ x ‖u n x‖ := (hΦ.isNFunction x).nonneg _
    have hΦ0_nn : 0 ≤ Φ x ‖u₀ x‖ := (hΦ.isNFunction x).nonneg _
    have hsub_nn : 0 ≤ Φ x ‖u n x - u₀ x‖ := (hΦ.isNFunction x).nonneg _
    have h1' : Φ x ‖u n x‖ - Φ x ‖u n x - u₀ x‖ ≤
        (η + η * η) * Φ x ‖u n x‖ + (η * Cη + Cη) * Φ x ‖u₀ x‖ := by
      have hsub_le : Φ x ‖u n x - u₀ x‖ ≤ (1 + η) * Φ x ‖u n x‖ + Cη * Φ x ‖u₀ x‖ := by linarith
      nlinarith
    have hηη : η + η * η ≤ 2 * η := by nlinarith
    have hηC : η * Cη + Cη ≤ 2 * Cη := by nlinarith
    have h_diff_abs : |Φ x ‖u n x‖ - Φ x ‖u n x - u₀ x‖| ≤
        2 * η * Φ x ‖u n x‖ + 2 * Cη * Φ x ‖u₀ x‖ := by
      rw [abs_le]
      constructor
      · linarith [mul_nonneg hη_pos.le hΦn_nn, mul_nonneg hCη_pos.le hΦ0_nn]
      · nlinarith
    calc |Φ x ‖u n x‖ - Φ x ‖u n x - u₀ x‖ - Φ x ‖u₀ x‖|
        ≤ |Φ x ‖u n x‖ - Φ x ‖u n x - u₀ x‖| + |Φ x ‖u₀ x‖| := abs_sub _ _
      _ = |Φ x ‖u n x‖ - Φ x ‖u n x - u₀ x‖| + Φ x ‖u₀ x‖ := by
          rw [abs_of_nonneg hΦ0_nn]
      _ ≤ (2 * η * Φ x ‖u n x‖ + 2 * Cη * Φ x ‖u₀ x‖) + Φ x ‖u₀ x‖ := by linarith
      _ ≤ 2 * η * Φ x ‖u n x‖ + C_rem * Φ x ‖u₀ x‖ := by
          dsimp [C_rem]; linarith
  let W : ℕ → X → ℝ := fun n x ↦
    max 0 (|Φ x ‖u n x‖ - Φ x ‖u n x - u₀ x‖ - Φ x ‖u₀ x‖| - 2 * η * Φ x ‖u n x‖)
  have hW_meas : ∀ n, AEStronglyMeasurable (W n) μ := fun n ↦
    ((continuous_const.max continuous_id).comp_aestronglyMeasurable
      ((habs_int n).aestronglyMeasurable.sub ((hu_int n).const_mul _).aestronglyMeasurable))
  have hW_bound : ∀ n, ∀ᵐ x ∂μ, ‖W n x‖ ≤ C_rem * Φ x ‖u₀ x‖ := fun n ↦
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le (mul_nonneg hC_rem_pos.le ((hΦ.isNFunction x).nonneg _)) (by linarith [hpt n x])
  have hW_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ W n x) atTop (𝓝 0) := by
    filter_upwards [hae] with x hx
    have ht1 : Tendsto (fun n ↦ Φ x ‖u n x‖) atTop (𝓝 (Φ x ‖u₀ x‖)) :=
      ((hΦ.isNFunction x).continuous.tendsto _).comp hx.norm
    have ht2 : Tendsto (fun n ↦ Φ x ‖u n x - u₀ x‖) atTop (𝓝 0) := by
      have hsub0 : Tendsto (fun n ↦ ‖u n x - u₀ x‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.1 hx
      simpa [Function.comp_def, (hΦ.isNFunction x).map_zero] using
        Tendsto.comp ((hΦ.isNFunction x).continuous.tendsto 0) hsub0
    have ht3 : Tendsto
        (fun n ↦ |Φ x ‖u n x‖ - Φ x ‖u n x - u₀ x‖ - Φ x ‖u₀ x‖| - 2 * η * Φ x ‖u n x‖)
        atTop (𝓝 (-(2 * η * Φ x ‖u₀ x‖))) := by
      simpa using ((ht1.sub ht2).sub (tendsto_const_nhds (x := Φ x ‖u₀ x‖))).abs.sub
        ((tendsto_const_nhds (x := 2 * η)).mul ht1)
    have hmax := (tendsto_const_nhds (x := (0 : ℝ))).max ht3
    have hneg_le : -(2 * η * Φ x ‖u₀ x‖) ≤ 0 := by
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * η) ((hΦ.isNFunction x).nonneg ‖u₀ x‖)]
    rwa [max_eq_left hneg_le] at hmax
  have hW_lim : Tendsto (fun n ↦ ∫ x, W n x ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun x ↦ C_rem * Φ x ‖u₀ x‖)
      hW_meas (hu0_int.const_mul C_rem) hW_bound hW_ae
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hW_lim (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hWn_int : Integrable (W n) μ :=
    (hu0_int.const_mul C_rem).mono' (hW_meas n) (hW_bound n)
  have hW_pos : ∫ x, W n x ∂μ < ε / 2 := by
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x ↦ le_max_left _ _)] at h1
    exact h1
  have htri : ∀ x, |Φ x ‖u n x‖ - Φ x ‖u n x - u₀ x‖ - Φ x ‖u₀ x‖| ≤
      W n x + 2 * η * Φ x ‖u n x‖ := fun x ↦ by
    have hle := le_max_right (0 : ℝ)
      (|Φ x ‖u n x‖ - Φ x ‖u n x - u₀ x‖ - Φ x ‖u₀ x‖| - 2 * η * Φ x ‖u n x‖)
    linarith
  have hint_le : ∫ x, |Φ x ‖u n x‖ - Φ x ‖u n x - u₀ x‖ - Φ x ‖u₀ x‖| ∂μ ≤
      (∫ x, W n x ∂μ) + 2 * η * ∫ x, Φ x ‖u n x‖ ∂μ := by
    calc ∫ x, |Φ x ‖u n x‖ - Φ x ‖u n x - u₀ x‖ - Φ x ‖u₀ x‖| ∂μ
        ≤ ∫ x, (W n x + 2 * η * Φ x ‖u n x‖) ∂μ :=
          integral_mono (habs_int n) (hWn_int.add ((hu_int n).const_mul _)) htri
      _ = (∫ x, W n x ∂μ) + 2 * η * ∫ x, Φ x ‖u n x‖ ∂μ := by
          rw [integral_add hWn_int ((hu_int n).const_mul _), integral_const_mul]
  have h2ηM : 2 * η * ∫ x, Φ x ‖u n x‖ ∂μ ≤ ε / 2 := by
    have hη_bd2 : η ≤ ε / (4 * M_pos) := min_le_right _ _
    have hint_nn : 0 ≤ ∫ x, Φ x ‖u n x‖ ∂μ :=
      integral_nonneg fun x ↦ (hΦ.isNFunction x).nonneg _
    have hMn : ∫ x, Φ x ‖u n x‖ ∂μ ≤ M_pos :=
      (hM n).trans (by dsimp [M_pos]; linarith [le_max_left M 0])
    calc 2 * η * ∫ x, Φ x ‖u n x‖ ∂μ
        ≤ 2 * (ε / (4 * M_pos)) * M_pos := by gcongr
      _ = ε / 2 := by field_simp [hM_pos.ne']; norm_num
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  linarith

/-- Corollary of Musielak Brézis--Lieb: `u_n → u₀` a.e. and `∫ Φ_x(‖u_n‖) dμ → ∫ Φ_x(‖u₀‖) dμ`
imply `∫ Φ_x(‖u_n - u₀‖) dμ → 0`. -/
theorem tendsto_integral_musielak_sub {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ)
    {ℓ m : ℝ} (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hsc : HasUniformScalingBoundsOn Set.univ Φ ℓ m)
    {u : ℕ → X → E} {u₀ : X → E}
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) μ)
    (hu_int : ∀ n, Integrable (fun x ↦ Φ x ‖u n x‖) μ)
    (hu_bdd : ∃ C : ℝ, ∀ n, ∫ x, Φ x ‖u n x‖ ∂μ ≤ C)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x)))
    (hlim : Tendsto (fun n ↦ ∫ x, Φ x ‖u n x‖ ∂μ) atTop (𝓝 (∫ x, Φ x ‖u₀ x‖ ∂μ))) :
    Tendsto (fun n ↦ ∫ x, Φ x ‖u n x - u₀ x‖ ∂μ) atTop (𝓝 0) := by
  obtain ⟨hu0_int, hbl⟩ :=
    tendsto_integral_abs_musielak_sub hΦ hℓ hℓm hsc hu_meas hu_int hu_bdd hae
  have hu0_meas : AEStronglyMeasurable u₀ μ := aestronglyMeasurable_of_tendsto_ae atTop hu_meas hae
  have hsub_int : ∀ n, Integrable (fun x ↦ Φ x ‖u n x - u₀ x‖) μ := fun n ↦
    integrable_musielak_sub hΦ hsc (hu_meas n) hu0_meas (hu_int n) hu0_int
  have hdiff : Tendsto
      (fun n ↦ (∫ x, Φ x ‖u n x‖ ∂μ - ∫ x, Φ x ‖u₀ x‖ ∂μ) - ∫ x, Φ x ‖u n x - u₀ x‖ ∂μ)
      atTop (𝓝 0) := by
    have heq : ∀ n, (∫ x, Φ x ‖u n x‖ ∂μ - ∫ x, Φ x ‖u₀ x‖ ∂μ) - ∫ x, Φ x ‖u n x - u₀ x‖ ∂μ =
        ∫ x, (Φ x ‖u n x‖ - Φ x ‖u n x - u₀ x‖ - Φ x ‖u₀ x‖) ∂μ := fun n ↦ by
      have h1 := integral_sub (hu_int n) (hsub_int n)
      have h2 := integral_sub ((hu_int n).sub (hsub_int n)) hu0_int
      simp only [Pi.sub_apply] at h1 h2
      linarith
    simp_rw [heq]
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbl
    rw [Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _))
  have hl : Tendsto (fun n ↦ ∫ x, Φ x ‖u n x‖ ∂μ - ∫ x, Φ x ‖u₀ x‖ ∂μ) atTop (𝓝 0) := by
    simpa [sub_self] using hlim.sub (tendsto_const_nhds (x := ∫ x, Φ x ‖u₀ x‖ ∂μ))
  simpa using hl.sub hdiff

/-- **Continuity of the Musielak modular integral**: under uniform scaling `(ℓ, m)` (`0 < ℓ ≤ m`),
norm convergence `u i → u₀` in `MusielakOrliczSpace E Φ μ` implies
`musielakIntegral Φ (u i) μ → musielakIntegral Φ u₀ μ`. -/
theorem tendsto_musielakIntegral_of_tendsto {X E : Type*} {ι : Type*} {l : Filter ι}
    [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X} {Φ : X → ℝ → ℝ}
    [hΦ : Fact (IsGenNFunction Φ)] {ℓ m : ℝ} (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hsc : HasUniformScalingBoundsOn Set.univ Φ ℓ m)
    {u : ι → MusielakOrliczSpace E Φ μ} {u₀ : MusielakOrliczSpace E Φ μ}
    (hu : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun i ↦ musielakIntegral Φ (u i) μ) l (𝓝 (musielakIntegral Φ u₀ μ)) := by
  have hmod0 : Tendsto (fun i ↦ musielakIntegral Φ (u i - u₀) μ) l (𝓝 0) :=
    (MusielakOrliczSpace.tendsto_norm_zero_iff_tendsto_musielakIntegral_zero
      hℓ hℓm hsc (fun i ↦ u i - u₀)).1
      (tendsto_iff_norm_sub_tendsto_zero.1 hu)
  have hJ0_nn : 0 ≤ musielakIntegral Φ u₀ μ := musielakIntegral_nonneg hΦ.out (⇑u₀) μ
  have hu0_int : Integrable (fun x ↦ Φ x ‖u₀ x‖) μ :=
    integrable_of_memGenMusielakOrlicz hΦ.out hsc (MusielakOrliczSpace.memGenMusielakOrlicz u₀)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let J0 : ℝ := musielakIntegral Φ u₀ μ + 1
  have hJ0_pos : 0 < J0 := by dsimp [J0]; linarith
  let η : ℝ := min (1 / 2) (ε / (4 * J0))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 2 := min_le_left _ _
  obtain ⟨Cη, hCη_pos, hη_bd⟩ := musielak_add_sub_le_eps (E := E) hΦ.out hℓ hℓm hsc hη_pos
  have hbd_ev := hmod0.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / (4 * Cη) by positivity))
  filter_upwards [hbd_ev] with i hi
  have hui_int : Integrable (fun x ↦ Φ x ‖u i x‖) μ :=
    integrable_of_memGenMusielakOrlicz hΦ.out hsc (MusielakOrliczSpace.memGenMusielakOrlicz (u i))
  have hsub_int : Integrable (fun x ↦ Φ x ‖(u i - u₀) x‖) μ :=
    integrable_of_memGenMusielakOrlicz hΦ.out hsc
      (MusielakOrliczSpace.memGenMusielakOrlicz (u i - u₀))
  have hdiff_le : ∀ᵐ x ∂μ,
      Φ x ‖u i x‖ - Φ x ‖u₀ x‖ ≤ η * Φ x ‖u₀ x‖ + Cη * Φ x ‖(u i - u₀) x‖ ∧
      Φ x ‖u₀ x‖ - Φ x ‖u i x‖ ≤ 2 * η * Φ x ‖u₀ x‖ + 2 * Cη * Φ x ‖(u i - u₀) x‖ := by
    filter_upwards [MusielakOrliczSpace.coeFn_sub (u i) u₀] with x hx
    have hnorm : ‖u i x - u₀ x‖ = ‖(u i - u₀) x‖ := by rw [hx, Pi.sub_apply]
    have ha := hη_bd x (u₀ x) (u i x - u₀ x)
    rw [add_sub_cancel, hnorm] at ha
    have hb := hη_bd x (u i x) (u₀ x - u i x)
    rw [add_sub_cancel, show ‖u₀ x - u i x‖ = ‖(u i - u₀) x‖ by rw [norm_sub_rev, hnorm]] at hb
    refine ⟨ha, by nlinarith⟩
  have hint_pos : musielakIntegral Φ (u i) μ - musielakIntegral Φ u₀ μ ≤
      η * musielakIntegral Φ u₀ μ + Cη * musielakIntegral Φ (u i - u₀) μ := by
    have h1 := integral_mono_ae (hui_int.sub hu0_int)
      ((hu0_int.const_mul η).add (hsub_int.const_mul Cη)) (hdiff_le.mono fun _ h ↦ h.1)
    have hL := integral_sub hui_int hu0_int
    have hR := integral_add (hu0_int.const_mul η) (hsub_int.const_mul Cη)
    simp only [Pi.sub_apply, Pi.add_apply, integral_const_mul] at h1 hL hR
    rw [musielakIntegral_def, musielakIntegral_def, musielakIntegral_def]
    linarith
  have hint_neg : musielakIntegral Φ u₀ μ - musielakIntegral Φ (u i) μ ≤
      2 * η * musielakIntegral Φ u₀ μ + 2 * Cη * musielakIntegral Φ (u i - u₀) μ := by
    have h2 := integral_mono_ae (hu0_int.sub hui_int)
      ((hu0_int.const_mul (2 * η)).add (hsub_int.const_mul (2 * Cη)))
      (hdiff_le.mono fun _ h ↦ h.2)
    have hL := integral_sub hu0_int hui_int
    have hR := integral_add (hu0_int.const_mul (2 * η)) (hsub_int.const_mul (2 * Cη))
    simp only [Pi.sub_apply, Pi.add_apply, integral_const_mul] at h2 hL hR
    rw [musielakIntegral_def, musielakIntegral_def, musielakIntegral_def]
    linarith
  have h1 : 2 * η * musielakIntegral Φ u₀ μ < ε / 2 := by
    have hη2 : η ≤ ε / (4 * J0) := min_le_right _ _
    have hlt1 : 2 * (ε / (4 * J0)) * musielakIntegral Φ u₀ μ <
        2 * (ε / (4 * J0)) * J0 :=
      mul_lt_mul_of_pos_left (by dsimp [J0]; linarith) (by positivity)
    have hle1 : 2 * η * musielakIntegral Φ u₀ μ ≤
        2 * (ε / (4 * J0)) * musielakIntegral Φ u₀ μ := by gcongr
    have heq : 2 * (ε / (4 * J0)) * J0 = ε / 2 := by field_simp [hJ0_pos.ne']; norm_num
    linarith
  have h2 : 2 * Cη * musielakIntegral Φ (u i - u₀) μ < ε / 2 := by
    have hlt2 := mul_lt_mul_of_pos_left hi (by positivity : 0 < 2 * Cη)
    have heq : 2 * Cη * (ε / (4 * Cη)) = ε / 2 := by field_simp [hCη_pos.ne']; norm_num
    linarith
  have hJsub_nn : 0 ≤ musielakIntegral Φ (u i - u₀) μ :=
    musielakIntegral_nonneg hΦ.out (⇑(u i - u₀)) μ
  rw [Real.dist_eq, abs_lt]
  constructor
  · nlinarith [mul_nonneg hη_pos.le hJ0_nn, mul_nonneg hCη_pos.le hJsub_nn]
  · nlinarith [mul_nonneg hη_pos.le hJ0_nn, mul_nonneg hCη_pos.le hJsub_nn]

/-- **Brézis--Lieb norm convergence in `MusielakOrliczSpace`**: under uniform scaling bounds
`(ℓ, m)` (`0 < ℓ ≤ m`), a.e. convergence `u_n → u₀` and modular convergence
`musielakIntegral Φ (u_n) μ → musielakIntegral Φ u₀ μ` imply norm convergence `u_n → u₀`
in `MusielakOrliczSpace E Φ μ`. -/
theorem MusielakOrliczSpace.tendsto_of_ae_of_tendsto_musielakIntegral {X E : Type*}
    [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X} {Φ : X → ℝ → ℝ}
    [hΦ : Fact (IsGenNFunction Φ)] {ℓ m : ℝ} (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hsc : HasUniformScalingBoundsOn Set.univ Φ ℓ m)
    {u : ℕ → MusielakOrliczSpace E Φ μ} {u₀ : MusielakOrliczSpace E Φ μ}
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x)))
    (hlim : Tendsto (fun n ↦ musielakIntegral Φ (u n) μ) atTop
      (𝓝 (musielakIntegral Φ u₀ μ))) :
    Tendsto u atTop (𝓝 u₀) := by
  have hbdd : ∃ C : ℝ, ∀ n, ∫ x, Φ x ‖u n x‖ ∂μ ≤ C := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim 1 zero_lt_one
    refine ⟨max (|musielakIntegral Φ u₀ μ| + 1)
      ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
        fun k ↦ |musielakIntegral Φ (u k) μ|), fun n ↦ ?_⟩
    change musielakIntegral Φ (u n) μ ≤ _
    by_cases hn : N ≤ n
    · have h1 := hN n hn
      rw [Real.dist_eq, abs_lt] at h1
      have h2 := le_abs_self (musielakIntegral Φ u₀ μ)
      linarith [le_max_left (|musielakIntegral Φ u₀ μ| + 1)
        ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
          fun k ↦ |musielakIntegral Φ (u k) μ|)]
    · push Not at hn
      exact (le_abs_self _).trans ((Finset.le_sup' (fun k ↦ |musielakIntegral Φ (u k) μ|)
        (Finset.mem_range.2 (Nat.lt_succ_of_lt hn))).trans (le_max_right _ _))
  have hsub_lim : Tendsto (fun n ↦ musielakIntegral Φ (u n - u₀) μ) atTop (𝓝 0) := by
    have h0 := tendsto_integral_musielak_sub hΦ.out hℓ hℓm hsc
      (fun n ↦ MusielakOrliczSpace.aestronglyMeasurable (u n))
      (fun n ↦ integrable_of_memGenMusielakOrlicz hΦ.out hsc
        (MusielakOrliczSpace.memGenMusielakOrlicz (u n)))
      hbdd hae hlim
    refine h0.congr fun n ↦ ?_
    exact musielakIntegral_congr_norm_ae
      ((MusielakOrliczSpace.coeFn_sub (u n) u₀).symm.mono fun x hx ↦ by
        rw [← hx, Pi.sub_apply])
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact (MusielakOrliczSpace.tendsto_norm_zero_iff_tendsto_musielakIntegral_zero
    hℓ hℓm hsc (fun n ↦ u n - u₀)).2 hsub_lim

end PrattAndBrezisLieb

end MeasureTheory
