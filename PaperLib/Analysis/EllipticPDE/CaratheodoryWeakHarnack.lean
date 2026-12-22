/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.CaratheodoryKato
public import Mathlib.MeasureTheory.Function.EssSup

import PaperLib.Analysis.EllipticPDE.CaratheodoryMoser
import PaperLib.Analysis.NonlinearPotentialPDE.MoserCaccioppoli
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-!
# Scale-Invariant Weak Harnack Inequality for Carathéodory `p`-Elliptic Supersolutions

Under standard Lean axioms, this module proves Moser's / Trudinger's scale-invariant weak Harnack
inequality for local weak supersolutions $-\mathrm{div}\, A(x, \nabla u) \ge a$ of Carathéodory
$p$-elliptic inequalities across the full range $1 < p < \infty$:

1. **Small-ball weak Harnack inequality** (`caratheodory_smallBall_weakHarnack`): combining the
   logarithmic BMO + John–Nirenberg crossover, negative Moser iteration (`L^{q₀} → L^∞`),
   constant-level truncation `min u k` (`caratheodory_supersol_min_const`), positive Moser
   iteration, and monotone convergence as `k → ∞` and `ε → 0⁺`, for every `q > 0` satisfying
   `p < N → q < N * (p - 1) / (N - p)` and every ball `B(y, 16 √N ρ) ⊆ Ω` on which `u ≥ 0` and
   `a ≥ 0` a.e.,
   `(⨍⁻ x in B(y, 2 ρ), ENNReal.ofReal (u x) ^ q) ^ (1 / q) ≤
     ENNReal.ofReal C_WH * ENNReal.ofReal (essInf u (volume.restrict (B(y, ρ))))`.
2. **Global scale-invariant weak Harnack inequality and positivity dichotomy**:
   - `caratheodory_weakHarnack_global`: on `⊤ : Opens ℝ^[N]`, directly specializing
     `caratheodory_smallBall_weakHarnack` yields the scale-invariant `B(x₀, 2 r) → B(x₀, r)` weak
     Harnack inequality for all `r > 0` and `0 < q < N * (p - 1) / (N - p)` (when `p < N`, or
     any `q > 0` when `N ≤ p`), together with the integral `L^q` form
     `caratheodory_weakHarnack_global_real`.
   - `caratheodory_ae_pos_of_not_ae_zero`: deduces positivity of `essInf u` on every ball
     `B(0, r)` and hence `u > 0` a.e. on `ℝ^[N]` for any non-zero nonnegative global
     supersolution.
3. **Non-vacuity and sharpness witnesses**: `exists_caratheodory_weakHarnack_witness`,
   `not_caratheodory_weakHarnack_without_nonneg_rhs`, and
   `not_caratheodory_weakHarnack_without_lower_bound`.

## Main declarations

* `EllipticPDE.caratheodory_smallBall_weakHarnack`
* `EllipticPDE.caratheodory_weakHarnack_global`
* `EllipticPDE.caratheodory_weakHarnack_global_real`
* `EllipticPDE.caratheodory_ae_pos_of_not_ae_zero`
* `EllipticPDE.exists_caratheodory_weakHarnack_witness`
* `EllipticPDE.not_caratheodory_weakHarnack_without_nonneg_rhs`
* `EllipticPDE.not_caratheodory_weakHarnack_without_lower_bound`

## References

* A. A. Kon'kov, A. E. Shishkov, *On global solutions of quasilinear second-order elliptic
  inequalities*, arXiv:2401.07095 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace EllipticPDE

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)

/-! ### 1. Exponents, Essential Infimum, and `L^q` Monotonicity Helpers -/

section Helpers

private lemma exists_sub_one_gamma_sobolev {N : ℕ} [NeZero N] {p q : ℝ} (hp1 : 1 < p)
    (hqp : p - 1 ≤ q) (hq_hi : p < (N : ℝ) → q < (p - 1) * (N : ℝ) / ((N : ℝ) - p)) :
    ∃ γ : ℝ, 0 < γ ∧ γ < p - 1 ∧ γ < q ∧ p⁻¹ - (p * (q / γ))⁻¹ < (N : ℝ)⁻¹ := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hq0 : 0 < q := hp1_pos.trans_le hqp
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.one_le (n := N)
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  set δ₀ : ℝ := p / (N : ℝ) - (1 - (p - 1) / q)
  have hδ₀ : 0 < δ₀ := by
    dsimp only [δ₀]
    rcases le_or_gt (N : ℝ) p with hNp | hpN
    · have h1 : 1 ≤ p / (N : ℝ) := (one_le_div hN0).mpr hNp
      have h2 : 0 < (p - 1) / q := div_pos hp1_pos hq0
      linarith
    · have hNp_pos : 0 < (N : ℝ) - p := sub_pos.mpr hpN
      have hq_lt := (lt_div_iff₀ hNp_pos).mp (hq_hi hpN)
      have hdiv : ((N : ℝ) - p) / (N : ℝ) < (p - 1) / q := by
        rw [div_lt_div_iff₀ hN0 hq0]; linarith
      have h1 : ((N : ℝ) - p) / (N : ℝ) = 1 - p / (N : ℝ) := by field_simp [hN0.ne']
      linarith
  set γ : ℝ := (p - 1) - min ((p - 1) / 2) (q * δ₀ / 2)
  have hmin_pos : 0 < min ((p - 1) / 2) (q * δ₀ / 2) := lt_min (by positivity) (by positivity)
  have hγ_pos : 0 < γ := by
    have : min ((p - 1) / 2) (q * δ₀ / 2) ≤ (p - 1) / 2 := min_le_left _ _
    dsimp only [γ]; linarith
  have hγ_lt1 : γ < p - 1 := by dsimp only [γ]; linarith
  have hγ_ltq : γ < q := hγ_lt1.trans_le hqp
  have hsub_le : (p - 1 - γ) / q ≤ δ₀ / 2 := by
    have h1 : p - 1 - γ ≤ q * δ₀ / 2 := by
      dsimp only [γ]; linarith [min_le_right ((p - 1) / 2) (q * δ₀ / 2)]
    rw [div_le_iff₀ hq0]; nlinarith
  have hgap : 1 - γ / q < p / (N : ℝ) := by
    have heq : 1 - γ / q = (1 - (p - 1) / q) + (p - 1 - γ) / q := by ring
    dsimp only [δ₀] at hsub_le; linarith
  have hinv_lt : p⁻¹ - (p * (q / γ))⁻¹ < (N : ℝ)⁻¹ := by
    rw [show p⁻¹ - (p * (q / γ))⁻¹ = (1 - γ / q) / p by field_simp [hp0.ne', hq0.ne', hγ_pos.ne']]
    calc (1 - γ / q) / p < (p / (N : ℝ)) / p := div_lt_div_of_pos_right hgap hp0
      _ = (N : ℝ)⁻¹ := by field_simp [hp0.ne', hN0.ne']
  exact ⟨γ, hγ_pos, hγ_lt1, hγ_ltq, hinv_lt⟩

private lemma isCoboundedUnder_ge_of_neBot {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [hν : (ae ν).NeBot] (f : X → ℝ) :
    IsCoboundedUnder (· ≥ ·) (ae ν) f := by
  by_contra hnot
  have hnat : ∀ n : ℕ, ∀ᵐ z ∂ν, (n : ℝ) ≤ f z := fun n ↦ by
    by_contra h
    refine hnot ⟨(n : ℝ), fun a ha ↦ ?_⟩
    by_contra hna
    exact h (ha.mono fun z hz ↦ (not_le.mp hna).le.trans hz)
  obtain ⟨z, hz⟩ := (ae_all_iff.mpr hnat).exists
  obtain ⟨n, hn⟩ := exists_nat_gt (f z)
  linarith [hz n]

private lemma setLAverage_rpow_le_of_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hS0 : μ S ≠ 0) (hStop : μ S ≠ ⊤) {f : X → ℝ≥0∞}
    (hf : AEMeasurable f (μ.restrict S)) {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) :
    (⨍⁻ x in S, f x ^ q₁ ∂μ) ^ (1 / q₁) ≤ (⨍⁻ x in S, f x ^ q₂ ∂μ) ^ (1 / q₂) := by
  have hq₂ : 0 < q₂ := hq₁.trans_le hq
  rcases eq_or_lt_of_le hq with rfl | hlt
  · exact le_rfl
  let r : ℝ := q₂ / q₁
  let s : ℝ := q₂ / (q₂ - q₁)
  have hconj : r.HolderConjugate s := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hq₁).mpr hlt, ?_⟩
    dsimp only [r, s]; field_simp [hq₁.ne', hq₂.ne', (sub_pos.mpr hlt).ne']; ring
  have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict S) hconj
    (hf.pow_const q₁) (aemeasurable_const (b := (1 : ℝ≥0∞)))
  dsimp only [Pi.mul_apply] at hhol
  have hl : (∫⁻ x in S, f x ^ q₁ * 1 ∂μ) = ∫⁻ x in S, f x ^ q₁ ∂μ := by simp
  have hr1 : (∫⁻ x in S, (f x ^ q₁) ^ r ∂μ) = ∫⁻ x in S, f x ^ q₂ ∂μ := by
    refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [← ENNReal.rpow_mul]; dsimp only [r]; field_simp [hq₁.ne']
  have h1s : (∫⁻ _ in S, (1 : ℝ≥0∞) ^ s ∂μ) ^ (1 / s) = μ S ^ (1 - q₁ / q₂) := by
    simp only [ENNReal.one_rpow, lintegral_const, MeasurableSet.univ, Measure.restrict_apply,
      subset_univ, inf_of_le_right, one_mul, one_div]
    rw [show s⁻¹ = 1 - q₁ / q₂ by dsimp only [s]; field_simp [hq₂.ne', (sub_pos.mpr hlt).ne']]
  rw [hl, hr1, h1s, show 1 / r = q₁ / q₂ by dsimp only [r]; rw [one_div_div]] at hhol
  have havg : ⨍⁻ x in S, f x ^ q₁ ∂μ ≤ (⨍⁻ x in S, f x ^ q₂ ∂μ) ^ (q₁ / q₂) := by
    rw [setLAverage_eq, setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    calc (μ S)⁻¹ * ∫⁻ x in S, f x ^ q₁ ∂μ
        ≤ (μ S)⁻¹ * ((∫⁻ x in S, f x ^ q₂ ∂μ) ^ (q₁ / q₂) * μ S ^ (1 - q₁ / q₂)) :=
          mul_le_mul' le_rfl hhol
      _ = (μ S ^ (-1 : ℝ) * μ S ^ (1 - q₁ / q₂)) * (∫⁻ x in S, f x ^ q₂ ∂μ) ^ (q₁ / q₂) := by
          rw [ENNReal.rpow_neg_one]; ring
      _ = (μ S ^ (-(q₁ / q₂)) * (∫⁻ x in S, f x ^ q₂ ∂μ) ^ (q₁ / q₂)) := by
          rw [← ENNReal.rpow_add _ _ hS0 hStop, show (-1 : ℝ) + (1 - q₁ / q₂) = -(q₁ / q₂) by ring]
      _ = (μ S)⁻¹ ^ (q₁ / q₂) * (∫⁻ x in S, f x ^ q₂ ∂μ) ^ (q₁ / q₂) := by
          rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul, neg_one_mul]
  have hp := ENNReal.rpow_le_rpow havg (show 0 ≤ 1 / q₁ by positivity)
  rw [← ENNReal.rpow_mul,
    show q₁ / q₂ * (1 / q₁) = 1 / q₂ by field_simp [hq₁.ne', hq₂.ne']] at hp
  exact hp

private lemma aestronglyMeasurable_val_of_isLocW1pOn {N : ℕ} {p : ℝ} {Ω : Opens ℝ^[N]}
    {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]} (hloc : IsLocW1pOn p Ω u grad_u) :
    AEStronglyMeasurable u (volume.restrict Ω) :=
  (isLocW1pOn_iff.mp hloc).1.locallyIntegrableOn.aestronglyMeasurable

end Helpers

/-! ### 2. Small-Ball and Global Scale-Invariant Weak Harnack Inequalities -/

section WeakHarnack

/-- **Small-ball scale-invariant weak Harnack inequality** for Carathéodory `p`-elliptic
supersolutions: for `N ≥ 1`, `1 < p < ∞`, `C₁, C₂ > 0`, and any `q > 0` satisfying
`p < N → q < N * (p - 1) / (N - p)`, there exists `C_WH > 0` (depending only on
`N, p, q, C₁, C₂`) such that whenever `-div A(x, ∇u) ≥ a` in `Ω` with `B(y, 16 √N ρ) ⊆ Ω`
(`ρ > 0`), `u ≥ 0` a.e., and `a ≥ 0` a.e. on `B(y, 16 √N ρ)`,
`(⨍⁻ x in B(y, 2 ρ), ENNReal.ofReal (u x) ^ q) ^ (1 / q) ≤
  ENNReal.ofReal C_WH * ENNReal.ofReal (essInf u (volume.restrict (B(y, ρ))))`. -/
theorem caratheodory_smallBall_weakHarnack {N : ℕ} [NeZero N] {p C₁ C₂ q : ℝ}
    (hp1 : 1 < p) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hq : 0 < q)
    (hq_hi : p < (N : ℝ) → q < (N : ℝ) * (p - 1) / ((N : ℝ) - p)) :
    ∃ C_WH : ℝ, 0 < C_WH ∧
      ∀ {Ω : Opens ℝ^[N]} {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {u : ℝ^[N] → ℝ}
        {grad_u : ℝ^[N] → ℝ^[N]} {a : ℝ^[N] → ℝ},
        IsCaratheodoryPElliptic (Ω : Set ℝ^[N]) A p C₁ C₂ →
        IsCaratheodoryEllipticSupersol Ω A p u grad_u a →
        ∀ {y : ℝ^[N]} {ρ : ℝ}, 0 < ρ →
          Metric.ball y (16 * √(N : ℝ) * ρ) ⊆ (Ω : Set ℝ^[N]) →
          (∀ᵐ x ∂(volume.restrict (Metric.ball y (16 * √(N : ℝ) * ρ))), 0 ≤ u x) →
          (∀ᵐ x ∂(volume.restrict (Metric.ball y (16 * √(N : ℝ) * ρ))), 0 ≤ a x) →
          (⨍⁻ x in Metric.ball y (2 * ρ), ENNReal.ofReal (u x) ^ q ∂volume) ^ (1 / q) ≤
            ENNReal.ofReal C_WH *
              ENNReal.ofReal (essInf u (volume.restrict (Metric.ball y ρ))) := by
  set q_tgt : ℝ := max q (p - 1)
  have hqp : p - 1 ≤ q_tgt := le_max_right _ _
  have hq_le : q ≤ q_tgt := le_max_left _ _
  have hq_tgt_pos : 0 < q_tgt := hq.trans_le hq_le
  have hq_tgt_hi : p < (N : ℝ) → q_tgt < (p - 1) * (N : ℝ) / ((N : ℝ) - p) := by
    intro hpN
    rw [mul_comm (p - 1) (N : ℝ)]
    refine max_lt (hq_hi hpN) ?_
    have hNp : 0 < (N : ℝ) - p := sub_pos.mpr hpN
    rw [lt_div_iff₀ hNp]
    have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
    have hp0 : 0 < p := zero_lt_one.trans hp1
    nlinarith
  obtain ⟨γ_top, hγ_pos, hγ_lt, hγ_qt, hq_dim⟩ :=
    exists_sub_one_gamma_sobolev (N := N) hp1 hqp hq_tgt_hi
  obtain ⟨m, C_JN, hC_JN, hcross⟩ := caratheodory_log_crossover (N := N) hp1 hC₁ hC₂ hγ_pos
  set κ : ℝ := caratheodoryGain N p
  have hκ0 : 0 < κ := zero_lt_one.trans (one_lt_caratheodoryGain hp1)
  set q₀ : ℝ := γ_top / κ ^ m
  have hq₀ : 0 < q₀ := div_pos hγ_pos (pow_pos hκ0 m)
  obtain ⟨C_neg, hC_neg, hneg⟩ := caratheodory_negMoser (N := N) hp1 hC₁ hC₂ hq₀
  obtain ⟨C_pos, hC_pos, hpos⟩ :=
    caratheodory_posMoser_iter_of_le (N := N) hp1 hC₁ hC₂ hγ_pos hγ_lt hγ_qt hq_dim m
  set C_WH : ℝ := C_pos * C_JN ^ (1 / q₀) * C_neg
  have hC_WH : 0 < C_WH := by dsimp only [C_WH]; positivity
  refine ⟨C_WH, hC_WH, ?_⟩
  intro Ω A u grad_u a hA hsol y ρ hρ hBΩ hu_nn ha_nn
  have hs1 : (1 : ℝ) ≤ √(N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.one_le (n := N))
  have h4_sub : Metric.ball y (4 * ρ) ⊆ Metric.ball y (16 * √(N : ℝ) * ρ) :=
    Metric.ball_subset_ball (by nlinarith)
  have h2_sub : Metric.ball y (2 * ρ) ⊆ Metric.ball y (4 * ρ) :=
    Metric.ball_subset_ball (by linarith)
  have h1_sub : Metric.ball y ρ ⊆ Metric.ball y (2 * ρ) :=
    Metric.ball_subset_ball (by linarith)
  have hu_4 : ∀ᵐ x ∂(volume.restrict (Metric.ball y (4 * ρ))), 0 ≤ u x :=
    ae_mono (Measure.restrict_mono h4_sub le_rfl) hu_nn
  have ha_4 : ∀ᵐ x ∂(volume.restrict (Metric.ball y (4 * ρ))), 0 ≤ a x :=
    ae_mono (Measure.restrict_mono h4_sub le_rfl) ha_nn
  have hu_2 : ∀ᵐ x ∂(volume.restrict (Metric.ball y (2 * ρ))), 0 ≤ u x :=
    ae_mono (Measure.restrict_mono h2_sub le_rfl) hu_4
  have hu_1 : ∀ᵐ x ∂(volume.restrict (Metric.ball y ρ)), 0 ≤ u x :=
    ae_mono (Measure.restrict_mono h1_sub le_rfl) hu_2
  have hB1_ne : (ae (volume.restrict (Metric.ball y ρ))).NeBot :=
    ae_neBot.mpr (mt Measure.restrict_eq_zero.mp (measure_ball_pos volume y hρ).ne')
  set m_inf : ℝ := essInf u (volume.restrict (Metric.ball y ρ))
  have hm_nonneg : 0 ≤ m_inf :=
    le_essInf_of_ae_le 0 hu_1 (isCoboundedUnder_ge_of_neBot u)
  -- Step 1: Bound `min u k + ε` in `L^{q_tgt}(B(y, 2ρ))` for every `k > 0` and `ε > 0`.
  have htrunc_eps : ∀ {k ε : ℝ}, 0 < k → 0 < ε →
      (⨍⁻ x in Metric.ball y (2 * ρ),
          ENNReal.ofReal (min (u x) k) ^ q_tgt ∂volume) ^ (1 / q_tgt) ≤
        ENNReal.ofReal C_WH * ENNReal.ofReal (m_inf + ε) := fun {k ε} hk hε ↦ by
    set u_k : ℝ^[N] → ℝ := fun x ↦ min (u x) k
    have hsol_k : IsCaratheodoryEllipticSupersol Ω A p u_k
        ((Ω : Set ℝ^[N]) ∩ {x | u x < k} |>.indicator grad_u)
        (((Ω : Set ℝ^[N]) ∩ {x | u x < k}).indicator a) :=
      caratheodory_supersol_min_const hA hsol k
    have huk_16 : ∀ᵐ x ∂(volume.restrict (Metric.ball y (16 * √(N : ℝ) * ρ))), 0 ≤ u_k x :=
      hu_nn.mono fun x hx ↦ le_min hx hk.le
    have huk_4 : ∀ᵐ x ∂(volume.restrict (Metric.ball y (4 * ρ))), 0 ≤ u_k x ∧ u_k x ≤ k :=
      hu_4.mono fun x hx ↦ ⟨le_min hx hk.le, min_le_right _ _⟩
    have hak_16 : ∀ᵐ x ∂(volume.restrict (Metric.ball y (16 * √(N : ℝ) * ρ))),
        0 ≤ ((Ω : Set ℝ^[N]) ∩ {z | u z < k}).indicator a x :=
      ha_nn.mono fun x hx ↦ indicator_nonneg (fun _ _ ↦ hx) x
    have hak_4 : ∀ᵐ x ∂(volume.restrict (Metric.ball y (4 * ρ))),
        0 ≤ ((Ω : Set ℝ^[N]) ∩ {z | u z < k}).indicator a x :=
      ae_mono (Measure.restrict_mono h4_sub le_rfl) hak_16
    set I_pos : ℝ≥0∞ :=
      (⨍⁻ x in Metric.ball y (4 * ρ), ENNReal.ofReal (u_k x + ε) ^ q₀ ∂volume) ^ (1 / q₀)
    set I_neg : ℝ≥0∞ :=
      (⨍⁻ x in Metric.ball y (4 * ρ), ENNReal.ofReal ((u_k x + ε)⁻¹) ^ q₀ ∂volume) ^ (1 / q₀)
    have hI_neg_pos : I_neg ≠ 0 := by
      have hlo : ENNReal.ofReal ((k + ε)⁻¹) ^ q₀ ≤
          ⨍⁻ x in Metric.ball y (4 * ρ), ENNReal.ofReal ((u_k x + ε)⁻¹) ^ q₀ ∂volume := by
        have h1 : ∀ᵐ x ∂(volume.restrict (Metric.ball y (4 * ρ))),
            ENNReal.ofReal ((k + ε)⁻¹) ^ q₀ ≤ ENNReal.ofReal ((u_k x + ε)⁻¹) ^ q₀ :=
          huk_4.mono fun x hxb ↦ ENNReal.rpow_le_rpow
            (ENNReal.ofReal_le_ofReal (inv_anti₀ (by linarith [hxb.1]) (by linarith [hxb.2])))
            hq₀.le
        have h2 := lintegral_mono_ae h1
        rw [setLIntegral_const] at h2
        rw [setLAverage_eq, ENNReal.le_div_iff_mul_le
          (Or.inl (measure_ball_pos volume y (by positivity)).ne')
          (Or.inl measure_ball_lt_top.ne)]
        exact h2
      have hpos_lo : (0 : ℝ≥0∞) < (ENNReal.ofReal ((k + ε)⁻¹) ^ q₀) ^ (1 / q₀) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq₀.ne', ENNReal.rpow_one]
        exact ENNReal.ofReal_pos.mpr (inv_pos.mpr (by linarith))
      exact (hpos_lo.trans_le (ENNReal.rpow_le_rpow hlo (by positivity))).ne'
    have hI_neg_top : I_neg ≠ ⊤ := by
      have hhi : ⨍⁻ x in Metric.ball y (4 * ρ), ENNReal.ofReal ((u_k x + ε)⁻¹) ^ q₀ ∂volume ≤
          ENNReal.ofReal (ε⁻¹) ^ q₀ := by
        have h1 : ∀ᵐ x ∂(volume.restrict (Metric.ball y (4 * ρ))),
            ENNReal.ofReal ((u_k x + ε)⁻¹) ^ q₀ ≤ ENNReal.ofReal (ε⁻¹) ^ q₀ :=
          huk_4.mono fun x hxb ↦ ENNReal.rpow_le_rpow
            (ENNReal.ofReal_le_ofReal (inv_anti₀ hε (by linarith [hxb.1]))) hq₀.le
        have h2 := lintegral_mono_ae h1
        rw [setLIntegral_const] at h2
        rw [setLAverage_eq, ENNReal.div_le_iff (measure_ball_pos volume y (by positivity)).ne'
          measure_ball_lt_top.ne]
        exact h2
      have htop_hi : (ENNReal.ofReal (ε⁻¹) ^ q₀) ^ (1 / q₀) ≠ ⊤ := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq₀.ne', ENNReal.rpow_one]
        exact ENNReal.ofReal_ne_top
      exact ((ENNReal.rpow_le_rpow hhi (by positivity)).trans_lt htop_hi.lt_top).ne
    have hneg_1 := ae_mono (Measure.restrict_mono h1_sub le_rfl)
      (hneg hA hsol_k hρ hε (h4_sub.trans hBΩ) (huk_4.mono fun _ h ↦ h.1) hak_4)
    have hlb_real : (C_neg * I_neg.toReal)⁻¹ ≤ m_inf + ε := by
      have hC_neg_I_pos : 0 < C_neg * I_neg.toReal :=
        mul_pos hC_neg (ENNReal.toReal_pos hI_neg_pos hI_neg_top)
      have hae_lb : ∀ᵐ x ∂(volume.restrict (Metric.ball y ρ)),
          (C_neg * I_neg.toReal)⁻¹ - ε ≤ u x := by
        filter_upwards [hu_1, hneg_1] with x hux hinv
        have hpos_uk : 0 < u_k x + ε := by
          have : 0 ≤ u_k x := le_min hux hk.le
          linarith
        have hprod_eq : ENNReal.ofReal C_neg * I_neg = ENNReal.ofReal (C_neg * I_neg.toReal) := by
          rw [ENNReal.ofReal_mul hC_neg.le, ENNReal.ofReal_toReal hI_neg_top]
        rw [hprod_eq, ENNReal.ofReal_le_ofReal_iff hC_neg_I_pos.le] at hinv
        have hle_uk : (C_neg * I_neg.toReal)⁻¹ ≤ u_k x + ε := by
          rw [inv_le_comm₀ hC_neg_I_pos hpos_uk]; exact hinv
        have huk_le_u : u_k x ≤ u x := min_le_left _ _
        linarith
      have hle_m : (C_neg * I_neg.toReal)⁻¹ - ε ≤ m_inf :=
        le_essInf_of_ae_le _ hae_lb (isCoboundedUnder_ge_of_neBot u)
      linarith
    have hinv_le : (ENNReal.ofReal C_neg * I_neg)⁻¹ ≤ ENNReal.ofReal (m_inf + ε) := by
      have hC_neg_I_pos : 0 < C_neg * I_neg.toReal :=
        mul_pos hC_neg (ENNReal.toReal_pos hI_neg_pos hI_neg_top)
      rw [← ENNReal.ofReal_toReal hI_neg_top, ← ENNReal.ofReal_mul hC_neg.le,
        ← ENNReal.ofReal_inv_of_pos hC_neg_I_pos]
      exact ENNReal.ofReal_le_ofReal hlb_real
    have hcross_k := hcross hA hsol_k hρ hε hBΩ huk_16 hak_16
    have hI_prod : I_pos * I_neg ≤ ENNReal.ofReal (C_JN ^ (1 / q₀)) := by
      dsimp only [I_pos, I_neg]
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.ofReal_rpow_of_pos hC_JN]
      exact ENNReal.rpow_le_rpow hcross_k (by positivity)
    have hI_pos_le : I_pos ≤
        ENNReal.ofReal (C_JN ^ (1 / q₀) * C_neg) * ENNReal.ofReal (m_inf + ε) := by
      have h1 : I_pos ≤ ENNReal.ofReal (C_JN ^ (1 / q₀)) * I_neg⁻¹ := by
        rw [mul_comm, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hI_neg_pos)
          (Or.inl hI_neg_top)]
        exact hI_prod
      have h2 : I_neg⁻¹ = ENNReal.ofReal C_neg * (ENNReal.ofReal C_neg * I_neg)⁻¹ := by
        rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hC_neg).ne')
          (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hC_neg).ne' ENNReal.ofReal_ne_top,
          one_mul]
      calc I_pos ≤ ENNReal.ofReal (C_JN ^ (1 / q₀)) * I_neg⁻¹ := h1
        _ = ENNReal.ofReal (C_JN ^ (1 / q₀) * C_neg) * (ENNReal.ofReal C_neg * I_neg)⁻¹ := by
            rw [h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (C_JN ^ (1 / q₀) * C_neg) * ENNReal.ofReal (m_inf + ε) :=
            mul_le_mul' le_rfl hinv_le
    have hpos_k := hpos hA hsol_k hρ hk hε (h4_sub.trans hBΩ) huk_4 hak_4
    have hmono_k : (⨍⁻ x in Metric.ball y (2 * ρ), ENNReal.ofReal (u_k x) ^ q_tgt ∂volume) ^
        (1 / q_tgt) ≤
        (⨍⁻ x in Metric.ball y (2 * ρ), ENNReal.ofReal (u_k x + ε) ^ q_tgt ∂volume) ^
          (1 / q_tgt) := by
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      rw [setLAverage_eq, setLAverage_eq]
      refine ENNReal.div_le_div_right (lintegral_mono_ae (Eventually.of_forall fun x ↦ ?_)) _
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith)) hq_tgt_pos.le
    calc (⨍⁻ x in Metric.ball y (2 * ρ), ENNReal.ofReal (u_k x) ^ q_tgt ∂volume) ^ (1 / q_tgt)
        ≤ ENNReal.ofReal C_pos * I_pos := hmono_k.trans hpos_k
      _ ≤ ENNReal.ofReal C_pos *
            (ENNReal.ofReal (C_JN ^ (1 / q₀) * C_neg) * ENNReal.ofReal (m_inf + ε)) :=
          mul_le_mul' le_rfl hI_pos_le
      _ = ENNReal.ofReal C_WH * ENNReal.ofReal (m_inf + ε) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC_pos.le]; dsimp only [C_WH]; ring_nf
  -- Step 2: Send `ε → 0⁺` for fixed `k > 0`.
  have htrunc : ∀ k : ℕ,
      (⨍⁻ x in Metric.ball y (2 * ρ),
          ENNReal.ofReal (min (u x) ((k : ℝ) + 1)) ^ q_tgt ∂volume) ^ (1 / q_tgt) ≤
        ENNReal.ofReal C_WH * ENNReal.ofReal m_inf := fun k ↦ by
    have htend : Tendsto (fun j : ℕ ↦
        ENNReal.ofReal (C_WH * (m_inf + 1 / ((j : ℝ) + 1))))
        atTop (𝓝 (ENNReal.ofReal (C_WH * m_inf))) := by
      have hlin : Tendsto (fun j : ℕ ↦ C_WH * (m_inf + 1 / ((j : ℝ) + 1)))
          atTop (𝓝 (C_WH * m_inf)) := by
        have hadd : Tendsto (fun j : ℕ ↦ m_inf + 1 / ((j : ℝ) + 1)) atTop (𝓝 (m_inf + 0)) :=
          (tendsto_const_nhds (x := m_inf)).add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at hadd
        exact tendsto_const_nhds.mul hadd
      exact (ENNReal.continuous_ofReal.tendsto (C_WH * m_inf)).comp hlin
    rw [← ENNReal.ofReal_mul hC_WH.le]
    exact ge_of_tendsto htend (Eventually.of_forall fun j ↦ by
      rw [ENNReal.ofReal_mul hC_WH.le]
      exact htrunc_eps (by positivity : (0 : ℝ) < (k : ℝ) + 1) (by positivity))
  -- Step 3: Send `k → ∞` via monotone convergence to obtain the `L^{q_tgt}` bound.
  have h_qtgt : (⨍⁻ x in Metric.ball y (2 * ρ), ENNReal.ofReal (u x) ^ q_tgt ∂volume) ^
      (1 / q_tgt) ≤ ENNReal.ofReal C_WH * ENNReal.ofReal m_inf := by
    let g : ℕ → ℝ^[N] → ℝ≥0∞ := fun k x ↦ ENNReal.ofReal (min (u x) ((k : ℝ) + 1)) ^ q_tgt
    have hg_meas : ∀ k, AEMeasurable (g k) (volume.restrict (Metric.ball y (2 * ρ))) := fun k ↦ by
      have hmin : AEMeasurable (fun x ↦ min (u x) ((k : ℝ) + 1))
          (volume.restrict (Metric.ball y (2 * ρ))) :=
        (((aestronglyMeasurable_val_of_isLocW1pOn
          (isCaratheodoryEllipticSupersol_iff.mp hsol).1).mono_measure
            (Measure.restrict_mono ((h2_sub.trans h4_sub).trans hBΩ) le_rfl)).aemeasurable).min
          aemeasurable_const
      exact (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hmin).pow_const q_tgt
    have hg_mono : ∀ᵐ x ∂(volume.restrict (Metric.ball y (2 * ρ))), Monotone fun k ↦ g k x :=
      Eventually.of_forall fun x j k hjk ↦ ENNReal.rpow_le_rpow
        (ENNReal.ofReal_le_ofReal
          (min_le_min_left (u x) (by exact_mod_cast Nat.add_le_add_right hjk 1)))
        hq_tgt_pos.le
    have hg_sup : ∀ x, (⨆ k : ℕ, g k x) = ENNReal.ofReal (u x) ^ q_tgt := fun x ↦ by
      refine le_antisymm (iSup_le fun k ↦ ENNReal.rpow_le_rpow
        (ENNReal.ofReal_le_ofReal (min_le_left _ _)) hq_tgt_pos.le) ?_
      obtain ⟨k, hk⟩ := exists_nat_gt (u x)
      exact le_iSup_of_le k (by
        dsimp only [g]
        rw [min_eq_left (by linarith : u x ≤ (k : ℝ) + 1)])
    have hlim : ∫⁻ x in Metric.ball y (2 * ρ), ENNReal.ofReal (u x) ^ q_tgt ∂volume =
        ⨆ k : ℕ, ∫⁻ x in Metric.ball y (2 * ρ), g k x ∂volume := by
      have h1 := lintegral_iSup' hg_meas hg_mono
      simpa only [hg_sup] using h1
    have hbound : ⨍⁻ x in Metric.ball y (2 * ρ), ENNReal.ofReal (u x) ^ q_tgt ∂volume ≤
        (ENNReal.ofReal C_WH * ENNReal.ofReal m_inf) ^ q_tgt := by
      rw [setLAverage_eq, hlim, ENNReal.div_le_iff (measure_ball_pos volume y (by positivity)).ne'
        measure_ball_lt_top.ne]
      refine iSup_le fun k ↦ ?_
      have hk_pow := ENNReal.rpow_le_rpow (htrunc k) hq_tgt_pos.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_tgt_pos.ne', ENNReal.rpow_one,
        setLAverage_eq, ENNReal.div_le_iff (measure_ball_pos volume y (by positivity)).ne'
          measure_ball_lt_top.ne] at hk_pow
      exact hk_pow
    have hrp := ENNReal.rpow_le_rpow hbound (one_div_nonneg.mpr hq_tgt_pos.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq_tgt_pos.ne', ENNReal.rpow_one] at hrp
  -- Step 4: Drop from `q_tgt = max q (p - 1)` down to `q` via Hölder monotonicity.
  have hu_m2 : AEMeasurable (fun x ↦ ENNReal.ofReal (u x))
      (volume.restrict (Metric.ball y (2 * ρ))) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((aestronglyMeasurable_val_of_isLocW1pOn
        (isCaratheodoryEllipticSupersol_iff.mp hsol).1).mono_measure
        (Measure.restrict_mono ((h2_sub.trans h4_sub).trans hBΩ) le_rfl)).aemeasurable
  exact (setLAverage_rpow_le_of_le (measure_ball_pos volume y (by positivity)).ne'
    measure_ball_lt_top.ne hu_m2 hq hq_le).trans h_qtgt

/-- **Global scale-invariant weak Harnack inequality** on `ℝ^[N]` in `ℝ≥0∞` form:
for `N ≥ 1`, `1 < p < ∞`, `C₁, C₂ > 0`, and any `q > 0` with
`p < N → q < N * (p - 1) / (N - p)`, there exists `C_WH > 0` (depending only on
`N, p, q, C₁, C₂`) such that for every nonnegative global weak supersolution
`-div A(x, ∇u) ≥ a` (`a ≥ 0` a.e.) on `ℝ^[N]`, every center `x₀ : ℝ^[N]`, and every `r > 0`,
`(⨍⁻ x in B(x₀, 2 r), ENNReal.ofReal (u x) ^ q) ^ (1 / q) ≤
  ENNReal.ofReal C_WH * ENNReal.ofReal (essInf u (volume.restrict (B(x₀, r))))`. -/
theorem caratheodory_weakHarnack_global {N : ℕ} [NeZero N] {p C₁ C₂ q : ℝ}
    (hp1 : 1 < p) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hq : 0 < q)
    (hq_hi : p < (N : ℝ) → q < (N : ℝ) * (p - 1) / ((N : ℝ) - p)) :
    ∃ C_WH : ℝ, 0 < C_WH ∧
      ∀ {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {u : ℝ^[N] → ℝ}
        {grad_u : ℝ^[N] → ℝ^[N]} {a : ℝ^[N] → ℝ},
        IsCaratheodoryPElliptic (Set.univ : Set ℝ^[N]) A p C₁ C₂ →
        IsCaratheodoryEllipticSupersol (⊤ : Opens ℝ^[N]) A p u grad_u a →
        (∀ᵐ x ∂volume, 0 ≤ u x) →
        (∀ᵐ x ∂volume, 0 ≤ a x) →
        ∀ (x₀ : ℝ^[N]) {r : ℝ}, 0 < r →
          (⨍⁻ x in Metric.ball x₀ (2 * r), ENNReal.ofReal (u x) ^ q ∂volume) ^ (1 / q) ≤
            ENNReal.ofReal C_WH *
              ENNReal.ofReal (essInf u (volume.restrict (Metric.ball x₀ r))) := by
  obtain ⟨C_WH, hC_WH, hWH⟩ := caratheodory_smallBall_weakHarnack (N := N) hp1 hC₁ hC₂ hq hq_hi
  refine ⟨C_WH, hC_WH, fun {_ _ _ _} hA hsol hu ha x₀ {_} hr ↦ ?_⟩
  exact hWH (by simpa only [Opens.coe_top] using hA) hsol hr (Set.subset_univ _)
    (ae_mono Measure.restrict_le_self hu) (ae_mono Measure.restrict_le_self ha)

/-- **Global scale-invariant weak Harnack inequality in Bochner-integral form**:
under the hypotheses of `caratheodory_weakHarnack_global`, `u ^ q` is integrable on every ball
`B(x₀, 2 r)` and satisfies
`((volume (B(x₀, 2 r))).toReal⁻¹ * ∫ x in B(x₀, 2 r), u x ^ q) ^ (1 / q) ≤
  C_WH * essInf u (volume.restrict (B(x₀, r)))`. -/
theorem caratheodory_weakHarnack_global_real {N : ℕ} [NeZero N] {p C₁ C₂ q : ℝ}
    (hp1 : 1 < p) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hq : 0 < q)
    (hq_hi : p < (N : ℝ) → q < (N : ℝ) * (p - 1) / ((N : ℝ) - p)) :
    ∃ C_WH : ℝ, 0 < C_WH ∧
      ∀ {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {u : ℝ^[N] → ℝ}
        {grad_u : ℝ^[N] → ℝ^[N]} {a : ℝ^[N] → ℝ},
        IsCaratheodoryPElliptic (Set.univ : Set ℝ^[N]) A p C₁ C₂ →
        IsCaratheodoryEllipticSupersol (⊤ : Opens ℝ^[N]) A p u grad_u a →
        (∀ᵐ x ∂volume, 0 ≤ u x) →
        (∀ᵐ x ∂volume, 0 ≤ a x) →
        ∀ (x₀ : ℝ^[N]) {r : ℝ}, 0 < r →
          IntegrableOn (fun x ↦ u x ^ q) (Metric.ball x₀ (2 * r)) volume ∧
          (((volume (Metric.ball x₀ (2 * r))).toReal)⁻¹ *
              ∫ x in Metric.ball x₀ (2 * r), u x ^ q ∂volume) ^ (1 / q) ≤
            C_WH * essInf u (volume.restrict (Metric.ball x₀ r)) := by
  obtain ⟨C_WH, hC_WH, hWH⟩ := caratheodory_weakHarnack_global (N := N) hp1 hC₁ hC₂ hq hq_hi
  refine ⟨C_WH, hC_WH, fun {_ u _ _} hA hsol hu ha x₀ {r} hr ↦ ?_⟩
  have hwh := hWH hA hsol hu ha x₀ hr
  have hB1_ne : (ae (volume.restrict (Metric.ball x₀ r))).NeBot :=
    ae_neBot.mpr (mt Measure.restrict_eq_zero.mp (measure_ball_pos volume x₀ hr).ne')
  have hu_1 : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r)), 0 ≤ u x :=
    ae_mono Measure.restrict_le_self hu
  have hu_2 : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (2 * r))), 0 ≤ u x :=
    ae_mono Measure.restrict_le_self hu
  set m_inf : ℝ := essInf u (volume.restrict (Metric.ball x₀ r))
  have hm_nn : 0 ≤ m_inf := le_essInf_of_ae_le 0 hu_1 (isCoboundedUnder_ge_of_neBot u)
  have hB2_0 : volume (Metric.ball x₀ (2 * r)) ≠ 0 :=
    (measure_ball_pos volume x₀ (by positivity)).ne'
  have hB2_top : volume (Metric.ball x₀ (2 * r)) ≠ ⊤ := measure_ball_lt_top.ne
  have hB2_pos : 0 < (volume (Metric.ball x₀ (2 * r))).toReal :=
    ENNReal.toReal_pos hB2_0 hB2_top
  have hpow : ∫⁻ x in Metric.ball x₀ (2 * r), ENNReal.ofReal (u x) ^ q ∂volume ≤
      ENNReal.ofReal ((C_WH * m_inf) ^ q) * volume (Metric.ball x₀ (2 * r)) := by
    have h1 := ENNReal.rpow_le_rpow hwh hq.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one, setLAverage_eq,
      ENNReal.div_le_iff hB2_0 hB2_top, ← ENNReal.ofReal_mul hC_WH.le,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC_WH.le hm_nn) hq.le] at h1
    exact h1
  have hu_m2 : AEStronglyMeasurable u (volume.restrict (Metric.ball x₀ (2 * r))) :=
    (aestronglyMeasurable_val_of_isLocW1pOn
      (isCaratheodoryEllipticSupersol_iff.mp hsol).1).mono_measure
      (by simp only [Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self)
  have huq_m2 : AEStronglyMeasurable (fun x ↦ u x ^ q)
      (volume.restrict (Metric.ball x₀ (2 * r))) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hq.le).comp_aestronglyMeasurable hu_m2
  have hlint_eq : ∫⁻ x in Metric.ball x₀ (2 * r), ‖u x ^ q‖ₑ ∂volume =
      ∫⁻ x in Metric.ball x₀ (2 * r), ENNReal.ofReal (u x) ^ q ∂volume :=
    lintegral_congr_ae (hu_2.mono fun x hx ↦ by
      dsimp only
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hx q),
        ENNReal.ofReal_rpow_of_nonneg hx hq.le])
  have hint : IntegrableOn (fun x ↦ u x ^ q) (Metric.ball x₀ (2 * r)) volume := by
    refine ⟨huq_m2, ?_⟩
    rw [HasFiniteIntegral, hlint_eq]
    exact hpow.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
  refine ⟨hint, ?_⟩
  have hint_real_le : ∫ x in Metric.ball x₀ (2 * r), u x ^ q ∂volume ≤
      (C_WH * m_inf) ^ q * (volume (Metric.ball x₀ (2 * r))).toReal := by
    have hof : ENNReal.ofReal (∫ x in Metric.ball x₀ (2 * r), u x ^ q ∂volume) ≤
        ENNReal.ofReal ((C_WH * m_inf) ^ q * (volume (Metric.ball x₀ (2 * r))).toReal) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (hu_2.mono fun x hx ↦ Real.rpow_nonneg hx q),
        ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hC_WH.le hm_nn) q),
        ENNReal.ofReal_toReal hB2_top]
      calc ∫⁻ x in Metric.ball x₀ (2 * r), ENNReal.ofReal (u x ^ q) ∂volume
          = ∫⁻ x in Metric.ball x₀ (2 * r), ENNReal.ofReal (u x) ^ q ∂volume :=
            lintegral_congr_ae (hu_2.mono fun x hx ↦
              (ENNReal.ofReal_rpow_of_nonneg hx hq.le).symm)
        _ ≤ ENNReal.ofReal ((C_WH * m_inf) ^ q) * volume (Metric.ball x₀ (2 * r)) := hpow
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg (mul_nonneg hC_WH.le hm_nn) q)
      hB2_pos.le)).mp hof
  have havg_le : ((volume (Metric.ball x₀ (2 * r))).toReal)⁻¹ *
      ∫ x in Metric.ball x₀ (2 * r), u x ^ q ∂volume ≤ (C_WH * m_inf) ^ q := by
    rw [inv_mul_le_iff₀ hB2_pos, mul_comm ((volume (Metric.ball x₀ (2 * r))).toReal)]
    exact hint_real_le
  have havg_nn : 0 ≤ ((volume (Metric.ball x₀ (2 * r))).toReal)⁻¹ *
      ∫ x in Metric.ball x₀ (2 * r), u x ^ q ∂volume :=
    mul_nonneg (inv_nonneg.mpr hB2_pos.le)
      (integral_nonneg_of_ae (hu_2.mono fun x hx ↦ Real.rpow_nonneg hx q))
  calc (((volume (Metric.ball x₀ (2 * r))).toReal)⁻¹ *
          ∫ x in Metric.ball x₀ (2 * r), u x ^ q ∂volume) ^ (1 / q)
      ≤ ((C_WH * m_inf) ^ q) ^ (1 / q) := Real.rpow_le_rpow havg_nn havg_le (by positivity)
    _ = C_WH * m_inf := by
        rw [← Real.rpow_mul (mul_nonneg hC_WH.le hm_nn), mul_one_div_cancel hq.ne', Real.rpow_one]

/-- **Positivity dichotomy for nonnegative global Carathéodory supersolutions**:
if `N ≥ 1`, `1 < p < ∞`, and `u ≥ 0` a.e. solves `-div A(x, ∇u) ≥ a` with `a ≥ 0` a.e. on `ℝ^[N]`,
then either `u = 0` a.e. on `ℝ^[N]`, or `0 < essInf u (volume.restrict (B(0, r)))` for every
`r > 0` (and in particular `0 < u x` for a.e. `x ∈ ℝ^[N]`). -/
theorem caratheodory_ae_pos_of_not_ae_zero {N : ℕ} [NeZero N] {p C₁ C₂ : ℝ}
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]} {a : ℝ^[N] → ℝ}
    (hA : IsCaratheodoryPElliptic (Set.univ : Set ℝ^[N]) A p C₁ C₂)
    (hsol : IsCaratheodoryEllipticSupersol (⊤ : Opens ℝ^[N]) A p u grad_u a)
    (hu : ∀ᵐ x ∂volume, 0 ≤ u x) (ha : ∀ᵐ x ∂volume, 0 ≤ a x)
    (hne : ¬ (u =ᵐ[volume] 0)) :
    (∀ r > 0, 0 < essInf u (volume.restrict (Metric.ball (0 : ℝ^[N]) r))) ∧
      (∀ᵐ x ∂volume, 0 < u x) := by
  obtain ⟨hp1, hC₁, hC₂, _, _⟩ := isCaratheodoryPElliptic_iff.mp hA
  set q : ℝ := (p - 1) / 2
  have hq : 0 < q := half_pos (sub_pos.mpr hp1)
  have hq_hi : p < (N : ℝ) → q < (N : ℝ) * (p - 1) / ((N : ℝ) - p) := fun hpN ↦ by
    have hNp : 0 < (N : ℝ) - p := sub_pos.mpr hpN
    rw [lt_div_iff₀ hNp]
    have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
    have hp0 : 0 < p := zero_lt_one.trans hp1
    dsimp only [q]
    nlinarith
  obtain ⟨C_WH, hC_WH, hWH⟩ := caratheodory_weakHarnack_global (N := N) hp1 hC₁ hC₂ hq hq_hi
  have hball_pos : ∀ r > 0, 0 < essInf u (volume.restrict (Metric.ball (0 : ℝ^[N]) r)) := by
    intro r hr
    by_contra hle
    push Not at hle
    have hB_ne : (ae (volume.restrict (Metric.ball (0 : ℝ^[N]) r))).NeBot :=
      ae_neBot.mpr (mt Measure.restrict_eq_zero.mp (measure_ball_pos volume 0 hr).ne')
    have hm_zero : essInf u (volume.restrict (Metric.ball (0 : ℝ^[N]) r)) = 0 :=
      le_antisymm hle (le_essInf_of_ae_le 0 (ae_mono Measure.restrict_le_self hu)
        (isCoboundedUnder_ge_of_neBot u))
    have hzero_pow : ∀ k : ℕ,
        ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^[N]) ((2 : ℝ) ^ k * r))), u x = 0 := by
      intro k
      induction k with
      | zero =>
        rw [pow_zero, one_mul]
        have hwh := hWH hA hsol hu ha 0 hr
        rw [hm_zero, ENNReal.ofReal_zero, mul_zero] at hwh
        have hpow0 : ⨍⁻ x in Metric.ball (0 : ℝ^[N]) (2 * r), ENNReal.ofReal (u x) ^ q ∂volume =
            0 := by
          have h1 := ENNReal.rpow_le_rpow hwh hq.le
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one,
            ENNReal.zero_rpow_of_pos hq] at h1
          exact le_bot_iff.mp h1
        rw [setLAverage_eq, ENNReal.div_eq_zero_iff] at hpow0
        have hlint0 : ∫⁻ x in Metric.ball (0 : ℝ^[N]) (2 * r), ENNReal.ofReal (u x) ^ q ∂volume =
            0 := hpow0.resolve_right measure_ball_lt_top.ne
        have hu_m : AEMeasurable (fun x ↦ ENNReal.ofReal (u x) ^ q)
            (volume.restrict (Metric.ball (0 : ℝ^[N]) (2 * r))) :=
          (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
            ((aestronglyMeasurable_val_of_isLocW1pOn
              (isCaratheodoryEllipticSupersol_iff.mp hsol).1).mono_measure
              (by simp only [Opens.coe_top, Measure.restrict_univ]
                  exact Measure.restrict_le_self)).aemeasurable).pow_const q
        have hae2 := (lintegral_eq_zero_iff' hu_m).mp hlint0
        filter_upwards [ae_mono (Measure.restrict_mono (Metric.ball_subset_ball (by linarith))
          le_rfl) hae2, ae_mono Measure.restrict_le_self hu] with x hx0 hux
        dsimp only [Pi.zero_apply] at hx0
        have hof0 : ENNReal.ofReal (u x) = 0 := by
          by_contra hne0
          exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hne0) hq.le).ne' hx0
        exact le_antisymm (ENNReal.ofReal_eq_zero.mp hof0) hux
      | succ k ih =>
        set rk : ℝ := (2 : ℝ) ^ k * r
        have hrk : 0 < rk := by dsimp only [rk]; positivity
        have hBk_ne : (ae (volume.restrict (Metric.ball (0 : ℝ^[N]) rk))).NeBot :=
          ae_neBot.mpr (mt Measure.restrict_eq_zero.mp (measure_ball_pos volume 0 hrk).ne')
        have hu_rk : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^[N]) rk)), 0 ≤ u x :=
          ae_mono Measure.restrict_le_self hu
        have hinf_k : essInf u (volume.restrict (Metric.ball (0 : ℝ^[N]) rk)) = 0 := by
          refine le_antisymm ?_ (le_essInf_of_ae_le 0 hu_rk (isCoboundedUnder_ge_of_neBot u))
          have hbdd : IsBoundedUnder (· ≥ ·)
              (ae (volume.restrict (Metric.ball (0 : ℝ^[N]) rk))) u :=
            ⟨0, by simpa using hu_rk⟩
          obtain ⟨x, hx1, hx2⟩ := ((ae_essInf_le hbdd).and ih).exists
          linarith
        have hwh := hWH hA hsol hu ha 0 hrk
        rw [hinf_k, ENNReal.ofReal_zero, mul_zero] at hwh
        have h2rk : 2 * rk = (2 : ℝ) ^ (k + 1) * r := by dsimp only [rk]; rw [pow_succ']; ring
        rw [h2rk] at hwh
        have hpow0 : ⨍⁻ x in Metric.ball (0 : ℝ^[N]) ((2 : ℝ) ^ (k + 1) * r),
            ENNReal.ofReal (u x) ^ q ∂volume = 0 := by
          have h1 := ENNReal.rpow_le_rpow hwh hq.le
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one,
            ENNReal.zero_rpow_of_pos hq] at h1
          exact le_bot_iff.mp h1
        rw [setLAverage_eq, ENNReal.div_eq_zero_iff] at hpow0
        have hlint0 : ∫⁻ x in Metric.ball (0 : ℝ^[N]) ((2 : ℝ) ^ (k + 1) * r),
            ENNReal.ofReal (u x) ^ q ∂volume = 0 := hpow0.resolve_right measure_ball_lt_top.ne
        have hu_m : AEMeasurable (fun x ↦ ENNReal.ofReal (u x) ^ q)
            (volume.restrict (Metric.ball (0 : ℝ^[N]) ((2 : ℝ) ^ (k + 1) * r))) :=
          (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
            ((aestronglyMeasurable_val_of_isLocW1pOn
              (isCaratheodoryEllipticSupersol_iff.mp hsol).1).mono_measure
              (by simp only [Opens.coe_top, Measure.restrict_univ]
                  exact Measure.restrict_le_self)).aemeasurable).pow_const q
        have hae2 := (lintegral_eq_zero_iff' hu_m).mp hlint0
        filter_upwards [hae2, ae_mono Measure.restrict_le_self hu] with x hx0 hux
        dsimp only [Pi.zero_apply] at hx0
        have hof0 : ENNReal.ofReal (u x) = 0 := by
          by_contra hne0
          exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hne0) hq.le).ne' hx0
        exact le_antisymm (ENNReal.ofReal_eq_zero.mp hof0) hux
    have huniv_zero : u =ᵐ[volume] 0 := by
      have hcover : (Set.univ : Set ℝ^[N]) ⊆
          ⋃ k : ℕ, Metric.ball (0 : ℝ^[N]) ((2 : ℝ) ^ k * r) := by
        intro x _
        obtain ⟨k, hk⟩ := exists_nat_gt (‖x‖ / r)
        refine mem_iUnion.mpr ⟨k, ?_⟩
        rw [Metric.mem_ball, dist_zero_right]
        have hpow : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
        have hlt : ‖x‖ < (k : ℝ) * r := (div_lt_iff₀ hr).mp hk
        nlinarith
      have hnull : ∀ k : ℕ, volume ({x | u x ≠ 0} ∩ Metric.ball (0 : ℝ^[N]) ((2 : ℝ) ^ k * r)) =
          0 := fun k ↦ by
        have h := ae_iff.mp (hzero_pow k)
        rwa [Measure.restrict_apply' measurableSet_ball] at h
      have hsub : {x : ℝ^[N] | u x ≠ 0} ⊆
          ⋃ k : ℕ, ({x | u x ≠ 0} ∩ Metric.ball (0 : ℝ^[N]) ((2 : ℝ) ^ k * r)) := by
        intro x hx
        obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover (mem_univ x))
        exact mem_iUnion.mpr ⟨k, hx, hk⟩
      exact ae_iff.mpr (measure_mono_null hsub (measure_iUnion_null hnull))
    exact hne huniv_zero
  refine ⟨hball_pos, ?_⟩
  have hcover : (Set.univ : Set ℝ^[N]) ⊆ ⋃ k : ℕ, Metric.ball (0 : ℝ^[N]) ((k : ℝ) + 1) := by
    intro x _
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    refine mem_iUnion.mpr ⟨k, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hpos_k : ∀ k : ℕ,
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^[N]) ((k : ℝ) + 1))), 0 < u x := fun k ↦ by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hu_k : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^[N]) ((k : ℝ) + 1))), 0 ≤ u x :=
      ae_mono Measure.restrict_le_self hu
    have hbdd : IsBoundedUnder (· ≥ ·)
        (ae (volume.restrict (Metric.ball (0 : ℝ^[N]) ((k : ℝ) + 1)))) u :=
      ⟨0, by simpa using hu_k⟩
    exact (ae_essInf_le hbdd).mono fun x hx ↦ (hball_pos ((k : ℝ) + 1) hk).trans_le hx
  have hnull : ∀ k : ℕ,
      volume ({x : ℝ^[N] | ¬ (0 < u x)} ∩ Metric.ball (0 : ℝ^[N]) ((k : ℝ) + 1)) = 0 := fun k ↦ by
    have h := ae_iff.mp (hpos_k k)
    rwa [Measure.restrict_apply' measurableSet_ball] at h
  have hsub : {x : ℝ^[N] | ¬ (0 < u x)} ⊆
      ⋃ k : ℕ, ({x | ¬ (0 < u x)} ∩ Metric.ball (0 : ℝ^[N]) ((k : ℝ) + 1)) := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover (mem_univ x))
    exact mem_iUnion.mpr ⟨k, hx, hk⟩
  exact ae_iff.mpr (measure_mono_null hsub (measure_iUnion_null hnull))

end WeakHarnack

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: for `N = 2`, `p = 2`, and `q = 1`, the constant function `u ≡ 1` on
`ℝ^[2]` satisfies all hypotheses of `caratheodory_weakHarnack_global` for the Laplacian
`A(x, ξ) = ξ`. -/
theorem exists_caratheodory_weakHarnack_witness :
    ∃ (A : ℝ^[2] → ℝ^[2] → ℝ^[2]) (u : ℝ^[2] → ℝ) (grad_u : ℝ^[2] → ℝ^[2]),
      IsCaratheodoryPElliptic (Set.univ : Set ℝ^[2]) A 2 1 1 ∧
      IsCaratheodoryEllipticSupersol (⊤ : Opens ℝ^[2]) A 2 u grad_u 0 ∧
      (∀ᵐ x ∂volume, 0 ≤ u x) ∧
      (0 < essInf u (volume.restrict (Metric.ball (0 : ℝ^[2]) 1))) := by
  refine ⟨fun _ ξ ↦ ‖ξ‖ ^ ((2 : ℝ) - 2) • ξ, fun _ ↦ 1, 0,
    isCaratheodoryPElliptic_pLaplace Set.univ (by norm_num), ?_,
    Eventually.of_forall fun _ ↦ zero_le_one, ?_⟩
  · have hloc : IsLocW1pOn 2 (⊤ : Opens ℝ^[2]) (fun _ : ℝ^[2] ↦ (1 : ℝ)) 0 := by
      have hcd := IsLocW1pOn.of_contDiffOn (N := 2) (p := 2) (by norm_num)
        (contDiffOn_const (c := (1 : ℝ)) (s := ((⊤ : Opens ℝ^[2]) : Set ℝ^[2])))
      have hg0 : ∇ (fun _ : ℝ^[2] ↦ (1 : ℝ)) = 0 := by ext x; simp [gradient]
      rw [hg0] at hcd
      exact hcd
    refine isCaratheodoryEllipticSupersol_iff.mpr ⟨hloc, locallyIntegrableOn_const 0, fun φ _ ↦ ?_⟩
    exact ⟨by simp, by simp, by simp⟩
  · have hB_ne : (ae (volume.restrict (Metric.ball (0 : ℝ^[2]) 1))).NeBot :=
      ae_neBot.mpr (mt Measure.restrict_eq_zero.mp (measure_ball_pos volume 0 one_pos).ne')
    have h1 : (1 : ℝ) ≤ essInf (fun _ : ℝ^[2] ↦ (1 : ℝ))
        (volume.restrict (Metric.ball (0 : ℝ^[2]) 1)) :=
      le_essInf_of_ae_le 1 (Eventually.of_forall fun _ ↦ le_rfl)
        (isCoboundedUnder_ge_of_neBot (fun _ : ℝ^[2] ↦ (1 : ℝ)))
    linarith

private lemma integral_lineDeriv_two_mul_coord (φ : TestFunction (⊤ : Opens ℝ^[2]) ℝ ⊤)
    (i : Fin 2) :
    ∫ x : ℝ^[2], lineDeriv ℝ (φ : ℝ^[2] → ℝ) x (EuclideanSpace.single i (1 : ℝ)) •
      (2 * x i) ∂volume =
      -(∫ x : ℝ^[2], (φ : ℝ^[2] → ℝ) x • (2 : ℝ) ∂volume) := by
  let coord : ℝ^[2] →L[ℝ] ℝ := EuclideanSpace.proj i
  let e_i : ℝ^[2] := EuclideanSpace.single i (1 : ℝ)
  let w : ℝ^[2] → ℝ := fun x ↦ 2 * x i
  have hw_cont : Continuous w := continuous_const.mul coord.continuous
  have hw_weak : TauCeti.HasWeakLineDerivOn volume (⊤ : Opens ℝ^[2]) w (fun _ ↦ (2 : ℝ)) e_i := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((hw_cont.locallyIntegrable (μ := volume)).locallyIntegrableOn _)
      ((continuous_const.locallyIntegrable (μ := volume)).locallyIntegrableOn _)
      fun x _ ↦ ?_
    have hw_comp : w = (fun t : ℝ ↦ 2 * t) ∘ coord := rfl
    have hd : HasFDerivAt w ((2 : ℝ) • coord) x := by
      rw [hw_comp]
      simpa using ((hasDerivAt_id (x i)).const_mul 2).comp_hasFDerivAt x coord.hasFDerivAt
    simpa [coord, e_i] using hd.hasLineDerivAt e_i
  exact hw_weak.integral_lineDeriv_smul_eq_neg_integral_smul φ

/-- Sharpness witness (necessity of `a ≥ 0`): the smooth function `u(x) = ‖x‖ ^ 2` on `ℝ^[2]`
satisfies `-Δ u = -4` (`a ≡ -4 < 0`) for the Carathéodory `2`-elliptic Laplacian `A(x, ξ) = ξ`
and `u ≥ 0` everywhere, has strictly positive `L¹` average on `B(0, 2)`, yet has
`essInf u (B(0, 1)) = 0`, so no weak Harnack inequality can hold when `a < 0` is allowed. -/
theorem not_caratheodory_weakHarnack_without_nonneg_rhs :
    ∃ (A : ℝ^[2] → ℝ^[2] → ℝ^[2]) (u : ℝ^[2] → ℝ) (grad_u : ℝ^[2] → ℝ^[2]),
      IsCaratheodoryPElliptic (Set.univ : Set ℝ^[2]) A 2 1 1 ∧
      IsCaratheodoryEllipticSupersol (⊤ : Opens ℝ^[2]) A 2 u grad_u (fun _ ↦ -4) ∧
      (∀ x, 0 ≤ u x) ∧
      0 < (⨍⁻ x in Metric.ball (0 : ℝ^[2]) 2, ENNReal.ofReal (u x) ^ (1 : ℝ) ∂volume) ∧
      essInf u (volume.restrict (Metric.ball (0 : ℝ^[2]) 1)) = 0 := by
  let A : ℝ^[2] → ℝ^[2] → ℝ^[2] := fun _ ξ ↦ ‖ξ‖ ^ ((2 : ℝ) - 2) • ξ
  let u : ℝ^[2] → ℝ := fun x ↦ ‖x‖ ^ 2
  let e₀ : ℝ^[2] := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : ℝ^[2] := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let coord₀ : ℝ^[2] →L[ℝ] ℝ := EuclideanSpace.proj 0
  let coord₁ : ℝ^[2] →L[ℝ] ℝ := EuclideanSpace.proj 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hu_eq : u = fun x ↦ (coord₀ x) ^ 2 + (coord₁ x) ^ 2 := by
    ext x
    simp [u, coord₀, coord₁, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
      sq_abs]
  have hu_cd : ContDiff ℝ 1 u := by
    rw [hu_eq]
    exact (coord₀.contDiff.pow 2).add (coord₁.contDiff.pow 2)
  have hgrad_u : ∀ x : ℝ^[2], ∇ u x = (2 * x 0) • e₀ + (2 * x 1) • e₁ := fun x ↦ by
    have hfd : HasFDerivAt u ((2 * x 0) • coord₀ + (2 * x 1) • coord₁) x := by
      rw [hu_eq]
      have hd₀ : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x 0) (x 0) := by
        simpa [mul_comm] using hasDerivAt_pow 2 (x 0)
      have hd₁ : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x 1) (x 1) := by
        simpa [mul_comm] using hasDerivAt_pow 2 (x 1)
      exact (hd₀.comp_hasFDerivAt x coord₀.hasFDerivAt).add
        (hd₁.comp_hasFDerivAt x coord₁.hasFDerivAt)
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_gradient_left, hfd.fderiv, add_apply, smul_apply, smul_apply, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left]
    simp [coord₀, coord₁]
  have hA_eq : ∀ x ξ : ℝ^[2], A x ξ = ξ := fun _ ξ ↦ by
    dsimp only [A]; rw [sub_self, Real.rpow_zero, one_smul]
  refine ⟨A, u, ∇ u, isCaratheodoryPElliptic_pLaplace Set.univ (by norm_num), ?_,
    fun x ↦ sq_nonneg _, ?_, ?_⟩
  · have hloc : IsLocW1pOn 2 (⊤ : Opens ℝ^[2]) u (∇ u) :=
      IsLocW1pOn.of_contDiffOn (N := 2) (p := 2) (by norm_num) hu_cd.contDiffOn
    refine isCaratheodoryEllipticSupersol_iff.mpr
      ⟨hloc, locallyIntegrableOn_const (-4), fun φ _ ↦ ?_⟩
    have hcontA : Continuous (fun x ↦ ⟪A x (∇ u x), ∇ (φ : ℝ^[2] → ℝ) x⟫_ℝ) := by
      simp_rw [hA_eq]
      exact ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        (hu_cd.continuous_fderiv one_ne_zero)).inner
        ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          ((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero))
    have hcsA : HasCompactSupport (fun x ↦ ⟪A x (∇ u x), ∇ (φ : ℝ^[2] → ℝ) x⟫_ℝ) :=
      HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx ↦ by
        by_contra hnot; exact hx (by simp [gradient, fderiv_of_notMem_tsupport ℝ hnot])
    have hiA := (hcontA.integrable_of_hasCompactSupport (μ := volume) hcsA).integrableOn
      (s := ((⊤ : Opens ℝ^[2]) : Set ℝ^[2]))
    have hia := ((show Continuous (fun x : ℝ^[2] ↦ (-4 : ℝ) * φ x) from
      continuous_const.mul φ.contDiff.continuous).integrable_of_hasCompactSupport
      (μ := volume) φ.hasCompactSupport.mul_left).integrableOn
      (s := ((⊤ : Opens ℝ^[2]) : Set ℝ^[2]))
    refine ⟨hiA, hia, ?_⟩
    let g₀ : ℝ^[2] → ℝ := fun x ↦ lineDeriv ℝ (φ : ℝ^[2] → ℝ) x e₀ • (2 * x 0)
    let g₁ : ℝ^[2] → ℝ := fun x ↦ lineDeriv ℝ (φ : ℝ^[2] → ℝ) x e₁ • (2 * x 1)
    have hg_int : ∀ i : Fin 2, Integrable
        (fun x : ℝ^[2] ↦ lineDeriv ℝ (φ : ℝ^[2] → ℝ) x (EuclideanSpace.single i 1) • (2 * x i))
        volume := fun i ↦ by
      have hld_cont : Continuous (fun x : ℝ^[2] ↦
          lineDeriv ℝ (φ : ℝ^[2] → ℝ) x (EuclideanSpace.single i 1)) := by
        have heq : (fun x : ℝ^[2] ↦
            lineDeriv ℝ (φ : ℝ^[2] → ℝ) x (EuclideanSpace.single i 1)) =
            fun x ↦ fderiv ℝ (φ : ℝ^[2] → ℝ) x (EuclideanSpace.single i 1) :=
          funext fun x ↦ ((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv
        rw [heq]
        exact ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1) |>.continuous.comp
          ((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero)
      have hcont : Continuous
          (fun x : ℝ^[2] ↦ lineDeriv ℝ (φ : ℝ^[2] → ℝ) x (EuclideanSpace.single i 1) •
            (2 * x i)) :=
        hld_cont.smul (continuous_const.mul (EuclideanSpace.proj i).continuous)
      have hcs : HasCompactSupport
          (fun x : ℝ^[2] ↦ lineDeriv ℝ (φ : ℝ^[2] → ℝ) x (EuclideanSpace.single i 1) •
            (2 * x i)) :=
        HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx ↦ by
          by_contra hnot
          have hfd0 : fderiv ℝ (φ : ℝ^[2] → ℝ) x = 0 := fderiv_of_notMem_tsupport ℝ hnot
          have hld0 : lineDeriv ℝ (φ : ℝ^[2] → ℝ) x (EuclideanSpace.single i 1) = 0 := by
            rw [((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv, hfd0]
            simp
          exact hx (by simp [hld0])
      exact hcont.integrable_of_hasCompactSupport (μ := volume) hcs
    have h1 : ∫ x in ((⊤ : Opens ℝ^[2]) : Set ℝ^[2]),
        ⟪A x (∇ u x), ∇ (φ : ℝ^[2] → ℝ) x⟫_ℝ ∂volume =
        ∫ x : ℝ^[2], (g₀ x + g₁ x) ∂volume := by
      rw [Opens.coe_top, setIntegral_univ]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [g₀, g₁]
      have hdφ := (φ.contDiff.differentiable (by simp)) x
      rw [hA_eq x (∇ u x), hgrad_u x, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm (∇ (φ : ℝ^[2] → ℝ) x) e₀, real_inner_comm (∇ (φ : ℝ^[2] → ℝ) x) e₁,
        inner_gradient_left, inner_gradient_left,
        hdφ.lineDeriv_eq_fderiv (v := e₀), hdφ.lineDeriv_eq_fderiv (v := e₁)]
      simp [smul_eq_mul, mul_comm]
    rw [h1, integral_add (hg_int 0) (hg_int 1), integral_lineDeriv_two_mul_coord φ 0,
      integral_lineDeriv_two_mul_coord φ 1]
    have h2 : ∫ x in ((⊤ : Opens ℝ^[2]) : Set ℝ^[2]), (-4 : ℝ) * φ x ∂volume =
        -(∫ x : ℝ^[2], (φ : ℝ^[2] → ℝ) x • (2 : ℝ) ∂volume) +
          -(∫ x : ℝ^[2], (φ : ℝ^[2] → ℝ) x • (2 : ℝ) ∂volume) := by
      rw [Opens.coe_top, setIntegral_univ, integral_const_mul]
      have hs : ∫ x : ℝ^[2], (φ : ℝ^[2] → ℝ) x • (2 : ℝ) ∂volume =
          2 * ∫ x : ℝ^[2], (φ : ℝ^[2] → ℝ) x ∂volume := by
        simp_rw [smul_eq_mul, mul_comm _ (2 : ℝ)]
        exact integral_const_mul 2 _
      rw [hs]
      linarith
    exact h2.le
  · have hpos : 0 < ∫⁻ x in Metric.ball (0 : ℝ^[2]) 2, ENNReal.ofReal (‖x‖ ^ 2) ∂volume := by
      have hsub : Metric.ball e₀ (1 / 2) ⊆ Metric.ball (0 : ℝ^[2]) 2 := fun x hx ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        rw [Metric.mem_ball, dist_eq_norm] at hx
        have h2 : ‖x‖ ≤ ‖e₀‖ + ‖x - e₀‖ := norm_le_insert' x e₀
        linarith
      have hlow : ∀ x ∈ Metric.ball e₀ (1 / 2),
          ENNReal.ofReal (1 / 4) ≤ ENNReal.ofReal (‖x‖ ^ 2) := fun x hx ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hx
        have h2 : ‖e₀‖ - ‖x‖ ≤ ‖x - e₀‖ := by
          rw [norm_sub_rev]; exact norm_sub_norm_le e₀ x
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith
      have hpos_m : 0 < ENNReal.ofReal (1 / 4) * volume (Metric.ball e₀ (1 / 2)) :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
          (measure_ball_pos volume e₀ (by norm_num)).ne'
      refine hpos_m.trans_le ?_
      rw [← setLIntegral_const]
      exact (setLIntegral_mono_ae' measurableSet_ball (Eventually.of_forall hlow)).trans
        (lintegral_mono_set hsub)
    simp only [u, ENNReal.rpow_one, setLAverage_eq]
    exact ENNReal.div_pos hpos.ne' measure_ball_lt_top.ne
  · have hB_ne : (ae (volume.restrict (Metric.ball (0 : ℝ^[2]) 1))).NeBot :=
      ae_neBot.mpr (mt Measure.restrict_eq_zero.mp (measure_ball_pos volume 0 one_pos).ne')
    refine le_antisymm ?_ (le_essInf_of_ae_le 0 (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (isCoboundedUnder_ge_of_neBot (fun x : ℝ^[2] ↦ ‖x‖ ^ 2)))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    by_contra hgt
    push Not at hgt
    set δ : ℝ := min (1 / 2) (√ε / 2)
    have hδ : 0 < δ := lt_min (by norm_num) (half_pos (Real.sqrt_pos.mpr hε))
    have hsub : Metric.ball (0 : ℝ^[2]) δ ⊆ Metric.ball (0 : ℝ^[2]) 1 :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (by norm_num))
    have hbdd : IsBoundedUnder (· ≥ ·)
        (ae (volume.restrict (Metric.ball (0 : ℝ^[2]) 1))) (fun x : ℝ^[2] ↦ ‖x‖ ^ 2) :=
      ⟨0, by simp⟩
    have hae_δ : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^[2]) δ)),
        essInf (fun y : ℝ^[2] ↦ ‖y‖ ^ 2) (volume.restrict (Metric.ball (0 : ℝ^[2]) 1)) ≤
          ‖x‖ ^ 2 :=
      ae_mono (Measure.restrict_mono hsub le_rfl) (ae_essInf_le hbdd)
    have hδ_ne : (ae (volume.restrict (Metric.ball (0 : ℝ^[2]) δ))).NeBot :=
      ae_neBot.mpr (mt Measure.restrict_eq_zero.mp (measure_ball_pos volume 0 hδ).ne')
    obtain ⟨x, hx1, hx2⟩ := (hae_δ.and (ae_restrict_mem measurableSet_ball)).exists
    rw [Metric.mem_ball, dist_zero_right] at hx2
    have hsq : ‖x‖ ^ 2 < ε := by
      have h1 : ‖x‖ < √ε / 2 := hx2.trans_le (min_le_right _ _)
      have h2 : ‖x‖ < √ε := by linarith [Real.sqrt_pos.mpr hε]
      calc ‖x‖ ^ 2 < (√ε) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg x]) h2
        _ = ε := Real.sq_sqrt hε.le
    linarith

/-- Sharpness witness (necessity of a lower bound `u ≥ 0`): the affine harmonic function
`u(x) = x 0` satisfies `-Δ u = 0` on `ℝ^[2]` for the Carathéodory `2`-elliptic Laplacian
`A(x, ξ) = ξ`, yet `essInf u (B(0, 1)) < 0` while `u_+` has strictly positive `L¹` average on
`B(0, 2)`, so the nonnegative weak Harnack inequality fails without `u ≥ 0`. -/
theorem not_caratheodory_weakHarnack_without_lower_bound :
    ∃ (A : ℝ^[2] → ℝ^[2] → ℝ^[2]) (u : ℝ^[2] → ℝ) (grad_u : ℝ^[2] → ℝ^[2]),
      IsCaratheodoryPElliptic (Set.univ : Set ℝ^[2]) A 2 1 1 ∧
      IsCaratheodoryEllipticSupersol (⊤ : Opens ℝ^[2]) A 2 u grad_u 0 ∧
      0 < (⨍⁻ x in Metric.ball (0 : ℝ^[2]) 2, ENNReal.ofReal (u x) ^ (1 : ℝ) ∂volume) ∧
      essInf u (volume.restrict (Metric.ball (0 : ℝ^[2]) 1)) < 0 := by
  let A : ℝ^[2] → ℝ^[2] → ℝ^[2] := fun _ ξ ↦ ‖ξ‖ ^ ((2 : ℝ) - 2) • ξ
  let coord₀ : ℝ^[2] →L[ℝ] ℝ := EuclideanSpace.proj 0
  let u : ℝ^[2] → ℝ := fun x ↦ x 0
  let e₀ : ℝ^[2] := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let c₀ : ℝ^[2] := EuclideanSpace.single (0 : Fin 2) (-1 / 2 : ℝ)
  have hc₀ : ‖c₀‖ = 1 / 2 := by simp [c₀]
  have hu_eq : u = coord₀ := rfl
  have hu_cd : ContDiff ℝ 1 u := coord₀.contDiff
  have hgrad_u : ∀ x : ℝ^[2], ∇ u x = e₀ := fun x ↦ by
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_gradient_left, hu_eq, coord₀.hasFDerivAt.fderiv, EuclideanSpace.inner_single_left]
    simp [coord₀]
  have hA_eq : ∀ x ξ : ℝ^[2], A x ξ = ξ := fun _ ξ ↦ by
    dsimp only [A]; rw [sub_self, Real.rpow_zero, one_smul]
  refine ⟨A, u, ∇ u, isCaratheodoryPElliptic_pLaplace Set.univ (by norm_num), ?_, ?_, ?_⟩
  · have hloc : IsLocW1pOn 2 (⊤ : Opens ℝ^[2]) u (∇ u) :=
      IsLocW1pOn.of_contDiffOn (N := 2) (p := 2) (by norm_num) hu_cd.contDiffOn
    refine isCaratheodoryEllipticSupersol_iff.mpr
      ⟨hloc, locallyIntegrableOn_const 0, fun φ _ ↦ ?_⟩
    have hcontA : Continuous (fun x ↦ ⟪A x (∇ u x), ∇ (φ : ℝ^[2] → ℝ) x⟫_ℝ) := by
      simp_rw [hA_eq, hgrad_u]
      exact continuous_const.inner ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        ((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero))
    have hcsA : HasCompactSupport (fun x ↦ ⟪A x (∇ u x), ∇ (φ : ℝ^[2] → ℝ) x⟫_ℝ) :=
      HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx ↦ by
        by_contra hnot; exact hx (by simp [gradient, fderiv_of_notMem_tsupport ℝ hnot])
    have hiA := (hcontA.integrable_of_hasCompactSupport (μ := volume) hcsA).integrableOn
      (s := ((⊤ : Opens ℝ^[2]) : Set ℝ^[2]))
    refine ⟨hiA, by simp, ?_⟩
    have hw_weak : TauCeti.HasWeakLineDerivOn volume (⊤ : Opens ℝ^[2])
        (fun _ : ℝ^[2] ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) e₀ :=
      TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        (locallyIntegrableOn_const 1) (locallyIntegrableOn_const 0) fun x _ ↦ by
          simpa using (hasFDerivAt_const (1 : ℝ) x).hasLineDerivAt e₀
    have h1 : ∫ x in ((⊤ : Opens ℝ^[2]) : Set ℝ^[2]),
        ⟪A x (∇ u x), ∇ (φ : ℝ^[2] → ℝ) x⟫_ℝ ∂volume =
        ∫ x : ℝ^[2], lineDeriv ℝ (φ : ℝ^[2] → ℝ) x e₀ • (1 : ℝ) ∂volume := by
      rw [Opens.coe_top, setIntegral_univ]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hdφ := (φ.contDiff.differentiable (by simp)) x
      rw [hA_eq x (∇ u x), hgrad_u x, real_inner_comm (∇ (φ : ℝ^[2] → ℝ) x) e₀,
        inner_gradient_left, hdφ.lineDeriv_eq_fderiv (v := e₀), smul_eq_mul, mul_one]
    rw [h1, hw_weak.integral_lineDeriv_smul_eq_neg_integral_smul φ]
    simp
  · have hsub : Metric.ball e₀ (1 / 2) ⊆ Metric.ball (0 : ℝ^[2]) 2 := fun x hx ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have h2 : ‖x‖ ≤ ‖e₀‖ + ‖x - e₀‖ := norm_le_insert' x e₀
      linarith
    have hlow : ∀ x ∈ Metric.ball e₀ (1 / 2),
        ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (x 0) := fun x hx ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hcoord : |x 0 - 1| ≤ ‖x - e₀‖ := by
        simpa [e₀, Real.norm_eq_abs] using PiLp.norm_apply_le (x - e₀) 0
      have hge : 1 / 2 ≤ x 0 := by linarith [(abs_le.mp (hcoord.trans hx.le)).1]
      exact ENNReal.ofReal_le_ofReal hge
    have hpos : 0 < ∫⁻ x in Metric.ball (0 : ℝ^[2]) 2, ENNReal.ofReal (x 0) ∂volume := by
      have hpos_m : 0 < ENNReal.ofReal (1 / 2) * volume (Metric.ball e₀ (1 / 2)) :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
          (measure_ball_pos volume e₀ (by norm_num)).ne'
      refine hpos_m.trans_le ?_
      rw [← setLIntegral_const]
      exact (setLIntegral_mono_ae' measurableSet_ball (Eventually.of_forall hlow)).trans
        (lintegral_mono_set hsub)
    simp only [u, ENNReal.rpow_one, setLAverage_eq]
    exact ENNReal.div_pos hpos.ne' measure_ball_lt_top.ne
  · have hsub : Metric.ball c₀ (1 / 4) ⊆ Metric.ball (0 : ℝ^[2]) 1 := fun x hx ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have h2 : ‖x‖ ≤ ‖c₀‖ + ‖x - c₀‖ := norm_le_insert' x c₀
      linarith
    have hbdd : IsBoundedUnder (· ≥ ·)
        (ae (volume.restrict (Metric.ball (0 : ℝ^[2]) 1))) (fun x : ℝ^[2] ↦ x 0) := by
      refine ⟨-1, Filter.eventually_map.mpr ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hc : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
      linarith [(abs_le.mp (hc.trans hx.le)).1]
    have hae_sub : ∀ᵐ x ∂(volume.restrict (Metric.ball c₀ (1 / 4))),
        essInf (fun y : ℝ^[2] ↦ y 0) (volume.restrict (Metric.ball (0 : ℝ^[2]) 1)) ≤ x 0 :=
      ae_mono (Measure.restrict_mono hsub le_rfl) (ae_essInf_le hbdd)
    have hne_sub : (ae (volume.restrict (Metric.ball c₀ (1 / 4)))).NeBot :=
      ae_neBot.mpr (mt Measure.restrict_eq_zero.mp (measure_ball_pos volume c₀ (by norm_num)).ne')
    obtain ⟨x, hx1, hx2⟩ := (hae_sub.and (ae_restrict_mem measurableSet_ball)).exists
    rw [Metric.mem_ball, dist_eq_norm] at hx2
    have hcoord : |x 0 - (-1 / 2)| ≤ ‖x - c₀‖ := by
      simpa [c₀, Real.norm_eq_abs] using PiLp.norm_apply_le (x - c₀) 0
    have hlt : x 0 < 0 := by linarith [(abs_le.mp (hcoord.trans hx2.le)).2]
    change essInf (fun y : ℝ^[2] ↦ y 0) (volume.restrict (Metric.ball (0 : ℝ^[2]) 1)) < 0
    linarith

end Witnesses

end EllipticPDE

end
