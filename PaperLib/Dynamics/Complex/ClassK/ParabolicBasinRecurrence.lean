/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.InnerFunction.Radial
public import PaperLib.Dynamics.Complex.ClassK.Properties

import PaperLib.Analysis.Complex.HyperbolicDomain
import PaperLib.Analysis.Complex.InnerFunction.Conservativity
import PaperLib.Analysis.Complex.InnerFunction.Ergodic
import PaperLib.Dynamics.Complex.ClassK.Connectivity
import PaperLib.Dynamics.Complex.ClassK.ParabolicRecurrence
import PaperLib.Dynamics.LocalHolomorphicDynamics.AbelFatou
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

/-!
# Doering–Mañé Recurrence for Parabolic Basins of Class $\mathbb{K}$ Maps

Unconditional Lean 4 proof (under standard Lean axioms) of Doering–Mañé Theorem 6.1 for simply
connected parabolic basins of class $\mathbb{K}$ maps on `OnePoint ℂ`:

* `Dynamics.conservative_innerRadialMap_of_isParabolicBasin`: for any class $\mathbb{K}$ map `f`
  with a parabolic basin `U`, holomorphic bijection `φ : ball 0 1 → U`, and conjugate inner
  function `g : ball 0 1 → ball 0 1` satisfying `φ ∘ g = f ∘ φ` on `ball 0 1`, the radial boundary
  extension `Complex.innerRadialMap g` is conservative with respect to `Complex.unitCircleMeasure`.

## Proof summary

Building on `PaperLib.Dynamics.Complex.ClassK.ParabolicRecurrence`:
1. Locate a second omitted point `b ∈ Uᶜ \ {z₀}` via Liouville's theorem and apply a Möbius
   transformation `M` sending `z₀ ↦ 0` and `b ↦ ∞`, reducing to a planar simply connected domain
   `U' ⊆ ℂ \ {0}` with biholomorphism `φ' : ball 0 1 → U'` and local map `F` holomorphic at `0`.
2. Rule out `‖deriv F 0‖ < 1` (which places `z₀ ∈ sphereFatouSet E f`, contradicting
   `z₀ ∈ frontier U`) and `1 < ‖deriv F 0‖` (which repels non-zero orbits from `0`), then apply
   `Dynamics.exists_pow_deriv_eq_one_of_parabolic_planar` for `q ≥ 1` with `(deriv F 0)^q = 1`.
3. Pass to `F^[q]`, extract a parabolic petal number `ν ≥ 1` and aligned root `u` of `(-ν a)⁻¹`
   along the orbit `φ' (g^[q * n] 0)`, show the wide $240^\circ$ petal `P ⊆ U'` is `F^[q]`-invariant
   with `P_sphere ⊆ U`, and pull back the right half-plane `(4/3)`-power parametrization into
   `ball 0 1` to obtain the BFJK `1 / n` hyperbolic step bound.
-/

public section

namespace Dynamics

open Complex Filter Function MeasureTheory Metric OnePoint Set Topology
open scoped ENNReal Manifold OnePoint Real

/-! ### Section 1: Omitted Points, Cesàro Convergence, Roots, and Wide Sector Connectedness -/

section Helpers

private lemma exists_three_distinct_avoiding (a b : OnePoint ℂ) :
    ∃ c : OnePoint ℂ, c ≠ a ∧ c ≠ b := by
  classical
  have : Infinite (OnePoint ℂ) := Infinite.of_injective _ OnePoint.coe_injective
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({a, b} : Finset (OnePoint ℂ))
  exact ⟨c, by simp_all⟩

private lemma exists_moebius_map_infty (z₀ : OnePoint ℂ) :
    ∃ m : GL (Fin 2) ℂ, m • z₀ = (∞ : OnePoint ℂ) := by
  by_cases hinf : z₀ = (∞ : OnePoint ℂ)
  · exact ⟨1, by simp [hinf]⟩
  · obtain ⟨ca, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hinf
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => -ca
    have hdet : M.det ≠ 0 := by simp [M, Matrix.det_fin_two]
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet, ?_⟩
    rw [OnePoint.smul_some_eq_ite]
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, M]

private lemma exists_omitted_ne_of_bijOn_ball {U : Set (OnePoint ℂ)} {φ : ℂ → OnePoint ℂ}
    (hU_open : IsOpen U) (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1))
    {z₀ : OnePoint ℂ} (hz₀_notU : z₀ ∉ U) :
    ∃ b : OnePoint ℂ, b ≠ z₀ ∧ b ∉ U := by
  by_contra hall
  push Not at hall
  obtain ⟨m, hm⟩ := exists_moebius_map_infty z₀
  let invφ : OnePoint ℂ → ℂ := Function.invFunOn φ (Metric.ball 0 1)
  let ψ : ℂ → ℂ := fun z ↦ invφ (m⁻¹ • (z : OnePoint ℂ))
  have hmemU : ∀ z : ℂ, m⁻¹ • (z : OnePoint ℂ) ∈ U := fun z ↦ by
    by_contra hnot
    have heq : m⁻¹ • (z : OnePoint ℂ) = z₀ := not_ne_iff.mp fun hne ↦ hnot (hall _ hne)
    have hinf : (z : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
      calc (z : OnePoint ℂ) = m • (m⁻¹ • (z : OnePoint ℂ)) := (smul_inv_smul m _).symm
        _ = m • z₀ := by rw [heq]
        _ = (∞ : OnePoint ℂ) := hm
    exact OnePoint.coe_ne_infty z hinf
  have hinv_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) invφ U :=
    mdifferentiableOn_invFunOn_ball hφ_bij hφ_md
  have hminv_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : OnePoint ℂ ↦ m⁻¹ • x) :=
    (contMDiff_const_smul (I := 𝓘(ℂ)) (n := (1 : WithTop ℕ∞)) m⁻¹).mdifferentiable (by simp)
  have hψ_diff : Differentiable ℂ ψ := fun z ↦ by
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ ↦ (w : OnePoint ℂ)) z :=
      OnePoint.mdifferentiableAt_coe_comp_iff.mpr mdifferentiableAt_id
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x : OnePoint ℂ ↦ m⁻¹ • x) (z : OnePoint ℂ) :=
      hminv_md (z : OnePoint ℂ)
    have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) invφ (m⁻¹ • (z : OnePoint ℂ)) :=
      (hinv_md _ (hmemU z)).mdifferentiableAt (hU_open.mem_nhds (hmemU z))
    exact mdifferentiableAt_iff_differentiableAt.mp (h3.comp z (h2.comp z h1))
  have hψ_bdd : Bornology.IsBounded (Set.range ψ) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact (mem_ball_zero_iff.mp (hφ_bij.surjOn.mapsTo_invFunOn (hmemU z))).le
  have h0B : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hhB : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  have hne_inf : ∀ w ∈ Metric.ball (0 : ℂ) 1, m • φ w ≠ (∞ : OnePoint ℂ) := fun w hw heq ↦ by
    have h1 : φ w = z₀ := by
      calc φ w = m⁻¹ • (m • φ w) := (inv_smul_smul m (φ w)).symm
        _ = m⁻¹ • (∞ : OnePoint ℂ) := by rw [heq]
        _ = m⁻¹ • (m • z₀) := by rw [hm]
        _ = z₀ := inv_smul_smul m z₀
    exact hz₀_notU (h1 ▸ hφ_bij.mapsTo hw)
  obtain ⟨x₁, hx₁⟩ := OnePoint.ne_infty_iff_exists.mp (hne_inf 0 h0B)
  obtain ⟨x₂, hx₂⟩ := OnePoint.ne_infty_iff_exists.mp (hne_inf (1 / 2) hhB)
  have hconst := hψ_diff.apply_eq_apply_of_bounded hψ_bdd x₁ x₂
  have hψ₁ : ψ x₁ = 0 := by
    dsimp only [ψ, invφ]
    rw [hx₁, inv_smul_smul, hφ_bij.injOn.leftInvOn_invFunOn h0B]
  have hψ₂ : ψ x₂ = 1 / 2 := by
    dsimp only [ψ, invφ]
    rw [hx₂, inv_smul_smul, hφ_bij.injOn.leftInvOn_invFunOn hhB]
  rw [hψ₁, hψ₂] at hconst
  norm_num at hconst

private lemma tendsto_div_natCast_of_diff_tendsto {W : ℕ → ℂ}
    (hstep : Tendsto (fun n : ℕ ↦ W (n + 1) - W n) atTop (𝓝 (1 : ℂ))) :
    Tendsto (fun n : ℕ ↦ W n / (n : ℂ)) atTop (𝓝 (1 : ℂ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hstep (ε / 2) (half_pos hε)
  let K : ℝ := ‖W N - (N : ℂ)‖
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * K / ε)
  refine ⟨max (max N 1) M₀, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn1 : 1 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnM₀ : M₀ ≤ n := (le_max_right _ _).trans hn
  have hsum_eq : W n - (n : ℂ) - (W N - (N : ℂ)) =
      ∑ k ∈ Finset.Ico N n, (W (k + 1) - W k - 1) := by
    have htel : W n - W N = ∑ k ∈ Finset.Ico N n, (W (k + 1) - W k) := by
      clear hn hn1 hnM₀
      induction n, hnN using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top hm, ← ih]
        ring
    have hc : (n : ℂ) - (N : ℂ) = ∑ _k ∈ Finset.Ico N n, (1 : ℂ) := by simp [hnN]
    rw [Finset.sum_sub_distrib, ← htel, ← hc]
    ring
  have hnorm_sum : ‖∑ k ∈ Finset.Ico N n, (W (k + 1) - W k - 1)‖ ≤
      ((n - N : ℕ) : ℝ) * (ε / 2) := by
    calc ‖∑ k ∈ Finset.Ico N n, (W (k + 1) - W k - 1)‖
        ≤ ∑ k ∈ Finset.Ico N n, ‖W (k + 1) - W k - 1‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Ico N n, (ε / 2) := Finset.sum_le_sum fun k hk ↦ by
          simpa [dist_eq_norm] using (hN k (Finset.mem_Ico.mp hk).1).le
      _ = ((n - N : ℕ) : ℝ) * (ε / 2) := by simp
  have hnorm_diff : ‖W n - (n : ℂ)‖ ≤ K + (n : ℝ) * (ε / 2) := by
    have htri : ‖W n - (n : ℂ)‖ ≤ ‖W N - (N : ℂ)‖ +
        ‖W n - (n : ℂ) - (W N - (N : ℂ))‖ := by
      simpa using norm_add_le (W N - (N : ℂ)) (W n - (n : ℂ) - (W N - (N : ℂ)))
    have hsub_le : ((n - N : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n N
    have h1 : ‖W n - (n : ℂ)‖ ≤ K + ‖∑ k ∈ Finset.Ico N n, (W (k + 1) - W k - 1)‖ := by
      rw [← hsum_eq]; exact htri
    have h2 : K + ((n - N : ℕ) : ℝ) * (ε / 2) ≤ K + (n : ℝ) * (ε / 2) :=
      add_le_add_right (mul_le_mul_of_nonneg_right hsub_le (half_pos hε).le) K
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK_lt : K / (n : ℝ) < ε / 2 := by
    have h1 : 2 * K / ε < (n : ℝ) := hM₀.trans_le (by exact_mod_cast hnM₀)
    have h2 : 2 * K < (n : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    rw [div_lt_div_iff₀ hn_pos two_pos]
    linarith
  rw [dist_eq_norm, show W n / (n : ℂ) - 1 = (W n - (n : ℂ)) / (n : ℂ) by
    field_simp [hn_ne], norm_div, Complex.norm_natCast]
  calc ‖W n - (n : ℂ)‖ / (n : ℝ) ≤ (K + (n : ℝ) * (ε / 2)) / (n : ℝ) :=
        div_le_div_of_nonneg_right hnorm_diff hn_pos.le
    _ = K / (n : ℝ) + ε / 2 := by field_simp [hn_pos.ne']
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

private lemma eq_one_of_pow_eq_one_of_close {ν : ℕ} (hν : 1 ≤ ν) :
    ∃ δ > 0, ∀ ζ : ℂ, ‖ζ - 1‖ < δ → ζ ^ ν = 1 → ζ = 1 := by
  have hcont : ContinuousAt Complex.log 1 := continuousAt_clog one_mem_slitPlane
  have hev1 : ∀ᶠ z in 𝓝 (1 : ℂ), z ∈ slitPlane := isOpen_slitPlane.mem_nhds one_mem_slitPlane
  have hev2 : ∀ᶠ z in 𝓝 (1 : ℂ), ‖Complex.log z‖ < π / (ν : ℝ) := by
    have hlim : Tendsto (fun z : ℂ ↦ ‖Complex.log z‖) (𝓝 1) (𝓝 0) := by
      simpa [Complex.log_one] using hcont.norm.tendsto
    exact hlim.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hev1.and hev2)
  refine ⟨δ, hδ, fun ζ hdist hpow ↦ ?_⟩
  obtain ⟨hslit, hlog_lt⟩ := hball ζ (by simpa [mem_ball, dist_eq_norm] using hdist)
  have hζ_ne : ζ ≠ 0 := slitPlane_ne_zero hslit
  have hexp_log : Complex.exp (Complex.log ζ) = ζ := Complex.exp_log hζ_ne
  have hexp_one : Complex.exp ((ν : ℂ) * Complex.log ζ) = 1 := by
    rw [exp_natCast_mul, hexp_log, hpow]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_one
  have hk_norm : (ν : ℝ) * ‖Complex.log ζ‖ = |(k : ℝ)| * (2 * π) := by
    have h1 := congrArg norm hk
    simp only [norm_mul, Complex.norm_natCast, Complex.norm_intCast, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le] at h1
    exact h1
  have hlt_pi : (ν : ℝ) * ‖Complex.log ζ‖ < π := by
    have hν_pos : (0 : ℝ) < ν := by exact_mod_cast hν
    exact (mul_lt_mul_of_pos_left hlog_lt hν_pos).trans_eq (mul_div_cancel₀ π hν_pos.ne')
  have hk0 : k = 0 := by
    have hlt_half : |(k : ℝ)| < 1 / 2 := by nlinarith [Real.pi_pos]
    have hlt1 : |(k : ℤ)| < 1 := by exact_mod_cast (by linarith : |(k : ℝ)| < 1)
    exact Int.abs_lt_one_iff.mp hlt1
  have hmul0 : (ν : ℂ) * Complex.log ζ = 0 := by rw [hk, hk0]; simp
  have hlog0 : Complex.log ζ = 0 :=
    (mul_eq_zero.mp hmul0).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  rw [← hexp_log, hlog0, Complex.exp_zero]

private lemma analyticAt_iterate_zero {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (hF0 : F 0 = 0) :
    ∀ k : ℕ, AnalyticAt ℂ (F^[k]) 0 ∧ F^[k] 0 = 0 ∧ deriv (F^[k]) 0 = (deriv F 0) ^ k
  | 0 => ⟨analyticAt_id, rfl, by simp⟩
  | k + 1 => by
      obtain ⟨hk_an, hk0, hkd⟩ := analyticAt_iterate_zero hF hF0 k
      refine ⟨?_, by rw [Function.iterate_succ_apply', hk0, hF0], ?_⟩
      · rw [Function.iterate_succ']
        exact hF.comp_of_eq hk_an hk0
      · have hcomp := deriv_comp (0 : ℂ) (by rw [hk0]; exact hF.differentiableAt)
          hk_an.differentiableAt
        rw [← Function.iterate_succ'] at hcomp
        rw [hcomp, hk0, hkd, pow_succ', mul_comm]

private lemma exists_parabolicPetalNumber_of_isTangentToIdentity {F : ℂ → ℂ}
    (hF : AnalyticAt ℂ F 0) (hF0 : F 0 = 0) (hdF0 : deriv F 0 = 1)
    (hnot_id : ¬ F =ᶠ[𝓝 0] id) :
    ∃ ν : ℕ, HasParabolicPetalNumber F 0 ν := by
  let h : ℂ → ℂ := fun z ↦ F z - z
  have hh_an : AnalyticAt ℂ h 0 := hF.sub analyticAt_id
  have hne_top : analyticOrderAt h 0 ≠ ⊤ := fun htop ↦
    hnot_id ((_root_.analyticOrderAt_eq_top.mp htop).mono fun z (hz : F z - z = 0) ↦
      sub_eq_zero.mp hz)
  let m : ℕ := (analyticOrderAt h 0).toNat
  have hm_eq : analyticOrderAt h 0 = (m : ℕ∞) := (ENat.natCast_toNat hne_top).symm
  have hge2 : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt h 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hh_an]
    intro k hk
    interval_cases k
    · simp [h, hF0]
    · rw [iteratedDeriv_one]
      have hd : HasDerivAt h (deriv F 0 - 1) 0 :=
        hF.differentiableAt.hasDerivAt.sub (hasDerivAt_id 0)
      rw [hd.deriv, hdF0, sub_self]
  have hm_ge2 : 2 ≤ m := Nat.cast_le.mp (hm_eq ▸ hge2)
  refine ⟨m - 1, ⟨hF, hF0, hdF0⟩, by omega, ?_⟩
  rw [hm_eq]
  exact_mod_cast show m = (m - 1) + 1 by omega

private lemma isConnected_wideSector {R₀ : ℝ} (_hR₀ : 0 < R₀) :
    IsConnected (wideSector R₀) := by
  let H₁ : Set ℂ := {W : ℂ | R₀ < W.re + W.im / √3}
  let H₂ : Set ℂ := {W : ℂ | R₀ < W.re - W.im / √3}
  have hconv1 : Convex ℝ H₁ := fun x hx y hy a b ha hb hab ↦ by
    simp only [H₁, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; simp only [zero_mul, one_mul, zero_add]; exact hy
    · have h1 : a * R₀ < a * (x.re + x.im / √3) := mul_lt_mul_of_pos_left hx ha_pos
      have h2 : b * R₀ ≤ b * (y.re + y.im / √3) := mul_le_mul_of_nonneg_left hy.le hb
      have h3 : a * R₀ + b * R₀ = R₀ := by linear_combination R₀ * hab
      nlinarith [show a * x.re + b * y.re + (a * x.im + b * y.im) / √3 =
        a * (x.re + x.im / √3) + b * (y.re + y.im / √3) by ring]
  have hconv2 : Convex ℝ H₂ := fun x hx y hy a b ha hb hab ↦ by
    simp only [H₂, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; simp only [zero_mul, one_mul, zero_add]; exact hy
    · have h1 : a * R₀ < a * (x.re - x.im / √3) := mul_lt_mul_of_pos_left hx ha_pos
      have h2 : b * R₀ ≤ b * (y.re - y.im / √3) := mul_le_mul_of_nonneg_left hy.le hb
      have h3 : a * R₀ + b * R₀ = R₀ := by linear_combination R₀ * hab
      nlinarith [show a * x.re + b * y.re - (a * x.im + b * y.im) / √3 =
        a * (x.re - x.im / √3) + b * (y.re - y.im / √3) by ring]
  have hp : ((R₀ + 1 : ℝ) : ℂ) ∈ H₁ ∩ H₂ := by simp [H₁, H₂]
  have hpre : IsPreconnected (H₁ ∪ H₂) :=
    hconv1.isPreconnected.union' ⟨((R₀ + 1 : ℝ) : ℂ), hp⟩ hconv2.isPreconnected
  have hunion : H₁ ∪ H₂ = wideSector R₀ := by
    ext W
    have hmem : W ∈ wideSector R₀ ↔ R₀ < W.re + |W.im| / √3 := Iff.rfl
    simp only [H₁, H₂, mem_union, mem_ofPred_eq, div_eq_mul_inv, hmem]
    rcases le_total 0 W.im with him | him
    · rw [abs_of_nonneg him]
      exact ⟨fun h ↦ h.elim id fun h2 ↦ by
        have h3 : 0 ≤ W.im * (√3)⁻¹ := mul_nonneg him (inv_nonneg.mpr (Real.sqrt_nonneg 3))
        linarith, Or.inl⟩
    · rw [abs_of_nonpos him, neg_mul, ← sub_eq_add_neg]
      constructor
      · rintro (h1 | h2)
        · have h3 : W.im * (√3)⁻¹ ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg him (inv_nonneg.mpr (Real.sqrt_nonneg 3))
          linarith
        · exact h2
      · intro hW; exact Or.inr hW
  rw [← hunion]
  exact ⟨⟨((R₀ + 1 : ℝ) : ℂ), Or.inl hp.1⟩, hpre⟩

end Helpers

/-! ### Section 2: Proof of Doering–Mañé Recurrence for Parabolic Basins -/

section MainTheorem

/-- **Doering–Mañé Recurrence Theorem for Parabolic Basins** (Doering–Mañé 1991, Theorem 6.1):
for a class $\mathbb{K}$ map `f` with a simply connected parabolic basin `U`, Riemann map
`φ : ball 0 1 → U`, and conjugate inner function `g : ball 0 1 → ball 0 1` satisfying
`φ ∘ g = f ∘ φ` on `ball 0 1`, the radial boundary extension `Complex.innerRadialMap g` is
conservative with respect to `Complex.unitCircleMeasure`. -/
theorem conservative_innerRadialMap_of_isParabolicBasin
    {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} {φ : ℂ → OnePoint ℂ} {g : ℂ → ℂ}
    (hf : IsClassK E f) (hU : IsParabolicBasin E f U)
    (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1))
    (hg : Complex.IsInnerFunction g)
    (hconj : EqOn (φ ∘ g) (f ∘ φ) (Metric.ball 0 1)) :
    Conservative (Complex.innerRadialMap g) Complex.unitCircleMeasure := by
  obtain ⟨z₀, ⟨hz₀_fr, hz₀_Ec⟩, hfz₀, hlim⟩ := hU.2
  have hz₀_notU : z₀ ∉ U := fun h ↦ hz₀_fr.2 (hU.1.1.isOpen.interior_eq.symm ▸ h)
  obtain ⟨b, hbz₀, hb_notU⟩ :=
    exists_omitted_ne_of_bijOn_ball hU.1.1.isOpen hφ_bij hφ_md hz₀_notU
  obtain ⟨c_aux, hcz₀, hcb⟩ := exists_three_distinct_avoiding z₀ b
  obtain ⟨M₀, hM₀_0, _, hM₀_inf⟩ :=
    OnePoint.exists_smul_zero_one_infty_eq hcz₀.symm hbz₀.symm hcb
  let M : GL (Fin 2) ℂ := M₀⁻¹
  have hMz₀ : M • z₀ = ((0 : ℂ) : OnePoint ℂ) := by
    dsimp only [M]; rw [← hM₀_0, inv_smul_smul]
  have hMb : M • b = (∞ : OnePoint ℂ) := by
    dsimp only [M]; rw [← hM₀_inf, inv_smul_smul]
  have hMinv_0 : M⁻¹ • ((0 : ℂ) : OnePoint ℂ) = z₀ := by
    dsimp only [M]; rw [inv_inv, hM₀_0]
  -- Planar reduction: `U' = affineChart '' (M • U)`, `φ'`, `F`.
  let U' : Set ℂ := OnePoint.some ⁻¹' ((fun x ↦ M • x) '' U)
  let φ' : ℂ → ℂ := fun w ↦ OnePoint.affineChart (M • φ w)
  let F : ℂ → ℂ := fun z ↦ OnePoint.affineChart (M • f (M⁻¹ • (z : OnePoint ℂ)))
  have hM_not_inf_U : ∀ x ∈ U, M • x ≠ (∞ : OnePoint ℂ) := fun x hx heq ↦ by
    have hxb : x = b := by
      calc x = M⁻¹ • (M • x) := (inv_smul_smul M x).symm
        _ = M⁻¹ • (∞ : OnePoint ℂ) := by rw [heq]
        _ = M⁻¹ • (M • b) := by rw [hMb]
        _ = b := inv_smul_smul M b
    exact hb_notU (hxb ▸ hx)
  have hU'_open : IsOpen U' :=
    ((Homeomorph.smul M).isOpenMap _ hU.1.1.isOpen).preimage OnePoint.continuous_coe
  have h0_notU' : (0 : ℂ) ∉ U' := fun ⟨x, hxU, hx0⟩ ↦ by
    dsimp only at hx0
    have hxz : x = z₀ := by
      calc x = M⁻¹ • (M • x) := (inv_smul_smul M x).symm
        _ = M⁻¹ • ((0 : ℂ) : OnePoint ℂ) := by rw [hx0]
        _ = z₀ := hMinv_0
    exact hz₀_notU (hxz ▸ hxU)
  have hφ_ne_inf : ∀ w ∈ Metric.ball (0 : ℂ) 1, M • φ w ≠ (∞ : OnePoint ℂ) := fun w hw ↦
    hM_not_inf_U (φ w) (hφ_bij.mapsTo hw)
  have hcoe_φ' : ∀ w ∈ Metric.ball (0 : ℂ) 1, (φ' w : OnePoint ℂ) = M • φ w := fun w hw ↦ by
    obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.mp (hφ_ne_inf w hw)
    dsimp only [φ']
    rw [← hc, OnePoint.affineChart_coe]
  have hφ'_bij : BijOn φ' (Metric.ball 0 1) U' := by
    refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, fun z hz ↦ ?_⟩
    · refine ⟨φ w, hφ_bij.mapsTo hw, (hcoe_φ' w hw).symm⟩
    · have h1 : M • φ w₁ = M • φ w₂ := by
        rw [← hcoe_φ' w₁ hw₁, ← hcoe_φ' w₂ hw₂, heq]
      exact hφ_bij.injOn hw₁ hw₂ ((MulAction.toPerm M).injective h1)
    · obtain ⟨x, hxU, hxz⟩ := hz
      dsimp only at hxz
      obtain ⟨w, hwB, rfl⟩ := hφ_bij.surjOn hxU
      refine ⟨w, hwB, ?_⟩
      apply OnePoint.coe_injective
      rw [hcoe_φ' w hwB, hxz]
  have hM_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : OnePoint ℂ ↦ M • x) :=
    (contMDiff_const_smul (I := 𝓘(ℂ)) (n := (1 : WithTop ℕ∞)) M).mdifferentiable (by simp)
  have hφ'_diff : DifferentiableOn ℂ φ' (Metric.ball 0 1) := fun w hw ↦ by
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun u ↦ M • φ u) w :=
      (hM_md (φ w)).comp w ((hφ_md w hw).mdifferentiableAt (Metric.isOpen_ball.mem_nhds hw))
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) OnePoint.affineChart (M • φ w) :=
      mdifferentiableAt_atlas (OnePoint.mem_atlas_iff.mpr (Or.inl rfl))
        (by simpa [OnePoint.affineChart_source] using hφ_ne_inf w hw)
    exact (mdifferentiableAt_iff_differentiableAt.mp (h2.comp w h1)).differentiableWithinAt
  have hU'_sc : IsSimplyConnected U' := by
    have hinv_diff : DifferentiableOn ℂ (Function.invFunOn φ' (Metric.ball 0 1)) U' := by
      have h := DifferentiableOn.invFunOn hφ'_diff Metric.isOpen_ball hφ'_bij.injOn
      rwa [hφ'_bij.image_eq] at h
    let e : ↥(Metric.ball (0 : ℂ) 1) ≃ₜ ↥U' :=
      { toFun := fun w ↦ ⟨φ' w.val, hφ'_bij.mapsTo w.property⟩
        invFun := fun z ↦ ⟨Function.invFunOn φ' (Metric.ball 0 1) z.val,
          hφ'_bij.surjOn.mapsTo_invFunOn z.property⟩
        left_inv := fun w ↦ Subtype.ext (hφ'_bij.injOn.leftInvOn_invFunOn w.property)
        right_inv := fun z ↦ Subtype.ext (hφ'_bij.surjOn.rightInvOn_invFunOn z.property)
        continuous_toFun :=
          (hφ'_diff.continuousOn.comp_continuous continuous_subtypeVal fun w ↦
              w.property).subtype_mk _
        continuous_invFun :=
          (hinv_diff.continuousOn.comp_continuous continuous_subtypeVal fun z ↦
              z.property).subtype_mk _ }
    have : SimplyConnectedSpace ↥(Metric.ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).isSimplyConnected ⟨0, Metric.mem_ball_self one_pos⟩
    exact e.symm.toHomotopyEquiv.simplyConnectedSpace
  have hF_an : AnalyticAt ℂ F 0 := by
    have hMinv_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : OnePoint ℂ ↦ M⁻¹ • x) :=
      (contMDiff_const_smul (I := 𝓘(ℂ)) (n := (1 : WithTop ℕ∞)) M⁻¹).mdifferentiable (by simp)
    have hmf_ne : M • f (M⁻¹ • ((0 : ℂ) : OnePoint ℂ)) ≠ (∞ : OnePoint ℂ) := by
      rw [hMinv_0, hfz₀, hMz₀]; exact OnePoint.coe_ne_infty 0
    have hdiff_ev : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ F z := by
      have hm_cont : ContinuousAt (fun z : ℂ ↦ M⁻¹ • (z : OnePoint ℂ)) 0 :=
        (Homeomorph.smul M⁻¹).continuous.continuousAt.comp OnePoint.continuous_coe.continuousAt
      have hm_tend : Tendsto (fun z : ℂ ↦ M⁻¹ • (z : OnePoint ℂ)) (𝓝 0) (𝓝 z₀) := by
        simpa only [hMinv_0] using hm_cont.tendsto
      have h1 : ∀ᶠ (z : ℂ) in 𝓝 (0 : ℂ), M⁻¹ • (z : OnePoint ℂ) ∈ Eᶜ :=
        hm_tend.eventually (hf.isOpen_compl.mem_nhds hz₀_Ec)
      have h2 : ∀ᶠ (z : ℂ) in 𝓝 (0 : ℂ), M • f (M⁻¹ • (z : OnePoint ℂ)) ≠ (∞ : OnePoint ℂ) := by
        have hc : Tendsto (fun z : ℂ ↦ M • f (M⁻¹ • (z : OnePoint ℂ))) (𝓝 0) (𝓝 (M • f z₀)) :=
          (Homeomorph.smul M).continuous.continuousAt.tendsto.comp
            ((hf.continuousAt hz₀_Ec).tendsto.comp hm_tend)
        exact hc.eventually (OnePoint.isClosed_infty.isOpen_compl.mem_nhds (by
          rw [hfz₀, hMz₀]; exact OnePoint.coe_ne_infty 0))
      filter_upwards [h1, h2] with z hzEc hzne
      have hcz : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ ↦ (w : OnePoint ℂ)) z :=
        OnePoint.mdifferentiableAt_coe_comp_iff.mpr mdifferentiableAt_id
      have hfz : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (M⁻¹ • (z : OnePoint ℂ)) := hf.mdifferentiableAt hzEc
      have haz : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) OnePoint.affineChart
          (M • f (M⁻¹ • (z : OnePoint ℂ))) :=
        mdifferentiableAt_atlas (OnePoint.mem_atlas_iff.mpr (Or.inl rfl))
          (by simpa [OnePoint.affineChart_source] using hzne)
      exact mdifferentiableAt_iff_differentiableAt.mp
        (haz.comp z ((hM_md _).comp z (hfz.comp z ((hMinv_md _).comp z hcz))))
    exact Complex.analyticAt_iff_eventually_differentiableAt.mpr hdiff_ev
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    rw [hMinv_0, hfz₀, hMz₀, OnePoint.affineChart_coe]
  have hconj' : ∀ w ∈ Metric.ball (0 : ℂ) 1, φ' (g w) = F (φ' w) := fun w hw ↦ by
    dsimp only [F, φ']
    rw [hcoe_φ' w hw, inv_smul_smul]
    have hgw := hconj hw
    simp only [Function.comp_apply] at hgw
    rw [← hgw]
  have hlim' : ∀ w ∈ Metric.ball (0 : ℂ) 1, Tendsto (fun n : ℕ ↦ φ' (g^[n] w)) atTop (𝓝 0) :=
    fun w hw ↦ by
      have hit : ∀ n : ℕ, (φ' (g^[n] w) : OnePoint ℂ) = M • f^[n] (φ w) := fun n ↦ by
        induction n with
        | zero => simp [hcoe_φ' w hw]
        | succ n ih =>
          have hgnB : g^[n] w ∈ Metric.ball (0 : ℂ) 1 := hg.mapsTo.iterate n hw
          have hgn1B : g^[n + 1] w ∈ Metric.ball (0 : ℂ) 1 := hg.mapsTo.iterate (n + 1) hw
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hconj' _ hgnB]
          dsimp only [F]
          rw [hcoe_φ' _ hgnB, inv_smul_smul]
          have hfn_eq : f^[n] (φ w) = φ (g^[n] w) := by
            apply (MulAction.toPerm M).injective
            exact ih.symm.trans (hcoe_φ' _ hgnB)
          have hfg : M • f^[n + 1] (φ w) = M • φ (g^[n + 1] w) := by
            have h1 := hconj hgnB
            simp only [Function.comp_apply] at h1
            rw [Function.iterate_succ_apply', hfn_eq, ← h1]
            simp only [Function.iterate_succ_apply']
          have hmf_ne : M • f^[n + 1] (φ w) ≠ (∞ : OnePoint ℂ) := by
            rw [hfg]; exact hφ_ne_inf _ hgn1B
          have hc : ((OnePoint.affineChart (M • f^[n + 1] (φ w)) : ℂ) : OnePoint ℂ) =
              M • f^[n + 1] (φ w) := by
            obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.mp hmf_ne
            rw [← hy, OnePoint.affineChart_coe]
          rw [← hfn_eq, ← Function.iterate_succ_apply' f n (φ w)]
          exact hc
      have hMlim : Tendsto (fun n : ℕ ↦ M • f^[n] (φ w)) atTop (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
        rw [← hMz₀]
        exact (Homeomorph.smul M).continuous.continuousAt.tendsto.comp
          (hlim (φ w) (hφ_bij.mapsTo hw))
      have haff_cont : ContinuousAt OnePoint.affineChart ((0 : ℂ) : OnePoint ℂ) :=
        OnePoint.affineChart.continuousOn.continuousAt
          (OnePoint.affineChart.open_source.mem_nhds (by simp))
      have hc_tend := haff_cont.tendsto.comp hMlim
      simp only [Function.comp_def, OnePoint.affineChart_coe] at hc_tend
      exact hc_tend.congr fun n ↦ by rw [← hit n, OnePoint.affineChart_coe]
  -- Rule out `‖deriv F 0‖ < 1` and `1 < ‖deriv F 0‖`.
  have hnorm1 : ‖deriv F 0‖ = 1 := by
    rcases lt_trichotomy ‖deriv F 0‖ 1 with hlt | heq | hgt
    · exfalso
      let c : ℝ := (‖deriv F 0‖ + 1) / 2
      have hc_pos : 0 < c := by dsimp only [c]; linarith [norm_nonneg (deriv F 0)]
      have hc_lt : c < 1 := by dsimp only [c]; linarith
      have hdiff_F : HasDerivAt F (deriv F 0) 0 := hF_an.differentiableAt.hasDerivAt
      have hslope := (hasDerivAt_iff_isLittleO.mp hdiff_F).bound
        (show (0 : ℝ) < c - ‖deriv F 0‖ by dsimp only [c]; linarith)
      have hMinv_cont : ContinuousAt (fun z : ℂ ↦ M⁻¹ • (z : OnePoint ℂ)) 0 :=
        (Homeomorph.smul M⁻¹).continuous.continuousAt.comp OnePoint.continuous_coe.continuousAt
      have hMinv_tend : Tendsto (fun z : ℂ ↦ M⁻¹ • (z : OnePoint ℂ)) (𝓝 0) (𝓝 z₀) := by
        simpa only [hMinv_0] using hMinv_cont.tendsto
      have hev1 : ∀ᶠ (z : ℂ) in 𝓝 (0 : ℂ), M⁻¹ • (z : OnePoint ℂ) ∈ Eᶜ :=
        hMinv_tend.eventually (hf.isOpen_compl.mem_nhds hz₀_Ec)
      have hmf_tend : Tendsto (fun z : ℂ ↦ M • f (M⁻¹ • (z : OnePoint ℂ))) (𝓝 0) (𝓝 (M • f z₀)) :=
        (Homeomorph.smul M).continuous.continuousAt.tendsto.comp
          ((hf.continuousAt hz₀_Ec).tendsto.comp hMinv_tend)
      have hev2 : ∀ᶠ (z : ℂ) in 𝓝 (0 : ℂ), M • f (M⁻¹ • (z : OnePoint ℂ)) ≠ (∞ : OnePoint ℂ) :=
        hmf_tend.eventually (OnePoint.isClosed_infty.isOpen_compl.mem_nhds (by
          rw [hfz₀, hMz₀]; exact OnePoint.coe_ne_infty 0))
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hslope.and (hev1.and hev2))
      have hF_bd : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖F z‖ ≤ c * ‖z‖ := fun z hz ↦ by
        have h1 : ‖F z - F 0 - (z - 0) • deriv F 0‖ ≤ (c - ‖deriv F 0‖) * ‖z - 0‖ :=
          (hball z hz).1
        rw [hF0, sub_zero, sub_zero, smul_eq_mul, norm_sub_rev] at h1
        have h2 : ‖F z‖ - ‖z * deriv F 0‖ ≤ ‖z * deriv F 0 - F z‖ :=
          (norm_sub_norm_le (F z) (z * deriv F 0)).trans_eq (norm_sub_rev _ _)
        rw [norm_mul] at h2
        linarith
      have hiter : ∀ (n : ℕ) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) r →
          F^[n] z ∈ Metric.ball (0 : ℂ) r ∧ ‖F^[n] z‖ ≤ c ^ n * ‖z‖ ∧
            f^[n] (M⁻¹ • (z : OnePoint ℂ)) = M⁻¹ • (F^[n] z : OnePoint ℂ) ∧
            f^[n] (M⁻¹ • (z : OnePoint ℂ)) ∈ Eᶜ := by
        intro n
        induction n with
        | zero =>
          intro z hz
          exact ⟨hz, by simp, rfl, (hball z hz).2.1⟩
        | succ n ih =>
          intro z hz
          obtain ⟨hn_B, hn_norm, hn_eq, -⟩ := ih hz
          have hFn1_norm : ‖F (F^[n] z)‖ ≤ c ^ (n + 1) * ‖z‖ := by
            calc ‖F (F^[n] z)‖ ≤ c * ‖F^[n] z‖ := hF_bd _ hn_B
              _ ≤ c * (c ^ n * ‖z‖) := mul_le_mul_of_nonneg_left hn_norm hc_pos.le
              _ = c ^ (n + 1) * ‖z‖ := by rw [pow_succ']; ring
          have hFn1_B : F^[n + 1] z ∈ Metric.ball (0 : ℂ) r := by
            rw [Function.iterate_succ_apply', mem_ball_zero_iff]
            have hz_lt : ‖z‖ < r := mem_ball_zero_iff.mp hz
            have hcn : c ^ (n + 1) < 1 := pow_lt_one₀ hc_pos.le hc_lt (Nat.succ_ne_zero n)
            calc ‖F (F^[n] z)‖ ≤ c ^ (n + 1) * ‖z‖ := hFn1_norm
              _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hcn.le (norm_nonneg z)
              _ < r := by linarith
          have hMf_ne : M • f (M⁻¹ • (F^[n] z : OnePoint ℂ)) ≠ (∞ : OnePoint ℂ) :=
            (hball _ hn_B).2.2
          have hcoe_F : (F (F^[n] z) : OnePoint ℂ) = M • f (M⁻¹ • (F^[n] z : OnePoint ℂ)) := by
            obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.mp hMf_ne
            dsimp only [F]; rw [← hy, OnePoint.affineChart_coe]
          have hfn1_eq : f^[n + 1] (M⁻¹ • (z : OnePoint ℂ)) =
              M⁻¹ • (F^[n + 1] z : OnePoint ℂ) := by
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hn_eq, hcoe_F,
              inv_smul_smul]
          refine ⟨hFn1_B, by simpa [Function.iterate_succ_apply'] using hFn1_norm, hfn1_eq, ?_⟩
          rw [hfn1_eq]
          exact (hball _ hFn1_B).2.1
      let W₀ : Set (OnePoint ℂ) :=
        (fun z : ℂ ↦ M⁻¹ • (z : OnePoint ℂ)) '' Metric.ball (0 : ℂ) r
      have hW₀_open : IsOpen W₀ := by
        have hW₀_eq : W₀ = (Homeomorph.smul M⁻¹) '' (OnePoint.some '' Metric.ball (0 : ℂ) r) := by
          ext x; simp [W₀, Set.mem_image]
        rw [hW₀_eq]
        exact (Homeomorph.smul M⁻¹).isOpenMap _
          (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball)
      have hz₀_W₀ : z₀ ∈ W₀ := ⟨0, Metric.mem_ball_self hr, hMinv_0⟩
      have hW₀_normal : IsNormalIterateOn E f W₀ := by
        refine ⟨?_, ?_, ?_⟩
        · rintro _ ⟨z, hz, rfl⟩; exact (hball z hz).2.1
        · rintro n _ ⟨z, hz, rfl⟩; exact (hiter n hz).2.2.2
        · intro x₀ hx₀ W hW
          obtain ⟨ε, hε, hεW⟩ := Metric.mem_uniformity_dist.mp hW
          let sph_map : ℂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
            fun w ↦ riemannSphereEquiv (M⁻¹ • (w : OnePoint ℂ))
          have hsph_cont : Continuous sph_map :=
            riemannSphereEquiv.continuous.comp
              ((Homeomorph.smul M⁻¹).continuous.comp OnePoint.continuous_coe)
          have hsph0 : sph_map 0 = riemannSphereEquiv z₀ := by simp [sph_map, hMinv_0]
          obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.mp (hsph_cont.continuousAt (x := 0))
            (ε / 2) (half_pos hε)
          have hc_pow : Tendsto (fun n : ℕ ↦ c ^ n * r) atTop (𝓝 0) := by
            simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc_pos.le hc_lt).mul_const r
          obtain ⟨N, hN⟩ := eventually_atTop.mp (hc_pow.eventually (Iio_mem_nhds hδ))
          have hsmall_tail : ∀ n : ℕ, N ≤ n → ∀ x ∈ W₀,
              dist (riemannSphereEquiv (f^[n] x)) (riemannSphereEquiv z₀) < ε / 2 := by
            rintro n hn _ ⟨z, hzB, rfl⟩
            rw [(hiter n hzB).2.2.1, ← hsph0]
            refine hδ_sub ?_
            rw [dist_zero_right]
            have hnz : ‖F^[n] z‖ ≤ c ^ n * ‖z‖ := (hiter n hzB).2.1
            have hcn_le : c ^ n ≤ c ^ N := pow_le_pow_of_le_one hc_pos.le hc_lt.le hn
            have hz_lt : ‖z‖ < r := mem_ball_zero_iff.mp hzB
            calc ‖F^[n] z‖ ≤ c ^ n * ‖z‖ := hnz
              _ ≤ c ^ N * r := mul_le_mul hcn_le hz_lt.le (norm_nonneg z) (pow_nonneg hc_pos.le N)
              _ < δ := hN N le_rfl
          have hhead : ∀ n < N, ∀ᶠ x in 𝓝[W₀] x₀,
              dist (riemannSphereEquiv (f^[n] x₀)) (riemannSphereEquiv (f^[n] x)) < ε := by
            intro n _
            have hx₀_dom : x₀ ∈ iterateDom E f n := fun j _ ↦ by
              obtain ⟨z, hzB, rfl⟩ := hx₀; exact (hiter j hzB).2.2.2
            have hfn_cont : ContinuousAt (f^[n]) x₀ :=
              ((hf.mdifferentiableOn_iterate_iterateDom n x₀ hx₀_dom).mdifferentiableAt
                ((hf.isOpen_iterateDom n).mem_nhds hx₀_dom)).continuousAt
            have hcomp_cont : ContinuousAt (fun x ↦ riemannSphereEquiv (f^[n] x)) x₀ :=
              riemannSphereEquiv.continuous.continuousAt.comp hfn_cont
            have hdist := Metric.tendsto_nhds.mp hcomp_cont.tendsto ε hε
            refine mem_nhdsWithin_of_mem_nhds (hdist.mono fun x hx ↦ ?_)
            rwa [dist_comm]
          have hfin : ∀ᶠ x in 𝓝[W₀] x₀, ∀ n ∈ Finset.range N,
              dist (riemannSphereEquiv (f^[n] x₀)) (riemannSphereEquiv (f^[n] x)) < ε :=
            (Filter.eventually_all_finset (Finset.range N)).mpr fun n hn ↦
              hhead n (Finset.mem_range.mp hn)
          filter_upwards [hfin, self_mem_nhdsWithin] with x hx_head hx_W₀ n
          apply hεW
          by_cases hnN : n < N
          · exact hx_head n (Finset.mem_range.mpr hnN)
          · have hge : N ≤ n := not_lt.mp hnN
            calc dist (riemannSphereEquiv (f^[n] x₀)) (riemannSphereEquiv (f^[n] x))
                ≤ dist (riemannSphereEquiv (f^[n] x₀)) (riemannSphereEquiv z₀) +
                  dist (riemannSphereEquiv z₀) (riemannSphereEquiv (f^[n] x)) :=
                    dist_triangle _ _ _
              _ < ε / 2 + ε / 2 := by
                  rw [dist_comm (riemannSphereEquiv z₀)]
                  exact add_lt_add (hsmall_tail n hge x₀ hx₀) (hsmall_tail n hge x hx_W₀)
              _ = ε := by ring
      have hz₀_F : z₀ ∈ sphereFatouSet E f :=
        subset_sphereFatouSet_of_isNormalIterateOn hW₀_open hW₀_normal hz₀_W₀
      exact hU.1.1.frontier_subset_sphereJuliaSet hz₀_fr hz₀_F
    · exact heq
    · exfalso
      let c : ℝ := (1 + ‖deriv F 0‖) / 2
      have hc_gt : 1 < c := by dsimp only [c]; linarith
      have hdiff_F : HasDerivAt F (deriv F 0) 0 := hF_an.differentiableAt.hasDerivAt
      have hslope := (hasDerivAt_iff_isLittleO.mp hdiff_F).bound
        (show (0 : ℝ) < ‖deriv F 0‖ - c by dsimp only [c]; linarith)
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hslope
      have hF_low : ∀ z ∈ Metric.ball (0 : ℂ) r, c * ‖z‖ ≤ ‖F z‖ := fun z hz ↦ by
        have h1 : ‖F z - F 0 - (z - 0) • deriv F 0‖ ≤ (‖deriv F 0‖ - c) * ‖z - 0‖ := hball z hz
        rw [hF0, sub_zero, sub_zero, smul_eq_mul, norm_sub_rev] at h1
        have h2 : ‖z * deriv F 0‖ - ‖F z‖ ≤ ‖z * deriv F 0 - F z‖ := norm_sub_norm_le _ _
        rw [norm_mul] at h2
        linarith
      let z_seq : ℕ → ℂ := fun n ↦ φ' (g^[n] 0)
      have hz_lim : Tendsto z_seq atTop (𝓝 0) := hlim' 0 (Metric.mem_ball_self one_pos)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hz_lim.eventually (Metric.ball_mem_nhds 0 hr))
      have hgrow : ∀ m : ℕ, c ^ m * ‖z_seq N‖ ≤ ‖z_seq (N + m)‖ := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          have hNm_B : z_seq (N + m) ∈ Metric.ball (0 : ℂ) r := hN (N + m) (Nat.le_add_right N m)
          have hstep_eq : z_seq (N + (m + 1)) = F (z_seq (N + m)) := by
            dsimp only [z_seq]
            rw [← add_assoc, Function.iterate_succ_apply']
            exact hconj' _ (hg.mapsTo.iterate (N + m) (Metric.mem_ball_self one_pos))
          rw [hstep_eq]
          calc c ^ (m + 1) * ‖z_seq N‖ = c * (c ^ m * ‖z_seq N‖) := by rw [pow_succ']; ring
            _ ≤ c * ‖z_seq (N + m)‖ := mul_le_mul_of_nonneg_left ih (by linarith)
            _ ≤ ‖F (z_seq (N + m))‖ := hF_low _ hNm_B
      have hzN_pos : 0 < ‖z_seq N‖ := norm_pos_iff.mpr fun h0 ↦ h0_notU'
        (h0 ▸ hφ'_bij.mapsTo (hg.mapsTo.iterate N (Metric.mem_ball_self one_pos)))
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (r / ‖z_seq N‖) hc_gt
      have hlt : ‖z_seq (N + m)‖ < r := mem_ball_zero_iff.mp (hN (N + m) (Nat.le_add_right N m))
      have hcontra : c ^ m * ‖z_seq N‖ < r := (hgrow m).trans_lt hlt
      exact lt_asymm ((div_lt_iff₀ hzN_pos).mp hm) hcontra
  -- Apply the planar root-of-unity theorem and pass to `Fq := F^[q]`, `gq := g^[q]`.
  obtain ⟨q, hq_pos, hpow_q⟩ := exists_pow_deriv_eq_one_of_parabolic_planar hU'_open hU'_sc
    h0_notU' hφ'_bij hφ'_diff hg.differentiableOn hg.mapsTo hF_an hF0 hconj' hlim' hnorm1
  let Fq : ℂ → ℂ := F^[q]
  let gq : ℂ → ℂ := g^[q]
  have hFq_it := analyticAt_iterate_zero hF_an hF0 q
  have hFq_an : AnalyticAt ℂ Fq 0 := hFq_it.1
  have hFq0 : Fq 0 = 0 := hFq_it.2.1
  have hdFq0 : deriv Fq 0 = 1 := hFq_it.2.2.trans hpow_q
  have hgq_inner : Complex.IsInnerFunction gq := hg.iterate q
  have hconj_q : ∀ w ∈ Metric.ball (0 : ℂ) 1, φ' (gq w) = Fq (φ' w) := fun w hw ↦ by
    have hrec : ∀ k : ℕ, ∀ u ∈ Metric.ball (0 : ℂ) 1, φ' (g^[k] u) = F^[k] (φ' u) := fun k ↦ by
      induction k with
      | zero => intro u _; rfl
      | succ k ih =>
        intro u hu
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          hconj' _ (hg.mapsTo.iterate k hu), ih u hu]
    exact hrec q w hw
  have hnot_id : ¬ Fq =ᶠ[𝓝 0] id := by
    intro hev
    obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    let orb : ℕ → ℂ := fun n ↦ φ' (gq^[n] 0)
    have horb_lim : Tendsto orb atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ φ' (g^[m] 0)) atTop (𝓝 0) :=
        hlim' 0 (Metric.mem_ball_self one_pos)
      have hmul : Tendsto (fun n : ℕ ↦ q * n) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦
          ⟨b, fun n hn ↦ le_trans hn (Nat.le_mul_of_pos_left n hq_pos)⟩
      exact (h1.comp hmul).congr fun n ↦ by simp [orb, gq, Function.iterate_mul]
    obtain ⟨N, hN⟩ := eventually_atTop.mp (horb_lim.eventually (Metric.ball_mem_nhds 0 hρ))
    have hstab : ∀ m : ℕ, orb (N + m) = orb N := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [← add_assoc, show orb (N + m + 1) = Fq (orb (N + m)) from by
          dsimp only [orb]
          rw [Function.iterate_succ_apply', hconj_q _
            (hgq_inner.mapsTo.iterate (N + m) (Metric.mem_ball_self one_pos))],
          ih, hρ_ball (orb N) (hN N le_rfl)]
        rfl
    have h0_eq : orb N = 0 := tendsto_nhds_unique
      (tendsto_const_nhds.congr fun m ↦ (hstab m).symm)
      (horb_lim.comp ((tendsto_add_atTop_nat N).congr fun m ↦ add_comm m N))
    exact h0_notU'
      (h0_eq ▸ hφ'_bij.mapsTo (hgq_inner.mapsTo.iterate N (Metric.mem_ball_self one_pos)))
  obtain ⟨ν, hpetal⟩ :=
    exists_parabolicPetalNumber_of_isTangentToIdentity hFq_an hFq0 hdFq0 hnot_id
  obtain ⟨hν, g_cof, hg_cof_an, hg_cof0, hFg⟩ :=
    hasParabolicPetalNumber_iff_exists_eventuallyEq_pow_mul.mp hpetal
  have hFg' : (fun z ↦ Fq z - z) =ᶠ[𝓝 0] fun z ↦ z ^ (ν + 1) * g_cof z := by
    simpa only [sub_zero] using hFg
  set a : ℂ := g_cof 0
  have ha0 : a ≠ 0 := hg_cof0
  have hν_ne : (ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hνa_ne : -((ν : ℂ) * a) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hν_ne ha0)
  -- Pick initial root `u₀` and align along `z_n := φ' (gq^[n] 0)` to select exact direction `u`.
  let u₀ : ℂ := Complex.exp (((ν : ℂ)⁻¹) * Complex.log (-((ν : ℂ) * a))⁻¹)
  have hu₀_pow : (-(ν : ℂ) * a) * u₀ ^ ν = 1 := by
    have hpow : u₀ ^ ν = (-((ν : ℂ) * a))⁻¹ := by
      dsimp only [u₀]
      rw [← exp_natCast_mul, ← mul_assoc, mul_inv_cancel₀ hν_ne, one_mul,
        Complex.exp_log (inv_ne_zero hνa_ne)]
    rw [neg_mul, hpow, mul_inv_cancel₀ hνa_ne]
  have hu₀_ne : u₀ ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨r₀, M₀, hr₀, hM₀_nn, hgerm₀⟩ := exists_petal_germs_zero hν hFq_an hg_cof_an rfl hFg'
    hu₀_pow Filter.univ_mem
  let z_n : ℕ → ℂ := fun n ↦ φ' (gq^[n] 0)
  have hz_ne : ∀ n : ℕ, z_n n ≠ 0 := fun n h0 ↦ h0_notU'
    (h0 ▸ hφ'_bij.mapsTo (hgq_inner.mapsTo.iterate n (Metric.mem_ball_self one_pos)))
  have hz_step : ∀ n : ℕ, z_n (n + 1) = Fq (z_n n) := fun n ↦ by
    dsimp only [z_n]
    rw [Function.iterate_succ_apply',
      hconj_q _ (hgq_inner.mapsTo.iterate n (Metric.mem_ball_self one_pos))]
  have hz_lim : Tendsto z_n atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ φ' (g^[m] 0)) atTop (𝓝 0) :=
      hlim' 0 (Metric.mem_ball_self one_pos)
    have hmul : Tendsto (fun n : ℕ ↦ q * n) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦
        ⟨b, fun n hn ↦ le_trans hn (Nat.le_mul_of_pos_left n hq_pos)⟩
    exact (h1.comp hmul).congr fun n ↦ by simp [z_n, gq, Function.iterate_mul]
  let w₀_n : ℕ → ℂ := fun n ↦ u₀⁻¹ * z_n n
  have hw₀_ne : ∀ n : ℕ, w₀_n n ≠ 0 := fun n ↦ mul_ne_zero (inv_ne_zero hu₀_ne) (hz_ne n)
  have hw₀_lim : Tendsto w₀_n atTop (𝓝 0) := by
    simpa [w₀_n] using tendsto_const_nhds.mul hz_lim
  let q₀ : ℂ → ℂ := fun w ↦ 1 + u₀ ^ ν * w ^ ν * g_cof (u₀ * w)
  have hw₀_step : ∀ᶠ n in atTop,
      w₀_n (n + 1) = w₀_n n * q₀ (w₀_n n) ∧ q₀ (w₀_n n) ∈ slitPlane := by
    filter_upwards [hw₀_lim.eventually (Metric.ball_mem_nhds 0 hr₀)] with n hn
    obtain ⟨-, -, hslit, -, hF_eq, -⟩ := hgerm₀ (w₀_n n) hn
    refine ⟨?_, hslit⟩
    have huw : u₀ * w₀_n n = z_n n := mul_inv_cancel_left₀ hu₀_ne (z_n n)
    calc w₀_n (n + 1) = u₀⁻¹ * z_n (n + 1) := rfl
      _ = u₀⁻¹ * Fq (u₀ * w₀_n n) := by rw [hz_step, huw]
      _ = u₀⁻¹ * (u₀ * w₀_n n * q₀ (w₀_n n)) := by rw [hF_eq]
      _ = w₀_n n * q₀ (w₀_n n) := by rw [← mul_assoc, inv_mul_cancel_left₀ hu₀_ne]
  let W_n : ℕ → ℂ := fun n ↦ (w₀_n n ^ ν)⁻¹
  have hW_step : Tendsto (fun n : ℕ ↦ W_n (n + 1) - W_n n) atTop (𝓝 (1 : ℂ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hM01 : 0 < M₀ + 1 := by linarith
    have hev_small : ∀ᶠ n in atTop, w₀_n n ∈ Metric.ball (0 : ℂ) r₀ ∧
        ‖w₀_n n‖ < ε / (M₀ + 1) := by
      have hw₀_norm0 : Tendsto (fun n : ℕ ↦ ‖w₀_n n‖) atTop (𝓝 (0 : ℝ)) := by
        simpa only [norm_zero] using hw₀_lim.norm
      exact (hw₀_lim.eventually (Metric.ball_mem_nhds 0 hr₀)).and
        (hw₀_norm0.eventually (Iio_mem_nhds (div_pos hε hM01)))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_small.and hw₀_step)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨⟨hn_r, hn_eps⟩, hn_step, _⟩ := hN n hn
    obtain ⟨-, -, -, -, -, hbound⟩ := hgerm₀ (w₀_n n) hn_r
    have hbd := hbound (hw₀_ne n)
    have hW_next : W_n (n + 1) = (w₀_n n ^ ν * q₀ (w₀_n n) ^ ν)⁻¹ := by
      dsimp only [W_n]; rw [hn_step, mul_pow]
    rw [dist_eq_norm, hW_next]
    calc ‖(w₀_n n ^ ν * q₀ (w₀_n n) ^ ν)⁻¹ - (w₀_n n ^ ν)⁻¹ - 1‖
        ≤ M₀ * ‖w₀_n n‖ := hbd
      _ ≤ (M₀ + 1) * ‖w₀_n n‖ := by nlinarith [norm_nonneg (w₀_n n)]
      _ < (M₀ + 1) * (ε / (M₀ + 1)) := mul_lt_mul_of_pos_left hn_eps hM01
      _ = ε := by field_simp
  have hW_ces : Tendsto (fun n : ℕ ↦ W_n n / (n : ℂ)) atTop (𝓝 (1 : ℂ)) :=
    tendsto_div_natCast_of_diff_tendsto hW_step
  have hW_re_div : Tendsto (fun n : ℕ ↦ (W_n n).re / (n : ℝ)) atTop (𝓝 1) := by
    have h1 := Complex.continuous_re.continuousAt.tendsto.comp hW_ces
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [div_natCast_re]
  have hW_re_pos : ∀ᶠ n : ℕ in atTop, 0 < (W_n n).re := by
    filter_upwards [eventually_ge_atTop 1,
      hW_re_div.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hgt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 := (lt_div_iff₀ hn_pos).mp hgt
    linarith
  have hW_ratio : Tendsto (fun n : ℕ ↦ W_n (n + 1) / W_n n) atTop (𝓝 (1 : ℂ)) := by
    have hn_ratio : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) / (n : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      have hinv : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun n ↦ by
          rw [Function.comp_apply, norm_inv, Complex.norm_natCast]
      have hadd := (tendsto_const_nhds (x := (1 : ℂ))).add hinv
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hne]
    have hW_ces1 : Tendsto (fun n : ℕ ↦ W_n (n + 1) / ((n + 1 : ℕ) : ℂ)) atTop (𝓝 (1 : ℂ)) :=
      hW_ces.comp (tendsto_add_atTop_nat 1)
    have hprod := (hW_ces1.div hW_ces one_ne_zero).mul hn_ratio
    rw [div_one, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hW_re_pos] with n hn hre
    have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hWne : W_n n ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Pi.div_apply]
    field_simp [hne, hWne, hn1]
  let ω_n : ℕ → ℂ := fun n ↦ w₀_n n * Complex.exp (((ν : ℂ)⁻¹) * Complex.log (W_n n))
  have hω_pow : ∀ n : ℕ, ω_n n ^ ν = 1 := fun n ↦ by
    dsimp only [ω_n]
    rw [mul_pow, ← exp_natCast_mul, ← mul_assoc, mul_inv_cancel₀ hν_ne, one_mul,
      Complex.exp_log (inv_ne_zero (pow_ne_zero ν (hw₀_ne n)))]
    exact mul_inv_cancel₀ (pow_ne_zero ν (hw₀_ne n))
  have hω_ratio : Tendsto (fun n : ℕ ↦ ω_n (n + 1) / ω_n n) atTop (𝓝 (1 : ℂ)) := by
    have hq0_lim : Tendsto (fun n : ℕ ↦ q₀ (w₀_n n)) atTop (𝓝 1) := by
      have hzu : AnalyticAt ℂ (fun w : ℂ ↦ u₀ * w) 0 := analyticAt_const.fun_mul analyticAt_id
      have hq0_an : AnalyticAt ℂ q₀ 0 :=
        analyticAt_const.fun_add ((analyticAt_const.fun_mul (analyticAt_id.fun_pow ν)).fun_mul
          (hg_cof_an.comp_of_eq hzu (by simp)))
      have hq0_zero : q₀ 0 = 1 := by simp [q₀, zero_pow (show ν ≠ 0 by omega)]
      exact (hq0_zero ▸ hq0_an.continuousAt.tendsto).comp hw₀_lim
    have hlog_ratio : Tendsto (fun n : ℕ ↦ Complex.exp (((ν : ℂ)⁻¹) *
        Complex.log (W_n (n + 1) / W_n n))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun z : ℂ ↦ Complex.exp (((ν : ℂ)⁻¹) * Complex.log z)) (𝓝 1) (𝓝 1) := by
        have hc := ((continuousAt_clog one_mem_slitPlane).const_mul
          ((ν : ℂ)⁻¹)).cexp
        simpa [Complex.log_one] using hc.tendsto
      exact h1.comp hW_ratio
    have hprod := hq0_lim.mul hlog_ratio
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [hw₀_step, hW_re_pos, (tendsto_add_atTop_nat 1).eventually hW_re_pos]
      with n hstep hre1 hre2
    have hW1_ne : W_n n ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hre1; exact lt_irrefl 0 hre1
    have hW2_ne : W_n (n + 1) ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.zero_re] at hre2; exact lt_irrefl 0 hre2
    have harg1 : |(W_n n).arg| < π / 2 := abs_lt.mpr
      ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre1),
        Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre1)⟩
    have harg2 : |(W_n (n + 1)).arg| < π / 2 := abs_lt.mpr
      ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre2),
        Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre2)⟩
    have hlog_sub : Complex.log (W_n (n + 1) / W_n n) =
        Complex.log (W_n (n + 1)) - Complex.log (W_n n) := by
      have hexp_eq : Complex.exp (Complex.log (W_n (n + 1)) - Complex.log (W_n n)) =
          W_n (n + 1) / W_n n := by
        rw [Complex.exp_sub, Complex.exp_log hW2_ne, Complex.exp_log hW1_ne]
      rw [← hexp_eq, Complex.log_exp]
      · simp only [Complex.sub_im, Complex.log_im]
        linarith [(abs_lt.mp harg1).2, (abs_lt.mp harg2).1]
      · simp only [Complex.sub_im, Complex.log_im]
        linarith [(abs_lt.mp harg1).1, (abs_lt.mp harg2).2]
    dsimp only [ω_n]
    rw [hlog_sub, hstep.1, mul_sub, Complex.exp_sub]
    field_simp [hw₀_ne n, Complex.exp_ne_zero _]
  obtain ⟨δ_rt, hδ_rt, hrt_iso⟩ := eq_one_of_pow_eq_one_of_close hν
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hω_ratio.eventually (Metric.ball_mem_nhds 1 hδ_rt))
  have hω_const : ∀ n : ℕ, N₁ ≤ n → ω_n n = ω_n N₁ := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have hr1 : (ω_n (m + 1) / ω_n m) ^ ν = 1 := by
        rw [div_pow, hω_pow (m + 1), hω_pow m, div_one]
      have hclose : ‖ω_n (m + 1) / ω_n m - 1‖ < δ_rt := by
        simpa [mem_ball, dist_eq_norm] using hN₁ m hm
      have heq1 : ω_n (m + 1) / ω_n m = 1 := hrt_iso _ hclose hr1
      have hωne : ω_n m ≠ 0 := mul_ne_zero (hw₀_ne m) (Complex.exp_ne_zero _)
      rw [← ih, ← (div_eq_one_iff_eq hωne).mp heq1]
  let ζ : ℂ := ω_n N₁
  have hζ_pow : ζ ^ ν = 1 := hω_pow N₁
  let u : ℂ := u₀ * ζ
  have hu_pow : (-(ν : ℂ) * a) * u ^ ν = 1 := by
    dsimp only [u]; rw [mul_pow, hζ_pow, mul_one]; exact hu₀_pow
  have hu_ne : u ≠ 0 := mul_ne_zero hu₀_ne (fun h0 ↦ by
    simp [h0, zero_pow (show ν ≠ 0 by omega)] at hζ_pow)
  let wFun : ℂ → ℂ := fun W ↦ Complex.exp (-((ν : ℂ)⁻¹) * Complex.log W)
  have hz_eq_wFun : ∀ n : ℕ, N₁ ≤ n → z_n n = u * wFun (W_n n) := fun n hn ↦ by
    have hωeq : ω_n n = ζ := hω_const n hn
    have hwn : w₀_n n = ζ * wFun (W_n n) := by
      calc w₀_n n = ω_n n * Complex.exp (-((ν : ℂ)⁻¹) * Complex.log (W_n n)) := by
            dsimp only [ω_n]; rw [mul_assoc, neg_mul, ← Complex.exp_add, add_neg_cancel,
              Complex.exp_zero, mul_one]
        _ = ζ * wFun (W_n n) := by rw [hωeq]
    calc z_n n = u₀ * w₀_n n := (mul_inv_cancel_left₀ hu₀_ne (z_n n)).symm
      _ = u₀ * (ζ * wFun (W_n n)) := by rw [hwn]
      _ = u * wFun (W_n n) := by dsimp only [u]; ring
  -- Define open neighborhood `V` around `0` where `Fq` agrees with `M • f^[q] (M⁻¹ • ·)`.
  let preDom : Set ℂ := (fun z : ℂ ↦ M⁻¹ • (z : OnePoint ℂ)) ⁻¹' iterateDom E f q
  have hpre_open : IsOpen preDom := (hf.isOpen_iterateDom q).preimage
    ((Homeomorph.smul M⁻¹).continuous.comp OnePoint.continuous_coe)
  let V : Set ℂ := ⋂ j ∈ Finset.range (q + 1),
    (preDom ∩ {z : ℂ | M • f^[j] (M⁻¹ • (z : OnePoint ℂ)) ≠ (∞ : OnePoint ℂ)})
  have hV_open : IsOpen V := by
    refine isOpen_biInter_finset fun j hj ↦ ?_
    have hj_le : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub_dom : ∀ z ∈ preDom, M⁻¹ • (z : OnePoint ℂ) ∈ iterateDom E f j :=
      fun z hz i hi ↦ hz i (hi.trans_le hj_le)
    have hfj_cont : ContinuousOn (fun z : ℂ ↦ M • f^[j] (M⁻¹ • (z : OnePoint ℂ))) preDom :=
      (Homeomorph.smul M).continuous.comp_continuousOn
        ((hf.mdifferentiableOn_iterate_iterateDom j).continuousOn.comp
          ((Homeomorph.smul M⁻¹).continuous.comp OnePoint.continuous_coe).continuousOn hsub_dom)
    exact hfj_cont.isOpen_inter_preimage hpre_open OnePoint.isClosed_infty.isOpen_compl
  have h0_pre : (0 : ℂ) ∈ preDom := fun j _ ↦ by
    change f^[j] (M⁻¹ • ((0 : ℂ) : OnePoint ℂ)) ∈ Eᶜ
    rw [hMinv_0, Function.IsFixedPt.iterate hfz₀ j]
    exact hz₀_Ec
  have h0_V : (0 : ℂ) ∈ V := mem_biInter fun j _ ↦ ⟨h0_pre, by
    change M • f^[j] (M⁻¹ • ((0 : ℂ) : OnePoint ℂ)) ≠ (∞ : OnePoint ℂ)
    rw [hMinv_0, Function.IsFixedPt.iterate hfz₀ j, hMz₀]
    exact OnePoint.coe_ne_infty 0⟩
  have hV_pre : V ⊆ preDom := fun z hz ↦ by
    simp only [V, Set.mem_iInter] at hz
    exact (hz 0 (Finset.mem_range.mpr (Nat.zero_lt_succ q))).1
  have hV_agree : ∀ z ∈ V, ∀ j ≤ q,
      (F^[j] z : OnePoint ℂ) = M • f^[j] (M⁻¹ • (z : OnePoint ℂ)) := fun z hzV j hj ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj1 : j + 1 ∈ Finset.range (q + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
      simp only [V, Set.mem_iInter] at hzV
      have hne_inf := (hzV (j + 1) hj1).2
      have hstep_eq : F^[j + 1] z =
          OnePoint.affineChart (M • f^[j + 1] (M⁻¹ • (z : OnePoint ℂ))) := by
        rw [Function.iterate_succ_apply']
        dsimp only [F]
        rw [ih (Nat.le_of_succ_le hj), inv_smul_smul,
          ← Function.iterate_succ_apply' f j (M⁻¹ • (z : OnePoint ℂ))]
      obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.mp hne_inf
      rw [hstep_eq, ← hy, OnePoint.affineChart_coe]
  obtain ⟨r, M_err, hr, -, hgerm⟩ :=
    exists_petal_germs_zero hν hFq_an hg_cof_an rfl hFg' hu_pow (hV_open.mem_nhds h0_V)
  -- Choose `R₀ ≥ 1` so `wideSector R₀` stays in the `min r (1 / (4 * max M_err 1))` regime.
  let δ_sec : ℝ := min r (1 / (4 * max M_err 1))
  have hδ_sec : 0 < δ_sec := lt_min hr (by positivity)
  let R₀ : ℝ := max 1 ((2 / √3) * (δ_sec ^ ν)⁻¹ + 1)
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le hR₀_ge1
  have hR₀_big : (2 / √3) * (δ_sec ^ ν)⁻¹ < R₀ :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  let q_u : ℂ → ℂ := fun w ↦ 1 + u ^ ν * w ^ ν * g_cof (u * w)
  have hwFun_small : ∀ {W : ℂ}, W ∈ wideSector R₀ → ‖wFun W‖ < δ_sec := fun {W} hW ↦ by
    have hW_norm : (√3 / 2) * R₀ < ‖W‖ := norm_ge_of_mem_wideSector hR₀_pos hW
    have hpos3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
    have hinv_lt : (δ_sec ^ ν)⁻¹ < ‖W‖ := by
      calc (δ_sec ^ ν)⁻¹ = (√3 / 2) * ((2 / √3) * (δ_sec ^ ν)⁻¹) := by
            field_simp [hpos3.ne']
        _ < (√3 / 2) * R₀ := mul_lt_mul_of_pos_left hR₀_big (by positivity)
        _ < ‖W‖ := hW_norm
    have hW_pos : 0 < ‖W‖ := lt_trans (by positivity) hinv_lt
    have hpow_lt : ‖wFun W‖ ^ ν < δ_sec ^ ν := by
      have hνr : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnorm_w : ‖wFun W‖ = Real.exp (-((ν : ℝ)⁻¹) * Real.log ‖W‖) := by
        dsimp only [wFun]
        rw [Complex.norm_exp]
        simp only [Complex.mul_re, Complex.neg_re, Complex.inv_re, Complex.natCast_re,
          Complex.natCast_im, Complex.neg_im, Complex.inv_im, Complex.normSq_natCast, neg_zero,
          Complex.log_re]
        congr 1
        field_simp [hνr]
        ring
      rw [hnorm_w, ← Real.exp_natCast_mul]
      have hexp : (ν : ℝ) * (-((ν : ℝ)⁻¹) * Real.log ‖W‖) = -Real.log ‖W‖ := by
        field_simp [hνr]
      rw [hexp, Real.exp_neg, Real.exp_log hW_pos]
      exact inv_lt_of_inv_lt₀ (by positivity) hinv_lt
    by_contra hle
    push Not at hle
    have hge_pow : δ_sec ^ ν ≤ ‖wFun W‖ ^ ν := pow_le_pow_left₀ hδ_sec.le hle ν
    linarith
  have hwFun_pow : ∀ {W : ℂ}, W ∈ wideSector R₀ → wFun W ^ ν = W⁻¹ := fun {W} hW ↦ by
    have hW_slit : W ∈ slitPlane := wideSector_subset_slitPlane hR₀_pos hW
    have hW_ne : W ≠ 0 := slitPlane_ne_zero hW_slit
    dsimp only [wFun]
    rw [← exp_natCast_mul, ← mul_assoc, mul_neg, mul_inv_cancel₀ hν_ne, neg_one_mul,
      Complex.exp_neg, Complex.exp_log hW_ne]
  have hwFun_ne : ∀ W : ℂ, wFun W ≠ 0 := fun _ ↦ Complex.exp_ne_zero _
  let stepW : ℂ → ℂ := fun W ↦ (wFun W ^ ν * q_u (wFun W) ^ ν)⁻¹
  have hstepW_prop : ∀ {W : ℂ}, W ∈ wideSector R₀ →
      stepW W ∈ wideSector R₀ ∧
        W.re + |W.im| / √3 + 1 / 2 ≤ (stepW W).re + |(stepW W).im| / √3 ∧
        u * wFun W ∈ V ∧
        Fq (u * wFun W) = u * wFun (stepW W) := fun {W} hW ↦ by
    have hw_lt : ‖wFun W‖ < δ_sec := hwFun_small hW
    have hw_ball : wFun W ∈ Metric.ball (0 : ℂ) r :=
      mem_ball_zero_iff.mpr (hw_lt.trans_le (min_le_left _ _))
    obtain ⟨huV, -, hq_slit, hlog_q, hFq_eq, hbound⟩ := hgerm (wFun W) hw_ball
    have hbd := hbound (hwFun_ne W)
    have hW_eq : (wFun W ^ ν)⁻¹ = W := by rw [hwFun_pow hW, inv_inv]
    have hstep_close : ‖stepW W - (W + 1)‖ ≤ 1 / 4 := by
      rw [show stepW W - (W + 1) = (wFun W ^ ν * q_u (wFun W) ^ ν)⁻¹ - (wFun W ^ ν)⁻¹ - 1 by
        dsimp only [stepW]; rw [hW_eq]; ring]
      calc ‖(wFun W ^ ν * q_u (wFun W) ^ ν)⁻¹ - (wFun W ^ ν)⁻¹ - 1‖
          ≤ M_err * ‖wFun W‖ := hbd
        _ ≤ (max M_err 1) * δ_sec :=
            mul_le_mul (le_max_left _ _) hw_lt.le (norm_nonneg _) (by positivity)
        _ ≤ (max M_err 1) * (1 / (4 * max M_err 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = 1 / 4 := by
            have hm : (0 : ℝ) < max M_err 1 := by positivity
            field_simp [hm.ne']
    let d : ℂ := stepW W - (W + 1)
    have hd_re : |d.re| ≤ 1 / 4 := (Complex.abs_re_le_norm d).trans hstep_close
    have hd_im : |d.im| ≤ 1 / 4 := (Complex.abs_im_le_norm d).trans hstep_close
    have hre_ge : W.re + 3 / 4 ≤ (stepW W).re := by
      have : (stepW W).re = W.re + 1 + d.re := by simp [d]
      linarith [(abs_le.mp hd_re).1]
    have him_ge : |W.im| - 1 / 4 ≤ |(stepW W).im| := by
      have h1 : (stepW W).im - d.im = W.im := by simp [d]
      have h3 : |W.im| ≤ |(stepW W).im| + |d.im| := by
        rw [← h1, sub_eq_add_neg]
        simpa using abs_add_le (stepW W).im (-d.im)
      linarith [(abs_le.mp hd_im).2]
    have hsqrt3_gt1 : (1 : ℝ) < √3 := by
      have : (1 : ℝ) ^ 2 < (√3) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    have hpos3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
    have hstep_mono : W.re + |W.im| / √3 + 1 / 2 ≤ (stepW W).re + |(stepW W).im| / √3 := by
      have hdiv_le : 1 / 4 / √3 < 1 / 4 := div_lt_self (by norm_num) hsqrt3_gt1
      have him_div : (|W.im| - 1 / 4) / √3 ≤ |(stepW W).im| / √3 :=
        div_le_div_of_nonneg_right him_ge hpos3.le
      have : (|W.im| - 1 / 4) / √3 = |W.im| / √3 - 1 / 4 / √3 := by ring
      linarith
    have hstep_in : stepW W ∈ wideSector R₀ := by
      change R₀ < (stepW W).re + |(stepW W).im| / √3
      have hW' : R₀ < W.re + |W.im| / √3 := hW
      linarith
    have hwFun_step : wFun (stepW W) = wFun W * q_u (wFun W) := by
      have hW_slit : W ∈ slitPlane := wideSector_subset_slitPlane hR₀_pos hW
      have hW_ne : W ≠ 0 := slitPlane_ne_zero hW_slit
      have hq_ne : q_u (wFun W) ≠ 0 := slitPlane_ne_zero hq_slit
      have hexp_eq : Complex.exp (Complex.log W - (ν : ℂ) * Complex.log (q_u (wFun W))) =
          stepW W := by
        dsimp only [stepW]
        rw [hwFun_pow hW, Complex.exp_sub, exp_natCast_mul, Complex.exp_log hW_ne,
          Complex.exp_log hq_ne]
        field_simp [hW_ne, pow_ne_zero ν hq_ne]
      have him_arg : |W.arg| < 2 * π / 3 := abs_arg_lt_two_pi_div_three_of_mem_wideSector hR₀_pos hW
      have him_q : |((ν : ℂ) * Complex.log (q_u (wFun W))).im| < 1 / 2 := by
        have h1 : |((ν : ℂ) * Complex.log (q_u (wFun W))).im| ≤
            ‖(ν : ℂ) * Complex.log (q_u (wFun W))‖ := Complex.abs_im_le_norm _
        have h2 : ‖(ν : ℂ) * Complex.log (q_u (wFun W))‖ =
            (ν : ℝ) * ‖Complex.log (q_u (wFun W))‖ := by
          rw [norm_mul, Complex.norm_natCast]
        have hν_pos : (0 : ℝ) < ν := by exact_mod_cast hν
        have h3 : (ν : ℝ) * ‖Complex.log (q_u (wFun W))‖ < (ν : ℝ) * (1 / (2 * (ν : ℝ))) :=
          mul_lt_mul_of_pos_left hlog_q hν_pos
        have h4 : (ν : ℝ) * (1 / (2 * (ν : ℝ))) = 1 / 2 := by field_simp [hν_pos.ne']
        linarith
      have hpi3 : (2 : ℝ) * π / 3 + 1 / 2 < π := by linarith [Real.pi_gt_three]
      have him_bounds : -π < (Complex.log W - (ν : ℂ) * Complex.log (q_u (wFun W))).im ∧
          (Complex.log W - (ν : ℂ) * Complex.log (q_u (wFun W))).im ≤ π := by
        simp only [Complex.sub_im, Complex.log_im]
        constructor <;> linarith [(abs_lt.mp him_arg).1, (abs_lt.mp him_arg).2,
          (abs_lt.mp him_q).1, (abs_lt.mp him_q).2]
      have hlog_step : Complex.log (stepW W) =
          Complex.log W - (ν : ℂ) * Complex.log (q_u (wFun W)) := by
        rw [← hexp_eq, Complex.log_exp him_bounds.1 him_bounds.2]
      dsimp only [wFun]
      rw [hlog_step]
      have hexp_arg : -((ν : ℂ)⁻¹) * (Complex.log W - (ν : ℂ) * Complex.log (q_u (wFun W))) =
          -((ν : ℂ)⁻¹) * Complex.log W + Complex.log (q_u (wFun W)) := by
        field_simp [hν_ne]; ring
      rw [hexp_arg, Complex.exp_add, Complex.exp_log hq_ne]
    exact ⟨hstep_in, hstep_mono, huV, by rw [hFq_eq, hwFun_step]; dsimp only [q_u]; ring⟩
  -- Prove `P := (fun W ↦ u * wFun W) '' wideSector R₀` maps to `P_sphere ⊆ U` and `P ⊆ U'`.
  let P : Set ℂ := (fun W : ℂ ↦ u * wFun W) '' wideSector R₀
  have hP_sub_V : P ⊆ V := fun z hz ↦ by
    rcases hz with ⟨W, hW, rfl⟩
    exact (hstepW_prop hW).2.2.1
  have hP_open : IsOpen P := by
    let ψ : ℂ → ℂ := fun W ↦ u * wFun W
    have hψ_diff : DifferentiableOn ℂ ψ (wideSector R₀) := fun W hW ↦ by
      have hslit : W ∈ slitPlane := wideSector_subset_slitPlane hR₀_pos hW
      have hlog_at : DifferentiableAt ℂ Complex.log W := (analyticAt_clog hslit).differentiableAt
      have hexp_at : DifferentiableAt ℂ wFun W :=
        ((hlog_at.const_mul (-((ν : ℂ)⁻¹))).cexp)
      exact (hexp_at.const_mul u).differentiableWithinAt
    have hψ_an : AnalyticOnNhd ℂ ψ (wideSector R₀) :=
      hψ_diff.analyticOnNhd (isOpen_lt continuous_const
        (Complex.continuous_re.add (Complex.continuous_im.abs.div_const √3)))
    rcases hψ_an.is_constant_or_isOpen (isConnected_wideSector hR₀_pos).isPreconnected with
      ⟨c, hc⟩ | hopen
    · exfalso
      have h1 : ((R₀ + 1 : ℝ) : ℂ) ∈ wideSector R₀ := by
        change R₀ < ((R₀ + 1 : ℝ) : ℂ).re + |((R₀ + 1 : ℝ) : ℂ).im| / √3; simp
      have h2 : ((R₀ + 2 : ℝ) : ℂ) ∈ wideSector R₀ := by
        change R₀ < ((R₀ + 2 : ℝ) : ℂ).re + |((R₀ + 2 : ℝ) : ℂ).im| / √3; simp
      have hpow1 : (ψ ((R₀ + 1 : ℝ) : ℂ)) ^ ν = u ^ ν * ((R₀ + 1 : ℝ) : ℂ)⁻¹ := by
        dsimp only [ψ]; rw [mul_pow, hwFun_pow h1]
      have hpow2 : (ψ ((R₀ + 2 : ℝ) : ℂ)) ^ ν = u ^ ν * ((R₀ + 2 : ℝ) : ℂ)⁻¹ := by
        dsimp only [ψ]; rw [mul_pow, hwFun_pow h2]
      have heq_p : (ψ ((R₀ + 1 : ℝ) : ℂ)) ^ ν = (ψ ((R₀ + 2 : ℝ) : ℂ)) ^ ν := by
        rw [hc _ h1, hc _ h2]
      rw [hpow1, hpow2] at heq_p
      have hinv_eq : (((R₀ + 1 : ℝ) : ℂ))⁻¹ = (((R₀ + 2 : ℝ) : ℂ))⁻¹ :=
        mul_left_cancel₀ (pow_ne_zero ν hu_ne) heq_p
      have heq_c : ((R₀ + 1 : ℝ) : ℂ) = ((R₀ + 2 : ℝ) : ℂ) := inv_injective hinv_eq
      have heq_r : R₀ + 1 = R₀ + 2 := by exact_mod_cast heq_c
      linarith
    · exact hopen (wideSector R₀) Subset.rfl
        (isOpen_lt continuous_const
          (Complex.continuous_re.add (Complex.continuous_im.abs.div_const √3)))
  have hP_conn : IsConnected P :=
    (isConnected_wideSector hR₀_pos).image (fun W : ℂ ↦ u * wFun W) (fun W hW ↦ by
      have hslit : W ∈ slitPlane := wideSector_subset_slitPlane hR₀_pos hW
      exact ((((analyticAt_clog hslit).differentiableAt).const_mul
        (-((ν : ℂ)⁻¹))).cexp.const_mul u).continuousAt.continuousWithinAt)
  let P_sphere : Set (OnePoint ℂ) := (fun z : ℂ ↦ M⁻¹ • (z : OnePoint ℂ)) '' P
  have hPsph_open : IsOpen P_sphere := by
    rw [show P_sphere = (Homeomorph.smul M⁻¹) '' (OnePoint.some '' P) by
      ext x; simp [P_sphere, Set.mem_image]]
    exact (Homeomorph.smul M⁻¹).isOpenMap _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ hP_open)
  have hPsph_conn : IsConnected P_sphere :=
    hP_conn.image _ ((Homeomorph.smul M⁻¹).continuous.comp OnePoint.continuous_coe).continuousOn
  have hstep_orb : ∀ (k : ℕ) {W : ℂ}, W ∈ wideSector R₀ →
      stepW^[k] W ∈ wideSector R₀ ∧
        W.re + |W.im| / √3 + (k : ℝ) / 2 ≤
          (stepW^[k] W).re + |(stepW^[k] W).im| / √3 ∧
        Fq^[k] (u * wFun W) = u * wFun (stepW^[k] W) := fun k W hW ↦ by
    induction k with
    | zero => simp [hW]
    | succ k ih =>
      obtain ⟨hk_in, hk_le, hk_eq⟩ := ih
      obtain ⟨hk1_in, hk1_le, _, hstep_Fq⟩ := hstepW_prop hk_in
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hk_eq, hstep_Fq]
      refine ⟨hk1_in, ?_, rfl⟩
      push_cast; linarith
  have hP_inv_V : ∀ k : ℕ, ∀ z ∈ P, Fq^[k] z ∈ V := fun k z hz ↦ by
    rcases hz with ⟨W, hW, rfl⟩
    rw [(hstep_orb k hW).2.2]
    exact hP_sub_V ⟨stepW^[k] W, (hstep_orb k hW).1, rfl⟩
  have hP_sphere_iter : ∀ (k : ℕ) {z : ℂ}, z ∈ P →
      f^[q * k] (M⁻¹ • (z : OnePoint ℂ)) = M⁻¹ • (Fq^[k] z : OnePoint ℂ) := fun k z hz ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_V : Fq^[k] z ∈ V := hP_inv_V k z hz
      have hagree := hV_agree _ hk_V q le_rfl
      have hM_eq : f^[q] (M⁻¹ • (Fq^[k] z : OnePoint ℂ)) = M⁻¹ • (Fq (Fq^[k] z) : OnePoint ℂ) := by
        apply (MulAction.toPerm M).injective
        change M • f^[q] (M⁻¹ • (Fq^[k] z : OnePoint ℂ)) =
          M • (M⁻¹ • (Fq (Fq^[k] z) : OnePoint ℂ))
        rw [smul_inv_smul]
        exact hagree.symm
      rw [mul_add, mul_one, add_comm (q * k) q, Function.iterate_add_apply, ih, hM_eq,
        ← Function.iterate_succ_apply' Fq k z]
  have hPsph_normal : IsNormalIterateOn E f P_sphere := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases hx with ⟨z, hzP, rfl⟩
      exact hV_pre (hP_sub_V hzP) 0 hq_pos
    · intro n x hx
      rcases hx with ⟨z, hzP, rfl⟩
      have hdiv : q * (n / q) + n % q = n := Nat.div_add_mod n q
      rw [← hdiv, add_comm (q * (n / q)) (n % q), Function.iterate_add_apply, hP_sphere_iter _ hzP]
      exact hV_pre (hP_inv_V (n / q) z hzP) (n % q) (Nat.mod_lt n hq_pos)
    · intro x₀ hx₀ W hW
      obtain ⟨ε, hε, hεW⟩ := Metric.mem_uniformity_dist.mp hW
      have hcont_r : ∀ r_idx < q, ∃ ρ > 0, ∀ w ∈ Metric.ball (0 : ℂ) ρ,
          dist (riemannSphereEquiv (f^[r_idx] (M⁻¹ • (w : OnePoint ℂ))))
            (riemannSphereEquiv z₀) < ε / 2 := fun r_idx hr_idx ↦ by
        have hr_tend : Tendsto (fun w : ℂ ↦
            riemannSphereEquiv (f^[r_idx] (M⁻¹ • (w : OnePoint ℂ)))) (𝓝 0)
            (𝓝 (riemannSphereEquiv z₀)) := by
          have hz₀_dom : z₀ ∈ iterateDom E f r_idx := fun j _ ↦ by
            rw [Function.IsFixedPt.iterate hfz₀ j]; exact hz₀_Ec
          have hf_cont : ContinuousAt (f^[r_idx]) z₀ :=
            ((hf.mdifferentiableOn_iterate_iterateDom r_idx z₀ hz₀_dom).mdifferentiableAt
              ((hf.isOpen_iterateDom r_idx).mem_nhds hz₀_dom)).continuousAt
          have hm_cont : ContinuousAt (fun w : ℂ ↦ M⁻¹ • (w : OnePoint ℂ)) 0 :=
            (Homeomorph.smul M⁻¹).continuous.continuousAt.comp OnePoint.continuous_coe.continuousAt
          have hm_tend : Tendsto (fun w : ℂ ↦ M⁻¹ • (w : OnePoint ℂ)) (𝓝 0) (𝓝 z₀) := by
            simpa only [hMinv_0] using hm_cont.tendsto
          have hf_tend : Tendsto (fun w : ℂ ↦ f^[r_idx] (M⁻¹ • (w : OnePoint ℂ))) (𝓝 0)
              (𝓝 z₀) := by
            have hf_eq : f^[r_idx] z₀ = z₀ := Function.IsFixedPt.iterate hfz₀ r_idx
            exact hf_eq ▸ hf_cont.tendsto.comp hm_tend
          exact riemannSphereEquiv.continuous.continuousAt.tendsto.comp hf_tend
        exact Metric.eventually_nhds_iff_ball.mp
          (Metric.tendsto_nhds.mp hr_tend (ε / 2) (half_pos hε))
      choose ρ_fn hρ_pos hρ_ball using hcont_r
      have hex_ρ : ∃ ρ₀ > 0, ∀ r_idx (hr_idx : r_idx < q), ρ₀ ≤ ρ_fn r_idx hr_idx := by
        let S : Finset ℕ := Finset.range q
        have hSne : S.Nonempty := ⟨0, Finset.mem_range.mpr hq_pos⟩
        let ρ₀ : ℝ := S.inf' hSne fun i ↦ if hi : i < q then ρ_fn i hi else 1
        refine ⟨ρ₀, ?_, fun r_idx hr_idx ↦ ?_⟩
        · dsimp only [ρ₀]
          change (0 : ℝ) < S.inf' hSne _
          rw [Finset.lt_inf'_iff]
          intro i hi
          split_ifs with hiq
          · exact hρ_pos i hiq
          · exact one_pos
        · have hmem : r_idx ∈ S := Finset.mem_range.mpr hr_idx
          have hle := Finset.inf'_le (fun i ↦ if hi : i < q then ρ_fn i hi else 1) hmem
          dsimp only [ρ₀] at hle ⊢
          split_ifs at hle
          exact hle
      obtain ⟨ρ₀, hρ₀, hρ₀_le⟩ := hex_ρ
      have hsqrt3_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
      have hunif_P : ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ z ∈ P, ‖Fq^[k] z‖ < ρ₀ := by
        let bound : ℝ := (‖u‖ / ρ₀) ^ ν + 1
        obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * ((2 / √3) * bound))
        refine ⟨K₀, fun k hk z hz ↦ ?_⟩
        rcases hz with ⟨W, hW, rfl⟩
        obtain ⟨hk_in, hk_le, hk_eq⟩ := hstep_orb k hW
        rw [hk_eq, norm_mul]
        have hW_norm : (√3 / 2) * (R₀ + (k : ℝ) / 2) < ‖stepW^[k] W‖ := by
          have h1 : R₀ + (k : ℝ) / 2 < (stepW^[k] W).re + |(stepW^[k] W).im| / √3 := by
            have hW0 : R₀ < W.re + |W.im| / √3 := hW
            linarith
          exact norm_ge_of_mem_wideSector (by positivity : 0 < R₀ + (k : ℝ) / 2) h1
        have hk_gt : (2 / √3) * bound < (k : ℝ) / 2 := by
          have : (K₀ : ℝ) ≤ k := by exact_mod_cast hk
          linarith
        have hbig : bound < (√3 / 2) * (R₀ + (k : ℝ) / 2) := by
          calc bound = (√3 / 2) * ((2 / √3) * bound) := by field_simp [hsqrt3_pos.ne']
            _ < (√3 / 2) * ((k : ℝ) / 2) := mul_lt_mul_of_pos_left hk_gt (by positivity)
            _ < (√3 / 2) * (R₀ + (k : ℝ) / 2) := by
                apply mul_lt_mul_of_pos_left _ (by positivity)
                linarith
        have hWk_big : bound < ‖stepW^[k] W‖ := hbig.trans hW_norm
        have hWk_pos : 0 < ‖stepW^[k] W‖ := lt_trans (by positivity : 0 < bound) hWk_big
        have hpow_w : ‖wFun (stepW^[k] W)‖ ^ ν = (‖stepW^[k] W‖)⁻¹ := by
          have h1 := congrArg norm (hwFun_pow hk_in)
          simpa [norm_pow, norm_inv] using h1
        have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
        have hpow_lt : (‖u‖ * ‖wFun (stepW^[k] W)‖) ^ ν < ρ₀ ^ ν := by
          rw [mul_pow, hpow_w]
          have hinv_lt : (‖stepW^[k] W‖)⁻¹ < (ρ₀ / ‖u‖) ^ ν := by
            have hinv_eq : ((‖u‖ / ρ₀) ^ ν)⁻¹ = (ρ₀ / ‖u‖) ^ ν := by
              rw [← inv_pow, inv_div]
            rw [← hinv_eq]
            apply inv_strictAnti₀ (by positivity)
            calc (‖u‖ / ρ₀) ^ ν < bound := lt_add_one _
              _ < ‖stepW^[k] W‖ := hWk_big
          calc ‖u‖ ^ ν * (‖stepW^[k] W‖)⁻¹ < ‖u‖ ^ ν * (ρ₀ / ‖u‖) ^ ν :=
                mul_lt_mul_of_pos_left hinv_lt (pow_pos hu_pos ν)
            _ = ρ₀ ^ ν := by rw [← mul_pow, mul_div_cancel₀ _ hu_pos.ne']
        by_contra hle
        push Not at hle
        exact (pow_le_pow_left₀ hρ₀.le hle ν).not_gt hpow_lt
      obtain ⟨K₀, hK₀⟩ := hunif_P
      have hsmall_tail : ∀ n : ℕ, q * K₀ ≤ n → ∀ x ∈ P_sphere,
          dist (riemannSphereEquiv (f^[n] x)) (riemannSphereEquiv z₀) < ε / 2 := by
        intro n hn x hx
        rcases hx with ⟨z, hzP, rfl⟩
        have hdiv : q * (n / q) + n % q = n := Nat.div_add_mod n q
        have hkq : K₀ ≤ n / q := (Nat.le_div_iff_mul_le hq_pos).mpr (by linarith)
        rw [← hdiv, add_comm (q * (n / q)) (n % q), Function.iterate_add_apply,
          hP_sphere_iter (n / q) hzP]
        have hr_lt : n % q < q := Nat.mod_lt n hq_pos
        have hw_ball : Fq^[n / q] z ∈ Metric.ball (0 : ℂ) (ρ_fn (n % q) hr_lt) :=
          mem_ball_zero_iff.mpr ((hK₀ (n / q) hkq z hzP).trans_le (hρ₀_le (n % q) hr_lt))
        exact hρ_ball (n % q) hr_lt _ hw_ball
      have hhead : ∀ n < q * K₀, ∀ᶠ x in 𝓝[P_sphere] x₀,
          dist (riemannSphereEquiv (f^[n] x₀)) (riemannSphereEquiv (f^[n] x)) < ε := by
        intro n _
        obtain ⟨z₀_P, hz₀_P, rfl⟩ := hx₀
        have hx₀_dom : M⁻¹ • (z₀_P : OnePoint ℂ) ∈ iterateDom E f n := fun j _ ↦ by
          have hdiv : q * (j / q) + j % q = j := Nat.div_add_mod j q
          rw [← hdiv, add_comm (q * (j / q)) (j % q), Function.iterate_add_apply,
            hP_sphere_iter (j / q) hz₀_P]
          exact hV_pre (hP_inv_V (j / q) z₀_P hz₀_P) (j % q) (Nat.mod_lt j hq_pos)
        have hfn_cont : ContinuousAt (f^[n]) (M⁻¹ • (z₀_P : OnePoint ℂ)) :=
          ((hf.mdifferentiableOn_iterate_iterateDom n _ hx₀_dom).mdifferentiableAt
            ((hf.isOpen_iterateDom n).mem_nhds hx₀_dom)).continuousAt
        have hcomp_cont : ContinuousAt (fun x ↦ riemannSphereEquiv (f^[n] x))
            (M⁻¹ • (z₀_P : OnePoint ℂ)) :=
          riemannSphereEquiv.continuous.continuousAt.comp hfn_cont
        have hdist := Metric.tendsto_nhds.mp hcomp_cont.tendsto ε hε
        refine mem_nhdsWithin_of_mem_nhds (hdist.mono fun x hx ↦ ?_)
        rwa [dist_comm]
      have hfin : ∀ᶠ x in 𝓝[P_sphere] x₀, ∀ n ∈ Finset.range (q * K₀),
          dist (riemannSphereEquiv (f^[n] x₀)) (riemannSphereEquiv (f^[n] x)) < ε :=
        (Filter.eventually_all_finset (Finset.range (q * K₀))).mpr fun n hn ↦
          hhead n (Finset.mem_range.mp hn)
      filter_upwards [hfin, self_mem_nhdsWithin] with x hx_head hx_Psph n
      apply hεW
      by_cases hnK : n < q * K₀
      · exact hx_head n (Finset.mem_range.mpr hnK)
      · have hge : q * K₀ ≤ n := not_lt.mp hnK
        calc dist (riemannSphereEquiv (f^[n] x₀)) (riemannSphereEquiv (f^[n] x))
            ≤ dist (riemannSphereEquiv (f^[n] x₀)) (riemannSphereEquiv z₀) +
              dist (riemannSphereEquiv z₀) (riemannSphereEquiv (f^[n] x)) :=
                dist_triangle _ _ _
          _ < ε / 2 + ε / 2 := by
              rw [dist_comm (riemannSphereEquiv z₀)]
              exact add_lt_add (hsmall_tail n hge x₀ hx₀) (hsmall_tail n hge x hx_Psph)
          _ = ε := by ring
  have hPsph_fatou : P_sphere ⊆ sphereFatouSet E f :=
    subset_sphereFatouSet_of_isNormalIterateOn hPsph_open hPsph_normal
  -- Pick `N₂ ≥ N₁` so `W_n ∈ wideSector R₀` for `n ≥ N₂`, showing `P_sphere` meets `U`.
  have hW_sec_ev : ∀ᶠ n : ℕ in atTop, W_n n ∈ wideSector R₀ := by
    have hW_re_top : ∀ᶠ n : ℕ in atTop, R₀ < (W_n n).re := by
      filter_upwards [eventually_ge_atTop 1,
        hW_re_div.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        eventually_gt_atTop (Nat.floor (2 * R₀) + 1)] with n hn hgt hbig
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h1 : (n : ℝ) / 2 < (W_n n).re := by have := (lt_div_iff₀ hn_pos).mp hgt; linarith
      have h2 : 2 * R₀ < (n : ℝ) := by
        have hfl : 2 * R₀ < ((Nat.floor (2 * R₀) + 1 : ℕ) : ℝ) := by
          push_cast; exact Nat.lt_floor_add_one (2 * R₀)
        exact hfl.trans (Nat.cast_lt.mpr hbig)
      linarith
    filter_upwards [hW_re_top] with n hre
    change R₀ < (W_n n).re + |(W_n n).im| / √3
    have hnn : 0 ≤ |(W_n n).im| / √3 := by positivity
    linarith
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hW_sec_ev.and (eventually_ge_atTop N₁))
  have hW_N₂_sec : W_n N₂ ∈ wideSector R₀ := (hN₂ N₂ le_rfl).1
  have hN₁_N₂ : N₁ ≤ N₂ := (hN₂ N₂ le_rfl).2
  have hz_N₂_P : z_n N₂ ∈ P := by
    rw [hz_eq_wFun N₂ hN₁_N₂]
    exact ⟨W_n N₂, hW_N₂_sec, rfl⟩
  have hz_N₂_U : M⁻¹ • (z_n N₂ : OnePoint ℂ) ∈ U := by
    have hmemB : gq^[N₂] 0 ∈ Metric.ball (0 : ℂ) 1 :=
      hgq_inner.mapsTo.iterate N₂ (Metric.mem_ball_self one_pos)
    have hcoe : (z_n N₂ : OnePoint ℂ) = M • φ (gq^[N₂] 0) := hcoe_φ' _ hmemB
    rw [hcoe, inv_smul_smul]
    exact hφ_bij.mapsTo hmemB
  have hPsph_sub_U : P_sphere ⊆ U := by
    obtain ⟨u_comp, -, hu_comp⟩ := hU.1.1
    have hPsph_sub_comp : P_sphere ⊆ connectedComponentIn (sphereFatouSet E f) u_comp := by
      have h1 : P_sphere ⊆
          connectedComponentIn (sphereFatouSet E f) (M⁻¹ • (z_n N₂ : OnePoint ℂ)) :=
        hPsph_conn.isPreconnected.subset_connectedComponentIn
          ⟨z_n N₂, hz_N₂_P, rfl⟩ hPsph_fatou
      have h2 : connectedComponentIn (sphereFatouSet E f) (M⁻¹ • (z_n N₂ : OnePoint ℂ)) =
          connectedComponentIn (sphereFatouSet E f) u_comp :=
        (connectedComponentIn_eq (hu_comp.symm ▸ hz_N₂_U)).symm
      rwa [h2] at h1
    rwa [← hu_comp] at hPsph_sub_comp
  have hP_sub_U' : P ⊆ U' := fun z hz ↦ by
    have h1 := hPsph_sub_U ⟨z, hz, rfl⟩
    refine ⟨M⁻¹ • (z : OnePoint ℂ), h1, ?_⟩
    dsimp only
    rw [smul_inv_smul]
  -- Pull back the right half-plane `Z ↦ R₀ + exp ((4/3) * log Z)` into `ball 0 1`!
  let invφ' : ℂ → ℂ := Function.invFunOn φ' (Metric.ball 0 1)
  have hinvφ'_diff : DifferentiableOn ℂ invφ' U' := by
    have h := DifferentiableOn.invFunOn hφ'_diff Metric.isOpen_ball hφ'_bij.injOn
    rwa [hφ'_bij.image_eq] at h
  let h_pull : ℂ → ℂ := fun Z ↦
    invφ' (u * wFun (R₀ + Complex.exp (((4 / 3 : ℝ) : ℂ) * Complex.log Z)))
  have h_maps : MapsTo h_pull {Z : ℂ | 0 < Z.re} (Metric.ball (0 : ℂ) 1) := fun Z hZ ↦ by
    have hsec : R₀ + Complex.exp (((4 / 3 : ℝ) : ℂ) * Complex.log Z) ∈ wideSector R₀ :=
      sectorParam_mem_wideSector hZ
    have hmemU' : u * wFun (R₀ + Complex.exp (((4 / 3 : ℝ) : ℂ) * Complex.log Z)) ∈ U' :=
      hP_sub_U' ⟨_, hsec, rfl⟩
    exact hφ'_bij.surjOn.mapsTo_invFunOn hmemU'
  have h_diff : DifferentiableOn ℂ h_pull {Z : ℂ | 0 < Z.re} := fun Z hZ ↦ by
    have hZ_slit : Z ∈ slitPlane := Or.inl hZ
    have hτ_diff : DifferentiableAt ℂ
        (fun ζ : ℂ ↦ R₀ + Complex.exp (((4 / 3 : ℝ) : ℂ) * Complex.log ζ)) Z :=
      ((((analyticAt_clog hZ_slit).differentiableAt).const_mul
        ((4 / 3 : ℝ) : ℂ)).cexp).const_add (R₀ : ℂ)
    have hτ_sec : R₀ + Complex.exp (((4 / 3 : ℝ) : ℂ) * Complex.log Z) ∈ wideSector R₀ :=
      sectorParam_mem_wideSector hZ
    have hτ_slit : R₀ + Complex.exp (((4 / 3 : ℝ) : ℂ) * Complex.log Z) ∈ slitPlane :=
      wideSector_subset_slitPlane hR₀_pos hτ_sec
    have hw_diff : DifferentiableAt ℂ (fun W ↦ u * wFun W)
        (R₀ + Complex.exp (((4 / 3 : ℝ) : ℂ) * Complex.log Z)) :=
      ((((analyticAt_clog hτ_slit).differentiableAt).const_mul (-((ν : ℂ)⁻¹))).cexp).const_mul u
    have hmemU' : u * wFun (R₀ + Complex.exp (((4 / 3 : ℝ) : ℂ) * Complex.log Z)) ∈ U' :=
      hP_sub_U' ⟨_, hτ_sec, rfl⟩
    have hinv_at : DifferentiableAt ℂ invφ'
        (u * wFun (R₀ + Complex.exp (((4 / 3 : ℝ) : ℂ) * Complex.log Z))) :=
      hinvφ'_diff.differentiableAt (hU'_open.mem_nhds hmemU')
    exact (hinv_at.comp Z (hw_diff.comp Z hτ_diff)).differentiableWithinAt
  have hW_all_sec : ∀ n : ℕ, N₂ ≤ n → W_n n ∈ wideSector R₀ := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => exact hW_N₂_sec
    | succ m hm ih =>
      have hm1 : N₁ ≤ m := hN₁_N₂.trans hm
      have hmz : z_n m = u * wFun (W_n m) := hz_eq_wFun m hm1
      have hzm_ball : wFun (W_n m) ∈ Metric.ball (0 : ℂ) r :=
        mem_ball_zero_iff.mpr ((hwFun_small ih).trans_le (min_le_left _ _))
      obtain ⟨-, -, -, -, hFq_eq, -⟩ := hgerm (wFun (W_n m)) hzm_ball
      have hzn1 : z_n (m + 1) = u * wFun (W_n m) * q_u (wFun (W_n m)) := by
        rw [hz_step m, hmz, hFq_eq]
      have hW_eq_step : W_n (m + 1) = stepW (W_n m) := by
        have hu_rel : w₀_n (m + 1) = ζ * (wFun (W_n m) * q_u (wFun (W_n m))) := by
          dsimp only [w₀_n]
          rw [hzn1]
          have : u = u₀ * ζ := rfl
          rw [this]
          calc u₀⁻¹ * (u₀ * ζ * wFun (W_n m) * q_u (wFun (W_n m)))
              = (u₀⁻¹ * u₀) * (ζ * (wFun (W_n m) * q_u (wFun (W_n m)))) := by ring
            _ = ζ * (wFun (W_n m) * q_u (wFun (W_n m))) := by rw [inv_mul_cancel₀ hu₀_ne, one_mul]
        change (w₀_n (m + 1) ^ ν)⁻¹ = (wFun (W_n m) ^ ν * q_u (wFun (W_n m)) ^ ν)⁻¹
        rw [hu_rel, mul_pow, hζ_pow, one_mul, mul_pow]
      rw [hW_eq_step]
      exact (hstepW_prop ih).1
  -- Apply BFJK step-bound criterion on the shifted orbit `W'_n m := W_n (N₂ + m)`.
  let W'_n : ℕ → ℂ := fun m ↦ W_n (N₂ + m)
  have hW'_orbit : ∀ m : ℕ, W'_n m ∈ wideSector R₀ := fun m ↦
    hW_all_sec (N₂ + m) (Nat.le_add_right N₂ m)
  have hW'_step : Tendsto (fun m : ℕ ↦ W'_n (m + 1) - W'_n m) atTop (𝓝 (1 : ℂ)) :=
    (hW_step.comp (tendsto_add_atTop_nat N₂)).congr fun m ↦ by
      dsimp only [Function.comp_apply, W'_n]
      rw [show m + N₂ + 1 = N₂ + (m + 1) by omega, add_comm m N₂]
  have hW'_ces : Tendsto (fun m : ℕ ↦ W'_n m / (m : ℂ)) atTop (𝓝 (1 : ℂ)) :=
    tendsto_div_natCast_of_diff_tendsto hW'_step
  obtain ⟨hev_Z, hev_step⟩ := eventually_rhp_step_le_one_div_of_wideSector_orbit hR₀_pos
    hW'_orbit hW'_step hW'_ces
  let Z'_n : ℕ → ℂ := fun m ↦ Complex.exp (((3 / 4 : ℝ) : ℂ) * Complex.log (W'_n m - R₀))
  let w_start : ℂ := gq^[N₂] 0
  have hw_start_B : w_start ∈ Metric.ball (0 : ℂ) 1 :=
    hgq_inner.mapsTo.iterate N₂ (Metric.mem_ball_self one_pos)
  have hstep_bd : ∀ᶠ m : ℕ in atTop,
      2 * TauCeti.hyperbolicDist (gq^[m + 1] w_start) (gq^[m] w_start) ≤
        1 / (m : ℝ) + (0 : ℝ) / (m : ℝ) ^ (2 : ℝ) := by
    have hev_Z1 := (tendsto_add_atTop_nat 1).eventually hev_Z
    filter_upwards [hev_Z, hev_Z1, hev_step] with m ⟨hZ_re, hZ_inv⟩ ⟨hZ1_re, hZ1_inv⟩ hnorm_le
    have hm1 : N₁ ≤ N₂ + m := hN₁_N₂.trans (Nat.le_add_right N₂ m)
    have hm1' : N₁ ≤ N₂ + (m + 1) := hm1.trans (Nat.le_succ _)
    have hgq_m : gq^[m] w_start = gq^[N₂ + m] 0 := by
      dsimp only [w_start]; rw [← Function.iterate_add_apply, add_comm m N₂]
    have hgq_m1 : gq^[m + 1] w_start = gq^[N₂ + (m + 1)] 0 := by
      dsimp only [w_start]; rw [← Function.iterate_add_apply, add_comm (m + 1) N₂]
    have hhZ : h_pull (Z'_n m) = gq^[m] w_start := by
      rw [hgq_m]
      dsimp only [h_pull, Z'_n]
      rw [hZ_inv]
      change invφ' (u * wFun (W_n (N₂ + m))) = gq^[N₂ + m] 0
      rw [← hz_eq_wFun (N₂ + m) hm1]
      dsimp only [z_n, invφ']
      exact hφ'_bij.injOn.leftInvOn_invFunOn
        (hgq_inner.mapsTo.iterate (N₂ + m) (Metric.mem_ball_self one_pos))
    have hhZ1 : h_pull (Z'_n (m + 1)) = gq^[m + 1] w_start := by
      rw [hgq_m1]
      dsimp only [h_pull, Z'_n]
      rw [hZ1_inv]
      change invφ' (u * wFun (W_n (N₂ + (m + 1)))) = gq^[N₂ + (m + 1)] 0
      rw [← hz_eq_wFun (N₂ + (m + 1)) hm1']
      dsimp only [z_n, invφ']
      exact hφ'_bij.injOn.leftInvOn_invFunOn
        (hgq_inner.mapsTo.iterate (N₂ + (m + 1)) (Metric.mem_ball_self one_pos))
    have hsp := domainHyperbolicDist_map_le (isHyperbolicDomain_rightHalfPlane 0).isHyperbolicOpen
      isHyperbolicDomain_ball_zero_one.isHyperbolicOpen h_diff h_maps hZ1_re (Z'_n m)
    rw [hhZ1, hhZ, domainHyperbolicDist_ball_zero_one
      (hgq_inner.mapsTo.iterate (m + 1) hw_start_B)
      (hgq_inner.mapsTo.iterate m hw_start_B)] at hsp
    have hrhp := domainHyperbolicDist_rhp_zero_le hZ1_re hZ_re
    have hle_enn : ENNReal.ofReal
        (2 * TauCeti.hyperbolicDist (gq^[m + 1] w_start) (gq^[m] w_start)) ≤
        ENNReal.ofReal (‖Z'_n (m + 1) - Z'_n m‖ / √((Z'_n (m + 1)).re * (Z'_n m).re)) :=
      hsp.trans hrhp
    have hdiv_nn : 0 ≤ ‖Z'_n (m + 1) - Z'_n m‖ / √((Z'_n (m + 1)).re * (Z'_n m).re) := by
      positivity
    have hdist_le : 2 * TauCeti.hyperbolicDist (gq^[m + 1] w_start) (gq^[m] w_start) ≤
        ‖Z'_n (m + 1) - Z'_n m‖ / √((Z'_n (m + 1)).re * (Z'_n m).re) :=
      (ENNReal.ofReal_le_ofReal_iff hdiv_nn).mp hle_enn
    simpa only [zero_div, add_zero] using hdist_le.trans hnorm_le
  have hgq_cons : Conservative (Complex.innerRadialMap gq) Complex.unitCircleMeasure :=
    hgq_inner.conservative_innerRadialMap_of_step_bound hw_start_B
      (by norm_num : (1 : ℝ) < 2) hstep_bd
  exact (hg.conservative_innerRadialMap_iterate_iff hq_pos).mp hgq_cons

end MainTheorem

end Dynamics
