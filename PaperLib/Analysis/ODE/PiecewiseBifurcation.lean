/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.PiecewiseMelnikov
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.Calculus.ParametricImplicit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Piecewise Melnikov Simple-Zero Bifurcation and Limit-Cycle Persistence

Simple-zero implicit-function persistence theorems for `C^2` and `C^3` two-zone Poincaré return
maps via Hadamard integral remainders and the parametric implicit function theorem, yielding
isolated two-zone periodic limit cycles (`ODE.IsPiecewiseIsolatedLimitCycle`) from simple zeros of
first- and second-order Melnikov integrals (`ODE.piecewiseMelnikovM1`, `ODE.piecewiseMelnikovM2`),
together with non-vacuity and sharpness witnesses under standard Lean axioms.

## Main declarations

* `ODE.exists_isolated_zeros_of_simple_melnikov_zeros`: simple-zero persistence for `C^2`
  families `P(ρ, ε)` satisfying `P(ρ, 0) = ρ` and `∂_ε P(ρ, 0) = M₁(ρ)`.
* `ODE.exists_isolated_zeros_of_simple_secondDeriv_zeros`: simple-zero persistence for `C^3`
  families `P(ρ, ε)` satisfying `P(ρ, 0) = ρ`, `∂_ε P(ρ, 0) = 0`, and `∂_ε² P(ρ, 0) = 2 M₂(ρ)`.
* `ODE.exists_piecewise_limit_cycles_of_simple_melnikov_zeros`: bifurcation of `k` pairwise
  distinct isolated two-zone limit cycles from `k` simple zeros of `ODE.piecewiseMelnikovM1`.
* `ODE.exists_piecewise_limit_cycles_of_simple_M2_zeros`: bifurcation of `k` pairwise distinct
  isolated two-zone limit cycles from `k` simple zeros of `ODE.piecewiseMelnikovM2` when
  `ODE.piecewiseMelnikovM1` vanishes on neighborhoods of those zeros.
* `ODE.exists_forced_twoZone_limit_cycle_witness` and
  `ODE.not_exists_closedOrbit_constDrift_witness`: constructive non-vacuity and non-existence
  witnesses.

## References

* Haihua Liang, Jianfeng Huang, *Bifurcation of limit cycles in a class of piecewise smooth
  generalized Abel equations with two asymmetric zones*, arXiv:2603.25149 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff unitInterval

namespace ODE

/-! ### 1. Hadamard Integral Factorizations and Implicit-Function Persistence -/

section ImplicitPersistence

private lemma deriv_snd_eq_fderiv {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (1 : ℕ) g) (r u : ℝ) :
    deriv (fun e ↦ g (r, e)) u = fderiv ℝ g (r, u) (0, 1) := by
  have hd : DifferentiableAt ℝ g (r, u) := (hg.differentiable one_ne_zero) (r, u)
  have h := (hd.hasFDerivAt.comp u ((hasDerivAt_const u r).hasFDerivAt.prodMk
    (hasDerivAt_id u).hasFDerivAt)).hasDerivAt
  rw [show (fun e ↦ g (r, e)) = g ∘ fun e ↦ (r, e) from rfl, h.deriv]
  simp

private lemma deriv_fst_eq_fderiv {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (1 : ℕ) g) (r u : ℝ) :
    deriv (fun z ↦ g (z, u)) r = fderiv ℝ g (r, u) (1, 0) := by
  have hd : DifferentiableAt ℝ g (r, u) := (hg.differentiable one_ne_zero) (r, u)
  have h : HasDerivAt (fun z ↦ g (z, u)) (fderiv ℝ g (r, u) (1, 0)) r :=
    ((hd.hasFDerivAt.comp r ((hasDerivAt_id r).hasFDerivAt.prodMk
      (hasDerivAt_const r u).hasFDerivAt)).hasDerivAt).congr_deriv (by simp)
  exact h.deriv

private lemma fderiv_partial_snd_contDiff {m : ℕ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ ((m + 1 : ℕ)) g) :
    ContDiff ℝ (m : ℕ) (fun p : ℝ × ℝ ↦ fderiv ℝ g p (0, 1)) := by
  have hm : (m : WithTop ℕ∞) + 1 ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by norm_cast
  exact (hg.fderiv_right hm).clm_apply contDiff_const

private lemma hasDerivAt_comp_mul_snd {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (1 : ℕ) g)
    (r ε s : ℝ) :
    HasDerivAt (fun t ↦ g (r, t * ε)) (ε * fderiv ℝ g (r, s * ε) (0, 1)) s := by
  have hd : DifferentiableAt ℝ g (r, s * ε) := (hg.differentiable one_ne_zero) (r, s * ε)
  refine ((hd.hasFDerivAt.comp s ((hasDerivAt_const s r).hasFDerivAt.prodMk
    ((hasDerivAt_id s).mul_const ε).hasFDerivAt)).hasDerivAt).congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul, mul_zero]
  rw [show ((0 : ℝ), ε) = ε • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_smul, smul_eq_mul]

private lemma contDiff_unitInterval_weighted_integral (K : ℝ → ℝ × ℝ → ℝ)
    (hK : ContDiff ℝ (1 : ℕ) (fun q : (ℝ × ℝ) × ℝ ↦ K q.2 q.1))
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) :
    ContDiff ℝ (1 : ℕ) (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..1, w s * K s p) := by
  have hwt : Integrable (fun s : I ↦ w (s : ℝ)) volume :=
    (hw.comp_continuous continuous_subtypeVal fun s ↦ s.property).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsm := TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := (volume : Measure I))
    (n := (1 : ℕ∞)) hwt continuous_subtypeVal isOpen_univ
    (by exact_mod_cast hK.contDiffOn : ContDiffOn ℝ (1 : ℕ∞) _ univ)
    (U := univ) (fun _ _ _ ↦ mem_univ _)
  rw [← contDiffOn_univ]
  refine hsm.congr fun p _ ↦ ?_
  rw [TauCeti.intervalIntegral_eq_integral_unitInterval]
  rfl

private lemma hadamard_order1_eq {P : ℝ → ℝ → ℝ}
    (hP : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ P p.1 p.2)) (r ε : ℝ) :
    let P_u : ℝ × ℝ → ℝ := fun p ↦ P p.1 p.2
    let D₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ P_u p (0, 1)
    P r ε - P r 0 = ε * ∫ s in (0 : ℝ)..1, D₁ (r, s * ε) := by
  intro P_u D₁
  have hP1 : ContDiff ℝ (1 : ℕ) P_u := hP.of_le (by norm_num)
  have hφ : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t ↦ P r (t * ε)) (ε * D₁ (r, s * ε)) s :=
    fun s _ ↦ hasDerivAt_comp_mul_snd hP1 r ε s
  have hc : ContinuousOn (fun s ↦ ε * D₁ (r, s * ε)) (uIcc 0 1) := by
    have hD₁ : Continuous D₁ := (fderiv_partial_snd_contDiff (m := 1) hP).continuous
    exact (continuous_const.mul (hD₁.comp (continuous_const.prodMk
      (continuous_id.mul continuous_const)))).continuousOn
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ hc.intervalIntegrable
  simpa [intervalIntegral.integral_const_mul] using hi.symm

private lemma hadamard_order2_eq {P : ℝ → ℝ → ℝ}
    (hP : ContDiff ℝ (3 : ℕ) (fun p : ℝ × ℝ ↦ P p.1 p.2)) (r ε : ℝ) :
    let P_u : ℝ × ℝ → ℝ := fun p ↦ P p.1 p.2
    let D₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ P_u p (0, 1)
    let D₂ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ D₁ p (0, 1)
    P r ε - P r 0 - ε * D₁ (r, 0) = ε ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * D₂ (r, s * ε) := by
  intro P_u D₁ D₂
  have hP1 : ContDiff ℝ (1 : ℕ) P_u := hP.of_le (by norm_num)
  have hD₁_cd : ContDiff ℝ (2 : ℕ) D₁ := fderiv_partial_snd_contDiff (m := 2) hP
  have hD₁_1 : ContDiff ℝ (1 : ℕ) D₁ := hD₁_cd.of_le (by norm_num)
  have hD₂_c : Continuous D₂ := (fderiv_partial_snd_contDiff (m := 1) hD₁_cd).continuous
  have hφ : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ P r (t * ε) + (1 - t) * (ε * D₁ (r, t * ε)))
        (ε ^ 2 * ((1 - s) * D₂ (r, s * ε))) s := by
    intro s _
    have h1 := hasDerivAt_comp_mul_snd hP1 r ε s
    have h2 := hasDerivAt_comp_mul_snd hD₁_1 r ε s
    have hmul := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul (h2.const_mul ε)
    refine (h1.add hmul).congr_deriv ?_
    dsimp only [D₁, D₂, Pi.sub_apply, id_eq]; ring
  have hc : ContinuousOn (fun s ↦ ε ^ 2 * ((1 - s) * D₂ (r, s * ε))) (uIcc 0 1) :=
    (continuous_const.mul ((continuous_const.sub continuous_id).mul
      (hD₂_c.comp (continuous_const.prodMk (continuous_id.mul continuous_const))))).continuousOn
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ hc.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hi
  calc P r ε - P r 0 - ε * D₁ (r, 0)
      = P r (1 * ε) + (1 - 1) * (ε * D₁ (r, 1 * ε)) -
          (P r (0 * ε) + (1 - 0) * (ε * D₁ (r, 0 * ε))) := by ring_nf
    _ = ε ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * D₂ (r, s * ε) := hi.symm

private lemma implicit_curve_of_c1_factor (d : ℕ)
    {P G : ℝ × ℝ → ℝ} {M : ℝ → ℝ} {ρ₀ δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hG : ContDiff ℝ (1 : ℕ) G)
    (hfac : ∀ ρ ∈ ball ρ₀ δ₀, ∀ ε : ℝ, P (ρ, ε) - ρ = ε ^ d * G (ρ, ε))
    (hG0 : ∀ ρ ∈ ball ρ₀ δ₀, G (ρ, 0) = M ρ)
    (hM0 : M ρ₀ = 0) (hM' : deriv M ρ₀ ≠ 0) :
    ∃ (δ₁ r₁ : ℝ) (g₁ : ℝ → ℝ), 0 < δ₁ ∧ 0 < r₁ ∧ r₁ ≤ δ₀ ∧
      g₁ 0 = ρ₀ ∧ ContinuousAt g₁ 0 ∧
      (∀ ε ∈ Ioo (-δ₁) δ₁, g₁ ε ∈ ball ρ₀ r₁ ∧ P (g₁ ε, ε) = g₁ ε) ∧
      (∀ ε ∈ Ioo (-δ₁) δ₁, ε ≠ 0 → ∀ ρ ∈ ball ρ₀ r₁, P (ρ, ε) = ρ → ρ = g₁ ε) := by
  let F : ℝ × ℝ → ℝ := fun q ↦ G (q.2, q.1)
  let D₂F : ℝ × ℝ → (ℝ →L[ℝ] ℝ) := fun q ↦
    ContinuousLinearMap.toSpanSingleton ℝ (fderiv ℝ G (q.2, q.1) (1, 0))
  have hF_cont : ContinuousOn F (univ ×ˢ ball ρ₀ δ₀) :=
    (hG.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousOn
  have hD₂F_cont : ContinuousOn D₂F (univ ×ˢ ball ρ₀ δ₀) := by
    have hf : ContDiff ℝ (0 : ℕ) (fun p : ℝ × ℝ ↦ fderiv ℝ G p (1, 0)) :=
      (hG.fderiv_right le_rfl).clm_apply contDiff_const
    have hsm : Continuous (fun q : ℝ × ℝ ↦
        (fderiv ℝ G (q.2, q.1) (1, 0)) • ContinuousLinearMap.id ℝ ℝ) :=
      (hf.continuous.comp (continuous_snd.prodMk continuous_fst)).smul continuous_const
    refine hsm.continuousOn.congr fun q _ ↦ ContinuousLinearMap.ext fun x ↦ ?_
    simp [D₂F, smul_eq_mul, mul_comm]
  have hderiv : ∀ q ∈ (univ : Set ℝ) ×ˢ ball ρ₀ δ₀,
      HasFDerivAt (fun r ↦ F (q.1, r)) (D₂F q) q.2 := by
    intro q _
    have h1 := ((hG.differentiable one_ne_zero (q.2, q.1)).hasFDerivAt.comp q.2
      ((hasDerivAt_id q.2).hasFDerivAt.prodMk
        (hasDerivAt_const q.2 q.1).hasFDerivAt)).hasDerivAt
    refine h1.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp [D₂F])
  have hF0 : F (0, ρ₀) = 0 := by change G (ρ₀, 0) = 0; rw [hG0 ρ₀ (mem_ball_self hδ₀), hM0]
  have hD0 : deriv (fun r ↦ G (r, 0)) ρ₀ = deriv M ρ₀ :=
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (ball_mem_nhds ρ₀ hδ₀) hG0)
  have hG'0 : fderiv ℝ G (ρ₀, 0) (1, 0) = deriv M ρ₀ := by
    rw [← deriv_fst_eq_fderiv hG ρ₀ 0, hD0]
  let L : ℝ ≃L[ℝ] ℝ := {
    toFun := fun x ↦ deriv M ρ₀ * x
    invFun := fun x ↦ (deriv M ρ₀)⁻¹ * x
    map_add' := fun x y ↦ mul_add _ _ _
    map_smul' := fun r x ↦ by simp; ring
    left_inv := fun x ↦ by field_simp
    right_inv := fun x ↦ by field_simp
    continuous_toFun := continuous_const.mul continuous_id
    continuous_invFun := continuous_const.mul continuous_id }
  have hL : (L : ℝ →L[ℝ] ℝ) = D₂F (0, ρ₀) := ContinuousLinearMap.ext fun x ↦ by
    simp [L, D₂F, hG'0, smul_eq_mul, mul_comm]
  obtain ⟨δ_imp, N₂, g, hδ_imp, -, hN₂_open, hρ₀_N₂, -, hg0, hg_cont, hg_sol, hg_uniq⟩ :=
    exists_implicit_function_ball isOpen_univ isOpen_ball (mem_univ 0) (mem_ball_self hδ₀)
      hF_cont hD₂F_cont hderiv hF0 L hL
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hN₂_open ρ₀ hρ₀_N₂
  let r₂ := min r₁ δ₀
  have hr₂ : 0 < r₂ := lt_min hr₁ hδ₀
  have hr₂_N₂ : ball ρ₀ r₂ ⊆ N₂ := (ball_subset_ball (min_le_left _ _)).trans hr₁_sub
  have hr₂_sub : ball ρ₀ r₂ ⊆ ball ρ₀ δ₀ := ball_subset_ball (min_le_right _ _)
  have hg_at0 : ContinuousAt g 0 := hg_cont.continuousAt (ball_mem_nhds 0 hδ_imp)
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), g ε ∈ ball ρ₀ r₂ :=
    hg_at0.preimage_mem_nhds (by rw [hg0]; exact ball_mem_nhds ρ₀ hr₂)
  obtain ⟨δ_c, hδ_c, hball_c⟩ := Metric.mem_nhds_iff.mp hev
  let δ₁ := min δ_imp δ_c
  have hδ₁ : 0 < δ₁ := lt_min hδ_imp hδ_c
  refine ⟨δ₁, r₂, g, hδ₁, hr₂, min_le_right _ _, hg0, hg_at0, fun ε hε ↦ ?_,
    fun ε hε hε0 ρ hρ hPρ ↦ ?_⟩
  · have hε_imp : ε ∈ ball (0 : ℝ) δ_imp := by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hε.1, min_le_left δ_imp δ_c], by linarith [hε.2, min_le_left δ_imp δ_c]⟩
    have hε_c : ε ∈ ball (0 : ℝ) δ_c := by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hε.1, min_le_right δ_imp δ_c],
        by linarith [hε.2, min_le_right δ_imp δ_c]⟩
    have hg_r := hball_c hε_c
    have hg_N := (hg_sol ε hε_imp).2
    refine ⟨hg_r, ?_⟩
    rw [← sub_eq_zero, hfac (g ε) (hr₂_sub hg_r) ε, show G (g ε, ε) = F (ε, g ε) from rfl, hg_N,
      mul_zero]
  · have hε_imp : ε ∈ ball (0 : ℝ) δ_imp := by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hε.1, min_le_left δ_imp δ_c], by linarith [hε.2, min_le_left δ_imp δ_c]⟩
    have hGρ : F (ε, ρ) = 0 := by
      have hm := hfac ρ (hr₂_sub hρ) ε
      rw [hPρ, sub_self] at hm
      exact (mul_eq_zero.mp hm.symm).resolve_left (pow_ne_zero d hε0)
    exact hg_uniq ε hε_imp ρ (hr₂_N₂ hρ) hGρ

private lemma exists_isolated_zero_curve_order1
    {P : ℝ → ℝ → ℝ} {M₁ : ℝ → ℝ} {ρ₀ δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hP : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ P p.1 p.2))
    (hP0 : ∀ ρ ∈ ball ρ₀ δ₀, P ρ 0 = ρ)
    (hPM1 : ∀ ρ ∈ ball ρ₀ δ₀, deriv (fun ε ↦ P ρ ε) 0 = M₁ ρ)
    (hM₁0 : M₁ ρ₀ = 0) (hM₁' : deriv M₁ ρ₀ ≠ 0) :
    ∃ (δ₁ r₁ : ℝ) (g₁ : ℝ → ℝ), 0 < δ₁ ∧ 0 < r₁ ∧ r₁ ≤ δ₀ ∧
      g₁ 0 = ρ₀ ∧ ContinuousAt g₁ 0 ∧
      (∀ ε ∈ Ioo (-δ₁) δ₁, g₁ ε ∈ ball ρ₀ r₁ ∧ P (g₁ ε) ε = g₁ ε) ∧
      (∀ ε ∈ Ioo (-δ₁) δ₁, ε ≠ 0 → ∀ ρ ∈ ball ρ₀ r₁, P ρ ε = ρ → ρ = g₁ ε) := by
  let P_u : ℝ × ℝ → ℝ := fun p ↦ P p.1 p.2
  let D₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ P_u p (0, 1)
  let G : ℝ × ℝ → ℝ := fun p ↦ ∫ s in (0 : ℝ)..1, (1 : ℝ) * D₁ (p.1, s * p.2)
  have hD₁ : ContDiff ℝ (1 : ℕ) D₁ := fderiv_partial_snd_contDiff (m := 1) hP
  have hK : ContDiff ℝ (1 : ℕ) (fun q : (ℝ × ℝ) × ℝ ↦ D₁ (q.1.1, q.2 * q.1.2)) :=
    hD₁.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.mul (contDiff_snd.comp contDiff_fst)))
  have hG : ContDiff ℝ (1 : ℕ) G :=
    contDiff_unitInterval_weighted_integral (fun s p ↦ D₁ (p.1, s * p.2)) hK continuousOn_const
  have hP1 : ContDiff ℝ (1 : ℕ) P_u := hP.of_le (by norm_num)
  have hfac : ∀ ρ ∈ ball ρ₀ δ₀, ∀ ε : ℝ, P_u (ρ, ε) - ρ = ε ^ 1 * G (ρ, ε) := by
    intro ρ hρ ε
    simpa [P_u, D₁, G, hP0 ρ hρ] using hadamard_order1_eq hP ρ ε
  have hG0 : ∀ ρ ∈ ball ρ₀ δ₀, G (ρ, 0) = M₁ ρ := by
    intro ρ hρ
    simp only [G, mul_zero, one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul, D₁]
    rw [← deriv_snd_eq_fderiv hP1 ρ 0, hPM1 ρ hρ]
  exact implicit_curve_of_c1_factor 1 hδ₀ hG hfac hG0 hM₁0 hM₁'

private lemma exists_isolated_zero_curve_order2
    {P : ℝ → ℝ → ℝ} {M₂ : ℝ → ℝ} {ρ₀ δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hP : ContDiff ℝ (3 : ℕ) (fun p : ℝ × ℝ ↦ P p.1 p.2))
    (hP0 : ∀ ρ ∈ ball ρ₀ δ₀, P ρ 0 = ρ)
    (hP1 : ∀ ρ ∈ ball ρ₀ δ₀, deriv (fun ε ↦ P ρ ε) 0 = 0)
    (hPM2 : ∀ ρ ∈ ball ρ₀ δ₀, iteratedDeriv 2 (fun ε ↦ P ρ ε) 0 = 2 * M₂ ρ)
    (hM₂0 : M₂ ρ₀ = 0) (hM₂' : deriv M₂ ρ₀ ≠ 0) :
    ∃ (δ₁ r₁ : ℝ) (g₁ : ℝ → ℝ), 0 < δ₁ ∧ 0 < r₁ ∧ r₁ ≤ δ₀ ∧
      g₁ 0 = ρ₀ ∧ ContinuousAt g₁ 0 ∧
      (∀ ε ∈ Ioo (-δ₁) δ₁, g₁ ε ∈ ball ρ₀ r₁ ∧ P (g₁ ε) ε = g₁ ε) ∧
      (∀ ε ∈ Ioo (-δ₁) δ₁, ε ≠ 0 → ∀ ρ ∈ ball ρ₀ r₁, P ρ ε = ρ → ρ = g₁ ε) := by
  let P_u : ℝ × ℝ → ℝ := fun p ↦ P p.1 p.2
  let D₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ P_u p (0, 1)
  let D₂ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ D₁ p (0, 1)
  let H : ℝ × ℝ → ℝ := fun p ↦ ∫ s in (0 : ℝ)..1, (1 - s) * D₂ (p.1, s * p.2)
  have hD₁ : ContDiff ℝ (2 : ℕ) D₁ := fderiv_partial_snd_contDiff (m := 2) hP
  have hD₂ : ContDiff ℝ (1 : ℕ) D₂ := fderiv_partial_snd_contDiff (m := 1) hD₁
  have hK : ContDiff ℝ (1 : ℕ) (fun q : (ℝ × ℝ) × ℝ ↦ D₂ (q.1.1, q.2 * q.1.2)) :=
    hD₂.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.mul (contDiff_snd.comp contDiff_fst)))
  have hw : ContinuousOn (fun s : ℝ ↦ 1 - s) (Icc 0 1) :=
    (continuous_const.sub continuous_id : Continuous (fun s : ℝ ↦ 1 - s)).continuousOn
  have hH : ContDiff ℝ (1 : ℕ) H :=
    contDiff_unitInterval_weighted_integral (fun s p ↦ D₂ (p.1, s * p.2)) hK hw
  have hP1c : ContDiff ℝ (1 : ℕ) P_u := hP.of_le (by norm_num)
  have hD1_eq : ∀ ρ e, D₁ (ρ, e) = deriv (fun u ↦ P ρ u) e := fun ρ e ↦
    (deriv_snd_eq_fderiv hP1c ρ e).symm
  have hD2_eq : ∀ ρ, D₂ (ρ, 0) = iteratedDeriv 2 (fun u ↦ P ρ u) 0 := fun ρ ↦ by
    have hd : deriv (fun u ↦ D₁ (ρ, u)) 0 = fderiv ℝ D₁ (ρ, 0) (0, 1) :=
      deriv_snd_eq_fderiv (hD₁.of_le (by norm_num)) ρ 0
    rw [show D₂ (ρ, 0) = fderiv ℝ D₁ (ρ, 0) (0, 1) from rfl, ← hd,
      show (fun u ↦ D₁ (ρ, u)) = deriv (fun u ↦ P ρ u) from funext (hD1_eq ρ)]
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfac : ∀ ρ ∈ ball ρ₀ δ₀, ∀ ε : ℝ, P_u (ρ, ε) - ρ = ε ^ 2 * H (ρ, ε) := by
    intro ρ hρ ε
    have h1 := hadamard_order2_eq hP ρ ε
    change P_u (ρ, ε) - P ρ 0 - ε * D₁ (ρ, 0) = ε ^ 2 * H (ρ, ε) at h1
    rw [hP0 ρ hρ, hD1_eq ρ 0, hP1 ρ hρ, mul_zero, sub_zero] at h1
    exact h1
  have hH0 : ∀ ρ ∈ ball ρ₀ δ₀, H (ρ, 0) = M₂ ρ := by
    intro ρ hρ
    have hi : ∫ s in (0 : ℝ)..1, (1 - s) = (1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (continuous_id'.intervalIntegrable (μ := volume) 0 1)]
      simp; norm_num
    calc H (ρ, 0) = (∫ s in (0 : ℝ)..1, (1 - s)) * D₂ (ρ, 0) := by
          simp only [H, mul_zero, intervalIntegral.integral_mul_const]
      _ = (1 / 2 : ℝ) * (2 * M₂ ρ) := by rw [hi, hD2_eq ρ, hPM2 ρ hρ]
      _ = M₂ ρ := by ring
  exact implicit_curve_of_c1_factor 2 hδ₀ hH hfac hH0 hM₂0 hM₂'

private lemma combine_fin_isolated_curves {k : ℕ} {ρ₀ : Fin k → ℝ}
    (hρ₀_inj : Function.Injective ρ₀) {r_cap : ℝ} (hr_cap : 0 < r_cap)
    {Q : Fin k → ℝ → ℝ → Prop}
    (hsingle : ∀ i, ∃ (δ₁ r₁ : ℝ) (g₁ : ℝ → ℝ),
      0 < δ₁ ∧ 0 < r₁ ∧ g₁ 0 = ρ₀ i ∧ ContinuousAt g₁ 0 ∧
      (∀ ε ∈ Ioo (-δ₁) δ₁, g₁ ε ∈ ball (ρ₀ i) r₁ ∧ Q i (g₁ ε) ε) ∧
      (∀ ε ∈ Ioo (-δ₁) δ₁, ε ≠ 0 → ∀ ρ ∈ ball (ρ₀ i) r₁, Q i ρ ε → ρ = g₁ ε)) :
    ∃ (δ r : ℝ) (g : Fin k → ℝ → ℝ),
      0 < δ ∧ 0 < r ∧ r ≤ r_cap ∧
      Pairwise (fun i j ↦ Disjoint (ball (ρ₀ i) r) (ball (ρ₀ j) r)) ∧
      (∀ i, g i 0 = ρ₀ i ∧ ContinuousAt (g i) 0) ∧
      (∀ i, ∀ ε ∈ Ioo (-δ) δ, g i ε ∈ ball (ρ₀ i) r ∧ Q i (g i ε) ε) ∧
      (∀ i, ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 → ∀ ρ ∈ ball (ρ₀ i) r, Q i ρ ε → ρ = g i ε) := by
  classical
  cases k with
  | zero =>
    exact ⟨1, r_cap, Fin.elim0, one_pos, hr_cap, le_rfl, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m =>
    choose δ_i r_i g_i hδ_i hr_i hg0_i hgc_i hgs_i hgu_i using hsingle
    let r_rad : ℝ := min r_cap (Finset.univ.inf' Finset.univ_nonempty r_i)
    have hr_rad_pos : 0 < r_rad :=
      lt_min hr_cap ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hr_i i)
    let offDiag := Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 ≠ p.2
    let r : ℝ := if h : offDiag.Nonempty then
      min r_rad ((offDiag.inf' h fun p ↦ dist (ρ₀ p.1) (ρ₀ p.2)) / 2) else r_rad
    have hr_pos : 0 < r := by
      dsimp only [r]; split_ifs with h
      · refine lt_min hr_rad_pos (half_pos ((Finset.lt_inf'_iff h).mpr fun p hp ↦ ?_))
        rw [Finset.mem_filter] at hp
        exact dist_pos.mpr fun heq ↦ hp.2 (hρ₀_inj heq)
      · exact hr_rad_pos
    have hr_le_rad : r ≤ r_rad := by
      dsimp only [r]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
    have hr_le_cap : r ≤ r_cap := hr_le_rad.trans (min_le_left _ _)
    have hr_le : ∀ i, r ≤ r_i i := fun i ↦
      (hr_le_rad.trans (min_le_right _ _)).trans (Finset.inf'_le _ (Finset.mem_univ i))
    have hdisj : Pairwise (fun i j ↦ Disjoint (ball (ρ₀ i) r) (ball (ρ₀ j) r)) := by
      intro i j hij
      have hmem : (i, j) ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      have hne : offDiag.Nonempty := ⟨(i, j), hmem⟩
      have hrd : 2 * r ≤ dist (ρ₀ i) (ρ₀ j) := by
        have hm : r ≤ (offDiag.inf' hne fun p ↦ dist (ρ₀ p.1) (ρ₀ p.2)) / 2 := by
          dsimp only [r]; split_ifs; exact min_le_right _ _
        have hinf := Finset.inf'_le (fun p : Fin (m + 1) × Fin (m + 1) ↦
          dist (ρ₀ p.1) (ρ₀ p.2)) hmem
        linarith
      rw [Set.disjoint_left]; intro x hx1 hx2
      have htri := dist_triangle (ρ₀ i) x (ρ₀ j)
      rw [mem_ball, dist_comm x (ρ₀ i)] at hx1; rw [mem_ball] at hx2
      linarith
    have hδ_shrink : ∀ i, ∃ δ' > 0, ∀ ε ∈ Ioo (-δ') δ', g_i i ε ∈ ball (ρ₀ i) r := fun i ↦ by
      have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), g_i i ε ∈ ball (ρ₀ i) r :=
        (hgc_i i).preimage_mem_nhds (by rw [hg0_i i]; exact ball_mem_nhds (ρ₀ i) hr_pos)
      obtain ⟨δ', hδ', hmem⟩ := Metric.mem_nhds_iff.mp hev
      exact ⟨δ', hδ', fun ε hε ↦ hmem (by simpa [Real.dist_eq, abs_lt] using hε)⟩
    choose δ'_i hδ'_pos hδ'_mem using hδ_shrink
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ min (δ_i i) (δ'_i i)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ lt_min (hδ_i i) (hδ'_pos i)
    have hδ_sub : ∀ i, Ioo (-δ) δ ⊆ Ioo (-(δ_i i)) (δ_i i) := fun i ε hε ↦ by
      have hle : δ ≤ δ_i i := (Finset.inf'_le _ (Finset.mem_univ i)).trans (min_le_left _ _)
      exact ⟨by linarith [hε.1], by linarith [hε.2]⟩
    have hδ'_sub : ∀ i, Ioo (-δ) δ ⊆ Ioo (-(δ'_i i)) (δ'_i i) := fun i ε hε ↦ by
      have hle : δ ≤ δ'_i i := (Finset.inf'_le _ (Finset.mem_univ i)).trans (min_le_right _ _)
      exact ⟨by linarith [hε.1], by linarith [hε.2]⟩
    refine ⟨δ, r, g_i, hδ_pos, hr_pos, hr_le_cap, hdisj, fun i ↦ ⟨hg0_i i, hgc_i i⟩,
      fun i ε hε ↦ ⟨hδ'_mem i ε (hδ'_sub i hε), (hgs_i i ε (hδ_sub i hε)).2⟩,
      fun i ε hε hε0 ρ hρ hQ ↦ hgu_i i ε (hδ_sub i hε) hε0 ρ (ball_subset_ball (hr_le i) hρ) hQ⟩

/-- **Simple-zero persistence for `C^2` parametric return families** `P(ρ, ε)` satisfying
`P(ρ, 0) = ρ` and `∂_ε P(ρ, 0) = M₁(ρ)` near each simple zero `ρ₀ i` of `M₁`. -/
theorem exists_isolated_zeros_of_simple_melnikov_zeros
    {P : ℝ → ℝ → ℝ} {M₁ : ℝ → ℝ} {k : ℕ} {ρ₀ : Fin k → ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hρ₀_inj : Function.Injective ρ₀)
    (hP : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ P p.1 p.2))
    (hP0 : ∀ i, ∀ ρ ∈ ball (ρ₀ i) δ₀, P ρ 0 = ρ)
    (hPM1 : ∀ i, ∀ ρ ∈ ball (ρ₀ i) δ₀, deriv (fun ε ↦ P ρ ε) 0 = M₁ ρ)
    (hM₁0 : ∀ i, M₁ (ρ₀ i) = 0) (hM₁' : ∀ i, deriv M₁ (ρ₀ i) ≠ 0) :
    ∃ (δ r : ℝ) (g : Fin k → ℝ → ℝ),
      0 < δ ∧ 0 < r ∧ r ≤ δ₀ ∧
      Pairwise (fun i j ↦ Disjoint (ball (ρ₀ i) r) (ball (ρ₀ j) r)) ∧
      (∀ i, g i 0 = ρ₀ i ∧ ContinuousAt (g i) 0) ∧
      (∀ i, ∀ ε ∈ Ioo (-δ) δ, g i ε ∈ ball (ρ₀ i) r ∧ P (g i ε) ε = g i ε) ∧
      (∀ i, ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
        ∀ ρ ∈ ball (ρ₀ i) r, P ρ ε = ρ → ρ = g i ε) := by
  refine combine_fin_isolated_curves (Q := fun _ ρ ε ↦ P ρ ε = ρ) hρ₀_inj hδ₀ fun i ↦ ?_
  obtain ⟨δ₁, r₁, g₁, hδ₁, hr₁, -, hg0, hgc, hgs, hgu⟩ :=
    exists_isolated_zero_curve_order1 hδ₀ hP (hP0 i) (hPM1 i) (hM₁0 i) (hM₁' i)
  exact ⟨δ₁, r₁, g₁, hδ₁, hr₁, hg0, hgc, hgs, hgu⟩

/-- **Simple-zero persistence for `C^3` degenerate return families** `P(ρ, ε)` satisfying
`P(ρ, 0) = ρ`, `∂_ε P(ρ, 0) = 0`, and `∂_ε² P(ρ, 0) = 2 M₂(ρ)` near each simple zero
`ρ₀ i` of `M₂`. -/
theorem exists_isolated_zeros_of_simple_secondDeriv_zeros
    {P : ℝ → ℝ → ℝ} {M₂ : ℝ → ℝ} {k : ℕ} {ρ₀ : Fin k → ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hρ₀_inj : Function.Injective ρ₀)
    (hP : ContDiff ℝ (3 : ℕ) (fun p : ℝ × ℝ ↦ P p.1 p.2))
    (hP0 : ∀ i, ∀ ρ ∈ ball (ρ₀ i) δ₀, P ρ 0 = ρ)
    (hP1 : ∀ i, ∀ ρ ∈ ball (ρ₀ i) δ₀, deriv (fun ε ↦ P ρ ε) 0 = 0)
    (hPM2 : ∀ i, ∀ ρ ∈ ball (ρ₀ i) δ₀, iteratedDeriv 2 (fun ε ↦ P ρ ε) 0 = 2 * M₂ ρ)
    (hM₂0 : ∀ i, M₂ (ρ₀ i) = 0) (hM₂' : ∀ i, deriv M₂ (ρ₀ i) ≠ 0) :
    ∃ (δ r : ℝ) (g : Fin k → ℝ → ℝ),
      0 < δ ∧ 0 < r ∧ r ≤ δ₀ ∧
      Pairwise (fun i j ↦ Disjoint (ball (ρ₀ i) r) (ball (ρ₀ j) r)) ∧
      (∀ i, g i 0 = ρ₀ i ∧ ContinuousAt (g i) 0) ∧
      (∀ i, ∀ ε ∈ Ioo (-δ) δ, g i ε ∈ ball (ρ₀ i) r ∧ P (g i ε) ε = g i ε) ∧
      (∀ i, ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
        ∀ ρ ∈ ball (ρ₀ i) r, P ρ ε = ρ → ρ = g i ε) := by
  refine combine_fin_isolated_curves (Q := fun _ ρ ε ↦ P ρ ε = ρ) hρ₀_inj hδ₀ fun i ↦ ?_
  obtain ⟨δ₁, r₁, g₁, hδ₁, hr₁, -, hg0, hgc, hgs, hgu⟩ :=
    exists_isolated_zero_curve_order2 hδ₀ hP (hP0 i) (hP1 i) (hPM2 i) (hM₂0 i) (hM₂' i)
  exact ⟨δ₁, r₁, g₁, hδ₁, hr₁, hg0, hgc, hgs, hgu⟩

end ImplicitPersistence

/-! ### 2. Bifurcation of Isolated Two-Zone Limit Cycles from Simple Melnikov Zeros -/

section LimitCycleBifurcation

private lemma isolatedLimitCycle_of_local_poincare {t₁ T ε₀ δ_P ρ₀ r ε : ℝ} {Ω : Set ℝ}
    {fPlus fMinus : ℝ → ℝ → ℝ → ℝ} {P : ℝ → ℝ → ℝ} {y : ℝ → ℝ → ℝ → ℝ}
    (hr_le : r ≤ δ_P) (hε : ε ∈ Ioo (-δ_P) δ_P)
    (hcap : ∀ ρ ∈ ball ρ₀ δ_P, ∀ e ∈ ball 0 δ_P, ρ ∈ Ω ∧ e ∈ Ioo (-ε₀) ε₀ ∧
      y ρ e 0 = ρ ∧ y ρ e T = P ρ e ∧ (∀ t ∈ Icc 0 T, y ρ e t ∈ Ω) ∧
      IsPiecewiseScalarODESolOn t₁ T (fun t z ↦ fPlus t z e) (fun t z ↦ fMinus t z e) (y ρ e) ∧
      (∀ z, IsPiecewiseScalarODESolOn t₁ T (fun t u ↦ fPlus t u e) (fun t u ↦ fMinus t u e) z →
        z 0 = ρ → EqOn z (y ρ e) (Icc 0 T)) ∧
      ((∃ z, IsPiecewisePeriodicClosedOrbit t₁ T (fun t u ↦ fPlus t u e)
        (fun t u ↦ fMinus t u e) z ∧ z 0 = ρ) ↔ P ρ e = ρ))
    {ρs : ℝ} (hρs : ρs ∈ ball ρ₀ r) (hPs : P ρs ε = ρs)
    (huniq : ∀ ρ ∈ ball ρ₀ r, P ρ ε = ρ → ρ = ρs) :
    IsPiecewiseIsolatedLimitCycle t₁ T (fun t z ↦ fPlus t z ε) (fun t z ↦ fMinus t z ε) ρs ∧
    (∃ z, IsPiecewisePeriodicClosedOrbit t₁ T (fun t u ↦ fPlus t u ε)
      (fun t u ↦ fMinus t u ε) z ∧ z 0 = ρs ∧ ∀ t ∈ Icc 0 T, z t ∈ Ω) := by
  have hε_ball : ε ∈ ball (0 : ℝ) δ_P := by simpa [Real.dist_eq, abs_lt] using hε
  have hρ_ball : ρs ∈ ball ρ₀ δ_P := ball_subset_ball hr_le hρs
  obtain ⟨-, -, hy0, hyT, hymem, hysol, -, hiff⟩ := hcap ρs hρ_ball ε hε_ball
  have hclosed : IsPiecewisePeriodicClosedOrbit t₁ T
      (fun t u ↦ fPlus t u ε) (fun t u ↦ fMinus t u ε) (y ρs ε) := by
    rw [isPiecewisePeriodicClosedOrbit_iff]
    exact ⟨hysol, hyT.trans (hPs.trans hy0.symm)⟩
  obtain ⟨η, hη, hη_sub⟩ := Metric.isOpen_iff.mp isOpen_ball ρs hρs
  refine ⟨?_, y ρs ε, hclosed, hy0, hymem⟩
  rw [isPiecewiseIsolatedLimitCycle_iff]
  refine ⟨⟨y ρs ε, hclosed, hy0⟩, η, hη, fun ρ hρ hz ↦ ?_⟩
  have hρ_r : ρ ∈ ball ρ₀ r := hη_sub (mem_ball.mpr (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hρ.1, hρ.2]))
  have hPρ := (hcap ρ (ball_subset_ball hr_le hρ_r) ε hε_ball).2.2.2.2.2.2.2.mp hz
  exact huniq ρ hρ_r hPρ

/-- **First-order two-zone Melnikov limit-cycle bifurcation theorem**: `k` distinct simple zeros
`ρ₀ : Fin k → ℝ` of `ODE.piecewiseMelnikovM1` along unperturbed closed orbits lying in `Ω`
bifurcate into `k` pairwise distinct continuous branches `g i ε → ρ₀ i` of isolated two-zone
limit cycles for small `ε ≠ 0`. -/
theorem exists_piecewise_limit_cycles_of_simple_melnikov_zeros
    {t₁ T ε₀ : ℝ} {Ω : Set ℝ}
    (ht₁ : 0 < t₁) (ht₁T : t₁ ≤ T) (hε₀ : 0 < ε₀) (hΩ : IsOpen Ω)
    {f₀ : ℝ → ℝ} {F₁Plus F₁Minus F₂Plus F₂Minus : ℝ → ℝ → ℝ}
    (hf₀ : ContinuousOn f₀ (Icc 0 T))
    (hF₁P_sm : ∀ t ∈ Icc 0 t₁, ContDiffOn ℝ (3 : ℕ) (F₁Plus t) Ω)
    (hF₁P_cont : ∀ j ≤ 3,
      ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv j (F₁Plus q.1) q.2) (Icc 0 t₁ ×ˢ Ω))
    (hF₁M_sm : ∀ t ∈ Icc t₁ T, ContDiffOn ℝ (3 : ℕ) (F₁Minus t) Ω)
    (hF₁M_cont : ∀ j ≤ 3,
      ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv j (F₁Minus q.1) q.2) (Icc t₁ T ×ˢ Ω))
    (hF₂P_sm : ∀ t ∈ Icc 0 t₁, ContDiffOn ℝ (3 : ℕ) (F₂Plus t) Ω)
    (hF₂P_cont : ∀ j ≤ 3,
      ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv j (F₂Plus q.1) q.2) (Icc 0 t₁ ×ˢ Ω))
    (hF₂M_sm : ∀ t ∈ Icc t₁ T, ContDiffOn ℝ (3 : ℕ) (F₂Minus t) Ω)
    (hF₂M_cont : ∀ j ≤ 3,
      ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv j (F₂Minus q.1) q.2) (Icc t₁ T ×ˢ Ω))
    {x₀ : ℝ → ℝ → ℝ} (hx₀_init : ∀ ρ, x₀ ρ 0 = ρ)
    (hx₀_sol : ∀ ρ, IsNonautODESolOn (fun t _ ↦ f₀ t) (x₀ ρ) (Icc 0 T))
    {k : ℕ} {ρ₀ : Fin k → ℝ} (hρ₀_inj : Function.Injective ρ₀)
    (hx₀_mem : ∀ i, ∀ t ∈ Icc 0 T, x₀ (ρ₀ i) t ∈ Ω) (hx₀_per : ∀ i, x₀ (ρ₀ i) T = ρ₀ i)
    (hM1_zero : ∀ i, piecewiseMelnikovM1 t₁ T F₁Plus F₁Minus x₀ (ρ₀ i) = 0)
    (hM1_deriv : ∀ i,
      deriv (piecewiseMelnikovM1 t₁ T F₁Plus F₁Minus x₀) (ρ₀ i) ≠ 0) :
    let fPlus : ℝ → ℝ → ℝ → ℝ := fun t z ε ↦ f₀ t + ε * F₁Plus t z + ε ^ 2 * F₂Plus t z
    let fMinus : ℝ → ℝ → ℝ → ℝ := fun t z ε ↦ f₀ t + ε * F₁Minus t z + ε ^ 2 * F₂Minus t z
    ∃ (δ r : ℝ) (g : Fin k → ℝ → ℝ),
      0 < δ ∧ δ ≤ ε₀ ∧ 0 < r ∧
      Pairwise (fun i j ↦ Disjoint (ball (ρ₀ i) r) (ball (ρ₀ j) r)) ∧
      (∀ i, g i 0 = ρ₀ i ∧ ContinuousAt (g i) 0) ∧
      ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
        ∀ i, g i ε ∈ ball (ρ₀ i) r ∧
          IsPiecewiseIsolatedLimitCycle t₁ T
            (fun t z ↦ fPlus t z ε) (fun t z ↦ fMinus t z ε) (g i ε) ∧
          (∃ y, IsPiecewisePeriodicClosedOrbit t₁ T
            (fun t z ↦ fPlus t z ε) (fun t z ↦ fMinus t z ε) y ∧
            y 0 = g i ε ∧ ∀ t ∈ Icc 0 T, y t ∈ Ω) := by
  intro fPlus fMinus
  let Q_cyc : Fin k → ℝ → ℝ → Prop := fun i ρ ε ↦
    ε = 0 ∨ (IsPiecewiseIsolatedLimitCycle t₁ T (fun t z ↦ fPlus t z ε)
      (fun t z ↦ fMinus t z ε) ρ ∧
      ∃ y, IsPiecewisePeriodicClosedOrbit t₁ T (fun t z ↦ fPlus t z ε)
        (fun t z ↦ fMinus t z ε) y ∧ y 0 = ρ ∧ ∀ t ∈ Icc 0 T, y t ∈ Ω)
  have hsingle : ∀ i, ∃ (δ₁ r₁ : ℝ) (g₁ : ℝ → ℝ),
      0 < δ₁ ∧ 0 < r₁ ∧ g₁ 0 = ρ₀ i ∧ ContinuousAt g₁ 0 ∧
      (∀ ε ∈ Ioo (-δ₁) δ₁, g₁ ε ∈ ball (ρ₀ i) r₁ ∧ Q_cyc i (g₁ ε) ε) ∧
      (∀ ε ∈ Ioo (-δ₁) δ₁, ε ≠ 0 → ∀ ρ ∈ ball (ρ₀ i) r₁, Q_cyc i ρ ε → ρ = g₁ ε) := by
    intro i
    obtain ⟨P, y, δ_P, hδ_P, hP_sm, hcap, hexp⟩ := twoZonePoincare_melnikov_expansion_poly ht₁
      ht₁T hε₀ hΩ hf₀ hF₁P_sm hF₁P_cont hF₁M_sm hF₁M_cont hF₂P_sm hF₂P_cont hF₂M_sm hF₂M_cont
      hx₀_init hx₀_sol (hx₀_mem i) (hx₀_per i)
    obtain ⟨δ₁, r₁, g₁, hδ₁, hr₁, hr₁_le, hg0, hgc, hgs, hgu⟩ :=
      exists_isolated_zero_curve_order1 hδ_P (hP_sm.of_le (by norm_num))
        (fun ρ hρ ↦ (hexp ρ hρ).1) (fun ρ hρ ↦ (hexp ρ hρ).2.1) (hM1_zero i) (hM1_deriv i)
    refine ⟨min δ₁ δ_P, r₁, g₁, lt_min hδ₁ hδ_P, hr₁, hg0, hgc, fun ε hε ↦ ?_,
      fun ε hε hε0 ρ hρ hQ ↦ ?_⟩
    · have hε1 : ε ∈ Ioo (-δ₁) δ₁ := ⟨by linarith [hε.1, min_le_left δ₁ δ_P],
        by linarith [hε.2, min_le_left δ₁ δ_P]⟩
      have hεP : ε ∈ Ioo (-δ_P) δ_P := ⟨by linarith [hε.1, min_le_right δ₁ δ_P],
        by linarith [hε.2, min_le_right δ₁ δ_P]⟩
      obtain ⟨hg_r, hg_P⟩ := hgs ε hε1
      refine ⟨hg_r, ?_⟩
      by_cases hε0 : ε = 0
      · exact Or.inl hε0
      · exact Or.inr (isolatedLimitCycle_of_local_poincare hr₁_le hεP hcap hg_r hg_P
          (hgu ε hε1 hε0))
    · have hε1 : ε ∈ Ioo (-δ₁) δ₁ := ⟨by linarith [hε.1, min_le_left δ₁ δ_P],
        by linarith [hε.2, min_le_left δ₁ δ_P]⟩
      have hεP : ε ∈ ball (0 : ℝ) δ_P := by
        rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [hε.1, min_le_right δ₁ δ_P], by linarith [hε.2, min_le_right δ₁ δ_P]⟩
      rcases hQ with rfl | ⟨hiso, -⟩
      · exact absurd rfl hε0
      · rw [isPiecewiseIsolatedLimitCycle_iff] at hiso
        obtain ⟨⟨z, hz_orb, hz0⟩, -⟩ := hiso
        have hPρ := (hcap ρ (ball_subset_ball hr₁_le hρ) ε hεP).2.2.2.2.2.2.2.mp
          ⟨z, hz_orb, hz0⟩
        exact hgu ε hε1 hε0 ρ hρ hPρ
  obtain ⟨δ, r, g, hδ, hr, -, hdisj, hg0c, hgs, -⟩ :=
    combine_fin_isolated_curves hρ₀_inj one_pos hsingle
  refine ⟨min δ ε₀, r, g, lt_min hδ hε₀, min_le_right _ _, hr, hdisj, hg0c,
    fun ε hε hε0 i ↦ ?_⟩
  have hεd : ε ∈ Ioo (-δ) δ := ⟨by linarith [hε.1, min_le_left δ ε₀],
    by linarith [hε.2, min_le_left δ ε₀]⟩
  obtain ⟨hg_r, hQ⟩ := hgs i ε hεd
  exact ⟨hg_r, hQ.resolve_left hε0⟩

/-- **Second-order two-zone Melnikov limit-cycle bifurcation theorem**: when
`ODE.piecewiseMelnikovM1` vanishes on a neighborhood of each of `k` distinct simple zeros
`ρ₀ : Fin k → ℝ` of `ODE.piecewiseMelnikovM2` along unperturbed closed orbits in `Ω`, those zeros
bifurcate into `k` pairwise distinct continuous branches `g i ε → ρ₀ i` of isolated two-zone
limit cycles for small `ε ≠ 0`. -/
theorem exists_piecewise_limit_cycles_of_simple_M2_zeros
    {t₁ T ε₀ : ℝ} {Ω : Set ℝ}
    (ht₁ : 0 < t₁) (ht₁T : t₁ ≤ T) (hε₀ : 0 < ε₀) (hΩ : IsOpen Ω)
    {f₀ : ℝ → ℝ} {F₁Plus F₁Minus F₂Plus F₂Minus : ℝ → ℝ → ℝ}
    (hf₀ : ContinuousOn f₀ (Icc 0 T))
    (hF₁P_sm : ∀ t ∈ Icc 0 t₁, ContDiffOn ℝ (3 : ℕ) (F₁Plus t) Ω)
    (hF₁P_cont : ∀ j ≤ 3,
      ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv j (F₁Plus q.1) q.2) (Icc 0 t₁ ×ˢ Ω))
    (hF₁M_sm : ∀ t ∈ Icc t₁ T, ContDiffOn ℝ (3 : ℕ) (F₁Minus t) Ω)
    (hF₁M_cont : ∀ j ≤ 3,
      ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv j (F₁Minus q.1) q.2) (Icc t₁ T ×ˢ Ω))
    (hF₂P_sm : ∀ t ∈ Icc 0 t₁, ContDiffOn ℝ (3 : ℕ) (F₂Plus t) Ω)
    (hF₂P_cont : ∀ j ≤ 3,
      ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv j (F₂Plus q.1) q.2) (Icc 0 t₁ ×ˢ Ω))
    (hF₂M_sm : ∀ t ∈ Icc t₁ T, ContDiffOn ℝ (3 : ℕ) (F₂Minus t) Ω)
    (hF₂M_cont : ∀ j ≤ 3,
      ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv j (F₂Minus q.1) q.2) (Icc t₁ T ×ˢ Ω))
    {x₀ : ℝ → ℝ → ℝ} (hx₀_init : ∀ ρ, x₀ ρ 0 = ρ)
    (hx₀_sol : ∀ ρ, IsNonautODESolOn (fun t _ ↦ f₀ t) (x₀ ρ) (Icc 0 T))
    {k : ℕ} {ρ₀ : Fin k → ℝ} (hρ₀_inj : Function.Injective ρ₀)
    (hx₀_mem : ∀ i, ∀ t ∈ Icc 0 T, x₀ (ρ₀ i) t ∈ Ω) (hx₀_per : ∀ i, x₀ (ρ₀ i) T = ρ₀ i)
    (hM1_zero : ∃ r₀ > 0, ∀ i, ∀ ρ ∈ ball (ρ₀ i) r₀,
      piecewiseMelnikovM1 t₁ T F₁Plus F₁Minus x₀ ρ = 0)
    (hM2_zero : ∀ i, piecewiseMelnikovM2 t₁ T F₁Plus F₁Minus F₂Plus F₂Minus x₀ (ρ₀ i) = 0)
    (hM2_deriv : ∀ i,
      deriv (piecewiseMelnikovM2 t₁ T F₁Plus F₁Minus F₂Plus F₂Minus x₀) (ρ₀ i) ≠ 0) :
    let fPlus : ℝ → ℝ → ℝ → ℝ := fun t z ε ↦ f₀ t + ε * F₁Plus t z + ε ^ 2 * F₂Plus t z
    let fMinus : ℝ → ℝ → ℝ → ℝ := fun t z ε ↦ f₀ t + ε * F₁Minus t z + ε ^ 2 * F₂Minus t z
    ∃ (δ r : ℝ) (g : Fin k → ℝ → ℝ),
      0 < δ ∧ δ ≤ ε₀ ∧ 0 < r ∧
      Pairwise (fun i j ↦ Disjoint (ball (ρ₀ i) r) (ball (ρ₀ j) r)) ∧
      (∀ i, g i 0 = ρ₀ i ∧ ContinuousAt (g i) 0) ∧
      ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
        ∀ i, g i ε ∈ ball (ρ₀ i) r ∧
          IsPiecewiseIsolatedLimitCycle t₁ T
            (fun t z ↦ fPlus t z ε) (fun t z ↦ fMinus t z ε) (g i ε) ∧
          (∃ y, IsPiecewisePeriodicClosedOrbit t₁ T
            (fun t z ↦ fPlus t z ε) (fun t z ↦ fMinus t z ε) y ∧
            y 0 = g i ε ∧ ∀ t ∈ Icc 0 T, y t ∈ Ω) := by
  intro fPlus fMinus
  obtain ⟨r₀, hr₀, hM1_loc⟩ := hM1_zero
  let Q_cyc : Fin k → ℝ → ℝ → Prop := fun i ρ ε ↦
    ε = 0 ∨ (IsPiecewiseIsolatedLimitCycle t₁ T (fun t z ↦ fPlus t z ε)
      (fun t z ↦ fMinus t z ε) ρ ∧
      ∃ y, IsPiecewisePeriodicClosedOrbit t₁ T (fun t z ↦ fPlus t z ε)
        (fun t z ↦ fMinus t z ε) y ∧ y 0 = ρ ∧ ∀ t ∈ Icc 0 T, y t ∈ Ω)
  have hsingle : ∀ i, ∃ (δ₁ r₁ : ℝ) (g₁ : ℝ → ℝ),
      0 < δ₁ ∧ 0 < r₁ ∧ g₁ 0 = ρ₀ i ∧ ContinuousAt g₁ 0 ∧
      (∀ ε ∈ Ioo (-δ₁) δ₁, g₁ ε ∈ ball (ρ₀ i) r₁ ∧ Q_cyc i (g₁ ε) ε) ∧
      (∀ ε ∈ Ioo (-δ₁) δ₁, ε ≠ 0 → ∀ ρ ∈ ball (ρ₀ i) r₁, Q_cyc i ρ ε → ρ = g₁ ε) := by
    intro i
    obtain ⟨P, y, δ_P, hδ_P, hP_sm, hcap, hexp⟩ := twoZonePoincare_melnikov_expansion_poly ht₁
      ht₁T hε₀ hΩ hf₀ hF₁P_sm hF₁P_cont hF₁M_sm hF₁M_cont hF₂P_sm hF₂P_cont hF₂M_sm hF₂M_cont
      hx₀_init hx₀_sol (hx₀_mem i) (hx₀_per i)
    let δ' := min δ_P r₀
    have hδ' : 0 < δ' := lt_min hδ_P hr₀
    obtain ⟨δ₁, r₁, g₁, hδ₁, hr₁, hr₁_le, hg0, hgc, hgs, hgu⟩ :=
      exists_isolated_zero_curve_order2 hδ' hP_sm
        (fun ρ hρ ↦ (hexp ρ (ball_subset_ball (min_le_left _ _) hρ)).1)
        (fun ρ hρ ↦ by
          rw [(hexp ρ (ball_subset_ball (min_le_left _ _) hρ)).2.1]
          exact hM1_loc i ρ (ball_subset_ball (min_le_right _ _) hρ))
        (fun ρ hρ ↦ (hexp ρ (ball_subset_ball (min_le_left _ _) hρ)).2.2)
        (hM2_zero i) (hM2_deriv i)
    have hr₁_P : r₁ ≤ δ_P := hr₁_le.trans (min_le_left _ _)
    refine ⟨min δ₁ δ_P, r₁, g₁, lt_min hδ₁ hδ_P, hr₁, hg0, hgc, fun ε hε ↦ ?_,
      fun ε hε hε0 ρ hρ hQ ↦ ?_⟩
    · have hε1 : ε ∈ Ioo (-δ₁) δ₁ := ⟨by linarith [hε.1, min_le_left δ₁ δ_P],
        by linarith [hε.2, min_le_left δ₁ δ_P]⟩
      have hεP : ε ∈ Ioo (-δ_P) δ_P := ⟨by linarith [hε.1, min_le_right δ₁ δ_P],
        by linarith [hε.2, min_le_right δ₁ δ_P]⟩
      obtain ⟨hg_r, hg_P⟩ := hgs ε hε1
      refine ⟨hg_r, ?_⟩
      by_cases hε0 : ε = 0
      · exact Or.inl hε0
      · exact Or.inr (isolatedLimitCycle_of_local_poincare hr₁_P hεP hcap hg_r hg_P
          (hgu ε hε1 hε0))
    · have hε1 : ε ∈ Ioo (-δ₁) δ₁ := ⟨by linarith [hε.1, min_le_left δ₁ δ_P],
        by linarith [hε.2, min_le_left δ₁ δ_P]⟩
      have hεP : ε ∈ ball (0 : ℝ) δ_P := by
        rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [hε.1, min_le_right δ₁ δ_P], by linarith [hε.2, min_le_right δ₁ δ_P]⟩
      rcases hQ with rfl | ⟨hiso, -⟩
      · exact absurd rfl hε0
      · rw [isPiecewiseIsolatedLimitCycle_iff] at hiso
        obtain ⟨⟨z, hz_orb, hz0⟩, -⟩ := hiso
        have hPρ := (hcap ρ (ball_subset_ball hr₁_P hρ) ε hεP).2.2.2.2.2.2.2.mp
          ⟨z, hz_orb, hz0⟩
        exact hgu ε hε1 hε0 ρ hρ hPρ
  obtain ⟨δ, r, g, hδ, hr, -, hdisj, hg0c, hgs, -⟩ :=
    combine_fin_isolated_curves hρ₀_inj one_pos hsingle
  refine ⟨min δ ε₀, r, g, lt_min hδ hε₀, min_le_right _ _, hr, hdisj, hg0c,
    fun ε hε hε0 i ↦ ?_⟩
  have hεd : ε ∈ Ioo (-δ) δ := ⟨by linarith [hε.1, min_le_left δ ε₀],
    by linarith [hε.2, min_le_left δ ε₀]⟩
  obtain ⟨hg_r, hQ⟩ := hgs i ε hεd
  exact ⟨hg_r, hQ.resolve_left hε0⟩

end LimitCycleBifurcation

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma iteratedDeriv_sub_const_eq (c : ℝ) :
    ∀ j : ℕ, (fun y : ℝ ↦ iteratedDeriv j (fun z ↦ z - c) y) =
      if j = 0 then (fun y ↦ y - c) else if j = 1 then (fun _ ↦ 1) else (fun _ ↦ 0) := by
  intro j
  cases j with
  | zero => ext y; simp
  | succ k =>
    cases k with
    | zero => ext y; simp [iteratedDeriv_one]
    | succ m =>
      ext y
      have hd : iteratedDeriv (m + 1) (fun z : ℝ ↦ z - c) =
          if m = 0 then (fun _ ↦ (1 : ℝ)) else (fun _ ↦ 0) := by
        cases m with
        | zero => ext z; simp [iteratedDeriv_one]
        | succ r =>
          induction r with
          | zero =>
            ext z; rw [iteratedDeriv_succ, iteratedDeriv_one]
            simp [show deriv (fun _ : ℝ ↦ (1 : ℝ)) = 0 from funext fun _ ↦ deriv_const _ _]
          | succ s ih =>
            ext z; rw [iteratedDeriv_succ, ih]
            simp [deriv_const]
      rw [iteratedDeriv_succ, hd]
      cases m <;> simp [deriv_const]

/-- **Non-vacuity witness**: the forced two-zone scalar equation with `f₀(t) = 0`,
`F₁⁺(t, y) = y - 1` on `[0, π]`, and `F₁⁻(t, y) = y` on `[π, 2π]` has Melnikov integral
`M₁(ρ) = π (2ρ - 1)`, which admits a simple zero at `ρ₀ = 1 / 2` and therefore bifurcates to a
continuous curve of isolated two-zone `2π`-periodic limit cycles for all sufficiently small
`ε ≠ 0`. -/
theorem exists_forced_twoZone_limit_cycle_witness :
    let F₁Plus : ℝ → ℝ → ℝ := fun _ y ↦ y - 1
    let F₁Minus : ℝ → ℝ → ℝ := fun _ y ↦ y
    ∃ (δ : ℝ) (g : ℝ → ℝ), 0 < δ ∧ g 0 = (1 / 2 : ℝ) ∧ ContinuousAt g 0 ∧
      ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
        IsPiecewiseIsolatedLimitCycle π (2 * π)
          (fun t z ↦ ε * F₁Plus t z) (fun t z ↦ ε * F₁Minus t z) (g ε) := by
  intro F₁Plus F₁Minus
  have hPi : (0 : ℝ) < π := Real.pi_pos
  have hPi2 : π ≤ 2 * π := by linarith
  have hF1P_sm : ∀ t ∈ Icc (0 : ℝ) π, ContDiffOn ℝ (3 : ℕ) (F₁Plus t) univ :=
    fun _ _ ↦ (contDiff_id.sub contDiff_const).contDiffOn
  have hF1M_sm : ∀ t ∈ Icc π (2 * π), ContDiffOn ℝ (3 : ℕ) (F₁Minus t) univ :=
    fun _ _ ↦ contDiff_id.contDiffOn
  have hlin_cont (c a b : ℝ) (j : ℕ) : ContinuousOn
      (fun q : ℝ × ℝ ↦ iteratedDeriv j (fun z ↦ z - c) q.2) (Icc a b ×ˢ univ) := by
    have he : (fun q : ℝ × ℝ ↦ iteratedDeriv j (fun z ↦ z - c) q.2) =
        fun q : ℝ × ℝ ↦ if j = 0 then q.2 - c else if j = 1 then (1 : ℝ) else 0 := by
      ext q
      have h := congrFun (iteratedDeriv_sub_const_eq c j) q.2
      split_ifs at h ⊢ <;> exact h
    rw [he]
    split_ifs <;> fun_prop
  have h0_it : ∀ (a b : ℝ) j, j ≤ 3 → ContinuousOn
      (fun q : ℝ × ℝ ↦ iteratedDeriv j (fun _ : ℝ ↦ (0 : ℝ)) q.2) (Icc a b ×ˢ univ) := by
    have hzero : ∀ m : ℕ, iteratedDeriv m (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => ext x; rw [iteratedDeriv_succ, ih]; simp
    intro a b j _
    simpa [hzero j] using (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : ℝ)) _)
  have hM1_eq : ∀ ρ : ℝ,
      piecewiseMelnikovM1 π (2 * π) F₁Plus F₁Minus (fun r _ ↦ r) ρ = π * (2 * ρ - 1) := by
    intro ρ
    rw [piecewiseMelnikovM1_apply, intervalIntegral.integral_const, intervalIntegral.integral_const,
      sub_zero, show (2 * π - π : ℝ) = π by ring]
    simp only [smul_eq_mul]; ring
  have hM1_0 : piecewiseMelnikovM1 π (2 * π) F₁Plus F₁Minus (fun r _ ↦ r) (1 / 2) = 0 := by
    rw [hM1_eq]; ring
  have hM1_d : deriv (piecewiseMelnikovM1 π (2 * π) F₁Plus F₁Minus (fun r _ ↦ r)) (1 / 2) ≠ 0 := by
    rw [show piecewiseMelnikovM1 π (2 * π) F₁Plus F₁Minus (fun r _ ↦ r) =
      fun ρ ↦ π * (2 * ρ - 1) from funext hM1_eq]
    have hd : HasDerivAt (fun ρ : ℝ ↦ π * (2 * ρ - 1)) (2 * π) (1 / 2) := by
      simpa [mul_comm] using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2 |>.sub_const 1).const_mul π
    rw [hd.deriv]; positivity
  obtain ⟨δ, _, g, hδ, -, -, -, hg0c, hres⟩ :=
    exists_piecewise_limit_cycles_of_simple_melnikov_zeros hPi hPi2 one_pos isOpen_univ
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) _)
      hF1P_sm (fun j _ ↦ hlin_cont 1 0 π j) hF1M_sm
      (fun j _ ↦ by simpa using hlin_cont 0 π (2 * π) j)
      (fun _ _ ↦ contDiffOn_const) (fun j hj ↦ h0_it 0 π j hj)
      (fun _ _ ↦ contDiffOn_const) (fun j hj ↦ h0_it π (2 * π) j hj)
      (fun _ ↦ rfl) (fun ρ t _ ↦ (hasDerivAt_const t ρ).hasDerivWithinAt)
      (ρ₀ := ![1 / 2]) (fun i j _ ↦ Fin.ext (by omega))
      (fun _ _ _ ↦ mem_univ _) (fun _ ↦ rfl)
      (fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact hM1_0)
      (fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact hM1_d)
  refine ⟨δ, g 0, hδ, (hg0c 0).1, (hg0c 0).2, fun ε hε hε0 ↦ ?_⟩
  simpa using (hres ε hε hε0 0).2.1

/-- **Sharpness / non-existence witness**: the two-zone constant-drift equation with `x' = 1` on
`[0, t₁]` and `x' = 1` on `[t₁, T]` (`0 < t₁ ≤ T`) admits no piecewise periodic closed orbit. -/
theorem not_exists_closedOrbit_constDrift_witness {t₁ T : ℝ} (ht₁ : 0 < t₁) (ht₁T : t₁ ≤ T) :
    ¬ ∃ x : ℝ → ℝ, IsPiecewisePeriodicClosedOrbit t₁ T (fun _ _ ↦ 1) (fun _ _ ↦ 1) x := by
  rintro ⟨x, hx⟩
  rw [isPiecewisePeriodicClosedOrbit_iff] at hx
  rcases hx with ⟨hx_sol, hx_per⟩
  have h1 : x t₁ - x 0 = t₁ := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁.le
      (hx_sol.continuousOn.mono (Icc_subset_Icc_right ht₁T))
      (fun s hs ↦ hx_sol.hasDerivAt_left hs) intervalIntegrable_const
    simpa using hi.symm
  have h2 : x T - x t₁ = T - t₁ := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁T
      (hx_sol.continuousOn.mono (Icc_subset_Icc_left ht₁.le))
      (fun s hs ↦ hx_sol.hasDerivAt_right hs) intervalIntegrable_const
    simpa using hi.symm
  linarith

end Witnesses

end ODE
