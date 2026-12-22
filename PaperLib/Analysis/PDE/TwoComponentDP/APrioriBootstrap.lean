/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.TwoComponentDP.HelmholtzResolvent

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Component Degasperis–Procesi System: Lagrangian Flow and A Priori Bootstrap

Lagrangian characteristic flow on `[0, T]` (`0 ≤ T`), transport differentiation and Duhamel
representation along characteristics for Sobolev functions on `ℝ`, Riccati integral bootstrap on
compact intervals `[0, T]` (`0 ≤ T ≤ 1`), and uniform `W^{1,∞} × L^∞` a priori estimates on
`[0, T]` and `[0, T)` for nonlocal hyperbolic-form solutions of the two-component
Degasperis–Procesi system, proved under standard Lean axioms.

## Main declarations

* `hasDerivWithinAt_comp_flow_Icc`, `continuousOn_wkpEval1D_uncurry_Icc`,
  `abs_wkpEval1D_sub_le`, `exists_uniform_lip_wkpEval1D_Icc`: chain rule and Sobolev bounds.
* `lagrangianFlowOn`, `lagrangianFlowOn_zero`, `continuousOn_lagrangianFlowOn`,
  `hasDerivWithinAt_lagrangianFlowOn`, `lagrangianFlowOnEquiv`, `lagrangianFlowOnEquiv_apply`,
  `iSup_norm_comp_lagrangianFlowOn`: Lagrangian flow-map on `[0, T]` and `L^∞` invariance.
* `hasDerivWithinAt_wkpEval1D_comp_flow_Icc`, `wkpEval1D_comp_lagrangianFlowOn_eq_integral`:
  transport differentiation and Duhamel formula along `lagrangianFlowOn`.
* `riccati_bootstrap_on_Icc`, `apriori_w1Infty_add_linfty_le_Icc`,
  `apriori_w1Infty_add_linfty_le_Ico`, `apriori_u_linfty_le_of_u0_zero_Icc`: Riccati bootstrap
  and uniform `W^{1,∞} × L^∞` / quadratic `L^∞` a priori estimates.

## References

* Jinlu Li, Min Li, Weipeng Zhu, *Ill-posedness for the two component Degasperis-Procesi
  equation in critical Besov space*, arXiv:2204.14151 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PDE.TwoComponentDP

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Topology

/-! ### 1. Two-Variable Chain Rule, Sobolev Flow Properties, and Duhamel Formula on `[0, T]` -/

/-- Two-variable chain rule along a curve `γ` on `[0, T]`: if `γ` has derivative `v_γ` within
`[0, T]` at `t`, `τ ↦ Φ τ (γ t)` has derivative `Φ_t` within `[0, T]` at `t`, and `Φ τ` has
spatial derivative `Φ_x τ` jointly continuous on `[0, T] × ℝ`, then
`d/dt [Φ(t, γ(t))] = Φ_t + v_γ • Φ_x(t, γ(t))` within `[0, T]`. -/
theorem hasDerivWithinAt_comp_flow_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} {Φ Φ_x : ℝ → ℝ → E} {γ : ℝ → ℝ} {t v_γ : ℝ} {Φ_t : E}
    (ht : t ∈ Icc (0 : ℝ) T)
    (hγ : HasDerivWithinAt γ v_γ (Icc 0 T) t)
    (hΦ_t : HasDerivWithinAt (fun τ ↦ Φ τ (γ t)) Φ_t (Icc 0 T) t)
    (hΦ_x : ∀ τ ∈ Icc (0 : ℝ) T, ∀ y : ℝ, HasDerivAt (Φ τ) (Φ_x τ y) y)
    (hΦ_x_cont : ContinuousOn (Function.uncurry Φ_x) (Icc (0 : ℝ) T ×ˢ univ)) :
    HasDerivWithinAt (fun τ ↦ Φ τ (γ τ)) (Φ_t + v_γ • Φ_x t (γ t)) (Icc 0 T) t := by
  have hdiff : HasDerivWithinAt (fun τ ↦ Φ τ (γ τ) - Φ τ (γ t)) (v_γ • Φ_x t (γ t))
      (Icc 0 T) t := by
    have hlin : HasDerivWithinAt (fun τ ↦ (γ τ - γ t) • Φ_x t (γ t)) (v_γ • Φ_x t (γ t))
        (Icc 0 T) t := by simpa using ((hγ.sub_const (γ t)).smul_const (Φ_x t (γ t)))
    have hrem : HasDerivWithinAt
        (fun τ ↦ Φ τ (γ τ) - Φ τ (γ t) - (γ τ - γ t) • Φ_x t (γ t)) 0 (Icc 0 T) t := by
      rw [hasDerivWithinAt_iff_isLittleO]
      simp only [sub_self, zero_smul, sub_zero, smul_zero, Asymptotics.isLittleO_iff]
      intro c hc
      have hc' : 0 < c / (|v_γ| + 1) := div_pos hc (by positivity)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1
        (hΦ_x_cont (t, γ t) ⟨ht, mem_univ _⟩) (c / (|v_γ| + 1)) hc'
      have hγ_small : ∀ᶠ τ in 𝓝[Icc 0 T] t, |γ τ - γ t| < δ := by
        obtain ⟨r, hr_pos, hr⟩ := Metric.continuousWithinAt_iff.1 hγ.continuousWithinAt δ hδ_pos
        filter_upwards [inter_mem_nhdsWithin (Icc 0 T) (Metric.ball_mem_nhds t hr_pos)] with τ hτ
        simpa [Real.dist_eq] using hr hτ.1 hτ.2
      have hγ_lip : ∀ᶠ τ in 𝓝[Icc 0 T] t, |γ τ - γ t| ≤ (|v_γ| + 1) * |τ - t| := by
        have hγ_o := Asymptotics.isLittleO_iff.1 (hasDerivWithinAt_iff_isLittleO.1 hγ)
        filter_upwards [hγ_o (show (0 : ℝ) < 1 by norm_num)] with (τ : ℝ) hτ
        rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, smul_eq_mul] at hτ
        have htri : |γ τ - γ t| ≤ |γ τ - γ t - (τ - t) * v_γ| + |(τ - t) * v_γ| := by
          simpa [sub_add_cancel] using abs_add_le (γ τ - γ t - (τ - t) * v_γ) ((τ - t) * v_γ)
        rw [abs_mul] at htri; nlinarith [abs_nonneg (τ - t)]
      have hτ_near : ∀ᶠ τ in 𝓝[Icc 0 T] t, |τ - t| < δ := by
        filter_upwards [inter_mem_nhdsWithin (Icc 0 T) (Metric.ball_mem_nhds t hδ_pos)] with τ hτ
        simpa [Real.dist_eq] using hτ.2
      filter_upwards [self_mem_nhdsWithin, hτ_near, hγ_small, hγ_lip] with τ hτ hτδ hγδ hlip
      have hΦx_slice : ContinuousOn (fun s ↦ Φ_x τ s) (uIcc (γ t) (γ τ)) :=
        hΦ_x_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun s _ ↦ ⟨hτ, mem_univ s⟩)
      have hint_ftc : Φ τ (γ τ) - Φ τ (γ t) = ∫ s in (γ t)..(γ τ), Φ_x τ s :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hΦ_x τ hτ s)
          hΦx_slice.intervalIntegrable).symm
      have hconst : (γ τ - γ t) • Φ_x t (γ t) = ∫ _s in (γ t)..(γ τ), Φ_x t (γ t) := by
        rw [intervalIntegral.integral_const]
      rw [show Φ τ (γ τ) - Φ τ (γ t) - (γ τ - γ t) • Φ_x t (γ t) =
          ∫ s in (γ t)..(γ τ), (Φ_x τ s - Φ_x t (γ t)) by
        rw [hint_ftc, hconst, ← intervalIntegral.integral_sub hΦx_slice.intervalIntegrable
          intervalIntegrable_const]]
      have hbd : ∀ s ∈ uIoc (γ t) (γ τ), ‖Φ_x τ s - Φ_x t (γ t)‖ ≤ c / (|v_γ| + 1) := by
        intro s hs
        have hs' := uIoc_subset_uIcc hs
        have hs_dist : |s - γ t| < δ := by
          rcases le_total (γ t) (γ τ) with hle | hle
          · rw [uIcc_of_le hle] at hs'; rw [abs_of_nonneg (sub_nonneg.2 hs'.1)]
            exact (sub_le_sub_right hs'.2 (γ t)).trans_lt ((le_abs_self _).trans_lt hγδ)
          · rw [uIcc_of_ge hle] at hs'; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs'.2)]
            exact (sub_le_sub_left hs'.1 (γ t)).trans_lt
              ((le_abs_self _).trans_lt (by simpa [abs_sub_comm] using hγδ))
        have hpair : dist (τ, s) (t, γ t) < δ := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨by simpa [Real.dist_eq] using hτδ, by simpa [Real.dist_eq] using hs_dist⟩
        have hlt := hδ ⟨hτ, mem_univ s⟩ hpair
        simp only [Function.uncurry, dist_eq_norm] at hlt; exact hlt.le
      calc ‖∫ s in (γ t)..(γ τ), (Φ_x τ s - Φ_x t (γ t))‖
          ≤ c / (|v_γ| + 1) * |γ τ - γ t| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbd
        _ ≤ c / (|v_γ| + 1) * ((|v_γ| + 1) * |τ - t|) := mul_le_mul_of_nonneg_left hlip hc'.le
        _ = c * ‖τ - t‖ := by
            rw [Real.norm_eq_abs]; field_simp [show |v_γ| + 1 ≠ 0 by positivity]
    have hsum := hrem.add hlin; rw [zero_add] at hsum
    exact hsum.congr (fun τ _ ↦ by dsimp only [Pi.add_apply]; abel)
      (by dsimp only [Pi.add_apply]; abel)
  exact (hΦ_t.add hdiff).congr (fun τ _ ↦ by dsimp only [Pi.add_apply]; abel)
    (by dsimp only [Pi.add_apply]; abel)

/-- Joint continuity of `(t, x) ↦ TauCeti.wkpEval1D k hk (v t) x` on `[0, T] × ℝ` for any
`v ∈ C([0, T]; H^k(ℝ))` (`1 ≤ k`). -/
theorem continuousOn_wkpEval1D_uncurry_Icc {T : ℝ} {k : ℕ} (hk : 1 ≤ k) {v : ℝ → RealHk k}
    (hv : ContinuousOn v (Icc 0 T)) :
    ContinuousOn (Function.uncurry fun t x ↦ TauCeti.wkpEval1D k hk (v t) x)
      (Icc (0 : ℝ) T ×ˢ univ) := by
  intro ⟨t, x⟩ ⟨ht, _⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.1 (hv t ht) (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.1
    (TauCeti.wkpEval1D k hk (v t)).continuous.continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun ⟨τ, y⟩ ⟨hτ, _⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have h1 : |TauCeti.wkpEval1D k hk (v τ) y - TauCeti.wkpEval1D k hk (v t) y| < ε / 2 := by
    rw [show TauCeti.wkpEval1D k hk (v τ) y - TauCeti.wkpEval1D k hk (v t) y =
        TauCeti.wkpEval1D k hk (v τ - v t) y by rw [map_sub]; rfl]
    calc |TauCeti.wkpEval1D k hk (v τ - v t) y|
        ≤ lInftyNormHk hk (v τ - v t) := abs_wkpEval1D_le_lInftyNormHk hk _ y
      _ ≤ ‖v τ - v t‖ := lInftyNormHk_le_norm hk _
      _ = dist (v τ) (v t) := (dist_eq_norm _ _).symm
      _ < ε / 2 := hδ₁ hτ (lt_of_lt_of_le hdist.1 (min_le_left _ _))
  have h2 : |TauCeti.wkpEval1D k hk (v t) y - TauCeti.wkpEval1D k hk (v t) x| < ε / 2 := by
    simpa [Real.dist_eq] using hδ₂ (lt_of_lt_of_le hdist.2 (min_le_right _ _))
  simp only [Function.uncurry, Real.dist_eq]
  calc |TauCeti.wkpEval1D k hk (v τ) y - TauCeti.wkpEval1D k hk (v t) x|
      ≤ |TauCeti.wkpEval1D k hk (v τ) y - TauCeti.wkpEval1D k hk (v t) y| +
        |TauCeti.wkpEval1D k hk (v t) y - TauCeti.wkpEval1D k hk (v t) x| := by
        simpa [sub_add_sub_cancel] using abs_add_le
          (TauCeti.wkpEval1D k hk (v τ) y - TauCeti.wkpEval1D k hk (v t) y)
          (TauCeti.wkpEval1D k hk (v t) y - TauCeti.wkpEval1D k hk (v t) x)
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Global spatial Lipschitz bound for `TauCeti.wkpEval1D (k + 1) _ u` with constant
`lInftyNormHk hk (TauCeti.wkpDeriv1D k u)`. -/
theorem abs_wkpEval1D_sub_le {k : ℕ} (hk : 1 ≤ k) (u : RealHk (k + 1)) (x y : ℝ) :
    |TauCeti.wkpEval1D (k + 1) (by omega) u x - TauCeti.wkpEval1D (k + 1) (by omega) u y| ≤
      lInftyNormHk hk (TauCeti.wkpDeriv1D k u) * |x - y| := by
  have hlip : ∀ z ∈ (Set.univ : Set ℝ),
      ‖deriv (TauCeti.wkpEval1D (k + 1) (by omega) u) z‖ ≤
        lInftyNormHk hk (TauCeti.wkpDeriv1D k u) := fun z _ ↦ by
    rw [(TauCeti.hasDerivAt_wkpEval1D k hk u z).deriv, Real.norm_eq_abs]
    exact abs_wkpEval1D_le_lInftyNormHk hk (TauCeti.wkpDeriv1D k u) z
  have h1 := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (TauCeti.hasDerivAt_wkpEval1D k hk u z).differentiableAt) hlip convex_univ
    (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs] using h1

/-- Uniform spatial Lipschitz constant on `[0, T]` for `u ∈ C([0, T]; H³(ℝ))`. -/
theorem exists_uniform_lip_wkpEval1D_Icc {T : ℝ} {u : ℝ → RealHk 3}
    (hu : ContinuousOn u (Icc 0 T)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : ℝ,
      ‖TauCeti.wkpEval1D 3 (by omega) (u t) x - TauCeti.wkpEval1D 3 (by omega) (u t) y‖ ≤
        K * ‖x - y‖ := by
  have hcont : ContinuousOn (fun t ↦ lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (u t)))
      (Icc 0 T) :=
    ((continuous_lInftyNormHk (by omega)).comp (TauCeti.wkpDeriv1D 2).continuous).comp_continuousOn
      hu
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun t ht x y ↦ ?_⟩
  have hle : lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (u t)) ≤ max M 0 := by
    have h1 := hM t ht
    rw [Real.norm_of_nonneg (lInftyNormHk_nonneg _ _)] at h1
    exact h1.trans (le_max_left _ _)
  simp only [Real.norm_eq_abs]
  exact (abs_wkpEval1D_sub_le (by omega) (u t) x y).trans
    (mul_le_mul_of_nonneg_right hle (abs_nonneg _))

/-- Lagrangian flow-map associated to `u : ℝ → RealHk 3` on `[0, T]`:
`d/dt ψ(t, x) = u(t, ψ(t, x))`, `ψ(0, x) = x`. -/
def lagrangianFlowOn (T : ℝ) (u : ℝ → RealHk 3) (t x : ℝ) : ℝ :=
  ODE.nonautFlow (fun τ y ↦ TauCeti.wkpEval1D 3 (by omega) (u τ) y) 0 T 0 x t

/-- Initial condition `ψ(0, x) = x` for the Lagrangian flow-map on `[0, T]` (`0 ≤ T`). -/
theorem lagrangianFlowOn_zero {T : ℝ} (hT : 0 ≤ T) (u : ℝ → RealHk 3) (x : ℝ) :
    lagrangianFlowOn T u 0 x = x :=
  ODE.nonautFlow_init _ ⟨le_rfl, hT⟩ x

/-- Continuity in time of `t ↦ lagrangianFlowOn T u t x` on `[0, T]` (`0 ≤ T`). -/
theorem continuousOn_lagrangianFlowOn {T : ℝ} (hT : 0 ≤ T) {u : ℝ → RealHk 3}
    (hu : ContinuousOn u (Icc 0 T)) (x : ℝ) :
    ContinuousOn (fun t ↦ lagrangianFlowOn T u t x) (Icc 0 T) := by
  obtain ⟨K, _, hK⟩ := exists_uniform_lip_wkpEval1D_Icc hu
  exact ODE.continuousOn_nonautFlow ⟨le_rfl, hT⟩
    (continuousOn_wkpEval1D_uncurry_Icc (by omega) hu) hK x

/-- Within-interval time derivative of `lagrangianFlowOn T u · x` on `[0, T]` (`0 ≤ T`). -/
theorem hasDerivWithinAt_lagrangianFlowOn {T : ℝ} (hT : 0 ≤ T) {u : ℝ → RealHk 3}
    (hu : ContinuousOn u (Icc 0 T)) (x : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun τ ↦ lagrangianFlowOn T u τ x)
      (TauCeti.wkpEval1D 3 (by omega) (u t) (lagrangianFlowOn T u t x)) (Icc 0 T) t := by
  obtain ⟨K, _, hK⟩ := exists_uniform_lip_wkpEval1D_Icc hu
  exact ODE.hasDerivWithinAt_nonautFlow ⟨le_rfl, hT⟩
    (continuousOn_wkpEval1D_uncurry_Icc (by omega) hu) hK x ht

/-- For fixed `t ∈ [0, T]` (`0 ≤ T`), the Lagrangian flow-map `x ↦ ψ(t, x)` is a bijection
`ℝ ≃ ℝ`. -/
def lagrangianFlowOnEquiv {T : ℝ} (hT : 0 ≤ T) {u : ℝ → RealHk 3}
    (hu : ContinuousOn u (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : ℝ ≃ ℝ where
  toFun x := lagrangianFlowOn T u t x
  invFun y := ODE.nonautFlow (fun τ z ↦ TauCeti.wkpEval1D 3 (by omega) (u τ) z) 0 T t y 0
  left_inv x := by
    obtain ⟨K, _, hK⟩ := exists_uniform_lip_wkpEval1D_Icc hu
    exact ODE.nonautFlow_inv ⟨le_rfl, hT⟩ ht
      (continuousOn_wkpEval1D_uncurry_Icc (by omega) hu) hK x
  right_inv y := by
    obtain ⟨K, _, hK⟩ := exists_uniform_lip_wkpEval1D_Icc hu
    exact ODE.nonautFlow_inv ht ⟨le_rfl, hT⟩
      (continuousOn_wkpEval1D_uncurry_Icc (by omega) hu) hK y

/-- Pointwise evaluation of `lagrangianFlowOnEquiv`. -/
@[simp] theorem lagrangianFlowOnEquiv_apply {T : ℝ} (hT : 0 ≤ T) {u : ℝ → RealHk 3}
    (hu : ContinuousOn u (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : ℝ) :
    lagrangianFlowOnEquiv hT hu ht x = lagrangianFlowOn T u t x := by rfl

/-- `L^∞` invariance under composition with the Lagrangian flow-map `ψ(t, ·)` on `[0, T]`. -/
theorem iSup_norm_comp_lagrangianFlowOn {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} (hT : 0 ≤ T) {u : ℝ → RealHk 3} (hu : ContinuousOn u (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (g : ℝ → E) :
    (⨆ x : ℝ, ‖g (lagrangianFlowOn T u t x)‖) = ⨆ y : ℝ, ‖g y‖ :=
  Equiv.iSup_comp (g := fun y ↦ ‖g y‖) (lagrangianFlowOnEquiv hT hu ht)

/-- Physical-space transport differentiation along `lagrangianFlowOn`: if
`v ∈ C([0, T]; H^{k+1}(ℝ))` (`1 ≤ k`) has derivative `v'` within `[0, T]` in `H^k(ℝ)`, then for
every `x : ℝ` and `t ∈ [0, T]`,
`d/dt [v(t, ψ(t, x))] = v'(t, ψ(t, x)) + u(t, ψ(t, x)) · (∂_x v)(t, ψ(t, x))`. -/
theorem hasDerivWithinAt_wkpEval1D_comp_flow_Icc {T : ℝ} (hT : 0 ≤ T) {k : ℕ} (hk : 1 ≤ k)
    {u : ℝ → RealHk 3} (hu : ContinuousOn u (Icc 0 T))
    {v : ℝ → RealHk (k + 1)} {v' : ℝ → RealHk k}
    (hv_c : ContinuousOn v (Icc 0 T))
    (hv_d : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun τ ↦ TauCeti.Wkp.lowerOrder k (v τ)) (v' t) (Icc 0 T) t)
    (x : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt
      (fun τ ↦ TauCeti.wkpEval1D (k + 1) (by omega) (v τ) (lagrangianFlowOn T u τ x))
      (TauCeti.wkpEval1D k hk (v' t) (lagrangianFlowOn T u t x) +
        TauCeti.wkpEval1D 3 (by omega) (u t) (lagrangianFlowOn T u t x) *
          TauCeti.wkpEval1D k hk (TauCeti.wkpDeriv1D k (v t)) (lagrangianFlowOn T u t x))
      (Icc 0 T) t := by
  let evalPt : RealHk k →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun w ↦ TauCeti.wkpEval1D k hk w (lagrangianFlowOn T u t x)
        map_add' := fun w₁ w₂ ↦ by rw [map_add]; rfl
        map_smul' := fun c w ↦ by rw [map_smul]; rfl }
      1 fun w ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, one_mul]
        exact (abs_wkpEval1D_le_lInftyNormHk hk w _).trans (lInftyNormHk_le_norm hk w)
  have hΦ_t : HasDerivWithinAt
      (fun τ ↦ TauCeti.wkpEval1D (k + 1) (by omega) (v τ) (lagrangianFlowOn T u t x))
      (TauCeti.wkpEval1D k hk (v' t) (lagrangianFlowOn T u t x)) (Icc 0 T) t := by
    have h1 := evalPt.hasFDerivAt.comp_hasDerivWithinAt t (hv_d t ht)
    have heq : (fun τ ↦ evalPt (TauCeti.Wkp.lowerOrder k (v τ))) =
        fun τ ↦ TauCeti.wkpEval1D (k + 1) (by omega) (v τ) (lagrangianFlowOn T u t x) := by
      funext τ
      change TauCeti.wkpEval1D k hk (TauCeti.Wkp.lowerOrder k (v τ))
          (lagrangianFlowOn T u t x) = _
      rw [TauCeti.wkpEval1D_lowerOrder k hk (v τ)]
    rw [Function.comp_def, heq] at h1
    exact h1
  have hΦ_x_cont : ContinuousOn
      (Function.uncurry fun τ y ↦ TauCeti.wkpEval1D k hk (TauCeti.wkpDeriv1D k (v τ)) y)
      (Icc (0 : ℝ) T ×ˢ univ) :=
    continuousOn_wkpEval1D_uncurry_Icc hk
      ((TauCeti.wkpDeriv1D k).continuous.comp_continuousOn hv_c)
  simpa only [smul_eq_mul] using hasDerivWithinAt_comp_flow_Icc ht
    (hasDerivWithinAt_lagrangianFlowOn hT hu x ht) hΦ_t
    (fun τ _ y ↦ TauCeti.hasDerivAt_wkpEval1D k hk (v τ) y) hΦ_x_cont

/-- Physical-space Duhamel formula along `lagrangianFlowOn`: if `v ∈ C([0, T]; H^{k+1}(ℝ))`
solves `∂_t v + u ∂_x v = P` in `H^k(ℝ)` on `[0, T]` with `P ∈ C([0, T]; H^k(ℝ))`, then
`v(t, ψ(t, x)) = v(0, x) + ∫ τ in 0..t, P(τ, ψ(τ, x))`. -/
theorem wkpEval1D_comp_lagrangianFlowOn_eq_integral {T : ℝ} (hT : 0 ≤ T) {k : ℕ} (hk : 1 ≤ k)
    {u : ℝ → RealHk 3} (hu : ContinuousOn u (Icc 0 T))
    {v : ℝ → RealHk (k + 1)} {v' P : ℝ → RealHk k}
    (hv_c : ContinuousOn v (Icc 0 T)) (hP_c : ContinuousOn P (Icc 0 T))
    (hv_d : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun τ ↦ TauCeti.Wkp.lowerOrder k (v τ)) (v' t) (Icc 0 T) t)
    (heq_pt : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : ℝ,
      TauCeti.wkpEval1D k hk (v' t) y +
        TauCeti.wkpEval1D 3 (by omega) (u t) y *
          TauCeti.wkpEval1D k hk (TauCeti.wkpDeriv1D k (v t)) y =
      TauCeti.wkpEval1D k hk (P t) y)
    (x : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    TauCeti.wkpEval1D (k + 1) (by omega) (v t) (lagrangianFlowOn T u t x) =
      TauCeti.wkpEval1D (k + 1) (by omega) (v 0) x +
        ∫ τ in (0 : ℝ)..t, TauCeti.wkpEval1D k hk (P τ) (lagrangianFlowOn T u τ x) := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hf_cont : ContinuousOn
      (fun τ ↦ TauCeti.wkpEval1D (k + 1) (by omega) (v τ) (lagrangianFlowOn T u τ x))
      (Icc 0 t) :=
    ((continuousOn_wkpEval1D_uncurry_Icc (by omega) hv_c).comp
      (continuousOn_id.prodMk (continuousOn_lagrangianFlowOn hT hu x))
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mono hsub
  have hg_cont : ContinuousOn
      (fun τ ↦ TauCeti.wkpEval1D k hk (P τ) (lagrangianFlowOn T u τ x)) (Icc 0 t) :=
    ((continuousOn_wkpEval1D_uncurry_Icc hk hP_c).comp
      (continuousOn_id.prodMk (continuousOn_lagrangianFlowOn hT hu x))
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mono hsub
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hf_cont
    (fun τ hτ ↦ by
      have hτT : τ ∈ Ioo (0 : ℝ) T := ⟨hτ.1, hτ.2.trans_le ht.2⟩
      have hd := (hasDerivWithinAt_wkpEval1D_comp_flow_Icc hT hk hu hv_c hv_d x
        (Ioo_subset_Icc_self hτT)).hasDerivAt (Icc_mem_nhds hτT.1 hτT.2)
      rwa [heq_pt τ (Ioo_subset_Icc_self hτT) (lagrangianFlowOn T u τ x)] at hd)
    (hg_cont.intervalIntegrable_of_Icc ht.1)
  rw [lagrangianFlowOn_zero hT] at hftc
  linarith

/-! ### 2. Transport `L^∞` Bounds, Riccati Bootstrap, and A Priori Estimates -/

private lemma lInftyNormHk_le_integral_of_transport_Icc {T : ℝ} (hT : 0 ≤ T) {k : ℕ} (hk : 1 ≤ k)
    {u : ℝ → RealHk 3} {v : ℝ → RealHk (k + 1)} {v' P : ℝ → RealHk k} {rhs : ℝ → ℝ}
    (hu_c : ContinuousOn u (Icc 0 T)) (hv_c : ContinuousOn v (Icc 0 T))
    (hP_c : ContinuousOn P (Icc 0 T))
    (hv_d : ∀ τ ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun s ↦ TauCeti.Wkp.lowerOrder k (v s)) (v' τ) (Icc 0 T) τ)
    (heq_pt : ∀ τ ∈ Icc (0 : ℝ) T, ∀ z : ℝ,
      TauCeti.wkpEval1D k hk (v' τ) z +
        TauCeti.wkpEval1D 3 (by omega) (u τ) z *
          TauCeti.wkpEval1D k hk (TauCeti.wkpDeriv1D k (v τ)) z =
      TauCeti.wkpEval1D k hk (P τ) z)
    (hrhs_c : ContinuousOn rhs (Icc 0 T)) (hrhs_nn : ∀ τ ∈ Icc (0 : ℝ) T, 0 ≤ rhs τ)
    (hP_bd : ∀ τ ∈ Icc (0 : ℝ) T, lInftyNormHk hk (P τ) ≤ rhs τ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    lInftyNormHk (by omega) (v t) ≤
      lInftyNormHk (by omega) (v 0) + ∫ τ in (0 : ℝ)..t, rhs τ := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hbound_nn : 0 ≤ lInftyNormHk (by omega) (v 0) + ∫ τ in (0 : ℝ)..t, rhs τ :=
    add_nonneg (lInftyNormHk_nonneg _ _)
      (intervalIntegral.integral_nonneg ht.1 fun τ hτ ↦ hrhs_nn τ (hsub hτ))
  rw [lInftyNormHk_le_iff (by omega) hbound_nn]
  intro y
  set x : ℝ := (lagrangianFlowOnEquiv hT hu_c ht).symm y
  have hxy : lagrangianFlowOn T u t x = y := by
    rw [← lagrangianFlowOnEquiv_apply hT hu_c ht]
    exact (lagrangianFlowOnEquiv hT hu_c ht).apply_symm_apply y
  have hduhamel :=
    wkpEval1D_comp_lagrangianFlowOn_eq_integral hT hk hu_c hv_c hP_c hv_d heq_pt x ht
  rw [hxy] at hduhamel
  have hP_comp_c : ContinuousOn
      (fun τ ↦ TauCeti.wkpEval1D k hk (P τ) (lagrangianFlowOn T u τ x)) (Icc 0 t) :=
    ((continuousOn_wkpEval1D_uncurry_Icc hk hP_c).comp
      (continuousOn_id.prodMk (continuousOn_lagrangianFlowOn hT hu_c x))
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mono hsub
  have hint_bd :
      |∫ τ in (0 : ℝ)..t, TauCeti.wkpEval1D k hk (P τ) (lagrangianFlowOn T u τ x)| ≤
        ∫ τ in (0 : ℝ)..t, rhs τ := by
    calc |∫ τ in (0 : ℝ)..t, TauCeti.wkpEval1D k hk (P τ) (lagrangianFlowOn T u τ x)|
        ≤ ∫ τ in (0 : ℝ)..t, |TauCeti.wkpEval1D k hk (P τ) (lagrangianFlowOn T u τ x)| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ τ in (0 : ℝ)..t, rhs τ :=
          intervalIntegral.integral_mono_on ht.1 (hP_comp_c.abs.intervalIntegrable_of_Icc ht.1)
            ((hrhs_c.mono hsub).intervalIntegrable_of_Icc ht.1) fun τ hτ ↦
            (abs_wkpEval1D_le_lInftyNormHk hk (P τ) _).trans (hP_bd τ (hsub hτ))
  rw [hduhamel]
  exact (abs_add_le _ _).trans (add_le_add (abs_wkpEval1D_le_lInftyNormHk (by omega) (v 0) x)
    hint_bd)

private lemma continuousOn_normU {T : ℝ} {u : ℝ → RealHk 3} (hu : ContinuousOn u (Icc 0 T)) :
    ContinuousOn (fun τ ↦ lInftyNormHk (by omega) (u τ)) (Icc 0 T) :=
  (continuous_lInftyNormHk (by omega)).comp_continuousOn hu

private lemma continuousOn_normUx {T : ℝ} {u : ℝ → RealHk 3} (hu : ContinuousOn u (Icc 0 T)) :
    ContinuousOn (fun τ ↦ lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (u τ))) (Icc 0 T) :=
  ((continuous_lInftyNormHk (by omega)).comp (TauCeti.wkpDeriv1D 2).continuous).comp_continuousOn hu

private lemma continuousOn_normRho {T : ℝ} {ρ : ℝ → RealHk 2} (hρ : ContinuousOn ρ (Icc 0 T)) :
    ContinuousOn (fun τ ↦ lInftyNormHk (by omega) (ρ τ)) (Icc 0 T) :=
  (continuous_lInftyNormHk (by omega)).comp_continuousOn hρ

private lemma lInftyNormHk_u_le_integral_Icc {T : ℝ} (hT : 0 ≤ T) {u₀ : RealHk 3} {ρ₀ : RealHk 2}
    {u : ℝ → RealHk 3} {ρ : ℝ → RealHk 2}
    (hsol : IsHamiltonianSolutionOn (Icc 0 T) u₀ ρ₀ u ρ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    lInftyNormHk (by omega) (u t) ≤ lInftyNormHk (by omega) u₀ +
      ∫ τ in (0 : ℝ)..t, ((3 / 2 : ℝ) * (lInftyNormHk (by omega) (u τ)) ^ 2 +
        (1 / 2 : ℝ) * (lInftyNormHk (by omega) (ρ τ)) ^ 2) := by
  rcases hsol with ⟨hu_c, hρ_c, hu0, _, hu_d, _⟩
  let P : ℝ → RealHk 2 := fun τ ↦
    TauCeti.Wkp.lowerOrder 2 (dpNonlinF (u τ)) + TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ τ))
  have hP_c : ContinuousOn P (Icc 0 T) := by
    have hfn : P = fun τ ↦ TauCeti.Wkp.lowerOrderL 2 (dpNonlinF (u τ)) +
        TauCeti.Wkp.lowerOrderL 2 (dpNonlinE (ρ τ)) := by
      funext τ; dsimp only [P]; rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply]
    rw [hfn]
    exact ((TauCeti.Wkp.lowerOrderL 2).continuous.comp_continuousOn
      (continuous_dpNonlinF.comp_continuousOn hu_c)).add
      ((TauCeti.Wkp.lowerOrderL 2).continuous.comp_continuousOn
        (continuous_dpNonlinE.comp_continuousOn hρ_c))
  simpa only [hu0] using lInftyNormHk_le_integral_of_transport_Icc hT (k := 2) (by omega)
    (rhs := fun τ ↦ (3 / 2 : ℝ) * (lInftyNormHk (by omega) (u τ)) ^ 2 +
      (1 / 2 : ℝ) * (lInftyNormHk (by omega) (ρ τ)) ^ 2) hu_c hu_c hP_c hu_d
    (fun τ _ z ↦ by
      dsimp only [P]
      rw [map_add, map_add, map_neg, _root_.add_apply, _root_.add_apply, _root_.neg_apply,
        wkpEval1D_wkpMulH2, TauCeti.wkpEval1D_lowerOrder, map_add, _root_.add_apply]; ring)
    ((continuousOn_const.mul ((continuousOn_normU hu_c).pow 2)).add
      (continuousOn_const.mul ((continuousOn_normRho hρ_c).pow 2)))
    (fun _ _ ↦ by positivity) (fun τ _ ↦ by
      dsimp only [P]
      calc lInftyNormHk (by omega) (TauCeti.Wkp.lowerOrder 2 (dpNonlinF (u τ)) +
              TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ τ)))
          ≤ lInftyNormHk (by omega) (TauCeti.Wkp.lowerOrder 2 (dpNonlinF (u τ))) +
              lInftyNormHk (by omega) (TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ τ))) :=
            lInftyNormHk_add_le _ _ _
        _ = lInftyNormHk (by omega) (dpNonlinF (u τ)) +
              lInftyNormHk (by omega) (dpNonlinE (ρ τ)) := by
            rw [lInftyNormHk_lowerOrder, lInftyNormHk_lowerOrder]
        _ ≤ (3 / 2 : ℝ) * (lInftyNormHk (by omega) (u τ)) ^ 2 +
              (1 / 2 : ℝ) * (lInftyNormHk (by omega) (ρ τ)) ^ 2 :=
            add_le_add (lInftyNormHk_dpNonlinF_le (u τ)) (lInftyNormHk_dpNonlinE_le (ρ τ))) ht

private lemma lInftyNormHk_ux_le_integral_Icc {T : ℝ} (hT : 0 ≤ T) {u₀ : RealHk 3} {ρ₀ : RealHk 2}
    {u : ℝ → RealHk 3} {ρ : ℝ → RealHk 2}
    (hsol : IsHamiltonianSolutionOn (Icc 0 T) u₀ ρ₀ u ρ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (u t)) ≤
      lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 u₀) +
        ∫ τ in (0 : ℝ)..t, ((lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (u τ))) ^ 2 +
          3 * (lInftyNormHk (by omega) (u τ)) ^ 2 + (lInftyNormHk (by omega) (ρ τ)) ^ 2) := by
  rcases hsol with ⟨hu_c, hρ_c, hu0, _, hu_d, _⟩
  let v : ℝ → RealHk 2 := fun τ ↦ TauCeti.wkpDeriv1D 2 (u τ)
  let P : ℝ → RealHk 1 := fun τ ↦ -wkpSqH1 (TauCeti.Wkp.lowerOrder 1 (v τ)) +
    TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 (dpNonlinF (u τ))) +
    TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 (dpNonlinE (ρ τ)))
  have hv_c : ContinuousOn v (Icc 0 T) := (TauCeti.wkpDeriv1D 2).continuous.comp_continuousOn hu_c
  have hP_c : ContinuousOn P (Icc 0 T) := by
    have hfn : P = fun τ ↦ -wkpSqH1 (TauCeti.Wkp.lowerOrderL 1 (v τ)) +
        TauCeti.Wkp.lowerOrderL 1 (TauCeti.wkpDeriv1D 2 (dpNonlinF (u τ))) +
        TauCeti.Wkp.lowerOrderL 1 (TauCeti.wkpDeriv1D 2 (dpNonlinE (ρ τ))) := by
      funext τ; dsimp only [P]
      rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply,
        TauCeti.Wkp.lowerOrderL_apply]
    rw [hfn]
    exact (((continuous_wkpSqH1.comp (TauCeti.Wkp.lowerOrderL 1).continuous).comp_continuousOn
        hv_c).neg.add
      (((TauCeti.Wkp.lowerOrderL 1).continuous.comp
        (TauCeti.wkpDeriv1D 2).continuous).comp_continuousOn
        (continuous_dpNonlinF.comp_continuousOn hu_c))).add
      (((TauCeti.Wkp.lowerOrderL 1).continuous.comp
        (TauCeti.wkpDeriv1D 2).continuous).comp_continuousOn
        (continuous_dpNonlinE.comp_continuousOn hρ_c))
  have hv_d (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) T) :
      HasDerivWithinAt (fun s ↦ TauCeti.Wkp.lowerOrder 1 (v s))
        (-wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u τ)))
            (TauCeti.wkpDeriv1D 1 (v τ)) + P τ) (Icc 0 T) τ := by
    have hcomp := (TauCeti.wkpDeriv1D 1).hasFDerivAt.comp_hasDerivWithinAt τ (hu_d τ hτ)
    have hfun : (fun s ↦ TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 (u s))) =
        fun s ↦ TauCeti.Wkp.lowerOrder 1 (v s) := by
      funext s; dsimp only [v]; exact (TauCeti.lowerOrder_wkpDeriv1D 1 (u s)).symm
    rw [Function.comp_def, hfun] at hcomp
    convert hcomp using 1
    dsimp only [P, v]
    rw [map_add, map_add, map_neg, wkpDeriv1D_wkpMulH2, ← TauCeti.lowerOrder_wkpDeriv1D 1 (u τ),
      ← TauCeti.lowerOrder_wkpDeriv1D 1 (dpNonlinF (u τ)),
      ← TauCeti.lowerOrder_wkpDeriv1D 1 (dpNonlinE (ρ τ)), wkpMulH1_self, neg_add]; abel
  simpa only [v, hu0] using lInftyNormHk_le_integral_of_transport_Icc hT (k := 1) le_rfl
    (rhs := fun τ ↦ (lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (u τ))) ^ 2 +
      3 * (lInftyNormHk (by omega) (u τ)) ^ 2 + (lInftyNormHk (by omega) (ρ τ)) ^ 2)
    hu_c hv_c hP_c hv_d (fun τ _ z ↦ by
      rw [map_add, map_neg, _root_.add_apply, _root_.neg_apply, wkpEval1D_wkpMulH1,
        TauCeti.wkpEval1D_lowerOrder, TauCeti.wkpEval1D_lowerOrder]; ring)
    ((((continuousOn_normUx hu_c).pow 2).add
      (continuousOn_const.mul ((continuousOn_normU hu_c).pow 2))).add
      ((continuousOn_normRho hρ_c).pow 2))
    (fun _ _ ↦ by positivity) (fun τ _ ↦ by
      dsimp only [P]
      calc lInftyNormHk le_rfl (-wkpSqH1 (TauCeti.Wkp.lowerOrder 1 (v τ)) +
              TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 (dpNonlinF (u τ))) +
              TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 (dpNonlinE (ρ τ))))
          ≤ lInftyNormHk le_rfl (-wkpSqH1 (TauCeti.Wkp.lowerOrder 1 (v τ))) +
              lInftyNormHk le_rfl (TauCeti.Wkp.lowerOrder 1
                (TauCeti.wkpDeriv1D 2 (dpNonlinF (u τ)))) +
              lInftyNormHk le_rfl (TauCeti.Wkp.lowerOrder 1
                (TauCeti.wkpDeriv1D 2 (dpNonlinE (ρ τ)))) :=
            (lInftyNormHk_add_le _ _ _).trans (add_le_add (lInftyNormHk_add_le _ _ _) le_rfl)
        _ = (lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (u τ))) ^ 2 +
              lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (dpNonlinF (u τ))) +
              lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (dpNonlinE (ρ τ))) := by
            dsimp only [v]
            rw [lInftyNormHk_neg, lInftyNormHk_wkpSqH1, lInftyNormHk_lowerOrder,
              lInftyNormHk_lowerOrder, lInftyNormHk_lowerOrder]
        _ ≤ _ := add_le_add (add_le_add le_rfl (lInftyNormHk_deriv_dpNonlinF_le (u τ)))
              (lInftyNormHk_deriv_dpNonlinE_le (ρ τ))) ht

private lemma lInftyNormHk_rho_le_integral_Icc {T : ℝ} (hT : 0 ≤ T) {u₀ : RealHk 3} {ρ₀ : RealHk 2}
    {u : ℝ → RealHk 3} {ρ : ℝ → RealHk 2}
    (hsol : IsHamiltonianSolutionOn (Icc 0 T) u₀ ρ₀ u ρ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    lInftyNormHk (by omega) (ρ t) ≤ lInftyNormHk (by omega) ρ₀ + ∫ τ in (0 : ℝ)..t,
      2 * lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (u τ)) * lInftyNormHk (by omega) (ρ τ) := by
  rcases hsol with ⟨hu_c, hρ_c, _, hρ0, _, hρ_d⟩
  let P : ℝ → RealHk 1 := fun τ ↦ -(2 : ℝ) •
    wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 (u τ)))
      (TauCeti.Wkp.lowerOrder 1 (ρ τ))
  have hP_c : ContinuousOn P (Icc 0 T) := by
    have hfn : P = fun τ ↦ -(2 : ℝ) • wkpMulH1
        (TauCeti.Wkp.lowerOrderL 1 (TauCeti.wkpDeriv1D 2 (u τ)))
        (TauCeti.Wkp.lowerOrderL 1 (ρ τ)) := by
      funext τ; dsimp only [P]; rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply]
    rw [hfn]
    exact (continuousOn_const (c := -(2 : ℝ))).smul (continuous_wkpMulH1.comp_continuousOn
      ((((TauCeti.Wkp.lowerOrderL 1).continuous.comp
        (TauCeti.wkpDeriv1D 2).continuous).comp_continuousOn hu_c).prodMk
        ((TauCeti.Wkp.lowerOrderL 1).continuous.comp_continuousOn hρ_c)))
  simpa only [hρ0] using lInftyNormHk_le_integral_of_transport_Icc hT (k := 1) le_rfl
    (rhs := fun τ ↦ 2 * lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (u τ)) *
      lInftyNormHk (by omega) (ρ τ)) hu_c hρ_c hP_c hρ_d (fun τ _ z ↦ by
      dsimp only [P]
      rw [map_sub, map_neg, map_smul, map_smul, _root_.sub_apply, _root_.neg_apply,
        _root_.smul_apply, _root_.smul_apply, wkpEval1D_wkpMulH1, TauCeti.wkpEval1D_lowerOrder,
        TauCeti.wkpEval1D_lowerOrder, smul_eq_mul, smul_eq_mul]; ring)
    ((continuousOn_const.mul (continuousOn_normUx hu_c)).mul (continuousOn_normRho hρ_c))
    (fun _ _ ↦ mul_nonneg (mul_nonneg zero_le_two (lInftyNormHk_nonneg _ _))
      (lInftyNormHk_nonneg _ _))
    (fun τ _ ↦ by
      dsimp only [P]
      rw [lInftyNormHk_smul, abs_neg, abs_of_pos two_pos, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      simpa only [lInftyNormHk_lowerOrder] using lInftyNormHk_wkpMulH1_le
        (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 (u τ)))
        (TauCeti.Wkp.lowerOrder 1 (ρ τ))) ht

/-- Quadratic Riccati integral bootstrap on `[0, T]` (`0 ≤ T ≤ 1`): if a nonnegative continuous
function `M` satisfies `M(0) ≤ 1 / (8 C)` (`C > 0`) and `M(t) ≤ M(0) + C ∫_0^t M(τ)^2 dτ` on
`[0, T]`, then `M(t) ≤ 2 M(0)` for all `t ∈ [0, T]`. -/
theorem riccati_bootstrap_on_Icc {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) {M : ℝ → ℝ} {C : ℝ}
    (hM_c : ContinuousOn M (Icc 0 T)) (hM_nn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ M t)
    (hC : 0 < C) (hM0 : M 0 ≤ 1 / (8 * C))
    (hineq : ∀ t ∈ Icc (0 : ℝ) T, M t ≤ M 0 + C * ∫ τ in (0 : ℝ)..t, (M τ) ^ 2) :
    ∀ t ∈ Icc (0 : ℝ) T, M t ≤ 2 * M 0 := by
  have hM0_nn : 0 ≤ M 0 := hM_nn 0 ⟨le_rfl, hT⟩
  have hstep (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / (16 * C)) :
      ∀ t ∈ Icc (0 : ℝ) T, M t < 2 * (M 0 + ε) := by
    by_contra hnot; push Not at hnot
    let S : Set ℝ := {t ∈ Icc (0 : ℝ) T | 2 * (M 0 + ε) ≤ M t}
    have hS_ne : S.Nonempty := by rcases hnot with ⟨t, ht, hle⟩; exact ⟨t, ht, hle⟩
    have hS_closed : IsClosed S := hM_c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    let t_star : ℝ := sInf S
    have ht_mem : t_star ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht_pos : 0 < t_star := by
      rcases eq_or_lt_of_le ht_mem.1.1 with h0 | hpos
      · exfalso; have hle := ht_mem.2; rw [← h0] at hle; linarith
      · exact hpos
    have hsub : Icc (0 : ℝ) t_star ⊆ Icc 0 T := Icc_subset_Icc_right ht_mem.1.2
    have hae_le : ∀ᵐ τ ∂volume.restrict (Ioc 0 t_star), (M τ) ^ 2 ≤ (2 * (M 0 + ε)) ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (by rw [ae_iff]; simp : ∀ᵐ τ ∂volume, τ ≠ t_star)] with τ hτ hne
      have hτ_Icc : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1.le, hτ.2.trans ht_mem.1.2⟩
      have hM_lt : M τ < 2 * (M 0 + ε) := by
        by_contra hge; push Not at hge
        exact not_le_of_gt (lt_of_le_of_ne hτ.2 hne) (csInf_le hS_bdd ⟨hτ_Icc, hge⟩)
      exact pow_le_pow_left₀ (hM_nn τ hτ_Icc) hM_lt.le 2
    have hM2_int : IntegrableOn (fun τ ↦ (M τ) ^ 2) (Ioc 0 t_star) volume :=
      (((hM_c.pow 2).mono hsub).intervalIntegrable_of_Icc ht_mem.1.1).1
    have hint_le : ∫ τ in (0 : ℝ)..t_star, (M τ) ^ 2 ≤ t_star * (2 * (M 0 + ε)) ^ 2 := by
      rw [intervalIntegral.integral_of_le ht_mem.1.1]
      calc ∫ τ in Ioc 0 t_star, (M τ) ^ 2
          ≤ ∫ _τ in Ioc 0 t_star, (2 * (M 0 + ε)) ^ 2 := integral_mono_ae hM2_int
            (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := t_star)).1 hae_le
        _ = t_star * (2 * (M 0 + ε)) ^ 2 := by
            rw [← intervalIntegral.integral_of_le ht_mem.1.1, intervalIntegral.integral_const,
              smul_eq_mul, sub_zero]
    have h4C : 4 * C * (M 0 + ε) < 1 := by
      have hsum : M 0 + ε ≤ 3 / (16 * C) := by
        have : 1 / (8 * C) + 1 / (16 * C) = 3 / (16 * C) := by field_simp [hC.ne']; ring
        linarith
      calc 4 * C * (M 0 + ε) ≤ 4 * C * (3 / (16 * C)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 3 / 4 := by field_simp [hC.ne']; ring
        _ < 1 := by norm_num
    have hbound : M t_star < 2 * (M 0 + ε) := by
      calc M t_star ≤ M 0 + C * ∫ τ in (0 : ℝ)..t_star, (M τ) ^ 2 := hineq t_star ht_mem.1
        _ ≤ M 0 + C * (t_star * (2 * (M 0 + ε)) ^ 2) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hint_le hC.le)
        _ ≤ M 0 + C * (1 * (2 * (M 0 + ε)) ^ 2) := by gcongr; exact ht_mem.1.2.trans hT1
        _ = M 0 + (4 * C * (M 0 + ε)) * (M 0 + ε) := by ring
        _ < M 0 + 1 * (M 0 + ε) := by
            have : 0 < M 0 + ε := by linarith
            nlinarith
        _ < 2 * (M 0 + ε) := by linarith
    exact (not_le_of_gt hbound) ht_mem.2
  intro t ht
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε : ℝ := min (δ / 2) (1 / (16 * C))
  have hlt := hstep ε (lt_min (half_pos hδ) (by positivity)) (min_le_right _ _) t ht
  have hle : ε ≤ δ / 2 := min_le_left _ _
  linarith

/-- A priori `W^{1,∞} × L^∞` bootstrap on `[0, T]` (`0 ≤ T ≤ 1`): for any solution
`(u, ρ) ∈ C([0, T]; H³ × H²)` of the nonlocal hyperbolic two-component Degasperis–Procesi system
with small initial data `‖u₀‖_{W^{1,∞}} + ‖ρ₀‖_{L^∞} ≤ 1 / 48`, the norm remains bounded by twice
its initial value on `[0, T]`. -/
theorem apriori_w1Infty_add_linfty_le_Icc {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1)
    {u₀ : RealHk 3} {ρ₀ : RealHk 2} {u : ℝ → RealHk 3} {ρ : ℝ → RealHk 2}
    (hsol : IsHamiltonianSolutionOn (Icc 0 T) u₀ ρ₀ u ρ)
    (hsmall : w1InftyNormH3 u₀ + lInftyNormHk (by omega) ρ₀ ≤ 1 / 48) :
    ∀ t ∈ Icc (0 : ℝ) T,
      w1InftyNormH3 (u t) + lInftyNormHk (by omega) (ρ t) ≤
        2 * (w1InftyNormH3 u₀ + lInftyNormHk (by omega) ρ₀) := by
  let M : ℝ → ℝ := fun τ ↦ w1InftyNormH3 (u τ) + lInftyNormHk (by omega) (ρ τ)
  have hM_c : ContinuousOn M (Icc 0 T) :=
    (continuous_w1InftyNormH3.comp_continuousOn hsol.1).add (continuousOn_normRho hsol.2.1)
  have hM0_eq : M 0 = w1InftyNormH3 u₀ + lInftyNormHk (by omega) ρ₀ := by
    simp only [M, hsol.2.2.1, hsol.2.2.2.1]
  intro t ht
  refine (riccati_bootstrap_on_Icc hT hT1 (C := 6) hM_c
    (fun τ _ ↦ add_nonneg (w1InftyNormH3_nonneg _) (lInftyNormHk_nonneg _ _))
    (by norm_num) (by rw [hM0_eq]; linarith) (fun s hs ↦ ?_) t ht).trans_eq (by rw [hM0_eq])
  have h1 := lInftyNormHk_u_le_integral_Icc hT hsol hs
  have h2 := lInftyNormHk_ux_le_integral_Icc hT hsol hs
  have h3 := lInftyNormHk_rho_le_integral_Icc hT hsol hs
  have hsub : Icc (0 : ℝ) s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
  have hu_int : IntervalIntegrable (fun τ ↦ (3 / 2 : ℝ) * (lInftyNormHk (by omega) (u τ)) ^ 2 +
      (1 / 2 : ℝ) * (lInftyNormHk (by omega) (ρ τ)) ^ 2) volume 0 s :=
    (((continuousOn_const.mul ((continuousOn_normU hsol.1).pow 2)).add
      (continuousOn_const.mul ((continuousOn_normRho hsol.2.1).pow 2))).mono
      hsub).intervalIntegrable_of_Icc hs.1
  have hux_int : IntervalIntegrable (fun τ ↦
      (lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (u τ))) ^ 2 +
        3 * (lInftyNormHk (by omega) (u τ)) ^ 2 + (lInftyNormHk (by omega) (ρ τ)) ^ 2)
      volume 0 s :=
    (((((continuousOn_normUx hsol.1).pow 2).add
      (continuousOn_const.mul ((continuousOn_normU hsol.1).pow 2))).add
      ((continuousOn_normRho hsol.2.1).pow 2)).mono hsub).intervalIntegrable_of_Icc hs.1
  have hρ_int : IntervalIntegrable (fun τ ↦
      2 * lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (u τ)) *
        lInftyNormHk (by omega) (ρ τ)) volume 0 s :=
    (((continuousOn_const.mul (continuousOn_normUx hsol.1)).mul
      (continuousOn_normRho hsol.2.1)).mono hsub).intervalIntegrable_of_Icc hs.1
  have hM2_int : IntervalIntegrable (fun τ ↦ 6 * (M τ) ^ 2) volume 0 s :=
    ((continuousOn_const.mul ((hM_c.pow 2).mono hsub))).intervalIntegrable_of_Icc hs.1
  have hsum_int :
      (∫ τ in (0 : ℝ)..s, ((3 / 2 : ℝ) * (lInftyNormHk (by omega) (u τ)) ^ 2 +
          (1 / 2 : ℝ) * (lInftyNormHk (by omega) (ρ τ)) ^ 2)) +
        (∫ τ in (0 : ℝ)..s, ((lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (u τ))) ^ 2 +
          3 * (lInftyNormHk (by omega) (u τ)) ^ 2 + (lInftyNormHk (by omega) (ρ τ)) ^ 2)) +
        (∫ τ in (0 : ℝ)..s, 2 * lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (u τ)) *
          lInftyNormHk (by omega) (ρ τ)) ≤ 6 * ∫ τ in (0 : ℝ)..s, (M τ) ^ 2 := by
    rw [← intervalIntegral.integral_add hu_int hux_int,
      ← intervalIntegral.integral_add (hu_int.add hux_int) hρ_int,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hs.1 ((hu_int.add hux_int).add hρ_int) hM2_int
      fun τ _ ↦ ?_
    dsimp only [M]; rw [w1InftyNormH3_def]
    have ha := lInftyNormHk_nonneg (by omega) (u τ)
    have hb := lInftyNormHk_nonneg (by omega) (TauCeti.wkpDeriv1D 2 (u τ))
    have hc := lInftyNormHk_nonneg (by omega) (ρ τ)
    nlinarith [sq_nonneg (lInftyNormHk (by omega) (u τ)),
      sq_nonneg (lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (u τ))),
      sq_nonneg (lInftyNormHk (by omega) (ρ τ))]
  have hM_def : M s = lInftyNormHk (by omega) (u s) +
      lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (u s)) + lInftyNormHk (by omega) (ρ s) := by
    dsimp only [M]; rw [w1InftyNormH3_def]
  rw [hM_def, hM0_eq, w1InftyNormH3_def]; linarith

/-- A priori `W^{1,∞} × L^∞` bootstrap on `[0, T)` (`T ≤ 1`): for any solution `(u, ρ)` of
the nonlocal hyperbolic two-component Degasperis–Procesi system on `[0, T)` with small initial data
`‖u₀‖_{W^{1,∞}} + ‖ρ₀‖_{L^∞} ≤ 1 / 48`, the norm remains bounded by twice its initial value on
`[0, T)`. -/
theorem apriori_w1Infty_add_linfty_le_Ico {T : ℝ} (hT1 : T ≤ 1)
    {u₀ : RealHk 3} {ρ₀ : RealHk 2} {u : ℝ → RealHk 3} {ρ : ℝ → RealHk 2}
    (hsol : IsHamiltonianSolutionOn (Ico 0 T) u₀ ρ₀ u ρ)
    (hsmall : w1InftyNormH3 u₀ + lInftyNormHk (by omega) ρ₀ ≤ 1 / 48) :
    ∀ t ∈ Ico (0 : ℝ) T,
      w1InftyNormH3 (u t) + lInftyNormHk (by omega) (ρ t) ≤
        2 * (w1InftyNormH3 u₀ + lInftyNormHk (by omega) ρ₀) := fun t ht ↦
  apriori_w1Infty_add_linfty_le_Icc ht.1 (ht.2.le.trans hT1)
    (hsol.mono (Icc_subset_Ico_right ht.2)) hsmall t (right_mem_Icc.mpr ht.1)

/-- Quadratic velocity `L^∞` estimate on `[0, T]` (`0 ≤ T ≤ 1`): when `u₀ = 0` and
`‖ρ₀‖_{L^∞} ≤ 1 / 48`, any nonlocal hyperbolic solution `(u, ρ)` on `[0, T]` satisfies
`‖u(t)‖_{L^∞} ≤ 8 ‖ρ₀‖_{L^∞}²` for all `t ∈ [0, T]`. -/
theorem apriori_u_linfty_le_of_u0_zero_Icc {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1)
    {ρ₀ : RealHk 2} {u : ℝ → RealHk 3} {ρ : ℝ → RealHk 2}
    (hsol : IsHamiltonianSolutionOn (Icc 0 T) 0 ρ₀ u ρ)
    (hsmall : lInftyNormHk (by omega) ρ₀ ≤ 1 / 48) :
    ∀ t ∈ Icc (0 : ℝ) T,
      lInftyNormHk (by omega) (u t) ≤ 8 * (lInftyNormHk (by omega) ρ₀) ^ 2 := by
  intro t ht
  have hsmall' : w1InftyNormH3 0 + lInftyNormHk (by omega) ρ₀ ≤ 1 / 48 := by
    rwa [w1InftyNormH3_zero, zero_add]
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hu_int : IntervalIntegrable (fun τ ↦ (3 / 2 : ℝ) * (lInftyNormHk (by omega) (u τ)) ^ 2 +
      (1 / 2 : ℝ) * (lInftyNormHk (by omega) (ρ τ)) ^ 2) volume 0 t :=
    (((continuousOn_const.mul ((continuousOn_normU hsol.1).pow 2)).add
      (continuousOn_const.mul ((continuousOn_normRho hsol.2.1).pow 2))).mono
      hsub).intervalIntegrable_of_Icc ht.1
  have h1 := lInftyNormHk_u_le_integral_Icc hT hsol ht
  rw [lInftyNormHk_zero, zero_add] at h1
  calc lInftyNormHk (by omega) (u t)
      ≤ ∫ τ in (0 : ℝ)..t, ((3 / 2 : ℝ) * (lInftyNormHk (by omega) (u τ)) ^ 2 +
          (1 / 2 : ℝ) * (lInftyNormHk (by omega) (ρ τ)) ^ 2) := h1
    _ ≤ ∫ _τ in (0 : ℝ)..t, (8 * (lInftyNormHk (by omega) ρ₀) ^ 2) := by
        refine intervalIntegral.integral_mono_on ht.1 hu_int intervalIntegrable_const fun τ hτ ↦ ?_
        have hap := apriori_w1Infty_add_linfty_le_Icc hT hT1 hsol hsmall' τ (hsub hτ)
        rw [w1InftyNormH3_zero, zero_add] at hap
        have hu_sq : (lInftyNormHk (by omega) (u τ)) ^ 2 ≤ (2 * lInftyNormHk (by omega) ρ₀) ^ 2 :=
          pow_le_pow_left₀ (lInftyNormHk_nonneg _ _)
            (((lInftyNormHk_le_w1InftyNormH3 (u τ)).trans
              (le_add_of_nonneg_right (lInftyNormHk_nonneg _ _))).trans hap) 2
        have hρ_sq : (lInftyNormHk (by omega) (ρ τ)) ^ 2 ≤ (2 * lInftyNormHk (by omega) ρ₀) ^ 2 :=
          pow_le_pow_left₀ (lInftyNormHk_nonneg _ _)
            ((le_add_of_nonneg_left (w1InftyNormH3_nonneg _)).trans hap) 2
        linarith
    _ = t * (8 * (lInftyNormHk (by omega) ρ₀) ^ 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    _ ≤ 1 * (8 * (lInftyNormHk (by omega) ρ₀) ^ 2) :=
        mul_le_mul_of_nonneg_right (ht.2.trans hT1) (by positivity)
    _ = 8 * (lInftyNormHk (by omega) ρ₀) ^ 2 := one_mul _

end PDE.TwoComponentDP
