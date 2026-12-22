/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.ControlFlowReachability
public import PaperLib.Optimization.Control.HJBVerification
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Mayer Optimal Value Function and Backward HJB Viscosity Solutions

This module develops the Mayer Hamiltonian `Dynamics.mayerHamiltonian`, the continuous-time
finite-horizon Mayer optimal value function `Dynamics.controlMayerValue` associated with
`Dynamics.controlFlow`, the Bellman dynamic programming principle and local spatial Lipschitz /
joint continuity regularity, and Crandall–Lions backward Hamilton–Jacobi–Bellman viscosity
solutions `Dynamics.IsBackwardHJBViscositySolOn` on open space-time domains.

## Main declarations

- **Sec. 1**: `Dynamics.mayerHamiltonian`, `Dynamics.mayerHamiltonian_def`,
  `Dynamics.mayerHamiltonian_apply`, `Dynamics.mayerHamiltonian_eq_hjbHamiltonian`,
  `Dynamics.bddAbove_image_inner_neg`, `Dynamics.inner_neg_le_mayerHamiltonian`,
  `Dynamics.exists_isMaxOn_mayerHamiltonian`, `Dynamics.abs_mayerHamiltonian_sub_state_le`,
  `Dynamics.mayerHamiltonian_add_costate_le`, `Dynamics.abs_mayerHamiltonian_sub_costate_le`,
  `Dynamics.abs_mayerHamiltonian_sub_time_le`, `Dynamics.continuousOn_mayerHamiltonian`.
- **Sec. 2**: `Dynamics.controlMayerValue`, `Dynamics.controlMayerValue_def`,
  `Dynamics.controlMayerValue_apply`, `Dynamics.controlMayerValue_terminal`,
  `Dynamics.controlMayerValue_le`, `Dynamics.le_controlMayerValue_iff`,
  `Dynamics.bddBelow_image_controlMayer`, `Dynamics.controlMayerValue_le_flow_step`,
  `Dynamics.controlMayerValue_eq_sInf_step`,
  `Dynamics.abs_controlMayerValue_sub_le_of_lipschitzOnWith`,
  `Dynamics.continuousOn_controlMayerValue`.
- **Sec. 3**: `Dynamics.IsBackwardHJBViscositySupersolOn`,
  `Dynamics.IsBackwardHJBViscositySubsolOn`, `Dynamics.IsBackwardHJBViscositySolOn`,
  `Dynamics.IsBackwardHJBViscositySupersolOn.mono`,
  `Dynamics.IsBackwardHJBViscositySubsolOn.mono`,
  `Dynamics.IsBackwardHJBViscositySolOn.mono`,
  `Dynamics.isBackwardHJBViscositySupersolOn_of_contDiffOn`,
  `Dynamics.isBackwardHJBViscositySubsolOn_of_contDiffOn`,
  `Dynamics.isBackwardHJBViscositySolOn_iff_hjbResidual_eq_zero`,
  `Dynamics.isBackwardHJBViscositySolOn_controlMayerValue`,
  `Dynamics.controlMayerValue_zero_horizon`,
  `Dynamics.scalarIntegrator_controlMayerValue`,
  `Dynamics.isBackwardHJBViscositySolOn_scalarIntegrator`,
  `Dynamics.not_isBackwardHJBViscositySolOn_neg_one_witness`.

## References

* Vincent Liu, Chris Manzie, Peter M. Dower, *A Hamilton-Jacobi-Bellman Approach to Ellipsoidal
  Approximations of Reachable Sets for Linear Time-Varying Systems*, arXiv:2401.06352 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Topology NNReal InnerProductSpace

namespace Dynamics

section Helpers

private lemma exists_delta_time_uniform_norm_sub_lt {E U₀ : Type*} [NormedAddCommGroup E]
    [TopologicalSpace U₀] {f : ℝ → E → U₀ → E} {U : Set U₀}
    {a b Lf : ℝ} (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (x₀ : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc a b, |t - t₀| < δ → ∀ u ∈ U, ‖f t x₀ u - f t₀ x₀ u‖ < ε := by
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · exact ⟨1, one_pos, fun _ _ _ _ hu ↦ False.elim hu⟩
  have hcont_u : ∀ u : U, ∃ (δu : ℝ) (Vu : Set U₀), 0 < δu ∧ IsOpen Vu ∧ u.val ∈ Vu ∧
      ∀ t ∈ Icc a b, |t - t₀| < δu → ∀ v ∈ Vu ∩ U, ‖f t x₀ v - f t₀ x₀ u.val‖ < ε / 2 := by
    rintro ⟨u, hu⟩
    have hc := (hf.continuousOn ((t₀, x₀), u) ⟨⟨ht₀, mem_univ x₀⟩, hu⟩).eventually
      (Metric.ball_mem_nhds (f t₀ x₀ u) (half_pos hε))
    rw [nhdsWithin_prod_eq] at hc
    obtain ⟨Tset, hTset, Uset, hUset, hprod⟩ := Filter.mem_prod_iff.mp hc
    rw [nhdsWithin_prod_eq, nhdsWithin_univ] at hTset
    obtain ⟨Iset, hIset, Xset, hXset, hIprod⟩ := Filter.mem_prod_iff.mp hTset
    obtain ⟨δu, hδu, hIball⟩ := Metric.mem_nhdsWithin_iff.mp hIset
    obtain ⟨Vu, hVu_open, huVu, hVu_sub⟩ := mem_nhdsWithin.mp hUset
    have hx₀X : x₀ ∈ Xset := mem_of_mem_nhds hXset
    refine ⟨δu, Vu, hδu, hVu_open, huVu, fun t ht htd v hv ↦ ?_⟩
    have ht_mem : t ∈ Iset := hIball ⟨by simpa [Real.dist_eq] using htd, ht⟩
    have htx_mem : (t, x₀) ∈ Tset := hIprod ⟨ht_mem, hx₀X⟩
    have hv_mem : v ∈ Uset := hVu_sub ⟨hv.1, hv.2⟩
    have hmem : ((t, x₀), v) ∈
        {q : (ℝ × E) × U₀ | dist (f q.1.1 q.1.2 q.2) (f t₀ x₀ u) < ε / 2} :=
      hprod (Set.mk_mem_prod htx_mem hv_mem)
    simpa only [mem_ofPred_eq, dist_eq_norm] using hmem
  choose δu Vu hδu_pos hVu_open huVu hbound using hcont_u
  obtain ⟨F, hcov⟩ := hU.elim_finite_subcover (fun u : U ↦ Vu u) hVu_open
    fun u hu ↦ mem_iUnion.mpr ⟨⟨u, hu⟩, huVu ⟨u, hu⟩⟩
  have hF_ne : F.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hUne
    obtain ⟨u, huF, _⟩ := mem_iUnion₂.mp (hcov hu₀)
    exact ⟨u, huF⟩
  refine ⟨F.inf' hF_ne δu, (Finset.lt_inf'_iff hF_ne).mpr fun u _ ↦ hδu_pos u, ?_⟩
  intro t ht htd v hv
  obtain ⟨u, huF, hvVu⟩ := mem_iUnion₂.mp (hcov hv)
  have hδ_le : F.inf' hF_ne δu ≤ δu u := Finset.inf'_le δu huF
  have h1 := hbound u t ht (htd.trans_le hδ_le) v ⟨hvVu, hv⟩
  have h2 := hbound u t₀ ht₀ (by simpa using hδu_pos u) v ⟨hvVu, hv⟩
  calc ‖f t x₀ v - f t₀ x₀ v‖
    _ = ‖(f t x₀ v - f t₀ x₀ u.val) - (f t₀ x₀ v - f t₀ x₀ u.val)‖ := by abel_nf
    _ ≤ ‖f t x₀ v - f t₀ x₀ u.val‖ + ‖f t₀ x₀ v - f t₀ x₀ u.val‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

end Helpers

/-! ### 1. Mayer Hamiltonian -/

section MayerHamiltonian

variable {H U₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **Mayer Hamiltonian** associated with controlled vector field `f : ℝ → H → U₀ → H` and
control set `U : Set U₀` in the Fleming–Soner convention:
`mayerHamiltonian f U t x p = sSup ((fun u ↦ ⟪-p, f t x u⟫_ℝ) '' U)`. -/
noncomputable def mayerHamiltonian (f : ℝ → H → U₀ → H) (U : Set U₀) (t : ℝ) (x p : H) : ℝ :=
  sSup ((fun u ↦ ⟪-p, f t x u⟫_ℝ) '' U)

/-- Definitional unfolding of `Dynamics.mayerHamiltonian`. -/
theorem mayerHamiltonian_def (f : ℝ → H → U₀ → H) (U : Set U₀) :
    mayerHamiltonian f U = fun t x p ↦ sSup ((fun u ↦ ⟪-p, f t x u⟫_ℝ) '' U) := by
  rfl

/-- Pointwise evaluation of `Dynamics.mayerHamiltonian`. -/
@[simp, grind =]
theorem mayerHamiltonian_apply (f : ℝ → H → U₀ → H) (U : Set U₀) (t : ℝ) (x p : H) :
    mayerHamiltonian f U t x p = sSup ((fun u ↦ ⟪-p, f t x u⟫_ℝ) '' U) := by
  rfl

/-- `mayerHamiltonian f U` agrees pointwise with `hjbHamiltonian f (fun _ _ _ ↦ 0) U`. -/
theorem mayerHamiltonian_eq_hjbHamiltonian (f : ℝ → H → U₀ → H) (U : Set U₀)
    (t : ℝ) (x p : H) :
    mayerHamiltonian f U t x p = hjbHamiltonian f (fun _ _ _ ↦ 0) U t x p := by
  simp only [mayerHamiltonian_apply, hjbHamiltonian_apply, inner_neg_left, sub_zero]

/-- Quantitative time-variation bound for `mayerHamiltonian` when `f t x u` and `f s x u` differ
uniformly by at most `C` over `u ∈ U`. -/
theorem abs_mayerHamiltonian_sub_time_le {f : ℝ → H → U₀ → H} {U : Set U₀}
    {t s : ℝ} {x p : H} {C : ℝ} (hUne : U.Nonempty)
    (hbdd_t : BddAbove ((fun u ↦ ⟪-p, f t x u⟫_ℝ) '' U))
    (hbdd_s : BddAbove ((fun u ↦ ⟪-p, f s x u⟫_ℝ) '' U))
    (hC : ∀ u ∈ U, ‖f t x u - f s x u‖ ≤ C) :
    |mayerHamiltonian f U t x p - mayerHamiltonian f U s x p| ≤ C * ‖p‖ := by
  have hone : ∀ (r₁ r₂ : ℝ),
      BddAbove ((fun u ↦ ⟪-p, f r₂ x u⟫_ℝ) '' U) →
      (∀ u ∈ U, ‖f r₁ x u - f r₂ x u‖ ≤ C) →
      mayerHamiltonian f U r₁ x p - mayerHamiltonian f U r₂ x p ≤ C * ‖p‖ := by
    intro r₁ r₂ hbdd₂ hC₁₂
    rw [mayerHamiltonian_apply, sub_le_iff_le_add]
    refine csSup_le (hUne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hsplit : ⟪-p, f r₁ x u⟫_ℝ = ⟪-p, f r₂ x u⟫_ℝ + ⟪-p, f r₁ x u - f r₂ x u⟫_ℝ := by
      rw [inner_sub_right]; abel
    have h1 : ⟪-p, f r₂ x u⟫_ℝ ≤ mayerHamiltonian f U r₂ x p :=
      le_csSup hbdd₂ ⟨u, hu, rfl⟩
    have h2 : ⟪-p, f r₁ x u - f r₂ x u⟫_ℝ ≤ C * ‖p‖ := by
      calc ⟪-p, f r₁ x u - f r₂ x u⟫_ℝ
        _ ≤ ‖-p‖ * ‖f r₁ x u - f r₂ x u‖ := real_inner_le_norm _ _
        _ = ‖p‖ * ‖f r₁ x u - f r₂ x u‖ := by rw [norm_neg]
        _ ≤ ‖p‖ * C := mul_le_mul_of_nonneg_left (hC₁₂ u hu) (norm_nonneg p)
        _ = C * ‖p‖ := mul_comm _ _
    linarith
  exact abs_le.mpr
    ⟨by linarith [hone s t hbdd_t fun u hu ↦ by simpa [norm_sub_rev] using hC u hu],
      hone t s hbdd_s hC⟩

section TopologicalU

variable [TopologicalSpace U₀]

private lemma continuousOn_inner_neg_control {f : ℝ → H → U₀ → H} {U : Set U₀}
    {a b Lf : ℝ} (hf : IsControlFlowFieldOn f U a b Lf) {t : ℝ} (ht : t ∈ Icc a b)
    (x p : H) :
    ContinuousOn (fun u ↦ ⟪-p, f t x u⟫_ℝ) U := by
  have hmap : MapsTo (fun u : U₀ ↦ ((t, x), u)) U ((Icc a b ×ˢ Set.univ) ×ˢ U) :=
    fun u hu ↦ ⟨⟨ht, mem_univ x⟩, hu⟩
  have hf_cont : ContinuousOn (fun u ↦ f t x u) U :=
    hf.continuousOn.comp ((continuousOn_const.prodMk continuousOn_id)) hmap
  exact continuousOn_const.inner hf_cont

/-- Boundedness above of `{⟪-p, f t x u⟫ | u ∈ U}` when `U` is compact and `f` is a regular
control flow field on `[a, b]`. -/
theorem bddAbove_image_inner_neg {f : ℝ → H → U₀ → H} {U : Set U₀} {a b Lf : ℝ}
    (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U) {t : ℝ} (ht : t ∈ Icc a b)
    (x p : H) :
    BddAbove ((fun u ↦ ⟪-p, f t x u⟫_ℝ) '' U) :=
  (hU.image_of_continuousOn (continuousOn_inner_neg_control hf ht x p)).bddAbove

/-- Pointwise domination `⟪-p, f t x u⟫ ≤ mayerHamiltonian f U t x p` for `u ∈ U`. -/
theorem inner_neg_le_mayerHamiltonian {f : ℝ → H → U₀ → H} {U : Set U₀} {a b Lf : ℝ}
    (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U) {t : ℝ} (ht : t ∈ Icc a b)
    (x p : H) {u : U₀} (hu : u ∈ U) :
    ⟪-p, f t x u⟫_ℝ ≤ mayerHamiltonian f U t x p :=
  le_csSup (bddAbove_image_inner_neg hf hU ht x p) ⟨u, hu, rfl⟩

/-- Attainment of the Mayer Hamiltonian supremum on a nonempty compact control set `U`. -/
theorem exists_isMaxOn_mayerHamiltonian {f : ℝ → H → U₀ → H} {U : Set U₀} {a b Lf : ℝ}
    (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U) (hUne : U.Nonempty)
    {t : ℝ} (ht : t ∈ Icc a b) (x p : H) :
    ∃ u ∈ U, IsMaxOn (fun v ↦ ⟪-p, f t x v⟫_ℝ) U u ∧
      mayerHamiltonian f U t x p = ⟪-p, f t x u⟫_ℝ := by
  obtain ⟨u, hu, hmax⟩ := hU.exists_isMaxOn hUne (continuousOn_inner_neg_control hf ht x p)
  refine ⟨u, hu, hmax, le_antisymm ?_ (inner_neg_le_mayerHamiltonian hf hU ht x p hu)⟩
  refine csSup_le (hUne.image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact hmax hv

/-- State-Lipschitz estimate for `mayerHamiltonian` with constant `Lf * ‖p‖`. -/
theorem abs_mayerHamiltonian_sub_state_le {f : ℝ → H → U₀ → H} {U : Set U₀} {a b Lf : ℝ}
    (hUne : U.Nonempty) (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    {t : ℝ} (ht : t ∈ Icc a b) (x y p : H) :
    |mayerHamiltonian f U t x p - mayerHamiltonian f U t y p| ≤ Lf * ‖p‖ * ‖x - y‖ := by
  have hone : ∀ x₁ x₂ : H,
      mayerHamiltonian f U t x₁ p - mayerHamiltonian f U t x₂ p ≤ Lf * ‖p‖ * ‖x₁ - x₂‖ := by
    intro x₁ x₂
    rw [mayerHamiltonian_apply, sub_le_iff_le_add]
    refine csSup_le (hUne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hsplit : ⟪-p, f t x₁ u⟫_ℝ = ⟪-p, f t x₂ u⟫_ℝ + ⟪-p, f t x₁ u - f t x₂ u⟫_ℝ := by
      rw [inner_sub_right]; abel
    have h1 := inner_neg_le_mayerHamiltonian hf hU ht x₂ p hu
    have h2 : ⟪-p, f t x₁ u - f t x₂ u⟫_ℝ ≤ Lf * ‖p‖ * ‖x₁ - x₂‖ := by
      calc ⟪-p, f t x₁ u - f t x₂ u⟫_ℝ
        _ ≤ ‖-p‖ * ‖f t x₁ u - f t x₂ u‖ := real_inner_le_norm _ _
        _ = ‖p‖ * ‖f t x₁ u - f t x₂ u‖ := by rw [norm_neg]
        _ ≤ ‖p‖ * (Lf * ‖x₁ - x₂‖) :=
            mul_le_mul_of_nonneg_left (hf.lipschitz_state ht hu x₁ x₂) (norm_nonneg p)
        _ = Lf * ‖p‖ * ‖x₁ - x₂‖ := by ring
    linarith
  have hswap := hone y x
  rw [norm_sub_rev] at hswap
  exact abs_le.mpr ⟨by linarith, hone x y⟩

/-- Subadditive-growth costate bound for `mayerHamiltonian`:
`H(t, x, p + q) ≤ H(t, x, p) + (M₀ + Lf * ‖x‖) * ‖q‖`. -/
theorem mayerHamiltonian_add_costate_le {f : ℝ → H → U₀ → H} {U : Set U₀} {a b Lf M₀ : ℝ}
    (hUne : U.Nonempty) (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U)
    (hM₀ : ∀ s ∈ Icc a b, ∀ u ∈ U, ‖f s 0 u‖ ≤ M₀)
    {t : ℝ} (ht : t ∈ Icc a b) (x p q : H) :
    mayerHamiltonian f U t x (p + q) ≤
      mayerHamiltonian f U t x p + (M₀ + Lf * ‖x‖) * ‖q‖ := by
  rw [mayerHamiltonian_apply]
  refine csSup_le (hUne.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  have hsplit : ⟪-(p + q), f t x u⟫_ℝ = ⟪-p, f t x u⟫_ℝ + ⟪-q, f t x u⟫_ℝ := by
    rw [neg_add, inner_add_left]
  have h1 := inner_neg_le_mayerHamiltonian hf hU ht x p hu
  have h2 : ⟪-q, f t x u⟫_ℝ ≤ (M₀ + Lf * ‖x‖) * ‖q‖ := by
    calc ⟪-q, f t x u⟫_ℝ
      _ ≤ ‖-q‖ * ‖f t x u‖ := real_inner_le_norm _ _
      _ = ‖q‖ * ‖f t x u‖ := by rw [norm_neg]
      _ ≤ ‖q‖ * (M₀ + Lf * ‖x‖) :=
          mul_le_mul_of_nonneg_left (hf.norm_le_add_mul hM₀ ht hu x) (norm_nonneg q)
      _ = (M₀ + Lf * ‖x‖) * ‖q‖ := mul_comm _ _
  linarith

/-- Costate-Lipschitz bound for `mayerHamiltonian` with constant `M₀ + Lf * ‖x‖`. -/
theorem abs_mayerHamiltonian_sub_costate_le {f : ℝ → H → U₀ → H} {U : Set U₀}
    {a b Lf M₀ : ℝ} (hUne : U.Nonempty) (hf : IsControlFlowFieldOn f U a b Lf)
    (hU : IsCompact U) (hM₀ : ∀ s ∈ Icc a b, ∀ u ∈ U, ‖f s 0 u‖ ≤ M₀)
    {t : ℝ} (ht : t ∈ Icc a b) (x p q : H) :
    |mayerHamiltonian f U t x p - mayerHamiltonian f U t x q| ≤
      (M₀ + Lf * ‖x‖) * ‖p - q‖ := by
  have hp := mayerHamiltonian_add_costate_le hUne hf hU hM₀ ht x q (p - q)
  have hq := mayerHamiltonian_add_costate_le hUne hf hU hM₀ ht x p (q - p)
  rw [add_sub_cancel] at hp hq
  rw [norm_sub_rev] at hq
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Joint continuity of `mayerHamiltonian` on `([a, b] × H) × H` when `U` is nonempty and
compact. -/
theorem continuousOn_mayerHamiltonian {f : ℝ → H → U₀ → H} {U : Set U₀} {a b Lf : ℝ}
    (hUne : U.Nonempty) (hf : IsControlFlowFieldOn f U a b Lf) (hU : IsCompact U) :
    ContinuousOn (fun q : (ℝ × H) × H ↦ mayerHamiltonian f U q.1.1 q.1.2 q.2)
      ((Icc a b ×ˢ Set.univ) ×ˢ Set.univ) := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := hf.exists_bound_zero hU
  rintro ⟨⟨t₀, x₀⟩, p₀⟩ ⟨⟨ht₀, _⟩, _⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hK1 : 0 < M₀ + Lf * (‖x₀‖ + 1) + 1 := by positivity [hf.lip_nonneg]
  have hK2 : 0 < Lf * ‖p₀‖ + 1 := by positivity [hf.lip_nonneg]
  have hK3 : 0 < ‖p₀‖ + 1 := by positivity
  obtain ⟨δt, hδt_pos, hδt⟩ := exists_delta_time_uniform_norm_sub_lt hf hU ht₀ x₀
    (by positivity : 0 < ε / (3 * (‖p₀‖ + 1)))
  let δ : ℝ := min 1 (min δt (min (ε / (3 * (M₀ + Lf * (‖x₀‖ + 1) + 1)))
    (ε / (3 * (Lf * ‖p₀‖ + 1)))))
  have hδ_pos : 0 < δ := lt_min one_pos (lt_min hδt_pos (lt_min (by positivity) (by positivity)))
  refine ⟨δ, hδ_pos, ?_⟩
  rintro ⟨⟨t, x⟩, p⟩ ⟨⟨ht, _⟩, _⟩ hdist
  have hdt : |t - t₀| < δ := by
    simpa [Prod.dist_eq, Real.dist_eq] using
      ((le_max_left (dist t t₀) (dist x x₀)).trans (le_max_left _ (dist p p₀))).trans_lt hdist
  have hdx : ‖x - x₀‖ < δ := by
    simpa [Prod.dist_eq, dist_eq_norm] using
      ((le_max_right (dist t t₀) (dist x x₀)).trans (le_max_left _ (dist p p₀))).trans_lt hdist
  have hdp : ‖p - p₀‖ < δ := by
    simpa [Prod.dist_eq, dist_eq_norm] using
      (le_max_right (dist (t, x) (t₀, x₀)) (dist p p₀)).trans_lt hdist
  have hx_norm : ‖x‖ ≤ ‖x₀‖ + 1 := by
    have := norm_sub_norm_le x x₀
    linarith [hdx.trans_le (min_le_left _ _)]
  have h1 : |mayerHamiltonian f U t x p - mayerHamiltonian f U t x p₀| < ε / 3 := by
    have hdp' := hdp.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
    calc |mayerHamiltonian f U t x p - mayerHamiltonian f U t x p₀|
      _ ≤ (M₀ + Lf * ‖x‖) * ‖p - p₀‖ :=
          abs_mayerHamiltonian_sub_costate_le hUne hf hU hM₀ ht x p p₀
      _ ≤ (M₀ + Lf * (‖x₀‖ + 1) + 1) * ‖p - p₀‖ := mul_le_mul_of_nonneg_right
          (by nlinarith [hf.lip_nonneg]) (norm_nonneg _)
      _ < (M₀ + Lf * (‖x₀‖ + 1) + 1) * (ε / (3 * (M₀ + Lf * (‖x₀‖ + 1) + 1))) :=
          mul_lt_mul_of_pos_left hdp' hK1
      _ = ε / 3 := by field_simp [hK1.ne']
  have h2 : |mayerHamiltonian f U t x p₀ - mayerHamiltonian f U t x₀ p₀| < ε / 3 := by
    have hdx' := hdx.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
    calc |mayerHamiltonian f U t x p₀ - mayerHamiltonian f U t x₀ p₀|
      _ ≤ Lf * ‖p₀‖ * ‖x - x₀‖ := abs_mayerHamiltonian_sub_state_le hUne hf hU ht x x₀ p₀
      _ ≤ (Lf * ‖p₀‖ + 1) * ‖x - x₀‖ :=
          mul_le_mul_of_nonneg_right (lt_add_one _).le (norm_nonneg _)
      _ < (Lf * ‖p₀‖ + 1) * (ε / (3 * (Lf * ‖p₀‖ + 1))) := mul_lt_mul_of_pos_left hdx' hK2
      _ = ε / 3 := by field_simp [hK2.ne']
  have h3 : |mayerHamiltonian f U t x₀ p₀ - mayerHamiltonian f U t₀ x₀ p₀| < ε / 3 := by
    have hdt' := hdt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    calc |mayerHamiltonian f U t x₀ p₀ - mayerHamiltonian f U t₀ x₀ p₀|
      _ ≤ (ε / (3 * (‖p₀‖ + 1))) * ‖p₀‖ := abs_mayerHamiltonian_sub_time_le hUne
          (bddAbove_image_inner_neg hf hU ht x₀ p₀) (bddAbove_image_inner_neg hf hU ht₀ x₀ p₀)
          fun u hu ↦ (hδt t ht hdt' u hu).le
      _ < (ε / (3 * (‖p₀‖ + 1))) * (‖p₀‖ + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
      _ = ε / 3 := by field_simp [hK3.ne']
  rw [Real.dist_eq]
  have htri1 := abs_sub_le (mayerHamiltonian f U t x p)
    (mayerHamiltonian f U t x p₀) (mayerHamiltonian f U t₀ x₀ p₀)
  have htri2 := abs_sub_le (mayerHamiltonian f U t x p₀)
    (mayerHamiltonian f U t x₀ p₀) (mayerHamiltonian f U t₀ x₀ p₀)
  linarith

end TopologicalU

end MayerHamiltonian

/-! ### 2. Mayer Optimal Value Function and Dynamic Programming Principle -/

section MayerValue

variable {E U₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace U₀]

/-- The **Mayer optimal value function** at `(t, x)` with horizon `T` and terminal cost
`g : E → ℝ`:
`controlMayerValue f U T g t x =`
`  sInf ((fun u ↦ g (controlFlow f T t x u)) '' {u | IsAdmissibleControlOn U t T u})`. -/
noncomputable def controlMayerValue (f : ℝ → E → U₀ → E) (U : Set U₀) (T : ℝ) (g : E → ℝ)
    (t : ℝ) (x : E) : ℝ :=
  sInf ((fun u ↦ g (controlFlow f T t x u)) '' {u : ℝ → U₀ | IsAdmissibleControlOn U t T u})

/-- Definitional unfolding of `Dynamics.controlMayerValue`. -/
theorem controlMayerValue_def (f : ℝ → E → U₀ → E) (U : Set U₀) (T : ℝ) (g : E → ℝ) :
    controlMayerValue f U T g =
      fun t x ↦ sInf ((fun u ↦ g (controlFlow f T t x u)) ''
        {u : ℝ → U₀ | IsAdmissibleControlOn U t T u}) := by
  rfl

/-- Pointwise evaluation of `Dynamics.controlMayerValue`. -/
theorem controlMayerValue_apply (f : ℝ → E → U₀ → E) (U : Set U₀) (T : ℝ) (g : E → ℝ)
    (t : ℝ) (x : E) :
    controlMayerValue f U T g t x =
      sInf ((fun u ↦ g (controlFlow f T t x u)) ''
        {u : ℝ → U₀ | IsAdmissibleControlOn U t T u}) := by
  rfl

/-- Terminal boundary condition `controlMayerValue f U T g T x = g x` when `U` is nonempty. -/
theorem controlMayerValue_terminal (f : ℝ → E → U₀ → E) {U : Set U₀} (hUne : U.Nonempty)
    (T : ℝ) (g : E → ℝ) (x : E) :
    controlMayerValue f U T g T x = g x := by
  have himg : ((fun u ↦ g (controlFlow f T T x u)) ''
      {u : ℝ → U₀ | IsAdmissibleControlOn U T T u}) = {g x} := by
    ext y
    simp only [mem_image, mem_ofPred_eq, mem_singleton_iff, controlFlow_self]
    refine ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ?_⟩
    obtain ⟨u₀, hu₀⟩ := hUne
    exact ⟨fun _ ↦ u₀, isAdmissibleControlOn_const T T hu₀, h.symm⟩
  rw [controlMayerValue_apply, himg, csInf_singleton]

/-- Upper bound `controlMayerValue f U T g t x ≤ g (controlFlow f T t x u)` for any admissible
control `u` on `[t, T]` whenever the objective image is bounded below. -/
theorem controlMayerValue_le {f : ℝ → E → U₀ → E} {U : Set U₀} {T : ℝ} {g : E → ℝ}
    {t : ℝ} {x : E} {u : ℝ → U₀}
    (hbdd : BddBelow ((fun v ↦ g (controlFlow f T t x v)) ''
      {v : ℝ → U₀ | IsAdmissibleControlOn U t T v}))
    (hu : IsAdmissibleControlOn U t T u) :
    controlMayerValue f U T g t x ≤ g (controlFlow f T t x u) :=
  csInf_le hbdd ⟨u, hu, rfl⟩

/-- Lower-bound characterization of `Dynamics.controlMayerValue`. -/
theorem le_controlMayerValue_iff {f : ℝ → E → U₀ → E} {U : Set U₀} {T : ℝ} {g : E → ℝ}
    {t : ℝ} {x : E} {c : ℝ} (hUne : U.Nonempty)
    (hbdd : BddBelow ((fun u ↦ g (controlFlow f T t x u)) ''
      {u : ℝ → U₀ | IsAdmissibleControlOn U t T u})) :
    c ≤ controlMayerValue f U T g t x ↔
      ∀ u, IsAdmissibleControlOn U t T u → c ≤ g (controlFlow f T t x u) := by
  obtain ⟨u₀, hu₀⟩ := hUne
  have hne : ((fun u ↦ g (controlFlow f T t x u)) ''
      {u : ℝ → U₀ | IsAdmissibleControlOn U t T u}).Nonempty :=
    ⟨_, ⟨fun _ ↦ u₀, isAdmissibleControlOn_const t T hu₀, rfl⟩⟩
  rw [controlMayerValue_apply, le_csInf_iff hbdd hne]
  exact ⟨fun h u hu ↦ h _ ⟨u, hu, rfl⟩, by rintro h _ ⟨u, hu, rfl⟩; exact h u hu⟩

section ValueRegularity

variable [TopologicalSpace.PseudoMetrizableSpace U₀]

private lemma norm_controlFlow_le_radius {f : ℝ → E → U₀ → E} {U : Set U₀} {a T Lf M₀ t R : ℝ}
    {u : ℝ → U₀} (hf : IsControlFlowFieldOn f U a T Lf) (hU : IsCompact U)
    (hM₀_nn : 0 ≤ M₀) (hM₀ : ∀ s ∈ Icc a T, ∀ v ∈ U, ‖f s 0 v‖ ≤ M₀)
    (ht : t ∈ Icc a T) (hu : IsAdmissibleControlOn U t T u)
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) R) :
    ‖controlFlow f T t x u‖ ≤
      R + (M₀ + Lf * R) * (T - a) * Real.exp (Lf * (T - a)) := by
  have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hnorm := norm_controlFlow_le (hf.mono ht.1 ht.2 le_rfl) hU hu hM₀_nn
    (fun s hs v hv ↦ hM₀ s (Icc_subset_Icc_left ht.1 hs) v hv)
    (right_mem_Icc.mpr ht.2) (left_mem_Icc.mpr ht.2) x
  have hprod_le : (M₀ + Lf * ‖x‖) * (T - t) ≤ (M₀ + Lf * R) * (T - a) :=
    mul_le_mul (by nlinarith [hf.lip_nonneg]) (by linarith [ht.1]) (sub_nonneg.mpr ht.2)
      (add_nonneg hM₀_nn (mul_nonneg hf.lip_nonneg ((norm_nonneg x).trans hx_norm)))
  have hexp_le : Real.exp (Lf * (T - t)) ≤ Real.exp (Lf * (T - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hf.lip_nonneg)
  have hfull := mul_le_mul hprod_le hexp_le (Real.exp_pos _).le (mul_nonneg
    (add_nonneg hM₀_nn (mul_nonneg hf.lip_nonneg ((norm_nonneg x).trans hx_norm)))
    (sub_nonneg.mpr hf.le))
  linarith

private lemma abs_sInf_sub_sInf_le {α : Type*} {S : Set α} (hSne : S.Nonempty)
    {φ₁ φ₂ : α → ℝ} (hbdd₁ : BddBelow (φ₁ '' S)) (hbdd₂ : BddBelow (φ₂ '' S))
    {C : ℝ} (hC : ∀ a ∈ S, |φ₁ a - φ₂ a| ≤ C) :
    |sInf (φ₁ '' S) - sInf (φ₂ '' S)| ≤ C := by
  have hone : ∀ (ψ₁ ψ₂ : α → ℝ), BddBelow (ψ₁ '' S) →
      (∀ a ∈ S, ψ₁ a - ψ₂ a ≤ C) → sInf (ψ₁ '' S) - sInf (ψ₂ '' S) ≤ C := fun ψ₁ ψ₂ hb hle ↦ by
    have hle' : sInf (ψ₁ '' S) - C ≤ sInf (ψ₂ '' S) := le_csInf (hSne.image ψ₂) <| by
      rintro _ ⟨a, ha, rfl⟩; linarith [csInf_le hb ⟨a, ha, rfl⟩, hle a ha]
    linarith
  exact abs_le.mpr
    ⟨by linarith [hone φ₂ φ₁ hbdd₂ fun a ha ↦ by linarith [(abs_le.mp (hC a ha)).1]],
      hone φ₁ φ₂ hbdd₁ fun a ha ↦ (abs_le.mp (hC a ha)).2⟩

/-- Quantitative local spatial Lipschitz estimate for `controlMayerValue` on closed balls:
if `g` is `K`-Lipschitz on `Metric.closedBall 0 R₁` with
`R₁ = R + (M₀ + Lf * R) * (T - a) * Real.exp (Lf * (T - a))`, then for `t ∈ [a, T]` and
`x, y ∈ Metric.closedBall 0 R`,
`|controlMayerValue f U T g t x - controlMayerValue f U T g t y| ≤`
`  K * exp (Lf * (T - t)) * ‖x - y‖`. -/
theorem abs_controlMayerValue_sub_le_of_lipschitzOnWith {f : ℝ → E → U₀ → E} {U : Set U₀}
    {a T Lf M₀ t R : ℝ} {g : E → ℝ} {K : ℝ≥0}
    (hf : IsControlFlowFieldOn f U a T Lf) (hU : IsCompact U) (hUne : U.Nonempty)
    (hM₀ : ∀ s ∈ Icc a T, ∀ u ∈ U, ‖f s 0 u‖ ≤ M₀)
    (hg : LipschitzOnWith K g
      (Metric.closedBall (0 : E) (R + (M₀ + Lf * R) * (T - a) * Real.exp (Lf * (T - a)))))
    (ht : t ∈ Icc a T) {x y : E}
    (hx : x ∈ Metric.closedBall (0 : E) R) (hy : y ∈ Metric.closedBall (0 : E) R) :
    |controlMayerValue f U T g t x - controlMayerValue f U T g t y| ≤
      (K : ℝ) * Real.exp (Lf * (T - t)) * ‖x - y‖ := by
  obtain ⟨u₀, hu₀⟩ := hUne
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ a (left_mem_Icc.mpr hf.le) u₀ hu₀)
  have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hR_nn : 0 ≤ R := (norm_nonneg x).trans hx_norm
  let R₁ : ℝ := R + (M₀ + Lf * R) * (T - a) * Real.exp (Lf * (T - a))
  have hR₁_nn : 0 ≤ R₁ := by positivity [hf.lip_nonneg, sub_nonneg.mpr hf.le]
  have h0_mem : (0 : E) ∈ Metric.closedBall (0 : E) R₁ :=
    Metric.mem_closedBall_self hR₁_nn
  have hbdd : ∀ z ∈ Metric.closedBall (0 : E) R,
      BddBelow ((fun u ↦ g (controlFlow f T t z u)) ''
        {u : ℝ → U₀ | IsAdmissibleControlOn U t T u}) := by
    intro z hz
    refine ⟨g 0 - (K : ℝ) * R₁, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hmem : controlFlow f T t z u ∈ Metric.closedBall (0 : E) R₁ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_controlFlow_le_radius hf hU hM₀_nn hM₀ ht hu hz
    have hlip := hg.dist_le_mul (controlFlow f T t z u) hmem 0 h0_mem
    rw [Real.dist_eq, dist_zero_right] at hlip
    have hle : (K : ℝ) * ‖controlFlow f T t z u‖ ≤ (K : ℝ) * R₁ :=
      mul_le_mul_of_nonneg_left
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hmem) K.val_nonneg
    linarith [(abs_le.mp hlip).1]
  have hne : {u : ℝ → U₀ | IsAdmissibleControlOn U t T u}.Nonempty :=
    ⟨fun _ ↦ u₀, isAdmissibleControlOn_const t T hu₀⟩
  rw [controlMayerValue_apply, controlMayerValue_apply]
  refine abs_sInf_sub_sInf_le hne (hbdd x hx) (hbdd y hy) fun u hu ↦ ?_
  have hmx : controlFlow f T t x u ∈ Metric.closedBall (0 : E) R₁ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_controlFlow_le_radius hf hU hM₀_nn hM₀ ht hu hx
  have hmy : controlFlow f T t y u ∈ Metric.closedBall (0 : E) R₁ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_controlFlow_le_radius hf hU hM₀_nn hM₀ ht hu hy
  have hlip := hg.dist_le_mul _ hmx _ hmy
  rw [Real.dist_eq, dist_eq_norm] at hlip
  have hflow := norm_controlFlow_sub_le (hf.mono ht.1 ht.2 le_rfl) hU hu
    (right_mem_Icc.mpr ht.2) (left_mem_Icc.mpr ht.2) x y
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2)] at hflow
  calc |g (controlFlow f T t x u) - g (controlFlow f T t y u)|
    _ ≤ (K : ℝ) * ‖controlFlow f T t x u - controlFlow f T t y u‖ := hlip
    _ ≤ (K : ℝ) * (Real.exp (Lf * (T - t)) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hflow K.val_nonneg
    _ = (K : ℝ) * Real.exp (Lf * (T - t)) * ‖x - y‖ := by ring

section ProperDomain

variable [ProperSpace E]

/-- Boundedness below of the Mayer objective image when `E` is proper, `U` is compact, and `g` is
continuous. -/
theorem bddBelow_image_controlMayer {f : ℝ → E → U₀ → E} {U : Set U₀} {a T Lf t : ℝ}
    (hf : IsControlFlowFieldOn f U a T Lf) (hU : IsCompact U)
    {g : E → ℝ} (hg : Continuous g) (ht : t ∈ Icc a T) (x : E) :
    BddBelow ((fun u ↦ g (controlFlow f T t x u)) ''
      {u : ℝ → U₀ | IsAdmissibleControlOn U t T u}) := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := hf.exists_bound_zero hU
  let R₁ : ℝ := ‖x‖ + (M₀ + Lf * ‖x‖) * (T - a) * Real.exp (Lf * (T - a))
  have hcomp : IsCompact (g '' Metric.closedBall (0 : E) R₁) :=
    (isCompact_closedBall (0 : E) R₁).image hg
  obtain ⟨m, hm⟩ := hcomp.bddBelow
  refine ⟨m, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  refine hm ⟨controlFlow f T t x u, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_controlFlow_le_radius hf hU hM₀_nn hM₀ ht hu
    (by simp [Metric.mem_closedBall, dist_zero_right])

/-- Suboptimality inequality along any admissible control segment `u₁` on `[t₁, t₂]`:
`controlMayerValue f U T g t₁ x ≤ controlMayerValue f U T g t₂ (controlFlow f t₂ t₁ x u₁)`. -/
theorem controlMayerValue_le_flow_step {f : ℝ → E → U₀ → E} {U : Set U₀}
    {a T Lf t₁ t₂ : ℝ} {u₁ : ℝ → U₀}
    (hf : IsControlFlowFieldOn f U a T Lf) (hU : IsCompact U) (hUne : U.Nonempty)
    {g : E → ℝ} (hg : Continuous g)
    (hat₁ : a ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T)
    (hu₁ : IsAdmissibleControlOn U t₁ t₂ u₁) (x : E) :
    controlMayerValue f U T g t₁ x ≤
      controlMayerValue f U T g t₂ (controlFlow f t₂ t₁ x u₁) := by
  have ht₁ : t₁ ∈ Icc a T := ⟨hat₁, ht₁₂.trans ht₂T⟩
  have ht₂ : t₂ ∈ Icc a T := ⟨hat₁.trans ht₁₂, ht₂T⟩
  rw [le_controlMayerValue_iff hUne (bddBelow_image_controlMayer hf hU hg ht₂ _)]
  intro u₂ hu₂
  let u : ℝ → U₀ := fun τ ↦ if τ ≤ t₂ then u₁ τ else u₂ τ
  have hu : IsAdmissibleControlOn U t₁ T u := hu₁.piecewise ht₁₂ ht₂T hu₂
  have hflow := controlFlow_piecewise ht₁₂ ht₂T (hf.mono hat₁ (ht₁₂.trans ht₂T) le_rfl) hU
    hu₁ hu₂ x
  rw [← hflow]
  exact controlMayerValue_le (bddBelow_image_controlMayer hf hU hg ht₁ x) hu

/-- **Bellman Dynamic Programming Principle** for `controlMayerValue` along `a ≤ t₁ ≤ t₂ ≤ T`:
`controlMayerValue f U T g t₁ x =`
`  sInf ((fun u₁ ↦ controlMayerValue f U T g t₂ (controlFlow f t₂ t₁ x u₁)) ''`
`    {u₁ | IsAdmissibleControlOn U t₁ t₂ u₁})`. -/
theorem controlMayerValue_eq_sInf_step {f : ℝ → E → U₀ → E} {U : Set U₀}
    {a T Lf t₁ t₂ : ℝ}
    (hf : IsControlFlowFieldOn f U a T Lf) (hU : IsCompact U) (hUne : U.Nonempty)
    {g : E → ℝ} (hg : Continuous g)
    (hat₁ : a ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T) (x : E) :
    controlMayerValue f U T g t₁ x =
      sInf ((fun u₁ ↦ controlMayerValue f U T g t₂ (controlFlow f t₂ t₁ x u₁)) ''
        {u₁ : ℝ → U₀ | IsAdmissibleControlOn U t₁ t₂ u₁}) := by
  have ⟨u₀, hu₀⟩ := hUne
  have ht₁ : t₁ ∈ Icc a T := ⟨hat₁, ht₁₂.trans ht₂T⟩
  have ht₂ : t₂ ∈ Icc a T := ⟨hat₁.trans ht₁₂, ht₂T⟩
  have hne : ((fun u₁ ↦ controlMayerValue f U T g t₂ (controlFlow f t₂ t₁ x u₁)) ''
      {u₁ : ℝ → U₀ | IsAdmissibleControlOn U t₁ t₂ u₁}).Nonempty :=
    ⟨_, ⟨fun _ ↦ u₀, isAdmissibleControlOn_const t₁ t₂ hu₀, rfl⟩⟩
  have hlow : controlMayerValue f U T g t₁ x ≤
      sInf ((fun u₁ ↦ controlMayerValue f U T g t₂ (controlFlow f t₂ t₁ x u₁)) ''
        {u₁ : ℝ → U₀ | IsAdmissibleControlOn U t₁ t₂ u₁}) := by
    refine le_csInf hne ?_
    rintro _ ⟨u₁, hu₁, rfl⟩
    exact controlMayerValue_le_flow_step hf hU hUne hg hat₁ ht₁₂ ht₂T hu₁ x
  have hbdd : BddBelow ((fun u₁ ↦ controlMayerValue f U T g t₂ (controlFlow f t₂ t₁ x u₁)) ''
      {u₁ : ℝ → U₀ | IsAdmissibleControlOn U t₁ t₂ u₁}) := by
    refine ⟨controlMayerValue f U T g t₁ x, ?_⟩
    rintro _ ⟨u₁, hu₁, rfl⟩
    exact controlMayerValue_le_flow_step hf hU hUne hg hat₁ ht₁₂ ht₂T hu₁ x
  refine le_antisymm hlow ?_
  rw [le_controlMayerValue_iff hUne (bddBelow_image_controlMayer hf hU hg ht₁ x)]
  intro u hu
  have hcomp := controlFlow_comp (hf.mono hat₁ (ht₁₂.trans ht₂T) le_rfl) hU hu
    (left_mem_Icc.mpr (ht₁₂.trans ht₂T)) ⟨ht₁₂, ht₂T⟩ (right_mem_Icc.mpr (ht₁₂.trans ht₂T)) x
  have hstep : sInf ((fun u₁ ↦ controlMayerValue f U T g t₂ (controlFlow f t₂ t₁ x u₁)) ''
      {u₁ : ℝ → U₀ | IsAdmissibleControlOn U t₁ t₂ u₁}) ≤
      controlMayerValue f U T g t₂ (controlFlow f t₂ t₁ x u) :=
    csInf_le hbdd ⟨u, hu.mono le_rfl ht₂T, rfl⟩
  have htail := controlMayerValue_le
    (bddBelow_image_controlMayer hf hU hg ht₂ (controlFlow f t₂ t₁ x u)) (hu.mono ht₁₂ le_rfl)
  rw [hcomp] at htail
  exact hstep.trans htail

private lemma abs_sInf_image_sub_const_le {α : Type*} {S : Set α} (hSne : S.Nonempty)
    {φ : α → ℝ} {c C : ℝ} (hC : ∀ a ∈ S, |φ a - c| ≤ C) :
    |sInf (φ '' S) - c| ≤ C := by
  have hbdd : BddBelow (φ '' S) :=
    ⟨c - C, by rintro _ ⟨a, ha, rfl⟩; linarith [(abs_le.mp (hC a ha)).1]⟩
  have hconst : (fun _ : α ↦ c) '' S = {c} := hSne.image_const c
  simpa [hconst] using
    abs_sInf_sub_sInf_le hSne hbdd (by rw [hconst]; exact bddBelow_singleton) hC

/-- Joint space-time continuity of `controlMayerValue f U T g` on `[a, T] × E` when `E` is
proper, `U` is nonempty and compact, and `g` is continuous. -/
theorem continuousOn_controlMayerValue {f : ℝ → E → U₀ → E} {U : Set U₀} {a T Lf : ℝ}
    (hf : IsControlFlowFieldOn f U a T Lf) (hU : IsCompact U) (hUne : U.Nonempty)
    {g : E → ℝ} (hg : Continuous g) :
    ContinuousOn (Function.uncurry (controlMayerValue f U T g)) (Icc a T ×ˢ Set.univ) := by
  have ⟨u₀, hu₀⟩ := hUne
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := hf.exists_bound_zero hU
  rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let R : ℝ := ‖x₀‖ + 1
  let C_exp : ℝ := Real.exp (Lf * (T - a))
  let R₁ : ℝ := R + (M₀ + Lf * R) * (T - a) * C_exp
  have hC_exp_ge : 1 ≤ C_exp := Real.one_le_exp (mul_nonneg hf.lip_nonneg (sub_nonneg.mpr hf.le))
  have hC_exp_pos : 0 < C_exp := lt_of_lt_of_le zero_lt_one hC_exp_ge
  have huc : UniformContinuousOn g (Metric.closedBall (0 : E) R₁) :=
    (isCompact_closedBall (0 : E) R₁).uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δg, hδg_pos, hδg⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 3) (by positivity)
  let δx : ℝ := min 1 (δg / C_exp)
  have hδx_pos : 0 < δx := lt_min one_pos (div_pos hδg_pos hC_exp_pos)
  have hspatial : ∀ t ∈ Icc a T, ∀ x : E, ‖x - x₀‖ < δx →
      |controlMayerValue f U T g t x - controlMayerValue f U T g t x₀| ≤ ε / 3 := by
    intro t ht x hdx
    have hx_mem : x ∈ Metric.closedBall (0 : E) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have := norm_sub_norm_le x x₀
      linarith [hdx.trans_le (min_le_left _ _)]
    have hx₀_mem : x₀ ∈ Metric.closedBall (0 : E) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hne : {u : ℝ → U₀ | IsAdmissibleControlOn U t T u}.Nonempty :=
      ⟨fun _ ↦ u₀, isAdmissibleControlOn_const t T hu₀⟩
    rw [controlMayerValue_apply, controlMayerValue_apply]
    refine abs_sInf_sub_sInf_le hne
      (by simpa [controlMayerValue_apply] using bddBelow_image_controlMayer hf hU hg ht x)
      (by simpa [controlMayerValue_apply] using bddBelow_image_controlMayer hf hU hg ht x₀)
      fun u hu ↦ ?_
    have hmx : controlFlow f T t x u ∈ Metric.closedBall (0 : E) R₁ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_controlFlow_le_radius hf hU hM₀_nn hM₀ ht hu hx_mem
    have hmx₀ : controlFlow f T t x₀ u ∈ Metric.closedBall (0 : E) R₁ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_controlFlow_le_radius hf hU hM₀_nn hM₀ ht hu hx₀_mem
    have hflow := norm_controlFlow_sub_le (hf.mono ht.1 ht.2 le_rfl) hU hu
      (right_mem_Icc.mpr ht.2) (left_mem_Icc.mpr ht.2) x x₀
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2)] at hflow
    have hexp_t : Real.exp (Lf * (T - t)) ≤ C_exp :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hf.lip_nonneg)
    have hdist_flow : dist (controlFlow f T t x u) (controlFlow f T t x₀ u) < δg := by
      rw [dist_eq_norm]
      calc ‖controlFlow f T t x u - controlFlow f T t x₀ u‖
        _ ≤ Real.exp (Lf * (T - t)) * ‖x - x₀‖ := hflow
        _ ≤ C_exp * ‖x - x₀‖ := mul_le_mul_of_nonneg_right hexp_t (norm_nonneg _)
        _ < C_exp * (δg / C_exp) :=
            mul_lt_mul_of_pos_left (hdx.trans_le (min_le_right _ _)) hC_exp_pos
        _ = δg := mul_div_cancel₀ _ hC_exp_pos.ne'
    exact (hδg _ hmx _ hmx₀ hdist_flow).le
  let K_v : ℝ := (M₀ + Lf * ‖x₀‖) * C_exp + 1
  have hK_v_pos : 0 < K_v := by positivity [hf.lip_nonneg]
  let δt : ℝ := δx / K_v
  have hδt_pos : 0 < δt := div_pos hδx_pos hK_v_pos
  refine ⟨min δt δx, lt_min hδt_pos hδx_pos, ?_⟩
  rintro ⟨t, x⟩ ⟨ht, _⟩ hdist
  have hdt : |t - t₀| < δt := by
    have h : dist t t₀ ≤ dist (t, x) (t₀, x₀) := le_max_left _ _
    simpa [Prod.dist_eq, Real.dist_eq] using h.trans_lt (hdist.trans_le (min_le_left _ _))
  have hdx : ‖x - x₀‖ < δx := by
    have h : dist x x₀ ≤ dist (t, x) (t₀, x₀) := le_max_right _ _
    simpa [Prod.dist_eq, dist_eq_norm] using h.trans_lt (hdist.trans_le (min_le_right _ _))
  have htime_le : ∀ t₁ t₂ : ℝ, t₁ ∈ Icc a T → t₂ ∈ Icc a T → t₁ ≤ t₂ → t₂ - t₁ < δt →
      |controlMayerValue f U T g t₂ x₀ - controlMayerValue f U T g t₁ x₀| ≤ ε / 3 := by
    intro t₁ t₂ ht₁ ht₂ hle hdiff
    rw [controlMayerValue_eq_sInf_step hf hU hUne hg ht₁.1 hle ht₂.2 x₀, abs_sub_comm]
    have hne : {u₁ : ℝ → U₀ | IsAdmissibleControlOn U t₁ t₂ u₁}.Nonempty :=
      ⟨fun _ ↦ u₀, isAdmissibleControlOn_const t₁ t₂ hu₀⟩
    refine abs_sInf_image_sub_const_le hne fun u₁ hu₁ ↦ ?_
    have hdisp := norm_controlFlow_sub_initial_le (hf.mono ht₁.1 hle ht₂.2) hU hu₁ hM₀_nn
      (fun s hs v hv ↦ hM₀ s (Icc_subset_Icc ht₁.1 ht₂.2 hs) v hv)
      (right_mem_Icc.mpr hle) (left_mem_Icc.mpr hle) x₀
    have hexp_le : Real.exp (Lf * |t₂ - t₁|) ≤ C_exp :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith [ht₁.1, ht₂.2]) hf.lip_nonneg)
    have hcoeff_nn : 0 ≤ M₀ + Lf * ‖x₀‖ :=
      add_nonneg hM₀_nn (mul_nonneg hf.lip_nonneg (norm_nonneg x₀))
    have hdx₁ : ‖controlFlow f t₂ t₁ x₀ u₁ - x₀‖ < δx := by
      calc ‖controlFlow f t₂ t₁ x₀ u₁ - x₀‖
        _ ≤ (M₀ + Lf * ‖x₀‖) * |t₂ - t₁| * Real.exp (Lf * |t₂ - t₁|) := hdisp
        _ ≤ (M₀ + Lf * ‖x₀‖) * |t₂ - t₁| * C_exp :=
            mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hcoeff_nn (abs_nonneg _))
        _ ≤ K_v * |t₂ - t₁| := by
            have : (M₀ + Lf * ‖x₀‖) * C_exp ≤ K_v := by linarith
            nlinarith [abs_nonneg (t₂ - t₁)]
        _ < K_v * δt := mul_lt_mul_of_pos_left
            (by simpa [abs_of_nonneg (sub_nonneg.mpr hle)] using hdiff) hK_v_pos
        _ = δx := mul_div_cancel₀ _ hK_v_pos.ne'
    exact hspatial t₂ ht₂ _ hdx₁
  have htime : |controlMayerValue f U T g t x₀ - controlMayerValue f U T g t₀ x₀| ≤ ε / 3 := by
    rcases le_total t₀ t with hle | hle
    · exact htime_le t₀ t ht₀ ht hle (by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hdt)
    · rw [abs_sub_comm]
      exact htime_le t t₀ ht ht₀ hle
        (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hdt)
  rw [Real.dist_eq]
  have hsp := hspatial t ht x hdx
  have htri := abs_sub_le (controlMayerValue f U T g t x)
    (controlMayerValue f U T g t x₀) (controlMayerValue f U T g t₀ x₀)
  change |controlMayerValue f U T g t x - controlMayerValue f U T g t₀ x₀| < ε
  linarith

end ProperDomain

end ValueRegularity

end MayerValue

/-! ### 3. Backward HJB Viscosity Solutions -/

section ViscositySolutions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Crandall–Lions backward HJB viscosity supersolution** on `Ω ⊆ ℝ × H` for Hamiltonian
`Hfun : ℝ → H → H → ℝ`: for every `C¹` test function `ξ` on `Ω` and every `(t₀, x₀) ∈ Ω` at
which `v - ξ` attains a local minimum on `Ω`,
`0 ≤ -∂_t ξ(t₀, x₀) + Hfun t₀ x₀ (∇_x ξ(t₀, x₀))`. -/
def IsBackwardHJBViscositySupersolOn (Hfun : ℝ → H → H → ℝ) (Ω : Set (ℝ × H))
    (v : ℝ → H → ℝ) : Prop :=
  ∀ ξ : ℝ × H → ℝ, ContDiffOn ℝ 1 ξ Ω → ∀ p ∈ Ω,
    IsLocalMinOn (fun q : ℝ × H ↦ v q.1 q.2 - ξ q) Ω p →
    0 ≤ -deriv (fun τ ↦ ξ (τ, p.2)) p.1 +
      Hfun p.1 p.2 (gradient (fun x ↦ ξ (p.1, x)) p.2)

/-- Definitional unfolding of `Dynamics.IsBackwardHJBViscositySupersolOn`. -/
theorem isBackwardHJBViscositySupersolOn_def (Hfun : ℝ → H → H → ℝ) (Ω : Set (ℝ × H))
    (v : ℝ → H → ℝ) :
    IsBackwardHJBViscositySupersolOn Hfun Ω v =
      (∀ ξ : ℝ × H → ℝ, ContDiffOn ℝ 1 ξ Ω → ∀ p ∈ Ω,
        IsLocalMinOn (fun q : ℝ × H ↦ v q.1 q.2 - ξ q) Ω p →
        0 ≤ -deriv (fun τ ↦ ξ (τ, p.2)) p.1 +
          Hfun p.1 p.2 (gradient (fun x ↦ ξ (p.1, x)) p.2)) := by
  rfl

/-- Logical characterization of `Dynamics.IsBackwardHJBViscositySupersolOn`. -/
@[simp, grind =]
theorem isBackwardHJBViscositySupersolOn_iff {Hfun : ℝ → H → H → ℝ} {Ω : Set (ℝ × H)}
    {v : ℝ → H → ℝ} :
    IsBackwardHJBViscositySupersolOn Hfun Ω v ↔
      ∀ ξ : ℝ × H → ℝ, ContDiffOn ℝ 1 ξ Ω → ∀ p ∈ Ω,
        IsLocalMinOn (fun q : ℝ × H ↦ v q.1 q.2 - ξ q) Ω p →
        0 ≤ -deriv (fun τ ↦ ξ (τ, p.2)) p.1 +
          Hfun p.1 p.2 (gradient (fun x ↦ ξ (p.1, x)) p.2) := by
  rfl

/-- **Crandall–Lions backward HJB viscosity subsolution** on `Ω ⊆ ℝ × H` for Hamiltonian
`Hfun : ℝ → H → H → ℝ`: for every `C¹` test function `ξ` on `Ω` and every `(t₀, x₀) ∈ Ω` at
which `v - ξ` attains a local maximum on `Ω`,
`-∂_t ξ(t₀, x₀) + Hfun t₀ x₀ (∇_x ξ(t₀, x₀)) ≤ 0`. -/
def IsBackwardHJBViscositySubsolOn (Hfun : ℝ → H → H → ℝ) (Ω : Set (ℝ × H))
    (v : ℝ → H → ℝ) : Prop :=
  ∀ ξ : ℝ × H → ℝ, ContDiffOn ℝ 1 ξ Ω → ∀ p ∈ Ω,
    IsLocalMaxOn (fun q : ℝ × H ↦ v q.1 q.2 - ξ q) Ω p →
    -deriv (fun τ ↦ ξ (τ, p.2)) p.1 +
      Hfun p.1 p.2 (gradient (fun x ↦ ξ (p.1, x)) p.2) ≤ 0

/-- Definitional unfolding of `Dynamics.IsBackwardHJBViscositySubsolOn`. -/
theorem isBackwardHJBViscositySubsolOn_def (Hfun : ℝ → H → H → ℝ) (Ω : Set (ℝ × H))
    (v : ℝ → H → ℝ) :
    IsBackwardHJBViscositySubsolOn Hfun Ω v =
      (∀ ξ : ℝ × H → ℝ, ContDiffOn ℝ 1 ξ Ω → ∀ p ∈ Ω,
        IsLocalMaxOn (fun q : ℝ × H ↦ v q.1 q.2 - ξ q) Ω p →
        -deriv (fun τ ↦ ξ (τ, p.2)) p.1 +
          Hfun p.1 p.2 (gradient (fun x ↦ ξ (p.1, x)) p.2) ≤ 0) := by
  rfl

/-- Logical characterization of `Dynamics.IsBackwardHJBViscositySubsolOn`. -/
@[simp, grind =]
theorem isBackwardHJBViscositySubsolOn_iff {Hfun : ℝ → H → H → ℝ} {Ω : Set (ℝ × H)}
    {v : ℝ → H → ℝ} :
    IsBackwardHJBViscositySubsolOn Hfun Ω v ↔
      ∀ ξ : ℝ × H → ℝ, ContDiffOn ℝ 1 ξ Ω → ∀ p ∈ Ω,
        IsLocalMaxOn (fun q : ℝ × H ↦ v q.1 q.2 - ξ q) Ω p →
        -deriv (fun τ ↦ ξ (τ, p.2)) p.1 +
          Hfun p.1 p.2 (gradient (fun x ↦ ξ (p.1, x)) p.2) ≤ 0 := by
  rfl

/-- **Crandall–Lions backward HJB viscosity solution** on `Ω ⊆ ℝ × H`: simultaneous viscosity
supersolution and subsolution. -/
def IsBackwardHJBViscositySolOn (Hfun : ℝ → H → H → ℝ) (Ω : Set (ℝ × H))
    (v : ℝ → H → ℝ) : Prop :=
  IsBackwardHJBViscositySupersolOn Hfun Ω v ∧ IsBackwardHJBViscositySubsolOn Hfun Ω v

/-- Definitional unfolding of `Dynamics.IsBackwardHJBViscositySolOn`. -/
theorem isBackwardHJBViscositySolOn_def (Hfun : ℝ → H → H → ℝ) (Ω : Set (ℝ × H))
    (v : ℝ → H → ℝ) :
    IsBackwardHJBViscositySolOn Hfun Ω v =
      (IsBackwardHJBViscositySupersolOn Hfun Ω v ∧ IsBackwardHJBViscositySubsolOn Hfun Ω v) := by
  rfl

/-- Logical characterization of `Dynamics.IsBackwardHJBViscositySolOn`. -/
@[simp, grind =]
theorem isBackwardHJBViscositySolOn_iff {Hfun : ℝ → H → H → ℝ} {Ω : Set (ℝ × H)}
    {v : ℝ → H → ℝ} :
    IsBackwardHJBViscositySolOn Hfun Ω v ↔
      IsBackwardHJBViscositySupersolOn Hfun Ω v ∧ IsBackwardHJBViscositySubsolOn Hfun Ω v := by
  rfl

private lemma deriv_and_gradient_eq_of_hasFDerivAt {ξ : ℝ × H → ℝ} {L : (ℝ × H) →L[ℝ] ℝ}
    {p : ℝ × H} (hξ : HasFDerivAt ξ L p) :
    deriv (fun τ ↦ ξ (τ, p.2)) p.1 = L ((1 : ℝ), (0 : H)) ∧
      gradient (fun x ↦ ξ (p.1, x)) p.2 =
        (InnerProductSpace.toDual ℝ H).symm (L.comp (ContinuousLinearMap.inr ℝ ℝ H)) := by
  refine ⟨?_, ?_⟩
  · have hline : HasDerivAt (fun τ : ℝ ↦ (τ, p.2)) ((1 : ℝ), (0 : H)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    simpa [Function.comp_def] using (hξ.comp_hasDerivAt p.1 hline).deriv
  · have hline : HasFDerivAt (fun x : H ↦ (p.1, x)) (ContinuousLinearMap.inr ℝ ℝ H) p.2 := by
      have h1 : HasFDerivAt (fun _ : H ↦ p.1) (0 : H →L[ℝ] ℝ) p.2 := hasFDerivAt_const p.1 p.2
      have h2 : HasFDerivAt (fun x : H ↦ x) (ContinuousLinearMap.id ℝ H) p.2 :=
        hasFDerivAt_id p.2
      convert h1.prodMk h2 using 1
      ext x <;> simp
    have hf : fderiv ℝ (fun x ↦ ξ (p.1, x)) p.2 = L.comp (ContinuousLinearMap.inr ℝ ℝ H) := by
      simpa [Function.comp_def] using (hξ.comp p.2 hline).fderiv
    simp [gradient, hf]

private lemma spaceTime_fderiv_apply {ξ : ℝ × H → ℝ} {p : ℝ × H}
    (hξ : DifferentiableAt ℝ ξ p) (v : H) :
    fderiv ℝ ξ p ((1 : ℝ), v) =
      deriv (fun τ ↦ ξ (τ, p.2)) p.1 + ⟪gradient (fun x ↦ ξ (p.1, x)) p.2, v⟫_ℝ := by
  obtain ⟨ht, hs⟩ := deriv_and_gradient_eq_of_hasFDerivAt hξ.hasFDerivAt
  have hspace : fderiv ℝ ξ p ((0 : ℝ), v) = ⟪gradient (fun x ↦ ξ (p.1, x)) p.2, v⟫_ℝ := by
    rw [hs, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := H),
      LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hsplit : ((1 : ℝ), v) = ((1 : ℝ), (0 : H)) + ((0 : ℝ), v) := by ext <;> simp
  rw [hsplit, map_add, ht, hspace]

private lemma exists_global_contDiff_lower_support {v ξ : ℝ × H → ℝ} {Ω' : Set (ℝ × H)}
    {p : ℝ × H} (hΩ' : IsOpen Ω') (hξ : ContDiffOn ℝ 1 ξ Ω') (hp : p ∈ Ω')
    (hmin : IsLocalMinOn (fun q ↦ v q - ξ q) Ω' p) :
    ∃ η : ℝ × H → ℝ, ContDiff ℝ 1 η ∧ HasFDerivAt η (fderiv ℝ ξ p) p ∧
      IsLocalMin (fun q ↦ v q - η q) p := by
  have hξ_at : ContDiffAt ℝ 1 ξ p := hξ.contDiffAt (hΩ'.mem_nhds hp)
  have hξ_deriv : HasFDerivAt ξ (fderiv ℝ ξ p) p :=
    (hξ_at.differentiableAt one_ne_zero).hasFDerivAt
  have hmin_nhds : IsLocalMin (fun q ↦ v q - ξ q) p :=
    hmin.filter_mono (nhdsWithin_eq_nhds.mpr (hΩ'.mem_nhds hp)).ge
  have hfrechet :
      fderiv ℝ ξ p ∈ VariationalAnalysis.frechetSubdiff (fun q ↦ (v q : EReal)) p := by
    rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff]
    intro ε hε
    filter_upwards [hmin_nhds, hξ_deriv.isLittleO.bound hε] with q hqmin hqerr
    change v p - ξ p ≤ v q - ξ q at hqmin
    rw [Real.norm_eq_abs] at hqerr
    linarith [(abs_le.mp hqerr).1]
  let e : WithLp 2 (ℝ × H) ≃L[ℝ] ℝ × H := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H
  have hfrechet_lp : (fderiv ℝ ξ p).comp (e : WithLp 2 (ℝ × H) →L[ℝ] ℝ × H) ∈
      VariationalAnalysis.frechetSubdiff (fun w ↦ (v (e w) : EReal)) (e.symm p) := by
    have hcomp := (VariationalAnalysis.mem_frechetSubdiff_comp_continuousLinearEquiv
      (φ := fun q ↦ (v q : EReal)) e (x := e.symm p) (ξ := fderiv ℝ ξ p)).mpr
      (by simpa [e] using hfrechet)
    simpa [Function.comp_def] using hcomp
  let d : WithLp 2 (ℝ × H) := (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × H))).symm
    ((fderiv ℝ ξ p).comp (e : WithLp 2 (ℝ × H) →L[ℝ] ℝ × H))
  have hd_mem : d ∈ VariationalAnalysis.innerFrechetSubdiff
      (fun w ↦ (v (e w) : EReal)) (e.symm p) := by
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff]
    have hdual : innerSL ℝ d = (fderiv ℝ ξ p).comp (e : WithLp 2 (ℝ × H) →L[ℝ] ℝ × H) := by
      ext w
      change InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × H)) d w = _
      simp [d]
    rwa [hdual]
  obtain ⟨U, h, hU, hh_c1, hh_eq, hh_grad, hh_le⟩ :=
    (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_contDiff
      (f := fun w ↦ (v (e w) : EReal)) (EReal.coe_ne_bot _) (EReal.coe_ne_top _)).mp hd_mem
  refine ⟨fun q ↦ h (e.symm q), hh_c1.comp e.symm.contDiff, ?_, ?_⟩
  · have hcomp := (hasGradientAt_iff_hasFDerivAt.mp hh_grad).comp p e.symm.hasFDerivAt
    have heq : (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × H)) d).comp
        (e.symm : (ℝ × H) →L[ℝ] WithLp 2 (ℝ × H)) = fderiv ℝ ξ p := by
      ext q <;> simp [d]
    rwa [heq] at hcomp
  · change ∀ᶠ q in 𝓝 p, v p - h (e.symm p) ≤ v q - h (e.symm q)
    filter_upwards [e.symm.continuous.continuousAt.preimage_mem_nhds hU] with q hq
    have hle := hh_le (e.symm q) hq
    rw [EReal.coe_le_coe_iff] at hle
    simp only [EReal.toReal_coe, ContinuousLinearEquiv.apply_symm_apply] at hh_eq hle
    linarith

/-- Open-domain restriction (locality) for `Dynamics.IsBackwardHJBViscositySupersolOn`. -/
theorem IsBackwardHJBViscositySupersolOn.mono {Hfun : ℝ → H → H → ℝ} {Ω Ω' : Set (ℝ × H)}
    {v : ℝ → H → ℝ} (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω)
    (hv : IsBackwardHJBViscositySupersolOn Hfun Ω v) :
    IsBackwardHJBViscositySupersolOn Hfun Ω' v := by
  intro ξ hξ p hp hmin
  obtain ⟨η, hη_c1, hη_deriv, hη_min⟩ :=
    exists_global_contDiff_lower_support hΩ' hξ hp hmin
  have hη_pde := hv η hη_c1.contDiffOn p (hsub hp) (hη_min.filter_mono nhdsWithin_le_nhds)
  have hξ_deriv : HasFDerivAt ξ (fderiv ℝ ξ p) p :=
    ((hξ.contDiffAt (hΩ'.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨ht_η, hs_η⟩ := deriv_and_gradient_eq_of_hasFDerivAt hη_deriv
  obtain ⟨ht_ξ, hs_ξ⟩ := deriv_and_gradient_eq_of_hasFDerivAt hξ_deriv
  simpa only [ht_η, hs_η, ← ht_ξ, ← hs_ξ] using hη_pde

/-- Open-domain restriction (locality) for `Dynamics.IsBackwardHJBViscositySubsolOn`. -/
theorem IsBackwardHJBViscositySubsolOn.mono {Hfun : ℝ → H → H → ℝ} {Ω Ω' : Set (ℝ × H)}
    {v : ℝ → H → ℝ} (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω)
    (hv : IsBackwardHJBViscositySubsolOn Hfun Ω v) :
    IsBackwardHJBViscositySubsolOn Hfun Ω' v := by
  intro ξ hξ p hp hmax
  have hmin : IsLocalMinOn (fun q : ℝ × H ↦ (-v q.1 q.2) - (-ξ q)) Ω' p := by
    change ∀ᶠ q in 𝓝[Ω'] p, -v p.1 p.2 - -ξ p ≤ -v q.1 q.2 - -ξ q
    filter_upwards [hmax] with q hq
    change v q.1 q.2 - ξ q ≤ v p.1 p.2 - ξ p at hq
    linarith
  obtain ⟨η₀, hη₀_c1, hη₀_deriv, hη₀_min⟩ :=
    exists_global_contDiff_lower_support hΩ' hξ.neg hp hmin
  let η : ℝ × H → ℝ := fun q ↦ -η₀ q
  have hη_deriv : HasFDerivAt η (fderiv ℝ ξ p) p := by
    have hξ_at : HasFDerivAt ξ (fderiv ℝ ξ p) p :=
      ((hξ.contDiffAt (hΩ'.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
    have hneg_ξ : HasFDerivAt (fun x ↦ -ξ x) (-fderiv ℝ ξ p) p := hξ_at.neg
    have h1 := hη₀_deriv.neg
    rwa [hneg_ξ.fderiv, neg_neg] at h1
  have hη_max : IsLocalMaxOn (fun q : ℝ × H ↦ v q.1 q.2 - η q) Ω p := by
    have hloc : IsLocalMax (fun q : ℝ × H ↦ v q.1 q.2 - η q) p := by
      change ∀ᶠ q in 𝓝 p, v q.1 q.2 - -η₀ q ≤ v p.1 p.2 - -η₀ p
      filter_upwards [hη₀_min] with q hq
      change -v p.1 p.2 - η₀ p ≤ -v q.1 q.2 - η₀ q at hq
      linarith
    exact hloc.filter_mono nhdsWithin_le_nhds
  have hη_pde := hv η hη₀_c1.neg.contDiffOn p (hsub hp) hη_max
  have hξ_deriv : HasFDerivAt ξ (fderiv ℝ ξ p) p :=
    ((hξ.contDiffAt (hΩ'.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨ht_η, hs_η⟩ := deriv_and_gradient_eq_of_hasFDerivAt hη_deriv
  obtain ⟨ht_ξ, hs_ξ⟩ := deriv_and_gradient_eq_of_hasFDerivAt hξ_deriv
  simpa only [ht_η, hs_η, ← ht_ξ, ← hs_ξ] using hη_pde

/-- Open-domain restriction (locality) for `Dynamics.IsBackwardHJBViscositySolOn`. -/
theorem IsBackwardHJBViscositySolOn.mono {Hfun : ℝ → H → H → ℝ} {Ω Ω' : Set (ℝ × H)}
    {v : ℝ → H → ℝ} (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω)
    (hv : IsBackwardHJBViscositySolOn Hfun Ω v) :
    IsBackwardHJBViscositySolOn Hfun Ω' v :=
  ⟨hv.1.mono hΩ' hsub, hv.2.mono hΩ' hsub⟩

private lemma deriv_and_gradient_eq_of_fderiv_eq {v : ℝ → H → ℝ} {ξ : ℝ × H → ℝ}
    {Ω : Set (ℝ × H)} {p : ℝ × H} (hΩ : IsOpen Ω) (hv : ContDiffOn ℝ 1 (Function.uncurry v) Ω)
    (hξ : ContDiffOn ℝ 1 ξ Ω) (hp : p ∈ Ω)
    (heq : fderiv ℝ (Function.uncurry v) p = fderiv ℝ ξ p) :
    deriv (fun τ ↦ ξ (τ, p.2)) p.1 = deriv (fun τ ↦ v τ p.2) p.1 ∧
      gradient (fun x ↦ ξ (p.1, x)) p.2 = gradient (v p.1) p.2 := by
  have hv_at := ((hv.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have hξ_at := ((hξ.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨ht_v, hs_v⟩ := deriv_and_gradient_eq_of_hasFDerivAt hv_at
  obtain ⟨ht_ξ, hs_ξ⟩ := deriv_and_gradient_eq_of_hasFDerivAt hξ_at
  exact ⟨by rw [ht_ξ, ← heq, ← ht_v]; rfl, by rw [hs_ξ, ← heq, ← hs_v]; rfl⟩

/-- A `C¹` function on an open set `Ω` with `0 ≤ hjbResidual Hfun v` on `Ω` is a backward HJB
viscosity supersolution on `Ω`. -/
theorem isBackwardHJBViscositySupersolOn_of_contDiffOn {Hfun : ℝ → H → H → ℝ} {Ω : Set (ℝ × H)}
    {v : ℝ → H → ℝ} (hΩ : IsOpen Ω) (hv : ContDiffOn ℝ 1 (Function.uncurry v) Ω)
    (hpde : ∀ p ∈ Ω, 0 ≤ hjbResidual Hfun v p.1 p.2) :
    IsBackwardHJBViscositySupersolOn Hfun Ω v := by
  intro ξ hξ p hp hmin
  have hv_at := ((hv.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have hξ_at := ((hξ.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have hloc : IsLocalMin (fun q ↦ Function.uncurry v q - ξ q) p :=
    hmin.filter_mono (nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hp)).ge
  have heq : fderiv ℝ (Function.uncurry v) p = fderiv ℝ ξ p :=
    sub_eq_zero.mp (hloc.hasFDerivAt_eq_zero (hv_at.sub hξ_at))
  obtain ⟨ht_eq, hs_eq⟩ := deriv_and_gradient_eq_of_fderiv_eq hΩ hv hξ hp heq
  have hres := hpde p hp
  rw [hjbResidual_apply] at hres
  rwa [ht_eq, hs_eq]

/-- A `C¹` function on an open set `Ω` with `hjbResidual Hfun v ≤ 0` on `Ω` is a backward HJB
viscosity subsolution on `Ω`. -/
theorem isBackwardHJBViscositySubsolOn_of_contDiffOn {Hfun : ℝ → H → H → ℝ} {Ω : Set (ℝ × H)}
    {v : ℝ → H → ℝ} (hΩ : IsOpen Ω) (hv : ContDiffOn ℝ 1 (Function.uncurry v) Ω)
    (hpde : ∀ p ∈ Ω, hjbResidual Hfun v p.1 p.2 ≤ 0) :
    IsBackwardHJBViscositySubsolOn Hfun Ω v := by
  intro ξ hξ p hp hmax
  have hv_at := ((hv.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have hξ_at := ((hξ.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have hloc : IsLocalMax (fun q ↦ Function.uncurry v q - ξ q) p :=
    hmax.filter_mono (nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hp)).ge
  have heq : fderiv ℝ (Function.uncurry v) p = fderiv ℝ ξ p :=
    sub_eq_zero.mp (hloc.hasFDerivAt_eq_zero (hv_at.sub hξ_at))
  obtain ⟨ht_eq, hs_eq⟩ := deriv_and_gradient_eq_of_fderiv_eq hΩ hv hξ hp heq
  have hres := hpde p hp
  rw [hjbResidual_apply] at hres
  rwa [ht_eq, hs_eq]

/-- Classical equivalence on open sets `Ω`: a `C¹` function `v` on `Ω` is a backward HJB
viscosity solution on `Ω` iff `hjbResidual Hfun v p.1 p.2 = 0` for all `p ∈ Ω`. -/
theorem isBackwardHJBViscositySolOn_iff_hjbResidual_eq_zero {Hfun : ℝ → H → H → ℝ}
    {Ω : Set (ℝ × H)} {v : ℝ → H → ℝ} (hΩ : IsOpen Ω)
    (hv : ContDiffOn ℝ 1 (Function.uncurry v) Ω) :
    IsBackwardHJBViscositySolOn Hfun Ω v ↔ ∀ p ∈ Ω, hjbResidual Hfun v p.1 p.2 = 0 := by
  refine ⟨fun hsol p hp ↦ ?_, fun hpde ↦ ⟨isBackwardHJBViscositySupersolOn_of_contDiffOn hΩ hv
    fun p hp ↦ (hpde p hp).ge, isBackwardHJBViscositySubsolOn_of_contDiffOn hΩ hv
    fun p hp ↦ (hpde p hp).le⟩⟩
  have hmin : IsLocalMinOn (fun q : ℝ × H ↦ v q.1 q.2 - Function.uncurry v q) Ω p :=
    Eventually.of_forall fun q ↦ by simp [Function.uncurry]
  have hmax : IsLocalMaxOn (fun q : ℝ × H ↦ v q.1 q.2 - Function.uncurry v q) Ω p :=
    Eventually.of_forall fun q ↦ by simp [Function.uncurry]
  have h1 := hsol.1 (Function.uncurry v) hv p hp hmin
  have h2 := hsol.2 (Function.uncurry v) hv p hp hmax
  change 0 ≤ hjbResidual Hfun v p.1 p.2 at h1
  change hjbResidual Hfun v p.1 p.2 ≤ 0 at h2
  linarith

private lemma isBackwardHJBViscositySubsolOn_controlMayerValue {U₀ : Type*}
    [FiniteDimensional ℝ H] [TopologicalSpace U₀] [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → H → U₀ → H} {U : Set U₀} {a T Lf : ℝ} {g : H → ℝ}
    (hf : IsControlFlowFieldOn f U a T Lf) (hU : IsCompact U) (hUne : U.Nonempty)
    (hg : Continuous g) :
    IsBackwardHJBViscositySubsolOn (mayerHamiltonian f U) (Ioo a T ×ˢ Set.univ)
      (controlMayerValue f U T g) := by
  let Ω : Set (ℝ × H) := Ioo a T ×ˢ Set.univ
  have hΩ_open : IsOpen Ω := isOpen_Ioo.prod isOpen_univ
  intro ξ hξ ⟨t₀, x₀⟩ hp hmax
  have ht₀ : t₀ ∈ Ioo a T := hp.1
  have hξ_diff : DifferentiableAt ℝ ξ (t₀, x₀) :=
    (hξ.contDiffAt (hΩ_open.mem_nhds hp)).differentiableAt one_ne_zero
  have hmax_nhds : ∀ᶠ q in 𝓝 (t₀, x₀),
      controlMayerValue f U T g q.1 q.2 - ξ q ≤
        controlMayerValue f U T g t₀ x₀ - ξ (t₀, x₀) :=
    hmax.filter_mono (nhdsWithin_eq_nhds.mpr (hΩ_open.mem_nhds hp)).ge
  rw [mayerHamiltonian_apply]
  have hle_u : ∀ u₀ ∈ U,
      -deriv (fun τ ↦ ξ (τ, x₀)) t₀ +
        ⟪-gradient (fun x ↦ ξ (t₀, x)) x₀, f t₀ x₀ u₀⟫_ℝ ≤ 0 := by
    intro u₀ hu₀
    let u : ℝ → U₀ := fun _ ↦ u₀
    let y : ℝ → H := fun s ↦ controlFlow f s t₀ x₀ u
    have hy_deriv : HasDerivWithinAt y (f t₀ x₀ u₀) (Ici t₀) t₀ :=
      hasDerivWithinAt_controlFlow_right_const hf hU ⟨ht₀.1.le, ht₀.2⟩ x₀ hu₀
    have hy₀ : y t₀ = x₀ := controlFlow_self f t₀ x₀ u
    have hcomp_deriv : HasDerivWithinAt (fun s ↦ ξ (s, y s))
        (fderiv ℝ ξ (t₀, x₀) ((1 : ℝ), f t₀ x₀ u₀)) (Ici t₀) t₀ := by
      have hpair : HasDerivWithinAt (fun s ↦ (s, y s)) ((1 : ℝ), f t₀ x₀ u₀) (Ici t₀) t₀ :=
        (hasDerivWithinAt_id t₀ (Ici t₀)).prodMk hy_deriv
      have hfd : HasFDerivAt ξ (fderiv ℝ ξ (t₀, x₀)) (t₀, y t₀) := by
        rw [hy₀]; exact hξ_diff.hasFDerivAt
      exact hfd.comp_hasDerivWithinAt t₀ hpair
    have hL_eq := spaceTime_fderiv_apply hξ_diff (f t₀ x₀ u₀)
    have htend : Tendsto (fun s ↦ (s, y s)) (𝓝[Ici t₀] t₀) (𝓝 (t₀, x₀)) := by
      have hcont_pair : ContinuousWithinAt (fun s ↦ (s, y s)) (Ici t₀) t₀ :=
        continuousWithinAt_id.prodMk hy_deriv.continuousWithinAt
      change Tendsto (fun s ↦ (s, y s)) (𝓝[Ici t₀] t₀) (𝓝 (t₀, y t₀)) at hcont_pair
      rwa [hy₀] at hcont_pair
    have h_ev_nonneg : ∀ᶠ s in 𝓝[Ioi t₀] t₀,
        0 ≤ (ξ (s, y s) - ξ (t₀, x₀)) / (s - t₀) := by
      have hsub : 𝓝[Ioi t₀] t₀ ≤ 𝓝[Ici t₀] t₀ := nhdsWithin_mono t₀ Ioi_subset_Ici_self
      filter_upwards [hsub (nhdsWithin_le_nhds (Iio_mem_nhds ht₀.2)),
        hsub eventually_mem_nhdsWithin, hsub (htend.eventually hmax_nhds),
        self_mem_nhdsWithin] with s hs_lt hs_ge hs_max hs_gt
      have hval := controlMayerValue_le_flow_step hf hU hUne hg ht₀.1.le hs_ge hs_lt.le
        (isAdmissibleControlOn_const t₀ s hu₀) x₀
      exact div_nonneg (by linarith) (sub_pos.mpr hs_gt).le
    have hsub_oi : Ioi t₀ ⊆ Ici t₀ \ {t₀} := fun s hs ↦ ⟨hs.le, hs.ne'⟩
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hcomp_deriv).mono_left
      (nhdsWithin_mono t₀ hsub_oi)
    have hderiv_nn : 0 ≤ fderiv ℝ ξ (t₀, x₀) ((1 : ℝ), f t₀ x₀ u₀) := by
      refine ge_of_tendsto hslope ?_
      filter_upwards [h_ev_nonneg] with s hs
      simpa [slope_def_field, hy₀] using hs
    rw [hL_eq] at hderiv_nn
    rw [inner_neg_left]
    linarith
  have hsup : mayerHamiltonian f U t₀ x₀ (gradient (fun x ↦ ξ (t₀, x)) x₀) ≤
      deriv (fun τ ↦ ξ (τ, x₀)) t₀ := by
    rw [mayerHamiltonian_apply]
    refine csSup_le (hUne.image _) ?_
    rintro _ ⟨u₀, hu₀, rfl⟩
    linarith [hle_u u₀ hu₀]
  rw [mayerHamiltonian_apply] at hsup
  dsimp only at *
  linarith

private lemma isBackwardHJBViscositySupersolOn_controlMayerValue {U₀ : Type*}
    [FiniteDimensional ℝ H] [TopologicalSpace U₀] [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → H → U₀ → H} {U : Set U₀} {a T Lf : ℝ} {g : H → ℝ}
    (hf : IsControlFlowFieldOn f U a T Lf) (hU : IsCompact U) (hUne : U.Nonempty)
    (hg : Continuous g) :
    IsBackwardHJBViscositySupersolOn (mayerHamiltonian f U) (Ioo a T ×ˢ Set.univ)
      (controlMayerValue f U T g) := by
  let Ω : Set (ℝ × H) := Ioo a T ×ˢ Set.univ
  have hΩ_open : IsOpen Ω := isOpen_Ioo.prod isOpen_univ
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := hf.exists_bound_zero hU
  intro ξ hξ ⟨t₀, x₀⟩ hp hmin
  have ht₀ : t₀ ∈ Ioo a T := hp.1
  by_contra hlt
  push Not at hlt
  let g₀ : H := gradient (fun x ↦ ξ (t₀, x)) x₀
  let D₀ : ℝ := deriv (fun τ ↦ ξ (τ, x₀)) t₀
  let θ : ℝ := -(-D₀ + mayerHamiltonian f U t₀ x₀ g₀) / 2
  have hθ_pos : 0 < θ := by dsimp only [θ, D₀, g₀]; linarith
  have h2θ : ∀ u₀ ∈ U, 2 * θ ≤ D₀ + ⟪g₀, f t₀ x₀ u₀⟫_ℝ := fun u₀ hu₀ ↦ by
    have hle := inner_neg_le_mayerHamiltonian hf hU (Ioo_subset_Icc_self ht₀) x₀ g₀ hu₀
    rw [inner_neg_left] at hle
    dsimp only [θ, D₀, g₀] at *
    linarith
  have hfderiv_cont : ContinuousOn (fderiv ℝ ξ) Ω :=
    hξ.continuousOn_fderiv_of_isOpen hΩ_open le_rfl
  have hdt_cont : ContinuousOn (fun p : ℝ × H ↦ deriv (fun τ ↦ ξ (τ, p.2)) p.1) Ω :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : H))).continuous.comp_continuousOn
      hfderiv_cont).congr fun p hp' ↦ (deriv_and_gradient_eq_of_hasFDerivAt
        ((hξ.contDiffAt (hΩ_open.mem_nhds hp')).differentiableAt one_ne_zero).hasFDerivAt).1
  have hgrad_cont : ContinuousOn (fun p : ℝ × H ↦ gradient (fun x ↦ ξ (p.1, x)) p.2) Ω :=
    (((InnerProductSpace.toDual ℝ H).symm.continuous.comp ((ContinuousLinearMap.compL ℝ H
      (ℝ × H) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ H)).continuous).comp_continuousOn
        hfderiv_cont).congr fun p hp' ↦ (deriv_and_gradient_eq_of_hasFDerivAt
          ((hξ.contDiffAt (hΩ_open.mem_nhds hp')).differentiableAt one_ne_zero).hasFDerivAt).2
  have hmin_nhds : ∀ᶠ q in 𝓝 (t₀, x₀),
      controlMayerValue f U T g t₀ x₀ - ξ (t₀, x₀) ≤
        controlMayerValue f U T g q.1 q.2 - ξ q :=
    hmin.filter_mono (nhdsWithin_eq_nhds.mpr (hΩ_open.mem_nhds hp)).ge
  let M_f : ℝ := M₀ + Lf * (‖x₀‖ + 1)
  have hMf_pos : 0 < M_f + 1 := by positivity [hf.lip_nonneg]
  have hcomb_ev := (show ∀ᶠ q in 𝓝 (t₀, x₀), q ∈ Ω from hΩ_open.mem_nhds hp).and (hmin_nhds.and
    (((hdt_cont.continuousAt (hΩ_open.mem_nhds hp)).eventually
        (Metric.ball_mem_nhds D₀ (by positivity : 0 < θ / 3))).and
      ((hgrad_cont.continuousAt (hΩ_open.mem_nhds hp)).eventually
        (Metric.ball_mem_nhds g₀ (by positivity : 0 < θ / (3 * (M_f + 1)))))))
  obtain ⟨δ_ξ, hδ_ξ_pos, hδ_ξ⟩ := Metric.mem_nhds_iff.mp hcomb_ev
  obtain ⟨δ_f, hδ_f_pos, hδ_f⟩ := exists_delta_time_uniform_norm_sub_lt hf hU
    (Ioo_subset_Icc_self ht₀) x₀ (by positivity : 0 < θ / (6 * (‖g₀‖ + 1)))
  let r : ℝ := min 1 (min (δ_ξ / 2) ((θ / 6) / (‖g₀‖ * Lf + 1)))
  have hr_pos : 0 < r :=
    lt_min one_pos (lt_min (half_pos hδ_ξ_pos) (by positivity [hf.lip_nonneg]))
  let h₁ : ℝ := min ((T - t₀) / 2) (min (δ_ξ / 2) (δ_f / 2))
  have hh₁_pos : 0 < h₁ :=
    lt_min (half_pos (sub_pos.mpr ht₀.2)) (lt_min (half_pos hδ_ξ_pos) (half_pos hδ_f_pos))
  let C_disp : ℝ := (M₀ + Lf * ‖x₀‖) * Real.exp (Lf * (T - a)) + 1
  have hC_disp_pos : 0 < C_disp := by positivity [hf.lip_nonneg]
  let h : ℝ := min h₁ (r / (2 * C_disp))
  have hh_pos : 0 < h := lt_min hh₁_pos (by positivity)
  have ht₀h_lt : t₀ + h < T := by
    have : h ≤ (T - t₀) / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith [ht₀.2]
  have hsub_Icc : Icc t₀ (t₀ + h) ⊆ Icc a T :=
    fun s hs ↦ ⟨ht₀.1.le.trans hs.1, hs.2.trans ht₀h_lt.le⟩
  have hball_prop : ∀ s ∈ Icc t₀ (t₀ + h), ∀ y ∈ Metric.closedBall x₀ r,
      (s, y) ∈ Ω ∧ (controlMayerValue f U T g t₀ x₀ - ξ (t₀, x₀) ≤
        controlMayerValue f U T g s y - ξ (s, y)) ∧
      ∀ u₀ ∈ U, θ ≤ deriv (fun τ ↦ ξ (τ, y)) s +
        ⟪gradient (fun z ↦ ξ (s, z)) y, f s y u₀⟫_ℝ := by
    intro s hs y hy
    have hsy_dist : dist (s, y) (t₀, x₀) < δ_ξ := by
      have hst : dist s t₀ < δ_ξ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        have : h ≤ δ_ξ / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        linarith [hs.2]
      have hyx : dist y x₀ < δ_ξ := by
        linarith [Metric.mem_closedBall.mp hy, min_le_right (1 : ℝ)
          (min (δ_ξ / 2) ((θ / 6) / (‖g₀‖ * Lf + 1))),
          min_le_left (δ_ξ / 2) ((θ / 6) / (‖g₀‖ * Lf + 1))]
      exact max_lt hst hyx
    obtain ⟨hqΩ, hqmin, hqdt, hqgrad⟩ := hδ_ξ hsy_dist
    rw [Real.dist_eq] at hqdt
    rw [dist_eq_norm] at hqgrad
    refine ⟨hqΩ, hqmin, fun u₀ hu₀ ↦ ?_⟩
    have hy_norm : ‖y‖ ≤ ‖x₀‖ + 1 := by
      have := norm_sub_norm_le y x₀
      have h1 : ‖y - x₀‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hy
      linarith [min_le_left (1 : ℝ) (min (δ_ξ / 2) ((θ / 6) / (‖g₀‖ * Lf + 1)))]
    have hf_bound : ‖f s y u₀‖ ≤ M_f := by
      have hnorm := hf.norm_le_add_mul hM₀ (hsub_Icc hs) hu₀ y
      have : Lf * ‖y‖ ≤ Lf * (‖x₀‖ + 1) := mul_le_mul_of_nonneg_left hy_norm hf.lip_nonneg
      dsimp only [M_f]; linarith
    have hterm2 : |⟪gradient (fun z ↦ ξ (s, z)) y, f s y u₀⟫_ℝ - ⟪g₀, f s y u₀⟫_ℝ| < θ / 3 := by
      rw [← inner_sub_left]
      calc |⟪gradient (fun z ↦ ξ (s, z)) y - g₀, f s y u₀⟫_ℝ|
        _ ≤ ‖gradient (fun z ↦ ξ (s, z)) y - g₀‖ * ‖f s y u₀‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖gradient (fun z ↦ ξ (s, z)) y - g₀‖ * (M_f + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (θ / (3 * (M_f + 1))) * (M_f + 1) := mul_lt_mul_of_pos_right hqgrad hMf_pos
        _ = θ / 3 := by field_simp [hMf_pos.ne']
    have hterm3 : |⟪g₀, f s y u₀⟫_ℝ - ⟪g₀, f t₀ x₀ u₀⟫_ℝ| < θ / 3 := by
      rw [← inner_sub_right]
      have hst_f : |s - t₀| < δ_f := by
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
        have : h ≤ δ_f / 2 :=
          (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        linarith [hs.2]
      have h_time := hδ_f s (hsub_Icc hs) hst_f u₀ hu₀
      have h_yx : ‖y - x₀‖ ≤ (θ / 6) / (‖g₀‖ * Lf + 1) := by
        have h1 : ‖y - x₀‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hy
        exact h1.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h_state := hf.lipschitz_state (hsub_Icc hs) hu₀ y x₀
      have h_tri : ‖f s y u₀ - f t₀ x₀ u₀‖ <
          Lf * ((θ / 6) / (‖g₀‖ * Lf + 1)) + θ / (6 * (‖g₀‖ + 1)) := by
        have h2 := norm_sub_le_norm_sub_add_norm_sub (f s y u₀) (f s x₀ u₀) (f t₀ x₀ u₀)
        have h3 := mul_le_mul_of_nonneg_left h_yx hf.lip_nonneg
        linarith
      have hg_pos : 0 < ‖g₀‖ + 1 := by positivity
      have hgl_pos : 0 < ‖g₀‖ * Lf + 1 := by positivity [hf.lip_nonneg]
      calc |⟪g₀, f s y u₀ - f t₀ x₀ u₀⟫_ℝ|
        _ ≤ ‖g₀‖ * ‖f s y u₀ - f t₀ x₀ u₀‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖g₀‖ * (Lf * ((θ / 6) / (‖g₀‖ * Lf + 1)) + θ / (6 * (‖g₀‖ + 1))) :=
            mul_le_mul_of_nonneg_left h_tri.le (norm_nonneg _)
        _ = (‖g₀‖ * Lf / (‖g₀‖ * Lf + 1)) * (θ / 6) +
            (‖g₀‖ / (‖g₀‖ + 1)) * (θ / 6) := by field_simp [hg_pos.ne', hgl_pos.ne']
        _ < 1 * (θ / 6) + 1 * (θ / 6) := by
            have ha := mul_lt_mul_of_pos_right ((div_lt_one hgl_pos).mpr (lt_add_one _))
              (by positivity : 0 < θ / 6)
            have hb := mul_lt_mul_of_pos_right ((div_lt_one hg_pos).mpr (lt_add_one _))
              (by positivity : 0 < θ / 6)
            linarith
        _ = θ / 3 := by ring
    linarith [h2θ u₀ hu₀, (abs_lt.mp hqdt).1, (abs_lt.mp hterm2).1, (abs_lt.mp hterm3).1]
  have hlower : ∀ u : ℝ → U₀, IsAdmissibleControlOn U t₀ (t₀ + h) u →
      controlMayerValue f U T g t₀ x₀ + θ * h ≤
        controlMayerValue f U T g (t₀ + h) (controlFlow f (t₀ + h) t₀ x₀ u) := by
    intro u hu
    have hh_le : t₀ ≤ t₀ + h := le_add_of_nonneg_right hh_pos.le
    have hf_sub := hf.mono ht₀.1.le hh_le ht₀h_lt.le
    let y : ℝ → H := fun s ↦ controlFlow f s t₀ x₀ u
    have ht₀_sub : t₀ ∈ Icc t₀ (t₀ + h) := left_mem_Icc.mpr hh_le
    have hy_ball : ∀ s ∈ Icc t₀ (t₀ + h), y s ∈ Metric.closedBall x₀ r := by
      intro s hs
      have hdisp := norm_controlFlow_sub_initial_le hf_sub hU hu hM₀_nn
        (fun τ hτ v hv ↦ hM₀ τ (hsub_Icc hτ) v hv) hs ht₀_sub x₀
      have hst_le : |s - t₀| ≤ h := by
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
      have hexp : Real.exp (Lf * |s - t₀|) ≤ Real.exp (Lf * (T - a)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (by have := hsub_Icc hs; linarith [ht₀.1, this.2]) hf.lip_nonneg)
      have hcoeff_nn : 0 ≤ M₀ + Lf * ‖x₀‖ :=
        add_nonneg hM₀_nn (mul_nonneg hf.lip_nonneg (norm_nonneg x₀))
      have hdist : ‖y s - x₀‖ ≤ r := calc
        ‖y s - x₀‖ ≤ (M₀ + Lf * ‖x₀‖) * |s - t₀| * Real.exp (Lf * |s - t₀|) := hdisp
        _ ≤ (M₀ + Lf * ‖x₀‖) * h * Real.exp (Lf * (T - a)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hst_le hcoeff_nn) hexp
              (Real.exp_pos _).le (mul_nonneg hcoeff_nn hh_pos.le)
        _ ≤ C_disp * h := by
            have : (M₀ + Lf * ‖x₀‖) * Real.exp (Lf * (T - a)) ≤ C_disp := by
              dsimp only [C_disp]; linarith
            nlinarith [hh_pos.le]
        _ ≤ C_disp * (r / (2 * C_disp)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hC_disp_pos.le
        _ = r / 2 := by field_simp [hC_disp_pos.ne']
        _ ≤ r := half_le_self hr_pos.le
      simpa [Metric.mem_closedBall, dist_eq_norm] using hdist
    have hy_cont := continuousOn_controlFlow_forward hf_sub hU hu ht₀_sub x₀
    have hy_ac := absolutelyContinuousOnInterval_controlFlow_forward hf_sub hU hu ht₀_sub x₀
    have hξγ_ac : AbsolutelyContinuousOnInterval (fun s ↦ ξ (s, y s)) t₀ (t₀ + h) := by
      refine (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval.prodMk
        hy_ac).comp_of_contDiffAt ?_
      rintro q ⟨s, hs, rfl⟩
      rw [uIcc_of_le hh_le] at hs
      exact hξ.contDiffAt (hΩ_open.mem_nhds (hball_prop s hs (y s) (hy_ball s hs)).1)
    let g_der : ℝ → ℝ := fun s ↦
      deriv (fun τ ↦ ξ (τ, y s)) s + ⟪gradient (fun z ↦ ξ (s, z)) (y s), f s (y s) (u s)⟫_ℝ
    have h_ae_deriv : ∀ᵐ s ∂volume.restrict (Icc t₀ (t₀ + h)),
        HasDerivAt (fun τ ↦ ξ (τ, y τ)) (g_der s) s := by
      have h_ae_y := ae_hasDerivAt_controlFlow_forward hf_sub hU hu ht₀_sub x₀
      rw [ae_restrict_iff' measurableSet_Icc] at h_ae_y ⊢
      filter_upwards [h_ae_y] with s hs_y hs_mem
      have hξ_at_s : DifferentiableAt ℝ ξ (s, y s) :=
        (hξ.contDiffAt (hΩ_open.mem_nhds
          (hball_prop s hs_mem (y s) (hy_ball s hs_mem)).1)).differentiableAt one_ne_zero
      have hpair : HasDerivAt (fun τ ↦ (τ, y τ)) ((1 : ℝ), f s (y s) (u s)) s :=
        (hasDerivAt_id s).prodMk (hs_y hs_mem)
      have hcomp := hξ_at_s.hasFDerivAt.comp_hasDerivAt s hpair
      rwa [spaceTime_fderiv_apply hξ_at_s (f s (y s) (u s))] at hcomp
    have h_int : IntegrableOn g_der (Icc t₀ (t₀ + h)) := by
      have hmap : MapsTo (fun s ↦ (s, y s)) (Icc t₀ (t₀ + h)) Ω :=
        fun s hs ↦ (hball_prop s hs (y s) (hy_ball s hs)).1
      have hdt_i : IntegrableOn (fun s ↦ deriv (fun τ ↦ ξ (τ, y s)) s) (Icc t₀ (t₀ + h)) :=
        (hdt_cont.comp (continuousOn_id.prodMk hy_cont) hmap).integrableOn_Icc
      have hf_int := (hf_sub.isCaratheodoryLipschitzOn hU hu).integrableOn_comp hy_cont
      have hgrad_i : IntervalIntegrable (fun s ↦ ⟪gradient (fun z ↦ ξ (s, z)) (y s),
          f s (y s) (u s)⟫_ℝ) volume t₀ (t₀ + h) := by
        have h0 := intervalIntegral.intervalIntegrable_inner_add_of_continuousOn hh_le
          (x := fun _ ↦ (0 : H)) (p := fun s ↦ gradient (fun z ↦ ξ (s, z)) (y s))
          (v := fun s ↦ f s (y s) (u s)) (w := fun _ ↦ (0 : H))
          continuousOn_const (hgrad_cont.comp (continuousOn_id.prodMk hy_cont) hmap)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hh_le).mpr hf_int)
          intervalIntegrable_const
        simpa only [inner_zero_right, add_zero] using h0
      exact hdt_i.add ((intervalIntegrable_iff_integrableOn_Icc_of_le hh_le).mp hgrad_i)
    have hftc := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hh_le h_int).mp ⟨hξγ_ac, h_ae_deriv⟩ (t₀ + h) (right_mem_Icc.mpr hh_le)
    have h_int_ge : θ * h ≤ ∫ s in t₀..(t₀ + h), g_der s := by
      have hi_g := (intervalIntegrable_iff_integrableOn_Icc_of_le hh_le).mpr h_int
      have hmono := intervalIntegral.integral_mono_on hh_le intervalIntegrable_const hi_g
        fun s hs ↦ (hball_prop s hs (y s) (hy_ball s hs)).2.2 (u s) (hu.mem_of_mem_Icc hs)
      simpa [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm] using
        hmono
    have h_end_min := (hball_prop (t₀ + h) (right_mem_Icc.mpr hh_le)
      (y (t₀ + h)) (hy_ball (t₀ + h) (right_mem_Icc.mpr hh_le))).2.1
    dsimp only [y] at hftc h_end_min
    rw [controlFlow_self] at hftc
    linarith
  have hdpp := controlMayerValue_eq_sInf_step hf hU hUne hg ht₀.1.le
    (le_add_of_nonneg_right hh_pos.le) ht₀h_lt.le x₀
  obtain ⟨u₀, hu₀⟩ := hUne
  have hne : ((fun u ↦ controlMayerValue f U T g (t₀ + h) (controlFlow f (t₀ + h) t₀ x₀ u)) ''
      {u : ℝ → U₀ | IsAdmissibleControlOn U t₀ (t₀ + h) u}).Nonempty :=
    ⟨_, ⟨fun _ ↦ u₀, isAdmissibleControlOn_const t₀ (t₀ + h) hu₀, rfl⟩⟩
  have hcontra : controlMayerValue f U T g t₀ x₀ + θ * h ≤ controlMayerValue f U T g t₀ x₀ := by
    nth_rw 2 [hdpp]
    refine le_csInf hne ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hlower u hu
  linarith [mul_pos hθ_pos hh_pos]

/-- **Main Viscosity Solution Theorem**: over a finite-dimensional real Hilbert space `H` and
pseudometrizable control space `U₀` with nonempty compact `U ⊆ U₀`, regular controlled vector
field `f` on `[a, T]`, and continuous terminal cost `g : H → ℝ`, the Mayer optimal value function
`controlMayerValue f U T g` is a Crandall–Lions backward HJB viscosity solution on
`(a, T) × H` with Hamiltonian `mayerHamiltonian f U`. -/
theorem isBackwardHJBViscositySolOn_controlMayerValue {U₀ : Type*} [FiniteDimensional ℝ H]
    [TopologicalSpace U₀] [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → H → U₀ → H} {U : Set U₀} {a T Lf : ℝ} {g : H → ℝ}
    (hf : IsControlFlowFieldOn f U a T Lf) (hU : IsCompact U) (hUne : U.Nonempty)
    (hg : Continuous g) :
    IsBackwardHJBViscositySolOn (mayerHamiltonian f U) (Ioo a T ×ˢ Set.univ)
      (controlMayerValue f U T g) :=
  ⟨isBackwardHJBViscositySupersolOn_controlMayerValue hf hU hUne hg,
    isBackwardHJBViscositySubsolOn_controlMayerValue hf hU hUne hg⟩

end ViscositySolutions

/-! ### 4. Concrete Witnesses and Sharpness Examples -/

section Witnesses

private lemma isControlFlowFieldOn_scalarIntegrator :
    IsControlFlowFieldOn (fun (_ : ℝ) (_ u : ℝ) ↦ u) (Icc (-1 : ℝ) 1) 0 1 0 := by
  rw [isControlFlowFieldOn_iff]
  refine ⟨zero_le_one, le_rfl, continuous_snd.continuousOn, fun _ _ _ _ _ _ ↦ ?_⟩
  simp

private lemma mayerHamiltonian_scalarIntegrator (t x p : ℝ) :
    mayerHamiltonian (fun (_ : ℝ) (_ u : ℝ) ↦ u) (Icc (-1 : ℝ) 1) t x p = |p| := by
  rw [mayerHamiltonian_apply]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨⟪-p, (0 : ℝ)⟫_ℝ, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨hu.1, hu.2⟩
    calc ⟪-p, u⟫_ℝ
      _ = (-p) * u := Real.inner_apply _ _
      _ ≤ |(-p) * u| := le_abs_self _
      _ = |p| * |u| := by rw [abs_mul, abs_neg]
      _ ≤ |p| * 1 := mul_le_mul_of_nonneg_left hu_abs (abs_nonneg p)
      _ = |p| := mul_one _
  · have hbdd := bddAbove_image_inner_neg isControlFlowFieldOn_scalarIntegrator
      isCompact_Icc (left_mem_Icc.mpr zero_le_one) x p
    by_cases hp : 0 ≤ p
    · exact le_csSup hbdd ⟨-1, ⟨by norm_num, by norm_num⟩, by simp [abs_of_nonneg hp]⟩
    · push Not at hp
      exact le_csSup hbdd ⟨1, ⟨by norm_num, by norm_num⟩, by simp [abs_of_neg hp]⟩

/-- Concrete zero-horizon witness for `controlMayerValue` on `ℝ`. -/
theorem controlMayerValue_zero_horizon (x : ℝ) :
    controlMayerValue (fun (_ : ℝ) (_ u : ℝ) ↦ u) (Icc (-1 : ℝ) 1) 0 (fun y : ℝ ↦ y) 0 x = x :=
  controlMayerValue_terminal (fun (_ : ℝ) (_ u : ℝ) ↦ u) (U := Icc (-1 : ℝ) 1)
    ⟨0, by norm_num, by norm_num⟩ 0 (fun y : ℝ ↦ y) x

/-- Exact closed-form Mayer value function for the scalar bounded-velocity integrator
`ẋ = u`, `u ∈ [-1, 1]`, horizon `T = 1`, terminal cost `g x = x`: `v(t, x) = x + t - 1`
for all `t ∈ [0, 1]` and `x : ℝ`. -/
theorem scalarIntegrator_controlMayerValue {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    controlMayerValue (fun (_ : ℝ) (_ u : ℝ) ↦ u) (Icc (-1 : ℝ) 1) 1 (fun y : ℝ ↦ y) t x =
      x + t - 1 := by
  let f : ℝ → ℝ → ℝ → ℝ := fun _ _ u ↦ u
  let U : Set ℝ := Icc (-1 : ℝ) 1
  let g : ℝ → ℝ := fun y ↦ y
  have hf := isControlFlowFieldOn_scalarIntegrator
  have hUne : U.Nonempty := ⟨0, by norm_num, by norm_num⟩
  have hg : Continuous g := continuous_id
  have hbdd := bddBelow_image_controlMayer hf isCompact_Icc hg ht x
  refine le_antisymm ?_ ?_
  · have hu_neg : IsAdmissibleControlOn U t 1 (fun _ ↦ (-1 : ℝ)) :=
      isAdmissibleControlOn_const t 1 ⟨le_rfl, by norm_num⟩
    have hflow := controlFlow_eq_add_intervalIntegral (hf.mono ht.1 ht.2 le_rfl) isCompact_Icc
      hu_neg (left_mem_Icc.mpr ht.2) x 1 (right_mem_Icc.mpr ht.2)
    have hle := controlMayerValue_le hbdd hu_neg
    rw [intervalIntegral.integral_const, smul_eq_mul] at hflow
    change controlMayerValue f U 1 g t x ≤ controlFlow f 1 t x (fun _ ↦ -1) at hle
    dsimp only [f, g] at hflow hle ⊢
    linarith
  · rw [le_controlMayerValue_iff hUne hbdd]
    intro u hu
    have hflow := controlFlow_eq_add_intervalIntegral (hf.mono ht.1 ht.2 le_rfl) isCompact_Icc
      hu (left_mem_Icc.mpr ht.2) x 1 (right_mem_Icc.mpr ht.2)
    have hu_intOn : IntegrableOn u (Icc t 1) := by
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
        hu.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      have hτ_mem := hu.mem_of_mem_Icc hτ
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨hτ_mem.1, hτ_mem.2⟩
    have hu_int : IntervalIntegrable u volume t 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr hu_intOn
    have hmono := intervalIntegral.integral_mono_on ht.2 intervalIntegrable_const hu_int
      fun τ hτ ↦ (hu.mem_of_mem_Icc hτ).1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    dsimp only [f, g] at hflow ⊢
    linarith

/-- Concrete viscosity solution witness: the scalar bounded-velocity integrator Mayer value
function satisfies `IsBackwardHJBViscositySolOn` on `(0, 1) × ℝ`. -/
theorem isBackwardHJBViscositySolOn_scalarIntegrator :
    IsBackwardHJBViscositySolOn
      (mayerHamiltonian (fun (_ : ℝ) (_ u : ℝ) ↦ u) (Icc (-1 : ℝ) 1))
      (Ioo (0 : ℝ) 1 ×ˢ Set.univ)
      (controlMayerValue (fun (_ : ℝ) (_ u : ℝ) ↦ u) (Icc (-1 : ℝ) 1) 1 (fun y : ℝ ↦ y)) :=
  isBackwardHJBViscositySolOn_controlMayerValue isControlFlowFieldOn_scalarIntegrator
    isCompact_Icc ⟨0, by norm_num, by norm_num⟩ continuous_id

/-- Sharpness witness: the time-independent linear function `v(t, x) = x` is a backward HJB
viscosity supersolution for `mayerHamiltonian (fun _ _ u ↦ u) [-1, 1]` on `(0, 1) × ℝ`, but
fails the subsolution inequality (and hence is not a viscosity solution). -/
theorem not_isBackwardHJBViscositySolOn_neg_one_witness :
    let f : ℝ → ℝ → ℝ → ℝ := fun _ _ u ↦ u
    let U : Set ℝ := Icc (-1 : ℝ) 1
    IsBackwardHJBViscositySupersolOn (mayerHamiltonian f U) (Ioo (0 : ℝ) 1 ×ˢ Set.univ)
        (fun _ x ↦ x) ∧
      ¬ IsBackwardHJBViscositySubsolOn (mayerHamiltonian f U) (Ioo (0 : ℝ) 1 ×ˢ Set.univ)
        (fun _ x ↦ x) ∧
      ¬ IsBackwardHJBViscositySolOn (mayerHamiltonian f U) (Ioo (0 : ℝ) 1 ×ˢ Set.univ)
        (fun _ x ↦ x) := by
  intro f U
  let Ω : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Set.univ
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_univ
  have hv_c1 : ContDiffOn ℝ 1 (Function.uncurry (fun (_ x : ℝ) ↦ x)) Ω :=
    (contDiff_snd : ContDiff ℝ 1 (Prod.snd : ℝ × ℝ → ℝ)).contDiffOn
  have hres : ∀ t x : ℝ, hjbResidual (mayerHamiltonian f U) (fun _ x ↦ x) t x = 1 := by
    intro t x
    rw [hjbResidual_apply, deriv_const']
    have hgrad : gradient (fun y : ℝ ↦ y) x = 1 := by
      have hg : HasGradientAt (fun y : ℝ ↦ y) (1 : ℝ) x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        have heq : InnerProductSpace.toDual ℝ ℝ (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ := by
          ext; simp [InnerProductSpace.toDual_apply_apply]
        rw [heq]
        exact hasFDerivAt_id x
      exact hg.gradient
    rw [hgrad, mayerHamiltonian_scalarIntegrator]
    norm_num
  have hsuper : IsBackwardHJBViscositySupersolOn (mayerHamiltonian f U) Ω (fun _ x ↦ x) :=
    isBackwardHJBViscositySupersolOn_of_contDiffOn hΩ hv_c1 fun p _ ↦ by
      rw [hres]; norm_num
  have hnsub : ¬ IsBackwardHJBViscositySubsolOn (mayerHamiltonian f U) Ω (fun _ x ↦ x) := by
    intro hsub
    have h0 := (isBackwardHJBViscositySolOn_iff_hjbResidual_eq_zero hΩ hv_c1).mp
      ⟨hsuper, hsub⟩ ((1 / 2 : ℝ), (0 : ℝ)) ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩
    rw [hres] at h0
    norm_num at h0
  exact ⟨hsuper, hnsub, fun hsol ↦ hnsub hsol.2⟩

end Witnesses

end Dynamics
