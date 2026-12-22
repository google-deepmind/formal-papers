/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.HarmonicLayerPotential.Defs

import PaperLib.Analysis.Holder.CkDomainNormal
import PaperLib.Analysis.Holder.ClosureC1Holder
import PaperLib.Analysis.Holder.DomainOperations
import PaperLib.Analysis.Holder.HarmonicC1Holder
import PaperLib.Analysis.PDE.SchauderLayerFoundation.AdjointCompactness
import PaperLib.Analysis.PDE.SchauderLayerFoundation.CkHolderGreen
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartGeometry
import PaperLib.Analysis.PDE.SchauderLayerFoundation.DomainComponentDecomposition
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ExteriorGreenIdentity
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ExteriorGreenRepresentation
import PaperLib.Analysis.PDE.SchauderLayerFoundation.SingleLayerKernel
import PaperLib.Analysis.PDE.SchauderLayerFoundation.SingleLayerSchauder
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.Normed.Module.Ball.Exterior
import TauCeti.Topology.MetricSpace.Holder

/-!
# Invertibility of the Adjoint Double-Layer Operator and Single-Layer Injectivity

This module proves injectivity of the single-layer boundary operator `S_Ω` on `C^{0,α}(∂Ω)`
(`n ≥ 3`, `0 < α < 1`), Fredholm-alternative invertibility of `(1 / 2) I + τ W*` for `|τ| < 1`
on connected-boundary `C^{1,α}` domains, and Fredholm-alternative invertibility of
`(1 / 2) I + W*` whenever the exterior `(closure Ω)ᶜ` is connected, all under standard Lean
axioms.

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.singleLayerBoundaryOp_injective`:
  injectivity of `S_Ω` on
  `C^{0,α}(∂Ω)` for any bounded `C^{1,α}` domain `Ω ⊆ ℝⁿ` (`n ≥ 3`).
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.adjointDoubleLayer_perturb_isBijective`:
  invertibility of
  `(1 / 2) I + τ W*` on `C^{0,α}(∂Ω)` for `|τ| < 1` when `Ω` and `(closure Ω)ᶜ` are connected.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.adjointDoubleLayer_halfAdd_isBijective`:
  invertibility of
  `(1 / 2) I + W*` on `C^{0,α}(∂Ω)` when `(closure Ω)ᶜ` is connected.

## References

* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton Univ. Press,
  1995, Chapter 3.
* G. C. Verchota, *Layer potentials and regularity for the Dirichlet problem for Laplace's equation
  in Lipschitz domains*, J. Funct. Anal. 59 (1984), 572–611.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Metric Set Filter Topology MeasureTheory HolderPotential TauCeti.PDE
open scoped NNReal Pointwise

private lemma eq_zero_of_singleLayerPotential_eq_zero {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {μ : TauCeti.HolderSpace α (frontier Ω) ℝ}
    (hu : ∀ x, singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) x = 0) : μ = 0 := by
  obtain ⟨R, hR, hcl⟩ := exists_ball_containing_closure hΩ.isBounded
  have hBR := isBoundedCkHolderDomain_ball (d := n) (k := 1) (by omega) le_rfl hα₀.le hα₁.le hR 0
  have hΩsh := isBoundedCkHolderDomain_sdiff_closure hBR hΩ hcl
  obtain ⟨vPlus, hvPlus, -⟩ := singleLayerPotential_interior_schauder hn hα₀ hα₁ hΩ
  obtain ⟨vMinusShell, hvMinus⟩ :=
    singleLayerPotential_exteriorShell_schauder hn hα₀ hα₁ hΩ hR hcl
  have hvPlus0 : vPlus μ = 0 := by
    ext z; rw [hvPlus μ z, hu z.val, HarmonicClosureC1Holder.zero_apply]
  have hvMinus0 : vMinusShell μ = 0 := by
    ext z; rw [hvMinus μ z, hu z.val, HarmonicClosureC1Holder.zero_apply]
  ext z
  have hJ1 := singleLayerPotential_normalDeriv_interior_jump hn hα₀ hα₁ hΩ vPlus hvPlus μ z
  have hJ2 := singleLayerPotential_normalDeriv_shell_jump hn hα₀ hα₁ hΩ hR hcl hΩsh vMinusShell
    hvMinus μ z
  rw [hvPlus0, map_zero] at hJ1; rw [hvMinus0, map_zero] at hJ2
  have h1 : (0 : ℝ) = -2⁻¹ * μ z + doubleLayerAdjointBoundaryOp (by omega) Ω
      (extFrontierFun Ω fun w ↦ μ w) z.val := by simpa using hJ1
  have h2 : (0 : ℝ) = -(2⁻¹ * μ z + doubleLayerAdjointBoundaryOp (by omega) Ω
      (extFrontierFun Ω fun w ↦ μ w) z.val) := by simpa using hJ2
  rw [TauCeti.HolderSpace.zero_apply]; linarith

/-- Injectivity of the single-layer boundary operator `S_Ω` on `C^{0,α}(∂Ω)` for `n ≥ 3`. -/
theorem singleLayerBoundaryOp_injective {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {μ : TauCeti.HolderSpace α (frontier Ω) ℝ}
    (hμ : ∀ z : frontier Ω, HolderPotential.singleLayerBoundaryOp Ω
      (HolderPotential.extFrontierFun Ω fun w ↦ μ w) z.val = 0) : μ = 0 := by
  classical
  let u := singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)
  have hΩc1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  have hu_cont : Continuous u := singleLayerPotential_continuous hn hΩ μ
  have hu_harm : InnerProductSpace.HarmonicOnNhd u (frontier Ω)ᶜ :=
    harmonicOnNhd_singleLayerPotential hn hΩ μ
  have hu_bdry : EqOn u 0 (frontier Ω) := fun z hz ↦ by
    simpa [u, singleLayerBoundaryOp_def] using hμ ⟨z, hz⟩
  have hu_int : EqOn u 0 (closure Ω) := eqOn_of_harmonicOnNhd_eqOn_frontier (by omega)
    hΩ.isBounded hu_cont.continuousOn continuousOn_const
    (hu_harm.mono fun _ hx hxf ↦ by
      rw [hΩc1.interior_closure_eq] at hx; exact hxf.2 (by rwa [hΩ.isOpen.interior_eq]))
    (InnerProductSpace.harmonicOnNhd_const 0) (hu_bdry.mono frontier_closure_subset)
  have hu_ext : EqOn u 0 Ωᶜ := eqOn_exterior_of_harmonicOnNhd_isHarmonicAtInfinity hn hΩ.isOpen
    hΩ.isBounded hu_cont.continuousOn continuousOn_const
    (hu_harm.mono (compl_subset_compl.mpr frontier_subset_closure))
    (InnerProductSpace.harmonicOnNhd_const 0) (isHarmonicAtInfinity_singleLayerPotential hn hΩ μ)
    (isHarmonicAtInfinity_zero n) hu_bdry
  exact eq_zero_of_singleLayerPotential_eq_zero hn hα₀ hα₁ hΩ fun x ↦
    if hx : x ∈ closure Ω then hu_int hx else hu_ext fun h ↦ hx (subset_closure h)

private lemma fderiv_eqOn_zero_of_integral_norm_sq_eq_zero {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsOpen s)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u s)
    (hint : IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) s volume)
    (hzero : ∫ x in s, ‖fderiv ℝ u x‖ ^ 2 = 0) : ∀ x ∈ s, fderiv ℝ u x = 0 := by
  have hcont : ContinuousOn (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) s :=
    (continuous_norm.comp_continuousOn (hu.continuousOn_fderiv_of_isOpen hs (by norm_num))).pow 2
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint).mp hzero
  exact fun x hx ↦ by simpa using Measure.eqOn_open_of_ae_eq hae hs hcont continuousOn_const hx

private lemma eq_zero_of_tendsto_cocompact {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hlim : Tendsto (fun _ : EuclideanSpace ℝ (Fin n) ↦ c)
      (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0)) : c = 0 := by
  by_contra hne
  obtain ⟨K, hK, hKc⟩ := mem_cocompact.mp (hlim (Metric.ball_mem_nhds 0 (abs_pos.mpr hne)))
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_ball 0
  let x : EuclideanSpace ℝ (Fin n) := (max R₀ 0 + 1) • EuclideanSpace.single ⟨0, hn⟩ 1
  have hxc := hKc fun hxK ↦ by
    have hnrm : ‖x‖ = max R₀ 0 + 1 := by
      simp [x, norm_smul, abs_of_nonneg (by positivity : 0 ≤ max R₀ 0 + 1)]
    have := mem_ball_zero_iff.mp (hR₀ hxK); linarith [le_max_left R₀ 0]
  simp only [mem_preimage, mem_ball, dist_zero_right, Real.norm_eq_abs] at hxc
  exact lt_irrefl |c| hxc

private lemma singleLayerPotential_eq_zero_exterior_of_energy_zero {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (hΩ_ext_conn : IsPreconnected (closure Ω)ᶜ)
    {μ : TauCeti.HolderSpace α (frontier Ω) ℝ}
    (hI_int : IntegrableOn
      (fun x ↦ ‖fderiv ℝ (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) x‖ ^ 2)
      (closure Ω)ᶜ volume)
    (hI_minus_zero :
      ∫ x in (closure Ω)ᶜ,
        ‖fderiv ℝ (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) x‖ ^ 2 = 0) :
    (∀ x ∈ (closure Ω)ᶜ, singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) x = 0) ∧
      (∀ z ∈ frontier Ω, singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) z = 0) := by
  let u := singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)
  have hΩc1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  have hu_cont : Continuous u := singleLayerPotential_continuous hn hΩ μ
  have hu_harm := harmonicOnNhd_singleLayerPotential hn hΩ μ
  have hu_inf := isHarmonicAtInfinity_singleLayerPotential hn hΩ μ
  have hu_harm_ext := hu_harm.mono (compl_subset_compl.mpr frontier_subset_closure)
  obtain ⟨c, hc⟩ := IsOpen.exists_is_const_of_fderiv_eq_zero isClosed_closure.isOpen_compl
    hΩ_ext_conn (hu_harm_ext.contDiffOn.differentiableOn (by norm_num))
    (fderiv_eqOn_zero_of_integral_norm_sq_eq_zero isClosed_closure.isOpen_compl
      hu_harm_ext.contDiffOn hI_int hI_minus_zero)
  have hc0 : c = 0 := eq_zero_of_tendsto_cocompact (by omega) ((hu_inf.tendsto_zero hn).congr'
    (eventually_of_mem (mem_cocompact.mpr ⟨closure Ω, hΩc1.isCompact_closure, Subset.rfl⟩) hc))
  have hu_ext_zero : ∀ x ∈ (closure Ω)ᶜ, u x = 0 := fun x hx ↦ (hc x hx).trans hc0
  have hu_bdry_zero : ∀ z ∈ frontier Ω, u z = 0 := fun z hz ↦
    Set.EqOn.closure hu_ext_zero hu_cont continuous_const (by
      rw [closure_compl, hΩc1.interior_closure_eq]
      exact fun h ↦ hz.2 (by rwa [hΩ.isOpen.interior_eq]))
  exact ⟨hu_ext_zero, hu_bdry_zero⟩

private lemma eq_zero_of_adjointDoubleLayer_perturb_eq_zero {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (hΩ_conn : IsPreconnected Ω) (hΩ_ext_conn : IsPreconnected (closure Ω)ᶜ)
    {τ : ℝ} (hτ : |τ| < 1)
    (Wstar : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ)
    (hWstar : ∀ μ (z : frontier Ω), Wstar μ z = doubleLayerAdjointBoundaryOp (by omega) Ω
      (extFrontierFun Ω fun w ↦ μ w) z.val)
    {μ : TauCeti.HolderSpace α (frontier Ω) ℝ}
    (hμ : ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.HolderSpace α (frontier Ω) ℝ) +
      τ • Wstar) μ = 0) : μ = 0 := by
  classical
  let u := singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)
  obtain ⟨R, hR, hcl⟩ := exists_ball_containing_closure hΩ.isBounded
  have hBR := isBoundedCkHolderDomain_ball (d := n) (k := 1) (by omega) le_rfl hα₀.le hα₁.le hR 0
  have hΩsh := isBoundedCkHolderDomain_sdiff_closure hBR hΩ hcl
  obtain ⟨vPlus, hvPlus, hvP⟩ := singleLayerPotential_interior_schauder hn hα₀ hα₁ hΩ
  obtain ⟨vMinusShell, hvMinus⟩ :=
    singleLayerPotential_exteriorShell_schauder hn hα₀ hα₁ hΩ hR hcl
  rcases hvP μ with ⟨hu_cont, hu_harm, hu_inf⟩
  have hu_harm_ext := hu_harm.mono (compl_subset_compl.mpr frontier_subset_closure)
  have hu_harm_int : InnerProductSpace.HarmonicOnNhd u Ω :=
    hu_harm.mono fun _ hx hxf ↦ hxf.2 (by rwa [hΩ.isOpen.interior_eq])
  let I_plus : ℝ := ∫ x in Ω, if hx : x ∈ Ω then
    inner ℝ (InnerProductSpace.toDualSymmL ((vPlus μ).gradHolder ⟨x, subset_closure hx⟩))
      (InnerProductSpace.toDualSymmL ((vPlus μ).gradHolder ⟨x, subset_closure hx⟩)) else 0
  let I_minus : ℝ := ∫ x in (closure Ω)ᶜ, ‖fderiv ℝ u x‖ ^ 2
  have hIp0 : 0 ≤ I_plus := setIntegral_nonneg hΩ.isOpen.measurableSet fun x hx ↦ by
    simp only [hx, ↓reduceDIte]; exact real_inner_self_nonneg
  have hIm0 : 0 ≤ I_minus :=
    setIntegral_nonneg isClosed_closure.isOpen_compl.measurableSet fun _ _ ↦ sq_nonneg _
  have hG_plus := greenFirstIdentity_interior hΩ (vPlus μ) (vPlus μ)
  have ⟨hI_int, hG_minus⟩ := greenFirstIdentity_exterior_shell hn hα₀ hα₁ hΩ hR hcl hΩsh
    u (vMinusShell μ) hu_harm_ext hu_inf (hvMinus μ)
  let Wval (w : frontier Ω) :=
    doubleLayerAdjointBoundaryOp (by omega) Ω (extFrontierFun Ω fun z ↦ μ z) w.val
  let g1 (w : frontier Ω) := u w.val * (-2⁻¹ * μ w + Wval w)
  let g2 (w : frontier Ω) := u w.val * -(2⁻¹ * μ w + Wval w)
  have hG1_eq : I_plus = ∫ x, extFrontierFun Ω g1 x ∂euclideanSurfaceMeasure Ω := by
    dsimp [I_plus]; rw [hG_plus]; congr 1; ext x; by_cases hx : x ∈ frontier Ω
    · rw [extFrontierFun_of_mem _ hx, extFrontierFun_of_mem _ hx, extFrontierFun_of_mem _ hx,
        hvPlus μ ⟨x, frontier_subset_closure hx⟩,
        singleLayerPotential_normalDeriv_interior_jump hn hα₀ hα₁ hΩ vPlus hvPlus μ ⟨x, hx⟩]
    · simp [extFrontierFun_of_notMem, hx]
  have hG2_eq : I_minus = ∫ x, extFrontierFun Ω g2 x ∂euclideanSurfaceMeasure Ω := by
    dsimp [I_minus]; rw [hG_minus]; congr 1; ext x; by_cases hx : x ∈ frontier Ω
    · rw [extFrontierFun_of_mem _ hx, extFrontierFun_of_mem _ hx, extFrontierFun_of_mem _ hx,
        hvMinus μ ⟨x, _⟩, singleLayerPotential_normalDeriv_shell_jump hn hα₀ hα₁ hΩ hR hcl hΩsh
          vMinusShell hvMinus μ ⟨x, hx⟩]
    · simp [extFrontierFun_of_notMem, hx]
  have hW_cont : Continuous Wval := by simpa [Wval, funext (hWstar μ)] using (Wstar μ).continuous
  have hcomb_int : ((1 - τ) / 2) * I_plus + ((1 + τ) / 2) * I_minus = 0 := by
    rw [hG1_eq, hG2_eq, ← integral_const_mul, ← integral_const_mul, ← integral_add
      ((integrable_extFrontierFun_of_continuous hΩ (g := g1) ((hu_cont.comp
        continuous_subtypeVal).mul ((μ.continuous.const_mul (-2⁻¹)).add hW_cont))).const_mul _)
      ((integrable_extFrontierFun_of_continuous hΩ (g := g2) ((hu_cont.comp
        continuous_subtypeVal).mul (((μ.continuous.const_mul 2⁻¹).add hW_cont).neg))).const_mul _)]
    have hzero (x : EuclideanSpace ℝ (Fin n)) :
        ((1 - τ) / 2) * extFrontierFun Ω g1 x + ((1 + τ) / 2) * extFrontierFun Ω g2 x = 0 := by
      by_cases hx : x ∈ frontier Ω
      · rw [extFrontierFun_of_mem _ hx, extFrontierFun_of_mem _ hx]
        have hT : 2⁻¹ * μ ⟨x, hx⟩ + τ * Wval ⟨x, hx⟩ = 0 := by
          simpa [hWstar, Wval] using
            congr_arg (fun f : TauCeti.HolderSpace α (frontier Ω) ℝ ↦ f ⟨x, hx⟩) hμ
        dsimp [g1, g2]; linear_combination -u x * hT
      · simp [extFrontierFun_of_notMem, hx]
    simp_rw [hzero, integral_zero]
  have ⟨hI_minus_zero, hI_plus_zero⟩ : I_minus = 0 ∧ I_plus = 0 :=
    ⟨by nlinarith [abs_lt.mp hτ], by nlinarith [abs_lt.mp hτ]⟩
  obtain ⟨hu_ext_zero, hu_bdry_zero⟩ :=
    singleLayerPotential_eq_zero_exterior_of_energy_zero hn hΩ hΩ_ext_conn hI_int hI_minus_zero
  have hv_grad_eq (x) (hx : x ∈ Ω) :
      (vPlus μ).gradHolder ⟨x, subset_closure hx⟩ = fderiv ℝ u x := by
    rw [HarmonicClosureC1Holder.gradHolder_eq]
    exact ((vPlus μ).toClosureC1Holder.hasFDerivAt_interior hΩ.isOpen hx
      fun y hy ↦ (hvPlus μ ⟨y, subset_closure hy⟩).symm).fderiv.symm
  have hI_plus_eq : I_plus = ∫ x in Ω, ‖fderiv ℝ u x‖ ^ 2 :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
      simp only [hx, ↓reduceDIte]
      rw [hv_grad_eq x hx, real_inner_self_eq_norm_sq, InnerProductSpace.toDualSymmL_apply,
        LinearIsometryEquiv.norm_map]
  have hbd_fd : IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) Ω volume :=
    IntegrableOn.of_bound hΩ.volume_lt_top (((continuous_norm.comp_continuousOn
      (hu_harm_int.contDiffOn.continuousOn_fderiv_of_isOpen hΩ.isOpen (by norm_num))).pow
        2).aestronglyMeasurable hΩ.isOpen.measurableSet) (‖(vPlus μ).gradHolder‖ ^ 2)
      ((ae_restrict_iff' hΩ.isOpen.measurableSet).mpr (Filter.Eventually.of_forall fun x hx ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← hv_grad_eq x hx]
        exact pow_le_pow_left₀ (norm_nonneg _) (TauCeti.HolderSpace.norm_apply_le _ _) 2))
  obtain ⟨c', hc'⟩ := IsOpen.exists_is_const_of_fderiv_eq_zero hΩ.isOpen hΩ_conn
    (hu_harm_int.contDiffOn.differentiableOn (by norm_num))
    (fderiv_eqOn_zero_of_integral_norm_sq_eq_zero hΩ.isOpen hu_harm_int.contDiffOn hbd_fd
      (hI_plus_eq.symm.trans hI_plus_zero))
  have hc'0 : c' = 0 :=
    let ⟨z, hz⟩ := frontier_nonempty_of_isOpen_isBounded (by omega) hΩ.nonempty hΩ.isBounded
    (Set.EqOn.closure hc' hu_cont continuous_const (frontier_subset_closure hz)).symm.trans
      (hu_bdry_zero z hz)
  exact eq_zero_of_singleLayerPotential_eq_zero hn hα₀ hα₁ hΩ fun x ↦
    if hx : x ∈ Ω then (hc' x hx).trans hc'0 else
      if hxf : x ∈ frontier Ω then hu_bdry_zero x hxf else
        hu_ext_zero x fun hxcl ↦ hxf ⟨hxcl, by rwa [hΩ.isOpen.interior_eq]⟩

private lemma eq_zero_of_adjointDoubleLayer_halfAdd_eq_zero {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (hΩ_ext_conn : IsPreconnected (closure Ω)ᶜ)
    (Wstar : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ)
    (hWstar : ∀ μ (z : frontier Ω), Wstar μ z = doubleLayerAdjointBoundaryOp (by omega) Ω
      (extFrontierFun Ω fun w ↦ μ w) z.val)
    {μ : TauCeti.HolderSpace α (frontier Ω) ℝ}
    (hμ : ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.HolderSpace α (frontier Ω) ℝ) +
      Wstar) μ = 0) : μ = 0 := by
  classical
  let u := singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)
  have hΩc1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  obtain ⟨R, hR, hcl⟩ := exists_ball_containing_closure hΩ.isBounded
  have hBR := isBoundedCkHolderDomain_ball (d := n) (k := 1) (by omega) le_rfl hα₀.le hα₁.le hR 0
  have hΩsh := isBoundedCkHolderDomain_sdiff_closure hBR hΩ hcl
  obtain ⟨vMinusShell, hvMinus⟩ :=
    singleLayerPotential_exteriorShell_schauder hn hα₀ hα₁ hΩ hR hcl
  have hu_cont : Continuous u := singleLayerPotential_continuous hn hΩ μ
  have hu_harm := harmonicOnNhd_singleLayerPotential hn hΩ μ
  have hu_inf := isHarmonicAtInfinity_singleLayerPotential hn hΩ μ
  have hu_harm_ext := hu_harm.mono (compl_subset_compl.mpr frontier_subset_closure)
  have ⟨hI_int, hG_minus⟩ := greenFirstIdentity_exterior_shell hn hα₀ hα₁ hΩ hR hcl hΩsh
    u (vMinusShell μ) hu_harm_ext hu_inf (hvMinus μ)
  have hI_minus_zero : ∫ x in (closure Ω)ᶜ, ‖fderiv ℝ u x‖ ^ 2 = 0 := by
    rw [hG_minus]
    trans ∫ _ : EuclideanSpace ℝ (Fin n), (0 : ℝ) ∂euclideanSurfaceMeasure Ω
    · congr 1; ext x; by_cases hx : x ∈ frontier Ω
      · rw [extFrontierFun_of_mem _ hx, extFrontierFun_of_mem _ hx,
          singleLayerPotential_normalDeriv_shell_jump hn hα₀ hα₁ hΩ hR hcl hΩsh vMinusShell
            hvMinus μ ⟨x, hx⟩]
        have hT : 2⁻¹ * μ ⟨x, hx⟩ + doubleLayerAdjointBoundaryOp (by omega) Ω
            (extFrontierFun Ω fun w ↦ μ w) x = 0 := by
          simpa [hWstar] using
            congr_arg (fun f : TauCeti.HolderSpace α (frontier Ω) ℝ ↦ f ⟨x, hx⟩) hμ
        rw [hT, neg_zero, mul_zero]
      · simp [extFrontierFun_of_notMem, hx]
    · exact integral_zero _ _
  obtain ⟨hu_ext_zero, hu_bdry_zero⟩ :=
    singleLayerPotential_eq_zero_exterior_of_energy_zero hn hΩ hΩ_ext_conn hI_int hI_minus_zero
  have hu_int : EqOn u 0 (closure Ω) := eqOn_of_harmonicOnNhd_eqOn_frontier (by omega)
    hΩ.isBounded hu_cont.continuousOn continuousOn_const
    (hu_harm.mono fun _ hx hxf ↦ by
      rw [hΩc1.interior_closure_eq] at hx; exact hxf.2 (by rwa [hΩ.isOpen.interior_eq]))
    (InnerProductSpace.harmonicOnNhd_const 0)
      (fun z hz ↦ hu_bdry_zero z (frontier_closure_subset hz))
  exact eq_zero_of_singleLayerPotential_eq_zero hn hα₀ hα₁ hΩ fun x ↦
    if hx : x ∈ closure Ω then hu_int hx else hu_ext_zero x hx

/-- Invertibility of `(1 / 2) I + τ W*` on `C^{0,α}(∂Ω)` for `|τ| < 1` on connected-boundary
`C^{1,α}` domains (`n ≥ 3`). -/
theorem adjointDoubleLayer_perturb_isBijective {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (hΩ_conn : IsPreconnected Ω) (hΩ_ext_conn : IsPreconnected (closure Ω)ᶜ)
    {τ : ℝ} (hτ : |τ| < 1) :
    ∃ T : TauCeti.HolderSpace α (frontier Ω) ℝ ≃L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ,
      ∀ μ (z : frontier Ω), T μ z = (2 : ℝ)⁻¹ * μ z +
        τ * HolderPotential.doubleLayerAdjointBoundaryOp
          (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
          (HolderPotential.extFrontierFun Ω fun w ↦ μ w) z.val := by
  obtain ⟨Wstar, hWstar⟩ := adjointDoubleLayerOp_bounded hn hα₀ hα₁ hΩ
  have hW_comp := isCompactOperator_adjointDoubleLayerCLM hn hα₀ hα₁ hΩ Wstar hWstar
  let T₀ : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ]
      TauCeti.HolderSpace α (frontier Ω) ℝ :=
    (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ _ + τ • Wstar
  have ⟨hFred, hIdx⟩ := isFredholm_halfId_add_smul_adjointDoubleLayerCLM
    (E := TauCeti.HolderSpace α (frontier Ω) ℝ) (c := (2 : ℝ)⁻¹) (τ := τ) (by norm_num) hW_comp
  obtain ⟨T, hT⟩ := hFred.isInvertible_of_injective_of_index_eq_zero (fun μ₁ μ₂ hμ ↦ sub_eq_zero.mp
    (eq_zero_of_adjointDoubleLayer_perturb_eq_zero hn hα₀ hα₁ hΩ hΩ_conn hΩ_ext_conn hτ
      Wstar hWstar (by rw [map_sub, hμ, sub_self]))) hIdx
  exact ⟨T, fun μ z ↦ by simp [show T μ z = T₀ μ z by rw [← ContinuousLinearEquiv.coe_coe, hT],
    T₀, hWstar]⟩

/-- Invertibility of `(1 / 2) I + W*` on `C^{0,α}(∂Ω)` on bounded `C^{1,α}` domains (`n ≥ 3`)
with connected exterior `(closure Ω)ᶜ`. -/
theorem adjointDoubleLayer_halfAdd_isBijective {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (hΩ_ext_conn : IsPreconnected (closure Ω)ᶜ) :
    ∃ T : TauCeti.HolderSpace α (frontier Ω) ℝ ≃L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ,
      ∀ μ (z : frontier Ω), T μ z = (2 : ℝ)⁻¹ * μ z +
        HolderPotential.doubleLayerAdjointBoundaryOp
          (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
          (HolderPotential.extFrontierFun Ω fun w ↦ μ w) z.val := by
  obtain ⟨Wstar, hWstar⟩ := adjointDoubleLayerOp_bounded hn hα₀ hα₁ hΩ
  let T₀ : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ]
      TauCeti.HolderSpace α (frontier Ω) ℝ :=
    (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ _ + Wstar
  have ⟨hFred, hIdx⟩ := isFredholm_halfId_add_adjointDoubleLayerCLM hn hα₀ hα₁ hΩ Wstar hWstar
  obtain ⟨T, hT⟩ := hFred.isInvertible_of_injective_of_index_eq_zero (fun μ₁ μ₂ hμ ↦ sub_eq_zero.mp
    (eq_zero_of_adjointDoubleLayer_halfAdd_eq_zero hn hα₀ hα₁ hΩ hΩ_ext_conn
      Wstar hWstar (by rw [map_sub, hμ, sub_self]))) hIdx
  exact ⟨T, fun μ z ↦ by simp [show T μ z = T₀ μ z by rw [← ContinuousLinearEquiv.coe_coe, hT],
    T₀, hWstar]⟩

/-! ### Non-Vacuity Witness on the Unit Ball in `ℝ³` -/

example :
    let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
    let α : ℝ≥0 := ⟨2⁻¹, by norm_num⟩
    TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) B ∧
      (∃ T : TauCeti.HolderSpace α (frontier B) ℝ ≃L[ℝ] TauCeti.HolderSpace α (frontier B) ℝ,
        ∀ μ (z : frontier B), T μ z = (2 : ℝ)⁻¹ * μ z +
          2⁻¹ * HolderPotential.doubleLayerAdjointBoundaryOp (by norm_num) B
            (HolderPotential.extFrontierFun B fun w ↦ μ w) z.val) ∧
      (∃ T₁ : TauCeti.HolderSpace α (frontier B) ℝ ≃L[ℝ] TauCeti.HolderSpace α (frontier B) ℝ,
        ∀ μ (z : frontier B), T₁ μ z = (2 : ℝ)⁻¹ * μ z +
          HolderPotential.doubleLayerAdjointBoundaryOp (by norm_num) B
            (HolderPotential.extFrontierFun B fun w ↦ μ w) z.val) ∧
      (∀ μ : TauCeti.HolderSpace α (frontier B) ℝ,
        (∀ z : frontier B, HolderPotential.singleLayerBoundaryOp B
          (HolderPotential.extFrontierFun B fun w ↦ μ w) z.val = 0) → μ = 0) := by
  intro B α
  have hα₀ : 0 < (α : ℝ) := by change (0 : ℝ) < 2⁻¹; norm_num
  have hα₁ : (α : ℝ) < 1 := by change (2⁻¹ : ℝ) < 1; norm_num
  have hB : IsBoundedCkHolderDomain 1 (α : ℝ) B :=
    isBoundedCkHolderDomain_ball (by norm_num) le_rfl hα₀.le hα₁.le one_pos 0
  have hB_ext : IsPreconnected (closure B)ᶜ := by
    rw [show closure B =
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 from closure_ball 0 one_ne_zero]
    exact (TauCeti.isPathConnected_compl_closedBall (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
      1).isConnected.isPreconnected
  exact ⟨hB, adjointDoubleLayer_perturb_isBijective (le_refl 3) hα₀ hα₁ hB
      (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).isPreconnected hB_ext (τ := 2⁻¹) (by norm_num),
    adjointDoubleLayer_halfAdd_isBijective (le_refl 3) hα₀ hα₁ hB hB_ext,
    fun _ ↦ singleLayerBoundaryOp_injective (le_refl 3) hα₀ hα₁ hB⟩

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
