module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

import PaperLib.Geometry.Manifold.AnalyticFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.ODE.Straightening

/-!
# Flow-Box Straightening and Local First Integrals for Nonvanishing Vector Fields

This module extends `TauCeti.exists_openPartialHomeomorph_fderiv_eq_const` from finite and smooth
regularity orders `n : ℕ∞` to the real-analytic order `ω` and the unified regularity type
`n : ℕ∞ω`, and extracts `d - 1` functionally independent `C^n` local first integrals near any
nonvanishing point of a `C^n` vector field on a finite-dimensional real normed space `E` of
dimension `d`.

For a real-analytic vector field `w` with `w a ≠ 0`, `TauCeti.exists_analyticAt_localFlow` yields
a jointly real-analytic local flow `Φ` near `(a, 0)`. Local ODE uniqueness
(`ODE_solution_unique_of_mem_Ioo`) gives the local flow law `Φ (Φ y t) s = Φ y (t + s)` near
`(a, 0, 0)`. Choosing a continuous linear functional `ℓ : E →L[ℝ] ℝ` with `ℓ (w a) = 1` via
`SeparatingDual.exists_eq_one` and setting `ψ z = Φ (a + (z - ℓ z • w a)) (ℓ z)`, the map `ψ` is
real-analytic at `0`, satisfies `fderiv ℝ ψ 0 = ContinuousLinearMap.id ℝ E` and
`fderiv ℝ ψ z (w a) = w (ψ z)` near `0`, and inverts via `AnalyticAt.exists_openPartialHomeomorph`
to a real-analytic flow-box diffeomorphism `φ` sending `w` to the constant field `w a`.

## Main results

- `PaperLib.Dynamics.exists_openPartialHomeomorph_fderiv_eq_const_of_analyticAt`:
  real-analytic flow-box straightening from `AnalyticAt ℝ w a` and `w a ≠ 0`.
- `PaperLib.Dynamics.exists_openPartialHomeomorph_fderiv_eq_const_omega`: real-analytic flow-box
  straightening from `ContDiffOn ℝ ω w s` on a neighborhood `s ∈ 𝓝 a`.
- `PaperLib.Dynamics.exists_openPartialHomeomorph_fderiv_eq_const_of_analyticOnNhd`:
  real-analytic flow-box straightening from `AnalyticOnNhd ℝ w s` on a neighborhood `s ∈ 𝓝 a`.
- `PaperLib.Dynamics.exists_openPartialHomeomorph_fderiv_eq_const_withTop`: unified flow-box
  straightening for every `n : ℕ∞ω` with `1 ≤ n`.
- `PaperLib.Dynamics.exists_flowBox_firstIntegrals_of_ne_zero`: existence of
  `Module.finrank ℝ E - 1` local `C^n` first integrals with everywhere linearly independent
  derivatives on an open neighborhood `Ω ⊆ s` of `a` whenever `1 ≤ n` and `w a ≠ 0`.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Springer, 1989,
  DOI `10.1007/978-1-4757-2063-1`.
* J. M. Lee, *Introduction to Smooth Manifolds*, Springer, 2012,
  DOI `10.1007/978-1-4419-9982-5`.
* L. Perko, *Differential Equations and Dynamical Systems*, Springer, 2001,
  DOI `10.1007/978-1-4613-0003-8`.
* J. D. García-Saldaña, A. Gasull, S. Rebollo-Perdomo, *A new family of integrable differential
  systems in arbitrary dimension*, arXiv:2501.17946 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace PaperLib.Dynamics

section FlowBoxMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The local flow-box coordinate map `ψ z = Φ (a + (z - ℓ z • u)) (ℓ z)` sending lines parallel
to `u` to trajectories of `Φ`. -/
private def localFlowBoxMap (Φ : E → ℝ → E) (a u : E) (ℓ : E →L[ℝ] ℝ) (z : E) : E :=
  Φ (a + (z - ℓ z • u)) (ℓ z)

/-- The affine argument `(a + (z - ℓ z • u), ℓ z)` entering `localFlowBoxMap`. -/
private def localFlowBoxArg (a u : E) (ℓ : E →L[ℝ] ℝ) : E → E × ℝ :=
  fun z ↦ (a + (z - ℓ z • u), ℓ z)

private lemma localFlowBoxArg_eq_add_clm (a u : E) (ℓ : E →L[ℝ] ℝ) :
    localFlowBoxArg a u ℓ =
      fun z ↦ (a, (0 : ℝ)) + (((ContinuousLinearMap.id ℝ E) - ℓ.smulRight u).prod ℓ) z := by
  ext z <;> simp [localFlowBoxArg]

private lemma analyticAt_localFlowBoxArg (a u : E) (ℓ : E →L[ℝ] ℝ) (z : E) :
    AnalyticAt ℝ (localFlowBoxArg a u ℓ) z := by
  rw [localFlowBoxArg_eq_add_clm]
  exact analyticAt_const.add
    ((((ContinuousLinearMap.id ℝ E) - ℓ.smulRight u).prod ℓ).analyticAt z)

private lemma hasFDerivAt_localFlowBoxArg (a u : E) (ℓ : E →L[ℝ] ℝ) (z : E) :
    HasFDerivAt (localFlowBoxArg a u ℓ)
      (((ContinuousLinearMap.id ℝ E) - ℓ.smulRight u).prod ℓ) z := by
  rw [localFlowBoxArg_eq_add_clm]
  exact ((((ContinuousLinearMap.id ℝ E) - ℓ.smulRight u).prod ℓ).hasFDerivAt).const_add _

/-- Local flow semigroup property near `(a, 0, 0)` for the local flow produced by
`TauCeti.exists_analyticAt_localFlow`. -/
private lemma exists_localFlow_semigroup [FiniteDimensional ℝ E] {w : E → E} {a : E}
    (hw : AnalyticAt ℝ w a) :
    ∃ Φ : E → ℝ → E, AnalyticAt ℝ (fun p : E × ℝ ↦ Φ p.1 p.2) (a, 0) ∧
      (∀ y, Φ y 0 = y) ∧
      ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ),
        (∀ y ∈ ball a δ, ∀ t ∈ Ioo (-η) η, HasDerivAt (Φ y) (w (Φ y t)) t) ∧
        (∀ y ∈ ball a δ, ∀ t ∈ Ioo (-η) η, ∀ s ∈ Ioo (-η) η, Φ (Φ y t) s = Φ y (t + s)) := by
  obtain ⟨Φ, hΦ_an, hΦ_zero, hΦ_ode⟩ := TauCeti.exists_analyticAt_localFlow hw
  obtain ⟨K, u, hu_nhds, hwK⟩ := hw.hasStrictFDerivAt.exists_lipschitzOnWith
  have hΦ_cont : ContinuousAt (fun p : E × ℝ ↦ Φ p.1 p.2) (a, 0) := hΦ_an.continuousAt
  have hΦ_u : ∀ᶠ p in 𝓝 ((a, 0) : E × ℝ), Φ p.1 p.2 ∈ u :=
    hΦ_cont.eventually_mem (by simpa [hΦ_zero] using hu_nhds)
  have hbox₁ := hΦ_ode.and hΦ_u
  rw [nhds_prod_eq] at hbox₁
  obtain ⟨pa₁, hpa₁, pb₁, hpb₁, hab₁⟩ := Filter.eventually_prod_iff.mp hbox₁
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp hpa₁
  obtain ⟨ε₁, hε₁, hballε₁⟩ := Metric.eventually_nhds_iff_ball.mp hpb₁
  have hΦ_ball : ∀ᶠ p in 𝓝 ((a, 0) : E × ℝ), Φ p.1 p.2 ∈ ball a r₁ :=
    hΦ_cont.eventually_mem (by simpa [hΦ_zero] using ball_mem_nhds a hr₁)
  rw [nhds_prod_eq] at hΦ_ball
  obtain ⟨pa₂, hpa₂, pb₂, hpb₂, hab₂⟩ := Filter.eventually_prod_iff.mp hΦ_ball
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.mp hpa₂
  obtain ⟨ε₂, hε₂, hballε₂⟩ := Metric.eventually_nhds_iff_ball.mp hpb₂
  let δ := min r₁ r₂
  let η := min (ε₁ / 2) ε₂
  have hδ : 0 < δ := lt_min hr₁ hr₂
  have hη : 0 < η := lt_min (half_pos hε₁) hε₂
  have hode_loc : ∀ y ∈ ball a r₁, ∀ r ∈ Ioo (-ε₁) ε₁,
      HasDerivAt (Φ y) (w (Φ y r)) r ∧ Φ y r ∈ u := by
    intro y hy r hr
    have hr' : r ∈ ball (0 : ℝ) ε₁ := by rwa [Real.ball_eq_Ioo, zero_sub, zero_add]
    exact hab₁ (hball₁ y hy) (hballε₁ r hr')
  refine ⟨Φ, hΦ_an, hΦ_zero, δ, hδ, η, hη, ?_, ?_⟩
  · intro y hy t ht
    have hy' : y ∈ ball a r₁ := ball_subset_ball (min_le_left _ _) hy
    have hηε : η ≤ ε₁ := (min_le_left (ε₁ / 2) ε₂).trans (half_le_self hε₁.le)
    have ht' : t ∈ Ioo (-ε₁) ε₁ := Ioo_subset_Ioo (neg_le_neg hηε) hηε ht
    exact (hode_loc y hy' t ht').1
  · intro y hy t ht s hs
    have hy₁ : y ∈ ball a r₁ := ball_subset_ball (min_le_left _ _) hy
    have hy₂ : y ∈ ball a r₂ := ball_subset_ball (min_le_right _ _) hy
    have ht₂ : t ∈ ball (0 : ℝ) ε₂ := by
      rw [Real.ball_eq_Ioo, zero_sub, zero_add]
      exact Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _) ht
    have hΦyt : Φ y t ∈ ball a r₁ := hab₂ (hball₂ y hy₂) (hballε₂ t ht₂)
    have hηε₁ : η ≤ ε₁ / 2 := min_le_left _ _
    have hf : ∀ r ∈ Ioo (-η) η,
        HasDerivAt (Φ (Φ y t)) (w (Φ (Φ y t) r)) r ∧ Φ (Φ y t) r ∈ u := by
      intro r hr
      have hr₁' : r ∈ Ioo (-ε₁) ε₁ :=
        ⟨by linarith [hr.1, hηε₁, hε₁], by linarith [hr.2, hηε₁, hε₁]⟩
      exact hode_loc (Φ y t) hΦyt r hr₁'
    have hg : ∀ r ∈ Ioo (-η) η,
        HasDerivAt (fun r' ↦ Φ y (t + r')) (w (Φ y (t + r))) r ∧ Φ y (t + r) ∈ u := by
      intro r hr
      have htr : t + r ∈ Ioo (-ε₁) ε₁ :=
        ⟨by linarith [ht.1, hr.1, hηε₁], by linarith [ht.2, hr.2, hηε₁]⟩
      obtain ⟨hder, hmem⟩ := hode_loc y hy₁ (t + r) htr
      have hshift : HasDerivAt (fun r' : ℝ ↦ t + r') 1 r := by
        simpa using (hasDerivAt_id r).const_add t
      exact ⟨by simpa [Function.comp_def] using hder.scomp r hshift, hmem⟩
    have heq0 : Φ (Φ y t) 0 = Φ y (t + 0) := by simp [hΦ_zero]
    have h0mem : (0 : ℝ) ∈ Ioo (-η) η := ⟨neg_lt_zero.mpr hη, hη⟩
    exact ODE_solution_unique_of_mem_Ioo (fun _ _ ↦ hwK) h0mem hf hg heq0 hs

end FlowBoxMap

section AnalyticStraightening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At the origin, the derivative of `localFlowBoxMap` for a local flow of `w` is the identity. -/
private lemma hasFDerivAt_localFlowBoxMap_zero {Φ : E → ℝ → E} {w : E → E} {a : E}
    {ℓ : E →L[ℝ] ℝ} (hΦ_diff : DifferentiableAt ℝ (fun p : E × ℝ ↦ Φ p.1 p.2) (a, 0))
    (hΦ_zero : ∀ y, Φ y 0 = y) (hΦ_ode0 : HasDerivAt (Φ a) (w a) 0) :
    HasFDerivAt (localFlowBoxMap Φ a (w a) ℓ) (ContinuousLinearMap.id ℝ E) 0 := by
  set D := fderiv ℝ (fun p : E × ℝ ↦ Φ p.1 p.2) (a, 0)
  have hDx (h : E) : D (h, 0) = h := by
    have h₁ := hΦ_diff.hasFDerivAt.comp a (hasFDerivAt_prodMk_left (𝕜 := ℝ) a (0 : ℝ))
    have h₂ : HasFDerivAt (fun x : E ↦ Φ x 0) (ContinuousLinearMap.id ℝ E) a := by
      rw [show (fun x : E ↦ Φ x 0) = id from funext hΦ_zero]
      exact hasFDerivAt_id a
    simpa using congrArg (fun L : E →L[ℝ] E ↦ L h) (h₁.unique h₂)
  have hDt : D (0, 1) = w a := by
    have h₁ := hΦ_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) a).prodMk (hasDerivAt_id (0 : ℝ)))
    exact h₁.unique hΦ_ode0
  have harg0 : localFlowBoxArg a (w a) ℓ 0 = (a, 0) := by simp [localFlowBoxArg]
  have hcomp : HasFDerivAt (localFlowBoxMap Φ a (w a) ℓ)
      (D.comp (((ContinuousLinearMap.id ℝ E) - ℓ.smulRight (w a)).prod ℓ)) 0 := by
    have hΦ' : HasFDerivAt (fun p : E × ℝ ↦ Φ p.1 p.2) D (localFlowBoxArg a (w a) ℓ 0) := by
      simpa [harg0] using hΦ_diff.hasFDerivAt
    exact hΦ'.comp 0 (hasFDerivAt_localFlowBoxArg a (w a) ℓ 0)
  refine hcomp.congr_fderiv ?_
  ext h
  have hsplit : ((h - ℓ h • w a, ℓ h) : E × ℝ) =
      (h - ℓ h • w a, 0) + ℓ h • ((0 : E), (1 : ℝ)) := by simp
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.prod_apply, sub_apply, ContinuousLinearMap.smulRight_apply]
  rw [hsplit, map_add, map_smul, hDx, hDt]
  simp

variable [FiniteDimensional ℝ E]

/-- **Real-analytic straightening (flow-box) theorem**, pointwise `AnalyticAt` version.
If `w : E → E` on a finite-dimensional real normed space `E` is real-analytic at `a` with
`w a ≠ 0`, there is an open partial homeomorphism `φ` of `E` with `a ∈ φ.source`, `φ`
real-analytic on `φ.source`, `φ.symm` real-analytic on `φ.target`, and
`fderiv ℝ φ y (w y) = w a` for every `y ∈ φ.source`. -/
theorem exists_openPartialHomeomorph_fderiv_eq_const_of_analyticAt
    {w : E → E} {a : E} (hw : AnalyticAt ℝ w a) (ha : w a ≠ 0) :
    ∃ φ : OpenPartialHomeomorph E E, a ∈ φ.source ∧ AnalyticOnNhd ℝ φ φ.source ∧
      AnalyticOnNhd ℝ φ.symm φ.target ∧ ∀ y ∈ φ.source, fderiv ℝ φ y (w y) = w a := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨Φ, hΦ_an, hΦ_zero, δ, hδ, η, hη, hΦ_ode, hΦ_add⟩ := exists_localFlow_semigroup hw
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) ha
  set u := w a
  set ψ := localFlowBoxMap Φ a u ℓ
  have hψ_eq : ψ = (fun p : E × ℝ ↦ Φ p.1 p.2) ∘ localFlowBoxArg a u ℓ := rfl
  have hψ_an : AnalyticAt ℝ ψ 0 := by
    rw [hψ_eq]
    exact hΦ_an.comp_of_eq (analyticAt_localFlowBoxArg a u ℓ 0) (by simp [localFlowBoxArg])
  have hψ0 : ψ 0 = a := by simp [ψ, localFlowBoxMap, hΦ_zero]
  have hode0 : HasDerivAt (Φ a) (w a) 0 := by
    have h := hΦ_ode a (mem_ball_self hδ) 0 ⟨neg_lt_zero.mpr hη, hη⟩
    rwa [hΦ_zero] at h
  have hψ0' : HasFDerivAt ψ (ContinuousLinearMap.id ℝ E) 0 :=
    hasFDerivAt_localFlowBoxMap_zero hΦ_an.differentiableAt hΦ_zero hode0
  have harg_cont : Continuous (localFlowBoxArg a u ℓ) := by
    unfold localFlowBoxArg
    fun_prop
  have hψ_diff_ev : ∀ᶠ z in 𝓝 (0 : E), DifferentiableAt ℝ ψ z := by
    filter_upwards [(isOpen_analyticAt ℝ ψ).mem_nhds hψ_an] with z hz
    exact hz.differentiableAt
  have hbase_mem : ∀ᶠ z in 𝓝 (0 : E), a + (z - ℓ z • u) ∈ ball a δ :=
    (continuous_fst.comp harg_cont).continuousAt.eventually_mem
      (by simpa [localFlowBoxArg] using ball_mem_nhds a hδ)
  have htime_mem : ∀ᶠ z in 𝓝 (0 : E), ℓ z ∈ Ioo (-η) η :=
    ℓ.continuous.continuousAt.eventually_mem (by simpa using Ioo_mem_nhds (neg_lt_zero.mpr hη) hη)
  have hψ_mem : ∀ᶠ z in 𝓝 (0 : E), ψ z ∈ ball a δ :=
    hψ_an.continuousAt.eventually_mem (by simpa [hψ0] using ball_mem_nhds a hδ)
  have hψu_ev : ∀ᶠ z in 𝓝 (0 : E), fderiv ℝ ψ z u = w (ψ z) := by
    filter_upwards [hψ_diff_ev, hbase_mem, htime_mem, hψ_mem] with z hz_diff hzb hzt hzψ
    have h₁ : HasDerivAt (fun s : ℝ ↦ ψ (z + s • u)) (fderiv ℝ ψ z u) 0 := by
      have hline : HasDerivAt (fun s : ℝ ↦ z + s • u) u 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
      have hdiff : HasFDerivAt ψ (fderiv ℝ ψ z) (z + (0 : ℝ) • u) := by
        simpa using hz_diff.hasFDerivAt
      exact hdiff.comp_hasDerivAt (0 : ℝ) hline
    have h₂ : HasDerivAt (fun s : ℝ ↦ ψ (z + s • u)) (w (ψ z)) 0 := by
      have hode := hΦ_ode (ψ z) hzψ 0 ⟨neg_lt_zero.mpr hη, hη⟩
      rw [hΦ_zero] at hode
      refine hode.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hη) hη)
        fun s hs ↦ ?_)
      have hsub : z + s • u - (ℓ z + s) • u = z - ℓ z • u := by
        rw [add_smul]
        abel
      have hℓs : ℓ (z + s • u) = ℓ z + s := by
        simp [map_add, map_smul, hℓ, smul_eq_mul]
      change Φ (a + (z + s • u - ℓ (z + s • u) • u)) (ℓ (z + s • u)) = Φ (ψ z) s
      rw [hℓs, hsub]
      exact (hΦ_add (a + (z - ℓ z • u)) hzb (ℓ z) hzt s hs).symm
    exact h₁.unique h₂
  obtain ⟨r, hr, hball_r⟩ := Metric.eventually_nhds_iff_ball.mp hψu_ev
  obtain ⟨Θ, hΘ, h0Θ, hΘ_sub, hΘ_an, hΘ_symm_an⟩ :=
    hψ_an.exists_openPartialHomeomorph (L := ContinuousLinearEquiv.refl ℝ E)
      (by simp [hψ0'.fderiv]) (ball_mem_nhds 0 hr)
  refine ⟨Θ.symm, ?_, hΘ_symm_an, ?_, ?_⟩
  · have h0t : Θ 0 ∈ Θ.target := Θ.map_source h0Θ
    rwa [hΘ, hψ0] at h0t
  · rw [OpenPartialHomeomorph.symm_symm, hΘ]
    exact hΘ_an
  · intro y hy
    have hz_src : Θ.symm y ∈ Θ.source := Θ.map_target hy
    have hψz : ψ (Θ.symm y) = y := by
      have := Θ.right_inv hy
      rwa [hΘ] at this
    have hcomp_id : Θ.symm ∘ ψ =ᶠ[𝓝 (Θ.symm y)] id :=
      eventually_of_mem (Θ.open_source.mem_nhds hz_src) fun x hx ↦ by
        rw [Function.comp_apply, ← hΘ, Θ.left_inv hx, id]
    have hψ_diff : DifferentiableAt ℝ ψ (Θ.symm y) := (hΘ_an _ hz_src).differentiableAt
    have hsymm_diff : DifferentiableAt ℝ Θ.symm y := (hΘ_symm_an _ hy).differentiableAt
    have hsymm_at : HasFDerivAt Θ.symm (fderiv ℝ Θ.symm y) (ψ (Θ.symm y)) := by
      rw [hψz]
      exact hsymm_diff.hasFDerivAt
    have hd_comp : HasFDerivAt (Θ.symm ∘ ψ)
        ((fderiv ℝ Θ.symm y).comp (fderiv ℝ ψ (Θ.symm y))) (Θ.symm y) :=
      hsymm_at.comp (Θ.symm y) hψ_diff.hasFDerivAt
    have hid_fderiv := (hd_comp.congr_of_eventuallyEq hcomp_id.symm).unique (hasFDerivAt_id _)
    have h_apply := congrArg (fun L : E →L[ℝ] E ↦ L u) hid_fderiv
    have hψu_z : fderiv ℝ ψ (Θ.symm y) u = w y := by
      have h := hball_r (Θ.symm y) (hΘ_sub hz_src)
      rwa [hψz] at h
    simpa [ContinuousLinearMap.comp_apply, hψu_z] using h_apply

/-- **Real-analytic straightening (flow-box) theorem**, `ContDiffOn ℝ ω` version.
If `w : E → E` on a finite-dimensional real normed space `E` is `C^ω` on a neighborhood `s ∈ 𝓝 a`
and `w a ≠ 0`, there exists an open partial homeomorphism `φ` of `E` with `a ∈ φ.source`,
`AnalyticOnNhd ℝ φ φ.source`, `AnalyticOnNhd ℝ φ.symm φ.target`, and
`fderiv ℝ φ y (w y) = w a` for every `y ∈ φ.source`. -/
theorem exists_openPartialHomeomorph_fderiv_eq_const_omega
    {w : E → E} {s : Set E} {a : E} (hw : ContDiffOn ℝ ω w s) (hs : s ∈ 𝓝 a) (ha : w a ≠ 0) :
    ∃ φ : OpenPartialHomeomorph E E, a ∈ φ.source ∧ AnalyticOnNhd ℝ φ φ.source ∧
      AnalyticOnNhd ℝ φ.symm φ.target ∧ ∀ y ∈ φ.source, fderiv ℝ φ y (w y) = w a :=
  exists_openPartialHomeomorph_fderiv_eq_const_of_analyticAt (hw.contDiffAt hs).analyticAt ha

/-- **Real-analytic straightening (flow-box) theorem**, `AnalyticOnNhd` version.
If `w : E → E` on a finite-dimensional real normed space `E` is real-analytic on a neighborhood
`s ∈ 𝓝 a` and `w a ≠ 0`, there exists an open partial homeomorphism `φ` of `E` with
`a ∈ φ.source`, `AnalyticOnNhd ℝ φ φ.source`, `AnalyticOnNhd ℝ φ.symm φ.target`, and
`fderiv ℝ φ y (w y) = w a` for every `y ∈ φ.source`. -/
theorem exists_openPartialHomeomorph_fderiv_eq_const_of_analyticOnNhd
    {w : E → E} {s : Set E} {a : E} (hw : AnalyticOnNhd ℝ w s) (hs : s ∈ 𝓝 a) (ha : w a ≠ 0) :
    ∃ φ : OpenPartialHomeomorph E E, a ∈ φ.source ∧ AnalyticOnNhd ℝ φ φ.source ∧
      AnalyticOnNhd ℝ φ.symm φ.target ∧ ∀ y ∈ φ.source, fderiv ℝ φ y (w y) = w a :=
  exists_openPartialHomeomorph_fderiv_eq_const_of_analyticAt (hw a (mem_of_mem_nhds hs)) ha

end AnalyticStraightening

section UnifiedStraightening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Unified flow-box straightening theorem** across all regularity orders `n : ℕ∞ω` with
`1 ≤ n` (finite `k ≥ 1`, smooth `∞`, and real-analytic `ω`). If `w : E → E` on a
finite-dimensional real normed space `E` is `C^n` on a neighborhood `s ∈ 𝓝 a` with `w a ≠ 0`,
there exists an open partial homeomorphism `φ` of `E` with `a ∈ φ.source`, `φ` `C^n` on
`φ.source`, `φ.symm` `C^n` on `φ.target`, and `fderiv ℝ φ y (w y) = w a` for every
`y ∈ φ.source`. -/
theorem exists_openPartialHomeomorph_fderiv_eq_const_withTop
    {n : ℕ∞ω} (hn : 1 ≤ n) {w : E → E} {s : Set E} {a : E}
    (hw : ContDiffOn ℝ n w s) (hs : s ∈ 𝓝 a) (ha : w a ≠ 0) :
    ∃ φ : OpenPartialHomeomorph E E, a ∈ φ.source ∧
      (∀ y ∈ φ.source, ContDiffAt ℝ n φ y) ∧
      (∀ z ∈ φ.target, ContDiffAt ℝ n φ.symm z) ∧
      ∀ y ∈ φ.source, fderiv ℝ φ y (w y) = w a := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  match n with
  | ω =>
    obtain ⟨φ, haφ, hφ, hφ_symm, hderiv⟩ :=
      exists_openPartialHomeomorph_fderiv_eq_const_omega hw hs ha
    exact ⟨φ, haφ, fun y hy ↦ (hφ y hy).contDiffAt, fun z hz ↦ (hφ_symm z hz).contDiffAt, hderiv⟩
  | (m : ℕ∞) =>
    have hm : (1 : ℕ∞) ≤ m := WithTop.coe_le_coe.mp hn
    exact TauCeti.exists_openPartialHomeomorph_fderiv_eq_const hm hw hs ha

omit [FiniteDimensional ℝ E] in
/-- On the source of a `C^n` (`1 ≤ n`) open partial homeomorphism `φ : OpenPartialHomeomorph E E`,
`fderiv ℝ (φ.symm) (φ x)` is a right inverse to `fderiv ℝ φ x`. -/
private lemma fderiv_comp_fderiv_symm {n : ℕ∞ω} (hn : 1 ≤ n) {φ : OpenPartialHomeomorph E E}
    (hφ : ∀ y ∈ φ.source, ContDiffAt ℝ n φ y)
    (hφ_symm : ∀ z ∈ φ.target, ContDiffAt ℝ n φ.symm z)
    {x : E} (hx : x ∈ φ.source) :
    (fderiv ℝ φ x).comp (fderiv ℝ φ.symm (φ x)) = ContinuousLinearMap.id ℝ E := by
  have hn0 : n ≠ 0 := (lt_of_lt_of_le zero_lt_one hn).ne'
  have htx : φ x ∈ φ.target := φ.map_source hx
  have hd_φ : DifferentiableAt ℝ φ x := (hφ x hx).differentiableAt hn0
  have hd_symm : DifferentiableAt ℝ φ.symm (φ x) := (hφ_symm (φ x) htx).differentiableAt hn0
  have hd_φ_at : HasFDerivAt φ (fderiv ℝ φ x) (φ.symm (φ x)) := by
    rw [φ.left_inv hx]
    exact hd_φ.hasFDerivAt
  have hd_comp : HasFDerivAt (φ ∘ φ.symm)
      ((fderiv ℝ φ x).comp (fderiv ℝ φ.symm (φ x))) (φ x) :=
    hd_φ_at.comp (φ x) hd_symm.hasFDerivAt
  have hcomp_id : φ ∘ φ.symm =ᶠ[𝓝 (φ x)] id :=
    eventually_of_mem (φ.open_target.mem_nhds htx) fun z hz ↦ by
      rw [Function.comp_apply, φ.right_inv hz, id]
  exact (hd_comp.congr_of_eventuallyEq hcomp_id.symm).unique (hasFDerivAt_id _)

/-- **Local first integrals near a nonvanishing point.**
Let `E` be a finite-dimensional real normed space of dimension `d := Module.finrank ℝ E`, `n : ℕ∞ω`
with `1 ≤ n`, and `w : E → E` be `C^n` on a neighborhood `s ∈ 𝓝 a` with `w a ≠ 0`. Then there exist
an open neighborhood `Ω ⊆ s` of `a` and `d - 1` functions `I : Fin (d - 1) → E → ℝ` that are `C^n`
on `Ω`, satisfy `fderiv ℝ (I j) x (w x) = 0` for every `j` and `x ∈ Ω`, and have everywhere
linearly independent Fréchet derivatives `fun j ↦ fderiv ℝ (I j) x` on `Ω`. -/
theorem exists_flowBox_firstIntegrals_of_ne_zero
    {n : ℕ∞ω} (hn : 1 ≤ n) {w : E → E} {s : Set E} {a : E}
    (hw : ContDiffOn ℝ n w s) (hs : s ∈ 𝓝 a) (ha : w a ≠ 0) :
    ∃ Ω : Set E, IsOpen Ω ∧ a ∈ Ω ∧ Ω ⊆ s ∧
      ∃ I : Fin (Module.finrank ℝ E - 1) → E → ℝ,
        (∀ j, ContDiffOn ℝ n (I j) Ω) ∧
        (∀ j, ∀ x ∈ Ω, fderiv ℝ (I j) x (w x) = 0) ∧
        ∀ x ∈ Ω, LinearIndependent ℝ (fun j ↦ fderiv ℝ (I j) x) := by
  obtain ⟨φ, haφ, hφ, hφ_symm, hderiv⟩ :=
    exists_openPartialHomeomorph_fderiv_eq_const_withTop hn hw hs ha
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) ha
  let u := w a
  let ℓL : E →ₗ[ℝ] ℝ := ℓ
  let K : Submodule ℝ E := LinearMap.ker ℓL
  have hrange : LinearMap.range ℓL = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨r • u, ?_⟩
    simp [ℓL, u, hℓ]
  have hKrank : Module.finrank ℝ K = Module.finrank ℝ E - 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker ℓL
    rw [hrange, finrank_top, Module.finrank_self] at h
    change 1 + Module.finrank ℝ K = Module.finrank ℝ E at h
    omega
  let bK : Module.Basis (Fin (Module.finrank ℝ E - 1)) ℝ K := Module.finBasisOfFinrankEq ℝ K hKrank
  let P : E →ₗ[ℝ] K :=
    { toFun := fun x ↦ ⟨x - ℓ x • u, by simp [K, ℓL, u, hℓ]⟩
      map_add' := fun x y ↦ by ext; simp [add_smul]; abel
      map_smul' := fun c x ↦ by ext; simp [smul_smul, smul_sub] }
  let α : Fin (Module.finrank ℝ E - 1) → E →L[ℝ] ℝ :=
    fun j ↦ ((bK.coord j).comp P).toContinuousLinearMap
  have hαu (j : Fin (Module.finrank ℝ E - 1)) : α j u = 0 := by
    have hPu : P u = 0 := by ext; simp [P, u, hℓ]
    simp [α, hPu]
  have hαbK (j i : Fin (Module.finrank ℝ E - 1)) :
      α j (bK i : E) = if i = j then 1 else 0 := by
    have hPi : P (bK i : E) = bK i := by
      ext
      have hiK : ℓ (bK i : E) = 0 := (bK i).property
      simp [P, hiK]
    simp [α, hPi, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
  let Ω : Set E := φ.source ∩ interior s
  have hΩ_open : IsOpen Ω := φ.open_source.inter isOpen_interior
  have haΩ : a ∈ Ω := ⟨haφ, mem_interior_iff_mem_nhds.mpr hs⟩
  have hΩs : Ω ⊆ s := inter_subset_right.trans interior_subset
  let I : Fin (Module.finrank ℝ E - 1) → E → ℝ := fun j x ↦ α j (φ x)
  have hn0 : n ≠ 0 := (lt_of_lt_of_le zero_lt_one hn).ne'
  have hIfderiv (j : Fin (Module.finrank ℝ E - 1)) {x : E} (hx : x ∈ Ω) :
      fderiv ℝ (I j) x = (α j).comp (fderiv ℝ φ x) := by
    have hφ_diff : DifferentiableAt ℝ φ x := (hφ x hx.1).differentiableAt hn0
    exact ((α j).hasFDerivAt.comp x hφ_diff.hasFDerivAt).fderiv
  refine ⟨Ω, hΩ_open, haΩ, hΩs, I, ?_, ?_, ?_⟩
  · intro j
    rw [hΩ_open.contDiffOn_iff]
    intro x hx
    exact (α j).contDiff.contDiffAt.comp x (hφ x hx.1)
  · intro j x hx
    rw [hIfderiv j hx, ContinuousLinearMap.comp_apply, hderiv x hx.1, hαu j]
  · intro x hx
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hcomp_id := fderiv_comp_fderiv_symm hn hφ hφ_symm hx.1
    have heval := congrArg (fun L : E →L[ℝ] ℝ ↦ L (fderiv ℝ φ.symm (φ x) (bK i : E))) hg
    simp only [zero_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at heval
    have hterm (j : Fin (Module.finrank ℝ E - 1)) :
        fderiv ℝ (I j) x (fderiv ℝ φ.symm (φ x) (bK i : E)) = if i = j then 1 else 0 := by
      rw [hIfderiv j hx, ContinuousLinearMap.comp_apply]
      have hid := congrArg (fun L : E →L[ℝ] E ↦ L (bK i : E)) hcomp_id
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid
      rw [hid, hαbK j i]
    simp_rw [hterm] at heval
    simpa using heval

end UnifiedStraightening

end PaperLib.Dynamics

end
