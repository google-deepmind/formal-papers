/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.Green.HarmonicIdentities
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import TauCeti.Analysis.PDE.Perron.Basic
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import PaperLib.NumericalAnalysis.FiniteDifference.DiscreteHarmonicBarrier
import PaperLib.NumericalAnalysis.FiniteDifference.LatticePotentialAsymptotics
import PaperLib.NumericalAnalysis.FiniteDifference.LatticePotentialFourier
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Flux
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gradient
import TauCeti.Analysis.PDE.Perron.Barrier

/-!
# Continuous and Five-Point Discrete Planar Dirichlet Green's Functions

This module develops the continuous planar Dirichlet Green's function on bounded open domains
`U ⊆ ℂ` satisfying the exterior sphere condition (`0 ∈ U`), the five-point discrete Dirichlet
Green's function on uniform square lattices `h ℤ × h ℤ`, base cases and sharpness witnesses, and
the Duffin / Bramble–Hubbard / Thomée pointwise convergence theorem as `h → 0⁺`.

## Main definitions

* `NumericalAnalysis.HasPlanarExteriorSphere`: exterior sphere regularity on `ℂ`.
* `NumericalAnalysis.planarDirichletCorrector`, `NumericalAnalysis.planarDirichletGreen`:
  canonical Perron harmonic corrector `g` and Dirichlet Green's function
  `G_U(z) = -(2π)⁻¹ log ‖z‖ + g(z)`.
* `NumericalAnalysis.gridPoint2D`, `NumericalAnalysis.gridSnap2D`,
  `NumericalAnalysis.discreteGridSupport`, `NumericalAnalysis.discreteLaplacian5`,
  `NumericalAnalysis.discretePlanarGreen`: five-point discrete Dirichlet Green's function.

## Main results

* `NumericalAnalysis.planarDirichletCorrector_harmonicOnNhd`,
  `NumericalAnalysis.planarDirichletCorrector_continuousOn`,
  `NumericalAnalysis.planarDirichletCorrector_eqOn_frontier`,
  `NumericalAnalysis.planarDirichletCorrector_unique`,
  `NumericalAnalysis.planarDirichletCorrector_lipschitzOn_closedBall`,
  `NumericalAnalysis.planarDirichletGreen_harmonicOnNhd`,
  `NumericalAnalysis.planarDirichletGreen_nonneg`,
  `NumericalAnalysis.integral_normalDerivFlux_planarDirichletGreen_circleMap`,
  `NumericalAnalysis.integral_normalDerivFlux_planarDirichletGreen_cycle`:
  existence, uniqueness, interior Lipschitz bound on `g`, nonnegativity, and contour flux identity.
* `NumericalAnalysis.discretePlanarGreen_eq`,
  `NumericalAnalysis.discretePlanarGreen_eq_zero_of_notMem`,
  `NumericalAnalysis.discretePlanarGreen_unique`,
  `NumericalAnalysis.discretePlanarGreen_nonneg`,
  `NumericalAnalysis.discretePlanarGreen_zero_pos`:
  properties of the five-point discrete Dirichlet Green's function.
* `NumericalAnalysis.discretePlanarGreen_tendsto_planarDirichletGreen`,
  `NumericalAnalysis.scaledDiscretePoisson_tendsto_planarDirichletGreen`:
  Duffin / Bramble–Hubbard / Thomée pointwise convergence as `h → 0⁺`.

## References

* R. J. Duffin, *Discrete potential theory*, Duke Math. J. **20** (1953), 233–251.
* J. H. Bramble and B. E. Hubbard, *On the formulation of finite difference analogues of the
  Dirichlet problem for Poisson's equation*, Numer. Math. **4** (1962), 313–327.
* V. Thomée, *Discrete interior Schauder estimates for elliptic difference operators*, J. Soc.
  Indust. Appl. Math. **12** (1964), 650–664.
* Akif Ibragimov, Ernest Zakirov, Ilya Indrupskiy, Daniil Anikeev, *Fundamentals in Peaceman
  Model for Well-Block radius For Non-Linear Flows Near Well*, arXiv:2203.10140 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped BigOperators Real

namespace NumericalAnalysis

/-! ### 1. Continuous Planar Dirichlet Green's Function -/

/-- A subset `U ⊆ ℂ` satisfies the **exterior sphere condition** if at every boundary point
`ξ ∈ frontier U` there exists a center `y ≠ ξ` whose closed disk `closedBall y (dist ξ y)` meets
`closure U` only at `ξ`. -/
@[expose] def HasPlanarExteriorSphere (U : Set ℂ) : Prop :=
  ∀ ξ ∈ frontier U, ∃ y : ℂ, y ≠ ξ ∧ ∀ x ∈ closure U, x ≠ ξ → dist ξ y < dist x y

/-- Definitional equality for `NumericalAnalysis.HasPlanarExteriorSphere`. -/
theorem hasPlanarExteriorSphere_def (U : Set ℂ) :
    HasPlanarExteriorSphere U =
      (∀ ξ ∈ frontier U, ∃ y : ℂ, y ≠ ξ ∧ ∀ x ∈ closure U, x ≠ ξ → dist ξ y < dist x y) := rfl

/-- Characterization of `NumericalAnalysis.HasPlanarExteriorSphere`. -/
@[simp, grind =]
theorem hasPlanarExteriorSphere_iff (U : Set ℂ) :
    HasPlanarExteriorSphere U ↔
      ∀ ξ ∈ frontier U, ∃ y : ℂ, y ≠ ξ ∧ ∀ x ∈ closure U, x ≠ ξ → dist ξ y < dist x y := Iff.rfl

/-- Every open ball `ball c R` satisfies `HasPlanarExteriorSphere`. -/
theorem hasPlanarExteriorSphere_ball (c : ℂ) {R : ℝ} (hR : 0 < R) :
    HasPlanarExteriorSphere (ball c R) := by
  intro ξ hξ
  have hfr : ξ ∈ sphere c R := by
    simpa [frontier_ball c hR.ne'] using hξ
  have hdist : dist ξ c = R := mem_sphere.mp hfr
  have hξc : ξ ≠ c := by
    intro h
    rw [h, dist_self] at hdist
    exact hR.ne hdist
  refine ⟨2 • ξ - c, ?_, fun x hx hxξ ↦ ?_⟩
  · intro heq
    have hsub : ξ - c = 0 := by
      calc ξ - c = (2 • ξ - c) - ξ := by rw [two_smul]; abel
        _ = ξ - ξ := by rw [heq]
        _ = 0 := sub_self ξ
    exact hξc (sub_eq_zero.mp hsub)
  · have hcl : dist x c ≤ R := by
      simpa [closure_ball c hR.ne'] using hx
    have hnormξ : ‖ξ - c‖ = R := by simpa [dist_eq_norm] using hdist
    have hnormx : ‖x - c‖ ≤ R := by simpa [dist_eq_norm] using hcl
    have hnorm_y : dist ξ (2 • ξ - c) = R := by
      rw [dist_eq_norm]
      have : ξ - (2 • ξ - c) = -(ξ - c) := by
        rw [two_smul]
        abel
      rw [this, norm_neg, hnormξ]
    rw [hnorm_y, dist_eq_norm]
    have hdiff : x - (2 • ξ - c) = (x - c) - (2 : ℝ) • (ξ - c) := by
      rw [two_smul, two_smul ℝ]
      abel
    rw [hdiff]
    have hsq : R ^ 2 < ‖(x - c) - (2 : ℝ) • (ξ - c)‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_ofNat, real_inner_smul_right, hnormξ]
      have hcs : ⟪x - c, ξ - c⟫_ℝ ≤ ‖x - c‖ * R := by
        simpa [hnormξ] using real_inner_le_norm (x - c) (ξ - c)
      rcases eq_or_lt_of_le hnormx with hxeq | hxlt
      · have hinner : ⟪x - c, ξ - c⟫_ℝ < R ^ 2 := by
          rcases eq_or_lt_of_le (hcs.trans_eq (by rw [hxeq, ← sq])) with heq | hlt
          · exfalso
            have hsub_sq : ‖(x - c) - (ξ - c)‖ ^ 2 ≤ 0 := by
              rw [norm_sub_sq_real, hnormξ, hxeq, heq]
              linarith
            have h0 : ‖(x - c) - (ξ - c)‖ = 0 := by
              nlinarith [norm_nonneg ((x - c) - (ξ - c))]
            rw [norm_eq_zero, sub_sub_sub_cancel_right, sub_eq_zero] at h0
            exact hxξ h0
          · exact hlt
        rw [hxeq]
        nlinarith
      · have hnn : 0 ≤ ‖x - c‖ := norm_nonneg _
        nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

/-- Canonical harmonic corrector `g_U` for the planar Dirichlet Green's function on `U`,
constructed via Perron's method (`TauCeti.perronSolution`) for boundary data
`-TauCeti.planarNewtonianKernel`. -/
@[expose] def planarDirichletCorrector (U : Set ℂ) (z : ℂ) : ℝ :=
  TauCeti.perronSolution U (fun w ↦ -TauCeti.planarNewtonianKernel w) z

/-- Defining formula for `NumericalAnalysis.planarDirichletCorrector`. -/
theorem planarDirichletCorrector_def (U : Set ℂ) (z : ℂ) :
    planarDirichletCorrector U z =
      TauCeti.perronSolution U (fun w ↦ -TauCeti.planarNewtonianKernel w) z := rfl

/-- Canonical planar Dirichlet Green's function `G_U(z) = -(2π)⁻¹ log ‖z‖ + g_U(z)` on `U ⊆ ℂ`
with pole at the origin. -/
@[expose] def planarDirichletGreen (U : Set ℂ) (z : ℂ) : ℝ :=
  TauCeti.planarNewtonianKernel z + planarDirichletCorrector U z

/-- Defining formula for `NumericalAnalysis.planarDirichletGreen`. -/
theorem planarDirichletGreen_def (U : Set ℂ) (z : ℂ) :
    planarDirichletGreen U z =
      TauCeti.planarNewtonianKernel z + planarDirichletCorrector U z := rfl

private lemma zero_notMem_frontier_of_isOpen {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) :
    (0 : ℂ) ∉ frontier U := by
  intro hfr
  exact hfr.2 (hU.interior_eq.symm ▸ h0)

private lemma continuousOn_neg_planarNewtonianKernel_frontier {U : Set ℂ}
    (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) :
    ContinuousOn (fun w : ℂ ↦ -TauCeti.planarNewtonianKernel w) (frontier U) := by
  refine continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun ξ ↦ ?_)
  have hne : (ξ : ℂ) ≠ 0 := fun h ↦ zero_notMem_frontier_of_isOpen hU h0 (h ▸ ξ.property)
  exact ((TauCeti.contDiffAt_planarNewtonianKernel (n := 0) hne).continuousAt.neg).comp
    continuous_subtypeVal.continuousAt

private lemma exists_isBarrier_of_hasPlanarExteriorSphere {U : Set ℂ}
    (hU_ext : HasPlanarExteriorSphere U) :
    ∀ ξ ∈ frontier U, ∃ w, TauCeti.IsBarrier U ξ w := by
  intro ξ hξ
  obtain ⟨y, hyξ, hy⟩ := hU_ext ξ hξ
  exact ⟨_, TauCeti.isBarrier_log_norm_sub Complex.finrank_real_complex hyξ.symm hy⟩

/-- The canonical corrector `planarDirichletCorrector U` is harmonic on `U`. -/
theorem planarDirichletCorrector_harmonicOnNhd {U : Set ℂ} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (h0 : (0 : ℂ) ∈ U) :
    HarmonicOnNhd (planarDirichletCorrector U) U := by
  have hgb : Bornology.IsBounded ((fun w ↦ -TauCeti.planarNewtonianKernel w) '' frontier U) :=
    ((hb.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure).image_of_continuousOn
      (continuousOn_neg_planarNewtonianKernel_frontier hU h0)).isBounded
  exact TauCeti.harmonicOnNhd_perronSolution hU hb hgb.bddAbove
    (TauCeti.perronFamily_nonempty hgb.bddBelow)

/-- Under the exterior sphere condition, `planarDirichletCorrector U` is continuous on
`closure U`. -/
theorem planarDirichletCorrector_continuousOn {U : Set ℂ} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (h0 : (0 : ℂ) ∈ U) (hext : HasPlanarExteriorSphere U) :
    ContinuousOn (planarDirichletCorrector U) (closure U) :=
  TauCeti.continuousOn_perronSolution hU hb
    (exists_isBarrier_of_hasPlanarExteriorSphere hext)
    (continuousOn_neg_planarNewtonianKernel_frontier hU h0)

/-- Under the exterior sphere condition, `planarDirichletCorrector U` matches
`-TauCeti.planarNewtonianKernel` on `frontier U`. -/
theorem planarDirichletCorrector_eqOn_frontier {U : Set ℂ} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (h0 : (0 : ℂ) ∈ U) (hext : HasPlanarExteriorSphere U) :
    EqOn (planarDirichletCorrector U) (fun w ↦ -TauCeti.planarNewtonianKernel w) (frontier U) := by
  have hcont := continuousOn_neg_planarNewtonianKernel_frontier hU h0
  have hgb : Bornology.IsBounded ((fun w ↦ -TauCeti.planarNewtonianKernel w) '' frontier U) :=
    ((hb.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure).image_of_continuousOn hcont).isBounded
  intro ξ hξ
  obtain ⟨w, hw⟩ := exists_isBarrier_of_hasPlanarExteriorSphere hext ξ hξ
  exact TauCeti.perronSolution_eq_of_isBarrier hU hb hgb hw (hcont ξ hξ)
    (frontier_subset_closure hξ)

/-- Uniqueness of the Dirichlet harmonic corrector on `closure U`. -/
theorem planarDirichletCorrector_unique {U : Set ℂ} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {g₁ g₂ : ℂ → ℝ}
    (hg₁_harm : HarmonicOnNhd g₁ U) (hg₁_cont : ContinuousOn g₁ (closure U))
    (hg₂_harm : HarmonicOnNhd g₂ U) (hg₂_cont : ContinuousOn g₂ (closure U))
    (hbdry : EqOn g₁ g₂ (frontier U)) :
    EqOn g₁ g₂ (closure U) := by
  have h0 : HarmonicOnNhd (fun _ : ℂ ↦ (0 : ℝ)) U := fun _ _ ↦ harmonicAt_const 0
  have hdiff₁ : HarmonicOnNhd (g₁ - g₂) U := hg₁_harm.sub hg₂_harm
  have hdiff₂ : HarmonicOnNhd (g₂ - g₁) U := hg₂_harm.sub hg₁_harm
  have hsub_le : ∀ x ∈ closure U, (g₁ - g₂) x ≤ 0 :=
    hdiff₁.subharmonicOn.le_of_le_frontier hU hb (hg₁_cont.sub hg₂_cont) h0 continuousOn_const
      fun x hx ↦ by simp [hbdry hx]
  have hsup_le : ∀ x ∈ closure U, (g₂ - g₁) x ≤ 0 :=
    hdiff₂.subharmonicOn.le_of_le_frontier hU hb (hg₂_cont.sub hg₁_cont) h0 continuousOn_const
      fun x hx ↦ by simp [hbdry hx]
  intro x hx
  have h1 := hsub_le x hx
  have h2 := hsup_le x hx
  simp only [Pi.sub_apply] at h1 h2
  linarith

/-- Under the exterior sphere condition, `planarDirichletGreen U` vanishes on `frontier U`. -/
theorem planarDirichletGreen_eq_zero_of_mem_frontier {U : Set ℂ} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (h0 : (0 : ℂ) ∈ U) (hext : HasPlanarExteriorSphere U)
    {z : ℂ} (hz : z ∈ frontier U) : planarDirichletGreen U z = 0 := by
  rw [planarDirichletGreen_def, planarDirichletCorrector_eqOn_frontier hU hb h0 hext hz]
  ring

/-- The Dirichlet Green's function `planarDirichletGreen U` is harmonic on `U \ {0}`. -/
theorem planarDirichletGreen_harmonicOnNhd {U : Set ℂ} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (h0 : (0 : ℂ) ∈ U) :
    HarmonicOnNhd (planarDirichletGreen U) (U \ {0}) := by
  intro z hz
  have hPhi : HarmonicAt TauCeti.planarNewtonianKernel z :=
    TauCeti.harmonicAt_planarNewtonianKernel (Set.mem_compl_singleton_iff.mp hz.2)
  have hg : HarmonicAt (planarDirichletCorrector U) z :=
    planarDirichletCorrector_harmonicOnNhd hU hb h0 z hz.1
  change HarmonicAt (TauCeti.planarNewtonianKernel + planarDirichletCorrector U) z
  exact hPhi.add hg

/-- **Interior Lipschitz estimate for the harmonic corrector**: if `closedBall 0 (2 * r₀) ⊆ U`
(`0 < r₀`), there exists `C ≥ 0` such that
`|planarDirichletCorrector U x - planarDirichletCorrector U y| ≤ C * ‖x - y‖` for all
`x, y ∈ closedBall 0 r₀`. -/
theorem planarDirichletCorrector_lipschitzOn_closedBall {U : Set ℂ} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (h0 : (0 : ℂ) ∈ U) (hext : HasPlanarExteriorSphere U)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : closedBall (0 : ℂ) (2 * r₀) ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closedBall (0 : ℂ) r₀, ∀ y ∈ closedBall (0 : ℂ) r₀,
      |planarDirichletCorrector U x - planarDirichletCorrector U y| ≤ C * ‖x - y‖ := by
  let g := planarDirichletCorrector U
  have hcont : ContinuousOn g (closure U) :=
    planarDirichletCorrector_continuousOn hU hb h0 hext
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hcont
  have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0 (subset_closure h0))
  have hharm : HarmonicOnNhd g U := planarDirichletCorrector_harmonicOnNhd hU hb h0
  refine ⟨2 ^ Module.finrank ℝ ℂ * Module.finrank ℝ ℂ * M / r₀, by positivity, fun x hx y hy ↦ ?_⟩
  have hx_cb : closedBall x r₀ ⊆ U := by
    intro w hw
    apply hball
    rw [mem_closedBall, dist_zero_right] at hx ⊢
    rw [mem_closedBall, dist_eq_norm] at hw
    calc ‖w‖ = ‖(w - x) + x‖ := by ring_nf
      _ ≤ ‖w - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ r₀ + r₀ := add_le_add hw hx
      _ = 2 * r₀ := by ring
  have hy_cb : closedBall y r₀ ⊆ U := by
    intro w hw
    apply hball
    rw [mem_closedBall, dist_zero_right] at hy ⊢
    rw [mem_closedBall, dist_eq_norm] at hw
    calc ‖w‖ = ‖(w - y) + y‖ := by ring_nf
      _ ≤ ‖w - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ r₀ + r₀ := add_le_add hw hy
      _ = 2 * r₀ := by ring
  have hbound : ∀ w ∈ ball x r₀ ∪ ball y r₀, ‖g w‖ ≤ M := fun w hw ↦ by
    apply hM w
    refine subset_closure (hw.elim (fun h ↦ hx_cb (ball_subset_closedBall h))
      (fun h ↦ hy_cb (ball_subset_closedBall h)))
  have hlip := (hharm.mono hx_cb).norm_sub_le_of_norm_le (hharm.mono hy_cb) hbound hr₀
  rw [Real.norm_eq_abs, dist_eq_norm] at hlip
  refine hlip.trans_eq ?_
  ring

/-- **Positivity/nonnegativity of `planarDirichletGreen U` on `U \ {0}`**: since `G_U = 0` on
`frontier U` and `G_U(z) → +∞` as `z → 0`, the weak minimum principle yields `0 ≤ G_U(z)` on
`U \ {0}`. -/
theorem planarDirichletGreen_nonneg {U : Set ℂ} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (h0 : (0 : ℂ) ∈ U) (hext : HasPlanarExteriorSphere U) {z : ℂ} (hz : z ∈ U \ {0}) :
    0 ≤ planarDirichletGreen U z := by
  let G := planarDirichletGreen U
  have hg_cont : ContinuousOn (planarDirichletCorrector U) (closure U) :=
    planarDirichletCorrector_continuousOn hU hb h0 hext
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hg_cont
  have hz_ne : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz.2
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.mp hU 0 h0
  let M_g : ℝ := M + 1
  have hMg_pos : 0 < M_g := by
    have : 0 ≤ M := (norm_nonneg _).trans (hM 0 (subset_closure h0))
    linarith
  let r : ℝ := min (min (r₁ / 2) (‖z‖ / 2)) (Real.exp (-(2 * Real.pi * M_g)))
  have hr_pos : 0 < r := by
    apply lt_min
    · exact lt_min (half_pos hr₁) (half_pos hzn)
    · exact Real.exp_pos _
  have hball_U : closedBall (0 : ℂ) r ⊆ U := by
    intro w hw
    apply hr₁U
    rw [mem_ball_zero_iff]
    rw [mem_closedBall_zero_iff] at hw
    have hr_le : r ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hr_lt_z : r < ‖z‖ := by
    have hr_le : r ≤ ‖z‖ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hG_sphere : ∀ w ∈ sphere (0 : ℂ) r, 0 ≤ G w := fun w hw ↦ by
    have hwn : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
    have hlog : Real.log r ≤ -(2 * Real.pi * M_g) := by
      have : r ≤ Real.exp (-(2 * Real.pi * M_g)) := min_le_right _ _
      calc Real.log r ≤ Real.log (Real.exp (-(2 * Real.pi * M_g))) :=
            Real.log_le_log hr_pos this
        _ = -(2 * Real.pi * M_g) := Real.log_exp _
    have hPhi : M_g ≤ TauCeti.planarNewtonianKernel w := by
      rw [TauCeti.planarNewtonianKernel_def, hwn]
      have h2pi : 0 < 2 * Real.pi := by positivity
      calc M_g = -(2 * Real.pi)⁻¹ * (-(2 * Real.pi * M_g)) := by field_simp
        _ ≤ -(2 * Real.pi)⁻¹ * Real.log r :=
          mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (inv_nonneg.mpr h2pi.le))
    have hgw : -M_g ≤ planarDirichletCorrector U w := by
      have hwb := hM w (subset_closure (hball_U (sphere_subset_closedBall hw)))
      rw [Real.norm_eq_abs, abs_le] at hwb
      linarith
    have : G w = TauCeti.planarNewtonianKernel w + planarDirichletCorrector U w := rfl
    linarith
  let V : Set ℂ := U \ closedBall (0 : ℂ) r
  have hV_open : IsOpen V := hU.sdiff isClosed_closedBall
  have hV_bdd : Bornology.IsBounded V := hb.subset sdiff_subset
  have hclV_sub : closure V ⊆ closure U \ ball (0 : ℂ) r := by
    intro w hw
    refine ⟨closure_mono sdiff_subset hw, fun hwb ↦ ?_⟩
    have hdisj : Disjoint V (ball (0 : ℂ) r) :=
      Set.disjoint_left.mpr fun x hxV hxball ↦ hxV.2 (ball_subset_closedBall hxball)
    exact (hdisj.closure_left isOpen_ball).notMem_of_mem_right hwb hw
  have hG_contV : ContinuousOn G (closure V) := by
    refine ContinuousOn.add ?_ (hg_cont.mono (closure_mono sdiff_subset))
    refine continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun x ↦ ?_)
    have hne : (x : ℂ) ≠ 0 := by
      intro hx0
      have hx_not_ball := (hclV_sub x.property).2
      rw [hx0] at hx_not_ball
      exact hx_not_ball (mem_ball_self hr_pos)
    exact (TauCeti.contDiffAt_planarNewtonianKernel (n := 0) hne).continuousAt.comp
      continuous_subtypeVal.continuousAt
  have hG_harmV : HarmonicOnNhd G V :=
    (planarDirichletGreen_harmonicOnNhd hU hb h0).mono fun w hw ↦
      ⟨hw.1, fun hw0 ↦ hw.2 (mem_closedBall_zero_iff.mpr (by rw [hw0, norm_zero]; exact hr_pos.le))⟩
  have h0_harm : HarmonicOnNhd (fun _ : ℂ ↦ (0 : ℝ)) V := fun _ _ ↦ harmonicAt_const 0
  have hG_fr : ∀ w ∈ frontier V, (0 : ℝ) ≤ G w := fun w hw ↦ by
    have hw_cl : w ∈ closure V := hw.1
    have hw_not_int : w ∉ interior V := hw.2
    have hw_not_V : w ∉ V := hV_open.interior_eq.symm ▸ hw_not_int
    by_cases hwU : w ∈ U
    · have hw_cb : w ∈ closedBall (0 : ℂ) r := by
        by_contra hncb
        exact hw_not_V ⟨hwU, hncb⟩
      have hw_not_ball : w ∉ ball (0 : ℂ) r := (hclV_sub hw_cl).2
      have hw_sph : w ∈ sphere (0 : ℂ) r := by
        rw [mem_sphere_zero_iff_norm]
        rw [mem_closedBall_zero_iff] at hw_cb
        rw [mem_ball_zero_iff, not_lt] at hw_not_ball
        exact le_antisymm hw_cb hw_not_ball
      exact hG_sphere w hw_sph
    · have hw_frU : w ∈ frontier U :=
        ⟨(hclV_sub hw_cl).1, fun hwi ↦ hwU (hU.interior_eq ▸ hwi)⟩
      dsimp only [G]
      rw [planarDirichletGreen_eq_zero_of_mem_frontier hU hb h0 hext hw_frU]
  have hnegG : ∀ w ∈ closure V, (-G) w ≤ (0 : ℝ) :=
    hG_harmV.neg.subharmonicOn.le_of_le_frontier hV_open hV_bdd hG_contV.neg h0_harm
      continuousOn_const fun w hw ↦ by simpa using hG_fr w hw
  have hzV : z ∈ V := ⟨hz.1, fun hzc ↦ by rw [mem_closedBall_zero_iff] at hzc; linarith⟩
  have := hnegG z (subset_closure hzV)
  simp only [Pi.neg_apply] at this
  linarith

private lemma normalDerivFlux_one_planarNewtonianKernel_eq_im (γ : ℝ → ℂ) (t : ℝ) :
    PaperLib.Green.normalDerivFlux 1 TauCeti.planarNewtonianKernel γ t =
      -(2 * Real.pi)⁻¹ * ((γ t)⁻¹ * deriv γ t).im := by
  rw [PaperLib.Green.normalDerivFlux_eq_mul_fderiv, Pi.one_apply, one_mul,
    TauCeti.fderiv_planarNewtonianKernel_apply]
  have hinner : ⟪γ t, -Complex.I * deriv γ t⟫_ℝ =
      ((starRingEnd ℂ (γ t)) * deriv γ t).im := by
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
    ring
  have hinv : ((γ t)⁻¹ * deriv γ t).im =
      (‖γ t‖ ^ 2)⁻¹ * ((starRingEnd ℂ (γ t)) * deriv γ t).im := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq]
    have hmul : ((starRingEnd ℂ (γ t)) * (‖γ t‖ ^ 2 : ℝ)⁻¹ * deriv γ t).im =
        (‖γ t‖ ^ 2)⁻¹ * ((starRingEnd ℂ (γ t)) * deriv γ t).im := by
      have hcomm : (starRingEnd ℂ (γ t)) * (‖γ t‖ ^ 2 : ℝ)⁻¹ * deriv γ t =
          ((‖γ t‖ ^ 2)⁻¹ : ℝ) • ((starRingEnd ℂ (γ t)) * deriv γ t) := by
        rw [Complex.real_smul]
        ring
      rw [hcomm, Complex.smul_im, smul_eq_mul]
    simpa [mul_assoc] using hmul
  rw [hinner, hinv]
  ring

/-- **General closed-contour flux identity for `planarDirichletGreen U`**: for any closed
absolutely continuous contour `γ : ℝ → ℂ` on `[a, b]` avoiding `0` in `U`, with winding number
`0` outside `U`, the outward normal flux of `planarDirichletGreen U` equals
`-(Re (windingNumber γ a b 0))`. In particular, for a positively oriented contour enclosing `0`
(`Re (windingNumber γ a b 0) = 1`), the inward normal flux equals `1`. -/
theorem integral_normalDerivFlux_planarDirichletGreen_cycle {U : Set ℂ} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (h0 : (0 : ℂ) ∈ U) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (htrace : γ '' uIcc a b ⊆ U) (havoid : (0 : ℂ) ∉ γ '' uIcc a b)
    (hindex : ∀ z ∉ U, TauCeti.Contour.windingNumber γ a b z = 0) :
    (∫ t in a..b, PaperLib.Green.normalDerivFlux 1 (planarDirichletGreen U) γ t) =
      -(TauCeti.Contour.windingNumber γ a b 0).re := by
  have hg_harm : HarmonicOnNhd (planarDirichletCorrector U) U :=
    planarDirichletCorrector_harmonicOnNhd hU hb h0
  have hg_flux := PaperLib.Green.integral_normalDerivFlux_eq_zero_of_harmonicOn
    hγ hclosed hU htrace hg_harm hindex
  have hoff : ∀ t ∈ uIcc a b, γ t ≠ 0 := fun t ht heq ↦ havoid ⟨t, ht, heq⟩
  have hderiv_int : IntervalIntegrable (fun t ↦ deriv γ t) volume a b :=
    hγ.intervalIntegrable_deriv_of_finiteDimensional
  have hf_int : IntervalIntegrable (fun t ↦ (γ t)⁻¹ * deriv γ t) volume a b := by
    simpa only [sub_zero] using
      TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hγ.continuousOn hoff hderiv_int
  have hPhi_int : IntervalIntegrable
      (PaperLib.Green.normalDerivFlux 1 TauCeti.planarNewtonianKernel γ) volume a b := by
    have him_int : IntervalIntegrable (fun t ↦ -(2 * Real.pi)⁻¹ * ((γ t)⁻¹ * deriv γ t).im)
        volume a b :=
      ⟨(Complex.imCLM.integrable_comp hf_int.1).const_mul _,
       (Complex.imCLM.integrable_comp hf_int.2).const_mul _⟩
    refine him_int.congr_ae ?_
    filter_upwards with t
    exact (normalDerivFlux_one_planarNewtonianKernel_eq_im γ t).symm
  have hPhi_val : (∫ t in a..b,
      PaperLib.Green.normalDerivFlux 1 TauCeti.planarNewtonianKernel γ t) =
      -(TauCeti.Contour.windingNumber γ a b 0).re := by
    have hcongr : EqOn (PaperLib.Green.normalDerivFlux 1 TauCeti.planarNewtonianKernel γ)
        (fun t ↦ -(2 * Real.pi)⁻¹ * ((γ t)⁻¹ * deriv γ t).im) (uIcc a b) := fun t _ ↦
      normalDerivFlux_one_planarNewtonianKernel_eq_im γ t
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    have him_comm : (∫ t in a..b, ((γ t)⁻¹ * deriv γ t).im) =
        (∫ t in a..b, (γ t)⁻¹ * deriv γ t).im := by
      simpa using Complex.imCLM.intervalIntegral_comp_comm hf_int
    rw [him_comm]
    have hwind := TauCeti.Contour.windingNumber_eq_integral_of_avoidance
      (z₀ := 0) hγ.continuousOn hoff (by simpa only [sub_zero] using hf_int)
    simp only [sub_zero] at hwind
    rw [hwind]
    set I0 := ∫ t in a..b, (γ t)⁻¹ * deriv γ t
    have hinv_c : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ =
        (-(2 * Real.pi)⁻¹ : ℝ) * Complex.I := by
      symm
      apply eq_inv_of_mul_eq_one_left
      calc ((-(2 * Real.pi)⁻¹ : ℝ) * Complex.I) * (2 * (Real.pi : ℂ) * Complex.I)
          = -(((Real.pi : ℂ) * (Real.pi : ℂ)⁻¹) * (Complex.I * Complex.I)) := by
            push_cast
            ring
        _ = -(1 * (-1)) := by
            rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.I_mul_I]
        _ = 1 := by ring
    rw [hinv_c]
    have hre : (((-(2 * Real.pi)⁻¹ : ℝ) * Complex.I) * I0).re = (2 * Real.pi)⁻¹ * I0.im := by
      rw [Complex.mul_re, Complex.mul_im, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre]
    ring
  have hG_congr : EqOn
      (PaperLib.Green.normalDerivFlux 1 (planarDirichletGreen U) γ)
      (fun t ↦ PaperLib.Green.normalDerivFlux 1 TauCeti.planarNewtonianKernel γ t +
        PaperLib.Green.normalDerivFlux 1 (planarDirichletCorrector U) γ t)
      (uIcc a b) := fun t ht ↦ by
    have hz : γ t ∈ U := htrace (mem_image_of_mem _ ht)
    have hne : γ t ≠ 0 := hoff t ht
    have hdPhi : DifferentiableAt ℝ TauCeti.planarNewtonianKernel (γ t) :=
      ((TauCeti.contDiffAt_planarNewtonianKernel (n := 1) hne).differentiableAt (by simp))
    have hdg : DifferentiableAt ℝ (planarDirichletCorrector U) (γ t) :=
      ((hg_harm (γ t) hz).1.differentiableAt (by norm_num))
    simp only [PaperLib.Green.normalDerivFlux_eq_mul_fderiv, Pi.one_apply, one_mul]
    have hG_eq : planarDirichletGreen U =
        TauCeti.planarNewtonianKernel + planarDirichletCorrector U := rfl
    rw [hG_eq, fderiv_add hdPhi hdg]
    rfl
  have hadd := intervalIntegral.integral_add hPhi_int hg_flux.1
  rw [intervalIntegral.integral_congr hG_congr]
  exact hadd.trans (by rw [hPhi_val, hg_flux.2, add_zero])

/-- **Contour flux identity for `planarDirichletGreen U` on circles** inside `U`
(`closedBall 0 r ⊆ U`, `0 < r`): the outward normal flux equals `-1`. -/
theorem integral_normalDerivFlux_planarDirichletGreen_circleMap {U : Set ℂ} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (h0 : (0 : ℂ) ∈ U) {r : ℝ} (hr : 0 < r)
    (hball : closedBall (0 : ℂ) r ⊆ U) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      PaperLib.Green.normalDerivFlux 1 (planarDirichletGreen U) (circleMap 0 r) t) = -1 := by
  have hγ_ac : AbsolutelyContinuousOnInterval (circleMap 0 r) 0 (2 * Real.pi) :=
    (contDiff_circleMap 0 r).contDiffOn.absolutelyContinuousOnInterval
  have hclosed : circleMap 0 r 0 = circleMap 0 r (2 * Real.pi) := by simp [circleMap]
  have htrace : (circleMap 0 r) '' uIcc 0 (2 * Real.pi) ⊆ U := by
    rw [Complex.image_circleMap_uIcc, abs_of_pos hr]
    exact sphere_subset_closedBall.trans hball
  have havoid : (0 : ℂ) ∉ (circleMap 0 r) '' uIcc 0 (2 * Real.pi) := by
    rw [Complex.image_circleMap_uIcc, abs_of_pos hr, mem_sphere_zero_iff_norm, norm_zero]
    exact hr.ne
  have hindex : ∀ z ∉ U, TauCeti.Contour.windingNumber (circleMap 0 r) 0 (2 * Real.pi) z = 0 :=
    fun z hz ↦ TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist hr.le <| by
      by_contra hle
      push Not at hle
      exact hz (hball (mem_closedBall.mpr hle))
  rw [integral_normalDerivFlux_planarDirichletGreen_cycle hU hb h0 hγ_ac hclosed htrace
    havoid hindex, TauCeti.Contour.windingNumber_circleMap_center_eq_one hr.ne', Complex.one_re]

/-! ### 2. Five-Point Discrete Dirichlet Green's Function on `ℤ × ℤ` -/

/-- Complex lattice point `((p.1 : ℝ) * h, (p.2 : ℝ) * h)` associated with `p : ℤ × ℤ` and
grid spacing `h : ℝ`. -/
@[expose] def gridPoint2D (h : ℝ) (p : ℤ × ℤ) : ℂ :=
  ⟨(p.1 : ℝ) * h, (p.2 : ℝ) * h⟩

/-- Defining formula for `NumericalAnalysis.gridPoint2D`. -/
theorem gridPoint2D_def (h : ℝ) (p : ℤ × ℤ) :
    gridPoint2D h p = ⟨(p.1 : ℝ) * h, (p.2 : ℝ) * h⟩ := rfl

@[simp, grind =]
theorem gridPoint2D_zero (h : ℝ) : gridPoint2D h (0, 0) = 0 := by
  apply Complex.ext <;> simp [gridPoint2D_def]

@[simp, grind =]
theorem gridPoint2D_re (h : ℝ) (p : ℤ × ℤ) : (gridPoint2D h p).re = (p.1 : ℝ) * h := rfl

@[simp, grind =]
theorem gridPoint2D_im (h : ℝ) (p : ℤ × ℤ) : (gridPoint2D h p).im = (p.2 : ℝ) * h := rfl

/-- Snap `z : ℂ` to the lattice index `(⌊z.re / h⌋, ⌊z.im / h⌋)` at step size `h`. -/
@[expose] def gridSnap2D (h : ℝ) (z : ℂ) : ℤ × ℤ :=
  (⌊z.re / h⌋, ⌊z.im / h⌋)

/-- Defining formula for `NumericalAnalysis.gridSnap2D`. -/
theorem gridSnap2D_def (h : ℝ) (z : ℂ) :
    gridSnap2D h z = (⌊z.re / h⌋, ⌊z.im / h⌋) := rfl

/-- Lattice snapping error bound: for `0 < h`, `‖gridPoint2D h (gridSnap2D h z) - z‖ ≤ √2 * h`. -/
theorem norm_gridPoint2D_gridSnap2D_sub_le {h : ℝ} (hh : 0 < h) (z : ℂ) :
    ‖gridPoint2D h (gridSnap2D h z) - z‖ ≤ Real.sqrt 2 * h := by
  have h1 : |(⌊z.re / h⌋ : ℝ) * h - z.re| ≤ h := by
    have hf := Int.floor_le (z.re / h)
    have hlt := Int.lt_floor_add_one (z.re / h)
    have hle1 : (⌊z.re / h⌋ : ℝ) * h ≤ z.re := (le_div_iff₀ hh).mp hf
    have hle2 : z.re - h ≤ (⌊z.re / h⌋ : ℝ) * h := by
      have hdiv : (z.re - h) / h ≤ (⌊z.re / h⌋ : ℝ) := by
        rw [sub_div, div_self hh.ne']
        linarith
      exact (div_le_iff₀ hh).mp hdiv
    rw [abs_le]
    constructor <;> linarith
  have h2 : |(⌊z.im / h⌋ : ℝ) * h - z.im| ≤ h := by
    have hf := Int.floor_le (z.im / h)
    have hlt := Int.lt_floor_add_one (z.im / h)
    have hle1 : (⌊z.im / h⌋ : ℝ) * h ≤ z.im := (le_div_iff₀ hh).mp hf
    have hle2 : z.im - h ≤ (⌊z.im / h⌋ : ℝ) * h := by
      have hdiv : (z.im - h) / h ≤ (⌊z.im / h⌋ : ℝ) := by
        rw [sub_div, div_self hh.ne']
        linarith
      exact (div_le_iff₀ hh).mp hdiv
    rw [abs_le]
    constructor <;> linarith
  have hsq : ‖gridPoint2D h (gridSnap2D h z) - z‖ ^ 2 ≤ (Real.sqrt 2 * h) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [Complex.sub_re, Complex.sub_im, gridPoint2D_re, gridPoint2D_im, gridSnap2D_def]
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    have hs1 : ((⌊z.re / h⌋ : ℝ) * h - z.re) ^ 2 ≤ h ^ 2 := by nlinarith [h1'.1, h1'.2]
    have hs2 : ((⌊z.im / h⌋ : ℝ) * h - z.im) ^ 2 ≤ h ^ 2 := by nlinarith [h2'.1, h2'.2]
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq

/-- Set of integer lattice points whose scaled position `gridPoint2D h p` lies in `U`. -/
@[expose] def discreteGridSupport (U : Set ℂ) (h : ℝ) : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | gridPoint2D h p ∈ U}

/-- Defining formula for `NumericalAnalysis.discreteGridSupport`. -/
theorem discreteGridSupport_def (U : Set ℂ) (h : ℝ) :
    discreteGridSupport U h = {p : ℤ × ℤ | gridPoint2D h p ∈ U} := rfl

@[simp, grind =]
theorem mem_discreteGridSupport {U : Set ℂ} {h : ℝ} {p : ℤ × ℤ} :
    p ∈ discreteGridSupport U h ↔ gridPoint2D h p ∈ U := Iff.rfl

/-- For any bounded `U ⊆ ℂ` and `h ≠ 0`, `discreteGridSupport U h` is finite. -/
theorem finite_discreteGridSupport {U : Set ℂ} (hb : Bornology.IsBounded U) {h : ℝ} (hh : h ≠ 0) :
    (discreteGridSupport U h).Finite := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
  let N : ℤ := ⌈R / |h|⌉
  have hsub : discreteGridSupport U h ⊆ (Set.Icc (-N) N) ×ˢ (Set.Icc (-N) N) := by
    intro p hp
    have hmem : gridPoint2D h p ∈ closedBall (0 : ℂ) R := hR hp
    rw [mem_closedBall_zero_iff] at hmem
    have hre : |(p.1 : ℝ) * h| ≤ R := (Complex.abs_re_le_norm _).trans hmem
    have him : |(p.2 : ℝ) * h| ≤ R := (Complex.abs_im_le_norm _).trans hmem
    have hha : 0 < |h| := abs_pos.mpr hh
    rw [abs_mul] at hre him
    have hp1 : |(p.1 : ℝ)| ≤ R / |h| := (le_div_iff₀ hha).mpr hre
    have hp2 : |(p.2 : ℝ)| ≤ R / |h| := (le_div_iff₀ hha).mpr him
    have hceil : R / |h| ≤ (N : ℝ) := Int.le_ceil _
    have hp1_le : -N ≤ p.1 ∧ p.1 ≤ N := by
      have hab : |(p.1 : ℝ)| ≤ (N : ℝ) := hp1.trans hceil
      rw [abs_le] at hab
      exact ⟨by exact_mod_cast hab.1, by exact_mod_cast hab.2⟩
    have hp2_le : -N ≤ p.2 ∧ p.2 ≤ N := by
      have hab : |(p.2 : ℝ)| ≤ (N : ℝ) := hp2.trans hceil
      rw [abs_le] at hab
      exact ⟨by exact_mod_cast hab.1, by exact_mod_cast hab.2⟩
    exact ⟨hp1_le, hp2_le⟩
  exact ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset hsub

/-- Five-point discrete negative Laplacian operator on `ℤ × ℤ`:
`discreteLaplacian5 u (i, j) = 4 u(i, j) - (u(i+1, j) + u(i-1, j) + u(i, j+1) + u(i, j-1))`. -/
@[expose] def discreteLaplacian5 (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  4 * u p - (u (p.1 + 1, p.2) + u (p.1 - 1, p.2) + u (p.1, p.2 + 1) + u (p.1, p.2 - 1))

/-- Defining formula for `NumericalAnalysis.discreteLaplacian5`. -/
theorem discreteLaplacian5_def (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    discreteLaplacian5 u p =
      4 * u p - (u (p.1 + 1, p.2) + u (p.1 - 1, p.2) + u (p.1, p.2 + 1) + u (p.1, p.2 - 1)) :=
  rfl

private def discreteExt (S : Finset (ℤ × ℤ)) (u : S → ℝ) (q : ℤ × ℤ) : ℝ :=
  if hq : q ∈ S then u ⟨q, hq⟩ else 0

private def discreteLaplacian5Op (S : Finset (ℤ × ℤ)) : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun u p := discreteLaplacian5 (discreteExt S u) p.val
  map_add' u v := by
    ext p
    have hext : discreteExt S (u + v) = discreteExt S u + discreteExt S v := by
      ext q
      by_cases hq : q ∈ S <;> simp [discreteExt, hq]
    simp only [hext, discreteLaplacian5_def, Pi.add_apply]
    ring
  map_smul' c u := by
    ext p
    have hext : discreteExt S (c • u) = c • discreteExt S u := by
      ext q
      by_cases hq : q ∈ S <;> simp [discreteExt, hq]
    simp only [hext, discreteLaplacian5_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma discrete_min_principle (S : Finset (ℤ × ℤ)) {u : S → ℝ}
    (hL : ∀ p : S, 0 ≤ discreteLaplacian5Op S u p) : ∀ p : S, 0 ≤ u p := by
  by_contra hneg
  push Not at hneg
  obtain ⟨p₀, hp₀⟩ := hneg
  have hS_ne : (Finset.univ : Finset S).Nonempty := ⟨p₀, Finset.mem_univ p₀⟩
  obtain ⟨m_pt, -, hm_min⟩ := Finset.exists_min_image (Finset.univ : Finset S) u hS_ne
  set m : ℝ := u m_pt
  have hm_neg : m < 0 := (hm_min p₀ (Finset.mem_univ p₀)).trans_lt hp₀
  let T : Finset S := Finset.univ.filter fun p : S ↦ u p = m
  have hT_ne : T.Nonempty := ⟨m_pt, Finset.mem_filter.mpr ⟨Finset.mem_univ m_pt, rfl⟩⟩
  obtain ⟨p, hpT, hp_max⟩ := Finset.exists_max_image T (fun q : S ↦ q.val.1) hT_ne
  have hup : u p = m := (Finset.mem_filter.mp hpT).2
  have hright_gt : m < discreteExt S u (p.val.1 + 1, p.val.2) := by
    by_cases hr : (p.val.1 + 1, p.val.2) ∈ S
    · have hnotT : (⟨(p.val.1 + 1, p.val.2), hr⟩ : S) ∉ T := by
        intro hmem
        have := hp_max ⟨(p.val.1 + 1, p.val.2), hr⟩ hmem
        dsimp only at this
        omega
      have hne : u ⟨(p.val.1 + 1, p.val.2), hr⟩ ≠ m := fun heq ↦
        hnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
      have hge : m ≤ u ⟨(p.val.1 + 1, p.val.2), hr⟩ := hm_min _ (Finset.mem_univ _)
      simpa [discreteExt, hr] using lt_of_le_of_ne hge (Ne.symm hne)
    · simpa [discreteExt, hr] using hm_neg
  have hge_ext : ∀ q : ℤ × ℤ, m ≤ discreteExt S u q := fun q ↦ by
    by_cases hq : q ∈ S
    · simpa [discreteExt, hq] using hm_min ⟨q, hq⟩ (Finset.mem_univ _)
    · simpa [discreteExt, hq] using hm_neg.le
  have hLp : 0 ≤ discreteLaplacian5 (discreteExt S u) p.val := hL p
  have hp_ext : discreteExt S u p.val = u p := by simp [discreteExt, p.property]
  rw [discreteLaplacian5_def, hp_ext] at hLp
  linarith [hge_ext (p.val.1 - 1, p.val.2), hge_ext (p.val.1, p.val.2 + 1),
    hge_ext (p.val.1, p.val.2 - 1)]

private lemma discreteLaplacian5Op_injective (S : Finset (ℤ × ℤ)) :
    Function.Injective (discreteLaplacian5Op S) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hge : ∀ p : S, 0 ≤ u p := discrete_min_principle S fun p ↦ by rw [hu]; rfl
  have hle : ∀ p : S, 0 ≤ (-u) p := discrete_min_principle S fun p ↦ by
    rw [map_neg, hu]; simp
  ext p
  exact le_antisymm (by simpa using hle p) (hge p)

private def discreteLaplacian5Equiv (S : Finset (ℤ × ℤ)) : (S → ℝ) ≃ₗ[ℝ] (S → ℝ) :=
  LinearEquiv.ofBijective (discreteLaplacian5Op S)
    ⟨discreteLaplacian5Op_injective S,
      LinearMap.injective_iff_surjective.mp (discreteLaplacian5Op_injective S)⟩

private noncomputable def gridFinset (U : Set ℂ) (h : ℝ) (hb : Bornology.IsBounded U)
    (hh : 0 < h) : Finset (ℤ × ℤ) := by
  classical
  exact (finite_discreteGridSupport hb hh.ne').toFinset

private lemma mem_gridFinset {U : Set ℂ} {h : ℝ} {hb : Bornology.IsBounded U} {hh : 0 < h}
    {p : ℤ × ℤ} : p ∈ gridFinset U h hb hh ↔ p ∈ discreteGridSupport U h := by
  classical
  simp [gridFinset]

/-- Five-point discrete Dirichlet Green's function `G_{U,h} : ℤ × ℤ → ℝ` on `U` with step size
`h`: supported on `discreteGridSupport U h`, solving `discreteLaplacian5 G_{U,h} p = δ_{p,(0,0)}`
inside `discreteGridSupport U h` and vanishing outside (`0` identically if `U` is unbounded or
`h ≤ 0`). -/
def discretePlanarGreen (U : Set ℂ) (h : ℝ) : ℤ × ℤ → ℝ := by
  classical
  exact if hb : Bornology.IsBounded U ∧ 0 < h then
    let S := gridFinset U h hb.1 hb.2
    discreteExt S ((discreteLaplacian5Equiv S).symm fun p ↦ if p.val = (0, 0) then 1 else 0)
  else 0

private theorem discretePlanarGreen_eq_dite (U : Set ℂ) (h : ℝ) :
    discretePlanarGreen U h = by
      classical
      exact if hb : Bornology.IsBounded U ∧ 0 < h then
        let S := gridFinset U h hb.1 hb.2
        discreteExt S ((discreteLaplacian5Equiv S).symm fun p ↦ if p.val = (0, 0) then 1 else 0)
      else 0 := rfl

/-- Off `discreteGridSupport U h`, `discretePlanarGreen U h` vanishes. -/
theorem discretePlanarGreen_eq_zero_of_notMem {U : Set ℂ} {h : ℝ} {p : ℤ × ℤ}
    (hp : p ∉ discreteGridSupport U h) : discretePlanarGreen U h p = 0 := by
  classical
  rw [discretePlanarGreen_eq_dite]
  split_ifs with hb
  · set S := gridFinset U h hb.1 hb.2
    have hpS : p ∉ S := by simpa [S, mem_gridFinset] using hp
    simp [discreteExt, hpS]
  · rfl

/-- Inside `discreteGridSupport U h` (for bounded `U` and `0 < h`), `discretePlanarGreen U h`
solves the five-point Kronecker-delta equation `discreteLaplacian5 u p = δ_{p,(0,0)}`. -/
theorem discretePlanarGreen_eq {U : Set ℂ} (hb : Bornology.IsBounded U) {h : ℝ} (hh : 0 < h)
    {p : ℤ × ℤ} (hp : p ∈ discreteGridSupport U h) :
    discreteLaplacian5 (discretePlanarGreen U h) p = if p = (0, 0) then 1 else 0 := by
  classical
  set S := gridFinset U h hb hh
  have hpS : p ∈ S := mem_gridFinset.mpr hp
  have hG : discretePlanarGreen U h =
      discreteExt S
        ((discreteLaplacian5Equiv S).symm fun q ↦ if q.val = (0, 0) then 1 else 0) := by
    rw [discretePlanarGreen_eq_dite]
    simp only [hb, hh, and_self, ↓reduceDIte]
    rfl
  rw [hG]
  have hev := congrFun ((discreteLaplacian5Equiv S).apply_symm_apply
    fun q : S ↦ if q.val = (0, 0) then (1 : ℝ) else 0) ⟨p, hpS⟩
  exact hev

/-- Uniqueness of the five-point discrete Dirichlet Green's function on
`discreteGridSupport U h`. -/
theorem discretePlanarGreen_unique {U : Set ℂ} (hb : Bornology.IsBounded U) {h : ℝ} (hh : 0 < h)
    {u : ℤ × ℤ → ℝ}
    (hsupp : ∀ p ∉ discreteGridSupport U h, u p = 0)
    (hpde : ∀ p ∈ discreteGridSupport U h,
      discreteLaplacian5 u p = if p = (0, 0) then 1 else 0) :
    u = discretePlanarGreen U h := by
  classical
  set S := gridFinset U h hb hh
  let uS : S → ℝ := fun p ↦ u p.val
  have hu_ext : discreteExt S uS = u := by
    ext q
    by_cases hq : q ∈ S
    · simp [discreteExt, hq, uS]
    · have hqn : q ∉ discreteGridSupport U h := by simpa [S, mem_gridFinset] using hq
      simp [discreteExt, hq, hsupp q hqn]
  have hop : discreteLaplacian5Equiv S uS = fun p : S ↦ if p.val = (0, 0) then 1 else 0 := by
    ext p
    have hpU : p.val ∈ discreteGridSupport U h := mem_gridFinset.mp p.property
    change discreteLaplacian5 (discreteExt S uS) p.val = _
    rw [hu_ext]
    exact hpde p.val hpU
  have huS_eq :
      uS = (discreteLaplacian5Equiv S).symm fun p : S ↦ if p.val = (0, 0) then 1 else 0 :=
    (discreteLaplacian5Equiv S).eq_symm_apply.mpr hop
  have hG : discretePlanarGreen U h =
      discreteExt S
        ((discreteLaplacian5Equiv S).symm fun q ↦ if q.val = (0, 0) then 1 else 0) := by
    rw [discretePlanarGreen_eq_dite]
    simp only [hb, hh, and_self, ↓reduceDIte]
    rfl
  rw [← hu_ext, huS_eq, hG]

/-- Nonnegativity of `discretePlanarGreen U h` everywhere on `ℤ × ℤ`. -/
theorem discretePlanarGreen_nonneg (U : Set ℂ) (h : ℝ) (p : ℤ × ℤ) :
    0 ≤ discretePlanarGreen U h p := by
  classical
  rw [discretePlanarGreen_eq_dite]
  split_ifs with hb
  · set S := gridFinset U h hb.1 hb.2
    by_cases hpS : p ∈ S
    · set u := (discreteLaplacian5Equiv S).symm fun q : S ↦ if q.val = (0, 0) then (1 : ℝ) else 0
      have hL : ∀ q : S, 0 ≤ discreteLaplacian5Op S u q := fun q ↦ by
        have hev := congrFun ((discreteLaplacian5Equiv S).apply_symm_apply
          fun r : S ↦ if r.val = (0, 0) then (1 : ℝ) else 0) q
        have hq_eq : discreteLaplacian5Op S u q = if q.val = (0, 0) then 1 else 0 := hev
        rw [hq_eq]
        split_ifs <;> norm_num
      simpa [discreteExt, hpS] using discrete_min_principle S hL ⟨p, hpS⟩
    · simp [discreteExt, hpS]
  · exact le_rfl

/-- Strict positivity of `discretePlanarGreen U h (0, 0)` whenever `(0 : ℂ) ∈ U`, `U` is bounded,
and `0 < h`. -/
theorem discretePlanarGreen_zero_pos {U : Set ℂ} (hb : Bornology.IsBounded U) (h0 : (0 : ℂ) ∈ U)
    {h : ℝ} (hh : 0 < h) : 0 < discretePlanarGreen U h (0, 0) := by
  have hmem : (0, 0) ∈ discreteGridSupport U h := by
    simpa [mem_discreteGridSupport] using h0
  have heq := discretePlanarGreen_eq hb hh hmem
  rw [discreteLaplacian5_def] at heq
  norm_num at heq
  have hnn1 := discretePlanarGreen_nonneg U h (1, 0)
  have hnn2 := discretePlanarGreen_nonneg U h (-1, 0)
  have hnn3 := discretePlanarGreen_nonneg U h (0, 1)
  have hnn4 := discretePlanarGreen_nonneg U h (0, -1)
  linarith

/-! ### 3. Unconditional Base-Case and Sharpness Witnesses (under standard Lean axioms) -/

/-- **Continuous base-case witness**: on the disk `ball 0 R` (`0 < R`), the canonical harmonic
corrector is the constant `(2π)⁻¹ log R` on `closedBall 0 R`, and `planarDirichletGreen` is
`(2π)⁻¹ log (R / ‖z‖)`. -/
theorem planarDirichletCorrector_ball {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) R) :
    planarDirichletCorrector (ball 0 R) z = (2 * Real.pi)⁻¹ * Real.log R := by
  have hext := hasPlanarExteriorSphere_ball (0 : ℂ) hR
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have h1 := planarDirichletCorrector_harmonicOnNhd isOpen_ball isBounded_ball h0
  have h2 := planarDirichletCorrector_continuousOn isOpen_ball isBounded_ball h0 hext
  have hbdry := planarDirichletCorrector_eqOn_frontier isOpen_ball isBounded_ball h0 hext
  have hconst_harm : HarmonicOnNhd (fun _ : ℂ ↦ (2 * Real.pi)⁻¹ * Real.log R) (ball 0 R) :=
    fun _ _ ↦ harmonicAt_const _
  have hfr_eq : EqOn (planarDirichletCorrector (ball 0 R))
      (fun _ : ℂ ↦ (2 * Real.pi)⁻¹ * Real.log R) (frontier (ball 0 R)) := by
    intro ξ hξ
    rw [hbdry hξ]
    dsimp only
    rw [TauCeti.planarNewtonianKernel_def]
    have hsph : ξ ∈ sphere (0 : ℂ) R := by simpa [frontier_ball (0 : ℂ) hR.ne'] using hξ
    rw [mem_sphere_zero_iff_norm.mp hsph]
    ring
  have huniq := planarDirichletCorrector_unique isOpen_ball isBounded_ball h1 h2 hconst_harm
    continuousOn_const hfr_eq
  exact huniq (by simpa [closure_ball (0 : ℂ) hR.ne'] using hz)

/-- **Closed-form disk Green's function**: on `ball 0 R \ {0}`, `planarDirichletGreen (ball 0 R) z`
equals `(2π)⁻¹ log (R / ‖z‖)`. -/
theorem planarDirichletGreen_ball {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R)
    (hz0 : z ≠ 0) :
    planarDirichletGreen (ball 0 R) z = (2 * Real.pi)⁻¹ * Real.log (R / ‖z‖) := by
  rw [planarDirichletGreen_def, planarDirichletCorrector_ball hR hz,
    TauCeti.planarNewtonianKernel_def, Real.log_div hR.ne' (norm_ne_zero_iff.mpr hz0)]
  ring

/-- **Discrete base-case witness on `[-1, 1]²`**: on `U = {z | |z.re| < 2 ∧ |z.im| < 2}` at
`h = 1`, `discretePlanarGreen U 1` has exact values `3 / 8` at `(0, 0)`, `1 / 8` at axial
neighbors `(±1, 0), (0, ±1)`, and `1 / 16` at diagonal corners `(±1, ±1)` (exhibiting axial vs
diagonal non-equality `1 / 8 ≠ 1 / 16`). -/
theorem discretePlanarGreen_unitSquareTwo :
    let U : Set ℂ := {z : ℂ | |z.re| < 2 ∧ |z.im| < 2}
    discretePlanarGreen U 1 (0, 0) = 3 / 8 ∧
      discretePlanarGreen U 1 (1, 0) = 1 / 8 ∧
      discretePlanarGreen U 1 (1, 1) = 1 / 16 ∧
      discretePlanarGreen U 1 (1, 0) ≠ discretePlanarGreen U 1 (1, 1) := by
  intro U
  have hU_bdd : Bornology.IsBounded U := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨4, fun z hz ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 ≤ 4 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre := abs_lt.mp hz.1
      have him := abs_lt.mp hz.2
      have h1 : z.re ^ 2 ≤ 4 := by nlinarith [hre.1, hre.2]
      have h2 : z.im ^ 2 ≤ 4 := by nlinarith [him.1, him.2]
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hsq
  let w : ℤ × ℤ → ℝ := fun p ↦
    if |p.1| ≤ 1 ∧ |p.2| ≤ 1 then
      if p = (0, 0) then 3 / 8
      else if p.1 = 0 ∨ p.2 = 0 then 1 / 8
      else 1 / 16
    else 0
  have hsupp : ∀ p ∉ discreteGridSupport U 1, w p = 0 := fun p hp ↦ by
    have hnot : ¬ (|p.1| ≤ 1 ∧ |p.2| ≤ 1) := by
      intro ⟨h1, h2⟩
      apply hp
      rw [mem_discreteGridSupport]
      have h1' := abs_le.mp h1
      have h2' := abs_le.mp h2
      refine ⟨?_, ?_⟩
      · simp only [gridPoint2D_re, mul_one]
        rw [abs_lt]
        exact ⟨by exact_mod_cast (by omega : -2 < p.1), by exact_mod_cast (by omega : p.1 < 2)⟩
      · simp only [gridPoint2D_im, mul_one]
        rw [abs_lt]
        exact ⟨by exact_mod_cast (by omega : -2 < p.2), by exact_mod_cast (by omega : p.2 < 2)⟩
    simp [w, hnot]
  have hpde : ∀ p ∈ discreteGridSupport U 1,
      discreteLaplacian5 w p = if p = (0, 0) then 1 else 0 := by
    intro ⟨i, j⟩ hij
    rw [mem_discreteGridSupport] at hij
    have hi_bounds : -1 ≤ i ∧ i ≤ 1 := by
      have hre : |(i : ℝ)| < 2 := by simpa [gridPoint2D_re] using hij.1
      have : -2 < (i : ℝ) ∧ (i : ℝ) < 2 := abs_lt.mp hre
      have : -2 < i ∧ i < 2 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      omega
    have hj_bounds : -1 ≤ j ∧ j ≤ 1 := by
      have him : |(j : ℝ)| < 2 := by simpa [gridPoint2D_im] using hij.2
      have : -2 < (j : ℝ) ∧ (j : ℝ) < 2 := abs_lt.mp him
      have : -2 < j ∧ j < 2 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      omega
    have hi_cases : i = -1 ∨ i = 0 ∨ i = 1 := by omega
    have hj_cases : j = -1 ∨ j = 0 ∨ j = 1 := by omega
    rcases hi_cases with rfl | rfl | rfl <;> rcases hj_cases with rfl | rfl | rfl <;>
      simp [discreteLaplacian5_def, w] <;> norm_num
  have heq : w = discretePlanarGreen U 1 :=
    discretePlanarGreen_unique hU_bdd one_pos hsupp hpde
  have hw00 : w (0, 0) = 3 / 8 := by norm_num [w]
  have hw10 : w (1, 0) = 1 / 8 := by norm_num [w]
  have hw11 : w (1, 1) = 1 / 16 := by norm_num [w]
  rw [← heq, hw00, hw10, hw11]
  refine ⟨rfl, rfl, rfl, by norm_num⟩

/-- **Hypothesis-sharpness witness (`h = 0`)**: at zero grid spacing `h = 0`,
`discreteGridSupport (ball 0 1) 0` equals `Set.univ` and is infinite. -/
theorem not_finite_discreteGridSupport_zero :
    ¬ (discreteGridSupport (ball (0 : ℂ) 1) 0).Finite := by
  have huniv : discreteGridSupport (ball (0 : ℂ) 1) 0 = Set.univ := by
    ext p
    simp [mem_discreteGridSupport, gridPoint2D_def]
    norm_num [Complex.norm_def]
  rw [huniv]
  exact Set.infinite_univ

/-- **Hypothesis-sharpness witness (`0 ∉ U`)**: if `0 ∉ U`, then `discretePlanarGreen U h` vanishes
identically for all `h > 0` (the source `(0, 0)` lies outside the domain). -/
theorem discretePlanarGreen_eq_zero_of_zero_notMem {U : Set ℂ} (hb : Bornology.IsBounded U)
    (h0 : (0 : ℂ) ∉ U) {h : ℝ} (hh : 0 < h) : discretePlanarGreen U h = 0 := by
  symm
  refine discretePlanarGreen_unique hb hh (fun _ _ ↦ rfl) fun p hp ↦ ?_
  have hp0 : p ≠ (0, 0) := by
    rintro rfl
    apply h0
    simpa [mem_discreteGridSupport] using hp
  simp [discreteLaplacian5_def, hp0]

/-! ### 4. Discrete-to-Continuous Convergence Theorem and Corollaries -/

/-- **Duffin / Bramble–Hubbard / Thomée Discrete Green's Function Convergence Theorem**
(Duffin 1953, *Duke Math. J.* 20, 233–251; Bramble & Hubbard 1962, *Numer. Math.* 4, 313–327;
Thomée 1964, *J. SIAM* 12, 650–664):
Let `U ⊆ ℂ` be a bounded connected open domain containing `0` and satisfying the exterior sphere
condition at every boundary point. For any fixed point `z ∈ U \ {0}`, the five-point discrete
Dirichlet Green's function `discretePlanarGreen U h` evaluated at the snapped grid point
`gridSnap2D h z` converges to the continuous Dirichlet Green's function `planarDirichletGreen U z`
as `h → 0⁺`. -/
theorem discretePlanarGreen_tendsto_planarDirichletGreen
    {U : Set ℂ} (hU : IsOpen U) (hb : Bornology.IsBounded U) (hconn : IsConnected U)
    (h0 : (0 : ℂ) ∈ U) (hext : HasPlanarExteriorSphere U) {z : ℂ} (hzU : z ∈ U) (hz0 : z ≠ 0) :
    Tendsto (fun h : ℝ ↦ discretePlanarGreen U h (gridSnap2D h z))
      (𝓝[>] (0 : ℝ)) (𝓝 (planarDirichletGreen U z)) := by
  have h0' : (0 : ℂ) ∈ U := hconn.1.elim fun _ _ ↦ h0
  obtain ⟨C₀, hC₀⟩ := PaperLib.NumericalAnalysis.exists_tendsto_latticePotentialKernel_sub_log
  let Φ_h : ℝ → ℤ × ℤ → ℝ := fun h p ↦
    -PaperLib.NumericalAnalysis.latticePotentialKernel p - (2 * Real.pi)⁻¹ * Real.log h + C₀
  let R_asy : ℤ × ℤ → ℝ := fun p ↦
    PaperLib.NumericalAnalysis.latticePotentialKernel p -
      (2 * Real.pi)⁻¹ * Real.log (Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) - C₀
  have hR_zero : Tendsto R_asy cofinite (𝓝 0) := by
    simpa [R_asy] using hC₀.sub_const C₀
  have hΦ_eq : ∀ {h : ℝ}, 0 < h → ∀ {p : ℤ × ℤ}, p ≠ (0, 0) →
      Φ_h h p = TauCeti.planarNewtonianKernel (gridPoint2D h p) - R_asy p := by
    intro h hh p hp
    have hr_pos : 0 < (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
      by_contra hle
      have h1 : (p.1 : ℝ) = 0 := by nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
      have h2 : (p.2 : ℝ) = 0 := by nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
      exact hp (Prod.ext (Int.cast_eq_zero.mp h1) (Int.cast_eq_zero.mp h2))
    have hsqrt_pos : 0 < Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := Real.sqrt_pos.mpr hr_pos
    have hnorm_sq : ‖gridPoint2D h p‖ ^ 2 =
        (Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * h) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_pow, Real.sq_sqrt hr_pos.le]
      simp only [gridPoint2D_re, gridPoint2D_im]
      ring
    have hnorm_eq : ‖gridPoint2D h p‖ = Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * h := by
      nlinarith [norm_nonneg (gridPoint2D h p), mul_pos hsqrt_pos hh]
    rw [TauCeti.planarNewtonianKernel_def, hnorm_eq, Real.log_mul hsqrt_pos.ne' hh.ne']
    dsimp [Φ_h, R_asy]
    ring
  have hnorm_le_man : ∀ {h : ℝ}, 0 < h → ∀ q : ℤ × ℤ,
      ‖gridPoint2D h q‖ ≤ ((q.1.natAbs + q.2.natAbs : ℕ) : ℝ) * h := by
    intro h hh q
    have hsq : ‖gridPoint2D h q‖ ^ 2 ≤ (((q.1.natAbs + q.2.natAbs : ℕ) : ℝ) * h) ^ 2 := by
      have hq1 : (q.1 : ℝ) ^ 2 = (q.1.natAbs : ℝ) ^ 2 := by
        rcases Int.natAbs_eq q.1 with h1 | h1
        · conv_lhs => rw [h1]
          rw [Int.cast_natCast]
        · conv_lhs => rw [h1]
          rw [Int.cast_neg, Int.cast_natCast, neg_sq]
      have hq2 : (q.2 : ℝ) ^ 2 = (q.2.natAbs : ℝ) ^ 2 := by
        rcases Int.natAbs_eq q.2 with h2 | h2
        · conv_lhs => rw [h2]
          rw [Int.cast_natCast]
        · conv_lhs => rw [h2]
          rw [Int.cast_neg, Int.cast_natCast, neg_sq]
      have hlhs : ‖gridPoint2D h q‖ ^ 2 = ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) * h ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [gridPoint2D_re, gridPoint2D_im]; ring
      rw [hlhs, hq1, hq2]; push_cast
      have hd : (((q.1.natAbs : ℝ) + (q.2.natAbs : ℝ)) * h) ^ 2 -
          ((q.1.natAbs : ℝ) ^ 2 + (q.2.natAbs : ℝ) ^ 2) * h ^ 2 =
          2 * (q.1.natAbs : ℝ) * (q.2.natAbs : ℝ) * h ^ 2 := by ring
      linarith [show 0 ≤ 2 * (q.1.natAbs : ℝ) * (q.2.natAbs : ℝ) * h ^ 2 by positivity]
    nlinarith [norm_nonneg (gridPoint2D h q),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (q.1.natAbs + q.2.natAbs)) hh.le]
  -- Step 1: Subtract `Φ_h` from `discretePlanarGreen U h` to get a discrete harmonic corrector.
  let u : ℝ → ℤ × ℤ → ℝ := fun h p ↦ discretePlanarGreen U h p - Φ_h h p
  have hu_harm : ∀ h > 0, ∀ p : ℤ × ℤ, (⟨(p.1 : ℝ) * h, (p.2 : ℝ) * h⟩ : ℂ) ∈ U →
      4 * u h p - (u h (p.1 + 1, p.2) + u h (p.1 - 1, p.2) +
        u h (p.1, p.2 + 1) + u h (p.1, p.2 - 1)) = 0 := by
    intro h hh p hpU
    have hp_supp : p ∈ discreteGridSupport U h := hpU
    have hG := discretePlanarGreen_eq hb hh hp_supp
    rw [discreteLaplacian5_def] at hG
    have hA := PaperLib.NumericalAnalysis.latticePotentialKernel_fivePoint_eq p
    dsimp [u, Φ_h]
    split_ifs at hG hA <;> linarith
  -- Step 2: Uniform convergence of exterior-neighbor values of `u h` to `planarDirichletCorrector`.
  obtain ⟨r_in, hr_in_pos, hball_U⟩ := Metric.isOpen_iff.mp hU 0 h0'
  let r₀ : ℝ := r_in / 2
  have hr₀_pos : 0 < r₀ := half_pos hr_in_pos
  have hball_2r₀ : ball (0 : ℂ) (2 * r₀) ⊆ U := by
    have : 2 * r₀ = r_in := by dsimp [r₀]; ring
    rw [this]; exact hball_U
  obtain ⟨R_dom, hR_dom⟩ := hb.subset_closedBall (0 : ℂ)
  let R_U : ℝ := max R_dom 1
  have hcl_sub : closure U ⊆ closedBall (0 : ℂ) R_U :=
    closure_minimal (hR_dom.trans (closedBall_subset_closedBall (le_max_left _ _)))
      isClosed_closedBall
  let A_ann : Set ℂ := closedBall (0 : ℂ) (R_U + 1) \ ball (0 : ℂ) r₀
  have hA_cpt : IsCompact A_ann := (isCompact_closedBall 0 (R_U + 1)).diff isOpen_ball
  have hΦ_cont_A : ContinuousOn TauCeti.planarNewtonianKernel A_ann := by
    intro w hw
    have hw0 : w ≠ 0 := fun h ↦ hw.2 (by rw [h]; exact mem_ball_self hr₀_pos)
    exact (TauCeti.contDiffAt_planarNewtonianKernel (n := 0) hw0).continuousAt.continuousWithinAt
  have hΦ_ucont : UniformContinuousOn TauCeti.planarNewtonianKernel A_ann :=
    hA_cpt.uniformContinuousOn_of_continuous hΦ_cont_A
  have hu_bdry : ∀ ε > 0, ∃ h₀ > 0, ∀ h, 0 < h → h < h₀ →
      ∀ p q : ℤ × ℤ, (⟨(p.1 : ℝ) * h, (p.2 : ℝ) * h⟩ : ℂ) ∈ U →
        (⟨(q.1 : ℝ) * h, (q.2 : ℝ) * h⟩ : ℂ) ∉ U →
        |p.1 - q.1| + |p.2 - q.2| = 1 →
        ∀ ξ ∈ frontier U, ‖(⟨(q.1 : ℝ) * h, (q.2 : ℝ) * h⟩ : ℂ) - ξ‖ ≤ h →
          |u h q - planarDirichletCorrector U ξ| < ε := by
    intro ε hε
    obtain ⟨δ_Φ, hδ_Φ_pos, hδ_Φ⟩ :=
      Metric.uniformContinuousOn_iff.mp hΦ_ucont (ε / 2) (half_pos hε)
    have hfin_R : {q : ℤ × ℤ | ¬ dist (R_asy q) 0 < ε / 2}.Finite :=
      Filter.mem_cofinite.mp ((Metric.tendsto_nhds.mp hR_zero) (ε / 2) (half_pos hε))
    let B_R : Finset (ℤ × ℤ) := hfin_R.toFinset
    let M_R : ℕ := B_R.sup fun q ↦ q.1.natAbs + q.2.natAbs
    let h₀ : ℝ := min (min r₀ 1) (min (δ_Φ / 2) (r₀ / ((M_R : ℝ) + 1)))
    have hh₀_pos : 0 < h₀ :=
      lt_min (lt_min hr₀_pos one_pos) (lt_min (half_pos hδ_Φ_pos) (by positivity))
    refine ⟨h₀, hh₀_pos, fun h hh hh_lt _ q _ hq_notU _ ξ hξ hqξ ↦ ?_⟩
    have hh_1 : h < 1 := hh_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hh_δ : h < δ_Φ :=
      lt_trans (hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        (half_lt_self hδ_Φ_pos)
    have hh_M : h < r₀ / ((M_R : ℝ) + 1) :=
      hh_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hq_supp : q ∉ discreteGridSupport U h := hq_notU
    have hq_norm_ge : 2 * r₀ ≤ ‖gridPoint2D h q‖ := by
      by_contra hlt
      exact hq_notU (hball_2r₀ (mem_ball_zero_iff.mpr (lt_of_not_ge hlt)))
    have hq_ne : q ≠ (0, 0) := by
      rintro rfl
      rw [gridPoint2D_zero, norm_zero] at hq_norm_ge
      linarith
    have hG_q : discretePlanarGreen U h q = 0 := discretePlanarGreen_eq_zero_of_notMem hq_supp
    have hg_ξ : planarDirichletCorrector U ξ = -TauCeti.planarNewtonianKernel ξ :=
      planarDirichletCorrector_eqOn_frontier hU hb h0' hext hξ
    have hu_eq : u h q - planarDirichletCorrector U ξ =
        R_asy q - (TauCeti.planarNewtonianKernel (gridPoint2D h q) -
          TauCeti.planarNewtonianKernel ξ) := by
      dsimp [u]
      rw [hG_q, hΦ_eq hh hq_ne, hg_ξ]
      ring
    have hR_q : |R_asy q| < ε / 2 := by
      have hman_gt : M_R < q.1.natAbs + q.2.natAbs := by
        by_contra hle
        push Not at hle
        have h1 : 2 * r₀ ≤ ((q.1.natAbs + q.2.natAbs : ℕ) : ℝ) * h :=
          hq_norm_ge.trans (hnorm_le_man hh q)
        have h2 : ((q.1.natAbs + q.2.natAbs : ℕ) : ℝ) ≤ (M_R : ℝ) + 1 := by
          have : ((q.1.natAbs + q.2.natAbs : ℕ) : ℝ) ≤ (M_R : ℝ) := by exact_mod_cast hle
          linarith
        have h3 : (((M_R : ℝ) + 1)) * h < r₀ := by
          simpa [mul_comm] using (lt_div_iff₀ (by positivity : (0 : ℝ) < (M_R : ℝ) + 1)).mp hh_M
        have h4 : ((q.1.natAbs + q.2.natAbs : ℕ) : ℝ) * h ≤ ((M_R : ℝ) + 1) * h :=
          mul_le_mul_of_nonneg_right h2 hh.le
        linarith
      have hnotB : q ∉ B_R := fun hmem ↦
        not_le_of_gt hman_gt (Finset.le_sup (f := fun r : ℤ × ℤ ↦ r.1.natAbs + r.2.natAbs) hmem)
      have hlt : dist (R_asy q) 0 < ε / 2 := by
        by_contra hge
        exact hnotB (hfin_R.mem_toFinset.mpr hge)
      simpa [Real.dist_eq] using hlt
    have hξ_ann : ξ ∈ A_ann := by
      refine ⟨?_, ?_⟩
      · have h1 : ‖ξ‖ ≤ R_U := mem_closedBall_zero_iff.mp (hcl_sub (frontier_subset_closure hξ))
        exact mem_closedBall_zero_iff.mpr (by linarith)
      · intro hmem
        have h2 : ξ ∈ ball (0 : ℂ) (2 * r₀) :=
          ball_subset_ball (by linarith [hr₀_pos]) hmem
        exact hξ.2 (hU.interior_eq.symm ▸ hball_2r₀ h2)
    have hq_ann : gridPoint2D h q ∈ A_ann := by
      refine ⟨?_, ?_⟩
      · have h1 : ‖ξ‖ ≤ R_U := mem_closedBall_zero_iff.mp (hcl_sub (frontier_subset_closure hξ))
        have h2 : ‖gridPoint2D h q‖ ≤ ‖gridPoint2D h q - ξ‖ + ‖ξ‖ := by
          simpa using norm_add_le (gridPoint2D h q - ξ) ξ
        have hqξ' : ‖gridPoint2D h q - ξ‖ ≤ h := hqξ
        exact mem_closedBall_zero_iff.mpr (by linarith)
      · intro hmem
        have : ‖gridPoint2D h q‖ < r₀ := mem_ball_zero_iff.mp hmem
        linarith
    have hΦ_diff : |TauCeti.planarNewtonianKernel (gridPoint2D h q) -
        TauCeti.planarNewtonianKernel ξ| < ε / 2 := by
      have hd : dist (gridPoint2D h q) ξ < δ_Φ := by
        rw [dist_eq_norm]
        exact (hqξ : ‖gridPoint2D h q - ξ‖ ≤ h).trans_lt hh_δ
      simpa [Real.dist_eq] using hδ_Φ (gridPoint2D h q) hq_ann ξ hξ_ann hd
    rw [hu_eq]
    calc |R_asy q - (TauCeti.planarNewtonianKernel (gridPoint2D h q) -
            TauCeti.planarNewtonianKernel ξ)|
        ≤ |R_asy q| + |TauCeti.planarNewtonianKernel (gridPoint2D h q) -
            TauCeti.planarNewtonianKernel ξ| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add hR_q hΦ_diff
      _ = ε := add_halves ε
  -- Step 3: Apply Bramble–Hubbard–Thomée uniform convergence and evaluate at `gridSnap2D h z`.
  have hg_harm := planarDirichletCorrector_harmonicOnNhd hU hb h0'
  have hg_cont := planarDirichletCorrector_continuousOn hU hb h0' hext
  have hunif := PaperLib.NumericalAnalysis.discreteHarmonic_uniform_tendsto_of_exteriorSphere
    hU hb hext hg_harm hg_cont hu_harm hu_bdry
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨h₁, hh₁_pos, hh₁⟩ := hunif (ε / 3) (by positivity)
  have hg_at_z : ContinuousAt (planarDirichletCorrector U) z :=
    (hg_cont z (subset_closure hzU)).continuousAt
      (Filter.mem_of_superset (hU.mem_nhds hzU) subset_closure)
  have hΦ_at_z : ContinuousAt TauCeti.planarNewtonianKernel z :=
    (TauCeti.contDiffAt_planarNewtonianKernel (n := 0) hz0).continuousAt
  obtain ⟨δ_g, hδ_g_pos, hδ_g⟩ := Metric.continuousAt_iff.mp hg_at_z (ε / 3) (by positivity)
  obtain ⟨δ_Φz, hδ_Φz_pos, hδ_Φz⟩ := Metric.continuousAt_iff.mp hΦ_at_z (ε / 6) (by positivity)
  obtain ⟨r_z, hr_z_pos, hball_z⟩ := Metric.isOpen_iff.mp hU z hzU
  have hfin_Rz : {q : ℤ × ℤ | ¬ dist (R_asy q) 0 < ε / 6}.Finite :=
    Filter.mem_cofinite.mp ((Metric.tendsto_nhds.mp hR_zero) (ε / 6) (by positivity))
  let B_Rz : Finset (ℤ × ℤ) := hfin_Rz.toFinset
  let M_Rz : ℕ := B_Rz.sup fun q ↦ q.1.natAbs + q.2.natAbs
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let r_loc : ℝ := min r_z (min (‖z‖ / 2) (min δ_g δ_Φz))
  have hr_loc_pos : 0 < r_loc :=
    lt_min hr_z_pos (lt_min (half_pos hz_pos) (lt_min hδ_g_pos hδ_Φz_pos))
  let δ : ℝ := min h₁ (min (r_loc / (Real.sqrt 2 + 1)) ((‖z‖ / 2) / ((M_Rz : ℝ) + 1)))
  have hδ_pos : 0 < δ := by
    refine lt_min hh₁_pos (lt_min ?_ ?_) <;> positivity
  refine ⟨δ, hδ_pos, fun h hh_mem hh_dist ↦ ?_⟩
  have hh_pos : 0 < h := hh_mem
  have hh_lt : h < δ := by simpa [Real.dist_eq, abs_of_pos hh_pos] using hh_dist
  have hh_1 : h < h₁ := hh_lt.trans_le (min_le_left _ _)
  have hh_rloc : Real.sqrt 2 * h < r_loc := by
    have hlt1 : h < r_loc / (Real.sqrt 2 + 1) :=
      hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hlt2 : (Real.sqrt 2 + 1) * h < r_loc := by
      simpa [mul_comm] using (lt_div_iff₀ (by positivity : 0 < Real.sqrt 2 + 1)).mp hlt1
    linarith [hh_pos]
  have hh_Mz : h < (‖z‖ / 2) / ((M_Rz : ℝ) + 1) :=
    hh_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set p_z : ℤ × ℤ := gridSnap2D h z
  have hsnap_dist : ‖gridPoint2D h p_z - z‖ < r_loc :=
    (norm_gridPoint2D_gridSnap2D_sub_le hh_pos z).trans_lt hh_rloc
  have hpz_U : gridPoint2D h p_z ∈ U :=
    hball_z (mem_ball.mpr (by rw [dist_eq_norm]; exact hsnap_dist.trans_le (min_le_left _ _)))
  have hpz_norm_ge : ‖z‖ / 2 < ‖gridPoint2D h p_z‖ := by
    have hlt : ‖gridPoint2D h p_z - z‖ < ‖z‖ / 2 :=
      hsnap_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have htri : ‖z‖ ≤ ‖z - gridPoint2D h p_z‖ + ‖gridPoint2D h p_z‖ := by
      simpa using norm_add_le (z - gridPoint2D h p_z) (gridPoint2D h p_z)
    rw [norm_sub_rev] at htri
    linarith
  have hpz_ne : p_z ≠ (0, 0) := by
    intro hp0
    rw [hp0, gridPoint2D_zero, norm_zero] at hpz_norm_ge
    linarith
  have h_u_err : |u h p_z - planarDirichletCorrector U (gridPoint2D h p_z)| < ε / 3 :=
    hh₁ h hh_pos hh_1 p_z hpz_U
  have h_g_err : |planarDirichletCorrector U (gridPoint2D h p_z) -
      planarDirichletCorrector U z| < ε / 3 := by
    have hd : dist (gridPoint2D h p_z) z < δ_g := by
      rw [dist_eq_norm]
      have hle : r_loc ≤ δ_g :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      exact hsnap_dist.trans_le hle
    simpa [Real.dist_eq] using hδ_g hd
  have h_Φ_err : |TauCeti.planarNewtonianKernel (gridPoint2D h p_z) -
      TauCeti.planarNewtonianKernel z| < ε / 6 := by
    have hd : dist (gridPoint2D h p_z) z < δ_Φz := by
      rw [dist_eq_norm]
      have hle : r_loc ≤ δ_Φz :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      exact hsnap_dist.trans_le hle
    simpa [Real.dist_eq] using hδ_Φz hd
  have h_R_err : |R_asy p_z| < ε / 6 := by
    have hman_gt : M_Rz < p_z.1.natAbs + p_z.2.natAbs := by
      by_contra hle
      push Not at hle
      have h1 : ‖z‖ / 2 < ((p_z.1.natAbs + p_z.2.natAbs : ℕ) : ℝ) * h :=
        hpz_norm_ge.trans_le (hnorm_le_man hh_pos p_z)
      have h2 : ((p_z.1.natAbs + p_z.2.natAbs : ℕ) : ℝ) ≤ (M_Rz : ℝ) + 1 := by
        have : ((p_z.1.natAbs + p_z.2.natAbs : ℕ) : ℝ) ≤ (M_Rz : ℝ) := by exact_mod_cast hle
        linarith
      have h3 : ((M_Rz : ℝ) + 1) * h < ‖z‖ / 2 := by
        simpa [mul_comm] using (lt_div_iff₀ (by positivity : (0 : ℝ) < (M_Rz : ℝ) + 1)).mp hh_Mz
      have h4 : ((p_z.1.natAbs + p_z.2.natAbs : ℕ) : ℝ) * h ≤ ((M_Rz : ℝ) + 1) * h :=
        mul_le_mul_of_nonneg_right h2 hh_pos.le
      linarith
    have hnotB : p_z ∉ B_Rz := fun hmem ↦
      not_le_of_gt hman_gt (Finset.le_sup (f := fun r : ℤ × ℤ ↦ r.1.natAbs + r.2.natAbs) hmem)
    have hlt : dist (R_asy p_z) 0 < ε / 6 := by
      by_contra hge
      exact hnotB (hfin_Rz.mem_toFinset.mpr hge)
    simpa [Real.dist_eq] using hlt
  rw [Real.dist_eq]
  have hdecomp : discretePlanarGreen U h p_z - planarDirichletGreen U z =
      (u h p_z - planarDirichletCorrector U (gridPoint2D h p_z)) +
        (planarDirichletCorrector U (gridPoint2D h p_z) - planarDirichletCorrector U z) +
        ((TauCeti.planarNewtonianKernel (gridPoint2D h p_z) - TauCeti.planarNewtonianKernel z) -
          R_asy p_z) := by
    rw [planarDirichletGreen_def]
    have hu_def : discretePlanarGreen U h p_z = u h p_z + Φ_h h p_z := by dsimp [u]; ring
    rw [hu_def, hΦ_eq hh_pos hpz_ne]
    ring
  rw [hdecomp]
  have htri1 :
      |(u h p_z - planarDirichletCorrector U (gridPoint2D h p_z)) +
          (planarDirichletCorrector U (gridPoint2D h p_z) - planarDirichletCorrector U z) +
          ((TauCeti.planarNewtonianKernel (gridPoint2D h p_z) -
              TauCeti.planarNewtonianKernel z) - R_asy p_z)| ≤
        |u h p_z - planarDirichletCorrector U (gridPoint2D h p_z)| +
          |planarDirichletCorrector U (gridPoint2D h p_z) - planarDirichletCorrector U z| +
          |TauCeti.planarNewtonianKernel (gridPoint2D h p_z) -
              TauCeti.planarNewtonianKernel z| + |R_asy p_z| := by
    have t1 := abs_add_le
      ((u h p_z - planarDirichletCorrector U (gridPoint2D h p_z)) +
        (planarDirichletCorrector U (gridPoint2D h p_z) - planarDirichletCorrector U z))
      ((TauCeti.planarNewtonianKernel (gridPoint2D h p_z) - TauCeti.planarNewtonianKernel z) -
        R_asy p_z)
    have t2 := abs_add_le (u h p_z - planarDirichletCorrector U (gridPoint2D h p_z))
      (planarDirichletCorrector U (gridPoint2D h p_z) - planarDirichletCorrector U z)
    have t3 := abs_sub
      (TauCeti.planarNewtonianKernel (gridPoint2D h p_z) - TauCeti.planarNewtonianKernel z)
      (R_asy p_z)
    linarith
  linarith

/-- **Scaled discrete Poisson convergence**: for real parameters `k, h_res, μ, q₀ : ℝ`, the
scaled five-point Green's function `-(μ * q₀ / (k * h_res)) * discretePlanarGreen U h` converges
at `gridSnap2D h z` to `-(μ * q₀ / (k * h_res)) * planarDirichletGreen U z` as `h → 0⁺`
(solving `(k * h_res / μ) * discreteLaplacian5 p_h = -q₀ δ₀` whenever `k, h_res, μ ≠ 0`). -/
theorem scaledDiscretePoisson_tendsto_planarDirichletGreen
    {U : Set ℂ} (hU : IsOpen U) (hb : Bornology.IsBounded U) (hconn : IsConnected U)
    (h0 : (0 : ℂ) ∈ U) (hext : HasPlanarExteriorSphere U) {z : ℂ} (hzU : z ∈ U) (hz0 : z ≠ 0)
    (k h_res μ q₀ : ℝ) :
    Tendsto (fun h : ℝ ↦ -(μ * q₀ / (k * h_res)) * discretePlanarGreen U h (gridSnap2D h z))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(μ * q₀ / (k * h_res)) * planarDirichletGreen U z)) :=
  (discretePlanarGreen_tendsto_planarDirichletGreen hU hb hconn h0 hext hzU hz0).const_mul _

end NumericalAnalysis

end
