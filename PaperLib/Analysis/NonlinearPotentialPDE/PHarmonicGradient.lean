/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.AsymptoticRayleigh
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.InfinityEigenvalue
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.MaximalInfinityEigenfunction
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.MorreyZero
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.PQAsymptoticPDE
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.PQEigenfunction
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.SublinearInfinityComparison
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Variational
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakSolution
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakToViscosity

import PaperLib.Analysis.NonlinearPotentialPDE.PHarmonicApprox
import PaperLib.Analysis.NonlinearPotentialPDE.PHarmonicLimit
import PaperLib.Analysis.NonlinearPotentialPDE.PHarmonicBoundary
import PaperLib.Analysis.NonlinearPotentialPDE.RadialGradientDecay
import PaperLib.Analysis.NonlinearPotentialPDE.RadialMoserBound
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average.InnerProduct
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quantitative Interior Gradient Bounds and Campanato Decay for Weak `p`-Harmonic Functions

This module passes the uniform regularized Moser gradient bound (`RadialMoserBound`) and uniform
Campanato `L²` gradient excess decay (`RadialGradientDecay`) through the superquadratic (`2 ≤ p`)
and subquadratic (`1 < p ≤ 2`) regularizations (`PHarmonicApprox`) and smooth boundary
approximations (`PHarmonicBoundary`) to establish the fundamental pure-Euclidean `p`-harmonic
regularity estimates for all `1 < p < ∞` and all dimensions `n + 1`:

1. **(E1) Interior `L^∞` gradient bound** (`exists_pHarmonic_grad_rpow_le_setAverage`):
   for every weak `p`-harmonic function `u ∈ W^{1,p}(Ω)` and every ball `B_R(x₀) ⊆ Ω`,
   `‖∇u(x)‖^p ≤ C(n, p) * ⨍_{B_R(x₀)} ‖∇u‖^p` for a.e. `x ∈ B_{R/2}(x₀)`.
2. **(E2) Interior `L²` Campanato gradient excess decay** (`exists_pHarmonic_grad_excess_sq_le`):
   for every `0 < ρ ≤ R / 2`,
   `⨍_{B_ρ(x₀)} ‖∇u - (∇u)_{B_ρ}‖^2 ≤ C(n, p) * (ρ / R)^β * (⨍_{B_R(x₀)} ‖∇u‖^p)^(2/p)`.
3. **(E2_p) Interior `L^p` Campanato gradient excess decay**
   (`exists_pHarmonic_grad_excess_rpow_le`): for every `0 < ρ ≤ R`,
   `⨍_{B_ρ(x₀)} ‖∇u - (∇u)_{B_ρ}‖^p ≤ C(n, p) * (ρ / R)^α * ⨍_{B_R(x₀)} ‖∇u‖^p`.

## References

* K. Uhlenbeck, *Acta Math.* 138 (1977), 219--240.
* E. DiBenedetto, *Nonlinear Anal.* 7 (1983), 827--850.
* P. Tolksdorf, *J. Differential Equations* 51 (1984), 126--150.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace

namespace TauCeti.PDE

/-! ### 1. Smooth-Boundary `p`-Harmonic `(E1)` and `(E2)` Estimates -/

section SmoothBoundaryEstimates

variable {n : ℕ}

/-- Energy average convergence and uniform Moser bound along a sequence of regularized
approximants on a ball. -/
private lemma smooth_pHarmonic_moser_energy {p θLo θHi C_m : ℝ} (hp0 : 0 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R)
    {h : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)}
    {w : ℕ → RadialEllipticWeight}
    {hSeq : ℕ → W1p volume ⟨ball x₀ R, isOpen_ball⟩ 2}
    {hcl : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (happrox : ∀ k, (w k).IsWeakSol (hSeq k) ∧ ContDiffOn ℝ 2 (hcl k) (ball x₀ R) ∧
      W1p.value (hSeq k) =ᵐ[volume.restrict (ball x₀ R)] hcl k ∧
      (W1p.gradient (hSeq k) : _ → EuclideanSpace ℝ (Fin (n + 1)))
        =ᵐ[volume.restrict (ball x₀ R)] fun x ↦ ∇ (hcl k) x)
    (hen_lim : Tendsto (fun k ↦ (w k).dirichletEnergy (hSeq k)) atTop (𝓝 (pDirichletEnergy h)))
    (hwLo : ∀ k, (w k).θLo ≤ θLo) (hwHi : ∀ k, (w k).θHi ≤ θHi)
    (hMoser : ∀ (wt : RadialEllipticWeight), wt.θLo ≤ θLo → wt.θHi ≤ θHi →
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {y : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ},
        ContDiffOn ℝ 2 u (Ω : Set _) →
        (∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set _), ⟪wt.flux (∇ u x), ∇ (φ : _ → ℝ) x⟫_ℝ = 0) →
        0 < r → ball y r ⊆ (Ω : Set _) →
        IntegrableOn (fun z ↦ wt.energy (∇ u z)) (ball y r) volume →
        ∀ x ∈ ball y (r / 2), wt.energy (∇ u x) ≤ C_m * ⨍ z in ball y r, wt.energy (∇ u z)) :
    let E : ℕ → ℝ := fun k ↦ (volume.real (ball x₀ R))⁻¹ * (w k).dirichletEnergy (hSeq k)
    (∀ k, 0 ≤ E k) ∧
    Tendsto E atTop (𝓝 ((⨍ z in ball x₀ R, ‖W1p.gradient h z‖ ^ p) / p)) ∧
    (∀ k, ∀ x ∈ ball x₀ (R / 2), (w k).energy (∇ (hcl k) x) ≤ C_m * E k) := by
  intro E
  have hvolR_pos : 0 < volume.real (ball x₀ R) := measureReal_ball_pos volume x₀ hR
  set A₀ : ℝ := ⨍ z in ball x₀ R, ‖W1p.gradient h z‖ ^ p
  have hEn_eq : pDirichletEnergy h = volume.real (ball x₀ R) * A₀ / p := by
    rw [pDirichletEnergy_eq_integral ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
    have h1 : ∫ z in ball x₀ R, ‖W1p.gradient h z‖ ^ p = volume.real (ball x₀ R) * A₀ := by
      rw [show A₀ = (volume.real (ball x₀ R))⁻¹ * ∫ z in ball x₀ R, ‖W1p.gradient h z‖ ^ p by
        dsimp only [A₀]; rw [setAverage_eq, smul_eq_mul], mul_inv_cancel_left₀ hvolR_pos.ne']
    exact congrArg (· / p) h1
  have hE_eq_avg : ∀ k, E k = ⨍ z in ball x₀ R, (w k).energy (∇ (hcl k) z) := fun k ↦ by
    dsimp only [E]
    rw [RadialEllipticWeight.dirichletEnergy_def, setAverage_eq, smul_eq_mul]
    congr 1
    exact integral_congr_ae ((happrox k).2.2.2.mono fun x hx ↦ by dsimp only; rw [hx])
  refine ⟨fun k ↦ ?_, ?_, fun k x hx ↦ ?_⟩
  · rw [hE_eq_avg k, setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hvolR_pos.le)
      (integral_nonneg fun _ ↦ RadialEllipticWeight.energy_nonneg _ _)
  · have h1 := hen_lim.const_mul (volume.real (ball x₀ R))⁻¹
    have hval : (volume.real (ball x₀ R))⁻¹ * pDirichletEnergy h = A₀ / p := by
      rw [hEn_eq]; field_simp [hvolR_pos.ne', hp0.ne']
    rwa [hval] at h1
  · rw [hE_eq_avg k]
    have hint_en : IntegrableOn (fun z ↦ (w k).energy (∇ (hcl k) z)) (ball x₀ R) volume := by
      change Integrable _ (volume.restrict (ball x₀ R))
      exact ((w k).integrable_energy_gradient (hSeq k)).congr
        ((happrox k).2.2.2.mono fun z hz ↦ by dsimp only; rw [hz])
    exact hMoser (w k) (hwLo k) (hwHi k) (happrox k).2.1
      (classical_weak_eq_of_isWeakSol (happrox k).1 (happrox k).2.2.2) hR subset_rfl hint_en x hx

/-- Passing eventual gradient `L^∞` and `L²` excess decay bounds from smooth approximants to the
limit weak `p`-harmonic function `h`. -/
private lemma smooth_pHarmonic_e1_e2_of_sup {p C₁ β C_d : ℝ} (hp0 : 0 < p) (hC₁ : 0 < C₁)
    [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R)
    {h : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)}
    {hSeq : ℕ → W1p volume ⟨ball x₀ R, isOpen_ball⟩ 2}
    {hcl : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hgrad_ae : ∀ k, (W1p.gradient (hSeq k) : _ → EuclideanSpace ℝ (Fin (n + 1)))
      =ᵐ[volume.restrict (ball x₀ R)] fun x ↦ ∇ (hcl k) x)
    (hweak : ∀ G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      AEStronglyMeasurable G (volume.restrict (ball x₀ R)) →
      (∃ C, ∀ᵐ x ∂volume.restrict (ball x₀ R), ‖G x‖ ≤ C) →
      Tendsto (fun k ↦ ∫ x in ball x₀ R, ⟪∇ (hcl k) x, G x⟫_ℝ) atTop
        (𝓝 (∫ x in ball x₀ R, ⟪W1p.gradient h x, G x⟫_ℝ)))
    {M : ℕ → ℝ}
    (hM_lim : Tendsto M atTop
      (𝓝 ((C₁ * ⨍ z in ball x₀ R, ‖W1p.gradient h z‖ ^ p) ^ (1 / p))))
    (hsup_ev : ∀ᶠ k in atTop, ∀ x ∈ ball x₀ (R / 2), ‖∇ (hcl k) x‖ ≤ M k)
    (hdecay_ev : ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ R / 4 →
      ∀ᶠ k in atTop, ⨍ x in ball x₀ ρ, ‖∇ (hcl k) x - ⨍ z in ball x₀ ρ, ∇ (hcl k) z‖ ^ 2 ≤
        C_d * (ρ / (R / 4)) ^ β * (M k) ^ 2) :
    (∀ᵐ x ∂volume.restrict (ball x₀ (R / 2)),
      ‖W1p.gradient h x‖ ^ p ≤ C₁ * ⨍ z in ball x₀ R, ‖W1p.gradient h z‖ ^ p) ∧
    (∀ {ρ : ℝ}, 0 < ρ → ρ ≤ R / 4 →
      ⨍ x in ball x₀ ρ, ‖W1p.gradient h x - ⨍ z in ball x₀ ρ, W1p.gradient h z‖ ^ 2 ≤
        (C_d * (4 : ℝ) ^ β * C₁ ^ (2 / p)) * (ρ / R) ^ β *
          (⨍ z in ball x₀ R, ‖W1p.gradient h z‖ ^ p) ^ (2 / p)) := by
  have hBR_fin : volume (ball x₀ R) ≠ ∞ := measure_ball_lt_top.ne
  have hvolR_pos : 0 < volume.real (ball x₀ R) := measureReal_ball_pos volume x₀ hR
  set A₀ : ℝ := ⨍ z in ball x₀ R, ‖W1p.gradient h z‖ ^ p
  have hA₀_nn : 0 ≤ A₀ := by
    rw [show A₀ = (volume.real (ball x₀ R))⁻¹ * ∫ z in ball x₀ R, ‖W1p.gradient h z‖ ^ p by
      dsimp only [A₀]; rw [setAverage_eq, smul_eq_mul]]
    exact mul_nonneg (inv_nonneg.mpr hvolR_pos.le)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
  set M₀ : ℝ := (C₁ * A₀) ^ (1 / p)
  have hM₀_nn : 0 ≤ M₀ := Real.rpow_nonneg (mul_nonneg hC₁.le hA₀_nn) _
  have hgSeq_meas : ∀ (U : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      U ⊆ ball x₀ R → ∀ k, AEStronglyMeasurable (fun x ↦ ∇ (hcl k) x) (volume.restrict U) :=
    fun U hU k ↦ ((Lp.aestronglyMeasurable (W1p.gradient (hSeq k))).mono_measure
      (Measure.restrict_mono hU le_rfl)).congr
      (ae_restrict_of_ae_restrict_of_subset hU (hgrad_ae k))
  have hE1_norm : ∀ᵐ x ∂volume.restrict (ball x₀ (R / 2)), ‖W1p.gradient h x‖ ≤ M₀ :=
    ae_norm_le_of_tendsto_integral_inner (ball_subset_ball (by linarith)) measurableSet_ball
      hBR_fin (Lp.aestronglyMeasurable (W1p.gradient h)) hweak
      (hgSeq_meas (ball x₀ (R / 2)) (ball_subset_ball (by linarith))) hM₀_nn hM_lim
      (hsup_ev.mono fun k hk ↦ by
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx; exact hk x hx)
  refine ⟨?_, ?_⟩
  · filter_upwards [hE1_norm] with x hx
    have h1 := Real.rpow_le_rpow (norm_nonneg _) hx hp0.le
    dsimp only [M₀] at h1
    rwa [← Real.rpow_mul (mul_nonneg hC₁.le hA₀_nn), one_div_mul_cancel hp0.ne',
      Real.rpow_one] at h1
  · intro ρ hρ hρR
    have hρ_sub_half : ball x₀ ρ ⊆ ball x₀ (R / 2) := ball_subset_ball (by linarith)
    have hρ_sub_R : ball x₀ ρ ⊆ ball x₀ R := ball_subset_ball (by linarith)
    have hL_lim : Tendsto (fun k ↦ C_d * (ρ / (R / 4)) ^ β * (M k) ^ 2) atTop
        (𝓝 ((C_d * (4 : ℝ) ^ β * C₁ ^ (2 / p)) * (ρ / R) ^ β * A₀ ^ (2 / p))) := by
      have h1 := (hM_lim.pow 2).const_mul (C_d * (ρ / (R / 4)) ^ β)
      have hval : C_d * (ρ / (R / 4)) ^ β * M₀ ^ 2 =
          (C_d * (4 : ℝ) ^ β * C₁ ^ (2 / p)) * (ρ / R) ^ β * A₀ ^ (2 / p) := by
        have hrat : (ρ / (R / 4)) ^ β = (4 : ℝ) ^ β * (ρ / R) ^ β := by
          rw [show ρ / (R / 4) = 4 * (ρ / R) by field_simp [hR.ne'],
            Real.mul_rpow (by positivity) (by positivity)]
        have hM0sq : M₀ ^ 2 = C₁ ^ (2 / p) * A₀ ^ (2 / p) := by
          dsimp only [M₀]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (mul_nonneg hC₁.le hA₀_nn),
            show 1 / p * (2 : ℕ) = 2 / p by push_cast; ring, Real.mul_rpow hC₁.le hA₀_nn]
        rw [hrat, hM0sq]; ring
      rwa [hval] at h1
    exact setAverage_norm_sub_sq_le_of_tendsto_integral_inner hρ_sub_R measurableSet_ball hBR_fin
      (measureReal_ball_pos volume x₀ hρ) (Lp.aestronglyMeasurable (W1p.gradient h)) hweak
      (hgSeq_meas (ball x₀ ρ) hρ_sub_R) hM₀_nn
      (hsup_ev.mono fun k hk ↦ by
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        exact hk x (hρ_sub_half hx))
      (ae_restrict_of_ae_restrict_of_subset hρ_sub_half hE1_norm) hL_lim (hdecay_ev hρ hρR)

/-- Pointwise gradient bound for superquadratic approximants once the truncation threshold `K`
exceeds the Moser energy bound. -/
private lemma superquad_norm_le_of_energy_le {p ε K E_bd : ℝ} (hp : 2 ≤ p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 1 < K) (ξ : EuclideanSpace ℝ (Fin (n + 1)))
    (hen_hi : (superquadWeight hp hε hε1 hK).energy ξ ≤ E_bd)
    (hK_big : E_bd < (2 : ℝ) ^ (-((p - 2) / 2)) * K ^ p / p) :
    ‖ξ‖ ≤ ((2 : ℝ) ^ ((p - 2) / 2) * p * E_bd) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hen_lo := superquadWeight_energy_ge_min_rpow hp hε hε1 hK ξ
  have hlt_min : (min ‖ξ‖ K) ^ p < K ^ p := by
    have hc : (0 : ℝ) < (2 : ℝ) ^ (-((p - 2) / 2)) / p := by positivity
    have h1 : (2 : ℝ) ^ (-((p - 2) / 2)) / p * (min ‖ξ‖ K) ^ p <
        (2 : ℝ) ^ (-((p - 2) / 2)) / p * K ^ p := by
      have hl : (2 : ℝ) ^ (-((p - 2) / 2)) / p * (min ‖ξ‖ K) ^ p =
          (2 : ℝ) ^ (-((p - 2) / 2)) * (min ‖ξ‖ K) ^ p / p := by ring
      have hr : (2 : ℝ) ^ (-((p - 2) / 2)) / p * K ^ p =
          (2 : ℝ) ^ (-((p - 2) / 2)) * K ^ p / p := by ring
      linarith
    exact lt_of_mul_lt_mul_left h1 hc.le
  have hmin_lt : min ‖ξ‖ K < K := by
    by_contra hge
    push Not at hge
    have := Real.rpow_le_rpow (zero_lt_one.trans hK).le hge hp0.le
    linarith
  have hmin_eq : min ‖ξ‖ K = ‖ξ‖ := by
    rcases le_total ‖ξ‖ K with hle | hge
    · exact min_eq_left hle
    · rw [min_eq_right hge] at hmin_lt; exact absurd hmin_lt (lt_irrefl _)
  have hnorm_p : ‖ξ‖ ^ p ≤ (2 : ℝ) ^ ((p - 2) / 2) * p * E_bd := by
    have h1 : (2 : ℝ) ^ (-((p - 2) / 2)) * ‖ξ‖ ^ p / p ≤ E_bd := by
      rw [← hmin_eq]; exact hen_lo.trans hen_hi
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 : ℝ) ^ ((p - 2) / 2) * p)
    have hcancel : (2 : ℝ) ^ ((p - 2) / 2) * p *
        ((2 : ℝ) ^ (-((p - 2) / 2)) * ‖ξ‖ ^ p / p) = ‖ξ‖ ^ p := by
      have h2p : (2 : ℝ) ^ ((p - 2) / 2) * (2 : ℝ) ^ (-((p - 2) / 2)) = 1 := by
        rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
      have h3 : (2 : ℝ) ^ ((p - 2) / 2) * p *
          ((2 : ℝ) ^ (-((p - 2) / 2)) * ‖ξ‖ ^ p / p) =
          ((2 : ℝ) ^ ((p - 2) / 2) * (2 : ℝ) ^ (-((p - 2) / 2))) * (p / p) * ‖ξ‖ ^ p := by ring
      rw [h3, h2p, div_self hp0.ne', one_mul, one_mul]
    linarith
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hnorm_p
    (by positivity : 0 ≤ (1 : ℝ) / p)
  rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at h1

/-- Smooth-boundary `(E1)` and `(E2)` on a ball for `2 ≤ p`. -/
private lemma exists_smooth_pHarmonic_bounds_superquad {p : ℝ} (hp : 2 ≤ p) :
    ∃ (C₁ β C₂ : ℝ), 0 < C₁ ∧ 0 < β ∧ β < 1 ∧ 0 < C₂ ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)]
        {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}, 0 < R →
        ∀ (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ))
          {h : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)},
        IsWeakPLaplaceDirichletSol
          (W1p.restrictL (U := ⟨ball x₀ R, isOpen_ball⟩) le_top
            (W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) φ)) 0 h →
        (∀ᵐ x ∂volume.restrict (ball x₀ (R / 2)),
          ‖W1p.gradient h x‖ ^ p ≤ C₁ * ⨍ z in ball x₀ R, ‖W1p.gradient h z‖ ^ p) ∧
        (∀ {ρ : ℝ}, 0 < ρ → ρ ≤ R / 4 →
          ⨍ x in ball x₀ ρ, ‖W1p.gradient h x - ⨍ z in ball x₀ ρ, W1p.gradient h z‖ ^ 2 ≤
            C₂ * (ρ / R) ^ β * (⨍ z in ball x₀ R, ‖W1p.gradient h z‖ ^ p) ^ (2 / p)) := by
  have hp0 : 0 < p := by linarith
  have hp2_nn : 0 ≤ p - 2 := sub_nonneg.mpr hp
  let Cμ₂ : ℝ := (p - 2) / 2 * (|(p - 2) / 2 - 1| + 2)
  have hCμ₂ : 0 ≤ Cμ₂ := mul_nonneg (by linarith) (by positivity)
  refine Exists.elim (exists_energy_grad_le_setAverage_energy (n := n) (θLo := 0) (θHi := p - 2)
    zero_lt_one) fun C_m hCm ↦ ?_
  have hCm_pos : 0 < C_m := hCm.1
  have hMoser := hCm.2
  refine Exists.elim (exists_grad_excess_decay_of_sup_bound (n := n) (θLo := 0) (θHi := p - 2)
    (C₂ := Cμ₂) le_rfl zero_lt_one hp2_nn hCμ₂) fun β hβ' ↦ ?_
  refine Exists.elim hβ' fun C_d hCd ↦ ?_
  have hβ_pos : 0 < β := hCd.1
  have hβ_lt1 : β < 1 := hCd.2.1
  have hCd_pos : 0 < C_d := hCd.2.2.1
  have hDecay := hCd.2.2.2
  let C₁ : ℝ := (2 : ℝ) ^ ((p - 2) / 2) * C_m
  let C₂ : ℝ := C_d * (4 : ℝ) ^ β * C₁ ^ (2 / p)
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨C₁, β, C₂, hC₁_pos, hβ_pos, hβ_lt1, hC₂_pos, ?_⟩
  intro _ x₀ R hR φ h hh
  refine Exists.elim (exists_superquad_approx_of_pHarmonic hp hR φ hh) fun ε h1 ↦ ?_
  refine Exists.elim h1 fun K h2 ↦ ?_
  refine Exists.elim h2 fun hε h3 ↦ ?_
  refine Exists.elim h3 fun hε1 h4 ↦ ?_
  refine Exists.elim h4 fun hK h5 ↦ ?_
  refine Exists.elim h5 fun hSeq h6 ↦ ?_
  refine Exists.elim h6 fun hcl h7 ↦ ?_
  have hK_lim := h7.2.1
  have happrox := h7.2.2.1
  have hweak := h7.2.2.2.1
  have hen_lim := h7.2.2.2.2
  let w : ℕ → RadialEllipticWeight := fun k ↦ superquadWeight hp (hε k) (hε1 k) (hK k)
  have hme := smooth_pHarmonic_moser_energy hp0 hR (w := w) happrox hen_lim
    (fun k ↦ (superquadWeight_θLo hp (hε k) (hε1 k) (hK k)).le)
    (fun k ↦ (superquadWeight_θHi hp (hε k) (hε1 k) (hK k)).le) hMoser
  have hE_nn := hme.1
  have hE_lim := hme.2.1
  have hMoser_k := hme.2.2
  let E : ℕ → ℝ := fun k ↦ (volume.real (ball x₀ R))⁻¹ * (w k).dirichletEnergy (hSeq k)
  let A₀ : ℝ := ⨍ z in ball x₀ R, ‖W1p.gradient h z‖ ^ p
  let M : ℕ → ℝ := fun k ↦ ((2 : ℝ) ^ ((p - 2) / 2) * p * (C_m * E k)) ^ (1 / p) +
    1 / ((k : ℝ) + 1)
  have hM_pos : ∀ k, 0 < M k := fun k ↦ by
    have h1 : 0 ≤ ((2 : ℝ) ^ ((p - 2) / 2) * p * (C_m * E k)) ^ (1 / p) :=
      Real.rpow_nonneg (mul_nonneg (by positivity) (mul_nonneg hCm_pos.le (hE_nn k))) _
    linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  have hM_lim : Tendsto M atTop (𝓝 ((C₁ * A₀) ^ (1 / p))) := by
    have hbase : Tendsto (fun k ↦ (2 : ℝ) ^ ((p - 2) / 2) * p * (C_m * E k)) atTop
        (𝓝 (C₁ * A₀)) := by
      have h1 := (hE_lim.const_mul C_m).const_mul ((2 : ℝ) ^ ((p - 2) / 2) * p)
      have hval : (2 : ℝ) ^ ((p - 2) / 2) * p * (C_m * (A₀ / p)) = C₁ * A₀ := by
        dsimp only [C₁]; field_simp [hp0.ne']
      rwa [hval] at h1
    have hrp : Tendsto (fun k ↦ ((2 : ℝ) ^ ((p - 2) / 2) * p * (C_m * E k)) ^ (1 / p)) atTop
        (𝓝 ((C₁ * A₀) ^ (1 / p))) :=
      (Real.continuous_rpow_const
        (by positivity : 0 ≤ (1 : ℝ) / p)).continuousAt.tendsto.comp hbase
    simpa only [add_zero] using hrp.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hK_big : ∀ᶠ k in atTop, C_m * E k < (2 : ℝ) ^ (-((p - 2) / 2)) * (K k) ^ p / p := by
    have h1 : ∀ᶠ k in atTop, C_m * E k < C_m * (A₀ / p) + 1 :=
      (hE_lim.const_mul C_m).eventually (gt_mem_nhds (by linarith))
    have hKpow : Tendsto (fun k ↦ (2 : ℝ) ^ (-((p - 2) / 2)) * (K k) ^ p / p) atTop atTop :=
      Filter.Tendsto.atTop_div_const hp0 (Filter.Tendsto.const_mul_atTop
        (by positivity : 0 < (2 : ℝ) ^ (-((p - 2) / 2))) ((tendsto_rpow_atTop hp0).comp hK_lim))
    filter_upwards [h1, hKpow.eventually (eventually_gt_atTop _)] with k hk1 hk2
    exact hk1.trans hk2
  have hsup_ev : ∀ᶠ k in atTop, ∀ x ∈ ball x₀ (R / 2), ‖∇ (hcl k) x‖ ≤ M k := by
    filter_upwards [hK_big] with k hKk x hx
    have h1 := superquad_norm_le_of_energy_le hp (hε k) (hε1 k) (hK k) (∇ (hcl k) x)
      (hMoser_k k x hx) hKk
    dsimp only [M]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  exact smooth_pHarmonic_e1_e2_of_sup hp0 hC₁_pos hR (fun k ↦ (happrox k).2.2.2) hweak hM_lim
    hsup_ev fun {ρ} hρ hρR ↦ hsup_ev.mono fun k hk ↦
      hDecay (w k) (superquadWeight_θLo hp (hε k) (hε1 k) (hK k)).le
        (superquadWeight_θHi hp (hε k) (hε1 k) (hK k)).le
        (superquadWeight_sq_abs_deriv_deriv_le hp (hε k) (hε1 k) (hK k))
        (happrox k).2.1 (classical_weak_eq_of_isWeakSol (happrox k).1 (happrox k).2.2.2)
        (by linarith : 0 < R / 4) (closedBall_subset_ball (by linarith)) (hM_pos k)
        (fun x hx ↦ hk x (ball_subset_ball (by linarith) hx)) hρ hρR

/-- Smooth-boundary `(E1)` and `(E2)` on a ball for `1 < p ≤ 2`. -/
private lemma exists_smooth_pHarmonic_bounds_subquad {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ (C₁ β C₂ : ℝ), 0 < C₁ ∧ 0 < β ∧ β < 1 ∧ 0 < C₂ ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)]
        {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}, 0 < R →
        ∀ (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ))
          {h : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)},
        IsWeakPLaplaceDirichletSol
          (W1p.restrictL (U := ⟨ball x₀ R, isOpen_ball⟩) le_top
            (W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) φ)) 0 h →
        (∀ᵐ x ∂volume.restrict (ball x₀ (R / 2)),
          ‖W1p.gradient h x‖ ^ p ≤ C₁ * ⨍ z in ball x₀ R, ‖W1p.gradient h z‖ ^ p) ∧
        (∀ {ρ : ℝ}, 0 < ρ → ρ ≤ R / 4 →
          ⨍ x in ball x₀ ρ, ‖W1p.gradient h x - ⨍ z in ball x₀ ρ, W1p.gradient h z‖ ^ 2 ≤
            C₂ * (ρ / R) ^ β * (⨍ z in ball x₀ R, ‖W1p.gradient h z‖ ^ p) ^ (2 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hθLo0 : 0 ≤ 2 - p := sub_nonneg.mpr hp2
  have hθLo1 : 2 - p < 1 := by linarith
  let Cμ₂ : ℝ := (p - 2) / 2 * ((p - 2) / 2 - 1)
  have hCμ₂ : 0 ≤ Cμ₂ := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  refine Exists.elim (exists_energy_grad_le_setAverage_energy (n := n) (θLo := 2 - p) (θHi := 0)
    hθLo1) fun C_m hCm ↦ ?_
  have hCm_pos : 0 < C_m := hCm.1
  have hMoser := hCm.2
  refine Exists.elim (exists_grad_excess_decay_of_sup_bound (n := n) (θLo := 2 - p) (θHi := 0)
    (C₂ := Cμ₂) hθLo0 hθLo1 le_rfl hCμ₂) fun β hβ' ↦ ?_
  refine Exists.elim hβ' fun C_d hCd ↦ ?_
  have hβ_pos : 0 < β := hCd.1
  have hβ_lt1 : β < 1 := hCd.2.1
  have hCd_pos : 0 < C_d := hCd.2.2.1
  have hDecay := hCd.2.2.2
  let C₂ : ℝ := C_d * (4 : ℝ) ^ β * C_m ^ (2 / p)
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨C_m, β, C₂, hCm_pos, hβ_pos, hβ_lt1, hC₂_pos, ?_⟩
  intro _ x₀ R hR φ h hh
  refine Exists.elim (exists_subquad_approx_of_pHarmonic hp1 hp2 hR φ hh) fun ε h1 ↦ ?_
  refine Exists.elim h1 fun δ h2 ↦ ?_
  refine Exists.elim h2 fun hε h3 ↦ ?_
  refine Exists.elim h3 fun hδ h4 ↦ ?_
  refine Exists.elim h4 fun hSeq h5 ↦ ?_
  refine Exists.elim h5 fun hcl h6 ↦ ?_
  have hε_lim := h6.1
  have happrox := h6.2.2.1
  have hweak := h6.2.2.2.1
  have hen_lim := h6.2.2.2.2
  let w : ℕ → RadialEllipticWeight := fun k ↦ subquadWeight hp1 hp2 (hε k) (hδ k)
  have hme := smooth_pHarmonic_moser_energy hp0 hR (w := w) happrox hen_lim
    (fun k ↦ (subquadWeight_θLo hp1 hp2 (hε k) (hδ k)).le)
    (fun k ↦ (subquadWeight_θHi hp1 hp2 (hε k) (hδ k)).le) hMoser
  have hE_nn := hme.1
  have hE_lim := hme.2.1
  have hMoser_k := hme.2.2
  let E : ℕ → ℝ := fun k ↦ (volume.real (ball x₀ R))⁻¹ * (w k).dirichletEnergy (hSeq k)
  let A₀ : ℝ := ⨍ z in ball x₀ R, ‖W1p.gradient h z‖ ^ p
  let M : ℕ → ℝ := fun k ↦ (p * C_m * E k + (ε k) ^ p) ^ (1 / p) + 1 / ((k : ℝ) + 1)
  have hM_pos : ∀ k, 0 < M k := fun k ↦ by
    have h1 : 0 ≤ (p * C_m * E k + (ε k) ^ p) ^ (1 / p) :=
      Real.rpow_nonneg (add_nonneg (mul_nonneg (by positivity) (hE_nn k))
        (Real.rpow_nonneg (hε k).le p)) _
    linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  have hM_lim : Tendsto M atTop (𝓝 ((C_m * A₀) ^ (1 / p))) := by
    have hεp_lim : Tendsto (fun k ↦ (ε k) ^ p) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ (ε k) ^ p) atTop (𝓝 ((0 : ℝ) ^ p)) :=
        (Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp hε_lim
      rwa [Real.zero_rpow hp0.ne'] at h1
    have hbase : Tendsto (fun k ↦ p * C_m * E k + (ε k) ^ p) atTop (𝓝 (C_m * A₀)) := by
      have h1 := (hE_lim.const_mul (p * C_m)).add hεp_lim
      have hval : p * C_m * (A₀ / p) + 0 = C_m * A₀ := by field_simp [hp0.ne']; ring
      rwa [hval] at h1
    have hrp : Tendsto (fun k ↦ (p * C_m * E k + (ε k) ^ p) ^ (1 / p)) atTop
        (𝓝 ((C_m * A₀) ^ (1 / p))) :=
      (Real.continuous_rpow_const
        (by positivity : 0 ≤ (1 : ℝ) / p)).continuousAt.tendsto.comp hbase
    simpa only [add_zero] using hrp.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hsup_all : ∀ k, ∀ x ∈ ball x₀ (R / 2), ‖∇ (hcl k) x‖ ≤ M k := fun k x hx ↦ by
    have hlo := subquadWeight_norm_rpow_le hp1 hp2 (hε k) (hδ k) (∇ (hcl k) x)
    have hnorm_p : ‖∇ (hcl k) x‖ ^ p ≤ p * C_m * E k + (ε k) ^ p := by
      have := mul_le_mul_of_nonneg_left (hMoser_k k x hx) hp0.le; linarith
    have hnorm_le : ‖∇ (hcl k) x‖ ≤ (p * C_m * E k + (ε k) ^ p) ^ (1 / p) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hnorm_p
        (by positivity : 0 ≤ (1 : ℝ) / p)
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
    dsimp only [M]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  exact smooth_pHarmonic_e1_e2_of_sup hp0 hCm_pos hR (fun k ↦ (happrox k).2.2.2) hweak hM_lim
    (Eventually.of_forall hsup_all) fun {ρ} hρ hρR ↦ Eventually.of_forall fun k ↦
      hDecay (w k) (subquadWeight_θLo hp1 hp2 (hε k) (hδ k)).le
        (subquadWeight_θHi hp1 hp2 (hε k) (hδ k)).le
        (subquadWeight_sq_abs_deriv_deriv_le hp1 hp2 (hε k) (hδ k))
        (happrox k).2.1 (classical_weak_eq_of_isWeakSol (happrox k).1 (happrox k).2.2.2)
        (by linarith : 0 < R / 4) (closedBall_subset_ball (by linarith)) (hM_pos k)
        (fun x hx ↦ hsup_all k x (ball_subset_ball (by linarith) hx)) hρ hρR

/-- Combined smooth-boundary `(E1)` and `(E2)` for all `1 < p < ∞`. -/
private lemma exists_smooth_pHarmonic_bounds {p : ℝ} (hp : 1 < p) :
    ∃ (C₁ β C₂ : ℝ), 0 < C₁ ∧ 0 < β ∧ β < 1 ∧ 0 < C₂ ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)]
        {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}, 0 < R →
        ∀ (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ))
          {h : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)},
        IsWeakPLaplaceDirichletSol
          (W1p.restrictL (U := ⟨ball x₀ R, isOpen_ball⟩) le_top
            (W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) φ)) 0 h →
        (∀ᵐ x ∂volume.restrict (ball x₀ (R / 2)),
          ‖W1p.gradient h x‖ ^ p ≤ C₁ * ⨍ z in ball x₀ R, ‖W1p.gradient h z‖ ^ p) ∧
        (∀ {ρ : ℝ}, 0 < ρ → ρ ≤ R / 4 →
          ⨍ x in ball x₀ ρ, ‖W1p.gradient h x - ⨍ z in ball x₀ ρ, W1p.gradient h z‖ ^ 2 ≤
            C₂ * (ρ / R) ^ β * (⨍ z in ball x₀ R, ‖W1p.gradient h z‖ ^ p) ^ (2 / p)) := by
  rcases le_or_gt 2 p with hp2 | hp2
  · exact exists_smooth_pHarmonic_bounds_superquad hp2
  · exact exists_smooth_pHarmonic_bounds_subquad hp hp2.le

end SmoothBoundaryEstimates

/-! ### 2. General Weak `p`-Harmonic `(E1)`, `(E2)`, and `(E2_p)` Estimates -/

section GeneralPHarmonicEstimates

variable {n : ℕ}

/-- Passing smooth-boundary `(E1)` and `(E2)` to general weak `p`-harmonic functions on compactly
contained balls `closedBall x₀ r ⊆ Ω`. -/
private lemma exists_pHarmonic_bounds_closedBall {p : ℝ} (hp : 1 < p) :
    ∃ (C₁ β C₂ : ℝ), 0 < C₁ ∧ 0 < β ∧ β < 1 ∧ 0 < C₂ ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} [Fact (1 ≤ ENNReal.ofReal p)]
        {u : W1p volume Ω (ENNReal.ofReal p)}, IsWeakPHarmonic u →
        ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}, 0 < r →
          closedBall x₀ r ⊆ (Ω : Set _) →
          (∀ᵐ x ∂volume.restrict (ball x₀ (r / 2)),
            ‖W1p.gradient u x‖ ^ p ≤ C₁ * ⨍ z in ball x₀ r, ‖W1p.gradient u z‖ ^ p) ∧
          (∀ {ρ : ℝ}, 0 < ρ → ρ ≤ r / 4 →
            ⨍ x in ball x₀ ρ, ‖W1p.gradient u x - ⨍ z in ball x₀ ρ, W1p.gradient u z‖ ^ 2 ≤
              C₂ * (ρ / r) ^ β * (⨍ z in ball x₀ r, ‖W1p.gradient u z‖ ^ p) ^ (2 / p)) := by
  obtain ⟨C₁, β, C₂, hC₁, hβ0, hβ1, hC₂, hsmooth⟩ := exists_smooth_pHarmonic_bounds (n := n) hp
  refine ⟨C₁, β, C₂, hC₁, hβ0, hβ1, hC₂, ?_⟩
  intro Ω _ u hu x₀ r hr hclosed
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  obtain ⟨φ, hSeq, hhSeq, hgrad_lim⟩ := exists_seq_smooth_pHarmonic_tendsto hp hu hr hclosed
  have hBΩ : (⟨ball x₀ r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) ≤ Ω :=
    ball_subset_closedBall.trans hclosed
  let uB : W1p volume ⟨ball x₀ r, isOpen_ball⟩ (ENNReal.ofReal p) :=
    W1p.restrictL (U := ⟨ball x₀ r, isOpen_ball⟩) hBΩ u
  have hvolr_pos : 0 < volume.real (ball x₀ r) := measureReal_ball_pos volume x₀ hr
  have hBr_fin : volume (ball x₀ r) ≠ ∞ := measure_ball_lt_top.ne
  have huB_ae : (W1p.gradient uB : _ → EuclideanSpace ℝ (Fin (n + 1)))
      =ᵐ[volume.restrict (ball x₀ r)] (W1p.gradient u : _ → EuclideanSpace ℝ (Fin (n + 1))) :=
    W1p.gradient_restrictL_ae hBΩ u
  have hweak : ∀ G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      AEStronglyMeasurable G (volume.restrict (ball x₀ r)) →
      (∃ C, ∀ᵐ x ∂volume.restrict (ball x₀ r), ‖G x‖ ≤ C) →
      Tendsto (fun k ↦ ∫ x in ball x₀ r, ⟪W1p.gradient (hSeq k) x, G x⟫_ℝ) atTop
        (𝓝 (∫ x in ball x₀ r, ⟪W1p.gradient uB x, G x⟫_ℝ)) := fun G hGm hGC ↦
    tendsto_integral_inner_of_tendsto_Lp hvolr_pos hBr_fin hp hgrad_lim hGm hGC
  let Ak : ℕ → ℝ := fun k ↦ ⨍ z in ball x₀ r, ‖W1p.gradient (hSeq k) z‖ ^ p
  let A₀ : ℝ := ⨍ z in ball x₀ r, ‖W1p.gradient uB z‖ ^ p
  have hA₀_eq : A₀ = ⨍ z in ball x₀ r, ‖W1p.gradient u z‖ ^ p :=
    average_congr (huB_ae.mono fun z hz ↦ by dsimp only; rw [hz])
  have hAk_eq : ∀ k, Ak k = (volume.real (ball x₀ r))⁻¹ * ‖W1p.gradient (hSeq k)‖ ^ p := fun k ↦ by
    dsimp only [Ak]
    rw [setAverage_eq, smul_eq_mul]
    congr 1
    simpa only [ENNReal.toReal_ofReal hp0.le, Opens.coe_mk] using
      Lp.integral_norm_rpow_eq_norm_rpow hp_ne ENNReal.ofReal_ne_top (W1p.gradient (hSeq k))
  have hA₀_norm : A₀ = (volume.real (ball x₀ r))⁻¹ * ‖W1p.gradient uB‖ ^ p := by
    dsimp only [A₀]
    rw [setAverage_eq, smul_eq_mul]
    congr 1
    simpa only [ENNReal.toReal_ofReal hp0.le, Opens.coe_mk] using
      Lp.integral_norm_rpow_eq_norm_rpow hp_ne ENNReal.ofReal_ne_top (W1p.gradient uB)
  have hAk_lim : Tendsto Ak atTop (𝓝 A₀) := by
    rw [show Ak = fun k ↦ (volume.real (ball x₀ r))⁻¹ * ‖W1p.gradient (hSeq k)‖ ^ p from
      funext hAk_eq, hA₀_norm]
    exact (((Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp
      (continuous_norm.continuousAt.tendsto.comp hgrad_lim)).const_mul _)
  have hA₀_nn : 0 ≤ A₀ := by
    rw [hA₀_norm]
    exact mul_nonneg (inv_nonneg.mpr hvolr_pos.le) (Real.rpow_nonneg (norm_nonneg _) p)
  let M : ℕ → ℝ := fun k ↦ (C₁ * Ak k) ^ (1 / p)
  let M₀ : ℝ := (C₁ * A₀) ^ (1 / p)
  have hM₀_nn : 0 ≤ M₀ := Real.rpow_nonneg (mul_nonneg hC₁.le hA₀_nn) _
  have hM_lim : Tendsto M atTop (𝓝 M₀) :=
    (Real.continuous_rpow_const (by positivity : 0 ≤ (1 : ℝ) / p)).continuousAt.tendsto.comp
      (hAk_lim.const_mul C₁)
  have hMk_ae : ∀ k, ∀ᵐ x ∂volume.restrict (ball x₀ (r / 2)),
      ‖W1p.gradient (hSeq k) x‖ ≤ M k := fun k ↦ by
    filter_upwards [(hsmooth hr (φ k) (hhSeq k)).1] with x hx
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hx
      (by positivity : 0 ≤ (1 : ℝ) / p)
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
  have hE1_uB : ∀ᵐ x ∂volume.restrict (ball x₀ (r / 2)), ‖W1p.gradient uB x‖ ≤ M₀ :=
    ae_norm_le_of_tendsto_integral_inner (ball_subset_ball (by linarith)) measurableSet_ball
      hBr_fin (Lp.aestronglyMeasurable (W1p.gradient uB)) hweak
      (fun k ↦ (Lp.aestronglyMeasurable (W1p.gradient (hSeq k))).mono_measure
        (Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl))
      hM₀_nn hM_lim (Eventually.of_forall hMk_ae)
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) huB_ae,
      hE1_uB] with x hxu hx
    rw [← hxu, ← hA₀_eq]
    have h1 := Real.rpow_le_rpow (norm_nonneg _) hx hp0.le
    dsimp only [M₀] at h1
    rwa [← Real.rpow_mul (mul_nonneg hC₁.le hA₀_nn), one_div_mul_cancel hp0.ne',
      Real.rpow_one] at h1
  · intro ρ hρ hρr
    have hρ_half : ball x₀ ρ ⊆ ball x₀ (r / 2) := ball_subset_ball (by linarith)
    have hρ_r : ball x₀ ρ ⊆ ball x₀ r := ball_subset_ball (by linarith)
    have hL_lim : Tendsto (fun k ↦ C₂ * (ρ / r) ^ β * (Ak k) ^ (2 / p)) atTop
        (𝓝 (C₂ * (ρ / r) ^ β * A₀ ^ (2 / p))) :=
      ((Real.continuous_rpow_const (by positivity : 0 ≤ (2 : ℝ) / p)).continuousAt.tendsto.comp
        hAk_lim).const_mul (C₂ * (ρ / r) ^ β)
    have hE2_uB := setAverage_norm_sub_sq_le_of_tendsto_integral_inner hρ_r measurableSet_ball
      hBr_fin (measureReal_ball_pos volume x₀ hρ) (Lp.aestronglyMeasurable (W1p.gradient uB)) hweak
      (fun k ↦ (Lp.aestronglyMeasurable (W1p.gradient (hSeq k))).mono_measure
        (Measure.restrict_mono hρ_r le_rfl))
      hM₀_nn (Eventually.of_forall fun k ↦ ae_restrict_of_ae_restrict_of_subset hρ_half (hMk_ae k))
      (ae_restrict_of_ae_restrict_of_subset hρ_half hE1_uB) hL_lim
      (Eventually.of_forall fun k ↦ (hsmooth hr (φ k) (hhSeq k)).2 hρ hρr)
    have huB_ρ : (W1p.gradient uB : _ → EuclideanSpace ℝ (Fin (n + 1)))
        =ᵐ[volume.restrict (ball x₀ ρ)] (W1p.gradient u : _ → EuclideanSpace ℝ (Fin (n + 1))) :=
      ae_restrict_of_ae_restrict_of_subset hρ_r huB_ae
    have havg_eq : ⨍ z in ball x₀ ρ, W1p.gradient uB z = ⨍ z in ball x₀ ρ, W1p.gradient u z :=
      average_congr huB_ρ
    have hlhs_eq : ⨍ x in ball x₀ ρ, ‖W1p.gradient uB x - ⨍ z in ball x₀ ρ, W1p.gradient uB z‖ ^ 2 =
        ⨍ x in ball x₀ ρ, ‖W1p.gradient u x - ⨍ z in ball x₀ ρ, W1p.gradient u z‖ ^ 2 :=
      average_congr (huB_ρ.mono fun x hx ↦ by dsimp only; rw [hx, havg_eq])
    rwa [hlhs_eq, hA₀_eq] at hE2_uB

/-- Integrability of `‖∇u‖^p` on any subset `s ⊆ Ω` for `u ∈ W^{1,p}(Ω)`. -/
private lemma integrableOn_norm_gradient_rpow_of_subset
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {p : ℝ} (hp0 : 0 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (u : W1p volume Ω (ENNReal.ofReal p))
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hs : s ⊆ (Ω : Set _)) :
    IntegrableOn (fun z ↦ ‖W1p.gradient u z‖ ^ p) s volume := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hΩ : IntegrableOn (fun z ↦ ‖W1p.gradient u z‖ ^ p) (Ω : Set _) volume := by
    change Integrable (fun z ↦ ‖W1p.gradient u z‖ ^ p) (volume.restrict (Ω : Set _))
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      (Lp.memLp (W1p.gradient u)).integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
  exact hΩ.mono_set hs

/-- **(E1) Interior `L^∞` gradient bound for weak `p`-harmonic functions (`1 < p < ∞`).**
There exists a universal constant `C(n, p) > 0` such that for every weak `p`-harmonic function
`u ∈ W^{1,p}(Ω)` and every open ball `ball x₀ R ⊆ Ω` (`R > 0`),
`‖∇u(x)‖^p ≤ C * ⨍_{B_R(x₀)} ‖∇u‖^p` for a.e. `x ∈ B_{R/2}(x₀)`. -/
theorem exists_pHarmonic_grad_rpow_le_setAverage {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} [Fact (1 ≤ ENNReal.ofReal p)]
        {u : W1p volume Ω (ENNReal.ofReal p)}, IsWeakPHarmonic u →
        ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}, 0 < R →
          ball x₀ R ⊆ (Ω : Set _) →
          ∀ᵐ x ∂volume.restrict (ball x₀ (R / 2)),
            ‖W1p.gradient u x‖ ^ p ≤ C * ⨍ z in ball x₀ R, ‖W1p.gradient u z‖ ^ p := by
  obtain ⟨C₁, _, _, hC₁, _, _, _, hcl⟩ := exists_pHarmonic_bounds_closedBall (n := n) hp
  refine ⟨C₁, hC₁, fun {Ω} _ {u} hu {x₀ R} hR hRΩ ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hint_R : IntegrableOn (fun z ↦ ‖W1p.gradient u z‖ ^ p) (ball x₀ R) volume :=
    integrableOn_norm_gradient_rpow_of_subset hp0 u hRΩ
  let rseq : ℕ → ℝ := fun m ↦ (1 - 1 / ((m : ℝ) + 2)) * R
  have hrseq_pos : ∀ m, 0 < rseq m := fun m ↦ by
    have h1 : (1 : ℝ) / ((m : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    dsimp only [rseq]; exact mul_pos (sub_pos.mpr h1) hR
  have hrseq_lt : ∀ m, rseq m < R := fun m ↦ by
    have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    dsimp only [rseq]; nlinarith
  have hrseq_mono : Monotone rseq := fun a b hab ↦ by
    dsimp only [rseq]
    have h1 : (1 : ℝ) / ((b : ℝ) + 2) ≤ 1 / ((a : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    nlinarith
  have hrseq_lim : Tendsto rseq atTop (𝓝 R) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
        have heq : (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) =
            (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) ∘ (· + 1) := by
          ext m; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
        rw [heq]
        exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      exact tendsto_const_nhds.sub h0
    simpa only [sub_zero, one_mul] using h1.mul_const R
  have hball_k : ∀ k : ℕ, ∀ᵐ x ∂volume.restrict (ball x₀ (rseq k / 2)),
      ‖W1p.gradient u x‖ ^ p ≤ C₁ * ⨍ z in ball x₀ R, ‖W1p.gradient u z‖ ^ p := fun k ↦ by
    have h_all : ∀ᵐ x ∂volume.restrict (ball x₀ (rseq k / 2)), ∀ m : ℕ, k ≤ m →
        ‖W1p.gradient u x‖ ^ p ≤
          C₁ * ((R / rseq m) ^ (n + 1) * ⨍ z in ball x₀ R, ‖W1p.gradient u z‖ ^ p) := by
      rw [ae_all_iff]; intro m; rw [ae_all_iff]; intro hkm
      have hsub : ball x₀ (rseq k / 2) ⊆ ball x₀ (rseq m / 2) :=
        ball_subset_ball (by linarith [hrseq_mono hkm])
      have hstep := (hcl hu (hrseq_pos m) ((closedBall_subset_ball (hrseq_lt m)).trans hRΩ)).1
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hstep] with x hx
      have havg : ⨍ z in ball x₀ (rseq m), ‖W1p.gradient u z‖ ^ p ≤
          (R / rseq m) ^ (n + 1) * ⨍ z in ball x₀ R, ‖W1p.gradient u z‖ ^ p := by
        simpa only [finrank_euclideanSpace_fin] using
          Measure.setAverage_ball_le_div_pow_mul_setAverage_ball volume
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (hrseq_pos m).le
            (ball_subset_ball (hrseq_lt m).le) hint_R
      exact hx.trans (mul_le_mul_of_nonneg_left havg hC₁.le)
    filter_upwards [h_all] with x hx
    have hrat_lim : Tendsto (fun m ↦ C₁ * ((R / rseq m) ^ (n + 1) *
        ⨍ z in ball x₀ R, ‖W1p.gradient u z‖ ^ p)) atTop
        (𝓝 (C₁ * ⨍ z in ball x₀ R, ‖W1p.gradient u z‖ ^ p)) := by
      have h1 : Tendsto (fun m ↦ (R / rseq m) ^ (n + 1)) atTop (𝓝 ((R / R) ^ (n + 1))) :=
        ((tendsto_const_nhds.div hrseq_lim hR.ne').pow (n + 1))
      rw [div_self hR.ne', one_pow] at h1
      simpa only [one_mul] using
        (h1.mul_const (⨍ z in ball x₀ R, ‖W1p.gradient u z‖ ^ p)).const_mul C₁
    exact ge_of_tendsto hrat_lim (eventually_atTop.mpr ⟨k, fun m hm ↦ hx m hm⟩)
  have hunion : ball x₀ (R / 2) = ⋃ k : ℕ, ball x₀ (rseq k / 2) := by
    refine Subset.antisymm (fun x hx ↦ ?_)
      (iUnion_subset fun k ↦ ball_subset_ball (by linarith [hrseq_lt k]))
    rw [mem_ball] at hx
    have hgap : 0 < R / 2 - dist x x₀ := by linarith
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos (by linarith : 0 < 2 * (R / 2 - dist x x₀)) hR)
    refine mem_iUnion.mpr ⟨k, mem_ball.mpr ?_⟩
    have hlt : 1 / ((k : ℝ) + 2) < 2 * (R / 2 - dist x x₀) / R := by
      have hle : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact hle.trans_lt hk
    have hmul : 1 / ((k : ℝ) + 2) * R < 2 * (R / 2 - dist x x₀) :=
      (lt_div_iff₀ hR).mp hlt
    dsimp only [rseq]; linarith
  rw [hunion, ae_restrict_iUnion_iff]
  exact hball_k

/-- **(E2) Interior `L²` Campanato gradient excess decay for weak `p`-harmonic functions
(`1 < p < ∞`).** There exist `β ∈ (0, 1)` and `C > 0` depending only on `(n, p)` such that for
every weak `p`-harmonic `u ∈ W^{1,p}(Ω)`, every `ball x₀ R ⊆ Ω` (`R > 0`), and every
`0 < ρ ≤ R / 2`,
`⨍_{B_ρ(x₀)} ‖∇u - (∇u)_{B_ρ}‖^2 ≤ C * (ρ / R)^β * (⨍_{B_R(x₀)} ‖∇u‖^p)^(2/p)`. -/
theorem exists_pHarmonic_grad_excess_sq_le {p : ℝ} (hp : 1 < p) :
    ∃ (β C : ℝ), 0 < β ∧ β < 1 ∧ 0 < C ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} [Fact (1 ≤ ENNReal.ofReal p)]
        {u : W1p volume Ω (ENNReal.ofReal p)}, IsWeakPHarmonic u →
        ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}, 0 < R →
          ball x₀ R ⊆ (Ω : Set _) →
          ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ R / 2 →
            ⨍ x in ball x₀ ρ, ‖W1p.gradient u x - ⨍ z in ball x₀ ρ, W1p.gradient u z‖ ^ 2 ≤
              C * (ρ / R) ^ β * (⨍ z in ball x₀ R, ‖W1p.gradient u z‖ ^ p) ^ (2 / p) := by
  obtain ⟨C₁, β, C₂, hC₁, hβ0, hβ1, hC₂, hcl⟩ := exists_pHarmonic_bounds_closedBall (n := n) hp
  obtain ⟨C_e1, hCe1, hE1⟩ := exists_pHarmonic_grad_rpow_le_setAverage (n := n) hp
  set C : ℝ := max C₂ ((8 : ℝ) ^ β * C_e1 ^ (2 / p))
  have hC : 0 < C := lt_of_lt_of_le hC₂ (le_max_left _ _)
  refine ⟨β, C, hβ0, hβ1, hC, fun {Ω} _ {u} hu {x₀ R} hR hRΩ {ρ} hρ hρR ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  set A := ⨍ z in ball x₀ R, ‖W1p.gradient u z‖ ^ p
  have hA_nn : 0 ≤ A := by
    rw [show A = (volume.real (ball x₀ R))⁻¹ * ∫ z in ball x₀ R, ‖W1p.gradient u z‖ ^ p by
      dsimp only [A]; rw [setAverage_eq, smul_eq_mul]]
    exact mul_nonneg (inv_nonneg.mpr (measureReal_ball_pos volume x₀ hR).le)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
  rcases le_or_gt ρ (R / 8) with hsmall | hlarge
  · have hint_R : IntegrableOn (fun z ↦ ‖W1p.gradient u z‖ ^ p) (ball x₀ R) volume :=
      integrableOn_norm_gradient_rpow_of_subset hp0 u hRΩ
    let rseq : ℕ → ℝ := fun m ↦ (1 - 1 / ((m : ℝ) + 3)) * R
    have hrseq_pos : ∀ m, 0 < rseq m := fun m ↦ by
      have h1 : (1 : ℝ) / ((m : ℝ) + 3) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      dsimp only [rseq]; exact mul_pos (sub_pos.mpr h1) hR
    have hrseq_lt : ∀ m, rseq m < R := fun m ↦ by
      have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 3) := by positivity
      dsimp only [rseq]; nlinarith
    have hρ_le_r4 : ∀ m, ρ ≤ rseq m / 4 := fun m ↦ by
      have h1 : (1 : ℝ) / ((m : ℝ) + 3) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      dsimp only [rseq]; nlinarith
    have hrseq_lim : Tendsto rseq atTop (𝓝 R) := by
      have h1 : Tendsto (fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 3)) atTop (𝓝 (1 - 0)) := by
        have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 3)) atTop (𝓝 0) := by
          have heq : (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 3)) =
              (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) ∘ (· + 2) := by
            ext m; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]; ring
          rw [heq]
          exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
        exact tendsto_const_nhds.sub h0
      simpa only [sub_zero, one_mul] using h1.mul_const R
    have hstep : ∀ m,
        ⨍ x in ball x₀ ρ, ‖W1p.gradient u x - ⨍ z in ball x₀ ρ, W1p.gradient u z‖ ^ 2 ≤
          C₂ * (ρ / rseq m) ^ β * ((R / rseq m) ^ (n + 1) * A) ^ (2 / p) := fun m ↦ by
      have h1 := (hcl hu (hrseq_pos m) ((closedBall_subset_ball (hrseq_lt m)).trans hRΩ)).2
        hρ (hρ_le_r4 m)
      have havg : ⨍ z in ball x₀ (rseq m), ‖W1p.gradient u z‖ ^ p ≤ (R / rseq m) ^ (n + 1) * A := by
        simpa only [finrank_euclideanSpace_fin] using
          Measure.setAverage_ball_le_div_pow_mul_setAverage_ball volume
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (hrseq_pos m).le
            (ball_subset_ball (hrseq_lt m).le) hint_R
      have havg_nn : 0 ≤ ⨍ z in ball x₀ (rseq m), ‖W1p.gradient u z‖ ^ p := by
        rw [setAverage_eq, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr (measureReal_ball_pos volume x₀ (hrseq_pos m)).le)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow havg_nn havg (by positivity))
        (mul_nonneg hC₂.le (Real.rpow_nonneg (div_pos hρ (hrseq_pos m)).le _)))
    have hlim : Tendsto (fun m ↦ C₂ * (ρ / rseq m) ^ β * ((R / rseq m) ^ (n + 1) * A) ^ (2 / p))
        atTop (𝓝 (C₂ * (ρ / R) ^ β * A ^ (2 / p))) := by
      have h1 : Tendsto (fun m ↦ (ρ / rseq m) ^ β) atTop (𝓝 ((ρ / R) ^ β)) :=
        (Real.continuous_rpow_const hβ0.le).continuousAt.tendsto.comp
          (tendsto_const_nhds.div hrseq_lim hR.ne')
      have h2 : Tendsto (fun m ↦ ((R / rseq m) ^ (n + 1) * A) ^ (2 / p)) atTop
          (𝓝 (A ^ (2 / p))) := by
        have h3 : Tendsto (fun m ↦ (R / rseq m) ^ (n + 1) * A) atTop (𝓝 ((R / R) ^ (n + 1) * A)) :=
          ((tendsto_const_nhds.div hrseq_lim hR.ne').pow (n + 1)).mul_const A
        rw [div_self hR.ne', one_pow, one_mul] at h3
        exact (Real.continuous_rpow_const
          (by positivity : 0 ≤ (2 : ℝ) / p)).continuousAt.tendsto.comp h3
      exact (h1.const_mul C₂).mul h2
    have hle := ge_of_tendsto hlim (Eventually.of_forall hstep)
    exact hle.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (Real.rpow_nonneg hA_nn _))
  · have hE1_ρ : ∀ᵐ x ∂volume.restrict (ball x₀ ρ), ‖W1p.gradient u x‖ ^ p ≤ C_e1 * A :=
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hρR) (hE1 hu hR hRΩ)
    have hE1_norm : ∀ᵐ x ∂volume.restrict (ball x₀ ρ),
        ‖W1p.gradient u x‖ ≤ (C_e1 * A) ^ (1 / p) := by
      filter_upwards [hE1_ρ] with x hx
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hx
        (by positivity : 0 ≤ (1 : ℝ) / p)
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
    have hE1_sq : ∀ᵐ x ∂volume.restrict (ball x₀ ρ),
        ‖W1p.gradient u x‖ ^ 2 ≤ (C_e1 * A) ^ (2 / p) := by
      filter_upwards [hE1_ρ] with x hx
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hx
        (by positivity : 0 ≤ (2 : ℝ) / p)
      rw [← Real.rpow_mul (norm_nonneg _),
        show p * (2 / p) = (2 : ℕ) by push_cast; field_simp [hp0.ne'],
        Real.rpow_natCast] at h1
      exact h1
    have hρ_fin : volume (ball x₀ ρ) ≠ ∞ := measure_ball_lt_top.ne
    have hρ_pos : 0 < volume.real (ball x₀ ρ) := measureReal_ball_pos volume x₀ hρ
    have hu_meas : AEStronglyMeasurable (W1p.gradient u : _ → EuclideanSpace ℝ (Fin (n + 1)))
        (volume.restrict (ball x₀ ρ)) :=
      (Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
        (Measure.restrict_mono ((ball_subset_ball (by linarith)).trans hRΩ) le_rfl)
    have hint_g : IntegrableOn (W1p.gradient u : _ → EuclideanSpace ℝ (Fin (n + 1)))
        (ball x₀ ρ) volume :=
      (integrableOn_const (C := (C_e1 * A) ^ (1 / p)) (hs := hρ_fin)).mono' hu_meas hE1_norm
    have hint_sq : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ 2) (ball x₀ ρ) volume := by
      refine (integrableOn_const (C := (C_e1 * A) ^ (2 / p)) (hs := hρ_fin)).mono'
        (hu_meas.norm.pow 2) ?_
      filter_upwards [hE1_sq] with x hx
      rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hproj : ⨍ x in ball x₀ ρ, ‖W1p.gradient u x - ⨍ z in ball x₀ ρ, W1p.gradient u z‖ ^ 2 ≤
        ⨍ x in ball x₀ ρ, ‖W1p.gradient u x‖ ^ 2 := by
      have hle_int := setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq
        (μ := volume) (s := ball x₀ ρ) (f := (W1p.gradient u : _ → EuclideanSpace ℝ (Fin (n + 1))))
        hρ_fin hint_g (c := 0) (by simpa only [sub_zero] using hint_sq)
      simp only [sub_zero] at hle_int
      have hL : ⨍ x in ball x₀ ρ, ‖W1p.gradient u x - ⨍ z in ball x₀ ρ, W1p.gradient u z‖ ^ 2 =
          (volume.real (ball x₀ ρ))⁻¹ *
            ∫ x in ball x₀ ρ, ‖W1p.gradient u x - ⨍ z in ball x₀ ρ, W1p.gradient u z‖ ^ 2 := by
        rw [setAverage_eq, smul_eq_mul]
      have hR' : ⨍ x in ball x₀ ρ, ‖W1p.gradient u x‖ ^ 2 =
          (volume.real (ball x₀ ρ))⁻¹ * ∫ x in ball x₀ ρ, ‖W1p.gradient u x‖ ^ 2 := by
        rw [setAverage_eq, smul_eq_mul]
      rw [hL, hR']
      exact mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hρ_pos.le)
    have havg_sq : ⨍ x in ball x₀ ρ, ‖W1p.gradient u x‖ ^ 2 ≤ (C_e1 * A) ^ (2 / p) := by
      rw [setAverage_eq, smul_eq_mul]
      calc (volume.real (ball x₀ ρ))⁻¹ * ∫ x in ball x₀ ρ, ‖W1p.gradient u x‖ ^ 2
          ≤ (volume.real (ball x₀ ρ))⁻¹ * ∫ _ in ball x₀ ρ, (C_e1 * A) ^ (2 / p) :=
            mul_le_mul_of_nonneg_left
              (integral_mono_ae hint_sq (integrableOn_const (hs := hρ_fin)) hE1_sq)
              (inv_nonneg.mpr hρ_pos.le)
        _ = (C_e1 * A) ^ (2 / p) := by
            rw [setIntegral_const, smul_eq_mul, inv_mul_cancel_left₀ hρ_pos.ne']
    have h1le : 1 ≤ (8 : ℝ) ^ β * (ρ / R) ^ β := by
      have hrat : (1 / 8 : ℝ) ≤ ρ / R := (le_div_iff₀ hR).mpr (by linarith)
      calc (1 : ℝ) = (8 : ℝ) ^ β * (1 / 8 : ℝ) ^ β := by
            rw [← Real.mul_rpow (by positivity) (by positivity),
              show (8 : ℝ) * (1 / 8) = 1 by norm_num, Real.one_rpow]
        _ ≤ (8 : ℝ) ^ β * (ρ / R) ^ β :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hrat hβ0.le)
              (by positivity)
    calc ⨍ x in ball x₀ ρ, ‖W1p.gradient u x - ⨍ z in ball x₀ ρ, W1p.gradient u z‖ ^ 2
        ≤ (C_e1 * A) ^ (2 / p) := hproj.trans havg_sq
      _ = 1 * (C_e1 ^ (2 / p) * A ^ (2 / p)) := by
          rw [one_mul, Real.mul_rpow hCe1.le hA_nn]
      _ ≤ ((8 : ℝ) ^ β * (ρ / R) ^ β) * (C_e1 ^ (2 / p) * A ^ (2 / p)) :=
          mul_le_mul_of_nonneg_right h1le (by positivity)
      _ = ((8 : ℝ) ^ β * C_e1 ^ (2 / p)) * (ρ / R) ^ β * A ^ (2 / p) := by ring
      _ ≤ C * (ρ / R) ^ β * A ^ (2 / p) := by
          gcongr; exact le_max_right _ _

/-- **(E2_p) Interior `L^p` Campanato gradient excess decay for weak `p`-harmonic functions
(`1 < p < ∞`).** There exist `α ∈ (0, 1)` and `C > 0` depending only on `(n, p)` such that for
every weak `p`-harmonic `u ∈ W^{1,p}(Ω)`, every `ball x₀ R ⊆ Ω` (`R > 0`), and every
`0 < ρ ≤ R`,
`⨍_{B_ρ(x₀)} ‖∇u - (∇u)_{B_ρ}‖^p ≤ C * (ρ / R)^α * ⨍_{B_R(x₀)} ‖∇u‖^p`. -/
theorem exists_pHarmonic_grad_excess_rpow_le {p : ℝ} (hp : 1 < p) :
    ∃ (α C : ℝ), 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} [Fact (1 ≤ ENNReal.ofReal p)]
        {u : W1p volume Ω (ENNReal.ofReal p)}, IsWeakPHarmonic u →
        ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}, 0 < R →
          ball x₀ R ⊆ (Ω : Set _) →
          ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ R →
            ⨍ x in ball x₀ ρ, ‖W1p.gradient u x - ⨍ z in ball x₀ ρ, W1p.gradient u z‖ ^ p ≤
              C * (ρ / R) ^ α * ⨍ z in ball x₀ R, ‖W1p.gradient u z‖ ^ p := by
  obtain ⟨C₁, hC₁, hE1⟩ := exists_pHarmonic_grad_rpow_le_setAverage (n := n) hp
  obtain ⟨β, C₂, hβ0, hβ1, hC₂, hE2⟩ := exists_pHarmonic_grad_excess_sq_le (n := n) hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  set α : ℝ := min β (β * p / 2)
  have hα0 : 0 < α := lt_min hβ0 (by positivity)
  have hα1 : α < 1 := lt_of_le_of_lt (min_le_left _ _) hβ1
  set C_small : ℝ := max (C₂ ^ (p / 2)) ((2 : ℝ) ^ (p - 2) * C₁ ^ ((p - 2) / p) * C₂)
  set C_large : ℝ := (2 : ℝ) ^ p * (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ α
  set C : ℝ := max C_small C_large
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < C_large) (le_max_right _ _)
  refine ⟨α, C, hα0, hα1, hC, fun {Ω} _ {u} hu {x₀ R} hR hRΩ {ρ} hρ hρR ↦ ?_⟩
  set A := ⨍ z in ball x₀ R, ‖W1p.gradient u z‖ ^ p
  set ξ := ⨍ z in ball x₀ ρ, W1p.gradient u z
  have hA_nn : 0 ≤ A := by
    rw [show A = (volume.real (ball x₀ R))⁻¹ * ∫ z in ball x₀ R, ‖W1p.gradient u z‖ ^ p by
      dsimp only [A]; rw [setAverage_eq, smul_eq_mul]]
    exact mul_nonneg (inv_nonneg.mpr (measureReal_ball_pos volume x₀ hR).le)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
  have hρ_pos : 0 < volume.real (ball x₀ ρ) := measureReal_ball_pos volume x₀ hρ
  have hρ_fin : volume (ball x₀ ρ) ≠ ∞ := measure_ball_lt_top.ne
  have hint_R : IntegrableOn (fun z ↦ ‖W1p.gradient u z‖ ^ p) (ball x₀ R) volume :=
    integrableOn_norm_gradient_rpow_of_subset hp0 u hRΩ
  have hu_meas : AEStronglyMeasurable (W1p.gradient u : _ → EuclideanSpace ℝ (Fin (n + 1)))
      (volume.restrict (ball x₀ ρ)) :=
    (Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
      (Measure.restrict_mono ((ball_subset_ball hρR).trans hRΩ) le_rfl)
  have hdiff_meas : AEStronglyMeasurable (fun x ↦ ‖W1p.gradient u x - ξ‖)
      (volume.restrict (ball x₀ ρ)) :=
    (hu_meas.sub aestronglyMeasurable_const).norm
  rcases le_or_gt ρ (R / 2) with hsmall | hlarge
  · have hE2_ρ : ⨍ x in ball x₀ ρ, ‖W1p.gradient u x - ξ‖ ^ 2 ≤
        C₂ * (ρ / R) ^ β * A ^ (2 / p) := hE2 hu hR hRΩ hρ hsmall
    have hrat_le1 : ρ / R ≤ 1 := (div_le_one hR).mpr hρR
    have hE1_ρ : ∀ᵐ x ∂volume.restrict (ball x₀ ρ), ‖W1p.gradient u x‖ ≤ (C₁ * A) ^ (1 / p) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hsmall)
        (hE1 hu hR hRΩ)] with x hx
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hx
        (by positivity : 0 ≤ (1 : ℝ) / p)
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
    set M := (C₁ * A) ^ (1 / p)
    have hM_nn : 0 ≤ M := Real.rpow_nonneg (mul_nonneg hC₁.le hA_nn) _
    have hξ_le : ‖ξ‖ ≤ M := by
      dsimp only [ξ]
      rw [setAverage_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
      have hint_g : IntegrableOn (fun z ↦ ‖W1p.gradient u z‖) (ball x₀ ρ) volume :=
        (integrableOn_const (C := M) (hs := hρ_fin)).mono' hu_meas.norm
          (hE1_ρ.mono fun z hz ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)])
      calc (volume.real (ball x₀ ρ))⁻¹ * ‖∫ z in ball x₀ ρ, W1p.gradient u z‖
          ≤ (volume.real (ball x₀ ρ))⁻¹ * ∫ z in ball x₀ ρ, ‖W1p.gradient u z‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
              (inv_nonneg.mpr hρ_pos.le)
        _ ≤ (volume.real (ball x₀ ρ))⁻¹ * ∫ _ in ball x₀ ρ, M :=
            mul_le_mul_of_nonneg_left
              (integral_mono_ae hint_g (integrableOn_const (hs := hρ_fin)) hE1_ρ)
              (inv_nonneg.mpr hρ_pos.le)
        _ = M := by rw [setIntegral_const, smul_eq_mul, inv_mul_cancel_left₀ hρ_pos.ne']
    have hdiff_le : ∀ᵐ x ∂volume.restrict (ball x₀ ρ), ‖W1p.gradient u x - ξ‖ ≤ 2 * M := by
      filter_upwards [hE1_ρ] with x hx
      calc ‖W1p.gradient u x - ξ‖
          ≤ ‖W1p.gradient u x‖ + ‖ξ‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add hx hξ_le
        _ = 2 * M := by ring
    have hint_sq : IntegrableOn (fun x ↦ ‖W1p.gradient u x - ξ‖ ^ 2) (ball x₀ ρ) volume := by
      refine (integrableOn_const (C := (2 * M) ^ 2) (hs := hρ_fin)).mono' (hdiff_meas.pow 2) ?_
      filter_upwards [hdiff_le] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    rcases lt_or_ge p 2 with hp2 | hp2
    · have hhold := setAverage_rpow_le_rpow_setAverage hρ_pos hρ_fin hp0 hp2
        hdiff_meas (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hint_sq.congr (Eventually.of_forall fun _ ↦ (Real.rpow_two _).symm))
      simp only [Real.rpow_two] at hhold
      have hpow_le : (⨍ x in ball x₀ ρ, ‖W1p.gradient u x - ξ‖ ^ 2) ^ (p / 2) ≤
          (C₂ * (ρ / R) ^ β * A ^ (2 / p)) ^ (p / 2) :=
        Real.rpow_le_rpow (by
          rw [setAverage_eq, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr hρ_pos.le) (integral_nonneg fun _ ↦ sq_nonneg _))
          hE2_ρ (half_pos hp0).le
      have hrhs_eq : (C₂ * (ρ / R) ^ β * A ^ (2 / p)) ^ (p / 2) =
          C₂ ^ (p / 2) * (ρ / R) ^ (β * p / 2) * A := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hA_nn _),
          Real.mul_rpow hC₂.le (by positivity),
          ← Real.rpow_mul (div_pos hρ hR).le, ← Real.rpow_mul hA_nn,
          show β * (p / 2) = β * p / 2 by ring,
          show 2 / p * (p / 2) = 1 by field_simp [hp0.ne'], Real.rpow_one]
      have hrat_mono : (ρ / R) ^ (β * p / 2) ≤ (ρ / R) ^ α :=
        Real.rpow_le_rpow_of_exponent_ge (div_pos hρ hR) hrat_le1 (min_le_right _ _)
      calc ⨍ x in ball x₀ ρ, ‖W1p.gradient u x - ξ‖ ^ p
          ≤ C₂ ^ (p / 2) * (ρ / R) ^ (β * p / 2) * A := (hhold.trans hpow_le).trans_eq hrhs_eq
        _ ≤ C * (ρ / R) ^ α * A := by
            gcongr
            exact (le_max_left _ _).trans (le_max_left _ _)
    · have hpt : ∀ᵐ x ∂volume.restrict (ball x₀ ρ),
          ‖W1p.gradient u x - ξ‖ ^ p ≤ (2 * M) ^ (p - 2) * ‖W1p.gradient u x - ξ‖ ^ 2 := by
        filter_upwards [hdiff_le] with x hx
        set d := ‖W1p.gradient u x - ξ‖
        rcases eq_or_lt_of_le (show 0 ≤ d from norm_nonneg _) with hd0 | hd_pos
        · rw [← hd0, Real.zero_rpow hp0.ne', zero_pow (by norm_num : 2 ≠ 0), mul_zero]
        · have hsplit : d ^ p = d ^ (p - 2) * d ^ 2 := by
            rw [← Real.rpow_natCast d 2, ← Real.rpow_add hd_pos]; congr 1; push_cast; ring
          rw [hsplit]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hd_pos.le hx (sub_nonneg.mpr hp2)) (sq_nonneg d)
      have hint_p : IntegrableOn (fun x ↦ ‖W1p.gradient u x - ξ‖ ^ p) (ball x₀ ρ) volume := by
        refine (hint_sq.const_mul ((2 * M) ^ (p - 2))).mono'
          ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable hdiff_meas) ?_
        filter_upwards [hpt] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
        exact hx
      have havg_le : ⨍ x in ball x₀ ρ, ‖W1p.gradient u x - ξ‖ ^ p ≤
          (2 * M) ^ (p - 2) * ⨍ x in ball x₀ ρ, ‖W1p.gradient u x - ξ‖ ^ 2 := by
        rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, mul_comm ((2 * M) ^ (p - 2)), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hρ_pos.le)
        rw [← integral_const_mul]
        exact integral_mono_ae hint_p (hint_sq.const_mul _) hpt
      have hM_comb : (2 * M) ^ (p - 2) * A ^ (2 / p) =
          (2 : ℝ) ^ (p - 2) * C₁ ^ ((p - 2) / p) * A := by
        rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
        · rw [← hA0, Real.zero_rpow (div_pos two_pos hp0).ne', mul_zero, mul_zero]
        · rw [Real.mul_rpow zero_le_two hM_nn]
          dsimp only [M]
          rw [← Real.rpow_mul (mul_nonneg hC₁.le hA_pos.le),
            show 1 / p * (p - 2) = (p - 2) / p by ring,
            Real.mul_rpow hC₁.le hA_pos.le]
          have hAp : A ^ ((p - 2) / p) * A ^ (2 / p) = A := by
            rw [← Real.rpow_add hA_pos,
              show (p - 2) / p + 2 / p = 1 by field_simp [hp0.ne']; ring, Real.rpow_one]
          calc (2 : ℝ) ^ (p - 2) * (C₁ ^ ((p - 2) / p) * A ^ ((p - 2) / p)) * A ^ (2 / p)
              = (2 : ℝ) ^ (p - 2) * C₁ ^ ((p - 2) / p) * (A ^ ((p - 2) / p) * A ^ (2 / p)) := by
                ring
            _ = (2 : ℝ) ^ (p - 2) * C₁ ^ ((p - 2) / p) * A := by rw [hAp]
      have hrat_mono : (ρ / R) ^ β ≤ (ρ / R) ^ α :=
        Real.rpow_le_rpow_of_exponent_ge (div_pos hρ hR) hrat_le1 (min_le_left _ _)
      calc ⨍ x in ball x₀ ρ, ‖W1p.gradient u x - ξ‖ ^ p
          ≤ (2 * M) ^ (p - 2) * (C₂ * (ρ / R) ^ β * A ^ (2 / p)) :=
            havg_le.trans (mul_le_mul_of_nonneg_left hE2_ρ (by positivity))
        _ = C₂ * (ρ / R) ^ β * ((2 * M) ^ (p - 2) * A ^ (2 / p)) := by ring
        _ = ((2 : ℝ) ^ (p - 2) * C₁ ^ ((p - 2) / p) * C₂) * (ρ / R) ^ β * A := by
            rw [hM_comb]; ring
        _ ≤ C * (ρ / R) ^ α * A := by
            gcongr
            exact (le_max_right _ _).trans (le_max_left _ _)
  · have hint_ρ : IntegrableOn (fun z ↦ ‖W1p.gradient u z‖ ^ p) (ball x₀ ρ) volume :=
      hint_R.mono_set (ball_subset_ball hρR)
    have havg_ρ_nn : 0 ≤ ⨍ z in ball x₀ ρ, ‖W1p.gradient u z‖ ^ p := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hρ_pos.le)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    have hξ_pow : ‖ξ‖ ^ p ≤ ⨍ z in ball x₀ ρ, ‖W1p.gradient u z‖ ^ p := by
      have h1 : ‖ξ‖ ≤ ⨍ z in ball x₀ ρ, ‖W1p.gradient u z‖ := by
        dsimp only [ξ]
        rw [setAverage_eq, setAverage_eq, norm_smul, smul_eq_mul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
        exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
          (inv_nonneg.mpr hρ_pos.le)
      have h2 := setAverage_rpow_le_rpow_setAverage hρ_pos hρ_fin zero_lt_one hp
        hu_meas.norm (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_ρ
      simp only [Real.rpow_one] at h2
      have h3 := Real.rpow_le_rpow (norm_nonneg _) (h1.trans h2) hp0.le
      rwa [← Real.rpow_mul havg_ρ_nn, one_div_mul_cancel hp0.ne', Real.rpow_one] at h3
    have hpt : ∀ x, ‖W1p.gradient u x - ξ‖ ^ p ≤
        (2 : ℝ) ^ (p - 1) * (‖W1p.gradient u x‖ ^ p + ‖ξ‖ ^ p) := fun x ↦ by
      have htri : ‖W1p.gradient u x - ξ‖ ≤ ‖W1p.gradient u x‖ + ‖ξ‖ := norm_sub_le _ _
      have h1 := Real.rpow_le_rpow (norm_nonneg _) htri hp0.le
      have hconv : ((‖W1p.gradient u x‖ + ‖ξ‖) / 2) ^ p ≤
          (‖W1p.gradient u x‖ ^ p + ‖ξ‖ ^ p) / 2 := by
        have hc := (convexOn_rpow hp.le).2 (mem_Ici.mpr (norm_nonneg (W1p.gradient u x)))
          (mem_Ici.mpr (norm_nonneg ξ))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at hc
        rw [show (‖W1p.gradient u x‖ + ‖ξ‖) / 2 = 1 / 2 * ‖W1p.gradient u x‖ + 1 / 2 * ‖ξ‖ by ring,
          show (‖W1p.gradient u x‖ ^ p + ‖ξ‖ ^ p) / 2 =
            1 / 2 * ‖W1p.gradient u x‖ ^ p + 1 / 2 * ‖ξ‖ ^ p by ring]
        exact hc
      rw [Real.div_rpow (by positivity) zero_le_two] at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg zero_le_two p)
      rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos zero_lt_two p).ne'] at hmul
      have h2p : (2 : ℝ) ^ p / 2 = (2 : ℝ) ^ (p - 1) := by
        rw [← Real.rpow_sub_one two_ne_zero p]
      have h3 : (2 : ℝ) ^ p * ((‖W1p.gradient u x‖ ^ p + ‖ξ‖ ^ p) / 2) =
          (2 : ℝ) ^ (p - 1) * (‖W1p.gradient u x‖ ^ p + ‖ξ‖ ^ p) := by
        rw [← h2p]; ring
      exact h1.trans (hmul.trans_eq h3)
    have hint_rhs : IntegrableOn
        (fun x ↦ (2 : ℝ) ^ (p - 1) * (‖W1p.gradient u x‖ ^ p + ‖ξ‖ ^ p))
        (ball x₀ ρ) volume :=
      (hint_ρ.add (integrableOn_const (C := ‖ξ‖ ^ p) (hs := hρ_fin))).const_mul _
    have hint_diff_p : IntegrableOn (fun x ↦ ‖W1p.gradient u x - ξ‖ ^ p) (ball x₀ ρ) volume :=
      hint_rhs.mono' ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable hdiff_meas)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
          exact hpt x)
    have havg1 : ⨍ x in ball x₀ ρ, ‖W1p.gradient u x - ξ‖ ^ p ≤
        (2 : ℝ) ^ p * ⨍ z in ball x₀ ρ, ‖W1p.gradient u z‖ ^ p := by
      have hmono := integral_mono_ae hint_diff_p hint_rhs (Eventually.of_forall hpt)
      rw [integral_const_mul, integral_add hint_ρ (integrableOn_const (hs := hρ_fin)),
        setIntegral_const, smul_eq_mul] at hmono
      have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hρ_pos.le)
      rw [← smul_eq_mul, ← setAverage_eq] at hmul
      have hrhs_eq : (volume.real (ball x₀ ρ))⁻¹ *
            ((2 : ℝ) ^ (p - 1) * ((∫ z in ball x₀ ρ, ‖W1p.gradient u z‖ ^ p) +
              volume.real (ball x₀ ρ) * ‖ξ‖ ^ p)) =
          (2 : ℝ) ^ (p - 1) * ((⨍ z in ball x₀ ρ, ‖W1p.gradient u z‖ ^ p) + ‖ξ‖ ^ p) := by
        rw [setAverage_eq, smul_eq_mul]; field_simp [hρ_pos.ne']
      have h2p : (2 : ℝ) ^ (p - 1) * 2 = (2 : ℝ) ^ p := by
        rw [← Real.rpow_add_one two_ne_zero (p - 1), sub_add_cancel]
      calc ⨍ x in ball x₀ ρ, ‖W1p.gradient u x - ξ‖ ^ p
          ≤ (2 : ℝ) ^ (p - 1) * ((⨍ z in ball x₀ ρ, ‖W1p.gradient u z‖ ^ p) + ‖ξ‖ ^ p) :=
            hmul.trans_eq hrhs_eq
        _ ≤ (2 : ℝ) ^ (p - 1) * ((⨍ z in ball x₀ ρ, ‖W1p.gradient u z‖ ^ p) +
              ⨍ z in ball x₀ ρ, ‖W1p.gradient u z‖ ^ p) := by gcongr
        _ = ((2 : ℝ) ^ (p - 1) * 2) * ⨍ z in ball x₀ ρ, ‖W1p.gradient u z‖ ^ p := by ring
        _ = (2 : ℝ) ^ p * ⨍ z in ball x₀ ρ, ‖W1p.gradient u z‖ ^ p := by rw [h2p]
    have havg2 : ⨍ z in ball x₀ ρ, ‖W1p.gradient u z‖ ^ p ≤ (R / ρ) ^ (n + 1) * A := by
      simpa only [finrank_euclideanSpace_fin] using
        Measure.setAverage_ball_le_div_pow_mul_setAverage_ball volume
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hρ.le
          (ball_subset_ball hρR) hint_R
    have hRr : R / ρ ≤ 2 := (div_le_iff₀ hρ).mpr (by linarith)
    have h1le : 1 ≤ (2 : ℝ) ^ α * (ρ / R) ^ α := by
      have hrat : (1 / 2 : ℝ) ≤ ρ / R := (le_div_iff₀ hR).mpr (by linarith)
      calc (1 : ℝ) = (2 : ℝ) ^ α * (1 / 2 : ℝ) ^ α := by
            rw [← Real.mul_rpow (by positivity) (by positivity),
              show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.one_rpow]
        _ ≤ (2 : ℝ) ^ α * (ρ / R) ^ α :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hrat hα0.le)
              (by positivity)
    calc ⨍ x in ball x₀ ρ, ‖W1p.gradient u x - ξ‖ ^ p
        ≤ (2 : ℝ) ^ p * ((R / ρ) ^ (n + 1) * A) :=
          havg1.trans (mul_le_mul_of_nonneg_left havg2 (by positivity))
      _ ≤ (2 : ℝ) ^ p * ((2 : ℝ) ^ (n + 1) * A) := by gcongr
      _ = 1 * ((2 : ℝ) ^ p * (2 : ℝ) ^ (n + 1) * A) := by ring
      _ ≤ ((2 : ℝ) ^ α * (ρ / R) ^ α) * ((2 : ℝ) ^ p * (2 : ℝ) ^ (n + 1) * A) :=
          mul_le_mul_of_nonneg_right h1le (by positivity)
      _ = C_large * (ρ / R) ^ α * A := by dsimp only [C_large]; ring
      _ ≤ C * (ρ / R) ^ α * A := by gcongr; exact le_max_right _ _

end GeneralPHarmonicEstimates

end TauCeti.PDE

end
