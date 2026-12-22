/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic

/-!
# Strong Parabolic Positivity with Bounded Time-Dependent Drift

This module establishes the strong parabolic positivity principle on arbitrary open preconnected
subsets `U ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 0`) for classical nonnegative supersolutions of linear
parabolic inequalities with constant positive diffusivity `ε > 0`, bounded time-dependent drift
`b(t, x)`, and bounded-above zeroth-order coefficient `c(t, x) ≤ Λ` (`Λ ≥ 0`):

`0 ≤ ∂_t w - ε Δ w + fderiv ℝ (w t) x (b t x) + c t x * w t x`.

The proof rescales time by `τ ↦ s₀ + τ / ε` to invoke the weak parabolic minimum principle
(`TauCeti.ge_of_laplacian_add_fderiv_le_deriv_ge_parabolicBoundary`), combining a compact-ball
persistence barrier with a one-step Gaussian annulus barrier and topological connectedness of `U`.
It also provides the 1D scalar specialization on open preconnected subsets of `ℝ`, together with
concrete heat-kernel non-vacuity witnesses and a zero-diffusivity sharpness counterexample.

## Main declarations

* `PDE.parabolic_strict_pos_of_nonneg_supersol`: strong parabolic positivity on open
  preconnected domains `U ⊆ EuclideanSpace ℝ (Fin d)`.
* `PDE.parabolic_strict_pos_of_nonneg_supersol_1D`: one-dimensional scalar specialization
  on open preconnected subsets `U ⊆ ℝ`.
* `PDE.parabolic_strict_pos_heatKernel_witness`: 2D non-vacuity witness via a damped
  drifted `TauCeti.heatKernel`.
* `PDE.parabolic_strict_pos_1D_heatKernel_witness`: 1D non-vacuity witness on `(0, π)` via
  a damped drifted `TauCeti.heatKernel`.
* `PDE.not_strict_pos_of_zero_diffusivity`: sharpness counterexample on `ℝ` when `ε = 0`.

## References

* Qian Huang, Christian Rohde, *Numerical approximations to statistical conservation laws for
  scalar hyperbolic equations*, arXiv:2509.05039 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology InnerProductSpace
open scoped ContDiff RealInnerProductSpace Laplacian

namespace PDE

section Helpers

private lemma fderiv_radial_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (C : ℝ) (x₀ x v : E) :
    fderiv ℝ (fun y : E ↦ C * ρ (‖y - x₀‖ ^ 2)) x v =
      2 * C * deriv ρ (‖x - x₀‖ ^ 2) * ⟪x - x₀, v⟫_ℝ := by
  have hsub : HasFDerivAt (fun y : E ↦ y - x₀) (ContinuousLinearMap.id ℝ _) x := by
    simpa using (hasFDerivAt_id x).fun_sub (hasFDerivAt_const x₀ x)
  have hnsq : HasFDerivAt (fun y : E ↦ ‖y - x₀‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - x₀)) x := by
    refine ((hasStrictFDerivAt_norm_sq (x - x₀)).hasFDerivAt.comp x hsub).congr_fderiv ?_
    ext u; simp [two_smul]
  have hρd := (hρ.differentiable (by norm_num) (‖x - x₀‖ ^ 2)).hasDerivAt
  have hcomp := (hρd.comp_hasFDerivAt x hnsq).const_mul C
  change fderiv ℝ (fun y ↦ C * (ρ ∘ fun y ↦ ‖y - x₀‖ ^ 2) y) x v = _
  rw [hcomp.fderiv]; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring

private lemma laplacian_radial_shift {d : ℕ} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ ρ (‖y - x₀‖ ^ 2)) x =
      4 * ‖x - x₀‖ ^ 2 * deriv (deriv ρ) (‖x - x₀‖ ^ 2) +
        2 * (d : ℝ) * deriv ρ (‖x - x₀‖ ^ 2) := by
  have hsh : Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ ρ (‖y - x₀‖ ^ 2)) x =
      Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ ρ (‖y‖ ^ 2)) (x - x₀) := by
    have h1 := congrFun (TauCeti.laplacian_comp_add_right
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ρ (‖y‖ ^ 2)) (-x₀)) x
    simpa [sub_eq_add_neg, add_comm] using h1
  rw [hsh, hρ.contDiffAt.laplacian_comp_norm_sq, finrank_euclideanSpace_fin]

/-- Time-rescaled weak parabolic barrier principle on `[s₀, s₁] × K` with diffusivity `ε > 0`,
drift `b`, and reaction bound `c ≤ Λ` (`Λ ≥ 0`). -/
private lemma parabolic_barrier_le_on_compact {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) {ε Λ s₀ s₁ : ℝ} (hε : 0 < ε) (hs : s₀ < s₁)
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c w bar : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc s₀ s₁ ×ˢ K))
    (hbar_cont : ContinuousOn (Function.uncurry bar) (Icc s₀ s₁ ×ˢ K))
    (hw_nonneg : ∀ t ∈ Icc s₀ s₁, ∀ x ∈ K, 0 ≤ w t x)
    (hw_dt : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ interior K, DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hbar_dt : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ interior K,
      ∃ bdt : ℝ, HasDerivAt (fun s ↦ bar s x) bdt t ∧
        bdt - ε * Δ (bar t) x + fderiv ℝ (bar t) x (b t x) + Λ * bar t x ≤ 0)
    (hw_c2 : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ interior K, ContDiffAt ℝ 2 (w t) x)
    (hbar_c2 : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ interior K, ContDiffAt ℝ 2 (bar t) x)
    (hc_bdd : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ interior K, c t x ≤ Λ)
    (hpde : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ interior K,
      0 ≤ deriv (fun s ↦ w s x) t - ε * Δ (w t) x + fderiv ℝ (w t) x (b t x) + c t x * w t x)
    (hinit : ∀ x ∈ K, bar s₀ x ≤ w s₀ x)
    (hlat : ∀ t ∈ Icc s₀ s₁, ∀ x ∈ frontier K, bar t x ≤ w t x) :
    ∀ t ∈ Icc s₀ s₁, ∀ x ∈ K, bar t x ≤ w t x := by
  let T : ℝ := ε * (s₁ - s₀)
  have hT_pos : 0 < T := mul_pos hε (sub_pos.mpr hs)
  let W : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun τ x ↦ Real.exp ((Λ / ε) * τ) * (w (s₀ + τ / ε) x - bar (s₀ + τ / ε) x)
  let b_res : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun τ x ↦ -(1 / ε) • b (s₀ + τ / ε) x
  have hmap_cc : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (s₀ + p.1 / ε, p.2))
      (Icc 0 T ×ˢ K) (Icc s₀ s₁ ×ˢ K) := fun p hp ↦ by
    dsimp only [T] at hp
    have h1 : 0 ≤ p.1 / ε := div_nonneg hp.1.1 hε.le
    have h2 : p.1 / ε ≤ s₁ - s₀ := (div_le_iff₀ hε).mpr (by linarith [hp.1.2])
    exact ⟨⟨by linarith, by linarith⟩, hp.2⟩
  have hmap_oo : ∀ τ ∈ Ioo 0 T, s₀ + τ / ε ∈ Ioo s₀ s₁ := fun τ hτ ↦ by
    dsimp only [T] at hτ
    have h1 : 0 < τ / ε := div_pos hτ.1 hε
    have h2 : τ / ε < s₁ - s₀ := (div_lt_iff₀ hε).mpr (by linarith [hτ.2])
    exact ⟨by linarith, by linarith⟩
  have hW_cont : ContinuousOn (Function.uncurry W) (Icc 0 T ×ˢ K) := by
    have hshift : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (s₀ + p.1 / ε, p.2)) :=
      (continuous_const.add (continuous_fst.div_const ε)).prodMk continuous_snd
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
      ((hw_cont.comp hshift.continuousOn hmap_cc).sub (hbar_cont.comp hshift.continuousOn hmap_cc))
  have hW_ge : ∀ τ ∈ Icc 0 T, ∀ x ∈ K, 0 ≤ W τ x := by
    refine TauCeti.ge_of_laplacian_add_fderiv_le_deriv_ge_parabolicBoundary
      (u := W) (b := b_res) (m := 0) hK hW_cont ?_ ?_ ?_ ?_ ?_
    · intro τ hτ x hx
      exact contDiffAt_const.mul
        ((hw_c2 _ (hmap_oo τ hτ) x hx).sub (hbar_c2 _ (hmap_oo τ hτ) x hx))
    · intro τ hτ x hx
      obtain ⟨bdt, hbdt, -⟩ := hbar_dt _ (hmap_oo τ hτ) x hx
      have hlin : HasDerivAt (fun τ' : ℝ ↦ s₀ + τ' / ε) (1 / ε) τ := by
        simpa using ((hasDerivAt_id τ).div_const ε).const_add s₀
      have h1 : DifferentiableAt ℝ (fun τ' ↦ w (s₀ + τ' / ε) x) τ := by
        simpa only [Function.comp_def] using
          (hw_dt _ (hmap_oo τ hτ) x hx).comp τ hlin.differentiableAt
      have h2 : DifferentiableAt ℝ (fun τ' ↦ bar (s₀ + τ' / ε) x) τ := by
        simpa only [Function.comp_def] using hbdt.differentiableAt.comp τ hlin.differentiableAt
      exact ((differentiableAt_id.const_mul (Λ / ε)).exp).mul (h1.sub h2)
    · intro τ hτ x hx
      let t : ℝ := s₀ + τ / ε
      have ht : t ∈ Ioo s₀ s₁ := hmap_oo τ hτ
      obtain ⟨bdt, hbdt, hbar_ineq⟩ := hbar_dt t ht x hx
      have hlin : HasDerivAt (fun τ' : ℝ ↦ s₀ + τ' / ε) (1 / ε) τ := by
        simpa using ((hasDerivAt_id τ).div_const ε).const_add s₀
      have hw_dt_sh :
          HasDerivAt (fun τ' ↦ w (s₀ + τ' / ε) x) (deriv (fun s ↦ w s x) t * (1 / ε)) τ := by
        simpa only [Function.comp_def] using (hw_dt t ht x hx).hasDerivAt.comp τ hlin
      have hbar_dt_sh : HasDerivAt (fun τ' ↦ bar (s₀ + τ' / ε) x) (bdt * (1 / ε)) τ := by
        simpa only [Function.comp_def] using hbdt.comp τ hlin
      have he : HasDerivAt (fun τ' ↦ Real.exp ((Λ / ε) * τ'))
          ((Λ / ε) * Real.exp ((Λ / ε) * τ)) τ :=
        ((hasDerivAt_id τ).const_mul (Λ / ε)).exp.congr_deriv (by simp only [id_eq]; ring)
      have hW_dt : deriv (fun τ' ↦ W τ' x) τ = Real.exp ((Λ / ε) * τ) * (1 / ε) *
          ((deriv (fun s ↦ w s x) t + Λ * w t x) - (bdt + Λ * bar t x)) := by
        rw [(he.fun_mul (hw_dt_sh.fun_sub hbar_dt_sh)).deriv]
        change Λ / ε * Real.exp (Λ / ε * τ) * (w t x - bar t x) +
            Real.exp (Λ / ε * τ) * (deriv (fun s ↦ w s x) t * (1 / ε) - bdt * (1 / ε)) = _
        rw [show Λ / ε = Λ * (1 / ε) by ring]; ring
      have hwc2 := hw_c2 t ht x hx
      have hbarc2 := hbar_c2 t ht x hx
      have hW_lap : Δ (W τ) x = Real.exp ((Λ / ε) * τ) * (Δ (w t) x - Δ (bar t) x) := by
        have hEq : W τ = Real.exp ((Λ / ε) * τ) • fun y ↦ w t y - bar t y := rfl
        rw [hEq, InnerProductSpace.laplacian_smul (Real.exp ((Λ / ε) * τ)) (hwc2.sub hbarc2),
          smul_eq_mul, show (fun y ↦ w t y - bar t y) = w t - bar t from rfl,
          hwc2.laplacian_sub hbarc2]
      have hW_fd : fderiv ℝ (W τ) x (b_res τ x) = Real.exp ((Λ / ε) * τ) * (1 / ε) *
          (-fderiv ℝ (w t) x (b t x) + fderiv ℝ (bar t) x (b t x)) := by
        have hfd := (((hwc2.differentiableAt (by norm_num)).hasFDerivAt.fun_sub
          (hbarc2.differentiableAt (by norm_num)).hasFDerivAt).const_mul
          (Real.exp ((Λ / ε) * τ)))
        change fderiv ℝ (fun y ↦ Real.exp ((Λ / ε) * τ) * (w t y - bar t y)) x
          (-(1 / ε) • b t x) = _
        rw [hfd.fderiv]; simp only [smul_apply, sub_apply, smul_eq_mul, map_smul]; ring
      have hcw_le : c t x * w t x ≤ Λ * w t x :=
        mul_le_mul_of_nonneg_right (hc_bdd t ht x hx)
          (hw_nonneg t (Ioo_subset_Icc_self ht) x (interior_subset hx))
      have hcomb : (ε * Δ (w t) x - fderiv ℝ (w t) x (b t x)) -
          (ε * Δ (bar t) x - fderiv ℝ (bar t) x (b t x)) ≤
          (deriv (fun s ↦ w s x) t + Λ * w t x) - (bdt + Λ * bar t x) := by
        linarith [hpde t ht x hx, hcw_le, hbar_ineq]
      rw [show Δ (W τ) x + fderiv ℝ (W τ) x (b_res τ x) = Real.exp ((Λ / ε) * τ) * (1 / ε) *
          ((ε * Δ (w t) x - fderiv ℝ (w t) x (b t x)) -
            (ε * Δ (bar t) x - fderiv ℝ (bar t) x (b t x))) by
        rw [hW_lap, hW_fd, show Real.exp (Λ / ε * τ) * (Δ (w t) x - Δ (bar t) x) =
          Real.exp (Λ / ε * τ) * (1 / ε) * (ε * (Δ (w t) x - Δ (bar t) x)) by
            rw [one_div, mul_assoc, inv_mul_cancel_left₀ hε.ne']]
        ring, hW_dt]
      exact mul_le_mul_of_nonneg_left hcomb (by positivity)
    · intro x hx; simpa [W] using hinit x hx
    · intro τ hτ x hx
      have ht : s₀ + τ / ε ∈ Icc s₀ s₁ :=
        (hmap_cc (x := (τ, x)) ⟨hτ, frontier_subset_iff_isClosed.mpr hK.isClosed hx⟩).1
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hlat _ ht x hx))
  intro t ht x hx
  have h1 := hW_ge (ε * (t - s₀)) ⟨mul_nonneg hε.le (sub_nonneg.mpr ht.1),
    mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 s₀) hε.le⟩ x hx
  dsimp only [W] at h1
  rw [mul_div_cancel_left₀ _ hε.ne', add_sub_cancel] at h1
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h1 (Real.exp_pos _))

end Helpers

section Barriers

/-- Compact-ball persistence barrier on `[s₀, s₁] × closedBall x₀ r`. -/
private lemma ball_persistence_lower_bound {d : ℕ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {ε M_b Λ s₀ s₁ r η : ℝ} (hε : 0 < ε) (hMb : 0 ≤ M_b) (hΛ : 0 ≤ Λ) (hs : s₀ < s₁)
    (hr : 0 < r) (hη : 0 < η) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hb_bdd : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Metric.ball x₀ r, ‖b t x‖ ≤ M_b)
    (hc_bdd : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Metric.ball x₀ r, c t x ≤ Λ)
    (hcont : ContinuousOn (Function.uncurry w) (Icc s₀ s₁ ×ˢ Metric.closedBall x₀ r))
    (hnonneg : ∀ t ∈ Icc s₀ s₁, ∀ x ∈ Metric.closedBall x₀ r, 0 ≤ w t x)
    (hdt : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Metric.ball x₀ r, DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hc2 : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Metric.ball x₀ r, ContDiffAt ℝ 2 (w t) x)
    (hinit : ∀ x ∈ Metric.closedBall x₀ r, η ≤ w s₀ x)
    (hpde : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Metric.ball x₀ r,
      0 ≤ deriv (fun s ↦ w s x) t - ε * Δ (w t) x + fderiv ℝ (w t) x (b t x) + c t x * w t x) :
    ∃ lam > 0, ∀ t ∈ Icc s₀ s₁, ∀ x ∈ Metric.closedBall x₀ r,
      η * Real.exp (-lam * (t - s₀)) * (1 - ‖x - x₀‖ ^ 2 / r ^ 2) ^ 2 ≤ w t x := by
  let A : ℝ := (4 * ε * (d : ℝ) + 4 * M_b * r) / r ^ 2
  let B : ℝ := 4 * ε / r ^ 2
  have hA_nn : 0 ≤ A := by positivity
  have hB_pos : 0 < B := by positivity
  let δ₀ : ℝ := min (1 / 2) (B / (A + 1))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  let lam : ℝ := Λ + A / δ₀ + 1
  refine ⟨lam, by positivity, ?_⟩
  let ρ : ℝ → ℝ := fun u ↦ (1 - u / r ^ 2) ^ 2
  have hρ_cd : ContDiff ℝ 2 ρ := (contDiff_const.sub (contDiff_id.div_const (r ^ 2))).pow 2
  have hρ_d1 : ∀ u, deriv ρ u = -(2 / r ^ 2) * (1 - u / r ^ 2) := fun u ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s / r ^ 2) (-(1 / r ^ 2)) u :=
      ((hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id u).div_const (r ^ 2))).congr_deriv
        (by ring)
    exact ((h1.pow 2).congr_deriv (by ring)).deriv
  have hρ_d2 : ∀ u, deriv (deriv ρ) u = 2 / r ^ 4 := fun u ↦ by
    rw [show deriv ρ = fun s ↦ -(2 / r ^ 2) * (1 - s / r ^ 2) from funext hρ_d1]
    have ha : HasDerivAt (fun s : ℝ ↦ 1 - s / r ^ 2) (-(1 / r ^ 2)) u :=
      ((hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id u).div_const (r ^ 2))).congr_deriv
        (by ring)
    exact ((ha.const_mul (-(2 / r ^ 2))).congr_deriv (by field_simp [hr.ne'])).deriv
  let bar : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ η * Real.exp (-lam * (t - s₀)) * ρ (‖x - x₀‖ ^ 2)
  have hbar_cont : Continuous (Function.uncurry bar) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_fst.sub continuous_const)))).mul
      (hρ_cd.continuous.comp ((continuous_snd.sub continuous_const).norm.pow 2))
  have hint_eq : interior (Metric.closedBall x₀ r) = Metric.ball x₀ r :=
    interior_closedBall x₀ hr.ne'
  refine parabolic_barrier_le_on_compact (isCompact_closedBall x₀ r) hε hs hcont
    hbar_cont.continuousOn hnonneg (fun t ht x hx ↦ hdt t ht x (hint_eq ▸ hx)) ?_
    (fun t ht x hx ↦ hc2 t ht x (hint_eq ▸ hx))
    (fun t _ x _ ↦ (contDiff_const.mul (hρ_cd.comp
      ((contDiff_id.sub contDiff_const).norm_sq ℝ))).contDiffAt)
    (fun t ht x hx ↦ hc_bdd t ht x (hint_eq ▸ hx))
    (fun t ht x hx ↦ hpde t ht x (hint_eq ▸ hx)) ?_ ?_
  · intro t ht x hx
    rw [hint_eq] at hx
    refine ⟨-lam * bar t x, ?_, ?_⟩
    · have hEq : (fun s ↦ bar s x) = fun s ↦ (η * ρ (‖x - x₀‖ ^ 2)) * Real.exp (-lam * (s - s₀)) :=
        funext fun s ↦ by dsimp only [bar]; ring
      rw [hEq]
      have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * (s - s₀)))
          (-lam * Real.exp (-lam * (t - s₀))) t :=
        (((hasDerivAt_id t).sub_const s₀).const_mul (-lam)).exp.congr_deriv
          (by simp only [id_eq]; ring)
      exact (he.const_mul _).congr_deriv (by dsimp only [bar]; ring)
    · have hlap_bar : Δ (bar t) x = η * Real.exp (-lam * (t - s₀)) *
          (8 * ‖x - x₀‖ ^ 2 / r ^ 4 - 4 * (d : ℝ) * (1 - ‖x - x₀‖ ^ 2 / r ^ 2) / r ^ 2) := by
        have hrc : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ ρ (‖y - x₀‖ ^ 2)) x :=
          (hρ_cd.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)).contDiffAt
        have hEq : bar t = (η * Real.exp (-lam * (t - s₀))) •
            fun y : EuclideanSpace ℝ (Fin d) ↦ ρ (‖y - x₀‖ ^ 2) := rfl
        rw [hEq, InnerProductSpace.laplacian_smul _ hrc, smul_eq_mul,
          laplacian_radial_shift hρ_cd x₀ x, hρ_d1, hρ_d2]; ring
      have hfd_bar : fderiv ℝ (bar t) x (b t x) =
          η * Real.exp (-lam * (t - s₀)) * (-(4 / r ^ 2) * (1 - ‖x - x₀‖ ^ 2 / r ^ 2)) *
            ⟪x - x₀, b t x⟫_ℝ := by
        change fderiv ℝ (fun y ↦ (η * Real.exp (-lam * (t - s₀))) * ρ (‖y - x₀‖ ^ 2)) x
          (b t x) = _
        rw [fderiv_radial_shift hρ_cd, hρ_d1]; ring
      have hx_lt : ‖x - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      let q : ℝ := 1 - ‖x - x₀‖ ^ 2 / r ^ 2
      have hq_pos : 0 < q := by
        have hsq_lt : ‖x - x₀‖ ^ 2 < r ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (x - x₀)]) hx_lt
        have hdiv_lt : ‖x - x₀‖ ^ 2 / r ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hr)).mpr hsq_lt
        dsimp only [q]; linarith
      have hq_le : q ≤ 1 := by
        dsimp only [q]; linarith [div_nonneg (sq_nonneg ‖x - x₀‖) (sq_nonneg r)]
      have hfac : 0 < η * Real.exp (-lam * (t - s₀)) := mul_pos hη (Real.exp_pos _)
      have hfd_bd : fderiv ℝ (bar t) x (b t x) ≤
          η * Real.exp (-lam * (t - s₀)) * (4 * M_b * r / r ^ 2 * q) := by
        rw [hfd_bar]
        have hcs : |⟪x - x₀, b t x⟫_ℝ| ≤ r * M_b :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul hx_lt.le (hb_bdd t ht x hx) (norm_nonneg _) hr.le)
        have hmul := mul_le_mul_of_nonneg_left (neg_le_neg (abs_le.mp hcs).1)
          (by positivity : 0 ≤ η * Real.exp (-lam * (t - s₀)) * (4 / r ^ 2 * q))
        calc η * Real.exp (-lam * (t - s₀)) * (-(4 / r ^ 2) * q) * ⟪x - x₀, b t x⟫_ℝ
            = η * Real.exp (-lam * (t - s₀)) * (4 / r ^ 2 * q) * (-⟪x - x₀, b t x⟫_ℝ) := by ring
          _ ≤ η * Real.exp (-lam * (t - s₀)) * (4 / r ^ 2 * q) * (- -(r * M_b)) := hmul
          _ = η * Real.exp (-lam * (t - s₀)) * (4 * M_b * r / r ^ 2 * q) := by ring
      have h1q : ‖x - x₀‖ ^ 2 / r ^ 4 = (1 - q) / r ^ 2 := by
        dsimp only [q]; field_simp [hr.ne']; ring
      have hrew_lap : Δ (bar t) x = η * Real.exp (-lam * (t - s₀)) *
          (8 * (1 - q) / r ^ 2 - 4 * (d : ℝ) * q / r ^ 2) := by
        rw [hlap_bar, show 8 * ‖x - x₀‖ ^ 2 / r ^ 4 = 8 * (‖x - x₀‖ ^ 2 / r ^ 4) by ring, h1q]
        dsimp only [q]; ring
      have hA_eq : 4 * ε * (d : ℝ) * q / r ^ 2 + 4 * M_b * r / r ^ 2 * q = A * q := by
        dsimp only [A]; ring
      have halg : -lam * bar t x - ε * Δ (bar t) x + fderiv ℝ (bar t) x (b t x) + Λ * bar t x ≤
          η * Real.exp (-lam * (t - s₀)) *
            ((Λ - lam) * q ^ 2 - 8 * ε * (1 - q) / r ^ 2 + A * q) := by
        have hbar_eq : bar t x = η * Real.exp (-lam * (t - s₀)) * q ^ 2 := rfl
        calc -lam * bar t x - ε * Δ (bar t) x + fderiv ℝ (bar t) x (b t x) + Λ * bar t x
            ≤ -lam * bar t x - ε * Δ (bar t) x +
                η * Real.exp (-lam * (t - s₀)) * (4 * M_b * r / r ^ 2 * q) + Λ * bar t x := by
              linarith [hfd_bd]
          _ = η * Real.exp (-lam * (t - s₀)) * ((Λ - lam) * q ^ 2 - 8 * ε * (1 - q) / r ^ 2 +
                (4 * ε * (d : ℝ) * q / r ^ 2 + 4 * M_b * r / r ^ 2 * q)) := by
              rw [hbar_eq, hrew_lap]; ring
          _ = η * Real.exp (-lam * (t - s₀)) *
                ((Λ - lam) * q ^ 2 - 8 * ε * (1 - q) / r ^ 2 + A * q) := by rw [hA_eq]
      refine halg.trans (mul_nonpos_of_nonneg_of_nonpos hfac.le ?_)
      have hΛlam : Λ - lam = -(A / δ₀ + 1) := by dsimp only [lam]; ring
      by_cases hq_sm : q ≤ δ₀
      · have h12 : q ≤ 1 / 2 := hq_sm.trans (min_le_left _ _)
        have hAq : A * q ≤ B := by
          have h1 : (A + 1) * q ≤ B :=
            (le_div_iff₀' (by positivity)).mp (hq_sm.trans (min_le_right _ _))
          linarith [hq_pos]
        have h8 : B ≤ 8 * ε * (1 - q) / r ^ 2 := by
          dsimp only [B]; rw [div_le_div_iff_of_pos_right (sq_pos_of_pos hr)]; nlinarith
        have hq2_np : (Λ - lam) * q ^ 2 ≤ 0 := by
          rw [hΛlam]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg q)
        linarith
      · push Not at hq_sm
        have hAq : A * q ≤ (A / δ₀) * q ^ 2 := by
          have h1 : A * δ₀ ≤ A * q := mul_le_mul_of_nonneg_left hq_sm.le hA_nn
          have h2 : A ≤ (A / δ₀) * q := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hδ₀_pos]; linarith
          exact (mul_le_mul_of_nonneg_right h2 hq_pos.le).trans_eq (by ring)
        have h8nn : 0 ≤ 8 * ε * (1 - q) / r ^ 2 := by positivity
        have hlam_q2 : (Λ - lam) * q ^ 2 = -(A / δ₀) * q ^ 2 - q ^ 2 := by rw [hΛlam]; ring
        linarith [sq_nonneg q]
  · intro x hx
    have hρ_le : ρ (‖x - x₀‖ ^ 2) ≤ 1 := by
      have hx_le : ‖x - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have hsq : ‖x - x₀‖ ^ 2 / r ^ 2 ≤ 1 :=
        (div_le_one (sq_pos_of_pos hr)).mpr (sq_le_sq' (by linarith [norm_nonneg (x - x₀)]) hx_le)
      have hnn : 0 ≤ ‖x - x₀‖ ^ 2 / r ^ 2 := by positivity
      dsimp only [ρ]; nlinarith
    have hbar_le : bar s₀ x ≤ η := by
      dsimp only [bar]; rw [sub_self, mul_zero, Real.exp_zero, mul_one]
      exact mul_le_of_le_one_right hη.le hρ_le
    exact hbar_le.trans (hinit x hx)
  · intro t ht x hx
    have hnorm_eq : ‖x - x₀‖ = r := by
      rw [frontier_closedBall x₀ hr.ne', Metric.mem_sphere, dist_eq_norm] at hx; exact hx
    have hbar0 : bar t x = 0 := by
      dsimp only [bar, ρ]; rw [hnorm_eq, div_self (sq_pos_of_pos hr).ne']; ring
    change bar t x ≤ w t x; rw [hbar0]
    exact hnonneg t ht x (frontier_subset_iff_isClosed.mpr Metric.isClosed_closedBall hx)

/-- Interior and frontier characterization of `closedBall x_c R \ ball x_c ρ` (`0 < ρ < R`). -/
private lemma interior_and_frontier_annulus {d : ℕ} {x_c : EuclideanSpace ℝ (Fin d)}
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) :
    let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall x_c R \ Metric.ball x_c ρ
    interior K ⊆ Metric.ball x_c R \ Metric.closedBall x_c ρ ∧
      ∀ x ∈ frontier K, ‖x - x_c‖ = R ∨ ‖x - x_c‖ = ρ := by
  intro K
  have hR_pos : 0 < R := hρ.trans hρR
  have hint_K : interior K ⊆ Metric.ball x_c R \ Metric.closedBall x_c ρ := by
    intro x hx
    have h1 : x ∈ interior (Metric.closedBall x_c R) := interior_mono Set.sdiff_subset hx
    rw [interior_closedBall x_c hR_pos.ne'] at h1
    have h2 : x ∉ Metric.closedBall x_c ρ := by
      intro hcl
      rw [Metric.mem_closedBall] at hcl
      rcases eq_or_lt_of_le hcl with heq | hlt
      · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        have hsub : Metric.ball x δ ⊆ K := hδ.trans interior_subset
        let t_sm : ℝ := min (1 / 2) (δ / (2 * ρ))
        have ht_pos : 0 < t_sm := lt_min (by norm_num) (by positivity)
        let y : EuclideanSpace ℝ (Fin d) := x - t_sm • (x - x_c)
        have hy_dist : dist y x < δ := by
          rw [dist_eq_norm, show y - x = -(t_sm • (x - x_c)) by dsimp only [y]; abel,
            norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, ← dist_eq_norm, heq]
          have hmul : t_sm * ρ ≤ δ / 2 :=
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hρ.le).trans_eq
              (by field_simp [hρ.ne'])
          linarith
        have hy_in : y ∈ Metric.ball x_c ρ := by
          rw [Metric.mem_ball, dist_eq_norm,
            show y - x_c = (1 - t_sm) • (x - x_c) by dsimp only [y]; module,
            norm_smul, Real.norm_eq_abs,
            abs_of_pos (by linarith [min_le_left (1 / 2) (δ / (2 * ρ))]), ← dist_eq_norm, heq]
          nlinarith
        exact (hsub hy_dist).2 hy_in
      · exact (interior_subset hx).2 (Metric.mem_ball.mpr hlt)
    exact ⟨h1, h2⟩
  have hK_closed : IsClosed K := Metric.isClosed_closedBall.sdiff Metric.isOpen_ball
  have hfr_K : ∀ x ∈ frontier K, ‖x - x_c‖ = R ∨ ‖x - x_c‖ = ρ := fun x hx ↦ by
    have hxK : x ∈ K := hK_closed.closure_eq ▸ hx.1
    have hleR : ‖x - x_c‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hxK.1
    have hgeρ : ρ ≤ ‖x - x_c‖ := by
      have := hxK.2; rw [Metric.mem_ball, dist_eq_norm, not_lt] at this; exact this
    by_contra hneither; push Not at hneither
    have hltR : ‖x - x_c‖ < R := lt_of_le_of_ne hleR hneither.1
    have hgtρ : ρ < ‖x - x_c‖ := lt_of_le_of_ne hgeρ (Ne.symm hneither.2)
    have hsub : Metric.ball x_c R \ Metric.closedBall x_c ρ ⊆ K := fun y hy ↦
      ⟨Metric.ball_subset_closedBall hy.1, fun hb ↦ hy.2 (Metric.ball_subset_closedBall hb)⟩
    exact hx.2 (interior_maximal hsub (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall)
      ⟨Metric.mem_ball.mpr (by rwa [dist_eq_norm]),
        fun hcl ↦ by rw [Metric.mem_closedBall, dist_eq_norm] at hcl; linarith⟩)
  exact ⟨hint_K, hfr_K⟩

/-- One-step Gaussian annulus spreading barrier for general `0 < ρ < R`. -/
private lemma annulus_gaussian_lower_bound {d : ℕ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {ε M_b Λ s₀ s₁ ρ R η : ℝ} (hε : 0 < ε) (hMb : 0 ≤ M_b) (hΛ : 0 ≤ Λ) (hs : s₀ < s₁)
    (hρ : 0 < ρ) (hρR : ρ < R) (hη : 0 < η) {x_c : EuclideanSpace ℝ (Fin d)}
    (hb_bdd : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Metric.ball x_c R \ Metric.closedBall x_c ρ, ‖b t x‖ ≤ M_b)
    (hc_bdd : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Metric.ball x_c R \ Metric.closedBall x_c ρ, c t x ≤ Λ)
    (hcont : ContinuousOn (Function.uncurry w)
      (Icc s₀ s₁ ×ˢ (Metric.closedBall x_c R \ Metric.ball x_c ρ)))
    (hnonneg : ∀ t ∈ Icc s₀ s₁, ∀ x ∈ Metric.closedBall x_c R \ Metric.ball x_c ρ, 0 ≤ w t x)
    (hdt : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Metric.ball x_c R \ Metric.closedBall x_c ρ,
      DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hc2 : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Metric.ball x_c R \ Metric.closedBall x_c ρ,
      ContDiffAt ℝ 2 (w t) x)
    (hinner : ∀ t ∈ Icc s₀ s₁, ∀ x, ‖x - x_c‖ = ρ → η ≤ w t x)
    (hpde : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Metric.ball x_c R \ Metric.closedBall x_c ρ,
      0 ≤ deriv (fun s ↦ w s x) t - ε * Δ (w t) x + fderiv ℝ (w t) x (b t x) + c t x * w t x) :
    ∃ β > 0, ∀ x ∈ Metric.closedBall x_c R \ Metric.ball x_c ρ,
      η * (Real.exp (-β * ‖x - x_c‖ ^ 2) - Real.exp (-β * R ^ 2)) ≤ w s₁ x := by
  have hR_pos : 0 < R := hρ.trans hρR
  let T : ℝ := s₁ - s₀
  have hT_pos : 0 < T := sub_pos.mpr hs
  let c₀ : ℝ := (R ^ 2 - ρ ^ 2) / T + 2 * ε * (d : ℝ) + 2 * M_b * R + Λ + 1
  have hc₀_pos : 0 < c₀ := by have hRρ : 0 < R ^ 2 - ρ ^ 2 := by nlinarith
                              positivity
  let β : ℝ := max 1 (c₀ / (4 * ε * ρ ^ 2))
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hβ_ge1 : 1 ≤ β := le_max_left _ _
  let α : ℝ := β * (R ^ 2 - ρ ^ 2) / T
  have hα_pos : 0 < α := by have hRρ : 0 < R ^ 2 - ρ ^ 2 := by nlinarith
                            positivity
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall x_c R \ Metric.ball x_c ρ
  have hK_compact : IsCompact K := (isCompact_closedBall x_c R).diff Metric.isOpen_ball
  obtain ⟨hint_K, hfr_K⟩ := interior_and_frontier_annulus (x_c := x_c) hρ hρR
  let E : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ Real.exp (-β * ‖x - x_c‖ ^ 2 - α * (s₁ - t))
  let bar : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ η * (E t x - Real.exp (-β * R ^ 2))
  have hE_cont : Continuous (Function.uncurry E) := Real.continuous_exp.comp
    ((continuous_const.mul ((continuous_snd.sub continuous_const).norm.pow 2)).sub
      (continuous_const.mul (continuous_const.sub continuous_fst)))
  have hbar_cont : Continuous (Function.uncurry bar) :=
    continuous_const.mul (hE_cont.sub continuous_const)
  let g : ℝ → ℝ := fun u ↦ Real.exp (-β * u)
  have hg_cd : ContDiff ℝ 2 g := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hE_split : ∀ t x, E t x = Real.exp (-α * (s₁ - t)) * g (‖x - x_c‖ ^ 2) := fun t x ↦ by
    dsimp only [E, g]
    rw [show -β * ‖x - x_c‖ ^ 2 - α * (s₁ - t) = -α * (s₁ - t) + (-β * ‖x - x_c‖ ^ 2) by ring,
      Real.exp_add]
  have hbar_split : ∀ t, bar t = fun x ↦ (η * Real.exp (-α * (s₁ - t))) * g (‖x - x_c‖ ^ 2) -
      η * Real.exp (-β * R ^ 2) := fun t ↦ funext fun x ↦ by
    dsimp only [bar]; rw [hE_split t x]; ring
  have hbar_c2 : ∀ t, ContDiff ℝ 2 (bar t) := fun t ↦ by
    rw [hbar_split t]
    exact (contDiff_const.mul (hg_cd.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ))).sub
      contDiff_const
  have hg_d1 : ∀ u, deriv g u = -β * g u := fun u ↦
    (((hasDerivAt_id u).const_mul (-β)).exp.congr_deriv
      (by dsimp only [g]; simp only [id_eq]; ring)).deriv
  have hg_d2 : ∀ u, deriv (deriv g) u = β ^ 2 * g u := fun u ↦ by
    rw [show deriv g = fun s ↦ -β * g s from funext hg_d1]
    exact ((((hasDerivAt_id u).const_mul (-β)).exp.const_mul (-β)).congr_deriv
      (by dsimp only [g]; simp only [id_eq]; ring)).deriv
  have hge := parabolic_barrier_le_on_compact hK_compact hε hs hcont hbar_cont.continuousOn
    hnonneg (fun t ht x hx ↦ hdt t ht x (hint_K hx)) ?_
    (fun t ht x hx ↦ hc2 t ht x (hint_K hx)) (fun t _ x _ ↦ (hbar_c2 t).contDiffAt)
    (fun t ht x hx ↦ hc_bdd t ht x (hint_K hx))
    (fun t ht x hx ↦ hpde t ht x (hint_K hx)) ?_ ?_
  · exact ⟨β, hβ_pos, fun x hx ↦ by simpa [bar, E] using hge s₁ ⟨hs.le, le_rfl⟩ x hx⟩
  · intro t ht x hx
    have hx_open := hint_K hx
    refine ⟨η * α * E t x, ?_, ?_⟩
    · have h1 : HasDerivAt (fun s : ℝ ↦ s₁ - s) (-1) t :=
        ((hasDerivAt_const t s₁).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hlin : HasDerivAt (fun s : ℝ ↦ -β * ‖x - x_c‖ ^ 2 - α * (s₁ - s)) α t :=
        ((hasDerivAt_const t (-β * ‖x - x_c‖ ^ 2)).fun_sub (h1.const_mul α)).congr_deriv (by ring)
      exact (((hlin.exp).sub_const _).const_mul η).congr_deriv (by dsimp only [E]; ring)
    · have hlap_bar : Δ (bar t) x = η * E t x * (4 * β ^ 2 * ‖x - x_c‖ ^ 2 - 2 * β * (d : ℝ)) := by
        have hgc : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ g (‖y - x_c‖ ^ 2)) x :=
          (hg_cd.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)).contDiffAt
        have hsm : ContDiffAt ℝ 2 ((η * Real.exp (-α * (s₁ - t))) •
            fun y : EuclideanSpace ℝ (Fin d) ↦ g (‖y - x_c‖ ^ 2)) x := contDiffAt_const.smul hgc
        rw [hbar_split t, show (fun y ↦ η * Real.exp (-α * (s₁ - t)) * g (‖y - x_c‖ ^ 2) -
            η * Real.exp (-β * R ^ 2)) = ((η * Real.exp (-α * (s₁ - t))) •
            fun y : EuclideanSpace ℝ (Fin d) ↦ g (‖y - x_c‖ ^ 2)) -
            fun _ ↦ η * Real.exp (-β * R ^ 2) from rfl, hsm.laplacian_sub contDiffAt_const]
        have hlc : Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ η * Real.exp (-β * R ^ 2)) x = 0 := by
          rw [InnerProductSpace.laplacian_const]; rfl
        rw [hlc, sub_zero, InnerProductSpace.laplacian_smul _ hgc, smul_eq_mul,
          laplacian_radial_shift hg_cd x_c x, hg_d1, hg_d2, hE_split t x]; ring
      have hfd_bar : fderiv ℝ (bar t) x (b t x) = (-2 * β * η * E t x) * ⟪x - x_c, b t x⟫_ℝ := by
        rw [hbar_split t, fderiv_sub_const, fderiv_radial_shift hg_cd, hg_d1, hE_split t x]; ring
      have hx_ltR : ‖x - x_c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx_open.1
      have hx_gtρ : ρ < ‖x - x_c‖ := by
        have := hx_open.2; rw [Metric.mem_closedBall, dist_eq_norm, not_le] at this; exact this
      have hbar_le : bar t x ≤ η * E t x := by
        dsimp only [bar]; linarith [mul_pos hη (Real.exp_pos (-β * R ^ 2))]
      have hfd_bd : fderiv ℝ (bar t) x (b t x) ≤ η * E t x * (2 * β * M_b * R) := by
        rw [hfd_bar]
        have hcs : |⟪x - x_c, b t x⟫_ℝ| ≤ R * M_b :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul hx_ltR.le (hb_bdd t ht x hx_open) (norm_nonneg _) hR_pos.le)
        have hmul := mul_le_mul_of_nonneg_left (neg_le_neg (abs_le.mp hcs).1)
          (by positivity : 0 ≤ 2 * β * η * E t x)
        calc (-2 * β * η * E t x) * ⟪x - x_c, b t x⟫_ℝ
            = 2 * β * η * E t x * (-⟪x - x_c, b t x⟫_ℝ) := by ring
          _ ≤ 2 * β * η * E t x * (- -(R * M_b)) := hmul
          _ = η * E t x * (2 * β * M_b * R) := by ring
      have hβ_dom : α + 2 * ε * β * (d : ℝ) + 2 * β * M_b * R + Λ ≤ 4 * ε * β ^ 2 * ρ ^ 2 := by
        have h1 : c₀ ≤ 4 * ε * β * ρ ^ 2 := by
          have hm := le_max_right (1 : ℝ) (c₀ / (4 * ε * ρ ^ 2))
          rw [div_le_iff₀ (by positivity)] at hm; linarith
        have h2 : c₀ * β ≤ 4 * ε * β ^ 2 * ρ ^ 2 :=
          (mul_le_mul_of_nonneg_right h1 hβ_pos.le).trans_eq (by ring)
        have hα_eq : (R ^ 2 - ρ ^ 2) / T * β = α := by dsimp only [α]; ring
        have hΛ_le : Λ ≤ Λ * β := le_mul_of_one_le_right hΛ hβ_ge1
        have hc₀β : c₀ * β = α + 2 * ε * β * (d : ℝ) + 2 * β * M_b * R + Λ * β + β := by
          dsimp only [c₀]; rw [← hα_eq]; ring
        linarith
      have h4sq : 4 * ε * β ^ 2 * ρ ^ 2 ≤ 4 * ε * β ^ 2 * ‖x - x_c‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hx_gtρ.le) (by positivity)
      have hΛ_le : Λ * bar t x ≤ Λ * (η * E t x) := mul_le_mul_of_nonneg_left hbar_le hΛ
      have hcoef_np :
          α - ε * (4 * β ^ 2 * ‖x - x_c‖ ^ 2 - 2 * β * (d : ℝ)) + 2 * β * M_b * R + Λ ≤ 0 := by
        linarith
      calc η * α * E t x - ε * Δ (bar t) x + fderiv ℝ (bar t) x (b t x) + Λ * bar t x
          ≤ η * α * E t x - ε * (η * E t x * (4 * β ^ 2 * ‖x - x_c‖ ^ 2 - 2 * β * (d : ℝ))) +
              η * E t x * (2 * β * M_b * R) + Λ * (η * E t x) := by
            rw [hlap_bar]; linarith [hfd_bd, hΛ_le]
        _ = (η * E t x) * (α - ε * (4 * β ^ 2 * ‖x - x_c‖ ^ 2 - 2 * β * (d : ℝ)) +
              2 * β * M_b * R + Λ) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_pos hη (Real.exp_pos _)).le hcoef_np
  · intro x hx
    have hgeρ : ρ ≤ ‖x - x_c‖ := by
      have := hx.2; rw [Metric.mem_ball, dist_eq_norm, not_lt] at this; exact this
    have hsq : ρ ^ 2 ≤ ‖x - x_c‖ ^ 2 := sq_le_sq' (by linarith) hgeρ
    have hexp_le : E s₀ x ≤ Real.exp (-β * R ^ 2) := by
      apply Real.exp_le_exp.mpr; dsimp only [α, T]
      have hcancel : β * (R ^ 2 - ρ ^ 2) / (s₁ - s₀) * (s₁ - s₀) = β * (R ^ 2 - ρ ^ 2) :=
        div_mul_cancel₀ _ hT_pos.ne'
      nlinarith
    have hbar_nonpos : bar s₀ x ≤ 0 := by dsimp only [bar]; nlinarith
    exact hbar_nonpos.trans (hnonneg s₀ ⟨le_rfl, hs.le⟩ x hx)
  · intro t ht x hx
    have hxK : x ∈ K := hK_compact.isClosed.closure_eq ▸ hx.1
    rcases hfr_K x hx with hR | hρeq
    · have hle : E t x ≤ Real.exp (-β * R ^ 2) :=
        Real.exp_le_exp.mpr (by rw [hR]; linarith [mul_nonneg hα_pos.le (sub_nonneg.mpr ht.2)])
      have hbar_np : bar t x ≤ 0 := by dsimp only [bar]; nlinarith
      exact hbar_np.trans (hnonneg t ht x hxK)
    · have hE_le : E t x ≤ 1 := Real.exp_le_one_iff.mpr
        (by linarith [mul_nonneg hβ_pos.le (sq_nonneg ‖x - x_c‖),
          mul_nonneg hα_pos.le (sub_nonneg.mpr ht.2)])
      have hbar_le : bar t x ≤ η := by dsimp only [bar]; nlinarith [Real.exp_pos (-β * R ^ 2)]
      exact hbar_le.trans (hinner t ht x hρeq)

end Barriers

section StrongPositivity

/-- **Strong parabolic positivity with bounded time-dependent drift.** Let
`U ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 0`) be open and preconnected, `ε > 0`, `M_b ≥ 0`, `Λ ≥ 0`,
and `t₀ < T`. Suppose `w` is continuous and nonnegative on `[t₀, T] × U`, differentiable in time
and `C²` in space on `(t₀, T) × U`, and satisfies
`0 ≤ ∂_t w - ε Δ w + fderiv ℝ (w t) x (b t x) + c t x * w t x` on `(t₀, T) × U` with
`‖b t x‖ ≤ M_b` and `c t x ≤ Λ`. If `0 < w t₀ x₀` at some point `x₀ ∈ U`, then `0 < w t x` for
all `t ∈ (t₀, T]` and `x ∈ U`. -/
theorem parabolic_strict_pos_of_nonneg_supersol {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {ε M_b Λ t₀ T : ℝ} (hε : 0 < ε) (hMb : 0 ≤ M_b) (hΛ : 0 ≤ Λ) (ht₀T : t₀ < T)
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hb : ∀ t ∈ Ioo t₀ T, ∀ x ∈ U, ‖b t x‖ ≤ M_b)
    (hc : ∀ t ∈ Ioo t₀ T, ∀ x ∈ U, c t x ≤ Λ)
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc t₀ T ×ˢ U))
    (hw_nonneg : ∀ t ∈ Icc t₀ T, ∀ x ∈ U, 0 ≤ w t x)
    (hw_dt : ∀ t ∈ Ioo t₀ T, ∀ x ∈ U, DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hw_c2 : ∀ t ∈ Ioo t₀ T, ∀ x ∈ U, ContDiffAt ℝ 2 (w t) x)
    (hpde : ∀ t ∈ Ioo t₀ T, ∀ x ∈ U,
      0 ≤ deriv (fun s ↦ w s x) t - ε * Δ (w t) x + fderiv ℝ (w t) x (b t x) + c t x * w t x)
    (hx₀ : ∃ x₀ ∈ U, 0 < w t₀ x₀) :
    ∀ t ∈ Ioc t₀ T, ∀ x ∈ U, 0 < w t x := by
  have hspread : ∀ {s₀ t : ℝ} {x : EuclideanSpace ℝ (Fin d)} {R : ℝ},
      s₀ ∈ Icc t₀ T → t ∈ Ioc s₀ T → 0 < R → Metric.closedBall x R ⊆ U → 0 < w s₀ x →
      ∀ y ∈ Metric.ball x R, 0 < w t y := by
    intro s₀ t x R hs₀ ht hR hball hx_pos y hy
    have hst : s₀ < t := ht.1
    have hcc_sub : Icc s₀ t ⊆ Icc t₀ T := fun s hs ↦ ⟨hs₀.1.trans hs.1, hs.2.trans ht.2⟩
    have hoo_sub : Ioo s₀ t ⊆ Ioo t₀ T :=
      fun s hs ↦ ⟨hs₀.1.trans_lt hs.1, hs.2.trans_le ht.2⟩
    have hcx : ContinuousAt (w s₀) x := by
      have hw_s₀ : ContinuousOn (w s₀) U :=
        hw_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦ ⟨hs₀, hz⟩
      exact (hw_s₀.continuousWithinAt (hball (Metric.mem_closedBall_self hR.le))).continuousAt
        (hU_open.mem_nhds (hball (Metric.mem_closedBall_self hR.le)))
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hcx (w s₀ x / 2) (half_pos hx_pos)
    let r : ℝ := min (r₁ / 2) (R / 2)
    have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (half_pos hR)
    have hball_r : Metric.closedBall x r ⊆ U :=
      (Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (half_le_self hR.le))).trans
        hball
    have hinit_r : ∀ z ∈ Metric.closedBall x r, w s₀ x / 2 ≤ w s₀ z := fun z hz ↦ by
      have hdist : dist z x < r₁ :=
        (Metric.mem_closedBall.mp hz).trans_lt (by linarith [min_le_left (r₁ / 2) (R / 2)])
      have h2 := hr₁ hdist; rw [Real.dist_eq] at h2; linarith [(abs_lt.mp h2).1]
    obtain ⟨lam, hlam_pos, hpers⟩ := ball_persistence_lower_bound hε hMb hΛ hst hr_pos
      (half_pos hx_pos)
      (fun s hs z hz ↦ hb s (hoo_sub hs) z (hball_r (Metric.ball_subset_closedBall hz)))
      (fun s hs z hz ↦ hc s (hoo_sub hs) z (hball_r (Metric.ball_subset_closedBall hz)))
      (hw_cont.mono (prod_mono hcc_sub hball_r))
      (fun s hs z hz ↦ hw_nonneg s (hcc_sub hs) z (hball_r hz))
      (fun s hs z hz ↦ hw_dt s (hoo_sub hs) z (hball_r (Metric.ball_subset_closedBall hz)))
      (fun s hs z hz ↦ hw_c2 s (hoo_sub hs) z (hball_r (Metric.ball_subset_closedBall hz)))
      hinit_r
      (fun s hs z hz ↦ hpde s (hoo_sub hs) z (hball_r (Metric.ball_subset_closedBall hz)))
    let ρ : ℝ := r / 2
    have hρ_pos : 0 < ρ := half_pos hr_pos
    have hρR : ρ < R := by dsimp only [ρ]; linarith [min_le_right (r₁ / 2) (R / 2)]
    by_cases hy_in : y ∈ Metric.ball x ρ
    · have h1 := hpers t ⟨hst.le, le_rfl⟩ y (Metric.closedBall_subset_closedBall
        (half_le_self hr_pos.le) (Metric.ball_subset_closedBall hy_in))
      have hy_lt : ‖y - x‖ < r := by
        have hmy := Metric.mem_ball.mp hy_in; rw [dist_eq_norm] at hmy
        dsimp only [ρ] at hmy; linarith
      have hq_pos : 0 < 1 - ‖y - x‖ ^ 2 / r ^ 2 := by
        have hsq : ‖y - x‖ ^ 2 < r ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (y - x)]) hy_lt
        linarith [(div_lt_one (sq_pos_of_pos hr_pos)).mpr hsq]
      have hlb : 0 < w s₀ x / 2 * Real.exp (-lam * (t - s₀)) * (1 - ‖y - x‖ ^ 2 / r ^ 2) ^ 2 :=
        mul_pos (mul_pos (half_pos hx_pos) (Real.exp_pos _)) (sq_pos_of_pos hq_pos)
      linarith
    · let η : ℝ := w s₀ x / 2 * Real.exp (-lam * (t - s₀)) * (3 / 4) ^ 2
      have hη_pos : 0 < η := by positivity
      have hinner : ∀ s ∈ Icc s₀ t, ∀ z, ‖z - x‖ = ρ → η ≤ w s z := fun s hs z hz ↦ by
        have h1 := hpers s hs z
          (by rw [Metric.mem_closedBall, dist_eq_norm, hz]; exact half_le_self hr_pos.le)
        rw [show 1 - ‖z - x‖ ^ 2 / r ^ 2 = 3 / 4 by
          rw [hz]; dsimp only [ρ]; field_simp [hr_pos.ne']; ring] at h1
        have hexp : Real.exp (-lam * (t - s₀)) ≤ Real.exp (-lam * (s - s₀)) :=
          Real.exp_le_exp.mpr (by nlinarith [hs.2])
        have h_et : η ≤ w s₀ x / 2 * Real.exp (-lam * (s - s₀)) * (3 / 4) ^ 2 := by
          dsimp only [η]; nlinarith
        linarith
      obtain ⟨β, hβ_pos, hann⟩ := annulus_gaussian_lower_bound hε hMb hΛ hst hρ_pos hρR hη_pos
        (fun s hs z hz ↦ hb s (hoo_sub hs) z (hball (Metric.ball_subset_closedBall hz.1)))
        (fun s hs z hz ↦ hc s (hoo_sub hs) z (hball (Metric.ball_subset_closedBall hz.1)))
        (hw_cont.mono (prod_mono hcc_sub fun z hz ↦ hball hz.1))
        (fun s hs z hz ↦ hw_nonneg s (hcc_sub hs) z (hball hz.1))
        (fun s hs z hz ↦ hw_dt s (hoo_sub hs) z (hball (Metric.ball_subset_closedBall hz.1)))
        (fun s hs z hz ↦ hw_c2 s (hoo_sub hs) z (hball (Metric.ball_subset_closedBall hz.1)))
        hinner (fun s hs z hz ↦ hpde s (hoo_sub hs) z (hball (Metric.ball_subset_closedBall hz.1)))
      have h1 := hann y ⟨Metric.ball_subset_closedBall hy, hy_in⟩
      have hy_ltR : ‖y - x‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hexp_lt : Real.exp (-β * R ^ 2) < Real.exp (-β * ‖y - x‖ ^ 2) :=
        Real.exp_lt_exp.mpr (by nlinarith [sq_lt_sq' (by linarith [norm_nonneg (y - x)]) hy_ltR])
      nlinarith
  obtain ⟨x₀, hx₀U, hpos₀⟩ := hx₀
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | x ∈ U ∧ ∀ t ∈ Ioc t₀ T, 0 < w t x}
  have hx₀_S : x₀ ∈ S := ⟨hx₀U, fun t ht ↦ by
    obtain ⟨R, hR_pos, hR⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀U
    exact hspread ⟨le_rfl, ht₀T.le⟩ ht (half_pos hR_pos)
      ((Metric.closedBall_subset_ball (half_lt_self hR_pos)).trans hR) hpos₀ x₀
      (Metric.mem_ball_self (half_pos hR_pos))⟩
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨R, hR_pos, hR⟩ := Metric.isOpen_iff.mp hU_open x hx.1
    refine ⟨R / 2, half_pos hR_pos,
      fun y hy ↦ ⟨hR (Metric.ball_subset_ball (half_le_self hR_pos.le) hy), fun t ht ↦ ?_⟩⟩
    let s₀ : ℝ := (t₀ + t) / 2
    have hs₀_gt : s₀ ∈ Ioc t₀ T := ⟨by dsimp only [s₀]; linarith [ht.1],
      by dsimp only [s₀]; linarith [ht.1, ht.2]⟩
    exact hspread (Ioc_subset_Icc_self hs₀_gt) ⟨by dsimp only [s₀]; linarith [ht.1], ht.2⟩
      (half_pos hR_pos) ((Metric.closedBall_subset_ball (half_lt_self hR_pos)).trans hR)
      (hx.2 s₀ hs₀_gt) y hy
  have hS_closed_in : ∀ y ∈ U, y ∈ closure S → y ∈ S := by
    intro y hyU hy_cl
    obtain ⟨R, hR_pos, hR⟩ := Metric.isOpen_iff.mp hU_open y hyU
    obtain ⟨x, hx_S, hx_dist⟩ := Metric.mem_closure_iff.mp hy_cl (R / 3) (by positivity)
    have hball_x : Metric.closedBall x (R / 2) ⊆ U := fun z hz ↦ hR <| by
      rw [Metric.mem_ball]
      linarith [dist_triangle z x y, Metric.mem_closedBall.mp hz, (dist_comm x y).symm ▸ hx_dist]
    refine ⟨hyU, fun t ht ↦ ?_⟩
    let s₀ : ℝ := (t₀ + t) / 2
    have hs₀_gt : s₀ ∈ Ioc t₀ T := ⟨by dsimp only [s₀]; linarith [ht.1],
      by dsimp only [s₀]; linarith [ht.1, ht.2]⟩
    exact hspread (Ioc_subset_Icc_self hs₀_gt) ⟨by dsimp only [s₀]; linarith [ht.1], ht.2⟩
      (half_pos hR_pos) hball_x (hx_S.2 s₀ hs₀_gt) y (by rw [Metric.mem_ball]; linarith)
  have hcompl_open : IsOpen (U \ S) := by
    have hEq : U \ S = U ∩ (closure S)ᶜ := by
      ext y; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 (hS_closed_in y h1 h3)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 (subset_closure h3)⟩⟩
    rw [hEq]; exact hU_open.inter isClosed_closure.isOpen_compl
  have hS_eq : S = U := by
    have hcov : U ⊆ S ∪ (U \ S) := fun z hz ↦ by by_cases h : z ∈ S <;> simp [hz, h]
    have hne_right : ¬ (U ∩ (U \ S)).Nonempty := fun hne ↦ by
      obtain ⟨z, -, hzS, -, hnot⟩ := hU_conn S (U \ S) hS_open hcompl_open hcov
        ⟨x₀, hx₀U, hx₀_S⟩ hne
      exact hnot hzS
    ext z; exact ⟨fun hz ↦ hz.1, fun hz ↦ by by_contra hnot; exact hne_right ⟨z, hz, hz, hnot⟩⟩
  intro t ht x hxU
  exact ((hS_eq ▸ hxU).2) t ht

private abbrev coord1D : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ

/-- **One-dimensional strong parabolic positivity with bounded time-dependent drift.**
Specialization of `parabolic_strict_pos_of_nonneg_supersol` to an open preconnected set
`U ⊆ ℝ` via the linear equivalence `EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ`. -/
theorem parabolic_strict_pos_of_nonneg_supersol_1D {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {ε M_b Λ t₀ T : ℝ} (hε : 0 < ε) (hMb : 0 ≤ M_b) (hΛ : 0 ≤ Λ) (ht₀T : t₀ < T)
    {b c w : ℝ → ℝ → ℝ}
    (hb : ∀ t ∈ Ioo t₀ T, ∀ x ∈ U, |b t x| ≤ M_b)
    (hc : ∀ t ∈ Ioo t₀ T, ∀ x ∈ U, c t x ≤ Λ)
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc t₀ T ×ˢ U))
    (hw_nonneg : ∀ t ∈ Icc t₀ T, ∀ x ∈ U, 0 ≤ w t x)
    (hw_dt : ∀ t ∈ Ioo t₀ T, ∀ x ∈ U, DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hw_c2 : ∀ t ∈ Ioo t₀ T, ∀ x ∈ U, ContDiffAt ℝ 2 (w t) x)
    (hpde : ∀ t ∈ Ioo t₀ T, ∀ x ∈ U,
      0 ≤ deriv (fun s ↦ w s x) t - ε * deriv (deriv (w t)) x +
        b t x * deriv (w t) x + c t x * w t x)
    (hx₀ : ∃ x₀ ∈ U, 0 < w t₀ x₀) :
    ∀ t ∈ Ioc t₀ T, ∀ x ∈ U, 0 < w t x := by
  let U₁ : Set (EuclideanSpace ℝ (Fin 1)) := coord1D ⁻¹' U
  have hU₁_open : IsOpen U₁ := hU_open.preimage coord1D.continuous
  have hU₁_eq : U₁ = coord1D.symm '' U := by
    ext z; exact ⟨fun hz ↦ ⟨coord1D z, hz, coord1D.symm_apply_apply z⟩,
      by rintro ⟨x, hx, rfl⟩; simpa [U₁] using hx⟩
  have hU₁_conn : IsPreconnected U₁ :=
    hU₁_eq ▸ hU_conn.image coord1D.symm coord1D.symm.continuous.continuousOn
  let b₁ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun t z ↦ EuclideanSpace.single 0 (b t (coord1D z))
  let c₁ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t z ↦ c t (coord1D z)
  let w₁ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t z ↦ w t (coord1D z)
  have hw₁_cont : ContinuousOn (Function.uncurry w₁) (Icc t₀ T ×ˢ U₁) :=
    hw_cont.comp (continuous_id.prodMap coord1D.continuous).continuousOn fun p hp ↦ ⟨hp.1, hp.2⟩
  have hlap : ∀ (f : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 1)),
      Δ (f ∘ coord1D) z = deriv (deriv f) (coord1D z) := fun f z ↦ by
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ coord1D)
      (EuclideanSpace.basisFun (Fin 1) ℝ)) z]
    simp [iteratedFDeriv_two_apply, coord1D.fderiv_fderiv_comp_right_apply]
  have hfd : ∀ (f : ℝ → ℝ) (B : ℝ) (z : EuclideanSpace ℝ (Fin 1)),
      fderiv ℝ (f ∘ coord1D) z (EuclideanSpace.single 0 B) = B * deriv f (coord1D z) :=
    fun f B z ↦ by rw [coord1D.comp_right_fderiv]; simp [smul_eq_mul]
  obtain ⟨x₀, hx₀U, hpos₀⟩ := hx₀
  have hpos := parabolic_strict_pos_of_nonneg_supersol (U := U₁) hU₁_open hU₁_conn
    hε hMb hΛ ht₀T (b := b₁) (c := c₁) (w := w₁)
    (fun t ht z hz ↦ by
      rw [show ‖b₁ t z‖ = |b t (coord1D z)| by simp [b₁, PiLp.norm_single, Real.norm_eq_abs]]
      exact hb t ht (coord1D z) hz)
    (fun t ht z hz ↦ hc t ht (coord1D z) hz)
    hw₁_cont
    (fun t ht z hz ↦ hw_nonneg t ht (coord1D z) hz)
    (fun t ht z hz ↦ hw_dt t ht (coord1D z) hz)
    (fun t ht z hz ↦ (hw_c2 t ht (coord1D z) hz).comp z coord1D.contDiff.contDiffAt)
    (fun t ht z hz ↦ by
      change 0 ≤ deriv (fun s ↦ w s (coord1D z)) t - ε * Δ (w t ∘ coord1D) z +
        fderiv ℝ (w t ∘ coord1D) z (EuclideanSpace.single 0 (b t (coord1D z))) +
        c t (coord1D z) * w t (coord1D z)
      rw [hlap, hfd]
      exact hpde t ht (coord1D z) hz)
    ⟨coord1D.symm x₀, by simpa [U₁] using hx₀U, by simpa [w₁] using hpos₀⟩
  intro t ht x hxU
  simpa [w₁] using hpos t ht (coord1D.symm x) (by simpa [U₁] using hxU)

end StrongPositivity

section Witnesses

/-- Time derivative, Laplacian, and drift identity for the damped drifted heat kernel
`w(s, y) = exp(-s) * heatKernel (s + 1) (y - s • v)` on any finite-dimensional real inner
product space `E`. -/
private lemma hasDerivAt_damped_drifted_heatKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (v : E) {t : ℝ} (ht : 0 < t + 1) (x : E) :
    let w : ℝ → E → ℝ := fun s y ↦ Real.exp (-s) * TauCeti.heatKernel (s + 1) (y - s • v)
    HasDerivAt (fun s ↦ w s x) (Δ (w t) x - fderiv ℝ (w t) x v - w t x) t := by
  intro w
  let K : ℝ → E → ℝ := TauCeti.heatKernel
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  let p : ℝ := -d / 2
  have hnorm_d : HasDerivAt (fun s : ℝ ↦ ‖x - s • v‖ ^ 2) (-2 * ⟪x - t • v, v⟫_ℝ) t := by
    have hsq : ∀ s : ℝ, ‖x - s • v‖ ^ 2 = ‖x‖ ^ 2 - 2 * s * ⟪x, v⟫_ℝ + s ^ 2 * ‖v‖ ^ 2 :=
      fun s ↦ by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
    simp_rw [hsq]
    have h1 := ((hasDerivAt_const t (‖x‖ ^ 2)).sub (((hasDerivAt_id t).const_mul 2).mul_const
      ⟪x, v⟫_ℝ)).add (((hasDerivAt_id t).pow 2).mul_const (‖v‖ ^ 2))
    refine h1.congr_deriv ?_
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [id_eq, Nat.cast_ofNat]; ring
  have hK_eq : ∀ s y, K s y = (4 * Real.pi * s) ^ p * Real.exp (-‖y‖ ^ 2 / (4 * s)) :=
    fun s y ↦ TauCeti.heatKernel_apply s y
  have h4t : 0 < 4 * (t + 1) := by positivity
  have h4πt : 0 < 4 * Real.pi * (t + 1) := by positivity
  have hlin : HasDerivAt (fun s ↦ s + 1) 1 t := by
    simpa using (hasDerivAt_id t).add_const (1 : ℝ)
  have hpow : HasDerivAt (fun s ↦ (4 * Real.pi * (s + 1)) ^ p)
      (4 * Real.pi * p * (4 * Real.pi * (t + 1)) ^ p / (4 * Real.pi * (t + 1))) t := by
    have h2 := (((hasDerivAt_id t).add_const 1).const_mul (4 * Real.pi)).rpow_const (p := p)
      (Or.inl h4πt.ne')
    refine h2.congr_deriv ?_
    rw [id, Real.rpow_sub_one h4πt.ne']; ring
  have harg : HasDerivAt (fun s ↦ -‖x - s • v‖ ^ 2 / (4 * (s + 1)))
      ((2 * ⟪x - t • v, v⟫_ℝ * (4 * (t + 1)) + ‖x - t • v‖ ^ 2 * 4) / (4 * (t + 1)) ^ 2) t := by
    have hd := hnorm_d.neg.div (hlin.const_mul 4) h4t.ne'
    refine hd.congr_deriv ?_; simp only [Pi.neg_apply]; ring
  have hK_dt : HasDerivAt (fun s ↦ K (s + 1) (x - s • v))
      ((‖x - t • v‖ ^ 2 / (4 * (t + 1) ^ 2) - d / (2 * (t + 1)) +
        ⟪x - t • v, v⟫_ℝ / (2 * (t + 1))) * K (t + 1) (x - t • v)) t := by
    have hfn : (fun s ↦ K (s + 1) (x - s • v)) =
        fun s ↦ (4 * Real.pi * (s + 1)) ^ p * Real.exp (-‖x - s • v‖ ^ 2 / (4 * (s + 1))) :=
      funext fun s ↦ hK_eq (s + 1) (x - s • v)
    rw [hfn]
    refine (hpow.mul harg.exp).congr_deriv ?_
    rw [hK_eq (t + 1) (x - t • v)]; field_simp; simp only [p, neg_div]; ring
  have hw_dt := (by simpa using (hasDerivAt_id t).neg.exp :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t).mul hK_dt
  have hlap : Δ (w t) x =
      Real.exp (-t) * ((‖x - t • v‖ ^ 2 / (4 * (t + 1) ^ 2) - d / (2 * (t + 1))) *
        K (t + 1) (x - t • v)) := by
    have hEq : w t = Real.exp (-t) • fun y : E ↦ K (t + 1) (y - t • v) := rfl
    have hcd : ContDiffAt ℝ 2 (fun y : E ↦ K (t + 1) (y - t • v)) x :=
      ((TauCeti.contDiff_heatKernel (t + 1)).comp (contDiff_id.sub contDiff_const)).contDiffAt
    have hsh : Δ (fun y : E ↦ K (t + 1) (y - t • v)) x = Δ (K (t + 1)) (x - t • v) := by
      simpa [sub_eq_add_neg] using
        congrFun (TauCeti.laplacian_comp_add_right (K (t + 1)) (-(t • v))) x
    rw [hEq, InnerProductSpace.laplacian_smul _ hcd, smul_eq_mul, hsh, TauCeti.laplacian_heatKernel]
  have hfd : fderiv ℝ (w t) x v =
      Real.exp (-t) * (-(⟪x - t • v, v⟫_ℝ / (2 * (t + 1))) * K (t + 1) (x - t • v)) := by
    let p_k : ℝ := Real.exp (-t) * (4 * Real.pi * (t + 1)) ^ p
    let g_k : ℝ → ℝ := fun u ↦ Real.exp (-(4 * (t + 1))⁻¹ * u)
    have hg_cd : ContDiff ℝ 2 g_k := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    have hg_d : ∀ u, deriv g_k u = -(4 * (t + 1))⁻¹ * g_k u := fun u ↦
      (((hasDerivAt_id u).const_mul (-(4 * (t + 1))⁻¹)).exp.congr_deriv
        (by dsimp only [g_k]; simp only [id_eq]; ring)).deriv
    have hw_fn : w t = fun y : E ↦ p_k * g_k (‖y - t • v‖ ^ 2) := funext fun y ↦ by
      dsimp only [w, p_k, g_k]; rw [TauCeti.heatKernel_apply]
      simp only [d, p, show -‖y - t • v‖ ^ 2 / (4 * (t + 1)) =
        -(4 * (t + 1))⁻¹ * ‖y - t • v‖ ^ 2 by ring]; ring
    rw [hw_fn, fderiv_radial_shift hg_cd, hg_d, hK_eq (t + 1) (x - t • v)]
    dsimp only [p_k, g_k]
    rw [show -(4 * (t + 1))⁻¹ * ‖x - t • v‖ ^ 2 = -‖x - t • v‖ ^ 2 / (4 * (t + 1)) by ring]
    field_simp; ring
  refine hw_dt.congr_deriv ?_; rw [hlap, hfd]; dsimp only [w]; ring

private lemma continuousOn_damped_drifted_heatKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : E) {a b : ℝ} (ha : 0 < a + 1) :
    ContinuousOn (Function.uncurry fun t x ↦
      Real.exp (-t) * TauCeti.heatKernel (t + 1) (x - t • v)) (Icc a b ×ˢ univ) := by
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  have hfn : (Function.uncurry fun t x ↦ Real.exp (-t) * TauCeti.heatKernel (t + 1) (x - t • v)) =
      fun q : ℝ × E ↦ Real.exp (-q.1) * ((4 * Real.pi * (q.1 + 1)) ^ (-d / 2) *
        Real.exp (-‖q.2 - q.1 • v‖ ^ 2 / (4 * (q.1 + 1)))) := by
    ext ⟨t, x⟩; exact congrArg (Real.exp (-t) * ·) (TauCeti.heatKernel_apply (t + 1) (x - t • v))
  have hpos_t : ∀ q ∈ Icc a b ×ˢ (univ : Set E), 0 < q.1 + 1 :=
    fun q hq ↦ lt_of_lt_of_le ha (by linarith [hq.1.1])
  rw [hfn]
  refine (continuous_fst.neg.rexp).continuousOn.mul ?_
  refine ((continuous_const.mul (continuous_fst.add continuous_const)).continuousOn.rpow_const
    fun q hq ↦ Or.inl (by
      have := hpos_t q hq; change 4 * Real.pi * (q.1 + 1) ≠ 0; positivity)).mul ?_
  refine (ContinuousOn.div ?_ ?_ ?_).rexp
  · exact ((continuous_snd.sub (continuous_fst.smul continuous_const)).norm.pow 2).neg.continuousOn
  · exact (continuous_const.mul (continuous_fst.add continuous_const)).continuousOn
  · intro q hq; have := hpos_t q hq; change 4 * (q.1 + 1) ≠ 0; positivity

/-- **Non-vacuity witness in 2D (`EuclideanSpace ℝ (Fin 2)`).** The damped drifted 2D heat kernel
`w(t, x) = exp(-t) * heatKernel (t + 1) (x - t • e₀)` solves
`∂_t w - Δ w + fderiv ℝ (w t) x e₀ + w = 0`, so `parabolic_strict_pos_of_nonneg_supersol` yields
strict positivity on `(0, 1] × ball 0 2`. -/
theorem parabolic_strict_pos_heatKernel_witness :
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun t x ↦ Real.exp (-t) * TauCeti.heatKernel (t + 1) (x - t • v)
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2, 0 < w t x := by
  intro v w
  have hv_norm : ‖v‖ ≤ 1 := by simp [v, PiLp.norm_single]
  have hw_cont : ContinuousOn (Function.uncurry w)
      (Icc (0 : ℝ) 1 ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
    (continuousOn_damped_drifted_heatKernel v (a := 0) (b := 1) (by norm_num)).mono
      (prod_mono Subset.rfl (subset_univ _))
  refine parabolic_strict_pos_of_nonneg_supersol (U := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)
    Metric.isOpen_ball (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 2).isPreconnected
    (ε := 1) (M_b := 1) (Λ := 1) (t₀ := 0) (T := 1) one_pos zero_le_one zero_le_one zero_lt_one
    (b := fun _ _ ↦ v) (c := fun _ _ ↦ 1) (w := w)
    (fun _ _ _ _ ↦ hv_norm) (fun _ _ _ _ ↦ le_rfl) hw_cont
    (fun t ht x _ ↦
      mul_nonneg (Real.exp_pos _).le (TauCeti.heatKernel_pos (by linarith [ht.1]) _).le)
    (fun t ht x _ ↦
      (hasDerivAt_damped_drifted_heatKernel v (by linarith [ht.1]) x).differentiableAt)
    (fun t _ x _ ↦ (contDiffAt_const.mul ((TauCeti.contDiff_heatKernel (t + 1)).comp
      (contDiff_id.sub contDiff_const)).contDiffAt))
    (fun t ht x _ ↦ by
      rw [(hasDerivAt_damped_drifted_heatKernel v (by linarith [ht.1]) x).deriv]; linarith)
    ⟨0, Metric.mem_ball_self (by norm_num),
      mul_pos (Real.exp_pos _) (TauCeti.heatKernel_pos (by norm_num) _)⟩

/-- **Non-vacuity witness in 1D (`(0, π)`).** The damped drifted 1D heat kernel
`w(t, x) = exp(-t) * heatKernel (t + 1) (x - t)` on `(0, π)` solves
`∂_t w - ∂ₓ² w + ∂ₓ w + w = 0`, so `parabolic_strict_pos_of_nonneg_supersol_1D` yields strict
positivity on `(0, 1] × (0, π)`. -/
theorem parabolic_strict_pos_1D_heatKernel_witness :
    let w : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-t) * TauCeti.heatKernel (t + 1) (x - t)
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) Real.pi, 0 < w t x := by
  intro w
  have hw_cont : ContinuousOn (Function.uncurry w) (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi) := by
    simpa [w] using (continuousOn_damped_drifted_heatKernel (1 : ℝ) (a := 0) (b := 1)
      (by norm_num)).mono (prod_mono Subset.rfl (subset_univ _))
  have hlap_1d : ∀ (f : ℝ → ℝ) (x : ℝ), Δ f x = deriv (deriv f) x := fun f x ↦ by
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (OrthonormalBasis.singleton Unit ℝ)) x]
    simp [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_succ, Fin.prod_univ_two]
  refine parabolic_strict_pos_of_nonneg_supersol_1D (U := Ioo (0 : ℝ) Real.pi)
    isOpen_Ioo (convex_Ioo (0 : ℝ) Real.pi).isPreconnected
    (ε := 1) (M_b := 1) (Λ := 1) (t₀ := 0) (T := 1) one_pos zero_le_one zero_le_one zero_lt_one
    (b := fun _ _ ↦ 1) (c := fun _ _ ↦ 1) (w := w)
    (fun _ _ _ _ ↦ by norm_num) (fun _ _ _ _ ↦ le_rfl) hw_cont
    (fun t ht x _ ↦
      mul_nonneg (Real.exp_pos _).le (TauCeti.heatKernel_pos (by linarith [ht.1]) _).le)
    (fun t ht x _ ↦ by
      simpa [w] using (hasDerivAt_damped_drifted_heatKernel (1 : ℝ)
        (by linarith [ht.1]) x).differentiableAt)
    (fun t _ x _ ↦ (contDiffAt_const.mul ((TauCeti.contDiff_heatKernel (t + 1)).comp
      (contDiff_id.sub contDiff_const)).contDiffAt))
    (fun t ht x _ ↦ by
      have hd := hasDerivAt_damped_drifted_heatKernel (1 : ℝ) (by linarith [ht.1]) x
      have hfd1 : fderiv ℝ (w t) x (1 : ℝ) = deriv (w t) x := by
        rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul]
      have hw_dt : deriv (fun s ↦ w s x) t = Δ (w t) x - fderiv ℝ (w t) x (1 : ℝ) - w t x := by
        simpa [w] using hd.deriv
      rw [hw_dt, hlap_1d, hfd1]; ring_nf; exact le_rfl)
    ⟨1, ⟨zero_lt_one, by linarith [Real.pi_gt_three]⟩,
      mul_pos (Real.exp_pos _) (TauCeti.heatKernel_pos (by norm_num) _)⟩

/-- **Sharpness counterexample for vanishing diffusivity (`ε = 0`).** On `U = ℝ`, a stationary
smooth bump function `w(t, x) = φ(x)` with `φ ≥ 0`, `φ(0) = 1 > 0`, and `φ(2) = 0` satisfies all
regularity and PDE hypotheses of `parabolic_strict_pos_of_nonneg_supersol_1D` with `ε = 0` and
`b = c = 0`, yet positivity fails to propagate to `(1, 2)`. -/
theorem not_strict_pos_of_zero_diffusivity :
    ∃ w : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry w) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, 0 ≤ w t x) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ, DifferentiableAt ℝ (fun s ↦ w s x) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ, ContDiffAt ℝ 2 (w t) x) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ,
        0 ≤ deriv (fun s ↦ w s x) t - (0 : ℝ) * deriv (deriv (w t)) x +
          (0 : ℝ) * deriv (w t) x + (0 : ℝ) * w t x) ∧
      (∃ x₀ ∈ (univ : Set ℝ), 0 < w 0 x₀) ∧
      ¬ (∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ (univ : Set ℝ), 0 < w t x) := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let w : ℝ → ℝ → ℝ := fun _ x ↦ φ x
  refine ⟨w, (φ.continuous.comp continuous_snd).continuousOn, fun _ _ _ ↦ φ.nonneg,
    fun _ _ _ ↦ differentiableAt_const _, fun _ _ x ↦ φ.contDiff.contDiffAt,
    fun _ _ x ↦ by simp [w], ⟨0, mem_univ _, ?_⟩, fun hpos ↦ ?_⟩
  · have h1 : φ 0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    dsimp only [w]; rw [h1]; exact zero_lt_one
  · have hlt := hpos 1 ⟨zero_lt_one, le_rfl⟩ 2 (mem_univ _)
    have h0 : φ 2 = 0 := φ.zero_of_le_dist (by norm_num [φ])
    dsimp only [w] at hlt; linarith

end Witnesses
end PDE
end
